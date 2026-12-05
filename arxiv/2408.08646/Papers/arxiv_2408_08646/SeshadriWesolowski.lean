module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Piccioni, Jacek Wesołowski,
   "Reversible Markov kernels and involutions on product spaces", arXiv:2408.08646,
   https://arxiv.org/abs/2408.08646v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08646.Basic
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# The Seshadri–Wesołowski Beta Involution and Characterization

This module formalizes the Seshadri–Wesołowski involutive augmentation on `(0, 1) × (0, 1)`
from Piccioni and Wesołowski (`arXiv:2408.08646`, Section 3, Example 5; originally studied in
Seshadri and Wesołowski, *Constancy of regressions for beta distributions*, Sankhyā 65 (2003),
284–291), together with its independence-preserving (IP) property for pairs of Beta laws, the
full moment-recursion characterization of non-Dirac invariant product laws, and a Dirac fixed-point
counterexample showing that non-degeneracy cannot be dropped.

## Main declarations

* `Papers.arxiv_2408_08646.UnitIoo`: the open unit interval `(0, 1)` as `Set.Ioo (0 : ℝ) 1`.
* `Papers.arxiv_2408_08646.swF`: the forward map `(x, u) ↦ (1 - u) / (1 - u * x)` on
  `UnitIoo × UnitIoo`.
* `Papers.arxiv_2408_08646.coe_augmentationFun_swF` and
  `Papers.arxiv_2408_08646.involutive_augmentationMap_swF`: identification of the involutive
  augmentation `augmentationMap swF (x, u) = ((1 - u) / (1 - u * x), 1 - u * x)` and proof of
  involutivity.
* `Papers.arxiv_2408_08646.unitIooBeta`,
  `Papers.arxiv_2408_08646.isProbabilityMeasure_unitIooBeta`,
  `Papers.arxiv_2408_08646.map_coe_unitIooBeta`, and
  `Papers.arxiv_2408_08646.unitIooBeta_ne_dirac`: restriction of Mathlib's `betaMeasure` to
  `UnitIoo` and its atomlessness.
* `Papers.arxiv_2408_08646.map_augmentationMap_swF_beta`: invariance of
  `unitIooBeta p q ⊗ unitIooBeta (p + q) p` under `augmentationMap swF` for `0 < p`, `0 < q`.
* `Papers.arxiv_2408_08646.seshadri_wesolowski_of_invariant` and
  `Papers.arxiv_2408_08646.seshadri_wesolowski_of_invariant_left`: characterization of all
  non-Dirac invariant product probability measures on `UnitIoo × UnitIoo` as
  `unitIooBeta p q ⊗ unitIooBeta (p + q) p`.
* `Papers.arxiv_2408_08646.seshadri_wesolowski_dirac_counterexample`: the fixed point
  `Measure.dirac (1 / 2) ⊗ Measure.dirac (2 / 3)` preserved by `augmentationMap swF` while not of
  Beta form.

## Source correspondence

* Section 3, Example 5 of `arXiv:2408.08646`: `swF`, `coe_augmentationFun_swF`,
  `involutive_augmentationMap_swF`, `map_augmentationMap_swF_beta`,
  `seshadri_wesolowski_of_invariant`, `seshadri_wesolowski_of_invariant_left`, and
  `seshadri_wesolowski_dirac_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace Papers.arxiv_2408_08646

/-! ### Seshadri–Wesołowski involution on `(0, 1) × (0, 1)` -/

section Involution

/-- Carrier of the open unit interval `(0, 1) ⊆ ℝ`. -/
abbrev UnitIoo := Set.Ioo (0 : ℝ) 1

/-- Range membership `(1 - u) / (1 - u * x) ∈ (0, 1)` for `x, u ∈ (0, 1)`. -/
theorem swF_mem_Ioo {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - u) / (1 - u * x) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hux : u * x < 1 := by nlinarith [hx.1, hx.2, hu.1, hu.2]
  have hden : 0 < 1 - u * x := sub_pos.mpr hux
  refine ⟨div_pos h1u hden, (div_lt_one hden).2 ?_⟩
  nlinarith [hx.2, hu.1]

/-- The Seshadri–Wesołowski forward map `(x, u) ↦ (1 - u) / (1 - u * x)` on
`UnitIoo × UnitIoo`. -/
noncomputable def swF (p : UnitIoo × UnitIoo) : UnitIoo :=
  ⟨(1 - (p.2 : ℝ)) / (1 - (p.2 : ℝ) * (p.1 : ℝ)), swF_mem_Ioo p.1.2 p.2.2⟩

/-- Definitional expansion of `swF`. -/
theorem swF_def (p : UnitIoo × UnitIoo) :
    swF p = ⟨(1 - (p.2 : ℝ)) / (1 - (p.2 : ℝ) * (p.1 : ℝ)), swF_mem_Ioo p.1.2 p.2.2⟩ :=
  rfl

/-- Real-valued formula for `swF`. -/
@[simp, grind =]
theorem coe_swF (p : UnitIoo × UnitIoo) :
    (swF p : ℝ) = (1 - (p.2 : ℝ)) / (1 - (p.2 : ℝ) * (p.1 : ℝ)) :=
  rfl

private theorem swF_witness_mem_Ioo {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - y) / (1 - x * y) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hxy : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hden : 0 < 1 - x * y := sub_pos.mpr hxy
  refine ⟨div_pos h1y hden, (div_lt_one hden).2 ?_⟩
  nlinarith [hx.2, hy.1]

private theorem swF_eq_iff (x u y : UnitIoo) :
    swF (x, u) = y ↔ (u : ℝ) = (1 - (y : ℝ)) / (1 - (x : ℝ) * (y : ℝ)) := by
  have hux : 1 - (u : ℝ) * (x : ℝ) ≠ 0 := by
    have : (u : ℝ) * (x : ℝ) < 1 := by nlinarith [x.2.1, x.2.2, u.2.1, u.2.2]
    linarith
  have hxy : 1 - (x : ℝ) * (y : ℝ) ≠ 0 := by
    have : (x : ℝ) * (y : ℝ) < 1 := by nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]
    linarith
  rw [Subtype.ext_iff, coe_swF]
  constructor
  · intro h
    rw [div_eq_iff hux] at h
    rw [eq_div_iff hxy]
    linarith
  · intro h
    rw [eq_div_iff hxy] at h
    rw [div_eq_iff hux]
    linarith

/-- Every pair `(x, y)` in `UnitIoo × UnitIoo` is `swF`-accessible. -/
theorem accessibleSet_swF : accessibleSet swF = Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_accessibleSet_iff, Set.mem_univ, iff_true]
  refine ⟨⟨(1 - (y : ℝ)) / (1 - (x : ℝ) * (y : ℝ)), swF_witness_mem_Ioo x.2 y.2⟩, ?_⟩
  exact (swF_eq_iff x _ y).2 rfl

/-- Every pair `(x, y)` in `UnitIoo × UnitIoo` is uniquely `swF`-accessible. -/
theorem uniqueAccessibleSet_swF : uniqueAccessibleSet swF = Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_uniqueAccessibleSet_iff, Set.mem_univ, iff_true]
  refine ⟨⟨(1 - (y : ℝ)) / (1 - (x : ℝ) * (y : ℝ)), swF_witness_mem_Ioo x.2 y.2⟩,
    (swF_eq_iff x _ y).2 rfl, fun u hu ↦ ?_⟩
  exact Subtype.ext ((swF_eq_iff x u y).1 hu)

/-- Every point of `UnitIoo × UnitIoo` lies in `uniqueRegion swF`. -/
theorem uniqueRegion_swF : uniqueRegion swF = Set.univ := by
  ext ⟨x, u⟩
  simp [uniqueAccessibleSet_swF]

private theorem swF_aug_mem_Ioo (x u : UnitIoo) :
    1 - (u : ℝ) * (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by nlinarith [x.2.1, x.2.2, u.2.1, u.2.2], by nlinarith [x.2.1, u.2.1]⟩

/-- Explicit real value of `augmentationFun swF`: `g_f(x, u) = 1 - u * x`. -/
theorem coe_augmentationFun_swF (x u : UnitIoo) :
    (augmentationFun swF (x, u)).1 = 1 - (u : ℝ) * (x : ℝ) := by
  have hfx : (swF (x, u), x) ∈ uniqueAccessibleSet swF := by
    simp [uniqueAccessibleSet_swF]
  have heq : uniqueWitness swF hfx = ⟨1 - (u : ℝ) * (x : ℝ), swF_aug_mem_Ioo x u⟩ := by
    rw [uniqueWitness_eq_iff]
    refine Subtype.ext ?_
    simp only [coe_swF]
    have hux : 1 - (u : ℝ) * (x : ℝ) ≠ 0 := (swF_aug_mem_Ioo x u).1.ne'
    have hu : (u : ℝ) ≠ 0 := u.2.1.ne'
    have hden : 1 - (1 - (u : ℝ) * (x : ℝ)) *
        ((1 - (u : ℝ)) / (1 - (u : ℝ) * (x : ℝ))) = (u : ℝ) := by
      rw [mul_div_cancel₀ _ hux]
      ring
    rw [hden]
    have hnum : 1 - (1 - (u : ℝ) * (x : ℝ)) = (u : ℝ) * (x : ℝ) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hu]
  rw [augmentationFun_of_mem hfx]
  exact congrArg Subtype.val heq

private theorem accessibleSet_swF_symmetric :
    ∀ x y : UnitIoo, (x, y) ∈ accessibleSet swF → (y, x) ∈ accessibleSet swF := by
  intro _ _ _
  simp [accessibleSet_swF]

private theorem accessibleSet_diff_uniqueAccessibleSet_swF :
    accessibleSet swF \ uniqueAccessibleSet swF ⊆ {p : UnitIoo × UnitIoo | p.1 = p.2} := by
  rw [accessibleSet_swF, uniqueAccessibleSet_swF, sdiff_self]
  exact Set.empty_subset _

/-- The Seshadri–Wesołowski map `augmentationMap swF` is an involution on
`UnitIoo × UnitIoo`. -/
theorem involutive_augmentationMap_swF : Function.Involutive (augmentationMap swF) :=
  involutive_augmentationMap accessibleSet_swF_symmetric
    accessibleSet_diff_uniqueAccessibleSet_swF

/-- Uniqueness of the Seshadri–Wesołowski involutive augmentation on `UnitIoo × UnitIoo`. -/
theorem eq_augmentationFun_swF_of_involutive {g : UnitIoo × UnitIoo → UnitIoo}
    (hg : Function.Involutive (fun p ↦ (swF p, g p))) :
    g = augmentationFun swF := by
  have heq := eqOn_augmentationFun_of_involutive accessibleSet_swF_symmetric
    accessibleSet_diff_uniqueAccessibleSet_swF hg
  rw [uniqueRegion_swF] at heq
  exact funext fun p ↦ heq (Set.mem_univ p)

/-- Continuity of `swF`. -/
theorem continuous_swF : Continuous swF := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
    (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst))) fun p ↦ ?_
  have : (p.2 : ℝ) * (p.1 : ℝ) < 1 := by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]
  linarith

/-- Measurability of `swF`. -/
@[fun_prop]
theorem measurable_swF : Measurable swF :=
  continuous_swF.measurable

/-- Continuity of `augmentationFun swF`. -/
theorem continuous_augmentationFun_swF : Continuous (augmentationFun swF) := by
  have heq : augmentationFun swF =
      fun p : UnitIoo × UnitIoo ↦ ⟨1 - (p.2 : ℝ) * (p.1 : ℝ), swF_aug_mem_Ioo p.1 p.2⟩ := by
    funext ⟨x, u⟩
    exact Subtype.ext (coe_augmentationFun_swF x u)
  rw [heq]
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- Measurability of `augmentationFun swF`. -/
@[fun_prop]
theorem measurable_augmentationFun_swF : Measurable (augmentationFun swF) :=
  continuous_augmentationFun_swF.measurable

/-- Measurability of `augmentationMap swF`. -/
@[fun_prop]
theorem measurable_augmentationMap_swF : Measurable (augmentationMap swF) :=
  measurable_swF.prodMk measurable_augmentationFun_swF

end Involution

/-! ### Beta measures on `UnitIoo` and forward IP invariance -/

section BetaInvariance

/-- The Beta distribution restricted to the open unit interval `UnitIoo`. -/
noncomputable def unitIooBeta (a b : ℝ) : Measure UnitIoo :=
  Measure.comap Subtype.val (betaMeasure a b)

/-- Definitional expansion of `unitIooBeta`. -/
theorem unitIooBeta_def (a b : ℝ) :
    unitIooBeta a b = Measure.comap Subtype.val (betaMeasure a b) :=
  rfl

/-- Pushing `unitIooBeta a b` forward along `Subtype.val` recovers `betaMeasure a b`. -/
theorem map_coe_unitIooBeta (a b : ℝ) :
    (unitIooBeta a b).map Subtype.val = betaMeasure a b := by
  rw [unitIooBeta_def, map_comap_subtype_coe measurableSet_Ioo,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_mem_Ioo_betaMeasure a b)]

/-- For positive shape parameters, `unitIooBeta a b` is a probability measure. -/
theorem isProbabilityMeasure_unitIooBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (unitIooBeta a b) := by
  refine ⟨?_⟩
  have h1 : ((unitIooBeta a b).map Subtype.val) Set.univ = 1 := by
    rw [map_coe_unitIooBeta]
    exact (isProbabilityMeasureBeta ha hb).measure_univ
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at h1

/-- Singletons have measure zero under `unitIooBeta a b`. -/
theorem unitIooBeta_singleton (a b : ℝ) (u₀ : UnitIoo) :
    unitIooBeta a b {u₀} = 0 := by
  have hpre : (Subtype.val : UnitIoo → ℝ) ⁻¹' {(u₀ : ℝ)} = {u₀} := by
    ext u
    simp [Subtype.ext_iff]
  have hmap : ((unitIooBeta a b).map Subtype.val) {(u₀ : ℝ)} = unitIooBeta a b {u₀} := by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _), hpre]
  rw [← hmap, map_coe_unitIooBeta]
  exact withDensity_absolutelyContinuous volume (betaPDF a b)
    (measure_singleton (u₀ : ℝ))

/-- A Beta measure on `UnitIoo` is never a Dirac point mass. -/
theorem unitIooBeta_ne_dirac (a b : ℝ) (u₀ : UnitIoo) :
    unitIooBeta a b ≠ Measure.dirac u₀ := by
  intro h
  have h0 : unitIooBeta a b {u₀} = 0 := unitIooBeta_singleton a b u₀
  rw [h, Measure.dirac_apply_of_mem (Set.mem_singleton u₀)] at h0
  exact one_ne_zero h0

private def unitSquare : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Ioo.prod measurableSet_Ioo

private noncomputable def swReal (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - z.2) / (1 - z.2 * z.1), 1 - z.2 * z.1)

private theorem measurable_swReal : Measurable swReal := by
  unfold swReal
  fun_prop

private theorem swReal_mem_unitSquare {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    swReal z ∈ unitSquare := by
  rcases hz with ⟨hx, hu⟩
  dsimp [swReal]
  refine ⟨swF_mem_Ioo hx hu, ?_⟩
  exact ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hu.1]⟩

private theorem swReal_involutive_on_unitSquare {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    swReal (swReal z) = z := by
  rcases z with ⟨x, u⟩
  rcases hz with ⟨hx, hu⟩
  have hux : 1 - u * x ≠ 0 := by nlinarith [hx.1, hx.2, hu.1, hu.2]
  have hu0 : u ≠ 0 := hu.1.ne'
  have hden : 1 - (1 - u * x) * ((1 - u) / (1 - u * x)) = u := by
    rw [mul_div_cancel₀ _ hux]
    ring
  apply Prod.ext
  · simp only [swReal]
    rw [hden]
    have hnum : 1 - (1 - u * x) = u * x := by ring
    rw [hnum, mul_div_cancel_left₀ _ hu0]
  · simp only [swReal]
    rw [hden]

private theorem swReal_image_unitSquare : swReal '' unitSquare = unitSquare := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact swReal_mem_unitSquare hz
  · intro z hz
    exact ⟨swReal z, swReal_mem_unitSquare hz, swReal_involutive_on_unitSquare hz⟩

private theorem swReal_injOn_unitSquare : Set.InjOn swReal unitSquare := by
  intro z hz w hw hzw
  rw [← swReal_involutive_on_unitSquare hz, ← swReal_involutive_on_unitSquare hw, hzw]

private noncomputable def fderivSwReal (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(1 - z.2) * z.2 / (1 - z.2 * z.1) ^ 2, (z.1 - 1) / (1 - z.2 * z.1) ^ 2;
      -z.2, -z.1]).toContinuousLinearMap

private theorem hasFDerivAt_swReal {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    HasFDerivAt swReal (fderivSwReal z) z := by
  have hden_pos : 0 < 1 - z.2 * z.1 := by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hden_ne : 1 - z.2 * z.1 ≠ 0 := hden_pos.ne'
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hone : HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) z :=
    hasFDerivAt_const (𝕜 := ℝ) 1 z
  have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert! hone.sub hsnd using 1
    rw [zero_sub]
  have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.2 * q.1)
      (-(z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    convert! hone.sub (hsnd.mul hfst) using 1
    module
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.2 * q.1)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 - z.2 * z.1) ^ 2)⁻¹)).comp
        (-(z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
    (hasFDerivAt_inv hden_ne).comp z hden
  have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.2) / (1 - q.2 * q.1))
      ((1 - z.2) • ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 - z.2 * z.1) ^ 2)⁻¹)).comp
        (-(z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ))) +
        (1 - z.2 * z.1)⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    convert! hnum.mul hinv using 1
  have hpair := hdiv.prodMk hden
  have hlin :
      ((1 - z.2) • ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 - z.2 * z.1) ^ 2)⁻¹)).comp
        (-(z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ))) +
        (1 - z.2 * z.1)⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (-(z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      fderivSwReal z := by
    unfold fderivSwReal
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hden_ne]
      ring
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  rw [← hlin]
  exact hpair

private theorem det_fderivSwReal (z : ℝ × ℝ) :
    (fderivSwReal z).det = -z.2 / (1 - z.2 * z.1) := by
  unfold fderivSwReal
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  by_cases hden : 1 - z.2 * z.1 = 0
  · simp [hden]
  · field_simp [hden]
    ring

private theorem abs_det_fderivSwReal {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    |(fderivSwReal z).det| = z.2 / (1 - z.2 * z.1) := by
  have hden_pos : 0 < 1 - z.2 * z.1 := by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  rw [det_fderivSwReal, neg_div, abs_neg, abs_of_pos (div_pos hz.2.1 hden_pos)]

private theorem map_swReal_withDensity_jac :
    ((volume.restrict unitSquare).withDensity fun z ↦
        ENNReal.ofReal |(fderivSwReal z).det|).map swReal =
      volume.restrict unitSquare := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hjac : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal |(fderivSwReal z).det| := by
    have hdet : (fun z : ℝ × ℝ ↦ ENNReal.ofReal |(fderivSwReal z).det|) =
        fun z ↦ ENNReal.ofReal |-z.2 / (1 - z.2 * z.1)| :=
      funext fun z ↦ by rw [det_fderivSwReal]
    rw [hdet]
    fun_prop
  ext A hA
  rw [Measure.map_apply measurable_swReal hA, withDensity_apply _ (measurable_swReal hA),
    Measure.restrict_apply hA, ← lintegral_indicator (measurable_swReal hA)]
  have hlhs : ∫⁻ z in unitSquare,
      (swReal ⁻¹' A).indicator (fun z ↦ ENNReal.ofReal |(fderivSwReal z).det|) z ∂volume =
      ∫⁻ z in unitSquare, ENNReal.ofReal |(fderivSwReal z).det| *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swReal z) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_unitSquare fun z _ ↦ ?_
    by_cases hzA : swReal z ∈ A
    · have hzA' : z ∈ swReal ⁻¹' A := hzA
      rw [indicator_of_mem hzA', indicator_of_mem hzA, mul_one]
    · have hzA' : z ∉ swReal ⁻¹' A := hzA
      rw [indicator_of_notMem hzA', indicator_of_notMem hzA, mul_zero]
  change ∫⁻ z in unitSquare,
      (swReal ⁻¹' A).indicator (fun z ↦ ENNReal.ofReal |(fderivSwReal z).det|) z ∂volume =
    volume (A ∩ unitSquare)
  rw [hlhs, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_unitSquare
    (fun z hz ↦ (hasFDerivAt_swReal hz).hasFDerivWithinAt) swReal_injOn_unitSquare
    (A.indicator fun _ ↦ (1 : ℝ≥0∞)),
    swReal_image_unitSquare, lintegral_indicator hA, setLIntegral_const, one_mul,
    Measure.restrict_apply hA]

private theorem sw_beta_density_real {p q x u : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    u / (1 - u * x) *
        (betaPDFReal p q ((1 - u) / (1 - u * x)) * betaPDFReal (p + q) p (1 - u * x)) =
      betaPDFReal p q x * betaPDFReal (p + q) p u := by
  have hy : (1 - u) / (1 - u * x) ∈ Ioo (0 : ℝ) 1 := swF_mem_Ioo hx hu
  have hv : 1 - u * x ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hu.1]⟩
  have hd_pos : 0 < 1 - u * x := hv.1
  have hu_pos : 0 < u := hu.1
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have h1y : 1 - (1 - u) / (1 - u * x) = u * (1 - x) / (1 - u * x) := by
    field_simp [hd_pos.ne']
    ring
  have h1v : 1 - (1 - u * x) = u * x := by ring
  rw [betaPDFReal, betaPDFReal, betaPDFReal, betaPDFReal,
    ite_eq_left ⟨hy.1, hy.2⟩, ite_eq_left ⟨hv.1, hv.2⟩,
    ite_eq_left ⟨hx.1, hx.2⟩, ite_eq_left ⟨hu.1, hu.2⟩,
    h1y, h1v,
    Real.div_rpow h1u_pos.le hd_pos.le,
    Real.div_rpow (mul_nonneg hu_pos.le h1x_pos.le) hd_pos.le,
    Real.mul_rpow hu_pos.le h1x_pos.le,
    Real.mul_rpow hu_pos.le hx.1.le]
  have hd_pow : (1 - u * x) * (1 - u * x) ^ (p - 1) * (1 - u * x) ^ (q - 1) =
      (1 - u * x) ^ (p + q - 1) := by
    calc (1 - u * x) * (1 - u * x) ^ (p - 1) * (1 - u * x) ^ (q - 1)
        = (1 - u * x) ^ (1 : ℝ) * (1 - u * x) ^ (p - 1) * (1 - u * x) ^ (q - 1) := by
          rw [Real.rpow_one]
      _ = (1 - u * x) ^ (1 + (p - 1)) * (1 - u * x) ^ (q - 1) := by
          rw [← Real.rpow_add hd_pos]
      _ = (1 - u * x) ^ ((1 + (p - 1)) + (q - 1)) := by
          rw [← Real.rpow_add hd_pos]
      _ = (1 - u * x) ^ (p + q - 1) := by ring_nf
  have hu_pow : u * u ^ (q - 1) * u ^ (p - 1) = u ^ (p + q - 1) := by
    calc u * u ^ (q - 1) * u ^ (p - 1)
        = u ^ (1 : ℝ) * u ^ (q - 1) * u ^ (p - 1) := by rw [Real.rpow_one]
      _ = u ^ (1 + (q - 1)) * u ^ (p - 1) := by rw [← Real.rpow_add hu_pos]
      _ = u ^ ((1 + (q - 1)) + (p - 1)) := by rw [← Real.rpow_add hu_pos]
      _ = u ^ (p + q - 1) := by ring_nf
  have hd1 : (1 - u * x) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hd2 : (1 - u * x) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hbpq : beta p q ≠ 0 := (beta_pos hp hq).ne'
  have hbpp : beta (p + q) p ≠ 0 := (beta_pos (add_pos hp hq) hp).ne'
  field_simp [hd_pos.ne', hd1, hd2, hbpq, hbpp]
  calc
    u * u ^ (q - 1) * (1 - u * x) ^ (p + q - 1) * u ^ (p - 1) * x ^ (p - 1)
      = (u * u ^ (q - 1) * u ^ (p - 1)) * (1 - u * x) ^ (p + q - 1) * x ^ (p - 1) := by ring
    _ = u ^ (p + q - 1) *
          ((1 - u * x) * (1 - u * x) ^ (p - 1) * (1 - u * x) ^ (q - 1)) * x ^ (p - 1) := by
        rw [hu_pow, hd_pow]
    _ = (1 - u * x) * (1 - u * x) ^ (p - 1) * (1 - u * x) ^ (q - 1) * x ^ (p - 1) *
          u ^ (p + q - 1) := by ring

private theorem sw_beta_density {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {z : ℝ × ℝ} (hz : z ∈ unitSquare) :
    ENNReal.ofReal |(fderivSwReal z).det| *
        (betaPDF p q (swReal z).1 * betaPDF (p + q) p (swReal z).2) =
      betaPDF p q z.1 * betaPDF (p + q) p z.2 := by
  have hpq : 0 < p + q := add_pos hp hq
  rw [abs_det_fderivSwReal hz]
  simp only [betaPDF, swReal]
  have hden_pos : 0 < 1 - z.2 * z.1 := by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg hp hq _),
    ← ENNReal.ofReal_mul (div_nonneg hz.2.1.le hden_pos.le),
    ← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg hp hq _),
    sw_beta_density_real hp hq hz.1 hz.2]

private noncomputable def prodBetaPDF (p q : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  betaPDF p q z.1 * betaPDF (p + q) p z.2

private theorem measurable_prodBetaPDF (p q : ℝ) : Measurable (prodBetaPDF p q) := by
  unfold prodBetaPDF
  exact ((TauCeti.Probability.measurable_betaPDF p q).comp measurable_fst).mul
    ((TauCeti.Probability.measurable_betaPDF (p + q) p).comp measurable_snd)

private theorem prod_betaMeasure_eq_withDensity {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (betaMeasure p q).prod (betaMeasure (p + q) p) =
      (volume.restrict unitSquare).withDensity (prodBetaPDF p q) := by
  let _ := isProbabilityMeasureBeta hp hq
  let _ := isProbabilityMeasureBeta (add_pos hp hq) hp
  have hae : ∀ᵐ z ∂(betaMeasure p q).prod (betaMeasure (p + q) p), z ∈ unitSquare := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem measurableSet_unitSquare]
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure p q] with x hx
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (p + q) p] with u hu
    exact ⟨hx, hu⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hae, betaMeasure, betaMeasure,
    prod_withDensity (TauCeti.Probability.measurable_betaPDF p q)
      (TauCeti.Probability.measurable_betaPDF (p + q) p),
    ← Measure.volume_eq_prod, restrict_withDensity measurableSet_unitSquare]
  rfl

private theorem map_swReal_prod_betaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ((betaMeasure p q).prod (betaMeasure (p + q) p)).map swReal =
      (betaMeasure p q).prod (betaMeasure (p + q) p) := by
  rw [prod_betaMeasure_eq_withDensity hp hq]
  have hjac : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal |(fderivSwReal z).det| := by
    have hdet : (fun z : ℝ × ℝ ↦ ENNReal.ofReal |(fderivSwReal z).det|) =
        fun z ↦ ENNReal.ofReal |-z.2 / (1 - z.2 * z.1)| :=
      funext fun z ↦ by rw [det_fderivSwReal]
    rw [hdet]
    fun_prop
  refine Measure.map_withDensity_eq_withDensity measurable_swReal hjac
    (measurable_prodBetaPDF p q) map_swReal_withDensity_jac ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare] with z hz
  exact sw_beta_density hp hq hz

/-- The Seshadri–Wesołowski involution `augmentationMap swF` preserves the product measure
`unitIooBeta p q ⊗ unitIooBeta (p + q) p` for all `0 < p` and `0 < q`. -/
theorem map_augmentationMap_swF_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ((unitIooBeta p q).prod (unitIooBeta (p + q) p)).map (augmentationMap swF) =
      (unitIooBeta p q).prod (unitIooBeta (p + q) p) := by
  let _ := isProbabilityMeasure_unitIooBeta hp hq
  let _ := isProbabilityMeasure_unitIooBeta (add_pos hp hq) hp
  let _ := isProbabilityMeasureBeta hp hq
  let _ := isProbabilityMeasureBeta (add_pos hp hq) hp
  have he :
      MeasurableEmbedding (Prod.map (Subtype.val : UnitIoo → ℝ) (Subtype.val : UnitIoo → ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo)
  refine he.map_injective ?_
  have hprod : ((unitIooBeta p q).prod (unitIooBeta (p + q) p)).map
      (Prod.map (Subtype.val : UnitIoo → ℝ) (Subtype.val : UnitIoo → ℝ)) =
      (betaMeasure p q).prod (betaMeasure (p + q) p) := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      map_coe_unitIooBeta, map_coe_unitIooBeta]
  have hcomp : Prod.map (Subtype.val : UnitIoo → ℝ) (Subtype.val : UnitIoo → ℝ) ∘
      augmentationMap swF =
      swReal ∘ Prod.map (Subtype.val : UnitIoo → ℝ) (Subtype.val : UnitIoo → ℝ) := by
    funext ⟨x, u⟩
    simp only [Function.comp_apply, Prod.map_apply, augmentationMap_apply]
    ext
    · simp [swReal, coe_swF]
    · simp [swReal, coe_augmentationFun_swF]
  rw [Measure.map_map he.measurable measurable_augmentationMap_swF, hcomp,
    ← Measure.map_map measurable_swReal he.measurable, hprod,
    map_swReal_prod_betaMeasure hp hq]

end BetaInvariance

/-! ### Seshadri–Wesołowski characterization theorem -/

section Characterization

private noncomputable def rawMoment (ρ : Measure UnitIoo) (k : ℕ) : ℝ :=
  ∫ z : UnitIoo, (z : ℝ) ^ k ∂ρ

private noncomputable def compMoment (ρ : Measure UnitIoo) (k : ℕ) : ℝ :=
  ∫ z : UnitIoo, (1 - (z : ℝ)) ^ k ∂ρ

private theorem integrable_unitIoo_pow_mul_one_sub_pow (ρ : Measure UnitIoo)
    [IsProbabilityMeasure ρ] (a b : ℕ) :
    Integrable (fun z : UnitIoo ↦ (z : ℝ) ^ a * (1 - (z : ℝ)) ^ b) ρ := by
  refine Integrable.of_mem_Icc (0 : ℝ) 1 (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hz0 : 0 ≤ (z : ℝ) := z.2.1.le
  have hz1 : (z : ℝ) ≤ 1 := z.2.2.le
  have h1z0 : 0 ≤ 1 - (z : ℝ) := sub_nonneg.mpr hz1
  have h1z1 : 1 - (z : ℝ) ≤ 1 := by linarith
  have ha0 : 0 ≤ (z : ℝ) ^ a := pow_nonneg hz0 a
  have ha1 : (z : ℝ) ^ a ≤ 1 := pow_le_one₀ hz0 hz1
  have hb0 : 0 ≤ (1 - (z : ℝ)) ^ b := pow_nonneg h1z0 b
  have hb1 : (1 - (z : ℝ)) ^ b ≤ 1 := pow_le_one₀ h1z0 h1z1
  exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩

private theorem integrable_unitIoo_pow (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] (k : ℕ) :
    Integrable (fun z : UnitIoo ↦ (z : ℝ) ^ k) ρ := by
  simpa using integrable_unitIoo_pow_mul_one_sub_pow ρ k 0

private theorem integrable_unitIoo_sub_pow (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] (k : ℕ) :
    Integrable (fun z : UnitIoo ↦ (1 - (z : ℝ)) ^ k) ρ := by
  simpa using integrable_unitIoo_pow_mul_one_sub_pow ρ 0 k

private theorem rawMoment_zero (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] :
    rawMoment ρ 0 = 1 := by
  simp [rawMoment]

private theorem compMoment_one (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] :
    compMoment ρ 1 = 1 - rawMoment ρ 1 := by
  unfold compMoment rawMoment
  rw [show (fun z : UnitIoo ↦ (1 - (z : ℝ)) ^ 1) = fun z : UnitIoo ↦ (1 : ℝ) - (z : ℝ) ^ 1 by
    funext z; simp]
  rw [integral_sub (integrable_const 1) (integrable_unitIoo_pow ρ 1)]
  simp

private theorem compMoment_two (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] :
    compMoment ρ 2 = 1 - 2 * rawMoment ρ 1 + rawMoment ρ 2 := by
  unfold compMoment rawMoment
  have hexp : (fun z : UnitIoo ↦ (1 - (z : ℝ)) ^ 2) =
      fun z : UnitIoo ↦ (1 : ℝ) - 2 * (z : ℝ) ^ 1 + (z : ℝ) ^ 2 := by
    funext z
    ring
  have hsub : Integrable (fun z : UnitIoo ↦ (1 : ℝ) - 2 * (z : ℝ) ^ 1) ρ :=
    (integrable_const 1).sub ((integrable_unitIoo_pow ρ 1).const_mul 2)
  rw [hexp, integral_add hsub (integrable_unitIoo_pow ρ 2),
    integral_sub (integrable_const 1) ((integrable_unitIoo_pow ρ 1).const_mul 2),
    integral_const_mul]
  simp

private theorem integral_strictPos_of_pos {ρ : Measure UnitIoo} [IsProbabilityMeasure ρ]
    {g : UnitIoo → ℝ} (hg_int : Integrable g ρ) (hg_pos : ∀ z : UnitIoo, 0 < g z) :
    0 < ∫ z : UnitIoo, g z ∂ρ := by
  have hnonneg : 0 ≤ ∫ z : UnitIoo, g z ∂ρ :=
    integral_nonneg fun z ↦ (hg_pos z).le
  rcases hnonneg.eq_or_lt with h0 | hpos
  · exfalso
    have hae : g =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ (hg_pos z).le) hg_int).mp h0.symm
    obtain ⟨z, hz⟩ := hae.exists
    exact (hg_pos z).ne' hz
  · exact hpos

private theorem integral_lt_of_lt {ρ : Measure UnitIoo} [IsProbabilityMeasure ρ]
    {g h : UnitIoo → ℝ} (hg : Integrable g ρ) (hh : Integrable h ρ)
    (hlt : ∀ z : UnitIoo, g z < h z) :
    ∫ z : UnitIoo, g z ∂ρ < ∫ z : UnitIoo, h z ∂ρ := by
  rw [← sub_pos, ← integral_sub hh hg]
  exact integral_strictPos_of_pos (hh.sub hg) fun z ↦ sub_pos.mpr (hlt z)

private theorem rawMoment_pos (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] (k : ℕ) :
    0 < rawMoment ρ k :=
  integral_strictPos_of_pos (integrable_unitIoo_pow ρ k) fun z ↦ pow_pos z.2.1 k

private theorem rawMoment_lt_one (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] {k : ℕ}
    (hk : 1 ≤ k) :
    rawMoment ρ k < 1 := by
  calc rawMoment ρ k = ∫ z : UnitIoo, (z : ℝ) ^ k ∂ρ := rfl
    _ < ∫ _ : UnitIoo, (1 : ℝ) ∂ρ :=
        integral_lt_of_lt (integrable_unitIoo_pow ρ k) (integrable_const 1) fun z ↦
          pow_lt_one₀ z.2.1.le z.2.2 (by omega)
    _ = 1 := by simp

private theorem rawMoment_strictAnti (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] :
    StrictAnti (rawMoment ρ) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  refine integral_lt_of_lt (integrable_unitIoo_pow ρ (k + 1)) (integrable_unitIoo_pow ρ k)
    fun z ↦ ?_
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos z.2.1 k) z.2.2

private theorem rawMoment_sq_le_two (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] :
    rawMoment ρ 1 ^ 2 ≤ rawMoment ρ 2 := by
  have hfun : (fun z : UnitIoo ↦ ((z : ℝ) - rawMoment ρ 1) ^ 2) =
      fun z : UnitIoo ↦ (z : ℝ) ^ 2 - 2 * rawMoment ρ 1 * (z : ℝ) ^ 1 + rawMoment ρ 1 ^ 2 := by
    funext z
    ring
  have hsub : Integrable (fun z : UnitIoo ↦ (z : ℝ) ^ 2 - 2 * rawMoment ρ 1 * (z : ℝ) ^ 1) ρ :=
    (integrable_unitIoo_pow ρ 2).sub ((integrable_unitIoo_pow ρ 1).const_mul _)
  have hint : Integrable (fun z : UnitIoo ↦ ((z : ℝ) - rawMoment ρ 1) ^ 2) ρ := by
    rw [hfun]
    exact hsub.add (integrable_const _)
  have hnonneg : 0 ≤ ∫ z : UnitIoo, ((z : ℝ) - rawMoment ρ 1) ^ 2 ∂ρ :=
    integral_nonneg fun z ↦ sq_nonneg _
  have heq : ∫ z : UnitIoo, ((z : ℝ) - rawMoment ρ 1) ^ 2 ∂ρ =
      rawMoment ρ 2 - rawMoment ρ 1 ^ 2 := by
    rw [hfun, integral_add hsub (integrable_const _),
      integral_sub (integrable_unitIoo_pow ρ 2) ((integrable_unitIoo_pow ρ 1).const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change rawMoment ρ 2 - 2 * rawMoment ρ 1 * rawMoment ρ 1 + rawMoment ρ 1 ^ 2 =
      rawMoment ρ 2 - rawMoment ρ 1 ^ 2
    ring
  linarith

private theorem dirac_of_rawMoment_two_eq {ρ : Measure UnitIoo} [IsProbabilityMeasure ρ]
    (hvar : rawMoment ρ 2 = rawMoment ρ 1 ^ 2) :
    ∃ z₀ : UnitIoo, ρ = Measure.dirac z₀ := by
  have hz₀_mem : rawMoment ρ 1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨rawMoment_pos ρ 1, rawMoment_lt_one ρ (le_refl 1)⟩
  set z₀ : UnitIoo := ⟨rawMoment ρ 1, hz₀_mem⟩
  have hfun : (fun z : UnitIoo ↦ ((z : ℝ) - (z₀ : ℝ)) ^ 2) =
      fun z : UnitIoo ↦ (z : ℝ) ^ 2 - 2 * (z₀ : ℝ) * (z : ℝ) ^ 1 + (z₀ : ℝ) ^ 2 := by
    funext z
    ring
  have hsub : Integrable (fun z : UnitIoo ↦ (z : ℝ) ^ 2 - 2 * (z₀ : ℝ) * (z : ℝ) ^ 1) ρ :=
    (integrable_unitIoo_pow ρ 2).sub ((integrable_unitIoo_pow ρ 1).const_mul _)
  have hint : Integrable (fun z : UnitIoo ↦ ((z : ℝ) - (z₀ : ℝ)) ^ 2) ρ := by
    rw [hfun]
    exact hsub.add (integrable_const _)
  have hzero : ∫ z : UnitIoo, ((z : ℝ) - (z₀ : ℝ)) ^ 2 ∂ρ = 0 := by
    rw [hfun, integral_add hsub (integrable_const _),
      integral_sub (integrable_unitIoo_pow ρ 2) ((integrable_unitIoo_pow ρ 1).const_mul _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change rawMoment ρ 2 - 2 * rawMoment ρ 1 * rawMoment ρ 1 + rawMoment ρ 1 ^ 2 = 0
    rw [hvar]
    ring
  have hae : (fun z : UnitIoo ↦ ((z : ℝ) - (z₀ : ℝ)) ^ 2) =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hint).mp hzero
  have hae_id : (id : UnitIoo → UnitIoo) =ᵐ[ρ] fun _ ↦ z₀ := by
    filter_upwards [hae] with z hz
    exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
  refine ⟨z₀, ?_⟩
  calc ρ = ρ.map id := Measure.map_id.symm
    _ = ρ.map (fun _ ↦ z₀) := Measure.map_congr hae_id
    _ = ρ Set.univ • Measure.dirac z₀ := Measure.map_const _ _
    _ = Measure.dirac z₀ := by simp

private theorem sw_poly_identity (x u : UnitIoo) (k m n : ℕ) :
    (1 - (augmentationFun swF (x, u)).1) ^ k * (augmentationFun swF (x, u)).1 ^ (m + n) *
        (swF (x, u)).1 ^ m * (1 - (swF (x, u)).1) ^ n =
      (u : ℝ) ^ (k + n) * (1 - (u : ℝ)) ^ m * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ n := by
  rw [coe_augmentationFun_swF, coe_swF]
  have hden : 1 - (u : ℝ) * (x : ℝ) ≠ 0 := (swF_aug_mem_Ioo x u).1.ne'
  have h1v : 1 - (1 - (u : ℝ) * (x : ℝ)) = (u : ℝ) * (x : ℝ) := by ring
  have h1y : 1 - (1 - (u : ℝ)) / (1 - (u : ℝ) * (x : ℝ)) =
      (u : ℝ) * (1 - (x : ℝ)) / (1 - (u : ℝ) * (x : ℝ)) := by
    field_simp [hden]
    ring
  rw [h1v, h1y, div_pow, div_pow, mul_pow, mul_pow, pow_add (1 - (u : ℝ) * (x : ℝ)) m n,
    pow_add (u : ℝ) k n]
  have hm : (1 - (u : ℝ) * (x : ℝ)) ^ m ≠ 0 := pow_ne_zero m hden
  have hn : (1 - (u : ℝ) * (x : ℝ)) ^ n ≠ 0 := pow_ne_zero n hden
  field_simp [hm, hn]

private theorem moment_master_eq {μ ν : Measure UnitIoo}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν) (k m n : ℕ) :
    (∫ x : UnitIoo, (x : ℝ) ^ m * (1 - (x : ℝ)) ^ n ∂μ) *
        (∫ u : UnitIoo, (1 - (u : ℝ)) ^ k * (u : ℝ) ^ (m + n) ∂ν) =
      (∫ x : UnitIoo, (x : ℝ) ^ k * (1 - (x : ℝ)) ^ n ∂μ) *
        (∫ u : UnitIoo, (u : ℝ) ^ (k + n) * (1 - (u : ℝ)) ^ m ∂ν) := by
  let g : UnitIoo × UnitIoo → ℝ :=
    fun p ↦ (p.1 : ℝ) ^ m * (1 - (p.1 : ℝ)) ^ n * ((1 - (p.2 : ℝ)) ^ k * (p.2 : ℝ) ^ (m + n))
  have hg_cont : Continuous g := by
    unfold g
    fun_prop
  have hlhs : ∫ p : UnitIoo × UnitIoo, g (augmentationMap swF p) ∂(μ.prod ν) =
      (∫ x : UnitIoo, (x : ℝ) ^ m * (1 - (x : ℝ)) ^ n ∂μ) *
        (∫ u : UnitIoo, (1 - (u : ℝ)) ^ k * (u : ℝ) ^ (m + n) ∂ν) := by
    rw [← integral_map measurable_augmentationMap_swF.aemeasurable hg_cont.aestronglyMeasurable,
      hinv]
    exact integral_prod_mul (fun x : UnitIoo ↦ (x : ℝ) ^ m * (1 - (x : ℝ)) ^ n)
      (fun u : UnitIoo ↦ (1 - (u : ℝ)) ^ k * (u : ℝ) ^ (m + n))
  have hrhs : ∫ p : UnitIoo × UnitIoo, g (augmentationMap swF p) ∂(μ.prod ν) =
      (∫ x : UnitIoo, (x : ℝ) ^ k * (1 - (x : ℝ)) ^ n ∂μ) *
        (∫ u : UnitIoo, (u : ℝ) ^ (k + n) * (1 - (u : ℝ)) ^ m ∂ν) := by
    have hpt : (fun p : UnitIoo × UnitIoo ↦ g (augmentationMap swF p)) =
        fun p : UnitIoo × UnitIoo ↦
          ((p.1 : ℝ) ^ k * (1 - (p.1 : ℝ)) ^ n) * ((p.2 : ℝ) ^ (k + n) * (1 - (p.2 : ℝ)) ^ m) := by
      funext ⟨x, u⟩
      simp only [g, augmentationMap_apply]
      have hid := sw_poly_identity x u k m n
      linarith [hid]
    rw [hpt]
    exact integral_prod_mul (fun x : UnitIoo ↦ (x : ℝ) ^ k * (1 - (x : ℝ)) ^ n)
      (fun u : UnitIoo ↦ (u : ℝ) ^ (k + n) * (1 - (u : ℝ)) ^ m)
  exact hlhs.symm.trans hrhs

private theorem moment_eq_k00 {μ ν : Measure UnitIoo}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν) (k : ℕ) :
    rawMoment ν k * rawMoment μ k = compMoment ν k := by
  have hm := moment_master_eq hinv k 0 0
  simp only [pow_zero, mul_one, add_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hm
  change compMoment ν k = rawMoment μ k * rawMoment ν k at hm
  rw [mul_comm]
  exact hm.symm

private theorem moment_eq_k10 {μ ν : Measure UnitIoo}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν) (k : ℕ) :
    rawMoment μ 1 * (compMoment ν k - compMoment ν (k + 1)) =
      rawMoment μ k * (rawMoment ν k - rawMoment ν (k + 1)) := by
  have hm := moment_master_eq hinv k 1 0
  simp only [pow_zero, mul_one, add_zero] at hm
  have h1 : ∫ u : UnitIoo, (1 - (u : ℝ)) ^ k * (u : ℝ) ^ 1 ∂ν =
      compMoment ν k - compMoment ν (k + 1) := by
    have hfun : (fun u : UnitIoo ↦ (1 - (u : ℝ)) ^ k * (u : ℝ) ^ 1) =
        fun u : UnitIoo ↦ (1 - (u : ℝ)) ^ k - (1 - (u : ℝ)) ^ (k + 1) := by
      funext u
      rw [pow_succ]
      ring
    rw [hfun, integral_sub (integrable_unitIoo_sub_pow ν k)
      (integrable_unitIoo_sub_pow ν (k + 1))]
    rfl
  have h2 : ∫ u : UnitIoo, (u : ℝ) ^ k * (1 - (u : ℝ)) ^ 1 ∂ν =
      rawMoment ν k - rawMoment ν (k + 1) := by
    have hfun : (fun u : UnitIoo ↦ (u : ℝ) ^ k * (1 - (u : ℝ)) ^ 1) =
        fun u : UnitIoo ↦ (u : ℝ) ^ k - (u : ℝ) ^ (k + 1) := by
      funext u
      rw [pow_succ]
      ring
    rw [hfun, integral_sub (integrable_unitIoo_pow ν k) (integrable_unitIoo_pow ν (k + 1))]
    rfl
  rw [h1, h2] at hm
  exact hm

private theorem rawMoment_unitIooBeta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    rawMoment (unitIooBeta a b) n = ∏ i ∈ Finset.range n, (a + i) / (a + b + i) := by
  have hmeas : Measurable (fun x : ℝ ↦ x ^ n) := by fun_prop
  calc rawMoment (unitIooBeta a b) n
      = ∫ z : UnitIoo, (z : ℝ) ^ n ∂unitIooBeta a b := rfl
    _ = ∫ x : ℝ, x ^ n ∂((unitIooBeta a b).map Subtype.val) :=
        (integral_map measurable_subtype_coe.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, x ^ n ∂betaMeasure a b := by rw [map_coe_unitIooBeta]
    _ = ∏ i ∈ Finset.range n, (a + i) / (a + b + i) :=
        TauCeti.Probability.integral_pow_betaMeasure_eq_prod ha hb n

private theorem beta_moment_match {u₁ u₂ : ℝ} (hu₁_low : 1 / 2 < u₁) (hu₁_high : u₁ < 1)
    (hu₂_low : u₁ ^ 2 < u₂) (hu₂_high : u₂ < u₁) :
    let p := (u₁ - u₂) * (1 - u₁) / (u₂ - u₁ ^ 2)
    let q := (2 * u₁ - 1) * (u₁ - u₂) / (u₂ - u₁ ^ 2)
    0 < p ∧ 0 < q ∧
      rawMoment (unitIooBeta (p + q) p) 1 = u₁ ∧
      rawMoment (unitIooBeta (p + q) p) 2 = u₂ := by
  intro p q
  have h1u₁ : 0 < 1 - u₁ := sub_pos.mpr hu₁_high
  have h2u₁ : 0 < 2 * u₁ - 1 := by linarith
  have hu₁₂ : 0 < u₁ - u₂ := sub_pos.mpr hu₂_high
  have hvar : 0 < u₂ - u₁ ^ 2 := sub_pos.mpr hu₂_low
  have hp : 0 < p := div_pos (mul_pos hu₁₂ h1u₁) hvar
  have hq : 0 < q := div_pos (mul_pos h2u₁ hu₁₂) hvar
  have hpq : 0 < p + q := add_pos hp hq
  have hpq_eq : p + q = u₁ * (u₁ - u₂) / (u₂ - u₁ ^ 2) := by
    dsimp [p, q]
    ring
  have hsum_eq : p + q + p = (u₁ - u₂) / (u₂ - u₁ ^ 2) := by
    dsimp [p, q]
    ring
  have hnum_ne : u₁ - u₂ ≠ 0 := hu₁₂.ne'
  have hvar_ne : u₂ - u₁ ^ 2 ≠ 0 := hvar.ne'
  have hm1 : rawMoment (unitIooBeta (p + q) p) 1 = u₁ := by
    rw [rawMoment_unitIooBeta (p + q) p hpq hp 1, Finset.prod_range_one]
    simp only [Nat.cast_zero, add_zero]
    rw [hsum_eq, hpq_eq]
    field_simp [hnum_ne, hvar_ne]
  have hm2 : rawMoment (unitIooBeta (p + q) p) 2 = u₂ := by
    rw [rawMoment_unitIooBeta (p + q) p hpq hp 2, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, add_zero, Nat.cast_one]
    rw [hsum_eq, hpq_eq]
    have hu₁_pos : 0 < u₁ := by linarith
    have hd2 : (u₁ - u₂) / (u₂ - u₁ ^ 2) + 1 = u₁ * (1 - u₁) / (u₂ - u₁ ^ 2) := by
      field_simp [hvar_ne]
      ring
    have hden_ne : (u₁ - u₂) / (u₂ - u₁ ^ 2) + 1 ≠ 0 := by
      rw [hd2]
      exact (div_pos (mul_pos hu₁_pos h1u₁) hvar).ne'
    field_simp [hnum_ne, hvar_ne, hden_ne, hu₁_pos.ne', h1u₁.ne']
    ring
  exact ⟨hp, hq, hm1, hm2⟩

private theorem compMoment_congr_of_rawMoment_eq {ν₁ ν₂ : Measure UnitIoo}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {k : ℕ}
    (h : ∀ j ≤ k, rawMoment ν₁ j = rawMoment ν₂ j) :
    compMoment ν₁ k = compMoment ν₂ k ∧
      compMoment ν₁ (k + 1) - (-1 : ℝ) ^ (k + 1) * rawMoment ν₁ (k + 1) =
        compMoment ν₂ (k + 1) - (-1 : ℝ) ^ (k + 1) * rawMoment ν₂ (k + 1) := by
  have hexp : ∀ (ρ : Measure UnitIoo) [IsProbabilityMeasure ρ] (m : ℕ),
      compMoment ρ m = ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * rawMoment ρ j := by
    intro ρ _ m
    unfold compMoment rawMoment
    have hfun : (fun z : UnitIoo ↦ (1 - (z : ℝ)) ^ m) =
        fun z : UnitIoo ↦ ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * (z : ℝ) ^ j := by
      funext z
      rw [sub_eq_add_neg, add_comm (1 : ℝ) (-(z : ℝ)), add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hfun, integral_finsetSum _ fun j _ ↦ (integrable_unitIoo_pow ρ j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
  have h1 : compMoment ν₁ k = compMoment ν₂ k := by
    rw [hexp ν₁ k, hexp ν₂ k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have h2 : compMoment ν₁ (k + 1) - (-1 : ℝ) ^ (k + 1) * rawMoment ν₁ (k + 1) =
      compMoment ν₂ (k + 1) - (-1 : ℝ) ^ (k + 1) * rawMoment ν₂ (k + 1) := by
    rw [hexp ν₁ (k + 1), hexp ν₂ (k + 1),
      Finset.sum_range_succ (f := fun j ↦ (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * rawMoment ν₁ j),
      Finset.sum_range_succ (f := fun j ↦ (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * rawMoment ν₂ j),
      Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  exact ⟨h1, h2⟩

private theorem rawMoment_eq_of_invariant {μ ν μ' ν' : Measure UnitIoo}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν)
    (hinv' : (μ'.prod ν').map (augmentationMap swF) = μ'.prod ν')
    (hm1 : rawMoment ν 1 = rawMoment ν' 1)
    (hm2 : rawMoment ν 2 = rawMoment ν' 2) :
    (∀ k : ℕ, rawMoment ν k = rawMoment ν' k) ∧
      (∀ k : ℕ, rawMoment μ k = rawMoment μ' k) := by
  have hu_all : ∀ k : ℕ, rawMoment ν k = rawMoment ν' k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | k
      · rw [rawMoment_zero, rawMoment_zero]
      · exact hm1
      · exact hm2
      · have hle : ∀ j ≤ k + 2, rawMoment ν j = rawMoment ν' j := fun j hj ↦ ih j (by omega)
        have hcomp := compMoment_congr_of_rawMoment_eq hle
        have hu_k2 : rawMoment ν (k + 2) = rawMoment ν' (k + 2) := hle (k + 2) le_rfl
        have hu1_pos : 0 < rawMoment ν 1 := rawMoment_pos ν 1
        have hu_k2_pos : 0 < rawMoment ν (k + 2) := rawMoment_pos ν (k + 2)
        have hx1 : rawMoment μ 1 = rawMoment μ' 1 := by
          have e1 := moment_eq_k00 hinv 1
          have e1' := moment_eq_k00 hinv' 1
          rw [compMoment_one] at e1
          rw [compMoment_one] at e1'
          rw [hm1] at e1
          have hmul : rawMoment ν' 1 * rawMoment μ 1 = rawMoment ν' 1 * rawMoment μ' 1 := by
            rw [e1, ← e1']
          exact mul_left_cancel₀ (hm1 ▸ hu1_pos).ne' hmul
        have hxk2 : rawMoment μ (k + 2) = rawMoment μ' (k + 2) := by
          have ek := moment_eq_k00 hinv (k + 2)
          have ek' := moment_eq_k00 hinv' (k + 2)
          have hmul : rawMoment ν' (k + 2) * rawMoment μ (k + 2) =
              rawMoment ν' (k + 2) * rawMoment μ' (k + 2) := by
            nth_rewrite 1 [← hu_k2]
            rw [ek, hcomp.1, ← ek']
          exact mul_left_cancel₀ (hu_k2 ▸ hu_k2_pos).ne' hmul
        have hrec := moment_eq_k10 hinv (k + 2)
        have hrec' := moment_eq_k10 hinv' (k + 2)
        set s := compMoment ν (k + 3) - (-1 : ℝ) ^ (k + 3) * rawMoment ν (k + 3)
        set s' := compMoment ν' (k + 3) - (-1 : ℝ) ^ (k + 3) * rawMoment ν' (k + 3)
        have hs : s = s' := hcomp.2
        have hlin : (rawMoment μ (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ 1) *
              rawMoment ν (k + 3) =
            rawMoment μ (k + 2) * rawMoment ν (k + 2) -
              rawMoment μ 1 * (compMoment ν (k + 2) - s) := by
          have hs_eq : compMoment ν (k + 3) = s + (-1 : ℝ) ^ (k + 3) * rawMoment ν (k + 3) := by
            dsimp [s]
            ring
          rw [hs_eq] at hrec
          have hpow : (-1 : ℝ) ^ (k + 3) = -((-1 : ℝ) ^ (k + 2)) := by
            rw [pow_succ]
            ring
          rw [hpow] at hrec
          linarith
        have hlin' : (rawMoment μ' (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ' 1) *
              rawMoment ν' (k + 3) =
            rawMoment μ' (k + 2) * rawMoment ν' (k + 2) -
              rawMoment μ' 1 * (compMoment ν' (k + 2) - s') := by
          have hs_eq : compMoment ν' (k + 3) =
              s' + (-1 : ℝ) ^ (k + 3) * rawMoment ν' (k + 3) := by
            dsimp [s']
            ring
          rw [hs_eq] at hrec'
          have hpow : (-1 : ℝ) ^ (k + 3) = -((-1 : ℝ) ^ (k + 2)) := by
            rw [pow_succ]
            ring
          rw [hpow] at hrec'
          linarith
        have hcoef_ne : rawMoment μ (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ 1 ≠ 0 := by
          have hlt : rawMoment μ (k + 2) < rawMoment μ 1 :=
            rawMoment_strictAnti μ (by omega : 1 < k + 2)
          have hpos : 0 < rawMoment μ (k + 2) := rawMoment_pos μ (k + 2)
          rcases Nat.even_or_odd (k + 2) with hev | hod
          · rw [hev.neg_one_pow, one_mul]
            linarith
          · rw [hod.neg_one_pow, neg_one_mul]
            linarith
        have hprod_eq : (rawMoment μ (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ 1) *
              rawMoment ν (k + 3) =
            (rawMoment μ (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ 1) *
              rawMoment ν' (k + 3) := by
          calc (rawMoment μ (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ 1) *
                rawMoment ν (k + 3)
              = rawMoment μ (k + 2) * rawMoment ν (k + 2) -
                  rawMoment μ 1 * (compMoment ν (k + 2) - s) := hlin
            _ = rawMoment μ' (k + 2) * rawMoment ν' (k + 2) -
                  rawMoment μ' 1 * (compMoment ν' (k + 2) - s') := by
                rw [hxk2, hu_k2, hx1, hcomp.1, hs]
            _ = (rawMoment μ' (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ' 1) *
                  rawMoment ν' (k + 3) := hlin'.symm
            _ = (rawMoment μ (k + 2) + (-1 : ℝ) ^ (k + 2) * rawMoment μ 1) *
                  rawMoment ν' (k + 3) := by rw [hxk2, hx1]
        exact mul_left_cancel₀ hcoef_ne hprod_eq
  refine ⟨hu_all, fun k ↦ ?_⟩
  rcases k with _ | k
  · rw [rawMoment_zero, rawMoment_zero]
  · have ek := moment_eq_k00 hinv (k + 1)
    have ek' := moment_eq_k00 hinv' (k + 1)
    have hcomp : compMoment ν (k + 1) = compMoment ν' (k + 1) :=
      (compMoment_congr_of_rawMoment_eq fun j _ ↦ hu_all j).1
    have hmul : rawMoment ν (k + 1) * rawMoment μ (k + 1) =
        rawMoment ν (k + 1) * rawMoment μ' (k + 1) := by
      rw [ek, hcomp, ← ek', hu_all (k + 1)]
    exact mul_left_cancel₀ (rawMoment_pos ν (k + 1)).ne' hmul

private theorem eq_of_forall_rawMoment_eq {ρ₁ ρ₂ : Measure UnitIoo}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (hmom : ∀ k : ℕ, rawMoment ρ₁ k = rawMoment ρ₂ k) :
    ρ₁ = ρ₂ := by
  have he : MeasurableEmbedding (Subtype.val : UnitIoo → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  refine he.map_injective ?_
  have hsupp : ∀ ρ : Measure UnitIoo, (ρ.map Subtype.val) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro ρ
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hpre : (Subtype.val : UnitIoo → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨z.2.1.le, z.2.2.le⟩
    rw [hpre, measure_empty]
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    (hsupp ρ₁) (hsupp ρ₂) fun k ↦ ?_
  have hmeas : Measurable (fun x : ℝ ↦ x ^ k) := by fun_prop
  rw [integral_map measurable_subtype_coe.aemeasurable hmeas.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable hmeas.aestronglyMeasurable]
  exact hmom k

/-- **Seshadri–Wesołowski characterization theorem.** Any product probability measure `μ ⊗ ν`
on `(0, 1) × (0, 1)` preserved by `augmentationMap swF` with `ν` non-Dirac is of the form
`unitIooBeta p q ⊗ unitIooBeta (p + q) p` for some `0 < p` and `0 < q`. -/
theorem seshadri_wesolowski_of_invariant
    {μ ν : Measure UnitIoo} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν)
    (hν : ∀ u₀ : UnitIoo, ν ≠ Measure.dirac u₀) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ μ = unitIooBeta p q ∧ ν = unitIooBeta (p + q) p := by
  set u₁ := rawMoment ν 1
  set u₂ := rawMoment ν 2
  set x₁ := rawMoment μ 1
  have hx₁_pos : 0 < x₁ := rawMoment_pos μ 1
  have hx₁_lt : x₁ < 1 := rawMoment_lt_one μ le_rfl
  have hu₁_pos : 0 < u₁ := rawMoment_pos ν 1
  have hu₁_lt : u₁ < 1 := rawMoment_lt_one ν le_rfl
  have he1 : u₁ * x₁ = 1 - u₁ := by
    have hm := moment_eq_k00 hinv 1
    rwa [compMoment_one] at hm
  have hu₁_low : 1 / 2 < u₁ := by
    have hlt : 1 - u₁ < u₁ := by
      calc 1 - u₁ = u₁ * x₁ := he1.symm
        _ < u₁ * 1 := mul_lt_mul_of_pos_left hx₁_lt hu₁_pos
        _ = u₁ := mul_one u₁
    linarith
  have hu₂_lt : u₂ < u₁ := rawMoment_strictAnti ν (by omega : 1 < 2)
  have hu₂_ge : u₁ ^ 2 ≤ u₂ := rawMoment_sq_le_two ν
  have hu₂_low : u₁ ^ 2 < u₂ := by
    rcases hu₂_ge.eq_or_lt with heq | hlt
    · exfalso
      obtain ⟨u₀, hu₀⟩ := dirac_of_rawMoment_two_eq heq.symm
      exact hν u₀ hu₀
    · exact hlt
  obtain ⟨hp, hq, hm1, hm2⟩ := beta_moment_match hu₁_low hu₁_lt hu₂_low hu₂_lt
  set p := (u₁ - u₂) * (1 - u₁) / (u₂ - u₁ ^ 2)
  set q := (2 * u₁ - 1) * (u₁ - u₂) / (u₂ - u₁ ^ 2)
  let _ := isProbabilityMeasure_unitIooBeta hp hq
  let _ := isProbabilityMeasure_unitIooBeta (add_pos hp hq) hp
  have hmom := rawMoment_eq_of_invariant hinv (map_augmentationMap_swF_beta hp hq)
    hm1.symm hm2.symm
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · exact eq_of_forall_rawMoment_eq hmom.2
  · exact eq_of_forall_rawMoment_eq hmom.1

/-- For an invariant product probability measure `μ ⊗ ν` under `augmentationMap swF`, `μ` is a
Dirac mass if and only if `ν` is a Dirac mass. -/
theorem dirac_fst_iff_dirac_snd_of_invariant
    {μ ν : Measure UnitIoo} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν) :
    (∃ x₀ : UnitIoo, μ = Measure.dirac x₀) ↔ (∃ u₀ : UnitIoo, ν = Measure.dirac u₀) := by
  have he1 : rawMoment ν 1 * rawMoment μ 1 = 1 - rawMoment ν 1 := by
    have hm := moment_eq_k00 hinv 1
    rwa [compMoment_one] at hm
  have he2 : rawMoment ν 2 * rawMoment μ 2 = 1 - 2 * rawMoment ν 1 + rawMoment ν 2 := by
    have hm := moment_eq_k00 hinv 2
    rwa [compMoment_two] at hm
  have hu₁_pos : 0 < rawMoment ν 1 := rawMoment_pos ν 1
  have hx₁_lt : rawMoment μ 1 < 1 := rawMoment_lt_one μ le_rfl
  have hu₁_half : 1 / 2 < rawMoment ν 1 := by
    have hlt : 1 - rawMoment ν 1 < rawMoment ν 1 := by
      calc 1 - rawMoment ν 1 = rawMoment ν 1 * rawMoment μ 1 := he1.symm
        _ < rawMoment ν 1 * 1 := mul_lt_mul_of_pos_left hx₁_lt hu₁_pos
        _ = rawMoment ν 1 := mul_one _
    linarith
  constructor
  · rintro ⟨x₀, rfl⟩
    have hx_sq : rawMoment (Measure.dirac x₀) 2 = rawMoment (Measure.dirac x₀) 1 ^ 2 := by
      simp [rawMoment]
    rw [hx_sq] at he2
    have h1 : rawMoment ν 2 * rawMoment (Measure.dirac x₀) 1 ^ 2 * rawMoment ν 1 ^ 2 =
        (1 - 2 * rawMoment ν 1 + rawMoment ν 2) * rawMoment ν 1 ^ 2 :=
      congrArg (· * rawMoment ν 1 ^ 2) he2
    have h2 : rawMoment ν 2 * (1 - rawMoment ν 1) ^ 2 =
        (1 - 2 * rawMoment ν 1 + rawMoment ν 2) * rawMoment ν 1 ^ 2 := by
      have hlhs : rawMoment ν 2 * rawMoment (Measure.dirac x₀) 1 ^ 2 * rawMoment ν 1 ^ 2 =
          rawMoment ν 2 * (1 - rawMoment ν 1) ^ 2 := by
        calc rawMoment ν 2 * rawMoment (Measure.dirac x₀) 1 ^ 2 * rawMoment ν 1 ^ 2
            = rawMoment ν 2 * (rawMoment ν 1 * rawMoment (Measure.dirac x₀) 1) ^ 2 := by ring
          _ = rawMoment ν 2 * (1 - rawMoment ν 1) ^ 2 := by rw [he1]
      exact hlhs.symm.trans h1
    have hmul : rawMoment ν 2 * (1 - 2 * rawMoment ν 1) =
        rawMoment ν 1 ^ 2 * (1 - 2 * rawMoment ν 1) := by
      linarith
    have hne : 1 - 2 * rawMoment ν 1 ≠ 0 := by linarith
    exact dirac_of_rawMoment_two_eq (mul_right_cancel₀ hne hmul)
  · rintro ⟨u₀, rfl⟩
    have hu_sq : rawMoment (Measure.dirac u₀) 2 = rawMoment (Measure.dirac u₀) 1 ^ 2 := by
      simp [rawMoment]
    rw [hu_sq] at he2
    have hmul : rawMoment (Measure.dirac u₀) 1 ^ 2 * rawMoment μ 2 =
        rawMoment (Measure.dirac u₀) 1 ^ 2 * rawMoment μ 1 ^ 2 := by
      calc rawMoment (Measure.dirac u₀) 1 ^ 2 * rawMoment μ 2
          = 1 - 2 * rawMoment (Measure.dirac u₀) 1 + rawMoment (Measure.dirac u₀) 1 ^ 2 := he2
        _ = (1 - rawMoment (Measure.dirac u₀) 1) ^ 2 := by ring
        _ = (rawMoment (Measure.dirac u₀) 1 * rawMoment μ 1) ^ 2 := by rw [he1]
        _ = rawMoment (Measure.dirac u₀) 1 ^ 2 * rawMoment μ 1 ^ 2 := by ring
    exact dirac_of_rawMoment_two_eq (mul_left_cancel₀ (pow_ne_zero 2 hu₁_pos.ne') hmul)

/-- Left non-Dirac variant of the Seshadri–Wesołowski characterization theorem: assuming `μ` is
non-Dirac also forces `μ ⊗ ν = unitIooBeta p q ⊗ unitIooBeta (p + q) p`. -/
theorem seshadri_wesolowski_of_invariant_left
    {μ ν : Measure UnitIoo} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap swF) = μ.prod ν)
    (hμ : ∀ x₀ : UnitIoo, μ ≠ Measure.dirac x₀) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ μ = unitIooBeta p q ∧ ν = unitIooBeta (p + q) p := by
  have hν : ∀ u₀ : UnitIoo, ν ≠ Measure.dirac u₀ := by
    intro u₀ hu₀
    obtain ⟨x₀, hx₀⟩ := (dirac_fst_iff_dirac_snd_of_invariant hinv).mpr ⟨u₀, hu₀⟩
    exact hμ x₀ hx₀
  exact seshadri_wesolowski_of_invariant hinv hν

end Characterization

/-! ### Dirac fixed-point counterexample -/

section Counterexample

/-- The point-mass pair `δ_{1/2} ⊗ δ_{2/3}` is preserved by `augmentationMap swF`, showing that
the non-Dirac assumption in the Seshadri–Wesołowski characterization is sharp. -/
theorem seshadri_wesolowski_dirac_counterexample :
    let μ₀ : Measure UnitIoo := Measure.dirac ⟨1 / 2, by norm_num⟩
    let ν₀ : Measure UnitIoo := Measure.dirac ⟨2 / 3, by norm_num⟩
    (μ₀.prod ν₀).map (augmentationMap swF) = μ₀.prod ν₀ ∧
      ∀ p q : ℝ, 0 < p → 0 < q → ν₀ ≠ unitIooBeta (p + q) p := by
  intro μ₀ ν₀
  set x₀ : UnitIoo := ⟨1 / 2, by norm_num⟩
  set u₀ : UnitIoo := ⟨2 / 3, by norm_num⟩
  have hfix : augmentationMap swF (x₀, u₀) = (x₀, u₀) := by
    rw [augmentationMap_apply]
    ext
    · simp only [coe_swF, x₀, u₀]
      norm_num
    · rw [coe_augmentationFun_swF]
      simp only [x₀, u₀]
      norm_num
  refine ⟨?_, fun p q _ _ heq ↦ unitIooBeta_ne_dirac (p + q) p u₀ heq.symm⟩
  rw [Measure.dirac_prod_dirac, Measure.map_dirac' measurable_augmentationMap_swF, hfix]

end Counterexample

end Papers.arxiv_2408_08646
