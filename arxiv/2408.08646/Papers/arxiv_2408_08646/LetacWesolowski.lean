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
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# The Matsumoto–Yor Involution and Letac–Wesołowski Characterization

This module formalizes Example 1 and the Letac–Wesołowski characterization referenced in Example 4
of Piccioni and Wesołowski (`arXiv:2408.08646`):

1. **Positive-real GIG and Gamma distributions**: `posRealGIG α lam` and `posRealGamma α lam` on
   `PosReal = Set.Ioi (0 : ℝ)`, matching `GIG(-α, √(2λ), √(2λ))` and `Gamma(α, λ)`.
2. **Example 1 (Matsumoto–Yor IP property and kernel reversibility)**:
   `map_augmentationMap_myF_gig_gamma`, `randFunKernel_myF_apply_eq`, and
   `isReversible_randFunKernel_myF_gig_gamma`.
3. **Letac–Wesołowski characterization**: `letac_wesolowski_of_invariant` proves via Laplace
   transforms, dominated differentiation, and Laplace-transform determinacy that if `μ` and `ν`
   are probability measures on `PosReal` whose product is preserved by `augmentationMap myF` and
   `ν` is non-Dirac, then `ν = posRealGamma α lam` and `μ = posRealGIG α lam` for some
   `α, lam > 0`.
4. **Dirac fixed-point witness**: `example4_dirac_counterexample` exhibits `μ₀ = δ_{1/2}` and
   `ν₀ = δ_{3/2}` preserving `μ₀.prod ν₀` under `augmentationMap myF` while `ν₀` is not Gamma.

## Main declarations

* `Papers.arxiv_2408_08646.measurable_myF`,
  `Papers.arxiv_2408_08646.measurable_augmentationFun_myF`,
  `Papers.arxiv_2408_08646.measurable_augmentationMap_myF`
* `Papers.arxiv_2408_08646.posRealGIG`, `Papers.arxiv_2408_08646.posRealGamma`,
  `Papers.arxiv_2408_08646.isProbabilityMeasure_posRealGIG`,
  `Papers.arxiv_2408_08646.isProbabilityMeasure_posRealGamma`,
  `Papers.arxiv_2408_08646.posRealGamma_ne_dirac`
* `Papers.arxiv_2408_08646.map_augmentationMap_myF_gig_gamma`,
  `Papers.arxiv_2408_08646.randFunKernel_myF_apply_eq`,
  `Papers.arxiv_2408_08646.randFunKernel_myF_real_apply_eq`,
  `Papers.arxiv_2408_08646.isReversible_randFunKernel_myF_gig_gamma`
* `Papers.arxiv_2408_08646.letac_wesolowski_of_invariant`
* `Papers.arxiv_2408_08646.example4_dirac_counterexample`

## Source correspondence

* Section 1, Example 1: `posRealGIG`, `posRealGamma`, `map_augmentationMap_myF_gig_gamma`,
  `randFunKernel_myF_apply_eq`, `isReversible_randFunKernel_myF_gig_gamma`.
* Section 3, Example 4: `letac_wesolowski_of_invariant`, `example4_dirac_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2408_08646

/-! ### Measurability of the Matsumoto–Yor maps and measures on `PosReal` -/

section PosRealMeasures

/-- Measurability of the Matsumoto–Yor forward map `myF : PosReal × PosReal → PosReal`. -/
@[fun_prop]
theorem measurable_myF : Measurable myF := by
  have heq : (fun p : PosReal × PosReal ↦ (myF p : ℝ)) =
      fun p ↦ 1 / ((p.1 : ℝ) + (p.2 : ℝ)) := funext coe_myF
  have hm : Measurable (fun p : PosReal × PosReal ↦ (myF p : ℝ)) := by rw [heq]; fun_prop
  exact hm.subtype_mk

/-- Measurability of the Matsumoto–Yor augmentation `augmentationFun myF`. -/
@[fun_prop]
theorem measurable_augmentationFun_myF : Measurable (augmentationFun myF) := by
  have heq : (fun p : PosReal × PosReal ↦ (augmentationFun myF p).1) =
      fun p ↦ 1 / p.1.1 - 1 / (p.1.1 + p.2.1) := by
    ext ⟨x, u⟩; exact coe_augmentationFun_myF x u
  have hm : Measurable (fun p : PosReal × PosReal ↦ (augmentationFun myF p).1) := by
    rw [heq]; fun_prop
  exact hm.subtype_mk

/-- Measurability of the Matsumoto–Yor involution `augmentationMap myF`. -/
@[fun_prop]
theorem measurable_augmentationMap_myF : Measurable (augmentationMap myF) := by
  have hfun : augmentationMap myF = fun p ↦ (myF p, augmentationFun myF p) :=
    funext (augmentationMap_apply myF)
  exact hfun ▸ measurable_myF.prodMk measurable_augmentationFun_myF

/-- Generalized inverse Gaussian law on `PosReal` corresponding to `GIG(-α, √(2λ), √(2λ))`. -/
noncomputable def posRealGIG (α lam : ℝ) : Measure PosReal :=
  Measure.comap Subtype.val (gigMeasure (-α) (2 * lam) (2 * lam))

/-- Definitional expansion of `posRealGIG`. -/
theorem posRealGIG_def (α lam : ℝ) :
    posRealGIG α lam = Measure.comap Subtype.val (gigMeasure (-α) (2 * lam) (2 * lam)) := rfl

/-- Gamma law on `PosReal` with shape `α` and rate `lam`. -/
noncomputable def posRealGamma (α lam : ℝ) : Measure PosReal :=
  Measure.comap Subtype.val (gammaMeasure α lam)

/-- Definitional expansion of `posRealGamma`. -/
theorem posRealGamma_def (α lam : ℝ) :
    posRealGamma α lam = Measure.comap Subtype.val (gammaMeasure α lam) := rfl

/-- Pushing `posRealGIG α lam` forward along `Subtype.val` recovers
`gigMeasure (-α) (2 * lam) (2 * lam)`. -/
@[simp]
theorem map_val_posRealGIG (α lam : ℝ) :
    (posRealGIG α lam).map Subtype.val = gigMeasure (-α) (2 * lam) (2 * lam) := by
  rw [posRealGIG_def, map_comap_subtype_coe measurableSet_Ioi,
    Measure.restrict_eq_self_of_ae_mem (ae_pos_gigMeasure (-α) (2 * lam) (2 * lam))]

/-- Pushing `posRealGamma α lam` forward along `Subtype.val` recovers `gammaMeasure α lam`. -/
@[simp]
theorem map_val_posRealGamma (α lam : ℝ) :
    (posRealGamma α lam).map Subtype.val = gammaMeasure α lam := by
  rw [posRealGamma_def, map_comap_subtype_coe measurableSet_Ioi,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_gammaMeasure α lam)]

/-- For any `α : ℝ` and `0 < lam`, `posRealGIG α lam` is a probability measure. -/
theorem isProbabilityMeasure_posRealGIG (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (posRealGIG α lam) := by
  have _ : IsProbabilityMeasure (gigMeasure (-α) (2 * lam) (2 * lam)) :=
    isProbabilityMeasure_gigMeasure (-α) (by linarith) (by linarith)
  refine ⟨?_⟩
  have h1 : (posRealGIG α lam).map Subtype.val Set.univ = 1 := by
    rw [map_val_posRealGIG, measure_univ]
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at h1

/-- For `0 < α` and `0 < lam`, `posRealGamma α lam` is a probability measure. -/
theorem isProbabilityMeasure_posRealGamma {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsProbabilityMeasure (posRealGamma α lam) := by
  have _ : IsProbabilityMeasure (gammaMeasure α lam) := isProbabilityMeasure_gammaMeasure hα hlam
  refine ⟨?_⟩
  have h1 : (posRealGamma α lam).map Subtype.val Set.univ = 1 := by
    rw [map_val_posRealGamma, measure_univ]
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at h1

/-- Every `posRealGIG α lam` has null singletons. -/
instance (α lam : ℝ) : NullSingletonClass (posRealGIG α lam) := ⟨fun u ↦ by
  have hpre : (Subtype.val : PosReal → ℝ) ⁻¹' {(u : ℝ)} = {u} := by ext v; simp [Subtype.ext_iff]
  rw [← hpre, ← Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
    map_val_posRealGIG]; exact measure_singleton (u : ℝ)⟩

/-- Every `posRealGamma α lam` has null singletons. -/
instance (α lam : ℝ) : NullSingletonClass (posRealGamma α lam) := ⟨fun u ↦ by
  have hpre : (Subtype.val : PosReal → ℝ) ⁻¹' {(u : ℝ)} = {u} := by ext v; simp [Subtype.ext_iff]
  rw [← hpre, ← Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
    map_val_posRealGamma]; exact measure_singleton (u : ℝ)⟩

/-- No `posRealGamma α lam` equals a Dirac measure on `PosReal`. -/
theorem posRealGamma_ne_dirac (α lam : ℝ) (u₀ : PosReal) :
    posRealGamma α lam ≠ Measure.dirac u₀ := by
  intro heq; have h0 : posRealGamma α lam {u₀} = 0 := measure_singleton u₀
  rw [heq, Measure.dirac_apply_of_mem (Set.mem_singleton u₀)] at h0; exact one_ne_zero h0

end PosRealMeasures

/-! ### Example 1: Matsumoto–Yor IP property and kernel reversibility -/

section MatsumotoYorInvariance

private noncomputable def myHR (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / (p.1 + p.2), 1 / p.1 - 1 / (p.1 + p.2))

private lemma myHR_mem_Ioi {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    myHR p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  refine ⟨div_pos one_pos (add_pos hp.1 hp.2), ?_⟩
  change 0 < 1 / p.1 - 1 / (p.1 + p.2)
  rw [sub_pos]; exact one_div_lt_one_div_of_lt hp.1 (lt_add_of_pos_right p.1 hp.2)

private lemma myHR_involutiveOn {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) : myHR (myHR p) = p := by
  have hxu : p.1 + p.2 ≠ 0 := (add_pos hp.1 hp.2).ne'
  have hsum : 1 / (p.1 + p.2) + (1 / p.1 - 1 / (p.1 + p.2)) = 1 / p.1 := by ring
  ext <;> simp only [myHR, hsum]
  · field_simp [hxu]
  · have hy : 1 / (p.1 + p.2) ≠ 0 := (div_pos one_pos (add_pos hp.1 hp.2)).ne'
    field_simp [hxu, hp.1.ne', hy]; ring

private lemma myHR_image_Ioi :
    myHR '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
  Set.Subset.antisymm (fun _ ⟨_, hp, hq⟩ ↦ hq ▸ myHR_mem_Ioi hp)
    fun p hp ↦ ⟨myHR p, myHR_mem_Ioi hp, myHR_involutiveOn hp⟩

private lemma myHR_injOn : Set.InjOn myHR (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  fun p hp q hq hpq ↦ by rw [← myHR_involutiveOn hp, ← myHR_involutiveOn hq, hpq]

private noncomputable def myHRDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-((p.1 + p.2) ^ 2)⁻¹, -((p.1 + p.2) ^ 2)⁻¹;
      -(p.1 ^ 2)⁻¹ + ((p.1 + p.2) ^ 2)⁻¹, ((p.1 + p.2) ^ 2)⁻¹]).toContinuousLinearMap

private lemma hasFDerivAt_myHR {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    HasFDerivAt myHR (myHRDeriv p) p := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hinv_sum : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.2)⁻¹)
      ((-((p.1 + p.2) ^ 2)⁻¹) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasDerivAt_inv (add_pos hp.1 hp.2).ne').comp_hasFDerivAt p (hfst.add hsnd)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
  have hinv_fst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1⁻¹)
      ((-(p.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasDerivAt_inv hp.1.ne').comp_hasFDerivAt p hfst).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
  have heq : myHR = fun q : ℝ × ℝ ↦ ((q.1 + q.2)⁻¹, q.1⁻¹ - (q.1 + q.2)⁻¹) := by
    ext q <;> simp [myHR, one_div]
  rw [heq]
  refine (hinv_sum.prodMk (hinv_fst.sub hinv_sum)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
  unfold myHRDeriv; rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp; ring

private lemma det_myHRDeriv (p : ℝ × ℝ) :
    (myHRDeriv p).det = -(p.1 ^ 2 * (p.1 + p.2) ^ 2)⁻¹ := by
  unfold myHRDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  rw [mul_inv]; ring

private lemma map_myHR_withDensity :
    Measure.map myHR ((volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))).withDensity
        fun p ↦ ENNReal.ofReal (p.1 ^ 2 * (p.1 + p.2) ^ 2)⁻¹) =
      volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have heq : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ 2 * (p.1 + p.2) ^ 2)⁻¹) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))]
      fun p ↦ ENNReal.ofReal |(myHRDeriv p).det| := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rw [det_myHRDeriv, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos (sq_pos_of_pos hp.1)
      (sq_pos_of_pos (add_pos hp.1 hp.2))))]
  rw [withDensity_congr_ae heq]
  nth_rw 2 [← myHR_image_Ioi]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    (measurableSet_Ioi.prod measurableSet_Ioi).nullMeasurableSet
    (fun p hp ↦ (hasFDerivAt_myHR hp).hasFDerivWithinAt) myHR_injOn

private lemma gig_gamma_density_real {α lam x u : ℝ} (hlam : 0 < lam) (hx : 0 < x) (hu : 0 < u) :
    (x ^ 2 * (x + u) ^ 2)⁻¹ *
        (gigPDFReal (-α) (2 * lam) (2 * lam) (1 / (x + u)) *
          gammaPDFReal α lam (1 / x - 1 / (x + u))) =
      gigPDFReal (-α) (2 * lam) (2 * lam) x * gammaPDFReal α lam u := by
  have hxu : 0 < x + u := add_pos hx hu
  have hv : 0 < 1 / x - 1 / (x + u) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hx (lt_add_of_pos_right x hu))
  have h2lam : 0 < 2 * lam := by linarith
  have hv_eq : 1 / x - 1 / (x + u) = u / (x * (x + u)) := by field_simp [hx.ne', hxu.ne']; ring
  rw [gigPDFReal_of_pos (-α) h2lam h2lam (div_pos one_pos hxu),
    gigPDFReal_of_pos (-α) h2lam h2lam hx, TauCeti.Probability.gammaPDFReal_of_nonneg hv.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hu.le, hv_eq]
  have hexp : -((2 * lam) * (1 / (x + u)) + (2 * lam) / (1 / (x + u))) / 2 +
      -(lam * (u / (x * (x + u)))) = -((2 * lam) * x + (2 * lam) / x) / 2 + -(lam * u) := by
    field_simp [hx.ne', hxu.ne']; ring
  have hrpow : (x ^ 2 * (x + u) ^ 2)⁻¹ *
      ((1 / (x + u)) ^ (-α - 1) * (u / (x * (x + u))) ^ (α - 1)) =
      x ^ (-α - 1) * u ^ (α - 1) := by
    rw [one_div, Real.inv_rpow hxu.le, Real.div_rpow hu.le (mul_pos hx hxu).le,
      Real.mul_rpow hx.le hxu.le, mul_inv]
    have hx_pow : (x ^ 2)⁻¹ * (x ^ (α - 1))⁻¹ = x ^ (-α - 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, ← Real.rpow_neg hx.le,
        ← Real.rpow_add hx]; congr 1; norm_num; ring
    have hxu_pow : ((x + u) ^ 2)⁻¹ * ((x + u) ^ (-α - 1))⁻¹ * ((x + u) ^ (α - 1))⁻¹ = 1 := by
      rw [← Real.rpow_natCast (x + u) 2, ← Real.rpow_neg hxu.le, ← Real.rpow_neg hxu.le,
        ← Real.rpow_neg hxu.le, ← Real.rpow_add hxu, ← Real.rpow_add hxu]
      have hex : -((2 : ℕ) : ℝ) + -(-α - 1) + -(α - 1) = 0 := by norm_num; ring
      rw [hex, Real.rpow_zero]
    calc
      (x ^ 2)⁻¹ * ((x + u) ^ 2)⁻¹ * (((x + u) ^ (-α - 1))⁻¹ *
          (u ^ (α - 1) / (x ^ (α - 1) * (x + u) ^ (α - 1))))
          = ((x ^ 2)⁻¹ * (x ^ (α - 1))⁻¹) *
              (((x + u) ^ 2)⁻¹ * ((x + u) ^ (-α - 1))⁻¹ * ((x + u) ^ (α - 1))⁻¹) *
              u ^ (α - 1) := by ring
      _ = x ^ (-α - 1) * u ^ (α - 1) := by rw [hx_pow, hxu_pow, mul_one]
  calc
    (x ^ 2 * (x + u) ^ 2)⁻¹ *
        ((1 / (x + u)) ^ (-α - 1) * Real.exp (-((2 * lam) * (1 / (x + u)) +
            (2 * lam) / (1 / (x + u))) / 2) / gigNormConst (-α) (2 * lam) (2 * lam) *
          (lam ^ α / Real.Gamma α * (u / (x * (x + u))) ^ (α - 1) *
            Real.exp (-(lam * (u / (x * (x + u)))))))
        = (lam ^ α / Real.Gamma α / gigNormConst (-α) (2 * lam) (2 * lam)) *
            ((x ^ 2 * (x + u) ^ 2)⁻¹ *
              ((1 / (x + u)) ^ (-α - 1) * (u / (x * (x + u))) ^ (α - 1))) *
            Real.exp (-((2 * lam) * (1 / (x + u)) + (2 * lam) / (1 / (x + u))) / 2 +
              -(lam * (u / (x * (x + u))))) := by rw [Real.exp_add]; ring
    _ = (lam ^ α / Real.Gamma α / gigNormConst (-α) (2 * lam) (2 * lam)) *
            (x ^ (-α - 1) * u ^ (α - 1)) *
            Real.exp (-((2 * lam) * x + (2 * lam) / x) / 2 + -(lam * u)) := by rw [hrpow, hexp]
    _ = x ^ (-α - 1) * Real.exp (-((2 * lam) * x + (2 * lam) / x) / 2) /
            gigNormConst (-α) (2 * lam) (2 * lam) *
          (lam ^ α / Real.Gamma α * u ^ (α - 1) * Real.exp (-(lam * u))) := by
        rw [Real.exp_add]; ring

private lemma map_myHR_gig_gamma {α lam : ℝ} (hlam : 0 < lam) :
    ((gigMeasure (-α) (2 * lam) (2 * lam)).prod (gammaMeasure α lam)).map myHR =
      (gigMeasure (-α) (2 * lam) (2 * lam)).prod (gammaMeasure α lam) := by
  let h : ℝ × ℝ → ℝ≥0∞ := fun p ↦ gigPDF (-α) (2 * lam) (2 * lam) p.1 * gammaPDF α lam p.2
  have hh_meas : Measurable h :=
    ((measurable_gigPDF (-α) (2 * lam) (2 * lam)).comp measurable_fst).mul
      ((TauCeti.Probability.measurable_gammaPDF α lam).comp measurable_snd)
  have hprod : (gigMeasure (-α) (2 * lam) (2 * lam)).prod (gammaMeasure α lam) =
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))).withDensity h := by
    rw [gigMeasure_eq_withDensity_restrict_Ioi,
      TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      prod_withDensity (measurable_gigPDF _ _ _) (TauCeti.Probability.measurable_gammaPDF _ _),
      Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ)), ← Measure.volume_eq_prod ℝ ℝ]
  rw [hprod]
  refine Measure.map_withDensity_eq_withDensity (by unfold myHR; fun_prop) (by fun_prop) hh_meas
    map_myHR_withDensity ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  simp only [h, myHR, gigPDF_eq_ofReal, gammaPDF]
  rw [← ENNReal.ofReal_mul (gigPDFReal_nonneg _ _ _ _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (p.1 ^ 2 * (p.1 + p.2) ^ 2)⁻¹),
    ← ENNReal.ofReal_mul (gigPDFReal_nonneg _ _ _ _)]
  exact congrArg ENNReal.ofReal (gig_gamma_density_real hlam hp.1 hp.2)

/-- For `α, lam > 0`, the Matsumoto–Yor involution `augmentationMap myF` preserves
`(posRealGIG α lam).prod (posRealGamma α lam)` on `PosReal × PosReal`. -/
theorem map_augmentationMap_myF_gig_gamma {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ((posRealGIG α lam).prod (posRealGamma α lam)).map (augmentationMap myF) =
      (posRealGIG α lam).prod (posRealGamma α lam) := by
  let _ : IsProbabilityMeasure (posRealGIG α lam) := isProbabilityMeasure_posRealGIG α hlam
  let _ : IsProbabilityMeasure (posRealGamma α lam) := isProbabilityMeasure_posRealGamma hα hlam
  let e : PosReal → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have he2 : MeasurableEmbedding (Prod.map e e) := he.prodMap he
  refine he2.map_injective ?_
  have hcomm : Prod.map e e ∘ augmentationMap myF = myHR ∘ Prod.map e e := by
    ext ⟨x, u⟩ <;> simp [e, myHR, augmentationMap_apply, coe_myF, coe_augmentationFun_myF]
  rw [Measure.map_map he2.measurable measurable_augmentationMap_myF, hcomm,
    ← Measure.map_map (by unfold myHR; fun_prop) he2.measurable,
    ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    map_val_posRealGIG, map_val_posRealGamma]
  exact map_myHR_gig_gamma hlam

private lemma set_image_val_preimage_myF (x : PosReal) (A : Set PosReal) :
    Subtype.val '' {u : PosReal | myF (x, u) ∈ A} =
      {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)} := by
  ext y
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨u.2, myF (x, u), hu, coe_myF (x, u)⟩,
    fun ⟨hy, z, hzA, hzy⟩ ↦ ⟨⟨y, hy⟩, ?_, rfl⟩⟩
  have heq : myF (x, (⟨y, hy⟩ : PosReal)) = z :=
    Subtype.ext ((coe_myF (x, (⟨y, hy⟩ : PosReal))).trans hzy.symm)
  change myF (x, (⟨y, hy⟩ : PosReal)) ∈ A; rwa [heq]

/-- Explicit integral formula for the Matsumoto–Yor transition kernel. -/
theorem randFunKernel_myF_apply_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {A : Set PosReal} (hA : MeasurableSet A) (x : PosReal) :
    (randFunKernel myF measurable_myF (posRealGamma α lam) x) A =
      ENNReal.ofReal (∫ y in {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)},
        gammaPDFReal α lam y) := by
  let _ : IsProbabilityMeasure (posRealGamma α lam) := isProbabilityMeasure_posRealGamma hα hlam
  have hB : MeasurableSet {u : PosReal | myF (x, u) ∈ A} :=
    (measurable_myF.comp (measurable_const.prodMk measurable_id)) hA
  have hS : MeasurableSet {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)} := by
    rw [← set_image_val_preimage_myF x A]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image' hB
  rw [randFunKernel_apply_mem myF measurable_myF (posRealGamma α lam) hA x]
  have hpre : Subtype.val ⁻¹' {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)} =
      {u : PosReal | myF (x, u) ∈ A} := by
    rw [← set_image_val_preimage_myF x A, Subtype.val_injective.preimage_image]
  rw [← hpre, ← Measure.map_apply measurable_subtype_coe hS, map_val_posRealGamma,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hS]
  exact (ofReal_integral_eq_lintegral_ofReal
    (TauCeti.Probability.integrable_gammaPDFReal hα hlam).integrableOn
    (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hα hlam))).symm

/-- Real-valued version of `randFunKernel_myF_apply_eq`. -/
theorem randFunKernel_myF_real_apply_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {A : Set PosReal} (hA : MeasurableSet A) (x : PosReal) :
    (randFunKernel myF measurable_myF (posRealGamma α lam) x).real A =
      ∫ y in {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)},
        gammaPDFReal α lam y := by
  rw [Measure.real, randFunKernel_myF_apply_eq hα hlam hA x, ENNReal.toReal_ofReal]
  refine setIntegral_nonneg ?_ fun y _ ↦ ProbabilityTheory.gammaPDFReal_nonneg hα hlam y
  rw [← set_image_val_preimage_myF x A]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image'
    ((measurable_myF.comp (measurable_const.prodMk measurable_id)) hA)

/-- Shifted-reciprocal form `A⁻¹ - x` of `randFunKernel_myF_apply_eq`. -/
theorem randFunKernel_myF_apply_eq_inv_sub {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {A : Set PosReal} (hA : MeasurableSet A) (x : PosReal) :
    (randFunKernel myF measurable_myF (posRealGamma α lam) x) A =
      ENNReal.ofReal (∫ y in {y : ℝ | ∃ v : PosReal,
          (⟨1 / (v : ℝ), div_pos one_pos v.2⟩ : PosReal) ∈ A ∧ y = (v : ℝ) - (x : ℝ)},
        gammaPDFReal α lam y) := by
  rw [randFunKernel_myF_apply_eq hα hlam hA x]; congr 1
  let S₁ : Set ℝ := {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)}
  let S₂ : Set ℝ := {y : ℝ | ∃ v : PosReal,
    (⟨1 / (v : ℝ), div_pos one_pos v.2⟩ : PosReal) ∈ A ∧ y = (v : ℝ) - (x : ℝ)}
  have hS₁ : MeasurableSet S₁ := by
    change MeasurableSet {y : ℝ | 0 < y ∧ ∃ z ∈ A, (z : ℝ) = 1 / ((x : ℝ) + y)}
    rw [← set_image_val_preimage_myF x A]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image'
      ((measurable_myF.comp (measurable_const.prodMk measurable_id)) hA)
  have hS₂ : MeasurableSet S₂ := by
    have hT : MeasurableSet (Ioi 0 ∩ (fun v : ℝ ↦ 1 / v) ⁻¹' (Subtype.val '' A)) :=
      measurableSet_Ioi.inter ((measurable_const.div measurable_id)
        ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image' hA))
    have hS₂_eq : S₂ = (fun y : ℝ ↦ y + (x : ℝ)) ⁻¹'
        (Ioi 0 ∩ (fun v : ℝ ↦ 1 / v) ⁻¹' (Subtype.val '' A)) := by
      ext y; constructor
      · rintro ⟨v, hvA, rfl⟩
        exact ⟨by simp [sub_add_cancel], ⟨1 / (v : ℝ), div_pos one_pos v.2⟩, hvA, by
          simp [show (v : ℝ) - (x : ℝ) + (x : ℝ) = (v : ℝ) by ring]⟩
      · rintro ⟨hyx, z, hzA, hzy⟩
        refine ⟨⟨y + (x : ℝ), hyx⟩, ?_, by ring⟩
        rwa [show (⟨1 / (y + (x : ℝ)), div_pos one_pos hyx⟩ : PosReal) = z from
          Subtype.ext hzy.symm]
    exact hS₂_eq ▸ (measurable_id.add_const (x : ℝ)) hT
  rw [← integral_indicator hS₁, ← integral_indicator hS₂]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy0
  rcases lt_or_gt_of_ne hy0 with hy | hy
  · rw [Set.indicator_of_notMem (fun (h : y ∈ S₁) ↦ hy.not_gt h.1)]
    by_cases hy2 : y ∈ S₂
    · rw [Set.indicator_of_mem hy2, gammaPDFReal, ite_eq_right hy.not_ge]
    · rw [Set.indicator_of_notMem hy2]
  · have hmem : y ∈ S₁ ↔ y ∈ S₂ := ⟨fun ⟨_, z, hzA, hzy⟩ ↦ ⟨⟨(x : ℝ) + y, add_pos x.2 hy⟩, by
        rwa [show (⟨1 / ((x : ℝ) + y), div_pos one_pos (add_pos x.2 hy)⟩ : PosReal) = z from
          Subtype.ext hzy.symm], by ring⟩,
      fun ⟨v, hvA, hvy⟩ ↦ ⟨hy, ⟨1 / (v : ℝ), div_pos one_pos v.2⟩, hvA, by
        simp [hvy, show (x : ℝ) + ((v : ℝ) - (x : ℝ)) = (v : ℝ) by ring]⟩⟩
    by_cases hy1 : y ∈ S₁
    · rw [Set.indicator_of_mem hy1, Set.indicator_of_mem (hmem.mp hy1)]
    · rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem (mt hmem.mpr hy1)]

/-- **Reversibility of the Matsumoto–Yor kernel**: for `α, lam > 0`,
`randFunKernel myF measurable_myF (posRealGamma α lam)` is `posRealGIG α lam`-reversible. -/
theorem isReversible_randFunKernel_myF_gig_gamma {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (randFunKernel myF measurable_myF (posRealGamma α lam)).IsReversible (posRealGIG α lam) := by
  let _ : IsProbabilityMeasure (posRealGamma α lam) := isProbabilityMeasure_posRealGamma hα hlam
  have hfun : (fun p : PosReal × PosReal ↦ (myF p, augmentationFun myF p)) = augmentationMap myF :=
    funext fun p ↦ (augmentationMap_apply myF p).symm
  refine isReversible_randFunKernel_of_involutive_measurePreserving measurable_myF
    measurable_augmentationFun_myF ?_ ?_
  · rw [hfun]; exact involutive_augmentationMap_myF
  · rw [hfun]; exact map_augmentationMap_myF_gig_gamma hα hlam

end MatsumotoYorInvariance

/-! ### Letac–Wesołowski Characterization -/

section LetacWesolowski

private noncomputable def posRealToNNReal (x : PosReal) : ℝ≥0 := ⟨x.1, x.2.le⟩

private lemma measurableEmbedding_posRealToNNReal : MeasurableEmbedding posRealToNNReal := by
  have hm : Measurable posRealToNNReal := by
    have heq : posRealToNNReal = fun x : PosReal ↦ Real.toNNReal (x : ℝ) := by
      ext x; exact (Real.coe_toNNReal _ x.2.le).symm
    exact heq ▸ continuous_real_toNNReal.measurable.comp measurable_subtype_coe
  refine ⟨fun x y h ↦ Subtype.ext (congrArg NNReal.toReal h), hm, fun s hs ↦ ?_⟩
  have heq : posRealToNNReal '' s = NNReal.toReal ⁻¹' (Subtype.val '' s) := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy ▸ rfl⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, NNReal.coe_injective hxy⟩⟩
  rw [heq]
  exact NNReal.continuous_coe.measurable
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image' hs)

private lemma ext_of_forall_integral_exp_neg_mul_posReal {μ ν : Measure PosReal}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : ℝ, 0 ≤ s →
      ∫ x : PosReal, Real.exp (-s * (x : ℝ)) ∂μ =
        ∫ x : PosReal, Real.exp (-s * (x : ℝ)) ∂ν) :
    μ = ν := by
  refine measurableEmbedding_posRealToNNReal.map_injective ?_
  refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun s hs ↦ ?_
  have hint (ρ : Measure PosReal) :
      ∫ y : ℝ≥0, Real.exp (-s * (y : ℝ)) ∂(ρ.map posRealToNNReal) =
        ∫ x : PosReal, Real.exp (-s * (x : ℝ)) ∂ρ := by
    rw [integral_map measurableEmbedding_posRealToNNReal.measurable.aemeasurable (by fun_prop)]; rfl
  rw [hint μ, hint ν]; exact h s hs

private lemma mul_exp_neg_mul_le {a x : ℝ} (ha : 0 < a) :
    x * Real.exp (-(a * x)) ≤ a⁻¹ := by
  have hexp : a * x ≤ Real.exp (a * x) := le_trans (by linarith) (Real.add_one_le_exp (a * x))
  have h1 : a⁻¹ * (a * x) * Real.exp (-(a * x)) ≤
      a⁻¹ * Real.exp (a * x) * Real.exp (-(a * x)) := by gcongr
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at h1
  calc
    x * Real.exp (-(a * x)) ≤ a⁻¹ * (Real.exp (a * x) * Real.exp (-(a * x))) := by
      simpa only [mul_assoc] using h1
    _ = a⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma sq_mul_exp_neg_mul_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x ^ 2 * Real.exp (-(a * x)) ≤ 4 / a ^ 2 := by
  have ha2 : 0 < a / 2 := half_pos ha
  have h1 := mul_exp_neg_mul_le (x := x) ha2
  have h2 : x ^ 2 * Real.exp (-(a * x)) =
      (x * Real.exp (-(a / 2 * x))) * (x * Real.exp (-(a / 2 * x))) := by
    rw [mul_mul_mul_comm, ← Real.exp_add]
    refine congrArg₂ (· * ·) (by ring) (congrArg Real.exp (by ring))
  rw [h2]
  exact (mul_le_mul h1 h1 (mul_nonneg hx.le (Real.exp_pos _).le)
    (inv_nonneg.mpr ha2.le)).trans_eq (by ring)

private lemma two_le_add_inv {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  have : 2 * x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
  rw [← mul_le_mul_iff_right₀ hx, mul_add, mul_inv_cancel₀ hx.ne']; linarith

private lemma integrable_of_bound_posReal {ρ : Measure PosReal} [IsProbabilityMeasure ρ]
    {f : PosReal → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x : PosReal, ‖f x‖ ≤ C) :
    Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private noncomputable def posLaplace (ν : Measure PosReal) (s : ℝ) : ℝ :=
  ∫ u : PosReal, Real.exp (-s * (u : ℝ)) ∂ν

private noncomputable def posLaplaceDeriv (ν : Measure PosReal) (s : ℝ) : ℝ :=
  ∫ u : PosReal, -(u : ℝ) * Real.exp (-s * (u : ℝ)) ∂ν

private noncomputable def posLaplaceDeriv₂ (ν : Measure PosReal) (s : ℝ) : ℝ :=
  ∫ u : PosReal, (u : ℝ) ^ 2 * Real.exp (-s * (u : ℝ)) ∂ν

private noncomputable def posPsi (ν : Measure PosReal) (s : ℝ) : ℝ :=
  -posLaplaceDeriv ν s / posLaplace ν s

private noncomputable def posA (ν : Measure PosReal) (s : ℝ) : ℝ :=
  -Real.log (posLaplace ν s)

private noncomputable def posB (ν : Measure PosReal) (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 < s ∧ posA ν s = u then Classical.choose h else 0

private noncomputable def posBivarLaplace (μ : Measure PosReal) (s t : ℝ) : ℝ :=
  ∫ x : PosReal, Real.exp (-s * (x : ℝ) - t / (x : ℝ)) ∂μ

private noncomputable def posBivarLaplace₁ (μ : Measure PosReal) (s t : ℝ) : ℝ :=
  ∫ x : PosReal, -(x : ℝ) * Real.exp (-s * (x : ℝ) - t / (x : ℝ)) ∂μ

private noncomputable def posBivarLaplace₂ (μ : Measure PosReal) (s t : ℝ) : ℝ :=
  ∫ x : PosReal, -(x : ℝ)⁻¹ * Real.exp (-s * (x : ℝ) - t / (x : ℝ)) ∂μ

private noncomputable def posH (μ ν : Measure PosReal) (s t : ℝ) : ℝ :=
  posBivarLaplace μ s t / posLaplace ν t

private noncomputable def posHs (μ ν : Measure PosReal) (s t : ℝ) : ℝ :=
  posBivarLaplace₁ μ s t / posLaplace ν t

private noncomputable def posHt (μ ν : Measure PosReal) (s t : ℝ) : ℝ :=
  posBivarLaplace₂ μ s t / posLaplace ν t + posPsi ν t * posH μ ν s t

private noncomputable def posF (μ ν : Measure PosReal) (w : ℝ) : ℝ :=
  posH μ ν (posB ν (w / 2)) (posB ν (w / 2))

private noncomputable def posF' (μ ν : Measure PosReal) (w : ℝ) : ℝ :=
  posHs μ ν (posB ν (w / 2)) (posB ν (w / 2)) / posPsi ν (posB ν (w / 2))

private lemma integrable_posLaplace_integrand (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun u : PosReal ↦ Real.exp (-s * (u : ℝ))) ν :=
  integrable_of_bound_posReal (by fun_prop) fun u ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [show (0 : ℝ) < u from u.2]

private lemma posLaplace_pos (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) : 0 < posLaplace ν s :=
  integral_exp_pos (integrable_posLaplace_integrand ν hs)

private lemma posLaplace_zero (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    posLaplace ν 0 = 1 := by simp [posLaplace]

private lemma integrable_posLaplaceDeriv_integrand (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : Integrable (fun u : PosReal ↦ -(u : ℝ) * Real.exp (-s * (u : ℝ))) ν :=
  integrable_of_bound_posReal (by fun_prop) fun u ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos u.2, abs_of_pos (Real.exp_pos _), neg_mul]
    exact mul_exp_neg_mul_le hs

private lemma posLaplaceDeriv_neg (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : posLaplaceDeriv ν s < 0 := by
  have hint : Integrable (fun u : PosReal ↦ (u : ℝ) * Real.exp (-s * (u : ℝ))) ν := by
    simpa [neg_mul] using (integrable_posLaplaceDeriv_integrand ν hs).neg
  have hsupp : Function.support (fun u : PosReal ↦ (u : ℝ) * Real.exp (-s * (u : ℝ))) =
      Set.univ := Set.eq_univ_iff_forall.2 fun u ↦ (mul_pos u.2 (Real.exp_pos _)).ne'
  have hpos : 0 < ∫ u : PosReal, (u : ℝ) * Real.exp (-s * (u : ℝ)) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ mul_nonneg u.2.le (Real.exp_pos _).le) hint,
      hsupp, measure_univ]; exact zero_lt_one
  have hneg : posLaplaceDeriv ν s = -∫ u : PosReal, (u : ℝ) * Real.exp (-s * (u : ℝ)) ∂ν := by
    unfold posLaplaceDeriv; rw [← integral_neg]; congr 1; ext u; ring
  linarith

private lemma posPsi_pos (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : 0 < posPsi ν s :=
  div_pos (neg_pos.mpr (posLaplaceDeriv_neg ν hs)) (posLaplace_pos ν hs.le)

private lemma hasDerivAt_posLaplace (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : HasDerivAt (posLaplace ν) (posLaplaceDeriv ν s) s := by
  let ε := s / 2; have hε : 0 < ε := half_pos hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun r (u : PosReal) ↦ Real.exp (-r * (u : ℝ)))
    (F' := fun r (u : PosReal) ↦ -(u : ℝ) * Real.exp (-r * (u : ℝ)))
    (bound := fun _ ↦ ε⁻¹) (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun _ ↦ by fun_prop) (integrable_posLaplace_integrand ν hs.le)
    (by fun_prop) (Eventually.of_forall fun u r (hr : ε < r) ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos u.2, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-r * (u : ℝ)) ≤ Real.exp (-(ε * (u : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < u from u.2])
      exact (mul_le_mul_of_nonneg_left hle u.2.le).trans (mul_exp_neg_mul_le hε))
    (integrable_const _) (Eventually.of_forall fun u r _ ↦
      (((hasDerivAt_id r).neg.mul_const (u : ℝ)).exp).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))).2

private lemma hasDerivAt_posLaplaceDeriv (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : HasDerivAt (posLaplaceDeriv ν) (posLaplaceDeriv₂ ν s) s := by
  let ε := s / 2; have hε : 0 < ε := half_pos hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun r (u : PosReal) ↦ -(u : ℝ) * Real.exp (-r * (u : ℝ)))
    (F' := fun r (u : PosReal) ↦ (u : ℝ) ^ 2 * Real.exp (-r * (u : ℝ)))
    (bound := fun _ ↦ 4 / ε ^ 2) (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun _ ↦ by fun_prop) (integrable_posLaplaceDeriv_integrand ν hs)
    (by fun_prop) (Eventually.of_forall fun u r (hr : ε < r) ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : Real.exp (-r * (u : ℝ)) ≤ Real.exp (-(ε * (u : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < u from u.2])
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans (sq_mul_exp_neg_mul_le hε u.2))
    (integrable_const _) (Eventually.of_forall fun u r _ ↦
      ((((hasDerivAt_id r).neg.mul_const (u : ℝ)).exp).const_mul (-(u : ℝ))).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))).2

private lemma differentiableAt_posPsi (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ (posPsi ν) s :=
  (hasDerivAt_posLaplaceDeriv ν hs).differentiableAt.neg.div
    (hasDerivAt_posLaplace ν hs).differentiableAt (posLaplace_pos ν hs.le).ne'

private lemma continuousOn_posLaplace (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    ContinuousOn (posLaplace ν) (Ici 0) := fun _ _ ↦
  tendsto_integral_filter_of_dominated_convergence (μ := ν) (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop)
    (eventually_nhdsWithin_of_forall fun _ (hr : 0 ≤ _) ↦ Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [show (0 : ℝ) < u from u.2])
    (integrable_const _) (Eventually.of_forall fun _ ↦
      (Continuous.continuousWithinAt (by fun_prop)).tendsto)

private lemma strictAntiOn_posLaplace (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    StrictAntiOn (posLaplace ν) (Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have h1 := integrable_posLaplace_integrand ν hs₁
  have h2 := integrable_posLaplace_integrand ν hs₂
  let d : PosReal → ℝ := fun u ↦ Real.exp (-s₁ * (u : ℝ)) - Real.exp (-s₂ * (u : ℝ))
  have hsupp : Function.support d = Set.univ := Set.eq_univ_iff_forall.2 fun u ↦
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by
      nlinarith [show (0 : ℝ) < u from u.2] : -s₂ * (u : ℝ) < -s₁ * (u : ℝ))).ne'
  have hpos : 0 < ∫ u : PosReal, d u ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      nlinarith [show (0 : ℝ) < u from u.2]))) (h1.sub h2), hsupp, measure_univ]
    exact zero_lt_one
  have hd_eq : ∫ u : PosReal, d u ∂ν = posLaplace ν s₁ - posLaplace ν s₂ := integral_sub h1 h2
  linarith

private lemma tendsto_posLaplace_atTop (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    Tendsto (posLaplace ν) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : PosReal, (0 : ℝ) ∂ν := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦ Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [show (0 : ℝ) < u from u.2])
    (integrable_const _) (Eventually.of_forall fun u ↦ Real.tendsto_exp_atBot.comp (by
      simpa [mul_comm, neg_mul] using tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos u.2)))

private lemma posA_zero (ν : Measure PosReal) [IsProbabilityMeasure ν] : posA ν 0 = 0 := by
  simp [posA, posLaplace_zero]

private lemma strictMonoOn_posA (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    StrictMonoOn (posA ν) (Ici 0) := fun _ hs₁ _ hs₂ hlt ↦
  neg_lt_neg_iff.mpr
    (Real.log_lt_log (posLaplace_pos ν hs₂) (strictAntiOn_posLaplace ν hs₁ hs₂ hlt))

private lemma continuousOn_posA (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    ContinuousOn (posA ν) (Ici 0) :=
  ((continuousOn_posLaplace ν).log fun _ hs ↦ (posLaplace_pos ν hs).ne').neg

private lemma tendsto_posA_atTop (ν : Measure PosReal) [IsProbabilityMeasure ν] :
    Tendsto (posA ν) atTop atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_posLaplace_atTop ν)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hs ↦ posLaplace_pos ν hs)))

private lemma hasDerivAt_posA (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : HasDerivAt (posA ν) (posPsi ν s) s :=
  (((hasDerivAt_posLaplace ν hs).log (posLaplace_pos ν hs.le).ne').neg).congr_deriv
    (by simp only [posPsi, neg_div])

private lemma posB_spec (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) : 0 < posB ν u ∧ posA ν (posB ν u) = u := by
  have himg : posA ν '' Ioi 0 = Ioi 0 := by
    simpa [posA_zero] using
      (continuousOn_posA ν).image_Ioi_of_strictMonoOn (strictMonoOn_posA ν) (tendsto_posA_atTop ν)
  have hex : ∃ s : ℝ, 0 < s ∧ posA ν s = u := by
    have hmem : u ∈ posA ν '' Ioi 0 := himg.symm ▸ hu; simpa using hmem
  have hB : posB ν u = Classical.choose hex := by dsimp only [posB]; split_ifs; rfl
  rw [hB]; exact Classical.choose_spec hex

private lemma posB_pos (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) : 0 < posB ν u := (posB_spec ν hu).1

private lemma posA_posB (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) : posA ν (posB ν u) = u := (posB_spec ν hu).2

private lemma posB_posA (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) : posB ν (posA ν s) = s := by
  have hu : 0 < posA ν s := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl hs.le hs
  exact (strictMonoOn_posA ν).injOn (posB_pos ν hu).le hs.le (posA_posB ν hu)

private lemma hasDerivAt_posB (ν : Measure PosReal) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) : HasDerivAt (posB ν) (posPsi ν (posB ν u))⁻¹ u := by
  have hmono : StrictMonoOn (posB ν) (Ioi 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    by_contra hle
    have hA := (strictMonoOn_posA ν).monotoneOn (posB_pos ν hu₂).le (posB_pos ν hu₁).le
      (not_lt.mp hle)
    rw [posA_posB ν hu₂, posA_posB ν hu₁] at hA; linarith
  have himg : posB ν '' Ioi 0 = Ioi 0 := by
    refine Set.Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact posB_pos ν hv) fun s hs ↦ ?_
    have hv : 0 < posA ν s := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl hs.le hs
    exact ⟨posA ν s, hv, posB_posA ν hs⟩
  have hcont : ContinuousAt (posB ν) u :=
    hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hu)
      (himg.symm ▸ Ioi_mem_nhds (posB_pos ν hu))
  have hloc : ∀ᶠ y in 𝓝 u, posA ν (posB ν y) = y :=
    Filter.mem_of_superset (Ioi_mem_nhds hu) fun y hy ↦ posA_posB ν hy
  exact (hasDerivAt_posA ν (posB_pos ν hu)).of_local_left_inverse hcont
    (posPsi_pos ν (posB_pos ν hu)).ne' hloc

private lemma integrable_posBivarLaplace_integrand (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun x : PosReal ↦ Real.exp (-s * (x : ℝ) - t / (x : ℝ))) μ :=
  integrable_of_bound_posReal (by fun_prop (disch := intro x; exact x.2.ne')) fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    linarith [mul_nonneg hs x.2.le, div_nonneg ht x.2.le]

private lemma posBivarLaplace_pos (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 < posBivarLaplace μ s t :=
  integral_exp_pos (integrable_posBivarLaplace_integrand μ hs ht)

private lemma integrable_posBivarLaplace₁_integrand (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    Integrable (fun x : PosReal ↦ -(x : ℝ) * Real.exp (-s * (x : ℝ) - t / (x : ℝ))) μ :=
  integrable_of_bound_posReal (by fun_prop (disch := intro x; exact x.2.ne')) fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos x.2, abs_of_pos (Real.exp_pos _)]
    have hle := Real.exp_le_exp.mpr (by linarith [div_nonneg ht x.2.le] :
      -s * (x : ℝ) - t / (x : ℝ) ≤ -(s * (x : ℝ)))
    exact (mul_le_mul_of_nonneg_left hle x.2.le).trans (mul_exp_neg_mul_le hs)

private lemma integrable_posBivarLaplace₂_integrand (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Integrable (fun x : PosReal ↦ -(x : ℝ)⁻¹ * Real.exp (-s * (x : ℝ) - t / (x : ℝ))) μ :=
  integrable_of_bound_posReal (by fun_prop (disch := intro x; exact x.2.ne')) fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr x.2),
      abs_of_pos (Real.exp_pos _)]
    have hle := Real.exp_le_exp.mpr (by rw [div_eq_mul_inv]; linarith [mul_nonneg hs x.2.le] :
      -s * (x : ℝ) - t / (x : ℝ) ≤ -(t * (x : ℝ)⁻¹))
    exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr x.2).le).trans (mul_exp_neg_mul_le ht)

private lemma hasFDerivAt_posBivarLaplace (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ posBivarLaplace μ p.1 p.2)
      (posBivarLaplace₁ μ s t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        posBivarLaplace₂ μ s t • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
  let ε := min s t / 2; have hε : 0 < ε := half_pos (lt_min hs ht)
  have hU_mem : (Ioi ε ×ˢ Ioi ε) ∈ 𝓝 (s, t) := (isOpen_Ioi.prod isOpen_Ioi).mem_nhds
    ⟨(half_lt_self (lt_min hs ht)).trans_le (min_le_left s t),
     (half_lt_self (lt_min hs ht)).trans_le (min_le_right s t)⟩
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let F : (ℝ × ℝ) → PosReal → ℝ := fun p x ↦ Real.exp (-p.1 * (x : ℝ) - p.2 / (x : ℝ))
  let F' : (ℝ × ℝ) → PosReal → (ℝ × ℝ) →L[ℝ] ℝ := fun p x ↦
    (-(x : ℝ) * Real.exp (-p.1 * (x : ℝ) - p.2 / (x : ℝ))) • L₁ +
      (-(x : ℝ)⁻¹ * Real.exp (-p.1 * (x : ℝ) - p.2 / (x : ℝ))) • L₂
  have hL₁ : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun p ↦ by simpa [L₁, Real.norm_eq_abs] using norm_fst_le p
  have hL₂ : ‖L₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun p ↦ by simpa [L₂, Real.norm_eq_abs] using norm_snd_le p
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := F) (F' := F')
    hU_mem (Eventually.of_forall fun p ↦
      (by fun_prop (disch := intro x; exact x.2.ne') : Continuous (F p)).aestronglyMeasurable)
    (integrable_posBivarLaplace_integrand μ hs.le ht.le)
    (by fun_prop (disch := intro x; exact x.2.ne') : Continuous (F' (s, t))).aestronglyMeasurable
    (Eventually.of_forall fun x p hp ↦ by
      have hsmul (a : ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (ha : |a| ≤ ε⁻¹) :
          ‖a • L‖ ≤ ε⁻¹ := (norm_smul a L).le.trans ((mul_le_mul (by simpa using ha) hL
        (norm_nonneg _) (inv_nonneg.mpr hε.le)).trans (by rw [mul_one]))
      have h1 := hsmul (-(x : ℝ) * Real.exp (-p.1 * (x : ℝ) - p.2 / (x : ℝ))) L₁ hL₁ (by
        rw [abs_mul, abs_neg, abs_of_pos x.2, abs_of_pos (Real.exp_pos _)]
        have hexp := Real.exp_le_exp.mpr (by
          have : 0 ≤ p.2 / (x : ℝ) := div_nonneg (hε.trans hp.2).le x.2.le
          nlinarith [show ε < p.1 from hp.1, show (0 : ℝ) < x from x.2] :
          -p.1 * (x : ℝ) - p.2 / (x : ℝ) ≤ -(ε * (x : ℝ)))
        exact (mul_le_mul_of_nonneg_left hexp x.2.le).trans (mul_exp_neg_mul_le hε))
      have h2 := hsmul (-(x : ℝ)⁻¹ * Real.exp (-p.1 * (x : ℝ) - p.2 / (x : ℝ))) L₂ hL₂ (by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr x.2), abs_of_pos (Real.exp_pos _)]
        have hexp := Real.exp_le_exp.mpr (by
          have : 0 ≤ p.1 * (x : ℝ) := mul_nonneg (hε.trans hp.1).le x.2.le
          rw [div_eq_mul_inv]; nlinarith [show ε < p.2 from hp.2, inv_pos.mpr x.2] :
          -p.1 * (x : ℝ) - p.2 / (x : ℝ) ≤ -(ε * (x : ℝ)⁻¹))
        exact (mul_le_mul_of_nonneg_left hexp (inv_pos.mpr x.2).le).trans (mul_exp_neg_mul_le hε))
      exact (norm_add_le _ _).trans (by linarith))
    (integrable_const (2 * ε⁻¹)) (Eventually.of_forall fun x p _ ↦ by
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1 * (x : ℝ)) ((-(x : ℝ)) • L₁) p :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul_const
          (-(x : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by ring)
      have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 / (x : ℝ)) ((x : ℝ)⁻¹ • L₂) p := by
        simpa [L₂, div_eq_mul_inv] using
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul_const (x : ℝ)⁻¹
      refine (hf1.sub hf2).exp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [F', L₁, L₂, sub_eq_add_neg]; ring)
  have hsum : ∫ x : PosReal, F' (s, t) x ∂μ =
      posBivarLaplace₁ μ s t • L₁ + posBivarLaplace₂ μ s t • L₂ := by
    simp only [F']
    rw [integral_add ((integrable_posBivarLaplace₁_integrand μ hs ht.le).smul_const L₁)
      ((integrable_posBivarLaplace₂_integrand μ hs.le ht).smul_const L₂),
      integral_smul_const, integral_smul_const]; rfl
  rw [hsum] at hd; exact hd

private lemma hasDerivAt_posBivarLaplace₁_snd (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun r ↦ posBivarLaplace₁ μ s r) (posBivarLaplace μ s t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun r (x : PosReal) ↦ -(x : ℝ) * Real.exp (-s * (x : ℝ) - r / (x : ℝ)))
    (F' := fun r (x : PosReal) ↦ Real.exp (-s * (x : ℝ) - r / (x : ℝ)))
    (bound := fun _ ↦ (1 : ℝ)) (Ioi_mem_nhds ht)
    (Eventually.of_forall fun _ ↦
      (by fun_prop (disch := intro x; exact x.2.ne') : Continuous _).aestronglyMeasurable)
    (integrable_posBivarLaplace₁_integrand μ hs ht.le)
    (by fun_prop (disch := intro x; exact x.2.ne') : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun x r (hr : 0 < r) ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [mul_nonneg hs.le x.2.le, div_nonneg hr.le x.2.le])
    (integrable_const _) (Eventually.of_forall fun x r _ ↦ by
      have hlin : HasDerivAt (fun q : ℝ ↦ -s * (x : ℝ) - q / (x : ℝ)) (-(x : ℝ)⁻¹) r := by
        convert (hasDerivAt_const r (-s * (x : ℝ))).sub ((hasDerivAt_id r).mul_const (x : ℝ)⁻¹)
          using 1
        · ext q; simp [div_eq_mul_inv]
        · simp
      refine (hlin.exp.const_mul (-(x : ℝ))).congr_deriv ?_; field_simp [x.2.ne'])).2

private lemma hasDerivAt_posBivarLaplace₂_fst (μ : Measure PosReal) [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun r ↦ posBivarLaplace₂ μ r t) (posBivarLaplace μ s t) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun r (x : PosReal) ↦ -(x : ℝ)⁻¹ * Real.exp (-r * (x : ℝ) - t / (x : ℝ)))
    (F' := fun r (x : PosReal) ↦ Real.exp (-r * (x : ℝ) - t / (x : ℝ)))
    (bound := fun _ ↦ (1 : ℝ)) (Ioi_mem_nhds hs)
    (Eventually.of_forall fun _ ↦
      (by fun_prop (disch := intro x; exact x.2.ne') : Continuous _).aestronglyMeasurable)
    (integrable_posBivarLaplace₂_integrand μ hs.le ht)
    (by fun_prop (disch := intro x; exact x.2.ne') : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun x r (hr : 0 < r) ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [mul_nonneg hr.le x.2.le, div_nonneg ht.le x.2.le])
    (integrable_const _) (Eventually.of_forall fun x r _ ↦ by
      have hlin : HasDerivAt (fun q : ℝ ↦ -q * (x : ℝ) - t / (x : ℝ)) (-(x : ℝ)) r := by
        simpa using ((hasDerivAt_id r).neg.mul_const (x : ℝ)).sub_const (t / (x : ℝ))
      refine (hlin.exp.const_mul (-(x : ℝ)⁻¹)).congr_deriv ?_; field_simp [x.2.ne'])).2

private lemma posBivarLaplace_mul_posLaplace_eq_symm
    {μ ν : Measure PosReal} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν) (s t : ℝ) :
    posBivarLaplace μ s t * posLaplace ν s = posBivarLaplace μ t s * posLaplace ν t := by
  let g : PosReal × PosReal → ℝ := fun p ↦
    Real.exp (-s * ((p.1 : ℝ) + (p.2 : ℝ)) - t / (p.1 : ℝ))
  have hg_meas : Measurable g := by
    unfold g; fun_prop (disch := intro p; exact p.1.2.ne')
  have h1 : ∫ p, g p ∂(μ.prod ν) = posBivarLaplace μ s t * posLaplace ν s := by
    have heq : g = fun p ↦
        Real.exp (-s * (p.1 : ℝ) - t / (p.1 : ℝ)) * Real.exp (-s * (p.2 : ℝ)) := by
      ext p; simp only [g, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact integral_prod_mul (L := ℝ) (fun x : PosReal ↦ Real.exp (-s * (x : ℝ) - t / (x : ℝ)))
      (fun u : PosReal ↦ Real.exp (-s * (u : ℝ)))
  have h2 : ∫ p, g p ∂(μ.prod ν) = posBivarLaplace μ t s * posLaplace ν t := by
    conv_lhs => rw [← hinv]
    rw [integral_map measurable_augmentationMap_myF.aemeasurable hg_meas.aestronglyMeasurable]
    have heq : (fun p ↦ g (augmentationMap myF p)) = fun p ↦
        Real.exp (-t * (p.1 : ℝ) - s / (p.1 : ℝ)) * Real.exp (-t * (p.2 : ℝ)) := by
      ext ⟨x, u⟩
      simp only [g, augmentationMap_apply, coe_myF, coe_augmentationFun_myF, ← Real.exp_add]
      congr 1; field_simp [x.2.ne', (add_pos x.2 u.2).ne']; ring
    rw [heq]
    exact integral_prod_mul (L := ℝ) (fun x : PosReal ↦ Real.exp (-t * (x : ℝ) - s / (x : ℝ)))
      (fun u : PosReal ↦ Real.exp (-t * (u : ℝ)))
  exact h1.symm.trans h2

private lemma posH_symm {μ ν : Measure PosReal} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : posH μ ν s t = posH μ ν t s := by
  unfold posH; rw [div_eq_div_iff (posLaplace_pos ν ht).ne' (posLaplace_pos ν hs).ne']
  exact posBivarLaplace_mul_posLaplace_eq_symm hinv s t

private lemma hasFDerivAt_posH (μ ν : Measure PosReal) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ posH μ ν p.1 p.2)
      (posHs μ ν s t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        posHt μ ν s t • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
  have hG := hasFDerivAt_posBivarLaplace μ hs ht
  have hφ : HasFDerivAt (fun p : ℝ × ℝ ↦ posLaplace ν p.2)
      (posLaplaceDeriv ν t • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
    simpa [Function.comp_def] using (hasDerivAt_posLaplace ν ht).comp_hasFDerivAt (s, t)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hφ_inv : HasFDerivAt (fun p : ℝ × ℝ ↦ (posLaplace ν p.2)⁻¹)
      ((-(posLaplace ν t ^ 2)⁻¹ * posLaplaceDeriv ν t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, t) := by
    refine ((hasDerivAt_inv (posLaplace_pos ν ht.le).ne').comp_hasFDerivAt (s, t) hφ).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have heq : (fun p : ℝ × ℝ ↦ posH μ ν p.1 p.2) =
      fun p : ℝ × ℝ ↦ posBivarLaplace μ p.1 p.2 * (posLaplace ν p.2)⁻¹ := by
    ext p; simp [posH, div_eq_mul_inv]
  rw [heq]
  refine (hG.mul hφ_inv).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hφt : posLaplace ν t ≠ 0 := (posLaplace_pos ν ht.le).ne'
  simp [posHs, posHt, posH, posPsi]; field_simp [hφt]; ring

private lemma hasDerivAt_posH_fst (μ ν : Measure PosReal) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun r ↦ posH μ ν r t) (posHs μ ν s t) s := by
  convert (hasFDerivAt_posH μ ν hs ht).comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t)) using 1 <;>
    simp [Function.comp_def]

private lemma hasDerivAt_posH_snd (μ ν : Measure PosReal) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun r ↦ posH μ ν s r) (posHt μ ν s t) t := by
  convert (hasFDerivAt_posH μ ν hs ht).comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)) using 1 <;>
    simp [Function.comp_def]

private lemma posHt_eq_posHs_swap {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : posHt μ ν s t = posHs μ ν t s :=
  (hasDerivAt_posH_snd μ ν hs ht).unique ((hasDerivAt_posH_fst μ ν ht hs).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioi_mem_nhds ht) fun r (hr : 0 < r) ↦ posH_symm hinv hs.le hr.le))

private lemma posPsi_mul_posHs_eq {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    posPsi ν t * posHs μ ν s t = posPsi ν s * posHt μ ν s t := by
  have hd1 : HasDerivAt (fun r ↦ posHt μ ν r t) (posH μ ν s t + posPsi ν t * posHs μ ν s t) s :=
    ((hasDerivAt_posBivarLaplace₂_fst μ hs ht).div_const (posLaplace ν t)).add
      ((hasDerivAt_posH_fst μ ν hs ht).const_mul (posPsi ν t))
  have hd2 : HasDerivAt (fun r ↦ posHt μ ν r t) (posH μ ν s t + posPsi ν s * posHt μ ν s t) s := by
    have hfun : ∀ᶠ r in 𝓝 s, posHt μ ν r t = posBivarLaplace₁ μ t r / posLaplace ν r :=
      Filter.mem_of_superset (Ioi_mem_nhds hs) fun r hr ↦ posHt_eq_posHs_swap hinv hr ht
    have hdiv := ((hasDerivAt_posBivarLaplace₁_snd μ ht hs).div (hasDerivAt_posLaplace ν hs)
      (posLaplace_pos ν hs.le).ne').congr_of_eventuallyEq hfun
    refine hdiv.congr_deriv ?_
    have hsym := posH_symm hinv hs.le ht.le
    have hswap := posHt_eq_posHs_swap hinv hs ht
    simp only [posH, posPsi, posHs] at hsym hswap ⊢
    have hφs : posLaplace ν s ≠ 0 := (posLaplace_pos ν hs.le).ne'
    rw [hswap, hsym]; field_simp [hφs]; ring
  linarith [hd1.unique hd2]

private lemma posH_posB_eq_posF {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    posH μ ν (posB ν u) (posB ν v) = posF μ ν (u + v) := by
  let g : ℝ → ℝ := fun t ↦ posH μ ν (posB ν (u + t)) (posB ν (v - t))
  have hderiv : ∀ t ∈ Ioo (-u) v, HasDerivAt g 0 t := fun t ht ↦ by
    have hut : 0 < u + t := by linarith [ht.1]
    have hvt : 0 < v - t := by linarith [ht.2]
    have hBu : HasDerivAt (fun q ↦ posB ν (u + q)) (posPsi ν (posB ν (u + t)))⁻¹ t := by
      convert (hasDerivAt_posB ν hut).comp_of_eq t ((hasDerivAt_id t).const_add u) rfl using 1 <;>
        simp [Function.comp_def]
    have hBv : HasDerivAt (fun q ↦ posB ν (v - q)) (-(posPsi ν (posB ν (v - t)))⁻¹) t := by
      convert (hasDerivAt_posB ν hvt).comp_of_eq t
        ((hasDerivAt_const t v).sub (hasDerivAt_id t)) rfl using 1 <;>
        simp [Function.comp_def]
    have hH := (hasFDerivAt_posH μ ν (posB_pos ν hut) (posB_pos ν hvt)).comp_hasDerivAt t
      (HasDerivAt.prodMk hBu hBv)
    refine hH.congr_deriv ?_
    have hsym := posPsi_mul_posHs_eq hinv (posB_pos ν hut) (posB_pos ν hvt)
    have h1 : posPsi ν (posB ν (u + t)) ≠ 0 := (posPsi_pos ν (posB_pos ν hut)).ne'
    have h2 : posPsi ν (posB ν (v - t)) ≠ 0 := (posPsi_pos ν (posB_pos ν hvt)).ne'
    simp [smul_eq_mul]; field_simp [h1, h2]; linarith
  have hconst : g 0 = g ((v - u) / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) ⟨by linarith, hv⟩ ⟨by linarith, by linarith⟩
  simpa [g, posF, show u + (v - u) / 2 = (u + v) / 2 by ring,
    show v - (v - u) / 2 = (u + v) / 2 by ring] using hconst

private lemma hasDerivAt_posF_of_add {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (posF μ ν) (posHs μ ν (posB ν u) (posB ν v) / posPsi ν (posB ν u)) (u + v) := by
  have heq : ∀ᶠ x in 𝓝 (u + v), posF μ ν x = posH μ ν (posB ν (x - v)) (posB ν v) :=
    Filter.mem_of_superset (Ioi_mem_nhds (by linarith : v < u + v)) fun x (hx : v < x) ↦ by
      change posF μ ν x = posH μ ν (posB ν (x - v)) (posB ν v)
      rw [posH_posB_eq_posF hinv (sub_pos.mpr hx) hv, sub_add_cancel]
  have hBx : HasDerivAt (fun x ↦ posB ν (x - v)) (posPsi ν (posB ν u))⁻¹ (u + v) := by
    convert (hasDerivAt_posB ν hu).comp_of_eq (u + v) ((hasDerivAt_id (u + v)).sub_const v)
      (by simp) using 1 <;> simp [Function.comp_def]
  have hHx : HasDerivAt (fun x ↦ posH μ ν (posB ν (x - v)) (posB ν v))
      (posHs μ ν (posB ν u) (posB ν v) * (posPsi ν (posB ν u))⁻¹) (u + v) :=
    (hasDerivAt_posH_fst μ ν (posB_pos ν hu) (posB_pos ν hv)).comp_of_eq (u + v) hBx (by simp)
  exact (hHx.congr_of_eventuallyEq heq).congr_deriv (div_eq_mul_inv _ _).symm

private lemma hasDerivAt_posF {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {w : ℝ} (hw : 0 < w) : HasDerivAt (posF μ ν) (posF' μ ν w) w := by
  simpa [posF', add_halves] using hasDerivAt_posF_of_add hinv (half_pos hw) (half_pos hw)

private lemma posF'_add_eq {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    posF' μ ν (u + v) = posHs μ ν (posB ν u) (posB ν v) / posPsi ν (posB ν u) :=
  (hasDerivAt_posF hinv (add_pos hu hv)).unique (hasDerivAt_posF_of_add hinv hu hv)

private lemma hasDerivAt_posF'_of_add {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (posF' μ ν)
      (posF μ ν (u + v) / (posPsi ν (posB ν u) * posPsi ν (posB ν v)) + posF' μ ν (u + v))
      (u + v) := by
  have heq : ∀ᶠ x in 𝓝 (u + v),
      posF' μ ν x = posHs μ ν (posB ν u) (posB ν (x - u)) / posPsi ν (posB ν u) :=
    Filter.mem_of_superset (Ioi_mem_nhds (by linarith : u < u + v)) fun x (hx : u < x) ↦ by
      change posF' μ ν x = _
      simpa [add_sub_cancel] using posF'_add_eq hinv hu (sub_pos.mpr hx)
  have hBx : HasDerivAt (fun x ↦ posB ν (x - u)) (posPsi ν (posB ν v))⁻¹ (u + v) := by
    convert (hasDerivAt_posB ν hv).comp_of_eq (u + v) ((hasDerivAt_id (u + v)).sub_const u)
      (by simp) using 1 <;> simp [Function.comp_def]
  have hHs : HasDerivAt (fun t ↦ posHs μ ν (posB ν u) t)
      (posH μ ν (posB ν u) (posB ν v) +
        posPsi ν (posB ν v) * posHs μ ν (posB ν u) (posB ν v)) (posB ν v) := by
    have hd := (hasDerivAt_posBivarLaplace₁_snd μ (posB_pos ν hu) (posB_pos ν hv)).div
      (hasDerivAt_posLaplace ν (posB_pos ν hv)) (posLaplace_pos ν (posB_pos ν hv).le).ne'
    refine hd.congr_deriv ?_; simp only [posH, posPsi, posHs]
    field_simp [(posLaplace_pos ν (posB_pos ν hv).le).ne']; ring
  have hcomp := (hHs.comp_of_eq (u + v) hBx (by simp)).div_const (posPsi ν (posB ν u))
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [posH_posB_eq_posF hinv hu hv, posF'_add_eq hinv hu hv]
  field_simp [(posPsi_pos ν (posB_pos ν hu)).ne', (posPsi_pos ν (posB_pos ν hv)).ne']

private lemma hasDerivAt_posF' {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {w : ℝ} (hw : 0 < w) :
    HasDerivAt (posF' μ ν)
      (posF μ ν w / (posPsi ν (posB ν (w / 2))) ^ 2 + posF' μ ν w) w := by
  simpa [sq, add_halves] using hasDerivAt_posF'_of_add hinv (half_pos hw) (half_pos hw)

private lemma posPsi_posB_mul_eq_sq {μ ν : Measure PosReal} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    posPsi ν (posB ν u) * posPsi ν (posB ν v) = (posPsi ν (posB ν ((u + v) / 2))) ^ 2 := by
  have heq := (hasDerivAt_posF' hinv (add_pos hu hv)).unique
    (hasDerivAt_posF'_of_add hinv hu hv)
  have hFpos : posF μ ν (u + v) ≠ 0 := by
    rw [← posH_posB_eq_posF hinv hu hv]
    exact (div_pos (posBivarLaplace_pos μ (posB_pos ν hu).le (posB_pos ν hv).le)
      (posLaplace_pos ν (posB_pos ν hv).le)).ne'
  have h1 : posF μ ν (u + v) / (posPsi ν (posB ν ((u + v) / 2))) ^ 2 =
      posF μ ν (u + v) / (posPsi ν (posB ν u) * posPsi ν (posB ν v)) := by linarith
  have h2 : (posPsi ν (posB ν ((u + v) / 2))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (posPsi_pos ν (posB_pos ν (half_pos (add_pos hu hv)))).ne'
  have h3 : posPsi ν (posB ν u) * posPsi ν (posB ν v) ≠ 0 :=
    mul_ne_zero (posPsi_pos ν (posB_pos ν hu)).ne' (posPsi_pos ν (posB_pos ν hv)).ne'
  rw [div_eq_div_iff h2 h3] at h1; exact mul_left_cancel₀ hFpos h1

private lemma exists_gamma_params_of_invariant {μ ν : Measure PosReal}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    (hν_ne : ∀ u₀ : PosReal, ν ≠ Measure.dirac u₀) :
    ∃ α lam : ℝ, 0 < α ∧ 0 < lam ∧ ν = posRealGamma α lam ∧
      (∀ s : ℝ, 0 ≤ s → posLaplace ν s = (1 + s / lam) ^ (-α)) ∧
      (∀ s : ℝ, 0 < s → posPsi ν s = (α / lam) / (1 + s / lam)) := by
  let g : ℝ → ℝ := fun u ↦ posPsi ν (posB ν u)
  let h : ℝ → ℝ := fun u ↦ Real.log (g u)
  have hdiff : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ h u := fun u hu ↦
    ((differentiableAt_posPsi ν (posB_pos ν hu)).comp u
      (hasDerivAt_posB ν hu).differentiableAt).log (posPsi_pos ν (posB_pos ν hu)).ne'
  have hsum_const : ∀ u v, 0 < u → 0 < v → deriv h u = deriv h v := fun u v hu hv ↦ by
    let k : ℝ → ℝ := fun t ↦ h (u + t) + h (v - t)
    have hk_const : ∀ t ∈ Ioo (-u) v, k t = 2 * h ((u + v) / 2) := fun t ht ↦ by
      have hut : 0 < u + t := by linarith [ht.1]
      have hvt : 0 < v - t := by linarith [ht.2]
      simp only [k, h]
      rw [← Real.log_mul (posPsi_pos ν (posB_pos ν hut)).ne'
        (posPsi_pos ν (posB_pos ν hvt)).ne']
      have hsq := posPsi_posB_mul_eq_sq hinv hut hvt
      rw [show (u + t + (v - t)) / 2 = (u + v) / 2 by ring] at hsq
      rw [hsq, Real.log_pow, Nat.cast_ofNat]
    have hk_deriv : HasDerivAt k (deriv h u - deriv h v) 0 := by
      have ha : HasDerivAt (fun t ↦ h (u + t)) (deriv h u) 0 := by
        convert (hdiff u hu).hasDerivAt.comp_of_eq 0 ((hasDerivAt_id 0).const_add u) (by simp)
          using 1 <;> simp [Function.comp_def]
      have hb : HasDerivAt (fun t ↦ h (v - t)) (-deriv h v) 0 := by
        convert (hdiff v hv).hasDerivAt.comp_of_eq 0
          ((hasDerivAt_const 0 v).sub (hasDerivAt_id 0)) (by simp) using 1 <;>
          simp [Function.comp_def]
      exact (ha.add hb).congr_deriv (sub_eq_add_neg _ _).symm
    have hk_zero : HasDerivAt k 0 0 :=
      (hasDerivAt_const 0 (2 * h ((u + v) / 2))).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hu, hv⟩) hk_const)
    linarith [hk_deriv.unique hk_zero]
  let c : ℝ := deriv h 1
  have hc_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ h x - c * x) 0 u := fun u hu ↦
    ((hdiff u hu).hasDerivAt.sub ((hasDerivAt_id u).const_mul c)).congr_deriv
      (by simp [c, hsum_const u 1 hu one_pos])
  let d : ℝ := h 1 - c * 1
  have hh_eq : ∀ u : ℝ, 0 < u → h u = c * u + d := fun u hu ↦ by
    linarith [isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hc_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hc_deriv x hx).deriv) hu one_pos]
  let K : ℝ := Real.exp d; have hK : 0 < K := Real.exp_pos d
  have hpsi_eq : ∀ s : ℝ, 0 < s → posPsi ν s = K * Real.exp (c * posA ν s) := fun s hs ↦ by
    have hu : 0 < posA ν s := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl hs.le hs
    have heq := congrArg Real.exp (hh_eq (posA ν s) hu)
    rw [Real.exp_log (posPsi_pos ν (posB_pos ν hu)), posB_posA ν hs, Real.exp_add,
      mul_comm (Real.exp (c * posA ν s)) (Real.exp d)] at heq; exact heq
  let E : ℝ → ℝ := fun s ↦ Real.exp (-c * posA ν s) + c * K * s
  have hE_cont : ContinuousOn E (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn ((continuousOn_posA ν).const_mul (-c))).add
      (continuous_const.mul continuous_id).continuousOn
  have hE_deriv : ∀ s : ℝ, 0 < s → HasDerivAt E 0 s := fun s hs ↦ by
    have h1 := ((hasDerivAt_posA ν hs).const_mul (-c)).exp
    have h2 : HasDerivAt (fun x ↦ c * K * x) (c * K) s := by
      simpa using (hasDerivAt_id s).const_mul (c * K)
    refine (h1.add h2).congr_deriv ?_; rw [hpsi_eq s hs]
    calc
      Real.exp (-c * posA ν s) * (-c * (K * Real.exp (c * posA ν s))) + c * K
          = -c * K * (Real.exp (c * posA ν s) * Real.exp (-c * posA ν s)) + c * K := by ring
      _ = -c * K * Real.exp (c * posA ν s + -c * posA ν s) + c * K := by rw [← Real.exp_add]
      _ = 0 := by simp
  have hE_eq : ∀ s : ℝ, 0 ≤ s → Real.exp (-c * posA ν s) = 1 - c * K * s := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp [posA_zero]
    · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hs_pos
        (hE_cont.mono Icc_subset_Ici_self) fun x hx ↦ hE_deriv x hx.1
      have h0 : E 0 = 1 := by simp [E, posA_zero]
      rw [eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with hsub | hsub
      · dsimp only [E] at hsub; linarith [h0]
      · exact absurd hsub (by linarith)
  rcases lt_trichotomy c 0 with hc | hc | hc
  · let α : ℝ := -1 / c; let lam : ℝ := 1 / (-c * K)
    have hα : 0 < α := div_pos_of_neg_of_neg (by norm_num) hc
    have hlam : 0 < lam := div_pos one_pos (mul_pos (neg_pos.mpr hc) hK)
    have h1_eq : ∀ s : ℝ, 0 ≤ s → Real.exp (-c * posA ν s) = 1 + s / lam := fun s hs ↦ by
      rw [hE_eq s hs]; dsimp only [lam]; field_simp [hc.ne, hK.ne']; ring
    have hA_eq : ∀ s : ℝ, 0 ≤ s → posA ν s = α * Real.log (1 + s / lam) := fun s hs ↦ by
      have h2 := congrArg Real.log (h1_eq s hs); rw [Real.log_exp] at h2
      calc
        posA ν s = (-c)⁻¹ * (-c * posA ν s) := by
          rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hc.ne), one_mul]
        _ = α * Real.log (1 + s / lam) := by rw [h2]; dsimp only [α]; ring
    have hL_eq : ∀ s : ℝ, 0 ≤ s → posLaplace ν s = (1 + s / lam) ^ (-α) := fun s hs ↦ by
      have hA := hA_eq s hs; unfold posA at hA
      have hlog : Real.log (posLaplace ν s) = -α * Real.log (1 + s / lam) := by linarith
      rw [← Real.exp_log (posLaplace_pos ν hs), hlog,
        Real.rpow_def_of_pos (by positivity : 0 < 1 + s / lam)]; congr 1; ring
    have hν_eq : ν = posRealGamma α lam := by
      let _ := isProbabilityMeasure_posRealGamma hα hlam
      refine ext_of_forall_integral_exp_neg_mul_posReal fun s hs ↦ ?_
      change posLaplace ν s = ∫ u : PosReal, Real.exp (-s * (u : ℝ)) ∂posRealGamma α lam
      have himg : ∫ u : PosReal, Real.exp (-s * (u : ℝ)) ∂posRealGamma α lam =
          ∫ x : ℝ, Real.exp (-s * x) ∂((posRealGamma α lam).map Subtype.val) :=
        (integral_map measurable_subtype_coe.aemeasurable
          (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x)).aestronglyMeasurable).symm
      rw [himg, map_val_posRealGamma, hL_eq s hs]
      have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hα hlam (t := -s) (by linarith)
      simp only [mgf, id_eq, neg_div, sub_neg_eq_add] at hmgf; exact hmgf.symm
    refine ⟨α, lam, hα, hlam, hν_eq, hL_eq, fun s hs ↦ ?_⟩
    rw [hpsi_eq s hs]
    have hexp : Real.exp (c * posA ν s) = (1 + s / lam)⁻¹ := by
      rw [← h1_eq s hs.le, ← Real.exp_neg]; congr 1; ring
    have hK_eq : K = α / lam := by dsimp only [α, lam]; field_simp [hc.ne, hK.ne']
    rw [hexp, hK_eq]; simp only [div_eq_mul_inv]
  · have hA_deriv : ∀ s : ℝ, 0 < s → HasDerivAt (fun x ↦ posA ν x - K * x) 0 s := fun s hs ↦
      ((hasDerivAt_posA ν hs).sub ((hasDerivAt_id s).const_mul K)).congr_deriv (by
        have hpsi := hpsi_eq s hs; rw [hc, zero_mul, Real.exp_zero, mul_one] at hpsi; simp [hpsi])
    have hA_eq : ∀ s : ℝ, 0 ≤ s → posA ν s = K * s := fun s hs ↦ by
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp [posA_zero]
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ posA ν x - K * x)
          (fun _ ↦ (0 : ℝ)) hs_pos (((continuousOn_posA ν).mono Icc_subset_Ici_self).sub
            (continuous_const.mul continuous_id).continuousOn) fun x hx ↦ hA_deriv x hx.1
        have h0 : posA ν 0 - K * 0 = 0 := by simp [posA_zero]
        rw [eq_comm, div_eq_zero_iff] at hslope
        rcases hslope with hsub | hsub
        · linarith
        · exact absurd hsub (by linarith)
    let u₀ : PosReal := ⟨K, hK⟩
    have hν_dirac : ν = Measure.dirac u₀ := by
      refine ext_of_forall_integral_exp_neg_mul_posReal fun s hs ↦ ?_
      rw [integral_dirac' _ _ (by fun_prop)]
      have hA := hA_eq s hs; unfold posA at hA
      have hlog : Real.log (posLaplace ν s) = -(K * s) := by linarith
      change posLaplace ν s = Real.exp (-s * K)
      rw [← Real.exp_log (posLaplace_pos ν hs), hlog]; ring_nf
    exact False.elim (hν_ne u₀ hν_dirac)
  · have h0 := hE_eq (1 / (c * K)) (div_pos one_pos (mul_pos hc hK)).le
    have hzero : 1 - c * K * (1 / (c * K)) = 0 := by field_simp [hc.ne', hK.ne']; ring
    rw [hzero] at h0; exact absurd h0 (Real.exp_pos _).ne'

private lemma tendsto_posBivarLaplace_diag_nhdsGT_zero
    (ρ : Measure PosReal) [IsProbabilityMeasure ρ] :
    Tendsto (fun s ↦ posBivarLaplace ρ s s) (𝓝[>] 0) (𝓝 1) := by
  have h1 : (1 : ℝ) = ∫ _ : PosReal, (1 : ℝ) ∂ρ := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (μ := ρ) (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦
      (by fun_prop (disch := intro x; exact x.2.ne') : Continuous _).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [mul_nonneg hs.le x.2.le, div_nonneg hs.le x.2.le])
    (integrable_const _) (Eventually.of_forall fun x ↦ by
      have hc : Continuous fun s : ℝ ↦ Real.exp (-s * (x : ℝ) - s / (x : ℝ)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.continuousAt (x := 0)))

private lemma tendsto_posBivarLaplace_snd_nhdsGT_zero
    (ρ : Measure PosReal) [IsProbabilityMeasure ρ] {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t ↦ posBivarLaplace ρ s t) (𝓝[>] 0) (𝓝 (posLaplace ρ s)) := by
  unfold posBivarLaplace posLaplace
  refine tendsto_integral_filter_of_dominated_convergence (μ := ρ) (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦
      (by fun_prop (disch := intro x; exact x.2.ne') : Continuous _).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [mul_nonneg hs x.2.le, div_nonneg ht.le x.2.le])
    (integrable_const _) (Eventually.of_forall fun x ↦ by
      have hc : Continuous fun t : ℝ ↦ Real.exp (-s * (x : ℝ) - t / (x : ℝ)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.continuousAt (x := 0)))

private lemma abs_posF_diag_le {ρ ν : Measure PosReal} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {α lam s : ℝ} (hlam : 0 < lam)
    (hL : ∀ r : ℝ, 0 ≤ r → posLaplace ν r = (1 + r / lam) ^ (-α)) (hs : 0 < s) :
    |posF ρ ν (2 * posA ν s)| ≤ (1 + s / lam) ^ α * Real.exp (-2 * s) := by
  have hB : posB ν (2 * posA ν s / 2) = s := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]; exact posB_posA ν hs
  have hF_nonneg : 0 ≤ posF ρ ν (2 * posA ν s) := by
    unfold posF posH; rw [hB]
    exact div_nonneg (posBivarLaplace_pos ρ hs.le hs.le).le (posLaplace_pos ν hs.le).le
  rw [abs_of_nonneg hF_nonneg]; unfold posF posH
  rw [hB, hL s hs.le, div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ 1 + s / lam), neg_neg]
  have hG_le : posBivarLaplace ρ s s ≤ Real.exp (-2 * s) := by
    unfold posBivarLaplace
    calc
      ∫ x : PosReal, Real.exp (-s * (x : ℝ) - s / (x : ℝ)) ∂ρ
          ≤ ∫ _ : PosReal, Real.exp (-2 * s) ∂ρ := by
        refine integral_mono (integrable_posBivarLaplace_integrand ρ hs.le hs.le)
          (integrable_const _) fun x ↦ Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left (two_le_add_inv x.2) hs.le
        rw [mul_add, ← div_eq_mul_inv] at hmul; linarith
      _ = Real.exp (-2 * s) := by simp
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left hG_le (by positivity)

private lemma abs_posF'_diag_le {ρ ν : Measure PosReal} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {α lam s : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hL : ∀ r : ℝ, 0 ≤ r → posLaplace ν r = (1 + r / lam) ^ (-α))
    (hpsi : ∀ r : ℝ, 0 < r → posPsi ν r = (α / lam) / (1 + r / lam)) (hs : 1 ≤ s) :
    |posF' ρ ν (2 * posA ν s)| ≤
      (lam / α) * Real.exp 2 * (1 + s / lam) ^ (α + 1) * Real.exp (-2 * s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hB : posB ν (2 * posA ν s / 2) = s := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]; exact posB_posA ν hs0
  have hpos_arg : 0 < 1 + s / lam := by positivity
  have hdenom : posLaplace ν s * posPsi ν s = (α / lam) * (1 + s / lam) ^ (-α - 1) := by
    rw [hL s hs0.le, hpsi s hs0]
    have h1 : (1 + s / lam) ^ (-α) * (1 + s / lam) ^ (-1 : ℝ) = (1 + s / lam) ^ (-α - 1) := by
      rw [← Real.rpow_add hpos_arg]; ring_nf
    rw [← h1, Real.rpow_neg_one, div_eq_mul_inv]; ring
  have hG1_le : |posBivarLaplace₁ ρ s s| ≤ Real.exp 2 * Real.exp (-2 * s) := by
    have hnorm : |posBivarLaplace₁ ρ s s| ≤
        ∫ x : PosReal, |-(x : ℝ) * Real.exp (-s * (x : ℝ) - s / (x : ℝ))| ∂ρ := by
      unfold posBivarLaplace₁
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x : PosReal ↦ -(x : ℝ) * Real.exp (-s * (x : ℝ) - s / (x : ℝ)))
    refine hnorm.trans (le_trans (integral_mono (integrable_posBivarLaplace₁_integrand ρ hs0
        hs0.le).norm (integrable_const (Real.exp 2 * Real.exp (-2 * s))) fun x ↦ ?_) (by simp))
    rw [abs_mul, abs_neg, abs_of_pos x.2, abs_of_pos (Real.exp_pos _)]
    have htail := Real.exp_le_exp.mpr (by nlinarith [hs, two_le_add_inv x.2] :
      -(s - 1) * ((x : ℝ) + (x : ℝ)⁻¹) ≤ -2 * (s - 1))
    have hhead : (x : ℝ) * Real.exp (-((x : ℝ) + (x : ℝ)⁻¹)) ≤ 1 := by
      have hexp := Real.exp_le_exp.mpr (by linarith [inv_pos.mpr x.2] :
        -((x : ℝ) + (x : ℝ)⁻¹) ≤ -(1 * (x : ℝ)))
      simpa using (mul_le_mul_of_nonneg_left hexp x.2.le).trans (mul_exp_neg_mul_le one_pos)
    have hsplit : (x : ℝ) * Real.exp (-s * (x : ℝ) - s / (x : ℝ)) =
        ((x : ℝ) * Real.exp (-((x : ℝ) + (x : ℝ)⁻¹))) *
          Real.exp (-(s - 1) * ((x : ℝ) + (x : ℝ)⁻¹)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; rw [div_eq_mul_inv]; ring
    rw [hsplit]
    exact (mul_le_mul hhead htail (Real.exp_pos _).le zero_le_one).trans_eq
      (by rw [one_mul, ← Real.exp_add]; congr 1; ring)
  unfold posF' posHs
  rw [hB, div_div, abs_div, abs_of_pos (mul_pos (posLaplace_pos ν hs0.le) (posPsi_pos ν hs0)),
    hdenom]
  have hinv : ((α / lam) * (1 + s / lam) ^ (-α - 1))⁻¹ =
      (lam / α) * (1 + s / lam) ^ (α + 1) := by
    rw [mul_inv, ← Real.rpow_neg hpos_arg.le, inv_div]; ring_nf
  rw [div_eq_mul_inv, hinv]
  exact (mul_le_mul_of_nonneg_right hG1_le (by positivity)).trans_eq (by ring)

private lemma tendsto_rpow_one_add_div_mul_exp_neg (α lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ (1 + s / lam) ^ α * Real.exp (-c * s)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ ↦ 1 + s / lam) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_div_const hlam)
  have hconst := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α (c * lam)
    (mul_pos hc hlam)).comp hlin).const_mul (Real.exp (c * lam))
  rw [mul_zero] at hconst
  refine hconst.congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply]; rw [mul_left_comm, ← Real.exp_add]
  congr 2; field_simp [hlam.ne']; ring

/-- **Letac–Wesołowski Characterization**: if `μ` and `ν` are probability measures on `PosReal` such
that `(μ.prod ν).map (augmentationMap myF) = μ.prod ν` and `ν` is non-Dirac, then there exist
`α, lam > 0` such that `ν = posRealGamma α lam` and `μ = posRealGIG α lam`. -/
theorem letac_wesolowski_of_invariant {μ ν : Measure PosReal}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hinv : (μ.prod ν).map (augmentationMap myF) = μ.prod ν)
    (hν_ne : ∀ u₀ : PosReal, ν ≠ Measure.dirac u₀) :
    ∃ α lam : ℝ, 0 < α ∧ 0 < lam ∧ ν = posRealGamma α lam ∧ μ = posRealGIG α lam := by
  obtain ⟨α, lam, hα, hlam, hν_eq, hL_eq, hpsi_eq⟩ :=
    exists_gamma_params_of_invariant hinv hν_ne
  let μG := posRealGIG α lam; let _ := isProbabilityMeasure_posRealGIG α hlam
  have hinv_gig : (μG.prod ν).map (augmentationMap myF) = μG.prod ν := by
    rw [hν_eq]; exact map_augmentationMap_myF_gig_gamma hα hlam
  let W : ℝ → ℝ := fun w ↦ posF μ ν w * posF' μG ν w - posF' μ ν w * posF μG ν w
  have hW_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt W (W w) w := fun w hw ↦
    (((hasDerivAt_posF hinv hw).mul (hasDerivAt_posF' hinv_gig hw)).sub
      ((hasDerivAt_posF' hinv hw).mul (hasDerivAt_posF hinv_gig hw))).congr_deriv
      (by dsimp only [W]; ring)
  have hW_exp_const : ∀ w w₀ : ℝ, 0 < w → 0 < w₀ → W w = W w₀ * Real.exp (w - w₀) := by
    intro w w₀ hw hw₀
    have hderiv_exp : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ Real.exp (-t) * W t) 0 x :=
      fun x hx ↦ (((hasDerivAt_id x).neg.exp).mul (hW_deriv x hx)).congr_deriv (by ring)
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hderiv_exp x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hderiv_exp x hx).deriv) hw hw₀
    calc
      W w = Real.exp w * (Real.exp (-w) * W w) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp w * (Real.exp (-w₀) * W w₀) := congrArg (Real.exp w * ·) hconst
      _ = W w₀ * Real.exp (w - w₀) := by
        rw [mul_comm (Real.exp (-w₀)), mul_left_comm (Real.exp w), ← Real.exp_add]; ring_nf
  have hW_zero : ∀ w₀ : ℝ, 0 < w₀ → W w₀ = 0 := by
    intro w₀ hw₀
    have hW_lim : Tendsto (fun s : ℝ ↦ |W (2 * posA ν s)|) atTop (𝓝 0) := by
      let C : ℝ := 2 * (lam / α * Real.exp 2)
      have hbound : Tendsto (fun s : ℝ ↦ C * ((1 + s / lam) ^ (2 * α + 1) * Real.exp (-4 * s)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_rpow_one_add_div_mul_exp_neg (2 * α + 1) lam 4 hlam (by norm_num)).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
      have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
      have hrpow_mul : (1 + s / lam) ^ α * (1 + s / lam) ^ (α + 1) =
          (1 + s / lam) ^ (2 * α + 1) := by
        rw [← Real.rpow_add (by positivity : 0 < 1 + s / lam)]; ring_nf
      have hexp_mul : Real.exp (-2 * s) * Real.exp (-2 * s) = Real.exp (-4 * s) := by
        rw [← Real.exp_add]; ring_nf
      have hcross (ρ₁ ρ₂ : Measure PosReal) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
          |posF ρ₁ ν (2 * posA ν s) * posF' ρ₂ ν (2 * posA ν s)| ≤
            (lam / α * Real.exp 2) * ((1 + s / lam) ^ (2 * α + 1) * Real.exp (-4 * s)) := by
        rw [abs_mul]
        exact (mul_le_mul (abs_posF_diag_le hlam hL_eq hs0)
          (abs_posF'_diag_le hα hlam hL_eq hpsi_eq hs) (abs_nonneg _) (by positivity)).trans_eq
          (by rw [← hrpow_mul, ← hexp_mul]; ring)
      calc
        |W (2 * posA ν s)| = |posF μ ν (2 * posA ν s) * posF' μG ν (2 * posA ν s) -
            posF μG ν (2 * posA ν s) * posF' μ ν (2 * posA ν s)| := by dsimp only [W]; ring_nf
        _ ≤ |posF μ ν (2 * posA ν s) * posF' μG ν (2 * posA ν s)| +
            |posF μG ν (2 * posA ν s) * posF' μ ν (2 * posA ν s)| := abs_sub _ _
        _ ≤ C * ((1 + s / lam) ^ (2 * α + 1) * Real.exp (-4 * s)) := by
          dsimp only [C]; linarith [hcross μ μG, hcross μG μ]
    have h2A_top : Tendsto (fun s : ℝ ↦ 2 * posA ν s) atTop atTop :=
      (tendsto_posA_atTop ν).const_mul_atTop zero_lt_two
    have hle_ev : ∀ᶠ s : ℝ in atTop, |W w₀| ≤ |W (2 * posA ν s)| := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), h2A_top.eventually_ge_atTop w₀] with s hs hws
      have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
      have hA_pos : 0 < 2 * posA ν s := by
        have : 0 < posA ν s := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl hs0.le hs0
        linarith
      rw [hW_exp_const (2 * posA ν s) w₀ hA_pos hw₀, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (sub_nonneg.mpr hws))
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hW_lim hle_ev) (abs_nonneg _))
  have hFG_pos : ∀ w : ℝ, 0 < w → posF μG ν w ≠ 0 := fun w hw ↦ by
    have hw2 : 0 < posB ν (w / 2) := posB_pos ν (half_pos hw)
    exact (div_pos (posBivarLaplace_pos μG hw2.le hw2.le) (posLaplace_pos ν hw2.le)).ne'
  have hF_prop : ∃ C : ℝ, ∀ w : ℝ, 0 < w → posF μ ν w = C * posF μG ν w := by
    have hq_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ posF μ ν t / posF μG ν t) 0 w :=
      fun w hw ↦ ((hasDerivAt_posF hinv hw).div (hasDerivAt_posF hinv_gig hw)
        (hFG_pos w hw)).congr_deriv (by
          have hW0 := hW_zero w hw; dsimp only [W] at hW0; rw [div_eq_zero_iff]; left; linarith)
    refine ⟨posF μ ν 1 / posF μG ν 1, fun w hw ↦ ?_⟩
    exact (div_eq_iff (hFG_pos w hw)).mp (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hq_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hq_deriv x hx).deriv) hw one_pos)
  rcases hF_prop with ⟨C, hFC⟩
  have hC_one : C = 1 := by
    have hdiag : ∀ s ∈ Ioi (0 : ℝ), posBivarLaplace μ s s = C * posBivarLaplace μG s s := by
      intro s hs
      have hA_pos : 0 < 2 * posA ν s := by
        have : 0 < posA ν s := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl hs.le hs
        linarith
      have h1 := hFC (2 * posA ν s) hA_pos
      have hB : posB ν (2 * posA ν s / 2) = s := by
        rw [mul_div_cancel_left₀ _ two_ne_zero]; exact posB_posA ν hs
      unfold posF posH at h1; rw [hB] at h1
      have hφs : posLaplace ν s ≠ 0 := (posLaplace_pos ν hs.le).ne'
      rw [mul_div_assoc', div_eq_div_iff hφs hφs] at h1; exact mul_right_cancel₀ hφs h1
    linarith [tendsto_nhds_unique ((tendsto_posBivarLaplace_diag_nhdsGT_zero μ).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hdiag)))
      ((tendsto_posBivarLaplace_diag_nhdsGT_zero μG).const_mul C)]
  have hG_eq : ∀ s t : ℝ, 0 < s → 0 < t → posBivarLaplace μ s t = posBivarLaplace μG s t := by
    intro s t hs ht
    have hAs : 0 < posA ν s := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl hs.le hs
    have hAt : 0 < posA ν t := by rw [← posA_zero ν]; exact strictMonoOn_posA ν le_rfl ht.le ht
    have h1 := posH_posB_eq_posF hinv hAs hAt
    have h2 := posH_posB_eq_posF hinv_gig hAs hAt
    rw [posB_posA ν hs, posB_posA ν ht] at h1 h2
    have hH : posH μ ν s t = posH μG ν s t := by
      rw [h1, h2, hFC _ (add_pos hAs hAt), hC_one, one_mul]
    unfold posH at hH
    have hφt : posLaplace ν t ≠ 0 := (posLaplace_pos ν ht.le).ne'
    exact (div_eq_div_iff hφt hφt).mp hH |> mul_right_cancel₀ hφt
  have hL_mu : ∀ s : ℝ, 0 ≤ s → posLaplace μ s = posLaplace μG s := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs_pos
    · rw [posLaplace_zero μ, posLaplace_zero μG]
    · exact tendsto_nhds_unique ((tendsto_posBivarLaplace_snd_nhdsGT_zero μ hs_pos.le).congr'
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ hG_eq s t hs_pos ht)))
        (tendsto_posBivarLaplace_snd_nhdsGT_zero μG hs_pos.le)
  exact ⟨α, lam, hα, hlam, hν_eq, ext_of_forall_integral_exp_neg_mul_posReal hL_mu⟩

end LetacWesolowski

/-! ### Dirac Fixed-Point Witness (Example 4) -/

section DiracCounterexample

/-- **Dirac fixed-point witness**: taking `μ₀ = δ_{1/2}` and `ν₀ = δ_{3/2}` on `PosReal`, the point
`(1/2, 3/2)` is fixed by `augmentationMap myF`, so `μ₀.prod ν₀` is preserved and
`randFunKernel myF measurable_myF ν₀` is `μ₀`-reversible, while `ν₀` is not a Gamma distribution
(neither on `PosReal` nor pushed forward to `ℝ`). -/
theorem example4_dirac_counterexample :
    let x₀ : PosReal := ⟨1 / 2, by norm_num⟩
    let u₀ : PosReal := ⟨3 / 2, by norm_num⟩
    let μ₀ : Measure PosReal := Measure.dirac x₀
    let ν₀ : Measure PosReal := Measure.dirac u₀
    (μ₀.prod ν₀).map (augmentationMap myF) = μ₀.prod ν₀ ∧
      (randFunKernel myF measurable_myF ν₀).IsReversible μ₀ ∧
      (∀ α lam : ℝ, 0 < α → 0 < lam → ν₀ ≠ posRealGamma α lam) ∧
      (∀ α lam : ℝ, 0 < α → 0 < lam → ν₀.map Subtype.val ≠ gammaMeasure α lam) := by
  intro x₀ u₀ μ₀ ν₀
  have hfix : augmentationMap myF (x₀, u₀) = (x₀, u₀) := by
    rw [augmentationMap_apply]
    ext
    · rw [coe_myF]; norm_num [x₀, u₀]
    · rw [coe_augmentationFun_myF]; norm_num [x₀, u₀]
  have hmap : (μ₀.prod ν₀).map (augmentationMap myF) = μ₀.prod ν₀ := by
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' measurable_augmentationMap_myF, hfix]
  have hrev : (randFunKernel myF measurable_myF ν₀).IsReversible μ₀ := by
    have hfun : (fun p : PosReal × PosReal ↦ (myF p, augmentationFun myF p)) =
        augmentationMap myF := funext fun p ↦ (augmentationMap_apply myF p).symm
    refine isReversible_randFunKernel_of_involutive_measurePreserving measurable_myF
      measurable_augmentationFun_myF ?_ ?_
    · rw [hfun]; exact involutive_augmentationMap_myF
    · rw [hfun]; exact hmap
  refine ⟨hmap, hrev, fun α lam _ _ ↦ (posRealGamma_ne_dirac α lam u₀).symm,
    fun α lam _ _ h ↦ ?_⟩
  have hdir : ν₀.map Subtype.val = Measure.dirac (u₀ : ℝ) :=
    Measure.map_dirac' measurable_subtype_coe _
  have h0 : gammaMeasure α lam {(u₀ : ℝ)} = 0 := measure_singleton (u₀ : ℝ)
  rw [← h, hdir, Measure.dirac_apply_of_mem (Set.mem_singleton (u₀ : ℝ))] at h0
  exact one_ne_zero h0

end DiracCounterexample

end Papers.arxiv_2408_08646
