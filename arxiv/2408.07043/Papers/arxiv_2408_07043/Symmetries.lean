/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.Evolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Spatial Reflection Symmetries and Peakon Traveling Waves for the `b`-Family

This file constructs the odd spatial reflections `reflectH1` on `H¹(ℝ)` and `reflectH2` on `H²(ℝ)`
preserving weak `b`-family solutions, and constructs the explicit peakon traveling-wave family
`peakonH1 c t = c exp(-|· - c t|)` solving `\eqref{bfam}` weakly for every `b, c ∈ ℝ`.

## Main declarations

* `Papers.«arxiv-2408.07043».reflectH1`, `Papers.«arxiv-2408.07043».reflectH2`
* `Papers.«arxiv-2408.07043».h1ValueL_reflectH1_ae`,
  `Papers.«arxiv-2408.07043».h1DerivL_reflectH1_ae`
* `Papers.«arxiv-2408.07043».h2ToH1L_reflectH2`,
  `Papers.«arxiv-2408.07043».h2ValueL_reflectH2_ae`,
  `Papers.«arxiv-2408.07043».h2DerivL_reflectH2_ae`,
  `Papers.«arxiv-2408.07043».h2SecondDerivL_reflectH2_ae`
* `Papers.«arxiv-2408.07043».isWeakBFamilySolution_reflectH1`
* `Papers.«arxiv-2408.07043».peakonH1`, `Papers.«arxiv-2408.07043».h1ValueL_peakonH1_ae`,
  `Papers.«arxiv-2408.07043».h1DerivL_peakonH1_ae`, `Papers.«arxiv-2408.07043».peakonH1_ne_zero`,
  `Papers.«arxiv-2408.07043».integrable_peakonH1`,
  `Papers.«arxiv-2408.07043».integral_abs_peakonH1`,
  `Papers.«arxiv-2408.07043».isWeakBFamilySolution_peakonH1`

## Source correspondence

* `preprint.tex`: Section 1 peakon traveling waves, and
  left-half-line reflection symmetry in Theorem `\ref{TH4}`.

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Spatial reflection symmetries `u(t, x) ↦ -u(t, -x)` -/

private def reflectAffineMap : ℝ ≃ᵃⁱ[ℝ] ℝ :=
  (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv

/-- Odd spatial reflection `u ↦ (x ↦ -u (-x))` on `H¹(ℝ)`. -/
def reflectH1 : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
  -W1p.compAffineIsometryEquivL reflectAffineMap (by simp [reflectAffineMap])

private def negReflectLp2 : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  -(Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ -x)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

private lemma negReflectLp2_ae (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (negReflectLp2 f : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(f (-x)) := by
  rw [negReflectLp2, neg_apply]
  filter_upwards [Lp.coeFn_neg ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ -x)
      (Measure.measurePreserving_neg volume)).toContinuousLinearMap f),
    Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)] with x hn hc
  rw [hn, Pi.neg_apply]
  change -(Lp.compMeasurePreserving (fun y ↦ -y) (Measure.measurePreserving_neg volume) f x) = _
  rw [hc]
  rfl

/-- Almost-everywhere value formula `(reflectH1 u)(x) = -u(-x)`. -/
theorem h1ValueL_reflectH1_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ValueL (reflectH1 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(h1ValueL u (-x)) := by
  have h1 := (W1p.value_compAffineIsometryEquivL_ae reflectAffineMap
    (by simp [reflectAffineMap] : ((⊤ : Opens ℝ) : Set ℝ) = reflectAffineMap ⁻¹' (⊤ : Opens ℝ))
    u).filter_mono (ae_mono restrict_top_volume_eq.ge)
  rw [reflectH1, neg_apply, map_neg]
  filter_upwards [Lp.coeFn_neg (h1ValueL (W1p.compAffineIsometryEquivL reflectAffineMap _ u)),
    h1] with x hn hv
  rw [hn, Pi.neg_apply, coeFn_h1ValueL, coeFn_h1ValueL, hv]
  rfl

/-- Almost-everywhere derivative formula `(reflectH1 u)'(x) = u'(-x)`. -/
theorem h1DerivL_reflectH1_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1DerivL (reflectH1 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h1DerivL u (-x) := by
  have h1 := (W1p.gradient_compAffineIsometryEquivL_ae reflectAffineMap
    (by simp [reflectAffineMap] : ((⊤ : Opens ℝ) : Set ℝ) = reflectAffineMap ⁻¹' (⊤ : Opens ℝ))
    u).filter_mono (ae_mono restrict_top_volume_eq.ge)
  rw [reflectH1, neg_apply, map_neg]
  filter_upwards [Lp.coeFn_neg (h1DerivL (W1p.compAffineIsometryEquivL reflectAffineMap _ u)),
    h1] with x hn hg
  rw [hn, Pi.neg_apply, coeFn_h1DerivL, coeFn_h1DerivL, hg]
  change -((LinearIsometryEquiv.neg ℝ).symm (W1p.gradient u (-x))) = W1p.gradient u (-x)
  simp

private lemma bFamilyFluxDeriv_reflectH1_ae (b : ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (bFamilyFluxDeriv b (reflectH1 u) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ -(bFamilyFluxDeriv b u (-x)) := by
  have hden : bFamilyDensity b (reflectH1 u) =ᵐ[volume] fun y ↦ bFamilyDensity b u (-y) := by
    filter_upwards [h1ValueL_reflectH1_ae u, h1DerivL_reflectH1_ae u] with y hv hd
    rw [bFamilyDensity_def, bFamilyDensity_def, hv, hd]; ring
  have hdpot : ∀ x : ℝ,
      bFamilyDerivPotential b (reflectH1 u) x = -bFamilyDerivPotential b u (-x) := fun x ↦ by
    rw [bFamilyDerivPotential_def, bFamilyDerivPotential_def, helmholtzDerivConv1D_congr_ae hden x,
      helmholtzDerivConv1D_def, helmholtzDerivConv1D_def, ← integral_neg,
      ← integral_neg_eq_self
        (fun y ↦ helmholtzDerivKernel1D (x - y) * bFamilyDensity b u (-y)) volume]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hsub : x - -y = -(-x - y) := by ring
    rw [neg_neg, hsub, helmholtzDerivKernel1D_neg]
    ring
  have hneg_ae := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (bFamilyFluxDeriv_ae b u)
  filter_upwards [bFamilyFluxDeriv_ae b (reflectH1 u), h1ValueL_reflectH1_ae u,
    h1DerivL_reflectH1_ae u, hneg_ae] with x hf1 hv hd hf2
  rw [hf1, hv, hd, hdpot x, hf2]
  ring

/-- Spatial reflection `u(t, x) ↦ -u(t, -x)` preserves weak solutions of `\eqref{bfam}`. -/
theorem isWeakBFamilySolution_reflectH1 {b : ℝ} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hw : IsWeakBFamilySolution b u) :
    IsWeakBFamilySolution b (fun t ↦ reflectH1 (u t)) := by
  rw [isWeakBFamilySolution_iff_hasDerivWithinAt_l2] at hw ⊢
  refine ⟨reflectH1.continuous.comp_continuousOn hw.1, fun t ht ↦ ?_⟩
  have heq_val : (fun s ↦ h1ValueL (reflectH1 (u s))) = fun s ↦ negReflectLp2 (h1ValueL (u s)) := by
    funext s
    exact Lp.ext ((h1ValueL_reflectH1_ae (u s)).trans (negReflectLp2_ae (h1ValueL (u s))).symm)
  have heq_flux : -bFamilyFluxDeriv b (reflectH1 (u t)) =
      negReflectLp2 (-bFamilyFluxDeriv b (u t)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (bFamilyFluxDeriv b (reflectH1 (u t))),
      bFamilyFluxDeriv_reflectH1_ae b (u t),
      negReflectLp2_ae (-bFamilyFluxDeriv b (u t)),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
        (Lp.coeFn_neg (bFamilyFluxDeriv b (u t)))] with x h1 h2 h3 h4
    rw [h1, Pi.neg_apply, h2, h3, h4, Pi.neg_apply]
  rw [heq_val, heq_flux]
  exact negReflectLp2.hasFDerivAt.comp_hasDerivWithinAt t (hw.2 t ht)

private lemma h1ValueL_reflect_h2Deriv_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h1ValueL (-reflectH1 (h2DerivToH1L u)) = h1DerivL (reflectH1 (h2ToH1L u)) := by
  apply Lp.ext
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (h1ValueL (reflectH1 (h2DerivToH1L u))),
    h1ValueL_reflectH1_ae (h2DerivToH1L u), h1DerivL_reflectH1_ae (h2ToH1L u)] with x hn hv hd
  rw [hn, Pi.neg_apply, hv, hd, neg_neg, h1ValueL_h2DerivToH1L, h2DerivL_apply]

private def reflectH2Fun (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2MkOfH1Deriv (reflectH1 (h2ToH1L u)) (-reflectH1 (h2DerivToH1L u))
    (h1ValueL_reflect_h2Deriv_eq u)

private lemma h2ValueL_reflectH2Fun_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ValueL (reflectH2Fun u) = negReflectLp2 (h2ValueL u) := by
  rw [reflectH2Fun, h2ValueL_h2MkOfH1Deriv]
  apply Lp.ext
  filter_upwards [h1ValueL_reflectH1_ae (h2ToH1L u), negReflectLp2_ae (h2ValueL u)] with x h1 h2
  rw [h1, h2, h2ValueL_apply]

private lemma norm_negReflectLp2 (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖negReflectLp2 f‖ = ‖f‖ := by
  rw [negReflectLp2, neg_apply, norm_neg]
  exact (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ -x)
    (Measure.measurePreserving_neg volume)).norm_map f

private lemma norm_reflectH2Fun_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖reflectH2Fun u‖ = ‖u‖ := by
  have h0 : ‖h2ValueL (reflectH2Fun u)‖ = ‖h2ValueL u‖ := by
    rw [h2ValueL_reflectH2Fun_eq, norm_negReflectLp2]
  have h1 : ‖h2DerivL (reflectH2Fun u)‖ = ‖h2DerivL u‖ := by
    have heq : h2DerivL (reflectH2Fun u) = -negReflectLp2 (h2DerivL u) := by
      apply Lp.ext
      rw [reflectH2Fun, h2DerivL_h2MkOfH1Deriv]
      filter_upwards [h1DerivL_reflectH1_ae (h2ToH1L u),
        Lp.coeFn_neg (negReflectLp2 (h2DerivL u)),
        negReflectLp2_ae (h2DerivL u)] with x h1' h2' h3'
      rw [h1', h2', Pi.neg_apply, h3', neg_neg, h2DerivL_apply]
    rw [heq, norm_neg, norm_negReflectLp2]
  have h2 : ‖h2SecondDerivL (reflectH2Fun u)‖ = ‖h2SecondDerivL u‖ := by
    have heq : h2SecondDerivL (reflectH2Fun u) = negReflectLp2 (h2SecondDerivL u) := by
      apply Lp.ext
      rw [reflectH2Fun, h2SecondDerivL_h2MkOfH1Deriv, map_neg]
      filter_upwards [Lp.coeFn_neg (h1DerivL (reflectH1 (h2DerivToH1L u))),
        h1DerivL_reflectH1_ae (h2DerivToH1L u),
        negReflectLp2_ae (h2SecondDerivL u)] with x h1' h2' h3'
      rw [h1', Pi.neg_apply, h2', h3', h1DerivL_h2DerivToH1L]
    rw [heq, norm_negReflectLp2]
  have hsq : ‖reflectH2Fun u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_h2_eq (reflectH2Fun u), norm_sq_h2_eq u, h0, h1, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def reflectH2LinearMap :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →ₗ[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 2 where
  toFun := reflectH2Fun
  map_add' u v := h2ValueL_injective <| by
    rw [map_add, h2ValueL_reflectH2Fun_eq, h2ValueL_reflectH2Fun_eq, h2ValueL_reflectH2Fun_eq,
      map_add, map_add]
  map_smul' c u := h2ValueL_injective <| by
    rw [RingHom.id_apply, map_smul, h2ValueL_reflectH2Fun_eq, h2ValueL_reflectH2Fun_eq,
      map_smul, map_smul]

/-- Odd spatial reflection `u ↦ (x ↦ -u (-x))` on `H²(ℝ)`. -/
def reflectH2 : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  reflectH2LinearMap.mkContinuous 1 fun u ↦ by
    change ‖reflectH2Fun u‖ ≤ 1 * ‖u‖
    rw [one_mul, norm_reflectH2Fun_eq]

@[grind =] theorem h2ToH1L_reflectH2 (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ToH1L (reflectH2 u) = reflectH1 (h2ToH1L u) :=
  h2ToH1L_h2MkOfH1Deriv _ _ (h1ValueL_reflect_h2Deriv_eq u)

theorem h2ValueL_reflectH2_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2ValueL (reflectH2 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(h2ValueL u (-x)) := by
  rw [h2ValueL_apply, h2ToH1L_reflectH2]
  filter_upwards [h1ValueL_reflectH1_ae (h2ToH1L u)] with x hx
  rwa [← h2ValueL_apply] at hx

theorem h2DerivL_reflectH2_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2DerivL (reflectH2 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2DerivL u (-x) := by
  rw [h2DerivL_apply, h2ToH1L_reflectH2]
  filter_upwards [h1DerivL_reflectH1_ae (h2ToH1L u)] with x hx
  rwa [← h2DerivL_apply] at hx

theorem h2SecondDerivL_reflectH2_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2SecondDerivL (reflectH2 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(h2SecondDerivL u (-x)) := by
  change (h2SecondDerivL (reflectH2Fun u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(h2SecondDerivL u (-x))
  rw [reflectH2Fun, h2SecondDerivL_h2MkOfH1Deriv, map_neg]
  filter_upwards [Lp.coeFn_neg (h1DerivL (reflectH1 (h2DerivToH1L u))),
    h1DerivL_reflectH1_ae (h2DerivToH1L u)] with x hn hg
  rw [hn, Pi.neg_apply, hg, h1DerivL_h2DerivToH1L]

/-! ### Peakon traveling-wave solutions `u(t, x) = c exp(-|x - c t|)` -/

private lemma memLp_two_expAbsWeight : MemLp expAbsWeight 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq continuous_expAbsWeight.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ (expAbsWeight x) ^ 2) = fun x ↦ Real.exp (-(2 * |x|)) := by
    ext x; rw [expAbsWeight_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]
  exact TauCeti.integrable_exp_neg_mul_abs two_pos

private lemma memLp_two_expAbsWeightDeriv :
    MemLp (fun x : ℝ ↦ innerSL ℝ (expAbsWeightDeriv x)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ innerSL ℝ (expAbsWeightDeriv x)) volume :=
    (innerSL ℝ (E := ℝ)).continuous.comp_aestronglyMeasurable
      measurable_expAbsWeightDeriv.aestronglyMeasurable
  refine memLp_two_expAbsWeight.mono' hm (.of_forall fun x ↦ ?_)
  have hnorm : ‖innerSL ℝ (expAbsWeightDeriv x)‖ = |expAbsWeightDeriv x| := by
    rw [innerSL_apply_norm, Real.norm_eq_abs]
  rw [hnorm]
  exact abs_expAbsWeightDeriv_le x

private lemma integral_deriv_mul_expAbsWeight (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * expAbsWeight x =
      -∫ x : ℝ, (φ : ℝ → ℝ) x * expAbsWeightDeriv x := by
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max r 0 + 1
  have hR0 : 0 < R := by positivity
  have hsupp_zero : ∀ f : ℝ → ℝ, tsupport f ⊆ tsupport (φ : ℝ → ℝ) → ∀ x : ℝ, R ≤ |x| →
      f x = 0 := fun f hf x hx ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hb := hr (hf hm)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith [le_max_left r 0]
  have hi_l : Integrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * expAbsWeight x) volume := by
    obtain ⟨C, hC⟩ := (φ.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
      φ.hasCompactSupport.deriv
    exact integrable_expAbsWeight.bdd_mul
      (φ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable (.of_forall hC)
  have hi_r : Integrable (fun x : ℝ ↦ (φ : ℝ → ℝ) x * expAbsWeightDeriv x) volume := by
    obtain ⟨C, hC⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hde : Integrable expAbsWeightDeriv volume :=
      integrable_expAbsWeight.mono' measurable_expAbsWeightDeriv.aestronglyMeasurable
        (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_expAbsWeightDeriv_le x)
    exact hde.bdd_mul φ.contDiff.continuous.aestronglyMeasurable (.of_forall hC)
  have hsplit : ∀ f : ℝ → ℝ, Integrable f volume → (∀ x, R ≤ |x| → f x = 0) →
      ∫ x : ℝ, f x = (∫ x in (-R)..0, f x) + ∫ x in 0..R, f x := fun f hf hsupp ↦ by
    have hI : ∫ x : ℝ, f x = ∫ x in (-R)..R, f x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hsupp x ?_
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · exact (neg_le_abs x).trans' (by linarith)
      · exact h2.le.trans (le_abs_self x)
    rw [hI, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := -R) (b := 0)) (hf.intervalIntegrable (a := 0) (b := R))]
  have h1_supp : ∀ x, R ≤ |x| → deriv (φ : ℝ → ℝ) x * expAbsWeight x = 0 := fun x hx ↦ by
    rw [hsupp_zero _ tsupport_deriv_subset x hx, zero_mul]
  have h2_supp : ∀ x, R ≤ |x| → (φ : ℝ → ℝ) x * expAbsWeightDeriv x = 0 := fun x hx ↦ by
    rw [hsupp_zero _ Subset.rfl x hx, zero_mul]
  have hL_neg : (∫ x in (-R)..0, deriv (φ : ℝ → ℝ) x * expAbsWeight x) +
      (∫ x in (-R)..0, (φ : ℝ → ℝ) x * expAbsWeightDeriv x) = (φ : ℝ → ℝ) 0 := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * Real.exp x) volume (-R) 0 :=
      ((φ.contDiff.continuous_deriv (by simp)).mul Real.continuous_exp).intervalIntegrable (-R) 0
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (φ : ℝ → ℝ) x * Real.exp x) volume (-R) 0 :=
      (φ.contDiff.continuous.mul Real.continuous_exp).intervalIntegrable (-R) 0
    have hcongr1 : ∫ x in (-R)..0, deriv (φ : ℝ → ℝ) x * expAbsWeight x =
        ∫ x in (-R)..0, deriv (φ : ℝ → ℝ) x * Real.exp x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith), mem_Icc] at hx
      rw [expAbsWeight_def, abs_of_nonpos hx.2, neg_neg]
    have hcongr2 : ∫ x in (-R)..0, (φ : ℝ → ℝ) x * expAbsWeightDeriv x =
        ∫ x in (-R)..0, (φ : ℝ → ℝ) x * Real.exp x := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hae] with x hx0 hxI
      have hxlt : x < 0 := lt_of_le_of_ne hxI.2 hx0
      rw [expAbsWeightDeriv_def, sign_neg hxlt, SignType.coe_neg_one, abs_of_neg hxlt, neg_neg,
        neg_neg]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (φ : ℝ → ℝ) x * Real.exp x)
      (f' := fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * Real.exp x + (φ : ℝ → ℝ) x * Real.exp x)
      (a := -R) (b := 0)
      (fun x _ ↦ ((φ.contDiff.differentiable (by simp) x).hasDerivAt).mul (Real.hasDerivAt_exp x))
      (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, Real.exp_zero, mul_one,
      hsupp_zero _ Subset.rfl (-R) (by simp [abs_of_pos hR0]), zero_mul, sub_zero] at hftc
    rw [hcongr1, hcongr2, hftc]
  have hR_pos : (∫ x in (0 : ℝ)..R, deriv (φ : ℝ → ℝ) x * expAbsWeight x) +
      (∫ x in (0 : ℝ)..R, (φ : ℝ → ℝ) x * expAbsWeightDeriv x) = -(φ : ℝ → ℝ) 0 := by
    have hi1 :
        IntervalIntegrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * Real.exp (-x)) volume 0 R :=
      ((φ.contDiff.continuous_deriv (by simp)).mul
        (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 R
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (φ : ℝ → ℝ) x * (-Real.exp (-x))) volume 0 R :=
      (φ.contDiff.continuous.mul
        (Real.continuous_exp.comp continuous_neg).neg).intervalIntegrable 0 R
    have hcongr1 : ∫ x in (0 : ℝ)..R, deriv (φ : ℝ → ℝ) x * expAbsWeight x =
        ∫ x in (0 : ℝ)..R, deriv (φ : ℝ → ℝ) x * Real.exp (-x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hR0.le, mem_Icc] at hx
      rw [expAbsWeight_def, abs_of_nonneg hx.1]
    have hcongr2 : ∫ x in (0 : ℝ)..R, (φ : ℝ → ℝ) x * expAbsWeightDeriv x =
        ∫ x in (0 : ℝ)..R, (φ : ℝ → ℝ) x * (-Real.exp (-x)) := by
      rw [intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_of_le hR0.le]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards with x hxI
      have hxgt : 0 < x := hxI.1
      rw [expAbsWeightDeriv_def, sign_pos hxgt, SignType.coe_one, abs_of_pos hxgt]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (φ : ℝ → ℝ) x * Real.exp (-x))
      (f' := fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * Real.exp (-x) + (φ : ℝ → ℝ) x * (-Real.exp (-x)))
      (a := 0) (b := R)
      (fun x _ ↦ ((φ.contDiff.differentiable (by simp) x).hasDerivAt).mul
        (by simpa using (hasDerivAt_id' x).neg.exp))
      (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, neg_zero, Real.exp_zero, mul_one,
      hsupp_zero _ Subset.rfl R (by simp [abs_of_pos hR0]), zero_mul, zero_sub] at hftc
    rw [hcongr1, hcongr2, hftc]
  rw [hsplit _ hi_l h1_supp, hsplit _ hi_r h2_supp]
  linarith

private lemma exists_expAbsWeightH1 :
    ∃ w : W1p (volume : Measure ℝ) ⊤ 2,
      (h1ValueL w : ℝ → ℝ) =ᵐ[volume] expAbsWeight ∧
      (h1DerivL w : ℝ → ℝ) =ᵐ[volume] expAbsWeightDeriv := by
  have hm0 : MemLp expAbsWeight 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]; exact memLp_two_expAbsWeight
  have hm1 : MemLp (fun x ↦ innerSL ℝ (expAbsWeightDeriv x)) 2
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]; exact memLp_two_expAbsWeightDeriv
  have hw_line : HasWeakLineDerivOn volume ⊤ expAbsWeight expAbsWeightDeriv 1 := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      integrable_expAbsWeight.locallyIntegrable.locallyIntegrableOn _,
      (integrable_expAbsWeight.mono' measurable_expAbsWeightDeriv.aestronglyMeasurable
        (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_expAbsWeightDeriv_le x)
      ).locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
    have h1 : ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • expAbsWeight x =
        ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * expAbsWeight x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
        smul_eq_mul]
    rw [h1, integral_deriv_mul_expAbsWeight]
    simp only [smul_eq_mul]
  have hw_f : HasWeakFDerivOn volume ⊤ expAbsWeight (fun x ↦ innerSL ℝ (expAbsWeightDeriv x)) := by
    rw [hasWeakFDerivOn_iff]
    intro t
    have hs : HasWeakLineDerivOn volume ⊤ expAbsWeight (t • expAbsWeightDeriv) t := by
      simpa only [smul_eq_mul, mul_one] using hw_line.smul_direction t
    refine hs.congr_ae_deriv (.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  obtain ⟨w, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hm0 hm1 hw_f
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hval.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
    rwa [coeFn_h1ValueL]
  · filter_upwards [hgrad.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
    rw [coeFn_h1DerivL, hx]
    exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply (expAbsWeightDeriv x)

private def expAbsWeightH1 : W1p (volume : Measure ℝ) ⊤ 2 :=
  Classical.choose exists_expAbsWeightH1

private lemma h1ValueL_expAbsWeightH1_ae :
    (h1ValueL expAbsWeightH1 : ℝ → ℝ) =ᵐ[volume] expAbsWeight :=
  (Classical.choose_spec exists_expAbsWeightH1).1

private lemma h1DerivL_expAbsWeightH1_ae :
    (h1DerivL expAbsWeightH1 : ℝ → ℝ) =ᵐ[volume] expAbsWeightDeriv :=
  (Classical.choose_spec exists_expAbsWeightH1).2

/-- Peakon traveling-wave profile `u(t, x) = c * exp(-|x - c t|)` in `H¹(ℝ)`. -/
def peakonH1 (c t : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  W1p.compAffineIsometryEquivL (AffineIsometryEquiv.constVAdd ℝ ℝ (-c * t))
    (by simp [AffineIsometryEquiv.coe_constVAdd]) (c • expAbsWeightH1)

theorem h1ValueL_peakonH1_ae (c t : ℝ) :
    (h1ValueL (peakonH1 c t) : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * expAbsWeight (x - c * t) := by
  have h1 := (W1p.value_compAffineIsometryEquivL_ae
    (AffineIsometryEquiv.constVAdd ℝ ℝ (-c * t))
    (by simp [AffineIsometryEquiv.coe_constVAdd] :
      ((⊤ : Opens ℝ) : Set ℝ) = AffineIsometryEquiv.constVAdd ℝ ℝ (-c * t) ⁻¹' (⊤ : Opens ℝ))
    (c • expAbsWeightH1)).filter_mono (ae_mono restrict_top_volume_eq.ge)
  have hsc : (h1ValueL (c • expAbsWeightH1) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ c * expAbsWeight y := by
    filter_upwards [Lp.coeFn_smul c (h1ValueL expAbsWeightH1),
      h1ValueL_expAbsWeightH1_ae] with y h1' h2'
    rw [map_smul, h1', Pi.smul_apply, smul_eq_mul, h2']
  have hsc_shift := (measurePreserving_add_left (volume : Measure ℝ)
    (-c * t)).quasiMeasurePreserving.ae hsc
  filter_upwards [h1, hsc_shift] with x hx1 hx2
  rw [peakonH1, coeFn_h1ValueL, hx1, ← coeFn_h1ValueL, AffineIsometryEquiv.coe_constVAdd]
  simp only [vadd_eq_add] at hx2 ⊢
  rw [show x - c * t = -c * t + x by ring]
  exact hx2

theorem h1DerivL_peakonH1_ae (c t : ℝ) :
    (h1DerivL (peakonH1 c t) : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * expAbsWeightDeriv (x - c * t) := by
  have h1 := (W1p.gradient_compAffineIsometryEquivL_ae
    (AffineIsometryEquiv.constVAdd ℝ ℝ (-c * t))
    (by simp [AffineIsometryEquiv.coe_constVAdd] :
      ((⊤ : Opens ℝ) : Set ℝ) = AffineIsometryEquiv.constVAdd ℝ ℝ (-c * t) ⁻¹' (⊤ : Opens ℝ))
    (c • expAbsWeightH1)).filter_mono (ae_mono restrict_top_volume_eq.ge)
  have hsc : (h1DerivL (c • expAbsWeightH1) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ c * expAbsWeightDeriv y := by
    filter_upwards [Lp.coeFn_smul c (h1DerivL expAbsWeightH1),
      h1DerivL_expAbsWeightH1_ae] with y h1' h2'
    rw [map_smul, h1', Pi.smul_apply, smul_eq_mul, h2']
  have hsc_shift := (measurePreserving_add_left (volume : Measure ℝ)
    (-c * t)).quasiMeasurePreserving.ae hsc
  filter_upwards [h1, hsc_shift] with x hx1 hx2
  rw [peakonH1, coeFn_h1DerivL, hx1, ← coeFn_h1DerivL]
  change h1DerivL (c • expAbsWeightH1) ((AffineIsometryEquiv.constVAdd ℝ ℝ (-c * t)) x) = _
  rw [AffineIsometryEquiv.coe_constVAdd]
  simp only [vadd_eq_add] at hx2 ⊢
  rw [show x - c * t = -c * t + x by ring]
  exact hx2

theorem peakonH1_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) : peakonH1 c t ≠ 0 := fun h ↦ by
  have hae : (fun x : ℝ ↦ c * expAbsWeight (x - c * t)) =ᵐ[volume] (0 : ℝ → ℝ) :=
    (h1ValueL_peakonH1_ae c t).symm.trans (by
      rw [h, map_zero]; exact Lp.coeFn_zero ℝ 2 volume)
  have hcont : Continuous fun x : ℝ ↦ c * expAbsWeight (x - c * t) :=
    continuous_const.mul (continuous_expAbsWeight.comp (continuous_id.sub continuous_const))
  have h0 := congrFun
    ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) hcont continuous_zero).mp hae) (c * t)
  simp only [sub_self, expAbsWeight_zero, mul_one, Pi.zero_apply] at h0
  exact hc h0

theorem integrable_peakonH1 (c t : ℝ) :
    Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume := by
  have hsh : Integrable (fun x : ℝ ↦ c * expAbsWeight (x - c * t)) volume :=
    (integrable_expAbsWeight.comp_sub_right (c * t)).const_mul c
  exact hsh.congr (h1ValueL_peakonH1_ae c t).symm

theorem integral_abs_peakonH1 (c t : ℝ) :
    ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| = 2 * |c| := by
  have hcongr : ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| =
      ∫ x : ℝ, |c| * expAbsWeight (x - c * t) := by
    refine integral_congr_ae ((h1ValueL_peakonH1_ae c t).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, abs_mul, abs_of_nonneg (expAbsWeight_nonneg _)]
  rw [hcongr, integral_const_mul, integral_sub_right_eq_self expAbsWeight (c * t),
    integral_expAbsWeight]
  ring

private lemma helmholtzConv1D_expAbsWeight_two (z : ℝ) :
    helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) z =
      (2 / 3 : ℝ) * expAbsWeight z - (1 / 3 : ℝ) * expAbsWeight (2 * z) := by
  have even_reduce : ∀ t : ℝ, t ≤ 0 →
      helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) t =
        (2 / 3 : ℝ) * expAbsWeight t - (1 / 3 : ℝ) * expAbsWeight (2 * t) := by
    intro t ht
    rw [helmholtzConv1D_def]
    simp_rw [helmholtzKernel1D_def, expAbsWeight_def]
    have hmul : ∫ y : ℝ, (1 / 2 : ℝ) * Real.exp (-|t - y|) * Real.exp (-|2 * y|) =
        (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|t - y| - |2 * y|) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [hmul]
    have hint_all : Integrable (fun y : ℝ ↦ Real.exp (-|t - y| - |2 * y|)) volume := by
      refine (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)).mono'
        (by fun_prop : Continuous fun y : ℝ ↦
          Real.exp (-|t - y| - |2 * y|)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (t - y)])
    have hIic : ∫ y in Iic t, Real.exp (-|t - y| - |2 * y|) =
        Real.exp (-t) * ∫ y in Iic t, Real.exp (3 * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Iic (.of_forall fun y hy ↦ ?_)
      have hy0 : 2 * y ≤ 0 := by linarith [hy.out]
      have hty : 0 ≤ t - y := sub_nonneg.mpr hy
      rw [abs_of_nonneg hty, abs_of_nonpos hy0, ← Real.exp_add]; congr 1; ring
    have hIoc_t0 : ∫ y in Ioc t 0, Real.exp (-|t - y| - |2 * y|) =
        Real.exp t * ∫ y in t..0, Real.exp y := by
      rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun y hy ↦ ?_)
      have hy0 : 2 * y ≤ 0 := by linarith [hy.2]
      have hty : t - y ≤ 0 := sub_nonpos.mpr hy.1.le
      rw [abs_of_nonpos hty, abs_of_nonpos hy0, ← Real.exp_add]; congr 1; ring
    have hIoi0 : ∫ y in Ioi (0 : ℝ), Real.exp (-|t - y| - |2 * y|) =
        Real.exp t * ∫ y in Ioi (0 : ℝ), Real.exp (-3 * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y hy ↦ ?_)
      have hy0 : 0 ≤ 2 * y := by linarith [mem_Ioi.mp hy]
      have hty : t - y ≤ 0 := by linarith [mem_Ioi.mp hy]
      rw [abs_of_nonpos hty, abs_of_nonneg hy0, ← Real.exp_add]; congr 1; ring
    have hsplit1 : ∫ y : ℝ, Real.exp (-|t - y| - |2 * y|) =
        (∫ y in Iic (0 : ℝ), Real.exp (-|t - y| - |2 * y|)) +
          (∫ y in Ioi (0 : ℝ), Real.exp (-|t - y| - |2 * y|)) := by
      rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic]
    have hsplit2 : ∫ y in Iic (0 : ℝ), Real.exp (-|t - y| - |2 * y|) =
        (∫ y in Iic t, Real.exp (-|t - y| - |2 * y|)) +
          (∫ y in Ioc t 0, Real.exp (-|t - y| - |2 * y|)) := by
      have hdisj : Disjoint (Iic t) (Ioc t 0) := by
        rw [disjoint_left]; intro y hy1 hy2; linarith [hy1.out, hy2.1]
      rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union hdisj measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn]
    have h1 : ∫ y in Iic t, Real.exp (3 * y) = Real.exp (3 * t) / 3 :=
      integral_exp_mul_Iic (by positivity) t
    have h2 : ∫ y in t..0, Real.exp y = 1 - Real.exp t := by simp
    have h3 : ∫ y in Ioi (0 : ℝ), Real.exp (-3 * y) = 1 / 3 := by
      rw [integral_exp_mul_Ioi (a := -3) (by norm_num) 0]; norm_num
    have e1 : Real.exp (-t) * Real.exp (3 * t) = Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit1, hsplit2, hIic, hIoc_t0, hIoi0, h1, h2, h3,
      abs_of_nonpos ht, abs_of_nonpos (by linarith : 2 * t ≤ 0)]
    calc (1 / 2 : ℝ) * (Real.exp (-t) * (Real.exp (3 * t) / 3) +
          Real.exp t * (1 - Real.exp t) + Real.exp t * (1 / 3))
        = (1 / 2 : ℝ) * ((Real.exp (-t) * Real.exp (3 * t)) / 3 +
            (Real.exp t - Real.exp t * Real.exp t) + Real.exp t / 3) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (2 * t) / 3 + (Real.exp t - Real.exp (2 * t)) +
            Real.exp t / 3) := by rw [e1, e2]
      _ = (2 / 3 : ℝ) * Real.exp (- -t) - (1 / 3 : ℝ) * Real.exp (- -(2 * t)) := by
          simp only [neg_neg]; ring
  rcases le_total z 0 with hz | hz
  · exact even_reduce z hz
  · have hev : helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) z =
        helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) (-z) := by
      simp_rw [helmholtzConv1D_def]
      rw [← integral_neg_eq_self _ volume]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← helmholtzKernel1D_neg (z - -y), show -(z - -y) = -z - y by ring, mul_neg,
        expAbsWeight_neg]
    rw [hev, even_reduce (-z) (neg_nonpos.mpr hz), expAbsWeight_neg, mul_neg, expAbsWeight_neg]

private lemma norm_lp_two_sq_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma integrable_exp_neg_two_abs_shift (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(2 * |x - a|))) volume :=
  (TauCeti.integrable_exp_neg_mul_abs two_pos).comp_sub_right a

private lemma bFamilyFlux_peakonH1_ae (b c t : ℝ) :
    bFamilyFlux b (peakonH1 c t) =ᵐ[volume] fun x ↦ c ^ 2 * expAbsWeight (x - c * t) := by
  have hden : bFamilyDensity b (peakonH1 c t) =ᵐ[volume]
      fun y ↦ (3 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * (y - c * t)) := by
    have hae : ∀ᵐ y ∂volume, y ≠ c * t := ae_iff.mpr (by simp)
    filter_upwards [h1ValueL_peakonH1_ae c t, h1DerivL_peakonH1_ae c t, hae] with y hv hd hy
    rw [bFamilyDensity_def, hv, hd]
    have hsq_exp : (expAbsWeight (y - c * t)) ^ 2 = expAbsWeight (2 * (y - c * t)) := by
      rw [expAbsWeight_def, expAbsWeight_def, ← Real.exp_nat_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hsq_der : (expAbsWeightDeriv (y - c * t)) ^ 2 = expAbsWeight (2 * (y - c * t)) := by
      have hne : y - c * t ≠ 0 := sub_ne_zero.mpr hy
      have hsign_sq : ((SignType.sign (y - c * t) : ℝ)) ^ 2 = 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt]
        · simp [hgt]
      rw [expAbsWeightDeriv_def, mul_pow, neg_sq, hsign_sq, one_mul,
        ← Real.exp_nat_mul, expAbsWeight_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hsq_exp, hsq_der]
    ring
  have hpot : ∀ x : ℝ, bFamilyPotential b (peakonH1 c t) x =
      c ^ 2 * expAbsWeight (x - c * t) - (1 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * (x - c * t)) := by
    intro x
    rw [bFamilyPotential_def, helmholtzConv1D_congr_ae hden x, helmholtzConv1D_def]
    have hsh := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y ↦ helmholtzKernel1D (x - y) * ((3 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * (y - c * t))))
      (c * t)
    have heq : (∫ y : ℝ, helmholtzKernel1D (x - (y + c * t)) *
          ((3 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * ((y + c * t) - c * t)))) =
        (3 / 2 : ℝ) * c ^ 2 * helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) (x - c * t) := by
      rw [helmholtzConv1D_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [add_sub_cancel_right, show x - (y + c * t) = (x - c * t) - y by ring]
      ring
    rw [← hsh, heq, helmholtzConv1D_expAbsWeight_two]
    ring
  filter_upwards [h1ValueL_peakonH1_ae c t] with x hv
  rw [bFamilyFlux_def, hv, hpot x]
  have hsq_exp : (expAbsWeight (x - c * t)) ^ 2 = expAbsWeight (2 * (x - c * t)) := by
    rw [expAbsWeight_def, expAbsWeight_def, ← Real.exp_nat_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  rw [mul_pow, hsq_exp]; ring

private lemma bFamilyFluxDeriv_peakonH1_ae (b c t : ℝ) :
    (bFamilyFluxDeriv b (peakonH1 c t) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ c ^ 2 * expAbsWeightDeriv (x - c * t) := by
  have hint_de : Integrable (fun x : ℝ ↦ c ^ 2 * expAbsWeightDeriv (x - c * t)) volume :=
    ((integrable_expAbsWeight.mono' measurable_expAbsWeightDeriv.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_expAbsWeightDeriv_le x)
    ).comp_sub_right (c * t)).const_mul (c ^ 2)
  refine ae_eq_of_integral_contDiff_smul_eq
    ((integrable_bFamilyFluxDeriv b (peakonH1 c t)).locallyIntegrable) hint_de.locallyIntegrable
    fun g hg hg_cpt ↦ ?_
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg, hg_cpt, subset_univ _⟩
  let φ_sh : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨fun y ↦ g (y + c * t), hg.comp (contDiff_id.add contDiff_const),
      hg_cpt.comp_homeomorph (Homeomorph.addRight (c * t)), subset_univ _⟩
  have hL : ∫ x : ℝ, g x • (bFamilyFluxDeriv b (peakonH1 c t) x) =
      -∫ x : ℝ, deriv g x * (c ^ 2 * expAbsWeight (x - c * t)) := by
    have hibp := integral_deriv_mul_bFamilyFlux b (peakonH1 c t) φ
    have hc : ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * bFamilyFlux b (peakonH1 c t) x =
        ∫ x : ℝ, deriv g x * (c ^ 2 * expAbsWeight (x - c * t)) :=
      integral_congr_ae ((bFamilyFlux_peakonH1_ae b c t).mono fun x hx ↦ by
        dsimp only [φ, TestFunction.coe_mk]; rw [hx])
    have heqL : ∫ x : ℝ, g x • (bFamilyFluxDeriv b (peakonH1 c t) x) =
        ∫ x : ℝ, (φ : ℝ → ℝ) x * bFamilyFluxDeriv b (peakonH1 c t) x := by
      simp only [smul_eq_mul, φ, TestFunction.coe_mk]
    rw [heqL, ← hc]; linarith
  have hcoe_sh : (φ_sh : ℝ → ℝ) = fun y ↦ g (y + c * t) := rfl
  have hderiv_sh : ∀ y : ℝ, deriv (φ_sh : ℝ → ℝ) y = deriv g (y + c * t) := fun y ↦ by
    have hd := (hg.differentiable (by simp) (y + c * t)).hasDerivAt.comp y
      ((hasDerivAt_id' y).add_const (c * t))
    rw [hcoe_sh]
    simpa only [Function.comp_def, mul_one] using hd.deriv
  have hsh1 : ∫ x : ℝ, deriv g x * (c ^ 2 * expAbsWeight (x - c * t)) =
      c ^ 2 * ∫ y : ℝ, deriv (φ_sh : ℝ → ℝ) y * expAbsWeight y := by
    rw [← integral_add_right_eq_self
        (fun x ↦ deriv g x * (c ^ 2 * expAbsWeight (x - c * t))) (c * t),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, hderiv_sh y]; ring
  have hsh2 : ∫ x : ℝ, g x • (c ^ 2 * expAbsWeightDeriv (x - c * t)) =
      c ^ 2 * ∫ y : ℝ, (φ_sh : ℝ → ℝ) y * expAbsWeightDeriv y := by
    rw [← integral_add_right_eq_self
        (fun x ↦ g x • (c ^ 2 * expAbsWeightDeriv (x - c * t))) (c * t),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [hcoe_sh, add_sub_cancel_right, smul_eq_mul]; ring
  rw [hL, hsh1, integral_deriv_mul_expAbsWeight φ_sh, hsh2]
  ring

private lemma abs_expAbsWeight_sub_le_exp_mul (c a b : ℝ) (hab : |a - b| ≤ |c|) :
    |expAbsWeight a - expAbsWeight b| ≤ |a - b| * Real.exp |c| * expAbsWeight b := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := Real.exp) (C := Real.exp (max (-|a|) (-|b|)))
    (fun s _ ↦ (Real.hasDerivAt_exp s).differentiableAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hs.2)
    (convex_Icc (min (-|a|) (-|b|)) (max (-|a|) (-|b|)))
    (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
    (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  have h1 : |expAbsWeight a - expAbsWeight b| ≤
      Real.exp (max (-|a|) (-|b|)) * |a - b| := by
    rw [expAbsWeight_def, expAbsWeight_def]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm (|b|) (|a|)] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (Real.exp_pos _).le)
  have hmax : max (-|a|) (-|b|) ≤ -|b| + |c| := by
    refine max_le ?_ (by linarith [abs_nonneg c])
    have htri : |b| ≤ |a| + |a - b| := by
      have := abs_add_le a (b - a)
      simpa [sub_add_cancel, abs_sub_comm] using this
    linarith
  calc |expAbsWeight a - expAbsWeight b|
      ≤ Real.exp (max (-|a|) (-|b|)) * |a - b| := h1
    _ ≤ Real.exp (-|b| + |c|) * |a - b| := by gcongr
    _ = |a - b| * Real.exp |c| * expAbsWeight b := by
        rw [Real.exp_add, expAbsWeight_def]; ring

private lemma continuous_peakonH1 (c : ℝ) : Continuous (peakonH1 c) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun s : ℝ ↦ ‖peakonH1 c s - peakonH1 c t‖ ^ 2) (𝓝 t) (𝓝 0) := by
    let B := 4 * c ^ 2 * Real.exp (2 * |c| * (|t| + 1))
    have hB_int : Integrable (fun x : ℝ ↦ B * Real.exp (-(2 * |x|))) volume :=
      (TauCeti.integrable_exp_neg_mul_abs two_pos).const_mul B
    have hbd_shift : ∀ s ∈ Metric.closedBall t 1, ∀ x : ℝ,
        Real.exp (-|x - c * s|) ≤ Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) := by
      intro s hs x
      have hst : |s| ≤ |t| + 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq] at hs
        have hadd : |s| ≤ |t| + |s - t| := by
          simpa only [add_sub_cancel] using abs_add_le t (s - t)
        linarith
      have htri : |x| ≤ |x - c * s| + |c| * (|t| + 1) := by
        calc |x| = |(x - c * s) + c * s| := by ring_nf
          _ ≤ |x - c * s| + |c * s| := abs_add_le _ _
          _ = |x - c * s| + |c| * |s| := by rw [abs_mul]
          _ ≤ |x - c * s| + |c| * (|t| + 1) := by gcongr
      calc Real.exp (-|x - c * s|) ≤ Real.exp (|c| * (|t| + 1) - |x|) := by
            exact Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) := by rw [sub_eq_add_neg, Real.exp_add]
    have hB_sq : ∀ x : ℝ, (2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|)) ^ 2 =
        B * Real.exp (-(2 * |x|)) := fun x ↦ by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      dsimp only [B]; push_cast; ring_nf
    have h1 : Tendsto (fun s : ℝ ↦ ‖h1ValueL (peakonH1 c s - peakonH1 c t)‖ ^ 2) (𝓝 t) (𝓝 0) := by
      have heq : ∀ s : ℝ, ‖h1ValueL (peakonH1 c s - peakonH1 c t)‖ ^ 2 =
          ∫ x : ℝ, (c * expAbsWeight (x - c * s) - c * expAbsWeight (x - c * t)) ^ 2 := fun s ↦ by
        rw [norm_lp_two_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [map_sub h1ValueL (peakonH1 c s) (peakonH1 c t) ▸
            Lp.coeFn_sub (h1ValueL (peakonH1 c s)) (h1ValueL (peakonH1 c t)),
          h1ValueL_peakonH1_ae c s, h1ValueL_peakonH1_ae c t] with x hsub hs ht'
        rw [hsub, Pi.sub_apply, hs, ht']
      simp_rw [heq]
      rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ B * Real.exp (-(2 * |x|)))
        ?_ ?_ hB_int ?_
      · exact .of_forall fun s ↦
          (((continuous_const.mul (continuous_expAbsWeight.comp
            (continuous_id.sub continuous_const))).sub
            (continuous_const.mul (continuous_expAbsWeight.comp
            (continuous_id.sub continuous_const)))).pow 2).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds t one_pos] with s hs
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs1 := hbd_shift s hs x
        have ht1 := hbd_shift t (Metric.mem_closedBall_self zero_le_one) x
        have hdiff : |c * expAbsWeight (x - c * s) - c * expAbsWeight (x - c * t)| ≤
            2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) := by
          rw [expAbsWeight_def, expAbsWeight_def, ← mul_sub, abs_mul]
          calc |c| * |Real.exp (-|x - c * s|) - Real.exp (-|x - c * t|)|
              ≤ |c| * (Real.exp (-|x - c * s|) + Real.exp (-|x - c * t|)) := by
                gcongr
                refine (abs_sub _ _).trans_eq ?_
                rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            _ ≤ |c| * (Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) +
                  Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|)) := by gcongr
            _ = 2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) := by ring
        calc (c * expAbsWeight (x - c * s) - c * expAbsWeight (x - c * t)) ^ 2
            = |c * expAbsWeight (x - c * s) - c * expAbsWeight (x - c * t)| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|)) ^ 2 := by
              gcongr
          _ = B * Real.exp (-(2 * |x|)) := hB_sq x
      · refine .of_forall fun x ↦ ?_
        have hcont_s : Continuous fun s : ℝ ↦
            (c * expAbsWeight (x - c * s) - c * expAbsWeight (x - c * t)) ^ 2 :=
          ((continuous_const.mul (continuous_expAbsWeight.comp
            (continuous_const.sub (continuous_const.mul continuous_id)))).sub
            continuous_const).pow 2
        simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          hcont_s.tendsto t
    have h2 : Tendsto (fun s : ℝ ↦ ‖h1DerivL (peakonH1 c s - peakonH1 c t)‖ ^ 2) (𝓝 t) (𝓝 0) := by
      have heq : ∀ s : ℝ, ‖h1DerivL (peakonH1 c s - peakonH1 c t)‖ ^ 2 =
          ∫ x : ℝ, (c * expAbsWeightDeriv (x - c * s) -
            c * expAbsWeightDeriv (x - c * t)) ^ 2 := fun s ↦ by
        rw [norm_lp_two_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [map_sub h1DerivL (peakonH1 c s) (peakonH1 c t) ▸
            Lp.coeFn_sub (h1DerivL (peakonH1 c s)) (h1DerivL (peakonH1 c t)),
          h1DerivL_peakonH1_ae c s, h1DerivL_peakonH1_ae c t] with x hsub hs ht'
        rw [hsub, Pi.sub_apply, hs, ht']
      simp_rw [heq]
      have hae_ne : ∀ᵐ x ∂volume, x ≠ c * t := ae_iff.mpr (by simp)
      have hmeas_d : ∀ s : ℝ, Measurable fun x : ℝ ↦
          (c * expAbsWeightDeriv (x - c * s) - c * expAbsWeightDeriv (x - c * t)) ^ 2 :=
        fun s ↦
          (((measurable_expAbsWeightDeriv.comp (measurable_id.sub measurable_const)).const_mul
            c).sub
            ((measurable_expAbsWeightDeriv.comp (measurable_id.sub measurable_const)).const_mul
              c)).pow_const 2
      rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ B * Real.exp (-(2 * |x|)))
        ?_ ?_ hB_int ?_
      · exact .of_forall fun s ↦ (hmeas_d s).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds t one_pos] with s hs
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs1 := hbd_shift s hs x
        have ht1 := hbd_shift t (Metric.mem_closedBall_self zero_le_one) x
        have hdiff : |c * expAbsWeightDeriv (x - c * s) - c * expAbsWeightDeriv (x - c * t)| ≤
            2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) := by
          rw [← mul_sub, abs_mul]
          have hsub_le : |expAbsWeightDeriv (x - c * s) - expAbsWeightDeriv (x - c * t)| ≤
              Real.exp (-|x - c * s|) + Real.exp (-|x - c * t|) := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
              simpa only [expAbsWeight_def] using abs_expAbsWeightDeriv_le _
          calc |c| * |expAbsWeightDeriv (x - c * s) - expAbsWeightDeriv (x - c * t)|
              ≤ |c| * (Real.exp (-|x - c * s|) + Real.exp (-|x - c * t|)) := by gcongr
            _ ≤ |c| * (Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) +
                  Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|)) := by gcongr
            _ = 2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|) := by ring
        calc (c * expAbsWeightDeriv (x - c * s) - c * expAbsWeightDeriv (x - c * t)) ^ 2
            = |c * expAbsWeightDeriv (x - c * s) - c * expAbsWeightDeriv (x - c * t)| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (2 * |c| * Real.exp (|c| * (|t| + 1)) * Real.exp (-|x|)) ^ 2 := by gcongr
          _ = B * Real.exp (-(2 * |x|)) := hB_sq x
      · filter_upwards [hae_ne] with x hne
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
        · have hev : ∀ᶠ s in 𝓝 t,
              (c * expAbsWeightDeriv (x - c * s) - c * expAbsWeightDeriv (x - c * t)) ^ 2 =
              (c * Real.exp (x - c * s) - c * Real.exp (x - c * t)) ^ 2 := by
            have hcont_l : Continuous fun s : ℝ ↦ x - c * s := by fun_prop
            have hmem : {s : ℝ | x - c * s < 0} ∈ 𝓝 t :=
              (hcont_l.tendsto t).eventually (eventually_lt_nhds hlt)
            filter_upwards [hmem] with s hs
            rw [expAbsWeightDeriv_def, sign_neg hs, SignType.coe_neg_one, abs_of_neg hs, neg_neg,
              expAbsWeightDeriv_def, sign_neg hlt, SignType.coe_neg_one, abs_of_neg hlt, neg_neg]
            ring_nf
          have hc : Continuous fun s : ℝ ↦
              (c * Real.exp (x - c * s) - c * Real.exp (x - c * t)) ^ 2 := by fun_prop
          exact (by simpa using hc.tendsto t :
            Tendsto (fun s ↦ (c * Real.exp (x - c * s) -
              c * Real.exp (x - c * t)) ^ 2) (𝓝 t) (𝓝 0)).congr' (hev.mono fun _ h ↦ h.symm)
        · have hev : ∀ᶠ s in 𝓝 t,
              (c * expAbsWeightDeriv (x - c * s) - c * expAbsWeightDeriv (x - c * t)) ^ 2 =
              (c * (-Real.exp (-(x - c * s))) - c * (-Real.exp (-(x - c * t)))) ^ 2 := by
            have hcont_l : Continuous fun s : ℝ ↦ x - c * s := by fun_prop
            have hmem : {s : ℝ | 0 < x - c * s} ∈ 𝓝 t :=
              (hcont_l.tendsto t).eventually (eventually_gt_nhds hgt)
            filter_upwards [hmem] with s hs
            rw [expAbsWeightDeriv_def, sign_pos hs, SignType.coe_one, abs_of_pos hs,
              expAbsWeightDeriv_def, sign_pos hgt, SignType.coe_one, abs_of_pos hgt]
            ring_nf
          have hc : Continuous fun s : ℝ ↦
              (c * (-Real.exp (-(x - c * s))) - c * (-Real.exp (-(x - c * t)))) ^ 2 := by
            fun_prop
          exact (by simpa using hc.tendsto t :
            Tendsto (fun s ↦ (c * (-Real.exp (-(x - c * s))) -
              c * (-Real.exp (-(x - c * t)))) ^ 2) (𝓝 t) (𝓝 0)).congr' (hev.mono fun _ h ↦ h.symm)
    have hsum : (fun s : ℝ ↦ ‖peakonH1 c s - peakonH1 c t‖ ^ 2) =
        fun s ↦ ‖h1ValueL (peakonH1 c s - peakonH1 c t)‖ ^ 2 +
          ‖h1DerivL (peakonH1 c s - peakonH1 c t)‖ ^ 2 :=
      funext fun s ↦ norm_sq_h1_eq _
    rw [hsum]
    simpa only [add_zero] using h1.add h2
  have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt (‖peakonH1 c s - peakonH1 c t‖ ^ 2)) (𝓝 t)
      (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact hsqrt.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)

/-- Every peakon traveling wave `u(t, x) = c * exp(-|x - c t|)` is a global weak `H¹(ℝ)`
solution of the `b`-family equation `\eqref{bfam}` for all `b, c ∈ ℝ`. -/
theorem isWeakBFamilySolution_peakonH1 (b c : ℝ) : IsWeakBFamilySolution b (peakonH1 c) := by
  rw [isWeakBFamilySolution_iff_hasDerivWithinAt_l2]
  refine ⟨(continuous_peakonH1 c).continuousOn, fun t _ ↦ ?_⟩
  refine HasDerivAt.hasDerivWithinAt ?_
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun h : ℝ ↦
      ‖h⁻¹ • (h1ValueL (peakonH1 c (t + h)) - h1ValueL (peakonH1 c t)) -
        (-bFamilyFluxDeriv b (peakonH1 c t))‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    let B := (c ^ 2 * Real.exp |c| + c ^ 2) ^ 2
    have hB_int : Integrable (fun x : ℝ ↦ B * Real.exp (-(2 * |x - c * t|))) volume :=
      (integrable_exp_neg_two_abs_shift (c * t)).const_mul B
    have heq : ∀ h : ℝ,
        ‖h⁻¹ • (h1ValueL (peakonH1 c (t + h)) - h1ValueL (peakonH1 c t)) -
          (-bFamilyFluxDeriv b (peakonH1 c t))‖ ^ 2 =
        ∫ x : ℝ, (h⁻¹ * (c * expAbsWeight (x - c * (t + h)) - c * expAbsWeight (x - c * t)) +
          c ^ 2 * expAbsWeightDeriv (x - c * t)) ^ 2 := fun h ↦ by
      rw [sub_neg_eq_add, norm_lp_two_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (h⁻¹ • (h1ValueL (peakonH1 c (t + h)) - h1ValueL (peakonH1 c t)))
          (bFamilyFluxDeriv b (peakonH1 c t)),
        Lp.coeFn_smul h⁻¹ (h1ValueL (peakonH1 c (t + h)) - h1ValueL (peakonH1 c t)),
        Lp.coeFn_sub (h1ValueL (peakonH1 c (t + h))) (h1ValueL (peakonH1 c t)),
        h1ValueL_peakonH1_ae c (t + h), h1ValueL_peakonH1_ae c t,
        bFamilyFluxDeriv_peakonH1_ae b c t] with x ha hs hsub h1 h2 h3
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, h1, h2, h3]
    simp_rw [heq]
    have hae_ne : ∀ᵐ x ∂volume, x ≠ c * t := ae_iff.mpr (by simp)
    have hdom : Tendsto (fun h : ℝ ↦ ∫ x : ℝ,
        (h⁻¹ * (c * expAbsWeight (x - c * (t + h)) - c * expAbsWeight (x - c * t)) +
          c ^ 2 * expAbsWeightDeriv (x - c * t)) ^ 2)
        (𝓝[≠] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := 𝓝[≠] (0 : ℝ))
        (fun x ↦ B * Real.exp (-(2 * |x - c * t|))) ?_ ?_ hB_int ?_
      · exact .of_forall fun h ↦
          ((((continuous_const.mul (continuous_expAbsWeight.comp
            (continuous_id.sub continuous_const))).sub
            (continuous_const.mul (continuous_expAbsWeight.comp
            (continuous_id.sub continuous_const)))).const_mul h⁻¹).aestronglyMeasurable.add
            ((measurable_expAbsWeightDeriv.comp
              (measurable_id.sub measurable_const)).const_mul (c ^ 2)).aestronglyMeasurable).pow 2
      · filter_upwards [Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0
            one_pos)) self_mem_nhdsWithin] with h ⟨hh_ball, hh_ne⟩
        have hh_abs : |h| ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hh_ball
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hdiff_ab : |(x - c * (t + h)) - (x - c * t)| ≤ |c| := by
          rw [show (x - c * (t + h)) - (x - c * t) = -(c * h) by ring, abs_neg, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg c) hh_abs
        have hbound1 : |h⁻¹ * (c * expAbsWeight (x - c * (t + h)) -
              c * expAbsWeight (x - c * t))| ≤ c ^ 2 * Real.exp |c| * expAbsWeight (x - c * t) := by
          rw [← mul_sub, abs_mul, abs_mul, abs_inv]
          have hlip := abs_expAbsWeight_sub_le_exp_mul c (x - c * (t + h)) (x - c * t) hdiff_ab
          rw [show (x - c * (t + h)) - (x - c * t) = -(c * h) by ring, abs_neg, abs_mul] at hlip
          calc |h|⁻¹ * (|c| * |expAbsWeight (x - c * (t + h)) - expAbsWeight (x - c * t)|)
              ≤ |h|⁻¹ * (|c| * (|c| * |h| * Real.exp |c| * expAbsWeight (x - c * t))) := by
                gcongr
            _ = c ^ 2 * Real.exp |c| * expAbsWeight (x - c * t) := by
                rw [← sq_abs c, sq]
                field_simp [abs_ne_zero.mpr hh_ne]
        have hbound2 : |c ^ 2 * expAbsWeightDeriv (x - c * t)| ≤
            c ^ 2 * expAbsWeight (x - c * t) := by
          rw [abs_mul, abs_sq]
          exact mul_le_mul_of_nonneg_left (abs_expAbsWeightDeriv_le _) (sq_nonneg c)
        calc (h⁻¹ * (c * expAbsWeight (x - c * (t + h)) - c * expAbsWeight (x - c * t)) +
                c ^ 2 * expAbsWeightDeriv (x - c * t)) ^ 2
            = |h⁻¹ * (c * expAbsWeight (x - c * (t + h)) - c * expAbsWeight (x - c * t)) +
                c ^ 2 * expAbsWeightDeriv (x - c * t)| ^ 2 := (sq_abs _).symm
          _ ≤ (c ^ 2 * Real.exp |c| * expAbsWeight (x - c * t) +
                c ^ 2 * expAbsWeight (x - c * t)) ^ 2 := by
              gcongr; exact (abs_add_le _ _).trans (add_le_add hbound1 hbound2)
          _ = B * Real.exp (-(2 * |x - c * t|)) := by
              rw [show c ^ 2 * Real.exp |c| * expAbsWeight (x - c * t) +
                  c ^ 2 * expAbsWeight (x - c * t) =
                  (c ^ 2 * Real.exp |c| + c ^ 2) * expAbsWeight (x - c * t) by ring,
                mul_pow, expAbsWeight_def, ← Real.exp_nat_mul]
              dsimp only [B]; push_cast; ring_nf
      · filter_upwards [hae_ne] with x hne
        have hd_sub : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
          have hd_c : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
            simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
          exact hd_c.const_sub x
        have hd_e : HasDerivAt (fun s : ℝ ↦ c * expAbsWeight (x - c * s))
            (-(c ^ 2 * expAbsWeightDeriv (x - c * t))) t := by
          have hcomp := (hasDerivAt_expAbsWeight_of_ne_zero (sub_ne_zero.mpr hne)).comp t hd_sub
          refine (hcomp.const_mul c).congr_deriv ?_
          ring
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd_e
        have hslope' : Tendsto (fun h : ℝ ↦ h⁻¹ * (c * expAbsWeight (x - c * (t + h)) -
              c * expAbsWeight (x - c * t))) (𝓝[≠] 0)
            (𝓝 (-(c ^ 2 * expAbsWeightDeriv (x - c * t)))) := by
          simpa only [smul_eq_mul] using hslope
        have hadd := (hslope'.add_const (c ^ 2 * expAbsWeightDeriv (x - c * t))).pow 2
        simpa only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using hadd
    simpa only [integral_zero] using hdom
  have hsqrt : Tendsto (fun h : ℝ ↦ Real.sqrt
      (‖h⁻¹ • (h1ValueL (peakonH1 c (t + h)) - h1ValueL (peakonH1 c t)) -
        (-bFamilyFluxDeriv b (peakonH1 c t))‖ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact hsqrt.congr fun h ↦ Real.sqrt_sq (norm_nonneg _)

end Papers.arxiv_2408_07043
