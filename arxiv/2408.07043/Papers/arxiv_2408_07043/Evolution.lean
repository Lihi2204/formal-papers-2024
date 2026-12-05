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

public import Papers.arxiv_2408_07043.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Temporal Evolution and Pairing Rules for the `b`-Family

This file establishes the equivalence between spacetime distributional weak solutions of
`\eqref{bfam}` and `H¹`-continuous, `L²`-differentiable curves `u' = -F_b(u)_x`, together with
`L¹`-valued evolution and time differentiation of weighted `L²` and `L¹` pairings.

## Main declarations

* `Papers.«arxiv-2408.07043».isWeakBFamilySolution_iff_hasDerivWithinAt_l2`
* `Papers.«arxiv-2408.07043».h1ValueL_sub_eq_neg_integral_bFamilyFluxDeriv`
* `Papers.«arxiv-2408.07043».hasDerivWithinAt_l1_of_isWeakBFamilySolution`
* `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_l2_pairing`
* `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_mul_lpOne`

## Source correspondence

* `preprint.tex`: `\eqref{bfam}` and time-differentiation of
  virial functionals in Sections 3–5.
-/

public section

noncomputable section

open ContinuousLinearMap Filter LineDeriv MeasureTheory RealLineHelmholtz Set TauCeti
  TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Equivalence between spacetime weak solutions and `L²(ℝ)` evolution -/

private abbrev SpacetimeDomain : Opens (ℝ × ℝ) :=
  ⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ), isOpen_Ioi.prod isOpen_univ⟩

private lemma mapsTo_snd_spacetimeDomain :
    MapsTo Prod.snd (SpacetimeDomain : Set (ℝ × ℝ)) (⊤ : Opens ℝ) :=
  fun _ _ ↦ trivial

private lemma deriv_fst_testFunction (η : 𝓓(SpacetimeDomain, ℝ)) (s x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (η : ℝ × ℝ → ℝ) (r, x))
      (∂_{((1, 0) : ℝ × ℝ)} η (s, x)) s := by
  have hp : HasFDerivAt (fun r : ℝ ↦ (r, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const x s)
  have hf := ((η.contDiff.differentiable (by simp) (s, x)).hasFDerivAt.comp s hp).hasDerivAt
  refine hf.congr_deriv ?_
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  simp

private lemma testFunction_fst_bounds (η : 𝓓(SpacetimeDomain, ℝ)) :
    ∃ a b R M₂ : ℝ, 0 < a ∧ a ≤ b ∧ 0 < R ∧ 0 ≤ M₂ ∧
      (∀ t x, t ∉ Ioo a b → (η : ℝ × ℝ → ℝ) (t, x) = 0) ∧
      (∀ t x, t ∉ Ioo a b → ∂_{((1, 0) : ℝ × ℝ)} η (t, x) = 0) ∧
      (∀ t x, t ∉ Ioo a b → deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x = 0) ∧
      (∀ t x, R ≤ |x| → (η : ℝ × ℝ → ℝ) (t, x) = 0) ∧
      (∀ t x, R ≤ |x| → ∂_{((1, 0) : ℝ × ℝ)} η (t, x) = 0) ∧
      ∀ t h x,
        |(η : ℝ × ℝ → ℝ) (t + h, x) - (η : ℝ × ℝ → ℝ) (t, x) -
          h * ∂_{((1, 0) : ℝ × ℝ)} η (t, x)| ≤ M₂ * |h| ^ 2 := by
  let K : Set ℝ := Prod.fst '' tsupport (η : ℝ × ℝ → ℝ)
  have hKc : IsCompact K := η.hasCompactSupport.isCompact.image continuous_fst
  have hKsub : K ⊆ Ioi (0 : ℝ) := by
    rintro t ⟨⟨s, y⟩, hmem, rfl⟩
    exact (η.tsupport_subset hmem).1
  obtain ⟨a, b, ha, hab, hKab⟩ : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ K ⊆ Ioo a b := by
    rcases K.eq_empty_or_nonempty with hKe | ⟨tmin0, htmin0⟩
    · refine ⟨1, 2, one_pos, one_le_two, ?_⟩
      rw [hKe]; exact empty_subset _
    · obtain ⟨tmin, htmin_mem, htmin⟩ := hKc.exists_isMinOn ⟨tmin0, htmin0⟩ continuousOn_id
      obtain ⟨tmax, htmax_mem, htmax⟩ := hKc.exists_isMaxOn ⟨tmin0, htmin0⟩ continuousOn_id
      have hat : 0 < tmin := hKsub htmin_mem
      have hminmax : tmin ≤ tmax := htmin htmax_mem
      refine ⟨tmin / 2, tmax + 1, by linarith, by linarith, fun t ht ↦ ?_⟩
      have ht1 : tmin ≤ t := htmin ht
      have ht2 : t ≤ tmax := htmax ht
      exact ⟨by linarith, by linarith⟩
  obtain ⟨r, hr⟩ := η.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max r 0 + 1
  have hR0 : 0 < R := by positivity
  let η₁ := ∂_{((1, 0) : ℝ × ℝ)} η
  let η₂ := ∂_{((1, 0) : ℝ × ℝ)} η₁
  obtain ⟨M₀, hM₀⟩ := η₂.contDiff.continuous.bounded_above_of_compact_support η₂.hasCompactSupport
  let M₂ : ℝ := max M₀ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right M₀ 0
  have hη_tsupp : ∀ t x, (t, x) ∉ tsupport (η : ℝ × ℝ → ℝ) → (η : ℝ × ℝ → ℝ) (t, x) = 0 :=
    fun t x h ↦ image_eq_zero_of_notMem_tsupport h
  have hη₁_tsupp : ∀ t x, (t, x) ∉ tsupport (η : ℝ × ℝ → ℝ) → η₁ (t, x) = 0 :=
    fun t x h ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      h (TestFunction.tsupport_lineDerivOp_subset η (1, 0) hm)
  have hnot_Ioo : ∀ t x, t ∉ Ioo a b → (t, x) ∉ tsupport (η : ℝ × ℝ → ℝ) := fun t x ht hm ↦
    ht (hKab ⟨(t, x), hm, rfl⟩)
  have hnot_R : ∀ t x, R ≤ |x| → (t, x) ∉ tsupport (η : ℝ × ℝ → ℝ) := fun t x hx hm ↦ by
    have hb := hr hm
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hnx : |x| ≤ ‖(t, x)‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (t, x)
    linarith [le_max_left r 0]
  have hdx0 : ∀ t x, t ∉ Ioo a b → deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x = 0 := by
    intro t x ht
    have hcon : (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) = fun _ ↦ 0 := by
      ext y; exact hη_tsupp t y (hnot_Ioo t y ht)
    rw [hcon, deriv_const']
  refine ⟨a, b, R, M₂, ha, hab, hR0, hM₂_nn,
    fun t x ht ↦ hη_tsupp t x (hnot_Ioo t x ht),
    fun t x ht ↦ hη₁_tsupp t x (hnot_Ioo t x ht),
    hdx0,
    fun t x hx ↦ hη_tsupp t x (hnot_R t x hx),
    fun t x hx ↦ hη₁_tsupp t x (hnot_R t x hx), ?_⟩
  intro t h x
  have hη₁_lip : ∀ r : ℝ, |η₁ (r, x) - η₁ (t, x)| ≤ M₂ * |r - t| := fun r ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun s : ℝ ↦ η₁ (s, x)) (C := M₂)
      (fun s _ ↦ (deriv_fst_testFunction η₁ s x).differentiableAt)
      (fun s _ ↦ by
        rw [(deriv_fst_testFunction η₁ s x).deriv, Real.norm_eq_abs]
        exact (hM₀ (s, x)).trans (le_max_left M₀ 0))
      (convex_Icc (min t r) (max t r))
      (mem_Icc.mpr ⟨min_le_left t r, le_max_left t r⟩)
      (mem_Icc.mpr ⟨min_le_right t r, le_max_right t r⟩)
    simpa only [Real.norm_eq_abs] using hmv
  let g : ℝ → ℝ := fun r ↦ (η : ℝ × ℝ → ℝ) (r, x) - r * η₁ (t, x)
  have hg_d : ∀ r : ℝ, HasDerivAt g (η₁ (r, x) - η₁ (t, x)) r := fun r ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * η₁ (t, x)) (η₁ (t, x)) r := by
      simpa only [one_mul] using (hasDerivAt_id' r).mul_const (η₁ (t, x))
    exact (deriv_fst_testFunction η r x).sub hlin
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (C := M₂ * |h|)
    (fun r _ ↦ (hg_d r).differentiableAt)
    (fun r hrI ↦ by
      rw [(hg_d r).deriv, Real.norm_eq_abs]
      refine (hη₁_lip r).trans (mul_le_mul_of_nonneg_left ?_ hM₂_nn)
      rcases mem_Icc.mp hrI with ⟨h1, h2⟩
      rw [abs_sub_le_iff]
      rcases le_total t (t + h) with hle | hge
      · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
        constructor <;> linarith [le_abs_self h, neg_le_abs h]
      · rw [min_eq_right hge] at h1; rw [max_eq_left hge] at h2
        constructor <;> linarith [le_abs_self h, neg_le_abs h])
    (convex_Icc (min t (t + h)) (max t (t + h)))
    (mem_Icc.mpr ⟨min_le_left t (t + h), le_max_left t (t + h)⟩)
    (mem_Icc.mpr ⟨min_le_right t (t + h), le_max_right t (t + h)⟩)
  have hgd : g (t + h) - g t =
      (η : ℝ × ℝ → ℝ) (t + h, x) - (η : ℝ × ℝ → ℝ) (t, x) - h * η₁ (t, x) := by
    dsimp only [g]; ring
  rw [hgd] at hmv
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, sq, mul_assoc] using hmv

private lemma hasDerivAt_ambientToLp_sliceRight (η : 𝓓(SpacetimeDomain, ℝ)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ TestFunction.ambientToLp (n := ⊤) 2 (volume : Measure ℝ)
        (TestFunction.sliceRight mapsTo_snd_spacetimeDomain η s))
      (TestFunction.ambientToLp (n := ⊤) 2 (volume : Measure ℝ)
        (TestFunction.sliceRight mapsTo_snd_spacetimeDomain (∂_{((1, 0) : ℝ × ℝ)} η) t)) t := by
  obtain ⟨_, _, R, M₂, _, _, hR0, hM₂_nn, _, _, _, hηR, hη₁R, htb⟩ := testFunction_fst_bounds η
  let ψ : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦
    TestFunction.ambientToLp (n := ⊤) 2 volume
      (TestFunction.sliceRight mapsTo_snd_spacetimeDomain η s)
  let ψ' : Lp ℝ 2 (volume : Measure ℝ) :=
    TestFunction.ambientToLp (n := ⊤) 2 volume
      (TestFunction.sliceRight mapsTo_snd_spacetimeDomain (∂_{((1, 0) : ℝ × ℝ)} η) t)
  change HasDerivAt ψ ψ' t
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm_le : ∀ h : ℝ, h ≠ 0 →
      ‖h⁻¹ • (ψ (t + h) - ψ t) - ψ'‖ ≤ Real.sqrt (2 * R) * M₂ * |h| := by
    intro h hh
    let err : 𝓓((⊤ : Opens ℝ), ℝ) :=
      h⁻¹ • (TestFunction.sliceRight mapsTo_snd_spacetimeDomain η (t + h) -
        TestFunction.sliceRight mapsTo_snd_spacetimeDomain η t) -
      TestFunction.sliceRight mapsTo_snd_spacetimeDomain (∂_{((1, 0) : ℝ × ℝ)} η) t
    have herr_eq : h⁻¹ • (ψ (t + h) - ψ t) - ψ' =
        TestFunction.ambientToLp (n := ⊤) 2 volume err := by
      dsimp only [err, ψ, ψ']
      simp only [map_sub, map_smul]
    rw [herr_eq]
    have hsq_le : ‖TestFunction.ambientToLp (n := ⊤) 2 (volume : Measure ℝ) err‖ ^ 2 ≤
        (Real.sqrt (2 * R) * M₂ * |h|) ^ 2 := by
      rw [TestFunction.norm_ambientToLp_sq]
      have hpt : ∀ x : ℝ, ‖err x‖ ^ 2 ≤
          (Metric.closedBall (0 : ℝ) R).indicator (fun _ ↦ (M₂ * |h|) ^ 2) x := by
        intro x
        by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
        · rw [indicator_of_mem hx, Real.norm_eq_abs, sq_le_sq,
            abs_of_nonneg (mul_nonneg hM₂_nn (abs_nonneg h)), abs_abs]
          have herr_x : err x = h⁻¹ * ((η : ℝ × ℝ → ℝ) (t + h, x) - (η : ℝ × ℝ → ℝ) (t, x) -
              h * ∂_{((1, 0) : ℝ × ℝ)} η (t, x)) := by
            dsimp only [err]
            simp only [sub_apply, smul_apply, TestFunction.sliceRight_apply, smul_eq_mul]
            field_simp [hh]
          rw [herr_x, abs_mul, abs_inv]
          calc |h|⁻¹ * |(η : ℝ × ℝ → ℝ) (t + h, x) - (η : ℝ × ℝ → ℝ) (t, x) -
                  h * ∂_{((1, 0) : ℝ × ℝ)} η (t, x)|
              ≤ |h|⁻¹ * (M₂ * |h| ^ 2) :=
                mul_le_mul_of_nonneg_left (htb t h x) (inv_nonneg.mpr (abs_nonneg h))
            _ = M₂ * |h| := by rw [sq]; field_simp [abs_ne_zero.mpr hh]
        · rw [indicator_of_notMem hx]
          have hxR : R ≤ |x| := by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
            exact hx.le
          have herr0 : err x = 0 := by
            dsimp only [err]
            simp only [sub_apply, smul_apply, TestFunction.sliceRight_apply,
              hηR _ x hxR, hη₁R _ x hxR, sub_self, smul_zero]
          rw [herr0, norm_zero, sq]; norm_num
      have hint_ind : Integrable
          ((Metric.closedBall (0 : ℝ) R).indicator (fun _ : ℝ ↦ (M₂ * |h|) ^ 2)) volume :=
        (integrableOn_const (C := (M₂ * |h|) ^ 2)
          (hs := (isCompact_closedBall (0 : ℝ) R).measure_ne_top)).integrable_indicator
          measurableSet_closedBall
      have hint_err : Integrable (fun x : ℝ ↦ ‖err x‖ ^ 2) volume :=
        ((err.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
          ((err.hasCompactSupport.norm).comp_left (zero_pow two_ne_zero)))
      calc ∫ x : ℝ, ‖err x‖ ^ 2
          ≤ ∫ x : ℝ, (Metric.closedBall (0 : ℝ) R).indicator (fun _ ↦ (M₂ * |h|) ^ 2) x :=
            integral_mono hint_err hint_ind hpt
        _ = (volume.real (Metric.closedBall (0 : ℝ) R)) * (M₂ * |h|) ^ 2 := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
        _ = (2 * R) * (M₂ * |h|) ^ 2 := by
            rw [Real.volume_real_closedBall]
            exact hR0.le
        _ = (Real.sqrt (2 * R) * M₂ * |h|) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  have hlim : Tendsto (fun h : ℝ ↦ Real.sqrt (2 * R) * M₂ * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ Real.sqrt (2 * R) * M₂ * |h| :=
      continuous_const.mul continuous_abs
    simpa only [abs_zero, mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun h hh ↦ hnorm_le h hh) hlim

private lemma isWeakBFamilySolution_of_hasDerivWithinAt_l2 (b : ℝ)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : ContinuousOn u (Ici 0))
    (hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ h1ValueL (u s)) (-bFamilyFluxDeriv b (u t)) (Ici 0) t) :
    IsWeakBFamilySolution b u := by
  rw [isWeakBFamilySolution_def]
  refine ⟨hu, fun η ↦ ?_⟩
  obtain ⟨a, b₀, _, _, ha, hab, _, _, hη0, hη₁0, hdx0, _, _, _⟩ := testFunction_fst_bounds η
  let ψ : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦
    TestFunction.ambientToLp (n := ⊤) 2 volume
      (TestFunction.sliceRight mapsTo_snd_spacetimeDomain η t)
  let ψ₁ : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦
    TestFunction.ambientToLp (n := ⊤) 2 volume
      (TestFunction.sliceRight mapsTo_snd_spacetimeDomain (∂_{((1, 0) : ℝ × ℝ)} η) t)
  let g : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t * h1ValueL (u t) x +
      deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x * bFamilyFlux b (u t) x
  have hg_eq : ∀ t : ℝ, g t = inner ℝ (ψ₁ t) (h1ValueL (u t)) -
      inner ℝ (ψ t) (bFamilyFluxDeriv b (u t)) := by
    intro t
    have hderiv_s : ∀ x : ℝ, deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t =
        (TestFunction.sliceRight mapsTo_snd_spacetimeDomain
          (∂_{((1, 0) : ℝ × ℝ)} η) t : ℝ → ℝ) x := fun x ↦ by
      rw [(deriv_fst_testFunction η t x).deriv, TestFunction.sliceRight_apply]
    have h1 : ∫ x : ℝ, deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t * h1ValueL (u t) x =
        inner ℝ (ψ₁ t) (h1ValueL (u t)) := by
      rw [real_inner_comm, TestFunction.inner_ambientToLp]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hderiv_s x, RCLike.inner_apply, conj_trivial, mul_comm]
    let s₁ := TestFunction.sliceRight mapsTo_snd_spacetimeDomain (∂_{((1, 0) : ℝ × ℝ)} η) t
    let s₀ := TestFunction.sliceRight mapsTo_snd_spacetimeDomain η t
    have hslice_eq : deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) = deriv (s₀ : ℝ → ℝ) := by
      congr 1; ext y; exact (TestFunction.sliceRight_apply η t y).symm
    have h2 : ∫ x : ℝ, deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x * bFamilyFlux b (u t) x =
        -inner ℝ (ψ t) (bFamilyFluxDeriv b (u t)) := by
      have hs := integral_deriv_mul_bFamilyFlux b (u t) s₀
      rw [hslice_eq, hs, real_inner_comm, TestFunction.inner_ambientToLp]
      congr 1
    have hi1 : Integrable (fun x : ℝ ↦ deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t *
        h1ValueL (u t) x) volume := by
      have hm := (s₁.contDiff.continuous.memLp_of_hasCompactSupport
        s₁.hasCompactSupport (p := 2)).integrable_mul (Lp.memLp (h1ValueL (u t)))
      refine hm.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hderiv_s x]
      rfl
    have hi2 : Integrable (fun x : ℝ ↦ deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x *
        bFamilyFlux b (u t) x) volume := by
      obtain ⟨C, hC⟩ := (s₀.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
        s₀.hasCompactSupport.deriv
      have hc : Continuous fun x : ℝ ↦ deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x := by
        rw [hslice_eq]; exact s₀.contDiff.continuous_deriv (by simp)
      exact (integrable_bFamilyFlux b (u t)).bdd_mul hc.aestronglyMeasurable
        (.of_forall fun x ↦ by rw [hslice_eq]; exact hC x)
    dsimp only [g]
    rw [integral_add hi1 hi2, h1, h2, sub_eq_add_neg]
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_ambientToLp_sliceRight η t).continuousAt
  have hψ₁_cont : Continuous ψ₁ := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_ambientToLp_sliceRight (∂_{((1, 0) : ℝ × ℝ)} η) t).continuousAt
  have hg_cont : ContinuousOn g (Icc a b₀) := by
    have hrhs : ContinuousOn (fun t ↦ inner ℝ (ψ₁ t) (h1ValueL (u t)) -
        inner ℝ (ψ t) (bFamilyFluxDeriv b (u t))) (Icc a b₀) := by
      refine ContinuousOn.sub ?_ ?_
      · exact hψ₁_cont.continuousOn.inner
          (h1ValueL.continuous.comp_continuousOn (hu.mono fun t ht ↦ (ha.trans_le ht.1).le))
      · exact hψ_cont.continuousOn.inner
          ((continuous_bFamilyFluxDeriv b).comp_continuousOn
            (hu.mono fun t ht ↦ (ha.trans_le ht.1).le))
    exact hrhs.congr fun t _ ↦ hg_eq t
  let F : ℝ → ℝ := fun t ↦ inner ℝ (ψ t) (h1ValueL (u t))
  have hF_deriv : ∀ t ∈ uIcc a b₀, HasDerivAt F (g t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 t :=
      mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, ht_pos⟩
    have hu_d : HasDerivAt (fun s ↦ h1ValueL (u s)) (-bFamilyFluxDeriv b (u t)) t :=
      (hd t ht_pos.le).hasDerivAt hnhds
    have hψ_d : HasDerivAt ψ (ψ₁ t) t := hasDerivAt_ambientToLp_sliceRight η t
    have hinner := hψ_d.inner ℝ hu_d
    refine hinner.congr_deriv ?_
    rw [hg_eq t, inner_neg_right, add_comm, sub_eq_add_neg]
  have hint_ab : ∫ t in a..b₀, g t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hg_cont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable]
    have hFa : ψ a = 0 := by
      dsimp only [ψ]
      have hs : TestFunction.sliceRight mapsTo_snd_spacetimeDomain η a = 0 := by
        ext x; rw [TestFunction.sliceRight_apply, zero_apply]; exact hη0 a x (by simp)
      rw [hs, map_zero]
    have hFb : ψ b₀ = 0 := by
      dsimp only [ψ]
      have hs : TestFunction.sliceRight mapsTo_snd_spacetimeDomain η b₀ = 0 := by
        ext x; rw [TestFunction.sliceRight_apply, zero_apply]; exact hη0 b₀ x (by simp)
      rw [hs, map_zero]
    simp only [F, hFa, hFb, inner_zero_left, sub_zero]
  have hg_compl : ∀ t ∉ Ioc a b₀, g t = 0 := fun t ht ↦ by
    have hnot : t ∉ Ioo a b₀ := fun h ↦ ht ⟨h.1, h.2.le⟩
    dsimp only [g]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    have hds : deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t = 0 := by
      rw [(deriv_fst_testFunction η t x).deriv, hη₁0 t x hnot]
    dsimp only
    rw [hds, hdx0 t x hnot, zero_mul, zero_mul, add_zero]
    rfl
  change ∫ t : ℝ, g t = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_compl,
    ← intervalIntegral.integral_of_le hab, hint_ab]

private lemma integrable_testFunction_smul_on_Ioi {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) {v : ℝ → F}
    (hv : ContinuousOn v (Ici 0)) :
    Integrable (fun t : ℝ ↦ (φ : ℝ → ℝ) t • (if 0 ≤ t then v t else 0)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (φ : ℝ → ℝ) t • (if 0 ≤ t then v t else 0)) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : 0 < t
    · have hev : (fun s : ℝ ↦ (φ : ℝ → ℝ) s • (if 0 ≤ s then v s else 0)) =ᶠ[𝓝 t]
          fun s ↦ (φ : ℝ → ℝ) s • v s := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        rw [ite_eq_left hs.le]
      have hc : ContinuousAt (fun s : ℝ ↦ (φ : ℝ → ℝ) s • v s) t :=
        φ.contDiff.continuous.continuousAt.smul
          ((hv t (le_of_lt ht)).continuousAt (mem_nhds_iff.mpr
            ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, ht⟩))
      exact hc.congr hev.symm
    · have ht_not : t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ ht (φ.tsupport_subset hm)
      have hopen : IsOpen (tsupport (φ : ℝ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hev : (fun s : ℝ ↦ (φ : ℝ → ℝ) s • (if 0 ≤ s then v s else 0)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hopen.mem_nhds ht_not] with s hs
        rw [image_eq_zero_of_notMem_tsupport hs, zero_smul, Pi.zero_apply]
      exact continuousAt_const.congr hev.symm
  have hsupp : HasCompactSupport (fun t : ℝ ↦ (φ : ℝ → ℝ) t • (if 0 ≤ t then v t else 0)) :=
    φ.hasCompactSupport.smul_right
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma hasWeakLineDerivOn_l2_of_isWeakBFamilySolution (b : ℝ)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u) :
    HasWeakLineDerivOn volume ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
      (fun t ↦ if 0 ≤ t then h1ValueL (u t) else 0)
      (fun t ↦ if 0 ≤ t then -bFamilyFluxDeriv b (u t) else 0) 1 := by
  obtain ⟨hu_cont, hweak⟩ := (isWeakBFamilySolution_def b u).mp hw
  let U : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦ if 0 ≤ t then h1ValueL (u t) else 0
  let F : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦ if 0 ≤ t then bFamilyFluxDeriv b (u t) else 0
  have hU_cont : ContinuousOn (fun t ↦ h1ValueL (u t)) (Ici 0) :=
    h1ValueL.continuous.comp_continuousOn hu_cont
  have hF_cont : ContinuousOn (fun t ↦ bFamilyFluxDeriv b (u t)) (Ici 0) :=
    (continuous_bFamilyFluxDeriv b).comp_continuousOn hu_cont
  have hU_loc : LocallyIntegrableOn U (Ioi (0 : ℝ)) volume :=
    (hU_cont.mono Ioi_subset_Ici_self |>.congr fun t ht ↦
      ite_eq_left ht.le).locallyIntegrableOn measurableSet_Ioi
  have hF_neg_cont : ContinuousOn (fun t ↦ -bFamilyFluxDeriv b (u t)) (Ici 0) :=
    (continuous_bFamilyFluxDeriv b).neg.comp_continuousOn hu_cont
  have hF_loc : LocallyIntegrableOn (fun t ↦ if 0 ≤ t then -bFamilyFluxDeriv b (u t) else 0)
      (Ioi (0 : ℝ)) volume :=
    ((hF_neg_cont.mono Ioi_subset_Ici_self).congr fun t ht ↦
      ite_eq_left ht.le).locallyIntegrableOn measurableSet_Ioi
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hU_loc, hF_loc, fun φ ↦ ?_⟩
  let φ' : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ∂_{(1 : ℝ)} φ
  have hi1 : Integrable (fun t : ℝ ↦ deriv (φ : ℝ → ℝ) t • U t) volume := by
    have heq : (fun t : ℝ ↦ deriv (φ : ℝ → ℝ) t • U t) =
        fun t : ℝ ↦ (φ' : ℝ → ℝ) t • U t := by
      ext t; rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
    rw [heq]
    exact integrable_testFunction_smul_on_Ioi φ' hU_cont
  have hi2 : Integrable (fun t : ℝ ↦ (φ : ℝ → ℝ) t • F t) volume :=
    integrable_testFunction_smul_on_Ioi φ hF_cont
  let S : Lp ℝ 2 (volume : Measure ℝ) :=
    (∫ t : ℝ, deriv (φ : ℝ → ℝ) t • U t) - ∫ t : ℝ, (φ : ℝ → ℝ) t • F t
  have hinner_zero : ∀ χ : 𝓓((⊤ : Opens ℝ), ℝ),
      inner ℝ (TestFunction.ambientToLp (n := ⊤) 2 volume χ) S = 0 := by
    intro χ
    let χL := TestFunction.ambientToLp (n := ⊤) 2 (volume : Measure ℝ) χ
    have hV : ((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) ⊆
        SpacetimeDomain :=
      fun _ hp ↦ ⟨hp.1, trivial⟩
    let η : 𝓓(SpacetimeDomain, ℝ) := TestFunction.prodSMulCLM χ hV φ
    have hswap : inner ℝ χL S =
        (∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ χL (U t)) -
          ∫ t : ℝ, (φ : ℝ → ℝ) t * inner ℝ χL (F t) := by
      dsimp only [S]
      rw [inner_sub_right, ← innerSL_apply_apply (𝕜 := ℝ) χL,
        ← innerSL_apply_apply (𝕜 := ℝ) χL,
        ← (innerSL ℝ χL).integral_comp_comm hi1,
        ← (innerSL ℝ χL).integral_comp_comm hi2]
      congr 1 <;> refine integral_congr_ae (.of_forall fun t ↦ ?_) <;>
        simp only [innerSL_apply_apply, inner_smul_right]
    rw [hswap]
    have hi1_r : Integrable (fun t : ℝ ↦ deriv (φ : ℝ → ℝ) t * inner ℝ χL (U t)) volume := by
      simpa only [innerSL_apply_apply, real_inner_smul_right, smul_eq_mul] using
        ((innerSL ℝ χL).integrable_comp hi1)
    have hi2_r : Integrable (fun t : ℝ ↦ (φ : ℝ → ℝ) t * inner ℝ χL (F t)) volume := by
      simpa only [innerSL_apply_apply, real_inner_smul_right, smul_eq_mul] using
        ((innerSL ℝ χL).integrable_comp hi2)
    rw [← integral_sub hi1_r hi2_r]
    have hcongr_int :
        (∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ χL (U t) - (φ : ℝ → ℝ) t * inner ℝ χL (F t)) =
        ∫ t : ℝ, ∫ x : ℝ,
          deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t * h1ValueL (u t) x +
            deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x * bFamilyFlux b (u t) x := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hds : ∀ x : ℝ, deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t =
          deriv (φ : ℝ → ℝ) t * (χ : ℝ → ℝ) x := fun x ↦ by
        have heq' : (fun s : ℝ ↦ (η : ℝ × ℝ → ℝ) (s, x)) =
            fun s ↦ (χ : ℝ → ℝ) x * (φ : ℝ → ℝ) s := by
          ext s; dsimp only [η]; rw [TestFunction.prodSMulCLM_apply, smul_eq_mul]
        rw [heq', deriv_const_mul _ (φ.contDiff.differentiable (by simp) t), mul_comm]
      have hdx : ∀ x : ℝ, deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x =
          (φ : ℝ → ℝ) t * deriv (χ : ℝ → ℝ) x := fun x ↦ by
        have heq' : (fun y : ℝ ↦ (η : ℝ × ℝ → ℝ) (t, y)) =
            fun y ↦ (φ : ℝ → ℝ) t * (χ : ℝ → ℝ) y := by
          ext y; dsimp only [η]; rw [TestFunction.prodSMulCLM_apply, smul_eq_mul, mul_comm]
        rw [heq', deriv_const_mul _ (χ.contDiff.differentiable (by simp) x)]
      by_cases ht : 0 < t
      · have hi_a : Integrable (fun x : ℝ ↦ deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t *
            h1ValueL (u t) x) volume := by
          have hm := ((χ.contDiff.continuous.memLp_of_hasCompactSupport
            χ.hasCompactSupport (p := 2)).const_mul (deriv (φ : ℝ → ℝ) t)).integrable_mul
            (Lp.memLp (h1ValueL (u t)))
          refine hm.congr (.of_forall fun x ↦ ?_)
          dsimp only; rw [hds x]; rfl
        have hi_b : Integrable (fun x : ℝ ↦ deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x *
            bFamilyFlux b (u t) x) volume := by
          obtain ⟨C, hC⟩ :=
            (χ.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
              χ.hasCompactSupport.deriv
          have hc : Continuous fun x : ℝ ↦ (φ : ℝ → ℝ) t * deriv (χ : ℝ → ℝ) x :=
            continuous_const.mul (χ.contDiff.continuous_deriv (by simp))
          have hbdd : ∀ x : ℝ, ‖(φ : ℝ → ℝ) t * deriv (χ : ℝ → ℝ) x‖ ≤ |(φ : ℝ → ℝ) t| * C :=
            fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
          exact ((integrable_bFamilyFlux b (u t)).bdd_mul hc.aestronglyMeasurable
            (.of_forall hbdd)).congr (.of_forall fun x ↦ by dsimp only; rw [← hdx x])
        dsimp only
        rw [integral_add hi_a hi_b]
        have h1 : ∫ x : ℝ, deriv (fun s ↦ (η : ℝ × ℝ → ℝ) (s, x)) t * h1ValueL (u t) x =
            deriv (φ : ℝ → ℝ) t * inner ℝ χL (U t) := by
          dsimp only [U]
          rw [ite_eq_left ht.le, real_inner_comm, TestFunction.inner_ambientToLp,
            ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [hds x, RCLike.inner_apply, conj_trivial, mul_assoc]
        have h2 : ∫ x : ℝ, deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x * bFamilyFlux b (u t) x =
            -(φ : ℝ → ℝ) t * inner ℝ χL (F t) := by
          dsimp only [F]
          rw [ite_eq_left ht.le, real_inner_comm, TestFunction.inner_ambientToLp]
          have hderiv_eq : (fun x : ℝ ↦ deriv (fun y ↦ (η : ℝ × ℝ → ℝ) (t, y)) x *
                bFamilyFlux b (u t) x) =
              fun x ↦ (φ : ℝ → ℝ) t * (deriv (χ : ℝ → ℝ) x * bFamilyFlux b (u t) x) := by
            ext x; rw [hdx x]; ring
          rw [hderiv_eq, integral_const_mul, integral_deriv_mul_bFamilyFlux b (u t) χ]
          have hmul : ∫ x : ℝ, (χ : ℝ → ℝ) x * bFamilyFluxDeriv b (u t) x =
              ∫ x : ℝ, inner ℝ (bFamilyFluxDeriv b (u t) x) ((χ : ℝ → ℝ) x) := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            simp only [RCLike.inner_apply, conj_trivial]
          rw [← hmul]
          ring
        rw [h1, h2]; ring
      · have ht_not : t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ ht (φ.tsupport_subset hm)
        have ht_not' : t ∉ tsupport (deriv (φ : ℝ → ℝ)) := fun hm ↦
          ht_not (tsupport_deriv_subset hm)
        have hφ0 : (φ : ℝ → ℝ) t = 0 := image_eq_zero_of_notMem_tsupport ht_not
        have hφ'0 : deriv (φ : ℝ → ℝ) t = 0 := image_eq_zero_of_notMem_tsupport ht_not'
        simp only [hφ0, hφ'0, zero_mul, sub_zero]
        symm
        refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [hds x, hdx x, hφ0, hφ'0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero]
        rfl
    rw [hcongr_int, hweak η]
  have hS_ae : (S : ℝ → ℝ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp S).locallyIntegrable (by norm_num)) fun g hg hg_cpt ↦ ?_
    let χ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg, hg_cpt, subset_univ _⟩
    have h0 := hinner_zero χ
    rw [real_inner_comm, TestFunction.inner_ambientToLp] at h0
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).symm.trans h0
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, χ, TestFunction.coe_mk]
  have hS0 : S = 0 := Lp.ext (hS_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)
  have heq_sub : ∫ t : ℝ, deriv (φ : ℝ → ℝ) t • U t = ∫ t : ℝ, (φ : ℝ → ℝ) t • F t :=
    sub_eq_zero.mp hS0
  have hleft : ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • U t =
      ∫ t : ℝ, deriv (φ : ℝ → ℝ) t • U t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_one_apply_eq_deriv]
  have hright : -∫ t : ℝ, (φ : ℝ → ℝ) t • (if 0 ≤ t then -F t else 0) =
      ∫ t : ℝ, (φ : ℝ → ℝ) t • F t := by
    have hif : (fun t : ℝ ↦ (φ : ℝ → ℝ) t • (if 0 ≤ t then -F t else 0)) =
        fun t ↦ -((φ : ℝ → ℝ) t • F t) := by
      ext t
      by_cases ht : 0 ≤ t
      · simp [ht, smul_neg]
      · simp [F, ht]
    rw [hif, integral_neg, neg_neg]
  rw [hleft, heq_sub, ← hright]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : 0 ≤ t <;> simp [F, ht]

/-- Integral evolution identity for weak solutions of `\eqref{bfam}`:
`u(t) - u(0) = -∫_0^t F_b(u(s))_x ds` in `L²(ℝ)` for all `t ≥ 0`. -/
theorem h1ValueL_sub_eq_neg_integral_bFamilyFluxDeriv (b : ℝ)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    {t : ℝ} (ht : 0 ≤ t) :
    h1ValueL (u t) - h1ValueL (u 0) = -∫ s in (0 : ℝ)..t, bFamilyFluxDeriv b (u s) := by
  have hu_cont : ContinuousOn u (Ici 0) := (isWeakBFamilySolution_def b u).mp hw |>.1
  have hwline := (hasWeakLineDerivOn_l2_of_isWeakBFamilySolution b hw).mono
    (Ω' := ⟨Ioo 0 (t + 1), isOpen_Ioo⟩) (fun _ hx ↦ hx.1)
  have hU_cont : ContinuousOn (fun s ↦ h1ValueL (u s)) (Icc 0 (t + 1)) :=
    h1ValueL.continuous.comp_continuousOn (hu_cont.mono fun _ hx ↦ hx.1)
  have hF_cont : ContinuousOn (fun s ↦ -bFamilyFluxDeriv b (u s)) (Icc 0 (t + 1)) :=
    (continuous_bFamilyFluxDeriv b).neg.comp_continuousOn (hu_cont.mono fun _ hx ↦ hx.1)
  have hF_int : IntegrableOn (fun s ↦ if 0 ≤ s then -bFamilyFluxDeriv b (u s) else 0)
      (Ioo 0 (t + 1)) volume := by
    refine (hF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun s hs ↦ (ite_eq_left hs.1.le).symm) measurableSet_Ioo
  have hae : (fun s ↦ if 0 ≤ s then h1ValueL (u s) else 0) =ᵐ[volume.restrict (Ioo 0 (t + 1))]
      fun s ↦ h1ValueL (u s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ite_eq_left hs.1.le
  have hsub := hwline.integral_eq_sub hF_int hU_cont hae
    (mem_Icc.mpr ⟨le_rfl, by linarith⟩) (mem_Icc.mpr ⟨ht, by linarith⟩)
  have hint_eq : ∫ r in (0 : ℝ)..t, (if 0 ≤ r then -bFamilyFluxDeriv b (u r) else 0) =
      -∫ r in (0 : ℝ)..t, bFamilyFluxDeriv b (u r) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht, mem_Icc] at hr
    rw [ite_eq_left hr.1]
  rw [hint_eq] at hsub
  exact hsub.symm

private lemma hasDerivWithinAt_primitive_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, f r) (f t) (Ici 0) t := by
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · exact intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hf.continuousWithinAt le_rfl).mono Ioi_subset_Ici_self)
  · have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht_pos
    have hmeas : StronglyMeasurableAtFilter f (𝓝 t) := by
      rw [← nhdsWithin_eq_nhds.mpr hnhds]
      exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t
    have hii : IntervalIntegrable f volume 0 t :=
      (hf.mono (by rw [Set.uIcc_of_le ht_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hii hmeas
      (hf.continuousAt hnhds)).hasDerivWithinAt

/-- A curve `u : ℝ → H¹(ℝ)` is a spacetime distributional weak solution of `\eqref{bfam}` if and
only if `u ∈ C([0, ∞); H¹(ℝ))` and `s ↦ h1ValueL (u s)` has derivative `-bFamilyFluxDeriv b (u t)`
within `[0, ∞)` at every `t ≥ 0`. -/
theorem isWeakBFamilySolution_iff_hasDerivWithinAt_l2 (b : ℝ)
    (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsWeakBFamilySolution b u ↔
      ContinuousOn u (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ h1ValueL (u s)) (-bFamilyFluxDeriv b (u t)) (Ici 0) t := by
  refine ⟨fun hw ↦ ?_, fun ⟨hc, hd⟩ ↦ isWeakBFamilySolution_of_hasDerivWithinAt_l2 b hc hd⟩
  have hu_cont : ContinuousOn u (Ici 0) := (isWeakBFamilySolution_def b u).mp hw |>.1
  refine ⟨hu_cont, fun t ht ↦ ?_⟩
  have hF_cont : ContinuousOn (fun s ↦ -bFamilyFluxDeriv b (u s)) (Ici 0) :=
    (continuous_bFamilyFluxDeriv b).neg.comp_continuousOn hu_cont
  let P : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦
    h1ValueL (u 0) + ∫ r in (0 : ℝ)..s, -bFamilyFluxDeriv b (u r)
  have hP_eq : ∀ s ∈ Ici (0 : ℝ), h1ValueL (u s) = P s := fun s hs ↦ by
    have hsub := h1ValueL_sub_eq_neg_integral_bFamilyFluxDeriv b hw hs
    dsimp only [P]
    rw [intervalIntegral.integral_neg, ← hsub]
    abel
  have hP_deriv : HasDerivWithinAt P (-bFamilyFluxDeriv b (u t)) (Ici 0) t :=
    (hasDerivWithinAt_primitive_Ici hF_cont ht).const_add (h1ValueL (u 0))
  exact hP_deriv.congr hP_eq (hP_eq t ht)

/-! ### `L¹(ℝ)` evolution and weighted pairing time derivatives -/

private lemma norm_lp_one_eq_integral_abs (g : Lp ℝ 1 (volume : Measure ℝ)) :
    ‖g‖ = ∫ x : ℝ, |g x| := by
  have hint : Integrable (g : ℝ → ℝ) volume := memLp_one_iff_integrable.mp (Lp.memLp g)
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- When a weak `b`-family solution `u` is `L¹(ℝ)`-valued for all `t ≥ 0`, its `L¹(ℝ)` class
`t ↦ h1ValueL1 (u t)` satisfies `u(t) - u(0) = -∫_0^t bFamilyFluxDerivL1 b (u s) ds` and is
differentiable within `[0, ∞)` in `L¹(ℝ)` with derivative `-bFamilyFluxDerivL1 b (u t)`. -/
theorem hasDerivWithinAt_l1_of_isWeakBFamilySolution {b : ℝ}
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume) :
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ if hs : 0 ≤ s then h1ValueL1 (u s) (hu1 s hs) else 0)
        (-bFamilyFluxDerivL1 b (u t)) (Ici 0) t := by
  have hu_cont : ContinuousOn u (Ici 0) := (isWeakBFamilySolution_def b u).mp hw |>.1
  have hF_cont : ContinuousOn (fun s ↦ -bFamilyFluxDerivL1 b (u s)) (Ici 0) :=
    (continuous_bFamilyFluxDerivL1 b).neg.comp_continuousOn hu_cont
  let U₁ : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun s ↦
    if hs : 0 ≤ s then h1ValueL1 (u s) (hu1 s hs) else 0
  have hprim : ∀ t : ℝ, 0 ≤ t →
      U₁ t = U₁ 0 + ∫ s in (0 : ℝ)..t, -bFamilyFluxDerivL1 b (u s) := by
    intro t ht
    let D : Lp ℝ 1 (volume : Measure ℝ) :=
      U₁ t - (U₁ 0 + ∫ s in (0 : ℝ)..t, -bFamilyFluxDerivL1 b (u s))
    have hD_ae : (D : ℝ → ℝ) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((Lp.memLp D).locallyIntegrable (by norm_num)) fun g hg hg_cpt ↦ ?_
      obtain ⟨M₀, hM₀⟩ := hg.continuous.bounded_above_of_compact_support hg_cpt
      let M : ℝ := max M₀ 0
      have hM : 0 ≤ M := le_max_right M₀ 0
      let Llin : Lp ℝ 1 (volume : Measure ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ ∫ x : ℝ, g x * v x
          map_add' := fun v w ↦ by
            have hv := memLp_one_iff_integrable.mp (Lp.memLp v)
            have hw' := memLp_one_iff_integrable.mp (Lp.memLp w)
            have hiv : Integrable (fun x ↦ g x * v x) volume :=
              hv.bdd_mul hg.continuous.aestronglyMeasurable
                (.of_forall fun x ↦ (hM₀ x).trans (le_max_left M₀ 0))
            have hiw : Integrable (fun x ↦ g x * w x) volume :=
              hw'.bdd_mul hg.continuous.aestronglyMeasurable
                (.of_forall fun x ↦ (hM₀ x).trans (le_max_left M₀ 0))
            rw [← integral_add hiv hiw]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add v w] with x hx
            rw [hx, Pi.add_apply, mul_add]
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c v] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
      let L : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] ℝ :=
        Llin.mkContinuous M fun v ↦ by
          change |∫ x : ℝ, g x * v x| ≤ M * ‖v‖
          rw [norm_lp_one_eq_integral_abs, ← integral_const_mul]
          have hv := memLp_one_iff_integrable.mp (Lp.memLp v)
          calc |∫ x : ℝ, g x * v x| ≤ ∫ x : ℝ, |g x * v x| := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun x : ℝ ↦ g x * v x)
            _ ≤ ∫ x : ℝ, M * |v x| := by
                refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                  (hv.abs.const_mul M) (.of_forall fun x ↦ ?_)
                dsimp only; rw [abs_mul]
                have hx_le : |g x| ≤ M := by
                  have hnx := hM₀ x
                  rw [Real.norm_eq_abs] at hnx
                  exact hnx.trans (le_max_left M₀ 0)
                exact mul_le_mul_of_nonneg_right hx_le (abs_nonneg _)
      have hL_D : L D = 0 := by
        have hF_ii : IntervalIntegrable (fun s ↦ -bFamilyFluxDerivL1 b (u s)) volume 0 t :=
          (hF_cont.mono (by rw [Set.uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
        have hL_int := L.intervalIntegral_comp_comm hF_ii
        dsimp only [D]
        rw [map_sub, map_add, ← hL_int]
        have hL_U : ∀ s (hs : 0 ≤ s), L (U₁ s) = ∫ x : ℝ, g x * h1ValueL (u s) x := fun s hs ↦ by
          dsimp only [U₁, L, Llin]
          rw [dite_eq_left hs]
          exact integral_congr_ae ((h1ValueL1_ae (u s) (hu1 s hs)).mono fun x hx ↦ by
            dsimp only; rw [hx])
        have hL_F : ∀ s, L (-bFamilyFluxDerivL1 b (u s)) =
            ∫ x : ℝ, g x * (-bFamilyFluxDeriv b (u s) x) := fun s ↦ by
          dsimp only [L, Llin]
          rw [map_neg]
          have heq : -(∫ x : ℝ, g x * (bFamilyFluxDerivL1 b (u s) : ℝ → ℝ) x) =
              ∫ x : ℝ, g x * (-bFamilyFluxDeriv b (u s) x) := by
            rw [← integral_neg]
            refine integral_congr_ae ((bFamilyFluxDerivL1_ae b (u s)).mono fun x hx ↦ ?_)
            dsimp only; rw [hx]; ring
          exact heq
        rw [hL_U t ht, hL_U 0 le_rfl]
        simp_rw [hL_F]
        let χ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg, hg_cpt, subset_univ _⟩
        let χL := TestFunction.ambientToLp (n := ⊤) 2 (volume : Measure ℝ) χ
        have hL2 := congrArg (fun v ↦ inner ℝ χL v)
          (h1ValueL_sub_eq_neg_integral_bFamilyFluxDeriv b hw ht)
        have hF2_cont : ContinuousOn (fun s ↦ -bFamilyFluxDeriv b (u s)) (Ici 0) :=
          (continuous_bFamilyFluxDeriv b).neg.comp_continuousOn hu_cont
        have hF2_ii : IntervalIntegrable (fun s ↦ -bFamilyFluxDeriv b (u s)) volume 0 t :=
          (hF2_cont.mono (by rw [Set.uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
        have hswap2 := (innerSL ℝ χL).intervalIntegral_comp_comm hF2_ii
        rw [← intervalIntegral.integral_neg, inner_sub_right] at hL2
        change _ = innerSL ℝ χL (∫ s in (0 : ℝ)..t, -bFamilyFluxDeriv b (u s)) at hL2
        rw [← hswap2] at hL2
        have hpair : ∀ w : Lp ℝ 2 (volume : Measure ℝ),
            inner ℝ χL w = ∫ x : ℝ, g x * w x := fun w ↦ by
          rw [real_inner_comm, TestFunction.inner_ambientToLp]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial, χ, TestFunction.coe_mk]
        rw [hpair, hpair] at hL2
        have hpair_int : ∫ s in (0 : ℝ)..t,
            innerSL ℝ χL (-bFamilyFluxDeriv b (u s)) =
            ∫ s in (0 : ℝ)..t, ∫ x : ℝ, g x * (-bFamilyFluxDeriv b (u s) x) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [innerSL_apply_apply, hpair]
          refine integral_congr_ae ((Lp.coeFn_neg (bFamilyFluxDeriv b (u s))).mono fun x hx ↦ ?_)
          dsimp only; rw [hx, Pi.neg_apply]
        rw [hpair_int] at hL2
        linarith
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hL_D
      exact smul_eq_mul _ _
    exact sub_eq_zero.mp (Lp.ext (hD_ae.trans (Lp.coeFn_zero ℝ 1 volume).symm))
  intro t ht
  have hprim_deriv : HasDerivWithinAt
      (fun s ↦ U₁ 0 + ∫ r in (0 : ℝ)..s, -bFamilyFluxDerivL1 b (u r))
      (-bFamilyFluxDerivL1 b (u t)) (Ici 0) t :=
    (hasDerivWithinAt_primitive_Ici hF_cont ht).const_add (U₁ 0)
  exact hprim_deriv.congr hprim (hprim t ht)

/-- Time derivative of a pairing `t ↦ ∫ x, w t x * f t x` of two `L²(ℝ)`-differentiable curves. -/
theorem hasDerivWithinAt_integral_l2_pairing {w f : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {w' f' : Lp ℝ 2 (volume : Measure ℝ)} {s : Set ℝ} {t₀ : ℝ}
    (hw : HasDerivWithinAt w w' s t₀) (hf : HasDerivWithinAt f f' s t₀) :
    HasDerivWithinAt (fun t : ℝ ↦ ∫ x : ℝ, w t x * f t x)
      (∫ x : ℝ, w' x * f t₀ x + w t₀ x * f' x) s t₀ := by
  have heq : (fun t : ℝ ↦ ∫ x : ℝ, w t x * f t x) = fun t ↦ inner ℝ (w t) (f t) := by
    ext t
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hrhs : inner ℝ (w t₀) f' + inner ℝ w' (f t₀) =
      ∫ x : ℝ, w' x * f t₀ x + w t₀ x * f' x := by
    rw [L2.inner_def, L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hi1 : Integrable (fun x : ℝ ↦ f' x * w t₀ x) volume :=
      (Lp.memLp f').integrable_mul (Lp.memLp (w t₀))
    have hi2 : Integrable (fun x : ℝ ↦ f t₀ x * w' x) volume :=
      (Lp.memLp (f t₀)).integrable_mul (Lp.memLp w')
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [heq, ← hrhs]
  exact hw.inner ℝ hf

/-- Time derivative of a weighted `L¹(ℝ)` integral `t ↦ ∫ x, w t x * f t x` when `f` is
`L¹(ℝ)`-differentiable and `w` is uniformly bounded and Lipschitz in `t` near `t₀`. -/
theorem hasDerivWithinAt_integral_mul_lpOne {f : ℝ → Lp ℝ 1 (volume : Measure ℝ)}
    {f' : Lp ℝ 1 (volume : Measure ℝ)} {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ))
    (hf : HasDerivWithinAt f f' (Ici 0) t₀)
    {w : ℝ → ℝ → ℝ} {w' : ℝ → ℝ} {I : Set ℝ} {M B : ℝ}
    (hI : I ∈ 𝓝[Ici (0 : ℝ)] t₀) (hB : 0 ≤ B)
    (hw_meas : ∀ s ∈ I, AEStronglyMeasurable (w s) volume)
    (hw'_meas : AEStronglyMeasurable w' volume)
    (hw_bd : ∀ s ∈ I, ∀ x : ℝ, |w s x| ≤ M)
    (hw_deriv : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) (w' x) (Ici 0) t₀)
    (hw_lip : ∀ s ∈ I, ∀ x : ℝ, |w s x - w t₀ x| ≤ B * |s - t₀|) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ x : ℝ, w s x * f s x)
      (∫ x : ℝ, w' x * f t₀ x + w t₀ x * f' x) (Ici 0) t₀ := by
  have ht₀I : t₀ ∈ I := mem_of_mem_nhdsWithin ht₀ hI
  have hw'_bd : ∀ x : ℝ, |w' x| ≤ B := fun x ↦ by
    have ht_oi : Tendsto (slope (fun s ↦ w s x) t₀) (𝓝[>] t₀) (𝓝 (w' x)) := by
      refine (hasDerivWithinAt_iff_tendsto_slope.mp (hw_deriv x)).mono_left ?_
      refine nhdsWithin_mono t₀ ?_
      intro s hs
      exact ⟨ht₀.out.trans hs.le, hs.ne'⟩
    have hev : ∀ᶠ s in 𝓝[>] t₀, |slope (fun s ↦ w s x) t₀ s| ≤ B := by
      have hIoi : I ∩ Ioi t₀ ∈ 𝓝[>] t₀ :=
        inter_mem
          (nhdsWithin_mono t₀
            (show Ioi t₀ ⊆ Ici (0 : ℝ) from fun _ hs ↦ ht₀.out.trans (mem_Ioi.mp hs).le) hI)
          self_mem_nhdsWithin
      filter_upwards [hIoi] with s ⟨hsI, hs_gt⟩
      rw [slope_def_field, abs_div, abs_of_pos (sub_pos.mpr hs_gt)]
      exact div_le_of_le_mul₀ (sub_pos.mpr hs_gt).le hB
        (by simpa only [abs_of_pos (sub_pos.mpr hs_gt), mul_comm] using hw_lip s hsI x)
    exact le_of_tendsto ht_oi.abs hev
  let l := 𝓝[Ici (0 : ℝ) \ {t₀}] t₀
  have hne_l : ∀ᶠ s in l, s ∈ I ∧ s ∈ Ici (0 : ℝ) \ {t₀} :=
    inter_mem (nhdsWithin_mono t₀ sdiff_subset hI) self_mem_nhdsWithin
  have hf_slope : Tendsto (fun s ↦ M * ‖slope f t₀ s - f'‖) l (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp hf)).const_mul
        M)
  have hf'_int : Integrable (fun x : ℝ ↦ 2 * M * |f' x|) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp f')).abs.const_mul (2 * M)
  have hf'_lim : Tendsto (fun s ↦ ∫ x : ℝ, |w s x - w t₀ x| * |f' x|) l (𝓝 0) := by
    rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * M * |f' x|) ?_ ?_
      hf'_int ?_
    · filter_upwards [hne_l] with s ⟨hsI, _⟩
      exact (continuous_abs.comp_aestronglyMeasurable
        ((hw_meas s hsI).sub (hw_meas t₀ ht₀I))).mul
        (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f'))
    · filter_upwards [hne_l] with s ⟨hsI, _⟩
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith [hw_bd s hsI x, hw_bd t₀ ht₀I x])) (abs_nonneg _)
    · filter_upwards with x
      have hc := (hw_deriv x).continuousWithinAt
      have hc' : Tendsto (fun s ↦ |w s x - w t₀ x| * |f' x|) l (𝓝 0) := by
        simpa only [sub_self, abs_zero, zero_mul] using
          (((hc.tendsto.mono_left (nhdsWithin_mono t₀ sdiff_subset)).sub_const
            (w t₀ x)).abs.mul_const |f' x|)
      exact hc'
  have hft_int : Integrable (fun x : ℝ ↦ (B + B) * |f t₀ x|) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp (f t₀))).abs.const_mul (B + B)
  have hft_lim : Tendsto (fun s ↦ ∫ x : ℝ, |slope (fun r ↦ w r x) t₀ s - w' x| * |f t₀ x|)
      l (𝓝 0) := by
    rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (B + B) * |f t₀ x|) ?_ ?_
      hft_int ?_
    · filter_upwards [hne_l] with s ⟨hsI, _⟩
      refine ((continuous_abs.comp_aestronglyMeasurable
          ((((hw_meas s hsI).sub (hw_meas t₀ ht₀I)).const_smul (s - t₀)⁻¹).sub hw'_meas)).mul
        (continuous_abs.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (f t₀)))).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slope_def_field,
        div_eq_inv_mul]
    · filter_upwards [hne_l] with s ⟨hsI, hs_mem⟩
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      have hsl : |slope (fun r ↦ w r x) t₀ s| ≤ B := by
        have hne : s - t₀ ≠ 0 := sub_ne_zero.mpr hs_mem.2
        rw [slope_def_field, abs_div]
        exact div_le_of_le_mul₀ (abs_nonneg _) hB (hw_lip s hsI x)
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hsl (hw'_bd x)))
        (abs_nonneg _)
    · filter_upwards with x
      simpa only [sub_self, abs_zero, zero_mul] using
        (((hasDerivWithinAt_iff_tendsto_slope.mp (hw_deriv x)).sub_const
          (w' x)).abs.mul_const |f t₀ x|)
  have hmain_bound : ∀ᶠ s in l,
      ‖slope (fun r ↦ ∫ x : ℝ, w r x * f r x) t₀ s -
        ∫ x : ℝ, w' x * f t₀ x + w t₀ x * f' x‖ ≤
      M * ‖slope f t₀ s - f'‖ + (∫ x : ℝ, |w s x - w t₀ x| * |f' x|) +
        ∫ x : ℝ, |slope (fun r ↦ w r x) t₀ s - w' x| * |f t₀ x| := by
    filter_upwards [hne_l] with s ⟨hsI, hs_mem⟩
    have hint_w_s : Integrable (fun x ↦ w s x * f s x) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (f s))).bdd_mul (hw_meas s hsI)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd s hsI x)
    have hint_w_t0 : Integrable (fun x ↦ w t₀ x * f t₀ x) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (f t₀))).bdd_mul (hw_meas t₀ ht₀I)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd t₀ ht₀I x)
    have hint_wt0_f' : Integrable (fun x ↦ w t₀ x * f' x) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp f')).bdd_mul (hw_meas t₀ ht₀I)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd t₀ ht₀I x)
    have hint_w'_ft0 : Integrable (fun x ↦ w' x * f t₀ x) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (f t₀))).bdd_mul hw'_meas
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw'_bd x)
    have hint_ws_sl : Integrable (fun x ↦ w s x * (slope f t₀ s - f') x) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (slope f t₀ s - f'))).bdd_mul (hw_meas s hsI)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd s hsI x)
    have hint_diff_f' : Integrable (fun x ↦ (w s x - w t₀ x) * f' x) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp f')).bdd_mul
        ((hw_meas s hsI).sub (hw_meas t₀ ht₀I))
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          calc |w s x - w t₀ x| ≤ |w s x| + |w t₀ x| := abs_sub _ _
            _ ≤ M + M := add_le_add (hw_bd s hsI x) (hw_bd t₀ ht₀I x))
    have hint_slw_ft0 : Integrable (fun x ↦ (slope (fun r ↦ w r x) t₀ s - w' x) * f t₀ x)
        volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (f t₀))).bdd_mul
        ((((((hw_meas s hsI).sub (hw_meas t₀ ht₀I)).const_smul (s - t₀)⁻¹).sub hw'_meas)).congr
          (.of_forall fun x ↦ by simp [slope_def_field, div_eq_inv_mul]))
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, slope_def_field]
          have h1 : |(w s x - w t₀ x) / (s - t₀)| ≤ B := by
            rw [abs_div]
            exact div_le_of_le_mul₀ (abs_nonneg _) hB (hw_lip s hsI x)
          calc |(w s x - w t₀ x) / (s - t₀) - w' x|
              ≤ |(w s x - w t₀ x) / (s - t₀)| + |w' x| := abs_sub _ _
            _ ≤ B + B := add_le_add h1 (hw'_bd x))
    have hsplit_eq : slope (fun r ↦ ∫ x : ℝ, w r x * f r x) t₀ s -
          ∫ x : ℝ, w' x * f t₀ x + w t₀ x * f' x =
        (∫ x : ℝ, w s x * (slope f t₀ s - f') x) +
          (∫ x : ℝ, (w s x - w t₀ x) * f' x) +
          ∫ x : ℝ, (slope (fun r ↦ w r x) t₀ s - w' x) * f t₀ x := by
      have hint_sum12 : Integrable (fun x : ℝ ↦
          w s x * (slope f t₀ s - f') x + (w s x - w t₀ x) * f' x) volume :=
        hint_ws_sl.add hint_diff_f'
      rw [slope_def_field, div_eq_inv_mul, ← integral_sub hint_w_s hint_w_t0,
        ← integral_const_mul, integral_add hint_w'_ft0 hint_wt0_f',
        ← integral_add hint_ws_sl hint_diff_f',
        ← integral_add hint_sum12 hint_slw_ft0]
      have hdiff_sub : ∫ x : ℝ, (s - t₀)⁻¹ * (w s x * f s x - w t₀ x * f t₀ x) -
          (w' x * f t₀ x + w t₀ x * f' x) =
          (∫ x : ℝ, (s - t₀)⁻¹ * (w s x * f s x - w t₀ x * f t₀ x)) -
            ((∫ x : ℝ, w' x * f t₀ x) + ∫ x : ℝ, w t₀ x * f' x) := by
        have hint_lhs : Integrable (fun x : ℝ ↦
            (s - t₀)⁻¹ * (w s x * f s x - w t₀ x * f t₀ x)) volume :=
          (hint_w_s.sub hint_w_t0).const_mul (s - t₀)⁻¹
        have hint_rhs : Integrable (fun x : ℝ ↦ w' x * f t₀ x + w t₀ x * f' x) volume :=
          hint_w'_ft0.add hint_wt0_f'
        rw [integral_sub hint_lhs hint_rhs, integral_add hint_w'_ft0 hint_wt0_f']
      rw [← hdiff_sub]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (slope f t₀ s) f',
        Lp.coeFn_smul (s - t₀)⁻¹ (f s - f t₀), Lp.coeFn_sub (f s) (f t₀)] with x hsf hsm hfsub
      have hsf_x : (slope f t₀ s - f') x = (s - t₀)⁻¹ * (f s x - f t₀ x) - f' x := by
        rw [hsf, Pi.sub_apply, slope_def_module, hsm, Pi.smul_apply, smul_eq_mul, hfsub,
          Pi.sub_apply]
      rw [hsf_x, slope_def_field]
      ring
    have hb1 : |∫ x : ℝ, w s x * (slope f t₀ s - f') x| ≤ M * ‖slope f t₀ s - f'‖ := by
      rw [norm_lp_one_eq_integral_abs, ← integral_const_mul]
      calc |∫ x : ℝ, w s x * (slope f t₀ s - f') x|
          ≤ ∫ x : ℝ, |w s x * (slope f t₀ s - f') x| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x : ℝ ↦ w s x * (slope f t₀ s - f') x)
        _ ≤ ∫ x : ℝ, M * |(slope f t₀ s - f') x| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              ((memLp_one_iff_integrable.mp (Lp.memLp (slope f t₀ s - f'))).abs.const_mul M)
              (.of_forall fun x ↦ ?_)
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hw_bd s hsI x) (abs_nonneg _)
    have hb2 : |∫ x : ℝ, (w s x - w t₀ x) * f' x| ≤ ∫ x : ℝ, |w s x - w t₀ x| * |f' x| := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x ↦ (w s x - w t₀ x) * f' x)
    have hb3 : |∫ x : ℝ, (slope (fun r ↦ w r x) t₀ s - w' x) * f t₀ x| ≤
        ∫ x : ℝ, |slope (fun r ↦ w r x) t₀ s - w' x| * |f t₀ x| := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x ↦ (slope (fun r ↦ w r x) t₀ s - w' x) * f t₀ x)
    rw [hsplit_eq, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3)
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hmain_bound ?_
  simpa only [add_zero] using (hf_slope.add hf'_lim).add hft_lim

end Papers.arxiv_2408_07043

