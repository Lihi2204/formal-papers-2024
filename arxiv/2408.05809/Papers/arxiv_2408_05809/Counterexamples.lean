/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisha Bohra, Gopal Datt, Ritesh Pal,
   "Lappan's five-point theorem for {\phi}-Normal Harmonic Mappings", arXiv:2408.05809,
   https://arxiv.org/abs/2408.05809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05809.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples and Refutations for Bohra–Datt–Pal (`arXiv:2408.05809`)

This module formalizes explicit counterexamples refuting the false main theorems of Bohra, Datt,
and Pal (*Lappan's five-point theorem for $\varphi$-Normal Harmonic Mappings*, `arXiv:2408.05809`)
under standard Lean axioms only:

* `varphiCounterexample r := (1 - r) ^ (-3 / 2 : ℝ)` is smoothly increasing on `[0, 1)`.
* `fCounterexample z := hCounterexample z + conj (gCounterexample z)` with
  `hCounterexample z := 1 + (1 - z)⁻¹` and
  `gCounterexample z := 1 - (1 - z)⁻¹ - Complex.log (1 - z)` is a sense-preserving harmonic
  mapping on `unitDisc` with canonical normalization `gCounterexample 0 = 0`, `Re f > 1` on
  `unitDisc`, and `¬ IsPhiNormalHarmonicMapping varphiCounterexample fCounterexample`.
* `not_theorem_1_3`: refutes the harmonic Zalcman rescaling equivalence (`\label{T M: Zalcman}`,
  `main.tex:200-205`) by proving that no rescaled sequence
  `z ↦ fCounterexample (zseq n + (ρ n : ℂ) * z / varphiCounterexample ‖zseq n‖)` with
  `zseq n ∈ unitDisc`, `ρ n > 0`, `ρ n → 0` can converge locally uniformly (or even pointwise) to
  a non-constant limit on `ℂ`.
* `not_theorem_1_5`: refutes the harmonic five-point criterion (`\label{T: five valued}`,
  `main.tex:227-234`) using the five-point omitted set `{0, -1, -2, -3, -4}`.
* `not_exists_smoothlyIncreasingOnIcc`: proves the literal `[0, 1]` weight hypothesis in the
  four-point criterion (`\label{T: four point}`, `main.tex:244`) is unsatisfiable.
* `not_theorem_1_6_on_Ico`: refutes the four-point criterion (`\label{T: four point}`,
  `main.tex:243-252`) on the intended `[0, 1)` weight domain using the four-point omitted set
  `{0, -1, -2, -3}`.

## Main declarations

* `Papers.arxiv_2408_05809.varphiCounterexample`,
  `Papers.arxiv_2408_05809.hCounterexample`,
  `Papers.arxiv_2408_05809.gCounterexample`,
  `Papers.arxiv_2408_05809.fCounterexample`
* `Papers.arxiv_2408_05809.isSmoothlyIncreasing_varphiCounterexample`
* `Papers.arxiv_2408_05809.harmonicOnNhd_fCounterexample`
* `Papers.arxiv_2408_05809.isSensePreservingOn_fCounterexample`
* `Papers.arxiv_2408_05809.not_isPhiNormalHarmonicMapping_fCounterexample`
* `Papers.arxiv_2408_05809.not_theorem_1_3`
* `Papers.arxiv_2408_05809.not_theorem_1_5`
* `Papers.arxiv_2408_05809.not_exists_smoothlyIncreasingOnIcc`
* `Papers.arxiv_2408_05809.not_theorem_1_6_on_Ico`

## Source correspondence

* `main.tex:200-205`: `not_theorem_1_3`.
* `main.tex:227-234`: `not_theorem_1_5`.
* `main.tex:243-252`: `not_exists_smoothlyIncreasingOnIcc`,
  `not_theorem_1_6_on_Ico`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2408_05809

/-! ### Explicit counterexample weight and harmonic mapping -/

/-- Smoothly increasing weight `φ(r) = (1 - r)^(-3/2)` on `[0, 1)`. -/
noncomputable def varphiCounterexample (r : ℝ) : ℝ :=
  (1 - r) ^ (-3 / 2 : ℝ)

/-- Definitional evaluation of `varphiCounterexample`. -/
@[simp]
lemma varphiCounterexample_apply (r : ℝ) :
    varphiCounterexample r = (1 - r) ^ (-3 / 2 : ℝ) := by
  rfl

/-- Holomorphic part `h(z) = 1 + (1 - z)⁻¹` of the counterexample mapping. -/
noncomputable def hCounterexample (z : ℂ) : ℂ :=
  1 + (1 - z)⁻¹

/-- Definitional evaluation of `hCounterexample`. -/
lemma hCounterexample_apply (z : ℂ) : hCounterexample z = 1 + (1 - z)⁻¹ := by
  rfl

/-- Anti-holomorphic generator `g(z) = 1 - (1 - z)⁻¹ - log(1 - z)` of the counterexample. -/
noncomputable def gCounterexample (z : ℂ) : ℂ :=
  1 - (1 - z)⁻¹ - Complex.log (1 - z)

/-- Definitional evaluation of `gCounterexample`. -/
lemma gCounterexample_apply (z : ℂ) :
    gCounterexample z = 1 - (1 - z)⁻¹ - Complex.log (1 - z) := by
  rfl

/-- Sense-preserving harmonic counterexample `f(z) = h(z) + conj (g(z))` on `unitDisc`. -/
noncomputable def fCounterexample (z : ℂ) : ℂ :=
  hCounterexample z + conj (gCounterexample z)

/-- Definitional evaluation of `fCounterexample`. -/
lemma fCounterexample_apply (z : ℂ) :
    fCounterexample z = hCounterexample z + conj (gCounterexample z) := by
  rfl

/-- Canonical normalization `gCounterexample 0 = 0`. -/
lemma gCounterexample_zero : gCounterexample 0 = 0 := by
  simp [gCounterexample_apply]

/-- For every `r ∈ [0, 1)`, `1 ≤ varphiCounterexample r`. -/
lemma one_le_varphiCounterexample {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ varphiCounterexample r := by
  rw [varphiCounterexample_apply]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_le : 1 - r ≤ 1 := by linarith
  have h := Real.rpow_le_rpow_of_nonpos h1r_pos h1r_le (by norm_num : (-3 / 2 : ℝ) ≤ 0)
  simpa using h

/-- `varphiCounterexample` satisfies `IsSmoothlyIncreasing`. -/
theorem isSmoothlyIncreasing_varphiCounterexample :
    IsSmoothlyIncreasing varphiCounterexample := by
  rw [isSmoothlyIncreasing_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [varphiCounterexample_apply]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _
  · intro r₁ _hr₁ r₂ hr₂ hle
    simp only [varphiCounterexample_apply]
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr₂.2) (by linarith) (by norm_num)
  · have hsqrt : Filter.Tendsto (fun r : ℝ ↦ ((1 - r) ^ (1 / 2 : ℝ))⁻¹) (𝓝[<] 1)
        Filter.atTop := by
      refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun r hr ↦
        Real.rpow_pos_of_pos (sub_pos.mpr hr) _⟩
      have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 (0 : ℝ)) := by
        have hc : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1 : ℝ)) :=
          tendsto_const_nhds.sub tendsto_id
        simpa using hc.mono_left nhdsWithin_le_nhds
      have hpow : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
      have hcomp := hpow.tendsto.comp hsub
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hcomp
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
    have hneg : (-3 / 2 : ℝ) = -(3 / 2 : ℝ) := by norm_num
    rw [varphiCounterexample_apply, hneg, Real.rpow_neg h1r_pos.le]
    have hpow_eq : (1 - r) ^ (3 / 2 : ℝ) = (1 - r) ^ (1 / 2 : ℝ) * (1 - r) := by
      conv_rhs => rhs; rw [← Real.rpow_one (1 - r)]
      rw [← Real.rpow_add h1r_pos]
      norm_num
    rw [hpow_eq, mul_inv, mul_assoc, inv_mul_cancel₀ h1r_pos.ne', mul_one]
  · intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max C 1
    have hR_pos : 0 < R := by positivity
    have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
      (mem_closedBall_zero_iff.mp (hC hz)).trans (le_max_left C 1)
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) 1 :=
      Real.continuousAt_rpow_const 1 (-3 / 2) (Or.inl (by norm_num))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let η : ℝ := min (δ / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
    let r₀ : ℝ := max (1 / 2 : ℝ) (1 - (η / R) ^ 2)
    have hr₀_lt : r₀ < 1 := by
      refine max_lt (by norm_num) ?_
      have : 0 < (η / R) ^ 2 := by positivity
      linarith
    have hmem : Set.Ioo r₀ 1 ∈ 𝓝[<] (1 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_lt)) self_mem_nhdsWithin
    refine Filter.eventually_comap.mpr (Filter.eventually_of_mem hmem fun r hr a ha ↦ ?_)
    subst ha
    have hr_gt : r₀ < ‖a‖ := hr.1
    have ha_lt1 : ‖a‖ < 1 := hr.2
    have ht_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt1
    have ht_lt_sq : 1 - ‖a‖ < (η / R) ^ 2 := by
      have h1 : 1 - (η / R) ^ 2 < ‖a‖ := lt_of_le_of_lt (le_max_right _ _) hr_gt
      linarith
    have hhalf_pos : 0 ≤ (1 - ‖a‖) ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht_pos.le _
    have hhalf_sq : ((1 - ‖a‖) ^ (1 / 2 : ℝ)) ^ 2 = 1 - ‖a‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      norm_num
    have hhalf_lt : (1 - ‖a‖) ^ (1 / 2 : ℝ) < η / R := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [hhalf_sq]
      exact ht_lt_sq
    intro z hz
    have hzR : ‖z‖ ≤ R := hKR z hz
    have hφa_pos : 0 < varphiCounterexample ‖a‖ := by
      rw [varphiCounterexample_apply]
      exact Real.rpow_pos_of_pos ht_pos _
    have hφa_inv : (varphiCounterexample ‖a‖)⁻¹ = (1 - ‖a‖) * (1 - ‖a‖) ^ (1 / 2 : ℝ) := by
      rw [varphiCounterexample_apply, ← Real.rpow_neg ht_pos.le]
      conv_rhs => lhs; rw [← Real.rpow_one (1 - ‖a‖)]
      rw [← Real.rpow_add ht_pos]
      norm_num
    have hstep_lt : ‖z / (varphiCounterexample ‖a‖ : ℂ)‖ < η * (1 - ‖a‖) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφa_pos, div_eq_mul_inv,
        hφa_inv]
      have h1 : ‖z‖ * ((1 - ‖a‖) * (1 - ‖a‖) ^ (1 / 2 : ℝ)) ≤
          R * ((1 - ‖a‖) * (1 - ‖a‖) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hzR (mul_nonneg ht_pos.le hhalf_pos)
      have h2 : R * ((1 - ‖a‖) * (1 - ‖a‖) ^ (1 / 2 : ℝ)) <
          R * ((1 - ‖a‖) * (η / R)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hhalf_lt ht_pos) hR_pos
      have h3 : R * ((1 - ‖a‖) * (η / R)) = η * (1 - ‖a‖) := by
        field_simp [hR_pos.ne']
      linarith
    set u : ℝ := (1 - ‖a + z / (varphiCounterexample ‖a‖ : ℂ)‖) / (1 - ‖a‖)
    have hu_diff : |u - 1| < η := by
      have hsub1 : u - 1 = (‖a‖ - ‖a + z / (varphiCounterexample ‖a‖ : ℂ)‖) / (1 - ‖a‖) := by
        dsimp [u]
        field_simp [ht_pos.ne']
        ring
      have hsub2 : |‖a‖ - ‖a + z / (varphiCounterexample ‖a‖ : ℂ)‖| ≤
          ‖z / (varphiCounterexample ‖a‖ : ℂ)‖ := by
        simpa [add_sub_cancel_left] using
          abs_norm_sub_norm_le a (a + z / (varphiCounterexample ‖a‖ : ℂ))
      rw [hsub1, abs_div, abs_of_pos ht_pos]
      exact (div_lt_iff₀ ht_pos).mpr (hsub2.trans_lt hstep_lt)
    have hu_pos : 0 < u := by
      have hη_le : η ≤ 1 / 2 := min_le_right _ _
      linarith [(abs_lt.mp hu_diff).1]
    have h1az_nonneg : 0 ≤ 1 - ‖a + z / (varphiCounterexample ‖a‖ : ℂ)‖ := by
      have hu_eq : 1 - ‖a + z / (varphiCounterexample ‖a‖ : ℂ)‖ = u * (1 - ‖a‖) := by
        dsimp [u]
        field_simp [ht_pos.ne']
      rw [hu_eq]
      exact (mul_pos hu_pos ht_pos).le
    have hratio_eq :
        varphiCounterexample ‖a + z / (varphiCounterexample ‖a‖ : ℂ)‖ / varphiCounterexample ‖a‖ =
          u ^ (-3 / 2 : ℝ) := by
      dsimp [u]
      simp only [varphiCounterexample_apply] at h1az_nonneg ⊢
      rw [← Real.div_rpow h1az_nonneg ht_pos.le]
    have hu_dist : dist u 1 < δ := by
      rw [Real.dist_eq]
      exact hu_diff.trans_le ((min_le_left _ _).trans (by linarith))
    have hdist := hδ hu_dist
    simp only [Real.one_rpow] at hdist
    rwa [dist_comm, hratio_eq]

private lemma one_sub_mem_slitPlane_of_re_lt_one {z : ℂ} (hz : z.re < 1) :
    1 - z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [sub_pos.mpr hz]))

private lemma one_sub_mem_slitPlane_of_mem_unitDisc {z : ℂ} (hz : z ∈ unitDisc) :
    1 - z ∈ Complex.slitPlane :=
  one_sub_mem_slitPlane_of_re_lt_one
    ((Complex.re_le_norm z).trans_lt (mem_unitDisc_iff.mp hz))

private lemma hasDerivAt_hCounterexample {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt hCounterexample (((1 - z) ^ 2)⁻¹) z := by
  have h1z : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hinv := h1z.inv hz
  convert (hasDerivAt_const z (1 : ℂ)).add hinv using 1
  · ext w; rfl
  · simp [div_eq_mul_inv]

private lemma hasDerivAt_gCounterexample {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt gCounterexample (-z / (1 - z) ^ 2) z := by
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1z : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hinv := h1z.inv hne
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hz).comp z h1z
  have hsub := ((hasDerivAt_const z (1 : ℂ)).sub hinv).sub hlog
  convert hsub using 1
  · ext w; simp [gCounterexample_apply]
  · field_simp [hne]
    ring

/-- `fCounterexample` is harmonic on `unitDisc`. -/
theorem harmonicOnNhd_fCounterexample : HarmonicOnNhd fCounterexample unitDisc := by
  have hh_an : AnalyticOnNhd ℂ hCounterexample unitDisc := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_unitDisc hz)
    exact (analyticAt_const (v := (1 : ℂ))).add ((analyticAt_const.sub analyticAt_id).inv hne)
  have hg_an : AnalyticOnNhd ℂ gCounterexample unitDisc := fun z hz ↦ by
    have hslit := one_sub_mem_slitPlane_of_mem_unitDisc hz
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
    exact ((analyticAt_const (v := (1 : ℂ))).sub
      ((analyticAt_const.sub analyticAt_id).inv hne)).sub
      ((analyticAt_const.sub analyticAt_id).clog hslit)
  have hharm := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an
  have hfeq : (fun z ↦ hCounterexample z + conj (gCounterexample z)) = fCounterexample := rfl
  rwa [← hfeq]

/-- `fCounterexample` is sense-preserving on `unitDisc`. -/
theorem isSensePreservingOn_fCounterexample :
    Complex.IsSensePreservingOn fCounterexample unitDisc := by
  rw [Complex.isSensePreservingOn_iff_complexJacobian_pos]
  intro z hz
  have hslit := one_sub_mem_slitPlane_of_mem_unitDisc hz
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hdh := hasDerivAt_hCounterexample hne
  have hdg := hasDerivAt_gCounterexample hslit
  have hfeq : fCounterexample = fun w ↦ hCounterexample w + conj (gCounterexample w) := rfl
  rw [hfeq, Complex.complexJacobian_add_conj hdh.differentiableAt hdg.differentiableAt,
    hdh.deriv, hdg.deriv]
  have hz_lt : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
  rw [norm_inv, norm_pow, norm_div, norm_neg, norm_pow, inv_eq_one_div, sub_pos]
  have hlt : ‖z‖ / ‖1 - z‖ ^ 2 < 1 / ‖1 - z‖ ^ 2 :=
    div_lt_div_of_pos_right hz_lt (pow_pos h1z_pos 2)
  exact sq_lt_sq' (by linarith [div_nonneg (norm_nonneg z) (sq_nonneg ‖1 - z‖)]) hlt

private lemma re_fCounterexample (z : ℂ) :
    (fCounterexample z).re = 2 - Real.log ‖1 - z‖ := by
  rw [fCounterexample_apply, Complex.add_re, Complex.conj_re, hCounterexample_apply,
    gCounterexample_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.log_re]
  ring

/-- On `unitDisc`, `1 < (fCounterexample z).re`, so `fCounterexample` omits every value with real
part `≤ 1`. -/
theorem one_lt_re_fCounterexample {z : ℂ} (hz : z ∈ unitDisc) :
    1 < (fCounterexample z).re := by
  rw [re_fCounterexample]
  have hnorm_pos : 0 < ‖1 - z‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_unitDisc hz))
  have hnorm_lt2 : ‖1 - z‖ < 2 := calc
    ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
    _ < 1 + 1 := by simp [mem_unitDisc_iff.mp hz]
    _ = 2 := by norm_num
  have hlog : Real.log ‖1 - z‖ < 1 :=
    (Real.log_lt_log hnorm_pos hnorm_lt2).trans (Real.log_two_lt_d9.trans (by norm_num))
  linarith

/-- `fCounterexample` is not `varphiCounterexample`-normal on `unitDisc`. -/
theorem not_isPhiNormalHarmonicMapping_fCounterexample :
    ¬ IsPhiNormalHarmonicMapping varphiCounterexample fCounterexample := by
  have hφ_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < varphiCounterexample r :=
    (isSmoothlyIncreasing_iff.mp isSmoothlyIncreasing_varphiCounterexample).1
  rw [isPhiNormalHarmonicMapping_iff_mul hφ_pos]
  rintro ⟨_, M, hM⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let zseq : ℕ → ℂ := fun n ↦ ((1 - t n : ℝ) : ℂ)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_le_half : ∀ n, t n ≤ 1 / 2 := fun n ↦ by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz_mem : ∀ n, zseq n ∈ unitDisc := fun n ↦ by
    rw [mem_unitDisc_iff]
    dsimp [zseq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht_le_half n])]
    linarith [ht_pos n]
  have ht_lim : Filter.Tendsto t Filter.atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_pos⟩
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [Function.comp, t]
    push_cast
    ring_nf
  let denom : ℝ → ℝ := fun u ↦ u ^ (1 / 2 : ℝ) * (1 + (2 - Real.log u) ^ 2)
  have hdenom_lim : Filter.Tendsto denom (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun u hu ↦ by
      dsimp [denom]
      exact mul_pos (Real.rpow_pos_of_pos hu _) (by positivity)⟩
    have hlog_pow := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 4)
    have hquarter : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 / 4 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hhalf : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsq : Filter.Tendsto
        (fun u : ℝ ↦ (2 * u ^ (1 / 4 : ℝ) - Real.log u * u ^ (1 / 4 : ℝ)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlin := ((tendsto_const_nhds (x := (2 : ℝ)).mul hquarter).sub hlog_pow).pow 2
      simpa using hlin
    have hsum := hhalf.add hsq
    simpa only [add_zero] using hsum.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      dsimp [denom]
      have hu_nonneg : 0 ≤ u := hu.le
      have hsq_eq : (u ^ (1 / 4 : ℝ)) ^ 2 = u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nonneg]
        norm_num
      have hpoly : (2 * u ^ (1 / 4 : ℝ) - Real.log u * u ^ (1 / 4 : ℝ)) ^ 2 =
          (u ^ (1 / 4 : ℝ)) ^ 2 * (2 - Real.log u) ^ 2 := by ring
      rw [hpoly, hsq_eq]
      ring)
  have hinv_lim : Filter.Tendsto (fun n ↦ (denom (t n))⁻¹) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.inv_tendsto_nhdsGT_zero hdenom_lim).comp ht_lim
  obtain ⟨n, hn⟩ := (hinv_lim.eventually (eventually_gt_atTop M)).exists
  have hMn := hM (zseq n) (hz_mem n)
  have htp := ht_pos n
  have hth := ht_le_half n
  have h1zn : 1 - zseq n = (t n : ℂ) := by
    dsimp [zseq]
    push_cast
    ring
  have hdh := hasDerivAt_hCounterexample (by rw [h1zn]; exact Complex.ofReal_ne_zero.mpr htp.ne')
  have hdg := hasDerivAt_gCounterexample (by
    rw [h1zn]
    exact Complex.ofReal_mem_slitPlane.mpr htp)
  have hfz : fCounterexample (zseq n) = ((2 - Real.log (t n) : ℝ) : ℂ) := by
    rw [fCounterexample_apply, hCounterexample_apply, gCounterexample_apply, h1zn,
      ← Complex.ofReal_log htp.le]
    have hreal : (1 + ((t n : ℂ))⁻¹ + conj (1 - ((t n : ℂ))⁻¹ - (Real.log (t n) : ℂ))) =
        ((2 - Real.log (t n) : ℝ) : ℂ) := by
      simp only [map_sub, map_one, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    exact hreal
  have hnorm_z : ‖zseq n‖ = 1 - t n := by
    dsimp [zseq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hsph : Complex.harmonicSphericalDeriv fCounterexample (zseq n) =
      ((2 - t n) * (t n)⁻¹ ^ 2) / (1 + (2 - Real.log (t n)) ^ 2) := by
    have hfeq : fCounterexample = fun w ↦ hCounterexample w + conj (gCounterexample w) := rfl
    conv_lhs => rw [hfeq]
    rw [Complex.harmonicSphericalDeriv_add_conj hdh.differentiableAt hdg.differentiableAt,
      hdh.deriv, hdg.deriv, h1zn, ← fCounterexample_apply, hfz, norm_inv, norm_pow, norm_div,
      norm_neg, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos htp, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      Real.norm_eq_abs, sq_abs]
    field_simp [htp.ne']
    ring
  have hφz : varphiCounterexample ‖zseq n‖ = (t n) ^ (-3 / 2 : ℝ) := by
    rw [varphiCounterexample_apply, hnorm_z]
    ring_nf
  have hquot : (denom (t n))⁻¹ ≤
      Complex.harmonicSphericalDeriv fCounterexample (zseq n) / varphiCounterexample ‖zseq n‖ := by
    rw [hsph, hφz]
    dsimp [denom]
    have hpow_eq : (t n)⁻¹ ^ 2 / (t n) ^ (-3 / 2 : ℝ) = (t n ^ (1 / 2 : ℝ))⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast (t n) 2, ← Real.rpow_neg htp.le,
        ← Real.rpow_neg htp.le, ← Real.rpow_sub htp]
      norm_num
    have hmul_pow : (t n)⁻¹ ^ 2 * (t n ^ (-3 / 2 : ℝ))⁻¹ = (t n ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, hpow_eq]
    have hdiv_eq :
        ((2 - t n) * (t n)⁻¹ ^ 2) / (1 + (2 - Real.log (t n)) ^ 2) / (t n) ^ (-3 / 2 : ℝ) =
          (2 - t n) * (t n ^ (1 / 2 : ℝ) * (1 + (2 - Real.log (t n)) ^ 2))⁻¹ := by
      rw [div_div, div_eq_mul_inv, mul_inv]
      calc
        ((2 - t n) * (t n)⁻¹ ^ 2) * ((1 + (2 - Real.log (t n)) ^ 2)⁻¹ * (t n ^ (-3 / 2 : ℝ))⁻¹)
            = (2 - t n) * (((t n)⁻¹ ^ 2 * (t n ^ (-3 / 2 : ℝ))⁻¹) *
                (1 + (2 - Real.log (t n)) ^ 2)⁻¹) := by ring
        _ = (2 - t n) * ((t n ^ (1 / 2 : ℝ))⁻¹ * (1 + (2 - Real.log (t n)) ^ 2)⁻¹) := by
            rw [hmul_pow]
        _ = (2 - t n) * (t n ^ (1 / 2 : ℝ) * (1 + (2 - Real.log (t n)) ^ 2))⁻¹ := by
            rw [mul_inv]
    rw [hdiv_eq]
    have hle1 : (1 : ℝ) ≤ 2 - t n := by linarith
    have hden_pos : 0 < t n ^ (1 / 2 : ℝ) * (1 + (2 - Real.log (t n)) ^ 2) :=
      mul_pos (Real.rpow_pos_of_pos htp _) (by positivity)
    exact le_mul_of_one_le_left (inv_nonneg.mpr hden_pos.le) hle1
  have hle_M : Complex.harmonicSphericalDeriv fCounterexample (zseq n) /
      varphiCounterexample ‖zseq n‖ ≤ M :=
    (div_le_iff₀ (hφ_pos ‖zseq n‖ ⟨norm_nonneg _, mem_unitDisc_iff.mp (hz_mem n)⟩)).mpr hMn
  linarith

/-! ### Disproof of Theorem 1.3 -/

private lemma one_sub_mem_slitPlane_on_ball {z₀ w : ℂ} {c₀ : ℝ} (hz₀ : z₀ ∈ unitDisc)
    (hc₀ : 0 < c₀) (hz_dist : c₀ ≤ ‖1 - z₀‖) (hw : w ∈ Metric.closedBall z₀ (c₀ / 2)) :
    1 - w ∈ Complex.slitPlane ∧ c₀ / 2 ≤ ‖1 - w‖ := by
  have hw_dist : ‖w - z₀‖ ≤ c₀ / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hnorm_ge : c₀ / 2 ≤ ‖1 - w‖ := by
    have htri : ‖1 - z₀‖ ≤ ‖1 - w‖ + ‖w - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (1 - w) (w - z₀)
    linarith
  refine ⟨?_, hnorm_ge⟩
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  have hre : 1 ≤ w.re := by
    have := (Complex.le_def.mp hle).1
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have him : w.im = 0 := by
    have := (Complex.le_def.mp hle).2
    simp only [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
    linarith
  have hz₀_re : z₀.re < 1 := (Complex.re_le_norm z₀).trans_lt (mem_unitDisc_iff.mp hz₀)
  have hsq : ‖1 - z₀‖ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, him, zero_sub]
    nlinarith
  have hge_c₀ : c₀ ≤ ‖w - z₀‖ := by
    have hnorm_le : ‖1 - z₀‖ ≤ ‖w - z₀‖ :=
      le_of_sq_le_sq hsq (norm_nonneg _)
    exact hz_dist.trans hnorm_le
  linarith

/-- Strong rescaling obstruction: for `(varphiCounterexample, fCounterexample)`, any sequence
`zseq` in `unitDisc` and `ρ > 0` with `ρ → 0` whose rescaled maps converge pointwise to `g`
forces `g` to be constant. -/
theorem rescaled_limit_const_fCounterexample {zseq : ℕ → ℂ} {ρ : ℕ → ℝ} {g : ℂ → ℂ}
    (hz : ∀ n, zseq n ∈ unitDisc) (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_lim : Filter.Tendsto ρ Filter.atTop (𝓝 0))
    (hconv : ∀ ζ : ℂ, Filter.Tendsto
      (fun n ↦ fCounterexample (zseq n + (ρ n : ℂ) * ζ / (varphiCounterexample ‖zseq n‖ : ℂ)))
      Filter.atTop (𝓝 (g ζ))) :
    ∀ ζ : ℂ, g ζ = g 0 := by
  have hconv0 : Filter.Tendsto (fun n ↦ fCounterexample (zseq n)) Filter.atTop (𝓝 (g 0)) := by
    simpa using hconv 0
  let M : ℝ := ‖g 0‖ + 1
  have hev_bd : ∀ᶠ n in Filter.atTop, ‖fCounterexample (zseq n)‖ ≤ M := by
    have h1 : ∀ᶠ n in Filter.atTop, ‖fCounterexample (zseq n) - g 0‖ < 1 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hconv0).eventually (gt_mem_nhds one_pos)
    refine h1.mono fun n hn ↦ ?_
    have htri := norm_le_norm_sub_add (fCounterexample (zseq n)) (g 0)
    linarith
  let c₀ : ℝ := Real.exp (2 - M)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hev_c₀ : ∀ᶠ n in Filter.atTop, c₀ ≤ ‖1 - zseq n‖ := by
    refine hev_bd.mono fun n hn ↦ ?_
    have hre : (fCounterexample (zseq n)).re ≤ M :=
      (Complex.re_le_norm _).trans hn
    rw [re_fCounterexample] at hre
    have hlog : 2 - M ≤ Real.log ‖1 - zseq n‖ := by linarith
    have h1zn_pos : 0 < ‖1 - zseq n‖ :=
      norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_unitDisc (hz n)))
    calc
      c₀ = Real.exp (2 - M) := rfl
      _ ≤ Real.exp (Real.log ‖1 - zseq n‖) := Real.exp_le_exp.mpr hlog
      _ = ‖1 - zseq n‖ := Real.exp_log h1zn_pos
  intro ζ
  let δ : ℕ → ℂ := fun n ↦ (ρ n : ℂ) * ζ / (varphiCounterexample ‖zseq n‖ : ℂ)
  have hδ_le : ∀ n, ‖δ n‖ ≤ ρ n * ‖ζ‖ := fun n ↦ by
    dsimp [δ]
    have hφ_ge : 1 ≤ varphiCounterexample ‖zseq n‖ :=
      one_le_varphiCounterexample (norm_nonneg _) (mem_unitDisc_iff.mp (hz n))
    have hφ_pos : 0 < varphiCounterexample ‖zseq n‖ := by linarith
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hρ_pos n),
      Real.norm_eq_abs, abs_of_pos hφ_pos]
    exact div_le_self (mul_nonneg (hρ_pos n).le (norm_nonneg ζ)) hφ_ge
  have hδ_lim : Filter.Tendsto (fun n ↦ ‖δ n‖) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hρ_lim.mul_const ‖ζ‖) (fun n ↦ norm_nonneg _) hδ_le
  have hev_δ : ∀ᶠ n in Filter.atTop, ‖δ n‖ ≤ c₀ / 2 :=
    hδ_lim.eventually (ge_mem_nhds (half_pos hc₀_pos))
  let L : ℝ := 8 / c₀ ^ 2 + 2 / c₀
  have hdiff_le : ∀ᶠ n in Filter.atTop,
      ‖fCounterexample (zseq n + δ n) - fCounterexample (zseq n)‖ ≤ L * ‖δ n‖ := by
    filter_upwards [hev_c₀, hev_δ] with n hnc₀ hnδ
    let B : Set ℂ := Metric.closedBall (zseq n) (c₀ / 2)
    have hB_conv : Convex ℝ B := convex_closedBall _ _
    have hz_B : zseq n ∈ B := Metric.mem_closedBall_self (half_pos hc₀_pos).le
    have hzw_B : zseq n + δ n ∈ B := by
      simpa [B, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hnδ
    have hh_diff : ∀ w ∈ B, DifferentiableAt ℂ hCounterexample w := fun w hw ↦
      (hasDerivAt_hCounterexample (Complex.slitPlane_ne_zero
        (one_sub_mem_slitPlane_on_ball (hz n) hc₀_pos hnc₀ hw).1)).differentiableAt
    have hg_diff : ∀ w ∈ B, DifferentiableAt ℂ gCounterexample w := fun w hw ↦
      (hasDerivAt_gCounterexample
        (one_sub_mem_slitPlane_on_ball (hz n) hc₀_pos hnc₀ hw).1).differentiableAt
    have hh_bd : ∀ w ∈ B, ‖deriv hCounterexample w‖ ≤ 4 / c₀ ^ 2 := fun w hw ↦ by
      obtain ⟨hslit, hnorm⟩ := one_sub_mem_slitPlane_on_ball (hz n) hc₀_pos hnc₀ hw
      have hd := hasDerivAt_hCounterexample (Complex.slitPlane_ne_zero hslit)
      rw [hd.deriv, norm_inv, norm_pow, inv_eq_one_div]
      have hsq_pos : 0 < (c₀ / 2) ^ 2 := by positivity
      have hle_sq : (c₀ / 2) ^ 2 ≤ ‖1 - w‖ ^ 2 := by nlinarith
      calc
        1 / ‖1 - w‖ ^ 2 ≤ 1 / (c₀ / 2) ^ 2 := one_div_le_one_div_of_le hsq_pos hle_sq
        _ = 4 / c₀ ^ 2 := by ring
    have hg_bd : ∀ w ∈ B, ‖deriv gCounterexample w‖ ≤ 4 / c₀ ^ 2 + 2 / c₀ := fun w hw ↦ by
      obtain ⟨hslit, hnorm⟩ := one_sub_mem_slitPlane_on_ball (hz n) hc₀_pos hnc₀ hw
      have hd := hasDerivAt_gCounterexample hslit
      rw [hd.deriv]
      have h1w_eq : -w / (1 - w) ^ 2 = -((1 - w) ^ 2)⁻¹ + (1 - w)⁻¹ := by
        have hne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hslit
        field_simp [hne]
        ring
      have htri : ‖-w / (1 - w) ^ 2‖ ≤ ‖((1 - w) ^ 2)⁻¹‖ + ‖(1 - w)⁻¹‖ := by
        rw [h1w_eq]
        simpa only [norm_neg] using norm_add_le (-((1 - w) ^ 2)⁻¹) (1 - w)⁻¹
      have hsq_pos : 0 < (c₀ / 2) ^ 2 := by positivity
      have hle_sq : (c₀ / 2) ^ 2 ≤ ‖1 - w‖ ^ 2 := by nlinarith
      have h1 : ‖((1 - w) ^ 2)⁻¹‖ ≤ 4 / c₀ ^ 2 := by
        rw [norm_inv, norm_pow, inv_eq_one_div]
        calc
          1 / ‖1 - w‖ ^ 2 ≤ 1 / (c₀ / 2) ^ 2 := one_div_le_one_div_of_le hsq_pos hle_sq
          _ = 4 / c₀ ^ 2 := by ring
      have h2 : ‖(1 - w)⁻¹‖ ≤ 2 / c₀ := by
        rw [norm_inv, inv_eq_one_div]
        calc
          1 / ‖1 - w‖ ≤ 1 / (c₀ / 2) := one_div_le_one_div_of_le (half_pos hc₀_pos) hnorm
          _ = 2 / c₀ := by ring
      linarith
    have hh_lip := hB_conv.norm_image_sub_le_of_norm_deriv_le hh_diff hh_bd hz_B hzw_B
    have hg_lip := hB_conv.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bd hz_B hzw_B
    simp only [add_sub_cancel_left] at hh_lip hg_lip
    have hf_sub : fCounterexample (zseq n + δ n) - fCounterexample (zseq n) =
        (hCounterexample (zseq n + δ n) - hCounterexample (zseq n)) +
          conj (gCounterexample (zseq n + δ n) - gCounterexample (zseq n)) := by
      simp only [fCounterexample_apply, map_sub]
      ring
    calc
      ‖fCounterexample (zseq n + δ n) - fCounterexample (zseq n)‖
          ≤ ‖hCounterexample (zseq n + δ n) - hCounterexample (zseq n)‖ +
            ‖conj (gCounterexample (zseq n + δ n) - gCounterexample (zseq n))‖ := by
          rw [hf_sub]; exact norm_add_le _ _
      _ = ‖hCounterexample (zseq n + δ n) - hCounterexample (zseq n)‖ +
            ‖gCounterexample (zseq n + δ n) - gCounterexample (zseq n)‖ := by
          rw [Complex.norm_conj]
      _ ≤ (4 / c₀ ^ 2) * ‖δ n‖ + (4 / c₀ ^ 2 + 2 / c₀) * ‖δ n‖ := add_le_add hh_lip hg_lip
      _ = L * ‖δ n‖ := by dsimp [L]; ring
  have hdiff_lim : Filter.Tendsto
      (fun n ↦ fCounterexample (zseq n + δ n) - fCounterexample (zseq n)) Filter.atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hδ_lim :
        Filter.Tendsto (fun n ↦ L * ‖δ n‖) Filter.atTop (𝓝 0))
      (Eventually.of_forall fun n ↦ norm_nonneg _) hdiff_le
  have hdiff_lim' : Filter.Tendsto
      (fun n ↦ fCounterexample (zseq n + δ n) - fCounterexample (zseq n))
      Filter.atTop (𝓝 (g ζ - g 0)) :=
    (hconv ζ).sub hconv0
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim' hdiff_lim)

/-- Counterexample showing there exist a smoothly increasing `φ : ℝ → ℝ` and a non-constant
harmonic mapping `f : ℂ → ℂ` on `unitDisc` (in fact sense-preserving via
`isSensePreservingOn_fCounterexample`) that is not `φ`-normal yet admits no rescaling sequence
`z ↦ f (zseq n + (ρ n : ℂ) * z / (φ ‖zseq n‖ : ℂ))` with `zseq n ∈ unitDisc`, `ρ n > 0`, and
`ρ n → 0` converging locally uniformly on `ℂ` to a non-constant harmonic mapping. -/
theorem not_theorem_1_3 :
    ¬ ∀ (φ : ℝ → ℝ) (f : ℂ → ℂ),
        IsSmoothlyIncreasing φ →
        HarmonicOnNhd f unitDisc →
        (∃ z w : ℂ, z ∈ unitDisc ∧ w ∈ unitDisc ∧ f z ≠ f w) →
        (IsPhiNormalHarmonicMapping φ f ↔
          ¬ ∃ (zseq : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → ℂ),
              (∀ n, zseq n ∈ unitDisc) ∧
              (∀ n, 0 < ρ n) ∧
              Filter.Tendsto ρ Filter.atTop (𝓝 0) ∧
              HarmonicOnNhd g Set.univ ∧
              (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
              TendstoLocallyUniformly
                (fun n ζ ↦ f (zseq n + (ρ n : ℂ) * ζ / (φ ‖zseq n‖ : ℂ))) g Filter.atTop) := by
  intro hthm
  have hnc : ∃ z w : ℂ, z ∈ unitDisc ∧ w ∈ unitDisc ∧ fCounterexample z ≠ fCounterexample w := by
    refine ⟨0, ((1 / 2 : ℝ) : ℂ), zero_mem_unitDisc, ?_, fun heq ↦ ?_⟩
    · rw [mem_unitDisc_iff, Complex.norm_real]
      norm_num
    · have hre := congrArg Complex.re heq
      rw [re_fCounterexample, re_fCounterexample] at hre
      have h10 : ‖(1 : ℂ) - 0‖ = 1 := by simp
      have h12 : ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
        have hsub : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
        rw [hsub, Complex.norm_real]
        norm_num
      rw [h10, h12, Real.log_one] at hre
      have hlog : Real.log (1 / 2 : ℝ) = 0 := by linarith
      have hneg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
  have hiff := hthm varphiCounterexample fCounterexample
    isSmoothlyIncreasing_varphiCounterexample harmonicOnNhd_fCounterexample hnc
  apply not_isPhiNormalHarmonicMapping_fCounterexample
  refine hiff.mpr ?_
  rintro ⟨zseq, ρ, g, hz, hρ_pos, hρ_lim, _, ⟨ζ₁, ζ₂, hne⟩, hloc⟩
  have hpt : ∀ ζ : ℂ, Filter.Tendsto
      (fun n ↦ fCounterexample (zseq n + (ρ n : ℂ) * ζ / (varphiCounterexample ‖zseq n‖ : ℂ)))
      Filter.atTop (𝓝 (g ζ)) := fun ζ ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hu : {p : ℂ × ℂ | dist p.1 p.2 < ε} ∈ uniformity ℂ :=
      Metric.mem_uniformity_dist.mpr ⟨ε, hε, by intro a b hab; exact hab⟩
    obtain ⟨t, ht, hfn⟩ := hloc _ hu ζ
    exact hfn.mono fun n hn ↦ by
      simpa only [Set.mem_ofPred_eq, dist_comm] using hn ζ (mem_of_mem_nhds ht)
  have hconst := rescaled_limit_const_fCounterexample hz hρ_pos hρ_lim hpt
  exact hne ((hconst ζ₁).trans (hconst ζ₂).symm)

/-! ### Disproofs of Theorem 1.5 and Theorem 1.6 (`T: four point`) -/

/-- Counterexample showing there exist a smoothly increasing `φ`, a sense-preserving harmonic
mapping `f` on `unitDisc`, and a five-element set `E : Set ℂ` on whose preimage `f^#(z) / φ(|z|)`
is bounded, yet `f` is not `φ`-normal. -/
theorem not_theorem_1_5 :
    ¬ ∀ (φ : ℝ → ℝ) (f : ℂ → ℂ) (E : Set ℂ),
        IsSmoothlyIncreasing φ →
        HarmonicOnNhd f unitDisc →
        Complex.IsSensePreservingOn f unitDisc →
        E.Finite →
        E.ncard = 5 →
        (∃ M : ℝ, ∀ z ∈ unitDisc, f z ∈ E →
          Complex.harmonicSphericalDeriv f z / φ ‖z‖ ≤ M) →
        IsPhiNormalHarmonicMapping φ f := by
  intro hthm
  let E : Set ℂ := {(0 : ℂ), -1, -2, -3, -4}
  have hE_fin : E.Finite := by simp [E]
  have hE_card : E.ncard = 5 := by
    dsimp [E]
    rw [Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_singleton]
  have hbd : ∃ M : ℝ, ∀ z ∈ unitDisc, fCounterexample z ∈ E →
      Complex.harmonicSphericalDeriv fCounterexample z / varphiCounterexample ‖z‖ ≤ M := by
    refine ⟨0, fun z hz hzE ↦ ?_⟩
    exfalso
    have hgt : 1 < (fCounterexample z).re := one_lt_re_fCounterexample hz
    rcases hzE with h | h | h | h | h <;> rw [h] at hgt <;> norm_num at hgt
  exact not_isPhiNormalHarmonicMapping_fCounterexample
    (hthm varphiCounterexample fCounterexample E
      isSmoothlyIncreasing_varphiCounterexample
      harmonicOnNhd_fCounterexample
      isSensePreservingOn_fCounterexample
      hE_fin hE_card hbd)

/-- No function `φ : ℝ → ℝ` satisfies `IsSmoothlyIncreasingOnIcc φ`, since monotonicity on `[0, 1]`
forces `φ(r)(1 - r) ≤ φ(1)` for `r ∈ [0, 1)`, contradicting `φ(r)(1 - r) → ∞` as `r → 1⁻`. -/
theorem not_exists_smoothlyIncreasingOnIcc :
    ¬ ∃ φ : ℝ → ℝ, IsSmoothlyIncreasingOnIcc φ := by
  rintro ⟨φ, hφ⟩
  rw [isSmoothlyIncreasingOnIcc_iff] at hφ
  obtain ⟨hφ_pos, hφ_mono, hφ_lim, _⟩ := hφ
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have hev_le : ∀ᶠ r in 𝓝[<] (1 : ℝ), φ r * (1 - r) ≤ φ 1 := by
    refine Filter.eventually_of_mem hIoo fun r hr ↦ ?_
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hφ_le : φ r ≤ φ 1 := hφ_mono hr_mem h1_mem hr.2.le
    have h1r_le : 1 - r ≤ 1 := by linarith [hr.1]
    have hφr_pos : 0 < φ r := hφ_pos r hr_mem
    nlinarith
  obtain ⟨r, hgt, hle⟩ := (hφ_lim.eventually (eventually_gt_atTop (φ 1)) |>.and hev_le).exists
  linarith

/-- Counterexample on `[0, 1)`: there exist a smoothly increasing `φ : ℝ → ℝ`, a sense-preserving
harmonic mapping `f = h + conj g` on `unitDisc` with `g 0 = 0`, and a four-element set `E : Set ℂ`
on whose preimage both the first-order and second-order spherical bounds hold, yet `f` is not
`φ`-normal. -/
theorem not_theorem_1_6_on_Ico :
    ¬ ∀ (φ : ℝ → ℝ) (f h g : ℂ → ℂ) (E : Set ℂ),
        IsSmoothlyIncreasing φ →
        AnalyticOnNhd ℂ h unitDisc →
        AnalyticOnNhd ℂ g unitDisc →
        g 0 = 0 →
        (∀ z ∈ unitDisc, f z = h z + conj (g z)) →
        Complex.IsSensePreservingOn f unitDisc →
        E.Finite →
        E.ncard = 4 →
        (∃ M₁ : ℝ, ∀ z ∈ unitDisc, f z ∈ E →
          ((‖deriv h z‖ + ‖deriv g z‖) / (1 + ‖f z‖ ^ 2)) / φ ‖z‖ ≤ M₁) →
        (∃ M₂ : ℝ, ∀ z ∈ unitDisc, f z ∈ E →
          (‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖) /
            (1 + (‖deriv h z‖ + ‖deriv g z‖) ^ 2) ≤ M₂) →
        IsPhiNormalHarmonicMapping φ f := by
  intro hthm
  let E : Set ℂ := {(0 : ℂ), -1, -2, -3}
  have hE_fin : E.Finite := by simp [E]
  have hE_card : E.ncard = 4 := by
    dsimp [E]
    rw [Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_insert_of_notMem (by norm_num) (by simp),
      Set.ncard_singleton]
  have hh_an : AnalyticOnNhd ℂ hCounterexample unitDisc := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_unitDisc hz)
    exact (analyticAt_const (v := (1 : ℂ))).add ((analyticAt_const.sub analyticAt_id).inv hne)
  have hg_an : AnalyticOnNhd ℂ gCounterexample unitDisc := fun z hz ↦ by
    have hslit := one_sub_mem_slitPlane_of_mem_unitDisc hz
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
    exact ((analyticAt_const (v := (1 : ℂ))).sub
      ((analyticAt_const.sub analyticAt_id).inv hne)).sub
      ((analyticAt_const.sub analyticAt_id).clog hslit)
  have hbd1 : ∃ M₁ : ℝ, ∀ z ∈ unitDisc, fCounterexample z ∈ E →
      ((‖deriv hCounterexample z‖ + ‖deriv gCounterexample z‖) / (1 + ‖fCounterexample z‖ ^ 2)) /
        varphiCounterexample ‖z‖ ≤ M₁ := by
    refine ⟨0, fun z hz hzE ↦ ?_⟩
    exfalso
    have hgt : 1 < (fCounterexample z).re := one_lt_re_fCounterexample hz
    rcases hzE with h | h | h | h <;> rw [h] at hgt <;> norm_num at hgt
  have hbd2 : ∃ M₂ : ℝ, ∀ z ∈ unitDisc, fCounterexample z ∈ E →
      (‖deriv (deriv hCounterexample) z‖ + ‖deriv (deriv gCounterexample) z‖) /
        (1 + (‖deriv hCounterexample z‖ + ‖deriv gCounterexample z‖) ^ 2) ≤ M₂ := by
    refine ⟨0, fun z hz hzE ↦ ?_⟩
    exfalso
    have hgt : 1 < (fCounterexample z).re := one_lt_re_fCounterexample hz
    rcases hzE with h | h | h | h <;> rw [h] at hgt <;> norm_num at hgt
  exact not_isPhiNormalHarmonicMapping_fCounterexample
    (hthm varphiCounterexample fCounterexample hCounterexample gCounterexample E
      isSmoothlyIncreasing_varphiCounterexample
      hh_an hg_an gCounterexample_zero (fun _ _ ↦ rfl)
      isSensePreservingOn_fCounterexample hE_fin hE_card hbd1 hbd2)

end Papers.arxiv_2408_05809
