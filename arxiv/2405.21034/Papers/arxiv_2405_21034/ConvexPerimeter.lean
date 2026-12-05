module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.CauchyCrofton

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Path.Variation

/-!
# Cauchy Support-Function Perimeter Bound for Compact Convex Planar Sets

This module establishes the planar Cauchy perimeter inequality for compact convex sets inside a
closed disk `closedBall s r`: any compact convex set `K ⊆ closedBall s r` admits a continuous
closed boundary tour in `K` covering `frontier K` of length at most `2 * π * r` when anchored on
`frontier K`, and at most `2 * r + 2 * π * r` when anchored at an arbitrary point `p ∈ K`.

## Main results
* `exists_convex_boundary_tour_le`: Cauchy perimeter bound (`≤ 2 π r` from a boundary anchor,
  `≤ 2 r + 2 π r` from any anchor) for a boundary tour of any compact convex subset of
  `closedBall s r`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ENNReal Real unitInterval

public section

private lemma exists_convex_boundary_tour_of_interior {K : Set ℂ} {s c p : ℂ} {r : ℝ}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKball : K ⊆ closedBall s r) (hr : 0 ≤ r)
    (hc : c ∈ interior K) (hp : p ∈ frontier K) :
    ∃ γ : Path (⟨p, hKcomp.isClosed.closure_eq ▸ hp.1⟩ : K)
      ⟨p, hKcomp.isClosed.closure_eq ▸ hp.1⟩,
      frontier K ⊆ range (fun t ↦ (γ t : ℂ)) ∧
      eVariationOn γ univ ≤ ENNReal.ofReal (2 * π * r) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hcK : c ∈ K := interior_subset hc
  have hpK : p ∈ K := hKcomp.isClosed.closure_eq ▸ hp.1
  let S : ℝ → Set ℝ := fun θ ↦ { t : ℝ | 0 ≤ t ∧ c + t • unitVec θ ∈ K }
  have hS_ne : ∀ θ, (S θ).Nonempty := fun θ ↦ ⟨0, le_rfl, by simpa using hcK⟩
  have hS_bdd : ∀ θ, BddAbove (S θ) := fun θ ↦ ⟨2 * r, fun t ⟨ht0, htK⟩ ↦ by
    have h1 : dist (c + t • unitVec θ) c ≤ 2 * r := by
      calc dist (c + t • unitVec θ) c
          ≤ dist (c + t • unitVec θ) s + dist s c := dist_triangle _ _ _
        _ = dist (c + t • unitVec θ) s + dist c s := by rw [dist_comm s c]
        _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp (hKball htK))
            (Metric.mem_closedBall.mp (hKball hcK))
        _ = 2 * r := by ring
    have h2 : dist (c + t • unitVec θ) c = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
        norm_unitVec, mul_one]
    linarith⟩
  have hS_closed : ∀ θ, IsClosed (S θ) := fun θ ↦
    isClosed_Ici.inter (hKcomp.isClosed.preimage (by fun_prop))
  let ρ : ℝ → ℝ := fun θ ↦ sSup (S θ)
  have hρ_mem : ∀ θ, 0 ≤ ρ θ ∧ c + ρ θ • unitVec θ ∈ K :=
    fun θ ↦ (hS_closed θ).csSup_mem (hS_ne θ) (hS_bdd θ)
  have hρ_ge : ∀ θ, ε / 2 ≤ ρ θ := fun θ ↦ by
    refine le_csSup (hS_bdd θ) ⟨by linarith, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), norm_unitVec, mul_one]
    exact half_lt_self hε
  have hρ_le : ∀ θ, ρ θ ≤ 2 * r := fun θ ↦ csSup_le (hS_ne θ) fun t ht ↦ by
    have h1 : dist (c + t • unitVec θ) c ≤ 2 * r := by
      calc dist (c + t • unitVec θ) c
          ≤ dist (c + t • unitVec θ) s + dist c s := by
            rw [dist_comm c s]; exact dist_triangle _ _ _
        _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp (hKball ht.2))
            (Metric.mem_closedBall.mp (hKball hcK))
        _ = 2 * r := by ring
    have h2 : dist (c + t • unitVec θ) c = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        norm_unitVec, mul_one]
    linarith
  have hρ_per : Function.Periodic ρ (2 * π) := fun θ ↦ by
    dsimp only [ρ, S]; rw [unitVec_periodic θ]
  have hray_frontier : ∀ θ, c + ρ θ • unitVec θ ∈ frontier K := by
    intro θ
    refine ⟨subset_closure (hρ_mem θ).2, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hdball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmem : c + (ρ θ + δ / 2) • unitVec θ ∈ K := by
      refine hdball ?_
      rw [Metric.mem_ball, dist_eq_norm, show c + (ρ θ + δ / 2) • unitVec θ - (c +
        ρ θ • unitVec θ) =
        (δ / 2) • unitVec θ by rw [add_smul]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ), norm_unitVec, mul_one]
      exact half_lt_self hδ
    have hle : ρ θ + δ / 2 ≤ ρ θ := le_csSup (hS_bdd θ) ⟨by linarith [(hρ_mem θ).1], hmem⟩
    linarith
  have hmem_frontier_eq : ∀ z ∈ frontier K, z ≠ c ∧
      z = c + ρ (z - c).arg • unitVec (z - c).arg := by
    intro z hz
    have hzK : z ∈ K := hKcomp.isClosed.closure_eq ▸ hz.1
    have hzc : z ≠ c := fun h ↦ hz.2 (h ▸ hc)
    have hzn : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    have hz_eq : z = c + ‖z - c‖ • unitVec (z - c).arg := by
      have hre : (z - c).re = ‖z - c‖ * Real.cos (z - c).arg := by
        have := Complex.cos_arg (sub_ne_zero.mpr hzc)
        field_simp [hzn.ne'] at this ⊢; linarith
      have him : (z - c).im = ‖z - c‖ * Real.sin (z - c).arg := by
        have := Complex.sin_arg (z - c)
        field_simp [hzn.ne'] at this ⊢; linarith
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
        rw [← hre, Complex.sub_re]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
        rw [← him, Complex.sub_im]; ring
    have hle : ‖z - c‖ ≤ ρ (z - c).arg :=
      le_csSup (hS_bdd _) ⟨hzn.le, hz_eq ▸ hzK⟩
    have hge : ρ (z - c).arg ≤ ‖z - c‖ := by
      by_contra hlt; push Not at hlt
      let θz := (z - c).arg
      let lam : ℝ := ‖z - c‖ / ρ θz
      have hlam0 : 0 < lam := div_pos hzn (by linarith)
      have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr hlt
      have hball_z : ball z ((1 - lam) * ε) ⊆ K := by
        intro w hw
        let q : ℂ := c + (1 - lam)⁻¹ • (w - z)
        have hq_ball : q ∈ ball c ε := by
          rw [Metric.mem_ball, dist_eq_norm, show q - c = (1 - lam)⁻¹ • (w - z) by
            dsimp only [q]; abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (sub_pos.mpr hlam1)), ← dist_eq_norm]
          have hw' : dist w z < (1 - lam) * ε := Metric.mem_ball.mp hw
          rw [inv_mul_lt_iff₀ (sub_pos.mpr hlam1)]; exact hw'
        have hw_comb : w = (1 - lam) • q + lam • (c + ρ θz • unitVec θz) := by
          have h1ml : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
          have hlamρ : lam * ρ θz = ‖z - c‖ := div_mul_cancel₀ _ (by linarith)
          have hzc_eq : z - c = ‖z - c‖ • unitVec θz := by
            have := congrArg (· - c) hz_eq
            simpa [θz] using this
          calc w = z + (w - z) := by abel
            _ = (c + (z - c)) + (1 - lam) • ((1 - lam)⁻¹ • (w - z)) := by
                rw [smul_smul, mul_inv_cancel₀ h1ml, one_smul]; abel
            _ = (1 - lam) • q + lam • (c + ρ θz • unitVec θz) := by
                dsimp only [q]; rw [hzc_eq, ← hlamρ]
                apply Complex.ext <;>
                  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                    add_zero] <;> ring
        rw [hw_comb]
        exact hKconv (hball hq_ball) (hρ_mem θz).2 (sub_nonneg.mpr hlam1.le) hlam0.le (by ring)
      exact hz.2 (mem_interior_iff_mem_nhds.mpr
        (Metric.mem_nhds_iff.mpr ⟨(1 - lam) * ε, mul_pos (sub_pos.mpr hlam1) hε, hball_z⟩))
    exact ⟨hzc, by rw [← le_antisymm hle hge]; exact hz_eq⟩
  have hρ_cont : Continuous ρ := by
    rw [continuous_iff_continuousAt]
    intro θ
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have hρ_pos : 0 < ρ θ := lt_of_lt_of_le (half_pos hε) (hρ_ge θ)
    have hstep : ∀ a b : ℝ,
        ‖unitVec b - unitVec a‖ < ε / (4 * (2 * r + 1)) →
        ρ a - (2 * r + 1) * (4 / ε) * ‖unitVec b - unitVec a‖ * (2 * r + 1) ≤ ρ b := by
      intro a b hdiff
      let d := ‖unitVec b - unitVec a‖
      by_cases hd0 : d = 0
      · have heq : unitVec b = unitVec a := sub_eq_zero.mp (norm_eq_zero.mp hd0)
        have hρeq : ρ b = ρ a := by dsimp only [ρ, S]; rw [heq]
        rw [hρeq]; simp [d, hd0]
      · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        let t : ℝ := (2 * r + 1) * d / (ε / 2)
        have ht_pos : 0 < t := by positivity
        have ht_lt1 : t < 1 := by
          dsimp only [t]; rw [div_lt_one (half_pos hε)]
          have h1 : d < ε / (4 * (2 * r + 1)) := hdiff
          rw [lt_div_iff₀ (by positivity)] at h1; linarith
        let q : ℂ := c + ((1 - t) * ρ a / t) • (unitVec b - unitVec a)
        have hqK : q ∈ K := by
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, show q - c =
            ((1 - t) * ρ a / t) • (unitVec b - unitVec a) by
            dsimp only [q]; abel, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ht_lt1.le)
              (hρ_mem a).1) ht_pos.le)]
          have hρa_le : ρ a ≤ 2 * r := hρ_le a
          have h1 : (1 - t) * ρ a / t * d ≤ (2 * r + 1) / t * d := by
            have hnum : (1 - t) * ρ a ≤ 2 * r + 1 := by nlinarith [(hρ_mem a).1]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum ht_pos.le) hd_pos.le
          have h2 : (2 * r + 1) / t * d = ε / 2 := by
            dsimp only [t]; field_simp [hd_pos.ne', (half_pos hε).ne']
          linarith [half_lt_self hε]
        have hcombK : c + ((1 - t) * ρ a) • unitVec b ∈ K := by
          have heq : c + ((1 - t) * ρ a) • unitVec b =
              (1 - t) • (c + ρ a • unitVec a) + t • q := by
            dsimp only [q]
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
              field_simp [ht_pos.ne'] <;> ring
          rw [heq]
          exact hKconv (hρ_mem a).2 hqK (sub_nonneg.mpr ht_lt1.le) ht_pos.le (by ring)
        have hle : (1 - t) * ρ a ≤ ρ b :=
          le_csSup (hS_bdd b) ⟨mul_nonneg (sub_nonneg.mpr ht_lt1.le) (hρ_mem a).1, hcombK⟩
        have htρ : t * ρ a ≤ (2 * r + 1) * (4 / ε) * d * (2 * r + 1) := by
          have hρa_le : ρ a ≤ 2 * r + 1 := by linarith [hρ_le a]
          have hteq : t = (2 * r + 1) * (2 / ε) * d := by dsimp only [t]; field_simp
          rw [hteq]
          have : (2 * r + 1) * (2 / ε) * d ≤ (2 * r + 1) * (4 / ε) * d := by
            have h24 : 2 / ε ≤ 4 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
            have hnn : 0 ≤ (2 * r + 1) * d := by positivity
            nlinarith
          nlinarith [hρa_le, (hρ_mem a).1]
        linarith
    let C : ℝ := (2 * r + 1) * (4 / ε) * (2 * r + 1) + 1
    have hC_pos : 0 < C := by positivity
    let η : ℝ := min (ε / (4 * (2 * r + 1))) (δ / (2 * C))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨μ, hμ_pos, hμ⟩ := Metric.continuousAt_iff.mp
      (continuous_unitVec.continuousAt (x := θ)) η hη_pos
    refine ⟨μ, hμ_pos, fun φ hφ ↦ ?_⟩
    have hdist : ‖unitVec φ - unitVec θ‖ < η := by
      simpa [dist_eq_norm] using hμ hφ
    have hdist' : ‖unitVec θ - unitVec φ‖ < η := by rwa [norm_sub_rev]
    have h1 := hstep θ φ (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hstep φ θ (lt_of_lt_of_le hdist' (min_le_left _ _))
    have hbound : (2 * r + 1) * (4 / ε) * ‖unitVec φ - unitVec θ‖ * (2 * r + 1) < δ := by
      have hle : η ≤ δ / (2 * C) := min_le_right _ _
      have hnorm_lt : ‖unitVec φ - unitVec θ‖ < δ / (2 * C) := lt_of_lt_of_le hdist hle
      have hmul : (2 * r + 1) * (4 / ε) * ‖unitVec φ - unitVec θ‖ * (2 * r + 1) ≤
          C * ‖unitVec φ - unitVec θ‖ := by
        dsimp only [C]; nlinarith [norm_nonneg (unitVec φ - unitVec θ)]
      have hC_lt : C * ‖unitVec φ - unitVec θ‖ < C * (δ / (2 * C)) :=
        mul_lt_mul_of_pos_left hnorm_lt hC_pos
      have hC_eq : C * (δ / (2 * C)) = δ / 2 := by field_simp [hC_pos.ne']
      linarith
    rw [Real.dist_eq, abs_lt]
    rw [norm_sub_rev] at h2
    exact ⟨by linarith, by linarith⟩
  let θ₀ : ℝ := (p - c).arg
  let β : ℝ → ℂ := fun θ ↦ c + ρ θ • unitVec θ
  have hβ_mem : ∀ θ, β θ ∈ K := fun θ ↦ (hρ_mem θ).2
  have hβ_cont : Continuous β :=
    continuous_const.add (hρ_cont.smul continuous_unitVec)
  have hβ_per : Function.Periodic β (2 * π) := fun θ ↦ by
    dsimp only [β]; rw [hρ_per θ, unitVec_periodic θ]
  have hβ_start : β θ₀ = p := (hmem_frontier_eq p hp).2.symm
  have hray_inter : ∀ {θ₁ θ₂ θ₃ : ℝ}, θ₁ < θ₂ → θ₂ < θ₃ → θ₃ - θ₁ < π →
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ tq : ℝ, 0 < tq ∧ tq ≤ ρ θ₂ ∧
        c + tq • unitVec θ₂ = lam • β θ₁ + (1 - lam) • β θ₃ := by
    intro θ₁ θ₂ θ₃ h12 h23 h13
    have hs1 : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (θ₃ - θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin (θ₃ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h13
    have hρ1 : 0 < ρ θ₁ := lt_of_lt_of_le (half_pos hε) (hρ_ge θ₁)
    have hρ3 : 0 < ρ θ₃ := lt_of_lt_of_le (half_pos hε) (hρ_ge θ₃)
    let w₁ : ℝ := ρ θ₃ * Real.sin (θ₃ - θ₂)
    let w₃ : ℝ := ρ θ₁ * Real.sin (θ₂ - θ₁)
    have hw₁ : 0 < w₁ := mul_pos hρ3 hs2
    have hw₃ : 0 < w₃ := mul_pos hρ1 hs1
    let lam : ℝ := w₁ / (w₁ + w₃)
    have hlam0 : 0 < lam := div_pos hw₁ (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let tq : ℝ := ρ θ₁ * ρ θ₃ * Real.sin (θ₃ - θ₁) / (w₁ + w₃)
    have htq_pos : 0 < tq := div_pos (mul_pos (mul_pos hρ1 hρ3) hs3) (by linarith)
    have hcomb : c + tq • unitVec θ₂ = lam • β θ₁ + (1 - lam) • β θ₃ := by
      have hden : w₁ + w₃ ≠ 0 := by linarith
      have h1mlam : 1 - lam = w₃ / (w₁ + w₃) := by dsimp only [lam]; field_simp [hden]; ring
      have hcos_id : Real.sin (θ₃ - θ₂) * Real.cos θ₁ + Real.sin (θ₂ - θ₁) * Real.cos θ₃ =
          Real.sin (θ₃ - θ₁) * Real.cos θ₂ := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
      have hsin_id : Real.sin (θ₃ - θ₂) * Real.sin θ₁ + Real.sin (θ₂ - θ₁) * Real.sin θ₃ =
          Real.sin (θ₃ - θ₁) * Real.sin θ₂ := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
      rw [h1mlam]
      dsimp only [β, tq, lam, w₁, w₃]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, unitVec_re, unitVec_im,
          zero_mul, sub_zero, add_zero] <;>
        field_simp [hden]
      · linear_combination (ρ θ₁ * ρ θ₃) * hcos_id.symm
      · linear_combination (ρ θ₁ * ρ θ₃) * hsin_id.symm
    have hqK : c + tq • unitVec θ₂ ∈ K := by
      rw [hcomb]; exact hKconv (hρ_mem θ₁).2 (hρ_mem θ₃).2 hlam0.le (sub_nonneg.mpr hlam1.le)
        (by ring)
    have htq_le : tq ≤ ρ θ₂ := le_csSup (hS_bdd θ₂) ⟨htq_pos.le, hqK⟩
    exact ⟨lam, hlam0, hlam1, tq, htq_pos, htq_le, hcomb⟩
  have hvar_β : eVariationOn β (Icc θ₀ (θ₀ + 2 * π)) ≤ ENNReal.ofReal (2 * π * r) := by
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
    have hsum_real : (∑ i ∈ Finset.range m, dist (β (u (i + 1))) (β (u i))) ≤ 2 * π * r := by
      have hcont_sum : ∀ s : Finset ℕ,
          Continuous fun φ ↦ ∑ i ∈ s, |dirProj φ (β (u (i + 1)) - β (u i))| := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a s has ih =>
          have h1 : Continuous fun φ ↦ |dirProj φ (β (u (a + 1)) - β (u a))| :=
            (continuous_dirProj _).abs
          simp only [Finset.sum_cons]
          fun_prop
      have h4eq : 4 * (∑ i ∈ Finset.range m, dist (β (u (i + 1))) (β (u i))) =
          ∫ φ in (0 : ℝ)..(2 * π),
            (∑ i ∈ Finset.range m, |dirProj φ (β (u (i + 1)) - β (u i))|) := by
        have hint_sum : ∀ s : Finset ℕ,
            (∫ φ in (0 : ℝ)..(2 * π),
              (∑ i ∈ s, |dirProj φ (β (u (i + 1)) - β (u i))|)) =
            ∑ i ∈ s, ∫ φ in (0 : ℝ)..(2 * π), |dirProj φ (β (u (i + 1)) - β (u i))| := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s has ih =>
            simp only [Finset.sum_cons]
            rw [intervalIntegral.integral_add
              (((continuous_dirProj _).abs).intervalIntegrable _ _)
              ((hcont_sum s).intervalIntegrable _ _), ih]
        rw [hint_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dist_eq_norm, integral_abs_dirProj]
      have hptwise : ∀ φ : ℝ,
          (∑ i ∈ Finset.range m, |dirProj φ (β (u (i + 1)) - β (u i))|) ≤ 4 * r := fun φ ↦
        cauchy_radial_ptwise_sum_le hKball ρ (fun θ ↦ (hρ_mem θ).1) hβ_mem hρ_per hray_inter
          hu_mono hu_mem φ
      have hint_le : (∫ φ in (0 : ℝ)..(2 * π),
            (∑ i ∈ Finset.range m, |dirProj φ (β (u (i + 1)) - β (u i))|)) ≤
          ∫ _ in (0 : ℝ)..(2 * π), (4 * r) := by
        refine intervalIntegral.integral_mono_on (by positivity)
          ((hcont_sum (Finset.range m)).intervalIntegrable _ _)
          intervalIntegrable_const (fun φ _ ↦ hptwise φ)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      linarith
    calc (∑ i ∈ Finset.range m, edist (β (u (i + 1))) (β (u i)))
        = ENNReal.ofReal (∑ i ∈ Finset.range m, dist (β (u (i + 1))) (β (u i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
          exact Finset.sum_congr rfl fun i _ ↦ edist_dist _ _
      _ ≤ ENNReal.ofReal (2 * π * r) := ENNReal.ofReal_le_ofReal hsum_real
  let γ : Path (⟨p, hpK⟩ : K) ⟨p, hpK⟩ :=
    { toFun := fun t ↦ ⟨β (θ₀ + (t : ℝ) * (2 * π)), hβ_mem _⟩
      continuous_toFun := (hβ_cont.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [hβ_start])
      target' := Subtype.ext (by simp [hβ_per θ₀, hβ_start]) }
  refine ⟨γ, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, hz_eq⟩ := hmem_frontier_eq z hz
    let θz := (z - c).arg
    let k : ℤ := Int.ceil ((θ₀ - θz) / (2 * π))
    let θ' := θz + (k : ℝ) * (2 * π)
    have h2pi : 0 < 2 * π := by positivity
    have hθ'_ge : θ₀ ≤ θ' := by
      have h1 := Int.le_ceil ((θ₀ - θz) / (2 * π))
      have h2 := (div_le_iff₀ h2pi).mp h1
      dsimp only [θ', k]; linarith
    have hθ'_le : θ' ≤ θ₀ + 2 * π := by
      have h1 := Int.ceil_lt_add_one ((θ₀ - θz) / (2 * π))
      have h2 := (lt_div_iff₀ h2pi).mp (by linarith : (k : ℝ) - 1 < (θ₀ - θz) / (2 * π))
      dsimp only [θ', k]; linarith
    let t : I := ⟨(θ' - θ₀) / (2 * π),
      ⟨div_nonneg (by linarith) h2pi.le, (div_le_one h2pi).mpr (by linarith)⟩⟩
    refine ⟨t, ?_⟩
    change β (θ₀ + (t : ℝ) * (2 * π)) = z
    have ht_eq : θ₀ + (t : ℝ) * (2 * π) = θ' := by
      dsimp only [t]; rw [div_mul_cancel₀ _ h2pi.ne']; ring
    rw [ht_eq]
    have hper_k : β θ' = β θz := hβ_per.int_mul k θz
    rw [hper_k]; exact hz_eq.symm
  · rw [TauCeti.eVariationOn_subtypeVal_comp]
    let φ : I → ℝ := fun t ↦ θ₀ + (t : ℝ) * (2 * π)
    have hφ_mono : Monotone φ := fun a b hab ↦ by
      dsimp only [φ]
      nlinarith [show (a : ℝ) ≤ (b : ℝ) from hab, Real.pi_pos]
    have hcomp : eVariationOn (β ∘ φ) univ ≤ eVariationOn β (Icc θ₀ (θ₀ + 2 * π)) :=
      eVariationOn.comp_le_of_monotoneOn β φ (hφ_mono.monotoneOn univ) fun t _ ↦
        ⟨by dsimp only [φ]; nlinarith [t.2.1, Real.pi_pos],
          by dsimp only [φ]; nlinarith [t.2.2, Real.pi_pos]⟩
    exact hcomp.trans hvar_β

private noncomputable def segPathInConvex {K : Set ℂ} (hKconv : Convex ℝ K) {x y : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) : Path (⟨x, hx⟩ : K) ⟨y, hy⟩ where
  toFun := fun t ↦ ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y,
    hKconv hx hy (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
  continuous_toFun := (by fun_prop : Continuous fun t : I ↦
    (1 - (t : ℝ)) • x + (t : ℝ) • y).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private lemma eVariationOn_segPathInConvex_le {K : Set ℂ} (hKconv : Convex ℝ K) {x y : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) :
    eVariationOn (segPathInConvex hKconv hx hy) univ ≤ edist x y := by
  have hγ_val : (Subtype.val ∘ ⇑(segPathInConvex hKconv hx hy)) =
      fun t : I ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y := rfl
  rw [TauCeti.eVariationOn_subtypeVal_comp, hγ_val, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨m, u, hu_mono, _⟩ ↦ ?_
  have htel : ∀ d : ℕ, d ≤ m →
      (∑ i ∈ Finset.range d, edist ((1 - (u (i + 1) : ℝ)) • x + (u (i + 1) : ℝ) • y)
        ((1 - (u i : ℝ)) • x + (u i : ℝ) • y)) =
      edist ((1 - (u d : ℝ)) • x + (u d : ℝ) • y) ((1 - (u 0 : ℝ)) • x + (u 0 : ℝ) • y) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; rw [Finset.sum_range_succ, ih (by omega)]
      exact edist_lineMap_add
        (hu_mono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le d))
        (hu_mono.monotoneOn (by simp; omega) (by simp; omega) (Nat.le_succ d))
  exact (htel m le_rfl).le.trans (by
    have hdiff : ((1 - (u m : ℝ)) • x + (u m : ℝ) • y) - ((1 - (u 0 : ℝ)) • x + (u 0 : ℝ) • y) =
        ((u m : ℝ) - (u 0 : ℝ)) • (y - x) := by
      simp only [Complex.real_smul]; push_cast; ring
    have hle : (u 0 : ℝ) ≤ (u m : ℝ) := hu_mono.monotoneOn (by simp) (by simp) (Nat.zero_le m)
    have hsub_le : (u m : ℝ) - (u 0 : ℝ) ≤ 1 := by linarith [(u 0).2.1, (u m).2.2]
    rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hle), ← dist_eq_norm, dist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := x) (y := y)]))

/-- Degenerate (empty-interior) compact convex boundary tour: `K` is a closed line segment of
length `≤ 2 * r`, so walking `p → a → b →
  p` covers `K ⊇ frontier K` with length `≤ 4 * r ≤ 2 π r`. -/
private lemma exists_convex_boundary_tour_of_empty_interior {K : Set ℂ} {s p : ℂ} {r : ℝ}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKball : K ⊆ closedBall s r) (hr : 0 ≤ r)
    (hno : interior K = ∅) (hp : p ∈ K) :
    ∃ γ : Path (⟨p, hp⟩ : K) ⟨p, hp⟩,
      frontier K ⊆ range (fun t ↦ (γ t : ℂ)) ∧
      eVariationOn γ univ ≤ ENNReal.ofReal (2 * π * r) := by
  obtain ⟨⟨a, b⟩, ⟨haK, hbK⟩, hmax⟩ := (hKcomp.prod hKcomp).exists_isMaxOn ⟨(p, p), hp, hp⟩
    (continuous_fst.dist continuous_snd).continuousOn
  have hK_sub_seg : K ⊆ segment ℝ a b := by
    intro z hz
    by_cases hab : a = b
    · subst hab
      have hza : dist z a = 0 := le_antisymm
        (by simpa [dist_self] using hmax (show (z, a) ∈ K ×ˢ K from ⟨hz, haK⟩)) dist_nonneg
      rw [segment_same, mem_singleton_iff]; exact dist_eq_zero.mp hza
    · have hcoll : cross2D (b - a) (z - a) = 0 := by
        by_contra hnc
        have htri_sub : convexHull ℝ ({a, b, z} : Set ℂ) ⊆ K :=
          convexHull_min (by
            intro w hw
            simp only [mem_insert_iff, mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl <;> assumption) hKconv
        let D := cross2D (b - a) (z - a)
        let βf : ℂ → ℝ := fun w ↦ cross2D (w - a) (z - a) / D
        let γf : ℂ → ℝ := fun w ↦ cross2D (b - a) (w - a) / D
        let αf : ℂ → ℝ := fun w ↦ 1 - βf w - γf w
        have hcont_β : Continuous βf := by
          have : βf = fun w ↦ ((w - a).re * (z - a).im - (w - a).im * (z - a).re) / D :=
            funext fun w ↦ by simp only [βf, cross2D_eq]
          rw [this]; fun_prop
        have hcont_γ : Continuous γf := by
          have : γf = fun w ↦ ((b - a).re * (w - a).im - (b - a).im * (w - a).re) / D :=
            funext fun w ↦ by simp only [γf, cross2D_eq]
          rw [this]; fun_prop
        let U : Set ℂ := { w | 0 < αf w } ∩ { w | 0 < βf w } ∩ { w | 0 < γf w }
        have hU_open : IsOpen U :=
          ((isOpen_lt continuous_const (continuous_const.sub hcont_β |>.sub hcont_γ)).inter
            (isOpen_lt continuous_const hcont_β)).inter (isOpen_lt continuous_const hcont_γ)
        let m : ℂ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • z
        have hma : m - a = (1 / 3 : ℝ) • (b - a) + (1 / 3 : ℝ) • (z - a) := by
          dsimp only [m]; simp only [Complex.real_smul]; push_cast; ring
        have hβm : βf m = 1 / 3 := by
          dsimp only [βf]; rw [hma]
          have : cross2D ((1 / 3 : ℝ) • (b - a) + (1 / 3 : ℝ) • (z - a)) (z - a) = (1 / 3) * D := by
            simp [D, cross2D_eq, Complex.real_smul]; ring
          rw [this, mul_div_cancel_right₀ _ hnc]
        have hγm : γf m = 1 / 3 := by
          dsimp only [γf]; rw [hma]
          have : cross2D (b - a) ((1 / 3 : ℝ) • (b - a) + (1 / 3 : ℝ) • (z - a)) = (1 / 3) * D := by
            simp [D, cross2D_eq, Complex.real_smul]; ring
          rw [this, mul_div_cancel_right₀ _ hnc]
        have hm_U : m ∈ U := ⟨⟨by change 0 < 1 - βf m - γf m; linarith,
          by change 0 < βf m; linarith⟩, by change 0 < γf m; linarith⟩
        have hU_sub : U ⊆ K := fun w ⟨⟨hα, hβ⟩, hγ⟩ ↦ htri_sub
          ((mem_convexHull_three_iff hnc).mpr ⟨le_of_lt hα, le_of_lt hβ, le_of_lt hγ⟩)
        have hm_int : m ∈ interior K := mem_interior.mpr ⟨U, hU_sub, hU_open, hm_U⟩
        rw [hno] at hm_int; exact hm_int
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hnorm_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba_ne)
      let t : ℝ := ((z - a).re * (b - a).re + (z - a).im * (b - a).im) / ‖b - a‖ ^ 2
      have hza_eq : z - a = t • (b - a) := by
        have hsq : ‖b - a‖ ^ 2 = (b - a).re ^ 2 + (b - a).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hcross : (b - a).re * (z - a).im - (b - a).im * (z - a).re = 0 := by
          rwa [cross2D_eq] at hcoll
        dsimp only [t]; rw [hsq] at hnorm_pos ⊢
        apply Complex.ext <;>
          simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp [hnorm_pos.ne']
        · linear_combination -(b - a).im * hcross
        · linear_combination (b - a).re * hcross
      have hda : dist z a ≤ dist b a := by
        simpa [dist_comm] using hmax (show (z, a) ∈ K ×ˢ K from ⟨hz, haK⟩)
      have hdb : dist z b ≤ dist b a := by
        simpa [dist_comm] using hmax (show (z, b) ∈ K ×ˢ K from ⟨hz, hbK⟩)
      have h1 : |t| * ‖b - a‖ ≤ ‖b - a‖ := by
        rw [dist_eq_norm, dist_eq_norm, hza_eq, norm_smul, Real.norm_eq_abs] at hda; exact hda
      have h2 : |t - 1| * ‖b - a‖ ≤ ‖b - a‖ := by
        have hzb : z - b = (t - 1) • (b - a) := by
          rw [show z - b = (z - a) - (b - a) by abel, hza_eq, sub_smul, one_smul]
        rw [dist_eq_norm, dist_eq_norm, hzb, norm_smul, Real.norm_eq_abs] at hdb; exact hdb
      have hbn : 0 < ‖b - a‖ := norm_pos_iff.mpr hba_ne
      have habs1 : |t| ≤ 1 := by nlinarith
      have habs2 : |t - 1| ≤ 1 := by nlinarith
      have ht0 : 0 ≤ t := by linarith [(abs_le.mp habs2).1]
      have ht1 : t ≤ 1 := (abs_le.mp habs1).2
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      have : (1 - t) • a + t • b = a + t • (b - a) := by rw [sub_smul, one_smul, smul_sub]; abel
      rw [this, ← hza_eq]; abel
  let γ : Path (⟨p, hp⟩ : K) ⟨p, hp⟩ :=
    ((segPathInConvex hKconv hp haK).trans (segPathInConvex hKconv haK hbK)).trans
      (segPathInConvex hKconv hbK hp)
  refine ⟨γ, ?_, ?_⟩
  · intro z hz
    have hzseg : z ∈ segment ℝ a b := hK_sub_seg (hKcomp.isClosed.closure_eq ▸ hz.1)
    rcases hzseg with ⟨u, v, hu, hv, huv, rfl⟩
    have h1 : 1 - v = u := by linarith
    have hmem2 : (1 - v) • a + v • b ∈
        range (fun t ↦ ((segPathInConvex hKconv haK hbK t : K) : ℂ)) :=
      ⟨⟨v, hv, by linarith⟩, rfl⟩
    rw [← h1]
    have hsub_range : range (fun t ↦ ((segPathInConvex hKconv haK hbK t : K) : ℂ)) ⊆
        range (fun t ↦ (γ t : ℂ)) := by
      rintro _ ⟨t, rfl⟩
      have h1' : segPathInConvex hKconv haK hbK t ∈
          range ((segPathInConvex hKconv hp haK).trans (segPathInConvex hKconv haK hbK)) := by
        rw [Path.trans_range]; exact Or.inr ⟨t, rfl⟩
      obtain ⟨t1, ht1⟩ := h1'
      have h2' : ((segPathInConvex hKconv hp haK).trans (segPathInConvex hKconv haK hbK)) t1 ∈
          range γ := by
        rw [Path.trans_range]; exact Or.inl ⟨t1, rfl⟩
      obtain ⟨t2, ht2⟩ := h2'
      exact ⟨t2, by dsimp only; rw [ht2, ht1]⟩
    exact hsub_range hmem2
  · have hlen : dist p a + dist a b + dist b p ≤ 2 * π * r := by
      have hp_seg : p ∈ segment ℝ a b := hK_sub_seg hp
      rcases hp_seg with ⟨u, v, hu, hv, huv, hp_eq⟩
      have hpa : dist p a = v * dist a b := by
        rw [← hp_eq]
        have hdiff : (u • a + v • b) - a = v • (b - a) := by
          rw [show u = 1 - v by linarith]; simp only [Complex.real_smul]; push_cast; ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv, ← dist_eq_norm,
          dist_comm]
      have hbp : dist b p = u * dist a b := by
        rw [← hp_eq]
        have hdiff : b - (u • a + v • b) = u • (b - a) := by
          rw [show v = 1 - u by linarith]; simp only [Complex.real_smul]; push_cast; ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, ← dist_eq_norm,
          dist_comm]
      have hab_le : dist a b ≤ 2 * r := by
        calc dist a b ≤ dist a s + dist s b := dist_triangle _ _ _
          _ = dist a s + dist b s := by rw [dist_comm s b]
          _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp (hKball haK))
              (Metric.mem_closedBall.mp (hKball hbK))
          _ = 2 * r := by ring
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      rw [hpa, hbp]
      nlinarith [dist_nonneg (x := a) (y := b)]
    calc eVariationOn γ univ
        = eVariationOn (segPathInConvex hKconv hp haK) univ +
            eVariationOn (segPathInConvex hKconv haK hbK) univ +
            eVariationOn (segPathInConvex hKconv hbK hp) univ := by
          rw [Path.eVariationOn_trans, Path.eVariationOn_trans]
      _ ≤ edist p a + edist a b + edist b p :=
          add_le_add (add_le_add (eVariationOn_segPathInConvex_le hKconv hp haK)
            (eVariationOn_segPathInConvex_le hKconv haK hbK))
            (eVariationOn_segPathInConvex_le hKconv hbK hp)
      _ = ENNReal.ofReal (dist p a + dist a b + dist b p) := by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
            ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
      _ ≤ ENNReal.ofReal (2 * π * r) := ENNReal.ofReal_le_ofReal hlen

/-- **Cauchy Convex Boundary Tour Bound**: for any compact convex set `K ⊆ closedBall s r`
(`0 ≤ r`) and any basepoint `p ∈ K`, there is a closed tour `γ` in `K` anchored at `p` covering
`frontier K` of length `≤ 2 * π * r` when `p ∈ frontier K`, and `≤ 2 * r + 2 * π * r` in general. -/
theorem exists_convex_boundary_tour_le {K : Set ℂ} {s p : ℂ} {r : ℝ}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKball : K ⊆ closedBall s r) (hr : 0 ≤ r)
    (hp : p ∈ K) :
    ∃ γ : Path (⟨p, hp⟩ : K) ⟨p, hp⟩,
      frontier K ⊆ range (fun t ↦ (γ t : ℂ)) ∧
      (p ∈ frontier K → eVariationOn γ univ ≤ ENNReal.ofReal (2 * π * r)) ∧
      eVariationOn γ univ ≤ ENNReal.ofReal (2 * r + 2 * π * r) := by
  by_cases hint : (interior K).Nonempty
  · obtain ⟨c, hc⟩ := hint
    by_cases hpfr : p ∈ frontier K
    · obtain ⟨γ, hcov, hvar⟩ :=
        exists_convex_boundary_tour_of_interior hKcomp hKconv hKball hr hc hpfr
      exact ⟨γ, hcov, fun _ ↦ hvar, hvar.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
    · have hq_le_r : ∃ q ∈ frontier K, dist p q ≤ r := by
        let dir : ℂ := if p = s then 1 else (1 / ‖p - s‖) • (p - s)
        have hdir_norm : ‖dir‖ = 1 := by
          dsimp only [dir]; split_ifs with hps
          · simp
          · rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (one_div_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hps))),
              one_div_mul_cancel (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hps))]
        let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ p + t • dir ∈ K }
        have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using hp⟩
        have hS_upper : ∀ t ∈ S, t ≤ r := fun t ⟨ht0, htK⟩ ↦ by
          have hmem := Metric.mem_closedBall.mp (hKball htK)
          rw [dist_eq_norm] at hmem
          by_cases hps : p = s
          · rw [hps, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
              hdir_norm, mul_one] at hmem
            exact hmem
          · have hn : 0 < ‖p - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hps)
            have hcol : p + t • dir - s = (1 + t / ‖p - s‖) • (p - s) := by
              simp only [dir, hps, ↓reduceIte, Complex.real_smul]; push_cast
              have hne : (‖p - s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
              field_simp [hne]; ring
            rw [hcol, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hmem
            have hmul : (1 + t / ‖p - s‖) * ‖p - s‖ = ‖p - s‖ + t := by field_simp [hn.ne']
            rw [hmul] at hmem; linarith
        have hSbdd : BddAbove S := ⟨r, hS_upper⟩
        have hScl : IsClosed S := isClosed_Ici.inter (hKcomp.isClosed.preimage (by fun_prop))
        let t0 := sSup S
        have ht0 := hScl.csSup_mem hSne hSbdd
        have ht0_le : t0 ≤ r := csSup_le hSne hS_upper
        have hfr : p + t0 • dir ∈ frontier K := by
          refine ⟨subset_closure ht0.2, fun hi ↦ ?_⟩
          obtain ⟨δ, hδ, hdb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
          have hmem : p + (t0 + δ / 2) • dir ∈ K := by
            refine hdb ?_
            rw [Metric.mem_ball, dist_eq_norm, show p + (t0 + δ / 2) • dir - (p + t0 • dir) =
              (δ / 2) • dir by rw [add_smul]; abel, norm_smul, Real.norm_eq_abs,
              abs_of_pos (half_pos hδ), hdir_norm, mul_one]
            exact half_lt_self hδ
          have hle : t0 + δ / 2 ≤ t0 := le_csSup hSbdd ⟨by linarith [ht0.1], hmem⟩
          linarith
        have hdist : dist p (p + t0 • dir) ≤ r := by
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht0.1, hdir_norm, mul_one]
          exact ht0_le
        exact ⟨p + t0 • dir, hfr, hdist⟩
      obtain ⟨q, hqfr, hdist_pq⟩ := hq_le_r
      have hqK : q ∈ K := hKcomp.isClosed.closure_eq ▸ hqfr.1
      obtain ⟨γq, hcovq, hvarq⟩ :=
        exists_convex_boundary_tour_of_interior hKcomp hKconv hKball hr hc hqfr
      let bridge : Path (⟨p, hp⟩ : K) ⟨q, hqK⟩ := segPathInConvex hKconv hp hqK
      have hbridge_var : eVariationOn bridge univ ≤ edist p q :=
        eVariationOn_segPathInConvex_le hKconv hp hqK
      let γ : Path (⟨p, hp⟩ : K) ⟨p, hp⟩ := (bridge.trans γq).trans bridge.symm
      refine ⟨γ, ?_, fun h ↦ absurd h hpfr, ?_⟩
      · intro z hz
        obtain ⟨t, rfl⟩ := hcovq hz
        have h1 : γq t ∈ range (bridge.trans γq) := by rw [Path.trans_range]; exact Or.inr ⟨t, rfl⟩
        obtain ⟨t1, ht1⟩ := h1
        have h2 : (bridge.trans γq) t1 ∈ range γ := by rw [Path.trans_range]; exact Or.inl ⟨t1, rfl⟩
        obtain ⟨t2, ht2⟩ := h2
        exact ⟨t2, by dsimp only; rw [ht2, ht1]⟩
      · calc eVariationOn γ univ
            = eVariationOn bridge univ + eVariationOn γq univ + eVariationOn bridge.symm univ := by
              rw [Path.eVariationOn_trans, Path.eVariationOn_trans]
          _ = eVariationOn bridge univ + eVariationOn γq univ + eVariationOn bridge univ := by
              rw [Path.eVariationOn_symm]
          _ ≤ edist p q + ENNReal.ofReal (2 * π * r) + edist p q :=
              add_le_add (add_le_add hbridge_var hvarq) hbridge_var
          _ = ENNReal.ofReal (dist p q + dist p q + 2 * π * r) := by
              rw [edist_dist, add_right_comm, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
                ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) (by positivity)]
          _ ≤ ENNReal.ofReal (2 * r + 2 * π * r) := ENNReal.ofReal_le_ofReal (by linarith)
  · have hno : interior K = ∅ := Set.not_nonempty_iff_eq_empty.mp hint
    obtain ⟨γ, hcov, hvar⟩ :=
      exists_convex_boundary_tour_of_empty_interior hKcomp hKconv hKball hr hno hp
    exact ⟨γ, hcov, fun _ ↦ hvar, hvar.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩


end

end Papers.arxiv_2405_21034
