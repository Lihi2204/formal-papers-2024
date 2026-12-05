module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19824.DoubledBVP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Fireline Location, Signed Temperature Distance, and Spectral Selection Mechanism

Formalization of Section 6 (`main.tex:343`) and Section 8 of Chandrasekhar, Jones, Barker, and Linn
(`arXiv:2410.19824v1`):

1. **Fireline location and signed temperature distance**: `IsFirelinePosition` maximizing `u'`,
   existence `exists_isFirelinePosition`, signed temperature distance `d = u(0) - u(zF)`
   (`signedFirelineDistance`), equivalence `d > 0 ↔ zF < 0` (`signedFirelineDistance_pos_iff`),
   and endpoint sign reversal `signedFirelineDistance_endpoint_signs` (`d < 0` near `(ĉ + β)⁺` and
   `d > 0` near `(ĉ + α)⁻`, Fig. 7(a)–(b)).
2. **Weighted Rayleigh quotient and spectral wave-speed selection**: `frontWeightedRayleigh`,
   exponential tail integrability (`integrableOn_left_weighted_deriv_sq`,
   `integrableOn_right_weighted_deriv_sq`), strict negativity `frontWeightedRayleigh_neg_of_gt`
   for Type 1 fronts (`β < α`), endpoint vanishing
   (`tendsto_frontWeightedRayleigh_zero_at_left_endpoint`,
   `tendsto_frontWeightedRayleigh_zero_at_right_endpoint`), and existence of an interior spectrally
   preferred wave speed `c_pref ∈ (cLeft, cRight)` minimizing any continuous negative principal
   eigenvalue curve `ω₀(c)` vanishing at the interval endpoints
   (`exists_spectrallyPreferredWaveSpeed`, Fig. 6).

## Main declarations

* Fireline location & signed temperature distance (Sections 6 & 8):
  `Papers.arxiv_2410_19824.IsFirelinePosition`, `isFirelinePosition_def`,
  `isFirelinePosition_iff`, `exists_isFirelinePosition`, `signedFirelineDistance`,
  `signedFirelineDistance_def`, `signedFirelineDistance_apply`, `signedFirelineDistance_pos_iff`,
  `signedFirelineDistance_endpoint_signs`.
* Weighted Rayleigh quotient & preferred wave speed (Section 8): `frontWeightedRayleigh`,
  `frontWeightedRayleigh_def`, `frontWeightedRayleigh_apply`,
  `integrableOn_left_weighted_deriv_sq`, `integrableOn_right_weighted_deriv_sq`,
  `frontWeightedRayleigh_neg_of_gt`, `tendsto_frontWeightedRayleigh_zero_at_left_endpoint`,
  `tendsto_frontWeightedRayleigh_zero_at_right_endpoint`, `exists_spectrallyPreferredWaveSpeed`.

## Source correspondence

* Section 6 (`main.tex:343`) & Section 8 (`main.tex:556, 562`): `IsFirelinePosition*`,
  `exists_isFirelinePosition`, `signedFirelineDistance*`.
* Section 8:
  `frontWeightedRayleigh*`, `exists_spectrallyPreferredWaveSpeed`.

## Formalization Notes

* Section 8 (`main.tex:531`) repeats the reversed wave-speed inequality `ĉ + α < c < ĉ + β` for
  `α > β`; the true Type 1 range is `ĉ + β < c < ĉ + α` (as written in `main.tex:554`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Local Branch Extraction Helpers -/

section BranchHelpers

private lemma deriv_eq_mul_left_of_eqOn_sel {u₂ : ℝ} {u vL : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hvL : Differentiable ℝ vL)
    (heq : ∀ z ≤ (0 : ℝ), u z = u₂ * vL z) {z : ℝ} (hz : z ≤ 0) :
    deriv u z = u₂ * deriv vL z :=
  (((hu z).hasDerivAt.hasDerivWithinAt (s := Iic z)).derivWithin
    (uniqueDiffWithinAt_Iic z)).symm.trans
    ((((hvL z).hasDerivAt.const_mul u₂).hasDerivWithinAt.congr
      (fun x (hx : x ∈ Iic z) ↦ heq x (hx.trans hz)) (heq z hz)).derivWithin
      (uniqueDiffWithinAt_Iic z))

private lemma deriv_eq_mul_right_of_eqOn_sel {u₂ : ℝ} {u wR : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hwR : Differentiable ℝ wR)
    (heq : ∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) {z : ℝ} (hz : 0 ≤ z) :
    deriv u z = u₂ * deriv wR (-z) := by
  have h1 := (((hu z).hasDerivAt.hasDerivWithinAt (s := Ici z)).derivWithin
    (uniqueDiffWithinAt_Ici z)).symm
  have h2 :=
    ((ODE.hasDerivAt_reflectWave (hwR (-z)).hasDerivAt).const_mul u₂).hasDerivWithinAt.congr
      (fun x (hx : x ∈ Ici z) ↦ heq x (hz.trans hx)) (heq z hz)
  exact h1.trans (h2.derivWithin (uniqueDiffWithinAt_Ici z))

private lemma phaseVelocityProfile_zero_sel {g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (_hu : ODE.IsUnstableSaddleBranch g c u) : ODE.phaseVelocityProfile u 0 = 0 := by
  rw [ODE.phaseVelocityProfile_def]; exact dite_eq_right fun ⟨s, hs, hsu⟩ ↦ (hs s le_rfl).1.ne' hsu

private lemma continuousOn_phaseVelocity_Icc_sel {g : ℝ → ℝ} {c b : ℝ} {vL : ℝ → ℝ}
    (hvL : ODE.IsUnstableSaddleBranch g c vL)
    (hvL_im : Ioc (0 : ℝ) b ⊆ vL '' ODE.saddleRisingDomain vL) :
    ContinuousOn (ODE.phaseVelocityProfile vL) (Icc 0 b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (ODE.tendsto_phaseVelocityProfile_zero hvL) ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hpos'
    · simpa [phaseVelocityProfile_zero_sel hvL] using hε
    · rw [phaseVelocityProfile_zero_sel hvL]; exact hδ_lim hpos' hdist
  · exact (ODE.hasDerivAt_phaseVelocityProfile hvL.sol
      (hvL_im ⟨hpos, hx.2⟩)).continuousAt.continuousWithinAt

private lemma hasDerivWithinAt_Iic_of_limit_sel {φ φ' : ℝ → ℝ} {L : ℝ}
    (hcont : Continuous φ) (hd : ∀ z < (0 : ℝ), HasDerivAt φ (φ' z) z)
    (hlim : Tendsto φ' (𝓝[Iio 0] 0) (𝓝 L)) : HasDerivWithinAt φ L (Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine nhdsWithin_mono 0 (s := Iic 0 \ {0}) (t := Iio 0) (fun _ hz ↦ lt_of_le_of_ne hz.1 hz.2) ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with z hz
  obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hz.2 hcont.continuousOn
    fun x hx ↦ (hd x hx.2).differentiableAt.differentiableWithinAt
  rw [slope_def_field, show (φ z - φ 0) / (z - 0) = (φ 0 - φ z) / (0 - z) by ring, ← hsl,
    (hd ξ hξ.2).deriv]
  refine hδ_lim hξ.2 ?_
  rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; linarith [hz.1, hξ.1]

private lemma extend_left_branch_sel {g : ℝ → ℝ} {K : ℝ≥0}
    (hg_cont : Continuous g) (hLip : LipschitzWith K g) (c₁ : ℝ) {v : ℝ → ℝ}
    (hv_diff : Differentiable ℝ v) (hv_c1 : Continuous (deriv v))
    (hv_sol : ODE.IsDampedSecondOrderSolutionOn g c₁ v (Iio 0))
    (hv_pos : ∀ z ≤ (0 : ℝ), 0 < v z ∧ 0 < deriv v z)
    (hv_bot : Tendsto v atBot (𝓝 0)) (hdv_bot : Tendsto (deriv v) atBot (𝓝 0)) :
    let vL : ℝ → ℝ := fun z ↦ (ODE.dampedGlobalFlow g hLip c₁ (v 0, deriv v 0) z).1
    ODE.IsUnstableSaddleBranch g c₁ vL ∧ (∀ z ≤ (0 : ℝ), vL z = v z) ∧
      v 0 ∈ vL '' ODE.saddleRisingDomain vL ∧ ODE.phaseVelocityProfile vL (v 0) = deriv v 0 := by
  intro vL; let γ := ODE.dampedGlobalFlow g hLip c₁ (v 0, deriv v 0)
  have hvL_sol := ODE.isDampedSecondOrderSolution_dampedGlobalFlow_fst g hLip c₁ (v 0, deriv v 0)
  have hdvL := ODE.deriv_dampedGlobalFlow_fst g hLip c₁ (v 0, deriv v 0)
  have hvL0 : vL 0 = v 0 := by simp [vL]
  let y : ℝ → ℝ × ℝ := fun z ↦ (v z, deriv v z)
  have hdv_Iic : HasDerivWithinAt (deriv v) (-c₁ * deriv v 0 - g (v 0)) (Iic 0) 0 :=
    hasDerivWithinAt_Iic_of_limit_sel hv_c1 (fun z hz ↦ (hv_sol z hz).2)
      (((tendsto_const_nhds (x := -c₁)).mul
        (hv_c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
        ((hg_cont.comp hv_diff.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hy_ic : ∀ z ∈ Iic (0 : ℝ),
      HasDerivWithinAt y (ODE.dampedPlanarField g c₁ (y z)) (Iic 0) z := fun z hz ↦
    (eq_or_lt_of_le hz).elim (fun h ↦ h ▸ (hv_diff 0).hasDerivAt.hasDerivWithinAt.prodMk hdv_Iic)
      (fun hlt ↦ (hv_sol z hlt).1.hasDerivWithinAt.prodMk (hv_sol z hlt).2.hasDerivWithinAt)
  have hy_eq : ∀ z ≤ (0 : ℝ), y z = γ z := fun z hz ↦ by
    have hgr := (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) (ε := 0)
      (right_mem_Icc.mpr hz)
      (fun s hs ↦ ((hy_ic s hs.2).mono (fun _ (hx : _ ∈ Icc z 0) ↦ hx.2)).fun_sub
        (ODE.hasDerivAt_dampedGlobalFlow g hLip c₁ (v 0, deriv v 0) s).hasDerivWithinAt)
      (by simp [y])
      (fun s _ ↦ show ‖ODE.dampedPlanarField g c₁ (y s) - ODE.dampedPlanarField g c₁ (γ s)‖ ≤
          ((max 1 (‖c₁‖₊ + K) : ℝ≥0) : ℝ) * ‖y s - γ s‖ + 0 by
        rw [add_zero]
        simpa [dist_eq_norm] using (ODE.lipschitzWith_dampedPlanarField hLip c₁).dist_le_mul _ _)
      z (left_mem_Icc.mpr hz)).trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) le_rfl)
    simp only [zero_mul] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hvL_eq : ∀ z ≤ (0 : ℝ), vL z = v z := fun z hz ↦ (congrArg Prod.fst (hy_eq z hz)).symm
  have h0_dom : (0 : ℝ) ∈ ODE.saddleRisingDomain vL := fun t ht ↦ by
    rw [hvL_eq t ht, hdvL t, ← (congrArg Prod.snd (hy_eq t ht))]; exact hv_pos t ht
  refine ⟨⟨hvL_sol,
      hv_bot.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hvL_eq z hz).symm),
      hdv_bot.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by
        rw [hdvL z, ← (congrArg Prod.snd (hy_eq z hz))]),
      0, fun z hz ↦ h0_dom z hz⟩, hvL_eq, ⟨0, h0_dom, hvL0⟩, ?_⟩
  rw [← hvL0, ODE.phaseVelocityProfile_eq_deriv hvL_sol.differentiable h0_dom]; simp [hdvL]

private lemma saddleBranches_of_front_sel {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
    ∃ vL wR : ℝ → ℝ, ODE.IsUnstableSaddleBranch gExt (c - α) vL ∧
      ODE.IsUnstableSaddleBranch (ODE.reflectBistable gExt) (-(c - β)) wR ∧
      (∀ z ≤ (0 : ℝ), u z = u₂ * vL z) ∧ (∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) ∧
      u 0 / u₂ ∈ vL '' ODE.saddleRisingDomain vL ∧
      1 - u 0 / u₂ ∈ wR '' ODE.saddleRisingDomain wR ∧
      ODE.phaseVelocityProfile vL (u 0 / u₂) = deriv u 0 / u₂ ∧
      ODE.phaseVelocityProfile vL (u 0 / u₂) = ODE.phaseVelocityProfile wR (1 - u 0 / u₂) := by
  intro gExt; have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  have hg_cb := isCompactIntervalBistable_rescaledReaction hf
  have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb
  obtain ⟨K, hLip⟩ := ODE.exists_lipschitzWith_compactBistableExt hg_cb.contDiffOn
  obtain ⟨hdiff, hcd, hL, hR, hmem, hdpos, hbot, htop, hdbot, hdtop⟩ := isWindSwitchFront_iff.mp hu
  let v : ℝ → ℝ := fun z ↦ u z / u₂
  have hv_diff : Differentiable ℝ v := fun z ↦ (hdiff z).div_const u₂
  have hdv : deriv v = fun z ↦ deriv u z / u₂ := funext fun z ↦ by dsimp [v]; rw [deriv_div_const]
  have hv_c1 : Continuous (deriv v) := by rw [hdv]; exact hcd.div_const u₂
  have hv_mem : ∀ z : ℝ, v z ∈ Ioo (0 : ℝ) 1 := fun z ↦
    ⟨div_pos (hmem z).1 hu₂, (div_lt_one hu₂).mpr (hmem z).2⟩
  have hv_dpos : ∀ z : ℝ, 0 < deriv v z := fun z ↦ by rw [hdv]; exact div_pos (hdpos z) hu₂
  have hv_sol : ∀ {d : ℝ} {S : Set ℝ}, ODE.IsDampedSecondOrderSolutionOn f d u S →
      ODE.IsDampedSecondOrderSolutionOn gExt d v S := fun hS z hz ↦ by
    obtain ⟨h1, h2⟩ := hS z hz; refine ⟨by rw [hdv]; exact h1.div_const u₂, ?_⟩
    rw [hdv]; refine (h2.div_const u₂).congr_deriv ?_
    have hge := ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
      ⟨(hv_mem z).1.le, (hv_mem z).2.le⟩
    dsimp [gExt] at hge ⊢; rw [hge]; dsimp [v]; rw [mul_div_cancel₀ _ hu₂.ne']; ring
  obtain ⟨hvL_br, hvL_eq, hvL_mem, hvL_val⟩ := extend_left_branch_sel
    hgExt.2.2.1.continuous hLip (c - α) hv_diff hv_c1 (hv_sol hL)
    (fun z _ ↦ ⟨(hv_mem z).1, hv_dpos z⟩) (by simpa [v] using hbot.div_const u₂)
    (by rw [hdv]; simpa using hdbot.div_const u₂)
  let w : ℝ → ℝ := ODE.reflectWave v
  have hw_diff : Differentiable ℝ w := fun z ↦
    ((hv_diff (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).const_sub 1 |>.differentiableAt
  have hdw : deriv w = fun z ↦ deriv v (-z) := funext fun z ↦ ODE.deriv_reflectWave (hv_diff (-z))
  have hw_solL :
      ODE.IsDampedSecondOrderSolutionOn (ODE.reflectBistable gExt) (-(c - β)) w (Iio 0) :=
    fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hv_sol hR (-z) (neg_pos.mpr hz)
      rw [hdw]; refine ⟨ODE.hasDerivAt_reflectWave h1, ?_⟩
      refine (h2.comp z (hasDerivAt_id z).neg).congr_deriv ?_
      simp only [ODE.reflectBistable_apply, ODE.reflectWave_apply, w, sub_sub_cancel]; ring
  obtain ⟨hwR_br, hwR_eq, hwR_mem, hwR_val⟩ := extend_left_branch_sel
    (ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr hgExt).2.2.1.continuous
    (ODE.lipschitzWith_reflectBistable_iff.mpr hLip) (-(c - β)) hw_diff
    (by rw [hdw]; exact hv_c1.comp continuous_neg) hw_solL
    (fun z _ ↦ ⟨sub_pos.mpr (hv_mem (-z)).2, by rw [hdw]; exact hv_dpos (-z)⟩)
    (by simpa [w, ODE.reflectWave_def, div_self hu₂.ne'] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.div_const u₂ |>.comp tendsto_neg_atBot_atTop))
    (by rw [hdw, hdv]; simpa [Function.comp_def] using
      (hdtop.div_const u₂).comp tendsto_neg_atBot_atTop)
  have hw0 : w 0 = 1 - u 0 / u₂ := by simp [w, v, ODE.reflectWave_apply]
  refine ⟨_, _, hvL_br, hwR_br,
    fun z hz ↦ by have h := hvL_eq z hz; dsimp only at h; rw [h]; dsimp [v]; field_simp [hu₂.ne'],
    fun z hz ↦ by
      have h := hwR_eq (-z) (neg_nonpos.mpr hz); dsimp only at h
      have hwz : w (-z) = 1 - u z / u₂ := by simp [w, v, ODE.reflectWave_apply]
      rw [ODE.reflectWave_apply, h, hwz, sub_sub_cancel, mul_div_cancel₀ _ hu₂.ne'],
    hvL_mem, by rwa [← hw0], by simpa [v, hdv] using hvL_val, ?_⟩
  rw [hvL_val, ← hw0, hwR_val, hdw, hdv]; simp

end BranchHelpers

/-! ### 2. Fireline Location and Signed Temperature Distance (Sections 6 & 8) -/

section FirelineAndSignedDistance

/-- A spatial point `zF : ℝ` is a fireline position of the profile `u` if the temperature
gradient `u'` attains its global maximum at `zF` (Section 6, p. 11; Section 8, p. 17). -/
def IsFirelinePosition (u : ℝ → ℝ) (zF : ℝ) : Prop :=
  ∀ z : ℝ, deriv u z ≤ deriv u zF

theorem isFirelinePosition_def (u : ℝ → ℝ) (zF : ℝ) :
    IsFirelinePosition u zF = ∀ z : ℝ, deriv u z ≤ deriv u zF := rfl

@[simp, grind =]
theorem isFirelinePosition_iff {u : ℝ → ℝ} {zF : ℝ} :
    IsFirelinePosition u zF ↔ ∀ z : ℝ, deriv u z ≤ deriv u zF := Iff.rfl

/-- Every wind-switch traveling front attains a global maximum of `u'` at some fireline
position `zF : ℝ`. -/
theorem exists_isFirelinePosition {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hu : IsWindSwitchFront f u₂ α β c u) :
    ∃ zF : ℝ, IsFirelinePosition u zF := by
  let m : ℝ := deriv u 0 / 2
  have hm_pos : 0 < m := half_pos (hu.2.2.2.2.2.1 0)
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp (hu.2.2.2.2.2.2.2.2.1.eventually (Iio_mem_nhds hm_pos))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hu.2.2.2.2.2.2.2.2.2.eventually (Iio_mem_nhds hm_pos))
  let R : ℝ := max (max (-R₁) R₂) 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨zF, _, hzF_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), neg_nonpos.mpr hR_pos.le, hR_pos.le⟩ hu.2.1.continuousOn
  refine ⟨zF, fun z ↦ ?_⟩
  by_cases hz : z ∈ Icc (-R) R
  · exact hzF_max hz
  · rw [mem_Icc, not_and_or, not_le, not_le] at hz
    have hle_m : deriv u z ≤ m := by
      rcases hz with hlt | hgt
      · exact (hR₁ z (by have : -R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _); linarith)).le
      · exact (hR₂ z (by have : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _); linarith)).le
    have hm_le : m ≤ deriv u 0 := by change deriv u 0 / 2 ≤ deriv u 0; linarith [hu.2.2.2.2.2.1 0]
    exact hle_m.trans (hm_le.trans (hzF_max ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩))

/-- Signed temperature distance `d = u(0) - u(zF) = u_windswitch - u_fireline` between the wind
switch (`z = 0`) and the fireline (`z = zF`) (Section 8, eq. at p. 17). -/
def signedFirelineDistance (u : ℝ → ℝ) (zF : ℝ) : ℝ := u 0 - u zF

theorem signedFirelineDistance_def (u : ℝ → ℝ) (zF : ℝ) :
    signedFirelineDistance u zF = u 0 - u zF := rfl

@[simp, grind =]
theorem signedFirelineDistance_apply (u : ℝ → ℝ) (zF : ℝ) :
    signedFirelineDistance u zF = u 0 - u zF := rfl

/-- For any wind-switch front, `d > 0` iff `zF < 0` (the wind switch lies ahead of the
fireline in the propagation direction). -/
theorem signedFirelineDistance_pos_iff {f : ℝ → ℝ} {u₂ α β c zF : ℝ} {u : ℝ → ℝ}
    (hu : IsWindSwitchFront f u₂ α β c u) :
    0 < signedFirelineDistance u zF ↔ zF < 0 := by
  have hmono : StrictMono u := strictMono_of_deriv_pos hu.2.2.2.2.2.1
  rw [signedFirelineDistance_apply, sub_pos, hmono.lt_iff_lt]

/-- **Endpoint signs of the signed fireline distance `d` (Section 8, Fig. 7(a)–(b))**:
for Type 1 fronts (`0 ≤ β < α`) propagating against the wind (`ĉ + α < 0`), `d < 0` for `c`
sufficiently close to `(ĉ + β)⁺` and `0 < d` for `c` sufficiently close to `(ĉ + α)⁻`. -/
theorem signedFirelineDistance_endpoint_signs {f : ℝ → ℝ} {u₁ u₂ α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hβ_nonneg : 0 ≤ β) (hαβ : β < α)
    (hc_neg : constWindSpeed f u₁ u₂ + α < 0)
    (hu : ∀ c ∈ Ioo (constWindSpeed f u₁ u₂ + β) (constWindSpeed f u₁ u₂ + α),
      IsWindSwitchFront f u₂ α β c (u c)) :
    (∀ᶠ c in 𝓝[>] (constWindSpeed f u₁ u₂ + β),
      ∀ zF : ℝ, IsFirelinePosition (u c) zF → signedFirelineDistance (u c) zF < 0) ∧
    (∀ᶠ c in 𝓝[<] (constWindSpeed f u₁ u₂ + α),
      ∀ zF : ℝ, IsFirelinePosition (u c) zF → 0 < signedFirelineDistance (u c) zF) := by
  let cHat := constWindSpeed f u₁ u₂
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  obtain ⟨hlim0, hlimu₂⟩ := tendsto_windSwitchFront_zero_at_endpoints hf hαβ hu
  obtain ⟨_, hdlimR⟩ := tendsto_windSwitchFront_deriv_zero_at_endpoints hf hαβ hu
  refine ⟨?_, ?_⟩
  · have hno_max : ∀ {w : ℝ → ℝ} {zF d : ℝ},
        IsFirelinePosition w zF → HasDerivWithinAt (deriv w) d (Ioi zF) zF → 0 < d → False :=
      fun {w zF d} hzF hdd hd_pos ↦ by
        obtain ⟨t, ht_sl, ht_gt⟩ := ((((hasDerivWithinAt_iff_tendsto_slope.mp hdd).mono_left
          (nhdsWithin_mono zF fun x (hx : x ∈ Ioi zF) ↦ ⟨hx, ne_of_gt hx⟩)).eventually
          (Ioi_mem_nhds hd_pos)).and self_mem_nhdsWithin).exists
        rw [slope_def_field] at ht_sl
        have := ((div_pos_iff.mp ht_sl).resolve_right fun h ↦ (sub_pos.mpr ht_gt).not_gt h.2).1
        linarith [hzF t]
    filter_upwards [Ioo_mem_nhdsGT (by dsimp [cHat]; linarith : cHat + β < cHat + α),
      hlim0.eventually (Iio_mem_nhds hf.1)] with c hc hu0_lt zF hzF
    have hfront := hu c hc
    have hc_lt : c < constWindSpeed f u₁ u₂ + α := (mem_Ioo.mp hc).2
    have hcα : c - α < 0 := by linarith [hc_lt, hc_neg, hβ_nonneg, hαβ]
    have hcβ : c - β < 0 := by linarith [hc_lt, hc_neg, hβ_nonneg]
    have hu₁_le : u₁ ≤ u c zF := by
      by_contra hlt
      have hfu_neg : f (u c zF) < 0 :=
        hf.2.2.2.2.2.2.2.2.2.2.1 (u c zF) ⟨(hfront.2.2.2.2.1 zF).1, not_le.mp hlt⟩
      rcases lt_trichotomy zF 0 with hz_neg | rfl | hz_pos
      · exact hno_max hzF (hfront.2.2.1 zF hz_neg).2.hasDerivWithinAt
          (by nlinarith [hfront.2.2.2.2.2.1 zF])
      · exact hno_max hzF ((hasDerivWithinAt_deriv_Ici_zero hf.2.2.1.continuous hfront).mono
          Ioi_subset_Ici_self) (by nlinarith [hfront.2.2.2.2.2.1 0])
      · exact hno_max hzF (hfront.2.2.2.1 zF hz_pos).2.hasDerivWithinAt
          (by nlinarith [hfront.2.2.2.2.2.1 zF])
    rw [signedFirelineDistance_apply]; linarith
  · let uHat := constWindProfile f u₁ u₂
    have huHat_front := isConstantWindFront_constWindProfile hf
    have hdHat0 : 0 < deriv uHat 0 := huHat_front.2.2.1 0
    have hg_cb := isCompactIntervalBistable_rescaledReaction hf
    have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt hg_cb
    have hUHat := (ODE.isBistableTravelingWave_bistableWaveProfile hg_cb).congr_of_eqOn
      (fun x hx ↦ (ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
        ⟨hx.1.le, hx.2.le⟩).symm)
    let gExt := ODE.compactBistableExt (rescaledReaction f u₂)
    let F : ℝ → ℝ := fun x ↦ ∫ r in 0..x, gExt r
    have hF_cont : Continuous F := intervalIntegral.continuous_primitive
      (fun a b ↦ hgExt.2.2.1.continuous.intervalIntegrable a b) 0
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (gExt x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right
        (hgExt.2.2.1.continuous.intervalIntegrable 0 x)
        hgExt.2.2.1.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hgExt.2.2.1.continuous.continuousAt
    obtain ⟨δ, hδ_pos, hδ_lim⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp (hF_cont.continuousAt.tendsto (x := 1))
        ((deriv uHat 0 / u₂) ^ 2 / 2) (by positivity))
    filter_upwards [Ioo_mem_nhdsLT (by dsimp [cHat]; linarith : cHat + β < cHat + α),
      hlimu₂.eventually (Ioi_mem_nhds hf.2.1),
      hlimu₂.eventually (Ioi_mem_nhds (show u₂ * (1 - δ) < u₂ by nlinarith)),
      hdlimR.eventually (Iio_mem_nhds hdHat0)] with c hc hu0_gt hu0_δ hd0_lt zF hzF
    have hfront := hu c hc
    have hmono : StrictMono (u c) := strictMono_of_deriv_pos hfront.2.2.2.2.2.1
    obtain ⟨zL, hzL_le, hzL_lt⟩ := ((eventually_le_atBot (0 : ℝ)).and
      (hfront.2.2.2.2.2.2.1.eventually (Iio_mem_nhds hf.1))).exists
    obtain ⟨z₁, hz₁_mem, huz₁⟩ := intermediate_value_Icc hzL_le hfront.1.continuous.continuousOn
      ⟨hzL_lt.le, hu0_gt.le⟩
    have hz₁_neg : z₁ < 0 := lt_of_le_of_ne hz₁_mem.2 fun h ↦ by rw [h] at huz₁; linarith
    obtain ⟨vL_c, _, hvL_c, _, hu_left, _, _, _, _, _⟩ := saddleBranches_of_front_sel hf hfront
    have hd₁_ge : deriv uHat 0 ≤ deriv (u c) z₁ := by
      have hvL_z₁ : vL_c z₁ = u₁ / u₂ := by
        have h := hu_left z₁ hz₁_neg.le; rw [huz₁] at h
        exact (eq_div_iff hu₂.ne').mpr (by linarith)
      have hdom_z₁ : z₁ ∈ ODE.saddleRisingDomain vL_c := fun t ht ↦ by
        have ht_le : t ≤ 0 := ht.trans hz₁_neg.le
        have h := hu_left t ht_le
        have hdt := deriv_eq_mul_left_of_eqOn_sel hfront.1 hvL_c.sol.differentiable hu_left ht_le
        exact ⟨(mul_pos_iff_of_pos_left hu₂).mp (h ▸ (hfront.2.2.2.2.1 t).1),
          (mul_pos_iff_of_pos_left hu₂).mp (hdt ▸ hfront.2.2.2.2.2.1 t)⟩
      have hdu_z₁ : deriv (u c) z₁ = u₂ * ODE.phaseVelocityProfile vL_c (u₁ / u₂) := by
        rw [deriv_eq_mul_left_of_eqOn_sel hfront.1 hvL_c.sol.differentiable hu_left hz₁_neg.le,
          ← hvL_z₁, ODE.phaseVelocityProfile_eq_deriv hvL_c.sol.differentiable hdom_z₁]
      have hduHat0 : deriv uHat 0 = u₂ * ODE.phaseVelocityProfile
          (ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂)) (u₁ / u₂) := by
        have hd0 : deriv uHat 0 =
            u₂ * deriv (ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂)) 0 := by
          change deriv
            (fun z ↦ u₂ * ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂) z) 0 = _
          rw [deriv_const_mul _ (hUHat.sol.differentiable 0)]
        have hprof_eq := ODE.phaseVelocityProfile_eq_deriv (s := 0) hUHat.sol.differentiable
          (by rw [hUHat.saddleRisingDomain_eq_univ]; trivial)
        rw [ODE.bistableWaveProfile_zero hg_cb] at hprof_eq
        rw [hd0, hprof_eq]
      rw [hdu_z₁, hduHat0]
      exact mul_le_mul_of_nonneg_left (ODE.phaseVelocity_lt_of_damping_lt hgExt.2.2.1 hgExt.2.2.2.1
        hgExt.2.2.2.2.2.2.2.2.2.2.1
        (by dsimp [cHat] at hc; rw [constWindSpeed_def] at hc; linarith [hc.2])
        hvL_c hUHat.isUnstableSaddleBranch ⟨z₁, hdom_z₁, hvL_z₁⟩
        (hUHat.image_saddleRisingDomain_eq_Ioo.symm ▸
          ⟨div_pos hf.1 hu₂, (div_lt_one hu₂).mpr hf.2.1⟩)
        (u₁ / u₂) ⟨div_pos hf.1 hu₂, le_rfl⟩).le hu₂.le
    have hzF_le : zF ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hlt_hat : deriv (u c) zF < deriv uHat 0 := by
        rcases le_or_gt 0 (c - β) with hcb_nn | hcb_neg
        · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (deriv (u c)) hgt
            hfront.2.1.continuousOn fun t ht ↦
              (hfront.2.2.2.1 t ht.1).2.differentiableAt.differentiableWithinAt
          have hf_pos : 0 < f (u c ξ) := hf.2.2.2.2.2.2.2.2.2.2.2.1 (u c ξ)
            ⟨hu0_gt.trans (hmono hξ.1), (hfront.2.2.2.2.1 ξ).2⟩
          have hdd_neg : deriv (deriv (u c)) ξ < 0 := by
            rw [(hfront.2.2.2.1 ξ hξ.1).2.deriv]
            nlinarith [hfront.2.2.2.2.2.1 ξ]
          rw [hsl, sub_zero, div_lt_iff₀ hgt] at hdd_neg
          linarith
        · let v : ℝ → ℝ := fun z ↦ u c z / u₂
          let E : ℝ → ℝ := fun t ↦ (deriv v t) ^ 2 / 2 + F (v t)
          have hdv : deriv v = fun t ↦ deriv (u c) t / u₂ :=
            funext fun t ↦ by dsimp [v]; rw [deriv_div_const]
          have hv_sol : ODE.IsDampedSecondOrderSolutionOn gExt (c - β) v (Ioi 0) := fun z hz ↦ by
            obtain ⟨h1, h2⟩ := hfront.2.2.2.1 z hz
            refine ⟨by rw [hdv]; exact h1.div_const u₂, ?_⟩
            rw [hdv]; refine (h2.div_const u₂).congr_deriv ?_
            have hge := ODE.compactBistableExt_eq_of_mem_Icc (rescaledReaction f u₂)
              ⟨(div_pos (hfront.2.2.2.2.1 z).1 hu₂).le,
               ((div_lt_one hu₂).mpr (hfront.2.2.2.2.1 z).2).le⟩
            dsimp [gExt, v]; rw [hge, rescaledReaction_apply, mul_div_cancel₀ _ hu₂.ne']; ring
          have hE_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt E (-(c - β) * (deriv v t) ^ 2) t :=
            fun t ht ↦ by
              have h1 := (((hv_sol t ht).2.pow 2).div_const 2).add
                ((hF_deriv (v t)).comp t (hv_sol t ht).1)
              refine h1.congr_deriv ?_
              simp only [Nat.cast_ofNat]; ring
          have hv_monoE : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → E s₁ ≤ E s₂ := fun s₁ s₂ hs₁ hs ↦ by
            have hcont_rhs : Continuous (fun t ↦ -(c - β) * (deriv v t) ^ 2) :=
              (((continuous_const (y := -(c - β))).mul (hfront.2.1.pow 2)).div_const (u₂ ^ 2)).congr
                fun t ↦ by simp only [Pi.mul_apply, Pi.pow_apply, hdv]; ring
            have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t ht ↦ hE_deriv t (hs₁.trans_le ((Set.uIcc_of_le hs) ▸ ht).1))
              (hcont_rhs.intervalIntegrable s₁ s₂)
            have hint : 0 ≤ ∫ r in s₁..s₂, -(c - β) * (deriv v r) ^ 2 :=
              intervalIntegral.integral_nonneg hs fun r _ ↦ by nlinarith [sq_nonneg (deriv v r)]
            linarith
          have hv_top : Tendsto v atTop (𝓝 1) := by
            simpa [v, div_self hu₂.ne'] using hfront.2.2.2.2.2.2.2.1.div_const u₂
          have hdv_top : Tendsto (deriv v) atTop (𝓝 0) := by
            rw [hdv]; simpa using hfront.2.2.2.2.2.2.2.2.2.div_const u₂
          have hE_top : Tendsto E atTop (𝓝 (F 1)) := by
            simpa [E, Function.comp_def] using
              ((hdv_top.pow 2).div_const 2).add (hF_cont.continuousAt.tendsto.comp hv_top)
          have hE_le : E zF ≤ F 1 :=
            ge_of_tendsto hE_top ((eventually_ge_atTop zF).mono fun t ht ↦ hv_monoE zF t hgt ht)
          have hpot_mono : F (v 0) ≤ F (v zF) := by
            have hle_v : v 0 ≤ v zF := (div_le_div_iff_of_pos_right hu₂).mpr (hmono hgt).le
            have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
              (hgExt.2.2.1.continuous.intervalIntegrable (v 0) (v zF))
            have hint : 0 ≤ ∫ s in v 0..v zF, gExt s := by
              refine intervalIntegral.integral_nonneg hle_v fun s hs ↦ ?_
              have hs_in : s ∈ Ioo (u₁ / u₂) 1 :=
                ⟨((div_lt_div_iff_of_pos_right hu₂).mpr hu0_gt).trans_le hs.1,
                 hs.2.trans_lt ((div_lt_one hu₂).mpr (hfront.2.2.2.2.1 zF).2)⟩
              exact (hgExt.2.2.2.2.2.2.2.2.1 s hs_in).le
            linarith
          have hdist_v0 : dist (v 0) 1 < δ := by
            rw [Real.dist_eq,
              abs_of_neg (sub_neg.mpr ((div_lt_one hu₂).mpr (hfront.2.2.2.2.1 0).2)),
              neg_sub, sub_lt_comm, lt_div_iff₀ hu₂]
            nlinarith
          have hpot_bd := hδ_lim hdist_v0
          rw [Real.dist_eq, abs_sub_comm] at hpot_bd
          have hdvzF : deriv v zF = deriv (u c) zF / u₂ := by dsimp [v]; rw [deriv_div_const]
          have hsq_lt : (deriv (u c) zF / u₂) ^ 2 < (deriv uHat 0 / u₂) ^ 2 := by
            dsimp [E] at hE_le; rw [hdvzF] at hE_le
            linarith [le_abs_self (F 1 - F (v 0))]
          have hlt_div : deriv (u c) zF / u₂ < deriv uHat 0 / u₂ := by
            nlinarith [div_pos (hfront.2.2.2.2.2.1 zF) hu₂, div_pos hdHat0 hu₂]
          exact (div_lt_div_iff_of_pos_right hu₂).mp hlt_div
      linarith [hzF z₁]
    have hzF_ne : zF ≠ 0 := fun h ↦ by subst h; linarith [hzF z₁]
    exact (signedFirelineDistance_pos_iff hfront).mpr (lt_of_le_of_ne hzF_le hzF_ne)

end FirelineAndSignedDistance

/-! ### 3. Weighted Rayleigh Quotient and Preferred Wave Selection (Section 8) -/

section WeightedRayleighAndSelection

/-- Weighted Rayleigh quotient `R_w(u') = -(α - β) u'(0)² / (∫_{-∞}⁰ e^{(c-α)z} u'(z)² dz +
∫₀^{∞} e^{(c-β)z} u'(z)² dz)` obtained by testing the linearized operator `L_c` against the
shifted profile derivative `u'` in the piecewise Sturm–Liouville weight `ρ(z)` (Section 8). -/
def frontWeightedRayleigh (_f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) : ℝ :=
  (-(α - β) * (deriv u 0) ^ 2) /
    ((∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv u z) ^ 2) +
      (∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv u z) ^ 2))

theorem frontWeightedRayleigh_def (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) :
    frontWeightedRayleigh f α β c u =
      (-(α - β) * (deriv u 0) ^ 2) /
        ((∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv u z) ^ 2) +
          (∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv u z) ^ 2)) := rfl

@[simp, grind =]
theorem frontWeightedRayleigh_apply (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) :
    frontWeightedRayleigh f α β c u =
      (-(α - β) * (deriv u 0) ^ 2) /
        ((∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv u z) ^ 2) +
          (∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv u z) ^ 2)) := rfl

private lemma left_branch_pos_of_front {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u vL : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u)
    (hvL_sol : Differentiable ℝ vL) (hu_left : ∀ z ≤ (0 : ℝ), u z = u₂ * vL z) :
    ∀ z ≤ (0 : ℝ), 0 < vL z ∧ 0 < deriv vL z := fun z hz ↦ by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  have h := hu_left z hz
  exact ⟨(mul_pos_iff_of_pos_left hu₂).mp (h ▸ (hu.2.2.2.2.1 z).1),
    (mul_pos_iff_of_pos_left hu₂).mp
      ((deriv_eq_mul_left_of_eqOn_sel hu.1 hvL_sol hu_left hz) ▸ hu.2.2.2.2.2.1 z)⟩

private lemma right_branch_pos_of_front {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u wR : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u)
    (hwR_sol : Differentiable ℝ wR) (hu_right : ∀ z ≥ (0 : ℝ), u z = u₂ * ODE.reflectWave wR z) :
    ∀ z ≤ (0 : ℝ), 0 < wR z ∧ 0 < deriv wR z := fun z hz ↦ by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  have h := hu_right (-z) (neg_nonneg.mpr hz)
  rw [ODE.reflectWave_apply, neg_neg] at h
  have hdt := deriv_eq_mul_right_of_eqOn_sel hu.1 hwR_sol hu_right (neg_nonneg.mpr hz)
  rw [neg_neg] at hdt
  exact ⟨by have : u (-z) < u₂ := (hu.2.2.2.2.1 (-z)).2; nlinarith,
    (mul_pos_iff_of_pos_left hu₂).mp (hdt ▸ hu.2.2.2.2.2.1 (-z))⟩

private lemma exp_tail_bound_unstableSaddleBranch {g : ℝ → ℝ} {d : ℝ} {v : ℝ → ℝ}
    (hcd : ContDiff ℝ 1 g) (hf0 : g 0 = 0) (hd0 : deriv g 0 < 0)
    (hv : ODE.IsUnstableSaddleBranch g d v)
    (hv_pos : ∀ z ≤ (0 : ℝ), 0 < v z ∧ 0 < deriv v z) :
    ∃ C > 0, ∃ κ > 0, ∃ s₀ ≤ (0 : ℝ),
      ∀ z ≤ s₀, Real.exp (d * z) * (deriv v z) ^ 2 ≤ C * Real.exp (κ * z) := by
  have hlim := ODE.tendsto_deriv_div_of_isUnstableSaddleBranch hcd hf0 hd0 hv
  set r := Real.sqrt (d ^ 2 - 4 * deriv g 0)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg d])
  have hr_sq : r ^ 2 = d ^ 2 - 4 * deriv g 0 := Real.sq_sqrt (by nlinarith [sq_nonneg d])
  let lam := ODE.dampedRoot1 d (deriv g 0)
  have hlam : lam = (-d + r) / 2 := congrFun (congrFun ODE.dampedRoot1_def d) (deriv g 0)
  let mu : ℝ := (-d + r / 2) / 2
  have hmu_lt : mu < lam := by dsimp [mu]; linarith
  have hkappa : 0 < 2 * mu + d := by dsimp [mu]; linarith
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.mp
    (hlim.eventually (Ioo_mem_nhds hmu_lt (lt_add_one lam)))
  let s₁ := min s₀ 0
  have hs₁_le : s₁ ≤ 0 := min_le_right _ _
  let C₀ : ℝ := v s₁ * Real.exp (-mu * s₁)
  have hC₀_pos : 0 < C₀ := mul_pos (hv_pos s₁ hs₁_le).1 (Real.exp_pos _)
  refine ⟨((lam + 1) * C₀) ^ 2 + 1, by positivity, 2 * mu + d, hkappa, s₁, hs₁_le,
    fun z hz ↦ ?_⟩
  have hmono : MonotoneOn (fun t ↦ v t * Real.exp (-mu * t)) (Icc z s₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc z s₁)
      (hv.sol.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        ).continuousOn
      (hv.sol.differentiable.mul (Real.differentiable_exp.comp (differentiable_const _ |>.mul
        differentiable_id))).differentiableOn
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd_t : HasDerivAt (fun r ↦ v r * Real.exp (-mu * r))
            ((deriv v t - mu * v t) * Real.exp (-mu * t)) t := by
          have he : HasDerivAt (fun r ↦ Real.exp (-mu * r)) (Real.exp (-mu * t) * (-mu)) t :=
            ((hasDerivAt_id t).const_mul (-mu)).exp.congr_deriv (by simp)
          exact ((hv.sol.hasDerivAt t).mul he).congr_deriv (by ring)
        rw [hd_t.deriv]
        have hmu_le : mu * v t ≤ deriv v t :=
          (le_div_iff₀ (hv_pos t (ht.2.le.trans hs₁_le)).1).mp
            (hs₀ t (ht.2.le.trans (min_le_left _ _))).1.le
        exact mul_nonneg (sub_nonneg.mpr hmu_le) (Real.exp_pos _).le
  have hv_bd : v z ≤ C₀ * Real.exp (mu * z) := by
    have hle := hmono (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz; dsimp at hle
    calc v z = (v z * Real.exp (-mu * z)) * Real.exp (mu * z) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ C₀ * Real.exp (mu * z) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hdv_bd : deriv v z ≤ (lam + 1) * C₀ * Real.exp (mu * z) := by
    have h1 : deriv v z ≤ (lam + 1) * v z :=
      (div_le_iff₀ (hv_pos z (hz.trans hs₁_le)).1).mp (hs₀ z (hz.trans (min_le_left _ _))).2.le
    have hlam_pos : 0 < lam + 1 := by
      have habs : |d| < r := by rw [← sq_lt_sq₀ (abs_nonneg d) hr_pos.le, sq_abs]; linarith
      have h1 : 0 < (-d + r) / 2 + 1 := by linarith [(abs_lt.mp habs).2]
      rw [hlam]; exact h1
    nlinarith [Real.exp_pos (mu * z)]
  have hsq : (deriv v z) ^ 2 ≤ ((lam + 1) * C₀ * Real.exp (mu * z)) ^ 2 :=
    pow_le_pow_left₀ (hv_pos z (hz.trans hs₁_le)).2.le hdv_bd 2
  calc Real.exp (d * z) * (deriv v z) ^ 2
      ≤ Real.exp (d * z) * ((lam + 1) * C₀ * Real.exp (mu * z)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = ((lam + 1) * C₀) ^ 2 * Real.exp ((2 * mu + d) * z) := by
        have he : Real.exp (d * z) * (Real.exp (mu * z)) ^ 2 = Real.exp ((2 * mu + d) * z) := by
          rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (d * z) * ((lam + 1) * C₀ * Real.exp (mu * z)) ^ 2
            = ((lam + 1) * C₀) ^ 2 * (Real.exp (d * z) * (Real.exp (mu * z)) ^ 2) := by ring
          _ = ((lam + 1) * C₀) ^ 2 * Real.exp ((2 * mu + d) * z) := by rw [he]
    _ ≤ (((lam + 1) * C₀) ^ 2 + 1) * Real.exp ((2 * mu + d) * z) := by
        nlinarith [Real.exp_pos ((2 * mu + d) * z)]

/-- Left-hand weighted square derivative `z ↦ exp((c - α) z) u'(z)²` is integrable on `(-∞, 0]`. -/
theorem integrableOn_left_weighted_deriv_sq {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    IntegrableOn (fun z ↦ Real.exp ((c - α) * z) * (deriv u z) ^ 2) (Iic 0) := by
  have hgExt := ODE.isAlleeBistableNonlinearity_compactBistableExt
    (isCompactIntervalBistable_rescaledReaction hf)
  obtain ⟨vL, _, hvL, _, hu_left, _, _, _, _, _⟩ := saddleBranches_of_front_sel hf hu
  obtain ⟨C, _, κ, hκ, s₀, hs₀_le, hbd⟩ := exp_tail_bound_unstableSaddleBranch
    hgExt.2.2.1 hgExt.2.2.2.1 hgExt.2.2.2.2.2.2.2.2.2.2.1 hvL
    (left_branch_pos_of_front hf hu hvL.sol.differentiable hu_left)
  have hcont : Continuous (fun z ↦ Real.exp ((c - α) * z) * (deriv u z) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hu.2.1.pow 2)
  have hint_tail : IntegrableOn (fun z ↦ Real.exp ((c - α) * z) * (deriv u z) ^ 2) (Iic s₀) := by
    refine ((integrableOn_exp_mul_Iic hκ s₀).const_mul (u₂ ^ 2 * C)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      deriv_eq_mul_left_of_eqOn_sel hu.1 hvL.sol.differentiable hu_left (hz.trans hs₀_le)]
    calc Real.exp ((c - α) * z) * (u₂ * deriv vL z) ^ 2
        = u₂ ^ 2 * (Real.exp ((c - α) * z) * (deriv vL z) ^ 2) := by ring
      _ ≤ u₂ ^ 2 * (C * Real.exp (κ * z)) := mul_le_mul_of_nonneg_left (hbd z hz) (sq_nonneg u₂)
      _ = u₂ ^ 2 * C * Real.exp (κ * z) := by ring
  rw [← Iic_union_Icc_eq_Iic hs₀_le]
  exact hint_tail.union hcont.integrableOn_Icc

/-- Right-hand weighted square derivative `z ↦ exp((c - β) z) u'(z)²` is integrable on `(0, ∞)`. -/
theorem integrableOn_right_weighted_deriv_sq {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hu : IsWindSwitchFront f u₂ α β c u) :
    IntegrableOn (fun z ↦ Real.exp ((c - β) * z) * (deriv u z) ^ 2) (Ioi 0) := by
  have hgRef := ODE.isAlleeBistableNonlinearity_reflectBistable_iff.mpr
    (ODE.isAlleeBistableNonlinearity_compactBistableExt
      (isCompactIntervalBistable_rescaledReaction hf))
  obtain ⟨_, wR, _, hwR, _, hu_right, _, _, _, _⟩ := saddleBranches_of_front_sel hf hu
  obtain ⟨C, _, κ, hκ, s₀, hs₀_le, hbd⟩ := exp_tail_bound_unstableSaddleBranch
    hgRef.2.2.1 hgRef.2.2.2.1 hgRef.2.2.2.2.2.2.2.2.2.2.1 hwR
    (right_branch_pos_of_front hf hu hwR.sol.differentiable hu_right)
  have hcont : Continuous (fun z ↦ Real.exp ((c - β) * z) * (deriv u z) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hu.2.1.pow 2)
  have hint_tail :
      IntegrableOn (fun z ↦ Real.exp ((c - β) * z) * (deriv u z) ^ 2) (Ioi (-s₀)) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) (-s₀)).const_mul (u₂ ^ 2 * C)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz_pos : 0 < z := (neg_nonneg.mpr hs₀_le).trans_lt hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      deriv_eq_mul_right_of_eqOn_sel hu.1 hwR.sol.differentiable hu_right hz_pos.le]
    have h1 := hbd (-z) (by linarith [mem_Ioi.mp hz])
    rw [show -(c - β) * -z = (c - β) * z by ring, show κ * -z = -κ * z by ring] at h1
    calc Real.exp ((c - β) * z) * (u₂ * deriv wR (-z)) ^ 2
        = u₂ ^ 2 * (Real.exp ((c - β) * z) * (deriv wR (-z)) ^ 2) := by ring
      _ ≤ u₂ ^ 2 * (C * Real.exp (-κ * z)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg u₂)
      _ = u₂ ^ 2 * C * Real.exp (-κ * z) := by ring
  refine (hcont.integrableOn_Icc (a := 0) (b := -s₀) |>.union hint_tail).mono_set ?_
  intro z hz
  rcases le_or_gt z (-s₀) with hle | hgt
  · exact Or.inl ⟨hz.le, hle⟩
  · exact Or.inr hgt

/-- **Negative weighted Rayleigh quotient for Type 1 fronts (`β < α`, Section 8)**:
for every wind-switch traveling front in the convergent-wind regime `β < α`,
`frontWeightedRayleigh f α β c u < 0`. -/
theorem frontWeightedRayleigh_neg_of_gt {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : IsWindSwitchFront f u₂ α β c u) :
    frontWeightedRayleigh f α β c u < 0 := by
  rw [frontWeightedRayleigh_apply]
  have hnum : -(α - β) * (deriv u 0) ^ 2 < 0 := by
    have : 0 < (α - β) * (deriv u 0) ^ 2 :=
      mul_pos (sub_pos.mpr hαβ) (sq_pos_of_pos (hu.2.2.2.2.2.1 0))
    linarith
  have hleft_nn : 0 ≤ ∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv u z) ^ 2 :=
    setIntegral_nonneg measurableSet_Iic fun z _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hint_R := integrableOn_right_weighted_deriv_sq hf hu
  have hright_pos : 0 < ∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv u z) ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint_R]
    have hsupp : Function.support (fun z ↦ Real.exp ((c - β) * z) * (deriv u z) ^ 2) = univ := by
      ext z; simp [(hu.2.2.2.2.2.1 z).ne']
    rw [hsupp, univ_inter, Real.volume_Ioi]
    simp
  exact div_neg_of_neg_of_pos hnum (by linarith)

private lemma tendsto_frontWeightedRayleigh_zero_of_den_ge_deriv {f : ℝ → ℝ} {u₁ u₂ α β M : ℝ}
    {u : ℝ → ℝ → ℝ} {F : Filter ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hM_pos : 0 < M) (hdlim : Tendsto (fun c ↦ deriv (u c) 0) F (𝓝 0))
    (hev : ∀ᶠ c in F, IsWindSwitchFront f u₂ α β c (u c) ∧
      M * deriv (u c) 0 ≤ (∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv (u c) z) ^ 2) +
        (∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv (u c) z) ^ 2)) :
    Tendsto (fun c ↦ frontWeightedRayleigh f α β c (u c)) F (𝓝 0) := by
  refine squeeze_zero_norm' (hev.mono fun c ⟨hfront, hden_ge⟩ ↦ ?_)
    (by simpa using hdlim.const_mul ((α - β) / M))
  rw [Real.norm_eq_abs, abs_of_neg (frontWeightedRayleigh_neg_of_gt hf hαβ hfront),
    frontWeightedRayleigh_apply, ← neg_div]
  have hneg_num : -(-(α - β) * (deriv (u c) 0) ^ 2) = (α - β) * (deriv (u c) 0) ^ 2 := by ring
  have hdu0_pos : 0 < deriv (u c) 0 := hfront.2.2.2.2.2.1 0
  rw [hneg_num]
  calc (α - β) * (deriv (u c) 0) ^ 2 /
        ((∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv (u c) z) ^ 2) +
          (∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv (u c) z) ^ 2))
      ≤ (α - β) * (deriv (u c) 0) ^ 2 / (M * deriv (u c) 0) :=
        div_le_div_of_nonneg_left (mul_nonneg (sub_pos.mpr hαβ).le (sq_nonneg _))
          (mul_pos hM_pos hdu0_pos) hden_ge
    _ = (α - β) / M * deriv (u c) 0 := by
        have hne : deriv (u c) 0 ≠ 0 := hdu0_pos.ne'
        field_simp [hM_pos.ne', hne]

/-- For Type 1 fronts (`β < α`), the weighted Rayleigh quotient vanishes at the left endpoint
`c → (ĉ + β)⁺` (Section 8). -/
theorem tendsto_frontWeightedRayleigh_zero_at_left_endpoint {f : ℝ → ℝ} {u₁ u₂ α β : ℝ}
    {u : ℝ → ℝ → ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : ∀ c ∈ Ioo (constWindSpeed f u₁ u₂ + β) (constWindSpeed f u₁ u₂ + α),
      IsWindSwitchFront f u₂ α β c (u c)) :
    Tendsto (fun c ↦ frontWeightedRayleigh f α β c (u c))
      (𝓝[>] (constWindSpeed f u₁ u₂ + β)) (𝓝 0) := by
  let cHat := constWindSpeed f u₁ u₂
  obtain ⟨hu₁_pos, hu₁_lt, _, _, _, hfu₁, _, _, _, _, hf_neg, _, _⟩ := id hf
  obtain ⟨hlim0, _⟩ := tendsto_windSwitchFront_zero_at_endpoints hf hαβ hu
  obtain ⟨hdlimL, _⟩ := tendsto_windSwitchFront_deriv_zero_at_endpoints hf hαβ hu
  refine tendsto_frontWeightedRayleigh_zero_of_den_ge_deriv hf hαβ (half_pos hu₁_pos) hdlimL ?_
  filter_upwards [Ioo_mem_nhdsGT (by dsimp [cHat]; linarith : cHat + β < cHat + α),
    hlim0.eventually (Iio_mem_nhds (half_pos hu₁_pos))] with c hc hu0_lt
  have hfront := hu c hc
  refine ⟨hfront, ?_⟩
  obtain ⟨hu_diff, hdu_cont, _, hodeR, hu_mem, hdu_pos, _, hu_top, _, _⟩ := id hfront
  have hleft_nn : 0 ≤ ∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv (u c) z) ^ 2 :=
    setIntegral_nonneg measurableSet_Iic fun z _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  obtain ⟨zTop, hzTop_pos, hu_zTop⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hu_top.eventually (Ioi_mem_nhds hu₁_lt))).exists
  obtain ⟨z₁, hz₁_mem, huz₁⟩ := intermediate_value_Icc hzTop_pos.le hu_diff.continuous.continuousOn
    ⟨by linarith, hu_zTop.le⟩
  have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁_mem.1 fun h ↦ by rw [← h] at huz₁; linarith
  have hmono_u : StrictMono (u c) := strictMono_of_deriv_pos hdu_pos
  let g : ℝ → ℝ := fun t ↦ Real.exp ((c - β) * t) * deriv (u c) t
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hdu_cont
  have hg_deriv : ∀ t ∈ Ioo 0 z₁,
      HasDerivAt g (Real.exp ((c - β) * t) * (-f (u c t))) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp ((c - β) * s)) (Real.exp ((c - β) * t) * (c - β)) t := by
      simpa using ((hasDerivAt_id t).const_mul (c - β)).exp
    refine (he.mul (hodeR t ht.1).2).congr_deriv ?_; ring
  have hg_mono : MonotoneOn g (Icc 0 z₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 z₁) hg_cont.continuousOn
      (fun t ht ↦ (hg_deriv t (by simpa [interior_Icc] using ht)).differentiableAt
        |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv]
        have hut_le : u c t ≤ u₁ := huz₁ ▸ hmono_u.monotone ht.2.le
        have hft_np : f (u c t) ≤ 0 := by
          rcases lt_or_eq_of_le hut_le with hlt | rfl
          · exact (hf_neg (u c t) ⟨(hu_mem t).1, hlt⟩).le
          · simp [hfu₁]
        exact mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr hft_np))
  have hcont_int : Continuous (fun t ↦ Real.exp ((c - β) * t) * (deriv (u c) t) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hdu_cont.pow 2)
  have hint_eq : ∫ t in Ioc 0 z₁, deriv (u c) 0 * deriv (u c) t =
      deriv (u c) 0 * (u₁ - u c 0) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hz₁_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hu_diff t).hasDerivAt)
        (hdu_cont.intervalIntegrable 0 z₁), huz₁]
  have hle_right : u₁ / 2 * deriv (u c) 0 ≤
      ∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv (u c) z) ^ 2 := by
    calc u₁ / 2 * deriv (u c) 0
        ≤ deriv (u c) 0 * (u₁ - u c 0) := by nlinarith [hdu_pos 0]
      _ = ∫ t in Ioc 0 z₁, deriv (u c) 0 * deriv (u c) t := hint_eq.symm
      _ ≤ ∫ t in Ioc 0 z₁, Real.exp ((c - β) * t) * (deriv (u c) t) ^ 2 := by
          refine setIntegral_mono_on ((hdu_cont.const_mul _).integrableOn_Ioc)
            hcont_int.integrableOn_Ioc measurableSet_Ioc fun t ht ↦ ?_
          have hg_le : deriv (u c) 0 ≤ Real.exp ((c - β) * t) * deriv (u c) t := by
            simpa [g] using hg_mono ⟨le_rfl, hz₁_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
          calc deriv (u c) 0 * deriv (u c) t
              ≤ (Real.exp ((c - β) * t) * deriv (u c) t) * deriv (u c) t :=
                mul_le_mul_of_nonneg_right hg_le (hdu_pos t).le
            _ = Real.exp ((c - β) * t) * (deriv (u c) t) ^ 2 := by ring
      _ ≤ ∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv (u c) z) ^ 2 :=
          setIntegral_mono_set (integrableOn_right_weighted_deriv_sq hf hfront)
            (.of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            Ioc_subset_Ioi_self.eventuallySubset
  exact le_add_of_nonneg_of_le hleft_nn hle_right

/-- For Type 1 fronts (`β < α`), the weighted Rayleigh quotient vanishes at the right endpoint
`c → (ĉ + α)⁻` (Section 8). -/
theorem tendsto_frontWeightedRayleigh_zero_at_right_endpoint {f : ℝ → ℝ} {u₁ u₂ α β : ℝ}
    {u : ℝ → ℝ → ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : β < α)
    (hu : ∀ c ∈ Ioo (constWindSpeed f u₁ u₂ + β) (constWindSpeed f u₁ u₂ + α),
      IsWindSwitchFront f u₂ α β c (u c)) :
    Tendsto (fun c ↦ frontWeightedRayleigh f α β c (u c))
      (𝓝[<] (constWindSpeed f u₁ u₂ + α)) (𝓝 0) := by
  let cHat := constWindSpeed f u₁ u₂
  obtain ⟨hu₁_pos, hu₁_lt, _, _, _, hfu₁, _, _, _, _, _, hf_pos, _⟩ := id hf
  obtain ⟨_, hlimu₂⟩ := tendsto_windSwitchFront_zero_at_endpoints hf hαβ hu
  obtain ⟨_, hdlimR⟩ := tendsto_windSwitchFront_deriv_zero_at_endpoints hf hαβ hu
  refine tendsto_frontWeightedRayleigh_zero_of_den_ge_deriv hf hαβ
    (half_pos (sub_pos.mpr hu₁_lt)) hdlimR ?_
  filter_upwards [Ioo_mem_nhdsLT (by dsimp [cHat]; linarith : cHat + β < cHat + α),
    hlimu₂.eventually (Ioi_mem_nhds (by linarith : (u₁ + u₂) / 2 < u₂))] with c hc hu0_gt
  have hfront := hu c hc
  refine ⟨hfront, ?_⟩
  obtain ⟨hu_diff, hdu_cont, hodeL, _, hu_mem, hdu_pos, hu_bot, _, _, _⟩ := id hfront
  have hright_nn : 0 ≤ ∫ z in Ioi (0 : ℝ), Real.exp ((c - β) * z) * (deriv (u c) z) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun z _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  obtain ⟨zBot, hzBot_neg, hu_zBot⟩ := ((eventually_lt_atBot (0 : ℝ)).and
    (hu_bot.eventually (Iio_mem_nhds hu₁_pos))).exists
  obtain ⟨z₁, hz₁_mem, huz₁⟩ := intermediate_value_Icc hzBot_neg.le hu_diff.continuous.continuousOn
    ⟨hu_zBot.le, by linarith⟩
  have hz₁_neg : z₁ < 0 := lt_of_le_of_ne hz₁_mem.2 fun h ↦ by rw [h] at huz₁; linarith
  have hmono_u : StrictMono (u c) := strictMono_of_deriv_pos hdu_pos
  let g : ℝ → ℝ := fun t ↦ Real.exp ((c - α) * t) * deriv (u c) t
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hdu_cont
  have hg_deriv : ∀ t ∈ Ioo z₁ 0,
      HasDerivAt g (Real.exp ((c - α) * t) * (-f (u c t))) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp ((c - α) * s)) (Real.exp ((c - α) * t) * (c - α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (c - α)).exp
    refine (he.mul (hodeL t ht.2).2).congr_deriv ?_; ring
  have hg_anti : AntitoneOn g (Icc z₁ 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc z₁ 0) hg_cont.continuousOn
      (fun t ht ↦ (hg_deriv t (by simpa [interior_Icc] using ht)).differentiableAt
        |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv]
        have hut_ge : u₁ ≤ u c t := huz₁ ▸ hmono_u.monotone ht.1.le
        have hft_nn : 0 ≤ f (u c t) := by
          rcases lt_or_eq_of_le hut_ge with hlt | rfl
          · exact (hf_pos (u c t) ⟨hlt, (hu_mem t).2⟩).le
          · simp [hfu₁]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hft_nn))
  have hcont_int : Continuous (fun t ↦ Real.exp ((c - α) * t) * (deriv (u c) t) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hdu_cont.pow 2)
  have hint_eq : ∫ t in Ioc z₁ 0, deriv (u c) 0 * deriv (u c) t =
      deriv (u c) 0 * (u c 0 - u₁) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hz₁_neg.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hu_diff t).hasDerivAt)
        (hdu_cont.intervalIntegrable z₁ 0), huz₁]
  have hle_left : (u₂ - u₁) / 2 * deriv (u c) 0 ≤
      ∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv (u c) z) ^ 2 := by
    calc (u₂ - u₁) / 2 * deriv (u c) 0
        ≤ deriv (u c) 0 * (u c 0 - u₁) := by nlinarith [hdu_pos 0]
      _ = ∫ t in Ioc z₁ 0, deriv (u c) 0 * deriv (u c) t := hint_eq.symm
      _ ≤ ∫ t in Ioc z₁ 0, Real.exp ((c - α) * t) * (deriv (u c) t) ^ 2 := by
          refine setIntegral_mono_on ((hdu_cont.const_mul _).integrableOn_Ioc)
            hcont_int.integrableOn_Ioc measurableSet_Ioc fun t ht ↦ ?_
          have hg_le : deriv (u c) 0 ≤ Real.exp ((c - α) * t) * deriv (u c) t := by
            simpa [g] using hg_anti ⟨ht.1.le, ht.2⟩ ⟨hz₁_neg.le, le_rfl⟩ ht.2
          calc deriv (u c) 0 * deriv (u c) t
              ≤ (Real.exp ((c - α) * t) * deriv (u c) t) * deriv (u c) t :=
                mul_le_mul_of_nonneg_right hg_le (hdu_pos t).le
            _ = Real.exp ((c - α) * t) * (deriv (u c) t) ^ 2 := by ring
      _ ≤ ∫ z in Iic (0 : ℝ), Real.exp ((c - α) * z) * (deriv (u c) z) ^ 2 :=
          setIntegral_mono_set (integrableOn_left_weighted_deriv_sq hf hfront)
            (.of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            Ioc_subset_Iic_self.eventuallySubset
  exact le_add_of_le_of_nonneg hle_left hright_nn

/-- **Existence of a spectrally preferred wave speed (Section 8, Fig. 6)**: any continuous
principal eigenvalue curve `ω₀(c) < 0` on `(cLeft, cRight)` vanishing at both endpoints
`c → cLeft⁺` and `c → cRight⁻` attains a global minimum at an interior preferred speed
`c_pref ∈ (cLeft, cRight)`. -/
theorem exists_spectrallyPreferredWaveSpeed {cLeft cRight : ℝ} (hLR : cLeft < cRight)
    {ω₀ : ℝ → ℝ} (hcont : ContinuousOn ω₀ (Ioo cLeft cRight))
    (hneg : ∀ c ∈ Ioo cLeft cRight, ω₀ c < 0)
    (hlimL : Tendsto ω₀ (𝓝[>] cLeft) (𝓝 0))
    (hlimR : Tendsto ω₀ (𝓝[<] cRight) (𝓝 0)) :
    ∃ c_pref ∈ Ioo cLeft cRight, ∀ c ∈ Ioo cLeft cRight, ω₀ c_pref ≤ ω₀ c := by
  let cMid : ℝ := (cLeft + cRight) / 2
  have hcMid : cMid ∈ Ioo cLeft cRight :=
    ⟨by dsimp [cMid]; linarith, by dsimp [cMid]; linarith⟩
  let m : ℝ := ω₀ cMid
  have hm_neg : m < 0 := hneg cMid hcMid
  obtain ⟨δ₁, hδ₁, hδ₁_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimL (-m / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hδ₂_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimR (-m / 2) (by linarith)
  let a : ℝ := min (cLeft + δ₁ / 2) cMid
  let b : ℝ := max (cRight - δ₂ / 2) cMid
  have ha_gt : cLeft < a := lt_min (by linarith) hcMid.1
  have hb_lt : b < cRight := max_lt (by linarith) hcMid.2
  have hsub : Icc a b ⊆ Ioo cLeft cRight := fun c hc ↦ ⟨ha_gt.trans_le hc.1, hc.2.trans_lt hb_lt⟩
  obtain ⟨c_pref, hc_pref_mem, hc_pref_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ((min_le_right _ _).trans (le_max_right _ _))) (hcont.mono hsub)
  have hpref_le_m : ω₀ c_pref ≤ m := hc_pref_min ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨c_pref, hsub hc_pref_mem, fun c hc ↦ ?_⟩
  rcases lt_or_ge c a with hlt_a | hge_a
  · have hbd := hδ₁_lim hc.1 (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [min_le_left (cLeft + δ₁ / 2) cMid])
    rw [Real.dist_eq, sub_zero, abs_of_neg (hneg c hc)] at hbd
    linarith
  · rcases le_or_gt c b with hle_b | hgt_b
    · exact hc_pref_min ⟨hge_a, hle_b⟩
    · have hbd := hδ₂_lim hc.2 (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
        linarith [le_max_left (cRight - δ₂ / 2) cMid])
      rw [Real.dist_eq, sub_zero, abs_of_neg (hneg c hc)] at hbd
      linarith

end WeightedRayleighAndSelection

end Papers.arxiv_2410_19824
