module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v2 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.SingularFluxExistence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rear-Profile Phase-Plane Flux and Shooting Defect

Specialization under standard Lean axioms of `singularFluxSol` to the proliferating rear
travelling-wave ODE `-c p' - μ₁ (p p')' = α₁ G(p) p` via `rearForcing`, `rearFlux`, and
`shootingDefect`, establishing strict monotonicity in pressure and wave speed, global speed
Lipschitz continuity, joint continuity, and small/large wave-speed sign changes.

## Main declarations

- `rearForcing`, `rearFlux`, `shootingDefect`: phase-plane forcing, flux `Y_c(p) = -p'(z) p(z)`,
  and interface shooting defect `(c / μ₁) * p - rearFlux α₁ μ₁ pbar G c p`.
- `rearFlux_pos`, `continuousOn_rearFlux`, `hasDerivAt_rearFlux`, `rearFlux_energy`,
  `rearFlux_le_linear`, `rearFlux_strictAnti_c`, `rearFlux_sub_lt_c`, `rearFlux_eq_on_Icc`.
- `shootingDefect_strictMono_p`, `shootingDefect_strictMono_c`, `shootingDefect_sub_le_c`,
  `continuousOn_shootingDefect`, `exists_shootingDefect_neg_of_small`,
  `exists_shootingDefect_pos_of_large`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v2`):
- Section 3 (`\label{sec:section4}`, Steps 1 and 8 of `\label{th:theo1}`) and Appendix B.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2412_08535

/-! ### 4. Specialization to Heterogeneous Cell Growth: `rearFlux` and `shootingDefect` -/

/-- Phase-plane forcing function `(α₁ / μ₁) * (pbar - s) ^ 2 * G (pbar - s)` for the rear
travelling-wave ODE in the coordinate `s = pbar - p`. -/
noncomputable def rearForcing (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ :=
  (α₁ / μ₁) * (pbar - s) ^ 2 * G (pbar - s)

/-- Defining equality for `rearForcing`. -/
theorem rearForcing_def (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (s : ℝ) :
    rearForcing α₁ μ₁ pbar G s = (α₁ / μ₁) * (pbar - s) ^ 2 * G (pbar - s) := by rfl

/-- Canonical rear flux `Y_c(p) = -p'(z) * p(z)` as a function of pressure `p ∈ (0, pbar]`,
obtained by evaluating `singularFluxSol` at `s = pbar - p` with dissipation `γ = c / μ₁`. -/
noncomputable def rearFlux (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c : ℝ) (p : ℝ) : ℝ :=
  singularFluxSol (rearForcing α₁ μ₁ pbar G) pbar (c / μ₁) (pbar - p)

/-- Defining equality for `rearFlux`. -/
theorem rearFlux_def (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p : ℝ) :
    rearFlux α₁ μ₁ pbar G c p =
      singularFluxSol (rearForcing α₁ μ₁ pbar G) pbar (c / μ₁) (pbar - p) := by rfl

/-- Rear-interface shooting defect `(c / μ₁) * p - rearFlux α₁ μ₁ pbar G c p`: vanishing of this
defect corresponds to the interface flux matching condition `-μ₁ * p'(0⁻) = c`. -/
noncomputable def shootingDefect (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p : ℝ) : ℝ :=
  (c / μ₁) * p - rearFlux α₁ μ₁ pbar G c p

/-- Defining equality for `shootingDefect`. -/
theorem shootingDefect_def (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c p : ℝ) :
    shootingDefect α₁ μ₁ pbar G c p = (c / μ₁) * p - rearFlux α₁ μ₁ pbar G c p := by rfl

section RearForcingProperties

variable {α₁ μ₁ pbar : ℝ} {G : ℝ → ℝ}

private lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := by
  simpa using (hasDerivAt_id x).const_sub c

private lemma rearForcing_continuousOn (hG_diff : DifferentiableOn ℝ G (Ici 0)) :
    ContinuousOn (rearForcing α₁ μ₁ pbar G) (Icc 0 pbar) := by
  have hsub : ContinuousOn (fun s : ℝ ↦ pbar - s) (Icc 0 pbar) :=
    continuousOn_const.sub continuousOn_id
  exact (continuousOn_const.mul (hsub.pow 2)).mul
    (hG_diff.continuousOn.comp hsub fun s hs ↦ show 0 ≤ pbar - s by linarith [hs.2])

private lemma G_strictAntiOn_Ici (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) : StrictAntiOn G (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) hG_diff.continuousOn fun p hp ↦ by
    have hp_pos : 0 < p := by simpa [interior_Ici] using hp
    rw [((hG_diff p hp_pos.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hp_pos)).deriv]
    exact hG_deriv p hp_pos.le

private lemma rearForcing_pos (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {s : ℝ} (hs : s ∈ Ioo 0 pbar) :
    0 < rearForcing α₁ μ₁ pbar G s := by
  have hGp : 0 < G (pbar - s) := by
    rw [← hG_pbar]
    exact G_strictAntiOn_Ici hG_diff hG_deriv
      (show 0 ≤ pbar - s by linarith [hs.2]) (show 0 ≤ pbar by linarith [hs.1, hs.2])
      (by linarith [hs.1])
  have hps : 0 < pbar - s := sub_pos.mpr hs.2
  rw [rearForcing_def]; positivity

private lemma hasDerivAt_G_sub_zero (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0)) :
    HasDerivAt (fun s : ℝ ↦ G (pbar - s)) (-derivWithin G (Ici 0) pbar) 0 := by
  have hG_at : HasDerivAt G (derivWithin G (Ici 0) pbar) (pbar - 0) := by
    simpa only [sub_zero] using
      (hG_diff pbar hpbar.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hpbar)
  have hcomp := hG_at.comp (0 : ℝ) (hasDerivAt_const_sub_id pbar 0)
  have hfn : (G ∘ fun s : ℝ ↦ pbar - s) = fun s ↦ G (pbar - s) := by rfl
  rw [hfn] at hcomp; simpa only [mul_neg, mul_one] using hcomp

private lemma rearForcing_lin_lower (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {d : ℝ} (hd : d ∈ Ioo 0 pbar) :
    ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ rearForcing α₁ μ₁ pbar G s := by
  let κ : ℝ := -derivWithin G (Ici 0) pbar
  have hκ_pos : 0 < κ := neg_pos.mpr (hG_deriv pbar hpbar.le)
  have hslope_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), κ / 2 < s⁻¹ * (G (pbar - s) - G pbar) := by
    simpa only [zero_add, sub_zero, smul_eq_mul] using
      (hasDerivAt_G_sub_zero hpbar hG_diff).tendsto_slope_zero_right.eventually
        (lt_mem_nhds (show κ / 2 < -derivWithin G (Ici 0) pbar by dsimp [κ]; linarith))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hslope_ev
  let δ' : ℝ := min (δ / 2) d
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) hd.1
  have hδ'_le_d : δ' ≤ d := min_le_right _ _
  have hG_far_pos : 0 < G (pbar - δ') := by
    rw [← hG_pbar]
    exact G_strictAntiOn_Ici hG_diff hG_deriv
      (show 0 ≤ pbar - δ' by linarith [hδ'_le_d, hd.2]) hpbar.le (by linarith [hδ'_pos])
  let mG : ℝ := min (κ / 2) (G (pbar - δ') / d)
  have hmG_pos : 0 < mG := lt_min (half_pos hκ_pos) (div_pos hG_far_pos hd.1)
  have hG_all : ∀ s ∈ Icc 0 d, mG * s ≤ G (pbar - s) := fun s hs ↦ by
    rcases le_or_gt s δ' with hle | hgt
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1).trans ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hG_pbar]
      · have hball : s ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
          exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
        have hgt' : κ / 2 < s⁻¹ * (G (pbar - s) - G pbar) := hδ_prop ⟨hball, hs_pos⟩
        rw [hG_pbar, sub_zero] at hgt'
        have hmul := mul_lt_mul_of_pos_left hgt' hs_pos
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul; linarith
    · have hmono : G (pbar - δ') ≤ G (pbar - s) :=
        (G_strictAntiOn_Ici hG_diff hG_deriv (show 0 ≤ pbar - s by linarith [hs.2, hd.2])
          (show 0 ≤ pbar - δ' by linarith [hδ'_le_d, hd.2]) (by linarith)).le
      have hlin_s : (G (pbar - δ') / d) * s ≤ G (pbar - δ') := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hd.1]
        exact mul_le_mul_of_nonneg_left hs.2 hG_far_pos.le
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hs.1).trans hlin_s).trans hmono
  refine ⟨(α₁ / μ₁) * (pbar - d) ^ 2 * mG, by
    have : 0 < pbar - d := sub_pos.mpr hd.2; positivity, fun s hs ↦ ?_⟩
  rw [rearForcing_def]
  have hsq : (pbar - d) ^ 2 ≤ (pbar - s) ^ 2 := by
    nlinarith [sub_nonneg.mpr hd.2.le, show pbar - d ≤ pbar - s by linarith [hs.2]]
  calc (α₁ / μ₁) * (pbar - d) ^ 2 * mG * s
      = (α₁ / μ₁) * (pbar - d) ^ 2 * (mG * s) := by ring
    _ ≤ (α₁ / μ₁) * (pbar - s) ^ 2 * (mG * s) := by gcongr; exact mul_nonneg hmG_pos.le hs.1
    _ ≤ (α₁ / μ₁) * (pbar - s) ^ 2 * G (pbar - s) := by gcongr; exact hG_all s hs

/-- **Linear upper bound for `rearForcing`**: there exists `C₁ > 0` such that
`rearForcing α₁ μ₁ pbar G s ≤ C₁ * s` for all `s ∈ [0, pbar]`. -/
theorem exists_rearForcing_le_linear (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) :
    ∃ C₁ > 0, ∀ s ∈ Icc 0 pbar, rearForcing α₁ μ₁ pbar G s ≤ C₁ * s := by
  let κ : ℝ := -derivWithin G (Ici 0) pbar
  have hκ_pos : 0 < κ := neg_pos.mpr (hG_deriv pbar hpbar.le)
  have hslope_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (G (pbar - s) - G pbar) < κ + 1 := by
    simpa only [zero_add, sub_zero, smul_eq_mul] using
      (hasDerivAt_G_sub_zero hpbar hG_diff).tendsto_slope_zero_right.eventually
        (gt_mem_nhds (show -derivWithin G (Ici 0) pbar < κ + 1 by dsimp [κ]; linarith))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hslope_ev
  let δ' : ℝ := min (δ / 2) pbar
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) hpbar
  have hG0_pos : 0 < G 0 := by
    have hlt := G_strictAntiOn_Ici hG_diff hG_deriv le_rfl hpbar.le hpbar
    rwa [hG_pbar] at hlt
  let MG : ℝ := max (κ + 1) (G 0 / δ')
  have hMG_pos : 0 < MG := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hG_all : ∀ s ∈ Icc 0 pbar, G (pbar - s) ≤ MG * s := fun s hs ↦ by
    rcases le_or_gt s δ' with hle | hgt
    · refine (?_ : G (pbar - s) ≤ (κ + 1) * s).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hG_pbar]
      · have hball : s ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
          exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
        have hlt : s⁻¹ * (G (pbar - s) - G pbar) < κ + 1 := hδ_prop ⟨hball, hs_pos⟩
        rw [hG_pbar, sub_zero] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt hs_pos
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul; linarith
    · have hle0 : G (pbar - s) ≤ G 0 := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr hs.2) with heq | hpos
        · rw [← heq]
        · exact (G_strictAntiOn_Ici hG_diff hG_deriv le_rfl (sub_nonneg.mpr hs.2) hpos).le
      have hlin : G 0 ≤ (G 0 / δ') * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ'_pos]
        exact mul_le_mul_of_nonneg_left hgt.le hG0_pos.le
      exact (hle0.trans hlin).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1)
  refine ⟨(α₁ / μ₁) * pbar ^ 2 * MG, by positivity, fun s hs ↦ ?_⟩
  rw [rearForcing_def]
  have hsq : (pbar - s) ^ 2 ≤ pbar ^ 2 := by
    nlinarith [sub_nonneg.mpr hs.2, show pbar - s ≤ pbar by linarith [hs.1]]
  have hG_nn : 0 ≤ G (pbar - s) := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [hG_pbar]
    · rw [← hG_pbar]
      exact (G_strictAntiOn_Ici hG_diff hG_deriv (sub_nonneg.mpr hs.2) hpbar.le (by linarith)).le
  calc (α₁ / μ₁) * (pbar - s) ^ 2 * G (pbar - s)
      ≤ (α₁ / μ₁) * pbar ^ 2 * G (pbar - s) := by gcongr
    _ ≤ (α₁ / μ₁) * pbar ^ 2 * (MG * s) := by gcongr; exact hG_all s hs
    _ = (α₁ / μ₁) * pbar ^ 2 * MG * s := by ring

end RearForcingProperties

section RearFluxAPI

variable {α₁ μ₁ pbar c : ℝ} {G : ℝ → ℝ}

/-- Boundary value `rearFlux α₁ μ₁ pbar G c pbar = 0`. -/
@[simp, grind =]
theorem rearFlux_pbar (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c : ℝ) :
    rearFlux α₁ μ₁ pbar G c pbar = 0 := by simp [rearFlux_def]

/-- Strict positivity of `rearFlux α₁ μ₁ pbar G c p` for `p ∈ (0, pbar)`. -/
theorem rearFlux_pos (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioo 0 pbar) :
    0 < rearFlux α₁ μ₁ pbar G c p :=
  singularFluxSol_pos hpbar (div_pos hc hμ₁) (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)
    ⟨sub_pos.mpr hp.2, sub_lt_self pbar hp.1⟩

/-- Continuity of `rearFlux α₁ μ₁ pbar G c` on `(0, pbar]`. -/
theorem continuousOn_rearFlux (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) :
    ContinuousOn (rearFlux α₁ μ₁ pbar G c) (Ioc 0 pbar) :=
  (singularFluxSol_continuousOn hpbar (div_pos hc hμ₁) (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)).comp
    (continuousOn_const.sub continuousOn_id)
    fun _ hp ↦ ⟨sub_nonneg.mpr hp.2, sub_lt_self pbar hp.1⟩

/-- Interior derivative of `rearFlux α₁ μ₁ pbar G c` on `(0, pbar)`:
`Y_c'(p) = c / μ₁ - (α₁ / μ₁) * p^2 * G(p) / Y_c(p)`. -/
theorem hasDerivAt_rearFlux (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioo 0 pbar) :
    HasDerivAt (rearFlux α₁ μ₁ pbar G c)
      (c / μ₁ - (α₁ / μ₁) * p ^ 2 * G p / rearFlux α₁ μ₁ pbar G c p) p := by
  have hd := singularFluxSol_hasDerivAt hpbar (div_pos hc hμ₁)
    (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)
    ⟨sub_pos.mpr hp.2, sub_lt_self pbar hp.1⟩
  have hcomp := hd.comp p (hasDerivAt_const_sub_id pbar p)
  have hfn : (singularFluxSol (rearForcing α₁ μ₁ pbar G) pbar (c / μ₁) ∘ fun q : ℝ ↦ pbar - q) =
      rearFlux α₁ μ₁ pbar G c := by rfl
  rw [hfn] at hcomp; convert hcomp using 1
  rw [rearForcing_def, rearFlux_def, sub_sub_cancel]; ring

/-- Energy balance for `rearFlux α₁ μ₁ pbar G c` on `(0, pbar]`:
`(1/2) * Y_c(p)^2 + (c / μ₁) * ∫ q in p..pbar, Y_c(q) = (α₁ / μ₁) * ∫ q in p..pbar, q^2 * G(q)`. -/
theorem rearFlux_energy (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioc 0 pbar) :
    (1 / 2 : ℝ) * (rearFlux α₁ μ₁ pbar G c p) ^ 2 +
        (c / μ₁) * ∫ q in p..pbar, rearFlux α₁ μ₁ pbar G c q =
      (α₁ / μ₁) * ∫ q in p..pbar, q ^ 2 * G q := by
  have hen := singularFluxSol_energy hpbar (div_pos hc hμ₁)
    (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)
    ⟨sub_nonneg.mpr hp.2, sub_lt_self pbar hp.1⟩
  have hch1 : ∫ t in (0 : ℝ)..(pbar - p),
      singularFluxSol (rearForcing α₁ μ₁ pbar G) pbar (c / μ₁) t =
      ∫ q in p..pbar, rearFlux α₁ μ₁ pbar G c q := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := singularFluxSol (rearForcing α₁ μ₁ pbar G) pbar (c / μ₁))
      (a := p) (b := pbar) (d := pbar)
    simp only [sub_self] at h; exact h.symm
  have hch2 : ∫ t in (0 : ℝ)..(pbar - p), rearForcing α₁ μ₁ pbar G t =
      (α₁ / μ₁) * ∫ q in p..pbar, q ^ 2 * G q := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun q ↦ (α₁ / μ₁) * q ^ 2 * G q) (a := (0 : ℝ)) (b := pbar - p) (d := pbar)
    simp only [sub_zero, sub_sub_cancel] at h
    calc ∫ t in (0 : ℝ)..(pbar - p), rearForcing α₁ μ₁ pbar G t
        = ∫ q in p..pbar, (α₁ / μ₁) * q ^ 2 * G q := h
      _ = ∫ q in p..pbar, (α₁ / μ₁) * (q ^ 2 * G q) :=
          intervalIntegral.integral_congr fun q _ ↦ by ring
      _ = (α₁ / μ₁) * ∫ q in p..pbar, q ^ 2 * G q := intervalIntegral.integral_const_mul _ _
  rw [hch1, hch2] at hen; exact hen

/-- Linear upper bound near `pbar`: there exists `C₁ > 0` (independent of `c`) such that
`rearFlux α₁ μ₁ pbar G c p ≤ √C₁ * (pbar - p)` for all `c > 0` and `p ∈ (0, pbar]`. -/
theorem rearFlux_le_linear (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) :
    ∃ C₁ > 0, ∀ c > 0, ∀ p ∈ Ioc 0 pbar,
      rearFlux α₁ μ₁ pbar G c p ≤ √C₁ * (pbar - p) := by
  obtain ⟨C₁, hC₁, hle⟩ := exists_rearForcing_le_linear hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar
  exact ⟨C₁, hC₁, fun c hc p hp ↦ singularFluxSol_le_linear hpbar (div_pos hc hμ₁) hC₁.le
    (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)
    hle ⟨sub_nonneg.mpr hp.2, sub_lt_self pbar hp.1⟩⟩

/-- Strict antitone dependence of `rearFlux` on the wave speed `c`. -/
theorem rearFlux_strictAnti_c (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioo 0 pbar) :
    rearFlux α₁ μ₁ pbar G c₂ p < rearFlux α₁ μ₁ pbar G c₁ p :=
  singularFluxSol_strictAnti_param hpbar (div_pos hc₁ hμ₁) (div_lt_div_of_pos_right hc hμ₁)
    (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)
    ⟨sub_pos.mpr hp.2, sub_lt_self pbar hp.1⟩

/-- Global speed Lipschitz bound for `rearFlux`: for `0 < c₁ < c₂` and `p ∈ (0, pbar)`,
`rearFlux c₁ p - rearFlux c₂ p < ((c₂ - c₁) / μ₁) * (pbar - p)`. -/
theorem rearFlux_sub_lt_c (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioo 0 pbar) :
    rearFlux α₁ μ₁ pbar G c₁ p - rearFlux α₁ μ₁ pbar G c₂ p <
      ((c₂ - c₁) / μ₁) * (pbar - p) := by
  simpa only [rearFlux_def, sub_div] using
    singularFluxSol_sub_lt_param hpbar (div_pos hc₁ hμ₁) (div_lt_div_of_pos_right hc hμ₁)
      (rearForcing_continuousOn hG_diff)
      (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
      (fun _ hd ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd)
      ⟨sub_pos.mpr hp.2, sub_lt_self pbar hp.1⟩

/-- **Uniqueness of the rear flux on `[p₀, pbar]`**: any continuous function `W` on `[p₀, pbar]`
with `W pbar = 0`, `W > 0` on `[p₀, pbar)`, and `W'(p) = c / μ₁ - (α₁ / μ₁) p^2 G(p) / W(p)`
on `(p₀, pbar)` coincides with `rearFlux α₁ μ₁ pbar G c` on `[p₀, pbar]`. -/
theorem rearFlux_eq_on_Icc (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo 0 pbar) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Icc p₀ pbar)) (hW_pbar : W pbar = 0)
    (hW_pos : ∀ p ∈ Ico p₀ pbar, 0 < W p)
    (hW_deriv : ∀ p ∈ Ioo p₀ pbar,
      HasDerivAt W (c / μ₁ - (α₁ / μ₁) * p ^ 2 * G p / W p) p) :
    EqOn W (rearFlux α₁ μ₁ pbar G c) (Icc p₀ pbar) := by
  let d : ℝ := pbar - p₀
  have hd : d ∈ Ioo 0 pbar := ⟨sub_pos.mpr hp₀.2, sub_lt_self pbar hp₀.1⟩
  let Y₁ : ℝ → ℝ := fun s ↦ W (pbar - s)
  have hY₁ : IsSingularFluxSolOn (rearForcing α₁ μ₁ pbar G) d (c / μ₁) Y₁ := by
    refine ⟨hW_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      by simp [Y₁, hW_pbar],
      fun s hs ↦ hW_pos (pbar - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun s hs ↦ ?_⟩
    have hcomp := (hW_deriv (pbar - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
      (hasDerivAt_const_sub_id pbar s)
    have hfn : (W ∘ fun t : ℝ ↦ pbar - t) = Y₁ := by rfl
    rw [hfn] at hcomp; convert hcomp using 1; rw [rearForcing_def]; dsimp [Y₁]; ring
  have hY₂ := IsSingularFluxSol.toOn hd (singularFluxSol_spec hpbar (div_pos hc hμ₁)
    (rearForcing_continuousOn hG_diff)
    (fun _ hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar hs)
    (fun _ hd' ↦ rearForcing_lin_lower hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hd'))
  have heq := eqOn_of_isSingularFluxSolOn
    (fun s hs ↦ rearForcing_pos hα₁ hμ₁ hG_diff hG_deriv hG_pbar ⟨hs.1, hs.2.trans hd.2⟩) hY₁ hY₂
  intro p hp
  simpa [Y₁, rearFlux_def] using
    heq ⟨sub_nonneg.mpr hp.2, by dsimp [d]; linarith [hp.1]⟩

end RearFluxAPI

section ShootingDefectAPI

variable {α₁ μ₁ pbar : ℝ} {G : ℝ → ℝ}

/-- **Strict monotonicity of `shootingDefect` in `p`**: the derivative of
`p ↦ (c / μ₁) * p - rearFlux c p` is `(α₁ / μ₁) * p^2 * G(p) / rearFlux c p > 0` on `(0, pbar)`. -/
theorem shootingDefect_strictMono_p
    (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) {c : ℝ} (hc : 0 < c)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) :
    StrictMonoOn (shootingDefect α₁ μ₁ pbar G c) (Ioc 0 pbar) := by
  have hcont : ContinuousOn (shootingDefect α₁ μ₁ pbar G c) (Ioc 0 pbar) :=
    (continuousOn_const.mul continuousOn_id).sub
      (continuousOn_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar)
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 pbar) hcont fun p hp ↦ ?_
  have hp_oo : p ∈ Ioo 0 pbar := by simpa [interior_Ioc] using hp
  have hp_pos : 0 < p := hp_oo.1
  have hd_lin : HasDerivAt (fun q : ℝ ↦ (c / μ₁) * q) (c / μ₁) p := by
    simpa using (hasDerivAt_id p).const_mul (c / μ₁)
  have hd : HasDerivAt (shootingDefect α₁ μ₁ pbar G c)
      ((α₁ / μ₁) * p ^ 2 * G p / rearFlux α₁ μ₁ pbar G c p) p := by
    have hsub := hd_lin.sub (hasDerivAt_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp_oo)
    have hfn : ((fun q : ℝ ↦ (c / μ₁) * q) - rearFlux α₁ μ₁ pbar G c) =
        shootingDefect α₁ μ₁ pbar G c := by ext q; rfl
    rw [hfn] at hsub; convert hsub using 1; ring
  rw [hd.deriv]
  have hGp : 0 < G p := by
    rw [← hG_pbar]; exact G_strictAntiOn_Ici hG_diff hG_deriv hp_pos.le hpbar.le hp_oo.2
  have hrf : 0 < rearFlux α₁ μ₁ pbar G c p :=
    rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp_oo
  positivity

/-- **Strict monotonicity of `shootingDefect` in `c`**: for every `p ∈ (0, pbar]` and
`0 < c₁ < c₂`, `shootingDefect c₁ p < shootingDefect c₂ p`. -/
theorem shootingDefect_strictMono_c
    (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) {c₁ c₂ p : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hp : p ∈ Ioc 0 pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    shootingDefect α₁ μ₁ pbar G c₁ p < shootingDefect α₁ μ₁ pbar G c₂ p := by
  rw [shootingDefect_def, shootingDefect_def]
  have hlin : (c₁ / μ₁) * p < (c₂ / μ₁) * p :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hc hμ₁) hp.1
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
  · simpa only [rearFlux_pbar, sub_zero] using hlin
  · linarith [rearFlux_strictAnti_c hα₁ hμ₁ hpbar hc₁ hc hG_diff hG_deriv hG_pbar ⟨hp.1, hp_lt⟩]

/-- **Global speed Lipschitz bound for `shootingDefect`**: for `0 < c₁ < c₂` and `p ∈ (0, pbar]`,
`shootingDefect c₂ p - shootingDefect c₁ p ≤ ((c₂ - c₁) / μ₁) * pbar`. -/
theorem shootingDefect_sub_le_c
    (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar) {c₁ c₂ p : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hp : p ∈ Ioc 0 pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    shootingDefect α₁ μ₁ pbar G c₂ p - shootingDefect α₁ μ₁ pbar G c₁ p ≤
      ((c₂ - c₁) / μ₁) * pbar := by
  rw [shootingDefect_def, shootingDefect_def]
  rcases eq_or_lt_of_le hp.2 with hpeq | hp_lt
  · rw [hpeq, rearFlux_pbar, rearFlux_pbar, sub_zero, sub_zero]
    exact (show (c₂ / μ₁) * pbar - (c₁ / μ₁) * pbar = (c₂ - c₁) / μ₁ * pbar by ring).le
  · have hrf := rearFlux_sub_lt_c hα₁ hμ₁ hpbar hc₁ hc hG_diff hG_deriv hG_pbar ⟨hp.1, hp_lt⟩
    have hsplit : (c₂ / μ₁) * p - (c₁ / μ₁) * p + ((c₂ - c₁) / μ₁) * (pbar - p) =
        ((c₂ - c₁) / μ₁) * pbar := by ring
    linarith

/-- **Joint continuity of `shootingDefect`** on `(0, ∞) × (0, pbar]`. -/
theorem continuousOn_shootingDefect
    (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    ContinuousOn (fun x : ℝ × ℝ ↦ shootingDefect α₁ μ₁ pbar G x.1 x.2)
      (Ioi 0 ×ˢ Ioc 0 pbar) := by
  intro ⟨c₀, p₀⟩ ⟨hc₀, hp₀⟩
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hcont_p : ContinuousWithinAt (shootingDefect α₁ μ₁ pbar G c₀) (Ioc 0 pbar) p₀ :=
    ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_rearFlux hα₁ hμ₁ hpbar hc₀ hG_diff hG_deriv hG_pbar)) p₀ hp₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont_p (ε / 2) (half_pos hε)
  let δ₂ : ℝ := (ε / 2) * μ₁ / (2 * pbar)
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  refine ⟨min δ₁ (min δ₂ (c₀ / 2)), lt_min hδ₁_pos (lt_min hδ₂_pos (half_pos hc₀)), ?_⟩
  intro ⟨c, p⟩ ⟨hc, hp⟩ hdist
  have hdp : dist p p₀ < δ₁ :=
    (le_max_right (dist c c₀) (dist p p₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdc : dist c c₀ < δ₂ :=
    (le_max_left (dist c c₀) (dist p p₀)).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hstep1 := hδ₁ hp hdp
  have hstep2 : dist (shootingDefect α₁ μ₁ pbar G c p) (shootingDefect α₁ μ₁ pbar G c₀ p) <
      ε / 2 := by
    rw [Real.dist_eq]
    have hlip : |shootingDefect α₁ μ₁ pbar G c p - shootingDefect α₁ μ₁ pbar G c₀ p| ≤
        |c - c₀| / μ₁ * pbar := by
      rcases lt_trichotomy c c₀ with hlt | rfl | hgt
      · have hpos := shootingDefect_strictMono_c hα₁ hμ₁ hpbar hc hlt hp hG_diff hG_deriv hG_pbar
        have hle := shootingDefect_sub_le_c hα₁ hμ₁ hpbar hc hlt hp hG_diff hG_deriv hG_pbar
        rw [abs_of_neg (sub_neg.mpr hpos), neg_sub, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        exact hle
      · simp
      · have hpos := shootingDefect_strictMono_c hα₁ hμ₁ hpbar hc₀ hgt hp hG_diff hG_deriv hG_pbar
        have hle := shootingDefect_sub_le_c hα₁ hμ₁ hpbar hc₀ hgt hp hG_diff hG_deriv hG_pbar
        rw [abs_of_pos (sub_pos.mpr hpos), abs_of_pos (sub_pos.mpr hgt)]; exact hle
    have hdc_abs : |c - c₀| < δ₂ := by simpa [Real.dist_eq] using hdc
    calc |shootingDefect α₁ μ₁ pbar G c p - shootingDefect α₁ μ₁ pbar G c₀ p|
        ≤ |c - c₀| / μ₁ * pbar := hlip
      _ < δ₂ / μ₁ * pbar := by gcongr
      _ = ε / 4 := by dsimp [δ₂]; field_simp; ring
      _ < ε / 2 := by linarith
  exact (dist_triangle _ (shootingDefect α₁ μ₁ pbar G c₀ p) _).trans_lt (by linarith)

/-- **Small-speed negative shooting defect**: for every `p ∈ (0, pbar)`, there exists `c > 0`
such that `shootingDefect α₁ μ₁ pbar G c p < 0`. -/
theorem exists_shootingDefect_neg_of_small
    (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioo 0 pbar) :
    ∃ c > 0, shootingDefect α₁ μ₁ pbar G c p < 0 := by
  have hp_pos : 0 < p := hp.1
  have hY1_pos : 0 < rearFlux α₁ μ₁ pbar G 1 p :=
    rearFlux_pos hα₁ hμ₁ hpbar one_pos hG_diff hG_deriv hG_pbar hp
  let c : ℝ := min (1 / 2) (μ₁ * rearFlux α₁ μ₁ pbar G 1 p / (2 * p))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_lt1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨c, hc_pos, ?_⟩
  rw [shootingDefect_def]
  have hrf_gt := rearFlux_strictAnti_c hα₁ hμ₁ hpbar hc_pos hc_lt1 hG_diff hG_deriv hG_pbar hp
  have h1 : c ≤ μ₁ * rearFlux α₁ μ₁ pbar G 1 p / (2 * p) := min_le_right _ _
  have h2 : c / μ₁ * p ≤ (μ₁ * rearFlux α₁ μ₁ pbar G 1 p / (2 * p)) / μ₁ * p := by gcongr
  have h3 : (μ₁ * rearFlux α₁ μ₁ pbar G 1 p / (2 * p)) / μ₁ * p =
      rearFlux α₁ μ₁ pbar G 1 p / 2 := by
    have hp0 : p ≠ 0 := hp_pos.ne'; have hμ0 : μ₁ ≠ 0 := hμ₁.ne'; field_simp
  linarith

/-- **Large-speed positive shooting defect**: for every `p ∈ (0, pbar]`, there exists `c > 0`
such that `0 < shootingDefect α₁ μ₁ pbar G c p`. -/
theorem exists_shootingDefect_pos_of_large
    (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {p : ℝ} (hp : p ∈ Ioc 0 pbar) :
    ∃ c > 0, 0 < shootingDefect α₁ μ₁ pbar G c p := by
  obtain ⟨C₁, hC₁, hlin⟩ := rearFlux_le_linear hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar
  let c : ℝ := μ₁ * (√C₁ * (pbar - p) + 1) / p
  have hc_pos : 0 < c := by
    have hnn : 0 ≤ √C₁ * (pbar - p) := mul_nonneg (sqrt_nonneg C₁) (sub_nonneg.mpr hp.2)
    have hp_pos : 0 < p := hp.1
    dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  rw [shootingDefect_def]
  have hbound := hlin c hc_pos p hp
  have hcp : (c / μ₁) * p = √C₁ * (pbar - p) + 1 := by
    dsimp [c]; have hp0 : p ≠ 0 := hp.1.ne'; have hμ0 : μ₁ ≠ 0 := hμ₁.ne'; field_simp
  linarith

end ShootingDefectAPI


end Papers.arxiv_2412_08535
