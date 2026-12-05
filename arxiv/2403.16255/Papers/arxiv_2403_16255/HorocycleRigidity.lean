module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Mathlib.Analysis.Complex.Circle

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Papers.arxiv_2403_16255.HorocyclePeriodic
import Papers.arxiv_2403_16255.MobiusAutomorphisms
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Herglotz
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Unimodular Rigidity of Inner Functions on the Horocycle $\partial D(-1/2, 1/2) \setminus \{-1\}$

Removable-singularity quotient construction, $2$-periodic entire extension on $\mathbb{C}$,
Poisson–Jensen exponential growth bound on the vertical strip $1 \le \mathrm{Re}\,\zeta \le 3$,
and Phragmén–Lindelöf / Liouville rigidity for inner functions agreeing in modulus on the
punctured horocycle $\partial D(-1/2, 1/2) \setminus \{-1\}$, formalizing the core analytic engine
of Subsection 2.3 of Isabelle Chalendar and Jonathan R. Partington, *Phase retrieval on circles and
lines* (`arXiv:2403.16255`, `phase_mar27.tex`) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2403.16255».exists_circle_mul_eq_of_eqOn_sphere_neg_half`: if inner functions
  `I₁, I₂` satisfy `‖I₁ w‖ = ‖I₂ w‖` on `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}`, then
  `I₁ = c * I₂` on `Metric.ball (0 : ℂ) 1` for some `c : Circle`.

## Source correspondence

- Proof of Theorem 2.13 (`\label{thm:halfp}`, `phase_mar27.tex`, lines 540–574): zero-free
  $2$-periodic quotient on $\mathbb{C}_+$, entire periodic extension, Poisson–Jensen growth
  estimate, Phragmén–Lindelöf bound on vertical strips, and Liouville's theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

section HorocycleRigidity

private lemma convex_halfSpace_re_gt (a : ℝ) : Convex ℝ {ζ : ℂ | a < ζ.re} := by
  intro x hx y hy u v hu hv huv
  change a < x.re at hx; change a < y.re at hy; change a < (u • x + v • y).re
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; subst huv; linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : a * (u + v) < u * x.re + v * y.re := by
      nlinarith [mul_pos hu_pos (sub_pos.mpr hx), mul_nonneg hv (sub_pos.mpr hy).le]
    rwa [huv, mul_one] at h1

/-- If inner functions `I₁, I₂` on `Metric.ball (0 : ℂ) 1` have equal modulus at every point of the
punctured horocycle `Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}`, then `I₁ w = (c : ℂ) * I₂ w`
for all `w ∈ Metric.ball (0 : ℂ) 1` for some `c : Circle`. -/
theorem exists_circle_mul_eq_of_eqOn_sphere_neg_half
    {I₁ I₂ : ℂ → ℂ} (hI₁ : Complex.IsInnerFunction I₁) (hI₂ : Complex.IsInnerFunction I₂)
    (heq : ∀ w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}, ‖I₁ w‖ = ‖I₂ w‖) :
    ∃ c : Circle, ∀ w ∈ Metric.ball (0 : ℂ) 1, I₁ w = (c : ℂ) * I₂ w := by
  classical
  let S : Set ℂ := Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}
  have hS_ball : S ⊆ Metric.ball (0 : ℂ) 1 := fun _ hw ↦ mem_ball_of_mem_sphere_neg_half hw
  have hI₂_ev_ne_fn : ∀ w₀ ∈ Metric.ball (0 : ℂ) 1, ∀ᶠ w in 𝓝[≠] w₀, I₂ w ≠ 0 :=
    fun _ hw₀ ↦ inner_not_eventually_eq_zero hI₂ hw₀
  -- Construct the removable-singularity quotient `h` on `ball 0 1` with `I₁ = h * I₂` and `h ≠ 0`.
  have hloc_quot : ∀ w₀ ∈ Metric.ball (0 : ℂ) 1, ∃ g : ℂ → ℂ, AnalyticAt ℂ g w₀ ∧ g w₀ ≠ 0 ∧
      ∀ᶠ w in 𝓝 w₀, I₁ w = g w * I₂ w := by
    intro w₀ hw₀
    have h1_an := hI₁.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw₀)
    have h2_an := hI₂.differentiableOn.analyticAt (isOpen_ball.mem_nhds hw₀)
    obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ :=
      h1_an.analyticOrderAt_ne_top.mp (inner_analyticOrderAt_ne_top hI₁ hw₀)
    obtain ⟨g₂, hg₂_an, hg₂_ne, hg₂_eq⟩ :=
      h2_an.analyticOrderAt_ne_top.mp (inner_analyticOrderAt_ne_top hI₂ hw₀)
    have hord_eq : analyticOrderNatAt I₁ w₀ = analyticOrderNatAt I₂ w₀ :=
      analyticOrderAt_eq_of_eqOn_sphere_neg_half hI₁ hI₂ heq hw₀
    refine ⟨fun w ↦ g₁ w / g₂ w, hg₁_an.div hg₂_an hg₂_ne, div_ne_zero hg₁_ne hg₂_ne, ?_⟩
    filter_upwards [hg₁_eq, hg₂_eq, hg₂_an.continuousAt.eventually_ne hg₂_ne] with w h1 h2 hg2
    rw [h1, h2, hord_eq, smul_eq_mul, smul_eq_mul]
    field_simp [hg2]
  choose g_loc hg_an hg_ne hg_eq using hloc_quot
  let h : ℂ → ℂ := fun w ↦ if hw : w ∈ Metric.ball (0 : ℂ) 1 then g_loc w hw w else 0
  have hh_eq_loc : ∀ (w₀ : ℂ) (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1),
      ∀ᶠ w in 𝓝 w₀, h w = g_loc w₀ hw₀ w := by
    intro w₀ hw₀
    have hev_nhds : ∀ᶠ w in 𝓝 w₀, w ∈ Metric.ball (0 : ℂ) 1 ∧
        (∀ᶠ u in 𝓝 w, I₁ u = g_loc w₀ hw₀ u * I₂ u) ∧ AnalyticAt ℂ (g_loc w₀ hw₀) w :=
      Filter.Eventually.and (isOpen_ball.mem_nhds hw₀)
        ((hg_eq w₀ hw₀).eventually_nhds.and (hg_an w₀ hw₀).eventually_analyticAt)
    filter_upwards [hev_nhds] with w ⟨hw_ball, hg_w₀_nhds, hg_w₀_an_w⟩
    have hh_w : h w = g_loc w hw_ball w := dite_eq_left hw_ball
    rw [hh_w]
    have hI₂_u_ne := hI₂_ev_ne_fn w hw_ball
    rw [eventually_nhdsWithin_iff] at hI₂_u_ne
    have hev_u : ∀ᶠ u in 𝓝 w,
        I₁ u = g_loc w hw_ball u * I₂ u ∧ I₁ u = g_loc w₀ hw₀ u * I₂ u :=
      Filter.Eventually.and (hg_eq w hw_ball) hg_w₀_nhds
    have hlim_eq : ∀ᶠ u in 𝓝[≠] w, g_loc w₀ hw₀ u = g_loc w hw_ball u := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hev_u, hI₂_u_ne] with u ⟨hu1, hu2⟩ hu_ne huw
      exact mul_right_cancel₀ (hu_ne huw) (hu2.symm.trans hu1)
    exact tendsto_nhds_unique
      ((hg_an w hw_ball).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg_w₀_an_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hlim_eq)
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) 1) := fun w₀ hw₀ ↦
    (hg_an w₀ hw₀).congr (Filter.EventuallyEq.symm (hh_eq_loc w₀ hw₀))
  have hh_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, h w ≠ 0 := fun w hw ↦ by
    have : h w = g_loc w hw w := dite_eq_left hw
    rw [this]; exact hg_ne w hw
  have hI₁_eq_hI₂ : ∀ w ∈ Metric.ball (0 : ℂ) 1, I₁ w = h w * I₂ w := fun w hw ↦ by
    have h1 := (hg_eq w hw).self_of_nhds
    have h2 : h w = g_loc w hw w := dite_eq_left hw
    rw [h2]; exact h1
  -- Form the `2`-periodic entire function `Q` extending `q ζ := h (cayleyInv 0 1 ζ)`.
  let q : ℂ → ℂ := fun ζ ↦ h (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
  have hq_an : AnalyticOnNhd ℂ q {ζ : ℂ | 0 < ζ.re} := fun ζ hζ ↦
    (hh_an _ (mem_ball_zero_iff.mpr
      (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one hζ))).comp
      (Complex.analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one ζ hζ)
  have hcross := shift_two_cross_mul hI₁ hI₂ heq
  have hI₂_r := analyticOnNhd_comp_cayleyInv hI₂
  have hI₂_not_all0 : ∀ (a : ℝ), 0 ≤ a →
      ¬ (∀ z : ℂ, 0 < z.re → I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + (a : ℂ))) = 0) := by
    intro a ha hall
    have ha_re : 0 < ((1 : ℂ) + (a : ℂ)).re := by simp; linarith
    have hw_a : Complex.rightHalfPlaneCayleyInv 0 1 ((1 : ℂ) + (a : ℂ)) ∈
        Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one ha_re)
    have hball0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, I₂ w = 0 := by
      intro w hw
      refine (hI₂.differentiableOn.analyticOnNhd
        isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hw_a ?_ hw
      have hcont : ContinuousAt (fun v : ℂ ↦ Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ))
          (Complex.rightHalfPlaneCayleyInv 0 1 ((1 : ℂ) + (a : ℂ))) :=
        ((Complex.analyticOnNhd_rightHalfPlaneCayley 0 1 _ hw_a).continuousAt).sub
          continuousAt_const
      have hval : Complex.rightHalfPlaneCayley 0 1
          (Complex.rightHalfPlaneCayleyInv 0 1 ((1 : ℂ) + (a : ℂ))) - (a : ℂ) = 1 := by
        rw [Complex.rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
          (by intro h0; have := congrArg Complex.re h0; simp at this; linarith)]; ring
      have hev_w : ∀ᶠ v in 𝓝 (Complex.rightHalfPlaneCayleyInv 0 1 ((1 : ℂ) + (a : ℂ))),
          I₂ v = 0 := by
        filter_upwards [hcont.preimage_mem_nhds (hval ▸ Metric.ball_mem_nhds (1 : ℂ)
          (by norm_num : (0 : ℝ) < 1 / 2)), isOpen_ball.mem_nhds hw_a] with v hv hv_b
        have hre : 0 < (Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ)).re := by
          have hv' : Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ) ∈
              Metric.ball (Complex.rightHalfPlaneCayley 0 1
                (Complex.rightHalfPlaneCayleyInv 0 1 ((1 : ℂ) + (a : ℂ))) - (a : ℂ)) (1 / 2) :=
            hv
          rw [hval, mem_ball_iff_norm] at hv'
          have habs : |(Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ)).re - 1| < 1 / 2 :=
            lt_of_le_of_lt (by simpa [Complex.sub_re] using
              Complex.abs_re_le_norm (Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ) - 1)) hv'
          linarith [(abs_lt.mp habs).1]
        have h0' := hall _ hre
        have hvw : Complex.rightHalfPlaneCayleyInv 0 1
            ((Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ)) + (a : ℂ)) = v := by
          have : (Complex.rightHalfPlaneCayley 0 1 v - (a : ℂ)) + (a : ℂ) =
              Complex.rightHalfPlaneCayley 0 1 v := by ring
          rw [this, Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
            (Complex.one_add_ne_zero_of_mem_ball hv_b)]
        rwa [hvw] at h0'
      exact (hev_w.filter_mono nhdsWithin_le_nhds).frequently
    exact inner_analyticOrderAt_ne_top hI₂ (mem_ball_self zero_lt_one)
      (analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hball0))
  have hq_per : ∀ ζ : ℂ, 0 < ζ.re → q (ζ + 2) = q ζ := by
    have hprod_eq : ∀ ζ : ℂ, 0 < ζ.re →
        (q (ζ + 2) - q ζ) * (I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)) = 0 := by
      intro ζ hζ
      have hw1 : Complex.rightHalfPlaneCayleyInv 0 1 ζ ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one hζ)
      have hw2 : Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2) ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one
          (by simp; linarith))
      dsimp [q]
      calc (h (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) -
            h (Complex.rightHalfPlaneCayleyInv 0 1 ζ)) *
            (I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
              I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ))
          = (h (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
              I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2))) *
              I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ) -
            I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
              (h (Complex.rightHalfPlaneCayleyInv 0 1 ζ) *
                I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)) := by ring
        _ = I₁ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
              I₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ) -
            I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (ζ + 2)) *
              I₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ) := by
            rw [← hI₁_eq_hI₂ _ hw2, ← hI₁_eq_hI₂ _ hw1]
        _ = 0 := sub_eq_zero.mpr (hcross ζ hζ)
    intro ζ hζ
    have hdiff_an : AnalyticAt ℂ (fun z ↦ q (z + 2) - q z) ζ :=
      AnalyticAt.sub
        ((hq_an (ζ + 2) (by simp; linarith)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
        (hq_an ζ hζ)
    have hfac₁_an : AnalyticAt ℂ (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2))) ζ :=
      (hI₂_r (ζ + 2) (by simp; linarith)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    have hfac₂_an : AnalyticAt ℂ (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z)) ζ :=
      hI₂_r ζ hζ
    have hfac_an : AnalyticAt ℂ (fun z ↦
        I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z)) ζ :=
      hfac₁_an.mul hfac₂_an
    have hfac_ne0 : analyticOrderAt (fun z ↦
        I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z)) ζ ≠ ⊤ := by
      intro hord_top
      change analyticOrderAt ((fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2))) *
        (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z))) ζ = ⊤ at hord_top
      rw [analyticOrderAt_mul hfac₁_an hfac₂_an] at hord_top
      have htop_disj :
          analyticOrderAt (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2))) ζ = ⊤ ∨
          analyticOrderAt (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z)) ζ = ⊤ := by
        by_contra hneither
        push Not at hneither
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hneither.1
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hneither.2
        rw [← hm, ← hn, ← Nat.cast_add] at hord_top
        exact ENat.natCast_ne_top (m + n) hord_top
      rcases htop_disj with htop | htop
      · have hcomp_an : AnalyticOnNhd ℂ
            (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2))) {z : ℂ | 0 < z.re} :=
          fun z hz ↦ (hI₂_r (z + 2) (by simp; linarith [show 0 < z.re from hz])).comp_of_eq
            (analyticAt_id.add analyticAt_const) rfl
        exact hI₂_not_all0 2 (by norm_num) fun z hz ↦ by
          simpa using hcomp_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
            (convex_halfSpace_re_gt 0).isPreconnected hζ
            ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently hz
      · exact hI₂_not_all0 0 le_rfl fun z hz ↦ by
          simpa using hI₂_r.eqOn_zero_of_preconnected_of_frequently_eq_zero
            (convex_halfSpace_re_gt 0).isPreconnected hζ
            ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently hz
    have hmul_ev : ∀ᶠ z in 𝓝 ζ, (q (z + 2) - q z) *
        (I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z)) = 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ)
        hprod_eq
    have hord_mul_top : analyticOrderAt (fun z ↦ (q (z + 2) - q z) *
        (I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2)) *
          I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z))) ζ = ⊤ :=
      analyticOrderAt_eq_top.mpr hmul_ev
    change analyticOrderAt ((fun z ↦ q (z + 2) - q z) *
      (fun z ↦ I₂ (Complex.rightHalfPlaneCayleyInv 0 1 (z + 2)) *
        I₂ (Complex.rightHalfPlaneCayleyInv 0 1 z))) ζ = ⊤ at hord_mul_top
    rw [analyticOrderAt_mul hdiff_an hfac_an] at hord_mul_top
    have hdiff_top : analyticOrderAt (fun z ↦ q (z + 2) - q z) ζ = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfac_ne0
      rw [← hm, ← hn, ← Nat.cast_add] at hord_mul_top
      exact ENat.natCast_ne_top (m + n) hord_mul_top
    have hev_q : ∀ᶠ z in 𝓝 ζ, q (z + 2) - q z = 0 :=
      analyticOrderAt_eq_top.mp hdiff_top
    exact sub_eq_zero.mp hev_q.self_of_nhds
  have hq_shift_int : ∀ (ζ : ℂ) (m n : ℤ), 0 < ζ.re + 2 * (m : ℝ) →
      0 < ζ.re + 2 * (n : ℝ) → q (ζ + 2 * (m : ℂ)) = q (ζ + 2 * (n : ℂ)) := by
    have hstep : ∀ (w : ℂ) (d : ℕ), 0 < w.re → q (w + 2 * (d : ℂ)) = q w := by
      intro w d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hw
        have h1 : w + 2 * ((d + 1 : ℕ) : ℂ) = (w + 2 * (d : ℂ)) + 2 := by push_cast; ring
        rw [h1, hq_per _ (by simp; linarith [Nat.cast_nonneg (α := ℝ) d]), ih hw]
    intro ζ m n hm hn
    rcases le_or_gt n m with hnm | hmn
    · obtain ⟨d, rfl⟩ := Int.exists_add_of_le hnm
      have h1 : ζ + 2 * ((n + (d : ℤ) : ℤ) : ℂ) = (ζ + 2 * (n : ℂ)) + 2 * (d : ℂ) := by
        push_cast; ring
      rw [h1]; exact hstep _ d (by simpa using hn)
    · obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn.le
      have h1 : ζ + 2 * ((m + (d : ℤ) : ℤ) : ℂ) = (ζ + 2 * (m : ℂ)) + 2 * (d : ℂ) := by
        push_cast; ring
      rw [h1]; exact (hstep _ d (by simpa using hm)).symm
  let Q : ℂ → ℂ := fun ζ ↦ q (ζ + 2 * ((⌊(2 - ζ.re) / 2⌋ : ℤ) : ℂ))
  have hQ_eq_shift : ∀ (ζ : ℂ) (m : ℤ), 0 < ζ.re + 2 * (m : ℝ) →
      Q ζ = q (ζ + 2 * (m : ℂ)) := by
    intro ζ m hm; dsimp [Q]
    refine hq_shift_int ζ ⌊(2 - ζ.re) / 2⌋ m ?_ hm
    have hfl := Int.sub_one_lt_floor ((2 - ζ.re) / 2); linarith
  have hQ_diff : Differentiable ℂ Q := by
    intro ζ₀
    let m : ℤ := ⌊(3 - ζ₀.re) / 2⌋
    have hm0 : 1 < ζ₀.re + 2 * (m : ℝ) := by
      have := Int.sub_one_lt_floor ((3 - ζ₀.re) / 2); dsimp [m]; linarith
    have hev : Q =ᶠ[𝓝 ζ₀] fun ζ ↦ q (ζ + 2 * (m : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds ζ₀ (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ
      have hre : |ζ.re - ζ₀.re| < 1 / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - ζ₀))
          (mem_ball_iff_norm.mp hζ)
      exact hQ_eq_shift ζ m (by linarith [(abs_lt.mp hre).1])
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((hq_an (ζ₀ + 2 * (m : ℂ)) (by simp; linarith)).differentiableAt).comp ζ₀
      (differentiableAt_id.add (differentiableAt_const _))
  have hQ_per : ∀ ζ : ℂ, Q (ζ + 2) = Q ζ := by
    intro ζ
    let m : ℤ := ⌊(2 - ζ.re) / 2⌋
    have hm : 0 < ζ.re + 2 * (m : ℝ) := by
      have := Int.sub_one_lt_floor ((2 - ζ.re) / 2); dsimp [m]; linarith
    rw [hQ_eq_shift (ζ + 2) (m - 1) (by simp; linarith), hQ_eq_shift ζ m hm]
    congr 1; push_cast; ring
  have hQ_line1 : ∀ y : ℝ, ‖Q (1 + (y : ℂ) * Complex.I)‖ = 1 := by
    intro y
    have hfl : (⌊(2 - (1 + ((y : ℂ) * Complex.I).re)) / 2⌋ : ℤ) = 0 := by simp; norm_num
    have hQ1 : Q (1 + (y : ℂ) * Complex.I) = q (1 + (y : ℂ) * Complex.I) := by
      dsimp [Q]; rw [hfl]; simp
    rw [hQ1]
    let w := Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y : ℂ) * Complex.I)
    have hwS : w ∈ S := mem_sphere_neg_half_of_cayleyInv
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hS_ball hwS
    have hI₂_ev_ne := hI₂_ev_ne_fn w hw_ball
    obtain ⟨u_seq, hu_mem, hu_lim⟩ := tendsto_sphere_neg_half_punctured hwS
    have hu_nhds : Tendsto u_seq atTop (𝓝[≠] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun n ↦ (hu_mem n).2⟩
    have hev_nz : ∀ᶠ n in atTop, I₂ (u_seq n) ≠ 0 := hu_nhds.eventually hI₂_ev_ne
    have hlim1 : Tendsto (fun n ↦ ‖h (u_seq n)‖) atTop (𝓝 ‖h w‖) :=
      (continuous_norm.continuousAt.tendsto.comp ((hh_an w hw_ball).continuousAt.tendsto)).comp
        hu_lim
    have hev1 : ∀ᶠ n in atTop, ‖h (u_seq n)‖ = 1 := by
      filter_upwards [hev_nz] with n hnz
      have h1 := congrArg norm (hI₁_eq_hI₂ (u_seq n) (hS_ball (hu_mem n).1))
      rw [norm_mul, heq (u_seq n) (hu_mem n).1] at h1
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hnz)).mp h1.symm
    exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev1))
  have hQ_line3 : ∀ y : ℝ, ‖Q (3 + (y : ℂ) * Complex.I)‖ = 1 := by
    intro y
    have h1 : (3 : ℂ) + (y : ℂ) * Complex.I = (1 + (y : ℂ) * Complex.I) + 2 := by ring
    rw [h1, hQ_per, hQ_line1]
  -- Bound `‖h w‖ ≤ exp (C₀ / (1 - ‖w‖))` via Poisson on `log ‖h'‖` and Jensen on `I₂'`.
  obtain ⟨α, hα_ball, hI₂_α⟩ : ∃ α ∈ Metric.ball (0 : ℂ) 1, I₂ α ≠ 0 := by
    by_contra hall; push Not at hall
    exact inner_analyticOrderAt_ne_top hI₂ (mem_ball_self zero_lt_one)
      (analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hall))
  let I₁' : ℂ → ℂ := I₁ ∘ psiOmegaAlpha 1 α
  let I₂' : ℂ → ℂ := I₂ ∘ psiOmegaAlpha 1 α
  let h' : ℂ → ℂ := h ∘ psiOmegaAlpha 1 α
  have hI₁'_in : Complex.IsInnerFunction I₁' :=
    hI₁.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
  have hI₂'_in : Complex.IsInnerFunction I₂' :=
    hI₂.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
  have hI₂'_0 : I₂' 0 ≠ 0 := by
    dsimp only [I₂', Function.comp_apply]; rw [psiOmegaAlpha_apply]; simpa using hI₂_α
  have hh'_an : AnalyticOnNhd ℂ h' (Metric.ball (0 : ℂ) 1) := fun u hu ↦
    (hh_an _ (mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hu)).comp
      ((differentiableOn_psiOmegaAlpha_ball 1 hα_ball).analyticOnNhd isOpen_ball u hu)
  have hh'_nz : ∀ u ∈ Metric.ball (0 : ℂ) 1, h' u ≠ 0 := fun u hu ↦
    hh_nz _ (mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hu)
  have hfac' : ∀ u ∈ Metric.ball (0 : ℂ) 1, I₁' u = h' u * I₂' u := fun u hu ↦
    hI₁_eq_hI₂ _ (mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hu)
  have hsc_ball : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨Lh', hLh'_diff, hLh'_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    hsc_ball isOpen_ball hh'_an.differentiableOn
    (by rintro ⟨u, hu, hu0⟩; exact hh'_nz u hu hu0)
  have hLh'_re : ∀ u ∈ Metric.ball (0 : ℂ) 1, (Lh' u).re = Real.log ‖h' u‖ := fun u hu ↦ by
    have hnorm : Real.exp (Lh' u).re = ‖h' u‖ := by
      rw [← Complex.norm_exp]; exact congrArg norm (hLh'_exp hu)
    rw [← hnorm, Real.log_exp]
  let K₂ : ℝ := -Real.log ‖I₂' 0‖
  have hK₂_nn : 0 ≤ K₂ := by
    dsimp [K₂]; rw [Left.nonneg_neg_iff]
    exact Real.log_nonpos (norm_pos_iff.mpr hI₂'_0).le
      (hI₂'_in.norm_lt_one (mem_ball_self zero_lt_one)).le
  have hh'_ub : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖h' u‖ ≤ Real.exp (8 * K₂ / (1 - ‖u‖)) := by
    intro u hu
    have hu1 : 0 < 1 - ‖u‖ := by linarith [mem_ball_zero_iff.mp hu]
    let r₁ : ℝ := (1 + ‖u‖) / 2
    let r₂ : ℝ := (3 + ‖u‖) / 4
    have hr₁_gt : ‖u‖ < r₁ := by dsimp [r₁]; linarith
    have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hr₂_lt1 : r₂ < 1 := by dsimp [r₂]; linarith
    have hI₂'_an_r₂ : AnalyticOnNhd ℂ I₂' (Metric.closedBall (0 : ℂ) r₂) :=
      (hI₂'_in.differentiableOn.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr₂_lt1)
    have hfin_div : (MeromorphicOn.divisor I₂' (Metric.closedBall (0 : ℂ) r₂)).support.Finite :=
      (MeromorphicOn.divisor I₂' (Metric.closedBall (0 : ℂ) r₂)).finiteSupport
        (isCompact_closedBall 0 r₂)
    have hex_r : ∃ r ∈ Set.Ioo r₁ r₂, ∀ z ∈ Metric.sphere (0 : ℂ) r, I₂' z ≠ 0 := by
      by_contra hsub; push Not at hsub
      refine (Set.Ioo_infinite hr₁₂) ((hfin_div.image norm).subset fun r hr ↦ ?_)
      obtain ⟨z, hz, hz0⟩ := hsub r hr
      refine ⟨z, ?_, mem_sphere_zero_iff_norm.mp hz⟩
      have hz_cl : z ∈ Metric.closedBall (0 : ℂ) r₂ := by
        rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr.2.le
      rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hI₂'_an_r₂ hz_cl]
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
        (inner_analyticOrderAt_ne_top hI₂'_in (closedBall_subset_ball hr₂_lt1 hz_cl))
      have hm0 : m ≠ 0 := fun h0 ↦
        ((hI₂'_an_r₂ z hz_cl).analyticOrderAt_ne_zero.mpr hz0) (hm.symm.trans (by simp [h0]))
      rw [← hm]; exact Nat.cast_ne_zero.mpr hm0
    obtain ⟨r, hr_Ioo, hI₂'_sph⟩ := hex_r
    have hru : ‖u‖ < r := hr₁_gt.trans hr_Ioo.1
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg u) hru
    have hr_lt1 : r < 1 := hr_Ioo.2.trans hr₂_lt1
    have hLh'_cl : DiffContOnCl ℂ Lh' (Metric.ball (0 : ℂ) r) :=
      (hLh'_diff.mono (closedBall_subset_ball hr_lt1)).diffContOnCl_ball subset_rfl
    have hpois := congrArg Complex.re
      (hLh'_cl.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hru))
    have hcont_Lh' : ContinuousOn Lh' (Metric.sphere (0 : ℂ) |r|) :=
      hLh'_diff.continuousOn.mono (by
        rw [abs_of_pos hr_pos]; exact sphere_subset_ball hr_lt1)
    have hcont_pk : ContinuousOn (poissonKernel 0 u) (Metric.sphere (0 : ℂ) |r|) := by
      have heq_pk : poissonKernel 0 u = fun z ↦ (‖z‖ ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2 :=
        funext fun z ↦ by simp [poissonKernel_def]
      rw [heq_pk]
      refine ((continuous_norm.pow 2).sub continuous_const).continuousOn.div
        (((continuous_norm.comp_continuousOn (continuousOn_id.sub continuousOn_const)).pow 2))
        fun z hz h0 ↦ ?_
      have hzu : z = u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      rw [hzu, abs_of_pos hr_pos] at hz
      exact hru.ne (mem_sphere_zero_iff_norm.mp hz)
    have hint_pk : CircleIntegrable (poissonKernel 0 u • Lh') 0 r :=
      hcont_Lh'.circleIntegrable'.continuousOn_smul hcont_pk
    rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hint_pk] at hpois
    have hpk_bound : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
        (Complex.reCLM ((poissonKernel 0 u • Lh') z)) ≤
          (8 / (1 - ‖u‖)) * (-Real.log ‖I₂' z‖) := by
      intro z hz
      rw [abs_of_pos hr_pos] at hz
      have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzn ▸ hr_lt1)
      have hpk_le : poissonKernel 0 u z ≤ 8 / (1 - ‖u‖) := by
        simp only [poissonKernel_def, sub_zero, hzn]
        have hd : r - ‖u‖ ≤ ‖z - u‖ := by
          have := norm_sub_norm_le z u; rw [hzn] at this; exact this
        have hsq : r ^ 2 - ‖u‖ ^ 2 = (r - ‖u‖) * (r + ‖u‖) := by ring
        calc (r ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2
            ≤ ((r - ‖u‖) * (r + ‖u‖)) / (r - ‖u‖) ^ 2 := by
              rw [hsq]
              exact div_le_div_of_nonneg_left (mul_nonneg (by linarith [hru]) (by positivity))
                (sq_pos_of_pos (by linarith [hru])) (pow_le_pow_left₀ (by linarith [hru]) hd 2)
          _ = (r + ‖u‖) / (r - ‖u‖) := by
              have hne : r - ‖u‖ ≠ 0 := sub_ne_zero.mpr hru.ne'
              field_simp [hne]
          _ ≤ 8 / (1 - ‖u‖) := by
              rw [div_le_div_iff₀ (sub_pos.mpr hru) hu1]
              have hr1_lt : (1 + ‖u‖) / 2 < r := hr_Ioo.1
              have h1 : 1 - ‖u‖ < 2 * (r - ‖u‖) := by linarith
              have h2 : r + ‖u‖ < 2 := by linarith [mem_ball_zero_iff.mp hu, hr_lt1]
              calc (r + ‖u‖) * (1 - ‖u‖) ≤ 2 * (2 * (r - ‖u‖)) :=
                    mul_le_mul h2.le h1.le hu1.le (by positivity)
                _ ≤ 8 * (r - ‖u‖) := by linarith [sub_pos.mpr hru]
      have hlog_le : (Lh' z).re ≤ -Real.log ‖I₂' z‖ := by
        rw [hLh'_re z hz_ball]
        have hI₂z_pos : 0 < ‖I₂' z‖ := norm_pos_iff.mpr (hI₂'_sph z hz)
        have hdiv : ‖h' z‖ ≤ 1 / ‖I₂' z‖ := by
          rw [le_div_iff₀ hI₂z_pos, ← norm_mul, ← hfac' z hz_ball]
          exact (hI₁'_in.norm_lt_one hz_ball).le
        calc Real.log ‖h' z‖ ≤ Real.log (1 / ‖I₂' z‖) :=
              Real.log_le_log (norm_pos_iff.mpr (hh'_nz z hz_ball)) hdiv
          _ = -Real.log ‖I₂' z‖ := by rw [one_div, Real.log_inv]
      have hlog_nn : 0 ≤ -Real.log ‖I₂' z‖ := by
        rw [Left.nonneg_neg_iff]
        exact Real.log_nonpos (norm_pos_iff.mpr (hI₂'_sph z hz)).le (hI₂'_in.norm_lt_one hz_ball).le
      have hpk_nn : 0 ≤ poissonKernel 0 u z := by
        simp only [poissonKernel_def, sub_zero, hzn]
        exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg u) hru.le 2)) (sq_nonneg _)
      simp only [Complex.reCLM_apply]
      change ((poissonKernel 0 u z : ℝ) • Lh' z).re ≤ _
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact (mul_le_mul_of_nonneg_left hlog_le hpk_nn).trans
        (mul_le_mul_of_nonneg_right hpk_le hlog_nn)
    have hcont_logI₂ :
        ContinuousOn (fun z : ℂ ↦ -Real.log ‖I₂' z‖) (Metric.sphere (0 : ℂ) |r|) := by
      refine ContinuousOn.neg (ContinuousOn.log ?_ fun z hz ↦ ?_)
      · exact continuous_norm.comp_continuousOn
          (hI₂'_in.differentiableOn.continuousOn.mono (by
            rw [abs_of_pos hr_pos]; exact sphere_subset_ball hr_lt1))
      · rw [abs_of_pos hr_pos] at hz
        exact norm_ne_zero_iff.mpr (hI₂'_sph z hz)
    have hcont_re : ContinuousOn (fun z ↦ Complex.reCLM ((poissonKernel 0 u • Lh') z))
        (Metric.sphere (0 : ℂ) |r|) :=
      Complex.reCLM.continuous.comp_continuousOn (hcont_pk.smul hcont_Lh')
    have havg_le : Real.circleAverage (fun z ↦ Complex.reCLM ((poissonKernel 0 u • Lh') z)) 0 r ≤
        (8 / (1 - ‖u‖)) * Real.circleAverage (fun z ↦ -Real.log ‖I₂' z‖) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_smul]
      exact Real.circleAverage_mono hcont_re.circleIntegrable'
        (hcont_logI₂.const_mul (8 / (1 - ‖u‖))).circleIntegrable'
        (fun z hz ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hpk_bound z hz)
    have hI₂'_an_r : AnalyticOnNhd ℂ I₂' (Metric.closedBall (0 : ℂ) |r|) :=
      hI₂'_an_r₂.mono (closedBall_subset_closedBall
        (show |r| ≤ r₂ by rw [abs_of_pos hr_pos]; exact hr_Ioo.2.le))
    have hjensen := hI₂'_an_r.circleAverage_log_norm hI₂'_0
    have hsum_nn : 0 ≤ ∑ᶠ (w : ℂ),
        ((MeromorphicOn.divisor I₂' (Metric.closedBall (0 : ℂ) |r|) w : ℤ) : ℝ) *
          Real.log (r * ‖(0 : ℂ) - w‖⁻¹) := by
      refine finsum_nonneg fun w ↦ ?_
      by_cases hw_cl : w ∈ Metric.closedBall (0 : ℂ) |r|
      · by_cases hw0 : w = 0
        · subst hw0
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hI₂'_an_r hw_cl,
            (hI₂'_an_r 0 hw_cl).analyticOrderAt_eq_zero.mpr hI₂'_0]
          simp
        · have hdiv_nn : (0 : ℤ) ≤ MeromorphicOn.divisor I₂' (Metric.closedBall (0 : ℂ) |r|) w := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hI₂'_an_r hw_cl]
            simp
          have hnorm_le : ‖(0 : ℂ) - w‖ ≤ r := by
            rw [zero_sub, norm_neg]
            rw [mem_closedBall_zero_iff, abs_of_pos hr_pos] at hw_cl; exact hw_cl
          have hlog_ge : 0 ≤ Real.log (r * ‖(0 : ℂ) - w‖⁻¹) := by
            refine Real.log_nonneg ?_
            rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr (by simpa using hw0))]
            exact hnorm_le
          exact mul_nonneg (Int.cast_nonneg hdiv_nn) hlog_ge
      · simp [MeromorphicOn.divisor, hw_cl]
    have havg_log : Real.circleAverage (fun z ↦ -Real.log ‖I₂' z‖) 0 r ≤ K₂ := by
      have hneg : Real.circleAverage (fun z ↦ -Real.log ‖I₂' z‖) 0 r =
          -Real.circleAverage (fun z ↦ Real.log ‖I₂' z‖) 0 r := by
        simpa [neg_one_smul, Pi.neg_def] using
          (Real.circleAverage_smul (a := (-1 : ℝ)) (f := fun z ↦ Real.log ‖I₂' z‖))
      rw [hneg]; dsimp [K₂]; linarith [hjensen, hsum_nn]
    have hnorm_u : ‖h' u‖ = Real.exp (Lh' u).re := by
      rw [← Complex.norm_exp]; exact congrArg norm (hLh'_exp hu).symm
    rw [hnorm_u, ← hpois]
    refine Real.exp_le_exp.mpr (havg_le.trans ?_)
    have hmul : (8 / (1 - ‖u‖)) * Real.circleAverage (fun z ↦ -Real.log ‖I₂' z‖) 0 r ≤
        (8 / (1 - ‖u‖)) * K₂ := mul_le_mul_of_nonneg_left havg_log (by positivity)
    linarith [show (8 / (1 - ‖u‖)) * K₂ = 8 * K₂ / (1 - ‖u‖) by ring]
  let cα : ℝ := (1 - ‖α‖) / (4 * (1 + ‖α‖))
  have hcα_pos : 0 < cα := by
    dsimp [cα]; have := mem_ball_zero_iff.mp hα_ball; exact div_pos (by linarith) (by positivity)
  let C₀ : ℝ := 16 * K₂ / cα
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hh_ub : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ Real.exp (C₀ / (1 - ‖w‖)) := by
    intro w hw
    let u := psiOmegaAlpha 1 α w
    have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hw
    have hw_eq : h w = h' u := by
      dsimp only [h', u, Function.comp_apply]
      rw [psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall hw)]
    have hlow : cα * (1 - ‖w‖) ≤ 2 * (1 - ‖u‖) := by
      have h1 := one_sub_norm_psiOmegaAlpha_ge hα_ball hw
      have h2 : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
      nlinarith
    rw [hw_eq]
    refine (hh'_ub u hu_ball).trans (Real.exp_le_exp.mpr ?_)
    have hu1 : 0 < 1 - ‖u‖ := by linarith [mem_ball_zero_iff.mp hu_ball]
    have hw1 : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.mp hw]
    rw [div_le_div_iff₀ hu1 hw1]
    dsimp [C₀]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcα_pos]
    nlinarith [hK₂_nn]
  -- Apply Phragmén-Lindelöf on the vertical strip `1 ≤ ζ.re ≤ 3` and Liouville.
  have hstrip_le : ∀ ζ : ℂ, 1 ≤ ζ.re → ζ.re ≤ 3 → ‖Q ζ‖ ≤ 1 := by
    intro ζ hζ1 hζ3
    refine PhragmenLindelof.vertical_strip hQ_diff.diffContOnCl ?_
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) hζ1 hζ3
    · refine ⟨1 / 2, by linarith [Real.two_le_pi], 16 * C₀ + 1, ?_⟩
      rw [Asymptotics.isBigO_iff]
      refine ⟨Real.exp (8 * C₀), ?_⟩
      rw [Filter.eventually_inf_principal]
      refine Eventually.of_forall fun z hz ↦ ?_
      have hz_re1 : 1 < z.re := hz.1
      have hz_re3 : z.re < 3 := hz.2
      have hQz : Q z = q z := by simpa using hQ_eq_shift z 0 (by simp; linarith)
      let w := Complex.rightHalfPlaneCayleyInv 0 1 z
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr
          (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (by linarith))
      have hw1 : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.mp hw_ball]
      have h1z_ne : 1 + z ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      have hw_sq : 1 - ‖w‖ ^ 2 = 4 * z.re / ‖1 + z‖ ^ 2 := by
        have h1 : w = (1 - z) / (1 + z) := by
          dsimp [w]; simp [Complex.rightHalfPlaneCayleyInv_apply]
        rw [h1, norm_div, div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)).ne',
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
          Complex.one_im, Complex.sub_im]
        congr 1; ring
      have h1z_le : ‖1 + z‖ ≤ 4 + |z.im| := by
        calc ‖1 + z‖ ≤ |(1 + z).re| + |(1 + z).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ 4 + |z.im| := by
              simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
              rw [abs_of_pos (by linarith)]; linarith
      have hinv_le : 1 / (1 - ‖w‖) ≤ (4 + |z.im|) ^ 2 / 2 := by
        have h1 : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by
          nlinarith [mem_ball_zero_iff.mp hw_ball, norm_nonneg w]
        rw [div_le_div_iff₀ hw1 (by norm_num)]
        have hsq : ‖1 + z‖ ^ 2 ≤ (4 + |z.im|) ^ 2 := by gcongr
        have h2 : 4 ≤ 4 * z.re := by linarith
        rw [eq_div_iff (sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)).ne'] at hw_sq
        nlinarith [sq_nonneg (4 + |z.im|)]
      have hpoly_exp : C₀ * ((4 + |z.im|) ^ 2 / 2) ≤
          8 * C₀ + (16 * C₀ + 1) * Real.exp ((1 / 2) * |z.im|) := by
        have hexp1 : |z.im| ≤ 2 * Real.exp ((1 / 2) * |z.im|) := by
          have := Real.add_one_le_exp ((1 / 2) * |z.im|); linarith
        have hexp2 : |z.im| ^ 2 ≤ 16 * Real.exp ((1 / 2) * |z.im|) := by
          have h2 : |z.im| / 4 + 1 ≤ Real.exp (|z.im| / 4) := Real.add_one_le_exp (|z.im| / 4)
          have hsq : (|z.im| / 4 + 1) ^ 2 ≤ (Real.exp (|z.im| / 4)) ^ 2 := by gcongr
          rw [← Real.exp_nat_mul] at hsq
          have : (2 : ℝ) * (|z.im| / 4) = (1 / 2) * |z.im| := by ring
          push_cast at hsq; rw [this] at hsq
          nlinarith [abs_nonneg z.im]
        have h4 : (4 + |z.im|) ^ 2 / 2 = 8 + 4 * |z.im| + |z.im| ^ 2 / 2 := by ring
        rw [h4]
        nlinarith [Real.exp_pos ((1 / 2) * |z.im|)]
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, hQz]
      refine (hh_ub w hw_ball).trans (Real.exp_le_exp.mpr ?_)
      have h1 : C₀ / (1 - ‖w‖) = C₀ * (1 / (1 - ‖w‖)) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hinv_le hC₀_nn).trans hpoly_exp
    · have hre : z.re = 1 := hz
      have hz_eq : z = 1 + (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [hz_eq, hQ_line1]
    · have hre : z.re = 3 := hz
      have hz_eq : z = 3 + (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [hz_eq, hQ_line3]
  have hQ_bdd : ∀ ζ : ℂ, ‖Q ζ‖ ≤ 1 := by
    intro ζ
    let m : ℤ := ⌊(3 - ζ.re) / 2⌋
    have hm1 : 1 ≤ ζ.re + 2 * (m : ℝ) := by
      have := Int.sub_one_lt_floor ((3 - ζ.re) / 2); dsimp [m]; linarith
    have hm3 : ζ.re + 2 * (m : ℝ) ≤ 3 := by
      have := Int.floor_le ((3 - ζ.re) / 2); dsimp [m]; linarith
    have hshift_eq : Q ζ = Q (ζ + 2 * (m : ℂ)) := by
      rw [hQ_eq_shift ζ m (by linarith),
        hQ_eq_shift (ζ + 2 * (m : ℂ)) 0 (by simp; linarith), Int.cast_zero, mul_zero, add_zero]
    rw [hshift_eq]
    exact hstrip_le _ (by simp; linarith) (by simp; linarith)
  have hQ_const : ∀ ζ : ℂ, Q ζ = Q 1 := fun ζ ↦
    hQ_diff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨w, rfl⟩; exact hQ_bdd w⟩) ζ 1
  have hQ1_norm : ‖Q 1‖ = 1 := by simpa using hQ_line1 0
  refine ⟨⟨Q 1, mem_sphere_zero_iff_norm.mpr hQ1_norm⟩, fun w hw ↦ ?_⟩
  let ζ := Complex.rightHalfPlaneCayley 0 1 w
  have hζ_re : 0 < ζ.re := Complex.re_rightHalfPlaneCayley_gt (σ₀ := 0) zero_lt_one hw
  have hQζ : Q ζ = q ζ := by simpa using hQ_eq_shift ζ 0 (by simpa using hζ_re)
  have hqζ : q ζ = h w := by
    dsimp [q, ζ]; rw [Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
      (Complex.one_add_ne_zero_of_mem_ball hw)]
  rw [hI₁_eq_hI₂ w hw, ← hqζ, ← hQζ, hQ_const ζ]


end HorocycleRigidity

end Papers.arxiv_2403_16255
