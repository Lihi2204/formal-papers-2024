module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.Trapping
public import PaperLib.Analysis.ODE.PlanarNodeDichotomy
public import PaperLib.Analysis.ODE.PlanarSaddleManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Asymptotics and Node Dichotomy at `(u_+, 0)`

Threshold analysis at the stable equilibrium `(u_+, 0)`: non-existence of monotone travelling waves
below the linear stability threshold `\epsilon_0(\delta)`, slope confinement between `\chi_-` and
`\chi_+`, unique asymptotic slope `-\epsilon_0(\delta)/(2\delta)` at threshold, existence of the
`C^1` side manifold invariant curve tangent to `\chi_-` for `\epsilon > \epsilon_0(\delta)`,
the `PlanarNodeDichotomy` classification into main and side directions, and local uniqueness along
the side manifold.

## Main declarations

- `phaseProfile_eqOn_Icc_of_ode`
- `no_monotoneTW_below_linearThreshold`
- `eventually_slope_in_Ioo_of_ge_linearThreshold`
- `approaches_at_linearThreshold`
- `exists_sideCurve_near_uPlus`
- `approaches_main_or_side_of_gt_linearThreshold`
- `not_both_approachesMain_and_approachesSide`
- `approachesMain_of_eventually_slope_gt_chiMinus`
- `eventuallyEq_sideCurve_of_approachesSide`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (arXiv:2408.14631):
  - `(\ref{e0})`, `(\ref{eigs})`: `no_monotoneTW_below_linearThreshold`,
    `approaches_at_linearThreshold`, `exists_sideCurve_near_uPlus`,
    `approaches_main_or_side_of_gt_linearThreshold`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section PhaseODEUniqueness

/-- Two differentiable solutions `W₁, W₂` of the autonomous phase-plane ODE
`W'(v) = (-\epsilon r_\alpha(W) + g(v)) / (\delta W)` on `[a, b]` with `W_i < 0` on `[a, b]`
that agree at `a` (respectively `b`) agree on all of `[a, b]`. -/
theorem phaseProfile_eqOn_Icc_of_ode {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {uPlus uMinus α δ ε a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b) {W₁ W₂ : ℝ → ℝ}
    (hW₁_d : ∀ x ∈ Icc a b, DifferentiableAt ℝ W₁ x ∧
      W₁ x * deriv W₁ x = (-ε * rosenauFlux α (W₁ x) + reactionG f uPlus uMinus x) / δ)
    (hW₂_d : ∀ x ∈ Icc a b, DifferentiableAt ℝ W₂ x ∧
      W₂ x * deriv W₂ x = (-ε * rosenauFlux α (W₂ x) + reactionG f uPlus uMinus x) / δ)
    (hW₁_neg : ∀ x ∈ Icc a b, W₁ x < 0) (hW₂_neg : ∀ x ∈ Icc a b, W₂ x < 0)
    (heq : W₁ a = W₂ a ∨ W₁ b = W₂ b) : EqOn W₁ W₂ (Icc a b) := by
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Iio (0 : ℝ)
  have hΩ_conv : Convex ℝ Ω := convex_univ.prod (convex_Iio 0)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((1 : ℝ), (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / (δ * p.2))
  have hΦ_cd : ContDiffOn ℝ 1 Φ Ω := by
    refine contDiffOn_const.prodMk ?_
    have hnum : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ -ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) Ω :=
      ((contDiff_const.mul ((contDiff_rosenauFlux α).of_le (by norm_num) |>.comp
        contDiff_snd)).add ((contDiff_reactionG hf uPlus uMinus).of_le (by norm_num) |>.comp
        contDiff_fst)).contDiffOn
    have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ δ * p.2) Ω :=
      (contDiff_const.mul contDiff_snd).contDiffOn
    exact hnum.div hden fun p hp ↦ mul_ne_zero hδ.ne' (ne_of_lt hp.2)
  have hlip : LocallyLipschitzOn Ω Φ := ContDiffOn.locallyLipschitzOn hΩ_conv hΦ_cd
  have mk_sol : ∀ {W : ℝ → ℝ},
      (∀ x ∈ Icc a b, DifferentiableAt ℝ W x ∧
        W x * deriv W x = (-ε * rosenauFlux α (W x) + reactionG f uPlus uMinus x) / δ) →
      (∀ x ∈ Icc a b, W x < 0) →
      ODE.IsLocalODESolIcc Φ Ω a b (fun x ↦ (x, W x)) := fun {W} hWd hWneg ↦ by
    refine ⟨hab, fun x hx ↦ ⟨mem_univ x, hWneg x hx⟩, fun x hx ↦ ?_⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hW_ne : W x ≠ 0 := (hWneg x hx).ne
    have h2 : HasDerivAt W
        ((-ε * rosenauFlux α (W x) + reactionG f uPlus uMinus x) / (δ * W x)) x := by
      have heq_d : deriv W x =
          (-ε * rosenauFlux α (W x) + reactionG f uPlus uMinus x) / (δ * W x) := by
        have hspec := (hWd x hx).2
        field_simp [hδ.ne', hW_ne] at hspec ⊢
        linarith
      rw [← heq_d]
      exact (hWd x hx).1.hasDerivAt
    exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt
  have hs₁ := mk_sol hW₁_d hW₁_neg
  have hs₂ := mk_sol hW₂_d hW₂_neg
  have hpair : EqOn (fun x ↦ (x, W₁ x)) (fun x ↦ (x, W₂ x)) (Icc a b) := by
    rcases heq with ha | hb
    · exact ODE.eqOn_Icc_of_locallyLipschitzOn_left hlip hs₁ hs₂ (Prod.ext rfl ha)
    · exact ODE.eqOn_Icc_of_locallyLipschitzOn_right hlip hs₁ hs₂ (Prod.ext rfl hb)
  intro x hx
  exact congrArg Prod.snd (hpair hx)

end PhaseODEUniqueness

section ThresholdAndSlopeConfinement

private lemma wave_slope_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (ζ : ℝ) :
    HasDerivAt (fun t ↦ deriv v t / (v t - uPlus))
      (-(ε / δ) * (1 / (1 + deriv v ζ ^ 2) ^ α) * (deriv v ζ / (v ζ - uPlus)) +
        reactionG f uPlus uMinus (v ζ) / (δ * (v ζ - uPlus)) -
        (deriv v ζ / (v ζ - uPlus)) ^ 2) ζ := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv1 : Differentiable ℝ v := hv_sol.1.differentiable (by norm_num)
  have hv2 : Differentiable ℝ (deriv v) := hv_sol.1.differentiable_deriv_two
  have hmem := wave_mem_Ioo hf hf_pos hu hδ hv ζ
  have hv_ne : v ζ - uPlus ≠ 0 := (sub_pos.mpr hmem.1).ne'
  have hd1 : HasDerivAt (fun t ↦ v t - uPlus) (deriv v ζ) ζ :=
    ((hv1 ζ).hasDerivAt).sub_const uPlus
  have hdd_eq : deriv (deriv v) ζ =
      (-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ := by
    have hspec := hv_sol.2.2.2.2 ζ
    rw [rosenauFlux_apply]
    field_simp [hδ.ne'] at hspec ⊢
    linarith
  have hd2 : HasDerivAt (deriv v)
      ((-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ) ζ := by
    rw [← hdd_eq]; exact (hv2 ζ).hasDerivAt
  refine (hd2.div hd1 hv_ne).congr_deriv ?_
  rw [rosenauFlux_apply]
  field_simp [hv_ne, hδ.ne']

private lemma wave_slope_upper_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) {η : ℝ} (hη : 0 < η) :
    ∃ Z₀ : ℝ, ∀ ζ ≥ Z₀,
      deriv (fun t ↦ deriv v t / (v t - uPlus)) ζ ≤
        -((deriv v ζ / (v ζ - uPlus)) ^ 2 + (ε / δ) * (deriv v ζ / (v ζ - uPlus)) -
          deriv (reactionG f uPlus uMinus) uPlus / δ - η) := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_at : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uPlus) uPlus := by
    rw [deriv_reactionG hf1]
    exact hasDerivAt_reactionG hf1 uPlus uMinus uPlus
  have hslope_g : Tendsto (fun u ↦ reactionG f uPlus uMinus u / (u - uPlus)) (𝓝[≠] uPlus)
      (𝓝 (deriv (reactionG f uPlus uMinus) uPlus)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hg_at).congr'
      (eventually_of_mem self_mem_nhdsWithin fun u _ ↦ ?_)
    rw [slope_def_field, reactionG_uPlus hu.ne, sub_zero]
  have hv_nhds : Tendsto v atTop (𝓝[≠] uPlus) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_sol.2.2.2.1
      (Eventually.of_forall fun ζ ↦ (wave_mem_Ioo hf hf_pos hu hδ hv ζ).1.ne')
  have hlim : Tendsto (fun ζ ↦ reactionG f uPlus uMinus (v ζ) / (δ * (v ζ - uPlus))) atTop
      (𝓝 (deriv (reactionG f uPlus uMinus) uPlus / δ)) := by
    have h1 := (hslope_g.comp hv_nhds).div_const δ
    refine h1.congr fun ζ ↦ ?_
    rw [Function.comp_apply, div_div, mul_comm (v ζ - uPlus) δ]
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by linarith :
      deriv (reactionG f uPlus uMinus) uPlus / δ <
        deriv (reactionG f uPlus uMinus) uPlus / δ + η)))
  refine ⟨Z₀, fun ζ hζ ↦ ?_⟩
  rw [(wave_slope_hasDerivAt hf hf_pos hu hδ hv ζ).deriv]
  have hmem := wave_mem_Ioo hf hf_pos hu hδ hv ζ
  have hq_neg : deriv v ζ / (v ζ - uPlus) < 0 :=
    div_neg_of_neg_of_pos (deriv_wave_neg hf hf_pos hu hδ hv ζ) (sub_pos.mpr hmem.1)
  have hpow_ge : (1 : ℝ) ≤ (1 + deriv v ζ ^ 2) ^ α :=
    Real.one_le_rpow (by linarith [sq_nonneg (deriv v ζ)]) hα
  have hinv_le : 1 / (1 + deriv v ζ ^ 2) ^ α ≤ 1 :=
    div_le_one_of_le₀ hpow_ge (by positivity)
  have hterm1 : -(ε / δ) * (1 / (1 + deriv v ζ ^ 2) ^ α) * (deriv v ζ / (v ζ - uPlus)) ≤
      -(ε / δ) * (deriv v ζ / (v ζ - uPlus)) := by
    have hneg_q : 0 ≤ -(deriv v ζ / (v ζ - uPlus)) := by linarith
    have hc : 0 ≤ ε / δ := div_nonneg hε hδ.le
    have hmul := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hc hneg_q)
    linarith
  have hterm2 := (hZ₀ ζ hζ).le
  linarith

/-- No monotone travelling wave exists below the linear stability threshold
`\epsilon < \epsilon_0(\delta)`. -/
theorem no_monotoneTW_below_linearThreshold {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hlt : ε < linearThreshold f uPlus uMinus δ) :
    ¬ IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  intro h
  obtain ⟨v, hv⟩ := isMonotoneTravellingWave_iff.mp h
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hlin_sq : (linearThreshold f uPlus uMinus δ) ^ 2 = 4 * δ * a := by
    rw [linearThreshold_def]
    calc (2 * Real.sqrt δ * Real.sqrt a) ^ 2
        = 4 * (Real.sqrt δ) ^ 2 * (Real.sqrt a) ^ 2 := by ring
      _ = 4 * δ * a := by rw [Real.sq_sqrt hδ.le, Real.sq_sqrt ha.le]
  have hε_sq : ε ^ 2 < 4 * δ * a := by nlinarith
  set gap : ℝ := a / δ - (ε / (2 * δ)) ^ 2
  have hgap : 0 < gap := by
    have : 4 * δ ^ 2 * gap = 4 * δ * a - ε ^ 2 := by
      dsimp only [gap]; field_simp [hδ.ne']; ring
    have hprod : 0 < 4 * δ ^ 2 * gap := by linarith
    nlinarith [sq_pos_of_pos hδ]
  set η : ℝ := gap / 2
  have hη : 0 < η := half_pos hgap
  set c : ℝ := Real.sqrt (gap / 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (half_pos hgap)
  have hc2 : c ^ 2 = gap - η := by
    rw [Real.sq_sqrt (half_pos hgap).le]; dsimp only [η]; ring
  obtain ⟨Z₀, hZ₀⟩ := wave_slope_upper_bound hf hf_pos hu hα hδ hε hv hη
  let q : ℝ → ℝ := fun t ↦ deriv v t / (v t - uPlus)
  let θ : ℝ → ℝ := fun t ↦ Real.arctan ((q t + ε / (2 * δ)) / c)
  have hq_diff : ∀ t : ℝ, DifferentiableAt ℝ q t := fun t ↦
    (wave_slope_hasDerivAt hf hf_pos hu hδ hv t).differentiableAt
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ ((deriv q t / c) /
      (1 + ((q t + ε / (2 * δ)) / c) ^ 2)) t := fun t ↦ by
    have harg : HasDerivAt (fun s ↦ (q s + ε / (2 * δ)) / c) (deriv q t / c) t :=
      (((hq_diff t).hasDerivAt).add_const (ε / (2 * δ))).div_const c
    exact ((Real.hasDerivAt_arctan _).comp t harg).congr_deriv (by ring)
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hθ_le : ∀ t ≥ Z₀, deriv θ t ≤ -c := fun t ht ↦ by
    rw [(hθ_deriv t).deriv]
    have hq_le := hZ₀ t ht
    have hcomp : q t ^ 2 + (ε / δ) * q t - deriv (reactionG f uPlus uMinus) uPlus / δ - η =
        (q t + ε / (2 * δ)) ^ 2 + c ^ 2 := by
      have ha_eq : deriv (reactionG f uPlus uMinus) uPlus = -a := by dsimp only [a]; ring
      rw [hc2, ha_eq]
      dsimp only [gap, η]
      ring
    have hq_le' : deriv q t ≤ -((q t + ε / (2 * δ)) ^ 2 + c ^ 2) := by
      simpa only [q, hcomp] using hq_le
    have hden_pos : 0 < (q t + ε / (2 * δ)) ^ 2 + c ^ 2 := by positivity
    have heq : (deriv q t / c) / (1 + ((q t + ε / (2 * δ)) / c) ^ 2) =
        c * deriv q t / ((q t + ε / (2 * δ)) ^ 2 + c ^ 2) := by
      field_simp [hc.ne']; ring
    rw [heq, div_le_iff₀ hden_pos]
    nlinarith
  set Z₁ : ℝ := Z₀ + (Real.pi / c + 1)
  have hlt_Z : Z₀ < Z₁ := by dsimp only [Z₁]; linarith [div_pos Real.pi_pos hc]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope θ (deriv θ) hlt_Z hθ_cont.continuousOn
    fun t _ ↦ ((hθ_deriv t).differentiableAt).hasDerivAt
  have hderiv_ξ : deriv θ ξ ≤ -c := hθ_le ξ hξ.1.le
  have hslope_le : (θ Z₁ - θ Z₀) / (Z₁ - Z₀) ≤ -c := hξ_eq ▸ hderiv_ξ
  have hsub : Z₁ - Z₀ = Real.pi / c + 1 := by dsimp only [Z₁]; ring
  have hprod : θ Z₁ - θ Z₀ ≤ -c * (Real.pi / c + 1) := by
    have hpos : 0 < Z₁ - Z₀ := sub_pos.mpr hlt_Z
    nlinarith [(div_le_iff₀ hpos).mp hslope_le]
  have hc_mul : -c * (Real.pi / c + 1) = -Real.pi - c := by
    field_simp [hc.ne']; ring
  have hhi := Real.arctan_lt_pi_div_two ((q Z₀ + ε / (2 * δ)) / c)
  have hlo := Real.neg_pi_div_two_lt_arctan ((q Z₁ + ε / (2 * δ)) / c)
  linarith

private lemma eventually_stay_above_of_deriv_quad_neg {q : ℝ → ℝ} {L m κ Z₀ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hq_diff : ∀ t : ℝ, DifferentiableAt ℝ q t)
    (hq_bd : ∀ t ≥ Z₀, q t ≤ L → deriv q t ≤ -κ * (1 + q t ^ 2) - m) :
    ∀ t ≥ Z₀, L < q t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_ge, ht₀_le⟩ := hnot
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun s ↦ (hq_diff s).continuousAt
  have hstay : ∀ t ≥ t₀, q t ≤ L := fun t ht ↦ by
    by_contra hgt
    push Not at hgt
    let S : Set ℝ := {s ∈ Icc t₀ t | L < q s}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hgt⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    set s₁ : ℝ := sInf S
    have hs₁_ge : t₀ ≤ s₁ := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have hs₁_le : s₁ ≤ t := csInf_le hS_bdd ⟨⟨ht, le_rfl⟩, hgt⟩
    have hq_le_s₁ : q s₁ ≤ L := by
      rcases eq_or_lt_of_le hs₁_ge with heq | hs₁_gt
      · rw [← heq]; exact ht₀_le
      · by_contra hgt1
        push Not at hgt1
        have hnhds : ∀ᶠ s in 𝓝 s₁, L < q s :=
          hq_cont.continuousAt.eventually (Ioi_mem_nhds hgt1)
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨r, hr, hball⟩ := hnhds
        set u : ℝ := max t₀ (s₁ - r / 2)
        have hu_mem : u ∈ S := by
          refine ⟨⟨le_max_left _ _, (max_le hs₁_ge (by linarith)).trans hs₁_le⟩, hball ?_⟩
          rw [Real.dist_eq, abs_lt]
          have hu_le : u ≤ s₁ := max_le hs₁_gt.le (by linarith)
          exact ⟨by linarith [le_max_right t₀ (s₁ - r / 2)], by linarith⟩
        have hle := csInf_le hS_bdd hu_mem
        have : u < s₁ := max_lt hs₁_gt (by linarith)
        linarith
    have hderiv_neg : deriv q s₁ < 0 := by
      have h1 := hq_bd s₁ (ht₀_ge.trans hs₁_ge) hq_le_s₁
      have h2 : 0 ≤ κ * (1 + q s₁ ^ 2) := by positivity
      linarith
    have hq_ev : ∀ᶠ s in 𝓝[>] s₁, q s ≤ L := by
      have hslope : Tendsto (slope q s₁) (𝓝[>] s₁) (𝓝 (deriv q s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hq_diff s₁).hasDerivAt).mono_left
          (nhdsWithin_mono s₁ fun _ hs ↦ ne_of_gt hs)
      filter_upwards [self_mem_nhdsWithin, hslope.eventually (Iio_mem_nhds hderiv_neg)] with
        s hs hlt
      rw [slope_def_field] at hlt
      have hsub : 0 < s - s₁ := sub_pos.mpr hs
      have hlt' : q s - q s₁ < 0 :=
        (div_neg_iff.mp hlt).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
      linarith
    obtain ⟨b, hb_gt, hb_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hq_ev
    obtain ⟨u, huS, hu_lt⟩ : ∃ u ∈ S, u < b := by
      by_contra hnone
      simp only [not_exists, not_and, not_lt] at hnone
      have : b ≤ s₁ := le_csInf hS_ne hnone
      linarith [mem_Ioi.mp hb_gt]
    have hu_ge : s₁ ≤ u := csInf_le hS_bdd huS
    have hu_ne : u ≠ s₁ := fun heq ↦ by rw [heq] at huS; linarith [huS.2]
    exact huS.2.not_ge (hb_le ⟨lt_of_le_of_ne hu_ge hu_ne.symm, hu_lt⟩)
  let θ : ℝ → ℝ := fun t ↦ Real.arctan (q t)
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (deriv q t / (1 + q t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_arctan _).comp t (hq_diff t).hasDerivAt).congr_deriv (by ring)
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hθ_le : ∀ t ≥ t₀, deriv θ t ≤ -κ := fun t ht ↦ by
    rw [(hθ_deriv t).deriv]
    have hbd := hq_bd t (ht₀_ge.trans ht) (hstay t ht)
    have hden : 0 < 1 + q t ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    linarith
  set t₁ : ℝ := t₀ + (Real.pi / κ + 1)
  have hlt_t : t₀ < t₁ := by dsimp only [t₁]; linarith [div_pos Real.pi_pos hκ]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope θ (deriv θ) hlt_t hθ_cont.continuousOn
    fun t _ ↦ ((hθ_deriv t).differentiableAt).hasDerivAt
  have hderiv_ξ : deriv θ ξ ≤ -κ := hθ_le ξ hξ.1.le
  have hslope_le : (θ t₁ - θ t₀) / (t₁ - t₀) ≤ -κ := hξ_eq ▸ hderiv_ξ
  have hsub : t₁ - t₀ = Real.pi / κ + 1 := by dsimp only [t₁]; ring
  have hprod : θ t₁ - θ t₀ ≤ -κ * (Real.pi / κ + 1) := by
    have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt_t
    nlinarith [(div_le_iff₀ hpos).mp hslope_le]
  have hκ_mul : -κ * (Real.pi / κ + 1) = -Real.pi - κ := by
    field_simp [hκ.ne']; ring
  have hhi := Real.arctan_lt_pi_div_two (q t₀)
  have hlo := Real.neg_pi_div_two_lt_arctan (q t₁)
  linarith

private lemma eventually_lt_of_ge_deriv_neg {q : ℝ → ℝ} {R m Z₀ : ℝ}
    (_hR : R < 0) (hm : 0 < m) (hq_neg : ∀ t : ℝ, q t < 0)
    (hq_diff : ∀ t : ℝ, DifferentiableAt ℝ q t)
    (hq_bd : ∀ t ≥ Z₀, R ≤ q t → deriv q t ≤ -m) :
    ∀ᶠ t in atTop, q t < R := by
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun s ↦ (hq_diff s).continuousAt
  have h_ex : ∃ t₀ ≥ Z₀, q t₀ < R := by
    by_contra hnone
    push Not at hnone
    set t₁ : ℝ := Z₀ + (-R / m + 1)
    have hlt : Z₀ < t₁ := by
      have : 0 ≤ -R / m := div_nonneg (by linarith) hm.le
      dsimp only [t₁]; linarith
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope q (deriv q) hlt hq_cont.continuousOn
      fun t _ ↦ (hq_diff t).hasDerivAt
    have hderiv_ξ : deriv q ξ ≤ -m := hq_bd ξ hξ.1.le (hnone ξ (hξ.1.le))
    have hslope_le : (q t₁ - q Z₀) / (t₁ - Z₀) ≤ -m := hξ_eq ▸ hderiv_ξ
    have hsub : t₁ - Z₀ = -R / m + 1 := by dsimp only [t₁]; ring
    have hpos : 0 < t₁ - Z₀ := sub_pos.mpr hlt
    have hprod : q t₁ - q Z₀ ≤ -m * (-R / m + 1) := by
      nlinarith [(div_le_iff₀ hpos).mp hslope_le]
    have hm_mul : -m * (-R / m + 1) = R - m := by
      field_simp [hm.ne']; ring
    have h1 := hnone t₁ hlt.le
    have h2 := hq_neg Z₀
    linarith
  obtain ⟨t₀, ht₀_ge, ht₀_lt⟩ := h_ex
  refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
  by_contra hge
  push Not at hge
  let S : Set ℝ := {s ∈ Icc t₀ t | R ≤ q s}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  set s₁ : ℝ := sInf S
  have hs₁_ge : t₀ ≤ s₁ := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have hs₁_le : s₁ ≤ t := csInf_le hS_bdd ⟨⟨ht, le_rfl⟩, hge⟩
  have hq_ge_s₁ : R ≤ q s₁ := by
    by_contra hlt1
    push Not at hlt1
    have hnhds : ∀ᶠ s in 𝓝 s₁, q s < R := hq_cont.continuousAt.eventually (Iio_mem_nhds hlt1)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    obtain ⟨u, huS, hu_lt⟩ : ∃ u ∈ S, u < s₁ + r := by
      by_contra hnone
      simp only [not_exists, not_and, not_lt] at hnone
      have : s₁ + r ≤ s₁ := le_csInf hS_ne hnone
      linarith
    have hu_ge : s₁ ≤ u := csInf_le hS_bdd huS
    have hdist : dist u s₁ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]
      linarith
    exact (hball hdist).not_ge huS.2
  have hs₁_pos : t₀ < s₁ := lt_of_le_of_ne hs₁_ge fun heq ↦ by
    rw [← heq] at hq_ge_s₁; linarith
  have hderiv_neg : deriv q s₁ < 0 := by linarith [hq_bd s₁ (ht₀_ge.trans hs₁_ge) hq_ge_s₁]
  have hslope : Tendsto (slope q s₁) (𝓝[<] s₁) (𝓝 (deriv q s₁)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hq_diff s₁).hasDerivAt).mono_left
      (nhdsWithin_mono s₁ fun _ hs ↦ ne_of_lt hs)
  obtain ⟨s, hss, hs_mem⟩ := ((hslope.eventually (Iio_mem_nhds hderiv_neg)).and
    (Ioo_mem_nhdsLT hs₁_pos)).exists
  rw [slope_def_field] at hss
  have hsub : s - s₁ < 0 := sub_neg.mpr hs_mem.2
  have hpos : 0 < q s - q s₁ :=
    (div_neg_iff.mp hss).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
  have hs_lt_s₁ : s < s₁ := hs_mem.2
  have hs_nS : s ∉ S := fun hsS ↦ hs_lt_s₁.not_ge (csInf_le hS_bdd hsS)
  have hs_Icc : s ∈ Icc t₀ t := ⟨hs_mem.1.le, hs_lt_s₁.le.trans hs₁_le⟩
  have hqs_lt : q s < R := by
    by_contra h
    exact hs_nS ⟨hs_Icc, not_lt.mp h⟩
  linarith

/-- For `\epsilon \ge \epsilon_0(\delta)`, the asymptotic slope `v'(\zeta) / (v(\zeta) - u_+)` of
any monotone travelling wave eventually lies inside `(L, R)` for any `L < \chi_-` and
`\chi_+ < R < 0`. -/
theorem eventually_slope_in_Ioo_of_ge_linearThreshold {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε L R : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hε : linearThreshold f uPlus uMinus δ ≤ ε) (hL : L < chiMinus f uPlus uMinus δ ε)
    (hR_gt : chiPlus f uPlus uMinus δ ε < R) (hR_neg : R < 0) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    ∀ᶠ ζ in atTop, deriv v ζ / (v ζ - uPlus) ∈ Ioo L R := by
  have hε_pos : 0 < ε := (linearThreshold_pos hf hf_pos hu hδ).trans_le hε
  set χm := chiMinus f uPlus uMinus δ ε
  set χp := chiPlus f uPlus uMinus δ ε
  have hχm_le : χm ≤ χp := chiMinus_le_chiPlus f uPlus uMinus δ ε
  have hsum : χm + χp = -ε / δ := chiMinus_add_chiPlus f uPlus uMinus δ ε
  have hprod : χm * χp = -deriv (reactionG f uPlus uMinus) uPlus / δ :=
    chiMinus_mul_chiPlus hf hf_pos hu hδ hε
  have hpoly : ∀ s : ℝ, s ^ 2 + (ε / δ) * s - deriv (reactionG f uPlus uMinus) uPlus / δ =
      (s - χm) * (s - χp) := fun s ↦ by
    have h1 : (s - χm) * (s - χp) = s ^ 2 - (χm + χp) * s + χm * χp := by ring
    rw [h1, hsum, hprod]; ring
  set valL : ℝ := (L - χm) * (L - χp)
  have hvalL : 0 < valL := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  set η₁ : ℝ := valL / 4
  have hη₁ : 0 < η₁ := by positivity
  have h2L : 2 * L + ε / δ < 0 := by rw [neg_div] at hsum; linarith [hL, hχm_le, hsum]
  set κ₀ : ℝ := min (1 / 2) (min (valL / (4 * (1 + L ^ 2))) (-(2 * L + ε / δ) / (4 * (|L| + 1))))
  have hκ₀ : 0 < κ₀ := by
    refine lt_min (by norm_num) (lt_min (div_pos hvalL (by positivity)) ?_)
    exact div_pos (by linarith) (by positivity)
  have hκ₁ : κ₀ ≤ 1 / 2 := min_le_left _ _
  have hκ₂ : κ₀ * (1 + L ^ 2) ≤ valL / 4 := by
    have h1 : κ₀ ≤ valL / (4 * (1 + L ^ 2)) := (min_le_right _ _).trans (min_le_left _ _)
    calc κ₀ * (1 + L ^ 2) ≤ (valL / (4 * (1 + L ^ 2))) * (1 + L ^ 2) := by gcongr
      _ = valL / 4 := by field_simp [show (1 + L ^ 2 : ℝ) ≠ 0 by positivity]
  have hκ₃ : 2 * (1 - κ₀) * L + ε / δ ≤ 0 := by
    have h1 : κ₀ ≤ -(2 * L + ε / δ) / (4 * (|L| + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hL_neg : L < 0 := (hL.trans_le hχm_le).trans (chiPlus_lt_zero hf hf_pos hu hδ hε)
    have h2 : -2 * κ₀ * L ≤ 2 * κ₀ * (|L| + 1) := by
      rw [abs_of_neg hL_neg]; nlinarith
    have h3 : 2 * κ₀ * (|L| + 1) ≤ -(2 * L + ε / δ) / 2 := by
      have : κ₀ * (|L| + 1) ≤ -(2 * L + ε / δ) / 4 := by
        calc κ₀ * (|L| + 1) ≤ (-(2 * L + ε / δ) / (4 * (|L| + 1))) * (|L| + 1) := by gcongr
          _ = -(2 * L + ε / δ) / 4 := by field_simp [show |L| + 1 ≠ 0 by positivity]
      linarith
    linarith
  set valR : ℝ := (R - χm) * (R - χp)
  have hvalR : 0 < valR := mul_pos (by linarith) (by linarith)
  set η₂ : ℝ := valR / 2
  have hη₂ : 0 < η₂ := half_pos hvalR
  obtain ⟨Z₁, hZ₁⟩ := wave_slope_upper_bound hf hf_pos hu hα hδ hε_pos.le hv hη₁
  obtain ⟨Z₂, hZ₂⟩ := wave_slope_upper_bound hf hf_pos hu hα hδ hε_pos.le hv hη₂
  let q : ℝ → ℝ := fun t ↦ deriv v t / (v t - uPlus)
  have hq_diff : ∀ t : ℝ, DifferentiableAt ℝ q t := fun t ↦
    (wave_slope_hasDerivAt hf hf_pos hu hδ hv t).differentiableAt
  have hq_neg : ∀ t : ℝ, q t < 0 := fun t ↦
    div_neg_of_neg_of_pos (deriv_wave_neg hf hf_pos hu hδ hv t)
      (sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv t).1)
  have h_gt_L : ∀ t ≥ Z₁, L < q t :=
    eventually_stay_above_of_deriv_quad_neg (m := valL / 4) (κ := κ₀) (Z₀ := Z₁)
      (by positivity) hκ₀ hq_diff fun t ht hqt ↦ by
        have h1 := hZ₁ t ht
        change deriv q t ≤ -(q t ^ 2 + (ε / δ) * q t -
          deriv (reactionG f uPlus uMinus) uPlus / δ - η₁) at h1
        rw [hpoly (q t)] at h1
        let Q : ℝ → ℝ := fun s ↦ (s - χm) * (s - χp) - κ₀ * (1 + s ^ 2)
        have hQ_deriv : ∀ s ≤ L, (1 - κ₀) * 2 * s + ε / δ ≤ 0 := fun s hs ↦ by nlinarith
        have hQL : valL / 2 ≤ Q L := by dsimp only [Q]; linarith
        have hQ_anti : ∀ s ≤ L, Q L ≤ Q s := fun s hs ↦ by
          have hdiff : Q s - Q L =
              (s - L) * ((1 - κ₀) * (s + L) + ε / δ) := by
            dsimp only [Q]
            have := hpoly s; have := hpoly L
            nlinarith
          have h1' : (1 - κ₀) * (s + L) + ε / δ ≤ 0 := by nlinarith
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) h1']
        have hQt := hQ_anti (q t) hqt
        dsimp only [Q] at hQt
        have h1' : deriv q t ≤ -((q t - χm) * (q t - χp) - η₁) := h1
        dsimp only [valL, η₁] at hQt hκ₂ h1' ⊢
        linarith [h1', hQt, hκ₂]
  have h_lt_R : ∀ᶠ t in atTop, q t < R :=
    eventually_lt_of_ge_deriv_neg hR_neg hη₂ hq_neg hq_diff fun t ht hqt ↦ by
      have h1 := hZ₂ t ht
      change deriv q t ≤ -(q t ^ 2 + (ε / δ) * q t -
        deriv (reactionG f uPlus uMinus) uPlus / δ - η₂) at h1
      rw [hpoly (q t)] at h1
      have hprod_ge : valR ≤ (q t - χm) * (q t - χp) := by
        dsimp only [valR]
        nlinarith [show 0 ≤ (q t - R) * ((q t - χm) + (R - χp)) by
          exact mul_nonneg (sub_nonneg.mpr hqt) (by linarith)]
      have h1' : deriv q t ≤ -((q t - χm) * (q t - χp) - η₂) := h1
      dsimp only [valR, η₂] at hprod_ge h1' ⊢
      linarith [h1', hprod_ge]
  filter_upwards [eventually_ge_atTop Z₁, h_lt_R] with t ht₁ ht₂
  exact ⟨h_gt_L t ht₁, ht₂⟩

/-- At the linear stability threshold `\epsilon = \epsilon_0(\delta)`, every monotone travelling
wave approaches `(u_+, 0)` with exact asymptotic slope `-\epsilon_0(\delta)/(2\delta)` (so it
satisfies both `ApproachesMainDirection` and `ApproachesSideDirection`). -/
theorem approaches_at_linearThreshold {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ (linearThreshold f uPlus uMinus δ) v) :
    ApproachesMainDirection f uPlus uMinus δ (linearThreshold f uPlus uMinus δ) v ∧
      ApproachesSideDirection f uPlus uMinus δ (linearThreshold f uPlus uMinus δ) v := by
  set ε₀ := linearThreshold f uPlus uMinus δ
  have hchi := chiPlus_eq_chiMinus_at_linearThreshold hf hf_pos hu hδ
  have hchi_neg : chiPlus f uPlus uMinus δ ε₀ < 0 :=
    chiPlus_lt_zero hf hf_pos hu hδ le_rfl
  have hlim : Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uPlus)) atTop (𝓝 (-ε₀ / (2 * δ))) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    set r' : ℝ := min r (-chiPlus f uPlus uMinus δ ε₀ / 2)
    have hr' : 0 < r' := lt_min hr (by linarith)
    set L : ℝ := -ε₀ / (2 * δ) - r'
    set R : ℝ := -ε₀ / (2 * δ) + r'
    have hL : L < chiMinus f uPlus uMinus δ ε₀ := by rw [hchi.2]; dsimp only [L]; linarith
    have hR : chiPlus f uPlus uMinus δ ε₀ < R := by rw [hchi.1]; dsimp only [R]; linarith
    have hR_neg : R < 0 := by
      dsimp only [R, r']
      rw [← hchi.1]
      linarith [min_le_right r (-chiPlus f uPlus uMinus δ ε₀ / 2)]
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_slope_in_Ioo_of_ge_linearThreshold hf hf_pos hu hα hδ le_rfl hL hR hR_neg hv)
    refine ⟨N, fun ζ hζ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN ζ hζ
    rw [Real.dist_eq, abs_lt]
    have hle : r' ≤ r := min_le_left _ _
    dsimp only [L, R] at h1 h2
    exact ⟨by linarith, by linarith⟩
  exact ⟨approachesMainDirection_iff.mpr (by rwa [hchi.1]),
    approachesSideDirection_iff.mpr (by rwa [hchi.2])⟩

end ThresholdAndSlopeConfinement

section SideManifoldAndNodeDichotomy

private lemma abs_le_half_mul_sq_of_abs_deriv_le {h h' : ℝ → ℝ} {δ ε : ℝ} (_hδ : 0 < δ)
    (hh0 : h 0 = 0) (hh_deriv : ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt h (h' t) t)
    (hh_bd : ∀ t ∈ ball (0 : ℝ) δ, |h' t| ≤ ε * |t|) :
    ∀ x ∈ ball (0 : ℝ) δ, |h x| ≤ (ε / 2) * x ^ 2 := fun x hx ↦ by
  have hx_abs : |x| < δ := by simpa [Real.dist_eq] using hx
  have hh_cont : ContinuousOn h (ball (0 : ℝ) δ) := fun t ht ↦
    (hh_deriv t ht).continuousAt.continuousWithinAt
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have hsub : Icc 0 x ⊆ ball (0 : ℝ) δ := fun t ht ↦ by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (by simpa [abs_of_nonneg hx_nn] using hx_abs)
    let φ : ℝ → ℝ := fun t ↦ (ε / 2) * t ^ 2 - h t
    let ψ : ℝ → ℝ := fun t ↦ (ε / 2) * t ^ 2 + h t
    have hφ_mono : MonotoneOn φ (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        ((continuousOn_const.mul (continuousOn_id.pow 2)).sub (hh_cont.mono hsub)) ?_ ?_
      · intro t ht
        have ht' : t ∈ Ioo 0 x := interior_Icc (a := 0) (b := x) ▸ ht
        have hd := (((hasDerivAt_pow 2 t).const_mul (ε / 2)).sub
          (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩))).differentiableAt
        exact hd.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Ioo 0 x := interior_Icc (a := 0) (b := x) ▸ ht
        have hd : HasDerivAt φ (ε * t - h' t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (ε / 2)).sub
            (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩)) using 1
          ring
        rw [hd.deriv]
        have hbd := hh_bd t (hsub ⟨ht'.1.le, ht'.2.le⟩)
        rw [abs_of_nonneg ht'.1.le] at hbd
        linarith [(abs_le.mp hbd).2]
    have hψ_mono : MonotoneOn ψ (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        ((continuousOn_const.mul (continuousOn_id.pow 2)).add (hh_cont.mono hsub)) ?_ ?_
      · intro t ht
        have ht' : t ∈ Ioo 0 x := interior_Icc (a := 0) (b := x) ▸ ht
        have hd := (((hasDerivAt_pow 2 t).const_mul (ε / 2)).add
          (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩))).differentiableAt
        exact hd.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Ioo 0 x := interior_Icc (a := 0) (b := x) ▸ ht
        have hd : HasDerivAt ψ (ε * t + h' t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (ε / 2)).add
            (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩)) using 1
          ring
        rw [hd.deriv]
        have hbd := hh_bd t (hsub ⟨ht'.1.le, ht'.2.le⟩)
        rw [abs_of_nonneg ht'.1.le] at hbd
        linarith [(abs_le.mp hbd).1]
    have h1 := hφ_mono ⟨le_rfl, hx_nn⟩ ⟨hx_nn, le_rfl⟩ hx_nn
    have h2 := hψ_mono ⟨le_rfl, hx_nn⟩ ⟨hx_nn, le_rfl⟩ hx_nn
    simp only [φ, ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hh0, sub_zero, add_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsub : Icc x 0 ⊆ ball (0 : ℝ) δ := fun t ht ↦ by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonpos ht.2]
      have hx_neg_abs : -x < δ := by simpa [abs_of_neg hx_neg] using hx_abs
      linarith [ht.1]
    let φ : ℝ → ℝ := fun t ↦ -(ε / 2) * t ^ 2 - h t
    let ψ : ℝ → ℝ := fun t ↦ -(ε / 2) * t ^ 2 + h t
    have hφ_mono : MonotoneOn φ (Icc x 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        ((continuousOn_const.mul (continuousOn_id.pow 2)).sub (hh_cont.mono hsub)) ?_ ?_
      · intro t ht
        have ht' : t ∈ Ioo x 0 := interior_Icc (a := x) (b := 0) ▸ ht
        have hd := (((hasDerivAt_pow 2 t).const_mul (-(ε / 2))).sub
          (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩))).differentiableAt
        exact hd.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Ioo x 0 := interior_Icc (a := x) (b := 0) ▸ ht
        have hd : HasDerivAt φ (-ε * t - h' t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (-(ε / 2))).sub
            (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩)) using 1
          ring
        rw [hd.deriv]
        have hbd := hh_bd t (hsub ⟨ht'.1.le, ht'.2.le⟩)
        rw [abs_of_neg ht'.2] at hbd
        linarith [(abs_le.mp hbd).2]
    have hψ_mono : MonotoneOn ψ (Icc x 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        ((continuousOn_const.mul (continuousOn_id.pow 2)).add (hh_cont.mono hsub)) ?_ ?_
      · intro t ht
        have ht' : t ∈ Ioo x 0 := interior_Icc (a := x) (b := 0) ▸ ht
        have hd := (((hasDerivAt_pow 2 t).const_mul (-(ε / 2))).add
          (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩))).differentiableAt
        exact hd.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Ioo x 0 := interior_Icc (a := x) (b := 0) ▸ ht
        have hd : HasDerivAt ψ (-ε * t + h' t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (-(ε / 2))).add
            (hh_deriv t (hsub ⟨ht'.1.le, ht'.2.le⟩)) using 1
          ring
        rw [hd.deriv]
        have hbd := hh_bd t (hsub ⟨ht'.1.le, ht'.2.le⟩)
        rw [abs_of_neg ht'.2] at hbd
        linarith [(abs_le.mp hbd).1]
    have h1 := hφ_mono ⟨le_rfl, hx_neg.le⟩ ⟨hx_neg.le, le_rfl⟩ hx_neg.le
    have h2 := hψ_mono ⟨le_rfl, hx_neg.le⟩ ⟨hx_neg.le, le_rfl⟩ hx_neg.le
    simp only [φ, ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hh0, sub_zero, add_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def blowupReactionDiv (f : ℝ → ℝ) (uPlus uMinus x : ℝ) : ℝ :=
  if x = 0 then deriv (reactionG f uPlus uMinus) uPlus
  else reactionG f uPlus uMinus (uPlus + x) / x

private lemma blowupReactionDiv_mul {f : ℝ → ℝ} {uPlus uMinus : ℝ} (hu : uPlus < uMinus) (x : ℝ) :
    x * blowupReactionDiv f uPlus uMinus x = reactionG f uPlus uMinus (uPlus + x) := by
  by_cases hx : x = 0
  · subst hx; simp only [blowupReactionDiv, ↓reduceIte, add_zero, reactionG_uPlus hu.ne, zero_mul]
  · simp [blowupReactionDiv, hx, mul_div_cancel₀ _ hx]

private lemma contDiff_blowupReactionDiv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    ContDiff ℝ 1 (blowupReactionDiv f uPlus uMinus) ∧
      HasDerivAt (blowupReactionDiv f uPlus uMinus) (iteratedDeriv 2 f uPlus / 2) 0 := by
  let G : ℝ → ℝ := fun t ↦ reactionG f uPlus uMinus (uPlus + t)
  let G' : ℝ → ℝ := fun t ↦ deriv (reactionG f uPlus uMinus) (uPlus + t)
  let G'' : ℝ → ℝ := fun t ↦ iteratedDeriv 2 f (uPlus + t)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ by
    have hg : HasDerivAt (reactionG f uPlus uMinus) (G' t) (uPlus + t) := by
      dsimp only [G']; rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus _
    simpa [G, Function.comp_def] using hg.comp t ((hasDerivAt_id t).const_add uPlus)
  have hG'_deriv : ∀ t : ℝ, HasDerivAt G' (G'' t) t := fun t ↦ by
    have hg' := hasDerivAt_deriv_reactionG hf uPlus uMinus (uPlus + t)
    simpa [G', G'', Function.comp_def] using hg'.comp t ((hasDerivAt_id t).const_add uPlus)
  have hG''_cont : Continuous G'' :=
    ((hf.continuous_iteratedDeriv 2 (by norm_num)).comp (continuous_const.add continuous_id))
  have hG0 : G 0 = 0 := by simp only [G, add_zero, reactionG_uPlus hu.ne]
  have hG₁_0 : blowupReactionDiv f uPlus uMinus 0 = G' 0 := by
    simp [blowupReactionDiv, G']
  have hG₁_ne : ∀ {x : ℝ}, x ≠ 0 →
      HasDerivAt (blowupReactionDiv f uPlus uMinus) ((x * G' x - G x) / x ^ 2) x :=
    fun {x} hx ↦ by
      have hev : blowupReactionDiv f uPlus uMinus =ᶠ[𝓝 x] fun t ↦ G t / t :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun t ht ↦ by
          have ht' : t ≠ 0 := mem_compl_singleton_iff.mp ht
          simp [blowupReactionDiv, ht', G]
      have hd := (hG_deriv x).div (hasDerivAt_id' x) hx
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      ring
  have hd0 : HasDerivAt (blowupReactionDiv f uPlus uMinus) (G'' 0 / 2) 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hG''_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun x hx_ne hx_dist ↦ ?_⟩
    have hx_ball : x ∈ ball (0 : ℝ) δ := by simpa [mem_ball] using hx_dist
    let h : ℝ → ℝ := fun t ↦ G t - G' 0 * t - (G'' 0 / 2) * t ^ 2
    let h' : ℝ → ℝ := fun t ↦ G' t - G' 0 - G'' 0 * t
    have hh_deriv : ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt h (h' t) t := fun t _ ↦ by
      convert ((hG_deriv t).sub ((hasDerivAt_id' t).const_mul (G' 0))).sub
        ((hasDerivAt_pow 2 t).const_mul (G'' 0 / 2)) using 1
      ring
    have hh_bd : ∀ t ∈ ball (0 : ℝ) δ, |h' t| ≤ ε * |t| := fun t ht ↦ by
      let u : ℝ → ℝ := fun s ↦ G' s - G'' 0 * s
      have hu_d : ∀ s : ℝ, HasDerivAt u (G'' s - G'' 0) s := fun s ↦
        ((hG'_deriv s).sub ((hasDerivAt_id' s).const_mul (G'' 0))).congr_deriv (by ring)
      have hsub_eq : h' t = u t - u 0 := by dsimp only [h', u]; ring
      rw [hsub_eq]
      have ht_abs : |t| < δ := by simpa [Real.dist_eq] using ht
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (E := ℝ) (G := ℝ)
          (f := u) (f' := fun s ↦ (G'' s - G'' 0) • ContinuousLinearMap.id ℝ ℝ)
          (C := ε) (fun s _ ↦ by
            have hfd := (hu_d s).hasFDerivAt
            have heq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G'' s - G'' 0) =
                (G'' s - G'' 0) • ContinuousLinearMap.id ℝ ℝ :=
              ContinuousLinearMap.ext fun y ↦ by simp [smul_eq_mul, mul_comm]
            rw [← heq]
            exact hfd.hasFDerivWithinAt)
          (fun s hs ↦ by
            have hs_dist : dist s 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
              linarith [hs.1, abs_of_neg hneg]
            have hgb := hδ_ball hs_dist
            rw [Real.dist_eq] at hgb
            rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
            exact hgb.le)
          (convex_Icc t 0) ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩
        rw [Real.norm_eq_abs, abs_sub_comm, Real.norm_eq_abs, zero_sub, abs_neg] at hmv
        exact hmv
      · simp
      · have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (E := ℝ) (G := ℝ)
          (f := u) (f' := fun s ↦ (G'' s - G'' 0) • ContinuousLinearMap.id ℝ ℝ)
          (C := ε) (fun s _ ↦ by
            have hfd := (hu_d s).hasFDerivAt
            have heq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G'' s - G'' 0) =
                (G'' s - G'' 0) • ContinuousLinearMap.id ℝ ℝ :=
              ContinuousLinearMap.ext fun y ↦ by simp [smul_eq_mul, mul_comm]
            rw [← heq]
            exact hfd.hasFDerivWithinAt)
          (fun s hs ↦ by
            have hs_dist : dist s 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
              exact hs.2.trans_lt (by simpa [abs_of_pos hpos] using ht_abs)
            have hgb := hδ_ball hs_dist
            rw [Real.dist_eq] at hgb
            rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
            exact hgb.le)
          (convex_Icc 0 t) ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
        exact hmv
    have hhx := abs_le_half_mul_sq_of_abs_deriv_le hδ (by simp [h, hG0]) hh_deriv hh_bd x hx_ball
    have hne0 : x ≠ 0 := hx_ne
    have hslope_eq : slope (blowupReactionDiv f uPlus uMinus) 0 x - G'' 0 / 2 = h x / x ^ 2 := by
      rw [slope_def_field, sub_zero, hG₁_0]
      simp only [blowupReactionDiv, hne0, ↓reduceIte, h, G]
      field_simp [hne0]
    rw [Real.dist_eq, hslope_eq, abs_div, abs_sq]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hne0
    have hdiv : |h x| / x ^ 2 ≤ ε / 2 := (div_le_iff₀ hx2).mpr (by linarith)
    linarith
  have hderiv_cont0 : ContinuousAt (deriv (blowupReactionDiv f uPlus uMinus)) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hG''_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun x hx_dist ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hε]
    · have hx_ball : x ∈ ball (0 : ℝ) δ := by simpa [mem_ball] using hx_dist
      let k : ℝ → ℝ := fun t ↦ t * G' t - G t - (G'' 0 / 2) * t ^ 2
      let k' : ℝ → ℝ := fun t ↦ t * (G'' t - G'' 0)
      have hk_deriv : ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt k (k' t) t := fun t _ ↦ by
        have hm := (hasDerivAt_id' t).mul (hG'_deriv t)
        convert (hm.sub (hG_deriv t)).sub ((hasDerivAt_pow 2 t).const_mul (G'' 0 / 2)) using 1
        ring
      have hk_bd : ∀ t ∈ ball (0 : ℝ) δ, |k' t| ≤ ε * |t| := fun t ht ↦ by
        dsimp only [k']
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hδ_ball ht).le)
          (abs_nonneg t)
      have hkx := abs_le_half_mul_sq_of_abs_deriv_le hδ (by simp [k, hG0]) hk_deriv hk_bd x
        hx_ball
      have heq_d : deriv (blowupReactionDiv f uPlus uMinus) x -
          deriv (blowupReactionDiv f uPlus uMinus) 0 = k x / x ^ 2 := by
        rw [(hG₁_ne hx).deriv, hd0.deriv]
        dsimp only [k]; field_simp [hx]
      rw [Real.dist_eq, heq_d, abs_div, abs_sq]
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have hdiv : |k x| / x ^ 2 ≤ ε / 2 := (div_le_iff₀ hx2).mpr (by linarith)
      linarith
  have hdiff : Differentiable ℝ (blowupReactionDiv f uPlus uMinus) := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx]; exact hd0.differentiableAt
    · exact (hG₁_ne hx).differentiableAt
  have hcont : Continuous (deriv (blowupReactionDiv f uPlus uMinus)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · rwa [hx]
    · have hev : deriv (blowupReactionDiv f uPlus uMinus) =ᶠ[𝓝 x]
          fun t ↦ (t * G' t - G t) / t ^ 2 :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun t ht ↦ (hG₁_ne ht).deriv
      refine ContinuousAt.congr ?_ hev.symm
      have hG_c : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
      have hG'_c : Continuous G' :=
        continuous_iff_continuousAt.mpr fun t ↦ (hG'_deriv t).continuousAt
      exact ((continuous_id.mul hG'_c).sub hG_c).continuousAt.div
        (continuous_id.pow 2).continuousAt (pow_ne_zero 2 hx)
  exact ⟨contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩, by simpa [G''] using hd0⟩

/-- For `\epsilon > \epsilon_0(\delta)`, there exists a `C^1` side-manifold curve `\psi` defined
on `(u_+, u_+ + \rho)` solving `\psi(x) \psi'(x) = (-\epsilon r_\alpha(\psi(x)) + g(x)) / \delta`
with `\psi(x) < 0` and `\psi(x) / (x - u_+) \to \chi_-` as `x \to u_+^+`. -/
theorem exists_sideCurve_near_uPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (_hα : 0 ≤ α) (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    ∃ ρ > 0, ∃ ψ : ℝ → ℝ,
      (∀ x ∈ Ioo uPlus (uPlus + ρ), DifferentiableAt ℝ ψ x ∧
        ψ x * deriv ψ x =
          (-ε * rosenauFlux α (ψ x) + reactionG f uPlus uMinus x) / δ ∧
        ψ x < 0) ∧
      Tendsto (fun x ↦ ψ x / (x - uPlus)) (𝓝[>] uPlus) (𝓝 (chiMinus f uPlus uMinus δ ε)) ∧
      Tendsto (deriv ψ) (𝓝[>] uPlus) (𝓝 (chiMinus f uPlus uMinus δ ε)) := by
  set χm := chiMinus f uPlus uMinus δ ε
  set χp := chiPlus f uPlus uMinus δ ε
  have hχm_lt_χp : χm < χp := chiMinus_lt_chiPlus hf hf_pos hu hδ hε
  have hχp_neg : χp < 0 := chiPlus_lt_zero hf hf_pos hu hδ hε.le
  have hχm_neg : χm < 0 := hχm_lt_χp.trans hχp_neg
  have hsum : χm + χp = -ε / δ := chiMinus_add_chiPlus f uPlus uMinus δ ε
  have hquad := chiMinus_quadratic hf hf_pos hu hδ hε.le
  obtain ⟨hG₁_cd, hG₁_hd0⟩ := contDiff_blowupReactionDiv hf hu
  let G₁ := blowupReactionDiv f uPlus uMinus
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.1 * p.2, -(ε / δ) * p.2 / (1 + (p.1 * p.2) ^ 2) ^ α + G₁ p.1 / δ - p.2 ^ 2)
  have hV_cd : ContDiffAt ℝ 1 V (0, χm) := by
    have hV1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
    have hbase : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 + (p.1 * p.2) ^ 2) :=
      contDiff_const.add ((contDiff_fst.mul contDiff_snd).pow 2)
    have hrpow : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1 + (p.1 * p.2) ^ 2) ^ α) :=
      hbase.rpow_const_of_ne fun p ↦ by positivity
    have hterm1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -(ε / δ) * p.2 / (1 + (p.1 * p.2) ^ 2) ^ α) :=
      (contDiff_const.mul contDiff_snd).div hrpow fun p ↦
        (Real.rpow_pos_of_pos (by positivity) α).ne'
    have hterm2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ G₁ p.1 / δ) :=
      (hG₁_cd.comp contDiff_fst).div_const δ
    have hterm3 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ 2) := contDiff_snd.pow 2
    exact (hV1.prodMk ((hterm1.add hterm2).sub hterm3)).contDiffAt
  have hG₁_0 : G₁ 0 = deriv (reactionG f uPlus uMinus) uPlus := by
    simp [G₁, blowupReactionDiv]
  have hV0 : V (0, χm) = 0 := by
    change V (0, χm) = (0, 0)
    refine Prod.ext (by simp [V]) ?_
    simp only [V, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, div_one, hG₁_0]
    have : -(ε / δ) * χm + deriv (reactionG f uPlus uMinus) uPlus / δ - χm ^ 2 =
        -(χm ^ 2 + (ε / δ) * χm - deriv (reactionG f uPlus uMinus) uPlus / δ) := by ring
    rw [this, hquad, neg_zero]
  let a : ℝ := χm
  let b : ℝ := 0
  let c : ℝ := (iteratedDeriv 2 f uPlus / 2) / δ
  let d : ℝ := -(ε / δ) - 2 * χm
  have hdV : HasFDerivAt V
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, χm) := by
    have hp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, χm) :=
      hasFDerivAt_fst
    have hp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, χm) :=
      hasFDerivAt_snd
    have hdV1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, χm) := by
      refine (hp1.mul hp2).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [a, b]
    have hprod_0 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (χm • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, χm) := by
      refine (hp1.mul hp2).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp
    have hbase : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 + (p.1 * p.2) ^ 2)
        (0 : ℝ × ℝ →L[ℝ] ℝ) (0, χm) := by
      have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2)
          (0 : ℝ × ℝ →L[ℝ] ℝ) (0, χm) := by
        have hp := (hasDerivAt_pow 2 ((0 : ℝ) * χm)).comp_hasFDerivAt (0, χm) hprod_0
        refine hp.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun p ↦ ?_
        simp
      have hc1 : HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, χm) :=
        hasFDerivAt_const (1 : ℝ) (0, χm)
      simpa using hc1.fun_add hsq
    have hrpow : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + (p.1 * p.2) ^ 2) ^ α)
        (0 : ℝ × ℝ →L[ℝ] ℝ) (0, χm) := by
      have hr : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * (1 : ℝ) ^ (α - 1))
          (1 + ((0 : ℝ) * χm) ^ 2) := by
        rw [show (1 + ((0 : ℝ) * χm) ^ 2) = (1 : ℝ) by ring]
        exact ((hasDerivAt_id' (1 : ℝ)).rpow_const (Or.inl one_ne_zero)).congr_deriv (by ring)
      have hcomp := hr.comp_hasFDerivAt (0, χm) hbase
      rw [smul_zero] at hcomp
      exact hcomp
    have hterm1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -(ε / δ) * p.2 / (1 + (p.1 * p.2) ^ 2) ^ α)
        (-(ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, χm) := by
      have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ -(ε / δ) * p.2)
          (-(ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, χm) := hp2.const_mul (-(ε / δ))
      have hinv_d : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-((1 : ℝ) ^ 2)⁻¹)
          ((1 + ((0 : ℝ) * χm) ^ 2) ^ α) := by
        rw [show (1 + ((0 : ℝ) * χm) ^ 2) ^ α = (1 : ℝ) by norm_num]
        exact hasDerivAt_inv one_ne_zero
      have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ ((1 + (p.1 * p.2) ^ 2) ^ α)⁻¹)
          (0 : ℝ × ℝ →L[ℝ] ℝ) (0, χm) := by
        have h1 := hinv_d.comp_hasFDerivAt (0, χm) hrpow
        rw [smul_zero] at h1
        exact h1
      rw [show (fun p : ℝ × ℝ ↦ -(ε / δ) * p.2 / (1 + (p.1 * p.2) ^ 2) ^ α) =
          fun p ↦ (-(ε / δ) * p.2) * ((1 + (p.1 * p.2) ^ 2) ^ α)⁻¹ from
        funext fun p ↦ div_eq_mul_inv _ _]
      refine (hnum.fun_mul hinv).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp
    have hterm2 : HasFDerivAt (fun p : ℝ × ℝ ↦ G₁ p.1 / δ) (c • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (0, χm) := by
      have hcomp := hG₁_hd0.div_const δ
      exact hcomp.comp_hasFDerivAt (0, χm) hp1
    have hterm3 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        ((2 * χm) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, χm) := by
      have h := (hasDerivAt_pow 2 χm).comp_hasFDerivAt (0, χm) hp2
      refine h.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp
    have hdV2 : HasFDerivAt
        (fun p : ℝ × ℝ ↦ -(ε / δ) * p.2 / (1 + (p.1 * p.2) ^ 2) ^ α + G₁ p.1 / δ - p.2 ^ 2)
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, χm) := by
      refine ((hterm1.add hterm2).sub hterm3).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [d]
      ring
    exact hdV1.prodMk hdV2
  have had_ne : a - d ≠ 0 := by
    have heq : a - d = 2 * χm - χp := by dsimp only [a, d]; rw [neg_div] at hsum; linarith [hsum]
    rw [heq]; linarith
  set m : ℝ := c / (a - d)
  have hm : b * m ^ 2 + (a - d) * m - c = 0 := by
    dsimp only [b, m]; field_simp [had_ne]; ring
  have hlam : a + b * m ≠ 0 := by dsimp only [a, b]; simpa using hχm_neg.ne
  have hd_eq : d = χp - χm := by dsimp only [d]; rw [neg_div] at hsum; linarith [hsum]
  have hsaddle : (d - b * m) / (a + b * m) < 0 := by
    dsimp only [a, b]
    rw [zero_mul, sub_zero, add_zero, hd_eq]
    exact div_neg_of_pos_of_neg (by linarith) hχm_neg
  obtain ⟨q_side, hq_cd, hq0, -, hq_sol, -⟩ :=
    ODE.exists_planarC1Field_separatrix_isIntegralCurve hV_cd hV0 hdV hm hlam hsaddle
  dsimp only at hq_cd hq0 hq_sol
  have hq_ev_cd : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 q_side u := hq_cd.eventually (by norm_num)
  have hq_ev_neg : ∀ᶠ u in 𝓝 (0 : ℝ), q_side u < 0 :=
    hq_cd.continuousAt.tendsto.eventually (Iio_mem_nhds (by rwa [hq0]))
  obtain ⟨ρ, hρ, hρ_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hq_ev_cd.and (hq_ev_neg.and hq_sol))
  let ψ : ℝ → ℝ := fun x ↦ (x - uPlus) * q_side (x - uPlus)
  refine ⟨ρ, hρ, ψ, ?_, ?_, ?_⟩
  · intro x hx
    set u : ℝ := x - uPlus
    have hu_pos : 0 < u := sub_pos.mpr hx.1
    have hu_ball : u ∈ ball (0 : ℝ) ρ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu_pos]
      linarith [hx.2]
    obtain ⟨hq_c1_u, hq_neg_u, hq_ode_u⟩ := hρ_ball u hu_ball
    have hq_diff_u : DifferentiableAt ℝ q_side u := hq_c1_u.differentiableAt one_ne_zero
    have hsub_d : HasDerivAt (fun t : ℝ ↦ t - uPlus) 1 x := (hasDerivAt_id x).sub_const uPlus
    have hq_comp_d : HasDerivAt (fun t : ℝ ↦ q_side (t - uPlus)) (deriv q_side u) x := by
      simpa [Function.comp_def] using hq_diff_u.hasDerivAt.comp x hsub_d
    have hψ_d : HasDerivAt ψ (q_side u + u * deriv q_side u) x := by
      change HasDerivAt (fun t ↦ (t - uPlus) * q_side (t - uPlus)) _ x
      exact (hsub_d.mul hq_comp_d).congr_deriv (by ring)
    refine ⟨hψ_d.differentiableAt, ?_, mul_neg_of_pos_of_neg hu_pos hq_neg_u⟩
    rw [hψ_d.deriv]
    dsimp only [ψ]
    change u * q_side u * (q_side u + u * deriv q_side u) =
      (-ε * rosenauFlux α (u * q_side u) + reactionG f uPlus uMinus x) / δ
    have hode' : u * q_side u * deriv q_side u =
        -(ε / δ) * q_side u / (1 + (u * q_side u) ^ 2) ^ α + G₁ u / δ - q_side u ^ 2 := hq_ode_u
    have hG₁_u : u * G₁ u = reactionG f uPlus uMinus x := by
      have heq : uPlus + u = x := by dsimp only [u]; ring
      simpa [G₁, heq] using blowupReactionDiv_mul hu u
    calc u * q_side u * (q_side u + u * deriv q_side u)
        = u * (q_side u ^ 2 + u * q_side u * deriv q_side u) := by ring
      _ = u * (-(ε / δ) * q_side u / (1 + (u * q_side u) ^ 2) ^ α + G₁ u / δ) := by
          rw [hode']; ring
      _ = -ε * (u * q_side u / (1 + (u * q_side u) ^ 2) ^ α) / δ + (u * G₁ u) / δ := by ring
      _ = (-ε * rosenauFlux α (u * q_side u) + reactionG f uPlus uMinus x) / δ := by
          rw [rosenauFlux_apply, hG₁_u]; ring
  · have hsub : Tendsto (fun x : ℝ ↦ x - uPlus) (𝓝[>] uPlus) (𝓝 0) := by
      simpa using ((continuous_sub_right uPlus).tendsto uPlus).mono_left
        (nhdsWithin_le_nhds (s := Ioi uPlus))
    have hq_lim : Tendsto (fun x ↦ q_side (x - uPlus)) (𝓝[>] uPlus) (𝓝 χm) :=
      hq0 ▸ hq_cd.continuousAt.tendsto.comp hsub
    refine hq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - uPlus ≠ 0 := (sub_pos.mpr hx).ne'
    simp only [ψ]; field_simp [hne]
  · have hsub : Tendsto (fun x : ℝ ↦ x - uPlus) (𝓝[>] uPlus) (𝓝 0) := by
      simpa using ((continuous_sub_right uPlus).tendsto uPlus).mono_left
        (nhdsWithin_le_nhds (s := Ioi uPlus))
    have hq'_lim : Tendsto (fun u : ℝ ↦ u * deriv q_side u) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (deriv q_side) 0 := by
        have hfd : ContinuousAt (fderiv ℝ q_side) 0 := hq_cd.continuousAt_fderiv one_ne_zero
        have hone : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 0 := continuousAt_const
        simpa [fderiv_apply_one_eq_deriv] using hfd.clm_apply hone
      simpa using tendsto_id.mul hc.tendsto
    have h1 : Tendsto (fun x ↦ q_side (x - uPlus) + (x - uPlus) * deriv q_side (x - uPlus))
        (𝓝[>] uPlus) (𝓝 (χm + 0)) :=
      (hq0 ▸ hq_cd.continuousAt.tendsto.comp hsub).add (hq'_lim.comp hsub)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨uPlus + ρ, mem_Ioi.mpr (by linarith),
      fun x hx ↦ hx⟩] with x hx
    set u : ℝ := x - uPlus
    have hu_pos : 0 < u := sub_pos.mpr hx.1
    have hu_ball : u ∈ ball (0 : ℝ) ρ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu_pos]
      linarith [hx.2]
    have hq_diff_u : DifferentiableAt ℝ q_side u :=
      (hρ_ball u hu_ball).1.differentiableAt one_ne_zero
    have hsub_d : HasDerivAt (fun t : ℝ ↦ t - uPlus) 1 x := (hasDerivAt_id x).sub_const uPlus
    have hq_comp_d : HasDerivAt (fun t : ℝ ↦ q_side (t - uPlus)) (deriv q_side u) x := by
      simpa [Function.comp_def] using hq_diff_u.hasDerivAt.comp x hsub_d
    have hψ_d : HasDerivAt ψ (q_side u + u * deriv q_side u) x := by
      change HasDerivAt (fun t ↦ (t - uPlus) * q_side (t - uPlus)) _ x
      exact (hsub_d.mul hq_comp_d).congr_deriv (by ring)
    exact hψ_d.deriv.symm

private lemma twSysRHS_setup {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus) (_hδ : 0 < δ) :
    let F : ℝ × ℝ → ℝ := fun p ↦ (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ
    let G : ℝ × ℝ → ℝ := fun p ↦ p.2
    ContDiffAt ℝ 2 F (uPlus, 0) ∧ ContDiffAt ℝ 2 G (uPlus, 0) ∧
      F (uPlus, 0) = 0 ∧ G (uPlus, 0) = 0 ∧
      HasFDerivAt G ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uPlus, 0) ∧
      HasFDerivAt F ((deriv (reactionG f uPlus uMinus) uPlus / δ) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + (-ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (uPlus, 0) := by
  intro F G
  have hF_cd : ContDiffAt ℝ 2 F (uPlus, 0) := by
    have hFeq : F = Prod.snd ∘ twSysField f uPlus uMinus α δ ε :=
      funext fun p ↦ by simp [F, twSysField_apply]
    rw [hFeq]
    exact (contDiff_snd.comp (contDiff_twSysField hf uPlus uMinus α δ ε)).contDiffAt
  have hG_cd : ContDiffAt ℝ 2 G (uPlus, 0) := contDiffAt_snd
  have hF0 : F (uPlus, 0) = 0 := by
    simp only [F, rosenauFlux_apply, reactionG_uPlus hu.ne, mul_zero, zero_add, zero_div]
  have hG0 : G (uPlus, 0) = 0 := rfl
  have hdG : HasFDerivAt G ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uPlus, 0) := by
    simpa using (hasFDerivAt_snd :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (uPlus, 0))
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_d : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uPlus) uPlus := by
    rw [deriv_reactionG hf1]
    exact hasDerivAt_reactionG hf1 uPlus uMinus uPlus
  have hr_0 : HasDerivAt (rosenauFlux α) 1 0 := by
    simpa using hasDerivAt_rosenauFlux α 0
  have hr_f : HasFDerivAt (fun p : ℝ × ℝ ↦ -ε * rosenauFlux α p.2)
      ((-ε) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uPlus, 0) := by
    have hcomp := (hr_0.const_mul (-ε)).comp_hasFDerivAt (uPlus, 0)
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (uPlus, 0))
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul]
  have hg_f : HasFDerivAt (fun p : ℝ × ℝ ↦ reactionG f uPlus uMinus p.1)
      (deriv (reactionG f uPlus uMinus) uPlus • ContinuousLinearMap.fst ℝ ℝ ℝ) (uPlus, 0) :=
    hg_d.comp_hasFDerivAt (uPlus, 0)
      (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (uPlus, 0))
  have hdF : HasFDerivAt F ((deriv (reactionG f uPlus uMinus) uPlus / δ) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (-ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uPlus, 0) := by
    have hfn : F = fun p ↦ δ⁻¹ *
        ((fun q : ℝ × ℝ ↦ -ε * rosenauFlux α q.2) +
          (fun q : ℝ × ℝ ↦ reactionG f uPlus uMinus q.1)) p :=
      funext fun p ↦ by simp [F, div_eq_inv_mul]
    rw [hfn]
    refine ((hr_f.add hg_f).const_mul δ⁻¹).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  exact ⟨hF_cd, hG_cd, hF0, hG0, hdG, hdF⟩

private lemma approachesMain_of_eventually_ne_sideCurve {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε ρ : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) (hρ : 0 < ρ)
    {ψ v : ℝ → ℝ}
    (hψ_ode : ∀ x ∈ Ioo uPlus (uPlus + ρ), DifferentiableAt ℝ ψ x ∧
      ψ x * deriv ψ x = (-ε * rosenauFlux α (ψ x) + reactionG f uPlus uMinus x) / δ ∧
      ψ x < 0)
    (hψ_slope : Tendsto (fun x ↦ ψ x / (x - uPlus)) (𝓝[>] uPlus)
      (𝓝 (chiMinus f uPlus uMinus δ ε)))
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (hne : ∀ᶠ x in 𝓝[>] uPlus, wavePhaseProfile v x ≠ ψ x) :
    ApproachesMainDirection f uPlus uMinus δ ε v := by
  set χm := chiMinus f uPlus uMinus δ ε
  set χp := chiPlus f uPlus uMinus δ ε
  have hχm_lt : χm < χp := chiMinus_lt_chiPlus hf hf_pos hu hδ hε
  have hχp_neg : χp < 0 := chiPlus_lt_zero hf hf_pos hu hδ hε.le
  obtain ⟨hF_cd, hG_cd, hF0, hG0, hdG, hdF⟩ := twSysRHS_setup hf hu hδ
  let W := wavePhaseProfile v
  have hW_sol : ∀ᶠ x in 𝓝[>] uPlus, DifferentiableAt ℝ W x ∧
      W x * deriv W x = (-ε * rosenauFlux α (W x) + reactionG f uPlus uMinus x) / δ := by
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨uMinus, mem_Ioi.mpr hu, fun x hx ↦ ?_⟩
    have hW_d := hasDerivAt_wavePhaseProfile hf hf_pos hu hδ hv hx
    have hW_neg := wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv hx
    refine ⟨hW_d.differentiableAt, ?_⟩
    dsimp only [W]
    rw [hW_d.deriv]
    field_simp [hW_neg.ne]
  have hψ_sol : ∀ᶠ x in 𝓝[>] uPlus, DifferentiableAt ℝ ψ x ∧
      ψ x * deriv ψ x = (-ε * rosenauFlux α (ψ x) + reactionG f uPlus uMinus x) / δ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨uPlus + ρ, mem_Ioi.mpr (by linarith), fun x hx ↦
      ⟨(hψ_ode x hx).1, (hψ_ode x hx).2.1⟩⟩
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hmem_slope := eventually_slope_in_Ioo_of_ge_linearThreshold hf hf_pos hu hα hδ hε.le
    (by linarith : χm - 1 < χm) (by linarith : χp < χp / 2) (by linarith) hv
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem_slope
  have hW_mem : ∀ᶠ x in 𝓝[>] uPlus, (W x - 0) / (x - uPlus) ∈ Icc (χm - 1) (χp / 2) := by
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨v N,
      mem_Ioi.mpr (wave_mem_Ioo hf hf_pos hu hδ hv N).1, fun x hx ↦ ?_⟩
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hx.1, hx.2.trans (wave_mem_Ioo hf hf_pos hu hδ hv N).2⟩
    obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
    have hζ_ge : N ≤ ζ := (hanti.lt_iff_gt.mp hx.2).le
    change (W (v ζ) - 0) / (v ζ - uPlus) ∈ Icc (χm - 1) (χp / 2)
    dsimp only [W]
    rw [sub_zero, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv ζ]
    have h1 := hN ζ hζ_ge
    exact ⟨h1.1.le, h1.2.le⟩
  obtain ⟨hW_slope, -⟩ := ODE.tendsto_slope_of_planarNode_invariantCurve_Ioi
    hF_cd hG_cd hF0 hG0 hdG hdF
    (by convert chiPlus_quadratic hf hf_pos hu hδ hε.le using 1; ring)
    (by simpa using hχp_neg.ne)
    (by convert chiMinus_quadratic hf hf_pos hu hδ hε.le using 1; ring)
    hχm_lt.ne
    (by rw [zero_add, one_mul, zero_add, one_mul]; exact (one_lt_div_of_neg hχp_neg).mpr hχm_lt)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (fun s hs ↦ by rw [zero_add, one_mul]; exact (hs.2.trans_lt (by linarith)).ne)
    (by simpa [sub_zero] using hψ_slope) hψ_sol hW_sol hne hW_mem
  have h_v_lim : Tendsto v atTop (𝓝[>] uPlus) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_sol.2.2.2.1
      (Eventually.of_forall fun ζ ↦ (wave_mem_Ioo hf hf_pos hu hδ hv ζ).1)
  rw [approachesMainDirection_iff]
  have hcomp := hW_slope.comp h_v_lim
  refine hcomp.congr fun ζ ↦ ?_
  simp only [Function.comp_apply, sub_zero, W, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv]

private lemma eventuallyEq_sideCurve_of_not_eventually_ne {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε ρ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hρ : 0 < ρ) {ψ v : ℝ → ℝ}
    (hψ_ode : ∀ x ∈ Ioo uPlus (uPlus + ρ), DifferentiableAt ℝ ψ x ∧
      ψ x * deriv ψ x = (-ε * rosenauFlux α (ψ x) + reactionG f uPlus uMinus x) / δ ∧
      ψ x < 0)
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (hnot_ne : ¬ ∀ᶠ x in 𝓝[>] uPlus, wavePhaseProfile v x ≠ ψ x) :
    wavePhaseProfile v =ᶠ[𝓝[>] uPlus] ψ := by
  let W := wavePhaseProfile v
  set r₀ : ℝ := min ρ (uMinus - uPlus)
  have hr₀ : 0 < r₀ := lt_min hρ (sub_pos.mpr hu)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨uPlus + r₀, mem_Ioi.mpr (by linarith),
    fun x hx ↦ ?_⟩
  have h_ex : ∃ x₁ ∈ Ioo uPlus x, W x₁ = ψ x₁ := by
    by_contra hnone
    push Not at hnone
    exact hnot_ne (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x, mem_Ioi.mpr hx.1, hnone⟩)
  obtain ⟨x₁, hx₁, heq₁⟩ := h_ex
  have hsub : Icc x₁ x ⊆ Ioo uPlus uMinus := fun y hy ↦
    ⟨hx₁.1.trans_le hy.1,
      hy.2.trans_lt (hx.2.trans_le (by linarith [min_le_right ρ (uMinus - uPlus)]))⟩
  have hsub_ρ : Icc x₁ x ⊆ Ioo uPlus (uPlus + ρ) := fun y hy ↦
    ⟨hx₁.1.trans_le hy.1,
      hy.2.trans_lt (hx.2.trans_le (by linarith [min_le_left ρ (uMinus - uPlus)]))⟩
  have hW_d : ∀ y ∈ Icc x₁ x, DifferentiableAt ℝ W y ∧
      W y * deriv W y = (-ε * rosenauFlux α (W y) + reactionG f uPlus uMinus y) / δ :=
    fun y hy ↦ by
      have hd := hasDerivAt_wavePhaseProfile hf hf_pos hu hδ hv (hsub hy)
      have hneg := wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv (hsub hy)
      refine ⟨hd.differentiableAt, ?_⟩
      dsimp only [W]
      rw [hd.deriv]
      field_simp [hneg.ne]
  have hψ_d : ∀ y ∈ Icc x₁ x, DifferentiableAt ℝ ψ y ∧
      ψ y * deriv ψ y = (-ε * rosenauFlux α (ψ y) + reactionG f uPlus uMinus y) / δ :=
    fun y hy ↦ ⟨(hψ_ode y (hsub_ρ hy)).1, (hψ_ode y (hsub_ρ hy)).2.1⟩
  exact phaseProfile_eqOn_Icc_of_ode hf hδ hx₁.2.le hW_d hψ_d
    (fun y hy ↦ wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv (hsub hy))
    (fun y hy ↦ (hψ_ode y (hsub_ρ hy)).2.2) (Or.inl heq₁) ⟨hx₁.2.le, le_rfl⟩

/-- For `\epsilon > \epsilon_0(\delta)`, every monotone travelling wave approaches `(u_+, 0)`
either via the main direction (`\chi_+`) or via the side direction (`\chi_-`). -/
theorem approaches_main_or_side_of_gt_linearThreshold {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    ApproachesMainDirection f uPlus uMinus δ ε v ∨
      ApproachesSideDirection f uPlus uMinus δ ε v := by
  obtain ⟨ρ, hρ, ψ, hψ_ode, hψ_slope, -⟩ :=
    exists_sideCurve_near_uPlus hf hf_pos hu hα hδ hε
  by_cases hne : ∀ᶠ x in 𝓝[>] uPlus, wavePhaseProfile v x ≠ ψ x
  · exact Or.inl
      (approachesMain_of_eventually_ne_sideCurve hf hf_pos hu hα hδ hε hρ hψ_ode hψ_slope hv hne)
  · right
    have h_eq := eventuallyEq_sideCurve_of_not_eventually_ne hf hf_pos hu hδ hρ hψ_ode hv hne
    have hW_slope : Tendsto (fun x ↦ wavePhaseProfile v x / (x - uPlus)) (𝓝[>] uPlus)
        (𝓝 (chiMinus f uPlus uMinus δ ε)) :=
      hψ_slope.congr' (h_eq.symm.mono fun x hx ↦ by rw [hx])
    have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
    have h_v_lim : Tendsto v atTop (𝓝[>] uPlus) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_sol.2.2.2.1
        (Eventually.of_forall fun ζ ↦ (wave_mem_Ioo hf hf_pos hu hδ hv ζ).1)
    rw [approachesSideDirection_iff]
    refine (hW_slope.comp h_v_lim).congr fun ζ ↦ ?_
    simp only [Function.comp_apply, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv]

theorem not_both_approachesMain_and_approachesSide {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) {v : ℝ → ℝ} :
    ¬ (ApproachesMainDirection f uPlus uMinus δ ε v ∧
      ApproachesSideDirection f uPlus uMinus δ ε v) := by
  rintro ⟨hm, hs⟩
  rw [approachesMainDirection_iff] at hm
  rw [approachesSideDirection_iff] at hs
  exact (chiMinus_lt_chiPlus hf hf_pos hu hδ hε).ne' (tendsto_nhds_unique hm hs)

theorem approachesMain_of_eventually_slope_gt_chiMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) {c : ℝ}
    (hc : chiMinus f uPlus uMinus δ ε < c)
    (hbound : ∀ᶠ ζ in atTop, c ≤ deriv v ζ / (v ζ - uPlus)) :
    ApproachesMainDirection f uPlus uMinus δ ε v := by
  refine (approaches_main_or_side_of_gt_linearThreshold hf hf_pos hu hα hδ hε hv).resolve_right ?_
  intro hside
  rw [approachesSideDirection_iff] at hside
  have hle : c ≤ chiMinus f uPlus uMinus δ ε := ge_of_tendsto hside hbound
  linarith

/-- Any two monotone travelling waves at `(\alpha, \delta, \epsilon)` with
`\epsilon > \epsilon_0(\delta)` that both approach `(u_+, 0)` via the side direction have
identical phase profiles `W(v)` on a right neighborhood of `u_+`. -/
theorem eventuallyEq_wavePhaseProfile_of_approachesSide {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v₁)
    (hv₂ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v₂)
    (hs₁ : ApproachesSideDirection f uPlus uMinus δ ε v₁)
    (hs₂ : ApproachesSideDirection f uPlus uMinus δ ε v₂) :
    wavePhaseProfile v₁ =ᶠ[𝓝[>] uPlus] wavePhaseProfile v₂ := by
  obtain ⟨ρ, hρ, ψ, hψ_ode, hψ_slope, -⟩ :=
    exists_sideCurve_near_uPlus hf hf_pos hu hα hδ hε
  have eq_ψ : ∀ {v : ℝ → ℝ}, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
      ApproachesSideDirection f uPlus uMinus δ ε v → wavePhaseProfile v =ᶠ[𝓝[>] uPlus] ψ :=
    fun hv hs ↦ by
      refine eventuallyEq_sideCurve_of_not_eventually_ne hf hf_pos hu hδ hρ hψ_ode hv ?_
      intro hne
      have hm := approachesMain_of_eventually_ne_sideCurve hf hf_pos hu hα hδ hε hρ hψ_ode
        hψ_slope hv hne
      exact not_both_approachesMain_and_approachesSide hf hf_pos hu hδ hε ⟨hm, hs⟩
  exact (eq_ψ hv₁ hs₁).trans (eq_ψ hv₂ hs₂).symm

end SideManifoldAndNodeDichotomy

end Papers.arxiv_2408_14631

end
