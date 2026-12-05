module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Poisson

/-!
# Poisson Extension and Local-to-Global Circle-Average Principle on the Unit Disc

Establishes the local-to-global circle-average submean inequality on the closed unit disc
`closedBall (0 : ℂ) 1` via boundary continuity of the Herglotz–Riesz / Poisson extension and the
strictly subharmonic barrier `η * (‖w‖ ^ 2 - 1)`. This analytic engine underpins the
plurisubharmonicity and circle-average nonnegativity of the Riesz minorants `Φ₁` and `Φ₂`.

## Main declarations

* `le_circleAverage_zero_one_of_local_submean`: if `v : ℂ → ℝ` is continuous on
  `closedBall (0 : ℂ) 1` and locally submean on small circles around every `w ∈ ball (0 : ℂ) 1`,
  then `v 0 ≤ Real.circleAverage v 0 1`.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v1`, Section 3, lines 259–262 and
  271–278: analytic submean / plurisubharmonic circle-integral step).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02453

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

private lemma circleAverage_norm_sq (c : ℂ) (r : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ ‖z‖ ^ 2) c r = ‖c‖ ^ 2 + r ^ 2 := by
  let g : ℂ → ℂ := fun z ↦ ((‖c‖ ^ 2 + r ^ 2 : ℝ) : ℂ) + 2 * (starRingEnd ℂ c) * (z - c)
  have hg_diff : Differentiable ℂ g := by fun_prop
  have heq : EqOn (fun z : ℂ ↦ ‖z‖ ^ 2) (fun z : ℂ ↦ (g z).re) (sphere c |r|) := by
    intro z hz
    have hzr : ‖z - c‖ ^ 2 = r ^ 2 := by rw [mem_sphere_iff_norm.1 hz, sq_abs]
    have hexp : ‖z‖ ^ 2 - ‖z - c‖ ^ 2 = ‖c‖ ^ 2 + (2 * (starRingEnd ℂ c) * (z - c)).re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
        conj_im, re_ofNat, im_ofNat]
      ring
    simp only [g, add_re, ofReal_re]; linarith
  have hg_int : CircleIntegrable g c r := hg_diff.continuous.continuousOn.circleIntegrable'
  rw [Real.circleAverage_congr_sphere heq]
  change Real.circleAverage (reCLM ∘ g) c r = _
  rw [reCLM.circleAverage_comp_comm hg_int, hg_diff.differentiableOn.diffContOnCl.circleAverage]
  have hgc : g c = ((‖c‖ ^ 2 + r ^ 2 : ℝ) : ℂ) := by simp [g]
  rw [hgc, reCLM_apply, ofReal_re]

private lemma circleAverage_re_herglotzRieszKernel_eq_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re) 0 1 = 1 := by
  have hf : DiffContOnCl ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) :=
    differentiable_const (1 : ℂ) |>.differentiableOn.diffContOnCl
  have h1 := hf.circleAverage_re_herglotzRieszKernel_smul hw
  have hw_not_sphere : w ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.1 hw).ne
  have hint : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 w) • fun _ : ℂ ↦ (1 : ℂ))
      0 1 :=
    ((continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere hw_not_sphere)).smul continuousOn_const
      ).circleIntegrable'
  have hre : reCLM (Real.circleAverage
      ((Complex.re ∘ herglotzRieszKernel 0 w) • fun _ : ℂ ↦ (1 : ℂ)) 0 1) = 1 := by
    rw [h1]; rfl
  rw [← reCLM.circleAverage_comp_comm hint] at hre
  simpa [Function.comp_def] using hre

private noncomputable def poissonDiskHolomorphic (v : ℂ → ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (v ζ : ℂ)) 0 1

private noncomputable def poissonDiskExt (v : ℂ → ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ < 1 then (poissonDiskHolomorphic v w).re else v w

private lemma poissonDiskExt_zero {v : ℂ → ℝ} (hv : ContinuousOn v (closedBall (0 : ℂ) 1)) :
    poissonDiskExt v 0 = Real.circleAverage v 0 1 := by
  have hv_int : CircleIntegrable v 0 1 :=
    (hv.mono (by simpa using sphere_subset_closedBall)).circleIntegrable'
  have h0_not : (0 : ℂ) ∉ sphere (0 : ℂ) |(1 : ℝ)| := by simp
  have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
  rw [poissonDiskExt, ite_eq_left h0_lt, poissonDiskHolomorphic,
    re_circleAverage_herglotzRieszKernel_smul hv_int h0_not]
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  have hζ_norm : ‖ζ‖ = 1 := by simpa using hζ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ_norm
  simp [herglotzRieszKernel_def, div_self hζ_ne]

private lemma differentiableOn_poissonDiskHolomorphic {v : ℂ → ℝ}
    (hv : ContinuousOn v (closedBall (0 : ℂ) 1)) :
    DifferentiableOn ℂ (poissonDiskHolomorphic v) (ball (0 : ℂ) 1) := by
  have hv_c : ContinuousOn (fun ζ : ℂ ↦ (v ζ : ℂ)) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    continuous_ofReal.comp_continuousOn (hv.mono (by simpa using sphere_subset_closedBall))
  refine (differentiableOn_circleAverage_herglotzRieszKernel_smul
    hv_c.circleIntegrable').mono fun w hw ↦ ?_
  rw [mem_compl_iff, abs_one, mem_sphere_zero_iff_norm]
  exact (mem_ball_zero_iff.1 hw).ne

private lemma circleAverage_poissonDiskExt {v : ℂ → ℝ}
    (hv : ContinuousOn v (closedBall (0 : ℂ) 1)) {w : ℂ} {r : ℝ}
    (hw : w ∈ ball (0 : ℂ) 1) (hsub : closedBall w |r| ⊆ ball (0 : ℂ) 1) :
    Real.circleAverage (poissonDiskExt v) w r = poissonDiskExt v w := by
  have hH_diff : DifferentiableOn ℂ (poissonDiskHolomorphic v) (closedBall w |r|) :=
    (differentiableOn_poissonDiskHolomorphic hv).mono hsub
  have hH_dc : DiffContOnCl ℂ (poissonDiskHolomorphic v) (ball w |r|) :=
    ⟨hH_diff.mono ball_subset_closedBall,
      hH_diff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hH_int : CircleIntegrable (poissonDiskHolomorphic v) w r :=
    (hH_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have heq : EqOn (poissonDiskExt v) (reCLM ∘ poissonDiskHolomorphic v) (sphere w |r|) :=
    fun z hz ↦ by simp [poissonDiskExt, mem_ball_zero_iff.1 (hsub (sphere_subset_closedBall hz))]
  rw [Real.circleAverage_congr_sphere heq, reCLM.circleAverage_comp_comm hH_int,
    hH_dc.circleAverage, poissonDiskExt, ite_eq_left (mem_ball_zero_iff.1 hw), reCLM_apply]

private lemma poissonKernel_pointwise_bound {v : ℂ → ℝ} {M ε δ₁ : ℝ}
    (hM : ∀ x ∈ closedBall (0 : ℂ) 1, ‖v x‖ ≤ M) (hM_nn : 0 ≤ M) (hε : 0 < ε) (hδ₁_pos : 0 < δ₁)
    {z₀ w : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) (hz₀_eq : ‖z₀‖ = 1)
    (hδ₁ : ∀ ⦃x : ℂ⦄, x ∈ closedBall (0 : ℂ) 1 → dist x z₀ < δ₁ → dist (v x) (v z₀) < ε / 2)
    (hw_lt : ‖w‖ < 1) (hw_d1 : ‖w - z₀‖ < δ₁ / 2) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|) :
    |(herglotzRieszKernel 0 w ζ).re * (v ζ - v z₀)| ≤
      (ε / 2) * (herglotzRieszKernel 0 w ζ).re + (4 * M / (δ₁ / 2) ^ 2) * ‖w - z₀‖ := by
  rw [abs_one] at hζ
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw_lt
  have hk_nonneg : 0 ≤ (herglotzRieszKernel 0 w ζ).re := by
    have hle := le_re_herglotzRieszKernel hζ hw_ball
    have hpos : 0 ≤ (1 - ‖w - 0‖) / (1 + ‖w - 0‖) :=
      div_nonneg (by simp [hw_lt.le]) (by positivity)
    simpa [herglotzRieszKernel_def] using hpos.trans hle
  rw [abs_mul, abs_of_nonneg hk_nonneg]
  by_cases hnear : dist ζ z₀ < δ₁
  · have hv_lt : |v ζ - v z₀| ≤ ε / 2 := (hδ₁ (sphere_subset_closedBall hζ) hnear).le
    have h2 : 0 ≤ (4 * M / (δ₁ / 2) ^ 2) * ‖w - z₀‖ := by positivity
    nlinarith
  · push Not at hnear
    have hdenom_ge : δ₁ / 2 ≤ ‖ζ - w‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub ζ w z₀
      rw [dist_eq_norm] at hnear; linarith
    have hk_poisson : (herglotzRieszKernel 0 w ζ).re = (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 := by
      have hp := congr_fun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)).symm ζ
      simpa [poissonKernel_def, mem_sphere_zero_iff_norm.1 hζ] using hp
    have hnum_nonneg : 0 ≤ 1 - ‖w‖ ^ 2 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw_lt.le
      linarith
    have hnum_le : 1 - ‖w‖ ^ 2 ≤ 2 * ‖w - z₀‖ := by
      have hnorm_diff : 1 - ‖w‖ ≤ ‖w - z₀‖ := by
        have h := norm_sub_norm_le z₀ w
        rwa [hz₀_eq, norm_sub_rev] at h
      nlinarith [norm_nonneg w]
    have hk_le : (herglotzRieszKernel 0 w ζ).re ≤ (2 * ‖w - z₀‖) / (δ₁ / 2) ^ 2 := by
      rw [hk_poisson]
      have hsq_le : (δ₁ / 2) ^ 2 ≤ ‖ζ - w‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (ζ - w)]) hdenom_ge
      exact (div_le_div_of_nonneg_left hnum_nonneg (by positivity) hsq_le).trans
        (div_le_div_of_nonneg_right hnum_le (by positivity))
    have hv_bound : |v ζ - v z₀| ≤ 2 * M := by
      have h1 : |v ζ| ≤ M := Real.norm_eq_abs (v ζ) ▸ hM ζ (sphere_subset_closedBall hζ)
      have h2 : |v z₀| ≤ M := Real.norm_eq_abs (v z₀) ▸ hM z₀ hz₀
      linarith [abs_sub (v ζ) (v z₀)]
    have hprod_le : (herglotzRieszKernel 0 w ζ).re * |v ζ - v z₀| ≤
        (4 * M / (δ₁ / 2) ^ 2) * ‖w - z₀‖ := by
      calc (herglotzRieszKernel 0 w ζ).re * |v ζ - v z₀|
          ≤ ((2 * ‖w - z₀‖) / (δ₁ / 2) ^ 2) * (2 * M) :=
            mul_le_mul hk_le hv_bound (abs_nonneg _) (by positivity)
        _ = (4 * M / (δ₁ / 2) ^ 2) * ‖w - z₀‖ := by ring
    linarith [mul_nonneg (half_pos hε).le hk_nonneg]

private lemma continuousOn_poissonDiskExt {v : ℂ → ℝ}
    (hv : ContinuousOn v (closedBall (0 : ℂ) 1)) :
    ContinuousOn (poissonDiskExt v) (closedBall (0 : ℂ) 1) := by
  have hv_int : CircleIntegrable v 0 1 :=
    (hv.mono (by simpa using sphere_subset_closedBall)).circleIntegrable'
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hv
  have hM_nn : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0 (mem_closedBall_self zero_le_one))
  intro z₀ hz₀
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz₀) with hz₀_lt | hz₀_eq
  · have hH_cont : ContinuousAt (fun w ↦ (poissonDiskHolomorphic v w).re) z₀ :=
      continuous_re.continuousAt.comp
        ((differentiableOn_poissonDiskHolomorphic hv).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀_lt)))
    refine (hH_cont.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀_lt)] with w hw
    simp [poissonDiskExt, mem_ball_zero_iff.1 hw]
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 (hv z₀ hz₀) (ε / 2) (half_pos hε)
    let C : ℝ := 4 * M / (δ₁ / 2) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let δ : ℝ := min (δ₁ / 2) (ε / (2 * (C + 1)))
    refine ⟨δ, lt_min (half_pos hδ₁_pos) (by positivity), fun w hw_cb hw_dist ↦ ?_⟩
    rw [show poissonDiskExt v z₀ = v z₀ by simp [poissonDiskExt, hz₀_eq]]
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw_cb) with hw_lt | hw_eq
    · have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw_lt
      have hw_not : w ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
        rw [abs_one, mem_sphere_zero_iff_norm]; exact hw_lt.ne
      have hp_eq : poissonDiskExt v w =
          Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v ζ) 0 1 := by
        rw [poissonDiskExt, ite_eq_left hw_lt, poissonDiskHolomorphic,
          re_circleAverage_herglotzRieszKernel_smul hv_int hw_not]; rfl
      have hk_cont : ContinuousOn (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re)
          (sphere (0 : ℂ) |(1 : ℝ)|) :=
        continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw_not)
      have hkv_int : CircleIntegrable (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v ζ) 0 1 :=
        (hk_cont.mul (hv.mono (by simpa using sphere_subset_closedBall))).circleIntegrable'
      have hkc_int : CircleIntegrable (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v z₀) 0 1 :=
        (hk_cont.mul continuousOn_const).circleIntegrable'
      have hconst_avg :
          Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v z₀) 0 1 = v z₀ := by
        have hsmul : (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v z₀) =
            fun ζ ↦ v z₀ • (herglotzRieszKernel 0 w ζ).re := by funext ζ; simp [mul_comm]
        rw [hsmul, Real.circleAverage_fun_smul, circleAverage_re_herglotzRieszKernel_eq_one hw_ball,
          smul_eq_mul, mul_one]
      have hdiff_eq : poissonDiskExt v w - v z₀ =
          Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * (v ζ - v z₀)) 0 1 := by
        calc poissonDiskExt v w - v z₀
          _ = Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v ζ) 0 1 -
                Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * v z₀) 0 1 := by
              rw [hp_eq, hconst_avg]
          _ = Real.circleAverage (fun ζ ↦ (herglotzRieszKernel 0 w ζ).re * (v ζ - v z₀)) 0 1 := by
              rw [← Real.circleAverage_fun_sub hkv_int hkc_int]; congr 1; funext ζ; ring
      have habs_int : CircleIntegrable
          (fun ζ ↦ |(herglotzRieszKernel 0 w ζ).re * (v ζ - v z₀)|) 0 1 :=
        (continuous_abs.comp_continuousOn (hk_cont.mul ((hv.mono
          (by simpa using sphere_subset_closedBall)).sub continuousOn_const))).circleIntegrable'
      have hek_int : CircleIntegrable (fun ζ ↦ (ε / 2) * (herglotzRieszKernel 0 w ζ).re) 0 1 :=
        (continuousOn_const.mul hk_cont).circleIntegrable'
      have hrhs_int : CircleIntegrable
          (fun ζ ↦ (ε / 2) * (herglotzRieszKernel 0 w ζ).re + C * ‖w - z₀‖) 0 1 :=
        hek_int.add (circleIntegrable_const _ _ _)
      have hrhs_avg : Real.circleAverage
          (fun ζ ↦ (ε / 2) * (herglotzRieszKernel 0 w ζ).re + C * ‖w - z₀‖) 0 1 =
          ε / 2 + C * ‖w - z₀‖ := by
        rw [Real.circleAverage_fun_add (f₁ := fun ζ ↦ (ε / 2) * (herglotzRieszKernel 0 w ζ).re)
          (f₂ := fun _ ↦ C * ‖w - z₀‖) hek_int (circleIntegrable_const _ _ _),
          Real.circleAverage_const]
        change Real.circleAverage (fun ζ ↦ (ε / 2) • (herglotzRieszKernel 0 w ζ).re) 0 1 + _ = _
        rw [Real.circleAverage_fun_smul, circleAverage_re_herglotzRieszKernel_eq_one hw_ball,
          smul_eq_mul, mul_one]
      have hw_d1 : ‖w - z₀‖ < δ₁ / 2 := (dist_eq_norm w z₀ ▸ hw_dist).trans_le (min_le_left _ _)
      rw [Real.dist_eq, hdiff_eq]
      refine Real.abs_circleAverage_le_circleAverage_abs.trans_lt ((Real.circleAverage_mono habs_int
        hrhs_int fun ζ hζ ↦ poissonKernel_pointwise_bound hM hM_nn hε hδ₁_pos hz₀ hz₀_eq hδ₁
        hw_lt hw_d1 hζ).trans_lt ?_)
      rw [hrhs_avg]
      have hw_eps : ‖w - z₀‖ < ε / (2 * (C + 1)) :=
        (dist_eq_norm w z₀ ▸ hw_dist).trans_le (min_le_right _ _)
      have hC1_pos : 0 < C + 1 := by linarith
      have hmul_lt : C * ‖w - z₀‖ < (C + 1) * (ε / (2 * (C + 1))) :=
        (by nlinarith [norm_nonneg (w - z₀)] : C * ‖w - z₀‖ ≤ (C + 1) * ‖w - z₀‖).trans_lt
          (mul_lt_mul_of_pos_left hw_eps hC1_pos)
      have hsimp : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by field_simp [hC1_pos.ne']
      linarith
    · rw [show poissonDiskExt v w = v w by simp [poissonDiskExt, hw_eq]]
      exact (hδ₁ hw_cb (hw_dist.trans (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hδ₁_pos)))).trans (half_lt_self hε)

/-- Local-to-global submean principle on the closed unit disc: if `v : ℂ → ℝ` is continuous on
`closedBall 0 1` and satisfies the local circle-average submean inequality around every interior
point `w ∈ ball 0 1`, then `v 0 ≤ Real.circleAverage v 0 1`. -/
theorem le_circleAverage_zero_one_of_local_submean {v : ℂ → ℝ}
    (hv_cont : ContinuousOn v (closedBall (0 : ℂ) 1))
    (hv_sub : ∀ w ∈ ball (0 : ℂ) 1, ∃ δ > 0, ∀ r ∈ Ioo 0 δ, v w ≤ Real.circleAverage v w r) :
    v 0 ≤ Real.circleAverage v 0 1 := by
  rw [← poissonDiskExt_zero hv_cont]
  by_contra! hgt
  let η : ℝ := (v 0 - poissonDiskExt v 0) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let d : ℂ → ℝ := fun w ↦ v w - poissonDiskExt v w + η * (‖w‖ ^ 2 - 1)
  have hd_cont : ContinuousOn d (closedBall (0 : ℂ) 1) :=
    (hv_cont.sub (continuousOn_poissonDiskExt hv_cont)).add (by fun_prop)
  obtain ⟨w₀, hw₀_cb, hw₀_max⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hd_cont
  have hd0_pos : 0 < d 0 := by
    dsimp [d, η]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    linarith
  have hdw₀_pos : 0 < d w₀ :=
    hd0_pos.trans_le (isMaxOn_iff.1 hw₀_max 0 (mem_closedBall_self zero_le_one))
  have hw₀_lt : ‖w₀‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw₀_cb) fun h_eq ↦ ?_
    exact hdw₀_pos.ne' (by simp [d, poissonDiskExt, h_eq])
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw₀_lt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hv_sub w₀ hw₀_ball
  let r : ℝ := min (δ / 2) ((1 - ‖w₀‖) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by linarith)
  have hr_mem : r ∈ Ioo 0 δ := ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩
  have hsub_ball : closedBall w₀ |r| ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [abs_of_pos hr_pos, mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_le_insert' z w₀, min_le_right (δ / 2) ((1 - ‖w₀‖) / 2)]
  have hsub_cb : sphere w₀ |r| ⊆ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall.trans (hsub_ball.trans ball_subset_closedBall)
  have hv_int : CircleIntegrable v w₀ r := (hv_cont.mono hsub_cb).circleIntegrable'
  have hp_int : CircleIntegrable (poissonDiskExt v) w₀ r :=
    ((continuousOn_poissonDiskExt hv_cont).mono hsub_cb).circleIntegrable'
  have hq_int : CircleIntegrable (fun z : ℂ ↦ η * (‖z‖ ^ 2 - 1)) w₀ r :=
    ContinuousOn.circleIntegrable' (by fun_prop)
  have hd_int : CircleIntegrable d w₀ r := (hd_cont.mono hsub_cb).circleIntegrable'
  have havg_le : Real.circleAverage d w₀ r ≤ d w₀ :=
    Real.circleAverage_mono_on_of_le_circle hd_int fun z hz ↦
      isMaxOn_iff.1 hw₀_max z (hsub_cb hz)
  have hq_avg : Real.circleAverage (fun z : ℂ ↦ η * (‖z‖ ^ 2 - 1)) w₀ r =
      η * (‖w₀‖ ^ 2 + r ^ 2 - 1) := by
    have hsmul : (fun z : ℂ ↦ η * (‖z‖ ^ 2 - 1)) = fun z : ℂ ↦ η • (‖z‖ ^ 2 - 1) := rfl
    have hsq_int : CircleIntegrable (fun z : ℂ ↦ ‖z‖ ^ 2) w₀ r :=
      ContinuousOn.circleIntegrable' (by fun_prop)
    rw [hsmul, Real.circleAverage_fun_smul, Real.circleAverage_fun_sub (f₁ := fun z : ℂ ↦ ‖z‖ ^ 2)
      (f₂ := fun _ ↦ (1 : ℝ)) hsq_int (circleIntegrable_const _ _ _),
      circleAverage_norm_sq, Real.circleAverage_const, smul_eq_mul]
  have havg_eq : Real.circleAverage d w₀ r =
      Real.circleAverage v w₀ r - poissonDiskExt v w₀ + η * (‖w₀‖ ^ 2 + r ^ 2 - 1) := by
    have hvp_int : CircleIntegrable (fun z ↦ v z - poissonDiskExt v z) w₀ r := hv_int.sub hp_int
    rw [Real.circleAverage_fun_add (f₁ := fun z ↦ v z - poissonDiskExt v z)
      (f₂ := fun z ↦ η * (‖z‖ ^ 2 - 1)) hvp_int hq_int,
      Real.circleAverage_fun_sub hv_int hp_int,
      circleAverage_poissonDiskExt hv_cont hw₀_ball hsub_ball, hq_avg]
  have hv_le : v w₀ ≤ Real.circleAverage v w₀ r := hδ_sub r hr_mem
  have hr2_pos : 0 < η * r ^ 2 := mul_pos hη (sq_pos_of_pos hr_pos)
  dsimp [d] at havg_le
  nlinarith


end Papers.arxiv_2408_02453
