module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.VariationalEquations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Polar Variational Classification for Circle Catenaries

This module establishes the full classification of critical curves of `polarCircleEnergy` on
preconnected open intervals into rays from the origin and regular angular reparametrizations of
solutions to `IsCatenaryODE` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_12947.polarCurve_mem_rayFromOrigin_of_eq_const`,
  `Papers.arxiv_2405_12947.isCircleCatenaryPolar_iff_of_isPreconnected`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*), Section `\label{s2}` (`\label{pr1}`, `\eqref{eq2}`, lines 91--118).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2405_12947

/-! ### 1. Polar Variational Classification -/

/-- If the angular coordinate $\theta$ is constant on $I$ and $r(s) > 0$ on $I$, then the polar
curve $s \mapsto r(s)(\cos \theta(s), \sin \theta(s))$ lies on the ray from the origin at angle
$\theta(s_0)$. -/
theorem polarCurve_mem_rayFromOrigin_of_eq_const {I : Set ℝ} {r θ : ℝ → ℝ}
    (hr : ∀ s ∈ I, 0 < r s) {s₀ : ℝ} (hθ : ∀ s ∈ I, θ s = θ s₀) :
    ∀ s ∈ I, polarCurve r θ s ∈ rayFromOrigin (θ s₀) := by
  intro s hs; rw [polarCurve_apply, hθ s hs]
  exact polarCoords_mem_rayFromOrigin (hr s hs).le (θ s₀)

private noncomputable def polarSpeed (r θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  √(r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2)

private noncomputable def polarAngMomentum (r θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  r s ^ 2 * |r s - 1| * deriv θ s / polarSpeed r θ s

private noncomputable def polarRadWeight (r θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  |r s - 1| * deriv r s / polarSpeed r θ s

private noncomputable def polarRadSource (r θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  |r s - 1| / (r s - 1) * polarSpeed r θ s +
    |r s - 1| * (r s * deriv θ s ^ 2 / polarSpeed r θ s)

private noncomputable def polarRadWeightDeriv (r θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (|r s - 1| / (r s - 1) * deriv r s) * (deriv r s / polarSpeed r θ s) +
    |r s - 1| * ((deriv (deriv r) s * polarSpeed r θ s -
      deriv r s * ((r s * deriv r s * deriv θ s ^ 2 +
        r s ^ 2 * deriv θ s * deriv (deriv θ) s + deriv r s * deriv (deriv r) s) /
        polarSpeed r θ s)) / polarSpeed r θ s ^ 2)

private noncomputable def polarAngMomentumDeriv (r θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((2 * r s * deriv r s * |r s - 1| +
      r s ^ 2 * (|r s - 1| / (r s - 1) * deriv r s)) * deriv θ s +
      r s ^ 2 * |r s - 1| * deriv (deriv θ) s) / polarSpeed r θ s -
    (r s ^ 2 * |r s - 1| * deriv θ s) *
      ((r s * deriv r s * deriv θ s ^ 2 +
        r s ^ 2 * deriv θ s * deriv (deriv θ) s + deriv r s * deriv (deriv r) s) /
        polarSpeed r θ s) / polarSpeed r θ s ^ 2

private lemma hasDerivAt_polarSpeed {r θ : ℝ → ℝ} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hθ : ContDiffAt ℝ 2 θ s)
    (hspd : 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) :
    HasDerivAt (polarSpeed r θ)
      ((r s * deriv r s * deriv θ s ^ 2 +
        r s ^ 2 * deriv θ s * deriv (deriv θ) s + deriv r s * deriv (deriv r) s) /
        polarSpeed r θ s) s := by
  have hrs := hr.differentiableAt two_ne_zero
  have hdrs := differentiableAt_deriv_of_contDiffAt_two hr
  have hdθs := differentiableAt_deriv_of_contDiffAt_two hθ
  have hQ : HasDerivAt (fun t ↦ r t ^ 2 * deriv θ t ^ 2 + deriv r t ^ 2)
      (2 * (r s * deriv r s * deriv θ s ^ 2 +
        r s ^ 2 * deriv θ s * deriv (deriv θ) s + deriv r s * deriv (deriv r) s)) s :=
    (((by simpa [sq] using (hrs.hasDerivAt.fun_mul hrs.hasDerivAt).congr_deriv (by ring) :
      HasDerivAt (fun t ↦ r t ^ 2) (2 * r s * deriv r s) s).fun_mul
      (by simpa [sq] using (hdθs.hasDerivAt.fun_mul hdθs.hasDerivAt).congr_deriv (by ring) :
        HasDerivAt (fun t ↦ deriv θ t ^ 2) (2 * deriv θ s * deriv (deriv θ) s) s)).add
      (by simpa [sq] using (hdrs.hasDerivAt.fun_mul hdrs.hasDerivAt).congr_deriv (by ring) :
        HasDerivAt (fun t ↦ deriv r t ^ 2) (2 * deriv r s * deriv (deriv r) s) s)).congr_deriv
      (by ring)
  refine (hQ.sqrt hspd.ne').congr_deriv ?_
  dsimp [polarSpeed]
  field_simp [(Real.sqrt_pos.mpr hspd).ne']

private lemma hasDerivAt_polarRadWeight {r θ : ℝ → ℝ} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hθ : ContDiffAt ℝ 2 θ s) (hr1 : r s ≠ 1)
    (hspd : 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) :
    HasDerivAt (polarRadWeight r θ) (polarRadWeightDeriv r θ s) s := by
  have hrs := hr.differentiableAt two_ne_zero
  have hdrs := differentiableAt_deriv_of_contDiffAt_two hr
  have habs : HasDerivAt (fun t ↦ |r t - 1|) (|r s - 1| / (r s - 1) * deriv r s) s := by
    simpa using hasDerivAt_abs_rpow_const (hrs.hasDerivAt.sub_const 1) (sub_ne_zero.mpr hr1) 1
  have hS := hasDerivAt_polarSpeed hr hθ hspd
  have hBeq : polarRadWeight r θ = fun t ↦ |r t - 1| * (deriv r t / polarSpeed r θ t) := by
    ext t; dsimp [polarRadWeight]; ring
  rw [hBeq]
  exact habs.fun_mul (hdrs.hasDerivAt.div hS (Real.sqrt_pos.mpr hspd).ne')

private lemma hasDerivAt_polarAngMomentum {r θ : ℝ → ℝ} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hθ : ContDiffAt ℝ 2 θ s) (hr1 : r s ≠ 1)
    (hspd : 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) :
    HasDerivAt (polarAngMomentum r θ) (polarAngMomentumDeriv r θ s) s := by
  have hrs := hr.differentiableAt two_ne_zero
  have hdθs := differentiableAt_deriv_of_contDiffAt_two hθ
  have hr2 : HasDerivAt (fun t ↦ r t ^ 2) (2 * r s * deriv r s) s := by
    simpa [sq] using (hrs.hasDerivAt.fun_mul hrs.hasDerivAt).congr_deriv (by ring)
  have habs : HasDerivAt (fun t ↦ |r t - 1|) (|r s - 1| / (r s - 1) * deriv r s) s := by
    simpa using hasDerivAt_abs_rpow_const (hrs.hasDerivAt.sub_const 1) (sub_ne_zero.mpr hr1) 1
  refine (((hr2.fun_mul habs).fun_mul hdθs.hasDerivAt).div
    (hasDerivAt_polarSpeed hr hθ hspd) (Real.sqrt_pos.mpr hspd).ne').congr_deriv ?_
  dsimp [polarAngMomentumDeriv, polarSpeed]
  field_simp [(Real.sqrt_pos.mpr hspd).ne']

private lemma hasDerivAt_integral_box {F F' : ℝ → ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hF_cont : ContinuousOn F.uncurry (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂))
    (hF'_cont : ContinuousOn F'.uncurry (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂))
    (hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun t ↦ F t s) (F' ε s) ε) :
    HasDerivAt (fun ε ↦ ∫ s in s₁..s₂, F ε s) (∫ s in s₁..s₂, F' 0 s) 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hF'_cont.norm
  have huIoc : Set.uIoc s₁ s₂ ⊆ Set.Icc s₁ s₂ := by
    rw [Set.uIoc_of_le hs]; exact Set.Ioc_subset_Icc_self
  have hball_sub : Metric.ball (0 : ℝ) δ ⊆ Metric.closedBall (0 : ℝ) δ :=
    Metric.ball_subset_closedBall
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun ε hε ↦ ?_)
    (?_)
    (?_)
    (Filter.Eventually.of_forall fun s hs_mem ε hε ↦ ?_)
    (intervalIntegrable_const (c := max B 0))
    (Filter.Eventually.of_forall fun s hs_mem ε hε ↦ ?_)).2
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [Set.uIoc_of_le hs]
    exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs_mem ↦ ⟨hball_sub hε, Set.Ioc_subset_Icc_self hs_mem⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs_mem ↦ ⟨Metric.mem_closedBall_self hδ.le, hs_mem⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [Set.uIoc_of_le hs]
    exact hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs_mem ↦ ⟨Metric.mem_closedBall_self hδ.le, Set.Ioc_subset_Icc_self hs_mem⟩
  · have h1 : ‖F' ε s‖ ≤ B :=
      hB ⟨(ε, s), ⟨hball_sub hε, huIoc hs_mem⟩, rfl⟩
    exact h1.trans (le_max_left B 0)
  · exact hdiff ε hε s (huIoc hs_mem)

private lemma hasDerivAt_polarCircleEnergy {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {r θ ηr ηθ : ℝ → ℝ}
    (hr_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 r s)
    (hθ_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 θ s)
    (hr1 : ∀ s ∈ Set.Icc s₁ s₂, r s ≠ 1)
    (hspd : ∀ s ∈ Set.Icc s₁ s₂, 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2)
    (hηr_cd : ContDiff ℝ 2 ηr) (hηθ_cd : ContDiff ℝ 2 ηθ) :
    HasDerivAt
      (fun ε : ℝ ↦ polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s) (fun s ↦ θ s + ε * ηθ s))
      (∫ s in s₁..s₂,
        (polarRadSource r θ s * ηr s + polarRadWeight r θ s * deriv ηr s +
          polarAngMomentum r θ s * deriv ηθ s))
      0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simpa [polarCircleEnergy_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hr_c : ContinuousOn r (Set.Icc s₁ s₂) :=
    fun s h ↦ (hr_cd s h).continuousAt.continuousWithinAt
  have hdr_c : ContinuousOn (deriv r) (Set.Icc s₁ s₂) :=
    fun s h ↦ (differentiableAt_deriv_of_contDiffAt_two (hr_cd s h)).continuousAt.continuousWithinAt
  have hdθ_c : ContinuousOn (deriv θ) (Set.Icc s₁ s₂) :=
    fun s h ↦ (differentiableAt_deriv_of_contDiffAt_two (hθ_cd s h)).continuousAt.continuousWithinAt
  have hηr_c : Continuous ηr := hηr_cd.continuous
  have hdηr_c : Continuous (deriv ηr) := (contDiff_deriv_of_contDiff_two hηr_cd).continuous
  have hdηθ_c : Continuous (deriv ηθ) := (contDiff_deriv_of_contDiff_two hηθ_cd).continuous
  obtain ⟨δ₁, hδ₁, hsub_ne⟩ := exists_uniform_perturbation_bound hs
    (hr_c.sub continuousOn_const) hηr_c.continuousOn fun s h ↦ sub_ne_zero.mpr (hr1 s h)
  let Q : ℝ → ℝ → ℝ := fun ε s ↦
    (r s + ε * ηr s) ^ 2 * (deriv θ s + ε * deriv ηθ s) ^ 2 + (deriv r s + ε * deriv ηr s) ^ 2
  have hQ0_c : ContinuousOn (Q 0) (Set.Icc s₁ s₂) :=
    (((hr_c.pow 2).mul (hdθ_c.pow 2)).add (hdr_c.pow 2)).congr fun s _ ↦ by dsimp [Q]; ring
  obtain ⟨sm, hsm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs) hQ0_c
  have hm_pos : 0 < Q 0 sm := by
    have h0 : Q 0 sm = r sm ^ 2 * deriv θ sm ^ 2 + deriv r sm ^ 2 := by dsimp [Q]; ring
    rw [h0]; exact hspd sm hsm
  let K₀ : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc s₁ s₂
  have hr0 := hr_c.comp (continuousOn_snd (s := K₀)) fun _ hp ↦ (Set.mem_prod.mp hp).2
  have hdr0 := hdr_c.comp (continuousOn_snd (s := K₀)) fun _ hp ↦ (Set.mem_prod.mp hp).2
  have hdθ0 := hdθ_c.comp (continuousOn_snd (s := K₀)) fun _ hp ↦ (Set.mem_prod.mp hp).2
  have hηr0 := hηr_c.continuousOn.comp (continuousOn_snd (s := K₀))
    fun _ hp ↦ (Set.mem_prod.mp hp).2
  have hdηr0 := hdηr_c.continuousOn.comp (continuousOn_snd (s := K₀))
    fun _ hp ↦ (Set.mem_prod.mp hp).2
  have hdηθ0 := hdηθ_c.continuousOn.comp (continuousOn_snd (s := K₀))
    fun _ hp ↦ (Set.mem_prod.mp hp).2
  have hQ_c : ContinuousOn Q.uncurry K₀ :=
    (((hr0.add (continuousOn_fst.mul hηr0)).pow 2).mul
      ((hdθ0.add (continuousOn_fst.mul hdηθ0)).pow 2)).add
      ((hdr0.add (continuousOn_fst.mul hdηr0)).pow 2)
  let P : ℝ → ℝ → ℝ := fun ε s ↦
    2 * r s * ηr s * (deriv θ s + ε * deriv ηθ s) ^ 2 +
      ε * ηr s ^ 2 * (deriv θ s + ε * deriv ηθ s) ^ 2 +
      r s ^ 2 * (2 * deriv θ s * deriv ηθ s + ε * deriv ηθ s ^ 2) +
      (2 * deriv r s * deriv ηr s + ε * deriv ηr s ^ 2)
  have hP_c : ContinuousOn P.uncurry K₀ := by
    have hdΘ0 := hdθ0.add (continuousOn_fst.mul hdηθ0)
    exact (((((continuousOn_const.mul hr0).mul hηr0).mul (hdΘ0.pow 2)).add
      ((continuousOn_fst.mul (hηr0.pow 2)).mul (hdΘ0.pow 2))).add
      ((hr0.pow 2).mul (((continuousOn_const.mul hdθ0).mul hdηθ0).add
        (continuousOn_fst.mul (hdηθ0.pow 2))))).add
      (((continuousOn_const.mul hdr0).mul hdηr0).add (continuousOn_fst.mul (hdηr0.pow 2)))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).bddAbove_image hP_c.norm
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
  let δ : ℝ := min δ₁ (min 1 (Q 0 sm / (2 * M')))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min zero_lt_one (div_pos hm_pos (by positivity)))
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc s₁ s₂
  have hK_K₀ : K ⊆ K₀ := Set.prod_mono
    (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)))
    Set.Subset.rfl
  have hSub_ne_K : ∀ p ∈ K, r p.2 + p.1 * ηr p.2 - 1 ≠ 0 := fun p hp heq ↦
    hsub_ne p.1 ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hp.1) p.2 hp.2
      (by dsimp; linarith)
  have hQ_pos_K : ∀ p ∈ K, 0 < Q p.1 p.2 := by
    intro p hp
    have hP_le : |P p.1 p.2| ≤ M' := by
      have h1 : ‖P.uncurry p‖ ≤ M := hM ⟨p, hK_K₀ hp, rfl⟩
      rw [Real.norm_eq_abs] at h1
      change |P p.1 p.2| ≤ M at h1
      dsimp [M']
      linarith [le_abs_self (P p.1 p.2), le_max_left M 0]
    have hp1 : |p.1| ≤ Q 0 sm / (2 * M') := by
      have h := hp.1; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
      exact h.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hdiff_Q : Q p.1 p.2 - Q 0 p.2 = p.1 * P p.1 p.2 := by dsimp [Q, P]; ring
    have habs_diff : |p.1 * P p.1 p.2| ≤ Q 0 sm / 2 := by
      rw [abs_mul]
      calc |p.1| * |P p.1 p.2| ≤ (Q 0 sm / (2 * M')) * M' :=
            mul_le_mul hp1 hP_le (abs_nonneg _) (div_nonneg hm_pos.le (by positivity))
        _ = Q 0 sm / 2 := by field_simp [hM'_pos.ne']
    have hle := neg_abs_le (p.1 * P p.1 p.2)
    have hmin_s : Q 0 sm ≤ Q 0 p.2 := hmin hp.2
    linarith
  let F : ℝ → ℝ → ℝ := fun ε s ↦ |r s + ε * ηr s - 1| * √(Q ε s)
  let F' : ℝ → ℝ → ℝ := fun ε s ↦
    (|r s + ε * ηr s - 1| / (r s + ε * ηr s - 1) * ηr s) * √(Q ε s) +
      |r s + ε * ηr s - 1| *
        (((r s + ε * ηr s) * ηr s * (deriv θ s + ε * deriv ηθ s) ^ 2 +
          (r s + ε * ηr s) ^ 2 * (deriv θ s + ε * deriv ηθ s) * deriv ηθ s +
          (deriv r s + ε * deriv ηr s) * deriv ηr s) / √(Q ε s))
  have hR_K := (hr0.add (continuousOn_fst.mul hηr0)).mono hK_K₀
  have hdR_K := (hdr0.add (continuousOn_fst.mul hdηr0)).mono hK_K₀
  have hdΘ_K := (hdθ0.add (continuousOn_fst.mul hdηθ0)).mono hK_K₀
  have hAbs_K : ContinuousOn (fun p : ℝ × ℝ ↦ |r p.2 + p.1 * ηr p.2 - 1|) K :=
    (hR_K.sub continuousOn_const).abs
  have hSqrt_K := (hQ_c.mono hK_K₀).sqrt
  have hF_cont : ContinuousOn F.uncurry K := hAbs_K.mul hSqrt_K
  have hF'_cont : ContinuousOn F'.uncurry K :=
    (((hAbs_K.div (hR_K.sub continuousOn_const) hSub_ne_K).mul (hηr0.mono hK_K₀)).mul
      hSqrt_K).add
      (hAbs_K.mul (((((hR_K.mul (hηr0.mono hK_K₀)).mul (hdΘ_K.pow 2)).add
        (((hR_K.pow 2).mul hdΘ_K).mul (hdηθ0.mono hK_K₀))).add
        (hdR_K.mul (hdηr0.mono hK_K₀))).div
        hSqrt_K fun p hp ↦ (Real.sqrt_pos.mpr (hQ_pos_K p hp)).ne'))
  have hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun t ↦ F t s) (F' ε s) ε := by
    intro ε hε s hs_mem
    have hpK : (ε, s) ∈ K := ⟨Metric.ball_subset_closedBall hε, hs_mem⟩
    have hR_d : HasDerivAt (fun t : ℝ ↦ r s + t * ηr s) (ηr s) ε :=
      ((hasDerivAt_const ε (r s)).add ((hasDerivAt_id ε).mul_const (ηr s))).congr_deriv (by simp)
    have habs_d : HasDerivAt (fun t : ℝ ↦ |r s + t * ηr s - 1|)
        (|r s + ε * ηr s - 1| / (r s + ε * ηr s - 1) * ηr s) ε := by
      simpa using hasDerivAt_abs_rpow_const (hR_d.sub_const 1) (hSub_ne_K (ε, s) hpK) 1
    have hdR_d : HasDerivAt (fun t : ℝ ↦ deriv r s + t * deriv ηr s) (deriv ηr s) ε :=
      ((hasDerivAt_const ε (deriv r s)).add
        ((hasDerivAt_id ε).mul_const (deriv ηr s))).congr_deriv (by simp)
    have hdΘ_d : HasDerivAt (fun t : ℝ ↦ deriv θ s + t * deriv ηθ s) (deriv ηθ s) ε :=
      ((hasDerivAt_const ε (deriv θ s)).add
        ((hasDerivAt_id ε).mul_const (deriv ηθ s))).congr_deriv (by simp)
    have hQ_d : HasDerivAt (fun t ↦ Q t s)
        (2 * ((r s + ε * ηr s) * ηr s * (deriv θ s + ε * deriv ηθ s) ^ 2 +
          (r s + ε * ηr s) ^ 2 * (deriv θ s + ε * deriv ηθ s) * deriv ηθ s +
          (deriv r s + ε * deriv ηr s) * deriv ηr s)) ε := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (r s + t * ηr s) ^ 2) (2 * (r s + ε * ηr s) * ηr s) ε := by
        simpa [sq] using (hR_d.fun_mul hR_d).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ (deriv θ s + t * deriv ηθ s) ^ 2)
          (2 * (deriv θ s + ε * deriv ηθ s) * deriv ηθ s) ε := by
        simpa [sq] using (hdΘ_d.fun_mul hdΘ_d).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ ↦ (deriv r s + t * deriv ηr s) ^ 2)
          (2 * (deriv r s + ε * deriv ηr s) * deriv ηr s) ε := by
        simpa [sq] using (hdR_d.fun_mul hdR_d).congr_deriv (by ring)
      exact ((h1.fun_mul h2).add h3).congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun t ↦ √(Q t s))
        (((r s + ε * ηr s) * ηr s * (deriv θ s + ε * deriv ηθ s) ^ 2 +
          (r s + ε * ηr s) ^ 2 * (deriv θ s + ε * deriv ηθ s) * deriv ηθ s +
          (deriv r s + ε * deriv ηr s) * deriv ηr s) / √(Q ε s)) ε := by
      refine (hQ_d.sqrt (hQ_pos_K (ε, s) hpK).ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr (hQ_pos_K (ε, s) hpK)).ne']
    exact habs_d.fun_mul hsqrt_d
  have hint_deriv := hasDerivAt_integral_box hδ hs hF_cont hF'_cont hdiff
  have hcongr_E :
      (fun ε : ℝ ↦ polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s) (fun s ↦ θ s + ε * ηθ s)) =
        fun ε : ℝ ↦ ∫ s in s₁..s₂, F ε s := by
    ext ε; rw [polarCircleEnergy_def]
    refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
    rw [Set.uIcc_of_le hs] at hs_mem
    have hrs := (hr_cd s hs_mem).differentiableAt two_ne_zero
    have hθs := (hθ_cd s hs_mem).differentiableAt two_ne_zero
    have hηrs := (hηr_cd.differentiable two_ne_zero).differentiableAt (x := s)
    have hηθs := (hηθ_cd.differentiable two_ne_zero).differentiableAt (x := s)
    have hdr_s : deriv (fun t ↦ r t + ε * ηr t) s = deriv r s + ε * deriv ηr s :=
      (hrs.hasDerivAt.add (hηrs.hasDerivAt.const_mul ε)).deriv
    have hdθ_s : deriv (fun t ↦ θ t + ε * ηθ t) s = deriv θ s + ε * deriv ηθ s :=
      (hθs.hasDerivAt.add (hηθs.hasDerivAt.const_mul ε)).deriv
    simp only [F, Q, hdr_s, hdθ_s]
  rw [hcongr_E]
  refine hint_deriv.congr_deriv ?_
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp [F', Q, polarRadSource, polarRadWeight, polarAngMomentum, polarSpeed]
  simp only [zero_mul, add_zero]
  ring

private lemma hasDerivAt_polarCircleEnergy_ibp {s₁ s₂ : ℝ} (hs : s₁ < s₂) {r θ ηr ηθ : ℝ → ℝ}
    (hr_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 r s)
    (hθ_cd : ∀ s ∈ Set.Icc s₁ s₂, ContDiffAt ℝ 2 θ s)
    (hr1 : ∀ s ∈ Set.Icc s₁ s₂, r s ≠ 1)
    (hspd : ∀ s ∈ Set.Icc s₁ s₂, 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2)
    (hηr_cd : ContDiff ℝ 2 ηr) (hηθ_cd : ContDiff ℝ 2 ηθ)
    (hηr₁ : ηr s₁ = 0) (hηr₂ : ηr s₂ = 0) (hηθ₁ : ηθ s₁ = 0) (hηθ₂ : ηθ s₂ = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s) (fun s ↦ θ s + ε * ηθ s))
      (∫ s in s₁..s₂,
        ((polarRadSource r θ s - polarRadWeightDeriv r θ s) * ηr s -
          polarAngMomentumDeriv r θ s * ηθ s))
      0 := by
  have hv := hasDerivAt_polarCircleEnergy hs.le hr_cd hθ_cd hr1 hspd hηr_cd hηθ_cd
  have hr_c : ContinuousOn r (Set.Icc s₁ s₂) :=
    fun s h ↦ (hr_cd s h).continuousAt.continuousWithinAt
  have hdr_c : ContinuousOn (deriv r) (Set.Icc s₁ s₂) :=
    fun s h ↦ (differentiableAt_deriv_of_contDiffAt_two (hr_cd s h)).continuousAt.continuousWithinAt
  have hdθ_c : ContinuousOn (deriv θ) (Set.Icc s₁ s₂) :=
    fun s h ↦ (differentiableAt_deriv_of_contDiffAt_two (hθ_cd s h)).continuousAt.continuousWithinAt
  have hddr_c : ContinuousOn (deriv (deriv r)) (Set.Icc s₁ s₂) :=
    fun s h ↦ (continuousAt_deriv_deriv_of_contDiffAt_two (hr_cd s h)).continuousWithinAt
  have hddθ_c : ContinuousOn (deriv (deriv θ)) (Set.Icc s₁ s₂) :=
    fun s h ↦ (continuousAt_deriv_deriv_of_contDiffAt_two (hθ_cd s h)).continuousWithinAt
  have hS_c : ContinuousOn (polarSpeed r θ) (Set.Icc s₁ s₂) :=
    (((hr_c.pow 2).mul (hdθ_c.pow 2)).add (hdr_c.pow 2)).sqrt
  have hS_ne : ∀ s ∈ Set.Icc s₁ s₂, polarSpeed r θ s ≠ 0 :=
    fun s h ↦ (Real.sqrt_pos.mpr (hspd s h)).ne'
  have hsub_ne : ∀ s ∈ Set.Icc s₁ s₂, r s - 1 ≠ 0 := fun s h ↦ sub_ne_zero.mpr (hr1 s h)
  have hAbs_c : ContinuousOn (fun s ↦ |r s - 1|) (Set.Icc s₁ s₂) :=
    (hr_c.sub continuousOn_const).abs
  have hQ'_c := (((hr_c.mul hdr_c).mul (hdθ_c.pow 2)).add
    (((hr_c.pow 2).mul hdθ_c).mul hddθ_c)).add (hdr_c.mul hddr_c)
  have hAr_c : ContinuousOn (polarRadSource r θ) (Set.Icc s₁ s₂) :=
    ((hAbs_c.div (hr_c.sub continuousOn_const) hsub_ne).mul hS_c).add
      (hAbs_c.mul ((hr_c.mul (hdθ_c.pow 2)).div hS_c hS_ne))
  have hBr_c : ContinuousOn (polarRadWeight r θ) (Set.Icc s₁ s₂) :=
    (hAbs_c.mul hdr_c).div hS_c hS_ne
  have hBθ_c : ContinuousOn (polarAngMomentum r θ) (Set.Icc s₁ s₂) :=
    (((hr_c.pow 2).mul hAbs_c).mul hdθ_c).div hS_c hS_ne
  have hBr'_c : ContinuousOn (polarRadWeightDeriv r θ) (Set.Icc s₁ s₂) :=
    ((((hAbs_c.div (hr_c.sub continuousOn_const) hsub_ne).mul hdr_c).mul
      (hdr_c.div hS_c hS_ne)).add
      (hAbs_c.mul (((hddr_c.mul hS_c).sub (hdr_c.mul (hQ'_c.div hS_c hS_ne))).div
        (hS_c.pow 2) fun s h ↦ pow_ne_zero 2 (hS_ne s h))))
  have hBθ'_c : ContinuousOn (polarAngMomentumDeriv r θ) (Set.Icc s₁ s₂) :=
    ((((((continuousOn_const.mul hr_c).mul hdr_c).mul hAbs_c).add
      ((hr_c.pow 2).mul ((hAbs_c.div (hr_c.sub continuousOn_const) hsub_ne).mul hdr_c))).mul
      hdθ_c).add (((hr_c.pow 2).mul hAbs_c).mul hddθ_c)).div hS_c hS_ne |>.sub
      (((((hr_c.pow 2).mul hAbs_c).mul hdθ_c).mul (hQ'_c.div hS_c hS_ne)).div
        (hS_c.pow 2) fun s h ↦ pow_ne_zero 2 (hS_ne s h))
  have hibp_r := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := s₁) (b := s₂) (u := polarRadWeight r θ) (v := ηr)
    (u' := polarRadWeightDeriv r θ) (v' := deriv ηr)
    (by rwa [Set.uIcc_of_le hs.le])
    (by rw [Set.uIcc_of_le hs.le]; exact hηr_cd.continuous.continuousOn)
    (fun s h ↦ hasDerivAt_polarRadWeight (hr_cd s (Set.Ioo_subset_Icc_self
      (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h)))
      (hθ_cd s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h)))
      (hr1 s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h)))
      (hspd s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h))))
    (fun s _ ↦ (hηr_cd.differentiable two_ne_zero).differentiableAt.hasDerivAt)
    (hBr'_c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hs.le)
    ((contDiff_deriv_of_contDiff_two hηr_cd).continuous.intervalIntegrable _ _)
  have hibp_θ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := s₁) (b := s₂) (u := polarAngMomentum r θ) (v := ηθ)
    (u' := polarAngMomentumDeriv r θ) (v' := deriv ηθ)
    (by rwa [Set.uIcc_of_le hs.le])
    (by rw [Set.uIcc_of_le hs.le]; exact hηθ_cd.continuous.continuousOn)
    (fun s h ↦ hasDerivAt_polarAngMomentum (hr_cd s (Set.Ioo_subset_Icc_self
      (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h)))
      (hθ_cd s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h)))
      (hr1 s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h)))
      (hspd s (Set.Ioo_subset_Icc_self (by rwa [min_eq_left hs.le, max_eq_right hs.le] at h))))
    (fun s _ ↦ (hηθ_cd.differentiable two_ne_zero).differentiableAt.hasDerivAt)
    (hBθ'_c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hs.le)
    ((contDiff_deriv_of_contDiff_two hηθ_cd).continuous.intervalIntegrable _ _)
  rw [hηr₁, hηr₂, mul_zero, mul_zero, sub_zero, zero_sub] at hibp_r
  rw [hηθ₁, hηθ₂, mul_zero, mul_zero, sub_zero, zero_sub] at hibp_θ
  have hint_Ar : IntervalIntegrable (fun s ↦ polarRadSource r θ s * ηr s)
      MeasureTheory.volume s₁ s₂ :=
    (hAr_c.mul hηr_cd.continuous.continuousOn).intervalIntegrable_of_Icc hs.le
  have hint_Br : IntervalIntegrable (fun s ↦ polarRadWeight r θ s * deriv ηr s)
      MeasureTheory.volume s₁ s₂ :=
    (hBr_c.mul
      (contDiff_deriv_of_contDiff_two hηr_cd).continuous.continuousOn).intervalIntegrable_of_Icc
      hs.le
  have hint_Bθ : IntervalIntegrable (fun s ↦ polarAngMomentum r θ s * deriv ηθ s)
      MeasureTheory.volume s₁ s₂ :=
    (hBθ_c.mul
      (contDiff_deriv_of_contDiff_two hηθ_cd).continuous.continuousOn).intervalIntegrable_of_Icc
      hs.le
  have hint_Br' : IntervalIntegrable (fun s ↦ polarRadWeightDeriv r θ s * ηr s)
      MeasureTheory.volume s₁ s₂ :=
    (hBr'_c.mul hηr_cd.continuous.continuousOn).intervalIntegrable_of_Icc hs.le
  have hint_Bθ' : IntervalIntegrable (fun s ↦ polarAngMomentumDeriv r θ s * ηθ s)
      MeasureTheory.volume s₁ s₂ :=
    (hBθ'_c.mul hηθ_cd.continuous.continuousOn).intervalIntegrable_of_Icc hs.le
  refine hv.congr_deriv ?_
  rw [intervalIntegral.integral_add (hint_Ar.add hint_Br) hint_Bθ,
    intervalIntegral.integral_add hint_Ar hint_Br, hibp_r, hibp_θ]
  simp only [← sub_eq_add_neg]
  rw [← intervalIntegral.integral_sub hint_Ar hint_Br',
    ← intervalIntegral.integral_sub (hint_Ar.sub hint_Br') hint_Bθ']
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

private lemma polar_r_eq_one_impossible {I : Set ℝ} {r θ : ℝ → ℝ}
    (hCat : IsCircleCatenaryPolar I r θ) {a b : ℝ} (hab : a < b) (hab_I : Set.Icc a b ⊆ I)
    (hr_one : ∀ s ∈ Set.Icc a b, r s = 1) : False := by
  rw [isCircleCatenaryPolar_iff] at hCat
  obtain ⟨hI, hr_cd, hθ_cd, hreg, hvar⟩ := hCat
  have hdr_zero : ∀ s ∈ Set.Icc a b, deriv r s = 0 := by
    have hIoo : ∀ s ∈ Set.Ioo a b, deriv r s = 0 := fun s hs ↦ by
      have heq : r =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using
          hr_one t (Set.Ioo_subset_Icc_self ht)
      rw [heq.deriv_eq, deriv_const]
    have hdr_c : ContinuousOn (deriv r) (Set.Icc a b) := fun s hs ↦
      (differentiableAt_deriv_of_contDiffAt_two
        (hr_cd.contDiffAt (hI.mem_nhds (hab_I hs)))).continuousAt.continuousWithinAt
    exact Set.EqOn.of_subset_closure hIoo hdr_c continuousOn_const Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  let η := smoothBumpC2 a b
  have hη_cd : ContDiff ℝ 2 η := contDiff_smoothBumpC2 a b
  have hv := hvar a b hab hab_I η 0 hη_cd contDiff_const
    (smoothBumpC2_eq_zero_of_le le_rfl) (smoothBumpC2_eq_zero_of_ge le_rfl) rfl rfl
  let g : ℝ → ℝ := fun ε ↦
    ∫ s in a..b, η s * √((1 + ε * η s) ^ 2 * deriv θ s ^ 2 + (ε * deriv η s) ^ 2)
  have hE_eq : ∀ ε : ℝ,
      polarCircleEnergy a b (fun s ↦ r s + ε * η s) (fun s ↦ θ s + ε * (0 : ℝ)) = |ε| * g ε := by
    intro ε; rw [polarCircleEnergy_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs_mem
    have hrs := (hr_cd.contDiffAt (hI.mem_nhds (hab_I hs_mem))).differentiableAt two_ne_zero
    have hηs := (hη_cd.differentiable two_ne_zero).differentiableAt (x := s)
    have hdr_s : deriv (fun t ↦ r t + ε * η t) s = ε * deriv η s := by
      have hsum := (hrs.hasDerivAt.add (hηs.hasDerivAt.const_mul ε)).deriv
      change deriv (r + fun y ↦ ε * η y) s = ε * deriv η s
      rw [hsum, hdr_zero s hs_mem, zero_add]
    have hdθ_s : deriv (fun t ↦ θ t + ε * (0 : ℝ)) s = deriv θ s := by simp
    rw [hr_one s hs_mem, hdr_s, hdθ_s, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (smoothBumpC2_nonneg a b s)]
    ring
  have hdθ_c : ContinuousOn (deriv θ) (Set.Icc a b) := fun s hs ↦
    (differentiableAt_deriv_of_contDiffAt_two
      (hθ_cd.contDiffAt (hI.mem_nhds (hab_I hs)))).continuousAt.continuousWithinAt
  let dθ_ext : ℝ → ℝ := fun s ↦ deriv θ (max a (min b s))
  have hdθ_ext_c : Continuous dθ_ext := hdθ_c.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hg_cont : Continuous g := by
    let F_ext : ℝ → ℝ → ℝ := fun ε s ↦
      η s * √((1 + ε * η s) ^ 2 * dθ_ext s ^ 2 + (ε * deriv η s) ^ 2)
    have hge : g = fun ε ↦ ∫ s in a..b, F_ext ε s := by
      ext ε; refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs_mem
      dsimp [g, F_ext, dθ_ext]; rw [min_eq_right hs_mem.2, max_eq_right hs_mem.1]
    rw [hge]
    have hF_ext_c : Continuous F_ext.uncurry := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ η p.2) := hη_cd.continuous.comp continuous_snd
      have h2 : Continuous (fun p : ℝ × ℝ ↦ dθ_ext p.2) := hdθ_ext_c.comp continuous_snd
      have h3 : Continuous (fun p : ℝ × ℝ ↦ deriv η p.2) :=
        (contDiff_deriv_of_contDiff_two hη_cd).continuous.comp continuous_snd
      exact h1.mul ((((continuous_const.add (continuous_fst.mul h1)).pow 2).mul (h2.pow 2)).add
        ((continuous_fst.mul h3).pow 2)).sqrt
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_ext_c a b
  have hg0_pos : 0 < g 0 := by
    have hg0_eq : g 0 = ∫ s in a..b, η s * |deriv θ s| :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp [Real.sqrt_sq_eq_abs]
    rw [hg0_eq]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hη_cd.continuous.continuousOn.mul hdθ_c.abs).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) hab.le)
      (fun s hs_ab ↦ ?_) hab
    have hspd := (hreg s (hab_I (Set.Ioo_subset_Icc_self hs_ab))).2
    rw [hr_one s (Set.Ioo_subset_Icc_self hs_ab), hdr_zero s (Set.Ioo_subset_Icc_self hs_ab)]
      at hspd
    have hdθ_ne : deriv θ s ≠ 0 := fun h0 ↦ by rw [h0] at hspd; linarith
    exact mul_pos (smoothBumpC2_pos hs_ab) (abs_pos.mpr hdθ_ne)
  exact corner_variation_contradiction hv hE_eq hg_cont hg0_pos

private lemma polar_angMomentum_const_on_Icc {I : Set ℝ} {r θ : ℝ → ℝ}
    (hCat : IsCircleCatenaryPolar I r θ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) (hsub : Set.Icc s₁ s₂ ⊆ I)
    (hr1 : ∀ s ∈ Set.Icc s₁ s₂, r s ≠ 1) :
    ∀ a ∈ Set.Icc s₁ s₂, ∀ b ∈ Set.Icc s₁ s₂,
      polarAngMomentum r θ a = polarAngMomentum r θ b := by
  rw [isCircleCatenaryPolar_iff] at hCat
  obtain ⟨hI, hr_cd, hθ_cd, hreg, hvar⟩ := hCat
  have hr_c : ContinuousOn r (Set.Icc s₁ s₂) := hr_cd.continuousOn.mono hsub
  have hdr_c : ContinuousOn (deriv r) (Set.Icc s₁ s₂) := fun s h ↦
    (differentiableAt_deriv_of_contDiffAt_two
      (hr_cd.contDiffAt (hI.mem_nhds (hsub h)))).continuousAt.continuousWithinAt
  have hdθ_c : ContinuousOn (deriv θ) (Set.Icc s₁ s₂) := fun s h ↦
    (differentiableAt_deriv_of_contDiffAt_two
      (hθ_cd.contDiffAt (hI.mem_nhds (hsub h)))).continuousAt.continuousWithinAt
  have hB_c : ContinuousOn (polarAngMomentum r θ) (Set.Icc s₁ s₂) :=
    (((hr_c.pow 2).mul (hr_c.sub continuousOn_const).abs).mul hdθ_c).div
      (((hr_c.pow 2).mul (hdθ_c.pow 2)).add (hdr_c.pow 2)).sqrt
      fun s h ↦ (Real.sqrt_pos.mpr (hreg s (hsub h)).2).ne'
  refine eq_const_on_Icc_of_integral_mul_deriv_eq_zero hs hB_c fun η hη hη₁ hη₂ ↦ ?_
  have hv1 := hvar s₁ s₂ hs hsub 0 η contDiff_const hη rfl rfl hη₁ hη₂
  have hv2 := hasDerivAt_polarCircleEnergy (ηr := (0 : ℝ → ℝ)) (ηθ := η) hs.le
    (fun s h ↦ hr_cd.contDiffAt (hI.mem_nhds (hsub h)))
    (fun s h ↦ hθ_cd.contDiffAt (hI.mem_nhds (hsub h)))
    hr1 (fun s h ↦ (hreg s (hsub h)).2) contDiff_const hη
  have heq := hv1.unique hv2
  have hcongr : (∫ s in s₁..s₂,
      (polarRadSource r θ s * (0 : ℝ → ℝ) s + polarRadWeight r θ s * deriv (0 : ℝ → ℝ) s +
        polarAngMomentum r θ s * deriv η s)) =
      ∫ s in s₁..s₂, polarAngMomentum r θ s * deriv η s :=
    intervalIntegral.integral_congr fun s _ ↦ by simp
  linarith

private lemma polar_angMomentum_const_of_isPreconnected {I : Set ℝ} (hconn : IsPreconnected I)
    {r θ : ℝ → ℝ} (hCat : IsCircleCatenaryPolar I r θ) :
    ∃ c : ℝ, ∀ s ∈ I, polarAngMomentum r θ s = c := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  refine ⟨polarAngMomentum r θ s₀, fun s hs ↦ ?_⟩
  have hCat' := hCat
  rw [isCircleCatenaryPolar_iff] at hCat'
  obtain ⟨hI, hr_cd, hθ_cd, hreg, _⟩ := hCat'
  have hB_cont : ContinuousOn (polarAngMomentum r θ) I := by
    have hr_c := hr_cd.continuousOn
    have hdr_c : ContinuousOn (deriv r) I := fun t ht ↦
      (differentiableAt_deriv_of_contDiffAt_two
        (hr_cd.contDiffAt (hI.mem_nhds ht))).continuousAt.continuousWithinAt
    have hdθ_c : ContinuousOn (deriv θ) I := fun t ht ↦
      (differentiableAt_deriv_of_contDiffAt_two
        (hθ_cd.contDiffAt (hI.mem_nhds ht))).continuousAt.continuousWithinAt
    exact (((hr_c.pow 2).mul (hr_c.sub continuousOn_const).abs).mul hdθ_c).div
      (((hr_c.pow 2).mul (hdθ_c.pow 2)).add (hdr_c.pow 2)).sqrt
      fun t ht ↦ (Real.sqrt_pos.mpr (hreg t ht).2).ne'
  have hseg : ∀ u v : ℝ, u ∈ I → v ∈ I → u < v →
      polarAngMomentum r θ u = polarAngMomentum r θ v := by
    intro u v hu hv huv
    have huv_I : Set.Icc u v ⊆ I := hconn.ordConnected.out hu hv
    by_cases hno1 : ∀ t ∈ Set.Icc u v, r t ≠ 1
    · exact polar_angMomentum_const_on_Icc hCat huv huv_I hno1 u ⟨le_rfl, huv.le⟩ v ⟨huv.le, le_rfl⟩
    · push Not at hno1
      let Z : Set ℝ := Set.Icc u v ∩ r ⁻¹' {1}
      have hZ_ne : Z.Nonempty := by obtain ⟨t, ht1, ht2⟩ := hno1; exact ⟨t, ht1, ht2⟩
      have hZ_cl : IsClosed Z :=
        (hr_cd.continuousOn.mono huv_I).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_singleton
      let t₁ : ℝ := sInf Z
      let t₂ : ℝ := sSup Z
      have ht₁_mem : t₁ ∈ Z := hZ_cl.csInf_mem hZ_ne ⟨u, fun _ h ↦ h.1.1⟩
      have ht₂_mem : t₂ ∈ Z := hZ_cl.csSup_mem hZ_ne ⟨v, fun _ h ↦ h.1.2⟩
      have hBt₁ : polarAngMomentum r θ t₁ = 0 := by
        dsimp [polarAngMomentum]; rw [show r t₁ = 1 from ht₁_mem.2]; simp
      have hBt₂ : polarAngMomentum r θ t₂ = 0 := by
        dsimp [polarAngMomentum]; rw [show r t₂ = 1 from ht₂_mem.2]; simp
      have hBu : polarAngMomentum r θ u = 0 := by
        rcases eq_or_lt_of_le ht₁_mem.1.1 with hu_eq | hut₁
        · rw [hu_eq]; exact hBt₁
        · have hlim : Tendsto (polarAngMomentum r θ) (𝓝[<] t₁) (𝓝 (polarAngMomentum r θ t₁)) :=
            (hB_cont.continuousAt (hI.mem_nhds (huv_I ht₁_mem.1))).tendsto.mono_left
              nhdsWithin_le_nhds
          have hev : ∀ᶠ w in 𝓝[<] t₁, polarAngMomentum r θ w = polarAngMomentum r θ u := by
            filter_upwards [Ioo_mem_nhdsLT hut₁] with w hw
            refine polar_angMomentum_const_on_Icc hCat hw.1
              ((Set.Icc_subset_Icc le_rfl (hw.2.le.trans ht₁_mem.1.2)).trans huv_I)
              (fun x hx hr1 ↦ ?_) w ⟨hw.1.le, le_rfl⟩ u ⟨le_rfl, hw.1.le⟩
            have hle : t₁ ≤ x := csInf_le ⟨u, fun _ h ↦ h.1.1⟩
              ⟨⟨hx.1, hx.2.trans (hw.2.le.trans ht₁_mem.1.2)⟩, hr1⟩
            linarith [hx.2, hw.2]
          have hne_bot : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
          rw [← hBt₁]
          exact tendsto_nhds_unique (tendsto_const_nhds.congr'
            (hev.mono fun _ h ↦ h.symm)) hlim
      have hBv : polarAngMomentum r θ v = 0 := by
        rcases eq_or_lt_of_le ht₂_mem.1.2 with hv_eq | ht₂v
        · rw [← hv_eq]; exact hBt₂
        · have hlim : Tendsto (polarAngMomentum r θ) (𝓝[>] t₂) (𝓝 (polarAngMomentum r θ t₂)) :=
            (hB_cont.continuousAt (hI.mem_nhds (huv_I ht₂_mem.1))).tendsto.mono_left
              nhdsWithin_le_nhds
          have hev : ∀ᶠ w in 𝓝[>] t₂, polarAngMomentum r θ w = polarAngMomentum r θ v := by
            filter_upwards [Ioo_mem_nhdsGT ht₂v] with w hw
            refine polar_angMomentum_const_on_Icc hCat hw.2
              ((Set.Icc_subset_Icc (ht₂_mem.1.1.trans hw.1.le) le_rfl).trans huv_I)
              (fun x hx hr1 ↦ ?_) w ⟨le_rfl, hw.2.le⟩ v ⟨hw.2.le, le_rfl⟩
            have hge : x ≤ t₂ := le_csSup ⟨v, fun _ h ↦ h.1.2⟩
              ⟨⟨(ht₂_mem.1.1.trans hw.1.le).trans hx.1, hx.2⟩, hr1⟩
            linarith [hx.1, hw.1]
          have hne_bot : (𝓝[>] t₂).NeBot := nhdsGT_neBot t₂
          rw [← hBt₂]
          exact tendsto_nhds_unique (tendsto_const_nhds.congr'
            (hev.mono fun _ h ↦ h.symm)) hlim
      rw [hBu, hBv]
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · exact hseg s s₀ hs hs₀ hlt
  · rfl
  · exact (hseg s₀ s hs₀ hs hgt).symm

private lemma polar_reparam_chain_and_el {I : Set ℝ} (hI : IsOpen I) {r θ r_tilde : ℝ → ℝ}
    (hr_cd : ContDiffOn ℝ 2 r I) (hθ_cd : ContDiffOn ℝ 2 θ I)
    (hrt_cd : ContDiffOn ℝ 2 r_tilde (θ '' I)) (hθI_open : IsOpen (θ '' I))
    (hrt_eq : ∀ s ∈ I, r s = r_tilde (θ s)) {s : ℝ} (hs : s ∈ I) :
    r s * (r s - 1) * (deriv θ s * deriv (deriv r) s - deriv r s * deriv (deriv θ) s) -
      deriv θ s * ((3 * r s - 2) * deriv r s ^ 2 + (2 * r s - 1) * r s ^ 2 * deriv θ s ^ 2) =
    deriv θ s ^ 3 * (r_tilde (θ s) * (r_tilde (θ s) - 1) * deriv (deriv r_tilde) (θ s) -
      ((3 * r_tilde (θ s) - 2) * deriv r_tilde (θ s) ^ 2 +
        (2 * r_tilde (θ s) - 1) * r_tilde (θ s) ^ 2)) := by
  have hr_at := hr_cd.contDiffAt (hI.mem_nhds hs)
  have hθ_at := hθ_cd.contDiffAt (hI.mem_nhds hs)
  have hrt_at := hrt_cd.contDiffAt (hθI_open.mem_nhds ⟨s, hs, rfl⟩)
  have hcomp_ev : r =ᶠ[𝓝 s] r_tilde ∘ θ := by
    filter_upwards [hI.mem_nhds hs] with t ht using hrt_eq t ht
  have hc1 : deriv r s = deriv r_tilde (θ s) * deriv θ s := by
    rw [hcomp_ev.deriv_eq]
    exact deriv_comp s (hrt_at.differentiableAt two_ne_zero) (hθ_at.differentiableAt two_ne_zero)
  have hc2 : deriv (deriv r) s =
      deriv (deriv r_tilde) (θ s) * deriv θ s ^ 2 +
        deriv r_tilde (θ s) * deriv (deriv θ) s := by
    have hcomp_d : deriv r =ᶠ[𝓝 s] fun t ↦ deriv r_tilde (θ t) * deriv θ t := by
      filter_upwards [hI.mem_nhds hs] with t ht
      have hrt_t :=
        (hrt_cd.contDiffAt (hθI_open.mem_nhds ⟨t, ht, rfl⟩)).differentiableAt two_ne_zero
      have hev_t : r =ᶠ[𝓝 t] r_tilde ∘ θ := by
        filter_upwards [hI.mem_nhds ht] with w hw using hrt_eq w hw
      rw [hev_t.deriv_eq]
      exact deriv_comp t hrt_t ((hθ_cd.contDiffAt (hI.mem_nhds ht)).differentiableAt two_ne_zero)
    rw [hcomp_d.deriv_eq]
    have hd_rt : HasDerivAt (fun t ↦ deriv r_tilde (θ t))
        (deriv (deriv r_tilde) (θ s) * deriv θ s) s :=
      ((differentiableAt_deriv_of_contDiffAt_two hrt_at).hasDerivAt.comp s
        (hθ_at.differentiableAt two_ne_zero).hasDerivAt)
    rw [(hd_rt.fun_mul (differentiableAt_deriv_of_contDiffAt_two hθ_at).hasDerivAt).deriv]; ring
  rw [hrt_eq s hs, hc1, hc2]; ring

/-- Classification of polar circle catenaries: on an open preconnected set $I \subseteq \mathbb{R}$,
a regular $C^2$ polar curve $(r, \theta)$ is a critical point of `polarCircleEnergy` if and only
if either $\theta$ is constant on $I$ (a ray from the origin) or $\theta'$ never vanishes and
$r \ne 1$ on $I$ and $r = \tilde{r} \circ \theta$ for a $C^2$ solution $\tilde{r}$ of
`IsCatenaryODE` on $\theta(I)$. -/
theorem isCircleCatenaryPolar_iff_of_isPreconnected {I : Set ℝ} (hI : IsOpen I)
    (hconn : IsPreconnected I) {r θ : ℝ → ℝ}
    (hr_cd : ContDiffOn ℝ 2 r I) (hθ_cd : ContDiffOn ℝ 2 θ I)
    (hreg : ∀ s ∈ I, 0 < r s ∧ 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) :
    IsCircleCatenaryPolar I r θ ↔
      (∃ θ₀ : ℝ, ∀ s ∈ I, θ s = θ₀) ∨
        ((∀ s ∈ I, deriv θ s ≠ 0 ∧ r s ≠ 1) ∧
          ∃ r_tilde : ℝ → ℝ, IsCatenaryODE (θ '' I) r_tilde ∧ ∀ s ∈ I, r s = r_tilde (θ s)) := by
  have hdθ_c : ContinuousOn (deriv θ) I := fun s hs ↦
    (differentiableAt_deriv_of_contDiffAt_two
      (hθ_cd.contDiffAt (hI.mem_nhds hs))).continuousAt.continuousWithinAt
  have hdr_c : ContinuousOn (deriv r) I := fun s hs ↦
    (differentiableAt_deriv_of_contDiffAt_two
      (hr_cd.contDiffAt (hI.mem_nhds hs))).continuousAt.continuousWithinAt
  constructor
  · intro hCat
    obtain ⟨c, hc⟩ := polar_angMomentum_const_of_isPreconnected hconn hCat
    by_cases hθ0_ex : ∃ s₁ ∈ I, deriv θ s₁ = 0
    · left
      obtain ⟨s₁, hs₁, hdθ₁⟩ := hθ0_ex
      have hc0 : c = 0 := by rw [← hc s₁ hs₁]; dsimp [polarAngMomentum]; rw [hdθ₁]; simp
      have hprod0 : ∀ s ∈ I, |r s - 1| * deriv θ s = 0 := by
        intro s hs; have h := hc s hs; rw [hc0] at h; dsimp [polarAngMomentum] at h
        have hnum := (div_eq_zero_iff.mp h).resolve_right (Real.sqrt_pos.mpr (hreg s hs).2).ne'
        rw [mul_assoc] at hnum
        exact (mul_eq_zero.mp hnum).resolve_left (pow_ne_zero 2 (hreg s hs).1.ne')
      have hdθ_all0 : ∀ s ∈ I, deriv θ s = 0 := by
        intro s₂ hs₂; by_contra hdθ₂
        have hne12 : s₁ ≠ s₂ := fun heq ↦ hdθ₂ (heq ▸ hdθ₁)
        rcases lt_or_gt_of_ne hne12 with h12 | h21
        · have hseg_I : Set.Icc s₁ s₂ ⊆ I := hconn.ordConnected.out hs₁ hs₂
          let Z := Set.Icc s₁ s₂ ∩ deriv θ ⁻¹' {0}
          have hZ_cl : IsClosed Z :=
            (hdθ_c.mono hseg_I).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
          let tStar := sSup Z
          have htStar : tStar ∈ Z :=
            hZ_cl.csSup_mem ⟨s₁, ⟨le_rfl, h12.le⟩, hdθ₁⟩ ⟨s₂, fun _ h ↦ h.1.2⟩
          have ht_lt : tStar < s₂ := lt_of_le_of_ne htStar.1.2 fun heq ↦ hdθ₂ (heq ▸ htStar.2)
          refine polar_r_eq_one_impossible hCat ht_lt
            ((Set.Icc_subset_Icc htStar.1.1 le_rfl).trans hseg_I) fun t ht ↦ ?_
          rcases eq_or_lt_of_le ht.1 with ht_eq | hlt_t
          · rw [← ht_eq]
            have hlim : Tendsto r (𝓝[>] tStar) (𝓝 (r tStar)) :=
              (hr_cd.continuousOn.continuousAt
                (hI.mem_nhds (hseg_I htStar.1))).tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ w in 𝓝[>] tStar, r w = 1 := by
              filter_upwards [Ioo_mem_nhdsGT ht_lt] with w hw
              have hw_ne : deriv θ w ≠ 0 := fun h0 ↦
                not_le.mpr hw.1 (le_csSup ⟨s₂, fun _ h ↦ h.1.2⟩
                  ⟨⟨htStar.1.1.trans hw.1.le, hw.2.le⟩, h0⟩)
              exact sub_eq_zero.mp (abs_eq_zero.mp
                ((mul_eq_zero.mp
                  (hprod0 w (hseg_I ⟨htStar.1.1.trans hw.1.le, hw.2.le⟩))).resolve_right hw_ne))
            have hne_bot : (𝓝[>] tStar).NeBot := nhdsGT_neBot tStar
            exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
          · have ht_ne : deriv θ t ≠ 0 := fun h0 ↦
              not_le.mpr hlt_t (le_csSup ⟨s₂, fun _ h ↦ h.1.2⟩ ⟨⟨htStar.1.1.trans ht.1, ht.2⟩, h0⟩)
            exact sub_eq_zero.mp (abs_eq_zero.mp
              ((mul_eq_zero.mp
                (hprod0 t (hseg_I ⟨htStar.1.1.trans ht.1, ht.2⟩))).resolve_right ht_ne))
        · have hseg_I : Set.Icc s₂ s₁ ⊆ I := hconn.ordConnected.out hs₂ hs₁
          let Z := Set.Icc s₂ s₁ ∩ deriv θ ⁻¹' {0}
          have hZ_cl : IsClosed Z :=
            (hdθ_c.mono hseg_I).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
          let tStar := sInf Z
          have htStar : tStar ∈ Z :=
            hZ_cl.csInf_mem ⟨s₁, ⟨h21.le, le_rfl⟩, hdθ₁⟩ ⟨s₂, fun _ h ↦ h.1.1⟩
          have hs₂_lt : s₂ < tStar := lt_of_le_of_ne htStar.1.1 fun heq ↦ hdθ₂ (heq.symm ▸ htStar.2)
          refine polar_r_eq_one_impossible hCat hs₂_lt
            ((Set.Icc_subset_Icc le_rfl htStar.1.2).trans hseg_I) fun t ht ↦ ?_
          rcases eq_or_lt_of_le ht.2 with ht_eq | hlt_t
          · rw [ht_eq]
            have hlim : Tendsto r (𝓝[<] tStar) (𝓝 (r tStar)) :=
              (hr_cd.continuousOn.continuousAt
                (hI.mem_nhds (hseg_I htStar.1))).tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ w in 𝓝[<] tStar, r w = 1 := by
              filter_upwards [Ioo_mem_nhdsLT hs₂_lt] with w hw
              have hw_ne : deriv θ w ≠ 0 := fun h0 ↦
                not_le.mpr hw.2 (csInf_le ⟨s₂, fun _ h ↦ h.1.1⟩
                  ⟨⟨hw.1.le, hw.2.le.trans htStar.1.2⟩, h0⟩)
              exact sub_eq_zero.mp (abs_eq_zero.mp
                ((mul_eq_zero.mp
                  (hprod0 w (hseg_I ⟨hw.1.le, hw.2.le.trans htStar.1.2⟩))).resolve_right hw_ne))
            have hne_bot : (𝓝[<] tStar).NeBot := nhdsLT_neBot tStar
            exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
          · have ht_ne : deriv θ t ≠ 0 := fun h0 ↦
              not_le.mpr hlt_t (csInf_le ⟨s₂, fun _ h ↦ h.1.1⟩ ⟨⟨ht.1, ht.2.trans htStar.1.2⟩, h0⟩)
            exact sub_eq_zero.mp (abs_eq_zero.mp
              ((mul_eq_zero.mp
                (hprod0 t (hseg_I ⟨ht.1, ht.2.trans htStar.1.2⟩))).resolve_right ht_ne))
      exact ⟨θ s₁, fun s hs ↦ hI.is_const_of_deriv_eq_zero hconn
        (fun t ht ↦ (hθ_cd.differentiableOn two_ne_zero t ht)) hdθ_all0 hs hs₁⟩
    · right
      push Not at hθ0_ex
      have hr1_all : ∀ s ∈ I, r s ≠ 1 := by
        intro s₁ hs₁ hr₁
        have hc0 : c = 0 := by rw [← hc s₁ hs₁]; dsimp [polarAngMomentum]; rw [hr₁]; simp
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI s₁ hs₁
        have hab : s₁ - δ / 2 < s₁ + δ / 2 := by linarith
        have hab_I : Set.Icc (s₁ - δ / 2) (s₁ + δ / 2) ⊆ I := fun t ht ↦
          hball (Metric.mem_ball.mpr
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
        refine polar_r_eq_one_impossible hCat hab hab_I fun t ht ↦ ?_
        have h := hc t (hab_I ht); rw [hc0] at h; dsimp [polarAngMomentum] at h
        have hnum :=
          (div_eq_zero_iff.mp h).resolve_right (Real.sqrt_pos.mpr (hreg t (hab_I ht)).2).ne'
        have habs0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right
          (hθ0_ex t (hab_I ht)))).resolve_left (pow_ne_zero 2 (hreg t (hab_I ht)).1.ne'))
        exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
      refine ⟨fun s hs ↦ ⟨hθ0_ex s hs, hr1_all s hs⟩, ?_⟩
      have hsign : (∀ s ∈ I, 0 < deriv θ s) ∨ (∀ s ∈ I, deriv θ s < 0) := by
        by_cases hpos_ex : ∃ s₁ ∈ I, 0 < deriv θ s₁
        · left; obtain ⟨s₁, hs₁, hp₁⟩ := hpos_ex
          intro s₂ hs₂; by_contra hle; push Not at hle
          have hlt2 : deriv θ s₂ < 0 := lt_of_le_of_ne hle (hθ0_ex s₂ hs₂)
          rcases le_total s₁ s₂ with h12 | h21
          · have hseg : Set.Icc s₁ s₂ ⊆ I := hconn.ordConnected.out hs₁ hs₂
            obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' h12 (hdθ_c.mono hseg) ⟨hlt2.le, hp₁.le⟩
            exact hθ0_ex w (hseg hw) hw0
          · have hseg : Set.Icc s₂ s₁ ⊆ I := hconn.ordConnected.out hs₂ hs₁
            obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc h21 (hdθ_c.mono hseg) ⟨hlt2.le, hp₁.le⟩
            exact hθ0_ex w (hseg hw) hw0
        · right; push Not at hpos_ex
          exact fun s hs ↦ lt_of_le_of_ne (hpos_ex s hs) (hθ0_ex s hs)
      have hinj : Set.InjOn θ I := by
        rcases hsign with hpos | hneg
        · exact (strictMonoOn_of_deriv_pos hconn.convex hθ_cd.continuousOn
            fun s hs ↦ hpos s (interior_subset hs)).injOn
        · exact (strictAntiOn_of_deriv_neg hconn.convex hθ_cd.continuousOn
            fun s hs ↦ hneg s (interior_subset hs)).injOn
      let τ : ℝ → ℝ := Function.invFunOn θ I
      have hτ_left : ∀ s ∈ I, τ (θ s) = s := fun s hs ↦ hinj.leftInvOn_invFunOn hs
      have hτ_mem : ∀ u ∈ θ '' I, τ u ∈ I := by
        rintro _ ⟨s, hs, rfl⟩; rw [hτ_left s hs]; exact hs
      have hloc_inv : ∀ s₀ ∈ I, ∃ V : Set ℝ, IsOpen V ∧ θ s₀ ∈ V ∧ V ⊆ θ '' I ∧
          ContDiffOn ℝ 2 τ V := by
        intro s₀ hs₀
        have hθ_at : ContDiffAt ℝ 2 θ s₀ := hθ_cd.contDiffAt (hI.mem_nhds hs₀)
        have hst : HasStrictDerivAt θ (deriv θ s₀) s₀ :=
          hθ_at.hasStrictDerivAt (hθ_at.differentiableAt two_ne_zero).hasDerivAt two_ne_zero
        let heq := hst.hasStrictFDerivAt_equiv (hθ0_ex s₀ hs₀)
        let φ := hθ_at.toOpenPartialHomeomorph θ heq.hasFDerivAt two_ne_zero
        let U₀ := φ.source ∩ I
        have hV_open := φ.isOpen_image_of_subset_source (φ.open_source.inter hI)
          Set.inter_subset_left
        refine ⟨φ '' U₀, hV_open,
          ⟨s₀, ⟨hθ_at.mem_toOpenPartialHomeomorph_source heq.hasFDerivAt two_ne_zero, hs₀⟩, rfl⟩,
          Set.image_mono Set.inter_subset_right, ?_⟩
        intro u hu
        obtain ⟨s, ⟨hs_φ, hs_I⟩, rfl⟩ := hu
        have hθs_at : ContDiffAt ℝ 2 θ s := hθ_cd.contDiffAt (hI.mem_nhds hs_I)
        have hst' : HasStrictDerivAt θ (deriv θ s) s :=
          hθs_at.hasStrictDerivAt (hθs_at.differentiableAt two_ne_zero).hasDerivAt two_ne_zero
        let heq' := hst'.hasStrictFDerivAt_equiv (hθ0_ex s hs_I)
        let ψ := hθs_at.toOpenPartialHomeomorph θ heq'.hasFDerivAt two_ne_zero
        have hψ_symm : ContDiffAt ℝ 2 ψ.symm (θ s) :=
          hθs_at.to_localInverse heq'.hasFDerivAt two_ne_zero
        have hτ_eq_ψ : τ =ᶠ[𝓝 (θ s)] ψ.symm := by
          have hImg_open := ψ.isOpen_image_of_subset_source (ψ.open_source.inter hI)
            Set.inter_subset_left
          filter_upwards [hImg_open.mem_nhds
            ⟨s, ⟨hθs_at.mem_toOpenPartialHomeomorph_source heq'.hasFDerivAt two_ne_zero, hs_I⟩,
              rfl⟩]
          rintro _ ⟨w, ⟨hw_ψ, hw_I⟩, rfl⟩
          change τ (θ w) = ψ.symm (ψ w)
          rw [hτ_left w hw_I, ψ.left_inv hw_ψ]
        exact (hψ_symm.congr_of_eventuallyEq hτ_eq_ψ).contDiffWithinAt
      have hθI_open : IsOpen (θ '' I) := isOpen_iff_mem_nhds.mpr fun u ⟨s₀, hs₀, hu⟩ ↦ by
        subst hu; obtain ⟨V, hV_open, hs₀V, hV_sub, _⟩ := hloc_inv s₀ hs₀
        exact Filter.mem_of_superset (hV_open.mem_nhds hs₀V) hV_sub
      have hτ_cd : ContDiffOn ℝ 2 τ (θ '' I) := fun u ⟨s₀, hs₀, hu⟩ ↦ by
        subst hu; obtain ⟨V, hV_open, hs₀V, _, hτV⟩ := hloc_inv s₀ hs₀
        exact (hτV.contDiffAt (hV_open.mem_nhds hs₀V)).contDiffWithinAt
      let r_tilde : ℝ → ℝ := r ∘ τ
      have hrt_cd : ContDiffOn ℝ 2 r_tilde (θ '' I) := hr_cd.comp hτ_cd hτ_mem
      have hrt_eq : ∀ s ∈ I, r s = r_tilde (θ s) := fun s hs ↦ by
        dsimp [r_tilde]; rw [hτ_left s hs]
      refine ⟨r_tilde, ?_, hrt_eq⟩
      rw [isCatenaryODE_iff]
      refine ⟨hrt_cd, ?_⟩
      rintro u₀ ⟨s₀, hs₀, rfl⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
      let a : ℝ := s₀ - δ / 2
      let b : ℝ := s₀ + δ / 2
      have hab : a < b := by dsimp [a, b]; linarith
      have hab_I : Set.Icc a b ⊆ I := fun s hs ↦ hball (Metric.mem_ball.mpr
        (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> dsimp [a, b] at hs <;> linarith [hs.1, hs.2]))
      have hr_c := hr_cd.continuousOn.mono hab_I
      have hdr_ab := hdr_c.mono hab_I
      have hdθ_ab := hdθ_c.mono hab_I
      have hddr_ab : ContinuousOn (deriv (deriv r)) (Set.Icc a b) := fun s hs ↦
        (continuousAt_deriv_deriv_of_contDiffAt_two
          (hr_cd.contDiffAt (hI.mem_nhds (hab_I hs)))).continuousWithinAt
      have hddθ_ab : ContinuousOn (deriv (deriv θ)) (Set.Icc a b) := fun s hs ↦
        (continuousAt_deriv_deriv_of_contDiffAt_two
          (hθ_cd.contDiffAt (hI.mem_nhds (hab_I hs)))).continuousWithinAt
      have hspd_ab : ∀ s ∈ Set.Icc a b, 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2 :=
        fun s hs ↦ (hreg s (hab_I hs)).2
      have hS_ab : ContinuousOn (polarSpeed r θ) (Set.Icc a b) :=
        (((hr_c.pow 2).mul (hdθ_ab.pow 2)).add (hdr_ab.pow 2)).sqrt
      have hS_ne_ab : ∀ s ∈ Set.Icc a b, polarSpeed r θ s ≠ 0 :=
        fun s hs ↦ (Real.sqrt_pos.mpr (hspd_ab s hs)).ne'
      have hsub_ne_ab : ∀ s ∈ Set.Icc a b, r s - 1 ≠ 0 :=
        fun s hs ↦ sub_ne_zero.mpr (hr1_all s (hab_I hs))
      have hAbs_ab : ContinuousOn (fun s ↦ |r s - 1|) (Set.Icc a b) :=
        (hr_c.sub continuousOn_const).abs
      have hQ'_ab := (((hr_c.mul hdr_ab).mul (hdθ_ab.pow 2)).add
        (((hr_c.pow 2).mul hdθ_ab).mul hddθ_ab)).add (hdr_ab.mul hddr_ab)
      have hBr'_c : ContinuousOn (polarRadWeightDeriv r θ) (Set.Icc a b) :=
        ((((hAbs_ab.div (hr_c.sub continuousOn_const) hsub_ne_ab).mul hdr_ab).mul
          (hdr_ab.div hS_ab hS_ne_ab)).add
          (hAbs_ab.mul (((hddr_ab.mul hS_ab).sub (hdr_ab.mul (hQ'_ab.div hS_ab hS_ne_ab))).div
            (hS_ab.pow 2) fun s hs ↦ pow_ne_zero 2 (hS_ne_ab s hs))))
      have hAr_c : ContinuousOn (polarRadSource r θ) (Set.Icc a b) :=
        ((hAbs_ab.div (hr_c.sub continuousOn_const) hsub_ne_ab).mul hS_ab).add
          (hAbs_ab.mul ((hr_c.mul (hdθ_ab.pow 2)).div hS_ab hS_ne_ab))
      have hEL_s₀ : polarRadSource r θ s₀ - polarRadWeightDeriv r θ s₀ = 0 := by
        refine eq_zero_on_Icc_of_integral_mul_eq_zero
          (g := fun s ↦ polarRadSource r θ s - polarRadWeightDeriv r θ s) hab (hAr_c.sub hBr'_c) ?_
          s₀ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
        intro η hη hη₁ hη₂
        have hCat' := hCat; rw [isCircleCatenaryPolar_iff] at hCat'
        have hv1 := hCat'.2.2.2.2 a b hab hab_I η 0 hη contDiff_const hη₁ hη₂ rfl rfl
        have hv2 := hasDerivAt_polarCircleEnergy_ibp hab
          (fun s h ↦ hr_cd.contDiffAt (hI.mem_nhds (hab_I h)))
          (fun s h ↦ hθ_cd.contDiffAt (hI.mem_nhds (hab_I h)))
          (fun s h ↦ hr1_all s (hab_I h)) hspd_ab hη contDiff_const hη₁ hη₂ rfl rfl
        have heq := hv1.unique hv2
        have hcongr : (∫ s in a..b,
            ((polarRadSource r θ s - polarRadWeightDeriv r θ s) * η s -
              polarAngMomentumDeriv r θ s * (0 : ℝ))) =
            ∫ s in a..b, (polarRadSource r θ s - polarRadWeightDeriv r θ s) * η s :=
          intervalIntegral.integral_congr fun s _ ↦ by simp
        linarith
      set D : ℝ := r s₀ ^ 2 * deriv θ s₀ ^ 2 + deriv r s₀ ^ 2
      have hD_pos : 0 < D := (hreg s₀ hs₀).2
      set S : ℝ := √D
      have hS_sq : S ^ 2 = D := Real.sq_sqrt hD_pos.le
      have hsub_s₀ : r s₀ - 1 ≠ 0 := sub_ne_zero.mpr (hr1_all s₀ hs₀)
      have habs_s₀ : |r s₀ - 1| ≠ 0 := abs_ne_zero.mpr hsub_s₀
      have hdθ_s₀ : deriv θ s₀ ≠ 0 := hθ0_ex s₀ hs₀
      dsimp only [polarRadSource, polarRadWeightDeriv, polarSpeed] at hEL_s₀
      change |r s₀ - 1| / (r s₀ - 1) * S + |r s₀ - 1| * (r s₀ * deriv θ s₀ ^ 2 / S) -
        ((|r s₀ - 1| / (r s₀ - 1) * deriv r s₀) * (deriv r s₀ / S) +
          |r s₀ - 1| * ((deriv (deriv r) s₀ * S -
            deriv r s₀ * ((r s₀ * deriv r s₀ * deriv θ s₀ ^ 2 +
              r s₀ ^ 2 * deriv θ s₀ * deriv (deriv θ) s₀ + deriv r s₀ * deriv (deriv r) s₀) / S)) /
            S ^ 2)) = 0 at hEL_s₀
      field_simp [hsub_s₀, (Real.sqrt_pos.mpr hD_pos).ne'] at hEL_s₀
      rw [hS_sq] at hEL_s₀; dsimp [D] at hEL_s₀
      have hnum_s₀ : |r s₀ - 1| *
          ((r s₀ ^ 2 * deriv θ s₀ ^ 2 + deriv r s₀ ^ 2) *
              (r s₀ ^ 2 * deriv θ s₀ ^ 2 + deriv r s₀ ^ 2 + r s₀ * (r s₀ - 1) * deriv θ s₀ ^ 2) -
            ((r s₀ ^ 2 * deriv θ s₀ ^ 2 + deriv r s₀ ^ 2) * deriv r s₀ ^ 2 +
              (r s₀ - 1) *
                ((r s₀ ^ 2 * deriv θ s₀ ^ 2 + deriv r s₀ ^ 2) * deriv (deriv r) s₀ -
                  deriv r s₀ *
                    (r s₀ * deriv θ s₀ *
                        (deriv θ s₀ * deriv r s₀ + r s₀ * deriv (deriv θ) s₀) +
                      deriv r s₀ * deriv (deriv r) s₀)))) = 0 := by
        rw [mul_zero] at hEL_s₀
        exact (div_eq_zero_iff.mp hEL_s₀).resolve_right
          (pow_ne_zero 3 (Real.sqrt_pos.mpr hD_pos).ne')
      have halg : |r s₀ - 1| * r s₀ * deriv θ s₀ *
          (r s₀ * (r s₀ - 1) * (deriv θ s₀ * deriv (deriv r) s₀ - deriv r s₀ * deriv (deriv θ) s₀) -
            deriv θ s₀ * ((3 * r s₀ - 2) * deriv r s₀ ^ 2 +
              (2 * r s₀ - 1) * r s₀ ^ 2 * deriv θ s₀ ^ 2)) = 0 := by linarith
      have hode_s₀ := (mul_eq_zero.mp halg).resolve_left
        (mul_ne_zero (mul_ne_zero habs_s₀ (hreg s₀ hs₀).1.ne') hdθ_s₀)
      rw [polar_reparam_chain_and_el hI hr_cd hθ_cd hrt_cd hθI_open hrt_eq hs₀] at hode_s₀
      have hres := (mul_eq_zero.mp hode_s₀).resolve_left (pow_ne_zero 3 hdθ_s₀)
      linarith
  · rintro (⟨θ₀, hθ_const⟩ | ⟨hreg_ang, r_tilde, hode_rt, hrt_eq⟩)
    · rw [isCircleCatenaryPolar_iff]
      refine ⟨hI, hr_cd, hθ_cd, hreg, fun s₁ s₂ hs₁₂ hsub ηr ηθ hηr_cd hηθ_cd hηr₁ hηr₂ _ _ ↦ ?_⟩
      have hdθ_zero : ∀ s ∈ I, deriv θ s = 0 := fun s hs ↦ by
        have heq : θ =ᶠ[𝓝 s] fun _ ↦ θ₀ := by
          filter_upwards [hI.mem_nhds hs] with t ht using hθ_const t ht
        rw [heq.deriv_eq, deriv_const]
      have hdr_ne : ∀ s ∈ Set.Icc s₁ s₂, deriv r s ≠ 0 := fun s hs ↦ by
        have hspd := (hreg s (hsub hs)).2
        rw [hdθ_zero s (hsub hs)] at hspd; intro h0; rw [h0] at hspd; linarith
      have hsign : (∀ s ∈ Set.Icc s₁ s₂, 0 < deriv r s) ∨ (∀ s ∈ Set.Icc s₁ s₂, deriv r s < 0) := by
        by_cases hp : ∃ s₀ ∈ Set.Icc s₁ s₂, 0 < deriv r s₀
        · left; obtain ⟨s₀, hs₀, hp₀⟩ := hp; intro s hs; by_contra hle; push Not at hle
          have hn := lt_of_le_of_ne hle (hdr_ne s hs)
          rcases le_total s₀ s with h12 | h21
          · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' h12
              ((hdr_c.mono hsub).mono (Set.Icc_subset_Icc hs₀.1 hs.2)) ⟨hn.le, hp₀.le⟩
            exact hdr_ne w (Set.Icc_subset_Icc hs₀.1 hs.2 hw) hw0
          · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc h21
              ((hdr_c.mono hsub).mono (Set.Icc_subset_Icc hs.1 hs₀.2)) ⟨hn.le, hp₀.le⟩
            exact hdr_ne w (Set.Icc_subset_Icc hs.1 hs₀.2 hw) hw0
        · right; push Not at hp; exact fun s hs ↦ lt_of_le_of_ne (hp s hs) (hdr_ne s hs)
      obtain ⟨sm, hsm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs₁₂.le)
        (hdr_c.mono hsub).abs
      have hm_pos : 0 < |deriv r sm| := abs_pos.mpr (hdr_ne sm hsm)
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        ((contDiff_deriv_of_contDiff_two hηr_cd).continuous.continuousOn.norm)
      let M' : ℝ := max M 0 + 1
      have hM'_pos : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
      let δ : ℝ := |deriv r sm| / (2 * M')
      have hδ : 0 < δ := div_pos hm_pos (by positivity)
      have hdR_bound : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
          |deriv r sm| / 2 ≤ |deriv r s + ε * deriv ηr s| ∧
            ((∀ t ∈ Set.Icc s₁ s₂, 0 < deriv r t) → 0 < deriv r s + ε * deriv ηr s) ∧
            ((∀ t ∈ Set.Icc s₁ s₂, deriv r t < 0) → deriv r s + ε * deriv ηr s < 0) := by
        intro ε hε s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        have hM_le : |deriv ηr s| ≤ M' := by
          have h1 : ‖deriv ηr s‖ ≤ M := hM ⟨s, hs, rfl⟩
          rw [Real.norm_eq_abs] at h1; dsimp [M']; linarith [le_max_left M 0]
        have heps_le : |ε * deriv ηr s| ≤ |deriv r sm| / 2 := by
          rw [abs_mul]
          calc |ε| * |deriv ηr s| ≤ (|deriv r sm| / (2 * M')) * M' :=
                mul_le_mul hε.le hM_le (abs_nonneg _) (div_nonneg hm_pos.le (by positivity))
            _ = |deriv r sm| / 2 := by field_simp [hM'_pos.ne']
        have hmin_s : |deriv r sm| ≤ |deriv r s| := hmin hs
        have h1 := abs_sub_abs_le_abs_sub (deriv r s) (-ε * deriv ηr s)
        have hsub_eq : deriv r s - -ε * deriv ηr s = deriv r s + ε * deriv ηr s := by ring
        have habs_neg_eq : |-ε * deriv ηr s| = |ε * deriv ηr s| := by rw [neg_mul, abs_neg]
        rw [hsub_eq, habs_neg_eq] at h1
        have h2 := neg_abs_le (ε * deriv ηr s)
        have h3 := le_abs_self (ε * deriv ηr s)
        refine ⟨by linarith, fun hp ↦ ?_, fun hn ↦ ?_⟩
        · have hp_s := hp s hs; rw [abs_of_pos hp_s] at hmin_s h1; linarith
        · have hn_s := hn s hs; rw [abs_of_neg hn_s] at hmin_s h1; linarith
      let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ Set.Icc s₁ s₂
      let G : ℝ → ℝ → ℝ := fun ε s ↦
        |r s + ε * ηr s - 1| * (r s + ε * ηr s) ^ 2 * deriv ηθ s ^ 2 / (|deriv r sm| / 2)
      have hG_c : ContinuousOn G.uncurry K := by
        have hrK := (hr_cd.continuousOn.mono hsub).comp (continuousOn_snd (s := K))
          fun _ hp ↦ (Set.mem_prod.mp hp).2
        have hηrK := hηr_cd.continuous.continuousOn.comp (continuousOn_snd (s := K))
          fun _ hp ↦ (Set.mem_prod.mp hp).2
        have hdηθK := (contDiff_deriv_of_contDiff_two hηθ_cd).continuous.continuousOn.comp
          (continuousOn_snd (s := K)) fun _ hp ↦ (Set.mem_prod.mp hp).2
        have hRK := hrK.add (continuousOn_fst.mul hηrK)
        exact ((((hRK.sub continuousOn_const).abs.mul (hRK.pow 2)).mul (hdηθK.pow 2)).div_const _)
      obtain ⟨C, hC⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).bddAbove_image hG_c.norm
      let C' : ℝ := max C 0 + 1
      have hC'_pos : 0 < C' := by dsimp [C']; linarith [le_max_right C 0]
      let E : ℝ → ℝ := fun ε ↦
        polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s) (fun s ↦ θ s + ε * ηθ s)
      have hE0 : E 0 = ∫ s in s₁..s₂, |r s - 1| * |deriv r s| := by
        dsimp [E]; rw [polarCircleEnergy_def]
        refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
        rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
        simp [hdθ_zero s (hsub hs_mem), Real.sqrt_sq_eq_abs]
      let σ : ℝ := if 0 < deriv r sm then 1 else -1
      have hσ_eq : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Set.Icc s₁ s₂,
          |deriv r s + ε * deriv ηr s| = σ * (deriv r s + ε * deriv ηr s) := by
        intro ε hε s hs
        rcases hsign with hp | hn
        · have hσ1 : σ = 1 := ite_eq_left (hp sm hsm)
          rw [hσ1, one_mul, abs_of_pos ((hdR_bound ε hε s hs).2.1 hp)]
        · have hσ1 : σ = -1 := ite_eq_right (not_lt.mpr (hn sm hsm).le)
          rw [hσ1, neg_one_mul, abs_of_neg ((hdR_bound ε hε s hs).2.2 hn)]
      have hE_bound : ∀ ε ∈ Metric.ball (0 : ℝ) (δ / 2),
          |E ε - E 0| ≤ C' * (s₂ - s₁) * ε ^ 2 := by
        intro ε hε
        have hε_δ : ε ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε ⊢; linarith
        have hmain_eq : (∫ s in s₁..s₂, |r s + ε * ηr s - 1| * |deriv r s + ε * deriv ηr s|) =
            E 0 := by
          have hd_fun : ∀ s ∈ Set.uIcc s₁ s₂,
              HasDerivAt (fun t ↦ r t + ε * ηr t) (deriv r s + ε * deriv ηr s) s := by
            intro s hs_mem; rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
            exact ((hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem))).differentiableAt
              two_ne_zero).hasDerivAt.add
              ((hηr_cd.differentiable two_ne_zero).differentiableAt.hasDerivAt.const_mul ε)
          have hd_c : ContinuousOn (fun s ↦ deriv r s + ε * deriv ηr s) (Set.uIcc s₁ s₂) := by
            rw [Set.uIcc_of_le hs₁₂.le]
            exact (hdr_c.mono hsub).add
              (continuousOn_const.mul
                (contDiff_deriv_of_contDiff_two hηr_cd).continuous.continuousOn)
          have h1 : (∫ s in s₁..s₂, |r s + ε * ηr s - 1| * |deriv r s + ε * deriv ηr s|) =
              σ * ∫ s in s₁..s₂, |r s + ε * ηr s - 1| * (deriv r s + ε * deriv ηr s) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
            rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
            rw [hσ_eq ε hε_δ s hs_mem]; ring
          have h0 : E 0 = σ * ∫ s in s₁..s₂, |r s - 1| * deriv r s := by
            rw [hE0, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
            rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
            have hσ0 := hσ_eq 0 (Metric.mem_ball_self hδ) s hs_mem
            simp only [zero_mul, add_zero] at hσ0; rw [hσ0]; ring
          have hcomp1 : (∫ s in s₁..s₂, |r s + ε * ηr s - 1| * (deriv r s + ε * deriv ηr s)) =
              ∫ u in (r s₁ + ε * ηr s₁)..(r s₂ + ε * ηr s₂), |u - 1| :=
            intervalIntegral.integral_comp_mul_deriv (f := fun t ↦ r t + ε * ηr t)
              (g := fun u ↦ |u - 1|) hd_fun hd_c (continuous_id.sub continuous_const).abs
          have hcomp0 : (∫ s in s₁..s₂, |r s - 1| * deriv r s) = ∫ u in r s₁..r s₂, |u - 1| :=
            intervalIntegral.integral_comp_mul_deriv (f := r) (g := fun u ↦ |u - 1|)
              (fun s hs_mem ↦ by
                rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
                exact ((hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem))).differentiableAt
                  two_ne_zero).hasDerivAt)
              (by rw [Set.uIcc_of_le hs₁₂.le]; exact hdr_c.mono hsub)
              (continuous_id.sub continuous_const).abs
          rw [h1, h0, hcomp1, hcomp0, hηr₁, hηr₂, mul_zero, add_zero, add_zero]
        have hE_eq_int : E ε = ∫ s in s₁..s₂,
            |r s + ε * ηr s - 1| *
              √((r s + ε * ηr s) ^ 2 * (ε * deriv ηθ s) ^ 2 +
                (deriv r s + ε * deriv ηr s) ^ 2) := by
          dsimp [E]; rw [polarCircleEnergy_def]
          refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
          rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
          have hrs := (hr_cd.contDiffAt (hI.mem_nhds (hsub hs_mem))).differentiableAt two_ne_zero
          have hηrs := (hηr_cd.differentiable two_ne_zero).differentiableAt (x := s)
          have hdr_s : deriv (fun t ↦ r t + ε * ηr t) s = deriv r s + ε * deriv ηr s := by
            have hsum := (hrs.hasDerivAt.add (hηrs.hasDerivAt.const_mul ε)).deriv
            change deriv (r + fun y ↦ ε * ηr y) s = deriv r s + ε * deriv ηr s
            exact hsum
          have hθs := (hθ_cd.contDiffAt (hI.mem_nhds (hsub hs_mem))).differentiableAt two_ne_zero
          have hηθs := (hηθ_cd.differentiable two_ne_zero).differentiableAt (x := s)
          have hdθ_s : deriv (fun t ↦ θ t + ε * ηθ t) s = ε * deriv ηθ s := by
            have hsum := (hθs.hasDerivAt.add (hηθs.hasDerivAt.const_mul ε)).deriv
            change deriv (θ + fun y ↦ ε * ηθ y) s = ε * deriv ηθ s
            rw [hsum, hdθ_zero s (hsub hs_mem), zero_add]
          rw [hdr_s, hdθ_s]
        have hint1 : IntervalIntegrable (fun s ↦ |r s + ε * ηr s - 1| *
            √((r s + ε * ηr s) ^ 2 * (ε * deriv ηθ s) ^ 2 + (deriv r s + ε * deriv ηr s) ^ 2))
            MeasureTheory.volume s₁ s₂ := by
          refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hs₁₂.le]
          exact (((hr_cd.continuousOn.mono hsub).add
            (continuousOn_const.mul hηr_cd.continuous.continuousOn)).sub continuousOn_const).abs.mul
            (((((hr_cd.continuousOn.mono hsub).add
              (continuousOn_const.mul hηr_cd.continuous.continuousOn)).pow 2).mul
              ((continuousOn_const.mul
                (contDiff_deriv_of_contDiff_two hηθ_cd).continuous.continuousOn).pow 2)).add
              (((hdr_c.mono hsub).add
                (continuousOn_const.mul
                  (contDiff_deriv_of_contDiff_two hηr_cd).continuous.continuousOn)).pow 2)).sqrt
        have hint2 : IntervalIntegrable
            (fun s ↦ |r s + ε * ηr s - 1| * |deriv r s + ε * deriv ηr s|)
            MeasureTheory.volume s₁ s₂ := by
          refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hs₁₂.le]
          exact (((hr_cd.continuousOn.mono hsub).add
            (continuousOn_const.mul hηr_cd.continuous.continuousOn)).sub continuousOn_const).abs.mul
            ((hdr_c.mono hsub).add
              (continuousOn_const.mul
                (contDiff_deriv_of_contDiff_two hηr_cd).continuous.continuousOn)).abs
        rw [hE_eq_int, ← hmain_eq, ← intervalIntegral.integral_sub hint1 hint2]
        have hnonneg : ∀ s ∈ Set.Icc s₁ s₂,
            0 ≤ |r s + ε * ηr s - 1| *
              √((r s + ε * ηr s) ^ 2 * (ε * deriv ηθ s) ^ 2 + (deriv r s + ε * deriv ηr s) ^ 2) -
              |r s + ε * ηr s - 1| * |deriv r s + ε * deriv ηr s| := fun s _ ↦ by
          refine sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((r s + ε * ηr s) * (ε * deriv ηθ s))])
        have hle_C : ∀ s ∈ Set.Icc s₁ s₂,
            |r s + ε * ηr s - 1| *
              √((r s + ε * ηr s) ^ 2 * (ε * deriv ηθ s) ^ 2 + (deriv r s + ε * deriv ηr s) ^ 2) -
              |r s + ε * ηr s - 1| * |deriv r s + ε * deriv ηr s| ≤ C' * ε ^ 2 := by
          intro s hs
          set A : ℝ := (r s + ε * ηr s) * (ε * deriv ηθ s)
          set B : ℝ := |deriv r s + ε * deriv ηr s|
          have hB_pos : 0 < B := lt_of_lt_of_le (half_pos hm_pos) (hdR_bound ε hε_δ s hs).1
          have hdiff_sq : (√(A ^ 2 + B ^ 2) - B) * (√(A ^ 2 + B ^ 2) + B) = A ^ 2 := by
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ A ^ 2 + B ^ 2)]
          have hstep1 : √(A ^ 2 + B ^ 2) - B ≤ A ^ 2 / (|deriv r sm| / 2) := by
            rw [eq_div_of_mul_eq (by linarith [Real.sqrt_nonneg (A ^ 2 + B ^ 2)]) hdiff_sq]
            exact div_le_div_of_nonneg_left (sq_nonneg A) (half_pos hm_pos)
              (by linarith [Real.sqrt_nonneg (A ^ 2 + B ^ 2), (hdR_bound ε hε_δ s hs).1])
          have hG_le : G ε s ≤ C' := by
            have h1 : ‖G.uncurry (ε, s)‖ ≤ C :=
              hC ⟨(ε, s), ⟨Metric.ball_subset_closedBall hε, hs⟩, rfl⟩
            rw [Real.norm_eq_abs] at h1
            change |G ε s| ≤ C at h1
            dsimp [C']
            linarith [le_abs_self (G ε s), le_max_left C 0]
          have hA_sq : (r s + ε * ηr s) ^ 2 * (ε * deriv ηθ s) ^ 2 = A ^ 2 := by
            dsimp [A]; ring
          have hB_sq : (deriv r s + ε * deriv ηr s) ^ 2 = B ^ 2 := by
            dsimp [B]; exact (sq_abs _).symm
          calc |r s + ε * ηr s - 1| *
                √((r s + ε * ηr s) ^ 2 * (ε * deriv ηθ s) ^ 2 + (deriv r s + ε * deriv ηr s) ^ 2) -
                |r s + ε * ηr s - 1| * B
              = |r s + ε * ηr s - 1| * (√(A ^ 2 + B ^ 2) - B) := by rw [hA_sq, hB_sq]; ring
            _ ≤ |r s + ε * ηr s - 1| * (A ^ 2 / (|deriv r sm| / 2)) :=
                mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
            _ = G ε s * ε ^ 2 := by dsimp [G, A]; ring
            _ ≤ C' * ε ^ 2 := mul_le_mul_of_nonneg_right hG_le (sq_nonneg ε)
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hs₁₂.le hnonneg)]
        calc _ ≤ ∫ _ in s₁..s₂, C' * ε ^ 2 :=
              intervalIntegral.integral_mono_on hs₁₂.le (hint1.sub hint2)
                intervalIntegrable_const hle_C
          _ = C' * (s₂ - s₁) * ε ^ 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hK_pos : 0 < C' * (s₂ - s₁) + 1 := by
        have := mul_nonneg hC'_pos.le (sub_nonneg.mpr hs₁₂.le); linarith
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos hδ) (div_pos hc hK_pos))]
        with h hh
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
      have hh_ball : h ∈ Metric.ball (0 : ℝ) (δ / 2) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hh.trans_le (min_le_left _ _)
      have hh_c : |h| ≤ c / (C' * (s₂ - s₁) + 1) := (hh.trans_le (min_le_right _ _)).le
      have hE0' :
          polarCircleEnergy s₁ s₂ (fun s ↦ r s + 0 * ηr s) (fun s ↦ θ s + 0 * ηθ s) = E 0 := by
        dsimp [E]
      simp only [zero_add, smul_zero, sub_zero, Real.norm_eq_abs, hE0']
      change |E h - E 0| ≤ c * |h|
      calc |E h - E 0| ≤ C' * (s₂ - s₁) * h ^ 2 := hE_bound h hh_ball
        _ = (C' * (s₂ - s₁) * |h|) * |h| := by rw [← sq_abs]; ring
        _ ≤ ((C' * (s₂ - s₁) + 1) * (c / (C' * (s₂ - s₁) + 1))) * |h| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
            exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)).trans
              (mul_le_mul_of_nonneg_left hh_c hK_pos.le)
        _ = c * |h| := by field_simp [hK_pos.ne']
    · rw [isCircleCatenaryPolar_iff]
      refine ⟨hI, hr_cd, hθ_cd, hreg,
        fun s₁ s₂ hs₁₂ hsub ηr ηθ hηr_cd hηθ_cd hηr₁ hηr₂ hηθ₁ hηθ₂ ↦ ?_⟩
      have hv := hasDerivAt_polarCircleEnergy_ibp hs₁₂
        (fun s h ↦ hr_cd.contDiffAt (hI.mem_nhds (hsub h)))
        (fun s h ↦ hθ_cd.contDiffAt (hI.mem_nhds (hsub h)))
        (fun s h ↦ (hreg_ang s (hsub h)).2) (fun s h ↦ (hreg s (hsub h)).2)
        hηr_cd hηθ_cd hηr₁ hηr₂ hηθ₁ hηθ₂
      have hθI_open : IsOpen (θ '' I) := isOpen_iff_mem_nhds.mpr fun u ⟨t, ht, hu⟩ ↦ by
        subst hu
        have hθ_t := hθ_cd.contDiffAt (hI.mem_nhds ht)
        have hst := hθ_t.hasStrictDerivAt (hθ_t.differentiableAt two_ne_zero).hasDerivAt two_ne_zero
        let heq := hst.hasStrictFDerivAt_equiv (hreg_ang t ht).1
        let φ := hθ_t.toOpenPartialHomeomorph θ heq.hasFDerivAt two_ne_zero
        exact Filter.mem_of_superset
          ((φ.isOpen_image_of_subset_source (φ.open_source.inter hI) Set.inter_subset_left).mem_nhds
            ⟨t, ⟨hθ_t.mem_toOpenPartialHomeomorph_source heq.hasFDerivAt two_ne_zero, ht⟩, rfl⟩)
          (Set.image_mono Set.inter_subset_right)
      rw [isCatenaryODE_iff] at hode_rt
      have hint_zero : (∫ s in s₁..s₂,
          ((polarRadSource r θ s - polarRadWeightDeriv r θ s) * ηr s -
            polarAngMomentumDeriv r θ s * ηθ s)) = 0 := by
        have hc : (∫ s in s₁..s₂,
            ((polarRadSource r θ s - polarRadWeightDeriv r θ s) * ηr s -
              polarAngMomentumDeriv r θ s * ηθ s)) = ∫ _ in s₁..s₂, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
          rw [Set.uIcc_of_le hs₁₂.le] at hs_mem
          have h_in := hsub hs_mem
          have hode_s := hode_rt.2 (θ s) ⟨s, h_in, rfl⟩
          have hstar :
              r s * (r s - 1) * (deriv θ s * deriv (deriv r) s - deriv r s * deriv (deriv θ) s) -
                deriv θ s * ((3 * r s - 2) * deriv r s ^ 2 +
                  (2 * r s - 1) * r s ^ 2 * deriv θ s ^ 2) = 0 := by
            rw [polar_reparam_chain_and_el hI hr_cd hθ_cd hode_rt.1 hθI_open hrt_eq h_in]
            have h0 : r_tilde (θ s) * (r_tilde (θ s) - 1) * deriv (deriv r_tilde) (θ s) -
                ((3 * r_tilde (θ s) - 2) * deriv r_tilde (θ s) ^ 2 +
                  (2 * r_tilde (θ s) - 1) * r_tilde (θ s) ^ 2) = 0 := by
              linear_combination hode_s
            rw [h0, mul_zero]
          set D : ℝ := r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2
          have hD_pos : 0 < D := (hreg s h_in).2
          set S : ℝ := √D
          have hS_sq : S ^ 2 = D := Real.sq_sqrt hD_pos.le
          have hsub_s := sub_ne_zero.mpr (hreg_ang s h_in).2
          have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
          have h1 : polarRadSource r θ s - polarRadWeightDeriv r θ s = 0 := by
            dsimp only [polarRadSource, polarRadWeightDeriv, polarSpeed]
            change |r s - 1| / (r s - 1) * S + |r s - 1| * (r s * deriv θ s ^ 2 / S) -
              ((|r s - 1| / (r s - 1) * deriv r s) * (deriv r s / S) +
                |r s - 1| * ((deriv (deriv r) s * S -
                  deriv r s * ((r s * deriv r s * deriv θ s ^ 2 +
                    r s ^ 2 * deriv θ s * deriv (deriv θ) s + deriv r s * deriv (deriv r) s) / S)) /
                  S ^ 2)) = 0
            field_simp [hsub_s, hS_ne]
            rw [hS_sq]; dsimp [D]
            linear_combination -|r s - 1| * r s * deriv θ s * hstar
          have h2 : polarAngMomentumDeriv r θ s = 0 := by
            dsimp only [polarAngMomentumDeriv, polarSpeed]
            change ((2 * r s * deriv r s * |r s - 1| +
                r s ^ 2 * (|r s - 1| / (r s - 1) * deriv r s)) * deriv θ s +
                r s ^ 2 * |r s - 1| * deriv (deriv θ) s) / S -
              (r s ^ 2 * |r s - 1| * deriv θ s) *
                ((r s * deriv r s * deriv θ s ^ 2 +
                  r s ^ 2 * deriv θ s * deriv (deriv θ) s + deriv r s * deriv (deriv r) s) / S) /
                S ^ 2 = 0
            field_simp [hsub_s, hS_ne]
            rw [hS_sq]; dsimp [D]
            linear_combination -|r s - 1| * r s * deriv r s * hstar
          rw [h1, h2]; ring
        simpa using hc
      rwa [hint_zero] at hv

end Papers.arxiv_2405_12947
