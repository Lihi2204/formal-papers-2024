module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Example3Mixture
public import Papers.arxiv_2405_00606.ExpectedShortfallAndCombining
import Papers.arxiv_2405_00606.EulerAllocation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Quantile
import PaperLib.Analysis.Calculus.PlanarPartial

/-!
# Example 3 (Part 3): Mixture Smoothness, VaR Implicit Differentiation, and ES Gradients

This module establishes the differential calculus needed for the continuous shifted
Pareto--Bernoulli portfolio mixture `X = u X₁ + (1 - u) X₂` (`u ∈ (0, 1)`) in Section 5,
Example 3 of Lars Holden, *Some properties of Euler capital allocation* (`arXiv:2405.00606v1`):

- `ContDiffOn` smoothness of `ex3g₀`, continuity of `t ↦ ex3MixtureSurv w t`
  (`ex3MixtureSurv_continuousOn_t`), and exact partial derivative kernel `ex3ConvDeriv`;
- exact Value-at-Risk formula `ex3_mixture_var_eq` when `ex3MixtureSurv w t = 1 / 100`;
- Fréchet differentiability and explicit Euler allocations for both Value-at-Risk
  (`ex3_mixture_var_hasFDerivAt`, `ex3_mixture_var_euler_0`, `ex3_mixture_var_euler_1`) and
  Expected Shortfall (`ex3_mixture_es_hasFDerivAt`, `ex3_mixture_es_euler_0`,
  `ex3_mixture_es_euler_1`) at unit weights on `![u • ex3X1, (1 - u) • ex3X2]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2405_00606

open scoped Papers.arxiv_2405_00606

section SmoothnessAndDerivatives

private lemma contDiffOn_ex3g₀ :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ex3g₀ p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
  have h1_inv : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ p.1⁻¹) U :=
    contDiffOn_fst.inv fun _ hp ↦ hp.1.ne'
  have h1_surv : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ ex3ParetoSurv 12 5 p.1⁻¹) U := by
    have h1_rpow : ContDiffOn ℝ (1 : ℕ∞)
        (fun p : ℝ × ℝ ↦ (p.1⁻¹ / 12 + (1 : ℝ)) ^ (-5 : ℝ)) U := by
      refine ((h1_inv.div_const 12).add contDiffOn_const).rpow_const_of_ne fun p hp ↦ ?_
      have : 0 < p.1⁻¹ / 12 := div_pos (inv_pos.mpr hp.1) (by norm_num)
      linarith
    refine h1_rpow.congr fun p _ ↦ ?_
    rw [ex3ParetoSurv_apply]
  have h2_inv : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ p.2⁻¹) U :=
    contDiffOn_snd.inv fun _ hp ↦ hp.2.ne'
  have h2_surv : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : ℝ × ℝ ↦ ex3ParetoSurv (21 / 10) (17 / 10) p.2⁻¹) U := by
    have h2_rpow : ContDiffOn ℝ (1 : ℕ∞)
        (fun p : ℝ × ℝ ↦ (p.2⁻¹ / (21 / 10) + (1 : ℝ)) ^ (-(17 / 10 : ℝ))) U := by
      refine ((h2_inv.div_const (21 / 10)).add contDiffOn_const).rpow_const_of_ne fun p hp ↦ ?_
      have : 0 < p.2⁻¹ / (21 / 10) := div_pos (inv_pos.mpr hp.2) (by norm_num)
      linarith
    refine h2_rpow.congr fun p _ ↦ ?_
    rw [ex3ParetoSurv_apply]
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦
    ex3ParetoSurv (21 / 10) (17 / 10) ((1 - s) / p.2) * ex3ParetoDensity 12 5 (s / p.1) * p.1⁻¹
  have hF_cd : ContDiffOn ℝ (1 : ℕ∞) (Function.uncurry F) (U ×ˢ [[(0 : ℝ), 1]]) := by
    have hq1 : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) (U ×ˢ [[(0 : ℝ), 1]]) :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have hq2 : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) (U ×ˢ [[(0 : ℝ), 1]]) :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hqs : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.2) (U ×ˢ [[(0 : ℝ), 1]]) :=
      contDiff_snd.contDiffOn
    have hq1_inv : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1⁻¹) (U ×ˢ [[(0 : ℝ), 1]]) :=
      hq1.inv fun _ hq ↦ hq.1.1.ne'
    have hq2_inv : ContDiffOn ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2⁻¹) (U ×ˢ [[(0 : ℝ), 1]]) :=
      hq2.inv fun _ hq ↦ hq.1.2.ne'
    have hs1 : ContDiffOn ℝ (1 : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ ↦ (1 - q.2) * q.1.2⁻¹ / (21 / 10) + 1) (U ×ˢ [[(0 : ℝ), 1]]) :=
      (((contDiffOn_const.sub hqs).mul hq2_inv).div_const (21 / 10)).add contDiffOn_const
    have hsurv : ContDiffOn ℝ (1 : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ ↦ ((1 - q.2) * q.1.2⁻¹ / (21 / 10) + 1) ^ (-(17 / 10) : ℝ))
        (U ×ˢ [[(0 : ℝ), 1]]) := by
      refine hs1.rpow_const_of_ne fun q hq ↦ ?_
      have hcc : q.2 ∈ Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le (zero_le_one' ℝ)] using hq.2
      have hpos : 0 ≤ (1 - q.2) * q.1.2⁻¹ / (21 / 10) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hcc.2) (inv_pos.mpr hq.1.2).le) (by norm_num)
      linarith
    have hs2 : ContDiffOn ℝ (1 : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ ↦ q.2 * q.1.1⁻¹ / 12 + 1) (U ×ˢ [[(0 : ℝ), 1]]) :=
      ((hqs.mul hq1_inv).div_const 12).add contDiffOn_const
    have hdens : ContDiffOn ℝ (1 : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ ↦ ((5 / 12 : ℝ) * (q.2 * q.1.1⁻¹ / 12 + 1) ^ (-5 - 1 : ℝ)))
        (U ×ˢ [[(0 : ℝ), 1]]) := by
      refine contDiffOn_const.mul (hs2.rpow_const_of_ne fun q hq ↦ ?_)
      have hcc : q.2 ∈ Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le (zero_le_one' ℝ)] using hq.2
      have hpos : 0 ≤ q.2 * q.1.1⁻¹ / 12 :=
        div_nonneg (mul_nonneg hcc.1 (inv_pos.mpr hq.1.1).le) (by norm_num)
      linarith
    have hprod := (hsurv.mul hdens).mul hq1_inv
    refine hprod.congr fun q _ ↦ ?_
    simp only [Function.uncurry, F, ex3ParetoSurv_apply, ex3ParetoDensity_apply, div_eq_mul_inv]
  have hint_cd : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, F p s) U :=
    hF_cd.parametric_intervalIntegral hU
  have hH_cd : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × ℝ ↦ ex3H p.1 p.2) U := by
    refine (h1_surv.add hint_cd).congr fun p _ ↦ ?_
    simp only [ex3H_def, ex3ConvSurv_apply, F]
  have htot := (((contDiffOn_const (c := (9 / 100 : ℝ))).mul h1_surv).add
    ((contDiffOn_const (c := (9 / 100 : ℝ))).mul h2_surv)).add
    ((contDiffOn_const (c := (1 / 100 : ℝ))).mul hH_cd)
  refine htot.congr fun p _ ↦ ?_
  simp only [ex3g₀_def]

/-- Continuity of `t ↦ ex3MixtureSurv w t` on `(0, ∞)` for positive weights `w 0, w 1 > 0`. -/
theorem ex3MixtureSurv_continuousOn_t {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1) :
    ContinuousOn (fun t ↦ ex3MixtureSurv w t) (Ioi (0 : ℝ)) := by
  have hmap : ContinuousOn (fun t : ℝ ↦ (w 0 / t, w 1 / t)) (Ioi (0 : ℝ)) :=
    (continuousOn_const.div continuousOn_id fun _ ht ↦ ht.out.ne').prodMk
      (continuousOn_const.div continuousOn_id fun _ ht ↦ ht.out.ne')
  have hmaps : MapsTo (fun t : ℝ ↦ (w 0 / t, w 1 / t)) (Ioi (0 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := fun _ ht ↦ ⟨div_pos hw0 ht.out, div_pos hw1 ht.out⟩
  have hcomp := contDiffOn_ex3g₀.continuousOn.comp hmap hmaps
  refine hcomp.congr fun t _ ↦ ?_
  exact ex3MixtureSurv_eq_ex3g₀ w t

/-- Partial survival derivative kernel with respect to the second standardized weight `bw` in
`ex3MixtureSurv`:
`d/dbw [(9/100) * S₂(bw⁻¹) + (1/100) * ex3ConvSurv b₁ γ₁ b₂ γ₂ a bw]`. -/
noncomputable def ex3ConvDeriv (b₁ γ₁ b₂ γ₂ a bw : ℝ) : ℝ :=
  (9 / 100) * ((1 / bw ^ 2) * ex3ParetoDensity b₂ γ₂ bw⁻¹) +
    (1 / 100) * ∫ s in (0 : ℝ)..1,
      ((1 - s) / bw ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - s) / bw)) *
        (ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹)

/-- Definitional equality for `ex3ConvDeriv`. -/
lemma ex3ConvDeriv_def (b₁ γ₁ b₂ γ₂ a bw : ℝ) :
    ex3ConvDeriv b₁ γ₁ b₂ γ₂ a bw =
      (9 / 100) * ((1 / bw ^ 2) * ex3ParetoDensity b₂ γ₂ bw⁻¹) +
        (1 / 100) * ∫ s in (0 : ℝ)..1,
          ((1 - s) / bw ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - s) / bw)) *
            (ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹) := by
  unfold ex3ConvDeriv; rfl

/-- Pointwise evaluation of `ex3ConvDeriv`. -/
@[simp] lemma ex3ConvDeriv_apply (b₁ γ₁ b₂ γ₂ a bw : ℝ) :
    ex3ConvDeriv b₁ γ₁ b₂ γ₂ a bw =
      (9 / 100) * ((1 / bw ^ 2) * ex3ParetoDensity b₂ γ₂ bw⁻¹) +
        (1 / 100) * ∫ s in (0 : ℝ)..1,
          ((1 - s) / bw ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - s) / bw)) *
            (ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹) := by
  unfold ex3ConvDeriv; rfl

/-- Strictly positive parameters yield a strictly positive partial derivative `ex3ConvDeriv`. -/
theorem ex3ConvDeriv_pos {b₁ γ₁ b₂ γ₂ a bw : ℝ}
    (hb₁ : 0 < b₁) (hγ₁ : 0 < γ₁) (hb₂ : 0 < b₂) (hγ₂ : 0 < γ₂)
    (ha : 0 < a) (hbw : 0 < bw) :
    0 < ex3ConvDeriv b₁ γ₁ b₂ γ₂ a bw := by
  rw [ex3ConvDeriv_apply]
  have h1 : 0 < (9 / 100 : ℝ) * ((1 / bw ^ 2) * ex3ParetoDensity b₂ γ₂ bw⁻¹) :=
    mul_pos (by norm_num)
      (mul_pos (by positivity) (ex3ParetoDensity_pos hb₂ hγ₂ (inv_pos.mpr hbw).le))
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..1,
      ((1 - s) / bw ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - s) / bw)) *
        (ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    have hnn1 : 0 ≤ (1 - s) / bw ^ 2 := div_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)
    have hnn2 : 0 ≤ ex3ParetoDensity b₂ γ₂ ((1 - s) / bw) :=
      (ex3ParetoDensity_pos hb₂ hγ₂ (div_nonneg (sub_nonneg.mpr hs.2) hbw.le)).le
    have hnn3 : 0 ≤ ex3ParetoDensity b₁ γ₁ (s / a) :=
      (ex3ParetoDensity_pos hb₁ hγ₁ (div_nonneg hs.1 ha.le)).le
    have hnn4 : 0 ≤ a⁻¹ := (inv_pos.mpr ha).le
    exact mul_nonneg (mul_nonneg hnn1 hnn2) (mul_nonneg hnn3 hnn4)
  linarith

private lemma hasDerivAt_ex3g_part {b₁ γ₁ b₂ γ₂ a b₀ : ℝ}
    (hb₁ : 0 < b₁) (hγ₁ : 1 ≤ γ₁) (hb₂ : 0 < b₂) (hγ₂ : 1 ≤ γ₂)
    (ha : 0 < a) (hb₀ : 0 < b₀) :
    HasDerivAt
      (fun b ↦ (9 / 100) * ex3ParetoSurv b₂ γ₂ b⁻¹ +
        (1 / 100) * ex3ConvSurv b₁ γ₁ b₂ γ₂ a b)
      (ex3ConvDeriv b₁ γ₁ b₂ γ₂ a b₀) b₀ := by
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le zero_lt_one hγ₁
  have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le zero_lt_one hγ₂
  have hterm1 : HasDerivAt (fun b ↦ (9 / 100 : ℝ) * ex3ParetoSurv b₂ γ₂ b⁻¹)
      ((9 / 100) * ((1 / b₀ ^ 2) * ex3ParetoDensity b₂ γ₂ b₀⁻¹)) b₀ := by
    have hinv : HasDerivAt (fun b : ℝ ↦ b⁻¹) (-(b₀ ^ 2)⁻¹) b₀ := hasDerivAt_inv hb₀.ne'
    have hsurv : HasDerivAt (ex3ParetoSurv b₂ γ₂) (-ex3ParetoDensity b₂ γ₂ b₀⁻¹) b₀⁻¹ :=
      hasDerivAt_ex3ParetoSurv hb₂ (by have : 0 < b₀⁻¹ := inv_pos.mpr hb₀; linarith)
    have hcomp := (hsurv.comp b₀ hinv).const_mul (9 / 100 : ℝ)
    refine hcomp.congr_deriv ?_
    ring
  let s : Set ℝ := Ioo (b₀ / 2) (2 * b₀)
  have hs : s ∈ 𝓝 b₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  let G : ℝ → ℝ → ℝ := fun b t ↦
    ex3ParetoSurv b₂ γ₂ ((1 - t) / b) * ex3ParetoDensity b₁ γ₁ (t / a) * a⁻¹
  let G' : ℝ → ℝ → ℝ := fun b t ↦
    ((1 - t) / b ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - t) / b)) *
      (ex3ParetoDensity b₁ γ₁ (t / a) * a⁻¹)
  let C : ℝ := ((b₀ / 2)⁻¹ * (γ₂ / 4)) * ((γ₁ / b₁) * a⁻¹)
  have hG_cont : ∀ b ∈ s, ContinuousOn (G b) (Icc 0 1) := fun b hb ↦ by
    have hb_pos : 0 < b := lt_trans (half_pos hb₀) hb.1
    refine (ContinuousOn.mul ?_ ?_).mul continuousOn_const
    · have hrpow : ContinuousOn
          (fun t ↦ (((1 - t) / b / b₂ + 1) ^ (-γ₂))) (Icc (0 : ℝ) 1) := by
        refine ContinuousOn.rpow_const
          ((((continuousOn_const.sub continuousOn_id).div_const b).div_const b₂).add
            continuousOn_const)
          (fun t ht ↦ Or.inl ?_)
        have : 0 ≤ (1 - t) / b / b₂ :=
          div_nonneg (div_nonneg (sub_nonneg.mpr ht.2) hb_pos.le) hb₂.le
        linarith
      refine hrpow.congr fun t _ ↦ ?_
      rw [ex3ParetoSurv_apply]
    · have hrpow : ContinuousOn
          (fun t ↦ (γ₁ / b₁) * (t / a / b₁ + 1) ^ (-γ₁ - 1)) (Icc (0 : ℝ) 1) := by
        refine continuousOn_const.mul (ContinuousOn.rpow_const
          ((continuousOn_id.div_const a |>.div_const b₁).add continuousOn_const)
          (fun t ht ↦ Or.inl ?_))
        have : 0 ≤ t / a / b₁ := div_nonneg (div_nonneg ht.1 ha.le) hb₁.le
        linarith
      refine hrpow.congr fun t _ ↦ ?_
      rw [ex3ParetoDensity_apply]
  have hG'_cont : ContinuousOn (G' b₀) (Icc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.mul ((continuousOn_const.sub continuousOn_id).div_const (b₀ ^ 2)) ?_
      have hrpow : ContinuousOn
          (fun t ↦ (γ₂ / b₂) * ((1 - t) / b₀ / b₂ + 1) ^ (-γ₂ - 1)) (Icc (0 : ℝ) 1) := by
        refine continuousOn_const.mul (ContinuousOn.rpow_const
          ((((continuousOn_const.sub continuousOn_id).div_const b₀).div_const b₂).add
            continuousOn_const)
          (fun t ht ↦ Or.inl ?_))
        have : 0 ≤ (1 - t) / b₀ / b₂ :=
          div_nonneg (div_nonneg (sub_nonneg.mpr ht.2) hb₀.le) hb₂.le
        linarith
      refine hrpow.congr fun t _ ↦ ?_
      rw [ex3ParetoDensity_apply]
    · refine ContinuousOn.mul ?_ continuousOn_const
      have hrpow : ContinuousOn
          (fun t ↦ (γ₁ / b₁) * (t / a / b₁ + 1) ^ (-γ₁ - 1)) (Icc (0 : ℝ) 1) := by
        refine continuousOn_const.mul (ContinuousOn.rpow_const
          ((continuousOn_id.div_const a |>.div_const b₁).add continuousOn_const)
          (fun t ht ↦ Or.inl ?_))
        have : 0 ≤ t / a / b₁ := div_nonneg (div_nonneg ht.1 ha.le) hb₁.le
        linarith
      refine hrpow.congr fun t _ ↦ ?_
      rw [ex3ParetoDensity_apply]
  have hF_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (G b) (volume.restrict (Ι 0 1)) := by
    filter_upwards [hs] with b hb
    rw [Set.uIoc_of_le zero_le_one]
    exact ((hG_cont b hb).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (G b₀) volume 0 1 :=
    ((hG_cont b₀ ⟨by linarith, by linarith⟩).mono
      (Set.uIcc_of_le (zero_le_one' ℝ)).subset).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (G' b₀) (volume.restrict (Ι 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (hG'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ b ∈ s, ‖G' b t‖ ≤ C := by
    refine ae_of_all _ fun t ht b hb ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hb_pos : 0 < b := lt_trans (half_pos hb₀) hb.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hta : 0 ≤ t / a := div_nonneg ht.1.le ha.le
    have htb : 0 ≤ (1 - t) / b := div_nonneg h1t hb_pos.le
    have hp1 : (1 - t) / b ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - t) / b) ≤
        (b₀ / 2)⁻¹ * (γ₂ / 4) := by
      have hfac : (1 - t) / b ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - t) / b) =
          b⁻¹ * ((1 - t) / b * ex3ParetoDensity b₂ γ₂ ((1 - t) / b)) := by ring
      rw [hfac]
      have hinv_le : b⁻¹ ≤ (b₀ / 2)⁻¹ := inv_anti₀ (half_pos hb₀) hb.1.le
      have hm_le := mul_ex3ParetoDensity_le hb₂ hγ₂ htb
      have hnn : 0 ≤ (1 - t) / b * ex3ParetoDensity b₂ γ₂ ((1 - t) / b) :=
        mul_nonneg htb (ex3ParetoDensity_pos hb₂ hγ₂_pos htb).le
      exact mul_le_mul hinv_le hm_le hnn (inv_pos.mpr (half_pos hb₀)).le
    have hp2 : ex3ParetoDensity b₁ γ₁ (t / a) * a⁻¹ ≤ (γ₁ / b₁) * a⁻¹ :=
      mul_le_mul_of_nonneg_right (ex3ParetoDensity_le hb₁ hγ₁_pos hta) (inv_pos.mpr ha).le
    have hg1_nn : 0 ≤ (1 - t) / b ^ 2 * ex3ParetoDensity b₂ γ₂ ((1 - t) / b) :=
      mul_nonneg (div_nonneg h1t (sq_nonneg _)) (ex3ParetoDensity_pos hb₂ hγ₂_pos htb).le
    have hg2_nn : 0 ≤ ex3ParetoDensity b₁ γ₁ (t / a) * a⁻¹ :=
      mul_nonneg (ex3ParetoDensity_pos hb₁ hγ₁_pos hta).le (inv_pos.mpr ha).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg1_nn hg2_nn)]
    exact mul_le_mul hp1 hp2 hg2_nn (mul_nonneg (inv_pos.mpr (half_pos hb₀)).le (by positivity))
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ b ∈ s,
      HasDerivAt (fun x ↦ G x t) (G' b t) b := by
    refine ae_of_all _ fun t ht b hb ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hb_pos : 0 < b := lt_trans (half_pos hb₀) hb.1
    have htb : -b₂ < (1 - t) / b := by
      have : 0 ≤ (1 - t) / b := div_nonneg (sub_nonneg.mpr ht.2) hb_pos.le
      linarith
    have harg : HasDerivAt (fun x : ℝ ↦ (1 - t) / x) (-(1 - t) / b ^ 2) b := by
      have h := (hasDerivAt_inv hb_pos.ne').const_mul (1 - t)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      · ring
      · dsimp only; rw [div_eq_mul_inv]
    have hcomp := (hasDerivAt_ex3ParetoSurv (γ := γ₂) hb₂ htb).comp b harg
    have hmul := hcomp.mul_const (ex3ParetoDensity b₁ γ₁ (t / a) * a⁻¹)
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [G']; ring
    · dsimp only [G, Function.comp_def]; ring
  have hterm2 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hsum := hterm1.add (((hasDerivAt_const b₀ (ex3ParetoSurv b₁ γ₁ a⁻¹)).add hterm2).const_mul
    (1 / 100 : ℝ))
  refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
  · rw [ex3ConvDeriv_apply]; ring
  · dsimp only [Pi.add_apply]; rw [ex3ConvSurv_apply]

private lemma hasDerivAt_ex3g₀_snd {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    HasDerivAt (fun b ↦ ex3g₀ a₀ b) (ex3ConvDeriv 12 5 (21 / 10) (17 / 10) a₀ b₀) b₀ := by
  have hp := hasDerivAt_ex3g_part (b₁ := 12) (γ₁ := 5) (b₂ := 21 / 10) (γ₂ := 17 / 10)
    (a := a₀) (b₀ := b₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha₀ hb₀
  have htot := (hasDerivAt_const b₀ ((9 / 100 : ℝ) * ex3ParetoSurv 12 5 a₀⁻¹)).add hp
  refine htot.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [ex3g₀_def, ex3H_def]
  ring

private lemma hasDerivAt_ex3g₀_fst {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    HasDerivAt (fun a ↦ ex3g₀ a b₀) (ex3ConvDeriv (21 / 10) (17 / 10) 12 5 b₀ a₀) a₀ := by
  have hp := hasDerivAt_ex3g_part (b₁ := 21 / 10) (γ₁ := 17 / 10) (b₂ := 12) (γ₂ := 5)
    (a := b₀) (b₀ := a₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb₀ ha₀
  have htot := (hasDerivAt_const a₀
    ((9 / 100 : ℝ) * ex3ParetoSurv (21 / 10) (17 / 10) b₀⁻¹)).add hp
  have hev : (fun a ↦ ex3g₀ a b₀) =ᶠ[𝓝 a₀] fun a ↦
      (9 / 100 : ℝ) * ex3ParetoSurv (21 / 10) (17 / 10) b₀⁻¹ +
        ((9 / 100) * ex3ParetoSurv 12 5 a⁻¹ +
          (1 / 100) * ex3ConvSurv (21 / 10) (17 / 10) 12 5 b₀ a) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha₀] with a ha
    rw [ex3g₀_def, ex3H_symm ha hb₀]
    ring
  exact (htot.congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma hasFDerivAt_ex3g₀ {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ ex3g₀ p.1 p.2)
      (ex3ConvDeriv (21 / 10) (17 / 10) 12 5 b₀ a₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ex3ConvDeriv 12 5 (21 / 10) (17 / 10) a₀ b₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (a₀, b₀) := by
  have hcd := contDiffOn_ex3g₀.hasFDerivAt_of_partial_real (isOpen_Ioi.prod isOpen_Ioi)
    (Set.mk_mem_prod (Set.mem_Ioi.mpr ha₀) (Set.mem_Ioi.mpr hb₀))
  have hfst : partialFst (fun p : ℝ × ℝ ↦ ex3g₀ p.1 p.2) (a₀, b₀) =
      ex3ConvDeriv (21 / 10) (17 / 10) 12 5 b₀ a₀ := by
    rw [partialFst_def]
    exact (hasDerivAt_ex3g₀_fst ha₀ hb₀).deriv
  have hsnd : partialSnd (fun p : ℝ × ℝ ↦ ex3g₀ p.1 p.2) (a₀, b₀) =
      ex3ConvDeriv 12 5 (21 / 10) (17 / 10) a₀ b₀ := by
    rw [partialSnd_def]
    exact (hasDerivAt_ex3g₀_snd ha₀ hb₀).deriv
  rwa [hfst, hsnd] at hcd

private lemma hasFDerivAt_ex3MixtureSurv {w₀ : Fin 2 → ℝ} (hw₀0 : 0 < w₀ 0) (hw₀1 : 0 < w₀ 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 (w₀ 1 / t₀) (w₀ 0 / t₀)
    let db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (w₀ 0 / t₀) (w₀ 1 / t₀)
    let π₀ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
    let π₁ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
    let πₜ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ
    let La : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := t₀⁻¹ • π₀ - (w₀ 0 / t₀ ^ 2) • πₜ
    let Lb : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := t₀⁻¹ • π₁ - (w₀ 1 / t₀ ^ 2) • πₜ
    HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ ex3MixtureSurv q.1 q.2)
      (da • La + db • Lb) (w₀, t₀) := by
  dsimp only
  set da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 (w₀ 1 / t₀) (w₀ 0 / t₀)
  set db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (w₀ 0 / t₀) (w₀ 1 / t₀)
  let π₀ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  let π₁ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  let πₜ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ
  let La : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := t₀⁻¹ • π₀ - (w₀ 0 / t₀ ^ 2) • πₜ
  let Lb : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := t₀⁻¹ • π₁ - (w₀ 1 / t₀ ^ 2) • πₜ
  have ht_inv : HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ q.2⁻¹)
      ((-(t₀ ^ 2)⁻¹) • πₜ) (w₀, t₀) := by
    have h := (hasDerivAt_inv ht₀.ne').comp_hasFDerivAt (w₀, t₀) πₜ.hasFDerivAt
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, τ⟩ ↦ ?_
    simp only [πₜ, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  have ha_div : HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 0 / q.2) La (w₀, t₀) := by
    have hm := π₀.hasFDerivAt.mul ht_inv
    refine (hm.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    · refine ContinuousLinearMap.ext fun ⟨v, τ⟩ ↦ ?_
      simp only [La, π₀, πₜ, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp [ht₀.ne']
      ring
    · simp only [Pi.mul_apply, π₀, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, div_eq_mul_inv]
  have hb_div : HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 1 / q.2) Lb (w₀, t₀) := by
    have hm := π₁.hasFDerivAt.mul ht_inv
    refine (hm.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    · refine ContinuousLinearMap.ext fun ⟨v, τ⟩ ↦ ?_
      simp only [Lb, π₁, πₜ, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp [ht₀.ne']
      ring
    · simp only [Pi.mul_apply, π₁, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, div_eq_mul_inv]
  have hg := hasFDerivAt_ex3g₀ (div_pos hw₀0 ht₀) (div_pos hw₀1 ht₀)
  have hcomp := hg.comp (w₀, t₀) (ha_div.prodMk hb_div)
  refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  · refine ContinuousLinearMap.ext fun ⟨v, τ⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      smul_eq_mul]
    ring
  · exact ex3MixtureSurv_eq_ex3g₀ q.1 q.2

/-- Exact Value-at-Risk characterization for any positive-weight continuous Example 3 mixture:
if `ex3MixtureSurv w t = 1 / 100` for `t > 0` and `w 0, w 1 > 0`, then
`VaR_{0.99}(w 0 * X₁ + w 1 * X₂) = t - (w 0 + w 1) / 2`. -/
theorem ex3_mixture_var_eq {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    {t : ℝ} (ht : 0 < t) (hG : ex3MixtureSurv w t = 1 / 100) :
    cashFlowVaR ex3Measure (99 / 100) (fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω) =
      t - (w 0 + w 1) / 2 := by
  let Z : Ex3Omega → ℝ := fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω
  have hZ_meas : Measurable Z :=
    (measurable_const.mul measurable_ex3X1).add (measurable_const.mul measurable_ex3X2)
  have : IsProbabilityMeasure (ex3Measure.map (-Z)) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.neg.aemeasurable).mpr inferInstance
  set μ := ex3Measure.map (-Z)
  set z := t - (w 0 + w 1) / 2
  have hcdf : cdf μ z = 99 / 100 := by
    rw [ex3_mixture_cdf_eq hw0 hw1 ht, hG]
    norm_num
  have hle : μ.quantile (99 / 100) ≤ z :=
    (Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mpr hcdf.symm.le
  have hge : z ≤ μ.quantile (99 / 100) := by
    refine le_of_forall_lt fun z' hz' ↦ ?_
    rw [Measure.lt_quantile_iff μ (by norm_num) (by norm_num)]
    by_cases hz'_le : z' ≤ -(w 0 + w 1) / 2
    · exact (ex3_mixture_cdf_le_of_nonpos hw0 hw1 hz'_le).trans_lt (by norm_num)
    · push Not at hz'_le
      set t' := z' + (w 0 + w 1) / 2
      have ht'_pos : 0 < t' := by dsimp [t']; linarith
      have ht'_lt : t' < t := by dsimp [t', z] at *; linarith
      have hz'_eq : z' = t' - (w 0 + w 1) / 2 := by dsimp [t']; ring
      rw [hz'_eq, ex3_mixture_cdf_eq hw0 hw1 ht'_pos]
      have hgt := ex3MixtureSurv_strictAnti_t hw0 hw1 ht'_pos ht'_lt
      rw [hG] at hgt
      linarith
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]
  exact le_antisymm hle hge

private lemma hasFDerivAt_ex3_mixture_var_weights {w₀ : Fin 2 → ℝ} (hw₀0 : 0 < w₀ 0)
    (hw₀1 : 0 < w₀ 1) {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv w₀ t₀ = 1 / 100) :
    let da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 (w₀ 1 / t₀) (w₀ 0 / t₀)
    let db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (w₀ 0 / t₀) (w₀ 1 / t₀)
    let S_d := da * w₀ 0 + db * w₀ 1
    let Lt : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      (da * t₀ / S_d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (db * t₀ / S_d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let Lq : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      Lt - (1 / 2 : ℝ) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    HasFDerivAt (portfolioRisk (cashFlowVaR ex3Measure (99 / 100)) ![ex3X1, ex3X2]) Lq w₀ := by
  dsimp only
  set da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 (w₀ 1 / t₀) (w₀ 0 / t₀)
  set db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (w₀ 0 / t₀) (w₀ 1 / t₀)
  have hda_pos : 0 < da :=
    ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos hw₀1 ht₀) (div_pos hw₀0 ht₀)
  have hdb_pos : 0 < db :=
    ex3ConvDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos hw₀0 ht₀) (div_pos hw₀1 ht₀)
  set S_d := da * w₀ 0 + db * w₀ 1
  have hSd_pos : 0 < S_d := by positivity
  set D : ℝ := S_d / t₀ ^ 2
  have hD_pos : 0 < D := by positivity
  let Lt : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (da * t₀ / S_d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    (db * t₀ / S_d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let Lq : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    Lt - (1 / 2 : ℝ) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hf_eq : ∀ w : Fin 2 → ℝ,
      portfolioRisk (cashFlowVaR ex3Measure (99 / 100)) ![ex3X1, ex3X2] w =
        cashFlowVaR ex3Measure (99 / 100) (fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω) := by
    intro w
    rw [portfolioRisk_apply]
    congr 1; ext ω
    simp [Fin.sum_univ_two]
  have hf₀ : portfolioRisk (cashFlowVaR ex3Measure (99 / 100)) ![ex3X1, ex3X2] w₀ =
      t₀ - (w₀ 0 + w₀ 1) / 2 := by
    rw [hf_eq]
    exact ex3_mixture_var_eq hw₀0 hw₀1 ht₀ hG₀
  have hG_fd := hasFDerivAt_ex3MixtureSurv hw₀0 hw₀1 ht₀
  let π₀ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  let π₁ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  let πₜ : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ
  let La : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := t₀⁻¹ • π₀ - (w₀ 0 / t₀ ^ 2) • πₜ
  let Lb : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := t₀⁻¹ • π₁ - (w₀ 1 / t₀ ^ 2) • πₜ
  let dG : (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := da • La + db • Lb
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := max 1 (‖Lt‖ + ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_o := (Asymptotics.isLittleO_iff.mp hG_fd.isLittleO)
    (c := D * ε / (2 * M)) (by positivity)
  let tPlus : (Fin 2 → ℝ) → ℝ := fun v ↦ t₀ + Lt v + ε * ‖v‖
  let tMinus : (Fin 2 → ℝ) → ℝ := fun v ↦ t₀ + Lt v - ε * ‖v‖
  have htP_cont : Continuous (fun v : Fin 2 → ℝ ↦ (w₀ + v, tPlus v)) :=
    (continuous_const.add continuous_id).prodMk
      ((continuous_const.add Lt.continuous).add (continuous_const.mul continuous_norm))
  have htM_cont : Continuous (fun v : Fin 2 → ℝ ↦ (w₀ + v, tMinus v)) :=
    (continuous_const.add continuous_id).prodMk
      ((continuous_const.add Lt.continuous).sub (continuous_const.mul continuous_norm))
  have htP0 : (w₀ + 0, tPlus 0) = (w₀, t₀) := by simp [tPlus]
  have htM0 : (w₀ + 0, tMinus 0) = (w₀, t₀) := by simp [tMinus]
  have htP_tend : Tendsto (fun v : Fin 2 → ℝ ↦ (w₀ + v, tPlus v)) (𝓝 0) (𝓝 (w₀, t₀)) :=
    htP0 ▸ htP_cont.continuousAt.tendsto
  have htM_tend : Tendsto (fun v : Fin 2 → ℝ ↦ (w₀ + v, tMinus v)) (𝓝 0) (𝓝 (w₀, t₀)) :=
    htM0 ▸ htM_cont.continuousAt.tendsto
  have htP_ev : ∀ᶠ v in 𝓝 (0 : Fin 2 → ℝ),
      ‖ex3MixtureSurv (w₀ + v) (tPlus v) - ex3MixtureSurv w₀ t₀ -
        dG ((w₀ + v, tPlus v) - (w₀, t₀))‖ ≤
          (D * ε / (2 * M)) * ‖(w₀ + v, tPlus v) - (w₀, t₀)‖ :=
    htP_tend.eventually hG_o
  have htM_ev : ∀ᶠ v in 𝓝 (0 : Fin 2 → ℝ),
      ‖ex3MixtureSurv (w₀ + v) (tMinus v) - ex3MixtureSurv w₀ t₀ -
        dG ((w₀ + v, tMinus v) - (w₀, t₀))‖ ≤
          (D * ε / (2 * M)) * ‖(w₀ + v, tMinus v) - (w₀, t₀)‖ :=
    htM_tend.eventually hG_o
  have hw0_ev : ∀ᶠ v : Fin 2 → ℝ in 𝓝 0, 0 < (w₀ + v) 0 := by
    have hc : Continuous (fun v : Fin 2 → ℝ ↦ (w₀ + v) 0) :=
      (continuous_apply 0).comp (continuous_const.add continuous_id)
    exact (continuousAt_const (y := (0 : ℝ))).eventually_lt hc.continuousAt
      (by simpa using hw₀0)
  have hw1_ev : ∀ᶠ v : Fin 2 → ℝ in 𝓝 0, 0 < (w₀ + v) 1 := by
    have hc : Continuous (fun v : Fin 2 → ℝ ↦ (w₀ + v) 1) :=
      (continuous_apply 1).comp (continuous_const.add continuous_id)
    exact (continuousAt_const (y := (0 : ℝ))).eventually_lt hc.continuousAt
      (by simpa using hw₀1)
  have htM_pos_ev : ∀ᶠ v : Fin 2 → ℝ in 𝓝 0, 0 < tMinus v := by
    have hc : Continuous tMinus :=
      (continuous_const.add Lt.continuous).sub (continuous_const.mul continuous_norm)
    exact (continuousAt_const (y := (0 : ℝ))).eventually_lt hc.continuousAt
      (by simpa [tMinus] using ht₀)
  filter_upwards [htP_ev, htM_ev, hw0_ev, hw1_ev, htM_pos_ev] with v hvP hvM hv0 hv1 htM_pos
  by_cases hv_zero : v = 0
  · subst hv_zero
    simp
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_zero
  have htP_pos : 0 < tPlus v := by
    have : tMinus v ≤ tPlus v := by
      dsimp [tMinus, tPlus]; linarith [mul_nonneg hε.le (norm_nonneg v)]
    linarith
  have hdG_eval : ∀ δ : ℝ, dG (v, Lt v + δ) = -D * δ := fun δ ↦ by
    simp only [dG, La, Lb, π₀, π₁, πₜ, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, Lt]
    dsimp only [D, S_d]
    field_simp [ht₀.ne', hSd_pos.ne']
    ring
  have hnormP : ‖(w₀ + v, tPlus v) - (w₀, t₀)‖ ≤ M * ‖v‖ := by
    have hdiff : (w₀ + v, tPlus v) - (w₀, t₀) = (v, tPlus v - t₀) :=
      Prod.ext (add_sub_cancel_left w₀ v) rfl
    rw [hdiff, Prod.norm_def]
    have h1 : ‖v‖ ≤ M * ‖v‖ := le_mul_of_one_le_left (norm_nonneg v) (le_max_left _ _)
    have h2 : ‖tPlus v - t₀‖ ≤ M * ‖v‖ := by
      have heq : tPlus v - t₀ = Lt v + ε * ‖v‖ := by dsimp [tPlus]; ring
      rw [heq, Real.norm_eq_abs]
      calc |Lt v + ε * ‖v‖| ≤ |Lt v| + |ε * ‖v‖| := abs_add_le _ _
        _ ≤ ‖Lt‖ * ‖v‖ + ε * ‖v‖ := by
          gcongr
          · exact Lt.le_opNorm v
          · rw [abs_of_nonneg (mul_nonneg hε.le (norm_nonneg v))]
        _ = (‖Lt‖ + ε) * ‖v‖ := by ring
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
    exact max_le h1 h2
  have hnormM : ‖(w₀ + v, tMinus v) - (w₀, t₀)‖ ≤ M * ‖v‖ := by
    have hdiff : (w₀ + v, tMinus v) - (w₀, t₀) = (v, tMinus v - t₀) :=
      Prod.ext (add_sub_cancel_left w₀ v) rfl
    rw [hdiff, Prod.norm_def]
    have h1 : ‖v‖ ≤ M * ‖v‖ := le_mul_of_one_le_left (norm_nonneg v) (le_max_left _ _)
    have h2 : ‖tMinus v - t₀‖ ≤ M * ‖v‖ := by
      have heq : tMinus v - t₀ = Lt v - ε * ‖v‖ := by dsimp [tMinus]; ring
      rw [heq, Real.norm_eq_abs]
      calc |Lt v - ε * ‖v‖| ≤ |Lt v| + |ε * ‖v‖| := abs_sub _ _
        _ ≤ ‖Lt‖ * ‖v‖ + ε * ‖v‖ := by
          gcongr
          · exact Lt.le_opNorm v
          · rw [abs_of_nonneg (mul_nonneg hε.le (norm_nonneg v))]
        _ = (‖Lt‖ + ε) * ‖v‖ := by ring
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
    exact max_le h1 h2
  have hsubP : (w₀ + v, tPlus v) - (w₀, t₀) = (v, Lt v + ε * ‖v‖) := by
    ext <;> simp [tPlus]; ring
  have hsubM : (w₀ + v, tMinus v) - (w₀, t₀) = (v, Lt v + -(ε * ‖v‖)) := by
    ext <;> simp [tMinus]; ring
  have hGP_le : ex3MixtureSurv (w₀ + v) (tPlus v) ≤ 1 / 100 := by
    rw [hsubP, hdG_eval (ε * ‖v‖), Real.norm_eq_abs] at hvP
    have hupp := (abs_le.mp hvP).2
    rw [← hsubP] at hupp
    have h2 : (D * ε / (2 * M)) * ‖(w₀ + v, tPlus v) - (w₀, t₀)‖ ≤ (D * ε / 2) * ‖v‖ := by
      calc (D * ε / (2 * M)) * ‖(w₀ + v, tPlus v) - (w₀, t₀)‖
          ≤ (D * ε / (2 * M)) * (M * ‖v‖) := mul_le_mul_of_nonneg_left hnormP (by positivity)
        _ = (D * ε / 2) * ‖v‖ := by field_simp [hM_pos.ne']
    have hsub_eq : ex3MixtureSurv (w₀ + v) (tPlus v) - ex3MixtureSurv w₀ t₀ - -D * (ε * ‖v‖) =
        ex3MixtureSurv (w₀ + v) (tPlus v) - ex3MixtureSurv w₀ t₀ + D * (ε * ‖v‖) := by ring
    have hprod : D * (ε * ‖v‖) = 2 * ((D * ε / 2) * ‖v‖) := by ring
    have hdn : 0 ≤ (D * ε / 2) * ‖v‖ := by positivity
    linarith [hG₀, hupp, h2, hsub_eq, hprod, hdn]
  have hGM_gt : 1 / 100 < ex3MixtureSurv (w₀ + v) (tMinus v) := by
    rw [hsubM, hdG_eval (-(ε * ‖v‖)), Real.norm_eq_abs] at hvM
    have hlow := (abs_le.mp hvM).1
    rw [← hsubM] at hlow
    have h2 : (D * ε / (2 * M)) * ‖(w₀ + v, tMinus v) - (w₀, t₀)‖ ≤ (D * ε / 2) * ‖v‖ := by
      calc (D * ε / (2 * M)) * ‖(w₀ + v, tMinus v) - (w₀, t₀)‖
          ≤ (D * ε / (2 * M)) * (M * ‖v‖) := mul_le_mul_of_nonneg_left hnormM (by positivity)
        _ = (D * ε / 2) * ‖v‖ := by field_simp [hM_pos.ne']
    have hsub_eq :
        ex3MixtureSurv (w₀ + v) (tMinus v) - ex3MixtureSurv w₀ t₀ - -D * -(ε * ‖v‖) =
          ex3MixtureSurv (w₀ + v) (tMinus v) - ex3MixtureSurv w₀ t₀ - D * (ε * ‖v‖) := by ring
    have hprod : D * (ε * ‖v‖) = 2 * ((D * ε / 2) * ‖v‖) := by ring
    have hdn_pos : 0 < (D * ε / 2) * ‖v‖ := by positivity
    linarith [hG₀, hlow, h2, hsub_eq, hprod, hdn_pos]
  let Zw : Ex3Omega → ℝ := fun ω ↦ (w₀ + v) 0 * ex3X1 ω + (w₀ + v) 1 * ex3X2 ω
  have hZw_meas : Measurable Zw :=
    (measurable_const.mul measurable_ex3X1).add (measurable_const.mul measurable_ex3X2)
  have : IsProbabilityMeasure (ex3Measure.map (-Zw)) :=
    (Measure.isProbabilityMeasure_map_iff hZw_meas.neg.aemeasurable).mpr inferInstance
  set μw := ex3Measure.map (-Zw)
  have hqP : portfolioRisk (cashFlowVaR ex3Measure (99 / 100)) ![ex3X1, ex3X2] (w₀ + v) ≤
      tPlus v - ((w₀ + v) 0 + (w₀ + v) 1) / 2 := by
    rw [hf_eq, cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.quantile_le_iff μw (by norm_num) (by norm_num)]
    rw [ex3_mixture_cdf_eq hv0 hv1 htP_pos]
    linarith
  have hqM : tMinus v - ((w₀ + v) 0 + (w₀ + v) 1) / 2 ≤
      portfolioRisk (cashFlowVaR ex3Measure (99 / 100)) ![ex3X1, ex3X2] (w₀ + v) := by
    rw [hf_eq, cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]
    refine le_of_lt ?_
    rw [Measure.lt_quantile_iff μw (by norm_num) (by norm_num)]
    rw [ex3_mixture_cdf_eq hv0 hv1 htM_pos]
    linarith
  rw [hf₀, Real.norm_eq_abs, abs_le]
  have hLq_eval : Lq v = Lt v - (v 0 + v 1) / 2 := by
    simp only [Lq, sub_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [hLq_eval]
  have hsum_eq : ((w₀ + v) 0 + (w₀ + v) 1) / 2 - (w₀ 0 + w₀ 1) / 2 = (v 0 + v 1) / 2 := by
    simp only [Pi.add_apply]
    ring
  dsimp only [tPlus, tMinus] at hqP hqM
  constructor <;> linarith

/-- Fréchet differentiability of `portfolioRisk (cashFlowVaR ex3Measure (99 / 100))` at unit
weights on `![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_var_hasFDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    let da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - u) / t₀) (u / t₀)
    let db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (u / t₀) ((1 - u) / t₀)
    let S_d := da * u + db * (1 - u)
    let v₀ := u * (da * t₀ / S_d - 1 / 2)
    let v₁ := (1 - u) * (db * t₀ / S_d - 1 / 2)
    HasFDerivAt
      (portfolioRisk (cashFlowVaR ex3Measure (99 / 100)) ![u • ex3X1, (1 - u) • ex3X2])
      (v₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       v₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      (fun _ ↦ 1) := by
  dsimp only
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hw := hasFDerivAt_ex3_mixture_var_weights (w₀ := ![u, 1 - u])
    (by simpa using hu0) (by simpa using hu1) ht₀ hG₀
  let M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi
    ![u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
      (1 - u) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]
  have hM1 : M (fun _ ↦ 1) = ![u, 1 - u] := by
    ext i; fin_cases i <;> simp [M]
  have hcomp := (hM1 ▸ hw).comp (fun _ : Fin 2 ↦ (1 : ℝ)) M.hasFDerivAt
  refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  · ext w
    simp only [M, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  · dsimp only [Function.comp_def]
    rw [portfolioRisk_apply, portfolioRisk_apply]
    congr 1; ext ω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, M, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply]
    ring

/-- Exact first-asset Value-at-Risk Euler allocation per unit weight on
`![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_var_euler_0 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    let da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - u) / t₀) (u / t₀)
    let db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (u / t₀) ((1 - u) / t₀)
    eulerAllocation (cashFlowVaR ex3Measure (99 / 100)) ![u • ex3X1, (1 - u) • ex3X2] 0 / u =
      da * t₀ / (da * u + db * (1 - u)) - 1 / 2 := by
  dsimp only
  have hfd := ex3_mixture_var_hasFDerivAt hu ht₀ hG₀
  rw [eulerAllocation_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  have hu0 : u ≠ 0 := hu.1.ne'
  simp [hu0]

/-- Exact second-asset Value-at-Risk Euler allocation per unit weight on
`![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_var_euler_1 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    let da := ex3ConvDeriv (21 / 10) (17 / 10) 12 5 ((1 - u) / t₀) (u / t₀)
    let db := ex3ConvDeriv 12 5 (21 / 10) (17 / 10) (u / t₀) ((1 - u) / t₀)
    eulerAllocation (cashFlowVaR ex3Measure (99 / 100))
        ![u • ex3X1, (1 - u) • ex3X2] 1 / (1 - u) =
      db * t₀ / (da * u + db * (1 - u)) - 1 / 2 := by
  dsimp only
  have hfd := ex3_mixture_var_hasFDerivAt hu ht₀ hG₀
  rw [eulerAllocation_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  simp [hu1]

/-- Fréchet differentiability and tail-integral gradient of
`portfolioRisk (cashFlowES ex3Measure (99 / 100))` at unit weights on
`![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_es_hasFDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    let W : Fin 2 → Ex3Omega → ℝ := ![u • ex3X1, (1 - u) • ex3X2]
    let Z₀ : Ex3Omega → ℝ := fun ω ↦ u * ex3X1 ω + (1 - u) * ex3X2 ω
    let B : Set Ex3Omega := {ω | Z₀ ω ≤ 1 / 2 - t₀}
    HasFDerivAt (portfolioRisk (cashFlowES ex3Measure (99 / 100)) W)
      ((-100 * ∫ ω in B, W 0 ω ∂ex3Measure) •
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       (-100 * ∫ ω in B, W 1 ω ∂ex3Measure) •
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      (fun _ ↦ 1) := by
  dsimp only
  let W : Fin 2 → Ex3Omega → ℝ := ![u • ex3X1, (1 - u) • ex3X2]
  have hInt : ∀ j : Fin 2, Integrable (W j) ex3Measure := fun j ↦ by
    fin_cases j
    · exact ex3_integrable_X1.smul u
    · exact ex3_integrable_X2.smul (1 - u)
  have hZ_pt : ∀ ω, (∑ j : Fin 2, (1 : ℝ) * W j ω) = u * ex3X1 ω + (1 - u) * ex3X2 ω := by
    intro ω
    simp only [W, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, one_mul]
  have hZ_eq : (fun ω ↦ ∑ j : Fin 2, (1 : ℝ) * W j ω) =
      fun ω ↦ ![u, 1 - u] 0 * ex3X1 ω + ![u, 1 - u] 1 * ex3X2 ω := by
    ext ω
    rw [hZ_pt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hvar : cashFlowVaR ex3Measure (99 / 100) (fun ω ↦ ∑ j : Fin 2, (1 : ℝ) * W j ω) =
      t₀ - 1 / 2 := by
    rw [hZ_eq, ex3_mixture_var_eq hu.1 (sub_pos.mpr hu.2) ht₀ hG₀]
    norm_num
  have hnoatom : ex3Measure {ω | (∑ j : Fin 2, (1 : ℝ) * W j ω) =
      -cashFlowVaR ex3Measure (99 / 100) (fun ω ↦ ∑ j : Fin 2, (1 : ℝ) * W j ω)} = 0 := by
    rw [hvar]
    simp_rw [hZ_pt]
    have heq : {ω : Ex3Omega | u * ex3X1 ω + (1 - u) * ex3X2 ω = -(t₀ - 1 / 2)} =
        {ω : Ex3Omega | u * ex3X1 ω + (1 - u) * ex3X2 ω = (u + (1 - u)) / 2 - t₀} := by
      ext ω; ring_nf
    rw [heq]
    exact ex3_mixture_no_atom hu.1 (sub_pos.mpr hu.2) ht₀
  have hfd := hasFDerivAt_portfolioRisk_cashFlowES_of_no_atom (P := ex3Measure) (α := 99 / 100)
    ⟨by norm_num, by norm_num⟩ hInt (fun _ : Fin 2 ↦ (1 : ℝ)) hnoatom
  have hB_eq : {ω : Ex3Omega | (∑ j : Fin 2, (1 : ℝ) * W j ω) ≤
      -cashFlowVaR ex3Measure (99 / 100) (fun ω ↦ ∑ j : Fin 2, (1 : ℝ) * W j ω)} =
      {ω : Ex3Omega | u * ex3X1 ω + (1 - u) * ex3X2 ω ≤ 1 / 2 - t₀} := by
    rw [hvar]
    simp_rw [hZ_pt]
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h100 : -(1 - (99 / 100 : ℝ))⁻¹ = -100 := by norm_num
  refine hfd.congr_fderiv ?_
  ext v
  simp_rw [hB_eq]
  simp only [Fin.sum_univ_two, h100, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rfl

/-- Exact tail-integral formula for the first-asset Expected Shortfall Euler allocation per unit
weight on `![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_es_euler_0 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    eulerAllocation (cashFlowES ex3Measure (99 / 100)) ![u • ex3X1, (1 - u) • ex3X2] 0 / u =
      -100 * ∫ ω in {ω | u * ex3X1 ω + (1 - u) * ex3X2 ω ≤ 1 / 2 - t₀}, ex3X1 ω ∂ex3Measure := by
  have hfd := ex3_mixture_es_hasFDerivAt hu ht₀ hG₀
  rw [eulerAllocation_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte, mul_one,
    mul_zero, add_zero, integral_const_mul]
  have hu0 : u ≠ 0 := hu.1.ne'
  set I : ℝ := ∫ ω in {ω | u * ex3X1 ω + (1 - u) * ex3X2 ω ≤ 1 / 2 - t₀}, ex3X1 ω ∂ex3Measure
  calc -100 * (u * I) / u = -100 * I := by field_simp [hu0]

/-- Exact tail-integral formula for the second-asset Expected Shortfall Euler allocation per unit
weight on `![u • ex3X1, (1 - u) • ex3X2]` for `u ∈ (0, 1)`. -/
theorem ex3_mixture_es_euler_1 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hG₀ : ex3MixtureSurv ![u, 1 - u] t₀ = 1 / 100) :
    eulerAllocation (cashFlowES ex3Measure (99 / 100))
        ![u • ex3X1, (1 - u) • ex3X2] 1 / (1 - u) =
      -100 * ∫ ω in {ω | u * ex3X1 ω + (1 - u) * ex3X2 ω ≤ 1 / 2 - t₀}, ex3X2 ω ∂ex3Measure := by
  have hfd := ex3_mixture_es_hasFDerivAt hu ht₀ hG₀
  rw [eulerAllocation_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, zero_ne_one,
    ↓reduceIte, mul_zero, mul_one, zero_add, integral_const_mul]
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  set I : ℝ := ∫ ω in {ω | u * ex3X1 ω + (1 - u) * ex3X2 ω ≤ 1 / 2 - t₀}, ex3X2 ω ∂ex3Measure
  calc -100 * ((1 - u) * I) / (1 - u) = -100 * I := by field_simp [hu1]

end SmoothnessAndDerivatives

end Papers.arxiv_2405_00606
