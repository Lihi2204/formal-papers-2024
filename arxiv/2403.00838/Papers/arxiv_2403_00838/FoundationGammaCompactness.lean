module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2403_00838.SharpInterfaceLimit

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Compactness in `H¹(0, λ)` for the Elastic-Foundation Model (Section 3)

This module establishes the precompactness half of Proposition 3 (`\label{prop3}`) from
Section 3 of Healey, Paroni, and Rosakis (`arXiv:2403.00838`):

* Under the quadratic large-`H` growth condition `W*(H) ≥ C H²` (`\label{eq8}`), any sequence
  `{h_n}` in `H²(0, λ)` with uniformly bounded rescaled foundation-coupled energies
  `V_{ε_n}[h_n] ≤ K` (`ε_n → 0⁺`) admits a strongly convergent subsequence in `H¹(0, λ)`, and
  every subsequential limit point `h_* ∈ H¹(0, λ)` is piecewise affine with `h_*' ∈ {0, 1}` a.e.
  on `(0, λ)` and `h_*(0) = 0`, `h_*(λ) = 1` (`proposition_3_compactness`).

## Main declarations

* `Papers.«arxiv-2403.00838».proposition_3_compactness`: precompactness in strong `H¹(0, λ)`
  under uniform `V_{ε_n}[h_n]` bounds (`\label{prop3}`).

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{eq10}` and `\label{prop3}` (lines 713–764): `proposition_3_compactness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Auxiliary Norm, Coercivity, and Energy Comparison Lemmas -/

lemma lp_two_norm_sq_eq_integral {lam : ℝ}
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 lam))) :
    ‖u‖ ^ 2 = ∫ y in Ioo 0 lam, (u y) ^ 2 := by
  have hint : Integrable (fun y ↦ (u y) ^ 2) (volume.restrict (Ioo 0 lam)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp u).integrable_norm_rpow
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
      (Lp.aestronglyMeasurable u)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, one_div, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards with y
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

private lemma sq_sub_le_abs_sub_add_inverseStoredEnergy {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {C M : ℝ} (hC : 0 < C) (hM : 1 < M)
    (hgrowth : ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {H s : ℝ} (hH : 0 ≤ H) (hs : s = 0 ∨ s = 1) :
    (H - s) ^ 2 ≤ (M + 1) * |H - s| + (1 / C) * inverseStoredEnergy W H := by
  have hW_nonneg : 0 ≤ (1 / C) * inverseStoredEnergy W H :=
    mul_nonneg (by positivity) (inverseStoredEnergy_nonneg hW H)
  have hs_bnd : 0 ≤ s ∧ s ≤ 1 := by
    rcases hs with rfl | rfl <;> constructor <;> norm_num
  by_cases hHM : H ≤ M
  · have habs_le : |H - s| ≤ M + 1 := by
      rw [abs_le]; constructor <;> linarith
    have hsq_le : (H - s) ^ 2 ≤ (M + 1) * |H - s| := by
      calc
        (H - s) ^ 2 = |H - s| * |H - s| := by rw [← sq_abs, sq]
        _ ≤ (M + 1) * |H - s| := mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
    linarith
  · push Not at hHM
    have hdiff_nonneg : 0 ≤ H - s := by linarith
    have hdiff_le_H : H - s ≤ H := by linarith
    have hsq_le_H : (H - s) ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ hdiff_nonneg hdiff_le_H 2
    have hH_le_W : H ^ 2 ≤ (1 / C) * inverseStoredEnergy W H := by
      have hg := hgrowth H hHM.le
      calc
        H ^ 2 = (1 / C) * (C * H ^ 2) := by field_simp [hC.ne']
        _ ≤ (1 / C) * inverseStoredEnergy W H := mul_le_mul_of_nonneg_left hg (by positivity)
    have hlin_nonneg : 0 ≤ (M + 1) * |H - s| := by positivity
    linarith

lemma rescaledFreeBarEnergy_le_rescaledFoundationEnergy {W : ℝ → ℝ}
    (_hW : IsStoredEnergy W) {eps mu lam : ℝ} (hmu : 0 < mu) (hlam0 : 0 < lam)
    (h : H1Interval lam) (H : L1Interval lam)
    (hgH : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] H) :
    rescaledFreeBarEnergy W eps lam H ≤ rescaledFoundationEnergy W eps mu lam hlam0 h := by
  classical
  by_cases hex : 0 < eps ∧ ∃ w : H2Interval lam,
      TauCeti.Wkp.firstOrder 1 w = h ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 < TauCeti.W1p.gradient h y) ∧
      TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1
  · obtain ⟨heps, w, hwh, hpos, hbc0, hbc1⟩ := hex
    let u : H1Interval lam := TauCeti.Wkp.derivW1pL 0 lam 2 w
    have hu_val : TauCeti.W1p.value u = TauCeti.W1p.gradient h := by
      rw [TauCeti.Wkp.value_derivW1pL w]
      have hlo : TauCeti.Wkp.lowerOrder 1 w = h := by
        rw [← hwh, TauCeti.Wkp.firstOrder_one]
      rw [hlo]
    have huH : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] H := by
      rw [hu_val]; exact hgH
    have hadm : IsAdmissibleFreeBar lam u := by
      refine ⟨?_, ?_⟩
      · rw [hu_val]
        filter_upwards [hpos] with y hy using hy.le
      · rw [hu_val]
        have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam0 h
          ⟨0, ⟨le_rfl, hlam0.le⟩⟩ ⟨lam, ⟨hlam0.le, le_rfl⟩⟩
        rw [hbc0, hbc1] at hftc
        linarith
    rw [rescaledFreeBarEnergy_eq_of_w1p W heps u H huH hadm,
      rescaledFoundationEnergy_eq_of_w2p W hlam0 heps w h hwh hpos hbc0 hbc1]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae ?_)
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w, hpos] with y hy_grad hy_pos
    refine ENNReal.ofReal_le_ofReal ?_
    have hval_y : TauCeti.W1p.value u y = TauCeti.W1p.gradient h y := by rw [hu_val]
    have hgrad_y : TauCeti.W1p.gradient u y = TauCeti.Wkp.iteratedGradient 1 w y 1 := hy_grad
    rw [hval_y, hgrad_y]
    have hfound_nonneg :
        0 ≤ (mu * TauCeti.W1p.gradient h y / 2) * (y - lam * TauCeti.W1p.value h y) ^ 2 := by
      have : 0 ≤ mu * TauCeti.W1p.gradient h y / 2 := by positivity
      exact mul_nonneg this (sq_nonneg _)
    linarith
  · have htop : rescaledFoundationEnergy W eps mu lam hlam0 h = ⊤ := by
      rw [rescaledFoundationEnergy_def, dite_eq_right_iff.mpr fun h ↦ absurd h hex]
    rw [htop]; exact le_top

private lemma l2_gradient_tendsto_of_l1_and_energy {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam0 : 0 < lam)
    {eps : ℕ → ℝ} (heps_pos : ∀ n, 0 < eps n) (heps_lim : Tendsto eps atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) {hSeq : ℕ → H1Interval lam}
    (hbdd : ∀ n, rescaledFoundationEnergy W (eps n) mu lam hlam0 (hSeq n) ≤ (K : EReal))
    {HStar : L1Interval lam} {HSeq : ℕ → L1Interval lam}
    (hH_ae : ∀ n, (TauCeti.W1p.gradient (hSeq n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HSeq n)
    (hH_lim : Tendsto HSeq atTop (𝓝 HStar))
    (h01 : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), HStar y = 0 ∨ HStar y = 1) :
    ∃ gStar : Lp ℝ 2 (volume.restrict (Ioo 0 lam)),
      (gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HStar ∧
      Tendsto (fun n ↦ TauCeti.W1p.gradient (hSeq n)) atTop (𝓝 gStar) := by
  obtain ⟨C, M, hC, hM, hgrowth_ineq⟩ := hgrowth
  have hfin_meas : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hHStar_mem2 : MemLp HStar 2 (volume.restrict (Ioo 0 lam)) := by
    refine MemLp.of_bound (Lp.aestronglyMeasurable HStar) 1 ?_
    filter_upwards [h01] with y hy
    rcases hy with h0 | h1
    · simp [h0]
    · simp [h1]
  let gStar : Lp ℝ 2 (volume.restrict (Ioo 0 lam)) := hHStar_mem2.toLp HStar
  have hgStar_ae : (gStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HStar :=
    MemLp.coeFn_toLp hHStar_mem2
  refine ⟨gStar, hgStar_ae, ?_⟩
  have hsq_tendsto : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (hSeq n) - gStar‖ ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ n,
        ‖TauCeti.W1p.gradient (hSeq n) - gStar‖ ^ 2 ≤
          (M + 1) * ‖HSeq n - HStar‖ + (eps n / C) * K := by
      intro n
      have hn := hbdd n
      have hn_copy := hn
      rw [rescaledFoundationEnergy_def] at hn_copy
      split_ifs at hn_copy with hex
      · obtain ⟨_, w, hwh, hpos, hbc0, hbc1⟩ := hex
        rw [rescaledFoundationEnergy_eq_of_w2p W hlam0 (heps_pos n) w (hSeq n)
          hwh hpos hbc0 hbc1, ← max_eq_left hK, ← EReal.coe_ennreal_ofReal] at hn
        have hlint_le : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
            ((1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))) ≤
            ENNReal.ofReal K := by
          refine (lintegral_mono_ae ?_).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mp hn)
          filter_upwards [hpos] with y hy_pos
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ (eps n / 2) * (TauCeti.Wkp.iteratedGradient 1 w y 1) ^ 2 := by positivity
          have h2 : 0 ≤ (mu * TauCeti.W1p.gradient (hSeq n) y / 2) *
              (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2 := by
            have : 0 ≤ mu * TauCeti.W1p.gradient (hSeq n) y / 2 := by positivity
            exact mul_nonneg this (sq_nonneg _)
          linarith
        have hW_int : Integrable (fun y ↦ inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))
            (volume.restrict (Ioo 0 lam)) := by
          have hmeas_W : AEStronglyMeasurable
              (fun y ↦ inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))
              (volume.restrict (Ioo 0 lam)) := by
            have hc : Continuous (fun t : ℝ ↦ inverseStoredEnergy W (max t 0)) :=
              (continuousOn_inverseStoredEnergy hW).comp_continuous
                (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ 0)
            refine (hc.measurable.comp_aemeasurable
              (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (hSeq n))).aemeasurable)
              |>.aestronglyMeasurable.congr ?_
            filter_upwards [hpos] with y hy
            simp [max_eq_left hy.le]
          have hlint_W : (∫⁻ y in Ioo 0 lam,
              ENNReal.ofReal (inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))) < ⊤ := by
            have hscale : (∫⁻ y in Ioo 0 lam,
                ENNReal.ofReal (inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))) =
                ENNReal.ofReal (eps n) * (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
                  ((1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun y ↦ ?_
              rw [← ENNReal.ofReal_mul (heps_pos n).le]
              congr 1
              field_simp [(heps_pos n).ne']
            rw [hscale]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)
          have hinv_nn : ∀ y, 0 ≤ inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y) := fun y ↦
            inverseStoredEnergy_nonneg hW _
          refine ⟨hmeas_W, ?_⟩
          change (∫⁻ y in Ioo 0 lam, ‖inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)‖ₑ) < ⊤
          simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hinv_nn _)] using hlint_W
        have hW_int_le :
            (∫ y in Ioo 0 lam, inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)) ≤
              eps n * K := by
          have h2 : (∫ y in Ioo 0 lam,
              (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)) ≤ K := by
            rw [integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (inverseStoredEnergy_nonneg hW _))
              (hW_int.const_mul (1 / eps n)).aestronglyMeasurable]
            exact ENNReal.toReal_le_of_le_ofReal hK hlint_le
          have h3 : (1 / eps n) *
              (∫ y in Ioo 0 lam, inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)) ≤ K := by
            rwa [integral_const_mul] at h2
          calc
            (∫ y in Ioo 0 lam, inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))
                = eps n * ((1 / eps n) *
                    ∫ y in Ioo 0 lam, inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)) := by
                  field_simp [(heps_pos n).ne']
            _ ≤ eps n * K := mul_le_mul_of_nonneg_left h3 (heps_pos n).le
        rw [lp_two_norm_sq_eq_integral]
        have hint_lhs : Integrable (fun y ↦ (TauCeti.W1p.gradient (hSeq n) y - gStar y) ^ 2)
            (volume.restrict (Ioo 0 lam)) := by
          refine ((Lp.memLp (TauCeti.W1p.gradient (hSeq n) - gStar)).integrable_norm_rpow
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top).congr ?_
          filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) gStar] with y hy
          rw [hy, Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
        have hint_abs : Integrable (fun y ↦ |HSeq n y - HStar y|)
            (volume.restrict (Ioo 0 lam)) :=
          (memLp_one_iff_integrable.mp (Lp.memLp (HSeq n - HStar))).norm.congr (by
            filter_upwards [Lp.coeFn_sub (HSeq n) HStar] with y hy
            rw [hy, Pi.sub_apply, Real.norm_eq_abs])
        have hint_rhs : Integrable
            (fun y ↦ (M + 1) * |HSeq n y - HStar y| +
              (1 / C) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))
            (volume.restrict (Ioo 0 lam)) :=
          (hint_abs.const_mul (M + 1)).add (hW_int.const_mul (1 / C))
        have hmono :
            (∫ y in Ioo 0 lam, ((TauCeti.W1p.gradient (hSeq n) - gStar) y) ^ 2) ≤
            ∫ y in Ioo 0 lam, ((M + 1) * |HSeq n y - HStar y| +
              (1 / C) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)) := by
          refine integral_mono_ae (hint_lhs.congr (by
            filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) gStar] with y hy
            rw [hy, Pi.sub_apply])) hint_rhs ?_
          filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) gStar,
            hpos, h01, hH_ae n, hgStar_ae] with y hy_sub hy_pos hy_01 hy_H hy_g
          rw [hy_sub, Pi.sub_apply, hy_g]
          have hstep := sq_sub_le_abs_sub_add_inverseStoredEnergy hW hC hM hgrowth_ineq
            hy_pos.le hy_01
          rw [← hy_H]
          exact hstep
        refine hmono.trans ?_
        rw [integral_add (hint_abs.const_mul (M + 1)) (hW_int.const_mul (1 / C)),
          integral_const_mul, integral_const_mul]
        have hL1_eq : (∫ y in Ioo 0 lam, |HSeq n y - HStar y|) = ‖HSeq n - HStar‖ := by
          rw [L1.norm_eq_integral_norm]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (HSeq n) HStar] with y hy
          rw [hy, Pi.sub_apply, Real.norm_eq_abs]
        rw [hL1_eq]
        have hW_term : (1 / C) *
            (∫ y in Ioo 0 lam, inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y)) ≤
            (eps n / C) * K := by
          calc
            (1 / C) * (∫ y in Ioo 0 lam, inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y))
                ≤ (1 / C) * (eps n * K) := mul_le_mul_of_nonneg_left hW_int_le (by positivity)
            _ = (eps n / C) * K := by ring
        linarith
      · exact absurd hn_copy (not_le_of_gt (EReal.coe_lt_top K))
    have hrhs_lim : Tendsto (fun n ↦ (M + 1) * ‖HSeq n - HStar‖ + (eps n / C) * K)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖HSeq n - HStar‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hH_lim
      have h2 : Tendsto (fun n ↦ (M + 1) * ‖HSeq n - HStar‖) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul h1
      have h3 : Tendsto (fun n ↦ (eps n / C) * K) atTop (𝓝 0) := by
        simpa using (heps_lim.div_const C).mul tendsto_const_nhds
      simpa using h2.add h3
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hbound hrhs_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖TauCeti.W1p.gradient (hSeq n) - gStar‖ ^ 2))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  refine hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

lemma integral_sq_ge_sq_integral_div {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  set α : ℝ := ∫ t in a..b, g t
  have hnonneg : 0 ≤ ∫ t in a..b, ((b - a) * g t - α) ^ 2 := by
    refine intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg _
  have hexp : (fun t ↦ ((b - a) * g t - α) ^ 2) =
      fun t ↦ (b - a) ^ 2 * g t ^ 2 - (2 * α * (b - a)) * g t + α ^ 2 := by
    ext t; ring
  have hint1 : IntervalIntegrable (fun t ↦ (b - a) ^ 2 * g t ^ 2) volume a b :=
    hg2.const_mul ((b - a) ^ 2)
  have hint2 : IntervalIntegrable (fun t ↦ (2 * α * (b - a)) * g t) volume a b :=
    hg.const_mul (2 * α * (b - a))
  have hint3 : IntervalIntegrable (fun _ : ℝ ↦ α ^ 2) volume a b :=
    intervalIntegrable_const
  rw [hexp, intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfactor :
      0 ≤ (b - a) * ((b - a) * (∫ t in a..b, g t ^ 2) - α ^ 2) := by
    have heq : (b - a) ^ 2 * (∫ t in a..b, g t ^ 2) - 2 * α * (b - a) * α + (b - a) * α ^ 2 =
        (b - a) * ((b - a) * (∫ t in a..b, g t ^ 2) - α ^ 2) := by ring
    linarith
  have hsub_nonneg : 0 ≤ (b - a) * (∫ t in a..b, g t ^ 2) - α ^ 2 :=
    nonneg_of_mul_nonneg_right hfactor hba
  linarith

lemma h1_tendsto_of_l2_gradient_tendsto {lam : ℝ} (hlam0 : 0 < lam)
    {hSeq : ℕ → H1Interval lam}
    (hbc0 : ∀ n, TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0)
    {gStar : Lp ℝ 2 (volume.restrict (Ioo 0 lam))}
    (hg_lim : Tendsto (fun n ↦ TauCeti.W1p.gradient (hSeq n)) atTop (𝓝 gStar)) :
    ∃ hStar : H1Interval lam,
      Tendsto hSeq atTop (𝓝 hStar) ∧ TauCeti.W1p.gradient hStar = gStar := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp [Real.volume_Ioo]⟩
  have hdiff_le : ∀ n m, ‖hSeq n - hSeq m‖ ≤
      (lam + 1) * ‖TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient (hSeq m)‖ := by
    intro n m
    let d : H1Interval lam := hSeq n - hSeq m
    have hd0 : TauCeti.W1p.intervalRepresentativeL hlam0 d ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 := by
      simp [d, map_sub, hbc0 n, hbc0 m]
    have hg_sq_int : Integrable (fun t ↦ (TauCeti.W1p.gradient d t) ^ 2)
        (volume.restrict (Ioo 0 lam)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.gradient d)).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
    have hpt_sq : ∀ (y : ℝ) (hy : y ∈ Ioo 0 lam),
        (TauCeti.W1p.intervalRepresentativeL hlam0 d ⟨y, Ioo_subset_Icc_self hy⟩) ^ 2 ≤
          lam * ‖TauCeti.W1p.gradient d‖ ^ 2 := by
      intro y hy
      have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam0 d
        ⟨0, ⟨le_rfl, hlam0.le⟩⟩ ⟨y, Ioo_subset_Icc_self hy⟩
      rw [hd0, sub_zero] at hftc
      have hint_g : IntervalIntegrable (TauCeti.W1p.gradient d) volume 0 y := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le]
        have hm1 : MemLp (TauCeti.W1p.gradient d) 1 (volume.restrict (Ioo 0 lam)) :=
          (Lp.memLp (TauCeti.W1p.gradient d)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        exact IntegrableOn.mono_set (memLp_one_iff_integrable.mp hm1)
          (Ioo_subset_Ioo le_rfl hy.2.le)
      have hint_g2 : IntervalIntegrable (fun t ↦ (TauCeti.W1p.gradient d t) ^ 2) volume 0 y := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le]
        exact IntegrableOn.mono_set hg_sq_int (Ioo_subset_Ioo le_rfl hy.2.le)
      have hcs := integral_sq_ge_sq_integral_div hy.1 hint_g hint_g2
      rw [hftc, sub_zero] at hcs
      have hsub_int : (∫ t in (0 : ℝ)..y, (TauCeti.W1p.gradient d t) ^ 2) ≤
          ‖TauCeti.W1p.gradient d‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hy.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          lp_two_norm_sq_eq_integral]
        exact setIntegral_mono_set hg_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ hx ↦ Ioo_subset_Ioo le_rfl hy.2.le hx)
      calc
        (TauCeti.W1p.intervalRepresentativeL hlam0 d ⟨y, Ioo_subset_Icc_self hy⟩) ^ 2
            ≤ y * ∫ t in (0 : ℝ)..y, (TauCeti.W1p.gradient d t) ^ 2 := hcs
        _ ≤ y * ‖TauCeti.W1p.gradient d‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsub_int hy.1.le
        _ ≤ lam * ‖TauCeti.W1p.gradient d‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hy.2.le (sq_nonneg _)
    have hval_sq : ‖TauCeti.W1p.value d‖ ^ 2 ≤ (lam * ‖TauCeti.W1p.gradient d‖) ^ 2 := by
      rw [lp_two_norm_sq_eq_integral]
      have hv_int : Integrable (fun y ↦ (TauCeti.W1p.value d y) ^ 2)
          (volume.restrict (Ioo 0 lam)) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (TauCeti.W1p.value d)).integrable_norm_rpow
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
      have hmono : (∫ y in Ioo 0 lam, (TauCeti.W1p.value d y) ^ 2) ≤
          ∫ _ in Ioo 0 lam, (lam * ‖TauCeti.W1p.gradient d‖ ^ 2) := by
        refine integral_mono_ae hv_int
          (integrableOn_const (hs := by simp [Real.volume_Ioo])) ?_
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam0 d,
          ae_restrict_mem measurableSet_Ioo] with y hyv hyI
        rw [hyv, projIcc_of_mem hlam0.le (Ioo_subset_Icc_self hyI)]
        exact hpt_sq y hyI
      refine hmono.trans_eq ?_
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hlam0.le, smul_eq_mul]
      ring
    have hval_le : ‖TauCeti.W1p.value d‖ ≤ lam * ‖TauCeti.W1p.gradient d‖ :=
      abs_le_of_sq_le_sq' hval_sq (mul_nonneg hlam0.le (norm_nonneg _)) |>.2
    have hsum := TauCeti.W1p.norm_le_norm_value_add_norm_gradient d
    have hg_eq : TauCeti.W1p.gradient d =
        TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient (hSeq m) := by
      simpa only [← TauCeti.W1p.gradientL_apply] using
        map_sub TauCeti.W1p.gradientL (hSeq n) (hSeq m)
    rw [hg_eq] at hval_le hsum
    linarith
  have hcauchy_g : CauchySeq (fun n ↦ TauCeti.W1p.gradient (hSeq n)) := hg_lim.cauchySeq
  have hcauchy_h : CauchySeq hSeq := by
    rw [Metric.cauchySeq_iff] at hcauchy_g ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_g (ε / (lam + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖hSeq n - hSeq m‖ ≤
          (lam + 1) * ‖TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient (hSeq m)‖ :=
        hdiff_le n m
      _ < (lam + 1) * (ε / (lam + 1)) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN n hn m hm) (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith : lam + 1 ≠ 0)
  obtain ⟨hStar, hh_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_h
  have hg_star_lim : Tendsto (fun n ↦ TauCeti.W1p.gradient (hSeq n)) atTop
      (𝓝 (TauCeti.W1p.gradient hStar)) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL.continuous.tendsto hStar).comp hh_lim
  exact ⟨hStar, hh_lim, tendsto_nhds_unique hg_star_lim hg_lim⟩

lemma tendsto_foundation_coupling {mu lam : ℝ} (hlam0 : 0 < lam)
    {h : H1Interval lam} {hSeq : ℕ → H1Interval lam}
    (hh_lim : Tendsto hSeq atTop (𝓝 h)) :
    Tendsto
      (fun n ↦ (mu / 2) * ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient (hSeq n) y * (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2)
      atTop
      (𝓝 ((mu / 2) * ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2)) := by
  let rep : H1Interval lam → ℝ → ℝ := fun u y ↦
    TauCeti.W1p.intervalRepresentativeL hlam0 u (projIcc 0 lam hlam0.le y)
  have hrep_ae : ∀ u : H1Interval lam,
      (fun y ↦ TauCeti.W1p.gradient u y * (y - lam * TauCeti.W1p.value u y) ^ 2)
        =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ TauCeti.W1p.gradient u y * (y - lam * rep u y) ^ 2 := by
    intro u
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam0 u,
      ae_restrict_mem measurableSet_Ioo] with y hyv _
    rw [hyv]
  have hrep_diff : ∀ n y, |rep (hSeq n) y - rep h y| ≤
      TauCeti.sobolevIntervalConst lam * ‖hSeq n - h‖ := by
    intro n y
    have hsub := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hlam0 (hSeq n - h)
      (projIcc 0 lam hlam0.le y)
    simpa [rep, map_sub, sub_zero] using hsub
  have hrep_h_bnd : ∀ y, |rep h y| ≤ TauCeti.sobolevIntervalConst lam * ‖h‖ := fun y ↦ by
    simpa [rep, sub_zero] using
      TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hlam0 h
        (projIcc 0 lam hlam0.le y)
  set C_sob := TauCeti.sobolevIntervalConst lam
  have hC_sob : 0 ≤ C_sob := TauCeti.sobolevIntervalConst_nonneg lam
  set B₀ := C_sob * ‖h‖
  have hB₀ : 0 ≤ B₀ := mul_nonneg hC_sob (norm_nonneg h)
  set B₁ := (lam + lam * B₀) ^ 2
  have hB₁_pt : ∀ y ∈ Ioo 0 lam, (y - lam * rep h y) ^ 2 ≤ B₁ := by
    intro y hy
    have hmul : lam * |rep h y| ≤ lam * B₀ := mul_le_mul_of_nonneg_left (hrep_h_bnd y) hlam0.le
    have habs : |y - lam * rep h y| ≤ lam + lam * B₀ := by
      calc
        |y - lam * rep h y| ≤ |y| + |lam * rep h y| := abs_sub _ _
        _ = y + lam * |rep h y| := by
              rw [abs_of_pos hy.1, abs_mul, abs_of_pos hlam0]
        _ ≤ lam + lam * B₀ := by linarith [hy.2, hmul]
    calc
      (y - lam * rep h y) ^ 2 = |y - lam * rep h y| ^ 2 := (sq_abs _).symm
      _ ≤ B₁ := pow_le_pow_left₀ (abs_nonneg _) habs 2
  let δ : ℕ → ℝ := fun n ↦ C_sob * ‖hSeq n - h‖
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hh_lim)
  let η : ℕ → ℝ := fun n ↦ (lam * δ n) * (2 * lam + 2 * lam * B₀ + lam * δ n)
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ lam * δ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hδ_lim
    have h2 : Tendsto (fun n ↦ 2 * lam + 2 * lam * B₀ + lam * δ n) atTop
        (𝓝 (2 * lam + 2 * lam * B₀ + 0)) := tendsto_const_nhds.add h1
    simpa [η] using h1.mul h2
  have hsq_diff : ∀ n, ∀ y ∈ Ioo 0 lam,
      |(y - lam * rep (hSeq n) y) ^ 2 - (y - lam * rep h y) ^ 2| ≤ η n := by
    intro n y hy
    have hfact : (y - lam * rep (hSeq n) y) ^ 2 - (y - lam * rep h y) ^ 2 =
        (lam * (rep h y - rep (hSeq n) y)) *
          ((y - lam * rep (hSeq n) y) + (y - lam * rep h y)) := by ring
    rw [hfact, abs_mul, abs_mul, abs_of_pos hlam0, abs_sub_comm (rep h y)]
    have ha : lam * |rep (hSeq n) y - rep h y| ≤ lam * δ n :=
      mul_le_mul_of_nonneg_left (hrep_diff n y) hlam0.le
    have hb : |(y - lam * rep (hSeq n) y) + (y - lam * rep h y)| ≤
        2 * lam + 2 * lam * B₀ + lam * δ n := by
      have hmul : lam * |rep h y| ≤ lam * B₀ := mul_le_mul_of_nonneg_left (hrep_h_bnd y) hlam0.le
      have h1 : |y - lam * rep h y| ≤ lam + lam * B₀ := by
        calc
          |y - lam * rep h y| ≤ |y| + |lam * rep h y| := abs_sub _ _
          _ = y + lam * |rep h y| := by rw [abs_of_pos hy.1, abs_mul, abs_of_pos hlam0]
          _ ≤ lam + lam * B₀ := by linarith [hy.2, hmul]
      have h2 : |y - lam * rep (hSeq n) y| ≤ lam + lam * B₀ + lam * δ n := by
        calc
          |y - lam * rep (hSeq n) y|
              = |(y - lam * rep h y) + lam * (rep h y - rep (hSeq n) y)| := by ring_nf
          _ ≤ |y - lam * rep h y| + |lam * (rep h y - rep (hSeq n) y)| := abs_add_le _ _
          _ = |y - lam * rep h y| + lam * |rep (hSeq n) y - rep h y| := by
                rw [abs_mul, abs_of_pos hlam0, abs_sub_comm (rep h y)]
          _ ≤ lam + lam * B₀ + lam * δ n := by linarith
      calc
        |(y - lam * rep (hSeq n) y) + (y - lam * rep h y)|
            ≤ |y - lam * rep (hSeq n) y| + |y - lam * rep h y| := abs_add_le _ _
        _ ≤ 2 * lam + 2 * lam * B₀ + lam * δ n := by linarith
    exact mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hlam0.le (mul_nonneg hC_sob (norm_nonneg _)))
  have hg_lim : Tendsto (fun n ↦ TauCeti.W1p.gradient (hSeq n)) atTop
      (𝓝 (TauCeti.W1p.gradient h)) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL.continuous.tendsto h).comp hh_lim
  let L1_diff : ℕ → ℝ := fun n ↦
    ∫ y in Ioo 0 lam, |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y|
  have hL1_diff_lim : Tendsto L1_diff atTop (𝓝 0) := by
    have hsq_le : ∀ n, (L1_diff n) ^ 2 ≤
        lam * ‖TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h‖ ^ 2 := by
      intro n
      have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp [Real.volume_Ioo]⟩
      have hm1 : IntervalIntegrable
          (fun y ↦ |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y|) volume 0 lam := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le]
        exact (memLp_one_iff_integrable.mp
          ((Lp.memLp (TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h)).mono_exponent
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm.congr (by
              filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) (TauCeti.W1p.gradient h)]
                with y hy
              rw [hy, Pi.sub_apply, Real.norm_eq_abs])
      have hm2 : IntervalIntegrable
          (fun y ↦ |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y| ^ 2)
          volume 0 lam := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le]
        exact (Lp.memLp (TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h))
            |>.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
            |>.congr (by
              filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) (TauCeti.W1p.gradient h)]
                with y hy
              rw [hy, Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two])
      have hcs := integral_sq_ge_sq_integral_div hlam0 hm1 hm2
      rw [sub_zero, intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcs
      have h2_eq : (∫ y in Ioo 0 lam,
          |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y| ^ 2) =
          ‖TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h‖ ^ 2 := by
        rw [lp_two_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) (TauCeti.W1p.gradient h)]
          with y hy
        rw [hy, Pi.sub_apply, sq_abs]
      rwa [h2_eq] at hcs
    have h_l2_sq : Tendsto
        (fun n ↦ lam * ‖TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hg_lim).pow 2
      simpa using tendsto_const_nhds.mul h0
    have h_l1_sq : Tendsto (fun n ↦ (L1_diff n) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le h_l2_sq
    have hsqrt : Tendsto (fun n ↦ Real.sqrt ((L1_diff n) ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h_l1_sq
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    refine hsqrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)
  have hint_tendsto : Tendsto
      (fun n ↦ ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient (hSeq n) y * (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2)
      atTop
      (𝓝 (∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp [Real.volume_Ioo]⟩
    have hg_int : ∀ u : H1Interval lam,
        Integrable (fun y ↦ |TauCeti.W1p.gradient u y|) (volume.restrict (Ioo 0 lam)) := fun u ↦
      (memLp_one_iff_integrable.mp ((Lp.memLp (TauCeti.W1p.gradient u)).mono_exponent
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm
    let L1_h : ℝ := ∫ y in Ioo 0 lam, |TauCeti.W1p.gradient h y|
    have hbound : ∀ n,
        ‖(∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient (hSeq n) y * (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2) -
          (∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2)‖ ≤
          (L1_h + L1_diff n) * η n + B₁ * L1_diff n := by
      intro n
      rw [Real.norm_eq_abs,
        intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (hrep_ae (hSeq n)), integral_congr_ae (hrep_ae h)]
      have hint_n : Integrable
          (fun y ↦ TauCeti.W1p.gradient (hSeq n) y * (y - lam * rep (hSeq n) y) ^ 2)
          (volume.restrict (Ioo 0 lam)) := by
        refine ((hg_int (hSeq n)).const_mul ((lam + lam * B₀ + lam * δ n) ^ 2)).mono' ?_ ?_
        · have hc : Continuous (fun y : ℝ ↦ (y - lam * rep (hSeq n) y) ^ 2) :=
            (continuous_id.sub (continuous_const.mul
              ((TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n)).continuous.comp
                continuous_projIcc))).pow 2
          exact (Lp.aestronglyMeasurable _).mul hc.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_sq]
          have hmul : lam * |rep h y| ≤ lam * B₀ :=
            mul_le_mul_of_nonneg_left (hrep_h_bnd y) hlam0.le
          have h1 : |y - lam * rep (hSeq n) y| ≤ lam + lam * B₀ + lam * δ n := by
            calc
              |y - lam * rep (hSeq n) y|
                  = |(y - lam * rep h y) + lam * (rep h y - rep (hSeq n) y)| := by ring_nf
              _ ≤ |y - lam * rep h y| + lam * |rep (hSeq n) y - rep h y| := by
                    simpa [abs_mul, abs_of_pos hlam0, abs_sub_comm (rep h y)] using
                      abs_add_le (y - lam * rep h y) (lam * (rep h y - rep (hSeq n) y))
              _ ≤ lam + lam * B₀ + lam * δ n := by
                    have h0 : |y - lam * rep h y| ≤ lam + lam * B₀ := by
                      calc
                        |y - lam * rep h y| ≤ |y| + |lam * rep h y| := abs_sub _ _
                        _ = y + lam * |rep h y| := by
                              rw [abs_of_pos hy.1, abs_mul, abs_of_pos hlam0]
                        _ ≤ lam + lam * B₀ := by linarith [hy.2, hmul]
                    linarith [mul_le_mul_of_nonneg_left (hrep_diff n y) hlam0.le]
          rw [mul_comm, ← sq_abs (y - lam * rep (hSeq n) y)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) h1 2) (abs_nonneg _)
      have hint_0 : Integrable
          (fun y ↦ TauCeti.W1p.gradient h y * (y - lam * rep h y) ^ 2)
          (volume.restrict (Ioo 0 lam)) := by
        refine ((hg_int h).const_mul B₁).mono' ?_ ?_
        · have hc : Continuous (fun y : ℝ ↦ (y - lam * rep h y) ^ 2) :=
            (continuous_id.sub (continuous_const.mul
              ((TauCeti.W1p.intervalRepresentativeL hlam0 h).continuous.comp
                continuous_projIcc))).pow 2
          exact (Lp.aestronglyMeasurable _).mul hc.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (y - lam * rep h y)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB₁_pt y hy) (abs_nonneg _)
      rw [← integral_sub hint_n hint_0]
      have hd_int : Integrable
          (fun y ↦ |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y|)
          (volume.restrict (Ioo 0 lam)) :=
        (memLp_one_iff_integrable.mp
          ((Lp.memLp (TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h)).mono_exponent
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm.congr (by
              filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) (TauCeti.W1p.gradient h)]
                with y hy
              rw [hy, Pi.sub_apply, Real.norm_eq_abs])
      have hdom : Integrable
          (fun y ↦ |TauCeti.W1p.gradient (hSeq n) y| * η n +
            B₁ * |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y|)
          (volume.restrict (Ioo 0 lam)) :=
        ((hg_int (hSeq n)).mul_const (η n)).add (hd_int.const_mul B₁)
      calc
        |∫ y in Ioo 0 lam,
            (TauCeti.W1p.gradient (hSeq n) y * (y - lam * rep (hSeq n) y) ^ 2 -
              TauCeti.W1p.gradient h y * (y - lam * rep h y) ^ 2)|
            ≤ ∫ y in Ioo 0 lam,
                |TauCeti.W1p.gradient (hSeq n) y * (y - lam * rep (hSeq n) y) ^ 2 -
                  TauCeti.W1p.gradient h y * (y - lam * rep h y) ^ 2| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ y in Ioo 0 lam,
              (|TauCeti.W1p.gradient (hSeq n) y| * η n +
                B₁ * |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y|) := by
              refine integral_mono_ae (hint_n.sub hint_0).norm hdom ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
              have hsplit :
                  TauCeti.W1p.gradient (hSeq n) y * (y - lam * rep (hSeq n) y) ^ 2 -
                    TauCeti.W1p.gradient h y * (y - lam * rep h y) ^ 2 =
                  TauCeti.W1p.gradient (hSeq n) y *
                    ((y - lam * rep (hSeq n) y) ^ 2 - (y - lam * rep h y) ^ 2) +
                  (TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y) *
                    (y - lam * rep h y) ^ 2 := by ring
              rw [hsplit]
              calc
                |TauCeti.W1p.gradient (hSeq n) y *
                    ((y - lam * rep (hSeq n) y) ^ 2 - (y - lam * rep h y) ^ 2) +
                  (TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y) *
                    (y - lam * rep h y) ^ 2|
                    ≤ |TauCeti.W1p.gradient (hSeq n) y *
                        ((y - lam * rep (hSeq n) y) ^ 2 - (y - lam * rep h y) ^ 2)| +
                      |(TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y) *
                        (y - lam * rep h y) ^ 2| := abs_add_le _ _
                _ = |TauCeti.W1p.gradient (hSeq n) y| *
                      |(y - lam * rep (hSeq n) y) ^ 2 - (y - lam * rep h y) ^ 2| +
                    |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y| *
                      (y - lam * rep h y) ^ 2 := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (y - lam * rep h y))]
                _ ≤ |TauCeti.W1p.gradient (hSeq n) y| * η n +
                      B₁ * |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y| := by
                    have h1 := mul_le_mul_of_nonneg_left (hsq_diff n y hy)
                      (abs_nonneg (TauCeti.W1p.gradient (hSeq n) y))
                    have h2 := mul_le_mul_of_nonneg_right (hB₁_pt y hy)
                      (abs_nonneg (TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y))
                    have hcomm :
                        |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y| * B₁ =
                        B₁ * |TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y| :=
                      mul_comm _ _
                    linarith
        _ = (∫ y in Ioo 0 lam, |TauCeti.W1p.gradient (hSeq n) y|) * η n +
              B₁ * L1_diff n := by
              rw [integral_add ((hg_int (hSeq n)).mul_const (η n)) (hd_int.const_mul B₁),
                integral_mul_const, integral_const_mul]
        _ ≤ (L1_h + L1_diff n) * η n + B₁ * L1_diff n := by
              have htri : (∫ y in Ioo 0 lam, |TauCeti.W1p.gradient (hSeq n) y|) ≤
                  L1_h + L1_diff n := by
                rw [← integral_add (hg_int h) hd_int]
                refine integral_mono (hg_int (hSeq n)) ((hg_int h).add hd_int) fun y ↦ ?_
                have := abs_add_le (TauCeti.W1p.gradient h y)
                  (TauCeti.W1p.gradient (hSeq n) y - TauCeti.W1p.gradient h y)
                simpa [add_sub_cancel] using this
              have hη_nonneg : 0 ≤ η n :=
                mul_nonneg (mul_nonneg hlam0.le (mul_nonneg hC_sob (norm_nonneg _)))
                  (by positivity)
              exact add_le_add (mul_le_mul_of_nonneg_right htri hη_nonneg) le_rfl
    have hrhs_lim : Tendsto (fun n ↦ (L1_h + L1_diff n) * η n + B₁ * L1_diff n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (L1_h + L1_diff n) * η n) atTop (𝓝 ((L1_h + 0) * 0)) :=
        (tendsto_const_nhds.add hL1_diff_lim).mul hη_lim
      have h2 : Tendsto (fun n ↦ B₁ * L1_diff n) atTop (𝓝 (B₁ * 0)) :=
        tendsto_const_nhds.mul hL1_diff_lim
      simpa using h1.add h2
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
  simpa using tendsto_const_nhds.mul hint_tendsto

lemma continuous_eval_Icc {a b : ℝ} (x : Icc a b) :
    Continuous (fun f : C(Icc a b, ℝ) ↦ f x) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  simpa [Real.dist_eq, dist_eq_norm] using (f - g).norm_coe_le_norm x

/-! ### Proposition 3: Compactness and $\Gamma$-Convergence in `H¹(0, λ)` (`\label{prop3}`) -/

/-- **Proposition 3 (`\label{prop3}`, compactness)**: For `λ ≥ 1` and `μ > 0`, under the
quadratic large-`H` growth condition `\label{eq8}`, any sequence `{h_n}` in `H²(0, λ)` with
uniformly bounded `V_{ε_n}[h_n]` (`ε_n → 0⁺`) admits a strongly convergent subsequence in
`H¹(0, λ)`, and every subsequential limit point `h_* ∈ H¹(0, λ)` belongs to `PC¹(0, λ)` with
`h_*' ∈ {0, 1}` a.e. on `(0, λ)` and boundary conditions `h_*(0) = 0, h_*(λ) = 1`. -/
theorem proposition_3_compactness {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 1 ≤ lam)
    {eps : ℕ → ℝ} (heps_pos : ∀ n, 0 < eps n) (heps_lim : Tendsto eps atTop (𝓝 0))
    {wSeq : ℕ → H2Interval lam} {K : ℝ}
    (hbdd : ∀ n,
      rescaledFoundationEnergy W (eps n) mu lam (lt_of_lt_of_le zero_lt_one hlam)
        (TauCeti.Wkp.firstOrder 1 (wSeq n)) ≤ (K : EReal)) :
    (∃ (φ : ℕ → ℕ) (hStar : H1Interval lam),
        StrictMono φ ∧
        Tendsto (fun k ↦ TauCeti.Wkp.firstOrder 1 (wSeq (φ k))) atTop (𝓝 hStar)) ∧
      (∀ (φ : ℕ → ℕ) (hStar : H1Interval lam),
        StrictMono φ →
        Tendsto (fun k ↦ TauCeti.Wkp.firstOrder 1 (wSeq (φ k))) atTop (𝓝 hStar) →
          let hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
          IsPiecewiseAffineOnInterval lam hStar ∧
          (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
            TauCeti.W1p.gradient hStar y = 0 ∨ TauCeti.W1p.gradient hStar y = 1) ∧
          TauCeti.W1p.intervalRepresentativeL hlam0 hStar ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 ∧
          TauCeti.W1p.intervalRepresentativeL hlam0 hStar ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hK : 0 ≤ K := by
    have h0 := hbdd 0
    rw [rescaledFoundationEnergy_def] at h0
    split_ifs at h0
    · exact EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans h0)
    · exact absurd h0 (not_le_of_gt (EReal.coe_lt_top K))
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp [Real.volume_Ioo]⟩
  let hSeq : ℕ → H1Interval lam := fun n ↦ TauCeti.Wkp.firstOrder 1 (wSeq n)
  have hbc_all : ∀ n,
      TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1 := by
    intro n
    have hn := hbdd n
    rw [rescaledFoundationEnergy_def] at hn
    split_ifs at hn with hex
    · exact ⟨hex.2.choose_spec.2.2.1, hex.2.choose_spec.2.2.2⟩
    · exact absurd hn (not_le_of_gt (EReal.coe_lt_top K))
  have hmem1 : ∀ n, MemLp (TauCeti.W1p.gradient (hSeq n)) 1 (volume.restrict (Ioo 0 lam)) := fun n ↦
    (Lp.memLp (TauCeti.W1p.gradient (hSeq n))).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let HSeq : ℕ → L1Interval lam := fun n ↦ (hmem1 n).toLp (TauCeti.W1p.gradient (hSeq n))
  have hH_ae : ∀ n,
      (TauCeti.W1p.gradient (hSeq n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HSeq n := fun n ↦
    (MemLp.coeFn_toLp (hmem1 n)).symm
  have hH_bdd : ∀ n, rescaledFreeBarEnergy W (eps n) lam (HSeq n) ≤ (K : EReal) := fun n ↦
    (rescaledFreeBarEnergy_le_rescaledFoundationEnergy hW hmu hlam0 (hSeq n) (HSeq n)
      (hH_ae n)).trans (hbdd n)
  obtain ⟨⟨φ₀, H₀, hφ₀, hH₀_lim⟩, hprop2_lim⟩ :=
    proposition_2_compactness hW hgrowth hlam heps_pos heps_lim hH_bdd
  obtain ⟨hH₀_PC, hH₀_01, _⟩ := hprop2_lim φ₀ H₀ hφ₀ hH₀_lim
  obtain ⟨g₀, _, hg₀_lim⟩ := l2_gradient_tendsto_of_l1_and_energy hW hgrowth hmu hlam0
    (fun k ↦ heps_pos (φ₀ k)) (heps_lim.comp hφ₀.tendsto_atTop) hK
    (fun k ↦ hbdd (φ₀ k)) (fun k ↦ hH_ae (φ₀ k)) hH₀_lim hH₀_01
  obtain ⟨h₀, hh₀_lim, _⟩ := h1_tendsto_of_l2_gradient_tendsto hlam0
    (fun k ↦ (hbc_all (φ₀ k)).1) hg₀_lim
  refine ⟨⟨φ₀, h₀, hφ₀, hh₀_lim⟩, fun φ hStar hφ hh_lim ↦ ?_⟩
  have hStar_mem1 : MemLp (TauCeti.W1p.gradient hStar) 1 (volume.restrict (Ioo 0 lam)) :=
    (Lp.memLp (TauCeti.W1p.gradient hStar)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let HStar : L1Interval lam := hStar_mem1.toLp (TauCeti.W1p.gradient hStar)
  have hH_sub_lim : Tendsto (fun k ↦ HSeq (φ k)) atTop (𝓝 HStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg_sub_lim : Tendsto (fun k ↦ TauCeti.W1p.gradient (hSeq (φ k))) atTop
        (𝓝 (TauCeti.W1p.gradient hStar)) := by
      simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        (TauCeti.W1p.gradientL.continuous.tendsto hStar).comp hh_lim
    have hbound : ∀ k, ‖HSeq (φ k) - HStar‖ ≤
        Real.sqrt lam * ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖ := by
      intro k
      have hint1 : IntervalIntegrable
          (fun y ↦ |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient hStar y|)
          volume 0 lam := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le]
        exact (memLp_one_iff_integrable.mp
          ((Lp.memLp (TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar)).mono_exponent
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm.congr (by
              filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq (φ k)))
                (TauCeti.W1p.gradient hStar)] with y hy
              rw [hy, Pi.sub_apply, Real.norm_eq_abs])
      have hint2 : IntervalIntegrable
          (fun y ↦ |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient hStar y| ^ 2)
          volume 0 lam := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le]
        have hint2' : Integrable
            (fun y ↦ |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient hStar y| ^ 2)
            (volume.restrict (Ioo 0 lam)) := by
          refine ((Lp.memLp (TauCeti.W1p.gradient (hSeq (φ k)) -
            TauCeti.W1p.gradient hStar)).integrable_norm_rpow
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top).congr ?_
          filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq (φ k)))
            (TauCeti.W1p.gradient hStar)] with y hy
          rw [hy, Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two]
        exact hint2'
      have hcs := integral_sq_ge_sq_integral_div hlam0 hint1 hint2
      rw [sub_zero, intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcs
      have hl1_eq : (∫ y in Ioo 0 lam,
          |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient hStar y|) =
          ‖HSeq (φ k) - HStar‖ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (HSeq (φ k)) HStar, MemLp.coeFn_toLp (hmem1 (φ k)),
          MemLp.coeFn_toLp hStar_mem1] with y hy_sub hy1 hy2
        rw [hy_sub, Pi.sub_apply, Real.norm_eq_abs, hy1, hy2]
      have hl2_eq : (∫ y in Ioo 0 lam,
          |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient hStar y| ^ 2) =
          ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖ ^ 2 := by
        rw [lp_two_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq (φ k)))
          (TauCeti.W1p.gradient hStar)] with y hy
        rw [hy, Pi.sub_apply, sq_abs]
      rw [hl1_eq, hl2_eq] at hcs
      have hcs' : ‖HSeq (φ k) - HStar‖ ^ 2 ≤
          (Real.sqrt lam *
            ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖) ^ 2 := by
        calc
          ‖HSeq (φ k) - HStar‖ ^ 2 ≤
              lam * ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖ ^ 2 := hcs
          _ = (Real.sqrt lam) ^ 2 *
              ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖ ^ 2 := by
                rw [Real.sq_sqrt hlam0.le]
          _ = (Real.sqrt lam *
              ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hcs' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
    have hrhs_lim : Tendsto
        (fun k ↦ Real.sqrt lam * ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient hStar‖)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hg_sub_lim)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
  obtain ⟨hStar_PC, hStar_01, _⟩ := hprop2_lim φ HStar hφ hH_sub_lim
  have hae_HStar : (HStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      TauCeti.W1p.gradient hStar :=
    MemLp.coeFn_toLp hStar_mem1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isPiecewiseConstantOnInterval_congr_ae hae_HStar).mp hStar_PC
  · filter_upwards [hae_HStar, hStar_01] with y hy1 hy2
    rwa [← hy1]
  · have hlim0 : Tendsto
        (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k)) ⟨0, ⟨le_rfl, hlam0.le⟩⟩)
        atTop (𝓝 (TauCeti.W1p.intervalRepresentativeL hlam0 hStar ⟨0, ⟨le_rfl, hlam0.le⟩⟩)) :=
      ((continuous_eval_Icc ⟨0, ⟨le_rfl, hlam0.le⟩⟩).comp
        (TauCeti.W1p.intervalRepresentativeL hlam0).continuous).tendsto hStar |>.comp hh_lim
    have hconst0 : Tendsto
        (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k)) ⟨0, ⟨le_rfl, hlam0.le⟩⟩)
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hbc_all (φ k)).1.symm
    exact tendsto_nhds_unique hlim0 hconst0
  · have hlim1 : Tendsto
        (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k)) ⟨lam, ⟨hlam0.le, le_rfl⟩⟩)
        atTop (𝓝 (TauCeti.W1p.intervalRepresentativeL hlam0 hStar ⟨lam, ⟨hlam0.le, le_rfl⟩⟩)) :=
      ((continuous_eval_Icc ⟨lam, ⟨hlam0.le, le_rfl⟩⟩).comp
        (TauCeti.W1p.intervalRepresentativeL hlam0).continuous).tendsto hStar |>.comp hh_lim
    have hconst1 : Tendsto
        (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k)) ⟨lam, ⟨hlam0.le, le_rfl⟩⟩)
        atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦ (hbc_all (φ k)).2.symm
    exact tendsto_nhds_unique hlim1 hconst1

end Papers.arxiv_2403_00838
