module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.DerivativePerturbations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equicontinuity of Radial Derivatives Along the Iteration (`Lemma 3.2`)

Completes the proof of `Lemma 3.2` (`\label{l3}`) by establishing uniform boundedness and uniform
equicontinuity on `[0, ∞) × [0, ∞)` of the radial derivatives
`{∂_r (linearizedIterSeq h₀ n)}`, inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `uniformContinuousOn_derivWithin_init`: uniform continuity of `∂_r h₀` on `[0, ∞)`.
- `equicontinuousOn_r_derivWithin_linearizedIterSeq`: uniform `r`-equicontinuity of `∂_r h_n` via
  the characteristic difference ODE `\eqref{psiU}` and `A₁..A₄` bounds.
- `equicontinuousOn_derivWithin_linearizedIterSeq`: joint uniform equicontinuity of `∂_r h_n` on
  `[0, ∞) × [0, ∞)` via equiboundedness of `D_n ∂_r h_{n+1}`.
- `lemma_3_2`: complete formalization of Lemma `\ref{l3}` (`X`-boundedness, `Y`-convergence, and
  uniform boundedness and equicontinuity of `{h_n}` and `{∂_r h_n}`).

## Source correspondence

Formalizes lines 763–832 (`A₃` equicontinuity and `D_n ∂_r h_{n+1}` equiboundedness) and the full
statement of Lemma `\ref{l3}` (lines 661–667) in Section 3 of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`), under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Uniform continuity of initial radial derivative and weighted `A₃` equicontinuity -/

private lemma uniformContinuousOn_Ici_of_tendsto_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (htend : Tendsto f atTop (𝓝 0)) :
    UniformContinuousOn f (Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro η hη
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htend (η / 2) (half_pos hη)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hR_bd : ∀ r ≥ R, |f r| < η / 2 := fun r hr ↦ by
    simpa [Real.dist_0_eq_abs] using hR₀ r ((le_max_left R₀ 0).trans hr)
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hcont.mono (Icc_subset_Ici_self : Icc 0 (R + 1) ⊆ Ici 0))) η hη
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  by_cases hbx : x ≤ R + 1
  · by_cases hby : y ≤ R + 1
    · exact huc x ⟨hx, hbx⟩ y ⟨hy, hby⟩ (hxy.trans_le (min_le_left _ _))
    · have hy_gt : R + 1 < y := lt_of_not_ge hby
      have hlt1 : |x - y| < 1 := hxy.trans_le (min_le_right _ _)
      have hx_ge : R ≤ x := by linarith [(abs_lt.mp hlt1).1]
      exact (abs_sub _ _).trans_lt (by linarith [hR_bd x hx_ge, hR_bd y (by linarith)])
  · have hx_gt : R + 1 < x := lt_of_not_ge hbx
    have hlt1 : |x - y| < 1 := hxy.trans_le (min_le_right _ _)
    have hy_ge : R ≤ y := by linarith [(abs_lt.mp hlt1).2]
    exact (abs_sub _ _).trans_lt (by linarith [hR_bd x (by linarith), hR_bd y hy_ge])

/-- Uniform continuity of `r ↦ derivWithin h₀ (Ici 0) r` on `[0, ∞)` when `‖h₀‖_{X,1} ≤ d`. -/
theorem uniformContinuousOn_derivWithin_init {ε d : ℝ} (hε₀ : 0 < ε)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) :
    UniformContinuousOn (derivWithin h₀ (Ici 0)) (Ici 0) := by
  have hc : ContinuousOn (derivWithin h₀ (Ici 0)) (Ici 0) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hh₀).2
  have hd0 : 0 ≤ d := (initScaleNorm_nonneg ε h₀ zero_le_one).trans hd
  have hdec : ∀ r ≥ (0 : ℝ), |derivWithin h₀ (Ici 0) r| ≤ d * (1 + r) ^ (-(1 + ε)) := by
    intro r hr
    have hpt : initSlicePointwise ε h₀ 1 r ≤ d :=
      (le_csSup hbdd₀ ⟨r, hr, rfl⟩).trans hd
    rw [initSlicePointwise_def, div_one, one_mul] at hpt
    have h1r : 0 < 1 + r := by linarith
    have hp : (1 + r) ^ (1 + ε) * |derivWithin h₀ (Ici 0) r| ≤ d :=
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg h1r.le _) (abs_nonneg _))).trans hpt
    have hle : |derivWithin h₀ (Ici 0) r| ≤ d / (1 + r) ^ (1 + ε) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos h1r _)).mpr hp
    rwa [Real.rpow_neg h1r.le, ← div_eq_mul_inv]
  have htend_dom : Tendsto (fun r : ℝ ↦ d * (1 + r) ^ (-(1 + ε))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + ε)).comp
      (tendsto_const_nhds.add_atTop tendsto_id)).const_mul d
  have htend : Tendsto (derivWithin h₀ (Ici 0)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using htend_dom.neg)
      htend_dom ?_ ?_ <;> filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    · linarith [neg_abs_le (derivWithin h₀ (Ici 0) r), hdec r hr]
    · exact (le_abs_self _).trans (hdec r hr)
  exact uniformContinuousOn_Ici_of_tendsto_zero hc htend

private noncomputable def weightedSecondMetricDiff (ε : ℝ) (hn hn1 : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1 + u) ^ (2 * ε + 1) * metricQSecondDerivFormula hn u r *
    (radialAvg (hn1 u) r - radialAvg (hn u) r)

private lemma uniformEquicontinuous_weightedSecondMetricDiff {ε d x : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    ∀ η > 0, ∃ t > 0, ∀ n : ℕ, ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
      ∀ q ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), dist p q ≤ t →
        |weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
            (linearizedIterSeq h₀ (n + 1)) p.1 p.2 -
          weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
            (linearizedIterSeq h₀ (n + 1)) q.1 q.2| ≤ η := by
  intro η hη
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hgeom := yNorm_linearizedIterSeq_succ_sub_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hF := contractionFactor_mem_Ioo_of_mem_Ioo_xTilde hε₀ hε₁ hx
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  let M_q : ℝ := (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2
  let D₀ : ℝ := yNorm ε (linearizedIterSeq h₀ 1 - linearizedIterSeq h₀ 0)
  have hMq_nn : 0 ≤ M_q := by dsimp [M_q]; positivity
  have hD0_nn : 0 ≤ D₀ := yNorm_nonneg ε _
  have hpt_bd : ∀ n : ℕ, ∀ u ≥ 0, ∀ r ≥ 0,
      |weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
          (linearizedIterSeq h₀ (n + 1)) u r| ≤
        (M_q * D₀ / (1 - ε)) * contractionFactor ε x ^ n / (1 + u + r) ^ (1 + ε) := by
    intro n u hu r hr
    have hu1 : 0 < 1 + u := by linarith
    have hur : 0 < 1 + u + r := by linarith
    have hq2 : (1 + u) ^ (2 * ε + 1) *
        |metricQSecondDerivFormula (linearizedIterSeq h₀ n) u r| ≤ M_q / (1 + u + r) := by
      have hq_eq : metricQSecondDerivFormula (linearizedIterSeq h₀ n) u r =
          derivWithin (fun s ↦ derivWithin (metricQ (linearizedIterSeq h₀ n) u) (Ici 0) s)
            (Ici 0) r :=
        ((hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ (hX n).1 hu hr).derivWithin
          (uniqueDiffOn_Ici 0 r hr)).symm
      rw [hq_eq]
      have h1 := abs_secondDeriv_metricQ_le hε₀ hε₁ (hX n).1 hu hr
      rw [← diffConstC1_eq_estC1, ← diffConstC_eq_estC] at h1
      have hxsq : xNorm ε (linearizedIterSeq h₀ n) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ (xNorm_nonneg ε _) (hX n).2 2
      have h2 : |derivWithin (fun s ↦ derivWithin (metricQ (linearizedIterSeq h₀ n) u) (Ici 0) s)
            (Ici 0) r| ≤ M_q / ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) :=
        h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxsq (by positivity)) (by positivity))
      calc (1 + u) ^ (2 * ε + 1) *
            |derivWithin (fun s ↦ derivWithin (metricQ (linearizedIterSeq h₀ n) u) (Ici 0) s)
              (Ici 0) r|
          ≤ (1 + u) ^ (2 * ε + 1) * (M_q / ((1 + u) ^ (2 * ε + 1) * (1 + u + r))) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hu1.le _)
        _ = M_q / (1 + u + r) := by
            field_simp [(Real.rpow_pos_of_pos hu1 (2 * ε + 1)).ne']
    have havg : |radialAvg (linearizedIterSeq h₀ (n + 1) u) r -
        radialAvg (linearizedIterSeq h₀ n u) r| ≤
        D₀ * contractionFactor ε x ^ n / ((1 - ε) * (1 + u + r) ^ ε) := by
      have h1 := abs_radialAvg_sub_le_of_inSpaceY hε₀ hε₁ (hX (n + 1)).1.1.continuousOn
        (hX n).1.1.continuousOn (hgeom n).1 hu hr
      refine h1.trans (div_le_div_of_nonneg_right ((hgeom n).2.trans_eq (mul_comm _ _))
        (by positivity))
    have hpow : (1 + u + r) * (1 + u + r) ^ ε = (1 + u + r) ^ (1 + ε) := by
      rw [add_comm 1 ε, Real.rpow_add hur, Real.rpow_one, mul_comm]
    rw [weightedSecondMetricDiff, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu1 (2 * ε + 1))]
    refine (mul_le_mul hq2 havg (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← hpow]; field_simp [h1e.ne', hur.ne', (Real.rpow_pos_of_pos hur ε).ne']
  have htend_N :
      Tendsto (fun n ↦ (M_q * D₀ / (1 - ε)) * contractionFactor ε x ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hF.1.le
      (by linarith [hF.2])).const_mul (M_q * D₀ / (1 - ε))
  obtain ⟨N, hN⟩ := (htend_N.eventually (gt_mem_nhds (half_pos hη))).exists_forall_of_atTop
  have hsmall_n : ∀ n : ℕ, ∃ t_n > 0, ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
      ∀ q ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), dist p q ≤ t_n →
        |weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
            (linearizedIterSeq h₀ (n + 1)) p.1 p.2 -
          weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
            (linearizedIterSeq h₀ (n + 1)) q.1 q.2| ≤ η := by
    intro n
    let W := fun (p : ℝ × ℝ) ↦ weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
      (linearizedIterSeq h₀ (n + 1)) p.1 p.2
    have hW_c : ContinuousOn W (Ici 0 ×ˢ Ici 0) :=
      (((continuous_const.add continuous_fst).continuousOn.rpow_const
        fun p hp ↦ Or.inl (by dsimp; linarith [mem_Ici.mp hp.1])).mul
        (continuousOn_metricQSecondDerivFormula hε₀ hε₁ (hX n).1)).mul
        ((continuousOn_radialAvg_slice (hX (n + 1)).1).sub
          (continuousOn_radialAvg_slice (hX n).1))
    let C_n : ℝ := (M_q * D₀ / (1 - ε)) * contractionFactor ε x ^ n
    have hCn_nn : 0 ≤ C_n := mul_nonneg (by positivity) (pow_nonneg hF.1.le n)
    have hW_t : Tendsto (fun R : ℝ ↦ C_n / (1 + R) ^ (1 + ε)) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ (by simpa only [mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + ε)).comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul C_n)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      dsimp only [Function.comp_def, id_eq]
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv]
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hW_t (η / 2) (half_pos hη)
    let R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right R₀ 0
    have hW_far : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), R ≤ p.1 + p.2 → |W p| < η / 2 := by
      intro p hp hsum
      have hp1 : 0 ≤ 1 + p.1 + p.2 := by linarith [mem_Ici.mp hp.1, mem_Ici.mp hp.2]
      have hbd1 : |W p| ≤ C_n / (1 + R) ^ (1 + ε) :=
        (hpt_bd n p.1 hp.1 p.2 hp.2).trans (div_le_div_of_nonneg_left hCn_nn
          (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow (by linarith) (by linarith)
            (by linarith)))
      have hbd2 : C_n / (1 + R) ^ (1 + ε) < η / 2 := by
        have := hR₀ R (le_max_left R₀ 0)
        rw [Real.dist_0_eq_abs,
          abs_of_nonneg (div_nonneg hCn_nn (Real.rpow_nonneg (by linarith) _))] at this
        exact this
      exact hbd1.trans_lt hbd2
    obtain ⟨δ_n, hδn, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 (R + 1) ×ˢ Icc 0 (R + 1))
        ).uniformContinuousOn_of_continuous (hW_c.mono
          (Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self))) η hη
    refine ⟨min (δ_n / 2) (1 / 2), lt_min (half_pos hδn) (by norm_num), fun p hp q hq hpq ↦ ?_⟩
    have hlt_d : dist p q < δ_n := hpq.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδn))
    have hle_half : dist p q ≤ 1 / 2 := hpq.trans (min_le_right _ _)
    have hp1_d : |p.1 - q.1| ≤ 1 / 2 :=
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _ :
        |p.1 - q.1| ≤ dist p q).trans hle_half
    have hp2_d : |p.2 - q.2| ≤ 1 / 2 :=
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _ :
        |p.2 - q.2| ≤ dist p q).trans hle_half
    by_cases hp_in : p.1 ≤ R + 1 ∧ p.2 ≤ R + 1
    · by_cases hq_in : q.1 ≤ R + 1 ∧ q.2 ≤ R + 1
      · rw [← Real.dist_eq]
        exact (huc p ⟨⟨hp.1, hp_in.1⟩, ⟨hp.2, hp_in.2⟩⟩
          q ⟨⟨hq.1, hq_in.1⟩, ⟨hq.2, hq_in.2⟩⟩ hlt_d).le
      · have hq_gt : R + 1 < q.1 ∨ R + 1 < q.2 := by
          by_contra hcon; push Not at hcon; exact hq_in hcon
        have hq_sum : R ≤ q.1 + q.2 := by
          rcases hq_gt with h1 | h2 <;> linarith [mem_Ici.mp hq.1, mem_Ici.mp hq.2]
        have hp_sum : R ≤ p.1 + p.2 := by
          rcases hq_gt with h1 | h2
          · linarith [(abs_le.mp hp1_d).1, mem_Ici.mp hp.2]
          · linarith [(abs_le.mp hp2_d).1, mem_Ici.mp hp.1]
        exact ((abs_sub _ _).trans (add_le_add (hW_far p hp hp_sum).le
          (hW_far q hq hq_sum).le)).trans (by linarith)
    · have hp_gt : R + 1 < p.1 ∨ R + 1 < p.2 := by
        by_contra hcon; push Not at hcon; exact hp_in hcon
      have hp_sum : R ≤ p.1 + p.2 := by
        rcases hp_gt with h1 | h2 <;> linarith [mem_Ici.mp hp.1, mem_Ici.mp hp.2]
      have hq_sum : R ≤ q.1 + q.2 := by
        rcases hp_gt with h1 | h2
        · linarith [(abs_le.mp hp1_d).2, mem_Ici.mp hq.2]
        · linarith [(abs_le.mp hp2_d).2, mem_Ici.mp hq.1]
      exact ((abs_sub _ _).trans (add_le_add (hW_far p hp hp_sum).le
        (hW_far q hq hq_sum).le)).trans (by linarith)
  choose t_seq ht_pos ht_bd using hsmall_n
  let t : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one t_seq
  have ht_gt : 0 < t := (Finset.lt_inf'_iff _).mpr fun n _ ↦ ht_pos n
  refine ⟨t, ht_gt, fun n p hp q hq hpq ↦ ?_⟩
  by_cases hnN : N ≤ n
  · have hfn := hN n hnN
    have hp1 : 1 ≤ 1 + p.1 + p.2 := by linarith [mem_Ici.mp hp.1, mem_Ici.mp hp.2]
    have hq1 : 1 ≤ 1 + q.1 + q.2 := by linarith [mem_Ici.mp hq.1, mem_Ici.mp hq.2]
    have hbp : |weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
        (linearizedIterSeq h₀ (n + 1)) p.1 p.2| < η / 2 :=
      (hpt_bd n p.1 hp.1 p.2 hp.2).trans_lt <|
        (div_le_self (mul_nonneg (by positivity) (pow_nonneg hF.1.le n))
          (Real.one_le_rpow hp1 (by linarith))).trans_lt hfn
    have hbq : |weightedSecondMetricDiff ε (linearizedIterSeq h₀ n)
        (linearizedIterSeq h₀ (n + 1)) q.1 q.2| < η / 2 :=
      (hpt_bd n q.1 hq.1 q.2 hq.2).trans_lt <|
        (div_le_self (mul_nonneg (by positivity) (pow_nonneg hF.1.le n))
          (Real.one_le_rpow hq1 (by linarith))).trans_lt hfn
    exact ((abs_sub _ _).trans (add_le_add hbp.le hbq.le)).trans (by linarith)
  · have hlt : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact ht_bd n p hp q hq (hpq.trans (Finset.inf'_le _ hlt))

/-! ### Radial and joint equicontinuity of `{∂_r h_n}` and `Lemma 3.2` -/

/-- Uniform equicontinuity in `r` of `{∂_r (linearizedIterSeq h₀ n) (u, r)}` uniformly across all
`n : ℕ` and `u ≥ 0`. -/
theorem equicontinuousOn_r_derivWithin_linearizedIterSeq {ε d x : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    ∀ η > 0, ∃ s > 0, ∀ n : ℕ, ∀ u₁ ≥ 0, ∀ r₁ ≥ 0, ∀ r₂ ≥ 0, |r₂ - r₁| ≤ s →
      |derivWithin (linearizedIterSeq h₀ n u₁) (Ici 0) r₁ -
        derivWithin (linearizedIterSeq h₀ n u₁) (Ici 0) r₂| ≤ η := by
  intro η hη
  have hx0 : 0 ≤ x := hx.1.le
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hc9 := derivLipConstC9_nonneg hε₀ hε₁
  have hsep_pos : 0 < charSepConst ε x := by rw [charSepConst_def]; exact Real.exp_pos _
  have hsep_ge : 1 ≤ charSepConst ε x := one_le_charSepConst hε₀ hε₁ x
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hseq := isLinearizedSeq_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  obtain ⟨δ₀, hδ₀, huc₀⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_derivWithin_init hε₀ hh₀ hbdd₀ hd) η hη
  obtain ⟨t', ht', huc'⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_derivWithin_init hε₀ hh₀ hbdd₀ hd)
    (η / (3 * charSepConst ε x ^ 2)) (by positivity)
  let s₃ : ℝ := min (t' / (2 * charSepConst ε x)) (δ₀ / 2)
  have hs₃ : 0 < s₃ := lt_min (by positivity) (half_pos hδ₀)
  obtain ⟨t, ht, hucW⟩ := uniformEquicontinuous_weightedSecondMetricDiff hε₀ hε₁ hh₀ hbdd₀ hd hx
    hphi (4 * ε * η / (3 * charSepConst ε x ^ 2)) (by positivity)
  let s₁ : ℝ := t / charSepConst ε x
  have hs₁ : 0 < s₁ := div_pos ht hsep_pos
  let K_tot : ℝ := charSepConst ε x *
    ((2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2 +
      3 * diffConstC ε * diffConstC1 ε + 2 * Real.pi * diffConstC ε ^ 4 +
      derivLipConstC9 ε) * x ^ 3 + derivLipConstC9 ε * x ^ 5)
  have hKtot_nn : 0 ≤ K_tot := by dsimp [K_tot]; positivity
  let s₂ : ℝ := 2 * ε * η / (3 * charSepConst ε x ^ 2 * (K_tot + 1))
  have hs₂ : 0 < s₂ := by positivity
  refine ⟨min (min s₁ s₂) s₃, lt_min (lt_min hs₁ hs₂) hs₃, fun n u₁ hu₁ r₁ hr₁ r₂ hr₂ hdist ↦ ?_⟩
  cases n with
  | zero =>
    have hderiv_r (r : ℝ) (hr : 0 ≤ r) :
        derivWithin (linearizedIterSeq h₀ 0 u₁) (Ici 0) r = derivWithin h₀ (Ici 0) (u₁ + r) := by
      have hg : HasDerivWithinAt (fun r' : ℝ ↦ u₁ + r') 1 (Ici 0) r := by
        simpa using ((hasDerivAt_id r).const_add u₁).hasDerivWithinAt
      have hf : HasDerivWithinAt h₀ (derivWithin h₀ (Ici 0) (u₁ + r)) (Ici 0) (u₁ + r) :=
        (hh₀.differentiableOn one_ne_zero _ (add_nonneg hu₁ hr)).hasDerivWithinAt
      have heq : EqOn (linearizedIterSeq h₀ 0 u₁) (fun r' ↦ h₀ (u₁ + r')) (Ici 0) :=
        fun _ _ ↦ linearizedIterSeq_zero h₀ _ _
      rw [derivWithin_congr heq (heq hr)]
      exact ((hf.comp r hg fun _ hr' ↦ add_nonneg hu₁ hr').congr_deriv (mul_one _)).derivWithin
        (uniqueDiffOn_Ici 0 r hr)
    rw [hderiv_r r₁ hr₁, hderiv_r r₂ hr₂, ← Real.dist_eq]
    have hd_lt : dist (u₁ + r₁) (u₁ + r₂) < δ₀ := by
      rw [Real.dist_eq, show (u₁ + r₁) - (u₁ + r₂) = -(r₂ - r₁) from by ring, abs_neg]
      exact hdist.trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hδ₀)))
    exact (huc₀ (u₁ + r₁) (add_nonneg hu₁ hr₁) (u₁ + r₂) (add_nonneg hu₁ hr₂) hd_lt).le
  | succ n =>
    let hn := linearizedIterSeq h₀ n
    let hn1 := linearizedIterSeq h₀ (n + 1)
    have hexp_sq : ∀ u ∈ Icc 0 u₁,
        Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) ≤
          charSepConst ε x ^ 2 := fun u hu ↦ by
      have h1 := exp_integral_charCoeffP_le hε₀ hε₁ (hX n).1 (hX n).2 hu.1 hu.2 hr₁
      rw [← diffConstC1_eq_estC1, ← charSepConst_def] at h1
      have hsq : Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) =
          (Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, two_mul, Real.exp_add, sq]
      rw [hsq]; exact pow_le_pow_left₀ (Real.exp_pos _).le h1 2
    have h0_est : |(derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0) -
          derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₂ 0)) *
        Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
        η / 3 := by
      have hsep0 := abs_incomingChar_sub_r1_le hε₀ hε₁ (hX n).1 (hX n).2 le_rfl hu₁ hr₁ hr₂
      have hlt_t' : dist (incomingChar hn u₁ r₁ 0) (incomingChar hn u₁ r₂ 0) < t' := by
        rw [Real.dist_eq, abs_sub_comm]
        have hs_le : |r₂ - r₁| ≤ t' / (2 * charSepConst ε x) :=
          hdist.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (hsep0.trans (mul_le_mul_of_nonneg_left hs_le hsep_pos.le)).trans_lt <| by
          field_simp [hsep_pos.ne']; linarith
      have hdiff0 := (huc' (incomingChar hn u₁ r₁ 0)
        (incomingChar_nonneg hε₀ hε₁ (hX n).1 le_rfl hu₁ hr₁)
        (incomingChar hn u₁ r₂ 0)
        (incomingChar_nonneg hε₀ hε₁ (hX n).1 le_rfl hu₁ hr₂) hlt_t').le
      rw [Real.dist_eq] at hdiff0
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hdiff0 (hexp_sq 0 ⟨le_rfl, hu₁⟩) (Real.exp_pos _).le
        (by positivity)).trans_eq (by field_simp [hsep_pos.ne'])
    have hA124_bd : ∀ u ∈ Icc 0 u₁,
        |stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u| +
          |stepPerturbA4 hn u₁ r₁ r₂ u| ≤
        (2 * ε * η / (3 * charSepConst ε x ^ 2)) * (1 + u) ^ (-(2 * ε + 1)) := fun u hu ↦ by
      have ha1 := abs_stepPerturbA1_le hε₀ hε₁ (hX n).1 (hX (n + 1)).1 (hX n).2 (hX (n + 1)).2
        hu.1 hu.2 hr₁ hr₂
      have ha2 := abs_stepPerturbA2_le hε₀ hε₁ (hX n).1 (hX (n + 1)).1 (hX n).2 (hX (n + 1)).2
        hu.1 hu.2 hr₁ hr₂
      have ha4 := abs_stepPerturbA4_le hε₀ hε₁ (hX n).1 (hX n).2 hu.1 hu.2 hr₁ hr₂
      have hsum : |stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u| +
          |stepPerturbA4 hn u₁ r₁ r₂ u| ≤
          K_tot / (1 + u) ^ (2 * ε + 1) * |r₂ - r₁| := by
        refine ((add_le_add (abs_add_le _ _) le_rfl).trans (add_le_add (add_le_add ha1 ha2) ha4)
          ).trans_eq ?_
        dsimp [K_tot]; ring
      have hs2_le : |r₂ - r₁| ≤ s₂ := hdist.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hK_le : K_tot * |r₂ - r₁| ≤ 2 * ε * η / (3 * charSepConst ε x ^ 2) := by
        calc K_tot * |r₂ - r₁| ≤ (K_tot + 1) * s₂ := by gcongr; linarith
          _ = 2 * ε * η / (3 * charSepConst ε x ^ 2) := by
              dsimp [s₂]; field_simp [hsep_pos.ne', (by positivity : 0 < K_tot + 1).ne']
      refine hsum.trans ?_
      rw [Real.rpow_neg (by linarith [hu.1]), ← div_eq_mul_inv, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hK_le (Real.rpow_nonneg (by linarith [hu.1]) _)
    have hA3_bd : ∀ u ∈ Icc 0 u₁, |stepPerturbA3 hn hn1 u₁ r₁ r₂ u| ≤
        (2 * ε * η / (3 * charSepConst ε x ^ 2)) * (1 + u) ^ (-(2 * ε + 1)) := fun u hu ↦ by
      have hχ₁ := incomingChar_nonneg hε₀ hε₁ (hX n).1 hu.1 hu.2 hr₁
      have hχ₂ := incomingChar_nonneg hε₀ hε₁ (hX n).1 hu.1 hu.2 hr₂
      have hsep := abs_incomingChar_sub_r1_le hε₀ hε₁ (hX n).1 (hX n).2 hu.1 hu.2 hr₁ hr₂
      have hdist_p : dist (u, incomingChar hn u₁ r₁ u) (u, incomingChar hn u₁ r₂ u) ≤ t := by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq]
        rw [max_eq_right (abs_nonneg _), abs_sub_comm]
        exact (hsep.trans (mul_le_mul_of_nonneg_left (hdist.trans
          ((min_le_left _ _).trans (min_le_left _ _))) hsep_pos.le)).trans_eq
          (by dsimp [s₁]; field_simp [hsep_pos.ne'])
      have hw := hucW n (u, incomingChar hn u₁ r₁ u) ⟨hu.1, hχ₁⟩
        (u, incomingChar hn u₁ r₂ u) ⟨hu.1, hχ₂⟩ hdist_p
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hrew : stepPerturbA3 hn hn1 u₁ r₁ r₂ u =
          ((1 / 2) * (1 + u) ^ (-(2 * ε + 1))) *
            (weightedSecondMetricDiff ε hn hn1 u (incomingChar hn u₁ r₁ u) -
              weightedSecondMetricDiff ε hn hn1 u (incomingChar hn u₁ r₂ u)) := by
        simp only [stepPerturbA3_def, weightedSecondMetricDiff, Real.rpow_neg hu1.le]
        field_simp [(Real.rpow_pos_of_pos hu1 (2 * ε + 1)).ne']
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
    have hA_cont : ContinuousOn (fun u ↦
        (stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
          stepPerturbA3 hn hn1 u₁ r₁ r₂ u + stepPerturbA4 hn u₁ r₁ r₂ u) *
          Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) (Icc 0 u₁) :=
      (continuousOn_stepPerturbSum hε₀ hε₁ (hX n).1 (hX (n + 1)).1 hr₁ hr₂).mul
        (continuousOn_exp_integral_charCoeffP hε₀ hε₁ (hX n).1 (u₁ := u₁) hr₁ 2)
    let C_int : ℝ := 4 * ε * η / 3
    have hdom_c : ContinuousOn (fun u : ℝ ↦ C_int * (1 + u) ^ (-(2 * ε + 1))) (Icc 0 u₁) :=
      continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
    have hint_est : |∫ u in (0 : ℝ)..u₁,
        (stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
          stepPerturbA3 hn hn1 u₁ r₁ r₂ u + stepPerturbA4 hn u₁ r₁ r₂ u) *
          Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
        2 * η / 3 := by
      have hmono := (intervalIntegral.abs_integral_le_integral_abs hu₁).trans <|
        intervalIntegral.integral_mono_on hu₁ (hA_cont.abs.intervalIntegrable_of_Icc hu₁)
          (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu₁) fun u (hu : u ∈ Icc 0 u₁) ↦ by
          have hu1 : 0 < 1 + u := by linarith [hu.1]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsum_le : |stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
              stepPerturbA3 hn hn1 u₁ r₁ r₂ u + stepPerturbA4 hn u₁ r₁ r₂ u| ≤
              (4 * ε * η / (3 * charSepConst ε x ^ 2)) * (1 + u) ^ (-(2 * ε + 1)) := by
            have h1 := abs_add_le
              (stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
                stepPerturbA3 hn hn1 u₁ r₁ r₂ u) (stepPerturbA4 hn u₁ r₁ r₂ u)
            have h2 := abs_add_le
              (stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u)
              (stepPerturbA3 hn hn1 u₁ r₁ r₂ u)
            have h3 := add_le_add (hA124_bd u hu) (hA3_bd u hu)
            linarith [show (2 * ε * η / (3 * charSepConst ε x ^ 2)) * (1 + u) ^ (-(2 * ε + 1)) +
              (2 * ε * η / (3 * charSepConst ε x ^ 2)) * (1 + u) ^ (-(2 * ε + 1)) =
              (4 * ε * η / (3 * charSepConst ε x ^ 2)) * (1 + u) ^ (-(2 * ε + 1)) from by ring]
          have hpos : 0 ≤ (4 * ε * η / (3 * charSepConst ε x ^ 2)) *
              (1 + u) ^ (-(2 * ε + 1)) :=
            mul_nonneg (div_nonneg (by positivity)
              (mul_pos (by norm_num) (sq_pos_of_pos hsep_pos)).le)
              (Real.rpow_nonneg hu1.le _)
          refine (mul_le_mul hsum_le (hexp_sq u hu) (Real.exp_pos _).le hpos).trans_eq ?_
          dsimp [C_int]; field_simp [hsep_pos.ne']
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left
        (integral_one_add_rpow_neg_two_eps_sub_one_le hε₀ le_rfl hu₁) (by positivity)).trans_eq
          (by dsimp [C_int]; field_simp [hε₀.ne']; ring))
    rw [derivWithin_linearizedStep_diff_char_integral hε₀ hε₁ hh₀ (hX n).1 (hseq.2 n) hu₁ hr₁ hr₂]
    exact ((abs_add_le _ _).trans (add_le_add h0_est hint_est)).trans (by linarith)

private lemma abs_derivWithin_linearizedStep_r_diff_u_le {ε x : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hhn1 : InSpaceX ε hn1)
    (hxn : xNorm ε hn ≤ x) (hxn1 : xNorm ε hn1 ≤ x) (hstep : IsLinearizedStep h₀ hn hn1)
    {u₁ u₂ r₁ : ℝ} (hu₂ : 0 ≤ u₂) (hu_le : u₂ ≤ u₁) (hr₁ : 0 ≤ r₁) :
    let M_D := (diffConstC1 ε + (diffConstC1 ε + 2 * Real.pi * diffConstC ε ^ 2) * diffConstC ε +
      diffConstC1 ε / 2) * x ^ 3
    |derivWithin (hn1 u₁) (Ici 0) r₁ -
        derivWithin (hn1 u₂) (Ici 0) (incomingChar hn u₁ r₁ u₂)| ≤
      M_D * (u₁ - u₂) := by
  intro M_D
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hc_ge : 1 ≤ diffConstC ε := by linarith [diffConstC_ge_twenty hε₀ hε₁]
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hM_nn : 0 ≤ M_D := by dsimp [M_D]; positivity
  obtain ⟨hg_c, hg_d⟩ :=
    hasDerivAt_derivWithin_linearizedStep_along_char hε₀ hε₁ hh₀ hhn hstep (u₁ := u₁) hr₁
  let g : ℝ → ℝ := fun u ↦ derivWithin (hn1 u) (Ici 0) (incomingChar hn u₁ r₁ u)
  let g' : ℝ → ℝ := fun u ↦ 2 * charCoeffP hn u (incomingChar hn u₁ r₁ u) * g u +
    linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u)
  have hbd : ∀ u ∈ Ioo u₂ u₁, |g' u| ≤ M_D := fun u hu ↦ by
    have hu0 : 0 ≤ u := hu₂.trans hu.1.le
    have hχ := incomingChar_nonneg hε₀ hε₁ hhn hu0 hu.2.le hr₁
    have hu_ge1 : 1 ≤ (1 + u) ^ (2 * ε + 1) := Real.one_le_rpow (by linarith) (by positivity)
    have hcp : |charCoeffP hn u (incomingChar hn u₁ r₁ u)| ≤ diffConstC1 ε * x ^ 2 / 2 := by
      have h1 := abs_charCoeffP_le hε₀ hε₁ hhn hxn hu0 hχ
      rw [← diffConstC1_eq_estC1, ← div_div] at h1
      exact h1.trans (div_le_self (by positivity : 0 ≤ diffConstC1 ε * x ^ 2 / 2) hu_ge1)
    have hgu : |g u| ≤ x := by
      have h1 := (abs_derivWithin_le_of_inSpaceX hhn1 hu0 hχ).trans
        (div_le_div_of_nonneg_right hxn1 (Real.rpow_nonneg (by linarith) _))
      exact h1.trans (div_le_self hx0 (Real.one_le_rpow (by linarith) (by linarith)))
    have hF1 : |linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u)| ≤
        ((diffConstC1 ε + 2 * Real.pi * diffConstC ε ^ 2) * diffConstC ε + diffConstC1 ε / 2) *
          x ^ 3 := by
      have hq2_eq : metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) =
          derivWithin (fun s ↦ derivWithin (metricQ hn u) (Ici 0) s) (Ici 0)
            (incomingChar hn u₁ r₁ u) :=
        ((hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hhn hu0 hχ).derivWithin
          (uniqueDiffOn_Ici 0 _ hχ)).symm
      have hq2 : |metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u)| ≤
          (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2 := by
        rw [hq2_eq]
        have h1 := abs_secondDeriv_metricQ_le hε₀ hε₁ hhn hu0 hχ
        rw [← diffConstC1_eq_estC1, ← diffConstC_eq_estC] at h1
        have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
        have hden : 1 ≤ (1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) :=
          one_le_mul_of_one_le_of_one_le hu_ge1 (by linarith)
        exact (h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxsq (by positivity)) (by positivity))).trans
          (div_le_self (by positivity) hden)
      have hdiff : |hn1 u (incomingChar hn u₁ r₁ u) -
          radialAvg (hn u) (incomingChar hn u₁ r₁ u)| ≤ diffConstC ε * x := by
        have hur1 : 1 ≤ (1 + u + incomingChar hn u₁ r₁ u) ^ ε :=
          Real.one_le_rpow (by linarith) hε₀.le
        have ha : |hn1 u (incomingChar hn u₁ r₁ u)| ≤ x / (1 - ε) :=
          ((abs_apply_le_of_inSpaceX hhn1 hu0 hχ).trans
            ((div_le_self (xNorm_nonneg ε hn1) hur1).trans hxn1)).trans
            (le_div_self hx0 h1e (by linarith))
        have hb : |radialAvg (hn u) (incomingChar hn u₁ r₁ u)| ≤ x / (1 - ε) :=
          (abs_radialAvg_le_of_inSpaceX hε₀ hε₁ hhn hu0 hχ).trans <|
            (div_le_div_of_nonneg_right hxn (by positivity)).trans <|
              div_le_div_of_nonneg_left hx0 h1e (le_mul_of_one_le_right h1e.le hur1)
        have h2c : 2 / (1 - ε) ≤ diffConstC ε := by
          rw [diffConstC_def, div_le_div_iff₀ h1e (mul_pos hε₀ h1e)]
          nlinarith [mul_le_mul_of_nonneg_right hε₁.le h1e.le]
        exact ((abs_sub _ _).trans (add_le_add ha hb)).trans
          ((by ring : x / (1 - ε) + x / (1 - ε) = (2 / (1 - ε)) * x).le.trans (by gcongr))
      have hrsl : |radialSlope hn u (incomingChar hn u₁ r₁ u)| ≤ x := by
        rw [radialSlope_def]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
          (intervalIntegral.integral_mono_on (g := fun _ ↦ x) zero_le_one
            (((continuousOn_id.mul (((continuousOn_derivWithin_slice hhn).comp
              (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
                fun _ (ht : _ ∈ Icc 0 1) ↦ ⟨hu0, mul_nonneg ht.1 hχ⟩))).abs
                  ).intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun t ht ↦ ?_).trans (by simp)
        simp only [Pi.mul_apply, id_eq, Function.comp_apply]
        rw [abs_mul, abs_of_nonneg ht.1]
        have hdr_n : |derivWithin (hn u) (Ici 0) (t * incomingChar hn u₁ r₁ u)| ≤ x :=
          (abs_derivWithin_le_of_inSpaceX hhn hu0 (mul_nonneg ht.1 hχ)).trans
            ((div_le_div_of_nonneg_right hxn
              (Real.rpow_nonneg (by linarith [mul_nonneg ht.1 hχ]) _)).trans
              (div_le_self hx0 (Real.one_le_rpow
                (by linarith [mul_nonneg ht.1 hχ]) (by linarith))))
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hdr_n
      rw [linearizedStepSourceF1_def]
      refine (abs_sub _ _).trans ?_
      have ht1 : |(1 / 2) * metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) *
          (hn1 u (incomingChar hn u₁ r₁ u) - radialAvg (hn u) (incomingChar hn u₁ r₁ u))| ≤
          (diffConstC1 ε + 2 * Real.pi * diffConstC ε ^ 2) * diffConstC ε * x ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hq2 (by positivity)) hdiff
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : |charCoeffP hn u (incomingChar hn u₁ r₁ u) *
          radialSlope hn u (incomingChar hn u₁ r₁ u)| ≤ diffConstC1 ε / 2 * x ^ 3 := by
        rw [abs_mul]
        exact (mul_le_mul hcp hrsl (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (add_le_add ht1 ht2).trans_eq (by ring)
    have hgt1 : |2 * charCoeffP hn u (incomingChar hn u₁ r₁ u) * g u| ≤ diffConstC1 ε * x ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hcp zero_le_two) hgu (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add hgt1 hF1)).trans_eq (by dsimp [M_D]; ring)
  have hmv := abs_sub_le_of_continuousOn_of_hasDerivAt hu_le (hg_c.mono (Icc_subset_Icc_left hu₂))
    (fun u hu ↦ hg_d u ⟨hu₂.trans_lt hu.1, hu.2⟩) hbd
  simpa [g, incomingChar_self] using hmv

/-- Joint uniform equicontinuity on `[0, ∞) × [0, ∞)` of `{∂_r (linearizedIterSeq h₀ n)}`
(`Lemma 3.2`). -/
theorem equicontinuousOn_derivWithin_linearizedIterSeq {ε d x : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    EquicontinuousOn (fun n (p : ℝ × ℝ) ↦ derivWithin (linearizedIterSeq h₀ n p.1) (Ici 0) p.2)
      (Ici 0 ×ˢ Ici 0) := by
  intro p₀ hp₀
  rw [← equicontinuousAt_restrict_iff _ ⟨p₀, hp₀⟩, Metric.equicontinuousAt_iff]
  intro η hη
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hseq := isLinearizedSeq_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hx0 : 0 ≤ x := hx.1.le
  obtain ⟨δ₀, hδ₀, huc₀⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_derivWithin_init hε₀ hh₀ hbdd₀ hd) η hη
  obtain ⟨s_r, hs_r, h_r_eq⟩ := equicontinuousOn_r_derivWithin_linearizedIterSeq
    hε₀ hε₁ hh₀ hbdd₀ hd hx hphi (η / 4) (by positivity)
  let M_D := (diffConstC1 ε + (diffConstC1 ε + 2 * Real.pi * diffConstC ε ^ 2) * diffConstC ε +
    diffConstC1 ε / 2) * x ^ 3
  have hM_nn : 0 ≤ M_D := by dsimp [M_D]; positivity
  let δ₁ : ℝ := min (min s_r (2 * s_r)) (η / (4 * (M_D + 1)))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min hs_r (by positivity)) (by positivity)
  refine ⟨min δ₁ (δ₀ / 2), lt_min hδ₁ (half_pos hδ₀), fun ⟨p, hp⟩ hdist n ↦ ?_⟩
  rw [Subtype.dist_eq] at hdist
  change dist (derivWithin (linearizedIterSeq h₀ n p₀.1) (Ici 0) p₀.2)
    (derivWithin (linearizedIterSeq h₀ n p.1) (Ici 0) p.2) < η
  rw [Real.dist_eq, abs_sub_comm]
  have hdu_lt : |p.1 - p₀.1| < min δ₁ (δ₀ / 2) :=
    (by simp [Prod.dist_eq, Real.dist_eq] : |p.1 - p₀.1| ≤ dist p p₀).trans_lt hdist
  have hdr_lt : |p.2 - p₀.2| < min δ₁ (δ₀ / 2) :=
    (by simp [Prod.dist_eq, Real.dist_eq] : |p.2 - p₀.2| ≤ dist p p₀).trans_lt hdist
  cases n with
  | zero =>
    have hderiv_r (u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
        derivWithin (linearizedIterSeq h₀ 0 u) (Ici 0) r = derivWithin h₀ (Ici 0) (u + r) := by
      have hg : HasDerivWithinAt (fun r' : ℝ ↦ u + r') 1 (Ici 0) r := by
        simpa using ((hasDerivAt_id r).const_add u).hasDerivWithinAt
      have hf : HasDerivWithinAt h₀ (derivWithin h₀ (Ici 0) (u + r)) (Ici 0) (u + r) :=
        (hh₀.differentiableOn one_ne_zero _ (add_nonneg hu hr)).hasDerivWithinAt
      have heq : EqOn (linearizedIterSeq h₀ 0 u) (fun r' ↦ h₀ (u + r')) (Ici 0) :=
        fun _ _ ↦ linearizedIterSeq_zero h₀ _ _
      rw [derivWithin_congr heq (heq hr)]
      exact ((hf.comp r hg fun _ hr' ↦ add_nonneg hu hr').congr_deriv (mul_one _)).derivWithin
        (uniqueDiffOn_Ici 0 r hr)
    rw [hderiv_r p.1 p.2 hp.1 hp.2, hderiv_r p₀.1 p₀.2 hp₀.1 hp₀.2, ← Real.dist_eq]
    have hdu0 : |p.1 - p₀.1| < δ₀ / 2 := hdu_lt.trans_le (min_le_right _ _)
    have hdr0 : |p.2 - p₀.2| < δ₀ / 2 := hdr_lt.trans_le (min_le_right _ _)
    have hd_sum : dist (p.1 + p.2) (p₀.1 + p₀.2) < δ₀ := by
      rw [Real.dist_eq, show (p.1 + p.2) - (p₀.1 + p₀.2) = (p.1 - p₀.1) + (p.2 - p₀.2) from by ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact huc₀ (p.1 + p.2) (add_nonneg hp.1 hp.2) (p₀.1 + p₀.2) (add_nonneg hp₀.1 hp₀.2) hd_sum
  | succ n =>
    let hn := linearizedIterSeq h₀ n
    let hn1 := linearizedIterSeq h₀ (n + 1)
    have h_u_step : ∀ {u₁ u₂ r₁ : ℝ}, 0 ≤ u₂ → u₂ ≤ u₁ → 0 ≤ r₁ → |u₁ - u₂| ≤ δ₁ →
        |derivWithin (hn1 u₁) (Ici 0) r₁ - derivWithin (hn1 u₂) (Ici 0) r₁| ≤ η / 2 := by
      intro u₁ u₂ r₁ hu₂ hu_le hr₁ hdu
      have hχ := incomingChar_nonneg hε₀ hε₁ (hX n).1 hu₂ hu_le hr₁
      have ht1 := abs_derivWithin_linearizedStep_r_diff_u_le hε₀ hε₁ hh₀ (hX n).1 (hX (n + 1)).1
        (hX n).2 (hX (n + 1)).2 (hseq.2 n) hu₂ hu_le hr₁
      dsimp only at ht1
      have hdu_m : |u₁ - u₂| ≤ η / (4 * (M_D + 1)) := hdu.trans (min_le_right _ _)
      have ht1' : |derivWithin (hn1 u₁) (Ici 0) r₁ -
          derivWithin (hn1 u₂) (Ici 0) (incomingChar hn u₁ r₁ u₂)| ≤ η / 4 := by
        refine ht1.trans ?_
        rw [← abs_of_nonneg (sub_nonneg.mpr hu_le)]
        calc M_D * |u₁ - u₂| ≤ (M_D + 1) * (η / (4 * (M_D + 1))) := by gcongr; linarith
          _ = η / 4 := by field_simp [(by positivity : 0 < M_D + 1).ne']
      have hχ_sep : |r₁ - incomingChar hn u₁ r₁ u₂| ≤ s_r := by
        have h1 := abs_incomingChar_sub_u_le hε₀ hε₁ (hX n).1 u₁ r₁ u₁ u₂
        rw [incomingChar_self] at h1
        have hdu_2s : |u₁ - u₂| ≤ 2 * s_r :=
          hdu.trans ((min_le_left _ _).trans (min_le_right _ _))
        exact h1.trans (by linarith)
      have ht2 := h_r_eq (n + 1) u₂ hu₂ (incomingChar hn u₁ r₁ u₂) hχ r₁ hr₁ hχ_sep
      exact ((abs_sub_le (derivWithin (hn1 u₁) (Ici 0) r₁)
        (derivWithin (hn1 u₂) (Ici 0) (incomingChar hn u₁ r₁ u₂))
        (derivWithin (hn1 u₂) (Ici 0) r₁)).trans (add_le_add ht1' ht2)).trans_eq (by ring)
    have h_u_both : |derivWithin (hn1 p.1) (Ici 0) p.2 - derivWithin (hn1 p₀.1) (Ici 0) p.2| ≤
        η / 2 := by
      have hdu1 : |p.1 - p₀.1| ≤ δ₁ := hdu_lt.le.trans (min_le_left _ _)
      rcases le_total p₀.1 p.1 with hle | hge
      · exact h_u_step hp₀.1 hle hp.2 hdu1
      · rw [abs_sub_comm (derivWithin (hn1 p.1) (Ici 0) p.2)]
        exact h_u_step hp.1 hge hp.2 (by rwa [abs_sub_comm])
    have hdr1 : |p₀.2 - p.2| ≤ s_r := by
      rw [abs_sub_comm]
      exact (hdr_lt.le.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h_r_both := h_r_eq (n + 1) p₀.1 hp₀.1 p.2 hp.2 p₀.2 hp₀.2 hdr1
    exact ((abs_sub_le (derivWithin (hn1 p.1) (Ici 0) p.2) (derivWithin (hn1 p₀.1) (Ici 0) p.2)
      (derivWithin (hn1 p₀.1) (Ici 0) p₀.2)).trans (add_le_add h_u_both h_r_both)).trans_lt
      (by linarith)

/-- **Lemma 3.2 (`\label{l3}`)** of Liu–Zhang: for any `x ∈ (0, xTilde ε)` satisfying
`d ≤ barrierPhi (iterStepConst ε) x`, the linearized iteration sequence `{h_n}` is uniformly
bounded by `x` in `X`, converges in `Y` (and uniformly on `[0, ∞) × [0, ∞)`) to `iterLimit h₀`,
and both `{h_n}` and `{∂_r h_n}` are uniformly bounded and uniformly equicontinuous on
`[0, ∞) × [0, ∞)`. -/
theorem lemma_3_2 {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    (∀ n : ℕ, InSpaceX ε (linearizedIterSeq h₀ n) ∧ xNorm ε (linearizedIterSeq h₀ n) ≤ x) ∧
      InSpaceY ε (iterLimit h₀) ∧ yNorm ε (iterLimit h₀) ≤ x ∧
      Tendsto (fun n ↦ yNorm ε (linearizedIterSeq h₀ n - iterLimit h₀)) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ linearizedIterSeq h₀ n p.1 p.2)
        (uncurry (iterLimit h₀)) atTop (Ici 0 ×ˢ Ici 0) ∧
      (∀ n : ℕ, ∀ u ≥ 0, ∀ r ≥ 0, |linearizedIterSeq h₀ n u r| ≤ x) ∧
      (∀ n : ℕ, ∀ u ≥ 0, ∀ r ≥ 0, |derivWithin (linearizedIterSeq h₀ n u) (Ici 0) r| ≤ x) ∧
      EquicontinuousOn (fun n (p : ℝ × ℝ) ↦ linearizedIterSeq h₀ n p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      EquicontinuousOn
        (fun n (p : ℝ × ℝ) ↦ derivWithin (linearizedIterSeq h₀ n p.1) (Ici 0) p.2)
        (Ici 0 ×ˢ Ici 0) := by
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  obtain ⟨hinY, hy_x, _, htendY, hunif⟩ :=
    exists_inSpaceY_limit_of_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  refine ⟨hX, hinY, hy_x, htendY, hunif, fun n u hu r hr ↦ ?_, fun n u hu r hr ↦ ?_,
    equicontinuousOn_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi,
    equicontinuousOn_derivWithin_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi⟩
  · exact ((abs_apply_le_of_inSpaceX (hX n).1 hu hr).trans
      (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith) hε₀.le))).trans (hX n).2
  · exact ((abs_derivWithin_le_of_inSpaceX (hX n).1 hu hr).trans
      (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith) (by linarith)))).trans
      (hX n).2

end Papers.arxiv_2404_19493
