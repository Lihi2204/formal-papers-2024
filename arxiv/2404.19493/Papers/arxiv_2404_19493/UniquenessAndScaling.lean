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

public import Papers.arxiv_2404_19493.IterationAndEquicontinuity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Uniqueness in Space $X$ and Scaling Group Invariance

Establishes global uniqueness among classical solutions in `InSpaceX ε`
(`global_uniqueness_inSpaceX`) via local time-slab contraction along incoming null characteristics
and time-shift invariance, and formalizes the scaling group invariance
`h(u, r) = \hat h(u / a, r / a)` for `a > 0` (`rescaleInit`, `rescaleSol`,
`isReducedESFSolution_rescaleSol`, `inSpaceX_rescaleSol`), inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `solDiffSource`, `solDiffSource_def`, `reducedESFSolution_diff_eq`, `continuousOn_solDiffSource`
- `slabDiffNorm`, `slabDiffNorm_def`, `shiftSol`, `shiftSol_def`, `inSpaceX_shiftSol`,
  `isReducedESFSolution_shiftSol`, `global_uniqueness_inSpaceX`
- `rescaleInit`, `rescaleInit_def`, `rescaleSol`, `rescaleSol_def`, `contDiffOn_rescaleInit`,
  `initScaleNorm_rescaleInit_one_eq`, `metricG_and_metricQ_rescaleSol`,
  `isReducedESFSolution_rescaleSol`, `inSpaceX_rescaleSol`

## Source correspondence

Formalizes the global uniqueness and scaling invariance arguments referenced in Theorem `\ref{M}`
(lines 845–855, citing `\cite{C1, LZ}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`), under
standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Difference transport PDE and global uniqueness in `InSpaceX ε` -/

/-- Source term in the linear transport equation satisfied by `K₂ - K₁` along incoming null
characteristics of `K₂` when both `K₁` and `K₂` solve `IsReducedESFSolution`. -/
noncomputable def solDiffSource (K₁ K₂ : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  ((metricQ K₂ u r - metricQ K₁ u r) / 2) * derivWithin (K₁ u) (Ici 0) r -
    (divRadius (fun s ↦ metricG K₂ u s - metricQ K₂ u s) r / 2) *
      (radialAvg (K₂ u) r - radialAvg (K₁ u) r) +
    (divRadius (fun s ↦ (metricG K₂ u s - metricQ K₂ u s) -
      (metricG K₁ u s - metricQ K₁ u s)) r / 2) * (K₁ u r - radialAvg (K₁ u) r)

/-- Unconditional defining equation for `solDiffSource`. -/
theorem solDiffSource_def (K₁ K₂ : ℝ → ℝ → ℝ) (u r : ℝ) :
    solDiffSource K₁ K₂ u r =
      ((metricQ K₂ u r - metricQ K₁ u r) / 2) * derivWithin (K₁ u) (Ici 0) r -
        (divRadius (fun s ↦ metricG K₂ u s - metricQ K₂ u s) r / 2) *
          (radialAvg (K₂ u) r - radialAvg (K₁ u) r) +
        (divRadius (fun s ↦ (metricG K₂ u s - metricQ K₂ u s) -
          (metricG K₁ u s - metricQ K₁ u s)) r / 2) *
          (K₁ u r - radialAvg (K₁ u) r) := by rw [solDiffSource]

/-- Exact linear transport PDE satisfied by `K₂ - K₁` along characteristics of `K₂`. -/
theorem reducedESFSolution_diff_eq {K₁ K₂ : ℝ → ℝ → ℝ}
    (hsol1 : IsReducedESFSolution K₁) (hsol2 : IsReducedESFSolution K₂)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    incomingDeriv (metricQ K₂) (K₂ - K₁) u r - charCoeffP K₂ u r * (K₂ - K₁) u r =
      solDiffSource K₁ K₂ u r := by
  rw [isReducedESFSolution_iff] at hsol1 hsol2
  have hpde1 := hsol1.2.2 u hu r hr
  have hpde2 := hsol2.2.2 u hu r hr
  have hdu : derivWithin (fun u' ↦ (K₂ - K₁) u' r) (Ici 0) u =
      derivWithin (fun u' ↦ K₂ u' r) (Ici 0) u - derivWithin (fun u' ↦ K₁ u' r) (Ici 0) u :=
    derivWithin_sub
      ((hsol2.1.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
        fun _ hu' ↦ ⟨hu', hr⟩).differentiableOn one_ne_zero u hu)
      ((hsol1.1.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
        fun _ hu' ↦ ⟨hu', hr⟩).differentiableOn one_ne_zero u hu)
  have hdr : derivWithin ((K₂ - K₁) u) (Ici 0) r =
      derivWithin (K₂ u) (Ici 0) r - derivWithin (K₁ u) (Ici 0) r :=
    derivWithin_sub
      ((hsol2.1.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn
        fun _ hr' ↦ ⟨hu, hr'⟩).differentiableOn one_ne_zero r hr)
      ((hsol1.1.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn
        fun _ hr' ↦ ⟨hu, hr'⟩).differentiableOn one_ne_zero r hr)
  have hdiv_sub : divRadius (fun s ↦ (metricG K₂ u s - metricQ K₂ u s) -
      (metricG K₁ u s - metricQ K₁ u s)) r =
      divRadius (fun s ↦ metricG K₂ u s - metricQ K₂ u s) r -
        divRadius (fun s ↦ metricG K₁ u s - metricQ K₁ u s) r := by
    by_cases hr0 : r = 0 <;> simp [divRadius_def, hr0, sub_div]
  rw [incomingDeriv_def] at hpde1 hpde2 ⊢
  rw [charCoeffP_def, hdu, hdr, solDiffSource_def, hdiv_sub]
  simp only [Pi.sub_apply]; linarith

/-- Joint continuity of `solDiffSource K₁ K₂` on `[0, ∞) × [0, ∞)` when `K₁, K₂ ∈ InSpaceX ε`. -/
theorem continuousOn_solDiffSource {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK1 : InSpaceX ε K₁) (hK2 : InSpaceX ε K₂) :
    ContinuousOn (uncurry (solDiffSource K₁ K₂)) (Ici 0 ×ˢ Ici 0) := by
  have hq1 := continuousOn_metricQ hε₀ hε₁ hK1
  have hq2 := continuousOn_metricQ hε₀ hε₁ hK2
  have hcp1 := continuousOn_charCoeffP hε₀ hε₁ hK1
  have hcp2 := continuousOn_charCoeffP hε₀ hε₁ hK2
  have havg1 := continuousOn_radialAvg_slice hK1
  have havg2 := continuousOn_radialAvg_slice hK2
  have hdr1 := continuousOn_derivWithin_slice hK1
  have ht1 : ContinuousOn (fun p : ℝ × ℝ ↦
      ((metricQ K₂ p.1 p.2 - metricQ K₁ p.1 p.2) / 2) * derivWithin (K₁ p.1) (Ici 0) p.2)
      (Ici 0 ×ˢ Ici 0) :=
    ((hq2.sub hq1).div_const 2).mul hdr1
  have ht2 : ContinuousOn (fun p : ℝ × ℝ ↦
      charCoeffP K₂ p.1 p.2 * (radialAvg (K₂ p.1) p.2 - radialAvg (K₁ p.1) p.2))
      (Ici 0 ×ˢ Ici 0) :=
    hcp2.mul (havg2.sub havg1)
  have ht3 : ContinuousOn (fun p : ℝ × ℝ ↦
      (charCoeffP K₂ p.1 p.2 - charCoeffP K₁ p.1 p.2) * (K₁ p.1 p.2 - radialAvg (K₁ p.1) p.2))
      (Ici 0 ×ˢ Ici 0) :=
    (hcp2.sub hcp1).mul (hK1.1.continuousOn.sub havg1)
  have hdiv_sub : ∀ p : ℝ × ℝ,
      divRadius (fun s ↦ (metricG K₂ p.1 s - metricQ K₂ p.1 s) -
        (metricG K₁ p.1 s - metricQ K₁ p.1 s)) p.2 / 2 =
      divRadius (fun s ↦ metricG K₂ p.1 s - metricQ K₂ p.1 s) p.2 / 2 -
        divRadius (fun s ↦ metricG K₁ p.1 s - metricQ K₁ p.1 s) p.2 / 2 := by
    intro p; by_cases hr0 : p.2 = 0 <;> simp [divRadius_def, hr0, sub_div]
  refine ((ht1.sub ht2).add ht3).congr fun p _ ↦ ?_
  change solDiffSource K₁ K₂ p.1 p.2 = _
  simp only [solDiffSource_def, Pi.sub_apply, Pi.add_apply, charCoeffP_def, hdiv_sub p]

/-- Slab supremum norm `sup_{0 ≤ u ≤ T, r ≥ 0} |K₂(u, r) - K₁(u, r)|`. -/
noncomputable def slabDiffNorm (K₁ K₂ : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup { v | ∃ u ∈ Icc (0 : ℝ) T, ∃ r ≥ 0, v = |K₂ u r - K₁ u r| }

/-- Unconditional defining equation for `slabDiffNorm`. -/
theorem slabDiffNorm_def (K₁ K₂ : ℝ → ℝ → ℝ) (T : ℝ) :
    slabDiffNorm K₁ K₂ T = sSup { v | ∃ u ∈ Icc (0 : ℝ) T, ∃ r ≥ 0, v = |K₂ u r - K₁ u r| } := by
  rw [slabDiffNorm]

private lemma sub_radialAvg_eq_mul_integral_local {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hr : 0 ≤ r) :
    f r - radialAvg f r = r * ∫ t in (0 : ℝ)..1, t * derivWithin f (Ici 0) (t * r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hd1 := (hasDerivWithinAt_radialAvg_Ici hf hr).derivWithin (uniqueDiffOn_Ici 0 r hr)
    have hd2 := (hasDerivWithinAt_radialAvg_eq_integral hf hr).derivWithin
      (uniqueDiffOn_Ici 0 r hr)
    simp only [hr_pos.ne', ↓reduceIte] at hd1
    linarith [(div_eq_iff hr_pos.ne').mp (hd1.symm.trans hd2)]

private lemma hasDerivWithinAt_metricG_Ici_local {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    HasDerivWithinAt (metricG h u)
      (4 * Real.pi * metricIntegrand h u r * metricG h u r) (Ici 0) r := by
  have hint := integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu
  have hf_cont : ContinuousOn (metricIntegrand h u) (Ici 0) :=
    continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu)
  have hprim : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, metricIntegrand h u τ)
      (metricIntegrand h u r) (Ici 0) r := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm]
      rw [hasDerivWithinAt_iff_tendsto_slope, hIoi, ← radialAvg_zero (metricIntegrand h u)]
      refine ((continuousOn_radialAvg_Ici hf_cont 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
          simp [slope_def_field, radialAvg_of_ne_zero hs.ne'])
    · exact (intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
        ((hf_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
          isOpen_Ioo r ⟨hr_pos, lt_add_one r⟩)
        (hf_cont.continuousAt (Ici_mem_nhds hr_pos))).hasDerivWithinAt
  have hexp := (((hasDerivWithinAt_const r (Ici 0)
    (∫ s in Ioi (0 : ℝ), metricIntegrand h u s)).sub hprim).const_mul (-4 * Real.pi)).exp
  dsimp only [Pi.sub_apply] at hexp
  rw [show Real.exp (-4 * Real.pi * ((∫ s in Ioi (0 : ℝ), metricIntegrand h u s) -
      ∫ τ in (0 : ℝ)..r, metricIntegrand h u τ)) * (-4 * Real.pi * (0 - metricIntegrand h u r)) =
      4 * Real.pi * metricIntegrand h u r * metricG h u r from by
        rw [metricG_def, split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hr]; ring] at hexp
  refine hexp.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) ?_
  · rw [metricG_def, split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hs]
  · rw [metricG_def, split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hr]

private lemma abs_exp_neg_sub_le_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hm := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ Real.exp (-t)) (f' := fun t : ℝ ↦ -Real.exp (-t))
    (fun t _ ↦ ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg |>.congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [mem_Ici.mp ht])
    ha hb
  simpa [Real.norm_eq_abs, abs_sub_comm] using hm

private noncomputable def slabSourceConst (ε M : ℝ) : ℝ :=
  8 * Real.pi * estC ε * M ^ 2 / ε + estC1 ε * M ^ 2 / 2 +
    (1 / 4) * (16 * Real.pi * estC ε * M + 64 * Real.pi ^ 2 * estC ε ^ 3 * M ^ 3 / ε) *
      (estC ε * M)

private lemma slabSourceConst_nonneg {ε M : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hM : 0 ≤ M) :
    0 ≤ slabSourceConst ε M := by
  have hc := (estC_pos hε₀ hε₁).le
  have hc1 := (estC1_pos hε₀ hε₁).le
  dsimp [slabSourceConst]; positivity

private lemma slab_diff_metric_and_source_le {ε M T : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK1 : InSpaceX ε K₁) (hK2 : InSpaceX ε K₂)
    (hx1 : xNorm ε K₁ ≤ M) (hx2 : xNorm ε K₂ ≤ M) (hT : 0 ≤ T)
    {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (hr : 0 ≤ r) :
    BddAbove { v | ∃ u' ∈ Icc (0 : ℝ) T, ∃ r' ≥ 0, v = |K₂ u' r' - K₁ u' r'| } ∧
      |solDiffSource K₁ K₂ u r| ≤ slabSourceConst ε M * slabDiffNorm K₁ K₂ T := by
  have hM : 0 ≤ M := (xNorm_nonneg ε K₁).trans hx1
  have hc := (estC_pos hε₀ hε₁).le
  have hc1 := (estC1_pos hε₀ hε₁).le
  have hbdd : BddAbove { v | ∃ u' ∈ Icc (0 : ℝ) T, ∃ r' ≥ 0, v = |K₂ u' r' - K₁ u' r'| } := by
    refine ⟨2 * M, fun _ ⟨u', hu', r', hr', hv⟩ ↦ hv ▸ ?_⟩
    have ha : |K₂ u' r'| ≤ M :=
      ((abs_apply_le_of_inSpaceX hK2 hu'.1 hr').trans
        (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith [hu'.1]) hε₀.le))).trans
        hx2
    have hb : |K₁ u' r'| ≤ M :=
      ((abs_apply_le_of_inSpaceX hK1 hu'.1 hr').trans
        (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith [hu'.1]) hε₀.le))).trans
        hx1
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨hbdd, ?_⟩
  let D := slabDiffNorm K₁ K₂ T
  have hD_nn : 0 ≤ D :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT⟩, 0, le_rfl, rfl⟩)
  have hD_pt : ∀ s ≥ 0, |K₂ u s - K₁ u s| ≤ D := fun s hs ↦
    le_csSup hbdd ⟨u, hu, s, hs, rfl⟩
  have havg_diff : ∀ s ≥ 0, |radialAvg (K₂ u) s - radialAvg (K₁ u) s| ≤ D := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simpa [radialAvg_zero] using hD_pt 0 le_rfl
    · have hc1_s := contDiffOn_slice_of_inSpaceX hK1 hu.1
      have hc2_s := contDiffOn_slice_of_inSpaceX hK2 hu.1
      rw [← radialAvg_sub (hc2_s.continuousOn.mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc
        hs) (hc1_s.continuousOn.mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hs),
        radialAvg_of_ne_zero hs_pos.ne', abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      have hmono := (intervalIntegral.abs_integral_le_integral_abs hs).trans <|
        intervalIntegral.integral_mono_on hs
          (((hc2_s.continuousOn.sub hc1_s.continuousOn).abs.mono
            Icc_subset_Ici_self).intervalIntegrable_of_Icc hs)
          (intervalIntegrable_const (μ := volume))
          fun τ hτ ↦ by simpa [Pi.sub_apply] using hD_pt τ hτ.1
      simpa [mul_comm] using hmono
  have hsq_diff_div : ∀ s > 0,
      |(K₂ u s - radialAvg (K₂ u) s) ^ 2 - (K₁ u s - radialAvg (K₁ u) s) ^ 2| / s ≤
        4 * estC ε * M * D * (1 + u + s) ^ (-1 - ε) := fun s hs ↦ by
    have hdiff1 : |(K₂ u s - radialAvg (K₂ u) s) - (K₁ u s - radialAvg (K₁ u) s)| ≤ 2 * D := by
      rw [show (K₂ u s - radialAvg (K₂ u) s) - (K₁ u s - radialAvg (K₁ u) s) =
        (K₂ u s - K₁ u s) - (radialAvg (K₂ u) s - radialAvg (K₁ u) s) from by ring]
      exact (abs_sub _ _).trans (by linarith [hD_pt s hs.le, havg_diff s hs.le])
    have hb1 : |K₁ u s - radialAvg (K₁ u) s| ≤ estC ε * M * s / (1 + u + s) ^ (1 + ε) :=
      (abs_sub_radialAvg_le hε₀ hε₁ hK1 hu.1 hs.le).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 hc) hs.le)
          (Real.rpow_nonneg (by linarith [hu.1]) _))
    have hb2 : |K₂ u s - radialAvg (K₂ u) s| ≤ estC ε * M * s / (1 + u + s) ^ (1 + ε) :=
      (abs_sub_radialAvg_le hε₀ hε₁ hK2 hu.1 hs.le).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hc) hs.le)
          (Real.rpow_nonneg (by linarith [hu.1]) _))
    have hfac : |(K₂ u s - radialAvg (K₂ u) s) ^ 2 - (K₁ u s - radialAvg (K₁ u) s) ^ 2| ≤
        |(K₂ u s - radialAvg (K₂ u) s) - (K₁ u s - radialAvg (K₁ u) s)| *
          (|K₂ u s - radialAvg (K₂ u) s| + |K₁ u s - radialAvg (K₁ u) s|) := by
      rw [sq_sub_sq, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    have hmul := (div_le_div_of_nonneg_right
      (hfac.trans (mul_le_mul hdiff1 (add_le_add hb2 hb1)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity))) hs.le)
    refine hmul.trans_eq ?_
    have hus : 0 < 1 + u + s := by linarith [hu.1]
    rw [show -1 - ε = -(1 + ε) from by ring, Real.rpow_neg hus.le]
    field_simp [hs.ne', (Real.rpow_pos_of_pos hus (1 + ε)).ne']; ring
  have hg_diff : ∀ s ≥ 0, |metricG K₂ u s - metricG K₁ u s| ≤
      (16 * Real.pi * estC ε * M / ε) * D := fun s hs ↦ by
    have hint2 := (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hK2 hu.1).mono_set
      (Ioi_subset_Ioi hs)
    have hint1 := (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hK1 hu.1).mono_set
      (Ioi_subset_Ioi hs)
    have hnn (K : ℝ → ℝ → ℝ) : 0 ≤ 4 * Real.pi * ∫ τ in Ioi s, metricIntegrand K u τ :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ by
        rw [metricIntegrand_def, divRadius_of_ne_zero (lt_of_le_of_lt hs hτ).ne']
        exact div_nonneg (sq_nonneg _) (lt_of_le_of_lt hs hτ).le)
    have hexp : |metricG K₂ u s - metricG K₁ u s| ≤
        4 * Real.pi * |∫ τ in Ioi s, (metricIntegrand K₂ u τ - metricIntegrand K₁ u τ)| := by
      have hab := abs_exp_neg_sub_le_local (hnn K₂) (hnn K₁)
      rw [show Real.exp (-(4 * Real.pi * ∫ τ in Ioi s, metricIntegrand K₂ u τ)) =
            metricG K₂ u s by rw [metricG_def]; congr 1; ring,
        show Real.exp (-(4 * Real.pi * ∫ τ in Ioi s, metricIntegrand K₁ u τ)) =
            metricG K₁ u s by rw [metricG_def]; congr 1; ring,
        ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        ← integral_sub hint2 hint1] at hab
      exact hab
    have hmaj := integrableOn_and_integral_Ioi_one_add_rpow (p := ε) hε₀ hu.1 hs
    have hint_le := setIntegral_mono_on (hint2.sub hint1).norm
      (hmaj.1.const_mul (4 * estC ε * M * D)) measurableSet_Ioi fun τ hτ ↦ by
      have hτ0 : 0 < τ := lt_of_le_of_lt hs hτ
      simp only [Real.norm_eq_abs, Pi.sub_apply]
      rw [metricIntegrand_def, metricIntegrand_def, divRadius_of_ne_zero hτ0.ne',
        divRadius_of_ne_zero hτ0.ne', ← sub_div, abs_div, abs_of_pos hτ0]
      exact hsq_diff_div τ hτ0
    rw [integral_const_mul, hmaj.2] at hint_le
    have habs : |∫ τ in Ioi s, (metricIntegrand K₂ u τ - metricIntegrand K₁ u τ)| ≤
        ∫ τ in Ioi s, |metricIntegrand K₂ u τ - metricIntegrand K₁ u τ| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun τ ↦ metricIntegrand K₂ u τ - metricIntegrand K₁ u τ)
    have hus : 1 ≤ (1 + u + s) ^ ε := Real.one_le_rpow (by linarith [hu.1]) hε₀.le
    refine (hexp.trans (mul_le_mul_of_nonneg_left (habs.trans hint_le) (by positivity))).trans ?_
    calc 4 * Real.pi * (4 * estC ε * M * D * (1 / (ε * (1 + u + s) ^ ε)))
        ≤ 4 * Real.pi * (4 * estC ε * M * D * (1 / (ε * 1))) := by
          gcongr
      _ = (16 * Real.pi * estC ε * M / ε) * D := by ring
  have hq_diff : |metricQ K₂ u r - metricQ K₁ u r| ≤ (16 * Real.pi * estC ε * M / ε) * D := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simpa [metricQ_def] using hg_diff 0 le_rfl
    · have hint (K : ℝ → ℝ → ℝ) (hK : InSpaceX ε K) : IntervalIntegrable (metricG K u) volume 0 r :=
        ((monotoneOn_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hK hu.1)).mono
          (by rw [uIcc_of_le hr_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      rw [metricQ_def, metricQ_def, ← radialAvg_sub (hint K₂ hK2) (hint K₁ hK1),
        radialAvg_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have hmono := intervalIntegral.integral_mono_on hr_pos.le
        (((hint K₂ hK2).sub (hint K₁ hK1)).abs) (intervalIntegrable_const (μ := volume))
        fun s hs ↦ hg_diff s hs.1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact ((intervalIntegral.abs_integral_le_integral_abs hr_pos.le).trans hmono).trans_eq
        (by ring)
  have hg_deriv_diff : ∀ s ≥ 0, |derivWithin (metricG K₂ u - metricG K₁ u) (Ici 0) s| ≤
      (16 * Real.pi * estC ε * M + 64 * Real.pi ^ 2 * estC ε ^ 3 * M ^ 3 / ε) * D := by
    intro s hs
    have hg2 := contDiffOn_metricG_Ici hε₀ hε₁ hK2 hu.1
    have hg1 := contDiffOn_metricG_Ici hε₀ hε₁ hK1 hu.1
    rw [derivWithin_sub (hg2.differentiableOn one_ne_zero _ hs)
        (hg1.differentiableOn one_ne_zero _ hs),
      (hasDerivWithinAt_metricG_Ici_local hε₀ hε₁ hK2 hu.1 hs).derivWithin
        (uniqueDiffOn_Ici 0 s hs),
      (hasDerivWithinAt_metricG_Ici_local hε₀ hε₁ hK1 hu.1 hs).derivWithin
        (uniqueDiffOn_Ici 0 s hs)]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [metricIntegrand_def, divRadius_zero, mul_zero, zero_mul, sub_self, abs_zero]
      positivity
    · rw [metricIntegrand_def, metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne',
        divRadius_of_ne_zero hs_pos.ne',
        show 4 * Real.pi * ((K₂ u s - radialAvg (K₂ u) s) ^ 2 / s) * metricG K₂ u s -
          4 * Real.pi * ((K₁ u s - radialAvg (K₁ u) s) ^ 2 / s) * metricG K₁ u s =
          4 * Real.pi * metricG K₂ u s *
            (((K₂ u s - radialAvg (K₂ u) s) ^ 2 - (K₁ u s - radialAvg (K₁ u) s) ^ 2) / s) +
          4 * Real.pi * (metricG K₂ u s - metricG K₁ u s) *
            ((K₁ u s - radialAvg (K₁ u) s) ^ 2 / s) from by ring]
      have ht1 : |4 * Real.pi * metricG K₂ u s * (((K₂ u s - radialAvg (K₂ u) s) ^ 2 -
          (K₁ u s - radialAvg (K₁ u) s) ^ 2) / s)| ≤ 16 * Real.pi * estC ε * M * D := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
          abs_of_pos (metricG_pos K₂ u s), abs_div, abs_of_pos hs_pos]
        have h1 := hsq_diff_div s hs_pos
        have hus1 : 1 ≤ (1 + u + s) ^ (1 + ε) := Real.one_le_rpow (by linarith [hu.1]) (by linarith)
        have h2 : (1 + u + s) ^ (-1 - ε) ≤ 1 := by
          rw [show -1 - ε = -(1 + ε) from by ring, Real.rpow_neg (by linarith [hu.1])]
          exact inv_le_one_of_one_le₀ hus1
        calc 4 * Real.pi * metricG K₂ u s *
              (|(K₂ u s - radialAvg (K₂ u) s) ^ 2 - (K₁ u s - radialAvg (K₁ u) s) ^ 2| / s)
            ≤ 4 * Real.pi * 1 * (4 * estC ε * M * D * (1 + u + s) ^ (-1 - ε)) := by
              gcongr; exact metricG_le_one K₂ u hs
          _ ≤ 4 * Real.pi * 1 * (4 * estC ε * M * D * 1) := by gcongr
          _ = 16 * Real.pi * estC ε * M * D := by ring
      have ht2 : |4 * Real.pi * (metricG K₂ u s - metricG K₁ u s) *
          ((K₁ u s - radialAvg (K₁ u) s) ^ 2 / s)| ≤
          (64 * Real.pi ^ 2 * estC ε ^ 3 * M ^ 3 / ε) * D := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
          abs_div, abs_of_pos hs_pos,
          abs_of_nonneg (sq_nonneg (K₁ u s - radialAvg (K₁ u) s))]
        have hb1 : |K₁ u s - radialAvg (K₁ u) s| ≤ estC ε * M * s / (1 + u + s) ^ (1 + ε) :=
          (abs_sub_radialAvg_le hε₀ hε₁ hK1 hu.1 hs).trans
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 hc) hs)
              (Real.rpow_nonneg (by linarith [hu.1]) _))
        have hsq1 : (K₁ u s - radialAvg (K₁ u) s) ^ 2 ≤
            (estC ε * M * s / (1 + u + s) ^ (1 + ε)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
        have hus : 0 < 1 + u + s := by linarith [hu.1]
        have hpow2 : ((1 + u + s) ^ (1 + ε)) ^ 2 = (1 + u + s) ^ (2 + 2 * ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hus.le]; congr 1; push_cast; ring
        have hratio : s / (1 + u + s) ^ (2 + 2 * ε) ≤ 1 := by
          have hs_le : s ≤ (1 + u + s) ^ (2 + 2 * ε) :=
            (by linarith [hu.1] : s ≤ 1 + u + s).trans
              ((Real.rpow_one (1 + u + s)).symm.le.trans
                (Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1]) (by linarith)))
          exact (div_le_one (Real.rpow_pos_of_pos hus _)).mpr hs_le
        have hq : (K₁ u s - radialAvg (K₁ u) s) ^ 2 / s ≤ estC ε ^ 2 * M ^ 2 := by
          have hdiv_eq : (estC ε * M * s / (1 + u + s) ^ (1 + ε)) ^ 2 / s =
              estC ε ^ 2 * M ^ 2 * s / (1 + u + s) ^ (2 + 2 * ε) := by
            rw [div_pow, hpow2, mul_pow, mul_pow]
            field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hus (2 + 2 * ε)).ne']
          refine ((div_le_div_of_nonneg_right hsq1 hs).trans_eq hdiv_eq).trans ?_
          calc estC ε ^ 2 * M ^ 2 * s / (1 + u + s) ^ (2 + 2 * ε)
              = estC ε ^ 2 * M ^ 2 * (s / (1 + u + s) ^ (2 + 2 * ε)) := by ring
            _ ≤ estC ε ^ 2 * M ^ 2 * 1 := by gcongr
            _ = estC ε ^ 2 * M ^ 2 := by ring
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hg_diff s hs) (by positivity)) hq
          (by positivity) (by positivity)).trans_eq (by ring)
      exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have hdiv_diff : |divRadius (fun s ↦ (metricG K₂ u s - metricQ K₂ u s) -
      (metricG K₁ u s - metricQ K₁ u s)) r / 2| ≤
      ((1 / 4) * (16 * Real.pi * estC ε * M + 64 * Real.pi ^ 2 * estC ε ^ 3 * M ^ 3 / ε)) * D := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [divRadius_zero, zero_div, abs_zero]; positivity
    · rw [divRadius_of_ne_zero hr_pos.ne', abs_div, abs_div,
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos hr_pos]
      have hg2 := contDiffOn_metricG_Ici hε₀ hε₁ hK2 hu.1
      have hg1 := contDiffOn_metricG_Ici hε₀ hε₁ hK1 hu.1
      have hrew : (metricG K₂ u r - metricQ K₂ u r) - (metricG K₁ u r - metricQ K₁ u r) =
          r * ∫ t in (0 : ℝ)..1,
            t * derivWithin (metricG K₂ u - metricG K₁ u) (Ici 0) (t * r) := by
        have hsub := radialAvg_sub
          ((hg2.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
          ((hg1.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
        have hm := sub_radialAvg_eq_mul_integral_local (hg2.sub hg1) hr_pos.le
        rw [metricQ_def, metricQ_def,
          show (metricG K₂ u r - radialAvg (metricG K₂ u) r) -
              (metricG K₁ u r - radialAvg (metricG K₁ u) r) =
            (metricG K₂ u r - metricG K₁ u r) -
              (radialAvg (metricG K₂ u) r - radialAvg (metricG K₁ u) r) from by ring,
          ← hsub]
        exact hm
      let Cg := (16 * Real.pi * estC ε * M + 64 * Real.pi ^ 2 * estC ε ^ 3 * M ^ 3 / ε) * D
      have hd_c := ((hg2.sub hg1).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
        (continuous_id.mul continuous_const).continuousOn (s := Icc 0 1) fun _ ht ↦
          mul_nonneg ht.1 hr_pos.le
      have hle := intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_id.mul hd_c).abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        ((continuousOn_id.mul (continuousOn_const (c := Cg))).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one) fun t ht ↦ by
          simp only [Pi.mul_apply, Function.comp_apply, id_eq, abs_mul, abs_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_left (hg_deriv_diff (t * r) (mul_nonneg ht.1 hr_pos.le)) ht.1
      change _ ≤ ∫ t in (0 : ℝ)..1, t * Cg at hle
      have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
          (fun t _ ↦ by
            simpa [two_mul] using ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2)
          (continuous_id.intervalIntegrable 0 1)
        simp only [id_eq] at hftc; linarith
      rw [intervalIntegral.integral_mul_const, hid] at hle
      have htot := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hle
      rw [hrew, abs_mul, abs_of_pos hr_pos, mul_div_cancel_left₀ _ hr_pos.ne']
      exact (div_le_div_of_nonneg_right htot zero_le_two).trans_eq (by dsimp [Cg]; ring)
  have hdr_k1 : |derivWithin (K₁ u) (Ici 0) r| ≤ M :=
    ((abs_derivWithin_le_of_inSpaceX hK1 hu.1 hr).trans
      (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith [hu.1]) (by linarith)))).trans
      hx1
  have hdiv_gq2 : |divRadius (fun s ↦ metricG K₂ u s - metricQ K₂ u s) r / 2| ≤
      estC1 ε * M ^ 2 / 2 := by
    have hnn := sub_nonneg.mpr
      (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hK2 hu.1) hr)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [divRadius_zero, zero_div, abs_zero]; positivity
    · rw [divRadius_of_ne_zero hr_pos.ne', abs_div, abs_div,
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos hr_pos, abs_of_nonneg hnn]
      have hgq := metricG_sub_metricQ_le hε₀ hε₁ hK2 hu.1 hr
      have hxsq : xNorm ε K₂ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε _) hx2 2
      have hu1 : 1 ≤ (1 + u) ^ (2 * ε + 1) := Real.one_le_rpow (by linarith [hu.1]) (by positivity)
      have h1 : metricG K₂ u r - metricQ K₂ u r ≤ estC1 ε * M ^ 2 * r :=
        hgq.trans ((div_le_self (by positivity) hu1).trans (by gcongr))
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hr_pos.le)
        zero_le_two).trans_eq (by field_simp [hr_pos.ne'])
  have hdiff_k1 : |K₁ u r - radialAvg (K₁ u) r| ≤ estC ε * M := by
    have hur : 0 < 1 + u + r := by linarith [hu.1]
    have hur1 : r ≤ (1 + u + r) ^ (1 + ε) :=
      (by linarith [hu.1] : r ≤ 1 + u + r).trans
        ((Real.rpow_one (1 + u + r)).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1]) (by linarith)))
    have h0 : |K₁ u r - radialAvg (K₁ u) r| ≤ estC ε * M * r / (1 + u + r) ^ (1 + ε) :=
      (abs_sub_radialAvg_le hε₀ hε₁ hK1 hu.1 hr).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 hc) hr)
          (Real.rpow_nonneg hur.le _))
    refine h0.trans ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hur _)]
    exact mul_le_mul_of_nonneg_left hur1 (by positivity)
  rw [solDiffSource_def]
  have ht1 : |((metricQ K₂ u r - metricQ K₁ u r) / 2) * derivWithin (K₁ u) (Ici 0) r| ≤
      (8 * Real.pi * estC ε * M ^ 2 / ε) * D := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    exact (mul_le_mul (div_le_div_of_nonneg_right hq_diff zero_le_two) hdr_k1 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have ht2 : |(divRadius (fun s ↦ metricG K₂ u s - metricQ K₂ u s) r / 2) *
      (radialAvg (K₂ u) r - radialAvg (K₁ u) r)| ≤ (estC1 ε * M ^ 2 / 2) * D := by
    rw [abs_mul]
    exact mul_le_mul hdiv_gq2 (havg_diff r hr) (abs_nonneg _) (by positivity)
  have ht3 : |(divRadius (fun s ↦ (metricG K₂ u s - metricQ K₂ u s) -
      (metricG K₁ u s - metricQ K₁ u s)) r / 2) * (K₁ u r - radialAvg (K₁ u) r)| ≤
      ((1 / 4) * (16 * Real.pi * estC ε * M + 64 * Real.pi ^ 2 * estC ε ^ 3 * M ^ 3 / ε) *
        (estC ε * M)) * D := by
    rw [abs_mul]
    exact (mul_le_mul hdiv_diff hdiff_k1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)
    ).trans_eq (by dsimp [slabSourceConst]; ring)

private lemma slab_uniqueness_inSpaceX {ε M T : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK1 : InSpaceX ε K₁) (hK2 : InSpaceX ε K₂)
    (hx1 : xNorm ε K₁ ≤ M) (hx2 : xNorm ε K₂ ≤ M)
    (hsol1 : IsReducedESFSolution K₁) (hsol2 : IsReducedESFSolution K₂)
    (hinit : ∀ r ≥ 0, K₁ 0 r = K₂ 0 r)
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / (2 * (slabSourceConst ε M * charSepConst ε M + 1))) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ r ≥ 0, K₂ u r = K₁ u r := by
  have hM : 0 ≤ M := (xNorm_nonneg ε K₁).trans hx1
  have hCF := slabSourceConst_nonneg hε₀ hε₁ hM
  have hsep : 0 ≤ charSepConst ε M := zero_le_one.trans (one_le_charSepConst hε₀ hε₁ M)
  have hbdd := (slab_diff_metric_and_source_le hε₀ hε₁ hK1 hK2 hx1 hx2 hT0
    ⟨le_rfl, hT0⟩ le_rfl).1
  let D := slabDiffNorm K₁ K₂ T
  have hD_nn : 0 ≤ D :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT0⟩, 0, le_rfl, rfl⟩)
  have hpt : ∀ u₁ ∈ Icc (0 : ℝ) T, ∀ r₁ ≥ 0, |K₂ u₁ r₁ - K₁ u₁ r₁| ≤ (1 / 2) * D := by
    intro u₁ hu₁ r₁ hr₁
    have hdiff_c1 : ContDiffOn ℝ 1 (uncurry (K₂ - K₁)) (Ici 0 ×ˢ Ici 0) :=
      (hK2.1.sub hK1.1).congr fun _ _ ↦ rfl
    have hsol_eq := transport_eq_char_integral hε₀ hε₁ hK2 hdiff_c1
      (continuousOn_solDiffSource hε₀ hε₁ hK1 hK2)
      (fun u hu r hr ↦ reducedESFSolution_diff_eq hsol1 hsol2 hu hr) hu₁.1 hr₁
    have h0_eq : (K₂ - K₁) 0 (incomingChar K₂ u₁ r₁ 0) = 0 := by
      have hχ0 := incomingChar_nonneg hε₀ hε₁ hK2 le_rfl hu₁.1 hr₁
      simp [Pi.sub_apply, hinit _ hχ0]
    rw [h0_eq, zero_mul, zero_add] at hsol_eq
    have hsol_abs : |K₂ u₁ r₁ - K₁ u₁ r₁| = |∫ u in (0 : ℝ)..u₁,
        solDiffSource K₁ K₂ u (incomingChar K₂ u₁ r₁ u) *
          Real.exp (∫ θ in u..u₁, charCoeffP K₂ θ (incomingChar K₂ u₁ r₁ θ))| :=
      congrArg abs hsol_eq
    have hχ_c : Continuous (fun u ↦ incomingChar K₂ u₁ r₁ u) :=
      continuous_incomingChar_comp hε₀ hε₁ hK2 continuous_const continuous_const continuous_id
    have hS_c : ContinuousOn (fun u ↦ solDiffSource K₁ K₂ u (incomingChar K₂ u₁ r₁ u) *
        Real.exp (∫ θ in u..u₁, charCoeffP K₂ θ (incomingChar K₂ u₁ r₁ θ))) (Icc 0 u₁) :=
      ((continuousOn_solDiffSource hε₀ hε₁ hK1 hK2).comp
        ((continuous_id.prodMk hχ_c).continuousOn (s := Icc 0 u₁)) fun u hu ↦
          ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hK2 hu.1 hu.2 hr₁⟩).mul
        (continuousOn_exp_integral_charCoeffP hε₀ hε₁ hK2 (u₁ := u₁) hr₁ 1 |>.congr
          fun _ _ ↦ by simp)
    have hint_le := (intervalIntegral.abs_integral_le_integral_abs hu₁.1).trans <|
      intervalIntegral.integral_mono_on hu₁.1 (hS_c.abs.intervalIntegrable_of_Icc hu₁.1)
        (intervalIntegrable_const (μ := volume) (c := slabSourceConst ε M * D * charSepConst ε M))
        fun u hu ↦ by
          have hχu := incomingChar_nonneg hε₀ hε₁ hK2 hu.1 hu.2 hr₁
          have hs_bd := (slab_diff_metric_and_source_le hε₀ hε₁ hK1 hK2 hx1 hx2 hT0
            ⟨hu.1, hu.2.trans hu₁.2⟩ hχu).2
          have hexp : Real.exp (∫ θ in u..u₁, charCoeffP K₂ θ (incomingChar K₂ u₁ r₁ θ)) ≤
              charSepConst ε M := by
            have he0 := exp_integral_charCoeffP_le hε₀ hε₁ hK2 hx2 hu.1 hu.2 hr₁
            rwa [← diffConstC1_eq_estC1, ← charSepConst_def] at he0
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul hs_bd hexp (Real.exp_pos _).le (by positivity)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    rw [hsol_abs]
    have hu_pos : 0 ≤ slabSourceConst ε M * D * charSepConst ε M := by positivity
    have h1 : u₁ * (slabSourceConst ε M * D * charSepConst ε M) ≤
        T * (slabSourceConst ε M * charSepConst ε M) * D := by
      calc u₁ * (slabSourceConst ε M * D * charSepConst ε M)
          ≤ T * (slabSourceConst ε M * D * charSepConst ε M) :=
            mul_le_mul_of_nonneg_right hu₁.2 hu_pos
        _ = T * (slabSourceConst ε M * charSepConst ε M) * D := by ring
    have h2 : T * (slabSourceConst ε M * charSepConst ε M) ≤ 1 / 2 := by
      have hden_pos : 0 < slabSourceConst ε M * charSepConst ε M + 1 := by positivity
      calc T * (slabSourceConst ε M * charSepConst ε M)
          ≤ (1 / (2 * (slabSourceConst ε M * charSepConst ε M + 1))) *
              (slabSourceConst ε M * charSepConst ε M + 1) :=
            mul_le_mul hT (by linarith) (by positivity) (by positivity)
        _ = 1 / 2 := by field_simp [hden_pos.ne']
    exact hint_le.trans (h1.trans (mul_le_mul_of_nonneg_right h2 hD_nn))
  have hD_le : D ≤ (1 / 2) * D :=
    csSup_le ⟨|K₂ 0 0 - K₁ 0 0|, 0, ⟨le_rfl, hT0⟩, 0, le_rfl, rfl⟩
      fun _ ⟨u', hu', r', hr', hv⟩ ↦ hv ▸ hpt u' hu' r' hr'
  have hD0 : D = 0 := by linarith
  intro u hu r hr
  have hab : |K₂ u r - K₁ u r| ≤ 0 := hD0 ▸ le_csSup hbdd ⟨u, hu, r, hr, rfl⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hab (abs_nonneg _)))

/-- Time-shifted field `(u, r) ↦ K (u₀ + u) r`. -/
noncomputable def shiftSol (u₀ : ℝ) (K : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ := K (u₀ + u) r

/-- Unconditional defining equation for `shiftSol`. -/
theorem shiftSol_def (u₀ : ℝ) (K : ℝ → ℝ → ℝ) (u r : ℝ) :
    shiftSol u₀ K u r = K (u₀ + u) r := by rw [shiftSol]

/-- Shifting forward in retarded time `u₀ ≥ 0` preserves `InSpaceX ε` without increasing `xNorm`. -/
theorem inSpaceX_shiftSol {ε u₀ : ℝ} (hε₀ : 0 < ε) (hu₀ : 0 ≤ u₀)
    {K : ℝ → ℝ → ℝ} (hK : InSpaceX ε K) :
    InSpaceX ε (shiftSol u₀ K) ∧ xNorm ε (shiftSol u₀ K) ≤ xNorm ε K := by
  have hshift_c1 : ContDiffOn ℝ 1 (uncurry (shiftSol u₀ K)) (Ici 0 ×ˢ Ici 0) :=
    hK.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨add_nonneg hu₀ hp.1, hp.2⟩
  have hpt : ∀ u ≥ 0, ∀ r ≥ 0, xPointwise ε (shiftSol u₀ K) u r ≤ xNorm ε K := fun u hu r hr ↦ by
    have hdr : derivWithin (shiftSol u₀ K u) (Ici 0) r = derivWithin (K (u₀ + u)) (Ici 0) r := rfl
    have h1 : (1 + u + r) ^ ε ≤ (1 + (u₀ + u) + r) ^ ε :=
      Real.rpow_le_rpow (by linarith) (by linarith) hε₀.le
    have h2 : (1 + u + r) ^ (1 + ε) ≤ (1 + (u₀ + u) + r) ^ (1 + ε) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    rw [xPointwise_def, shiftSol_def, hdr]
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))).trans ?_
    exact le_csSup hK.2 ⟨u₀ + u, add_nonneg hu₀ hu, r, hr, rfl⟩
  refine ⟨⟨hshift_c1, ⟨xNorm ε K, fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt u hu r hr⟩⟩, ?_⟩
  exact csSup_le ⟨xPointwise ε (shiftSol u₀ K) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩
    fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt u hu r hr

/-- Shifting forward in retarded time `u₀ ≥ 0` preserves `IsReducedESFSolution`. -/
theorem isReducedESFSolution_shiftSol {ε u₀ : ℝ} (hu₀ : 0 ≤ u₀)
    {K : ℝ → ℝ → ℝ} (hK : InSpaceX ε K) (hsol : IsReducedESFSolution K) :
    IsReducedESFSolution (shiftSol u₀ K) := by
  have hshift_c1 : ContDiffOn ℝ 1 (uncurry (shiftSol u₀ K)) (Ici 0 ×ˢ Ici 0) :=
    hK.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨add_nonneg hu₀ hp.1, hp.2⟩
  have hmi_fun (u : ℝ) : metricIntegrand (shiftSol u₀ K) u = metricIntegrand K (u₀ + u) := rfl
  have hg_fun (u : ℝ) : metricG (shiftSol u₀ K) u = metricG K (u₀ + u) := rfl
  have hq_fun (u : ℝ) : metricQ (shiftSol u₀ K) u = metricQ K (u₀ + u) := rfl
  refine ⟨hshift_c1, fun u hu ↦ ?_, fun u hu r hr ↦ ?_⟩
  · rw [hmi_fun u]
    exact hsol.2.1 (u₀ + u) (add_nonneg hu₀ hu)
  · have hdu : derivWithin (fun u' ↦ shiftSol u₀ K u' r) (Ici 0) u =
        derivWithin (fun t ↦ K t r) (Ici 0) (u₀ + u) := by
      have hpu := (partialUR_hasDerivWithinAt_and_continuousOn hK.1).1 (u₀ + u)
        (add_nonneg hu₀ hu) r hr
      have ha : HasDerivWithinAt (fun u' : ℝ ↦ u₀ + u') 1 (Ici 0) u := by
        simpa using ((hasDerivAt_id u).const_add u₀).hasDerivWithinAt
      exact ((hpu.comp u ha fun u' hu' ↦ add_nonneg hu₀ hu').congr_deriv (mul_one _)).derivWithin
        (uniqueDiffOn_Ici 0 u hu)
    have hpde := hsol.2.2 (u₀ + u) (add_nonneg hu₀ hu) r hr
    rw [incomingDeriv_def] at hpde ⊢
    have hs_fun : shiftSol u₀ K u = K (u₀ + u) := rfl
    rw [hdu, hs_fun, hg_fun u, hq_fun u]
    exact hpde

/-- **Global uniqueness in `InSpaceX ε`**: any two classical solutions `K₁, K₂ ∈ InSpaceX ε` of
`IsReducedESFSolution` sharing initial data on `{0} × [0, ∞)` agree identically on `[0, ∞)²`. -/
theorem global_uniqueness_inSpaceX {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK1 : InSpaceX ε K₁) (hK2 : InSpaceX ε K₂)
    (hsol1 : IsReducedESFSolution K₁) (hsol2 : IsReducedESFSolution K₂)
    (hinit : ∀ r ≥ 0, K₁ 0 r = K₂ 0 r) :
    ∀ u ≥ 0, ∀ r ≥ 0, K₁ u r = K₂ u r := by
  let M : ℝ := max (xNorm ε K₁) (xNorm ε K₂)
  have hx1 : xNorm ε K₁ ≤ M := le_max_left _ _
  have hx2 : xNorm ε K₂ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (xNorm_nonneg ε K₁).trans hx1
  have hCF := slabSourceConst_nonneg hε₀ hε₁ hM
  have hsep : 0 ≤ charSepConst ε M := zero_le_one.trans (one_le_charSepConst hε₀ hε₁ M)
  let T : ℝ := 1 / (2 * (slabSourceConst ε M * charSepConst ε M + 1))
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hind : ∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) (k * T), ∀ r ≥ 0, K₂ u r = K₁ u r := by
    intro k
    induction k with
    | zero =>
      intro u hu r hr
      simp only [Nat.cast_zero, zero_mul, mem_Icc] at hu
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      subst hu0; exact (hinit r hr).symm
    | succ k ih =>
      intro u hu r hr
      by_cases huk : u ≤ k * T
      · exact ih u ⟨hu.1, huk⟩ r hr
      · push Not at huk
        let u₀ : ℝ := k * T
        have hu₀ : 0 ≤ u₀ := mul_nonneg (Nat.cast_nonneg k) hT_pos.le
        obtain ⟨hs1, hxn1⟩ := inSpaceX_shiftSol hε₀ hu₀ hK1
        obtain ⟨hs2, hxn2⟩ := inSpaceX_shiftSol hε₀ hu₀ hK2
        have hsol_s1 := isReducedESFSolution_shiftSol hu₀ hK1 hsol1
        have hsol_s2 := isReducedESFSolution_shiftSol hu₀ hK2 hsol2
        have hinit_s : ∀ r' ≥ 0, shiftSol u₀ K₁ 0 r' = shiftSol u₀ K₂ 0 r' := fun r' hr' ↦ by
          simpa [shiftSol_def] using (ih u₀ ⟨hu₀, le_rfl⟩ r' hr').symm
        have hslab := slab_uniqueness_inSpaceX hε₀ hε₁ hs1 hs2 (hxn1.trans hx1) (hxn2.trans hx2)
          hsol_s1 hsol_s2 hinit_s hT_pos.le le_rfl
        have hsub_u : u - u₀ ∈ Icc (0 : ℝ) T := ⟨by linarith, by
          have : ((k + 1 : ℕ) : ℝ) * T = u₀ + T := by push_cast; dsimp [u₀]; ring
          linarith [hu.2]⟩
        simpa [shiftSol, add_sub_cancel] using hslab (u - u₀) hsub_u r hr
  intro u hu r hr
  obtain ⟨k, hk⟩ := exists_nat_gt (u / T)
  have huk : u ≤ k * T := ((div_lt_iff₀ hT_pos).mp hk).le
  exact (hind k u ⟨hu, huk⟩ r hr).symm

/-! ### Scaling invariance (`a > 0`) -/

/-- Rescaled initial data `r ↦ h₀ (a * r)` at scale `a > 0`. -/
noncomputable def rescaleInit (a : ℝ) (h₀ : ℝ → ℝ) (r : ℝ) : ℝ := h₀ (a * r)

/-- Unconditional defining equation for `rescaleInit`. -/
theorem rescaleInit_def (a : ℝ) (h₀ : ℝ → ℝ) (r : ℝ) :
    rescaleInit a h₀ r = h₀ (a * r) := by rw [rescaleInit]

/-- Rescaled spacetime field `(u, r) ↦ h (u / a) (r / a)` at scale `a > 0`. -/
noncomputable def rescaleSol (a : ℝ) (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ := h (u / a) (r / a)

/-- Unconditional defining equation for `rescaleSol`. -/
theorem rescaleSol_def (a : ℝ) (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    rescaleSol a h u r = h (u / a) (r / a) := by rw [rescaleSol]

/-- `C¹` regularity on `[0, ∞)` is preserved by `rescaleInit a` (`a > 0`). -/
theorem contDiffOn_rescaleInit {a : ℝ} {h₀ : ℝ → ℝ}
    (ha : 0 < a) (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) :
    ContDiffOn ℝ 1 (rescaleInit a h₀) (Ici 0) :=
  (hh₀.comp ((contDiff_const.mul contDiff_id).of_le le_top).contDiffOn
    fun _ hr ↦ mul_nonneg ha.le hr).congr fun _ _ ↦ rescaleInit_def a h₀ _

/-- Exact scale-`1` initial-norm invariance under `rescaleInit a` (`a > 0`):
`‖r ↦ h₀ (a r)‖_{X, 1} = ‖h₀‖_{X, a}`. -/
theorem initScaleNorm_rescaleInit_one_eq {ε a : ℝ} {h₀ : ℝ → ℝ}
    (ha : 0 < a) (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) :
    (BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ a r } ↔
      BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε (rescaleInit a h₀) 1 r }) ∧
      initScaleNorm ε (rescaleInit a h₀) 1 = initScaleNorm ε h₀ a := by
  have hderiv : ∀ r ≥ 0,
      derivWithin (rescaleInit a h₀) (Ici 0) r = a * derivWithin h₀ (Ici 0) (a * r) := by
    intro r hr
    have hg : HasDerivWithinAt (fun r' ↦ a * r') a (Ici 0) r := by
      simpa using ((hasDerivAt_id r).const_mul a).hasDerivWithinAt
    have hf : HasDerivWithinAt h₀ (derivWithin h₀ (Ici 0) (a * r)) (Ici 0) (a * r) :=
      (hh₀.differentiableOn one_ne_zero _ (mul_nonneg ha.le hr)).hasDerivWithinAt
    have hcomp := hf.comp r hg fun r' hr' ↦ mul_nonneg ha.le hr'
    have hcomp' : HasDerivWithinAt (rescaleInit a h₀) (derivWithin h₀ (Ici 0) (a * r) * a)
        (Ici 0) r :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rescaleInit_def a h₀ _)
        (rescaleInit_def a h₀ _)
    rw [hcomp'.derivWithin (uniqueDiffOn_Ici 0 r hr), mul_comm]
  have hset : { v | ∃ r ≥ 0, v = initSlicePointwise ε (rescaleInit a h₀) 1 r } =
      { v | ∃ s ≥ 0, v = initSlicePointwise ε h₀ a s } := by
    ext v; constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨a * r, mul_nonneg ha.le hr, ?_⟩
      simp only [initSlicePointwise_def, rescaleInit_def, hderiv r hr, div_one, one_mul]
      have har : a * r / a = r := mul_div_cancel_left₀ r ha.ne'
      rw [har]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / a, div_nonneg hs ha.le, ?_⟩
      have hsa : a * (s / a) = s := mul_div_cancel₀ s ha.ne'
      simp only [initSlicePointwise_def, rescaleInit_def, hderiv (s / a) (div_nonneg hs ha.le),
        div_one, one_mul, hsa]
  rw [initScaleNorm_def, initScaleNorm_def, hset]
  exact ⟨Iff.rfl, rfl⟩

/-- Scaling covariance of `radialAvg`, `metricIntegrand`, `metricG`, and `metricQ` under
`rescaleSol a` (`a > 0`). -/
theorem metricG_and_metricQ_rescaleSol {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ → ℝ}
    (hsol : IsReducedESFSolution h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    radialAvg (rescaleSol a h u) r = radialAvg (h (u / a)) (r / a) ∧
      metricIntegrand (rescaleSol a h) u r = (1 / a) * metricIntegrand h (u / a) (r / a) ∧
      IntegrableOn (metricIntegrand (rescaleSol a h) u) (Ioi 0) ∧
      metricG (rescaleSol a h) u r = metricG h (u / a) (r / a) ∧
      metricQ (rescaleSol a h) u r = metricQ h (u / a) (r / a) := by
  have hua : 0 ≤ u / a := div_nonneg hu ha.le
  have havg_scale : ∀ s ≥ 0, radialAvg (rescaleSol a h u) s = radialAvg (h (u / a)) (s / a) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [rescaleSol_def]
    · rw [radialAvg_of_ne_zero hs_pos.ne', radialAvg_of_ne_zero (div_pos hs_pos ha).ne']
      have hint : (∫ s' in (0 : ℝ)..s, rescaleSol a h u s') =
          a * ∫ τ in (0 : ℝ)..(s / a), h (u / a) τ := by
        have hcomp := intervalIntegral.integral_comp_mul_left (f := fun τ ↦ h (u / a) τ)
          (inv_pos.mpr ha).ne' (a := 0) (b := s)
        rw [mul_zero, inv_inv, smul_eq_mul, inv_mul_eq_div] at hcomp
        have hcon : (∫ s' in (0 : ℝ)..s, rescaleSol a h u s') =
            ∫ s' in (0 : ℝ)..s, h (u / a) (a⁻¹ * s') :=
          intervalIntegral.integral_congr fun s' _ ↦ by
            rw [rescaleSol_def, show s' / a = a⁻¹ * s' from div_eq_inv_mul s' a]
        rw [hcon, hcomp]
      rw [hint]
      field_simp [ha.ne', hs_pos.ne']
  have hmi_scale : ∀ s ≥ 0,
      metricIntegrand (rescaleSol a h) u s = (1 / a) * metricIntegrand h (u / a) (s / a) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [metricIntegrand_def]
    · rw [metricIntegrand_def, metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne',
        divRadius_of_ne_zero (div_pos hs_pos ha).ne', havg_scale s hs, rescaleSol_def]
      field_simp [ha.ne', hs_pos.ne']
  have hint_orig := hsol.2.1 (u / a) hua
  have hmeas_scale : IntegrableOn (metricIntegrand (rescaleSol a h) u) (Ioi 0) := by
    have hcomp : IntegrableOn (fun s ↦ (1 / a) * metricIntegrand h (u / a) (a⁻¹ * s)) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_left_iff (metricIntegrand h (u / a)) 0
        (inv_pos.mpr ha)).mpr (by simpa [mul_zero] using hint_orig)).const_mul (1 / a)
    exact hcomp.congr_fun (fun s hs ↦ by
      rw [hmi_scale s (mem_Ioi.mp hs).le, show s / a = a⁻¹ * s from div_eq_inv_mul s a])
      measurableSet_Ioi
  have hg_scale : ∀ s ≥ 0, metricG (rescaleSol a h) u s = metricG h (u / a) (s / a) := by
    intro s hs
    have hint_eq : (∫ x in Ioi s, metricIntegrand (rescaleSol a h) u x) =
        ∫ x in Ioi (s / a), metricIntegrand h (u / a) x := by
      have hcon : (∫ x in Ioi s, metricIntegrand (rescaleSol a h) u x) =
          ∫ x in Ioi s, (1 / a) * metricIntegrand h (u / a) (a⁻¹ * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          rw [hmi_scale x (hs.trans (mem_Ioi.mp hx).le),
            show x / a = a⁻¹ * x from div_eq_inv_mul x a]
      rw [hcon, integral_const_mul,
        integral_comp_mul_left_Ioi (metricIntegrand h (u / a)) s (inv_pos.mpr ha),
        smul_eq_mul, inv_inv, one_div, inv_mul_cancel_left₀ ha.ne', inv_mul_eq_div]
    rw [metricG_def, metricG_def, hint_eq]
  have hq_scale : metricQ (rescaleSol a h) u r = metricQ h (u / a) (r / a) := by
    rw [metricQ_def, metricQ_def]
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simpa [zero_div, radialAvg_zero] using hg_scale 0 le_rfl
    · rw [radialAvg_of_ne_zero hr_pos.ne', radialAvg_of_ne_zero (div_pos hr_pos ha).ne']
      have hcon : (∫ s in (0 : ℝ)..r, metricG (rescaleSol a h) u s) =
          ∫ s in (0 : ℝ)..r, metricG h (u / a) (a⁻¹ * s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr_pos.le] at hs
        rw [hg_scale s hs.1, show s / a = a⁻¹ * s from div_eq_inv_mul s a]
      have hcomp := intervalIntegral.integral_comp_mul_left (f := fun τ ↦ metricG h (u / a) τ)
        (inv_pos.mpr ha).ne' (a := 0) (b := r)
      rw [mul_zero, inv_inv, smul_eq_mul, inv_mul_eq_div] at hcomp
      rw [hcon, hcomp]
      field_simp [ha.ne', hr_pos.ne']
  exact ⟨havg_scale r hr, hmi_scale r hr, hmeas_scale, hg_scale r hr, hq_scale⟩

/-- Scaling invariance of `IsReducedESFSolution`: for `a > 0`, `rescaleSol a h` solves
`IsReducedESFSolution` whenever `h` does. -/
theorem isReducedESFSolution_rescaleSol {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ → ℝ}
    (hsol : IsReducedESFSolution h) :
    IsReducedESFSolution (rescaleSol a h) := by
  have hc1 : ContDiffOn ℝ 1 (uncurry (rescaleSol a h)) (Ici 0 ×ˢ Ici 0) :=
    (hsol.1.comp ((contDiff_fst.div_const a).prodMk (contDiff_snd.div_const a) |>.of_le
      le_top).contDiffOn (s := Ici 0 ×ˢ Ici 0)
      fun p hp ↦ ⟨div_nonneg hp.1 ha.le, div_nonneg hp.2 ha.le⟩).congr
      fun _ _ ↦ rescaleSol_def a h _ _
  refine ⟨hc1, fun u hu ↦ (metricG_and_metricQ_rescaleSol ha hsol hu le_rfl).2.2.1,
    fun u hu r hr ↦ ?_⟩
  have hua : 0 ≤ u / a := div_nonneg hu ha.le
  have hra : 0 ≤ r / a := div_nonneg hr ha.le
  have hdu : derivWithin (fun u' ↦ rescaleSol a h u' r) (Ici 0) u =
      a⁻¹ * derivWithin (fun t ↦ h t (r / a)) (Ici 0) (u / a) := by
    have h1 : ContDiffOn ℝ 1 (fun t ↦ h t (r / a)) (Ici 0) :=
      hsol.1.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
        fun _ ht ↦ ⟨ht, hra⟩
    have hd : HasDerivWithinAt (fun t ↦ h t (r / a))
        (derivWithin (fun t ↦ h t (r / a)) (Ici 0) (u / a)) (Ici 0) (u / a) :=
      (h1.differentiableOn one_ne_zero _ hua).hasDerivWithinAt
    have hg : HasDerivWithinAt (fun u' : ℝ ↦ u' / a) a⁻¹ (Ici 0) u := by
      simpa [div_eq_inv_mul] using ((hasDerivAt_id u).div_const a).hasDerivWithinAt
    have hcomp := hd.comp u hg fun u' hu' ↦ div_nonneg hu' ha.le
    have hcomp' : HasDerivWithinAt (fun u' ↦ rescaleSol a h u' r)
        (derivWithin (fun t ↦ h t (r / a)) (Ici 0) (u / a) * a⁻¹) (Ici 0) u :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rescaleSol_def a h _ _)
        (rescaleSol_def a h _ _)
    rw [hcomp'.derivWithin (uniqueDiffOn_Ici 0 u hu), mul_comm]
  have hdr : derivWithin (rescaleSol a h u) (Ici 0) r =
      a⁻¹ * derivWithin (h (u / a)) (Ici 0) (r / a) := by
    have h1 : ContDiffOn ℝ 1 (h (u / a)) (Ici 0) :=
      hsol.1.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn
        fun _ hs ↦ ⟨hua, hs⟩
    have hd : HasDerivWithinAt (h (u / a))
        (derivWithin (h (u / a)) (Ici 0) (r / a)) (Ici 0) (r / a) :=
      (h1.differentiableOn one_ne_zero _ hra).hasDerivWithinAt
    have hg : HasDerivWithinAt (fun r' : ℝ ↦ r' / a) a⁻¹ (Ici 0) r := by
      simpa [div_eq_inv_mul] using ((hasDerivAt_id r).div_const a).hasDerivWithinAt
    have hcomp := hd.comp r hg fun r' hr' ↦ div_nonneg hr' ha.le
    have hcomp' : HasDerivWithinAt (rescaleSol a h u)
        (derivWithin (h (u / a)) (Ici 0) (r / a) * a⁻¹) (Ici 0) r :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rescaleSol_def a h _ _)
        (rescaleSol_def a h _ _)
    rw [hcomp'.derivWithin (uniqueDiffOn_Ici 0 r hr), mul_comm]
  have hdiv : divRadius (fun s ↦ metricG (rescaleSol a h) u s -
      metricQ (rescaleSol a h) u s) r =
      a⁻¹ * divRadius (fun s ↦ metricG h (u / a) s - metricQ h (u / a) s) (r / a) := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [divRadius_zero]
    · have hm := metricG_and_metricQ_rescaleSol ha hsol hu hr
      rw [divRadius_of_ne_zero hr_pos.ne', divRadius_of_ne_zero (div_pos hr_pos ha).ne',
        hm.2.2.2.1, hm.2.2.2.2]
      field_simp [ha.ne']
  have hm := metricG_and_metricQ_rescaleSol ha hsol hu hr
  have hpde := hsol.2.2 (u / a) hua (r / a) hra
  rw [incomingDeriv_def] at hpde ⊢
  rw [hdu, hdr, hm.2.2.2.2, hdiv, hm.1, rescaleSol_def]
  linear_combination a⁻¹ * hpde

/-- Rescaling `(u, r) ↦ h (u / a, r / a)` (`a > 0`) preserves membership in `InSpaceX ε`. -/
theorem inSpaceX_rescaleSol {ε a : ℝ} (hε₀ : 0 < ε) (ha : 0 < a) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) :
    InSpaceX ε (rescaleSol a h) ∧
      xNorm ε (rescaleSol a h) ≤ max (a ^ ε) (max 1 a⁻¹) * xNorm ε h := by
  have hc1 : ContDiffOn ℝ 1 (uncurry (rescaleSol a h)) (Ici 0 ×ˢ Ici 0) :=
    (hh.1.comp ((contDiff_fst.div_const a).prodMk (contDiff_snd.div_const a) |>.of_le
      le_top).contDiffOn (s := Ici 0 ×ˢ Ici 0)
      fun p hp ↦ ⟨div_nonneg hp.1 ha.le, div_nonneg hp.2 ha.le⟩).congr
      fun _ _ ↦ rescaleSol_def a h _ _
  let K : ℝ := max (a ^ ε) (max 1 a⁻¹)
  have hK_ge1 : 1 ≤ K := (le_max_left 1 a⁻¹).trans (le_max_right _ _)
  have hK_ge_inv : a⁻¹ ≤ K := (le_max_right 1 a⁻¹).trans (le_max_right _ _)
  have hK_ge_pow : a ^ ε ≤ K := le_max_left _ _
  have hpt : ∀ u ≥ 0, ∀ r ≥ 0, xPointwise ε (rescaleSol a h) u r ≤ K * xNorm ε h := by
    intro u hu r hr
    have hua : 0 ≤ u / a := div_nonneg hu ha.le
    have hra : 0 ≤ r / a := div_nonneg hr ha.le
    have hdr : derivWithin (rescaleSol a h u) (Ici 0) r =
        a⁻¹ * derivWithin (h (u / a)) (Ici 0) (r / a) := by
      have h1 : ContDiffOn ℝ 1 (h (u / a)) (Ici 0) := contDiffOn_slice_of_inSpaceX hh hua
      have hd : HasDerivWithinAt (h (u / a))
          (derivWithin (h (u / a)) (Ici 0) (r / a)) (Ici 0) (r / a) :=
        (h1.differentiableOn one_ne_zero _ hra).hasDerivWithinAt
      have hg : HasDerivWithinAt (fun r' : ℝ ↦ r' / a) a⁻¹ (Ici 0) r := by
        simpa [div_eq_inv_mul] using ((hasDerivAt_id r).div_const a).hasDerivWithinAt
      have hcomp := hd.comp r hg fun r' hr' ↦ div_nonneg hr' ha.le
      have hcomp' : HasDerivWithinAt (rescaleSol a h u)
          (derivWithin (h (u / a)) (Ici 0) (r / a) * a⁻¹) (Ici 0) r :=
        hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rescaleSol_def a h _ _)
          (rescaleSol_def a h _ _)
      rw [hcomp'.derivWithin (uniqueDiffOn_Ici 0 r hr), mul_comm]
    have hpow1 : (1 + u + r) ^ ε ≤ K * (1 + u / a + r / a) ^ ε := by
      rcases le_or_gt a 1 with ha1 | ha1
      · have hle : 1 + u + r ≤ 1 + u / a + r / a := by
          have : (u + r) / a ≥ u + r := by
            rw [ge_iff_le, le_div_iff₀ ha]; nlinarith
          linarith [show u / a + r / a = (u + r) / a from by ring]
        calc (1 + u + r) ^ ε ≤ (1 + u / a + r / a) ^ ε :=
              Real.rpow_le_rpow (by linarith) hle hε₀.le
          _ = 1 * (1 + u / a + r / a) ^ ε := (one_mul _).symm
          _ ≤ K * (1 + u / a + r / a) ^ ε :=
              mul_le_mul_of_nonneg_right hK_ge1 (Real.rpow_nonneg (by linarith) _)
      · have hle : 1 + u + r ≤ a * (1 + u / a + r / a) := by
          have hrew : a * (1 + u / a + r / a) = a + u + r := by field_simp [ha.ne']
          linarith
        calc (1 + u + r) ^ ε ≤ (a * (1 + u / a + r / a)) ^ ε :=
              Real.rpow_le_rpow (by linarith) hle hε₀.le
          _ = a ^ ε * (1 + u / a + r / a) ^ ε :=
              Real.mul_rpow ha.le (by linarith)
          _ ≤ K * (1 + u / a + r / a) ^ ε :=
              mul_le_mul_of_nonneg_right hK_ge_pow (Real.rpow_nonneg (by linarith) _)
    have hpow2 : (1 + u + r) ^ (1 + ε) * |a⁻¹| ≤ K * (1 + u / a + r / a) ^ (1 + ε) := by
      rw [abs_of_pos (inv_pos.mpr ha)]
      rcases le_or_gt a 1 with ha1 | ha1
      · have hle : 1 + u + r ≤ 1 + u / a + r / a := by
          have : (u + r) / a ≥ u + r := by
            rw [ge_iff_le, le_div_iff₀ ha]; nlinarith
          linarith [show u / a + r / a = (u + r) / a from by ring]
        calc (1 + u + r) ^ (1 + ε) * a⁻¹
            ≤ (1 + u / a + r / a) ^ (1 + ε) * a⁻¹ :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hle (by linarith))
                (inv_pos.mpr ha).le
          _ = a⁻¹ * (1 + u / a + r / a) ^ (1 + ε) := mul_comm _ _
          _ ≤ K * (1 + u / a + r / a) ^ (1 + ε) :=
              mul_le_mul_of_nonneg_right hK_ge_inv (Real.rpow_nonneg (by linarith) _)
      · have hle : 1 + u + r ≤ a * (1 + u / a + r / a) := by
          have hrew : a * (1 + u / a + r / a) = a + u + r := by field_simp [ha.ne']
          linarith
        have ha_exp : a ^ (1 + ε) * a⁻¹ = a ^ ε := by
          rw [add_comm 1 ε, Real.rpow_add ha, Real.rpow_one]
          field_simp [ha.ne']
        calc (1 + u + r) ^ (1 + ε) * a⁻¹
            ≤ (a * (1 + u / a + r / a)) ^ (1 + ε) * a⁻¹ :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hle (by linarith))
                (inv_pos.mpr ha).le
          _ = (a ^ (1 + ε) * (1 + u / a + r / a) ^ (1 + ε)) * a⁻¹ := by
              rw [Real.mul_rpow ha.le (by linarith)]
          _ = a ^ ε * (1 + u / a + r / a) ^ (1 + ε) := by
              rw [mul_right_comm, ha_exp]
          _ ≤ K * (1 + u / a + r / a) ^ (1 + ε) :=
              mul_le_mul_of_nonneg_right hK_ge_pow (Real.rpow_nonneg (by linarith) _)
    rw [xPointwise_def, rescaleSol_def, hdr, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hpow1 (abs_nonneg (h (u / a) (r / a)))
    have h2 := mul_le_mul_of_nonneg_right hpow2
      (abs_nonneg (derivWithin (h (u / a)) (Ici 0) (r / a)))
    have hxp : xPointwise ε h (u / a) (r / a) ≤ xNorm ε h :=
      le_csSup hh.2 ⟨u / a, hua, r / a, hra, rfl⟩
    calc (1 + u + r) ^ ε * |h (u / a) (r / a)| +
          (1 + u + r) ^ (1 + ε) * (|a⁻¹| * |derivWithin (h (u / a)) (Ici 0) (r / a)|)
        ≤ K * ((1 + u / a + r / a) ^ ε * |h (u / a) (r / a)| +
            (1 + u / a + r / a) ^ (1 + ε) * |derivWithin (h (u / a)) (Ici 0) (r / a)|) := by
          linarith
      _ = K * xPointwise ε h (u / a) (r / a) := by rw [xPointwise_def]
      _ ≤ K * xNorm ε h := mul_le_mul_of_nonneg_left hxp (by positivity)
  refine ⟨⟨hc1, ⟨K * xNorm ε h, fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt u hu r hr⟩⟩, ?_⟩
  exact csSup_le ⟨xPointwise ε (rescaleSol a h) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩
    fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt u hu r hr

end Papers.arxiv_2404_19493
