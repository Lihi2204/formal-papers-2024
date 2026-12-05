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

public import Papers.arxiv_2404_19493.DerivativeEquicontinuity
import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Unit-Scale Global Classical Existence via Arzelà–Ascoli

Passes to the limit along `linearizedIterSeq h₀` using sequential Arzelà–Ascoli on the
equicontinuous radial derivative sequence `{∂_r h_n}` (from `Lemma 3.2`) and dominated convergence
along `u` to prove that `iterLimit h₀` lies in `InSpaceX ε` (`‖iterLimit h₀‖_X ≤ x`) and satisfies
`IsReducedESFSolution` with initial data `h₀`, inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `unitScale_global_existence`: unit-scale global classical existence for any `x ∈ (0, xTilde ε)`
  with `d ≤ barrierPhi (iterStepConst ε) x`.
- `unitScale_global_existence_of_lt`: existence directly from
  `initScaleNorm ε h₀ 1 < barrierPhi (iterStepConst ε) (xTilde ε)`.

## Source correspondence

Formalizes the limiting argument of Section 3 (lines 848–855, citing the unit-scale iteration of
`\cite{C1, LZ}` from Lemma `\ref{l3}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`), under
standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Clamping and quadrant calculus helpers -/

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [ha, hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_sub_comm]
    exact (by linarith : b ≤ b - a).trans (le_abs_self _)
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    exact (by linarith : a ≤ a - b).trans (le_abs_self _)
  · simp [ha, hb]

private lemma dist_clamp2_le (p q : ℝ × ℝ) :
    dist (max p.1 0, max p.2 0) (max q.1 0, max q.2 0) ≤ dist p q := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_le ((abs_max_zero_sub_le p.1 q.1).trans (le_max_left _ _))
    ((abs_max_zero_sub_le p.2 q.2).trans (le_max_right _ _))

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private lemma intervalIntegral_derivWithin_Ici {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hc_d : ContinuousOn f' (Ici 0)) :
    ∫ x in (0 : ℝ)..b, f' x = f b - f 0 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have hc_f : ContinuousOn f (Ici 0) := fun x hx ↦ (hd x hx).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb_pos
      (fun x hx ↦ (hd x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
      ((hc_d.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb)
      ((hc_f 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      ((hc_f.continuousAt (Ici_mem_nhds hb_pos)).tendsto.mono_left nhdsWithin_le_nhds)

private lemma hasDerivWithinAt_quadrant_of_integral {f g : ℝ → ℝ → ℝ}
    (hcg : ContinuousOn (uncurry g) (Ici 0 ×ˢ Ici 0))
    (hIu : ∀ u ≥ 0, ∀ r ≥ 0, f u r - f 0 r = ∫ θ in (0 : ℝ)..u, g θ r)
    {u₀ r₀ : ℝ} (hu₀ : 0 ≤ u₀) (hr₀ : 0 ≤ r₀) :
    HasDerivWithinAt (fun u ↦ f u r₀) (g u₀ r₀) (Ici 0) u₀ := by
  let gext : ℝ → ℝ := fun θ ↦ g (max θ 0) r₀
  have hgext_c : Continuous gext :=
    hcg.comp_continuous ((continuous_id.max continuous_const).prodMk continuous_const)
      fun θ ↦ ⟨le_max_right θ 0, hr₀⟩
  have hint_d : HasDerivAt (fun u ↦ f 0 r₀ + ∫ θ in (0 : ℝ)..u, gext θ) (gext u₀) u₀ := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hgext_c.intervalIntegrable 0 u₀)
      (hgext_c.stronglyMeasurableAtFilter volume (𝓝 u₀)) hgext_c.continuousAt
    simpa using hd.const_add (f 0 r₀)
  have heq : ∀ u ∈ Ici (0 : ℝ), f 0 r₀ + ∫ θ in (0 : ℝ)..u, gext θ = f u r₀ := fun u hu ↦ by
    have hcongr : (∫ θ in (0 : ℝ)..u, gext θ) = ∫ θ in (0 : ℝ)..u, g θ r₀ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hu] at hθ
      simp [gext, max_eq_left hθ.1]
    rw [hcongr, ← hIu u hu r₀ hr₀]; ring
  have hg0 : gext u₀ = g u₀ r₀ := by simp [gext, max_eq_left hu₀]
  rw [hg0] at hint_d
  exact hint_d.hasDerivWithinAt.congr (fun u hu ↦ (heq u hu).symm) (heq u₀ hu₀).symm

private lemma contDiffOn_quadrant_of_integral_partials {f fu fr : ℝ → ℝ → ℝ}
    (hcu : ContinuousOn (uncurry fu) (Ici 0 ×ˢ Ici 0))
    (hcr : ContinuousOn (uncurry fr) (Ici 0 ×ˢ Ici 0))
    (hIu : ∀ u ≥ 0, ∀ r ≥ 0, f u r - f 0 r = ∫ θ in (0 : ℝ)..u, fu θ r)
    (hIr : ∀ u ≥ 0, ∀ r ≥ 0, f u r - f u 0 = ∫ s in (0 : ℝ)..r, fr u s) :
    ContDiffOn ℝ 1 (uncurry f) (Ici 0 ×ˢ Ici 0) ∧
      (∀ u ≥ 0, ∀ r ≥ 0, derivWithin (fun u' ↦ f u' r) (Ici 0) u = fu u r) ∧
      (∀ u ≥ 0, ∀ r ≥ 0, derivWithin (f u) (Ici 0) r = fr u r) := by
  have hdu : ∀ u ≥ 0, ∀ r ≥ 0, HasDerivWithinAt (fun u' ↦ f u' r) (fu u r) (Ici 0) u :=
    fun u hu r hr ↦ hasDerivWithinAt_quadrant_of_integral hcu hIu hu hr
  have hdr : ∀ u ≥ 0, ∀ r ≥ 0, HasDerivWithinAt (fun r' ↦ f u r') (fr u r) (Ici 0) r := by
    intro u hu r hr
    have hc' : ContinuousOn (uncurry (fun r' u' ↦ fr u' r')) (Ici 0 ×ˢ Ici 0) :=
      hcr.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    exact hasDerivWithinAt_quadrant_of_integral (f := fun r' u' ↦ f u' r') hc'
      (fun r' hr' u' hu' ↦ hIr u' hu' r' hr') hr hu
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    fu p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fr p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hseg_nonneg : ∀ {a b t : ℝ}, 0 ≤ a → 0 ≤ b → t ∈ Icc (0 : ℝ) 1 →
      0 ≤ a + t * (b - a) := fun {a b t} ha hb ht ↦ by
    have hrew : a + t * (b - a) = (1 - t) * a + t * b := by ring
    rw [hrew]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)
  have hfd : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
      HasFDerivWithinAt (uncurry f) (L p) (Ici 0 ×ˢ Ici 0) p := by
    rintro ⟨u₀, r₀⟩ ⟨hu₀, hr₀⟩
    have hu₀' : 0 ≤ u₀ := hu₀
    have hr₀' : 0 ≤ r₀ := hr₀
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
      (hcu (u₀, r₀) ⟨hu₀, hr₀⟩) (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp
      (hcr (u₀, r₀) ⟨hu₀, hr₀⟩) (c / 2) (half_pos hc)
    refine eventually_of_mem (inter_mem_nhdsWithin (Ici 0 ×ˢ Ici 0)
      (Metric.ball_mem_nhds (u₀, r₀) (lt_min hδ₁ hδ₂))) fun ⟨u, r⟩ ⟨⟨hu, hr⟩, hball⟩ ↦ ?_
    have hu' : 0 ≤ u := hu
    have hr' : 0 ≤ r := hr
    rw [Metric.mem_ball] at hball
    let h₁ : ℝ := u - u₀
    let h₂ : ℝ := r - r₀
    have hh_dist1 : dist (u, r) (u₀, r₀) < δ₁ := hball.trans_le (min_le_left _ _)
    have hh_dist2 : dist (u, r) (u₀, r₀) < δ₂ := hball.trans_le (min_le_right _ _)
    have hm₁ : ‖(fun t : ℝ ↦ f (u₀ + t * h₁) r - t * h₁ * fu u₀ r₀) 1 -
        (fun t : ℝ ↦ f (u₀ + t * h₁) r - t * h₁ * fu u₀ r₀) 0‖ ≤
        (c / 2 * |h₁|) * ‖(1 : ℝ) - 0‖ := by
      refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ ↦ f (u₀ + t * h₁) r - t * h₁ * fu u₀ r₀)
        (f' := fun t ↦ (fu (u₀ + t * h₁) r - fu u₀ r₀) * h₁)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      · have hut : 0 ≤ u₀ + t * h₁ := hseg_nonneg hu₀' hu' ht
        have ht' : HasDerivWithinAt (fun t' : ℝ ↦ u₀ + t' * h₁) h₁ (Icc 0 1) t := by
          simpa using ((hasDerivAt_id t).mul_const h₁ |>.const_add u₀).hasDerivWithinAt
        have hcomp := (hdu (u₀ + t * h₁) hut r hr').comp t ht' fun t' ht' ↦
          hseg_nonneg hu₀' hu' ht'
        exact (hcomp.sub (((hasDerivAt_id t).mul_const h₁).mul_const
          (fu u₀ r₀)).hasDerivWithinAt).congr_deriv (by ring)
      · have hut : 0 ≤ u₀ + t * h₁ := hseg_nonneg hu₀' hu' ht
        have hdt : dist (u₀ + t * h₁, r) (u₀, r₀) ≤ dist (u, r) (u₀, r₀) := by
          simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left]
          have hle1 : |t * h₁| ≤ |h₁| := by
            rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
          exact max_le (hle1.trans (le_max_left _ _)) (le_max_right _ _)
        have hdiff := (hb₁ (x := (u₀ + t * h₁, r)) ⟨hut, hr'⟩ (hdt.trans_lt hh_dist1)).le
        simp only [Real.dist_eq, uncurry_apply_pair] at hdiff
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    have hm₂ : ‖(fun t : ℝ ↦ f u₀ (r₀ + t * h₂) - t * h₂ * fr u₀ r₀) 1 -
        (fun t : ℝ ↦ f u₀ (r₀ + t * h₂) - t * h₂ * fr u₀ r₀) 0‖ ≤
        (c / 2 * |h₂|) * ‖(1 : ℝ) - 0‖ := by
      refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ ↦ f u₀ (r₀ + t * h₂) - t * h₂ * fr u₀ r₀)
        (f' := fun t ↦ (fr u₀ (r₀ + t * h₂) - fr u₀ r₀) * h₂)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      · have hrt : 0 ≤ r₀ + t * h₂ := hseg_nonneg hr₀' hr' ht
        have ht' : HasDerivWithinAt (fun t' : ℝ ↦ r₀ + t' * h₂) h₂ (Icc 0 1) t := by
          simpa using ((hasDerivAt_id t).mul_const h₂ |>.const_add r₀).hasDerivWithinAt
        have hcomp := (hdr u₀ hu₀' (r₀ + t * h₂) hrt).comp t ht' fun t' ht' ↦
          hseg_nonneg hr₀' hr' ht'
        exact (hcomp.sub (((hasDerivAt_id t).mul_const h₂).mul_const
          (fr u₀ r₀)).hasDerivWithinAt).congr_deriv (by ring)
      · have hrt : 0 ≤ r₀ + t * h₂ := hseg_nonneg hr₀' hr' ht
        have hdt : dist (u₀, r₀ + t * h₂) (u₀, r₀) ≤ dist (u, r) (u₀, r₀) := by
          simp only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left]
          have hle2 : |t * h₂| ≤ |h₂| := by
            rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
          exact max_le ((abs_nonneg _).trans (le_max_left _ _)) (hle2.trans (le_max_right _ _))
        have hdiff := (hb₂ (x := (u₀, r₀ + t * h₂)) ⟨hu₀', hrt⟩ (hdt.trans_lt hh_dist2)).le
        simp only [Real.dist_eq, uncurry_apply_pair] at hdiff
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    have h1_u : u₀ + 1 * h₁ = u := by dsimp [h₁]; ring
    have h1_r : r₀ + 1 * h₂ = r := by dsimp [h₂]; ring
    simp only [h1_u, h1_r, zero_mul, add_zero, sub_zero, norm_one, mul_one] at hm₁ hm₂
    rw [Real.norm_eq_abs] at hm₁ hm₂ ⊢
    have hnorm1 : |u - u₀| ≤ ‖(u, r) - (u₀, r₀)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le ((u, r) - (u₀, r₀))
    have hnorm2 : |r - r₀| ≤ ‖(u, r) - (u₀, r₀)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_snd_le ((u, r) - (u₀, r₀))
    change |f u r - f u₀ r₀ -
        (fu u₀ r₀ * (u - u₀) + fr u₀ r₀ * (r - r₀))| ≤ c * ‖(u, r) - (u₀, r₀)‖
    have hcomb : |f u r - f u₀ r₀ - (fu u₀ r₀ * (u - u₀) + fr u₀ r₀ * (r - r₀))| ≤
        |f u r - (u - u₀) * fu u₀ r₀ - f u₀ r| +
          |f u₀ r - (r - r₀) * fr u₀ r₀ - f u₀ r₀| := by
      rw [show f u r - f u₀ r₀ - (fu u₀ r₀ * (u - u₀) + fr u₀ r₀ * (r - r₀)) =
        (f u r - (u - u₀) * fu u₀ r₀ - f u₀ r) +
          (f u₀ r - (r - r₀) * fr u₀ r₀ - f u₀ r₀) from by ring]
      exact abs_add_le _ _
    have hm1' : |f u r - (u - u₀) * fu u₀ r₀ - f u₀ r| ≤ c / 2 * |u - u₀| := by
      simpa [one_mul, h₁] using hm₁
    have hm2' : |f u₀ r - (r - r₀) * fr u₀ r₀ - f u₀ r₀| ≤ c / 2 * |r - r₀| := by
      simpa [one_mul, h₂] using hm₂
    calc |f u r - f u₀ r₀ - (fu u₀ r₀ * (u - u₀) + fr u₀ r₀ * (r - r₀))|
        ≤ c / 2 * |u - u₀| + c / 2 * |r - r₀| := hcomb.trans (add_le_add hm1' hm2')
      _ ≤ c / 2 * ‖(u, r) - (u₀, r₀)‖ + c / 2 * ‖(u, r) - (u₀, r₀)‖ := by gcongr
      _ = c * ‖(u, r) - (u₀, r₀)‖ := by ring
  have hS_ud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  have hcd : ContDiffOn ℝ 1 (uncurry f) (Ici 0 ×ˢ Ici 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hS_ud]
    refine ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, fun htop ↦ absurd htop (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact ((hcu.smul continuousOn_const).add (hcr.smul continuousOn_const)).congr
      fun p hp ↦ (hfd p hp).fderivWithin (hS_ud p hp)
  exact ⟨hcd,
    fun u hu r hr ↦ (hdu u hu r hr).derivWithin (uniqueDiffOn_Ici 0 u hu),
    fun u hu r hr ↦ (hdr u hu r hr).derivWithin (uniqueDiffOn_Ici 0 r hr)⟩

/-! ### Metric limit convergence and continuity of `divRadius (g - q)` -/

private lemma divRadius_metricG_sub_metricQ_le_on_Icc {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ divRadius (fun s ↦ metricG h u s - metricQ h u s) r ∧
      divRadius (fun s ↦ metricG h u s - metricQ h u s) r ≤ estC1 ε * xNorm ε h ^ 2 * r := by
  have hnn := sub_nonneg.mpr
    (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu) hr0)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [divRadius_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · rw [divRadius_of_ne_zero hr_pos.ne']
    refine ⟨div_nonneg hnn hr_pos.le, ?_⟩
    have htwo := (metricG_sub_metricQ_le_two_regime hε₀ hε₁ hh hu hr0).1 (by linarith)
    have hu1 : 1 ≤ 1 + u := by linarith
    have hur : 1 ≤ 1 + u + r := by linarith
    have hden_ge : 1 ≤ (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 := by
      by_cases h2e : 0 ≤ 2 * ε - 1
      · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hu1 h2e) (one_le_pow₀ hur)
      · have h3 : (1 + u) ^ 3 ≤ (1 + u + r) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have hpow : (1 + u) ^ (2 * ε - 1) * (1 + u) ^ 3 = (1 + u) ^ (2 * ε + 2) := by
          rw [← Real.rpow_natCast (1 + u) 3, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
        have h1_le : 1 ≤ (1 + u) ^ (2 * ε + 2) := Real.one_le_rpow hu1 (by positivity)
        calc 1 ≤ (1 + u) ^ (2 * ε - 1) * (1 + u) ^ 3 := hpow ▸ h1_le
          _ ≤ (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 :=
              mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by linarith) _)
    have hden_nn : 0 ≤ (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by linarith) 3)
    have hdiv := div_le_div_of_nonneg_right
      (htwo.trans (div_le_self (by have := (estC1_pos hε₀ hε₁).le; positivity) hden_ge)) hr_pos.le
    exact hdiv.trans_eq (by field_simp [hr_pos.ne'])

private lemma continuousOn_divRadius_sub_of_bounds {g q : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (uncurry g) (Ici 0 ×ˢ Ici 0))
    (hq : ContinuousOn (uncurry q) (Ici 0 ×ˢ Ici 0))
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ u ≥ 0, ∀ r ∈ Icc (0 : ℝ) 1,
      |divRadius (fun s ↦ g u s - q u s) r| ≤ K * r) :
    ContinuousOn (fun p : ℝ × ℝ ↦ divRadius (fun s ↦ g p.1 s - q p.1 s) p.2)
      (Ici 0 ×ˢ Ici 0) := by
  rintro ⟨u₀, r₀⟩ ⟨hu₀, hr₀⟩
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    refine ⟨min 1 (η / (K + 1)), lt_min one_pos (by positivity), fun ⟨u, r⟩ ⟨hu, hr⟩ hdist ↦ ?_⟩
    have hr1 : r ≤ 1 := by
      have h1 : |r - 0| < 1 :=
        (by simp [Prod.dist_eq, Real.dist_eq] :
          |r - 0| ≤ dist (u, r) (u₀, 0)).trans_lt (hdist.trans_le (min_le_left _ _))
      rw [sub_zero, abs_of_nonneg hr] at h1; exact h1.le
    have hrl : r < η / (K + 1) := by
      have h1 : |r - 0| < η / (K + 1) :=
        (by simp [Prod.dist_eq, Real.dist_eq] :
          |r - 0| ≤ dist (u, r) (u₀, 0)).trans_lt (hdist.trans_le (min_le_right _ _))
      simpa [abs_of_nonneg hr] using h1
    rw [Real.dist_eq, divRadius_zero, sub_zero]
    exact (hbd u hu r ⟨hr, hr1⟩).trans_lt (by
      calc K * r ≤ (K + 1) * r := by gcongr; linarith
        _ < (K + 1) * (η / (K + 1)) := by gcongr
        _ = η := by field_simp [(by positivity : 0 < K + 1).ne'])
  · have hopen : ContinuousOn (fun p : ℝ × ℝ ↦ (g p.1 p.2 - q p.1 p.2) / p.2)
        (Ici 0 ×ˢ Ioi 0) :=
      ((hg.mono (Set.prod_mono Subset.rfl Ioi_subset_Ici_self)).sub
        (hq.mono (Set.prod_mono Subset.rfl Ioi_subset_Ici_self))).div continuousOn_snd
        fun p hp ↦ hp.2.ne'
    have heq : (fun p : ℝ × ℝ ↦ divRadius (fun s ↦ g p.1 s - q p.1 s) p.2) =ᶠ[
          𝓝[Ici 0 ×ˢ Ici 0] (u₀, r₀)]
        fun p : ℝ × ℝ ↦ (g p.1 p.2 - q p.1 p.2) / p.2 := by
      filter_upwards [nhdsWithin_le_nhds
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hr₀_pos⟩)] with p hp
      exact divRadius_of_ne_zero hp.2.ne'
    have hnhds : Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝[Ici 0 ×ˢ Ici 0] (u₀, r₀) := by
      rw [show (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) =
          (Ici 0 ×ˢ Ici 0) ∩ (univ ×ˢ Ioi 0) from
        ext fun ⟨u, r⟩ ↦ ⟨fun ⟨hu, hr⟩ ↦ ⟨⟨hu, hr.le⟩, trivial, hr⟩,
          fun ⟨⟨hu, _⟩, _, hr⟩ ↦ ⟨hu, hr⟩⟩]
      exact inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hr₀_pos⟩))
    have hc_at : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (g p.1 p.2 - q p.1 p.2) / p.2)
        (Ici 0 ×ˢ Ici 0) (u₀, r₀) :=
      (hopen (u₀, r₀) ⟨hu₀, hr₀_pos⟩).mono_of_mem_nhdsWithin hnhds
    exact hc_at.congr_of_eventuallyEq heq (divRadius_of_ne_zero hr₀_pos.ne')

private lemma abs_metricG_and_metricQ_sub_limit_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn h : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hxn : xNorm ε hn ≤ x)
    (hhY : InSpaceY ε h) (hh_int : ∀ u ≥ 0, IntegrableOn (metricIntegrand h u) (Ioi 0))
    (hh_avg : ∀ u ≥ 0, ∀ r ≥ 0,
      |h u r - radialAvg (h u) r| ≤ diffConstC ε * x * r / (1 + u + r) ^ (1 + ε))
    (hdiff : InSpaceY ε (hn - h)) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |metricG hn u r - metricG h u r| ≤
        16 * Real.pi * diffConstC ε * x * yNorm ε (hn - h) /
          (ε * (1 - ε) * (1 + u + r) ^ (2 * ε)) ∧
      |metricQ hn u r - metricQ h u r| ≤
        16 * Real.pi * diffConstC ε * x * yNorm ε (hn - h) /
          (ε * (1 - ε) * (1 + u) ^ (2 * ε)) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hyn0 := yNorm_nonneg ε (hn - h)
  have hg_pt : ∀ s ≥ 0, |metricG hn u s - metricG h u s| ≤
      16 * Real.pi * diffConstC ε * x * yNorm ε (hn - h) /
        (ε * (1 - ε) * (1 + u + s) ^ (2 * ε)) := fun s hs ↦ by
    have hint_n := (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu).mono_set
      (Ioi_subset_Ioi hs)
    have hint_h := (hh_int u hu).mono_set (Ioi_subset_Ioi hs)
    have hnn_int (f : ℝ → ℝ → ℝ) : 0 ≤ 4 * Real.pi * ∫ τ in Ioi s, metricIntegrand f u τ :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ by
        rw [metricIntegrand_def, divRadius_of_ne_zero (lt_of_le_of_lt hs hτ).ne']
        exact div_nonneg (sq_nonneg _) (lt_of_le_of_lt hs hτ).le)
    have hexp : |metricG hn u s - metricG h u s| ≤
        4 * Real.pi * |∫ τ in Ioi s, (metricIntegrand hn u τ - metricIntegrand h u τ)| := by
      have hab := abs_exp_neg_sub_le (hnn_int hn) (hnn_int h)
      rw [show Real.exp (-(4 * Real.pi * ∫ τ in Ioi s, metricIntegrand hn u τ)) = metricG hn u s by
          rw [metricG_def]; congr 1; ring,
        show Real.exp (-(4 * Real.pi * ∫ τ in Ioi s, metricIntegrand h u τ)) = metricG h u s by
          rw [metricG_def]; congr 1; ring,
        ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        ← integral_sub hint_n hint_h] at hab
      exact hab
    let K : ℝ := 4 * diffConstC ε * x * yNorm ε (hn - h) / (1 - ε)
    have hmaj := integrableOn_and_integral_Ioi_one_add_rpow (p := 2 * ε) (by positivity) hu hs
    have hint_le := setIntegral_mono_on (hint_n.sub hint_h).norm (hmaj.1.const_mul K)
      measurableSet_Ioi fun τ hτ ↦ by
        have hτ0 : 0 < τ := lt_of_le_of_lt hs hτ
        simp only [Real.norm_eq_abs, Pi.sub_apply]
        rw [metricIntegrand_def, metricIntegrand_def, divRadius_of_ne_zero hτ0.ne',
          divRadius_of_ne_zero hτ0.ne', ← sub_div, abs_div, abs_of_pos hτ0]
        have hdiff_sub := abs_sub_radialAvg_diff_le hε₀ hε₁ hhn.1.continuousOn hhY.1
          hdiff hu hτ0.le
        have hsum_bd : |hn u τ - radialAvg (hn u) τ| + |h u τ - radialAvg (h u) τ| ≤
            2 * diffConstC ε * x * τ / (1 + u + τ) ^ (1 + ε) := by
          have hb1 : |hn u τ - radialAvg (hn u) τ| ≤
              diffConstC ε * x * τ / (1 + u + τ) ^ (1 + ε) := by
            have h0 := abs_sub_radialAvg_le hε₀ hε₁ hhn hu hτ0.le
            rw [← diffConstC_eq_estC] at h0; exact h0.trans (by gcongr)
          have hb2 := hh_avg u hu τ hτ0.le
          exact (add_le_add hb1 hb2).trans_eq (by ring)
        have hsq_diff : |(hn u τ - radialAvg (hn u) τ) ^ 2 -
            (h u τ - radialAvg (h u) τ) ^ 2| / τ ≤
            K * (1 + u + τ) ^ (-1 - 2 * ε) := by
          have hfac : |(hn u τ - radialAvg (hn u) τ) ^ 2 - (h u τ - radialAvg (h u) τ) ^ 2| ≤
              |(hn u τ - radialAvg (hn u) τ) - (h u τ - radialAvg (h u) τ)| *
                (|hn u τ - radialAvg (hn u) τ| + |h u τ - radialAvg (h u) τ|) := by
            rw [sq_sub_sq, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
          have h1 : |(hn u τ - radialAvg (hn u) τ) ^ 2 - (h u τ - radialAvg (h u) τ) ^ 2| / τ ≤
              (2 * yNorm ε (hn - h) / ((1 - ε) * (1 + u + τ) ^ ε)) *
                (2 * diffConstC ε * x * τ / (1 + u + τ) ^ (1 + ε)) / τ :=
            div_le_div_of_nonneg_right
              (hfac.trans (mul_le_mul hdiff_sub hsum_bd (add_nonneg (abs_nonneg _) (abs_nonneg _))
                (by positivity))) hτ0.le
          refine h1.trans_eq ?_
          have huτ : 0 < 1 + u + τ := by linarith
          have hpow : (1 + u + τ) ^ ε * (1 + u + τ) ^ (1 + ε) = (1 + u + τ) ^ (1 + 2 * ε) := by
            rw [← Real.rpow_add huτ]; congr 1; ring
          dsimp only [K]
          rw [show -1 - 2 * ε = -(1 + 2 * ε) from by ring, Real.rpow_neg huτ.le, ← hpow]
          field_simp [hτ0.ne', h1e.ne', (Real.rpow_pos_of_pos huτ ε).ne',
            (Real.rpow_pos_of_pos huτ (1 + ε)).ne']
          ring
        exact hsq_diff
    rw [integral_const_mul, hmaj.2] at hint_le
    have habs_int : |∫ τ in Ioi s, (metricIntegrand hn u τ - metricIntegrand h u τ)| ≤
        ∫ τ in Ioi s, |metricIntegrand hn u τ - metricIntegrand h u τ| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun τ ↦ metricIntegrand hn u τ - metricIntegrand h u τ)
    refine (hexp.trans
      (mul_le_mul_of_nonneg_left (habs_int.trans hint_le) (by positivity))).trans ?_
    rw [show 4 * Real.pi * (K * (1 / (2 * ε * (1 + u + s) ^ (2 * ε)))) =
        8 * Real.pi * diffConstC ε * x * yNorm ε (hn - h) /
          (ε * (1 - ε) * (1 + u + s) ^ (2 * ε)) from by
        dsimp only [K]; field_simp [hε₀.ne', h1e.ne']; ring]
    exact div_le_div_of_nonneg_right
      (by linarith [show 0 ≤ Real.pi * diffConstC ε * x * yNorm ε (hn - h) by positivity])
      (by positivity)
  refine ⟨hg_pt r hr, ?_⟩
  let M : ℝ := 16 * Real.pi * diffConstC ε * x * yNorm ε (hn - h) /
    (ε * (1 - ε) * (1 + u) ^ (2 * ε))
  have hpt : ∀ s ≥ 0, |metricG hn u s - metricG h u s| ≤ M := fun s hs ↦ by
    refine (hg_pt s hs).trans ?_
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mul_pos hε₀ h1e) (Real.rpow_pos_of_pos (by linarith) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
        (by positivity))
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa [metricQ_def] using hpt 0 le_rfl
  · have hint_n : IntervalIntegrable (metricG hn u) volume 0 r :=
      ((monotoneOn_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu)).mono
        (by rw [uIcc_of_le hr_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hint_h : IntervalIntegrable (metricG h u) volume 0 r :=
      ((monotoneOn_metricG (hh_int u hu)).mono
        (by rw [uIcc_of_le hr_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [metricQ_def, metricQ_def, ← radialAvg_sub hint_n hint_h,
      radialAvg_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have hmono := intervalIntegral.integral_mono_on hr_pos.le ((hint_n.sub hint_h).abs)
      intervalIntegrable_const fun s hs ↦ hpt s hs.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hr_pos.le).trans hmono

/-! ### Subsequence extraction for radial derivatives and unit-scale global existence -/

private lemma exists_subseq_derivWithin_tendsto {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : C(ℝ × ℝ, ℝ),
      (∀ K : Set (ℝ × ℝ), IsCompact K →
        TendstoUniformlyOn
          (fun k (p : ℝ × ℝ) ↦ derivWithin (linearizedIterSeq h₀ (φ k) (max p.1 0)) (Ici 0)
            (max p.2 0)) V atTop K) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K →
        TendstoUniformlyOn
          (fun k (p : ℝ × ℝ) ↦ derivWithin (linearizedIterSeq h₀ (φ k + 1) (max p.1 0)) (Ici 0)
            (max p.2 0)) V atTop K) := by
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have heqc := equicontinuousOn_derivWithin_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max p.1 0, max p.2 0)
  let dr : ℕ → ℝ × ℝ → ℝ := fun n p ↦ derivWithin (linearizedIterSeq h₀ n p.1) (Ici 0) p.2
  have hdr_c : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ ↦ dr n (clamp p)) := fun n ↦
    (continuousOn_derivWithin_slice (hX n).1).comp_continuous continuous_clamp
      fun p ↦ ⟨le_max_right _ _, le_max_right _ _⟩
  let w : ℕ → C(ℝ × ℝ, ℝ × ℝ) := fun n ↦
    ⟨fun p ↦ (dr n (clamp p), dr (n + 1) (clamp p)), (hdr_c n).prodMk (hdr_c (n + 1))⟩
  have hw_eq_global : Equicontinuous (fun n : ℕ ↦ (w n : ℝ × ℝ → ℝ × ℝ)) := by
    rw [Equicontinuous]
    intro p₀
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    have hp₀_mem : clamp p₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨le_max_right _ _, le_max_right _ _⟩
    have heqc' := Metric.equicontinuousAt_iff.mp
      ((equicontinuousAt_restrict_iff _ ⟨clamp p₀, hp₀_mem⟩).mpr (heqc (clamp p₀) hp₀_mem))
    obtain ⟨δ, hδ, hball⟩ := heqc' η hη
    refine ⟨δ, hδ, fun p hp n ↦ ?_⟩
    have hlt : dist (⟨clamp p, ⟨le_max_right _ _, le_max_right _ _⟩⟩ :
        ↥(Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) ⟨clamp p₀, hp₀_mem⟩ < δ :=
      (dist_clamp2_le p p₀).trans_lt hp
    have hsub1 : dist (dr n (clamp p₀)) (dr n (clamp p)) < η := hball _ hlt n
    have hsub2 : dist (dr (n + 1) (clamp p₀)) (dr (n + 1) (clamp p)) < η := hball _ hlt (n + 1)
    change max (dist (dr n (clamp p₀)) (dr n (clamp p)))
      (dist (dr (n + 1) (clamp p₀)) (dr (n + 1) (clamp p))) < η
    exact max_lt hsub1 hsub2
  have hw_bd : ∀ (n : ℕ) (p : ℝ × ℝ), w n p ∈ Icc (-x) x ×ˢ Icc (-x) x := fun n p ↦ by
    have hp1 : 0 ≤ max p.1 0 := le_max_right p.1 0
    have hp2 : 0 ≤ max p.2 0 := le_max_right p.2 0
    have hpow : 1 ≤ (1 + max p.1 0 + max p.2 0) ^ (1 + ε) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have h1 : |dr n (clamp p)| ≤ x :=
      ((abs_derivWithin_le_of_inSpaceX (hX n).1 hp1 hp2).trans
        (div_le_self (xNorm_nonneg ε _) hpow)).trans (hX n).2
    have h2 : |dr (n + 1) (clamp p)| ≤ x :=
      ((abs_derivWithin_le_of_inSpaceX (hX (n + 1)).1 hp1 hp2).trans
        (div_le_self (xNorm_nonneg ε _) hpow)).trans (hX (n + 1)).2
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  obtain ⟨q₀, hq₀⟩ := exists_surjective_nat (ℚ × ℚ)
  let q : ℕ → ℝ × ℝ := fun n ↦ ((q₀ n).1, (q₀ n).2)
  have hq_dense : ∀ (p : ℝ × ℝ) {δ : ℝ}, 0 < δ → ∃ m : ℕ, dist (q m) p < δ := by
    intro p δ hδ
    obtain ⟨a, _, _⟩ := exists_rat_btwn (sub_lt_self p.1 hδ)
    obtain ⟨b, _, _⟩ := exists_rat_btwn (sub_lt_self p.2 hδ)
    obtain ⟨m, hm⟩ := hq₀ (a, b)
    refine ⟨m, ?_⟩
    simp only [q, hm, Prod.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hS_cp : IsCompact (Icc (-x) x ×ˢ Icc (-x) x) := isCompact_Icc.prod isCompact_Icc
  have hsub : ∀ (ψ : ℕ → ℕ) (m : ℕ),
      ∃ α : ℕ → ℕ, StrictMono α ∧
        ∃ a : ℝ × ℝ, Tendsto (fun k ↦ w (ψ (α k)) (q m)) atTop (𝓝 a) := by
    intro ψ m
    obtain ⟨a, _, α, hα, hlim⟩ := hS_cp.isSeqCompact (fun k ↦ hw_bd (ψ k) (q m))
    exact ⟨α, hα, a, hlim⟩
  let diagSeq : ℕ → ℕ → ℕ :=
    Nat.rec id fun m prev k ↦ prev ((hsub prev m).choose k)
  have hdiag_sm : ∀ m : ℕ, StrictMono (diagSeq m) := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hsub (diagSeq m) m).choose_spec.1
  have hdiag_step : ∀ (d m k : ℕ), ∃ j ≥ k, diagSeq (m + d) k = diagSeq m j := by
    intro d
    induction d with
    | zero => intro m k; exact ⟨k, le_rfl, rfl⟩
    | succ d ih =>
      intro m k
      let α := (hsub (diagSeq (m + d)) (m + d)).choose
      have hα_sm : StrictMono α := (hsub (diagSeq (m + d)) (m + d)).choose_spec.1
      obtain ⟨j, hj_ge, hj_eq⟩ := ih m (α k)
      exact ⟨j, (hα_sm.id_le k).trans hj_ge, hj_eq⟩
  let φ : ℕ → ℕ := fun k ↦ diagSeq k k
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let α := (hsub (diagSeq k) k).choose
    have hα_sm : StrictMono α := (hsub (diagSeq k) k).choose_spec.1
    have hlt : k < α (k + 1) := (hα_sm.id_le k).trans_lt (hα_sm (Nat.lt_succ_self k))
    exact hdiag_sm k hlt
  have hq_conv : ∀ m : ℕ, ∃ a : ℝ × ℝ, Tendsto (fun k ↦ w (φ k) (q m)) atTop (𝓝 a) := by
    intro m
    obtain ⟨a, ha⟩ := (hsub (diagSeq m) m).choose_spec.2
    refine ⟨a, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha η hη
    refine ⟨max (m + 1) K, fun k hk ↦ ?_⟩
    have hkK : K ≤ k := (le_max_right _ _).trans hk
    obtain ⟨j, hj_ge, hj_eq⟩ := hdiag_step (k - (m + 1)) (m + 1) k
    rw [show (m + 1) + (k - (m + 1)) = k from by omega] at hj_eq
    change dist (w (diagSeq k k) (q m)) a < η
    rw [hj_eq]
    exact hK j (hkK.trans hj_ge)
  have hp_cauchy : ∀ p : ℝ × ℝ, CauchySeq (fun k ↦ w (φ k) p) := by
    intro p
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨δ, hδ, hball⟩ := Metric.equicontinuousAt_iff.mp (hw_eq_global p) (η / 4) (by positivity)
    obtain ⟨m, hm⟩ := hq_dense p hδ
    obtain ⟨a, ha⟩ := hq_conv m
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha (η / 4) (by positivity)
    refine ⟨K, fun j hj k hk ↦ ?_⟩
    have h1 : dist (w (φ j) p) (w (φ j) (q m)) < η / 4 := hball (q m) hm (φ j)
    have h2 : dist (w (φ j) (q m)) a < η / 4 := hK j hj
    have h3 : dist a (w (φ k) (q m)) < η / 4 := by rw [dist_comm]; exact hK k hk
    have h4 : dist (w (φ k) (q m)) (w (φ k) p) < η / 4 := by
      rw [dist_comm]; exact hball (q m) hm (φ k)
    calc dist (w (φ j) p) (w (φ k) p)
        ≤ dist (w (φ j) p) (w (φ j) (q m)) + dist (w (φ j) (q m)) (w (φ k) p) :=
          dist_triangle _ _ _
      _ ≤ dist (w (φ j) p) (w (φ j) (q m)) +
          (dist (w (φ j) (q m)) a + dist a (w (φ k) p)) := by gcongr; exact dist_triangle _ _ _
      _ ≤ dist (w (φ j) p) (w (φ j) (q m)) +
          (dist (w (φ j) (q m)) a +
            (dist a (w (φ k) (q m)) + dist (w (φ k) (q m)) (w (φ k) p))) := by
          gcongr; exact dist_triangle _ _ _
      _ < η / 4 + (η / 4 + (η / 4 + η / 4)) := by linarith
      _ = η := by ring
  let W_fun : ℝ × ℝ → ℝ × ℝ := fun p ↦ (cauchySeq_tendsto_of_complete (hp_cauchy p)).choose
  have hW_lim : ∀ p : ℝ × ℝ, Tendsto (fun k ↦ w (φ k) p) atTop (𝓝 (W_fun p)) :=
    fun p ↦ (cauchySeq_tendsto_of_complete (hp_cauchy p)).choose_spec
  have hW_cont : Continuous W_fun := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.equicontinuousAt_iff.mp (hw_eq_global p₀) (η / 2) (by positivity)
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have hle : dist (W_fun p) (W_fun p₀) ≤ η / 2 :=
      le_of_tendsto ((hW_lim p).dist (hW_lim p₀))
        (Eventually.of_forall fun k ↦ by rw [dist_comm]; exact (hball p hp (φ k)).le)
    linarith
  let W : C(ℝ × ℝ, ℝ × ℝ) := ⟨W_fun, hW_cont⟩
  have hunif_all : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun k p ↦ (w (φ k) p)) W atTop K := by
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hcov_prop : ∀ p : ℝ × ℝ, ∃ δ > 0, ∀ p', dist p' p < δ →
        (∀ n, dist (w n p') (w n p) < η / 4) ∧ dist (W p') (W p) ≤ η / 4 := by
      intro p
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.equicontinuousAt_iff.mp (hw_eq_global p) (η / 4) (by positivity)
      refine ⟨δ, hδ, fun p' hp' ↦ ⟨fun n ↦ by rw [dist_comm]; exact hball p' hp' n, ?_⟩⟩
      exact le_of_tendsto ((hW_lim p').dist (hW_lim p))
        (Eventually.of_forall fun k ↦ by rw [dist_comm]; exact (hball p' hp' (φ k)).le)
    let δ_of : ℝ × ℝ → ℝ := fun p ↦ (hcov_prop p).choose
    have hδ_pos : ∀ p, 0 < δ_of p := fun p ↦ (hcov_prop p).choose_spec.1
    have hδ_spec : ∀ p p', dist p' p < δ_of p →
        (∀ n, dist (w n p') (w n p) < η / 4) ∧ dist (W p') (W p) ≤ η / 4 :=
      fun p ↦ (hcov_prop p).choose_spec.2
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
      (fun p : ℝ × ℝ ↦ Metric.ball p (δ_of p))
      (fun _ ↦ Metric.isOpen_ball)
      fun p _ ↦ mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hδ_pos p)⟩
    have hN : ∀ p ∈ t, ∃ N : ℕ, ∀ k ≥ N, dist (W p) (w (φ k) p) < η / 4 := by
      intro p _
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hW_lim p) (η / 4) (by positivity)
      exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk⟩
    choose N_of hN_spec using hN
    let N : ℕ := t.sup (fun p ↦ if hp : p ∈ t then N_of p hp else 0)
    rw [eventually_atTop]
    refine ⟨N, fun k hk p hpK ↦ ?_⟩
    obtain ⟨q_pt, hqt, hqp⟩ := mem_iUnion₂.mp (ht_cov hpK)
    have hq_le_N : N_of q_pt hqt ≤ N := by
      have h1 := Finset.le_sup (f := fun p ↦ if hp : p ∈ t then N_of p hp else 0) hqt
      simpa [N, hqt] using h1
    have hkq : N_of q_pt hqt ≤ k := hq_le_N.trans hk
    have hball_q : dist p q_pt < δ_of q_pt := Metric.mem_ball.mp hqp
    have h1 : dist (W p) (W q_pt) ≤ η / 4 := (hδ_spec q_pt p hball_q).2
    have h2 : dist (W q_pt) (w (φ k) q_pt) < η / 4 := hN_spec q_pt hqt k hkq
    have h3 : dist (w (φ k) q_pt) (w (φ k) p) < η / 4 := by
      rw [dist_comm]; exact (hδ_spec q_pt p hball_q).1 (φ k)
    calc dist (W p) (w (φ k) p)
        ≤ dist (W p) (W q_pt) + dist (W q_pt) (w (φ k) p) := dist_triangle _ _ _
      _ ≤ dist (W p) (W q_pt) +
          (dist (W q_pt) (w (φ k) q_pt) + dist (w (φ k) q_pt) (w (φ k) p)) := by
          gcongr; exact dist_triangle _ _ _
      _ < η / 4 + (η / 4 + η / 4) := by linarith
      _ < η := by linarith
  let V₁ : C(ℝ × ℝ, ℝ) := ⟨fun p ↦ (W p).1, continuous_fst.comp W.continuous⟩
  let V₂ : C(ℝ × ℝ, ℝ) := ⟨fun p ↦ (W p).2, continuous_snd.comp W.continuous⟩
  have hV1 : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun k p ↦ dr (φ k) (clamp p)) V₁ atTop K := fun K hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif_all K hK) η hη] with k hk p hp
    exact (le_max_left _ _).trans_lt (hk p hp)
  have hV2 : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun k p ↦ dr (φ k + 1) (clamp p)) V₂ atTop K := fun K hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif_all K hK) η hη] with k hk p hp
    exact (le_max_right _ _).trans_lt (hk p hp)
  obtain ⟨_, _, _, _, hunif_h⟩ :=
    exists_inSpaceY_limit_of_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have h_eq_V : ∀ (seq : ℕ → ℕ) (V_lim : C(ℝ × ℝ, ℝ)),
      (∀ K : Set (ℝ × ℝ), IsCompact K →
        TendstoUniformlyOn (fun k p ↦ dr (seq k) (clamp p)) V_lim atTop K) →
      (∀ n : ℕ, ∃ k₀, ∀ k ≥ k₀, n ≤ seq k) →
      ∀ u ≥ 0, ∀ r ≥ 0, iterLimit h₀ u r - iterLimit h₀ u 0 = ∫ s in (0 : ℝ)..r, V_lim (u, s) := by
    intro seq V_lim hV htend_seq u hu r hr
    have hftc : ∀ k : ℕ, linearizedIterSeq h₀ (seq k) u r - linearizedIterSeq h₀ (seq k) u 0 =
        ∫ s in (0 : ℝ)..r, dr (seq k) (clamp (u, s)) := fun k ↦ by
      have hslice := contDiffOn_slice_of_inSpaceX (hX (seq k)).1 hu
      have hc_d := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hslice).2
      have hcongr : (∫ s in (0 : ℝ)..r, derivWithin (linearizedIterSeq h₀ (seq k) u) (Ici 0) s) =
          ∫ s in (0 : ℝ)..r, dr (seq k) (clamp (u, s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr] at hs
        simp [dr, clamp, max_eq_left hu, max_eq_left hs.1]
      rw [← hcongr]
      exact (intervalIntegral_derivWithin_Ici hr
        (fun s hs ↦ (hslice.differentiableOn one_ne_zero s hs).hasDerivWithinAt) hc_d).symm
    have hsub_u : Tendsto (fun k ↦ linearizedIterSeq h₀ (seq k) u r -
        linearizedIterSeq h₀ (seq k) u 0) atTop (𝓝 (iterLimit h₀ u r - iterLimit h₀ u 0)) := by
      have ht (r' : ℝ) (hr' : 0 ≤ r') :
          Tendsto (fun k ↦ linearizedIterSeq h₀ (seq k) u r') atTop (𝓝 (iterLimit h₀ u r')) := by
        have hpt := Metric.tendstoUniformlyOn_iff.mp hunif_h
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := (eventually_atTop.mp (hpt η hη))
        obtain ⟨k₀, hk₀⟩ := htend_seq N
        refine ⟨k₀, fun k hk ↦ ?_⟩
        rw [dist_comm]
        exact hN (seq k) (hk₀ k hk) (u, r') ⟨hu, hr'⟩
      exact (ht r hr).sub (ht 0 le_rfl)
    have hint_lim : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..r, dr (seq k) (clamp (u, s))) atTop
        (𝓝 (∫ s in (0 : ℝ)..r, V_lim (u, s))) := by
      simp only [intervalIntegral.integral_of_le hr]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ x) ?_ (integrable_const _) ?_ ?_
      · intro k
        exact ((hdr_c (seq k)).comp (continuous_const.prodMk continuous_id)
          ).aestronglyMeasurable
      · intro k; refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
        rw [Real.norm_eq_abs]
        have hu' : 0 ≤ max u 0 := le_max_right _ _
        have hs' : 0 ≤ max s 0 := le_max_right _ _
        exact ((abs_derivWithin_le_of_inSpaceX (hX (seq k)).1 hu' hs').trans
          (div_le_self (xNorm_nonneg ε _)
            (Real.one_le_rpow (by linarith) (by linarith)))).trans (hX (seq k)).2
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        have hcp : IsCompact ({u} ×ˢ Icc (0 : ℝ) r) := isCompact_singleton.prod isCompact_Icc
        have hlim_s := (Metric.tendstoUniformlyOn_iff.mp (hV _ hcp))
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim_s η hη)
        refine ⟨k₀, fun k hk ↦ ?_⟩
        rw [dist_comm]
        exact hk₀ k hk (u, s) ⟨rfl, hs.1.le, hs.2⟩
    exact tendsto_nhds_unique hsub_u (hint_lim.congr fun k ↦ (hftc k).symm)
  have h1_I := h_eq_V φ V₁ hV1 (fun N ↦ ⟨N, fun k hk ↦ hk.trans (hφ.id_le k)⟩)
  have h2_I := h_eq_V (fun k ↦ φ k + 1) V₂ hV2
    (fun N ↦ ⟨N, fun k hk ↦ (hk.trans (hφ.id_le k)).trans (Nat.le_succ _)⟩)
  have hV_eq : ∀ u ≥ 0, ∀ r ≥ 0, V₁ (u, r) = V₂ (u, r) := fun u hu r hr ↦ by
    have hd (V_lim : C(ℝ × ℝ, ℝ))
        (hI : ∀ u' ≥ 0, ∀ r' ≥ 0, iterLimit h₀ u' r' - iterLimit h₀ u' 0 =
          ∫ s in (0 : ℝ)..r', V_lim (u', s)) :
        HasDerivWithinAt (iterLimit h₀ u) (V_lim (u, r)) (Ici 0) r := by
      have hc' : ContinuousOn (uncurry fun r' u' ↦ V_lim (u', r')) (Ici 0 ×ˢ Ici 0) :=
        (V_lim.continuous.comp continuous_swap).continuousOn
      exact hasDerivWithinAt_quadrant_of_integral (f := fun r' u' ↦ iterLimit h₀ u' r') hc'
        (fun r' hr' u' hu' ↦ hI u' hu' r' hr') hr hu
    exact ((hd V₁ h1_I).derivWithin (uniqueDiffOn_Ici 0 r hr)).symm.trans
      ((hd V₂ h2_I).derivWithin (uniqueDiffOn_Ici 0 r hr))
  have hV_clamp : ∀ p : ℝ × ℝ, V₁ p = V₂ p := fun p ↦ by
    have hpt1 := Metric.tendstoUniformlyOn_iff.mp (hV1 {p} isCompact_singleton)
    have hpt1c := Metric.tendstoUniformlyOn_iff.mp (hV1 {clamp p} isCompact_singleton)
    have hpt2 := Metric.tendstoUniformlyOn_iff.mp (hV2 {p} isCompact_singleton)
    have hpt2c := Metric.tendstoUniformlyOn_iff.mp (hV2 {clamp p} isCompact_singleton)
    have hclamp_idem : clamp (clamp p) = clamp p :=
      Prod.ext (max_eq_left (le_max_right p.1 0)) (max_eq_left (le_max_right p.2 0))
    have ht1 : Tendsto (fun k ↦ dr (φ k) (clamp p)) atTop (𝓝 (V₁ p)) :=
      Metric.tendsto_atTop.mpr fun η hη ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt1 η hη)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h : dist (V₁ p) (dr (φ k) (clamp p)) < η := hN k hk p rfl
        rwa [dist_comm] at h
    have ht1c : Tendsto (fun k ↦ dr (φ k) (clamp p)) atTop (𝓝 (V₁ (clamp p))) :=
      Metric.tendsto_atTop.mpr fun η hη ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt1c η hη)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h : dist (V₁ (clamp p)) (dr (φ k) (clamp (clamp p))) < η :=
          hN k hk (clamp p) rfl
        rwa [hclamp_idem, dist_comm] at h
    have heq1 : V₁ p = V₁ (clamp p) := tendsto_nhds_unique ht1 ht1c
    have ht2 : Tendsto (fun k ↦ dr (φ k + 1) (clamp p)) atTop (𝓝 (V₂ p)) :=
      Metric.tendsto_atTop.mpr fun η hη ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt2 η hη)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h : dist (V₂ p) (dr (φ k + 1) (clamp p)) < η := hN k hk p rfl
        rwa [dist_comm] at h
    have ht2c : Tendsto (fun k ↦ dr (φ k + 1) (clamp p)) atTop (𝓝 (V₂ (clamp p))) :=
      Metric.tendsto_atTop.mpr fun η hη ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt2c η hη)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h : dist (V₂ (clamp p)) (dr (φ k + 1) (clamp (clamp p))) < η :=
          hN k hk (clamp p) rfl
        rwa [hclamp_idem, dist_comm] at h
    have heq2 : V₂ p = V₂ (clamp p) := tendsto_nhds_unique ht2 ht2c
    rw [heq1, heq2]
    exact hV_eq _ (le_max_right _ _) _ (le_max_right _ _)
  refine ⟨φ, hφ, V₁, hV1, fun K hK ↦ (hV2 K hK).congr_right fun p _ ↦ (hV_clamp p).symm⟩

/-- Unit-scale global classical existence: for any `x ∈ (0, xTilde ε)` with
`d ≤ barrierPhi (iterStepConst ε) x`, `iterLimit h₀` belongs to `InSpaceX ε` with
`xNorm ε (iterLimit h₀) ≤ x`, solves `IsReducedESFSolution`, and satisfies `iterLimit h₀ 0 r = h₀ r`
for all `r ≥ 0`. -/
theorem unitScale_global_existence {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d) (hx : x ∈ Ioo 0 (xTilde ε))
    (hphi : d ≤ barrierPhi (iterStepConst ε) x) :
    InSpaceX ε (iterLimit h₀) ∧ xNorm ε (iterLimit h₀) ≤ x ∧
      IsReducedESFSolution (iterLimit h₀) ∧ ∀ r ≥ 0, iterLimit h₀ 0 r = h₀ r := by
  have hx0 : 0 ≤ x := hx.1.le
  have hc0 := (diffConstC_pos hε₀ hε₁).le
  have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hX := linearizedIterSeq_inSpaceX_le hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  have hseq := isLinearizedSeq_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  obtain ⟨hinY, hy_x, hdiffY, htendY, hunif⟩ :=
    exists_inSpaceY_limit_of_linearizedIterSeq hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  obtain ⟨φ, hφ, V, hV1, hV2⟩ :=
    exists_subseq_derivWithin_tendsto hε₀ hε₁ hh₀ hbdd₀ hd hx hphi
  let h := iterLimit h₀
  have h_pt_h : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ linearizedIterSeq h₀ (φ k) u r) atTop (𝓝 (h u r)) := fun u hu r hr ↦ by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif η hη)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_comm]
    exact hN (φ k) (hk.trans (hφ.id_le k)) (u, r) ⟨hu, hr⟩
  have h_pt_h1 : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ linearizedIterSeq h₀ (φ k + 1) u r) atTop (𝓝 (h u r)) := fun u hu r hr ↦ by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif η hη)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_comm]
    exact hN (φ k + 1) ((hk.trans (hφ.id_le k)).trans (Nat.le_succ _)) (u, r) ⟨hu, hr⟩
  have h_pt_dr : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ derivWithin (linearizedIterSeq h₀ (φ k) u) (Ici 0) r) atTop
        (𝓝 (V (u, r))) := fun u hu r hr ↦ by
    have hloc := Metric.tendstoUniformlyOn_iff.mp (hV1 {(u, r)} isCompact_singleton)
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hloc η hη)
    refine ⟨N, fun k hk ↦ ?_⟩
    simpa [max_eq_left hu, max_eq_left hr, dist_comm] using hN k hk (u, r) rfl
  have h_pt_dr1 : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ derivWithin (linearizedIterSeq h₀ (φ k + 1) u) (Ici 0) r) atTop
        (𝓝 (V (u, r))) := fun u hu r hr ↦ by
    have hloc := Metric.tendstoUniformlyOn_iff.mp (hV2 {(u, r)} isCompact_singleton)
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hloc η hη)
    refine ⟨N, fun k hk ↦ ?_⟩
    simpa [max_eq_left hu, max_eq_left hr, dist_comm] using hN k hk (u, r) rfl
  have h_r_int : ∀ u ≥ 0, ∀ r ≥ 0, h u r - h u 0 = ∫ s in (0 : ℝ)..r, V (u, s) := by
    intro u hu r hr
    have hftc : ∀ k : ℕ, linearizedIterSeq h₀ (φ k) u r - linearizedIterSeq h₀ (φ k) u 0 =
        ∫ s in (0 : ℝ)..r, derivWithin (linearizedIterSeq h₀ (φ k) u) (Ici 0) s := fun k ↦ by
      have hslice := contDiffOn_slice_of_inSpaceX (hX (φ k)).1 hu
      have hc_d := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hslice).2
      exact (intervalIntegral_derivWithin_Ici hr
        (fun s hs ↦ (hslice.differentiableOn one_ne_zero s hs).hasDerivWithinAt) hc_d).symm
    have hint_lim : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..r,
        derivWithin (linearizedIterSeq h₀ (φ k) u) (Ici 0) s) atTop
        (𝓝 (∫ s in (0 : ℝ)..r, V (u, s))) := by
      simp only [intervalIntegral.integral_of_le hr]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ x) ?_ (integrable_const _) ?_ ?_
      · intro k
        have hc_d := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
          (contDiffOn_slice_of_inSpaceX (hX (φ k)).1 hu)).2
        exact (hc_d.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioc
      · intro k; refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        rw [Real.norm_eq_abs]
        exact ((abs_derivWithin_le_of_inSpaceX (hX (φ k)).1 hu hs.1.le).trans
          (div_le_self (xNorm_nonneg ε _) (Real.one_le_rpow (by linarith [hs.1])
            (by linarith)))).trans (hX (φ k)).2
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ h_pt_dr u hu s hs.1.le
    exact tendsto_nhds_unique ((h_pt_h u hu r hr).sub (h_pt_h u hu 0 le_rfl))
      (hint_lim.congr fun k ↦ (hftc k).symm)
  have hh_slice : ∀ u ≥ 0, ContDiffOn ℝ 1 (h u) (Ici 0) := fun u hu ↦ by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    have hc_V : ContinuousOn (fun r ↦ V (u, r)) (Ici 0) :=
      (V.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (h u) (V (u, r)) (Ici 0) r := fun r hr ↦ by
      have hc' : ContinuousOn (uncurry fun r' u' ↦ V (u', r')) (Ici 0 ×ˢ Ici 0) :=
        (V.continuous.comp continuous_swap).continuousOn
      exact hasDerivWithinAt_quadrant_of_integral (f := fun r' u' ↦ h u' r') hc'
        (fun r' hr' u' hu' ↦ h_r_int u' hu' r' hr') hr hu
    refine ⟨fun r hr ↦ (hd r hr).differentiableWithinAt,
      hc_V.congr fun r hr ↦ (hd r hr).derivWithin (uniqueDiffOn_Ici 0 r hr)⟩
  have h_dr_eq : ∀ u ≥ 0, ∀ r ≥ 0, derivWithin (h u) (Ici 0) r = V (u, r) := fun u hu r hr ↦ by
    have hc' : ContinuousOn (uncurry fun r' u' ↦ V (u', r')) (Ici 0 ×ˢ Ici 0) :=
      (V.continuous.comp continuous_swap).continuousOn
    exact (hasDerivWithinAt_quadrant_of_integral (f := fun r' u' ↦ h u' r') hc'
      (fun r' hr' u' hu' ↦ h_r_int u' hu' r' hr') hr hu).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have h_pt_avg : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ radialAvg (linearizedIterSeq h₀ (φ k) u) r) atTop
        (𝓝 (radialAvg (h u) r)) := fun u hu r hr ↦ by
    have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
    have htend0 : Tendsto (fun k ↦ yNorm ε (linearizedIterSeq h₀ (φ k) - h) / (1 - ε))
        atTop (𝓝 0) := by
      simpa using (htendY.comp hφ.tendsto_atTop).div_const (1 - ε)
    have hbd : ∀ k : ℕ, |radialAvg (linearizedIterSeq h₀ (φ k) u) r - radialAvg (h u) r| ≤
        yNorm ε (linearizedIterSeq h₀ (φ k) - h) / (1 - ε) := fun k ↦ by
      have h1 := abs_radialAvg_sub_le_of_inSpaceY hε₀ hε₁ (hX (φ k)).1.1.continuousOn
        hinY.1 (hdiffY (φ k)).1 hu hr
      have hden : 1 ≤ (1 + u + r) ^ ε := Real.one_le_rpow (by linarith) hε₀.le
      exact h1.trans (div_le_div_of_nonneg_left (yNorm_nonneg ε _) h1e
        (le_mul_of_one_le_right h1e.le hden))
    have hdist0 : Tendsto (fun k ↦ |radialAvg (linearizedIterSeq h₀ (φ k) u) r - radialAvg (h u) r|)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
        (fun _ ↦ abs_nonneg _) hbd
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdist0)
  have hh_avg : ∀ u ≥ 0, ∀ r ≥ 0,
      |h u r - radialAvg (h u) r| ≤ diffConstC ε * x * r / (1 + u + r) ^ (1 + ε) := by
    intro u hu r hr
    have hlim : Tendsto (fun k ↦ |linearizedIterSeq h₀ (φ k) u r -
        radialAvg (linearizedIterSeq h₀ (φ k) u) r|) atTop (𝓝 |h u r - radialAvg (h u) r|) :=
      ((h_pt_h u hu r hr).sub (h_pt_avg u hu r hr)).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have h1 := abs_sub_radialAvg_le hε₀ hε₁ (hX (φ k)).1 hu hr
    rw [← diffConstC_eq_estC] at h1
    exact h1.trans (by gcongr; exact (hX (φ k)).2)
  have hh_int : ∀ u ≥ 0, IntegrableOn (metricIntegrand h u) (Ioi 0) := fun u hu ↦ by
    have hpow := integrableOn_and_integral_Ioi_one_add_rpow (p := 2 * ε) (by positivity) hu le_rfl
    let maj : ℝ → ℝ := fun s ↦ (diffConstC ε ^ 2 * x ^ 2) * (1 + u + s) ^ (-1 - 2 * ε)
    have hmaj : IntegrableOn maj (Ioi 0) := hpow.1.const_mul _
    have hcont : ContinuousOn (metricIntegrand h u) (Ioi 0) :=
      (continuousOn_metricIntegrand_Ici (hh_slice u hu)).mono Ioi_subset_Ici_self
    refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [metricIntegrand_def, divRadius_of_ne_zero hs0.ne',
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hs0.le)]
    have hsq : (h u s - radialAvg (h u) s) ^ 2 ≤
        (diffConstC ε * x * s / (1 + u + s) ^ (1 + ε)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_avg u hu s hs0.le) 2
    have hus : 0 < 1 + u + s := by linarith
    have hp2 : ((1 + u + s) ^ (1 + ε)) ^ 2 = (1 + u + s) ^ (2 + 2 * ε) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hus.le]; congr 1; push_cast; ring
    have h1 : (h u s - radialAvg (h u) s) ^ 2 / s ≤
        diffConstC ε ^ 2 * x ^ 2 * s / (1 + u + s) ^ (2 + 2 * ε) :=
      (div_le_div_of_nonneg_right hsq hs0.le).trans_eq (by rw [div_pow, hp2]; field_simp [hs0.ne'])
    refine h1.trans ((div_le_div_of_nonneg_right (by gcongr; linarith :
      diffConstC ε ^ 2 * x ^ 2 * s ≤ diffConstC ε ^ 2 * x ^ 2 * (1 + u + s))
      (by positivity)).trans_eq ?_)
    dsimp only [maj]
    rw [show -1 - 2 * ε = -(1 + 2 * ε) from by ring, Real.rpow_neg hus.le,
      show (2 + 2 * ε : ℝ) = 1 + (1 + 2 * ε) from by ring, Real.rpow_add hus, Real.rpow_one]
    field_simp [hus.ne', (Real.rpow_pos_of_pos hus (1 + 2 * ε)).ne']
  have h_gq_unif :
      TendstoUniformlyOn (fun k (p : ℝ × ℝ) ↦ metricG (linearizedIterSeq h₀ (φ k)) p.1 p.2)
        (uncurry (metricG h)) atTop (Ici 0 ×ˢ Ici 0) ∧
      TendstoUniformlyOn (fun k (p : ℝ × ℝ) ↦ metricQ (linearizedIterSeq h₀ (φ k)) p.1 p.2)
        (uncurry (metricQ h)) atTop (Ici 0 ×ˢ Ici 0) := by
    have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
    let M_gq : ℝ := 16 * Real.pi * diffConstC ε * x / (ε * (1 - ε))
    have htend0 :
        Tendsto (fun k ↦ M_gq * yNorm ε (linearizedIterSeq h₀ (φ k) - h)) atTop (𝓝 0) := by
      simpa using (htendY.comp hφ.tendsto_atTop).const_mul M_gq
    have hbd_all : ∀ k : ℕ, ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
        |metricG (linearizedIterSeq h₀ (φ k)) p.1 p.2 - metricG h p.1 p.2| ≤
          M_gq * yNorm ε (linearizedIterSeq h₀ (φ k) - h) ∧
        |metricQ (linearizedIterSeq h₀ (φ k)) p.1 p.2 - metricQ h p.1 p.2| ≤
          M_gq * yNorm ε (linearizedIterSeq h₀ (φ k) - h) := fun k p hp ↦ by
      have hp1 : 0 ≤ p.1 := hp.1
      have hp2 : 0 ≤ p.2 := hp.2
      obtain ⟨hg1, hq1⟩ := abs_metricG_and_metricQ_sub_limit_le hε₀ hε₁ (hX (φ k)).1 (hX (φ k)).2
        hinY hh_int hh_avg (hdiffY (φ k)).1 hp1 hp2
      have hu_ge : 1 ≤ (1 + p.1) ^ (2 * ε) := Real.one_le_rpow (by linarith) (by positivity)
      have hur_ge : 1 ≤ (1 + p.1 + p.2) ^ (2 * ε) := Real.one_le_rpow (by linarith) (by positivity)
      have hden_u : 0 < ε * (1 - ε) * (1 + p.1) ^ (2 * ε) := by positivity
      have hden_ur : 0 < ε * (1 - ε) * (1 + p.1 + p.2) ^ (2 * ε) := by positivity
      have hnum_nn :
          0 ≤ 16 * Real.pi * diffConstC ε * x * yNorm ε (linearizedIterSeq h₀ (φ k) - h) := by
        have := yNorm_nonneg ε (linearizedIterSeq h₀ (φ k) - h); positivity
      refine ⟨hg1.trans ?_, hq1.trans ?_⟩
      · exact (div_le_div_of_nonneg_left hnum_nn (by positivity)
          (le_mul_of_one_le_right (by positivity) hur_ge)).trans_eq (by dsimp [M_gq]; ring)
      · exact (div_le_div_of_nonneg_left hnum_nn (by positivity)
          (le_mul_of_one_le_right (by positivity) hu_ge)).trans_eq (by dsimp [M_gq]; ring)
    rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
    refine ⟨fun η hη ↦ ?_, fun η hη ↦ ?_⟩
    · filter_upwards [htend0.eventually (gt_mem_nhds hη)] with k hk p hp
      rw [Real.dist_eq, abs_sub_comm]; exact (hbd_all k p hp).1.trans_lt hk
    · filter_upwards [htend0.eventually (gt_mem_nhds hη)] with k hk p hp
      rw [Real.dist_eq, abs_sub_comm]; exact (hbd_all k p hp).2.trans_lt hk
  have hg_c : ContinuousOn (uncurry (metricG h)) (Ici 0 ×ˢ Ici 0) :=
    h_gq_unif.1.continuousOn (Eventually.of_forall fun k ↦
      continuousOn_metricG hε₀ hε₁ (hX (φ k)).1).frequently
  have hq_c : ContinuousOn (uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0) :=
    h_gq_unif.2.continuousOn (Eventually.of_forall fun k ↦
      continuousOn_metricQ hε₀ hε₁ (hX (φ k)).1).frequently
  have h_pt_g : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ metricG (linearizedIterSeq h₀ (φ k)) u r) atTop (𝓝 (metricG h u r)) :=
    fun u hu r hr ↦ by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp h_gq_unif.1 η hη)
      exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk (u, r) ⟨hu, hr⟩⟩
  have h_pt_q : ∀ u ≥ 0, ∀ r ≥ 0,
      Tendsto (fun k ↦ metricQ (linearizedIterSeq h₀ (φ k)) u r) atTop (𝓝 (metricQ h u r)) :=
    fun u hu r hr ↦ by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp h_gq_unif.2 η hη)
      exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk (u, r) ⟨hu, hr⟩⟩
  have h_divR_bd : ∀ u ≥ 0, ∀ r ∈ Icc (0 : ℝ) 1,
      |divRadius (fun s ↦ metricG h u s - metricQ h u s) r| ≤ estC1 ε * x ^ 2 * r := by
    intro u hu r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [divRadius_zero, abs_zero, mul_zero]
    · have hpt_diff := (h_pt_g u hu r hr.1).sub (h_pt_q u hu r hr.1)
      have h0 : 0 ≤ metricG h u r - metricQ h u r :=
        ge_of_tendsto hpt_diff (Eventually.of_forall fun k ↦ sub_nonneg.mpr
          (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ (hX (φ k)).1 hu)
            hr.1))
      have hup : metricG h u r - metricQ h u r ≤ estC1 ε * x ^ 2 * r ^ 2 := by
        refine le_of_tendsto hpt_diff (Eventually.of_forall fun k ↦ ?_)
        have h1 := (divRadius_metricG_sub_metricQ_le_on_Icc hε₀ hε₁ (hX (φ k)).1 hu hr.1 hr.2).2
        rw [divRadius_of_ne_zero hr_pos.ne', div_le_iff₀ hr_pos] at h1
        have hxsq : xNorm ε (linearizedIterSeq h₀ (φ k)) ^ 2 ≤ x ^ 2 :=
          pow_le_pow_left₀ (xNorm_nonneg ε _) (hX (φ k)).2 2
        exact h1.trans (by
          rw [mul_assoc, ← sq r]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxsq (estC1_pos hε₀ hε₁).le) (sq_nonneg r))
      rw [divRadius_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos, abs_of_nonneg h0,
        div_le_iff₀ hr_pos]
      exact hup.trans_eq (by ring)
  have h_divR_c : ContinuousOn
      (fun p : ℝ × ℝ ↦ divRadius (fun s ↦ metricG h p.1 s - metricQ h p.1 s) p.2)
      (Ici 0 ×ˢ Ici 0) :=
    continuousOn_divRadius_sub_of_bounds hg_c hq_c (by have := (estC1_pos hε₀ hε₁).le; positivity)
      h_divR_bd
  have h_avg_c : ContinuousOn (fun p : ℝ × ℝ ↦ radialAvg (h p.1) p.2) (Ici 0 ×ˢ Ici 0) := by
    refine (continuousOn_unit_param_integral (fun p t ↦ h p.1 (t * p.2))
      (hinY.1.comp continuousOn_scale_prod
        fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩)).congr fun p hp ↦ ?_
    exact radialAvg_eq_integral_unit_of_nonneg hp.2
      (hinY.1.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hp.1, hs.1⟩)
  let U : ℝ → ℝ → ℝ := fun u r ↦
    (metricQ h u r / 2) * V (u, r) +
      (divRadius (fun s ↦ metricG h u s - metricQ h u s) r / 2) * (h u r - radialAvg (h u) r)
  have hU_c : ContinuousOn (uncurry U) (Ici 0 ×ˢ Ici 0) :=
    ((hq_c.div_const 2).mul V.continuous.continuousOn).add
      ((h_divR_c.div_const 2).mul (hinY.1.sub h_avg_c))
  have hV_c : ContinuousOn (uncurry fun u r ↦ V (u, r)) (Ici 0 ×ˢ Ici 0) :=
    V.continuous.continuousOn
  have h_u_int : ∀ u ≥ 0, ∀ r ≥ 0, h u r - h 0 r = ∫ θ in (0 : ℝ)..u, U θ r := by
    intro u hu r hr
    have hpde_step : ∀ k : ℕ, ∀ θ ≥ 0,
        derivWithin (fun u' ↦ linearizedIterSeq h₀ (φ k + 1) u' r) (Ici 0) θ =
          (metricQ (linearizedIterSeq h₀ (φ k)) θ r / 2) *
            derivWithin (linearizedIterSeq h₀ (φ k + 1) θ) (Ici 0) r +
            (divRadius (fun s ↦ metricG (linearizedIterSeq h₀ (φ k)) θ s -
              metricQ (linearizedIterSeq h₀ (φ k)) θ s) r / 2) *
              (linearizedIterSeq h₀ (φ k + 1) θ r -
                radialAvg (linearizedIterSeq h₀ (φ k) θ) r) := fun k θ hθ ↦ by
      have hpde := ((isLinearizedStep_iff _ _ _).mp (hseq.2 (φ k))).2.2 θ hθ r hr
      rw [incomingDeriv_def] at hpde; linarith
    have hftc_u : ∀ k : ℕ, linearizedIterSeq h₀ (φ k + 1) u r - linearizedIterSeq h₀ (φ k + 1) 0 r =
        ∫ θ in (0 : ℝ)..u,
          derivWithin (fun u' ↦ linearizedIterSeq h₀ (φ k + 1) u' r) (Ici 0) θ := fun k ↦ by
      have hpu := partialUR_hasDerivWithinAt_and_continuousOn (hX (φ k + 1)).1.1
      exact (intervalIntegral_derivWithin_Ici hu (fun θ hθ ↦ hpu.1 θ hθ r hr)
        (hpu.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun θ hθ ↦ ⟨hθ, hr⟩)).symm
    let M_u : ℝ := (x + diffConstC ε * diffConstC1 ε * x ^ 3) / 2
    have hint_u_lim : Tendsto (fun k ↦ ∫ θ in (0 : ℝ)..u,
        derivWithin (fun u' ↦ linearizedIterSeq h₀ (φ k + 1) u' r) (Ici 0) θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..u, U θ r)) := by
      simp only [intervalIntegral.integral_of_le hu]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_u) ?_ (integrable_const _) ?_ ?_
      · intro k
        have hpu := partialUR_hasDerivWithinAt_and_continuousOn (hX (φ k + 1)).1.1
        exact ((hpu.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Ioc 0 u) fun θ hθ ↦ ⟨hθ.1.le, hr⟩).aestronglyMeasurable measurableSet_Ioc)
      · intro k; refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_derivWithin_linearizedStep_u_le hε₀ hε₁ (hX (φ k)).1 (hX (φ k + 1)).1
          (hX (φ k)).2 (hX (φ k + 1)).2 (hseq.2 (φ k)) hθ.1.le hr
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
        have hθ0 : 0 ≤ θ := hθ.1.le
        have hcongr : (fun k ↦
            derivWithin (fun u' ↦ linearizedIterSeq h₀ (φ k + 1) u' r) (Ici 0) θ) =
            fun k ↦ (metricQ (linearizedIterSeq h₀ (φ k)) θ r / 2) *
              derivWithin (linearizedIterSeq h₀ (φ k + 1) θ) (Ici 0) r +
              (divRadius (fun s ↦ metricG (linearizedIterSeq h₀ (φ k)) θ s -
                metricQ (linearizedIterSeq h₀ (φ k)) θ s) r / 2) *
                (linearizedIterSeq h₀ (φ k + 1) θ r -
                  radialAvg (linearizedIterSeq h₀ (φ k) θ) r) :=
          funext fun k ↦ hpde_step k θ hθ0
        rw [hcongr]
        have h_div_lim : Tendsto (fun k ↦
            divRadius (fun s ↦ metricG (linearizedIterSeq h₀ (φ k)) θ s -
              metricQ (linearizedIterSeq h₀ (φ k)) θ s) r) atTop
            (𝓝 (divRadius (fun s ↦ metricG h θ s - metricQ h θ s) r)) := by
          rcases eq_or_lt_of_le hr with rfl | hr_pos
          · simp [divRadius_zero]
          · simp only [divRadius_of_ne_zero hr_pos.ne']
            exact ((h_pt_g θ hθ0 r hr).sub (h_pt_q θ hθ0 r hr)).div_const r
        exact (((h_pt_q θ hθ0 r hr).div_const 2).mul (h_pt_dr1 θ hθ0 r hr)).add
          ((h_div_lim.div_const 2).mul ((h_pt_h1 θ hθ0 r hr).sub (h_pt_avg θ hθ0 r hr)))
    exact tendsto_nhds_unique ((h_pt_h1 u hu r hr).sub (h_pt_h1 0 le_rfl r hr))
      (hint_u_lim.congr fun k ↦ (hftc_u k).symm)
  obtain ⟨hh_c1, hh_du, hh_dr⟩ :=
    contDiffOn_quadrant_of_integral_partials hU_c hV_c h_u_int h_r_int
  have hpt_x : ∀ u ≥ 0, ∀ r ≥ 0, xPointwise ε h u r ≤ x := fun u hu r hr ↦ by
    have hlim : Tendsto (fun k ↦ xPointwise ε (linearizedIterSeq h₀ (φ k)) u r) atTop
        (𝓝 (xPointwise ε h u r)) := by
      simp only [xPointwise_def, hh_dr u hu r hr]
      exact (tendsto_const_nhds.mul (h_pt_h u hu r hr).abs).add
        (tendsto_const_nhds.mul (h_pt_dr u hu r hr).abs)
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    exact (le_csSup (hX (φ k)).1.2 ⟨u, hu, r, hr, rfl⟩).trans (hX (φ k)).2
  have hbdd_h : BddAbove { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε h u r } :=
    ⟨x, fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt_x u hu r hr⟩
  have hh_inX : InSpaceX ε h := ⟨hh_c1, hbdd_h⟩
  have hx_le : xNorm ε h ≤ x :=
    csSup_le ⟨xPointwise ε h 0 0, 0, le_rfl, 0, le_rfl, rfl⟩ fun _ ⟨u, hu, r, hr, hv⟩ ↦
      hv ▸ hpt_x u hu r hr
  have hsol : IsReducedESFSolution h := by
    refine ⟨hh_c1, hh_int, fun u hu r hr ↦ ?_⟩
    rw [incomingDeriv_def, hh_du u hu r hr, hh_dr u hu r hr]
    dsimp only [U]
    ring
  have hinit : ∀ r ≥ 0, h 0 r = h₀ r := fun r hr ↦ by
    have hconst : (fun k ↦ linearizedIterSeq h₀ (φ k) 0 r) = fun _ ↦ h₀ r :=
      funext fun k ↦ by
        cases hfk : φ k with
        | zero => simp
        | succ m => exact ((isLinearizedStep_iff _ _ _).mp (hseq.2 m)).2.1 r hr
    have ht : Tendsto (fun k ↦ linearizedIterSeq h₀ (φ k) 0 r) atTop (𝓝 (h₀ r)) := by
      rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (h_pt_h 0 le_rfl r hr) ht
  exact ⟨hh_inX, hx_le, hsol, hinit⟩

/-- Unit-scale global classical existence assuming only strict initial smallness
`initScaleNorm ε h₀ 1 < barrierPhi (iterStepConst ε) (xTilde ε)`. -/
theorem unitScale_global_existence_of_lt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 < barrierPhi (iterStepConst ε) (xTilde ε)) :
    ∃ x ∈ Ioo 0 (xTilde ε), InSpaceX ε (iterLimit h₀) ∧ xNorm ε (iterLimit h₀) ≤ x ∧
      IsReducedESFSolution (iterLimit h₀) ∧ ∀ r ≥ 0, iterLimit h₀ 0 r = h₀ r := by
  obtain ⟨x, hx, hphi⟩ := exists_mem_Ioo_xTilde_le_barrierPhi hε₀ hε₁ hd
  exact ⟨x, hx, unitScale_global_existence hε₀ hε₁ hh₀ hbdd₀ le_rfl hx hphi⟩

end Papers.arxiv_2404_19493
