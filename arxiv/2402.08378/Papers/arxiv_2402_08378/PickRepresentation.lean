/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v3, https://arxiv.org/abs/2402.08378v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.PickSetup

/-!
# Berg--Pick and Slit-Plane Integral Representations of $f_r$ (`0 < r < 1`)

This module derives the exact Berg--Pick representation (`eq:fr4`), establishes integrability of
the spectral density $\sigma_r(t)$ against $(1 + t^2)^{-1}$ and $t(1 + t^2)^{-1}$, extends the
representation by analytic continuation to the cut plane $\mathbb{C} \setminus (-\infty, -1]$
(`eq:fr5`), and evaluates the moment integral in `eq:sig`.

## Main declarations

* `Papers.arxiv_2402_08378.bergAlpha`: $\alpha_r = \mathrm{Re}\, f_r(i)$.
* `Papers.arxiv_2402_08378.isPickFunction_bergFn`: `IsPickFunction (bergFn r)` for `0 < r < 1`.
* `Papers.arxiv_2402_08378.representsBergPick_bergFn`: exact Berg--Pick representation
  (`eq:fr4`) with vanishing point masses at `-1` and `-1/r`.
* `Papers.arxiv_2402_08378.bergFn_eq_fr5`: slit-plane integral representation (`eq:fr5`).
* `Papers.arxiv_2402_08378.integral_bergSigma_div_one_add_sq`: second identity in `eq:sig`.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v3`):
* Section 2 (`\label{eq:Pi}`–`\label{eq:Pi4}`).
* Section 3, proof of `\label{thm:main1}` (`\label{eq:fr4}`, second formula
  in `\label{eq:sig}`).

## Formalization Notes

None in the declarations of this module.
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

private lemma tendsto_one_add_upperHalfPlane (t : ℝ) :
    Tendsto (fun z : ℂ ↦ 1 + z) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((1 + t : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℂ ↦ 1 + z) (t : ℂ) := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hz

/-- The constant $\alpha_r = \mathrm{Re}\, f_r(i) = (\log 2 \log(1 + r^2) + \pi \arctan r) /
(\log^2 2 + \pi^2 / 4)$ appearing in Equations `\label{eq:fr4}`, and
`\label{eq:sig}`. -/
@[expose] def bergAlpha (r : ℝ) : ℝ :=
  (Real.log 2 * Real.log (1 + r ^ 2) + Real.pi * Real.arctan r) /
    (Real.log 2 ^ 2 + Real.pi ^ 2 / 4)

/-- Definitional unfolding of `bergAlpha`. -/
theorem bergAlpha_def (r : ℝ) :
    bergAlpha r =
      (Real.log 2 * Real.log (1 + r ^ 2) + Real.pi * Real.arctan r) /
        (Real.log 2 ^ 2 + Real.pi ^ 2 / 4) := rfl

theorem bergAlpha_pos {r : ℝ} (hr0 : 0 < r) : 0 < bergAlpha r := by
  rw [bergAlpha_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogr : 0 ≤ Real.log (1 + r ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg r])
  have harctan : 0 < Real.arctan r := Real.arctan_pos.mpr hr0
  have hnum : 0 < Real.log 2 * Real.log (1 + r ^ 2) + Real.pi * Real.arctan r := by
    have h1 : 0 ≤ Real.log 2 * Real.log (1 + r ^ 2) := mul_nonneg hlog2.le hlogr
    have h2 : 0 < Real.pi * Real.arctan r := mul_pos Real.pi_pos harctan
    linarith
  have hden : 0 < Real.log 2 ^ 2 + Real.pi ^ 2 / 4 := by positivity
  exact div_pos hnum hden

theorem bergFn_I_re_eq_bergAlpha {r : ℝ} (hr0 : 0 < r) : (bergFn r I).re = bergAlpha r := by
  rw [bergAlpha_def, bergFn_I_re_eq hr0]

/-- For $0 < r < 1$, `bergFn r` is a Pick function (`IsPickFunction (bergFn r)`). -/
theorem isPickFunction_bergFn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Complex.IsPickFunction (bergFn r) :=
  ⟨((analyticOnNhd_bergFn hr0).mono fun _ hz ↦ Or.inl (ne_of_gt hz)).differentiableOn,
    fun _ hz ↦ (im_bergFn_pos hr0 hr1 hz).le⟩

/-- Vertical growth limit: `f_r(y * I) / (y * I) → 0` as `y → +∞`, so $\beta_r = 0$. -/
theorem tendsto_bergFn_div_mul_I {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun y : ℝ ↦ bergFn r ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 0) := by
  have hyI_cob : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) atTop (cobounded ℂ) := by
    refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff.mpr fun R _ ↦ ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with y hy
    have hRy : R < y := lt_of_le_of_lt (le_max_left _ _) hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hy0.le, Complex.norm_I, mul_one]
    exact not_le_of_gt hRy
  have hyI_H : ∀ᶠ y : ℝ in atTop, (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have hyI_filt : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) atTop
      (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) :=
    tendsto_inf.mpr ⟨hyI_cob, tendsto_principal.mpr hyI_H⟩
  have hnum : Tendsto (fun y : ℝ ↦ bergFn r ((y : ℂ) * I)) atTop (𝓝 1) :=
    (tendsto_bergFn_cobounded hr0).comp hyI_filt
  have hinv : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * I‖) atTop atTop := by
      refine (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.norm_I, mul_one]
      rfl
    have hcomp : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * I‖⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnorm
    exact hcomp.congr (fun y ↦ by rw [norm_inv])
  have hmul := hnum.mul hinv
  rw [one_mul] at hmul
  simpa [div_eq_mul_inv] using hmul

private lemma tendsto_mul_im_bergFn_neg_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun y : ℝ ↦ y * (bergFn r ((-1 : ℝ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0) := by
  have hMaps : Tendsto (fun y : ℝ ↦ ((-1 : ℝ) : ℂ) + (y : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ ((-1 : ℝ) : ℂ) + (y : ℂ) * I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have hlim := (tendsto_im_div_pi_bergFn_nhdsWithin_of_ne hr0 hr1
    (by linarith [(one_lt_inv₀ hr0).mpr hr1] : (-1 : ℝ) ≠ -r⁻¹)).comp hMaps
  have hphi0 : bergPhi r (-1) = 0 := by
    rw [bergPhi_def]; dsimp only
    rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith)]
  rw [hphi0] at hlim
  have him0 : Tendsto (fun y : ℝ ↦ (bergFn r ((-1 : ℝ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_mul_cancel₀ _ Real.pi_ne_zero] using hlim.mul_const Real.pi
  simpa using (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul him0

private lemma tendsto_mul_im_bergFn_neg_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun y : ℝ ↦ y * (bergFn r ((-r⁻¹ : ℝ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0) := by
  have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hmaps : Tendsto (fun y : ℝ ↦ ((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[UpperHalfPlane.upperHalfPlaneSet] ((-r⁻¹ : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ ((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have hmaps_z := (tendsto_one_add_upperHalfPlane (-r⁻¹)).comp hmaps
  have harg1z : Tendsto (fun y : ℝ ↦ Complex.arg (1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) :=
    (tendsto_arg_nhdsWithin_upperHalfPlane_of_neg (by linarith : 1 + (-r⁻¹) < 0)).comp hmaps_z
  have hlog1z : Tendsto (fun y : ℝ ↦ Real.log ‖1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (r⁻¹ - 1))) := by
    have hnorm0 : ‖1 + (((-r⁻¹ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)‖ = r⁻¹ - 1 := by
      rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hc : ContinuousAt (fun y : ℝ ↦ Real.log ‖1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖) 0 :=
      (Real.continuousAt_log (by rw [hnorm0]; linarith)).comp (by fun_prop)
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hnorm0] at hlim
  have hden_pos : 0 < Real.log (r⁻¹ - 1) ^ 2 + Real.pi ^ 2 := by positivity
  have hden_lim : Tendsto
      (fun y : ℝ ↦ Real.log ‖1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 +
        Complex.arg (1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (r⁻¹ - 1) ^ 2 + Real.pi ^ 2)) :=
    (hlog1z.pow 2).add (harg1z.pow 2)
  have hylg : Tendsto (fun y : ℝ ↦ y * Real.log (r * y)) (𝓝[>] 0) (𝓝 0) := by
    have h1 :
        Tendsto (fun y : ℝ ↦ y * Real.log r + Real.log y * y ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ha : Tendsto (fun y : ℝ ↦ y * Real.log r) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.mul_const (Real.log r)
      have hb : Tendsto (fun y : ℝ ↦ Real.log y * y ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero one_pos
      simpa using ha.add hb
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Real.rpow_one, Real.log_mul hr0.ne' hy.ne']
    ring
  have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun y : ℝ ↦ y * (Real.log ‖1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖ *
      (Real.pi / 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid0.mul (hlog1z.mul_const (Real.pi / 2))
  have hterm2 : Tendsto (fun y : ℝ ↦ (y * Real.log (r * y)) *
      Complex.arg (1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hylg.mul harg1z
  have hquot : Tendsto
      (fun y : ℝ ↦ (y * (Real.log ‖1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖ * (Real.pi / 2)) -
          (y * Real.log (r * y)) * Complex.arg (1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I))) /
        (Real.log ‖1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 +
          Complex.arg (1 + (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Pi.div_def] using (hterm1.sub hterm2).div hden_lim hden_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hzH : ((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have h1rz : 1 + (r : ℂ) * (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I) = ((r * y : ℝ) : ℂ) * I := by
    have hmul : (r : ℂ) * ((-r⁻¹ : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_mul, mul_neg, mul_inv_cancel₀ hr0.ne']
      simp
    calc 1 + (r : ℂ) * (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)
        = (1 + (r : ℂ) * ((-r⁻¹ : ℝ) : ℂ)) + (r : ℂ) * ((y : ℂ) * I) := by ring
      _ = ((r * y : ℝ) : ℂ) * I := by rw [hmul]; push_cast; ring
  have hn_rz : ‖1 + (r : ℂ) * (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)‖ = r * y := by
    rw [h1rz, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (mul_pos hr0 hy).le]
  have harg_rz :
      Complex.arg (1 + (r : ℂ) * (((-r⁻¹ : ℝ) : ℂ) + (y : ℂ) * I)) = Real.pi / 2 := by
    rw [h1rz, Complex.arg_real_mul I (mul_pos hr0 hy), Complex.arg_I]
  rw [im_bergFn_eq hzH, hn_rz, harg_rz]
  ring

/-- **Exact Berg--Pick representation (`eq:fr4`) for $0 < r < 1$:**
$f_r(z) = \alpha_r + \int_{-\infty}^\infty \left(\frac{1}{t - z} - \frac{t}{1 + t^2}\right)
\varphi_r(t)\, dt$ on $\mathbb{H}$. -/
theorem representsBergPick_bergFn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Complex.RepresentsBergPick (bergAlpha r) 0
      (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (bergPhi r t))) (bergFn r) := by
  obtain ⟨α, β, μ, hrep⟩ := (isPickFunction_bergFn hr0 hr1).exists_representsBergPick
  have hα : α = bergAlpha r := by
    rw [← bergFn_I_re_eq_bergAlpha hr0, ← hrep.re_I_eq]
  have hβ : β = 0 := by
    have heq := tendsto_nhds_unique hrep.tendsto_div_mul_I (tendsto_bergFn_div_mul_I hr0)
    exact_mod_cast heq
  let U : Set ℝ := ({(-1 : ℝ), (-r⁻¹ : ℝ)} : Set ℝ)ᶜ
  have hU : IsOpen U := (Set.Finite.isClosed (by simp)).isOpen_compl
  have hconv : ∀ K : Set ℝ, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun (y : ℝ) (t : ℝ) ↦ (bergFn r ((t : ℂ) + (y : ℂ) * I)).im / Real.pi)
        (bergPhi r) (𝓝[>] 0) K := fun K hKU hKcomp ↦
    tendstoUniformlyOn_im_div_pi_bergFn hr0 hr1 hKcomp
      (fun h ↦ hKU h (Or.inl rfl)) (fun h ↦ hKU h (Or.inr rfl))
  obtain ⟨_, _, hμ_rest⟩ := hrep.measure_restrict_eq_withDensity_of_tendstoUniformlyOn hU hconv
  have hloc : IsLocallyFiniteMeasure μ := hrep.isLocallyFiniteMeasure
  have hsing1 : μ {(-1 : ℝ)} = 0 := by
    have hm := hrep.measureReal_singleton_eq_iff_tendsto_mul_im.mpr
      (tendsto_mul_im_bergFn_neg_one hr0 hr1)
    exact (measureReal_eq_zero_iff isCompact_singleton.measure_lt_top.ne).mp hm
  have hsing2 : μ {(-r⁻¹ : ℝ)} = 0 := by
    have hm := hrep.measureReal_singleton_eq_iff_tendsto_mul_im.mpr
      (tendsto_mul_im_bergFn_neg_inv hr0 hr1)
    exact (measureReal_eq_zero_iff isCompact_singleton.measure_lt_top.ne).mp hm
  have hcompl_zero : μ Uᶜ = 0 := by
    have hUc : Uᶜ = {(-1 : ℝ)} ∪ {(-r⁻¹ : ℝ)} := by ext t; simp [U, or_comm]
    rw [hUc]
    exact measure_union_null hsing1 hsing2
  have hμ_eq_rest : μ.restrict U = μ :=
    Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.mp hcompl_zero).mono fun _ ht ↦ not_not.mp ht)
  have hvol_compl_zero : volume (Uᶜ) = 0 := by
    have hUc : Uᶜ = {(-1 : ℝ)} ∪ {(-r⁻¹ : ℝ)} := by ext t; simp [U, or_comm]
    rw [hUc]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  have hvol_eq_rest : volume.restrict U = volume :=
    Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.mp hvol_compl_zero).mono fun _ ht ↦ not_not.mp ht)
  have hμ_eq : μ = volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (bergPhi r t)) := by
    rw [← hμ_eq_rest, hμ_rest, hvol_eq_rest]
  rwa [← hα, ← hβ, ← hμ_eq]

private lemma measurable_bergSigma (r : ℝ) : Measurable (bergSigma r) := by
  rw [bergSigma_def]
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const))
    (Measurable.div (Measurable.neg (Measurable.log (by fun_prop))) (by fun_prop))
    (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const measurable_id))
      (Measurable.div (Measurable.log (Measurable.div (by fun_prop) (by fun_prop))) (by fun_prop))
      measurable_const)

private lemma measurable_bergPhi (r : ℝ) : Measurable (bergPhi r) := by
  rw [bergPhi_def]
  refine Measurable.ite
    ((measurableSet_lt measurable_id measurable_const).inter (MeasurableSet.const _))
    (Measurable.div (Measurable.log (Measurable.div (by fun_prop) (by fun_prop))) (by fun_prop))
    (Measurable.ite
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const))
      (Measurable.div (Measurable.neg (Measurable.log (by fun_prop))) (by fun_prop))
      measurable_const)

theorem integrableOn_mul_bergSigma_div_one_add_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun t : ℝ ↦ t * bergSigma r t / (1 + t ^ 2)) (Ioi 1) := by
  have hrep := representsBergPick_bergFn hr0 hr1
  have hwt := hrep.integrable_weight
  let wNN : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (bergPhi r t)
  have hwNN_meas : Measurable wNN := (measurable_bergPhi r).real_toNNReal
  have hwt' : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (volume.withDensity fun t ↦ (wNN t : ℝ≥0∞)) := by
    simpa [wNN, ENNReal.ofReal] using hwt
  have hprod : Integrable (fun t : ℝ ↦ bergPhi r t * (1 + t ^ 2)⁻¹) volume := by
    have hs := (integrable_withDensity_iff_integrable_smul hwNN_meas).mp hwt'
    refine hs.congr (ae_of_all _ fun t ↦ ?_)
    simp [wNN, NNReal.smul_def, Real.coe_toNNReal _ (bergPhi_nonneg hr0 hr1)]
  have hneg := hprod.comp_neg
  have heq : Integrable (fun t : ℝ ↦ t * bergSigma r t / (1 + t ^ 2)) volume := by
    refine hneg.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [bergPhi_neg_eq_mul_bergSigma hr0 hr1]
    ring
  exact heq.integrableOn

theorem integrableOn_bergSigma_div_one_add_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun t : ℝ ↦ bergSigma r t / (1 + t ^ 2)) (Ioi 1) := by
  refine (integrableOn_mul_bergSigma_div_one_add_sq hr0 hr1).mono'
    ((measurable_bergSigma r).div (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  rw [Real.norm_of_nonneg (div_nonneg (bergSigma_nonneg hr0 hr1) (by positivity))]
  have hmul : bergSigma r t ≤ t * bergSigma r t :=
    le_mul_of_one_le_left (bergSigma_nonneg hr0 hr1) ht.le
  exact div_le_div_of_nonneg_right hmul (by positivity)

/-- **Berg integral representation (`eq:fr5`) on $\mathbb{C} \setminus (-\infty, -1]$:** for
$0 < r < 1$ and $1 + z \in \mathbb{C} \setminus (-\infty, 0]$,
$f_r(z) = \alpha_r + \int_1^\infty \left(\frac{t}{1 + t^2} - \frac{1}{t + z}\right)
t \sigma_r(t)\, dt$. -/
theorem bergFn_eq_fr5 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane) :
    bergFn r z = (bergAlpha r : ℂ) +
      ∫ t in Ioi (1 : ℝ), ((t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + z)⁻¹) *
        ((t * bergSigma r t : ℝ) : ℂ) := by
  let V : Set ℂ := {w : ℂ | 1 + w ∈ Complex.slitPlane}
  have hV_open : IsOpen V := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hV_pre : IsPreconnected V := by
    have hsp : IsPreconnected Complex.slitPlane := by
      open scoped ComplexOrder in
      exact ((Complex.starConvex_slitPlane zero_lt_one).isPathConnected
        Complex.one_mem_slitPlane).isConnected.isPreconnected
    have himg : (fun w : ℂ ↦ w - 1) '' Complex.slitPlane = V := by
      ext w
      simp only [V, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [sub_add_cancel] using hu
      · intro hw
        exact ⟨1 + w, hw, by ring⟩
    rw [← himg]
    exact hsp.image _ (by fun_prop)
  have hH_sub_V : UpperHalfPlane.upperHalfPlaneSet ⊆ V := fun w hw ↦
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using ne_of_gt hw))
  have hV_sub_dom : V ⊆ {w : ℂ | w.im ≠ 0 ∨ max (-1) (-r⁻¹) < w.re} := fun w hw ↦ by
    have hneg1 : -r⁻¹ < -1 := by linarith [(one_lt_inv₀ hr0).mpr hr1]
    rcases Complex.mem_slitPlane_iff.mp hw with hre | him
    · right
      simp only [Complex.add_re, Complex.one_re] at hre
      exact lt_of_le_of_lt (max_le le_rfl hneg1.le) (by linarith)
    · left
      simpa using him
  have hf_an : AnalyticOnNhd ℂ (bergFn r) V := (analyticOnNhd_bergFn hr0).mono hV_sub_dom
  let F : ℂ → ℝ → ℂ := fun w t ↦
    ((t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + w)⁻¹) * ((t * bergSigma r t : ℝ) : ℂ)
  let G : ℂ → ℂ := fun w ↦ (bergAlpha r : ℂ) + ∫ t in Ioi (1 : ℝ), F w t
  have hint_weight := integrableOn_mul_bergSigma_div_one_add_sq hr0 hr1
  have hbound_loc : ∀ w₀ ∈ V, ∃ δ > 0, ∃ c > 0,
      ∀ w ∈ Metric.ball w₀ δ, ∀ t ∈ Ioi (1 : ℝ), c * (1 + t) ≤ ‖(t : ℂ) + w‖ := fun w₀ hw₀ ↦ by
    have hw₀' : 0 < 1 + w₀.re ∨ w₀.im ≠ 0 := by
      simpa [V, Complex.mem_slitPlane_iff] using hw₀
    have hex_eta :
        ∃ δ > 0, ∀ w ∈ Metric.ball w₀ δ, ∀ t ∈ Ioi (1 : ℝ), δ ≤ ‖(t : ℂ) + w‖ := by
      rcases hw₀' with hre | him
      · refine ⟨(1 + w₀.re) / 2, by positivity, fun w hw t ht ↦ ?_⟩
        have hdist : |w.re - w₀.re| < (1 + w₀.re) / 2 := by
          calc |w.re - w₀.re| = |(w - w₀).re| := by simp
            _ ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
            _ < (1 + w₀.re) / 2 := mem_ball_iff_norm.mp hw
        have hre_gt : (1 + w₀.re) / 2 < ((t : ℂ) + w).re := by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith [(abs_lt.mp hdist).1, mem_Ioi.mp ht]
        exact le_trans hre_gt.le (Complex.abs_re_le_norm _ |>.trans' (le_abs_self _))
      · refine ⟨|w₀.im| / 2, half_pos (abs_pos.mpr him), fun w hw t _ ↦ ?_⟩
        have hdist : |w.im - w₀.im| < |w₀.im| / 2 := by
          calc |w.im - w₀.im| = |(w - w₀).im| := by simp
            _ ≤ ‖w - w₀‖ := Complex.abs_im_le_norm _
            _ < |w₀.im| / 2 := mem_ball_iff_norm.mp hw
        have him_ge : |w₀.im| / 2 ≤ |w.im| := by
          linarith [abs_sub_abs_le_abs_sub w₀.im w.im, abs_sub_comm w₀.im w.im ▸ hdist]
        have him_eq : |w.im| = |((t : ℂ) + w).im| := by simp
        exact (him_ge.trans_eq him_eq).trans (Complex.abs_im_le_norm _)
    obtain ⟨δ, hδ, hδ_lo⟩ := hex_eta
    let R : ℝ := 2 * (1 + ‖w₀‖ + δ)
    have hR2 : 2 ≤ R := by nlinarith [norm_nonneg w₀]
    let c : ℝ := min (δ / (1 + R)) (1 / 4)
    have hc : 0 < c := lt_min (div_pos hδ (by positivity)) (by norm_num)
    refine ⟨δ, hδ, c, hc, fun w hw t ht ↦ ?_⟩
    have ht1 : 1 < t := ht
    have ht_nonneg : 0 ≤ t := by linarith
    have hwnorm : ‖w‖ ≤ ‖w₀‖ + δ := by
      calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by ring_nf
        _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + δ := by linarith [mem_ball_iff_norm.mp hw]
    rcases le_or_gt t R with hle | hgt
    · calc c * (1 + t) ≤ (δ / (1 + R)) * (1 + t) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (δ / (1 + R)) * (1 + R) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le (by positivity))
        _ = δ := by field_simp [show (1 + R : ℝ) ≠ 0 by positivity]
        _ ≤ ‖(t : ℂ) + w‖ := hδ_lo w hw t ht
    · have htri : t / 2 ≤ ‖(t : ℂ) + w‖ := by
        have h1 : ‖(t : ℂ)‖ - ‖w‖ ≤ ‖(t : ℂ) + w‖ := by
          have := norm_add_le ((t : ℂ) + w) (-w)
          simpa using this
        have h2 : ‖(t : ℂ)‖ = t := by
          rw [Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
        linarith
      calc c * (1 + t) ≤ (1 / 4) * (1 + t) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (1 / 4) * (2 * t) := by linarith
        _ = t / 2 := by ring
        _ ≤ ‖(t : ℂ) + w‖ := htri
  have hG_diff : DifferentiableOn ℂ G V := fun w₀ hw₀ ↦ by
    obtain ⟨δ, hδ, c, hc, hlo⟩ := hbound_loc w₀ hw₀
    let μI : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
    have hmeas_sig : Measurable (fun t : ℝ ↦ ((t * bergSigma r t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_id.mul (measurable_bergSigma r))
    have hmeasF : ∀ w : ℂ, Measurable (F w) := fun w ↦
      ((Complex.continuous_ofReal.measurable.div (by fun_prop)).sub
        ((Complex.continuous_ofReal.measurable.add measurable_const).inv)).mul hmeas_sig
    let F' : ℂ → ℝ → ℂ := fun w t ↦ (((t : ℂ) + w) ^ 2)⁻¹ * ((t * bergSigma r t : ℝ) : ℂ)
    have hF'meas : Measurable (F' w₀) :=
      (((Complex.continuous_ofReal.measurable.add measurable_const).pow_const 2).inv).mul
        hmeas_sig
    have hFw₀_int : Integrable (F w₀) μI := by
      let M : ℝ := (max ‖w₀‖ 1) / c
      refine (hint_weight.const_mul M).mono' (hmeasF w₀).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have htw_lo : c * (1 + t) ≤ ‖(t : ℂ) + w₀‖ := hlo w₀ (Metric.mem_ball_self hδ) t ht
      have htw_pos : 0 < ‖(t : ℂ) + w₀‖ := lt_of_lt_of_le (by positivity) htw_lo
      have htw_ne : (t : ℂ) + w₀ ≠ 0 := norm_pos_iff.mp htw_pos
      have h1t2 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0)
      have hF_eq : F w₀ t =
          (((t : ℂ) * w₀ - 1) / ((t : ℂ) + w₀)) *
            (((t * bergSigma r t / (1 + t ^ 2) : ℝ) : ℂ)) := by
        dsimp only [F]; push_cast; field_simp [htw_ne, h1t2]; ring
      rw [hF_eq, norm_mul]
      have hfac1 : ‖((t : ℂ) * w₀ - 1) / ((t : ℂ) + w₀)‖ ≤ M := by
        rw [norm_div]
        have hnum : ‖(t : ℂ) * w₀ - 1‖ ≤ max ‖w₀‖ 1 * (1 + t) := by
          calc ‖(t : ℂ) * w₀ - 1‖ ≤ ‖(t : ℂ) * w₀‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = t * ‖w₀‖ + 1 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_one]
            _ ≤ max ‖w₀‖ 1 * t + max ‖w₀‖ 1 * 1 := by
                have ht0 : 0 ≤ t := by linarith
                nlinarith [le_max_left ‖w₀‖ 1, le_max_right ‖w₀‖ 1]
            _ = max ‖w₀‖ 1 * (1 + t) := by ring
        calc ‖(t : ℂ) * w₀ - 1‖ / ‖(t : ℂ) + w₀‖
            ≤ (max ‖w₀‖ 1 * (1 + t)) / (c * (1 + t)) :=
              div_le_div₀ (by positivity) hnum (by positivity) htw_lo
          _ = M := by dsimp only [M]; field_simp [show (1 + t : ℝ) ≠ 0 by positivity, hc.ne']
      have hsig_nonneg : 0 ≤ t * bergSigma r t / (1 + t ^ 2) :=
        div_nonneg (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)) (by positivity)
      have hM_nonneg : 0 ≤ M := div_nonneg (by positivity) hc.le
      have hfac2 : ‖((t * bergSigma r t / (1 + t ^ 2) : ℝ) : ℂ)‖ =
          t * bergSigma r t / (1 + t ^ 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hsig_nonneg]
      rw [hfac2]
      exact mul_le_mul_of_nonneg_right hfac1 hsig_nonneg
    have h_bound : ∀ᵐ t ∂μI, ∀ w ∈ Metric.ball w₀ δ,
        ‖F' w t‖ ≤ c⁻¹ ^ 2 * (t * bergSigma r t / (1 + t ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
      have htw_lo : c * (1 + t) ≤ ‖(t : ℂ) + w‖ := hlo w hw t ht
      have h1t2_le : 1 + t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
      have hnorm : ‖F' w t‖ = (‖(t : ℂ) + w‖ ^ 2)⁻¹ * (t * bergSigma r t) := by
        dsimp only [F']
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1))]
      rw [hnorm]
      have hinv_le : (‖(t : ℂ) + w‖ ^ 2)⁻¹ ≤ c⁻¹ ^ 2 * (1 + t ^ 2)⁻¹ := by
        calc (‖(t : ℂ) + w‖ ^ 2)⁻¹ ≤ ((c * (1 + t)) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) htw_lo 2)
          _ = c⁻¹ ^ 2 * ((1 + t) ^ 2)⁻¹ := by rw [mul_pow, mul_inv, inv_pow]
          _ ≤ c⁻¹ ^ 2 * (1 + t ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1t2_le) (by positivity)
      calc (‖(t : ℂ) + w‖ ^ 2)⁻¹ * (t * bergSigma r t)
          ≤ (c⁻¹ ^ 2 * (1 + t ^ 2)⁻¹) * (t * bergSigma r t) :=
            mul_le_mul_of_nonneg_right hinv_le
              (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1))
        _ = c⁻¹ ^ 2 * (t * bergSigma r t / (1 + t ^ 2)) := by ring
    have h_diff : ∀ᵐ t ∂μI, ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (fun x ↦ F x t) (F' w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
      have htw_ne : (t : ℂ) + w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hlo w hw t ht))
      have hlin : HasDerivAt (fun x : ℂ ↦ (t : ℂ) + x) 1 w := by
        simpa using (hasDerivAt_id w).const_add (t : ℂ)
      have hinv : HasDerivAt (fun x : ℂ ↦ ((t : ℂ) + x)⁻¹) (-1 / ((t : ℂ) + w) ^ 2) w :=
        hlin.inv htw_ne
      have hsub : HasDerivAt (fun x : ℂ ↦ (t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + x)⁻¹)
          (((t : ℂ) + w) ^ 2)⁻¹ w := by
        simpa [neg_div, neg_neg, one_div] using hinv.const_sub ((t : ℂ) / (1 + (t : ℂ) ^ 2))
      exact hsub.mul_const ((t * bergSigma r t : ℝ) : ℂ)
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall fun w ↦ (hmeasF w).aestronglyMeasurable) hFw₀_int
      hF'meas.aestronglyMeasurable h_bound (hint_weight.const_mul (c⁻¹ ^ 2)) h_diff).2
    exact (hderiv.const_add (bergAlpha r : ℂ)).differentiableAt.differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G V := hG_diff.analyticOnNhd hV_open
  have hH_eq : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, bergFn r w = G w := fun w hw ↦ by
    have hrep := representsBergPick_bergFn hr0 hr1
    rw [hrep.apply_eq hw]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    dsimp only [G]
    congr 1
    let φw : ℝ → ENNReal := fun t ↦ ENNReal.ofReal (bergPhi r t)
    have hφ_meas : AEMeasurable φw volume := (measurable_bergPhi r).ennreal_ofReal.aemeasurable
    have hφ_lt : ∀ᵐ t ∂volume, φw t < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_lt]
    have hcongr1 : ∫ t : ℝ, (φw t).toReal • Complex.bergPickKernel t w ∂volume =
        ∫ t : ℝ, Complex.bergPickKernel (-t) w * ((bergPhi r (-t) : ℝ) : ℂ) ∂volume := by
      rw [← integral_neg_eq_self (fun t ↦ (φw t).toReal • Complex.bergPickKernel t w) volume]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [φw, ENNReal.toReal_ofReal (bergPhi_nonneg hr0 hr1), Complex.real_smul, mul_comm]
    rw [hcongr1]
    rw [show (fun t : ℝ ↦ Complex.bergPickKernel (-t) w * ((bergPhi r (-t) : ℝ) : ℂ)) = F w from by
      ext t
      have hker : Complex.bergPickKernel (-t) w =
          (t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + w)⁻¹ := by
        rw [Complex.bergPickKernel_def]
        push_cast
        rw [show (-t : ℂ) - w = -((t : ℂ) + w) by ring, inv_neg, neg_div, sub_neg_eq_add,
          show (-t : ℂ) ^ 2 = (t : ℂ) ^ 2 by ring]
        ring
      rw [hker, bergPhi_neg_eq_mul_bergSigma hr0 hr1]]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have hle : t ≤ 1 := not_lt.mp ht
      simp [bergSigma_of_le_one hle]).symm
  have hI_H : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
  have hfg : bergFn r =ᶠ[𝓝 I] G :=
    Eventually.mono (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hI_H) hH_eq
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hG_an hV_pre (hH_sub_V hI_H) hfg hz

/-- Second identity in Equation `\label{eq:sig}`:
$\int_1^\infty \frac{\sigma_r(t)}{1 + t^2}\, dt = \alpha_r - r$. -/
theorem integral_bergSigma_div_one_add_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in Ioi (1 : ℝ), bergSigma r t / (1 + t ^ 2) = bergAlpha r - r := by
  have hz0 : (1 + (0 : ℂ)) ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  have heq := bergFn_eq_fr5 hr0 hr1 hz0
  rw [bergFn_zero] at heq
  have hint : Integrable (fun t : ℝ ↦ (((-(bergSigma r t / (1 + t ^ 2))) : ℝ) : ℂ))
      (volume.restrict (Ioi (1 : ℝ))) :=
    (integrableOn_bergSigma_div_one_add_sq hr0 hr1).neg.ofReal
  have hcongr : ∫ t in Ioi (1 : ℝ), ((t : ℂ) / (1 + (t : ℂ) ^ 2) - ((t : ℂ) + 0)⁻¹) *
        ((t * bergSigma r t : ℝ) : ℂ) =
      ∫ t in Ioi (1 : ℝ), (((-(bergSigma r t / (1 + t ^ 2))) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have h1t2 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0)
    push_cast
    field_simp [ht0, h1t2]
    ring
  rw [hcongr] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  have hre_int : (∫ t in Ioi (1 : ℝ), (((-(bergSigma r t / (1 + t ^ 2))) : ℝ) : ℂ)).re =
      -∫ t in Ioi (1 : ℝ), bergSigma r t / (1 + t ^ 2) := by
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply, Complex.ofReal_re, integral_neg] at hcomm
    exact hcomm.symm
  rw [hre_int] at hre
  linarith

end Papers.arxiv_2402_08378

end

end
