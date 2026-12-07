module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_20452.SingularTransforms
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicDtN

import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.ConormalAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Crest Asymptotic Extraction and Periodic Conormal Remainders

This module provides asymptotic little-$o$, symmetric second-difference, and coefficient-extraction
lemmas near $u = 0$ on power and logarithmic scales, together with the $2\pi$-periodic
$C^2$-conormal remainder predicate `IsConormalPeriodicRem` and its algebraic closure properties.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20452.mem_nhdsNE_Ioo_sdiff_zero`,
  `Papers.arxiv_2410_20452.periodic_deriv_of_periodic`:
  punctured-neighborhood basis helper and $2\pi$-periodicity of derivatives.
* `Papers.arxiv_2410_20452.tendsto_abs_rpow_nhdsNE_zero`,
  `Papers.arxiv_2410_20452.isLittleO_abs_rpow_of_lt`,
  `Papers.arxiv_2410_20452.isLittleO_one_abs_rpow_of_neg`,
  `Papers.arxiv_2410_20452.isLittleO_abs_rpow_one_of_pos`,
  `Papers.arxiv_2410_20452.isLittleO_one_log_abs`,
  `Papers.arxiv_2410_20452.isLittleO_abs_rpow_self_mul_log`,
  `Papers.arxiv_2410_20452.isLittleO_abs_rpow_mul_log_of_lt`,
  `Papers.arxiv_2410_20452.tendsto_abs_rpow_mul_log_nhdsNE_zero`,
  `Papers.arxiv_2410_20452.isLittleO_abs_rpow_mul_log_one_of_pos`:
  asymptotic dominance relations along `𝓝[≠] 0` across power and logarithmic scales.
* `Papers.arxiv_2410_20452.symm_sub_zero_isBigO_sq_of_contDiffOn`,
  `Papers.arxiv_2410_20452.eq_zero_of_const_add_isLittleO`,
  `Papers.arxiv_2410_20452.eq_zero_of_mul_abs_rpow_add_isLittleO`,
  `Papers.arxiv_2410_20452.eq_zero_of_mul_log_add_isLittleO`,
  `Papers.arxiv_2410_20452.eq_zero_of_mul_abs_rpow_mul_log_add_isLittleO`:
  quadratic symmetric second-difference bound for $C^2$ functions and coefficient-extraction
  lemmas at $u = 0$.
* `Papers.arxiv_2410_20452.IsConormalPeriodicRem`,
  `Papers.arxiv_2410_20452.isConormalPeriodicRem_iff`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.zero`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.neg`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.smul`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.add`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.sub`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.of_le`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.periodicSymmExt_abs_rpow`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.mul_periodicSymmExt_abs_rpow`,
  `Papers.arxiv_2410_20452.IsConormalPeriodicRem.sq`:
  $2\pi$-periodic $C^2$-conormal remainder predicate and closure laws.
* `Papers.arxiv_2410_20452.exists_nontrivial_isConormalPeriodicRem`:
  concrete non-vacuity witness showing nontrivial $2\pi$-periodic functions satisfy
  `IsConormalPeriodicRem`.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Remainder calculus and asymptotic extraction supporting the proofs of Theorem 1 and Theorem 2.

## Formalization Notes

- `IsConormalPeriodicRem R α` formalizes the $2\pi$-periodic $C^2$-conormal remainder
  regularity needed for $K_\infty = -\mathcal{H}\partial_u$ to act soundly on the asymptotic
  remainders in Theorems 1 and 2 (`LeadingExponent.lean`, `PeakedStokesExponents.lean`), making
  explicit the differentiation and remainder-bounding regularity used implicitly in `main.tex`.
-/

public section

namespace Papers.arxiv_2410_20452

open scoped Topology
open MeasureTheory PaperLib.MeasureTheory Filter Set Asymptotics

/-! ### 1. Asymptotic Scale Comparisons and Coefficient Extraction at `u = 0` -/

section AsymptoticHelpers

/-- Punctured open interval `(-r, r) \ {0}` lies in `𝓝[≠] 0` for any `0 < r`. -/
theorem mem_nhdsNE_Ioo_sdiff_zero {r : ℝ} (hr : 0 < r) :
    Ioo (-r) r \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
  mem_nhdsWithin.mpr ⟨Ioo (-r) r, isOpen_Ioo, ⟨neg_lt_zero.mpr hr, hr⟩,
    fun _ hx ↦ ⟨hx.1, hx.2⟩⟩

/-- Derivative of a `2π`-periodic function is `2π`-periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  have heq : (fun t : ℝ ↦ f (t + 2 * Real.pi)) = f := funext hf
  have h1 := deriv_comp_add_const f (2 * Real.pi) x
  rw [heq] at h1
  exact h1.symm

private lemma ae_eq_of_periodic_ae_eq_Ioo {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hfg : f =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] g) : f =ᵐ[volume] g :=
  (ae_eq_periodicSymmExt_of_periodic hf hfg).trans
    (ae_eq_periodicSymmExt_of_periodic hg EventuallyEq.rfl).symm

private lemma aestronglyMeasurable_of_periodic_ae_eq_Ioo {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi))
    (hmeas : AEStronglyMeasurable f (volume.restrict (Ioo (-Real.pi) Real.pi))) :
    AEStronglyMeasurable f volume :=
  (aestronglyMeasurable_periodicSymmExt hmeas).congr
    (ae_eq_periodicSymmExt_of_periodic hf EventuallyEq.rfl).symm

/-- `|u| ^ p` tends to `0` along `𝓝[≠] 0` for `0 < p`. -/
theorem tendsto_abs_rpow_nhdsNE_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ ↦ |u| ^ p) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Tendsto (fun u : ℝ ↦ |u| ^ p) (𝓝 (0 : ℝ)) (𝓝 (|0| ^ p)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousAt.tendsto
  rw [abs_zero, Real.zero_rpow hp.ne'] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- `|u| ^ q =o[𝓝[≠] 0] |u| ^ p` whenever `p < q`. -/
theorem isLittleO_abs_rpow_of_lt {p q : ℝ} (hpq : p < q) :
    (fun u : ℝ ↦ |u| ^ q) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_abs_rpow_nhdsNE_zero (sub_pos.mpr hpq)).eventually (Metric.ball_mem_nhds 0 hc)]
    with u (hu : u ≠ 0) hball
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
  have hball' : |u| ^ (q - p) < c := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)] using hball
  calc |u| ^ q = |u| ^ (q - p) * |u| ^ p := by
        rw [← Real.rpow_add (abs_pos.mpr hu), sub_add_cancel]
    _ ≤ c * |u| ^ p := mul_le_mul_of_nonneg_right hball'.le (Real.rpow_nonneg (abs_nonneg u) _)

/-- `1 =o[𝓝[≠] 0] |u| ^ p` whenever `p < 0`. -/
theorem isLittleO_one_abs_rpow_of_neg {p : ℝ} (hp : p < 0) :
    (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p := by
  have h1 : (fun u : ℝ ↦ |u| ^ (0 : ℝ)) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p :=
    isLittleO_abs_rpow_of_lt hp
  simpa [Real.rpow_zero] using h1

/-- `|u| ^ q =o[𝓝[≠] 0] 1` whenever `0 < q`. -/
theorem isLittleO_abs_rpow_one_of_pos {q : ℝ} (hq : 0 < q) :
    (fun u : ℝ ↦ |u| ^ q) =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
  have h1 : (fun u : ℝ ↦ |u| ^ q) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (0 : ℝ) :=
    isLittleO_abs_rpow_of_lt hq
  simpa [Real.rpow_zero] using h1

/-- `1 =o[𝓝[≠] 0] log |u|`. -/
theorem isLittleO_one_log_abs :
    (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| := by
  rw [isLittleO_iff]
  intro c hc
  set r := min (1 / 2 : ℝ) (Real.exp (-1 / c))
  have hr : 0 < r := lt_min (by norm_num) (Real.exp_pos _)
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2
  have hu_lt : |u| < r := abs_lt.mpr hu.1
  have hlog_neg : Real.log |u| < 0 :=
    Real.log_neg hu_pos ((hu_lt.trans_le (min_le_left _ _)).trans (by norm_num))
  have hlog_le : Real.log |u| ≤ -1 / c := by
    calc Real.log |u| ≤ Real.log r := Real.log_le_log hu_pos hu_lt.le
      _ ≤ Real.log (Real.exp (-1 / c)) := Real.log_le_log hr (min_le_right _ _)
      _ = -1 / c := Real.log_exp _
  rw [Real.norm_eq_abs, abs_one, Real.norm_eq_abs, abs_of_neg hlog_neg]
  have hpos_ge : 1 / c ≤ -Real.log |u| := by
    have hneg_eq : 1 / c = -(-1 / c) := by ring
    linarith
  calc (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
    _ ≤ c * (-Real.log |u|) := mul_le_mul_of_nonneg_left hpos_ge hc.le

/-- `|u| ^ p =o[𝓝[≠] 0] (|u| ^ p * log |u|)` for any `p : ℝ`. -/
theorem isLittleO_abs_rpow_self_mul_log (p : ℝ) :
    (fun u : ℝ ↦ |u| ^ p) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p * Real.log |u| := by
  simpa only [mul_one] using
    (isBigO_refl (fun u : ℝ ↦ |u| ^ p) (𝓝[≠] 0)).mul_isLittleO isLittleO_one_log_abs

/-- `|u| ^ q =o[𝓝[≠] 0] (|u| ^ p * log |u|)` whenever `p < q`. -/
theorem isLittleO_abs_rpow_mul_log_of_lt {p q : ℝ} (hpq : p < q) :
    (fun u : ℝ ↦ |u| ^ q) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p * Real.log |u| := by
  rw [isLittleO_iff]
  intro c hc
  set r := min (Real.exp (-1 : ℝ)) (c ^ (1 / (q - p)))
  have hr : 0 < r := lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos hc _)
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2
  have hu_lt : |u| < r := abs_lt.mpr hu.1
  have hlog_le : Real.log |u| ≤ -1 := by
    calc Real.log |u| ≤ Real.log r := Real.log_le_log hu_pos hu_lt.le
      _ ≤ Real.log (Real.exp (-1 : ℝ)) := Real.log_le_log hr (min_le_left _ _)
      _ = -1 := Real.log_exp _
  have hlog_neg : Real.log |u| < 0 := by linarith
  have hsub : |u| ^ (q - p) ≤ c := by
    calc |u| ^ (q - p) ≤ r ^ (q - p) :=
          Real.rpow_le_rpow hu_pos.le hu_lt.le (sub_pos.mpr hpq).le
      _ ≤ (c ^ (1 / (q - p))) ^ (q - p) :=
          Real.rpow_le_rpow (by positivity) (min_le_right _ _) (sub_pos.mpr hpq).le
      _ = c := by
          rw [← Real.rpow_mul hc.le, one_div_mul_cancel (sub_ne_zero.mpr hpq.ne'), Real.rpow_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _),
    abs_of_neg hlog_neg]
  calc |u| ^ q = |u| ^ (q - p) * (|u| ^ p * 1) := by
        rw [mul_one, ← Real.rpow_add hu_pos, sub_add_cancel]
    _ ≤ c * (|u| ^ p * (-Real.log |u|)) := by gcongr; linarith

/-- `|u| ^ p * log |u|` tends to `0` along `𝓝[≠] 0` for `0 < p`. -/
theorem tendsto_abs_rpow_mul_log_nhdsNE_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ ↦ |u| ^ p * Real.log |u|) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ |u| ^ p) (𝓝[≠] 0) (𝓝 0) := tendsto_abs_rpow_nhdsNE_zero hp
  have h2 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
    Real.continuous_mul_log.tendsto 0
  rw [zero_mul] at h2
  have h3 := (h2.comp h1).const_mul (1 / p)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  dsimp only [Function.comp_apply]
  rw [Real.log_rpow (abs_pos.mpr hu)]
  field_simp [hp.ne']

/-- `|u| ^ p * log |u| =o[𝓝[≠] 0] 1` for `0 < p`. -/
theorem isLittleO_abs_rpow_mul_log_one_of_pos {p : ℝ} (hp : 0 < p) :
    (fun u : ℝ ↦ |u| ^ p * Real.log |u|) =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
  rw [isLittleO_one_iff]
  exact tendsto_abs_rpow_mul_log_nhdsNE_zero hp

/-- Symmetric second-difference estimate `(1 / 2) * (F u + F (-u)) - F 0 = O(|u| ^ 2)` for any
function `F` that is $C^2$ on an open interval `(-δ, δ)`. -/
theorem symm_sub_zero_isBigO_sq_of_contDiffOn {F : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Ioo (-δ) δ)) :
    (fun u : ℝ ↦ (1 / 2) * (F u + F (-u)) - F 0) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 : ℝ) := by
  have h1 : ContDiffOn ℝ ((1 : ℕ) + 1) F (Ioo (-δ) δ) := hF
  obtain ⟨hd, hcd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mp h1
  have hcd1' : ContDiffOn ℝ 1 (deriv F) (Ioo (-δ) δ) := by simpa using hcd1
  have hdd : DifferentiableOn ℝ (deriv F) (Ioo (-δ) δ) := hcd1'.differentiableOn one_ne_zero
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hsub : Icc (-r) r ⊆ Ioo (-δ) δ := fun _ hx ↦ by
    dsimp only [r] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_dd : ContinuousOn (fun x : ℝ ↦ |deriv (deriv F) x|) (Icc (-r) r) :=
    continuous_abs.comp_continuousOn
      (((hcd1'.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).mono hsub).congr
        fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioo (hsub hx)).symm)
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_Icc (a := -r) (b := r)).exists_isMaxOn
    ⟨0, ⟨by linarith, by linarith⟩⟩ hcont_dd
  set M := |deriv (deriv F) z₀| + 1
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  refine IsBigO.of_bound M ?_
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_le : |u| ≤ r := (abs_lt.mpr hu.1).le
  have hlin_bound : ∀ v : ℝ, |v| ≤ r → |F v - F 0 - v * deriv F 0| ≤ M * |v| ^ 2 := by
    intro v hv
    set ψ : ℝ → ℝ := fun s ↦ (F s - F 0) - s * deriv F 0
    have hψ_deriv : ∀ t ∈ uIcc 0 v,
        HasDerivWithinAt ψ (deriv F t - deriv F 0) (uIcc 0 v) t := fun t ht ↦ by
      have hsub_v : uIcc 0 v ⊆ Ioo (-δ) δ :=
        (uIcc_subset_Icc (abs_le.mp (by rw [abs_zero]; exact hr.le)) (abs_le.mp hv)).trans hsub
      have hd_t : HasDerivAt F (deriv F t) t :=
        (hd.differentiableAt (isOpen_Ioo.mem_nhds (hsub_v ht))).hasDerivAt
      have hd_lin : HasDerivAt (fun s : ℝ ↦ s * deriv F 0) (1 * deriv F 0) t :=
        (hasDerivAt_id t).mul_const (deriv F 0)
      have hfun : ψ = fun s : ℝ ↦ (F s - F 0) - s * deriv F 0 := rfl
      rw [hfun, show deriv F t - deriv F 0 = deriv F t - 1 * deriv F 0 by ring]
      exact ((hd_t.sub_const (F 0)).sub hd_lin).hasDerivWithinAt
    have hmv := (convex_uIcc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * |v|)
      hψ_deriv
      (fun t ht ↦ by
        have ht_le : |t| ≤ |v| := by
          rcases le_total 0 v with hv0 | hv0
          · rw [uIcc_of_le hv0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg hv0]; exact ht.2
          · rw [uIcc_of_ge hv0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hv0]; linarith [ht.1]
        have hsub_t : uIcc 0 t ⊆ Icc (-r) r :=
          uIcc_subset_Icc (abs_le.mp (by rw [abs_zero]; exact hr.le))
            (abs_le.mp (ht_le.trans hv))
        have hmv2 := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
          (fun s hs ↦ ((hdd.differentiableAt (isOpen_Ioo.mem_nhds (hsub (hsub_t hs)))).hasDerivAt
            ).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs]
            have hle_z : |deriv (deriv F) s| ≤ |deriv (deriv F) z₀| := hz₀ (hsub_t hs)
            linarith)
          left_mem_uIcc right_mem_uIcc
        rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmv2
        exact hmv2.trans (mul_le_mul_of_nonneg_left ht_le hM0))
      left_mem_uIcc right_mem_uIcc
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmv
    have heq_v : |F v - F 0 - v * deriv F 0| = |ψ v| := rfl
    rw [heq_v]
    calc |ψ v| ≤ M * |v| * |v| := hmv
      _ = M * |v| ^ 2 := by ring
  have h1_u := hlin_bound u hu_le
  have h1_nu := hlin_bound (-u) (by rwa [abs_neg])
  rw [abs_neg] at h1_nu
  have hid : (1 / 2) * (F u + F (-u)) - F 0 =
      (1 / 2) * (F u - F 0 - u * deriv F 0) + (1 / 2) * (F (-u) - F 0 - (-u) * deriv F 0) := by
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two,
    abs_of_nonneg (sq_nonneg |u|), hid]
  calc |(1 / 2) * (F u - F 0 - u * deriv F 0) + (1 / 2) * (F (-u) - F 0 - (-u) * deriv F 0)|
      ≤ |(1 / 2) * (F u - F 0 - u * deriv F 0)| +
          |(1 / 2) * (F (-u) - F 0 - (-u) * deriv F 0)| := abs_add_le _ _
    _ = (1 / 2) * |F u - F 0 - u * deriv F 0| +
          (1 / 2) * |F (-u) - F 0 - (-u) * deriv F 0| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2) * (M * |u| ^ 2) + (1 / 2) * (M * |u| ^ 2) := by gcongr
    _ = M * |u| ^ 2 := by ring

/-- Extract `c₀ = 0` from `c₀ + r u =ᶠ[𝓝[≠] 0] 0` and `r =o[𝓝[≠] 0] 1`. -/
theorem eq_zero_of_const_add_isLittleO {c₀ : ℝ} {r : ℝ → ℝ}
    (heq : (fun u : ℝ ↦ c₀ + r u) =ᶠ[𝓝[≠] 0] 0)
    (hr : r =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ)) : c₀ = 0 := by
  by_contra hc₀
  have hpos : 0 < |c₀| / 2 := half_pos (abs_pos.mpr hc₀)
  obtain ⟨u, hequ, hru⟩ := (heq.and ((isLittleO_iff.mp hr) hpos)).exists
  rw [Pi.zero_apply] at hequ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hru
  have h1 : |c₀| = |r u| := by
    have : c₀ = -r u := eq_neg_of_add_eq_zero_left hequ
    rw [this, abs_neg]
  linarith [abs_pos.mpr hc₀]

/-- Extract `a = 0` from `a * |u| ^ p + r u =ᶠ[𝓝[≠] 0] 0` and `r =o[𝓝[≠] 0] |u| ^ p`. -/
theorem eq_zero_of_mul_abs_rpow_add_isLittleO {a p : ℝ} {r : ℝ → ℝ}
    (heq : (fun u : ℝ ↦ a * |u| ^ p + r u) =ᶠ[𝓝[≠] 0] 0)
    (hr : r =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| / 2 := half_pos (abs_pos.mpr ha)
  have hne0 : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ≠ 0 := self_mem_nhdsWithin
  obtain ⟨u, hu0, hequ, hru⟩ := (hne0.and (heq.and ((isLittleO_iff.mp hr) hpos))).exists
  rw [Pi.zero_apply] at hequ
  have hupos : 0 < |u| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hu0) p
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hupos] at hru
  have h1 : |a| * |u| ^ p = |r u| := by
    have : a * |u| ^ p = -r u := eq_neg_of_add_eq_zero_left hequ
    rw [← abs_of_pos hupos, ← abs_mul, this, abs_neg]
  have h2 : |a| / 2 * |u| ^ p < |a| * |u| ^ p :=
    mul_lt_mul_of_pos_right (half_lt_self (abs_pos.mpr ha)) hupos
  linarith

/-- Extract `a = 0` from `a * log |u| + r u =ᶠ[𝓝[≠] 0] 0` and `r =o[𝓝[≠] 0] log |u|`. -/
theorem eq_zero_of_mul_log_add_isLittleO {a : ℝ} {r : ℝ → ℝ}
    (heq : (fun u : ℝ ↦ a * Real.log |u| + r u) =ᶠ[𝓝[≠] 0] 0)
    (hr : r =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u|) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| / 2 := half_pos (abs_pos.mpr ha)
  have hmem : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) \ {0} :=
    mem_nhdsNE_Ioo_sdiff_zero (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨u, hu_lt, hequ, hru⟩ := (hmem.and (heq.and ((isLittleO_iff.mp hr) hpos))).exists
  rw [Pi.zero_apply] at hequ
  have hlog_neg : Real.log |u| < 0 :=
    Real.log_neg (abs_pos.mpr hu_lt.2) ((abs_lt.mpr hu_lt.1).trans (by norm_num))
  have hlog_abs : 0 < |(Real.log |u|)| := abs_pos.mpr hlog_neg.ne
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hru
  have h1 : |a| * |(Real.log |u|)| = |r u| := by
    have : a * Real.log |u| = -r u := eq_neg_of_add_eq_zero_left hequ
    rw [← abs_mul, this, abs_neg]
  have h2 : |a| / 2 * |(Real.log |u|)| < |a| * |(Real.log |u|)| :=
    mul_lt_mul_of_pos_right (half_lt_self (abs_pos.mpr ha)) hlog_abs
  linarith

/-- Extract `a = 0` from `a * (|u| ^ p * log |u|) + r u =ᶠ[𝓝[≠] 0] 0` and
`r =o[𝓝[≠] 0] (|u| ^ p * log |u|)`. -/
theorem eq_zero_of_mul_abs_rpow_mul_log_add_isLittleO {a p : ℝ} {r : ℝ → ℝ}
    (heq : (fun u : ℝ ↦ a * (|u| ^ p * Real.log |u|) + r u) =ᶠ[𝓝[≠] 0] 0)
    (hr : r =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p * Real.log |u|) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| / 2 := half_pos (abs_pos.mpr ha)
  have hmem : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) \ {0} :=
    mem_nhdsNE_Ioo_sdiff_zero (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨u, hu_lt, hequ, hru⟩ := (hmem.and (heq.and ((isLittleO_iff.mp hr) hpos))).exists
  rw [Pi.zero_apply] at hequ
  have hu_pos : 0 < |u| := abs_pos.mpr hu_lt.2
  have hlog_neg : Real.log |u| < 0 :=
    Real.log_neg hu_pos ((abs_lt.mpr hu_lt.1).trans (by norm_num))
  have hulog_abs : 0 < |(|u| ^ p * Real.log |u|)| :=
    abs_pos.mpr (mul_ne_zero (Real.rpow_pos_of_pos hu_pos p).ne' hlog_neg.ne)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hru
  have h1 : |a| * |(|u| ^ p * Real.log |u|)| = |r u| := by
    have : a * (|u| ^ p * Real.log |u|) = -r u := eq_neg_of_add_eq_zero_left hequ
    rw [← abs_mul, this, abs_neg]
  have h2 : |a| / 2 * |(|u| ^ p * Real.log |u|)| < |a| * |(|u| ^ p * Real.log |u|)| :=
    mul_lt_mul_of_pos_right (half_lt_self (abs_pos.mpr ha)) hulog_abs
  linarith

end AsymptoticHelpers

/-! ### 2. Periodic Conormal Remainder Class and Algebraic Closure -/

section ConormalRemainder

/-- `IsConormalPeriodicRem R α` packages the regularity and conormal remainder properties of
the higher-order term `R` in an asymptotic crest expansion on `(-π, π)`:
`R` is `2π`-periodic, continuous at `0` with `R 0 = 0`, bounded and $C^1$ on `(-π, π) \ {0}` with
measurable integrable derivative on `(-π, π)`, and satisfies `HasConormalOrder R α`. -/
def IsConormalPeriodicRem (R : ℝ → ℝ) (α : ℝ) : Prop :=
  Function.Periodic R (2 * Real.pi) ∧
  R 0 = 0 ∧
  ContinuousAt R 0 ∧
  ContDiffOn ℝ 1 R (Ioo (-Real.pi) Real.pi \ {0}) ∧
  AEStronglyMeasurable (deriv R) volume ∧
  IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi) ∧
  (∃ M : ℝ, ∀ y ∈ Ioo (-Real.pi) Real.pi, |R y| ≤ M) ∧
  HasConormalOrder R α

/-- Definitional expansion of `Papers.arxiv_2410_20452.IsConormalPeriodicRem`. -/
@[simp] theorem isConormalPeriodicRem_iff (R : ℝ → ℝ) (α : ℝ) :
    IsConormalPeriodicRem R α ↔
      Function.Periodic R (2 * Real.pi) ∧
      R 0 = 0 ∧
      ContinuousAt R 0 ∧
      ContDiffOn ℝ 1 R (Ioo (-Real.pi) Real.pi \ {0}) ∧
      AEStronglyMeasurable (deriv R) volume ∧
      IntegrableOn (deriv R) (Ioo (-Real.pi) Real.pi) ∧
      (∃ M : ℝ, ∀ y ∈ Ioo (-Real.pi) Real.pi, |R y| ≤ M) ∧
      HasConormalOrder R α := Iff.rfl

private lemma deriv_const_mul_fun' (c : ℝ) (f : ℝ → ℝ) :
    (deriv fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
  funext fun _ ↦ deriv_const_mul_field c

/-- The zero function satisfies `IsConormalPeriodicRem (fun _ ↦ 0) α` for all `α : ℝ`. -/
theorem IsConormalPeriodicRem.zero (α : ℝ) : IsConormalPeriodicRem (fun _ : ℝ ↦ (0 : ℝ)) α :=
  ⟨fun _ ↦ rfl, rfl, continuousAt_const, contDiffOn_const,
    by rw [deriv_const']; exact aestronglyMeasurable_const,
    by rw [deriv_const']; exact integrableOn_zero,
    ⟨0, fun _ _ ↦ by simp⟩,
    HasConormalOrder.zero α⟩

/-- Negation preserves `IsConormalPeriodicRem`. -/
theorem IsConormalPeriodicRem.neg {R : ℝ → ℝ} {α : ℝ} (h : IsConormalPeriodicRem R α) :
    IsConormalPeriodicRem (fun u ↦ -R u) α := by
  rcases h with ⟨hper, h0, hcont, hcd1, hmeas, hint, ⟨M, hM⟩, hcon⟩
  have hderiv : (deriv fun x ↦ -R x) = fun x ↦ -deriv R x := funext fun _ ↦ deriv.neg
  refine ⟨fun u ↦ by dsimp only; rw [hper u], by simp [h0], hcont.neg, hcd1.neg, ?_, ?_,
    ⟨M, fun y hy ↦ by rw [abs_neg]; exact hM y hy⟩, hcon.neg⟩
  · rw [hderiv]; exact hmeas.neg
  · rw [hderiv]; exact hint.neg

/-- Scalar multiplication preserves `IsConormalPeriodicRem`. -/
theorem IsConormalPeriodicRem.smul {R : ℝ → ℝ} {α : ℝ} (c : ℝ)
    (h : IsConormalPeriodicRem R α) : IsConormalPeriodicRem (fun u ↦ c * R u) α := by
  rcases h with ⟨hper, h0, hcont, hcd1, hmeas, hint, ⟨M, hM⟩, hcon⟩
  refine ⟨fun u ↦ by dsimp only; rw [hper u], by simp [h0],
    continuousAt_const.mul hcont, contDiffOn_const.mul hcd1, ?_, ?_,
    ⟨|c| * M, fun y hy ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM y hy) (abs_nonneg _)⟩,
    hcon.smul c⟩
  · rw [deriv_const_mul_fun']; exact hmeas.const_mul c
  · rw [deriv_const_mul_fun']; exact hint.const_mul c

/-- Addition preserves `IsConormalPeriodicRem`. -/
theorem IsConormalPeriodicRem.add {R₁ R₂ : ℝ → ℝ} {α : ℝ}
    (h₁ : IsConormalPeriodicRem R₁ α) (h₂ : IsConormalPeriodicRem R₂ α) :
    IsConormalPeriodicRem (fun u ↦ R₁ u + R₂ u) α := by
  rcases h₁ with ⟨hper₁, h0₁, hcont₁, hcd₁, hmeas₁, hint₁, ⟨M₁, hM₁⟩, hcon₁⟩
  rcases h₂ with ⟨hper₂, h0₂, hcont₂, hcd₂, hmeas₂, hint₂, ⟨M₂, hM₂⟩, hcon₂⟩
  have hU : IsOpen (Ioo (-Real.pi) Real.pi \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hd₁ : DifferentiableOn ℝ R₁ (Ioo (-Real.pi) Real.pi \ {0}) :=
    hcd₁.differentiableOn one_ne_zero
  have hd₂ : DifferentiableOn ℝ R₂ (Ioo (-Real.pi) Real.pi \ {0}) :=
    hcd₂.differentiableOn one_ne_zero
  have hae : deriv (fun x ↦ R₁ x + R₂ x) =ᵐ[volume] fun x ↦ deriv R₁ x + deriv R₂ x := by
    refine ae_eq_of_periodic_ae_eq_Ioo (periodic_deriv_of_periodic (hper₁.add hper₂))
      ((periodic_deriv_of_periodic hper₁).add (periodic_deriv_of_periodic hper₂)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    change deriv (R₁ + R₂) y = _
    exact deriv_add (hd₁.differentiableAt (hU.mem_nhds ⟨hy, hy0⟩))
      (hd₂.differentiableAt (hU.mem_nhds ⟨hy, hy0⟩))
  refine ⟨hper₁.add hper₂, by simp [h0₁, h0₂], hcont₁.add hcont₂, hcd₁.add hcd₂,
    (hmeas₁.add hmeas₂).congr hae.symm,
    (hint₁.add hint₂).congr_fun_ae (ae_restrict_of_ae hae.symm),
    ⟨M₁ + M₂, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hM₁ y hy) (hM₂ y hy))⟩,
    hcon₁.add hcon₂⟩

/-- Subtraction preserves `IsConormalPeriodicRem`. -/
theorem IsConormalPeriodicRem.sub {R₁ R₂ : ℝ → ℝ} {α : ℝ}
    (h₁ : IsConormalPeriodicRem R₁ α) (h₂ : IsConormalPeriodicRem R₂ α) :
    IsConormalPeriodicRem (fun u ↦ R₁ u - R₂ u) α := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Decreasing the conormal order preserves `IsConormalPeriodicRem`. -/
theorem IsConormalPeriodicRem.of_le {R : ℝ → ℝ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (h : IsConormalPeriodicRem R α₂) : IsConormalPeriodicRem R α₁ := by
  rcases h with ⟨hper, h0, hcont, hcd1, hmeas, hint, hbd, hcon⟩
  exact ⟨hper, h0, hcont, hcd1, hmeas, hint, hbd, hcon.mono hα⟩

private lemma contDiffAt_abs_rpow_ne {β u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ |x| ^ β) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ β :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
        dsimp only; rw [abs_of_neg hx]
    exact ((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hlt).ne').comp u
      contDiff_neg.contDiffAt).congr_of_eventuallyEq hev
  · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ β :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
        dsimp only; rw [abs_of_pos hx]
    exact (Real.contDiffAt_rpow_const_of_ne hgt.ne').congr_of_eventuallyEq hev

private lemma hasDerivAt_abs_rpow_ne {β u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ β) (β * |u| ^ (β - 1) * Real.sign u) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ β :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
        dsimp only; rw [abs_of_neg hx]
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp u
      (hasDerivAt_id u).neg).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_; simp [abs_of_neg hlt, Real.sign_of_neg hlt]
  · have hev : (fun x : ℝ ↦ |x| ^ β) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ β :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
        dsimp only; rw [abs_of_pos hx]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    simp [abs_of_pos hgt, Real.sign_of_pos hgt]

private lemma aestronglyMeasurable_of_periodic_contDiffOn {R : ℝ → ℝ}
    (hper : Function.Periodic R (2 * Real.pi))
    (hcd1 : ContDiffOn ℝ 1 R (Ioo (-Real.pi) Real.pi \ {0})) :
    AEStronglyMeasurable R volume := by
  have hU : IsOpen (Ioo (-Real.pi) Real.pi \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hR_cd_ae : AEStronglyMeasurable R (volume.restrict (Ioo (-Real.pi) Real.pi \ {0})) :=
    hcd1.continuousOn.aestronglyMeasurable hU.measurableSet
  have hset_ae : (Ioo (-Real.pi) Real.pi \ {0} : Set ℝ) =ᵐ[volume] Ioo (-Real.pi) Real.pi := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ hy ↦ absurd hy.1.1 hy.2) measure_empty, ?_⟩
    refine measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_) (measure_singleton 0)
    simp only [Set.mem_sdiff, hy1, true_and, not_not] at hy2
    exact hy2
  rw [Measure.restrict_congr_set hset_ae] at hR_cd_ae
  exact aestronglyMeasurable_of_periodic_ae_eq_Ioo hper hR_cd_ae

private lemma hasConormalOrder_congr_nhds {f g : ℝ → ℝ} {α : ℝ}
    (hfg : f =ᶠ[𝓝 (0 : ℝ)] g) (hg : HasConormalOrder g α) :
    HasConormalOrder f α := by
  rw [hasConormalOrder_def] at hg ⊢
  rcases hg with ⟨δ, hδ, hc, ho0, ho1, ho2⟩
  obtain ⟨r, hr, hreq⟩ := Metric.eventually_nhds_iff.mp hfg
  set δ' := min δ r
  have hδ' : 0 < δ' := lt_min hδ hr
  have hsub : Ioo (-δ') δ' \ {0} ⊆ Ioo (-δ) δ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have h_eq : ∀ y ∈ Ioo (-δ') δ', f y = g y := fun y hy ↦
    hreq (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.mpr hy).trans_le (min_le_right _ _))
  have h_ev0 : f =ᶠ[𝓝[≠] 0] g :=
    Filter.Eventually.mono (mem_nhdsNE_Ioo_sdiff_zero hδ') fun y hy ↦ h_eq y hy.1
  have h_ev1 : deriv f =ᶠ[𝓝[≠] 0] deriv g := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hδ'] with y hy
    have hloc : f =ᶠ[𝓝 y] g :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy.1) fun z hz ↦ h_eq z hz
    exact hloc.deriv_eq
  have h_ev2 : deriv (deriv f) =ᶠ[𝓝[≠] 0] deriv (deriv g) := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hδ'] with y hy
    have hloc : deriv f =ᶠ[𝓝 y] deriv g :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy.1) fun z hz ↦
        Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz)
          fun w hw ↦ h_eq w hw)
    exact hloc.deriv_eq
  exact ⟨δ', hδ', (hc.mono hsub).congr fun y hy ↦ h_eq y hy.1,
    ho0.congr' h_ev0.symm EventuallyEq.rfl,
    ho1.congr' h_ev1.symm EventuallyEq.rfl,
    ho2.congr' h_ev2.symm EventuallyEq.rfl⟩

/-- For `α < β` with `0 < β`, `periodicSymmExt (fun y ↦ |y| ^ β)` belongs to
`IsConormalPeriodicRem _ α`. -/
theorem IsConormalPeriodicRem.periodicSymmExt_abs_rpow {α β : ℝ}
    (hαβ : α < β) (hβ : 0 < β) :
    IsConormalPeriodicRem (periodicSymmExt fun y : ℝ ↦ |y| ^ β) α := by
  have hev_eq : periodicSymmExt (fun y : ℝ ↦ |y| ^ β) =ᶠ[𝓝 (0 : ℝ)] fun y : ℝ ↦ |y| ^ β :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩)
      fun _ hy ↦ periodicSymmExt_of_mem_Ioo hy
  have hcont0 : ContinuousAt (periodicSymmExt fun y : ℝ ↦ |y| ^ β) 0 :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ.le).continuousAt).congr_of_eventuallyEq
      hev_eq
  have hcd_base : ContDiffOn ℝ 1 (fun y : ℝ ↦ |y| ^ β) (Ioo (-Real.pi) Real.pi \ {0}) :=
    fun _ hu ↦ ((contDiffAt_abs_rpow_ne hu.2).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hcd1 : ContDiffOn ℝ 1 (periodicSymmExt fun y : ℝ ↦ |y| ^ β)
      (Ioo (-Real.pi) Real.pi \ {0}) :=
    hcd_base.congr fun _ hy ↦ periodicSymmExt_of_mem_Ioo hy.1
  have hae : deriv (periodicSymmExt fun y : ℝ ↦ |y| ^ β) =ᵐ[volume]
      periodicSymmExt (fun y : ℝ ↦ β * |y| ^ (β - 1) * Real.sign y) := by
    refine ae_eq_periodicSymmExt_of_periodic
      (periodic_deriv_of_periodic (periodic_periodicSymmExt fun y : ℝ ↦ |y| ^ β)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    have hev : periodicSymmExt (fun z : ℝ ↦ |z| ^ β) =ᶠ[𝓝 y] fun z : ℝ ↦ |z| ^ β :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz ↦ periodicSymmExt_of_mem_Ioo hz
    exact ((hasDerivAt_abs_rpow_ne hy0).congr_of_eventuallyEq hev).deriv
  have hint_base : IntegrableOn (fun y : ℝ ↦ β * |y| ^ (β - 1) * Real.sign y)
      (Ioo (-Real.pi) Real.pi) := by
    have hpos : Integrable ((Ioo 0 Real.pi).indicator fun y : ℝ ↦ y ^ (β - 1)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).2
        ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := β - 1) Real.pi_pos).2 (by linarith))
    have hioo : IntegrableOn (fun y : ℝ ↦ |y| ^ (β - 1)) (Ioo (-Real.pi) Real.pi) := by
      refine Integrable.congr
        ((hpos.add hpos.comp_neg).integrableOn (s := Ioo (-Real.pi) Real.pi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with y hy hne
      rcases lt_or_gt_of_ne (show y ≠ 0 from hne) with hlt | hgt
      · rw [Pi.add_apply, indicator_of_notMem (fun h ↦ by linarith [h.1]),
          indicator_of_mem (show -y ∈ Ioo 0 Real.pi from ⟨by linarith, by linarith [hy.1]⟩),
          zero_add, abs_of_neg hlt]
      · rw [Pi.add_apply, indicator_of_mem (show y ∈ Ioo 0 Real.pi from ⟨hgt, hy.2⟩),
          indicator_of_notMem (fun h ↦ by linarith [h.1]), add_zero, abs_of_pos hgt]
    have hmeas_sign : Measurable Real.sign :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const)
    refine (hioo.const_mul |β|).mono'
      (((measurable_const.mul (continuous_abs.measurable.pow_const (β - 1))).mul
        hmeas_sign).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    have hsgn : |Real.sign y| ≤ 1 := by
      rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num
    calc |β| * |y| ^ (β - 1) * |Real.sign y| ≤ |β| * |y| ^ (β - 1) * 1 := by gcongr
      _ = |β| * |y| ^ (β - 1) := mul_one _
  have hint_ext : IntegrableOn (periodicSymmExt fun y : ℝ ↦ β * |y| ^ (β - 1) * Real.sign y)
      (Ioo (-Real.pi) Real.pi) :=
    hint_base.congr_fun
      (fun _ hy ↦ (periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ β * |y| ^ (β - 1) * Real.sign y)
        hy).symm)
      measurableSet_Ioo
  refine ⟨periodic_periodicSymmExt _,
    by rw [periodicSymmExt_of_mem_Ioo ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩,
      abs_zero, Real.zero_rpow hβ.ne'],
    hcont0, hcd1,
    (aestronglyMeasurable_periodicSymmExt hint_base.aestronglyMeasurable).congr hae.symm,
    hint_ext.congr_fun_ae (ae_restrict_of_ae hae.symm),
    ⟨Real.pi ^ β, fun y hy ↦ by
      rw [periodicSymmExt_of_mem_Ioo hy, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      exact Real.rpow_le_rpow (abs_nonneg y) (abs_lt.mpr hy).le hβ.le⟩,
    hasConormalOrder_periodicSymmExt_abs_rpow_of_lt hαβ⟩

/-- Multiplying a periodic conormal remainder `R` of order `α` by
`periodicSymmExt (fun y ↦ |y| ^ β)` (`β > 0`) yields a periodic conormal remainder of order
`α + β`. -/
theorem IsConormalPeriodicRem.mul_periodicSymmExt_abs_rpow {R : ℝ → ℝ} {α β : ℝ}
    (hβ : 0 < β) (h : IsConormalPeriodicRem R α) :
    IsConormalPeriodicRem (fun u ↦ periodicSymmExt (fun y : ℝ ↦ |y| ^ β) u * R u) (α + β) := by
  rcases h with ⟨hper, h0, hcont, hcd1, hmeas, hint, ⟨M, hM⟩, hcon⟩
  set φ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ β
  have hφ_prop := IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by linarith : (0 : ℝ) < β) hβ
  rcases hφ_prop with ⟨hφ_per, hφ0, hφ_cont, hφ_cd1, hφ_meas, hφ_hint, ⟨Mφ, hMφ⟩, _⟩
  have hU : IsOpen (Ioo (-Real.pi) Real.pi \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hdφ : DifferentiableOn ℝ φ (Ioo (-Real.pi) Real.pi \ {0}) :=
    hφ_cd1.differentiableOn one_ne_zero
  have hdR : DifferentiableOn ℝ R (Ioo (-Real.pi) Real.pi \ {0}) :=
    hcd1.differentiableOn one_ne_zero
  have hae : deriv (fun x ↦ φ x * R x) =ᵐ[volume] fun x ↦ deriv φ x * R x + φ x * deriv R x := by
    refine ae_eq_of_periodic_ae_eq_Ioo (periodic_deriv_of_periodic (hφ_per.mul hper))
      (((periodic_deriv_of_periodic hφ_per).mul hper).add
        (hφ_per.mul (periodic_deriv_of_periodic hper))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    change deriv (φ * R) y = _
    exact deriv_mul (hdφ.differentiableAt (hU.mem_nhds ⟨hy, hy0⟩))
      (hdR.differentiableAt (hU.mem_nhds ⟨hy, hy0⟩))
  have hR_meas : AEStronglyMeasurable R volume :=
    aestronglyMeasurable_of_periodic_contDiffOn hper hcd1
  have hφ_meas0 : AEStronglyMeasurable φ volume :=
    aestronglyMeasurable_periodicSymmExt
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ.le).continuousOn.aestronglyMeasurable
        measurableSet_Ioo)
  have hmeas_prod : AEStronglyMeasurable (fun x ↦ deriv φ x * R x + φ x * deriv R x) volume :=
    (hφ_meas.mul hR_meas).add (hφ_meas0.mul hmeas)
  have hint_prod : IntegrableOn (fun x ↦ deriv φ x * R x + φ x * deriv R x)
      (Ioo (-Real.pi) Real.pi) := by
    refine IntegrableOn.add ?_ ?_
    · refine (hφ_hint.norm.mul_const (|M| + 1)).mono'
        (hφ_meas.restrict.mul hR_meas.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hM y hy).trans (by linarith [le_abs_self M]))
        (abs_nonneg _)
    · refine (hint.norm.mul_const (|Mφ| + 1)).mono'
        (hφ_meas0.restrict.mul hmeas.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |φ y| * |deriv R y| ≤ (|Mφ| + 1) * |deriv R y| :=
            mul_le_mul_of_nonneg_right ((hMφ y hy).trans (by linarith [le_abs_self Mφ]))
              (abs_nonneg _)
        _ = |deriv R y| * (|Mφ| + 1) := by ring
  have hev_φ : φ =ᶠ[𝓝 (0 : ℝ)] fun y : ℝ ↦ |y| ^ β :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩)
      fun _ hy ↦ periodicSymmExt_of_mem_Ioo hy
  have hcon_prod : HasConormalOrder (fun u ↦ φ u * R u) (α + β) := by
    have heq_f : (fun u ↦ φ u * R u) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ |u| ^ β * R u :=
      hev_φ.mono fun _ hy ↦ by dsimp only; rw [hy]
    exact hasConormalOrder_congr_nhds heq_f (hcon.mul_abs_rpow β)
  refine ⟨hφ_per.mul hper, by simp [h0], hφ_cont.mul hcont, hφ_cd1.mul hcd1,
    hmeas_prod.congr hae.symm,
    hint_prod.congr_fun_ae (ae_restrict_of_ae hae.symm),
    ⟨(|Mφ| + 1) * (|M| + 1), fun y hy ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hMφ y hy).trans (by linarith [le_abs_self Mφ]))
        ((hM y hy).trans (by linarith [le_abs_self M])) (abs_nonneg _) (by positivity)⟩,
    hcon_prod⟩

/-- Squaring a periodic conormal remainder `R` of order `α` yields a periodic conormal remainder
of order `2 * α`. -/
theorem IsConormalPeriodicRem.sq {R : ℝ → ℝ} {α : ℝ} (h : IsConormalPeriodicRem R α) :
    IsConormalPeriodicRem (fun u ↦ R u ^ 2) (2 * α) := by
  rcases h with ⟨hper, h0, hcont, hcd1, hmeas, hint, ⟨M, hM⟩, hcon⟩
  have hU : IsOpen (Ioo (-Real.pi) Real.pi \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hdR : DifferentiableOn ℝ R (Ioo (-Real.pi) Real.pi \ {0}) :=
    hcd1.differentiableOn one_ne_zero
  have hper_sq : Function.Periodic (fun x ↦ R x ^ 2) (2 * Real.pi) := fun x ↦ by
    dsimp only; rw [hper x]
  have hae : deriv (fun x ↦ R x ^ 2) =ᵐ[volume] fun x ↦ 2 * (R x * deriv R x) := by
    refine ae_eq_of_periodic_ae_eq_Ioo (periodic_deriv_of_periodic hper_sq)
      (fun x ↦ by rw [hper x, periodic_deriv_of_periodic hper x]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    have hd : deriv (fun x ↦ R x ^ 2) y = 2 * R y ^ 1 * deriv R y :=
      ((hdR.differentiableAt (hU.mem_nhds ⟨hy, hy0⟩)).hasDerivAt.pow 2).deriv
    rw [hd, pow_one, mul_assoc]
  have hR_meas : AEStronglyMeasurable R volume :=
    aestronglyMeasurable_of_periodic_contDiffOn hper hcd1
  have hmeas_sq : AEStronglyMeasurable (fun x ↦ 2 * (R x * deriv R x)) volume :=
    (hR_meas.mul hmeas).const_mul 2
  have hint_sq : IntegrableOn (fun x ↦ 2 * (R x * deriv R x)) (Ioo (-Real.pi) Real.pi) := by
    refine (hint.norm.mul_const (2 * (|M| + 1))).mono' hmeas_sq.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num), Real.norm_eq_abs]
    calc 2 * (|R y| * |deriv R y|) ≤ 2 * ((|M| + 1) * |deriv R y|) := by
          gcongr; exact (hM y hy).trans (by linarith [le_abs_self M])
      _ = |deriv R y| * (2 * (|M| + 1)) := by ring
  refine ⟨hper_sq, by simp [h0], hcont.pow 2, hcd1.pow 2,
    hmeas_sq.congr hae.symm,
    hint_sq.congr_fun_ae (ae_restrict_of_ae hae.symm),
    ⟨(|M| + 1) ^ 2, fun y hy ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((hM y hy).trans (by linarith [le_abs_self M])) 2⟩,
    hcon.sq⟩

/-- Concrete non-vacuity witness showing that `periodicSymmExt (fun y ↦ |y| ^ (3 / 2 : ℝ))` is a
non-identically-zero $2\pi$-periodic remainder satisfying `IsConormalPeriodicRem _ 1`. -/
theorem exists_nontrivial_isConormalPeriodicRem :
    ∃ R : ℝ → ℝ, R 1 = 1 ∧ IsConormalPeriodicRem R 1 := by
  refine ⟨periodicSymmExt fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ), ?_,
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) < 3 / 2)⟩
  rw [periodicSymmExt_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩,
    abs_one, Real.one_rpow]

end ConormalRemainder

end Papers.arxiv_2410_20452
