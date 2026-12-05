module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2403_05293.MultiPolePV

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Zero Isolation and Pole-Crossing Principal Value Calculus

This module formalizes the scalar zero-isolation, simple-zero asymptotics, off-pole bounded
interval integrability, and inductive modified/Cauchy principal value formulas for solutions of the
scalar second-order damped ODE $\lambda \ddot{w} + \dot{w} + G(t) w = 0$ from Appendix C.3 of
Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `nonnegZeroFinset` (`_def`, `mem_nonnegZeroFinset`, `mem_nonnegZeroFinset_imp`,
  `nonnegZeroFinset_eq_empty_of_ne_zero`): finite set of non-negative zeros of a real function.
- `intervalIntegrable_of_continuousOn_diff_finset_of_bound`: interval integrability on `[a, b]`
  for bounded functions continuous away from a finite set.
- `scalar_pole_crossing_package`: finiteness of non-negative simple zeros, existence of modified
  and Cauchy principal values across all vanishing times, and the exact Appendix C.3 logarithmic
  formula for `Real.log |w τ|`.

## Source correspondence

- Appendix C.3 (`\label{integral_formulas}`, `Appendix_Sections/Continuous-Time_Theorems.tex`,
  lines 206–383): `nonnegZeroFinset`, `scalar_pole_crossing_package`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Finite Non-Negative Zero Sets and Off-Pole Integrability -/

section ZeroSetsAndIntegrability

/-- Finite set of non-negative zeros `{t : ℝ | 0 ≤ t ∧ f t = 0}` when finite, else `∅`. -/
noncomputable def nonnegZeroFinset (f : ℝ → ℝ) : Finset ℝ := by
  classical exact if h : ({t : ℝ | 0 ≤ t ∧ f t = 0}).Finite then h.toFinset else ∅

theorem nonnegZeroFinset_def (f : ℝ → ℝ) :
    nonnegZeroFinset f = by
      classical exact if h : ({t : ℝ | 0 ≤ t ∧ f t = 0}).Finite then h.toFinset else ∅ := by
  rfl

theorem mem_nonnegZeroFinset {f : ℝ → ℝ} (hf : ({t : ℝ | 0 ≤ t ∧ f t = 0}).Finite) {t : ℝ} :
    t ∈ nonnegZeroFinset f ↔ 0 ≤ t ∧ f t = 0 := by
  classical
  rw [nonnegZeroFinset_def]
  split_ifs
  exact Set.Finite.mem_toFinset ‹_›

theorem mem_nonnegZeroFinset_imp {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ nonnegZeroFinset f) :
    0 ≤ t ∧ f t = 0 := by
  classical
  rw [nonnegZeroFinset_def] at ht
  split_ifs at ht with hf
  · exact (Set.Finite.mem_toFinset hf).mp ht
  · exact False.elim (Finset.notMem_empty t ht)

theorem nonnegZeroFinset_eq_empty_of_ne_zero {f : ℝ → ℝ} (hf : ∀ t ≥ 0, f t ≠ 0) :
    nonnegZeroFinset f = ∅ := by
  ext t
  simp only [Finset.notMem_empty, iff_false]
  intro ht
  rcases mem_nonnegZeroFinset_imp ht with ⟨ht0, hft⟩
  exact hf t ht0 hft

/-- A bounded real function that is continuous on `[a, b] \ S` for a finite set `S` is interval
integrable on `[a, b]`. -/
theorem intervalIntegrable_of_continuousOn_diff_finset_of_bound {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (S : Finset ℝ) (hcont : ContinuousOn f (Icc a b \ (S : Set ℝ)))
    (hbd : ∀ t ∈ Icc a b \ (S : Set ℝ), |f t| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hS0 : volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero volume
  have hae_set : (Ioc a b \ (S : Set ℝ) : Set ℝ) =ᵐ[volume] Ioc a b :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hS0)
  have hmeas_diff : AEStronglyMeasurable f (volume.restrict (Ioc a b \ (S : Set ℝ))) :=
    (hcont.mono (sdiff_subset_sdiff_left Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.diff S.finite_toSet.measurableSet)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc a b)) := by
    rwa [← Measure.restrict_congr_set hae_set]
  refine IntegrableOn.of_bound (by simp) hmeas C ?_
  have hae_notS : ∀ᵐ x ∂volume, x ∉ (S : Set ℝ) := ae_iff.mpr (by simpa using hS0)
  have hae_Ioc : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hae_Ioc, ae_restrict_of_ae hae_notS] with t ht htS
  rw [Real.norm_eq_abs]
  exact hbd t ⟨Ioc_subset_Icc_self ht, htS⟩

end ZeroSetsAndIntegrability

/-! ### 2. Simple-Zero Asymptotics and Pole-Sum Kernels -/

section ScalarPoleCrossing

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,
      Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]; ring
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb,
      Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]; ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb,
      Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]; ring
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]; ring

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private lemma sign_mul_eq_neg_sign_mul {a b c : ℝ} (hab : a * b < 0) :
    Real.sign (a * c) = -Real.sign (b * c) := by
  rw [real_sign_mul a c, real_sign_mul b c]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · linarith [mul_pos_of_neg_of_neg ha hb]
  · simp at hab
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb]; ring
  · simp at hab
  · simp at hab
  · simp at hab
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb]; ring
  · simp at hab
  · linarith [mul_pos ha hb]

private lemma continuousOn_sign_comp {w : ℝ → ℝ} {s : Set ℝ} (hw : ContinuousOn w s)
    (hne : ∀ x ∈ s, w x ≠ 0) : ContinuousOn (fun x ↦ Real.sign (w x)) s := by
  intro x hx
  rcases lt_or_gt_of_ne (hne x hx) with hneg | hpos
  · have hev : (fun y ↦ Real.sign (w y)) =ᶠ[𝓝[s] x] fun _ ↦ (-1 : ℝ) :=
      ((hw x hx).eventually (Iio_mem_nhds hneg)).mono fun y hy ↦ Real.sign_of_neg hy
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (Real.sign_of_neg hneg)
  · have hev : (fun y ↦ Real.sign (w y)) =ᶠ[𝓝[s] x] fun _ ↦ (1 : ℝ) :=
      ((hw x hx).eventually (Ioi_mem_nhds hpos)).mono fun y hy ↦ Real.sign_of_pos hy
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (Real.sign_of_pos hpos)

private lemma sort_filter_lt (S : Finset ℝ) (τ : ℝ) :
    (S.sort (· ≤ ·)).filter (· < τ) = (S.filter (· < τ)).sort (· ≤ ·) := by
  have hp1 : ((S.sort (· ≤ ·)).filter (· < τ)).Pairwise (· < ·) :=
    (sorted_poles_pairwise_lt S).filter _
  have hp2 : ((S.filter (· < τ)).sort (· ≤ ·)).Pairwise (· < ·) := sorted_poles_pairwise_lt _
  have hnd1 : ((S.sort (· ≤ ·)).filter (· < τ)).Nodup := (S.sort_nodup _).filter _
  have hnd2 : ((S.filter (· < τ)).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hperm : ((S.sort (· ≤ ·)).filter (· < τ)).Perm ((S.filter (· < τ)).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp [Finset.mem_sort, Finset.mem_filter]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_add_nhdsNE (T : ℝ) {l : Filter ℝ}
    (hl : Tendsto (fun δ : ℝ ↦ δ) l (𝓝 0)) (hne : ∀ᶠ δ in l, δ ≠ 0) :
    Tendsto (fun δ : ℝ ↦ T + δ) l (𝓝[≠] T) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (tendsto_const_nhds (x := T)).add hl
  · filter_upwards [hne] with δ hδ; change T + δ ≠ T; exact add_ne_left.mpr hδ

private lemma tendsto_sub_nhdsNE (T : ℝ) :
    Tendsto (fun δ : ℝ ↦ T - δ) (𝓝[>] 0) (𝓝[≠] T) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (tendsto_const_nhds (x := T)).sub
      (continuousWithinAt_id : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0))
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); change T - δ ≠ T; linarith

private lemma finite_nonneg_zeros {w : ℝ → ℝ} {T₀ c : ℝ} (hc : 0 < c)
    (hw_cont : Continuous w) (hlb : ∀ t ≥ T₀, c ≤ |w t|)
    (hsimple : ∀ T ≥ 0, w T = 0 → HasDerivAt w (deriv w T) T ∧ deriv w T ≠ 0) :
    ({t : ℝ | 0 ≤ t ∧ w t = 0}).Finite := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ w t = 0}
  by_contra hinf
  have hS_inf : S.Infinite := hinf
  have hsub : S ⊆ Icc 0 (max T₀ 0) := fun t ht ↦ by
    refine ⟨ht.1, ?_⟩
    by_contra hgt; push Not at hgt
    have ht0 : T₀ ≤ t := (le_max_left T₀ 0).trans hgt.le
    have := hlb t ht0
    rw [ht.2, abs_zero] at this
    linarith
  obtain ⟨τ, hτ_mem, hacc⟩ := hS_inf.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  have hwτ : w τ = 0 := by
    have hmem_cl : τ ∈ closure S := mem_closure_iff_clusterPt.mpr hacc.clusterPt
    have hcl_sub : closure S ⊆ {t : ℝ | w t = 0} :=
      (isClosed_eq hw_cont continuous_const).closure_subset_iff.mpr fun t ht ↦ ht.2
    exact hcl_sub hmem_cl
  obtain ⟨hderiv, hne⟩ := hsimple τ hτ_mem.1 hwτ
  have hlim_slope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hcluster : ClusterPt τ (𝓟 (S \ {τ})) := by
    rw [accPt_iff_clusterPt, Filter.inf_principal, inter_comm, ← sdiff_eq] at hacc
    exact hacc
  have hnebot : (𝓝[S \ {τ}] τ).NeBot := hcluster.neBot
  have hle : 𝓝[S \ {τ}] τ ≤ 𝓝[≠] τ := nhdsWithin_mono τ fun x hx ↦ hx.2
  have hlim_sub : Tendsto (slope w τ) (𝓝[S \ {τ}] τ) (𝓝 (deriv w τ)) := hlim_slope.mono_left hle
  have hlim_zero : Tendsto (slope w τ) (𝓝[S \ {τ}] τ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field, hs.1.2, hwτ, sub_zero, zero_div]
  exact hne (tendsto_nhds_unique hlim_sub hlim_zero)

private lemma simple_zero_log_jump {w : ℝ → ℝ} {T : ℝ}
    (hd : HasDerivAt w (deriv w T) T) (hwT : w T = 0) (hdwT : deriv w T ≠ 0) :
    Tendsto (fun δ : ℝ ↦ Real.log |w (T + δ)| - Real.log |w (T - δ)|) (𝓝[>] 0) (𝓝 0) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hadd := tendsto_add_nhdsNE T continuousWithinAt_id
    ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ).mono fun _ h ↦ h.ne')
  have hsub := tendsto_sub_nhdsNE T
  have hsp := hslope.comp hadd
  have hsm := hslope.comp hsub
  have hlogp : Tendsto (fun δ : ℝ ↦ Real.log |slope w T (T + δ)|) (𝓝[>] 0)
      (𝓝 (Real.log |deriv w T|)) :=
    (Real.continuousAt_log (abs_ne_zero.mpr hdwT)).tendsto.comp hsp.abs
  have hlogm : Tendsto (fun δ : ℝ ↦ Real.log |slope w T (T - δ)|) (𝓝[>] 0)
      (𝓝 (Real.log |deriv w T|)) :=
    (Real.continuousAt_log (abs_ne_zero.mpr hdwT)).tendsto.comp hsm.abs
  have hdiff := hlogp.sub hlogm
  rw [sub_self] at hdiff
  refine hdiff.congr' ?_
  have hev_p : ∀ᶠ δ in 𝓝[>] (0 : ℝ), slope w T (T + δ) ≠ 0 :=
    hsp.eventually (compl_singleton_mem_nhds_iff.mpr hdwT)
  have hev_m : ∀ᶠ δ in 𝓝[>] (0 : ℝ), slope w T (T - δ) ≠ 0 :=
    hsm.eventually (compl_singleton_mem_nhds_iff.mpr hdwT)
  filter_upwards [self_mem_nhdsWithin, hev_p, hev_m] with δ (hδ : 0 < δ) hp hm
  have hw_p : |w (T + δ)| = δ * |slope w T (T + δ)| := by
    rw [slope_def_field, hwT, sub_zero, add_sub_cancel_left, abs_div, abs_of_pos hδ]
    field_simp [hδ.ne']
  have hw_m : |w (T - δ)| = δ * |slope w T (T - δ)| := by
    rw [slope_def_field, hwT, sub_zero, show T - δ - T = -δ by ring, abs_div, abs_neg,
      abs_of_pos hδ]
    field_simp [hδ.ne']
  rw [hw_p, hw_m, Real.log_mul hδ.ne' (abs_ne_zero.mpr hp),
    Real.log_mul hδ.ne' (abs_ne_zero.mpr hm)]
  ring

private lemma differentiable_of_contDiff_two_scalar {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    Differentiable ℝ w ∧ Differentiable ℝ (deriv w) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hw
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma tendsto_taylor_quad_rem {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (T : ℝ)
    (hwT : w T = 0) :
    Tendsto (fun h : ℝ ↦ (w (T + h) - deriv w T * h - (1 / 2 : ℝ) * deriv (deriv w) T * h ^ 2) /
      h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rcases differentiable_of_contDiff_two_scalar hw with ⟨hw1, hw2⟩
  let a := deriv w T; let b := deriv (deriv w) T
  let F : ℝ → ℝ := fun s ↦ w (T + s) - a * s - (1 / 2 : ℝ) * b * s ^ 2
  let F' : ℝ → ℝ := fun s ↦ deriv w (T + s) - a - b * s
  have hF_deriv : ∀ s, HasDerivAt F (F' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ w (T + r)) (deriv w (T + s)) s := by
      simpa only [Function.comp_def, mul_one] using
        ((hw1 (T + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add T))
    have h2 : HasDerivAt (fun r ↦ a * r) a s := by simpa using (hasDerivAt_id' s).const_mul a
    have h3 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * b * r ^ 2) (b * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * b)).congr_deriv (by ring)
    exact (h1.sub h2).sub h3
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s).continuousAt
  have hslope_lim : Tendsto (fun s : ℝ ↦ slope (deriv w) T (T + s)) (𝓝[≠] 0) (𝓝 b) :=
    (hasDerivAt_iff_tendsto_slope.mp (hw2 T).hasDerivAt).comp
      (tendsto_add_nhdsNE T continuousWithinAt_id eventually_mem_nhdsWithin)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_lim (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun h hh_ne hh_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist ⊢
  have hF0 : F 0 = 0 := by simp [F, hwT]
  have hmvt : ∃ c, c ≠ 0 ∧ |c| < |h| ∧ |F h| = |F' c| * |h| := by
    rcases lt_or_gt_of_ne hh_ne with hneg | hpos
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope F F' hneg hF_cont.continuousOn
        (fun s _ ↦ hF_deriv s)
      refine ⟨c, hc.2.ne, ?_, ?_⟩
      · rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]
      · have hFh : F h = F' c * h := by
          rw [hce, hF0, zero_sub, zero_sub]; field_simp [hneg.ne]
        rw [hFh, abs_mul]
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope F F' hpos hF_cont.continuousOn
        (fun s _ ↦ hF_deriv s)
      refine ⟨c, hc.1.ne', ?_, ?_⟩
      · rw [abs_of_pos hc.1, abs_of_pos hpos]; exact hc.2
      · have hFh : F h = F' c * h := by
          rw [hce, hF0, sub_zero, sub_zero]; field_simp [hpos.ne']
        rw [hFh, abs_mul]
  rcases hmvt with ⟨c, hc0, hch, hFh_eq⟩
  have hcd : dist c 0 < δ := by rw [Real.dist_eq, sub_zero]; exact hch.trans hh_dist
  have hsl := hδ hc0 hcd
  rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hsl
  have hFc_le : |F' c| ≤ (ε / 2) * |c| := by
    have hFc : F' c = c * ((deriv w (T + c) - deriv w T) / c - b) := by
      dsimp [F', a]; field_simp [hc0]
    rw [hFc, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hsl.le (abs_nonneg c)
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh_ne
  change |F h / h ^ 2| < ε
  rw [abs_div, abs_of_pos hh2_pos, hFh_eq]
  calc |F' c| * |h| / h ^ 2 ≤ ((ε / 2) * |c| * |h|) / h ^ 2 := by gcongr
    _ ≤ ((ε / 2) * |h| * |h|) / h ^ 2 := by gcongr
    _ = ((ε / 2) * h ^ 2) / h ^ 2 := by rw [mul_assoc, ← abs_mul, ← sq, abs_of_pos hh2_pos]
    _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hh2_pos.ne'
    _ < ε := half_lt_self hε

private lemma simple_zero_log_deriv_sum {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) {T : ℝ} (hwT : w T = 0) (hdwT : deriv w T ≠ 0)
    (hodeT : lam * deriv (deriv w) T + deriv w T + G T * w T = 0) :
    Tendsto (fun δ : ℝ ↦ deriv w (T + δ) / w (T + δ) + deriv w (T - δ) / w (T - δ) + 1 / lam)
      (𝓝[>] 0) (𝓝 0) := by
  rcases differentiable_of_contDiff_two_scalar hw with ⟨hw1, hw2⟩
  let a := deriv w T; let b := deriv (deriv w) T
  have hba : b / a = -1 / lam := by
    rw [hwT, mul_zero, add_zero] at hodeT
    dsimp [a, b]; rw [div_eq_div_iff hdwT hlam.ne']; linarith
  have haddT := tendsto_add_nhdsNE T continuousWithinAt_id
    ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ).mono fun _ h ↦ h.ne')
  have hsubT := tendsto_sub_nhdsNE T
  have hP := (hasDerivAt_iff_tendsto_slope.mp (hw1 T).hasDerivAt).comp haddT
  have hM := (hasDerivAt_iff_tendsto_slope.mp (hw1 T).hasDerivAt).comp hsubT
  have hdp := (hasDerivAt_iff_tendsto_slope.mp (hw2 T).hasDerivAt).comp haddT
  have hdm := (hasDerivAt_iff_tendsto_slope.mp (hw2 T).hasDerivAt).comp hsubT
  have hrem := tendsto_taylor_quad_rem hw T hwT
  have hpos0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_mono_left (fun _ (h : 0 < _) ↦ h.ne') tendsto_id
  have hneg0 : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuousWithinAt_id.tendsto : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0)).neg
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); change -δ ≠ 0; linarith
  have hqp : Tendsto (fun δ : ℝ ↦ (w (T + δ) - a * δ) / δ ^ 2) (𝓝[>] 0) (𝓝 (b / 2)) := by
    have h := (hrem.comp hpos0).add (tendsto_const_nhds (x := b / 2))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    change (w (T + δ) - a * δ - (1 / 2 : ℝ) * b * δ ^ 2) / δ ^ 2 + b / 2 =
      (w (T + δ) - a * δ) / δ ^ 2
    field_simp [hδ.ne']; ring
  have hqm : Tendsto (fun δ : ℝ ↦ (w (T - δ) + a * δ) / δ ^ 2) (𝓝[>] 0) (𝓝 (b / 2)) := by
    have h := (hrem.comp hneg0).add (tendsto_const_nhds (x := b / 2))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    change (w (T + -δ) - a * (-δ) - (1 / 2 : ℝ) * b * (-δ) ^ 2) / (-δ) ^ 2 + b / 2 =
      (w (T - δ) + a * δ) / δ ^ 2
    rw [← sub_eq_add_neg]; field_simp [hδ.ne']; ring
  have hnum : Tendsto (fun δ : ℝ ↦
      a * (slope (deriv w) T (T + δ) + slope (deriv w) T (T - δ) -
        (w (T + δ) - a * δ) / δ ^ 2 - (w (T - δ) + a * δ) / δ ^ 2) +
        δ * (slope (deriv w) T (T - δ) * ((w (T + δ) - a * δ) / δ ^ 2) -
          slope (deriv w) T (T + δ) * ((w (T - δ) + a * δ) / δ ^ 2)))
      (𝓝[>] 0) (𝓝 (a * b)) := by
    have h1 := ((hdp.add hdm).sub hqp).sub hqm
    have h3 := (continuousWithinAt_id.tendsto : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0)).mul
      ((hdm.mul hqp).sub (hdp.mul hqm))
    have hcomb : Tendsto (fun δ : ℝ ↦
        a * (slope (deriv w) T (T + δ) + slope (deriv w) T (T - δ) -
          (w (T + δ) - a * δ) / δ ^ 2 - (w (T - δ) + a * δ) / δ ^ 2) +
          δ * (slope (deriv w) T (T - δ) * ((w (T + δ) - a * δ) / δ ^ 2) -
            slope (deriv w) T (T + δ) * ((w (T - δ) + a * δ) / δ ^ 2)))
        (𝓝[>] 0)
        (𝓝 (a * (deriv (deriv w) T + deriv (deriv w) T - b / 2 - b / 2) +
          0 * (deriv (deriv w) T * (b / 2) - deriv (deriv w) T * (b / 2)))) :=
      ((tendsto_const_nhds (x := a)).mul h1).add h3
    have hlim : a * (deriv (deriv w) T + deriv (deriv w) T - b / 2 - b / 2) +
        0 * (deriv (deriv w) T * (b / 2) - deriv (deriv w) T * (b / 2)) = a * b := by
      dsimp [b]; ring
    rwa [hlim] at hcomb
  have hquot := (hnum.div (hP.mul hM) (mul_ne_zero hdwT hdwT)).add
    (tendsto_const_nhds (x := 1 / lam))
  have hlim_eq : a * b / (a * a) + 1 / lam = 0 := by
    have hba' : a * b / (a * a) = b / a := by field_simp [hdwT]
    rw [hba', hba]; ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  have hevP : ∀ᶠ δ in 𝓝[>] (0 : ℝ), slope w T (T + δ) ≠ 0 :=
    hP.eventually (compl_singleton_mem_nhds_iff.mpr hdwT)
  have hevM : ∀ᶠ δ in 𝓝[>] (0 : ℝ), slope w T (T - δ) ≠ 0 :=
    hM.eventually (compl_singleton_mem_nhds_iff.mpr hdwT)
  filter_upwards [self_mem_nhdsWithin, hevP, hevM] with δ (hδ : 0 < δ) hP_ne hM_ne
  dsimp only [Function.comp_apply] at hP_ne hM_ne ⊢
  set P := slope w T (T + δ); set M := slope w T (T - δ)
  set dp := slope (deriv w) T (T + δ); set dm := slope (deriv w) T (T - δ)
  set qp := (w (T + δ) - a * δ) / δ ^ 2; set qm := (w (T - δ) + a * δ) / δ ^ 2
  have hwP_eq : w (T + δ) = δ * P := by
    rw [show P = slope w T (T + δ) from rfl, slope_def_field, hwT, sub_zero, add_sub_cancel_left]
    field_simp [hδ.ne']
  have hwM_eq : w (T - δ) = -δ * M := by
    rw [show M = slope w T (T - δ) from rfl, slope_def_field, hwT, sub_zero,
      show T - δ - T = -δ by ring]
    field_simp [hδ.ne']
  have hdwP_eq : deriv w (T + δ) = a + δ * dp := by
    rw [show dp = slope (deriv w) T (T + δ) from rfl, slope_def_field, add_sub_cancel_left]
    field_simp [hδ.ne']; dsimp [a]; ring
  have hdwM_eq : deriv w (T - δ) = a - δ * dm := by
    rw [show dm = slope (deriv w) T (T - δ) from rfl, slope_def_field,
      show T - δ - T = -δ by ring]
    field_simp [hδ.ne']; dsimp [a]; ring
  have hP_eq : P = a + δ * qp := by
    dsimp [qp]; rw [hwP_eq]; field_simp [hδ.ne']; ring
  have hM_eq : M = a - δ * qm := by
    dsimp [qm]; rw [hwM_eq]; field_simp [hδ.ne']; ring
  have hlhs_eq : ((fun δ ↦ a * (slope (deriv w) T (T + δ) + slope (deriv w) T (T - δ) -
      (w (T + δ) - a * δ) / δ ^ 2 - (w (T - δ) + a * δ) / δ ^ 2) +
      δ * (slope (deriv w) T (T - δ) * ((w (T + δ) - a * δ) / δ ^ 2) -
        slope (deriv w) T (T + δ) * ((w (T - δ) + a * δ) / δ ^ 2))) /
      fun x ↦ slope w T (T + x) * slope w T (T - x)) δ =
      (a * (dp + dm - qp - qm) + δ * (dm * qp - dp * qm)) / (P * M) := rfl
  rw [hlhs_eq, hdwP_eq, hdwM_eq, hwP_eq, hwM_eq]
  congr 1
  field_simp [hδ.ne', hP_ne, hM_ne]
  rw [hP_eq, hM_eq]
  ring

private lemma sign_change_at_simple_zero {w : ℝ → ℝ} (hw_cont : Continuous w) {T τ : ℝ}
    (hd : HasDerivAt w (deriv w T) T) (hwT : w T = 0) (hdwT : deriv w T ≠ 0)
    (hTτ : T < τ) (hne : ∀ s ∈ Ioc T τ, w s ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), w τ * w (T - δ) < 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hsp := hslope.comp (tendsto_add_nhdsNE T continuousWithinAt_id
    ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ).mono fun _ h ↦ h.ne'))
  have hsm := hslope.comp (tendsto_sub_nhdsNE T)
  rcases lt_or_gt_of_ne hdwT with hneg | hpos
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hTτ),
        hsp.eventually (Iio_mem_nhds hneg), hsm.eventually (Iio_mem_nhds hneg)]
      with δ hδ hp hm
    dsimp only [Function.comp_apply] at hp hm
    have hwP_neg : w (T + δ) < 0 := by
      rw [slope_def_field, hwT, sub_zero, add_sub_cancel_left, div_lt_iff₀ hδ.1] at hp
      linarith
    have hwM_pos : 0 < w (T - δ) := by
      rw [slope_def_field, hwT, sub_zero, show T - δ - T = -δ by ring,
        div_neg (a := w (T - δ)), neg_lt_zero] at hm
      exact (div_pos_iff_of_pos_right hδ.1).mp hm
    have hwτ_neg : w τ < 0 := by
      by_contra hge; push Not at hge
      rcases intermediate_value_Icc (by linarith [hδ.2] : T + δ ≤ τ) hw_cont.continuousOn
          ⟨hwP_neg.le, hge⟩ with ⟨c, hc, hwc⟩
      exact hne c ⟨by linarith [hc.1, hδ.1], hc.2⟩ hwc
    exact mul_neg_of_neg_of_pos hwτ_neg hwM_pos
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hTτ),
        hsp.eventually (Ioi_mem_nhds hpos), hsm.eventually (Ioi_mem_nhds hpos)]
      with δ hδ hp hm
    dsimp only [Function.comp_apply] at hp hm
    have hwP_pos : 0 < w (T + δ) := by
      rw [slope_def_field, hwT, sub_zero, add_sub_cancel_left, lt_div_iff₀ hδ.1] at hp
      linarith
    have hwM_neg : w (T - δ) < 0 := by
      rw [slope_def_field, hwT, sub_zero, show T - δ - T = -δ by ring,
        div_neg (a := w (T - δ)), neg_pos, div_lt_iff₀ hδ.1, zero_mul] at hm
      exact hm
    have hwτ_pos : 0 < w τ := by
      by_contra hle; push Not at hle
      rcases intermediate_value_Icc' (by linarith [hδ.2] : T + δ ≤ τ) hw_cont.continuousOn
          ⟨hle, hwP_pos.le⟩ with ⟨c, hc, hwc⟩
      exact hne c ⟨by linarith [hc.1, hδ.1], hc.2⟩ hwc
    exact mul_neg_of_pos_of_neg hwτ_pos hwM_neg

private noncomputable def poleSumKernel (lam : ℝ) (L : List ℝ) (t : ℝ) : ℝ :=
  (1 / lam) * ∑ k : Fin (L.filter (· < t)).length,
    (-1 : ℝ) ^ ((L.filter (· < t)).length - 1 - k.1) *
      Real.exp (-(t - (L.filter (· < t))[k.1]) / lam)

private lemma poleSumKernel_eq_of_filter_eq {lam : ℝ} {L P : List ℝ} {s : ℝ}
    (h : L.filter (· < s) = P) :
    poleSumKernel lam L s =
      (1 / lam) * ∑ k : Fin P.length, (-1 : ℝ) ^ (P.length - 1 - k.1) *
        Real.exp (-(s - P[k.1]) / lam) := by
  dsimp [poleSumKernel]; subst h; rfl

private lemma poleSumKernel_continuousOn (lam : ℝ) (L : List ℝ) (a b : ℝ) :
    ContinuousOn (poleSumKernel lam L) (Icc a b \ {x | x ∈ L}) := by
  intro t ht
  have hev : ∀ᶠ s in 𝓝 t, L.filter (· < s) = L.filter (· < t) := by
    have hsep : ∀ x ∈ L, ∀ᶠ s in 𝓝 t, (decide (x < s)) = (decide (x < t)) := fun x hxL ↦ by
      rcases lt_or_gt_of_ne (show x ≠ t from fun heq ↦ ht.2 (heq ▸ hxL)) with hlt | hgt
      · filter_upwards [Ioi_mem_nhds hlt] with s (hs : x < s)
        rw [decide_eq_true hs, decide_eq_true hlt]
      · filter_upwards [Iio_mem_nhds hgt] with s (hs : s < x)
        rw [decide_eq_false hs.not_gt, decide_eq_false hgt.not_gt]
    filter_upwards [L.finite_toSet.eventually_all.mpr hsep] with s hs
    exact List.filter_congr fun x hx ↦ hs x hx
  let P := L.filter (· < t)
  have hcont_fixed : Continuous (fun s : ℝ ↦ (1 / lam) * ∑ k : Fin P.length,
      (-1 : ℝ) ^ (P.length - 1 - k.1) * Real.exp (-(s - P[k.1]) / lam)) :=
    continuous_const.mul (continuous_sum_univ fun k _ ↦
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).neg).div_const lam)))
  refine (hcont_fixed.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
    (poleSumKernel_eq_of_filter_eq rfl)
  filter_upwards [nhdsWithin_le_nhds hev] with s hs
  exact poleSumKernel_eq_of_filter_eq hs

private lemma poleSumKernel_bound {lam : ℝ} (hlam : 0 < lam) (L : List ℝ) (t : ℝ) :
    |poleSumKernel lam L t| ≤ (1 / lam) * (L.length : ℝ) := by
  dsimp [poleSumKernel]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hlam)]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hlam).le
  have hterm : ∀ k : Fin (L.filter (· < t)).length,
      |(-1 : ℝ) ^ ((L.filter (· < t)).length - 1 - k.1) *
        Real.exp (-(t - (L.filter (· < t))[k.1]) / lam)| ≤ 1 := fun k ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    have hmem : (L.filter (· < t))[k.1] ∈ L.filter (· < t) := List.getElem_mem k.isLt
    have hlt : (L.filter (· < t))[k.1] < t := by simpa using (List.mem_filter.mp hmem).2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
  calc |∑ k : Fin (L.filter (· < t)).length,
          (-1 : ℝ) ^ ((L.filter (· < t)).length - 1 - k.1) *
            Real.exp (-(t - (L.filter (· < t))[k.1]) / lam)|
      ≤ ∑ k : Fin (L.filter (· < t)).length,
          |(-1 : ℝ) ^ ((L.filter (· < t)).length - 1 - k.1) *
            Real.exp (-(t - (L.filter (· < t))[k.1]) / lam)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (L.filter (· < t)).length, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ((L.filter (· < t)).length : ℝ) := by simp
    _ ≤ (L.length : ℝ) := by exact_mod_cast List.length_filter_le _ L

private lemma sum_append_singleton (L : List ℝ) (T : ℝ) (f : ℝ → ℝ) :
    ∑ k : Fin (L ++ [T]).length,
        (-1 : ℝ) ^ ((L ++ [T]).length - 1 - k.1) * f (L ++ [T])[k.1] =
      f T - ∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1) * f L[k.1] := by
  let e : Fin (L.length + 1) ≃ Fin (L ++ [T]).length := (Fin.castOrderIso (by simp)).toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hlast :
      (-1 : ℝ) ^ ((L ++ [T]).length - 1 - (e (Fin.last L.length)).1) *
        f (L ++ [T])[(e (Fin.last L.length)).1] = f T := by
    simp [e]
  have hinit :
      ∑ k : Fin L.length,
          (-1 : ℝ) ^ ((L ++ [T]).length - 1 - (e (Fin.castSucc k)).1) *
            f (L ++ [T])[(e (Fin.castSucc k)).1] =
        -∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1) * f L[k.1] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hget : (L ++ [T])[(e (Fin.castSucc k)).1] = L[k.1] := by
      simp [e, List.getElem_append_left k.isLt]
    have hcoe : (e (Fin.castSucc k)).1 = k.1 := rfl
    have hlen : (L ++ [T]).length = L.length + 1 := by simp
    have hpow : L.length + 1 - 1 - k.1 = (L.length - 1 - k.1) + 1 := by omega
    rw [hget, hcoe, hlen, hpow, pow_succ]
    ring
  rw [hinit, hlast]
  ring

private lemma sum_pairs_append_singleton (L : List ℝ) (T : ℝ) (g : ℝ → ℝ → ℝ) :
    ∑ a : Fin (L ++ [T]).length, ∑ b : Fin (L ++ [T]).length,
        (if a < b then
          (-1 : ℝ) ^ (b.1 - a.1) * g (L ++ [T])[a.1] (L ++ [T])[b.1] else 0) =
      (∑ a : Fin L.length, ∑ b : Fin L.length,
        if a < b then (-1 : ℝ) ^ (b.1 - a.1) * g L[a.1] L[b.1] else 0) -
      ∑ a : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - a.1) * g L[a.1] T := by
  let eo : Fin (L.length + 1) ≃o Fin (L ++ [T]).length := Fin.castOrderIso (by simp)
  let e : Fin (L.length + 1) ≃ Fin (L ++ [T]).length := eo.toEquiv
  have he_lt : ∀ a b : Fin (L.length + 1), e a < e b ↔ a < b := fun _ _ ↦ eo.lt_iff_lt
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e, he_lt]
  rw [Fin.sum_univ_castSucc]
  have hlast_a : ∑ b : Fin (L.length + 1),
      (if Fin.last L.length < b then
        (-1 : ℝ) ^ ((e b).1 - (e (Fin.last L.length)).1) *
          g (L ++ [T])[(e (Fin.last L.length)).1] (L ++ [T])[(e b).1] else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (Nat.not_lt.mpr (Fin.le_last b) hlt)
  rw [hlast_a, add_zero]
  have hsplit_b : ∀ a : Fin L.length, ∑ b : Fin (L.length + 1),
      (if Fin.castSucc a < b then
        (-1 : ℝ) ^ ((e b).1 - (e (Fin.castSucc a)).1) *
          g (L ++ [T])[(e (Fin.castSucc a)).1] (L ++ [T])[(e b).1] else 0) =
      (∑ b : Fin L.length,
        if a < b then (-1 : ℝ) ^ (b.1 - a.1) * g L[a.1] L[b.1] else 0) -
      (-1 : ℝ) ^ (L.length - 1 - a.1) * g L[a.1] T := fun a ↦ by
    rw [Fin.sum_univ_castSucc]
    have hlt_last : Fin.castSucc a < Fin.last L.length := Fin.castSucc_lt_last a
    have hlast_term : (if Fin.castSucc a < Fin.last L.length then
        (-1 : ℝ) ^ ((e (Fin.last L.length)).1 - (e (Fin.castSucc a)).1) *
          g (L ++ [T])[(e (Fin.castSucc a)).1] (L ++ [T])[(e (Fin.last L.length)).1]
        else 0) = -((-1 : ℝ) ^ (L.length - 1 - a.1) * g L[a.1] T) := by
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hlt_last))]
      have hgetA : (L ++ [T])[(e (Fin.castSucc a)).1] = L[a.1] := by
        simp [e, eo, List.getElem_append_left a.isLt]
      have hgetT : (L ++ [T])[(e (Fin.last L.length)).1] = T := by simp [e, eo]
      have hcoeL : (e (Fin.last L.length)).1 = L.length := rfl
      have hcoeA : (e (Fin.castSucc a)).1 = a.1 := rfl
      have hpow : L.length - a.1 = (L.length - 1 - a.1) + 1 := by omega
      rw [hgetA, hgetT, hcoeL, hcoeA, hpow, pow_succ]
      ring
    have hmain : ∑ b : Fin L.length,
        (if Fin.castSucc a < Fin.castSucc b then
          (-1 : ℝ) ^ ((e (Fin.castSucc b)).1 - (e (Fin.castSucc a)).1) *
            g (L ++ [T])[(e (Fin.castSucc a)).1] (L ++ [T])[(e (Fin.castSucc b)).1] else 0) =
        ∑ b : Fin L.length,
          if a < b then (-1 : ℝ) ^ (b.1 - a.1) * g L[a.1] L[b.1] else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hgetA : (L ++ [T])[(e (Fin.castSucc a)).1] = L[a.1] := by
        simp [e, eo, List.getElem_append_left a.isLt]
      have hgetB : (L ++ [T])[(e (Fin.castSucc b)).1] = L[b.1] := by
        simp [e, eo, List.getElem_append_left b.isLt]
      have hcoeA : (e (Fin.castSucc a)).1 = a.1 := rfl
      have hcoeB : (e (Fin.castSucc b)).1 = b.1 := rfl
      rw [hgetA, hgetB, hcoeA, hcoeB]
      simp only [Fin.castSucc_lt_castSucc_iff]
    rw [hmain, hlast_term]
    ring
  simp_rw [hsplit_b, Finset.sum_sub_distrib]

private lemma poleSumKernel_integral_eq {lam : ℝ} (hlam : 0 < lam) :
    ∀ (L : List ℝ) {τ : ℝ}, 0 ≤ τ → L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x ∧ x ≤ τ) →
      ∫ t in (0 : ℝ)..τ, poleSumKernel lam L t =
        ∑ k : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - k.1) * (1 - Real.exp (-(τ - L[k.1]) / lam)) -
        2 * ∑ a : Fin L.length, ∑ b : Fin L.length,
          if a < b then
            (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam))
          else 0 := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro τ _ _ _
    have hz : poleSumKernel lam [] = fun _ ↦ 0 := funext fun t ↦ by
      rw [poleSumKernel_eq_of_filter_eq List.filter_nil]; simp
    simp [hz]
  | append_singleton L T ih =>
    intro τ hτ hpw hmem
    have hpw_split := List.pairwise_append.mp hpw
    have hpwL : L.Pairwise (· < ·) := hpw_split.1
    have hmax : ∀ x ∈ L, x < T := fun x hx ↦ hpw_split.2.2 x hx T List.mem_cons_self
    have hT_mem := hmem T (by simp)
    have hmemL : ∀ x ∈ L, 0 < x ∧ x ≤ T := fun x hx ↦
      ⟨(hmem x (by simp [hx])).1, (hmax x hx).le⟩
    have hIH := ih hT_mem.1.le hpwL hmemL
    let S : Finset ℝ := (L ++ [T]).toFinset
    have hint_all : IntervalIntegrable (poleSumKernel lam (L ++ [T])) volume 0 τ :=
      intervalIntegrable_of_continuousOn_diff_finset_of_bound hτ S
        ((poleSumKernel_continuousOn lam (L ++ [T]) 0 τ).mono fun x hx ↦
          ⟨hx.1, fun hxmem ↦ hx.2 (by simpa [S, or_comm] using hxmem)⟩)
        (fun t _ ↦ poleSumKernel_bound hlam (L ++ [T]) t)
    have hint1 : IntervalIntegrable (poleSumKernel lam (L ++ [T])) volume 0 T :=
      intervalIntegrable_mono_Icc hint_all 0 T le_rfl hT_mem.1.le hT_mem.2
    have hint2 : IntervalIntegrable (poleSumKernel lam (L ++ [T])) volume T τ :=
      intervalIntegrable_mono_Icc hint_all T τ hT_mem.1.le hT_mem.2 le_rfl
    have hsplit : ∫ t in (0 : ℝ)..τ, poleSumKernel lam (L ++ [T]) t =
        (∫ t in (0 : ℝ)..T, poleSumKernel lam (L ++ [T]) t) +
          ∫ t in T..τ, poleSumKernel lam (L ++ [T]) t :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hleft_eq : ∫ t in (0 : ℝ)..T, poleSumKernel lam (L ++ [T]) t =
        ∫ t in (0 : ℝ)..T, poleSumKernel lam L t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT_mem.1.le] at ht
      have hnt : ¬ T < t := by linarith [ht.2]
      have hfilt : (L ++ [T]).filter (· < t) = L.filter (· < t) := by
        rw [List.filter_append]
        have hTf : [T].filter (· < t) = [] := by simp [hnt]
        rw [hTf, List.append_nil]
      exact (poleSumKernel_eq_of_filter_eq hfilt).trans (poleSumKernel_eq_of_filter_eq rfl).symm
    have hint_exp : ∀ (x : ℝ), ∫ t in T..τ, (1 / lam) * Real.exp (-(t - x) / lam) =
        (1 - Real.exp (-(τ - x) / lam)) - (1 - Real.exp (-(T - x) / lam)) := fun x ↦ by
      have hd : ∀ t, HasDerivAt (fun s ↦ -Real.exp (-(s - x) / lam))
          ((1 / lam) * Real.exp (-(t - x) / lam)) t := fun t ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(s - x) / lam) (-1 / lam) t := by
          simpa [neg_div] using ((hasDerivAt_id' t).sub_const x).neg.div_const lam
        exact hlin.exp.neg.congr_deriv (by ring)
      have hc : Continuous (fun s ↦ (1 / lam) * Real.exp (-(s - x) / lam)) :=
        continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).neg).div_const lam))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (hc.intervalIntegrable T τ)]
      ring
    let F : ℝ → ℝ := fun t ↦ (1 / lam) * Real.exp (-(t - T) / lam) -
      (1 / lam) * ∑ k : Fin L.length,
        (-1 : ℝ) ^ (L.length - 1 - k.1) * Real.exp (-(t - L[k.1]) / lam)
    have hright_ae : ∀ᵐ t ∂volume, t ∈ uIoc T τ →
        poleSumKernel lam (L ++ [T]) t = F t := by
      refine ae_of_all volume fun t ht ↦ ?_
      rw [uIoc_of_le hT_mem.2] at ht
      have hfilt : (L ++ [T]).filter (· < t) = L ++ [T] :=
        List.filter_eq_self.mpr fun x hx ↦ by
          simp only [decide_eq_true_eq]
          rcases List.mem_append.mp hx with hxL | hxT
          · exact (hmax x hxL).trans ht.1
          · rw [List.mem_singleton] at hxT; exact hxT ▸ ht.1
      rw [poleSumKernel_eq_of_filter_eq hfilt,
        sum_append_singleton L T (fun x ↦ Real.exp (-(t - x) / lam)), mul_sub]
    have hF_int : ∫ t in T..τ, F t =
        (1 - Real.exp (-(τ - T) / lam)) -
          ∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1) *
            ((1 - Real.exp (-(τ - L[k.1]) / lam)) - (1 - Real.exp (-(T - L[k.1]) / lam))) := by
      have hcT : Continuous (fun t ↦ (1 / lam) * Real.exp (-(t - T) / lam)) :=
        continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).neg).div_const lam))
      have hck : ∀ k : Fin L.length, Continuous (fun t ↦
          (-1 : ℝ) ^ (L.length - 1 - k.1) * ((1 / lam) * Real.exp (-(t - L[k.1]) / lam))) :=
        fun k ↦ continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).neg).div_const lam)))
      have hcS : Continuous (fun t ↦ (1 / lam) * ∑ k : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - k.1) * Real.exp (-(t - L[k.1]) / lam)) :=
        continuous_const.mul (continuous_sum_univ fun k _ ↦ continuous_const.mul
          (Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const lam)))
      change ∫ t in T..τ, ((1 / lam) * Real.exp (-(t - T) / lam) -
        (1 / lam) * ∑ k : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - k.1) * Real.exp (-(t - L[k.1]) / lam)) = _
      rw [intervalIntegral.integral_sub (hcT.intervalIntegrable T τ) (hcS.intervalIntegrable T τ)]
      rw [show (1 - Real.exp (-(τ - T) / lam)) =
          (1 - Real.exp (-(τ - T) / lam)) - (1 - Real.exp (-(T - T) / lam)) by simp, ← hint_exp T]
      congr 1
      have hrew : (fun t ↦ (1 / lam) * ∑ k : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - k.1) * Real.exp (-(t - L[k.1]) / lam)) =
          fun t ↦ ∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1) *
            ((1 / lam) * Real.exp (-(t - L[k.1]) / lam)) := by
        ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum fun k _ ↦ (hck k).intervalIntegrable T τ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, hint_exp L[k.1] ]
    have hright_eq : ∫ t in T..τ, poleSumKernel lam (L ++ [T]) t = ∫ t in T..τ, F t :=
      intervalIntegral.integral_congr_ae hright_ae
    have hsum1 : ∑ k : Fin (L ++ [T]).length,
        (-1 : ℝ) ^ ((L ++ [T]).length - 1 - k.1) * (1 - Real.exp (-(τ - (L ++ [T])[k.1]) / lam)) =
        (1 - Real.exp (-(τ - T) / lam)) - ∑ k : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - k.1) * (1 - Real.exp (-(τ - L[k.1]) / lam)) :=
      sum_append_singleton L T (fun x ↦ 1 - Real.exp (-(τ - x) / lam))
    have hsum2 : ∑ a : Fin (L ++ [T]).length, ∑ b : Fin (L ++ [T]).length,
        (if a < b then (-1 : ℝ) ^ (b.1 - a.1) *
          (1 - Real.exp (-((L ++ [T])[b.1] - (L ++ [T])[a.1]) / lam)) else 0) =
        (∑ a : Fin L.length, ∑ b : Fin L.length,
          if a < b then (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam))
          else 0) -
        ∑ a : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - a.1) * (1 - Real.exp (-(T - L[a.1]) / lam)) :=
      sum_pairs_append_singleton L T (fun x y ↦ 1 - Real.exp (-(y - x) / lam))
    rw [hsplit, hleft_eq, hIH, hright_eq, hF_int, hsum1, hsum2]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring

private lemma ode_convolution_solution_Icc {lam a b : ℝ} (hlam : lam ≠ 0) {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (deriv f t) t) (hg : ContinuousOn g (Icc a b))
    (hode : ∀ t ∈ Icc a b, lam * deriv f t + f t + g t = 0) (hab : a ≤ b) :
    f b = f a * Real.exp (-(b - a) / lam) -
      (1 / lam) * ∫ s in a..b, g s * Real.exp (-(b - s) / lam) := by
  have hF_deriv : ∀ s ∈ Icc a b, HasDerivAt (fun x ↦ f x * Real.exp (x / lam))
      (-(1 / lam) * g s * Real.exp (s / lam)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (x / lam)) (Real.exp (s / lam) * (1 / lam)) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).div_const lam).exp
    refine ((hf s hs).mul hexp).congr_deriv ?_
    have hfd : deriv f s = -(f s + g s) / lam := eq_div_of_mul_eq hlam (by linarith [hode s hs])
    rw [hfd]; field_simp; ring
  have hF'_int : IntervalIntegrable (fun s ↦ -(1 / lam) * g s * Real.exp (s / lam)) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]
      exact (continuousOn_const.mul hg).mul
        (Real.continuous_exp.comp (continuous_id.div_const lam)).continuousOn)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hF_deriv s (Ioo_subset_Icc_self hs)) hF'_int
  have hfactor : (∫ s in a..b, -(1 / lam) * g s * Real.exp (s / lam)) * Real.exp (-b / lam) =
      -(1 / lam) * ∫ s in a..b, g s * Real.exp (-(b - s) / lam) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp_eq : Real.exp (s / lam) * Real.exp (-b / lam) = Real.exp (-(b - s) / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    calc -(1 / lam) * g s * Real.exp (s / lam) * Real.exp (-b / lam)
        = -(1 / lam) * (g s * (Real.exp (s / lam) * Real.exp (-b / lam))) := by ring
      _ = -(1 / lam) * (g s * Real.exp (-(b - s) / lam)) := by rw [hexp_eq]
  have hmul := congrArg (· * Real.exp (-b / lam)) hint
  have h1 : f b * Real.exp (b / lam) * Real.exp (-b / lam) = f b := by
    rw [mul_assoc, ← Real.exp_add, show b / lam + -b / lam = 0 by ring, Real.exp_zero, mul_one]
  have h2 : f a * Real.exp (a / lam) * Real.exp (-b / lam) = f a * Real.exp (-(b - a) / lam) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfactor, sub_mul, h1, h2] at hmul; linarith

private lemma gKer_intervalIntegrable {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw_cont : Continuous w) (hG_cont : Continuous G) (poles : Finset ℝ)
    (hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun s ↦ (1 / lam) * G s * Real.exp (-(τ - s) / lam) *
      Real.sign (w τ * w s)) volume 0 τ := by
  obtain ⟨sM, _, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ⟩ hG_cont.abs.continuousOn
  refine intervalIntegrable_of_continuousOn_diff_finset_of_bound (C := (1 / lam) * |G sM|)
      hτ poles ?_ ?_
  · have hw_ne : ∀ s ∈ Icc 0 τ \ (poles : Set ℝ), w s ≠ 0 := fun s hs hws ↦
      hs.2 (by exact_mod_cast (hpoles s).mpr ⟨hs.1.1, hws⟩)
    have hsign : ContinuousOn (fun s ↦ Real.sign (w τ * w s)) (Icc 0 τ \ (poles : Set ℝ)) := by
      by_cases hwτ0 : w τ = 0
      · simp [hwτ0, continuousOn_const]
      · exact continuousOn_sign_comp (continuousOn_const.mul hw_cont.continuousOn)
          fun s hs ↦ mul_ne_zero hwτ0 (hw_ne s hs)
    exact ((continuousOn_const.mul hG_cont.continuousOn).mul
      (Real.continuous_exp.comp (((continuous_const.sub continuous_id).neg).div_const
        lam)).continuousOn).mul hsign
  · intro s hs
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hlam),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(τ - s) / lam) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1.2]) hlam.le)
    calc (1 / lam) * |G s| * Real.exp (-(τ - s) / lam) * |Real.sign (w τ * w s)|
        ≤ ((1 / lam) * |G sM| * 1) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hsM hs.1)
            (one_div_pos.mpr hlam).le) hexp (Real.exp_pos _).le (by positivity))
            (abs_real_sign_le_one _) (abs_nonneg _) (by positivity)
      _ = (1 / lam) * |G sM| := by ring

private lemma scalar_pv_step {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw0 : w 0 ≠ 0) (hdw0 : deriv w 0 = 0) (hw_c2 : ContDiff ℝ 2 w) (hG_cont : Continuous G)
    (hode : ∀ t ≥ 0, lam * deriv (deriv w) t + deriv w t + G t * w t = 0)
    (hsimple : ∀ T ≥ 0, w T = 0 → 0 < T ∧ deriv w T ≠ 0)
    (poles : Finset ℝ) (hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0) :
    ∀ (m : ℕ) {τ : ℝ}, 0 ≤ τ → τ ∉ poles →
      ((poles.filter (· < τ)).sort (· ≤ ·)).length ≤ m →
      (∃ v, HasModifiedPVOn lam poles (fun s ↦
        (deriv w s / w s) ^ 2 * Real.exp (-(τ - s) / lam) * Real.sign (w τ * w s)) τ v) ∧
      deriv w τ / w τ =
        -(modifiedPVOn lam poles (fun s ↦
          ((deriv w s / w s) ^ 2 + (1 / lam) * G s) * Real.exp (-(τ - s) / lam) *
            Real.sign (w τ * w s)) τ) -
        poleSumKernel lam ((poles.filter (· < τ)).sort (· ≤ ·)) τ := by
  rcases differentiable_of_contDiff_two_scalar hw_c2 with ⟨hw1, hw2⟩
  let q : ℝ → ℝ := fun s ↦ deriv w s / w s
  let sqKer : ℝ → ℝ → ℝ := fun τ s ↦ q s ^ 2 * Real.exp (-(τ - s) / lam) * Real.sign (w τ * w s)
  let gKer : ℝ → ℝ → ℝ := fun τ s ↦
    (1 / lam) * G s * Real.exp (-(τ - s) / lam) * Real.sign (w τ * w s)
  let totKer : ℝ → ℝ → ℝ := fun τ s ↦
    (q s ^ 2 + (1 / lam) * G s) * Real.exp (-(τ - s) / lam) * Real.sign (w τ * w s)
  have hgKer_int : ∀ τ ≥ (0 : ℝ), IntervalIntegrable (gKer τ) volume 0 τ := fun τ hτ ↦
    gKer_intervalIntegrable hlam hw1.continuous hG_cont poles hpoles hτ
  have htotKer_cont : ∀ τ ≥ (0 : ℝ), τ ∉ poles →
      ContinuousOn (totKer τ) (Icc 0 τ \ (poles : Set ℝ)) := fun τ hτ hτ_not ↦ by
    have hwτ : w τ ≠ 0 := fun h ↦ hτ_not ((hpoles τ).mpr ⟨hτ, h⟩)
    have hw_ne : ∀ s ∈ Icc 0 τ \ (poles : Set ℝ), w s ≠ 0 := fun s hs hws ↦
      hs.2 (by exact_mod_cast (hpoles s).mpr ⟨hs.1.1, hws⟩)
    have hq_cont : ContinuousOn q (Icc 0 τ \ (poles : Set ℝ)) :=
      hw2.continuous.continuousOn.div hw1.continuous.continuousOn hw_ne
    have hsign : ContinuousOn (fun s ↦ Real.sign (w τ * w s)) (Icc 0 τ \ (poles : Set ℝ)) :=
      continuousOn_sign_comp (continuousOn_const.mul hw1.continuous.continuousOn)
        fun s hs ↦ mul_ne_zero hwτ (hw_ne s hs)
    exact (((hq_cont.pow 2).add (continuousOn_const.mul hG_cont.continuousOn)).mul
      (Real.continuous_exp.comp (((continuous_const.sub continuous_id).neg).div_const
        lam)).continuousOn).mul hsign
  have hq_ode : ∀ s ≥ (0 : ℝ), w s ≠ 0 →
      HasDerivAt q (deriv q s) s ∧
        lam * deriv q s + q s + lam * (q s ^ 2 + (1 / lam) * G s) = 0 := fun s hs hws ↦ by
    have hqd : HasDerivAt q (deriv (deriv w) s / w s - q s ^ 2) s := by
      refine ((hw2 s).hasDerivAt.div (hw1 s).hasDerivAt hws).congr_deriv ?_
      dsimp [q]; field_simp [hws]
    refine ⟨hqd.differentiableAt.hasDerivAt, ?_⟩
    rw [hqd.deriv]
    have hmul := congrArg (· * w s) (hode s hs)
    rw [zero_mul] at hmul
    dsimp [q]; field_simp [hws, hlam.ne']; linarith
  have hsame_sign_int : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Icc a b, 0 ≤ s ∧ s ∉ poles) →
      ∀ s ∈ Icc a b, Real.sign (w b * w s) = 1 := fun a b hab hno s hs ↦ by
    have hno_w : ∀ r ∈ Icc a b, w r ≠ 0 := fun r hr hwr ↦
      (hno r hr).2 ((hpoles r).mpr ⟨(hno r hr).1, hwr⟩)
    have hwb : w b ≠ 0 := hno_w b ⟨hab, le_rfl⟩
    refine Real.sign_of_pos ?_
    rcases lt_or_gt_of_ne hwb with hneg | hpos
    · have hws : w s < 0 := by
        by_contra hge; push Not at hge
        rcases intermediate_value_Icc' hs.2 hw1.continuous.continuousOn ⟨hneg.le, hge⟩ with
          ⟨c, hc, hwc⟩
        exact hno_w c ⟨hs.1.trans hc.1, hc.2⟩ hwc
      exact mul_pos_of_neg_of_neg hneg hws
    · have hws : 0 < w s := by
        by_contra hle; push Not at hle
        rcases intermediate_value_Icc hs.2 hw1.continuous.continuousOn ⟨hle, hpos.le⟩ with
          ⟨c, hc, hwc⟩
        exact hno_w c ⟨hs.1.trans hc.1, hc.2⟩ hwc
      exact mul_pos hpos hws
  have hmpv_iff_tot : ∀ τ ≥ (0 : ℝ),
      (∃ v, HasModifiedPVOn lam poles (sqKer τ) τ v) ↔
        (∃ v, HasModifiedPVOn lam poles (totKer τ) τ v) := fun τ hτ ↦ by
    have hg_pv := HasModifiedPVOn.of_intervalIntegrable lam poles hτ (hgKer_int τ hτ)
    have hsum : (fun s ↦ sqKer τ s + gKer τ s) = totKer τ := by
      ext s; dsimp [sqKer, gKer, totKer]; ring
    have hsub : (fun s ↦ totKer τ s - gKer τ s) = sqKer τ := by
      ext s; dsimp [sqKer, gKer, totKer]; ring
    constructor
    · rintro ⟨v, hv⟩; refine ⟨v + ∫ t in (0 : ℝ)..τ, gKer τ t, ?_⟩
      simpa [hsum] using hv.add hg_pv
    · rintro ⟨v, hv⟩; refine ⟨v - ∫ t in (0 : ℝ)..τ, gKer τ t, ?_⟩
      simpa [hsub] using hv.sub hg_pv
  intro m
  induction m with
  | zero =>
    intro τ hτ hτ_not hlen
    have hL_empty : (poles.filter (· < τ)).sort (· ≤ ·) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    have hdisj : ∀ T ∈ poles, ¬ (0 < T ∧ T < τ) := fun T hT ⟨_, hTτ⟩ ↦ by
      have hm : T ∈ (poles.filter (· < τ)).sort (· ≤ ·) := by
        rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨hT, hTτ⟩
      rw [hL_empty] at hm; exact List.not_mem_nil hm
    have hno : ∀ s ∈ Icc 0 τ, 0 ≤ s ∧ s ∉ poles := fun s hs ↦ by
      refine ⟨hs.1, fun hs_p ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exact hw0 ((hpoles 0).mp hs_p).2
      · rcases eq_or_lt_of_le hs.2 with rfl | hsτ
        · exact hτ_not hs_p
        · exact hdisj s hs_p ⟨hs0, hsτ⟩
    have htot_cont : ContinuousOn (totKer τ) (Icc 0 τ) := by
      have hw_ne : ∀ s ∈ Icc 0 τ, w s ≠ 0 := fun s hs hws ↦
        (hno s hs).2 ((hpoles s).mpr ⟨hs.1, hws⟩)
      have hq_cont : ContinuousOn q (Icc 0 τ) :=
        hw2.continuous.continuousOn.div hw1.continuous.continuousOn hw_ne
      have hsign : ContinuousOn (fun s ↦ Real.sign (w τ * w s)) (Icc 0 τ) :=
        continuousOn_sign_comp (continuousOn_const.mul hw1.continuous.continuousOn)
          fun s hs ↦ mul_ne_zero (hw_ne τ ⟨hτ, le_rfl⟩) (hw_ne s hs)
      exact (((hq_cont.pow 2).add (continuousOn_const.mul hG_cont.continuousOn)).mul
        (Real.continuous_exp.comp (((continuous_const.sub continuous_id).neg).div_const
          lam)).continuousOn).mul hsign
    have htot_pv : HasModifiedPVOn lam poles (totKer τ) τ (∫ s in (0 : ℝ)..τ, totKer τ s) :=
      hasModifiedPVOn_of_disjoint lam hτ hdisj htot_cont
    refine ⟨(hmpv_iff_tot τ hτ).mpr ⟨_, htot_pv⟩, ?_⟩
    have hL_filt : ((poles.filter (· < τ)).sort (· ≤ ·)).filter (· < τ) = [] := by
      rw [hL_empty, List.filter_nil]
    rw [htot_pv.modifiedPVOn_eq, poleSumKernel_eq_of_filter_eq hL_filt]
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero]
    have hg_cont : ContinuousOn (fun s ↦ lam * (q s ^ 2 + (1 / lam) * G s)) (Icc 0 τ) := by
      have hw_ne : ∀ s ∈ Icc 0 τ, w s ≠ 0 := fun s hs hws ↦
        (hno s hs).2 ((hpoles s).mpr ⟨hs.1, hws⟩)
      have hq_cont : ContinuousOn q (Icc 0 τ) :=
        hw2.continuous.continuousOn.div hw1.continuous.continuousOn hw_ne
      exact continuousOn_const.mul
        ((hq_cont.pow 2).add (continuousOn_const.mul hG_cont.continuousOn))
    have hsol := ode_convolution_solution_Icc (lam := lam) hlam.ne'
      (fun s hs ↦ (hq_ode s hs.1 fun hws ↦ (hno s hs).2 ((hpoles s).mpr ⟨hs.1, hws⟩)).1)
      hg_cont
      (fun s hs ↦ (hq_ode s hs.1 fun hws ↦ (hno s hs).2 ((hpoles s).mpr ⟨hs.1, hws⟩)).2)
      hτ
    have hq0 : q 0 = 0 := by simp [q, hdw0]
    rw [hq0, zero_mul, zero_sub] at hsol
    have heq_int : (1 / lam) * ∫ s in (0 : ℝ)..τ,
        lam * (q s ^ 2 + (1 / lam) * G s) * Real.exp (-(τ - s) / lam) =
        ∫ s in (0 : ℝ)..τ, totKer τ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ] at hs
      dsimp only [totKer]
      rw [hsame_sign_int 0 τ hτ hno s hs, mul_one]
      have := hlam.ne'; field_simp
    rw [heq_int] at hsol
    exact hsol
  | succ m ih =>
    intro τ hτ hτ_not hlen
    let P := poles.filter (· < τ)
    let L := P.sort (· ≤ ·)
    by_cases hle : L.length ≤ m
    · exact ih hτ hτ_not hle
    · have hlen_eq : L.length = m + 1 := by change L.length ≤ m + 1 at hlen; omega
      have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      let L₀ := L.dropLast; let T := L.getLast hL_ne
      have hL_eq : L = L₀ ++ [T] := (List.dropLast_append_getLast hL_ne).symm
      have hT_mem_P : T ∈ P := (Finset.mem_sort _).mp (List.getLast_mem hL_ne)
      have hT_poles : T ∈ poles := (Finset.mem_filter.mp hT_mem_P).1
      have hTτ : T < τ := (Finset.mem_filter.mp hT_mem_P).2
      obtain ⟨hT0, hdwT⟩ := hsimple T ((hpoles T).mp hT_poles).1 ((hpoles T).mp hT_poles).2
      have hpwL : L.Pairwise (· < ·) := sorted_poles_pairwise_lt P
      rw [hL_eq] at hpwL
      have hL₀_lt_T : ∀ S ∈ L₀, S < T := fun S hS ↦
        (List.pairwise_append.mp hpwL).2.2 S hS T List.mem_cons_self
      let polesLt := poles.filter (· < T)
      have hmem_L₀ : ∀ x, x ∈ L₀ ↔ x ∈ polesLt := fun x ↦ by
        have hmemL : x ∈ L ↔ x ∈ poles ∧ x < τ := by
          simp only [L, P, Finset.mem_sort, Finset.mem_filter]
        have hxL_split : x ∈ L ↔ x ∈ L₀ ∨ x = T := by
          conv_lhs => rw [hL_eq, List.mem_append, List.mem_singleton]
        constructor
        · intro hx
          have hx_lt : x < T := hL₀_lt_T x hx
          have hxP := (hmemL.mp (hxL_split.mpr (Or.inl hx))).1
          exact Finset.mem_filter.mpr ⟨hxP, hx_lt⟩
        · intro hx
          rcases Finset.mem_filter.mp hx with ⟨hxp, hxT⟩
          have hxL : x ∈ L := hmemL.mpr ⟨hxp, hxT.trans hTτ⟩
          rcases hxL_split.mp hxL with hx0 | rfl
          · exact hx0
          · exact False.elim (lt_irrefl T hxT)
      have hL₀_sort : L₀ = polesLt.sort (· ≤ ·) := by
        have hnd1 : L₀.Nodup := (List.pairwise_append.mp hpwL).1.imp ne_of_lt |>.nodup
        have hnd2 : (polesLt.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
        have hperm : L₀.Perm (polesLt.sort (· ≤ ·)) := by
          rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
          intro x; rw [hmem_L₀ x, Finset.mem_sort]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2))
          (List.pairwise_append.mp hpwL).1 (sorted_poles_pairwise_lt polesLt)
      have hL₀_len : L₀.length = m := by
        have := congrArg List.length hL_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hcongr_ins : ∀ x, 0 < x ∧ x < τ → (x ∈ poles ↔ x ∈ insert T polesLt) := fun x hx ↦ by
        simp only [Finset.mem_insert, polesLt, Finset.mem_filter]
        constructor
        · intro hxp
          have hxL : x ∈ L := by
            simp only [L, P, Finset.mem_sort, Finset.mem_filter]; exact ⟨hxp, hx.2⟩
          rw [hL_eq, List.mem_append, List.mem_singleton] at hxL
          rcases hxL with hx0 | rfl
          · exact Or.inr ⟨hxp, hL₀_lt_T x hx0⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hxp, _⟩)
          · exact hT_poles
          · exact hxp
      have hno_upper : ∀ s ∈ Ioc T τ, s ∉ poles := fun s hs hsp ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hsτ
        · exact hτ_not hsp
        · have hsL : s ∈ L := by
            simp only [L, P, Finset.mem_sort, Finset.mem_filter]; exact ⟨hsp, hsτ⟩
          rw [hL_eq, List.mem_append, List.mem_singleton] at hsL
          rcases hsL with hs0 | rfl
          · exact lt_asymm hs.1 (hL₀_lt_T s hs0)
          · exact lt_irrefl T hs.1
      have hε_ex : ∃ ε₀ > 0, ε₀ ≤ T ∧ ε₀ ≤ τ - T ∧ ∀ S ∈ polesLt, S < T - ε₀ := by
        by_cases hne : polesLt.Nonempty
        · let Smax := polesLt.max' hne
          have hSmax_lt : Smax < T := (Finset.mem_filter.mp (Finset.max'_mem polesLt hne)).2
          let ε₀ := min ((T - Smax) / 2) (min T (τ - T) / 2)
          refine ⟨ε₀, by positivity, ?_, ?_, fun S hS ↦ ?_⟩
          · exact (min_le_right _ _).trans
              ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
                (by linarith [hT0]))
          · exact (min_le_right _ _).trans
              ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans
                (by linarith [hTτ]))
          · have hSle : S ≤ Smax := Finset.le_max' polesLt S hS
            have h1 : ε₀ ≤ (T - Smax) / 2 := min_le_left _ _
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨min T (τ - T) / 2, by positivity,
            (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (by linarith [hT0]),
            (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans (by linarith [hTτ]),
            fun S hS ↦ by simp [hne] at hS⟩
      rcases hε_ex with ⟨ε₀, hε₀_pos, hε₀_T, hε₀_τ, hε₀_poles⟩
      have hδ_info : ∀ δ ∈ Ioo 0 ε₀,
          0 ≤ T - δ ∧ T - δ ∉ poles ∧ poles.filter (· < T - δ) = polesLt ∧
            T + δ ≤ τ ∧ ∀ s ∈ Icc (T + δ) τ, 0 ≤ s ∧ s ∉ poles := by
        intro δ hδ
        have hTδ_pos : 0 ≤ T - δ := by linarith [hδ.2, hε₀_T]
        have hTδ_τ : T + δ ≤ τ := by linarith [hδ.2, hε₀_τ]
        have hfilt_eq : poles.filter (· < T - δ) = polesLt := by
          ext S; simp only [Finset.mem_filter, polesLt]
          exact ⟨fun ⟨hS, hSlt⟩ ↦ ⟨hS, by linarith [hδ.1]⟩,
            fun ⟨hS, hSlt⟩ ↦ ⟨hS, lt_trans (hε₀_poles S (Finset.mem_filter.mpr ⟨hS, hSlt⟩))
              (by linarith [hδ.2])⟩⟩
        have hnot : T - δ ∉ poles := fun hmem ↦ by
          have hmem_lt : T - δ ∈ polesLt := Finset.mem_filter.mpr ⟨hmem, by linarith [hδ.1]⟩
          linarith [hε₀_poles (T - δ) hmem_lt, hδ.2]
        have hno_s : ∀ s ∈ Icc (T + δ) τ, 0 ≤ s ∧ s ∉ poles := fun s hs ↦
          ⟨by linarith [hT0, hδ.1, hs.1], hno_upper s ⟨by linarith [hδ.1, hs.1], hs.2⟩⟩
        exact ⟨hTδ_pos, hnot, hfilt_eq, hTδ_τ, hno_s⟩
      have hsign_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w τ * w (T - δ) < 0 :=
        sign_change_at_simple_zero hw1.continuous (hw1 T).hasDerivAt ((hpoles T).mp hT_poles).2
          hdwT hTτ fun s hs hws ↦ hno_upper s hs ((hpoles s).mpr ⟨hT0.le.trans hs.1.le, hws⟩)
      let I_left : ℝ → ℝ := fun δ ↦
        -Real.exp (-(τ - (T - δ)) / lam) * modifiedPVOn lam poles (totKer (T - δ)) (T - δ)
      have hleft_pv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          HasModifiedPVOn lam polesLt (totKer τ) (T - δ) (I_left δ) := by
        filter_upwards [Ioo_mem_nhdsGT hε₀_pos, hsign_ev] with δ hδ hneg
        rcases hδ_info δ hδ with ⟨hTδ_pos, hnot, hfilt_eq, _, _⟩
        have hlen_δ : ((poles.filter (· < T - δ)).sort (· ≤ ·)).length ≤ m := by
          rw [hfilt_eq, ← hL₀_sort, hL₀_len]
        have hih_δ := ih hTδ_pos hnot hlen_δ
        rcases (hmpv_iff_tot (T - δ) hTδ_pos).mp hih_δ.1 with ⟨v_δ, hv_δ⟩
        have hmpv_δ := hasModifiedPVOn_modifiedPVOn hv_δ
        have hmpv_lt : HasModifiedPVOn lam polesLt (totKer (T - δ)) (T - δ)
            (modifiedPVOn lam poles (totKer (T - δ)) (T - δ)) := by
          refine (hasModifiedPVOn_congr_poles fun x hx ↦ ?_).mp hmpv_δ
          simp only [polesLt, Finset.mem_filter]
          exact ⟨fun hxp ↦ ⟨hxp, hx.2.trans (by linarith [hδ.1])⟩, fun h ↦ h.1⟩
        have hmul_ker : (fun s ↦ (-Real.exp (-(τ - (T - δ)) / lam)) * totKer (T - δ) s) =
            totKer τ := by
          ext s; dsimp [totKer]
          rw [sign_mul_eq_neg_sign_mul hneg]
          have hexp : Real.exp (-(τ - (T - δ)) / lam) * Real.exp (-((T - δ) - s) / lam) =
              Real.exp (-(τ - s) / lam) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (-Real.exp (-(τ - (T - δ)) / lam)) *
                ((q s ^ 2 + 1 / lam * G s) * Real.exp (-((T - δ) - s) / lam) *
                  Real.sign (w (T - δ) * w s))
              = (q s ^ 2 + 1 / lam * G s) *
                  (Real.exp (-(τ - (T - δ)) / lam) * Real.exp (-((T - δ) - s) / lam)) *
                  (-Real.sign (w (T - δ) * w s)) := by ring
            _ = (q s ^ 2 + 1 / lam * G s) * Real.exp (-(τ - s) / lam) *
                  (-Real.sign (w (T - δ) * w s)) := by rw [hexp]
        rw [← hmul_ker]
        exact hmpv_lt.const_mul (-Real.exp (-(τ - (T - δ)) / lam))
      let V : ℝ := -q τ - poleSumKernel lam L τ
      have htend : Tendsto (fun δ : ℝ ↦
          I_left δ * Real.exp (2 * δ / lam) + ∫ s in (T + δ)..τ, totKer τ s)
          (𝓝[>] 0) (𝓝 V) := by
        have hadd_lim : Tendsto (fun δ : ℝ ↦
            (q (T + δ) + q (T - δ) + 1 / lam) * Real.exp (-(τ - (T + δ)) / lam) -
              (1 / lam) * Real.exp (-(τ - (T + δ)) / lam) - q τ +
              Real.exp (2 * δ / lam) * ((1 / lam) * ∑ k : Fin L₀.length,
                (-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam)))
            (𝓝[>] 0) (𝓝 V) := by
          have h1 : Tendsto (fun δ : ℝ ↦ q (T + δ) + q (T - δ) + 1 / lam) (𝓝[>] 0) (𝓝 0) :=
            simple_zero_log_deriv_sum hlam hw_c2 ((hpoles T).mp hT_poles).2 hdwT (hode T hT0.le)
          have he1 : Tendsto (fun δ : ℝ ↦ Real.exp (-(τ - (T + δ)) / lam)) (𝓝[>] 0)
              (𝓝 (Real.exp (-(τ - T) / lam))) := by
            have hc : Continuous (fun δ : ℝ ↦ Real.exp (-(τ - (T + δ)) / lam)) :=
              Real.continuous_exp.comp
                (((continuous_const.sub (continuous_const.add continuous_id)).neg).div_const lam)
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          have he2 : Tendsto (fun δ : ℝ ↦ Real.exp (2 * δ / lam)) (𝓝[>] 0) (𝓝 1) := by
            have hc : Continuous (fun δ : ℝ ↦ Real.exp (2 * δ / lam)) :=
              Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const lam)
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          have hcomb := (((h1.mul he1).sub ((tendsto_const_nhds (x := 1 / lam)).mul he1)).sub
            (tendsto_const_nhds (x := q τ))).add
            (he2.mul (tendsto_const_nhds (x := (1 / lam) * ∑ k : Fin L₀.length,
              (-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam))))
          have hfilt_L : L.filter (· < τ) = L := List.filter_eq_self.mpr fun x hx ↦ by
            simp only [decide_eq_true_eq]
            have hxP : x ∈ P := (Finset.mem_sort _).mp hx
            exact (Finset.mem_filter.mp hxP).2
          have hsum_L : poleSumKernel lam L τ =
              (1 / lam) * Real.exp (-(τ - T) / lam) -
                (1 / lam) * ∑ k : Fin L₀.length,
                  (-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam) := by
            rw [poleSumKernel_eq_of_filter_eq hfilt_L, hL_eq,
              sum_append_singleton L₀ T (fun x ↦ Real.exp (-(τ - x) / lam)), mul_sub]
          have hlim_eq : 0 * Real.exp (-(τ - T) / lam) -
              1 / lam * Real.exp (-(τ - T) / lam) - q τ +
              1 * ((1 / lam) * ∑ k : Fin L₀.length,
                (-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam)) = V := by
            rw [zero_mul, zero_sub, one_mul, show V = -q τ - poleSumKernel lam L τ from rfl,
              hsum_L]
            ring
          simpa only [hlim_eq] using hcomb
        refine hadd_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with δ hδ
        rcases hδ_info δ hδ with ⟨hTδ_pos, hnot, hfilt_eq, hTδ_τ, hno_s⟩
        have hlen_δ : ((poles.filter (· < T - δ)).sort (· ≤ ·)).length ≤ m := by
          rw [hfilt_eq, ← hL₀_sort, hL₀_len]
        have hih_δ := ih hTδ_pos hnot hlen_δ
        have hfilt_L₀ : (poles.filter (· < T - δ)).sort (· ≤ ·) = L₀ := by
          rw [hfilt_eq, ← hL₀_sort]
        have hv_eq : -modifiedPVOn lam poles (totKer (T - δ)) (T - δ) =
            q (T - δ) + poleSumKernel lam L₀ (T - δ) := by
          have := hih_δ.2
          rw [hfilt_L₀] at this
          dsimp only [totKer, q] at this ⊢; linarith
        have hL₀_filt : L₀.filter (· < T - δ) = L₀ := List.filter_eq_self.mpr fun x hx ↦ by
          simp only [decide_eq_true_eq]
          exact lt_trans (hε₀_poles x ((hmem_L₀ x).mp hx)) (by linarith [hδ.2])
        have hker_mul : Real.exp (-(τ - (T + δ)) / lam) * poleSumKernel lam L₀ (T - δ) =
            Real.exp (2 * δ / lam) * ((1 / lam) * ∑ k : Fin L₀.length,
              (-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam)) := by
          rw [poleSumKernel_eq_of_filter_eq hL₀_filt,
            mul_left_comm (Real.exp (-(τ - (T + δ)) / lam)) (1 / lam),
            mul_left_comm (Real.exp (2 * δ / lam)) (1 / lam)]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hexp : Real.exp (-(τ - (T + δ)) / lam) *
              Real.exp (-((T - δ) - L₀[k.1]) / lam) =
              Real.exp (2 * δ / lam) * Real.exp (-(τ - L₀[k.1]) / lam) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-(τ - (T + δ)) / lam) *
                ((-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-((T - δ) - L₀[k.1]) / lam))
              = (-1 : ℝ) ^ (L₀.length - 1 - k.1) *
                  (Real.exp (-(τ - (T + δ)) / lam) * Real.exp (-((T - δ) - L₀[k.1]) / lam)) := by
                ring
            _ = Real.exp (2 * δ / lam) *
                  ((-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam)) := by
                rw [hexp]; ring
        have hleft_simp : I_left δ * Real.exp (2 * δ / lam) =
            q (T - δ) * Real.exp (-(τ - (T + δ)) / lam) +
              Real.exp (2 * δ / lam) * ((1 / lam) * ∑ k : Fin L₀.length,
                (-1 : ℝ) ^ (L₀.length - 1 - k.1) * Real.exp (-(τ - L₀[k.1]) / lam)) := by
          have hexp : Real.exp (-(τ - (T - δ)) / lam) * Real.exp (2 * δ / lam) =
              Real.exp (-(τ - (T + δ)) / lam) := by
            rw [← Real.exp_add]; congr 1; ring
          calc I_left δ * Real.exp (2 * δ / lam)
              = (Real.exp (-(τ - (T - δ)) / lam) * Real.exp (2 * δ / lam)) *
                  (-modifiedPVOn lam poles (totKer (T - δ)) (T - δ)) := by
                dsimp [I_left]; ring
            _ = Real.exp (-(τ - (T + δ)) / lam) * (q (T - δ) + poleSumKernel lam L₀ (T - δ)) := by
                rw [hexp, hv_eq]
            _ = q (T - δ) * Real.exp (-(τ - (T + δ)) / lam) +
                  Real.exp (-(τ - (T + δ)) / lam) * poleSumKernel lam L₀ (T - δ) := by ring
            _ = _ := by rw [hker_mul]
        have hg_cont : ContinuousOn (fun s ↦ lam * (q s ^ 2 + (1 / lam) * G s))
            (Icc (T + δ) τ) := by
          have hw_ne : ∀ s ∈ Icc (T + δ) τ, w s ≠ 0 := fun s hs hws ↦
            (hno_s s hs).2 ((hpoles s).mpr ⟨(hno_s s hs).1, hws⟩)
          have hq_cont : ContinuousOn q (Icc (T + δ) τ) :=
            hw2.continuous.continuousOn.div hw1.continuous.continuousOn hw_ne
          exact continuousOn_const.mul
            ((hq_cont.pow 2).add (continuousOn_const.mul hG_cont.continuousOn))
        have hsol_R := ode_convolution_solution_Icc (lam := lam) hlam.ne'
          (fun s hs ↦ (hq_ode s (hno_s s hs).1 fun hws ↦
            (hno_s s hs).2 ((hpoles s).mpr ⟨(hno_s s hs).1, hws⟩)).1)
          hg_cont
          (fun s hs ↦ (hq_ode s (hno_s s hs).1 fun hws ↦
            (hno_s s hs).2 ((hpoles s).mpr ⟨(hno_s s hs).1, hws⟩)).2)
          hTδ_τ
        have heq_R : (1 / lam) * ∫ s in (T + δ)..τ,
            lam * (q s ^ 2 + (1 / lam) * G s) * Real.exp (-(τ - s) / lam) =
            ∫ s in (T + δ)..τ, totKer τ s := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hTδ_τ] at hs
          dsimp only [totKer]
          rw [hsame_sign_int (T + δ) τ hTδ_τ hno_s s hs, mul_one]
          have := hlam.ne'; field_simp
        rw [heq_R] at hsol_R
        have hright_simp : ∫ s in (T + δ)..τ, totKer τ s =
            q (T + δ) * Real.exp (-(τ - (T + δ)) / lam) - q τ := by linarith
        rw [hleft_simp, hright_simp]; ring
      have htot_cont' :
          ContinuousOn (totKer τ) (Icc 0 τ \ ((insert T polesLt : Finset ℝ) : Set ℝ)) :=
        (htotKer_cont τ hτ hτ_not).mono fun x hx ↦ ⟨hx.1, fun hxp ↦ by
          by_cases hx0 : x = 0
          · exact hw0 (hx0 ▸ (hpoles x).mp hxp).2
          · have hx_pos : 0 < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx0)
            have hx_lt : x < τ := lt_of_le_of_ne hx.1.2 fun heq ↦ hτ_not (heq ▸ hxp)
            exact hx.2 ((hcongr_ins x ⟨hx_pos, hx_lt⟩).mp hxp)⟩
      have htot_ins := hasModifiedPVOn_insert_of_tendsto_asymmetric hT0 hTτ
        (fun S hS ↦ (Finset.mem_filter.mp hS).2) htot_cont' hleft_pv htend
      have htot_pv : HasModifiedPVOn lam poles (totKer τ) τ V :=
        (hasModifiedPVOn_congr_poles hcongr_ins).mpr htot_ins
      refine ⟨(hmpv_iff_tot τ hτ).mpr ⟨_, htot_pv⟩, ?_⟩
      rw [htot_pv.modifiedPVOn_eq]
      dsimp only [V, L, P, q]
      ring

/-- Scalar pole-crossing package (Appendix C.3): for a $C^2$ scalar solution of
$\lambda \ddot{w} + \dot{w} + G(t) w = 0$ with $w(0) \neq 0$, $\dot{w}(0) = 0$, isolated simple
zeros, and a uniform asymptotic lower bound $|w(t)| \ge c > 0$ for $t \ge T_0$, the non-negative
zero set is finite, the inner modified principal value and outer Cauchy principal value exist for
every $\tau \ge 0$ away from zeros, and $\ln |w(\tau)|$ satisfies the exact Appendix C.3 formula. -/
theorem scalar_pole_crossing_package {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw0 : w 0 ≠ 0) (hdw0 : deriv w 0 = 0) (hw_c2 : ContDiff ℝ 2 w) (hG_cont : Continuous G)
    (hode : ∀ t ≥ 0, lam * deriv (deriv w) t + deriv w t + G t * w t = 0)
    {T₀ c : ℝ} (hc : 0 < c) (hlb : ∀ t ≥ T₀, c ≤ |w t|)
    (hsimple : ∀ T ≥ 0, w T = 0 → 0 < T ∧ deriv w T ≠ 0) :
    ({t : ℝ | 0 ≤ t ∧ w t = 0}).Finite ∧
    (∀ {τ : ℝ}, 0 ≤ τ → τ ∉ nonnegZeroFinset w →
      (∃ v, HasModifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
        (deriv w s / w s) ^ 2 * Real.exp (-(τ - s) / lam) * Real.sign (w τ * w s)) τ v) ∧
      (∃ v, HasCauchyPVOn (nonnegZeroFinset w) (fun t ↦
        modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
          (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ v) ∧
      Real.log |w τ| = Real.log |w 0| -
        cauchyPVOn (nonnegZeroFinset w) (fun t ↦
          modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
            (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ -
        (1 / lam) * (∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t,
          G s * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) -
        ∑ k : Fin (((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·)).length,
          (-1 : ℝ) ^ ((((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·)).length - 1 - k.1) *
            (1 - Real.exp (-(τ - (((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·))[k.1]) /
              lam)) +
        2 * ∑ a : Fin (((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·)).length,
          ∑ b : Fin (((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·)).length,
            if a < b then
              (-1 : ℝ) ^ (b.1 - a.1) *
                (1 - Real.exp (-((((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·))[b.1] -
                  (((nonnegZeroFinset w).filter (· < τ)).sort (· ≤ ·))[a.1]) / lam))
            else 0) := by
  rcases differentiable_of_contDiff_two_scalar hw_c2 with ⟨hw1, hw2⟩
  have hfin : ({t : ℝ | 0 ≤ t ∧ w t = 0}).Finite :=
    finite_nonneg_zeros hc hw1.continuous hlb fun T hT hwT ↦
      ⟨(hw1 T).hasDerivAt, (hsimple T hT hwT).2⟩
  let poles := nonnegZeroFinset w
  have hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0 := fun t ↦ mem_nonnegZeroFinset hfin
  have hstep := scalar_pv_step hlam hw0 hdw0 hw_c2 hG_cont hode hsimple poles hpoles
  refine ⟨hfin, fun {τ} hτ hτ_not ↦ ?_⟩
  let q : ℝ → ℝ := fun s ↦ deriv w s / w s
  let sqKer : ℝ → ℝ → ℝ := fun t s ↦ q s ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)
  let gKer : ℝ → ℝ → ℝ := fun t s ↦
    (1 / lam) * G s * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)
  let totKer : ℝ → ℝ → ℝ := fun t s ↦
    (q s ^ 2 + (1 / lam) * G s) * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)
  let Lτ := (poles.filter (· < τ)).sort (· ≤ ·)
  have hmpv_τ := (hstep Lτ.length hτ hτ_not le_rfl).1
  have h0_not : (0 : ℝ) ∉ poles := fun h ↦ hw0 ((hpoles 0).mp h).2
  have hgKer_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable (gKer t) volume 0 t := fun t ht ↦
    gKer_intervalIntegrable hlam hw1.continuous hG_cont poles hpoles ht
  let Gint : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, gKer t s
  have hGint_int : IntervalIntegrable Gint volume 0 τ := by
    obtain ⟨sM, _, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ⟩ hG_cont.abs.continuousOn
    refine intervalIntegrable_of_continuousOn_diff_finset_of_bound (C := τ * ((1 / lam) * |G sM|))
        hτ poles ?_ ?_
    · intro t ht
      have hwt : w t ≠ 0 := fun h ↦ ht.2 (by exact_mod_cast (hpoles t).mpr ⟨ht.1.1, h⟩)
      have hev_sign : ∀ᶠ r in 𝓝 t, ∀ s, Real.sign (w r * w s) = Real.sign (w t * w s) := by
        have hmul_pos : ∀ᶠ r in 𝓝 t, 0 < w r * w t := by
          have h0 : 0 < w t * w t := mul_self_pos.mpr hwt
          exact (hw1.continuous.continuousAt.mul continuousAt_const).eventually (Ioi_mem_nhds h0)
        filter_upwards [hmul_pos] with r hr s
        rw [real_sign_mul (w r) (w s), real_sign_mul (w t) (w s)]
        rcases lt_or_gt_of_ne hwt with hneg | hpos
        · have hrn : w r < 0 := by nlinarith
          rw [Real.sign_of_neg hrn, Real.sign_of_neg hneg]
        · have hrp : 0 < w r := by nlinarith
          rw [Real.sign_of_pos hrp, Real.sign_of_pos hpos]
      let base : ℝ → ℝ := fun s ↦ (1 / lam) * G s * Real.exp (s / lam) * Real.sign (w t * w s)
      have hbase_int : IntervalIntegrable base volume 0 τ := by
        obtain ⟨sN, _, hsN⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ⟩
          (hG_cont.abs.mul (Real.continuous_exp.comp (continuous_id.div_const lam))).continuousOn
        refine intervalIntegrable_of_continuousOn_diff_finset_of_bound
            (C := (1 / lam) * (|G sN| * Real.exp (sN / lam))) hτ poles ?_ ?_
        · have hw_ne : ∀ s ∈ Icc 0 τ \ (poles : Set ℝ), w s ≠ 0 := fun s hs hws ↦
            hs.2 (by exact_mod_cast (hpoles s).mpr ⟨hs.1.1, hws⟩)
          have hsign := continuousOn_sign_comp (continuousOn_const.mul hw1.continuous.continuousOn)
            fun s hs ↦ mul_ne_zero hwt (hw_ne s hs)
          exact ((continuousOn_const.mul hG_cont.continuousOn).mul
            (Real.continuous_exp.comp (continuous_id.div_const lam)).continuousOn).mul hsign
        · intro s hs; dsimp [base]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hlam),
            abs_of_pos (Real.exp_pos _)]
          calc (1 / lam) * |G s| * Real.exp (s / lam) * |Real.sign (w t * w s)|
              ≤ (1 / lam) * (|G sN| * Real.exp (sN / lam)) * 1 := by
                rw [mul_assoc (1 / lam) |G s|]
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hsN hs.1) (one_div_pos.mpr hlam).le)
                  (abs_real_sign_le_one _) (abs_nonneg _) (by positivity)
            _ = (1 / lam) * (|G sN| * Real.exp (sN / lam)) := by ring
      have hprim_uIcc := intervalIntegral.continuousOn_primitive_interval' hbase_int left_mem_uIcc
      rw [uIcc_of_le hτ] at hprim_uIcc
      have hprim : ContinuousOn (fun r ↦ Real.exp (-r / lam) * ∫ s in (0 : ℝ)..r, base s)
          (Icc 0 τ) :=
        (Real.continuous_exp.comp (continuous_id.neg.div_const lam)).continuousOn.mul hprim_uIcc
      have heq_nhd : Gint =ᶠ[𝓝[Icc 0 τ \ (poles : Set ℝ)] t]
          fun r ↦ Real.exp (-r / lam) * ∫ s in (0 : ℝ)..r, base s := by
        filter_upwards [nhdsWithin_le_nhds hev_sign, self_mem_nhdsWithin] with r hr _
        dsimp only [Gint]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [gKer, base]; rw [hr s]
        have hexp : Real.exp (-r / lam) * Real.exp (s / lam) = Real.exp (-(r - s) / lam) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 / lam) * G s * Real.exp (-(r - s) / lam) * Real.sign (w t * w s)
            = (1 / lam) * G s * (Real.exp (-r / lam) * Real.exp (s / lam)) *
                Real.sign (w t * w s) := by rw [hexp]
          _ = Real.exp (-r / lam) *
                ((1 / lam) * G s * Real.exp (s / lam) * Real.sign (w t * w s)) := by ring
      exact ((hprim t ht.1).mono sdiff_subset).congr_of_eventuallyEq heq_nhd
        (heq_nhd.self_of_nhdsWithin ht)
    · intro t ht; dsimp [Gint]
      have hbd_in : ∀ s ∈ Icc 0 t, |gKer t s| ≤ (1 / lam) * |G sM| := fun s hs ↦ by
        dsimp [gKer]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hlam),
          abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(t - s) / lam) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
        calc (1 / lam) * |G s| * Real.exp (-(t - s) / lam) * |Real.sign (w t * w s)|
            ≤ ((1 / lam) * |G sM| * 1) * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hsM ⟨hs.1, hs.2.trans ht.1.2⟩)
                (one_div_pos.mpr hlam).le) hexp (Real.exp_pos _).le (by positivity))
                (abs_real_sign_le_one _) (abs_nonneg _) (by positivity)
          _ = (1 / lam) * |G sM| := by ring
      calc |∫ s in (0 : ℝ)..t, gKer t s|
          ≤ ∫ s in (0 : ℝ)..t, |gKer t s| := intervalIntegral.abs_integral_le_integral_abs ht.1.1
        _ ≤ ∫ _ in (0 : ℝ)..t, ((1 / lam) * |G sM|) :=
            intervalIntegral.integral_mono_on ht.1.1 (hgKer_int t ht.1.1).abs
              intervalIntegrable_const fun s hs ↦ hbd_in s hs
        _ = t * ((1 / lam) * |G sM|) := by simp; ring
        _ ≤ τ * ((1 / lam) * |G sM|) := mul_le_mul_of_nonneg_right ht.1.2 (by positivity)
  have hpSk_int : IntervalIntegrable (poleSumKernel lam Lτ) volume 0 τ :=
    intervalIntegrable_of_continuousOn_diff_finset_of_bound (C := (1 / lam) * (Lτ.length : ℝ))
      hτ poles
      ((poleSumKernel_continuousOn lam Lτ 0 τ).mono fun x hx ↦ ⟨hx.1, fun hxL ↦ by
        have hxP : x ∈ poles.filter (· < τ) := (Finset.mem_sort _).mp hxL
        exact hx.2 (Finset.mem_filter.mp hxP).1⟩)
      (fun t _ ↦ poleSumKernel_bound hlam Lτ t)
  have hlog_deriv : ∀ t ∈ Icc 0 τ \ (poles : Set ℝ),
      HasDerivAt (fun s ↦ Real.log |w s|) (q t) t := fun t ht ↦ by
    have hwt : w t ≠ 0 := fun h ↦ ht.2 (by exact_mod_cast (hpoles t).mpr ⟨ht.1.1, h⟩)
    rcases lt_or_gt_of_ne hwt with hneg | hpos
    · have hev : (fun s ↦ Real.log |w s|) =ᶠ[𝓝 t] fun s ↦ Real.log (-w s) :=
        (hw1.continuous.continuousAt.eventually (Iio_mem_nhds hneg)).mono fun s (hs : w s < 0) ↦ by
          dsimp only; rw [abs_of_neg hs]
      exact (((hw1 t).hasDerivAt.fun_neg.log (neg_ne_zero.mpr hwt)).congr_of_eventuallyEq
        hev).congr_deriv (neg_div_neg_eq (deriv w t) (w t))
    · have hev : (fun s ↦ Real.log |w s|) =ᶠ[𝓝 t] fun s ↦ Real.log (w s) :=
        (hw1.continuous.continuousAt.eventually (Ioi_mem_nhds hpos)).mono fun s (hs : 0 < w s) ↦ by
          dsimp only; rw [abs_of_pos hs]
      exact ((hw1 t).hasDerivAt.log hwt).congr_of_eventuallyEq hev
  have hq_cont : ContinuousOn q (Icc 0 τ \ (poles : Set ℝ)) :=
    hw2.continuous.continuousOn.div hw1.continuous.continuousOn fun s hs hws ↦
      hs.2 (by exact_mod_cast (hpoles s).mpr ⟨hs.1.1, hws⟩)
  have hjmp : ∀ T ∈ poles, 0 < T ∧ T < τ →
      Tendsto (fun δ : ℝ ↦ Real.log |w (T + δ)| - Real.log |w (T - δ)|) (𝓝[>] 0) (𝓝 0) :=
    fun T hT _ ↦ simple_zero_log_jump (hw1 T).hasDerivAt ((hpoles T).mp hT).2
      (hsimple T ((hpoles T).mp hT).1 ((hpoles T).mp hT).2).2
  have hpv_negq := hasCauchyPVOn_neg_deriv_of_jump_zero hτ h0_not hτ_not hlog_deriv hq_cont hjmp
  have hpv_gint := HasCauchyPVOn.of_intervalIntegrable poles hτ hGint_int
  have hpv_sk := HasCauchyPVOn.of_intervalIntegrable poles hτ hpSk_int
  have hpv_rhs := (hpv_negq.sub hpv_gint).sub hpv_sk
  have heq_off : ∀ t ∈ Icc 0 τ \ (poles : Set ℝ),
      (-q t - Gint t - poleSumKernel lam Lτ t) = modifiedPVOn lam poles (sqKer t) t := by
    intro t ht
    have hnot : t ∉ poles := fun h ↦ ht.2 (by exact_mod_cast h)
    have hlen_t : ((poles.filter (· < t)).sort (· ≤ ·)).length ≤ Lτ.length := by
      rw [Finset.length_sort, Finset.length_sort]
      exact Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          lt_of_lt_of_le (Finset.mem_filter.mp hx).2 ht.1.2⟩
    have hstep_t := hstep Lτ.length ht.1.1 hnot hlen_t
    have hL_filt_t : Lτ.filter (· < t) = (poles.filter (· < t)).sort (· ≤ ·) := by
      dsimp [Lτ]; rw [sort_filter_lt]
      congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hx, _⟩, hxt⟩ ↦ ⟨hx, hxt⟩, fun ⟨hx, hxt⟩ ↦ ⟨⟨hx, hxt.trans_le ht.1.2⟩, hxt⟩⟩
    have hself_filt_t : ((poles.filter (· < t)).sort (· ≤ ·)).filter (· < t) =
        (poles.filter (· < t)).sort (· ≤ ·) :=
      List.filter_eq_self.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq]
        exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2
    have hsk_eq : poleSumKernel lam ((poles.filter (· < t)).sort (· ≤ ·)) t =
        poleSumKernel lam Lτ t :=
      (poleSumKernel_eq_of_filter_eq hself_filt_t).trans
        (poleSumKernel_eq_of_filter_eq hL_filt_t).symm
    have hsq_ex : ∃ v, HasModifiedPVOn lam poles (sqKer t) t v := hstep_t.1
    have hg_ex : ∃ v, HasModifiedPVOn lam poles (gKer t) t v :=
      ⟨Gint t, HasModifiedPVOn.of_intervalIntegrable lam poles ht.1.1 (hgKer_int t ht.1.1)⟩
    have hadd_eq : modifiedPVOn lam poles (totKer t) t =
        modifiedPVOn lam poles (sqKer t) t + Gint t := by
      have htot_fun : totKer t = fun s ↦ sqKer t s + gKer t s := by
        ext s; dsimp [totKer, sqKer, gKer]; ring
      rw [htot_fun, modifiedPVOn_add hsq_ex hg_ex,
        (HasModifiedPVOn.of_intervalIntegrable lam poles ht.1.1
          (hgKer_int t ht.1.1)).modifiedPVOn_eq]
    have hst := hstep_t.2
    change q t = -modifiedPVOn lam poles (totKer t) t -
      poleSumKernel lam ((poles.filter (· < t)).sort (· ≤ ·)) t at hst
    rw [hadd_eq, hsk_eq] at hst
    linarith
  have hpv_sq := hpv_rhs.congr_off_poles h0_not hτ_not heq_off
  have hcauchy_eq := hpv_sq.cauchyPVOn_eq
  have hGint_eq : ∫ t in (0 : ℝ)..τ, Gint t =
      (1 / lam) * ∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t,
        G s * Real.exp (-(t - s) / lam) * Real.sign (w t * w s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [Gint, gKer]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  have hSk_eq := poleSumKernel_integral_eq hlam Lτ hτ (sorted_poles_pairwise_lt _) fun x hx ↦ by
    have hxP : x ∈ poles.filter (· < τ) := (Finset.mem_sort _).mp hx
    have hxp := (Finset.mem_filter.mp hxP).1
    have hx0 : 0 < x := lt_of_le_of_ne ((hpoles x).mp hxp).1 fun heq ↦ h0_not (heq ▸ hxp)
    exact ⟨hx0, (Finset.mem_filter.mp hxP).2.le⟩
  refine ⟨hmpv_τ, ⟨_, hpv_sq⟩, ?_⟩
  rw [hcauchy_eq, hGint_eq, hSk_eq]
  dsimp only [Lτ, poles]
  ring

end ScalarPoleCrossing

end Papers.arxiv_2403_05293
