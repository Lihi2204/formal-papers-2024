module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs
public import Papers.arxiv_2407_10218.PreliminaryProperties

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2407_10218.OriginDichotomy
import Papers.arxiv_2407_10218.SingularBVP
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First-Order Reduction, Nutrient Upper Bound, and Threshold Regularity

First-order singular ODE reduction `(N, z)` in bacterial-density coordinates, origin slope
dichotomy for `β'(τ⁻)`, non-sharpness at `l = 1`, `c`-independent nutrient upper bound
`η(τ⁻) ≤ √(e^D)`, and classification of classical (`τ = +∞`) versus sharp (`τ < +∞`) wavefronts
under standard Lean axioms for the degenerate bacterial-growth system (`arXiv:2407.10218v1`).

## Main declarations

* `Papers.«arxiv-2407.10218».semiWavefront_Iio_eta_le_sqrt_exp`,
  `semiWavefront_univ_eta_le_sqrt_exp`, `semiWavefront_eta_le_sqrt_exp`: upper bound
  `η ≤ √(e^D)` independent of the wave speed `c` (`p:equilim`, `eq-etad`).
* `Papers.«arxiv-2407.10218».beta_inv_reduction`, `wavefront_first_order_reduction`:
  first-order reduction to `(N, z)` in bacterial-density coordinates (`e:Nfun`, `e:z`, `e:zsist`).
* `Papers.«arxiv-2407.10218».wavefront_deriv_beta_at_threshold`: dichotomy
  `β'(τ⁻) ∈ {0, -c / (D η(τ))}` (`l:beta'intau`).
* `Papers.«arxiv-2407.10218».wavefront_not_sharp_one`: wavefronts cannot be sharp at `1`
  (`rem-yy`).
* `Papers.«arxiv-2407.10218».semiWavefront_univ_isClassicalWavefront`,
  `semiWavefront_finite_extension_iff`, `wavefront_finite_threshold_isSharp`: threshold regularity
  and canonical extension beyond finite `τ` (`p:tau`, `e:dopotau`).

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 2):
  `e:Nfun`, `e:z`, `e:zsist`, `l:beta'intau`, `rem-yy`, `p:equilim`, `eq-etad`, `p:tau`, and
  `e:dopotau`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section Helpers

/-- Derivative of `t ↦ exp (c * t)`. -/
private theorem hasDerivAt_exp_mul (c s : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)

/-- Derivative of `t ↦ exp (c * (a - t))`. -/
private theorem hasDerivAt_exp_mul_sub (c a s : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * (a - t))) (-c * Real.exp (c * (a - s))) s := by
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (c * (a - s))).comp s
    (by simpa using ((hasDerivAt_const s a).sub (hasDerivAt_id s)).const_mul c :
      HasDerivAt (fun t ↦ c * (a - t)) (-c) s)

/-- On an open set `J`, a `C^2` function has `C^1` derivative `deriv f`. -/
private theorem contDiffOn_deriv_of_isOpen {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f J) : ContDiffOn ℝ 1 (deriv f) J :=
  (hf.derivWithin hJ.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
    fun _ hs ↦ (derivWithin_of_isOpen hJ hs).symm

/-- Pointwise `HasDerivAt` from `ContDiffOn ℝ n f J` on an open set `J` (`n ≠ 0`). -/
private theorem hasDerivAt_of_contDiffOn {J : Set ℝ} (hJ : IsOpen J) {n : WithTop ℕ∞}
    (hn : n ≠ 0) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f J) {s : ℝ} (hs : s ∈ J) :
    HasDerivAt f (deriv f s) s :=
  ((hf.differentiableOn hn).differentiableAt (hJ.mem_nhds hs)).hasDerivAt

/-- Extract the ordinary-derivative nutrient ODE on `Iio a`. -/
private theorem isNutrientODE_Iio_eq {c a : ℝ} {η β : ℝ → ℝ}
    (hode : IsNutrientODE c (Iio a) η β) {ξ : ℝ} (hξ : ξ < a) :
    deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ := by
  have h1 := (isNutrientODE_iff.mp hode).2 ξ hξ
  have heq : derivWithin η (Iio a) =ᶠ[𝓝 ξ] deriv η := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs; exact derivWithin_of_isOpen isOpen_Iio hs
  rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ, heq.deriv_eq] at h1
  linarith

/-- `IntervalIntegrable` on `a..b` (`a ≤ b`) from `ContinuousOn` on `Icc a b`. -/
private theorem intervalIntegrable_of_continuousOn {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.integrableOn_compact isCompact_Icc)

/-- Monotone bounded-above function on `Iio a` tends to `sSup (f '' Iio a)` as `ξ → a⁻`. -/
private theorem tendsto_nhdsLT_csSup_of_monotoneOn {a : ℝ} {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Iio a)) (hbdd : BddAbove (f '' Iio a)) :
    Tendsto f (𝓝[<] a) (𝓝 (sSup (f '' Iio a))) := tendsto_order.mpr
  ⟨fun y hy ↦ by
    obtain ⟨_, ⟨ξ₀, hξ₀, rfl⟩, hy'⟩ := exists_lt_of_lt_csSup (s := f '' Iio a)
      ⟨f (a - 1), ⟨a - 1, mem_Iio.mpr (by linarith), rfl⟩⟩ hy
    filter_upwards [Ioo_mem_nhdsLT hξ₀] with s hs
    exact lt_of_lt_of_le hy' (hmono hξ₀ hs.2 hs.1.le),
   fun y hy ↦ by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_of_le_of_lt (le_csSup hbdd ⟨s, hs, rfl⟩) hy⟩

/-- Local equality for `if s < a then f s else g s` on `Iio a`. -/
private theorem eventuallyEq_ite_lt {a ξ : ℝ} {f g : ℝ → ℝ} (h : ξ < a) :
    (fun s ↦ if s < a then f s else g s) =ᶠ[𝓝 ξ] f := by
  filter_upwards [isOpen_Iio.mem_nhds h] with s hs; simp [mem_Iio.mp hs]

/-- Local equality for `if s < a then f s else g s` on `Ioi a`. -/
private theorem eventuallyEq_ite_gt {a ξ : ℝ} {f g : ℝ → ℝ} (h : a < ξ) :
    (fun s ↦ if s < a then f s else g s) =ᶠ[𝓝 ξ] g := by
  filter_upwards [isOpen_Ioi.mem_nhds h] with s hs; simp [not_lt.mpr (mem_Ioi.mp hs).le]

/-- `ContDiff ℝ 1 f` from a global continuous derivative `g`. -/
private theorem contDiff_one_of_hasDerivAt {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) : ContDiff ℝ 1 f := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hd x).differentiableAt, fun h ↦ absurd h (by simp),
    (show deriv f = g from funext fun x ↦ (hd x).deriv) ▸ contDiff_zero.mpr hg⟩

/-- Continuity on `Ico 0 1` from right limit at `0` and continuity on `Ioo 0 1`. -/
private theorem continuousOn_Ico_zero_one {z : ℝ → ℝ}
    (hz_0 : Tendsto z (𝓝[>] 0) (𝓝 (z 0))) (hz_Ioo : ∀ b ∈ Ioo (0 : ℝ) 1, ContinuousAt z b) :
    ContinuousOn z (Ico 0 1) := fun b hb ↦ (eq_or_lt_of_le hb.1).elim
  (fun h ↦ h ▸ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz_0 ε hε
    exact ⟨δ, hδ, fun x hx hd ↦
      (eq_or_lt_of_le hx.1).elim (fun h0 ↦ by simpa [← h0] using hε) (fun h0 ↦ hb h0 hd)⟩)
  (fun hb0 ↦ (hz_Ioo b ⟨hb0, hb.2⟩).continuousWithinAt)

/-- Continuity on `Icc 0 1` from boundary limits at `0⁺`, `1⁻` and continuity on `Ioo 0 1`. -/
private theorem continuousOn_Icc_zero_one {z : ℝ → ℝ}
    (hz_0 : Tendsto z (𝓝[>] 0) (𝓝 (z 0))) (hz_1 : Tendsto z (𝓝[<] 1) (𝓝 (z 1)))
    (hz_Ioo : ∀ b ∈ Ioo (0 : ℝ) 1, ContinuousAt z b) :
    ContinuousOn z (Icc 0 1) := fun b hb ↦ (eq_or_lt_of_le hb.2).elim
  (fun h ↦ h.symm ▸ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hb'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz_1 ε hε
    exact ⟨δ, hδ, fun x hx hd ↦
      (eq_or_lt_of_le hx.2).elim (fun h1 ↦ by simpa [h1] using hε) (fun h1 ↦ hb' h1 hd)⟩)
  (fun hb1 ↦ (continuousOn_Ico_zero_one hz_0 hz_Ioo b ⟨hb.1, hb1⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb1)))
      fun _ hx ↦ ⟨hx.1.1, hx.2⟩))

/-- Restricting a semi-wavefront on `univ` to `Iio a` given non-constancy on `Iio a`. -/
private theorem isSemiWavefrontNeg_Iio_of_univ_of_nc {D c a : ℝ} {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c univ η β)
    (hη_nc : NonConstantOn η (Iio a)) (hβ_nc : NonConstantOn β (Iio a)) :
    IsSemiWavefrontNeg D c (Iio a) η β := by
  obtain ⟨_, _, hη_mono, hβ_anti, hode, hweak, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  rw [isSemiWavefrontNeg_iff]
  refine ⟨hη_nc, hβ_nc, hη_mono.mono (subset_univ _), hβ_anti.mono (subset_univ _), ?_, ?_, hbc⟩
  · rw [isNutrientODE_iff] at hode ⊢
    refine ⟨hode.1.mono (subset_univ _), fun ξ hξ ↦ ?_⟩
    have heq : derivWithin η (Iio a) =ᶠ[𝓝 ξ] deriv η := by
      filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs; exact derivWithin_of_isOpen isOpen_Iio hs
    rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ, heq.deriv_eq]
    simpa only [derivWithin_univ] using hode.2 ξ (mem_univ ξ)
  · rw [isBacteriaWeak_iff] at hweak ⊢
    refine ⟨hweak.1.mono (subset_univ _), hweak.2.1.mono (subset_univ _),
      ae_restrict_of_ae (by simpa using hweak.2.2.1),
      hweak.2.2.2.1.mono_set (subset_univ _), fun ψ hψ hsupp hsub ↦ ?_⟩
    rw [interior_Iio] at hsub; rw [← hweak.2.2.2.2 ψ hψ hsupp (by simp)]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (ae_of_all _ fun s hs ↦ ?_)).symm
    have hnot : s ∉ tsupport ψ := fun hmem ↦ hs.2 (hsub hmem)
    have hdψ0 : deriv ψ s = 0 := by rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp
    simp [image_eq_zero_of_notMem_tsupport hnot, hdψ0]

/-- Restricting a semi-wavefront on `univ` to `Iio a` for sufficiently large `a`. -/
private theorem isSemiWavefrontNeg_Iio_of_univ {D c : ℝ} {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c univ η β) :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, IsSemiWavefrontNeg D c (Iio a) η β := by
  obtain ⟨hη_nc, hβ_nc, _, _, _, _, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨ξ₁, _, ξ₂, _, hη_ne⟩ := nonConstantOn_iff.mp hη_nc
  obtain ⟨ζ₁, _, ζ₂, _, hβ_ne⟩ := nonConstantOn_iff.mp hβ_nc
  exact ⟨max (max ξ₁ ξ₂) (max ζ₁ ζ₂) + 1, fun a ha ↦ isSemiWavefrontNeg_Iio_of_univ_of_nc hsw
    (nonConstantOn_iff.mpr ⟨ξ₁, by grind, ξ₂, by grind, hη_ne⟩)
    (nonConstantOn_iff.mpr ⟨ζ₁, by grind, ζ₂, by grind, hβ_ne⟩)⟩

/-- Qualitative properties of a semi-wavefront on `univ` with `β > 0` everywhere. -/
private theorem semiWavefront_univ_props {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c univ η β) (hβ_pos : ∀ ξ : ℝ, 0 < β ξ) :
    Tendsto (deriv η) atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0) ∧
      (∀ ξ : ℝ, 0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧
        DifferentiableAt ℝ β ξ ∧ deriv β ξ < 0) ∧
      (∀ ξ : ℝ, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) ∧
      ContDiff ℝ 2 β := by
  obtain ⟨a₀, ha₀⟩ := isSemiWavefrontNeg_Iio_of_univ hsw
  have h0 := semiWavefront_Iio_props hD hc (ha₀ a₀ le_rfl) (fun ξ _ ↦ hβ_pos ξ)
  exact ⟨h0.1, h0.2.1,
    fun ξ ↦ (semiWavefront_Iio_props hD hc (ha₀ (max a₀ (ξ + 1)) (le_max_left _ _))
      (fun s _ ↦ hβ_pos s)).2.2 ξ (by grind),
    fun ξ ↦ semiWavefront_first_integral_Iio hD hc (ha₀ (max a₀ (ξ + 1)) (le_max_left _ _))
      (fun s _ ↦ hβ_pos s) ξ (by grind),
    contDiffOn_univ.mp fun ξ _ ↦ ((semiWavefront_contDiffOn_two hD hc
      (ha₀ (max a₀ (ξ + 1)) (le_max_left _ _)) (fun s _ ↦ hβ_pos s) ξ (by grind)).contDiffAt
        (isOpen_Iio.mem_nhds (by grind))).contDiffWithinAt⟩

end Helpers

section NutrientUpperBound

/-- Core proof of the `c`-independent upper bound `η ξ ≤ √(e^D)` on `Iio a` (`p:equilim`). -/
private theorem eta_le_sqrt_exp_Iio_point {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ)
    {ξ : ℝ} (hξ : ξ < a) : η ξ ≤ Real.sqrt (Real.exp D) := by
  by_cases h1 : η ξ ≤ 1
  · exact h1.trans (Real.sqrt_one ▸ Real.sqrt_le_sqrt (Real.one_le_exp hD.le))
  · push Not at h1
    have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
    have hfi := semiWavefront_first_integral_Iio hD hc hsw hβ_pos
    have hβ_C2 := semiWavefront_contDiffOn_two hD hc hsw hβ_pos
    obtain ⟨_, _, _, _, hode, _, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
    have hη_C2 : ContDiffOn ℝ 2 η (Iio a) := (isNutrientODE_iff.mp hode).1
    obtain ⟨M, hM⟩ := eventually_atBot.mp ((hasLeftBC_iff.mp hbc).1 (Iio_mem_nhds zero_lt_one))
    obtain ⟨ξ₀, hξ₀_mem, hη_ξ₀⟩ := intermediate_value_Icc (min_le_right M ξ)
      (hη_C2.continuousOn.mono fun s hs ↦ hs.2.trans_lt hξ) ⟨(hM _ (min_le_left _ _)).le, h1.le⟩
    have hξ₀_lt : ξ₀ < ξ := lt_of_le_of_ne hξ₀_mem.2 fun heq ↦ by linarith [heq ▸ hη_ξ₀]
    have hsub₀ : Icc ξ₀ ξ ⊆ Iio a := fun s hs ↦ hs.2.trans_lt hξ
    have hη_ge_one : ∀ s ∈ Icc ξ₀ ξ, 1 ≤ η s := fun s hs ↦ by
      have hst : StrictMonoOn η (Icc ξ₀ ξ) := strictMonoOn_of_deriv_pos (convex_Icc ξ₀ ξ)
        (hη_C2.continuousOn.mono hsub₀) fun t ht ↦ (hprops.2.2 t (hsub₀ (interior_subset ht))).2.1
      exact (eq_or_lt_of_le hs.1).elim (fun h ↦ h ▸ hη_ξ₀.ge)
        (fun hlt ↦ (hη_ξ₀ ▸ hst ⟨le_rfl, hξ₀_lt.le⟩ hs hlt).le)
    have hLHS_int : IntervalIntegrable (fun s ↦ D * β s * deriv β s) volume ξ₀ ξ :=
      intervalIntegrable_of_continuousOn hξ₀_lt.le
        ((continuousOn_const.mul (hβ_C2.continuousOn.mono hsub₀)).mul
          ((contDiffOn_deriv_of_isOpen isOpen_Iio hβ_C2).continuousOn.mono hsub₀))
    have hLHS : ∫ s in ξ₀..ξ, D * β s * deriv β s = (D / 2) * β ξ ^ 2 - (D / 2) * β ξ₀ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ (D / 2) * β s ^ 2)
        (fun s hs ↦ (((hprops.2.2 s (hsub₀ (by rwa [uIcc_of_le hξ₀_lt.le] at hs))).2.2.2.2.1
          |>.hasDerivAt.pow 2).const_mul (D / 2)).congr_deriv (by ring)) hLHS_int
    have hlog_int : IntervalIntegrable (fun s ↦ deriv η s / η s) volume ξ₀ ξ :=
      intervalIntegrable_of_continuousOn hξ₀_lt.le
        (((contDiffOn_deriv_of_isOpen isOpen_Iio hη_C2).continuousOn.mono hsub₀).div
          (hη_C2.continuousOn.mono hsub₀) fun s hs ↦ (hprops.2.2 s (hsub₀ hs)).1.ne')
    have hlog : ∫ s in ξ₀..ξ, deriv η s / η s = Real.log (η ξ) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (η s))
        (fun s hs ↦ by
          have hs' : s < a := hsub₀ (by rwa [uIcc_of_le hξ₀_lt.le] at hs)
          exact (hasDerivAt_of_contDiffOn isOpen_Iio (by norm_num) hη_C2 hs').log
            (hprops.2.2 s hs').1.ne') hlog_int
      rwa [hη_ξ₀, Real.log_one, sub_zero] at h
    have hterm_int : IntervalIntegrable (fun s ↦ c * ((1 - β s) / η s)) volume ξ₀ ξ :=
      intervalIntegrable_of_continuousOn hξ₀_lt.le
        (continuousOn_const.mul ((continuousOn_const.sub (hβ_C2.continuousOn.mono hsub₀)).div
          (hη_C2.continuousOn.mono hsub₀) fun s hs ↦ (hprops.2.2 s (hsub₀ hs)).1.ne'))
    have hint_eq : (D / 2) * β ξ ^ 2 - (D / 2) * β ξ₀ ^ 2 =
        (∫ s in ξ₀..ξ, c * ((1 - β s) / η s)) - Real.log (η ξ) - c * (ξ - ξ₀) := by
      rw [← hLHS, intervalIntegral.integral_congr
          (g := fun s ↦ c * ((1 - β s) / η s) - deriv η s / η s - c) (fun s hs ↦ by
            have hs' : s < a := hsub₀ (by rwa [uIcc_of_le hξ₀_lt.le] at hs)
            have hfis := hfi s hs'; field_simp [(hprops.2.2 s hs').1.ne']; linarith),
        intervalIntegral.integral_sub (hterm_int.sub hlog_int) intervalIntegrable_const,
        intervalIntegral.integral_sub hterm_int hlog_int, hlog,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm c]
    have hterm_le : ∫ s in ξ₀..ξ, c * ((1 - β s) / η s) ≤ c * (ξ - ξ₀) :=
      (intervalIntegral.integral_mono_on hξ₀_lt.le hterm_int (intervalIntegrable_const (c := c))
        fun s hs ↦ by
          have hp := hprops.2.2 s (hsub₀ hs)
          have hfr : (1 - β s) / η s ≤ 1 := (div_le_one hp.1).mpr (by linarith [hη_ge_one s hs])
          nlinarith).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    have hp₀ := hprops.2.2 ξ₀ (hsub₀ ⟨le_rfl, hξ₀_lt.le⟩)
    have hlog_le : Real.log (η ξ) ≤ D / 2 := by
      have : β ξ₀ ^ 2 ≤ 1 := by nlinarith [hp₀.2.2.1, hp₀.2.2.2.1]
      have : 0 ≤ (D / 2) * β ξ ^ 2 := by positivity
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (hprops.2.2 ξ hξ).1] at hexp
    exact hexp.trans_eq (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring)

/-- Proposition `p:equilim` (`eq-etad`) on `Iio a`: every negative-half-line semi-wavefront
satisfies `η ξ ≤ √(e^D)` on `Iio a` and `η` admits a positive left limit `η_a ≤ √(e^D)` at `a`. -/
theorem semiWavefront_Iio_eta_le_sqrt_exp {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    (∀ ξ < a, η ξ ≤ Real.sqrt (Real.exp D)) ∧
      ∃ η_a : ℝ, 0 < η_a ∧ η_a ≤ Real.sqrt (Real.exp D) ∧ Tendsto η (𝓝[<] a) (𝓝 η_a) := by
  have hle : ∀ ξ < a, η ξ ≤ Real.sqrt (Real.exp D) := fun ξ hξ ↦
    eta_le_sqrt_exp_Iio_point hD hc hsw hβ_pos hξ
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  obtain ⟨_, _, hη_mono, _, _, _, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hbdd : BddAbove (η '' Iio a) :=
    ⟨Real.sqrt (Real.exp D), by rintro _ ⟨ξ, hξ, rfl⟩; exact hle ξ hξ⟩
  have hne_im : (η '' Iio a).Nonempty := ⟨η (a - 1), ⟨a - 1, mem_Iio.mpr (by linarith), rfl⟩⟩
  refine ⟨hle, sSup (η '' Iio a),
    lt_of_lt_of_le (hprops.2.2 (a - 1) (by linarith)).1
      (le_csSup hbdd ⟨a - 1, mem_Iio.mpr (by linarith), rfl⟩),
    csSup_le hne_im (by rintro _ ⟨ξ, hξ, rfl⟩; exact hle ξ hξ),
    tendsto_nhdsLT_csSup_of_monotoneOn hη_mono hbdd⟩

/-- Proposition `p:equilim` (`eq-etad`) on `univ`: every global-domain semi-wavefront with `β > 0`
satisfies `η ξ ≤ √(e^D)` everywhere and admits a positive limit `η_inf ≤ √(e^D)` at `+∞`. -/
theorem semiWavefront_univ_eta_le_sqrt_exp {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c univ η β) (hβ_pos : ∀ ξ : ℝ, 0 < β ξ) :
    (∀ ξ : ℝ, η ξ ≤ Real.sqrt (Real.exp D)) ∧
      ∃ η_inf : ℝ, 0 < η_inf ∧ η_inf ≤ Real.sqrt (Real.exp D) ∧ Tendsto η atTop (𝓝 η_inf) := by
  obtain ⟨a₀, ha₀⟩ := isSemiWavefrontNeg_Iio_of_univ hsw
  have hle : ∀ ξ : ℝ, η ξ ≤ Real.sqrt (Real.exp D) := fun ξ ↦
    (semiWavefront_Iio_eta_le_sqrt_exp hD hc (ha₀ (max a₀ (ξ + 1)) (le_max_left _ _))
      (fun s _ ↦ hβ_pos s)).1 ξ (by grind)
  have hprops := semiWavefront_univ_props hD hc hsw hβ_pos
  obtain ⟨_, _, hη_mono, _, _, _, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hbdd : BddAbove (range η) := ⟨Real.sqrt (Real.exp D), by rintro _ ⟨ξ, rfl⟩; exact hle ξ⟩
  refine ⟨hle, sSup (range η),
    lt_of_lt_of_le (hprops.2.2.1 0).1 (le_csSup hbdd ⟨0, rfl⟩),
    csSup_le (range_nonempty η) (by rintro _ ⟨ξ, rfl⟩; exact hle ξ),
    tendsto_atTop_ciSup (monotoneOn_univ.mp hη_mono) hbdd⟩

/-- Proposition `p:equilim` (`eq-etad`) on `ltThresholdSet τ` for any `τ : ℝ≥0∞`. -/
theorem semiWavefront_eta_le_sqrt_exp {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (τ : ℝ≥0∞)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (ltThresholdSet τ) η β)
    (hβ_pos : ∀ ξ ∈ ltThresholdSet τ, 0 < β ξ) :
    (∀ ξ ∈ ltThresholdSet τ, η ξ ≤ Real.sqrt (Real.exp D)) ∧
      ∃ η_τ : ℝ, 0 < η_τ ∧ η_τ ≤ Real.sqrt (Real.exp D) ∧
        Tendsto η (thresholdLeftFilter τ) (𝓝 η_τ) := by
  rcases eq_or_ne τ ⊤ with rfl | hne
  · rw [ltThresholdSet_top] at hsw hβ_pos ⊢; rw [thresholdLeftFilter_top]
    obtain ⟨h1, h2⟩ := semiWavefront_univ_eta_le_sqrt_exp hD hc hsw (fun ξ ↦ hβ_pos ξ (mem_univ ξ))
    exact ⟨fun ξ _ ↦ h1 ξ, h2⟩
  · lift τ to ℝ≥0 using hne
    rw [ltThresholdSet_coe] at hsw hβ_pos ⊢; rw [thresholdLeftFilter_coe]
    exact semiWavefront_Iio_eta_le_sqrt_exp hD hc hsw hβ_pos

end NutrientUpperBound

section FirstOrderReduction

/-- Internal shorthand for the first-order reduction conclusion on a domain `J` with filter `F`. -/
private abbrev ReductionOn (D c : ℝ) (J : Set ℝ) (F : Filter ℝ) (η β : ℝ → ℝ) : Prop :=
  ∃ ξInv N z : ℝ → ℝ,
    (∀ b ∈ Ioo 0 1, ξInv b ∈ J ∧ β (ξInv b) = b) ∧
    (∀ ξ ∈ J, ξInv (β ξ) = ξ) ∧
    (Tendsto ξInv (𝓝[>] 0) F ∧ Tendsto ξInv (𝓝[<] 1) atBot) ∧
    (∀ b ∈ Ioo 0 1, N b = η (ξInv b) ∧ z b = D * N b * b * deriv β (ξInv b)) ∧
    (∀ b ∈ Ioo 0 1,
      HasDerivAt N (deriv η (ξInv b) / deriv β (ξInv b)) b ∧
        deriv η (ξInv b) / deriv β (ξInv b) < 0) ∧
    (∀ b ∈ Ioo 0 1, z b < 0 ∧ HasDerivAt z (-c - D * N b ^ 2 * b ^ 2 / z b) b) ∧
    (Tendsto N (𝓝[<] 1) (𝓝 0) ∧ Tendsto z (𝓝[<] 1) (𝓝 0)) ∧
    (∃ η_τ : ℝ, 0 < η_τ ∧ Tendsto η F (𝓝 η_τ) ∧ Tendsto N (𝓝[>] 0) (𝓝 η_τ)) ∧
    (z 0 = 0 ∧ z 1 = 0 ∧ StrictAntiOn ξInv (Ioo 0 1) ∧
      ∀ b ∈ Ioo 0 1, HasDerivAt ξInv (deriv β (ξInv b))⁻¹ b)

/-- Unified core for the first-order reduction `(ξInv, N, z)` on a downward-closed open domain `J`
with right-boundary filter `F` (`Iio a` with `𝓝[<] a`, or `univ` with `atTop`). -/
private theorem beta_inv_reduction_core {D c : ℝ} (hD : 0 < D)
    {J : Set ℝ} {F : Filter ℝ} (hJ_open : IsOpen J) (hJ_down : ∀ x ∈ J, ∀ y ≤ x, y ∈ J)
    (hJ_ne : J.Nonempty) (hF_basis : ∀ U ∈ F, ∃ x ∈ J, Ioi x ∩ J ⊆ U)
    {η β : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η J) (hβ_C2 : ContDiffOn ℝ 2 β J)
    (hprops : ∀ ξ ∈ J, 0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧ deriv β ξ < 0)
    (hfi : ∀ ξ ∈ J, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0)
    (hode : ∀ ξ ∈ J, deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ)
    (hη_bot : Tendsto η atBot (𝓝 0)) (hβ_bot : Tendsto β atBot (𝓝 1))
    (hηβ'_bot : Tendsto (fun ξ ↦ η ξ * deriv β ξ) atBot (𝓝 0))
    (hβ_F : Tendsto β F (𝓝 0))
    (hη_F : ∃ η_τ : ℝ, 0 < η_τ ∧ Tendsto η F (𝓝 η_τ)) :
    ReductionOn D c J F η β := by
  classical
  have hJ_conv : Convex ℝ J := convex_iff_ordConnected.mpr ⟨fun _ _ y hy z hz ↦ hJ_down y hy z hz.2⟩
  have hβ_anti : StrictAntiOn β J :=
    strictAntiOn_of_deriv_neg hJ_conv hβ_C2.continuousOn fun s hs ↦
      (hprops s (interior_subset hs)).2.2.2.2
  have hsurj : ∀ b ∈ Ioo 0 1, ∃ ξ ∈ J, β ξ = b := fun b hb ↦ by
    obtain ⟨x₀, hx₀⟩ := hJ_ne; obtain ⟨M, hM⟩ := eventually_atBot.mp (hβ_bot (Ioi_mem_nhds hb.2))
    obtain ⟨x₂, hx₂_J, hx₂_sub⟩ := hF_basis _ (hβ_F (Iio_mem_nhds hb.1))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hJ_open x₂ hx₂_J
    have hξ₂_J : x₂ + δ / 2 ∈ J := hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hsub : Icc (min (min x₀ M) (x₂ + δ / 2)) (x₂ + δ / 2) ⊆ J :=
      fun s hs ↦ hJ_down _ hξ₂_J s hs.2
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' (min_le_right _ _)
      (hβ_C2.continuousOn.mono hsub) ⟨(hx₂_sub ⟨mem_Ioi.mpr (by linarith), hξ₂_J⟩).le,
        (hM _ ((min_le_left _ _).trans (min_le_right _ _))).le⟩
    exact ⟨ξ, hsub hξ_mem, hξ_eq⟩
  let ξInv : ℝ → ℝ := fun b ↦ if h : ∃ ξ ∈ J, β ξ = b then Classical.choose h else 0
  have hξInv_spec : ∀ b ∈ Ioo 0 1, ξInv b ∈ J ∧ β (ξInv b) = b := fun b hb ↦ by
    have hex := hsurj b hb; simpa [ξInv, hex] using Classical.choose_spec hex
  have hξInv_left : ∀ ξ ∈ J, ξInv (β ξ) = ξ := fun ξ hξ ↦
    let hsp := hξInv_spec (β ξ) ⟨(hprops ξ hξ).2.2.1, (hprops ξ hξ).2.2.2.1⟩
    hβ_anti.injOn hsp.1 hξ hsp.2
  have hξInv_anti : StrictAntiOn ξInv (Ioo 0 1) := fun b₁ hb₁ b₂ hb₂ hlt ↦ by
    have h1 := hξInv_spec b₁ hb₁; have h2 := hξInv_spec b₂ hb₂; by_contra! hle
    exact (eq_or_lt_of_le hle).elim (fun heq ↦ by linarith [h1.2.symm.trans (heq ▸ h2.2)])
      (fun hgt ↦ by linarith [h1.2 ▸ h2.2 ▸ hβ_anti h1.1 h2.1 hgt])
  have hξInv_0 : Tendsto ξInv (𝓝[>] 0) F := fun U hU ↦ by
    obtain ⟨x, hx_J, hx_sub⟩ := hF_basis U hU
    have hbx : β x ∈ Ioo 0 1 := ⟨(hprops x hx_J).2.2.1, (hprops x hx_J).2.2.2.1⟩
    rw [Filter.mem_map]; filter_upwards [Ioo_mem_nhdsGT hbx.1] with b hb
    have hbm : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans hbx.2⟩
    exact hx_sub ⟨hξInv_left x hx_J ▸ hξInv_anti hbm hbx hb.2, (hξInv_spec b hbm).1⟩
  have hξInv_1 : Tendsto ξInv (𝓝[<] 1) atBot := tendsto_atBot.mpr fun M ↦ by
    obtain ⟨x₀, hx₀⟩ := hJ_ne
    have hx_J : min x₀ M ∈ J := hJ_down x₀ hx₀ _ (min_le_left _ _)
    have hbx : β (min x₀ M) ∈ Ioo 0 1 := ⟨(hprops _ hx_J).2.2.1, (hprops _ hx_J).2.2.2.1⟩
    filter_upwards [Ioo_mem_nhdsLT hbx.2] with b hb
    have hbm : b ∈ Ioo 0 1 := ⟨hbx.1.trans hb.1, hb.2⟩
    exact (hξInv_left _ hx_J ▸ hξInv_anti hbx hbm hb.1).le.trans (min_le_right _ _)
  have hξInv_cont : ∀ b ∈ Ioo 0 1, ContinuousAt ξInv b := fun b hb ↦ by
    have hsp := hξInv_spec b hb; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hJ_open (ξInv b) hsp.1
    set δ := min (r / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hε)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hplus : ξInv b + δ ∈ J := hr_ball (by
      rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos])
    have hminus : ξInv b - δ ∈ J := hr_ball (by
      rwa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])
    have hb₁ : β (ξInv b + δ) < b := (hβ_anti hsp.1 hplus (by linarith)).trans_eq hsp.2
    have hb₂ : b < β (ξInv b - δ) := hsp.2.symm.trans_lt (hβ_anti hminus hsp.1 (by linarith))
    refine ⟨min (b - β (ξInv b + δ)) (β (ξInv b - δ) - b),
      lt_min (sub_pos.mpr hb₁) (sub_pos.mpr hb₂), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy ⊢
    have hgt : β (ξInv b + δ) < y := by
      linarith [min_le_left (b - β (ξInv b + δ)) (β (ξInv b - δ) - b)]
    have hlt : y < β (ξInv b - δ) := by
      linarith [min_le_right (b - β (ξInv b + δ)) (β (ξInv b - δ) - b)]
    have hym : y ∈ Ioo 0 1 :=
      ⟨(hprops _ hplus).2.2.1.trans hgt, hlt.trans (hprops _ hminus).2.2.2.1⟩
    have hlo : ξInv b - δ < ξInv y := hξInv_left _ hminus ▸
      hξInv_anti hym ⟨(hprops _ hminus).2.2.1, (hprops _ hminus).2.2.2.1⟩ hlt
    have hhi : ξInv y < ξInv b + δ := hξInv_left _ hplus ▸
      hξInv_anti ⟨(hprops _ hplus).2.2.1, (hprops _ hplus).2.2.2.1⟩ hym hgt
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    constructor <;> linarith
  have hξInv_deriv : ∀ b ∈ Ioo 0 1, HasDerivAt ξInv (deriv β (ξInv b))⁻¹ b := fun b hb ↦
    HasDerivAt.of_local_left_inverse (hξInv_cont b hb)
      (hasDerivAt_of_contDiffOn hJ_open (by norm_num) hβ_C2 (hξInv_spec b hb).1)
      (hprops _ (hξInv_spec b hb).1).2.2.2.2.ne
      (by filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy; exact (hξInv_spec y hy).2)
  let N : ℝ → ℝ := fun b ↦ η (ξInv b)
  let z : ℝ → ℝ := fun b ↦ if b ∈ Ioo 0 1 then D * N b * b * deriv β (ξInv b) else 0
  have hz_on : ∀ b ∈ Ioo 0 1, z b = D * N b * b * deriv β (ξInv b) :=
    fun b hb ↦ by simp [z, hb.1, hb.2]
  have hN_deriv : ∀ b ∈ Ioo 0 1,
      HasDerivAt N (deriv η (ξInv b) / deriv β (ξInv b)) b ∧
        deriv η (ξInv b) / deriv β (ξInv b) < 0 := fun b hb ↦ by
    have hsp := hξInv_spec b hb
    exact ⟨by simpa [N, Function.comp_def, div_eq_mul_inv] using
        (hasDerivAt_of_contDiffOn hJ_open (by norm_num) hη_C2 hsp.1).comp b (hξInv_deriv b hb),
      div_neg_of_pos_of_neg (hprops _ hsp.1).2.1 (hprops _ hsp.1).2.2.2.2⟩
  have hz_neg_deriv : ∀ b ∈ Ioo 0 1, z b < 0 ∧ HasDerivAt z (-c - D * N b ^ 2 * b ^ 2 / z b) b :=
    fun b hb ↦ by
      have hsp := hξInv_spec b hb; have hp := hprops (ξInv b) hsp.1
      refine ⟨hz_on b hb ▸ mul_neg_of_pos_of_neg (mul_pos (mul_pos hD hp.1) hb.1) hp.2.2.2.2, ?_⟩
      have hcongr : z =ᶠ[𝓝 b] fun y ↦ c * (1 - y) - deriv η (ξInv y) - c * η (ξInv y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy
        have hsy := hξInv_spec y hy; have hfiy := hfi (ξInv y) hsy.1; rw [hsy.2] at hfiy
        have hzy := hz_on y hy; dsimp [N] at hzy; linarith
      have hd_rhs := (((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).const_mul c).sub
        ((hasDerivAt_of_contDiffOn hJ_open one_ne_zero (contDiffOn_deriv_of_isOpen hJ_open hη_C2)
          hsp.1).comp b (hξInv_deriv b hb)) |>.sub
        (((hasDerivAt_of_contDiffOn hJ_open (by norm_num) hη_C2 hsp.1).comp b
          (hξInv_deriv b hb)).const_mul c)
      refine (hd_rhs.congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hode_b := hode (ξInv b) hsp.1; rw [hsp.2] at hode_b; rw [hz_on b hb]; dsimp [N]
      field_simp [hD.ne', hp.1.ne', hb.1.ne', hp.2.2.2.2.ne]; linear_combination -hode_b
  have hz_1 : Tendsto z (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ ↦ D * b) (𝓝[<] 1) (𝓝 D) := by
      simpa [mul_one] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))).const_mul D
    have hprod : Tendsto (fun b ↦ D * b * (η (ξInv b) * deriv β (ξInv b))) (𝓝[<] 1) (𝓝 0) := by
      simpa [mul_zero] using h1.mul (hηβ'_bot.comp hξInv_1)
    exact hprod.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb; rw [hz_on b hb]; dsimp [N]; ring)
  obtain ⟨η_τ, hη_τ_pos, hη_τ_lim⟩ := hη_F
  refine ⟨ξInv, N, z, hξInv_spec, hξInv_left, ⟨hξInv_0, hξInv_1⟩,
    fun b hb ↦ ⟨rfl, hz_on b hb⟩, hN_deriv, hz_neg_deriv, ⟨hη_bot.comp hξInv_1, hz_1⟩,
    ⟨η_τ, hη_τ_pos, hη_τ_lim, hη_τ_lim.comp hξInv_0⟩,
    by simp [z], by simp [z], hξInv_anti, hξInv_deriv⟩

/-- First-order reduction on `Iio a` for any `a : ℝ` (`e:Nfun`, `e:z`, `e:zsist`). -/
private theorem beta_inv_reduction_Iio {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ)
    (hβ_lim : Tendsto β (𝓝[<] a) (𝓝 0)) : ReductionOn D c (Iio a) (𝓝[<] a) η β := by
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  have hη_lim := (semiWavefront_Iio_eta_le_sqrt_exp hD hc hsw hβ_pos).2
  obtain ⟨_, _, _, _, hode, _, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  exact beta_inv_reduction_core hD isOpen_Iio (fun _ hx _ hy ↦ hy.trans_lt hx)
    ⟨a - 1, mem_Iio.mpr (by linarith)⟩
    (fun U hU ↦ let ⟨x, hx, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU; ⟨x, hx, hsub⟩)
    (isNutrientODE_iff.mp hode).1 (semiWavefront_contDiffOn_two hD hc hsw hβ_pos)
    (fun ξ hξ ↦ let p := hprops.2.2 ξ hξ; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2⟩)
    (semiWavefront_first_integral_Iio hD hc hsw hβ_pos) (fun _ hξ ↦ isNutrientODE_Iio_eq hode hξ)
    (hasLeftBC_iff.mp hbc).1 (hasLeftBC_iff.mp hbc).2 hprops.2.1 hβ_lim
    (let ⟨η_a, hpos, _, hlim⟩ := hη_lim; ⟨η_a, hpos, hlim⟩)

/-- First-order reduction (`e:Nfun`, `e:z`, `e:zsist`) for a negative-half-line semi-wavefront on
`ltThresholdSet τ` with `β(τ⁻) = 0`. -/
theorem beta_inv_reduction {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {τ : ℝ≥0∞}
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (ltThresholdSet τ) η β)
    (hβ_pos : ∀ ξ ∈ ltThresholdSet τ, 0 < β ξ)
    (hβ_lim : Tendsto β (thresholdLeftFilter τ) (𝓝 0)) :
    ∃ ξInv N z : ℝ → ℝ,
      (∀ b ∈ Ioo 0 1, ξInv b ∈ ltThresholdSet τ ∧ β (ξInv b) = b) ∧
      (∀ ξ ∈ ltThresholdSet τ, ξInv (β ξ) = ξ) ∧
      (Tendsto ξInv (𝓝[>] 0) (thresholdLeftFilter τ) ∧ Tendsto ξInv (𝓝[<] 1) atBot) ∧
      (∀ b ∈ Ioo 0 1, N b = η (ξInv b) ∧ z b = D * N b * b * deriv β (ξInv b)) ∧
      (∀ b ∈ Ioo 0 1,
        HasDerivAt N (deriv η (ξInv b) / deriv β (ξInv b)) b ∧
          deriv η (ξInv b) / deriv β (ξInv b) < 0) ∧
      (∀ b ∈ Ioo 0 1, z b < 0 ∧ HasDerivAt z (-c - D * N b ^ 2 * b ^ 2 / z b) b) ∧
      (Tendsto N (𝓝[<] 1) (𝓝 0) ∧ Tendsto z (𝓝[<] 1) (𝓝 0)) ∧
      (∃ η_τ : ℝ, 0 < η_τ ∧ Tendsto η (thresholdLeftFilter τ) (𝓝 η_τ) ∧
        Tendsto N (𝓝[>] 0) (𝓝 η_τ)) := by
  rcases eq_or_ne τ ⊤ with rfl | hne
  · rw [ltThresholdSet_top] at hsw hβ_pos ⊢; rw [thresholdLeftFilter_top] at hβ_lim ⊢
    have hprops := semiWavefront_univ_props hD hc hsw (fun ξ ↦ hβ_pos ξ (mem_univ ξ))
    have hη_lim := (semiWavefront_univ_eta_le_sqrt_exp hD hc hsw (fun ξ ↦ hβ_pos ξ (mem_univ ξ))).2
    obtain ⟨_, _, _, _, hode, _, hbc⟩ := isSemiWavefrontNeg_iff.mp hsw
    obtain ⟨hη_C2, hode_eq⟩ := isNutrientODE_iff.mp hode
    obtain ⟨ξInv, N, z, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
      beta_inv_reduction_core hD isOpen_univ (fun _ _ _ _ ↦ mem_univ _) ⟨0, mem_univ 0⟩
        (fun U hU ↦ let ⟨M, hM⟩ := mem_atTop_sets.mp hU; ⟨M, mem_univ M, fun s hs ↦ hM s hs.1.le⟩)
        hη_C2 hprops.2.2.2.2.contDiffOn
        (fun ξ _ ↦ let p := hprops.2.2.1 ξ; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2⟩)
        (fun ξ _ ↦ hprops.2.2.2.1 ξ)
        (fun ξ _ ↦ by
          have h1 := hode_eq ξ (mem_univ ξ); simp only [derivWithin_univ] at h1; linarith)
        (hasLeftBC_iff.mp hbc).1 (hasLeftBC_iff.mp hbc).2 hprops.2.1 hβ_lim
        (let ⟨η_τ, hpos, _, hlim⟩ := hη_lim; ⟨η_τ, hpos, hlim⟩)
    exact ⟨ξInv, N, z, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · lift τ to ℝ≥0 using hne
    rw [ltThresholdSet_coe] at hsw hβ_pos ⊢; rw [thresholdLeftFilter_coe] at hβ_lim ⊢
    obtain ⟨ξInv, N, z, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
      beta_inv_reduction_Iio hD hc hsw hβ_pos hβ_lim
    exact ⟨ξInv, N, z, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Restricting a global wavefront with `0 < β 0` to `ltThresholdSet (waveThreshold β)` yields a
negative-half-line semi-wavefront with `β(τ⁻) = 0`. -/
private theorem isSemiWavefrontNeg_ltThreshold_of_wavefront {D c : ℝ} (hD : 0 < D)
    {η β : ℝ → ℝ} (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    IsSemiWavefrontNeg D c (ltThresholdSet (waveThreshold β)) η β ∧
      (∀ ξ ∈ ltThresholdSet (waveThreshold β), 0 < β ξ) ∧
      Tendsto β (thresholdLeftFilter (waveThreshold β)) (𝓝 0) := by
  have hl1 := lemma1_wavefront hD hw hβ0
  obtain ⟨_, _, _, hβ_anti, _, hweak, hlbc, hrbc⟩ := isWavefront_iff.mp hw
  have hβ_cont : Continuous β := continuousOn_univ.mp (isBacteriaWeak_iff.mp hweak).1
  rcases eq_or_ne (waveThreshold β) ⊤ with htop | hne
  · rw [htop, ltThresholdSet_top, thresholdLeftFilter_top]
    exact ⟨hw.isSemiWavefrontNeg_univ,
      fun ξ _ ↦ (hl1.2.2.2.2.2 ξ (by simp [htop])).2.2.1, (hasRightBC_iff.mp hrbc).2⟩
  · lift (waveThreshold β) to ℝ≥0 using hne with t ht
    rw [ltThresholdSet_coe, thresholdLeftFilter_coe]
    have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (ht ▸ hl1.1))
    have hβ_nn : ∀ ξ, 0 ≤ β ξ := fun ξ ↦
      le_of_tendsto (hasRightBC_iff.mp hrbc).2 (eventually_atTop.mpr ⟨ξ, fun _ hs ↦ hβ_anti hs⟩)
    have hβt : β t = 0 :=
      apply_waveThreshold_eq_zero ht.symm hβ_cont.continuousAt hβ0 hβ_cont.continuousAt (hβ_nn t)
    obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp
      ((hasLeftBC_iff.mp hlbc).1 (Iio_mem_nhds (hl1.2.2.2.2.1 0).2.2.1))
    obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp ((hasLeftBC_iff.mp hlbc).2
      (Ioi_mem_nhds (hl1.2.2.2.2.2 0 (by rw [ltThresholdSet_coe]; exact ht_pos)).2.2.2))
    exact ⟨isSemiWavefrontNeg_Iio_of_univ_of_nc hw.isSemiWavefrontNeg_univ
      (nonConstantOn_iff.mpr ⟨min M₁ 0, by grind, 0, ht_pos, (hM₁ _ (min_le_left _ _)).ne⟩)
      (nonConstantOn_iff.mpr ⟨min M₂ 0, by grind, 0, ht_pos, (hM₂ _ (min_le_left _ _)).ne'⟩),
      fun ξ hξ ↦ (hl1.2.2.2.2.2 ξ (by rw [ltThresholdSet_coe]; exact hξ)).2.2.1,
      hβt ▸ hβ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Complete first-order singular BVP reduction (`e:Nfun`, `e:z`, `e:zsist`) for a global wavefront
with `0 < β 0`, including `z(0⁺) = 0` and `ContinuousOn z (Icc 0 1)`. -/
theorem wavefront_first_order_reduction {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    let τ := waveThreshold β
    ∃ ξInv N z : ℝ → ℝ,
      (∀ b ∈ Ioo 0 1, ξInv b ∈ ltThresholdSet τ ∧ β (ξInv b) = b) ∧
      (∀ ξ ∈ ltThresholdSet τ, ξInv (β ξ) = ξ) ∧
      (Tendsto ξInv (𝓝[>] 0) (thresholdLeftFilter τ) ∧ Tendsto ξInv (𝓝[<] 1) atBot) ∧
      (∀ b ∈ Ioo 0 1, N b = η (ξInv b) ∧ z b = D * N b * b * deriv β (ξInv b)) ∧
      (∀ b ∈ Ioo 0 1,
        HasDerivAt N (deriv η (ξInv b) / deriv β (ξInv b)) b ∧
          deriv η (ξInv b) / deriv β (ξInv b) < 0) ∧
      (∀ b ∈ Ioo 0 1, z b < 0 ∧ HasDerivAt z (-c - D * N b ^ 2 * b ^ 2 / z b) b) ∧
      (Tendsto N (𝓝[<] 1) (𝓝 0) ∧ Tendsto z (𝓝[<] 1) (𝓝 0) ∧ Tendsto z (𝓝[>] 0) (𝓝 0)) ∧
      (z 0 = 0 ∧ z 1 = 0 ∧ ContinuousOn z (Icc 0 1)) ∧
      (∃ η_τ : ℝ, 0 < η_τ ∧ Tendsto η (thresholdLeftFilter τ) (𝓝 η_τ) ∧
        Tendsto N (𝓝[>] 0) (𝓝 η_τ) ∧
        (∀ t : ℝ≥0, τ = (t : ℝ≥0∞) → η_τ = η t) ∧ (τ = ⊤ → η_τ = 1)) := by
  intro τ; have hc := wavefront_speed_pos hw; have hl1 := lemma1_wavefront hD hw hβ0
  obtain ⟨hsw, hβ_pos, hβ_lim⟩ := isSemiWavefrontNeg_ltThreshold_of_wavefront hD hw hβ0
  obtain ⟨ξInv, N, z₀, h1, h2, h3, h4, h5, h6, h7, ⟨η_τ, hη_τ_pos, hη_τ_lim, hN_0⟩⟩ :=
    beta_inv_reduction hD hc hsw hβ_pos hβ_lim
  let z : ℝ → ℝ := fun b ↦ if b ∈ Ioo 0 1 then z₀ b else 0
  have hz_eq : ∀ b ∈ Ioo 0 1, z b = z₀ b := fun b hb ↦ by simp [z, hb.1, hb.2]
  have hz_congr : ∀ b ∈ Ioo 0 1, z =ᶠ[𝓝 b] z₀ := fun b hb ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy; exact hz_eq y hy
  have hz_1 : Tendsto z (𝓝[<] 1) (𝓝 0) :=
    h7.2.congr' (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb; exact (hz_eq b hb).symm)
  have hz_0 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    have hprod : Tendsto (fun b ↦ D * N b * (β (ξInv b) * deriv β (ξInv b))) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (hN_0.const_mul D).mul (hl1.2.2.1.2.comp h3.1)
    exact hprod.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
      rw [hz_eq b hb, (h4 b hb).2, (h1 b hb).2]; ring)
  have hz0_eq : z 0 = 0 := by simp [z]
  have hz1_eq : z 1 = 0 := by simp [z]
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    continuousOn_Icc_zero_one (hz0_eq.symm ▸ hz_0) (hz1_eq.symm ▸ hz_1)
      fun b hb ↦ ((h6 b hb).2.congr_of_eventuallyEq (hz_congr b hb)).continuousAt
  obtain ⟨_, _, _, _, hode, _, _, hrbc⟩ := isWavefront_iff.mp hw
  have hη_cont : Continuous η := (contDiffOn_univ.mp (isNutrientODE_iff.mp hode).1).continuous
  refine ⟨ξInv, N, z, h1, h2, h3, fun b hb ↦ ⟨(h4 b hb).1, by rw [hz_eq b hb]; exact (h4 b hb).2⟩,
    h5, fun b hb ↦ ⟨by rw [hz_eq b hb]; exact (h6 b hb).1,
      by rw [hz_eq b hb]; exact (h6 b hb).2.congr_of_eventuallyEq (hz_congr b hb)⟩,
    ⟨h7.1, hz_1, hz_0⟩, ⟨hz0_eq, hz1_eq, hz_cont⟩, ⟨η_τ, hη_τ_pos, hη_τ_lim, hN_0,
      fun t ht ↦ tendsto_nhds_unique (by have h := hη_τ_lim; rwa [show waveThreshold β = (t : ℝ≥0∞)
          from ht, thresholdLeftFilter_coe] at h)
        (hη_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
      fun htop ↦ tendsto_nhds_unique (by have h := hη_τ_lim; rwa [show waveThreshold β = ⊤ from
          htop, thresholdLeftFilter_top] at h) (hasRightBC_iff.mp hrbc).1⟩⟩

end FirstOrderReduction

section OriginSlopeAndNonSharpness

/-- Private helper: given the first-order reduction `(ξInv, N, z)` on `(J, F)` with `z(0⁺) = 0`,
`z(0) = 0`, and `N(0⁺) = η_τ > 0`, deduce `β'(ξ) → 0` or `β'(ξ) → -c / (D * η_τ)` along `F`. -/
private theorem deriv_beta_dichotomy_of_reduction {D c η_τ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hη_τ : 0 < η_τ) {J : Set ℝ} {F : Filter ℝ} {β ξInv N z : ℝ → ℝ}
    (h2 : ∀ ξ ∈ J, ξInv (β ξ) = ξ) (hJ_F : ∀ᶠ ξ in F, ξ ∈ J) (hβ_F : Tendsto β F (𝓝[>] 0))
    (h4 : ∀ b ∈ Ioo 0 1, z b = D * N b * b * deriv β (ξInv b))
    (h6 : ∀ b ∈ Ioo 0 1, z b < 0 ∧ HasDerivAt z (-c - D * N b ^ 2 * b ^ 2 / z b) b)
    (hz_0 : Tendsto z (𝓝[>] 0) (𝓝 0)) (hz0_eq : z 0 = 0) (hN_0 : Tendsto N (𝓝[>] 0) (𝓝 η_τ)) :
    Tendsto (deriv β) F (𝓝 0) ∨ Tendsto (deriv β) F (𝓝 (-c / (D * η_τ))) := by
  have hh_lim : Tendsto (fun b ↦ (D * N b ^ 2 * b ^ 2) / b ^ 2) (𝓝[>] 0) (𝓝 (D * η_τ ^ 2)) :=
    ((hN_0.pow 2).const_mul D).congr' (by
      filter_upwards [self_mem_nhdsWithin] with b hb; field_simp [(mem_Ioi.mp hb).ne'])
  have hdich := tendsto_div_self_zero_or_neg_of_ode hc zero_lt_one (mul_pos hD (sq_pos_of_pos hη_τ))
    (continuousOn_Ico_zero_one (hz0_eq.symm ▸ hz_0) fun b hb ↦ (h6 b hb).2.continuousAt)
    hz0_eq (fun b hb ↦ (h6 b hb).1) (fun b hb ↦ (h6 b hb).2) hh_lim
  have hcomp_eq : ∀ L : ℝ, Tendsto (fun b ↦ z b / b) (𝓝[>] 0) (𝓝 L) →
      Tendsto (deriv β) F (𝓝 (L / (D * η_τ))) := fun L hL ↦
    ((hL.div (hN_0.const_mul D) (mul_pos hD hη_τ).ne').comp hβ_F).congr' (by
      filter_upwards [hJ_F, hβ_F (Ioo_mem_nhdsGT zero_lt_one)] with ξ hξ hβξ
      change (z (β ξ) / β ξ) / (D * N (β ξ)) = deriv β ξ
      rw [h4 (β ξ) hβξ, h2 ξ hξ]
      have hN_ne : N (β ξ) ≠ 0 := fun h0 ↦ by
        have hz_lt := (h6 (β ξ) hβξ).1; rw [h4 (β ξ) hβξ, h0] at hz_lt; simp at hz_lt
      field_simp [hD.ne', hN_ne, hβξ.1.ne'])
  exact hdich.elim (fun h0 ↦ Or.inl (by simpa [zero_div] using hcomp_eq 0 h0))
    (fun hneg ↦ Or.inr (hcomp_eq (-c) hneg))

/-- Lemma `l:beta'intau`: for any global wavefront with `0 < β 0`, `β'(τ⁻)` exists and equals
either `0` or `-c / (D * η_τ)`. -/
theorem wavefront_deriv_beta_at_threshold {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) :
    let τ := waveThreshold β
    ∃ η_τ : ℝ, 0 < η_τ ∧ Tendsto η (thresholdLeftFilter τ) (𝓝 η_τ) ∧
      (∀ t : ℝ≥0, τ = (t : ℝ≥0∞) → η_τ = η t) ∧ (τ = ⊤ → η_τ = 1) ∧
      (Tendsto (deriv β) (thresholdLeftFilter τ) (𝓝 0) ∨
        Tendsto (deriv β) (thresholdLeftFilter τ) (𝓝 (-c / (D * η_τ)))) := by
  intro τ; have hc := wavefront_speed_pos hw
  obtain ⟨_, hβ_pos, hβ_lim⟩ := isSemiWavefrontNeg_ltThreshold_of_wavefront hD hw hβ0
  obtain ⟨ξInv, N, z, _, h2, _, h4, _, h6, ⟨_, _, hz_0⟩, ⟨hz0, _, _⟩,
    ⟨η_τ, hη_τ_pos, hη_τ_lim, hN_0, hη_coe, hη_top⟩⟩ :=
    wavefront_first_order_reduction hD hw hβ0
  have hJ_F : ∀ᶠ ξ in thresholdLeftFilter τ, ξ ∈ ltThresholdSet τ := by
    change ∀ᶠ ξ in thresholdLeftFilter (waveThreshold β), ξ ∈ ltThresholdSet (waveThreshold β)
    rcases eq_or_ne (waveThreshold β) ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, waveThreshold β = (t : ℝ≥0∞) :=
        ⟨(waveThreshold β).toNNReal, (ENNReal.coe_toNNReal hne).symm⟩
      rw [ht, thresholdLeftFilter_coe, ltThresholdSet_coe]; exact self_mem_nhdsWithin
  exact ⟨η_τ, hη_τ_pos, hη_τ_lim, hη_coe, hη_top,
    deriv_beta_dichotomy_of_reduction hD hc hη_τ_pos h2 hJ_F
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_lim
        (by filter_upwards [hJ_F] with ξ hξ; exact hβ_pos ξ hξ))
      (fun b hb ↦ (h4 b hb).2) h6 hz_0 hz0 hN_0⟩

/-- Remark `rem-yy`: a global wavefront can never be sharp at `l = 1` (since `β ξ < 1` for all
`ξ ∈ ℝ`). -/
theorem wavefront_not_sharp_one {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) : ¬ IsSharpWavefront D c 1 η β := by
  intro hsharp
  obtain ⟨_, _, ξ₁, hβξ₁, _, _, _, _⟩ := isSharpWavefront_iff.mp hsharp
  have hl1 := lemma1_wavefront hD (hw.shift ξ₁) (by simp [hβξ₁])
  have hlt1 := (hl1.2.2.2.2.2 0 (Iic_zero_subset_ltThresholdSet hl1.1 (mem_Iic.mpr le_rfl))).2.2.2
  simp only [zero_add, hβξ₁] at hlt1; exact lt_irrefl 1 hlt1

end OriginSlopeAndNonSharpness

section ThresholdRegularity

/-- Proposition `p:tau (i)`: every negative-half-line semi-wavefront on `univ` with `β > 0`
everywhere is a classical global wavefront. -/
theorem semiWavefront_univ_isClassicalWavefront {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c univ η β) (hβ_pos : ∀ ξ : ℝ, 0 < β ξ) :
    IsClassicalWavefront D c η β := by
  have hprops := semiWavefront_univ_props hD hc hsw hβ_pos
  obtain ⟨hη_le, η_inf, _, _, hη_top⟩ := semiWavefront_univ_eta_le_sqrt_exp hD hc hsw hβ_pos
  obtain ⟨hη_nc, hβ_nc, hη_mono', hβ_anti', hode, hweak, hlbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hη_mono : Monotone η := monotoneOn_univ.mp hη_mono'
  have hβ_anti : Antitone β := antitoneOn_univ.mp hβ_anti'
  have hη_C2 : ContDiff ℝ 2 η := contDiffOn_univ.mp (isNutrientODE_iff.mp hode).1
  have hdη_C1 : ContDiff ℝ 1 (deriv η) := ContDiff.deriv' hη_C2
  have hβ_C2 : ContDiff ℝ 2 β := hprops.2.2.2.2
  have hode_eq : ∀ ξ : ℝ, deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ := fun ξ ↦ by
    have h1 := (isNutrientODE_iff.mp hode).2 ξ (mem_univ ξ); simp only [derivWithin_univ] at h1
    linarith
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (c * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont_prod : Continuous (fun s : ℝ ↦ η s * β s * Real.exp (c * s)) :=
    (hη_C2.continuous.mul hβ_C2.continuous).mul hcont_exp
  have hexp_int : ∀ a b : ℝ,
      ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := fun a b ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (c * s) / c)
      (fun s _ ↦ ((hasDerivAt_exp_mul c s).div_const c).congr_deriv (by field_simp [hc.ne']))
      (hcont_exp.intervalIntegrable a b)
    linarith [sub_div (Real.exp (c * b)) (Real.exp (c * a)) c]
  have hftc_dη : ∀ a b : ℝ,
      deriv η b * Real.exp (c * b) - deriv η a * Real.exp (c * a) =
        ∫ s in a..b, η s * β s * Real.exp (c * s) := fun a b ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ deriv η s * Real.exp (c * s)) (fun s _ ↦
        (((hdη_C1.differentiable one_ne_zero).differentiableAt (x := s)).hasDerivAt.mul
          (hasDerivAt_exp_mul c s)).congr_deriv
          (by linear_combination Real.exp (c * s) * hode_eq s))
      (hcont_prod.intervalIntegrable a b)).symm
  have hβ_bdd : BddBelow (range β) := ⟨0, by rintro _ ⟨ξ, rfl⟩; exact (hβ_pos ξ).le⟩
  set l : ℝ := sInf (range β)
  have hβ_top : Tendsto β atTop (𝓝 l) := tendsto_atTop_ciInf hβ_anti hβ_bdd
  have hl_nn : 0 ≤ l := le_csInf (range_nonempty β) (by rintro _ ⟨ξ, rfl⟩; exact (hβ_pos ξ).le)
  have hl_zero : l = 0 := by
    by_contra hne
    have hl_pos : 0 < l := lt_of_le_of_ne hl_nn (Ne.symm hne)
    have hη0_pos : 0 < η 0 := (hprops.2.2.1 0).1
    have hlower : ∀ ξ ≥ 0, (η 0 * l / c) * (1 - Real.exp (-(c * ξ))) ≤ deriv η ξ := fun ξ hξ ↦ by
      have hce : ∫ s in (0 : ℝ)..ξ, (η 0 * l) * Real.exp (c * s) =
          (η 0 * l / c) * (Real.exp (c * ξ) - 1) := by
        rw [intervalIntegral.integral_const_mul, hexp_int 0 ξ]; simp; ring
      have hint_ge : (η 0 * l / c) * (Real.exp (c * ξ) - 1) ≤
          ∫ s in (0 : ℝ)..ξ, η s * β s * Real.exp (c * s) := hce ▸
        intervalIntegral.integral_mono_on hξ
          ((continuous_const.mul hcont_exp).intervalIntegrable 0 ξ)
          (hcont_prod.intervalIntegrable 0 ξ) fun s hs ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul (hη_mono hs.1) (csInf_le hβ_bdd ⟨s, rfl⟩) hl_nn (hprops.2.2.1 s).1.le)
            (Real.exp_pos _).le
      have hprod : (η 0 * l / c) * (Real.exp (c * ξ) - 1) ≤ deriv η ξ * Real.exp (c * ξ) := by
        have : 0 < deriv η 0 * Real.exp (c * 0) := by simpa using (hprops.2.2.1 0).2.1
        linarith [hftc_dη 0 ξ]
      rw [← mul_le_mul_iff_left₀ (Real.exp_pos (c * ξ))]
      exact (show (η 0 * l / c) * (1 - Real.exp (-(c * ξ))) * Real.exp (c * ξ) =
          (η 0 * l / c) * (Real.exp (c * ξ) - 1) by
        rw [mul_assoc, sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]).trans_le
        hprod
    set M : ℝ := max 1 (Real.log 2 / c)
    set δ : ℝ := η 0 * l / (2 * c); have hδ_pos : 0 < δ := by positivity
    set X : ℝ := M + (Real.sqrt (Real.exp D) + 1) / δ
    have hMX : M < X := by
      linarith [div_pos (by positivity : 0 < Real.sqrt (Real.exp D) + 1) hδ_pos]
    obtain ⟨ξm, hξm, hmvt⟩ := exists_deriv_eq_slope η hMX hη_C2.continuous.continuousOn
      (hη_C2.differentiable (by norm_num)).differentiableOn
    have hM_ge : δ ≤ deriv η ξm := by
      have hcξ : Real.log 2 ≤ c * ξm :=
        (div_le_iff₀ hc).mp ((le_max_right _ _).trans hξm.1.le) |> fun h ↦ by linarith
      have hexp_le : Real.exp (-(c * ξm)) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← inv_eq_one_div, inv_le_inv₀ (Real.exp_pos _) two_pos]
        simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hcξ
      have hpos : 0 < η 0 * l / c := by positivity
      have hlow := hlower ξm (le_trans (by positivity : (0 : ℝ) ≤ 1)
        ((le_max_left _ _).trans hξm.1.le))
      have hhalf : δ = (η 0 * l / c) * (1 / 2) := by dsimp [δ]; ring
      nlinarith
    have hslope := (le_div_iff₀ (sub_pos.mpr hMX)).mp (hmvt ▸ hM_ge)
    have hmul : δ * (X - M) = Real.sqrt (Real.exp D) + 1 := by
      dsimp [X]; field_simp [hδ_pos.ne']; ring
    linarith [hη_le X, (hprops.2.2.1 M).1]
  rw [hl_zero] at hβ_top
  have hdη_top : Tendsto (deriv η) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hS_pos : 0 < Real.sqrt (Real.exp D) := Real.sqrt_pos.mpr (Real.exp_pos D)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hβ_top (Iio_mem_nhds (by positivity : 0 < c * ε / (2 * Real.sqrt (Real.exp D)))))
    set M : ℝ := max 0 M₀; set K : ℝ := deriv η M * Real.exp (c * M)
    have hlim_exp : Tendsto (fun ξ ↦ K * Real.exp (-(c * ξ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))).const_mul K
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlim_exp (Iio_mem_nhds (half_pos hε)))
    refine ⟨max M M₁, fun ξ hξ ↦ ?_⟩
    have hM_le : M ≤ ξ := (le_max_left _ _).trans hξ
    have hce : ∫ s in M..ξ, (c * ε / 2) * Real.exp (c * s) =
        (ε / 2) * (Real.exp (c * ξ) - Real.exp (c * M)) := by
      rw [intervalIntegral.integral_const_mul, hexp_int M ξ]; field_simp [hc.ne']
    have hmono : ∫ s in M..ξ, η s * β s * Real.exp (c * s) ≤
        ∫ s in M..ξ, (c * ε / 2) * Real.exp (c * s) :=
      intervalIntegral.integral_mono_on hM_le
        (hcont_prod.intervalIntegrable (μ := volume) M ξ)
        ((continuous_const.mul hcont_exp).intervalIntegrable (μ := volume) M ξ) fun s hs ↦
          mul_le_mul_of_nonneg_right
            ((mul_le_mul (hη_le s) (hM₀ s ((le_max_right _ _).trans hs.1)).le (hβ_pos s).le
              hS_pos.le).trans_eq (by field_simp [hS_pos.ne'])) (Real.exp_pos _).le
    rw [hce] at hmono
    have hprod_le : deriv η ξ * Real.exp (c * ξ) ≤ K + (ε / 2) * Real.exp (c * ξ) := by
      have : 0 ≤ (ε / 2) * Real.exp (c * M) := by positivity
      dsimp [K]; linarith [hftc_dη M ξ]
    have hK_lt : K * Real.exp (-(c * ξ)) < ε / 2 := hM₁ ξ ((le_max_right _ _).trans hξ)
    have hmul : deriv η ξ ≤ K * Real.exp (-(c * ξ)) + ε / 2 := by
      rw [← mul_le_mul_iff_left₀ (Real.exp_pos (c * ξ))]
      exact hprod_le.trans_eq (by
        rw [add_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    rw [Real.dist_eq, sub_zero, abs_of_pos (hprops.2.2.1 ξ).2.1]; linarith
  have hflux_top : Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) atTop (𝓝 (c * (1 - η_inf))) := by
    have hrhs := (((tendsto_const_nhds (x := (1 : ℝ)).sub hβ_top).const_mul c).sub hdη_top).sub
      (hη_top.const_mul c)
    rw [show c * (1 - 0) - 0 - c * η_inf = c * (1 - η_inf) by ring] at hrhs
    exact hrhs.congr fun ξ ↦ by linarith [hprops.2.2.2.1 ξ]
  have hη_inf_eq : η_inf = 1 := by
    rcases lt_trichotomy η_inf 1 with hlt | heq | hgt
    · obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hflux_top (Ioi_mem_nhds (mul_pos hc (sub_pos.mpr hlt))))
      have hpos : 0 < D * η M * β M * deriv β M := hM M le_rfl
      linarith [mul_neg_of_pos_of_neg
        (mul_pos (mul_pos hD (hprops.2.2.1 M).1) (hβ_pos M)) (hprops.2.2.1 M).2.2.2.2.2]
    · exact heq
    · set δ : ℝ := c * (η_inf - 1) / 2; have hδ_pos : 0 < δ := by positivity
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hflux_top (Iio_mem_nhds (show c * (1 - η_inf) < -δ by dsimp [δ]; nlinarith)))
      have hS_pos : 0 < Real.sqrt (Real.exp D) := Real.sqrt_pos.mpr (Real.exp_pos D)
      set m : ℝ := δ / (D * Real.sqrt (Real.exp D)); have hm_pos : 0 < m := by positivity
      set X : ℝ := M + (β M + 1) / m
      have hMX : M < X := by linarith [div_pos (by linarith [hβ_pos M] : 0 < β M + 1) hm_pos]
      obtain ⟨ξm, hξm, hmvt⟩ := exists_deriv_eq_slope β hMX hβ_C2.continuous.continuousOn
        (hβ_C2.differentiable (by norm_num)).differentiableOn
      have hdβ_le : deriv β ξm ≤ -m := by
        have hfl : D * η ξm * β ξm * deriv β ξm < -δ := hM ξm hξm.1.le
        have hcoef : D * η ξm * β ξm ≤ D * Real.sqrt (Real.exp D) := by
          have := mul_le_mul (hη_le ξm) (hprops.2.2.1 ξm).2.2.2.1.le (hβ_pos ξm).le hS_pos.le
          nlinarith
        rw [le_neg, div_le_iff₀ (mul_pos hD hS_pos)]; nlinarith [(hprops.2.2.1 ξm).2.2.2.2.2]
      have hslope := (div_le_iff₀ (sub_pos.mpr hMX)).mp (hmvt ▸ hdβ_le)
      have hmul : -m * (X - M) = -(β M + 1) := by dsimp [X]; field_simp [hm_pos.ne']; ring
      linarith [hβ_pos X]
  rw [hη_inf_eq] at hη_top; rw [isClassicalWavefront_iff]
  refine ⟨isWavefront_iff.mpr
      ⟨hη_nc, hβ_nc, hη_mono, hβ_anti, hode, hweak, hlbc, hasRightBC_iff.mpr ⟨hη_top, hβ_top⟩⟩,
    hβ_C2.differentiable (by norm_num),
    locallyACOn_iff.mpr (fun _ _ _ _ ↦ ((hβ_C2.of_le (by norm_num)).mul
      (ContDiff.deriv' hβ_C2)).contDiffOn.absolutelyContinuousOnInterval),
    ae_of_all _ fun ξ ↦ ?_⟩
  rw [show (fun s ↦ D * η s * β s * deriv β s) = fun s ↦ c * (1 - β s) - deriv η s - c * η s
    from funext fun s ↦ by linarith [hprops.2.2.2.1 s]]
  have hd : HasDerivAt (fun s ↦ c * (1 - β s) - deriv η s - c * η s)
      (c * (0 - deriv β ξ) - deriv (deriv η) ξ - c * deriv η ξ) ξ :=
    ((((hasDerivAt_const ξ (1 : ℝ)).sub
      ((hβ_C2.differentiable (by norm_num)).differentiableAt (x := ξ)).hasDerivAt).const_mul c).sub
      ((hdη_C1.differentiable one_ne_zero).differentiableAt (x := ξ)).hasDerivAt).sub
      (((hη_C2.differentiable (by norm_num)).differentiableAt (x := ξ)).hasDerivAt.const_mul c)
  rw [hd.deriv]; linarith [hode_eq ξ]

/-- Continuity of a piecewise function defined by `f` on `Iio a` and `g` on `Ici a`, provided
`f` is continuous on `Iio a`, `g` is continuous on `Ici a`, and `f(a⁻) = g(a)`. -/
private theorem continuous_piecewise_lt {a : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Iio a)) (hg : ContinuousOn g (Ici a))
    (hlim : Tendsto f (𝓝[<] a) (𝓝 (g a))) :
    Continuous (fun ξ ↦ if ξ < a then f ξ else g ξ) :=
  continuous_iff_continuousAt.mpr fun ξ ↦ by
    rcases lt_trichotomy ξ a with hlt | rfl | hgt
    · exact (hf.continuousAt (isOpen_Iio.mem_nhds hlt)).congr (eventuallyEq_ite_lt hlt).symm
    · rw [ContinuousAt, show (if ξ < ξ then f ξ else g ξ) = g ξ by simp, Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg ξ (mem_Ici.mpr le_rfl)) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
      by_cases hslt : s < ξ
      · simpa [hslt] using hb₁ hslt (lt_of_lt_of_le hs (min_le_left _ _))
      · simpa [hslt] using hb₂ (not_lt.mp hslt) (lt_of_lt_of_le hs (min_le_right _ _))
    · exact (hg.continuousAt (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt)
        Ioi_subset_Ici_self)).congr (eventuallyEq_ite_gt hgt).symm

/-- MVT gluing lemma: `f` continuous on `ℝ`, `HasDerivAt f (g x) x` for `x < a` and `x > a`, and
`g` continuous at `a` imply `HasDerivAt f (g ξ) ξ` for all `ξ : ℝ`. -/
private theorem hasDerivAt_all_of_ne {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hlt_d : ∀ x < a, HasDerivAt f (g x) x) (hgt_d : ∀ x > a, HasDerivAt f (g x) x)
    (hg : ContinuousAt g a) (ξ : ℝ) : HasDerivAt f (g ξ) ξ := by
  rcases lt_trichotomy ξ a with hlt | rfl | hgt
  · exact hlt_d ξ hlt
  · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩; rw [slope_def_field]
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
    · obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope f g hlt hf.continuousOn
        fun s hs ↦ hlt_d s hs.2
      rw [show (f x - f ξ) / (x - ξ) = g c by
        rw [hmvt]; field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring]
      refine hball ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hdist; linarith [hc.1]
    · obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope f g hgt hf.continuousOn
        fun s hs ↦ hgt_d s hs.1
      rw [← hmvt]; refine hball ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith [hc.2]
  · exact hgt_d ξ hgt

/-- Core sharpness exclusion: for a negative-half-line semi-wavefront on a finite interval `Iio a`
with `β(a⁻) = 0` and zero flux limit `(D η β β')(a⁻) = 0`, it is impossible that `β'(a⁻) = 0`. -/
private theorem not_tendsto_deriv_beta_zero_of_finite {D c a : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ)
    (hβ_lim : Tendsto β (𝓝[<] a) (𝓝 0))
    (hflux : Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] a) (𝓝 0)) :
    ¬ Tendsto (deriv β) (𝓝[<] a) (𝓝 0) := fun hβ'_0 ↦ by
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  have hβ_C2 := semiWavefront_contDiffOn_two hD hc hsw hβ_pos
  obtain ⟨_, _, hη_mono, _, hode, _, _⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨ξInv, N, z, h1, _, h3, h4, _, h6, _, ⟨η_a, hη_a_pos, hη_a_lim, hN_0⟩,
    hz0_eq, _, hξInv_anti, hξInv_deriv⟩ := beta_inv_reduction_Iio hD hc hsw hβ_pos hβ_lim
  have hη_strict := strictMonoOn_of_deriv_pos (convex_Iio a)
    (isNutrientODE_iff.mp hode).1.continuousOn fun s hs ↦ (hprops.2.2 s (interior_subset hs)).2.1
  have hN_lt : ∀ b ∈ Ioo 0 1, 0 < N b ∧ N b < η_a := fun b hb ↦ by
    have hsp := h1 b hb; rw [(h4 b hb).1]; set mid := (ξInv b + a) / 2
    have hmid : mid < a := by dsimp [mid]; linarith [mem_Iio.mp hsp.1]
    have hgt := hη_strict hsp.1 hmid (by dsimp [mid]; linarith [mem_Iio.mp hsp.1])
    have hle : η mid ≤ η_a := ge_of_tendsto hη_a_lim
      (by filter_upwards [Ioo_mem_nhdsLT hmid] with s hs; exact hη_mono hmid hs.2 hs.1.le)
    exact ⟨(hprops.2.2 (ξInv b) hsp.1).1, by linarith⟩
  have hz_0 : Tendsto z (𝓝[>] 0) (𝓝 0) := (hflux.comp h3.1).congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
    change D * η (ξInv b) * β (ξInv b) * deriv β (ξInv b) = z b
    rw [(h4 b hb).2, (h4 b hb).1, (h1 b hb).2])
  have hz_div_0 : Tendsto (fun b ↦ z b / b) (𝓝[>] 0) (𝓝 0) := by
    have hprod : Tendsto (fun b ↦ D * N b * deriv β (ξInv b)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (hN_0.const_mul D).mul (hβ'_0.comp h3.1)
    exact hprod.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
      rw [(h4 b hb).2]; field_simp [hb.1.ne'])
  have hz_cont_Ico : ContinuousOn z (Ico 0 1) :=
    continuousOn_Ico_zero_one (hz0_eq.symm ▸ hz_0) fun b hb ↦ (h6 b hb).2.continuousAt
  set ε : ℝ := c / 2; have hε_pos : 0 < ε := half_pos hc
  have hce_pos : 0 < c - ε := by dsimp [ε]; linarith
  set A : ℝ := D * η_a ^ 2 / (c - ε); have hA_pos : 0 < A := by positivity
  let γ : ℝ → ℝ := fun b ↦ -A * b ^ 2
  have hγ_deriv : ∀ b : ℝ, HasDerivAt γ (-2 * A * b) b := fun b ↦
    (((hasDerivAt_id b).pow 2).const_mul (-A)).congr_deriv (by dsimp [id]; ring)
  set β_tilde : ℝ := min (1 / 2) (ε / (4 * A))
  have hβt_pos : 0 < β_tilde := lt_min (by norm_num) (by positivity)
  have hβt_lt1 : β_tilde < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγ_upper : ∀ b ∈ Ioo 0 β_tilde, -c - D * N b ^ 2 * b ^ 2 / γ b < deriv γ b := fun b hb ↦ by
    have hb1 : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans hβt_lt1⟩
    have hNsq : N b ^ 2 < η_a ^ 2 := sq_lt_sq' (by linarith [(hN_lt b hb1).1]) (hN_lt b hb1).2
    have hγ_val : -c - D * N b ^ 2 * b ^ 2 / γ b = -c + (c - ε) * (N b ^ 2 / η_a ^ 2) := by
      dsimp [γ, A]; field_simp [hD.ne', hη_a_pos.ne', hce_pos.ne', hb.1.ne']; ring
    have hrat : N b ^ 2 / η_a ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hη_a_pos)).mpr hNsq
    have h4Ab : 4 * A * b < ε := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * A)).mp
        (lt_of_lt_of_le hb.2 (min_le_right _ _)); linarith
    rw [hγ_val, (hγ_deriv b).deriv]; nlinarith
  obtain ⟨β₁, hβ₁_mem, hβ₁_gt⟩ : ∃ β₁ ∈ Ioo 0 β_tilde, -ε < z β₁ / β₁ := by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz_div_0 ε hε_pos
    set β₁ := min (β_tilde / 2) (δ / 2)
    have hβ₁_pos : 0 < β₁ := lt_min (half_pos hβt_pos) (half_pos hδ)
    have hdist := hball hβ₁_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ₁_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact ⟨β₁, ⟨hβ₁_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hβt_pos)⟩, hdist.1⟩
  obtain ⟨β₀, hβ₀_mem, hMVT⟩ := exists_hasDerivAt_eq_slope z
    (fun b ↦ -c - D * N b ^ 2 * b ^ 2 / z b) hβ₁_mem.1
    (hz_cont_Ico.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt (hβ₁_mem.2.trans hβt_lt1)⟩)
    (fun b hb ↦ (h6 b ⟨hb.1, hb.2.trans (hβ₁_mem.2.trans hβt_lt1)⟩).2)
  have hβ₀_lt_tilde : β₀ < β_tilde := hβ₀_mem.2.trans hβ₁_mem.2
  have hβ₀_Ioo1 : β₀ ∈ Ioo 0 1 := ⟨hβ₀_mem.1, hβ₀_lt_tilde.trans hβt_lt1⟩
  have hγ_lt_z_at_β₀ : γ β₀ < z β₀ := by
    rw [hz0_eq, sub_zero, sub_zero] at hMVT
    have hfrac : c - ε < D * N β₀ ^ 2 * β₀ ^ 2 / (-z β₀) := by rw [div_neg]; linarith
    rw [lt_div_iff₀ (neg_pos.mpr (h6 β₀ hβ₀_Ioo1).1)] at hfrac
    have hNsq : N β₀ ^ 2 < η_a ^ 2 :=
      sq_lt_sq' (by linarith [(hN_lt β₀ hβ₀_Ioo1).1]) (hN_lt β₀ hβ₀_Ioo1).2
    have hmul_lt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hNsq hD)
      (sq_pos_of_pos hβ₀_mem.1)
    have hneg_lt : -z β₀ < A * β₀ ^ 2 := by
      dsimp [A]; rw [div_mul_eq_mul_div, lt_div_iff₀ hce_pos]; linarith
    dsimp [γ]; linarith
  have hγ_lt_z : ∀ b ∈ Ioo 0 β₀, γ b < z b := fun b hb ↦ by
    have hsub2 : Icc (b / 2) β₀ ⊆ Ioo 0 1 := fun s hs ↦
      ⟨(half_pos hb.1).trans_le hs.1, hs.2.trans_lt (hβ₀_lt_tilde.trans hβt_lt1)⟩
    refine lt_of_deriv_crossing_right
      (fun s hs ↦ ((h6 s (hsub2 hs)).2.continuousAt).continuousWithinAt)
      (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt)
      (fun s hs ↦ (h6 s (hsub2 ⟨hs.1.le, hs.2.le⟩)).2.differentiableAt)
      (fun s _ ↦ (hγ_deriv s).differentiableAt) hγ_lt_z_at_β₀ (fun s hs heq ↦ by
        rw [(h6 s ⟨(half_pos hb.1).trans hs.1, hs.2.trans (hβ₀_lt_tilde.trans hβt_lt1)⟩).2.deriv,
          heq]; exact hγ_upper s ⟨(half_pos hb.1).trans hs.1, hs.2.trans hβ₀_lt_tilde⟩)
      b ⟨half_lt_self hb.1, hb.2.le⟩
  set η_bar : ℝ := η (ξInv β₀)
  have hη_bar_pos : 0 < η_bar := (hprops.2.2 (ξInv β₀) (h1 β₀ hβ₀_Ioo1).1).1
  set C : ℝ := η_bar * (c - ε) / η_a ^ 2; have hC_pos : 0 < C := by positivity
  set b₁ : ℝ := β₀ * Real.exp (-((a - ξInv β₀) / C + 1))
  have hb₁_pos : 0 < b₁ := mul_pos hβ₀_mem.1 (Real.exp_pos _)
  have hb₁_lt : b₁ < β₀ := by
    have hexp_lt : Real.exp (-((a - ξInv β₀) / C + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [div_pos (sub_pos.mpr (h1 β₀ hβ₀_Ioo1).1) hC_pos])
    nlinarith [hβ₀_mem.1]
  have hsub_int : Icc b₁ β₀ ⊆ Ioo 0 1 := fun s hs ↦
    ⟨hb₁_pos.trans_le hs.1, hs.2.trans_lt (hβ₀_lt_tilde.trans hβt_lt1)⟩
  have hinv_int : IntervalIntegrable (fun s ↦ -(deriv β (ξInv s))⁻¹) volume b₁ β₀ :=
    intervalIntegrable_of_continuousOn hb₁_lt.le (ContinuousOn.neg (ContinuousOn.inv₀
      ((contDiffOn_deriv_of_isOpen isOpen_Iio hβ_C2).continuousOn.comp
        (fun s hs ↦ (hξInv_deriv s (hsub_int hs)).continuousAt.continuousWithinAt)
        fun s hs ↦ (h1 s (hsub_int hs)).1)
      fun s hs ↦ (hprops.2.2 (ξInv s) (h1 s (hsub_int hs)).1).2.2.2.2.2.ne))
  have hC_int : IntervalIntegrable (fun s ↦ C / s) volume b₁ β₀ :=
    intervalIntegrable_of_continuousOn hb₁_lt.le
      (continuousOn_const.div continuousOn_id fun s hs ↦ (hsub_int hs).1.ne')
  have hftc_ξ : ∫ s in b₁..β₀, -(deriv β (ξInv s))⁻¹ = ξInv b₁ - ξInv β₀ := by
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -(ξInv s))
      (fun s hs ↦ (hξInv_deriv s (hsub_int (by rwa [uIcc_of_le hb₁_lt.le] at hs))).neg) hinv_int]
  have hlog_int : ∫ s in b₁..β₀, C / s = C * Real.log (β₀ / b₁) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ C * Real.log s)
      (fun s hs ↦ by
        have hs_pos : 0 < s := (hsub_int (by rwa [uIcc_of_le hb₁_lt.le] at hs)).1
        simpa [← div_eq_mul_inv] using (Real.hasDerivAt_log hs_pos.ne').const_mul C) hC_int
    rw [h, ← mul_sub, Real.log_div hβ₀_mem.1.ne' hb₁_pos.ne']
  have hint_le : C * Real.log (β₀ / b₁) ≤ ξInv b₁ - ξInv β₀ := by
    rw [← hlog_int, ← hftc_ξ]
    refine intervalIntegral.integral_mono_on hb₁_lt.le hC_int hinv_int fun s hs ↦ ?_
    have hs1 : s ∈ Ioo 0 1 := hsub_int hs
    have hN_ge : η_bar ≤ N s := by
      rw [(h4 s hs1).1]
      exact (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ le_rfl)
        fun hlt ↦ hη_mono (h1 β₀ hβ₀_Ioo1).1 (h1 s hs1).1 (hξInv_anti hs1 hβ₀_Ioo1 hlt).le
    have hγ_le_z : γ s < z s :=
      (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hγ_lt_z_at_β₀) fun hlt ↦ hγ_lt_z s ⟨hs1.1, hlt⟩
    have hneg_z_lt : -z s < A * s ^ 2 := by dsimp [γ] at hγ_le_z; linarith
    rw [show -(deriv β (ξInv s))⁻¹ = D * N s * s / (-z s) by
      rw [(h4 s hs1).2]; field_simp [hD.ne', (hN_lt s hs1).1.ne', hs1.1.ne',
        (hprops.2.2 (ξInv s) (h1 s hs1).1).2.2.2.2.2.ne]]
    calc C / s = D * η_bar * s / (A * s ^ 2) := by
          dsimp [C, A]; field_simp [hD.ne', hη_a_pos.ne', hce_pos.ne', hs1.1.ne']
      _ ≤ D * N s * s / (A * s ^ 2) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_ge hD.le) hs1.1.le)
          (by positivity)
      _ ≤ D * N s * s / (-z s) := div_le_div_of_nonneg_left
          (mul_pos (mul_pos hD (hN_lt s hs1).1) hs1.1).le (neg_pos.mpr (h6 s hs1).1) hneg_z_lt.le
  have hlog_eq : C * Real.log (β₀ / b₁) = a - ξInv β₀ + C := by
    rw [show β₀ / b₁ = Real.exp ((a - ξInv β₀) / C + 1) by
      dsimp [b₁]; rw [div_mul_eq_div_div, div_self hβ₀_mem.1.ne', one_div, ← Real.exp_neg, neg_neg],
      Real.log_exp]; field_simp [hC_pos.ne']
  linarith [mem_Iio.mp (h1 b₁ ⟨hb₁_pos, hb₁_lt.trans (hβ₀_lt_tilde.trans hβt_lt1)⟩).1]

/-- Proposition `p:tau (ii)` (`e:dopotau`): for a negative-half-line semi-wavefront on a finite
interval `Iio a` with `β(a⁻) = 0`, the canonical extension beyond `a` is a global wavefront iff
`(D η β β')(a⁻) = 0`, in which case it is sharp at `0` with `β'(a⁻) = -c / (D η(a⁻))`. -/
theorem semiWavefront_finite_extension_iff {D c a : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iio a) η β)
    (hβ_pos : ∀ ξ < a, 0 < β ξ) (hβ_lim : Tendsto β (𝓝[<] a) (𝓝 0)) :
    ∃ η_a η'_a : ℝ, 0 < η_a ∧ 0 < η'_a ∧
      Tendsto η (𝓝[<] a) (𝓝 η_a) ∧ Tendsto (deriv η) (𝓝[<] a) (𝓝 η'_a) ∧
      let η_ext : ℝ → ℝ := fun ξ ↦
        if ξ < a then η ξ else η_a + (η'_a / c) * (1 - Real.exp (c * (a - ξ)))
      let β_ext : ℝ → ℝ := fun ξ ↦ if ξ < a then β ξ else 0
      (IsWavefront D c η_ext β_ext ↔
        Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] a) (𝓝 0)) ∧
      (Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] a) (𝓝 0) →
        IsSharpWavefront D c 0 η_ext β_ext ∧
          Tendsto (deriv β) (𝓝[<] a) (𝓝 (-c / (D * η_a)))) := by
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  have hfi := semiWavefront_first_integral_Iio hD hc hsw hβ_pos
  have hβ_C2 := semiWavefront_contDiffOn_two hD hc hsw hβ_pos
  obtain ⟨hη_le, η_a, hη_a_pos, _, hη_a_lim⟩ := semiWavefront_Iio_eta_le_sqrt_exp hD hc hsw hβ_pos
  obtain ⟨hη_nc, hβ_nc, hη_mono, hβ_anti, hode, _, hlbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  have hη_C2 : ContDiffOn ℝ 2 η (Iio a) := (isNutrientODE_iff.mp hode).1
  have hdη_C1 := contDiffOn_deriv_of_isOpen isOpen_Iio hη_C2
  have hdβ_C1 := contDiffOn_deriv_of_isOpen isOpen_Iio hβ_C2
  have hode_eq : ∀ ξ < a, deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ :=
    fun _ hξ ↦ isNutrientODE_Iio_eq hode hξ
  let g : ℝ → ℝ := fun s ↦ deriv η s * Real.exp (c * s)
  have hg_deriv : ∀ s < a, HasDerivAt g (η s * β s * Real.exp (c * s)) s := fun s hs ↦
    ((hasDerivAt_of_contDiffOn isOpen_Iio one_ne_zero hdη_C1 hs).mul
      (hasDerivAt_exp_mul c s)).congr_deriv (by linear_combination Real.exp (c * s) * hode_eq s hs)
  have hg_mono : MonotoneOn g (Iio a) := monotoneOn_of_deriv_nonneg (convex_Iio a)
    (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hg_deriv s (interior_subset hs)).deriv]
      exact mul_nonneg (mul_nonneg (hprops.2.2 s (interior_subset hs)).1.le
        (hβ_pos s (interior_subset hs)).le) (Real.exp_pos _).le)
  have hg_bdd : BddAbove (g '' Iio a) := by
    refine ⟨g (a - 1) + Real.sqrt (Real.exp D) * Real.exp (c * a), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hnn : 0 ≤ Real.sqrt (Real.exp D) * Real.exp (c * a) := by positivity
    rcases le_or_gt s (a - 1) with hle | hgt
    · linarith [hg_mono hs (mem_Iio.mpr (by linarith)) hle]
    · have hsub : Icc (a - 1) s ⊆ Iio a := fun _ hu ↦ hu.2.trans_lt hs
      have hint_i : IntervalIntegrable (fun u ↦ η u * β u * Real.exp (c * u)) volume (a - 1) s :=
        intervalIntegrable_of_continuousOn hgt.le
          (((hη_C2.continuousOn.mono hsub).mul (hβ_C2.continuousOn.mono hsub)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
        (fun u hu ↦ hg_deriv u (hsub (by rwa [uIcc_of_le hgt.le] at hu))) hint_i
      have hint_le : ∫ u in (a - 1)..s, η u * β u * Real.exp (c * u) ≤
          Real.sqrt (Real.exp D) * Real.exp (c * a) * (s - (a - 1)) :=
        (intervalIntegral.integral_mono_on hgt.le hint_i
          (intervalIntegrable_const (c := Real.sqrt (Real.exp D) * Real.exp (c * a)))
          fun u hu ↦ by
            have hu' := hsub hu
            have h1 : η u * β u ≤ Real.sqrt (Real.exp D) := by
              have := mul_le_mul (hη_le u hu') (hprops.2.2 u hu').2.2.2.1.le
                (hβ_pos u hu').le (Real.sqrt_nonneg _); linarith
            exact mul_le_mul h1 (Real.exp_le_exp.mpr (by nlinarith [mem_Iio.mp hu']))
              (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      nlinarith [mem_Iio.mp hs]
  set η'_a : ℝ := sSup (g '' Iio a) * Real.exp (-(c * a))
  have hη'_a_pos : 0 < η'_a := mul_pos (lt_of_lt_of_le
    (mul_pos (hprops.2.2 (a - 1) (by linarith)).2.1 (Real.exp_pos _))
    (le_csSup hg_bdd ⟨a - 1, mem_Iio.mpr (by linarith), rfl⟩)) (Real.exp_pos _)
  have hdη_a_lim : Tendsto (deriv η) (𝓝[<] a) (𝓝 η'_a) := by
    have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (-(c * s))) (𝓝[<] a)
        (𝓝 (Real.exp (-(c * a)))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ((tendsto_nhdsLT_csSup_of_monotoneOn hg_mono hg_bdd).mul hexp_lim).congr fun s ↦ ?_
    dsimp [g]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  let η_ext : ℝ → ℝ := fun ξ ↦
    if ξ < a then η ξ else η_a + (η'_a / c) * (1 - Real.exp (c * (a - ξ)))
  let β_ext : ℝ → ℝ := fun ξ ↦ if ξ < a then β ξ else 0
  have hflux_lim : Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] a)
      (𝓝 (c - η'_a - c * η_a)) := by
    have hrhs := (((tendsto_const_nhds (x := (1 : ℝ)).sub hβ_lim).const_mul c).sub hdη_a_lim).sub
      (hη_a_lim.const_mul c)
    rw [show c * (1 - 0) - η'_a - c * η_a = c - η'_a - c * η_a by ring] at hrhs
    exact hrhs.congr' (by filter_upwards [self_mem_nhdsWithin] with ξ hξ; linarith [hfi ξ hξ])
  have hη_ext_top : Tendsto η_ext atTop (𝓝 (η_a + η'_a / c)) := by
    have h1 : Tendsto (fun ξ ↦ c * (a - ξ)) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨a - b / c, fun ξ hξ ↦ by
        have hmul := mul_le_mul_of_nonneg_left (show a - ξ ≤ b / c by linarith) hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at hmul⟩
    have h2 := (tendsto_const_nhds (x := η_a)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp h1)).const_mul
        (η'_a / c))
    rw [sub_zero, mul_one] at h2
    exact h2.congr' (by
      filter_upwards [Ici_mem_atTop a] with ξ hξ; simp [η_ext, not_lt.mpr (mem_Ici.mp hξ)])
  have hmain : Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] a) (𝓝 0) →
      IsSharpWavefront D c 0 η_ext β_ext ∧
        Tendsto (deriv β) (𝓝[<] a) (𝓝 (-c / (D * η_a))) := fun hflux0 ↦ by
    have hlam0 : c - η'_a - c * η_a = 0 := tendsto_nhds_unique hflux_lim hflux0
    have hsum1 : η_a + η'_a / c = 1 := by field_simp [hc.ne']; linarith
    let η₁ : ℝ → ℝ := fun ξ ↦ if ξ < a then deriv η ξ else η'_a * Real.exp (c * (a - ξ))
    let η₂ : ℝ → ℝ := fun ξ ↦
      if ξ < a then η ξ * β ξ - c * deriv η ξ else -c * η'_a * Real.exp (c * (a - ξ))
    have hcont_expR : Continuous (fun ξ : ℝ ↦ Real.exp (c * (a - ξ))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hη_ext_cont : Continuous η_ext := continuous_piecewise_lt hη_C2.continuousOn
      (continuous_const.add (continuous_const.mul (continuous_const.sub hcont_expR))).continuousOn
      (by simpa [sub_self, mul_zero, Real.exp_zero] using hη_a_lim)
    have hη₁_cont : Continuous η₁ := continuous_piecewise_lt hdη_C1.continuousOn
      (continuous_const.mul hcont_expR).continuousOn
      (by simpa [sub_self, mul_zero, Real.exp_zero] using hdη_a_lim)
    have hη₂_cont : Continuous η₂ := continuous_piecewise_lt
      ((hη_C2.continuousOn.mul hβ_C2.continuousOn).sub (continuousOn_const.mul hdη_C1.continuousOn))
      (continuous_const.mul hcont_expR).continuousOn
      (by simpa [sub_self, mul_zero, Real.exp_zero] using
        (hη_a_lim.mul hβ_lim).sub (hdη_a_lim.const_mul c))
    have hη_ext_deriv : ∀ ξ : ℝ, HasDerivAt η_ext (η₁ ξ) ξ := hasDerivAt_all_of_ne hη_ext_cont
      (fun ξ hlt ↦ ((hasDerivAt_of_contDiffOn isOpen_Iio (by norm_num) hη_C2
        hlt).congr_of_eventuallyEq (eventuallyEq_ite_lt hlt)).congr_deriv (by simp [η₁, hlt]))
      (fun ξ hgt ↦ (((hasDerivAt_const ξ η_a).add (((hasDerivAt_const ξ (1 : ℝ)).sub
        (hasDerivAt_exp_mul_sub c a ξ)).const_mul (η'_a / c))).congr_of_eventuallyEq
        (eventuallyEq_ite_gt hgt)).congr_deriv (by
          simp only [η₁, not_lt.mpr hgt.le, ite_false]; field_simp [hc.ne']; ring))
      hη₁_cont.continuousAt
    have hη₁_deriv : ∀ ξ : ℝ, HasDerivAt η₁ (η₂ ξ) ξ := hasDerivAt_all_of_ne hη₁_cont
      (fun ξ hlt ↦ ((hasDerivAt_of_contDiffOn isOpen_Iio one_ne_zero hdη_C1
        hlt).congr_of_eventuallyEq (eventuallyEq_ite_lt hlt)).congr_deriv (by
          simp only [η₂, hlt, ite_true]; linarith [hode_eq ξ hlt]))
      (fun ξ hgt ↦ (((hasDerivAt_exp_mul_sub c a ξ).const_mul η'_a).congr_of_eventuallyEq
        (eventuallyEq_ite_gt hgt)).congr_deriv (by
          simp only [η₂, not_lt.mpr hgt.le, ite_false]; ring))
      hη₂_cont.continuousAt
    have hd1_eq : deriv η_ext = η₁ := funext fun ξ ↦ (hη_ext_deriv ξ).deriv
    have hd2_eq : deriv η₁ = η₂ := funext fun ξ ↦ (hη₁_deriv ξ).deriv
    have hη_ext_C2 : ContDiff ℝ 2 η_ext := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨fun ξ ↦ (hη_ext_deriv ξ).differentiableAt, fun h ↦ absurd h (by simp),
        hd1_eq ▸ contDiff_one_of_hasDerivAt hη₁_deriv hη₂_cont⟩
    have hη_ext_ode : IsNutrientODE c univ η_ext β_ext := isNutrientODE_iff.mpr
      ⟨hη_ext_C2.contDiffOn, fun ξ _ ↦ by
        simp only [derivWithin_univ, hd1_eq, hd2_eq]
        by_cases hlt : ξ < a <;> simp [η_ext, β_ext, η₁, η₂, hlt]; ring⟩
    have hβ_ext_cont : Continuous β_ext :=
      continuous_piecewise_lt hβ_C2.continuousOn continuousOn_const hβ_lim
    have hββ'_lim : Tendsto (fun ξ ↦ β ξ * deriv β ξ) (𝓝[<] a) (𝓝 0) := by
      have hdiv := hflux0.div (hη_a_lim.const_mul D) (mul_pos hD hη_a_pos).ne'
      rw [zero_div] at hdiv
      refine hdiv.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ξ hξ
        change (D * η ξ * β ξ * deriv β ξ) / (D * η ξ) = β ξ * deriv β ξ
        field_simp [hD.ne', (hprops.2.2 ξ hξ).1.ne'])
    have hβ_ext_diff_ne : ∀ ξ ≠ a, DifferentiableAt ℝ β_ext ξ := fun ξ hξ ↦ (lt_or_gt_of_ne hξ).elim
      (fun hlt ↦ (hprops.2.2 ξ hlt).2.2.2.2.1.congr_of_eventuallyEq (eventuallyEq_ite_lt hlt))
      (fun hgt ↦ (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (eventuallyEq_ite_gt hgt))
    have hβ_ext_d_lt : ∀ ξ < a, deriv β_ext ξ = deriv β ξ :=
      fun _ hlt ↦ (eventuallyEq_ite_lt hlt).deriv_eq
    have hβ_ext_d_gt : ∀ ξ > a, deriv β_ext ξ = 0 :=
      fun _ hgt ↦ by rw [(eventuallyEq_ite_gt hgt).deriv_eq]; simp
    have hβ_ext_sq_C1 : ContDiff ℝ 1 (fun ξ ↦ β_ext ξ ^ 2) := by
      let g₂ : ℝ → ℝ := fun ξ ↦ if ξ < a then 2 * β ξ * deriv β ξ else 0
      have hg₂_cont : Continuous g₂ := continuous_piecewise_lt
        ((continuousOn_const.mul hβ_C2.continuousOn).mul hdβ_C1.continuousOn) continuousOn_const
        (by simpa [mul_zero, mul_assoc] using hββ'_lim.const_mul 2)
      exact contDiff_one_of_hasDerivAt (hasDerivAt_all_of_ne (hβ_ext_cont.pow 2)
        (fun ξ hlt ↦ (((hprops.2.2 ξ hlt).2.2.2.2.1.hasDerivAt.pow 2).congr_of_eventuallyEq
          ((eventuallyEq_ite_lt hlt).fun_comp (· ^ 2))).congr_deriv (by simp [g₂, hlt]))
        (fun ξ hgt ↦ ((hasDerivAt_const ξ ((0 : ℝ) ^ 2)).congr_of_eventuallyEq
          ((eventuallyEq_ite_gt hgt).fun_comp (· ^ 2))).congr_deriv
          (by simp [g₂, not_lt.mpr hgt.le])) hg₂_cont.continuousAt) hg₂_cont
    have hβ_ext_weak : IsBacteriaWeak D c univ η_ext β_ext := by
      rw [isBacteriaWeak_iff]
      refine ⟨hβ_ext_cont.continuousOn,
        locallyACOn_iff.mpr (fun _ _ _ _ ↦ hβ_ext_sq_C1.contDiffOn.absolutelyContinuousOnInterval),
        by rw [Measure.restrict_univ]; filter_upwards [show ∀ᵐ ξ : ℝ, ξ ≠ a by simp [ae_iff]]
           with ξ hξ; exact hβ_ext_diff_ne ξ hξ,
        ?_, ?_⟩
      · have hprod_cont : Continuous (fun ξ ↦ β_ext ξ * deriv β_ext ξ) := by
          rw [show (fun ξ ↦ β_ext ξ * deriv β_ext ξ) =
              fun ξ ↦ if ξ < a then β ξ * deriv β ξ else 0 from funext fun ξ ↦ by
            by_cases hlt : ξ < a <;> simp [β_ext, hlt, hβ_ext_d_lt]]
          exact continuous_piecewise_lt (hβ_C2.continuousOn.mul hdβ_C1.continuousOn)
            continuousOn_const hββ'_lim
        exact hprod_cont.locallyIntegrable.locallyIntegrableOn _
      · intro ψ hψ hsupp _; rw [Measure.restrict_univ]
        by_cases hψ0 : ∀ ξ, ψ ξ = 0
        · have hψ_eq : ψ = fun _ ↦ 0 := funext hψ0; simp [hψ_eq]
        · push Not at hψ0; obtain ⟨ξ₀, hξ₀⟩ := hψ0
          obtain ⟨xmin, _, hxmin_le⟩ :=
            hsupp.exists_isMinOn ⟨ξ₀, subset_tsupport ψ hξ₀⟩ continuousOn_id
          set A : ℝ := min a xmin - 1; have hAa : A < a := by grind
          have hψA : ∀ s ≤ A, ψ s = 0 ∧ deriv ψ s = 0 := fun s hs ↦ by
            have hnot : s ∉ tsupport ψ := fun hm ↦ by
              have hmin : xmin ≤ s := hxmin_le hm; dsimp [A] at hs; linarith [min_le_right a xmin]
            exact ⟨image_eq_zero_of_notMem_tsupport hnot,
              by rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp⟩
          let F : ℝ → ℝ := fun ξ ↦
            if ξ < a then ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ - η ξ * β ξ * ψ ξ)
            else 0
          have hF_cont : Continuous F := continuous_piecewise_lt
            ((((continuousOn_const.mul hη_C2.continuousOn).mul hβ_C2.continuousOn).mul
              hdβ_C1.continuousOn |>.add (continuousOn_const.mul hβ_C2.continuousOn)).mul
              (hψ.continuous_deriv (by simp)).continuousOn |>.sub
              ((hη_C2.continuousOn.mul hβ_C2.continuousOn).mul hψ.continuous.continuousOn))
            continuousOn_const (by
              have h1 := (hflux0.add (hβ_lim.const_mul c)).mul
                ((hψ.continuous_deriv (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              have h2 := (hη_a_lim.mul hβ_lim).mul
                (hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              simpa [mul_zero, zero_mul, add_zero, sub_zero] using h1.sub h2)
          rw [show ∫ ξ : ℝ, ((D * η_ext ξ * β_ext ξ * deriv β_ext ξ + c * β_ext ξ) *
              deriv ψ ξ - η_ext ξ * β_ext ξ * ψ ξ) = ∫ ξ in A..a, F ξ by
            rw [intervalIntegral.integral_of_le hAa.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
              show (fun ξ ↦ (D * η_ext ξ * β_ext ξ * deriv β_ext ξ + c * β_ext ξ) *
                deriv ψ ξ - η_ext ξ * β_ext ξ * ψ ξ) = F from funext fun ξ ↦ by
                by_cases hlt : ξ < a
                · simp [F, η_ext, β_ext, hlt, hβ_ext_d_lt ξ hlt]
                · simp [F, β_ext, hlt]]
            exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
              by_cases hlt : s < a
              · have hsA : s ≤ A := by by_contra! hgt; exact hs ⟨hgt, hlt⟩
                simp [hlt, (hψA s hsA).1, (hψA s hsA).2]
              · simp [hlt]).symm]
          let G : ℝ → ℝ := fun ξ ↦ if ξ < a then (c - deriv η ξ - c * η ξ) * ψ ξ else 0
          have hG_cont : Continuous G := continuous_piecewise_lt
            (((continuousOn_const.sub hdη_C1.continuousOn).sub
              (continuousOn_const.mul hη_C2.continuousOn)).mul hψ.continuous.continuousOn)
            continuousOn_const (by
              have hlim :=
                (((tendsto_const_nhds (x := c)).sub hdη_a_lim).sub (hη_a_lim.const_mul c)).mul
                  (hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              rwa [hlam0, zero_mul] at hlim)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAa.le hG_cont.continuousOn
            (fun s hs ↦ by
              have hd := (((hasDerivAt_const s c).sub
                (hasDerivAt_of_contDiffOn isOpen_Iio one_ne_zero hdη_C1 hs.2)).sub
                ((hasDerivAt_of_contDiffOn isOpen_Iio (by norm_num) hη_C2 hs.2).const_mul c)).mul
                ((hψ.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
              refine (hd.congr_of_eventuallyEq (eventuallyEq_ite_lt hs.2)).congr_deriv ?_
              simp only [F, hs.2, ite_true, Pi.sub_apply]
              linear_combination -(deriv ψ s * hfi s hs.2) - ψ s * hode_eq s hs.2)
            (hF_cont.intervalIntegrable A a)]
          simp [G, hAa, (hψA A le_rfl).1]
    have hw_ext : IsWavefront D c η_ext β_ext := isWavefront_iff.mpr
      ⟨by obtain ⟨x, hx, y, hy, hne⟩ := nonConstantOn_iff.mp hη_nc
          exact nonConstantOn_iff.mpr ⟨x, mem_univ _, y, mem_univ _,
            by simpa [η_ext, mem_Iio.mp hx, mem_Iio.mp hy] using hne⟩,
       by obtain ⟨x, hx, y, hy, hne⟩ := nonConstantOn_iff.mp hβ_nc
          exact nonConstantOn_iff.mpr ⟨x, mem_univ _, y, mem_univ _,
            by simpa [β_ext, mem_Iio.mp hx, mem_Iio.mp hy] using hne⟩,
       monotone_of_deriv_nonneg (fun ξ ↦ (hη_ext_deriv ξ).differentiableAt) fun ξ ↦ by
        rw [(hη_ext_deriv ξ).deriv]; by_cases hlt : ξ < a
        · simp [η₁, hlt, (hprops.2.2 ξ hlt).2.1.le]
        · simp only [η₁, hlt, ite_false]; positivity,
       fun x y hxy ↦ by
        by_cases hx : x < a <;> by_cases hy : y < a
        · simp only [β_ext, hx, hy, ite_true]; exact hβ_anti hx hy hxy
        · simp only [β_ext, hx, hy, ite_true, ite_false]; exact (hβ_pos x hx).le
        · exact absurd (lt_of_le_of_lt hxy hy) hx
        · simp [β_ext, hx, hy],
       hη_ext_ode, hβ_ext_weak,
       hasLeftBC_iff.mpr
        ⟨(hasLeftBC_iff.mp hlbc).1.congr'
            (by filter_upwards [Iio_mem_atBot a] with s hs; simp [η_ext, mem_Iio.mp hs]),
          (hasLeftBC_iff.mp hlbc).2.congr'
            (by filter_upwards [Iio_mem_atBot a] with s hs; simp [β_ext, mem_Iio.mp hs])⟩,
       hasRightBC_iff.mpr ⟨hsum1 ▸ hη_ext_top, tendsto_const_nhds.congr' (by
          filter_upwards [Ici_mem_atTop a] with s hs; simp [β_ext, not_lt.mpr (mem_Ici.mp hs)])⟩⟩
    obtain ⟨ξInv, N, z, h1, h2, h3, h4, _, h6, _, ⟨η_a', _, hη_a'_lim, hN_0⟩, hz0_eq, _, _, _⟩ :=
      beta_inv_reduction_Iio hD hc hsw hβ_pos hβ_lim
    rw [tendsto_nhds_unique hη_a'_lim hη_a_lim] at hN_0
    have hz_0 : Tendsto z (𝓝[>] 0) (𝓝 0) := (hflux0.comp h3.1).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
      change D * η (ξInv b) * β (ξInv b) * deriv β (ξInv b) = z b
      rw [(h4 b hb).2, (h4 b hb).1, (h1 b hb).2])
    have hdβ_lim : Tendsto (deriv β) (𝓝[<] a) (𝓝 (-c / (D * η_a))) :=
      (deriv_beta_dichotomy_of_reduction (J := Iio a) (F := 𝓝[<] a) hD hc hη_a_pos h2
        self_mem_nhdsWithin (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_lim
          (by filter_upwards [self_mem_nhdsWithin] with ξ hξ; exact hβ_pos ξ hξ))
        (fun b hb ↦ (h4 b hb).2) h6 hz_0 hz0_eq hN_0).resolve_left
        (not_tendsto_deriv_beta_zero_of_finite hD hc hsw hβ_pos hβ_lim hflux0)
    have hndiff_a : ¬ DifferentiableAt ℝ β_ext a := fun hd ↦ by
      have hd0 : deriv β_ext a = 0 := tendsto_nhds_unique
        ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
          (nhdsWithin_mono _ fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs)))
        (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [slope_def_field, β_ext, not_lt.mpr (mem_Ioi.mp hs).le]))
      have hslope_l : Tendsto (slope β_ext a) (𝓝[<] a) (𝓝 0) :=
        hd0 ▸ (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
          (nhdsWithin_mono _ fun _ hs ↦ ne_of_lt (mem_Iio.mp hs))
      set L : ℝ := -c / (D * η_a)
      have hL_neg : L < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hD hη_a_pos)
      obtain ⟨x₁, hx₁, hsub₁⟩ :=
        mem_nhdsLT_iff_exists_Ioo_subset.mp (hdβ_lim (Iio_mem_nhds (by linarith : L < L / 2)))
      obtain ⟨x₂, hx₂, hsub₂⟩ :=
        mem_nhdsLT_iff_exists_Ioo_subset.mp (hslope_l (Ioi_mem_nhds (by linarith : L / 2 < 0)))
      set s := (max x₁ x₂ + a) / 2; have hs_lt : s < a := by dsimp [s]; linarith [max_lt hx₁ hx₂]
      obtain ⟨ξm, hξm, hmvt⟩ := exists_hasDerivAt_eq_slope β_ext (deriv β) hs_lt
        hβ_ext_cont.continuousOn fun u hu ↦
          (hprops.2.2 u hu.2).2.2.2.2.1.hasDerivAt.congr_of_eventuallyEq (eventuallyEq_ite_lt hu.2)
      have hsl_eq : slope β_ext a s = deriv β ξm := by
        rw [slope_def_field, hmvt]
        field_simp [sub_ne_zero.mpr hs_lt.ne, sub_ne_zero.mpr hs_lt.ne']; ring
      have h1' : deriv β ξm < L / 2 := hsub₁
        ⟨(by dsimp [s]; linarith [le_max_left x₁ x₂, max_lt hx₁ hx₂] : x₁ < s).trans hξm.1, hξm.2⟩
      have h2' : L / 2 < slope β_ext a s :=
        hsub₂ ⟨by dsimp [s]; linarith [le_max_right x₁ x₂, max_lt hx₁ hx₂], hs_lt⟩
      linarith
    refine ⟨isSharpWavefront_iff.mpr ⟨hw_ext, Or.inl rfl, a, by simp [β_ext], hndiff_a,
      hβ_ext_diff_ne, ?_, ?_⟩, hdβ_lim⟩
    · rw [locallyACOn_iff]; intro x y hxy hsub
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp (hsub ⟨le_rfl, hxy⟩)) with hxa | hax
      · have hya : y < a := by by_contra! hge; exact hsub ⟨hxa.le, hge⟩ rfl
        have hIcc_sub : Icc x y ⊆ Iio a := fun _ hs ↦ hs.2.trans_lt hya
        exact (show ContDiffOn ℝ 1 (fun s ↦ β_ext s * deriv β_ext s) (uIcc x y) by
          rw [uIcc_of_le hxy]
          exact (((hβ_C2.of_le (by norm_num)).mul hdβ_C1).mono hIcc_sub).congr fun s hs ↦ by
            simp [β_ext, mem_Iio.mp (hIcc_sub hs), hβ_ext_d_lt s (hIcc_sub hs)]
          ).absolutelyContinuousOnInterval
      · exact (show ContDiffOn ℝ 1 (fun s ↦ β_ext s * deriv β_ext s) (uIcc x y) by
          rw [uIcc_of_le hxy]
          exact (contDiffOn_const (c := (0 : ℝ))).congr fun s hs ↦ by
            simp [β_ext, not_lt.mpr (hax.le.trans hs.1)]).absolutelyContinuousOnInterval
    · filter_upwards [show ∀ᵐ ξ : ℝ, ξ ≠ a by simp [ae_iff]] with ξ hξ
      rcases lt_or_gt_of_ne hξ with hlt | hgt
      · have hcg : (fun s ↦ D * η_ext s * β_ext s * deriv β_ext s) =ᶠ[𝓝 ξ]
            fun s ↦ c * (1 - β s) - deriv η s - c * η s := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
          have hs' : s < a := mem_Iio.mp hs
          simp only [η_ext, β_ext, hs', ite_true, hβ_ext_d_lt s hs']; linarith [hfi s hs']
        have hd := ((((hasDerivAt_const ξ (1 : ℝ)).sub
          (hprops.2.2 ξ hlt).2.2.2.2.1.hasDerivAt).const_mul c).sub
          (hasDerivAt_of_contDiffOn isOpen_Iio one_ne_zero hdη_C1 hlt)).sub
          ((hasDerivAt_of_contDiffOn isOpen_Iio (by norm_num) hη_C2 hlt).const_mul c)
        rw [(hd.congr_of_eventuallyEq hcg).deriv, hβ_ext_d_lt ξ hlt]
        simp only [η_ext, β_ext, hlt, ite_true]; linarith [hode_eq ξ hlt]
      · have hcg : (fun s ↦ D * η_ext s * β_ext s * deriv β_ext s) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          simp [β_ext, not_lt.mpr (mem_Ioi.mp hs).le]
        rw [hcg.deriv_eq, hβ_ext_d_gt ξ hgt]; simp [β_ext, not_lt.mpr hgt.le]
  refine ⟨η_a, η'_a, hη_a_pos, hη'_a_pos, hη_a_lim, hdη_a_lim,
    ⟨fun hw ↦ ?_, fun h ↦ (isSharpWavefront_iff.mp (hmain h).1).1⟩, hmain⟩
  have h1 := tendsto_nhds_unique hη_ext_top
    (hasRightBC_iff.mp (isWavefront_iff.mp hw).2.2.2.2.2.2.2).1
  rwa [show c - η'_a - c * η_a = 0 by
    have : c * (η_a + η'_a / c) = c * 1 := congrArg (c * ·) h1
    field_simp [hc.ne'] at this; linarith] at hflux_lim

/-- Every global wavefront with `0 < β 0` and finite threshold `waveThreshold β = t` is sharp at `0`
with `β'(t⁻) = -c / (D * η t)` and explicit exponential nutrient tail on `[t, +∞)`. -/
theorem wavefront_finite_threshold_isSharp {D c : ℝ} (hD : 0 < D) {η β : ℝ → ℝ}
    (hw : IsWavefront D c η β) (hβ0 : 0 < β 0) {t : ℝ≥0} (ht : waveThreshold β = (t : ℝ≥0∞)) :
    IsSharpWavefront D c 0 η β ∧
      Tendsto (deriv β) (𝓝[<] (t : ℝ)) (𝓝 (-c / (D * η t))) ∧
      ∀ ξ ≥ (t : ℝ),
        η ξ = η t + (deriv η t / c) * (1 - Real.exp (c * ((t : ℝ) - ξ))) ∧ β ξ = 0 := by
  have hc := wavefront_speed_pos hw; have hl1 := lemma1_wavefront hD hw hβ0
  obtain ⟨hsw, hβ_pos, hβ_lim⟩ := isSemiWavefrontNeg_ltThreshold_of_wavefront hD hw hβ0
  rw [ht, ltThresholdSet_coe] at hsw hβ_pos; rw [ht, thresholdLeftFilter_coe] at hβ_lim
  obtain ⟨_, _, _, hβ_anti, hode, hweak, _, hrbc⟩ := isWavefront_iff.mp hw
  have hη_C2 : ContDiff ℝ 2 η := contDiffOn_univ.mp (isNutrientODE_iff.mp hode).1
  have hdη_C1 : ContDiff ℝ 1 (deriv η) := ContDiff.deriv' hη_C2
  have hβ_cont : Continuous β := continuousOn_univ.mp (isBacteriaWeak_iff.mp hweak).1
  have hβ_nn : ∀ ξ, 0 ≤ β ξ := fun ξ ↦
    le_of_tendsto (hasRightBC_iff.mp hrbc).2 (eventually_atTop.mpr ⟨ξ, fun _ hs ↦ hβ_anti hs⟩)
  have hβ_zero : ∀ ξ ≥ (t : ℝ), β ξ = 0 := fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim
    (fun h ↦ h ▸ apply_waveThreshold_eq_zero ht hβ_cont.continuousAt hβ0 hβ_cont.continuousAt
      (hβ_nn t)) (fun h ↦ eq_zero_of_gt_waveThreshold ht h (hβ_nn ξ))
  have hflux0 : Tendsto (fun ξ ↦ D * η ξ * β ξ * deriv β ξ) (𝓝[<] (t : ℝ)) (𝓝 0) := by
    have hprod :=
      ((hη_C2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul D).mul
        (show Tendsto (fun ξ ↦ β ξ * deriv β ξ) (𝓝[<] (t : ℝ)) (𝓝 0) by
          simpa only [ht, thresholdLeftFilter_coe] using hl1.2.2.1.2)
    simp only [mul_zero] at hprod; exact hprod.congr fun _ ↦ by ring
  obtain ⟨η_t, η'_t, _, _, hη_t_lim, hdη_t_lim, _, hsharp_ext⟩ :=
    semiWavefront_finite_extension_iff hD hc hsw hβ_pos hβ_lim
  have hη_t_eq : η_t = η t := tendsto_nhds_unique hη_t_lim
    (hη_C2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hdη_t_eq : η'_t = deriv η t := tendsto_nhds_unique hdη_t_lim
    ((hη_C2.continuous_deriv (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hη_tail : ∀ ξ ≥ (t : ℝ),
      η ξ = η t + (deriv η t / c) * (1 - Real.exp (c * ((t : ℝ) - ξ))) := fun ξ hξ ↦ by
    let g : ℝ → ℝ := fun s ↦ deriv η s * Real.exp (c * s)
    have hg_const : ∀ s ≥ (t : ℝ), g s = g t := fun s hs ↦
      (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ rfl) fun hlt ↦ by
        obtain ⟨u, _, hmvt⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
          (hdη_C1.continuous.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
          fun u hu ↦ (((hdη_C1.differentiable one_ne_zero).differentiableAt (x := u)).hasDerivAt.mul
            (hasDerivAt_exp_mul c u)).congr_deriv (by
              have hode_u := (isNutrientODE_iff.mp hode).2 u (mem_univ u)
              simp only [derivWithin_univ, hβ_zero u hu.1.le, mul_zero, sub_zero] at hode_u
              linear_combination Real.exp (c * u) * hode_u)
        linarith [(div_eq_zero_iff.mp hmvt.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
    have hdη_eq : ∀ s ≥ (t : ℝ), deriv η s = deriv η t * Real.exp (c * ((t : ℝ) - s)) :=
      fun s hs ↦ by
        rw [← mul_left_inj' (Real.exp_pos (c * s)).ne']
        exact (hg_const s hs).trans (by dsimp [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ η s - (deriv η t / c) * (1 - Real.exp (c * ((t : ℝ) - s)))) (a := (t : ℝ))
      (b := ξ) (f' := fun _ ↦ 0) (fun s hs ↦
        (((hη_C2.differentiable (by norm_num)).differentiableAt (x := s)).hasDerivAt.sub
          (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_exp_mul_sub c t s)).const_mul
            (deriv η t / c))).congr_deriv (by
              rw [Set.uIcc_of_le hξ] at hs; rw [hdη_eq s hs.1]; field_simp [hc.ne']; ring))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, sub_self, mul_zero, Real.exp_zero] at hftc; linarith
  obtain ⟨hsh, hlim⟩ := hsharp_ext hflux0
  rw [show (fun ξ ↦ if ξ < (t : ℝ) then η ξ else
        η_t + (η'_t / c) * (1 - Real.exp (c * ((t : ℝ) - ξ)))) = η from funext fun ξ ↦ by
      by_cases hlt : ξ < (t : ℝ)
      · simp [hlt]
      · simp only [hlt, ite_false, hη_t_eq, hdη_t_eq]; exact (hη_tail ξ (not_lt.mp hlt)).symm,
    show (fun ξ ↦ if ξ < (t : ℝ) then β ξ else 0) = β from funext fun ξ ↦ by
      by_cases hlt : ξ < (t : ℝ)
      · simp [hlt]
      · simp only [hlt, ite_false]; exact (hβ_zero ξ (not_lt.mp hlt)).symm] at hsh
  exact ⟨hsh, hη_t_eq ▸ hlim, fun ξ hξ ↦ ⟨hη_tail ξ hξ, hβ_zero ξ hξ⟩⟩

end ThresholdRegularity

end Papers.arxiv_2407_10218
