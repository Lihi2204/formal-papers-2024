module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.LaplaceBounded

import PaperLib.Analysis.Complex.SlitPlaneHyperbolic
import PaperLib.Analysis.LaplaceTransform.BromwichDelay
import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.LaplaceTransform.BromwichParam
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bromwich Left-Interval Kernel Engine for Bounded-Interval WR (`arXiv:2408.11171v1`)

Provides the generic left-interval Bromwich Laplace-inversion kernel, slice-regularity,
PDE-annihilation, spatial reflection (`reflectOrigin`), and multiplier bounds (`DispSpec`,
`CoeffSpec`, `leftBVP`) used in `LaplaceBoundedExistence` to construct nontrivial witnesses for
Theorems 3–6.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter LaplaceTransform MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Shared Bromwich Slice, Laplace Regularity, and PDE Annihilation Helpers -/

private lemma bromwichReal_slice_props {σ₀ σ s : ℝ} {H : ℂ → ℂ}
    (hH : HasHalfPlaneDecay σ₀ 0 H) (hσ : σ₀ < σ) (hs : σ + 1 ≤ s) :
    ContinuousOn (bromwichHalfPlaneReal σ H) (Ici 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖bromwichHalfPlaneReal σ H t‖) (Ioi 0) ∧
    Tendsto (fun t ↦ Real.exp (-(s * t)) * bromwichHalfPlaneReal σ H t) atTop (𝓝 0) := by
  have hcont := continuous_bromwichHalfPlaneReal hH hσ
  obtain ⟨C, hC, hbd⟩ := exists_norm_bromwichHalfPlane_le_mul_exp hH hσ
  have hle : ∀ t ≥ 0, |Real.exp (-(s * t)) * bromwichHalfPlaneReal σ H t| ≤ C * Real.exp (-t) :=
    fun t ht ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := (Complex.abs_re_le_norm _).trans (hbd t)
      have hexp : Real.exp (-(s * t)) * Real.exp (σ * t) ≤ Real.exp (-t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-(s * t)) * |bromwichHalfPlaneReal σ H t|
          ≤ Real.exp (-(s * t)) * (C * Real.exp (σ * t)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = C * (Real.exp (-(s * t)) * Real.exp (σ * t)) := by ring
        _ ≤ C * Real.exp (-t) := mul_le_mul_of_nonneg_left hexp hC
  have hint : IntegrableOn
      (fun t ↦ Real.exp (-(s * t)) * ‖bromwichHalfPlaneReal σ H t‖) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable
        (fun t ↦ Real.exp (-(s * t)) * ‖bromwichHalfPlaneReal σ H t‖)
        (volume.restrict (Ioi 0)) :=
      (((continuous_const.mul continuous_id).neg.rexp.continuousOn).mul
        hcont.norm.continuousOn).aestronglyMeasurable measurableSet_Ioi
    refine ((exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, neg_one_mul]
      using hle t (le_of_lt (mem_Ioi.mp ht))
  have htend :
      Tendsto (fun t ↦ Real.exp (-(s * t)) * bromwichHalfPlaneReal σ H t) atTop (𝓝 0) := by
    have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (abs_le.mp (hle t ht)).1)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (abs_le.mp (hle t ht)).2)
  exact ⟨hcont.continuousOn, hint, htend⟩

private lemma laplaceTransform_bromwichReal_of_conj {σ₀ σ s : ℝ} {H : ℂ → ℂ}
    (hH : HasHalfPlaneDecay σ₀ 0 H) (hσ : σ₀ < σ) (hs : σ < s)
    (hconj : ∀ z : ℂ, σ₀ < z.re → H (star z) = star (H z)) :
    laplaceTransform (bromwichHalfPlaneReal σ H) (s : ℂ) = H (s : ℂ) := by
  have hs₀ : σ₀ < s := hσ.trans hs
  rw [laplaceTransform_ofReal, realLaplaceTransform_def,
    integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hH hσ hs₀]
  have hstar : star (H (s : ℂ)) = H (s : ℂ) := by
    simpa only [Complex.star_def,
      Complex.conj_ofReal] using (hconj (s : ℂ) (by simpa using hs₀)).symm
  have him : (H (s : ℂ)).im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext rfl (by simp [him])

private lemma spatialDeriv_bromwich {σ : ℝ} {U : Set ℝ} {F F' : ℂ → ℝ → ℂ} (hU : IsOpen U)
    (hparam : HasParamVerticalDecay σ U 2 F)
    (hode1 : ∀ y : ℝ, ∀ x ∈ U,
      iteratedDeriv 1 (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x =
        F' ((σ : ℂ) + (y : ℂ) * Complex.I) x)
    {x : ℝ} (hx : x ∈ U) (t : ℝ) :
    spatialDeriv (fun u r ↦ bromwichHalfPlaneReal σ (fun z ↦ F z u) r) x t =
      bromwichHalfPlaneReal σ (fun z ↦ F' z x) t := by
  have hit := iteratedDeriv_bromwichHalfPlaneReal_param hU hparam (k := 1) (by omega) (t := t) hx
  rw [iteratedDeriv_one] at hit; rw [spatialDeriv_apply]
  exact hit.trans (congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ hode1 y x hx))

private lemma spatialDeriv2_bromwich {σ : ℝ} {U : Set ℝ} {F F'' : ℂ → ℝ → ℂ} (hU : IsOpen U)
    (hparam : HasParamVerticalDecay σ U 2 F)
    (hode2 : ∀ y : ℝ, ∀ x ∈ U,
      iteratedDeriv 2 (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x =
        F'' ((σ : ℂ) + (y : ℂ) * Complex.I) x)
    {x : ℝ} (hx : x ∈ U) (t : ℝ) :
    spatialDeriv2 (fun u r ↦ bromwichHalfPlaneReal σ (fun z ↦ F z u) r) x t =
      bromwichHalfPlaneReal σ (fun z ↦ F'' z x) t := by
  have hit := iteratedDeriv_bromwichHalfPlaneReal_param hU hparam (k := 2) le_rfl (t := t) hx
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hit; rw [spatialDeriv2_apply]
  refine hit.trans (congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_))
  simpa only [iteratedDeriv_succ, iteratedDeriv_one] using hode2 y x hx

private lemma hasIntervalLaplaceReg_bromwich {p q σ₀ σ s : ℝ} {U : Set ℝ}
    {F F' F'' : ℂ → ℝ → ℂ} {F_bd : ℂ → ℂ}
    (h0 : (0 : ℝ) ∈ Icc p q) (hσ : σ₀ < σ) (hs : σ + 1 ≤ s)
    (hU : IsOpen U) (hIU : Ioo p q ⊆ U) (hparam : HasParamVerticalDecay σ U 2 F)
    (hdec_F : ∀ x ∈ Icc p q, HasHalfPlaneDecay σ₀ 5 (fun z ↦ F z x))
    (hdec_F' : ∀ x ∈ Ioo p q, HasHalfPlaneDecay σ₀ 4 (fun z ↦ F' z x))
    (hdec_F'' : ∀ x ∈ Ioo p q, HasHalfPlaneDecay σ₀ 3 (fun z ↦ F'' z x))
    (hdec_bd : HasHalfPlaneDecay σ₀ 4 F_bd)
    (hconj_F : ∀ x ∈ Icc p q, ∀ z : ℂ, σ₀ < z.re → F (star z) x = star (F z x))
    (hconj_F' : ∀ x ∈ Ioo p q, ∀ z : ℂ, σ₀ < z.re → F' (star z) x = star (F' z x))
    (hconj_F'' : ∀ x ∈ Ioo p q, ∀ z : ℂ, σ₀ < z.re → F'' (star z) x = star (F'' z x))
    (hconj_bd : ∀ z : ℂ, σ₀ < z.re → F_bd (star z) = star (F_bd z))
    (hode1 : ∀ z : ℂ, σ₀ < z.re → ∀ x ∈ U, iteratedDeriv 1 (F z) x = F' z x)
    (hode2 : ∀ z : ℂ, σ₀ < z.re → ∀ x ∈ U, iteratedDeriv 2 (F z) x = F'' z x)
    (hF_d1 : ∀ x : ℝ, HasDerivAt (F (s : ℂ)) (F' (s : ℂ) x) x)
    (hF_d2 : ∀ x : ℝ, HasDerivAt (F' (s : ℂ)) (F'' (s : ℂ) x) x)
    (hF_bd_eq : F' (s : ℂ) 0 = F_bd (s : ℂ))
    (hbd_time : ∀ t : ℝ, boundarySpatialDeriv
      (fun x r ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) r) (Icc p q) 0 t =
      bromwichHalfPlaneReal σ F_bd t) :
    HasIntervalLaplaceReg p q s (fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t) := by
  let u : ℝ → ℝ → ℝ := fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t
  have hσs : σ < s := by linarith
  have hlap_F : ∀ x ∈ Icc p q, laplaceTransform (u x) (s : ℂ) = F (s : ℂ) x := fun x hx ↦
    laplaceTransform_bromwichReal_of_conj ((hdec_F x hx).mono_order (Nat.zero_le 5)) hσ hσs
      (hconj_F x hx)
  have hlap_F' : ∀ x ∈ Ioo p q, laplaceTransform (spatialDeriv u x) (s : ℂ) = F' (s : ℂ) x :=
    fun x hx ↦ by
      rw [show spatialDeriv u x = bromwichHalfPlaneReal σ (fun z ↦ F' z x) from funext fun t ↦
        spatialDeriv_bromwich hU hparam (fun y x hxU ↦ hode1 _ (by simp [hσ]) x hxU) (hIU hx) t]
      exact laplaceTransform_bromwichReal_of_conj ((hdec_F' x hx).mono_order (Nat.zero_le 4))
        hσ hσs (hconj_F' x hx)
  have hlap_F'' : ∀ x ∈ Ioo p q, laplaceTransform (spatialDeriv2 u x) (s : ℂ) = F'' (s : ℂ) x :=
    fun x hx ↦ by
      rw [show spatialDeriv2 u x = bromwichHalfPlaneReal σ (fun z ↦ F'' z x) from funext fun t ↦
        spatialDeriv2_bromwich hU hparam (fun y x hxU ↦ hode2 _ (by simp [hσ]) x hxU) (hIU hx) t]
      exact laplaceTransform_bromwichReal_of_conj ((hdec_F'' x hx).mono_order (Nat.zero_le 3))
        hσ hσs (hconj_F'' x hx)
  have hbd_eq : boundarySpatialDeriv u (Icc p q) 0 = bromwichHalfPlaneReal σ F_bd :=
    funext hbd_time
  have hlap_bd : laplaceTransform (boundarySpatialDeriv u (Icc p q) 0) (s : ℂ) = F_bd (s : ℂ) := by
    rw [hbd_eq]
    exact laplaceTransform_bromwichReal_of_conj (hdec_bd.mono_order (Nat.zero_le 4)) hσ hσs hconj_bd
  have hbd_sl := bromwichReal_slice_props (hdec_bd.mono_order (Nat.zero_le 4)) hσ hs
  rw [hasIntervalLaplaceReg_iff]
  refine ⟨fun x hx ↦ ?_, ⟨hbd_eq ▸ hbd_sl.1.mono Ioi_subset_Ici_self, hbd_eq ▸ hbd_sl.2.1⟩,
    ContinuousOn.congr (fun x _ ↦ (hF_d1 x).continuousAt.continuousWithinAt) hlap_F,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have h := bromwichReal_slice_props ((hdec_F x hx).mono_order (Nat.zero_le 5)) hσ hs
    exact ⟨h.1, h.2.1⟩
  · rw [hlap_F' x hx]
    exact (hF_d1 x).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hlap_F y (Ioo_subset_Icc_self hy))
  · rw [hlap_F'' x hx]
    exact (hF_d2 x).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hlap_F' y hy)
  · rw [hlap_bd, ← hF_bd_eq]
    exact (hF_d1 0).hasDerivWithinAt.congr hlap_F (hlap_F 0 h0)

/-- Slice regularity of a Bromwich Laplace-inversion function for hyperbolic delay PDEs. -/
lemma hasHyperbolicSliceReg_bromwich {p q σ₀ σ s : ℝ} {U : Set ℝ}
    {F F'' : ℂ → ℝ → ℂ} (hσ : σ₀ < σ) (hs : σ + 1 ≤ s)
    (hU : IsOpen U) (hIU : Ioo p q ⊆ U) (hparam : HasParamVerticalDecay σ U 2 F)
    (hdec_F : ∀ x ∈ Ioo p q, HasHalfPlaneDecay σ₀ 5 (fun z ↦ F z x))
    (hdec_F'' : ∀ x ∈ Ioo p q, HasHalfPlaneDecay σ₀ 3 (fun z ↦ F'' z x))
    (hode2 : ∀ z : ℂ, σ₀ < z.re → ∀ x ∈ U, iteratedDeriv 2 (F z) x = F'' z x) :
    HasHyperbolicSliceReg p q s (fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t) := by
  let u : ℝ → ℝ → ℝ := fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t
  rw [hasHyperbolicSliceReg_iff]; intro x hx
  have hF5 := hdec_F x hx
  have htime_fn : timeDeriv u x = bromwichHalfPlaneReal σ (fun z ↦ z * F z x) := by
    ext t
    simpa only [timeDeriv_apply, iteratedDeriv_one, pow_one] using
      iteratedDeriv_bromwichHalfPlaneReal (hF5.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
  have htime2_fn : timeDeriv2 u x = bromwichHalfPlaneReal σ (fun z ↦ z ^ 2 * F z x) := by
    ext t
    simpa only [timeDeriv2_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_bromwichHalfPlaneReal (hF5.mono_order (by omega : 2 ≤ 5)) hσ le_rfl t
  have hspace2_fn : spatialDeriv2 u x = bromwichHalfPlaneReal σ (fun z ↦ F'' z x) := funext fun t ↦
    spatialDeriv2_bromwich hU hparam (fun y x hxU ↦ hode2 _ (by simp [hσ]) x hxU) (hIU hx) t
  have ht_sl := bromwichReal_slice_props (hF5.mul_id.mono_order (Nat.zero_le 4)) hσ hs
  have hF_sl := bromwichReal_slice_props (hF5.mono_order (Nat.zero_le 5)) hσ hs
  have ht2_sl := bromwichReal_slice_props ((hF5.mono_order (by omega : 0 + 2 ≤ 5)).pow_mul) hσ hs
  have hsp2_sl := bromwichReal_slice_props ((hdec_F'' x hx).mono_order (Nat.zero_le 3)) hσ hs
  refine ⟨htime_fn ▸ ht_sl.1, fun t _ ↦ ?_, fun t _ ↦ ?_,
    hspace2_fn ▸ hsp2_sl.1.mono Ioi_subset_Ici_self,
    htime_fn ▸ ht_sl.2.1, htime2_fn ▸ ht2_sl.2.1, hspace2_fn ▸ hsp2_sl.2.1,
    hF_sl.2.2, htime_fn ▸ ht_sl.2.2⟩
  · simpa only [timeDeriv_apply] using
      ((contDiff_bromwichHalfPlaneReal hF5 hσ).differentiable (by norm_num) t).hasDerivAt
  · have hd := ((contDiff_bromwichHalfPlaneReal hF5.mul_id hσ).differentiable
      (by norm_num) t).hasDerivAt
    have hit := iteratedDeriv_bromwichHalfPlaneReal (hF5.mono_order (by omega : 2 ≤ 5)) hσ le_rfl t
    rw [htime2_fn, ← hit, iteratedDeriv_succ, iteratedDeriv_one]
    have hdu : timeDeriv u x = deriv (u x) := by ext s; exact timeDeriv_apply u x s
    rw [hdu]
    have hdx_eq : deriv (u x) = bromwichHalfPlaneReal σ (fun z ↦ z * F z x) := by
      rw [← hdu]; exact htime_fn
    rw [hdx_eq]
    exact hd

/-- Slice regularity of a Bromwich Laplace-inversion function for neutral delay PDEs. -/
lemma hasNeutralSliceReg_bromwich {p q σ₀ σ s : ℝ} {U : Set ℝ}
    {F F'' : ℂ → ℝ → ℂ} (hσ : σ₀ < σ) (hs : σ + 1 ≤ s)
    (hU : IsOpen U) (hIU : Ioo p q ⊆ U) (hparam : HasParamVerticalDecay σ U 2 F)
    (hdec_F : ∀ x ∈ Ioo p q, HasHalfPlaneDecay σ₀ 5 (fun z ↦ F z x))
    (hdec_F'' : ∀ x ∈ Ioo p q, HasHalfPlaneDecay σ₀ 3 (fun z ↦ F'' z x))
    (hode2 : ∀ z : ℂ, σ₀ < z.re → ∀ x ∈ U, iteratedDeriv 2 (F z) x = F'' z x) :
    HasNeutralSliceReg p q s (fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t) := by
  have hh := hasHyperbolicSliceReg_bromwich hσ hs hU hIU hparam hdec_F hdec_F'' hode2
  rw [hasHyperbolicSliceReg_iff] at hh
  rw [hasNeutralSliceReg_iff]; intro x hx; obtain ⟨_, h1, _, h3, h4, _, h6, h7, _⟩ := hh x hx
  exact ⟨h1, h3, h4, h6, h7⟩

/-- Annihilation of `hyperbolicDelayOp` by a Bromwich integral of a dispersion ODE solution. -/
lemma hyperbolicDelayOp_bromwich_eq_zero {c lam τ σ₀ σ : ℝ} {U : Set ℝ}
    {F : ℂ → ℝ → ℂ} (hc : c ≠ 0) (hτ : 0 ≤ τ) (hσ : σ₀ < σ) (hσ_nz : 0 < σ)
    (hU : IsOpen U) (hparam : HasParamVerticalDecay σ U 2 F)
    (hode2 : ∀ z : ℂ, σ₀ < z.re → ∀ x ∈ U,
      iteratedDeriv 2 (F z) x = hyperbolicDispersion c lam τ z ^ 2 * F z x)
    {x : ℝ} (hx : x ∈ U) (hdec_F : HasHalfPlaneDecay σ₀ 5 (fun z ↦ F z x))
    (hdec_F'' : HasHalfPlaneDecay σ₀ 3
      (fun z ↦ hyperbolicDispersion c lam τ z ^ 2 * F z x)) (t : ℝ) :
    hyperbolicDelayOp c lam τ (fun x r ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) r) x t = 0 := by
  let disp := hyperbolicDispersion c lam τ
  let u : ℝ → ℝ → ℝ := fun y r ↦ bromwichHalfPlaneReal σ (fun z ↦ F z y) r
  have hF0 := hdec_F.mono_order (Nat.zero_le 5)
  have hz2F0 : HasHalfPlaneDecay σ₀ 0 (fun z ↦ z ^ 2 * F z x) :=
    (hdec_F.mono_order (by omega : 0 + 2 ≤ 5)).pow_mul
  have hF''0 := hdec_F''.mono_order (Nat.zero_le 3)
  have ht2 : timeDeriv2 u x t = bromwichHalfPlaneReal σ (fun z ↦ z ^ 2 * F z x) t := by
    simpa only [timeDeriv2_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_bromwichHalfPlaneReal (hdec_F.mono_order (by omega : 2 ≤ 5)) hσ le_rfl t
  have hx2 : spatialDeriv2 u x t = bromwichHalfPlaneReal σ (fun z ↦ disp z ^ 2 * F z x) t := by
    have hit := iteratedDeriv_bromwichHalfPlaneReal_param hU hparam (k := 2) le_rfl (t := t) hx
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hit
    rw [spatialDeriv2_apply, hit, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr t fun y ↦ ?_)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hode2' := hode2 ((σ : ℂ) + (y : ℂ) * Complex.I) (by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hσ) x hx
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hode2'
  have hdel : bromwichHalfPlaneReal σ (fun z ↦ F z x) (t - τ) =
      bromwichHalfPlaneReal σ (fun z ↦ Complex.exp (-z * (τ : ℂ)) * F z x) t :=
    (bromwichHalfPlaneReal_sub_delay hF0 hσ hτ t).symm
  rw [hyperbolicDelayOp_apply, ht2, hx2, hdel,
    ← bromwichHalfPlaneReal_ofReal_mul σ (c ^ 2), ← bromwichHalfPlaneReal_ofReal_mul σ lam,
    ← bromwichHalfPlaneReal_sub t hz2F0 (hF''0.const_mul _) hσ,
    ← bromwichHalfPlaneReal_sub t (hz2F0.sub (hF''0.const_mul _))
      ((hF0.cexp_neg_mul hτ).const_mul _) hσ,
    bromwichHalfPlaneReal_def, bromwichHalfPlane_congr t (G := fun _ ↦ 0) fun y ↦ ?_,
    bromwichHalfPlane_zero, Complex.zero_re]
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hz : z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp only [z, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.zero_re] at hre; linarith
  have hsq := hyperbolicDispersion_sq hc lam τ hz
  rw [show (-z * (τ : ℂ)) = -(τ : ℂ) * z by ring]; push_cast; linear_combination -F z x * hsq

/-- Annihilation of `neutralDelayOp` by a Bromwich integral of a dispersion ODE solution. -/
lemma neutralDelayOp_bromwich_eq_zero {μ c r d τ σ₀ σ : ℝ} {U : Set ℝ}
    {F : ℂ → ℝ → ℂ} (hμ : μ ≠ 0) (hτ : 0 ≤ τ) (hσ : σ₀ < σ)
    (hden : ∀ y : ℝ,
      1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0)
    (hU : IsOpen U) (hparam : HasParamVerticalDecay σ U 2 F)
    (hode2 : ∀ z : ℂ, σ₀ < z.re → ∀ x ∈ U,
      iteratedDeriv 2 (F z) x = neutralDispersion μ c r d τ z ^ 2 * F z x)
    {x : ℝ} (hx : x ∈ U) (hdec_F : HasHalfPlaneDecay σ₀ 5 (fun z ↦ F z x))
    (hdec_F'' : HasHalfPlaneDecay σ₀ 3
      (fun z ↦ neutralDispersion μ c r d τ z ^ 2 * F z x)) (t : ℝ) :
    neutralDelayOp μ c r d τ (fun x r ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) r) x t = 0 := by
  let α := neutralDispersion μ c r d τ
  let u : ℝ → ℝ → ℝ := fun y s ↦ bromwichHalfPlaneReal σ (fun z ↦ F z y) s
  have hF0 := hdec_F.mono_order (Nat.zero_le 5)
  have hzF0 := (hdec_F.mono_order (by omega : 1 ≤ 5)).mul_id
  have hα2F0 := hdec_F''.mono_order (Nat.zero_le 3)
  have hd_α2F0 := hα2F0.cexp_neg_mul hτ
  have hd_F0 := hF0.cexp_neg_mul hτ
  have ht_eq : timeDeriv u x t = bromwichHalfPlaneReal σ (fun z ↦ z * F z x) t := by
    rw [timeDeriv_apply]
    simpa only [iteratedDeriv_one, pow_one] using
      iteratedDeriv_bromwichHalfPlaneReal (hdec_F.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
  have hxx_eq (s : ℝ) : spatialDeriv2 u x s =
    bromwichHalfPlaneReal σ (fun z ↦ α z ^ 2 * F z x) s := by
    have hit := iteratedDeriv_bromwichHalfPlaneReal_param hU hparam (k := 2) le_rfl (t := s) hx
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hit
    rw [spatialDeriv2_apply, hit, bromwichHalfPlaneReal_def]
    refine congrArg Complex.re (bromwichHalfPlane_congr s fun y ↦ ?_)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hode2' := hode2 ((σ : ℂ) + (y : ℂ) * Complex.I) (by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hσ) x hx
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hode2'
  rw [neutralDelayOp_apply, ht_eq, hxx_eq t, hxx_eq (t - τ),
    show bromwichHalfPlaneReal σ (fun z ↦ α z ^ 2 * F z x) (t - τ) = bromwichHalfPlaneReal σ
      (fun z ↦ Complex.exp (-z * (τ : ℂ)) * (α z ^ 2 * F z x)) t from
      (bromwichHalfPlaneReal_sub_delay hα2F0 hσ hτ t).symm,
    show bromwichHalfPlaneReal σ (fun z ↦ F z x) (t - τ) =
      bromwichHalfPlaneReal σ (fun z ↦ Complex.exp (-z * (τ : ℂ)) * F z x) t
      from (bromwichHalfPlaneReal_sub_delay hF0 hσ hτ t).symm,
    ← bromwichHalfPlaneReal_ofReal_mul, ← bromwichHalfPlaneReal_ofReal_mul,
    ← bromwichHalfPlaneReal_ofReal_mul, ← bromwichHalfPlaneReal_ofReal_mul,
    ← bromwichHalfPlaneReal_sub t hzF0 (hα2F0.const_mul _) hσ,
    ← bromwichHalfPlaneReal_sub t (hzF0.sub (hα2F0.const_mul _)) (hd_α2F0.const_mul _) hσ,
    ← bromwichHalfPlaneReal_sub t ((hzF0.sub (hα2F0.const_mul _)).sub (hd_α2F0.const_mul _))
      (hF0.const_mul _) hσ,
    ← bromwichHalfPlaneReal_sub t
      (((hzF0.sub (hα2F0.const_mul _)).sub (hd_α2F0.const_mul _)).sub (hF0.const_mul _))
      (hd_F0.const_mul _) hσ,
    bromwichHalfPlaneReal_def, bromwichHalfPlane_congr t (G := fun _ ↦ 0) fun y ↦ ?_,
    bromwichHalfPlane_zero, Complex.zero_re]
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hsq := neutralDispersion_sq hμ c r d τ (hden y)
  rw [show (-z * (τ : ℂ)) = -(τ : ℂ) * z by ring]; push_cast; linear_combination -F z x * hsq

/-! ### 2. Spatial Reflection Transfer Lemmas (`reflectOrigin`) -/

private lemma hasIntervalLaplaceReg_reflectOrigin {b s : ℝ} {u : ℝ → ℝ → ℝ}
    (_hb : 0 < b) (hreg : HasIntervalLaplaceReg (-b) 0 s u) :
    HasIntervalLaplaceReg 0 b s (reflectOrigin u) := by
  rw [hasIntervalLaplaceReg_iff] at hreg ⊢
  rcases hreg with ⟨hslice, hbd, hcont, hdx, hdxx, hbd_hat⟩
  have hrefl_slice : ∀ x, reflectOrigin u x = u (-x) := fun x ↦ funext (reflectOrigin_apply u x)
  have hneg_bd : boundarySpatialDeriv (reflectOrigin u) (Icc 0 b) 0 =
      fun t ↦ -boundarySpatialDeriv u (Icc (-b) 0) 0 t :=
    funext (boundarySpatialDeriv_Icc_right_reflectOrigin b u)
  have hlap_neg (f : ℝ →
    ℝ) : laplaceTransform (fun t ↦ -f t) (s : ℂ) = -laplaceTransform f (s : ℂ) := by
    rw [laplaceTransform_def, laplaceTransform_def, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  have hneg_d (y : ℝ) : HasDerivAt (fun z : ℝ ↦ -z) (-1) y :=
    ((hasDerivAt_id' y).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hmem {x : ℝ} (hx : x ∈ Ioo 0 b) : -x ∈ Ioo (-b) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have heq : (fun x ↦ laplaceTransform (reflectOrigin u x) (s : ℂ)) =
      (fun y ↦ laplaceTransform (u y) (s : ℂ)) ∘ fun x ↦ -x :=
    funext fun x ↦ by rw [Function.comp_apply, hrefl_slice x]
  refine ⟨fun x hx ↦ by rw [hrefl_slice x]; exact hslice (-x) ⟨by linarith [hx.2],
    by linarith [hx.1]⟩,
    ⟨hneg_bd ▸ hbd.1.neg, hneg_bd ▸ hbd.2.congr_fun (fun _ _ ↦ by rw [norm_neg]) measurableSet_Ioi⟩,
    ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [heq]
    exact hcont.comp continuous_neg.continuousOn (fun x hx ↦ ⟨by linarith [hx.2],
      by linarith [hx.1]⟩)
  · rw [heq, show spatialDeriv (reflectOrigin u) x = fun t ↦ -spatialDeriv u (-x) t from
      funext (spatialDeriv_reflectOrigin u x), hlap_neg]
    simpa [Function.comp_def, neg_smul, one_smul] using (hdx (-x) (hmem hx)).scomp x (hneg_d x)
  · have hfn : (fun y ↦ laplaceTransform (spatialDeriv (reflectOrigin u) y) (s : ℂ)) =
        fun y ↦ -laplaceTransform (spatialDeriv u (-y)) (s : ℂ) := funext fun y ↦ by
      rw [show spatialDeriv (reflectOrigin u) y = fun t ↦ -spatialDeriv u (-y) t from
        funext (spatialDeriv_reflectOrigin u y), hlap_neg]
    rw [hfn, show spatialDeriv2 (reflectOrigin u) x = spatialDeriv2 u (-x) from
      funext (spatialDeriv2_reflectOrigin u x)]
    have hcomp := ((hdxx (-x) (hmem hx)).scomp x (hneg_d x)).neg
    rw [show -((fun y ↦ laplaceTransform (spatialDeriv u y) (s : ℂ)) ∘ fun x : ℝ ↦ -x) =
        fun y ↦ -laplaceTransform (spatialDeriv u (-y)) (s : ℂ) from rfl] at hcomp
    simpa [Function.comp_def, neg_smul, one_smul] using hcomp
  · rw [heq, hneg_bd, hlap_neg]
    have hbd' : HasDerivWithinAt (fun y ↦ laplaceTransform (u y) (s : ℂ))
        (laplaceTransform (boundarySpatialDeriv u (Icc (-b) 0) 0) (s : ℂ)) (Icc (-b) 0) (-0) := by
      simpa using hbd_hat
    simpa [Function.comp_def, neg_smul, one_smul] using
      hbd'.scomp 0 ((hneg_d 0).hasDerivWithinAt (s := Icc 0 b))
        (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)

/-- Origin reflection maps left hyperbolic Laplace admissibility on `[-b, 0]` to right
admissibility on `[0, b]`. -/
lemma isLaplaceAdmissibleHyperbolicRight_reflectOrigin {b c lam τ s₀ : ℝ}
    {u : ℝ → ℝ → ℝ} (hb : 0 < b) (hu : IsLaplaceAdmissibleHyperbolicLeft b c lam τ s₀ u) :
    IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (reflectOrigin u) := by
  rw [isLaplaceAdmissibleHyperbolicLeft_iff] at hu
  rw [isLaplaceAdmissibleHyperbolicRight_iff]
  rcases hu with ⟨hzero, hvel0, hpde, hout, hlap⟩
  refine ⟨fun x hx t ht ↦ ?_, fun x hx ↦ ?_,
    fun x hx t ht ↦ by rw [hyperbolicDelayOp_reflectOrigin]; exact hpde (-x) ⟨by linarith [hx.2],
      by linarith [hx.1]⟩ t ht, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rw [reflectOrigin_apply]
    exact hzero (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht
  · rw [timeDeriv_reflectOrigin]
    exact hvel0 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [reflectOrigin_apply]
    exact hout t ht
  · obtain ⟨hsl, hreg⟩ := hlap s hs
    refine ⟨?_, hasIntervalLaplaceReg_reflectOrigin hb hreg⟩
    rw [hasHyperbolicSliceReg_iff] at hsl ⊢
    intro x hx
    have hsl' := hsl (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hrefl_slice : reflectOrigin u x = u (-x) := funext (reflectOrigin_apply u x)
    have hrefl_t1 : timeDeriv (reflectOrigin u) x = timeDeriv u (-x) :=
      funext (timeDeriv_reflectOrigin u x)
    have hrefl_t2 : timeDeriv2 (reflectOrigin u) x = timeDeriv2 u (-x) :=
      funext (timeDeriv2_reflectOrigin u x)
    have hrefl_x2 : spatialDeriv2 (reflectOrigin u) x = spatialDeriv2 u (-x) :=
      funext (spatialDeriv2_reflectOrigin u x)
    rw [hrefl_slice, hrefl_t1, hrefl_t2, hrefl_x2]
    exact hsl'

/-- Origin reflection maps left neutral Laplace admissibility on `[-b, 0]` to right
admissibility on `[0, b]`. -/
lemma isLaplaceAdmissibleNeutralRight_reflectOrigin {b μ c r d τ s₀ : ℝ}
    {u : ℝ → ℝ → ℝ} (hb : 0 < b) (hu : IsLaplaceAdmissibleNeutralLeft b μ c r d τ s₀ u) :
    IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (reflectOrigin u) := by
  rw [isLaplaceAdmissibleNeutralLeft_iff] at hu
  rw [isLaplaceAdmissibleNeutralRight_iff]
  rcases hu with ⟨hzero, hpde, hout, hlap⟩
  refine ⟨fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ by rw [neutralDelayOp_reflectOrigin]; exact hpde (-x) ⟨by linarith [hx.2],
      by linarith [hx.1]⟩ t ht, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rw [reflectOrigin_apply]
    exact hzero (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht
  · rw [reflectOrigin_apply]
    exact hout t ht
  · obtain ⟨hsl, hreg⟩ := hlap s hs
    refine ⟨?_, hasIntervalLaplaceReg_reflectOrigin hb hreg⟩
    rw [hasNeutralSliceReg_iff] at hsl ⊢
    intro x hx
    have hsl' := hsl (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hrefl_slice : reflectOrigin u x = u (-x) := funext (reflectOrigin_apply u x)
    have hrefl_t1 : timeDeriv (reflectOrigin u) x = timeDeriv u (-x) :=
      funext (timeDeriv_reflectOrigin u x)
    have hrefl_x2 : spatialDeriv2 (reflectOrigin u) x = spatialDeriv2 u (-x) :=
      funext (spatialDeriv2_reflectOrigin u x)
    rw [hrefl_slice, hrefl_t1, hrefl_x2]
    exact hsl'

/-! ### 3. Generic Left-Interval Bromwich Kernel Engine on `[-L, 0]` -/

/-- Analytic half-plane, conjugation, positivity, and linear growth bounds for a dispersion
relation `disp : ℂ → ℂ`. -/
structure DispSpec (σ₀ δ_disp C_disp : ℝ) (disp : ℂ → ℂ) : Prop where
  delta_pos : 0 < δ_disp
  C_pos : 0 < C_disp
  sigma_ge : 2 ≤ σ₀
  diff : DifferentiableOn ℂ disp {z : ℂ | σ₀ < z.re}
  conj : ∀ z : ℂ, σ₀ < z.re → disp (star z) = star (disp z)
  re_ge : ∀ z : ℂ, σ₀ ≤ z.re → δ_disp ≤ (disp z).re
  norm_le : ∀ z : ℂ, σ₀ ≤ z.re → ‖disp z‖ ≤ C_disp * (1 + ‖z‖)

/-- Analytic half-plane, conjugation, and uniform vertical bound for a multiplier
`coeff : ℂ → ℂ`. -/
structure CoeffSpec (σ₀ C_c : ℝ) (coeff : ℂ → ℂ) : Prop where
  C_nonneg : 0 ≤ C_c
  diff : DifferentiableOn ℂ coeff {z : ℂ | σ₀ < z.re}
  conj : ∀ z : ℂ, σ₀ < z.re → coeff (star z) = star (coeff z)
  norm_le : ∀ z : ℂ, σ₀ ≤ z.re → ‖coeff z‖ ≤ C_c

/-- BVP denominator on `[-L, 0]`: `cosh (disp z * L)` for Neumann and
`sinh (disp z * L)` for Dirichlet. -/
@[expose] noncomputable def denomBVP (L : ℝ) (isNeu : Bool) (disp : ℂ → ℂ) (z : ℂ) : ℂ :=
  if isNeu then Complex.cosh (disp z * (L : ℂ)) else Complex.sinh (disp z * (L : ℂ))

/-- Definitional unfolding of `denomBVP`. -/
lemma denomBVP_def (L : ℝ) (isNeu : Bool) (disp : ℂ → ℂ) (z : ℂ) :
    denomBVP L isNeu disp z =
      if isNeu then Complex.cosh (disp z * (L : ℂ)) else Complex.sinh (disp z * (L : ℂ)) := rfl

/-- Left-interval Laplace-domain BVP kernel on `[-L, 0]` with boundary factor `M`. -/
@[expose] noncomputable def leftBVP (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  M z * Complex.sinh (disp z * ((x : ℂ) + (L : ℂ))) / denomBVP L isNeu disp z

/-- Definitional unfolding of `leftBVP`. -/
lemma leftBVP_def (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    leftBVP L isNeu disp M z x =
      M z * Complex.sinh (disp z * ((x : ℂ) + (L : ℂ))) / denomBVP L isNeu disp z := rfl

/-- Spatial derivative of `leftBVP` with respect to `x` on `[-L, 0]`. -/
@[expose] noncomputable def leftBVPDeriv (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ)
    (z : ℂ) (x : ℝ) : ℂ :=
  M z * disp z * Complex.cosh (disp z * ((x : ℂ) + (L : ℂ))) / denomBVP L isNeu disp z

/-- Definitional unfolding of `leftBVPDeriv`. -/
lemma leftBVPDeriv_def (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    leftBVPDeriv L isNeu disp M z x =
      M z * disp z * Complex.cosh (disp z * ((x : ℂ) + (L : ℂ))) / denomBVP L isNeu disp z := rfl

private lemma one_add_sq_le_vertical (σ y : ℝ) :
    1 + y ^ 2 ≤ (1 + ‖(σ : ℂ) + (y : ℂ) * Complex.I‖) ^ 2 := by
  have him : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
  rw [← sq_abs y]
  calc 1 + |y| ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
    _ ≤ (1 + ‖(σ : ℂ) + (y : ℂ) * Complex.I‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2

private lemma norm_bromwichOrder7Hat_zero_le {z : ℂ} (hz : 2 ≤ z.re) :
    ‖bromwichOrder7Hat 0 z‖ ≤ 128 / (1 + ‖z‖) ^ 7 := by
  have hz1 : 3 ≤ ‖z + 1‖ :=
    (show 3 ≤ (z + 1).re by simp; linarith).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hz_sub : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) (1 : ℂ)
  have h1z : 1 + ‖z‖ ≤ 2 * ‖z + 1‖ := by linarith
  change ‖1 / (z + ((0 : ℝ) : ℂ) + 1) ^ 7‖ ≤ 128 / (1 + ‖z‖) ^ 7
  rw [Complex.ofReal_zero, add_zero, one_div, norm_inv, norm_pow]
  calc (‖z + 1‖ ^ 7)⁻¹ = 128 * ((2 * ‖z + 1‖) ^ 7)⁻¹ := by rw [mul_pow, mul_inv]; ring
    _ ≤ 128 * ((1 + ‖z‖) ^ 7)⁻¹ := by gcongr
    _ = 128 / (1 + ‖z‖) ^ 7 := div_eq_mul_inv _ _

/-- Outer homogeneous Dirichlet boundary condition `leftBVP ... (-L) = 0`. -/
lemma leftBVP_outer (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) :
    leftBVP L isNeu disp M z (-L) = 0 := by simp [leftBVP]

private lemma leftBVP_hasDerivAt (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    HasDerivAt (leftBVP L isNeu disp M z) (leftBVPDeriv L isNeu disp M z x) x := by
  have harg : HasDerivAt (fun u : ℂ ↦ disp z * (u + (L : ℂ))) (disp z * 1) (x : ℂ) :=
    ((hasDerivAt_id' (x : ℂ)).add_const (L : ℂ)).const_mul (disp z)
  exact (((harg.csinh.const_mul (M z)).div_const (denomBVP L isNeu disp z)).comp_ofReal).congr_deriv
    (by simp only [leftBVPDeriv]; ring)

private lemma leftBVPDeriv_hasDerivAt (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    HasDerivAt (leftBVPDeriv L isNeu disp M z) (disp z ^ 2 * leftBVP L isNeu disp M z x) x := by
  have harg : HasDerivAt (fun u : ℂ ↦ disp z * (u + (L : ℂ))) (disp z * 1) (x : ℂ) :=
    ((hasDerivAt_id' (x : ℂ)).add_const (L : ℂ)).const_mul (disp z)
  exact (((harg.ccosh.const_mul (M z * disp z)).div_const
    (denomBVP L isNeu disp z)).comp_ofReal).congr_deriv (by simp only [leftBVP]; ring)

private lemma leftBVP_iteratedDeriv1 (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    iteratedDeriv 1 (leftBVP L isNeu disp M z) x = leftBVPDeriv L isNeu disp M z x := by
  rw [iteratedDeriv_one]; exact (leftBVP_hasDerivAt L isNeu disp M z x).deriv

/-- Second spatial derivative ODE identity `iteratedDeriv 2 (leftBVP ...) = disp^2 * leftBVP`. -/
lemma leftBVP_iteratedDeriv2 (L : ℝ) (isNeu : Bool) (disp M : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    iteratedDeriv 2 (leftBVP L isNeu disp M z) x = disp z ^ 2 * leftBVP L isNeu disp M z x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (leftBVP L isNeu disp M z) = leftBVPDeriv L isNeu disp M z from
      funext (fun u ↦ (leftBVP_hasDerivAt L isNeu disp M z u).deriv)]
  exact (leftBVPDeriv_hasDerivAt L isNeu disp M z x).deriv

/-- Nonvanishing of `sinh (disp z * L)` and `cosh (disp z * L)` on `σ₀ ≤ z.re`. -/
lemma dispSpec_sinh_cosh_ne_zero {σ₀ δ C L : ℝ} {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (hL : 0 < L) {z : ℂ} (hz : σ₀ ≤ z.re) :
    Complex.sinh (disp z * (L : ℂ)) ≠ 0 ∧ Complex.cosh (disp z * (L : ℂ)) ≠ 0 := by
  have hre : 0 < (disp z * (L : ℂ)).re := by
    rw [Complex.re_mul_ofReal]; exact mul_pos (lt_of_lt_of_le hd.delta_pos (hd.re_ge z hz)) hL
  exact ⟨Complex.sinh_ne_zero_of_re_pos hre, Complex.cosh_ne_zero_of_re_pos hre⟩

private lemma denomBVP_props {σ₀ δ C L : ℝ} (isNeu : Bool) {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (hL : 0 < L) :
    (∀ z : ℂ, σ₀ ≤ z.re → denomBVP L isNeu disp z ≠ 0) ∧
    DifferentiableOn ℂ (denomBVP L isNeu disp) {z : ℂ | σ₀ < z.re} ∧
    (∀ z : ℂ, σ₀ < z.re → denomBVP L isNeu disp (star z) = star (denomBVP L isNeu disp z)) := by
  refine ⟨fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · have hnz := dispSpec_sinh_cosh_ne_zero hd hL hz
    cases isNeu <;> [exact hnz.1; exact hnz.2]
  · cases isNeu
    · exact (hd.diff.mul_const (L : ℂ)).csinh.congr fun _ _ ↦ rfl
    · exact (hd.diff.mul_const (L : ℂ)).ccosh.congr fun _ _ ↦ rfl
  · cases isNeu <;> simp only [denomBVP, Bool.false_eq_true, ↓reduceIte]
    · conv_lhs =>
        rw [hd.conj z hz, Complex.star_def, ← Complex.conj_ofReal L,
          ← RingHom.map_mul (starRingEnd ℂ), Complex.sinh_conj, ← Complex.star_def]
    · conv_lhs =>
        rw [hd.conj z hz, Complex.star_def, ← Complex.conj_ofReal L,
          ← RingHom.map_mul (starRingEnd ℂ), Complex.cosh_conj, ← Complex.star_def]

private lemma leftBVP_uniform_bounds {σ₀ δ C_disp C_c L : ℝ} {disp coeff : ℂ → ℂ}
    (isNeu : Bool) (hd : DispSpec σ₀ δ C_disp disp) (hc : CoeffSpec σ₀ C_c coeff) (hL : 0 < L) :
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    let M_hyp : ℝ := 2 / (1 - Real.exp (-2 * (δ * L)))
    let C₀ : ℝ := C_c * 128 * M_hyp
    let C₁ : ℝ := C₀ * C_disp
    let C₂ : ℝ := C₁ * C_disp
    0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : ℂ, σ₀ ≤ z.re → ∀ x ∈ Icc (-L) 0,
        ‖leftBVP L isNeu disp M z x‖ ≤ C₀ / (1 + ‖z‖) ^ 7 ∧
        ‖leftBVPDeriv L isNeu disp M z x‖ ≤ C₁ / (1 + ‖z‖) ^ 6 ∧
        ‖disp z ^ 2 * leftBVP L isNeu disp M z x‖ ≤ C₂ / (1 + ‖z‖) ^ 5 := by
  intro M M_hyp C₀ C₁ C₂
  have hδL : 0 < δ * L := mul_pos hd.delta_pos hL
  have hM_pos : 0 < M_hyp := div_pos two_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg hc.C_nonneg (by norm_num)) hM_pos.le
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ hd.C_pos.le
  have hC₂ : 0 ≤ C₂ := mul_nonneg hC₁ hd.C_pos.le
  refine ⟨hC₀, hC₁, hC₂, fun z hz x hx ↦ ?_⟩
  have hω_re := hd.re_ge z hz
  have hωL : δ * L ≤ (disp z).re * L := mul_le_mul_of_nonneg_right hω_re hL.le
  have hexp1 : Real.exp (-((disp z).re * (L - (x + L)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hd.delta_pos.le.trans hω_re)
      (by linarith [hx.2])))
  have hM_bd : ‖M z‖ ≤ (C_c * 128) / (1 + ‖z‖) ^ 7 := by
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul (hc.norm_le z hz) (norm_bromwichOrder7Hat_zero_le (hd.sigma_ge.trans hz))
      (norm_nonneg _) hc.C_nonneg
  have hratio_sh : ‖Complex.sinh (disp z * ((x : ℂ) + (L : ℂ))) / denomBVP L isNeu disp z‖ ≤
    M_hyp := by
    rw [← Complex.ofReal_add]
    cases isNeu <;> simp only [denomBVP, Bool.false_eq_true, ↓reduceIte]
    · exact (Complex.norm_sinh_div_sinh_le_of_re_ge hδL (by linarith [hx.1]) (by linarith [hx.2])
        hωL).trans (mul_le_of_le_one_right hM_pos.le hexp1)
    · exact (Complex.norm_sinh_div_cosh_le_of_re_ge hδL (by linarith [hx.1]) (by linarith [hx.2])
        hωL).trans (mul_le_of_le_one_right hM_pos.le hexp1)
  have hratio_ch : ‖Complex.cosh (disp z * ((x : ℂ) + (L : ℂ))) / denomBVP L isNeu disp z‖ ≤
    M_hyp := by
    rw [← Complex.ofReal_add]
    cases isNeu <;> simp only [denomBVP, Bool.false_eq_true, ↓reduceIte]
    · exact (Complex.norm_cosh_div_sinh_le_of_re_ge hδL (by linarith [hx.1]) (by linarith [hx.2])
        hωL).trans (mul_le_of_le_one_right hM_pos.le hexp1)
    · exact (Complex.norm_cosh_div_cosh_le_of_re_ge hδL (by linarith [hx.1]) (by linarith [hx.2])
        hωL).trans (mul_le_of_le_one_right hM_pos.le hexp1)
  have h1z : 0 < 1 + ‖z‖ := by positivity
  have hω_n := hd.norm_le z hz
  have hCc_nonneg : 0 ≤ C_c := hc.C_nonneg
  have hCdisp_pos : 0 < C_disp := hd.C_pos
  have hb0 : ‖leftBVP L isNeu disp M z x‖ ≤ C₀ / (1 + ‖z‖) ^ 7 := by
    rw [leftBVP, mul_div_assoc, norm_mul]
    exact (mul_le_mul hM_bd hratio_sh (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp [C₀]; ring)
  have hb1 : ‖leftBVPDeriv L isNeu disp M z x‖ ≤ C₁ / (1 + ‖z‖) ^ 6 := by
    rw [leftBVPDeriv, mul_div_assoc, norm_mul, norm_mul]
    have hm1 : ‖M z‖ * ‖disp z‖ ≤ (C_c * 128 * C_disp) / (1 + ‖z‖) ^ 6 := by
      calc ‖M z‖ * ‖disp z‖
          ≤ ((C_c * 128) / (1 + ‖z‖) ^ 7) * (C_disp * (1 + ‖z‖)) :=
            mul_le_mul hM_bd hω_n (norm_nonneg _) (by positivity)
        _ = (C_c * 128 * C_disp) / (1 + ‖z‖) ^ 6 := by
            rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) * (1 + ‖z‖) ^ 6 by ring]; field_simp [h1z.ne']
    exact (mul_le_mul hm1 hratio_ch (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp [C₁, C₀]; ring)
  have hb2 : ‖disp z ^ 2 * leftBVP L isNeu disp M z x‖ ≤ C₂ / (1 + ‖z‖) ^ 5 := by
    rw [norm_mul, norm_pow]
    have hω2 : ‖disp z‖ ^ 2 ≤ C_disp ^ 2 * (1 + ‖z‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hω_n 2).trans_eq (by ring)
    calc ‖disp z‖ ^ 2 * ‖leftBVP L isNeu disp M z x‖
        ≤ (C_disp ^ 2 * (1 + ‖z‖) ^ 2) * (C₀ / (1 + ‖z‖) ^ 7) :=
          mul_le_mul hω2 hb0 (norm_nonneg _) (by positivity)
      _ = C₂ / (1 + ‖z‖) ^ 5 := by
          rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 5 by ring]
          dsimp [C₂, C₁]; field_simp [h1z.ne']
  exact ⟨hb0, hb1, hb2⟩

private lemma leftBVP_diff_and_conj {σ₀ δ C_disp C_c L : ℝ} {disp coeff : ℂ → ℂ}
    (isNeu : Bool) (hd : DispSpec σ₀ δ C_disp disp) (hc : CoeffSpec σ₀ C_c coeff) (hL : 0 < L)
    (x : ℝ) :
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    DifferentiableOn ℂ (fun z ↦ leftBVP L isNeu disp M z x) {z : ℂ | σ₀ < z.re} ∧
    DifferentiableOn ℂ (fun z ↦ leftBVPDeriv L isNeu disp M z x) {z : ℂ | σ₀ < z.re} ∧
    (∀ z : ℂ, σ₀ < z.re → leftBVP L isNeu disp M (star z) x =
      star (leftBVP L isNeu disp M z x)) ∧
    (∀ z : ℂ, σ₀ < z.re → leftBVPDeriv L isNeu disp M (star z) x =
      star (leftBVPDeriv L isNeu disp M z x)) := by
  intro M
  have hhat_diff : DifferentiableOn ℂ (bromwichOrder7Hat 0) {z : ℂ | σ₀ < z.re} :=
    ((hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
      (by linarith [hd.sigma_ge] : -((0 : ℝ) + 1 / 2) ≤ σ₀)).1
  have hd_M : DifferentiableOn ℂ M {z : ℂ | σ₀ < z.re} := hc.diff.mul hhat_diff
  obtain ⟨hden_nz, hden_diff, hden_conj⟩ := denomBVP_props isNeu hd hL
  refine ⟨(hd_M.mul ((hd.diff.mul_const _).csinh)).div hden_diff
      (fun z hz ↦ hden_nz z (mem_ofPred_eq.mp hz).le),
    ((hd_M.mul hd.diff).mul ((hd.diff.mul_const _).ccosh)).div hden_diff
      (fun z hz ↦ hden_nz z (mem_ofPred_eq.mp hz).le),
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  all_goals
    have hM : M (star z) = star (M z) := by
      change coeff (star z) * bromwichOrder7Hat 0 (star z) =
        star (coeff z * bromwichOrder7Hat 0 z)
      rw [hc.conj z hz]
      change starRingEnd ℂ (coeff z) * (1 / (starRingEnd ℂ z + ((0 : ℝ) : ℂ) + 1) ^ 7) =
        starRingEnd ℂ (coeff z * (1 / (z + ((0 : ℝ) : ℂ) + 1) ^ 7)); simp
  · dsimp only [leftBVP]
    rw [hM, hd.conj z hz, hden_conj z hz]
    simp only [Complex.star_def]
    conv_lhs =>
      arg 1; arg 2; arg 1; arg 2
      rw [← Complex.conj_ofReal x, ← Complex.conj_ofReal L, ← RingHom.map_add (starRingEnd ℂ)]
    conv_lhs =>
      arg 1; arg 2
      rw [← RingHom.map_mul (starRingEnd ℂ), Complex.sinh_conj]
    rw [← RingHom.map_mul (starRingEnd ℂ), ← map_div₀ (starRingEnd ℂ)]
  · dsimp only [leftBVPDeriv]
    rw [hM, hd.conj z hz, hden_conj z hz]
    simp only [Complex.star_def]
    conv_lhs =>
      arg 1; arg 2; arg 1; arg 2
      rw [← Complex.conj_ofReal x, ← Complex.conj_ofReal L, ← RingHom.map_add (starRingEnd ℂ)]
    conv_lhs =>
      arg 1; arg 2
      rw [← RingHom.map_mul (starRingEnd ℂ), Complex.cosh_conj]
    rw [← RingHom.map_mul (starRingEnd ℂ), ← RingHom.map_mul (starRingEnd ℂ),
      ← map_div₀ (starRingEnd ℂ)]

/-- Half-plane decay bounds for `leftBVP`, `leftBVPDeriv`, and `disp^2 * leftBVP` on `[-L, 0]`. -/
lemma leftBVP_decays {σ₀ δ C_disp C_c L : ℝ} {disp coeff : ℂ → ℂ}
    (isNeu : Bool) (hd : DispSpec σ₀ δ C_disp disp) (hc : CoeffSpec σ₀ C_c coeff) (hL : 0 < L)
    {x : ℝ} (hx : x ∈ Icc (-L) 0) :
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    HasHalfPlaneDecay σ₀ 5 (fun z ↦ leftBVP L isNeu disp M z x) ∧
    HasHalfPlaneDecay σ₀ 4 (fun z ↦ leftBVPDeriv L isNeu disp M z x) ∧
    HasHalfPlaneDecay σ₀ 3 (fun z ↦ disp z ^ 2 * leftBVP L isNeu disp M z x) := by
  intro M
  obtain ⟨hC₀, hC₁, hC₂, hbd⟩ := leftBVP_uniform_bounds isNeu hd hc hL
  obtain ⟨hdF, hdF', _, _⟩ := leftBVP_diff_and_conj isNeu hd hc hL x
  refine ⟨⟨hdF, fun σ₁ hσ₁ ↦ ⟨_, hC₀, fun z hz ↦ (hbd z (hσ₁.le.trans hz) x hx).1⟩⟩,
    ⟨hdF', fun σ₁ hσ₁ ↦ ⟨_, hC₁, fun z hz ↦ (hbd z (hσ₁.le.trans hz) x hx).2.1⟩⟩,
    ⟨(hd.diff.pow 2).mul hdF,
      fun σ₁ hσ₁ ↦ ⟨_, hC₂, fun z hz ↦ (hbd z (hσ₁.le.trans hz) x hx).2.2⟩⟩⟩

/-- Parametric vertical decay of `leftBVP` on `(-L, 0)`. -/
lemma leftBVP_hasParamVerticalDecay {σ₀ δ C_disp C_c L : ℝ} {disp coeff : ℂ → ℂ}
    (isNeu : Bool) (hd : DispSpec σ₀ δ C_disp disp) (hc : CoeffSpec σ₀ C_c coeff) (hL : 0 < L) :
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    HasParamVerticalDecay (σ₀ + 1) (Ioo (-L) 0) 2 (leftBVP L isNeu disp M) := by
  intro M
  set σ : ℝ := σ₀ + 1
  have hσ_gt : σ₀ < σ := by dsimp [σ]; linarith
  obtain ⟨hC₀, hC₁, hC₂, hbd⟩ := leftBVP_uniform_bounds isNeu hd hc hL
  rw [hasParamVerticalDecay_iff]
  refine ⟨fun y ↦ ?_, fun x hx ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ disp z * ((u : ℂ) + (L : ℂ))) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.add contDiff_const)
    have hsh : ContDiff ℝ 2 (fun u : ℝ ↦ Complex.sinh (disp z * ((u : ℂ) + (L : ℂ)))) :=
      (Complex.contDiff_sinh (n := 2)).restrict_scalars ℝ |>.comp hlin
    exact ((contDiff_const.mul hsh).div_const _).contDiffOn
  · exact ((leftBVP_diff_and_conj isNeu hd hc hL x).1.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      fun y ↦ by simp [σ, hσ_gt]).aestronglyMeasurable
  · refine ⟨Ioo (-L) 0, isOpen_Ioo.mem_nhds hx₀, Subset.rfl, fun j k hjk ↦ ?_⟩
    set Ck : ℝ :=
      max (C_c * 128 * (2 / (1 - Real.exp (-2 * (δ * L)))))
        (max (C_c * 128 * (2 / (1 - Real.exp (-2 * (δ * L)))) * C_disp)
          (C_c * 128 * (2 / (1 - Real.exp (-2 * (δ * L)))) * C_disp * C_disp))
    have hCk : 0 ≤ Ck := le_trans hC₀ (le_max_left _ _)
    refine ⟨Ck, hCk, fun y x hx ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have h1z : 0 < 1 + ‖z‖ := by positivity
    have hzj : ‖z ^ j‖ ≤ (1 + ‖z‖) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) (by linarith) j
    obtain ⟨hb0, hb1, hb2⟩ := hbd z (by simp [z, σ]) x (Ioo_subset_Icc_self hx)
    have hiter_bd : ‖iteratedDeriv k (leftBVP L isNeu disp M z) x‖ ≤
        Ck / (1 + ‖z‖) ^ (7 - k) := by
      rcases k with _ | _ | k
      · simpa only [iteratedDeriv_zero, Nat.sub_zero] using
          hb0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [Nat.zero_add, leftBVP_iteratedDeriv1, show 7 - 1 = 6 by omega]
        exact hb1.trans (div_le_div_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      · obtain rfl : k = 0 := by omega
        rw [show 0 + 1 + 1 = 2 from rfl, leftBVP_iteratedDeriv2, show 7 - 2 = 5 by omega]
        exact hb2.trans (div_le_div_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    have hpow_le : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ (7 - k - j) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)
    rw [norm_mul]
    calc ‖z ^ j‖ * ‖iteratedDeriv k (leftBVP L isNeu disp M z) x‖
        ≤ (1 + ‖z‖) ^ j * (Ck / (1 + ‖z‖) ^ (7 - k)) :=
          mul_le_mul hzj hiter_bd (norm_nonneg _) (by positivity)
      _ = Ck / (1 + ‖z‖) ^ (7 - k - j) := by
          rw [show (1 + ‖z‖) ^ (7 - k) = (1 + ‖z‖) ^ j * (1 + ‖z‖) ^ (7 - k - j) by
            rw [← pow_add]; congr 1; omega]
          field_simp [h1z.ne']
      _ ≤ Ck / (1 + ‖z‖) ^ 2 := div_le_div_of_nonneg_left hCk (by positivity) hpow_le
      _ ≤ Ck / (1 + y ^ 2) := div_le_div_of_nonneg_left hCk (by positivity)
          (one_add_sq_le_vertical σ y)

private lemma tendsto_bromwichReal_of_dom {σ C t : ℝ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hmeas : ∀ᶠ x in l, AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F x ((σ : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hbd : ∀ᶠ x in l, ∀ y : ℝ, ‖F x ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + y ^ 2))
    (hlim : ∀ y : ℝ, Tendsto (fun x ↦ F x ((σ : ℂ) + (y : ℂ) * Complex.I))
      l (𝓝 (G ((σ : ℂ) + (y : ℂ) * Complex.I)))) :
    Tendsto (fun x ↦ bromwichHalfPlaneReal σ (F x) t) l (𝓝 (bromwichHalfPlaneReal σ G t)) := by
  refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ ↦ (Real.exp (σ * t) * C) * (1 + y ^ 2)⁻¹) hmeas ?_
    (integrable_inv_one_add_sq.const_mul _) ?_).const_mul (1 / (2 * (Real.pi : ℂ)))
  · refine hbd.mono fun x hx ↦ Eventually.of_forall fun y ↦ ?_
    have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ = Real.exp (σ * t) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp
    rw [norm_mul, hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hx y).trans_eq (div_eq_mul_inv _ _)) (Real.exp_pos _).le
  · exact Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (hlim y)

/-- Boundary spatial derivative identity at `x = 0` for the Bromwich `leftBVP` kernel. -/
lemma leftBVP_boundarySpatialDeriv_eq {σ₀ δ C_disp C_c L : ℝ} {disp coeff : ℂ → ℂ}
    (isNeu : Bool) (hd : DispSpec σ₀ δ C_disp disp) (hc : CoeffSpec σ₀ C_c coeff) (hL : 0 < L)
    (t : ℝ) :
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    let u : ℝ → ℝ → ℝ :=
      fun x r ↦ bromwichHalfPlaneReal (σ₀ + 1) (fun z ↦ leftBVP L isNeu disp M z x) r
    boundarySpatialDeriv u (Icc (-L) 0) 0 t =
      bromwichHalfPlaneReal (σ₀ + 1) (fun z ↦ leftBVPDeriv L isNeu disp M z 0) t := by
  intro M u
  set σ : ℝ := σ₀ + 1
  have hσ : σ₀ < σ := by dsimp [σ]; linarith
  obtain ⟨hC₀, hC₁, _, hbd⟩ := leftBVP_uniform_bounds isNeu hd hc hL
  let M_hyp : ℝ := 2 / (1 - Real.exp (-2 * (δ * L)))
  let C₀ : ℝ := C_c * 128 * M_hyp
  let C₁ : ℝ := C₀ * C_disp
  have hparam := leftBVP_hasParamVerticalDecay isNeu hd hc hL
  have hcont : ContinuousWithinAt (fun y ↦ u y t) (Icc (-L) 0) 0 := by
    refine tendsto_bromwichReal_of_dom (C := C₀) ?_ ?_ fun y ↦ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (((leftBVP_decays isNeu hd hc hL hx).1.mono_order
        (Nat.zero_le 5)).verticalIntegrable_cexp_mul hσ t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine fun y ↦ (hbd _ (by simp) x hx).1.trans
        (div_le_div_of_nonneg_left hC₀ (by positivity)
          ((one_add_sq_le_vertical σ y).trans
            (pow_le_pow_right₀ (by linarith [norm_nonneg ((σ : ℂ) + (y : ℂ) * Complex.I)])
              (by omega))))
    · have hcx : Continuous (fun x : ℝ ↦
          leftBVP L isNeu disp M ((σ : ℂ) + (y : ℂ) * Complex.I) x) :=
        (continuous_const.mul (Complex.continuous_sinh.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))).div_const _
      exact hcx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hioo : ∀ᶠ x in 𝓝[<] (0 : ℝ), x ∈ Ioo (-L) 0 :=
    Filter.mem_of_superset
      (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hL))) self_mem_nhdsWithin)
      fun _ hx ↦ ⟨hx.1, hx.2⟩
  have hcd_x : ContDiffOn ℝ 2 (fun y ↦ u y t) (Ioo (-L) 0) :=
    (contDiffOn_bromwichHalfPlaneReal_param isOpen_Ioo hparam).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨mem_univ t, hy⟩)
  have hdiff_lt : ∀ᶠ y in 𝓝[<] (0 : ℝ), DifferentiableAt ℝ (fun w ↦ u w t) y :=
    hioo.mono fun y hy ↦ (hcd_x.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds hy.1 hy.2)
  have hderiv_ev : deriv (fun y ↦ u y t) =ᶠ[𝓝[<] (0 : ℝ)]
      fun x ↦ bromwichHalfPlaneReal σ (fun z ↦ leftBVPDeriv L isNeu disp M z x) t :=
    hioo.mono fun x hx ↦ by
      rw [← spatialDeriv_apply u x t]
      exact spatialDeriv_bromwich isOpen_Ioo hparam
        (fun y u _ ↦ leftBVP_iteratedDeriv1 L isNeu disp M _ u) hx t
  have htend : Tendsto (deriv (fun y ↦ u y t)) (𝓝[<] (0 : ℝ))
      (𝓝 (bromwichHalfPlaneReal σ (fun z ↦ leftBVPDeriv L isNeu disp M z 0) t)) := by
    refine Tendsto.congr' hderiv_ev.symm (tendsto_bromwichReal_of_dom (C := C₁) ?_ ?_ fun y ↦ ?_)
    · exact hioo.mono fun x hx ↦ (((leftBVP_decays isNeu hd hc hL
        (Ioo_subset_Icc_self hx)).2.1.mono_order (Nat.zero_le 4)).verticalIntegrable_cexp_mul
        hσ t).aestronglyMeasurable
    · refine hioo.mono fun x hx y ↦ (hbd _ (by simp [σ]) x
        (Ioo_subset_Icc_self hx)).2.1.trans (div_le_div_of_nonneg_left hC₁ (by positivity)
        ((one_add_sq_le_vertical σ y).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg ((σ : ℂ) + (y : ℂ) * Complex.I)])
            (by omega))))
    · have hcx : Continuous (fun x : ℝ ↦
          leftBVPDeriv L isNeu disp M ((σ : ℂ) + (y : ℂ) * Complex.I) x) :=
        (continuous_const.mul (Complex.continuous_cosh.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))).div_const _
      exact hcx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [boundarySpatialDeriv_apply]
  exact derivWithin_Icc_right_of_tendsto_deriv (neg_lt_zero.mpr hL) hcont hdiff_lt htend

/-- Spatial Laplace-transform regularity on `[-L, 0]` for the Bromwich `leftBVP` kernel. -/
lemma leftBVP_hasIntervalLaplaceReg {σ₀ δ C_disp C_c L s : ℝ} {disp coeff : ℂ → ℂ}
    (isNeu : Bool) (hd : DispSpec σ₀ δ C_disp disp) (hc : CoeffSpec σ₀ C_c coeff)
    (hL : 0 < L) (hs : σ₀ + 2 ≤ s) :
    let M : ℂ → ℂ := fun z ↦ coeff z * bromwichOrder7Hat 0 z
    HasIntervalLaplaceReg (-L) 0 s
      (fun x t ↦ bromwichHalfPlaneReal (σ₀ + 1) (fun z ↦ leftBVP L isNeu disp M z x) t) := by
  intro M
  have h0 : (0 : ℝ) ∈ Icc (-L) 0 := right_mem_Icc.mpr (neg_nonpos.mpr hL.le)
  exact hasIntervalLaplaceReg_bromwich h0 (by linarith) (by linarith) isOpen_Ioo Subset.rfl
    (leftBVP_hasParamVerticalDecay isNeu hd hc hL)
    (fun x hx ↦ (leftBVP_decays isNeu hd hc hL hx).1)
    (fun x hx ↦ (leftBVP_decays isNeu hd hc hL (Ioo_subset_Icc_self hx)).2.1)
    (fun x hx ↦ (leftBVP_decays isNeu hd hc hL (Ioo_subset_Icc_self hx)).2.2)
    (leftBVP_decays isNeu hd hc hL h0).2.1
    (fun x _ ↦ (leftBVP_diff_and_conj isNeu hd hc hL x).2.2.1)
    (fun x _ ↦ (leftBVP_diff_and_conj isNeu hd hc hL x).2.2.2)
    (fun x _ z hz ↦ by
      rw [hd.conj z hz, (leftBVP_diff_and_conj isNeu hd hc hL x).2.2.1 z hz]
      change starRingEnd ℂ (disp z) ^ 2 * starRingEnd ℂ _ = starRingEnd ℂ (disp z ^ 2 * _); simp)
    (leftBVP_diff_and_conj isNeu hd hc hL 0).2.2.2
    (fun z _ x _ ↦ leftBVP_iteratedDeriv1 L isNeu disp M z x)
    (fun z _ x _ ↦ leftBVP_iteratedDeriv2 L isNeu disp M z x)
    (leftBVP_hasDerivAt L isNeu disp M (s : ℂ)) (leftBVPDeriv_hasDerivAt L isNeu disp M (s : ℂ))
    rfl (leftBVP_boundarySpatialDeriv_eq isNeu hd hc hL)

/-! ### 4. Algebraic `CoeffSpec` Constructors and WR Multiplier Instances -/

/-- Constant real scalar multiplier satisfies `CoeffSpec`. -/
lemma coeffSpec_const_ofReal (σ₀ r : ℝ) : CoeffSpec σ₀ |r| (fun _ ↦ (r : ℂ)) :=
  ⟨abs_nonneg r, differentiableOn_const _, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp [Complex.norm_real]⟩

/-- Negation preserves `CoeffSpec`. -/
lemma coeffSpec_neg {σ₀ C : ℝ} {f : ℂ → ℂ} (hf : CoeffSpec σ₀ C f) :
    CoeffSpec σ₀ C (fun z ↦ -f z) :=
  ⟨hf.C_nonneg, hf.diff.neg, fun z hz ↦ by
      rw [hf.conj z hz]; change -starRingEnd ℂ (f z) = starRingEnd ℂ (-f z); simp,
    fun z hz ↦ by simpa only [norm_neg] using hf.norm_le z hz⟩

private lemma coeffSpec_add {σ₀ C₁ C₂ : ℝ} {f g : ℂ → ℂ}
    (hf : CoeffSpec σ₀ C₁ f) (hg : CoeffSpec σ₀ C₂ g) :
    CoeffSpec σ₀ (C₁ + C₂) (fun z ↦ f z + g z) :=
  ⟨add_nonneg hf.C_nonneg hg.C_nonneg, hf.diff.add hg.diff, fun z hz ↦ by
      rw [hf.conj z hz, hg.conj z hz]
      change starRingEnd ℂ (f z) + starRingEnd ℂ (g z) = starRingEnd ℂ (f z + g z); simp,
    fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hf.norm_le z hz) (hg.norm_le z hz))⟩

private lemma coeffSpec_sub {σ₀ C₁ C₂ : ℝ} {f g : ℂ → ℂ}
    (hf : CoeffSpec σ₀ C₁ f) (hg : CoeffSpec σ₀ C₂ g) :
    CoeffSpec σ₀ (C₁ + C₂) (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using coeffSpec_add hf (coeffSpec_neg hg)

/-- Product of two `CoeffSpec` multipliers satisfies `CoeffSpec`. -/
lemma coeffSpec_mul {σ₀ C₁ C₂ : ℝ} {f g : ℂ → ℂ}
    (hf : CoeffSpec σ₀ C₁ f) (hg : CoeffSpec σ₀ C₂ g) :
    CoeffSpec σ₀ (C₁ * C₂) (fun z ↦ f z * g z) :=
  ⟨mul_nonneg hf.C_nonneg hg.C_nonneg, hf.diff.mul hg.diff, fun z hz ↦ by
      rw [hf.conj z hz, hg.conj z hz]
      change starRingEnd ℂ (f z) * starRingEnd ℂ (g z) = starRingEnd ℂ (f z * g z); simp,
    fun z hz ↦ (norm_mul _ _).le.trans
      (mul_le_mul (hf.norm_le z hz) (hg.norm_le z hz) (norm_nonneg _) hf.C_nonneg)⟩

/-- Natural power of a `CoeffSpec` multiplier satisfies `CoeffSpec`. -/
lemma coeffSpec_pow {σ₀ C : ℝ} {f : ℂ → ℂ} (hf : CoeffSpec σ₀ C f) (k : ℕ) :
    CoeffSpec σ₀ (C ^ k) (fun z ↦ f z ^ k) := by
  induction k with
  | zero => simpa using coeffSpec_const_ofReal σ₀ 1
  | succ k ih => simpa only [pow_succ] using coeffSpec_mul ih hf

/-- Product of a `CoeffSpec` multiplier and `bromwichOrder7Hat 0` has half-plane
decay of order 5. -/
lemma hasHalfPlaneDecay_coeff_mul_hat {σ₀ C : ℝ} {f : ℂ → ℂ} (hσ₀ : 2 ≤ σ₀)
    (hf : CoeffSpec σ₀ C f) :
    HasHalfPlaneDecay σ₀ 5 (fun z ↦ f z * bromwichOrder7Hat 0 z) := by
  have hhat : HasHalfPlaneDecay σ₀ 5 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa (by linarith)
  refine ⟨hf.diff.mul hhat.1, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨Ch, hCh, hbh⟩ := hhat.2 σ₁ hσ₁
  exact ⟨C * Ch, mul_nonneg hf.C_nonneg hCh, fun z hz ↦ by
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul (hf.norm_le z (hσ₁.le.trans hz)) (hbh z hz) (norm_nonneg _) hf.C_nonneg⟩

/-- `coth (disp z * L)` satisfies `CoeffSpec` on `σ₀ ≤ z.re`. -/
lemma coeffSpec_coth {σ₀ δ C L : ℝ} {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (hL : 0 < L) :
    CoeffSpec σ₀ (2 / (1 - Real.exp (-2 * (δ * L))))
      (fun z ↦ Complex.coth (disp z * (L : ℂ))) := by
  have hδL : 0 < δ * L := mul_pos hd.delta_pos hL
  have hpos : 0 < 1 - Real.exp (-2 * (δ * L)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨by positivity, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hdL := (hd.diff z hz).mul_const (L : ℂ)
    exact (hdL.ccosh.div hdL.csinh (dispSpec_sinh_cosh_ne_zero hd hL (mem_ofPred_eq.mp hz).le).1
      ).congr (fun _ _ ↦ (Complex.coth_def _).symm) (Complex.coth_def _).symm
  · conv_lhs =>
      rw [Complex.coth_def, hd.conj z hz, Complex.star_def, ← Complex.conj_ofReal L,
        ← RingHom.map_mul (starRingEnd ℂ), Complex.cosh_conj, Complex.sinh_conj,
        ← map_div₀ (starRingEnd ℂ), ← Complex.coth_def, ← Complex.star_def]
  · refine Complex.norm_coth_le_of_re_ge hδL ?_
    rw [Complex.re_mul_ofReal]; exact mul_le_mul_of_nonneg_right (hd.re_ge z hz) hL.le

/-- `tanh (disp z * L)` satisfies `CoeffSpec` on `σ₀ ≤ z.re`. -/
lemma coeffSpec_tanh {σ₀ δ C L : ℝ} {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (hL : 0 < L) :
    CoeffSpec σ₀ (2 / (1 - Real.exp (-2 * (δ * L))))
      (fun z ↦ Complex.tanh (disp z * (L : ℂ))) := by
  have hδL : 0 < δ * L := mul_pos hd.delta_pos hL
  have hpos : 0 < 1 - Real.exp (-2 * (δ * L)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨by positivity, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hdL := (hd.diff z hz).mul_const (L : ℂ)
    exact (hdL.csinh.div hdL.ccosh (dispSpec_sinh_cosh_ne_zero hd hL (mem_ofPred_eq.mp hz).le).2
      ).congr (fun _ _ ↦ (Complex.tanh_eq_sinh_div_cosh _).symm)
        (Complex.tanh_eq_sinh_div_cosh _).symm
  · conv_lhs =>
      rw [hd.conj z hz, Complex.star_def, ← Complex.conj_ofReal L,
        ← RingHom.map_mul (starRingEnd ℂ), Complex.tanh_conj, ← Complex.star_def]
  · refine Complex.norm_tanh_le_of_re_ge hδL ?_
    rw [Complex.re_mul_ofReal]; exact mul_le_mul_of_nonneg_right (hd.re_ge z hz) hL.le

/-- Bounded-interval DNWR amplification factor `intervalDNWRFactor θ a b (disp z)` satisfies
`CoeffSpec`. -/
lemma coeffSpec_dnwrFactor {σ₀ δ C a b : ℝ} (θ : ℝ) {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (ha : 0 < a) (hb : 0 < b) :
    ∃ R : ℝ, CoeffSpec σ₀ R (fun z ↦ intervalDNWRFactor (θ : ℂ) a b (disp z)) := by
  have hc := coeffSpec_sub (coeffSpec_sub (coeffSpec_const_ofReal σ₀ 1)
      (coeffSpec_const_ofReal σ₀ θ))
    (coeffSpec_mul (coeffSpec_mul (coeffSpec_const_ofReal σ₀ θ) (coeffSpec_coth hd ha))
      (coeffSpec_tanh hd hb))
  refine ⟨_, ⟨hc.C_nonneg, hc.diff.congr (fun w _ ↦ ?_), fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [intervalDNWRFactor_apply]; push_cast; rfl
  · rw [intervalDNWRFactor_apply, intervalDNWRFactor_apply]
    simpa [Complex.ofReal_one] using hc.conj z hz
  · rw [intervalDNWRFactor_apply]
    simpa [Complex.ofReal_one] using hc.norm_le z hz

/-- Bounded-interval NNWR flux sum `intervalNNWRPsi a b (disp z)` satisfies `CoeffSpec`. -/
lemma coeffSpec_nnwrPsi {σ₀ δ C a b : ℝ} {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (ha : 0 < a) (hb : 0 < b) :
    ∃ R : ℝ, CoeffSpec σ₀ R (fun z ↦ intervalNNWRPsi a b (disp z)) := by
  have hc := coeffSpec_add (coeffSpec_coth hd ha) (coeffSpec_coth hd hb)
  exact ⟨_, ⟨hc.C_nonneg, hc.diff.congr fun x _ ↦ by rw [intervalNNWRPsi_apply],
    fun z hz ↦ by simpa only [intervalNNWRPsi_apply] using hc.conj z hz,
    fun z hz ↦ by simpa only [intervalNNWRPsi_apply] using hc.norm_le z hz⟩⟩

private lemma intervalNNWRFactor_eq_tanh_mul_coth (θ : ℂ) (a b : ℝ) (w : ℂ) :
    intervalNNWRFactor θ a b w =
      1 - θ * (2 + Complex.tanh (w * a) * Complex.coth (w * b) +
        Complex.tanh (w * b) * Complex.coth (w * a)) := by
  rw [intervalNNWRFactor_apply, Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh,
    Complex.coth_def, Complex.coth_def]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Bounded-interval NNWR amplification factor `intervalNNWRFactor θ a b (disp z)` satisfies
`CoeffSpec`. -/
lemma coeffSpec_nnwrFactor {σ₀ δ C a b : ℝ} (θ : ℝ) {disp : ℂ → ℂ}
    (hd : DispSpec σ₀ δ C disp) (ha : 0 < a) (hb : 0 < b) :
    ∃ R : ℝ, CoeffSpec σ₀ R (fun z ↦ intervalNNWRFactor (θ : ℂ) a b (disp z)) := by
  have hsum := coeffSpec_add
    (coeffSpec_add (coeffSpec_const_ofReal σ₀ 2)
      (coeffSpec_mul (coeffSpec_tanh hd ha) (coeffSpec_coth hd hb)))
    (coeffSpec_mul (coeffSpec_tanh hd hb) (coeffSpec_coth hd ha))
  have hc := coeffSpec_sub (coeffSpec_const_ofReal σ₀ 1)
    (coeffSpec_mul (coeffSpec_const_ofReal σ₀ θ) hsum)
  refine ⟨_, ⟨hc.C_nonneg, hc.diff.congr (fun w _ ↦ ?_), fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [intervalNNWRFactor_eq_tanh_mul_coth]; push_cast; rfl
  · rw [intervalNNWRFactor_eq_tanh_mul_coth, intervalNNWRFactor_eq_tanh_mul_coth]
    simpa [Complex.ofReal_one, Complex.ofReal_ofNat] using hc.conj z hz
  · rw [intervalNNWRFactor_eq_tanh_mul_coth]
    simpa [Complex.ofReal_one, Complex.ofReal_ofNat] using hc.norm_le z hz

end Papers.arxiv_2408_11171
