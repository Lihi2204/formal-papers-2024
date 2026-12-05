/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2410_16421.Decomposition
public import Papers.arxiv_2410_16421.VectorReps
public import Papers.arxiv_2410_16421.Perron

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Lyapunov-Exponent Preservation Characterisations

Extended-real upper Lyapunov exponent `erealLyapunovExp` and necessary and sufficient finite-lag
moving-average conditions for upper Lyapunov-exponent preservation of linear ODEs under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».erealLyapunovExp`,
  `Papers.«arxiv-2410.16421».erealLyapunovExp_le_iff_of_continuousOn`.
- `Papers.«arxiv-2410.16421».lemma_liapunov_exponent`,
  `Papers.«arxiv-2410.16421».lemma_liapunov_exponent_forall`.
- `Papers.«arxiv-2410.16421».le_preservation`, `Papers.«arxiv-2410.16421».le_preservation_iff`,
  `Papers.«arxiv-2410.16421».le_preservation_coord_box_iff`.
- `Papers.«arxiv-2410.16421».scalar_shifted_exp_lyapunov`,
  `Papers.«arxiv-2410.16421».le_preservation_all`,
  `Papers.«arxiv-2410.16421».le_preservation_all_coord`,
  `Papers.«arxiv-2410.16421».exists_le_preservation_all_non_diag_neg_spectralAbscissa_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{lemma.liapunovexponent}`: `lemma_liapunov_exponent`,
  `lemma_liapunov_exponent_forall`.
- `\label{thm.lepreservation}`: `le_preservation`, `le_preservation_iff`,
  `le_preservation_coord_iff`, `le_preservation_coord_box_iff`.
- `\label{thm.lepreservationall}` (`\label{eq.yilealpha}`): `scalar_shifted_exp_lyapunov`,
  `le_preservation_all`, `le_preservation_all_forall`, `le_preservation_all_coord`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. Extended-Real Upper Lyapunov Exponent -/

/-- Extended-real upper Lyapunov exponent $\limsup_{t \to \infty} \frac{\log r(t)}{t}$ on
`EReal`, sending nonpositive values of $r(t)$ to $\bot$. -/
noncomputable def erealLyapunovExp (r : ℝ → ℝ) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦ if r t ≤ 0 then (⊥ : EReal) else ((Real.log (r t) / t : ℝ) : EReal))
    atTop

/-- Definitional unfolding of `erealLyapunovExp`. -/
lemma erealLyapunovExp_def (r : ℝ → ℝ) :
    erealLyapunovExp r =
      Filter.limsup
        (fun t : ℝ ↦ if r t ≤ 0 then (⊥ : EReal) else ((Real.log (r t) / t : ℝ) : EReal))
        atTop := rfl

private lemma erealLyapunovExp_congr_eventually {r₁ r₂ : ℝ → ℝ} (h : r₁ =ᶠ[atTop] r₂) :
    erealLyapunovExp r₁ = erealLyapunovExp r₂ := by
  rw [erealLyapunovExp_def, erealLyapunovExp_def]
  refine Filter.limsup_congr (h.mono fun t ht ↦ ?_)
  simp [ht]

/-- Monotonicity of `erealLyapunovExp` under pointwise domination on $[0, \infty)$. -/
lemma erealLyapunovExp_le_of_le {r₁ r₂ : ℝ → ℝ} (hr₁ : ∀ t ≥ 0, 0 ≤ r₁ t)
    (h_le : ∀ t ≥ 0, r₁ t ≤ r₂ t) :
    erealLyapunovExp r₁ ≤ erealLyapunovExp r₂ := by
  rw [erealLyapunovExp_def, erealLyapunovExp_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rcases (hr₁ t ht.le).eq_or_lt with h0 | h1_pos
  · simp [← h0]
  · have h2_pos : 0 < r₂ t := h1_pos.trans_le (h_le t ht.le)
    simp only [not_le.mpr h1_pos, ↓reduceIte, not_le.mpr h2_pos, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (Real.log_le_log h1_pos (h_le t ht.le)) ht.le

/-- Characterisation of `erealLyapunovExp r ≤ (α : EReal)` via uniform exponential growth
envelopes on $[0, \infty)$ for continuous nonnegative functions `r`. -/
theorem erealLyapunovExp_le_iff_of_continuousOn {r : ℝ → ℝ} {α : ℝ}
    (hr_cont : ContinuousOn r (Ici 0)) (hr_nn : ∀ t ≥ 0, 0 ≤ r t) :
    erealLyapunovExp r ≤ (α : EReal) ↔
      ∀ ε > 0, ∃ C > 0, ∀ t ≥ 0, r t ≤ C * Real.exp ((α + ε) * t) := by
  constructor
  · intro hle ε hε
    have hlt : erealLyapunovExp r < ((α + ε : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hε))
    rw [erealLyapunovExp_def] at hlt
    have hev := Filter.eventually_lt_of_limsup_lt hlt
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let T : ℝ := max T₀ 1
    have hT_ge1 : 1 ≤ T := le_max_right T₀ 1
    have hT_nn : 0 ≤ T := zero_le_one.trans hT_ge1
    let g : ℝ → ℝ := fun t ↦ r t * Real.exp (-((α + ε) * t))
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      (hr_cont.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    have hg_comp : IsCompact (g '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hg_cont
    let M : ℝ := sSup (g '' Icc 0 T)
    let C : ℝ := max M 1
    have hC_ge1 : 1 ≤ C := le_max_right M 1
    have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
    refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
    rcases le_total t T with htT | hTt
    · have hgt : g t ≤ M := le_csSup hg_comp.bddAbove ⟨t, ⟨ht, htT⟩, rfl⟩
      have hgtC : r t * Real.exp (-((α + ε) * t)) ≤ C := hgt.trans (le_max_left M 1)
      have hexp_pos : 0 < Real.exp ((α + ε) * t) := Real.exp_pos _
      calc r t = (r t * Real.exp (-((α + ε) * t))) * Real.exp ((α + ε) * t) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ C * Real.exp ((α + ε) * t) :=
            mul_le_mul_of_nonneg_right hgtC hexp_pos.le
    · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT_ge1.trans hTt)
      rcases (hr_nn t ht).eq_or_lt with h0 | hr_pos
      · rw [← h0]
        positivity
      · have hstep := hT₀ t ((le_max_left T₀ 1).trans hTt)
        simp only [not_le.mpr hr_pos, ↓reduceIte, EReal.coe_lt_coe_iff] at hstep
        have hlog : Real.log (r t) < (α + ε) * t := (div_lt_iff₀ ht_pos).mp hstep
        have hexp : r t < Real.exp ((α + ε) * t) := by
          rw [← Real.exp_log hr_pos]
          exact Real.exp_lt_exp.mpr hlog
        calc r t ≤ Real.exp ((α + ε) * t) := hexp.le
          _ = 1 * Real.exp ((α + ε) * t) := (one_mul _).symm
          _ ≤ C * Real.exp ((α + ε) * t) :=
              mul_le_mul_of_nonneg_right hC_ge1 (Real.exp_pos _).le
  · intro hbound
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    have hαz : α < z := EReal.coe_lt_coe_iff.mp hz
    let ε : ℝ := (z - α) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hαz)
    obtain ⟨C, hC, hC_bd⟩ := hbound ε hε
    rw [erealLyapunovExp_def]
    refine Filter.limsup_le_of_le (h := ?_)
    refine eventually_atTop.mpr ⟨max 1 (Real.log C / ε), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have ht_log : Real.log C / ε ≤ t := (le_max_right _ _).trans ht
    rcases (hr_nn t ht_pos.le).eq_or_lt with h0 | hr_pos
    · simp [← h0]
    · simp only [not_le.mpr hr_pos, ↓reduceIte, EReal.coe_le_coe_iff]
      have hlog_le : Real.log (r t) ≤ Real.log C + (α + ε) * t := by
        calc Real.log (r t) ≤ Real.log (C * Real.exp ((α + ε) * t)) :=
              Real.log_le_log hr_pos (hC_bd t ht_pos.le)
          _ = Real.log C + (α + ε) * t := by
              rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hdiv_log : Real.log C / t ≤ ε := by
        rw [div_le_iff₀ ht_pos]
        linarith [(div_le_iff₀ hε).mp ht_log]
      calc Real.log (r t) / t ≤ (Real.log C + (α + ε) * t) / t :=
            div_le_div_of_nonneg_right hlog_le ht_pos.le
        _ = Real.log C / t + (α + ε) := by
            rw [add_div, mul_div_cancel_right₀ _ ht_pos.ne']
        _ ≤ ε + (α + ε) := add_le_add hdiv_log le_rfl
        _ = z := by dsimp only [ε]; ring

/-! ### 2. Auxiliary Exponential, Integral, and Decomposition Estimates -/

section Helpers

private lemma integral_exp_sub_mul_exp_le {a b t : ℝ} (hab : a < b) :
    ∫ s in (0 : ℝ)..t, Real.exp (a * (t - s)) * Real.exp (b * s) ≤
      (b - a)⁻¹ * Real.exp (b * t) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrw : (fun s : ℝ ↦ Real.exp (a * (t - s)) * Real.exp (b * s)) =
      fun s : ℝ ↦ Real.exp (a * t) * Real.exp ((b - a) * s) := by
    ext s
    rw [← Real.exp_add, ← Real.exp_add,
      show a * (t - s) + b * s = a * t + (b - a) * s by ring]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ (b - a)⁻¹ * Real.exp ((b - a) * r))
        (Real.exp ((b - a) * s)) s := fun s _ ↦ by
    have hd := ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (b - a))).const_mul
      (b - a)⁻¹
    refine hd.congr_deriv ?_
    simp only [id_eq]
    field_simp [hba.ne']
  have hcont : Continuous fun s : ℝ ↦ Real.exp ((b - a) * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [hrw, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  have hsub_le : (b - a)⁻¹ * Real.exp ((b - a) * t) - (b - a)⁻¹ * 1 ≤
      (b - a)⁻¹ * Real.exp ((b - a) * t) := by
    have hpos : 0 < (b - a)⁻¹ := inv_pos.mpr hba
    linarith
  calc Real.exp (a * t) * ((b - a)⁻¹ * Real.exp ((b - a) * t) - (b - a)⁻¹ * 1)
      ≤ Real.exp (a * t) * ((b - a)⁻¹ * Real.exp ((b - a) * t)) :=
        mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le
    _ = (b - a)⁻¹ * (Real.exp (a * t) * Real.exp ((b - a) * t)) := by ring
    _ = (b - a)⁻¹ * Real.exp (b * t) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma abs_integral_le_of_const_bound {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hM : ∀ s ∈ Icc a b, |f s| ≤ M) :
    |∫ s in a..b, f s| ≤ (b - a) * M := by
  calc |∫ s in a..b, f s| ≤ ∫ s in a..b, |f s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab hf.abs intervalIntegrable_const hM
    _ = (b - a) * M := by simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma norm_integral_le_of_const_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hM : ∀ s ∈ Icc a b, ‖f s‖ ≤ M) :
    ‖∫ s in a..b, f s‖ ≤ (b - a) * M := by
  calc ‖∫ s in a..b, f s‖ ≤ ∫ s in a..b, ‖f s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab hf.norm intervalIntegrable_const hM
    _ = (b - a) * M := by simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma abs_integral_exp_sub_mul_le {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {a b C t : ℝ} (hab : a < b) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hf_bd : ∀ s ≥ 0, |f s| ≤ C * Real.exp (b * s)) :
    |∫ s in (0 : ℝ)..t, Real.exp (a * (t - s)) * f s| ≤
      C * (b - a)⁻¹ * Real.exp (b * t) := by
  have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (a * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_f : IntervalIntegrable (fun s ↦ Real.exp (a * (t - s)) * f s) volume 0 t :=
    ((hcont_exp.continuousOn.mul hf).mono
      fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht ▸ h).1).intervalIntegrable
  have hint_exp : IntervalIntegrable
      (fun s ↦ Real.exp (a * (t - s)) * Real.exp (b * s)) volume 0 t :=
    (hcont_exp.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  calc |∫ s in (0 : ℝ)..t, Real.exp (a * (t - s)) * f s|
      ≤ ∫ s in (0 : ℝ)..t, |Real.exp (a * (t - s)) * f s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0 : ℝ)..t, C * (Real.exp (a * (t - s)) * Real.exp (b * s)) := by
        refine intervalIntegral.integral_mono_on ht hint_f.abs (hint_exp.const_mul C)
          fun s hs ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (a * (t - s)) * |f s|
            ≤ Real.exp (a * (t - s)) * (C * Real.exp (b * s)) :=
              mul_le_mul_of_nonneg_left (hf_bd s hs.1) (Real.exp_pos _).le
          _ = C * (Real.exp (a * (t - s)) * Real.exp (b * s)) := by ring
    _ = C * ∫ s in (0 : ℝ)..t, Real.exp (a * (t - s)) * Real.exp (b * s) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ C * ((b - a)⁻¹ * Real.exp (b * t)) :=
        mul_le_mul_of_nonneg_left (integral_exp_sub_mul_exp_le hab) hC
    _ = C * (b - a)⁻¹ * Real.exp (b * t) := by ring

private lemma norm_integral_clm_exp_bound_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E →L[ℝ] E} {f : ℝ → E} (hT : ContinuousOn T (Ici 0)) (hf : ContinuousOn f (Ici 0))
    {a b C_T C_f t : ℝ} (hab : a < b) (hCT : 0 ≤ C_T) (hCf : 0 ≤ C_f) (ht : 0 ≤ t)
    (hT_bd : ∀ u ≥ 0, ‖T u‖ ≤ C_T * Real.exp (a * u))
    (hf_bd : ∀ s ≥ 0, ‖f s‖ ≤ C_f * Real.exp (b * s)) :
    ‖∫ s in (0 : ℝ)..t, T (t - s) (f s)‖ ≤ C_T * C_f * (b - a)⁻¹ * Real.exp (b * t) := by
  have hT_sub : ContinuousOn (fun s ↦ T (t - s)) (Icc 0 t) :=
    hT.comp (continuous_const.sub continuous_id).continuousOn fun _ hs ↦ sub_nonneg.mpr hs.2
  have hint_var : IntervalIntegrable (fun s ↦ T (t - s) (f s)) volume 0 t :=
    (hT_sub.clm_apply (hf.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hint_dom : IntervalIntegrable
      (fun s ↦ (C_T * C_f) * (Real.exp (a * (t - s)) * Real.exp (b * s))) volume 0 t :=
    (continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
  calc ‖∫ s in (0 : ℝ)..t, T (t - s) (f s)‖
      ≤ ∫ s in (0 : ℝ)..t, ‖T (t - s) (f s)‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, (C_T * C_f) * (Real.exp (a * (t - s)) * Real.exp (b * s)) := by
        refine intervalIntegral.integral_mono_on ht hint_var.norm hint_dom fun s hs ↦ ?_
        calc ‖T (t - s) (f s)‖ ≤ ‖T (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_T * Real.exp (a * (t - s))) * (C_f * Real.exp (b * s)) :=
              mul_le_mul (hT_bd (t - s) (sub_nonneg.mpr hs.2)) (hf_bd s hs.1)
                (norm_nonneg _) (by positivity)
          _ = (C_T * C_f) * (Real.exp (a * (t - s)) * Real.exp (b * s)) := by ring
    _ = (C_T * C_f) * ∫ s in (0 : ℝ)..t, Real.exp (a * (t - s)) * Real.exp (b * s) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (C_T * C_f) * ((b - a)⁻¹ * Real.exp (b * t)) :=
        mul_le_mul_of_nonneg_left (integral_exp_sub_mul_exp_le hab) (by positivity)
    _ = C_T * C_f * (b - a)⁻¹ * Real.exp (b * t) := by ring

private lemma exp_mul_le_exp_abs_lag {r t s Δ : ℝ} (hst : s ≤ t) (htsa : t - s ≤ Δ) :
    Real.exp (r * s) ≤ Real.exp (|r| * Δ) * Real.exp (r * t) := by
  have h1 : -r * (t - s) ≤ |r| * Δ := by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    calc -r * (t - s) ≤ |(-r) * (t - s)| := le_abs_self _
      _ = |r| * (t - s) := by rw [abs_mul, abs_neg, abs_of_nonneg hts]
      _ ≤ |r| * Δ := mul_le_mul_of_nonneg_left htsa (abs_nonneg r)
  have hexp_le : Real.exp (r * s) ≤ Real.exp (|r| * Δ + r * t) :=
    Real.exp_le_exp.mpr (by linarith)
  simpa only [Real.exp_add] using hexp_le

private lemma integral_delta_abs_le_of_movingAvg_bound {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {Δ C r : ℝ} (hΔ : 0 < Δ) (hC : 0 < C)
    (h_avg : ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg g θ t| ≤ C * Real.exp (r * t)) :
    ∀ t ≥ 0,
      |∫ s in (0 : ℝ)..t, (g s - movingAvg g Δ s / Δ)| ≤
        C * (1 + Real.exp (|r| * Δ)) * Real.exp (r * t) := by
  intro t ht
  rcases le_total t Δ with htΔ | hΔt
  · rw [show (∫ s in (0 : ℝ)..t, (g s - movingAvg g Δ s / Δ)) =
        movingAvg g Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg g Δ s from
      (decomposition_I_le hg hΔ ht htΔ).2]
    have havg_t : |movingAvg g Δ t| ≤ C * Real.exp (r * t) := h_avg Δ ⟨hΔ.le, le_rfl⟩ t ht
    have hint_avg : IntervalIntegrable (fun s ↦ movingAvg g Δ s) volume 0 t :=
      intervalIntegrable_of_continuousOn_Ici (continuousOn_movingAvg_right hg hΔ.le) le_rfl ht
    have hint_le : |∫ s in (0 : ℝ)..t, movingAvg g Δ s| ≤
        Δ * (C * Real.exp (|r| * Δ) * Real.exp (r * t)) := by
      refine (abs_integral_le_of_const_bound (M := C * Real.exp (|r| * Δ) * Real.exp (r * t))
        ht hint_avg fun s hs ↦ ?_).trans ?_
      · have hts : t - s ≤ Δ := by linarith [hs.1, htΔ]
        calc |movingAvg g Δ s| ≤ C * Real.exp (r * s) := h_avg Δ ⟨hΔ.le, le_rfl⟩ s hs.1
          _ ≤ C * (Real.exp (|r| * Δ) * Real.exp (r * t)) :=
              mul_le_mul_of_nonneg_left (exp_mul_le_exp_abs_lag hs.2 hts) hC.le
          _ = C * Real.exp (|r| * Δ) * Real.exp (r * t) := by ring
      · simpa only [sub_zero] using mul_le_mul_of_nonneg_right htΔ (by positivity)
    have hdiv_le : |Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg g Δ s| ≤
        C * Real.exp (|r| * Δ) * Real.exp (r * t) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
      calc Δ⁻¹ * |∫ s in (0 : ℝ)..t, movingAvg g Δ s|
          ≤ Δ⁻¹ * (Δ * (C * Real.exp (|r| * Δ) * Real.exp (r * t))) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hΔ.le)
        _ = C * Real.exp (|r| * Δ) * Real.exp (r * t) := by field_simp [hΔ.ne']
    calc |movingAvg g Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg g Δ s|
        ≤ |movingAvg g Δ t| + |Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg g Δ s| := abs_sub _ _
      _ ≤ C * Real.exp (r * t) + C * Real.exp (|r| * Δ) * Real.exp (r * t) :=
          add_le_add havg_t hdiv_le
      _ = C * (1 + Real.exp (|r| * Δ)) * Real.exp (r * t) := by ring
  · rw [decomposition_I_ge hg hΔ hΔt, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
    have hint_θ : IntervalIntegrable (fun θ ↦ movingAvg g θ t) volume 0 Δ :=
      ((continuousOn_movingAvg_left hg ht).mono
        fun _ (h : _ ∈ uIcc 0 Δ) ↦ (uIcc_of_le hΔ.le ▸ h).1).intervalIntegrable
    have hint_le : |∫ θ in (0 : ℝ)..Δ, movingAvg g θ t| ≤ Δ * (C * Real.exp (r * t)) := by
      simpa only [sub_zero] using
        abs_integral_le_of_const_bound hΔ.le hint_θ fun θ hθ ↦ h_avg θ hθ t ht
    calc Δ⁻¹ * |∫ θ in (0 : ℝ)..Δ, movingAvg g θ t|
        ≤ Δ⁻¹ * (Δ * (C * Real.exp (r * t))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hΔ.le)
      _ = C * Real.exp (r * t) := by field_simp [hΔ.ne']
      _ ≤ C * (1 + Real.exp (|r| * Δ)) * Real.exp (r * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hexp_pos : 0 ≤ Real.exp (|r| * Δ) := (Real.exp_pos _).le
          nlinarith

private noncomputable def zeroExtLyap {E : Type*} (f : ℝ → E) (t : ℝ) : E :=
  f (max t 0)

private lemma continuous_zeroExtLyap {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) : Continuous (zeroExtLyap f) :=
  hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

private lemma norm_movingAvg_le_of_exp_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x)
    {α ε K Δ : ℝ} (hK : 0 < K)
    (hx_bd : ∀ t ≥ 0, ‖x t‖ ≤ K * Real.exp ((α + ε) * t)) :
    ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤
        K * (1 + (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * Δ) * Real.exp (|α + ε| * Δ)) *
          Real.exp ((α + ε) * t) := by
  intro θ hθ t ht
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let a : ℝ := max (t - θ) 0
  let r : ℝ := α + ε
  have ha0 : 0 ≤ a := le_max_right _ _
  have hat : a ≤ t := max_le (sub_le_self t hθ.1) ht
  have hta : t - a ≤ Δ := by linarith [le_max_left (t - θ) 0, hθ.2]
  have hx_int : IntervalIntegrable x volume a t :=
    intervalIntegrable_of_continuousOn_Ici hx.continuousOn ha0 ht
  have hx_a : ‖x a‖ ≤ K * Real.exp (|r| * Δ) * Real.exp (r * t) := by
    calc ‖x a‖ ≤ K * Real.exp (r * a) := hx_bd a ha0
      _ ≤ K * (Real.exp (|r| * Δ) * Real.exp (r * t)) :=
          mul_le_mul_of_nonneg_left (exp_mul_le_exp_abs_lag hat hta) hK.le
      _ = K * Real.exp (|r| * Δ) * Real.exp (r * t) := by ring
  have hint_le : ‖∫ s in a..t, x s‖ ≤ Δ * (K * Real.exp (|r| * Δ) * Real.exp (r * t)) := by
    refine (norm_integral_le_of_const_bound hat hx_int fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_right hta (by positivity))
    have hts : t - s ≤ Δ := by linarith [hs.1, hta]
    calc ‖x s‖ ≤ K * Real.exp (r * s) := hx_bd s (ha0.trans hs.1)
      _ ≤ K * (Real.exp (|r| * Δ) * Real.exp (r * t)) :=
          mul_le_mul_of_nonneg_left (exp_mul_le_exp_abs_lag hs.2 hts) hK.le
      _ = K * Real.exp (|r| * Δ) * Real.exp (r * t) := by ring
  have hB_le : ‖B (∫ s in a..t, x s)‖ ≤
      ‖B‖ * Δ * (K * Real.exp (|r| * Δ) * Real.exp (r * t)) := by
    calc ‖B (∫ s in a..t, x s)‖ ≤ ‖B‖ * ‖∫ s in a..t, x s‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (Δ * (K * Real.exp (|r| * Δ) * Real.exp (r * t))) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = ‖B‖ * Δ * (K * Real.exp (|r| * Δ) * Real.exp (r * t)) := by ring
  rw [hx.movingAvg_eq hθ.1 ht]
  calc ‖x t - x a - B (∫ s in a..t, x s)‖
      ≤ ‖x t - x a‖ + ‖B (∫ s in a..t, x s)‖ := norm_sub_le _ _
    _ ≤ (‖x t‖ + ‖x a‖) + ‖B (∫ s in a..t, x s)‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (K * Real.exp (r * t) + K * Real.exp (|r| * Δ) * Real.exp (r * t)) +
          ‖B‖ * Δ * (K * Real.exp (|r| * Δ) * Real.exp (r * t)) :=
        add_le_add (add_le_add (hx_bd t ht) hx_a) hB_le
    _ = K * (1 + (1 + ‖B‖ * Δ) * Real.exp (|r| * Δ)) * Real.exp (r * t) := by ring

private lemma isLinearCaratheodorySolFrom_smul_id_coord {d : ℕ} {α : ℝ}
    {F y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsVectorSol (α • (1 : Matrix (Fin d) (Fin d) ℝ)) F y) (i : Fin d) :
    ODE.IsLinearCaratheodorySolFrom (α • ContinuousLinearMap.id ℝ ℝ)
      (fun t ↦ (F t).ofLp i) 0 (fun t ↦ (y t).ofLp i) := by
  rw [ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨continuousOn_coord_euclidean hy.continuousOn i, fun T hT ↦ ?_⟩
  have hF_int : IntervalIntegrable F volume 0 T := hy.intervalIntegrable hT.le
  let pi := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
  refine ⟨⟨pi.integrable_comp hF_int.1, pi.integrable_comp hF_int.2⟩, fun t ht ↦ ?_⟩
  have hy_t := hy.eq_add_intervalIntegral ht.1
  have hrhs_int := hy.intervalIntegrable_rhs ht.1
  have hproj := congrArg pi hy_t
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm pi hrhs_int] at hproj
  simpa [pi, smul_eq_mul] using hproj

private lemma shifted_x_rep_y {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x)
    (hy0 : y 0 = 0) (hy : IsVectorSol (c • (1 : Matrix (Fin d) (Fin d) ℝ)) F y)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = y t + NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x 0) +
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) A -
            c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (y s)) := by
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let z : ℝ → EuclideanSpace ℝ (Fin d) := x - y
  let G : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (B - c • I) (y s)
  have hz : IsVectorSol A G z := by
    rw [isVectorSol_def, ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hx.continuousOn.sub hy.continuousOn, fun T hT ↦ ?_⟩
    have hG_int : IntervalIntegrable G volume 0 T :=
      ((B - c • I).continuous.comp_continuousOn
        (hy.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT.le
    refine ⟨hG_int, fun r hr ↦ ?_⟩
    have h1 := hx.eq_add_intervalIntegral hr.1
    have h2 := hy.eq_add_intervalIntegral hr.1
    have hint := intervalIntegral.integral_sub
      (hx.intervalIntegrable_rhs hr.1) (hy.intervalIntegrable_rhs hr.1)
    have hfun : (fun s ↦ B (x s) + F s -
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) (y s) + F s)) =
        fun s ↦ B (z s) + G s := by
      ext s
      have hsmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) (y s) =
          c • y s := by
        rw [map_smul, map_one]
        rfl
      simp only [z, G, I, Pi.sub_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_sub, hsmul]
      abel_nf
    have hz0 : z 0 = x 0 := by simp [z, hy0]
    dsimp only [z]
    rw [Pi.sub_apply, h1, h2]
    calc x 0 + (∫ s in (0 : ℝ)..r, (B (x s) + F s)) -
          (y 0 + ∫ s in (0 : ℝ)..r,
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) (y s) + F s))
        = x 0 + ((∫ s in (0 : ℝ)..r, (B (x s) + F s)) -
            ∫ s in (0 : ℝ)..r,
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin d) (Fin d) ℝ)) (y s) +
                F s)) := by
            rw [hy0]; abel
      _ = z 0 + ∫ s in (0 : ℝ)..r, (B (z s) + G s) := by
          rw [← hint, hfun, hz0]
  have hvoc := hz.eq_variationOfConstants ht
  have hz0 : z 0 = x 0 := by simp [z, hy0]
  have hzt : z t = x t - y t := rfl
  rw [hzt, hz0] at hvoc
  rw [eq_add_of_sub_eq' hvoc]
  abel

private lemma vector_lyapunov_of_shifted_coord_lyapunov {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} {F x y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsVectorSol A F x) (hy0 : y 0 = 0)
    (hy : IsVectorSol (c • (1 : Matrix (Fin d) (Fin d) ℝ)) F y)
    (hy_le : ∀ i : Fin d,
      erealLyapunovExp (fun t ↦ |(y t).ofLp i|) ≤ (A.spectralAbscissa : EReal)) :
    erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
  by_cases hd : d = 0
  · subst hd
    refine (erealLyapunovExp_le_of_le (r₂ := fun _ ↦ (0 : ℝ))
      (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_).trans ?_
    · rw [Subsingleton.elim (x t) 0, norm_zero]
    · rw [erealLyapunovExp_def]
      simp
  have hne : NeZero d := ⟨hd⟩
  let α : ℝ := A.spectralAbscissa
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  refine (erealLyapunovExp_le_iff_of_continuousOn hx.continuousOn.norm
    (fun _ _ ↦ norm_nonneg _)).mpr fun ε hε ↦ ?_
  have hy_coord : ∀ i : Fin d, ∃ K > 0, ∀ t ≥ 0, |(y t).ofLp i| ≤ K * Real.exp ((α + ε) * t) :=
    fun i ↦ (erealLyapunovExp_le_iff_of_continuousOn
      (continuousOn_coord_euclidean hy.continuousOn i).abs
      (fun _ _ ↦ abs_nonneg _)).mp (hy_le i) ε hε
  choose Ki hKi_pos hKi_bd using hy_coord
  let K₁ : ℝ := 1 + ∑ i : Fin d, Ki i
  have hK₁_pos : 0 < K₁ := by
    have hsum_nn : 0 ≤ ∑ i : Fin d, Ki i := Finset.sum_nonneg fun i _ ↦ (hKi_pos i).le
    linarith
  have hy_norm_bd : ∀ t ≥ 0, ‖y t‖ ≤ K₁ * Real.exp ((α + ε) * t) := fun t ht ↦ by
    calc ‖y t‖ ≤ ∑ i : Fin d, |(y t).ofLp i| := norm_euclidean_le_sum_abs (y t)
      _ ≤ ∑ i : Fin d, Ki i * Real.exp ((α + ε) * t) :=
          Finset.sum_le_sum fun i _ ↦ hKi_bd i t ht
      _ = (∑ i : Fin d, Ki i) * Real.exp ((α + ε) * t) := (Finset.sum_mul _ _ _).symm
      _ ≤ K₁ * Real.exp ((α + ε) * t) := by
          gcongr
          linarith
  obtain ⟨K₂, hK₂_pos, hK₂_bd⟩ := exists_exp_spectralAbscissa_bound A (half_pos hε)
  let C : ℝ := K₁ + K₂ * ‖x 0‖ + K₂ * ‖B - c • I‖ * K₁ * (ε / 2)⁻¹
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hrep := shifted_x_rep_y hx hy0 hy ht
  have hx0_le : ‖NormedSpace.exp (t • B) (x 0)‖ ≤ (K₂ * ‖x 0‖) * Real.exp ((α + ε) * t) :=
    calc ‖NormedSpace.exp (t • B) (x 0)‖
        ≤ ‖NormedSpace.exp (t • B)‖ * ‖x 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K₂ * Real.exp ((α + ε / 2) * t)) * ‖x 0‖ :=
          mul_le_mul_of_nonneg_right (hK₂_bd t ht) (norm_nonneg _)
      _ ≤ (K₂ * Real.exp ((α + ε) * t)) * ‖x 0‖ := by
          gcongr
          nlinarith
      _ = (K₂ * ‖x 0‖) * Real.exp ((α + ε) * t) := by ring
  have hint_le : ‖∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • B) ((B - c • I) (y s))‖ ≤
      (K₂ * ‖B - c • I‖ * K₁ * (ε / 2)⁻¹) * Real.exp ((α + ε) * t) := by
    have hbd := norm_integral_clm_exp_bound_le
      (T := fun u : ℝ ↦ NormedSpace.exp (u • B))
      (f := fun s : ℝ ↦ (B - c • I) (y s))
      (differentiable_exp_smul_const ℝ B).continuous.continuousOn
      ((B - c • I).continuous.comp_continuousOn hy.continuousOn)
      (a := α + ε / 2) (b := α + ε) (C_T := K₂) (C_f := ‖B - c • I‖ * K₁)
      (by linarith) hK₂_pos.le (by positivity) ht hK₂_bd fun s hs ↦
        ((B - c • I).le_opNorm _).trans <| by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hy_norm_bd s hs) (norm_nonneg (B - c • I))
    simpa only [show α + ε - (α + ε / 2) = ε / 2 by ring, mul_assoc] using hbd
  rw [hrep]
  calc ‖y t + NormedSpace.exp (t • B) (x 0) +
          ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) ((B - c • I) (y s))‖
      ≤ ‖y t + NormedSpace.exp (t • B) (x 0)‖ +
          ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) ((B - c • I) (y s))‖ :=
        norm_add_le _ _
    _ ≤ (‖y t‖ + ‖NormedSpace.exp (t • B) (x 0)‖) +
          ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) ((B - c • I) (y s))‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (K₁ * Real.exp ((α + ε) * t) + (K₂ * ‖x 0‖) * Real.exp ((α + ε) * t)) +
          (K₂ * ‖B - c • I‖ * K₁ * (ε / 2)⁻¹) * Real.exp ((α + ε) * t) :=
        add_le_add (add_le_add (hy_norm_bd t ht) hx0_le) hint_le
    _ = C * Real.exp ((α + ε) * t) := by dsimp only [C]; ring

private lemma coord_unitSol_eq_exp_mul_integral {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsVectorUnitSol F y) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (y t).ofLp i = Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i := by
  have hyi := isVectorUnitSol_iff_forall_coord.mp hy i
  rw [hyi.eq_variationOfConstants ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma coord_unitSol_lyapunov_eq {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsVectorUnitSol F y) (i : Fin d) :
    erealLyapunovExp
        (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) =
      erealLyapunovExp (fun t ↦ |(y t).ofLp i|) :=
  erealLyapunovExp_congr_eventually <|
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only
      rw [coord_unitSol_eq_exp_mul_integral hy i ht]

private lemma movingAvg_norm_le_of_coord_bounds {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {r Δ : ℝ}
    (hcoord : ∀ i : Fin d, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      |(movingAvg F θ t).ofLp i| ≤ C * Real.exp (r * t)) :
    ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ C * Real.exp (r * t) := by
  choose Ci hCi_pos hCi_bd using hcoord
  refine ⟨1 + ∑ i : Fin d, Ci i, ?_, fun θ hθ t ht ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin d, Ci i := Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le
    linarith
  · calc ‖movingAvg F θ t‖ ≤ ∑ i : Fin d, |(movingAvg F θ t).ofLp i| :=
          norm_euclidean_le_sum_abs _
      _ ≤ ∑ i : Fin d, Ci i * Real.exp (r * t) :=
          Finset.sum_le_sum fun i _ ↦ hCi_bd i θ hθ t ht
      _ = (∑ i : Fin d, Ci i) * Real.exp (r * t) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ i : Fin d, Ci i) * Real.exp (r * t) := by
          gcongr
          linarith

end Helpers

/-! ### 3. Scalar Lyapunov-Exponent Lemma (`lemma.liapunovexponent`) -/

private lemma scalar_unit_movingAvg_bound_of_lyapunov {α : ℝ} (hα : 0 ≤ α) {g u : ℝ → ℝ}
    (hu : IsScalarUnitSol g u) (h_lyap : erealLyapunovExp (fun t ↦ |u t|) ≤ (α : EReal)) :
    ∀ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      |movingAvg g θ t| ≤ C * Real.exp ((α + ε) * t) := by
  intro Δ _ ε hε
  obtain ⟨K, hK, hu_bd⟩ := (erealLyapunovExp_le_iff_of_continuousOn hu.2.continuousOn.abs
    (fun _ _ ↦ abs_nonneg _)).mp h_lyap ε hε
  refine ⟨K * (2 + Δ), by positivity, fun θ hθ t ht ↦ ?_⟩
  let a : ℝ := max (t - θ) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hat : a ≤ t := max_le (sub_le_self t hθ.1) ht
  have hta : t - a ≤ Δ := by linarith [le_max_left (t - θ) 0, hθ.2]
  have hαε : 0 ≤ α + ε := by linarith
  have hexp_a : Real.exp ((α + ε) * a) ≤ Real.exp ((α + ε) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hat hαε)
  have hu_a : |u a| ≤ K * Real.exp ((α + ε) * t) :=
    (hu_bd a ha0).trans (mul_le_mul_of_nonneg_left hexp_a hK.le)
  have hint_u : IntervalIntegrable u volume a t :=
    intervalIntegrable_of_continuousOn_Ici hu.2.continuousOn ha0 ht
  have hint_le : |∫ s in a..t, u s| ≤ Δ * (K * Real.exp ((α + ε) * t)) :=
    (abs_integral_le_of_const_bound hat hint_u fun s hs ↦
      (hu_bd s (ha0.trans hs.1)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hαε)) hK.le)).trans
      (mul_le_mul_of_nonneg_right hta (by positivity))
  rw [hu.movingAvg_eq hθ.1 ht]
  calc |u t - u a + ∫ s in a..t, u s|
      ≤ |u t - u a| + |∫ s in a..t, u s| := abs_add_le _ _
    _ ≤ (|u t| + |u a|) + |∫ s in a..t, u s| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (K * Real.exp ((α + ε) * t) + K * Real.exp ((α + ε) * t)) +
          Δ * (K * Real.exp ((α + ε) * t)) := add_le_add (add_le_add (hu_bd t ht) hu_a) hint_le
    _ = K * (2 + Δ) * Real.exp ((α + ε) * t) := by ring

private lemma scalar_unit_lyapunov_of_movingAvg_bound {α : ℝ} (hα : 0 ≤ α) {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hu : IsScalarUnitSol g u)
    (h_avg : ∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      |movingAvg g θ t| ≤ C * Real.exp ((α + ε) * t)) :
    erealLyapunovExp (fun t ↦ |u t|) ≤ (α : EReal) := by
  obtain ⟨Δ, hΔ, hΔ_bd⟩ := h_avg
  refine (erealLyapunovExp_le_iff_of_continuousOn hu.2.continuousOn.abs
    (fun _ _ ↦ abs_nonneg _)).mpr fun ε hε ↦ ?_
  obtain ⟨C, hC, hC_bd⟩ := hΔ_bd ε hε
  let r : ℝ := α + ε
  let δ : ℝ → ℝ := fun s ↦ g s - movingAvg g Δ s / Δ
  let I : ℝ → ℝ := fun v ↦ ∫ s in (0 : ℝ)..v, δ s
  have hδ_cont : ContinuousOn δ (Ici 0) :=
    hg.sub ((continuousOn_movingAvg_right hg hΔ.le).div_const Δ)
  have hI_cont : ContinuousOn I (Ici 0) := continuousOn_primitive_Ici hδ_cont
  let C₁ : ℝ := C * (1 + Real.exp (|r| * Δ))
  have hC₁_pos : 0 < C₁ := by positivity
  have hI_bd : ∀ t ≥ 0, |I t| ≤ C₁ * Real.exp (r * t) :=
    integral_delta_abs_le_of_movingAvg_bound hg hΔ hC hC_bd
  let D : ℝ := Δ⁻¹ * C * (1 + α + ε)⁻¹ + C₁ + C₁ * (1 + α + ε)⁻¹
  have hD_pos : 0 < D := by positivity
  refine ⟨D, hD_pos, fun t ht ↦ ?_⟩
  have hrep := decomposition_y_rep_ave hg hu hΔ ht
  dsimp only at hrep
  change u t = Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg g Δ s) +
    I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s at hrep
  have hr1 : (-1 : ℝ) < r := by dsimp only [r]; linarith
  have hr_eq : r - (-1 : ℝ) = 1 + α + ε := by dsimp only [r]; ring
  have hint_fΔ_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg g Δ s| ≤
      C * (1 + α + ε)⁻¹ * Real.exp (r * t) := by
    have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg g Δ s =
        ∫ s in (0 : ℝ)..t, Real.exp ((-1 : ℝ) * (t - s)) * movingAvg g Δ s :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [neg_one_mul]
    rw [hcongr]
    simpa only [hr_eq] using
      abs_integral_exp_sub_mul_le (continuousOn_movingAvg_right hg hΔ.le) hr1 hC.le ht
        (hC_bd Δ ⟨hΔ.le, le_rfl⟩)
  have hint_I_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| ≤
      C₁ * (1 + α + ε)⁻¹ * Real.exp (r * t) := by
    have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s =
        ∫ s in (0 : ℝ)..t, Real.exp ((-1 : ℝ) * (t - s)) * I s :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [neg_one_mul]
    rw [hcongr]
    simpa only [hr_eq] using
      abs_integral_exp_sub_mul_le hI_cont hr1 hC₁_pos.le ht hI_bd
  rw [hrep]
  calc |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg g Δ s) +
          I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s|
      ≤ |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg g Δ s) + I t| +
          |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| := abs_sub _ _
    _ ≤ (|Δ⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg g Δ s| + |I t|) +
          |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Δ⁻¹ * (C * (1 + α + ε)⁻¹ * Real.exp (r * t)) + C₁ * Real.exp (r * t)) +
          C₁ * (1 + α + ε)⁻¹ * Real.exp (r * t) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hint_fΔ_le (inv_nonneg.mpr hΔ.le))
          (hI_bd t ht)) hint_I_le
    _ = D * Real.exp (r * t) := by dsimp only [D]; ring

/-- For $\alpha \ge 0$, $g \in C([0, \infty); \mathbb{R})$, and $u$ solving
$u'(t) = -u(t) + g(t)$ with $u(0) = 0$, $\limsup_{t \to \infty} \frac{\log|u(t)|}{t} \le \alpha$
holds if and only if there exists $\Delta > 0$ such that for all $\varepsilon > 0$ the moving
averages $g_\theta(t)$ ($\theta \in [0, \Delta]$) are $\mathrm{O}(e^{(\alpha+\varepsilon) t})$. -/
theorem lemma_liapunov_exponent {α : ℝ} (hα : 0 ≤ α) {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hu : IsScalarUnitSol g u) :
    erealLyapunovExp (fun t ↦ |u t|) ≤ (α : EReal) ↔
      ∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
        |movingAvg g θ t| ≤ C * Real.exp ((α + ε) * t) :=
  ⟨fun h ↦ ⟨1, one_pos, scalar_unit_movingAvg_bound_of_lyapunov hα hu h 1 one_pos⟩,
   scalar_unit_lyapunov_of_movingAvg_bound hα hg hu⟩

/-- Universal-lag variant of `lemma_liapunov_exponent`: equivalence with the $\forall \Delta > 0$
moving-average exponential growth condition. -/
theorem lemma_liapunov_exponent_forall {α : ℝ} (hα : 0 ≤ α) {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hu : IsScalarUnitSol g u) :
    erealLyapunovExp (fun t ↦ |u t|) ≤ (α : EReal) ↔
      ∀ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
        |movingAvg g θ t| ≤ C * Real.exp ((α + ε) * t) :=
  ⟨scalar_unit_movingAvg_bound_of_lyapunov hα hu,
   fun h ↦ scalar_unit_lyapunov_of_movingAvg_bound hα hg hu ⟨1, one_pos, h 1 one_pos⟩⟩

/-! ### 4. Multidimensional Preservation for Nonnegative Spectral Abscissa -/

/-- When $\alpha(A) \ge 0$, preservation of the upper Lyapunov exponent
$\limsup_{t \to \infty} \frac{\log\|x(t)\|}{t} \le \alpha(A)$ for a solution of
$x'(t) = A x(t) + F(t)$ is equivalent both to the componentwise unit-damping Lyapunov bound and to
exponentially bounded finite-lag moving averages of $F$. -/
theorem le_preservation {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x) :
    List.TFAE
      [∀ i : Fin d,
          erealLyapunovExp
            (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) ≤
            (A.spectralAbscissa : EReal),
       ∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
         ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t),
       erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal)] := by
  obtain ⟨y, hy_sol, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  have hy_coord_eq := coord_unitSol_lyapunov_eq hy_sol
  have hAB : (∀ i : Fin d,
      erealLyapunovExp
          (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) ≤
          (A.spectralAbscissa : EReal)) →
      ∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
        ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t) := by
    intro hA
    refine ⟨1, one_pos, fun ε hε ↦ movingAvg_norm_le_of_coord_bounds fun i ↦ ?_⟩
    obtain ⟨C, hC, hC_bd⟩ :=
      (lemma_liapunov_exponent_forall hα (continuousOn_coord_euclidean hF i)
        (isVectorUnitSol_iff_forall_coord.mp hy_sol i)).mp
        (by simpa only [hy_coord_eq i] using hA i) 1 one_pos ε hε
    refine ⟨C, hC, fun θ hθ t ht ↦ ?_⟩
    rw [movingAvg_coord_euclidean hF ht i]
    exact hC_bd θ hθ t ht
  have hBA : (∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
        ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) →
      ∀ i : Fin d,
        erealLyapunovExp
            (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) ≤
          (A.spectralAbscissa : EReal) := by
    rintro ⟨Δ, hΔ, hB⟩ i
    rw [hy_coord_eq i]
    refine (lemma_liapunov_exponent hα (continuousOn_coord_euclidean hF i)
      (isVectorUnitSol_iff_forall_coord.mp hy_sol i)).mpr ⟨Δ, hΔ, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hC_bd⟩ := hB ε hε
    refine ⟨C, hC, fun θ hθ t ht ↦ ?_⟩
    rw [← movingAvg_coord_euclidean hF ht i]
    exact (coord_abs_le_norm_euclidean _ i).trans (hC_bd θ hθ t ht)
  have hAC : (∀ i : Fin d,
      erealLyapunovExp
          (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) ≤
          (A.spectralAbscissa : EReal)) →
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
    intro hA
    have hy_vec : IsVectorSol ((-1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) F y := by
      rw [isVectorSol_def, map_smul, map_one, neg_one_smul]
      exact hy_sol.2
    exact vector_lyapunov_of_shifted_coord_lyapunov hx hy_sol.1 hy_vec fun i ↦ by
      simpa only [hy_coord_eq i] using hA i
  have hCA : erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) →
      ∀ i : Fin d,
        erealLyapunovExp
            (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) ≤
          (A.spectralAbscissa : EReal) := by
    intro hC i
    rw [hy_coord_eq i]
    refine (erealLyapunovExp_le_of_le (fun _ _ ↦ abs_nonneg _)
      (fun t _ ↦ coord_abs_le_norm_euclidean (y t) i)).trans ?_
    refine (erealLyapunovExp_le_iff_of_continuousOn hy_sol.2.continuousOn.norm
      (fun _ _ ↦ norm_nonneg _)).mpr fun ε hε ↦ ?_
    obtain ⟨K, hK, hx_bd⟩ := (erealLyapunovExp_le_iff_of_continuousOn hx.continuousOn.norm
      (fun _ _ ↦ norm_nonneg _)).mp hC ε hε
    let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    let B := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let α : ℝ := A.spectralAbscissa
    let r : ℝ := α + ε
    let D : ℝ := K + ‖x 0‖ + ‖I + B‖ * K * (1 + α + ε)⁻¹
    have hD_pos : 0 < D := by positivity
    refine ⟨D, hD_pos, fun t ht ↦ ?_⟩
    have hrep := decomposition_y_rep_x hx hy_sol ht
    have hexp_neg : Real.exp (-t) ≤ Real.exp (r * t) :=
      Real.exp_le_exp.mpr (by dsimp only [r]; nlinarith)
    have hint_le : ‖∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • ((I + B) (x s))‖ ≤
        (‖I + B‖ * K * (1 + α + ε)⁻¹) * Real.exp (r * t) := by
      have hbd := norm_integral_clm_exp_bound_le
        (T := fun u : ℝ ↦ Real.exp (-u) • (I + B)) (f := x)
        ((Real.continuous_exp.comp continuous_id.neg).smul continuous_const).continuousOn
        hx.continuousOn (a := (-1 : ℝ)) (b := r) (by dsimp only [r]; linarith)
        (norm_nonneg _) hK.le ht
        (fun u _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, neg_one_mul])
        hx_bd
      simpa only [smul_apply,
        show r - (-1 : ℝ) = 1 + α + ε by dsimp only [r]; ring, mul_assoc] using hbd
    rw [hrep]
    calc ‖x t - Real.exp (-t) • x 0 -
            ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • ((I + B) (x s))‖
        ≤ ‖x t - Real.exp (-t) • x 0‖ +
            ‖∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • ((I + B) (x s))‖ := norm_sub_le _ _
      _ ≤ (‖x t‖ + ‖Real.exp (-t) • x 0‖) +
            ‖∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • ((I + B) (x s))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (K * Real.exp (r * t) + ‖x 0‖ * Real.exp (r * t)) +
            (‖I + B‖ * K * (1 + α + ε)⁻¹) * Real.exp (r * t) := by
          have hx0_le : ‖Real.exp (-t) • x 0‖ ≤ ‖x 0‖ * Real.exp (r * t) := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
            exact mul_le_mul_of_nonneg_left hexp_neg (norm_nonneg _)
          exact add_le_add (add_le_add (hx_bd t ht) hx0_le) hint_le
      _ = D * Real.exp (r * t) := by dsimp only [D]; ring
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr
      ⟨hAB, List.isChain_cons_cons.mpr ⟨fun h ↦ hAC (hBA h), .singleton _⟩⟩)
    hCA

/-- Moving-average equivalence `(B) ↔ (C)` from `le_preservation`. -/
theorem le_preservation_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x) :
    (∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) ↔
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) :=
  (le_preservation hF hα hx).out 2 3

/-- Componentwise unit-damping Lyapunov equivalence `(A) ↔ (C)` from `le_preservation`. -/
theorem le_preservation_coord_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x) :
    (∀ i : Fin d,
      erealLyapunovExp
          (fun t ↦ |Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F s).ofLp i|) ≤
        (A.spectralAbscissa : EReal)) ↔
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) :=
  (le_preservation hF hα hx).out 1 3

/-- Componentwise unit-interval moving-average equivalence `(B') ↔ (C)` from
`le_preservation`. -/
theorem le_preservation_coord_box_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x) :
    (∀ i : Fin d, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 1, ∀ t ≥ 0,
      |(movingAvg F θ t).ofLp i| ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) ↔
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
  constructor
  · intro hbox
    refine (le_preservation_iff hF hα hx).mp ⟨1, one_pos, fun ε hε ↦ ?_⟩
    exact movingAvg_norm_le_of_coord_bounds fun i ↦ hbox i ε hε
  · intro hC i ε hε
    obtain ⟨y, hy_sol, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
    have hA := (le_preservation_coord_iff hF hα hx).mpr hC i
    have hyi_lyap : erealLyapunovExp (fun t ↦ |(y t).ofLp i|) ≤ (A.spectralAbscissa : EReal) :=
      (coord_unitSol_lyapunov_eq hy_sol i) ▸ hA
    obtain ⟨C, hC_pos, hC_bd⟩ := (lemma_liapunov_exponent_forall hα
      (continuousOn_coord_euclidean hF i) (isVectorUnitSol_iff_forall_coord.mp hy_sol i)).mp
      hyi_lyap 1 one_pos ε hε
    refine ⟨C, hC_pos, fun θ hθ t ht ↦ ?_⟩
    rw [movingAvg_coord_euclidean hF ht i]
    exact hC_bd θ hθ t ht

/-! ### 5. Sign-Free Shifted Scalar Lemma and Unconditional Preservation -/

/-- For any $\alpha \in \mathbb{R}$ (positive, zero, or negative) and any solution of
$u'(t) = \alpha u(t) + g(t)$ with $u(0) = 0$, uniform exponential growth
$\mathrm{O}(e^{(\alpha+\varepsilon) t})$ of the moving averages $g_\theta(t)$ for
$\theta \in [0, \Delta]$ implies $\limsup_{t \to \infty} \frac{\log|u(t)|}{t} \le \alpha$. -/
theorem scalar_shifted_exp_lyapunov {α : ℝ} {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hu0 : u 0 = 0)
    (hu : ODE.IsLinearCaratheodorySolFrom (α • ContinuousLinearMap.id ℝ ℝ) g 0 u)
    (h_avg : ∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      |movingAvg g θ t| ≤ C * Real.exp ((α + ε) * t)) :
    erealLyapunovExp (fun t ↦ |u t|) ≤ (α : EReal) := by
  obtain ⟨Δ, hΔ, hΔ_bd⟩ := h_avg
  have hu_sol : IsScalarSol (-α) g u := by
    rw [isScalarSol_def, neg_smul, neg_neg]
    exact hu
  refine (erealLyapunovExp_le_iff_of_continuousOn hu.continuousOn.abs
    (fun _ _ ↦ abs_nonneg _)).mpr fun ε hε ↦ ?_
  obtain ⟨C, hC, hC_bd⟩ := hΔ_bd ε hε
  let r : ℝ := α + ε
  let δ : ℝ → ℝ := fun s ↦ g s - movingAvg g Δ s / Δ
  let G : ℝ → ℝ := fun s ↦ ∫ v in (0 : ℝ)..s, δ v
  have hδ_cont : ContinuousOn δ (Ici 0) :=
    hg.sub ((continuousOn_movingAvg_right hg hΔ.le).div_const Δ)
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_primitive_Ici hδ_cont
  let C₁ : ℝ := C * (1 + Real.exp (|r| * Δ))
  have hC₁_pos : 0 < C₁ := by positivity
  have hG_bd : ∀ t ≥ 0, |G t| ≤ C₁ * Real.exp (r * t) :=
    integral_delta_abs_le_of_movingAvg_bound hg hΔ hC hC_bd
  let D : ℝ := C₁ + |α| * C₁ * ε⁻¹ + Δ⁻¹ * C * ε⁻¹
  have hD_pos : 0 < D := by positivity
  refine ⟨D, hD_pos, fun t ht ↦ ?_⟩
  let δ₀ : ℝ → ℝ := zeroExtLyap δ
  have hδ₀ : Continuous δ₀ := continuous_zeroExtLyap hδ_cont
  let G₀ : ℝ → ℝ := fun v ↦ ∫ s in (0 : ℝ)..v, δ₀ s
  have hG₀_eq : ∀ s ∈ uIcc (0 : ℝ) t, G₀ s = G s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hs.1] at hv
    simp [δ₀, zeroExtLyap, δ, max_eq_left hv.1]
  have hG₀_deriv : ∀ s : ℝ, HasDerivAt G₀ (δ₀ s) s := fun s ↦
    (hδ₀.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hprod_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun v ↦ Real.exp (-α * v) * G₀ v)
        (-α * Real.exp (-α * s) * G₀ s + Real.exp (-α * s) * δ₀ s) s := fun s _ ↦ by
    have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-α))
    refine (de.mul (hG₀_deriv s)).congr_deriv ?_
    simp only [Function.comp_def, id_eq]
    ring
  have hG₀_cont : Continuous G₀ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hG₀_deriv s).continuousAt
  have hprod_cont : Continuous fun s ↦ -α * Real.exp (-α * s) * G₀ s + Real.exp (-α * s) * δ₀ s :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      hG₀_cont).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hδ₀)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
    (hprod_cont.intervalIntegrable 0 t)
  simp only [mul_zero, Real.exp_zero, G₀, intervalIntegral.integral_same, sub_zero] at hftc
  have h1_int : IntervalIntegrable (fun s ↦ -α * Real.exp (-α * s) * G₀ s) volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      hG₀_cont).intervalIntegrable 0 t
  have h2_int : IntervalIntegrable (fun s ↦ Real.exp (-α * s) * δ₀ s) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hδ₀).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add h1_int h2_int] at hftc
  have hc1 : (∫ s in (0 : ℝ)..t, -α * Real.exp (-α * s) * G₀ s) =
      -α * (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * G s) := by
    have hcongr : (∫ s in (0 : ℝ)..t, -α * Real.exp (-α * s) * G₀ s) =
        ∫ s in (0 : ℝ)..t, (-α) * (Real.exp (-α * s) * G s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [hG₀_eq s hs]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hc2 : (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * δ₀ s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * δ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simp [δ₀, zeroExtLyap, δ, max_eq_left hs.1]
  have hG₀t : (∫ s in (0 : ℝ)..t, δ₀ s) = G t := hG₀_eq t right_mem_uIcc
  rw [hc1, hc2, hG₀t] at hftc
  have hmul := congrArg (fun v ↦ Real.exp (α * t) * v) hftc
  have hexp_inv : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
    rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero]
  have hexp_G : Real.exp (α * t) * (-α * ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * G s) =
      -α * ∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hexp_δ : Real.exp (α * t) * (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * δ s) =
      ∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * δ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmul_rhs : Real.exp (α * t) * (Real.exp (-α * t) * G t) = G t := by
    rw [← mul_assoc, hexp_inv, one_mul]
  rw [mul_add, hexp_G, hexp_δ, hmul_rhs] at hmul
  have hibp : (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * δ s) =
      G t + α * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s) := by
    linarith
  have hsplit_g : (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * g s) =
      (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * δ s) +
        Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * movingAvg g Δ s) := by
    have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (α * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have h1 : IntervalIntegrable (fun s ↦ Real.exp (α * (t - s)) * δ s) volume 0 t :=
      ((hcont_exp.continuousOn.mul hδ_cont).mono
        fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht ▸ h).1).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ Δ⁻¹ * (Real.exp (α * (t - s)) * movingAvg g Δ s))
        volume 0 t :=
      ((continuousOn_const.mul
        (hcont_exp.continuousOn.mul (continuousOn_movingAvg_right hg hΔ.le))).mono
        fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht ▸ h).1).intervalIntegrable
    have hfun : (fun s ↦ Real.exp (α * (t - s)) * g s) =
        fun s ↦ Real.exp (α * (t - s)) * δ s +
          Δ⁻¹ * (Real.exp (α * (t - s)) * movingAvg g Δ s) := by
      ext s
      dsimp only [δ]
      ring
    rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  have hu_rep : u t = G t + α * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s) +
      Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * movingAvg g Δ s) := by
    have hvoc := hu_sol.eq_variationOfConstants ht
    rw [hu0, mul_zero, zero_add] at hvoc
    have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (-(-α) * (t - s)) * g s) =
        ∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * g s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [neg_neg]
    rw [hvoc, hcongr, hsplit_g, hibp]
  have hrα : α < r := by dsimp only [r]; linarith
  have hr_eq : r - α = ε := by dsimp only [r]; ring
  have hint_G_le : |∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s| ≤
      C₁ * ε⁻¹ * Real.exp (r * t) := by
    simpa only [hr_eq] using abs_integral_exp_sub_mul_le hG_cont hrα hC₁_pos.le ht hG_bd
  have hint_avg_le : |∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * movingAvg g Δ s| ≤
      C * ε⁻¹ * Real.exp (r * t) := by
    simpa only [hr_eq] using
      abs_integral_exp_sub_mul_le (continuousOn_movingAvg_right hg hΔ.le) hrα hC.le ht
        (hC_bd Δ ⟨hΔ.le, le_rfl⟩)
  rw [hu_rep]
  calc |G t + α * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s) +
          Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * movingAvg g Δ s)|
      ≤ |G t + α * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s)| +
          |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * movingAvg g Δ s)| := abs_add_le _ _
    _ ≤ (|G t| + |α * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * G s)|) +
          |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (α * (t - s)) * movingAvg g Δ s)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (C₁ * Real.exp (r * t) + |α| * (C₁ * ε⁻¹ * Real.exp (r * t))) +
          Δ⁻¹ * (C * ε⁻¹ * Real.exp (r * t)) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
        exact add_le_add (add_le_add (hG_bd t ht)
          (mul_le_mul_of_nonneg_left hint_G_le (abs_nonneg α)))
          (mul_le_mul_of_nonneg_left hint_avg_le (inv_nonneg.mpr hΔ.le))
    _ = D * Real.exp (r * t) := by dsimp only [D]; ring

private lemma le_preservation_all_mp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x)
    (h_avg : ∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) :
    erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
  let α : ℝ := A.spectralAbscissa
  obtain ⟨Δ, hΔ, hΔ_bd⟩ := h_avg
  obtain ⟨y, hy0, hy_sol, _⟩ :=
    IsVectorSol.exists_eq_variationOfConstants (α • (1 : Matrix (Fin d) (Fin d) ℝ)) hF 0
  have hy_le : ∀ i : Fin d, erealLyapunovExp (fun t ↦ |(y t).ofLp i|) ≤ (α : EReal) := by
    intro i
    refine scalar_shifted_exp_lyapunov (continuousOn_coord_euclidean hF i) (by simp [hy0])
      (isLinearCaratheodorySolFrom_smul_id_coord hy_sol i) ⟨Δ, hΔ, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hC_bd⟩ := hΔ_bd ε hε
    refine ⟨C, hC, fun θ hθ t ht ↦ ?_⟩
    rw [← movingAvg_coord_euclidean hF ht i]
    exact (coord_abs_le_norm_euclidean _ i).trans (hC_bd θ hθ t ht)
  exact vector_lyapunov_of_shifted_coord_lyapunov hx hy0 hy_sol hy_le

private lemma le_preservation_all_mpr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x)
    (h_lyap : erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal)) :
    ∀ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t) := by
  intro Δ hΔ ε hε
  obtain ⟨K, hK, hx_bd⟩ := (erealLyapunovExp_le_iff_of_continuousOn hx.continuousOn.norm
    (fun _ _ ↦ norm_nonneg _)).mp h_lyap ε hε
  refine ⟨K * (1 + (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * Δ) *
      Real.exp (|A.spectralAbscissa + ε| * Δ)), by positivity, ?_⟩
  exact norm_movingAvg_le_of_exp_bound hx hK hx_bd

/-- For any real square matrix $A$ (regardless of the sign of $\alpha(A)$),
$F \in C([0, \infty); \mathbb{R}^d)$, and $x$ solving $x'(t) = A x(t) + F(t)$,
$\limsup_{t \to \infty} \frac{\log\|x(t)\|}{t} \le \alpha(A)$ holds if and only if there exists
$\Delta > 0$ such that for all $\varepsilon > 0$ the moving averages $F_\theta(t)$
($\theta \in [0, \Delta]$) are $\mathrm{O}(e^{(\alpha(A)+\varepsilon) t})$. -/
theorem le_preservation_all {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) :
    (∃ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) ↔
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) :=
  ⟨le_preservation_all_mp hF hx,
   fun h ↦ ⟨1, one_pos, le_preservation_all_mpr hx h 1 one_pos⟩⟩

/-- Universal-lag variant of `le_preservation_all`: equivalence with the $\forall \Delta > 0$
moving-average exponential growth condition. -/
theorem le_preservation_all_forall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) :
    (∀ Δ > 0, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) ↔
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) :=
  ⟨fun h ↦ le_preservation_all_mp hF hx ⟨1, one_pos, h 1 one_pos⟩,
   le_preservation_all_mpr hx⟩

/-- Componentwise unit-interval moving-average characterisation from `le_preservation_all`
(`(\text{A}') ↔ (\text{B})`). -/
theorem le_preservation_all_coord {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) :
    (∀ i : Fin d, ∀ ε > 0, ∃ C > 0, ∀ θ ∈ Icc 0 1, ∀ t ≥ 0,
      |(movingAvg F θ t).ofLp i| ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)) ↔
      erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
  constructor
  · intro hcoord
    refine (le_preservation_all hF hx).mp ⟨1, one_pos, fun ε hε ↦ ?_⟩
    exact movingAvg_norm_le_of_coord_bounds fun i ↦ hcoord i ε hε
  · intro hlyap i ε hε
    obtain ⟨C, hC_pos, hC_bd⟩ := (le_preservation_all_forall hF hx).mpr hlyap 1 one_pos ε hε
    exact ⟨C, hC_pos, fun θ hθ t ht ↦ (coord_abs_le_norm_euclidean _ i).trans (hC_bd θ hθ t ht)⟩

/-! ### 6. Non-Vacuity 2D Non-Diagonal Witness -/

/-- Non-vacuity witness for `le_preservation_all` on a genuine 2D non-diagonal matrix with
strictly negative spectral abscissa $\alpha(A) = -1 < 0$ and strictly nonzero continuous forcing
$F(t) = e^{-2t} e_0$. -/
theorem exists_le_preservation_all_non_diag_neg_spectralAbscissa_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F x : ℝ → EuclideanSpace ℝ (Fin 2)),
      A 0 1 ≠ 0 ∧ A.spectralAbscissa = -1 ∧ A.spectralAbscissa < 0 ∧
        ContinuousOn F (Ici 0) ∧ (∀ t, F t ≠ 0) ∧ x 0 ≠ 0 ∧
        IsVectorSol A F x ∧
        (∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ Real.exp 1 * Real.exp (-t)) ∧
        erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![0, -2]]
  have hA01 : A 0 1 ≠ 0 := by
    simp [A]
  have hA_upper : A.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hA_char : A.charpoly =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)) := by
    rw [Matrix.charpoly_of_isUpperTriangular A hA_upper, Fin.prod_univ_two]
    simp [A]
  have hA_spec : A.spectralAbscissa = -1 := by
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly]
    have hset : Complex.re '' {z : ℂ | Polynomial.aeval z A.charpoly = 0} = {-1, -2} := by
      ext r
      simp only [mem_image, mem_ofPred_eq, hA_char, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
        mul_eq_zero, sub_eq_zero, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨z, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨(-1 : ℂ), Or.inl (by simp), by simp⟩
        · exact ⟨(-2 : ℂ), Or.inr (by simp), by simp⟩
    rw [hset]
    exact le_antisymm (csSup_le (by simp) fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
      (le_csSup ⟨-1, fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num⟩ (by simp))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0 ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    simp [he0_norm] at hnorm
  have he1_ne : e1 ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    simp [e1] at hnorm
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-2 * t) • e0
  have hF_cont : ContinuousOn F (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      continuousOn_const
  have hF_ne : ∀ t, F t ≠ 0 := fun t ↦ smul_ne_zero (Real.exp_pos _).ne' he0_ne
  obtain ⟨x, hx0, hx_sol, _⟩ := IsVectorSol.exists_eq_variationOfConstants A hF_cont e1
  have havg_bd : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      ‖movingAvg F θ t‖ ≤ Real.exp 1 * Real.exp (-t) := by
    intro θ hθ t ht
    let a : ℝ := max (t - θ) 0
    have ha0 : 0 ≤ a := le_max_right _ _
    have hat : a ≤ t := max_le (sub_le_self t hθ.1) ht
    have hta : t - a ≤ 1 := by linarith [le_max_left (t - θ) 0, hθ.2]
    have hF_int : IntervalIntegrable F volume a t :=
      intervalIntegrable_of_continuousOn_Ici hF_cont ha0 ht
    rw [movingAvg_def]
    refine (norm_integral_le_of_const_bound (M := Real.exp 1 * Real.exp (-t))
      hat hF_int fun s hs ↦ ?_).trans ?_
    · have hs0 : 0 ≤ s := ha0.trans hs.1
      have hts : t - s ≤ 1 := by linarith [hs.1, hta]
      have h_exp : Real.exp (-2 * s) ≤ Real.exp 1 * Real.exp (-t) := by
        have hle1 : -2 * s ≤ -s := by linarith
        have hle2 : -s ≤ 1 + -t := by linarith
        exact (Real.exp_le_exp.mpr (hle1.trans hle2)).trans_eq (Real.exp_add 1 (-t))
      simpa only [F, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he0_norm, mul_one]
        using h_exp
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hta (by positivity)
  have hlyap : erealLyapunovExp (fun t ↦ ‖x t‖) ≤ (A.spectralAbscissa : EReal) := by
    refine (le_preservation_all hF_cont hx_sol).mp ⟨1, one_pos, fun ε hε ↦ ?_⟩
    refine ⟨Real.exp 1, Real.exp_pos 1, fun θ hθ t ht ↦ ?_⟩
    refine (havg_bd θ hθ t ht).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
    rw [hA_spec]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact ⟨A, F, x, hA01, hA_spec, by linarith, hF_cont, hF_ne, by rwa [hx0], hx_sol,
    havg_bd, hlyap⟩

end Papers.arxiv_2410_16421
