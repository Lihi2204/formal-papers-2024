module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.Goursat
public import Papers.arxiv_2407_12205.GoursatRegularity
public import Papers.arxiv_2407_12205.GoursatVolterra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Transformation Operator, Formula `(2.10)`, and Lemma 2 (`\label{main}`)

Defines the Goursat integral transformation operator `transformOp` (`(2.4)`), establishes `C^{1,2}`
regularity and first-order derivative formulas (`isC12On_transformOp_of_goursatKernel`), proves
the second-order spatial differentiation identity `(2.10)` (`\label{saboromond}`,
`dxx_integral_transformOp`), and proves `Lemma 2` (`\label{main}`, `lemma2_main`) together with
a joint non-vacuity witness (`lemma2_main_nonvacuous`).

## Main declarations

* `Papers.«arxiv-2407.12205».transformOp`: `u(t, x) + ∫_0^x K(x, y) u(t, y) dy`.
* `Papers.«arxiv-2407.12205».isC12On_transformOp_of_goursatKernel`: `C^{1,2}` regularity and
  `dt`/`dx` identities for `transformOp`.
* `Papers.«arxiv-2407.12205».dxx_integral_transformOp`: second-order identity `(2.10)`.
* `Papers.«arxiv-2407.12205».lemma2_main`: transformed PDE and `x = 0` Cauchy data (`Lemma 2`).
* `Papers.«arxiv-2407.12205».lemma2_main_nonvacuous`: joint non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, Lemma 2 (`\label{main}`, `(2.4)`, `(2.10)` `\label{saboromond}`, lines 749–885):
    `transformOp`, `isC12On_transformOp_of_goursatKernel`, `dxx_integral_transformOp`,
    `lemma2_main`.

## Formalization notes

In `main.tex` (`arXiv:2407.12205v1`, line 777), equation `(2.4)`
contains a minor typographical error writing `\partial_x \widetilde u(t, 0)` instead of
`\partial_x u(t, 0)` (`\widetilde u` is unbound in Lemma 2; line 802 and applications at lines 946,
1130 use `\partial_x u(t, 0)`). `lemma2_main` states the corrected identity
`dx ℓ ṽ t 0 = dx ℓ u t 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Transformation Operator Definition and Parametric Calculus Helpers -/

section TransformOperator

/-- Integral transformation operator `(u + K u)(t, x) := u(t, x) + ∫_0^x K(x, y) u(t, y) dy`. -/
def transformOp {N : ℕ} (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (u : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : Fin N → ℂ :=
  u t x + ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y

theorem transformOp_def {N : ℕ} (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (u : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) :
    transformOp K u t x = u t x + ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y := by rfl

@[simp]
theorem transformOp_apply {N : ℕ} (K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (u : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) :
    transformOp K u t x = u t x + ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y := by rfl

private lemma mvt_sub_smul_le_complex {f f' : ℝ → ℂ} {v : ℂ} {a b ε : ℝ}
    (hderiv : ∀ t ∈ Icc (min a b) (max a b),
      HasDerivWithinAt f (f' t) (Icc (min a b) (max a b)) t)
    (hbound : ∀ t ∈ Icc (min a b) (max a b), ‖f' t - v‖ ≤ ε) :
    ‖f b - f a - (b - a) • v‖ ≤ ε * |b - a| := by
  let g : ℝ → ℂ := fun t ↦ f t - t • v
  have hg : ∀ t ∈ Icc (min a b) (max a b),
      HasDerivWithinAt g (f' t - v) (Icc (min a b) (max a b)) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ t • v) v (Icc (min a b) (max a b)) t := by
      simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
    exact (hderiv t ht).sub hlin
  have hmv := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hbound ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have heq : g b - g a = f b - f a - (b - a) • v := by simp only [g, sub_smul]; abel
  simpa [Real.norm_eq_abs, heq] using hmv

private lemma abs_sub_le_min_max {a b t : ℝ} (ht : t ∈ Icc (min a b) (max a b)) :
    |t - a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]; linarith [ht.2]
  · rw [min_eq_right h, max_eq_left h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]; linarith [ht.1]

private lemma hasDerivWithinAt_integral_right_param {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F Fx : ℝ → ℝ → ℂ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (omegaClosed ℓ))
    (hFx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Fx p.1 p.2) (omegaClosed ℓ))
    (hderiv : ∀ y ∈ Icc 0 ℓ, ∀ x ∈ Icc y ℓ,
      HasDerivWithinAt (fun s ↦ F s y) (Fx x y) (Icc y ℓ) x) :
    ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun s ↦ ∫ y in (0 : ℝ)..s, F s y)
        (F x x + ∫ y in (0 : ℝ)..x, Fx x y) (Icc 0 ℓ) x := by
  intro x hx
  obtain ⟨M, hM⟩ := (isCompact_omegaClosed ℓ).exists_bound_of_continuousOn hFx_cont
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, 0) (mem_omegaClosed_iff.mpr ⟨le_rfl, le_rfl, hℓ.le⟩))
  have huc_F := (isCompact_omegaClosed ℓ).uniformContinuousOn_of_continuous hF_cont
  have huc_Fx := (isCompact_omegaClosed ℓ).uniformContinuousOn_of_continuous hFx_cont
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₁ := ε / (ℓ + 3)
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_F ε₁ hε₁
  obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_Fx ε₁ hε₁
  let δ₃ := ε₁ / (M + 1)
  have hδ₃ : 0 < δ₃ := div_pos hε₁ (by linarith)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun {s} ⟨hs_b, hs⟩ ↦ ?_⟩
  dsimp only
  rw [Metric.mem_ball, Real.dist_eq] at hs_b
  have hInt_Fs : ∀ a b, 0 ≤ a → a ≤ b → b ≤ s →
      IntervalIntegrable (fun y ↦ F s y) volume a b := fun a b ha hab hbs ↦ by
    have hc : ContinuousOn (fun y ↦ F s y) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        mem_omegaClosed_iff.mpr ⟨ha.trans hy.1, hy.2.trans hbs, hs.2⟩
    exact hc.intervalIntegrable
  have hInt_Fx : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun y ↦ F x y) volume a b := fun a b ha hab hbx ↦ by
    have hc : ContinuousOn (fun y ↦ F x y) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        mem_omegaClosed_iff.mpr ⟨ha.trans hy.1, hy.2.trans hbx, hx.2⟩
    exact hc.intervalIntegrable
  have hInt_Fxd : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun y ↦ Fx x y) volume a b := fun a b ha hab hbx ↦ by
    have hc : ContinuousOn (fun y ↦ Fx x y) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hFx_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        mem_omegaClosed_iff.mpr ⟨ha.trans hy.1, hy.2.trans hbx, hx.2⟩
    exact hc.intervalIntegrable
  have hmvt_pt : ∀ y, 0 ≤ y → y ≤ min s x →
      ‖F s y - F x y - (s - x) • Fx x y‖ ≤ ε₁ * |s - x| := fun y hy0 hymin ↦ by
    have hsub : Icc (min x s) (max x s) ⊆ Icc y ℓ := fun r hr ↦
      ⟨hymin.trans ((le_min_iff.mpr ⟨min_le_right _ _, min_le_left _ _⟩).trans hr.1),
        hr.2.trans (max_le hx.2 hs.2)⟩
    have hyℓ : y ∈ Icc 0 ℓ := ⟨hy0, (hymin.trans (min_le_right _ _)).trans hx.2⟩
    refine mvt_sub_smul_le_complex (fun r hr ↦ (hderiv y hyℓ r (hsub hr)).mono hsub) fun r hr ↦ ?_
    have hmem : (r, y) ∈ omegaClosed ℓ :=
      mem_omegaClosed_iff.mpr ⟨hy0, (hsub hr).1, (hsub hr).2⟩
    have hmem_x : (x, y) ∈ omegaClosed ℓ :=
      mem_omegaClosed_iff.mpr ⟨hy0, hymin.trans (min_le_right _ _), hx.2⟩
    have hdist : dist (r, y) (x, y) < δ₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt ((abs_sub_le_min_max hr).trans_lt (hs_b.trans_le
        ((min_le_left _ _).trans' (min_le_right _ _)))) hδ₂
    exact (dist_eq_norm (Fx r y) (Fx x y) ▸ hδ₂_uc (r, y) hmem (x, y) hmem_x hdist).le
  have hMbd_le : M * |s - x| ≤ ε₁ := by
    have hle : |s - x| ≤ δ₃ := (hs_b.trans_le ((min_le_right _ _).trans' (min_le_right _ _))).le
    calc M * |s - x| ≤ M * δ₃ := mul_le_mul_of_nonneg_left hle hM0
      _ ≤ (M + 1) * δ₃ := mul_le_mul_of_nonneg_right (by linarith) hδ₃.le
      _ = ε₁ := by simp only [δ₃]; field_simp
  have heps_bd : (ℓ * ε₁ + 2 * ε₁) ≤ ε := by
    simp only [ε₁]
    rw [show ℓ * (ε / (ℓ + 3)) + 2 * (ε / (ℓ + 3)) = (ℓ + 2) * ε / (ℓ + 3) by ring,
      div_le_iff₀ (by linarith)]
    nlinarith [hε.le]
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs]
  rcases le_total x s with hxs | hsx
  · have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hInt_Fs 0 x le_rfl hx.1 hxs) (hInt_Fs x s hx.1 hxs le_rfl)
    have h1 : ‖∫ y in (0 : ℝ)..x, (F s y - F x y - (s - x) • Fx x y)‖ ≤ (ℓ * ε₁) * |s - x| := by
      have hle : ∀ y ∈ Ioc 0 x, ‖F s y - F x y - (s - x) • Fx x y‖ ≤ ε₁ * |s - x| := fun y hy ↦
        hmvt_pt y hy.1.le (le_min (hy.2.trans hxs) hy.2)
      calc ‖_‖ ≤ ∫ _y in (0 : ℝ)..x, (ε₁ * |s - x|) :=
            intervalIntegral.norm_integral_le_of_norm_le hx.1 (ae_of_all _ hle)
              intervalIntegrable_const
        _ = x * (ε₁ * |s - x|) := by simp; ring
        _ ≤ ℓ * (ε₁ * |s - x|) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
        _ = (ℓ * ε₁) * |s - x| := by ring
    have h2 : ‖∫ y in x..s, (F s y - F x x)‖ ≤ ε₁ * |s - x| := by
      have hle : ∀ y ∈ Ioc x s, ‖F s y - F x x‖ ≤ ε₁ := fun y hy ↦ by
        have hmem_s : (s, y) ∈ omegaClosed ℓ :=
          mem_omegaClosed_iff.mpr ⟨hx.1.trans hy.1.le, hy.2, hs.2⟩
        have hmem_x : (x, x) ∈ omegaClosed ℓ := mem_omegaClosed_iff.mpr ⟨hx.1, le_rfl, hx.2⟩
        have hdist : dist (s, y) (x, x) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hyx : |y - x| ≤ |s - x| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le), abs_of_nonneg (sub_nonneg.mpr hxs)]
            linarith [hy.2]
          exact max_lt (hs_b.trans_le (min_le_left _ _))
            (hyx.trans_lt (hs_b.trans_le (min_le_left _ _)))
        exact (dist_eq_norm (F s y) (F x x) ▸ hδ₁_uc (s, y) hmem_s (x, x) hmem_x hdist).le
      calc ‖_‖ ≤ ∫ _y in x..s, ε₁ :=
            intervalIntegral.norm_integral_le_of_norm_le hxs (ae_of_all _ hle)
              intervalIntegrable_const
        _ = (s - x) * ε₁ := by simp
        _ = ε₁ * |s - x| := by rw [abs_of_nonneg (sub_nonneg.mpr hxs)]; ring
    have heq : (∫ y in (0 : ℝ)..s, F s y) - (∫ y in (0 : ℝ)..x, F x y) -
          (s - x) • (F x x + ∫ y in (0 : ℝ)..x, Fx x y) =
        (∫ y in (0 : ℝ)..x, (F s y - F x y - (s - x) • Fx x y)) +
          ∫ y in x..s, (F s y - F x x) := by
      have hi1 := intervalIntegral.integral_sub (hInt_Fs 0 x le_rfl hx.1 hxs)
        (hInt_Fx 0 x le_rfl hx.1 le_rfl)
      have hi2 := intervalIntegral.integral_sub
        ((hInt_Fs 0 x le_rfl hx.1 hxs).sub (hInt_Fx 0 x le_rfl hx.1 le_rfl))
        ((hInt_Fxd 0 x le_rfl hx.1 le_rfl).smul (s - x))
      dsimp only [Pi.smul_apply] at hi2
      have hi3 := intervalIntegral.integral_sub (hInt_Fs x s hx.1 hxs le_rfl)
        (intervalIntegrable_const (c := F x x))
      have hsc : ((s - x) • F x x : ℂ) = ∫ _y in x..s, F x x := by
        simp [intervalIntegral.integral_const, Complex.real_smul]
      rw [← hsp, hi2, hi1, hi3, intervalIntegral.integral_smul, ← hsc]
      simp only [Complex.real_smul]
      ring
    rw [heq]
    calc ‖(∫ y in (0 : ℝ)..x, (F s y - F x y - (s - x) • Fx x y)) +
            ∫ y in x..s, (F s y - F x x)‖
        ≤ ‖∫ y in (0 : ℝ)..x, (F s y - F x y - (s - x) • Fx x y)‖ +
            ‖∫ y in x..s, (F s y - F x x)‖ := norm_add_le _ _
      _ ≤ (ℓ * ε₁) * |s - x| + ε₁ * |s - x| := add_le_add h1 h2
      _ ≤ (ℓ * ε₁ + 2 * ε₁) * |s - x| := by nlinarith [abs_nonneg (s - x), hε₁.le]
      _ ≤ ε * |s - x| := mul_le_mul_of_nonneg_right heps_bd (abs_nonneg _)
  · have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hInt_Fx 0 s le_rfl hs.1 hsx) (hInt_Fx s x hs.1 hsx le_rfl)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hInt_Fxd 0 s le_rfl hs.1 hsx) (hInt_Fxd s x hs.1 hsx le_rfl)
    have h1 : ‖∫ y in (0 : ℝ)..s, (F s y - F x y - (s - x) • Fx x y)‖ ≤ (ℓ * ε₁) * |s - x| := by
      have hle : ∀ y ∈ Ioc 0 s, ‖F s y - F x y - (s - x) • Fx x y‖ ≤ ε₁ * |s - x| := fun y hy ↦
        hmvt_pt y hy.1.le (le_min hy.2 (hy.2.trans hsx))
      calc ‖_‖ ≤ ∫ _y in (0 : ℝ)..s, (ε₁ * |s - x|) :=
            intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ hle)
              intervalIntegrable_const
        _ = s * (ε₁ * |s - x|) := by simp; ring
        _ ≤ ℓ * (ε₁ * |s - x|) := mul_le_mul_of_nonneg_right hs.2 (by positivity)
        _ = (ℓ * ε₁) * |s - x| := by ring
    have h2 : ‖∫ y in s..x, (F x x - F x y)‖ ≤ ε₁ * |s - x| := by
      have hle : ∀ y ∈ Ioc s x, ‖F x x - F x y‖ ≤ ε₁ := fun y hy ↦ by
        have hmem_y : (x, y) ∈ omegaClosed ℓ :=
          mem_omegaClosed_iff.mpr ⟨hs.1.trans hy.1.le, hy.2, hx.2⟩
        have hmem_x : (x, x) ∈ omegaClosed ℓ := mem_omegaClosed_iff.mpr ⟨hx.1, le_rfl, hx.2⟩
        have hdist : dist (x, y) (x, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          have hyx : |y - x| ≤ |s - x| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hsx)]
            linarith [hy.1]
          exact max_lt hδ₁ (hyx.trans_lt (hs_b.trans_le (min_le_left _ _)))
        rw [norm_sub_rev]
        exact (dist_eq_norm (F x y) (F x x) ▸ hδ₁_uc (x, y) hmem_y (x, x) hmem_x hdist).le
      calc ‖_‖ ≤ ∫ _y in s..x, ε₁ :=
            intervalIntegral.norm_integral_le_of_norm_le hsx (ae_of_all _ hle)
              intervalIntegrable_const
        _ = (x - s) * ε₁ := by simp
        _ = ε₁ * |s - x| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsx)]; ring
    have h3 : ‖(s - x) • ∫ y in s..x, Fx x y‖ ≤ ε₁ * |s - x| := by
      have hle : ∀ y ∈ Ioc s x, ‖Fx x y‖ ≤ M := fun y hy ↦
        hM (x, y) (mem_omegaClosed_iff.mpr ⟨hs.1.trans hy.1.le, hy.2, hx.2⟩)
      have hi : ‖∫ y in s..x, Fx x y‖ ≤ M * |s - x| := by
        calc ‖_‖ ≤ ∫ _y in s..x, M :=
              intervalIntegral.norm_integral_le_of_norm_le hsx (ae_of_all _ hle)
                intervalIntegrable_const
          _ = (x - s) * M := by simp
          _ = M * |s - x| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsx)]; ring
      rw [norm_smul, Real.norm_eq_abs]
      calc |s - x| * ‖∫ y in s..x, Fx x y‖ ≤ |s - x| * (M * |s - x|) :=
            mul_le_mul_of_nonneg_left hi (abs_nonneg _)
        _ = (M * |s - x|) * |s - x| := by ring
        _ ≤ ε₁ * |s - x| := mul_le_mul_of_nonneg_right hMbd_le (abs_nonneg _)
    have heq : (∫ y in (0 : ℝ)..s, F s y) - (∫ y in (0 : ℝ)..x, F x y) -
          (s - x) • (F x x + ∫ y in (0 : ℝ)..x, Fx x y) =
        (∫ y in (0 : ℝ)..s, (F s y - F x y - (s - x) • Fx x y)) +
          (∫ y in s..x, (F x x - F x y)) - (s - x) • ∫ y in s..x, Fx x y := by
      have hi1 := intervalIntegral.integral_sub (hInt_Fs 0 s le_rfl hs.1 le_rfl)
        (hInt_Fx 0 s le_rfl hs.1 hsx)
      have hi2 := intervalIntegral.integral_sub
        ((hInt_Fs 0 s le_rfl hs.1 le_rfl).sub (hInt_Fx 0 s le_rfl hs.1 hsx))
        ((hInt_Fxd 0 s le_rfl hs.1 hsx).smul (s - x))
      dsimp only [Pi.smul_apply] at hi2
      have hi3 := intervalIntegral.integral_sub (intervalIntegrable_const (c := F x x))
        (hInt_Fx s x hs.1 hsx le_rfl)
      have hsc : ((x - s) • F x x : ℂ) = ∫ _y in s..x, F x x := by
        simp [intervalIntegral.integral_const, Complex.real_smul]
      rw [← hsp1, ← hsp2, hi2, hi1, hi3, intervalIntegral.integral_smul, ← hsc]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [heq]
    calc ‖_‖ ≤ ‖(∫ y in (0 : ℝ)..s, (F s y - F x y - (s - x) • Fx x y)) +
            ∫ y in s..x, (F x x - F x y)‖ + ‖(s - x) • ∫ y in s..x, Fx x y‖ := norm_sub_le _ _
      _ ≤ (‖∫ y in (0 : ℝ)..s, (F s y - F x y - (s - x) • Fx x y)‖ +
            ‖∫ y in s..x, (F x x - F x y)‖) + ‖(s - x) • ∫ y in s..x, Fx x y‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((ℓ * ε₁) * |s - x| + ε₁ * |s - x|) + ε₁ * |s - x| :=
          add_le_add (add_le_add h1 h2) h3
      _ = (ℓ * ε₁ + 2 * ε₁) * |s - x| := by ring
      _ ≤ ε * |s - x| := mul_le_mul_of_nonneg_right heps_bd (abs_nonneg _)

private lemma hasDerivWithinAt_integral_t_param {T ℓ : ℝ}
    {K : ℝ → ℝ → ℂ} (hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (omegaClosed ℓ))
    {u ut : ℝ → ℝ → ℂ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hderiv : ∀ y ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ u τ y) (ut t y) (Icc 0 T) t)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun τ ↦ ∫ y in (0 : ℝ)..x, K x y * u τ y)
      (∫ y in (0 : ℝ)..x, K x y * ut t y) (Icc 0 T) t := by
  have hKc : ContinuousOn (fun y ↦ K x y) (Icc 0 x) :=
    hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hx.2⟩
  have hKc_prod : ContinuousOn (fun p : ℝ × ℝ ↦ K x p.2) (Icc 0 T ×ˢ Icc 0 x) :=
    hKc.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ K x p.2 * u p.1 p.2) (Icc 0 T ×ˢ Icc 0 x) :=
    hKc_prod.mul (hu_cont.mono (prod_mono le_rfl (Icc_subset_Icc_right hx.2)))
  have hut_c : ContinuousOn (fun p : ℝ × ℝ ↦ K x p.2 * ut p.1 p.2) (Icc 0 T ×ˢ Icc 0 x) :=
    hKc_prod.mul (hut_cont.mono (prod_mono le_rfl (Icc_subset_Icc_right hx.2)))
  have huc := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := x))).uniformContinuousOn_of_continuous hut_c
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₁ := ε / (x + 1)
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith [hx.1])
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun {τ} ⟨hτ_b, hτ⟩ ↦ ?_⟩
  dsimp only
  rw [Metric.mem_ball, Real.dist_eq] at hτ_b
  have hi_u : ∀ τ' ∈ Icc 0 T, IntervalIntegrable (fun y ↦ K x y * u τ' y) volume 0 x :=
    fun τ' hτ' ↦ by
      have hc : ContinuousOn (fun y ↦ K x y * u τ' y) (uIcc 0 x) := by
        rw [uIcc_of_le hx.1]
        exact hu_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hτ', hy⟩
      exact hc.intervalIntegrable
  have hi_ut : IntervalIntegrable (fun y ↦ K x y * ut t y) volume 0 x := by
    have hc : ContinuousOn (fun y ↦ K x y * ut t y) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      exact hut_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht, hy⟩
    exact hc.intervalIntegrable
  have hmvt : ∀ y ∈ Ioc 0 x,
      ‖K x y * u τ y - K x y * u t y - (τ - t) • (K x y * ut t y)‖ ≤ ε₁ * |τ - t| := by
    intro y hy
    have hsub : Icc (min t τ) (max t τ) ⊆ Icc 0 T := fun s hs ↦
      ⟨(le_min ht.1 hτ.1).trans hs.1, hs.2.trans (max_le ht.2 hτ.2)⟩
    have hyℓ : y ∈ Icc 0 ℓ := ⟨hy.1.le, hy.2.trans hx.2⟩
    refine mvt_sub_smul_le_complex (fun s hs ↦
      ((hderiv y hyℓ s (hsub hs)).const_mul (K x y)).mono hsub) fun s hs ↦ ?_
    have hdist : dist (s, y) (t, y) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt ((abs_sub_le_min_max hs).trans_lt hτ_b) hδ
    exact (dist_eq_norm (K x y * ut s y) (K x y * ut t y) ▸
      hδ_uc (s, y) ⟨hsub hs, hy.1.le, hy.2⟩ (t, y) ⟨ht, hy.1.le, hy.2⟩ hdist).le
  have heq : (∫ y in (0 : ℝ)..x, K x y * u τ y) - (∫ y in (0 : ℝ)..x, K x y * u t y) -
        (τ - t) • (∫ y in (0 : ℝ)..x, K x y * ut t y) =
      ∫ y in (0 : ℝ)..x, (K x y * u τ y - K x y * u t y - (τ - t) • (K x y * ut t y)) := by
    have hsm : (τ - t) • (∫ y in (0 : ℝ)..x, K x y * ut t y) =
        ∫ y in (0 : ℝ)..x, (τ - t) • (K x y * ut t y) :=
      (intervalIntegral.integral_smul (τ - t) _).symm
    have hi_sm : IntervalIntegrable (fun y ↦ (τ - t) • (K x y * ut t y)) volume 0 x :=
      hi_ut.smul (τ - t)
    rw [← intervalIntegral.integral_sub (hi_u τ hτ) (hi_u t ht), hsm,
      ← intervalIntegral.integral_sub ((hi_u τ hτ).sub (hi_u t ht)) hi_sm]
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, heq]
  calc ‖_‖ ≤ ∫ _y in (0 : ℝ)..x, (ε₁ * |τ - t|) :=
        intervalIntegral.norm_integral_le_of_norm_le hx.1 (ae_of_all _ hmvt)
          intervalIntegrable_const
    _ = x * (ε₁ * |τ - t|) := by simp; ring
    _ ≤ ε * |τ - t| := by
        have hxle : x * ε₁ ≤ ε := by
          simp only [ε₁]
          rw [mul_div_assoc', div_le_iff₀ (by linarith [hx.1])]
          nlinarith [hx.1, hε.le]
        rw [show x * (ε₁ * |τ - t|) = (x * ε₁) * |τ - t| by ring]
        exact mul_le_mul_of_nonneg_right hxle (abs_nonneg _)

private lemma continuousOn_integral_omega_param {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ omegaClosed ℓ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, G p.1 p.2 y) (Icc 0 T ×ˢ Icc 0 ℓ) := by
  let Gext : ℝ × ℝ → ℝ → ℂ := fun p y ↦
    G (projIcc 0 T hT.le p.1) (retractOmega ℓ (p.2, y)).1 (retractOmega ℓ (p.2, y)).2
  have hGext : Continuous (Function.uncurry Gext) := by
    have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        ((projIcc 0 T hT.le q.1.1 : ℝ), retractOmega ℓ (q.1.2, q.2))) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst.fst)).prodMk
        ((continuous_retractOmega ℓ).comp (continuous_fst.snd.prodMk continuous_snd))
    refine hG.comp_continuous hmap fun q ↦ ⟨Subtype.coe_prop _, retractOmega_mem hℓ.le _⟩
  have hc : Continuous (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, Gext p y) :=
    continuous_parametric_intervalIntegral hGext continuous_const continuous_snd
  refine hc.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hp.2.1] at hy
  have hm : (p.2, y) ∈ omegaClosed ℓ := mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hp.2.2⟩
  simp [Gext, projIcc_of_mem hT.le hp.1, retractOmega_of_mem hm]

private lemma intervalIntegral_fin_apply {N : ℕ} {f : ℝ → (Fin N → ℂ)} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b)) (i : Fin N) :
    (∫ y in a..b, f y) i = ∫ y in a..b, f y i := by
  let proj : (Fin N → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i
  exact (proj.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume))).symm

private lemma hasDerivWithinAt_pi_fin {N : ℕ} {f : ℝ → (Fin N → ℂ)} {f' : Fin N → ℂ}
    {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔ ∀ i : Fin N, HasDerivWithinAt (fun t ↦ f t i) (f' i) s x := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  rw [heq]
  exact hasFDerivWithinAt_pi (φ := fun i t ↦ f t i)

private lemma mul_mulVec_eq {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private lemma continuousOn_sum_fin {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {N : ℕ} {s : Set α}
    (f : Fin N → α → β) (hf : ∀ k : Fin N, ContinuousOn (f k) s) :
    ContinuousOn (fun a ↦ ∑ k : Fin N, f k a) s := by
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) continuousOn_const ?_
  intro k t hkt ih
  exact ((hf k).add ih).congr fun a _ ↦ by simp [Finset.sum_insert hkt]

private lemma intervalIntegrable_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b :=
  (uIcc_of_le hab ▸ hf).intervalIntegrable

private lemma intervalIntegral_fin_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : Fin N → ℝ → E) {a b : ℝ}
    (hf : ∀ j : Fin N, IntervalIntegrable (f j) volume a b) :
    ∑ j : Fin N, ∫ y in a..b, f j y = ∫ y in a..b, ∑ j : Fin N, f j y := by
  have hfin : ∀ s : Finset (Fin N),
      ∑ j ∈ s, ∫ y in a..b, f j y = ∫ y in a..b, ∑ j ∈ s, f j y := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j t hjt ih
      have hsum_int : ∀ s' : Finset (Fin N),
          IntervalIntegrable (fun y ↦ ∑ k ∈ s', f k y) volume a b := fun s' ↦
        Finset.induction_on s' (by simp [intervalIntegrable_const]) fun k t' hkt' iht' ↦ by
          simpa only [Finset.sum_insert hkt'] using (hf k).add iht'
      simp only [Finset.sum_insert hjt, ih]
      rw [← intervalIntegral.integral_add (hf j) (hsum_int t)]
  exact hfin Finset.univ

private lemma continuousOn_omega_y (F : ℝ → ℝ → ℂ) {ℓ x : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (omegaClosed ℓ)) (hx : x ∈ Icc 0 ℓ) :
    ContinuousOn (fun y ↦ F x y) (Icc 0 x) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦
    mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hx.2⟩

private lemma continuousOn_rect_y (F : ℝ → ℝ → ℂ) {T ℓ t x : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc 0 T ×ˢ Icc 0 ℓ))
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    ContinuousOn (fun y ↦ F t y) (Icc 0 x) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦
    ⟨ht, hy.1, hy.2.trans hx.2⟩

private lemma intervalIntegral_K_mulVec_apply {N : ℕ} {T ℓ : ℝ}
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} {v : ℝ → ℝ → (Fin N → ℂ)}
    (hK : ∀ i j : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ))
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) (i : Fin N) :
    (∫ y in (0 : ℝ)..x, K x y *ᵥ v t y) i =
      ∑ j : Fin N, ∫ y in (0 : ℝ)..x, K x y i j * v t y j := by
  have hcomp : ∀ j : Fin N, ContinuousOn (fun y ↦ K x y i j * v t y j) (Icc 0 x) := fun j ↦
    (continuousOn_omega_y (fun a b ↦ K a b i j) (hK i j) hx).mul
      (continuousOn_rect_y (fun τ y ↦ v τ y j) (continuousOn_pi.mp hv j) ht hx)
  have hc_vec : ContinuousOn (fun y ↦ K x y *ᵥ v t y) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    exact continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin _ fun j ↦
      (continuousOn_omega_y (fun c d ↦ K c d a j) (hK a j) hx).mul
        (continuousOn_rect_y (fun τ y ↦ v τ y j) (continuousOn_pi.mp hv j) ht hx)
  rw [intervalIntegral_fin_apply hc_vec i,
    intervalIntegral_fin_sum (fun j y ↦ K x y i j * v t y j)
      fun j ↦ intervalIntegrable_of_continuousOn_Icc hx.1 (hcomp j)]
  exact intervalIntegral.integral_congr fun _ _ ↦ rfl

private lemma intervalIntegrable_K_mulVec {N : ℕ} {T ℓ : ℝ}
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ} {v : ℝ → ℝ → (Fin N → ℂ)}
    (hK : ∀ i j : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ))
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    IntervalIntegrable (fun y ↦ K x y *ᵥ v t y) volume 0 x :=
  intervalIntegrable_of_continuousOn_Icc hx.1 <| continuousOn_pi.mpr fun i ↦
    continuousOn_sum_fin _ fun j ↦
      (continuousOn_omega_y (fun a b ↦ K a b i j) (hK i j) hx).mul
        (continuousOn_rect_y (fun τ y ↦ v τ y j) (continuousOn_pi.mp hv j) ht hx)

end TransformOperator

/-! ### 2. `C^{1,2}` Regularity, Formula `(2.10)`, and Lemma 2 (`\label{main}`) -/

section Lemma2Main

section NormedTransformProofs

open scoped Matrix.Norms.Operator

private lemma goursatKernel_continuousOn_omega {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q) :
    ContinuousOn (Function.uncurry (goursatKernel ℓ P Q)) (omegaClosed ℓ) :=
  (goursatKernel_contDiffOn_two hℓ hP hQ).continuousOn

private lemma kernel_mulVec_continuousOn {N : ℕ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {K : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hK : ∀ i j : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ))
    {v : ℝ → ℝ → (Fin N → ℂ)} (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, K p.2 y *ᵥ v p.1 y)
      (Icc 0 T ×ˢ Icc 0 ℓ) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hent : ContinuousOn (fun p : ℝ × ℝ ↦ ∑ j : Fin N,
      ∫ y in (0 : ℝ)..p.2, K p.2 y i j * v p.1 y j) (Icc 0 T ×ˢ Icc 0 ℓ) := by
    refine continuousOn_sum_fin _ fun j ↦ ?_
    refine continuousOn_integral_omega_param hT hℓ (G := fun t x y ↦ K x y i j * v t y j) ?_
    have hKc : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ K q.2.1 q.2.2 i j)
        (Icc 0 T ×ˢ omegaClosed ℓ) :=
      (hK i j).comp continuous_snd.continuousOn fun _ hq ↦ hq.2
    have hvc : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.2 j)
        (Icc 0 T ×ˢ omegaClosed ℓ) :=
      (continuousOn_pi.mp hv j).comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        fun q hq ↦ by
          have hqm := mem_omegaClosed_iff.mp hq.2
          exact ⟨hq.1, hqm.1, hqm.2.1.trans hqm.2.2⟩
    exact hKc.mul hvc
  exact hent.congr fun p hp ↦ intervalIntegral_K_mulVec_apply hK hv hp.1 hp.2 i

private lemma goursat_entry_dxx_dyy {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    (i j : Fin N) :
    let K := goursatKernel ℓ P Q
    let Kx := fun x y ↦ goursatKernelDx ℓ P Q x y i j
    let Ky := fun x y ↦ goursatKernelDy ℓ P Q x y i j
    let Kxx := fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry Kx) (omegaClosed ℓ) p (1, 0)
    let Kyy := fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry Ky) (omegaClosed ℓ) p (0, 1)
    ContinuousOn Kxx (omegaClosed ℓ) ∧
    ContinuousOn Kyy (omegaClosed ℓ) ∧
    (∀ y ∈ Icc 0 ℓ, ∀ x ∈ Icc y ℓ, HasDerivWithinAt (fun s ↦ Kx s y) (Kxx (x, y)) (Icc y ℓ) x) ∧
    (∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 x, HasDerivWithinAt (fun r ↦ Ky x r) (Kyy (x, y)) (Icc 0 x) y) ∧
    (∀ p ∈ omegaClosed ℓ, Kxx p - Kyy p = (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j) := by
  intro K Kx Ky Kxx Kyy
  have huΩ := uniqueDiffOn_omegaClosed hℓ
  have hKx_cd : ContDiffOn ℝ 1 (Function.uncurry Kx) (omegaClosed ℓ) :=
    contDiffOn_matrix_iff.mp (goursatKernelDx_contDiffOn_one hℓ hP hQ) i j
  have hKy_cd : ContDiffOn ℝ 1 (Function.uncurry Ky) (omegaClosed ℓ) :=
    contDiffOn_matrix_iff.mp (goursatKernelDy_contDiffOn_one hℓ hP hQ) i j
  have hKxx_cont : ContinuousOn Kxx (omegaClosed ℓ) :=
    (hKx_cd.continuousOn_fderivWithin huΩ le_rfl).clm_apply continuousOn_const
  have hKyy_cont : ContinuousOn Kyy (omegaClosed ℓ) :=
    (hKy_cd.continuousOn_fderivWithin huΩ le_rfl).clm_apply continuousOn_const
  have hKx_der : ∀ y ∈ Icc 0 ℓ, ∀ x ∈ Icc y ℓ,
      HasDerivWithinAt (fun s ↦ Kx s y) (Kxx (x, y)) (Icc y ℓ) x := fun y hy x hx ↦ by
    have hD := (hKx_cd.differentiableOn one_ne_zero (x, y)
      (mem_omegaClosed_iff.mpr ⟨hy.1, hx.1, hx.2⟩)).hasFDerivWithinAt
    have hline := (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y)).hasDerivWithinAt
      (s := Icc y ℓ)
    have hmaps : MapsTo (fun s ↦ (s, y)) (Icc y ℓ) (omegaClosed ℓ) := fun s hs ↦
      mem_omegaClosed_iff.mpr ⟨hy.1, hs.1, hs.2⟩
    simpa [Kxx, Function.comp_def] using hD.comp_hasDerivWithinAt x hline hmaps
  have hKy_der : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 x,
      HasDerivWithinAt (fun r ↦ Ky x r) (Kyy (x, y)) (Icc 0 x) y := fun x hx y hy ↦ by
    have hD := (hKy_cd.differentiableOn one_ne_zero (x, y)
      (mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hx.2⟩)).hasFDerivWithinAt
    have hline := (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)).hasDerivWithinAt
      (s := Icc 0 x)
    have hmaps : MapsTo (fun r ↦ (x, r)) (Icc 0 x) (omegaClosed ℓ) := fun r hr ↦
      mem_omegaClosed_iff.mpr ⟨hr.1, hr.2, hx.2⟩
    simpa [Kyy, Function.comp_def] using hD.comp_hasDerivWithinAt y hline hmaps
  have hpde_open : ∀ p ∈ omegaOpen ℓ,
      Kxx p - Kyy p = (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j := fun p hp ↦ by
    have hp' := mem_omegaOpen_iff.mp hp
    have hxI : p.1 ∈ Icc p.2 ℓ := ⟨hp'.2.1.le, hp'.2.2.le⟩
    have hyI : p.2 ∈ Icc 0 p.1 := ⟨hp'.1.le, hp'.2.1.le⟩
    have hx_ev : (fun s ↦ deriv (fun t ↦ K t p.2 i j) s) =ᶠ[𝓝 p.1] fun s ↦ Kx s p.2 := by
      filter_upwards [(isOpen_Ioo (a := p.2) (b := ℓ)).mem_nhds ⟨hp'.2.1, hp'.2.2⟩] with s hs
      have hm : (s, p.2) ∈ omegaClosed ℓ :=
        mem_omegaClosed_iff.mpr ⟨hp'.1.le, hs.1.le, hs.2.le⟩
      exact ((hasDerivWithinAt_goursatKernel_x_entrywise hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
        hm i j).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
    have hy_ev : (fun s ↦ deriv (fun t ↦ K p.1 t i j) s) =ᶠ[𝓝 p.2] fun s ↦ Ky p.1 s := by
      filter_upwards [(isOpen_Ioo (a := 0) (b := p.1)).mem_nhds ⟨hp'.1, hp'.2.1⟩] with s hs
      have hm : (p.1, s) ∈ omegaClosed ℓ :=
        mem_omegaClosed_iff.mpr ⟨hs.1.le, hs.2.le, hp'.2.2.le⟩
      exact ((hasDerivWithinAt_goursatKernel_y_entrywise hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
        hm i j).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
    have hKxx_eq : Kxx p = deriv (fun s ↦ deriv (fun t ↦ K t p.2 i j) s) p.1 := by
      have hd := (hKx_der p.2 ⟨hp'.1.le, hp'.2.1.le.trans hp'.2.2.le⟩ p.1 hxI).hasDerivAt
        (Icc_mem_nhds hp'.2.1 hp'.2.2)
      exact ((Filter.EventuallyEq.deriv_eq hx_ev).trans hd.deriv).symm
    have hKyy_eq : Kyy p = deriv (fun s ↦ deriv (fun t ↦ K p.1 t i j) s) p.2 := by
      have hd := (hKy_der p.1 ⟨hp'.1.le.trans hp'.2.1.le, hp'.2.2.le⟩ p.2 hyI).hasDerivAt
        (Icc_mem_nhds hp'.1 hp'.2.1)
      exact ((Filter.EventuallyEq.deriv_eq hy_ev).trans hd.deriv).symm
    rw [hKxx_eq, hKyy_eq]
    exact goursatKernel_pde_entrywise hℓ hP hQ p hp i j
  have hRHS_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j)
      (omegaClosed ℓ) := by
    have hK_c := goursatKernel_continuousOn_omega hℓ hP hQ
    have heq : (fun p : ℝ × ℝ ↦ (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j) =
        fun p : ℝ × ℝ ↦ (∑ k : Fin N, Q p.1 i k * K p.1 p.2 k j) -
          (∑ k : Fin N, K p.1 p.2 i k * P p.2 k j) := by
      ext p; simp [Matrix.sub_apply, Matrix.mul_apply]
    rw [heq]
    have hQ1 : ∀ k : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 i k) (omegaClosed ℓ) := fun k ↦
      ((isC1MatrixOn_def ℓ Q).mp hQ i k).continuousOn.comp continuous_fst.continuousOn fun p hp ↦
        by have hp' := mem_omegaClosed_iff.mp hp; exact ⟨hp'.1.trans hp'.2.1, hp'.2.2⟩
    have hP2 : ∀ k : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ P p.2 k j) (omegaClosed ℓ) := fun k ↦
      ((isC1MatrixOn_def ℓ P).mp hP k j).continuousOn.comp continuous_snd.continuousOn fun p hp ↦
        by have hp' := mem_omegaClosed_iff.mp hp; exact ⟨hp'.1, hp'.2.1.trans hp'.2.2⟩
    have hK1 := continuousOn_matrix_iff.mp hK_c
    exact (continuousOn_sum_fin _ fun k ↦ (hQ1 k).mul (hK1 k j)).sub
      (continuousOn_sum_fin _ fun k ↦ (hK1 i k).mul (hP2 k))
  have hpde_closed : ∀ p ∈ omegaClosed ℓ,
      Kxx p - Kyy p = (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) i j :=
    EqOn.of_subset_closure hpde_open (hKxx_cont.sub hKyy_cont) hRHS_cont
      (omegaOpen_subset_omegaClosed ℓ) (closure_omegaOpen hℓ ▸ subset_rfl)
  exact ⟨hKxx_cont, hKyy_cont, hKx_der, hKy_der, hpde_closed⟩

private lemma dxx_integral_transformOp_aux {N : ℕ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u : ℝ → ℝ → (Fin N → ℂ)} (hu : IsC12On T ℓ u) :
    let K := goursatKernel ℓ P Q
    let Iu : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y
    IsC12On T ℓ Iu ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T Iu t x = ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dx ℓ Iu t x = K x x *ᵥ u t x + ∫ y in (0 : ℝ)..x, goursatKernelDx ℓ P Q x y *ᵥ u t y) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dxx ℓ Iu t x = (Q x - P x) *ᵥ u t x +
        (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u t y) +
        K x 0 *ᵥ dx ℓ u t 0 + ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ u t y) := by
  intro K Iu
  have hK_c := goursatKernel_continuousOn_omega hℓ hP hQ
  have hK_c0 : ∀ i j : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ) :=
    continuousOn_matrix_iff.mp hK_c
  have hKx_c : ∀ i j : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernelDx ℓ P Q p.1 p.2 i j) (omegaClosed ℓ) :=
    continuousOn_matrix_iff.mp (goursatKernelDx_contDiffOn_one hℓ hP hQ).continuousOn
  have hKy_c : ∀ i j : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernelDy ℓ P Q p.1 p.2 i j) (omegaClosed ℓ) :=
    continuousOn_matrix_iff.mp (goursatKernelDy_contDiffOn_one hℓ hP hQ).continuousOn
  have hu_pi : ∀ j : Fin N, IsC12On T ℓ (fun t x ↦ u t x j) := isC12On_pi_iff.mp hu
  have hIu_cont : ContinuousOn (Function.uncurry Iu) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    kernel_mulVec_continuousOn hT hℓ hK_c0 hu.continuousOn
  have hdt_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun τ ↦ Iu τ x) (∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) (Icc 0 T) t :=
    fun t ht x hx ↦ by
      rw [hasDerivWithinAt_pi_fin]
      intro i
      have hent : ∀ τ ∈ Icc 0 T, Iu τ x i =
          ∑ j : Fin N, ∫ y in (0 : ℝ)..x, K x y i j * u τ y j := fun τ hτ ↦
        intervalIntegral_K_mulVec_apply hK_c0 hu.continuousOn hτ hx i
      have hrhs : (∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) i =
          ∑ j : Fin N, ∫ y in (0 : ℝ)..x, K x y i j * dt T u t y j :=
        intervalIntegral_K_mulVec_apply hK_c0 hu.continuousOn_dt ht hx i
      rw [hrhs]
      have hsum_d := HasDerivWithinAt.fun_sum (u := Finset.univ)
        (A := fun j τ ↦ ∫ y in (0 : ℝ)..x, K x y i j * u τ y j)
        (A' := fun j ↦ ∫ y in (0 : ℝ)..x, K x y i j * dt T u t y j) fun j _ ↦ by
          have hder := hasDerivWithinAt_integral_t_param (K := fun a b ↦ K a b i j) (hK_c0 i j)
            (u := fun τ y ↦ u τ y j) (ut := dt T fun τ y ↦ u τ y j) (hu_pi j).continuousOn
            (hu_pi j).continuousOn_dt (fun y hy τ hτ ↦ (hu_pi j).hasDerivWithinAt_t hτ hy) ht hx
          refine hder.congr_deriv ?_
          exact intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le hx.1] at hy
            rw [← IsC12On.dt_apply hu_pi ht ⟨hy.1, hy.2.trans hx.2⟩ j]
      exact hsum_d.congr (fun τ hτ ↦ hent τ hτ) (hent t ht)
  have hdt_val : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dt T Iu t x = ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y := fun t ht x hx ↦ by
    rw [dt_def]
    exact (hdt_eq t ht x hx).derivWithin (uniqueDiffOn_Icc hT t ht)
  let hdx_target : ℝ → ℝ → (Fin N → ℂ) :=
    fun t x ↦ K x x *ᵥ u t x + ∫ y in (0 : ℝ)..x, goursatKernelDx ℓ P Q x y *ᵥ u t y
  have hdx_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun s ↦ Iu t s) (hdx_target t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    rw [hasDerivWithinAt_pi_fin]
    intro i
    have hent : ∀ s ∈ Icc 0 ℓ, Iu t s i =
        ∑ j : Fin N, ∫ y in (0 : ℝ)..s, K s y i j * u t y j := fun s hs ↦
      intervalIntegral_K_mulVec_apply hK_c0 hu.continuousOn ht hs i
    have hrhs : hdx_target t x i = ∑ j : Fin N,
        (K x x i j * u t x j + ∫ y in (0 : ℝ)..x, goursatKernelDx ℓ P Q x y i j * u t y j) := by
      dsimp only [hdx_target]
      rw [Pi.add_apply, intervalIntegral_K_mulVec_apply hKx_c hu.continuousOn ht hx i,
        Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    rw [hrhs]
    have hsum_d := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun j s ↦ ∫ y in (0 : ℝ)..s, K s y i j * u t y j)
      (A' := fun j ↦ K x x i j * u t x j +
        ∫ y in (0 : ℝ)..x, goursatKernelDx ℓ P Q x y i j * u t y j) fun j _ ↦ by
        have hFc : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j * u t p.2 j) (omegaClosed ℓ) :=
          (hK_c0 i j).mul ((hu_pi j).continuousOn.comp
            (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦ by
              have hp' := mem_omegaClosed_iff.mp hp
              exact ⟨ht, hp'.1, hp'.2.1.trans hp'.2.2⟩)
        have hFxc : ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernelDx ℓ P Q p.1 p.2 i j * u t p.2 j)
            (omegaClosed ℓ) :=
          (hKx_c i j).mul ((hu_pi j).continuousOn.comp
            (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦ by
              have hp' := mem_omegaClosed_iff.mp hp
              exact ⟨ht, hp'.1, hp'.2.1.trans hp'.2.2⟩)
        exact hasDerivWithinAt_integral_right_param hℓ hFc hFxc (fun y hy s hs ↦ by
          have hm : (s, y) ∈ omegaClosed ℓ := mem_omegaClosed_iff.mpr ⟨hy.1, hs.1, hs.2⟩
          exact (hasDerivWithinAt_goursatKernel_x_entrywise hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
            hm i j).mul_const (u t y j)) x hx
    exact hsum_d.congr (fun s hs ↦ hent s hs) (hent x hx)
  have hdx_val : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ Iu t x = hdx_target t x := fun t ht x hx ↦ by
    rw [dx_def]
    exact (hdx_eq t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  let hdxx_target : ℝ → ℝ → (Fin N → ℂ) := fun t x ↦
    (Q x - P x) *ᵥ u t x + (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u t y) +
      K x 0 *ᵥ dx ℓ u t 0 + ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ u t y
  have hdxx_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun s ↦ dx ℓ Iu t s) (hdxx_target t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have hcongr_dx : EqOn (fun s ↦ dx ℓ Iu t s) (fun s ↦ hdx_target t s) (Icc 0 ℓ) :=
      fun s hs ↦ hdx_val t ht s hs
    refine HasDerivWithinAt.congr ?_ (fun s hs ↦ hcongr_dx hs) (hcongr_dx hx)
    rw [hasDerivWithinAt_pi_fin]
    intro i
    have hent_target : ∀ s ∈ Icc 0 ℓ, hdx_target t s i = ∑ j : Fin N,
        (K s s i j * u t s j + ∫ y in (0 : ℝ)..s, goursatKernelDx ℓ P Q s y i j * u t y j) :=
      fun s hs ↦ by
        dsimp only [hdx_target]
        rw [Pi.add_apply, intervalIntegral_K_mulVec_apply hKx_c hu.continuousOn ht hs i,
          Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    have hcoord_step : ∀ j : Fin N, HasDerivWithinAt
        (fun s ↦ K s s i j * u t s j +
          ∫ y in (0 : ℝ)..s, goursatKernelDx ℓ P Q s y i j * u t y j)
        ((Q x - P x) i j * u t x j + K x 0 i j * dx ℓ u t 0 j +
          ∫ y in (0 : ℝ)..x, ((Q x * K x y - K x y * P y) i j * u t y j +
            K x y i j * dxx ℓ u t y j)) (Icc 0 ℓ) x := fun j ↦ by
      obtain ⟨hKxx_c, hKyy_c, hKx_der, hKy_der, hpde⟩ := goursat_entry_dxx_dyy hℓ hP hQ i j
      let Kxx := fun p : ℝ × ℝ ↦
        fderivWithin ℝ (Function.uncurry fun a b ↦ goursatKernelDx ℓ P Q a b i j)
          (omegaClosed ℓ) p (1, 0)
      let Kyy := fun p : ℝ × ℝ ↦
        fderivWithin ℝ (Function.uncurry fun a b ↦ goursatKernelDy ℓ P Q a b i j)
          (omegaClosed ℓ) p (0, 1)
      have hd_diag : HasDerivWithinAt (fun s ↦ K s s i j * u t s j)
          (((1 / 2 : ℝ) • (Q x - P x)) i j * u t x j + K x x i j * dx ℓ u t x j)
          (Icc 0 ℓ) x := by
        have h1 := goursatKernel_diag_hasDerivWithinAt_entrywise hℓ.le hP.isC0MatrixOn
          hQ.isC0MatrixOn x hx i j
        have h2 := ((hu_pi j).hasDerivWithinAt_x ht hx).congr_deriv
          (IsC12On.dx_apply hu_pi ht hx j).symm
        exact h1.mul h2
      have hd_int : HasDerivWithinAt
          (fun s ↦ ∫ y in (0 : ℝ)..s, goursatKernelDx ℓ P Q s y i j * u t y j)
          (goursatKernelDx ℓ P Q x x i j * u t x j + ∫ y in (0 : ℝ)..x, Kxx (x, y) * u t y j)
          (Icc 0 ℓ) x := by
        have hFc : ContinuousOn
            (fun p : ℝ × ℝ ↦ goursatKernelDx ℓ P Q p.1 p.2 i j * u t p.2 j)
            (omegaClosed ℓ) :=
          (hKx_c i j).mul ((hu_pi j).continuousOn.comp
            (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦ by
              have hp' := mem_omegaClosed_iff.mp hp
              exact ⟨ht, hp'.1, hp'.2.1.trans hp'.2.2⟩)
        have hFxc : ContinuousOn (fun p : ℝ × ℝ ↦ Kxx p * u t p.2 j) (omegaClosed ℓ) :=
          hKxx_c.mul ((hu_pi j).continuousOn.comp
            (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦ by
              have hp' := mem_omegaClosed_iff.mp hp
              exact ⟨ht, hp'.1, hp'.2.1.trans hp'.2.2⟩)
        exact hasDerivWithinAt_integral_right_param hℓ hFc hFxc
          (fun y hy s hs ↦ (hKx_der y hy s hs).mul_const (u t y j)) x hx
      let Φ : ℝ → ℂ := fun y ↦
        goursatKernelDy ℓ P Q x y i j * u t y j - K x y i j * dx ℓ u t y j
      let Φ' : ℝ → ℂ := fun y ↦ Kyy (x, y) * u t y j - K x y i j * dxx ℓ u t y j
      have hΦ_cont : ContinuousOn Φ (Icc 0 x) :=
        ((continuousOn_omega_y (fun a b ↦ goursatKernelDy ℓ P Q a b i j) (hKy_c i j) hx).mul
          (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx)).sub
          ((continuousOn_omega_y (fun a b ↦ K a b i j) (hK_c0 i j) hx).mul
            (continuousOn_rect_y (fun τ y ↦ dx ℓ u τ y j)
              (continuousOn_pi.mp hu.continuousOn_dx j) ht hx))
      have hΦ'_cont : ContinuousOn Φ' (Icc 0 x) :=
        ((continuousOn_omega_y (fun a b ↦ Kyy (a, b)) hKyy_c hx).mul
          (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx)).sub
          ((continuousOn_omega_y (fun a b ↦ K a b i j) (hK_c0 i j) hx).mul
            (continuousOn_rect_y (fun τ y ↦ dxx ℓ u τ y j)
              (continuousOn_pi.mp hu.continuousOn_dxx j) ht hx))
      have hΦ'_u : ContinuousOn Φ' (uIcc 0 x) := by rwa [uIcc_of_le hx.1]
      have hΦ_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt Φ (Φ' y) y := fun y hy ↦ by
        have hyI := Ioo_subset_Icc_self hy
        have hyℓ : y ∈ Icc 0 ℓ := ⟨hyI.1, hyI.2.trans hx.2⟩
        have h1 := ((hKy_der x hx y hyI).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).mul
          (((hu_pi j).hasDerivWithinAt_x ht hyℓ).mono (Icc_subset_Icc_right hx.2)
            |>.hasDerivAt (Icc_mem_nhds hy.1 hy.2) |>.congr_deriv
            (IsC12On.dx_apply hu_pi ht hyℓ j).symm)
        have hdx_j : HasDerivWithinAt (fun r ↦ dx ℓ u t r j) (dxx ℓ u t y j) (Icc 0 ℓ) y :=
          (((hu_pi j).hasDerivWithinAt_dx ht hyℓ).congr
            (fun r hr ↦ IsC12On.dx_apply hu_pi ht hr j)
            (IsC12On.dx_apply hu_pi ht hyℓ j)).congr_deriv
            (IsC12On.dxx_apply hu_pi ht hyℓ j).symm
        have h2 := ((hasDerivWithinAt_goursatKernel_y_entrywise hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
          (mem_omegaClosed_iff.mpr ⟨hyI.1, hyI.2, hx.2⟩) i j).hasDerivAt
          (Icc_mem_nhds hy.1 hy.2)).mul
          ((hdx_j.mono (Icc_subset_Icc_right hx.2)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
        refine (h1.sub h2).congr_deriv ?_
        dsimp only [Φ']
        ring
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hΦ_cont hΦ_deriv
        hΦ'_u.intervalIntegrable
      have hKy0 : goursatKernelDy ℓ P Q x 0 i j = 0 := by rw [goursatKernelDy_zero]; rfl
      have hdiag := congrFun (congrFun (goursatKernelDx_add_goursatKernelDy_diag ℓ P Q x) i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] at hdiag
      have hi_Kxx : IntervalIntegrable (fun y ↦ Kxx (x, y) * u t y j) volume 0 x :=
        intervalIntegrable_of_continuousOn_Icc hx.1
          ((continuousOn_omega_y (fun a b ↦ Kxx (a, b)) hKxx_c hx).mul
            (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx))
      have hi_Kyy : IntervalIntegrable (fun y ↦ Kyy (x, y) * u t y j) volume 0 x :=
        intervalIntegrable_of_continuousOn_Icc hx.1
          ((continuousOn_omega_y (fun a b ↦ Kyy (a, b)) hKyy_c hx).mul
            (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx))
      have hi_Kdxx : IntervalIntegrable (fun y ↦ K x y i j * dxx ℓ u t y j) volume 0 x :=
        intervalIntegrable_of_continuousOn_Icc hx.1
          ((continuousOn_omega_y (fun a b ↦ K a b i j) (hK_c0 i j) hx).mul
            (continuousOn_rect_y (fun τ y ↦ dxx ℓ u τ y j)
              (continuousOn_pi.mp hu.continuousOn_dxx j) ht hx))
      have hc_mat : ContinuousOn (fun y ↦ (Q x * K x y - K x y * P y) i j) (Icc 0 x) := by
        have heq : (fun y ↦ (Q x * K x y - K x y * P y) i j) = fun y ↦
            (∑ k : Fin N, Q x i k * K x y k j) - ∑ k : Fin N, K x y i k * P y k j := by
          ext y; simp [Matrix.sub_apply, Matrix.mul_apply]
        rw [heq]
        exact (continuousOn_sum_fin _ fun k ↦ continuousOn_const.mul
            (continuousOn_omega_y (fun a b ↦ K a b k j) (hK_c0 k j) hx)).sub
          (continuousOn_sum_fin _ fun k ↦
            (continuousOn_omega_y (fun a b ↦ K a b i k) (hK_c0 i k) hx).mul
              (((isC0MatrixOn_def ℓ P).mp hP.isC0MatrixOn k j).mono (Icc_subset_Icc_right hx.2)))
      have hi_QKP : IntervalIntegrable
          (fun y ↦ (Q x * K x y - K x y * P y) i j * u t y j) volume 0 x :=
        intervalIntegrable_of_continuousOn_Icc hx.1
          (hc_mat.mul (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx))
      have heq_Kxx : ∫ y in (0 : ℝ)..x, Kxx (x, y) * u t y j =
          (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) i j * u t y j) +
            ∫ y in (0 : ℝ)..x, Kyy (x, y) * u t y j := by
        rw [← intervalIntegral.integral_add hi_QKP hi_Kyy]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hx.1] at hy
        have hpe := hpde (x, y) (mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hx.2⟩)
        dsimp only at hpe ⊢
        linear_combination (u t y j) * hpe
      rw [intervalIntegral.integral_sub hi_Kyy hi_Kdxx] at hibp
      have hderiv_sum := hd_diag.add hd_int
      refine hderiv_sum.congr_deriv ?_
      rw [intervalIntegral.integral_add hi_QKP hi_Kdxx, heq_Kxx]
      dsimp only [Φ] at hibp
      have hsmul_half : ((1 / 2 : ℝ) • (Q x - P x)) i j =
          (1 / 2 : ℂ) * (Q x i j - P x i j) := by
        simp [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
      simp only [Matrix.sub_apply] at hdiag
      push_cast at hdiag
      rw [Matrix.sub_apply]
      linear_combination (u t x j) * hdiag + hibp + (u t x j) * hsmul_half - (u t 0 j) * hKy0
    have hsum_d := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun j s ↦ K s s i j * u t s j +
        ∫ y in (0 : ℝ)..s, goursatKernelDx ℓ P Q s y i j * u t y j)
      (A' := fun j ↦ (Q x - P x) i j * u t x j + K x 0 i j * dx ℓ u t 0 j +
        ∫ y in (0 : ℝ)..x, ((Q x * K x y - K x y * P y) i j * u t y j +
          K x y i j * dxx ℓ u t y j)) (fun j _ ↦ hcoord_step j)
    refine hsum_d.congr (fun s hs ↦ hent_target s hs) ?_ |>.congr_deriv ?_
    · exact hent_target x hx
    · have hM_c_all : ∀ a b : Fin N, ContinuousOn
          (fun p : ℝ × ℝ ↦ (Q p.1 * K p.1 p.2 - K p.1 p.2 * P p.2) a b) (omegaClosed ℓ) :=
        fun a b ↦ by
          have heq : (fun q : ℝ × ℝ ↦ (Q q.1 * K q.1 q.2 - K q.1 q.2 * P q.2) a b) =
              fun q : ℝ × ℝ ↦ (∑ k : Fin N, Q q.1 a k * K q.1 q.2 k b) -
                ∑ k : Fin N, K q.1 q.2 a k * P q.2 k b := by
            ext q; simp [Matrix.sub_apply, Matrix.mul_apply]
          rw [heq]
          refine (continuousOn_sum_fin _ fun k ↦ ?_).sub (continuousOn_sum_fin _ fun k ↦ ?_)
          · have hQk : ContinuousOn (fun q : ℝ × ℝ ↦ Q q.1 a k) (omegaClosed ℓ) :=
              ((isC0MatrixOn_def ℓ Q).mp hQ.isC0MatrixOn a k).comp continuous_fst.continuousOn
                fun (q : ℝ × ℝ) (hq : q ∈ omegaClosed ℓ) ↦ by
                  have hqm := mem_omegaClosed_iff.mp hq
                  exact ⟨hqm.1.trans hqm.2.1, hqm.2.2⟩
            exact hQk.mul (hK_c0 k b)
          · have hPk : ContinuousOn (fun q : ℝ × ℝ ↦ P q.2 k b) (omegaClosed ℓ) :=
              ((isC0MatrixOn_def ℓ P).mp hP.isC0MatrixOn k b).comp continuous_snd.continuousOn
                fun (q : ℝ × ℝ) (hq : q ∈ omegaClosed ℓ) ↦ by
                  have hqm := mem_omegaClosed_iff.mp hq
                  exact ⟨hqm.1, hqm.2.1.trans hqm.2.2⟩
            exact (hK_c0 a k).mul hPk
      have hi1_app := intervalIntegral_K_mulVec_apply (K := fun x y ↦ Q x * K x y - K x y * P y)
        hM_c_all hu.continuousOn ht hx i
      have hi2_app := intervalIntegral_K_mulVec_apply hK_c0 hu.continuousOn_dxx ht hx i
      have hi1_j : ∀ j : Fin N, IntervalIntegrable
          (fun y ↦ (Q x * K x y - K x y * P y) i j * u t y j) volume 0 x := fun j ↦
        intervalIntegrable_of_continuousOn_Icc hx.1
          ((continuousOn_omega_y (fun a b ↦ (Q a * K a b - K a b * P b) i j)
              (hM_c_all i j) hx).mul
            (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx))
      have hi2_j : ∀ j : Fin N, IntervalIntegrable
          (fun y ↦ K x y i j * dxx ℓ u t y j) volume 0 x := fun j ↦
        intervalIntegrable_of_continuousOn_Icc hx.1
          ((continuousOn_omega_y (fun a b ↦ K a b i j) (hK_c0 i j) hx).mul
            (continuousOn_rect_y (fun τ y ↦ dxx ℓ u τ y j)
              (continuousOn_pi.mp hu.continuousOn_dxx j) ht hx))
      dsimp only [hdxx_target]
      simp only [Pi.add_apply]
      have hadd_j : ∀ j : Fin N,
          (∫ y in (0 : ℝ)..x, ((Q x * K x y - K x y * P y) i j * u t y j +
            K x y i j * dxx ℓ u t y j)) =
          (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) i j * u t y j) +
            ∫ y in (0 : ℝ)..x, K x y i j * dxx ℓ u t y j := fun j ↦
        intervalIntegral.integral_add (hi1_j j) (hi2_j j)
      rw [hi1_app, hi2_app]
      simp only [hadd_j, Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
      ring
  have hdxx_val : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ Iu t x = hdxx_target t x := fun t ht x hx ↦ by
    rw [dxx_def]
    exact (hdxx_eq t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hIu_c12 : IsC12On T ℓ Iu := by
    refine isC12On_iff.mpr ⟨hIu_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x hx t ht ↦ (hdt_eq t ht x hx).differentiableWithinAt
    · exact fun t ht x hx ↦ (hdx_eq t ht x hx).differentiableWithinAt
    · exact fun t ht x hx ↦ (hdxx_eq t ht x hx).differentiableWithinAt
    · exact (kernel_mulVec_continuousOn hT hℓ hK_c0 hu.continuousOn_dt).congr
        fun p hp ↦ hdt_val p.1 hp.1 p.2 hp.2
    · have hc_diag : ContinuousOn (fun p : ℝ × ℝ ↦ K p.2 p.2 *ᵥ u p.1 p.2)
          (Icc 0 T ×ˢ Icc 0 ℓ) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_sum_fin _ fun j ↦ ?_
        have hKd : ContinuousOn (fun p : ℝ × ℝ ↦ K p.2 p.2 i j) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          (hK_c0 i j).comp (continuous_snd.prodMk continuous_snd).continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦
              mem_omegaClosed_iff.mpr ⟨hp.2.1, le_rfl, hp.2.2⟩
        exact hKd.mul (continuousOn_pi.mp hu.continuousOn j)
      exact (hc_diag.add (kernel_mulVec_continuousOn hT hℓ hKx_c hu.continuousOn)).congr
        fun p hp ↦ hdx_val p.1 hp.1 p.2 hp.2
    · have hQP_c : ContinuousOn (fun p : ℝ × ℝ ↦ (Q p.2 - P p.2) *ᵥ u p.1 p.2)
          (Icc 0 T ×ˢ Icc 0 ℓ) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_sum_fin _ fun j ↦ ?_
        have hcQ : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.2 i j) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          ((isC0MatrixOn_def ℓ Q).mp hQ.isC0MatrixOn i j).comp
            continuous_snd.continuousOn fun (_p : ℝ × ℝ) (hp : _p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2
        have hcP : ContinuousOn (fun p : ℝ × ℝ ↦ P p.2 i j) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          ((isC0MatrixOn_def ℓ P).mp hP.isC0MatrixOn i j).comp
            continuous_snd.continuousOn fun (_p : ℝ × ℝ) (hp : _p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2
        have hu_j : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 j) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          continuousOn_pi.mp hu.continuousOn j
        exact ((hcQ.sub hcP).mul hu_j).congr fun _ _ ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [Matrix.sub_apply]
      have hM_c : ∀ i j : Fin N, ContinuousOn
          (fun q : ℝ × ℝ ↦ (Q q.1 * K q.1 q.2 - K q.1 q.2 * P q.2) i j) (omegaClosed ℓ) :=
        fun i j ↦ by
          have heq : (fun q : ℝ × ℝ ↦ (Q q.1 * K q.1 q.2 - K q.1 q.2 * P q.2) i j) =
              fun q : ℝ × ℝ ↦ (∑ k : Fin N, Q q.1 i k * K q.1 q.2 k j) -
                ∑ k : Fin N, K q.1 q.2 i k * P q.2 k j := by
            ext q; simp [Matrix.sub_apply, Matrix.mul_apply]
          rw [heq]
          refine (continuousOn_sum_fin _ fun k ↦ ?_).sub (continuousOn_sum_fin _ fun k ↦ ?_)
          · have hQk : ContinuousOn (fun q : ℝ × ℝ ↦ Q q.1 i k) (omegaClosed ℓ) :=
              ((isC0MatrixOn_def ℓ Q).mp hQ.isC0MatrixOn i k).comp continuous_fst.continuousOn
                fun (q : ℝ × ℝ) (hq : q ∈ omegaClosed ℓ) ↦ by
                  have hqm := mem_omegaClosed_iff.mp hq
                  exact ⟨hqm.1.trans hqm.2.1, hqm.2.2⟩
            exact hQk.mul (hK_c0 k j)
          · have hPk : ContinuousOn (fun q : ℝ × ℝ ↦ P q.2 k j) (omegaClosed ℓ) :=
              ((isC0MatrixOn_def ℓ P).mp hP.isC0MatrixOn k j).comp continuous_snd.continuousOn
                fun (q : ℝ × ℝ) (hq : q ∈ omegaClosed ℓ) ↦ by
                  have hqm := mem_omegaClosed_iff.mp hq
                  exact ⟨hqm.1, hqm.2.1.trans hqm.2.2⟩
            exact (hK_c0 i k).mul hPk
      have hI1 := kernel_mulVec_continuousOn hT hℓ (K := fun a b ↦ Q a * K a b - K a b * P b)
        hM_c hu.continuousOn
      have hK0_c : ContinuousOn (fun p : ℝ × ℝ ↦ K p.2 0 *ᵥ dx ℓ u p.1 0)
          (Icc 0 T ×ˢ Icc 0 ℓ) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_sum_fin _ fun j ↦ ?_
        have hK0 : ContinuousOn (fun p : ℝ × ℝ ↦ K p.2 0 i j) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          (hK_c0 i j).comp (continuous_snd.prodMk continuous_const).continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦
              mem_omegaClosed_iff.mpr ⟨le_rfl, hp.2.1, hp.2.2⟩
        have hdx0 : ContinuousOn (fun p : ℝ × ℝ ↦ dx ℓ u p.1 0 j) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          (continuousOn_pi.mp hu.continuousOn_dx j).comp
            (continuous_fst.prodMk continuous_const).continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ ⟨hp.1, left_mem_Icc.mpr hℓ.le⟩
        exact hK0.mul hdx0
      have hI2 := kernel_mulVec_continuousOn hT hℓ hK_c0 hu.continuousOn_dxx
      exact (((hQP_c.add hI1).add hK0_c).add hI2).congr fun p hp ↦ by
        simpa only [Function.uncurry, Pi.add_apply] using hdxx_val p.1 hp.1 p.2 hp.2
  exact ⟨hIu_c12, hdt_val, fun t ht x hx ↦ hdx_val t ht x hx, hdxx_val⟩

end NormedTransformProofs

/-- `transformOp (goursatKernel ℓ P Q) u` belongs to `C^{1,2}([0, T] × [0, ℓ]; Fin N → ℂ)`
and satisfies the explicit `dt` and `dx` differentiation formulas. -/
theorem isC12On_transformOp_of_goursatKernel {N : ℕ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u : ℝ → ℝ → (Fin N → ℂ)} (hu : IsC12On T ℓ u) :
    let K := goursatKernel ℓ P Q
    let v := transformOp K u
    IsC12On T ℓ v ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dt T v t x = dt T u t x + ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dx ℓ v t x = dx ℓ u t x + K x x *ᵥ u t x +
        ∫ y in (0 : ℝ)..x, goursatKernelDx ℓ P Q x y *ᵥ u t y) := by
  intro K v
  obtain ⟨hIu, hdt_Iu, hdx_Iu, _⟩ := dxx_integral_transformOp_aux hT hℓ hP hQ hu
  have hv_eq : v = u + fun t x ↦ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y := by
    funext t x
    exact transformOp_apply K u t x
  refine ⟨hv_eq ▸ hu.add hT hℓ hIu, ?_, ?_⟩
  · intro t ht x hx
    rw [hv_eq, hu.dt_add hT hIu ht hx, hdt_Iu t ht x hx]
  · intro t ht x hx
    rw [hv_eq, hu.dx_add hℓ hIu ht hx, hdx_Iu t ht x hx, add_assoc]

/-- **Formula `(2.10)`** (`\label{saboromond}`): second spatial derivative of the Volterra
integral term `x ↦ ∫_0^x K(x, y) u(t, y) dy`. -/
theorem dxx_integral_transformOp {N : ℕ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u : ℝ → ℝ → (Fin N → ℂ)} (hu : IsC12On T ℓ u) :
    let K := goursatKernel ℓ P Q
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dxx ℓ (fun τ s ↦ ∫ y in (0 : ℝ)..s, K s y *ᵥ u τ y) t x =
        (Q x - P x) *ᵥ u t x +
        (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u t y) +
        K x 0 *ᵥ dx ℓ u t 0 +
        ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ u t y :=
  fun t ht x hx ↦ (dxx_integral_transformOp_aux hT hℓ hP hQ hu).2.2.2 t ht x hx

/-- **Lemma 2** (`\label{main}`, `(2.4)`): if `u ∈ C^{1,2}` solves `σ ∂_t u - ∂_x^2 u + P u = 0`
in `(0, T) × (0, ℓ)`, then `ṽ := transformOp (goursatKernel ℓ P Q) u` lies in `C^{1,2}` and
satisfies `σ ∂_t ṽ - ∂_x^2 ṽ + Q ṽ = -K(x, 0) ∂_x u(t, 0)` on `[0, T] × [0, ℓ]` (and
`(0, T) × (0, ℓ)`) with Cauchy data `∂_x ṽ(t, 0) = ∂_x u(t, 0)` and `ṽ(t, 0) = u(t, 0)`
(correcting the `\widetilde u` typographical slip at line 777 of `main.tex`). -/
theorem lemma2_main {N : ℕ} {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u : ℝ → ℝ → (Fin N → ℂ)} (hu : IsC12On T ℓ u)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P u t x = 0) :
    let K := goursatKernel ℓ P Q
    let v := transformOp K u
    IsC12On T ℓ v ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp σ T ℓ Q v t x = -(K x 0 *ᵥ dx ℓ u t 0)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      evolutionOp σ T ℓ Q v t x = -(K x 0 *ᵥ dx ℓ u t 0)) ∧
    (∀ t ∈ Icc 0 T, dx ℓ v t 0 = dx ℓ u t 0) ∧
    (∀ t ∈ Icc 0 T, v t 0 = u t 0) := by
  intro K v
  have hsol_Icc := evolutionOp_eqOn_Icc_of_Ioo hT hℓ hP.isC0MatrixOn hu hsol
  obtain ⟨hIu, hdt_Iu, hdx_Iu, hdxx_Iu⟩ := dxx_integral_transformOp_aux hT hℓ hP hQ hu
  have hv_eq : v = u + fun t x ↦ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y := by
    funext t x
    exact transformOp_apply K u t x
  have hv_c12 : IsC12On T ℓ v := hv_eq ▸ hu.add hT hℓ hIu
  have hK_c := goursatKernel_continuousOn_omega hℓ hP hQ
  have hK_c0 : ∀ i j : Fin N, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ) :=
    open scoped Matrix.Norms.Operator in continuousOn_matrix_iff.mp hK_c
  have hu_pi : ∀ j : Fin N, IsC12On T ℓ (fun t x ↦ u t x j) := isC12On_pi_iff.mp hu
  have hpde_Icc : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      evolutionOp σ T ℓ Q v t x = -(K x 0 *ᵥ dx ℓ u t 0) := by
    intro t ht x hx
    have hdt_v := hu.dt_add hT hIu ht hx
    have hdxx_v := hu.dxx_add hℓ hIu ht hx
    rw [hdt_Iu t ht x hx] at hdt_v
    rw [hdxx_Iu t ht x hx] at hdxx_v
    rw [hv_eq, evolutionOp_def, hdt_v, hdxx_v]
    simp only [Pi.add_apply]
    have hKu_int := intervalIntegrable_K_mulVec hK_c0 hu.continuousOn ht hx
    have hKdt_int := intervalIntegrable_K_mulVec hK_c0 hu.continuousOn_dt ht hx
    have hKdxx_int := intervalIntegrable_K_mulVec hK_c0 hu.continuousOn_dxx ht hx
    have hQKP_int : IntervalIntegrable
        (fun y ↦ (Q x * K x y - K x y * P y) *ᵥ u t y) volume 0 x := by
      refine intervalIntegrable_of_continuousOn_Icc hx.1 (continuousOn_pi.mpr fun i ↦ ?_)
      refine continuousOn_sum_fin _ fun j ↦ ?_
      have heq : (fun y ↦ (Q x * K x y - K x y * P y) i j) = fun y ↦
          (∑ k : Fin N, Q x i k * K x y k j) - ∑ k : Fin N, K x y i k * P y k j := by
        ext y; simp [Matrix.sub_apply, Matrix.mul_apply]
      have hm : ContinuousOn (fun y ↦ (Q x * K x y - K x y * P y) i j) (Icc 0 x) := by
        rw [heq]
        exact (continuousOn_sum_fin _ fun k ↦ continuousOn_const.mul
            (continuousOn_omega_y (fun a b ↦ K a b k j) (hK_c0 k j) hx)).sub
          (continuousOn_sum_fin _ fun k ↦
            (continuousOn_omega_y (fun a b ↦ K a b i k) (hK_c0 i k) hx).mul
              (((isC0MatrixOn_def ℓ P).mp hP.isC0MatrixOn k j).mono (Icc_subset_Icc_right hx.2)))
      exact hm.mul (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx)
    have hQmul_comm : Q x *ᵥ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y =
        ∫ y in (0 : ℝ)..x, (Q x * K x y) *ᵥ u t y := by
      have hcl := (Q x).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hKu_int
      dsimp only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply] at hcl
      rw [← hcl]
      exact intervalIntegral.integral_congr fun y _ ↦ (mul_mulVec_eq (Q x) (K x y) (u t y)).symm
    have hQK_int : IntervalIntegrable (fun y ↦ (Q x * K x y) *ᵥ u t y) volume 0 x := by
      refine intervalIntegrable_of_continuousOn_Icc hx.1 (continuousOn_pi.mpr fun i ↦ ?_)
      refine continuousOn_sum_fin _ fun j ↦ ?_
      have hm : ContinuousOn (fun y ↦ (Q x * K x y) i j) (Icc 0 x) := by
        have heq : (fun y ↦ (Q x * K x y) i j) = fun y ↦ ∑ k : Fin N, Q x i k * K x y k j := by
          ext y; simp [Matrix.mul_apply]
        rw [heq]
        exact continuousOn_sum_fin _ fun k ↦ continuousOn_const.mul
          (continuousOn_omega_y (fun a b ↦ K a b k j) (hK_c0 k j) hx)
      exact hm.mul (continuousOn_rect_y (fun τ y ↦ u τ y j) (hu_pi j).continuousOn ht hx)
    have hvanish_int :
        (((σ • ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) -
          ∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u t y) -
          ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ u t y) +
          Q x *ᵥ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y = 0 := by
      have hsm : σ • ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y =
          ∫ y in (0 : ℝ)..x, σ • (K x y *ᵥ dt T u t y) :=
        (intervalIntegral.integral_smul σ _).symm
      have hi_sm : IntervalIntegrable (fun y ↦ σ • (K x y *ᵥ dt T u t y)) volume 0 x :=
        hKdt_int.smul σ
      rw [hQmul_comm, hsm,
        ← intervalIntegral.integral_sub hi_sm hQKP_int,
        ← intervalIntegral.integral_sub (hi_sm.sub hQKP_int) hKdxx_int,
        ← intervalIntegral.integral_add ((hi_sm.sub hQKP_int).sub hKdxx_int) hQK_int]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : Fin N → ℂ)) (fun y hy ↦ ?_),
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hx.1] at hy
      have hyℓ : y ∈ Icc 0 ℓ := ⟨hy.1, hy.2.trans hx.2⟩
      have hsol_y := hsol_Icc t ht y hyℓ
      rw [evolutionOp_def] at hsol_y
      have hsub_mat : (Q x * K x y - K x y * P y) *ᵥ u t y =
          (Q x * K x y) *ᵥ u t y - K x y *ᵥ (P y *ᵥ u t y) := by
        rw [Matrix.sub_mulVec, mul_mulVec_eq (K x y) (P y) (u t y)]
      have hlin_y : σ • (K x y *ᵥ dt T u t y) - (Q x * K x y - K x y * P y) *ᵥ u t y -
            K x y *ᵥ dxx ℓ u t y + (Q x * K x y) *ᵥ u t y =
          K x y *ᵥ (σ • dt T u t y - dxx ℓ u t y + P y *ᵥ u t y) := by
        rw [hsub_mat, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
        abel_nf
      rw [hlin_y, hsol_y, Matrix.mulVec_zero]
    have hsol_x := hsol_Icc t ht x hx
    rw [evolutionOp_def] at hsol_x
    have hPQ_vec : (Q x - P x) *ᵥ u t x = Q x *ᵥ u t x - P x *ᵥ u t x := Matrix.sub_mulVec _ _ _
    have hsmul_add : σ • (dt T u t x + ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) =
        σ • dt T u t x + σ • ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y := smul_add _ _ _
    have hQ_add : Q x *ᵥ (u t x + ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y) =
        Q x *ᵥ u t x + Q x *ᵥ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y := Matrix.mulVec_add _ _ _
    rw [hsmul_add, hQ_add, hPQ_vec]
    have hcomb :
        (σ • dt T u t x + σ • ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) -
            (dxx ℓ u t x + ((Q x *ᵥ u t x - P x *ᵥ u t x) +
              (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u t y) +
              K x 0 *ᵥ dx ℓ u t 0 + ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ u t y)) +
            (Q x *ᵥ u t x + Q x *ᵥ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y) =
          (σ • dt T u t x - dxx ℓ u t x + P x *ᵥ u t x) +
            ((((σ • ∫ y in (0 : ℝ)..x, K x y *ᵥ dt T u t y) -
              ∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u t y) -
              ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ u t y) +
              Q x *ᵥ ∫ y in (0 : ℝ)..x, K x y *ᵥ u t y) -
            K x 0 *ᵥ dx ℓ u t 0 := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomb, hsol_x, zero_add, hvanish_int, zero_sub]
  refine ⟨hv_c12, fun t ht x hx ↦ hpde_Icc t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx),
    hpde_Icc, ?_, ?_⟩
  · intro t ht
    have h0 := hu.dx_add hℓ hIu ht (left_mem_Icc.mpr hℓ.le)
    rw [hdx_Iu t ht 0 (left_mem_Icc.mpr hℓ.le),
      goursatKernel_zero_zero hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn] at h0
    rw [hv_eq, h0]
    simp [Matrix.zero_mulVec]
  · intro t _
    simp [v]

/-- Joint non-vacuity witness for `lemma2_main` with distinct nonzero potentials `P = 1`, `Q = 2`
and nonzero solution `u(t, x) = exp(-t)`. -/
theorem lemma2_main_nonvacuous :
    ∃ (N : ℕ) (σ : ℂ) (T ℓ : ℝ) (_ : 0 < T) (_ : 0 < ℓ)
      (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (_ : IsC1MatrixOn ℓ P) (_ : IsC1MatrixOn ℓ Q)
      (u : ℝ → ℝ → (Fin N → ℂ)) (_ : IsC12On T ℓ u),
      P 0 ≠ Q 0 ∧ u 0 0 ≠ 0 ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P u t x = 0) := by
  let P : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (2 : ℂ) • 1
  let u : ℝ → ℝ → (Fin 1 → ℂ) := fun t _ _ ↦ (Real.exp (-t) : ℂ)
  have hP : IsC1MatrixOn 1 P := (isC1MatrixOn_def 1 P).mpr fun _ _ ↦ contDiffOn_const
  have hQ : IsC1MatrixOn 1 Q := (isC1MatrixOn_def 1 Q).mpr fun _ _ ↦ contDiffOn_const
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ (Real.exp (-τ) : ℂ)) (-(Real.exp (-t) : ℂ)) t :=
    fun t ↦ by
      have hr : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).congr_deriv (by simp)
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ (Real.exp (-p.1) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.neg)
  have hu0 : IsC12On 1 1 (fun t _ ↦ (Real.exp (-t) : ℂ)) := by
    have hdt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        dt 1 (fun τ _ ↦ (Real.exp (-τ) : ℂ)) t x = -(Real.exp (-t) : ℂ) := fun t ht _ ↦ by
      rw [dt_def]
      exact (hexp_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
    have hdx : ∀ t (x : ℝ), dx 1 (fun τ _ ↦ (Real.exp (-τ) : ℂ)) t x = 0 := fun t x ↦ by
      simp [dx_def]
    have hdxx : ∀ t (x : ℝ), dxx 1 (fun τ _ ↦ (Real.exp (-τ) : ℂ)) t x = 0 := fun t x ↦ by
      simp [dxx_def, dx_def]
    refine isC12On_iff.mpr
      ⟨hexp_c.continuousOn, fun _ _ t _ ↦ (hexp_d t).differentiableAt.differentiableWithinAt,
      fun _ _ ↦ differentiableOn_const _, ?_, ?_, ?_, ?_⟩
    · intro t _
      exact (differentiableOn_const (0 : ℂ)).congr fun x _ ↦ hdx t x
    · exact hexp_c.neg.continuousOn.congr fun p hp ↦ hdt p.1 hp.1 p.2
    · exact (continuousOn_const (c := (0 : ℂ))).congr fun p _ ↦ hdx p.1 p.2
    · exact (continuousOn_const (c := (0 : ℂ))).congr fun p _ ↦ hdxx p.1 p.2
  have hu : IsC12On 1 1 u := isC12On_pi_iff.mpr fun _ ↦ hu0
  refine ⟨1, 1, 1, 1, one_pos, one_pos, P, Q, hP, hQ, u, hu, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [P, Q] at h0
  · intro h
    have h0 := congrFun h 0
    simp [u] at h0
  · intro t ht x hx
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    have hdt_u : dt 1 u t x = -u t x := by
      ext i
      rw [IsC12On.dt_apply (fun _ ↦ hu0) htI hxI i, dt_def]
      simpa [u] using ((hexp_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t htI))
    have hdxx_u : dxx 1 u t x = 0 := by
      ext i
      rw [IsC12On.dxx_apply (fun _ ↦ hu0) htI hxI i, dxx_def]
      simp [dx_def]
    rw [evolutionOp_def, hdt_u, hdxx_u, one_smul]
    simp only [P, Matrix.one_mulVec, sub_zero, neg_add_cancel]

end Lemma2Main

end Papers.arxiv_2407_12205
