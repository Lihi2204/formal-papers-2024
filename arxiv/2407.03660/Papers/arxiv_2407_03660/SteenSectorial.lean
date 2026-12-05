module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# The Voronoï–Steen Function and Sectorial Mellin–Barnes Theory

This module develops the complex-analytic sectorial theory of the Voronoï–Steen function
$$V(z \mid a_1, \dots, a_n) =
  \frac{1}{2\pi i} \int_{(c)} \prod_{j=1}^n \Gamma(s + a_j)\,z^{-s}\,ds$$
and its zero-parameter specialization $V(z \mid \bar{0}_d)$:

1. **Principal-branch Mellin–Barnes definitions and evaluation API**: `steenFunction` and
   `steenZero`, together with integral unfolding, positive real-axis `mellinInv` bridge,
   empty-product vanishing, and parameter permutation invariance.
2. **Vertical Stirling exponential decay and sectorial holomorphy**: quantitative exponential bound
   `‖∏ j, Γ(σ + i t + a j)‖ ≤ M * exp (-θ₀ * |t|)` uniformly across strips `σ ∈ [σ₁, σ₂]` for every
   `θ₀ < n π / 2` and `-(a j).re < σ₁`, yielding `AnalyticOnNhd ℂ` on the maximal cut-plane sector
   `{z ∈ Complex.slitPlane | |z.arg| < n π / 2}` and on the open right half-plane `{0 < z.re}`.
3. **Abscissa independence and power-law sector bounds**: contour-shift invariance
   `steenFunction c₁ a z = steenFunction c₂ a z` across all valid abscissae
   `c₁, c₂ > max_j (-Re a_j)` on the cut-plane sector, arbitrary-abscissa representation of
   `steenZero`, and uniform `‖steenZero d z‖ ≤ C * ‖z‖ ^ (-c)` bounds on closed subsectors
   `|z.arg| ≤ θ₁ < d π / 2`.

## Main declarations

* `Papers.arxiv_2407_03660.steenFunction`, `Papers.arxiv_2407_03660.steenFunction_def`,
  `Papers.arxiv_2407_03660.steenFunction_eq_integral`,
  `Papers.arxiv_2407_03660.steenFunction_ofReal`,
  `Papers.arxiv_2407_03660.steenFunction_fin_zero`,
  `Papers.arxiv_2407_03660.steenFunction_comp_equiv`.
* `Papers.arxiv_2407_03660.steenZero`, `Papers.arxiv_2407_03660.steenZero_def`,
  `Papers.arxiv_2407_03660.steenZero_zero`.
* `Papers.arxiv_2407_03660.exists_norm_prod_Gamma_le_exp_strip`,
  `Papers.arxiv_2407_03660.exists_norm_prod_Gamma_le_exp_decay`,
  `Papers.arxiv_2407_03660.verticalIntegrable_prod_Gamma`,
  `Papers.arxiv_2407_03660.analyticOnNhd_steenFunction`,
  `Papers.arxiv_2407_03660.analyticOnNhd_steenFunction_re_pos`,
  `Papers.arxiv_2407_03660.analyticOnNhd_steenZero`,
  `Papers.arxiv_2407_03660.analyticOnNhd_steenZero_re_pos`.
* `Papers.arxiv_2407_03660.eqOn_rightHalfPlane_of_eqOn_pos`,
  `Papers.arxiv_2407_03660.steenFunction_eq_of_gt`,
  `Papers.arxiv_2407_03660.steenZero_eq_steenFunction`,
  `Papers.arxiv_2407_03660.steenZero_ofReal`,
  `Papers.arxiv_2407_03660.exists_norm_steenZero_le_rpow_neg`.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`):
  - `\label{Voronoi Steen function}` (lines 256–261): `steenFunction`, `steenFunction_def`,
    `steenFunction_eq_integral`, `steenZero`, `steenZero_def`,
    `exists_norm_prod_Gamma_le_exp_strip`, `exists_norm_prod_Gamma_le_exp_decay`,
    `analyticOnNhd_steenFunction`, `analyticOnNhd_steenZero`, `steenFunction_eq_of_gt`,
    `steenZero_eq_steenFunction`, `steenZero_ofReal`, `exists_norm_steenZero_le_rpow_neg`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

/-! ### Definitions and basic evaluation API -/

/-- The Voronoï–Steen function $V(z \mid a_1, \dots, a_n)$ at vertical contour abscissa `c : ℝ`
with shift parameters `a : Fin n → ℂ`, defined via the principal-branch complex inverse Mellin
integral `(2 π i)⁻¹ ∫_{(c)} (∏ j, Γ(s + a j)) z^{-s} ds`. -/
def steenFunction {n : ℕ} (c : ℝ) (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  MeasureTheory.holomorphicMellinInv c (fun s ↦ ∏ j : Fin n, Complex.Gamma (s + a j)) z

/-- Unfolding equation for `steenFunction` in terms of `MeasureTheory.holomorphicMellinInv`. -/
theorem steenFunction_def {n : ℕ} (c : ℝ) (a : Fin n → ℂ) (z : ℂ) :
    steenFunction c a z =
      MeasureTheory.holomorphicMellinInv c (fun s ↦ ∏ j : Fin n, Complex.Gamma (s + a j)) z := by
  rfl

/-- Explicit vertical-line Bochner integral formula for `steenFunction`. -/
theorem steenFunction_eq_integral {n : ℕ} (c : ℝ) (a : Fin n → ℂ) (z : ℂ) :
    steenFunction c a z =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
          ∏ j : Fin n, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a j) := by
  simp [steenFunction_def, MeasureTheory.holomorphicMellinInv_apply]

/-- On the positive real half-line `0 < x`, `steenFunction` agrees with Mathlib's real inverse
Mellin transform `mellinInv`. -/
theorem steenFunction_ofReal {n : ℕ} (c : ℝ) (a : Fin n → ℂ) {x : ℝ} (hx : 0 < x) :
    steenFunction c a (x : ℂ) =
      mellinInv c (fun s ↦ ∏ j : Fin n, Complex.Gamma (s + a j)) x := by
  rw [steenFunction_def, MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx]

/-- When `n = 0`, the empty Gamma product equals `1` and the vertical oscillatory integrand is not
Lebesgue integrable on `ℝ`, so `steenFunction c a z = 0` under Bochner totalization. -/
@[simp, grind =]
theorem steenFunction_fin_zero (c : ℝ) (a : Fin 0 → ℂ) (z : ℂ) :
    steenFunction c a z = 0 := by
  rw [steenFunction_eq_integral]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  suffices ¬ Integrable
      (fun t : ℝ ↦ Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)) volume by
    rw [integral_undef this, mul_zero]
  intro hint
  set w : ℂ := Complex.log z
  have hnorm : ∀ t : ℝ,
      ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * w)‖ =
        Real.exp (-c * w.re) * Real.exp (t * w.im) := fun t ↦ by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [mul_re, neg_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, neg_im, add_im, zero_add]
    ring
  rcases le_or_gt 0 w.im with hw | hw
  · have hdom : Integrable
        (fun t : ℝ ↦ ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * w)‖)
        (volume.restrict (Ioi 0)) := hint.norm.integrableOn
    have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-c * w.re)) (Ioi (0 : ℝ)) volume := by
      refine hdom.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, hnorm t]
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg ht.le hw))
    simp [integrableOn_const_iff, Real.exp_ne_zero] at hconst
  · have hdom : Integrable
        (fun t : ℝ ↦ ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * w)‖)
        (volume.restrict (Iio 0)) := hint.norm.integrableOn
    have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-c * w.re)) (Iio (0 : ℝ)) volume := by
      refine hdom.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t (ht : t < 0)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, hnorm t]
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos ht.le hw.le))
    simp [integrableOn_const_iff, Real.exp_ne_zero] at hconst

/-- Reindexing the shift tuple `a` by an equivalence `Fin m ≃ Fin n` preserves `steenFunction`. -/
@[simp]
theorem steenFunction_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (c : ℝ) (a : Fin n → ℂ) (z : ℂ) :
    steenFunction c (a ∘ e) z = steenFunction c a z := by
  simp only [steenFunction_def]
  congr 2 with s
  exact Equiv.prod_comp e (fun j ↦ Complex.Gamma (s + a j))

/-- Zero-parameter Voronoï–Steen specialization $V(z \mid \bar{0}_d)$, defined at canonical
abscissa `c = 1` with `d` copies of `0`. -/
def steenZero (d : ℕ) (z : ℂ) : ℂ :=
  steenFunction 1 (fun _ : Fin d ↦ 0) z

/-- Unfolding equation for `steenZero` in terms of `steenFunction`. -/
theorem steenZero_def (d : ℕ) (z : ℂ) :
    steenZero d z = steenFunction 1 (fun _ : Fin d ↦ 0) z := by
  rfl

/-- At `d = 0`, `steenZero 0 z` vanishes identically under Bochner totalization. -/
@[simp, grind =]
theorem steenZero_zero (z : ℂ) : steenZero 0 z = 0 := by
  rw [steenZero_def]
  exact steenFunction_fin_zero 1 _ z

/-! ### Exponential vertical decay of Gamma products and sectorial holomorphy -/

private lemma neg_im_mul_arg_le {s : ℂ} (hs : 0 < s.re) :
    -s.im * s.arg ≤ -(Real.pi / 2) * |s.im| + (Real.pi / 2) * s.re := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have harg_lt : |s.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hsame : s.im * s.arg = |s.im| * |s.arg| := by
    rcases le_or_gt 0 s.im with him | him
    · rw [abs_of_nonneg him, abs_of_nonneg (arg_nonneg_iff.mpr him)]
    · rw [abs_of_neg him, abs_of_neg (arg_neg_iff.mpr him), neg_mul_neg]
  set θ : ℝ := Real.pi / 2 - |s.arg|
  have hsin : 2 / Real.pi * θ ≤ s.re / ‖s‖ := by
    have h1 := Real.mul_le_sin (x := θ) (by dsimp [θ]; linarith)
      (by dsimp [θ]; linarith [abs_nonneg s.arg])
    rwa [Real.sin_pi_div_two_sub, Real.cos_abs, cos_arg hs0] at h1
  have hmul : θ * |s.im| ≤ (Real.pi / 2) * s.re := by
    calc θ * |s.im|
        = (Real.pi / 2) * (2 / Real.pi * θ) * |s.im| := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * (s.re / ‖s‖) * |s.im| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsin (by positivity)) (abs_nonneg _)
      _ = (Real.pi / 2) * s.re * (|s.im| / ‖s‖) := by ring
      _ ≤ (Real.pi / 2) * s.re * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hn).mpr (abs_im_le_norm s)) (by positivity)
      _ = (Real.pi / 2) * s.re := mul_one _
  have hθ_eq : θ * |s.im| = (Real.pi / 2) * |s.im| - s.im * s.arg := by
    dsimp [θ]; rw [sub_mul, mul_comm |s.arg| |s.im|, ← hsame]
  linarith

private lemma exists_norm_Gamma_shift_le_exp_strip_of_nonneg {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (w : ℂ)
    (hw : 0 < σ₁ + w.re) {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ : θ < Real.pi / 2) :
    ∃ M > (0 : ℝ), ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + w)‖ ≤ M * Real.exp (-θ * |t|) := by
  set η : ℝ := Real.pi / 2 - θ
  have hη : 0 < η := sub_pos.mpr hθ
  set α : ℝ := σ₁ + w.re
  set β : ℝ := σ₂ + w.re
  have hαβ : α ≤ β := by dsimp [α, β]; linarith
  have hβ_pos : 0 < β := hw.trans_le hαβ
  have hcont_re : ContinuousOn Real.Gamma (Icc α β) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx ↦ hw.trans_le hx.1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_re
  set B' : ℝ := β + 3 / 2
  have hB' : 0 < B' := by dsimp [B']; positivity
  set K : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3
  have hδ_pos : 0 < Real.pi / 4 := by positivity
  have hδ_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hcos_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
    have hc : Real.cos (Real.pi / 4) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδ_lt.le hδ_pos
    linarith
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  set C_far : ℝ :=
    Real.exp (η * β - B' * Real.log (η / B') + (Real.pi / 2) * β +
      Real.log (2 * Real.pi) / 2 + K + θ * |w.im|)
  set C_near : ℝ := (|M₀| + 1) * Real.exp (θ * (|w.im| + 1))
  set M : ℝ := max C_far C_near
  have hM_pos : 0 < M := lt_max_of_lt_left (Real.exp_pos _)
  refine ⟨M, hM_pos, fun σ hσ_mem t ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I + w
  have hs_re : s.re = σ + w.re := by simp [s]
  have hs_im : s.im = t + w.im := by simp [s]
  have hs_re_pos : 0 < s.re := by rw [hs_re]; linarith [hσ_mem.1]
  have hs_re_le : s.re ≤ β := by rw [hs_re]; dsimp [β]; linarith [hσ_mem.2]
  rcases le_or_gt (|w.im| + 1) |t| with ht_far | ht_near
  · have h_im_ge : 1 ≤ |s.im| := by
      rw [hs_im]
      have htri : |t| - |w.im| ≤ |t + w.im| := by
        simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub t (-w.im)
      linarith
    have hs_norm_ge : 1 ≤ ‖s‖ := h_im_ge.trans (abs_im_le_norm s)
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re_pos
    have harg_le : |s.arg| ≤ Real.pi - Real.pi / 4 :=
      (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)).le.trans (by linarith [Real.pi_pos])
    have hstirl := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ_pos hδ_lt harg_le hs0
    have hK_div : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖s‖) ≤ K := by
      rw [← div_div]
      exact div_le_self hK_nn hs_norm_ge
    have hlog_ge : 0 ≤ Real.log ‖s‖ := Real.log_nonneg hs_norm_ge
    have hre_B : s.re - 1 / 2 ≤ B' := by dsimp [B']; linarith
    have hlog_lin : B' * Real.log ‖s‖ ≤ η * ‖s‖ - B' * Real.log (η / B') := by
      have hpos_ηB : 0 < η / B' := div_pos hη hB'
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hpos_ηB (zero_lt_one.trans_le hs_norm_ge))
      rw [Real.log_mul hpos_ηB.ne' (norm_pos_iff.mpr hs0).ne'] at h1
      have h2 : Real.log ‖s‖ ≤ (η / B') * ‖s‖ - Real.log (η / B') := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hB'.le
      rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hB'.ne'] at h3
    have hnorm_ub : ‖s‖ ≤ β + |s.im| :=
      (norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_pos hs_re_pos]; linarith)
    have hlog_re : (s.re - 1 / 2) * Real.log ‖s‖ ≤ η * (β + |s.im|) - B' * Real.log (η / B') := by
      calc (s.re - 1 / 2) * Real.log ‖s‖
          ≤ B' * Real.log ‖s‖ := mul_le_mul_of_nonneg_right hre_B hlog_ge
        _ ≤ η * ‖s‖ - B' * Real.log (η / B') := hlog_lin
        _ ≤ η * (β + |s.im|) - B' * Real.log (η / B') := by
          linarith [mul_le_mul_of_nonneg_left hnorm_ub hη.le]
    have him_arg := neg_im_mul_arg_le hs_re_pos
    have h_im_tri : |t| - |w.im| ≤ |s.im| := by
      rw [hs_im]
      simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub t (-w.im)
    have hθ_im : -θ * |s.im| ≤ -θ * |t| + θ * |w.im| := by nlinarith
    have hlog_ub : Real.log ‖Complex.Gamma s‖ ≤
        (η * β - B' * Real.log (η / B') + (Real.pi / 2) * β +
          Real.log (2 * Real.pi) / 2 + K + θ * |w.im|) + (-θ * |t|) := by
      have habs := (le_abs_self _).trans hstirl
      have h_comb : η * |s.im| - (Real.pi / 2) * |s.im| = -θ * |s.im| := by dsimp [η]; ring
      linarith [mul_le_mul_of_nonneg_left hs_re_le (by positivity : 0 ≤ Real.pi / 2)]
    have hΓ_pos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hs_re_pos)
    calc ‖Complex.Gamma s‖
        = Real.exp (Real.log ‖Complex.Gamma s‖) := (Real.exp_log hΓ_pos).symm
      _ ≤ Real.exp ((η * β - B' * Real.log (η / B') + (Real.pi / 2) * β +
            Real.log (2 * Real.pi) / 2 + K + θ * |w.im|) + (-θ * |t|)) :=
          Real.exp_le_exp.mpr hlog_ub
      _ = C_far * Real.exp (-θ * |t|) := by rw [Real.exp_add]
      _ ≤ M * Real.exp (-θ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hs_mem : s.re ∈ Icc α β := ⟨by rw [hs_re]; dsimp [α]; linarith [hσ_mem.1], hs_re_le⟩
    have hΓ_re : ‖Complex.Gamma s‖ ≤ |M₀| + 1 := by
      have hM₀_s := hM₀ s.re hs_mem
      rw [Real.norm_eq_abs] at hM₀_s
      calc ‖Complex.Gamma s‖
          ≤ Real.Gamma s.re := norm_Gamma_le_Gamma_re hs_re_pos
        _ ≤ |Real.Gamma s.re| := le_abs_self _
        _ ≤ M₀ := hM₀_s
        _ ≤ |M₀| + 1 := by linarith [le_abs_self M₀]
    have hexp_one : 1 ≤ Real.exp (θ * (|w.im| + 1)) * Real.exp (-θ * |t|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖Complex.Gamma s‖
        ≤ (|M₀| + 1) * 1 := by linarith
      _ ≤ (|M₀| + 1) * (Real.exp (θ * (|w.im| + 1)) * Real.exp (-θ * |t|)) :=
          mul_le_mul_of_nonneg_left hexp_one (by positivity)
      _ = C_near * Real.exp (-θ * |t|) := by dsimp [C_near]; ring
      _ ≤ M * Real.exp (-θ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma exists_norm_prod_Gamma_le_exp_strip_of_nonneg {n : ℕ} (hn : 1 ≤ n) {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (a : Fin n → ℂ) (ha : ∀ j, -(a j).re < σ₁) {θ₀ : ℝ}
    (hθ_nn : 0 ≤ θ₀) (hθ : θ₀ < (n : ℝ) * Real.pi / 2) :
    ∃ M > (0 : ℝ), ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖∏ j : Fin n, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + a j)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_div : θ₀ / (n : ℝ) < Real.pi / 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
  choose M_fn hM_pos hM_bd using fun j : Fin n ↦
    exists_norm_Gamma_shift_le_exp_strip_of_nonneg hσ (a j) (by linarith [ha j])
      (div_nonneg hθ_nn hn_pos.le) hθ_div
  refine ⟨∏ j : Fin n, M_fn j, Finset.prod_pos fun j _ ↦ hM_pos j, fun σ hσ_mem t ↦ ?_⟩
  rw [norm_prod]
  calc ∏ j : Fin n, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + a j)‖
      ≤ ∏ j : Fin n, (M_fn j * Real.exp (-(θ₀ / (n : ℝ)) * |t|)) := by
        gcongr with j
        exact hM_bd j σ hσ_mem t
    _ = (∏ j : Fin n, M_fn j) * (Real.exp (-(θ₀ / (n : ℝ)) * |t|)) ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (∏ j : Fin n, M_fn j) * Real.exp (-θ₀ * |t|) := by
        rw [← Real.exp_nat_mul]
        congr 2
        field_simp [hn_pos.ne']

/-- **Uniform strip exponential vertical decay for Gamma products**: when `1 ≤ n`, `σ₁ ≤ σ₂`, and
`-(a j).re < σ₁` for every `j : Fin n`, the product `∏ j, Γ(σ + i t + a j)` is bounded uniformly on
`σ ∈ [σ₁, σ₂]` by `M * exp (-θ₀ * |t|)` for every angle `θ₀ < n π / 2`. -/
theorem exists_norm_prod_Gamma_le_exp_strip {n : ℕ} (hn : 1 ≤ n) {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (a : Fin n → ℂ) (ha : ∀ j, -(a j).re < σ₁) {θ₀ : ℝ}
    (hθ : θ₀ < (n : ℝ) * Real.pi / 2) :
    ∃ M > (0 : ℝ), ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖∏ j : Fin n, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + a j)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  have hπ : 0 < (n : ℝ) * Real.pi / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_norm_prod_Gamma_le_exp_strip_of_nonneg hn hσ a ha
    (le_max_right θ₀ 0) (max_lt hθ hπ)
  refine ⟨M, hM_pos, fun σ hσ_mem t ↦ (hM_bd σ hσ_mem t).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [le_max_left θ₀ 0, abs_nonneg t])) hM_pos.le

/-- **Vertical Stirling exponential decay for Gamma products**: when `1 ≤ n` and `-(a j).re < c`
for every `j : Fin n`, the product `∏ j, Γ(c + i t + a j)` decays faster than `exp (-θ₀ * |t|)`
along the vertical line `Re s = c` for every angle `θ₀ < n π / 2`. -/
theorem exists_norm_prod_Gamma_le_exp_decay {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (a : Fin n → ℂ)
    (hc : ∀ j, -(a j).re < c) {θ₀ : ℝ} (hθ : θ₀ < (n : ℝ) * Real.pi / 2) :
    ∃ M > (0 : ℝ), ∀ t : ℝ,
      ‖∏ j : Fin n, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a j)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_norm_prod_Gamma_le_exp_strip hn le_rfl a hc hθ
  exact ⟨M, hM_pos, fun t ↦ hM_bd c ⟨le_rfl, le_rfl⟩ t⟩

private lemma continuous_prod_Gamma_vertical {n : ℕ} {c : ℝ} {a : Fin n → ℂ}
    (hc : ∀ j, -(a j).re < c) :
    Continuous (fun t : ℝ ↦
      ∏ j : Fin n, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a j)) := by
  have heach : ∀ j : Fin n, Continuous (fun t : ℝ ↦
      Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a j)) := fun j ↦ by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp
      (by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I + a j).continuousAt
    have hre := congrArg Complex.re hm
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, neg_re, natCast_re] at hre
    linarith [hc j, Nat.cast_nonneg (α := ℝ) m]
  refine Finset.induction_on Finset.univ (by fun_prop) fun j s hj ih ↦ ?_
  have hmul : Continuous (fun t : ℝ ↦
      Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a j) *
        ∏ k ∈ s, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a k)) := by
    have hj_cont := heach j
    fun_prop
  exact hmul.congr fun t ↦ by simp [Finset.prod_insert hj]

/-- Vertical integrability of `s ↦ ∏ j, Γ(s + a j)` along any line `Re s = c` strictly to the
right of all poles `-(a j).re` when `1 ≤ n`. -/
theorem verticalIntegrable_prod_Gamma {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {a : Fin n → ℂ}
    (hc : ∀ j, -(a j).re < c) :
    VerticalIntegrable (fun s ↦ ∏ j : Fin n, Complex.Gamma (s + a j)) c := by
  have hπ : (0 : ℝ) < (n : ℝ) * Real.pi / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨M, _, hM⟩ := exists_norm_prod_Gamma_le_exp_decay hn c a hc (half_lt_self hπ)
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-(((n : ℝ) * Real.pi / 2) / 2) * |t|)) := by
    set η : ℝ := ((n : ℝ) * Real.pi / 2) / 2
    have hη : 0 < η := half_pos hπ
    have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
        (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
    have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
      (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
        (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  exact (hexp_int.const_mul M).mono' (continuous_prod_Gamma_vertical hc).aestronglyMeasurable
    (.of_forall hM)

/-- **Sectorial holomorphy of `steenFunction`**: when `1 ≤ n` and `-(a j).re < c` for every `j`,
`steenFunction c a` is complex-analytic on the cut-plane sector
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < n * π / 2}`. -/
theorem analyticOnNhd_steenFunction {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {a : Fin n → ℂ}
    (hc : ∀ j, -(a j).re < c) :
    AnalyticOnNhd ℂ (steenFunction c a)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < (n : ℝ) * Real.pi / 2} := by
  rintro z₀ ⟨hz₀_slit, hz₀_arg⟩
  set θ₀ : ℝ := (|z₀.arg| + (n : ℝ) * Real.pi / 2) / 2
  obtain ⟨M, _, hM⟩ := exists_norm_prod_Gamma_le_exp_decay hn c a hc
    (show θ₀ < (n : ℝ) * Real.pi / 2 by dsimp [θ₀]; linarith)
  exact MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay
    (continuous_prod_Gamma_vertical hc).aestronglyMeasurable hM z₀
    ⟨hz₀_slit, by dsimp [θ₀]; linarith⟩

private lemma re_pos_subset_sector {n : ℕ} (hn : 1 ≤ n) :
    {z : ℂ | 0 < z.re} ⊆
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < (n : ℝ) * Real.pi / 2} := by
  intro z (hz : 0 < z.re)
  refine ⟨mem_slitPlane_iff.mpr (Or.inl hz), ?_⟩
  have harg : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith [Real.pi_pos]

/-- **Right half-plane holomorphy of `steenFunction`**: for `1 ≤ n` and `-(a j).re < c`,
`steenFunction c a` is complex-analytic on `{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_steenFunction_re_pos {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {a : Fin n → ℂ}
    (hc : ∀ j, -(a j).re < c) :
    AnalyticOnNhd ℂ (steenFunction c a) {z : ℂ | 0 < z.re} := by
  exact (analyticOnNhd_steenFunction hn hc).mono (re_pos_subset_sector hn)

/-- **Sectorial holomorphy of `steenZero`**: for `1 ≤ d`, `steenZero d` is complex-analytic on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < d * π / 2}`. -/
theorem analyticOnNhd_steenZero {d : ℕ} (hd : 1 ≤ d) :
    AnalyticOnNhd ℂ (steenZero d)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < (d : ℝ) * Real.pi / 2} := by
  rw [funext (steenZero_def d)]
  exact analyticOnNhd_steenFunction hd (fun _ ↦ by simp)

/-- **Right half-plane holomorphy of `steenZero`**: for `1 ≤ d`, `steenZero d` is complex-analytic
on `{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_steenZero_re_pos {d : ℕ} (hd : 1 ≤ d) :
    AnalyticOnNhd ℂ (steenZero d) {z : ℂ | 0 < z.re} := by
  rw [funext (steenZero_def d)]
  exact analyticOnNhd_steenFunction_re_pos hd (fun _ ↦ by simp)

/-! ### Abscissa independence and sectorial power-law decay -/

private lemma isPreconnected_slitPlane_inter_abs_arg_lt (θ : ℝ) :
    IsPreconnected {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ} := by
  rcases le_or_gt θ 0 with hθ | hθ
  · have hemp : {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨_, harg⟩ ↦ by linarith [abs_nonneg z.arg]
    rw [hemp]
    exact isPreconnected_empty
  · set Θ : ℝ := min θ Real.pi
    have hΘ_pos : 0 < Θ := lt_min hθ Real.pi_pos
    have hΘ_le : Θ ≤ Real.pi := min_le_right _ _
    let Ψ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hconv : Convex ℝ (Ioi (0 : ℝ) ×ˢ Ioo (-Θ) Θ) :=
      (convex_Ioi 0).prod (convex_Ioo (-Θ) Θ)
    have himg : Ψ '' (Ioi (0 : ℝ) ×ˢ Ioo (-Θ) Θ) =
        {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ} := by
      ext z
      constructor
      · rintro ⟨⟨r, φ⟩, hmem, rfl⟩
        have hr : 0 < r := hmem.1
        have hφ1 : -Θ < φ := hmem.2.1
        have hφ2 : φ < Θ := hmem.2.2
        dsimp [Ψ]
        have hφ_abs : |φ| < Θ := abs_lt.mpr ⟨hφ1, hφ2⟩
        have hφ_pi : φ ∈ Ioc (-Real.pi) Real.pi :=
          ⟨by linarith, hφ2.le.trans hΘ_le⟩
        have harg_eq : ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).arg = φ := by
          rw [exp_mul_I]
          exact arg_mul_cos_add_sin_mul_I hr hφ_pi
        have hz_ne : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
        refine ⟨mem_slitPlane_iff_arg.mpr ⟨?_, hz_ne⟩, ?_⟩
        · rw [harg_eq]; linarith
        · rw [harg_eq]; exact hφ_abs.trans_le (min_le_left _ _)
      · rintro ⟨hz_slit, hz_arg⟩
        obtain ⟨harg_ne_pi, hz_ne⟩ := mem_slitPlane_iff_arg.mp hz_slit
        have harg_lt_pi : |z.arg| < Real.pi :=
          abs_lt.mpr ⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) harg_ne_pi⟩
        have harg_Θ : z.arg ∈ Ioo (-Θ) Θ := abs_lt.mp (lt_min hz_arg harg_lt_pi)
        exact ⟨⟨‖z‖, z.arg⟩, ⟨norm_pos_iff.mpr hz_ne, harg_Θ⟩, norm_mul_exp_arg_mul_I z⟩
    rw [← himg]
    exact hconv.isPreconnected.image Ψ (by fun_prop : Continuous Ψ).continuousOn

private lemma eqOn_sector_of_eqOn_pos {f g : ℂ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ} := by
  have hre : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun k heq ↦ by
        have hre_eq := congrArg Complex.re heq
        simp only [ofReal_re, one_re] at hre_eq
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  refine hf.eqOn_of_preconnected_of_frequently_eq hg
    (isPreconnected_slitPlane_inter_abs_arg_lt θ) ⟨one_mem_slitPlane, by simp [hθ]⟩
    (htend.frequently (Frequently.of_forall fun k ↦ hpos _ (by positivity)))

/-- Analytic continuation from the positive real half-line `(0, ∞)` to the open right half-plane
`{z : ℂ | 0 < z.re}`. -/
theorem eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | 0 < z.re} := by
  have hset : {z : ℂ | 0 < z.re} =
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi / 2} := by
    ext z
    constructor
    · intro hz
      exact ⟨mem_slitPlane_iff.mpr (Or.inl hz), abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩
    · rintro ⟨hz_slit, hz_arg⟩
      exact (abs_arg_lt_pi_div_two_iff.mp hz_arg).resolve_right (slitPlane_ne_zero hz_slit)
  rw [hset] at hf hg ⊢
  exact eqOn_sector_of_eqOn_pos (by positivity) hf hg hpos

/-- **Abscissa independence of `steenFunction`**: if `1 ≤ n` and two vertical contour abscissae
`c₁, c₂` both lie strictly to the right of all poles `-(a j).re`, then
`steenFunction c₁ a z = steenFunction c₂ a z` throughout the cut-plane sector
`{z ∈ Complex.slitPlane | |z.arg| < n * π / 2}`. -/
theorem steenFunction_eq_of_gt {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : ℝ} {a : Fin n → ℂ}
    (hc₁ : ∀ j, -(a j).re < c₁) (hc₂ : ∀ j, -(a j).re < c₂)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (harg : |z.arg| < (n : ℝ) * Real.pi / 2) :
    steenFunction c₁ a z = steenFunction c₂ a z := by
  have hθ : 0 < (n : ℝ) * Real.pi / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine eqOn_sector_of_eqOn_pos hθ (analyticOnNhd_steenFunction hn hc₁)
    (analyticOnNhd_steenFunction hn hc₂) (fun x hx ↦ ?_) ⟨hz, harg⟩
  rw [steenFunction_ofReal c₁ a hx, steenFunction_ofReal c₂ a hx]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set α : ℝ := Finset.univ.sup' hne (fun j ↦ -(a j).re)
  have hα_lt_min : α < min c₁ c₂ :=
    lt_min ((Finset.sup'_lt_iff hne).mpr fun j _ ↦ hc₁ j)
      ((Finset.sup'_lt_iff hne).mpr fun j _ ↦ hc₂ j)
  set β : ℝ := max c₁ c₂ + 1
  have heach_diff : ∀ j : Fin n, DifferentiableOn ℂ (fun s ↦ Complex.Gamma (s + a j))
      {s : ℂ | α < s.re ∧ s.re < β} := fun j s hs ↦ by
    have hj_le : -(a j).re ≤ α := Finset.le_sup' (fun k ↦ -(a k).re) (Finset.mem_univ j)
    refine ((differentiableAt_Gamma _ fun m hm ↦ ?_).comp s
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ z + a j) s)).differentiableWithinAt
    have hre := congrArg Complex.re hm
    simp only [add_re, neg_re, natCast_re] at hre
    linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
  have hdiff : DifferentiableOn ℂ (fun s ↦ ∏ j : Fin n, Complex.Gamma (s + a j))
      {s : ℂ | α < s.re ∧ s.re < β} :=
    Finset.induction_on Finset.univ (differentiableOn_const 1) fun j u hj ih ↦
      ((heach_diff j).mul ih).congr fun s _ ↦ by simp [Finset.prod_insert hj]
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_norm_prod_Gamma_le_exp_strip hn
    (min_le_max (a := c₁) (b := c₂)) a (fun j ↦ lt_min (hc₁ j) (hc₂ j)) (half_lt_self hθ)
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
    (a := α) (b := β)
    ⟨hα_lt_min.trans_le (min_le_left _ _), (le_max_left c₁ c₂).trans_lt (lt_add_one _)⟩
    ⟨hα_lt_min.trans_le (min_le_right _ _), (le_max_right c₁ c₂).trans_lt (lt_add_one _)⟩
    hx hdiff (verticalIntegrable_prod_Gamma hn hc₁) (verticalIntegrable_prod_Gamma hn hc₂)
    fun ε hε ↦ ?_
  set η : ℝ := ((n : ℝ) * Real.pi / 2) / 2
  have hη : 0 < η := half_pos hθ
  have hlim : Tendsto (fun T : ℝ ↦ M * Real.exp (-η * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨T₀, fun t ht σ hσ ↦ (hM_bd σ hσ t).trans ?_⟩
  have hd := hT₀ |t| ht
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hd
  exact hd.le

/-- **Arbitrary-abscissa representation of `steenZero`**: for `1 ≤ d` and any `0 < c`,
`steenZero d z = steenFunction c (fun _ : Fin d ↦ 0) z` across the sector
`{z ∈ Complex.slitPlane | |z.arg| < d * π / 2}`. -/
theorem steenZero_eq_steenFunction {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (harg : |z.arg| < (d : ℝ) * Real.pi / 2) :
    steenZero d z = steenFunction c (fun _ : Fin d ↦ 0) z := by
  rw [steenZero_def]
  exact steenFunction_eq_of_gt hd (fun _ ↦ by simp) (fun _ ↦ by simpa using hc) hz harg

/-- On the positive real half-line `0 < x`, `steenZero d (x : ℂ)` equals
`mellinInv c (fun s ↦ Complex.Gamma s ^ d) x` for any `1 ≤ d` and `0 < c`. -/
theorem steenZero_ofReal {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    steenZero d (x : ℂ) = mellinInv c (fun s ↦ Complex.Gamma s ^ d) x := by
  have hθ : 0 < (d : ℝ) * Real.pi / 2 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [steenZero_eq_steenFunction hd hc (ofReal_mem_slitPlane.mpr hx)
    (by rw [arg_ofReal_of_nonneg hx.le, abs_zero]; exact hθ),
    steenFunction_ofReal c _ hx]
  congr 1
  ext s
  simp

/-- **Quantitative power-law decay of `steenZero` on closed subsectors**: for `1 ≤ d`, every
`0 < c`, and every closed subsector `|z.arg| ≤ θ₁ < d * π / 2` in `Complex.slitPlane`, there exists
`C > 0` such that `‖steenZero d z‖ ≤ C * ‖z‖ ^ (-c)`. -/
theorem exists_norm_steenZero_le_rpow_neg {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (hc : 0 < c)
    {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₁ < (d : ℝ) * Real.pi / 2) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z ∈ Complex.slitPlane → |z.arg| ≤ θ₁ →
      ‖steenZero d z‖ ≤ C * ‖z‖ ^ (-c) := by
  set θ₀ : ℝ := (θ₁ + (d : ℝ) * Real.pi / 2) / 2
  have hθ₁_lt : θ₁ < θ₀ := by dsimp [θ₀]; linarith
  have hθ₀_nn : 0 ≤ θ₀ := by linarith [hθ₁, hθ₁_lt]
  have hθ₀_lt : θ₀ < (d : ℝ) * Real.pi / 2 := by dsimp [θ₀]; linarith
  set η : ℝ := θ₀ - θ₁
  have hη : 0 < η := sub_pos.mpr hθ₁_lt
  obtain ⟨M, hM_pos, hM_strip⟩ := exists_norm_prod_Gamma_le_exp_strip_of_nonneg hd
    (le_rfl : c ≤ c) (fun _ : Fin d ↦ 0) (fun _ ↦ by simpa using hc) hθ₀_nn hθ₀_lt
  have hM_bd : ∀ t : ℝ,
      ‖∏ _ : Fin d, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 0)‖ ≤
        M * Real.exp (-θ₀ * |t|) := fun t ↦ hM_strip c ⟨le_rfl, le_rfl⟩ t
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
        (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
    have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
      (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
        (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  set I_η : ℝ := ∫ t : ℝ, Real.exp (-η * |t|)
  have hI_nn : 0 ≤ I_η := integral_nonneg fun t ↦ (Real.exp_pos _).le
  set C : ℝ := (2 * Real.pi)⁻¹ * M * I_η + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun z hz hz_arg ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [steenZero_eq_steenFunction hd hc hz (hz_arg.trans_lt hθ₂), steenFunction_eq_integral,
    norm_mul, norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hint_z := (MeasureTheory.integrable_holomorphicMellinInv_integrand_of_exp_decay
    (φ := fun s ↦ ∏ _ : Fin d, Complex.Gamma (s + 0))
    (continuous_prod_Gamma_vertical (a := fun _ : Fin d ↦ 0)
      (fun _ ↦ by simpa using hc)).aestronglyMeasurable hM_bd hz0 (hz_arg.trans_lt hθ₁_lt)).norm
  have hpt : ∀ t : ℝ,
      ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
          ∏ _ : Fin d, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 0)‖ ≤
        (‖z‖ ^ (-c) * M) * Real.exp (-η * |t|) := fun t ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z).re =
        -c * Real.log ‖z‖ + t * z.arg := by
      simp only [mul_re, neg_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, log_re, neg_im, add_im, zero_add, log_im]
      ring
    have ht_arg : t * z.arg ≤ θ₁ * |t| := by
      calc t * z.arg ≤ |t * z.arg| := le_abs_self _
        _ = |z.arg| * |t| := by rw [abs_mul, mul_comm]
        _ ≤ θ₁ * |t| := mul_le_mul_of_nonneg_right hz_arg (abs_nonneg t)
    rw [hre, Real.exp_add, Real.rpow_def_of_pos hz_pos, mul_comm (Real.log ‖z‖) (-c)]
    calc Real.exp (-c * Real.log ‖z‖) * Real.exp (t * z.arg) *
          ‖∏ _ : Fin d, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 0)‖
        ≤ Real.exp (-c * Real.log ‖z‖) * Real.exp (θ₁ * |t|) * (M * Real.exp (-θ₀ * |t|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_arg) (Real.exp_pos _).le)
            (hM_bd t) (norm_nonneg _) (by positivity)
      _ = (Real.exp (-c * Real.log ‖z‖) * M) *
            (Real.exp (θ₁ * |t|) * Real.exp (-θ₀ * |t|)) := by ring
      _ = (Real.exp (-c * Real.log ‖z‖) * M) * Real.exp (-η * |t|) := by
          rw [← Real.exp_add]; congr 2; dsimp [η]; ring
  have hint_le :
      ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
          ∏ _ : Fin d, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 0)‖ ≤
        (‖z‖ ^ (-c) * M) * I_η := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [integral_const_mul] using
      integral_mono (by simpa [smul_eq_mul] using hint_z)
        (hexp_int.const_mul (‖z‖ ^ (-c) * M)) hpt
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
            ∏ _ : Fin d, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 0)‖
      ≤ (2 * Real.pi)⁻¹ * ((‖z‖ ^ (-c) * M) * I_η) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((2 * Real.pi)⁻¹ * M * I_η) * ‖z‖ ^ (-c) := by ring
    _ ≤ C * ‖z‖ ^ (-c) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hz_pos.le _)

end Papers.arxiv_2407_03660

end
