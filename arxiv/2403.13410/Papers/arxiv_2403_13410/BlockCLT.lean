module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.Variance

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bernstein Block Decomposition and Volkonskii–Rozanov Decoupling

This module proves the mixing decoupling, score-measurability, block-covariance, and
block-parameter existence lemmas underlying the Bernstein big-block/small-block central limit
theorem for the Mellin deconvolution density estimator (Section 5.3, `eq:69`–`eq:612b`). All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.13410».abs_integral_prod_exp_sub_prod_integral_exp_le`: Volkonskii–Rozanov
  characteristic-function decoupling bound for $\alpha$-mixing block functionals.
- `Papers.«arxiv-2403.13410».abs_integral_mul_le_sqrt_mul_sqrt`,
  `Papers.«arxiv-2403.13410».norm_exp_neg_sub_exp_neg_le`,
  `Papers.«arxiv-2403.13410».liminf_limsup_add_tendsto_zero`, and
  `Papers.«arxiv-2403.13410».exists_strictMono_subseq_attaining_liminf_limsup`: analytic
  Cauchy–Schwarz, complex-exponential, and $\liminf$/$\limsup$ subsequence helpers.
- `Papers.«arxiv-2403.13410».est_ae_eq_sum_deconvScore` and
  `Papers.«arxiv-2403.13410».aemeasurable_scaled_est`: deconvolution-score representation and
  almost-everywhere measurability of the rescaled estimator.
- `Papers.«arxiv-2403.13410».integral_sq_finset_sum_le`,
  `Papers.«arxiv-2403.13410».abs_sum_offdiag_block_cov_le`,
  `Papers.«arxiv-2403.13410».block_decomp_finset_sum`,
  `Papers.«arxiv-2403.13410».big_blocks_sub_ord`, and
  `Papers.«arxiv-2403.13410».exists_block_params`: Bernstein block decomposition, block variance
  and off-diagonal covariance bounds, and asymptotic block-size selection.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 5.3 (`eq:69`–`eq:612`).
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

/-! ### 1. Volkonskii–Rozanov Decoupling and General Analytic Helpers -/

section Helpers

private lemma cov_complex_norm_le {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {U V : Ω → ℂ} (hU_meas : Measurable[mA] U) (hV_meas : Measurable[mB] V)
    (hU_bdd : ∀ ω, ‖U ω‖ ≤ 1) (hV_bdd : ∀ ω, ‖V ω‖ ≤ 1) :
    ‖∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P‖ ≤ 16 * alphaMixing mA mB P := by
  let U₁ : Ω → ℝ := fun ω ↦ (U ω).re
  let U₂ : Ω → ℝ := fun ω ↦ (U ω).im
  let V₁ : Ω → ℝ := fun ω ↦ (V ω).re
  let V₂ : Ω → ℝ := fun ω ↦ (V ω).im
  have hU₁m : Measurable[mA] U₁ := Complex.measurable_re.comp hU_meas
  have hU₂m : Measurable[mA] U₂ := Complex.measurable_im.comp hU_meas
  have hV₁m : Measurable[mB] V₁ := Complex.measurable_re.comp hV_meas
  have hV₂m : Measurable[mB] V₂ := Complex.measurable_im.comp hV_meas
  have hU₁b : ∀ ω, |U₁ ω| ≤ 1 := fun ω ↦ (Complex.abs_re_le_norm _).trans (hU_bdd ω)
  have hU₂b : ∀ ω, |U₂ ω| ≤ 1 := fun ω ↦ (Complex.abs_im_le_norm _).trans (hU_bdd ω)
  have hV₁b : ∀ ω, |V₁ ω| ≤ 1 := fun ω ↦ (Complex.abs_re_le_norm _).trans (hV_bdd ω)
  have hV₂b : ∀ ω, |V₂ ω| ≤ 1 := fun ω ↦ (Complex.abs_im_le_norm _).trans (hV_bdd ω)
  have hmem : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, |f ω| ≤ 1) → MemLp f 2 P :=
    fun hm hb ↦ MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hb ω)
  have hU₁Lp := hmem (hU₁m.mono hmA le_rfl) hU₁b
  have hU₂Lp := hmem (hU₂m.mono hmA le_rfl) hU₂b
  have hV₁Lp := hmem (hV₁m.mono hmB le_rfl) hV₁b
  have hV₂Lp := hmem (hV₂m.mono hmB le_rfl) hV₂b
  have hint_c : ∀ {f g : Ω → ℝ}, Integrable f P → Integrable g P →
      (∫ ω, (((f ω : ℝ) : ℂ) + ((g ω : ℝ) : ℂ) * I) ∂P) =
        ((∫ ω, f ω ∂P : ℝ) : ℂ) + ((∫ ω, g ω ∂P : ℝ) : ℂ) * I := fun {f g} hf hg ↦ by
    have hfc : Integrable (fun ω ↦ (f ω : ℂ)) P := Complex.ofRealCLM.integrable_comp hf
    have hgc : Integrable (fun ω ↦ (g ω : ℂ) * I) P :=
      (Complex.ofRealCLM.integrable_comp hg).mul_const I
    rw [integral_add hfc hgc, integral_complex_ofReal, integral_mul_const, integral_complex_ofReal]
  have hU_int : (∫ ω, U ω ∂P) =
      ((∫ ω, U₁ ω ∂P : ℝ) : ℂ) + ((∫ ω, U₂ ω ∂P : ℝ) : ℂ) * I := by
    rw [show U = fun ω ↦ ((U₁ ω : ℝ) : ℂ) + ((U₂ ω : ℝ) : ℂ) * I from
      funext fun ω ↦ (Complex.re_add_im (U ω)).symm]
    exact hint_c (hU₁Lp.integrable one_le_two) (hU₂Lp.integrable one_le_two)
  have hV_int : (∫ ω, V ω ∂P) =
      ((∫ ω, V₁ ω ∂P : ℝ) : ℂ) + ((∫ ω, V₂ ω ∂P : ℝ) : ℂ) * I := by
    rw [show V = fun ω ↦ ((V₁ ω : ℝ) : ℂ) + ((V₂ ω : ℝ) : ℂ) * I from
      funext fun ω ↦ (Complex.re_add_im (V ω)).symm]
    exact hint_c (hV₁Lp.integrable one_le_two) (hV₂Lp.integrable one_le_two)
  have h11_int : Integrable (fun ω ↦ U₁ ω * V₁ ω) P := hU₁Lp.integrable_mul hV₁Lp
  have h22_int : Integrable (fun ω ↦ U₂ ω * V₂ ω) P := hU₂Lp.integrable_mul hV₂Lp
  have h12_int : Integrable (fun ω ↦ U₁ ω * V₂ ω) P := hU₁Lp.integrable_mul hV₂Lp
  have h21_int : Integrable (fun ω ↦ U₂ ω * V₁ ω) P := hU₂Lp.integrable_mul hV₁Lp
  have hUV_int : (∫ ω, U ω * V ω ∂P) =
      ((∫ ω, (U₁ ω * V₁ ω - U₂ ω * V₂ ω) ∂P : ℝ) : ℂ) +
        ((∫ ω, (U₁ ω * V₂ ω + U₂ ω * V₁ ω) ∂P : ℝ) : ℂ) * I := by
    rw [show (fun ω ↦ U ω * V ω) = fun ω ↦
        (((U₁ ω * V₁ ω - U₂ ω * V₂ ω : ℝ) : ℂ) +
          ((U₁ ω * V₂ ω + U₂ ω * V₁ ω : ℝ) : ℂ) * I) from
      funext fun ω ↦ Complex.ext (by simp [U₁, U₂, V₁, V₂]) (by simp [U₁, U₂, V₁, V₂])]
    exact hint_c (h11_int.sub h22_int) (h12_int.add h21_int)
  have hcov_eq : ∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P =
      (((cov[U₁, V₁; P] - cov[U₂, V₂; P] : ℝ) : ℂ) +
        ((cov[U₁, V₂; P] + cov[U₂, V₁; P] : ℝ) : ℂ) * I) := by
    rw [hUV_int, hU_int, hV_int, integral_sub h11_int h22_int, integral_add h12_int h21_int,
      covariance_eq_sub hU₁Lp hV₁Lp, covariance_eq_sub hU₂Lp hV₂Lp,
      covariance_eq_sub hU₁Lp hV₂Lp, covariance_eq_sub hU₂Lp hV₁Lp]
    simp only [Pi.mul_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcov_bd : ∀ {f g : Ω → ℝ}, StronglyMeasurable[mA] f → StronglyMeasurable[mB] g →
      (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) → |cov[f, g; P]| ≤ 4 * alphaMixing mA mB P :=
    fun hf hg hfb hgb ↦ by
      simpa only [mul_one] using abs_covariance_le_four_mul_alphaMixing hmA hmB hf hg
        (.of_forall hfb) (.of_forall hgb)
  have h11 := hcov_bd hU₁m.stronglyMeasurable hV₁m.stronglyMeasurable hU₁b hV₁b
  have h22 := hcov_bd hU₂m.stronglyMeasurable hV₂m.stronglyMeasurable hU₂b hV₂b
  have h12 := hcov_bd hU₁m.stronglyMeasurable hV₂m.stronglyMeasurable hU₁b hV₂b
  have h21 := hcov_bd hU₂m.stronglyMeasurable hV₁m.stronglyMeasurable hU₂b hV₁b
  rw [hcov_eq]
  calc ‖((cov[U₁, V₁; P] - cov[U₂, V₂; P] : ℝ) : ℂ) +
          ((cov[U₁, V₂; P] + cov[U₂, V₁; P] : ℝ) : ℂ) * I‖
      ≤ ‖((cov[U₁, V₁; P] - cov[U₂, V₂; P] : ℝ) : ℂ)‖ +
          ‖((cov[U₁, V₂; P] + cov[U₂, V₁; P] : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |cov[U₁, V₁; P] - cov[U₂, V₂; P]| + |cov[U₁, V₂; P] + cov[U₂, V₁; P]| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|cov[U₁, V₁; P]| + |cov[U₂, V₂; P]|) + (|cov[U₁, V₂; P]| + |cov[U₂, V₁; P]|) :=
        add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ 16 * alphaMixing mA mB P := by linarith

/-- **Volkonskii–Rozanov mixing decoupling inequality**: for a measurable process
`Y : ℕ → Ω → E` and block functionals `η : Fin k → Ω → ℝ` separated by lag `s` (`r ≥ 1`), the
joint characteristic function differs from the product of marginal characteristic functions by at
most `16 * k * α_Y(s + 1)`. -/
theorem abs_integral_prod_exp_sub_prod_integral_exp_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} (hY : ∀ t : ℕ, Measurable (Y t))
    {k r s : ℕ} (hr : 1 ≤ r) {η : Fin k → Ω → ℝ}
    (hη : ∀ j : Fin k,
      Measurable[⨆ (i : ℕ) (_ : j.1 * (r + s) ≤ i ∧ i < j.1 * (r + s) + r),
        MeasurableSpace.comap (Y i) inferInstance] (η j))
    (t : ℝ) :
    ‖∫ ω, (∏ j : Fin k, Complex.exp (I * (t : ℂ) * (η j ω : ℂ))) ∂P -
        ∏ j : Fin k, ∫ ω, Complex.exp (I * (t : ℂ) * (η j ω : ℂ)) ∂P‖ ≤
      16 * (k : ℝ) * natProcessAlphaMixing Y P (s + 1) := by
  let g : ℕ → Ω → ℂ := fun j ω ↦
    if hj : j < k then Complex.exp (I * (t : ℂ) * (η ⟨j, hj⟩ ω : ℂ)) else 1
  have hg_bdd : ∀ j ω, ‖g j ω‖ ≤ 1 := fun j ω ↦ by
    by_cases hj : j < k
    · simp only [g, hj, ↓reduceDIte]
      rw [Complex.norm_exp, show (I * (t : ℂ) * (η ⟨j, hj⟩ ω : ℂ)).re = 0 by simp, Real.exp_zero]
    · simp [g, hj]
  have hg_block : ∀ (j : ℕ) (hj : j < k),
      Measurable[⨆ (i : ℕ) (_ : j * (r + s) ≤ i ∧ i < j * (r + s) + r),
        MeasurableSpace.comap (Y i) inferInstance] (g j) := fun j hj ↦ by
    rw [show g j = fun ω ↦ Complex.exp (I * (t : ℂ) * (η ⟨j, hj⟩ ω : ℂ)) from
      funext fun ω ↦ by simp [g, hj]]
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (I * (t : ℂ) * (u : ℂ))) := by fun_prop
    exact @Measurable.comp Ω ℝ ℂ _ _ _ _ _ hcont.measurable (hη ⟨j, hj⟩)
  have h_ind : ∀ m : ℕ, m ≤ k →
      ‖∫ ω, (∏ j ∈ Finset.range m, g j ω) ∂P - ∏ j ∈ Finset.range m, ∫ ω, g j ω ∂P‖ ≤
        16 * (m : ℝ) * natProcessAlphaMixing Y P (s + 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmk : m < k := Nat.lt_of_succ_le hm
      let U : Ω → ℂ := fun ω ↦ ∏ j ∈ Finset.range m, g j ω
      let V : Ω → ℂ := g m
      have hU_bdd : ∀ ω, ‖U ω‖ ≤ 1 := fun ω ↦ by
        calc ‖U ω‖ ≤ ∏ j ∈ Finset.range m, ‖g j ω‖ := (norm_prod _ _).le
          _ ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hg_bdd j ω)
      have hV_int_bdd : ‖∫ ω, V ω ∂P‖ ≤ 1 := by
        calc ‖∫ ω, V ω ∂P‖ ≤ ∫ ω, ‖V ω‖ ∂P := norm_integral_le_integral_norm _
          _ ≤ ∫ _ω, (1 : ℝ) ∂P :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const (1 : ℝ)) (.of_forall (hg_bdd m))
          _ = 1 := by simp
      have hsplit :
          ∫ ω, (∏ j ∈ Finset.range (m + 1), g j ω) ∂P -
            ∏ j ∈ Finset.range (m + 1), ∫ ω, g j ω ∂P =
          (∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P) +
            ((∫ ω, U ω ∂P) - ∏ j ∈ Finset.range m, ∫ ω, g j ω ∂P) * ∫ ω, V ω ∂P := by
        simp only [Finset.prod_range_succ]; change ∫ ω, U ω * V ω ∂P - _ = _; ring
      have h2_le : ‖((∫ ω, U ω ∂P) - ∏ j ∈ Finset.range m, ∫ ω, g j ω ∂P) * ∫ ω, V ω ∂P‖ ≤
          16 * (m : ℝ) * natProcessAlphaMixing Y P (s + 1) := by
        rw [norm_mul]
        have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ))
          (natProcessAlphaMixing_nonneg Y P (s + 1))
        exact (mul_le_mul (ih hmk.le) hV_int_bdd (norm_nonneg _) hnn).trans_eq (mul_one _)
      have h1_le : ‖∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P‖ ≤
          16 * natProcessAlphaMixing Y P (s + 1) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp [U, mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (natProcessAlphaMixing_nonneg _ _ _)]
        · let τ : ℕ := (m - 1) * (r + s) + r - 1
          have hτ_gap : τ + (s + 1) = m * (r + s) := by
            dsimp only [τ]
            calc (m - 1) * (r + s) + r - 1 + (s + 1)
                = (m - 1) * (r + s) + (r + s) := by omega
              _ = ((m - 1) + 1) * (r + s) := by ring
              _ = m * (r + s) := by rw [Nat.sub_add_cancel hm_pos]
          have hU_past : Measurable[natPastSigma Y τ] U := by
            refine Finset.measurable_prod _ fun j hj ↦ ?_
            have hjm : j < m := Finset.mem_range.mp hj
            refine (hg_block j (hjm.trans hmk)).mono (iSup₂_le fun i hi ↦ ?_) le_rfl
            have hj_le : j ≤ m - 1 := Nat.le_pred_of_lt hjm
            have hi_le : i ≤ τ := Nat.le_pred_of_lt <| lt_of_lt_of_le hi.2 <|
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hj_le) r
            rw [natPastSigma_def]; exact le_sSup ⟨i, hi_le, rfl⟩
          have hV_fut : Measurable[natFutureSigma Y (τ + (s + 1))] V := by
            refine (hg_block m hmk).mono (iSup₂_le fun i hi ↦ ?_) le_rfl
            rw [natFutureSigma_def]; exact le_sSup ⟨i, hτ_gap ▸ hi.1, rfl⟩
          have hcov := cov_complex_norm_le (P := P) (natPastSigma_le hY τ)
            (natFutureSigma_le hY (τ + (s + 1))) hU_past hV_fut hU_bdd (hg_bdd m)
          exact hcov.trans (mul_le_mul_of_nonneg_left
            (alphaMixing_natPastSigma_natFutureSigma_le Y P τ (s + 1)) (by norm_num))
      rw [hsplit]
      calc ‖(∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P) +
              ((∫ ω, U ω ∂P) - ∏ j ∈ Finset.range m, ∫ ω, g j ω ∂P) * ∫ ω, V ω ∂P‖
          ≤ ‖∫ ω, U ω * V ω ∂P - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P‖ +
              ‖((∫ ω, U ω ∂P) - ∏ j ∈ Finset.range m, ∫ ω, g j ω ∂P) * ∫ ω, V ω ∂P‖ :=
            norm_add_le _ _
        _ ≤ 16 * natProcessAlphaMixing Y P (s + 1) +
              16 * (m : ℝ) * natProcessAlphaMixing Y P (s + 1) := add_le_add h1_le h2_le
        _ = 16 * ((m + 1 : ℕ) : ℝ) * natProcessAlphaMixing Y P (s + 1) := by push_cast; ring
  have hrew1 : (fun ω ↦ ∏ j : Fin k, Complex.exp (I * (t : ℂ) * (η j ω : ℂ))) =
      fun ω ↦ ∏ j ∈ Finset.range k, g j ω := funext fun ω ↦ by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ g j ω) k]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [g, j.2]
  have hrew2 : (∏ j : Fin k, ∫ ω, Complex.exp (I * (t : ℂ) * (η j ω : ℂ)) ∂P) =
      ∏ j ∈ Finset.range k, ∫ ω, g j ω ∂P := by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ ∫ ω, g j ω ∂P) k]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [g, j.2]
  simpa only [hrew1, hrew2] using h_ind k le_rfl

/-- Integral Cauchy–Schwarz inequality for `L²` real-valued functions:
`∫ |f * g| ∂P ≤ √(∫ f² ∂P) * √(∫ g² ∂P)`. -/
lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω * g ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let A : ℝ := ∫ ω, f ω ^ 2 ∂P
  let B : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := hg.integrable_sq
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hfa : ∀ᵐ ω ∂P, f ω = 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hA0.symm).mono
        fun ω hω ↦ sq_eq_zero_iff.mp hω
    rw [integral_eq_zero_of_ae (hfa.mono fun ω hω ↦ by simp [hω]),
      Real.sqrt_eq_zero'.mpr (le_of_eq hA0.symm), zero_mul]
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hga : ∀ᵐ ω ∂P, g ω = 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2).mp hB0.symm).mono
          fun ω hω ↦ sq_eq_zero_iff.mp hω
      rw [integral_eq_zero_of_ae (hga.mono fun ω hω ↦ by simp [hω]),
        Real.sqrt_eq_zero'.mpr (le_of_eq hB0.symm), mul_zero]
    · have hpt : ∀ ω, (2 * Real.sqrt A * Real.sqrt B) * |f ω * g ω| ≤
          B * f ω ^ 2 + A * g ω ^ 2 := fun ω ↦ by
        have hsq := sq_nonneg (|f ω| * Real.sqrt B - |g ω| * Real.sqrt A)
        have h_ab : (2 * Real.sqrt A * Real.sqrt B) * |f ω * g ω| =
            2 * (|f ω| * Real.sqrt B) * (|g ω| * Real.sqrt A) := by
          rw [abs_mul]; ring
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hA, sq_abs, sq_abs] at hsq
        linarith
      have hfg_abs : Integrable (fun ω ↦ |f ω * g ω|) P := (hf.integrable_mul hg).abs
      have hB_f : Integrable (fun ω ↦ B * f ω ^ 2) P := hf2.const_mul B
      have hA_g : Integrable (fun ω ↦ A * g ω ^ 2) P := hg2.const_mul A
      have hsum_int : Integrable (fun ω ↦ B * f ω ^ 2 + A * g ω ^ 2) P := hB_f.add hA_g
      have hint := integral_mono (hfg_abs.const_mul (2 * Real.sqrt A * Real.sqrt B)) hsum_int hpt
      rw [integral_const_mul, integral_add hB_f hA_g, integral_const_mul,
        integral_const_mul] at hint
      have h_AB : B * A + A * B = (2 * Real.sqrt A * Real.sqrt B) *
          (Real.sqrt A * Real.sqrt B) := by
        calc B * A + A * B = 2 * ((Real.sqrt A) ^ 2 * (Real.sqrt B) ^ 2) := by
              rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
          _ = _ := by ring
      rw [h_AB] at hint
      exact le_of_mul_le_mul_left hint (by positivity)

/-- Lipschitz bound `‖exp (-a) - exp (-b)‖ ≤ |a - b|` in `ℂ` for `0 ≤ a, b`. -/
lemma norm_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Complex.exp (-((a : ℝ) : ℂ)) - Complex.exp (-((b : ℝ) : ℂ))‖ ≤ |a - b| := by
  have hcast : Complex.exp (-((a : ℝ) : ℂ)) - Complex.exp (-((b : ℝ) : ℂ)) =
      (((Real.exp (-a) - Real.exp (-b) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.ofReal_sub]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hbd : ∀ x ∈ Set.Ici (0 : ℝ), ‖deriv (fun y : ℝ ↦ Real.exp (-y)) x‖ ≤ 1 := fun x hx ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    rw [hd.deriv, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hx
  have hmv := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ by fun_prop) hbd hb ha
  simpa [Real.norm_eq_abs] using hmv

/-- Invariance of `liminf` and `limsup` of an eventually bounded sequence under `o(1)`
additive perturbations. -/
lemma liminf_limsup_add_tendsto_zero {f e : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, f n ∈ Set.Icc a b) (he : Tendsto e atTop (𝓝 0)) :
    liminf (fun n ↦ f n + e n) atTop = liminf f atTop ∧
      limsup (fun n ↦ f n + e n) atTop = limsup f atTop := by
  have he_mem : ∀ᶠ n : ℕ in atTop, e n ∈ Set.Icc (-1 : ℝ) 1 :=
    he.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have h1 := le_liminf_add_of_eventually_mem_Icc hf he_mem
  have h2 := liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc hf he_mem
  have h3 := limsup_add_le_of_eventually_mem_Icc hf he_mem
  have h4 := liminf_add_limsup_le_limsup_add_of_eventually_mem_Icc he_mem hf
  rw [show (fun n ↦ e n + f n) = fun n ↦ f n + e n from funext fun _ ↦ add_comm _ _] at h4
  simp only [he.liminf_eq, he.limsup_eq, add_zero, zero_add] at h1 h2 h3 h4
  exact ⟨le_antisymm h2 h1, le_antisymm h3 h4⟩

/-- Any sequence eventually taking values in `[a, b]` admits strictly increasing subsequences
converging to its `liminf` and `limsup`. -/
lemma exists_strictMono_subseq_attaining_liminf_limsup {f : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, f n ∈ Set.Icc a b) :
    (∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧ Tendsto (fun k ↦ f (φ₁ k)) atTop (𝓝 (liminf f atTop))) ∧
    (∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧ Tendsto (fun k ↦ f (φ₂ k)) atTop (𝓝 (limsup f atTop))) := by
  have hbdd_le := isBoundedUnder_le_of_eventually_mem_Icc hf
  have hbdd_ge := isBoundedUnder_ge_of_eventually_mem_Icc hf
  obtain ⟨u₁, hu₁_lim, hu₁_top⟩ :=
    exists_seq_tendsto_liminf hbdd_le.isCoboundedUnder_ge hbdd_ge
  obtain ⟨ψ₁, hψ₁_sm, hφ₁_sm⟩ := strictMono_subseq_of_tendsto_atTop hu₁_top
  obtain ⟨u₂, hu₂_lim, hu₂_top⟩ :=
    exists_seq_tendsto_limsup hbdd_ge.isCoboundedUnder_le hbdd_le
  obtain ⟨ψ₂, hψ₂_sm, hφ₂_sm⟩ := strictMono_subseq_of_tendsto_atTop hu₂_top
  exact ⟨⟨u₁ ∘ ψ₁, hφ₁_sm, hu₁_lim.comp hψ₁_sm.tendsto_atTop⟩,
    ⟨u₂ ∘ ψ₂, hφ₂_sm, hu₂_lim.comp hψ₂_sm.tendsto_atTop⟩⟩

end Helpers

/-! ### 2. Deconvolution Score Block Bounds and Block Parameter Selection -/

section BlockCLT

private lemma meas_pos_ae_of_withDensity_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {fY : ℝ → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    (j : ℕ) : ∀ᵐ ω ∂P, 0 < Y j ω := by
  have h0 : P {ω | Y j ω ≤ 0} = 0 := by
    change P (Y j ⁻¹' Set.Iic 0) = 0
    rw [← Measure.map_apply (hY_meas j) measurableSet_Iic, hY_law j,
      withDensity_apply _ measurableSet_Iic]
    have hres : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iic,
        show Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ by ext y; simp, measure_empty]
    exact setLIntegral_measure_zero _ _ hres
  filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω using not_le.mp hω

/-- Almost-everywhere representation of `realMellinDeconvEstimator` as the normalized average of
`deconvScore` summands when each observation has a positive density law on `(0, ∞)`. -/
lemma est_ae_eq_sum_deconvScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    realMellinDeconvEstimator K g b Y n x =ᵐ[P]
      fun ω ↦ ((n : ℝ) * x)⁻¹ * ∑ j ∈ Finset.range n, deconvScore K g b x (Y j ω) := by
  have hall_pos : ∀ᵐ ω ∂P, ∀ j < n, 0 < Y j ω := by
    rw [ae_all_iff]; intro j
    by_cases hj : j < n
    · exact (meas_pos_ae_of_withDensity_Ioi hY_meas hY_law j).mono fun _ h _ ↦ h
    · exact .of_forall fun _ h ↦ False.elim (hj h)
  have hint_pb : Integrable (fun p : ℝ ↦ kernelFourier K (p * b) / mellinOne g p) volume :=
    ((integrable_deconvIntegrand hA hB1 hb).comp_mul_right' hb.ne').congr
      (.of_forall fun p ↦ by simp only [deconvIntegrand_apply, mul_div_cancel_right₀ p hb.ne'])
  filter_upwards [hall_pos] with ω hω
  rw [realMellinDeconvEstimator_def,
    mellinDeconvEstimator_eq_sum_deconvKernel K g hb hint_pb Y n hx hω]
  have hnx_re : (((n : ℂ) * (x : ℂ))⁻¹).re = ((n : ℝ) * x)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hnx_im : (((n : ℂ) * (x : ℂ))⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [Complex.mul_re, hnx_re, hnx_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb_re : ((b : ℂ)⁻¹).re = b⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have hb_im : ((b : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv, Complex.ofReal_im]
  rw [Complex.mul_re, hb_re, hb_im, zero_mul, sub_zero, deconvScore_apply]

/-- Almost-everywhere measurability of the shifted and rescaled estimator
`ω ↦ a₀ n * (realMellinDeconvEstimator K g (b n) Y n x ω - d₀ n)`. -/
lemma aemeasurable_scaled_est {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) {x : ℝ} (hx : 0 < x) (a₀ d₀ : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦
      a₀ n * (realMellinDeconvEstimator K g (b n) Y n x ω - d₀ n)) P := by
  have hae := est_ae_eq_sum_deconvScore hA hB1 hY_meas hY_law (hb_pos n) hx n
  have hZ : ∀ j, Measurable (fun ω ↦ deconvScore K g (b n) x (Y j ω)) := fun j ↦
    (measurable_deconvScore hA hB1 (hb_pos n) x).comp (hY_meas j)
  have hm_sum : Measurable (fun ω ↦ ∑ j ∈ Finset.range n, deconvScore K g (b n) x (Y j ω)) :=
    Finset.measurable_sum _ fun j _ ↦ hZ j
  have hm_rhs : Measurable (fun ω ↦ a₀ n *
      (((n : ℝ) * x)⁻¹ * ∑ j ∈ Finset.range n, deconvScore K g (b n) x (Y j ω) - d₀ n)) :=
    measurable_const.mul ((measurable_const.mul hm_sum).sub measurable_const)
  exact hm_rhs.aemeasurable.congr (hae.mono fun ω hω ↦ by simp [hω])

/-- Pointwise finite-sum closure of `MemLp` on a `Finset`. -/
lemma memLp_finset_sum_apply {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Finset ι) {f : ι → Ω → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ A, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ A, f i ω) p P := by
  have hsum : (fun ω ↦ ∑ i ∈ A, f i ω) = ∑ i ∈ A, f i := by ext ω; simp
  rw [hsum]
  exact memLp_finsetSum' A hf

/-- The integral of a finite pointwise sum of centered `L²` random variables vanishes. -/
lemma integral_finset_sum_apply_eq_zero {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ A, MemLp (f i) 2 P)
    (h0 : ∀ i ∈ A, ∫ ω, f i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ A, f i ω) ∂P = 0 := by
  rw [integral_finsetSum A fun i hi ↦ (hf i hi).integrable one_le_two]
  exact Finset.sum_eq_zero fun i hi ↦ h0 i hi

private lemma finset_double_sum_cov_eq {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω]
    {P : Measure Ω} (A : Finset α) (f : α → Ω → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, cov[f i, f j; P]) =
      (∑ i ∈ A, cov[f i, f i; P]) +
        2 * ∑ i ∈ A, ∑ j ∈ A.filter (i < ·), cov[f i, f j; P] := by
  have hsplit : ∀ i ∈ A, (∑ j ∈ A, cov[f i, f j; P]) =
      cov[f i, f i; P] +
        ((∑ j ∈ A.filter (i < ·), cov[f i, f j; P]) +
          ∑ j ∈ A.filter (· < i), cov[f i, f j; P]) := fun i hi ↦ by
    have h1 : A = insert i (A.erase i) := (Finset.insert_erase hi).symm
    have h2 : A.erase i = A.filter (i < ·) ∪ A.filter (· < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hne, hj⟩ ↦ (ne_iff_lt_or_gt.mp hne.symm).imp (fun h ↦ ⟨hj, h⟩)
          (fun h ↦ ⟨hj, h⟩),
        fun h ↦ h.elim (fun ⟨hj, h⟩ ↦ ⟨h.ne', hj⟩) (fun ⟨hj, h⟩ ↦ ⟨h.ne, hj⟩)⟩
    have hdisj : Disjoint (A.filter (i < ·)) (A.filter (· < i)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2; exact (hj1.2.trans hj2.2).false
    conv_lhs => rw [h1, Finset.sum_insert (Finset.notMem_erase i A), h2, Finset.sum_union hdisj]
  have hsymm : (∑ i ∈ A, ∑ j ∈ A.filter (· < i), cov[f i, f j; P]) =
      ∑ j ∈ A, ∑ i ∈ A.filter (j < ·), cov[f j, f i; P] := by
    let S₁ := (A ×ˢ A).filter (fun p : α × α ↦ p.2 < p.1)
    let S₂ := (A ×ˢ A).filter (fun p : α × α ↦ p.1 < p.2)
    have hL : (∑ i ∈ A, ∑ j ∈ A.filter (· < i), cov[f i, f j; P]) =
        ∑ p ∈ S₁, cov[f p.1, f p.2; P] := by
      simp_rw [S₁, Finset.sum_filter, Finset.sum_product]
    have hR : (∑ j ∈ A, ∑ i ∈ A.filter (j < ·), cov[f j, f i; P]) =
        ∑ p ∈ S₂, cov[f p.2, f p.1; P] := by
      simp_rw [S₂, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp [covariance_comm]
    rw [hL, hR]
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    · intro p hp; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product] at hp ⊢; tauto
    · intro p hp; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product] at hp ⊢; tauto
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hsymm]; ring

/-- Second-moment bound for the sum of centered `L²` variables over any `Finset ℕ` in terms of
individual variance bounds `M_V` and one-sided covariance tail sums `η_cov`. -/
lemma integral_sq_finset_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {M_V η_cov : ℝ}
    (hV_mem : ∀ i, MemLp (V i) 2 P)
    (hV_mean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hV_var : ∀ i, Var[V i; P] ≤ M_V)
    (hcov_sum : ∀ j N : ℕ, ∑ d ∈ Finset.Ico 1 N, |cov[V j, V (j + d); P]| ≤ η_cov)
    (A : Finset ℕ) :
    ∫ ω, (∑ i ∈ A, V i ω) ^ 2 ∂P ≤ (A.card : ℝ) * (M_V + 2 * η_cov) := by
  have hsum_mem := memLp_finset_sum_apply A fun i _ ↦ hV_mem i
  have hsum_mean := integral_finset_sum_apply_eq_zero A (fun i _ ↦ hV_mem i) (fun i _ ↦ hV_mean i)
  rw [← variance_of_integral_eq_zero hsum_mem.aemeasurable hsum_mean,
    variance_fun_sum' fun i _ ↦ hV_mem i, finset_double_sum_cov_eq]
  let N : ℕ := A.sup id + 1
  have h_diag : (∑ i ∈ A, cov[V i, V i; P]) ≤ (A.card : ℝ) * M_V := by
    calc (∑ i ∈ A, cov[V i, V i; P]) ≤ ∑ _i ∈ A, M_V :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [covariance_self (hV_mem i).aemeasurable]; exact hV_var i
      _ = (A.card : ℝ) * M_V := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_off : (∑ i ∈ A, ∑ j ∈ A.filter (i < ·), cov[V i, V j; P]) ≤ (A.card : ℝ) * η_cov := by
    calc ∑ i ∈ A, ∑ j ∈ A.filter (i < ·), cov[V i, V j; P]
        ≤ ∑ _i ∈ A, η_cov := Finset.sum_le_sum fun i _ ↦ ?_
      _ = (A.card : ℝ) * η_cov := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsub : Finset.image (fun j ↦ j - i) (A.filter (i < ·)) ⊆ Finset.Ico 1 N := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      have hj_le : j ≤ A.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hj).1
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Ico]; omega
    have himg : (∑ d ∈ Finset.image (fun j ↦ j - i) (A.filter (i < ·)),
          |cov[V i, V (i + d); P]|) = ∑ j ∈ A.filter (i < ·), |cov[V i, V j; P]| := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Nat.add_sub_cancel' (le_of_lt (Finset.mem_filter.mp hj).2)]
      · intro j₁ hj₁ j₂ hj₂ h12
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        dsimp only at h12
        omega
    calc ∑ j ∈ A.filter (i < ·), cov[V i, V j; P]
        ≤ ∑ j ∈ A.filter (i < ·), |cov[V i, V j; P]| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ = ∑ d ∈ Finset.image (fun j ↦ j - i) (A.filter (i < ·)), |cov[V i, V (i + d); P]| :=
          himg.symm
      _ ≤ ∑ d ∈ Finset.Ico 1 N, |cov[V i, V (i + d); P]| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ ≤ η_cov := hcov_sum i N
  linarith

/-- Off-diagonal block-covariance bound: for ordered disjoint index blocks `B j ⊆ Finset.range n`,
the difference between the variance of the sum of blocks and the sum of block variances is at most
`2 * n * η_cov`. -/
lemma abs_sum_offdiag_block_cov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {η_cov : ℝ}
    (hV_mem : ∀ i, MemLp (V i) 2 P)
    (hV_mean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hcov_sum : ∀ j N : ℕ, ∑ d ∈ Finset.Ico 1 N, |cov[V j, V (j + d); P]| ≤ η_cov)
    {k n : ℕ} {B : Fin k → Finset ℕ}
    (hB_sub : ∀ j : Fin k, B j ⊆ Finset.range n)
    (hB_ord : ∀ j₁ j₂ : Fin k, j₁ < j₂ → ∀ a ∈ B j₁, ∀ b ∈ B j₂, a < b) :
    |∫ ω, (∑ j : Fin k, ∑ a ∈ B j, V a ω) ^ 2 ∂P -
        ∑ j : Fin k, ∫ ω, (∑ a ∈ B j, V a ω) ^ 2 ∂P| ≤ 2 * (n : ℝ) * η_cov := by
  let η : Fin k → Ω → ℝ := fun j ω ↦ ∑ a ∈ B j, V a ω
  have hη_mem : ∀ j : Fin k, MemLp (η j) 2 P := fun j ↦
    memLp_finset_sum_apply (B j) fun a _ ↦ hV_mem a
  have hη_mean : ∀ j : Fin k, ∫ ω, η j ω ∂P = 0 := fun j ↦
    integral_finset_sum_apply_eq_zero (B j) (fun a _ ↦ hV_mem a) (fun a _ ↦ hV_mean a)
  have hsum_mem := memLp_finset_sum_apply Finset.univ fun j _ ↦ hη_mem j
  have hsum_mean :=
    integral_finset_sum_apply_eq_zero Finset.univ (fun j _ ↦ hη_mem j) (fun j _ ↦ hη_mean j)
  have hvar_sum : ∫ ω, (∑ j : Fin k, η j ω) ^ 2 ∂P =
      ∑ j₁ : Fin k, ∑ j₂ : Fin k, cov[η j₁, η j₂; P] := by
    rw [← variance_of_integral_eq_zero hsum_mem.aemeasurable hsum_mean, variance_fun_sum]
    exact hη_mem
  have hvar_single : ∀ j : Fin k, ∫ ω, (η j ω) ^ 2 ∂P = cov[η j, η j; P] := fun j ↦ by
    rw [← variance_of_integral_eq_zero (hη_mem j).aemeasurable (hη_mean j),
      covariance_self (hη_mem j).aemeasurable]
  have hdiff_eq : ∫ ω, (∑ j : Fin k, η j ω) ^ 2 ∂P - ∑ j : Fin k, ∫ ω, (η j ω) ^ 2 ∂P =
      2 * ∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), cov[η j₁, η j₂; P] := by
    rw [hvar_sum, finset_double_sum_cov_eq]; simp_rw [hvar_single]; ring
  change |∫ ω, (∑ j : Fin k, η j ω) ^ 2 ∂P - ∑ j : Fin k, ∫ ω, (η j ω) ^ 2 ∂P| ≤
    2 * (n : ℝ) * η_cov
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hB_disj : Pairwise (fun j₁ j₂ : Fin k ↦ Disjoint (B j₁) (B j₂)) := fun j₁ j₂ hne ↦ by
    dsimp only
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hB_ord j₁ j₂ hlt x hx₁ x hx₂).false
    · exact (hB_ord j₂ j₁ hgt x hx₂ x hx₁).false
  have h_expand : |∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), cov[η j₁, η j₂; P]| ≤
      ∑ j₁ : Fin k, ∑ a ∈ B j₁, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), ∑ b ∈ B j₂,
        |cov[V a, V b; P]| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), |cov[η j₁, η j₂; P]|
        ≤ ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), ∑ a ∈ B j₁, ∑ b ∈ B j₂,
            |cov[V a, V b; P]| :=
          Finset.sum_le_sum fun j₂ _ ↦ by
            rw [show cov[η j₁, η j₂; P] = ∑ a ∈ B j₁, ∑ b ∈ B j₂, cov[V a, V b; P] from
              covariance_fun_sum_fun_sum' (fun a _ ↦ hV_mem a) (fun b _ ↦ hV_mem b)]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = _ := Finset.sum_comm
  have h_inner : ∀ (j₁ : Fin k) (a : ℕ), a ∈ B j₁ →
      (∑ j₂ ∈ Finset.univ.filter (j₁ < ·), ∑ b ∈ B j₂, |cov[V a, V b; P]|) ≤ η_cov := by
    intro j₁ a ha
    let S := (Finset.univ.filter (j₁ < ·)).biUnion B
    have hS_sub : Finset.image (fun b ↦ b - a) S ⊆ Finset.Ico 1 n := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨b, hb, rfl⟩
      rcases Finset.mem_biUnion.mp hb with ⟨j₂, hj₂, hb_mem⟩
      have hab := hB_ord j₁ j₂ (Finset.mem_filter.mp hj₂).2 a ha b hb_mem
      have hb_lt := Finset.mem_range.mp (hB_sub j₂ hb_mem)
      rw [Finset.mem_Ico]; omega
    have himg : (∑ d ∈ Finset.image (fun b ↦ b - a) S, |cov[V a, V (a + d); P]|) =
        ∑ b ∈ S, |cov[V a, V b; P]| := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        rcases Finset.mem_biUnion.mp hb with ⟨j₂, hj₂, hb'⟩
        have hab := hB_ord j₁ j₂ (Finset.mem_filter.mp hj₂).2 a ha b hb'
        rw [Nat.add_sub_cancel' (le_of_lt hab)]
      · intro b₁ hb₁ b₂ hb₂ h12
        rcases Finset.mem_biUnion.mp hb₁ with ⟨j₂, hj₂, hb₁'⟩
        rcases Finset.mem_biUnion.mp hb₂ with ⟨j₃, hj₃, hb₂'⟩
        have h1 := hB_ord j₁ j₂ (Finset.mem_filter.mp hj₂).2 a ha b₁ hb₁'
        have h2 := hB_ord j₁ j₃ (Finset.mem_filter.mp hj₃).2 a ha b₂ hb₂'
        dsimp only at h12
        omega
    rw [← Finset.sum_biUnion (fun u _ v _ huv ↦ hB_disj huv), ← himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ abs_nonneg _).trans
      (hcov_sum a n)
  have hη_nn : 0 ≤ η_cov := by
    have h0 := hcov_sum 0 1; rw [Finset.Ico_self, Finset.sum_empty] at h0; exact h0
  calc |∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), cov[η j₁, η j₂; P]|
      ≤ ∑ j₁ : Fin k, ∑ _a ∈ B j₁, η_cov := h_expand.trans (Finset.sum_le_sum fun j₁ _ ↦
        Finset.sum_le_sum fun a ha ↦ h_inner j₁ a ha)
    _ = ((Finset.univ.biUnion B).card : ℝ) * η_cov := by
        rw [← Finset.sum_biUnion (fun u _ v _ huv ↦ hB_disj huv), Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * η_cov := by
        refine mul_le_mul_of_nonneg_right ?_ hη_nn
        have hcard : (Finset.univ.biUnion B).card ≤ n :=
          (Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ ↦ hB_sub j)).trans
            (by rw [Finset.card_range])
        exact_mod_cast hcard

/-- Bernstein big-block/small-block/remainder partition of `∑ i ∈ Finset.range n, f i` when
`k * (r + s) ≤ n`. -/
lemma block_decomp_finset_sum (f : ℕ → ℝ) {k r s n : ℕ} (hk_le : k * (r + s) ≤ n) :
    (∑ i ∈ Finset.range n, f i) =
      (∑ j ∈ Finset.range k, ∑ i ∈ Finset.Ico (j * (r + s)) (j * (r + s) + r), f i) +
        (∑ i ∈ (Finset.range k).biUnion
          (fun j ↦ Finset.Ico (j * (r + s) + r) ((j + 1) * (r + s))), f i) +
        ∑ i ∈ Finset.Ico (k * (r + s)) n, f i := by
  have hle_blk : ∀ j : ℕ, j * (r + s) + r ≤ (j + 1) * (r + s) := fun j ↦ by
    rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (Nat.le_add_right r s) _
  have hdisj_sm : Pairwise (fun j₁ j₂ : ℕ ↦
      Disjoint (Finset.Ico (j₁ * (r + s) + r) ((j₁ + 1) * (r + s)))
        (Finset.Ico (j₂ * (r + s) + r) ((j₂ + 1) * (r + s)))) := fun j₁ j₂ hne ↦ by
    dsimp only
    rw [Finset.disjoint_left]; intro i hi₁ hi₂; simp only [Finset.mem_Ico] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * (r + s) ≤ j₂ * (r + s) := Nat.mul_le_mul_right (r + s) (by omega)
      omega
    · have : (j₂ + 1) * (r + s) ≤ j₁ * (r + s) := Nat.mul_le_mul_right (r + s) (by omega)
      omega
  have hIco_prefix : ∀ m : ℕ, (∑ i ∈ Finset.range (m * (r + s)), f i) =
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.Ico (j * (r + s)) (j * (r + s) + r), f i) +
        ∑ j ∈ Finset.range m,
          ∑ i ∈ Finset.Ico (j * (r + s) + r) ((j + 1) * (r + s)), f i := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (∑ i ∈ Finset.range (r + s), f (m * (r + s) + i)) =
          ∑ i ∈ Finset.Ico (m * (r + s)) ((m + 1) * (r + s)), f i := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hconsec := Finset.sum_Ico_consecutive f (Nat.le_add_right _ _) (hle_blk m)
      rw [h1, ← hconsec] at *
      rw [ih]; ring
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_le
  have hrange_split : (∑ i ∈ Finset.range n, f i) =
      (∑ i ∈ Finset.range (k * (r + s)), f i) + ∑ i ∈ Finset.Ico (k * (r + s)) n, f i := by
    conv_lhs => rw [hd, Finset.sum_range_add]
    congr 1; rw [Finset.sum_Ico_eq_sum_range, hd, Nat.add_sub_cancel_left]
  rw [hrange_split, hIco_prefix k, Finset.sum_biUnion (fun u _ v _ huv ↦ hdisj_sm huv)]

/-- Containment in `Finset.range n` and strict ordering across distinct big blocks
`Finset.Ico (j * (r + s)) (j * (r + s) + r)`. -/
lemma big_blocks_sub_ord {k r s n : ℕ} (hk_le : k * (r + s) ≤ n) :
    (∀ j : Fin k, Finset.Ico (j.1 * (r + s)) (j.1 * (r + s) + r) ⊆ Finset.range n) ∧
      (∀ j₁ j₂ : Fin k, j₁ < j₂ →
        ∀ a ∈ Finset.Ico (j₁.1 * (r + s)) (j₁.1 * (r + s) + r),
        ∀ b ∈ Finset.Ico (j₂.1 * (r + s)) (j₂.1 * (r + s) + r), a < b) := by
  have hle_blk : ∀ j : ℕ, j * (r + s) + r ≤ (j + 1) * (r + s) := fun j ↦ by
    rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (Nat.le_add_right r s) _
  refine ⟨fun j i hi ↦ ?_, fun j₁ j₂ hlt a ha b hb ↦ ?_⟩
  · simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
    have h1 := hle_blk j.1
    have h2 : (j.1 + 1) * (r + s) ≤ k * (r + s) := Nat.mul_le_mul_right (r + s) j.2
    omega
  · simp only [Finset.mem_Ico] at ha hb
    have h1 := hle_blk j₁.1
    have h2 : (j₁.1 + 1) * (r + s) ≤ j₂.1 * (r + s) := Nat.mul_le_mul_right (r + s) hlt
    omega

/-- Constructive choice of Bernstein big-block size `r n` and block count `k n` satisfying the
asymptotic negligibilities needed for small blocks, remainder, Lindeberg truncation, and
Volkonskii–Rozanov decoupling. -/
lemma exists_block_params {αY : ℕ → ℝ} {b : ℕ → ℝ} {κ : ℝ} {s : ℕ → ℕ}
    (hκ_half : 1 / 2 < κ) (hb_pos : ∀ n, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop)
    (hs_inf : Tendsto s atTop atTop)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0))
    (hαY_nn : ∀ k, 0 ≤ αY k) (hαY_anti : Antitone αY)
    (hY_mix_s : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * αY (s n)) atTop (𝓝 0)) :
    ∃ r k : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧ 1 ≤ r n ∧ 1 ≤ s n ∧ b n ≤ 1 ∧ k n * (r n + s n) ≤ n) ∧
      Tendsto (fun n : ℕ ↦ (r n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (s n : ℝ) / (r n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((k n : ℝ) * (s n : ℝ)) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((n - k n * (r n + s n) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (k n : ℝ) * αY (s n + 1)) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n ↦
    max (Real.sqrt ((n : ℝ) / b n) * αY (s n))
      ((s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) + ((n : ℝ) + 1)⁻¹
  have hε_ge_mix : ∀ n : ℕ, Real.sqrt ((n : ℝ) / b n) * αY (s n) ≤ ε n := fun n ↦ by
    have h1 : Real.sqrt ((n : ℝ) / b n) * αY (s n) ≤
        max (Real.sqrt ((n : ℝ) / b n) * αY (s n))
          ((s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) := le_max_left _ _
    have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp only [ε]; linarith
  have hε_ge_sn : ∀ n : ℕ, (s n : ℝ) / Real.sqrt ((n : ℝ) * b n) ≤ ε n := fun n ↦ by
    have h1 : (s n : ℝ) / Real.sqrt ((n : ℝ) * b n) ≤
        max (Real.sqrt ((n : ℝ) / b n) * αY (s n))
          ((s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) := le_max_right _ _
    have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp only [ε]; linarith
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by
    have h1 : 0 ≤ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n) := by positivity
    have h2 : 0 ≤ max (Real.sqrt ((n : ℝ) / b n) * αY (s n))
        ((s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) := h1.trans (le_max_right _ _)
    have h3 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp only [ε]; linarith
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (hY_mix_s.max hs_o).add
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop)
  let q : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (ε n)⁻¹)
  let r : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt ((n : ℝ) * b n) / (q n : ℝ))
  let k : ℕ → ℕ := fun n ↦ n / (r n + s n)
  have hq_top : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop atTop := by
    have hinv_top : Tendsto (fun n : ℕ ↦ (ε n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hε_tendsto (.of_forall hε_pos))
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)⁻¹) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv_top).congr
        fun n ↦ (Real.sqrt_eq_rpow _).symm
    have hsub := hsqrt_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    refine tendsto_atTop_mono' atTop ?_ hsub
    exact .of_forall fun n ↦ by linarith [(Nat.sub_one_lt_floor (Real.sqrt (ε n)⁻¹)).le]
  have hq_eps : Tendsto (fun n : ℕ ↦ (q n : ℝ) * ε n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp hε_tendsto)
      (.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hε_pos n).le) (.of_forall fun n ↦ ?_)
    calc (q n : ℝ) * ε n ≤ Real.sqrt (ε n)⁻¹ * ε n :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (hε_pos n).le
      _ = Real.sqrt (ε n) := by
          rw [Real.sqrt_inv]
          nth_rw 2 [← Real.mul_self_sqrt (hε_pos n).le]
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hε_pos n)).ne', one_mul]
  have hnb_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * b n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hnb_inf
    filter_upwards [hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)] with n hb1
    have h1 := Real.rpow_le_rpow_of_exponent_ge (hb_pos n) hb1 (by linarith : (1 : ℝ) ≤ 1 + 2 * κ)
    rw [Real.rpow_one] at h1; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
  have hb_n_zero : Tendsto (fun n : ℕ ↦ Real.sqrt (b n / (n : ℝ))) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp
      (hb_tendsto.div_atTop tendsto_natCast_atTop_atTop)
  have hq_sn : Tendsto (fun n : ℕ ↦ (q n : ℝ) * ((s n : ℝ) / Real.sqrt ((n : ℝ) * b n)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_eps
      (.of_forall fun _ ↦ by positivity)
      (.of_forall fun n ↦ mul_le_mul_of_nonneg_left (hε_ge_sn n) (Nat.cast_nonneg _))
  have hq_mix : Tendsto (fun n : ℕ ↦ (q n : ℝ) * (Real.sqrt ((n : ℝ) / b n) * αY (s n)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_eps
      (.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (hαY_nn (s n))))
      (.of_forall fun n ↦ mul_le_mul_of_nonneg_left (hε_ge_mix n) (Nat.cast_nonneg _))
  have hev_base : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ s n ∧ b n ≤ 1 ∧ 3 ≤ q n ∧
        (q n : ℝ) ≤ Real.sqrt ((n : ℝ) * b n) / (q n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hs_inf (eventually_ge_atTop 1),
      hb_tendsto.eventually (Iic_mem_nhds zero_lt_one), hq_top (eventually_ge_atTop 3),
      hnb_top (eventually_gt_atTop 0)] with n hn hs1 hb1 hq3 hnb_pos
    have hq3_nat : 3 ≤ q n := Nat.cast_le.mp (by exact_mod_cast hq3)
    have hq_pos : (0 : ℝ) < (q n : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * b n) := Real.sqrt_pos.mpr hnb_pos
    have h1_le_eps : (Real.sqrt ((n : ℝ) * b n))⁻¹ ≤ ε n := by
      have h1 : (Real.sqrt ((n : ℝ) * b n))⁻¹ ≤ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n) := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hs1) hsqrt_pos.le
      exact h1.trans (hε_ge_sn n)
    have hq_sq : (q n : ℝ) ^ 2 ≤ Real.sqrt ((n : ℝ) * b n) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
        (Real.sq_sqrt (by positivity)) |>.trans <| by
          rw [inv_le_iff_one_le_mul₀ (hε_pos n), ← inv_le_iff_one_le_mul₀' hsqrt_pos]
          exact h1_le_eps
    exact ⟨hn, hs1, hb1, hq3_nat, (le_div_iff₀ hq_pos).mpr (by simpa [sq] using hq_sq)⟩
  have hev_all : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ r n ∧ 1 ≤ s n ∧ b n ≤ 1 ∧ k n * (r n + s n) ≤ n :=
    hev_base.mono fun n ⟨hn, hs1, hb1, hq3, hqr⟩ ↦ by
      have hr2 : 2 ≤ r n := Nat.le_floor <| by
        have : (3 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hq3
        linarith
      exact ⟨hn, by omega, hs1, hb1, Nat.div_mul_le_self n (r n + s n)⟩
  have hr_ge_half : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ)⁻¹ * (Real.sqrt ((n : ℝ) * b n) / (q n : ℝ)) ≤ (r n : ℝ) :=
    hev_base.mono fun n ⟨_, _, _, hq3, hqr⟩ ↦ by
      have : (3 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hq3
      linarith [(Nat.sub_one_lt_floor (Real.sqrt ((n : ℝ) * b n) / (q n : ℝ))).le]
  have hr_sqrt : Tendsto (fun n : ℕ ↦ (r n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_top.inv_tendsto_atTop
      (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hev_base] with n ⟨hn, _⟩
    have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (hb_pos n))
    calc (r n : ℝ) / Real.sqrt ((n : ℝ) * b n)
        ≤ (Real.sqrt ((n : ℝ) * b n) / (q n : ℝ)) / Real.sqrt ((n : ℝ) * b n) :=
          div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hsqrt_pos.le
      _ = (q n : ℝ)⁻¹ := by field_simp [hsqrt_pos.ne']
  have hmul_sqrt_id : ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ,
      (a / Real.sqrt ((n : ℝ) * b n)) * Real.sqrt (b n / (n : ℝ)) = a / (n : ℝ) := fun n hn a ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn_pos := hb_pos n
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hbn_pos.le]
    have hsqb := (Real.sqrt_pos.mpr hbn_pos).ne'
    have hsqn := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_pos.ne', hsqb, hsqn]
    rw [Real.sq_sqrt hn_pos.le]
  have hr_n : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Tendsto.congr' (hev_base.mono fun n ⟨hn, _⟩ ↦ hmul_sqrt_id n hn (r n : ℝ))
      (by simpa using hr_sqrt.mul hb_n_zero)
  have hs_n : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Tendsto.congr' (hev_base.mono fun n ⟨hn, _⟩ ↦ hmul_sqrt_id n hn (s n : ℝ))
      (by simpa using hs_o.mul hb_n_zero)
  have hs_r : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (r n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hq_sn.const_mul 2) (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hev_base, hev_all, hr_ge_half] with n ⟨_, _, _, hq3, _⟩ ⟨hn, _⟩ hh
    have hq_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (hb_pos n))
    calc (s n : ℝ) / (r n : ℝ)
        ≤ (s n : ℝ) / ((2 : ℝ)⁻¹ * (Real.sqrt ((n : ℝ) * b n) / (q n : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hh
      _ = 2 * ((q n : ℝ) * ((s n : ℝ) / Real.sqrt ((n : ℝ) * b n))) := by
          field_simp [hq_pos.ne', hsqrt_pos.ne']
  have hks_n : Tendsto (fun n : ℕ ↦ ((k n : ℝ) * (s n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs_r
      (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hev_all] with n ⟨hn, hr1, _, _, hk⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr_pos : (0 : ℝ) < (r n : ℝ) := Nat.cast_pos.mpr hr1
    have hk_le : (k n : ℝ) * (r n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (k n) (Nat.le_add_right (r n) (s n))).trans hk
    calc ((k n : ℝ) * (s n : ℝ)) / (n : ℝ)
        = (((k n : ℝ) * (r n : ℝ)) / (n : ℝ)) * ((s n : ℝ) / (r n : ℝ)) := by
          field_simp [hn_pos.ne', hr_pos.ne']
      _ ≤ 1 * ((s n : ℝ) / (r n : ℝ)) := by gcongr; exact (div_le_one hn_pos).mpr hk_le
      _ = (s n : ℝ) / (r n : ℝ) := one_mul _
  have hrem_n :
      Tendsto (fun n : ℕ ↦ ((n - k n * (r n + s n) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hr_n.add hs_n) (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hev_all] with n ⟨hn, hr1, _, _, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmod_lt : n - k n * (r n + s n) < r n + s n := by
      have hdiv := Nat.div_add_mod n (r n + s n)
      rw [← show n % (r n + s n) = n - k n * (r n + s n) by
        dsimp only [k]; rw [mul_comm] at hdiv; omega]
      exact Nat.mod_lt n (by omega)
    calc ((n - k n * (r n + s n) : ℕ) : ℝ) / (n : ℝ)
        ≤ ((r n : ℝ) + (s n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hmod_lt.le) hn_pos.le
      _ = (r n : ℝ) / (n : ℝ) + (s n : ℝ) / (n : ℝ) := add_div _ _ _
  have hmix_k : Tendsto (fun n : ℕ ↦ (k n : ℝ) * αY (s n + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hq_mix.const_mul 2)
      (.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hαY_nn _)) ?_
    filter_upwards [hev_base, hev_all, hr_ge_half] with
        n ⟨_, _, _, hq3, _⟩ ⟨hn, hr1, _, _, hk⟩ hh
    have hq_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn_pos := hb_pos n
    have hr_pos : (0 : ℝ) < (r n : ℝ) := Nat.cast_pos.mpr hr1
    have hsqrt_nb := Real.sqrt_pos.mpr (mul_pos hn_pos hbn_pos)
    have hk_le : (k n : ℝ) ≤ (n : ℝ) / (r n : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      exact_mod_cast (Nat.mul_le_mul_left (k n) (Nat.le_add_right (r n) (s n))).trans hk
    have hn_r_le : (n : ℝ) / (r n : ℝ) ≤ 2 * (q n : ℝ) * Real.sqrt ((n : ℝ) / b n) := by
      calc (n : ℝ) / (r n : ℝ)
          ≤ (n : ℝ) / ((2 : ℝ)⁻¹ * (Real.sqrt ((n : ℝ) * b n) / (q n : ℝ))) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hh
        _ = 2 * (q n : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * b n)) := by
            field_simp [hq_pos.ne', hsqrt_nb.ne']
        _ = 2 * (q n : ℝ) * Real.sqrt ((n : ℝ) / b n) := by
            congr 1; rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
            have hsqb := (Real.sqrt_pos.mpr hbn_pos).ne'
            have hsqn := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hsqb, hsqn]
            rw [Real.sq_sqrt hn_pos.le]
    calc (k n : ℝ) * αY (s n + 1) ≤ (k n : ℝ) * αY (s n) :=
          mul_le_mul_of_nonneg_left (hαY_anti (Nat.le_succ (s n))) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) / (r n : ℝ) * αY (s n) := mul_le_mul_of_nonneg_right hk_le (hαY_nn _)
      _ ≤ (2 * (q n : ℝ) * Real.sqrt ((n : ℝ) / b n)) * αY (s n) :=
          mul_le_mul_of_nonneg_right hn_r_le (hαY_nn _)
      _ = 2 * ((q n : ℝ) * (Real.sqrt ((n : ℝ) / b n) * αY (s n))) := by ring
  exact ⟨r, k, hev_all, hr_sqrt, hr_n, hs_r, hks_n, hrem_n, hmix_k⟩

end BlockCLT

end Papers.arxiv_2403_13410
