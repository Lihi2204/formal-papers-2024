module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2405_11084.SelbergMellinKernel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import Papers.arxiv_2405_11084.SelbergContourBounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Selberg's Explicit Identity for the Logarithmic Derivative of Zeta

This module combines the rectangular Cauchy residue theorem on $[-1/2 - \sigma, 2] \times [-T', T']$
with the contour segment and zero-tail bounds from `SelbergContourBounds` to establish Selberg's
explicit identity for $(\zeta'/\zeta)(\sigma + i t)$ on $1/2 < \sigma \le 2$, $|t| \ge 10$ under
`RiemannHypothesis` (`arXiv:2405.11084v2`, Lemma 2.6).

## Main declarations

- `Papers.arxiv_2405_11084.selberg_explicit_identity`

## Source correspondence

- `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Lemma 2.6):
  - Selberg explicit identity supporting Lemma 2.6.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2405_11084

private lemma selberg_explicit_combine {C_m C_lh C_tail C_re2 x y : ℝ}
    (hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail) (hCre2 : 0 ≤ C_re2)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    {L K1s Zn Zt Ib It Ir Il Iinf P : ℂ} (hP : P ≠ 0)
    (hres : (Ib - It) + I * Ir - I * Il = P * I * (L + K1s - (Zn + Zt)))
    (hK1s : ‖K1s‖ ≤ 4 * y)
    (hzt : ‖Zt‖ ≤ C_tail * x)
    (hrt : ‖P⁻¹ * (Iinf - Ir)‖ ≤ 4 * C_re2 * x)
    (hleft : ‖P⁻¹ * Il‖ ≤ C_lh * x)
    (hhor : ‖P⁻¹ * I * (It - Ib)‖ ≤ C_lh * x) :
    ‖L + -(P⁻¹ * Iinf) - Zn‖ ≤
      (2 * max C_m C_lh + C_tail + 4 * C_re2 + 4) * (x + y) := by
  have h2piI : P * I ≠ 0 := mul_ne_zero hP Complex.I_ne_zero
  have hid : L + -(P⁻¹ * Iinf) - Zn =
      -P⁻¹ * (Iinf - Ir) - P⁻¹ * Il + P⁻¹ * I * (It - Ib) - K1s + Zt := by
    apply mul_left_cancel₀ h2piI
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination -hres - (It - Ib) * hI2 +
      (by field_simp [hP]; ring :
        P * I * (L + -(P⁻¹ * Iinf) - Zn) -
          (P * I * (-P⁻¹ * (Iinf - Ir) - P⁻¹ * Il + P⁻¹ * I * (It - Ib) - K1s + Zt)) -
          (P * I * (L + K1s - (Zn + Zt)) - ((Ib - It) + I * Ir - I * Il)) =
        -((It - Ib) * (I * I - (-1))))
  rw [hid]
  have htri : ‖-P⁻¹ * (Iinf - Ir) - P⁻¹ * Il + P⁻¹ * I * (It - Ib) - K1s + Zt‖ ≤
      ‖P⁻¹ * (Iinf - Ir)‖ + ‖P⁻¹ * Il‖ + ‖P⁻¹ * I * (It - Ib)‖ + ‖K1s‖ + ‖Zt‖ := by
    calc _ ≤ ‖-P⁻¹ * (Iinf - Ir) - P⁻¹ * Il + P⁻¹ * I * (It - Ib) - K1s‖ + ‖Zt‖ := norm_add_le _ _
      _ ≤ ‖-P⁻¹ * (Iinf - Ir) - P⁻¹ * Il + P⁻¹ * I * (It - Ib)‖ + ‖K1s‖ + ‖Zt‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖-P⁻¹ * (Iinf - Ir) - P⁻¹ * Il‖ + ‖P⁻¹ * I * (It - Ib)‖ + ‖K1s‖ + ‖Zt‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖-P⁻¹ * (Iinf - Ir)‖ + ‖P⁻¹ * Il‖ + ‖P⁻¹ * I * (It - Ib)‖ + ‖K1s‖ + ‖Zt‖ := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by rw [neg_mul, norm_neg]
  have hmax_nn : 0 ≤ max C_m C_lh := le_trans hCm (le_max_left C_m C_lh)
  have hClh_le : C_lh ≤ max C_m C_lh := le_max_right C_m C_lh
  nlinarith

/-- Selberg's explicit identity for `logDeriv riemannZeta (σ + t * I)` on `1 / 2 < σ ≤ 2` and
`10 ≤ |t|` under `RiemannHypothesis`. -/
lemma selberg_explicit_identity (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (σ t X : ℝ), 1 / 2 < σ → σ ≤ 2 → 10 ≤ |t| → 2 ≤ X →
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) +
          ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
            (Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) -
          (1 / (Real.log X : ℂ)) *
            ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                (((X : ℂ) ^ (ρ - ((σ : ℂ) + (t : ℂ) * I)) -
                  (X : ℂ) ^ (2 * (ρ - ((σ : ℂ) + (t : ℂ) * I)))) /
                  (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 2)‖ ≤
        C * (Real.log |t| / Real.log X + X / |t| ^ 2) := by
  obtain ⟨C_tw, hC_tw_pos, htw⟩ := exists_twin_good_height_and_logDeriv_bound
  obtain ⟨C_lh, _, hlh⟩ := selberg_left_and_hor_bounds (by positivity : 0 < max C_tw 1)
  obtain ⟨C_tail, _, htail_zeros⟩ := selberg_zero_tail_bound hRH
  set C_re2 : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ)
  have hC_re2_nn : 0 ≤ C_re2 := tsum_nonneg fun _ ↦ by positivity
  set C_m : ℝ := max C_tw 1
  refine ⟨2 * max C_m C_lh + C_tail + 4 * C_re2 + 4, by positivity,
    fun σ t X hσlo hσhi ht hX ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set S_near : Finset ℂ :=
    (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1)
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlogt_ge2 : 2 ≤ Real.log |t| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs1 : s ≠ 1 := fun h ↦ by
    have ht0 : t = 0 := by simpa [s] using congrArg Complex.im h
    rw [ht0, abs_zero] at ht; linarith
  have hζs : riemannZeta s ≠ 0 := by
    intro h0
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hre : σ = -2 * ((n : ℝ) + 1) := by simpa [s] using congrArg Complex.re hn
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have := hRH s h0 htriv hs1
    rw [hs_re] at this; linarith
  obtain ⟨_, hright_eq, hright_tail⟩ := selberg_right_vertical hX1 s (by linarith)
  let F : ℂ → ℂ := fun w ↦ -logDeriv riemannZeta (s + w) * selbergKernel X w
  set T_0 : ℝ := X ^ 4 + |t| + 20
  have hT0_pos : 0 < T_0 := by dsimp [T_0]; positivity
  obtain ⟨T', hT'_lo, hT'_hi, hT'_no0, hT'_hor⟩ := htw (-t) T_0 (by
    rw [abs_neg]; dsimp [T_0]; linarith [show 0 ≤ X ^ 4 by positivity])
  have hT'_pos : 0 < T' := by dsimp [T_0] at hT'_lo; linarith [abs_nonneg t]
  have hT'_no0' : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T' + t ∧ ρ.im ≠ -T' + t := by
    intro ρ hζ; simpa [sub_neg_eq_add] using hT'_no0 ρ hζ
  have hT'_hor' : ∀ u : ℝ, (-1 : ℝ) ≤ u → u ≤ 2 →
      ‖logDeriv riemannZeta ((u : ℂ) + (T' : ℂ) * I + (t : ℂ) * I)‖ ≤
        C_m * (Real.log (T_0 + |t| + 7)) ^ 2 ∧
      ‖logDeriv riemannZeta ((u : ℂ) - (T' : ℂ) * I + (t : ℂ) * I)‖ ≤
        C_m * (Real.log (T_0 + |t| + 7)) ^ 2 := by
    intro u hu1 hu2
    have h := hT'_hor u hu1 hu2
    simp only [abs_neg, ofReal_neg, neg_mul, sub_neg_eq_add] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  obtain ⟨hker_1s, hleft_bd, hhor_bd⟩ := hlh σ t X T_0 T' hσlo hσhi ht hX rfl hT'_lo hT'_hi hT'_hor'
  set a : ℝ := -1 / 2 - σ
  have ha_le : a ≤ -1 := by dsimp [a]; linarith
  have ha_ge : -5 / 2 ≤ a := by dsimp [a]; linarith
  set z_bl : ℂ := (a : ℂ) + ((-T' : ℝ) : ℂ) * I
  set w_tr : ℂ := (2 : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = a := by simp [z_bl]
  have hz_im : z_bl.im = -T' := by simp [z_bl]
  have hw_re : w_tr.re = 2 := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (a - 1) 3 ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro w hw
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  set Z_box : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (T' + |t| + 1)
  set S_all : Finset ℂ := insert 0 (insert (1 - s) (Z_box.image (fun ρ ↦ ρ - s)))
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro w hw
    obtain ⟨hwU, hwS⟩ := hw
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hwU
    have hw0 : w ≠ 0 := fun h ↦
      hwS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
    have hsw1 : s + w ≠ 1 := fun h ↦ hwS (Finset.mem_coe.mpr (by
      have : w = 1 - s := by linear_combination h
      rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζ_sw : riemannZeta (s + w) ≠ 0 := by
      intro h0; apply hwS
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨s + w, ?_, add_sub_cancel_left s w⟩)))
      rw [RiemannZeta.mem_zetaZerosInBox]
      have hre1 : (s + w).re ≤ 1 := by
        by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
      have hre0 : 0 ≤ (s + w).re := by
        have htriv : ¬ ∃ n : ℕ, s + w = -2 * (n + 1) := by
          rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp [s] at this
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          dsimp [a] at hwU; linarith [hwU.1.1]
        have := hRH (s + w) h0 htriv hsw1
        linarith
      have him_le : |(s + w).im| ≤ T' + |t| + 1 := by
        have h1 : (s + w).im = t + w.im := by simp [s]
        have hw_im : |w.im| ≤ T' + 1 := abs_le.mpr ⟨hwU.2.1.le, hwU.2.2.le⟩
        have htri : |(s + w).im| ≤ |t| + |w.im| := h1 ▸ abs_add_le t w.im
        linarith
      exact ⟨h0, hre0, hre1, him_le⟩
    have hld_an : AnalyticAt ℂ (logDeriv riemannZeta) (s + w) :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta (s + w) hsw1) hζ_sw
    have hcomp := analyticAt_logDeriv_shift (s := s) (w := w) hld_an
    have hker_an : AnalyticAt ℂ (selbergKernel X) w := by
      have hX_ne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
      have hnum : AnalyticAt ℂ (fun z : ℂ ↦ (X : ℂ) ^ z - (X : ℂ) ^ (2 * z)) w :=
        ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ)) (Or.inl hX_ne)).analyticAt w).sub
          ((Differentiable.const_cpow (differentiable_const (2 : ℂ) |>.mul differentiable_id)
            (Or.inl hX_ne)).analyticAt w)
      have hden : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 * (Real.log X : ℂ)) w :=
        (analyticAt_id.pow 2).mul analyticAt_const
      exact hnum.div hden (mul_ne_zero (pow_ne_zero 2 hw0)
        (ofReal_ne_zero.mpr hlogX_pos.ne'))
    exact (hcomp.differentiableAt.neg.mul hker_an.differentiableAt).differentiableWithinAt
  have hfront_off : ∀ w ∈ frontier (Complex.Rectangle z_bl w_tr), w ∉ (S_all : Set ℂ) := by
    intro w hw hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with rfl | rfl | ⟨ρ, hρZ, rfl⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        zero_re, zero_im] at hw
      dsimp [a] at hw; rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        sub_re, one_re, sub_im, one_im, hs_re, hs_im, zero_sub] at hw
      dsimp [a, T_0] at hw hT'_lo
      have hX4_nn : 0 ≤ X ^ 4 := by positivity
      rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · linarith [le_abs_self t]
      · linarith [neg_abs_le t]
      · linarith
      · linarith
    · obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
      have hρ_half : ρ.re = 1 / 2 := by
        have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
          rintro ⟨n, hρ_eq⟩; have := congrArg Complex.re hρ_eq; simp at this
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
        exact hRH ρ hζρ htriv hρ1
      have hno0 := hT'_no0' ρ hζρ
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        sub_re, sub_im, hρ_half, hs_re, hs_im] at hw
      dsimp [a] at hw
      rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno0.2 (by linarith)
      · exact hno0.1 (by linarith)
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (fun w _ _ ↦ meromorphicAt_selbergIntegrand hX1 s w)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun u _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle u))
    (by simp)
    (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun w hw ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hw), hfront_off w hw⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hz_im, hw_re, hw_im] at hrect_int
  rw [hrect_int] at hres
  set S_box : Finset ℂ := Z_box.filter (fun ρ ↦ |ρ.im - t| < T')
  have hsum_res : ∑ w ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 w *
        TauCeti.Contour.residue F w =
      logDeriv riemannZeta s + selbergKernel X (1 - s) -
        ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s) := by
    have h0_not : (0 : ℂ) ∉ insert (1 - s) (Z_box.image (fun ρ ↦ ρ - s)) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or]
      refine ⟨h1s_ne.symm, ?_⟩
      rintro ⟨ρ, hρZ, hρ0⟩
      obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
      have : ρ = s := by linear_combination hρ0
      exact hζs (this ▸ hζρ)
    have h1s_not : (1 - s) ∉ Z_box.image (fun ρ ↦ ρ - s) := by
      rw [Finset.mem_image]
      rintro ⟨ρ, hρZ, hρ1s⟩
      obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
      have hρ1 : ρ = 1 := by linear_combination hρ1s
      exact riemannZeta_ne_zero_of_one_le_re (by rw [hρ1, one_re]) hζρ
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1s_not]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.mem_Ioo, Set.mem_Ioo,
          zero_re, zero_im]
        exact ⟨⟨by dsimp [a]; linarith, by norm_num⟩, ⟨by linarith, hT'_pos⟩⟩)
    have hw1s : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (1 - s) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.mem_Ioo, Set.mem_Ioo]
        simp only [sub_re, one_re, sub_im, one_im, hs_re, hs_im, zero_sub]
        dsimp [a, T_0] at hT'_lo ⊢
        have hX4_nn : 0 ≤ X ^ 4 := by positivity
        exact ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith [le_abs_self t], by linarith [neg_abs_le t]⟩⟩)
    rw [hw0, hw1s, one_mul, one_mul, residue_selbergIntegrand_zero hX1 hs1 hζs,
      residue_selbergIntegrand_one_sub hX1 hs1,
      Finset.sum_image (fun ρ₁ _ ρ₂ _ h ↦ sub_left_injective h)]
    have hsum_z : ∑ ρ ∈ Z_box,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (ρ - s) *
          TauCeti.Contour.residue F (ρ - s) =
        ∑ ρ ∈ S_box, -(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun ρ : ℂ ↦ |ρ.im - t| < T') Z_box)]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hρZ, him_lt⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
        have hρ_half : ρ.re = 1 / 2 := by
          have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
            rintro ⟨n, hρ_eq⟩; have := congrArg Complex.re hρ_eq; simp at this
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
          have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
          exact hRH ρ hζρ htriv hρ1
        have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (ρ - s) = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.mem_Ioo, Set.mem_Ioo]
            simp only [sub_re, sub_im, hρ_half, hs_re, hs_im]
            dsimp [a]; exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩)
        have hρs : ρ ≠ s := fun h ↦ hζs (h ▸ hζρ)
        have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
        rw [hwρ, one_mul, residue_selbergIntegrand_zero_point hX1 hρs hρ1]
      · intro ρ hρZ hnot
        obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
        have him_ge : T' ≤ |ρ.im - t| := by
          by_contra hlt; push Not at hlt; exact hnot (Finset.mem_filter.mpr ⟨hρZ, hlt⟩)
        have hnotRect : ρ - s ∉ Complex.Rectangle z_bl w_tr := by
          intro hmem
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          simp only [sub_re, sub_im, hs_re, hs_im] at hmem
          have hno0 := hT'_no0' ρ hζρ
          have habs : |ρ.im - t| ≤ T' := abs_le.mpr hmem.2
          have hEq : |ρ.im - t| = T' := le_antisymm habs him_ge
          rcases abs_cases (ρ.im - t) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · exact hno0.1 (by linarith)
          · exact hno0.2 (by linarith)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
    rw [hsum_z]
    have hneg_sum : ∑ ρ ∈ S_box, -(RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s) =
        -(∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg_sum]; ring
  rw [hsum_res] at hres
  have htail_r : (2 * Real.pi)⁻¹ *
      ‖(∫ v : ℝ, F ((2 : ℂ) + (v : ℂ) * I)) -
        ∫ v : ℝ in (-T')..T', F ((2 : ℂ) + (v : ℂ) * I)‖ ≤
      4 * C_re2 * (Real.log |t| / Real.log X) := by
    have h1 := hright_tail hT'_pos
    have hX4 : X ^ 2 + X ^ 4 ≤ 2 * T_0 := by
      have : X ^ 2 ≤ X ^ 4 := by
        calc X ^ 2 = X ^ 2 * 1 := (mul_one _).symm
          _ ≤ X ^ 2 * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg X)
          _ = X ^ 4 := by ring
      dsimp [T_0]; linarith [abs_nonneg t]
    have h1_le_logt : 1 ≤ Real.log |t| := by linarith
    calc _ ≤ (C_re2 * ((X ^ 2 + X ^ 4) / Real.log X)) / (Real.pi * T') := h1
      _ ≤ (C_re2 * ((2 * T_0) / Real.log X)) / (2 * T_0) := by
          have : 2 ≤ Real.pi := Real.two_le_pi
          gcongr
      _ = C_re2 * (1 / Real.log X) := by field_simp [hT0_pos.ne', hlogX_pos.ne']
      _ ≤ 4 * C_re2 * (Real.log |t| / Real.log X) := by
          have : 1 / Real.log X ≤ Real.log |t| / Real.log X := by gcongr
          nlinarith [show 0 ≤ C_re2 * (1 / Real.log X) by positivity]
  have hsub_sn : S_near ⊆ S_box := by
    intro ρ hρ
    obtain ⟨hρZ, hlt1⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hζρ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρZ
    have hT1 : |t| + 1 ≤ T' + |t| + 1 := by
      dsimp [T_0] at hT'_lo; linarith [show 0 ≤ X ^ 4 by positivity]
    have hT2 : (1 : ℝ) ≤ T' := by
      dsimp [T_0] at hT'_lo; linarith [show 0 ≤ X ^ 4 by positivity, abs_nonneg t]
    exact Finset.mem_filter.mpr ⟨RiemannZeta.mem_zetaZerosInBox.mpr
      ⟨hζρ, hlo, hhi, by linarith⟩, by linarith⟩
  have hsplit_box : ∑ ρ ∈ S_box,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s) =
      (∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)) +
      (∑ ρ ∈ S_box \ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)) := by
    rw [← Finset.sum_sdiff hsub_sn, add_comm]
  have hnear_eq : (1 / (Real.log X : ℂ)) * ∑ ρ ∈ S_near,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        (((X : ℂ) ^ (ρ - s) - (X : ℂ) ^ (2 * (ρ - s))) / (ρ - s) ^ 2) =
      ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [selbergKernel_def]; field_simp [ofReal_ne_zero.mpr hlogX_pos.ne']
  rw [← neg_eq_iff_eq_neg.mpr hright_eq, hnear_eq]
  rw [hsplit_box] at hres
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hres ⊢
  set L : ℂ := logDeriv riemannZeta s
  set K1s : ℂ := selbergKernel X (1 - s)
  set Zn : ℂ := ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)
  set Zt : ℂ := ∑ ρ ∈ S_box \ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s)
  set Ib : ℂ := ∫ x in a..2, F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set It : ℂ := ∫ x in a..2, F ((x : ℂ) + (T' : ℂ) * I)
  set Ir : ℂ := ∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)
  set Il : ℂ := ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)
  set Iinf : ℂ := ∫ v : ℝ, F ((2 : ℂ) + (v : ℂ) * I)
  set P : ℂ := 2 * (Real.pi : ℂ)
  have hP_ne : P ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hzt : ‖Zt‖ ≤ C_tail * (Real.log |t| / Real.log X) := by
    simpa only [Zt, s, S_box, S_near, Z_box] using htail_zeros σ t X T' hσlo hσhi ht hX
      (by dsimp [T_0] at hT'_lo; linarith [show 0 ≤ X ^ 4 by positivity, abs_nonneg t])
  have hrt_norm : ‖P⁻¹ * (Iinf - Ir)‖ ≤ 4 * C_re2 * (Real.log |t| / Real.log X) := by
    dsimp [P]; rw [norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact htail_r
  have hleft_norm : ‖P⁻¹ * Il‖ ≤ C_lh * (Real.log |t| / Real.log X) := by
    simpa only [P, Il, a, F, Complex.ofReal_mul, Complex.ofReal_ofNat] using hleft_bd
  have hhor_norm : ‖P⁻¹ * I * (It - Ib)‖ ≤ C_lh * (Real.log |t| / Real.log X) := by
    simpa only [P, It, Ib, a, F, Complex.ofReal_mul, Complex.ofReal_ofNat] using hhor_bd
  have hres' : (Ib - It) + I * Ir - I * Il = P * I * (L + K1s - (Zn + Zt)) := hres
  exact selberg_explicit_combine (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hP_ne hres' hker_1s hzt hrt_norm hleft_norm hhor_norm

end Papers.arxiv_2405_11084
