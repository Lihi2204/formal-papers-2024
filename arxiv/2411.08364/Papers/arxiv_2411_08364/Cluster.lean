module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
import PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.Strip
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Monotonicity of Strip vs. Horizontal-Strip $a$-Value Counts

This module proves that the $\varepsilon$-strip $a$-value counting function
$N_{a,\varepsilon}(T, U)$ is bounded above by the total horizontal-strip count $N_a(T, U)$
in the upper half-plane ($T > 0$), used as the monotonicity input to Theorem 1.4
of Roy and You (`arXiv:2411.08364`) in `Papers.arxiv_2411_08364.ClusterBounds`.

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.aValueStripCount_le_aValueCount_of_finite`,
  `GeneralDirichletSeries.aValueStripCount_le_aValueCount_of_zero_bound`,
  `GeneralDirichletSeries.aValueStripCount_le_aValueCount`: monotonicity
  $N_{a,\varepsilon}(T, U) \le N_a(T, U)$ in the upper half-plane ($T > 0$).

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 1 (`main.tex:208-215`) and Section 5 (`main.tex:711-718, 756`):
  `GeneralDirichletSeries.aValueStripCount_le_aValueCount`

## Formalization Notes

None in this module; the Theorem 1.4 cluster proof erratum (`main.tex:738, 756-757`) is documented
in `Papers.arxiv_2411_08364.ClusterBounds` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace GeneralDirichletSeries

/-! ### 1. Monotonicity of Strip vs. Horizontal-Strip $a$-Value Counts -/

/-- Monotonicity $N_{a,\varepsilon}(T, U) \le N_a(T, U)$ whenever the zero support in the
horizontal strip $T < \mathrm{Im}(s) < T + U$ is finite. -/
theorem aValueStripCount_le_aValueCount_of_finite (d : GeneralDirichletSeries)
    (N : ℕ) (a : ℂ) (ε T U : ℝ)
    (hfin : ({s : ℂ | T < s.im ∧ s.im < T + U} ∩
      Function.support (fun s ↦
        (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite) :
    d.aValueStripCount N a ε T U ≤ d.aValueCount N a T U := by
  rw [d.aValueStripCount_def, d.aValueCount_def]
  exact TauCeti.zeroCount_mono (fun _ hs ↦ ⟨hs.2.1, hs.2.2⟩) hfin

private theorem eq_zero_of_divisor_toNat_ne_zero (d : GeneralDirichletSeries) (N : ℕ) (a : ℂ)
    {s : ℂ} (hs : 0 < s.im)
    (hne : (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat ≠ 0) :
    d.h N a s = 0 := by
  by_contra hnz
  have ha : AnalyticAt ℂ (d.h N a) s := d.analyticOnNhd_h_upperHalfPlane N a s hs
  have hm : MeromorphicOn (d.h N a) {w : ℂ | 0 < w.im} :=
    (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
  rw [hm.divisor_eq_analyticOrderNatAt ha hs, Int.toNat_natCast] at hne
  have h0 : analyticOrderNatAt (d.h N a) s = 0 := by
    rw [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hnz, ENat.toNat_zero]
  exact hne h0

/-- Monotonicity $N_{a,\varepsilon}(T, U) \le N_a(T, U)$ for $T > 0$ whenever all $a$-values with
$\mathrm{Im}(s) \ge T$ lie in a bounded vertical strip $|\mathrm{Re}(s)| < r$. -/
theorem aValueStripCount_le_aValueCount_of_zero_bound (d : GeneralDirichletSeries)
    {N : ℕ} {a : ℂ} {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hstrip : ∀ s : ℂ, T ≤ s.im → d.h N a s = 0 → |s.re| < r)
    (ε U : ℝ) :
    d.aValueStripCount N a ε T U ≤ d.aValueCount N a T U := by
  rcases le_or_gt U 0 with hU | hU
  · refine d.aValueStripCount_le_aValueCount_of_finite N a ε T U ?_
    have hemp : {s : ℂ | T < s.im ∧ s.im < T + U} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1; linarith
    rw [hemp, Set.empty_inter]
    exact Set.finite_empty
  · let K : Set ℂ :=
      Complex.Rectangle (((-r : ℝ) : ℂ) + (T : ℂ) * I) ((r : ℂ) + ((T + U : ℝ) : ℂ) * I)
    have hK : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
    have hKU : K ⊆ {w : ℂ | 0 < w.im} := by
      intro s hs
      have him := hs.2
      rw [show (((-r : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
        show ((r : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
        uIcc_of_le (by linarith : T ≤ T + U)] at him
      exact lt_of_lt_of_le hT him.1
    have hfinK :
        (K ∩ Function.support (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im})).Finite :=
      MeromorphicOn.divisor_finite_inter_support_of_isCompact hK hKU Subset.rfl
    refine d.aValueStripCount_le_aValueCount_of_finite N a ε T U (hfinK.subset ?_)
    intro s ⟨hsS, hsg⟩
    have hsim_pos : 0 < s.im := lt_trans hT hsS.1
    have hz : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a hsim_pos hsg
    have hre : |s.re| < r := hstrip s hsS.1.le hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [show (((-r : ℝ) : ℂ) + (T : ℂ) * I).re = -r by simp,
        show ((r : ℂ) + ((T + U : ℝ) : ℂ) * I).re = r by simp,
        uIcc_of_le (by linarith : -r ≤ r)]
      exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
    · rw [show (((-r : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
        show ((r : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
        uIcc_of_le (by linarith : T ≤ T + U)]
      exact ⟨hsS.1.le, hsS.2.le⟩
    · intro hdiv0
      apply hsg
      simp [hdiv0]

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

private lemma sinh_le_sinh_of_le {x y : ℝ} (hxy : x ≤ y) : Real.sinh x ≤ Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have h2 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_abs_im_le_norm_sin (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [hz]
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  have hsq : Real.sinh |z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hsin, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hcosh : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq z.im]
    have htrig : Real.sin z.re ^ 2 + Real.cos z.re ^ 2 = 1 := Real.sin_sq_add_cos_sq z.re
    have hsinh_abs : Real.sinh |z.im| ^ 2 = Real.sinh z.im ^ 2 := by
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]
    nlinarith [sq_nonneg (Real.sin z.re)]
  have hsinh_nn : 0 ≤ Real.sinh |z.im| := by
    rcases eq_or_lt_of_le (abs_nonneg z.im) with h0 | hpos
    · rw [← h0, Real.sinh_zero]
    · exact (sinh_pos_of_pos hpos).le
  nlinarith [norm_nonneg (Complex.sin z)]

private lemma log_norm_Gamma_ge_of_re_ge_one {w : ℂ} (hw_re : 1 ≤ w.re) {Y : ℝ}
    (hw_im : |w.im| ≤ Y) :
    (w.re - 1 / 2) * Real.log w.re - w.re - (Y * (Real.pi / 2) + 2) ≤
      Real.log ‖Complex.Gamma w‖ := by
  have hw_pos : 0 < w.re := lt_of_lt_of_le zero_lt_one hw_re
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_pos.ne' (by simp [h0])
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    have h1 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le
    linarith
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := w) (δ := Real.pi / 2)
    (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]) harg hw_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hnorm_ge_re : w.re ≤ ‖w‖ := by
    calc w.re ≤ |w.re| := le_abs_self w.re
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hnorm_ge_one : 1 ≤ ‖w‖ := hw_re.trans hnorm_ge_re
  have hdiv_le : 2 / ‖w‖ ≤ 2 := div_le_self zero_le_two hnorm_ge_one
  have hlog_ge : (w.re - 1 / 2) * Real.log w.re ≤ (w.re - 1 / 2) * Real.log ‖w‖ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hw_pos hnorm_ge_re) (by linarith)
  have him_arg : w.im * w.arg ≤ Y * (Real.pi / 2) := by
    calc w.im * w.arg ≤ |w.im * w.arg| := le_abs_self _
      _ = |w.im| * |w.arg| := abs_mul _ _
      _ ≤ Y * (Real.pi / 2) := mul_le_mul hw_im (by linarith) (abs_nonneg _)
          ((abs_nonneg w.im).trans hw_im)
  have h2pi : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact div_nonneg (Real.log_nonneg this) zero_le_two
  linarith [(abs_le.mp hst).1]

private lemma exists_norm_G_le_exp_neg_of_im_mem_Icc (d : GeneralDirichletSeries)
    {T Y : ℝ} (hT : 0 < T) (_hTY : T ≤ Y) (M : ℝ) :
    ∃ σ₁ : ℝ, 1 ≤ σ₁ ∧ ∀ s : ℂ, σ₁ ≤ s.re → T ≤ |s.im| → |s.im| ≤ Y →
      ‖d.G s‖ ≤ Real.exp (-M * s.re) := by
  have : Nonempty (Fin d.k) := ⟨⟨0, d.k_pos⟩⟩
  let shiftB : Fin d.k → ℝ := fun i ↦ 2 * (d.α i * |d.δ| + |d.β i| + 4) / d.α i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ shiftB Finset.univ_nonempty
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_min_image Finset.univ d.α Finset.univ_nonempty
  have hα_min : 0 < d.α i₁ := d.α_pos i₁
  let C_const : ℝ := |d.δ| * |Real.log d.lamFactor| +
    ∑ i : Fin d.k, (Real.log Real.pi - Real.log (Real.sinh (Real.pi * d.α i * T)) +
      2 * (d.α i * Y * (Real.pi / 2) + 2) + |1 - d.α i * d.δ - d.β i| + |d.β i|)
  let slopeTarget : ℝ :=
    (|M| + 2 * |Real.log d.lamFactor| + 2 * d.A + |C_const| + 1) / d.A
  let σ₁ : ℝ := max 1 (max (shiftB i₀) ((2 / d.α i₁) * Real.exp slopeTarget))
  refine ⟨σ₁, le_max_left _ _, fun s hsre hsim_lo hsim_hi ↦ ?_⟩
  have hsre_ge1 : 1 ≤ s.re := (le_max_left _ _).trans hsre
  have hsre_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one hsre_ge1
  have hsim_ne : s.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsim_lo; linarith
  have hG_pos : 0 < ‖d.G s‖ := norm_pos_iff.mpr (d.G_ne_zero_of_im_ne_zero hsim_ne)
  have hterm : ∀ i : Fin d.k,
      Real.log ‖Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ))‖ -
        Real.log ‖Complex.Gamma ((d.α i : ℂ) * s + (d.β i : ℂ))‖ ≤
        (Real.log Real.pi - Real.log (Real.sinh (Real.pi * d.α i * T)) +
          2 * (d.α i * Y * (Real.pi / 2) + 2) + |1 - d.α i * d.δ - d.β i| + |d.β i|) +
          (2 * d.α i - d.α i * slopeTarget) * s.re := by
    intro i
    set z : ℂ := (d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ)
    set u : ℂ := (d.α i : ℂ) * s + (d.β i : ℂ)
    have hαi : 0 < d.α i := d.α_pos i
    have hshift_i : shiftB i ≤ s.re :=
      (hi₀ i (Finset.mem_univ i)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hsre))
    have hαs_ge : d.α i * |d.δ| + |d.β i| + 4 ≤ d.α i * s.re / 2 := by
      have h1 := (div_le_iff₀ hαi).mp hshift_i
      linarith
    have hw1_re : (1 - z).re = d.α i * s.re + (1 - d.α i * d.δ - d.β i) := by
      simp [z]; ring
    have hw2_re : u.re = d.α i * s.re + d.β i := by simp [u]
    have hw1_im : |(1 - z).im| ≤ d.α i * Y := by
      have : (1 - z).im = d.α i * s.im := by simp [z]
      rw [this, abs_mul, abs_of_pos hαi]
      exact mul_le_mul_of_nonneg_left hsim_hi hαi.le
    have hw2_im : |u.im| ≤ d.α i * Y := by
      have : u.im = d.α i * s.im := by simp [u]
      rw [this, abs_mul, abs_of_pos hαi]
      exact mul_le_mul_of_nonneg_left hsim_hi hαi.le
    have hδ_pos : d.α i * d.δ ≤ d.α i * |d.δ| :=
      mul_le_mul_of_nonneg_left (le_abs_self d.δ) hαi.le
    have hβ_pos : d.β i ≤ |d.β i| := le_abs_self _
    have hβ_neg : -d.β i ≤ |d.β i| := neg_le_abs _
    have hx1_half : d.α i * s.re / 2 ≤ (1 - z).re := by
      rw [hw1_re]; linarith [hδ_pos, hβ_pos]
    have hx2_half : d.α i * s.re / 2 ≤ u.re := by
      rw [hw2_re]; linarith [hβ_neg, mul_nonneg hαi.le (abs_nonneg d.δ)]
    have hhalf_ge1 : 1 ≤ d.α i * s.re / 2 := by
      linarith [hαs_ge, mul_nonneg hαi.le (abs_nonneg d.δ), abs_nonneg (d.β i)]
    have hx1_ge1 : 1 ≤ (1 - z).re := hhalf_ge1.trans hx1_half
    have hx2_ge1 : 1 ≤ u.re := hhalf_ge1.trans hx2_half
    have hlog1 := log_norm_Gamma_ge_of_re_ge_one hx1_ge1 hw1_im
    have hlog2 := log_norm_Gamma_ge_of_re_ge_one hx2_ge1 hw2_im
    have hα_ge_min : d.α i₁ ≤ d.α i := hi₁ i (Finset.mem_univ i)
    have hhalf_pos : 0 < d.α i * s.re / 2 := by positivity
    have hhalf_ge_exp : Real.exp slopeTarget ≤ d.α i * s.re / 2 := by
      have h1 : (2 / d.α i₁) * Real.exp slopeTarget ≤ s.re :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hsre)
      have h2 : Real.exp slopeTarget ≤ (d.α i₁ * s.re) / 2 := by
        have h3 := mul_le_mul_of_nonneg_left h1 hα_min.le
        have heq : d.α i₁ * ((2 / d.α i₁) * Real.exp slopeTarget) = 2 * Real.exp slopeTarget := by
          field_simp [hα_min.ne']
        linarith
      have h3 : (d.α i₁ * s.re) / 2 ≤ (d.α i * s.re) / 2 := by gcongr
      exact h2.trans h3
    have hlog_half : slopeTarget ≤ Real.log (d.α i * s.re / 2) := by
      rw [← Real.log_exp slopeTarget]
      exact Real.log_le_log (Real.exp_pos _) hhalf_ge_exp
    have hlog_x1 : slopeTarget ≤ Real.log (1 - z).re :=
      hlog_half.trans (Real.log_le_log hhalf_pos hx1_half)
    have hlog_x2 : slopeTarget ≤ Real.log u.re :=
      hlog_half.trans (Real.log_le_log hhalf_pos hx2_half)
    have hsum_log :
        ((1 - z).re - 1 / 2) * Real.log (1 - z).re + (u.re - 1 / 2) * Real.log u.re ≥
          (d.α i * slopeTarget) * s.re := by
      have h1 : ((1 - z).re - 1 / 2) * slopeTarget ≤ ((1 - z).re - 1 / 2) * Real.log (1 - z).re :=
        mul_le_mul_of_nonneg_left hlog_x1 (by linarith)
      have h2 : (u.re - 1 / 2) * slopeTarget ≤ (u.re - 1 / 2) * Real.log u.re :=
        mul_le_mul_of_nonneg_left hlog_x2 (by linarith)
      have h3 : d.α i * s.re ≤ ((1 - z).re - 1 / 2) + (u.re - 1 / 2) := by
        rw [hw1_re, hw2_re]
        linarith [mul_le_mul_of_nonneg_left (le_abs_self d.δ) hαi.le, abs_nonneg (d.β i)]
      have hsl_nn : 0 ≤ slopeTarget := by
        dsimp [slopeTarget]
        positivity [d.A_pos]
      calc (d.α i * slopeTarget) * s.re = (d.α i * s.re) * slopeTarget := by ring
        _ ≤ (((1 - z).re - 1 / 2) + (u.re - 1 / 2)) * slopeTarget :=
            mul_le_mul_of_nonneg_right h3 hsl_nn
        _ = ((1 - z).re - 1 / 2) * slopeTarget + (u.re - 1 / 2) * slopeTarget := by ring
        _ ≤ ((1 - z).re - 1 / 2) * Real.log (1 - z).re + (u.re - 1 / 2) * Real.log u.re :=
            add_le_add h1 h2
    have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hsin_ge : Real.sinh (Real.pi * d.α i * T) ≤ ‖Complex.sin (Real.pi * z)‖ := by
      have him_eq : |(Real.pi * z).im| = Real.pi * d.α i * |s.im| := by
        have : (Real.pi * z).im = -Real.pi * d.α i * s.im := by simp [z]; ring
        rw [this, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos hαi]
      have hle : Real.pi * d.α i * T ≤ |(Real.pi * z).im| := by
        rw [him_eq]; gcongr
      exact (sinh_le_sinh_of_le hle).trans (sinh_abs_im_le_norm_sin (Real.pi * z))
    have hsinh_pos : 0 < Real.sinh (Real.pi * d.α i * T) :=
      sinh_pos_of_pos (by positivity [Real.pi_pos])
    have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 :=
      norm_pos_iff.mp (hsinh_pos.trans_le hsin_ge)
    have hG1_ne : Complex.Gamma (1 - z) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrefl
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hsin_ne hrefl.symm
    have hGz_eq : Complex.Gamma z =
        Real.pi / (Complex.sin (Real.pi * z) * Complex.Gamma (1 - z)) := by
      rw [← div_div, ← hrefl, mul_div_cancel_right₀ _ hG1_ne]
    have hnorm_Gz : ‖Complex.Gamma z‖ ≤
        Real.pi / (Real.sinh (Real.pi * d.α i * T) * ‖Complex.Gamma (1 - z)‖) := by
      rw [hGz_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_mul]
      exact div_le_div_of_nonneg_left Real.pi_pos.le
        (mul_pos hsinh_pos (norm_pos_iff.mpr hG1_ne))
        (mul_le_mul_of_nonneg_right hsin_ge (norm_nonneg _))
    have hGz_ne : Complex.Gamma z ≠ 0 := by
      rw [hGz_eq]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (mul_ne_zero hsin_ne hG1_ne)
    have hlog_Gz : Real.log ‖Complex.Gamma z‖ ≤
        Real.log Real.pi - Real.log (Real.sinh (Real.pi * d.α i * T)) -
          Real.log ‖Complex.Gamma (1 - z)‖ := by
      have h1 := Real.log_le_log (norm_pos_iff.mpr hGz_ne) hnorm_Gz
      rw [Real.log_div Real.pi_pos.ne' (mul_pos hsinh_pos (norm_pos_iff.mpr hG1_ne)).ne',
        Real.log_mul hsinh_pos.ne' (norm_pos_iff.mpr hG1_ne).ne'] at h1
      linarith
    have hx_sum : (1 - z).re + u.re ≤
        2 * d.α i * s.re + |1 - d.α i * d.δ - d.β i| + |d.β i| := by
      rw [hw1_re, hw2_re]
      linarith [le_abs_self (1 - d.α i * d.δ - d.β i), le_abs_self (d.β i)]
    linarith [hlog_Gz, hlog1, hlog2, hsum_log, hx_sum]
  have hlog_G : Real.log ‖d.G s‖ = (2 * s.re - d.δ) * Real.log d.lamFactor +
      ∑ i : Fin d.k, (Real.log ‖Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ))‖ -
        Real.log ‖Complex.Gamma ((d.α i : ℂ) * s + (d.β i : ℂ))‖) := by
    have h1_ne : ∀ i : Fin d.k,
        Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ)) ≠ 0 := fun i ↦ by
      have harg : (d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ) =
          ((d.α i * (d.δ - s.re) + d.β i : ℝ) : ℂ) + ((-d.α i * s.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [harg]
      exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero (neg_ne_zero.mpr (d.α_pos i).ne') hsim_ne)
    have h2_ne : ∀ i : Fin d.k, Complex.Gamma ((d.α i : ℂ) * s + (d.β i : ℂ)) ≠ 0 := fun i ↦ by
      have harg : (d.α i : ℂ) * s + (d.β i : ℂ) =
          ((d.α i * s.re + d.β i : ℝ) : ℂ) + ((d.α i * s.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [harg]
      exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero (d.α_pos i).ne' hsim_ne)
    have hp1 : 0 < ∏ i : Fin d.k,
        ‖Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ))‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (h1_ne i)
    have hp2 : 0 < ∏ i : Fin d.k, ‖Complex.Gamma ((d.α i : ℂ) * s + (d.β i : ℂ))‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (h2_ne i)
    rw [d.G_def, norm_mul, norm_div, d.Ω_def, d.Ω_def, norm_prod, norm_prod,
      Complex.norm_cpow_eq_rpow_re_of_pos d.lamFactor_pos,
      Real.log_mul (Real.rpow_pos_of_pos d.lamFactor_pos _).ne' (div_pos hp1 hp2).ne',
      Real.log_rpow d.lamFactor_pos, Real.log_div hp1.ne' hp2.ne',
      Real.log_prod fun i _ ↦ norm_ne_zero_iff.mpr (h1_ne i),
      Real.log_prod fun i _ ↦ norm_ne_zero_iff.mpr (h2_ne i),
      ← Finset.sum_sub_distrib]
    congr 2; simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_rhs : ∑ i : Fin d.k, (2 * d.α i - d.α i * slopeTarget) =
      2 * d.A - d.A * slopeTarget := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← d.A_def]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_rhs] at hsum
  have hlam_bd : (2 * s.re - d.δ) * Real.log d.lamFactor ≤
      |d.δ| * |Real.log d.lamFactor| + 2 * |Real.log d.lamFactor| * s.re := by
    have h1 : (2 * s.re - d.δ) * Real.log d.lamFactor =
        2 * s.re * Real.log d.lamFactor + (-d.δ) * Real.log d.lamFactor := by ring
    have h2 : 2 * s.re * Real.log d.lamFactor ≤ 2 * |Real.log d.lamFactor| * s.re := by
      calc 2 * s.re * Real.log d.lamFactor ≤ 2 * s.re * |Real.log d.lamFactor| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ = 2 * |Real.log d.lamFactor| * s.re := by ring
    have h3 : (-d.δ) * Real.log d.lamFactor ≤ |d.δ| * |Real.log d.lamFactor| := by
      calc (-d.δ) * Real.log d.lamFactor ≤ |(-d.δ) * Real.log d.lamFactor| := le_abs_self _
        _ = |d.δ| * |Real.log d.lamFactor| := by rw [abs_mul, abs_neg]
    linarith
  have hsl_cancel : d.A * slopeTarget =
      |M| + 2 * |Real.log d.lamFactor| + 2 * d.A + |C_const| + 1 := by
    dsimp [slopeTarget]
    field_simp [d.A_pos.ne']
  have hlog_le : Real.log ‖d.G s‖ ≤ -M * s.re := by
    have h1 : C_const ≤ |C_const| * s.re := by
      calc C_const ≤ |C_const| := le_abs_self _
        _ = |C_const| * 1 := (mul_one _).symm
        _ ≤ |C_const| * s.re := mul_le_mul_of_nonneg_left hsre_ge1 (abs_nonneg _)
    have h2 : -(|M| * s.re) ≤ -M * s.re := by
      have := mul_le_mul_of_nonneg_right (le_abs_self M) hsre_pos.le
      linarith
    have hcoeff : 2 * |Real.log d.lamFactor| + (2 * d.A - d.A * slopeTarget) =
        -(|M| + |C_const| + 1) := by linarith [hsl_cancel]
    have hmul_eq : 2 * |Real.log d.lamFactor| * s.re + (2 * d.A - d.A * slopeTarget) * s.re =
        -(|M| * s.re + |C_const| * s.re + s.re) := by
      calc 2 * |Real.log d.lamFactor| * s.re + (2 * d.A - d.A * slopeTarget) * s.re
          = (2 * |Real.log d.lamFactor| + (2 * d.A - d.A * slopeTarget)) * s.re := by ring
        _ = -(|M| + |C_const| + 1) * s.re := by rw [hcoeff]
        _ = -(|M| * s.re + |C_const| * s.re + s.re) := by ring
    rw [hlog_G]
    dsimp [C_const] at h1
    linarith [hlam_bd, hsum, hmul_eq, h1, h2]
  calc ‖d.G s‖ = Real.exp (Real.log ‖d.G s‖) := (Real.exp_log hG_pos).symm
    _ ≤ Real.exp (-M * s.re) := Real.exp_le_exp.mpr hlog_le

private lemma exists_right_zero_free_one_of_im_mem_Icc (d : GeneralDirichletSeries)
    (ha1 : d.a 1 ≠ 0) (b : ℂ) {T Y : ℝ} (hT : 0 < T) (hTY : T ≤ Y) :
    ∃ σ₁ : ℝ, 1 ≤ σ₁ ∧ ∀ s : ℂ, σ₁ ≤ s.re → T ≤ |s.im| → |s.im| ≤ Y →
      d.a 1 + d.G s * b ≠ 0 := by
  let δ₀ : ℝ := ‖d.a 1‖
  have hδ₀ : 0 < δ₀ := norm_pos_iff.mpr ha1
  let B : ℝ := ‖b‖ + 1
  obtain ⟨σ₀, hσ₀, hG⟩ := d.exists_norm_G_le_exp_neg_of_im_mem_Icc hT hTY 1
  refine ⟨max σ₀ (|Real.log (δ₀ / (2 * B))| + 1), le_trans hσ₀ (le_max_left _ _),
    fun s hsre hsim_lo hsim_hi hz ↦ ?_⟩
  have h1 : σ₀ ≤ s.re := (le_max_left _ _).trans hsre
  have h2 : |Real.log (δ₀ / (2 * B))| + 1 ≤ s.re := (le_max_right _ _).trans hsre
  have hexp_lt : Real.exp (-s.re) < δ₀ / (2 * B) := by
    have hlt : -s.re < Real.log (δ₀ / (2 * B)) := by
      have : -|Real.log (δ₀ / (2 * B))| ≤ Real.log (δ₀ / (2 * B)) := neg_abs_le _
      linarith
    calc Real.exp (-s.re) < Real.exp (Real.log (δ₀ / (2 * B))) := Real.exp_lt_exp.mpr hlt
      _ = δ₀ / (2 * B) := Real.exp_log (by positivity)
  have hGb_lt : ‖d.G s * b‖ < δ₀ / 2 := by
    have hG_bd : ‖d.G s‖ ≤ Real.exp (-s.re) := by simpa using hG s h1 hsim_lo hsim_hi
    calc ‖d.G s * b‖ = ‖d.G s‖ * ‖b‖ := norm_mul _ _
      _ ≤ Real.exp (-s.re) * B := mul_le_mul hG_bd (by dsimp [B]; linarith) (norm_nonneg b)
          (Real.exp_pos _).le
      _ < (δ₀ / (2 * B)) * B := mul_lt_mul_of_pos_right hexp_lt (by positivity)
      _ = δ₀ / 2 := by field_simp [show B ≠ 0 by positivity]
  have htri : δ₀ ≤ ‖d.G s * b‖ := by
    have h := norm_add_le (d.a 1 + d.G s * b) (-(d.G s * b))
    rw [add_neg_cancel_right, hz, norm_zero, zero_add, norm_neg] at h
    exact h
  linarith

private lemma exists_right_zero_free_two_of_im_mem_Icc (d : GeneralDirichletSeries)
    {N : ℕ} (hN : 2 ≤ N) (a : ℂ) {T Y : ℝ} (hT : 0 < T) (hTY : T ≤ Y) :
    ∃ σ_R : ℝ, 1 ≤ σ_R ∧ ∀ s : ℂ, σ_R ≤ s.re → T ≤ |s.im| → |s.im| ≤ Y →
      d.h N a s ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C_F, μ, ν, hC_F, _, _, hF⟩ := d.exists_norm_F_rpow_bound
  by_cases ha : a = d.a 1
  · set δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let M : ℝ := μ * Real.log (N : ℝ) + Real.log (d.lam 2) + 1
    obtain ⟨σ_G, hσ_G, hG⟩ := d.exists_norm_G_le_exp_neg_of_im_mem_Icc hT hTY M
    let B : ℝ := C_F * (N : ℝ) ^ ν
    have hB : 0 < B := by positivity
    let σ_R : ℝ := max (max 1 σ_G)
      (max σ_F (max ((Real.log (C₂ / (δ₂ / 4)) + 1) / Real.log (d.lam 3 / d.lam 2))
        (|Real.log (δ₂ / (4 * B))| + 1)))
    refine ⟨σ_R, le_trans (le_max_left 1 σ_G) (le_max_left _ _),
      fun s hsre hsim_lo hsim_hi hz ↦ ?_⟩
    have hs_ge1 : 1 ≤ s.re :=
      (le_trans (le_max_left 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σG : σ_G ≤ s.re :=
      (le_trans (le_max_right 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σF : σ_F ≤ s.re := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsre
    have hs_F2 : (Real.log (C₂ / (δ₂ / 4)) + 1) / Real.log (d.lam 3 / d.lam 2) ≤ s.re :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hs_G2 : |Real.log (δ₂ / (4 * B))| + 1 ≤ s.re :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hterm1 : ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ < δ₂ / 4 := by
      have h1 := hF₂ N hN s hs_σF
      have hlogr : 0 < Real.log (d.lam 3 / d.lam 2) := Real.log_pos hratio
      have h2 : Real.log (C₂ / (δ₂ / 4)) + 1 ≤ s.re * Real.log (d.lam 3 / d.lam 2) :=
        (div_le_iff₀ hlogr).mp hs_F2
      have h3 : Real.log (d.lam 3 / d.lam 2) * (-s.re) < Real.log ((δ₂ / 4) / C₂) := by
        rw [show Real.log ((δ₂ / 4) / C₂) = -Real.log (C₂ / (δ₂ / 4)) by
          rw [← Real.log_inv, inv_div] ]
        linarith
      have h4 : (d.lam 3 / d.lam 2) ^ (-s.re) < (δ₂ / 4) / C₂ := by
        rw [Real.rpow_def_of_pos (zero_lt_one.trans hratio),
          ← Real.exp_log (div_pos (by positivity) hC₂)]
        exact Real.exp_lt_exp.mpr h3
      have h5 : C₂ * (d.lam 3 / d.lam 2) ^ (-s.re) < δ₂ / 4 := by
        calc C₂ * (d.lam 3 / d.lam 2) ^ (-s.re) < C₂ * ((δ₂ / 4) / C₂) :=
              mul_lt_mul_of_pos_left h4 hC₂
          _ = δ₂ / 4 := mul_div_cancel₀ _ hC₂.ne'
      exact h1.trans_lt h5
    have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖ < δ₂ / 4 := by
      have hG_bd := hG s hs_σG hsim_lo hsim_hi
      have hF_bd := (hF N hN1 s).2
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hs_ge1)] at hF_bd
      have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN1
      have hN_pow : (N : ℝ) ^ (μ * s.re + ν) =
          (N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re) := by
        rw [add_comm, Real.rpow_add hN_pos]
        congr 1
        rw [Real.rpow_def_of_pos hN_pos]
        ring_nf
      have hlam_pow : ‖(d.lam 2 : ℂ) ^ s‖ = Real.exp (Real.log (d.lam 2) * s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s, Real.rpow_def_of_pos hlam2_pos]
      have hexp_prod : Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re) *
          Real.exp (Real.log (d.lam 2) * s.re) = Real.exp (-s.re) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp [M]; ring
      have hexp_lt : Real.exp (-s.re) < δ₂ / (4 * B) := by
        have hlt : -s.re < Real.log (δ₂ / (4 * B)) := by
          have : -|Real.log (δ₂ / (4 * B))| ≤ Real.log (δ₂ / (4 * B)) := neg_abs_le _
          linarith
        calc Real.exp (-s.re) < Real.exp (Real.log (δ₂ / (4 * B))) := Real.exp_lt_exp.mpr hlt
          _ = δ₂ / (4 * B) := Real.exp_log (by positivity)
      rw [norm_mul, norm_mul, hlam_pow]
      calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖ * Real.exp (Real.log (d.lam 2) * s.re)
          ≤ Real.exp (-M * s.re) *
              (C_F * ((N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re))) *
              Real.exp (Real.log (d.lam 2) * s.re) := by
            rw [← hN_pow]; gcongr
        _ = B * (Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re) *
              Real.exp (Real.log (d.lam 2) * s.re)) := by dsimp [B]; ring
        _ = B * Real.exp (-s.re) := by rw [hexp_prod]
        _ < B * (δ₂ / (4 * B)) := mul_lt_mul_of_pos_left hexp_lt hB
        _ = δ₂ / 4 := by field_simp [hB.ne']
    have heq : d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2 =
        ((d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2) +
          d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s := by
      rw [d.h_def, d.zetaApprox_def, ha]; ring
    have hlt : ‖d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2‖ < δ₂ / 2 := by
      rw [heq]
      calc ‖((d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2) +
            d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖
          ≤ ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ +
            ‖d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖ := norm_add_le _ _
        _ < δ₂ / 4 + δ₂ / 4 := add_lt_add hterm1 hterm2
        _ = δ₂ / 2 := by ring
    rw [hz, zero_mul, zero_sub, norm_neg] at hlt
    linarith
  · set δ₁ : ℝ := ‖d.a 1 - a‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let M : ℝ := μ * Real.log (N : ℝ) + 1
    obtain ⟨σ_G, hσ_G, hG⟩ := d.exists_norm_G_le_exp_neg_of_im_mem_Icc hT hTY M
    let B : ℝ := C_F * (N : ℝ) ^ ν
    have hB : 0 < B := by positivity
    let σ_R : ℝ := max (max 1 σ_G)
      (max σ_F (max ((Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2))
        (|Real.log (δ₁ / (4 * B))| + 1)))
    refine ⟨σ_R, le_trans (le_max_left 1 σ_G) (le_max_left _ _),
      fun s hsre hsim_lo hsim_hi hz ↦ ?_⟩
    have hs_ge1 : 1 ≤ s.re :=
      (le_trans (le_max_left 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σG : σ_G ≤ s.re :=
      (le_trans (le_max_right 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σF : σ_F ≤ s.re := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsre
    have hs_F1 : (Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2) ≤ s.re :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hs_G2 : |Real.log (δ₁ / (4 * B))| + 1 ≤ s.re :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hterm1 : ‖d.F N s - d.a 1‖ < δ₁ / 4 := by
      have h1 := hF₁ N hN1 s hs_σF
      have hlogr : 0 < Real.log (d.lam 2) := d.log_lam_two_pos
      have h2 : Real.log (C₁ / (δ₁ / 4)) + 1 ≤ s.re * Real.log (d.lam 2) :=
        (div_le_iff₀ hlogr).mp hs_F1
      have h3 : Real.log (d.lam 2) * (-s.re) < Real.log ((δ₁ / 4) / C₁) := by
        rw [show Real.log ((δ₁ / 4) / C₁) = -Real.log (C₁ / (δ₁ / 4)) by
          rw [← Real.log_inv, inv_div] ]
        linarith
      have h4 : (d.lam 2) ^ (-s.re) < (δ₁ / 4) / C₁ := by
        rw [Real.rpow_def_of_pos (d.lam_pos (by norm_num)),
          ← Real.exp_log (div_pos (by positivity) hC₁)]
        exact Real.exp_lt_exp.mpr h3
      have h5 : C₁ * (d.lam 2) ^ (-s.re) < δ₁ / 4 := by
        calc C₁ * (d.lam 2) ^ (-s.re) < C₁ * ((δ₁ / 4) / C₁) :=
              mul_lt_mul_of_pos_left h4 hC₁
          _ = δ₁ / 4 := mul_div_cancel₀ _ hC₁.ne'
      exact h1.trans_lt h5
    have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s)‖ < δ₁ / 4 := by
      have hG_bd := hG s hs_σG hsim_lo hsim_hi
      have hF_bd := (hF N hN1 s).2
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hs_ge1)] at hF_bd
      have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN1
      have hN_pow : (N : ℝ) ^ (μ * s.re + ν) =
          (N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re) := by
        rw [add_comm, Real.rpow_add hN_pos]
        congr 1
        rw [Real.rpow_def_of_pos hN_pos]
        ring_nf
      have hexp_prod : Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re) =
          Real.exp (-s.re) := by
        rw [← Real.exp_add]; congr 1; dsimp [M]; ring
      have hexp_lt : Real.exp (-s.re) < δ₁ / (4 * B) := by
        have hlt : -s.re < Real.log (δ₁ / (4 * B)) := by
          have : -|Real.log (δ₁ / (4 * B))| ≤ Real.log (δ₁ / (4 * B)) := neg_abs_le _
          linarith
        calc Real.exp (-s.re) < Real.exp (Real.log (δ₁ / (4 * B))) := Real.exp_lt_exp.mpr hlt
          _ = δ₁ / (4 * B) := Real.exp_log (by positivity)
      rw [norm_mul]
      calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖
          ≤ Real.exp (-M * s.re) *
              (C_F * ((N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re))) := by
            rw [← hN_pow]; gcongr
        _ = B * (Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re)) := by
            dsimp [B]; ring
        _ = B * Real.exp (-s.re) := by rw [hexp_prod]
        _ < B * (δ₁ / (4 * B)) := mul_lt_mul_of_pos_left hexp_lt hB
        _ = δ₁ / 4 := by field_simp [hB.ne']
    have heq : d.h N a s - (d.a 1 - a) = (d.F N s - d.a 1) + d.G s * d.F N ((d.δ : ℂ) - s) := by
      rw [d.h_def, d.zetaApprox_def]; ring
    have hlt : ‖d.h N a s - (d.a 1 - a)‖ < δ₁ / 2 := by
      rw [heq]
      calc ‖(d.F N s - d.a 1) + d.G s * d.F N ((d.δ : ℂ) - s)‖
          ≤ ‖d.F N s - d.a 1‖ + ‖d.G s * d.F N ((d.δ : ℂ) - s)‖ := norm_add_le _ _
        _ < δ₁ / 4 + δ₁ / 4 := add_lt_add hterm1 hterm2
        _ = δ₁ / 2 := by ring
    rw [hz, zero_sub, norm_neg] at hlt
    linarith

private lemma finite_strip_support_of_im_pos (d : GeneralDirichletSeries)
    (N : ℕ) (a : ℂ) {T : ℝ} (hT : 0 < T) (U : ℝ) :
    ({s : ℂ | T < s.im ∧ s.im < T + U} ∩
      Function.support (fun s ↦
        (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite := by
  rcases le_or_gt U 0 with hU | hU
  · have hemp : {s : ℂ | T < s.im ∧ s.im < T + U} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1; linarith
    rw [hemp, Set.empty_inter]
    exact Set.finite_empty
  have hfrom_zero_free : ∀ {R : ℝ}, 0 < R →
      (∀ s : ℂ, T ≤ s.im → s.im ≤ T + U → R ≤ |s.re| → d.h N a s ≠ 0) →
      ({s : ℂ | T < s.im ∧ s.im < T + U} ∩
        Function.support (fun s ↦
          (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite := by
    intro R hR hzf
    let K : Set ℂ :=
      Complex.Rectangle (((-R : ℝ) : ℂ) + (T : ℂ) * I) ((R : ℂ) + ((T + U : ℝ) : ℂ) * I)
    have hK : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
    have hKU : K ⊆ {w : ℂ | 0 < w.im} := by
      intro s hs
      have him := hs.2
      rw [show (((-R : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
        show ((R : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
        uIcc_of_le (by linarith : T ≤ T + U)] at him
      exact lt_of_lt_of_le hT him.1
    have hfinK :
        (K ∩ Function.support (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im})).Finite :=
      MeromorphicOn.divisor_finite_inter_support_of_isCompact hK hKU Subset.rfl
    refine hfinK.subset fun s ⟨hsS, hsg⟩ ↦ ?_
    have hz : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a (lt_trans hT hsS.1) hsg
    have hre : |s.re| < R := by
      by_contra hnot
      exact hzf s hsS.1.le hsS.2.le (not_lt.mp hnot) hz
    refine ⟨⟨?_, ?_⟩, fun hdiv0 ↦ hsg (by simp [hdiv0])⟩
    · rw [show (((-R : ℝ) : ℂ) + (T : ℂ) * I).re = -R by simp,
        show ((R : ℂ) + ((T + U : ℝ) : ℂ) * I).re = R by simp,
        uIcc_of_le (by linarith : -R ≤ R)]
      exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
    · rw [show (((-R : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
        show ((R : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
        uIcc_of_le (by linarith : T ≤ T + U)]
      exact ⟨hsS.1.le, hsS.2.le⟩
  have hfrom_const : (∀ s : ℂ, 0 < s.im → d.h N a s = 0) →
      ({s : ℂ | T < s.im ∧ s.im < T + U} ∩
        Function.support (fun s ↦
          (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite := by
    intro hzero
    have hemp : ({s : ℂ | T < s.im ∧ s.im < T + U} ∩
        Function.support (fun s ↦
          (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat)) = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, ne_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hsS hsg
      have hs_uhp : s ∈ {w : ℂ | 0 < w.im} := lt_trans hT hsS.1
      have ha_an : AnalyticAt ℂ (d.h N a) s := d.analyticOnNhd_h_upperHalfPlane N a s hs_uhp
      have hm : MeromorphicOn (d.h N a) {w : ℂ | 0 < w.im} :=
        (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
      rw [hm.divisor_eq_analyticOrderNatAt ha_an hs_uhp, Int.toNat_natCast] at hsg
      have hev : d.h N a =ᶠ[𝓝 s] 0 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hs_uhp]
          with w hw
        exact hzero w hw
      have htop : analyticOrderAt (d.h N a) s = ⊤ :=
        (analyticOrderAt_congr hev).trans analyticOrderAt_zero
      apply hsg
      rw [analyticOrderNatAt, htop, ENat.toNat_top]
    rw [hemp]
    exact Set.finite_empty
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · have hN_eq : N = 0 := by omega
    subst hN_eq
    have hh0 : ∀ s : ℂ, d.h 0 a s = -a := fun s ↦ by
      simp [d.h_def, d.zetaApprox_def, d.F_def]
    by_cases ha0 : a = 0
    · exact hfrom_const fun s _ ↦ by rw [hh0, ha0, neg_zero]
    · exact hfrom_zero_free zero_lt_one fun s _ _ _ ↦ by rw [hh0]; exact neg_ne_zero.mpr ha0
  · have hF1 : ∀ s : ℂ, d.F 1 s = d.a 1 := fun s ↦ by
      simp [d.F_def, d.lam_one]
    have hh1 : ∀ s : ℂ, d.h 1 a s = d.a 1 + d.G s * d.a 1 - a := fun s ↦ by
      rw [d.h_def, d.zetaApprox_def, hF1, hF1]
    by_cases ha1 : d.a 1 = 0
    · by_cases ha0 : a = 0
      · exact hfrom_const fun s _ ↦ by rw [hh1, ha1, ha0]; ring
      · exact hfrom_zero_free zero_lt_one fun s _ _ _ ↦ by
          rw [hh1, ha1]; simpa using neg_ne_zero.mpr ha0
    · by_cases ha : a = d.a 1
      · refine hfrom_zero_free zero_lt_one fun s hTs _ _ ↦ ?_
        rw [hh1, ha]
        have hG_ne := d.G_ne_zero_of_im_ne_zero (lt_of_lt_of_le hT hTs).ne'
        simpa [sub_add_cancel] using mul_ne_zero hG_ne ha1
      · obtain ⟨σ_R, hσ_R, hR⟩ :=
          (d.shift a).exists_right_zero_free_one_of_im_mem_Icc
            (by simpa using sub_ne_zero.mpr (Ne.symm ha)) (d.a 1) hT
            (le_add_of_nonneg_right hU.le)
        obtain ⟨σ_L, hσ_L, hL⟩ :=
          d.exists_right_zero_free_one_of_im_mem_Icc ha1 (d.a 1 - a) hT
            (le_add_of_nonneg_right hU.le)
        refine hfrom_zero_free (by positivity : 0 < max σ_R (σ_L + |d.δ|))
          fun s hTs hTsU hsre ↦ ?_
        have hsim_ne : s.im ≠ 0 := (lt_of_lt_of_le hT hTs).ne'
        have habs_im : T ≤ |s.im| ∧ |s.im| ≤ T + U := by
          rw [abs_of_pos (lt_of_lt_of_le hT hTs)]; exact ⟨hTs, hTsU⟩
        rcases le_abs.mp hsre with hpos | hneg
        · have heq : d.h 1 a s = (d.shift a).a 1 + (d.shift a).G s * d.a 1 := by
            rw [hh1, d.shift_a_one, d.shift_G]; ring
          rw [heq]
          exact hR s ((le_max_left _ _).trans hpos) habs_im.1 habs_im.2
        · have hw_re : σ_L ≤ ((d.δ : ℂ) - s).re := by
            have : σ_L + |d.δ| ≤ -s.re := (le_max_right _ _).trans hneg
            simp only [sub_re, ofReal_re]
            linarith [neg_abs_le d.δ]
          have hw_im : T ≤ |((d.δ : ℂ) - s).im| ∧ |((d.δ : ℂ) - s).im| ≤ T + U := by
            simpa [abs_neg] using habs_im
          have heq : d.h 1 a s = d.G s * (d.a 1 + d.G ((d.δ : ℂ) - s) * (d.a 1 - a)) := by
            rw [hh1]
            calc d.a 1 + d.G s * d.a 1 - a
                = (d.G s * d.G ((d.δ : ℂ) - s)) * (d.a 1 - a) + d.G s * d.a 1 := by
                  rw [d.G_mul_G_sub hsim_ne, one_mul]; ring
              _ = d.G s * (d.a 1 + d.G ((d.δ : ℂ) - s) * (d.a 1 - a)) := by ring
          rw [heq]
          exact mul_ne_zero (d.G_ne_zero_of_im_ne_zero hsim_ne)
            (hL ((d.δ : ℂ) - s) hw_re hw_im.1 hw_im.2)
  · obtain ⟨σ_R, hσ_R, hR⟩ :=
      d.exists_right_zero_free_two_of_im_mem_Icc hN2 a hT (le_add_of_nonneg_right hU.le)
    obtain ⟨σ_L, hσ_L, hL⟩ :=
      (d.shift a).exists_right_zero_free_two_of_im_mem_Icc hN2 (-a) hT
        (le_add_of_nonneg_right hU.le)
    refine hfrom_zero_free (by positivity : 0 < max σ_R (σ_L + |d.δ|)) fun s hTs hTsU hsre ↦ ?_
    have hsim_ne : s.im ≠ 0 := (lt_of_lt_of_le hT hTs).ne'
    have habs_im : T ≤ |s.im| ∧ |s.im| ≤ T + U := by
      rw [abs_of_pos (lt_of_lt_of_le hT hTs)]; exact ⟨hTs, hTsU⟩
    rcases le_abs.mp hsre with hpos | hneg
    · exact hR s ((le_max_left _ _).trans hpos) habs_im.1 habs_im.2
    · rw [d.h_reflection (by omega : 1 ≤ N) a hsim_ne]
      refine mul_ne_zero (d.G_ne_zero_of_im_ne_zero hsim_ne) ?_
      have hw_re : σ_L ≤ ((d.δ : ℂ) - s).re := by
        have : σ_L + |d.δ| ≤ -s.re := (le_max_right _ _).trans hneg
        simp only [sub_re, ofReal_re]
        linarith [neg_abs_le d.δ]
      have hw_im : T ≤ |((d.δ : ℂ) - s).im| ∧ |((d.δ : ℂ) - s).im| ≤ T + U := by
        simpa [abs_neg] using habs_im
      have hshift_eq : (d.shift a).zetaApprox N ((d.δ : ℂ) - s) + a =
          (d.shift a).h N (-a) ((d.δ : ℂ) - s) := by
        rw [(d.shift a).h_def]; ring
      rw [hshift_eq]
      exact hL ((d.δ : ℂ) - s) hw_re hw_im.1 hw_im.2

/-- **Monotonicity of strip vs. horizontal-strip $a$-value counts**: for any $N \in \mathbb{N}$,
$a \in \mathbb{C}$, $\varepsilon, U \in \mathbb{R}$, and $T > 0$,
$$N_{a,\varepsilon}(T, U) \le N_a(T, U).$$ -/
theorem aValueStripCount_le_aValueCount (d : GeneralDirichletSeries)
    (N : ℕ) (a : ℂ) (ε : ℝ) {T : ℝ} (hT : 0 < T) (U : ℝ) :
    d.aValueStripCount N a ε T U ≤ d.aValueCount N a T U :=
  d.aValueStripCount_le_aValueCount_of_finite N a ε T U
    (d.finite_strip_support_of_im_pos N a hT U)

end GeneralDirichletSeries

end Papers.arxiv_2411_08364
