module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_05573.Arithmetic
public import Papers.arxiv_2411_05573.Z1Function

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StechkinZeroFree
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2411_05573.Z1HorizontalLine

/-!
# Vertical Contour Integrals `I₁`, `J₀`, and `J_k` and Low-Height `J₀` Estimates

This module defines the vertical contour abscissa `contourC T := 1 + (Real.log T)⁻¹` and the
right-vertical integrals `intI1From`, `intI1`, `intJ0From`, `intJ0`, `intJkFrom`, and `intJk`,
provides continuity and interval-integrability infrastructure on vertical segments, and proves
unconditional low-height truncation estimates for `J₀` on `[1, 100]` and `[1, T^(1/4)]`.

## Main declarations

- `Papers.arxiv_2411_05573.contourC`: canonical right-vertical abscissa `1 + (log T)⁻¹`.
- `Papers.arxiv_2411_05573.intI1From`, `Papers.arxiv_2411_05573.intI1`: right-vertical
  contour integral `(1 / (2π)) ∫ (Z₁'/Z₁)(c + it) χ(1 - c - it) ζ(c + it)² dt`.
- `Papers.arxiv_2411_05573.intJ0From`, `Papers.arxiv_2411_05573.intJ0`: the `k = 0` term
  `(1 / (2π)) ∫ (-L(Λ, c + it)) χ(1 - c - it) ζ(c + it)² dt`.
- `Papers.arxiv_2411_05573.intJkFrom`, `Papers.arxiv_2411_05573.intJk`: the `k`-th term
  `(1 / (2π)) ∫ f(c + it)^{-k} L(a_k, c + it) χ(1 - c - it) ζ(c + it)² dt`.
- `Papers.arxiv_2411_05573.intJ0_sub_intJ0From_one_isBigO`,
  `Papers.arxiv_2411_05573.intJ0From_rpow_quarter_sub_intJ0From_one_isBigO`: unconditional
  estimates `intJ0 T - intJ0From 1 T = O(1)` and
  `intJ0From (T ^ (1/4)) T - intJ0From 1 T = O(T ^ (1/2))`.

## Source correspondence

- `main.tex`, Section `\label{Proof}`, Subsection 4.3
  (lines 474–482).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Contour abscissa `contourC` and vertical integrals -/

/-- Canonical contour abscissa `c(T) = 1 + (log T)⁻¹`. -/
noncomputable def contourC (T : ℝ) : ℝ := 1 + (Real.log T)⁻¹

/-- Definitional unfolding of `contourC`. -/
theorem contourC_def (T : ℝ) : contourC T = 1 + (Real.log T)⁻¹ := rfl

/-- For `1 < T`, `1 < contourC T`. -/
theorem one_lt_contourC {T : ℝ} (hT : 1 < T) : 1 < contourC T := by
  rw [contourC_def]
  linarith [inv_pos.mpr (Real.log_pos hT)]

/-- For `exp 1 ≤ T`, `contourC T ≤ 2`. -/
theorem contourC_le_two {T : ℝ} (hT : Real.exp 1 ≤ T) : contourC T ≤ 2 := by
  rw [contourC_def]
  have hlog : 1 ≤ Real.log T :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hT)
  linarith [inv_le_one_of_one_le₀ hlog]

/-- For `exp 2 ≤ T`, `contourC T ≤ 3 / 2`. -/
theorem contourC_le_three_halves {T : ℝ} (hT : Real.exp 2 ≤ T) : contourC T ≤ 3 / 2 := by
  rw [contourC_def]
  have hlog : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hT)
  have hinv : (Real.log T)⁻¹ ≤ 1 / 2 := by
    rw [← one_div, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  linarith

/-- On `1 ≤ x ≤ T` with `exp 1 ≤ T`, `x ^ (contourC T - 1) ≤ exp 1`. -/
theorem rpow_contourC_sub_one_le {T x : ℝ} (hT : Real.exp 1 ≤ T) (hx1 : 1 ≤ x) (hxT : x ≤ T) :
    x ^ (contourC T - 1) ≤ Real.exp 1 := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log T := by
    have hlog1 : 1 ≤ Real.log T :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hT)
    linarith
  rw [contourC_def, add_sub_cancel_left, Real.rpow_def_of_pos hx_pos]
  refine Real.exp_le_exp.mpr ?_
  have hdiv : Real.log x / Real.log T ≤ 1 :=
    (div_le_one hlog_pos).mpr (Real.log_le_log hx_pos hxT)
  exact hdiv.trans_eq' (by ring)

/-- Right-vertical contour integral `I₁` from `T₀` to `T` at abscissa `c = contourC T`. -/
noncomputable def intI1From (T₀ T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in T₀..T,
      logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
        chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2

/-- Definitional unfolding of `intI1From`. -/
theorem intI1From_def (T₀ T : ℝ) :
    intI1From T₀ T =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T,
          logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := rfl

/-- Right-vertical contour integral `I₁(T)` from `1` to `T` at abscissa `c = contourC T`. -/
noncomputable def intI1 (T : ℝ) : ℂ := intI1From 1 T

/-- Definitional unfolding of `intI1`. -/
theorem intI1_def (T : ℝ) : intI1 T = intI1From 1 T := rfl

/-- The `k = 0` vertical integral `J₀` from `T₀` to `T` at abscissa `c = contourC T`. -/
noncomputable def intJ0From (T₀ T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in T₀..T,
      (-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
        chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2

/-- Definitional unfolding of `intJ0From`. -/
theorem intJ0From_def (T₀ T : ℝ) :
    intJ0From T₀ T =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T,
          (-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := rfl

/-- The paper's `J₀(T)` integral from `100` to `T` at abscissa `c = contourC T`. -/
noncomputable def intJ0 (T : ℝ) : ℂ := intJ0From 100 T

/-- Definitional unfolding of `intJ0`. -/
theorem intJ0_def (T : ℝ) : intJ0 T = intJ0From 100 T := rfl

/-- The `k`-th vertical integral `J_k` from `T₀` to `T` at abscissa `c = contourC T`. -/
noncomputable def intJkFrom (k : ℕ) (T₀ T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in T₀..T,
      (fAux ((contourC T : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
        LSeries (fun n ↦ (aCoeff k n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I) *
        chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2

/-- Definitional unfolding of `intJkFrom`. -/
theorem intJkFrom_def (k : ℕ) (T₀ T : ℝ) :
    intJkFrom k T₀ T =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T,
          (fAux ((contourC T : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
            LSeries (fun n ↦ (aCoeff k n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := rfl

/-- The paper's `J_k(T)` integral from `100` to `T` at abscissa `c = contourC T`. -/
noncomputable def intJk (k : ℕ) (T : ℝ) : ℂ := intJkFrom k 100 T

/-- Definitional unfolding of `intJk`. -/
theorem intJk_def (k : ℕ) (T : ℝ) : intJk k T = intJkFrom k 100 T := rfl

/-! ### Section 2: Continuity, integrability, and `J₀` truncation estimates -/

private lemma Gammaℝ_ne_zero_of_im_ne_zero'' {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hs (by rw [hn]; simp)

private lemma continuousOn_j0_strip (c_hi T_hi : ℝ) :
    ContinuousOn
      (fun s : ℂ ↦ deriv riemannZeta s * chi (1 - s) * riemannZeta s)
      (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) := by
  have hs1 : ∀ s ∈ Set.Icc (1 : ℝ) c_hi ×ℂ Set.Icc 1 T_hi, s ≠ 1 := fun s hs h1 ↦ by
    have := hs.2.1; simp [h1] at this; linarith
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne
  have hdζ : ContinuousOn (deriv riemannZeta) (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) :=
    (hζ_an.deriv.continuousOn).mono fun s hs ↦ hs1 s hs
  have hζ : ContinuousOn riemannZeta (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) :=
    (hζ_an.continuousOn).mono fun s hs ↦ hs1 s hs
  have hχ : ContinuousOn (fun s : ℂ ↦ chi (1 - s)) (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) := by
    intro s hs
    have him : 0 < s.im := by linarith [hs.2.1]
    have hG : Gammaℝ (1 - (1 - s)) ≠ 0 := by
      rw [sub_sub_cancel]; exact Gammaℝ_ne_zero_of_im_ne_zero'' him.ne'
    exact ((analyticAt_chi hG).comp (analyticAt_const.sub analyticAt_id)).continuousAt
      |>.continuousWithinAt
  exact (hdζ.mul hχ).mul hζ

/-- Continuity of `χ(1 - s) * ζ(s)^2` on the compact rectangle `[1, c_hi] × [1, T_hi]`. -/
lemma continuousOn_chi_mul_zeta_sq_strip (c_hi T_hi : ℝ) :
    ContinuousOn
      (fun s : ℂ ↦ chi (1 - s) * riemannZeta s ^ 2)
      (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) := by
  have hs1 : ∀ s ∈ Set.Icc (1 : ℝ) c_hi ×ℂ Set.Icc 1 T_hi, s ≠ 1 := fun s hs h1 ↦ by
    have := hs.2.1; simp [h1] at this; linarith
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne
  have hζ : ContinuousOn riemannZeta (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) :=
    (hζ_an.continuousOn).mono fun s hs ↦ hs1 s hs
  have hχ : ContinuousOn (fun s : ℂ ↦ chi (1 - s)) (Set.Icc 1 c_hi ×ℂ Set.Icc 1 T_hi) := by
    intro s hs
    have him : 0 < s.im := by linarith [hs.2.1]
    have hG : Gammaℝ (1 - (1 - s)) ≠ 0 := by
      rw [sub_sub_cancel]; exact Gammaℝ_ne_zero_of_im_ne_zero'' him.ne'
    exact ((analyticAt_chi hG).comp (analyticAt_const.sub analyticAt_id)).continuousAt
      |>.continuousWithinAt
  exact hχ.mul (hζ.pow 2)

/-- Interval integrability of the `J₀` integrand on `[a, b]` along `Re s = c > 1`. -/
lemma intervalIntegrable_j0_vertical {c a b : ℝ} (hc : 1 < c) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2)
      volume a b := by
  have heq : Set.EqOn
      (fun t : ℝ ↦
        (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2)
      (fun t : ℝ ↦
        deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I)) (Set.Icc a b) := fun t _ ↦ by
    dsimp only
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
    have hζ : riemannZeta ((c : ℂ) + (t : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
    field_simp [hζ]
  have hcont : ContinuousOn
      (fun t : ℝ ↦
        (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2)
      (Set.Icc a b) := by
    refine ContinuousOn.congr ?_ heq
    refine (continuousOn_j0_strip c b).comp (by fun_prop) fun t ht ↦ ?_
    exact ⟨⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]; linarith,
      by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]; exact le_rfl⟩,
      ⟨by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]; exact ha.trans ht.1,
       by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]; exact ht.2⟩⟩
  exact hcont.intervalIntegrable_of_Icc hab

/-- Unconditional `O(1)` comparison between `intJ0From T₀ T` and `intJ0From 1 T` for `T₀ ≥ 1`. -/
lemma intJ0From_sub_isBigO_const (T₀ : ℝ) (hT₀ : 1 ≤ T₀) :
    (fun T : ℝ ↦ intJ0From T₀ T - intJ0From 1 T) =O[atTop] fun _T : ℝ ↦ (1 : ℝ) := by
  have hcomp : IsCompact (Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_j0_strip 2 T₀)
  set M' : ℝ := max M 0
  refine IsBigO.of_bound ((2 * Real.pi)⁻¹ * (M' * (T₀ - 1))) ?_
  filter_upwards [eventually_ge_atTop (max (Real.exp 1) T₀)] with T hT
  have hT_exp : Real.exp 1 ≤ T := (le_max_left _ _).trans hT
  have hT_T₀ : T₀ ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 < T :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]) hT_exp
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc2 : contourC T ≤ 2 := contourC_le_two hT_exp
  have hi1 := intervalIntegrable_j0_vertical hc1 le_rfl hT₀
  have hi2 := intervalIntegrable_j0_vertical hc1 hT₀ hT_T₀
  have hsub : intJ0From T₀ T - intJ0From 1 T =
      -(1 / (2 * Real.pi : ℂ)) *
        ∫ t in (1 : ℝ)..T₀,
          (-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := by
    rw [intJ0From_def, intJ0From_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  rw [hsub, norm_mul, norm_neg, norm_one,
    show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
      rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le],
    mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbd : ∀ t ∈ Set.Icc (1 : ℝ) T₀,
      ‖(-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
          chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤ M' := fun t ht ↦ by
    set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
    have hre : 1 < s.re := by simp [s, hc1]
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
    have heq : (-LSeries (fun n ↦ (Λ n : ℂ)) s) * chi (1 - s) * riemannZeta s ^ 2 =
        deriv riemannZeta s * chi (1 - s) * riemannZeta s := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]; field_simp [hζ]
    rw [heq]
    have hs_mem : s ∈ Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀ :=
      ⟨⟨by simpa [s] using hc1.le, by simpa [s] using hc2⟩,
        ⟨by simpa [s] using ht.1, by simpa [s] using ht.2⟩⟩
    exact (hM s hs_mem).trans (le_max_left _ _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := T₀)
    (f := fun t : ℝ ↦
      (-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
        chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
    fun t ht ↦ hbd t (by rw [uIoc_of_le hT₀] at ht; exact ⟨ht.1.le, ht.2⟩)
  simpa [abs_of_nonneg (sub_nonneg.mpr hT₀)] using hint

/-- Unconditional `O(1)` equivalence between `intJ0 T` (starting at `100`) and `intJ0From 1 T`. -/
theorem intJ0_sub_intJ0From_one_isBigO :
    (fun T : ℝ ↦ intJ0 T - intJ0From 1 T) =O[atTop] fun _T : ℝ ↦ (1 : ℝ) := by
  simpa only [intJ0_def] using intJ0From_sub_isBigO_const 100 (by norm_num)

/-- Growth comparison `(log T)^3 * T^(3/8) = O(T^(1/2))`. -/
lemma log_cubed_mul_rpow_isBigO_sqrt :
    (fun T : ℝ ↦ (Real.log T) ^ 3 * T ^ (3 / 8 : ℝ)) =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
  have h1 : (fun T : ℝ ↦ (Real.log T) ^ 3) =O[atTop] fun T : ℝ ↦ T ^ (1 / 8 : ℝ) := by
    refine (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)).isBigO.congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (h1.mul (isBigO_refl (fun T : ℝ ↦ T ^ (3 / 8 : ℝ)) atTop)).congr'
    (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [← Real.rpow_add hT]; norm_num

/-- Growth comparison `(log T)^2 * T^(3/8) = O(T^(1/2))`. -/
lemma log_sq_mul_rpow_isBigO_sqrt :
    (fun T : ℝ ↦ (Real.log T) ^ 2 * T ^ (3 / 8 : ℝ)) =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
  have h1 : (fun T : ℝ ↦ (Real.log T) ^ 2) =O[atTop] fun T : ℝ ↦ T ^ (1 / 8 : ℝ) := by
    refine (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)).isBigO.congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (h1.mul (isBigO_refl (fun T : ℝ ↦ T ^ (3 / 8 : ℝ)) atTop)).congr'
    (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [← Real.rpow_add hT]; norm_num

/-- Pointwise bound on `‖χ(1 - (c + it)) * ζ(c + it)^2‖` for `c = contourC T` and `4 ≤ t ≤ T`. -/
lemma norm_chi_mul_zeta_sq_contourC_le {Cχ T t : ℝ}
    (hχ : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖RiemannZeta.chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hTexp2 : Real.exp 2 ≤ T) (ht4 : 4 ≤ t) (htT : t ≤ T) :
    ‖chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
      (4 * Cχ * Real.sqrt 2 * Real.exp 2) * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
  set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
  have hTexp1 : Real.exp 1 ≤ T := (Real.exp_le_exp.mpr one_le_two).trans hTexp2
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hTexp2
  have ht_pos : 0 < t := by linarith
  have h1s_re : (1 - s).re = 1 - contourC T := by simp [s]
  have hlog2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hTexp2)
  have hs_re : s.re = contourC T := by simp [s]
  have hs_re_gt : 1 < s.re := hs_re ▸ hc1
  have hζ_bd : ‖riemannZeta s‖ ≤ 2 * Real.log T := by
    have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv hs_re_gt
    have hinv : 1 / (s.re - 1) = Real.log T := by
      rw [hs_re, contourC_def, add_sub_cancel_left, one_div, inv_inv]
    rw [hinv] at h1
    linarith
  have hχ_bd : ‖chi (1 - s)‖ ≤ Cχ * Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ) := by
    rw [chi_eq_RiemannZeta_chiFactor (by rw [h1s_re]; linarith)]
    have hraw := hχ (1 - s) (by rw [h1s_re]; linarith) (by rw [h1s_re]; linarith)
    have him : |(1 - s).im| = t := by simp [s, abs_of_pos ht_pos]
    have hexp : 1 / 2 - (1 - s).re = 1 / 2 + (contourC T - 1) := by rw [h1s_re]; ring
    rw [him, hexp] at hraw
    have h1t_le : 1 + t ≤ 2 * t := by linarith
    have hpow1 : (1 + t) ^ (1 / 2 + (contourC T - 1)) ≤ (2 * t) ^ (1 / 2 + (contourC T - 1)) :=
      Real.rpow_le_rpow (by positivity) h1t_le (by linarith)
    have hsplit : (2 * t) ^ (1 / 2 + (contourC T - 1)) =
        (2 * t) ^ (1 / 2 : ℝ) * (2 * t) ^ (contourC T - 1) :=
      Real.rpow_add (by positivity) _ _
    have hrpow_e : (2 * t) ^ (contourC T - 1) ≤ Real.exp 2 := by
      have hT2 : 2 ≤ T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      have h2t_T2 : 2 * t ≤ T ^ 2 := by nlinarith
      have hlog_le : Real.log (2 * t) ≤ 2 * Real.log T := by
        calc Real.log (2 * t) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h2t_T2
          _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
      rw [contourC_def, add_sub_cancel_left, Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log (2 * t) * (Real.log T)⁻¹ ≤ (2 * Real.log T) * (Real.log T)⁻¹ := by gcongr
        _ = 2 := by field_simp [(by linarith : Real.log T ≠ 0)]
    have h2_sq : (2 * t) ^ (1 / 2 : ℝ) = Real.sqrt 2 * t ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow zero_le_two ht_pos.le, ← Real.sqrt_eq_rpow]
    have hprod : (2 * t) ^ (1 / 2 : ℝ) * (2 * t) ^ (contourC T - 1) ≤
        Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ) := by
      rw [h2_sq]
      calc Real.sqrt 2 * t ^ (1 / 2 : ℝ) * (2 * t) ^ (contourC T - 1)
          ≤ Real.sqrt 2 * t ^ (1 / 2 : ℝ) * Real.exp 2 := by gcongr
        _ = Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ) := by ring
    have hCχ_nn : 0 ≤ Cχ := by
      have h0 := hraw
      have : 0 ≤ ‖RiemannZeta.chiFactor (1 - s)‖ := norm_nonneg _
      have hp : 0 < (1 + t) ^ (1 / 2 + (contourC T - 1)) := by positivity
      exact nonneg_of_mul_nonneg_left (this.trans h0) hp
    calc ‖RiemannZeta.chiFactor (1 - s)‖
        ≤ Cχ * (1 + t) ^ (1 / 2 + (contourC T - 1)) := hraw
      _ ≤ Cχ * ((2 * t) ^ (1 / 2 : ℝ) * (2 * t) ^ (contourC T - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCχ_nn
          exact hpow1.trans_eq hsplit
      _ ≤ Cχ * (Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod hCχ_nn
      _ = Cχ * Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ) := by ring
  have hχ_nn : 0 ≤ Cχ * Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ) :=
    (norm_nonneg _).trans hχ_bd
  rw [norm_mul, norm_pow]
  calc ‖chi (1 - s)‖ * ‖riemannZeta s‖ ^ 2
      ≤ (Cχ * Real.sqrt 2 * Real.exp 2 * t ^ (1 / 2 : ℝ)) * (2 * Real.log T) ^ 2 := by gcongr
    _ = (4 * Cχ * Real.sqrt 2 * Real.exp 2) * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by ring

/-- Continuity of `t ↦ L(b, c + it)` on vertical lines `1 < c`. -/
lemma continuous_LSeries_vertical {b : ℕ → ℂ} {c : ℝ}
    (hsum : LSeriesSummable b (c : ℂ)) :
    Continuous (fun t : ℝ ↦ LSeries b ((c : ℂ) + (t : ℂ) * I)) := by
  refine continuous_tsum ?_ hsum.norm fun m t ↦ ?_
  · intro m
    by_cases hm : m = 0
    · subst hm; simp only [LSeries.term_zero]; exact continuous_const
    · have heq : (fun t : ℝ ↦ LSeries.term b ((c : ℂ) + (t : ℂ) * I) m) =
          fun t : ℝ ↦
            b m / Complex.exp (Complex.log (m : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
        ext t
        rw [LSeries.term_of_ne_zero hm, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm)]
      rw [heq]
      exact Continuous.div continuous_const (by fun_prop) fun _ ↦ Complex.exp_ne_zero _
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    have hre : ((c : ℂ) + (t : ℂ) * I).re = (c : ℂ).re := by simp
    rw [hre]

/-- Continuity of `t ↦ fAux (c + it)` on `[a, b]` for `0 < a`. -/
lemma continuousOn_fAux_vertical {c a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ fAux ((c : ℂ) + (t : ℂ) * I)) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have han := analyticAt_fAux (s := (c : ℂ) + (t : ℂ) * I)
    (Gammaℝ_ne_zero_of_im_ne_zero'' (by simp [ht0]))
    (Gammaℝ_ne_zero_of_im_ne_zero'' (by simp [ht0]))
  have hc_line : ContinuousAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) t := by fun_prop
  exact (ContinuousAt.comp (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) (g := fAux)
    han.continuousAt hc_line).continuousWithinAt

/-- Continuity of `t ↦ χ(1 - (c + it))` on `[a, b]` for `0 < a`. -/
lemma continuousOn_chi_one_sub_vertical {c a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ chi (1 - ((c : ℂ) + (t : ℂ) * I))) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hG : Gammaℝ (1 - (1 - ((c : ℂ) + (t : ℂ) * I))) ≠ 0 := by
    rw [sub_sub_cancel]; exact Gammaℝ_ne_zero_of_im_ne_zero'' (by simp [ht0])
  have han : AnalyticAt ℂ (fun z : ℂ ↦ chi (1 - z)) ((c : ℂ) + (t : ℂ) * I) :=
    (analyticAt_chi hG).comp (analyticAt_const.sub analyticAt_id)
  have hc_line : ContinuousAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) t := by fun_prop
  exact (ContinuousAt.comp (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
    (g := fun z : ℂ ↦ chi (1 - z)) han.continuousAt hc_line).continuousWithinAt

/-- Continuity of `t ↦ ζ(c + it)` on `[a, b]` for `1 < c`. -/
lemma continuousOn_riemannZeta_vertical {c a b : ℝ} (hc : 1 < c) :
    ContinuousOn (fun t : ℝ ↦ riemannZeta ((c : ℂ) + (t : ℂ) * I)) (Set.Icc a b) := by
  intro t _
  have hs1 : (c : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hc_line : ContinuousAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) t := by fun_prop
  exact (ContinuousAt.comp (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) (g := riemannZeta)
    (differentiableAt_riemannZeta hs1).continuousAt hc_line).continuousWithinAt

/-- Interval integrability of the `J_k` integrand on `[a, b]` along `Re s = c > 1`. -/
lemma intervalIntegrable_jk_vertical {k : ℕ} {c a b : ℝ} (hc : 1 < c) (ha : 1 ≤ a)
    (hab : a ≤ b) (hfnz : ∀ t ∈ Set.Icc a b, fAux ((c : ℂ) + (t : ℂ) * I) ≠ 0) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
          LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2)
      volume a b := by
  have ha0 : 0 < a := by linarith
  have h1 : ContinuousOn (fun t : ℝ ↦ (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹) (Set.Icc a b) :=
    ((continuousOn_fAux_vertical ha0).pow k).inv₀ fun t ht ↦ pow_ne_zero k (hfnz t ht)
  have h2 : ContinuousOn
      (fun t : ℝ ↦ LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) (Set.Icc a b) :=
    (continuous_LSeries_vertical (LSeriesSummable_aCoeff k hc)).continuousOn
  have h3 := continuousOn_chi_one_sub_vertical (c := c) (a := a) (b := b) ha0
  have h4 := (continuousOn_riemannZeta_vertical (c := c) (a := a) (b := b) hc).pow 2
  exact (((h1.mul h2).mul h3).mul h4).intervalIntegrable_of_Icc hab

/-- Interval integrability of the `I₁` integrand on `[a, b]` along `Re s = c > 1`. -/
lemma intervalIntegrable_I1_vertical {c a b : ℝ} (hc : 1 < c) (ha : 1 ≤ a) (hab : a ≤ b)
    (hZ1 : ∀ t ∈ Set.Icc a b, Z1 ((c : ℂ) + (t : ℂ) * I) ≠ 0) :
    IntervalIntegrable
      (fun t : ℝ ↦
        logDeriv Z1 ((c : ℂ) + (t : ℂ) * I) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2)
      volume a b := by
  have ha0 : 0 < a := by linarith
  have hZ1_cont :
      ContinuousOn (fun t : ℝ ↦ logDeriv Z1 ((c : ℂ) + (t : ℂ) * I)) (Set.Icc a b) := by
    intro t ht
    have him : 0 < ((c : ℂ) + (t : ℂ) * I).im := by simp; linarith [ht.1]
    have han_Z1 : AnalyticAt ℂ Z1 ((c : ℂ) + (t : ℂ) * I) := analyticOnNhd_Z1_upperHalf _ him
    have han_ld : AnalyticAt ℂ (logDeriv Z1) ((c : ℂ) + (t : ℂ) * I) :=
      han_Z1.deriv.div han_Z1 (hZ1 t ht)
    have hc_line : ContinuousAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) t := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) (g := logDeriv Z1)
      han_ld.continuousAt hc_line).continuousWithinAt
  have h3 := continuousOn_chi_one_sub_vertical (c := c) (a := a) (b := b) ha0
  have h4 := (continuousOn_riemannZeta_vertical (c := c) (a := a) (b := b) hc).pow 2
  exact ((hZ1_cont.mul h3).mul h4).intervalIntegrable_of_Icc hab

/-- Unconditional estimate comparing `intJ0From (T ^ (1/4)) T` to `intJ0From 1 T`: the
`[1, T^(1/4)]` tail is `O(T ^ (1 / 2))`. -/
theorem intJ0From_rpow_quarter_sub_intJ0From_one_isBigO :
    (fun T : ℝ ↦ intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From 1 T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := RiemannZeta.exists_norm_chiFactor_le
  have hconst_O :
      (fun T : ℝ ↦ intJ0From 4 T - intJ0From 1 T) =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) :=
    (intJ0From_sub_isBigO_const 4 (by norm_num)).trans <| IsBigO.of_bound 1 <| by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      rw [norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
      exact Real.one_le_rpow hT (by norm_num)
  have hmid_O :
      (fun T : ℝ ↦ intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From 4 T) =O[atTop]
        fun T : ℝ ↦ (Real.log T) ^ 3 * T ^ (3 / 8 : ℝ) := by
    set K : ℝ := (2 * Real.pi)⁻¹ * (4 * Cχ * Real.sqrt 2 * Real.exp 2)
    refine IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop (max 256 (Real.exp 2))] with T hT
    have hT256 : 256 ≤ T := (le_max_left _ _).trans hT
    have hTexp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
    have hT1 : 1 < T := by linarith
    have hTpos : 0 < T := by linarith
    have hc1 : 1 < contourC T := one_lt_contourC hT1
    have hc32 : contourC T ≤ 3 / 2 := contourC_le_three_halves hTexp2
    have hc4 : contourC T < 4 := by linarith
    have h4_q : 4 ≤ T ^ (1 / 4 : ℝ) := by
      have h256 : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := h256
        _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hT256 (by norm_num)
    have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
    have hi1 := intervalIntegrable_j0_vertical hc1 (by norm_num : (1 : ℝ) ≤ 4) h4_q
    have hi2 := intervalIntegrable_j0_vertical hc1 (by linarith) hq_T
    have hdiff : intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From 4 T =
        -(1 / (2 * Real.pi : ℂ)) *
          ∫ t in (4 : ℝ)..(T ^ (1 / 4 : ℝ)),
            (-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := by
      rw [intJ0From_def, intJ0From_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      ring
    rw [hdiff, norm_mul, norm_neg,
      show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
        rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]]
    have hlog_pos : 0 ≤ Real.log T := Real.log_nonneg hT1.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ t ∈ Set.Icc (4 : ℝ) (T ^ (1 / 4 : ℝ)),
        ‖(-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
          (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 *
            (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := fun t ht ↦ by
      set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
      have hs_re : s.re = contourC T := by simp [s]
      have hs_re_gt : 1 < s.re := hs_re ▸ hc1
      have hL_bd : ‖-LSeries (fun n ↦ (Λ n : ℂ)) s‖ ≤ Real.log T := by
        rw [norm_neg, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re_gt,
          neg_div, ← logDeriv_apply, norm_neg]
        have h1 := (norm_logDeriv_riemannZeta_le_neg_re hs_re_gt).trans_lt
          (by rw [hs_re]; exact Complex.re_neg_logDeriv_riemannZeta_lt_inv_sub_one hc1 hc4)
        have hinv : (contourC T - 1)⁻¹ = Real.log T := by rw [contourC_def]; ring_nf; rw [inv_inv]
        linarith
      have hcz := norm_chi_mul_zeta_sq_contourC_le hχ_bd hTexp2 ht.1 (ht.2.trans hq_T)
      have htp : t ^ (1 / 2 : ℝ) ≤ (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by norm_num)
      have hcz_nn : 0 ≤ (4 * Cχ * Real.sqrt 2 * Real.exp 2) *
          (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := by
        have := (norm_nonneg _).trans hcz
        have hCχ_nn : 0 ≤ Cχ := by
          by_contra hlt; push Not at hlt
          have : (4 * Cχ * Real.sqrt 2 * Real.exp 2) * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 < 0 := by
            nlinarith [Real.sqrt_pos.mpr zero_lt_two, Real.exp_pos 2,
              Real.rpow_pos_of_pos (by linarith : 0 < t) (1 / 2 : ℝ),
              sq_pos_of_pos (Real.log_pos hT1)]
          linarith
        positivity
      rw [mul_assoc, norm_mul]
      calc ‖-LSeries (fun n ↦ (Λ n : ℂ)) s‖ * ‖chi (1 - s) * riemannZeta s ^ 2‖
          ≤ Real.log T *
              ((4 * Cχ * Real.sqrt 2 * Real.exp 2) * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
            mul_le_mul hL_bd hcz (norm_nonneg _) hlog_pos
        _ ≤ Real.log T *
              ((4 * Cχ * Real.sqrt 2 * Real.exp 2) *
                (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) := by gcongr
        _ = (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 *
              (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (4 : ℝ))
      (b := T ^ (1 / 4 : ℝ))
      (f := fun t : ℝ ↦
        (-LSeries (fun n ↦ (Λ n : ℂ)) ((contourC T : ℂ) + (t : ℂ) * I)) *
          chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
      fun t ht ↦ hpt t (by rw [uIoc_of_le h4_q] at ht; exact ⟨ht.1.le, ht.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr h4_q)] at hint_le
    have hpow38 : (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - 4) ≤ T ^ (3 / 8 : ℝ) := by
      have h1 : (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - 4) ≤
          (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) := by gcongr; linarith
      refine h1.trans_eq ?_
      rw [← Real.rpow_mul hTpos.le, ← Real.rpow_add hTpos]
      norm_num
    have hCχ_nn : 0 ≤ Cχ := by
      have h4T : (4 : ℝ) ≤ T := by linarith
      have h0 := (norm_nonneg _).trans (norm_chi_mul_zeta_sq_contourC_le hχ_bd hTexp2 le_rfl h4T)
      by_contra hlt; push Not at hlt
      have : (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (4 : ℝ) ^ (1 / 2 : ℝ) *
          (Real.log T) ^ 2 < 0 := by
        nlinarith [Real.sqrt_pos.mpr zero_lt_two, Real.exp_pos 2,
          Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (1 / 2 : ℝ),
          sq_pos_of_pos (Real.log_pos hT1)]
      linarith
    have hmul38 : (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 *
          (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - 4) ≤
        (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 * T ^ (3 / 8 : ℝ) := by
      calc (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 *
            (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - 4)
          = ((4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3) *
              ((T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - 4)) := by ring
        _ ≤ ((4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3) * T ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow38 (by positivity)
        _ = (4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 * T ^ (3 / 8 : ℝ) := by ring
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (4 : ℝ)..(T ^ (1 / 4 : ℝ)), _‖
        ≤ (2 * Real.pi)⁻¹ *
            ((4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 *
              (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - 4)) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ *
            ((4 * Cχ * Real.sqrt 2 * Real.exp 2) * (Real.log T) ^ 3 * T ^ (3 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul38 (by positivity)
      _ = K * ((Real.log T) ^ 3 * T ^ (3 / 8 : ℝ)) := by dsimp [K]; ring
  refine ((hmid_O.trans log_cubed_mul_rpow_isBigO_sqrt).add hconst_O).congr'
    (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl

end Papers.arxiv_2411_05573
