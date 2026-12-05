module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.Defs
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.AbsolutelyMonotone
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

/-!
# Power Series Criteria and Hypergeometric Preliminaries

Power series absolute monotonicity criteria (Remark 1), product closure of
absolute monotonicity, and explicit Wallis-ratio Maclaurin expansions and boundary asymptotics for
the Gaussian hypergeometric functions and `1 / √(1 - x)` used in Section 2.1.

## Main declarations

* `Papers.arxiv_2405_19651.hasFPowerSeriesOnBall_of_hasSum_pow`: constructs
  `HasFPowerSeriesOnBall` from pointwise `HasSum` on `(-R, R)`.
* `Papers.arxiv_2405_19651.hasFPowerSeriesOnBall_iteratedDeriv`: termwise power series of the
  `k`-th derivative of a real scalar power series.
* `absolutelyMonotoneOn_Ioo_iff_coeff_nonneg`: Remark 1, characterizing absolute monotonicity on
  `(0, R)` via nonnegativity of
  power-series coefficients.
* `Papers.arxiv_2405_19651.absolutelyMonotoneOn_Ioo_iteratedDeriv_iff`: characterization of
  absolute monotonicity of `iteratedDeriv k f` on `(0, R)` via `0 ≤ c n` for `k ≤ n`.
* `Papers.arxiv_2405_19651.absolutelyMonotoneOn_mul`: product of two functions absolutely
  monotonic on an open set `s` is absolutely monotonic on `s`.
* `Papers.arxiv_2405_19651.hasSum_ordinaryHypergeometric_half_half_one`,
  `Papers.arxiv_2405_19651.hasSum_ordinaryHypergeometric_three_halves_two`,
  `Papers.arxiv_2405_19651.hasSum_ordinaryHypergeometric_half_half_two`,
  `Papers.arxiv_2405_19651.hasSum_ordinaryHypergeometric_three_halves_three`: explicit
  Wallis-ratio expansions.
* `Papers.arxiv_2405_19651.hasSum_wallisRatio_sq_div_succ`,
  `Papers.arxiv_2405_19651.tendsto_ordinaryHypergeometric_half_half_two_one`,
  `Papers.arxiv_2405_19651.tendsto_ordinaryHypergeometric_three_halves_three_asymptotic`:
  boundary behavior at `x = 1⁻`.

## Source correspondence

* `main.tex` (`arXiv:2405.19651v1`):
  - Remark 1: `absolutelyMonotoneOn_Ioo_iff_coeff_nonneg`,
    `absolutelyMonotoneOn_mul`.
  - Section 2.1, Eqs.,,,,: `hasSum_ordinaryHypergeometric_*`,
    `tendsto_ordinaryHypergeometric_half_half_two_one`,
    `mul_ordinaryHypergeometric_three_halves_three_eq`,
    `tendsto_one_sub_mul_ordinaryHypergeometric_three_halves_three_one`,
    `tendsto_ordinaryHypergeometric_three_halves_three_asymptotic`.

## Formalization Notes

None for the results in this file.
-/

namespace Papers.arxiv_2405_19651

open Finset Filter Real Set TauCeti.Real
open scoped ContDiff ENNReal Nat Topology

public section

/-! ### Power Series and Absolute Monotonicity (Remark 1) -/

/-- A function represented by a convergent real power series `∑ c_n x^n` on `(-R, R)` (`R > 0`)
admits `FormalMultilinearSeries.ofScalars ℝ c` as a power series on the open ball of radius `R`. -/
theorem hasFPowerSeriesOnBall_of_hasSum_pow {f : ℝ → ℝ} {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ x : ℝ, |x| < R → HasSum (fun n : ℕ ↦ c n * x ^ n) (f x)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal R) := by
  have hrad : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrR : (r : ℝ) < R := by
      have hr' : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal R := by simpa using hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr'
    have hsum := (hf (r : ℝ) (by simpa [abs_of_nonneg r.2] using hrR)).summable
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine hsum.abs.congr fun n ↦ ?_
    simp [abs_mul, abs_pow]
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  have hyR : |y| < R := by
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hR] at hy
    exact hy
  rw [zero_add]
  refine (hf y hyR).congr_fun fun n ↦ ?_
  simp [smul_eq_mul, mul_comm]

/-- Termwise iterated derivative of a real scalar power series inside `(-R, R)`. -/
theorem iteratedDeriv_eq_tsum_of_hasFPowerSeriesOnBall {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) {R : ℝ}
    (hR : 0 < R) (hRr : ENNReal.ofReal R ≤ r) {x : ℝ} (hx : |x| < R) (n : ℕ) :
    iteratedDeriv n f x = ∑' k : ℕ, (k.descFactorial n : ℝ) * c k * x ^ (k - n) := by
  have hxe : ‖x‖ₑ < r := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hx).trans_le hRr
  exact hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow hxe n

/-- At the origin, the `n`-th iterated derivative of a scalar power series is `n! * c_n`. -/
theorem iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℝ) * c n := by
  have h := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simpa using hf.r_pos) n
  rw [h, tsum_eq_single n fun k hk ↦ ?_]
  · simp [Nat.descFactorial_self]
  · rcases hk.lt_or_gt with hk | hk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk)]

/-- The `k`-th iterated derivative of a scalar power series on `(-R, R)` admits the termwise
differentiated scalar power series. -/
theorem hasFPowerSeriesOnBall_iteratedDeriv {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) {R : ℝ}
    (hR : 0 < R) (hRr : ENNReal.ofReal R ≤ r) (k : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv k f)
      (FormalMultilinearSeries.ofScalars ℝ
        fun m : ℕ ↦ ((m + k).descFactorial k : ℝ) * c (m + k))
      0 (ENNReal.ofReal R) := by
  refine hasFPowerSeriesOnBall_of_hasSum_pow hR fun x hx ↦ ?_
  have hxe : ‖x‖ₑ < r := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hx).trans_le hRr
  have hsum := ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall_changeOrigin k
    (hf.r_pos.trans_le hf.r_le)).hasSum (mem_eball_zero_iff.mpr (hxe.trans_le hf.r_le))
  have heval := ContinuousMultilinearMap.hasSum_eval hsum fun _ ↦ (1 : ℝ)
  have hderiv : iteratedDeriv k f x =
      (k.factorial : ℝ) * (FormalMultilinearSeries.ofScalars ℝ c).changeOrigin x k fun _ ↦ 1 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [zero_add, nsmul_eq_mul] using ((hf.changeOrigin hxe).factorial_smul 1 k).symm
  rw [zero_add] at heval
  rw [hderiv]
  refine (heval.mul_left (k.factorial : ℝ)).congr_fun fun m ↦ ?_
  simp only [FormalMultilinearSeries.changeOriginSeries_ofScalars_apply, add_comm m k,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, nsmul_eq_mul, smul_eq_mul, one_pow,
    mul_one]
  rw [Nat.choose_symm_add]
  ring

/-- If a scalar power series on `(-R, R)` has all coefficients `c_n ≥ 0`, then its sum is
absolutely monotonic on `(0, R)`. -/
theorem absolutelyMonotoneOn_Ioo_of_hasFPowerSeriesOnBall {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) {R : ℝ}
    (hR : 0 < R) (hRr : ENNReal.ofReal R ≤ r) (hc : ∀ n : ℕ, 0 ≤ c n) :
    AbsolutelyMonotoneOn f (Ioo 0 R) := by
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo 0 R)]
  have hsub : Ioo (0 : ℝ) R ⊆ Metric.eball (0 : ℝ) r := by
    intro x hx
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hx.2).trans_le hRr
  refine ⟨(hf.analyticOnNhd.contDiffOn_of_completeSpace).mono hsub, fun n x hx ↦ ?_⟩
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
    iteratedDeriv_eq_tsum_of_hasFPowerSeriesOnBall hf hR hRr
      (by rw [abs_of_pos hx.1]; exact hx.2) n]
  refine tsum_nonneg fun k ↦ ?_
  have h1 : (0 : ℝ) ≤ (k.descFactorial n : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ c k := hc k
  have h3 : 0 ≤ x ^ (k - n) := pow_nonneg hx.1.le _
  positivity

/-- Conversely, if the sum of a scalar power series on `(-R, R)` is absolutely monotonic on
`(0, R)`, then every coefficient satisfies `0 ≤ c_n`. -/
theorem coeff_nonneg_of_absolutelyMonotoneOn_Ioo {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) {R : ℝ}
    (hR : 0 < R) (ham : AbsolutelyMonotoneOn f (Ioo 0 R)) (n : ℕ) : 0 ≤ c n := by
  have hcd : ContDiffOn ℝ ∞ f (Metric.eball (0 : ℝ) r) :=
    hf.analyticOnNhd.contDiffOn_of_completeSpace
  have hcontWithin : ContinuousOn (iteratedDerivWithin n f (Metric.eball (0 : ℝ) r))
      (Metric.eball (0 : ℝ) r) :=
    hcd.continuousOn_iteratedDerivWithin (mod_cast le_top) Metric.isOpen_eball.uniqueDiffOn
  have hcont : ContinuousOn (iteratedDeriv n f) (Metric.eball (0 : ℝ) r) :=
    hcontWithin.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_eball hx).symm
  have h0mem : (0 : ℝ) ∈ Metric.eball (0 : ℝ) r := Metric.mem_eball_self hf.r_pos
  have hcontAt : ContinuousAt (iteratedDeriv n f) 0 :=
    hcont.continuousAt (Metric.isOpen_eball.mem_nhds h0mem)
  have hlim : Tendsto (iteratedDeriv n f) (𝓝[>] 0) (𝓝 (iteratedDeriv n f 0)) :=
    hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 ≤ iteratedDeriv n f x := by
    filter_upwards [Ioo_mem_nhdsGT hR] with x hx
    rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
    exact ham.iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo 0 R) n hx
  have h0 : 0 ≤ iteratedDeriv n f 0 := ge_of_tendsto hlim hnonneg
  rw [iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall hf n] at h0
  exact nonneg_of_mul_nonneg_right h0 (by positivity)

/-- **Remark 1**: A real power series `f(x) = ∑_{n=0}^∞ c_n x^n` on
`(-R, R)` (`R > 0`) is absolutely monotonic on `(0, R)` if and only if `c_n ≥ 0` for all
`n : ℕ`. -/
theorem absolutelyMonotoneOn_Ioo_iff_coeff_nonneg {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) {R : ℝ}
    (hR : 0 < R) (hRr : ENNReal.ofReal R ≤ r) :
    AbsolutelyMonotoneOn f (Ioo 0 R) ↔ ∀ n : ℕ, 0 ≤ c n :=
  ⟨coeff_nonneg_of_absolutelyMonotoneOn_Ioo hf hR,
    absolutelyMonotoneOn_Ioo_of_hasFPowerSeriesOnBall hf hR hRr⟩

/-- Absolute monotonicity of `iteratedDeriv k f` on `(0, R)` is equivalent to `0 ≤ c n` for all
`n ≥ k`. -/
theorem absolutelyMonotoneOn_Ioo_iteratedDeriv_iff {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) {R : ℝ}
    (hR : 0 < R) (hRr : ENNReal.ofReal R ≤ r) (k : ℕ) :
    AbsolutelyMonotoneOn (iteratedDeriv k f) (Ioo 0 R) ↔ ∀ n : ℕ, k ≤ n → 0 ≤ c n := by
  have hdk := hasFPowerSeriesOnBall_iteratedDeriv hf hR hRr k
  rw [absolutelyMonotoneOn_Ioo_iff_coeff_nonneg hdk hR le_rfl]
  constructor
  · intro h n hkn
    have hdesc : (0 : ℝ) < (n.descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hkn
    have hnonneg := h (n - k)
    have hsub : n - k + k = n := Nat.sub_add_cancel hkn
    rw [hsub] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg hdesc
  · intro h m
    have hdesc : (0 : ℝ) ≤ ((m + k).descFactorial k : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg hdesc (h (m + k) (Nat.le_add_left k m))

/-- The pointwise product of two functions that are absolutely monotonic on an open set `s` is
absolutely monotonic on `s`. -/
theorem absolutelyMonotoneOn_mul {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : AbsolutelyMonotoneOn f s) (hg : AbsolutelyMonotoneOn g s) :
    AbsolutelyMonotoneOn (fun x ↦ f x * g x) s := by
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs.uniqueDiffOn]
  refine ⟨hf.contDiffOn.mul hg.contDiffOn, fun n x hx ↦ ?_⟩
  rw [iteratedDerivWithin_of_isOpen hs hx,
    iteratedDeriv_fun_mul ((hf.contDiffOn.contDiffAt (hs.mem_nhds hx)).of_le (mod_cast le_top))
      ((hg.contDiffOn.contDiffAt (hs.mem_nhds hx)).of_le (mod_cast le_top))]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hc : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
  have hfk : 0 ≤ iteratedDeriv k f x := by
    rw [← iteratedDerivWithin_of_isOpen hs hx]
    exact hf.iteratedDerivWithin_nonneg hs.uniqueDiffOn k hx
  have hgk : 0 ≤ iteratedDeriv (n - k) g x := by
    rw [← iteratedDerivWithin_of_isOpen hs hx]
    exact hg.iteratedDerivWithin_nonneg hs.uniqueDiffOn (n - k) hx
  positivity

/-! ### Explicit Hypergeometric Expansions and Asymptotics (Section 2.1) -/

private lemma ascPochhammer_half_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ) = wallisRatio n := by
  rw [wallisRatio_def, Real.centralBinomHalf_eq_ascPochhammer_div_factorial]

private lemma ascPochhammer_three_halves_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) / (n ! : ℝ) =
      2 * ((n : ℝ) + 1) * wallisRatio (n + 1) := by
  have h := ascPochhammer_half_div_factorial (n + 1)
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one] at h
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← h]
  field_simp

private lemma ascPochhammer_one_eq_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

private lemma ascPochhammer_two_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

private lemma ascPochhammer_three_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 : ℝ) = (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

/-- First formula of: `F(1/2, 1/2; 1; x) = ∑_{n=0}^∞ W_n^2 x^n` for `|x| < 1`. -/
theorem hasSum_ordinaryHypergeometric_half_half_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ wallisRatio n ^ 2 * x ^ n)
      (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) := by
  refine (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (by simpa using hx)).congr_fun
    fun n ↦ ?_
  have h1 := ascPochhammer_half_div_factorial n
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_one_eq_factorial]
  rw [← h1]
  field_simp

/-- Relation `K(√x) = (π / 2) F(1/2, 1/2; 1; x)` for `x ∈ [0, 1)`. -/
theorem legendreK_sqrt_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    legendreK (Real.sqrt x) = (Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have hlt : Real.sqrt x ^ 2 < 1 := by linarith
  rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hlt, hsq]

/-- Second formula of: `F(3/2, 3/2; 2; x) = 4 ∑_{n=0}^∞ (n + 1) W_{n+1}^2 x^n`
for `|x| < 1`. -/
theorem hasSum_ordinaryHypergeometric_three_halves_two {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ 4 * ((n : ℝ) + 1) * wallisRatio (n + 1) ^ 2 * x ^ n)
      (ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x) := by
  refine (hasSum_ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 (by simpa using hx)).congr_fun
    fun n ↦ ?_
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      2 * ((n : ℝ) + 1) * wallisRatio (n + 1) * (n ! : ℝ) := by
    rw [← ascPochhammer_three_halves_div_factorial n, div_mul_cancel₀ _ hn]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_two_eq, h2]
  field_simp
  ring

/-- Third formula of: `F(1/2, 1/2; 2; x) = ∑_{n=0}^∞ (W_n^2 / (n + 1)) x^n`
for `|x| < 1`. -/
theorem hasSum_ordinaryHypergeometric_half_half_two {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (wallisRatio n ^ 2 / ((n : ℝ) + 1)) * x ^ n)
      (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x) := by
  refine (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 (by simpa using hx)).congr_fun
    fun n ↦ ?_
  have h1 := ascPochhammer_half_div_factorial n
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_two_eq]
  rw [← h1]
  field_simp

/-- Fourth formula of:
`F(3/2, 3/2; 3; x) = 8 ∑_{n=0}^∞ ((n + 1) / (n + 2)) W_{n+1}^2 x^n` for `|x| < 1`. -/
theorem hasSum_ordinaryHypergeometric_three_halves_three {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ 8 * (((n : ℝ) + 1) / ((n : ℝ) + 2)) * wallisRatio (n + 1) ^ 2 * x ^ n)
      (ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x) := by
  refine (hasSum_ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 (by simpa using hx)).congr_fun
    fun n ↦ ?_
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      2 * ((n : ℝ) + 1) * wallisRatio (n + 1) * (n ! : ℝ) := by
    rw [← ascPochhammer_three_halves_div_factorial n, div_mul_cancel₀ _ hn]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_three_eq, h2]
  field_simp
  ring

/-- Binomial series `(1 - x)^(-1/2) = ∑_{n=0}^∞ W_n x^n` for `|x| < 1`. -/
theorem hasSum_inv_sqrt_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ wallisRatio n * x ^ n) (1 / Real.sqrt (1 - x)) := by
  have h := Real.hasSum_centralBinomHalf_mul_pow hx
  have h1x : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hrpow : (1 - x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - x) := by
    rw [neg_div, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow] at h
  refine h.congr_fun fun n ↦ ?_
  rw [wallisRatio_def]

private lemma gamma_half_half_two_ratio :
    Real.Gamma 2 * Real.Gamma (2 - 1 / 2 - 1 / 2) /
      (Real.Gamma (2 - 1 / 2) * Real.Gamma (2 - 1 / 2)) = 4 / Real.pi := by
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by simp
  have hg32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (2 - 1 / 2 - 1 / 2 : ℝ) = 1 by norm_num, show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num,
    hg2, Real.Gamma_one, hg32]
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp
  nlinarith [Real.pi_pos]

/-- Gauss's summation at `x = 1`: `∑_{n=0}^∞ W_n^2 / (n + 1) = 4 / π`. -/
theorem hasSum_wallisRatio_sq_div_succ :
    HasSum (fun n : ℕ ↦ wallisRatio n ^ 2 / ((n : ℝ) + 1)) (4 / Real.pi) := by
  have h := Real.hasSum_ordinaryHypergeometricCoefficient_of_pos (a := 1 / 2) (b := 1 / 2) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [gamma_half_half_two_ratio] at h
  refine h.congr_fun fun n ↦ ?_
  have h1 := ascPochhammer_half_div_factorial n
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_two_eq]
  rw [← h1]
  field_simp

/-- Equation: `F(1/2, 1/2; 2; x) → 4 / π` as `x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_half_half_two_one :
    Tendsto (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2) (𝓝[<] 1) (𝓝 (4 / Real.pi)) := by
  have h := Real.tendsto_ordinaryHypergeometric_one_left (a := 1 / 2) (b := 1 / 2) (c := 2)
    (fun n ↦ by positivity) (by norm_num)
  rwa [gamma_half_half_two_ratio] at h

/-- Exact algebraic identity `x F(3/2, 3/2; 3; x) = (16 / π) K(√x) - 8 F(1/2, 1/2; 2; x)` on
`[0, 1)`. -/
theorem mul_ordinaryHypergeometric_three_halves_three_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x =
      (16 / Real.pi) * legendreK (Real.sqrt x) -
        8 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x := by
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hs3 := (hasSum_ordinaryHypergeometric_three_halves_three hxabs).mul_left x
  have hs1 := (hasSum_ordinaryHypergeometric_half_half_one hxabs).mul_left 8
  have hs2 := (hasSum_ordinaryHypergeometric_half_half_two hxabs).mul_left 8
  have hdiff : HasSum
      (fun m : ℕ ↦ 8 * (wallisRatio m ^ 2 * x ^ m) -
        8 * ((wallisRatio m ^ 2 / ((m : ℝ) + 1)) * x ^ m))
      (8 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x -
        8 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x) := hs1.sub hs2
  have h0 : (∑ i ∈ range 1, (8 * (wallisRatio i ^ 2 * x ^ i) -
      8 * ((wallisRatio i ^ 2 / ((i : ℝ) + 1)) * x ^ i))) = 0 := by
    simp
  have hshift := (hasSum_nat_add_iff' 1).mpr hdiff
  rw [h0, sub_zero] at hshift
  have heq : x * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x =
      8 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x -
        8 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x := by
    refine hs3.unique (hshift.congr_fun fun n ↦ ?_)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [heq, legendreK_sqrt_eq hx0 hx1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Vanishing of `(1 - x) F(3/2, 3/2; 3; x)` as `x → 1⁻`. -/
theorem tendsto_one_sub_mul_ordinaryHypergeometric_three_halves_three_one :
    Tendsto (fun x : ℝ ↦ (1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x)
      (𝓝[<] 1) (𝓝 0) := by
  have hk_lim : Tendsto (fun x : ℝ ↦ (1 - x) * legendreK (Real.sqrt x)) (𝓝[<] 1) (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
        exact Real.sqrt_lt_sqrt hx.1.le hx.2 |>.trans_eq Real.sqrt_one
    have hcomp := TauCeti.Real.tendsto_one_sub_sq_mul_legendreK_nhdsLT_one.comp hsqrt
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    simp [Real.sq_sqrt hx.1.le]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hf2_lim : Tendsto
      (fun x : ℝ ↦ (1 - x) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
      simpa using hid.const_sub 1
    simpa using hsub.mul tendsto_ordinaryHypergeometric_half_half_two_one
  have htot : Tendsto
      (fun x : ℝ ↦ (16 / Real.pi) * ((1 - x) * legendreK (Real.sqrt x)) -
        8 * ((1 - x) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using (hk_lim.const_mul (16 / Real.pi)).sub (hf2_lim.const_mul 8)
  have hnum : Tendsto
      (fun x : ℝ ↦ (1 - x) * (x * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x))
      (𝓝[<] 1) (𝓝 0) := by
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    rw [mul_ordinaryHypergeometric_three_halves_three_eq hx.1.le hx.2]
    ring
  have hdiv : Tendsto
      (fun x : ℝ ↦ ((1 - x) * (x * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x)) / x)
      (𝓝[<] 1) (𝓝 0) := by
    have hd := hnum.div hid one_ne_zero
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  field_simp

/-- Equation: asymptotic behavior
`F(3/2, 3/2; 3; x) - (8 / π) (4 ln 2 - 4 - ln(1 - x)) → 0` as `x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_three_halves_three_asymptotic :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x -
        (8 / Real.pi) * (4 * Real.log 2 - 4 - Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one
  have hk : Tendsto (fun x : ℝ ↦ legendreK (Real.sqrt x) - Real.log (4 / Real.sqrt (1 - x)))
      (𝓝[<] 1) (𝓝 0) := by
    refine (TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp hsqrt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    simp [Function.comp_apply, Real.sq_sqrt hx.1.le]
  have hlim_num : Tendsto
      (fun x : ℝ ↦ (16 / Real.pi) * (legendreK (Real.sqrt x) - Real.log (4 / Real.sqrt (1 - x))) -
        8 * (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 4 / Real.pi))
      (𝓝[<] 1) (𝓝 0) := by
    have h2 : Tendsto
        (fun x : ℝ ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 4 / Real.pi)
        (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_ordinaryHypergeometric_half_half_two_one.sub
        (tendsto_const_nhds (x := (4 / Real.pi : ℝ)))
    simpa using (hk.const_mul (16 / Real.pi)).sub (h2.const_mul 8)
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto
      (fun x : ℝ ↦ ((16 / Real.pi) * (legendreK (Real.sqrt x) - Real.log (4 / Real.sqrt (1 - x))) -
        8 * (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 4 / Real.pi)) / x)
      (𝓝[<] 1) (𝓝 0) := by
    have hd := hlim_num.div hid one_ne_zero
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  have h2 : Tendsto
      (fun x : ℝ ↦ ((1 - x) / x) * ((8 / Real.pi) * (4 * Real.log 2 - 4 - Real.log (1 - x))))
      (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
      simpa using hid.const_sub 1
    have hlog : Tendsto (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
      have hc := (Real.continuous_mul_log.tendsto 0).comp hsub
      rw [zero_mul] at hc
      exact hc
    have hlin : Tendsto (fun x : ℝ ↦ (1 - x) * (4 * Real.log 2 - 4)) (𝓝[<] 1) (𝓝 0) := by
      simpa using hsub.mul (tendsto_const_nhds (x := (4 * Real.log 2 - 4 : ℝ)))
    have hnum2 : Tendsto
        (fun x : ℝ ↦ (8 / Real.pi) * ((1 - x) * (4 * Real.log 2 - 4) - (1 - x) * Real.log (1 - x)))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using (hlin.sub hlog).const_mul (8 / Real.pi)
    have hdiv2 : Tendsto
        (fun x : ℝ ↦ ((8 / Real.pi) *
          ((1 - x) * (4 * Real.log 2 - 4) - (1 - x) * Real.log (1 - x))) / x)
        (𝓝[<] 1) (𝓝 0) := by
      have hd := hnum2.div hid one_ne_zero
      rw [zero_div] at hd
      exact hd.congr fun _ ↦ rfl
    refine hdiv2.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x _
    ring
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog_eq : Real.log (4 / Real.sqrt (1 - x)) =
      2 * Real.log 2 - (1 / 2) * Real.log (1 - x) := by
    rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr h1x).ne', Real.log_sqrt h1x.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hm := mul_ordinaryHypergeometric_three_halves_three_eq hx.1.le hx.2
  have hF3 : ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x =
      ((16 / Real.pi) * legendreK (Real.sqrt x) -
        8 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x) / x := by
    rw [← hm, mul_div_cancel_left₀ _ hx0]
  rw [hF3, hlog_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end

end Papers.arxiv_2405_19651
