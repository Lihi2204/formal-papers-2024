module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v2),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06029.SchrodingerWell

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Setup for Counterexample to Corollary 2 (`dn_schrodinger`) at $n = 1$

In Section 6 of Alexander Zuyev, Lihong Feng, and Peter Benner
(*Estimates of the Kolmogorov n-width for nonlinear transformations with application to
distributed-parameter control systems*, `Kolmogorov-width-preprint_1_.tex`, `arXiv:2403.06029v2`,
lines 103, 128, 646, 652, 657–664), the index set is $\mathbb{N} = \{1, 2, \dots\}$ and
Corollary 2 (`dn_schrodinger`, Eq. (6.3)) is stated with $\|\mu\|_{L^2(0, 1)}$ in place of the
true operator norm $\|B\| = \|\mu\|_{L^\infty(0, 1)}$.

While `Errata.lean` already refutes Eq. (6.3) with $\|\mu\|_{L^2}$ at `n = 0`
(`corollary2_dn_schrodinger_false_with_L2Norm`), this module constructs a smooth two-bump
counterexample at **`n = 1`** (which belongs to $\mathbb{N} = \{1, 2, \dots\}$!) satisfying all
domain and regularity hypotheses ($\phi_0 \in D(A) = H^2((0, 1); \mathbb{C}) \cap H^1_0((0, 1);
\mathbb{C})$ with $\|\phi_0\|_H = 1$, $\mu \in C^2([0, 1]) \cap D(A)$ with
$\|\mu\|_{L^2(0, 1)} < 1$, and $K = \{u_+, 0, -u_+\} \subseteq L^2(0, T)$ with
$d_1(K)_{L^2(0, T)} = 0$), proving that both the complex and real affine Kolmogorov $1$-widths
$d_1(\mathcal{R}_T(\phi_0))_{\mathbb{C}} \le d_1(\mathcal{R}_T(\phi_0))_{\mathbb{R}}$ strictly
exceed the Corollary 2 upper bound with $\|\mu\|_{L^2(0, 1)}$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_06029

open Filter MeasureTheory Set intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace Topology


section BumpHelpers

private def bumpCube (y : ℝ) : ℝ :=
  (max (1 - y ^ 2) 0) ^ 3

private def bumpCube1 (y : ℝ) : ℝ :=
  -6 * y * (max (1 - y ^ 2) 0) ^ 2

private def bumpCube2 (y : ℝ) : ℝ :=
  6 * (5 * y ^ 2 - 1) * max (1 - y ^ 2) 0

private lemma bumpCube_neg (y : ℝ) : bumpCube (-y) = bumpCube y := by
  simp [bumpCube]

private lemma bumpCube1_neg (y : ℝ) : bumpCube1 (-y) = -bumpCube1 y := by
  simp [bumpCube1]

private lemma bumpCube_nonneg (y : ℝ) : 0 ≤ bumpCube y := by
  unfold bumpCube
  positivity

private lemma bumpCube_le_one (y : ℝ) : bumpCube y ≤ 1 := by
  have hm : max (1 - y ^ 2) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    linarith [sq_nonneg y]
  have hm0 : 0 ≤ max (1 - y ^ 2) 0 := le_max_right _ _
  unfold bumpCube
  calc
    (max (1 - y ^ 2) 0) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hm0 hm 3
    _ = 1 := one_pow 3

private lemma bumpCube_eq_zero_of_one_le {y : ℝ} (hy : 1 ≤ |y|) : bumpCube y = 0 := by
  have hsq : 1 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
  have hle : 1 - y ^ 2 ≤ 0 := by linarith
  simp [bumpCube, max_eq_right hle]

private lemma bumpCube_ge_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    27 / 64 ≤ bumpCube y := by
  have hsq : y ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs y]; nlinarith [abs_nonneg y]
  have hm : 3 / 4 ≤ max (1 - y ^ 2) 0 := le_trans (by linarith) (le_max_left _ _)
  unfold bumpCube
  calc
    (27 / 64 : ℝ) = (3 / 4) ^ 3 := by norm_num
    _ ≤ (max (1 - y ^ 2) 0) ^ 3 := pow_le_pow_left₀ (by norm_num) hm 3

private lemma abs_bumpCube1_le (y : ℝ) : |bumpCube1 y| ≤ 6 := by
  by_cases hy : 1 ≤ |y|
  · have hsq : 1 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have hle : 1 - y ^ 2 ≤ 0 := by linarith
    simp [bumpCube1, max_eq_right hle]
  · push Not at hy
    have hsq : y ^ 2 < 1 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have hm0 : 0 ≤ max (1 - y ^ 2) 0 := le_max_right _ _
    have hm1 : max (1 - y ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg y]) zero_le_one
    have hmsq : (max (1 - y ^ 2) 0) ^ 2 ≤ 1 := by
      calc
        (max (1 - y ^ 2) 0) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hm0 hm1 2
        _ = 1 := one_pow 2
    rw [bumpCube1, abs_mul, abs_mul, abs_neg]
    norm_num
    have hle : |y| * (max (1 - y ^ 2) 0) ^ 2 ≤ 1 * 1 :=
      mul_le_mul hy.le hmsq (sq_nonneg _) zero_le_one
    linarith

private lemma abs_bumpCube2_le (y : ℝ) : |bumpCube2 y| ≤ 30 := by
  by_cases hy : 1 ≤ |y|
  · have hsq : 1 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have hle : 1 - y ^ 2 ≤ 0 := by linarith
    simp [bumpCube2, max_eq_right hle]
  · push Not at hy
    have hsq : y ^ 2 < 1 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have hm0 : 0 ≤ max (1 - y ^ 2) 0 := le_max_right _ _
    have hm1 : max (1 - y ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg y]) zero_le_one
    have h5 : |5 * y ^ 2 - 1| ≤ 5 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg y]
    rw [bumpCube2, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hm0]
    nlinarith [abs_nonneg (5 * y ^ 2 - 1)]

private lemma hasDerivAt_bumpCube_at_one : HasDerivAt bumpCube 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := min 1 (ε / 28)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {h} hh_dist hh_ne ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist ⊢
  have hh1 : |h| < 1 := hh_dist.trans_le (min_le_left _ _)
  have hhε : |h| < ε / 28 := hh_dist.trans_le (min_le_right _ _)
  have hmax : max (1 - (1 + h) ^ 2) 0 ≤ 3 * |h| := by
    refine max_le ?_ (mul_nonneg (by norm_num) (abs_nonneg h))
    have h1 : 1 - (1 + h) ^ 2 = -h * (2 + h) := by ring
    rw [h1]
    have hbd : -h * (2 + h) ≤ |h| * 3 := by
      calc
        -h * (2 + h) ≤ |-h * (2 + h)| := le_abs_self _
        _ = |h| * |2 + h| := by rw [abs_mul, abs_neg]
        _ ≤ |h| * 3 := by
          gcongr
          rw [abs_le]
          constructor <;> linarith [(abs_lt.mp hh1).1, (abs_lt.mp hh1).2]
    linarith
  have hm0 : 0 ≤ max (1 - (1 + h) ^ 2) 0 := le_max_right _ _
  have hpow : (max (1 - (1 + h) ^ 2) 0) ^ 3 ≤ 27 * |h| ^ 3 := by
    calc
      (max (1 - (1 + h) ^ 2) 0) ^ 3 ≤ (3 * |h|) ^ 3 := pow_le_pow_left₀ hm0 hmax 3
      _ = 27 * |h| ^ 3 := by ring
  have hb1 : bumpCube 1 = 0 := by simp [bumpCube]
  have hslope : |h⁻¹ • (bumpCube (1 + h) - bumpCube 1) - 0| ≤ 27 * |h| ^ 2 := by
    rw [sub_zero, hb1, sub_zero, smul_eq_mul, abs_mul, abs_inv,
      abs_of_nonneg (bumpCube_nonneg _)]
    calc
      |h|⁻¹ * bumpCube (1 + h) ≤ |h|⁻¹ * (27 * |h| ^ 3) := by
        gcongr
        exact hpow
      _ = 27 * |h| ^ 2 := by
        have hne : |h| ≠ 0 := abs_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hh_ne)
        field_simp [hne]
  rw [sub_zero] at hslope
  have hh_sq : |h| ^ 2 ≤ |h| := by
    calc
      |h| ^ 2 = |h| * |h| := sq |h|
      _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right hh1.le (abs_nonneg h)
      _ = |h| := one_mul _
  exact hslope.trans_lt (by nlinarith)

private lemma hasDerivAt_bumpCube (y : ℝ) : HasDerivAt bumpCube (bumpCube1 y) y := by
  by_cases hlt : |y| < 1
  · have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : bumpCube =ᶠ[𝓝 y] fun t ↦ (1 - t ^ 2) ^ 3 := by
      filter_upwards [hopen.mem_nhds hlt] with t ht
      have hsq : t ^ 2 < 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      simp [bumpCube, max_eq_left (by linarith : 0 ≤ 1 - t ^ 2)]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 3) (-6 * y * (1 - y ^ 2) ^ 2) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * y) y :=
        (hasDerivAt_const y 1).sub (by simpa using (hasDerivAt_pow 2 y))
      convert h1.pow 3 using 1
      ring
    have hval : bumpCube1 y = -6 * y * (1 - y ^ 2) ^ 2 := by
      have hsq : y ^ 2 < 1 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      simp [bumpCube1, max_eq_left (by linarith : 0 ≤ 1 - y ^ 2)]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · push Not at hlt
    rcases lt_or_eq_of_le hlt with hgt | heq
    · have hopen : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
      have hev : bumpCube =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hgt] with t ht
        exact bumpCube_eq_zero_of_one_le ht.le
      have hsq : 1 < y ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      have hb1 : bumpCube1 y = 0 := by
        simp [bumpCube1, max_eq_right (by linarith : 1 - y ^ 2 ≤ 0)]
      rw [hb1]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    · rcases abs_eq zero_le_one |>.mp heq.symm with rfl | rfl
      · simpa [bumpCube1] using hasDerivAt_bumpCube_at_one
      · have hb1 : HasDerivAt bumpCube 0 (-(-1 : ℝ)) := by
          simpa using hasDerivAt_bumpCube_at_one
        have hcomp := hb1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))
        change HasDerivAt (fun t : ℝ ↦ bumpCube (-t)) (0 * -1) (-1) at hcomp
        have heq_fn : (fun t : ℝ ↦ bumpCube (-t)) = bumpCube := funext bumpCube_neg
        rw [heq_fn] at hcomp
        simpa [bumpCube1] using hcomp

private lemma hasDerivAt_bumpCube1_at_one : HasDerivAt bumpCube1 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := min 1 (ε / 109)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {h} hh_dist hh_ne ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_dist ⊢
  have hh1 : |h| < 1 := hh_dist.trans_le (min_le_left _ _)
  have hhε : |h| < ε / 109 := hh_dist.trans_le (min_le_right _ _)
  have hmax : max (1 - (1 + h) ^ 2) 0 ≤ 3 * |h| := by
    refine max_le ?_ (mul_nonneg (by norm_num) (abs_nonneg h))
    have h1 : 1 - (1 + h) ^ 2 = -h * (2 + h) := by ring
    rw [h1]
    have hbd : -h * (2 + h) ≤ |h| * 3 := by
      calc
        -h * (2 + h) ≤ |-h * (2 + h)| := le_abs_self _
        _ = |h| * |2 + h| := by rw [abs_mul, abs_neg]
        _ ≤ |h| * 3 := by
          gcongr
          rw [abs_le]
          constructor <;> linarith [(abs_lt.mp hh1).1, (abs_lt.mp hh1).2]
    linarith
  have hm0 : 0 ≤ max (1 - (1 + h) ^ 2) 0 := le_max_right _ _
  have h1h : |1 + h| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_lt.mp hh1).1, (abs_lt.mp hh1).2]
  have hb1 : bumpCube1 1 = 0 := by simp [bumpCube1]
  have hslope : |h⁻¹ • (bumpCube1 (1 + h) - bumpCube1 1) - 0| ≤ 108 * |h| := by
    rw [sub_zero, hb1, sub_zero, smul_eq_mul, abs_mul, abs_inv]
    have hbd : |bumpCube1 (1 + h)| ≤ 108 * |h| ^ 2 := by
      rw [bumpCube1, abs_mul, abs_mul, abs_neg]
      norm_num
      have hsq : (max (1 - (1 + h) ^ 2) 0) ^ 2 ≤ (3 * |h|) ^ 2 :=
        pow_le_pow_left₀ hm0 hmax 2
      have hle : |1 + h| * (max (1 - (1 + h) ^ 2) 0) ^ 2 ≤ 2 * (3 * |h|) ^ 2 :=
        mul_le_mul h1h hsq (sq_nonneg _) zero_le_two
      rw [mul_pow, sq_abs] at hle
      linarith
    calc
      |h|⁻¹ * |bumpCube1 (1 + h)| ≤ |h|⁻¹ * (108 * |h| ^ 2) := by
        gcongr
      _ = 108 * |h| := by
        have hne : |h| ≠ 0 := abs_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hh_ne)
        field_simp [hne]
  rw [sub_zero] at hslope
  exact hslope.trans_lt (by nlinarith)

private lemma hasDerivAt_bumpCube1 (y : ℝ) : HasDerivAt bumpCube1 (bumpCube2 y) y := by
  by_cases hlt : |y| < 1
  · have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : bumpCube1 =ᶠ[𝓝 y] fun t ↦ -6 * t * (1 - t ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with t ht
      have hsq : t ^ 2 < 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      simp [bumpCube1, max_eq_left (by linarith : 0 ≤ 1 - t ^ 2)]
    have hd : HasDerivAt (fun t : ℝ ↦ -6 * t * (1 - t ^ 2) ^ 2)
        (6 * (5 * y ^ 2 - 1) * (1 - y ^ 2)) y := by
      have ha : HasDerivAt (fun t : ℝ ↦ -6 * t) (-6 * 1) y :=
        (hasDerivAt_id y).const_mul (-6)
      have hb : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2)
          (2 * (1 - y ^ 2) * (0 - 2 * y)) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * y) y :=
          (hasDerivAt_const y 1).sub (by simpa using (hasDerivAt_pow 2 y))
        convert h1.pow 2 using 1
        norm_num
      convert ha.mul hb using 1
      ring
    have hval : bumpCube2 y = 6 * (5 * y ^ 2 - 1) * (1 - y ^ 2) := by
      have hsq : y ^ 2 < 1 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      simp [bumpCube2, max_eq_left (by linarith : 0 ≤ 1 - y ^ 2)]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · push Not at hlt
    rcases lt_or_eq_of_le hlt with hgt | heq
    · have hopen : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
      have hev : bumpCube1 =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hgt] with t ht
        have hsq : 1 < t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
        simp [bumpCube1, max_eq_right (by linarith : 1 - t ^ 2 ≤ 0)]
      have hsq : 1 < y ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      have hb2 : bumpCube2 y = 0 := by
        simp [bumpCube2, max_eq_right (by linarith : 1 - y ^ 2 ≤ 0)]
      rw [hb2]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    · rcases abs_eq zero_le_one |>.mp heq.symm with rfl | rfl
      · simpa [bumpCube2] using hasDerivAt_bumpCube1_at_one
      · have hb1 : HasDerivAt (-bumpCube1) (-0) (-(-1 : ℝ)) := by
          simpa using hasDerivAt_bumpCube1_at_one.neg
        have hcomp := hb1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))
        change HasDerivAt (fun t : ℝ ↦ -bumpCube1 (-t)) (-0 * -1) (-1) at hcomp
        have heq_fn : (fun t : ℝ ↦ -bumpCube1 (-t)) = bumpCube1 := by
          ext t; simp [bumpCube1_neg]
        rw [heq_fn] at hcomp
        simpa [bumpCube2] using hcomp

private lemma contDiff_bumpCube : ContDiff ℝ 2 bumpCube := by
  have hcont2 : Continuous bumpCube2 := by
    unfold bumpCube2
    fun_prop
  have hderiv1 : deriv bumpCube1 = bumpCube2 := funext fun y ↦ (hasDerivAt_bumpCube1 y).deriv
  have hcd1 : ContDiff ℝ 1 bumpCube1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_bumpCube1 y).differentiableAt, ?_⟩
    rw [hderiv1]
    exact hcont2
  have hderiv0 : deriv bumpCube = bumpCube1 := funext fun y ↦ (hasDerivAt_bumpCube y).deriv
  change ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) bumpCube
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_bumpCube y).differentiableAt, by simp, ?_⟩
  rw [hderiv0]
  exact hcd1

private def bScale : ℝ := 10000

private def bumpLeft (z : ℝ) : ℝ := bumpCube (bScale * (z - 1 / 4))

private def bumpRight (z : ℝ) : ℝ := bumpCube (bScale * (z - 3 / 4))

private lemma contDiff_bumpLeft : ContDiff ℝ 2 bumpLeft := by
  unfold bumpLeft
  exact contDiff_bumpCube.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma contDiff_bumpRight : ContDiff ℝ 2 bumpRight := by
  unfold bumpRight
  exact contDiff_bumpCube.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma continuous_bumpLeft_pow (k : ℕ) : Continuous fun z ↦ bumpLeft z ^ k :=
  (continuous_pow k).comp contDiff_bumpLeft.continuous

private lemma continuous_bumpRight_pow (k : ℕ) : Continuous fun z ↦ bumpRight z ^ k :=
  (continuous_pow k).comp contDiff_bumpRight.continuous

private lemma bumpLeft_one_sub (z : ℝ) : bumpLeft (1 - z) = bumpRight z := by
  rw [bumpLeft, bumpRight, ← bumpCube_neg]
  congr 1
  ring

private lemma bumpLeft_nonneg (z : ℝ) : 0 ≤ bumpLeft z := bumpCube_nonneg _

private lemma bumpRight_nonneg (z : ℝ) : 0 ≤ bumpRight z := bumpCube_nonneg _

private lemma bumpLeft_le_one (z : ℝ) : bumpLeft z ≤ 1 := bumpCube_le_one _

private lemma bumpRight_le_one (z : ℝ) : bumpRight z ≤ 1 := bumpCube_le_one _

private lemma bumpLeft_eq_zero_of_half_le {z : ℝ} (hz : 1 / 2 ≤ z) : bumpLeft z = 0 := by
  refine bumpCube_eq_zero_of_one_le ?_
  rw [bScale]
  have : 1 ≤ 10000 * (z - 1 / 4) := by linarith
  exact this.trans (le_abs_self _)

private lemma bumpRight_eq_zero_of_le_half {z : ℝ} (hz : z ≤ 1 / 2) : bumpRight z = 0 := by
  refine bumpCube_eq_zero_of_one_le ?_
  rw [bScale]
  have : 1 ≤ -(10000 * (z - 3 / 4)) := by linarith
  exact this.trans (neg_le_abs _)

private lemma bumpLeft_mul_bumpRight (z : ℝ) : bumpLeft z * bumpRight z = 0 := by
  rcases le_or_gt z (1 / 2) with hz | hz
  · rw [bumpRight_eq_zero_of_le_half hz, mul_zero]
  · rw [bumpLeft_eq_zero_of_half_le hz.le, zero_mul]

private lemma bumpLeft_eq_zero_of_not_mem {z : ℝ}
    (hz : z ∉ Set.Icc ((1 / 4 : ℝ) - 1 / 10000) (1 / 4 + 1 / 10000)) :
    bumpLeft z = 0 := by
  refine bumpCube_eq_zero_of_one_le ?_
  simp only [Set.mem_Icc, not_and, not_le] at hz
  rw [bScale]
  by_cases hlt : z < 1 / 4 - 1 / 10000
  · exact (by linarith : (1 : ℝ) ≤ -(10000 * (z - 1 / 4))).trans (neg_le_abs _)
  · push Not at hlt
    exact (by linarith [hz hlt] : (1 : ℝ) ≤ 10000 * (z - 1 / 4)).trans (le_abs_self _)

private lemma bumpLeft_zero : bumpLeft 0 = 0 :=
  bumpLeft_eq_zero_of_not_mem (by norm_num)

private lemma bumpLeft_one : bumpLeft 1 = 0 :=
  bumpLeft_eq_zero_of_half_le (by norm_num)

private lemma bumpRight_zero : bumpRight 0 = 0 :=
  bumpRight_eq_zero_of_le_half (by norm_num)

private lemma bumpRight_one : bumpRight 1 = 0 := by
  rw [← bumpLeft_one_sub, sub_self, bumpLeft_zero]

private lemma integral_bumpLeft_pow_eq_bumpRight (k : ℕ) :
    ∫ z in (0 : ℝ)..1, bumpLeft z ^ k = ∫ z in (0 : ℝ)..1, bumpRight z ^ k := by
  have h1 := intervalIntegral.integral_comp_sub_left (fun z ↦ bumpLeft z ^ k) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at h1
  rw [← h1]
  simp [bumpLeft_one_sub]

private lemma integral_bumpLeft_sq_le :
    ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 ≤ 2 / 10000 := by
  let S : Set ℝ := Set.Icc ((1 / 4 : ℝ) - 1 / 10000) (1 / 4 + 1 / 10000)
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1, bumpLeft z ^ 2 ≤ S.indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z _
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have h0 : 0 ≤ bumpLeft z := bumpLeft_nonneg z
      have h1 : bumpLeft z ≤ 1 := bumpLeft_le_one z
      nlinarith
    · rw [Set.indicator_of_notMem hz, bumpLeft_eq_zero_of_not_mem hz]
      norm_num
  have hint1 : IntervalIntegrable (fun z ↦ bumpLeft z ^ 2) volume 0 1 :=
    (continuous_bumpLeft_pow 2).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (S.indicator (fun _ ↦ (1 : ℝ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (by norm_num)).indicator measurableSet_Icc
  have hle := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
  have hind : ∫ z in (0 : ℝ)..1, S.indicator (fun _ ↦ (1 : ℝ)) z = 2 / 10000 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ S = S := by
      refine Set.inter_eq_right.mpr fun z hz ↦ ?_
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Icc]
    have hlen : (1 / 4 + 1 / 10000 - (1 / 4 - 1 / 10000) : ℝ) = 2 / 10000 := by norm_num
    rw [hlen, ENNReal.toReal_ofReal (by norm_num)]
  linarith

private lemma integral_bumpLeft_sq_ge :
    (1 : ℝ) / 100000 ≤ ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 := by
  let a : ℝ := 1 / 4 - 1 / 20000
  let b : ℝ := 1 / 4 + 1 / 20000
  have hab : a ≤ b := by norm_num [a, b]
  have ha0 : 0 ≤ a := by norm_num [a]
  have hb1 : b ≤ 1 := by norm_num [b]
  have hint : IntervalIntegrable (fun z ↦ bumpLeft z ^ 2) volume 0 1 :=
    (continuous_bumpLeft_pow 2).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_interval ha0 hab hb1
    (Filter.Eventually.of_forall fun z ↦ sq_nonneg (bumpLeft z)) hint
  have hpt : ∀ z ∈ Set.Icc a b, (1 : ℝ) / 10 ≤ bumpLeft z ^ 2 := by
    intro z hz
    dsimp [a, b] at hz
    have harg : |bScale * (z - 1 / 4)| ≤ 1 / 2 := by
      rw [bScale, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    have hge : 27 / 64 ≤ bumpLeft z := bumpCube_ge_of_abs_le_half harg
    nlinarith
  have hsub := intervalIntegral.integral_mono_on hab
    (continuous_const.intervalIntegrable a b) (hint.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc ha0 hb1)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
  have hval : (b - a) * ((1 : ℝ) / 10) = 1 / 100000 := by norm_num [a, b]
  exact (hval.symm.trans_le hsub).trans hmono

private lemma integral_bumpLeft_pow6_ge :
    (1 : ℝ) / 3000000 ≤ ∫ z in (0 : ℝ)..1, bumpLeft z ^ 6 := by
  let a : ℝ := 1 / 4 - 1 / 20000
  let b : ℝ := 1 / 4 + 1 / 20000
  have hab : a ≤ b := by norm_num [a, b]
  have ha0 : 0 ≤ a := by norm_num [a]
  have hb1 : b ≤ 1 := by norm_num [b]
  have hint : IntervalIntegrable (fun z ↦ bumpLeft z ^ 6) volume 0 1 :=
    (continuous_bumpLeft_pow 6).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_interval ha0 hab hb1
    (Filter.Eventually.of_forall fun z ↦ by positivity) hint
  have hpt : ∀ z ∈ Set.Icc a b, (1 : ℝ) / 300 ≤ bumpLeft z ^ 6 := by
    intro z hz
    dsimp [a, b] at hz
    have harg : |bScale * (z - 1 / 4)| ≤ 1 / 2 := by
      rw [bScale, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    have hge : (2 : ℝ) / 5 ≤ bumpLeft z :=
      le_trans (by norm_num) (bumpCube_ge_of_abs_le_half harg)
    have hpow : ((2 : ℝ) / 5) ^ 6 ≤ bumpLeft z ^ 6 := pow_le_pow_left₀ (by norm_num) hge 6
    linarith [show (1 : ℝ) / 300 ≤ ((2 : ℝ) / 5) ^ 6 by norm_num]
  have hsub := intervalIntegral.integral_mono_on hab
    (continuous_const.intervalIntegrable a b) (hint.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc ha0 hb1)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
  have hval : (b - a) * ((1 : ℝ) / 300) = 1 / 3000000 := by norm_num [a, b]
  exact (hval.symm.trans_le hsub).trans hmono

private lemma deriv_bumpLeft (z : ℝ) :
    deriv bumpLeft z = bScale * bumpCube1 (bScale * (z - 1 / 4)) := by
  have hd : HasDerivAt bumpLeft (bumpCube1 (bScale * (z - 1 / 4)) * (bScale * 1)) z := by
    unfold bumpLeft
    exact (hasDerivAt_bumpCube _).comp z (((hasDerivAt_id z).sub_const _).const_mul bScale)
  rw [hd.deriv]
  ring

private lemma deriv_bumpRight (z : ℝ) :
    deriv bumpRight z = bScale * bumpCube1 (bScale * (z - 3 / 4)) := by
  have hd : HasDerivAt bumpRight (bumpCube1 (bScale * (z - 3 / 4)) * (bScale * 1)) z := by
    unfold bumpRight
    exact (hasDerivAt_bumpCube _).comp z (((hasDerivAt_id z).sub_const _).const_mul bScale)
  rw [hd.deriv]
  ring

private lemma deriv2_bumpLeft (z : ℝ) :
    deriv^[2] bumpLeft z = bScale ^ 2 * bumpCube2 (bScale * (z - 1 / 4)) := by
  have h1 : deriv bumpLeft = fun y ↦ bScale * bumpCube1 (bScale * (y - 1 / 4)) :=
    funext deriv_bumpLeft
  have hd : HasDerivAt (fun y ↦ bScale * bumpCube1 (bScale * (y - 1 / 4)))
      (bScale * (bumpCube2 (bScale * (z - 1 / 4)) * (bScale * 1))) z :=
    ((hasDerivAt_bumpCube1 _).comp z
      (((hasDerivAt_id z).sub_const _).const_mul bScale)).const_mul bScale
  change deriv (deriv bumpLeft) z = _
  rw [h1, hd.deriv]
  ring

private lemma deriv2_bumpRight (z : ℝ) :
    deriv^[2] bumpRight z = bScale ^ 2 * bumpCube2 (bScale * (z - 3 / 4)) := by
  have h1 : deriv bumpRight = fun y ↦ bScale * bumpCube1 (bScale * (y - 3 / 4)) :=
    funext deriv_bumpRight
  have hd : HasDerivAt (fun y ↦ bScale * bumpCube1 (bScale * (y - 3 / 4)))
      (bScale * (bumpCube2 (bScale * (z - 3 / 4)) * (bScale * 1))) z :=
    ((hasDerivAt_bumpCube1 _).comp z
      (((hasDerivAt_id z).sub_const _).const_mul bScale)).const_mul bScale
  change deriv (deriv bumpRight) z = _
  rw [h1, hd.deriv]
  ring

private lemma abs_deriv_bumpLeft_le (z : ℝ) : |deriv bumpLeft z| ≤ 6 * 10 ^ 4 := by
  rw [deriv_bumpLeft, abs_mul, bScale, abs_of_nonneg (by norm_num)]
  calc
    (10000 : ℝ) * |bumpCube1 (10000 * (z - 1 / 4))| ≤ 10000 * 6 :=
      mul_le_mul_of_nonneg_left (abs_bumpCube1_le _) (by norm_num)
    _ = 6 * 10 ^ 4 := by norm_num

private lemma abs_deriv_bumpRight_le (z : ℝ) : |deriv bumpRight z| ≤ 6 * 10 ^ 4 := by
  rw [deriv_bumpRight, abs_mul, bScale, abs_of_nonneg (by norm_num)]
  calc
    (10000 : ℝ) * |bumpCube1 (10000 * (z - 3 / 4))| ≤ 10000 * 6 :=
      mul_le_mul_of_nonneg_left (abs_bumpCube1_le _) (by norm_num)
    _ = 6 * 10 ^ 4 := by norm_num

private lemma abs_deriv2_bumpLeft_le (z : ℝ) : |deriv^[2] bumpLeft z| ≤ 3 * 10 ^ 9 := by
  rw [deriv2_bumpLeft, abs_mul, bScale, abs_of_nonneg (by norm_num)]
  calc
    (10000 : ℝ) ^ 2 * |bumpCube2 (10000 * (z - 1 / 4))| ≤ 10000 ^ 2 * 30 :=
      mul_le_mul_of_nonneg_left (abs_bumpCube2_le _) (by norm_num)
    _ = 3 * 10 ^ 9 := by norm_num

private lemma abs_deriv2_bumpRight_le (z : ℝ) : |deriv^[2] bumpRight z| ≤ 3 * 10 ^ 9 := by
  rw [deriv2_bumpRight, abs_mul, bScale, abs_of_nonneg (by norm_num)]
  calc
    (10000 : ℝ) ^ 2 * |bumpCube2 (10000 * (z - 3 / 4))| ≤ 10000 ^ 2 * 30 :=
      mul_le_mul_of_nonneg_left (abs_bumpCube2_le _) (by norm_num)
    _ = 3 * 10 ^ 9 := by norm_num

end BumpHelpers

section CounterexampleN1Setup

private def errataN1PhiRawFun (z : ℝ) : ℂ :=
  ((bumpLeft z + bumpRight z : ℝ) : ℂ)

/-- Smooth antisymmetric two-bump potential $\mu \in C^2(\mathbb{R})$ vanishing on
$(-\infty, 0] \cup [1, \infty)$ with $\|\mu\|_{L^2(0, 1)} \le 4/5 < 1$ and
$\|\mu\|_{L^\infty(0, 1)} = 40$. -/
def errataN1Mu (z : ℝ) : ℂ :=
  ((40 * (bumpLeft z - bumpRight z) : ℝ) : ℂ)

private lemma contDiff_errataN1PhiRawFun : ContDiff ℝ 2 errataN1PhiRawFun := by
  have h : ContDiff ℝ 2 (fun z ↦ bumpLeft z + bumpRight z) :=
    contDiff_bumpLeft.add contDiff_bumpRight
  exact Complex.ofRealCLM.contDiff.comp h

theorem contDiff_errataN1Mu : ContDiff ℝ 2 errataN1Mu := by
  have h : ContDiff ℝ 2 (fun z ↦ 40 * (bumpLeft z - bumpRight z)) :=
    contDiff_const.mul (contDiff_bumpLeft.sub contDiff_bumpRight)
  exact Complex.ofRealCLM.contDiff.comp h

theorem errataN1Mu_boundary : errataN1Mu 0 = 0 ∧ errataN1Mu 1 = 0 := by
  simp [errataN1Mu, bumpLeft_zero, bumpLeft_one, bumpRight_zero, bumpRight_one]

private lemma memLp_two_Ioo_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  exact (memLp_top_Ioo_of_continuousOn hf.continuousOn).mono_exponent (by norm_num)

private lemma memLp_errataN1PhiRawFun :
    MemLp errataN1PhiRawFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_two_Ioo_of_continuous contDiff_errataN1PhiRawFun.continuous

lemma memLp_errataN1Mu_two :
    MemLp errataN1Mu 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_two_Ioo_of_continuous contDiff_errataN1Mu.continuous

theorem memLp_errataN1Mu_top :
    MemLp errataN1Mu ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_top_Ioo_of_continuousOn contDiff_errataN1Mu.continuous.continuousOn

private def errataN1PhiRaw : SchrodingerState :=
  memLp_errataN1PhiRawFun.toLp errataN1PhiRawFun

private lemma norm_errataN1PhiRaw_sq :
    ‖errataN1PhiRaw‖ ^ 2 = 2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 := by
  have hae : (fun z ↦ ⟪(errataN1PhiRaw : ℝ → ℂ) z, (errataN1PhiRaw : ℝ → ℂ) z⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ (((bumpLeft z ^ 2 + bumpRight z ^ 2 : ℝ)) : ℂ) := by
    filter_upwards [memLp_errataN1PhiRawFun.coeFn_toLp] with z hz
    dsimp only [errataN1PhiRaw]
    rw [hz, errataN1PhiRawFun, RCLike.inner_apply]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hmul := bumpLeft_mul_bumpRight z
    linarith [show (bumpLeft z + bumpRight z) * (bumpLeft z + bumpRight z) =
      bumpLeft z ^ 2 + bumpRight z ^ 2 + 2 * (bumpLeft z * bumpRight z) by ring]
  have hint : ∫ z in (0 : ℝ)..1, (bumpLeft z ^ 2 + bumpRight z ^ 2) =
      2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 := by
    rw [intervalIntegral.integral_add
      ((continuous_bumpLeft_pow 2).intervalIntegrable 0 1)
      ((continuous_bumpRight_pow 2).intervalIntegrable 0 1),
      ← integral_bumpLeft_pow_eq_bumpRight 2]
    ring
  have hc : ⟪errataN1PhiRaw, errataN1PhiRaw⟫_ℂ =
      ((2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal, hint]
  have hre := congrArg Complex.re hc
  rw [← RCLike.re_to_complex, @inner_self_eq_norm_sq ℂ, Complex.ofReal_re] at hre
  exact hre

private lemma norm_errataN1PhiRaw_pos : 0 < ‖errataN1PhiRaw‖ := by
  have hsq : 1 / 50000 ≤ ‖errataN1PhiRaw‖ ^ 2 := by
    rw [norm_errataN1PhiRaw_sq]
    linarith [integral_bumpLeft_sq_ge]
  nlinarith [norm_nonneg errataN1PhiRaw]

private lemma inv_norm_errataN1PhiRaw_le : ‖errataN1PhiRaw‖⁻¹ ≤ 300 := by
  have hpos := norm_errataN1PhiRaw_pos
  have hsq : 1 / 50000 ≤ ‖errataN1PhiRaw‖ ^ 2 := by
    rw [norm_errataN1PhiRaw_sq]
    linarith [integral_bumpLeft_sq_ge]
  have h1 : 1 / 300 ≤ ‖errataN1PhiRaw‖ := by nlinarith [norm_nonneg errataN1PhiRaw]
  exact (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith)

lemma norm_errataN1Mu_L2_lt_one :
    0 < ‖memLp_errataN1Mu_two.toLp errataN1Mu‖ ∧
      ‖memLp_errataN1Mu_two.toLp errataN1Mu‖ ≤ 4 / 5 := by
  have hsq : ‖memLp_errataN1Mu_two.toLp errataN1Mu‖ ^ 2 =
      3200 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 := by
    have hae : (fun z ↦ ⟪(memLp_errataN1Mu_two.toLp errataN1Mu : ℝ → ℂ) z,
        (memLp_errataN1Mu_two.toLp errataN1Mu : ℝ → ℂ) z⟫_ℂ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun z ↦ (((1600 * (bumpLeft z ^ 2 + bumpRight z ^ 2) : ℝ)) : ℂ) := by
      filter_upwards [memLp_errataN1Mu_two.coeFn_toLp] with z hz
      rw [hz, errataN1Mu, RCLike.inner_apply]
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hmul := bumpLeft_mul_bumpRight z
      linarith [show 40 * (bumpLeft z - bumpRight z) * (40 * (bumpLeft z - bumpRight z)) =
        1600 * (bumpLeft z ^ 2 + bumpRight z ^ 2) - 3200 * (bumpLeft z * bumpRight z) by ring]
    have hint : ∫ z in (0 : ℝ)..1, 1600 * (bumpLeft z ^ 2 + bumpRight z ^ 2) =
        3200 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((continuous_bumpLeft_pow 2).intervalIntegrable 0 1)
          ((continuous_bumpRight_pow 2).intervalIntegrable 0 1),
        ← integral_bumpLeft_pow_eq_bumpRight 2]
      ring
    have hc : ⟪memLp_errataN1Mu_two.toLp errataN1Mu, memLp_errataN1Mu_two.toLp errataN1Mu⟫_ℂ =
        ((3200 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def, integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal, hint]
    have hre := congrArg Complex.re hc
    rw [← RCLike.re_to_complex, @inner_self_eq_norm_sq ℂ, Complex.ofReal_re] at hre
    exact hre
  have hge : 16 / 500 ≤ ‖memLp_errataN1Mu_two.toLp errataN1Mu‖ ^ 2 := by
    rw [hsq]; linarith [integral_bumpLeft_sq_ge]
  have hle : ‖memLp_errataN1Mu_two.toLp errataN1Mu‖ ^ 2 ≤ 16 / 25 := by
    rw [hsq]; linarith [integral_bumpLeft_sq_le]
  constructor
  · nlinarith [norm_nonneg (memLp_errataN1Mu_two.toLp errataN1Mu)]
  · nlinarith [norm_nonneg (memLp_errataN1Mu_two.toLp errataN1Mu)]

/-- Unit-norm smooth two-bump initial state
$\phi_0 \in D(A) = H^2((0, 1); \mathbb{C}) \cap H^1_0((0, 1); \mathbb{C})$ for the $n = 1$
Corollary 2 counterexample. -/
def errataN1Phi0 : SchrodingerState :=
  (‖errataN1PhiRaw‖⁻¹ : ℝ) • errataN1PhiRaw

lemma norm_errataN1Phi0 : ‖errataN1Phi0‖ = 1 := by
  rw [errataN1Phi0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ norm_errataN1PhiRaw_pos.ne']

private def errataN1CtrlC : SchrodingerState →L[ℂ] SchrodingerState :=
  schrodingerControlOp errataN1Mu memLp_errataN1Mu_top

/-- Real-linear control operator $B\phi = i \mu \phi$ on `SchrodingerState` induced by
`errataN1Mu`. -/
def errataN1CtrlR : SchrodingerState →L[ℝ] SchrodingerState :=
  errataN1CtrlC.restrictScalars ℝ

theorem errataN1CtrlR_eq :
    errataN1CtrlR = (schrodingerControlOp errataN1Mu memLp_errataN1Mu_top).restrictScalars ℝ := by
  rw [errataN1CtrlR, errataN1CtrlC]

theorem errataN1CtrlR_coeFn (φ : SchrodingerState) :
    (errataN1CtrlR φ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ Complex.I * errataN1Mu z * (φ : ℝ → ℂ) z := by
  simpa [errataN1CtrlR, errataN1CtrlC] using
    schrodingerControlOp_coeFn errataN1Mu memLp_errataN1Mu_top φ

private lemma norm_errataN1Mu_le (z : ℝ) : ‖errataN1Mu z‖ ≤ 40 := by
  rw [errataN1Mu, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
  have hbd : |bumpLeft z - bumpRight z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [bumpLeft_nonneg z, bumpLeft_le_one z,
      bumpRight_nonneg z, bumpRight_le_one z]
  linarith

lemma norm_errataN1CtrlR_le : ‖errataN1CtrlR‖ ≤ 40 := by
  rw [errataN1CtrlR, ContinuousLinearMap.norm_restrictScalars, errataN1CtrlC]
  refine (norm_schrodingerControlOp_le errataN1Mu memLp_errataN1Mu_top).trans ?_
  rw [MeasureTheory.toReal_eLpNorm_top_Ioo_eq_sSup_of_continuousOn zero_lt_one
    contDiff_errataN1Mu.continuous.continuousOn]
  refine csSup_le ⟨‖errataN1Mu 0‖, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_errataN1Mu_le z

private lemma norm_toLp_le_of_forall_norm_le {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖g z‖ ≤ C) :
    ‖(memLp_two_Ioo_of_continuous hg).toLp g‖ ≤ C := by
  let mg := memLp_two_Ioo_of_continuous hg
  have hsq : ‖mg.toLp g‖ ^ 2 ≤ C ^ 2 := by
    have hae : (fun z ↦ ⟪(mg.toLp g : ℝ → ℂ) z, (mg.toLp g : ℝ → ℂ) z⟫_ℂ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun z ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [mg.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
    have hre : ‖mg.toLp g‖ ^ 2 = ∫ z in (0 : ℝ)..1, ‖g z‖ ^ 2 := by
      have hc : ⟪mg.toLp g, mg.toLp g⟫_ℂ = ((∫ z in (0 : ℝ)..1, ‖g z‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def, integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
      have hre' := congrArg Complex.re hc
      rw [← RCLike.re_to_complex, @inner_self_eq_norm_sq ℂ, Complex.ofReal_re] at hre'
      exact hre'
    rw [hre]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hg.norm.pow 2).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      fun z hz ↦ pow_le_pow_left₀ (norm_nonneg _) (hle z hz) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    exact hmono
  nlinarith [norm_nonneg (mg.toLp g)]

lemma norm_schrodingerGroup_sub_le {φ : SchrodingerState} (hφ : IsSchrodingerDomain φ)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖schrodingerGroup s φ - φ‖ ≤ s * ‖schrodingerDiffOp ⟨φ, hφ⟩‖ := by
  have hd_all : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ schrodingerGroup r φ)
      (schrodingerGroup t (schrodingerDiffOp ⟨φ, hφ⟩)) t := by
    intro t
    have h0 : Tendsto (fun s : ℝ ↦ s⁻¹ • (schrodingerGroup s φ - φ))
        (𝓝[≠] 0) (𝓝 (schrodingerDiffOp ⟨φ, hφ⟩)) := by
      simpa [zero_add, schrodingerGroup_apply, schrodingerUnitary_zero] using
        hasDerivAt_iff_tendsto_slope_zero.mp
          (hasDerivAt_schrodingerGroup_of_isSchrodingerDomain hφ)
    have hcongr : (fun s : ℝ ↦ s⁻¹ • (schrodingerGroup (t + s) φ - schrodingerGroup t φ)) =
        fun s : ℝ ↦ schrodingerGroup t (s⁻¹ • (schrodingerGroup s φ - φ)) := by
      funext s
      have hadd : schrodingerGroup (t + s) φ = schrodingerGroup t (schrodingerGroup s φ) := by
        change schrodingerGroup (t + s) φ = (schrodingerGroup t).comp (schrodingerGroup s) φ
        rw [← schrodingerGroup.map_add]
      rw [hadd, ← map_sub, ← map_smul]
    rw [hasDerivAt_iff_tendsto_slope_zero, hcongr]
    exact ((schrodingerGroup t).continuous.tendsto _).comp h0
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun r : ℝ ↦ schrodingerGroup r φ)
    (C := ‖schrodingerDiffOp ⟨φ, hφ⟩‖)
    (fun t _ ↦ (hd_all t).differentiableAt)
    (fun t _ ↦ by
      rw [(hd_all t).deriv, schrodingerGroup_apply, norm_schrodingerUnitary_apply])
    convex_univ (Set.mem_univ 0) (Set.mem_univ s)
  have hz : schrodingerGroup 0 φ = φ := by
    rw [schrodingerGroup_apply, schrodingerUnitary_zero, ContinuousLinearMap.id_apply]
  rw [hz, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs, mul_comm] at hmvt
  exact hmvt

private lemma domain_and_deriv_bound_of_real_C2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {c : ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hf2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv^[2] f z| ≤ M)
    (hMC : ‖c‖ * M ≤ 10 ^ 18) :
    let g : ℝ → ℂ := fun z ↦ c * (f z : ℂ)
    ∃ (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (hdom : IsSchrodingerDomain (hg.toLp g)),
      ‖schrodingerDiffOp ⟨hg.toLp g, hdom⟩‖ ≤ 10 ^ 18 := by
  intro g
  have hcd : ContDiff ℝ 2 g :=
    (ContinuousLinearMap.mul ℝ ℂ c).contDiff.comp (Complex.ofRealCLM.contDiff.comp hf)
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg1 : g 1 = 0 := by simp [g, hf1]
  obtain ⟨hg_mem, hdom, hdiff⟩ := isSchrodingerDomain_of_contDiffOn hcd.contDiffOn hg0 hg1
  refine ⟨hg_mem, hdom, ?_⟩
  let d2g : ℝ → ℂ := fun z ↦ Complex.I * (c * ((deriv^[2] f z : ℝ) : ℂ))
  have hd2_cont : Continuous d2g := by
    have hcont2 : Continuous (deriv^[2] f) := by
      change Continuous (deriv (deriv f))
      exact hf.deriv'.continuous_deriv_one
    exact continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp hcont2))
  have hd2_mem : MemLp d2g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_two_Ioo_of_continuous hd2_cont
  have hae : (schrodingerDiffOp ⟨hg_mem.toLp g, hdom⟩ : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] (hd2_mem.toLp d2g : ℝ → ℂ) := by
    filter_upwards [hdiff, hd2_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with z hz hdz hmem_z
    rw [hz, hdz]
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd.contDiffAt (Set.Ioo_subset_Icc_self hmem_z),
      iteratedDeriv_eq_iterate]
    have hd1 : deriv g = fun y ↦ c * ((deriv f y : ℝ) : ℂ) := by
      ext y
      have hdy : HasDerivAt f (deriv f y) y :=
        (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hdg : HasDerivAt g (c * ((deriv f y : ℝ) : ℂ)) y := by
        simpa [g] using (hdy.ofReal_comp).const_mul c
      exact hdg.deriv
    have hd2 : deriv (deriv g) z = c * ((deriv (deriv f) z : ℝ) : ℂ) := by
      have hdf1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
      have hdy : HasDerivAt (deriv f) (deriv (deriv f) z) z := hdf1.differentiableAt.hasDerivAt
      have hdg : HasDerivAt (fun y ↦ c * ((deriv f y : ℝ) : ℂ))
          (c * ((deriv (deriv f) z : ℝ) : ℂ)) z :=
        (hdy.ofReal_comp).const_mul c
      rw [hd1]
      exact hdg.deriv
    change Complex.I * deriv (deriv g) z = d2g z
    rw [hd2]
    rfl
  rw [Lp.ext hae]
  refine (le_trans (le_of_eq ?_) (norm_toLp_le_of_forall_norm_le hd2_cont (by positivity) ?_))
  · rfl
  · intro z hz
    dsimp [d2g]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf2 z hz) (norm_nonneg _)).trans hMC

private lemma deriv2_sq_le {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {M0 M1 M2 : ℝ}
    (h0 : ∀ z, |u z| ≤ M0) (h1 : ∀ z, |deriv u z| ≤ M1) (h2 : ∀ z, |deriv^[2] u z| ≤ M2)
    (z : ℝ) :
    |deriv^[2] (fun y ↦ u y ^ 2) z| ≤ 2 * M1 ^ 2 + 2 * M0 * M2 := by
  have hd1 : deriv (fun y ↦ u y ^ 2) = fun y ↦ 2 * u y * deriv u y := by
    ext y
    have hy : HasDerivAt u (deriv u y) y :=
      (hu.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hsq : HasDerivAt (fun t ↦ u t ^ 2) (2 * u y * deriv u y) y := by
      convert hy.pow 2 using 1
      ring
    exact hsq.deriv
  have hd2 : HasDerivAt (fun y ↦ 2 * u y * deriv u y)
      (2 * deriv u z * deriv u z + 2 * u z * deriv (deriv u) z) z := by
    have hdu : HasDerivAt u (deriv u z) z :=
      (hu.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd2u : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
      hu.differentiable_deriv_two.differentiableAt.hasDerivAt
    convert ((hdu.const_mul 2).mul hd2u) using 1
  change |deriv (deriv (fun y ↦ u y ^ 2)) z| ≤ _
  rw [hd1, hd2.deriv]
  have h0z := h0 z
  have h1z := h1 z
  have h2z : |deriv (deriv u) z| ≤ M2 := h2 z
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans h0z
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans h1z
  calc
    |2 * deriv u z * deriv u z + 2 * u z * deriv (deriv u) z| ≤
        |2 * deriv u z * deriv u z| + |2 * u z * deriv (deriv u) z| := abs_add_le _ _
    _ = 2 * |deriv u z| ^ 2 + 2 * |u z| * |deriv (deriv u) z| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
        ring
    _ ≤ 2 * M1 ^ 2 + 2 * M0 * M2 := by gcongr

private lemma deriv2_cube_le {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {M0 M1 M2 : ℝ}
    (h0 : ∀ z, |u z| ≤ M0) (h1 : ∀ z, |deriv u z| ≤ M1) (h2 : ∀ z, |deriv^[2] u z| ≤ M2)
    (z : ℝ) :
    |deriv^[2] (fun y ↦ u y ^ 3) z| ≤ 6 * M0 * M1 ^ 2 + 3 * M0 ^ 2 * M2 := by
  have hd1 : deriv (fun y ↦ u y ^ 3) = fun y ↦ 3 * u y ^ 2 * deriv u y := by
    ext y
    have hy : HasDerivAt u (deriv u y) y :=
      (hu.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hcb : HasDerivAt (fun t ↦ u t ^ 3) (3 * u y ^ 2 * deriv u y) y := by
      convert hy.pow 3 using 1
    exact hcb.deriv
  have hd2 : HasDerivAt (fun y ↦ 3 * u y ^ 2 * deriv u y)
      (6 * u z * deriv u z ^ 2 + 3 * u z ^ 2 * deriv (deriv u) z) z := by
    have hdu : HasDerivAt u (deriv u z) z :=
      (hu.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd2u : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
      hu.differentiable_deriv_two.differentiableAt.hasDerivAt
    have hsq : HasDerivAt (fun y ↦ 3 * u y ^ 2) (6 * u z * deriv u z) z := by
      convert (hdu.pow 2).const_mul 3 using 1
      ring
    convert hsq.mul hd2u using 1
    ring
  change |deriv (deriv (fun y ↦ u y ^ 3)) z| ≤ _
  rw [hd1, hd2.deriv]
  have h0z := h0 z
  have h1z := h1 z
  have h2z : |deriv (deriv u) z| ≤ M2 := h2 z
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans h0z
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans h1z
  calc
    |6 * u z * deriv u z ^ 2 + 3 * u z ^ 2 * deriv (deriv u) z| ≤
        |6 * u z * deriv u z ^ 2| + |3 * u z ^ 2 * deriv (deriv u) z| := abs_add_le _ _
    _ = 6 * |u z| * |deriv u z| ^ 2 + 3 * |u z| ^ 2 * |deriv (deriv u) z| := by
        simp only [abs_mul, abs_pow]
        norm_num
    _ ≤ 6 * M0 * M1 ^ 2 + 3 * M0 ^ 2 * M2 := by gcongr

private lemma abs_bumpLeft_le (z : ℝ) : |bumpLeft z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [bumpLeft_nonneg z], bumpLeft_le_one z⟩

private lemma abs_bumpRight_le (z : ℝ) : |bumpRight z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [bumpRight_nonneg z], bumpRight_le_one z⟩

lemma errataN1Phi0_domain_and_bound :
    ∃ hφ : IsSchrodingerDomain errataN1Phi0,
      ‖schrodingerDiffOp ⟨errataN1Phi0, hφ⟩‖ ≤ 10 ^ 18 := by
  let f : ℝ → ℝ := fun z ↦ bumpLeft z + bumpRight z
  have hf : ContDiff ℝ 2 f := contDiff_bumpLeft.add contDiff_bumpRight
  have hf0 : f 0 = 0 := by simp [f, bumpLeft_zero, bumpRight_zero]
  have hf1 : f 1 = 0 := by simp [f, bumpLeft_one, bumpRight_one]
  have hf2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv^[2] f z| ≤ 6 * 10 ^ 9 := by
    intro z _
    have hd1 : deriv f = fun y ↦ deriv bumpLeft y + deriv bumpRight y := by
      ext y
      exact deriv_add (contDiff_bumpLeft.differentiable (by norm_num)).differentiableAt
        (contDiff_bumpRight.differentiable (by norm_num)).differentiableAt
    have hd2 : deriv^[2] f z = deriv^[2] bumpLeft z + deriv^[2] bumpRight z := by
      change deriv (deriv f) z = deriv (deriv bumpLeft) z + deriv (deriv bumpRight) z
      rw [hd1]
      exact deriv_add contDiff_bumpLeft.differentiable_deriv_two.differentiableAt
        contDiff_bumpRight.differentiable_deriv_two.differentiableAt
    rw [hd2]
    exact (abs_add_le _ _).trans (by linarith [abs_deriv2_bumpLeft_le z, abs_deriv2_bumpRight_le z])
  have hc : ‖((‖errataN1PhiRaw‖⁻¹ : ℝ) : ℂ)‖ ≤ 300 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_norm_errataN1PhiRaw_le
  have hMC : ‖((‖errataN1PhiRaw‖⁻¹ : ℝ) : ℂ)‖ * (6 * 10 ^ 9) ≤ 10 ^ 18 := by nlinarith
  obtain ⟨hg, hdom, hbd⟩ := domain_and_deriv_bound_of_real_C2 hf hf0 hf1 (by positivity) hf2 hMC
  have heq : hg.toLp (fun z ↦ ((‖errataN1PhiRaw‖⁻¹ : ℝ) : ℂ) * (f z : ℂ)) = errataN1Phi0 := by
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, Lp.coeFn_smul ‖errataN1PhiRaw‖⁻¹ errataN1PhiRaw,
      memLp_errataN1PhiRawFun.coeFn_toLp] with z hz1 hz2 hz3
    rw [errataN1Phi0, hz1, hz2, Pi.smul_apply, Complex.real_smul]
    dsimp only [errataN1PhiRaw]
    rw [hz3]
    rfl
  refine ⟨heq ▸ hdom, le_trans (le_of_eq ?_) hbd⟩
  exact congrArg (fun x : { ψ // IsSchrodingerDomain ψ } ↦ ‖schrodingerDiffOp x‖)
    (Subtype.ext heq.symm)

private lemma errataN1Ctrl_phi0_coeFn :
    (errataN1CtrlR errataN1Phi0 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ (Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
        ((bumpLeft z ^ 2 - bumpRight z ^ 2 : ℝ) : ℂ) := by
  have h1 := schrodingerControlOp_coeFn errataN1Mu memLp_errataN1Mu_top errataN1Phi0
  filter_upwards [h1, Lp.coeFn_smul ‖errataN1PhiRaw‖⁻¹ errataN1PhiRaw,
    memLp_errataN1PhiRawFun.coeFn_toLp] with z hz1 hz2 hz3
  change (errataN1CtrlC errataN1Phi0 : ℝ → ℂ) z = _
  rw [errataN1CtrlC, hz1, errataN1Phi0, hz2, Pi.smul_apply, Complex.real_smul]
  dsimp only [errataN1PhiRaw]
  rw [hz3, errataN1PhiRawFun, errataN1Mu]
  have hmul : bumpLeft z * bumpRight z = 0 := bumpLeft_mul_bumpRight z
  push_cast
  have halg : ((bumpLeft z : ℂ) - (bumpRight z : ℂ)) * ((bumpLeft z : ℂ) + (bumpRight z : ℂ)) =
      ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) := by
    ring
  calc
    Complex.I * (40 * ((bumpLeft z : ℂ) - (bumpRight z : ℂ))) *
        ((‖errataN1PhiRaw‖⁻¹ : ℂ) * ((bumpLeft z : ℂ) + (bumpRight z : ℂ))) =
        (Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
          (((bumpLeft z : ℂ) - (bumpRight z : ℂ)) * ((bumpLeft z : ℂ) + (bumpRight z : ℂ))) := by
      ring
    _ = (Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
          ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) := by rw [halg]

private lemma errataN1Ctrl2_phi0_coeFn :
    (errataN1CtrlR (errataN1CtrlR errataN1Phi0) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ (-(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
        ((bumpLeft z ^ 3 + bumpRight z ^ 3 : ℝ) : ℂ) := by
  have h1 := schrodingerControlOp_coeFn errataN1Mu memLp_errataN1Mu_top (errataN1CtrlR errataN1Phi0)
  filter_upwards [h1, errataN1Ctrl_phi0_coeFn] with z hz1 hz2
  change (errataN1CtrlC (errataN1CtrlR errataN1Phi0) : ℝ → ℂ) z = _
  rw [errataN1CtrlC, hz1, hz2, errataN1Mu]
  have hmul : (bumpLeft z : ℂ) * (bumpRight z : ℂ) = 0 := by
    exact_mod_cast bumpLeft_mul_bumpRight z
  have halg : ((bumpLeft z : ℂ) - (bumpRight z : ℂ)) *
      ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) =
      (bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3 := by
    calc
      ((bumpLeft z : ℂ) - (bumpRight z : ℂ)) *
          ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) =
          (bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3 -
            (bumpLeft z : ℂ) * (bumpRight z : ℂ) * ((bumpLeft z : ℂ) + (bumpRight z : ℂ)) := by
        ring
      _ = (bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3 := by rw [hmul]; ring
  push_cast
  calc
    Complex.I * (40 * ((bumpLeft z : ℂ) - (bumpRight z : ℂ))) *
        ((Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
          ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2)) =
        ((Complex.I * Complex.I) * (40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
          (((bumpLeft z : ℂ) - (bumpRight z : ℂ)) *
            ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2)) := by ring
    _ = (-(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
          ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) := by
        rw [Complex.I_mul_I, halg]; ring

lemma errataN1Ctrl_phi0_domain_and_bound :
    ∃ h1 : IsSchrodingerDomain (errataN1CtrlR errataN1Phi0),
      ‖schrodingerDiffOp ⟨errataN1CtrlR errataN1Phi0, h1⟩‖ ≤ 10 ^ 18 := by
  let f : ℝ → ℝ := fun z ↦ bumpLeft z ^ 2 - bumpRight z ^ 2
  have hf : ContDiff ℝ 2 f := (contDiff_bumpLeft.pow 2).sub (contDiff_bumpRight.pow 2)
  have hf0 : f 0 = 0 := by simp [f, bumpLeft_zero, bumpRight_zero]
  have hf1 : f 1 = 0 := by simp [f, bumpLeft_one, bumpRight_one]
  have hf2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv^[2] f z| ≤ 4 * 10 ^ 10 := by
    intro z _
    have hL2 := ContDiff.pow contDiff_bumpLeft 2
    have hR2 := ContDiff.pow contDiff_bumpRight 2
    have hd1 : deriv f =
        fun y ↦ deriv (fun t ↦ bumpLeft t ^ 2) y - deriv (fun t ↦ bumpRight t ^ 2) y := by
      ext y
      exact deriv_sub (hL2.differentiable (by norm_num)).differentiableAt
        (hR2.differentiable (by norm_num)).differentiableAt
    have hd2 : deriv^[2] f z =
        deriv^[2] (fun t ↦ bumpLeft t ^ 2) z - deriv^[2] (fun t ↦ bumpRight t ^ 2) z := by
      change deriv (deriv f) z =
        deriv (deriv (fun t ↦ bumpLeft t ^ 2)) z - deriv (deriv (fun t ↦ bumpRight t ^ 2)) z
      rw [hd1]
      exact deriv_sub hL2.differentiable_deriv_two.differentiableAt
        hR2.differentiable_deriv_two.differentiableAt
    have hbL := deriv2_sq_le contDiff_bumpLeft abs_bumpLeft_le abs_deriv_bumpLeft_le
      abs_deriv2_bumpLeft_le z
    have hbR := deriv2_sq_le contDiff_bumpRight abs_bumpRight_le abs_deriv_bumpRight_le
      abs_deriv2_bumpRight_le z
    rw [hd2]
    exact (abs_sub _ _).trans (by linarith)
  let c : ℂ := Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)
  have hc : ‖c‖ ≤ 12000 := by
    dsimp [c]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    linarith [inv_norm_errataN1PhiRaw_le]
  have hMC : ‖c‖ * (4 * 10 ^ 10) ≤ 10 ^ 18 := by nlinarith
  obtain ⟨hg, hdom, hbd⟩ := domain_and_deriv_bound_of_real_C2 hf hf0 hf1 (by positivity) hf2 hMC
  have heq : hg.toLp (fun z ↦ c * (f z : ℂ)) = errataN1CtrlR errataN1Phi0 := by
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, errataN1Ctrl_phi0_coeFn] with z hz1 hz2
    rw [hz1, hz2]
  refine ⟨heq ▸ hdom, le_trans (le_of_eq ?_) hbd⟩
  exact congrArg (fun x : { ψ // IsSchrodingerDomain ψ } ↦ ‖schrodingerDiffOp x‖)
    (Subtype.ext heq.symm)

lemma errataN1Ctrl2_phi0_domain_and_bound :
    ∃ h2 : IsSchrodingerDomain (errataN1CtrlR (errataN1CtrlR errataN1Phi0)),
      ‖schrodingerDiffOp ⟨errataN1CtrlR (errataN1CtrlR errataN1Phi0), h2⟩‖ ≤ 10 ^ 18 := by
  let f : ℝ → ℝ := fun z ↦ bumpLeft z ^ 3 + bumpRight z ^ 3
  have hf : ContDiff ℝ 2 f := (contDiff_bumpLeft.pow 3).add (contDiff_bumpRight.pow 3)
  have hf0 : f 0 = 0 := by simp [f, bumpLeft_zero, bumpRight_zero]
  have hf1 : f 1 = 0 := by simp [f, bumpLeft_one, bumpRight_one]
  have hf2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv^[2] f z| ≤ 8 * 10 ^ 10 := by
    intro z _
    have hL3 := ContDiff.pow contDiff_bumpLeft 3
    have hR3 := ContDiff.pow contDiff_bumpRight 3
    have hd1 : deriv f =
        fun y ↦ deriv (fun t ↦ bumpLeft t ^ 3) y + deriv (fun t ↦ bumpRight t ^ 3) y := by
      ext y
      exact deriv_add (hL3.differentiable (by norm_num)).differentiableAt
        (hR3.differentiable (by norm_num)).differentiableAt
    have hd2 : deriv^[2] f z =
        deriv^[2] (fun t ↦ bumpLeft t ^ 3) z + deriv^[2] (fun t ↦ bumpRight t ^ 3) z := by
      change deriv (deriv f) z =
        deriv (deriv (fun t ↦ bumpLeft t ^ 3)) z + deriv (deriv (fun t ↦ bumpRight t ^ 3)) z
      rw [hd1]
      exact deriv_add hL3.differentiable_deriv_two.differentiableAt
        hR3.differentiable_deriv_two.differentiableAt
    have hbL := deriv2_cube_le contDiff_bumpLeft abs_bumpLeft_le abs_deriv_bumpLeft_le
      abs_deriv2_bumpLeft_le z
    have hbR := deriv2_cube_le contDiff_bumpRight abs_bumpRight_le abs_deriv_bumpRight_le
      abs_deriv2_bumpRight_le z
    rw [hd2]
    exact (abs_add_le _ _).trans (by linarith)
  let c : ℂ := -(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)
  have hc : ‖c‖ ≤ 480000 := by
    dsimp [c]
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    linarith [inv_norm_errataN1PhiRaw_le]
  have hMC : ‖c‖ * (8 * 10 ^ 10) ≤ 10 ^ 18 := by nlinarith
  obtain ⟨hg, hdom, hbd⟩ := domain_and_deriv_bound_of_real_C2 hf hf0 hf1 (by positivity) hf2 hMC
  have heq : hg.toLp (fun z ↦ c * (f z : ℂ)) = errataN1CtrlR (errataN1CtrlR errataN1Phi0) := by
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, errataN1Ctrl2_phi0_coeFn] with z hz1 hz2
    rw [hz1, hz2]
  refine ⟨heq ▸ hdom, le_trans (le_of_eq ?_) hbd⟩
  exact congrArg (fun x : { ψ // IsSchrodingerDomain ψ } ↦ ‖schrodingerDiffOp x‖)
    (Subtype.ext heq.symm)

lemma inner_errataN1Ctrl_phi0_ctrl2 :
    ⟪errataN1CtrlR errataN1Phi0, errataN1CtrlR (errataN1CtrlR errataN1Phi0)⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hae : (fun z ↦ ⟪(errataN1CtrlR errataN1Phi0 : ℝ → ℂ) z,
      (errataN1CtrlR (errataN1CtrlR errataN1Phi0) : ℝ → ℂ) z⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ (Complex.I * 40 ^ 3 * (‖errataN1PhiRaw‖⁻¹ : ℂ) ^ 2) *
        ((bumpLeft z ^ 5 - bumpRight z ^ 5 : ℝ) : ℂ) := by
    filter_upwards [errataN1Ctrl_phi0_coeFn, errataN1Ctrl2_phi0_coeFn] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply]
    have hmul : (bumpLeft z : ℂ) * (bumpRight z : ℂ) = 0 := by
      exact_mod_cast bumpLeft_mul_bumpRight z
    have hconj : (starRingEnd ℂ) (Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)) =
        -Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ) := by
      simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have hconj_real : (starRingEnd ℂ) (((bumpLeft z ^ 2 - bumpRight z ^ 2 : ℝ) : ℂ)) =
        ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) := by
      push_cast; simp only [map_sub, map_pow, Complex.conj_ofReal]
    have hpow5 : ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) *
        ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) =
        (bumpLeft z : ℂ) ^ 5 - (bumpRight z : ℂ) ^ 5 := by
      calc
        ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) *
            ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) =
            (bumpLeft z : ℂ) ^ 5 - (bumpRight z : ℂ) ^ 5 -
              ((bumpLeft z : ℂ) * (bumpRight z : ℂ)) *
                ((bumpLeft z : ℂ) * (bumpRight z : ℂ) *
                  ((bumpLeft z : ℂ) - (bumpRight z : ℂ))) := by
          ring
        _ = (bumpLeft z : ℂ) ^ 5 - (bumpRight z : ℂ) ^ 5 := by rw [hmul]; ring
    rw [map_mul, hconj, hconj_real]
    push_cast
    calc
      (-(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) * ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) *
          ((-Complex.I * 40 * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
            ((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2)) =
          (Complex.I * 40 ^ 3 * (‖errataN1PhiRaw‖⁻¹ : ℂ) ^ 2) *
            (((bumpLeft z : ℂ) ^ 2 - (bumpRight z : ℂ) ^ 2) *
              ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3)) := by ring
      _ = (Complex.I * 40 ^ 3 * (‖errataN1PhiRaw‖⁻¹ : ℂ) ^ 2) *
            ((bumpLeft z : ℂ) ^ 5 - (bumpRight z : ℂ) ^ 5) := by rw [hpow5]
  rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  have h5 : ∫ z in (0 : ℝ)..1, (bumpLeft z ^ 5 - bumpRight z ^ 5) = 0 := by
    rw [intervalIntegral.integral_sub
      ((continuous_bumpLeft_pow 5).intervalIntegrable 0 1)
      ((continuous_bumpRight_pow 5).intervalIntegrable 0 1),
      ← integral_bumpLeft_pow_eq_bumpRight 5, sub_self]
  rw [h5, Complex.ofReal_zero, mul_zero]

lemma norm_errataN1Ctrl2_phi0_ge :
    60 ≤ ‖errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ := by
  have hsq : ‖errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ ^ 2 =
      40 ^ 4 * ‖errataN1PhiRaw‖⁻¹ ^ 2 * (2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 6) := by
    have hae : (fun z ↦ ⟪(errataN1CtrlR (errataN1CtrlR errataN1Phi0) : ℝ → ℂ) z,
        (errataN1CtrlR (errataN1CtrlR errataN1Phi0) : ℝ → ℂ) z⟫_ℂ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun z ↦ (((40 ^ 4 * ‖errataN1PhiRaw‖⁻¹ ^ 2 * (bumpLeft z ^ 6 + bumpRight z ^ 6) : ℝ)) :
          ℂ) := by
      filter_upwards [errataN1Ctrl2_phi0_coeFn] with z hz
      rw [hz, RCLike.inner_apply]
      have hmul : (bumpLeft z : ℂ) * (bumpRight z : ℂ) = 0 := by
        exact_mod_cast bumpLeft_mul_bumpRight z
      have hconj : (starRingEnd ℂ) (-(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) =
          -(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ) := by
        simp only [map_mul, map_neg, map_inv₀, map_pow, map_ofNat, Complex.conj_ofReal]
      have hconj_real : (starRingEnd ℂ) (((bumpLeft z ^ 3 + bumpRight z ^ 3 : ℝ) : ℂ)) =
          ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) := by
        push_cast; simp only [map_add, map_pow, Complex.conj_ofReal]
      have hpow6 : ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) ^ 2 =
          (bumpLeft z : ℂ) ^ 6 + (bumpRight z : ℂ) ^ 6 := by
        calc
          ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) ^ 2 =
              (bumpLeft z : ℂ) ^ 6 + (bumpRight z : ℂ) ^ 6 +
                2 * ((bumpLeft z : ℂ) * (bumpRight z : ℂ)) ^ 3 := by ring
          _ = (bumpLeft z : ℂ) ^ 6 + (bumpRight z : ℂ) ^ 6 := by rw [hmul]; ring
      rw [map_mul, hconj, hconj_real]
      push_cast
      calc
        (-(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
            ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) *
            ((-(40 ^ 2 : ℂ) * (‖errataN1PhiRaw‖⁻¹ : ℂ)) *
              ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3)) =
            ((40 : ℂ) ^ 4 * (‖errataN1PhiRaw‖⁻¹ : ℂ) ^ 2) *
              ((bumpLeft z : ℂ) ^ 3 + (bumpRight z : ℂ) ^ 3) ^ 2 := by ring
        _ = ((40 : ℂ) ^ 4 * (‖errataN1PhiRaw‖⁻¹ : ℂ) ^ 2) *
              ((bumpLeft z : ℂ) ^ 6 + (bumpRight z : ℂ) ^ 6) := by rw [hpow6]
        _ = ((40 : ℂ) ^ 4 * (‖errataN1PhiRaw‖⁻¹ : ℂ) ^ 2) *
              ((bumpLeft z : ℂ) ^ 6 + (bumpRight z : ℂ) ^ 6) := rfl
    have hint : ∫ z in (0 : ℝ)..1,
        40 ^ 4 * ‖errataN1PhiRaw‖⁻¹ ^ 2 * (bumpLeft z ^ 6 + bumpRight z ^ 6) =
        40 ^ 4 * ‖errataN1PhiRaw‖⁻¹ ^ 2 * (2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 6) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((continuous_bumpLeft_pow 6).intervalIntegrable 0 1)
          ((continuous_bumpRight_pow 6).intervalIntegrable 0 1),
        ← integral_bumpLeft_pow_eq_bumpRight 6]
      ring
    have hc : ⟪errataN1CtrlR (errataN1CtrlR errataN1Phi0),
          errataN1CtrlR (errataN1CtrlR errataN1Phi0)⟫_ℂ =
        ((40 ^ 4 * ‖errataN1PhiRaw‖⁻¹ ^ 2 * (2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 6) : ℝ) :
          ℂ) := by
      rw [L2.inner_def, integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal, hint]
    have hre := congrArg Complex.re hc
    rw [← RCLike.re_to_complex, @inner_self_eq_norm_sq ℂ, Complex.ofReal_re] at hre
    exact hre
  have hinv_sq : 2500 ≤ ‖errataN1PhiRaw‖⁻¹ ^ 2 := by
    have hpos : 0 < ‖errataN1PhiRaw‖ ^ 2 := sq_pos_of_pos norm_errataN1PhiRaw_pos
    have hle : ‖errataN1PhiRaw‖ ^ 2 ≤ 4 / 10000 := by
      rw [norm_errataN1PhiRaw_sq]
      linarith [integral_bumpLeft_sq_le]
    rw [inv_pow, show (2500 : ℝ) = (4 / 10000)⁻¹ by norm_num]
    exact inv_anti₀ hpos hle
  have hge6 : 2 / 3000000 ≤ 2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 6 := by
    linarith [integral_bumpLeft_pow6_ge]
  have hprod : 3600 ≤ ‖errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ ^ 2 := by
    rw [hsq]
    have h1 : (40 : ℝ) ^ 4 * 2500 * (2 / 3000000) ≤
        40 ^ 4 * ‖errataN1PhiRaw‖⁻¹ ^ 2 * (2 * ∫ z in (0 : ℝ)..1, bumpLeft z ^ 6) := by
      gcongr
    linarith [show (3600 : ℝ) ≤ 40 ^ 4 * 2500 * (2 / 3000000) by norm_num]
  nlinarith [norm_nonneg (errataN1CtrlR (errataN1CtrlR errataN1Phi0))]

lemma norm_errataN1Ctrl_phi0_ge : 3 / 2 ≤ ‖errataN1CtrlR errataN1Phi0‖ := by
  have h1 : (60 : ℝ) ≤ ‖errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ := norm_errataN1Ctrl2_phi0_ge
  have h2 : ‖errataN1CtrlR (errataN1CtrlR errataN1Phi0)‖ ≤
      ‖errataN1CtrlR‖ * ‖errataN1CtrlR errataN1Phi0‖ :=
    errataN1CtrlR.le_opNorm _
  have h3 : ‖errataN1CtrlR‖ ≤ 40 := norm_errataN1CtrlR_le
  nlinarith [norm_nonneg (errataN1CtrlR errataN1Phi0)]

end CounterexampleN1Setup


end Papers.arxiv_2403_06029

end
