module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Coefficient bounds for starlike functions associated with Gregory coefficients",
   arXiv:2412.09127v1, https://arxiv.org/abs/2412.09127. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gregory Generating Function, Starlike Class $\mathcal{S}^*_G$, and Extremal Family

This module formalizes the foundational objects and coefficient identities for starlike functions
associated with Gregory coefficients (`arXiv:2412.09127v1`):
- the Gregory generating function $\Psi(z) = z / \ln(1 + z)$ on the open unit disc
  `Metric.ball (0 : ℂ) 1`, its holomorphicity, nonvanishing, Carathéodory positivity
  (`Complex.IsNormalizedCaratheodory`), and Taylor series expansion
  $\Psi(z) = \sum_{n=0}^{\infty} G_n z^n$ on `Metric.ball (0 : ℂ) 1`;
- the rational Gregory numbers $G_n$ via their generating-function recurrence and their exact
  values for $0 \le n \le 6$;
- the Ma–Minda starlike class $\mathcal{S}^*_G = \mathcal{S}^*(\Psi)$ (`IsGregoryStarlike`),
  univalence (`Complex.IsSchlicht`), Carathéodory coefficient representations for $a_2, a_3, a_4,
  a_5$ using the canonical Taylor coefficient `Complex.taylorCoeffZero`, and rotational invariance;
- the extremal family $f^{(k)}(z) = z \exp\!\left(\int_0^z \frac{\Psi(t^k) - 1}{t}\,dt\right)$
  for $k \ge 1$ (`gregoryExtremal`) together with its initial Taylor coefficients.

## Main declarations

- `gregoryPsi`, `differentiableOn_gregoryPsi`, `gregoryPsi_ne_zero`,
  `isNormalizedCaratheodory_gregoryPsi`: generating function $\Psi(z) = z / \ln(1 + z)$ on
  `Metric.ball (0 : ℂ) 1`.
- `gregoryCoeff`, `gregoryCoeff_zero`–`gregoryCoeff_six`, `taylorCoeffZero_gregoryPsi`,
  `hasSum_gregoryCoeff_mul_pow_gregoryPsi`: rational Gregory coefficients $G_n$ and the
  generating-function power series on `Metric.ball (0 : ℂ) 1`.
- `deriv_gregoryPsi_zero`, `iteratedDeriv_two_gregoryPsi_zero_div_two`,
  `iteratedDeriv_three_gregoryPsi_zero_div_six`,
  `iteratedDeriv_four_gregoryPsi_zero_div_twentyfour`: initial Taylor expansion of `gregoryPsi`.
- `IsGregoryStarlike`, `IsGregoryStarlike.isSchlicht`,
  `IsGregoryStarlike.exists_isNormalizedCaratheodory_taylorCoeffZero`: class $\mathcal{S}^*_G$ and
  Carathéodory parameterization of $a_2, a_3, a_4, a_5$.
- `rotateFun`, `IsGregoryStarlike.rotate`, `taylorCoeffZero_rotateFun`,
  `IsGregoryStarlike.exists_rotate_nonneg_taylorCoeffZero_two`: rotational invariance and
  normalization to $a_2 \ge 0$.
- `gregoryExtremal`, `isGregoryStarlike_gregoryExtremal`: extremal functions in $\mathcal{S}^*_G$
  and their initial coefficients.

## Source correspondence

In `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`):
- Section 1: canonical `Complex.IsSubordinate`, `Complex.isSubordinate_iff`,
  `Complex.IsSubordinate.image_subset`, and `Complex.isSubordinate_iff_of_injOn` in
  `PaperLib.Analysis.UnivalentFunctions.Subordination`.
- Section 1 (`\Psi(z)`, generating function `\sum G_n z^n`, and `\mathcal{S}^*_G`): `gregoryPsi`,
  `gregoryCoeff`, `taylorCoeffZero_gregoryPsi`, `hasSum_gregoryCoeff_mul_pow_gregoryPsi`,
  `isNormalizedCaratheodory_gregoryPsi`, `IsGregoryStarlike`.
- Section 2 (`\label{eq-2.11}` and extremal function `f_1`):
  `IsGregoryStarlike.exists_isNormalizedCaratheodory_taylorCoeffZero`, `rotateFun`,
  `IsGregoryStarlike.exists_rotate_nonneg_taylorCoeffZero_two`, `gregoryExtremal`.
- Sections 3–4 (extremal functions `f_2, f_3, f_4, f_5`): `isGregoryStarlike_gregoryExtremal`
  and `taylorCoeffZero_gregoryExtremal_*`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2412_09127

open Complex (taylorCoeffZero taylorCoeffZero_def taylorCoeffZero_zero taylorCoeffZero_one)

/-! ### Gregory generating function $\Psi(z) = z / \ln(1 + z)$ -/

section GregoryGeneratingFunction

/-- The Gregory generating function $\Psi(z) = z / \ln(1 + z)$ on `ℂ`, extended continuously at
`0` by $\Psi(0) = 1$. -/
noncomputable def gregoryPsi (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / Complex.log (1 + z)

/-- Definitional formula for `gregoryPsi`. -/
theorem gregoryPsi_def :
    gregoryPsi = fun z ↦ if z = 0 then 1 else z / Complex.log (1 + z) := by
  ext z
  rw [gregoryPsi]

/-- Evaluation of `gregoryPsi` at `0`. -/
@[simp, grind =]
theorem gregoryPsi_zero : gregoryPsi 0 = 1 := by
  simp [gregoryPsi_def]

/-- Pointwise evaluation of `gregoryPsi` away from `0`. -/
theorem gregoryPsi_apply_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    gregoryPsi z = z / Complex.log (1 + z) := by
  simp [gregoryPsi_def, hz]

private lemma one_add_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  simpa [sub_eq_add_neg] using
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hneg)

private lemma hasDerivAt_log_one_add {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) ((1 + z)⁻¹) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℂ)
  have hc := (Complex.hasDerivAt_log (one_add_mem_slitPlane hz)).comp z h1
  simpa [Function.comp_def] using hc

private lemma differentiableOn_log_one_add :
    DifferentiableOn ℂ (fun w : ℂ ↦ Complex.log (1 + w)) (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_log_one_add hz).differentiableAt.differentiableWithinAt

private lemma gregoryPsi_eq_inv_dslope_log (z : ℂ) :
    gregoryPsi z = (dslope (fun w ↦ Complex.log (1 + w)) 0 z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    rw [gregoryPsi_zero, dslope_same, (hasDerivAt_log_one_add (mem_ball_self one_pos)).deriv]
    simp
  · rw [gregoryPsi_apply_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field]
    simp [inv_div]

private lemma dslope_log_one_add_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (fun w ↦ Complex.log (1 + w)) 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, (hasDerivAt_log_one_add (mem_ball_self one_pos)).deriv]
    simp
  · rw [dslope_of_ne _ hz0, slope_def_field]
    simp only [add_zero, Complex.log_one, sub_zero, ne_eq, div_eq_zero_iff, hz0, or_false]
    intro hlog
    have hexp := congrArg Complex.exp hlog
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (one_add_mem_slitPlane hz)),
      Complex.exp_zero] at hexp
    exact hz0 (by linear_combination hexp)

/-- `gregoryPsi` is complex differentiable on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_gregoryPsi : DifferentiableOn ℂ gregoryPsi (Metric.ball 0 1) := by
  rw [funext gregoryPsi_eq_inv_dslope_log]
  exact ((_root_.Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr differentiableOn_log_one_add).inv
    fun _ hz ↦ dslope_log_one_add_ne_zero hz

/-- `gregoryPsi` is nowhere vanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem gregoryPsi_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : gregoryPsi z ≠ 0 := by
  rw [gregoryPsi_eq_inv_dslope_log]
  exact inv_ne_zero (dslope_log_one_add_ne_zero hz)

private lemma log_one_add_div_eq_integral {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    Complex.log (1 + z) / z = ∫ t in (0 : ℝ)..1, (1 + (t : ℂ) * z)⁻¹ := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z) / z) ((1 + (t : ℂ) * z)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * z) z t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const z).const_add 1
    have hlog := (Complex.hasDerivAt_log (one_add_mem_slitPlane (hmem t ht))).scomp t hlin
    refine (hlog.div_const z).congr_deriv ?_
    rw [smul_eq_mul]
    field_simp [hz0]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + (t : ℂ) * z)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.inv₀
      (Complex.slitPlane_ne_zero (one_add_mem_slitPlane (hmem t ht)))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.log_one, zero_div, sub_zero] at hftc
  exact hftc.symm

private lemma re_log_one_add_div_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 < (Complex.log (1 + z) / z).re := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ) * z)⁻¹) (Set.Icc 0 1) := fun t ht ↦
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.inv₀
      (Complex.slitPlane_ne_zero (one_add_mem_slitPlane (hmem t ht)))).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + (t : ℂ) * z)⁻¹) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hre_int : (Complex.log (1 + z) / z).re =
      ∫ t in (0 : ℝ)..1, ((1 + (t : ℂ) * z)⁻¹).re := by
    rw [log_one_add_div_eq_integral hz hz0]
    exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre_int]
  refine intervalIntegral.integral_pos zero_lt_one (Complex.continuous_re.comp_continuousOn hcont)
    ?_ ?_
  · intro t ht
    rw [Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    have hzre : -1 < z.re := by
      have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h2 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      linarith [(abs_lt.mp (h1.trans_lt h2)).1]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [ht.1, ht.2]
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hmem_half : ((1 / 2 : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      hmem (1 / 2) ⟨by norm_num, by norm_num⟩
    have hne := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hmem_half)
    rw [Complex.inv_re]
    refine div_pos ?_ (Complex.normSq_pos.mpr hne)
    have hzre : -1 < z.re := by
      have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h2 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      linarith [(abs_lt.mp (h1.trans_lt h2)).1]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith

/-- The Gregory generating function `gregoryPsi` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_gregoryPsi : Complex.IsNormalizedCaratheodory gregoryPsi := by
  refine Complex.isNormalizedCaratheodory_iff.mpr
    ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨differentiableOn_gregoryPsi, fun z hz ↦ ?_⟩,
      gregoryPsi_zero⟩
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · rw [gregoryPsi_apply_of_ne_zero hz0, show z / Complex.log (1 + z) =
      (Complex.log (1 + z) / z)⁻¹ by simp [inv_div], Complex.inv_re]
    exact div_nonneg (re_log_one_add_div_pos hz hz0).le (Complex.normSq_nonneg _)

end GregoryGeneratingFunction

/-! ### Rational Gregory coefficients $G_n$ -/

section GregoryCoefficients

/-- The sequence of rational Gregory numbers $G_0, G_1, G_2, \dots$ defined recursively by
$G_0 = 1$ and $G_{n+1} = \sum_{k=0}^n \frac{(-1)^k}{k+2} G_{n-k}$. -/
def gregoryCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k / (k + 2 : ℚ)) * gregoryCoeff (n - k)

/-- Zeroth Gregory coefficient $G_0 = 1$. -/
@[simp]
theorem gregoryCoeff_zero : gregoryCoeff 0 = 1 := by
  rw [gregoryCoeff]

/-- Recurrence relation for `gregoryCoeff (n + 1)`. -/
theorem gregoryCoeff_succ (n : ℕ) :
    gregoryCoeff (n + 1) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k / (k + 2 : ℚ)) * gregoryCoeff (n - k) := by
  rw [gregoryCoeff]

/-- First Gregory coefficient $G_1 = 1/2$. -/
theorem gregoryCoeff_one : gregoryCoeff 1 = 1 / 2 := by
  simp [gregoryCoeff_succ]

/-- Second Gregory coefficient $G_2 = -1/12$. -/
theorem gregoryCoeff_two : gregoryCoeff 2 = -1 / 12 := by
  simp [gregoryCoeff_succ, Finset.sum_range_succ]
  norm_num

/-- Third Gregory coefficient $G_3 = 1/24$. -/
theorem gregoryCoeff_three : gregoryCoeff 3 = 1 / 24 := by
  simp [gregoryCoeff_succ, Finset.sum_range_succ]
  norm_num

/-- Fourth Gregory coefficient $G_4 = -19/720$. -/
theorem gregoryCoeff_four : gregoryCoeff 4 = -19 / 720 := by
  simp [gregoryCoeff_succ, Finset.sum_range_succ]
  norm_num

/-- Fifth Gregory coefficient $G_5 = 3/160$. -/
theorem gregoryCoeff_five : gregoryCoeff 5 = 3 / 160 := by
  simp [gregoryCoeff_succ, Finset.sum_range_succ]
  norm_num

/-- Sixth Gregory coefficient $G_6 = -863/60480$. -/
theorem gregoryCoeff_six : gregoryCoeff 6 = -863 / 60480 := by
  simp [gregoryCoeff_succ, Finset.sum_range_succ]
  norm_num

end GregoryCoefficients

/-! ### Taylor coefficients at `0` and expansion of `gregoryPsi` -/

section TaylorCoeffAndPsiExpansion

private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_four (f : ℂ → ℂ) :
    taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_five (f : ℂ → ℂ) :
    taylorCoeffZero f 5 = iteratedDeriv 5 f 0 / 120 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n := by
  simp only [taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = (n + 1 : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ} {n : ℕ} (hf : ContDiffAt ℂ n f 0)
    (hg : ContDiffAt ℂ n g 0) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have hmul : (fun z ↦ f z * g z) = f * g := rfl
  rw [taylorCoeffZero_def, hmul, iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (n.factorial : ℂ) =
      (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hne : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [hfac, taylorCoeffZero_def, taylorCoeffZero_def]
  field_simp [hne]

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (n : ℕ) : taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 r) := fun _ hz ↦
    (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have hq_an : AnalyticAt ℂ (dslope f 0) 0 :=
    ((_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self hr0))).mpr hdiff).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self hr0))
  have hmul : f = fun z ↦ z * dslope f 0 z := funext fun z ↦ by
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h
    exact h.symm
  have hid : ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ z) k = if k = 1 then 1 else 0 := fun k ↦ by
    rw [taylorCoeffZero_def]
    have h := iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (n := k) (m := 1)
    simp only [pow_one, Nat.factorial_one] at h
    rw [h]
    split_ifs with hk1 <;> simp [hk1]
  calc taylorCoeffZero (dslope f 0) n
      = ∑ i ∈ Finset.range (n + 2),
          taylorCoeffZero (fun z : ℂ ↦ z) i * taylorCoeffZero (dslope f 0) (n + 1 - i) := by
        rw [Finset.sum_eq_single 1]
        · simp [hid]
        · intro i _ hi
          simp [hid i, hi]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
    _ = taylorCoeffZero (fun z ↦ z * dslope f 0 z) (n + 1) :=
        (taylorCoeffZero_mul (analyticAt_id.contDiffAt) hq_an.contDiffAt).symm
    _ = taylorCoeffZero f (n + 1) := by rw [← hmul]

private lemma taylorCoeffZero_comp_one {f ω : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hω : AnalyticAt ℂ ω 0) (hω0 : ω 0 = 0) :
    taylorCoeffZero (f ∘ ω) 1 = taylorCoeffZero f 1 * taylorCoeffZero ω 1 := by
  have hfd : DifferentiableAt ℂ f (ω 0) := by
    rw [hω0]
    exact hf.differentiableAt
  have hd : deriv (f ∘ ω) 0 = deriv f 0 * deriv ω 0 := by
    have hc := hfd.hasDerivAt.comp 0 hω.differentiableAt.hasDerivAt
    simpa [hω0] using hc.deriv
  rw [taylorCoeffZero_one, taylorCoeffZero_one, taylorCoeffZero_one, hd]

private lemma deriv_comp_eventuallyEq {f ω : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hω : AnalyticAt ℂ ω 0) (hω0 : ω 0 = 0) :
    deriv (f ∘ ω) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (deriv f ∘ ω) z * deriv ω z := by
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), ω z ∈ {w | AnalyticAt ℂ f w} :=
    hω.continuousAt.eventually (by simpa [hω0] using hf.eventually_analyticAt)
  filter_upwards [hmem, hω.eventually_analyticAt] with z hfz hωz
  exact (hfz.differentiableAt.hasDerivAt.comp z hωz.differentiableAt.hasDerivAt).deriv

private lemma taylorCoeffZero_comp_two {f ω : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hω : AnalyticAt ℂ ω 0) (hω0 : ω 0 = 0) :
    taylorCoeffZero (f ∘ ω) 2 =
      taylorCoeffZero f 2 * taylorCoeffZero ω 1 ^ 2 +
        taylorCoeffZero f 1 * taylorCoeffZero ω 2 := by
  have h1 : (2 : ℂ) * taylorCoeffZero (f ∘ ω) 2 = taylorCoeffZero (deriv (f ∘ ω)) 1 := by
    rw [taylorCoeffZero_deriv]
    norm_num
  rw [taylorCoeffZero_congr_nhds (deriv_comp_eventuallyEq hf hω hω0) 1,
    taylorCoeffZero_mul (hf.deriv.comp_of_eq hω hω0).contDiffAt hω.deriv.contDiffAt,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, Nat.sub_self, taylorCoeffZero_zero, Function.comp_apply, hω0,
    taylorCoeffZero_comp_one hf.deriv hω hω0, taylorCoeffZero_deriv, ← taylorCoeffZero_one] at h1
  linear_combination h1 / 2

private lemma taylorCoeffZero_comp_three {f ω : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hω : AnalyticAt ℂ ω 0) (hω0 : ω 0 = 0) :
    taylorCoeffZero (f ∘ ω) 3 =
      taylorCoeffZero f 3 * taylorCoeffZero ω 1 ^ 3 +
        2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        taylorCoeffZero f 1 * taylorCoeffZero ω 3 := by
  have h1 : (3 : ℂ) * taylorCoeffZero (f ∘ ω) 3 = taylorCoeffZero (deriv (f ∘ ω)) 2 := by
    rw [taylorCoeffZero_deriv]
    norm_num
  rw [taylorCoeffZero_congr_nhds (deriv_comp_eventuallyEq hf hω hω0) 2,
    taylorCoeffZero_mul (hf.deriv.comp_of_eq hω hω0).contDiffAt hω.deriv.contDiffAt,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero,
    Function.comp_apply, hω0, taylorCoeffZero_comp_one hf.deriv hω hω0,
    taylorCoeffZero_comp_two hf.deriv hω hω0, taylorCoeffZero_deriv, ← taylorCoeffZero_one] at h1
  linear_combination h1 / 3

private lemma taylorCoeffZero_comp_four {f ω : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hω : AnalyticAt ℂ ω 0) (hω0 : ω 0 = 0) :
    taylorCoeffZero (f ∘ ω) 4 =
      taylorCoeffZero f 4 * taylorCoeffZero ω 1 ^ 4 +
        3 * taylorCoeffZero f 3 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 +
        taylorCoeffZero f 2 *
          (taylorCoeffZero ω 2 ^ 2 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3) +
        taylorCoeffZero f 1 * taylorCoeffZero ω 4 := by
  have h1 : (4 : ℂ) * taylorCoeffZero (f ∘ ω) 4 = taylorCoeffZero (deriv (f ∘ ω)) 3 := by
    rw [taylorCoeffZero_deriv]
    norm_num
  rw [taylorCoeffZero_congr_nhds (deriv_comp_eventuallyEq hf hω hω0) 3,
    taylorCoeffZero_mul (hf.deriv.comp_of_eq hω hω0).contDiffAt hω.deriv.contDiffAt,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
    taylorCoeffZero_zero, Function.comp_apply, hω0, taylorCoeffZero_comp_one hf.deriv hω hω0,
    taylorCoeffZero_comp_two hf.deriv hω hω0, taylorCoeffZero_comp_three hf.deriv hω hω0,
    taylorCoeffZero_deriv, ← taylorCoeffZero_one] at h1
  linear_combination h1 / 4

private noncomputable def invOneAddPow (k : ℕ) (w : ℂ) : ℂ := (1 + w)⁻¹ ^ k

private lemma deriv_invOneAddPow_eventuallyEq (k : ℕ) :
    deriv (invOneAddPow k) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ -(k : ℂ) * invOneAddPow (k + 1) w := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with w hw
  have hne : 1 + w ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hw)
  have hlin : HasDerivAt (fun u : ℂ ↦ 1 + u) 1 w := by
    simpa using (hasDerivAt_id w).const_add (1 : ℂ)
  have hd1 : HasDerivAt (fun u : ℂ ↦ (1 + u)⁻¹) (-((1 + w)⁻¹ ^ 2)) w :=
    (hlin.inv hne).congr_deriv (by field_simp [hne])
  have hdk : HasDerivAt (invOneAddPow k)
      ((k : ℂ) * (1 + w)⁻¹ ^ (k - 1) * -((1 + w)⁻¹ ^ 2)) w :=
    hd1.fun_pow k
  rw [hdk.deriv, invOneAddPow]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add_one, pow_succ]
    ring

private lemma iteratedDeriv_invOneAddPow_one (m : ℕ) :
    iteratedDeriv m (invOneAddPow 1) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * invOneAddPow (m + 1) w := by
  induction m with
  | zero =>
    filter_upwards with w
    simp
  | succ m ih =>
    have hstep : deriv (iteratedDeriv m (invOneAddPow 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) *
          (-((m + 1 : ℂ) * invOneAddPow (m + 2) w)) := by
      filter_upwards [ih.deriv, deriv_invOneAddPow_eventuallyEq (m + 1)] with w h1 h2
      rw [h1, deriv_const_mul_field, h2, Nat.cast_add_one]
      ring
    filter_upwards [hstep] with w hw
    rw [iteratedDeriv_succ, hw, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

private lemma taylorCoeffZero_dslope_log_one_add (k : ℕ) :
    taylorCoeffZero (dslope (fun w : ℂ ↦ Complex.log (1 + w)) 0) k =
      (-1 : ℂ) ^ k / (k + 1 : ℂ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hL_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 + w)) 0 :=
    differentiableOn_log_one_add.analyticAt (isOpen_ball.mem_nhds h0)
  have hdL : deriv (fun w : ℂ ↦ Complex.log (1 + w)) =ᶠ[𝓝 (0 : ℂ)] invOneAddPow 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    simp [invOneAddPow, (hasDerivAt_log_one_add hw).deriv]
  rw [taylorCoeffZero_dslope_zero hL_an (by simp) k, taylorCoeffZero_def, iteratedDeriv_succ',
    hdL.iteratedDeriv_eq k, (iteratedDeriv_invOneAddPow_one k).self_of_nhds]
  simp only [invOneAddPow, add_zero, inv_one, one_pow, mul_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add_one]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- The `n`-th Taylor coefficient of `gregoryPsi` at `0` equals the `n`-th rational Gregory
coefficient `gregoryCoeff n`. -/
theorem taylorCoeffZero_gregoryPsi (n : ℕ) :
    taylorCoeffZero gregoryPsi n = (gregoryCoeff n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      let q : ℂ → ℂ := dslope (fun w : ℂ ↦ Complex.log (1 + w)) 0
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hψ_an : AnalyticAt ℂ gregoryPsi 0 :=
        differentiableOn_gregoryPsi.analyticAt (isOpen_ball.mem_nhds h0)
      have hq_an : AnalyticAt ℂ q 0 :=
        ((_root_.Complex.differentiableOn_dslope
          (isOpen_ball.mem_nhds h0)).mpr differentiableOn_log_one_add).analyticAt
          (isOpen_ball.mem_nhds h0)
      have hprod : (fun z ↦ gregoryPsi z * q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds h0] with z hz
        rw [gregoryPsi_eq_inv_dslope_log z]
        exact inv_mul_cancel₀ (dslope_log_one_add_ne_zero hz)
      have hm := taylorCoeffZero_congr_nhds hprod (m + 1)
      have h1c : taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) (m + 1) = 0 := by
        simp [taylorCoeffZero_def, iteratedDeriv_const]
      rw [taylorCoeffZero_mul hψ_an.contDiffAt hq_an.contDiffAt, h1c,
        Finset.sum_range_succ] at hm
      have hq0 : taylorCoeffZero q 0 = 1 := by simpa [q] using taylorCoeffZero_dslope_log_one_add 0
      simp only [Nat.sub_self, hq0, mul_one] at hm
      have hsol : taylorCoeffZero gregoryPsi (m + 1) =
          -∑ i ∈ Finset.range (m + 1),
            taylorCoeffZero gregoryPsi i * taylorCoeffZero q (m + 1 - i) :=
        eq_neg_of_add_eq_zero_right hm
      rw [hsol, gregoryCoeff_succ, Rat.cast_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_range_reflect
          (fun i ↦ -(taylorCoeffZero gregoryPsi i * taylorCoeffZero q (m + 1 - i))) (m + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : m + 1 - 1 - k = m - k := by omega
      have hsub2 : m + 1 - (m - k) = k + 1 := by omega
      rw [hsub1, hsub2, ih (m - k) (by omega), taylorCoeffZero_dslope_log_one_add (k + 1)]
      push_cast
      rw [pow_succ]
      ring

/-- Generating-function expansion $\frac{z}{\ln(1 + z)} = \sum_{n=0}^{\infty} G_n z^n$ on the
open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_gregoryCoeff_mul_pow_gregoryPsi {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (gregoryCoeff n : ℂ) * z ^ n) (gregoryPsi z) :=
  (Complex.hasSum_taylorCoeffZero_mul_pow differentiableOn_gregoryPsi hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_gregoryPsi n]

private lemma taylorCoeffZero_gregoryPsi_one_to_four :
    taylorCoeffZero gregoryPsi 1 = 1 / 2 ∧
      taylorCoeffZero gregoryPsi 2 = -1 / 12 ∧
      taylorCoeffZero gregoryPsi 3 = 1 / 24 ∧
      taylorCoeffZero gregoryPsi 4 = -19 / 720 := by
  simp only [taylorCoeffZero_gregoryPsi, gregoryCoeff_one, gregoryCoeff_two, gregoryCoeff_three,
    gregoryCoeff_four]
  norm_num

/-- First Taylor coefficient of `gregoryPsi` at `0`: $\Psi'(0) = 1/2$. -/
theorem deriv_gregoryPsi_zero : deriv gregoryPsi 0 = 1 / 2 := by
  rw [← taylorCoeffZero_one]
  exact taylorCoeffZero_gregoryPsi_one_to_four.1

/-- Second Taylor coefficient of `gregoryPsi` at `0`: $\Psi''(0) / 2 = -1/12$. -/
theorem iteratedDeriv_two_gregoryPsi_zero_div_two :
    iteratedDeriv 2 gregoryPsi 0 / 2 = -1 / 12 := by
  rw [← taylorCoeffZero_two]
  exact taylorCoeffZero_gregoryPsi_one_to_four.2.1

/-- Third Taylor coefficient of `gregoryPsi` at `0`: $\Psi'''(0) / 6 = 1/24$. -/
theorem iteratedDeriv_three_gregoryPsi_zero_div_six :
    iteratedDeriv 3 gregoryPsi 0 / 6 = 1 / 24 := by
  rw [← taylorCoeffZero_three]
  exact taylorCoeffZero_gregoryPsi_one_to_four.2.2.1

/-- Fourth Taylor coefficient of `gregoryPsi` at `0`: $\Psi^{(4)}(0) / 24 = -19/720$. -/
theorem iteratedDeriv_four_gregoryPsi_zero_div_twentyfour :
    iteratedDeriv 4 gregoryPsi 0 / 24 = -19 / 720 := by
  rw [← taylorCoeffZero_four]
  exact taylorCoeffZero_gregoryPsi_one_to_four.2.2.2

end TaylorCoeffAndPsiExpansion

/-! ### Starlike class $\mathcal{S}^*_G$, Carathéodory parameterization, and rotations -/

section GregoryStarlikeClass

/-- The class $\mathcal{S}^*_G$ of normalized analytic functions $f$ on `Metric.ball (0 : ℂ) 1`
with nonvanishing `dslope f 0` whose normalized logarithmic derivative `z * f'(z) / f(z)` is
subordinate to `gregoryPsi`. -/
def IsGregoryStarlike (f : ℂ → ℂ) : Prop :=
  Complex.IsMaMindaStarlike gregoryPsi f

/-- Definitional characterization of `IsGregoryStarlike`. -/
@[simp, grind =]
theorem isGregoryStarlike_iff {f : ℂ → ℂ} :
    IsGregoryStarlike f ↔ Complex.IsMaMindaStarlike gregoryPsi f := by
  rw [IsGregoryStarlike]

/-- Every function in `IsGregoryStarlike` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsGregoryStarlike.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    Complex.IsNormalizedAnalytic f :=
  Complex.IsMaMindaStarlike.isNormalizedAnalytic hf

/-- Every function in `IsGregoryStarlike` is univalent (`Complex.IsSchlicht`). -/
theorem IsGregoryStarlike.isSchlicht {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    Complex.IsSchlicht f :=
  Complex.IsMaMindaStarlike.isSchlicht isNormalizedCaratheodory_gregoryPsi hf

/-- Every function in `IsGregoryStarlike` has nonvanishing difference quotient `dslope f 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsGregoryStarlike.dslope_ne_zero {f : ℂ → ℂ} (hf : IsGregoryStarlike f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  Complex.IsMaMindaStarlike.dslope_ne_zero hf hz

/-- Every function in `IsGregoryStarlike` satisfies
`Complex.IsSubordinate (Complex.logDerivNormalized f) gregoryPsi`. -/
theorem IsGregoryStarlike.isSubordinate {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    Complex.IsSubordinate (Complex.logDerivNormalized f) gregoryPsi :=
  Complex.IsMaMindaStarlike.isSubordinate hf

/-- **Carathéodory Taylor coefficient representation for $\mathcal{S}^*_G$.** For every
`f ∈ IsGregoryStarlike`, there exists a normalized Carathéodory function
`p ∈ Complex.IsNormalizedCaratheodory` expressing `taylorCoeffZero f 2` through
`taylorCoeffZero f 5` in terms of `taylorCoeffZero p 1` through `taylorCoeffZero p 4`. -/
theorem IsGregoryStarlike.exists_isNormalizedCaratheodory_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsGregoryStarlike f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      taylorCoeffZero f 2 = taylorCoeffZero p 1 / 4 ∧
      taylorCoeffZero f 3 = (3 * taylorCoeffZero p 2 - taylorCoeffZero p 1 ^ 2) / 24 ∧
      taylorCoeffZero f 4 =
        (4 * taylorCoeffZero p 1 ^ 3 - 19 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          24 * taylorCoeffZero p 3) / 288 ∧
      taylorCoeffZero f 5 =
        -(71 * taylorCoeffZero p 1 ^ 4 + 330 * taylorCoeffZero p 2 ^ 2 +
          600 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
          425 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
          720 * taylorCoeffZero p 4) / 11520 := by
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : Complex.IsNormalizedCaratheodory p :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  refine ⟨p, hp, ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_an : AnalyticAt ℂ p 0 :=
    (Complex.isCaratheodoryOnDisc_iff.mp
      (Complex.isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.isNormalizedAnalytic.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hψ_an : AnalyticAt ℂ gregoryPsi 0 :=
    differentiableOn_gregoryPsi.analyticAt (isOpen_ball.mem_nhds h0)
  have hp0 : taylorCoeffZero p 0 = 1 := by simp [p, hω.map_zero]
  have hp_rel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    simp [p, div_mul_cancel₀ _ h1ω]
  have h1ω_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have h1ω0 : taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by simp [hω.map_zero]
  have h1ω_coeff : ∀ k ≥ 1, taylorCoeffZero (fun z ↦ 1 - ω z) k = -taylorCoeffZero ω k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have hsub_eq : (fun z ↦ 1 - ω z) = (fun _ ↦ (1 : ℂ)) - ω := rfl
      rw [taylorCoeffZero_def, taylorCoeffZero_def, hsub_eq,
        iteratedDeriv_sub (analyticAt_const.contDiffAt) hω_an.contDiffAt, iteratedDeriv_const]
      simp [neg_div]
  have h1p_coeff : ∀ k ≥ 1, taylorCoeffZero (fun z ↦ 1 + ω z) k = taylorCoeffZero ω k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have hadd_eq : (fun z ↦ 1 + ω z) = (fun _ ↦ (1 : ℂ)) + ω := rfl
      rw [taylorCoeffZero_def, taylorCoeffZero_def, hadd_eq,
        iteratedDeriv_add (analyticAt_const.contDiffAt) hω_an.contDiffAt, iteratedDeriv_const]
      simp
  have hpω1 := taylorCoeffZero_congr_nhds hp_rel 1
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_one] at hpω1
  simp only [Nat.sub_zero, Nat.sub_self, hp0, h1ω0, h1ω_coeff 1 le_rfl,
    h1p_coeff 1 le_rfl] at hpω1
  have hw1 : taylorCoeffZero ω 1 = taylorCoeffZero p 1 / 2 := by linear_combination -hpω1 / 2
  have hpω2 := taylorCoeffZero_congr_nhds hp_rel 2
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hpω2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, hp0, h1ω0,
    h1ω_coeff 1 le_rfl, h1ω_coeff 2 (by decide), h1p_coeff 2 (by decide), hw1] at hpω2
  have hw2 : taylorCoeffZero ω 2 = (taylorCoeffZero p 2 - taylorCoeffZero p 1 ^ 2 / 2) / 2 := by
    linear_combination -hpω2 / 2
  have hpω3 := taylorCoeffZero_congr_nhds hp_rel 3
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hpω3
  simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hp0, h1ω0,
    h1ω_coeff 1 le_rfl, h1ω_coeff 2 (by decide), h1ω_coeff 3 (by decide),
    h1p_coeff 3 (by decide), hw1, hw2] at hpω3
  have hw3 : taylorCoeffZero ω 3 =
      (taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        taylorCoeffZero p 1 ^ 3 / 4) / 2 := by
    linear_combination -hpω3 / 2
  have hpω4 := taylorCoeffZero_congr_nhds hp_rel 4
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hpω4
  simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    Nat.sub_self, hp0, h1ω0, h1ω_coeff 1 le_rfl, h1ω_coeff 2 (by decide), h1ω_coeff 3 (by decide),
    h1ω_coeff 4 (by decide), h1p_coeff 4 (by decide), hw1, hw2, hw3] at hpω4
  have hw4 : taylorCoeffZero ω 4 =
      (taylorCoeffZero p 4 - taylorCoeffZero p 1 * taylorCoeffZero p 3 +
        3 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 / 4 -
        taylorCoeffZero p 2 ^ 2 / 2 - taylorCoeffZero p 1 ^ 4 / 8) / 2 := by
    linear_combination -hpω4 / 2
  obtain ⟨hg1, hg2, hg3, hg4⟩ := taylorCoeffZero_gregoryPsi_one_to_four
  let L : ℂ → ℂ := Complex.logDerivNormalized f
  have hL_eq : L =ᶠ[𝓝 (0 : ℂ)] gregoryPsi ∘ ω := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact hsub hz
  have hL0 : taylorCoeffZero L 0 = 1 := by
    rw [taylorCoeffZero_congr_nhds hL_eq 0, taylorCoeffZero_zero, Function.comp_apply, hω.map_zero,
      gregoryPsi_zero]
  have hL1 : taylorCoeffZero L 1 = taylorCoeffZero p 1 / 4 := by
    rw [taylorCoeffZero_congr_nhds hL_eq 1,
      taylorCoeffZero_comp_one hψ_an hω_an hω.map_zero, hg1, hw1]
    ring
  have hL2 : taylorCoeffZero L 2 =
      (-7 * taylorCoeffZero p 1 ^ 2 + 12 * taylorCoeffZero p 2) / 48 := by
    rw [taylorCoeffZero_congr_nhds hL_eq 2,
      taylorCoeffZero_comp_two hψ_an hω_an hω.map_zero, hg1, hg2, hw1, hw2]
    ring
  have hL3 : taylorCoeffZero L 3 =
      (17 * taylorCoeffZero p 1 ^ 3 - 56 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        48 * taylorCoeffZero p 3) / 192 := by
    rw [taylorCoeffZero_congr_nhds hL_eq 3,
      taylorCoeffZero_comp_three hψ_an hω_an hω.map_zero, hg1, hg2, hg3, hw1, hw2, hw3]
    ring
  have hL4 : taylorCoeffZero L 4 =
      (-649 * taylorCoeffZero p 1 ^ 4 + 3060 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        3360 * taylorCoeffZero p 1 * taylorCoeffZero p 3 - 1680 * taylorCoeffZero p 2 ^ 2 +
        2880 * taylorCoeffZero p 4) / 11520 := by
    rw [taylorCoeffZero_congr_nhds hL_eq 4,
      taylorCoeffZero_comp_four hψ_an hω_an hω.map_zero, hg1, hg2, hg3, hg4, hw1, hw2, hw3, hw4]
    ring
  have hL_an : AnalyticAt ℂ L 0 :=
    (hψ_an.comp_of_eq hω_an hω.map_zero).congr hL_eq.symm
  let q : ℂ → ℂ := dslope f 0
  have hq_an : AnalyticAt ℂ q 0 :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds h0)
  have hLq_eq : (fun z ↦ L z * q z) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    dsimp only [L]
    rw [hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope hz (hf.dslope_ne_zero hz),
      div_mul_cancel₀ _ (hf.dslope_ne_zero hz)]
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_dslope_zero hf_an hf.isNormalizedAnalytic.map_zero 0, taylorCoeffZero_one,
      hf.isNormalizedAnalytic.deriv_zero]
  have hq_shift : ∀ m : ℕ, taylorCoeffZero q m = taylorCoeffZero f (m + 1) :=
    taylorCoeffZero_dslope_zero hf_an hf.isNormalizedAnalytic.map_zero
  have he1 := taylorCoeffZero_congr_nhds hLq_eq 1
  rw [taylorCoeffZero_mul hL_an.contDiffAt hq_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_one] at he1
  simp only [Nat.sub_zero, Nat.sub_self, hL0, hL1, hq0, hq_shift 1, taylorCoeffZero_deriv,
    Nat.cast_one, one_add_one_eq_two] at he1
  have ha2 : taylorCoeffZero f 2 = taylorCoeffZero p 1 / 4 := by linear_combination -he1
  have he2 := taylorCoeffZero_congr_nhds hLq_eq 2
  rw [taylorCoeffZero_mul hL_an.contDiffAt hq_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at he2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, hL0, hL1, hL2, hq0, hq_shift 1,
    hq_shift 2, ha2, taylorCoeffZero_deriv, Nat.cast_ofNat,
    show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℕ) + 1 = 3 by rfl] at he2
  have ha3 : taylorCoeffZero f 3 = (3 * taylorCoeffZero p 2 - taylorCoeffZero p 1 ^ 2) / 24 := by
    linear_combination -he2 / 2
  have he3 := taylorCoeffZero_congr_nhds hLq_eq 3
  rw [taylorCoeffZero_mul hL_an.contDiffAt hq_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at he3
  simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hL0,
    hL1, hL2, hL3, hq0, hq_shift 1, hq_shift 2, hq_shift 3, ha2, ha3, taylorCoeffZero_deriv,
    Nat.cast_ofNat, show (3 : ℂ) + 1 = 4 by norm_num, show (3 : ℕ) + 1 = 4 by rfl] at he3
  have ha4 : taylorCoeffZero f 4 =
      (4 * taylorCoeffZero p 1 ^ 3 - 19 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        24 * taylorCoeffZero p 3) / 288 := by
    linear_combination -he3 / 3
  have he4 := taylorCoeffZero_congr_nhds hLq_eq 4
  rw [taylorCoeffZero_mul hL_an.contDiffAt hq_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at he4
  simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    Nat.sub_self, hL0, hL1, hL2, hL3, hL4, hq0, hq_shift 1, hq_shift 2, hq_shift 3, hq_shift 4,
    ha2, ha3, ha4, taylorCoeffZero_deriv, Nat.cast_ofNat, show (4 : ℂ) + 1 = 5 by norm_num,
    show (4 : ℕ) + 1 = 5 by rfl] at he4
  have ha5 : taylorCoeffZero f 5 =
      -(71 * taylorCoeffZero p 1 ^ 4 + 330 * taylorCoeffZero p 2 ^ 2 +
        600 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        425 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        720 * taylorCoeffZero p 4) / 11520 := by
    linear_combination -he4 / 4
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- The rotation $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$ of `f : ℂ → ℂ` by angle `θ : ℝ`. -/
noncomputable def rotateFun (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z)

/-- Definitional formula for `rotateFun`. -/
theorem rotateFun_def (θ : ℝ) (f : ℂ → ℂ) :
    rotateFun θ f = fun z ↦
      Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  ext z
  rw [rotateFun]

/-- Pointwise evaluation formula for `rotateFun`. -/
@[simp, grind =]
theorem rotateFun_apply (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    rotateFun θ f z =
      Complex.exp (-(θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  rw [rotateFun]

/-- The class $\mathcal{S}^*_G$ is invariant under rotation $f \mapsto f_\theta$. -/
theorem IsGregoryStarlike.rotate {f : ℂ → ℂ} (hf : IsGregoryStarlike f) (θ : ℝ) :
    IsGregoryStarlike (rotateFun θ f) := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_inv : Complex.exp (-(θ : ℂ) * Complex.I) = u⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hfun : rotateFun θ f = fun z ↦ u⁻¹ * f (u * z) := funext fun z ↦ by
    rw [rotateFun_apply, hu_inv]
  have hd_rot : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (rotateFun θ f) (deriv f (u * z)) z := by
    intro z hz
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hc := (hfd.comp z ((hasDerivAt_id z).const_mul u)).const_mul u⁻¹
    rw [hfun]
    refine hc.congr_deriv ?_
    simp [mul_left_comm, inv_mul_cancel₀ hu_ne]
  have hnorm : Complex.IsNormalizedAnalytic (rotateFun θ f) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd_rot z hz).differentiableAt.differentiableWithinAt,
        by simp [rotateFun_apply, hf.isNormalizedAnalytic.map_zero],
        by simpa [hf.isNormalizedAnalytic.deriv_zero] using
          (hd_rot 0 (mem_ball_self one_pos)).deriv⟩
  have hdslope_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (rotateFun θ f) 0 z = dslope f 0 (u * z) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [mul_zero, dslope_same, dslope_same, hnorm.deriv_zero, hf.isNormalizedAnalytic.deriv_zero]
    · rw [hnorm.dslope_eq_div hz0, hf.isNormalizedAnalytic.dslope_eq_div (mul_ne_zero hu_ne hz0),
        hfun]
      field_simp [hu_ne, hz0]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (rotateFun θ f) 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope_eq z hz]
    exact hf.dslope_ne_zero (hmaps hz)
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  refine Complex.isMaMindaStarlike_iff.mpr ⟨hnorm, hdslope_ne, Complex.isSubordinate_iff.mpr
    ⟨fun z ↦ ω (u * z),
      Complex.isSchwarzMap_iff.mpr
        ⟨hω.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps,
          hω.mapsTo.comp hmaps, by simp [hω.map_zero]⟩,
      fun z hz ↦ ?_⟩⟩
  rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz), (hd_rot z hz).deriv,
    hdslope_eq z hz,
    ← hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope (hmaps hz)
      (hf.dslope_ne_zero (hmaps hz)),
    hsub (hmaps hz)]
  rfl

private lemma iteratedDeriv_comp_const_mul_of_ne_zero {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ)
    (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w ↦ f (u * w)) z = u ^ n * iteratedDeriv n f (u * z) := by
  induction n generalizing z with
  | zero => simp
  | succ m ih =>
    have hfun : iteratedDeriv m (fun w ↦ f (u * w)) = fun w ↦ u ^ m * iteratedDeriv m f (u * w) :=
      funext ih
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field, iteratedDeriv_succ]
    have hd : deriv (fun w ↦ iteratedDeriv m f (u * w)) z =
        deriv (iteratedDeriv m f) (u * z) * u := by
      by_cases hdiff : DifferentiableAt ℂ (iteratedDeriv m f) (u * z)
      · simpa [Function.comp_def] using
          (hdiff.hasDerivAt.comp z ((hasDerivAt_id z).const_mul u)).deriv
      · have hnot : ¬ DifferentiableAt ℂ (fun w ↦ iteratedDeriv m f (u * w)) z := by
          intro hcon
          have heq : iteratedDeriv m f = fun y ↦ iteratedDeriv m f (u * (u⁻¹ * y)) :=
            funext fun y ↦ by simp [mul_inv_cancel_left₀ hu]
          have hc : DifferentiableAt ℂ (fun y ↦ iteratedDeriv m f (u * (u⁻¹ * y))) (u * z) := by
            have h1 : DifferentiableAt ℂ (fun y : ℂ ↦ u⁻¹ * y) (u * z) :=
              (differentiableAt_id).const_mul u⁻¹
            have h2 : DifferentiableAt ℂ (fun w ↦ iteratedDeriv m f (u * w)) (u⁻¹ * (u * z)) := by
              rw [inv_mul_cancel_left₀ hu]
              exact hcon
            exact h2.comp (u * z) h1
          rw [heq] at hdiff
          exact hdiff hc
        rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hnot,
          zero_mul]
    rw [hd, pow_succ]
    ring

/-- Action of rotation $f \mapsto f_\theta$ on the `n`-th Taylor coefficient at `0`. -/
theorem taylorCoeffZero_rotateFun (θ : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (rotateFun θ f) n =
      Complex.exp (((n : ℂ) - 1) * (θ : ℂ) * Complex.I) * taylorCoeffZero f n := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hfun : rotateFun θ f = fun z ↦ Complex.exp (-(θ : ℂ) * Complex.I) * f (u * z) :=
    rotateFun_def θ f
  rw [taylorCoeffZero_def, taylorCoeffZero_def, hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul_of_ne_zero hu_ne f n 0, mul_zero]
  have hexp : Complex.exp (-(θ : ℂ) * Complex.I) * u ^ n =
      Complex.exp (((n : ℂ) - 1) * (θ : ℂ) * Complex.I) := by
    dsimp only [u]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [← mul_div_assoc, ← mul_assoc, hexp]

/-- Every function `f ∈ IsGregoryStarlike` admits a rotation `rotateFun θ f ∈ IsGregoryStarlike`
whose second Taylor coefficient `taylorCoeffZero (rotateFun θ f) 2` is real and nonnegative. -/
theorem IsGregoryStarlike.exists_rotate_nonneg_taylorCoeffZero_two {f : ℂ → ℂ}
    (hf : IsGregoryStarlike f) :
    ∃ θ : ℝ, IsGregoryStarlike (rotateFun θ f) ∧
      (taylorCoeffZero (rotateFun θ f) 2).im = 0 ∧
      0 ≤ (taylorCoeffZero (rotateFun θ f) 2).re := by
  let a₂ : ℂ := taylorCoeffZero f 2
  refine ⟨-Complex.arg a₂, hf.rotate (-Complex.arg a₂), ?_⟩
  have hrot : taylorCoeffZero (rotateFun (-Complex.arg a₂) f) 2 = (‖a₂‖ : ℂ) := by
    rw [taylorCoeffZero_rotateFun]
    have harg := Complex.norm_mul_exp_arg_mul_I a₂
    have he1 : ((2 : ℕ) - 1 : ℂ) * ((-Complex.arg a₂ : ℝ) : ℂ) * Complex.I =
        -((Complex.arg a₂ : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [he1, Complex.exp_neg]
    change (Complex.exp ((Complex.arg a₂ : ℂ) * Complex.I))⁻¹ * a₂ = (‖a₂‖ : ℂ)
    conv_lhs =>
      rhs
      rw [← harg]
    field_simp [Complex.exp_ne_zero _]
  rw [hrot, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, norm_nonneg a₂⟩

end GregoryStarlikeClass

/-! ### Extremal family $f^{(k)}(z) = z \exp\!\left(\int_0^z \frac{\Psi(t^k) - 1}{t}\,dt\right)$ -/

section GregoryExtremal

private lemma differentiableOn_dslope_gregoryPsi_pow (k : ℕ) (hk : 1 ≤ k) :
    DifferentiableOn ℂ (dslope (fun t : ℂ ↦ gregoryPsi (t ^ k)) 0) (Metric.ball 0 1) := by
  have hmaps : MapsTo (fun z : ℂ ↦ z ^ k) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.ne_of_gt hk)
  exact (_root_.Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    (differentiableOn_gregoryPsi.comp (differentiableOn_id.pow k) hmaps)

private noncomputable def gregoryPrimitive (k : ℕ) (hk : 1 ≤ k) : ℂ → ℂ := by
  classical
  let H₀ := Classical.choose (differentiableOn_dslope_gregoryPsi_pow k hk).isExactOn_ball
  exact fun z ↦ H₀ z - H₀ 0

private lemma gregoryPrimitive_zero (k : ℕ) (hk : 1 ≤ k) : gregoryPrimitive k hk 0 = 0 := by
  dsimp only [gregoryPrimitive]
  exact sub_self _

private lemma hasDerivAt_gregoryPrimitive (k : ℕ) (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (gregoryPrimitive k hk) (dslope (fun t : ℂ ↦ gregoryPsi (t ^ k)) 0 z) z := by
  classical
  exact (Classical.choose_spec
    (differentiableOn_dslope_gregoryPsi_pow k hk).isExactOn_ball z hz).sub_const _

/-- The `k`-th extremal function
$f^{(k)}(z) = z \exp\!\left(\int_0^z \frac{\Psi(t^k) - 1}{t}\,dt\right)$
for `1 ≤ k`, realizing $z (f^{(k)})'(z) / f^{(k)}(z) = \Psi(z^k)$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def gregoryExtremal (k : ℕ) (hk : 1 ≤ k) (z : ℂ) : ℂ :=
  z * Complex.exp (gregoryPrimitive k hk z)

/-- Evaluation of `gregoryExtremal k hk` at `0`. -/
@[simp]
theorem gregoryExtremal_zero (k : ℕ) (hk : 1 ≤ k) : gregoryExtremal k hk 0 = 0 := by
  simp [gregoryExtremal]

private lemma hasDerivAt_gregoryExtremal (k : ℕ) (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (gregoryExtremal k hk)
      (Complex.exp (gregoryPrimitive k hk z) * gregoryPsi (z ^ k)) z := by
  have hprim := hasDerivAt_gregoryPrimitive k hk hz
  have hprod := (hasDerivAt_id' z).fun_mul hprim.cexp
  have hfun : (fun w : ℂ ↦ w * Complex.exp (gregoryPrimitive k hk w)) = gregoryExtremal k hk := by
    ext w
    rw [gregoryExtremal]
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hsub := sub_smul_dslope (fun t : ℂ ↦ gregoryPsi (t ^ k)) 0 z
  rw [sub_zero, smul_eq_mul, zero_pow (Nat.ne_of_gt hk), gregoryPsi_zero] at hsub
  linear_combination Complex.exp (gregoryPrimitive k hk z) * hsub

/-- Every extremal function `gregoryExtremal k hk` (`1 ≤ k`) belongs to `IsGregoryStarlike`. -/
theorem isGregoryStarlike_gregoryExtremal (k : ℕ) (hk : 1 ≤ k) :
    IsGregoryStarlike (gregoryExtremal k hk) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : (0 : ℂ) ^ k = 0 := zero_pow (Nat.ne_of_gt hk)
  have hnorm : Complex.IsNormalizedAnalytic (gregoryExtremal k hk) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hasDerivAt_gregoryExtremal k hk hz).differentiableAt.differentiableWithinAt,
        gregoryExtremal_zero k hk,
        by
          have hd0 := (hasDerivAt_gregoryExtremal k hk h0).deriv
          rw [gregoryPrimitive_zero, hk0] at hd0
          simpa using hd0⟩
  have hdslope_eq : ∀ z : ℂ,
      dslope (gregoryExtremal k hk) 0 z = Complex.exp (gregoryPrimitive k hk z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      simp [gregoryPrimitive_zero, hnorm.deriv_zero]
    · rw [hnorm.dslope_eq_div hz, gregoryExtremal]
      field_simp [hz]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (gregoryExtremal k hk) 0 z ≠ 0 :=
    fun z _ ↦ by rw [hdslope_eq z]; exact Complex.exp_ne_zero _
  have hmaps : MapsTo (fun z : ℂ ↦ z ^ k) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.ne_of_gt hk)
  refine Complex.isMaMindaStarlike_iff.mpr ⟨hnorm, hdslope_ne, Complex.isSubordinate_iff.mpr
    ⟨fun z ↦ z ^ k, Complex.isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow k, hmaps, hk0⟩,
      fun z hz ↦ ?_⟩⟩
  rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz),
    (hasDerivAt_gregoryExtremal k hk hz).deriv, hdslope_eq z]
  field_simp [Complex.exp_ne_zero _]
  rfl

private lemma taylorCoeffZero_gregoryExtremal_two_to_five (k : ℕ) (hk : 1 ≤ k) :
    let ψ : ℂ → ℂ := fun z ↦ gregoryPsi (z ^ k)
    taylorCoeffZero (gregoryExtremal k hk) 2 = taylorCoeffZero ψ 1 ∧
      taylorCoeffZero (gregoryExtremal k hk) 3 =
        (taylorCoeffZero ψ 2 + taylorCoeffZero ψ 1 ^ 2) / 2 ∧
      taylorCoeffZero (gregoryExtremal k hk) 4 =
        (taylorCoeffZero ψ 3 + taylorCoeffZero (gregoryExtremal k hk) 2 * taylorCoeffZero ψ 2 +
          taylorCoeffZero (gregoryExtremal k hk) 3 * taylorCoeffZero ψ 1) / 3 ∧
      taylorCoeffZero (gregoryExtremal k hk) 5 =
        (taylorCoeffZero ψ 4 + taylorCoeffZero (gregoryExtremal k hk) 2 * taylorCoeffZero ψ 3 +
          taylorCoeffZero (gregoryExtremal k hk) 3 * taylorCoeffZero ψ 2 +
          taylorCoeffZero (gregoryExtremal k hk) 4 * taylorCoeffZero ψ 1) / 4 := by
  intro ψ
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : (0 : ℂ) ^ k = 0 := zero_pow (Nat.ne_of_gt hk)
  have hf_norm : Complex.IsNormalizedAnalytic (gregoryExtremal k hk) :=
    (isGregoryStarlike_gregoryExtremal k hk).isNormalizedAnalytic
  have hf_an : AnalyticAt ℂ (gregoryExtremal k hk) 0 :=
    hf_norm.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hmaps : MapsTo (fun z : ℂ ↦ z ^ k) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.ne_of_gt hk)
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    (differentiableOn_gregoryPsi.comp (differentiableOn_id.pow k) hmaps).analyticAt
      (isOpen_ball.mem_nhds h0)
  let q : ℂ → ℂ := dslope (gregoryExtremal k hk) 0
  have hq_an : AnalyticAt ℂ q 0 :=
    hf_norm.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds h0)
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_dslope_zero hf_an hf_norm.map_zero 0, taylorCoeffZero_one,
      hf_norm.deriv_zero]
  have hq_shift : ∀ m : ℕ, taylorCoeffZero q m = taylorCoeffZero (gregoryExtremal k hk) (m + 1) :=
    taylorCoeffZero_dslope_zero hf_an hf_norm.map_zero
  have hψ0 : taylorCoeffZero ψ 0 = 1 := by
    simp [ψ, hk0]
  have hd_eq : deriv (gregoryExtremal k hk) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z * ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    rw [(hasDerivAt_gregoryExtremal k hk hz).deriv]
    dsimp only [q]
    by_cases hz0 : z = 0
    · subst hz0
      rw [hf_norm.dslope_zero, gregoryPrimitive_zero]
      simp [ψ, hk0]
    · rw [hf_norm.dslope_eq_div hz0, gregoryExtremal]
      field_simp [hz0]
      rfl
  have he1 := taylorCoeffZero_congr_nhds hd_eq 1
  rw [taylorCoeffZero_mul hq_an.contDiffAt hψ_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_one] at he1
  simp only [Nat.sub_zero, Nat.sub_self, hq0, hq_shift 1, hψ0, taylorCoeffZero_deriv,
    Nat.cast_one, one_add_one_eq_two] at he1
  have ha2 : taylorCoeffZero (gregoryExtremal k hk) 2 = taylorCoeffZero ψ 1 := by
    linear_combination he1
  have he2 := taylorCoeffZero_congr_nhds hd_eq 2
  rw [taylorCoeffZero_mul hq_an.contDiffAt hψ_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at he2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, hq0, hq_shift 1, hq_shift 2,
    ha2, hψ0, taylorCoeffZero_deriv, Nat.cast_ofNat, show (2 : ℂ) + 1 = 3 by norm_num] at he2
  have ha3 : taylorCoeffZero (gregoryExtremal k hk) 3 =
      (taylorCoeffZero ψ 2 + taylorCoeffZero ψ 1 ^ 2) / 2 := by
    linear_combination he2 / 2
  have he3 := taylorCoeffZero_congr_nhds hd_eq 3
  rw [taylorCoeffZero_mul hq_an.contDiffAt hψ_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at he3
  simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hq0,
    hq_shift 1, hq_shift 2, hq_shift 3, hψ0, taylorCoeffZero_deriv, Nat.cast_ofNat,
    show (3 : ℂ) + 1 = 4 by norm_num] at he3
  have ha4 : taylorCoeffZero (gregoryExtremal k hk) 4 =
      (taylorCoeffZero ψ 3 + taylorCoeffZero (gregoryExtremal k hk) 2 * taylorCoeffZero ψ 2 +
        taylorCoeffZero (gregoryExtremal k hk) 3 * taylorCoeffZero ψ 1) / 3 := by
    linear_combination he3 / 3
  have he4 := taylorCoeffZero_congr_nhds hd_eq 4
  rw [taylorCoeffZero_mul hq_an.contDiffAt hψ_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at he4
  simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    Nat.sub_self, hq0, hq_shift 1, hq_shift 2, hq_shift 3, hq_shift 4, hψ0, taylorCoeffZero_deriv,
    Nat.cast_ofNat, show (4 : ℂ) + 1 = 5 by norm_num] at he4
  have ha5 : taylorCoeffZero (gregoryExtremal k hk) 5 =
      (taylorCoeffZero ψ 4 + taylorCoeffZero (gregoryExtremal k hk) 2 * taylorCoeffZero ψ 3 +
        taylorCoeffZero (gregoryExtremal k hk) 3 * taylorCoeffZero ψ 2 +
        taylorCoeffZero (gregoryExtremal k hk) 4 * taylorCoeffZero ψ 1) / 4 := by
    linear_combination he4 / 4
  exact ⟨ha2, ha3, ha4, ha5⟩

private lemma taylorCoeffZero_gregoryPsi_comp_pow (k : ℕ) (hk : 1 ≤ k) :
    let ψ : ℂ → ℂ := fun z ↦ gregoryPsi (z ^ k)
    taylorCoeffZero ψ 1 = (1 / 2 : ℂ) * (if 1 = k then 1 else 0) ∧
      taylorCoeffZero ψ 2 =
        (-1 / 12 : ℂ) * (if 1 = k then 1 else 0) ^ 2 +
          (1 / 2 : ℂ) * (if 2 = k then 1 else 0) ∧
      taylorCoeffZero ψ 3 =
        (1 / 24 : ℂ) * (if 1 = k then 1 else 0) ^ 3 +
          2 * (-1 / 12 : ℂ) * (if 1 = k then 1 else 0) * (if 2 = k then 1 else 0) +
          (1 / 2 : ℂ) * (if 3 = k then 1 else 0) ∧
      taylorCoeffZero ψ 4 =
        (-19 / 720 : ℂ) * (if 1 = k then 1 else 0) ^ 4 +
          3 * (1 / 24 : ℂ) * (if 1 = k then 1 else 0) ^ 2 * (if 2 = k then 1 else 0) +
          (-1 / 12 : ℂ) * ((if 2 = k then 1 else 0) ^ 2 +
            2 * (if 1 = k then 1 else 0) * (if 3 = k then 1 else 0)) +
          (1 / 2 : ℂ) * (if 4 = k then 1 else 0) := by
  intro ψ
  have hψ_an : AnalyticAt ℂ gregoryPsi 0 :=
    differentiableOn_gregoryPsi.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ k) 0 := analyticAt_id.pow k
  have hpow0 : (0 : ℂ) ^ k = 0 := zero_pow (Nat.ne_of_gt hk)
  have hpow_c : ∀ m : ℕ, taylorCoeffZero (fun z : ℂ ↦ z ^ k) m = if m = k then 1 else 0 := by
    intro m
    rw [taylorCoeffZero_def, iteratedDeriv_fun_pow_zero]
    split_ifs with hmk
    · subst hmk
      simp [Nat.factorial_ne_zero]
    · simp
  obtain ⟨hg1, hg2, hg3, hg4⟩ := taylorCoeffZero_gregoryPsi_one_to_four
  have hcomp : ψ = gregoryPsi ∘ fun z : ℂ ↦ z ^ k := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp, taylorCoeffZero_comp_one hψ_an hpow_an hpow0, hg1, hpow_c 1]
  · rw [hcomp, taylorCoeffZero_comp_two hψ_an hpow_an hpow0, hg1, hg2, hpow_c 1, hpow_c 2]
  · rw [hcomp, taylorCoeffZero_comp_three hψ_an hpow_an hpow0, hg1, hg2, hg3, hpow_c 1, hpow_c 2,
      hpow_c 3]
  · rw [hcomp, taylorCoeffZero_comp_four hψ_an hpow_an hpow0, hg1, hg2, hg3, hg4,
      hpow_c 1, hpow_c 2, hpow_c 3, hpow_c 4]

/-- Second Taylor coefficient of $f^{(1)}$ at `0`: $a_2(f^{(1)}) = 1/2$. -/
theorem taylorCoeffZero_gregoryExtremal_one_two :
    taylorCoeffZero (gregoryExtremal 1 le_rfl) 2 = 1 / 2 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 1 le_rfl).1
  have hp := (taylorCoeffZero_gregoryPsi_comp_pow 1 le_rfl).1
  rw [h, hp]
  norm_num

/-- Third Taylor coefficient of $f^{(1)}$ at `0`: $a_3(f^{(1)}) = 1/12$. -/
theorem taylorCoeffZero_gregoryExtremal_one_three :
    taylorCoeffZero (gregoryExtremal 1 le_rfl) 3 = 1 / 12 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 1 le_rfl).2.1
  obtain ⟨hp1, hp2, _, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 1 le_rfl
  rw [h, hp1, hp2]
  norm_num

/-- Second Taylor coefficient of $f^{(2)}$ at `0`: $a_2(f^{(2)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_two_two :
    taylorCoeffZero (gregoryExtremal 2 (by decide)) 2 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 2 (by decide)).1
  have hp := (taylorCoeffZero_gregoryPsi_comp_pow 2 (by decide)).1
  rw [h, hp]
  norm_num

/-- Third Taylor coefficient of $f^{(2)}$ at `0`: $a_3(f^{(2)}) = 1/4$. -/
theorem taylorCoeffZero_gregoryExtremal_two_three :
    taylorCoeffZero (gregoryExtremal 2 (by decide)) 3 = 1 / 4 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 2 (by decide)).2.1
  obtain ⟨hp1, hp2, _, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 2 (by decide)
  rw [h, hp1, hp2]
  norm_num

/-- Fourth Taylor coefficient of $f^{(2)}$ at `0`: $a_4(f^{(2)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_two_four :
    taylorCoeffZero (gregoryExtremal 2 (by decide)) 4 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 2 (by decide)).2.2.1
  obtain ⟨hp1, hp2, hp3, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 2 (by decide)
  rw [h, taylorCoeffZero_gregoryExtremal_two_two, taylorCoeffZero_gregoryExtremal_two_three,
    hp1, hp2, hp3]
  norm_num

/-- Second Taylor coefficient of $f^{(3)}$ at `0`: $a_2(f^{(3)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_three_two :
    taylorCoeffZero (gregoryExtremal 3 (by decide)) 2 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 3 (by decide)).1
  have hp := (taylorCoeffZero_gregoryPsi_comp_pow 3 (by decide)).1
  rw [h, hp]
  norm_num

/-- Third Taylor coefficient of $f^{(3)}$ at `0`: $a_3(f^{(3)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_three_three :
    taylorCoeffZero (gregoryExtremal 3 (by decide)) 3 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 3 (by decide)).2.1
  obtain ⟨hp1, hp2, _, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 3 (by decide)
  rw [h, hp1, hp2]
  norm_num

/-- Fourth Taylor coefficient of $f^{(3)}$ at `0`: $a_4(f^{(3)}) = 1/6$. -/
theorem taylorCoeffZero_gregoryExtremal_three_four :
    taylorCoeffZero (gregoryExtremal 3 (by decide)) 4 = 1 / 6 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 3 (by decide)).2.2.1
  obtain ⟨hp1, hp2, hp3, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 3 (by decide)
  rw [h, taylorCoeffZero_gregoryExtremal_three_two, taylorCoeffZero_gregoryExtremal_three_three,
    hp1, hp2, hp3]
  norm_num

/-- Second Taylor coefficient of $f^{(4)}$ at `0`: $a_2(f^{(4)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_four_two :
    taylorCoeffZero (gregoryExtremal 4 (by decide)) 2 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 4 (by decide)).1
  have hp := (taylorCoeffZero_gregoryPsi_comp_pow 4 (by decide)).1
  rw [h, hp]
  norm_num

/-- Third Taylor coefficient of $f^{(4)}$ at `0`: $a_3(f^{(4)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_four_three :
    taylorCoeffZero (gregoryExtremal 4 (by decide)) 3 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 4 (by decide)).2.1
  obtain ⟨hp1, hp2, _, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 4 (by decide)
  rw [h, hp1, hp2]
  norm_num

/-- Fourth Taylor coefficient of $f^{(4)}$ at `0`: $a_4(f^{(4)}) = 0$. -/
theorem taylorCoeffZero_gregoryExtremal_four_four :
    taylorCoeffZero (gregoryExtremal 4 (by decide)) 4 = 0 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 4 (by decide)).2.2.1
  obtain ⟨hp1, hp2, hp3, _⟩ := taylorCoeffZero_gregoryPsi_comp_pow 4 (by decide)
  rw [h, taylorCoeffZero_gregoryExtremal_four_two, taylorCoeffZero_gregoryExtremal_four_three,
    hp1, hp2, hp3]
  norm_num

/-- Fifth Taylor coefficient of $f^{(4)}$ at `0`: $a_5(f^{(4)}) = 1/8$. -/
theorem taylorCoeffZero_gregoryExtremal_four_five :
    taylorCoeffZero (gregoryExtremal 4 (by decide)) 5 = 1 / 8 := by
  have h := (taylorCoeffZero_gregoryExtremal_two_to_five 4 (by decide)).2.2.2
  obtain ⟨hp1, hp2, hp3, hp4⟩ := taylorCoeffZero_gregoryPsi_comp_pow 4 (by decide)
  rw [h, taylorCoeffZero_gregoryExtremal_four_two, taylorCoeffZero_gregoryExtremal_four_three,
    taylorCoeffZero_gregoryExtremal_four_four, hp1, hp2, hp3, hp4]
  norm_num

end GregoryExtremal

end Papers.arxiv_2412_09127
