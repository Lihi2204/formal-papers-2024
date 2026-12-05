module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2401_10004.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.NumberTheory.Harmonic.SquareDifference
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Section 4: Wrench Reciprocal Gamma Series and Proposition 2812a(a)–(c)

This module formalizes Wrench's product-exponential expansion of the reciprocal Gamma function
(`\label{80124a}`–`\label{80124b}`) and the Maclaurin coefficient recurrence, composition formula,
and exponential-zeta product identity from Proposition `\label{2812a}`(a)–(c) in Section 4
(lines 497–523) of Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol*
(`arXiv:2401.10004`).

## Main declarations

* `Papers.«arxiv-2401.10004».hasSum_recipGammaCoeff`,
  `Papers.«arxiv-2401.10004».inv_Gamma_add_one_eq_exp_tsum`, and
  `Papers.«arxiv-2401.10004».inv_Gamma_eq_mul_exp_tsum`:
  Wrench's product-exponential and Maclaurin expansions (`\label{80124a}`, `\label{80124b}`).
* `Papers.«arxiv-2401.10004».recipGammaCoeff_zero`,
  `Papers.«arxiv-2401.10004».recipGammaCoeff_succ`,
  `Papers.«arxiv-2401.10004».recipGammaCoeff_eq_sum_compositions`, and
  `Papers.«arxiv-2401.10004».rpow_div_Gamma_eq_exp_tsum`:
  Proposition `\label{2812a}`(a)–(c).

## Source correspondence

* Formalizes Section 4 (Eqs. (5)–(6) and Proposition 18(a)–(c)) of `main.tex`
  (`arXiv:2401.10004v2`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

/-! ### Auxiliary Bounds, Power Series Differentiation, and Complex-Real Bridges -/

private lemma zetaHat_nonneg (k : ℕ) : 0 ≤ zetaHat k := by
  by_cases hk : k = 1
  · subst hk; rw [zetaHat_one]; linarith [Real.one_half_lt_eulerMascheroniConstant]
  · rw [zetaHat_of_ne_one hk]; exact tsum_nonneg fun _ ↦ by positivity

private lemma zetaHat_le_three {k : ℕ} (hk : 1 ≤ k) : zetaHat k ≤ 3 := by
  by_cases hk1 : k = 1
  · subst hk1; rw [zetaHat_one]; linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  · rw [zetaHat_of_ne_one hk1]
    have h2 : ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
      have hs := Real.hasSum_polygamma_of_pos (le_refl 1) zero_lt_one
      simp only [Nat.factorial_one, Nat.cast_one, Real.polygamma_one_one] at hs
      exact (hs.congr_fun fun n ↦ by rw [add_comm (1 : ℝ) (n : ℝ)]; ring).tsum_eq
    have hsum2 : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr fun n ↦ by
        push_cast; ring
    have hterm (n : ℕ) : 1 / ((n + 1 : ℝ) ^ k) ≤ 1 / ((n + 1 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
    have hle := Summable.tsum_le_tsum hterm
      (hsum2.of_nonneg_of_le (fun _ ↦ by positivity) hterm) hsum2
    have hp : Real.pi ≤ 4 := Real.pi_le_four; nlinarith [Real.pi_pos]

private lemma entire_inv_Gamma_add_one :
    Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) :=
  Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)

private lemma differentiable_iteratedDeriv_inv_Gamma :
    ∀ m : ℕ, Differentiable ℂ (iteratedDeriv m (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹))
  | 0 => by simpa using entire_inv_Gamma_add_one
  | m + 1 => by rw [iteratedDeriv_succ]; exact (differentiable_iteratedDeriv_inv_Gamma m).deriv

private lemma contDiff_re_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ContDiff ℝ ⊤ (fun u : ℝ ↦ (f (u : ℂ)).re) :=
  Complex.reCLM.contDiff.comp
    (((hf.contDiff (n := ⊤)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

private lemma ofReal_iteratedDeriv_inv_Gamma (n : ℕ) (x : ℝ) :
    ((iteratedDeriv n (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹) x : ℝ) : ℂ) =
      iteratedDeriv n (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) (x : ℂ) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_inv]
  | succ n ih =>
    have hc := (differentiable_iteratedDeriv_inv_Gamma n (x : ℂ)).hasDerivAt.comp_ofReal
    have heq : (fun u : ℝ ↦ iteratedDeriv n (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) (u : ℂ)) =
        fun u : ℝ ↦ ((iteratedDeriv n (fun v : ℝ ↦ (Real.Gamma (v + 1))⁻¹) u : ℝ) : ℂ) :=
      funext fun u ↦ (ih u).symm
    rw [heq] at hc
    have hr_diff : DifferentiableAt ℝ
        (iteratedDeriv n (fun v : ℝ ↦ (Real.Gamma (v + 1))⁻¹)) x := by
      have hcd := contDiff_re_of_differentiable (differentiable_iteratedDeriv_inv_Gamma n)
      have hcongr : (fun u : ℝ ↦
          (iteratedDeriv n (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) (u : ℂ)).re) =
          iteratedDeriv n (fun v : ℝ ↦ (Real.Gamma (v + 1))⁻¹) := by
        ext u; rw [← ih u, Complex.ofReal_re]
      rw [← hcongr]; exact hcd.differentiable (by simp) x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact hr_diff.hasDerivAt.ofReal_comp.unique hc

/-- Smoothness (`ContDiff ℝ ⊤`) of `u ↦ (Γ(u + 1))⁻¹` on `ℝ`. -/
theorem contDiff_inv_Gamma_add_one : ContDiff ℝ ⊤ (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹) := by
  have hcd := contDiff_re_of_differentiable entire_inv_Gamma_add_one
  have heq : (fun u : ℝ ↦ ((Complex.Gamma ((u : ℂ) + 1))⁻¹).re) =
      fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹ := by
    ext u; rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  rwa [heq] at hcd

/-- Termwise derivative of a real power series inside its radius of convergence. -/
theorem hasDerivAt_powerSeries {a : ℕ → ℝ} {R x : ℝ} (hx : |x| < R)
    (hsum : Summable fun n : ℕ ↦ |a n| * R ^ n) :
    HasDerivAt (fun u : ℝ ↦ ∑' n : ℕ, a n * u ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * x ^ n) x := by
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg x) hx
  let r : ℝ := (|x| + R) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hx_lt_r : |x| < r := by dsimp [r]; linarith
  have hr_lt_R : r < R := by dsimp [r]; linarith
  let F : ℕ → ℂ → ℂ := fun n w ↦ (a n : ℂ) * w ^ n
  have hF_diff (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball 0 r) :=
    (by fun_prop : Differentiable ℂ (F n)).differentiableOn
  have hF_le (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 r) : ‖F n w‖ ≤ |a n| * R ^ n := by
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp only [F]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hr_lt_R).le n) (abs_nonneg _)
  have hx_ball : (x : ℂ) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx_lt_r
  have hd_tsum :=
    Complex.hasSum_deriv_of_summable_norm hsum hF_diff Metric.isOpen_ball hF_le hx_ball
  have hdiff_c : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' n : ℕ, F n w) (x : ℂ) :=
    (Complex.differentiableOn_tsum_of_summable_norm hsum hF_diff Metric.isOpen_ball
      hF_le).differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)
  have hd_c : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, F n w)
      (∑' n : ℕ, deriv (F n) (x : ℂ)) (x : ℂ) := hd_tsum.tsum_eq ▸ hdiff_c.hasDerivAt
  have hd_r : HasDerivAt (fun u : ℝ ↦ (∑' n : ℕ, F n (u : ℂ)).re)
      (∑' n : ℕ, deriv (F n) (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c.comp_ofReal
  have heq_fn : (fun u : ℝ ↦ (∑' n : ℕ, F n (u : ℂ)).re) = fun u : ℝ ↦ ∑' n : ℕ, a n * u ^ n := by
    ext u; dsimp only [F]
    have hcast (n : ℕ) : ((a n : ℂ) * (u : ℂ) ^ n) = ((a n * u ^ n : ℝ) : ℂ) := by push_cast; rfl
    simp_rw [hcast]
    by_cases hs : Summable fun n : ℕ ↦ a n * u ^ n
    · rw [Complex.re_tsum (Complex.summable_ofReal.mpr hs)]
      exact tsum_congr fun _ ↦ Complex.ofReal_re _
    · have hsc : ¬ Summable fun n : ℕ ↦ ((a n * u ^ n : ℝ) : ℂ) :=
        fun h ↦ hs (Complex.summable_ofReal.mp h)
      rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hsc, Complex.zero_re]
  rw [heq_fn] at hd_r; refine hd_r.congr_deriv ?_
  have hd_term (n : ℕ) : deriv (F n) (x : ℂ) = (n : ℂ) * (a n : ℂ) * (x : ℂ) ^ (n - 1) := by
    rw [((hasDerivAt_pow n (x : ℂ)).const_mul (a n : ℂ)).deriv]; ring
  have hsum_d : Summable fun n : ℕ ↦ deriv (F n) (x : ℂ) := hd_tsum.summable
  have hsum_re : Summable fun n : ℕ ↦ (deriv (F n) (x : ℂ)).re := Complex.reCLM.summable hsum_d
  rw [Complex.re_tsum hsum_d, hsum_re.tsum_eq_zero_add]
  simp only [hd_term, Nat.cast_zero, zero_mul, Complex.zero_re, zero_add]
  refine tsum_congr fun n ↦ ?_
  have hcast : (((n + 1 : ℕ) : ℂ) * (a (n + 1) : ℂ) * (x : ℂ) ^ n) =
      ((((n + 1 : ℕ) : ℝ) * a (n + 1) * x ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [Nat.add_sub_cancel, hcast, Complex.ofReal_re]

private lemma summable_of_bound_geometric {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n : ℕ ↦ a n * R ^ n) {t : ℝ} (ht : |t| < R) :
    Summable fun n : ℕ ↦ |a n| * |t| ^ n := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero) 1 zero_lt_one
  refine (summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) hR.le)
    ((div_lt_one hR).mpr ht)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : ‖a n * R ^ n‖ ≤ 1 := by
    have h1 := hN n hn; rw [Real.dist_eq, sub_zero] at h1; exact (le_abs_self _).trans h1.le
  rw [Real.norm_of_nonneg (by positivity)]
  have hRpow : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
  calc |a n| * |t| ^ n
      = ‖a n * R ^ n‖ * (|t| / R) ^ n := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hR, div_pow]; field_simp [hRpow]
    _ ≤ 1 * (|t| / R) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (|t| / R) ^ n := one_mul _

/-! ### Wrench Product-Exponential Expansion (`\label{80124a}`–`\label{80124b}`) and
Proposition `\label{2812a}`(a)–(c) -/

/-- Entire Maclaurin series expansion `(Γ(t + 1))⁻¹ = ∑_{n=0}^∞ c_n t^n` on `ℝ`
(Equation `\label{80124b}`). -/
theorem hasSum_recipGammaCoeff (t : ℝ) :
    HasSum (fun n : ℕ ↦ recipGammaCoeff n * t ^ n) (Real.Gamma (t + 1))⁻¹ := by
  have hc := Complex.hasSum_re
    (Complex.hasSum_taylorSeries_of_entire entire_inv_Gamma_add_one 0 (t : ℂ))
  have hval : (((Complex.Gamma ((t : ℂ) + 1))⁻¹).re) = (Real.Gamma (t + 1))⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
      Complex.ofReal_re]
  rw [hval] at hc; refine hc.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  rw [← Complex.ofReal_zero, ← ofReal_iteratedDeriv_inv_Gamma, recipGammaCoeff_def]
  have hcast : ((n.factorial : ℂ)⁻¹ * ((t : ℂ) ^ n *
      ((iteratedDeriv n (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹) 0 : ℝ) : ℂ))) =
      ((iteratedDeriv n (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹) 0 /
        (n.factorial : ℝ) * t ^ n : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Absolute summability `Summable (fun n ↦ ‖c_n t^n‖)` on `ℝ`. -/
theorem summable_norm_recipGammaCoeff (t : ℝ) :
    Summable fun n : ℕ ↦ ‖recipGammaCoeff n * t ^ n‖ :=
  (summable_of_bound_geometric (by positivity : (0 : ℝ) < |t| + 1)
    (hasSum_recipGammaCoeff (|t| + 1)).summable (by linarith)).congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

/-- Base coefficient `c_0 = 1` (Proposition `\label{2812a}`(a), first part). -/
@[simp, grind =]
theorem recipGammaCoeff_zero : recipGammaCoeff 0 = 1 := by simp [recipGammaCoeff_def]

private lemma hasDerivAt_Gamma_add_one {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.Gamma (u + 1)) (deriv Real.Gamma (t + 1)) t := by
  have hd := (Real.differentiableAt_Gamma (s := t + 1)
    fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt.comp t
    ((hasDerivAt_id t).add_const 1)
  rw [mul_one] at hd; exact hd

private lemma hasDerivAt_inv_Gamma_add_one {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹)
      (-Real.digamma (t + 1) * (Real.Gamma (t + 1))⁻¹) t := by
  have ht1 : 0 < t + 1 := by linarith
  have hdig : deriv Real.Gamma (t + 1) = Real.digamma (t + 1) * Real.Gamma (t + 1) := by
    rw [Real.digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos ht1).ne']
  refine ((hasDerivAt_Gamma_add_one ht).inv (Real.Gamma_pos_of_pos ht1).ne').congr_deriv ?_
  have hG : Real.Gamma (t + 1) ≠ 0 := (Real.Gamma_pos_of_pos ht1).ne'
  rw [hdig]; field_simp [hG]

private lemma iteratedDeriv_neg_digamma_add_one_zero (k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ -Real.digamma (u + 1)) 0 =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * zetaHat (k + 1) := by
  have hshift : iteratedDeriv k (fun u : ℝ ↦ -Real.digamma (u + 1)) 0 = -Real.polygamma k 1 := by
    have heq : (fun u : ℝ ↦ -Real.digamma (u + 1)) = fun u : ℝ ↦ (-Real.digamma) (1 + u) := by
      ext u; simp [add_comm]
    rw [heq, iteratedDeriv_comp_const_add]; dsimp only
    rw [add_zero, iteratedDeriv_neg, Real.polygamma_def]
  rw [hshift]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.digamma_one]
  · have hs := Real.hasSum_polygamma_of_pos hk zero_lt_one
    have hpoly : Real.polygamma k 1 = (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) * zetaHat (k + 1) := by
      rw [zetaHat_of_ne_one (by omega : k + 1 ≠ 1), ← hs.tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [add_comm (1 : ℝ) (n : ℝ), div_eq_mul_inv, one_div]
    rw [hpoly, pow_succ (-1 : ℝ)]; ring

/-- Recurrence `(n + 1) c_{n+1} = ∑_{k=0}^n (-1)^k \widehat{ζ}(k + 1) c_{n - k}`
(Proposition `\label{2812a}`(a), second part). -/
theorem recipGammaCoeff_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * recipGammaCoeff (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * zetaHat (k + 1) * recipGammaCoeff (n - k) := by
  have hev : deriv (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹) =ᶠ[𝓝 (0 : ℝ)]
      fun u : ℝ ↦ (-Real.digamma (u + 1)) * (Real.Gamma (u + 1))⁻¹ := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with u hu
    exact (hasDerivAt_inv_Gamma_add_one hu).deriv
  have hiter : iteratedDeriv (n + 1) (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹) 0 =
      iteratedDeriv n (fun u : ℝ ↦ (-Real.digamma (u + 1)) * (Real.Gamma (u + 1))⁻¹) 0 := by
    rw [iteratedDeriv_succ']; exact hev.iteratedDeriv_eq n
  have hcd_dig : ContDiffAt ℝ (n : WithTop ℕ∞) (fun u : ℝ ↦ -Real.digamma (u + 1)) 0 := by
    have heq : (fun u : ℝ ↦ -Real.digamma (u + 1)) = fun u : ℝ ↦ (-Real.polygamma 0) (1 + u) := by
      ext u; simp [add_comm]
    rw [heq]
    exact ((Real.contDiffAt_polygamma 0 fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).neg.of_le
      (WithTop.coe_le_coe.mpr le_top)).comp 0 (contDiff_const.add contDiff_id).contDiffAt
  have hleib := iteratedDeriv_mul hcd_dig (contDiff_inv_Gamma_add_one.contDiffAt.of_le le_top)
  rw [recipGammaCoeff_def, Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity), hiter]
  change iteratedDeriv n ((fun u : ℝ ↦ -Real.digamma (u + 1)) *
    (fun u : ℝ ↦ (Real.Gamma (u + 1))⁻¹)) 0 / (n.factorial : ℝ) = _
  rw [hleib, Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDeriv_neg_digamma_add_one_zero, recipGammaCoeff_def]
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
  have hfac_n : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfac_nk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hch_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  rw [← hchoose]; field_simp [hfac_n, hfac_nk, hch_ne]

private noncomputable def wrenchCoeff (m : ℕ) : ℝ :=
  if m = 0 then 0 else (-1 : ℝ) ^ (m + 1) * (zetaHat m / (m : ℝ))

private noncomputable def wrenchLog (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (zetaHat (k + 1) / ((k + 1 : ℕ) : ℝ)) * s ^ (k + 1)

private lemma wrenchLog_eq_tsum_wrenchCoeff (s : ℝ) :
    wrenchLog s = ∑' m : ℕ, wrenchCoeff m * s ^ m := by
  have hs : (∑' m : ℕ, wrenchCoeff m * s ^ m) =
      wrenchCoeff 0 * s ^ 0 + ∑' k : ℕ, wrenchCoeff (k + 1) * s ^ (k + 1) := by
    by_cases hsum : Summable fun m : ℕ ↦ wrenchCoeff m * s ^ m
    · exact hsum.tsum_eq_zero_add
    · have hsum' : ¬ Summable fun k : ℕ ↦ wrenchCoeff (k + 1) * s ^ (k + 1) :=
        fun h ↦ hsum ((summable_nat_add_iff 1).mp h)
      rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum']; simp [wrenchCoeff]
  rw [hs]; simp only [wrenchCoeff, ↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, show ∀ k : ℕ, k + 1 + 1 = k + 2 by intro k; omega]; rfl

private lemma abs_wrenchCoeff_le (m : ℕ) : |wrenchCoeff m| ≤ 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [wrenchCoeff]
  · simp only [wrenchCoeff, hm.ne', ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_div, abs_of_nonneg (zetaHat_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < m)]
    exact (div_le_div₀ (by norm_num) (zetaHat_le_three hm) zero_lt_one
      (by exact_mod_cast hm)).trans_eq (div_one _)

private lemma summable_abs_wrenchCoeff_mul_pow {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ |wrenchCoeff m| * r ^ m :=
  ((summable_geometric_of_lt_one hr hr1).mul_left 3).of_nonneg_of_le (fun _ ↦ by positivity)
    fun m ↦ mul_le_mul_of_nonneg_right (abs_wrenchCoeff_le m) (by positivity)

private lemma hasDerivAt_wrenchLog {s : ℝ} (hs : |s| < 1) :
    HasDerivAt wrenchLog (∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * zetaHat (k + 1) * s ^ k) s := by
  let r : ℝ := (|s| + 1) / 2
  have hd := hasDerivAt_powerSeries (show |s| < r by dsimp [r]; linarith)
    (summable_abs_wrenchCoeff_mul_pow (by dsimp [r]; linarith [abs_nonneg s])
      (by dsimp [r]; linarith))
  have heq : (fun u : ℝ ↦ ∑' n : ℕ, wrenchCoeff n * u ^ n) = wrenchLog :=
    funext fun u ↦ (wrenchLog_eq_tsum_wrenchCoeff u).symm
  rw [heq] at hd; refine hd.congr_deriv (tsum_congr fun k ↦ ?_)
  simp only [wrenchCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    show k + 1 + 1 = k + 2 by omega]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk1]

private lemma digamma_add_one_eq_tsum {s : ℝ} (hs : |s| < 1) :
    Real.digamma (s + 1) = -(∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * zetaHat (k + 1) * s ^ k) := by
  have hpoles : ∀ m : ℕ, ((s + 1 : ℝ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congr_arg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [(abs_lt.mp hs).1, Nat.cast_nonneg (α := ℝ) m]
  have hgauss_c := (Complex.summable_gaussSeries ((s + 1 : ℝ) : ℂ)).hasSum
  rw [← sub_eq_iff_eq_add'.mpr (Complex.digamma_eq_gaussSeries hpoles)] at hgauss_c
  have hgauss := Complex.hasSum_re hgauss_c
  rw [Complex.sub_re, Complex.digamma_ofReal, Complex.ofReal_re, Complex.neg_re,
    Complex.ofReal_re, sub_neg_eq_add] at hgauss
  let term : ℕ → ℕ → ℝ := fun n j ↦ (-1 : ℝ) ^ (j + 2) * s ^ (j + 1) / ((n : ℝ) + 1) ^ (j + 2)
  have hinner (n : ℕ) :
      HasSum (fun j : ℕ ↦ term n j)
        ((1 / (((n : ℂ) + 1) : ℂ) - 1 / (((s + 1 : ℝ) : ℂ) + n)).re) := by
    have hcast : (1 / (((n : ℂ) + 1) : ℂ) - 1 / (((s + 1 : ℝ) : ℂ) + n)) =
        ((1 / ((n : ℝ) + 1) - 1 / (s + 1 + n) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq_abs : |-s / ((n : ℝ) + 1)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hn1, div_lt_one hn1]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hshift := ((hasSum_nat_add_iff' 1).mpr
      (hasSum_geometric_of_abs_lt_one hq_abs)).mul_left (-(1 / ((n : ℝ) + 1)))
    simp only [Finset.sum_range_one, pow_zero] at hshift
    have hval : -(1 / ((n : ℝ) + 1)) * ((1 - -s / ((n : ℝ) + 1))⁻¹ - 1) =
        1 / ((n : ℝ) + 1) - 1 / (s + 1 + n) := by
      have hs_gt : -1 < s := (abs_lt.mp hs).1
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hs1n : s + 1 + (n : ℝ) ≠ 0 := by linarith
      have h1 : 1 - -s / ((n : ℝ) + 1) = (s + 1 + (n : ℝ)) / ((n : ℝ) + 1) := by
        field_simp [hn1.ne']; ring
      rw [h1, inv_div]; field_simp [hn1.ne', hs1n]; ring
    rw [hval] at hshift; refine hshift.congr_fun fun j ↦ ?_
    dsimp only [term]; rw [div_pow, neg_pow, pow_succ (-1 : ℝ), pow_succ ((n : ℝ) + 1)]
    field_simp [hn1.ne']; ring
  have habs_term (p : ℕ × ℕ) : |term p.1 p.2| = |s| ^ (p.2 + 1) / ((p.1 : ℝ) + 1) ^ (p.2 + 2) := by
    dsimp only [term]; rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ (p.2 + 2))]
  have hcol (j : ℕ) : Summable fun n : ℕ ↦ |s| ^ (j + 1) / ((n : ℝ) + 1) ^ (j + 2) := by
    have hs2 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr fun n ↦ by
        push_cast; ring
    refine (hs2.mul_left (|s| ^ (j + 1))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
  have hsummable_swap : Summable (fun p : ℕ × ℕ ↦ |term p.2 p.1|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun j ↦ (hcol j).congr fun n ↦ (habs_term (n, j)).symm, ?_⟩
    have houter : Summable fun j : ℕ ↦ 3 * (|s| ^ j * |s|) :=
      ((summable_geometric_of_lt_one (abs_nonneg s) hs).mul_right |s|).mul_left 3
    refine houter.of_nonneg_of_le (fun j ↦ tsum_nonneg fun _ ↦ abs_nonneg _) fun j ↦ ?_
    have htsum_j : (∑' n : ℕ, |term n j|) = |s| ^ (j + 1) * zetaHat (j + 2) := by
      rw [zetaHat_of_ne_one (by omega : j + 2 ≠ 1), ← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        rw [habs_term (n, j), div_eq_mul_inv]; dsimp only [Prod.fst, Prod.snd]; rw [one_div]
    rw [htsum_j, pow_succ]
    have hz := zetaHat_le_three (by omega : 1 ≤ j + 2)
    have hprod_nn : 0 ≤ |s| ^ j * |s| := by positivity
    nlinarith
  have hsummable_prod : Summable (fun p : ℕ × ℕ ↦ |term p.1 p.2|) :=
    (hsummable_swap.comp_injective Prod.swap_injective).congr fun _ ↦ rfl
  have h1 : Real.digamma (s + 1) + Real.eulerMascheroniConstant =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 2) * zetaHat (j + 2) * s ^ (j + 1) := by
    have hsum_inner : (∑' n : ℕ, ∑' j : ℕ, term n j) =
        Real.digamma (s + 1) + Real.eulerMascheroniConstant := by
      rw [← hgauss.tsum_eq]; exact tsum_congr fun n ↦ (hinner n).tsum_eq
    rw [← hsum_inner, Harmonic.tsum_comm_of_prod_summable_abs hsummable_prod]
    refine tsum_congr fun j ↦ ?_
    rw [zetaHat_of_ne_one (by omega : j + 2 ≠ 1), ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun n ↦ by dsimp only [term]; ring
  have hsum_rhs : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (k + 2) * zetaHat (k + 1) * s ^ k := by
    refine ((summable_geometric_of_lt_one (abs_nonneg s) hs).mul_left 3).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (zetaHat_nonneg _), abs_pow]
    exact mul_le_mul_of_nonneg_right (zetaHat_le_three (by omega)) (by positivity)
  rw [hsum_rhs.tsum_eq_zero_add]
  have h0 : (-1 : ℝ) ^ (0 + 2) * zetaHat (0 + 1) * s ^ 0 = Real.eulerMascheroniConstant := by simp
  have htail : (∑' b : ℕ, (-1 : ℝ) ^ (b + 1 + 2) * zetaHat (b + 1 + 1) * s ^ (b + 1)) =
      -(∑' j : ℕ, (-1 : ℝ) ^ (j + 2) * zetaHat (j + 2) * s ^ (j + 1)) := by
    rw [← tsum_neg]; exact tsum_congr fun b ↦ by
      rw [show b + 1 + 2 = (b + 2) + 1 by omega, show b + 1 + 1 = b + 2 by omega, pow_succ]; ring
  rw [h0, htail]; linarith

/-- Wrench's product-exponential identity for `(Γ(t + 1))⁻¹` on `|t| < 1`
(Equation `\label{80124b}`). -/
theorem inv_Gamma_add_one_eq_exp_tsum {t : ℝ} (ht : |t| < 1) :
    (Real.Gamma (t + 1))⁻¹ =
      Real.exp (∑' k : ℕ, (-1 : ℝ) ^ (k + 2) *
        (zetaHat (k + 1) / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (wrenchLog s) * Real.Gamma (s + 1)
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-1 : ℝ) 1) := fun s (hs : -1 < s ∧ s < 1) ↦
    ((hasDerivAt_wrenchLog (abs_lt.mpr hs)).exp.mul
      (hasDerivAt_Gamma_add_one hs.1)).differentiableAt.differentiableWithinAt
  have hg_deriv : (Set.Ioo (-1 : ℝ) 1).EqOn (deriv g) 0 := by
    intro s (hs : -1 < s ∧ s < 1)
    have hs_abs : |s| < 1 := abs_lt.mpr hs
    have hs1 : 0 < s + 1 := by linarith
    have hd1 := (hasDerivAt_wrenchLog hs_abs).exp
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.Gamma (u + 1))
        (Real.digamma (s + 1) * Real.Gamma (s + 1)) s := by
      refine (hasDerivAt_Gamma_add_one hs.1).congr_deriv ?_
      rw [Real.digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hs1).ne']
    change deriv ((fun u : ℝ ↦ Real.exp (wrenchLog u)) * fun u : ℝ ↦ Real.Gamma (u + 1)) s = 0
    rw [(hd1.mul hd2).deriv, digamma_add_one_eq_tsum hs_abs]; ring
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
    hg_diff hg_deriv (x := t) (y := 0) (abs_lt.mp ht) (by simp)
  have hg0 : g 0 = 1 := by simp [g, wrenchLog]
  rw [hg0] at hconst; dsimp only [g, wrenchLog] at hconst
  have hG_pos : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp ht).1])
  exact inv_eq_of_mul_eq_one_right (by linarith)

/-- Wrench's product-exponential expansion of `1 / Γ(t)` for `0 < |t| < 1`
(Equation `\label{80124a}`). -/
theorem inv_Gamma_eq_mul_exp_tsum {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 1) :
    (Real.Gamma t)⁻¹ =
      t * Real.exp (∑' k : ℕ, (-1 : ℝ) ^ (k + 2) *
        (zetaHat (k + 1) / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1)) := by
  rw [← inv_Gamma_add_one_eq_exp_tsum ht, Real.Gamma_add_one ht0, mul_inv,
    mul_inv_cancel_left₀ ht0]

private noncomputable def compCoeff (l n : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) n, ∏ i : Fin l, wrenchCoeff (k i)

private lemma compCoeff_zero (n : ℕ) : compCoeff 0 n = if n = 0 then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
  simp only [compCoeff, huniv, Finset.piAntidiag_empty]; split_ifs with hn <;> simp

private lemma compCoeff_succ (l n : ℕ) :
    compCoeff (l + 1) n = ∑ m ∈ Finset.range (n + 1), compCoeff l m * wrenchCoeff (n - m) := by
  dsimp only [compCoeff]
  have hsum_anti : (∑ m ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) m, ∏ i : Fin l, wrenchCoeff (k i)) *
        wrenchCoeff (n - m)) =
      ∑ x ∈ (Finset.antidiagonal n).sigma
        (fun p ↦ Finset.piAntidiag (Finset.univ : Finset (Fin l)) p.1),
          (∏ i : Fin l, wrenchCoeff (x.2 i)) * wrenchCoeff x.1.2 := by
    calc (∑ m ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) m,
            ∏ i : Fin l, wrenchCoeff (k i)) * wrenchCoeff (n - m))
        = ∑ p ∈ Finset.antidiagonal n,
            (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) p.1,
              ∏ i : Fin l, wrenchCoeff (k i)) * wrenchCoeff p.2 :=
          (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦
            (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) m,
              ∏ i : Fin l, wrenchCoeff (k i)) * wrenchCoeff r) n).symm
      _ = ∑ p ∈ Finset.antidiagonal n,
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) p.1,
              (∏ i : Fin l, wrenchCoeff (k i)) * wrenchCoeff p.2 := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      _ = _ := Finset.sum_sigma' (β := ℝ) _ _ _
  rw [hsum_anti]; symm
  refine Finset.sum_bij (M := ℝ)
    (s := (Finset.antidiagonal n).sigma
      (fun p ↦ Finset.piAntidiag (Finset.univ : Finset (Fin l)) p.1))
    (t := Finset.piAntidiag (Finset.univ : Finset (Fin (l + 1))) n)
    (fun (x : Σ p : ℕ × ℕ, Fin l → ℕ) _ ↦ @Fin.snoc l (fun _ ↦ ℕ) x.2 x.1.2)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun x _ ↦ ?_)
  · obtain ⟨⟨m, r⟩, k⟩ := x
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hx
    dsimp only at hx
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    have hsum_k : (∑ x, k x) = m := hx.2.1
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
  · obtain ⟨⟨m₁, r₁⟩, k₁⟩ := x₁; obtain ⟨⟨m₂, r₂⟩, k₂⟩ := x₂
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hx₁ hx₂
    dsimp only at hx₁ hx₂
    have hr : r₁ = r₂ := by simpa using congr_fun heq (Fin.last l)
    have hk : k₁ = k₂ := by ext i; simpa using congr_fun heq i.castSucc
    have hm : m₁ = m₂ := by omega
    subst hm; subst hr; subst hk; rfl
  · rw [Finset.mem_piAntidiag] at hk
    refine ⟨⟨(∑ i : Fin l, k i.castSucc, k (Fin.last l)), fun i ↦ k i.castSucc⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag]
      have hsum := hk.1; rw [Fin.sum_univ_castSucc] at hsum
      exact ⟨hsum, ⟨rfl, fun i _ ↦ Finset.mem_univ i⟩⟩
    · ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · obtain ⟨⟨m, r⟩, k⟩ := x
    rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma hasSum_compCoeff_pow (l : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ compCoeff l n * t ^ n) ((wrenchLog t) ^ l) ∧
      Summable fun n : ℕ ↦ ‖compCoeff l n * t ^ n‖ := by
  induction l with
  | zero =>
    have hs1 : HasSum (fun n : ℕ ↦ compCoeff 0 n * t ^ n) 1 := by
      simpa [compCoeff_zero] using
        (hasSum_single 0 fun n hn ↦ by simp [compCoeff_zero, hn] :
          HasSum (fun n : ℕ ↦ compCoeff 0 n * t ^ n) (compCoeff 0 0 * t ^ 0))
    exact ⟨by simpa using hs1, hs1.summable.norm⟩
  | succ l ih =>
    have hw : HasSum (fun n : ℕ ↦ wrenchCoeff n * t ^ n) (wrenchLog t) := by
      rw [wrenchLog_eq_tsum_wrenchCoeff]
      exact ((summable_abs_wrenchCoeff_mul_pow (abs_nonneg t) ht).of_norm_bounded fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]).hasSum
    have hw_norm : Summable fun n : ℕ ↦ ‖wrenchCoeff n * t ^ n‖ :=
      (summable_abs_wrenchCoeff_mul_pow (abs_nonneg t) ht).congr fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm ih.2 hw_norm
    rw [ih.1.tsum_eq, hw.tsum_eq, ← pow_succ] at hprod
    have hterm : (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 1), (compCoeff l m * t ^ m) * (wrenchCoeff (n - m) * t ^ (n - m))) =
          fun n : ℕ ↦ compCoeff (l + 1) n * t ^ n := by
      ext n; rw [compCoeff_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      calc (compCoeff l m * t ^ m) * (wrenchCoeff (n - m) * t ^ (n - m))
          = compCoeff l m * wrenchCoeff (n - m) * (t ^ m * t ^ (n - m)) := by ring
        _ = compCoeff l m * wrenchCoeff (n - m) * t ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hm_le]
    have hprod' : HasSum (fun n : ℕ ↦ compCoeff (l + 1) n * t ^ n) ((wrenchLog t) ^ (l + 1)) :=
      hterm ▸ hprod
    refine ⟨hprod', ?_⟩
    have hbound := (hasSum_sum_range_mul_of_summable_norm
      (ih.2.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (hw_norm.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).summable
    refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← congr_fun hterm n]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)

private lemma abs_compCoeff_le (l m : ℕ) : |compCoeff l m| ≤ 4 ^ m * 3 ^ l := by
  induction l generalizing m with
  | zero => simp only [compCoeff_zero, pow_zero, mul_one]; split_ifs <;> simp [one_le_pow₀]
  | succ l ih =>
    rw [compCoeff_succ, Finset.sum_range_succ, Nat.sub_self]
    simp only [wrenchCoeff, ↓reduceIte, mul_zero, add_zero]
    have hgeom : (∑ j ∈ Finset.range m, (2 : ℝ) ^ j) ≤ 2 ^ m := by
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; linarith
    calc |∑ j ∈ Finset.range m, compCoeff l j * wrenchCoeff (m - j)|
        ≤ ∑ j ∈ Finset.range m, |compCoeff l j * wrenchCoeff (m - j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, (4 ^ j * 3 ^ l) * (3 * 2 ^ (m - j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_; rw [abs_mul]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - j) := one_le_pow₀ (by norm_num)
          exact mul_le_mul (ih j) (by linarith [abs_wrenchCoeff_le (m - j)])
            (abs_nonneg _) (by positivity)
      _ = 3 ^ (l + 1) * 2 ^ m * ∑ j ∈ Finset.range m, (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := (Finset.mem_range.mp hj).le
          have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          have h2m : (2 : ℝ) ^ m = 2 ^ (m - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
          rw [h4, h2m, pow_succ (3 : ℝ) l]; ring
      _ ≤ 3 ^ (l + 1) * 2 ^ m * 2 ^ m := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 ^ m * 3 ^ (l + 1) := by
          rw [mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]; ring

private lemma powerSeries_coeff_eq_of_eqOn_ball {a b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : Summable fun n : ℕ ↦ |a n| * R ^ n) (hb : Summable fun n : ℕ ↦ |b n| * R ^ n)
    (heq : ∀ t : ℝ, |t| < R → (∑' n : ℕ, a n * t ^ n) = ∑' n : ℕ, b n * t ^ n) (n : ℕ) :
    a n = b n := by
  let c : ℕ → ℝ := fun m ↦ a m - b m
  suffices hc : c n = 0 from sub_eq_zero.mp hc
  have hc_sum : Summable fun m : ℕ ↦ |c m| * R ^ m :=
    (ha.add hb).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
      dsimp only [c]; have habs : |a m - b m| ≤ |a m| + |b m| := abs_sub _ _
      nlinarith [pow_nonneg hR.le m]
  have hc_zero : ∀ t : ℝ, |t| < R → (∑' m : ℕ, c m * t ^ m) = 0 := by
    intro t ht
    have hta : Summable fun m : ℕ ↦ a m * t ^ m :=
      (summable_of_bound_geometric hR ha ht).of_norm_bounded fun m ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]; exact le_rfl
    have htb : Summable fun m : ℕ ↦ b m * t ^ m :=
      (summable_of_bound_geometric hR hb ht).of_norm_bounded fun m ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]; exact le_rfl
    simp_rw [c, sub_mul]; rw [hta.tsum_sub htb, heq t ht, sub_self]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR
    have hr_lt : r < R := half_lt_self hR
    have htail_bound : Summable fun m : ℕ ↦ |c (n + 1 + m)| * r ^ m := by
      have hshift := (summable_nat_add_iff (n + 1)).mpr
        (summable_of_bound_geometric hR hc_sum
          (show |r| < R by rw [abs_of_pos hr_pos]; exact hr_lt))
      have hr_pow : r ^ (n + 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
      refine (hshift.mul_right (r ^ (n + 1))⁻¹).congr fun m ↦ ?_
      rw [abs_of_pos hr_pos, abs_abs, pow_add, Nat.add_comm m (n + 1)]; field_simp [hr_pow]
    let M : ℝ := ∑' m : ℕ, |c (n + 1 + m)| * r ^ m
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
    by_contra hne
    let δ : ℝ := min (r / 2) (|c n| / (2 * (M + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (div_pos (abs_pos.mpr hne) (by positivity))
    have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hδ_lt_R : |δ| < R := by rw [abs_of_pos hδ_pos]; exact hδ_lt_r.trans hr_lt
    have hsum_δ := hc_zero δ hδ_lt_R
    have hδ_summable : Summable fun m : ℕ ↦ c m * δ ^ m :=
      (summable_of_bound_geometric hR hc_sum hδ_lt_R).of_norm_bounded fun m ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]; exact le_rfl
    rw [← hδ_summable.sum_add_tsum_nat_add (n + 1)] at hsum_δ
    have hhead : ∑ m ∈ Finset.range (n + 1), c m * δ ^ m = c n * δ ^ n := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro m hm; rw [ih m (Finset.mem_range.mp hm), zero_mul]
    rw [hhead] at hsum_δ
    have htail_eq : ∑' m : ℕ, c (m + (n + 1)) * δ ^ (m + (n + 1)) =
        δ ^ n * (δ * ∑' m : ℕ, c (n + 1 + m) * δ ^ m) := by
      have h1 (m : ℕ) : c (m + (n + 1)) * δ ^ (m + (n + 1)) =
          (δ ^ n * δ) * (c (n + 1 + m) * δ ^ m) := by
        rw [Nat.add_comm m (n + 1), pow_add, pow_succ]; ring
      simp_rw [h1, tsum_mul_left, mul_assoc]
    rw [htail_eq, show c n * δ ^ n + δ ^ n * (δ * ∑' m : ℕ, c (n + 1 + m) * δ ^ m) =
      δ ^ n * (c n + δ * ∑' m : ℕ, c (n + 1 + m) * δ ^ m) by ring] at hsum_δ
    have hfac0 : c n + δ * ∑' m : ℕ, c (n + 1 + m) * δ ^ m = 0 :=
      (mul_eq_zero.mp hsum_δ).resolve_left (pow_ne_zero n hδ_pos.ne')
    have htail_le : |∑' m : ℕ, c (n + 1 + m) * δ ^ m| ≤ M := by
      have hterm_le (m : ℕ) : |c (n + 1 + m) * δ ^ m| ≤ |c (n + 1 + m)| * r ^ m := by
        rw [abs_mul, abs_pow, abs_of_pos hδ_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_lt_r.le m) (abs_nonneg _)
      have hs_abs := htail_bound.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
      calc |∑' m : ℕ, c (n + 1 + m) * δ ^ m|
          ≤ ∑' m : ℕ, |c (n + 1 + m) * δ ^ m| := by
            rw [← Real.norm_eq_abs]
            exact (norm_tsum_le_tsum_norm hs_abs).trans_eq (tsum_congr fun _ ↦ Real.norm_eq_abs _)
        _ ≤ M := Summable.tsum_le_tsum hterm_le hs_abs htail_bound
    have hcn_le : |c n| ≤ δ * M := by
      have h1 : c n = -(δ * ∑' m : ℕ, c (n + 1 + m) * δ ^ m) := eq_neg_of_add_eq_zero_left hfac0
      rw [h1, abs_neg, abs_mul, abs_of_pos hδ_pos]
      exact mul_le_mul_of_nonneg_left htail_le hδ_pos.le
    have hstrict : δ * M < |c n| := by
      calc δ * M
          ≤ (|c n| / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn
        _ < |c n| := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_pos.mpr hne]
    linarith

/-- Composition expansion of `c_n` for `n ≥ 1` (Proposition `\label{2812a}`(b)). -/
theorem recipGammaCoeff_eq_sum_compositions {n : ℕ} (hn : 1 ≤ n) :
    recipGammaCoeff n =
      ∑ l ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (n + l) / (l.factorial : ℝ)) *
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) n).filter (fun k ↦ ∀ i, 1 ≤ k i),
          ∏ i : Fin l, zetaHat (k i) / (k i : ℝ) := by
  let b : ℕ → ℝ := fun m ↦ ∑' l : ℕ, compCoeff l m / (l.factorial : ℝ)
  have hb_bound (m : ℕ) : |b m| ≤ 4 ^ m * Real.exp 3 := by
    have hsum_l : Summable fun l : ℕ ↦ 4 ^ m * (3 : ℝ) ^ l / (l.factorial : ℝ) := by
      simpa [mul_div_assoc] using
        (NormedSpace.expSeries_div_hasSum_exp (3 : ℝ)).summable.mul_left (4 ^ m)
    have hterm_le (l : ℕ) :
        |compCoeff l m / (l.factorial : ℝ)| ≤ 4 ^ m * (3 : ℝ) ^ l / (l.factorial : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < l.factorial)]
      exact div_le_div_of_nonneg_right (abs_compCoeff_le l m) (by positivity)
    have hsum_abs := hsum_l.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
    calc |b m| ≤ ∑' l : ℕ, |compCoeff l m / (l.factorial : ℝ)| := by
          rw [← Real.norm_eq_abs]
          exact (norm_tsum_le_tsum_norm hsum_abs).trans_eq (tsum_congr fun _ ↦ Real.norm_eq_abs _)
      _ ≤ ∑' l : ℕ, 4 ^ m * (3 : ℝ) ^ l / (l.factorial : ℝ) :=
          Summable.tsum_le_tsum hterm_le hsum_abs hsum_l
      _ = 4 ^ m * Real.exp 3 := by
          simp_rw [mul_div_assoc, tsum_mul_left,
            (NormedSpace.expSeries_div_hasSum_exp (3 : ℝ)).tsum_eq, Real.exp_eq_exp_ℝ]
  have hb_sum : Summable fun m : ℕ ↦ |b m| * (1 / 8 : ℝ) ^ m := by
    have hg : Summable fun m : ℕ ↦ Real.exp 3 * (1 / 2 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (Real.exp 3)
    refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    calc |b m| * (1 / 8 : ℝ) ^ m
        ≤ (4 ^ m * Real.exp 3) * (1 / 8 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (hb_bound m) (by positivity)
      _ = Real.exp 3 * (1 / 2 : ℝ) ^ m := by
          rw [← mul_comm (Real.exp 3), mul_assoc, ← mul_pow]; norm_num
  have hcoeff_eq : recipGammaCoeff n = b n := by
    refine powerSeries_coeff_eq_of_eqOn_ball (by norm_num : (0 : ℝ) < 1 / 8)
      (summable_norm_recipGammaCoeff (1 / 8) |>.congr fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)])
      hb_sum (fun t ht ↦ ?_) n
    have ht1 : |t| < 1 := lt_trans ht (by norm_num)
    rw [(hasSum_recipGammaCoeff t).tsum_eq, inv_Gamma_add_one_eq_exp_tsum ht1]
    change Real.exp (wrenchLog t) = ∑' m : ℕ, b m * t ^ m
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (wrenchLog t)).tsum_eq]
    have hprod_sum : Summable fun p : ℕ × ℕ ↦
        |compCoeff p.1 p.2 * t ^ p.2 / (p.1.factorial : ℝ)| := by
      rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
      have hgeom : Summable fun m : ℕ ↦ (4 * |t|) ^ m :=
        summable_geometric_of_lt_one (by positivity) (by linarith)
      have hrow_le (l m : ℕ) :
          |compCoeff l m * t ^ m / (l.factorial : ℝ)| ≤
            (3 ^ l / (l.factorial : ℝ)) * (4 * |t|) ^ m := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < l.factorial)]
        calc |compCoeff l m| * |t| ^ m / (l.factorial : ℝ)
            ≤ (4 ^ m * 3 ^ l) * |t| ^ m / (l.factorial : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_compCoeff_le l m)
                (by positivity)) (by positivity)
          _ = (3 ^ l / (l.factorial : ℝ)) * (4 * |t|) ^ m := by rw [mul_pow]; ring
      refine ⟨fun l ↦ (hgeom.mul_left (3 ^ l / (l.factorial : ℝ))).of_nonneg_of_le
          (fun _ ↦ abs_nonneg _) (hrow_le l), ?_⟩
      have houter : Summable fun l : ℕ ↦
            (∑' m : ℕ, (4 * |t|) ^ m) * ((3 : ℝ) ^ l / (l.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp (3 : ℝ)).summable.mul_left _
      refine houter.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) fun l ↦ ?_
      rw [mul_comm]
      calc (∑' m : ℕ, |compCoeff l m * t ^ m / (l.factorial : ℝ)|)
          ≤ ∑' m : ℕ, (3 ^ l / (l.factorial : ℝ)) * (4 * |t|) ^ m :=
            Summable.tsum_le_tsum (hrow_le l)
              ((hgeom.mul_left (3 ^ l / (l.factorial : ℝ))).of_nonneg_of_le
                (fun _ ↦ abs_nonneg _) (hrow_le l))
              (hgeom.mul_left (3 ^ l / (l.factorial : ℝ)))
        _ = (3 ^ l / (l.factorial : ℝ)) * ∑' m : ℕ, (4 * |t|) ^ m := tsum_mul_left
    have hl_eq (l : ℕ) : (wrenchLog t) ^ l / (l.factorial : ℝ) =
        ∑' m : ℕ, compCoeff l m * t ^ m / (l.factorial : ℝ) := by
      rw [← (hasSum_compCoeff_pow l ht1).1.tsum_eq, tsum_div_const]
    simp_rw [hl_eq]; rw [Harmonic.tsum_comm_of_prod_summable_abs hprod_sum]
    refine tsum_congr fun m ↦ ?_
    dsimp only [b]; rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  rw [hcoeff_eq]; dsimp only [b]
  have hvanish (l : ℕ) (hl : l ∉ Finset.Icc 1 n) : compCoeff l n / (l.factorial : ℝ) = 0 := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl
    rcases hl with hl0 | hln
    · have : l = 0 := by omega
      subst this; simp [compCoeff_zero, show n ≠ 0 by omega]
    · suffices h0 : compCoeff l n = 0 by simp [h0]
      dsimp only [compCoeff]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_piAntidiag] at hk; by_contra hne
      have hall : ∀ i : Fin l, 1 ≤ k i := fun i ↦ by
        by_contra hi; have hk0 : k i = 0 := by omega
        exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wrenchCoeff, hk0]))
      have hsum_ge : l ≤ ∑ i : Fin l, k i := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i
      have hsum_eq : ∑ i : Fin l, k i = n := hk.1
      omega
  rw [tsum_eq_sum hvanish]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [compCoeff]
  rw [div_eq_inv_mul, div_eq_mul_inv, mul_comm ((-1 : ℝ) ^ (n + l)), mul_assoc]
  congr 1
  have hfilt : (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) n,
      ∏ i : Fin l, wrenchCoeff (k i)) =
      ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) n).filter (fun k ↦ ∀ i, 1 ≤ k i),
        ∏ i : Fin l, wrenchCoeff (k i) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    rw [Finset.mem_filter, not_and] at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot hk; have hk0 : k i = 0 := by omega
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wrenchCoeff, hk0])
  rw [hfilt, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
  have hterm (i : Fin l) : wrenchCoeff (k i) =
      (-1 : ℝ) ^ (k i + 1) * (zetaHat (k i) / (k i : ℝ)) := by
    have hi : k i ≠ 0 := by have := hk.2 i; omega
    simp [wrenchCoeff, hi]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hk.1.1]

/-- Exponential-zeta product expansion of `x^t / Γ(t + 1)` on `|t| < 1`
(Proposition `\label{2812a}`(c)). -/
theorem rpow_div_Gamma_eq_exp_tsum {x t : ℝ} (hx : 0 < x) (ht : |t| < 1) :
    x ^ t / Real.Gamma (t + 1) =
      Real.exp ((Real.log x + Real.eulerMascheroniConstant) * t +
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 3) *
          (zetaHat (k + 2) / ((k + 2 : ℕ) : ℝ)) * t ^ (k + 2)) := by
  rw [div_eq_mul_inv, Real.rpow_def_of_pos hx, inv_Gamma_add_one_eq_exp_tsum ht, ← Real.exp_add]
  congr 1
  have hsum : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 2) * (zetaHat (k + 1) / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) := by
    have hg : Summable fun k : ℕ ↦ 3 * (|t| ^ k * |t|) :=
      ((summable_geometric_of_lt_one (abs_nonneg t) ht).mul_right |t|).mul_left 3
    refine hg.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div, abs_of_nonneg (zetaHat_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)),
      abs_pow, pow_succ]
    have hz : zetaHat (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ 3 :=
      (div_le_div₀ (by norm_num) (zetaHat_le_three (by omega))
        zero_lt_one (by exact_mod_cast (by omega : 1 ≤ k + 1))).trans_eq (div_one _)
    have hprod_nn : 0 ≤ |t| ^ k * |t| := by positivity
    nlinarith
  rw [hsum.tsum_eq_zero_add]
  have h0 : (-1 : ℝ) ^ (0 + 2) * (zetaHat (0 + 1) / ((0 + 1 : ℕ) : ℝ)) * t ^ (0 + 1) =
      Real.eulerMascheroniConstant * t := by simp
  have htail : (∑' b : ℕ, (-1 : ℝ) ^ (b + 1 + 2) *
      (zetaHat (b + 1 + 1) / ((b + 1 + 1 : ℕ) : ℝ)) * t ^ (b + 1 + 1)) =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 3) * (zetaHat (k + 2) / ((k + 2 : ℕ) : ℝ)) * t ^ (k + 2) :=
    tsum_congr fun b ↦ by rw [show b + 1 + 2 = b + 3 by omega, show b + 1 + 1 = b + 2 by omega]
  rw [h0, htail]; ring

end Papers.arxiv_2401_10004

end
