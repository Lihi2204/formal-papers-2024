module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia X. He, Matt P. Wand, "The Grouped
   Horseshoe distribution and its statistical properties", arXiv:2407.11423,
   https://arxiv.org/abs/2407.11423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Papers.arxiv_2407_11423.Density

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Score Function, Tail Robustness, and Posterior Mean Bounds for the Grouped Horseshoe

Formalizes Section 3.2, Result 3, and Section 8 of Virginia X. He and Matt P. Wand,
*The Grouped Horseshoe distribution and its statistical properties* (`arXiv:2407.11423`).
Main results: Humbert $\Phi_1$ representations, hierarchical marginal density
integrability, Fréchet score identity, tail
asymptotics and limit, and Tweedie's
posterior mean identity and uniform/$L^1$ shrinkage bound.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Real Set Topology
open scoped ENNReal Interval Nat RealInnerProductSpace

namespace Papers.arxiv_2407_11423

/-! ### Section 8.1: Bivariate Confluent Hypergeometric Function $\Phi_1$ -/

/-- Humbert's bivariate confluent hypergeometric function $\Phi_1(\alpha, \beta, \gamma, x, y) =
\sum_{m, n \ge 0} \frac{(\alpha)_{m+n} (\beta)_m x^m y^n}{(\gamma)_{m+n} m! n!}$ (GR 9.261). -/
@[expose] def humbertPhi1 (alpha beta gamma x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((ascPochhammer ℝ (p.1 + p.2)).eval alpha *
      (ascPochhammer ℝ p.1).eval beta * x ^ p.1 * y ^ p.2) /
    ((ascPochhammer ℝ (p.1 + p.2)).eval gamma * (p.1.factorial : ℝ) * (p.2.factorial : ℝ))

/-- Definitional unfolding lemma for `humbertPhi1`. -/
theorem humbertPhi1_def (alpha beta gamma x y : ℝ) :
    humbertPhi1 alpha beta gamma x y = ∑' p : ℕ × ℕ,
      ((ascPochhammer ℝ (p.1 + p.2)).eval alpha *
        (ascPochhammer ℝ p.1).eval beta * x ^ p.1 * y ^ p.2) /
      ((ascPochhammer ℝ (p.1 + p.2)).eval gamma * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := rfl

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with | zero => simp | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- At $x = 0$, $\Phi_1(\alpha, \beta, \gamma, 0, y)$ reduces to ${}_1F_1(\alpha, \gamma, y)$. -/
theorem humbertPhi1_zero_fourth (alpha beta gamma y : ℝ) :
    humbertPhi1 alpha beta gamma 0 y = (Complex.kummerM (alpha : ℂ) (gamma : ℂ) (y : ℂ)).re := by
  rw [humbertPhi1_def, Complex.kummerM_def]
  simp_rw [show ∀ n : ℕ, (ascPochhammer ℂ n).eval (alpha : ℂ) /
        ((ascPochhammer ℂ n).eval (gamma : ℂ) * (n ! : ℂ)) * (y : ℂ) ^ n =
      (((ascPochhammer ℝ n).eval alpha /
        ((ascPochhammer ℝ n).eval gamma * (n ! : ℝ)) * y ^ n : ℝ) : ℂ) from
    fun n ↦ by simp [ofReal_ascPochhammer_eval] ]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  refine tsum_eq_tsum_of_ne_zero_bij (α := ℝ) (fun n ↦ ((0, n.1) : ℕ × ℕ))
    (fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2) ?_ ?_
  · rintro ⟨m, n⟩ hne; rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨⟨n, fun h0 ↦ hne ?_⟩, rfl⟩
      simp only [zero_add, ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero,
        Nat.factorial_zero, Nat.cast_one]; rw [← h0]; ring
    · simp [zero_pow hm.ne'] at hne
  · intro ⟨n, _⟩; simp only [zero_add, ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero,
      Nat.factorial_zero, Nat.cast_one]; ring

private lemma ascPochhammer_eval_neg_sub_add_one (m : ℕ) (beta : ℝ) :
    (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval (-beta - m + 1) = (ascPochhammer ℝ m).eval beta := by
  induction m generalizing beta with
  | zero => simp [ascPochhammer_zero]
  | succ m ih =>
    nth_rw 1 [ascPochhammer_succ_left]
    rw [ascPochhammer_succ_eval, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show -beta - ((m + 1 : ℕ) : ℝ) + 1 + 1 = -beta - (m : ℝ) + 1 by push_cast; ring, pow_succ]
    calc (-1 : ℝ) ^ m * -1 *
          ((-beta - ((m + 1 : ℕ) : ℝ) + 1) * (ascPochhammer ℝ m).eval (-beta - (m : ℝ) + 1))
        = -((-beta - ((m + 1 : ℕ) : ℝ) + 1) *
            ((-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval (-beta - (m : ℝ) + 1))) := by ring
      _ = -((-beta - ((m + 1 : ℕ) : ℝ) + 1) * (ascPochhammer ℝ m).eval beta) := by rw [ih]
      _ = (ascPochhammer ℝ m).eval beta * (beta + (m : ℝ)) := by push_cast; ring
private lemma ringChoose_neg_eq_ascPochhammer (beta : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ m * Ring.choose (-beta) m = (ascPochhammer ℝ m).eval beta / (m ! : ℝ) := by
  simp only [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul]
  rw [mul_left_comm ((-1 : ℝ) ^ m), ascPochhammer_eval_neg_sub_add_one, div_eq_inv_mul]
private lemma summable_norm_ascPochhammer_mul_pow (beta : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ |((ascPochhammer ℝ m).eval beta / (m ! : ℝ))| * r ^ m) := by
  have hmem : r ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ (-beta)).radius :=
    Metric.eball_subset_eball (binomialSeries_radius_ge_one (𝕂 := ℝ) (𝔸 := ℝ) (a := -beta))
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hr0]
          exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((binomialSeries ℝ (-beta)).summable_norm_apply hmem).congr fun m ↦ ?_
  have hcoeff : |Ring.choose (-beta) m| = |((ascPochhammer ℝ m).eval beta / (m ! : ℝ))| := by
    simpa [abs_mul, abs_pow] using congrArg abs (ringChoose_neg_eq_ascPochhammer beta m)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0, hcoeff]
private lemma hasSum_one_sub_rpow_neg (beta : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasSum (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval beta / (m ! : ℝ)) * w ^ m)
      ((1 - w) ^ (-beta)) := by
  have hR := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -beta)).hasSum
    (y := -w) (by rw [Metric.mem_eball, edist_dist, dist_zero_right]
                  exact ENNReal.ofReal_lt_one.mpr (by simpa [norm_neg, Real.norm_eq_abs] using hw))
  simp only [zero_sub, ← sub_eq_add_neg] at hR; refine hR.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_pow, ← mul_assoc, mul_comm (Ring.choose (-beta) m), ringChoose_neg_eq_ascPochhammer]
private lemma summable_norm_cauchy_bchf (beta x y : ℝ) (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ ‖∑ m ∈ range (k + 1),
      ((ascPochhammer ℝ m).eval beta * x ^ m * y ^ (k - m)) / ((m ! : ℝ) * ((k - m)! : ℝ))‖) := by
  refine (summable_norm_sum_mul_range_of_summable_norm
    (f := fun m ↦ ((ascPochhammer ℝ m).eval beta / (m ! : ℝ)) * x ^ m)
    (g := fun n ↦ y ^ n / (n ! : ℝ))
    ((summable_norm_ascPochhammer_mul_pow beta (abs_nonneg x) hx).congr fun m ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow])
    ((Real.summable_pow_div_factorial |y|).congr fun n ↦ by
      simp only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast])).congr fun k ↦ ?_
  congr 1; exact sum_congr rfl fun m _ ↦ by ring
private lemma hasSum_cauchy_bchf (beta x y t : ℝ) (hx : |x| < 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ t ^ k * (∑ m ∈ range (k + 1),
      ((ascPochhammer ℝ m).eval beta * x ^ m * y ^ (k - m)) / ((m ! : ℝ) * ((k - m)! : ℝ))))
      ((1 - x * t) ^ (-beta) * Real.exp (y * t)) := by
  have hxt : |x * t| < 1 := by rw [abs_mul, abs_of_pos ht.1]; nlinarith [abs_nonneg x, ht.2]
  have hs1 : HasSum (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval beta / (m ! : ℝ)) * x ^ m * t ^ m)
      ((1 - x * t) ^ (-beta)) :=
    (hasSum_one_sub_rpow_neg beta hxt).congr_fun fun m ↦ by rw [mul_pow]; ring
  have hs2 : HasSum (fun n : ℕ ↦ (y ^ n / (n ! : ℝ)) * t ^ n) (Real.exp (y * t)) := by
    have he := NormedSpace.expSeries_div_hasSum_exp (y * t)
    rw [← Real.exp_eq_exp_ℝ] at he; exact he.congr_fun fun n ↦ by rw [mul_pow]; ring
  have ha : Summable (fun m ↦ ‖((ascPochhammer ℝ m).eval beta / (m ! : ℝ)) * x ^ m * t ^ m‖) :=
    (summable_norm_ascPochhammer_mul_pow beta (mul_nonneg (abs_nonneg x) ht.1.le)
      (by nlinarith [abs_nonneg x, ht.2])).congr fun m ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1, mul_pow]; ring
  have hb : Summable (fun n ↦ ‖(y ^ n / (n ! : ℝ)) * t ^ n‖) :=
    (Real.summable_pow_div_factorial (|y| * t)).congr fun n ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos ht.1,
        mul_pow]; ring
  have hprod := hasSum_sum_range_mul_of_summable_norm ha hb
  rw [hs1.tsum_eq, hs2.tsum_eq] at hprod
  refine hprod.congr_fun fun k ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
  rw [← show t ^ m * t ^ (k - m) = t ^ k by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))] ]; ring
private lemma ascPochhammer_eval_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with | zero => simp | succ k ih => rw [ascPochhammer_succ_eval]; positivity
private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval x := by
  induction k with | zero => simp | succ k ih => rw [ascPochhammer_succ_eval]; positivity
private lemma ascPochhammer_eval_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (ascPochhammer ℝ k).eval a ≤ (ascPochhammer ℝ k).eval b := by
  induction k with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have := ascPochhammer_eval_nonneg_of_nonneg ha k
    have := ascPochhammer_eval_nonneg_of_nonneg (ha.trans hab) k; gcongr
private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = (ascPochhammer ℝ k).eval a * Real.Gamma a :=
  (div_eq_iff (Real.Gamma_pos_of_pos ha).ne').mp
    (Real.Gamma_add_nat_div_Gamma_eq a fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
private lemma beta_ratio_eq_ascPochhammer_div {alpha gamma : ℝ} (halpha : 0 < alpha)
    (hag : alpha < gamma) (k : ℕ) :
    (Real.Gamma alpha * Real.Gamma (gamma - alpha) / Real.Gamma gamma)⁻¹ *
      ProbabilityTheory.beta (alpha + k) (gamma - alpha) =
      (ascPochhammer ℝ k).eval alpha / (ascPochhammer ℝ k).eval gamma := by
  have hg : 0 < gamma := halpha.trans hag
  rw [ProbabilityTheory.beta, show alpha + (k : ℝ) + (gamma - alpha) = gamma + k by ring,
    gamma_add_nat_eq_ascPochhammer_mul_gamma halpha k,
    gamma_add_nat_eq_ascPochhammer_mul_gamma hg k]
  field_simp [(Real.Gamma_pos_of_pos halpha).ne', (Real.Gamma_pos_of_pos hg).ne',
    (Real.Gamma_pos_of_pos (sub_pos.mpr hag)).ne', (ascPochhammer_eval_pos_of_pos hg k).ne']
private def bchfTerm (alpha beta gamma x y : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((ascPochhammer ℝ (p.1 + p.2)).eval alpha *
    (ascPochhammer ℝ p.1).eval beta * x ^ p.1 * y ^ p.2) /
  ((ascPochhammer ℝ (p.1 + p.2)).eval gamma * (p.1.factorial : ℝ) * (p.2.factorial : ℝ))

private lemma hasSum_antidiagonal_bchfTerm {alpha gamma : ℝ} (halpha : 0 < alpha)
    (hag : alpha < gamma) (beta : ℝ) {x : ℝ} (hx : |x| < 1) (y : ℝ) :
    HasSum (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, bchfTerm alpha beta gamma x y p)
      ((Real.Gamma alpha * Real.Gamma (gamma - alpha) / Real.Gamma gamma)⁻¹ *
        ∫ t in (0 : ℝ)..1, t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) *
          (1 - x * t) ^ (-beta) * Real.exp (y * t)) := by
  have hbeta := hasSum_beta_power_series halpha (sub_pos.mpr hag)
    (summable_norm_cauchy_bchf beta x y hx)
    (f := fun t ↦
      t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) * (1 - x * t) ^ (-beta) * Real.exp (y * t))
    fun t ht ↦ by
      have hmul := (hasSum_cauchy_bchf beta x y t hx ht).mul_left
        (t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1))
      rw [← mul_assoc] at hmul; exact hmul.congr_fun fun k ↦ by rw [smul_eq_mul]; ring
  refine (hbeta.mul_left
    (Real.Gamma alpha * Real.Gamma (gamma - alpha) / Real.Gamma gamma)⁻¹).congr_fun fun k ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, beta_ratio_eq_ascPochhammer_div halpha hag k,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m n ↦ bchfTerm alpha beta gamma x y (m, n)) k, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_; dsimp only [bchfTerm]
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm)), div_mul_div_comm]; ring

/-- **Gradshteyn–Ryzhik 3.385**: Euler Beta integral representation of
$\Phi_1(\alpha, \beta, \gamma, x, y)$ for $0 < \alpha < \gamma$ and $|x| < 1$. -/
theorem integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_mul_exp
    {alpha gamma : ℝ} (halpha : 0 < alpha) (hag : alpha < gamma) (beta : ℝ) {x : ℝ} (hx : |x| < 1)
    (y : ℝ) :
    ∫ t in (0 : ℝ)..1,
      t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) * (1 - x * t) ^ (-beta) * Real.exp (y * t) =
      (Real.Gamma alpha * Real.Gamma (gamma - alpha) / Real.Gamma gamma) *
        humbertPhi1 alpha beta gamma x y := by
  have hg : 0 < gamma := halpha.trans hag
  have hpref : Real.Gamma alpha * Real.Gamma (gamma - alpha) / Real.Gamma gamma ≠ 0 :=
    div_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos halpha).ne'
      (Real.Gamma_pos_of_pos (sub_pos.mpr hag)).ne') (Real.Gamma_pos_of_pos hg).ne'
  suffices h : (Real.Gamma alpha * Real.Gamma (gamma - alpha) / Real.Gamma gamma)⁻¹ *
      ∫ t in (0 : ℝ)..1,
        t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) * (1 - x * t) ^ (-beta) * Real.exp (y * t) =
      humbertPhi1 alpha beta gamma x y by rw [← h, mul_inv_cancel_left₀ hpref]
  have hsumm_prod : Summable (bchfTerm alpha beta gamma x y) := by
    refine Summable.of_norm_bounded ((summable_norm_ascPochhammer_mul_pow beta (abs_nonneg x)
        hx).mul_of_nonneg (Real.summable_pow_div_factorial |y|)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun p ↦ ?_
    have h1 := ascPochhammer_eval_pos_of_pos halpha (p.1 + p.2)
    have h2 := ascPochhammer_eval_pos_of_pos hg (p.1 + p.2); dsimp only [bchfTerm]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos h1, abs_of_pos h2, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast,
      show (ascPochhammer ℝ (p.1 + p.2)).eval alpha * |(ascPochhammer ℝ p.1).eval beta| *
          |x| ^ p.1 * |y| ^ p.2 /
          ((ascPochhammer ℝ (p.1 + p.2)).eval gamma * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) =
        ((ascPochhammer ℝ (p.1 + p.2)).eval alpha / (ascPochhammer ℝ (p.1 + p.2)).eval gamma) *
          ((|(ascPochhammer ℝ p.1).eval beta| / (p.1.factorial : ℝ) * |x| ^ p.1) *
            (|y| ^ p.2 / (p.2.factorial : ℝ))) by ring, abs_div, Nat.abs_cast]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one h2).mpr (ascPochhammer_eval_le_of_le halpha.le hag.le (p.1 + p.2)))
  have hsig := hsumm_prod.comp_injective Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.injective
  rw [show humbertPhi1 alpha beta gamma x y = ∑' p : ℕ × ℕ, bchfTerm alpha beta gamma x y p
        from rfl,
    ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (bchfTerm alpha beta gamma x y)]
  refine ((hsig.tsum_sigma' fun k ↦ (hasSum_fintype _).summable).trans ?_).symm
  rw [show (fun k : ℕ ↦ ∑' p : Finset.antidiagonal k, (bchfTerm alpha beta gamma x y ∘
          Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨k, p⟩) =
      (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, bchfTerm alpha beta gamma x y p) from
    funext fun k ↦ by rw [tsum_fintype]; exact Finset.sum_coe_sort _ _]
  exact (hasSum_antidiagonal_bchfTerm halpha hag beta hx y).tsum_eq

/-- Euler Beta integral formula for `humbertPhi1` ($0 < \alpha < \gamma$, $|x| < 1$). -/
theorem humbertPhi1_eq_euler_integral
    {alpha gamma : ℝ} (halpha : 0 < alpha) (hag : alpha < gamma) (beta : ℝ) {x : ℝ} (hx : |x| < 1)
    (y : ℝ) :
    humbertPhi1 alpha beta gamma x y =
      (Real.Gamma gamma / (Real.Gamma alpha * Real.Gamma (gamma - alpha))) * ∫ t in (0 : ℝ)..1,
          t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) * (1 - x * t) ^ (-beta) *
            Real.exp (y * t) := by
  rw [integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_mul_exp halpha hag beta hx y]
  field_simp [(Real.Gamma_pos_of_pos halpha).ne',
    (Real.Gamma_pos_of_pos (sub_pos.mpr hag)).ne', (Real.Gamma_pos_of_pos (halpha.trans hag)).ne']

/-- **Corrected Gordy (1998) $\Phi_1$–${}_1F_1$ representation**:
$\Phi_1(\alpha, \beta, \gamma, x, y) = \exp(y)\sum_{n=0}^\infty
\frac{(\alpha)_n (\beta)_n x^n}{(\gamma)_n n!}\,{}_1F_1(\gamma - \alpha, \gamma + n, -y)$. -/
theorem humbertPhi1_eq_tsum_kummerM
    {alpha gamma : ℝ} (halpha : 0 < alpha) (hag : alpha < gamma) (beta : ℝ) {x : ℝ} (hx : |x| < 1)
    (y : ℝ) :
    humbertPhi1 alpha beta gamma x y = Real.exp y * ∑' n : ℕ,
      (((ascPochhammer ℝ n).eval alpha * (ascPochhammer ℝ n).eval beta * x ^ n) /
        ((ascPochhammer ℝ n).eval gamma * (n ! : ℝ))) *
        (Complex.kummerM ((gamma - alpha : ℝ) : ℂ) ((gamma + n : ℝ) : ℂ) ((-y : ℝ) : ℂ)).re := by
  have hga : 0 < gamma - alpha := sub_pos.mpr hag; have hg : 0 < gamma := halpha.trans hag
  let w : ℝ → ℝ := fun t ↦ t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) * Real.exp (y * t)
  have hw_int : IntervalIntegrable w volume 0 1 :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow halpha hga ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩).mul_continuousOn (by fun_prop)
  let c : ℕ → ℝ := fun n ↦ ((ascPochhammer ℝ n).eval beta / (n ! : ℝ)) * x ^ n
  have hc : Summable (fun n ↦ |c n|) :=
    (summable_norm_ascPochhammer_mul_pow beta (abs_nonneg x) hx).congr fun n ↦ by
      simp only [c, abs_mul, abs_pow]
  let F : ℕ → ℝ → ℝ := fun n ↦ (fun t ↦ c n * t ^ n) * w; let B : ℕ → ℝ → ℝ := fun n t ↦ |c n| * w t
  have h_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence B
    (fun n ↦ (Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ c n * t ^ n)).mul
      (by rw [Set.uIoc_of_le zero_le_one]; exact hw_int.1.aestronglyMeasurable))
    (fun n ↦ by
      filter_upwards [h_ae] with t ht hmem; obtain ⟨ht0, ht1⟩ := ht hmem
      have hw_nn : 0 ≤ w t := by dsimp only [w]; positivity
      dsimp only [F, B]; rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos ht0, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0.le ht1.le)) hw_nn)
    (Eventually.of_forall fun t _ ↦ hc.mul_right (w t))
    (by rw [show (fun t ↦ ∑' n, B n t) = fun t ↦ (∑' n, |c n|) * w t from
          funext fun _ ↦ tsum_mul_right]; exact hw_int.const_mul _)
    (by filter_upwards [h_ae] with t ht hmem; obtain ⟨ht0, ht1⟩ := ht hmem
        have hxt : |x * t| < 1 := by rw [abs_mul, abs_of_pos ht0]; nlinarith [abs_nonneg x, ht1]
        exact ((hasSum_one_sub_rpow_neg beta hxt).mul_right (w t)).congr_fun fun n ↦ by
          dsimp only [F, c, w]; rw [Pi.mul_apply, mul_pow]; ring)
  rw [humbertPhi1_eq_euler_integral halpha hag beta hx y,
    show (∫ t in (0 : ℝ)..1, t ^ (alpha - 1) * (1 - t) ^ (gamma - alpha - 1) *
        (1 - x * t) ^ (-beta) * Real.exp (y * t)) =
      ∫ t in (0 : ℝ)..1, (1 - x * t) ^ (-beta) * w t from
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [w]; ring,
    ← hdom.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have han : 0 < alpha + n := by positivity
  have hgn : 0 < gamma + n := by positivity
  have hint_n : ∫ t in (0 : ℝ)..1, F n t =
      c n * (ProbabilityTheory.beta (alpha + n) (gamma - alpha) * (Real.exp y *
        (Complex.kummerM ((gamma - alpha : ℝ) : ℂ) ((gamma + n : ℝ) : ℂ)
          ((-y : ℝ) : ℂ)).re)) := by
    have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → F n t = c n * (Real.exp (y * t) *
        t ^ (alpha + n - 1) * (1 - t) ^ ((gamma + n) - (alpha + n) - 1)) := by
      rw [Set.uIoc_of_le zero_le_one]; filter_upwards with t ht; dsimp only [F, w]
      rw [Pi.mul_apply, show (gamma + (n : ℝ)) - (alpha + (n : ℝ)) - 1 = gamma - alpha - 1 by ring,
        ← show t ^ n * t ^ (alpha - 1) = t ^ (alpha + n - 1) by
          rw [← Real.rpow_natCast t n, ← Real.rpow_add ht.1]; congr 1; ring]; ring
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]; congr 1
    have hk := Real.kummerM_eq_euler_integral han (by linarith : alpha + n < gamma + n) y
    have htr := Real.kummerM_kummer_transform (alpha + n) (b := gamma + n)
      (fun k ↦ by positivity) y
    rw [show (gamma + (n : ℝ)) - (alpha + (n : ℝ)) = gamma - alpha by ring] at hk htr
    rw [htr, Real.kummerM_def] at hk
    rw [intervalIntegral.integral_congr (a := 0) (b := 1) fun t _ ↦ by
          rw [show (gamma + (n : ℝ)) - (alpha + (n : ℝ)) - 1 = gamma - alpha - 1 by ring],
      ProbabilityTheory.beta, show alpha + (n : ℝ) + (gamma - alpha) = gamma + n by ring, hk]
    field_simp [(Real.Gamma_pos_of_pos han).ne', (Real.Gamma_pos_of_pos hga).ne',
      (Real.Gamma_pos_of_pos hgn).ne']
  rw [hint_n, ProbabilityTheory.beta, show alpha + (n : ℝ) + (gamma - alpha) = gamma + n by ring,
    gamma_add_nat_eq_ascPochhammer_mul_gamma halpha n,
    gamma_add_nat_eq_ascPochhammer_mul_gamma hg n]; dsimp only [c]
  field_simp [(Real.Gamma_pos_of_pos halpha).ne', (Real.Gamma_pos_of_pos hg).ne',
    (Real.Gamma_pos_of_pos hga).ne', (ascPochhammer_eval_pos_of_pos hg n).ne']

/-! ### Section 8.2–8.4: Marginal Density, Score Function, and $\Phi_1$ Representations -/

/-- Auxiliary marginal scale integral $\mathcal{C}(a, b)$. -/
@[expose] def ghsMarginalC (d : ℕ) (a b : ℝ) : ℝ :=
  ∫ lam in Ioi (0 : ℝ),
    Real.exp (-a / (1 + lam ^ 2 * b)) / ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1))

/-- Definitional unfolding lemma for `ghsMarginalC`. -/
theorem ghsMarginalC_def (d : ℕ) (a b : ℝ) :
    ghsMarginalC d a b = ∫ lam in Ioi (0 : ℝ), Real.exp (-a / (1 + lam ^ 2 * b)) /
        ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1)) := rfl

/-- Derivative auxiliary integral $\mathcal{D}(a, b)$. -/
@[expose] def ghsMarginalD (d : ℕ) (a b : ℝ) : ℝ :=
  ∫ lam in Ioi (0 : ℝ),
    Real.exp (-a / (1 + lam ^ 2 * b)) / ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2 + 1) * (lam ^ 2 + 1))

/-- Definitional unfolding lemma for `ghsMarginalD`. -/
theorem ghsMarginalD_def (d : ℕ) (a b : ℝ) :
    ghsMarginalD d a b = ∫ lam in Ioi (0 : ℝ), Real.exp (-a / (1 + lam ^ 2 * b)) /
        ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2 + 1) * (lam ^ 2 + 1)) := rfl

private lemma ghsMarginalD_eq_ghsMarginalC_add_two (d : ℕ) (a b : ℝ) :
    ghsMarginalD d a b = ghsMarginalC (d + 2) a b :=
  setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 3; push_cast; ring
private lemma integrableOn_Ioi_one_div_sq_add_one :
    IntegrableOn (fun lam : ℝ ↦ (lam ^ 2 + 1)⁻¹) (Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun (integrableOn_Ioi_halfCauchyPDFReal.const_mul (Real.pi / 2))
    (fun lam hlam ↦ by rw [halfCauchyPDFReal_of_pos hlam]; field_simp [Real.pi_ne_zero]; ring)
    measurableSet_Ioi
private lemma norm_exp_div_rpow_le {a b x p : ℝ} (hb : 0 < b) (ha : |a| ≤ x) (hp : 0 ≤ p)
    (lam : ℝ) :
    ‖Real.exp (-a / (1 + lam ^ 2 * b)) / ((1 + lam ^ 2 * b) ^ p * (lam ^ 2 + 1))‖ ≤
      Real.exp x * (lam ^ 2 + 1)⁻¹ := by
  have h1 : 1 ≤ 1 + lam ^ 2 * b := by nlinarith [sq_nonneg lam]
  have hexp : Real.exp (-a / (1 + lam ^ 2 * b)) ≤ Real.exp x :=
    Real.exp_le_exp.mpr
      ((div_le_iff₀ (by linarith)).mpr (by nlinarith [neg_abs_le a, le_abs_self a]))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_div₀ (by positivity) hexp (by positivity)
    (mul_le_mul_of_nonneg_right (Real.one_le_rpow h1 hp) (by positivity))).trans_eq (by ring)
private lemma integrableOn_ghsMarginalC (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun lam : ℝ ↦
      Real.exp (-a / (1 + lam ^ 2 * b)) / ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1)))
      (Ioi (0 : ℝ)) :=
  (integrableOn_Ioi_one_div_sq_add_one.const_mul (Real.exp |a|)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall fun lam ↦ norm_exp_div_rpow_le hb le_rfl (by positivity) lam)
/-- Strict positivity $0 < \mathcal{C}(a, b)$ for $b > 0$. -/
theorem ghsMarginalC_pos (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) : 0 < ghsMarginalC d a b := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_ghsMarginalC d a hb)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _; positivity
  · exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)))
      (measure_mono fun lam (hlam : 0 < lam) ↦ ⟨(by positivity : 0 < Real.exp (-a /
        (1 + lam ^ 2 * b)) / ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1))).ne', hlam⟩)
/-- Strict positivity $0 < \mathcal{D}(a, b)$ for $b > 0$. -/
theorem ghsMarginalD_pos (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) : 0 < ghsMarginalD d a b := by
  rw [ghsMarginalD_eq_ghsMarginalC_add_two]; exact ghsMarginalC_pos (d + 2) a hb
/-- Pointwise dominance $\mathcal{D}(a, b) \le \mathcal{C}(a, b)$ for $b > 0$. -/
theorem ghsMarginalD_le_ghsMarginalC (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ghsMarginalD d a b ≤ ghsMarginalC d a b := by
  refine setIntegral_mono_on (IntegrableOn.congr_fun (integrableOn_ghsMarginalC (d + 2) a hb)
      (fun _ _ ↦ by congr 3; push_cast; ring) measurableSet_Ioi)
    (integrableOn_ghsMarginalC d a hb) measurableSet_Ioi fun lam _ ↦ ?_
  have h1 : 1 ≤ 1 + lam ^ 2 * b := by nlinarith [sq_nonneg lam]
  have hpow := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (d : ℝ) / 2 ≤ (d : ℝ) / 2 + 1)
  gcongr
/-- Marginal density $\mathfrak{p}(\mathbf{y})$ under model. -/
@[expose] def ghsScaledMarginalPDFReal (d : ℕ) (tau : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) *
    ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2)
/-- Definitional unfolding lemma for `ghsScaledMarginalPDFReal`. -/
theorem ghsScaledMarginalPDFReal_def (d : ℕ) (tau : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ghsScaledMarginalPDFReal d tau y = (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) *
        ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2) := rfl
/-- Strict positivity $0 < \mathfrak{p}(\mathbf{y})$ for $\tau > 0$. -/
theorem ghsScaledMarginalPDFReal_pos (d : ℕ) {tau : ℝ} (htau : 0 < tau)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < ghsScaledMarginalPDFReal d tau y :=
  mul_pos (by positivity) (ghsMarginalC_pos d (‖y‖ ^ 2 / 2) (sq_pos_of_pos htau))
private lemma measurable_isotropicGaussianPDFReal (d : ℕ) {v : ℝ} (hv : 0 < v) :
    Measurable (isotropicGaussianPDFReal d v) := by
  rw [show isotropicGaussianPDFReal d v = fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v)) from
    funext fun x ↦ isotropicGaussianPDFReal_of_pos d hv x]; fun_prop
private lemma integrable_isotropicGaussianPDFReal (d : ℕ) {v : ℝ} (hv : 0 < v) :
    Integrable (isotropicGaussianPDFReal d v) := by
  refine ⟨(measurable_isotropicGaussianPDFReal d hv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖isotropicGaussianPDFReal d v x‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) from
      funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (isotropicGaussianPDFReal_nonneg _ _ x),
          TauCeti.Probability.multivariateGaussianPDF_def,
          isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal d hv x],
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul hv : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) 0]
  exact measure_lt_top _ _

private lemma gaussian_product_complete_square (d : ℕ) {v : ℝ} (hv : 0 < v)
    (y theta : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDFReal d 1 (y - theta) * isotropicGaussianPDFReal d v theta =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + v) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖y‖ ^ 2 / 2) / (1 + v))) *
        isotropicGaussianPDFReal d (v / (1 + v)) (theta - (v / (1 + v)) • y) := by
  have h1v : 0 < 1 + v := by linarith
  have hv_eff : 0 < v / (1 + v) := div_pos hv h1v
  rw [isotropicGaussianPDFReal_of_pos d zero_lt_one, isotropicGaussianPDFReal_of_pos d hv,
    isotropicGaussianPDFReal_of_pos d hv_eff]
  have hpref : (2 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (2 * Real.pi * v) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + v) ^ (-(d : ℝ) / 2) *
        (2 * Real.pi * (v / (1 + v))) ^ (-(d : ℝ) / 2) := by
    rw [mul_one, Real.mul_rpow (by positivity) hv.le, Real.mul_rpow (by positivity) hv_eff.le,
      Real.div_rpow hv.le h1v.le]
    field_simp [(by positivity : (1 + v) ^ (-(d : ℝ) / 2) ≠ 0)]
  have hexp : Real.exp (-‖y - theta‖ ^ 2 / (2 * 1)) * Real.exp (-‖theta‖ ^ 2 / (2 * v)) =
      Real.exp (-(‖y‖ ^ 2 / 2) / (1 + v)) *
        Real.exp (-‖theta - (v / (1 + v)) • y‖ ^ 2 / (2 * (v / (1 + v)))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [norm_sub_sq_real y theta, norm_sub_sq_real, inner_smul_right, real_inner_comm theta y,
      norm_smul, Real.norm_eq_abs, abs_of_pos hv_eff]
    field_simp [hv.ne', h1v.ne']; ring
  calc ((2 * Real.pi * 1) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - theta‖ ^ 2 / (2 * 1))) *
        ((2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖theta‖ ^ 2 / (2 * v)))
      = ((2 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (2 * Real.pi * v) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-‖y - theta‖ ^ 2 / (2 * 1)) * Real.exp (-‖theta‖ ^ 2 / (2 * v))) := by ring
    _ = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + v) ^ (-(d : ℝ) / 2) *
          (2 * Real.pi * (v / (1 + v))) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-(‖y‖ ^ 2 / 2) / (1 + v)) *
            Real.exp (-‖theta - (v / (1 + v)) • y‖ ^ 2 / (2 * (v / (1 + v))))) := by
        rw [hpref, hexp]
    _ = _ := by ring

private lemma integral_gaussian_prod {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ theta : EuclideanSpace ℝ (Fin d),
      isotropicGaussianPDFReal d 1 (y - theta) * isotropicGaussianPDFReal d v theta =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + v) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖y‖ ^ 2 / 2) / (1 + v)) := by
  simp_rw [gaussian_product_complete_square d hv y]
  rw [integral_const_mul, integral_sub_right_eq_self,
    integral_isotropicGaussianPDFReal_eq_one hd (div_pos hv (by linarith)), mul_one]

private lemma prefactor_ghsScaledMarginalPDFReal (d : ℕ) :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 / Real.pi) =
      (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) := by
  rw [show (2 : ℝ) / Real.pi = (2 : ℝ) ^ (1 : ℝ) * Real.pi ^ (-1 : ℝ) by
      rw [div_eq_mul_inv, Real.rpow_one, Real.rpow_neg_one],
    Real.mul_rpow zero_le_two (by positivity),
    Real.mul_rpow (by positivity) (pow_nonneg Real.pi_nonneg _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast Real.pi (d + 2),
    ← Real.rpow_mul Real.pi_nonneg, ← mul_assoc, mul_assoc ((2 : ℝ) ^ (-(d : ℝ) / 2)),
    mul_comm (Real.pi ^ (-(d : ℝ) / 2)) ((2 : ℝ) ^ (1 : ℝ)), ← mul_assoc,
    ← Real.rpow_add zero_lt_two, mul_assoc, ← Real.rpow_add Real.pi_pos]
  push_cast; congr 2 <;> ring

private lemma hierarchical_integrand_eq {d : ℕ} (hd : 1 ≤ d) {tau : ℝ} (htau : 0 < tau)
    (y : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (∫ theta : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d 1 (y - theta) *
        isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) *
    halfCauchyPDFReal lam = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 / Real.pi)) *
        (Real.exp (-(‖y‖ ^ 2 / 2) / (1 + lam ^ 2 * tau ^ 2)) /
          ((1 + lam ^ 2 * tau ^ 2) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1))) := by
  have h1v : 0 < 1 + lam ^ 2 * tau ^ 2 := by positivity
  rw [integral_gaussian_prod hd (by positivity) y, halfCauchyPDFReal_of_pos hlam,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg h1v.le]
  field_simp [Real.pi_ne_zero]; ring

/-- **Hierarchical Marginal Density Identity** (`\label{eq:Laramie}`,
`ghspapPreSplit.tex:1027-1078`): integrating out $\boldsymbol{\theta}\mid\lambda$ and
$\lambda\sim\mathrm{HalfCauchy}(0, 1)$ yields `ghsScaledMarginalPDFReal d tau y`. -/
theorem ghsScaledMarginalPDFReal_eq_hierarchical_integral {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ lam in Ioi (0 : ℝ), (∫ theta : EuclideanSpace ℝ (Fin d),
        isotropicGaussianPDFReal d 1 (y - theta) *
          isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) *
      halfCauchyPDFReal lam = ghsScaledMarginalPDFReal d tau y := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun _ hlam ↦ hierarchical_integrand_eq hd htau y hlam),
    integral_const_mul, prefactor_ghsScaledMarginalPDFReal]; rfl

/-- Probability normalization of the marginal density `ghsScaledMarginalPDFReal d tau`. -/
theorem integrable_ghsScaledMarginalPDFReal_and_integral_eq_one {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) :
    Integrable (ghsScaledMarginalPDFReal d tau) ∧
      ∫ y : EuclideanSpace ℝ (Fin d), ghsScaledMarginalPDFReal d tau y = 1 := by
  have hmeas_y : Measurable (ghsScaledMarginalPDFReal d tau) := measurable_const.mul
      (StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
        (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Real.exp (-(‖p.1‖ ^ 2 / 2) / (1 + p.2 ^ 2 * tau ^ 2)) /
            ((1 + p.2 ^ 2 * tau ^ 2) ^ ((d : ℝ) / 2) * (p.2 ^ 2 + 1)))
        (by fun_prop : Measurable _).stronglyMeasurable))
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞ := fun y lam ↦
    ENNReal.ofReal ((∫ theta : EuclideanSpace ℝ (Fin d),
      isotropicGaussianPDFReal d 1 (y - theta) *
        isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) * halfCauchyPDFReal lam)
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp
      (Measurable.mul ?_ (measurable_halfCauchyPDFReal.comp measurable_snd))
    refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
      (f := fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        isotropicGaussianPDFReal d 1 (p.1.1 - p.2) *
          isotropicGaussianPDFReal d (p.1.2 ^ 2 * tau ^ 2) p.2)
      (Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)))
    · rw [show (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          isotropicGaussianPDFReal d 1 (p.1.1 - p.2)) =
          fun p ↦ (2 * Real.pi * 1) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖p.1.1 - p.2‖ ^ 2 / (2 * 1)) from
        funext fun p ↦ isotropicGaussianPDFReal_of_pos d zero_lt_one _]; fun_prop
    · refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop : Measurable
          fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
            p.1.2 ^ 2 * tau ^ 2)) ?_ measurable_const; fun_prop
  have hlint : ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (ghsScaledMarginalPDFReal d tau y) = 1 := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (ghsScaledMarginalPDFReal d tau y)) =
          fun y ↦ ∫⁻ lam in Ioi (0 : ℝ), F y lam from funext fun y ↦ by
        rw [← ghsScaledMarginalPDFReal_eq_hierarchical_integral hd htau y,
          ofReal_integral_eq_lintegral_ofReal]
        · exact IntegrableOn.congr_fun
            ((integrableOn_ghsMarginalC d (‖y‖ ^ 2 / 2) (sq_pos_of_pos htau)).const_mul
              ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 / Real.pi)))
            (fun _ hlam ↦ (hierarchical_integrand_eq hd htau y hlam).symm) measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
          exact mul_nonneg (integral_nonneg fun _ ↦ mul_nonneg
            (isotropicGaussianPDFReal_nonneg _ _ _) (isotropicGaussianPDFReal_nonneg _ _ _))
            (halfCauchyPDFReal_nonneg lam)]
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hinner : EqOn (fun lam : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin d), F y lam)
        (fun lam : ℝ ↦ ENNReal.ofReal (halfCauchyPDFReal lam)) (Ioi (0 : ℝ)) := by
      intro lam (hlam : 0 < lam); dsimp only
      have h1v : 0 < 1 + lam ^ 2 * tau ^ 2 := by positivity
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ F y lam) =
            fun y ↦ ENNReal.ofReal (halfCauchyPDFReal lam) *
              ENNReal.ofReal (isotropicGaussianPDFReal d (1 + lam ^ 2 * tau ^ 2) y) from
          funext fun y ↦ by
            dsimp only [F]; rw [integral_gaussian_prod hd (by positivity) y,
              isotropicGaussianPDFReal_of_pos d h1v, Real.mul_rpow (by positivity) h1v.le,
              show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg h1v.le,
              mul_comm _ (halfCauchyPDFReal lam), ENNReal.ofReal_mul (halfCauchyPDFReal_nonneg lam)]
            congr 2; field_simp [h1v.ne'],
        lintegral_const_mul (ENNReal.ofReal (halfCauchyPDFReal lam))
          (f := fun y ↦ ENNReal.ofReal (isotropicGaussianPDFReal d (1 + lam ^ 2 * tau ^ 2) y))
          (ENNReal.measurable_ofReal.comp (measurable_isotropicGaussianPDFReal d h1v)),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicGaussianPDFReal d h1v)
          (Filter.Eventually.of_forall fun y ↦ isotropicGaussianPDFReal_nonneg _ _ y),
        integral_isotropicGaussianPDFReal_eq_one hd h1v, ENNReal.ofReal_one, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal integrableOn_Ioi_halfCauchyPDFReal
        (Filter.Eventually.of_forall fun lam ↦ halfCauchyPDFReal_nonneg lam),
      integral_Ioi_halfCauchyPDFReal, ENNReal.ofReal_one]
  refine ⟨⟨hmeas_y.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral, show (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖ghsScaledMarginalPDFReal d tau y‖ₑ) =
        fun y ↦ ENNReal.ofReal (ghsScaledMarginalPDFReal d tau y) from
      funext fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ghsScaledMarginalPDFReal_pos d htau y).le],
      hlint]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ (ghsScaledMarginalPDFReal_pos d htau y).le)
      hmeas_y.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Score function $\nabla_{\mathbf{y}} \log \mathfrak{p}(\mathbf{y})$. -/
@[expose] def ghsMarginalScore (d : ℕ) (tau : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2) / ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2)) • y

/-- Definitional unfolding lemma for `ghsMarginalScore`. -/
theorem ghsMarginalScore_def (d : ℕ) (tau : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ghsMarginalScore d tau y =
      -(ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2) / ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2)) • y := rfl

/-- At the origin $\mathbf{y} = \mathbf{0}$, the score vector vanishes. -/
@[simp] theorem ghsMarginalScore_zero (d : ℕ) (tau : ℝ) : ghsMarginalScore d tau 0 = 0 := by
  simp [ghsMarginalScore_def]

private lemma hasDerivAt_ghsMarginalC (d : ℕ) {b : ℝ} (hb : 0 < b) (a₀ : ℝ) :
    HasDerivAt (fun a : ℝ ↦ ghsMarginalC d a b) (-ghsMarginalD d a₀ b) a₀ := by
  let F : ℝ → ℝ → ℝ := fun a lam ↦
    Real.exp (-a / (1 + lam ^ 2 * b)) / ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1))
  let F' : ℝ → ℝ → ℝ := fun a lam ↦ -(Real.exp (-a / (1 + lam ^ 2 * b)) /
      ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2 + 1) * (lam ^ 2 + 1)))
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun lam ↦ Real.exp (|a₀| + 1) * (lam ^ 2 + 1)⁻¹) (Metric.ball_mem_nhds a₀ zero_lt_one)
    (Eventually.of_forall fun a ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrableOn_ghsMarginalC d a₀ hb) (by fun_prop : Measurable _).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _ a ha
        rw [Metric.mem_ball, Real.dist_eq] at ha; dsimp only [F']; rw [norm_neg]
        exact norm_exp_div_rpow_le hb
          (by linarith [abs_sub_abs_le_abs_sub a a₀]) (by positivity) lam)
    (integrableOn_Ioi_one_div_sq_add_one.const_mul _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _ a _
        have h1pos : 0 < 1 + lam ^ 2 * b := by positivity
        have hd1 : HasDerivAt (fun x : ℝ ↦ -x / (1 + lam ^ 2 * b)) (-(1 + lam ^ 2 * b)⁻¹) a := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id a).neg.mul_const (1 + lam ^ 2 * b)⁻¹)
        have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / (1 + lam ^ 2 * b)))
            (Real.exp (-a / (1 + lam ^ 2 * b)) * -(1 + lam ^ 2 * b)⁻¹) a := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-a / (1 + lam ^ 2 * b))).comp a hd1
        refine (hd2.div_const ((1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1))).congr_deriv ?_
        dsimp only [F']; rw [Real.rpow_add h1pos, Real.rpow_one]
        field_simp [h1pos.ne', (by positivity : (1 + lam ^ 2 * b) ^ ((d : ℝ) / 2) ≠ 0),
          (by positivity : lam ^ 2 + 1 ≠ 0)])).2
  have hrhs : ∫ lam in Ioi (0 : ℝ), F' a₀ lam = -ghsMarginalD d a₀ b := by
    dsimp only [F']; rw [integral_neg, ghsMarginalD_def]
  rw [hrhs] at hdiff; exact hdiff

/-- **Score Function Fréchet Derivative Identity**:
$\nabla_{\mathbf{y}} \log \mathfrak{p}(\mathbf{y}) =
\mathrm{ghsMarginalScore}\ d\ \tau\ \mathbf{y}$. -/
theorem hasFDerivAt_log_ghsScaledMarginalPDFReal (d : ℕ) {tau : ℝ} (htau : 0 < tau)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.log (ghsScaledMarginalPDFReal d tau z))
      (innerSL ℝ (ghsMarginalScore d tau y)) y := by
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ y) y := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [show ‖y + h‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 - (innerSL ℝ y) h = (1 / 2 : ℝ) * ‖h‖ ^ 2 by
      rw [norm_add_sq_real, innerSL_apply_apply]; ring,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  let K : ℝ := (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2)
  have hP : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ K * ghsMarginalC d (‖z‖ ^ 2 / 2) (tau ^ 2))
      (K • (-ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2) • innerSL ℝ y)) y := by
    simpa [Function.comp_def] using
      ((hasDerivAt_ghsMarginalC d (sq_pos_of_pos htau) (‖y‖ ^ 2 / 2)).comp_hasFDerivAt y
        hnorm).const_mul K
  refine (hP.log (ghsScaledMarginalPDFReal_pos d htau y).ne').congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ghsMarginalScore_def,
    inner_smul_left, RCLike.conj_to_real]
  dsimp only [ghsScaledMarginalPDFReal, K]
  field_simp [(by positivity : (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) ≠ 0)]

private lemma ghsMarginalC_eq_integral_Icc (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ghsMarginalC d a b = (Real.sqrt b / 2) * ∫ u in (0 : ℝ)..1,
        u ^ (((d : ℝ) - 1) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) *
          (1 - (1 - b) * u)⁻¹ * Real.exp (-a * u) := by
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt b)⁻¹ * ((1 - u) / u) ^ (1 / 2 : ℝ)
  let g' : ℝ → ℝ := fun u ↦
    -(1 / (2 * Real.sqrt b)) * u ^ (-(3 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)
  have hb_sqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have himg : g '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext lam; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]; refine ⟨?_, fun hlam ↦ ?_⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; dsimp only [g]
      exact mul_pos (inv_pos.mpr hb_sqrt_pos)
        (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hu1) hu0) _)
    · refine ⟨1 / (1 + lam ^ 2 * b), ⟨by positivity, by
          rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hlam]⟩, ?_⟩; dsimp only [g]
      rw [show (1 - 1 / (1 + lam ^ 2 * b)) / (1 / (1 + lam ^ 2 * b)) = lam ^ 2 * b by
          field_simp [(by positivity : 1 + lam ^ 2 * b ≠ 0)]; ring,
        Real.mul_rpow (sq_nonneg lam) hb.le, ← Real.rpow_natCast lam 2,
        ← Real.rpow_mul hlam.le, ← Real.sqrt_eq_rpow]; norm_num; field_simp [hb_sqrt_pos.ne']
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Ioo (0 : ℝ) 1) u := by
    intro u ⟨hu0, hu1⟩; have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hquot : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) (-u ^ (-2 : ℝ)) u := by
      refine (((hasDerivAt_id u).const_sub 1).div (hasDerivAt_id u) hu0.ne').congr_deriv ?_
      dsimp only [id]; rw [Real.rpow_neg hu0.le, ← Real.rpow_natCast u 2]; norm_num
      field_simp [hu0.ne']; ring
    have hpow := HasDerivAt.comp (h := fun t : ℝ ↦ (1 - t) / t) u
      (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (div_pos h1u hu0).ne')) hquot
    refine (hpow.const_mul (Real.sqrt b)⁻¹).hasDerivWithinAt.congr_deriv ?_; dsimp only [g']
    rw [Real.div_rpow h1u.le hu0.le, div_eq_mul_inv (a := (1 - u) ^ _), ← Real.rpow_neg hu0.le,
      show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num]
    calc (Real.sqrt b)⁻¹ *
          (1 / 2 * ((1 - u) ^ (-(1 : ℝ) / 2) * u ^ (-(-(1 : ℝ) / 2))) * -u ^ (-2 : ℝ))
        = -(1 / (2 * Real.sqrt b)) * (u ^ (-(-(1 : ℝ) / 2)) * u ^ (-2 : ℝ)) *
            (1 - u) ^ (-(1 : ℝ) / 2) := by ring
      _ = _ := by rw [← Real.rpow_add hu0]; norm_num
  have hinj : InjOn g (Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ heq; dsimp only [g] at heq
    have h2 := congrArg (fun z : ℝ ↦ z ^ (2 : ℝ))
      (mul_left_cancel₀ (inv_ne_zero hb_sqrt_pos.ne') heq)
    rw [← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hu₁.2.le) hu₁.1.le),
      ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hu₂.2.le) hu₂.1.le)] at h2
    norm_num at h2; rw [div_eq_div_iff hu₁.1.ne' hu₂.1.ne'] at h2; linarith
  rw [ghsMarginalC_def, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_; rw [smul_eq_mul]
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have habs : |g' u| = (1 / (2 * Real.sqrt b)) * u ^ (-(3 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) := by
    dsimp only [g']; rw [neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
  have hgu_sq : (g u) ^ 2 * b = (1 - u) / u := by
    dsimp only [g]; rw [mul_pow, inv_pow, Real.sq_sqrt hb.le,
      ← Real.rpow_natCast (((1 - u) / u) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (div_nonneg h1u.le hu0.le)]; norm_num; field_simp [hb.ne']
  rw [habs, show 1 + (g u) ^ 2 * b = u⁻¹ by rw [hgu_sq]; field_simp [hu0.ne']; ring,
    show (g u) ^ 2 + 1 = (1 - (1 - b) * u) / (b * u) by
      rw [show (g u) ^ 2 = ((g u) ^ 2 * b) / b by field_simp [hb.ne'], hgu_sq]
      field_simp [(by positivity : b * u ≠ 0)]; ring,
    Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, show -a / u⁻¹ = -a * u by field_simp]
  have h1mb_pos : 0 < 1 - (1 - b) * u := by nlinarith
  have hpow_u : u ^ (-(3 : ℝ) / 2) * (u ^ (-((d : ℝ) / 2)))⁻¹ * u = u ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_neg hu0.le, neg_neg]; nth_rw 3 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
  have hb_sqrt : b / (2 * Real.sqrt b) = Real.sqrt b / 2 := by
    nth_rw 1 [← Real.mul_self_sqrt hb.le]; field_simp [hb_sqrt_pos.ne']
  have hup_ne : u ^ (-((d : ℝ) / 2)) ≠ 0 := by positivity
  rw [show (1 / (2 * Real.sqrt b)) * u ^ (-(3 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) *
      (Real.exp (-a * u) / ((u ^ (-((d : ℝ) / 2))) * ((1 - (1 - b) * u) / (b * u)))) =
      (b / (2 * Real.sqrt b)) * ((u ^ (-(3 : ℝ) / 2) * (u ^ (-((d : ℝ) / 2)))⁻¹ * u) *
        (1 - u) ^ (-(1 : ℝ) / 2) * (1 - (1 - b) * u)⁻¹ * Real.exp (-a * u)) by
      field_simp [hb.ne', hu0.ne', h1mb_pos.ne', hup_ne, hb_sqrt_pos.ne'], hpow_u, hb_sqrt]

private lemma ghsMarginalD_eq_integral_Icc (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ghsMarginalD d a b = (Real.sqrt b / 2) * ∫ u in (0 : ℝ)..1,
        u ^ (((d : ℝ) + 1) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) *
          (1 - (1 - b) * u)⁻¹ * Real.exp (-a * u) := by
  rw [ghsMarginalD_eq_ghsMarginalC_add_two, ghsMarginalC_eq_integral_Icc (d + 2) a hb]
  congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ ?_; push_cast; congr 4; ring

private lemma ghsMarginalC_eq_integral_Icc_sub (d : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ghsMarginalC d a b = (Real.exp (-a) / (2 * Real.sqrt b)) * ∫ x in (0 : ℝ)..1,
        x ^ (-(1 : ℝ) / 2) * (1 - x) ^ (((d : ℝ) - 1) / 2) *
          (1 - (1 - b⁻¹) * x)⁻¹ * Real.exp (a * x) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (((d : ℝ) - 1) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) *
      (1 - (1 - b) * u)⁻¹ * Real.exp (-a * u)) (a := 0) (b := 1) 1
  rw [sub_self, sub_zero] at hsub
  rw [ghsMarginalC_eq_integral_Icc d a hb, ← hsub,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (a := 0) (b := 1) fun x _ ↦ ?_
  rw [sub_sub_cancel,
    show 1 - (1 - b) * (1 - x) = b * (1 - (1 - b⁻¹) * x) by field_simp [hb.ne']; ring,
    show Real.exp (-a * (1 - x)) = Real.exp (-a) * Real.exp (a * x) by rw [← Real.exp_add]; ring_nf]
  nth_rw 1 [← Real.mul_self_sqrt hb.le]; field_simp [(Real.sqrt_pos.mpr hb).ne']
  rw [Real.sqrt_sq (Real.sqrt_nonneg b), Real.mul_self_sqrt hb.le]; ring

/-- $\Phi_1$ representation of $\mathcal{C}(a, b)$ (`ghspapPreSplit.tex:1166-1169`). -/
theorem ghsMarginalC_eq_humbertPhi1 {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (hb1 : |1 - b⁻¹| < 1) :
    ghsMarginalC d a b = (Real.exp (-a) * Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2) /
        (d * Real.sqrt b * Real.Gamma ((d : ℝ) / 2))) *
        humbertPhi1 (1 / 2) 1 (((d : ℝ) + 2) / 2) (1 - b⁻¹) a := by
  rw [ghsMarginalC_eq_integral_Icc_sub d a hb,
    intervalIntegral.integral_congr (fun t _ ↦ by
      rw [← Real.rpow_neg_one, show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring,
        show ((d : ℝ) - 1) / 2 = ((d : ℝ) + 2) / 2 - 1 / 2 - 1 by ring]),
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_mul_exp (by norm_num)
      (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith) 1 hb1 a,
    Real.Gamma_one_half_eq,
    show Real.Gamma (((d : ℝ) + 2) / 2) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) by
      rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)],
    show ((d : ℝ) + 2) / 2 - 1 / 2 = ((d : ℝ) + 1) / 2 by ring]
  field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < d).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne', (Real.sqrt_pos.mpr hb).ne']

/-- $\Phi_1$ representation of $\mathcal{D}(a, b)$ (`ghspapPreSplit.tex:1216-1218`). -/
theorem ghsMarginalD_eq_humbertPhi1 {d : ℕ} (hd : 1 ≤ d) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (hb1 : |1 - b⁻¹| < 1) :
    ghsMarginalD d a b = (Real.exp (-a) * Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 3) / 2) /
        (2 * Real.sqrt b * Real.Gamma (((d : ℝ) + 4) / 2))) *
        humbertPhi1 (1 / 2) 1 (((d : ℝ) + 4) / 2) (1 - b⁻¹) a := by
  rw [ghsMarginalD_eq_ghsMarginalC_add_two,
    ghsMarginalC_eq_humbertPhi1 (by omega : 1 ≤ d + 2) a hb hb1]
  push_cast; rw [show ((d : ℝ) + 2 + 1) / 2 = ((d : ℝ) + 3) / 2 by ring,
    show ((d : ℝ) + 2 + 2) / 2 = ((d : ℝ) + 4) / 2 by ring,
    show Real.Gamma (((d : ℝ) + 4) / 2) = ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) by
      rw [show ((d : ℝ) + 4) / 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
        Real.Gamma_add_one (by positivity)],
    show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1)).ne',
    (Real.sqrt_pos.mpr hb).ne', (by positivity : (d : ℝ) + 2 ≠ 0)]

/-- **Bivariate Confluent Hypergeometric Marginal Density Formula**. -/
theorem ghsScaledMarginalPDFReal_eq_humbertPhi1 {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) (htau1 : |1 - (tau ^ 2)⁻¹| < 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ghsScaledMarginalPDFReal d tau y =
      (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 1)) ^ (-(1 : ℝ) / 2) *
        (Real.exp (-(‖y‖ ^ 2 / 2)) * Real.Gamma (((d : ℝ) + 1) / 2) /
          (tau * d * Real.Gamma ((d : ℝ) / 2))) *
        humbertPhi1 (1 / 2) 1 (((d : ℝ) + 2) / 2) (1 - (tau ^ 2)⁻¹) (‖y‖ ^ 2 / 2) := by
  rw [ghsScaledMarginalPDFReal_def,
    ghsMarginalC_eq_humbertPhi1 hd (‖y‖ ^ 2 / 2) (sq_pos_of_pos htau) htau1, Real.sqrt_sq htau.le]
  have hpi_pref : (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) * Real.sqrt Real.pi =
      (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 1)) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (pow_nonneg Real.pi_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (pow_nonneg Real.pi_nonneg _),
      ← Real.rpow_natCast Real.pi (d + 2), ← Real.rpow_natCast Real.pi (d + 1),
      ← Real.rpow_mul Real.pi_nonneg, ← Real.rpow_mul Real.pi_nonneg,
      mul_assoc, ← Real.rpow_add Real.pi_pos]; push_cast; congr 3; ring
  rw [← hpi_pref]; field_simp [htau.ne', (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < d).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne']

/-- **Bivariate Confluent Hypergeometric Score Formula**. -/
theorem ghsMarginalScore_eq_humbertPhi1 {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) (htau1 : |1 - (tau ^ 2)⁻¹| < 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ghsMarginalScore d tau y = -(((d + 1 : ℝ) *
          humbertPhi1 (1 / 2) 1 (((d : ℝ) + 4) / 2) (1 - (tau ^ 2)⁻¹) (‖y‖ ^ 2 / 2)) /
        ((d + 2 : ℝ) *
          humbertPhi1 (1 / 2) 1 (((d : ℝ) + 2) / 2) (1 - (tau ^ 2)⁻¹) (‖y‖ ^ 2 / 2))) • y := by
  rw [ghsMarginalScore_def,
    ghsMarginalD_eq_humbertPhi1 hd (‖y‖ ^ 2 / 2) (sq_pos_of_pos htau) htau1,
    ghsMarginalC_eq_humbertPhi1 hd (‖y‖ ^ 2 / 2) (sq_pos_of_pos htau) htau1, Real.sqrt_sq htau.le,
    show Real.Gamma (((d : ℝ) + 3) / 2) =
      (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) by
      rw [show ((d : ℝ) + 3) / 2 = ((d : ℝ) + 1) / 2 + 1 by ring,
        Real.Gamma_add_one (by positivity)],
    show Real.Gamma (((d : ℝ) + 4) / 2) =
      (((d : ℝ) + 2) / 2) * ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) by
      rw [show ((d : ℝ) + 4) / 2 = ((d : ℝ) + 2) / 2 + 1 by ring,
        Real.Gamma_add_one (by positivity),
        show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
        Real.Gamma_add_one (by positivity)]; ring]
  congr 2; field_simp [htau.ne', (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < d).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + 1) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne',
    Real.exp_ne_zero _, (Real.sqrt_pos.mpr Real.pi_pos).ne', (by positivity : (d : ℝ) + 2 ≠ 0)]

/-- At $\tau = 1$, the score simplifies to a confluent hypergeometric ratio. -/
theorem ghsMarginalScore_one_eq_kummerM {d : ℕ} (hd : 1 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ghsMarginalScore d 1 y = -(((d + 1 : ℝ) *
          (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((((d : ℝ) + 4) / 2 : ℝ) : ℂ)
            ((‖y‖ ^ 2 / 2 : ℝ) : ℂ)).re) /
        ((d + 2 : ℝ) * (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((((d : ℝ) + 2) / 2 : ℝ) : ℂ)
            ((‖y‖ ^ 2 / 2 : ℝ) : ℂ)).re)) • y := by
  rw [ghsMarginalScore_eq_humbertPhi1 hd zero_lt_one (by norm_num) y]
  simp only [one_pow, inv_one, sub_self, humbertPhi1_zero_fourth]

/-! ### Section 8.5–8.6: Large-$\|\mathbf{y}\|$ Asymptotic Tail Behaviour of the Score Function -/

private noncomputable def laplaceWeight (b t : ℝ) : ℝ :=
  (1 - t) ^ (-(1 : ℝ) / 2) * (1 - (1 - b) * t)⁻¹

private lemma laplaceWeight_pos {b t : ℝ} (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < laplaceWeight b t := by
  have : 0 < 1 - t := sub_pos.mpr ht1; have : 0 < 1 - (1 - b) * t := by nlinarith
  dsimp only [laplaceWeight]; positivity
private lemma laplaceWeight_sub_one_le {b t : ℝ} (hb : 0 < b) (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    |laplaceWeight b t - 1| ≤ (2 * (1 + |1 - b|) / min 1 b) * t := by
  have hmin_pos : 0 < min 1 b := lt_min zero_lt_one hb; have h1t_pos : 0 < 1 - t := by linarith
  have h1bt_ge : min 1 b ≤ 1 - (1 - b) * t := by
    rcases le_total 1 b with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have h1bt_pos : 0 < 1 - (1 - b) * t := lt_of_lt_of_le hmin_pos h1bt_ge
  have hsqrt_le_one : (1 - t) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one h1t_pos.le (by linarith) (by norm_num)
  have hsqrt_ge_half : (1 / 2 : ℝ) ≤ (1 - t) ^ (1 / 2 : ℝ) := by
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sqrt_nonneg (1 / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hhalf.trans (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hsqrt_sub : 0 ≤ 1 - (1 - t) ^ (1 / 2 : ℝ) ∧ 1 - (1 - t) ^ (1 / 2 : ℝ) ≤ t := by
    refine ⟨sub_nonneg.mpr hsqrt_le_one, ?_⟩
    rw [← Real.sqrt_eq_rpow] at hsqrt_ge_half ⊢
    have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t_pos.le
    nlinarith [Real.sqrt_nonneg (1 - t)]
  have hden_eq : laplaceWeight b t - 1 =
      ((1 - (1 - t) ^ (1 / 2 : ℝ)) + (1 - t) ^ (1 / 2 : ℝ) * ((1 - b) * t)) /
        ((1 - t) ^ (1 / 2 : ℝ) * (1 - (1 - b) * t)) := by
    dsimp only [laplaceWeight]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1t_pos.le,
      show 1 - (1 - b) * t = 1 - t + t * b by ring]
    field_simp [(by positivity : (1 - t) ^ (1 / 2 : ℝ) ≠ 0), (by linarith : 1 - t + t * b ≠ 0)]
    ring
  rw [hden_eq, abs_div, abs_of_pos (mul_pos (by positivity) h1bt_pos)]
  have hnum : |(1 - (1 - t) ^ (1 / 2 : ℝ)) + (1 - t) ^ (1 / 2 : ℝ) * ((1 - b) * t)| ≤
      (1 + |1 - b|) * t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hsqrt_sub.1, abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul_of_nonneg_right hsqrt_le_one (mul_nonneg (abs_nonneg (1 - b)) ht0)
    linarith [hsqrt_sub.2]
  exact (div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul hsqrt_ge_half h1bt_ge hmin_pos.le (by positivity))).trans_eq (by ring)
private lemma intervalIntegrable_rpow_mul_laplaceWeight_mul_exp {k : ℝ} (hk : -1 < k)
    {b : ℝ} (hb : 0 < b) (a : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ k * laplaceWeight b t * Real.exp (-a * t)) volume 0 1 := by
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith : 0 < k + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (1 - b) * t)⁻¹ * Real.exp (-a * t))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
    have hmin_pos : 0 < min 1 b := lt_min zero_lt_one hb
    rcases le_total 1 b with h | h
    · rw [min_eq_left h] at hmin_pos; nlinarith [ht.1, ht.2]
    · rw [min_eq_right h] at hmin_pos; nlinarith [ht.1, ht.2]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (IntervalIntegrable.mul_continuousOn hbeta hcont)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  dsimp only [laplaceWeight]
  rw [show k + 1 - 1 = k by ring, show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num]; ring
private lemma integrableOn_Ioi_rpow_mul_exp {k a : ℝ} (hk : -1 < k) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-a * t)) (Ioi (0 : ℝ)) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < k + 1) ha).congr_fun
    (fun _ _ ↦ by rw [show k + 1 - 1 = k by ring, neg_mul]) measurableSet_Ioi
private lemma integral_Ioi_rpow_mul_exp_neg_mul {k a : ℝ} (hk : -1 < k) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t) = Real.Gamma (k + 1) * a ^ (-(k + 1)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (by linarith) ha
  simp only [add_sub_cancel_right, one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at h
  exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]).trans
    (h.trans (mul_comm _ _))
private lemma exists_exp_neg_half_le_rpow (s : ℝ) :
    ∃ C > 0, ∀ {a : ℝ}, 1 ≤ a → Real.exp (-a / 2) ≤ C * a ^ (-s) := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  refine ⟨(m ! : ℝ) * (2 : ℝ) ^ m, by positivity, fun {a} ha ↦ ?_⟩
  have ha_pos : 0 < a := by linarith
  have hterm : (a / 2) ^ m / (m ! : ℝ) ≤ Real.exp (a / 2) :=
    (single_le_sum (fun i _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a / 2) (m + 1))
  have h1 : Real.exp (-a / 2) ≤ (m ! : ℝ) * (2 : ℝ) ^ m * a ^ (-(m : ℝ)) := by
    rw [show -a / 2 = -(a / 2) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : (a / 2) ^ m / (m ! : ℝ) > 0) hterm
    rw [div_pow, inv_div, div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_natCast a m, ← Real.rpow_neg ha_pos.le] at hinv; simpa [div_eq_mul_inv] using hinv
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ha (by linarith)) (by positivity))
private lemma exists_abs_integral_laplace_sub_gamma_le {k : ℝ} (hk : -1 < k) {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ {a : ℝ}, 1 ≤ a →
      |(∫ t in (0 : ℝ)..1, t ^ k * laplaceWeight b t * Real.exp (-a * t)) -
        Real.Gamma (k + 1) * a ^ (-(k + 1))| ≤ C * a ^ (-(k + 2)) := by
  obtain ⟨C_exp, hCexp_pos, hexp_bound⟩ := exists_exp_neg_half_le_rpow (k + 2)
  let K_b : ℝ := 2 * (1 + |1 - b|) / min 1 b; let M_k : ℝ := max 1 ((1 / 2 : ℝ) ^ k)
  let I_w : ℝ := ∫ t in (0 : ℝ)..1, (laplaceWeight b t + 1)
  have hIw_nn : 0 ≤ I_w := intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [laplaceWeight]
    · exact add_nonneg (laplaceWeight_pos hb ht.1 ht1).le zero_le_one
  have hGk1 : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGk2 : 0 < Real.Gamma (k + 2) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨K_b * Real.Gamma (k + 2) + M_k * I_w * C_exp +
      Real.Gamma (k + 1) * (2 : ℝ) ^ (k + 1) * C_exp,
    by dsimp only [K_b, M_k]; have hmin : 0 < min 1 b := lt_min zero_lt_one hb; positivity,
    fun {a} ha ↦ ?_⟩
  have ha_pos : 0 < a := by linarith
  have hint_full := intervalIntegrable_rpow_mul_laplaceWeight_mul_exp hk hb a
  have hint0 := integrableOn_Ioi_rpow_mul_exp hk ha_pos
  have hint_ref : IntervalIntegrable (fun t : ℝ ↦ t ^ k * Real.exp (-a * t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint0.mono_set Ioc_subset_Ioi_self)
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t)) volume 0 1 :=
    (hint_full.sub hint_ref).congr fun _ _ ↦ by ring
  have hsplit : (∫ t in (0 : ℝ)..1, t ^ k * laplaceWeight b t * Real.exp (-a * t)) -
      Real.Gamma (k + 1) * a ^ (-(k + 1)) =
      ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t)) +
       (∫ t in (1 / 2 : ℝ)..1, t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t))) -
      (∫ t in Ioi (1 : ℝ), t ^ k * Real.exp (-a * t)) := by
    have hsub : (∫ t in (0 : ℝ)..1, t ^ k * laplaceWeight b t * Real.exp (-a * t)) -
        (∫ t in (0 : ℝ)..1, t ^ k * Real.exp (-a * t)) =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t)) +
        (∫ t in (1 / 2 : ℝ)..1, t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t)) := by
      rw [← intervalIntegral.integral_sub hint_full hint_ref,
        show (fun t : ℝ ↦ t ^ k * laplaceWeight b t * Real.exp (-a * t) -
          t ^ k * Real.exp (-a * t)) =
          fun t ↦ t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t) by ext t; ring]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_diff.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
        (hint_diff.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
    have hIoi : (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-a * t)) =
        (∫ t in (0 : ℝ)..1, t ^ k * Real.exp (-a * t)) +
        (∫ t in Ioi (1 : ℝ), t ^ k * Real.exp (-a * t)) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint0.mono_set Ioc_subset_Ioi_self)
        (hint0.mono_set (Ioi_subset_Ioi zero_le_one)), intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_Ioi_rpow_mul_exp_neg_mul hk ha_pos, hIoi]; linarith
  have h1 : |∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t)| ≤
      K_b * Real.Gamma (k + 2) * a ^ (-(k + 2)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ K_b * (t ^ (k + 1) * Real.exp (-a * t))) (Ioi (0 : ℝ)) :=
      (integrableOn_Ioi_rpow_mul_exp (by linarith : -1 < k + 1) ha_pos).const_mul K_b
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      ((intervalIntegral.integral_mono_on (by norm_num)
        (hint_diff.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))).norm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
          (hdom.mono_set Ioc_subset_Ioi_self)) fun t ht ↦ ?_).trans ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1 _),
        abs_of_pos (Real.exp_pos _)]
      have hpow : t ^ k * t = t ^ (k + 1) := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [mul_zero, Real.zero_rpow (by linarith : k + 1 ≠ 0)]
        · nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (laplaceWeight_sub_one_le hb ht.1 ht.2) (Real.rpow_nonneg ht.1 _))
        (Real.exp_pos _).le).trans_eq (by rw [← hpow]; ring)
    · rw [intervalIntegral.integral_of_le (by norm_num)]
      refine (setIntegral_mono_set hdom
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); positivity)
        (Eventually.of_forall fun t (ht : t ∈ Set.Ioc 0 (1 / 2)) ↦ ht.1)).trans_eq ?_
      rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_mul (by linarith : -1 < k + 1) ha_pos,
        show k + 1 + 1 = k + 2 by ring, mul_assoc]
  have h2 : |∫ t in (1 / 2 : ℝ)..1, t ^ k * (laplaceWeight b t - 1) * Real.exp (-a * t)| ≤
      M_k * I_w * C_exp * a ^ (-(k + 2)) := by
    have hMk_nn : 0 ≤ M_k := le_trans zero_le_one (le_max_left _ _)
    have hint_w01 : IntervalIntegrable
        (fun t : ℝ ↦ (M_k * Real.exp (-a / 2)) * (laplaceWeight b t + 1)) volume 0 1 := by
      simpa using
        ((intervalIntegrable_rpow_mul_laplaceWeight_mul_exp (k := 0) (by norm_num) hb 0).add
          (intervalIntegrable_const (c := (1 : ℝ)))).const_mul (M_k * Real.exp (-a / 2))
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := (1 / 2 : ℝ)) (c := 1)
      (hint_w01.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint_w01.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
    have hnn0 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (M_k * Real.exp (-a / 2)) * (laplaceWeight b t + 1) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ mul_nonneg (by positivity)
        (add_nonneg (laplaceWeight_pos hb ht.1 (by linarith [ht.2])).le zero_le_one)
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      ((intervalIntegral.integral_mono_on (by norm_num)
        (hint_diff.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))).norm
        (hint_w01.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
          fun t ht ↦ ?_).trans ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _), abs_of_pos (Real.exp_pos _)]
      have htk : t ^ k ≤ M_k := by
        rcases le_or_gt 0 k with hk0 | hk0
        · exact (Real.rpow_le_one (by linarith [ht.1]) ht.2 hk0).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 hk0.le).trans (le_max_right _ _)
      have hw_abs : |laplaceWeight b t - 1| ≤ laplaceWeight b t + 1 := by
        refine (abs_sub _ _).trans_eq ?_; rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp [laplaceWeight]
        · rw [abs_of_pos (laplaceWeight_pos hb (by linarith [ht.1]) ht1), abs_one]
      exact (mul_le_mul (mul_le_mul htk hw_abs (abs_nonneg _) hMk_nn)
        (Real.exp_le_exp.mpr (by nlinarith [ht.1] : -a * t ≤ -a / 2)) (Real.exp_pos _).le
        (mul_nonneg hMk_nn (by linarith [abs_nonneg (laplaceWeight b t - 1)]))).trans_eq (by ring)
    · have hint_eq : ∫ t in (0 : ℝ)..1, (M_k * Real.exp (-a / 2)) * (laplaceWeight b t + 1) =
          M_k * I_w * Real.exp (-a / 2) := by
        rw [intervalIntegral.integral_const_mul]; dsimp only [I_w]; ring
      have htail_le : M_k * I_w * Real.exp (-a / 2) ≤ M_k * I_w * C_exp * a ^ (-(k + 2)) :=
        (mul_le_mul_of_nonneg_left (hexp_bound ha) (mul_nonneg hMk_nn hIw_nn)).trans_eq (by ring)
      linarith
  have h3 : ∫ t in Ioi (1 : ℝ), t ^ k * Real.exp (-a * t) ≤
      Real.Gamma (k + 1) * (2 : ℝ) ^ (k + 1) * C_exp * a ^ (-(k + 2)) := by
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-a / 2) * (t ^ k * Real.exp (-(1 / 2 : ℝ) * t))) (Ioi (0 : ℝ)) :=
      (integrableOn_Ioi_rpow_mul_exp hk (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have hmono : ∫ t in Ioi (1 : ℝ), t ^ k * Real.exp (-a * t) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-a / 2) * (t ^ k * Real.exp (-(1 / 2 : ℝ) * t)) :=
      (setIntegral_mono_on (hint0.mono_set (Ioi_subset_Ioi zero_le_one))
        (hint2.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun t (ht : 1 < t) ↦ by
          have hexp : Real.exp (-a * t) ≤ Real.exp (-a / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          exact (mul_le_mul_of_nonneg_left hexp
            (Real.rpow_nonneg (zero_lt_one.trans ht).le _)).trans_eq (by ring)).trans
        (setIntegral_mono_set hint2
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); positivity)
          (Eventually.of_forall fun t (ht : 1 < t) ↦ zero_lt_one.trans ht))
    rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_mul hk (by norm_num : (0 : ℝ) < 1 / 2),
      one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_right (hexp_bound ha)
      (mul_nonneg hGk1.le (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1)))).trans_eq (by ring))
  have h3_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), t ^ k * Real.exp (-a * t) :=
    setIntegral_nonneg measurableSet_Ioi fun (t : ℝ) (ht : 1 < t) ↦
      mul_nonneg (Real.rpow_nonneg ((zero_lt_one (α := ℝ)).trans ht).le k) (Real.exp_pos _).le
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_of_nonneg h3_nn, add_mul, add_mul]; linarith

/-- **Uniform Score-Ratio Asymptotic**:
$|\mathcal{D}(a, \tau^2)/\mathcal{C}(a, \tau^2) - (d+1)/(2a)| \le C/a^2$ for $a \ge 1$. -/
theorem exists_abs_ghsMarginalD_div_ghsMarginalC_sub_le {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) :
    ∃ C > 0, ∀ {a : ℝ}, 1 ≤ a →
      |ghsMarginalD d a (tau ^ 2) / ghsMarginalC d a (tau ^ 2) - ((d : ℝ) + 1) / (2 * a)| ≤
        C / a ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let b : ℝ := tau ^ 2; have hb : 0 < b := sq_pos_of_pos htau
  obtain ⟨C₁, _, hC₁⟩ := exists_abs_integral_laplace_sub_gamma_le
    (k := ((d : ℝ) - 1) / 2) (by linarith) hb
  obtain ⟨C₂, _, hC₂⟩ := exists_abs_integral_laplace_sub_gamma_le
    (k := ((d : ℝ) + 1) / 2) (by linarith) hb
  let G₁ : ℝ := Real.Gamma (((d : ℝ) + 1) / 2)
  have hG₁_pos : 0 < G₁ := Real.Gamma_pos_of_pos (by positivity)
  have hG₂ : Real.Gamma (((d : ℝ) + 3) / 2) = (((d : ℝ) + 1) / 2) * G₁ := by
    dsimp only [G₁]
    rw [show ((d : ℝ) + 3) / 2 = ((d : ℝ) + 1) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  let M₁ : ℝ := C₁ / G₁; let M₂ : ℝ := C₂ / G₁; let a₀ : ℝ := max 1 (2 * M₁)
  let C : ℝ := max (2 * M₂ + ((d : ℝ) + 1) * M₁) ((1 + ((d : ℝ) + 1) / 2) * a₀ ^ 2)
  refine ⟨C, by positivity, fun {a} ha ↦ ?_⟩
  have ha_pos : 0 < a := by linarith
  have hC_pos : 0 < ghsMarginalC d a b := ghsMarginalC_pos d a hb
  by_cases ha_large : a₀ ≤ a
  · let C_tilde : ℝ := (2 * a ^ (((d : ℝ) + 1) / 2) / (Real.sqrt b * G₁)) * ghsMarginalC d a b
    let D_tilde : ℝ := (2 * a ^ (((d : ℝ) + 1) / 2) / (Real.sqrt b * G₁)) * ghsMarginalD d a b
    have hpref : (2 * a ^ (((d : ℝ) + 1) / 2) / (Real.sqrt b * G₁)) * (Real.sqrt b / 2) =
        a ^ (((d : ℝ) + 1) / 2) / G₁ := by field_simp [(Real.sqrt_pos.mpr hb).ne', hG₁_pos.ne']
    have hC_est : |C_tilde - 1| ≤ M₁ / a := by
      have hscale : C_tilde = (a ^ (((d : ℝ) + 1) / 2) / G₁) *
          ∫ u in (0 : ℝ)..1, u ^ (((d : ℝ) - 1) / 2) * laplaceWeight b u * Real.exp (-a * u) := by
        dsimp only [C_tilde]; rw [ghsMarginalC_eq_integral_Icc d a hb]
        simp only [laplaceWeight, ← mul_assoc, hpref]
      have hrhs : (a ^ (((d : ℝ) + 1) / 2) / G₁) * (G₁ * a ^ (-(((d : ℝ) + 1) / 2))) = 1 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hG₁_pos.ne', ← Real.rpow_add ha_pos,
          add_neg_cancel, Real.rpow_zero]
      rw [show C_tilde - 1 = (a ^ (((d : ℝ) + 1) / 2) / G₁) *
          ((∫ u in (0 : ℝ)..1, u ^ (((d : ℝ) - 1) / 2) * laplaceWeight b u * Real.exp (-a * u)) -
            G₁ * a ^ (-(((d : ℝ) + 1) / 2))) by rw [hscale, mul_sub, hrhs],
        abs_mul, abs_of_pos (by positivity)]
      have h1 := hC₁ ha; rw [show ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 by ring,
        show ((d : ℝ) - 1) / 2 + 2 = ((d : ℝ) + 3) / 2 by ring] at h1
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_; dsimp only [M₁]
      rw [div_mul_eq_mul_div, mul_comm (a ^ _), mul_assoc C₁, ← Real.rpow_add ha_pos,
        show -(((d : ℝ) + 3) / 2) + ((d : ℝ) + 1) / 2 = -1 by ring,
        Real.rpow_neg_one, ← div_eq_mul_inv, div_div]; ring
    have hD_est : |D_tilde - ((d : ℝ) + 1) / (2 * a)| ≤ M₂ / a ^ 2 := by
      have hscale : D_tilde = (a ^ (((d : ℝ) + 1) / 2) / G₁) *
          ∫ u in (0 : ℝ)..1, u ^ (((d : ℝ) + 1) / 2) * laplaceWeight b u * Real.exp (-a * u) := by
        dsimp only [D_tilde]; rw [ghsMarginalD_eq_integral_Icc d a hb]
        simp only [laplaceWeight, ← mul_assoc, hpref]
      have hrhs : ((d : ℝ) + 1) / (2 * a) = (a ^ (((d : ℝ) + 1) / 2) / G₁) *
          ((((d : ℝ) + 1) / 2 * G₁) * a ^ (-(((d : ℝ) + 3) / 2))) := by
        rw [div_mul_eq_mul_div, mul_comm (a ^ _), mul_assoc (((d : ℝ) + 1) / 2 * G₁),
          ← Real.rpow_add ha_pos, show -(((d : ℝ) + 3) / 2) + ((d : ℝ) + 1) / 2 = -1 by ring,
          Real.rpow_neg_one]; field_simp [hG₁_pos.ne']
      rw [hscale, hrhs, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      have h2 := hC₂ ha; rw [show ((d : ℝ) + 1) / 2 + 1 = ((d : ℝ) + 3) / 2 by ring,
        show ((d : ℝ) + 1) / 2 + 2 = ((d : ℝ) + 5) / 2 by ring, hG₂] at h2
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_; dsimp only [M₂]
      rw [div_mul_eq_mul_div, mul_comm (a ^ _), mul_assoc C₂, ← Real.rpow_add ha_pos,
        show -(((d : ℝ) + 5) / 2) + ((d : ℝ) + 1) / 2 = -2 by ring,
        ← Real.rpow_natCast a 2, Real.rpow_neg ha_pos.le, Real.rpow_natCast]
      field_simp [hG₁_pos.ne', ha_pos.ne']; norm_num
    have hC_tilde_ge : (1 / 2 : ℝ) ≤ C_tilde := by
      have : M₁ / a ≤ 1 / 2 :=
        (div_le_iff₀ ha_pos).mpr (by linarith [(le_max_right 1 (2 * M₁)).trans ha_large])
      linarith [(abs_sub_le_iff.mp hC_est).2]
    have hratio_eq : ghsMarginalD d a b / ghsMarginalC d a b = D_tilde / C_tilde := by
      dsimp only [C_tilde, D_tilde]
      field_simp [(by positivity : 2 * a ^ (((d : ℝ) + 1) / 2) / (Real.sqrt b * G₁) ≠ 0),
        hC_pos.ne']
    have hdiff_ratio : D_tilde / C_tilde - ((d : ℝ) + 1) / (2 * a) =
        ((D_tilde - ((d : ℝ) + 1) / (2 * a)) - (((d : ℝ) + 1) / (2 * a)) * (C_tilde - 1)) /
          C_tilde := by field_simp [(by linarith : C_tilde ≠ 0), ha_pos.ne']; ring
    rw [hratio_eq, hdiff_ratio, abs_div, abs_of_pos (by linarith : 0 < C_tilde)]
    have hnum_le :
        |(D_tilde - ((d : ℝ) + 1) / (2 * a)) - (((d : ℝ) + 1) / (2 * a)) * (C_tilde - 1)| ≤
          (M₂ + ((d : ℝ) + 1) / 2 * M₁) / a ^ 2 := by
      have htri := abs_sub (D_tilde - ((d : ℝ) + 1) / (2 * a))
        ((((d : ℝ) + 1) / (2 * a)) * (C_tilde - 1))
      rw [abs_mul, abs_of_pos (by positivity : 0 < ((d : ℝ) + 1) / (2 * a))] at htri
      exact htri.trans ((add_le_add hD_est
        (mul_le_mul_of_nonneg_left hC_est (by positivity))).trans_eq (by ring))
    exact ((div_le_div₀ (by positivity) hnum_le (by norm_num) hC_tilde_ge).trans_eq
      (by ring)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg a))
  · push Not at ha_large
    have h0 := div_nonneg (ghsMarginalD_pos d a hb).le hC_pos.le
    have h1 := (div_le_one hC_pos).mpr (ghsMarginalD_le_ghsMarginalC d a hb)
    have h2 : ((d : ℝ) + 1) / (2 * a) ≤ ((d : ℝ) + 1) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have habs_small : |ghsMarginalD d a b / ghsMarginalC d a b - ((d : ℝ) + 1) / (2 * a)| ≤
        1 + ((d : ℝ) + 1) / 2 := by
      rw [abs_le]; constructor <;> linarith [show 0 ≤ ((d : ℝ) + 1) / (2 * a) by positivity]
    exact habs_small.trans (((le_div_iff₀ (sq_pos_of_pos ha_pos)).mpr
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg a)))

/-- **Result 3 (Part 1 — Score Function Tail Asymptotic)**:
$\|\nabla_{\mathbf{y}} \log \mathfrak{p}(\mathbf{y}) + (d+1)\mathbf{y}/\|\mathbf{y}\|^2\| \le
C/\|\mathbf{y}\|^3$ for $\|\mathbf{y}\|^2 \ge 2$. -/
theorem ghsMarginalScore_tail_asymptotic {d : ℕ} (hd : 1 ≤ d) {tau : ℝ} (htau : 0 < tau) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d), 2 ≤ ‖y‖ ^ 2 →
      ‖ghsMarginalScore d tau y - (-(((d : ℝ) + 1) / ‖y‖ ^ 2) • y)‖ ≤ C / ‖y‖ ^ 3 := by
  obtain ⟨C₀, _, hC₀⟩ := exists_abs_ghsMarginalD_div_ghsMarginalC_sub_le hd htau
  refine ⟨4 * C₀, by positivity, fun y hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := by
    by_contra h; push Not at h
    have : ‖y‖ = 0 := le_antisymm h (norm_nonneg y); rw [this] at hy; norm_num at hy
  rw [show ghsMarginalScore d tau y - (-(((d : ℝ) + 1) / ‖y‖ ^ 2) • y) =
      (-(ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2) / ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2) -
        ((d : ℝ) + 1) / (2 * (‖y‖ ^ 2 / 2)))) • y by
      rw [ghsMarginalScore_def, ← sub_smul]; congr 1; ring,
    norm_smul, Real.norm_eq_abs, abs_neg]
  exact (mul_le_mul_of_nonneg_right (hC₀ (by linarith)) (norm_nonneg y)).trans_eq
    (by field_simp [hy_pos.ne']; ring)

private lemma norm_ghsMarginalScore_le_of_two_le_sq {d : ℕ} {tau C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ y : EuclideanSpace ℝ (Fin d), 2 ≤ ‖y‖ ^ 2 →
      ‖ghsMarginalScore d tau y - (-(((d : ℝ) + 1) / ‖y‖ ^ 2) • y)‖ ≤ C / ‖y‖ ^ 3)
    {y : EuclideanSpace ℝ (Fin d)} (hy_sq : 2 ≤ ‖y‖ ^ 2) :
    ‖ghsMarginalScore d tau y‖ ≤ ((d : ℝ) + 1 + C / 2) / ‖y‖ := by
  have hy_ge_sqrt : Real.sqrt 2 ≤ ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y)]; exact Real.sqrt_le_sqrt hy_sq
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hy_ge_sqrt
  have h2 : ‖-(((d : ℝ) + 1) / ‖y‖ ^ 2) • y‖ = ((d : ℝ) + 1) / ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; field_simp [hy_pos.ne']
  have htri := norm_sub_norm_le (ghsMarginalScore d tau y) (-(((d : ℝ) + 1) / ‖y‖ ^ 2) • y)
  rw [h2] at htri
  have hC3 : C / ‖y‖ ^ 3 ≤ (C / 2) / ‖y‖ := by
    rw [div_le_div_iff₀ (by positivity) hy_pos, pow_succ ‖y‖ 2]; nlinarith [mul_pos hC_pos hy_pos]
  linarith [hC y hy_sq,
    show ((d : ℝ) + 1) / ‖y‖ + (C / 2) / ‖y‖ = ((d : ℝ) + 1 + C / 2) / ‖y‖ by ring]

/-- **Result 3 (Part 1 Corollary — Tail Robustness Limit)**:
$\lim_{\|\mathbf{y}\| \to \infty} \nabla_{\mathbf{y}} \log \mathfrak{p}(\mathbf{y}) =
\mathbf{0}$. -/
theorem tendsto_ghsMarginalScore_cobounded {d : ℕ} (hd : 1 ≤ d) {tau : ℝ} (htau : 0 < tau) :
    Tendsto (ghsMarginalScore d tau) (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := ghsMarginalScore_tail_asymptotic hd htau
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards
    [eventually_cobounded_le_norm (max 2 (((d : ℝ) + 1 + C / 2) / ε + 1))] with y hy
  have hy_ge2 : 2 ≤ ‖y‖ := (le_max_left (2 : ℝ) _).trans hy
  have hy_pos : 0 < ‖y‖ := by linarith
  have hR : ((d : ℝ) + 1 + C / 2) / ε < ‖y‖ := by
    linarith [le_max_right (2 : ℝ) (((d : ℝ) + 1 + C / 2) / ε + 1)]
  rw [dist_zero_right]
  exact (norm_ghsMarginalScore_le_of_two_le_sq hC_pos hC (by nlinarith)).trans_lt
    ((div_lt_iff₀ hy_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hR]))

/-! ### Section 8.7–8.8: Tweedie Posterior Mean Identity and Marginal $L^1$ Bound -/

/-- Posterior mean $\mathbb{E}(\boldsymbol{\theta} \mid \mathbf{y})$. -/
@[expose] def ghsPosteriorMean (d : ℕ) (tau : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2) / ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2)) • y

/-- Definitional unfolding lemma for `ghsPosteriorMean`. -/
theorem ghsPosteriorMean_def (d : ℕ) (tau : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ghsPosteriorMean d tau y =
      (1 - ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2) / ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2)) • y :=
  rfl

/-- **Bayesian Posterior Expectation Identity** (`ghspapPreSplit.tex:1578-1595`):
`ghsPosteriorMean d tau y` equals the Bayesian posterior integral
$\mathfrak{p}(\mathbf{y})^{-1}\int_0^\infty\!\int_{\mathbb{R}^d}
\mathfrak{p}(\mathbf{y}\mid\boldsymbol{\theta})\mathfrak{p}(\boldsymbol{\theta}\mid\lambda)
\boldsymbol{\theta}\,d\boldsymbol{\theta}\,\mathfrak{p}(\lambda)\,d\lambda$. -/
theorem ghsPosteriorMean_eq_bayesian_integral {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) (y : EuclideanSpace ℝ (Fin d)) :
    ghsPosteriorMean d tau y = (ghsScaledMarginalPDFReal d tau y)⁻¹ • ∫ lam in Ioi (0 : ℝ),
          halfCauchyPDFReal lam • ∫ theta : EuclideanSpace ℝ (Fin d),
              (isotropicGaussianPDFReal d 1 (y - theta) *
                isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) • theta := by
  have hb : 0 < tau ^ 2 := sq_pos_of_pos htau
  have hinner : EqOn
      (fun lam : ℝ ↦ halfCauchyPDFReal lam • ∫ theta : EuclideanSpace ℝ (Fin d),
        (isotropicGaussianPDFReal d 1 (y - theta) *
          isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) • theta)
      (fun lam : ℝ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 / Real.pi)) *
          (Real.exp (-(‖y‖ ^ 2 / 2) / (1 + lam ^ 2 * tau ^ 2)) /
              ((1 + lam ^ 2 * tau ^ 2) ^ ((d : ℝ) / 2) * (lam ^ 2 + 1)) -
            Real.exp (-(‖y‖ ^ 2 / 2) / (1 + lam ^ 2 * tau ^ 2)) /
              ((1 + lam ^ 2 * tau ^ 2) ^ ((d : ℝ) / 2 + 1) * (lam ^ 2 + 1)))) • y)
      (Ioi (0 : ℝ)) := by
    intro lam (hlam : 0 < lam); dsimp only
    have hv : 0 < lam ^ 2 * tau ^ 2 := by positivity
    have h1v : 0 < 1 + lam ^ 2 * tau ^ 2 := by linarith
    have hw : 0 < lam ^ 2 * tau ^ 2 / (1 + lam ^ 2 * tau ^ 2) := div_pos hv h1v
    let w : ℝ := lam ^ 2 * tau ^ 2 / (1 + lam ^ 2 * tau ^ 2)
    let m : EuclideanSpace ℝ (Fin d) := w • y
    have htheta : ∫ theta : EuclideanSpace ℝ (Fin d),
        (isotropicGaussianPDFReal d 1 (y - theta) *
          isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) • theta =
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + lam ^ 2 * tau ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖y‖ ^ 2 / 2) / (1 + lam ^ 2 * tau ^ 2))) • m := by
      rw [show (fun theta : EuclideanSpace ℝ (Fin d) ↦
            (isotropicGaussianPDFReal d 1 (y - theta) *
              isotropicGaussianPDFReal d (lam ^ 2 * tau ^ 2) theta) • theta) =
            fun theta ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
              (1 + lam ^ 2 * tau ^ 2) ^ (-(d : ℝ) / 2) *
              Real.exp (-(‖y‖ ^ 2 / 2) / (1 + lam ^ 2 * tau ^ 2))) •
              (isotropicGaussianPDFReal d w (theta - m) • (theta - m + m)) from
          funext fun theta ↦ by
            rw [sub_add_cancel, gaussian_product_complete_square d hv y theta, mul_smul],
        integral_smul]
      congr 1; rw [integral_sub_right_eq_self
        (fun eta : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d w eta • (eta + m)) m]
      have hint_eta : Integrable (fun eta : EuclideanSpace ℝ (Fin d) ↦
          isotropicGaussianPDFReal d w eta • eta) := by
        refine ((integrable_isotropicGaussianPDFReal d (by positivity : 0 < 2 * w)).const_mul
          (Real.sqrt (2 * w) * (2 : ℝ) ^ ((d : ℝ) / 2))).mono'
          ((measurable_isotropicGaussianPDFReal d hw).aestronglyMeasurable.smul
            measurable_id.aestronglyMeasurable) ?_
        filter_upwards with eta
        rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDFReal_nonneg _ _ _),
          isotropicGaussianPDFReal_of_pos d hw, isotropicGaussianPDFReal_of_pos d (by positivity)]
        have hexp_le : ‖eta‖ ≤ Real.sqrt (2 * w) * Real.exp (‖eta‖ ^ 2 / (4 * w)) := by
          have h1 : ‖eta‖ ^ 2 / (2 * w) ≤ Real.exp (‖eta‖ ^ 2 / (2 * w)) := by
            linarith [Real.add_one_le_exp (‖eta‖ ^ 2 / (2 * w))]
          have h2 : (‖eta‖ / Real.sqrt (2 * w)) ^ 2 ≤ (Real.exp (‖eta‖ ^ 2 / (4 * w))) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity),
              sq (Real.exp (‖eta‖ ^ 2 / (4 * w))), ← Real.exp_add]; convert h1 using 2; ring
          have h3 : ‖eta‖ / Real.sqrt (2 * w) ≤ Real.exp (‖eta‖ ^ 2 / (4 * w)) := by
            nlinarith [Real.exp_pos (‖eta‖ ^ 2 / (4 * w)),
              div_nonneg (norm_nonneg eta) (Real.sqrt_nonneg (2 * w))]
          rw [mul_comm]; exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp h3
        have hpref_w : (2 * Real.pi * w) ^ (-(d : ℝ) / 2) =
            (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * w)) ^ (-(d : ℝ) / 2) := by
          rw [show 2 * Real.pi * (2 * w) = 2 * (2 * Real.pi * w) by ring,
            Real.mul_rpow zero_le_two (by positivity), ← mul_assoc,
            ← Real.rpow_add zero_lt_two, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
            Real.rpow_zero, one_mul]
        calc (2 * Real.pi * w) ^ (-(d : ℝ) / 2) * Real.exp (-‖eta‖ ^ 2 / (2 * w)) * ‖eta‖
            = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * w)) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖eta‖ ^ 2 / (2 * w))) * ‖eta‖ := by rw [hpref_w]
          _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * w)) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖eta‖ ^ 2 / (2 * w))) *
                (Real.sqrt (2 * w) * Real.exp (‖eta‖ ^ 2 / (4 * w))) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = Real.sqrt (2 * w) * (2 : ℝ) ^ ((d : ℝ) / 2) *
                ((2 * Real.pi * (2 * w)) ^ (-(d : ℝ) / 2) *
                  (Real.exp (-‖eta‖ ^ 2 / (2 * w)) * Real.exp (‖eta‖ ^ 2 / (4 * w)))) := by ring
          _ = Real.sqrt (2 * w) * (2 : ℝ) ^ ((d : ℝ) / 2) *
                ((2 * Real.pi * (2 * w)) ^ (-(d : ℝ) / 2) *
                  Real.exp (-‖eta‖ ^ 2 / (2 * (2 * w)))) := by
              rw [← Real.exp_add]; congr 3; field_simp [hw.ne']; ring
      have hodd : ∫ eta : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d w eta • eta = 0 := by
        have hneg := integral_neg_eq_self (μ := volume)
          (fun eta : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d w eta • eta)
        rw [show (fun eta : EuclideanSpace ℝ (Fin d) ↦
              isotropicGaussianPDFReal d w (-eta) • (-eta)) =
            fun eta ↦ -(isotropicGaussianPDFReal d w eta • eta) from
          funext fun eta ↦ by simp [isotropicGaussianPDFReal_def], integral_neg] at hneg
        exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [← hneg]; exact neg_add_cancel _
          : (2 : ℝ) • ∫ eta, isotropicGaussianPDFReal d w eta • eta = 0)).resolve_left two_ne_zero
      rw [show (fun eta : EuclideanSpace ℝ (Fin d) ↦
            isotropicGaussianPDFReal d w eta • (eta + m)) =
          fun eta ↦ isotropicGaussianPDFReal d w eta • eta +
            isotropicGaussianPDFReal d w eta • m by ext eta; simp [smul_add],
        integral_add hint_eta ((integrable_isotropicGaussianPDFReal d hw).smul_const m),
        hodd, zero_add, integral_smul_const,
        integral_isotropicGaussianPDFReal_eq_one hd hw, one_smul]
    rw [htheta]; dsimp only [m, w]
    rw [Real.rpow_add h1v, Real.rpow_one, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg h1v.le, smul_smul, smul_smul, halfCauchyPDFReal_of_pos hlam]
    congr 1
    field_simp [h1v.ne', Real.pi_ne_zero,
      (by positivity : (1 + lam ^ 2 * tau ^ 2) ^ ((d : ℝ) / 2) ≠ 0),
      (by positivity : lam ^ 2 + 1 ≠ 0)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_smul_const, integral_const_mul,
    integral_sub (integrableOn_ghsMarginalC d (‖y‖ ^ 2 / 2) hb)
      ((integrableOn_ghsMarginalC (d + 2) (‖y‖ ^ 2 / 2) hb).congr_fun
        (fun _ _ ↦ by dsimp only; congr 3; push_cast; ring) measurableSet_Ioi),
    ← ghsMarginalC_def, ← ghsMarginalD_def, prefactor_ghsScaledMarginalPDFReal, smul_smul,
    ghsPosteriorMean_def]
  congr 1; dsimp only [ghsScaledMarginalPDFReal]
  field_simp [(by positivity : (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) ≠ 0),
    (ghsMarginalC_pos d (‖y‖ ^ 2 / 2) hb).ne']

/-- **Tweedie's Posterior Mean Identity**:
$\mathbb{E}(\boldsymbol{\theta} \mid \mathbf{y}) = \mathbf{y} + \nabla_{\mathbf{y}} \log
\mathfrak{p}(\mathbf{y})$. -/
theorem ghsPosteriorMean_eq_add_ghsMarginalScore (d : ℕ) (tau : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ghsPosteriorMean d tau y = y + ghsMarginalScore d tau y := by
  rw [ghsPosteriorMean_def, ghsMarginalScore_def, sub_smul, one_smul, neg_smul, sub_eq_add_neg]

/-- **Score–Estimation Error Norm Identity**:
$\|\mathbf{y} - \mathbb{E}(\boldsymbol{\theta} \mid \mathbf{y})\| =
\|\nabla_{\mathbf{y}} \log \mathfrak{p}(\mathbf{y})\|$. -/
theorem norm_sub_ghsPosteriorMean_eq_norm_ghsMarginalScore (d : ℕ) (tau : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖y - ghsPosteriorMean d tau y‖ = ‖ghsMarginalScore d tau y‖ := by
  rw [ghsPosteriorMean_eq_add_ghsMarginalScore, sub_add_cancel_left, norm_neg]

private lemma continuous_ghsMarginalC_quad (d : ℕ) {tau : ℝ} (htau : 0 < tau) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ghsMarginalC d (‖y‖ ^ 2 / 2) (tau ^ 2)) := by
  have hexp : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (Real.log (ghsScaledMarginalPDFReal d tau y))) :=
    Real.continuous_exp.comp (show Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.log (ghsScaledMarginalPDFReal d tau y)) from
      fun y ↦ (hasFDerivAt_log_ghsScaledMarginalPDFReal d htau y).differentiableAt).continuous
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (Real.log (ghsScaledMarginalPDFReal d tau y))) = ghsScaledMarginalPDFReal d tau from
    funext fun y ↦ Real.exp_log (ghsScaledMarginalPDFReal_pos d htau y)] at hexp
  refine (hexp.const_mul
    ((2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2))⁻¹).congr fun y ↦ ?_
  dsimp only [ghsScaledMarginalPDFReal]
  field_simp [(by positivity : (2 ^ ((d : ℝ) - 2) * Real.pi ^ (d + 2)) ^ (-(1 : ℝ) / 2) ≠ 0)]

/-- **Result 3 (Part 2 — Uniform & Marginal $L^1$ Posterior Shrinkage Bound)**: for $d \ge 1$
and $\tau > 0$, there exists
$b_\tau \ge 0$ such that $\|\mathbf{y} - \mathbb{E}(\boldsymbol{\theta}\mid\mathbf{y})\| \le b_\tau$
and $\mathbb{E}\|\mathbf{y} - \mathbb{E}(\boldsymbol{\theta}\mid\mathbf{y})\| \le b_\tau$. -/
theorem exists_marginal_expectation_norm_sub_posteriorMean_le {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (htau : 0 < tau) :
    ∃ b_tau : ℝ, 0 ≤ b_tau ∧
      (∀ y : EuclideanSpace ℝ (Fin d), ‖y - ghsPosteriorMean d tau y‖ ≤ b_tau) ∧
      ∫ y : EuclideanSpace ℝ (Fin d),
        ghsScaledMarginalPDFReal d tau y * ‖y - ghsPosteriorMean d tau y‖ ≤ b_tau := by
  obtain ⟨C, hC_pos, hC⟩ := ghsMarginalScore_tail_asymptotic hd htau
  let b_tau : ℝ := max (Real.sqrt 2) (((d : ℝ) + 1 + C / 2) / Real.sqrt 2)
  have hunif : ∀ y : EuclideanSpace ℝ (Fin d), ‖y - ghsPosteriorMean d tau y‖ ≤ b_tau := by
    intro y; rw [norm_sub_ghsPosteriorMean_eq_norm_ghsMarginalScore]
    by_cases hy2 : ‖y‖ ^ 2 ≤ 2
    · rw [ghsMarginalScore_def, norm_smul, Real.norm_eq_abs, abs_neg]
      have hb := sq_pos_of_pos htau; have hC_pos' := ghsMarginalC_pos d (‖y‖ ^ 2 / 2) hb
      have hy_le : ‖y‖ ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg y)]; exact Real.sqrt_le_sqrt hy2
      exact (mul_le_mul ((abs_of_nonneg (div_nonneg (ghsMarginalD_pos d (‖y‖ ^ 2 / 2) hb).le
          hC_pos'.le)).le.trans ((div_le_one hC_pos').mpr
            (ghsMarginalD_le_ghsMarginalC d (‖y‖ ^ 2 / 2) hb))) hy_le (norm_nonneg y)
        zero_le_one).trans (by rw [one_mul]; exact le_max_left _ _)
    · have hy2_gt : 2 < ‖y‖ ^ 2 := lt_of_not_ge hy2
      have hy_ge_sqrt : Real.sqrt 2 ≤ ‖y‖ := by
        rw [← Real.sqrt_sq (norm_nonneg y)]; exact Real.sqrt_le_sqrt hy2_gt.le
      exact (norm_ghsMarginalScore_le_of_two_le_sq hC_pos hC hy2_gt.le).trans
        ((div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr zero_lt_two)
          hy_ge_sqrt).trans (le_max_right _ _))
  obtain ⟨hint_p, h_int_one⟩ := integrable_ghsScaledMarginalPDFReal_and_integral_eq_one hd htau
  have hcont_score : Continuous (ghsMarginalScore d tau) := by
    have hquad : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 2) := by
      simpa [div_eq_mul_inv] using
        ((contDiff_norm_sq (E := EuclideanSpace ℝ (Fin d)) ℝ).differentiable
          (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)).mul_const (2 : ℝ)⁻¹
    have hD_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        ghsMarginalD d (‖y‖ ^ 2 / 2) (tau ^ 2)) := by
      rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ghsMarginalD d (‖z‖ ^ 2 / 2) (tau ^ 2)) =
          fun z ↦ ghsMarginalC (d + 2) (‖z‖ ^ 2 / 2) (tau ^ 2) from
        funext fun z ↦ ghsMarginalD_eq_ghsMarginalC_add_two d (‖z‖ ^ 2 / 2) (tau ^ 2)]
      exact fun y ↦ by simpa [Function.comp_def] using
        ((hasDerivAt_ghsMarginalC (d + 2) (sq_pos_of_pos htau) (‖y‖ ^ 2 / 2)).comp_hasFDerivAt y
          (hquad y).hasFDerivAt).differentiableAt
    exact (hD_diff.continuous.div (continuous_ghsMarginalC_quad d htau)
      fun y ↦ (ghsMarginalC_pos d (‖y‖ ^ 2 / 2) (sq_pos_of_pos htau)).ne').neg.smul
      continuous_id
  have hcont_err :
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - ghsPosteriorMean d tau y‖) := by
    rw [funext (norm_sub_ghsPosteriorMean_eq_norm_ghsMarginalScore d tau)]
    exact continuous_norm.comp hcont_score
  have hint_prod : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ghsScaledMarginalPDFReal d tau y * ‖y - ghsPosteriorMean d tau y‖) := by
    refine (hint_p.const_mul b_tau).mono'
      (((continuous_ghsMarginalC_quad d htau).const_mul _).mul
        hcont_err).aestronglyMeasurable ?_
    filter_upwards with y; have hp_nn := (ghsScaledMarginalPDFReal_pos d htau y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp_nn (norm_nonneg _)), mul_comm b_tau]
    exact mul_le_mul_of_nonneg_left (hunif y) hp_nn
  refine ⟨b_tau, le_trans (Real.sqrt_nonneg 2) (le_max_left _ _), hunif, ?_⟩
  exact (integral_mono hint_prod (hint_p.mul_const b_tau) fun y ↦
    mul_le_mul_of_nonneg_left (hunif y) (ghsScaledMarginalPDFReal_pos d htau y).le).trans_eq
    (by rw [integral_mul_const, h_int_one, one_mul])

end Papers.arxiv_2407_11423

end
