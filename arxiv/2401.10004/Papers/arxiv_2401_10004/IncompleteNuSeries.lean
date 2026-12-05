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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2401_10004.RecipGammaSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Section 4: Series, Calculus, and Euler-Mascheroni Bounds for `E(x, z)` (Proposition 2812a(d)–(j))

This module formalizes parts (d)–(j) of Proposition `\label{2812a}` in Section 4 (lines 524–552)
of Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`), including
the entire Maclaurin expansion of `x^t / Γ(t + 1)` and `E(x, z)`, termwise derivatives and
iterated integrals, joint smoothness (`ContDiffOn ℝ ⊤`), the iterated Euler operator identity,
and the repaired log-convexity upper bounds with `-γ` (`\Gamma(t + 1) \ge e^{-\gamma t}`).

## Main declarations

* `Papers.«arxiv-2401.10004».hasSum_recipGammaCoeffX`,
  `Papers.«arxiv-2401.10004».hasSum_iteratedDeriv_rpow_div_Gamma`,
  `Papers.«arxiv-2401.10004».hasSum_iteratedIntegral_rpow_div_Gamma`,
  `Papers.«arxiv-2401.10004».hasSum_incompleteNu`,
  `Papers.«arxiv-2401.10004».contDiffOn_incompleteNu`,
  `Papers.«arxiv-2401.10004».iteratedDeriv_incompleteNu_right`,
  `Papers.«arxiv-2401.10004».deriv_recipGammaCoeffX_zero`,
  `Papers.«arxiv-2401.10004».deriv_recipGammaCoeffX_succ`,
  `Papers.«arxiv-2401.10004».recipGammaCoeffX_one`, and
  `Papers.«arxiv-2401.10004».iteratedEulerOp_incompleteNu`:
  Proposition `\label{2812a}`(d)–(i).
* `Papers.«arxiv-2401.10004».exp_neg_eulerMascheroni_mul_le_Gamma`,
  `Papers.«arxiv-2401.10004».incompleteNu_exp_neg_eulerMascheroni_le`,
  `Papers.«arxiv-2401.10004».incompleteNu_le_exp_eulerMascheroni`, and
  `Papers.«arxiv-2401.10004».prop_2812a_j_counterexample`:
  log-convexity lower bound `\Gamma(t + 1) \ge e^{-\gamma t}`, repaired Proposition
  `\label{2812a}`(j), and counterexample to the unadjusted sign.

## Source correspondence

* Formalizes Section 4 (Proposition 18(d)–(j)) of `main.tex` (`arXiv:2401.10004v2`).
* In Proposition 18(j), the supporting tangent bound from log-convexity of `Γ` at `1`
  (`Γ'(1) = -γ`) is `Γ(t + 1) ≥ e^{-γ t}` (`exp_neg_eulerMascheroni_mul_le_Gamma`);
  `incompleteNu_exp_neg_eulerMascheroni_le` and `incompleteNu_le_exp_eulerMascheroni` establish
  the sharp bounds with `-γ`, while `prop_2812a_j_counterexample` verifies strict failure of
  the unadjusted sign at `z = 1` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Filter MeasureTheory Set
open scoped ContDiff Interval Nat Topology

/-! ### Maclaurin Series, Termwise Calculus, and Smoothness for `E(x, z)`
(Proposition `\label{2812a}`(d)–(i)) -/

/-- Entire Maclaurin series expansion `x^t / Γ(t + 1) = ∑_{n=0}^∞ c_n(x) t^n` on `ℝ`
(Proposition `\label{2812a}`(d)). -/
theorem hasSum_recipGammaCoeffX {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum (fun n : ℕ ↦ recipGammaCoeffX n x * t ^ n) (x ^ t / Real.Gamma (t + 1)) := by
  have h1 := hasSum_recipGammaCoeff t
  have h2 := NormedSpace.expSeries_div_hasSum_exp (Real.log x * t)
  have h1_norm : Summable fun n : ℕ ↦ ‖recipGammaCoeff n * t ^ n‖ := summable_norm_recipGammaCoeff t
  have h2_norm : Summable fun n : ℕ ↦ ‖(Real.log x * t) ^ n / (n.factorial : ℝ)‖ :=
    ((NormedSpace.expSeries_div_hasSum_exp (|Real.log x * t|)).summable).congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n.factorial)]
  have hprod := hasSum_sum_range_mul_of_summable_norm h1_norm h2_norm
  rw [h1.tsum_eq, h2.tsum_eq, ← Real.exp_eq_exp_ℝ, ← Real.rpow_def_of_pos hx,
    mul_comm (Real.log x) t, ← div_eq_inv_mul] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [recipGammaCoeffX_def, ← Finset.sum_range_reflect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_eq : n + 1 - 1 - k = n - k := by omega
  rw [hk_eq, Nat.sub_sub_self hk_le, mul_pow]
  have hpow : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hpow]; ring

private noncomputable def absRecipGammaCoeffX (n : ℕ) (M : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), |recipGammaCoeff (n - k)| * M ^ k / (k.factorial : ℝ)

private lemma absRecipGammaCoeffX_nonneg (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ absRecipGammaCoeffX n M :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma summable_absRecipGammaCoeffX_mul_pow {M : ℝ} (hM : 0 ≤ M) (R : ℝ) :
    Summable fun n : ℕ ↦ absRecipGammaCoeffX n M * |R| ^ n := by
  have h1 : Summable fun n : ℕ ↦ ‖|recipGammaCoeff n| * |R| ^ n‖ :=
    (summable_norm_recipGammaCoeff R).congr fun n ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul, abs_pow]
  have h2 : Summable fun n : ℕ ↦ ‖(M * |R|) ^ n / (n.factorial : ℝ)‖ :=
    ((NormedSpace.expSeries_div_hasSum_exp (M * |R|)).summable).congr fun n ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
  refine (hasSum_sum_range_mul_of_summable_norm h1 h2).summable.congr fun n ↦ ?_
  dsimp only [absRecipGammaCoeffX]; rw [← Finset.sum_range_reflect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_eq : n + 1 - 1 - k = n - k := by omega
  rw [hk_eq, Nat.sub_sub_self hk_le, mul_pow]
  have hpow : |R| ^ n = |R| ^ k * |R| ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hpow]; ring

private lemma summable_abs_recipGammaCoeffX_mul_pow (x R : ℝ) :
    Summable fun n : ℕ ↦ |recipGammaCoeffX n x| * |R| ^ n := by
  refine (summable_absRecipGammaCoeffX_mul_pow (abs_nonneg (Real.log x)) R).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  rw [recipGammaCoeffX_def]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc |∑ k ∈ Finset.range (n + 1),
          recipGammaCoeff (n - k) * (Real.log x) ^ k / (k.factorial : ℝ)|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |recipGammaCoeff (n - k) * (Real.log x) ^ k / (k.factorial : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = absRecipGammaCoeffX n |Real.log x| := by
        dsimp only [absRecipGammaCoeffX]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < k.factorial)]

private lemma summable_ascPochhammer_recipGammaCoeffX (k : ℕ) (x R : ℝ) :
    Summable fun n : ℕ ↦
      |(ascPochhammer ℝ k).eval ((n : ℝ) + 1) * recipGammaCoeffX (n + k) x| * |R| ^ n := by
  let S : ℝ := |R| + 1
  have hS : 0 < S := by positivity
  have hR_lt : |R| < S := by dsimp [S]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (summable_abs_recipGammaCoeffX_mul_pow x S).tendsto_atTop_zero 1 zero_lt_one
  have hpoch_le (n : ℕ) : |(ascPochhammer ℝ k).eval ((n : ℝ) + 1)| ≤ ((n + k : ℕ) : ℝ) ^ k := by
    rw [abs_of_pos (ascPochhammer_pos k ((n : ℝ) + 1) (by positivity))]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, pow_succ]
      exact mul_le_mul
        (ih.trans (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : n + k ≤ n + (k + 1))) k))
        (by push_cast; linarith) (by positivity) (by positivity)
  have hq_norm : ‖|R| / S‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hS).mpr hR_lt
  have hpow_geom : Summable fun n : ℕ ↦ (n : ℝ) ^ k * (|R| / S) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k hq_norm
  have hgeom_poly : Summable fun n : ℕ ↦ ((n + k : ℕ) : ℝ) ^ k * (|R| / S) ^ n := by
    have h1 := (summable_nat_add_iff k).mpr hpow_geom
    by_cases hR0 : R = 0
    · subst hR0; simp only [abs_zero, zero_div]
      exact (hasSum_single 0 fun n hn ↦ by simp [hn]).summable
    · have hq : (|R| / S) ^ k ≠ 0 := pow_ne_zero k (div_pos (abs_pos.mpr hR0) hS).ne'
      refine (h1.mul_right ((|R| / S) ^ k)⁻¹).congr fun n ↦ ?_
      rw [Nat.add_comm n k, pow_add]; field_simp [hq]
  refine hgeom_poly.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : |recipGammaCoeffX (n + k) x| * S ^ (n + k) ≤ 1 := by
    have h1 := hN (n + k) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos hS] at h1; exact (le_abs_self _).trans h1.le
  rw [Real.norm_of_nonneg (by positivity), abs_mul]
  have hS_pow : S ^ (n + k) ≠ 0 := pow_ne_zero _ hS.ne'
  have hS_ge : (1 : ℝ) ≤ S ^ k := one_le_pow₀ (by dsimp [S]; linarith [abs_nonneg R])
  calc |(ascPochhammer ℝ k).eval ((n : ℝ) + 1)| * |recipGammaCoeffX (n + k) x| * |R| ^ n
      ≤ ((n + k : ℕ) : ℝ) ^ k * |recipGammaCoeffX (n + k) x| * |R| ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpoch_le n) (abs_nonneg _))
          (pow_nonneg (abs_nonneg R) n)
    _ ≤ ((n + k : ℕ) : ℝ) ^ k * |recipGammaCoeffX (n + k) x| * |R| ^ n * S ^ k :=
        le_mul_of_one_le_right (by positivity) hS_ge
    _ = (|recipGammaCoeffX (n + k) x| * S ^ (n + k)) *
          (((n + k : ℕ) : ℝ) ^ k * (|R| / S) ^ n) := by rw [div_pow, pow_add]; field_simp [hS_pow]
    _ ≤ 1 * (((n + k : ℕ) : ℝ) ^ k * (|R| / S) ^ n) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((n + k : ℕ) : ℝ) ^ k * (|R| / S) ^ n := one_mul _

/-- Termwise `k`-th derivative series of `t ↦ x^t / Γ(t + 1)` on `ℝ`
(Proposition `\label{2812a}`(e), first part). -/
theorem hasSum_iteratedDeriv_rpow_div_Gamma {x : ℝ} (hx : 0 < x) (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦
        (ascPochhammer ℝ k).eval ((n : ℝ) + 1) * recipGammaCoeffX (n + k) x * t ^ n)
      (iteratedDeriv k (fun u : ℝ ↦ x ^ u / Real.Gamma (u + 1)) t) := by
  induction k generalizing t with
  | zero => simpa using hasSum_recipGammaCoeffX hx t
  | succ k ih =>
    let R : ℝ := |t| + 1
    have hR : 0 < R := by positivity
    have hs_abs : Summable fun n : ℕ ↦
        |(ascPochhammer ℝ k).eval ((n : ℝ) + 1) * recipGammaCoeffX (n + k) x| * R ^ n := by
      simpa [abs_of_pos hR] using summable_ascPochhammer_recipGammaCoeffX k x R
    have hd := hasDerivAt_powerSeries (show |t| < R by dsimp [R]; linarith) hs_abs
    have heq : (fun u : ℝ ↦ ∑' n : ℕ,
        (ascPochhammer ℝ k).eval ((n : ℝ) + 1) * recipGammaCoeffX (n + k) x * u ^ n) =
        iteratedDeriv k (fun u : ℝ ↦ x ^ u / Real.Gamma (u + 1)) := funext fun u ↦ (ih u).tsum_eq
    rw [heq] at hd; rw [iteratedDeriv_succ, hd.deriv]
    have hmaj : Summable fun n : ℕ ↦
        |(ascPochhammer ℝ (k + 1)).eval ((n : ℝ) + 1) * recipGammaCoeffX (n + (k + 1)) x| *
          |t| ^ n := summable_ascPochhammer_recipGammaCoeffX (k + 1) x t
    have hsum_deriv : Summable fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) *
          ((ascPochhammer ℝ k).eval (((n + 1 : ℕ) : ℝ) + 1) *
            recipGammaCoeffX (n + 1 + k) x) * t ^ n := by
      refine hmaj.of_norm_bounded fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc, Nat.cast_add, Nat.cast_one,
        ascPochhammer_eval_succ, ascPochhammer_succ_eval, show n + 1 + k = n + (k + 1) by omega]
    refine hsum_deriv.hasSum.congr_fun fun n ↦ ?_
    rw [← mul_assoc, Nat.cast_add, Nat.cast_one, ascPochhammer_eval_succ, ascPochhammer_succ_eval,
      show n + 1 + k = n + (k + 1) by omega]

/-- Termwise `k`-fold iterated integral series of `t ↦ x^t / Γ(t + 1)` from `0` to `t`
(Proposition `\label{2812a}`(e), second part). -/
theorem hasSum_iteratedIntegral_rpow_div_Gamma {x : ℝ} (hx : 0 < x) (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦
        (recipGammaCoeffX n x / (descPochhammer ℝ k).eval ((n + k : ℕ) : ℝ)) * t ^ (n + k))
      (Nat.iterate (fun f : ℝ → ℝ ↦ fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, f s) k
        (fun u : ℝ ↦ x ^ u / Real.Gamma (u + 1)) t) := by
  have hdesc_ge (m n : ℕ) : (1 : ℝ) ≤ (descPochhammer ℝ m).eval ((n + m : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        show ((n + (m + 1) : ℕ) : ℝ) - 1 = ((n + m : ℕ) : ℝ) by push_cast; ring]
      have hm1 : (1 : ℝ) ≤ ((n + (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n + (m + 1))
      nlinarith [ihm]
  induction k generalizing t with
  | zero => simpa using hasSum_recipGammaCoeffX hx t
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let F : ℕ → ℝ → ℝ := fun n s ↦
      (recipGammaCoeffX n x / (descPochhammer ℝ k).eval ((n + k : ℕ) : ℝ)) * s ^ (n + k)
    have hbound : Summable fun n : ℕ ↦ |recipGammaCoeffX n x| * |t| ^ (n + k) :=
      ((summable_abs_recipGammaCoeffX_mul_pow x t).mul_right (|t| ^ k)).congr fun n ↦ by
        rw [pow_add, mul_assoc]
    have hint_dom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := 0) (b := t) (F := F)
      (fun n _ ↦ |recipGammaCoeffX n x| * |t| ^ (n + k))
      (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun s hs ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ hbound)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ ih s)
    · have hterm_int (n : ℕ) :
          (∫ u in (0 : ℝ)..t, F n u) =
            recipGammaCoeffX n x / (descPochhammer ℝ (k + 1)).eval ((n + (k + 1) : ℕ) : ℝ) *
              t ^ (n + (k + 1)) := by
        dsimp only [F]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
          descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
          show ((n + (k + 1) : ℕ) : ℝ) - 1 = ((n + k : ℕ) : ℝ) by push_cast; ring,
          show n + k + 1 = n + (k + 1) by omega]
        have hd_ne : (descPochhammer ℝ k).eval ((n + k : ℕ) : ℝ) ≠ 0 := by linarith [hdesc_ge k n]
        have hm_ne : ((n + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hd_ne, hm_ne]; push_cast; ring
      exact hint_dom.congr_fun fun n ↦ (hterm_int n).symm
    · have hs_le : |s| ≤ |t| := by
        rcases le_total 0 t with ht0 | ht0
        · rw [Set.uIoc_of_le ht0] at hs; rw [abs_of_nonneg hs.1.le, abs_of_nonneg ht0]; exact hs.2
        · rw [Set.uIoc_of_ge ht0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      dsimp only [F]
      have hd_pos : 0 < (descPochhammer ℝ k).eval ((n + k : ℕ) : ℝ) := by linarith [hdesc_ge k n]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd_pos, abs_pow]
      exact mul_le_mul (div_le_self (abs_nonneg _) (hdesc_ge k n))
        (pow_le_pow_left₀ (abs_nonneg _) hs_le _) (by positivity) (abs_nonneg _)

/-- Power series expansion `E(x, z) = ∑_{n=0}^∞ c_n(x) z^{n+1} / (n + 1)`
(Proposition `\label{2812a}`(f), first part). -/
theorem hasSum_incompleteNu {x : ℝ} (hx : 0 < x) (z : ℝ) :
    HasSum (fun n : ℕ ↦ recipGammaCoeffX n x * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      (incompleteNu x z) := by
  have h1 := hasSum_iteratedIntegral_rpow_div_Gamma hx 1 z
  simp only [descPochhammer_one, Polynomial.eval_X, Function.iterate_one] at h1
  rw [← incompleteNu_def] at h1; exact h1.congr_fun fun _ ↦ by ring

private noncomputable def complexRecipGammaCoeffX (n : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (recipGammaCoeff (n - k) : ℂ) * (Complex.log w) ^ k / (k.factorial : ℂ)

private lemma complexRecipGammaCoeffX_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    complexRecipGammaCoeffX n (x : ℂ) = (recipGammaCoeffX n x : ℂ) := by
  dsimp only [complexRecipGammaCoeffX, recipGammaCoeffX]; push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Complex.ofReal_log hx.le]

private lemma differentiableAt_complexRecipGammaCoeffX (n : ℕ)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (complexRecipGammaCoeffX n) w := by
  have h : ∀ s : Finset ℕ, DifferentiableAt ℂ
      (fun z ↦ ∑ k ∈ s, (recipGammaCoeff (n - k) : ℂ) * (Complex.log z) ^ k / (k.factorial : ℂ))
      w := fun s ↦ Finset.induction_on s (by simp) fun a s ha ihs ↦ by
    simp only [Finset.sum_insert ha]
    exact ((((Complex.differentiableAt_log hw).pow a).const_mul _).div_const _).add ihs
  exact h (Finset.range (n + 1))

private lemma hasDerivAt_complexRecipGammaCoeffX_succ (n : ℕ) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (complexRecipGammaCoeffX (n + 1))
      (complexRecipGammaCoeffX n w * w⁻¹) w := by
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.range (n + 2)) ↦
    (((hasDerivAt_pow k (Complex.log w)).comp w (Complex.hasDerivAt_log hw)).const_mul
      (recipGammaCoeff (n + 1 - k) : ℂ)).div_const (k.factorial : ℂ)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp [complexRecipGammaCoeffX])).congr_deriv ?_
  rw [Finset.sum_range_succ', complexRecipGammaCoeffX, Finset.sum_mul]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
  refine Finset.sum_congr (M := ℂ) rfl fun k _ ↦ ?_
  rw [Nat.add_sub_add_right, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  field_simp [hk1, hfac, hw0]

private lemma norm_complexRecipGammaCoeffX_le (n : ℕ) {w : ℂ} {M : ℝ} (hM : ‖Complex.log w‖ ≤ M) :
    ‖complexRecipGammaCoeffX n w‖ ≤ absRecipGammaCoeffX n M := by
  dsimp only [complexRecipGammaCoeffX, absRecipGammaCoeffX]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM k) (abs_nonneg _))
    (by positivity)

private lemma closedBall_ofReal_subset_slitPlane {x : ℝ} (hx : 0 < x) :
    Metric.closedBall (x : ℂ) (x / 2) ⊆ Complex.slitPlane := by
  intro w hw; rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre := (Complex.abs_re_le_norm (w - (x : ℂ))).trans hw
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre.1]))

private lemma exists_bound_log_closedBall {x : ℝ} (hx : 0 < x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Metric.closedBall (x : ℂ) (x / 2), ‖Complex.log w‖ ≤ M := by
  have hcont : ContinuousOn Complex.log (Metric.closedBall (x : ℂ) (x / 2)) := fun w hw ↦
    (Complex.differentiableAt_log
      (closedBall_ofReal_subset_slitPlane hx hw)).differentiableWithinAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (x : ℂ) (x / 2)).exists_bound_of_continuousOn hcont
  exact ⟨max M₀ 0, le_max_right _ _, fun w hw ↦ (hM₀ w hw).trans (le_max_left _ _)⟩

private lemma tendstoUniformlyOn_contDiffOn_nat
    {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (m : ℕ) :
    ∀ {F : ℕ → V → E} {f : V → E} {U : Set V},
      TendstoUniformlyOn F f atTop U →
      (∀ n : ℕ, ContDiffOn ℂ m (F n) U) →
      IsOpen U → ContDiffOn ℂ m f U := by
  induction m generalizing E with
  | zero =>
    intro F f U hf hF _
    simp only [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    exact hf.continuousOn (Eventually.of_forall hF).frequently
  | succ m ih =>
    intro F f U hf hF hU
    simp only [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hF ⊢
    have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n ↦ (hF n).1
    refine ⟨hf.differentiableOn (Eventually.of_forall hF_diff) hU, fun h ↦ by simp at h, ?_⟩
    intro x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
    have hr : 0 < R / 2 := half_pos hR
    have hsub : ∀ z ∈ Metric.ball x (R / 2), Metric.ball z (R / 2) ⊆ U := fun z hz ↦
      (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hz])).trans hRU
    have hcauchy : UniformCauchySeqOn (fun n z ↦ fderiv ℂ (F n) z) atTop
        (Metric.ball x (R / 2)) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hpos : 0 < ε * (R / 2) / 8 := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hf (ε * (R / 2) / 8) hpos)
      refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
      have hdiff_mn : DifferentiableOn ℂ (fun w ↦ F m w - F n w) (Metric.ball z (R / 2)) :=
        ((hF_diff m).sub (hF_diff n)).mono (hsub z hz)
      have hbound_mn : ∀ w ∈ Metric.ball z (R / 2), ‖F m w - F n w‖ ≤ ε * (R / 2) / 4 := by
        intro w hw
        have hwU : w ∈ U := hsub z hz hw
        have h1 := hN m hm w hwU; have h2 := hN n hn w hwU
        rw [dist_eq_norm, norm_sub_rev (f w)] at h1
        rw [dist_eq_norm] at h2
        calc ‖F m w - F n w‖ ≤ ‖F m w - f w‖ + ‖f w - F n w‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε * (R / 2) / 8 + ε * (R / 2) / 8 := by linarith
          _ = ε * (R / 2) / 4 := by ring
      have hfd := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hdiff_mn hr hbound_mn
      rw [fderiv_fun_sub ((hF_diff m z (hsub z hz (Metric.mem_ball_self hr))).differentiableAt
            (hU.mem_nhds (hsub z hz (Metric.mem_ball_self hr))))
          ((hF_diff n z (hsub z hz (Metric.mem_ball_self hr))).differentiableAt
            (hU.mem_nhds (hsub z hz (Metric.mem_ball_self hr))))] at hfd
      rw [dist_eq_norm]
      calc ‖fderiv ℂ (F m) z - fderiv ℂ (F n) z‖
          ≤ 2 * (ε * (R / 2) / 4) / (R / 2) := hfd
        _ = ε / 2 := by field_simp [hr.ne']; norm_num
        _ < ε := by linarith
    choose! g' hg' using fun z (hz : z ∈ Metric.ball x (R / 2)) ↦
      cauchy_map_iff_exists_tendsto.mp (hcauchy.cauchy_map hz)
    have hT := hcauchy.tendstoUniformlyOn_of_tendsto hg'
    have hfd_eq : EqOn (fderiv ℂ f) g' (Metric.ball x (R / 2)) := by
      intro z hz
      have hhas := hasFDerivAt_of_tendstoUniformlyOnFilter
        (hT.tendstoUniformlyOnFilter.mono_right
          (le_principal_iff.mpr (Metric.isOpen_ball.mem_nhds hz)))
        (((Eventually.of_forall hF_diff).prod_mk
          (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦
            hU.mem_nhds (hsub y hy (Metric.mem_ball_self hr)))).mono fun p hp ↦
          (hp.1.differentiableAt hp.2).hasFDerivAt)
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦
          hf.tendsto_at (hsub y hy (Metric.mem_ball_self hr)))
      exact hhas.fderiv
    have hcd_g' : ContDiffOn ℂ m g' (Metric.ball x (R / 2)) := by
      refine ih (E := V →L[ℂ] E) hT (fun n ↦ ?_) Metric.isOpen_ball
      exact ((hF n).2.2).mono ((Metric.ball_subset_ball (by linarith)).trans hRU)
    exact ((hcd_g'.congr hfd_eq).contDiffAt (Metric.ball_mem_nhds x hr)).contDiffWithinAt

/-- Smoothness (`ContDiffOn ℝ ∞`) of `E(x, z)` on `ℝ_{>0} × ℝ_{>0}`
(Proposition `\label{2812a}`(f), second part). -/
theorem contDiffOn_incompleteNu :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ incompleteNu p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  intro ⟨x₀, z₀⟩ ⟨(hx₀ : 0 < x₀), _⟩
  let rx : ℝ := x₀ / 2
  have hrx : 0 < rx := half_pos hx₀
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_log_closedBall hx₀
  let R : ℝ := ‖(z₀ : ℂ)‖ + 1
  have hR : 0 < R := by positivity
  have hmaj : Summable fun n : ℕ ↦ absRecipGammaCoeffX n M * R ^ (n + 1) :=
    ((summable_absRecipGammaCoeffX_mul_pow hM_nn R).mul_right R).congr fun n ↦ by
      rw [abs_of_pos hR, pow_succ, mul_assoc]
  let F : ℕ → ℂ → ℂ → ℂ := fun n w ζ ↦
    complexRecipGammaCoeffX n w * ζ ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  have hF_le (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (x₀ : ℂ) rx) (ζ : ℂ)
      (hζ : ζ ∈ Metric.ball (z₀ : ℂ) 1) : ‖F n w ζ‖ ≤ absRecipGammaCoeffX n M * R ^ (n + 1) := by
    dsimp only [F]; rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hζR : ‖ζ‖ ≤ R := by
      have h1 : ‖ζ - (z₀ : ℂ)‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
      have htri := norm_add_le (ζ - (z₀ : ℂ)) (z₀ : ℂ)
      rw [sub_add_cancel] at htri; dsimp [R]; linarith
    have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    exact (div_le_self (by positivity) h1_le).trans
      (mul_le_mul (norm_complexRecipGammaCoeffX_le n (hM w (Metric.ball_subset_closedBall hw)))
        (pow_le_pow_left₀ (norm_nonneg _) hζR (n + 1)) (by positivity)
        (absRecipGammaCoeffX_nonneg n hM_nn))
  let G : ℂ × ℂ → ℂ := fun p ↦ ∑' n : ℕ, F n p.1 p.2
  have hG_diff1 (ζ : ℂ) (hζ : ζ ∈ Metric.ball (z₀ : ℂ) 1) :
      DifferentiableOn ℂ (fun w ↦ G (w, ζ)) (Metric.ball (x₀ : ℂ) rx) :=
    Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun n w hw ↦ by
        dsimp only [F]
        exact (((differentiableAt_complexRecipGammaCoeffX n
          (closedBall_ofReal_subset_slitPlane hx₀
            (Metric.ball_subset_closedBall hw))).mul_const _).div_const _).differentiableWithinAt)
      Metric.isOpen_ball (fun n w hw ↦ hF_le n w hw ζ hζ)
  have hG_diff2 (w : ℂ) (hw : w ∈ Metric.ball (x₀ : ℂ) rx) :
      DifferentiableOn ℂ (fun ζ ↦ G (w, ζ)) (Metric.ball (z₀ : ℂ) 1) :=
    Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun n ζ _ ↦ by
        dsimp only [F]
        exact (((differentiableAt_id.pow (n + 1)).const_mul
          (complexRecipGammaCoeffX n w)).div_const _).differentiableWithinAt)
      Metric.isOpen_ball (fun n ζ hζ ↦ hF_le n w hw ζ hζ)
  let L₁ : ℂ × ℂ → ℂ := fun p ↦ deriv (fun w ↦ G (w, p.2)) p.1
  have hL₁_cont : ContinuousOn L₁ (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) := by
    let D : ℕ → ℂ × ℂ → ℂ := fun n p ↦ match n with
      | 0 => 0
      | m + 1 => (complexRecipGammaCoeffX m p.1 * p.1⁻¹) * (p.2 ^ (m + 2) / ((m + 2 : ℕ) : ℂ))
    have hL₁_eq : EqOn L₁ (fun p ↦ ∑' n : ℕ, D n p)
        (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) := by
      intro p hp
      have hp_mem := Set.mem_prod.mp hp
      have hts := Complex.hasSum_deriv_of_summable_norm hmaj
        (fun n w hw ↦ by
          dsimp only [F]
          exact (((differentiableAt_complexRecipGammaCoeffX n
            (closedBall_ofReal_subset_slitPlane hx₀
              (Metric.ball_subset_closedBall hw))).mul_const _).div_const
                _).differentiableWithinAt)
        Metric.isOpen_ball (fun n w hw ↦ hF_le n w hw p.2 hp_mem.2) hp_mem.1
      dsimp only [L₁, G]; rw [← hts.tsum_eq]; refine tsum_congr fun n ↦ ?_
      have hslit := closedBall_ofReal_subset_slitPlane hx₀ (Metric.ball_subset_closedBall hp_mem.1)
      cases n with
      | zero =>
        have hc0 : complexRecipGammaCoeffX 0 = fun _ : ℂ ↦ (1 : ℂ) := by
          ext z; simp [complexRecipGammaCoeffX]
        have hf0 : (fun w ↦ F 0 w p.2) = fun _ : ℂ ↦ p.2 := by ext w; simp [F, hc0]
        simp [D, hf0]
      | succ m =>
        have hd : HasDerivAt (fun w ↦ F (m + 1) w p.2)
            ((complexRecipGammaCoeffX m p.1 * p.1⁻¹) *
              (p.2 ^ (m + 2) / ((m + 2 : ℕ) : ℂ))) p.1 := by
          simpa only [F, mul_div_assoc] using
            (hasDerivAt_complexRecipGammaCoeffX_succ m hslit).mul_const
              (p.2 ^ (m + 2) / ((m + 2 : ℕ) : ℂ))
        exact hd.deriv
    refine ContinuousOn.congr ?_ hL₁_eq
    let u : ℕ → ℝ := fun n ↦ match n with
      | 0 => 0
      | m + 1 => rx⁻¹ * (absRecipGammaCoeffX m M * R ^ (m + 2))
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 1]
      exact (((summable_absRecipGammaCoeffX_mul_pow hM_nn R).mul_right (R * R)).mul_left
        rx⁻¹).congr fun m ↦ by dsimp [u]; rw [abs_of_pos hR]; ring
    refine continuousOn_tsum (fun n ↦ ?_) hu_sum (fun n p hp ↦ ?_)
    · cases n with
      | zero => exact continuousOn_const
      | succ m =>
        have h1 : DifferentiableOn ℂ (fun w ↦ complexRecipGammaCoeffX m w * w⁻¹)
            (Metric.ball (x₀ : ℂ) rx) := fun w hw ↦ by
          have hslit := closedBall_ofReal_subset_slitPlane hx₀ (Metric.ball_subset_closedBall hw)
          exact ((differentiableAt_complexRecipGammaCoeffX m hslit).mul
            (differentiableAt_inv (Complex.slitPlane_ne_zero hslit))).differentiableWithinAt
        exact ((h1.continuousOn.comp continuousOn_fst (fun _ hq ↦ (Set.mem_prod.mp hq).1)).mul
          ((continuous_snd.pow (m + 2)).div_const _).continuousOn)
    · cases n with
      | zero => simp [D, u]
      | succ m =>
        have hp_mem := Set.mem_prod.mp hp
        dsimp only [D, u]
        rw [norm_mul, norm_mul, norm_inv, norm_div, norm_pow, Complex.norm_natCast]
        have hp1_ge : rx ≤ ‖p.1‖ := by
          have h1 : ‖p.1 - (x₀ : ℂ)‖ < rx := by
            simpa [Metric.mem_ball, dist_eq_norm] using hp_mem.1
          have hsub : ‖(x₀ : ℂ)‖ - ‖p.1 - (x₀ : ℂ)‖ ≤ ‖p.1‖ := by
            have := norm_sub_norm_le (x₀ : ℂ) ((x₀ : ℂ) - p.1)
            rwa [sub_sub_cancel, norm_sub_rev] at this
          rw [Complex.norm_real, Real.norm_of_nonneg hx₀.le] at hsub
          dsimp [rx] at h1 ⊢; linarith
        have hζR : ‖p.2‖ ≤ R := by
          have h1 : ‖p.2 - (z₀ : ℂ)‖ < 1 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hp_mem.2
          have htri := norm_add_le (p.2 - (z₀ : ℂ)) (z₀ : ℂ)
          rw [sub_add_cancel] at htri; dsimp [R]; linarith
        have h1_le : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
        have hinv_le : ‖p.1‖⁻¹ ≤ rx⁻¹ := inv_anti₀ hrx hp1_ge
        have hterm1 := mul_le_mul
          (norm_complexRecipGammaCoeffX_le m (hM p.1 (Metric.ball_subset_closedBall hp_mem.1)))
          hinv_le (inv_nonneg.mpr (norm_nonneg _)) (absRecipGammaCoeffX_nonneg m hM_nn)
        have hterm2 : ‖p.2‖ ^ (m + 2) / ((m + 2 : ℕ) : ℝ) ≤ R ^ (m + 2) :=
          (div_le_self (by positivity) h1_le).trans (pow_le_pow_left₀ (norm_nonneg _) hζR _)
        calc ‖complexRecipGammaCoeffX m p.1‖ * ‖p.1‖⁻¹ * (‖p.2‖ ^ (m + 2) / ((m + 2 : ℕ) : ℝ))
            ≤ (absRecipGammaCoeffX m M * rx⁻¹) * R ^ (m + 2) :=
              mul_le_mul hterm1 hterm2 (by positivity)
                (mul_nonneg (absRecipGammaCoeffX_nonneg m hM_nn) (inv_nonneg.mpr hrx.le))
          _ = rx⁻¹ * (absRecipGammaCoeffX m M * R ^ (m + 2)) := by ring
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) := by
    intro p hp
    have hp_mem := Set.mem_prod.mp hp
    let L : ℂ × ℂ →L[ℂ] ℂ :=
      (L₁ p) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (deriv (fun ζ ↦ G (p.1, ζ)) p.2) • ContinuousLinearMap.snd ℂ ℂ ℂ
    refine (HasFDerivAt.differentiableAt (f' := L) ?_).differentiableWithinAt
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
    have hL₁_at : ContinuousAt L₁ p :=
      hL₁_cont.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp)
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
      Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hp_mem.1)
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
      Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hp_mem.2)
    obtain ⟨δ₃, hδ₃, hL₁_close⟩ :=
      Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hL₁_at (ε / 8) (by linarith))
    have hd2_at : HasDerivAt (fun ζ ↦ G (p.1, ζ)) (deriv (fun ζ ↦ G (p.1, ζ)) p.2) p.2 :=
      ((hG_diff2 p.1 hp_mem.1).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp_mem.2)).hasDerivAt
    obtain ⟨δ₄, hδ₄, hd2_close⟩ :=
      Metric.mem_nhds_iff.mp
        (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hd2_at) (ε / 2) (by linarith))
    let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (δ₃ / 2) (δ₄ / 2))
    filter_upwards [Metric.ball_mem_nhds p (show 0 < δ by positivity)] with q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hq1 : ‖q.1 - p.1‖ < δ := (norm_fst_le (q - p)).trans_lt hq
    have hq2 : ‖q.2 - p.2‖ < δ := (norm_snd_le (q - p)).trans_lt hq
    have hδ_le1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le2 : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le3 : δ ≤ δ₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le4 : δ ≤ δ₄ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hq_mem : q ∈ Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1 :=
      ⟨hδ₁_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith),
       hδ₂_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith)⟩
    have hball_q : Metric.closedBall p.1 ‖q.1 - p.1‖ ⊆ Metric.ball (x₀ : ℂ) rx :=
      fun w hw ↦ hδ₁_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        rw [Metric.mem_ball, dist_eq_norm]; linarith)
    let ψ : ℂ → ℂ := fun w ↦ G (w, q.2) - L₁ (p.1, q.2) * w
    have hψ_deriv : ∀ w ∈ Metric.closedBall p.1 ‖q.1 - p.1‖,
        HasDerivWithinAt ψ (L₁ (w, q.2) - L₁ (p.1, q.2)) (Metric.closedBall p.1 ‖q.1 - p.1‖) w :=
      fun w hw ↦ (((hG_diff1 q.2 (Set.mem_prod.mp hq_mem).2).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hball_q hw))).hasDerivAt.hasDerivWithinAt).sub
          (((hasDerivAt_id w).const_mul (L₁ (p.1, q.2))).congr_deriv (mul_one _)).hasDerivWithinAt
    have hψ_bound : ∀ w ∈ Metric.closedBall p.1 ‖q.1 - p.1‖,
        ‖L₁ (w, q.2) - L₁ (p.1, q.2)‖ ≤ ε / 4 := by
      intro w hw; rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h1 : dist (L₁ (w, q.2)) (L₁ p) < ε / 8 :=
        hL₁_close (show (w, q.2) ∈ Metric.ball p δ₃ by
          rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
          constructor <;> linarith)
      have h2 : dist (L₁ (p.1, q.2)) (L₁ p) < ε / 8 :=
        hL₁_close (show (p.1, q.2) ∈ Metric.ball p δ₃ by
          rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_self, norm_zero,
            max_lt_iff]
          exact ⟨hδ₃, by linarith⟩)
      rw [dist_eq_norm] at h1 h2
      calc ‖L₁ (w, q.2) - L₁ (p.1, q.2)‖
          ≤ ‖L₁ (w, q.2) - L₁ p‖ + ‖L₁ p - L₁ (p.1, q.2)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / 8 + ε / 8 := by rw [norm_sub_rev (L₁ p)]; linarith
        _ = ε / 4 := by ring
    have hmv := (convex_closedBall p.1 ‖q.1 - p.1‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_bound (Metric.mem_closedBall_self (norm_nonneg _))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
    have hψ_diff : ψ q.1 - ψ p.1 = G (q.1, q.2) - G (p.1, q.2) - L₁ (p.1, q.2) * (q.1 - p.1) := by
      dsimp only [ψ]; ring
    rw [hψ_diff] at hmv
    have hL₁_pq : ‖L₁ (p.1, q.2) - L₁ p‖ ≤ ε / 8 := by
      have h2 : dist (L₁ (p.1, q.2)) (L₁ p) < ε / 8 :=
        hL₁_close (show (p.1, q.2) ∈ Metric.ball p δ₃ by
          rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_self, norm_zero,
            max_lt_iff]
          exact ⟨hδ₃, by linarith⟩)
      rw [dist_eq_norm] at h2; exact h2.le
    have h2_term : ‖G (p.1, q.2) - G (p.1, p.2) - deriv (fun ζ ↦ G (p.1, ζ)) p.2 * (q.2 - p.2)‖ ≤
        (ε / 2) * ‖q.2 - p.2‖ := by
      by_cases hqp2 : q.2 = p.2
      · simp [hqp2]
      · have h4 : dist (‖q.2 - p.2‖⁻¹ *
            ‖G (p.1, q.2) - G (p.1, p.2) -
              (q.2 - p.2) • deriv (fun ζ ↦ G (p.1, ζ)) p.2‖) 0 < ε / 2 :=
          hd2_close (show q.2 ∈ Metric.ball p.2 δ₄ by
            rw [Metric.mem_ball, dist_eq_norm]; linarith)
        have hqp2_pos : 0 < ‖q.2 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp2)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), inv_mul_lt_iff₀ hqp2_pos] at h4
        simp only [smul_eq_mul, mul_comm (q.2 - p.2)] at h4
        linarith [mul_comm ‖q.2 - p.2‖ (ε / 2)]
    have hsplit : G q - G p - L (q - p) =
        (G (q.1, q.2) - G (p.1, q.2) - L₁ (p.1, q.2) * (q.1 - p.1)) +
        (L₁ (p.1, q.2) - L₁ p) * (q.1 - p.1) +
        (G (p.1, q.2) - G (p.1, p.2) - deriv (fun ζ ↦ G (p.1, ζ)) p.2 * (q.2 - p.2)) := by
      dsimp only [L]; simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub,
        Prod.snd_sub]; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hnorm_tot : ‖G q - G p - L (q - p)‖ ≤
        (ε / 4) * ‖q.1 - p.1‖ + (ε / 8) * ‖q.1 - p.1‖ + (ε / 2) * ‖q.2 - p.2‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ h2_term)
      refine (norm_add_le _ _).trans (add_le_add hmv ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hL₁_pq (norm_nonneg _)
    have hq1_le : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
    have hq2_le : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
    by_cases hqp : q = p
    · subst hqp; simp [hε]
    · have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
      rw [inv_mul_lt_iff₀ hqp_pos]; nlinarith [mul_comm ‖q - p‖ ε]
  have hunif : TendstoUniformlyOn
      (fun N : ℕ ↦ fun p : ℂ × ℂ ↦ ∑ n ∈ Finset.range N, F n p.1 p.2) G atTop
      (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) :=
    tendstoUniformlyOn_tsum_nat hmaj fun n p hp ↦
      hF_le n p.1 (Set.mem_prod.mp hp).1 p.2 (Set.mem_prod.mp hp).2
  have hG_cd_c : ContDiffOn ℂ ∞ G (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) := by
    rw [contDiffOn_infty]
    intro m
    refine tendstoUniformlyOn_contDiffOn_nat (E := ℂ) m hunif
      (fun N ↦ ContDiffOn.sum fun n _ ↦ ?_) (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hlog_on : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun _ hw ↦ (Complex.differentiableAt_log hw).differentiableWithinAt
    have hlog_cd : ContDiffOn ℂ ∞ Complex.log Complex.slitPlane :=
      hlog_on.contDiffOn Complex.isOpen_slitPlane
    have hcoeff_cd : ContDiffOn ℂ ∞ (fun p : ℂ × ℂ ↦ complexRecipGammaCoeffX n p.1)
        (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) := by
      refine ContDiffOn.sum fun k _ ↦ ?_
      have hlog : ContDiffOn ℂ ∞ (fun p : ℂ × ℂ ↦ Complex.log p.1)
          (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) :=
        hlog_cd.comp contDiff_fst.contDiffOn fun p hp ↦
          closedBall_ofReal_subset_slitPlane hx₀
            (Metric.ball_subset_closedBall (Set.mem_prod.mp hp).1)
      exact (contDiffOn_const.mul (hlog.pow k)).div_const _
    have hterm_cd : ContDiffOn ℂ ∞ (fun p : ℂ × ℂ ↦ F n p.1 p.2)
        (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) :=
      (hcoeff_cd.mul ((contDiff_snd.pow (n + 1)).of_le le_top).contDiffOn).div_const _
    exact hterm_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_r : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (G ((p.1 : ℂ), (p.2 : ℂ))).re)
      (Metric.ball x₀ rx ×ˢ Metric.ball z₀ 1) := by
    have hsub : MapsTo (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ)))
        (Metric.ball x₀ rx ×ˢ Metric.ball z₀ 1)
        (Metric.ball (x₀ : ℂ) rx ×ˢ Metric.ball (z₀ : ℂ) 1) := by
      intro p hp
      have hp_mem := Set.mem_prod.mp hp
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
        exact hp_mem.1
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
        exact hp_mem.2
    have hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ)))
        (Metric.ball x₀ rx ×ˢ Metric.ball z₀ 1) :=
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).of_le le_top).contDiffOn
    have hcomp := (hG_cd_c.restrict_scalars ℝ).comp hφ hsub
    exact (Complex.reCLM.contDiff.of_le le_top).comp_contDiffOn hcomp
  have hnhds : Metric.ball x₀ rx ×ˢ Metric.ball z₀ 1 ∈ 𝓝 (x₀, z₀) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hrx, Metric.mem_ball_self zero_lt_one⟩
  have hev : (fun p : ℝ × ℝ ↦ (G ((p.1 : ℂ), (p.2 : ℂ))).re) =ᶠ[𝓝 (x₀, z₀)]
      fun p : ℝ × ℝ ↦ incompleteNu p.1 p.2 := by
    filter_upwards [hnhds] with p hp
    have hp_mem := Set.mem_prod.mp hp
    have hp1_pos : 0 < p.1 := by
      have h1 : |p.1 - x₀| < rx := by simpa [Metric.mem_ball, dist_eq_norm] using hp_mem.1
      rw [abs_lt] at h1; dsimp [rx] at h1; linarith
    dsimp only [G, F]
    have hterm (n : ℕ) :
        complexRecipGammaCoeffX n (p.1 : ℂ) * (p.2 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) =
          ((recipGammaCoeffX n p.1 * p.2 ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [complexRecipGammaCoeffX_ofReal n hp1_pos]; push_cast; rfl
    simp_rw [hterm]
    rw [Complex.re_tsum (Complex.summable_ofReal.mpr (hasSum_incompleteNu hp1_pos p.2).summable),
      ← (hasSum_incompleteNu hp1_pos p.2).tsum_eq]
    exact tsum_congr fun _ ↦ Complex.ofReal_re _
  exact ((hcd_r.contDiffAt hnhds).congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- Differentiability of `u ↦ E(u, v)` at `u > 0` for `v > 0`. -/
theorem differentiableAt_incompleteNu_left {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    DifferentiableAt ℝ (fun w : ℝ ↦ incompleteNu w v) u :=
  ((contDiffOn_incompleteNu.contDiffAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      ⟨Set.mem_Ioi.mpr hu, Set.mem_Ioi.mpr hv⟩)).differentiableAt (by simp)).comp u
    (differentiableAt_id.prodMk (differentiableAt_const v))

private lemma continuous_rpow_div_Gamma {x : ℝ} (hx : 0 < x) :
    Continuous fun v : ℝ ↦ x ^ v / Real.Gamma (v + 1) := by
  have heq : (fun v : ℝ ↦ x ^ v / Real.Gamma (v + 1)) =
      fun v : ℝ ↦ x ^ v * (Real.Gamma (v + 1))⁻¹ := by ext v; rw [div_eq_mul_inv]
  rw [heq]
  exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.ne').mul
    contDiff_inv_Gamma_add_one.continuous

private lemma hasDerivAt_incompleteNu_right {x : ℝ} (hx : 0 < x) (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ incompleteNu x u) (x ^ z / Real.Gamma (z + 1)) z := by
  have hcont := continuous_rpow_div_Gamma hx
  simpa [incompleteNu_def] using intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 z) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Partial `z`-derivative series of `E(x, z)` for `k ≥ 1` (Proposition `\label{2812a}`(g)). -/
theorem iteratedDeriv_incompleteNu_right {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    HasSum (fun n : ℕ ↦
        (ascPochhammer ℝ (k - 1)).eval ((n : ℝ) + 1) * recipGammaCoeffX (n + k - 1) x * z ^ n)
      (iteratedDeriv k (fun u : ℝ ↦ incompleteNu x u) z) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hderiv_fn : deriv (fun u : ℝ ↦ incompleteNu x u) =
      fun u : ℝ ↦ x ^ u / Real.Gamma (u + 1) :=
    funext fun u ↦ (hasDerivAt_incompleteNu_right hx u).deriv
  have hiter : iteratedDeriv k (fun u : ℝ ↦ incompleteNu x u) z =
      iteratedDeriv (k - 1) (fun u : ℝ ↦ x ^ u / Real.Gamma (u + 1)) z := by
    conv_lhs => rw [hk_eq, iteratedDeriv_succ', hderiv_fn]
  rw [hiter]; refine (hasSum_iteratedDeriv_rpow_div_Gamma hx (k - 1) z).congr_fun fun n ↦ ?_
  rw [show n + (k - 1) = n + k - 1 by omega]

/-- Derivative of `c_0(x)` vanishes identically (Proposition `\label{2812a}`(h), first part). -/
@[simp, grind =]
theorem deriv_recipGammaCoeffX_zero (x : ℝ) : deriv (recipGammaCoeffX 0) x = 0 := by
  have heq : recipGammaCoeffX 0 = fun _ : ℝ ↦ (1 : ℝ) := by ext u; simp [recipGammaCoeffX_def]
  rw [heq, deriv_const]

/-- Derivative recurrence `c'_{n+1}(x) = c_n(x) / x` for `x > 0`
(Proposition `\label{2812a}`(h), second part). -/
theorem deriv_recipGammaCoeffX_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (recipGammaCoeffX (n + 1)) x = recipGammaCoeffX n x / x := by
  have hd : HasDerivAt (recipGammaCoeffX (n + 1))
      (∑ k ∈ Finset.range (n + 2),
        recipGammaCoeff (n + 1 - k) * ((k : ℝ) * (Real.log x) ^ (k - 1) * x⁻¹) /
          (k.factorial : ℝ)) x := by
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.range (n + 2)) ↦
      (((hasDerivAt_pow k (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).const_mul
        (recipGammaCoeff (n + 1 - k))).div_const (k.factorial : ℝ)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [recipGammaCoeffX_def]
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hd.deriv, Finset.sum_range_succ', recipGammaCoeffX_def, Finset.sum_div]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
  refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
  rw [Nat.add_sub_add_right, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk1, hfac, hx.ne']

/-- Specialization `c_n(1) = c_n` (Proposition `\label{2812a}`(h), third part). -/
@[simp, grind =]
theorem recipGammaCoeffX_one (n : ℕ) : recipGammaCoeffX n 1 = recipGammaCoeff n := by
  rw [recipGammaCoeffX_def, Real.log_one,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
  simp

private lemma hasSum_iteratedEulerOp_incompleteNu_aux (k : ℕ) {x : ℝ} (hx : 0 < x) (z : ℝ) :
    HasSum (fun n : ℕ ↦ recipGammaCoeffX n x * z ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ))
      (Nat.iterate (fun f : ℝ → ℝ ↦ fun u : ℝ ↦ u * deriv f u) k
        (fun u : ℝ ↦ incompleteNu u z) x) := by
  induction k generalizing x with
  | zero =>
    simpa [Nat.add_zero] using hasSum_incompleteNu hx z
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let rx : ℝ := x / 2
    have hrx : 0 < rx := half_pos hx
    obtain ⟨M, hM_nn, hM⟩ := exists_bound_log_closedBall hx
    let coeff : ℕ → ℝ := fun n ↦ z ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ)
    let R : ℝ := ‖(z : ℂ)‖ + 1
    have hR : 0 < R := by positivity
    have hcoeff_le (n : ℕ) : |coeff n| ≤ R ^ (n + k + 1) := by
      dsimp only [coeff]
      rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ))]
      have hzR : |z| ≤ R := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]; dsimp [R]; linarith
      have h1 : (1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k + 1)
      exact (div_le_self (by positivity) h1).trans (pow_le_pow_left₀ (abs_nonneg _) hzR _)
    have hmaj : Summable fun n : ℕ ↦ absRecipGammaCoeffX n M * R ^ (n + k + 1) :=
      ((summable_absRecipGammaCoeffX_mul_pow hM_nn R).mul_right (R ^ (k + 1))).congr fun n ↦ by
        rw [abs_of_pos hR, mul_assoc, ← pow_add, ← add_assoc]
    let F : ℕ → ℂ → ℂ := fun n w ↦ complexRecipGammaCoeffX n w * (coeff n : ℂ)
    have hF_diff (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball (x : ℂ) rx) := fun w hw ↦ by
      dsimp only [F]
      exact ((differentiableAt_complexRecipGammaCoeffX n
        (closedBall_ofReal_subset_slitPlane hx
          (Metric.ball_subset_closedBall hw))).mul_const _).differentiableWithinAt
    have hF_le (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (x : ℂ) rx) :
        ‖F n w‖ ≤ absRecipGammaCoeffX n M * R ^ (n + k + 1) := by
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (norm_complexRecipGammaCoeffX_le n (hM w (Metric.ball_subset_closedBall hw)))
        (hcoeff_le n) (abs_nonneg _) (absRecipGammaCoeffX_nonneg n hM_nn)
    have hx_ball : (x : ℂ) ∈ Metric.ball (x : ℂ) rx := Metric.mem_ball_self hrx
    have hd_tsum :=
      Complex.hasSum_deriv_of_summable_norm hmaj hF_diff Metric.isOpen_ball hF_le hx_ball
    have hdiff_c : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' n : ℕ, F n w) (x : ℂ) :=
      (Complex.differentiableOn_tsum_of_summable_norm hmaj hF_diff Metric.isOpen_ball
        hF_le).differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)
    have hd_c : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, F n w)
        (∑' n : ℕ, deriv (F n) (x : ℂ)) (x : ℂ) := hd_tsum.tsum_eq ▸ hdiff_c.hasDerivAt
    have hd_r : HasDerivAt (fun u : ℝ ↦ (∑' n : ℕ, F n (u : ℂ)).re)
        (∑' n : ℕ, deriv (F n) (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c.comp_ofReal
    have hev : (fun u : ℝ ↦ (∑' n : ℕ, F n (u : ℂ)).re) =ᶠ[𝓝 x]
        (Nat.iterate (fun f : ℝ → ℝ ↦ fun u : ℝ ↦ u * deriv f u) k
          (fun u : ℝ ↦ incompleteNu u z)) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      dsimp only [F]
      have hcast (n : ℕ) : complexRecipGammaCoeffX n (u : ℂ) * (coeff n : ℂ) =
          ((recipGammaCoeffX n u * coeff n : ℝ) : ℂ) := by
        rw [complexRecipGammaCoeffX_ofReal n hu]; push_cast; rfl
      simp_rw [hcast]
      dsimp only [coeff]
      simp_rw [← mul_div_assoc]
      rw [Complex.re_tsum (Complex.summable_ofReal.mpr (ih hu).summable), ← (ih hu).tsum_eq]
      exact tsum_congr fun _ ↦ Complex.ofReal_re _
    have hd_iter := hd_r.congr_of_eventuallyEq hev.symm
    rw [hd_iter.deriv]
    have hsum_d : Summable fun n : ℕ ↦ deriv (F n) (x : ℂ) := hd_tsum.summable
    have hsum_re : Summable fun n : ℕ ↦ (deriv (F n) (x : ℂ)).re := Complex.reCLM.summable hsum_d
    rw [Complex.re_tsum hsum_d]
    have hterm_d (n : ℕ) : (deriv (F n) (x : ℂ)).re = deriv (recipGammaCoeffX n) x * coeff n := by
      have hc := differentiableAt_complexRecipGammaCoeffX n
        (closedBall_ofReal_subset_slitPlane hx (Metric.mem_closedBall_self hrx.le))
      have hd1 : HasDerivAt (F n)
          (deriv (complexRecipGammaCoeffX n) (x : ℂ) * (coeff n : ℂ)) (x : ℂ) :=
        hc.hasDerivAt.mul_const _
      have hd_r1 : HasDerivAt (fun u : ℝ ↦ (complexRecipGammaCoeffX n (u : ℂ)).re)
          (deriv (complexRecipGammaCoeffX n) (x : ℂ)).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc.hasDerivAt.comp_ofReal
      have hev_c : (fun u : ℝ ↦ (complexRecipGammaCoeffX n (u : ℂ)).re) =ᶠ[𝓝 x]
          recipGammaCoeffX n := by
        filter_upwards [Ioi_mem_nhds hx] with u hu
        rw [complexRecipGammaCoeffX_ofReal n hu, Complex.ofReal_re]
      have hderiv_eq : (deriv (complexRecipGammaCoeffX n) (x : ℂ)).re =
          deriv (recipGammaCoeffX n) x :=
        (hd_r1.congr_of_eventuallyEq hev_c.symm).deriv.symm
      rw [hd1.deriv]
      have hre_mul : (deriv (complexRecipGammaCoeffX n) (x : ℂ) * (coeff n : ℂ)).re =
          (deriv (complexRecipGammaCoeffX n) (x : ℂ)).re * coeff n := by simp [Complex.mul_re]
      rw [hre_mul, hderiv_eq]
    have hsum_x : Summable fun n : ℕ ↦ x * (deriv (F n) (x : ℂ)).re := hsum_re.mul_left x
    rw [← tsum_mul_left, hsum_x.tsum_eq_zero_add]
    simp only [hterm_d, deriv_recipGammaCoeffX_zero, zero_mul, mul_zero, zero_add]
    have hshift_sum : Summable fun n : ℕ ↦
        x * (deriv (recipGammaCoeffX (n + 1)) x * coeff (n + 1)) := by
      simpa only [hterm_d] using (summable_nat_add_iff 1).mpr hsum_x
    refine hshift_sum.hasSum.congr_fun fun n ↦ ?_
    simp only [deriv_recipGammaCoeffX_succ n hx, coeff]
    have hxn : x ≠ 0 := hx.ne'
    rw [show n + (k + 1) + 1 = n + 1 + k + 1 by omega]; field_simp [hxn]

/-- Iterated Euler differential operator `(x ∂/∂x)^k E(x, z)` series for `k ≥ 1`
(Proposition `\label{2812a}`(i)). -/
theorem iteratedEulerOp_incompleteNu {x : ℝ} (hx : 0 < x) {k : ℕ} (_hk : 1 ≤ k) (z : ℝ) :
    HasSum (fun n : ℕ ↦ recipGammaCoeffX n x * z ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ))
      (Nat.iterate (fun f : ℝ → ℝ ↦ fun u : ℝ ↦ u * deriv f u) k
        (fun u : ℝ ↦ incompleteNu u z) x) :=
  hasSum_iteratedEulerOp_incompleteNu_aux k hx z

/-! ### Log-Convexity Gamma Lower Bound and Repaired Proposition `\label{2812a}`(j) -/

/-- Log-convexity lower bound `e^{-γ t} ≤ Γ(t + 1)` for all `t ≥ 0`. -/
theorem exp_neg_eulerMascheroni_mul_le_Gamma {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-Real.eulerMascheroniConstant * t) ≤ Real.Gamma (t + 1) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hderiv : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (1 + s * t)))
        (-Real.eulerMascheroniConstant * t) 0 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s * t) t 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma u))
          (-Real.eulerMascheroniConstant) (1 + 0 * t) := by
        simpa only [zero_mul, add_zero, Real.Gamma_one, div_one] using
          Real.hasDerivAt_Gamma_one.log (by norm_num : Real.Gamma 1 ≠ 0)
      simpa [Function.comp_def] using hd2.comp (0 : ℝ) hd1
    have hsec : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        slope (fun s : ℝ ↦ Real.log (Real.Gamma (1 + s * t))) 0 s ≤
          Real.log (Real.Gamma (t + 1)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s (hs : 0 < s ∧ s < 1)
      have hconv := Real.convexOn_log_Gamma.2
        (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith : 0 < t + 1))
        (sub_nonneg.mpr hs.2.le) hs.1.le (by ring : (1 - s) + s = 1)
      simp only [Function.comp_apply, smul_eq_mul, Real.Gamma_one, Real.log_one, mul_zero,
        zero_add] at hconv
      rw [show (1 - s) * 1 + s * (t + 1) = 1 + s * t by ring] at hconv
      rw [slope_def_field]
      simp only [zero_mul, add_zero, Real.Gamma_one, Real.log_one, sub_zero]
      exact (div_le_iff₀ hs.1).mpr (by linarith [mul_comm s (Real.log (Real.Gamma (t + 1)))])
    have hlim : Tendsto
        (slope (fun s : ℝ ↦ Real.log (Real.Gamma (1 + s * t))) 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (-Real.eulerMascheroniConstant * t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ (hs : 0 < _) ↦ hs.ne')
    have hlog_le : -Real.eulerMascheroniConstant * t ≤ Real.log (Real.Gamma (t + 1)) :=
      le_of_tendsto hlim hsec
    calc Real.exp (-Real.eulerMascheroniConstant * t)
        ≤ Real.exp (Real.log (Real.Gamma (t + 1))) := Real.exp_le_exp.mpr hlog_le
      _ = Real.Gamma (t + 1) := Real.exp_log (Real.Gamma_pos_of_pos (by linarith))

/-- Repaired Proposition `\label{2812a}`(j), first inequality:
`E(e^{-γ}, z) ≤ z` for all `z ≥ 0`. -/
theorem incompleteNu_exp_neg_eulerMascheroni_le {z : ℝ} (hz : 0 ≤ z) :
    incompleteNu (Real.exp (-Real.eulerMascheroniConstant)) z ≤ z := by
  rw [incompleteNu_def]
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) z,
      (Real.exp (-Real.eulerMascheroniConstant)) ^ t / Real.Gamma (t + 1) ≤ (1 : ℝ) := by
    intro t ht; rw [← Real.exp_mul]
    exact (div_le_one (Real.Gamma_pos_of_pos (by linarith [ht.1]))).mpr
      (exp_neg_eulerMascheroni_mul_le_Gamma ht.1)
  calc ∫ t in (0 : ℝ)..z, (Real.exp (-Real.eulerMascheroniConstant)) ^ t / Real.Gamma (t + 1)
      ≤ ∫ _t in (0 : ℝ)..z, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hz
          ((continuous_rpow_div_Gamma (Real.exp_pos _)).intervalIntegrable 0 z)
          intervalIntegrable_const hle
    _ = z := by simp

/-- Repaired Proposition `\label{2812a}`(j), second inequality:
`E(x, z) ≤ (x^z e^{γ z} - 1) / (log x + γ)` for `0 < x`, `x ≠ e^{-γ}`, and `z ≥ 0`. -/
theorem incompleteNu_le_exp_eulerMascheroni {x z : ℝ} (hx : 0 < x)
    (hx_ne : x ≠ Real.exp (-Real.eulerMascheroniConstant)) (hz : 0 ≤ z) :
    incompleteNu x z ≤
      (x ^ z * Real.exp (Real.eulerMascheroniConstant * z) - 1) /
        (Real.log x + Real.eulerMascheroniConstant) := by
  rw [incompleteNu_def]
  let a : ℝ := Real.log x + Real.eulerMascheroniConstant
  have ha_ne : a ≠ 0 := by
    intro ha0; apply hx_ne
    have hlog : Real.log x = -Real.eulerMascheroniConstant := by dsimp [a] at ha0; linarith
    rw [← Real.exp_log hx, hlog]
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) z, x ^ t / Real.Gamma (t + 1) ≤ Real.exp (a * t) := by
    intro t ht
    calc x ^ t / Real.Gamma (t + 1)
        ≤ x ^ t / Real.exp (-Real.eulerMascheroniConstant * t) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le t) (Real.exp_pos _)
            (exp_neg_eulerMascheroni_mul_le_Gamma ht.1)
      _ = Real.exp (Real.log x * t) * Real.exp (Real.eulerMascheroniConstant * t) := by
          rw [Real.rpow_def_of_pos hx, div_eq_mul_inv, ← Real.exp_neg,
            show -(-Real.eulerMascheroniConstant * t) = Real.eulerMascheroniConstant * t by ring]
      _ = Real.exp (a * t) := by rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  have hint_exp : ∫ t in (0 : ℝ)..z, Real.exp (a * t) = (Real.exp (a * z) - 1) / a := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun u : ℝ ↦ Real.exp (a * u) / a) (Real.exp (a * t)) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul a).exp.div_const a).congr_deriv
        (by simp [mul_div_cancel_right₀ _ ha_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 z)]
    simp [sub_div]
  have hval : (Real.exp (a * z) - 1) / a =
      (x ^ z * Real.exp (Real.eulerMascheroniConstant * z) - 1) /
        (Real.log x + Real.eulerMascheroniConstant) := by
    have hexp : Real.exp (a * z) = x ^ z * Real.exp (Real.eulerMascheroniConstant * z) := by
      rw [Real.rpow_def_of_pos hx, ← Real.exp_add]; congr 1; dsimp [a]; ring
    rw [hexp]
  calc ∫ t in (0 : ℝ)..z, x ^ t / Real.Gamma (t + 1)
      ≤ ∫ t in (0 : ℝ)..z, Real.exp (a * t) :=
        intervalIntegral.integral_mono_on hz
          ((continuous_rpow_div_Gamma hx).intervalIntegrable 0 z)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 z)
          hle
    _ = (x ^ z * Real.exp (Real.eulerMascheroniConstant * z) - 1) /
          (Real.log x + Real.eulerMascheroniConstant) := hint_exp.trans hval

/-- Counterexample to the unadjusted Proposition `\label{2812a}`(j) inequality
`E(e^γ, z) ≤ z` at `z = 1`. -/
theorem prop_2812a_j_counterexample :
    (1 : ℝ) < incompleteNu (Real.exp Real.eulerMascheroniConstant) 1 := by
  rw [incompleteNu_def]
  have hγ : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hG_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Real.Gamma (t + 1) ≤ 1 := by
    have hconv := Real.convexOn_Gamma.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
    have hG2 : Real.Gamma 2 = 1 := by simp
    simp only [smul_eq_mul, show (1 - t) * 1 + t * 2 = t + 1 by ring, Real.Gamma_one, hG2] at hconv
    linarith
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) ≤ (Real.exp Real.eulerMascheroniConstant) ^ t / Real.Gamma (t + 1) := by
    intro t ht; rw [← Real.exp_mul, one_le_div (Real.Gamma_pos_of_pos (by linarith [ht.1]))]
    exact (hG_le t ht).trans (Real.one_le_exp (mul_nonneg hγ.le ht.1))
  have hlt : ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) < (Real.exp Real.eulerMascheroniConstant) ^ c / Real.Gamma (c + 1) := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [← Real.exp_mul, one_lt_div (Real.Gamma_pos_of_pos (by norm_num))]
    refine (hG_le (1 / 2) ⟨by norm_num, by norm_num⟩).trans_lt ?_
    rw [Real.one_lt_exp_iff]; positivity
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuousOn_const
    (continuous_rpow_div_Gamma (Real.exp_pos _)).continuousOn
    (fun t ht ↦ hle t (Set.Ioc_subset_Icc_self ht)) hlt
  simpa using hint

end Papers.arxiv_2401_10004

end
