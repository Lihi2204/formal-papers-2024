module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2406_19359.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

noncomputable section

open scoped Nat Real Topology Polynomial Filter
open Polynomial Finset intervalIntegral MeasureTheory

namespace Papers.arxiv_2406_19359

/-! ## Part 1: Integral representations for $s_{0,\nu}(z)$ (Eqs. (53) and (5)) -/

private def cosPowAntideriv (ν : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ * Real.cos (ν * θ) -
    ν * Real.cos θ ^ (2 * k + 1) * Real.sin (ν * θ)
private lemma cosPowAntideriv_zero_right (ν : ℝ) (k : ℕ) : cosPowAntideriv ν k 0 = 0 := by
  simp [cosPowAntideriv]
private lemma cosPowAntideriv_pi_div_two_zero (ν : ℝ) :
    cosPowAntideriv ν 0 (π / 2) = Real.cos (ν * π / 2) := by simp [cosPowAntideriv, mul_div_assoc']
private lemma cosPowAntideriv_pi_div_two_succ (ν : ℝ) (k : ℕ) :
    cosPowAntideriv ν (k + 1) (π / 2) = 0 := by
  simp [cosPowAntideriv, Real.cos_pi_div_two, zero_pow (by omega : 2 * (k + 1) ≠ 0),
    zero_pow (by omega : 2 * (k + 1) + 1 ≠ 0)]
private lemma hasDerivAt_cos_pow (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun x => Real.cos x ^ m) (-(m : ℝ) * Real.cos θ ^ (m - 1) * Real.sin θ) θ :=
  ((Real.hasDerivAt_cos θ).pow m).congr_deriv (by ring)
private lemma hasDerivAt_cos_mul (ν θ : ℝ) :
    HasDerivAt (fun x => Real.cos (ν * x)) (-ν * Real.sin (ν * θ)) θ :=
  ((Real.hasDerivAt_cos (ν * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul ν)).congr_deriv (by ring)
private lemma hasDerivAt_sin_mul (ν θ : ℝ) :
    HasDerivAt (fun x => Real.sin (ν * x)) (ν * Real.cos (ν * θ)) θ :=
  ((Real.hasDerivAt_sin (ν * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul ν)).congr_deriv (by ring)
private lemma hasDerivAt_cosPowAntideriv_zero (ν θ : ℝ) :
    HasDerivAt (cosPowAntideriv ν 0) ((1 - ν ^ 2) * Real.cos θ * Real.cos (ν * θ)) θ := by
  rw [show cosPowAntideriv ν 0 =
    fun x => Real.sin x * Real.cos (ν * x) - ν * Real.cos x * Real.sin (ν * x) by
    ext x; simp [cosPowAntideriv]]
  exact (((Real.hasDerivAt_sin θ).mul (hasDerivAt_cos_mul ν θ)).sub
    (((Real.hasDerivAt_cos θ).const_mul ν).mul (hasDerivAt_sin_mul ν θ))).congr_deriv (by ring)
private lemma hasDerivAt_cosPowAntideriv_succ (ν : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (cosPowAntideriv ν (k + 1))
      ((((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2) * Real.cos θ ^ (2 * (k + 1) + 1) -
        2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.cos θ ^ (2 * k + 1)) *
        Real.cos (ν * θ)) θ := by
  set m := k + 1
  have hd1 := hasDerivAt_cos_pow (2 * m) θ; rw [show 2 * m - 1 = 2 * k + 1 by omega] at hd1
  have hd2 := hasDerivAt_cos_pow (2 * m + 1) θ; rw [show 2 * m + 1 - 1 = 2 * m by omega] at hd2
  refine ((((hd1.const_mul (2 * (m : ℝ) + 1)).mul (Real.hasDerivAt_sin θ)).mul
    (hasDerivAt_cos_mul ν θ)).sub ((hd2.const_mul ν).mul (hasDerivAt_sin_mul ν θ))).congr_deriv ?_
  have hc1 : Real.cos θ ^ (2 * m) = Real.cos θ ^ (2 * k + 1) * Real.cos θ := by
    rw [← pow_succ, show 2 * k + 1 + 1 = 2 * m by omega]
  have hc2 : Real.cos θ ^ (2 * m + 1) = Real.cos θ ^ (2 * k + 1) * Real.cos θ ^ 2 := by
    rw [← pow_add, show 2 * k + 1 + 2 = 2 * m + 1 by omega]
  dsimp only [Pi.mul_apply]; push_cast; rw [hc1, hc2]
  linear_combination -2 * (m : ℝ) * (2 * (m : ℝ) + 1) * Real.cos θ ^ (2 * k + 1) *
    Real.cos (ν * θ) * Real.sin_sq_add_cos_sq θ
private lemma integral_cos_pow_zero_mul_cos (ν : ℝ) :
    (1 - ν ^ 2) * (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ * Real.cos (ν * θ)) =
      Real.cos (ν * π / 2) := by
  have hcont : Continuous fun θ : ℝ => (1 - ν ^ 2) * Real.cos θ * Real.cos (ν * θ) := by continuity
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π / 2)
    (f := cosPowAntideriv ν 0) (f' := fun θ => (1 - ν ^ 2) * Real.cos θ * Real.cos (ν * θ))
    (fun θ _ => hasDerivAt_cosPowAntideriv_zero ν θ) (hcont.intervalIntegrable 0 (π / 2))
  rw [cosPowAntideriv_pi_div_two_zero, cosPowAntideriv_zero_right, sub_zero] at hint
  simp_rw [mul_assoc (1 - ν ^ 2), intervalIntegral.integral_const_mul (1 - ν ^ 2)] at hint
  exact hint
private lemma integral_cos_pow_succ_mul_cos (ν : ℝ) (k : ℕ) :
    ((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2) *
        (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * (k + 1) + 1) * Real.cos (ν * θ)) =
      2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
        (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 1) * Real.cos (ν * θ)) := by
  set c1 := (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2
  set c2 := 2 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1)
  have hcont1 : Continuous fun θ : ℝ => Real.cos θ ^ (2 * (k + 1) + 1) * Real.cos (ν * θ) := by
    continuity
  have hcont2 : Continuous fun θ : ℝ => Real.cos θ ^ (2 * k + 1) * Real.cos (ν * θ) := by continuity
  have hcont : Continuous fun θ : ℝ =>
      (c1 * Real.cos θ ^ (2 * (k + 1) + 1) - c2 * Real.cos θ ^ (2 * k + 1)) * Real.cos (ν * θ) := by
    continuity
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π / 2)
    (f := cosPowAntideriv ν (k + 1)) (f' := fun θ =>
      (c1 * Real.cos θ ^ (2 * (k + 1) + 1) - c2 * Real.cos θ ^ (2 * k + 1)) * Real.cos (ν * θ))
    (fun θ _ => hasDerivAt_cosPowAntideriv_succ ν k θ) (hcont.intervalIntegrable 0 (π / 2))
  rw [cosPowAntideriv_pi_div_two_succ, cosPowAntideriv_zero_right, sub_self] at hint
  have hfun : (fun θ : ℝ =>
      (c1 * Real.cos θ ^ (2 * (k + 1) + 1) - c2 * Real.cos θ ^ (2 * k + 1)) * Real.cos (ν * θ)) =
    fun θ : ℝ => c1 * (Real.cos θ ^ (2 * (k + 1) + 1) * Real.cos (ν * θ)) -
      c2 * (Real.cos θ ^ (2 * k + 1) * Real.cos (ν * θ)) := by ext θ; ring
  rw [hfun, intervalIntegral.integral_sub ((hcont1.const_mul c1).intervalIntegrable 0 (π / 2))
    ((hcont2.const_mul c2).intervalIntegrable 0 (π / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  linarith
private lemma cos_pi_div_two_ne_zero_imp (ν : ℝ) (hν : Real.cos (ν * π / 2) ≠ 0) (j : ℕ) :
    ((0 : ℝ) + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := by
  intro heq; apply hν
  rcases mul_eq_zero.mp (show (ν - (2 * (j : ℝ) + 1)) * (ν + (2 * (j : ℝ) + 1)) = 0 by linarith)
    with h1 | h2
  · rw [show ν = 2 * (j : ℝ) + 1 by linarith,
      show (2 * (j : ℝ) + 1) * π / 2 = π / 2 + (j : ℝ) * π by ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  · rw [show ν = -(2 * (j : ℝ) + 1) by linarith,
      show -(2 * (j : ℝ) + 1) * π / 2 = -((2 * (j : ℝ) + 1) * π / 2) by ring, Real.cos_neg,
      show (2 * (j : ℝ) + 1) * π / 2 = π / 2 + (j : ℝ) * π by ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
private lemma integral_cos_pow_eq_lommelDenomProd (ν : ℝ) (k : ℕ) :
    lommelDenomProd 0 ν k *
        (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 1) * Real.cos (ν * θ)) =
      ((2 * k + 1).factorial : ℝ) * Real.cos (ν * π / 2) := by
  induction k with
  | zero =>
    simp only [lommelDenomProd_zero, zero_add, one_pow, mul_zero, pow_one, Nat.factorial_one,
      Nat.cast_one, one_mul]; exact integral_cos_pow_zero_mul_cos ν
  | succ k ih =>
    rw [lommelDenomProd_succ, lommelDenomFactor_def, zero_add, mul_assoc,
      integral_cos_pow_succ_mul_cos ν k, ← mul_assoc, mul_comm (lommelDenomProd 0 ν k),
      mul_assoc, ih, show (2 * (k + 1) + 1).factorial =
        (2 * (k + 1) + 1) * (2 * (k + 1)) * (2 * k + 1).factorial by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; ring]; push_cast; ring
private lemma integral_sin_taylor_term_mul_cos {ν : ℝ} (hν : Real.cos (ν * π / 2) ≠ 0)
    (z : ℝ) (k : ℕ) :
    (∫ θ in (0 : ℝ)..(π / 2),
        ((-1 : ℝ) ^ k * (z * Real.cos θ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          Real.cos (ν * θ)) = Real.cos (ν * π / 2) * z * lommelSeriesTerm 0 ν z k := by
  have hfun : (fun θ : ℝ =>
        ((-1 : ℝ) ^ k * (z * Real.cos θ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          Real.cos (ν * θ)) =
      fun θ : ℝ => ((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        (Real.cos θ ^ (2 * k + 1) * Real.cos (ν * θ)) := by ext θ; rw [mul_pow]; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hd : lommelDenomProd 0 ν k ≠ 0 := lommelDenomProd_ne_zero (cos_pi_div_two_ne_zero_imp ν hν) k
  have hf : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hint : (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 1) * Real.cos (ν * θ)) =
      ((2 * k + 1).factorial : ℝ) * Real.cos (ν * π / 2) / lommelDenomProd 0 ν k := by
    rw [eq_div_iff hd, mul_comm]; exact integral_cos_pow_eq_lommelDenomProd ν k
  rw [hint, lommelSeriesTerm_def, pow_succ]; field_simp [hd, hf]

/-- **Section 5, Eq. (53)**: Trigonometric integral representation for
$s_{0,\nu}(z)$ on $[0, \pi/2]$. -/
theorem lommelS_zero_eq_integral_cos {ν z : ℝ} (hν : Real.cos (ν * π / 2) ≠ 0) (hz : 0 < z) :
    lommelS 0 ν z = (1 / Real.cos (ν * π / 2)) *
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos (ν * θ) := by
  let F : ℕ → ℝ → ℝ := fun k θ =>
    ((-1 : ℝ) ^ k * (z * Real.cos θ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * Real.cos (ν * θ)
  let bound : ℕ → ℝ := fun k => |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  have hsum_bound : Summable bound := by simpa [bound] using (Real.hasSum_sinh |z|).summable
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Set.uIoc 0 (π / 2))) :=
    fun _ => Continuous.aestronglyMeasurable (by continuity)
  have hF_bound : ∀ k, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (π / 2) → ‖F k θ‖ ≤ bound k := by
    intro k; refine Filter.Eventually.of_forall fun θ _ => ?_
    dsimp only [F, bound]
    have hfact_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hfact_pos, abs_pow, abs_mul]
    have hpow : (|z| * |Real.cos θ|) ^ (2 * k + 1) ≤ |z| ^ (2 * k + 1) := by
      rw [mul_pow]; exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
    calc (|z| * |Real.cos θ|) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * |Real.cos (ν * θ)|
        ≤ (|z| * |Real.cos θ|) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ν * θ)) (by positivity)
      _ ≤ |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
          rw [mul_one]; exact div_le_div_of_nonneg_right hpow hfact_pos.le
  have hF_hasSum : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (π / 2) →
      HasSum (F · θ) (Real.sin (z * Real.cos θ) * Real.cos (ν * θ)) :=
    Filter.Eventually.of_forall fun θ _ =>
      (Real.hasSum_sin (z * Real.cos θ)).mul_right (Real.cos (ν * θ))
  have hint_hasSum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => bound k) hF_meas hF_bound (Filter.Eventually.of_forall fun _ _ => hsum_bound)
    intervalIntegrable_const hF_hasSum
  have hint_eq : (∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos (ν * θ)) =
      Real.cos (ν * π / 2) * lommelS 0 ν z := by
    rw [← hint_hasSum.tsum_eq]; simp_rw [F, integral_sin_taylor_term_mul_cos hν z, tsum_mul_left]
    rw [lommelS_def, zero_add, Real.rpow_one, lommelCore_def]; ring
  rw [hint_eq]; field_simp [hν]

/-- **Section 2, Eq. (5)**: Trigonometric integral representation for
$s_{0,\nu}(z)$ on $[0, \pi]$. -/
theorem lommelS_zero_eq_integral_sin {ν z : ℝ} (hν : 1 + Real.cos (π * ν) ≠ 0) (hz : 0 < z) :
    lommelS 0 ν z = (1 / (1 + Real.cos (π * ν))) *
      ∫ t in (0 : ℝ)..π, Real.sin (z * Real.sin t) * Real.cos (ν * t) := by
  have hcos_sq : 1 + Real.cos (π * ν) = 2 * Real.cos (ν * π / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (ν * π / 2); rw [show 2 * (ν * π / 2) = π * ν by ring] at h2
    linarith
  have hcos_ne : Real.cos (ν * π / 2) ≠ 0 := fun h0 => hν (by rw [hcos_sq, h0]; ring)
  let g : ℝ → ℝ := fun t => Real.sin (z * Real.sin t) * Real.cos (ν * t)
  have hg_cont : Continuous g := by continuity
  have hsplit : (∫ t in (0 : ℝ)..π, g t) =
      (∫ t in (0 : ℝ)..(π / 2), g t) + (∫ t in (π / 2)..π, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (π / 2)) (hg_cont.intervalIntegrable (π / 2) π)).symm
  have hsub1 : (∫ t in (0 : ℝ)..(π / 2), g t) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos (ν * (π / 2 - θ)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left g (π / 2) (a := (0 : ℝ)) (b := π / 2)
    rw [sub_self, sub_zero] at hcomp; rw [← hcomp]
    refine integral_congr fun θ _ => ?_; dsimp only [g]; rw [Real.sin_pi_div_two_sub]
  have hsub2 : (∫ t in (π / 2)..π, g t) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos (ν * (π / 2 + θ)) := by
    have hcomp := intervalIntegral.integral_comp_add_right g (π / 2) (a := (0 : ℝ)) (b := π / 2)
    rw [zero_add, add_halves] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [g]; rw [Real.sin_add_pi_div_two, add_comm θ (π / 2)]
  have hsum_int : (∫ t in (0 : ℝ)..π, g t) = 2 * Real.cos (ν * π / 2) *
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos (ν * θ) := by
    rw [hsplit, hsub1, hsub2, ← intervalIntegral.integral_add
        ((by continuity : Continuous fun θ : ℝ =>
          Real.sin (z * Real.cos θ) * Real.cos (ν * (π / 2 - θ))).intervalIntegrable 0 (π / 2))
        ((by continuity : Continuous fun θ : ℝ =>
          Real.sin (z * Real.cos θ) * Real.cos (ν * (π / 2 + θ))).intervalIntegrable 0 (π / 2)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show ν * (π / 2 - θ) = ν * π / 2 - ν * θ by ring,
      show ν * (π / 2 + θ) = ν * π / 2 + ν * θ by ring, Real.cos_sub, Real.cos_add]; ring
  rw [lommelS_zero_eq_integral_cos hcos_ne hz]
  change (1 / Real.cos (ν * π / 2)) *
      (∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos (ν * θ)) =
    (1 / (1 + Real.cos (π * ν))) * ∫ t in (0 : ℝ)..π, g t
  rw [hsum_int, hcos_sq]; field_simp [hcos_ne]

/-! ## Part 2: Three-term recurrence and integral for $s_{1,\nu}(z)$ (Eqs. (54)–(55)) -/

/-- **Section 5, Eq. (54)**: Three-term recurrence relation connecting
$s_{n+1,\nu}(z)$ to $s_{n,\nu-1}(z)$ and $s_{n,\nu+1}(z)$. -/
theorem two_mul_div_lommelS_succ (n : ℕ) {ν z : ℝ} (hz : 0 < z)
    (hμν : ∀ j : ℕ, ((n : ℝ) + 1 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2)
    (h₀ : ((n : ℝ) + 1 - 1) ^ 2 ≠ ν ^ 2) :
    (2 * ν / z) * lommelS ((n : ℝ) + 1) ν z =
      ((n : ℝ) + ν) * lommelS (n : ℝ) (ν - 1) z - ((n : ℝ) - ν) * lommelS (n : ℝ) (ν + 1) z := by
  have h1 := deriv_lommelS_add_div (μ := (n : ℝ) + 1) hz hμν
    (fun h => h₀ (by rw [show (n : ℝ) + 1 - 1 = -ν by linarith, neg_sq]))
  have h2 := deriv_lommelS_sub_div (μ := (n : ℝ) + 1) hz hμν
    (fun h => h₀ (by rw [show (n : ℝ) + 1 - 1 = ν by linarith]))
  rw [show (n : ℝ) + 1 + ν - 1 = (n : ℝ) + ν by ring,
    show (n : ℝ) + 1 - 1 = (n : ℝ) by ring] at h1
  rw [show (n : ℝ) + 1 - ν - 1 = (n : ℝ) - ν by ring,
    show (n : ℝ) + 1 - 1 = (n : ℝ) by ring] at h2
  linear_combination h1 - h2
private lemma sin_pi_div_two_ne_zero_imp (ν : ℝ) (hν : Real.sin (ν * π / 2) ≠ 0) (j : ℕ) :
    (((0 : ℕ) : ℝ) + 1 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := by
  intro heq; apply hν
  have hsq : (ν - (2 * ((j + 1 : ℕ) : ℝ))) * (ν + (2 * ((j + 1 : ℕ) : ℝ))) = 0 := by
    push_cast at heq ⊢; linarith
  rcases mul_eq_zero.mp hsq with h1 | h2
  · rw [show ν = 2 * ((j + 1 : ℕ) : ℝ) by linarith,
      show 2 * ((j + 1 : ℕ) : ℝ) * π / 2 = ((j + 1 : ℕ) : ℝ) * π by ring, Real.sin_nat_mul_pi]
  · rw [show ν = -(2 * ((j + 1 : ℕ) : ℝ)) by linarith,
      show -(2 * ((j + 1 : ℕ) : ℝ)) * π / 2 = -(((j + 1 : ℕ) : ℝ) * π) by ring,
      Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]

/-- **Section 5, Eq. (55)**: Trigonometric integral representation for $s_{1,\nu}(z)$. -/
theorem lommelS_one_eq_integral {ν z : ℝ} (hν : Real.sin (ν * π / 2) ≠ 0) (hz : 0 < z) :
    lommelS 1 ν z = (z / Real.sin (ν * π / 2)) *
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.sin (ν * θ) * Real.sin θ := by
  have hν0 : ν ≠ 0 := fun h => hν (by simp [h])
  have h0 : (((0 : ℕ) : ℝ) + 1 - 1) ^ 2 ≠ ν ^ 2 := by
    simp only [Nat.cast_zero, zero_add, sub_self, ne_eq]
    exact fun h => hν0 (sq_eq_zero_iff.mp (by linarith))
  have hrec := two_mul_div_lommelS_succ 0 hz (sin_pi_div_two_ne_zero_imp ν hν) h0
  simp only [Nat.cast_zero, zero_add, zero_sub, neg_mul, sub_neg_eq_add] at hrec
  have hcos_sub : Real.cos ((ν - 1) * π / 2) = Real.sin (ν * π / 2) := by
    rw [show (ν - 1) * π / 2 = ν * π / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
  have hcos_add : Real.cos ((ν + 1) * π / 2) = -Real.sin (ν * π / 2) := by
    rw [show (ν + 1) * π / 2 = ν * π / 2 + π / 2 by ring, Real.cos_add_pi_div_two]
  have h1 := lommelS_zero_eq_integral_cos (ν := ν - 1) (by rw [hcos_sub]; exact hν) hz
  have h2 :=
    lommelS_zero_eq_integral_cos (ν := ν + 1) (by rw [hcos_add]; exact neg_ne_zero.mpr hν) hz
  rw [hcos_sub] at h1; rw [hcos_add] at h2; rw [h1, h2] at hrec
  have hint_sub :
      (∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos ((ν - 1) * θ)) -
        (∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos ((ν + 1) * θ)) =
      2 * ∫ θ in (0 : ℝ)..(π / 2),
        Real.sin (z * Real.cos θ) * Real.sin (ν * θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_sub
      ((by continuity : Continuous fun θ : ℝ =>
        Real.sin (z * Real.cos θ) * Real.cos ((ν - 1) * θ)).intervalIntegrable 0 (π / 2))
      ((by continuity : Continuous fun θ : ℝ =>
        Real.sin (z * Real.cos θ) * Real.cos ((ν + 1) * θ)).intervalIntegrable 0 (π / 2)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (ν - 1) * θ = ν * θ - θ by ring, show (ν + 1) * θ = ν * θ + θ by ring,
      Real.cos_sub, Real.cos_add]; ring
  have hne_z : z ≠ 0 := hz.ne'
  set I1 := ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos ((ν - 1) * θ)
  set I2 := ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * Real.cos ((ν + 1) * θ)
  have hcomb : ν * (1 / Real.sin (ν * π / 2) * I1) + ν * (1 / -Real.sin (ν * π / 2) * I2) =
      (ν / Real.sin (ν * π / 2)) * (I1 - I2) := by field_simp [hν]; ring
  rw [hcomb, hint_sub] at hrec
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero two_ne_zero hν0) hne_z)
  rw [hrec]; field_simp [hν, hne_z, hν0]

/-! ## Part 3: Properties of $a_k^n(\nu)$ and $f_n(\nu, \theta)$ (Eqs. (56)–(61)) -/

/-- **Section 5, Eq. (60)**: Evaluation of $a_0^n(\nu)$ (`trigCoeffA n 0 ν`). -/
theorem trigCoeffA_zero (n : ℕ) (ν : ℝ) :
    trigCoeffA n 0 ν = (1 / (2 : ℝ) ^ (n - 1)) *
      ∏ p ∈ Icc 1 (n - 1), (ν - (n : ℝ) + 2 * (p : ℝ) + 1) / (ν - (p : ℝ) + 1) := by
  rw [trigCoeffA_def]; simp
private lemma prod_Icc_one_succ (g : ℕ → ℝ) (m : ℕ) :
    ∏ q ∈ Icc 1 (m + 1), g q = (∏ q ∈ Icc 1 m, g q) * g (m + 1) := by
  rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
    ext x; simp only [mem_Icc, mem_insert]; omega, prod_insert (by simp), mul_comm]
private lemma prod_Icc_one_succ_left (g : ℕ → ℝ) (m : ℕ) :
    ∏ q ∈ Icc 1 (m + 1), g q = g 1 * ∏ q ∈ Icc 1 m, g (q + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_one_succ g (m + 1), ih, prod_Icc_one_succ (fun q => g (q + 1)) m, mul_assoc]
private lemma trigCoeffA_succ_right (n m : ℕ) (ν : ℝ) :
    trigCoeffA n (m + 1) ν = trigCoeffA n m ν *
      ((((n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) + ν - (n : ℝ))) /
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + ν))) := by
  rw [trigCoeffA_def, trigCoeffA_def, prod_Icc_one_succ, ← mul_assoc]

/-- **Section 5, Eq. (59)**: Two-term recurrence in $k$ for $a_k^n(\nu)$. -/
theorem trigCoeffA_recurrence {n k : ℕ} (hk1 : 1 ≤ k) (ν : ℝ) (hν : (k : ℝ) + ν ≠ 0) :
    (k : ℝ) * ((k : ℝ) + ν) * trigCoeffA n k ν +
      ((k : ℝ) - (n : ℝ)) * ((k : ℝ) - (n : ℝ) + ν) * trigCoeffA n (k - 1) ν = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel, trigCoeffA_succ_right]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm1, hν]; ring

/-- Boundary condition $f_n(\nu, 0) = 0$ at $\theta = 0$ (Section 5, L561). -/
theorem trigKernelF_zero_right (n : ℕ) (ν : ℝ) : trigKernelF n ν 0 = 0 := by simp [trigKernelF_def]

private def trigWeightW (n k : ℕ) (ν : ℝ) : ℝ :=
  ∏ q ∈ Icc 1 k, (((n : ℝ) - (q : ℝ)) * ((q : ℝ) + ν - (n : ℝ))) / ((q : ℝ) * ((q : ℝ) + ν))
private lemma trigCoeffA_eq_zero_mul_weight (n k : ℕ) (ν : ℝ) :
    trigCoeffA n k ν = trigCoeffA n 0 ν * trigWeightW n k ν := by
  rw [trigCoeffA_zero, trigCoeffA_def, trigWeightW]
private lemma trigWeightW_zero (n : ℕ) (ν : ℝ) : trigWeightW n 0 ν = 1 := by simp [trigWeightW]
private lemma trigWeightW_succ (n k : ℕ) (ν : ℝ) :
    trigWeightW n (k + 1) ν = trigWeightW n k ν *
      ((((n : ℝ) - ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) + ν - (n : ℝ))) /
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν))) := by
  rw [trigWeightW, prod_Icc_one_succ, ← trigWeightW]
private lemma trigWeightW_self {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) : trigWeightW n n ν = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [trigWeightW_succ, sub_self, zero_mul, zero_div, mul_zero]
private lemma trigCoeffA_self {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) : trigCoeffA n n ν = 0 := by
  rw [trigCoeffA_eq_zero_mul_weight, trigWeightW_self hn, mul_zero]
private lemma trigWeightW_shift_rel (N k : ℕ) {ν : ℝ}
    (hν : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0) (hν' : ∀ q ∈ Icc 1 k, (q : ℝ) + (ν - 1) ≠ 0) :
    ((N : ℝ) - (k : ℝ)) * ((k : ℝ) + ν) * trigWeightW (N + 1) k ν =
      (N : ℝ) * ν * trigWeightW N k (ν - 1) := by
  induction k with
  | zero => simp only [trigWeightW_zero, Nat.cast_zero, sub_zero, zero_add, mul_one]
  | succ k ih =>
    have hν_k : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0 :=
      fun q hq => hν q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
    have hν'_k : ∀ q ∈ Icc 1 k, (q : ℝ) + (ν - 1) ≠ 0 :=
      fun q hq => hν' q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk1_ν : ((k + 1 : ℕ) : ℝ) + ν ≠ 0 := hν (k + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hk1_ν' : ((k + 1 : ℕ) : ℝ) + (ν - 1) ≠ 0 := hν' (k + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hstep :
        ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) + ν) * trigWeightW (N + 1) (k + 1) ν =
          (((N : ℝ) - (k : ℝ)) * ((k : ℝ) + ν) * trigWeightW (N + 1) k ν) *
            ((((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) + (ν - 1) - (N : ℝ))) /
              (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (ν - 1)))) := by
      rw [trigWeightW_succ (N + 1) k ν]
      have hk_ν : (k : ℝ) + ν ≠ 0 := by intro h; apply hk1_ν'; push_cast; linarith
      field_simp [hk1_ne, hk1_ν, hk1_ν', hk_ν]; push_cast; ring
    rw [hstep, ih hν_k hν'_k, trigWeightW_succ N k (ν - 1), mul_assoc]
private lemma sum_trigWeightW_succ {N : ℕ} (hN : 1 ≤ N) {ν : ℝ}
    (hν : ∀ q ∈ Icc 1 N, (q : ℝ) + ν ≠ 0) (hν' : ∀ q ∈ Icc 1 (N - 1), (q : ℝ) + (ν - 1) ≠ 0) :
    ((N : ℝ) + ν) * (∑ k ∈ range (N + 1), trigWeightW (N + 1) k ν) =
      2 * ν * ∑ k ∈ range N, trigWeightW N k (ν - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  let α : ℕ → ℝ := fun k => (k : ℝ) * ((k : ℝ) + ν)
  have hterm : ∀ k ∈ range N, (N : ℝ) * ((N : ℝ) + ν) * trigWeightW (N + 1) k ν +
      (α (k + 1) * trigWeightW (N + 1) (k + 1) ν - α k * trigWeightW (N + 1) k ν) =
      2 * (N : ℝ) * ν * trigWeightW N k (ν - 1) := by
    intro k hk; have hkN : k ≤ N - 1 := by rw [mem_range] at hk; omega
    have hν_k : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0 :=
      fun q hq => hν q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
    have hν'_k : ∀ q ∈ Icc 1 k, (q : ℝ) + (ν - 1) ≠ 0 :=
      fun q hq => hν' q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 hkN⟩)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk1_ν : ((k + 1 : ℕ) : ℝ) + ν ≠ 0 := hν (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep : α (k + 1) * trigWeightW (N + 1) (k + 1) ν =
        (((N : ℝ) - (k : ℝ)) * ((k : ℝ) + ν - (N : ℝ))) * trigWeightW (N + 1) k ν := by
      dsimp only [α]; rw [trigWeightW_succ]; field_simp [hk1_ne, hk1_ν]; push_cast; ring
    rw [hstep]; dsimp only [α]; linear_combination 2 * trigWeightW_shift_rel N k hν_k hν'_k
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib, ← mul_sum, sum_range_sub (fun k => α k * trigWeightW (N + 1) k ν),
    ← mul_sum] at hsum
  have hlhs : (N : ℝ) * ((N : ℝ) + ν) * (∑ k ∈ range N, trigWeightW (N + 1) k ν) +
      (α N * trigWeightW (N + 1) N ν - α 0 * trigWeightW (N + 1) 0 ν) =
      (N : ℝ) * ((N : ℝ) + ν) * ∑ k ∈ range (N + 1), trigWeightW (N + 1) k ν := by
    rw [sum_range_succ (fun k => trigWeightW (N + 1) k ν) N]; dsimp only [α]
    simp only [Nat.cast_zero, zero_mul, sub_zero]; ring
  exact mul_left_cancel₀ hN_ne (by linarith)
private lemma prod_num_trigCoeffA_zero_succ {N : ℕ} (hN : 1 ≤ N) (ν : ℝ) :
    (∏ p ∈ Icc 1 N, (ν - ((N + 1 : ℕ) : ℝ) + 2 * (p : ℝ) + 1)) =
      ((N : ℝ) + ν) * ∏ p ∈ Icc 1 (N - 1), (ν - 1 - (N : ℝ) + 2 * (p : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, prod_Icc_one_succ, mul_comm]
  congr 1
  · push_cast; ring
  · refine prod_congr rfl fun p _ => by push_cast; ring
private lemma prod_den_trigCoeffA_zero_succ {N : ℕ} (hN : 1 ≤ N) (ν : ℝ) :
    (2 : ℝ) ^ N * (∏ p ∈ Icc 1 N, (ν - (p : ℝ) + 1)) =
      2 * ν * ((2 : ℝ) ^ (N - 1) * ∏ p ∈ Icc 1 (N - 1), (ν - 1 - (p : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, prod_Icc_one_succ_left, pow_succ']
  simp only [Nat.cast_one, sub_add_cancel]
  rw [prod_congr rfl (fun q _ => show ν - ((q + 1 : ℕ) : ℝ) + 1 = ν - 1 - (q : ℝ) + 1 by
    push_cast; ring)]; ring
private lemma prod_num_mul_sum_trigWeightW {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hνp : ∀ p ∈ Icc 1 (n - 1), ν - (p : ℝ) + 1 ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    (∏ p ∈ Icc 1 (n - 1), (ν - (n : ℝ) + 2 * (p : ℝ) + 1)) *
        (∑ k ∈ range n, trigWeightW n k ν) =
      (2 : ℝ) ^ (n - 1) * ∏ p ∈ Icc 1 (n - 1), (ν - (p : ℝ) + 1) := by
  induction n generalizing ν with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hn with h1 | hN
    · obtain rfl : N = 0 := by omega
      simp [trigWeightW_zero]
    · have hN1 : 1 ≤ N := Nat.lt_succ_iff.mp hN
      rw [Nat.add_sub_cancel] at hνp hνq ⊢
      have hνp' : ∀ p ∈ Icc 1 (N - 1), (ν - 1) - (p : ℝ) + 1 ≠ 0 := fun p hp h => by
        have := (mem_Icc.mp hp).2
        exact hνp (p + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (by push_cast; linarith)
      have hνq' : ∀ q ∈ Icc 1 (N - 1), (q : ℝ) + (ν - 1) ≠ 0 := by
        intro q hq
        have hq1_le : 1 ≤ q := (mem_Icc.mp hq).1
        have hq2_le : q ≤ N - 1 := (mem_Icc.mp hq).2
        rcases eq_or_lt_of_le hq1_le with rfl | hq2
        · intro h; exact hνp 1 (mem_Icc.mpr ⟨le_rfl, hN1⟩) (by push_cast at h ⊢; linarith)
        · intro h; exact hνq (q - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
            (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
      have hsplit : (∏ p ∈ Icc 1 N, (ν - ((N + 1 : ℕ) : ℝ) + 2 * (p : ℝ) + 1)) *
            (∑ k ∈ range (N + 1), trigWeightW (N + 1) k ν) =
          (∏ p ∈ Icc 1 (N - 1), (ν - 1 - (N : ℝ) + 2 * (p : ℝ) + 1)) *
            (((N : ℝ) + ν) * ∑ k ∈ range (N + 1), trigWeightW (N + 1) k ν) := by
        rw [prod_num_trigCoeffA_zero_succ hN1 ν]; ring
      rw [hsplit, sum_trigWeightW_succ hN1 hνq hνq', ← mul_assoc, mul_comm _ (2 * ν),
        mul_assoc, ih hN1 hνp' hνq', ← prod_den_trigCoeffA_zero_succ hN1 ν]

/-- **Section 5, Eq. (60) & L561**: The coefficients $a_k^n(\nu)$ sum to $1$. -/
theorem sum_trigCoeffA_eq_one {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hνp : ∀ p ∈ Icc 1 (n - 1), ν - (p : ℝ) + 1 ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    ∑ k ∈ range n, trigCoeffA n k ν = 1 := by
  rw [sum_congr rfl fun k _ => trigCoeffA_eq_zero_mul_weight n k ν,
    ← mul_sum, trigCoeffA_zero, prod_div_distrib]
  have hden : (2 : ℝ) ^ (n - 1) * (∏ p ∈ Icc 1 (n - 1), (ν - (p : ℝ) + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (prod_ne_zero_iff.mpr hνp)
  rw [one_div_mul_eq_div, div_div, div_mul_eq_mul_div,
    prod_num_mul_sum_trigWeightW hn hνp hνq, mul_comm _ ((2 : ℝ) ^ (n - 1)), div_self hden]

/-- **Section 5, L561**: Boundary condition $f_n(\nu, \pi/2) = 1$ at $\theta = \pi/2$. -/
theorem trigKernelF_pi_div_two {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hsin : ∀ k < n, Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2)) ≠ 0)
    (hνp : ∀ p ∈ Icc 1 (n - 1), ν - (p : ℝ) + 1 ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    trigKernelF n ν (π / 2) = 1 := by
  rw [trigKernelF_def, sum_congr rfl fun k hk => by
    rw [div_self (hsin k (mem_range.mp hk)), mul_one]]
  exact sum_trigCoeffA_eq_one hn hνp hνq
private lemma sin_mode_pi_div_two (n k : ℕ) (ν : ℝ) :
    Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2)) =
      (-1 : ℝ) ^ k * Real.sin ((ν - (n : ℝ) + 1) * (π / 2)) := by
  rw [show (ν - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2) =
    (ν - (n : ℝ) + 1) * (π / 2) + (k : ℝ) * π by ring, Real.sin_add_nat_mul_pi, mul_comm]
private lemma trigKernelF_eq_div_sin_sum (n : ℕ) (ν θ : ℝ) :
    trigKernelF n ν θ = (1 / Real.sin ((ν - (n : ℝ) + 1) * (π / 2))) *
      ∑ k ∈ range n, (-1 : ℝ) ^ k * trigCoeffA n k ν *
        Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) := by
  rw [trigKernelF_def, mul_sum]; refine sum_congr rfl fun k _ => ?_
  rw [sin_mode_pi_div_two]
  have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [← div_div, show Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) / (-1 : ℝ) ^ k =
    ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) /
      (-1 : ℝ) ^ k by rw [h1, one_mul], mul_assoc, mul_div_cancel_left₀ _ hne]; ring
private lemma hasDerivAt_trigKernelF (n : ℕ) (ν θ : ℝ) :
    HasDerivAt (trigKernelF n ν) ((1 / Real.sin ((ν - (n : ℝ) + 1) * (π / 2))) *
      ∑ k ∈ range n, (-1 : ℝ) ^ k * trigCoeffA n k ν * (ν - (n : ℝ) + 2 * (k : ℝ) + 1) *
        Real.cos ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ)) θ := by
  rw [show trigKernelF n ν = fun x => (1 / Real.sin ((ν - (n : ℝ) + 1) * (π / 2))) *
    ∑ k ∈ range n, (-1 : ℝ) ^ k * trigCoeffA n k ν *
      Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * x) from funext (trigKernelF_eq_div_sin_sum n ν)]
  refine (HasDerivAt.fun_sum fun k _ => ?_).const_mul _
  exact ((hasDerivAt_sin_mul (ν - (n : ℝ) + 2 * (k : ℝ) + 1) θ).const_mul
    ((-1 : ℝ) ^ k * trigCoeffA n k ν)).congr_deriv (by ring)
private lemma hasDerivAt_deriv_trigKernelF (n : ℕ) (ν θ : ℝ) :
    HasDerivAt (deriv (trigKernelF n ν)) ((1 / Real.sin ((ν - (n : ℝ) + 1) * (π / 2))) *
      ∑ k ∈ range n, -((-1 : ℝ) ^ k * trigCoeffA n k ν * (ν - (n : ℝ) + 2 * (k : ℝ) + 1) ^ 2 *
        Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ))) θ := by
  rw [show deriv (trigKernelF n ν) = fun x => (1 / Real.sin ((ν - (n : ℝ) + 1) * (π / 2))) *
    ∑ k ∈ range n, (-1 : ℝ) ^ k * trigCoeffA n k ν * (ν - (n : ℝ) + 2 * (k : ℝ) + 1) *
      Real.cos ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * x) from
    funext fun x => (hasDerivAt_trigKernelF n ν x).deriv]
  refine (HasDerivAt.fun_sum fun k _ => ?_).const_mul _
  exact ((hasDerivAt_cos_mul (ν - (n : ℝ) + 2 * (k : ℝ) + 1) θ).const_mul
    ((-1 : ℝ) ^ k * trigCoeffA n k ν * (ν - (n : ℝ) + 2 * (k : ℝ) + 1))).congr_deriv (by ring)

/-- **Section 5, Eq. (58)**: Second-order differential equation satisfied by the
trigonometric kernel $f_n(\nu, \theta)$. -/
theorem trigKernelF_ode {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) (θ : ℝ) :
    Real.sin θ * deriv (deriv (trigKernelF n ν)) θ -
      2 * ((n : ℝ) - 1) * Real.cos θ * deriv (trigKernelF n ν) θ -
      Real.sin θ * (((n : ℝ) - 1) ^ 2 - ν ^ 2) * trigKernelF n ν θ = 0 := by
  rw [(hasDerivAt_deriv_trigKernelF n ν θ).deriv,
    (hasDerivAt_trigKernelF n ν θ).deriv, trigKernelF_eq_div_sin_sum n ν θ]
  set S0 := Real.sin ((ν - (n : ℝ) + 1) * (π / 2))
  let T : ℕ → ℝ := fun k => 2 * (-1 : ℝ) ^ k * trigCoeffA n k ν * (k : ℝ) * ((k : ℝ) + ν) *
    Real.cos ((ν - (n : ℝ) + 2 * (k : ℝ)) * θ)
  trans ((1 / S0) * ∑ k ∈ range n, (T (k + 1) - T k))
  · rw [← mul_assoc, mul_comm (Real.sin θ) (1 / S0), mul_assoc (1 / S0),
      ← mul_assoc (2 * ((n : ℝ) - 1) * Real.cos θ),
      mul_comm (2 * ((n : ℝ) - 1) * Real.cos θ) (1 / S0), mul_assoc (1 / S0),
      ← mul_assoc (Real.sin θ * (((n : ℝ) - 1) ^ 2 - ν ^ 2)),
      mul_comm (Real.sin θ * (((n : ℝ) - 1) ^ 2 - ν ^ 2)) (1 / S0), mul_assoc (1 / S0),
      ← mul_sub, ← mul_sub]
    congr 1; rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    set ω := ν - (n : ℝ) + 2 * (k : ℝ) + 1
    have hss : Real.sin θ * Real.sin (ω * θ) =
        (1 / 2 : ℝ) * (Real.cos ((ω - 1) * θ) - Real.cos ((ω + 1) * θ)) := by
      rw [show (ω - 1) * θ = ω * θ - θ by ring, show (ω + 1) * θ = ω * θ + θ by ring,
        Real.cos_sub, Real.cos_add]; ring
    have hcc : Real.cos θ * Real.cos (ω * θ) =
        (1 / 2 : ℝ) * (Real.cos ((ω - 1) * θ) + Real.cos ((ω + 1) * θ)) := by
      rw [show (ω - 1) * θ = ω * θ - θ by ring, show (ω + 1) * θ = ω * θ + θ by ring,
        Real.cos_sub, Real.cos_add]; ring
    have hrec_k : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν) * trigCoeffA n (k + 1) ν =
        -(((k + 1 : ℕ) : ℝ) - (n : ℝ)) * (((k + 1 : ℕ) : ℝ) - (n : ℝ) + ν) * trigCoeffA n k ν := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (mem_range.mp hk)) with hkn | hk_lt'
      · change k + 1 = n at hkn
        rw [hkn, trigCoeffA_self hn, mul_zero, sub_self, neg_zero, zero_mul, zero_mul]
      · have h := trigCoeffA_recurrence (n := n) (k := k + 1) (by omega) ν
          (hν (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
        rw [Nat.add_sub_cancel] at h; linarith
    have hT_succ : T (k + 1) = 2 * (-1 : ℝ) ^ k * trigCoeffA n k ν *
        (((k : ℝ) + 1 - (n : ℝ)) * ((k : ℝ) + 1 - (n : ℝ) + ν)) * Real.cos ((ω + 1) * θ) := by
      have harg : (ν - (n : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) * θ = (ω + 1) * θ := by
        dsimp only [ω]; push_cast; ring
      dsimp only [T]; rw [pow_succ, harg]; push_cast at hrec_k ⊢
      linear_combination -2 * (-1 : ℝ) ^ k * Real.cos ((ω + 1) * θ) * hrec_k
    have hT_cur : T k = 2 * (-1 : ℝ) ^ k * trigCoeffA n k ν * ((k : ℝ) * ((k : ℝ) + ν)) *
        Real.cos ((ω - 1) * θ) := by
      dsimp only [T, ω]; rw [show (ν - (n : ℝ) + 2 * (k : ℝ)) * θ =
        (ν - (n : ℝ) + 2 * (k : ℝ) + 1 - 1) * θ by ring]; ring
    rw [hT_succ, hT_cur]; linear_combination (-1 : ℝ) ^ k * trigCoeffA n k ν *
      (-(ω ^ 2 + ((n : ℝ) - 1) ^ 2 - ν ^ 2) * hss - 2 * ((n : ℝ) - 1) * ω * hcc)
  · rw [sum_range_sub T, show T n = 0 by dsimp only [T]; rw [trigCoeffA_self hn]; ring,
      show T 0 = 0 by dsimp only [T]; simp, sub_self, mul_zero]
private lemma mul_trigCoeffA_shift_sub {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ) {ν : ℝ} (hν0 : ν ≠ 0)
    (hν : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0) (hν' : ∀ q ∈ Icc 1 k, (q : ℝ) + (ν - 1) ≠ 0) :
    2 * ((N : ℝ) - (k : ℝ)) * ((k : ℝ) + ν) * trigCoeffA (N + 1) k ν =
      (N : ℝ) * ((N : ℝ) + ν) * trigCoeffA N k (ν - 1) := by
  rw [trigCoeffA_eq_zero_mul_weight (N + 1) k ν, trigCoeffA_eq_zero_mul_weight N k (ν - 1)]
  have ha0 : 2 * ν * trigCoeffA (N + 1) 0 ν = ((N : ℝ) + ν) * trigCoeffA N 0 (ν - 1) := by
    rw [trigCoeffA_zero, trigCoeffA_zero, prod_div_distrib, prod_div_distrib,
      one_div_mul_eq_div, div_div, one_div_mul_eq_div, div_div, Nat.add_sub_cancel,
      prod_num_trigCoeffA_zero_succ hN1 ν, mul_comm _ ((2 : ℝ) ^ N),
      mul_comm _ ((2 : ℝ) ^ (N - 1)), prod_den_trigCoeffA_zero_succ hN1 ν]
    set P := ∏ x ∈ Icc 1 (N - 1), (ν - 1 - (N : ℝ) + 2 * (x : ℝ) + 1)
    set Q := (2 : ℝ) ^ (N - 1) * ∏ x ∈ Icc 1 (N - 1), (ν - 1 - (x : ℝ) + 1)
    rw [show ((N : ℝ) + ν) * P / (2 * ν * Q) = (((N : ℝ) + ν) / (2 * ν)) * (P / Q) by
      rw [div_mul_div_comm]]; field_simp [hν0]
  linear_combination 2 * trigCoeffA (N + 1) 0 ν * trigWeightW_shift_rel N k hν hν' +
    (N : ℝ) * trigWeightW N k (ν - 1) * ha0
private lemma trigWeightW_shift_add_rel (N j : ℕ) {ν : ℝ}
    (hν1 : 1 + ν ≠ 0) (hν : ∀ q ∈ Icc 1 (j + 1), (q : ℝ) + ν ≠ 0) :
    ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + ν - (N : ℝ)) * trigWeightW (N + 1) (j + 1) ν =
      (N : ℝ) * (ν - (N : ℝ)) * ((1 + ν - (N : ℝ)) / (1 + ν)) * trigWeightW N j (ν + 1) := by
  induction j with
  | zero =>
    rw [trigWeightW_succ, trigWeightW_zero, trigWeightW_zero]; push_cast; field_simp [hν1]; ring
  | succ j ih =>
    have hν_j : ∀ q ∈ Icc 1 (j + 1), (q : ℝ) + ν ≠ 0 :=
      fun q hq => hν q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
    have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj2_ne : ((j + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj2_ν : ((j + 1 + 1 : ℕ) : ℝ) + ν ≠ 0 := hν (j + 1 + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hj1_ν1 : ((j + 1 : ℕ) : ℝ) + (ν + 1) ≠ 0 := by
      intro h; apply hj2_ν; push_cast at h ⊢; linarith
    have hstep : ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) + ν - (N : ℝ)) *
          trigWeightW (N + 1) (j + 1 + 1) ν =
        (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + ν - (N : ℝ)) * trigWeightW (N + 1) (j + 1) ν) *
          ((((N : ℝ) - ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) + (ν + 1) - (N : ℝ))) /
            (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + (ν + 1)))) := by
      rw [trigWeightW_succ (N + 1) (j + 1) ν]
      field_simp [hj1_ne, hj2_ne, hj2_ν, hj1_ν1]; push_cast; ring
    rw [hstep, ih hν_j, trigWeightW_succ N j (ν + 1), mul_assoc]
private lemma trigCoeffA_zero_shift_add {N : ℕ} (hN : 1 ≤ N) {ν : ℝ}
    (hν1 : ν + 1 ≠ 0) (hνN1 : ν - (N : ℝ) + 1 ≠ 0) (hνN : ν - (N : ℝ) + 2 ≠ 0) :
    2 * (ν - (N : ℝ) + 1) * trigCoeffA (N + 1) 0 ν = (ν + 1) * trigCoeffA N 0 (ν + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [trigCoeffA_zero, trigCoeffA_zero, Nat.add_sub_cancel, Nat.add_sub_cancel,
    prod_div_distrib, prod_div_distrib, one_div_mul_eq_div, div_div, one_div_mul_eq_div, div_div]
  have hnum : (∏ p ∈ Icc 1 (m + 1), (ν - ((m + 1 + 1 : ℕ) : ℝ) + 2 * (p : ℝ) + 1)) =
      (ν - ((m + 1 : ℕ) : ℝ) + 2) *
        ∏ p ∈ Icc 1 m, (ν + 1 - ((m + 1 : ℕ) : ℝ) + 2 * (p : ℝ) + 1) := by
    rw [prod_Icc_one_succ_left]; congr 1
    · push_cast; ring
    · refine prod_congr rfl fun p _ => by push_cast; ring
  have hden1 : (∏ p ∈ Icc 1 (m + 1), (ν - (p : ℝ) + 1)) =
      (∏ p ∈ Icc 1 m, (ν - (p : ℝ) + 1)) * (ν - ((m + 1 : ℕ) : ℝ) + 1) := prod_Icc_one_succ _ m
  have hden2 : (ν - ((m + 1 : ℕ) : ℝ) + 2) * (∏ p ∈ Icc 1 m, (ν + 1 - (p : ℝ) + 1)) =
      (ν + 1) * ∏ p ∈ Icc 1 m, (ν - (p : ℝ) + 1) := by
    induction m with
    | zero => simp; ring
    | succ r _ =>
      rw [prod_Icc_one_succ_left (fun p => ν + 1 - (p : ℝ) + 1) r,
        prod_Icc_one_succ (fun p => ν - (p : ℝ) + 1) r,
        prod_congr rfl (fun q _ => show ν + 1 - ((q + 1 : ℕ) : ℝ) + 1 = ν - (q : ℝ) + 1 by
          push_cast; ring)]; push_cast; ring
  rw [hnum, hden1, pow_succ']
  set P := ∏ p ∈ Icc 1 m, (ν + 1 - ((m + 1 : ℕ) : ℝ) + 2 * (p : ℝ) + 1)
  set Q1 := ∏ p ∈ Icc 1 m, (ν - (p : ℝ) + 1)
  set Q2 := ∏ p ∈ Icc 1 m, (ν + 1 - (p : ℝ) + 1)
  have hQ : Q1 = (ν - ((m + 1 : ℕ) : ℝ) + 2) * Q2 / (ν + 1) := by
    rw [eq_div_iff hν1, mul_comm Q1, ← hden2]
  rw [hQ]; have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [hν1, hνN1, hνN, h2m]
private lemma mul_trigCoeffA_shift_add {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {ν : ℝ}
    (hν1 : ν + 1 ≠ 0) (hνN1 : ν - (N : ℝ) + 1 ≠ 0) (hνN2 : ν - (N : ℝ) + 2 ≠ 0)
    (hν : ∀ q ∈ Icc 1 (j + 1), (q : ℝ) + ν ≠ 0) :
    2 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + ν - (N : ℝ)) * trigCoeffA (N + 1) (j + 1) ν =
      (N : ℝ) * (ν - (N : ℝ)) * trigCoeffA N j (ν + 1) := by
  rw [trigCoeffA_eq_zero_mul_weight (N + 1) (j + 1) ν, trigCoeffA_eq_zero_mul_weight N j (ν + 1)]
  have hν1' : 1 + ν ≠ 0 := fun h => hν1 (by linarith)
  have hw := trigWeightW_shift_add_rel N j hν1' hν
  have ha0 := trigCoeffA_zero_shift_add hN hν1 hνN1 hνN2
  calc 2 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + ν - (N : ℝ)) *
          (trigCoeffA (N + 1) 0 ν * trigWeightW (N + 1) (j + 1) ν)
      = 2 * trigCoeffA (N + 1) 0 ν *
          (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + ν - (N : ℝ)) *
            trigWeightW (N + 1) (j + 1) ν) := by ring
    _ = ((2 * (ν - (N : ℝ) + 1) * trigCoeffA (N + 1) 0 ν) / (ν + 1)) *
          (N : ℝ) * (ν - (N : ℝ)) * trigWeightW N j (ν + 1) := by
        rw [hw]; field_simp [hν1, hν1']; ring
    _ = (N : ℝ) * (ν - (N : ℝ)) * (trigCoeffA N 0 (ν + 1) * trigWeightW N j (ν + 1)) := by
        rw [ha0, mul_div_cancel_left₀ _ hν1]; ring
private lemma two_mul_trigKernelF_succ {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : ∀ m : ℤ, ν ≠ (m : ℝ)) (θ : ℝ) :
    2 * ν * trigKernelF (n + 1) ν θ =
      ((n : ℝ) + ν) * trigKernelF n (ν - 1) θ - ((n : ℝ) - ν) * trigKernelF n (ν + 1) θ := by
  have hν0 : ν ≠ 0 := by simpa using hν 0
  have hν1 : ν + 1 ≠ 0 := fun h => hν (-1) (by push_cast; linarith)
  have hνN1 : ν - (n : ℝ) + 1 ≠ 0 := fun h => hν ((n : ℤ) - 1) (by push_cast; linarith)
  have hνN2 : ν - (n : ℝ) + 2 ≠ 0 := fun h => hν ((n : ℤ) - 2) (by push_cast; linarith)
  have hνq : ∀ q : ℕ, (q : ℝ) + ν ≠ 0 := fun q h => hν (-(q : ℤ)) (by push_cast; linarith)
  have hνq' : ∀ q : ℕ, (q : ℝ) + (ν - 1) ≠ 0 :=
    fun q h => hν (1 - (q : ℤ)) (by push_cast; linarith)
  let M : ℕ → ℝ := fun k => Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ)) * θ) /
    Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ)) * (π / 2))
  have hF_succ : trigKernelF (n + 1) ν θ = ∑ k ∈ range (n + 1), trigCoeffA (n + 1) k ν * M k := by
    rw [trigKernelF_def]; refine sum_congr rfl fun k _ => by dsimp only [M]; push_cast; ring_nf
  have hF_sub : trigKernelF n (ν - 1) θ = ∑ k ∈ range (n + 1), trigCoeffA n k (ν - 1) * M k := by
    rw [trigKernelF_def, sum_range_succ, trigCoeffA_self hn, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => by dsimp only [M]; ring_nf
  have hF_add : trigKernelF n (ν + 1) θ = ∑ j ∈ range n, trigCoeffA n j (ν + 1) * M (j + 1) := by
    rw [trigKernelF_def]; refine sum_congr rfl fun j _ => by dsimp only [M]; push_cast; ring_nf
  rw [hF_succ, hF_sub, hF_add, sum_range_succ' _ n, sum_range_succ' _ n,
    mul_add, mul_add, mul_sum, mul_sum, mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h0 : 2 * ν * (trigCoeffA (n + 1) 0 ν * M 0) =
      ((n : ℝ) + ν) * (trigCoeffA n 0 (ν - 1) * M 0) := by
    have h := mul_trigCoeffA_shift_sub hn 0 hν0 (fun q _ => hνq q) (fun q _ => hνq' q)
    simp only [Nat.cast_zero, sub_zero, zero_add] at h
    linear_combination M 0 * mul_left_cancel₀ hn_ne (show (n : ℝ) * (2 * ν *
      trigCoeffA (n + 1) 0 ν) = (n : ℝ) * (((n : ℝ) + ν) * trigCoeffA n 0 (ν - 1)) by linarith)
  have hsum : (∑ j ∈ range n, 2 * ν * (trigCoeffA (n + 1) (j + 1) ν * M (j + 1))) =
      (∑ j ∈ range n, ((n : ℝ) + ν) * (trigCoeffA n (j + 1) (ν - 1) * M (j + 1))) -
        (∑ j ∈ range n, ((n : ℝ) - ν) * (trigCoeffA n j (ν + 1) * M (j + 1))) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
    have h1 := mul_trigCoeffA_shift_sub hn (j + 1) hν0 (fun q _ => hνq q) (fun q _ => hνq' q)
    have h2 := mul_trigCoeffA_shift_add hn j hν1 hνN1 hνN2 (fun q _ => hνq q)
    have h3 : 2 * ν * trigCoeffA (n + 1) (j + 1) ν =
        ((n : ℝ) + ν) * trigCoeffA n (j + 1) (ν - 1) - ((n : ℝ) - ν) * trigCoeffA n j (ν + 1) := by
      apply mul_left_cancel₀ hn_ne; push_cast at h1 h2; linarith
    linear_combination M (j + 1) * h3
  linarith

private lemma lommelS_nat_eq_integral_trigKernelF_of_not_int {n : ℕ} (hn : 1 ≤ n) {ν z : ℝ}
    (hν : ∀ m : ℤ, ν ≠ (m : ℝ)) (hz : 0 < z) :
    lommelS (n : ℝ) ν z = z ^ n *
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * trigKernelF n ν θ * Real.sin θ := by
  induction n generalizing ν with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hm
    · obtain rfl : m = 0 := by omega
      have hsin : Real.sin (ν * π / 2) ≠ 0 := by
        rw [ne_eq, Real.sin_eq_zero_iff]; rintro ⟨k, hk⟩
        exact hν (2 * k) (by push_cast; apply mul_right_cancel₀ Real.pi_ne_zero; linarith)
      simp only [Nat.zero_add, Nat.cast_one, pow_one]
      rw [lommelS_one_eq_integral hsin hz, div_eq_mul_one_div, mul_assoc,
        ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [trigKernelF_def, range_one, sum_singleton, trigCoeffA_zero, Nat.sub_self,
        pow_zero, div_self one_ne_zero, Icc_eq_empty (by omega : ¬1 ≤ 0), prod_empty, mul_one,
        Nat.cast_one, Nat.cast_zero, one_mul, mul_div_assoc']; ring_nf
    · have hm1 : 1 ≤ m := Nat.lt_succ_iff.mp hm
      have hν_sub : ∀ k : ℤ, ν - 1 ≠ (k : ℝ) := fun k hk => hν (k + 1) (by push_cast; linarith)
      have hν_add : ∀ k : ℤ, ν + 1 ≠ (k : ℝ) := fun k hk => hν (k - 1) (by push_cast; linarith)
      have hμν : ∀ j : ℕ, ((m : ℝ) + 1 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j heq => by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq.symm with hpos | hneg
        · exact hν (m + 2 * j + 2) (by push_cast; linarith)
        · exact hν (-(m + 2 * j + 2 : ℤ)) (by push_cast; linarith)
      have h0 : ((m : ℝ) + 1 - 1) ^ 2 ≠ ν ^ 2 := fun heq => by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq.symm with hpos | hneg
        · exact hν m (by push_cast; linarith)
        · exact hν (-(m : ℤ)) (by push_cast; linarith)
      have hrec := two_mul_div_lommelS_succ m hz hμν h0
      rw [ih hm1 hν_sub, ih hm1 hν_add] at hrec
      have hcont : ∀ a : ℝ, Continuous fun θ : ℝ =>
          Real.sin (z * Real.cos θ) * trigKernelF m a θ * Real.sin θ := by
        intro a; simp_rw [trigKernelF_def]; continuity
      have hint : ((m : ℝ) + ν) * (∫ θ in (0 : ℝ)..(π / 2),
            Real.sin (z * Real.cos θ) * trigKernelF m (ν - 1) θ * Real.sin θ) -
          ((m : ℝ) - ν) * (∫ θ in (0 : ℝ)..(π / 2),
            Real.sin (z * Real.cos θ) * trigKernelF m (ν + 1) θ * Real.sin θ) =
          2 * ν * ∫ θ in (0 : ℝ)..(π / 2),
            Real.sin (z * Real.cos θ) * trigKernelF (m + 1) ν θ * Real.sin θ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub
            (((hcont (ν - 1)).const_mul _).intervalIntegrable 0 (π / 2))
            (((hcont (ν + 1)).const_mul _).intervalIntegrable 0 (π / 2)),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        linear_combination -Real.sin (z * Real.cos θ) * Real.sin θ *
          two_mul_trigKernelF_succ hm1 hν θ
      have hν0 : ν ≠ 0 := by simpa using hν 0
      have hne_z : z ≠ 0 := hz.ne'
      apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero two_ne_zero hν0) hne_z)
      push_cast; rw [hrec]
      set I1 := ∫ θ in (0 : ℝ)..(π / 2),
        Real.sin (z * Real.cos θ) * trigKernelF m (ν - 1) θ * Real.sin θ
      set I2 := ∫ θ in (0 : ℝ)..(π / 2),
        Real.sin (z * Real.cos θ) * trigKernelF m (ν + 1) θ * Real.sin θ
      have hfactor : ((m : ℝ) + ν) * (z ^ m * I1) - ((m : ℝ) - ν) * (z ^ m * I2) =
          z ^ m * (((m : ℝ) + ν) * I1 - ((m : ℝ) - ν) * I2) := by ring
      rw [hfactor, hint, pow_succ]; field_simp [hne_z]

private lemma sin_shift_pi_div_two_ne_zero_imp (n : ℕ) {ν : ℝ}
    (hsin : Real.sin ((ν - (n : ℝ) + 1) * (π / 2)) ≠ 0) (j : ℕ) :
    ((n : ℝ) + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := by
  intro heq; apply hsin
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq.symm with hpos | hneg
  · rw [hpos, show ((n : ℝ) + 2 * (j : ℝ) + 1 - (n : ℝ) + 1) * (π / 2) =
      ((j + 1 : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]
  · rw [hneg, show (-((n : ℝ) + 2 * (j : ℝ) + 1) - (n : ℝ) + 1) * (π / 2) =
      -(((n + j : ℕ) : ℝ) * π) by push_cast; ring, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]

private lemma continuousAt_lommelS_right (n : ℕ) {ν : ℝ} (z : ℝ)
    (hμν : ∀ j : ℕ, ((n : ℝ) + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    ContinuousAt (fun a : ℝ => lommelS (n : ℝ) a z) ν := by
  suffices hcore : ContinuousAt (fun a : ℝ => lommelCore (n : ℝ) a z) ν by
    simpa only [lommelS_def] using hcore.const_mul (z ^ ((n : ℝ) + 1))
  obtain ⟨M, hM⟩ := exists_nat_gt (|ν| + 1)
  set R : ℝ := |ν| + 1 / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [abs_nonneg ν]
  have hR_lt_M : R < (M : ℝ) := by dsimp only [R]; linarith
  have hev_j : ∀ j ∈ range M, ∀ᶠ a in 𝓝 ν,
      |lommelDenomFactor (n : ℝ) ν j| / 2 < |lommelDenomFactor (n : ℝ) a j| := by
    intro j _
    have hne : lommelDenomFactor (n : ℝ) ν j ≠ 0 := by
      rw [lommelDenomFactor_def]; exact sub_ne_zero.mpr (hμν j)
    have hcont : ContinuousAt (fun a : ℝ => |lommelDenomFactor (n : ℝ) a j|) ν := by
      simp_rw [lommelDenomFactor_def]; fun_prop
    exact hcont.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hne)))
  have hev_all : ∀ᶠ a in 𝓝 ν, ∀ j ∈ range M,
      |lommelDenomFactor (n : ℝ) ν j| / 2 < |lommelDenomFactor (n : ℝ) a j| :=
    (Filter.eventually_all_finset (range M)).mpr hev_j
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev_all
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  let d : ℕ → ℝ := fun j =>
    if j < M then |lommelDenomFactor (n : ℝ) ν j| / 2 else lommelDenomFactor (n : ℝ) R j
  have hd_pos : ∀ j : ℕ, 0 < d j := by
    intro j; dsimp only [d]; split_ifs with hj
    · exact half_pos (abs_pos.mpr (by rw [lommelDenomFactor_def]; exact sub_ne_zero.mpr (hμν j)))
    · have hjM : (M : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hj)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [lommelDenomFactor_def]; nlinarith
  have hd_le : ∀ a ∈ Metric.closedBall ν δ, ∀ j : ℕ,
      d j ≤ |lommelDenomFactor (n : ℝ) a j| := by
    intro a ha j; dsimp only [d]; split_ifs with hj
    · exact le_of_lt (hε (lt_of_le_of_lt (Metric.mem_closedBall.mp ha) hδ_lt) j
        (mem_range.mpr hj))
    · have ha_dist : |a - ν| ≤ 1 / 2 := by
        simpa [Real.dist_eq] using le_trans (Metric.mem_closedBall.mp ha) hδ_half
      have ha_abs : |a| ≤ R := by
        have htri := abs_add_le (a - ν) ν
        rw [sub_add_cancel] at htri; dsimp only [R]; linarith
      have ha_sq : a ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs a]; exact sq_le_sq' (by linarith [abs_nonneg a]) ha_abs
      have hpos_R : 0 < lommelDenomFactor (n : ℝ) R j := by
        have hjM : (M : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hj)
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [lommelDenomFactor_def]; nlinarith
      have hle_fac : lommelDenomFactor (n : ℝ) R j ≤ lommelDenomFactor (n : ℝ) a j := by
        rw [lommelDenomFactor_def, lommelDenomFactor_def]; linarith
      rw [abs_of_pos (lt_of_lt_of_le hpos_R hle_fac)]; exact hle_fac
  let u : ℕ → ℝ := fun k => |z| ^ (2 * k) / ∏ j ∈ range (k + 1), d j
  have hprod_pos : ∀ k : ℕ, 0 < ∏ j ∈ range (k + 1), d j := fun k =>
    prod_pos fun j _ => hd_pos j
  have hprod_le : ∀ a ∈ Metric.closedBall ν δ, ∀ k : ℕ,
      ∏ j ∈ range (k + 1), d j ≤ |lommelDenomProd (n : ℝ) a k| := by
    intro a ha k
    rw [lommelDenomProd_def, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ => (hd_pos j).le) (fun j _ => hd_le a ha j)
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff M]
    set C : ℝ := ∏ j ∈ range M, d j
    have hshift : (fun k : ℕ => u (k + M)) = fun k : ℕ =>
        (|z| ^ (2 * M) / C) * ‖lommelSeriesTerm ((n : ℝ) + 2 * (M : ℝ)) R z k‖ := by
      ext k; dsimp only [u]
      have hprod_split : ∏ j ∈ range (k + M + 1), d j =
          C * lommelDenomProd ((n : ℝ) + 2 * (M : ℝ)) R k := by
        rw [show k + M + 1 = M + (k + 1) by omega, prod_range_add, lommelDenomProd_def]
        congr 1; refine prod_congr rfl fun r _ => ?_
        dsimp only [d]; rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
        rw [lommelDenomFactor_def, lommelDenomFactor_def]; push_cast; ring
      have hdp_pos : 0 < lommelDenomProd ((n : ℝ) + 2 * (M : ℝ)) R k := by
        rw [lommelDenomProd_def]; refine prod_pos fun r _ => ?_
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rw [lommelDenomFactor_def]; nlinarith
      rw [hprod_split, lommelSeriesTerm_def, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hdp_pos,
        show 2 * (k + M) = 2 * M + 2 * k by omega, pow_add, div_mul_div_comm]
    rw [hshift]
    exact (summable_lommelSeriesTerm ((n : ℝ) + 2 * (M : ℝ)) R z).norm.mul_left _
  have hcont_term : ∀ k : ℕ,
      ContinuousOn (fun a : ℝ => lommelSeriesTerm (n : ℝ) a z k) (Metric.closedBall ν δ) := by
    intro k
    have hden_cont : Continuous (fun a : ℝ => lommelDenomProd (n : ℝ) a k) := by
      simp_rw [lommelDenomProd_def, lommelDenomFactor_def]; fun_prop
    simp_rw [lommelSeriesTerm_def]
    refine ContinuousOn.div continuousOn_const hden_cont.continuousOn fun a ha => ?_
    exact abs_pos.mp (lt_of_lt_of_le (hprod_pos k) (hprod_le a ha k))
  have hbound : ∀ k : ℕ, ∀ a ∈ Metric.closedBall ν δ,
      ‖lommelSeriesTerm (n : ℝ) a z k‖ ≤ u k := by
    intro k a ha
    rw [lommelSeriesTerm_def, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_pow]
    exact div_le_div_of_nonneg_left (by positivity) (hprod_pos k) (hprod_le a ha k)
  have hcontOn : ContinuousOn (fun a : ℝ => lommelCore (n : ℝ) a z) (Metric.closedBall ν δ) := by
    simp_rw [lommelCore_def]
    exact continuousOn_tsum hcont_term hu_sum hbound
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds ν hδ_pos)

private lemma continuousAt_trigCoeffA {n k : ℕ} (hk : k < n) {ν : ℝ}
    (hνp : ∀ p ∈ Icc 1 (n - 1), ν - (p : ℝ) + 1 ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    ContinuousAt (trigCoeffA n k) ν := by
  have hfun : trigCoeffA n k = fun a : ℝ =>
      (1 / (2 : ℝ) ^ (n - 1)) *
        (∏ p ∈ Icc 1 (n - 1), (a - (n : ℝ) + 2 * (p : ℝ) + 1) / (a - (p : ℝ) + 1)) *
        (∏ q ∈ Icc 1 k, (((n : ℝ) - (q : ℝ)) * ((q : ℝ) + a - (n : ℝ))) /
          ((q : ℝ) * ((q : ℝ) + a))) := funext (trigCoeffA_def n k)
  rw [hfun]
  have hp : ContinuousAt (fun a : ℝ =>
      ∏ p ∈ Icc 1 (n - 1), (a - (n : ℝ) + 2 * (p : ℝ) + 1) / (a - (p : ℝ) + 1)) ν :=
    tendsto_finsetProd _ fun p hp => ContinuousAt.div (by fun_prop) (by fun_prop) (hνp p hp)
  have hq : ContinuousAt (fun a : ℝ =>
      ∏ q ∈ Icc 1 k, (((n : ℝ) - (q : ℝ)) * ((q : ℝ) + a - (n : ℝ))) /
        ((q : ℝ) * ((q : ℝ) + a))) ν :=
    tendsto_finsetProd _ fun q hq => by
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hq2 : q ≤ n - 1 := le_trans (mem_Icc.mp hq).2 (by omega)
      exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_ne_zero (by positivity) (hνq q (mem_Icc.mpr ⟨hq1, hq2⟩)))
  exact (continuousAt_const.mul hp).mul hq

private lemma continuousAt_integral_trigKernelF (n : ℕ) {ν : ℝ} (z : ℝ)
    (hsin : Real.sin ((ν - (n : ℝ) + 1) * (π / 2)) ≠ 0)
    (hνp : ∀ p ∈ Icc 1 (n - 1), ν - (p : ℝ) + 1 ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    ContinuousAt (fun a : ℝ => ∫ θ in (0 : ℝ)..(π / 2),
      Real.sin (z * Real.cos θ) * trigKernelF n a θ * Real.sin θ) ν := by
  have hrewrite : (fun a : ℝ => ∫ θ in (0 : ℝ)..(π / 2),
        Real.sin (z * Real.cos θ) * trigKernelF n a θ * Real.sin θ) =
      fun a : ℝ => ∑ k ∈ range n,
        (trigCoeffA n k a / Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2))) *
          ∫ θ in (0 : ℝ)..(π / 2),
            Real.sin (z * Real.cos θ) * Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) *
              Real.sin θ := by
    ext a
    have hfun : (fun θ : ℝ => Real.sin (z * Real.cos θ) * trigKernelF n a θ * Real.sin θ) =
        fun θ => ∑ k ∈ range n,
          (trigCoeffA n k a / Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2))) *
            (Real.sin (z * Real.cos θ) * Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) *
              Real.sin θ) := by
      ext θ; rw [trigKernelF_def, mul_sum, sum_mul]
      refine sum_congr rfl fun k _ => by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous fun θ : ℝ => _).intervalIntegrable 0 (π / 2)]
    refine sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  rw [hrewrite]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hsin_k : Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2)) ≠ 0 := by
    rw [sin_mode_pi_div_two]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) hsin
  have hcoeff : ContinuousAt
      (fun a : ℝ => trigCoeffA n k a / Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2))) ν :=
    (continuousAt_trigCoeffA (mem_range.mp hk) hνp hνq).div (by fun_prop) hsin_k
  have hint : Continuous (fun a : ℝ => ∫ θ in (0 : ℝ)..(π / 2),
      Real.sin (z * Real.cos θ) * Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) *
        Real.sin θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a θ => Real.sin (z * Real.cos θ) *
        Real.sin ((a - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) * Real.sin θ)
      (by fun_prop) 0 (π / 2)
  exact hcoeff.mul hint.continuousAt

/-- **Section 5, Eq. (56)**: Trigonometric integral representation for
$s_{n,\nu}(z)$ for positive integers $n \ge 1$. -/
theorem lommelS_nat_eq_integral_trigKernelF {n : ℕ} (hn : 1 ≤ n) {ν z : ℝ}
    (hsin : Real.sin ((ν - (n : ℝ) + 1) * (π / 2)) ≠ 0)
    (hνp : ∀ p ∈ Icc 1 (n - 1), ν - (p : ℝ) + 1 ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0)
    (hz : 0 < z) :
    lommelS (n : ℝ) ν z = z ^ n *
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin (z * Real.cos θ) * trigKernelF n ν θ * Real.sin θ := by
  by_cases hInt : ∃ m : ℤ, ν = (m : ℝ)
  · rcases hInt with ⟨m, rfl⟩
    let u : ℕ → ℝ := fun k => (m : ℝ) + 1 / ((k : ℝ) + 2)
    have hu_not_int : ∀ k : ℕ, ∀ r : ℤ, u k ≠ (r : ℝ) := by
      intro k r hr
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : (m : ℝ) < (r : ℝ) := by dsimp only [u] at hr; linarith
      have h2 : (r : ℝ) < ((m + 1 : ℤ) : ℝ) := by dsimp only [u] at hr; push_cast; linarith
      have h1' : m < r := Int.cast_lt.mp h1
      have h2' : r < m + 1 := Int.cast_lt.mp h2
      omega
    have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (m : ℝ)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1))
          Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have h2 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        refine h1.congr fun k => ?_; push_cast; ring_nf
      simpa [u] using tendsto_const_nhds.add h2
    have hL : Filter.Tendsto (fun k : ℕ => lommelS (n : ℝ) (u k) z) Filter.atTop
        (𝓝 (lommelS (n : ℝ) (m : ℝ) z)) :=
      (continuousAt_lommelS_right n z (sin_shift_pi_div_two_ne_zero_imp n hsin)).tendsto.comp
        hu_tendsto
    have hR : Filter.Tendsto (fun k : ℕ => z ^ n * ∫ θ in (0 : ℝ)..(π / 2),
          Real.sin (z * Real.cos θ) * trigKernelF n (u k) θ * Real.sin θ) Filter.atTop
        (𝓝 (z ^ n * ∫ θ in (0 : ℝ)..(π / 2),
          Real.sin (z * Real.cos θ) * trigKernelF n (m : ℝ) θ * Real.sin θ)) :=
      ((continuousAt_integral_trigKernelF n z hsin hνp hνq).const_mul (z ^ n)).tendsto.comp
        hu_tendsto
    have heq : (fun k : ℕ => lommelS (n : ℝ) (u k) z) = fun k : ℕ =>
        z ^ n * ∫ θ in (0 : ℝ)..(π / 2),
          Real.sin (z * Real.cos θ) * trigKernelF n (u k) θ * Real.sin θ :=
      funext fun k => lommelS_nat_eq_integral_trigKernelF_of_not_int hn (hu_not_int k) hz
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  · exact lommelS_nat_eq_integral_trigKernelF_of_not_int hn (fun m hm => hInt ⟨m, hm⟩) hz

/-! ## Part 4: Closed formula for ${}_2F_1(1/2+\nu, 1/2-\nu; n+1/2; \sin^2(\theta/2))$ -/

/-- The $k$-th weight $\prod_{q=1}^k \frac{(q - n)(q + \nu - n)}{q(q + \nu)}$ in the trigonometric
expansion of ${}_2F_1(1/2+\nu, 1/2-\nu; n+1/2; \sin^2(\theta/2))$ (Section 5, Eq. (62)). -/
def trigHypergeomWeight (n k : ℕ) (ν : ℝ) : ℝ :=
  ∏ q ∈ Icc 1 k, (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + ν - (n : ℝ))) / ((q : ℝ) * ((q : ℝ) + ν))
theorem trigHypergeomWeight_def (n k : ℕ) (ν : ℝ) :
    trigHypergeomWeight n k ν = ∏ q ∈ Icc 1 k,
      (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + ν - (n : ℝ))) / ((q : ℝ) * ((q : ℝ) + ν)) := by rfl

/-- The trigonometric sum $S_n(\nu, \theta)$ of Section 5, Eq. (62). -/
def trigHypergeomSum (n : ℕ) (ν θ : ℝ) : ℝ :=
  ∑ k ∈ range n, trigHypergeomWeight n k ν * Real.sin ((1 - (n : ℝ) + ν + 2 * (k : ℝ)) * θ)
theorem trigHypergeomSum_def (n : ℕ) (ν θ : ℝ) :
    trigHypergeomSum n ν θ = ∑ k ∈ range n,
      trigHypergeomWeight n k ν * Real.sin ((1 - (n : ℝ) + ν + 2 * (k : ℝ)) * θ) := by rfl

private lemma trigHypergeomWeight_zero (n : ℕ) (ν : ℝ) : trigHypergeomWeight n 0 ν = 1 := by
  simp [trigHypergeomWeight]
private lemma trigHypergeomWeight_succ (n k : ℕ) (ν : ℝ) :
    trigHypergeomWeight n (k + 1) ν = trigHypergeomWeight n k ν *
      (((((k + 1 : ℕ) : ℝ) - (n : ℝ)) * (((k + 1 : ℕ) : ℝ) + ν - (n : ℝ))) /
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν))) := by
  rw [trigHypergeomWeight, prod_Icc_one_succ, ← trigHypergeomWeight]
private lemma trigHypergeomWeight_succ_left (N k : ℕ) {ν : ℝ}
    (hν : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0) :
    ((k : ℝ) - (N : ℝ)) * ((k : ℝ) + ν - (N : ℝ)) * trigHypergeomWeight (N + 1) k ν =
      -(N : ℝ) * (ν - (N : ℝ)) * trigHypergeomWeight N k ν := by
  induction k with
  | zero => simp only [trigHypergeomWeight_zero, Nat.cast_zero, zero_sub, zero_add, mul_one]
  | succ k ih =>
    have hν_k : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0 :=
      fun q hq => hν q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk1_ν : ((k + 1 : ℕ) : ℝ) + ν ≠ 0 := hν (k + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hstep : (((k + 1 : ℕ) : ℝ) - (N : ℝ)) * (((k + 1 : ℕ) : ℝ) + ν - (N : ℝ)) *
          trigHypergeomWeight (N + 1) (k + 1) ν =
        (((k : ℝ) - (N : ℝ)) * ((k : ℝ) + ν - (N : ℝ)) * trigHypergeomWeight (N + 1) k ν) *
          (((((k + 1 : ℕ) : ℝ) - (N : ℝ)) * (((k + 1 : ℕ) : ℝ) + ν - (N : ℝ))) /
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + ν))) := by
      rw [trigHypergeomWeight_succ (N + 1) k ν]; field_simp [hk1_ne, hk1_ν]; push_cast; ring
    rw [hstep, ih hν_k, trigHypergeomWeight_succ N k ν, mul_assoc]

/-- Derivative recurrence for `trigHypergeomSum`. -/
theorem hasDerivAt_trigHypergeomSum {n : ℕ} (hn : 2 ≤ n) {ν : ℝ}
    (hν : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) (θ : ℝ) :
    HasDerivAt (trigHypergeomSum n ν)
      (2 * (ν - (n : ℝ) + 1) * Real.sin θ * trigHypergeomSum (n - 1) ν θ) θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set N := m + 1
  change HasDerivAt (trigHypergeomSum (N + 1) ν)
    (2 * (ν - ((N + 1 : ℕ) : ℝ) + 1) * Real.sin θ * trigHypergeomSum N ν θ) θ
  change ∀ q ∈ Icc 1 N, (q : ℝ) + ν ≠ 0 at hν
  have hd : HasDerivAt (trigHypergeomSum (N + 1) ν) (∑ k ∈ range (N + 1),
      trigHypergeomWeight (N + 1) k ν * (1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (k : ℝ)) *
        Real.cos ((1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (k : ℝ)) * θ)) θ := by
    unfold trigHypergeomSum; refine HasDerivAt.fun_sum fun k _ => ?_
    exact ((hasDerivAt_sin_mul (1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (k : ℝ)) θ).const_mul
      (trigHypergeomWeight (N + 1) k ν)).congr_deriv (by ring)
  refine hd.congr_deriv ?_
  apply mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (N : ℝ) ≠ 0))
  let B : ℕ → ℝ := fun k => (k : ℝ) * ((k : ℝ) + ν) * trigHypergeomWeight (N + 1) k ν *
    Real.cos ((-(N : ℝ) + ν + 2 * (k : ℝ)) * θ)
  have hterm : ∀ k ∈ range N,
      -(N : ℝ) * (trigHypergeomWeight (N + 1) k ν * (1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (k : ℝ)) *
          Real.cos ((1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (k : ℝ)) * θ)) - (B (k + 1) - B k) =
      -(N : ℝ) * (2 * (ν - ((N + 1 : ℕ) : ℝ) + 1) * Real.sin θ *
        (trigHypergeomWeight N k ν * Real.sin ((1 - (N : ℝ) + ν + 2 * (k : ℝ)) * θ))) := by
    intro k hk
    have hk_lt : k < N := mem_range.mp hk
    have hν_k : ∀ q ∈ Icc 1 k, (q : ℝ) + ν ≠ 0 :=
      fun q hq => hν q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk1_ν : ((k + 1 : ℕ) : ℝ) + ν ≠ 0 := hν (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hB_succ : B (k + 1) = ((k : ℝ) - (N : ℝ)) * ((k : ℝ) + ν - (N : ℝ)) *
        trigHypergeomWeight (N + 1) k ν * Real.cos ((-(N : ℝ) + ν + 2 * (k : ℝ) + 2) * θ) := by
      dsimp only [B]
      rw [trigHypergeomWeight_succ (N + 1) k ν,
        show (-(N : ℝ) + ν + 2 * ((k + 1 : ℕ) : ℝ)) * θ =
          (-(N : ℝ) + ν + 2 * (k : ℝ) + 2) * θ by push_cast; ring]
      field_simp [hk1_ne, hk1_ν]; push_cast; ring
    have htrig : Real.cos ((-(N : ℝ) + ν + 2 * (k : ℝ)) * θ) -
          Real.cos ((-(N : ℝ) + ν + 2 * (k : ℝ) + 2) * θ) =
        2 * Real.sin θ * Real.sin ((1 - (N : ℝ) + ν + 2 * (k : ℝ)) * θ) := by
      rw [show (-(N : ℝ) + ν + 2 * (k : ℝ)) * θ =
          (1 - (N : ℝ) + ν + 2 * (k : ℝ)) * θ - θ by ring,
        show (-(N : ℝ) + ν + 2 * (k : ℝ) + 2) * θ =
          (1 - (N : ℝ) + ν + 2 * (k : ℝ)) * θ + θ by ring, Real.cos_sub, Real.cos_add]; ring
    rw [show (1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (k : ℝ)) =
      -(N : ℝ) + ν + 2 * (k : ℝ) by push_cast; ring, hB_succ]
    dsimp only [B]; push_cast
    linear_combination (Real.cos ((-(N : ℝ) + ν + 2 * (k : ℝ)) * θ) -
        Real.cos ((-(N : ℝ) + ν + 2 * (k : ℝ) + 2) * θ)) * trigHypergeomWeight_succ_left N k hν_k -
      (N : ℝ) * (ν - (N : ℝ)) * trigHypergeomWeight N k ν * htrig
  have hsum := sum_congr rfl hterm
  rw [sum_sub_distrib, sum_range_sub B, show B 0 = 0 by dsimp only [B]; simp, sub_zero,
    ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  rw [trigHypergeomSum_def, sum_range_succ, mul_add, ← hsum]
  dsimp only [B]
  rw [show (1 - ((N + 1 : ℕ) : ℝ) + ν + 2 * (N : ℝ)) =
    -(N : ℝ) + ν + 2 * (N : ℝ) by push_cast; ring]; ring
private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (c : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval c = c * (ascPochhammer ℝ n).eval (c + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
private lemma ascPochhammer_eval_ne_zero_real {c : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hkc⟩; exact hc k (by linarith)
private lemma mul_succ_hypergeomCoeff_real (a b : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    ((n : ℝ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_real,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_inv, mul_inv]; field_simp [hc, hn1]
private lemma hypergeomCoeff_c_shift (a b : ℝ) {c : ℝ}
    (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b (c + 1) n +
        ((n : ℝ) / c) * ordinaryHypergeometricCoefficient a b (c + 1) n =
      ordinaryHypergeometricCoefficient a b c n := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hcn : (ascPochhammer ℝ n).eval c ≠ 0 := ascPochhammer_eval_ne_zero_real hc n
  have hcn1 : (ascPochhammer ℝ n).eval (c + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_real
      (fun k => by simpa [add_assoc, add_comm (1 : ℝ)] using hc (k + 1)) n
  have hpoch : c * (ascPochhammer ℝ n).eval (c + 1) =
      (ascPochhammer ℝ n).eval c * (c + (n : ℝ)) := by
    rw [← eval_ascPochhammer_succ_left_real, ascPochhammer_succ_eval]
  simp only [ordinaryHypergeometricCoefficient]
  have hinv : ((ascPochhammer ℝ n).eval (c + 1))⁻¹ * (1 + (n : ℝ) / c) =
      ((ascPochhammer ℝ n).eval c)⁻¹ := by field_simp [hc0, hcn, hcn1]; linarith
  linear_combination (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
    (ascPochhammer ℝ n).eval b * hinv
private lemma ordinaryHypergeometric_contiguous_c (a b : ℝ) {c z : ℝ}
    (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (hz : |z| < 1) :
    ₂F₁ a b (c + 1) z + a * b / (c * (c + 1)) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z =
      ₂F₁ a b c z := by
  have hz' : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : c + 1 ≠ 0 := by simpa using hc 1
  have hs1 := hasSum_ordinaryHypergeometric a b (c + 1) hz'
  have hs2 : HasSum (fun n : ℕ =>
      ((n : ℝ) / c) * ordinaryHypergeometricCoefficient a b (c + 1) n * z ^ n)
      (a * b / (c * (c + 1)) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_div, zero_mul, sub_zero]
    refine ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 2) hz').mul_left
      (a * b / (c * (c + 1)) * z)).congr_fun fun k => ?_
    have hm := mul_succ_hypergeomCoeff_real a b hc1 k
    rw [show c + 1 + 1 = c + 2 by ring] at hm
    calc (((k + 1 : ℕ) : ℝ) / c) * ordinaryHypergeometricCoefficient a b (c + 1) (k + 1) *
          z ^ (k + 1)
        = (z / c) * (((k : ℝ) + 1) * ordinaryHypergeometricCoefficient a b (c + 1) (k + 1)) *
            z ^ k := by rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
      _ = _ := by rw [hm]; field_simp [hc0, hc1]
  refine (hs1.add hs2).unique ((hasSum_ordinaryHypergeometric a b c hz').congr_fun fun n => ?_)
  rw [← add_mul, hypergeomCoeff_c_shift a b hc n]
private def hypergeomTrigG (n : ℕ) (ν θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (2 * n - 1) *
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) ((n : ℝ) + 1 / 2) (Real.sin (θ / 2) ^ 2)
private lemma sin_half_sq_lt_one {θ : ℝ} (hθ : |θ| < π) : |Real.sin (θ / 2) ^ 2| < 1 := by
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hθ).1], by linarith [(abs_lt.mp hθ).2]⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_pos_of_pos hcos]
private lemma hasDerivAt_sin_half (θ : ℝ) :
    HasDerivAt (fun t => Real.sin (t / 2)) ((1 / 2 : ℝ) * Real.cos (θ / 2)) θ := by
  simpa [div_eq_inv_mul] using hasDerivAt_sin_mul (1 / 2 : ℝ) θ
private lemma hasDerivAt_cos_half (θ : ℝ) :
    HasDerivAt (fun t => Real.cos (t / 2)) (-(1 / 2 : ℝ) * Real.sin (θ / 2)) θ := by
  simpa [div_eq_inv_mul] using hasDerivAt_cos_mul (1 / 2 : ℝ) θ
private lemma hasDerivAt_sin_half_sq (θ : ℝ) :
    HasDerivAt (fun t => Real.sin (t / 2) ^ 2) (Real.sin (θ / 2) * Real.cos (θ / 2)) θ :=
  ((hasDerivAt_sin_half θ).pow 2).congr_deriv (by ring)
private lemma hasDerivAt_hypergeomTrigG_succ {N : ℕ} (hN : 1 ≤ N) (ν : ℝ) {θ : ℝ} (hθ : |θ| < π) :
    HasDerivAt (hypergeomTrigG (N + 1) ν)
      (((2 * (N : ℝ) + 1) / 4) * Real.sin θ * hypergeomTrigG N ν θ) θ := by
  set a := 1 / 2 + ν; set b := 1 / 2 - ν; set c := (N : ℝ) + 1 / 2
  have hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0 := fun k => by dsimp only [c]; positivity
  have hc1 : ∀ k : ℕ, (c + 1) + (k : ℝ) ≠ 0 := fun k => by dsimp only [c]; positivity
  have hz : |Real.sin (θ / 2) ^ 2| < 1 := sin_half_sq_lt_one hθ
  have hz' : ‖Real.sin (θ / 2) ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hd_pow : HasDerivAt (fun t => Real.sin (t / 2) ^ (2 * (N + 1) - 1))
      ((2 * (N : ℝ) + 1) * Real.sin (θ / 2) ^ (2 * N) * ((1 / 2 : ℝ) * Real.cos (θ / 2))) θ := by
    rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
    exact ((hasDerivAt_sin_half θ).pow (2 * N + 1)).congr_deriv (by push_cast; ring)
  have hd_hg : HasDerivAt
      (fun t => ₂F₁ a b (((N + 1 : ℕ) : ℝ) + 1 / 2) (Real.sin (t / 2) ^ 2))
      ((a * b / (c + 1) * ₂F₁ (a + 1) (b + 1) (c + 2) (Real.sin (θ / 2) ^ 2)) *
        (Real.sin (θ / 2) * Real.cos (θ / 2))) θ := by
    rw [show ((N + 1 : ℕ) : ℝ) + 1 / 2 = c + 1 by dsimp only [c]; push_cast; ring]
    have h := (hasDerivAt_ordinaryHypergeometric a b hc1 hz').comp θ (hasDerivAt_sin_half_sq θ)
    rwa [show c + 1 + 1 = c + 2 by ring] at h
  refine (hd_pow.mul hd_hg).congr_deriv ?_
  have hcont := ordinaryHypergeometric_contiguous_c a b hc hz
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h2
  have hpow1 : Real.sin (θ / 2) ^ (2 * N) =
      Real.sin (θ / 2) ^ (2 * N - 1) * Real.sin (θ / 2) := by
    rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
  have hpow2 : Real.sin (θ / 2) ^ (2 * (N + 1) - 1) =
      Real.sin (θ / 2) ^ (2 * N - 1) * Real.sin (θ / 2) ^ 2 := by
    rw [← pow_add, show 2 * N - 1 + 2 = 2 * (N + 1) - 1 by omega]
  have hc_eq : ((N + 1 : ℕ) : ℝ) + 1 / 2 = c + 1 := by dsimp only [c]; push_cast; ring
  have h2N : 2 * (N : ℝ) + 1 = 2 * c := by dsimp only [c]; ring
  have hc0 : c ≠ 0 := by simpa using hc 0
  rw [hc_eq, hpow1, hpow2, hsin, hypergeomTrigG, ← hcont, h2N]
  change 2 * c * (Real.sin (θ / 2) ^ (2 * N - 1) * Real.sin (θ / 2)) *
        (1 / 2 * Real.cos (θ / 2)) * ₂F₁ a b (c + 1) (Real.sin (θ / 2) ^ 2) +
      Real.sin (θ / 2) ^ (2 * N - 1) * Real.sin (θ / 2) ^ 2 *
        (a * b / (c + 1) * ₂F₁ (a + 1) (b + 1) (c + 2) (Real.sin (θ / 2) ^ 2) *
          (Real.sin (θ / 2) * Real.cos (θ / 2))) =
    2 * c / 4 * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * (Real.sin (θ / 2) ^ (2 * N - 1) *
      (₂F₁ a b (c + 1) (Real.sin (θ / 2) ^ 2) + a * b / (c * (c + 1)) * Real.sin (θ / 2) ^ 2 *
        ₂F₁ (a + 1) (b + 1) (c + 2) (Real.sin (θ / 2) ^ 2)))
  field_simp [hc0]; ring
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {θ : ℝ} (hθ : |θ| < π)
    (hd : ∀ t, |t| < π → HasDerivAt f 0 t) : f θ = f 0 := by
  have hpi := Real.pi_pos
  have hsub : ∀ t ∈ Set.uIcc 0 θ, |t| < π := fun t ht => by
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hθ).1], by linarith [(abs_lt.mp hθ).2]⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (hsub t ht)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint; linarith
private def hypergeomTrigG1Deriv (ν θ : ℝ) : ℝ :=
  Real.cos (θ / 2) *
    ((1 / 2 : ℝ) * ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (3 / 2 : ℝ) (Real.sin (θ / 2) ^ 2) +
      Real.sin (θ / 2) ^ 2 * (((1 / 2 + ν) * (1 / 2 - ν) / (3 / 2 : ℝ)) *
        ₂F₁ (1 / 2 + ν + 1) (1 / 2 - ν + 1) (3 / 2 + 1 : ℝ) (Real.sin (θ / 2) ^ 2)))
private lemma hasDerivAt_hypergeomTrigG_one (ν : ℝ) {θ : ℝ} (hθ : |θ| < π) :
    HasDerivAt (hypergeomTrigG 1 ν) (hypergeomTrigG1Deriv ν θ) θ := by
  have hc : ∀ k : ℕ, (3 / 2 : ℝ) + (k : ℝ) ≠ 0 := fun k => by positivity
  have hz' : ‖Real.sin (θ / 2) ^ 2‖ < 1 := by
    simpa [Real.norm_eq_abs] using sin_half_sq_lt_one hθ
  have hfun : hypergeomTrigG 1 ν = fun t =>
      Real.sin (t / 2) * ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (3 / 2 : ℝ) (Real.sin (t / 2) ^ 2) := by
    ext t; simp [hypergeomTrigG]; norm_num
  rw [hfun]
  have hd_hg := (hasDerivAt_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) hc hz').comp θ
    (hasDerivAt_sin_half_sq θ)
  exact ((hasDerivAt_sin_half θ).mul hd_hg).congr_deriv
    (by dsimp only [Function.comp_apply]; unfold hypergeomTrigG1Deriv; ring)
private lemma hasDerivAt_hypergeomTrigG1Deriv (ν : ℝ) {θ : ℝ} (hθ : |θ| < π) :
    HasDerivAt (hypergeomTrigG1Deriv ν) (-ν ^ 2 * hypergeomTrigG 1 ν θ) θ := by
  set a := 1 / 2 + ν; set b := 1 / 2 - ν; set c := (3 / 2 : ℝ); set z := Real.sin (θ / 2) ^ 2
  have hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0 := fun k => by dsimp only [c]; positivity
  have hc1 : ∀ k : ℕ, (c + 1) + (k : ℝ) ≠ 0 := fun k => by dsimp only [c]; positivity
  have hz' : ‖z‖ < 1 := by simpa [Real.norm_eq_abs, z] using sin_half_sq_lt_one hθ
  have hd_F : HasDerivAt (fun t => ₂F₁ a b c (Real.sin (t / 2) ^ 2))
      (deriv (₂F₁ a b c) z * (Real.sin (θ / 2) * Real.cos (θ / 2))) θ := by
    rw [deriv_ordinaryHypergeometric a b hc hz']
    exact (hasDerivAt_ordinaryHypergeometric a b hc hz').comp θ (hasDerivAt_sin_half_sq θ)
  have hd_F' : HasDerivAt
      (fun t => a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) (Real.sin (t / 2) ^ 2))
      (deriv (deriv (₂F₁ a b c)) z * (Real.sin (θ / 2) * Real.cos (θ / 2))) θ := by
    have hd_nhd : deriv (₂F₁ a b c) =ᶠ[𝓝 z]
        fun w => a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℝ) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hz')] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw; exact deriv_ordinaryHypergeometric a b hc hw
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hz').const_mul (a * b / c)).deriv]
    exact (((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hz').comp θ
      (hasDerivAt_sin_half_sq θ)).const_mul (a * b / c)).congr_deriv (by ring)
  refine ((hasDerivAt_cos_half θ).mul
    ((hd_F.const_mul (1 / 2 : ℝ)).add ((hasDerivAt_sin_half_sq θ).mul hd_F'))).congr_deriv ?_
  have hode := ordinaryHypergeometric_ode a b hc hz'
  have hsc : Real.cos (θ / 2) ^ 2 = 1 - z := by
    dsimp only [z]; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hF'_eq : a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) z = deriv (₂F₁ a b c) z :=
    (deriv_ordinaryHypergeometric a b hc hz').symm
  have hG1 : hypergeomTrigG 1 ν θ = Real.sin (θ / 2) * ₂F₁ a b c z := by
    dsimp only [hypergeomTrigG, a, b, c, z]; norm_num
  dsimp only [Pi.add_apply, Pi.mul_apply]; change -(1 / 2 : ℝ) * Real.sin (θ / 2) *
      ((1 / 2 : ℝ) * ₂F₁ a b c z + z * (a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) z)) +
    Real.cos (θ / 2) *
      ((1 / 2 : ℝ) * (deriv (₂F₁ a b c) z * (Real.sin (θ / 2) * Real.cos (θ / 2))) +
        (Real.sin (θ / 2) * Real.cos (θ / 2) * (a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) z) +
          z * (deriv (deriv (₂F₁ a b c)) z * (Real.sin (θ / 2) * Real.cos (θ / 2))))) =
    -ν ^ 2 * hypergeomTrigG 1 ν θ
  rw [hF'_eq, hG1]; dsimp only [a, b, c] at hode ⊢
  linear_combination Real.sin (θ / 2) * hode +
    (Real.sin (θ / 2) * ((3 / 2 : ℝ) * deriv (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (3 / 2)) z +
      z * deriv (deriv (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (3 / 2))) z)) * hsc
private lemma hypergeomTrigG_one (ν : ℝ) {θ : ℝ} (hθ : |θ| < π) :
    ν * hypergeomTrigG 1 ν θ = (1 / 2 : ℝ) * Real.sin (ν * θ) := by
  let W : ℝ → ℝ := fun t => (hypergeomTrigG1Deriv ν t - (1 / 2 : ℝ) * Real.cos (ν * t)) ^ 2 +
    (ν * hypergeomTrigG 1 ν t - (1 / 2 : ℝ) * Real.sin (ν * t)) ^ 2
  have hW_deriv : ∀ t, |t| < π → HasDerivAt W 0 t := fun t ht =>
    ((((hasDerivAt_hypergeomTrigG1Deriv ν ht).sub
      ((hasDerivAt_cos_mul ν t).const_mul (1 / 2 : ℝ))).pow 2).add
      ((((hasDerivAt_hypergeomTrigG_one ν ht).const_mul ν).sub
        ((hasDerivAt_sin_mul ν t).const_mul (1 / 2 : ℝ))).pow 2)).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring)
  have hW_eq : W θ = 0 := by
    rw [eq_of_hasDerivAt_zero hθ hW_deriv]; dsimp only [W, hypergeomTrigG1Deriv, hypergeomTrigG]
    simp
  have hsq : (ν * hypergeomTrigG 1 ν θ - (1 / 2 : ℝ) * Real.sin (ν * θ)) ^ 2 ≤ 0 := by
    dsimp only [W] at hW_eq
    linarith [sq_nonneg (hypergeomTrigG1Deriv ν θ - (1 / 2 : ℝ) * Real.cos (ν * θ))]
  linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
private lemma hypergeomTrigG_eq_trigHypergeomSum {n : ℕ} (hn : 1 ≤ n) {ν θ : ℝ}
    (hθ : |θ| < π) (hνp : ∀ p < n, ν - (p : ℝ) ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    hypergeomTrigG n ν θ =
      ((∏ p ∈ range n, (2 * (p : ℝ) + 1) / (ν - (p : ℝ))) / (2 : ℝ) ^ (3 * n - 2)) *
        trigHypergeomSum n ν θ := by
  induction n generalizing θ with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hn with h1 | hN
    · obtain rfl : N = 0 := by omega
      have hν0 : ν ≠ 0 := by simpa using hνp 0 (by omega)
      simp only [range_one, prod_singleton, Nat.cast_zero, mul_zero, zero_add, sub_zero,
        Nat.mul_one, trigHypergeomSum_def, sum_singleton, trigHypergeomWeight_zero,
        add_zero, one_mul]
      apply mul_left_cancel₀ hν0; rw [hypergeomTrigG_one ν hθ]; norm_num; field_simp [hν0]
    · have hN1 : 1 ≤ N := Nat.lt_succ_iff.mp hN
      have hνp_N : ∀ p < N, ν - (p : ℝ) ≠ 0 := fun p hp => hνp p (by omega)
      have hνq_N : ∀ q ∈ Icc 1 (N - 1), (q : ℝ) + ν ≠ 0 :=
        fun q hq => hνq q (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, le_trans (mem_Icc.mp hq).2 (by omega)⟩)
      have hνN : ν - (N : ℝ) ≠ 0 := hνp N (by omega)
      set C_N := (∏ p ∈ range N, (2 * (p : ℝ) + 1) / (ν - (p : ℝ))) / (2 : ℝ) ^ (3 * N - 2)
      set C_succ :=
        (∏ p ∈ range (N + 1), (2 * (p : ℝ) + 1) / (ν - (p : ℝ))) / (2 : ℝ) ^ (3 * (N + 1) - 2)
      have hC_rel : C_succ * (2 * (ν - ((N + 1 : ℕ) : ℝ) + 1)) =
          ((2 * (N : ℝ) + 1) / 4) * C_N := by
        dsimp only [C_succ, C_N]
        rw [prod_range_succ, show 3 * (N + 1) - 2 = (3 * N - 2) + 3 by omega, pow_add]; push_cast
        have h2pow : (2 : ℝ) ^ (3 * N - 2) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp [hνN, h2pow]; ring
      let D : ℝ → ℝ := fun t => hypergeomTrigG (N + 1) ν t - C_succ * trigHypergeomSum (N + 1) ν t
      have hD_deriv : ∀ t, |t| < π → HasDerivAt D 0 t := fun t ht => by
        refine ((hasDerivAt_hypergeomTrigG_succ hN1 ν ht).sub
          ((hasDerivAt_trigHypergeomSum (by omega : 2 ≤ N + 1) hνq t).const_mul C_succ)).congr_deriv
          ?_
        rw [ih hN1 ht hνp_N hνq_N]
        change (2 * (N : ℝ) + 1) / 4 * Real.sin t * (C_N * trigHypergeomSum N ν t) -
          C_succ * (2 * (ν - ((N + 1 : ℕ) : ℝ) + 1) * Real.sin t * trigHypergeomSum N ν t) = 0
        linear_combination (Real.sin t * trigHypergeomSum N ν t) * hC_rel.symm
      have hD0 : D 0 = 0 := by
        dsimp only [D, hypergeomTrigG, trigHypergeomSum]
        simp [zero_pow (by omega : 2 * (N + 1) - 1 ≠ 0)]
      have hD_eq : D θ = 0 := by rw [eq_of_hasDerivAt_zero hθ hD_deriv, hD0]
      dsimp only [D] at hD_eq; linarith

/-- **Section 5, Eq. (62)**: Closed trigonometric expansion for
${}_2F_1\left(\frac{1}{2}+\nu, \frac{1}{2}-\nu; n+\frac{1}{2}; \sin^2(\theta/2)\right)$ for
$n \ge 1$ and $0 < |\theta| < \pi$. -/
theorem ordinaryHypergeometric_sin_half_sq {n : ℕ} (hn : 1 ≤ n) {ν θ : ℝ}
    (hθ : |θ| < π) (hθ0 : θ ≠ 0) (hνp : ∀ p < n, ν - (p : ℝ) ≠ 0)
    (hνq : ∀ q ∈ Icc 1 (n - 1), (q : ℝ) + ν ≠ 0) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) ((n : ℝ) + 1 / 2) (Real.sin (θ / 2) ^ 2) =
      ((∏ p ∈ range n, (2 * (p : ℝ) + 1) / (ν - (p : ℝ))) /
          ((2 : ℝ) ^ (3 * n - 2) * Real.sin (θ / 2) ^ (2 * n - 1))) *
        ∑ k ∈ range n,
          (∏ q ∈ Icc 1 k, (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + ν - (n : ℝ))) /
              ((q : ℝ) * ((q : ℝ) + ν))) *
            Real.sin ((1 - (n : ℝ) + ν + 2 * (k : ℝ)) * θ) := by
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    intro h0; rw [Real.sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
    have hpi : 0 < π := Real.pi_pos
    have hlt1 : -(1 : ℝ) < (k : ℝ) := by
      have : -(π / 2) < (k : ℝ) * π := by linarith [(abs_lt.mp hθ).1]
      nlinarith
    have hlt2 : (k : ℝ) < 1 := by
      have : (k : ℝ) * π < π / 2 := by linarith [(abs_lt.mp hθ).2]
      nlinarith
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hlt2
    obtain rfl : k = 0 := by omega
    exact hθ0 (by linarith)
  have hpow_ne : Real.sin (θ / 2) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ hsin_ne
  have hG := hypergeomTrigG_eq_trigHypergeomSum hn hθ hνp hνq
  rw [trigHypergeomSum_def] at hG; simp_rw [trigHypergeomWeight_def] at hG
  calc ₂F₁ (1 / 2 + ν) (1 / 2 - ν) ((n : ℝ) + 1 / 2) (Real.sin (θ / 2) ^ 2)
      = hypergeomTrigG n ν θ / Real.sin (θ / 2) ^ (2 * n - 1) := by
        rw [hypergeomTrigG, mul_div_cancel_left₀ _ hpow_ne]
    _ = _ := by rw [hG, mul_div_right_comm, div_div]

/-- **Section 5, Eq. (63a) (L583)**: Explicit trigonometric formula for
${}_2F_1(1/2+\nu, 1/2-\nu; 3/2; \sin^2(\theta/2))$ ($n = 1$). -/
theorem ordinaryHypergeometric_three_halves_sin_half_sq {ν θ : ℝ}
    (hθ : |θ| < π) (hθ0 : θ ≠ 0) (hν0 : ν ≠ 0) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (3 / 2 : ℝ) (Real.sin (θ / 2) ^ 2) =
      Real.sin (ν * θ) / (2 * ν * Real.sin (θ / 2)) := by
  have h := ordinaryHypergeometric_sin_half_sq (n := 1) (ν := ν) le_rfl hθ hθ0
    (fun p hp => by
      obtain rfl : p = 0 := by omega
      simpa using hν0)
    (fun q hq => by simp at hq)
  rw [show ((1 : ℕ) : ℝ) + 1 / 2 = (3 / 2 : ℝ) by norm_num] at h; rw [h]
  simp only [range_one, prod_singleton, Nat.cast_zero, mul_zero, zero_add, sub_zero, Nat.mul_one,
    sum_singleton, Icc_eq_empty (by omega : ¬1 ≤ 0), prod_empty, Nat.cast_one, sub_self, one_mul]
  norm_num; ring

/-- **Section 5, Eq. (63b) (L584)**: Explicit trigonometric formula for
${}_2F_1(1/2+\nu, 1/2-\nu; 5/2; \sin^2(\theta/2))$ ($n = 2$). -/
theorem ordinaryHypergeometric_five_halves_sin_half_sq {ν θ : ℝ}
    (hθ : |θ| < π) (hθ0 : θ ≠ 0) (hν0 : ν ≠ 0) (hν1 : ν - 1 ≠ 0) (hν_add1 : ν + 1 ≠ 0) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (5 / 2 : ℝ) (Real.sin (θ / 2) ^ 2) =
      (3 / (16 * ν * Real.sin (θ / 2) ^ 3)) *
        (Real.sin ((ν - 1) * θ) / (ν - 1) - Real.sin ((ν + 1) * θ) / (ν + 1)) := by
  have h := ordinaryHypergeometric_sin_half_sq (n := 2) (ν := ν) (by omega) hθ hθ0
    (fun p hp => by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · simpa using hν0
      · simpa using hν1)
    (fun q hq => by
      obtain rfl : q = 1 := by rw [mem_Icc] at hq; omega
      intro h0; exact hν_add1 (by push_cast at h0; linarith))
  rw [show ((2 : ℕ) : ℝ) + 1 / 2 = (5 / 2 : ℝ) by norm_num] at h
  rw [h, show range 2 = {0, 1} by rfl, prod_insert (by simp), prod_singleton,
    sum_insert (by simp), sum_singleton, Icc_eq_empty (by omega : ¬1 ≤ 0), prod_empty,
    Icc_self, prod_singleton]; push_cast
  have hν_add1' : 1 + ν ≠ 0 := fun h0 => hν_add1 (by linarith)
  field_simp [hν0, hν1, hν_add1, hν_add1']; ring_nf

/-- **Section 5, Eq. (63c) (L585)**: Explicit trigonometric formula for
${}_2F_1(1/2+\nu, 1/2-\nu; 7/2; \sin^2(\theta/2))$ ($n = 3$). -/
theorem ordinaryHypergeometric_seven_halves_sin_half_sq {ν θ : ℝ}
    (hθ : |θ| < π) (hθ0 : θ ≠ 0) (hν0 : ν ≠ 0)
    (hν1 : ν - 1 ≠ 0) (hν2 : ν - 2 ≠ 0) (hν_add1 : ν + 1 ≠ 0) (hν_add2 : ν + 2 ≠ 0) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (7 / 2 : ℝ) (Real.sin (θ / 2) ^ 2) =
      (15 / (128 * ν * Real.sin (θ / 2) ^ 5)) *
        (Real.sin ((ν - 2) * θ) / ((ν - 2) * (ν - 1)) -
          2 * Real.sin (ν * θ) / ((ν - 1) * (ν + 1)) +
          Real.sin ((ν + 2) * θ) / ((ν + 1) * (ν + 2))) := by
  have h := ordinaryHypergeometric_sin_half_sq (n := 3) (ν := ν) (by omega) hθ hθ0
    (fun p hp => by
      rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
      · simpa using hν0
      · simpa using hν1
      · simpa using hν2)
    (fun q hq => by
      rw [mem_Icc] at hq
      rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
      · intro h0; exact hν_add1 (by push_cast at h0; linarith)
      · intro h0; exact hν_add2 (by push_cast at h0; linarith))
  rw [show ((3 : ℕ) : ℝ) + 1 / 2 = (7 / 2 : ℝ) by norm_num] at h
  rw [h, show range 3 = {0, 1, 2} by rfl, prod_insert (by simp), prod_insert (by simp),
    prod_singleton, sum_insert (by simp), sum_insert (by simp), sum_singleton,
    Icc_eq_empty (by omega : ¬1 ≤ 0), prod_empty, Icc_self, prod_singleton,
    show Icc 1 2 = {1, 2} by rfl, prod_insert (by simp), prod_singleton]; push_cast
  have hν_add1' : 1 + ν ≠ 0 := fun h0 => hν_add1 (by linarith)
  have hν_add2' : 2 + ν ≠ 0 := fun h0 => hν_add2 (by linarith)
  field_simp [hν0, hν1, hν2, hν_add1, hν_add2, hν_add1', hν_add2']; ring_nf

end Papers.arxiv_2406_19359
end
end
