module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Incomplete-Gamma Riemann-Sum Limit and Poisson Tail Asymptotics

This module formalizes the incomplete-Gamma Poisson-weighted Riemann-sum limit and companion tail
identities from Appendix S3 of Carles Barril, Àngel Calsina, and József Z. Farkas, *A stochastic
population model with hierarchic size-structure* (`arXiv:2404.14035`), under standard Lean axioms.
For every $G : \mathbb{R} \to \mathbb{R}$ bounded on $[0, \infty)$ and Riemann integrable on
$[0, 1]$ (without monotonicity),
$$
\lim_{x \to \infty} \frac{1}{x} \sum_{m = 0}^{\infty}
  G\!\left(\frac{m}{x}\right) \frac{\gamma(m + 1, x)}{m!} = \int_0^1 G(y)\, \mathrm{d}y.
$$

## Main declarations

- `gammaPoissonSum`, `gammaPoissonSum_def`, `gammaPoissonSum_apply`: Poisson-weighted incomplete
  Gamma sum $\frac{1}{x} \sum_{m=0}^{\infty} G(m / x) \gamma(m + 1, x) / m!$.
- `hasSum_lowerIncompleteGamma_div_factorial`, `tsum_lowerIncompleteGamma_div_factorial`,
  `one_div_mul_tsum_lowerIncompleteGamma_div_factorial`,
  `tendsto_nat_one_div_mul_tsum_lowerIncompleteGamma_div_factorial`,
  `summable_mul_lowerIncompleteGamma_div_factorial`: total-mass identity and summability.
- `sum_range_upperIncompleteGamma_div_factorial`, `tsum_from_lowerIncompleteGamma_div_factorial`,
  `tendsto_exp_neg_mul_pow_div_factorial_zero`, `tendsto_sum_range_upperIncompleteGamma_tail`,
  `tendsto_tsum_from_lowerIncompleteGamma_tail`: exact integer-$k$ tail identities and Stirling
  decay $e^{-k} k^k / k! \to 0$.
- `sum_range_floor_succ_upperIncompleteGamma_div_factorial_le`,
  `tsum_from_floor_succ_lowerIncompleteGamma_div_factorial_le`,
  `tendsto_gammaPoissonSum_sub_riemannSum`, `tendsto_riemannSum_range_floor_succ`: continuous-$x$
  truncation bounds at $K = \lfloor x \rfloor + 1$ and uniform-grid Riemann-sum convergence.
- `tendsto_gammaPoissonSum`, `tendsto_gammaPoissonSum_apply`,
  `tendsto_gammaPoissonSum_boxIntegral`, `tendsto_gammaPoissonSum_of_antitoneOn`,
  `tendsto_gammaPoissonSum_of_continuousOn`, `tendsto_gammaPoissonSum_one_div_one_add`,
  `tendsto_gammaPoissonSum_indicator_Ico_quarter`: main limit theorems and benchmarks.

## Source correspondence

In `new-arxive-BCF-stochastic.tex`, Appendix S3
(`\label{AppendixAuxProp}`):

- `\label{propRiemanLimit}`: `gammaPoissonSum`, `tendsto_gammaPoissonSum`,
  `tendsto_gammaPoissonSum_apply`, `tendsto_gammaPoissonSum_boxIntegral`,
  `tendsto_gammaPoissonSum_of_antitoneOn`, `tendsto_gammaPoissonSum_of_continuousOn`,
  `tendsto_gammaPoissonSum_one_div_one_add`, `tendsto_gammaPoissonSum_indicator_Ico_quarter`.
- `\label{limitTails0}`: `hasSum_lowerIncompleteGamma_div_factorial`,
  `tsum_lowerIncompleteGamma_div_factorial`, `one_div_mul_tsum_lowerIncompleteGamma_div_factorial`,
  `tendsto_nat_one_div_mul_tsum_lowerIncompleteGamma_div_factorial`,
  `summable_mul_lowerIncompleteGamma_div_factorial`, `sum_range_upperIncompleteGamma_div_factorial`,
  `tsum_from_lowerIncompleteGamma_div_factorial`, `tendsto_exp_neg_mul_pow_div_factorial_zero`,
  `tendsto_sum_range_upperIncompleteGamma_tail`, `tendsto_tsum_from_lowerIncompleteGamma_tail`,
  `sum_range_floor_succ_upperIncompleteGamma_div_factorial_le`,
  `tsum_from_floor_succ_lowerIncompleteGamma_div_factorial_le`,
  `tendsto_gammaPoissonSum_sub_riemannSum`, `tendsto_riemannSum_range_floor_succ`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Finset
open scoped Topology Interval

namespace Papers.arxiv_2404_14035

/-! ### Core definition -/

/-- The incomplete-Gamma Poisson-weighted Riemann sum
`(1 / x) * ∑' m : ℕ, G (m / x) * (γ(m + 1, x) / m!)` (`γ = TauCeti.lowerIncompleteGamma`). -/
def gammaPoissonSum (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / x) * ∑' m : ℕ,
    G ((m : ℝ) / x) * (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ))

/-- Function-level unfolding lemma for `Papers.«arxiv-2404.14035».gammaPoissonSum`. -/
theorem gammaPoissonSum_def (G : ℝ → ℝ) :
    gammaPoissonSum G = fun x : ℝ ↦ (1 / x) * ∑' m : ℕ,
      G ((m : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) := by rfl

@[simp, grind =]
theorem gammaPoissonSum_apply (G : ℝ → ℝ) (x : ℝ) :
    gammaPoissonSum G x = (1 / x) * ∑' m : ℕ,
      G ((m : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) := by rfl

/-! ### Exponential partial sums and total-mass identity -/

private def expPartialSum (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)

private lemma lower_div_add_upper_div_eq_one (m : ℕ) (x : ℝ) :
    TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) +
      Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← add_div, Real.lowerIncompleteGamma_add_upperIncompleteGamma hm_pos x,
    Real.Gamma_nat_eq_factorial, div_self hfac_ne]

private lemma upper_div_factorial_eq_exp_mul_sum (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) =
      Real.exp (-x) * expPartialSum (m + 1) x := by
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h := Real.upperIncompleteGamma_nat_add_one m hx
  rw [Nat.cast_succ] at h; rw [h, mul_assoc, mul_div_cancel_left₀ _ hfac_ne, expPartialSum]

private lemma sum_range_expPartialSum (N : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range (N + 1), expPartialSum (m + 1) x =
      ((N : ℝ) + 1) * expPartialSum (N + 1) x - x * expPartialSum N x := by
  induction N with
  | zero => simp [expPartialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hS1 : expPartialSum (n + 2) x =
        expPartialSum (n + 1) x + x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      simp [expPartialSum, Finset.sum_range_succ]
    have hS0 : x * expPartialSum (n + 1) x =
        x * expPartialSum n x + x * (x ^ n / (n.factorial : ℝ)) := by
      simp [expPartialSum, Finset.sum_range_succ, mul_add]
    have hterm : ((n : ℝ) + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        x * (x ^ n / (n.factorial : ℝ)) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']; field_simp [hn1]
    rw [hS1, Nat.cast_succ]; linarith [show ((n : ℝ) + 1 + 1) *
      (expPartialSum (n + 1) x + x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      ((n : ℝ) + 2) * expPartialSum (n + 1) x +
      ((n : ℝ) + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) +
      x ^ (n + 1) / ((n + 1).factorial : ℝ) by ring]

private lemma sum_range_upper_div_factorial_eq (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ Finset.range (N + 1), Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) =
      (((N : ℝ) + 1) - x) * (Real.exp (-x) * expPartialSum (N + 1) x) +
        Real.exp (-x) * x ^ (N + 1) / (N.factorial : ℝ) := by
  have hcongr : ∑ m ∈ Finset.range (N + 1),
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) =
      Real.exp (-x) * ∑ m ∈ Finset.range (N + 1), expPartialSum (m + 1) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ upper_div_factorial_eq_exp_mul_sum m hx
  rw [hcongr, sum_range_expPartialSum, show expPartialSum (N + 1) x =
    expPartialSum N x + x ^ N / (N.factorial : ℝ) by simp [expPartialSum, Finset.sum_range_succ],
    pow_succ']; ring

private lemma mul_lowerIncompleteGamma_succ_div_factorial_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((n : ℝ) + 2) *
        (TauCeti.lowerIncompleteGamma (((n + 1 : ℕ) : ℝ) + 1) x / ((n + 1).factorial : ℝ)) ≤
      2 * x ^ 2 * (x ^ n / (n.factorial : ℝ)) := by
  have hp : (-1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hint_le : TauCeti.lowerIncompleteGamma (((n + 1 : ℕ) : ℝ) + 1) x ≤ x ^ (n + 2) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
    have hint := TauCeti.intervalIntegrable_rpow_mul_exp_neg hp 0 x
    have hmono : ∫ t in (0 : ℝ)..x, t ^ ((((n + 1 : ℕ) : ℝ) + 1) - 1) * Real.exp (-t) ≤
        ∫ _ in (0 : ℝ)..x, x ^ (n + 1) := by
      refine intervalIntegral.integral_mono_on hx hint intervalIntegrable_const fun t ht ↦ ?_
      rw [add_sub_cancel_right, Real.rpow_natCast]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      exact (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg ht.1 _)).trans
        (by simpa only [mul_one] using pow_le_pow_left₀ ht.1 ht.2 (n + 1))
    simpa [intervalIntegral.integral_const, smul_eq_mul, pow_succ'] using hmono
  have hstep1 : ((n : ℝ) + 2) *
        (TauCeti.lowerIncompleteGamma (((n + 1 : ℕ) : ℝ) + 1) x / ((n + 1).factorial : ℝ)) ≤
      ((n : ℝ) + 2) * (x ^ (n + 2) / ((n + 1).factorial : ℝ)) := by gcongr
  have hrew : ((n : ℝ) + 2) * (x ^ (n + 2) / ((n + 1).factorial : ℝ)) =
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (x ^ 2 * (x ^ n / (n.factorial : ℝ))) := by
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show x ^ (n + 2) = x ^ 2 * x ^ n by ring]; field_simp [hn1]
  have hrat : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [hrew] at hstep1
  exact hstep1.trans ((mul_le_mul_of_nonneg_right hrat (by positivity)).trans_eq (by ring))

/-- Exact series identity: for every `x ≥ 0`, `∑' m : ℕ, γ(m + 1, x) / m!` converges to `x`. -/
theorem hasSum_lowerIncompleteGamma_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun m : ℕ ↦ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) x := by
  let γTerm (m : ℕ) : ℝ := TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)
  let ΓTerm (m : ℕ) : ℝ := Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)
  have hnn (m : ℕ) : 0 ≤ γTerm m :=
    div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (Nat.cast_nonneg _)
  rw [show (fun m : ℕ ↦ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) =
    γTerm from rfl, hasSum_iff_tendsto_nat_of_nonneg hnn, ← Filter.tendsto_add_atTop_iff_nat 2]
  have hident (n : ℕ) : (∑ m ∈ Finset.range (n + 2), γTerm m) =
      ((n : ℝ) + 2) * γTerm (n + 1) + x * Real.exp (-x) * expPartialSum (n + 1) x := by
    have hsub (m : ℕ) : γTerm m = 1 - ΓTerm m :=
      eq_sub_of_add_eq (lower_div_add_upper_div_eq_one m x)
    have hsum1 : (∑ m ∈ Finset.range (n + 2), γTerm m) =
        ((n : ℝ) + 2) - ∑ m ∈ Finset.range (n + 2), ΓTerm m := by
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_ofNat]
    have hlow_top : γTerm (n + 1) = 1 - Real.exp (-x) * expPartialSum (n + 2) x := by
      rw [hsub (n + 1)]; dsimp only [ΓTerm]; rw [upper_div_factorial_eq_exp_mul_sum (n + 1) hx]
    rw [hsum1]; dsimp only [ΓTerm]
    rw [show n + 2 = (n + 1) + 1 from rfl, sum_range_upper_div_factorial_eq (n + 1) hx, hlow_top]
    push_cast; rw [show expPartialSum (n + 2) x = expPartialSum (n + 1) x +
      x ^ (n + 1) / ((n + 1).factorial : ℝ) by simp [expPartialSum, Finset.sum_range_succ],
      pow_succ']; ring
  simp_rw [hident]
  have hlim1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * γTerm (n + 1)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        (Real.summable_pow_div_factorial x).tendsto_atTop_zero.const_mul (2 * x ^ 2))
      (fun n ↦ mul_nonneg (by positivity) (hnn (n + 1)))
      (fun n ↦ mul_lowerIncompleteGamma_succ_div_factorial_le n hx)
  have hlim2 : Tendsto (fun n : ℕ ↦ x * Real.exp (-x) * expPartialSum (n + 1) x)
      atTop (nhds x) := by
    have hExp : HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
      rw [congr_fun Real.exp_eq_exp_ℝ x, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial x).hasSum
    have hS : Tendsto (fun n : ℕ ↦ expPartialSum (n + 1) x) atTop (nhds (Real.exp x)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr ((hasSum_iff_tendsto_nat_of_nonneg
        (fun j ↦ div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _)) (Real.exp x)).mp hExp)
    simpa only [show x * Real.exp (-x) * Real.exp x = x by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] ] using
      hS.const_mul (x * Real.exp (-x))
  simpa only [zero_add] using hlim1.add hlim2

/-- For every `x ≥ 0`, `∑' m : ℕ, γ(m + 1, x) / m! = x`. -/
theorem tsum_lowerIncompleteGamma_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    (∑' m : ℕ, TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) = x :=
  (hasSum_lowerIncompleteGamma_div_factorial hx).tsum_eq

/-- For every `x > 0`, `(1 / x) * ∑' m : ℕ, γ(m + 1, x) / m! = 1`. -/
theorem one_div_mul_tsum_lowerIncompleteGamma_div_factorial {x : ℝ} (hx : 0 < x) :
    (1 / x) * (∑' m : ℕ, TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) = 1 := by
  rw [tsum_lowerIncompleteGamma_div_factorial hx.le, one_div_mul_cancel hx.ne']

/-- Natural-argument total-mass limit: `lim_{k → ∞} (1 / k) * ∑' m : ℕ, γ(m + 1, k) / m! = 1`. -/
theorem tendsto_nat_one_div_mul_tsum_lowerIncompleteGamma_div_factorial :
    Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) *
        ∑' m : ℕ, TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (k : ℝ) / (m.factorial : ℝ))
      atTop (nhds 1) :=
  tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk using
    (one_div_mul_tsum_lowerIncompleteGamma_div_factorial (Nat.cast_pos.mpr hk)).symm)

/-- For any `G : ℝ → ℝ` bounded on `[0, ∞)` and `x > 0`, `m ↦ G (m / x) * (γ(m + 1, x) / m!)` is
absolutely summable. -/
theorem summable_mul_lowerIncompleteGamma_div_factorial {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M) {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℕ ↦
      G ((m : ℝ) / x) * (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) := by
  obtain ⟨M, hM⟩ := hBdd; refine Summable.of_norm_bounded
    ((hasSum_lowerIncompleteGamma_div_factorial hx.le).summable.mul_left (max M 0)) fun m ↦ ?_
  have hγ_nn : 0 ≤ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) :=
    div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ_nn]; exact mul_le_mul_of_nonneg_right
    ((hM ((m : ℝ) / x) (div_nonneg (Nat.cast_nonneg m) hx.le)).trans (le_max_left M 0)) hγ_nn

/-! ### Weighted tail bounds and exact integer-$k$ tail identities -/

private lemma abs_mul_sum_upper_le {G : ℝ → ℝ} {M x : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |G y| ≤ M)
    (hx : 0 < x) (K : ℕ) :
    |(1 / x) * ∑ m ∈ Finset.range K, G ((m : ℝ) / x) *
        (Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ))| ≤
      max M 0 * ((1 / x) * ∑ m ∈ Finset.range K,
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hx), mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ ↦ ?_)) (by positivity)
  have hΓ : 0 ≤ Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) :=
    div_nonneg (Real.upperIncompleteGamma_nonneg _ _) (Nat.cast_nonneg _)
  rw [abs_mul, abs_of_nonneg hΓ]; exact mul_le_mul_of_nonneg_right
    ((hM _ (div_nonneg (Nat.cast_nonneg m) hx.le)).trans (le_max_left M 0)) hΓ

private lemma abs_mul_tsum_from_lower_le {G : ℝ → ℝ} {M x : ℝ} (hM : ∀ y : ℝ, 0 ≤ y → |G y| ≤ M)
    (hx : 0 < x) (K : ℕ) :
    |(1 / x) * ∑' r : ℕ, G (((K + r : ℕ) : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ))| ≤
      max M 0 * ((1 / x) * ∑' r : ℕ,
        TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ)) := by
  let w (r : ℕ) : ℝ :=
    TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ)
  have hw_sum : Summable w := ((summable_nat_add_iff K).mpr
    (hasSum_lowerIncompleteGamma_div_factorial hx.le).summable).congr fun r ↦ by rw [Nat.add_comm]
  have hle (r : ℕ) : ‖G (((K + r : ℕ) : ℝ) / x) * w r‖ ≤ max M 0 * w r := by
    have hw : 0 ≤ w r := div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_right
      ((hM _ (div_nonneg (Nat.cast_nonneg _) hx.le)).trans (le_max_left M 0)) hw
  have hfw : Summable fun r : ℕ ↦ G (((K + r : ℕ) : ℝ) / x) * w r :=
    Summable.of_norm_bounded (hw_sum.mul_left (max M 0)) hle
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hx), mul_left_comm, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hfw.norm).trans
    (hfw.norm.tsum_le_tsum hle (hw_sum.mul_left _))) (by positivity)

/-- Exact closed form for the upper-incomplete-Gamma head sum at positive integers `k ≥ 1`:
`(1 / k) * ∑_{m = 0}^{k - 1} Γ(m + 1, k) / m! = exp (-k) * k ^ (k - 1) / (k - 1)!`. -/
theorem sum_range_upperIncompleteGamma_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ m ∈ Finset.range k,
        Real.upperIncompleteGamma ((m : ℝ) + 1) (k : ℝ) / (m.factorial : ℝ) =
      Real.exp (-(k : ℝ)) * (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsum := sum_range_upper_div_factorial_eq n (x := ((n + 1 : ℕ) : ℝ)) hn_pos.le
  have hcast : ((n : ℝ) + 1) - ((n + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
  rw [hsum, hcast, zero_mul, zero_add, Nat.add_sub_cancel, pow_succ']; field_simp [hn_pos.ne']

private lemma sum_upper_sub_tsum_from_lower (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' r : ℕ, TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ)) =
      (∑ m ∈ Finset.range K,
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) - ((K : ℝ) - x) := by
  have hsplit := (hasSum_lowerIncompleteGamma_div_factorial hx).summable.sum_add_tsum_nat_add K
  rw [tsum_lowerIncompleteGamma_div_factorial hx, show (∑' r : ℕ,
      TauCeti.lowerIncompleteGamma (((r + K : ℕ) : ℝ) + 1) x / ((r + K).factorial : ℝ)) =
    ∑' r : ℕ, TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ) from
    tsum_congr fun r ↦ by rw [Nat.add_comm r K] ] at hsplit
  have hsub (m : ℕ) : TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) =
      1 - Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) :=
    eq_sub_of_add_eq (lower_div_add_upper_div_eq_one m x)
  have hhead : (∑ m ∈ Finset.range K,
        TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) =
      (K : ℝ) - ∑ m ∈ Finset.range K,
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) := by
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  linarith

/-- Exact closed form for the lower-incomplete-Gamma tail sum at positive integers `k ≥ 1`:
`(1 / k) * ∑'_{r = 0}^∞ γ(k + r + 1, k) / (k + r)! = exp (-k) * k ^ k / k!`. -/
theorem tsum_from_lowerIncompleteGamma_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑' r : ℕ,
        TauCeti.lowerIncompleteGamma (((k + r : ℕ) : ℝ) + 1) (k : ℝ) / ((k + r).factorial : ℝ) =
      Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [sum_upper_sub_tsum_from_lower k (Nat.cast_nonneg k), sub_self, sub_zero,
    sum_range_upperIncompleteGamma_div_factorial hk]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp [hn_ne, hfac_ne]

/-- By Stirling's inequality, `exp (-k) * k ^ k / k! → 0` as `k → ∞`. -/
theorem tendsto_exp_neg_mul_pow_div_factorial_zero :
    Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k.factorial : ℝ)) atTop (nhds 0) := by
  have h_inv_sqrt : Tendsto (fun k : ℕ ↦ 1 / Real.sqrt (2 * Real.pi * (k : ℝ))) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop))).congr
      fun _ ↦ (one_div _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_sqrt
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstir := Stirling.le_factorial_stirling k
  rw [div_pow, ← Real.exp_nat_mul, mul_one, show (k : ℝ) ^ k / Real.exp (k : ℝ) =
    Real.exp (-(k : ℝ)) * (k : ℝ) ^ k by rw [Real.exp_neg]; ring] at hstir
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos) (Real.sqrt_pos.mpr (by positivity))]
  linarith

/-- For any `G : ℝ → ℝ` bounded on `[0, ∞)`, the integer-$k$ upper-Gamma head error
`(1 / k) * ∑_{m = 0}^{k - 1} G(m / k) * (Γ(m + 1, k) / m!)` tends to `0` as `k → ∞`. -/
theorem tendsto_sum_range_upperIncompleteGamma_tail {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M) :
    Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ m ∈ Finset.range k, G ((m : ℝ) / (k : ℝ)) *
        (Real.upperIncompleteGamma ((m : ℝ) + 1) (k : ℝ) / (m.factorial : ℝ))) atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hBdd; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_exp_neg_mul_pow_div_factorial_zero.const_mul (max M 0))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h_eq : Real.exp (-(k : ℝ)) * (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) =
      Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [← sum_range_upperIncompleteGamma_div_factorial hk,
      ← tsum_from_lowerIncompleteGamma_div_factorial hk,
      sum_upper_sub_tsum_from_lower k hk_pos.le, sub_self, sub_zero]
  rw [Real.norm_eq_abs]; exact (abs_mul_sum_upper_le hM hk_pos k).trans_eq
    (by rw [sum_range_upperIncompleteGamma_div_factorial hk, h_eq])

/-- For any `G : ℝ → ℝ` bounded on `[0, ∞)`, the integer-$k$ lower-Gamma tail error
`(1 / k) * ∑'_{r = 0}^∞ G((k + r) / k) * (γ(k + r + 1, k) / (k + r)!)` tends to `0` as `k → ∞`. -/
theorem tendsto_tsum_from_lowerIncompleteGamma_tail {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M) :
    Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑' r : ℕ, G (((k + r : ℕ) : ℝ) / (k : ℝ)) *
        (TauCeti.lowerIncompleteGamma (((k + r : ℕ) : ℝ) + 1) (k : ℝ) / ((k + r).factorial : ℝ)))
      atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hBdd; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_exp_neg_mul_pow_div_factorial_zero.const_mul (max M 0))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs]; exact (abs_mul_tsum_from_lower_le hM (Nat.cast_pos.mpr hk) k).trans_eq
    (by rw [tsum_from_lowerIncompleteGamma_div_factorial hk])

/-! ### Continuous-$x$ truncation bounds around `K = ⌊x⌋ + 1` -/

private lemma exp_neg_mul_pow_le_of_nat_le (n : ℕ) {x : ℝ} (hnx : (n : ℝ) ≤ x) :
    Real.exp (-x) * x ^ n ≤ Real.exp (-(n : ℝ)) * (n : ℝ) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, pow_zero, mul_one, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiv : x / (n : ℝ) ≤ Real.exp ((x - (n : ℝ)) / (n : ℝ)) := by
      rw [show x / (n : ℝ) = (x - (n : ℝ)) / (n : ℝ) + 1 by field_simp [hn_pos.ne']; ring]
      exact Real.add_one_le_exp _
    have hpow := pow_le_pow_left₀ (div_nonneg (hn_pos.le.trans hnx) hn_pos.le) hdiv n
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne', Real.exp_sub,
      div_le_div_iff₀ (pow_pos hn_pos n) (Real.exp_pos (n : ℝ))] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (Real.exp_nonneg (-x)) (Real.exp_nonneg (-(n : ℝ))))
    linarith [show Real.exp (-x) * Real.exp (-(n : ℝ)) * (x ^ n * Real.exp (n : ℝ)) =
      Real.exp (-x) * x ^ n by rw [Real.exp_neg (n : ℝ)]; field_simp [(Real.exp_pos (n : ℝ)).ne'],
      show Real.exp (-x) * Real.exp (-(n : ℝ)) * (Real.exp x * (n : ℝ) ^ n) =
      Real.exp (-(n : ℝ)) * (n : ℝ) ^ n by rw [Real.exp_neg x]; field_simp [(Real.exp_pos _).ne'] ]

/-- For every real `x ≥ 1`, the upper-incomplete-Gamma sum up to `⌊x⌋` satisfies
`(1 / x) * ∑_{m = 0}^{⌊x⌋} Γ(m + 1, x) / m! ≤ 1 / x + exp (-⌊x⌋) * ⌊x⌋ ^ ⌊x⌋ / ⌊x⌋!`. -/
theorem sum_range_floor_succ_upperIncompleteGamma_div_factorial_le {x : ℝ} (hx : 1 ≤ x) :
    (1 / x) * ∑ m ∈ Finset.range (Nat.floor x + 1),
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) ≤
      1 / x + Real.exp (-(Nat.floor x : ℝ)) * (Nat.floor x : ℝ) ^ Nat.floor x /
        ((Nat.floor x).factorial : ℝ) := by
  set n : ℕ := Nat.floor x; have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsum := sum_range_upper_div_factorial_eq n hx0.le
  have hQ_le_one : Real.exp (-x) * expPartialSum (n + 1) x ≤ 1 := by
    rw [← upper_div_factorial_eq_exp_mul_sum n hx0.le]
    linarith [lower_div_add_upper_div_eq_one n x, div_nonneg
      (TauCeti.lowerIncompleteGamma_nonneg ((n : ℝ) + 1) x) (Nat.cast_nonneg n.factorial)]
  have hQ_nn : 0 ≤ Real.exp (-x) * expPartialSum (n + 1) x := by
    rw [← upper_div_factorial_eq_exp_mul_sum n hx0.le]
    exact div_nonneg (Real.upperIncompleteGamma_nonneg _ _) (Nat.cast_nonneg _)
  have hfirst : (((n : ℝ) + 1) - x) * (Real.exp (-x) * expPartialSum (n + 1) x) ≤ 1 := by nlinarith
  have hsecond : Real.exp (-x) * x ^ (n + 1) / (n.factorial : ℝ) ≤
      x * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [pow_succ', show Real.exp (-x) * (x * x ^ n) / (n.factorial : ℝ) =
      x * ((Real.exp (-x) * x ^ n) / (n.factorial : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (exp_neg_mul_pow_le_of_nat_le n hnx) (Nat.cast_nonneg _)) hx0.le
  have htot : ∑ m ∈ Finset.range (n + 1),
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) ≤
      1 + x * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ n / (n.factorial : ℝ)) := by linarith
  exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by field_simp [hx0.ne'])

/-- For every real `x > 0`, the lower-incomplete-Gamma tail above `K = ⌊x⌋ + 1` is bounded by the
upper-incomplete-Gamma head sum below `K`. -/
theorem tsum_from_floor_succ_lowerIncompleteGamma_div_factorial_le {x : ℝ} (hx : 0 < x) :
    (1 / x) * ∑' r : ℕ, TauCeti.lowerIncompleteGamma (((Nat.floor x + 1 + r : ℕ) : ℝ) + 1) x /
        ((Nat.floor x + 1 + r).factorial : ℝ) ≤
      (1 / x) * ∑ m ∈ Finset.range (Nat.floor x + 1),
        Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) := by
  have hlt : x < ((Nat.floor x + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
  have hident := sum_upper_sub_tsum_from_lower (Nat.floor x + 1) hx.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For any `G : ℝ → ℝ` bounded on `[0, ∞)`, `gammaPoissonSum G x` minus the uniform Riemann sum
`(1 / x) * ∑_{m = 0}^{⌊x⌋} G(m / x)` tends to `0` as `x → ∞`. -/
theorem tendsto_gammaPoissonSum_sub_riemannSum {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M) :
    Tendsto (fun x : ℝ ↦
      gammaPoissonSum G x - (1 / x) * ∑ m ∈ Finset.range (Nat.floor x + 1), G ((m : ℝ) / x))
      atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hBdd; let B : ℝ := max M 0; have hB0 : 0 ≤ B := le_max_right M 0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hfloor : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  have hmaj : Tendsto (fun x : ℝ ↦ 2 * B * (1 / x +
      Real.exp (-(Nat.floor x : ℝ)) * (Nat.floor x : ℝ) ^ Nat.floor x /
        ((Nat.floor x).factorial : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.congr fun x ↦ (one_div x).symm
    simpa using (h1.add (tendsto_exp_neg_mul_pow_div_factorial_zero.comp hfloor)).const_mul (2 * B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx; set K : ℕ := Nat.floor x + 1
  have hsplit :=
    (summable_mul_lowerIncompleteGamma_div_factorial ⟨M, hM⟩ hx0).sum_add_tsum_nat_add K
  rw [show (∑' r : ℕ, G (((r + K : ℕ) : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma (((r + K : ℕ) : ℝ) + 1) x / ((r + K).factorial : ℝ))) =
      ∑' r : ℕ, G (((K + r : ℕ) : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ)) from
      tsum_congr fun r ↦ by rw [Nat.add_comm r K] ] at hsplit
  let uHead : ℝ := (1 / x) * ∑ m ∈ Finset.range K,
    G ((m : ℝ) / x) * (Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ))
  let lTail : ℝ := (1 / x) * ∑' r : ℕ, G (((K + r : ℕ) : ℝ) / x) *
    (TauCeti.lowerIncompleteGamma (((K + r : ℕ) : ℝ) + 1) x / ((K + r).factorial : ℝ))
  have hhead : (∑ m ∈ Finset.range K, G ((m : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ))) -
      (∑ m ∈ Finset.range K, G ((m : ℝ) / x)) =
      -∑ m ∈ Finset.range K, G ((m : ℝ) / x) *
        (Real.upperIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      linear_combination G ((m : ℝ) / x) * lower_div_add_upper_div_eq_one m x
  have hdiff_eq : gammaPoissonSum G x - (1 / x) * ∑ m ∈ Finset.range K, G ((m : ℝ) / x) =
      -uHead + lTail := by
    rw [gammaPoissonSum_apply, ← hsplit]; dsimp only [uHead, lTail]
    linear_combination (1 / x) * hhead
  rw [Real.norm_eq_abs, hdiff_eq]
  have htri := abs_add_le (-uHead) lTail; rw [abs_neg] at htri
  have hlo_B := mul_le_mul_of_nonneg_left
    (tsum_from_floor_succ_lowerIncompleteGamma_div_factorial_le hx0) hB0
  have hup_B := mul_le_mul_of_nonneg_left
    (sum_range_floor_succ_upperIncompleteGamma_div_factorial_le hx) (show 0 ≤ 2 * B by positivity)
  linarith [abs_mul_sum_upper_le hM hx0 K, abs_mul_tsum_from_lower_le hM hx0 K]

/-! ### Uniform-grid Riemann-sum convergence on `[0, 1]` -/

section UniformGridPartition

private def gridUpper (x : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  if k.1 + 1 < N then ((k.1 + 1 : ℕ) : ℝ) / x else 1

private lemma gridLower_lt_gridUpper {x : ℝ} (hx : 2 ≤ x) (k : Fin (Nat.floor x)) :
    (k.1 : ℝ) / x < gridUpper x (Nat.floor x) k := by
  have hx0 : 0 < x := by linarith
  dsimp only [gridUpper]; split_ifs with hk
  · exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) hx0
  · exact (div_lt_one hx0).mpr ((Nat.cast_lt.mpr k.2).trans_le (Nat.floor_le hx0.le))

private def gridBox {x : ℝ} (hx : 2 ≤ x) (k : Fin (Nat.floor x)) : BoxIntegral.Box (Fin 1) :=
  TauCeti.BoxIntegral.intervalBox ((k.1 : ℝ) / x) (gridUpper x (Nat.floor x) k)
    (gridLower_lt_gridUpper hx k)

private lemma gridBox_injective {x : ℝ} (hx : 2 ≤ x) : Function.Injective (gridBox hx) := by
  intro k₁ k₂ h; have hlow : (gridBox hx k₁).lower 0 = (gridBox hx k₂).lower 0 := by rw [h]
  simp only [gridBox, TauCeti.BoxIntegral.intervalBox_lower] at hlow
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ (by linarith : x ≠ 0)).mp hlow))

private lemma gridBox_width_le {x : ℝ} (hx : 2 ≤ x) (k : Fin (Nat.floor x)) :
    (gridBox hx k).upper 0 - (gridBox hx k).lower 0 ≤ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hN2 : 2 ≤ Nat.floor x := Nat.le_floor hx
  simp only [gridBox, TauCeti.BoxIntegral.intervalBox_upper,
    TauCeti.BoxIntegral.intervalBox_lower, gridUpper]; split_ifs with hk
  · rw [← sub_div]; push_cast; rw [add_sub_cancel_left]
    exact div_le_div_of_nonneg_right (by norm_num) hx0.le
  · have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [show k.1 = Nat.floor x - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one,
      one_sub_div hx0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hx0.le

private lemma gridBox_disjoint_of_lt {x : ℝ} (hx : 2 ≤ x) {k₁ k₂ : Fin (Nat.floor x)}
    (hlt : k₁ < k₂) : Disjoint (gridBox hx k₁ : Set (Fin 1 → ℝ)) (gridBox hx k₂) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rw [BoxIntegral.Box.mem_coe, gridBox, TauCeti.BoxIntegral.mem_intervalBox] at hz₁ hz₂
  have hk1 : k₁.1 + 1 ≤ k₂.1 := hlt
  have hup1 : gridUpper x (Nat.floor x) k₁ = ((k₁.1 + 1 : ℕ) : ℝ) / x := by
    simp [gridUpper, hk1.trans_lt k₂.2]
  linarith [hz₁.2, hz₂.1, hup1,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk1) (by linarith : 0 ≤ x)]

private def gridPrepartition {x : ℝ} (hx : 2 ≤ x) :
    BoxIntegral.Prepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) where
  boxes := Finset.univ.map ⟨gridBox hx, gridBox_injective hx⟩
  le_of_mem' J hJ := by
    rcases Finset.mem_map.mp hJ with ⟨k, _, rfl⟩
    have hx0 : 0 < x := by linarith
    dsimp only [Function.Embedding.coeFn_mk]
    rw [gridBox, TauCeti.BoxIntegral.intervalBox_le_intervalBox_iff]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hx0.le, ?_⟩
    dsimp only [gridUpper]; split_ifs with hk
    · exact (div_le_one hx0).mpr ((Nat.cast_le.mpr hk.le).trans (Nat.floor_le hx0.le))
    · exact le_rfl
  pairwiseDisjoint J₁ hJ₁ J₂ hJ₂ hne := by
    rcases Finset.mem_map.mp hJ₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.mp hJ₂ with ⟨k₂, _, rfl⟩
    exact (lt_or_gt_of_ne fun h : k₁ = k₂ ↦ hne (congr_arg _ h)).elim
      (gridBox_disjoint_of_lt hx) fun hgt ↦ (gridBox_disjoint_of_lt hx hgt).symm

private lemma gridPrepartition_isPartition {x : ℝ} (hx : 2 ≤ x) :
    (gridPrepartition hx).IsPartition := by
  rw [BoxIntegral.Prepartition.isPartition_iff_iUnion_eq]
  refine Set.Subset.antisymm (gridPrepartition hx).iUnion_subset fun z hz ↦ ?_
  rw [BoxIntegral.Prepartition.mem_iUnion]
  rw [BoxIntegral.Box.mem_coe, TauCeti.BoxIntegral.mem_intervalBox] at hz
  have hx0 : 0 < x := by linarith
  have hN2 : 2 ≤ Nat.floor x := Nat.le_floor hx
  by_cases htop : (((Nat.floor x - 1 : ℕ) : ℝ) / x) < z 0
  · let k : Fin (Nat.floor x) := ⟨Nat.floor x - 1, by omega⟩
    refine ⟨gridBox hx k, Finset.mem_map_of_mem _ (Finset.mem_univ k), ?_⟩
    rw [gridBox, TauCeti.BoxIntegral.mem_intervalBox]
    have hnot : ¬ (k.1 + 1 < Nat.floor x) := by dsimp only [k]; omega
    have hup : gridUpper x (Nat.floor x) k = 1 := by dsimp only [gridUpper]; rw [ite_eq_right hnot]
    exact ⟨htop, hup ▸ hz.2⟩
  · push Not at htop
    let c : ℕ := Nat.ceil (z 0 * x)
    have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (mul_pos hz.1 hx0)
    have hc_le : c ≤ Nat.floor x - 1 := Nat.ceil_le.mpr ((le_div_iff₀ hx0).mp htop)
    let k : Fin (Nat.floor x) := ⟨c - 1, by omega⟩
    refine ⟨gridBox hx k, Finset.mem_map_of_mem _ (Finset.mem_univ k), ?_⟩
    rw [gridBox, TauCeti.BoxIntegral.mem_intervalBox]
    have hk_succ : k.1 + 1 = c := by dsimp only [k]; omega
    have hkN : k.1 + 1 < Nat.floor x := by omega
    have hup : gridUpper x (Nat.floor x) k = (c : ℝ) / x := by
      dsimp only [gridUpper]; rw [ite_eq_left hkN, hk_succ]
    exact ⟨(div_lt_iff₀ hx0).mpr (Nat.lt_ceil.mp (Nat.sub_lt hc_pos zero_lt_one)),
      hup ▸ (le_div_iff₀ hx0).mpr (Nat.le_ceil _)⟩

private def gridTaggedPartition {x : ℝ} (hx : 2 ≤ x) :
    BoxIntegral.TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) := by
  classical
  exact { toPrepartition := gridPrepartition hx
          tag := fun J ↦ if J ∈ gridPrepartition hx then J.lower
            else (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one).lower
          tag_mem_Icc := fun J ↦ by
            split_ifs with hJ
            · exact BoxIntegral.Box.le_iff_Icc.mp
                ((gridPrepartition hx).le_of_mem' J hJ) J.lower_mem_Icc
            · exact (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one).lower_mem_Icc }

private lemma gridTaggedPartition_memBaseSet {x δ : ℝ} (hx : 2 ≤ x) (hδx : 2 / x ≤ δ)
    {r : (Fin 1 → ℝ) → Ioi (0 : ℝ)} (hr : ∀ y, (r y : ℝ) = δ) :
    BoxIntegral.IntegrationParams.Riemann.MemBaseSet
      (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) 0 r (gridTaggedPartition hx) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ gridPrepartition hx := hJ
    rcases Finset.mem_map.mp hmem with ⟨k, _, rfl⟩
    simp only [gridTaggedPartition, ite_eq_left hmem, Metric.mem_closedBall, hr]
    rw [dist_pi_le_iff (le_trans (by positivity : (0 : ℝ) ≤ 2 / x) hδx)]
    intro i; rw [Fin.eq_zero i, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hz.1 0))]
    exact (sub_le_sub_right (hz.2 0) _).trans ((gridBox_width_le hx k).trans hδx)
  · have hmem : J ∈ gridPrepartition hx := hJ
    simp only [gridTaggedPartition, ite_eq_left hmem]; exact J.lower_mem_Icc

private lemma riemannSum_sub_integralSum_gridTaggedPartition (G : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    ((1 / x) * ∑ m ∈ Finset.range (Nat.floor x + 1), G ((m : ℝ) / x)) -
        BoxIntegral.integralSum (fun y : Fin 1 → ℝ ↦ G (y 0))
          BoxIntegral.BoxAdditiveMap.volume (gridTaggedPartition hx) =
      (((Nat.floor x : ℝ) - x) / x) * G (((Nat.floor x - 1 : ℕ) : ℝ) / x) +
        (1 / x) * G ((Nat.floor x : ℝ) / x) := by
  classical
  have hx0 : x ≠ 0 := by linarith
  have hN2 : 2 ≤ Nat.floor x := Nat.le_floor hx
  have hInt : BoxIntegral.integralSum (fun y : Fin 1 → ℝ ↦ G (y 0))
        BoxIntegral.BoxAdditiveMap.volume (gridTaggedPartition hx) =
      ∑ k : Fin (Nat.floor x),
        (gridUpper x (Nat.floor x) k - (k.1 : ℝ) / x) * G ((k.1 : ℝ) / x) := by
    simp only [BoxIntegral.integralSum, gridTaggedPartition, BoxIntegral.BoxAdditiveMap.volume,
      BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul]
    change ∑ J ∈ Finset.univ.map ⟨gridBox hx, gridBox_injective hx⟩, _ = _
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : gridBox hx k ∈ gridPrepartition hx := Finset.mem_map_of_mem _ (Finset.mem_univ k)
    dsimp only [Function.Embedding.coeFn_mk]
    rw [ite_eq_left hmem, measureReal_def, (gridBox hx k).volume_apply', Fin.prod_univ_one]
    simp only [gridBox, TauCeti.BoxIntegral.intervalBox_upper,
      TauCeti.BoxIntegral.intervalBox_lower]
  rw [hInt, Finset.sum_range_succ, mul_add, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  let kTop : Fin (Nat.floor x) := ⟨Nat.floor x - 1, by omega⟩
  rw [Finset.sum_eq_single kTop]
  · have hnot : ¬ (kTop.1 + 1 < Nat.floor x) := by dsimp only [kTop]; omega
    have hup : gridUpper x (Nat.floor x) kTop = 1 := by
      dsimp only [gridUpper]; rw [ite_eq_right hnot]
    rw [hup]; dsimp only [kTop]
    conv_lhs => arg 1; arg 2; arg 1; arg 2; arg 1; rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hx0]; ring
  · intro k _ hk_ne
    have hk_lt : k.1 + 1 < Nat.floor x := by
      have hval_ne : k.1 ≠ Nat.floor x - 1 := fun h ↦ hk_ne (Fin.ext h)
      omega
    have hup : gridUpper x (Nat.floor x) k = ((k.1 + 1 : ℕ) : ℝ) / x := by
      dsimp only [gridUpper]; rw [ite_eq_left hk_lt]
    rw [hup]; push_cast; field_simp [hx0]; ring
  · intro h; exact absurd (Finset.mem_univ kTop) h

end UniformGridPartition

/-- For any `G : ℝ → ℝ` Riemann integrable on `[0, 1]`, the uniform-grid sum
`(1 / x) * ∑_{m = 0}^{⌊x⌋} G(m / x)` converges to `∫ y in 0..1, G y` as `x → ∞`. -/
theorem tendsto_riemannSum_range_floor_succ {G : ℝ → ℝ}
    (hRiem : MeasureTheory.IsRiemannIntegrableOn G 0 1) :
    Tendsto (fun x : ℝ ↦ (1 / x) * ∑ m ∈ Finset.range (Nat.floor x + 1), G ((m : ℝ) / x))
      atTop (nhds (∫ y in (0 : ℝ)..1, G y)) := by
  obtain ⟨C, _, hC⟩ := hRiem.exists_bound_Icc zero_lt_one
  have hHasInt : BoxIntegral.HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
      BoxIntegral.IntegrationParams.Riemann (fun y : Fin 1 → ℝ ↦ G (y 0))
      BoxIntegral.BoxAdditiveMap.volume (∫ y in (0 : ℝ)..1, G y) := by
    rw [← hRiem.boxIntegral_eq_intervalIntegral zero_lt_one]; exact (hRiem zero_lt_one).hasIntegral
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hHasInt (ε / 2) (half_pos hε)
  set δ : ℝ := (r 0 0 : ℝ); have hδ : 0 < δ := (r 0 0).2
  have hr_eq (y : Fin 1 → ℝ) : (r 0 y : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl y)
  refine ⟨max 2 (max (2 / δ) (4 * (C + 1) / ε)), fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx; have hx0 : 0 < x := by linarith
  have hx_δ : 2 / δ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx_ε : 4 * (C + 1) / ε ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hδx : 2 / x ≤ δ := by rw [div_le_iff₀ hx0]; linarith [(div_le_iff₀ hδ).mp hx_δ]
  let rSum : ℝ := (1 / x) * ∑ m ∈ Finset.range (Nat.floor x + 1), G ((m : ℝ) / x)
  let iSum : ℝ := BoxIntegral.integralSum (fun y : Fin 1 → ℝ ↦ G (y 0))
    BoxIntegral.BoxAdditiveMap.volume (gridTaggedPartition hx2)
  have hBoxDist : dist iSum (∫ y in (0 : ℝ)..1, G y) ≤ ε / 2 := hr 0 (gridTaggedPartition hx2)
    (gridTaggedPartition_memBaseSet hx2 hδx hr_eq) (gridPrepartition_isPartition hx2)
  have hG1 : |G (((Nat.floor x - 1 : ℕ) : ℝ) / x)| ≤ C :=
    hC _ ⟨div_nonneg (Nat.cast_nonneg _) hx0.le,
      (div_le_one hx0).mpr ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le hx0.le))⟩
  have hG2 : |G ((Nat.floor x : ℝ) / x)| ≤ C :=
    hC _ ⟨div_nonneg (Nat.cast_nonneg _) hx0.le, (div_le_one hx0).mpr (Nat.floor_le hx0.le)⟩
  have hrem_le : |rSum - iSum| < ε / 2 := by
    dsimp only [rSum, iSum]; rw [riemannSum_sub_integralSum_gridTaggedPartition G hx2]
    have hfl_abs : |(Nat.floor x : ℝ) - x| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx0.le))]
      linarith [Nat.lt_floor_add_one x]
    have h1 : |(((Nat.floor x : ℝ) - x) / x) * G (((Nat.floor x - 1 : ℕ) : ℝ) / x)| ≤ C / x := by
      rw [abs_mul, abs_div, abs_of_pos hx0]
      exact (mul_le_mul (div_le_div_of_nonneg_right hfl_abs hx0.le) hG1
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |(1 / x) * G ((Nat.floor x : ℝ) / x)| ≤ C / x := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hx0)]
      exact (mul_le_mul_of_nonneg_left hG2 (by positivity)).trans_eq (by ring)
    have hle : 2 * (C + 1) / x ≤ ε / 2 := by
      rw [div_le_iff₀ hx0]; linarith [(div_le_iff₀ hε).mp hx_ε]
    have hCx : 2 * C / x < ε / 2 :=
      (div_lt_div_of_pos_right (by linarith : 2 * C < 2 * (C + 1)) hx0).trans_le hle
    linarith [abs_add_le ((((Nat.floor x : ℝ) - x) / x) * G (((Nat.floor x - 1 : ℕ) : ℝ) / x))
      ((1 / x) * G ((Nat.floor x : ℝ) / x)), show C / x + C / x = 2 * C / x by ring]
  rw [Real.dist_eq] at hBoxDist ⊢
  linarith [abs_sub_le rSum iSum (∫ y in (0 : ℝ)..1, G y)]

/-! ### Main limit theorem and specializations -/

/-- **Incomplete-Gamma Riemann-sum limit**: for every function `G : ℝ → ℝ` that is bounded on
`[0, ∞)` and Riemann integrable on `[0, 1]`,
`lim_{x → ∞} (1 / x) * ∑' m : ℕ, G (m / x) * (γ(m + 1, x) / m!) = ∫ y in 0..1, G y`. -/
theorem tendsto_gammaPoissonSum {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M)
    (hRiem : MeasureTheory.IsRiemannIntegrableOn G 0 1) :
    Filter.Tendsto (fun x : ℝ ↦
      (1 / x) * ∑' m : ℕ, G ((m : ℝ) / x) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)))
      Filter.atTop (nhds (∫ y in (0 : ℝ)..1, G y)) := by
  have hadd := (tendsto_gammaPoissonSum_sub_riemannSum hBdd).add
    (tendsto_riemannSum_range_floor_succ hRiem)
  rw [zero_add] at hadd; exact hadd.congr fun x ↦ by rw [sub_add_cancel, gammaPoissonSum_apply]

/-- Applied form of `Papers.«arxiv-2404.14035».tendsto_gammaPoissonSum` using `gammaPoissonSum`. -/
theorem tendsto_gammaPoissonSum_apply {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M)
    (hRiem : MeasureTheory.IsRiemannIntegrableOn G 0 1) :
    Filter.Tendsto (gammaPoissonSum G) Filter.atTop (nhds (∫ y in (0 : ℝ)..1, G y)) :=
  tendsto_gammaPoissonSum hBdd hRiem

/-- Riemann box-integral form of `Papers.«arxiv-2404.14035».tendsto_gammaPoissonSum` on `[0, 1]`. -/
theorem tendsto_gammaPoissonSum_boxIntegral {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M)
    (hRiem : MeasureTheory.IsRiemannIntegrableOn G 0 1) :
    Filter.Tendsto (gammaPoissonSum G) Filter.atTop
      (nhds (BoxIntegral.integral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
        BoxIntegral.IntegrationParams.Riemann
        (fun y : Fin 1 → ℝ ↦ G (y 0)) BoxIntegral.BoxAdditiveMap.volume)) := by
  rw [hRiem.boxIntegral_eq_intervalIntegral zero_lt_one]
  exact tendsto_gammaPoissonSum_apply hBdd hRiem

/-- Specialization to bounded functions on `[0, ∞)` that are antitone on `[0, 1]`. -/
theorem tendsto_gammaPoissonSum_of_antitoneOn {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M) (hAnti : AntitoneOn G (Set.Icc 0 1)) :
    Filter.Tendsto (gammaPoissonSum G) Filter.atTop (nhds (∫ y in (0 : ℝ)..1, G y)) :=
  tendsto_gammaPoissonSum_apply hBdd (MeasureTheory.isRiemannIntegrableOn_of_antitoneOn hAnti)

/-- Specialization to bounded functions on `[0, ∞)` that are continuous on `[0, 1]`. -/
theorem tendsto_gammaPoissonSum_of_continuousOn {G : ℝ → ℝ}
    (hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M) (hCont : ContinuousOn G (Set.Icc 0 1)) :
    Filter.Tendsto (gammaPoissonSum G) Filter.atTop (nhds (∫ y in (0 : ℝ)..1, G y)) :=
  tendsto_gammaPoissonSum_apply hBdd (MeasureTheory.isRiemannIntegrableOn_of_continuousOn hCont)

/-- Concrete Beverton–Holt benchmark: for `G(y) = 1 / (1 + y)`,
`lim_{x → ∞} gammaPoissonSum (fun y ↦ 1 / (1 + y)) x = Real.log 2`. -/
theorem tendsto_gammaPoissonSum_one_div_one_add :
    Filter.Tendsto (gammaPoissonSum fun y : ℝ ↦ 1 / (1 + y)) Filter.atTop (nhds (Real.log 2)) := by
  have hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |1 / (1 + y)| ≤ M := ⟨1, fun y hy ↦ by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hCont : ContinuousOn (fun y : ℝ ↦ 1 / (1 + y)) (Set.Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun y hy ↦ by linarith [hy.1]
  have hint : ∫ y in (0 : ℝ)..1, (1 : ℝ) / (1 + y) = Real.log 2 := by
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + y)) y := fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hy
      simpa only [one_div] using ((hasDerivAt_id' y).const_add 1).log (by linarith [hy.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hCont.intervalIntegrable_of_Icc zero_le_one)]; norm_num
  rw [← hint]; exact tendsto_gammaPoissonSum_of_continuousOn hBdd hCont

/-- Discontinuous, non-monotone benchmark: for the indicator of `[1 / 4, 3 / 4)`,
`lim_{x → ∞} gammaPoissonSum (Set.indicator (Set.Ico (1 / 4) (3 / 4)) 1) x = 1 / 2`. -/
theorem tendsto_gammaPoissonSum_indicator_Ico_quarter :
    Filter.Tendsto (gammaPoissonSum (Set.indicator (Set.Ico (1 / 4 : ℝ) (3 / 4)) fun _ ↦ (1 : ℝ)))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  let G : ℝ → ℝ := Set.indicator (Set.Ico (1 / 4 : ℝ) (3 / 4)) fun _ ↦ (1 : ℝ)
  have hBdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M := ⟨1, fun y _ ↦ by
    by_cases hy : y ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)
    · rw [show G y = 1 from Set.indicator_of_mem hy _]; norm_num
    · rw [show G y = 0 from Set.indicator_of_notMem hy _]; norm_num⟩
  have hint : ∫ y in (0 : ℝ)..1, G y = (1 / 2 : ℝ) := by
    have hind_ae : G =ᵐ[volume.restrict (Set.Ioc 0 1)]
        Set.indicator (Set.Ioc (1 / 4 : ℝ) (3 / 4)) (fun _ ↦ (1 : ℝ)) :=
      ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hind_ae,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]; norm_num
  rw [← hint]; exact tendsto_gammaPoissonSum_apply hBdd
    (MeasureTheory.isRiemannIntegrableOn_indicator_Ico (1 / 4) (3 / 4) 0 1)

end Papers.arxiv_2404_14035
