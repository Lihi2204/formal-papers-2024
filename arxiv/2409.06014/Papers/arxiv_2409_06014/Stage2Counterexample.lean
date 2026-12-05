module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs
public import Papers.arxiv_2409_06014.Stage2Sampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Counterexample to Literal Single-Round Stage 2 (Lemma 12)

This module proves elementary KL, Chernoff, and Stirling binomial tail bounds and constructs an
explicit adversarial instance disproving the literal statement of Lemma 12
(`lem:prune-and-rank-stage-2`, `main.tex:443-445`) when run with single-round sample size
`q = 3 k^{2c} log k` on `|X| ≤ k^{1+c}`.

## Main definitions

* `klDiv`: binary Kullback–Leibler divergence.
* `advStage2Graph`, `advStage2Instance`: explicit valid `Instance N k` where `r_m = k`, all `k`
  corrupted elements have rank `k`, and `k + M` other uncorrupted elements have rank at most
  `k + M`.

## Main results

* `klDiv_ge_sq_div`, `klDiv_le_sq_div`, `binom_tail_le_exp_neg_kl`, `binomTerm_ge_stirling`:
  elementary binomial tail bounds.
* `stage2_literal_counterexample`: concrete counterexample to literal Lemma 12 at `k = 2^28`,
  `c = 1 / 2`, `N = 2^42` for both `q = ⌊3 k^{2c} log k⌋` and `q = ⌈3 k^{2c} log k⌉`.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib.Probability

/-! ### Elementary KL, Chernoff, and Stirling Bounds for Binomial Tails -/

/-- Binary KL divergence `a * log (a / p) + (1 - a) * log ((1 - a) / (1 - p))`. -/
noncomputable def klDiv (a p : ℝ) : ℝ :=
  a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))

private theorem hasDerivAt_klDiv {x p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t ↦ klDiv t p) (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h1x_ne : 1 - x ≠ 0 := ne_of_gt (by linarith)
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h1p_ne : 1 - p ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun t ↦ t * Real.log (t / p))
      (1 * Real.log (x / p) + x * ((1 / p) / (x / p))) x := by
    refine (hasDerivAt_id x).mul ?_
    exact ((hasDerivAt_id x).div_const p).log (div_ne_zero hx_ne hp_ne)
  have h2 : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (1 - p)))
      ((-1) * Real.log ((1 - x) / (1 - p)) + (1 - x) * (((-1) / (1 - p)) / ((1 - x) / (1 - p))))
      x := by
    have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    refine hsub.mul ?_
    exact (hsub.div_const (1 - p)).log (div_ne_zero h1x_ne h1p_ne)
  have hsum := h1.add h2
  change HasDerivAt (fun t ↦ t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p))) _ x
  convert hsum using 1
  field_simp
  ring

private theorem hasDerivAt_klDiv_deriv {x p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t ↦ Real.log (t / p) - Real.log ((1 - t) / (1 - p)))
      (1 / (x * (1 - x))) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h1x_ne : 1 - x ≠ 0 := ne_of_gt (by linarith)
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h1p_ne : 1 - p ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun t ↦ Real.log (t / p)) ((1 / p) / (x / p)) x :=
    ((hasDerivAt_id x).div_const p).log (div_ne_zero hx_ne hp_ne)
  have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - p)))
      (((-1) / (1 - p)) / ((1 - x) / (1 - p))) x :=
    (hsub.div_const (1 - p)).log (div_ne_zero h1x_ne h1p_ne)
  convert h1.sub h2 using 1
  field_simp
  ring

/-- Quadratic lower bound on binary KL divergence for `0 < p ≤ a ≤ 1 / 2`:
`(a - p)^2 / (2 * a * (1 - a)) ≤ klDiv a p`. -/
theorem klDiv_ge_sq_div {p a : ℝ} (hp0 : 0 < p) (hpa : p ≤ a) (ha : a ≤ 1 / 2) :
    (a - p) ^ 2 / (2 * a * (1 - a)) ≤ klDiv a p := by
  set c : ℝ := 1 / (2 * a * (1 - a))
  let g : ℝ → ℝ := fun t ↦ klDiv t p - c * (t - p) ^ 2
  let g' : ℝ → ℝ := fun t ↦ Real.log (t / p) - Real.log ((1 - t) / (1 - p)) - 2 * c * (t - p)
  have hgp : g p = 0 := by simp [g, klDiv, ne_of_gt hp0, show (1 - p) ≠ 0 by linarith]
  have hg'p : g' p = 0 := by simp [g', ne_of_gt hp0, show (1 - p) ≠ 0 by linarith]
  have hg'_deriv : ∀ x ∈ Set.Icc p a,
      HasDerivAt g' (1 / (x * (1 - x)) - 2 * c) x := by
    intro x ⟨hpx, hxa⟩
    have hx0 : 0 < x := lt_of_lt_of_le hp0 hpx
    have hx1 : x < 1 := by linarith
    have h1 := hasDerivAt_klDiv_deriv hx0 hx1 hp0 (by linarith)
    have h2 : HasDerivAt (fun t ↦ 2 * c * (t - p)) (2 * c) x := by
      simpa using ((hasDerivAt_id x).sub_const p).const_mul (2 * c)
    exact h1.sub h2
  have hg'_nonneg : ∀ x ∈ Set.Icc p a, 0 ≤ g' x := by
    have hmono : MonotoneOn g' (Set.Icc p a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p a) ?_ ?_ ?_
      · exact fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc p a := interior_subset hx
        rw [(hg'_deriv x hx').deriv]
        have hx0 : 0 < x := lt_of_lt_of_le hp0 hx'.1
        have h1x : 0 < 1 - x := by linarith [hx'.2]
        have ha0 : 0 < a := lt_of_lt_of_le hp0 hpa
        have h1a : 0 < 1 - a := by linarith
        have hmul : x * (1 - x) ≤ a * (1 - a) := by nlinarith [hx'.2]
        have h2c : 2 * c = 1 / (a * (1 - a)) := by
          dsimp [c]; field_simp
        rw [h2c]
        have : 1 / (a * (1 - a)) ≤ 1 / (x * (1 - x)) :=
          one_div_le_one_div_of_le (mul_pos hx0 h1x) hmul
        linarith
    intro x hx
    rw [← hg'p]
    exact hmono (Set.left_mem_Icc.mpr hpa) hx hx.1
  have hg_deriv : ∀ x ∈ Set.Icc p a, HasDerivAt g (g' x) x := by
    intro x ⟨hpx, hxa⟩
    have hx0 : 0 < x := lt_of_lt_of_le hp0 hpx
    have hx1 : x < 1 := by linarith
    have h1 := hasDerivAt_klDiv hx0 hx1 hp0 (by linarith)
    have h2 : HasDerivAt (fun t ↦ c * (t - p) ^ 2) (2 * c * (x - p)) x := by
      have hsq : HasDerivAt (fun t ↦ (t - p) ^ 2) (2 * (x - p) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const p).pow 2
      convert hsq.const_mul c using 1
      ring
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Icc p a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p a) ?_ ?_ ?_
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x (interior_subset hx)).deriv]
      exact hg'_nonneg x (interior_subset hx)
  have hga : 0 ≤ g a := by
    rw [← hgp]
    exact hg_mono (Set.left_mem_Icc.mpr hpa) (Set.right_mem_Icc.mpr hpa) hpa
  have hmul : c * (a - p) ^ 2 = (a - p) ^ 2 / (2 * a * (1 - a)) := by
    dsimp [c]; ring
  dsimp [g] at hga
  linarith

/-- Quadratic upper bound on binary KL divergence for `0 < p ≤ a ≤ 1 / 2`:
`klDiv a p ≤ (a - p)^2 / (2 * p * (1 - p))`. -/
theorem klDiv_le_sq_div {p a : ℝ} (hp0 : 0 < p) (hpa : p ≤ a) (ha : a ≤ 1 / 2) :
    klDiv a p ≤ (a - p) ^ 2 / (2 * p * (1 - p)) := by
  set c : ℝ := 1 / (2 * p * (1 - p))
  let g : ℝ → ℝ := fun t ↦ c * (t - p) ^ 2 - klDiv t p
  let g' : ℝ → ℝ := fun t ↦ 2 * c * (t - p) - (Real.log (t / p) - Real.log ((1 - t) / (1 - p)))
  have hgp : g p = 0 := by simp [g, klDiv, ne_of_gt hp0, show (1 - p) ≠ 0 by linarith]
  have hg'p : g' p = 0 := by simp [g', ne_of_gt hp0, show (1 - p) ≠ 0 by linarith]
  have hg'_deriv : ∀ x ∈ Set.Icc p a,
      HasDerivAt g' (2 * c - 1 / (x * (1 - x))) x := by
    intro x ⟨hpx, hxa⟩
    have hx0 : 0 < x := lt_of_lt_of_le hp0 hpx
    have hx1 : x < 1 := by linarith
    have h1 := hasDerivAt_klDiv_deriv hx0 hx1 hp0 (by linarith)
    have h2 : HasDerivAt (fun t ↦ 2 * c * (t - p)) (2 * c) x := by
      simpa using ((hasDerivAt_id x).sub_const p).const_mul (2 * c)
    exact h2.sub h1
  have hg'_nonneg : ∀ x ∈ Set.Icc p a, 0 ≤ g' x := by
    have hmono : MonotoneOn g' (Set.Icc p a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p a) ?_ ?_ ?_
      · exact fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc p a := interior_subset hx
        rw [(hg'_deriv x hx').deriv]
        have h1p : 0 < 1 - p := by linarith
        have hmul : p * (1 - p) ≤ x * (1 - x) := by nlinarith [hx'.1, hx'.2]
        have h2c : 2 * c = 1 / (p * (1 - p)) := by
          dsimp [c]; field_simp
        rw [h2c]
        have : 1 / (x * (1 - x)) ≤ 1 / (p * (1 - p)) :=
          one_div_le_one_div_of_le (mul_pos hp0 h1p) hmul
        linarith
    intro x hx
    rw [← hg'p]
    exact hmono (Set.left_mem_Icc.mpr hpa) hx hx.1
  have hg_deriv : ∀ x ∈ Set.Icc p a, HasDerivAt g (g' x) x := by
    intro x ⟨hpx, hxa⟩
    have hx0 : 0 < x := lt_of_lt_of_le hp0 hpx
    have hx1 : x < 1 := by linarith
    have h1 := hasDerivAt_klDiv hx0 hx1 hp0 (by linarith)
    have h2 : HasDerivAt (fun t ↦ c * (t - p) ^ 2) (2 * c * (x - p)) x := by
      have hsq : HasDerivAt (fun t ↦ (t - p) ^ 2) (2 * (x - p) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const p).pow 2
      convert hsq.const_mul c using 1
      ring
    exact h2.sub h1
  have hg_mono : MonotoneOn g (Set.Icc p a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p a) ?_ ?_ ?_
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x (interior_subset hx)).deriv]
      exact hg'_nonneg x (interior_subset hx)
  have hga : 0 ≤ g a := by
    rw [← hgp]
    exact hg_mono (Set.left_mem_Icc.mpr hpa) (Set.right_mem_Icc.mpr hpa) hpa
  have hmul : c * (a - p) ^ 2 = (a - p) ^ 2 / (2 * p * (1 - p)) := by
    dsimp [c]; ring
  dsimp [g] at hga
  linarith

/-- Chernoff KL upper tail bound for the binomial distribution: for `0 < p < τ / q < 1`,
`∑_{m = τ}^{q} binomTerm q m p ≤ exp (-q * klDiv (τ / q) p)`. -/
theorem binom_tail_le_exp_neg_kl {q τ : ℕ} {p : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ_gt : p < (τ : ℝ) / (q : ℝ)) (hτ_lt : (τ : ℝ) / (q : ℝ) < 1) :
    ∑ m ∈ Finset.Icc τ q, binomTerm q m p ≤ Real.exp (-(q : ℝ) * klDiv ((τ : ℝ) / (q : ℝ)) p) := by
  set a : ℝ := (τ : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha0 : 0 < a := lt_trans hp0 hτ_gt
  have ha1 : a < 1 := hτ_lt
  have hratio_gt : 1 < (a * (1 - p)) / (p * (1 - a)) := by
    rw [one_lt_div (mul_pos hp0 (by linarith))]
    nlinarith
  set t : ℝ := Real.log ((a * (1 - p)) / (p * (1 - a)))
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  have hexp_t : Real.exp t = (a * (1 - p)) / (p * (1 - a)) :=
    Real.exp_log (lt_trans zero_lt_one hratio_gt)
  -- Markov on exp(t * m): for m ≥ τ, 1 ≤ exp(t * (m - τ)).
  have hstep1 : ∑ m ∈ Finset.Icc τ q, binomTerm q m p ≤
      Real.exp (-t * (τ : ℝ)) * ∑ m ∈ Finset.range (q + 1), binomTerm q m p * Real.exp (t * m) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Icc τ q ⊆ Finset.range (q + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_range.mpr (by omega)
    calc ∑ m ∈ Finset.Icc τ q, binomTerm q m p
        ≤ ∑ m ∈ Finset.Icc τ q,
            Real.exp (-t * (τ : ℝ)) * (binomTerm q m p * Real.exp (t * (m : ℝ))) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_ge : (τ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have h1 : (1 : ℝ) ≤ Real.exp (-t * (τ : ℝ)) * Real.exp (t * (m : ℝ)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          have hnonneg := binomTerm_nonneg q m (le_of_lt hp0) (le_of_lt hp1)
          nlinarith
      _ ≤ ∑ m ∈ Finset.range (q + 1),
            Real.exp (-t * (τ : ℝ)) * (binomTerm q m p * Real.exp (t * (m : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ ?_
          have hnonneg := binomTerm_nonneg q m (le_of_lt hp0) (le_of_lt hp1)
          positivity
  -- Evaluate the MGF via the binomial theorem.
  have hmgf : ∑ m ∈ Finset.range (q + 1), binomTerm q m p * Real.exp (t * (m : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ q := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [binomTerm_eq, mul_pow, ← Real.exp_nat_mul, mul_comm (m : ℝ) t]
    ring
  have hbase : p * Real.exp t + (1 - p) = (1 - p) / (1 - a) := by
    rw [hexp_t]
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have h1a_ne : 1 - a ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hrhs : Real.exp (-t * (τ : ℝ)) * (p * Real.exp t + (1 - p)) ^ q =
      Real.exp (-(q : ℝ) * klDiv a p) := by
    rw [hbase]
    have hbase_pos : 0 < (1 - p) / (1 - a) := div_pos (by linarith) (by linarith)
    have hpow_exp : ((1 - p) / (1 - a)) ^ q =
        Real.exp ((q : ℝ) * Real.log ((1 - p) / (1 - a))) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hbase_pos, Real.rpow_natCast]
    rw [hpow_exp, ← Real.exp_add]
    congr 1
    have hτ_eq : (τ : ℝ) = (q : ℝ) * a := by
      dsimp [a]; field_simp
    have hlog1 : t = Real.log (a / p) - Real.log ((1 - a) / (1 - p)) := by
      dsimp [t]
      have hrewrite : (a * (1 - p)) / (p * (1 - a)) = (a / p) / ((1 - a) / (1 - p)) := by
        field_simp
      rw [hrewrite, Real.log_div (div_ne_zero (ne_of_gt ha0) (ne_of_gt hp0))
        (div_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith)))]
    have hlog2 : Real.log ((1 - p) / (1 - a)) = -Real.log ((1 - a) / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    rw [hτ_eq, hlog1, hlog2, klDiv]
    ring
  rw [hmgf, hrhs] at hstep1
  exact hstep1

/-- Elementary upper bound on `m!` from Mathlib's `Stirling.stirlingSeq`:
`m! ≤ exp 1 * √m * (m / exp 1)^m` for `1 ≤ m`. -/
private theorem factorial_le_exp_mul_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    cases m with
    | zero => omega
    | succ k =>
      simpa using Stirling.stirlingSeq'_antitone (show 0 ≤ k by omega)
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hden_pos : (0 : ℝ) < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hle := (div_le_iff₀ hden_pos).mp hanti
  have hsqrt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num) (m : ℝ)
  rw [hsqrt] at hle
  have h2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsimp : Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (m : ℝ) *
      ((m : ℝ) / Real.exp 1) ^ m) =
      Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
    field_simp
  linarith

/-- Stirling lower bound on a single binomial probability `binomTerm q t p`:
for `0 < p < 1` and `1 ≤ t < q`,
`binomTerm q t p ≥ (√(2 * π) / (exp 1)^2) / √t * exp (-q * klDiv (t / q) p)`. -/
theorem binomTerm_ge_stirling {q t : ℕ} {p : ℝ} (ht1 : 1 ≤ t) (htq : t < q)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt t *
      Real.exp (-(q : ℝ) * klDiv ((t : ℝ) / (q : ℝ)) p) ≤
      binomTerm q t p := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqt_pos : (0 : ℝ) < ((q - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlow := Stirling.le_factorial_stirling q
  have hup1 := factorial_le_exp_mul_sqrt ht1
  have hup2 := factorial_le_exp_mul_sqrt (show 1 ≤ q - t by omega)
  have hchoose_eq : (q.choose t : ℝ) =
      (q.factorial : ℝ) / ((t.factorial : ℝ) * ((q - t).factorial : ℝ)) := by
    have hnat : q.choose t * (t.factorial * (q - t).factorial) = q.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (le_of_lt htq)
      linarith
    have hcast : (q.choose t : ℝ) * ((t.factorial : ℝ) * ((q - t).factorial : ℝ)) =
        (q.factorial : ℝ) := by exact_mod_cast hnat
    have hden_ne : (t.factorial : ℝ) * ((q - t).factorial : ℝ) ≠ 0 := by
      positivity
    exact eq_div_of_mul_eq hden_ne hcast
  -- Lower bound C(q, t).
  have hchoose_ge :
      (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt t *
        (((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t)) ≤
      (q.choose t : ℝ) := by
    rw [hchoose_eq]
    have hden_pos : (0 : ℝ) < (t.factorial : ℝ) * ((q - t).factorial : ℝ) := by positivity
    have hup_prod : (t.factorial : ℝ) * ((q - t).factorial : ℝ) ≤
        (Real.exp 1 * Real.sqrt t * ((t : ℝ) / Real.exp 1) ^ t) *
        (Real.exp 1 * Real.sqrt (q - t : ℕ) * (((q - t : ℕ) : ℝ) / Real.exp 1) ^ (q - t)) :=
      mul_le_mul hup1 hup2 (by positivity) (by positivity)
    have hrhs_pos : (0 : ℝ) <
        (Real.exp 1 * Real.sqrt t * ((t : ℝ) / Real.exp 1) ^ t) *
        (Real.exp 1 * Real.sqrt (q - t : ℕ) * (((q - t : ℕ) : ℝ) / Real.exp 1) ^ (q - t)) := by
      positivity
    have hstep : Real.sqrt (2 * Real.pi * q) * ((q : ℝ) / Real.exp 1) ^ q /
        ((Real.exp 1 * Real.sqrt t * ((t : ℝ) / Real.exp 1) ^ t) *
         (Real.exp 1 * Real.sqrt (q - t : ℕ) * (((q - t : ℕ) : ℝ) / Real.exp 1) ^ (q - t))) ≤
        (q.factorial : ℝ) / ((t.factorial : ℝ) * ((q - t).factorial : ℝ)) := by
      calc _ ≤ Real.sqrt (2 * Real.pi * q) * ((q : ℝ) / Real.exp 1) ^ q /
            ((t.factorial : ℝ) * ((q - t).factorial : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hup_prod
        _ ≤ _ := div_le_div_of_nonneg_right hlow (le_of_lt hden_pos)
    refine le_trans ?_ hstep
    have hsqrt_q : Real.sqrt (2 * Real.pi * (q : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (q : ℝ) :=
      Real.sqrt_mul (by positivity) (q : ℝ)
    have hsqrt_ge : Real.sqrt ((q - t : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast Nat.sub_le q t
    have hpow_q : ((q : ℝ) / Real.exp 1) ^ q =
        ((q : ℝ) / Real.exp 1) ^ t * ((q : ℝ) / Real.exp 1) ^ (q - t) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt htq)]
    have hcancel1 : ((q : ℝ) / Real.exp 1) ^ t / ((t : ℝ) / Real.exp 1) ^ t =
        ((q : ℝ) / (t : ℝ)) ^ t := by
      rw [← div_pow, div_div_div_cancel_right₀ (ne_of_gt he_pos)]
    have hcancel2 : ((q : ℝ) / Real.exp 1) ^ (q - t) / (((q - t : ℕ) : ℝ) / Real.exp 1) ^ (q - t) =
        ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t) := by
      rw [← div_pow, div_div_div_cancel_right₀ (ne_of_gt he_pos)]
    have hrearr :
        Real.sqrt (2 * Real.pi * q) * ((q : ℝ) / Real.exp 1) ^ q /
          ((Real.exp 1 * Real.sqrt t * ((t : ℝ) / Real.exp 1) ^ t) *
           (Real.exp 1 * Real.sqrt (q - t : ℕ) * (((q - t : ℕ) : ℝ) / Real.exp 1) ^ (q - t))) =
        (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt t *
          (Real.sqrt (q : ℝ) / Real.sqrt ((q - t : ℕ) : ℝ)) *
          (((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t)) := by
      rw [hsqrt_q, hpow_q, ← hcancel1, ← hcancel2]
      have h1 : Real.sqrt (t : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
      have h2 : Real.sqrt ((q - t : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqt_pos)
      have h3 : ((t : ℝ) / Real.exp 1) ^ t ≠ 0 := by positivity
      have h4 : (((q - t : ℕ) : ℝ) / Real.exp 1) ^ (q - t) ≠ 0 := by positivity
      field_simp
    rw [hrearr]
    have hratio_ge : 1 ≤ Real.sqrt (q : ℝ) / Real.sqrt ((q - t : ℕ) : ℝ) :=
      (one_le_div (Real.sqrt_pos.mpr hqt_pos)).mpr hsqrt_ge
    have hnonneg1 : 0 ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt t := by positivity
    have hnonneg2 : 0 ≤ ((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t) := by
      positivity
    calc (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt t *
          (((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t))
        = (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt t * 1 *
          (((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio_ge hnonneg1) hnonneg2
  -- Multiply by p^t * (1 - p)^(q - t) and rewrite as exp (-q * klDiv (t / q) p).
  set a : ℝ := (t : ℝ) / (q : ℝ)
  have ha_sub : 1 - a = ((q - t : ℕ) : ℝ) / (q : ℝ) := by
    dsimp [a]
    rw [Nat.cast_sub (le_of_lt htq)]
    field_simp
  have hexp_eq :
      (((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t)) *
        (p ^ t * (1 - p) ^ (q - t)) =
      Real.exp (-(q : ℝ) * klDiv a p) := by
    have h1 : ((q : ℝ) / (t : ℝ)) ^ t * p ^ t = (p / a) ^ t := by
      rw [← mul_pow]
      congr 1
      dsimp [a]; field_simp
    have h2 : ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t) * (1 - p) ^ (q - t) =
        ((1 - p) / (1 - a)) ^ (q - t) := by
      rw [← mul_pow]
      congr 1
      rw [ha_sub]; field_simp
    have hpa_pos : 0 < p / a := div_pos hp0 (div_pos ht_pos hq_pos)
    have h1pa_pos : 0 < (1 - p) / (1 - a) := by
      rw [ha_sub]; exact div_pos (by linarith) (div_pos hqt_pos hq_pos)
    calc (((q : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t)) *
          (p ^ t * (1 - p) ^ (q - t))
        = (((q : ℝ) / (t : ℝ)) ^ t * p ^ t) *
          (((q : ℝ) / ((q - t : ℕ) : ℝ)) ^ (q - t) * (1 - p) ^ (q - t)) := by ring
      _ = (p / a) ^ t * ((1 - p) / (1 - a)) ^ (q - t) := by rw [h1, h2]
      _ = Real.exp ((t : ℝ) * Real.log (p / a)) *
          Real.exp (((q - t : ℕ) : ℝ) * Real.log ((1 - p) / (1 - a))) := by
          rw [mul_comm (t : ℝ), Real.exp_mul, Real.exp_log hpa_pos, Real.rpow_natCast,
            mul_comm ((q - t : ℕ) : ℝ), Real.exp_mul, Real.exp_log h1pa_pos, Real.rpow_natCast]
      _ = Real.exp ((t : ℝ) * Real.log (p / a) +
          ((q - t : ℕ) : ℝ) * Real.log ((1 - p) / (1 - a))) := (Real.exp_add _ _).symm
      _ = Real.exp (-(q : ℝ) * klDiv a p) := by
          congr 1
          have ht_eq : (t : ℝ) = (q : ℝ) * a := by dsimp [a]; field_simp
          have hqt_eq : ((q - t : ℕ) : ℝ) = (q : ℝ) * (1 - a) := by rw [ha_sub]; field_simp
          have hl1 : Real.log (p / a) = -Real.log (a / p) := by rw [← Real.log_inv, inv_div]
          have hl2 : Real.log ((1 - p) / (1 - a)) = -Real.log ((1 - a) / (1 - p)) := by
            rw [← Real.log_inv, inv_div]
          rw [ht_eq, hqt_eq, hl1, hl2, klDiv]
          ring
  rw [binomTerm_eq]
  have hmul := mul_le_mul_of_nonneg_right hchoose_ge (show 0 ≤ p ^ t * (1 - p) ^ (q - t) by
    have : 0 ≤ 1 - p := by linarith
    positivity)
  rw [mul_assoc, hexp_eq] at hmul
  linarith

/-! ### Counterexample 2: Disproof of Literal Lemma 12 (`lem:prune-and-rank-stage-2`) -/

private theorem card_fin_Ico_filter {N : ℕ} (a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter fun u : Fin N ↦ a ≤ u.val ∧ u.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
  · intro u hu
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  · intro u₁ _ u₂ _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

private theorem card_fin_Icc_filter {N : ℕ} (a b : ℕ) (hb : b < N) :
    (Finset.univ.filter fun u : Fin N ↦ a ≤ u.val ∧ u.val ≤ b).card = b + 1 - a := by
  have h := card_fin_Ico_filter (N := N) a (b + 1) (by omega)
  convert h using 2
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem card_fin_lt_filter {N : ℕ} (b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter fun u : Fin N ↦ u.val < b).card = b := by
  have h := card_fin_Ico_filter (N := N) 0 b hb
  simpa using h

/-- Adversarial comparison graph on `Fin N` with `k` corrupted elements (`1 .. k`), uncorrupted
maximum `0` of rank `k`, and `2 * k + M` other elements (`1 .. 2 * k + M`) each of rank at
most `k + M`. -/
def advStage2Graph (k M N : ℕ) : CompGraph N := fun p ↦
  if p.fst.val = 0 ∧ p.snd.val ≤ k then true
  else if 1 ≤ p.fst.val ∧ p.fst.val ≤ k ∧ k + M < p.snd.val ∧ p.snd.val ≤ 2 * k + M then
    decide (p.fst.val + k + M ≤ p.snd.val)
  else false

/-- Valid `Instance N k` on `advStage2Graph k M N` with corrupted set `{1, ..., k}` and
uncorrupted maximum `0`. -/
def advStage2Instance (k M N : ℕ) (hN : 2 * k + M + 1 ≤ N) : Instance N k where
  graph := advStage2Graph k M N
  corrupted := Finset.univ.filter fun u : Fin N ↦ 1 ≤ u.val ∧ u.val ≤ k
  card_corrupted := by
    rw [card_fin_Icc_filter 1 k (by omega)]
    omega
  uncorrupted_trans := by
    have hgt_unc : ∀ u v : Fin N,
        ¬ (1 ≤ u.val ∧ u.val ≤ k) → ¬ (1 ≤ v.val ∧ v.val ≤ k) →
        ((advStage2Graph k M N).gt u v ↔ u.val < v.val) := by
      intro u v hu hv
      by_cases hlt : u < v
      · rw [CompGraph.gt_of_lt_iff _ hlt]
        have huv : u.val < v.val := hlt
        simp only [advStage2Graph, huv, iff_true]
        split_ifs with h1 h2
        · omega
        · omega
        · rfl
      · by_cases hgt : v < u
        · rw [CompGraph.gt_of_gt_iff _ hgt]
          have hvu : v.val < u.val := hgt
          simp only [advStage2Graph, show ¬ u.val < v.val by omega, iff_false]
          split_ifs with h1 h2
          · omega
          · omega
          · simp
        · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst heq
          simp [CompGraph.gt_irrefl]
    intro u hu v hv w hw huv hvw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw
    rw [hgt_unc u v hu hv] at huv
    rw [hgt_unc v w hv hw] at hvw
    rw [hgt_unc u w hu hw]
    exact lt_trans huv hvw

theorem advStage2Instance_max {k M N : ℕ} (hN : 2 * k + M + 1 ≤ N) :
    (advStage2Instance k M N hN).max (by omega) = ⟨0, by omega⟩ := by
  symm
  refine Instance.eq_max_of_gt_uncorrupted _ (by omega) ?_ ?_
  · simp [advStage2Instance]
  · intro u hu hne
    simp only [advStage2Instance, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu_gt : k < u.val := by
      have : u.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    have hlt : (⟨0, by omega⟩ : Fin N) < u := by change 0 < u.val; omega
    rw [show (advStage2Instance k M N hN).graph = advStage2Graph k M N from rfl,
      CompGraph.gt_of_lt_iff _ hlt]
    simp [advStage2Graph, show ¬ u.val ≤ k by omega]

theorem advStage2Graph_rank_zero {k M N : ℕ} (hN : 2 * k + M + 1 ≤ N) :
    (advStage2Graph k M N).rank ⟨0, by omega⟩ = k := by
  have hfilt : (Finset.univ.filter fun v : Fin N ↦
      (advStage2Graph k M N).gt v ⟨0, by omega⟩) =
      Finset.univ.filter fun v : Fin N ↦ 1 ≤ v.val ∧ v.val ≤ k := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv0 : v.val = 0
    · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv_eq]
      simp [CompGraph.gt_irrefl]
    · have hgt : (⟨0, by omega⟩ : Fin N) < v := by change 0 < v.val; omega
      rw [CompGraph.gt_of_gt_iff _ hgt]
      simp only [advStage2Graph]
      by_cases hvk : v.val ≤ k
      · simp [hvk]; omega
      · simp [hvk]
  rw [CompGraph.rank_eq_inDeg_univ, CompGraph.inDeg_eq_card_filter, hfilt]
  exact (advStage2Instance k M N hN).card_corrupted

theorem advStage2Graph_rank_top_le {k M N : ℕ} (hN : 2 * k + M + 1 ≤ N)
    {v : Fin N} (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ 2 * k + M) :
    (advStage2Graph k M N).rank v ≤ k + M := by
  by_cases hvk : v.val ≤ k
  · -- Corrupted element b_t (1 ≤ v.val ≤ k): beaten by {1..v.val-1} and {v.val+k+M..2k+M}.
    have hsub : (Finset.univ.filter fun u : Fin N ↦ (advStage2Graph k M N).gt u v) ⊆
        (Finset.univ.filter fun u : Fin N ↦ 1 ≤ u.val ∧ u.val < v.val) ∪
        (Finset.univ.filter fun u : Fin N ↦ v.val + k + M ≤ u.val ∧ u.val ≤ 2 * k + M) := by
      intro u hu
      have hgt : (advStage2Graph k M N).gt u v := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlt : u < v
      · rw [CompGraph.gt_of_lt_iff _ hlt] at hgt
        simp only [advStage2Graph] at hgt
        have huv : u.val < v.val := hlt
        by_cases hu0 : u.val = 0
        · simp [hu0, hvk] at hgt
        · exact Or.inl ⟨Finset.mem_univ _, by omega, huv⟩
      · have hgt' : v < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (CompGraph.gt_ne hgt))
        rw [CompGraph.gt_of_gt_iff _ hgt'] at hgt
        simp only [advStage2Graph] at hgt
        by_cases hcond : k + M < u.val ∧ u.val ≤ 2 * k + M
        · have hdec : v.val + k + M ≤ u.val := by
            have hcond_all : 1 ≤ v.val ∧ v.val ≤ k ∧ k + M < u.val ∧ u.val ≤ 2 * k + M :=
              ⟨hv1, hvk, hcond.1, hcond.2⟩
            simpa [show v.val ≠ 0 by omega, hcond_all] using hgt
          exact Or.inr ⟨Finset.mem_univ _, hdec, hcond.2⟩
        · have : ¬ (1 ≤ v.val ∧ v.val ≤ k ∧ k + M < u.val ∧ u.val ≤ 2 * k + M) := by omega
          simp [show v.val ≠ 0 by omega, this] at hgt
    have hc1 : (Finset.univ.filter fun u : Fin N ↦ 1 ≤ u.val ∧ u.val < v.val).card ≤ v.val - 1 := by
      rw [card_fin_Ico_filter 1 v.val (by omega)]
    have hc2 : (Finset.univ.filter fun u : Fin N ↦
        v.val + k + M ≤ u.val ∧ u.val ≤ 2 * k + M).card ≤ k + 1 - v.val := by
      rw [card_fin_Icc_filter (v.val + k + M) (2 * k + M) (by omega)]
      omega
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [CompGraph.rank_eq_inDeg_univ, CompGraph.inDeg_eq_card_filter]
    omega
  · -- Top uncorrupted element u_j (k < v.val ≤ 2k + M).
    by_cases hvm : v.val ≤ k + M
    · -- Only elements with index < v.val can beat v (at most v.val ≤ k + M).
      have hsub : (Finset.univ.filter fun u : Fin N ↦ (advStage2Graph k M N).gt u v) ⊆
          Finset.univ.filter fun u : Fin N ↦ u.val < v.val := by
        intro u hu
        have hgt : (advStage2Graph k M N).gt u v := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hvu : v < u := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (CompGraph.gt_ne hgt))
        rw [CompGraph.gt_of_gt_iff _ hvu] at hgt
        simp only [advStage2Graph] at hgt
        split_ifs at hgt with h1 h2 <;> simp_all
      have hcard : (Finset.univ.filter fun u : Fin N ↦ u.val < v.val).card = v.val :=
        card_fin_lt_filter v.val (by omega)
      rw [CompGraph.rank_eq_inDeg_univ, CompGraph.inDeg_eq_card_filter]
      have := Finset.card_le_card hsub
      omega
    · -- k + M < v.val ≤ 2k + M: beaten by {0}, {v.val - k - M + 1 .. k}, and {k + 1 .. v.val - 1}.
      have hsub : (Finset.univ.filter fun u : Fin N ↦ (advStage2Graph k M N).gt u v) ⊆
          (Finset.univ.filter fun u : Fin N ↦ u.val = 0) ∪
          (Finset.univ.filter fun u : Fin N ↦ v.val - k - M < u.val ∧ u.val < v.val) := by
        intro u hu
        have hgt : (advStage2Graph k M N).gt u v := (Finset.mem_filter.mp hu).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hlt : u < v
        · have huv : u.val < v.val := hlt
          by_cases hu0 : u.val = 0
          · exact Or.inl ⟨Finset.mem_univ _, hu0⟩
          · rw [CompGraph.gt_of_lt_iff _ hlt] at hgt
            simp only [advStage2Graph] at hgt
            by_cases huk : u.val ≤ k
            · have hcond : 1 ≤ u.val ∧ u.val ≤ k ∧ k + M < v.val ∧ v.val ≤ 2 * k + M := by omega
              simp [show ¬ (u.val = 0 ∧ v.val ≤ k) by omega, hcond] at hgt
              exact Or.inr ⟨Finset.mem_univ _, by omega, huv⟩
            · exact Or.inr ⟨Finset.mem_univ _, by omega, huv⟩
        · have hvu : v < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (CompGraph.gt_ne hgt))
          rw [CompGraph.gt_of_gt_iff _ hvu] at hgt
          simp only [advStage2Graph] at hgt
          split_ifs at hgt with h1 h2 <;> simp_all
      have hc0 : (Finset.univ.filter fun u : Fin N ↦ u.val = 0).card ≤ 1 := by
        have hsub0 : (Finset.univ.filter fun u : Fin N ↦ u.val = 0) ⊆ {⟨0, by omega⟩} := by
          intro u hu
          rw [Finset.mem_singleton]
          exact Fin.ext (Finset.mem_filter.mp hu).2
        exact le_trans (Finset.card_le_card hsub0) (by simp)
      have hc1 : (Finset.univ.filter fun u : Fin N ↦
          v.val - k - M < u.val ∧ u.val < v.val).card ≤ k + M - 1 := by
        have heq : (Finset.univ.filter fun u : Fin N ↦
            v.val - k - M < u.val ∧ u.val < v.val) =
            Finset.univ.filter fun u : Fin N ↦ v.val - k - M + 1 ≤ u.val ∧ u.val < v.val := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq, card_fin_Ico_filter (v.val - k - M + 1) v.val (by omega)]
        omega
      rw [CompGraph.rank_eq_inDeg_univ, CompGraph.inDeg_eq_card_filter]
      have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega

/-- 12-digit bounds on `log 2` via the 13-term series `log ((1 + x)/(1 - x)) = 2 ∑ x^(2j+1)/(2j+1)`
evaluated at `x = 1 / 3`. -/
private theorem log_two_bounds_d12 :
    (0.693147180559 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.693147180560 : ℝ) := by
  let f : ℝ → ℝ := fun x ↦
    Real.log (1 + x) - Real.log (1 - x) -
      2 * ∑ j ∈ Finset.range 13, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (2 * x ^ 26 / (1 - x ^ 2)) x := by
    intro x hx
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log h1px
    have hd2 : HasDerivAt (fun t ↦ Real.log (1 - t)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).log h1mx
    have hd3 : HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.range 13, t ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range 13, x ^ (2 * j)) x := by
      have hterm : ∀ j ∈ Finset.range 13,
          HasDerivAt (fun t : ℝ ↦ t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (x ^ (2 * j)) x := by
        intro j _
        have hpos : (2 * j + 1 : ℝ) ≠ 0 := by positivity
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * j + 1))
            (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j) * 1) x := (hasDerivAt_id x).pow (2 * j + 1)
        convert hp.div_const (2 * j + 1 : ℝ) using 1
        push_cast
        field_simp
      exact HasDerivAt.fun_sum hterm
    have hsum_val : (1 - x ^ 2) * ∑ j ∈ Finset.range 13, x ^ (2 * j) = 1 - x ^ 26 := by
      have hrew : ∑ j ∈ Finset.range 13, x ^ (2 * j) = ∑ j ∈ Finset.range 13, (x ^ 2) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← pow_mul]
      rw [hrew, mul_comm, geom_sum_mul_neg]
      ring
    convert (hd1.sub hd2).sub (hd3.const_mul 2) using 1
    have hsum_eq : ∑ j ∈ Finset.range 13, x ^ (2 * j) = (1 - x ^ 26) / (1 - x ^ 2) :=
      eq_div_of_mul_eq h1mx2 (by rw [mul_comm]; exact hsum_val)
    rw [hsum_eq]
    field_simp
    ring
  have hf0 : f 0 = 0 := by
    simp [f, Finset.sum_range_succ]
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
    · exact fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      exact div_nonneg (by positivity) (le_of_lt h1mx2)
  have hf_ge : 0 ≤ f (1 / 3) := by
    rw [← hf0]
    exact hf_mono (by norm_num) (by norm_num) (by norm_num)
  let g : ℝ → ℝ := fun x ↦ x ^ 27 / 12 - f x
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt g ((9 / 4 : ℝ) * x ^ 26 - 2 * x ^ 26 / (1 - x ^ 2)) x := by
    intro x hx
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 27 / 12) ((9 / 4 : ℝ) * x ^ 26) x := by
      have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 27) (((27 : ℕ) : ℝ) * x ^ 26 * 1) x :=
        (hasDerivAt_id x).pow 27
      convert h0.div_const (12 : ℝ) using 1
      norm_num
      ring
    exact hp.sub (hf_deriv x hx)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      have hden_ge : (8 / 9 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hden_pos : (0 : ℝ) < 1 - x ^ 2 := by linarith
      have hdiv : 2 * x ^ 26 / (1 - x ^ 2) ≤ (9 / 4 : ℝ) * x ^ 26 := by
        rw [div_le_iff₀ hden_pos]
        have hx26 : 0 ≤ x ^ 26 := by positivity
        nlinarith
      linarith
  have hg_ge : 0 ≤ g (1 / 3) := by
    have hg0 : g 0 = 0 := by simp [g, hf0]
    rw [← hg0]
    exact hg_mono (by norm_num) (by norm_num) (by norm_num)
  have hlog_eq : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  dsimp [f, g] at hf_ge hg_ge
  rw [hlog_eq] at hf_ge hg_ge
  have hsum_lo : (0.693147180559 : ℝ) <
      2 * ∑ j ∈ Finset.range 13, ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hsum_hi :
      2 * ∑ j ∈ Finset.range 13, ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
        (1 / 3 : ℝ) ^ 27 / 12 < (0.693147180560 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  constructor <;> linarith

/-- Exact sample count bounds for `k = 2^28`, `c = 1 / 2`:
`3 * (2^28)^(2 * (1/2)) * log (2^28) ∈ (15629483477, 15629483478)`. -/
theorem lemma12_counterexample_sample_count :
    let k : ℕ := 2 ^ 28
    Nat.floor (3 * (k : ℝ) ^ (2 * (1 / 2 : ℝ)) * Real.log k) = 15629483477 ∧
    Nat.ceil (3 * (k : ℝ) ^ (2 * (1 / 2 : ℝ)) * Real.log k) = 15629483478 := by
  intro k
  have hk_val : (k : ℝ) = (2 : ℝ) ^ (28 : ℕ) := by norm_num [k]
  have hlog : Real.log (k : ℝ) = 28 * Real.log 2 := by
    rw [hk_val, Real.log_pow]
    ring
  have hexpr : 3 * (k : ℝ) ^ (2 * (1 / 2 : ℝ)) * Real.log k = 22548578304 * Real.log 2 := by
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, hlog]
    norm_num [k]
    ring
  obtain ⟨hlog_lo, hlog_hi⟩ := log_two_bounds_d12
  have hlo : (15629483477 : ℝ) < 22548578304 * Real.log 2 := by linarith
  have hhi : 22548578304 * Real.log 2 < (15629483478 : ℝ) := by linarith
  rw [hexpr]
  constructor
  · exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  · exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Monotonicity of binomial upper tail probability in the success parameter `p`. -/
private theorem binom_tail_mono_p {q τ : ℕ} {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (h12 : p₁ ≤ p₂)
    (hp2 : p₂ ≤ 1) :
    ∑ m ∈ Finset.Icc τ q, binomTerm q m p₁ ≤ ∑ m ∈ Finset.Icc τ q, binomTerm q m p₂ := by
  -- Prove by induction on q using the Pascal recurrence for the binomial tail.
  induction q generalizing τ with
  | zero =>
    cases τ with
    | zero => simp [binomTerm_zero_zero]
    | succ τ => simp
  | succ q ih =>
    cases τ with
    | zero =>
      have hfull : ∀ p : ℝ, ∑ m ∈ Finset.Icc 0 (q + 1), binomTerm (q + 1) m p = 1 := by
        intro p
        have hIcc : Finset.Icc 0 (q + 1) = Finset.range (q + 2) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_range]; omega
        rw [hIcc]
        have hbin := add_pow p (1 - p) (q + 1)
        rw [add_sub_cancel, one_pow] at hbin
        change ∑ m ∈ Finset.range (q + 1 + 1), binomTerm (q + 1) m p = 1
        rw [hbin]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [binomTerm_eq]
        ring
      rw [hfull p₁, hfull p₂]
    | succ τ =>
      have hrec : ∀ p : ℝ,
          ∑ m ∈ Finset.Icc (τ + 1) (q + 1), binomTerm (q + 1) m p =
          (1 - p) * ∑ m ∈ Finset.Icc (τ + 1) q, binomTerm q m p +
          p * ∑ m ∈ Finset.Icc τ q, binomTerm q m p := by
        intro p
        have hshift : ∑ m ∈ Finset.Icc (τ + 1) (q + 1), binomTerm (q + 1) m p =
            ∑ m ∈ Finset.Icc τ q, binomTerm (q + 1) (m + 1) p := by
          refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
          · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
          · intro b hb; rw [Finset.mem_Icc] at hb
            exact ⟨b + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm
            rw [Nat.sub_add_cancel (by omega)]
        rw [hshift]
        have hsplit : ∑ m ∈ Finset.Icc τ q, binomTerm (q + 1) (m + 1) p =
            ∑ m ∈ Finset.Icc τ q,
              (p * binomTerm q m p + (1 - p) * binomTerm q (m + 1) p) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmq : m ≤ q := (Finset.mem_Icc.mp hm).2
          rw [binomTerm_eq, binomTerm_eq, binomTerm_eq]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]
          by_cases hlt : m < q
          · have hsub1 : q + 1 - (m + 1) = q - m := by omega
            have hsub2 : q - m = (q - (m + 1)) + 1 := by omega
            rw [hsub1, hsub2, pow_succ p m, pow_succ (1 - p) (q - (m + 1))]
            ring
          · have heq : m = q := by omega
            subst m
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q)]
            simp [pow_succ]
            ring
        rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have htail : ∑ m ∈ Finset.Icc τ q, binomTerm q (m + 1) p =
            ∑ m ∈ Finset.Icc (τ + 1) q, binomTerm q m p := by
          by_cases hτq : τ ≤ q
          · have h1 : Finset.Icc τ q = insert q (Finset.Icc τ (q - 1)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            by_cases hlt : τ < q
            · have hnot : q ∉ Finset.Icc τ (q - 1) := by simp only [Finset.mem_Icc]; omega
              rw [h1, Finset.sum_insert hnot]
              have h0 : binomTerm q (q + 1) p = 0 :=
                binomTerm_eq_zero_of_lt (Nat.lt_succ_self q) p
              rw [h0, zero_add]
              refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
              · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
              · intro a _ b _ h; omega
              · intro b hb; rw [Finset.mem_Icc] at hb
                exact ⟨b - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
              · intro _ _; rfl
            · have heq : τ = q := by omega
              subst τ
              simp [binomTerm_eq_zero_of_lt (Nat.lt_succ_self q) p]
          · have he1 : Finset.Icc τ q = ∅ := Finset.Icc_eq_empty (by omega)
            have he2 : Finset.Icc (τ + 1) q = ∅ := Finset.Icc_eq_empty (by omega)
            rw [he1, he2]
            simp
        rw [htail]
        ring
      rw [hrec p₁, hrec p₂]
      have hge1 : ∑ m ∈ Finset.Icc (τ + 1) q, binomTerm q m p₁ ≤
          ∑ m ∈ Finset.Icc τ q, binomTerm q m p₁ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦
          binomTerm_nonneg q m hp1 (le_trans h12 hp2))
        rw [Finset.mem_Icc] at hm ⊢; omega
      have hih1 := ih (τ := τ + 1)
      have hih2 := ih (τ := τ)
      nlinarith

/-- Pure numeric upper tail bound for each top element `v ∈ W` in
`stage2_literal_counterexample`. -/
private theorem stage2_ce_tail_upper {q : ℕ}
    (hq : q = 15629483477 ∨ q = 15629483478) :
    ∑ m ∈ Finset.Icc 958650 q,
      binomTerm q m (((2 ^ 28 + 100000 : ℕ) : ℝ) / ((2 ^ 42 - 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / (2 : ℝ) ^ (14 : ℕ) := by
  have hq_lo : (15629483477 : ℝ) ≤ (q : ℝ) := by rcases hq with rfl | rfl <;> norm_num
  have hq_hi : (q : ℝ) ≤ (15629483478 : ℝ) := by rcases hq with rfl | rfl <;> norm_num
  have hq_pos : 0 < q := by rcases hq with rfl | rfl <;> omega
  set τ : ℕ := 958650
  set pu : ℝ := ((2 ^ 28 + 100000 : ℕ) : ℝ) / ((2 ^ 42 - 1 : ℕ) : ℝ)
  have hpu_pos : 0 < pu := by unfold pu; norm_num
  have hpu_lt1 : pu < 1 := by unfold pu; norm_num
  have ha1_gt : pu < (τ : ℝ) / (q : ℝ) := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
    have hpu_hi : pu ≤ 0.0000610579 := by unfold pu; norm_num
    have : (q : ℝ) * pu ≤ 15629483478 * 0.0000610579 :=
      mul_le_mul hq_hi hpu_hi (le_of_lt hpu_pos) (by positivity)
    norm_num [τ]
    linarith
  have ha1_le_half : (τ : ℝ) / (q : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
    norm_num [τ]
    linarith [hq_lo]
  have hcher := binom_tail_le_exp_neg_kl hq_pos hpu_pos hpu_lt1 ha1_gt (by linarith)
  have hkl := klDiv_ge_sq_div hpu_pos (le_of_lt ha1_gt) ha1_le_half
  have hexp_ge : 14 * Real.log 2 ≤ (q : ℝ) * klDiv ((τ : ℝ) / (q : ℝ)) pu := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hkl (le_of_lt (Nat.cast_pos.mpr hq_pos)))
    have hlog2 := Real.log_two_lt_d9
    have hnum : (9.71 : ℝ) ≤ (q : ℝ) * (((τ : ℝ) / (q : ℝ) - pu) ^ 2 /
        (2 * ((τ : ℝ) / (q : ℝ)) * (1 - (τ : ℝ) / (q : ℝ)))) := by
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq_pos)
      have h1a_pos : (0 : ℝ) < 1 - (τ : ℝ) / (q : ℝ) := by linarith
      have hden_pos : (0 : ℝ) < 2 * ((τ : ℝ) / (q : ℝ)) * (1 - (τ : ℝ) / (q : ℝ)) := by
        have : (0 : ℝ) < (τ : ℝ) / (q : ℝ) :=
          div_pos (by norm_num [τ]) (Nat.cast_pos.mpr hq_pos)
        positivity
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      have heq1 : (q : ℝ) * ((τ : ℝ) / (q : ℝ) - pu) ^ 2 =
          ((τ : ℝ) - (q : ℝ) * pu) ^ 2 / (q : ℝ) := by field_simp
      have heq2 : 9.71 * (2 * ((τ : ℝ) / (q : ℝ)) * (1 - (τ : ℝ) / (q : ℝ))) =
          9.71 * (2 * (τ : ℝ) * ((q : ℝ) - (τ : ℝ))) / (q : ℝ) ^ 2 := by field_simp
      rw [heq1, heq2]
      have hclear : 9.71 * (2 * (τ : ℝ) * ((q : ℝ) - (τ : ℝ))) ≤
          (q : ℝ) * ((τ : ℝ) - (q : ℝ) * pu) ^ 2 := by
        have hpu_hi : pu ≤ 0.0000610579 := by unfold pu; norm_num
        have hgap_lo : (4346.5 : ℝ) ≤ (τ : ℝ) - (q : ℝ) * pu := by
          have : (q : ℝ) * pu ≤ 15629483478 * 0.0000610579 :=
            mul_le_mul hq_hi hpu_hi (le_of_lt hpu_pos) (by positivity)
          norm_num [τ]
          linarith
        have hsq_lo : (4346.5 : ℝ) ^ 2 ≤ ((τ : ℝ) - (q : ℝ) * pu) ^ 2 := by nlinarith
        have hrhs_lo : 15629483477 * (4346.5 : ℝ) ^ 2 ≤
            (q : ℝ) * ((τ : ℝ) - (q : ℝ) * pu) ^ 2 := by nlinarith
        have hlhs_hi : 9.71 * (2 * (τ : ℝ) * ((q : ℝ) - (τ : ℝ))) ≤
            9.71 * (2 * 958650 * (15629483478 - 958650)) := by
          norm_num [τ]
          linarith [hq_hi]
        norm_num at hrhs_lo hlhs_hi
        linarith
      have hdiv := div_le_div_of_nonneg_right hclear (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
      have hr_eq : (q : ℝ) * ((τ : ℝ) - (q : ℝ) * pu) ^ 2 / (q : ℝ) ^ 2 =
          ((τ : ℝ) - (q : ℝ) * pu) ^ 2 / (q : ℝ) := by field_simp
      linarith
    linarith
  calc ∑ m ∈ Finset.Icc τ q, binomTerm q m pu
      ≤ Real.exp (-(q : ℝ) * klDiv ((τ : ℝ) / (q : ℝ)) pu) := hcher
    _ ≤ Real.exp (-(14 * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = (1 : ℝ) / (2 : ℝ) ^ (14 : ℕ) := by
        rw [Real.exp_neg, show (14 : ℝ) * Real.log 2 = ((14 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

/-- Pure numeric Stirling lower bound for each term `m ∈ [958650, 958849]` in
`stage2_literal_counterexample`. -/
private theorem stage2_ce_term_lower {q m : ℕ}
    (hq : q = 15629483477 ∨ q = 15629483478) (hm1 : 958650 ≤ m) (hm2 : m ≤ 958849) :
    (33 / 100000 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ≤
      binomTerm q m (((2 ^ 28 : ℕ) : ℝ) / ((2 ^ 42 - 1 : ℕ) : ℝ)) := by
  have hq_lo : (15629483477 : ℝ) ≤ (q : ℝ) := by rcases hq with rfl | rfl <;> norm_num
  have hq_hi : (q : ℝ) ≤ (15629483478 : ℝ) := by rcases hq with rfl | rfl <;> norm_num
  have hq_pos : 0 < q := by rcases hq with rfl | rfl <;> omega
  have hm_lt_q : m < q := by rcases hq with rfl | rfl <;> omega
  set pm : ℝ := ((2 ^ 28 : ℕ) : ℝ) / ((2 ^ 42 - 1 : ℕ) : ℝ)
  have hpm_pos : 0 < pm := by unfold pm; norm_num
  have hpm_lt1 : pm < 1 := by unfold pm; norm_num
  have hst := binomTerm_ge_stirling (q := q) (t := m) (p := pm) (by omega) hm_lt_q hpm_pos hpm_lt1
  have hpref : (33 / 100000 : ℝ) ≤
      (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt m := by
    have hpi : (2.5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
      exact Real.sqrt_le_sqrt (by have := Real.pi_gt_d2; linarith)
    have he : Real.exp 1 ≤ 2.72 := by
      have := Real.exp_one_lt_d9; linarith
    have he2 : (Real.exp 1) ^ 2 ≤ 2.72 ^ 2 := by
      have := Real.exp_pos 1; nlinarith
    have hfrac : (33 / 100 : ℝ) ≤ Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ 1000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ 1000 ^ 2 by omega))
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    calc (33 / 100000 : ℝ) = (33 / 100 : ℝ) / 1000 := by norm_num
      _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / 1000 := by linarith
      _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt m :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_m
  have hpm_lo : (0.00006103515 : ℝ) ≤ pm := by unfold pm; norm_num
  have hpm_hi : pm ≤ 0.0000610352 := by unfold pm; norm_num
  have hm_lo : (958650 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_hi : (m : ℝ) ≤ 958849 := by exact_mod_cast hm2
  have ha_ge : pm ≤ (m : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
    have hmul : pm * (q : ℝ) ≤ 0.0000610352 * 15629483478 :=
      mul_le_mul hpm_hi hq_hi (by positivity) (by norm_num)
    have hnum : (0.0000610352 : ℝ) * 15629483478 ≤ 958650 := by norm_num
    exact le_trans (le_trans hmul hnum) hm_lo
  have ha_le_half : (m : ℝ) / (q : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
    linarith
  have hkl := klDiv_le_sq_div hpm_pos ha_ge ha_le_half
  have hkl_ub : (q : ℝ) * klDiv ((m : ℝ) / (q : ℝ)) pm ≤ 23 * Real.log 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hkl (le_of_lt (Nat.cast_pos.mpr hq_pos))) ?_
    have hlog2 := Real.log_two_gt_d9
    have hnum : (q : ℝ) * (((m : ℝ) / (q : ℝ) - pm) ^ 2 / (2 * pm * (1 - pm))) ≤ 15.9 := by
      have hden_pos : 0 < 2 * pm * (1 - pm) := by nlinarith
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      have hdiff_hi : (m : ℝ) - (q : ℝ) * pm ≤ 4903 := by
        have hmul : 15629483477 * 0.00006103515 ≤ (q : ℝ) * pm :=
          mul_le_mul hq_lo hpm_lo (by norm_num) (by positivity)
        calc (m : ℝ) - (q : ℝ) * pm
            ≤ 958849 - 15629483477 * 0.00006103515 := sub_le_sub hm_hi hmul
          _ ≤ 4903 := by norm_num
      have hdiff_nn : 0 ≤ (m : ℝ) - (q : ℝ) * pm := by
        have := (le_div_iff₀ (Nat.cast_pos.mpr hq_pos)).mp ha_ge
        linarith
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq_pos)
      have hlhs_eq : (q : ℝ) * ((m : ℝ) / (q : ℝ) - pm) ^ 2 =
          ((m : ℝ) - (q : ℝ) * pm) ^ 2 / (q : ℝ) := by field_simp
      rw [hlhs_eq, div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
      have hsq : ((m : ℝ) - (q : ℝ) * pm) ^ 2 ≤ 4903 ^ 2 := by nlinarith
      have hrhs_lo : 15.9 * (2 * 0.00006103515 * (1 - 0.0000610352)) * 15629483477 ≤
          15.9 * (2 * pm * (1 - pm)) * (q : ℝ) := by
        have h1 : 0.00006103515 * (1 - 0.0000610352) ≤ pm * (1 - pm) := by nlinarith
        nlinarith
      norm_num at hsq hrhs_lo
      linarith
    linarith
  have hexp_ge : (1 : ℝ) / (2 : ℝ) ^ (23 : ℕ) ≤
      Real.exp (-(q : ℝ) * klDiv ((m : ℝ) / (q : ℝ)) pm) := by
    calc (1 : ℝ) / (2 : ℝ) ^ (23 : ℕ)
        = Real.exp (-(23 * Real.log 2)) := by
          rw [Real.exp_neg, show (23 : ℝ) * Real.log 2 = ((23 : ℕ) : ℝ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
      _ ≤ Real.exp (-(q : ℝ) * klDiv ((m : ℝ) / (q : ℝ)) pm) :=
          Real.exp_le_exp.mpr (by linarith)
  exact le_trans (mul_le_mul hpref hexp_ge (by positivity) (by positivity)) hst

/-- General Markov + independence lower bound for Stage 2: kept parametric in `N, q` so Lean
never reduces large concrete numeral domains inside the measure-splitting proof. -/
private theorem stage2_event_markov {N q : ℕ} (hN2 : 2 ≤ (Finset.univ : Finset (Fin N)).card)
    (G : CompGraph N) (W : Finset (Fin N)) (x_m : Fin N) (hxm_notW : x_m ∉ W)
    (τ Tsize : ℕ) (hT_le : Tsize ≤ W.card) {p_m p_w : ℝ} (hpm_nn : 0 ≤ p_m)
    (hpm_lb : p_m < ((elemSampleDist (Finset.univ : Finset (Fin N)) hN2 x_m q).toOuterMeasure
      {A | τ ≤ sampleRank G Finset.univ x_m A}).toReal)
    (hpw_ub : ∀ v ∈ W,
      ((elemSampleDist (Finset.univ : Finset (Fin N)) hN2 v q).toOuterMeasure
        {A | τ ≤ sampleRank G Finset.univ v A}).toReal ≤ p_w)
    (hmarkov_bound : (W.card : ℝ) * p_w ≤ ((W.card - Tsize + 1 : ℕ) : ℝ) * (1 / 2)) :
    p_m * (1 / 2) <
      ((stage2SampleDist (Finset.univ : Finset (Fin N)) hN2 q).toOuterMeasure
        {ω | Tsize ≤ (Finset.univ.filter fun v : Fin N ↦
          sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩) <
          sampleRank G Finset.univ x_m (ω ⟨x_m, Finset.mem_univ _⟩)).card}).toReal := by
  classical
  set μ := stage2SampleDist (Finset.univ : Finset (Fin N)) hN2 q
  set Em : Set (ElemSample (Finset.univ : Finset (Fin N)) x_m q) :=
    {A | τ ≤ sampleRank G Finset.univ x_m A}
  set Erest : Set (Stage2Sample (Finset.univ : Finset (Fin N)) q) :=
    {ω | Tsize ≤ (W.filter fun v ↦
      sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩) < τ).card}
  have hsub_fail : {ω : Stage2Sample (Finset.univ : Finset (Fin N)) q |
      ω ⟨x_m, Finset.mem_univ _⟩ ∈ Em ∧ ω ∈ Erest} ⊆
      {ω | Tsize ≤ (Finset.univ.filter fun v : Fin N ↦
        sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩) <
        sampleRank G Finset.univ x_m (ω ⟨x_m, Finset.mem_univ _⟩)).card} := by
    intro ω ⟨hm_ge, hW_ge⟩
    refine le_trans hW_ge (Finset.card_le_card fun v hv ↦ ?_)
    obtain ⟨_, hv_lt⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_lt_of_le hv_lt hm_ge⟩
  have hrest_indep : ∀ ω₁ ω₂ : Stage2Sample (Finset.univ : Finset (Fin N)) q,
      (∀ u : {v : Fin N // v ∈ (Finset.univ : Finset (Fin N))},
        u ≠ ⟨x_m, Finset.mem_univ _⟩ → ω₁ u = ω₂ u) → (ω₁ ∈ Erest ↔ ω₂ ∈ Erest) := by
    intro ω₁ ω₂ heq
    have hfilt : (W.filter fun v ↦
        sampleRank G Finset.univ v (ω₁ ⟨v, Finset.mem_univ _⟩) < τ) =
        (W.filter fun v ↦
        sampleRank G Finset.univ v (ω₂ ⟨v, Finset.mem_univ _⟩) < τ) := by
      refine Finset.filter_congr fun v hv ↦ ?_
      have hne : (⟨v, Finset.mem_univ _⟩ : {u : Fin N // u ∈ Finset.univ}) ≠
          ⟨x_m, Finset.mem_univ _⟩ := by
        intro h
        have hvx : v = x_m := congrArg Subtype.val h
        exact hxm_notW (hvx ▸ hv)
      rw [heq ⟨v, Finset.mem_univ _⟩ hne]
    simp only [Erest, Set.mem_ofPred_eq, hfilt]
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_fail
  have hind : (μ.toOuterMeasure {ω | ω ⟨x_m, Finset.mem_univ _⟩ ∈ Em ∧ ω ∈ Erest}).toReal =
      ((elemSampleDist (Finset.univ : Finset (Fin N)) hN2 x_m q).toOuterMeasure Em).toReal *
        (μ.toOuterMeasure Erest).toReal :=
    stage2SampleDist_indep_rest (Finset.univ : Finset (Fin N)) hN2 q
      (Finset.mem_univ x_m) Em Erest hrest_indep
  have hFactor2 : (1 / 2 : ℝ) ≤ (μ.toOuterMeasure Erest).toReal := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Erest
    suffices hbad : (μ.toOuterMeasure Erestᶜ).toReal ≤ 1 / 2 by linarith
    have : ∀ u : {v : Fin N // v ∈ (Finset.univ : Finset (Fin N))},
        Nonempty {z : Fin N // z ∈ (Finset.univ : Finset (Fin N)).erase u.1} :=
      fun u ↦ nonempty_erase_of_two_le_card hN2 u.1
    set B := W.card - Tsize + 1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmarkov : (B : ℝ) * (μ.toOuterMeasure Erestᶜ).toReal ≤
        ∑ v ∈ W, (μ.toOuterMeasure {ω : Stage2Sample (Finset.univ : Finset (Fin N)) q |
          τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)}).toReal := by
      have hμ_unif : μ = PMF.uniformOfFintype (Stage2Sample (Finset.univ : Finset (Fin N)) q) :=
        stage2SampleDist_eq_uniformOfFintype _ _ _
      rw [hμ_unif, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hrhs_unif : ∑ v ∈ W,
          ((PMF.uniformOfFintype (Stage2Sample (Finset.univ : Finset (Fin N)) q)).toOuterMeasure
            {ω | τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)}).toReal =
          ∑ v ∈ W, ((Finset.univ.filter fun ω : Stage2Sample (Finset.univ : Finset (Fin N)) q ↦
            ω ∈ {ω | τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)}).card : ℝ) /
            (Fintype.card (Stage2Sample (Finset.univ : Finset (Fin N)) q) : ℝ) :=
        Finset.sum_congr rfl fun v _ ↦
          Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal _
      rw [hrhs_unif, ← Finset.sum_div, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hcnt : B * (Finset.univ.filter fun ω : Stage2Sample (Finset.univ : Finset (Fin N)) q ↦
          ω ∈ Erestᶜ).card ≤
          ∑ v ∈ W, (Finset.univ.filter fun ω : Stage2Sample (Finset.univ : Finset (Fin N)) q ↦
            ω ∈ {ω | τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)}).card := by
        have hswap : ∑ v ∈ W,
            (Finset.univ.filter fun ω : Stage2Sample (Finset.univ : Finset (Fin N)) q ↦
              ω ∈ {ω | τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)}).card =
            ∑ ω : Stage2Sample (Finset.univ : Finset (Fin N)) q,
              (W.filter fun v ↦
                τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          rfl
        rw [hswap]
        calc B * (Finset.univ.filter fun ω : Stage2Sample (Finset.univ : Finset (Fin N)) q ↦
              ω ∈ Erestᶜ).card
            = ∑ _ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ Erestᶜ), B := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ Erestᶜ),
                (W.filter fun v ↦
                  τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)).card := by
              refine Finset.sum_le_sum fun ω hω ↦ ?_
              have hnot : ¬ (Tsize ≤ (W.filter fun v ↦
                  sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩) < τ).card) :=
                (Finset.mem_filter.mp hω).2
              have hpart :
                  (W.filter fun v ↦
                    sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩) < τ).card +
                  (W.filter fun v ↦
                    τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)).card =
                  W.card := by
                rw [← Finset.card_union_of_disjoint
                  (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
                congr 1
                ext v
                simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                · intro hv
                  exact (lt_or_ge _ _).imp (fun hlt ↦ ⟨hv, hlt⟩) (fun hge ↦ ⟨hv, hge⟩)
              omega
          _ ≤ ∑ ω : Stage2Sample (Finset.univ : Finset (Fin N)) q,
                (W.filter fun v ↦
                  τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      exact_mod_cast hcnt
    have hsum_ub : ∑ v ∈ W,
        (μ.toOuterMeasure {ω : Stage2Sample (Finset.univ : Finset (Fin N)) q |
          τ ≤ sampleRank G Finset.univ v (ω ⟨v, Finset.mem_univ _⟩)}).toReal ≤
        (W.card : ℝ) * p_w := by
      calc _ ≤ ∑ _v ∈ W, p_w := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have heval := stage2SampleDist_eval_prob (Finset.univ : Finset (Fin N)) hN2 q
              (Finset.mem_univ v) {A | τ ≤ sampleRank G Finset.univ v A}
            change ((stage2SampleDist (Finset.univ : Finset (Fin N)) hN2 q).toOuterMeasure
              {ω | ω ⟨v, Finset.mem_univ _⟩ ∈ {A | τ ≤ sampleRank G Finset.univ v A}}).toReal ≤ _
            rw [heval]
            exact hpw_ub v hv
        _ = (W.card : ℝ) * p_w := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB_le : (B : ℝ) * (μ.toOuterMeasure Erestᶜ).toReal ≤ (B : ℝ) * (1 / 2) :=
      le_trans (le_trans hmarkov hsum_ub) hmarkov_bound
    exact le_of_mul_le_mul_left hB_le hB_pos
  have hprod : p_m * (1 / 2) <
      ((elemSampleDist (Finset.univ : Finset (Fin N)) hN2 x_m q).toOuterMeasure Em).toReal *
        (μ.toOuterMeasure Erest).toReal := by
    calc p_m * (1 / 2)
        < ((elemSampleDist (Finset.univ : Finset (Fin N)) hN2 x_m q).toOuterMeasure Em).toReal *
            (1 / 2) := mul_lt_mul_of_pos_right hpm_lb (by norm_num)
      _ ≤ ((elemSampleDist (Finset.univ : Finset (Fin N)) hN2 x_m q).toOuterMeasure Em).toReal *
            (μ.toOuterMeasure Erest).toReal :=
          mul_le_mul_of_nonneg_left hFactor2 (le_of_lt (lt_of_le_of_lt hpm_nn hpm_lb))
  rw [← hind] at hprod
  exact lt_of_lt_of_le hprod hmono

/-- **Counterexample to literal Lemma 12** (`lem:prune-and-rank-stage-2`, `main.tex:443-445`):
for `k = 2^28`, `c = 1 / 2`, `N = 2^42 = k^(1 + c)` (so `N > 2 * k + 1`), and both
`q = ⌊3 * k^(2c) * log k⌋ = 15629483477` and `q = ⌈3 * k^(2c) * log k⌉ = 15629483478`,
on the valid instance `advStage2Instance (2^28) 100000 (2^42)`, the probability that at least
`2 * k + ⌊k^(1 - c)⌋` other elements have strictly smaller empirical rank `w_v < w_m`
than the uncorrupted maximum `x_m` is strictly greater than `1 / k`.
Hence under every tie-breaking rule, the top `2 * k + ⌊k^(1 - c)⌋` elements `T` omit `x_m`
with probability strictly greater than `1 / k`. -/
theorem stage2_literal_counterexample (q : ℕ)
    (hq : q = 15629483477 ∨ q = 15629483478) :
    let k : ℕ := 2 ^ 28
    let N : ℕ := 2 ^ 42
    let I : Instance N k := advStage2Instance k 100000 N (by omega)
    let x_m : Fin N := I.max (by omega)
    (N : ℝ) ≤ (k : ℝ) ^ (1 + (1 / 2 : ℝ)) ∧
    1 / (k : ℝ) <
      ((stage2SampleDist (Finset.univ : Finset (Fin N)) (by norm_num [N]) q).toOuterMeasure
        {ω | 2 * k + Nat.floor ((k : ℝ) ^ (1 - (1 / 2 : ℝ))) ≤
          (Finset.univ.filter fun v : Fin N ↦
            sampleRank I.graph Finset.univ v (ω ⟨v, Finset.mem_univ _⟩) <
            sampleRank I.graph Finset.univ x_m (ω ⟨x_m, Finset.mem_univ _⟩)).card}).toReal := by
  intro k N I x_m
  have hk_pow : (k : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (14 : ℕ) := by
    have h1 : (k : ℝ) = ((2 : ℝ) ^ (14 : ℕ)) ^ (2 : ℕ) := by norm_num [k]
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hN_le : (N : ℝ) ≤ (k : ℝ) ^ (1 + (1 / 2 : ℝ)) := by
    rw [Real.rpow_add (by positivity : (0 : ℝ) < k), Real.rpow_one, hk_pow]
    norm_num [k, N]
  have hfloor : Nat.floor ((k : ℝ) ^ (1 - (1 / 2 : ℝ))) = 2 ^ 14 := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hk_pow]
    norm_num
  refine ⟨hN_le, ?_⟩
  rw [hfloor]
  have hxm_eq : x_m = ⟨0, by omega⟩ := advStage2Instance_max (by omega)
  set M : ℕ := 100000
  set τ : ℕ := 958650
  set L : ℕ := 200
  set Tsize : ℕ := 2 * k + 2 ^ 14
  set W : Finset (Fin N) := Finset.univ.filter fun v : Fin N ↦ 1 ≤ v.val ∧ v.val ≤ 2 * k + M
  have hW_card : W.card = 2 * k + M := by
    rw [card_fin_Icc_filter 1 (2 * k + M) (by omega)]
    omega
  have hxm_notW : x_m ∉ W := by
    rw [hxm_eq]; simp [W]
  set d : ℝ := ((N - 1 : ℕ) : ℝ)
  set pm : ℝ := (k : ℝ) / d
  set pu : ℝ := ((k + M : ℕ) : ℝ) / d
  have htail_eq : ∀ (v : Fin N) (s : ℕ),
      ((elemSampleDist (Finset.univ : Finset (Fin N)) (by norm_num [N]) v q).toOuterMeasure
        {A | s ≤ sampleRank I.graph Finset.univ v A}).toReal =
      ∑ m ∈ Finset.Icc s q, binomTerm q m ((I.graph.rank v : ℝ) / d) := by
    intro v s
    simpa [CompGraph.rank_eq_inDeg_univ, d] using
      sampleRank_ge_prob I.graph (Finset.univ : Finset (Fin N)) (by norm_num [N])
        (Finset.mem_univ v) q s
  have hFactor1 : 2 / (k : ℝ) <
      ((elemSampleDist (Finset.univ : Finset (Fin N)) (by norm_num [N]) x_m q).toOuterMeasure
        {A | τ ≤ sampleRank I.graph Finset.univ x_m A}).toReal := by
    rw [htail_eq x_m τ]
    have hrm : I.graph.rank x_m = k := by
      rw [hxm_eq]; exact advStage2Graph_rank_zero (by omega)
    rw [hrm]
    have hpm_nn : 0 ≤ pm := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpm_le1 : pm ≤ 1 := by unfold pm d; norm_num [k, N]
    have hsub_Icc : Finset.Icc τ (τ + L - 1) ⊆ Finset.Icc τ q := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      rcases hq with rfl | rfl <;> omega
    have hsum_ge : ∑ m ∈ Finset.Icc τ (τ + L - 1), binomTerm q m pm ≤
        ∑ m ∈ Finset.Icc τ q, binomTerm q m pm :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun m _ _ ↦
        binomTerm_nonneg q m hpm_nn hpm_le1
    have hterm_ge : ∀ m ∈ Finset.Icc τ (τ + L - 1),
        (33 / 100000 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (23 : ℕ)) ≤ binomTerm q m pm := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      exact stage2_ce_term_lower hq hm1 (by omega)
    have hcard_Icc : (Finset.Icc τ (τ + L - 1)).card = L := by
      rw [Nat.card_Icc]; omega
    have hL_lb : (L : ℝ) * ((33 / 100000 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (23 : ℕ))) ≤
        ∑ m ∈ Finset.Icc τ (τ + L - 1), binomTerm q m pm := by
      calc _ = ∑ _m ∈ Finset.Icc τ (τ + L - 1),
            ((33 / 100000 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (23 : ℕ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    have hstrict : 2 / (k : ℝ) <
        (L : ℝ) * ((33 / 100000 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (23 : ℕ))) := by
      norm_num [k, L]
    exact lt_of_lt_of_le (lt_of_lt_of_le hstrict hL_lb) hsum_ge
  have hpw_ub : ∀ v ∈ W,
      ((elemSampleDist (Finset.univ : Finset (Fin N)) (by norm_num [N]) v q).toOuterMeasure
        {A | τ ≤ sampleRank I.graph Finset.univ v A}).toReal ≤
      (1 : ℝ) / (2 : ℝ) ^ (14 : ℕ) := by
    intro v hv
    rw [htail_eq v τ]
    have hrv : I.graph.rank v ≤ k + M := by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
      exact advStage2Graph_rank_top_le (by omega) h1 h2
    have hpv_le : (I.graph.rank v : ℝ) / d ≤ pu := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast hrv
    have hpu_le1 : pu ≤ 1 := by unfold pu d; norm_num [k, M, N]
    have hmono_p := binom_tail_mono_p (q := q) (τ := τ)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpv_le hpu_le1
    exact le_trans hmono_p (stage2_ce_tail_upper hq)
  have hmarkov_bound : (W.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (14 : ℕ)) ≤
      ((W.card - Tsize + 1 : ℕ) : ℝ) * (1 / 2) := by
    rw [hW_card]
    norm_num [k, M, Tsize]
  have hres := stage2_event_markov (by norm_num [N]) I.graph W x_m hxm_notW τ Tsize
    (by omega) (by positivity) hFactor1 hpw_ub hmarkov_bound
  have hhalf : (2 / (k : ℝ)) * (1 / 2) = 1 / (k : ℝ) := by ring
  rw [hhalf] at hres
  exact hres

end Papers.arxiv_2409_06014

end
