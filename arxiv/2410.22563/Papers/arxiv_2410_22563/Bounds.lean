module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.CharPoly
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Linear Power Bounds, Determinant Bounds, Series Estimates, and Algebraic Inequalities

This module establishes the elementary analytic and algebraic estimates used throughout the
construction of the forward-invariant polytope `Ω` and expanding cone `Ψ` for the `n`-dimensional
border-collision normal form (BCNF): linear upper and lower bounds for `(1 ± r)^{±(n-1)}`, linear
bounds on `Δ = det(I - A_L)` and `1 / Δ`, binomial and double-series estimates for the left and
right BCNF parameter sums (together with a concrete counterexample establishing the sharp
`ε < 1 / 3` threshold for the right-side inverse series bound), and the auxiliary algebraic
estimates used in the cone-contraction and cone-expansion proofs. All results are proved under
standard Lean axioms.

## Main declarations

* `pow_one_add_le_linear`, `pow_one_add_neg_ge_linear`, `pow_one_sub_ge_linear`,
  `pow_one_sub_neg_le_linear`: linear upper and lower bounds on `(1 ± r)^{±(n - 1)}`.
* `bcnfDelta_linear_bounds`, `abs_bcnfDelta_ge`, `abs_bcnfDelta_add_le`,
  `abs_inv_bcnfDelta_add_le`: linear bounds on `Δ = det(I - A_L)` and `1 / Δ`.
* `sum_binom_div_alpha_le`, `sum_aL_double_bound`, `sum_aR_weighted_pos`,
  `abs_inv_sum_aR_weighted_sub_inv_beta_le`, `inv_abs_sum_aR_weighted_le`,
  `counterexample_sumBounds_right`: binomial and coefficient series bounds and sharp threshold
  counterexample.
* `contractingInv_denom_pos`, `contractingInv_num_pos`, `bound_for_contractingInv`,
  `sum_sq_choose_mul_pow_lt`: auxiliary algebraic estimates for contracting invariance and
  expansion of the cone `Ψ`.

## Source correspondence

* `\label{le:linearBounds}`, `\label{eq:bound1}`–`\label{eq:bound4}`:
  `pow_one_add_le_linear`, `pow_one_add_neg_ge_linear`, `pow_one_sub_ge_linear`,
  `pow_one_sub_neg_le_linear`.
* `\label{pr:DeltaBounds}`, `\label{eq:DeltaBound1}`, `\label{eq:DeltaBound2}`,
  `\label{eq:DeltaBound4}`: `bcnfDelta_linear_bounds`, `abs_bcnfDelta_ge`,
  `abs_bcnfDelta_add_le`, `abs_inv_bcnfDelta_add_le`.
* `\label{pr:sumBounds}`, `\label{eq:sumBoundsZProof10}`, `\label{eq:aLdoubleSumBound}`,
  `\label{eq:aRisumBound}`, `\label{eq:aRisumBoundWeak}`: `sum_binom_div_alpha_le`,
  `sum_aL_double_bound`, `sum_aR_weighted_pos`, `abs_inv_sum_aR_weighted_sub_inv_beta_le`,
  `inv_abs_sum_aR_weighted_le`, `counterexample_sumBounds_right`.
* `\label{le:boundForContractingInv}`, `\label{le:G}`: `contractingInv_denom_pos`,
  `contractingInv_num_pos`, `bound_for_contractingInv`, `sum_sq_choose_mul_pow_lt`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2410_22563

private lemma nat_sub_one_cast {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) = (n - 1 : ℝ) := by
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-! ### Linear Bounds on `(1 ± r)^{±(n - 1)}` (`\label{le:linearBounds}`) -/

/-- Linear upper bound `(1 + r)^{n - 1} ≤ 1 + r (n - 1) / (1 - ε)` (`\label{eq:bound1}`). -/
lemma pow_one_add_le_linear {n : ℕ} {r ε : ℝ}
    (hε : ε < 1) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    (1 + r) ^ (n - 1) ≤ 1 + r * (n - 1 : ℝ) / (1 - ε) := by
  set t : ℝ := r * (n - 1 : ℝ)
  have hm0 : 0 ≤ (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht0 : 0 ≤ t := mul_nonneg hr hm0
  have h1t_pos : 0 < 1 - t := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε
  have hpow_exp : (1 + r) ^ (n - 1) ≤ Real.exp t := by
    calc
      (1 + r) ^ (n - 1) ≤ (Real.exp r) ^ (n - 1) := by
        refine pow_le_pow_left₀ (by linarith) ?_ (n - 1)
        linarith [Real.add_one_le_exp r]
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * r) := (Real.exp_nat_mul r (n - 1)).symm
      _ = Real.exp t := by rw [nat_sub_one_cast hn, mul_comm]
  have hexp_inv : Real.exp t ≤ (1 - t)⁻¹ := by
    have hneg : 1 - t ≤ Real.exp (-t) := by
      have := Real.add_one_le_exp (-t)
      linarith
    have hmul : Real.exp t * (1 - t) ≤ 1 := by
      calc
        Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hneg (Real.exp_pos t).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← one_div, le_div_iff₀ h1t_pos]
    exact hmul
  have hinv_eq : (1 - t)⁻¹ = 1 + t / (1 - t) := by
    have hne : 1 - t ≠ 0 := h1t_pos.ne'
    field_simp
    ring
  have hdiv_le : t / (1 - t) ≤ t / (1 - ε) :=
    div_le_div_of_nonneg_left ht0 h1ε_pos (by linarith)
  linarith

/-- Linear lower bound `(1 + r)^{-(n - 1)} ≥ 1 - r (n - 1)` (`\label{eq:bound2}`). -/
lemma pow_one_add_neg_ge_linear {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) :
    1 - r * (n - 1 : ℝ) ≤ ((1 + r) ^ (n - 1))⁻¹ := by
  set t : ℝ := r * (n - 1 : ℝ)
  have hpow_pos : 0 < (1 + r) ^ (n - 1) := pow_pos (by linarith) (n - 1)
  have hpow_exp : (1 + r) ^ (n - 1) ≤ Real.exp t := by
    calc
      (1 + r) ^ (n - 1) ≤ (Real.exp r) ^ (n - 1) := by
        refine pow_le_pow_left₀ (by linarith) ?_ (n - 1)
        linarith [Real.add_one_le_exp r]
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * r) := (Real.exp_nat_mul r (n - 1)).symm
      _ = Real.exp t := by rw [nat_sub_one_cast hn, mul_comm]
  by_cases h1t : 0 ≤ 1 - t
  · have hneg : 1 - t ≤ Real.exp (-t) := by
      have := Real.add_one_le_exp (-t)
      linarith
    have hmul : (1 - t) * (1 + r) ^ (n - 1) ≤ 1 := by
      calc
        (1 - t) * (1 + r) ^ (n - 1) ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul hneg hpow_exp hpow_pos.le (Real.exp_pos (-t)).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← one_div, le_div_iff₀ hpow_pos]
    exact hmul
  · push Not at h1t
    exact h1t.le.trans (inv_pos.mpr hpow_pos).le

/-- Linear lower bound `(1 - r)^{n - 1} ≥ 1 - r (n - 1)` via Bernoulli's inequality
(`\label{eq:bound3}`). -/
lemma pow_one_sub_ge_linear {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : r ≤ 1) :
    1 - r * (n - 1 : ℝ) ≤ (1 - r) ^ (n - 1) := by
  have hb := one_add_mul_le_pow (a := -r) (by linarith) (n - 1)
  rw [nat_sub_one_cast hn] at hb
  have h1 : 1 + (n - 1 : ℝ) * (-r) = 1 - r * (n - 1 : ℝ) := by ring
  have h2 : 1 + (-r) = 1 - r := by ring
  rwa [h1, h2] at hb

/-- Linear upper bound `(1 - r)^{-(n - 1)} ≤ 1 + r (n - 1) / (1 - ε)` (`\label{eq:bound4}`). -/
lemma pow_one_sub_neg_le_linear {n : ℕ} {r ε : ℝ}
    (hε : ε < 1) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    ((1 - r) ^ (n - 1))⁻¹ ≤ 1 + r * (n - 1 : ℝ) / (1 - ε) := by
  set t : ℝ := r * (n - 1 : ℝ)
  have hm_ge : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr1 : r ≤ 1 := by nlinarith
  have ht0 : 0 ≤ t := mul_nonneg hr (by linarith)
  have h1t_pos : 0 < 1 - t := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε
  have hbern : 1 - t ≤ (1 - r) ^ (n - 1) := pow_one_sub_ge_linear hn hr1
  have hinv : ((1 - r) ^ (n - 1))⁻¹ ≤ (1 - t)⁻¹ := inv_anti₀ h1t_pos hbern
  have hinv_eq : (1 - t)⁻¹ = 1 + t / (1 - t) := by
    have hne : 1 - t ≠ 0 := h1t_pos.ne'
    field_simp
    ring
  have hdiv_le : t / (1 - t) ≤ t / (1 - ε) :=
    div_le_div_of_nonneg_left ht0 h1ε_pos (by linarith)
  linarith

/-! ### Linear Bounds on `Δ = det(I - A_L)` (`\label{pr:DeltaBounds}`) -/

/-- Two-sided linear bounds on `Δ = det(I - A_L)` (`\label{eq:DeltaBound1}`). -/
lemma bcnfDelta_linear_bounds {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    -(α - 1) * (1 + r * (n - 1 : ℝ) / (1 - ε)) ≤ bcnfDelta aL ∧
      bcnfDelta aL ≤ -(α - 1) * (1 - r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, hr1, _, _⟩
  rcases bcnfDelta_bounds_left h with ⟨hlow, hhigh⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hb1 : (1 + r) ^ (n - 1) ≤ 1 + r * (n - 1 : ℝ) / (1 - ε) :=
    pow_one_add_le_linear hε hn hr0.le hrm
  have hb3 : 1 - r * (n - 1 : ℝ) ≤ (1 - r) ^ (n - 1) :=
    pow_one_sub_ge_linear hn hr1.le
  constructor <;> nlinarith

/-- Lower bound `|Δ| ≥ (α - 1)(1 - ε)` under `r (n - 1) ≤ ε < 1`. -/
lemma abs_bcnfDelta_ge {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    (α - 1) * (1 - ε) ≤ |bcnfDelta aL| := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, _, _, _, _, _⟩
  have hhigh := (bcnfDelta_linear_bounds h hε hrm).2
  have hneg : bcnfDelta aL < 0 := bcnfDelta_neg_of_left h
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [abs_of_neg hneg]
  nlinarith

/-- Linear perturbation bound `|Δ + α - 1| ≤ ((α - 1) / (1 - ε)) * (r (n - 1))`
(`\label{eq:DeltaBound2}`). -/
lemma abs_bcnfDelta_add_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    |bcnfDelta aL + α - 1| ≤ ((α - 1) / (1 - ε)) * (r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, _, _, _⟩
  rcases bcnfDelta_linear_bounds h hε hrm with ⟨hlow, hhigh⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hm_ge : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht_pos : 0 < r * (n - 1 : ℝ) := mul_pos hr0 (by linarith)
  have hε0 : 0 < ε := lt_of_lt_of_le ht_pos hrm
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε
  have h1_le_inv : 1 ≤ 1 / (1 - ε) := (one_le_div h1ε_pos).mpr (by linarith)
  rw [abs_le]
  constructor
  · have heq : -(α - 1) * (1 + r * (n - 1 : ℝ) / (1 - ε)) + α - 1 =
        -((α - 1) / (1 - ε)) * (r * (n - 1 : ℝ)) := by ring
    linarith
  · have hstep : (α - 1) * (r * (n - 1 : ℝ)) ≤
        ((α - 1) / (1 - ε)) * (r * (n - 1 : ℝ)) := by
      have : ((α - 1) / (1 - ε)) * (r * (n - 1 : ℝ)) =
          (1 / (1 - ε)) * ((α - 1) * (r * (n - 1 : ℝ))) := by ring
      rw [this]
      nlinarith [mul_pos hα1 ht_pos]
    linarith

/-- Linear perturbation bound `|1 / Δ + 1 / (α - 1)| ≤ (1 / ((α - 1) (1 - ε))) * (r (n - 1))`
(`\label{eq:DeltaBound4}`). -/
lemma abs_inv_bcnfDelta_add_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    |1 / bcnfDelta aL + 1 / (α - 1)| ≤ (1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, hr1, _, _⟩
  rcases bcnfDelta_bounds_left h with ⟨hlow, hhigh⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hm_ge : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ht_pos : 0 < r * (n - 1 : ℝ) := mul_pos hr0 (by linarith)
  have hε0 : 0 < ε := lt_of_lt_of_le ht_pos hrm
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε
  have h1r_pos : 0 < (1 - r) ^ (n - 1) := pow_pos (sub_pos.mpr hr1) (n - 1)
  have hneg_Δ_pos : 0 < -bcnfDelta aL := neg_pos.mpr (bcnfDelta_neg_of_left h)
  have hprod_low : (α - 1) * (1 - r) ^ (n - 1) ≤ -bcnfDelta aL := by linarith
  have hprod_high : -bcnfDelta aL ≤ (α - 1) * (1 + r) ^ (n - 1) := by linarith
  have hinv_low :
      1 / ((α - 1) * (1 + r) ^ (n - 1)) ≤ 1 / (-bcnfDelta aL) :=
    one_div_le_one_div_of_le hneg_Δ_pos hprod_high
  have hinv_high :
      1 / (-bcnfDelta aL) ≤ 1 / ((α - 1) * (1 - r) ^ (n - 1)) :=
    one_div_le_one_div_of_le (mul_pos hα1 h1r_pos) hprod_low
  have hb2 : 1 - r * (n - 1 : ℝ) ≤ ((1 + r) ^ (n - 1))⁻¹ :=
    pow_one_add_neg_ge_linear hn hr0.le
  have hb4 : ((1 - r) ^ (n - 1))⁻¹ ≤ 1 + r * (n - 1 : ℝ) / (1 - ε) :=
    pow_one_sub_neg_le_linear hε hn hr0.le hrm
  have hrew1 : 1 / ((α - 1) * (1 + r) ^ (n - 1)) = (1 / (α - 1)) * ((1 + r) ^ (n - 1))⁻¹ := by
    rw [one_div, mul_inv, one_div]
  have hrew2 : 1 / ((α - 1) * (1 - r) ^ (n - 1)) = (1 / (α - 1)) * ((1 - r) ^ (n - 1))⁻¹ := by
    rw [one_div, mul_inv, one_div]
  have hlin_low : (1 / (α - 1)) * (1 - r * (n - 1 : ℝ)) ≤ -(1 / bcnfDelta aL) := by
    have hneg_div : 1 / (-bcnfDelta aL) = -(1 / bcnfDelta aL) := by rw [div_neg]
    rw [← hneg_div]
    calc
      (1 / (α - 1)) * (1 - r * (n - 1 : ℝ))
        ≤ (1 / (α - 1)) * ((1 + r) ^ (n - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = 1 / ((α - 1) * (1 + r) ^ (n - 1)) := hrew1.symm
      _ ≤ 1 / (-bcnfDelta aL) := hinv_low
  have hlin_high : -(1 / bcnfDelta aL) ≤ (1 / (α - 1)) * (1 + r * (n - 1 : ℝ) / (1 - ε)) := by
    have hneg_div : 1 / (-bcnfDelta aL) = -(1 / bcnfDelta aL) := by rw [div_neg]
    rw [← hneg_div]
    calc
      1 / (-bcnfDelta aL)
        ≤ 1 / ((α - 1) * (1 - r) ^ (n - 1)) := hinv_high
      _ = (1 / (α - 1)) * ((1 - r) ^ (n - 1))⁻¹ := hrew2
      _ ≤ (1 / (α - 1)) * (1 + r * (n - 1 : ℝ) / (1 - ε)) :=
          mul_le_mul_of_nonneg_left hb4 (by positivity)
  have h1_le_inv : 1 ≤ 1 / (1 - ε) := (one_le_div h1ε_pos).mpr (by linarith)
  have hrhs_eq :
      (1 / (α - 1)) * (r * (n - 1 : ℝ) / (1 - ε)) =
        (1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
    rw [one_div, one_div, mul_inv]
    ring
  rw [abs_le]
  constructor
  · linarith
  · have hstep : (1 / (α - 1)) * (r * (n - 1 : ℝ)) ≤
        (1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
      have : (1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) =
          (1 / (1 - ε)) * ((1 / (α - 1)) * (r * (n - 1 : ℝ))) := by
        rw [one_div, one_div, one_div, mul_inv]
        ring
      rw [this]
      nlinarith [mul_pos (one_div_pos.mpr hα1) ht_pos]
    linarith

/-! ### Binomial and Series Estimates (`\label{pr:sumBounds}`) -/

private lemma sum_filter_one_le_eq_Ico {n : ℕ} (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), f i.val =
      ∑ k ∈ Finset.Ico 1 n, f k := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩
  · intro _ _
    rfl

private lemma sum_Ico_one_choose_mul_pow {m : ℕ} (x : ℝ) :
    ∑ k ∈ Finset.Ico 1 (m + 1), (m.choose k : ℝ) * x ^ k = (1 + x) ^ m - 1 := by
  have hbinom : (1 + x) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hbinom, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  simp

private lemma sum_Ico_two_choose_mul_pow {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑ k ∈ Finset.Ico 2 (m + 1), (m.choose k : ℝ) * x ^ k =
      (1 + x) ^ m - 1 - (m : ℝ) * x := by
  have h1 := sum_Ico_one_choose_mul_pow (m := m) x
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1)] at h1
  simp only [Nat.choose_one_right, pow_one] at h1
  linarith

/-- Binomial tail bound for `r / α` (`\label{eq:sumBoundsZProof10}`). -/
lemma sum_binom_div_alpha_le {n : ℕ} {α r ε : ℝ}
    (hn : 2 ≤ n) (hα : 1 < α) (hr : 0 ≤ r) (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        ((n - 1).choose i.val : ℝ) * (r / α) ^ i.val ≤
      r * (n - 1 : ℝ) / (α * (1 - ε)) := by
  have hα0 : 0 < α := by linarith
  have hra0 : 0 ≤ r / α := div_nonneg hr hα0.le
  have hram : (r / α) * (n - 1 : ℝ) ≤ ε := by
    have hm0 : 0 ≤ (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hra_le : r / α ≤ r := div_le_self hr hα.le
    calc
      (r / α) * (n - 1 : ℝ) ≤ r * (n - 1 : ℝ) := mul_le_mul_of_nonneg_right hra_le hm0
      _ ≤ ε := hrm
  have hpow := pow_one_add_le_linear hε hn hra0 hram
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
          ((n - 1).choose i.val : ℝ) * (r / α) ^ i.val =
        (1 + r / α) ^ (n - 1) - 1 := by
    rw [sum_filter_one_le_eq_Ico (fun k ↦ ((n - 1).choose k : ℝ) * (r / α) ^ k)]
    have hsucc : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact sum_Ico_one_choose_mul_pow (r / α)
  rw [hsum]
  have heq : (r / α) * (n - 1 : ℝ) / (1 - ε) = r * (n - 1 : ℝ) / (α * (1 - ε)) := by
    rw [div_mul_eq_mul_div, div_div]
  linarith

private lemma choose_mul_pow_le_pow_div_factorial {m k : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (m.choose k : ℝ) * r ^ k ≤ (r * (m : ℝ)) ^ k / (k.factorial : ℝ) := by
  have hdesc : (k.factorial : ℝ) * (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by
    have hnat : k.factorial * m.choose k ≤ m ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m k
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hfac, mul_pow]
  calc
    (m.choose k : ℝ) * r ^ k * (k.factorial : ℝ)
      = ((k.factorial : ℝ) * (m.choose k : ℝ)) * r ^ k := by ring
    _ ≤ (m : ℝ) ^ k * r ^ k := mul_le_mul_of_nonneg_right hdesc (pow_nonneg hr k)
    _ = r ^ k * (m : ℝ) ^ k := mul_comm _ _

private lemma factorial_ge_twentyfour_mul_pow_two :
    ∀ j : ℕ, 24 * 2 ^ j ≤ (j + 4).factorial
  | 0 => by norm_num
  | j + 1 => by
    have ih := factorial_ge_twentyfour_mul_pow_two j
    rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.factorial_succ, pow_succ]
    nlinarith

private lemma pow_one_add_le_quartic {m : ℕ} {r : ℝ}
    (hm : 3 ≤ m) (hr : 0 ≤ r) (ht : r * (m : ℝ) ≤ 1) :
    (1 + r) ^ m ≤
      1 + r * (m : ℝ) + (r * (m : ℝ)) ^ 2 / 2 +
        (r * (m : ℝ)) ^ 3 / 6 + (r * (m : ℝ)) ^ 4 / 12 := by
  set t : ℝ := r * (m : ℝ)
  have ht0 : 0 ≤ t := mul_nonneg hr (Nat.cast_nonneg m)
  have hbinom : (1 + r) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * r ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_le :
      (1 + r) ^ m ≤ ∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ) := by
    rw [hbinom]
    exact Finset.sum_le_sum fun k _ ↦ choose_mul_pow_le_pow_div_factorial hr
  have hsplit :
      ∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ) =
        (∑ k ∈ Finset.range 4, t ^ k / (k.factorial : ℝ)) +
          ∑ k ∈ Finset.Ico 4 (m + 1), t ^ k / (k.factorial : ℝ) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 4) (by omega : 4 ≤ m + 1)).symm
  have hhead :
      ∑ k ∈ Finset.range 4, t ^ k / (k.factorial : ℝ) =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have htail :
      ∑ k ∈ Finset.Ico 4 (m + 1), t ^ k / (k.factorial : ℝ) ≤ t ^ 4 / 12 := by
    have hshift :
        ∑ k ∈ Finset.Ico 4 (m + 1), t ^ k / (k.factorial : ℝ) =
          ∑ j ∈ Finset.range (m - 3), t ^ (j + 4) / ((j + 4).factorial : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ k - 4) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk4, hkm⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Ico.mp hk₁).1
        have h2 := (Finset.mem_Ico.mp hk₂).1
        omega
      · intro j hj
        have hjm := Finset.mem_range.mp hj
        exact ⟨j + 4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have h1 := (Finset.mem_Ico.mp hk).1
        have hkeq : k - 4 + 4 = k := by omega
        rw [hkeq]
    rw [hshift]
    have hterm :
        ∑ j ∈ Finset.range (m - 3), t ^ (j + 4) / ((j + 4).factorial : ℝ) ≤
          ∑ j ∈ Finset.range (m - 3), (t ^ 4 / 24) * (1 / 2 : ℝ) ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfac_le : (24 * (2 : ℝ) ^ j) ≤ ((j + 4).factorial : ℝ) := by
        exact_mod_cast factorial_ge_twentyfour_mul_pow_two j
      have hfac_pos : (0 : ℝ) < 24 * (2 : ℝ) ^ j := by positivity
      have ht_pow : t ^ (j + 4) ≤ t ^ 4 := by
        rw [pow_add]
        have htj : t ^ j ≤ 1 := pow_le_one₀ ht0 ht
        nlinarith [pow_nonneg ht0 4]
      calc
        t ^ (j + 4) / ((j + 4).factorial : ℝ)
          ≤ t ^ 4 / ((j + 4).factorial : ℝ) :=
            div_le_div_of_nonneg_right ht_pow (by positivity)
        _ ≤ t ^ 4 / (24 * (2 : ℝ) ^ j) :=
            div_le_div_of_nonneg_left (pow_nonneg ht0 4) hfac_pos hfac_le
        _ = (t ^ 4 / 24) * (1 / 2 : ℝ) ^ j := by
            rw [one_div_pow]
            ring
    have hgeom : ∑ j ∈ Finset.range (m - 3), (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - 3) := by positivity
      have hden : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
      rw [hden]
      linarith
    calc
      ∑ j ∈ Finset.range (m - 3), t ^ (j + 4) / ((j + 4).factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (m - 3), (t ^ 4 / 24) * (1 / 2 : ℝ) ^ j := hterm
      _ = (t ^ 4 / 24) * ∑ j ∈ Finset.range (m - 3), (1 / 2 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (t ^ 4 / 24) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = t ^ 4 / 12 := by ring
  linarith

private lemma pow_one_sub_div_step {k : ℕ} {t : ℝ}
    (hk : 1 ≤ k) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t / (k : ℝ)) ^ k ≤ (1 - t / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha_pos : 0 < 1 - t / ((k + 1 : ℕ) : ℝ) := by
    rw [sub_pos, div_lt_one hk1_pos]
    push_cast
    linarith
  have hb_pos : 0 < 1 - t / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]
    linarith
  set a : ℝ := 1 - t / ((k + 1 : ℕ) : ℝ)
  set b : ℝ := 1 - t / (k : ℝ)
  have hkt_pos : 0 < (k : ℝ) - t := by linarith
  have hk1t_pos : 0 < ((k + 1 : ℕ) : ℝ) - t := by
    push_cast
    linarith
  have hab : a / b = 1 + t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t)) := by
    have ha_eq : a = (((k + 1 : ℕ) : ℝ) - t) / ((k + 1 : ℕ) : ℝ) := by
      simp only [a]
      field_simp
    have hb_eq : b = ((k : ℝ) - t) / (k : ℝ) := by
      simp only [b]
      field_simp
    rw [ha_eq, hb_eq]
    have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
    have hne2 : (k : ℝ) - t ≠ 0 := hkt_pos.ne'
    have hne3 : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
    push_cast
    ring
  have hx0 : 0 ≤ t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t)) := by positivity
  have hbern :
      1 + (k : ℝ) * (t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t))) ≤ (a / b) ^ k := by
    rw [hab]
    exact one_add_mul_le_pow (by linarith) k
  have hinv_le : 1 / a ≤ 1 + (k : ℝ) * (t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t))) := by
    have ha_inv : 1 / a = 1 + t / (((k + 1 : ℕ) : ℝ) - t) := by
      simp only [a]
      have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      have hne2 : ((k + 1 : ℕ) : ℝ) - t ≠ 0 := hk1t_pos.ne'
      field_simp
      ring
    rw [ha_inv]
    have hfrac :
        t / (((k + 1 : ℕ) : ℝ) - t) ≤
          (k : ℝ) * t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t)) := by
      rw [div_le_div_iff₀ hk1t_pos (mul_pos hk1_pos hkt_pos)]
      have : (k : ℝ) * t * (((k + 1 : ℕ) : ℝ) - t) -
          t * (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t)) = t ^ 2 := by
        push_cast
        ring
      nlinarith [sq_nonneg t]
    have hrew :
        (k : ℝ) * (t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t))) =
          (k : ℝ) * t / (((k + 1 : ℕ) : ℝ) * ((k : ℝ) - t)) := by ring
    linarith
  have hratio : 1 / a ≤ a ^ k / b ^ k := by
    rw [← div_pow]
    exact hinv_le.trans hbern
  have hcross : b ^ k ≤ a * a ^ k := by
    have h := (div_le_div_iff₀ ha_pos (pow_pos hb_pos k)).mp hratio
    linarith
  calc
    b ^ k ≤ a * a ^ k := hcross
    _ = a ^ (k + 1) := by rw [pow_succ']

private lemma pow_one_sub_ge_cubic {m : ℕ} {t : ℝ}
    (hm : 3 ≤ m) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t / 3) ^ 3 ≤ (1 - t / (m : ℝ)) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    exact ih.trans (pow_one_sub_div_step (by omega) ht0 ht1)

private lemma double_sum_ratio_le {m : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr : 0 ≤ r) (ht : r * (m : ℝ) < 1) :
    (2 * (1 + r) ^ m - 2 - r * (m : ℝ)) / (1 - r) ^ m ≤
      (r * (m : ℝ)) * (1 + r * (m : ℝ)) / (1 - r * (m : ℝ)) := by
  set t : ℝ := r * (m : ℝ)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht0 : 0 ≤ t := mul_nonneg hr (by linarith)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht
  have hr1 : r < 1 := by nlinarith
  have h1r_pow_pos : 0 < (1 - r) ^ m := pow_pos (sub_pos.mpr hr1) m
  rw [div_le_div_iff₀ h1r_pow_pos h1t_pos]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, mul_one, pow_one, t]
    nlinarith [sq_nonneg r]
  · by_cases hm2 : m = 2
    · subst hm2
      simp only [Nat.cast_ofNat, t]
      have hdiff :
          r * 2 * (1 + r * 2) * (1 - r) ^ 2 -
            (2 * (1 + r) ^ 2 - 2 - r * 2) * (1 - r * 2) =
            2 * r ^ 2 * (1 - r + 2 * r ^ 2) := by ring
      have hnonneg : 0 ≤ 2 * r ^ 2 * (1 - r + 2 * r ^ 2) := by
        nlinarith [sq_nonneg r]
      linarith
    · have hm3 : 3 ≤ m := by omega
      have hup := pow_one_add_le_quartic hm3 hr ht.le
      have hrt : r = t / (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by linarith
        simp only [t]
        field_simp
      have hlow : (1 - t / 3) ^ 3 ≤ (1 - r) ^ m := by
        rw [hrt]
        exact pow_one_sub_ge_cubic hm3 ht0 ht
      have hstep1 :
          (2 * (1 + r) ^ m - 2 - t) * (1 - t) ≤
            (2 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12) - 2 - t) * (1 - t) := by
        nlinarith
      have hpoly :
          (2 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12) - 2 - t) * (1 - t) ≤
            t * (1 + t) * (1 - t / 3) ^ 3 := by
        have hdiff :
            t * (1 + t) * (1 - t / 3) ^ 3 -
              (2 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12) - 2 - t) * (1 - t) =
              t ^ 4 * (25 + 7 * t) / 54 := by ring
        have hnonneg : 0 ≤ t ^ 4 * (25 + 7 * t) / 54 := by positivity
        linarith
      have hstep2 : t * (1 + t) * (1 - t / 3) ^ 3 ≤ t * (1 + t) * (1 - r) ^ m :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      exact (hstep1.trans hpoly).trans hstep2

private lemma telescoping_inv_pow_sum {α : ℝ} (hα : 1 < α) (j : ℕ) :
    (α - 1) * ∑ k ∈ Finset.Ico 1 j, (α ^ k)⁻¹ ≤ 1 := by
  have hα0 : 0 < α := by linarith
  cases j with
  | zero => simp
  | succ m =>
    have hshift :
        (α - 1) * ∑ k ∈ Finset.Ico 1 (m + 1), (α ^ k)⁻¹ =
          ∑ u ∈ Finset.range m, ((α ^ u)⁻¹ - (α ^ (u + 1))⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Ico.mp hk₁).1
        have h2 := (Finset.mem_Ico.mp hk₂).1
        omega
      · intro u hu
        exact ⟨u + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩,
          by omega⟩
      · intro k hk
        have hk1 := (Finset.mem_Ico.mp hk).1
        have hkeq : k - 1 + 1 = k := by omega
        rw [hkeq, show α ^ k = α ^ (k - 1) * α by rw [← pow_succ, hkeq]]
        have hne1 : α ^ (k - 1) ≠ 0 := pow_ne_zero _ hα0.ne'
        have hne2 : α ≠ 0 := hα0.ne'
        field_simp
    rw [hshift, Finset.sum_range_sub' (fun u ↦ (α ^ u)⁻¹) m]
    have hinv0 : (0 : ℝ) ≤ (α ^ m)⁻¹ := by positivity
    simp only [pow_zero, inv_one]
    linarith

private lemma abs_sum_aL_tail_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j| ≤
      α * ((n - 1).choose i.val : ℝ) * r ^ i.val +
        (α - 1) * ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, _, hr0, _, hL, _⟩
  have hlam := ((isSingleUnstableEigenvalue_def ..).mp hL).2
  have hη : ∀ j : Fin (n - 1), ‖scaledEigs r lamL j‖ ≤ 1 := norm_scaledEigs_le_one hr0 hlam
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hterm1 :
      ‖(-1 : ℂ) ^ (i.val + 1) * (α : ℂ) *
          elemSymSum (scaledEigs r lamL) i.val * (r : ℂ) ^ i.val‖ ≤
        α * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hα0.le, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    have hξ := norm_elemSymSum_le hη i.val
    have h1 := mul_le_mul_of_nonneg_left hξ hα0.le
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le i.val)
  have hterm2 :
      ‖((α : ℂ) - 1) *
          ∑ k ∈ Finset.Ico (i.val + 1) n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamL) k * (r : ℂ) ^ k‖ ≤
        (α - 1) * ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k := by
    have hαc : ‖(α : ℂ) - 1‖ = α - 1 := by
      have : (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hα1.le]
    rw [norm_mul, hαc]
    refine mul_le_mul_of_nonneg_left ?_ hα1.le
    calc
      ‖∑ k ∈ Finset.Ico (i.val + 1) n,
          (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamL) k * (r : ℂ) ^ k‖
        ≤ ∑ k ∈ Finset.Ico (i.val + 1) n,
            ‖(-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamL) k * (r : ℂ) ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact mul_le_mul_of_nonneg_right (norm_elemSymSum_le hη k) (pow_nonneg hr0.le k)
  calc
    |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j|
      = ‖((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(-1 : ℂ) ^ (i.val + 1) * (α : ℂ) * elemSymSum (scaledEigs r lamL) i.val *
            (r : ℂ) ^ i.val -
          ((α : ℂ) - 1) *
            ∑ k ∈ Finset.Ico (i.val + 1) n,
              (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamL) k * (r : ℂ) ^ k‖ := by
        rw [sum_aL_tail h i]
    _ ≤ ‖(-1 : ℂ) ^ (i.val + 1) * (α : ℂ) * elemSymSum (scaledEigs r lamL) i.val *
            (r : ℂ) ^ i.val‖ +
          ‖((α : ℂ) - 1) *
            ∑ k ∈ Finset.Ico (i.val + 1) n,
              (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamL) k * (r : ℂ) ^ k‖ :=
        norm_sub_le _ _
    _ ≤ α * ((n - 1).choose i.val : ℝ) * r ^ i.val +
          (α - 1) * ∑ k ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose k : ℝ) * r ^ k :=
        add_le_add hterm1 hterm2

/-- Double-series bound for the left BCNF coefficients (`\label{eq:aLdoubleSumBound}`). -/
lemma sum_aL_double_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    (1 / |bcnfDelta aL|) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
          (α ^ i.val)⁻¹ * |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j| ≤
      ((1 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, hr1, _, _⟩
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hm1 : 1 ≤ n - 1 := by omega
  have hsucc : n = (n - 1) + 1 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n - 1 : ℝ) := nat_sub_one_cast hn
  set S : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
      (α ^ i.val)⁻¹ * |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j|
  have hS_split :
      S ≤
        (∑ k ∈ Finset.Ico 1 n, (α ^ k)⁻¹ * (α * ((n - 1).choose k : ℝ) * r ^ k)) +
        (α - 1) *
          ∑ k ∈ Finset.Ico 1 n,
            (α ^ k)⁻¹ * ∑ j ∈ Finset.Ico (k + 1) n, ((n - 1).choose j : ℝ) * r ^ j := by
    have hstep :
        S ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
            ((α ^ i.val)⁻¹ * (α * ((n - 1).choose i.val : ℝ) * r ^ i.val) +
              (α - 1) *
                ((α ^ i.val)⁻¹ *
                  ∑ j ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose j : ℝ) * r ^ j)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := abs_sum_aL_tail_le h i
      have hpos : 0 ≤ (α ^ i.val)⁻¹ := by positivity
      calc
        (α ^ i.val)⁻¹ * |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j|
          ≤ (α ^ i.val)⁻¹ *
              (α * ((n - 1).choose i.val : ℝ) * r ^ i.val +
                (α - 1) *
                  ∑ j ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose j : ℝ) * r ^ j) :=
            mul_le_mul_of_nonneg_left hb hpos
        _ = (α ^ i.val)⁻¹ * (α * ((n - 1).choose i.val : ℝ) * r ^ i.val) +
              (α - 1) *
                ((α ^ i.val)⁻¹ *
                  ∑ j ∈ Finset.Ico (i.val + 1) n, ((n - 1).choose j : ℝ) * r ^ j) := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
    rw [sum_filter_one_le_eq_Ico
      (fun k ↦ (α ^ k)⁻¹ * (α * ((n - 1).choose k : ℝ) * r ^ k))] at hstep
    rw [sum_filter_one_le_eq_Ico
      (fun k ↦ (α ^ k)⁻¹ * ∑ j ∈ Finset.Ico (k + 1) n, ((n - 1).choose j : ℝ) * r ^ j)] at hstep
    exact hstep
  have hpart1 :
      ∑ k ∈ Finset.Ico 1 n, (α ^ k)⁻¹ * (α * ((n - 1).choose k : ℝ) * r ^ k) ≤
        (1 + r) ^ (n - 1) - 1 := by
    calc
      ∑ k ∈ Finset.Ico 1 n, (α ^ k)⁻¹ * (α * ((n - 1).choose k : ℝ) * r ^ k)
        ≤ ∑ k ∈ Finset.Ico 1 n, ((n - 1).choose k : ℝ) * r ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hpow_ge : 1 ≤ α ^ (k - 1) := one_le_pow₀ hα.le
          have hfac : (α ^ k)⁻¹ * α = (α ^ (k - 1))⁻¹ := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, pow_succ]
            have hne1 : α ^ (k - 1) ≠ 0 := pow_ne_zero _ hα0.ne'
            have hne2 : α ≠ 0 := hα0.ne'
            field_simp
          have hinv_le : (α ^ (k - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
          calc
            (α ^ k)⁻¹ * (α * ((n - 1).choose k : ℝ) * r ^ k)
              = (α ^ (k - 1))⁻¹ * (((n - 1).choose k : ℝ) * r ^ k) := by
                rw [← hfac]; ring
            _ ≤ 1 * (((n - 1).choose k : ℝ) * r ^ k) :=
                mul_le_mul_of_nonneg_right hinv_le (by positivity)
            _ = ((n - 1).choose k : ℝ) * r ^ k := one_mul _
      _ = (1 + r) ^ (n - 1) - 1 := by
          conv_lhs => rw [hsucc]
          exact sum_Ico_one_choose_mul_pow r
  have hpart2 :
      (α - 1) *
          ∑ k ∈ Finset.Ico 1 n,
            (α ^ k)⁻¹ * ∑ j ∈ Finset.Ico (k + 1) n, ((n - 1).choose j : ℝ) * r ^ j ≤
        (1 + r) ^ (n - 1) - 1 - r * (n - 1 : ℝ) := by
    let f : ℕ → ℝ := fun j ↦ ((n - 1).choose j : ℝ) * r ^ j
    have hswap :
        ∑ k ∈ Finset.Ico 1 n, (α ^ k)⁻¹ * ∑ j ∈ Finset.Ico (k + 1) n, f j =
          ∑ j ∈ Finset.Ico 2 n, (∑ k ∈ Finset.Ico 1 j, (α ^ k)⁻¹) * f j := by
      calc
        ∑ k ∈ Finset.Ico 1 n, (α ^ k)⁻¹ * ∑ j ∈ Finset.Ico (k + 1) n, f j
          = ∑ k ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (k + 1) n, (α ^ k)⁻¹ * f j := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
        _ = ∑ k ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 2 n, if k < j then (α ^ k)⁻¹ * f j else 0 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_Ico, Finset.mem_filter]
            omega
        _ = ∑ j ∈ Finset.Ico 2 n, ∑ k ∈ Finset.Ico 1 n, if k < j then (α ^ k)⁻¹ * f j else 0 :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.Ico 2 n, ∑ k ∈ Finset.Ico 1 j, (α ^ k)⁻¹ * f j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j < n := (Finset.mem_Ico.mp hj).2
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k
            simp only [Finset.mem_Ico, Finset.mem_filter]
            omega
        _ = ∑ j ∈ Finset.Ico 2 n, (∑ k ∈ Finset.Ico 1 j, (α ^ k)⁻¹) * f j := by
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    calc
      (α - 1) *
          ∑ k ∈ Finset.Ico 1 n, (α ^ k)⁻¹ * ∑ j ∈ Finset.Ico (k + 1) n, f j
        = ∑ j ∈ Finset.Ico 2 n, ((α - 1) * ∑ k ∈ Finset.Ico 1 j, (α ^ k)⁻¹) * f j := by
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.Ico 2 n, f j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hf0 : 0 ≤ f j := by positivity
          calc
            ((α - 1) * ∑ k ∈ Finset.Ico 1 j, (α ^ k)⁻¹) * f j
              ≤ 1 * f j := mul_le_mul_of_nonneg_right (telescoping_inv_pow_sum hα j) hf0
            _ = f j := one_mul _
      _ = (1 + r) ^ (n - 1) - 1 - r * (n - 1 : ℝ) := by
          conv_lhs => rw [hsucc]
          rw [sum_Ico_two_choose_mul_pow hm1 r, hcast, mul_comm]
  have hS_le : S ≤ 2 * (1 + r) ^ (n - 1) - 2 - r * (n - 1 : ℝ) := by linarith
  have hΔ_lb : (α - 1) * (1 - r) ^ (n - 1) ≤ |bcnfDelta aL| := by
    have hhigh := (bcnfDelta_bounds_left h).2
    rw [abs_of_neg (bcnfDelta_neg_of_left h)]
    linarith
  have h1r_pos : 0 < (1 - r) ^ (n - 1) := pow_pos (sub_pos.mpr hr1) (n - 1)
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
  have hinv_Δ : 1 / |bcnfDelta aL| ≤ 1 / ((α - 1) * (1 - r) ^ (n - 1)) :=
    one_div_le_one_div_of_le (mul_pos hα1 h1r_pos) hΔ_lb
  set t : ℝ := r * (n - 1 : ℝ)
  have ht_lt : t < 1 := lt_of_le_of_lt hrm hε
  have ht0 : 0 ≤ t := mul_nonneg hr0.le (by rw [← hcast]; exact Nat.cast_nonneg _)
  have hratio :
      (2 * (1 + r) ^ (n - 1) - 2 - t) / (1 - r) ^ (n - 1) ≤
        t * (1 + t) / (1 - t) := by
    have hr' := double_sum_ratio_le hm1 hr0.le (by rw [hcast]; exact ht_lt)
    simpa only [hcast] using hr'
  have hmono : t * (1 + t) / (1 - t) ≤ t * (1 + ε) / (1 - ε) := by
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε
    rw [div_le_div_iff₀ h1t_pos h1ε_pos]
    nlinarith
  calc
    (1 / |bcnfDelta aL|) * S
      ≤ (1 / ((α - 1) * (1 - r) ^ (n - 1))) * S :=
        mul_le_mul_of_nonneg_right hinv_Δ hS_nonneg
    _ ≤ (1 / ((α - 1) * (1 - r) ^ (n - 1))) * (2 * (1 + r) ^ (n - 1) - 2 - t) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = (1 / (α - 1)) * ((2 * (1 + r) ^ (n - 1) - 2 - t) / (1 - r) ^ (n - 1)) := by
        rw [one_div, mul_inv]
        ring
    _ ≤ (1 / (α - 1)) * (t * (1 + t) / (1 - t)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (1 / (α - 1)) * (t * (1 + ε) / (1 - ε)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ((1 + ε) / ((α - 1) * (1 - ε))) * t := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

private lemma sum_aR_weighted_error_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    |(∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) - β| ≤
      (α + β) * (r * (n - 1 : ℝ) / (α * (1 - ε))) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, hR⟩
  have hlam := ((isSingleUnstableEigenvalue_def ..).mp hR).2
  have hη : ∀ j : Fin (n - 1), ‖scaledEigs r lamR j‖ ≤ 1 := norm_scaledEigs_le_one hr0 hlam
  have hα0 : 0 < α := by linarith
  have hαβ0 : 0 < α + β := by linarith
  have hra0 : 0 ≤ r / α := div_nonneg hr0.le hα0.le
  have hdiff :
      (((∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) - β : ℝ) : ℂ) =
        ((α + β : ℝ) : ℂ) *
          ∑ k ∈ Finset.Ico 1 n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k := by
    rw [Complex.ofReal_sub, sum_aR_weighted h]
    push_cast
    ring
  have herr :
      ‖∑ k ∈ Finset.Ico 1 n,
          (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k‖ ≤
        r * (n - 1 : ℝ) / (α * (1 - ε)) := by
    calc
      ‖∑ k ∈ Finset.Ico 1 n,
          (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k‖
        ≤ ∑ k ∈ Finset.Ico 1 n,
            ‖(-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 n, ((n - 1).choose k : ℝ) * (r / α) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hra0]
          exact mul_le_mul_of_nonneg_right (norm_elemSymSum_le hη k) (pow_nonneg hra0 k)
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
            ((n - 1).choose i.val : ℝ) * (r / α) ^ i.val :=
          (sum_filter_one_le_eq_Ico (fun k ↦ ((n - 1).choose k : ℝ) * (r / α) ^ k)).symm
      _ ≤ r * (n - 1 : ℝ) / (α * (1 - ε)) :=
          sum_binom_div_alpha_le hn hα hr0.le hε hrm
  calc
    |(∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) - β|
      = ‖(((∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) - β : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (α + β) *
          ‖∑ k ∈ Finset.Ico 1 n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k‖ := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hαβ0.le]
    _ ≤ (α + β) * (r * (n - 1 : ℝ) / (α * (1 - ε))) :=
        mul_le_mul_of_nonneg_left herr hαβ0.le

private lemma sum_aR_weighted_lower_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1 / 3) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    β * ((1 - 3 * ε) / (1 - ε)) ≤ ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hε1 : ε < 1 := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have herr := sum_aR_weighted_error_le h hε1 hrm
  have hinv_sum : (α + β) / (α * β) < 2 := by
    rw [div_lt_iff₀ (mul_pos hα0 hβ0)]
    nlinarith
  have ht0 : 0 ≤ r * (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg hr0.le (by linarith)
  have hbound :
      (α + β) * (r * (n - 1 : ℝ) / (α * (1 - ε))) ≤ β * (2 * ε / (1 - ε)) := by
    have heq :
        (α + β) * (r * (n - 1 : ℝ) / (α * (1 - ε))) =
          β * (((α + β) / (α * β)) * (r * (n - 1 : ℝ) / (1 - ε))) := by
      have hne : β ≠ 0 := hβ0.ne'
      field_simp
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hβ0.le
    calc
      ((α + β) / (α * β)) * (r * (n - 1 : ℝ) / (1 - ε))
        ≤ 2 * (r * (n - 1 : ℝ) / (1 - ε)) :=
          mul_le_mul_of_nonneg_right hinv_sum.le (div_nonneg ht0 h1ε_pos.le)
      _ ≤ 2 * (ε / (1 - ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_right hrm h1ε_pos.le
      _ = 2 * ε / (1 - ε) := by ring
  have hsub : β - β * (2 * ε / (1 - ε)) = β * ((1 - 3 * ε) / (1 - ε)) := by
    have hne : 1 - ε ≠ 0 := h1ε_pos.ne'
    field_simp
    ring
  have hlow := (abs_le.mp herr).1
  linarith

/-- Positivity of the weighted right-parameter series `∑_i α^{-i} a^R_i` when `r (n - 1) ≤ ε < 1/3`
(`\label{pr:sumBounds}`). -/
lemma sum_aR_weighted_pos {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1 / 3) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    0 < ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, _, hβ, _, _, _, _⟩
  have hlb := sum_aR_weighted_lower_bound h hε hrm
  have hpos : 0 < β * ((1 - 3 * ε) / (1 - ε)) := by
    have hβ0 : 0 < β := by linarith
    have h13 : 0 < 1 - 3 * ε := by linarith
    have h1ε : 0 < 1 - ε := by linarith
    positivity
  linarith

/-- Perturbation bound on `1 / (∑_i α^{-i} a^R_i) - 1 / β` under the sharp hypothesis
`ε < 1 / 3` (`\label{eq:aRisumBound}`). -/
lemma abs_inv_sum_aR_weighted_sub_inv_beta_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1 / 3) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    |1 / (∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) - 1 / β| ≤
      (2 / (β * (1 - 3 * ε))) * (r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  set T : ℝ := ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h13_pos : 0 < 1 - 3 * ε := by linarith
  have hT_lb : β * ((1 - 3 * ε) / (1 - ε)) ≤ T := sum_aR_weighted_lower_bound h hε hrm
  have hT_pos : 0 < T := sum_aR_weighted_pos h hε hrm
  have herr : |T - β| ≤ (α + β) * (r * (n - 1 : ℝ) / (α * (1 - ε))) :=
    sum_aR_weighted_error_le h (by linarith) hrm
  have hinv_sum : (α + β) / (α * β) < 2 := by
    rw [div_lt_iff₀ (mul_pos hα0 hβ0)]
    nlinarith
  have ht0 : 0 ≤ r * (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg hr0.le (by linarith)
  have hnum_le : |T - β| ≤ 2 * β * (r * (n - 1 : ℝ) / (1 - ε)) := by
    have heq :
        (α + β) * (r * (n - 1 : ℝ) / (α * (1 - ε))) =
          ((α + β) / (α * β)) * β * (r * (n - 1 : ℝ) / (1 - ε)) := by
      have hne : β ≠ 0 := hβ0.ne'
      field_simp
    calc
      |T - β| ≤ ((α + β) / (α * β)) * β * (r * (n - 1 : ℝ) / (1 - ε)) := by rwa [← heq]
      _ ≤ 2 * β * (r * (n - 1 : ℝ) / (1 - ε)) := by
          have h1 := mul_le_mul_of_nonneg_right hinv_sum.le hβ0.le
          exact mul_le_mul_of_nonneg_right h1 (div_nonneg ht0 h1ε_pos.le)
  have hdiff : |1 / T - 1 / β| = |T - β| / (T * β) := by
    have h1 : 1 / T - 1 / β = -(T - β) / (T * β) := by
      have hTne : T ≠ 0 := hT_pos.ne'
      have hβne : β ≠ 0 := hβ0.ne'
      field_simp
      ring
    rw [h1, abs_div, abs_neg, abs_of_pos (mul_pos hT_pos hβ0)]
  have hden_lb : β * ((1 - 3 * ε) / (1 - ε)) * β ≤ T * β :=
    mul_le_mul_of_nonneg_right hT_lb hβ0.le
  have hden_pos : 0 < β * ((1 - 3 * ε) / (1 - ε)) * β := by positivity
  rw [hdiff]
  calc
    |T - β| / (T * β)
      ≤ (2 * β * (r * (n - 1 : ℝ) / (1 - ε))) / (T * β) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hT_pos hβ0).le
    _ ≤ (2 * β * (r * (n - 1 : ℝ) / (1 - ε))) / (β * ((1 - 3 * ε) / (1 - ε)) * β) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb
    _ = (2 / (β * (1 - 3 * ε))) * (r * (n - 1 : ℝ)) := by
        have hβne : β ≠ 0 := hβ0.ne'
        have h1εne : 1 - ε ≠ 0 := h1ε_pos.ne'
        have h13ne : 1 - 3 * ε ≠ 0 := h13_pos.ne'
        field_simp

/-- Upper bound `1 / |∑_i α^{-i} a^R_i| ≤ (1 - ε) / (β (1 - 3 ε))`
(`\label{eq:aRisumBoundWeak}`). -/
lemma inv_abs_sum_aR_weighted_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1 / 3) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    1 / |∑ i : Fin n, (α ^ i.val)⁻¹ * aR i| ≤ (1 - ε) / (β * (1 - 3 * ε)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, _, hβ, _, _, _, _⟩
  have hβ0 : 0 < β := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h13_pos : 0 < 1 - 3 * ε := by linarith
  have hpos := sum_aR_weighted_pos h hε hrm
  have hlb := sum_aR_weighted_lower_bound h hε hrm
  rw [abs_of_pos hpos]
  calc
    1 / (∑ i : Fin n, (α ^ i.val)⁻¹ * aR i)
      ≤ 1 / (β * ((1 - 3 * ε) / (1 - ε))) :=
        one_div_le_one_div_of_le (by positivity) hlb
    _ = (1 - ε) / (β * (1 - 3 * ε)) := by
        have hβne : β ≠ 0 := hβ0.ne'
        have h1εne : 1 - ε ≠ 0 := h1ε_pos.ne'
        have h13ne : 1 - 3 * ε ≠ 0 := h13_pos.ne'
        field_simp

/-- Concrete 2D counterexample showing that the right-side inverse series inequality
`\label{eq:aRisumBound}` fails when `1 / 3 < ε < 1` (here at `ε = 1 / 2`, where both sides are
well-defined with nonzero denominators and the right-hand side is strictly negative). -/
theorem counterexample_sumBounds_right :
    ∃ (n : ℕ) (aL aR : Fin n → ℝ) (α β r ε : ℝ) (lamL lamR : Fin (n - 1) → ℂ),
      IsOneDirectionExpanding aL aR α β r lamL lamR ∧
      0 < ε ∧ ε < 1 ∧ r * (n - 1 : ℝ) ≤ ε ∧
      ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i ≠ 0 ∧
      β * (1 - 3 * ε) ≠ 0 ∧
      (2 / (β * (1 - 3 * ε))) * (r * (n - 1 : ℝ)) <
        |1 / (∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) - 1 / β| := by
  refine ⟨2, ![-2, 0], ![2, 0], 2, 2, 1 / 2, 1 / 2, ![0], ![0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOneDirectionExpanding_def]
    refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [isSingleUnstableEigenvalue_def, charpoly_bcnfMatrix_complex, bcnfCharPoly_def]
      refine ⟨?_, fun j ↦ by fin_cases j; norm_num⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceSub,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_zero, zero_mul, add_zero,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.prod_univ_one, sub_zero]
      change X ^ 2 + C ((-2 : ℝ) : ℂ) * X = (X - C (2 : ℂ)) * X
      push_cast
      rw [map_neg]
      ring
    · rw [isSingleUnstableEigenvalue_def, charpoly_bcnfMatrix_complex, bcnfCharPoly_def]
      refine ⟨?_, fun j ↦ by fin_cases j; norm_num⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceSub,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_zero, zero_mul, add_zero,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.prod_univ_one, sub_zero]
      change X ^ 2 + C ((2 : ℝ) : ℂ) * X = (X - C ((-2 : ℝ) : ℂ)) * X
      push_cast
      rw [map_neg]
      ring
  · norm_num
  · norm_num
  · norm_num
  · simp [Fin.sum_univ_two]
  · norm_num
  · simp [Fin.sum_univ_two]
    norm_num

/-! ### Additional Algebraic Estimates (`\label{le:boundForContractingInv}`, `\label{le:G}`) -/

/-- Positivity of the denominator `2 α - min(α, β) + 4 / 5`
(`\label{le:boundForContractingInv}`). -/
lemma contractingInv_denom_pos {α β : ℝ} (hα : 1 < α) :
    0 < 2 * α - min α β + 4 / 5 := by
  have hle : min α β ≤ α := min_le_left α β
  linarith

/-- Positivity of the numerator `2 α + min(α, β) - 9 / 10`
(`\label{le:boundForContractingInv}`). -/
lemma contractingInv_num_pos {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    0 < 2 * α + min α β - 9 / 10 := by
  have hlt : 1 < min α β := lt_min hα hβ
  linarith

/-- Rational inequality `3 / 7 < min(α, β) / (2 J)` used in the contracting-invariance proof
(`\label{le:boundForContractingInv}`). -/
lemma bound_for_contractingInv {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    3 / 7 < min α β / (2 * ((2 * α + min α β - 9 / 10) / (2 * α - min α β + 4 / 5))) := by
  have hden := contractingInv_denom_pos (β := β) hα
  have hnum := contractingInv_num_pos hα hβ
  have hJ_pos : 0 < 2 * ((2 * α + min α β - 9 / 10) / (2 * α - min α β + 4 / 5)) := by
    positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) hJ_pos]
  have hne : 2 * α - min α β + 4 / 5 ≠ 0 := hden.ne'
  rw [← mul_lt_mul_iff_left₀ hden]
  have hsimp :
      3 * (2 * ((2 * α + min α β - 9 / 10) / (2 * α - min α β + 4 / 5))) *
          (2 * α - min α β + 4 / 5) =
        6 * (2 * α + min α β - 9 / 10) := by
    calc
      3 * (2 * ((2 * α + min α β - 9 / 10) / (2 * α - min α β + 4 / 5))) *
          (2 * α - min α β + 4 / 5)
        = 6 * (((2 * α + min α β - 9 / 10) / (2 * α - min α β + 4 / 5)) *
            (2 * α - min α β + 4 / 5)) := by ring
      _ = 6 * (2 * α + min α β - 9 / 10) := by rw [div_mul_cancel₀ _ hne]
  rw [hsimp]
  rcases le_total α β with hle | hle
  · rw [min_eq_left hle]
    have hid :
        α * 7 * (2 * α - α + 4 / 5) - 6 * (2 * α + α - 9 / 10) =
          (α - 1) * (7 * (α - 1) + 8 / 5) := by ring
    have hpos : 0 < (α - 1) * (7 * (α - 1) + 8 / 5) := by nlinarith
    linarith
  · rw [min_eq_right hle]
    have hid :
        β * 7 * (2 * α - β + 4 / 5) - 6 * (2 * α + β - 9 / 10) =
          7 * (β - 1) * (α - 1 + (α - β)) + 2 / 5 * (α - β) + 8 / 5 * (α - 1) := by ring
    have hpos :
        0 < 7 * (β - 1) * (α - 1 + (α - β)) + 2 / 5 * (α - β) + 8 / 5 * (α - 1) := by
      nlinarith
    linarith

private lemma two_pow_pred_le_factorial :
    ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, pow_succ, Nat.factorial_succ]
    nlinarith

/-- Squared binomial sum bound `∑_{i=1}^{n-2} (C(n - 1, i) r^i)^2 < 2 r^2 (n - 1)^2` for
`r (n - 1) ≤ 1` (`\label{le:G}`). -/
lemma sum_sq_choose_mul_pow_lt {n : ℕ} {r : ℝ}
    (hn : 2 ≤ n) (hr : 0 < r) (hrm : r * (n - 1 : ℝ) ≤ 1) :
    ∑ i ∈ Finset.Ico 1 (n - 1), (((n - 1).choose i : ℝ) * r ^ i) ^ 2 <
      2 * r ^ 2 * (n - 1 : ℝ) ^ 2 := by
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hcast : (m : ℝ) = (n - 1 : ℝ) := nat_sub_one_cast hn
  set t : ℝ := r * (m : ℝ)
  have ht_pos : 0 < t := mul_pos hr (by positivity)
  have ht_le : t ≤ 1 := by
    simp only [t, hcast]
    exact hrm
  have hterm :
      ∑ i ∈ Finset.Ico 1 m, ((m.choose i : ℝ) * r ^ i) ^ 2 ≤
        ∑ i ∈ Finset.Ico 1 m, t ^ 2 * (1 / 4 : ℝ) ^ (i - 1) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hbase : (m.choose i : ℝ) * r ^ i ≤ t ^ i / (i.factorial : ℝ) :=
      choose_mul_pow_le_pow_div_factorial hr.le
    have hsq :
        ((m.choose i : ℝ) * r ^ i) ^ 2 ≤ (t ^ i / (i.factorial : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have hfac_le : ((2 : ℝ) ^ (i - 1)) ≤ (i.factorial : ℝ) := by
      exact_mod_cast two_pow_pred_le_factorial i hi1
    have hfac_sq : (4 : ℝ) ^ (i - 1) ≤ (i.factorial : ℝ) ^ 2 := by
      calc
        (4 : ℝ) ^ (i - 1) = ((2 : ℝ) ^ (i - 1)) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        _ ≤ (i.factorial : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hfac_le 2
    have ht_pow : (t ^ i) ^ 2 ≤ t ^ 2 := by
      have hi_eq : i = (i - 1) + 1 := by omega
      have hsplit : (t ^ i) ^ 2 = (t ^ (i - 1)) ^ 2 * t ^ 2 := by
        conv_lhs => rw [hi_eq, pow_succ]
        ring
      rw [hsplit]
      have hle1 : (t ^ (i - 1)) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg ht_pos.le _) (pow_le_one₀ ht_pos.le ht_le)
      exact mul_le_of_le_one_left (sq_nonneg t) hle1
    calc
      ((m.choose i : ℝ) * r ^ i) ^ 2
        ≤ (t ^ i) ^ 2 / (i.factorial : ℝ) ^ 2 := by rwa [div_pow] at hsq
      _ ≤ t ^ 2 / (i.factorial : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right ht_pow (by positivity)
      _ ≤ t ^ 2 / (4 : ℝ) ^ (i - 1) :=
          div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hfac_sq
      _ = t ^ 2 * (1 / 4 : ℝ) ^ (i - 1) := by
          rw [one_div_pow, one_div, div_eq_mul_inv]
  have hshift :
      ∑ i ∈ Finset.Ico 1 m, t ^ 2 * (1 / 4 : ℝ) ^ (i - 1) =
        t ^ 2 * ∑ j ∈ Finset.range (m - 1), (1 / 4 : ℝ) ^ j := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, him⟩
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_Ico.mp hi₁).1
      have h2 := (Finset.mem_Ico.mp hi₂).1
      omega
    · intro j hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩
    · intro _ _
      rfl
  have hgeom : ∑ j ∈ Finset.range (m - 1), (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpow0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (m - 1) := by positivity
    have hden : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
    rw [hden]
    linarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hrhs : 2 * r ^ 2 * (n - 1 : ℝ) ^ 2 = 2 * t ^ 2 := by
    simp only [t, hcast]
    ring
  rw [hrhs]
  calc
    ∑ i ∈ Finset.Ico 1 m, ((m.choose i : ℝ) * r ^ i) ^ 2
      ≤ t ^ 2 * ∑ j ∈ Finset.range (m - 1), (1 / 4 : ℝ) ^ j := hterm.trans hshift.le
    _ ≤ t ^ 2 * (4 / 3) := mul_le_mul_of_nonneg_left hgeom ht2_pos.le
    _ < 2 * t ^ 2 := by linarith

end Papers.arxiv_2410_22563
