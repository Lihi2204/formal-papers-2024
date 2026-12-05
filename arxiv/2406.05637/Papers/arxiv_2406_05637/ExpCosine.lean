module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.ConstStep
public import Papers.arxiv_2406_05637.GeneralizedChung
public import Papers.arxiv_2406_05637.PLRelaxation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exponential and Cosine Step-Size Recursion Rates under $(\theta, \mu)$-PL

This module formalizes the exponential and cosine step-size schedules (`expStep`, `cosStep`) and
the splitting-technique convergence bounds for both linearized Chung recursions and nonlinear
$(\theta, \mu)$-PL recursions in Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.expStep`, `Papers.arxiv_2406_05637.cosStep`:
  exponential step-size schedule $\alpha_k = \alpha (\beta / K)^{p k / K}$ and cosine step-size
  schedule $\alpha_k = \alpha ((1 + \cos(k\pi / K)) / 2)^p$.
* `Papers.arxiv_2406_05637.exp_recursion_rate`, `Papers.arxiv_2406_05637.cos_recursion_rate`:
  linearized recursion rates for exponential and cosine step sizes via Generalized Chung's Lemma
  and the horizon-splitting extension lemma.
* `Papers.arxiv_2406_05637.pl_exp_recursion_rate`,
  `Papers.arxiv_2406_05637.pl_cos_recursion_rate`:
  nonlinear-to-linear $(\theta, \mu)$-PL recursion rates for exponential and cosine schedules.

## Source correspondence

From `main.tex`:

* `\label{sec:exp&cos}`: `expStep`, `cosStep`.
* `\label{lem:exp&cos0}`: `exp_recursion_rate`, `cos_recursion_rate`.
* `\label{lem:exp&cos}`: `pl_exp_recursion_rate`, `pl_cos_recursion_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### Exponential and Cosine Step-Size Schedules -/

/-- Exponentially decaying step-size schedule `α_k = α * (β / K) ^ (p * k / K)`. -/
def expStep (K : ℕ) (α β p : ℝ) (k : ℕ) : ℝ :=
  α * ((β / (K : ℝ)) ^ (p / (K : ℝ))) ^ k

/-- Definitional formula for `expStep`. -/
@[simp, grind =]
theorem expStep_def (K : ℕ) (α β p : ℝ) (k : ℕ) :
    expStep K α β p k = α * ((β / (K : ℝ)) ^ (p / (K : ℝ))) ^ k := by
  rfl

/-- Equivalent `rpow` expression `α * (β / K) ^ (p * k / K)` for `expStep`. -/
theorem expStep_eq_rpow {K : ℕ} {α β p : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    expStep K α β p k = α * (β / (K : ℝ)) ^ (p * (k : ℝ) / (K : ℝ)) := by
  rw [expStep_def, ← Real.rpow_natCast ((β / (K : ℝ)) ^ (p / (K : ℝ))) k,
    ← Real.rpow_mul (div_nonneg hβ (Nat.cast_nonneg K))]
  congr 2
  ring

/-- Cosine-annealing step-size schedule `α_k = α * ((1 + cos(k * π / K)) / 2) ^ p`. -/
def cosStep (K : ℕ) (α p : ℝ) (k : ℕ) : ℝ :=
  α * ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ p

/-- Definitional formula for `cosStep`. -/
@[simp, grind =]
theorem cosStep_def (K : ℕ) (α p : ℝ) (k : ℕ) :
    cosStep K α p k = α * ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ p := by
  rfl

/-- Monotonicity and upper bound `0 < expStep K α β p k ≤ α` when `0 < α`, `0 < β < K`, `0 < p`. -/
theorem expStep_pos_and_le {K : ℕ} {α β p : ℝ} (hK : 1 ≤ K) (hα : 0 < α)
    (hβ0 : 0 < β) (hβK : β < (K : ℝ)) (hp : 0 < p) (k : ℕ) :
    0 < expStep K α β p k ∧ expStep K α β p k ≤ α := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbase_pos : 0 < β / (K : ℝ) := div_pos hβ0 hKpos
  have hbase_le : β / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hβK.le
  have hγ_pos : 0 < (β / (K : ℝ)) ^ (p / (K : ℝ)) := Real.rpow_pos_of_pos hbase_pos _
  have hγ_le : (β / (K : ℝ)) ^ (p / (K : ℝ)) ≤ 1 :=
    Real.rpow_le_one hbase_pos.le hbase_le (by positivity)
  rw [expStep_def]
  exact ⟨mul_pos hα (pow_pos hγ_pos k),
    mul_le_of_le_one_right hα.le (pow_le_one₀ hγ_pos.le hγ_le)⟩

/-- Monotonicity and upper bound `0 < cosStep K α p k ≤ α` for all `k < K` when `1 ≤ K`,
`0 < α`, and `0 < p`. -/
theorem cosStep_pos_and_le {K k : ℕ} {α p : ℝ} (hK : 1 ≤ K) (hk : k < K) (hα : 0 < α)
    (hp : 0 < p) :
    0 < cosStep K α p k ∧ cosStep K α p k ≤ α := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hkK : (k : ℝ) / (K : ℝ) < 1 := (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hk)
  have hlow := (tech_one_add_cos_bounds hK hk.le).1
  have hpos_num : 0 < 1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ)) := by
    have hsq : 0 < 2 * (1 - (k : ℝ) / (K : ℝ)) ^ 2 := by
      have : 0 < 1 - (k : ℝ) / (K : ℝ) := sub_pos.mpr hkK
      positivity
    linarith
  have hbase_pos : 0 < (1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2 := by linarith
  have hbase_le : (1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2 ≤ 1 := by
    linarith [Real.cos_le_one ((k : ℝ) * Real.pi / (K : ℝ))]
  rw [cosStep_def]
  exact ⟨mul_pos hα (Real.rpow_pos_of_pos hbase_pos _),
    mul_le_of_le_one_right hα.le (Real.rpow_le_one hbase_pos.le hbase_le hp.le)⟩

/-! ### Linearized Splitting Lemma for Exponential and Cosine Step Sizes -/

private lemma convexOn_exp_mul {a : ℝ} : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (a * x)) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  calc Real.exp (a * (u * x + v * y))
      = Real.exp (u * (a * x) + v * (a * y)) := by ring_nf
    _ ≤ u * Real.exp (a * x) + v * Real.exp (a * y) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv

/-- Exponential step-size rate for the linearized recursion
`y_{k+1} ≤ (1 - c * α_k ^ ν) * y_k + d * α_k ^ (ν + q)` with `α_k = α * (β / K) ^ (p * k / K)`. -/
theorem exp_recursion_rate {y : ℕ → ℝ} {c d ν q α β p : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hβ0 : 0 < β) (hβK : β < (K : ℝ)) (hp : 0 < p)
    (hc : 0 < c) (hd : 0 < d) (hν : 0 < ν) (hq : 0 < q)
    (hα0 : 0 < α) (hα_le : α ≤ c ^ (-1 / ν)) (hy0 : 0 ≤ y 0)
    (hrec : ∀ k < K,
      y (k + 1) ≤ (1 - c * (expStep K α β p k) ^ ν) * y k +
        d * (expStep K α β p k) ^ (ν + q)) :
    y K ≤
      (2 * d / c) * max (((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν))
          (α ^ q * (β / (K : ℝ)) ^ (p * q)) +
        y 0 * Real.exp
          (-(c * α ^ ν / (p * ν)) * ((1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) /
            Real.log ((K : ℝ) / β))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlogK_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβK)
  let γ : ℝ := (β / (K : ℝ)) ^ (p / (K : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (div_pos hβ0 hKpos) _
  have hγ_lt1 : γ < 1 :=
    Real.rpow_lt_one (div_nonneg hβ0.le hKpos.le) ((div_lt_one hKpos).mpr hβK) (by positivity)
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt1
  have hlogγ_eq : Real.log γ = -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) := by
    dsimp [γ]
    rw [Real.log_rpow (div_pos hβ0 hKpos), Real.log_div hβ0.ne' hKpos.ne',
      Real.log_div hKpos.ne' hβ0.ne']
    ring
  have hca_le : c * α ^ ν ≤ 1 := by
    have hpow := Real.rpow_le_rpow hα0.le hα_le hν.le
    rw [← Real.rpow_mul hc.le, show (-1 : ℝ) / ν * ν = -1 by field_simp [hν.ne'],
      Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at hmul
  let s : ℝ → ℝ := fun x ↦ (c * α ^ ν)⁻¹ * γ ^ (-ν * x)
  let t : ℝ → ℝ := fun x ↦ (d * α ^ (ν + q))⁻¹ * γ ^ (-(ν + q) * x)
  let r : ℝ → ℝ := fun x ↦ (d * α ^ q / c) * γ ^ (q * x)
  let r' : ℝ → ℝ := fun x ↦ (d * α ^ q / c) * (q * Real.log γ) * γ ^ (q * x)
  let b : ℕ → ℝ := fun k ↦ (k : ℝ)
  have h_inv_s : ∀ k : ℕ, 1 / s (b k) = c * (expStep K α β p k) ^ ν := by
    intro k
    dsimp [s, b, expStep]
    rw [Real.mul_rpow hα0.le (pow_nonneg hγ_pos.le k), ← Real.rpow_natCast γ k,
      ← Real.rpow_mul hγ_pos.le, one_div, mul_inv_rev, inv_inv, ← Real.rpow_neg hγ_pos.le]
    have hmul_eq : -(-ν * (k : ℝ)) = (k : ℝ) * ν := by ring
    rw [hmul_eq]
    ring
  have h_inv_t : ∀ k : ℕ, 1 / t (b k) = d * (expStep K α β p k) ^ (ν + q) := by
    intro k
    dsimp [t, b, expStep]
    rw [Real.mul_rpow hα0.le (pow_nonneg hγ_pos.le k), ← Real.rpow_natCast γ k,
      ← Real.rpow_mul hγ_pos.le, one_div, mul_inv_rev, inv_inv, ← Real.rpow_neg hγ_pos.le]
    have hmul_eq : -(-(ν + q) * (k : ℝ)) = (k : ℝ) * (ν + q) := by ring
    rw [hmul_eq]
    ring
  have h_r_eq : ∀ x : ℝ, s x / t x = r x := by
    intro x
    dsimp [s, t, r]
    have h1 : γ ^ (-ν * x) / γ ^ (-(ν + q) * x) = γ ^ (q * x) := by
      rw [← Real.rpow_sub hγ_pos]; congr 1; ring
    have hα_split : α ^ (ν + q) * (α ^ ν)⁻¹ = α ^ q := by
      rw [Real.rpow_add hα0, mul_comm (α ^ ν) (α ^ q), mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hα0 ν).ne', mul_one]
    calc (c * α ^ ν)⁻¹ * γ ^ (-ν * x) / ((d * α ^ (ν + q))⁻¹ * γ ^ (-(ν + q) * x))
        = (d / c) * (α ^ (ν + q) * (α ^ ν)⁻¹) * (γ ^ (-ν * x) / γ ^ (-(ν + q) * x)) := by
          field_simp
      _ = (d * α ^ q / c) * γ ^ (q * x) := by rw [hα_split, h1]; ring
  have hs_ge1 : ∀ x ∈ Set.Ici (0 : ℝ), 1 ≤ s x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    dsimp [s]
    have hγ_neg_ge : 1 ≤ γ ^ (-ν * x) := by
      rw [Real.rpow_def_of_pos hγ_pos, Real.one_le_exp_iff]
      exact mul_nonneg_of_nonpos_of_nonpos hlogγ_neg.le
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) hx0)
    have h1 : 1 ≤ (c * α ^ ν)⁻¹ := (one_le_inv₀ (by positivity)).mpr hca_le
    calc (1 : ℝ) ≤ (c * α ^ ν)⁻¹ * 1 := by linarith
      _ ≤ (c * α ^ ν)⁻¹ * γ ^ (-ν * x) :=
        mul_le_mul_of_nonneg_left hγ_neg_ge (by positivity)
      _ = s x := rfl
  have ht_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < t x := fun x _ ↦ by
    dsimp [t]; positivity
  have hr_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ s x / t x) := by
    have hceq : (fun x : ℝ ↦ s x / t x) =
        fun x ↦ (d * α ^ q / c) * Real.exp (q * Real.log γ * x) := by
      ext x
      rw [h_r_eq x]
      dsimp [r]
      rw [Real.rpow_def_of_pos hγ_pos]
      ring_nf
    rw [hceq]
    exact (convexOn_exp_mul.smul (by positivity)).subset (Set.subset_univ _) (convex_Ici 0)
  have hr_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun z ↦ s z / t z) (r' x) (Set.Ici (0 : ℝ)) x := by
    intro x _
    have hceq : (fun z : ℝ ↦ s z / t z) =
        fun z ↦ (d * α ^ q / c) * Real.exp (q * Real.log γ * z) := by
      ext z
      rw [h_r_eq z]
      dsimp [r]
      rw [Real.rpow_def_of_pos hγ_pos]
      ring_nf
    rw [hceq]
    have hd0 : HasDerivAt (fun z : ℝ ↦ Real.exp (q * Real.log γ * z))
        (Real.exp (q * Real.log γ * x) * (q * Real.log γ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (q * Real.log γ)).exp
    have hd1 := hd0.const_mul (d * α ^ q / c)
    have hr'_eq : (d * α ^ q / c) * (Real.exp (q * Real.log γ * x) * (q * Real.log γ)) =
        r' x := by
      dsimp [r']
      rw [Real.rpow_def_of_pos hγ_pos]
      ring_nf
    rw [hr'_eq] at hd1
    exact hd1.hasDerivWithinAt
  have hu_eq : ∀ x : ℝ, r' x * t x = (q * Real.log γ) / (c * α ^ ν) * γ ^ (-ν * x) := by
    intro x
    dsimp [r', t]
    have hpow : γ ^ (q * x) * γ ^ (-(ν + q) * x) = γ ^ (-ν * x) := by
      rw [← Real.rpow_add hγ_pos]; congr 1; ring
    have hα_split : α ^ q * (α ^ (ν + q))⁻¹ = (α ^ ν)⁻¹ := by
      rw [Real.rpow_add hα0, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hα0 q).ne', one_mul]
    calc (d * α ^ q / c) * (q * Real.log γ) * γ ^ (q * x) *
          ((d * α ^ (ν + q))⁻¹ * γ ^ (-(ν + q) * x))
        = ((q * Real.log γ) / c) * (α ^ q * (α ^ (ν + q))⁻¹) *
            (γ ^ (q * x) * γ ^ (-(ν + q) * x)) := by
          field_simp
      _ = ((q * Real.log γ) / c) * (α ^ ν)⁻¹ * γ ^ (-ν * x) := by rw [hα_split, hpow]
      _ = (q * Real.log γ) / (c * α ^ ν) * γ ^ (-ν * x) := by
          field_simp
  let Cterm : ℝ := (2 * p * q * Real.log ((K : ℝ) / β)) / (c * α ^ ν * (K : ℝ))
  have hCterm_pos : 0 < Cterm := by dsimp [Cterm]; positivity
  have hu_rewrite : ∀ x : ℝ, r' x * t x = -(Cterm / 2) * γ ^ (-ν * x) := by
    intro x
    rw [hu_eq x, hlogγ_eq]
    dsimp [Cterm]
    ring
  have hprod_bound : ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) ≤
      Real.exp
        (-(c * α ^ ν / (p * ν)) * ((1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) /
          Real.log ((K : ℝ) / β))) := by
    have h1 : ∀ k ∈ Finset.range K, -1 ≤ -(1 / s (b k)) := fun k _ ↦ by
      have hs1 : 1 ≤ s (b k) := hs_ge1 (b k) (Nat.cast_nonneg k)
      have hspos : 0 < s (b k) := by linarith
      have : 1 / s (b k) ≤ 1 := (div_le_one hspos).mpr hs1
      linarith
    have hp := tech_prod_one_add_le_exp_sum (Finset.range K) h1
    have hprod_eq : ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) =
        ∏ k ∈ Finset.range K, (1 + -(1 / s (b k))) := by
      simp only [sub_eq_add_neg]
    have hsum_eq : ∑ k ∈ Finset.range K, -(1 / s (b k)) =
        -c * α ^ ν * ∑ k ∈ Finset.range K, (γ ^ ν) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h_inv_s k, expStep_def, Real.mul_rpow hα0.le (pow_nonneg hγ_pos.le k),
        ← Real.rpow_natCast γ k, ← Real.rpow_mul hγ_pos.le,
        ← Real.rpow_natCast (γ ^ ν) k, ← Real.rpow_mul hγ_pos.le]
      have hcomm : (k : ℝ) * ν = ν * (k : ℝ) := mul_comm _ _
      rw [hcomm]; ring
    have hγν_pos : 0 < γ ^ ν := Real.rpow_pos_of_pos hγ_pos ν
    have hγν_lt1 : γ ^ ν < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt1 hν
    have hgeom : ∑ k ∈ Finset.range K, (γ ^ ν) ^ k =
        (1 - (β / (K : ℝ)) ^ (p * ν)) / (1 - γ ^ ν) := by
      rw [geom_sum_eq hγν_lt1.ne]
      have hpowK : (γ ^ ν) ^ K = (β / (K : ℝ)) ^ (p * ν) := by
        dsimp [γ]
        rw [← Real.rpow_natCast _ K, ← Real.rpow_mul hγ_pos.le,
          ← Real.rpow_mul (div_nonneg hβ0.le hKpos.le)]
        congr 1
        have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
        field_simp
      rw [hpowK, ← neg_div_neg_eq]
      ring
    have h1_sub_le : 1 - γ ^ ν ≤ p * ν * Real.log ((K : ℝ) / β) / (K : ℝ) := by
      have hlog : Real.log (γ ^ ν) ≤ γ ^ ν - 1 := Real.log_le_sub_one_of_pos hγν_pos
      rw [Real.log_rpow hγ_pos, hlogγ_eq] at hlog
      have hlin : ν * -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) =
          -(p * ν * Real.log ((K : ℝ) / β) / (K : ℝ)) := by ring
      linarith
    have hgeom_ge : (1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) /
        (p * ν * Real.log ((K : ℝ) / β)) ≤ ∑ k ∈ Finset.range K, (γ ^ ν) ^ k := by
      rw [hgeom, div_le_div_iff₀ (by positivity) (sub_pos.mpr hγν_lt1)]
      have hnum : 0 ≤ 1 - (β / (K : ℝ)) ^ (p * ν) := by
        have : (β / (K : ℝ)) ^ (p * ν) ≤ 1 :=
          Real.rpow_le_one (div_nonneg hβ0.le hKpos.le) ((div_le_one hKpos).mpr hβK.le)
            (by positivity)
        linarith
      calc (1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) * (1 - γ ^ ν)
          ≤ (1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) *
              (p * ν * Real.log ((K : ℝ) / β) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_sub_le (mul_nonneg hnum hKpos.le)
        _ = (1 - (β / (K : ℝ)) ^ (p * ν)) * (p * ν * Real.log ((K : ℝ) / β)) := by
            have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
            field_simp
    calc ∏ k ∈ Finset.range K, (1 - 1 / s (b k))
        ≤ Real.exp (∑ k ∈ Finset.range K, -(1 / s (b k))) := by rw [hprod_eq]; exact hp
      _ = Real.exp (-c * α ^ ν * ∑ k ∈ Finset.range K, (γ ^ ν) ^ k) := by rw [hsum_eq]
      _ ≤ Real.exp (-(c * α ^ ν / (p * ν)) * ((1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) /
            Real.log ((K : ℝ) / β))) := by
          rw [Real.exp_le_exp]
          have hmul_le := mul_le_mul_of_nonneg_left hgeom_ge (show 0 ≤ c * α ^ ν by positivity)
          have hlhs : c * α ^ ν *
              ((1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) / (p * ν * Real.log ((K : ℝ) / β))) =
              (c * α ^ ν / (p * ν)) * ((1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) /
                Real.log ((K : ℝ) / β)) := by ring
          linarith
  have hyK_raw : y K ≤
      (2 * d / c) * max (((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν))
          (α ^ q * (β / (K : ℝ)) ^ (p * q)) +
        y 0 * ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) := by
    by_cases hcase : 1 ≤ Cterm
    · have hrec0 := hrec 0 (by omega)
      have hs0 : 1 ≤ s (b 0) := hs_ge1 (b 0) (Nat.cast_nonneg 0)
      have hs0_pos : 0 < s (b 0) := by linarith
      have ht0_pos : 0 < t (b 0) := ht_pos (b 0) (Nat.cast_nonneg 0)
      have hinv_t0 : 1 / t (b 0) ≤ r (b 0) := by
        rw [← h_r_eq (b 0)]
        calc 1 / t (b 0) = 1 * (1 / t (b 0)) := (one_mul _).symm
          _ ≤ s (b 0) * (1 / t (b 0)) := mul_le_mul_of_nonneg_right hs0 (by positivity)
          _ = s (b 0) / t (b 0) := by ring
      have hbase : y (0 + 1) ≤ r (b 0) + y 0 * ∏ i ∈ Finset.range (0 + 1), (1 - 1 / s (b i)) := by
        rw [Finset.prod_range_one]
        rw [← h_inv_s 0, ← h_inv_t 0] at hrec0
        linarith
      have hdec : ∀ k, 0 + 1 ≤ k → k < K → s (b k) / t (b k) ≤ r (b 0) := by
        intro k _ _
        rw [h_r_eq (b k)]
        dsimp [r, b]
        have hγ_le : γ ^ (q * (k : ℝ)) ≤ 1 := by
          rw [Real.rpow_def_of_pos hγ_pos, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg hlogγ_neg.le
            (mul_nonneg hq.le (Nat.cast_nonneg k))
        have h0_eq : (d * α ^ q / c) * γ ^ (q * ((0 : ℕ) : ℝ)) = d * α ^ q / c := by simp
        rw [h0_eq]
        exact mul_le_of_le_one_right (by positivity) hγ_le
      have hext := extension_lemma_range (a := y) (b := b) (s := s) (t := t) (K := K) (Kbar := 0)
        (B := r (b 0)) (C := y 0) hK
        (fun k hk ↦ by rw [h_inv_s k, h_inv_t k]; exact hrec k hk)
        (fun k _ ↦ hs_ge1 (b k) (Nat.cast_nonneg k))
        (fun k _ ↦ ht_pos (b k) (Nat.cast_nonneg k))
        hdec hbase
      have hr0_eq : r (b 0) = d * α ^ q / c := by dsimp [r, b]; simp
      have hC_ge : α ^ ν ≤ (2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ)) := by
        have h1 : 1 ≤ (2 * p * q * Real.log ((K : ℝ) / β)) / (c * α ^ ν * (K : ℝ)) := hcase
        rw [one_le_div (by positivity)] at h1
        rw [le_div_iff₀ (by positivity)]
        linarith [show c * α ^ ν * (K : ℝ) = α ^ ν * (c * (K : ℝ)) by ring]
      have hαq_le : α ^ q ≤ ((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hα0.le ν) hC_ge (div_nonneg hq.le hν.le)
        rw [← Real.rpow_mul hα0.le, show ν * (q / ν) = q by field_simp [hν.ne']] at hpow
        exact hpow
      have hr0_le : r (b 0) ≤
          (2 * d / c) * max (((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν))
            (α ^ q * (β / (K : ℝ)) ^ (p * q)) := by
        rw [hr0_eq]
        calc d * α ^ q / c = (d / c) * α ^ q := by ring
          _ ≤ (2 * d / c) * ((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν) := by
            have h1 : d / c ≤ 2 * d / c := by
              rw [div_le_div_iff₀ hc hc]; nlinarith [hd.le]
            exact mul_le_mul h1 hαq_le (Real.rpow_nonneg hα0.le q) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      linarith
    · push Not at hcase
      have hC_lt : Cterm < 1 := hcase
      let xbar : ℝ := Real.log (Cterm⁻¹) / (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ))
      have hxbar_pos : 0 < xbar := by
        refine div_pos (Real.log_pos ((one_lt_inv₀ hCterm_pos).mpr hC_lt)) (by positivity)
      let Kbar : ℕ := min (Nat.floor xbar) (K - 1)
      have hKbar_lt : Kbar < K := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK zero_lt_one)
      have hKbar_le_xbar : (Kbar : ℝ) ≤ xbar := by
        calc (Kbar : ℝ) ≤ (Nat.floor xbar : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
          _ ≤ xbar := Nat.floor_le hxbar_pos.le
      have hcond : ∀ k < Kbar + 1,
          -1 + 1 / (2 : ℝ) ≤ (b (k + 1) - b k) * (r' (b k) * t (b k)) := by
        intro k hk
        have hk_le_xbar : (k : ℝ) ≤ xbar :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)).trans hKbar_le_xbar
        have hstep1 : b (k + 1) - b k = 1 := by dsimp [b]; push_cast; ring
        rw [hstep1, one_mul, hu_rewrite (b k)]
        have hγ_le_invC : γ ^ (-ν * (k : ℝ)) ≤ Cterm⁻¹ := by
          rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hγ_pos _) (inv_pos.mpr hCterm_pos),
            Real.log_rpow hγ_pos, hlogγ_eq]
          have hmul_eq : -ν * (k : ℝ) * -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) =
              (k : ℝ) * (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) := by ring
          rw [hmul_eq]
          have hden_pos : 0 < ν * p * Real.log ((K : ℝ) / β) / (K : ℝ) := by positivity
          have hxbar_eq : xbar * (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) =
              Real.log (Cterm⁻¹) := by
            dsimp [xbar]
            field_simp [hden_pos.ne']
          calc (k : ℝ) * (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ))
              ≤ xbar * (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) :=
                mul_le_mul_of_nonneg_right hk_le_xbar hden_pos.le
            _ = Real.log (Cterm⁻¹) := hxbar_eq
        have hprod_le : (Cterm / 2) * γ ^ (-ν * (b k)) ≤ 1 / 2 := by
          dsimp [b]
          calc (Cterm / 2) * γ ^ (-ν * (k : ℝ))
              ≤ (Cterm / 2) * Cterm⁻¹ := mul_le_mul_of_nonneg_left hγ_le_invC (by positivity)
            _ = 1 / 2 := by field_simp [hCterm_pos.ne']
        linarith
      have hgc := generalized_chung_deriv (a := y) (b := b) (s := s) (t := t) (r' := r')
        (I := Set.Ici 0) (K := Kbar + 1) (lam := fun _ ↦ 2)
        (fun k hk ↦ by
          rw [h_inv_s k, h_inv_t k]
          exact hrec k (hk.trans_le (Nat.succ_le_of_lt hKbar_lt)))
        (fun k _ ↦ Nat.cast_nonneg k)
        hs_ge1 ht_pos hr_conv hr_deriv
        (fun _ _ ↦ by norm_num) monotoneOn_const hcond Kbar (Nat.lt_succ_self Kbar)
      have hy_Kbar1 : y (Kbar + 1) ≤
          2 * r (b (Kbar + 1)) + y 0 * ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i)) := by
        rw [h_r_eq (b (Kbar + 1)), h_r_eq (b 0)] at hgc
        have hr0_nonneg : 0 ≤ r (b 0) := by dsimp [r, b]; positivity
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i)) := by
          refine Finset.prod_nonneg fun i _ ↦ ?_
          have h1 : 1 ≤ s (b i) := hs_ge1 (b i) (Nat.cast_nonneg i)
          have hpos : 0 < s (b i) := by linarith
          have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
          linarith
        have hsub_mul := mul_le_mul_of_nonneg_right (show y 0 - 2 * r (b 0) ≤ y 0 by linarith)
          hprod_nn
        linarith
      have hdec : ∀ k, Kbar + 1 ≤ k → k < K → s (b k) / t (b k) ≤ 2 * r (b (Kbar + 1)) := by
        intro k hk1 _
        rw [h_r_eq (b k)]
        dsimp [r, b]
        have hγ_le : γ ^ (q * (k : ℝ)) ≤ γ ^ (q * ((Kbar + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hγ_pos hγ_lt1]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk1) hq.le
        have hmul : (d * α ^ q / c) * γ ^ (q * (k : ℝ)) ≤
            (d * α ^ q / c) * γ ^ (q * ((Kbar + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hγ_le (by positivity)
        have hpos : 0 ≤ (d * α ^ q / c) * γ ^ (q * ((Kbar + 1 : ℕ) : ℝ)) := by positivity
        linarith
      have hyK_ext := extension_lemma_range (a := y) (b := b) (s := s) (t := t)
        (K := K) (Kbar := Kbar) hKbar_lt
        (fun k hk ↦ by rw [h_inv_s k, h_inv_t k]; exact hrec k hk)
        (fun k _ ↦ hs_ge1 (b k) (Nat.cast_nonneg k))
        (fun k _ ↦ ht_pos (b k) (Nat.cast_nonneg k))
        hdec hy_Kbar1
      have hr_Kbar_le : 2 * r (b (Kbar + 1)) ≤
          (2 * d / c) * max (((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν))
            (α ^ q * (β / (K : ℝ)) ^ (p * q)) := by
        dsimp [Kbar]
        rcases le_total (Nat.floor xbar) (K - 1) with hmin | hmin
        · rw [min_eq_left hmin]
          have hx_lt : xbar < ((Nat.floor xbar + 1 : ℕ) : ℝ) := by
            push_cast
            exact Nat.lt_floor_add_one xbar
          have hγ_le : γ ^ (ν * ((Nat.floor xbar + 1 : ℕ) : ℝ)) ≤ Cterm := by
            have hinv : Cterm⁻¹ ≤ γ ^ (-ν * ((Nat.floor xbar + 1 : ℕ) : ℝ)) := by
              rw [← Real.log_le_log_iff (inv_pos.mpr hCterm_pos)
                (Real.rpow_pos_of_pos hγ_pos _), Real.log_rpow hγ_pos, hlogγ_eq]
              have hmul_eq : -ν * ((Nat.floor xbar + 1 : ℕ) : ℝ) *
                  -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) =
                  ((Nat.floor xbar + 1 : ℕ) : ℝ) *
                    (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) := by ring
              rw [hmul_eq]
              have hden_pos : 0 < ν * p * Real.log ((K : ℝ) / β) / (K : ℝ) := by positivity
              have hxbar_eq : xbar * (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) =
                  Real.log (Cterm⁻¹) := by
                dsimp [xbar]; field_simp [hden_pos.ne']
              calc Real.log (Cterm⁻¹)
                  = xbar * (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) := hxbar_eq.symm
                _ ≤ ((Nat.floor xbar + 1 : ℕ) : ℝ) *
                      (ν * p * Real.log ((K : ℝ) / β) / (K : ℝ)) :=
                    mul_le_mul_of_nonneg_right hx_lt.le hden_pos.le
            have hneg_rpow : γ ^ (-ν * ((Nat.floor xbar + 1 : ℕ) : ℝ)) =
                (γ ^ (ν * ((Nat.floor xbar + 1 : ℕ) : ℝ)))⁻¹ := by
              rw [← Real.rpow_neg hγ_pos.le]; congr 1; ring
            rw [hneg_rpow] at hinv
            exact (inv_le_inv₀ hCterm_pos (Real.rpow_pos_of_pos hγ_pos _)).mp hinv
          have hq_pow : α ^ q * γ ^ (q * ((Nat.floor xbar + 1 : ℕ) : ℝ)) ≤
              ((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν) := by
            have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hγ_pos.le _) hγ_le
              (div_nonneg hq.le hν.le)
            rw [← Real.rpow_mul hγ_pos.le,
              show ν * ((Nat.floor xbar + 1 : ℕ) : ℝ) * (q / ν) =
                q * ((Nat.floor xbar + 1 : ℕ) : ℝ) by field_simp [hν.ne']] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα0.le q)
            have hrhs : α ^ q * Cterm ^ (q / ν) =
                ((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν) := by
              dsimp [Cterm]
              have hdiv_eq : 2 * p * q * Real.log ((K : ℝ) / β) / (c * α ^ ν * (K : ℝ)) =
                  (α ^ ν)⁻¹ * (2 * p * q * Real.log ((K : ℝ) / β) / (c * (K : ℝ))) := by
                field_simp
              rw [hdiv_eq, Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hα0.le ν))
                (by positivity), Real.inv_rpow (Real.rpow_nonneg hα0.le ν),
                ← Real.rpow_mul hα0.le,
                show ν * (q / ν) = q by field_simp [hν.ne'], ← mul_assoc,
                mul_inv_cancel₀ (Real.rpow_pos_of_pos hα0 q).ne', one_mul]
            exact h2.trans_eq hrhs
          calc 2 * r (b (Nat.floor xbar + 1))
              = (2 * d / c) * (α ^ q * γ ^ (q * ((Nat.floor xbar + 1 : ℕ) : ℝ))) := by
                dsimp [r, b]; ring
            _ ≤ (2 * d / c) *
                  (((2 * p * q * Real.log ((K : ℝ) / β)) / (c * (K : ℝ))) ^ (q / ν)) :=
                mul_le_mul_of_nonneg_left hq_pow (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        · rw [min_eq_right hmin, show (K - 1) + 1 = K by omega]
          have hγK : γ ^ (q * (K : ℝ)) = (β / (K : ℝ)) ^ (p * q) := by
            dsimp [γ]
            rw [← Real.rpow_mul (div_nonneg hβ0.le hKpos.le)]
            congr 1
            have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
            field_simp
          calc 2 * r (b K) = (2 * d / c) * (α ^ q * (β / (K : ℝ)) ^ (p * q)) := by
                dsimp [r, b]; rw [hγK]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      linarith
  have hy0_prod := mul_le_mul_of_nonneg_left hprod_bound hy0
  linarith

private lemma cos_key_step_bound {K : ℕ} {c d ν q α p : ℝ}
    (hK : 1 ≤ K) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hν : 0 < ν) (hq : 0 < q)
    (hα0 : 0 < α) :
    let D := max (1 : ℝ) (2 * p * q * Real.pi ^ 2)
    let w : ℕ → ℝ := fun k ↦ (1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2
    let b : ℕ → ℝ := fun k ↦ (w k) ^ (p * q)
    let t : ℝ → ℝ := fun x ↦ (d * α ^ (ν + q))⁻¹ * x ^ (-(1 + ν / q))
    ∀ k < K,
      -(D / (c * α ^ ν * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) ≤
        (b (k + 1) - b k) * ((d * α ^ q / c) * t (b k)) := by
  intro D w b t k hk
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hw_pos : ∀ j < K, 0 < w j := by
    intro j hj
    have hjK : (j : ℝ) / (K : ℝ) < 1 := (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hj)
    have hlow := (tech_one_add_cos_bounds hK hj.le).1
    have hsq : 0 < 2 * (1 - (j : ℝ) / (K : ℝ)) ^ 2 := by
      have : 0 < 1 - (j : ℝ) / (K : ℝ) := sub_pos.mpr hjK
      positivity
    dsimp [w]; linarith
  have hwK : w K = 0 := by
    dsimp [w]; rw [mul_div_cancel_left₀ _ hKpos.ne', Real.cos_pi]; ring
  have hbK : b K = 0 := by dsimp [b]; rw [hwK, Real.zero_rpow (by positivity)]
  have hu_bk : (d * α ^ q / c) * t (b k) = (c * α ^ ν)⁻¹ * (w k) ^ (-p * (q + ν)) := by
    have hwk := hw_pos k hk
    dsimp [t, b]
    have hpow : ((w k) ^ (p * q)) ^ (-(1 + ν / q)) = (w k) ^ (-p * (q + ν)) := by
      rw [← Real.rpow_mul hwk.le]; congr 1; field_simp [hq.ne']
    have hα_split : α ^ q * (α ^ (ν + q))⁻¹ = (α ^ ν)⁻¹ := by
      rw [Real.rpow_add hα0, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hα0 q).ne', one_mul]
    calc (d * α ^ q / c) * ((d * α ^ (ν + q))⁻¹ * ((w k) ^ (p * q)) ^ (-(1 + ν / q)))
        = c⁻¹ * (α ^ q * (α ^ (ν + q))⁻¹) * (((w k) ^ (p * q)) ^ (-(1 + ν / q))) := by
          field_simp [hd.ne']
      _ = (c * α ^ ν)⁻¹ * (w k) ^ (-p * (q + ν)) := by
          rw [hα_split, hpow, mul_inv_rev, mul_comm c⁻¹]
  have hk_sub_pos : 0 < 1 - (k : ℝ) / (K : ℝ) :=
    sub_pos.mpr ((div_lt_one hKpos).mpr (Nat.cast_lt.mpr hk))
  have hwk_low : (1 - (k : ℝ) / (K : ℝ)) ^ 2 ≤ w k := by
    have h1 := (tech_one_add_cos_bounds hK hk.le).1
    dsimp [w]; linarith
  rw [hu_bk]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk_top | hk2
  · have hk_top' : k + 1 = K := hk_top
    have hb_next : b (k + 1) = 0 := by rw [hk_top']; exact hbK
    rw [hb_next, zero_sub]
    have hprod_wk : b k * (w k) ^ (-p * (q + ν)) = (w k) ^ (-p * ν) := by
      dsimp [b]
      rw [← Real.rpow_add (hw_pos k hk)]; congr 1; ring
    have heq_lhs : -b k * ((c * α ^ ν)⁻¹ * (w k) ^ (-p * (q + ν))) =
        -(c * α ^ ν)⁻¹ * (b k * (w k) ^ (-p * (q + ν))) := by ring
    rw [heq_lhs, hprod_wk]
    have hw_rpow_le : (w k) ^ (-p * ν) ≤ (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk_sub_pos) hwk_low
        (show -p * ν ≤ 0 by nlinarith)
      rw [← Real.rpow_two, ← Real.rpow_mul hk_sub_pos.le,
        show 2 * (-p * ν) = -2 * p * ν by ring] at h1
      exact h1
    have h1_sub_eq : 1 - (k : ℝ) / (K : ℝ) = ((K : ℝ))⁻¹ := by
      have hk_cast : (k : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hk_top'
      have hsub : (K : ℝ) - (k : ℝ) = 1 := by linarith
      calc 1 - (k : ℝ) / (K : ℝ) = ((K : ℝ) - (k : ℝ)) / (K : ℝ) := by field_simp
        _ = ((K : ℝ))⁻¹ := by rw [hsub, one_div]
    have hpow_split : (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) =
        (K : ℝ) * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν) := by
      have he1 : -(2 * p * ν + 1) = -1 + (-2 * p * ν) := by ring
      rw [he1, Real.rpow_add hk_sub_pos, h1_sub_eq, Real.rpow_neg_one, inv_inv, ← h1_sub_eq]
    have hD1 : 1 ≤ D := le_max_left _ _
    have hbound : (c * α ^ ν)⁻¹ * (w k) ^ (-p * ν) ≤
        (D / (c * α ^ ν * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) := by
      rw [hpow_split]
      calc (c * α ^ ν)⁻¹ * (w k) ^ (-p * ν)
          ≤ (c * α ^ ν)⁻¹ * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν) :=
            mul_le_mul_of_nonneg_left hw_rpow_le (by positivity)
        _ = (1 / (c * α ^ ν * (K : ℝ))) *
              ((K : ℝ) * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν)) := by field_simp
        _ ≤ (D / (c * α ^ ν * (K : ℝ))) *
              ((K : ℝ) * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν)) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hD1 (by positivity)) (by positivity)
    linarith
  · have hK2 : 2 ≤ K := by omega
    have hwk1_pos : 0 < w (k + 1) := hw_pos (k + 1) hk2
    have hwk_pos : 0 < w k := hw_pos k hk
    have hb_diff := tech_rpow_sub_rpow_ge hwk1_pos hwk_pos (mul_pos hp hq)
    have hb_sub : p * q * (w k) ^ (p * q) * (w (k + 1))⁻¹ * (w (k + 1) - w k) ≤
        b (k + 1) - b k := by dsimp [b]; linarith
    have hmul_u := mul_le_mul_of_nonneg_right hb_sub
      (show 0 ≤ (c * α ^ ν)⁻¹ * (w k) ^ (-p * (q + ν)) by positivity)
    have hprod_simp : p * q * (w k) ^ (p * q) * (w (k + 1))⁻¹ * (w (k + 1) - w k) *
        ((c * α ^ ν)⁻¹ * (w k) ^ (-p * (q + ν))) =
        (p * q / (c * α ^ ν)) * (w k) ^ (-p * ν) * (w (k + 1))⁻¹ * (w (k + 1) - w k) := by
      have hwk_pow : (w k) ^ (p * q) * (w k) ^ (-p * (q + ν)) = (w k) ^ (-p * ν) := by
        rw [← Real.rpow_add hwk_pos]; congr 1; ring
      calc p * q * (w k) ^ (p * q) * (w (k + 1))⁻¹ * (w (k + 1) - w k) *
            ((c * α ^ ν)⁻¹ * (w k) ^ (-p * (q + ν)))
          = (p * q / (c * α ^ ν)) * ((w k) ^ (p * q) * (w k) ^ (-p * (q + ν))) *
              (w (k + 1))⁻¹ * (w (k + 1) - w k) := by ring
        _ = (p * q / (c * α ^ ν)) * (w k) ^ (-p * ν) * (w (k + 1))⁻¹ * (w (k + 1) - w k) := by
            rw [hwk_pow]
    rw [hprod_simp] at hmul_u
    have hw_diff_ge : -(Real.pi ^ 2 / (2 * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ≤
        w (k + 1) - w k := by
      have hcos := tech_cos_succ_sub_cos_ge hK hk
      have hw_sub : w (k + 1) - w k =
          (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / (K : ℝ)) -
            Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2 := by dsimp [w]; ring
      rw [hw_sub]
      push_cast at hcos ⊢
      have hdiv2 := div_le_div_of_nonneg_right hcos (show (0 : ℝ) ≤ 2 by norm_num)
      linarith [show -(Real.pi ^ 2 / (K : ℝ)) * (1 - (k : ℝ) / (K : ℝ)) / 2 =
        -(Real.pi ^ 2 / (2 * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) by ring]
    have hw_rpow_le : (w k) ^ (-p * ν) ≤ (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk_sub_pos) hwk_low
        (show -p * ν ≤ 0 by nlinarith)
      rw [← Real.rpow_two, ← Real.rpow_mul hk_sub_pos.le,
        show 2 * (-p * ν) = -2 * p * ν by ring] at h1
      exact h1
    have hwk1_inv_le : (w (k + 1))⁻¹ ≤ 4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 : ℝ) := by
      have hsucc := tech_one_add_cos_succ_ge hK2 (show k + 2 ≤ K by omega)
      have hwk1_ge : (1 / 4 : ℝ) * (1 - (k : ℝ) / (K : ℝ)) ^ 2 ≤ w (k + 1) := by
        dsimp [w]; push_cast; linarith
      have hinv := inv_anti₀ (by positivity) hwk1_ge
      have hrhs_eq : ((1 / 4 : ℝ) * (1 - (k : ℝ) / (K : ℝ)) ^ 2)⁻¹ =
          4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 : ℝ) := by
        rw [mul_inv, show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num, ← Real.rpow_two,
          ← Real.rpow_neg hk_sub_pos.le]
      rwa [hrhs_eq] at hinv
    have hstep_ge1 := mul_le_mul_of_nonneg_left hw_diff_ge
      (show 0 ≤ (p * q / (c * α ^ ν)) * (w k) ^ (-p * ν) * (w (k + 1))⁻¹ by positivity)
    have hprod_le : (w k) ^ (-p * ν) * (w (k + 1))⁻¹ ≤
        4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν + -2) := by
      have hm := mul_le_mul hw_rpow_le hwk1_inv_le (inv_nonneg.mpr hwk1_pos.le) (by positivity)
      have heq : (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν) *
          (4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 : ℝ)) =
          4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν + -2) := by
        rw [Real.rpow_add hk_sub_pos]; ring
      linarith
    have hD2 : 2 * p * q * Real.pi ^ 2 ≤ D := le_max_right _ _
    have hfinal : -(D / (c * α ^ ν * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) ≤
        (p * q / (c * α ^ ν)) * (w k) ^ (-p * ν) * (w (k + 1))⁻¹ *
          (-(Real.pi ^ 2 / (2 * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ))) := by
      have hpos_fac : 0 ≤ (p * q / (c * α ^ ν)) *
          (Real.pi ^ 2 / (2 * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hprod_le hpos_fac
      have hpow_comb : (1 - (k : ℝ) / (K : ℝ)) *
          (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν + -2) =
          (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) := by
        have hne : 1 + (-2 * p * ν + -2) ≠ 0 := by linarith [mul_pos hp hν]
        have h1 := (Real.rpow_one_add' hk_sub_pos.le hne).symm
        have hexp : 1 + (-2 * p * ν + -2) = -(2 * p * ν + 1) := by ring
        rwa [hexp] at h1
      have hlhs_simp : (p * q / (c * α ^ ν)) * (Real.pi ^ 2 / (2 * (K : ℝ))) *
          (1 - (k : ℝ) / (K : ℝ)) * (4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν + -2)) =
          ((2 * p * q * Real.pi ^ 2) / (c * α ^ ν * (K : ℝ))) *
            (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) := by
        calc (p * q / (c * α ^ ν)) * (Real.pi ^ 2 / (2 * (K : ℝ))) *
              (1 - (k : ℝ) / (K : ℝ)) * (4 * (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν + -2))
            = ((2 * p * q * Real.pi ^ 2) / (c * α ^ ν * (K : ℝ))) *
                ((1 - (k : ℝ) / (K : ℝ)) *
                  (1 - (k : ℝ) / (K : ℝ)) ^ (-2 * p * ν + -2)) := by field_simp; ring
          _ = ((2 * p * q * Real.pi ^ 2) / (c * α ^ ν * (K : ℝ))) *
                (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) := by rw [hpow_comb]
      have hrhs_bound : ((2 * p * q * Real.pi ^ 2) / (c * α ^ ν * (K : ℝ))) *
          (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) ≤
          (D / (c * α ^ ν * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD2 (by positivity))
          (by positivity)
      have hneg_eq : (p * q / (c * α ^ ν)) * (w k) ^ (-p * ν) * (w (k + 1))⁻¹ *
          (-(Real.pi ^ 2 / (2 * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ))) =
          -((p * q / (c * α ^ ν)) * (Real.pi ^ 2 / (2 * (K : ℝ))) *
            (1 - (k : ℝ) / (K : ℝ)) * ((w k) ^ (-p * ν) * (w (k + 1))⁻¹)) := by ring
      rw [hneg_eq]
      linarith
    linarith

/-- Cosine step-size rate for the linearized recursion
`y_{k+1} ≤ (1 - c * α_k ^ ν) * y_k + d * α_k ^ (ν + q)` with
`α_k = α * ((1 + cos(k * π / K)) / 2) ^ p`. -/
theorem cos_recursion_rate {y : ℕ → ℝ} {c d ν q α p : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hν : 0 < ν) (hq : 0 < q)
    (hα0 : 0 < α) (hα_le : α ≤ c ^ (-1 / ν)) (hy0 : 0 ≤ y 0)
    (hrec : ∀ k < K,
      y (k + 1) ≤ (1 - c * (cosStep K α p k) ^ ν) * y k +
        d * (cosStep K α p k) ^ (ν + q)) :
    let D := max (1 : ℝ) (2 * p * q * Real.pi ^ 2)
    y K ≤
      (d / c) * max (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * (Real.pi ^ 2 / 4) ^ (p * q) * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) +
        y 0 * Real.exp (-(c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ)) := by
  intro D
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hca_le : c * α ^ ν ≤ 1 := by
    have hpow := Real.rpow_le_rpow hα0.le hα_le hν.le
    rw [← Real.rpow_mul hc.le, show (-1 : ℝ) / ν * ν = -1 by field_simp [hν.ne'],
      Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at hmul
  let w : ℕ → ℝ := fun k ↦ (1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2
  have hw_pos : ∀ k < K, 0 < w k := by
    intro k hk
    have hkK : (k : ℝ) / (K : ℝ) < 1 := (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hk)
    have hlow := (tech_one_add_cos_bounds hK hk.le).1
    have hsq : 0 < 2 * (1 - (k : ℝ) / (K : ℝ)) ^ 2 := by
      have : 0 < 1 - (k : ℝ) / (K : ℝ) := sub_pos.mpr hkK
      positivity
    dsimp [w]; linarith
  have hw_le1 : ∀ k : ℕ, w k ≤ 1 := fun k ↦ by
    dsimp [w]; linarith [Real.cos_le_one ((k : ℝ) * Real.pi / (K : ℝ))]
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by
    dsimp [w]; linarith [Real.neg_one_le_cos ((k : ℝ) * Real.pi / (K : ℝ))]
  have hw0 : w 0 = 1 := by dsimp [w]; simp
  let b : ℕ → ℝ := fun k ↦ (w k) ^ (p * q)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ Real.rpow_nonneg (hw_nonneg k) _
  have hb_pos : ∀ k < K, 0 < b k := fun k hk ↦ Real.rpow_pos_of_pos (hw_pos k hk) _
  have hb_le1 : ∀ k : ℕ, b k ≤ 1 := fun k ↦
    Real.rpow_le_one (hw_nonneg k) (hw_le1 k) (by positivity)
  have hb0 : b 0 = 1 := by dsimp [b]; rw [hw0, Real.one_rpow]
  let s : ℝ → ℝ := fun x ↦ (c * α ^ ν)⁻¹ * x ^ (-(ν / q))
  let t : ℝ → ℝ := fun x ↦ (d * α ^ (ν + q))⁻¹ * x ^ (-(1 + ν / q))
  let r : ℝ → ℝ := fun x ↦ (d * α ^ q / c) * x
  let I : Set ℝ := Set.Ioc 0 1
  have hb_mem_I : ∀ k < K, b k ∈ I := fun k hk ↦ ⟨hb_pos k hk, hb_le1 k⟩
  have h_inv_s : ∀ k < K, 1 / s (b k) = c * (cosStep K α p k) ^ ν := by
    intro k hk
    have hwk := hw_pos k hk
    have hwp_nn : 0 ≤ (w k) ^ p := Real.rpow_nonneg hwk.le p
    change 1 / ((c * α ^ ν)⁻¹ * ((w k) ^ (p * q)) ^ (-(ν / q))) = c * (α * (w k) ^ p) ^ ν
    rw [Real.mul_rpow hα0.le hwp_nn, ← Real.rpow_mul hwk.le,
      one_div, mul_inv_rev, inv_inv, ← Real.rpow_neg hwk.le, ← Real.rpow_mul hwk.le]
    have hexp : -(p * q * -(ν / q)) = p * ν := by field_simp [hq.ne']
    rw [hexp]; ring
  have h_inv_t : ∀ k < K, 1 / t (b k) = d * (cosStep K α p k) ^ (ν + q) := by
    intro k hk
    have hwk := hw_pos k hk
    have hwp_nn : 0 ≤ (w k) ^ p := Real.rpow_nonneg hwk.le p
    change 1 / ((d * α ^ (ν + q))⁻¹ * ((w k) ^ (p * q)) ^ (-(1 + ν / q))) =
      d * (α * (w k) ^ p) ^ (ν + q)
    rw [Real.mul_rpow hα0.le hwp_nn, ← Real.rpow_mul hwk.le,
      one_div, mul_inv_rev, inv_inv, ← Real.rpow_neg hwk.le, ← Real.rpow_mul hwk.le]
    have hexp : -(p * q * -(1 + ν / q)) = p * (ν + q) := by field_simp [hq.ne']; ring
    rw [hexp]; ring
  have h_r_pos : ∀ x ∈ I, s x / t x = r x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    dsimp [s, t, r]
    have hxpow : x ^ (-(ν / q)) / x ^ (-(1 + ν / q)) = x := by
      rw [← Real.rpow_sub hx_pos, show -(ν / q) - -(1 + ν / q) = 1 by ring, Real.rpow_one]
    have hα_split : α ^ (ν + q) * (α ^ ν)⁻¹ = α ^ q := by
      rw [Real.rpow_add hα0, mul_comm (α ^ ν) (α ^ q), mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hα0 ν).ne', mul_one]
    calc (c * α ^ ν)⁻¹ * x ^ (-(ν / q)) / ((d * α ^ (ν + q))⁻¹ * x ^ (-(1 + ν / q)))
        = (d / c) * (α ^ (ν + q) * (α ^ ν)⁻¹) * (x ^ (-(ν / q)) / x ^ (-(1 + ν / q))) := by
          field_simp
      _ = (d * α ^ q / c) * x := by rw [hα_split, hxpow]; ring
  have hs_ge1 : ∀ x ∈ I, 1 ≤ s x := by
    intro x hx
    dsimp [s]
    have hx_pow_ge1 : 1 ≤ x ^ (-(ν / q)) := by
      rw [Real.rpow_neg hx.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hx.1 _)]
      exact Real.rpow_le_one hx.1.le hx.2 (by positivity)
    have h1 : 1 ≤ (c * α ^ ν)⁻¹ := (one_le_inv₀ (by positivity)).mpr hca_le
    calc (1 : ℝ) ≤ (c * α ^ ν)⁻¹ * 1 := by linarith
      _ ≤ (c * α ^ ν)⁻¹ * x ^ (-(ν / q)) :=
          mul_le_mul_of_nonneg_left hx_pow_ge1 (by positivity)
      _ = s x := rfl
  have ht_pos : ∀ x ∈ I, 0 < t x := fun x hx ↦ by
    dsimp [t]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hx.1 _)
  have hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x) := by
    refine ((convexOn_id (convex_Ioc 0 1)).smul (show 0 ≤ d * α ^ q / c by positivity)).congr ?_
    intro x hx; exact (h_r_pos x hx).symm
  have hr_deriv : ∀ x ∈ I, HasDerivWithinAt (fun z ↦ s z / t z) (d * α ^ q / c) I x := by
    intro x hx
    have hd0 : HasDerivAt r (d * α ^ q / c) x := by
      simpa [r] using (hasDerivAt_id x).const_mul (d * α ^ q / c)
    exact hd0.hasDerivWithinAt.congr (fun z hz ↦ h_r_pos z hz) (h_r_pos x hx)
  have hkey_cos : ∀ k < K,
      -(D / (c * α ^ ν * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) ≤
        (b (k + 1) - b k) * ((d * α ^ q / c) * t (b k)) :=
    cos_key_step_bound hK hp hc hd hν hq hα0
  have hprod_bound : ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) ≤
      Real.exp (-(c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ)) := by
    have h1 : ∀ k ∈ Finset.range K, -1 ≤ -(1 / s (b k)) := fun k hk ↦ by
      have hs1 : 1 ≤ s (b k) := hs_ge1 (b k) (hb_mem_I k (Finset.mem_range.mp hk))
      have hspos : 0 < s (b k) := by linarith
      have : 1 / s (b k) ≤ 1 := (div_le_one hspos).mpr hs1
      linarith
    have hp_prod := tech_prod_one_add_le_exp_sum (Finset.range K) h1
    have hprod_eq : ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) =
        ∏ k ∈ Finset.range K, (1 + -(1 / s (b k))) := by simp only [sub_eq_add_neg]
    have hsum_eq : ∑ k ∈ Finset.range K, -(1 / s (b k)) =
        -c * α ^ ν * ∑ k ∈ Finset.range K, (w k) ^ (p * ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h_inv_s k (Finset.mem_range.mp hk)]
      change -(c * (α * (w k) ^ p) ^ ν) = -c * α ^ ν * (w k) ^ (p * ν)
      rw [Real.mul_rpow hα0.le (Real.rpow_nonneg (hw_nonneg k) p), ← Real.rpow_mul (hw_nonneg k)]
      ring
    have hsum_cos : (K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) (p * ν) ≤
        ∑ k ∈ Finset.range K, (w k) ^ (p * ν) :=
      tech_sum_half_one_add_cos_rpow_ge hK (mul_pos hp hν)
    calc ∏ k ∈ Finset.range K, (1 - 1 / s (b k))
        ≤ Real.exp (∑ k ∈ Finset.range K, -(1 / s (b k))) := by rw [hprod_eq]; exact hp_prod
      _ = Real.exp (-c * α ^ ν * ∑ k ∈ Finset.range K, (w k) ^ (p * ν)) := by rw [hsum_eq]
      _ ≤ Real.exp (-(c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ)) := by
          rw [Real.exp_le_exp]
          have hm := mul_le_mul_of_nonneg_left hsum_cos (show 0 ≤ c * α ^ ν by positivity)
          have hlhs : c * α ^ ν * ((K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) =
              (c * α ^ ν / (2 : ℝ) ^ max (1 : ℝ) (p * ν)) * (K : ℝ) := by ring
          linarith
  have hyK_raw : y K ≤
      (d / c) * max (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * (Real.pi ^ 2 / 4) ^ (p * q) * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) +
        y 0 * ∏ k ∈ Finset.range K, (1 - 1 / s (b k)) := by
    by_cases hcase : (K : ℝ) ≤ (2 * D) / (c * α ^ ν)
    · have hrec0 := hrec 0 hK
      have hs0 : 1 ≤ s (b 0) := hs_ge1 (b 0) (hb_mem_I 0 hK)
      have ht0_pos : 0 < t (b 0) := ht_pos (b 0) (hb_mem_I 0 hK)
      have hinv_t0 : 1 / t (b 0) ≤ r (b 0) := by
        rw [← h_r_pos (b 0) (hb_mem_I 0 hK)]
        calc 1 / t (b 0) = 1 * (1 / t (b 0)) := (one_mul _).symm
          _ ≤ s (b 0) * (1 / t (b 0)) := mul_le_mul_of_nonneg_right hs0 (by positivity)
          _ = s (b 0) / t (b 0) := by ring
      have hbase : y (0 + 1) ≤ r (b 0) + y 0 * ∏ i ∈ Finset.range (0 + 1), (1 - 1 / s (b i)) := by
        rw [Finset.prod_range_one]
        rw [← h_inv_s 0 hK, ← h_inv_t 0 hK] at hrec0
        linarith
      have hdec : ∀ k, 0 + 1 ≤ k → k < K → s (b k) / t (b k) ≤ r (b 0) := by
        intro k _ hk
        rw [h_r_pos (b k) (hb_mem_I k hk)]
        dsimp [r]; rw [hb0]
        exact mul_le_mul_of_nonneg_left (hb_le1 k) (by positivity)
      have hext := extension_lemma_range (a := y) (b := b) (s := s) (t := t) (K := K) (Kbar := 0)
        (B := r (b 0)) (C := y 0) hK
        (fun k hk ↦ by rw [h_inv_s k hk, h_inv_t k hk]; exact hrec k hk)
        (fun k hk ↦ hs_ge1 (b k) (hb_mem_I k hk))
        (fun k hk ↦ ht_pos (b k) (hb_mem_I k hk))
        hdec hbase
      have hα_nu_le : α ^ ν ≤ (2 * D) / (c * (K : ℝ)) := by
        rw [le_div_iff₀ (by positivity)] at hcase
        rw [le_div_iff₀ (by positivity)]
        linarith [show (K : ℝ) * (c * α ^ ν) = α ^ ν * (c * (K : ℝ)) by ring]
      have hα_q_le : α ^ q ≤ ((2 * D) / (c * (K : ℝ))) ^ (q / ν) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hα0.le ν) hα_nu_le (div_nonneg hq.le hν.le)
        rwa [← Real.rpow_mul hα0.le, show ν * (q / ν) = q by field_simp [hν.ne']] at hpow
      have hr0_le : r (b 0) ≤ (d / c) * ((2 * D) / (c * (K : ℝ))) ^ (q / ν) := by
        dsimp [r]; rw [hb0, mul_one]
        calc d * α ^ q / c = (d / c) * α ^ q := by ring
          _ ≤ (d / c) * ((2 * D) / (c * (K : ℝ))) ^ (q / ν) :=
              mul_le_mul_of_nonneg_left hα_q_le (by positivity)
      have hmax_le := mul_le_mul_of_nonneg_left
        (le_max_left (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * (Real.pi ^ 2 / 4) ^ (p * q) * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))))
        (show 0 ≤ d / c by positivity)
      linarith
    · push Not at hcase
      let θv : ℝ := (2 * D) / (c * α ^ ν * (K : ℝ))
      have hθv_pos : 0 < θv := by dsimp [θv]; positivity
      have hθv_lt1 : θv < 1 := by
        dsimp [θv]
        rw [div_lt_one (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < c * α ^ ν)).mp hcase
        linarith [show (K : ℝ) * (c * α ^ ν) = c * α ^ ν * (K : ℝ) by ring]
      have hθv_gt_invK : ((K : ℝ))⁻¹ < θv ^ (1 / (2 * p * ν + 1)) := by
        have hθv_ge : 2 / (K : ℝ) ≤ θv := by
          dsimp [θv]
          have hD1 : 1 ≤ D := le_max_left _ _
          rw [div_le_div_iff₀ hKpos (by positivity)]
          nlinarith
        have hinvK_lt_θv : ((K : ℝ))⁻¹ < θv := by
          have : ((K : ℝ))⁻¹ < 2 / (K : ℝ) := by
            rw [inv_eq_one_div, div_lt_div_iff_of_pos_right hKpos]; norm_num
          exact this.trans_le hθv_ge
        have hexp_lt1 : 1 / (2 * p * ν + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [mul_pos hp hν])
        exact hinvK_lt_θv.trans_le (Real.self_le_rpow_of_le_one hθv_pos.le hθv_lt1.le hexp_lt1)
      let xbar : ℝ := (K : ℝ) * (1 - θv ^ (1 / (2 * p * ν + 1)))
      have hxbar_pos : 0 < xbar :=
        mul_pos hKpos (sub_pos.mpr (Real.rpow_lt_one hθv_pos.le hθv_lt1 (by positivity)))
      have hxbar_lt_K1 : xbar < (K : ℝ) - 1 := by
        dsimp [xbar]
        have hmul := mul_lt_mul_of_pos_left hθv_gt_invK hKpos
        rw [mul_inv_cancel₀ hKpos.ne'] at hmul
        linarith
      let Kbar : ℕ := Nat.floor xbar
      have hKbar_le_xbar : (Kbar : ℝ) ≤ xbar := Nat.floor_le hxbar_pos.le
      have hKbar1_lt_K : Kbar + 1 < K := by
        have hlt : (Kbar : ℝ) < ((K - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hK, Nat.cast_one]
          exact hKbar_le_xbar.trans_lt hxbar_lt_K1
        have hnat : Kbar < K - 1 := Nat.cast_lt.mp hlt
        omega
      have hKbar_lt_K : Kbar < K := by omega
      have hcond : ∀ k < Kbar + 1,
          -1 + 1 / (2 : ℝ) ≤ (b (k + 1) - b k) * ((d * α ^ q / c) * t (b k)) := by
        intro k hk
        have hk_le_xbar : (k : ℝ) ≤ xbar :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)).trans hKbar_le_xbar
        have hk_lt_K : k < K := by omega
        have hkey := hkey_cos k hk_lt_K
        have h1_sub_ge : θv ^ (1 / (2 * p * ν + 1)) ≤ 1 - (k : ℝ) / (K : ℝ) := by
          have hdiv : (k : ℝ) / (K : ℝ) ≤ 1 - θv ^ (1 / (2 * p * ν + 1)) := by
            rw [div_le_iff₀ hKpos]
            linarith [show (1 - θv ^ (1 / (2 * p * ν + 1))) * (K : ℝ) = xbar by
              dsimp [xbar]; ring]
          linarith
        have hpow_le : (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) ≤ θv⁻¹ := by
          have hp1 := Real.rpow_le_rpow_of_nonpos
            (Real.rpow_pos_of_pos hθv_pos _) h1_sub_ge
            (show -(2 * p * ν + 1) ≤ 0 by linarith [mul_pos hp hν])
          rw [← Real.rpow_mul hθv_pos.le,
            show (1 / (2 * p * ν + 1)) * -(2 * p * ν + 1) = -1 by
              field_simp [(show 0 < 2 * p * ν + 1 by positivity).ne'],
            Real.rpow_neg_one] at hp1
          exact hp1
        have hbound : (D / (c * α ^ ν * (K : ℝ))) *
            (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) ≤ 1 / 2 := by
          calc (D / (c * α ^ ν * (K : ℝ))) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1))
              = (θv / 2) * (1 - (k : ℝ) / (K : ℝ)) ^ (-(2 * p * ν + 1)) := by
                dsimp [θv]; ring
            _ ≤ (θv / 2) * θv⁻¹ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 1 / 2 := by field_simp [hθv_pos.ne']
        linarith
      have hgc := generalized_chung_deriv (a := y) (b := b) (s := s) (t := t)
        (r' := fun _ ↦ d * α ^ q / c) (I := I) (K := Kbar + 1) (lam := fun _ ↦ 2)
        (fun k hk ↦ by
          have hkK : k < K := by omega
          rw [h_inv_s k hkK, h_inv_t k hkK]
          exact hrec k hkK)
        (fun k _ ↦ hb_mem_I k (by omega))
        hs_ge1 ht_pos hr_conv hr_deriv
        (fun _ _ ↦ by norm_num) monotoneOn_const hcond Kbar (Nat.lt_succ_self Kbar)
      have hy_Kbar1 : y (Kbar + 1) ≤
          2 * r (b (Kbar + 1)) + y 0 * ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i)) := by
        rw [h_r_pos (b (Kbar + 1)) (hb_mem_I (Kbar + 1) hKbar1_lt_K),
          h_r_pos (b 0) (hb_mem_I 0 hK)] at hgc
        have hr0_nonneg : 0 ≤ r (b 0) := by
          dsimp [r]; exact mul_nonneg (by positivity) (hb_nonneg 0)
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (Kbar + 1), (1 - 1 / s (b i)) := by
          refine Finset.prod_nonneg fun i hi ↦ ?_
          have h1 : 1 ≤ s (b i) := hs_ge1 (b i) (hb_mem_I i (by
            have := Finset.mem_range.mp hi; omega))
          have hpos : 0 < s (b i) := by linarith
          have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
          linarith
        have hsub_mul := mul_le_mul_of_nonneg_right (show y 0 - 2 * r (b 0) ≤ y 0 by linarith)
          hprod_nn
        linarith
      have hw_anti : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ K → w j₂ ≤ w j₁ := by
        intro j₁ j₂ hj12 hj2K
        dsimp [w]
        have h1 : (j₁ : ℝ) * Real.pi / (K : ℝ) ≤ (j₂ : ℝ) * Real.pi / (K : ℝ) := by gcongr
        have h2 : (j₂ : ℝ) * Real.pi / (K : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hKpos, mul_comm Real.pi (K : ℝ)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj2K) Real.pi_pos.le
        have hc_anti := Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, h1.trans h2⟩ ⟨by positivity, h2⟩ h1
        linarith
      have hdec : ∀ k, Kbar + 1 ≤ k → k < K → s (b k) / t (b k) ≤ 2 * r (b (Kbar + 1)) := by
        intro k hk1 hkK
        rw [h_r_pos (b k) (hb_mem_I k hkK)]
        dsimp [r, b]
        have hwk_le : (w k) ^ (p * q) ≤ (w (Kbar + 1)) ^ (p * q) :=
          Real.rpow_le_rpow (hw_nonneg k) (hw_anti (Kbar + 1) k hk1 hkK.le) (by positivity)
        have hm := mul_le_mul_of_nonneg_left hwk_le (show 0 ≤ d * α ^ q / c by positivity)
        have hpos : 0 ≤ (d * α ^ q / c) * (w (Kbar + 1)) ^ (p * q) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (hw_nonneg _) _)
        linarith
      have hyK_ext := extension_lemma_range (a := y) (b := b) (s := s) (t := t)
        (K := K) (Kbar := Kbar) hKbar_lt_K
        (fun k hk ↦ by rw [h_inv_s k hk, h_inv_t k hk]; exact hrec k hk)
        (fun k hk ↦ hs_ge1 (b k) (hb_mem_I k hk))
        (fun k hk ↦ ht_pos (b k) (hb_mem_I k hk))
        hdec hy_Kbar1
      have hx_lt : xbar < ((Kbar + 1 : ℕ) : ℝ) := by
        dsimp [Kbar]; push_cast; exact Nat.lt_floor_add_one xbar
      have h1_sub_le : 1 - ((Kbar + 1 : ℕ) : ℝ) / (K : ℝ) ≤ θv ^ (1 / (2 * p * ν + 1)) := by
        have hdiv : 1 - θv ^ (1 / (2 * p * ν + 1)) < ((Kbar + 1 : ℕ) : ℝ) / (K : ℝ) := by
          rw [lt_div_iff₀ hKpos]
          linarith [show (1 - θv ^ (1 / (2 * p * ν + 1))) * (K : ℝ) = xbar by dsimp [xbar]; ring]
        linarith
      have hcos_up := (tech_one_add_cos_bounds hK hKbar1_lt_K.le).2
      have hw_Kbar1_le : w (Kbar + 1) ≤
          (Real.pi ^ 2 / 4) * θv ^ (2 / (2 * p * ν + 1)) := by
        have h1_sub_nonneg : 0 ≤ 1 - ((Kbar + 1 : ℕ) : ℝ) / (K : ℝ) :=
          sub_nonneg.mpr ((div_le_one hKpos).mpr (Nat.cast_le.mpr hKbar1_lt_K.le))
        have hsq_le : (1 - ((Kbar + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2 ≤
            (θv ^ (1 / (2 * p * ν + 1))) ^ 2 :=
          pow_le_pow_left₀ h1_sub_nonneg h1_sub_le 2
        rw [← Real.rpow_two (θv ^ _), ← Real.rpow_mul hθv_pos.le,
          show 1 / (2 * p * ν + 1) * 2 = 2 / (2 * p * ν + 1) by ring] at hsq_le
        have hw_ub : w (Kbar + 1) ≤ (Real.pi ^ 2 / 4) *
            (1 - ((Kbar + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by dsimp [w]; linarith
        exact hw_ub.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      have hb_Kbar1_le : b (Kbar + 1) ≤
          (Real.pi ^ 2 / 4) ^ (p * q) * θv ^ ((2 * p * q) / (2 * p * ν + 1)) := by
        dsimp [b]
        have hp1 : (w (Kbar + 1)) ^ (p * q) ≤
            ((Real.pi ^ 2 / 4) * θv ^ (2 / (2 * p * ν + 1))) ^ (p * q) :=
          Real.rpow_le_rpow (hw_nonneg (Kbar + 1)) hw_Kbar1_le (mul_nonneg hp.le hq.le)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hθv_pos.le _),
          ← Real.rpow_mul hθv_pos.le,
          show (2 / (2 * p * ν + 1)) * (p * q) = (2 * p * q) / (2 * p * ν + 1) by ring] at hp1
        exact hp1
      have hα_θv : α ^ q * θv ^ ((2 * p * q) / (2 * p * ν + 1)) =
          α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1)) := by
        have hθv_split : θv = (α ^ ν)⁻¹ * ((2 * D) / (c * (K : ℝ))) := by
          dsimp [θv]; field_simp
        rw [hθv_split, Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hα0.le ν))
          (by positivity), Real.inv_rpow (Real.rpow_nonneg hα0.le ν),
          ← Real.rpow_mul hα0.le, ← Real.rpow_neg hα0.le, ← mul_assoc, ← Real.rpow_add hα0]
        congr 2
        have hden_ne : (2 * p * ν + 1) ≠ 0 := (by positivity : 0 < 2 * p * ν + 1).ne'
        field_simp [hden_ne]; ring
      have hr_Kbar1_le : 2 * r (b (Kbar + 1)) ≤
          (d / c) * (2 * (Real.pi ^ 2 / 4) ^ (p * q) * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) := by
        dsimp [r]
        have hm := mul_le_mul_of_nonneg_left hb_Kbar1_le
          (show 0 ≤ 2 * (d * α ^ q / c) by positivity)
        have hrhs : 2 * (d * α ^ q / c) *
            ((Real.pi ^ 2 / 4) ^ (p * q) * θv ^ ((2 * p * q) / (2 * p * ν + 1))) =
            (d / c) * (2 * (Real.pi ^ 2 / 4) ^ (p * q) *
              (α ^ q * θv ^ ((2 * p * q) / (2 * p * ν + 1)))) := by ring
        rw [hrhs, hα_θv] at hm
        have hassoc : (d / c) * (2 * (Real.pi ^ 2 / 4) ^ (p * q) *
            (α ^ (q / (2 * p * ν + 1)) *
              ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1)))) =
          (d / c) * (2 * (Real.pi ^ 2 / 4) ^ (p * q) * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))) := by ring
        rw [hassoc] at hm
        linarith
      have hmax_r := mul_le_mul_of_nonneg_left
        (le_max_right (((2 * D) / (c * (K : ℝ))) ^ (q / ν))
          (2 * (Real.pi ^ 2 / 4) ^ (p * q) * α ^ (q / (2 * p * ν + 1)) *
            ((2 * D) / (c * (K : ℝ))) ^ ((2 * p * q) / (2 * p * ν + 1))))
        (show 0 ≤ d / c by positivity)
      linarith
  have hy0_prod := mul_le_mul_of_nonneg_left hprod_bound hy0
  linarith

/-! ### Nonlinear `(θ, μ)`-PL Exponential and Cosine Recursion Rates -/

/-- Nonlinear `(θ, μ)`-PL recursion bound under exponential step sizes
`α_k = α * (β / K) ^ (p * k / K)`. -/
theorem pl_exp_recursion_rate {y : ℕ → ℝ} {θ τ δ l₁ l₂ l₃ αBar α β p : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hBar_pos : 0 < αBar) (hBar : SatisfiesPLRelaxationBound θ τ δ l₁ l₂ l₃ αBar)
    (hα_pos : 0 < α) (hα_le : α ≤ αBar) (hβ0 : 0 < β) (hβK : β < (K : ℝ)) (hp : 0 < p)
    (hy_nn : ∀ k ≤ K, 0 ≤ y k)
    (hrec : ∀ k < K,
      y (k + 1) ≤ (1 + l₁ * (expStep K α β p k) ^ τ) * y k -
        l₂ * (expStep K α β p k) * (y k) ^ (2 * θ) + l₃ * (expStep K α β p k) ^ τ) :
    let ϱ := plVarro θ τ
    let ω := plOmega θ τ
    let ζ := plZeta θ δ l₂ l₃
    let ξ := plXi θ δ l₂ l₃
    y K ≤
      4 * ζ * max (((2 * p * (ω / ϱ) * Real.log ((K : ℝ) / β)) / (ξ * (K : ℝ))) ^ ω)
          (α ^ (ω / ϱ) * (β / (K : ℝ)) ^ (p * (ω / ϱ))) +
        y 0 * Real.exp
          (-(ξ * α ^ (1 / ϱ) / (p / ϱ)) *
            ((1 - (β / (K : ℝ)) ^ (p / ϱ)) * (K : ℝ) / Real.log ((K : ℝ) / β))) := by
  intro ϱ ω ζ ξ
  have hp_all := pl_params_pos hθ hτ hδ hl₂ hl₃
  have hϱ_pos : 0 < ϱ := hp_all.1
  have hω_pos : 0 < ω := hp_all.2.1
  have hζ_nn : 0 ≤ ζ := hp_all.2.2.1
  have hξ_pos : 0 < ξ := hp_all.2.2.2
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let ν : ℝ := 1 / ϱ
  let q : ℝ := ω / ϱ
  have hν_pos : 0 < ν := one_div_pos.mpr hϱ_pos
  have hq_pos : 0 < q := div_pos hω_pos hϱ_pos
  have hν_add_q : ν + q = τ := by
    dsimp [ν, q, ϱ, ω]
    rw [plVarro_def, plOmega_def]
    have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hθ.1]
    have hden_ne : ((2 * θ - 1) * τ + 1) ≠ 0 := by nlinarith [hθ.1]
    have hdiv2 : ((τ - 1) / ((2 * θ - 1) * τ + 1)) / ((2 * θ) / ((2 * θ - 1) * τ + 1)) =
        (τ - 1) / (2 * θ) := div_div_div_cancel_right₀ hden_ne (τ - 1) (2 * θ)
    rw [hdiv2, one_div_div, ← add_div, div_eq_iff h2θ_ne]
    ring
  have hq_div_ν : q / ν = ω := by
    dsimp [q, ν]; field_simp [hϱ_pos.ne']
  have hα_le_c : α ≤ ξ ^ (-1 / ν) := by
    have h1 : -1 / ν = -ϱ := by dsimp [ν]; field_simp [hϱ_pos.ne']
    rw [h1]
    have hc1 : ξ * αBar ^ (1 / ϱ) ≤ 1 := hBar.2
    have hpow : αBar ^ (1 / ϱ) ≤ ξ⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.mpr hξ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hξ_pos.ne', one_mul, mul_one] at hm
    have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hBar_pos.le _) hpow hϱ_pos.le
    rw [← Real.rpow_mul hBar_pos.le,
      show (1 / ϱ) * ϱ = 1 by field_simp [hϱ_pos.ne'], Real.rpow_one,
      Real.inv_rpow hξ_pos.le, ← Real.rpow_neg hξ_pos.le] at hp1
    exact hα_le.trans hp1
  have hlin_step : ∀ k < K,
      y (k + 1) ≤ (1 - ξ * (expStep K α β p k) ^ ν) * y k +
        (2 * ζ * ξ) * (expStep K α β p k) ^ (ν + q) := by
    intro k hk
    have hstep_bds := expStep_pos_and_le hK hα_pos hβ0 hβK hp k
    have hl := pl_nonlinear_to_linear_step hθ hτ hδ hl₁ hl₂ hl₃ hBar
      hstep_bds.1 (hstep_bds.2.trans hα_le) (hy_nn k hk.le) (hrec k hk)
    rwa [hν_add_q]
  rcases eq_or_lt_of_le hζ_nn with hζ_zero | hζ_pos
  · -- Noise-free edge case ζ = 0: pure contraction `y_{k+1} ≤ (1 - ξ * α_k ^ ν) * y_k`
    have h0 : 2 * ζ * ξ = 0 := by rw [← hζ_zero]; ring
    have hind : y K ≤ y 0 * ∏ k ∈ Finset.range K, (1 - ξ * (expStep K α β p k) ^ ν) := by
      have hall : ∀ n ≤ K, y n ≤ y 0 * ∏ k ∈ Finset.range n, (1 - ξ * (expStep K α β p k) ^ ν) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ j ih =>
          intro hjK
          have hj_lt : j < K := Nat.lt_of_succ_le hjK
          have hs := hlin_step j hj_lt
          rw [h0, zero_mul, add_zero] at hs
          have hstep_bds := expStep_pos_and_le hK hα_pos hβ0 hβK hp j
          have h1_nn : 0 ≤ 1 - ξ * (expStep K α β p j) ^ ν := by
            have hp1 := Real.rpow_le_rpow hstep_bds.1.le (hstep_bds.2.trans hα_le) hν_pos.le
            have hm := (mul_le_mul_of_nonneg_left hp1 hξ_pos.le).trans hBar.2
            linarith
          rw [Finset.prod_range_succ]
          calc y (j + 1) ≤ (1 - ξ * (expStep K α β p j) ^ ν) * y j := hs
            _ ≤ (1 - ξ * (expStep K α β p j) ^ ν) *
                  (y 0 * ∏ k ∈ Finset.range j, (1 - ξ * (expStep K α β p k) ^ ν)) :=
                mul_le_mul_of_nonneg_left (ih hj_lt.le) h1_nn
            _ = y 0 * ((∏ k ∈ Finset.range j, (1 - ξ * (expStep K α β p k) ^ ν)) *
                  (1 - ξ * (expStep K α β p j) ^ ν)) := by ring
      exact hall K le_rfl
    -- Bound the product directly via the geometric sum of step sizes.
    let γ : ℝ := (β / (K : ℝ)) ^ (p / (K : ℝ))
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (div_pos hβ0 hKpos) _
    have hγ_lt1 : γ < 1 :=
      Real.rpow_lt_one (div_nonneg hβ0.le hKpos.le) ((div_lt_one hKpos).mpr hβK) (by positivity)
    have h1 : ∀ k ∈ Finset.range K, -1 ≤ -(ξ * (expStep K α β p k) ^ ν) := fun k _ ↦ by
      have hstep_bds := expStep_pos_and_le hK hα_pos hβ0 hβK hp k
      have hp1 := Real.rpow_le_rpow hstep_bds.1.le (hstep_bds.2.trans hα_le) hν_pos.le
      have hm := (mul_le_mul_of_nonneg_left hp1 hξ_pos.le).trans hBar.2
      linarith
    have hp_prod := tech_prod_one_add_le_exp_sum (Finset.range K) h1
    have hprod_eq : ∏ k ∈ Finset.range K, (1 - ξ * (expStep K α β p k) ^ ν) =
        ∏ k ∈ Finset.range K, (1 + -(ξ * (expStep K α β p k) ^ ν)) := by
      simp only [sub_eq_add_neg]
    have hsum_eq : ∑ k ∈ Finset.range K, -(ξ * (expStep K α β p k) ^ ν) =
        -ξ * α ^ ν * ∑ k ∈ Finset.range K, (γ ^ ν) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [expStep_def, Real.mul_rpow hα_pos.le (pow_nonneg hγ_pos.le k),
        ← Real.rpow_natCast γ k, ← Real.rpow_mul hγ_pos.le,
        ← Real.rpow_natCast (γ ^ ν) k, ← Real.rpow_mul hγ_pos.le, mul_comm (k : ℝ) ν]
      ring
    have hγν_pos : 0 < γ ^ ν := Real.rpow_pos_of_pos hγ_pos ν
    have hγν_lt1 : γ ^ ν < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt1 hν_pos
    have hlogγ_eq : Real.log γ = -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) := by
      dsimp [γ]
      rw [Real.log_rpow (div_pos hβ0 hKpos), Real.log_div hβ0.ne' hKpos.ne',
        Real.log_div hKpos.ne' hβ0.ne']
      ring
    have hgeom : ∑ k ∈ Finset.range K, (γ ^ ν) ^ k =
        (1 - (β / (K : ℝ)) ^ (p * ν)) / (1 - γ ^ ν) := by
      rw [geom_sum_eq hγν_lt1.ne]
      have hpowK : (γ ^ ν) ^ K = (β / (K : ℝ)) ^ (p * ν) := by
        dsimp [γ]
        rw [← Real.rpow_natCast _ K, ← Real.rpow_mul hγ_pos.le,
          ← Real.rpow_mul (div_nonneg hβ0.le hKpos.le)]
        congr 1; field_simp [hKpos.ne']
      rw [hpowK, ← neg_div_neg_eq]; ring
    have h1_sub_le : 1 - γ ^ ν ≤ p * ν * Real.log ((K : ℝ) / β) / (K : ℝ) := by
      have hlog : Real.log (γ ^ ν) ≤ γ ^ ν - 1 := Real.log_le_sub_one_of_pos hγν_pos
      rw [Real.log_rpow hγ_pos, hlogγ_eq] at hlog
      linarith [show ν * -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) =
        -(p * ν * Real.log ((K : ℝ) / β) / (K : ℝ)) by ring]
    have hgeom_ge : (1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) /
        (p * ν * Real.log ((K : ℝ) / β)) ≤ ∑ k ∈ Finset.range K, (γ ^ ν) ^ k := by
      have hlogK_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβK)
      rw [hgeom, div_le_div_iff₀ (by positivity) (sub_pos.mpr hγν_lt1)]
      have hnum : 0 ≤ 1 - (β / (K : ℝ)) ^ (p * ν) := by
        have : (β / (K : ℝ)) ^ (p * ν) ≤ 1 :=
          Real.rpow_le_one (div_nonneg hβ0.le hKpos.le) ((div_le_one hKpos).mpr hβK.le)
            (by positivity)
        linarith
      calc (1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) * (1 - γ ^ ν)
          ≤ (1 - (β / (K : ℝ)) ^ (p * ν)) * (K : ℝ) *
              (p * ν * Real.log ((K : ℝ) / β) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_sub_le (mul_nonneg hnum hKpos.le)
        _ = (1 - (β / (K : ℝ)) ^ (p * ν)) * (p * ν * Real.log ((K : ℝ) / β)) := by
            field_simp [hKpos.ne']
    have hprod_le : ∏ k ∈ Finset.range K, (1 - ξ * (expStep K α β p k) ^ ν) ≤
        Real.exp (-(ξ * α ^ (1 / ϱ) / (p / ϱ)) *
          ((1 - (β / (K : ℝ)) ^ (p / ϱ)) * (K : ℝ) / Real.log ((K : ℝ) / β))) := by
      rw [hprod_eq]
      refine hp_prod.trans ?_
      rw [hsum_eq, Real.exp_le_exp]
      have hm := mul_le_mul_of_nonneg_left hgeom_ge (show 0 ≤ ξ * α ^ ν by positivity)
      have hpν : p * ν = p / ϱ := by dsimp [ν]; ring
      rw [hpν] at hm
      have hlhs : ξ * α ^ ν *
          ((1 - (β / (K : ℝ)) ^ (p / ϱ)) * (K : ℝ) / (p / ϱ * Real.log ((K : ℝ) / β))) =
          (ξ * α ^ (1 / ϱ) / (p / ϱ)) *
            ((1 - (β / (K : ℝ)) ^ (p / ϱ)) * (K : ℝ) / Real.log ((K : ℝ) / β)) := by
        dsimp [ν]; ring
      linarith
    have hy0_mul := mul_le_mul_of_nonneg_left hprod_le (hy_nn 0 (Nat.zero_le K))
    rw [← hζ_zero, mul_zero, zero_mul, zero_add]
    exact hind.trans hy0_mul
  · -- Main case 0 < ζ: apply `exp_recursion_rate` directly!
    have hd_pos : 0 < 2 * ζ * ξ := by positivity
    have hexp := exp_recursion_rate hK hβ0 hβK hp hξ_pos hd_pos hν_pos hq_pos hα_pos hα_le_c
      (hy_nn 0 (Nat.zero_le K)) hlin_step
    have hcoef : 2 * (2 * ζ * ξ) / ξ = 4 * ζ := by field_simp [hξ_pos.ne']; ring
    have hpν : p * ν = p / ϱ := by dsimp [ν]; ring
    rw [hcoef, hq_div_ν, hpν] at hexp
    exact hexp

/-- Nonlinear `(θ, μ)`-PL recursion bound under cosine step sizes
`α_k = α * ((1 + cos(k * π / K)) / 2) ^ p`. -/
theorem pl_cos_recursion_rate {y : ℕ → ℝ} {θ τ δ l₁ l₂ l₃ αBar α p : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hBar_pos : 0 < αBar) (hBar : SatisfiesPLRelaxationBound θ τ δ l₁ l₂ l₃ αBar)
    (hα_pos : 0 < α) (hα_le : α ≤ αBar) (hp : 0 < p)
    (hy_nn : ∀ k ≤ K, 0 ≤ y k)
    (hrec : ∀ k < K,
      y (k + 1) ≤ (1 + l₁ * (cosStep K α p k) ^ τ) * y k -
        l₂ * (cosStep K α p k) * (y k) ^ (2 * θ) + l₃ * (cosStep K α p k) ^ τ) :
    let ϱ := plVarro θ τ
    let ω := plOmega θ τ
    let ζ := plZeta θ δ l₂ l₃
    let ξ := plXi θ δ l₂ l₃
    let D := max (1 : ℝ) (2 * p * (ω / ϱ) * Real.pi ^ 2)
    y K ≤
      2 * ζ * max (((2 * D) / (ξ * (K : ℝ))) ^ ω)
          (2 * (Real.pi ^ 2 / 4) ^ (p * (ω / ϱ)) * α ^ (ω / (2 * p + ϱ)) *
            ((2 * D) / (ξ * (K : ℝ))) ^ ((2 * p * ω) / (2 * p + ϱ))) +
        y 0 * Real.exp (-(ξ * α ^ (1 / ϱ) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱ)) * (K : ℝ)) := by
  intro ϱ ω ζ ξ D
  have hp_all := pl_params_pos hθ hτ hδ hl₂ hl₃
  have hϱ_pos : 0 < ϱ := hp_all.1
  have hω_pos : 0 < ω := hp_all.2.1
  have hζ_nn : 0 ≤ ζ := hp_all.2.2.1
  have hξ_pos : 0 < ξ := hp_all.2.2.2
  let ν : ℝ := 1 / ϱ
  let q : ℝ := ω / ϱ
  have hν_pos : 0 < ν := one_div_pos.mpr hϱ_pos
  have hq_pos : 0 < q := div_pos hω_pos hϱ_pos
  have hν_add_q : ν + q = τ := by
    dsimp [ν, q, ϱ, ω]
    rw [plVarro_def, plOmega_def]
    have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hθ.1]
    have hden_ne : ((2 * θ - 1) * τ + 1) ≠ 0 := by nlinarith [hθ.1]
    have hdiv2 : ((τ - 1) / ((2 * θ - 1) * τ + 1)) / ((2 * θ) / ((2 * θ - 1) * τ + 1)) =
        (τ - 1) / (2 * θ) := div_div_div_cancel_right₀ hden_ne (τ - 1) (2 * θ)
    rw [hdiv2, one_div_div, ← add_div, div_eq_iff h2θ_ne]
    ring
  have hq_div_ν : q / ν = ω := by dsimp [q, ν]; field_simp [hϱ_pos.ne']
  have hα_le_c : α ≤ ξ ^ (-1 / ν) := by
    have h1 : -1 / ν = -ϱ := by dsimp [ν]; field_simp [hϱ_pos.ne']
    rw [h1]
    have hc1 : ξ * αBar ^ (1 / ϱ) ≤ 1 := hBar.2
    have hpow : αBar ^ (1 / ϱ) ≤ ξ⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.mpr hξ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hξ_pos.ne', one_mul, mul_one] at hm
    have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hBar_pos.le _) hpow hϱ_pos.le
    rw [← Real.rpow_mul hBar_pos.le,
      show (1 / ϱ) * ϱ = 1 by field_simp [hϱ_pos.ne'], Real.rpow_one,
      Real.inv_rpow hξ_pos.le, ← Real.rpow_neg hξ_pos.le] at hp1
    exact hα_le.trans hp1
  have hlin_step : ∀ k < K,
      y (k + 1) ≤ (1 - ξ * (cosStep K α p k) ^ ν) * y k +
        (2 * ζ * ξ) * (cosStep K α p k) ^ (ν + q) := by
    intro k hk
    have hstep_bds := cosStep_pos_and_le hK hk hα_pos hp
    have hl := pl_nonlinear_to_linear_step hθ hτ hδ hl₁ hl₂ hl₃ hBar
      hstep_bds.1 (hstep_bds.2.trans hα_le) (hy_nn k hk.le) (hrec k hk)
    rwa [hν_add_q]
  rcases eq_or_lt_of_le hζ_nn with hζ_zero | hζ_pos
  · have h0 : 2 * ζ * ξ = 0 := by rw [← hζ_zero]; ring
    have hind : y K ≤ y 0 * ∏ k ∈ Finset.range K, (1 - ξ * (cosStep K α p k) ^ ν) := by
      have hall : ∀ n ≤ K, y n ≤ y 0 * ∏ k ∈ Finset.range n, (1 - ξ * (cosStep K α p k) ^ ν) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ j ih =>
          intro hjK
          have hj_lt : j < K := Nat.lt_of_succ_le hjK
          have hs := hlin_step j hj_lt
          rw [h0, zero_mul, add_zero] at hs
          have hstep_bds := cosStep_pos_and_le hK hj_lt hα_pos hp
          have h1_nn : 0 ≤ 1 - ξ * (cosStep K α p j) ^ ν := by
            have hp1 := Real.rpow_le_rpow hstep_bds.1.le (hstep_bds.2.trans hα_le) hν_pos.le
            have hm := (mul_le_mul_of_nonneg_left hp1 hξ_pos.le).trans hBar.2
            linarith
          rw [Finset.prod_range_succ]
          calc y (j + 1) ≤ (1 - ξ * (cosStep K α p j) ^ ν) * y j := hs
            _ ≤ (1 - ξ * (cosStep K α p j) ^ ν) *
                  (y 0 * ∏ k ∈ Finset.range j, (1 - ξ * (cosStep K α p k) ^ ν)) :=
                mul_le_mul_of_nonneg_left (ih hj_lt.le) h1_nn
            _ = y 0 * ((∏ k ∈ Finset.range j, (1 - ξ * (cosStep K α p k) ^ ν)) *
                  (1 - ξ * (cosStep K α p j) ^ ν)) := by ring
      exact hall K le_rfl
    have h1 : ∀ k ∈ Finset.range K, -1 ≤ -(ξ * (cosStep K α p k) ^ ν) := fun k hk ↦ by
      have hstep_bds := cosStep_pos_and_le hK (Finset.mem_range.mp hk) hα_pos hp
      have hp1 := Real.rpow_le_rpow hstep_bds.1.le (hstep_bds.2.trans hα_le) hν_pos.le
      have hm := (mul_le_mul_of_nonneg_left hp1 hξ_pos.le).trans hBar.2
      linarith
    have hp_prod := tech_prod_one_add_le_exp_sum (Finset.range K) h1
    have hprod_eq : ∏ k ∈ Finset.range K, (1 - ξ * (cosStep K α p k) ^ ν) =
        ∏ k ∈ Finset.range K, (1 + -(ξ * (cosStep K α p k) ^ ν)) := by
      simp only [sub_eq_add_neg]
    have hsum_eq : ∑ k ∈ Finset.range K, -(ξ * (cosStep K α p k) ^ ν) =
        -ξ * α ^ ν * ∑ k ∈ Finset.range K,
          ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ (p * ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw_nn : 0 ≤ (1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2 := by
        linarith [Real.neg_one_le_cos ((k : ℝ) * Real.pi / (K : ℝ))]
      rw [cosStep_def, Real.mul_rpow hα_pos.le (Real.rpow_nonneg hw_nn p),
        ← Real.rpow_mul hw_nn]
      ring
    have hsum_cos := tech_sum_half_one_add_cos_rpow_ge hK (mul_pos hp hν_pos)
    have hprod_le : ∏ k ∈ Finset.range K, (1 - ξ * (cosStep K α p k) ^ ν) ≤
        Real.exp (-(ξ * α ^ (1 / ϱ) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱ)) * (K : ℝ)) := by
      rw [hprod_eq]
      refine hp_prod.trans ?_
      rw [hsum_eq, Real.exp_le_exp]
      have hm := mul_le_mul_of_nonneg_left hsum_cos (show 0 ≤ ξ * α ^ ν by positivity)
      have hpν : p * ν = p / ϱ := by dsimp [ν]; ring
      rw [hpν] at hm
      have hlhs : ξ * α ^ ν * ((K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱ)) =
          (ξ * α ^ (1 / ϱ) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱ)) * (K : ℝ) := by dsimp [ν]; ring
      rw [show -ξ * α ^ ν * ∑ k ∈ Finset.range K,
          ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ (p * ν) =
        -(ξ * α ^ ν * ∑ k ∈ Finset.range K,
          ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ (p / ϱ)) by rw [hpν]; ring]
      linarith
    have hy0_mul := mul_le_mul_of_nonneg_left hprod_le (hy_nn 0 (Nat.zero_le K))
    rw [← hζ_zero, mul_zero, zero_mul, zero_add]
    exact hind.trans hy0_mul
  · have hd_pos : 0 < 2 * ζ * ξ := by positivity
    have hcos := cos_recursion_rate hK hp hξ_pos hd_pos hν_pos hq_pos hα_pos hα_le_c
      (hy_nn 0 (Nat.zero_le K)) hlin_step
    dsimp only at hcos
    have hcoef : (2 * ζ * ξ) / ξ = 2 * ζ := by field_simp [hξ_pos.ne']
    have hpν : p * ν = p / ϱ := by dsimp [ν]; ring
    have hexp1 : q / (2 * p * ν + 1) = ω / (2 * p + ϱ) := by
      dsimp [q, ν]
      have hden_ne : 2 * p + ϱ ≠ 0 := (by positivity : 0 < 2 * p + ϱ).ne'
      field_simp [hϱ_pos.ne', hden_ne]
    have hexp2 : (2 * p * q) / (2 * p * ν + 1) = (2 * p * ω) / (2 * p + ϱ) := by
      dsimp [q, ν]
      have hden_ne : 2 * p + ϱ ≠ 0 := (by positivity : 0 < 2 * p + ϱ).ne'
      field_simp [hϱ_pos.ne', hden_ne]
    rw [hcoef, hq_div_ν, hpν, hexp1, hexp2] at hcos
    exact hcos

end Papers.arxiv_2406_05637

end
