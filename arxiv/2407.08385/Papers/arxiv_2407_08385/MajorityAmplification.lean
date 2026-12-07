module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.DualityAndErrorReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority as a hardness amplifier (Section 3.2, Lemma 1.3)

This module proves Section 3.2 of `arXiv:2407.08385` unconditionally under standard Lean axioms:

* Decomposition of a dual witness `ψ` into `μ₁ = 2 ψ₊`, `μ₀ = 2 ψ₋` with
  `E_{μ₁}[g] > 1 - ε` (Lemma 3.7 / `lem:avg-mu-1`) and `E_{μ₀}[g] < ε` (Lemma 3.8 /
  `lem:avg-mu-0`).
* The block-averaging linear operator `L` (Equation 6 / `defn:linear-operator-maj`) and its
  degree-reduction property `deg(L p) ≤ deg(p) / d` (Lemma 3.9 / `lem:L-decreases-deg`).
* Approximation of `f` by `L p_h` within error `δ + ε` for odd `t = Θ(log n + log(1/δ))`
  (Lemma 3.10), using exact Bernoulli majority evaluation via `bernsteinMaj` and unit-cube
  multilinear robustness (`multilinearExt_isRobustApproxOnUnitCube`).
* **Lemma 1.3 (`lem: Maj as amplification function`)**:
  `adeg(f ∘ Maj_t ∘ g) = Ω(adeg(f) · adeg(g))` for all `t ≥ 4 * Nat.clog 2 (n + 1) + 9`
  (extended from odd to arbitrary arity via `isProjection_majority_odd_succ`).

## Main definitions

* `Papers.arxiv_2407_08385.dualPosDist`, `Papers.arxiv_2407_08385.dualNegDist`: positive and
  negative probability distributions of a balanced dual witness `ψ`.
* `Papers.arxiv_2407_08385.blockAvgOp`: the block-averaging linear operator `L`.
* `Papers.arxiv_2407_08385.ampBlockAvgOp`: the two-level averaging operator for `f ∘ Maj_t ∘ g`.

## Main results

* `Papers.arxiv_2407_08385.lemma_3_7_avg_mu_1`, `Papers.arxiv_2407_08385.lemma_3_8_avg_mu_0`:
  high accuracy of `μ₁` and `μ₀` on `g`.
* `Papers.arxiv_2407_08385.lemma_3_9_L_decreases_deg`: degree contraction under `ampBlockAvgOp`.
* `Papers.arxiv_2407_08385.lemma_3_10_approx_f`: `‖f - L p_h‖_∞ ≤ δ + ε`.
* `Papers.arxiv_2407_08385.lemma_1_3_maj_amplification`,
  `Papers.arxiv_2407_08385.lemma_1_3_maj_amplification_odd`:
  `adeg(f ∘ Maj_t ∘ g) = Ω(adeg(f) · adeg(g))`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Dual distributions `μ₁`, `μ₀` and Lemmas 3.7–3.8 -/

/-- Positive part distribution `μ₁(x) = 2 max(ψ(x), 0)` of a balanced unit-L1 dual witness `ψ`. -/
@[expose] noncomputable def dualPosDist {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) : ℝ :=
  if 0 < ψ x then 2 * ψ x else 0

/-- Negative part distribution `μ₀(x) = 2 max(-ψ(x), 0)` of a balanced unit-L1 dual witness `ψ`. -/
@[expose] noncomputable def dualNegDist {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) : ℝ :=
  if ψ x < 0 then 2 * (-ψ x) else 0

theorem dualPosDist_nonneg {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) :
    0 ≤ dualPosDist ψ x := by
  unfold dualPosDist
  split_ifs with h <;> linarith

theorem dualNegDist_nonneg {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) :
    0 ≤ dualNegDist ψ x := by
  unfold dualNegDist
  split_ifs with h <;> linarith

theorem dualPosDist_eq_max {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) :
    dualPosDist ψ x = 2 * max (ψ x) 0 := by
  unfold dualPosDist
  by_cases h : 0 < ψ x
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (not_lt.1 h)]

theorem dualNegDist_eq_max {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) :
    dualNegDist ψ x = 2 * max (-ψ x) 0 := by
  unfold dualNegDist
  by_cases h : ψ x < 0
  · simp [h, max_eq_left (by linarith : (0 : ℝ) ≤ -ψ x)]
  · simp [h, max_eq_right (by linarith : -ψ x ≤ 0)]

theorem dualPosDist_eq_zero_of_nonpos {m : ℕ} {ψ : BitString m → ℝ} {x : BitString m}
    (h : ψ x ≤ 0) : dualPosDist ψ x = 0 := by
  simp [dualPosDist, not_lt.2 h]

theorem dualPosDist_sub_dualNegDist {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) :
    dualPosDist ψ x - dualNegDist ψ x = 2 * ψ x := by
  unfold dualPosDist dualNegDist
  rcases lt_trichotomy (ψ x) 0 with h | h | h
  · simp only [not_lt.2 h.le, h, ↓reduceIte]; ring
  · simp only [h, lt_irrefl, ↓reduceIte]; ring
  · simp only [h, not_lt.2 h.le, ↓reduceIte]; ring

theorem dualPosDist_add_dualNegDist {m : ℕ} (ψ : BitString m → ℝ) (x : BitString m) :
    dualPosDist ψ x + dualNegDist ψ x = 2 * |ψ x| := by
  unfold dualPosDist dualNegDist
  rcases lt_trichotomy (ψ x) 0 with h | h | h
  · simp only [not_lt.2 h.le, h, ↓reduceIte, abs_of_neg h]; ring
  · simp only [h, lt_irrefl, ↓reduceIte, abs_zero]; ring
  · simp only [h, not_lt.2 h.le, ↓reduceIte, abs_of_pos h]; ring

theorem sum_dualPosDist {m : ℕ} {ψ : BitString m → ℝ}
    (hnorm : ∑ x, |ψ x| = 1) (hbal : ∑ x, ψ x = 0) :
    ∑ x, dualPosDist ψ x = 1 := by
  have hadd : ∑ x, (dualPosDist ψ x + dualNegDist ψ x) = 2 := by
    simp only [dualPosDist_add_dualNegDist, ← mul_sum, hnorm, mul_one]
  have hsub : ∑ x, (dualPosDist ψ x - dualNegDist ψ x) = 0 := by
    simp only [dualPosDist_sub_dualNegDist, ← mul_sum, hbal, mul_zero]
  rw [sum_add_distrib] at hadd
  rw [sum_sub_distrib] at hsub
  linarith

theorem sum_dualNegDist {m : ℕ} {ψ : BitString m → ℝ}
    (hnorm : ∑ x, |ψ x| = 1) (hbal : ∑ x, ψ x = 0) :
    ∑ x, dualNegDist ψ x = 1 := by
  have hadd : ∑ x, (dualPosDist ψ x + dualNegDist ψ x) = 2 := by
    simp only [dualPosDist_add_dualNegDist, ← mul_sum, hnorm, mul_one]
  have hsub : ∑ x, (dualPosDist ψ x - dualNegDist ψ x) = 0 := by
    simp only [dualPosDist_sub_dualNegDist, ← mul_sum, hbal, mul_zero]
  rw [sum_add_distrib] at hadd
  rw [sum_sub_distrib] at hsub
  linarith

/-- Lemma 3.7 (`lem:avg-mu-1`): `E_{x ~ μ₁}[g(x)] > 1 - ε`. -/
theorem lemma_3_7_avg_mu_1 {m : ℕ} {g : BooleanFunction m} {ψ : BitString m → ℝ} {ε : ℝ}
    (hcorr : (1 - ε) / 2 < ∑ x, ψ x * bitVal ℝ (g x)) :
    1 - ε < ∑ x, dualPosDist ψ x * bitVal ℝ (g x) := by
  have hdiff : ∑ x, dualPosDist ψ x * bitVal ℝ (g x) - ∑ x, dualNegDist ψ x * bitVal ℝ (g x) =
      2 * ∑ x, ψ x * bitVal ℝ (g x) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sub_mul, dualPosDist_sub_dualNegDist]
    ring
  have hnonneg : 0 ≤ ∑ x, dualNegDist ψ x * bitVal ℝ (g x) :=
    sum_nonneg fun x _ => mul_nonneg (dualNegDist_nonneg ψ x) (by cases g x <;> norm_num)
  linarith

/-- Lemma 3.8 (`lem:avg-mu-0`): `E_{x ~ μ₀}[g(x)] < ε`. -/
theorem lemma_3_8_avg_mu_0 {m : ℕ} {g : BooleanFunction m} {ψ : BitString m → ℝ} {ε : ℝ}
    (hnorm : ∑ x, |ψ x| = 1) (hbal : ∑ x, ψ x = 0)
    (hcorr : (1 - ε) / 2 < ∑ x, ψ x * bitVal ℝ (g x)) :
    ∑ x, dualNegDist ψ x * bitVal ℝ (g x) < ε := by
  have hdiff : ∑ x, dualPosDist ψ x * bitVal ℝ (g x) - ∑ x, dualNegDist ψ x * bitVal ℝ (g x) =
      2 * ∑ x, ψ x * bitVal ℝ (g x) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sub_mul, dualPosDist_sub_dualNegDist]
    ring
  have hle1 : ∑ x, dualPosDist ψ x * bitVal ℝ (g x) ≤ 1 := by
    calc ∑ x, dualPosDist ψ x * bitVal ℝ (g x)
        ≤ ∑ x, dualPosDist ψ x := sum_le_sum fun x _ => by
            cases g x <;> simp [dualPosDist_nonneg]
      _ = 1 := sum_dualPosDist hnorm hbal
  linarith

/-! ### Block-averaging linear operator `L` and Lemma 3.9 -/

/-- One-level block-averaging operator `L_{μ₀, μ₁}` mapping `F : {0,1}^{n * m} → ℝ` to
`{0,1}^n → ℝ` by sampling block `i` from `μ_{z_i}` independently. -/
@[expose] def blockAvgOp {n m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (F : BitString (n * m) → ℝ)
    (z : BitString n) : ℝ :=
  ∑ xs : Fin n → BitString m,
    (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) * F (joinBlock xs)

theorem blockAvgOp_apply {n m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (F : BitString (n * m) → ℝ)
    (z : BitString n) :
    blockAvgOp μ₀ μ₁ F z =
      ∑ xs : Fin n → BitString m,
        (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) * F (joinBlock xs) := rfl

/-- Two-level block-averaging operator `L` (Equation 6 / `defn:linear-operator-maj`) mapping
`F : {0,1}^{n * (t * m)} → ℝ` to `{0,1}^n → ℝ` by sampling `x_{i,j} ~ μ_{z_i}` independently. -/
@[expose] def ampBlockAvgOp {n t m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (F : BitString (n * (t * m)) → ℝ)
    (z : BitString n) : ℝ :=
  ∑ xs : Fin n → Fin t → BitString m,
    (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
      F (joinBlock fun i => joinBlock (xs i))

theorem ampBlockAvgOp_apply {n t m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (F : BitString (n * (t * m)) → ℝ)
    (z : BitString n) :
    ampBlockAvgOp μ₀ μ₁ F z =
      ∑ xs : Fin n → Fin t → BitString m,
        (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
          F (joinBlock fun i => joinBlock (xs i)) := rfl

theorem ampBlockAvgOp_add {n t m : ℕ} (μ₀ μ₁ : BitString m → ℝ)
    (F G : BitString (n * (t * m)) → ℝ) :
    ampBlockAvgOp μ₀ μ₁ (F + G) = ampBlockAvgOp μ₀ μ₁ F + ampBlockAvgOp μ₀ μ₁ G := by
  funext z
  simp only [ampBlockAvgOp, Pi.add_apply, mul_add, sum_add_distrib]

theorem ampBlockAvgOp_smul {n t m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (a : ℝ)
    (F : BitString (n * (t * m)) → ℝ) :
    ampBlockAvgOp μ₀ μ₁ (a • F) = a • ampBlockAvgOp μ₀ μ₁ F := by
  funext z
  simp only [ampBlockAvgOp, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun xs _ => by ring

theorem ampBlockAvgOp_sub {n t m : ℕ} (μ₀ μ₁ : BitString m → ℝ)
    (F G : BitString (n * (t * m)) → ℝ) :
    ampBlockAvgOp μ₀ μ₁ (F - G) = ampBlockAvgOp μ₀ μ₁ F - ampBlockAvgOp μ₀ μ₁ G := by
  funext z
  simp only [ampBlockAvgOp, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem ampBlockAvgOp_sum_weights {n t m : ℕ} {μ₀ μ₁ : BitString m → ℝ}
    (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1) (z : BitString n) :
    ∑ xs : Fin n → Fin t → BitString m,
      (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) = 1 := by
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : Fin t → BitString m) =>
    ∏ j : Fin t, if z i then μ₁ (x j) else μ₀ (x j))]
  refine prod_eq_one fun i _ => ?_
  rw [← Fintype.prod_sum (fun (_j : Fin t) (y : BitString m) =>
    if z i then μ₁ y else μ₀ y)]
  refine prod_eq_one fun _ _ => ?_
  cases z i <;> simp [h0, h1]

/-- `L` is an `L∞` contraction when `μ₀, μ₁` are probability distributions. -/
theorem abs_ampBlockAvgOp_sub_le {n t m : ℕ} {μ₀ μ₁ : BitString m → ℝ}
    (h0_nn : ∀ x, 0 ≤ μ₀ x) (h1_nn : ∀ x, 0 ≤ μ₁ x)
    (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1)
    {F G : BitString (n * (t * m)) → ℝ} {ε : ℝ}
    (hFG : ∀ x, |F x - G x| ≤ ε) (z : BitString n) :
    |ampBlockAvgOp μ₀ μ₁ F z - ampBlockAvgOp μ₀ μ₁ G z| ≤ ε := by
  have hrew : ampBlockAvgOp μ₀ μ₁ F z - ampBlockAvgOp μ₀ μ₁ G z =
      ampBlockAvgOp μ₀ μ₁ (F - G) z := by
    rw [ampBlockAvgOp_sub]; rfl
  rw [hrew, ampBlockAvgOp]
  calc |∑ xs : Fin n → Fin t → BitString m,
        (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
          (F (joinBlock fun i => joinBlock (xs i)) - G (joinBlock fun i => joinBlock (xs i)))|
      ≤ ∑ xs : Fin n → Fin t → BitString m,
        |(∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
          (F (joinBlock fun i => joinBlock (xs i)) - G (joinBlock fun i => joinBlock (xs i)))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ xs : Fin n → Fin t → BitString m,
        (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) * ε := by
        refine sum_le_sum fun xs _ => ?_
        have hw : 0 ≤ ∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j) :=
          prod_nonneg fun i _ => prod_nonneg fun j _ => by cases z i <;> simp [h0_nn, h1_nn]
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hFG _) hw
    _ = (∑ xs : Fin n → Fin t → BitString m,
        (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j))) * ε :=
        (sum_mul ..).symm
    _ = ε := by rw [ampBlockAvgOp_sum_weights h0 h1 z, one_mul]

/-- Lemma 3.9 (`lem:L-decreases-deg`): If `μ₁ - μ₀` is orthogonal to all polynomials of degree
`< d` (`d ≥ 1`), then `L` maps `lowDegree D` into `lowDegree (D / d)`. -/
theorem lemma_3_9_L_decreases_deg {n t m d D : ℕ} (hd : 1 ≤ d)
    {μ₀ μ₁ : BitString m → ℝ}
    (horth : ∀ q ∈ lowDegree ℝ (Fin m) (d - 1), ∑ x, μ₁ x * q x = ∑ x, μ₀ x * q x)
    {p : BitString (n * (t * m)) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (n * (t * m))) D) :
    ampBlockAvgOp μ₀ μ₁ p ∈ lowDegree ℝ (Fin n) (D / d) := by
  classical
  induction hp using Submodule.span_induction with
  | zero =>
    have : ampBlockAvgOp μ₀ μ₁ (0 : BitString (n * (t * m)) → ℝ) = 0 := by
      funext z; simp [ampBlockAvgOp]
    rw [this]
    exact Submodule.zero_mem _
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    rw [ampBlockAvgOp_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul a p _ ih =>
    rw [ampBlockAvgOp_smul]
    exact Submodule.smul_mem _ a ih
  | mem _ h =>
    obtain ⟨S, hS, rfl⟩ := h
    -- Partition `S` into its intersections `S_{i, j}` with each `(i, j)`-block.
    let sub (i : Fin n) (j : Fin t) : Finset (Fin m) :=
      univ.filter fun l : Fin m => finProdFinEquiv (i, finProdFinEquiv (j, l)) ∈ S
    have hcard_sum : ∑ i : Fin n, ∑ j : Fin t, #(sub i j) = #S := by
      let e : Fin n × Fin t × Fin m ≃ Fin (n * (t * m)) :=
        ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv).trans finProdFinEquiv
      have h1 : #S = #{p : Fin n × Fin t × Fin m | e p ∈ S} := by
        refine card_bij (fun k _ => e.symm k) (fun k hk => ?_)
          (fun _ _ _ _ h12 => e.symm.injective h12) (fun p hp => ?_)
        · simp only [mem_filter, mem_univ, true_and, e.apply_symm_apply]; exact hk
        · exact ⟨e p, (mem_filter.1 hp).2, e.symm_apply_apply p⟩
      rw [h1]
      simp only [card_filter, Fintype.sum_prod_type, sub, e]
      rfl
    have hmon_factor (xs : Fin n → Fin t → BitString m) :
        monomial ℝ S (joinBlock fun i => joinBlock (xs i)) =
          ∏ i : Fin n, ∏ j : Fin t, monomial ℝ (sub i j) (xs i j) := by
      unfold monomial
      let e : Fin n × Fin t × Fin m ≃ Fin (n * (t * m)) :=
        ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv).trans finProdFinEquiv
      have hprodS : ∏ k ∈ S, bitVal ℝ ((joinBlock fun i => joinBlock (xs i)) k) =
          ∏ p ∈ univ.filter (fun p : Fin n × Fin t × Fin m => e p ∈ S),
            bitVal ℝ (xs p.1 p.2.1 p.2.2) := by
        refine prod_bij (fun k _ => e.symm k) (fun k hk => ?_)
          (fun _ _ _ _ h12 => e.symm.injective h12) (fun p hp => ?_) (fun k _ => ?_)
        · simp only [mem_filter, mem_univ, true_and, e.apply_symm_apply]; exact hk
        · exact ⟨e p, (mem_filter.1 hp).2, e.symm_apply_apply p⟩
        · have hidx : (joinBlock fun i => joinBlock (xs i)) k =
              xs (e.symm k).1 (e.symm k).2.1 (e.symm k).2.2 := by
            rcases hp : e.symm k with ⟨i, j, l⟩
            have hk' : k = finProdFinEquiv (i, finProdFinEquiv (j, l)) := by
              calc k = e (e.symm k) := (e.apply_symm_apply k).symm
                _ = e (i, j, l) := by rw [hp]
                _ = finProdFinEquiv (i, finProdFinEquiv (j, l)) := rfl
            rw [hk']
            simp only [joinBlock_apply, finProdFinEquiv.symm_apply_apply]
          rw [hidx]
      rw [hprodS, prod_filter, Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun j _ => ?_
      rw [prod_filter]
      rfl
    -- Factor `ampBlockAvgOp` across `i : Fin n` and `j : Fin t`.
    have hL_factor (z : BitString n) :
        ampBlockAvgOp μ₀ μ₁ (monomial ℝ S) z =
          ∏ i : Fin n, ∏ j : Fin t,
            ∑ y : BitString m, (if z i then μ₁ y else μ₀ y) * monomial ℝ (sub i j) y := by
      unfold ampBlockAvgOp
      simp only [hmon_factor, ← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (i : Fin n) (x : Fin t → BitString m) =>
        ∏ j : Fin t, (if z i then μ₁ (x j) else μ₀ (x j)) * monomial ℝ (sub i j) (x j))]
      refine prod_congr rfl fun i _ => ?_
      rw [← Fintype.prod_sum (fun (j : Fin t) (y : BitString m) =>
        (if z i then μ₁ y else μ₀ y) * monomial ℝ (sub i j) y)]
    -- Active outer indices: those `i` having some `j` with `#(sub i j) ≥ d`.
    let active : Finset (Fin n) := univ.filter fun i : Fin n => ∃ j : Fin t, d ≤ #(sub i j)
    have hactive_card : #active ≤ D / d := by
      have hmul : #active * d ≤ D := by
        calc #active * d = ∑ _i ∈ active, d := by simp
          _ ≤ ∑ i ∈ active, ∑ j : Fin t, #(sub i j) := by
              refine sum_le_sum fun i hi => ?_
              obtain ⟨j, hj⟩ := (mem_filter.1 hi).2
              exact hj.trans (single_le_sum (f := fun j => #(sub i j))
                (fun _ _ => Nat.zero_le _) (mem_univ j))
          _ ≤ ∑ i : Fin n, ∑ j : Fin t, #(sub i j) :=
              sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = #S := hcard_sum
          _ ≤ D := hS
      exact (Nat.le_div_iff_mul_le (by omega)).2 hmul
    -- Each inactive factor is constant in `z`; each active factor has degree ≤ 1 in `z`.
    let factor (i : Fin n) (b : Bool) : ℝ :=
      ∏ j : Fin t, ∑ y : BitString m, (if b then μ₁ y else μ₀ y) * monomial ℝ (sub i j) y
    have hinactive (i : Fin n) (hi : i ∉ active) (b : Bool) : factor i b = factor i false := by
      have hall : ∀ j : Fin t, #(sub i j) ≤ d - 1 := by
        intro j
        have hnot : ¬∃ j' : Fin t, d ≤ #(sub i j') := by
          simpa [active] using hi
        push Not at hnot
        have := hnot j
        omega
      refine prod_congr rfl fun j _ => ?_
      cases b
      · rfl
      · simpa using horth (monomial ℝ (sub i j)) (monomial_mem_lowDegree (hall j))
    have hrew : ampBlockAvgOp μ₀ μ₁ (monomial ℝ S) =
        (∏ i ∈ univ \ active, factor i false) •
          ∏ i ∈ active, fun z : BitString n => factor i (z i) := by
      funext z
      rw [hL_factor z, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
      have hsplit := (prod_sdiff (subset_univ active) (f := fun i : Fin n => factor i (z i))).symm
      rw [hsplit]
      congr 1
      refine prod_congr rfl fun i hi => hinactive i (mem_sdiff.1 hi).2 (z i)
    rw [hrew]
    refine Submodule.smul_mem _ _ (lowDegree_mono hactive_card ?_)
    have hprod_mem : ∀ T : Finset (Fin n),
        (∏ i ∈ T, fun z : BitString n => factor i (z i)) ∈ lowDegree ℝ (Fin n) #T := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := Fin n) 0
      | insert i T hi ih =>
        rw [prod_insert hi, card_insert_of_notMem hi, Nat.add_comm]
        have hdeg1 : (fun z : BitString n => factor i (z i)) ∈ lowDegree ℝ (Fin n) 1 := by
          have hlin : (fun z : BitString n => factor i (z i)) =
              (fun _ => factor i false) +
                (factor i true - factor i false) • (fun z : BitString n => bitVal ℝ (z i)) := by
            funext z; cases hzi : z i <;> simp [hzi]
          rw [hlin]
          exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
            (Submodule.smul_mem _ _ (bitVal_mem_lowDegree i))
        exact mul_mem_lowDegree hdeg1 ih
    exact hprod_mem active

/-! ### Exact Bernoulli evaluation of `majority (2k + 1)` and Lemma 3.10 -/

/-- The Bernoulli acceptance probability of `majority (2k + 1)` is `bernsteinMaj k`. -/
private theorem sum_majority_odd_bernoulli (k : ℕ) (p : ℝ) :
    ∑ w : BitString (2 * k + 1),
      (∏ j : Fin (2 * k + 1), if w j then p else 1 - p) *
        bitVal ℝ (majority (2 * k + 1) w) = (bernsteinMaj k).eval p := by
  classical
  rw [eval_bernsteinMaj]
  have hgroup : ∑ w : BitString (2 * k + 1),
      (∏ j : Fin (2 * k + 1), if w j then p else 1 - p) *
        bitVal ℝ (majority (2 * k + 1) w) =
      ∑ r ∈ range (2 * k + 2),
        ∑ w ∈ univ.filter (fun w : BitString (2 * k + 1) => weight w = r),
          (∏ j : Fin (2 * k + 1), if w j then p else 1 - p) *
            bitVal ℝ (majority (2 * k + 1) w) := by
    rw [← sum_fiberwise_of_maps_to (g := weight) (t := range (2 * k + 2)) fun w _ =>
      mem_range.2 (Nat.lt_succ_of_le (weight_le_length w))]
  rw [hgroup]
  have hsplit : range (2 * k + 2) = range (k + 1) ∪ Icc (k + 1) (2 * k + 1) := by
    ext r; simp only [mem_range, mem_union, mem_Icc]; omega
  have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) (2 * k + 1)) := by
    rw [disjoint_left]; intro r h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
  rw [hsplit, sum_union hdisj]
  have hlow : ∑ r ∈ range (k + 1),
      ∑ w ∈ univ.filter (fun w : BitString (2 * k + 1) => weight w = r),
        (∏ j : Fin (2 * k + 1), if w j then p else 1 - p) *
          bitVal ℝ (majority (2 * k + 1) w) = 0 := by
    refine sum_eq_zero fun r hr => sum_eq_zero fun w hw => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hwt : weight w = r := (mem_filter.1 hw).2
    have hmaj : majority (2 * k + 1) w = false := by
      rw [← Bool.not_eq_true, majority_eq_true_iff]
      omega
    simp [hmaj]
  rw [hlow, zero_add]
  refine sum_congr rfl fun r hr => ?_
  have hr1 : k + 1 ≤ r := (mem_Icc.1 hr).1
  have hr2 : r ≤ 2 * k + 1 := (mem_Icc.1 hr).2
  have hconst : ∀ w ∈ univ.filter (fun w : BitString (2 * k + 1) => weight w = r),
      (∏ j : Fin (2 * k + 1), if w j then p else 1 - p) *
        bitVal ℝ (majority (2 * k + 1) w) = p ^ r * (1 - p) ^ (2 * k + 1 - r) := by
    intro w hw
    have hwt : weight w = r := (mem_filter.1 hw).2
    have hmaj : majority (2 * k + 1) w = true := majority_eq_true_iff.2 (by omega)
    rw [hmaj, bitVal_true, mul_one]
    have hprod_split : (∏ j : Fin (2 * k + 1), if w j then p else 1 - p) =
        (∏ _j ∈ univ.filter (fun j : Fin (2 * k + 1) => w j = true), p) *
        (∏ _j ∈ univ.filter (fun j : Fin (2 * k + 1) => ¬w j = true), (1 - p)) := by
      rw [← prod_filter_mul_prod_filter_not univ (fun j : Fin (2 * k + 1) => w j = true)]
      congr 1
      · exact prod_congr rfl fun j hj => by simp [(mem_filter.1 hj).2]
      · exact prod_congr rfl fun j hj => by simp [(mem_filter.1 hj).2]
    rw [hprod_split, prod_const, prod_const]
    have hc1 : #{j : Fin (2 * k + 1) | w j = true} = r := hwt
    have hc2 : #{j : Fin (2 * k + 1) | ¬w j = true} = 2 * k + 1 - r := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 1))))
        (fun j => w j = true)
      simp only [card_univ, Fintype.card_fin] at this
      omega
    rw [hc1, hc2]
  rw [sum_congr rfl hconst, sum_const, card_filter_weight_eq, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact expectation identity for `L(f ∘ Maj_{2k+1} ∘ g)`: it equals the multilinear extension
of `f` evaluated at `y_i = B_{2k+1}(E_{μ_{z_i}}[g])`. -/
private theorem ampBlockAvgOp_comp_maj_eq {n k m : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) {μ₀ μ₁ : BitString m → ℝ}
    (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1) (z : BitString n) :
    ampBlockAvgOp μ₀ μ₁
      (fun x => bitVal ℝ (boolComp f (boolComp (majority (2 * k + 1)) g) x)) z =
      MvPolynomial.eval
        (fun i => (bernsteinMaj k).eval
          (∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)))
        (multilinearExt fun w => bitVal ℝ (f w)) := by
  classical
  set t := 2 * k + 1
  set p : Fin n → ℝ := fun i => ∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)
  have h1mp (i : Fin n) : 1 - p i = ∑ x, (if z i then μ₁ x else μ₀ x) * (1 - bitVal ℝ (g x)) := by
    have hsum : ∑ x, (if z i then μ₁ x else μ₀ x) = 1 := by cases z i <;> simp [h0, h1]
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum, p]
  -- Evaluate the inner block probability for a single `i : Fin n`.
  have hblock (i : Fin n) (b : Bool) :
      ∑ ys : Fin t → BitString m,
        (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
          (if majority t (fun j => g (ys j)) = b then (1 : ℝ) else 0) =
        if b then (bernsteinMaj k).eval (p i) else 1 - (bernsteinMaj k).eval (p i) := by
    have hfiber : ∑ ys : Fin t → BitString m,
        (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
          (if majority t (fun j => g (ys j)) = b then (1 : ℝ) else 0) =
        ∑ w : BitString t,
          (∑ ys ∈ univ.filter (fun ys : Fin t → BitString m => (fun j => g (ys j)) = w),
            ∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
            (if majority t w = b then (1 : ℝ) else 0) := by
      rw [← sum_fiberwise_of_maps_to (g := fun (ys : Fin t → BitString m) j => g (ys j))
        (t := (univ : Finset (BitString t))) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun ys hys => by rw [(mem_filter.1 hys).2]
    have hw_weight (w : BitString t) :
        (∑ ys ∈ univ.filter (fun ys : Fin t → BitString m => (fun j => g (ys j)) = w),
          ∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) =
          ∏ j : Fin t, if w j then p i else 1 - p i := by
      have hset : (univ.filter fun ys : Fin t → BitString m => (fun j => g (ys j)) = w) =
          Fintype.piFinset (fun j : Fin t => univ.filter fun y : BitString m => g y = w j) := by
        ext ys; simp [Fintype.mem_piFinset, funext_iff]
      rw [hset, ← Finset.prod_univ_sum (f := fun (_ : Fin t) (y : BitString m) =>
        if z i then μ₁ y else μ₀ y)]
      refine prod_congr rfl fun j _ => ?_
      cases hwj : w j
      · simp only [Bool.false_eq_true, ↓reduceIte, h1mp i]
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        cases g y <;> simp
      · simp only [↓reduceIte, p]
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        cases g y <;> simp
    rw [hfiber]
    simp only [hw_weight]
    cases b
    · have htot : ∑ w : BitString t, ∏ j : Fin t, (if w j then p i else 1 - p i) = 1 :=
        sum_bernoulliWeight (fun _ => p i)
      have htrue := sum_majority_odd_bernoulli k (p i)
      have hcompl : ∑ w : BitString t,
          (∏ j : Fin t, if w j then p i else 1 - p i) *
            (if majority t w = false then (1 : ℝ) else 0) +
          ∑ w : BitString t,
            (∏ j : Fin t, if w j then p i else 1 - p i) * bitVal ℝ (majority t w) = 1 := by
        rw [← sum_add_distrib]
        calc ∑ w : BitString t,
              ((∏ j : Fin t, if w j then p i else 1 - p i) *
                (if majority t w = false then (1 : ℝ) else 0) +
              (∏ j : Fin t, if w j then p i else 1 - p i) * bitVal ℝ (majority t w))
            = ∑ w : BitString t, ∏ j : Fin t, if w j then p i else 1 - p i :=
              sum_congr rfl fun w _ => by cases majority t w <;> simp
          _ = 1 := htot
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      rw [← sum_majority_odd_bernoulli k (p i)]
      exact sum_congr rfl fun w _ => by
        cases majority t w <;> simp [t]
  -- Now group the outer sum over `u : BitString n` where `u i = majority t (g ∘ xs i)`.
  rw [eval_multilinearExt, ampBlockAvgOp]
  have houter : ∑ xs : Fin n → Fin t → BitString m,
      (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
        bitVal ℝ (boolComp f (boolComp (majority t) g) (joinBlock fun i => joinBlock (xs i))) =
      ∑ u : BitString n, bitVal ℝ (f u) *
        ∑ xs : Fin n → Fin t → BitString m,
          (∏ i : Fin n, (∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
            (if majority t (fun j => g (xs i j)) = u i then (1 : ℝ) else 0)) := by
    have hswap : ∀ xs : Fin n → Fin t → BitString m,
        (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
          bitVal ℝ (boolComp f (boolComp (majority t) g) (joinBlock fun i => joinBlock (xs i))) =
        ∑ u : BitString n, bitVal ℝ (f u) *
          (∏ i : Fin n, (∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
            (if majority t (fun j => g (xs i j)) = u i then (1 : ℝ) else 0)) := by
      intro xs
      set u₀ : BitString n := fun i => majority t (fun j => g (xs i j))
      rw [sum_eq_single u₀]
      · have hprod1 : ∏ i : Fin n, ((∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
            (if majority t (fun j => g (xs i j)) = u₀ i then (1 : ℝ) else 0)) =
            ∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j) :=
          prod_congr rfl fun i _ => by simp [u₀]
        rw [hprod1, mul_comm]
        congr 2
        simp [boolComp_apply, u₀]
      · intro u _ hu
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
        have hzero : (if majority t (fun j => g (xs i j)) = u i then (1 : ℝ) else 0) = 0 := by
          have hne : majority t (fun j => g (xs i j)) ≠ u i := fun h => hi h.symm
          simp [hne]
        rw [prod_eq_zero (mem_univ i) (by simp [hzero]), mul_zero]
      · simp
    simp_rw [hswap]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => by rw [mul_sum]
  rw [houter]
  refine sum_congr rfl fun u _ => congrArg (bitVal ℝ (f u) * ·) ?_
  rw [← Fintype.prod_sum (fun (i : Fin n) (ys : Fin t → BitString m) =>
    (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
      (if majority t (fun j => g (ys j)) = u i then (1 : ℝ) else 0))]
  exact prod_congr rfl fun i _ => hblock i (u i)

/-- Lemma 3.10 (L914): For `n ≥ 1`, `0 < ε < 1/2`, `0 < δ < 1/2`, and odd `t = 2k + 1` with
`(1/2) * (1 - (1 - 2ε)^2)^k ≤ δ / n`, if `p_h` is an `ε`-approximator for `f ∘ Maj_t ∘ g`,
then `L p_h` is a `(δ + ε)`-approximator for `f`. -/
theorem lemma_3_10_approx_f {n k m : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (g : BooleanFunction m)
    {ψ : BitString m → ℝ} {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hnorm : ∑ x, |ψ x| = 1) (hbal : ∑ x, ψ x = 0)
    (hcorr : (1 - ε) / 2 < ∑ x, ψ x * bitVal ℝ (g x))
    (hk : (1 / 2 : ℝ) * (1 - (1 - 2 * ε) ^ 2) ^ k ≤ δ / n)
    {p_h : BitString (n * ((2 * k + 1) * m)) → ℝ}
    (hp : ∀ x, |p_h x - bitVal ℝ (boolComp f (boolComp (majority (2 * k + 1)) g) x)| ≤ ε) :
    ∀ z : BitString n,
      |ampBlockAvgOp (dualNegDist ψ) (dualPosDist ψ) p_h z - bitVal ℝ (f z)| ≤ δ + ε := by
  intro z
  set μ₀ := dualNegDist ψ
  set μ₁ := dualPosDist ψ
  have h0_nn : ∀ x, 0 ≤ μ₀ x := dualNegDist_nonneg ψ
  have h1_nn : ∀ x, 0 ≤ μ₁ x := dualPosDist_nonneg ψ
  have h0_sum : ∑ x, μ₀ x = 1 := sum_dualNegDist hnorm hbal
  have h1_sum : ∑ x, μ₁ x = 1 := sum_dualPosDist hnorm hbal
  set h := boolComp f (boolComp (majority (2 * k + 1)) g)
  have h1 : |ampBlockAvgOp μ₀ μ₁ p_h z - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z| ≤ ε :=
    abs_ampBlockAvgOp_sub_le h0_nn h1_nn h0_sum h1_sum hp z
  have h2 : |bitVal ℝ (f z) - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z| ≤ δ := by
    rw [ampBlockAvgOp_comp_maj_eq f g h0_sum h1_sum z]
    refine multilinearExt_isRobustApproxOnUnitCube hn δ f z _ (fun i => ?_) (fun i => ?_)
    · set qi := ∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)
      have hqi0 : 0 ≤ qi := sum_nonneg fun x _ =>
        mul_nonneg (by cases z i <;> simp [h0_nn, h1_nn]) (by cases g x <;> norm_num)
      have hqi1 : qi ≤ 1 := by
        calc qi ≤ ∑ x, (if z i then μ₁ x else μ₀ x) := sum_le_sum fun x _ => by
              cases g x <;> cases z i <;> simp [h0_nn, h1_nn]
          _ = 1 := by cases z i <;> simp [h0_sum, h1_sum]
      refine ⟨eval_bernsteinMaj_nonneg k hqi0 hqi1, ?_⟩
      have hsym := eval_bernsteinMaj_one_sub k qi
      have hnn := eval_bernsteinMaj_nonneg k (sub_nonneg.2 hqi1) (by linarith)
      linarith
    · have havg1 : 1 - ε < ∑ x, μ₁ x * bitVal ℝ (g x) := lemma_3_7_avg_mu_1 hcorr
      have havg0 : ∑ x, μ₀ x * bitVal ℝ (g x) < ε := lemma_3_8_avg_mu_0 hnorm hbal hcorr
      cases hzi : z i
      · simp only [Bool.false_eq_true, ↓reduceIte, bitVal_false, sub_zero]
        set q0 := ∑ x, μ₀ x * bitVal ℝ (g x)
        have hq0_nn : 0 ≤ q0 := sum_nonneg fun x _ =>
          mul_nonneg (h0_nn x) (by cases g x <;> norm_num)
        have hq0_half : q0 ≤ 1 / 2 := by linarith
        rw [abs_of_nonneg (eval_bernsteinMaj_nonneg k hq0_nn (by linarith))]
        have hgap : 1 - 2 * ε ≤ 1 - 2 * q0 := by linarith
        have hbase : 1 - (1 - 2 * q0) ^ 2 ≤ 1 - (1 - 2 * ε) ^ 2 := by nlinarith
        have hbase0 : 0 ≤ 1 - (1 - 2 * q0) ^ 2 := by nlinarith
        calc (bernsteinMaj k).eval q0
            ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * q0) ^ 2) ^ k := eval_bernsteinMaj_le k hq0_nn hq0_half
          _ ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * ε) ^ 2) ^ k := by gcongr
          _ ≤ δ / n := hk
      · simp only [↓reduceIte, bitVal_true]
        set q1 := ∑ x, μ₁ x * bitVal ℝ (g x)
        have hq1_le1 : q1 ≤ 1 := by
          calc q1 ≤ ∑ x, μ₁ x := sum_le_sum fun x _ => by cases g x <;> simp [h1_nn]
            _ = 1 := h1_sum
        set r1 := 1 - q1
        have hr1_nn : 0 ≤ r1 := sub_nonneg.2 hq1_le1
        have hr1_lt : r1 < ε := by dsimp only [r1]; linarith
        have hr1_half : r1 ≤ 1 / 2 := by linarith
        have hsym : (bernsteinMaj k).eval q1 - 1 = -(bernsteinMaj k).eval r1 := by
          have := eval_bernsteinMaj_one_sub k r1
          simp only [r1, sub_sub_cancel] at this
          linarith
        rw [hsym, abs_neg, abs_of_nonneg (eval_bernsteinMaj_nonneg k hr1_nn (by linarith))]
        have hgap : 1 - 2 * ε ≤ 1 - 2 * r1 := by linarith
        have hbase : 1 - (1 - 2 * r1) ^ 2 ≤ 1 - (1 - 2 * ε) ^ 2 := by nlinarith
        have hbase0 : 0 ≤ 1 - (1 - 2 * r1) ^ 2 := by nlinarith
        calc (bernsteinMaj k).eval r1
            ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * r1) ^ 2) ^ k := eval_bernsteinMaj_le k hr1_nn hr1_half
          _ ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * ε) ^ 2) ^ k := by gcongr
          _ ≤ δ / n := hk
  calc |ampBlockAvgOp μ₀ μ₁ p_h z - bitVal ℝ (f z)|
      = |(ampBlockAvgOp μ₀ μ₁ p_h z - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z) +
          (ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z - bitVal ℝ (f z))| := by ring_nf
    _ ≤ |ampBlockAvgOp μ₀ μ₁ p_h z - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z| +
        |ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z - bitVal ℝ (f z)| := abs_add_le _ _
    _ ≤ ε + δ := by
        rw [abs_sub_comm (ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z) (bitVal ℝ (f z))]
        linarith
    _ = δ + ε := add_comm _ _

/-- Core exact form of Lemma 1.3 (Equation 11 / `eq:thm-maj`): for `n ≥ 1`, `0 < ε, δ < 1/2`
with `δ + ε < 1/2`, and odd `t = 2k + 1` with `(1/2) * (1 - (1 - 2ε)^2)^k ≤ δ / n`,
`adeg_{δ + ε}(f) * adeg_{(1 - ε)/2}(g) ≤ adeg_ε(f ∘ Maj_t ∘ g)`. -/
theorem approxDegree_mul_le_comp_maj_exact {n k m : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (g : BooleanFunction m)
    {ε δ : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1 / 2)
    (hk : (1 / 2 : ℝ) * (1 - (1 - 2 * (ε : ℝ)) ^ 2) ^ k ≤ (δ : ℝ) / n) :
    approxDegree (δ + ε) f * approxDegree ⟨(1 - (ε : ℝ)) / 2, by linarith⟩ g ≤
      approxDegree ε (boolComp f (boolComp (majority (2 * k + 1)) g)) := by
  set ε' : ℝ≥0 := ⟨(1 - (ε : ℝ)) / 2, by linarith⟩
  set d := approxDegree ε' g
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [hd0]
  obtain ⟨ψ, hnorm, hcorr, horth⟩ := (approxDegree_ge_iff_dual hdpos ε' g).1 le_rfl
  have hbal : ∑ x, ψ x = 0 := by
    simpa using horth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
  have hdiff_orth : ∀ q ∈ lowDegree ℝ (Fin m) (d - 1),
      ∑ x, dualPosDist ψ x * q x = ∑ x, dualNegDist ψ x * q x := by
    intro q hq
    have h0 : ∑ x, (dualPosDist ψ x - dualNegDist ψ x) * q x = 0 := by
      calc ∑ x, (dualPosDist ψ x - dualNegDist ψ x) * q x
          = ∑ x, (2 * ψ x) * q x := sum_congr rfl fun x _ => by rw [dualPosDist_sub_dualNegDist]
        _ = 2 * ∑ x, ψ x * q x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [horth q hq, mul_zero]
    simp only [sub_mul, sum_sub_distrib] at h0
    linarith
  set h := boolComp f (boolComp (majority (2 * k + 1)) g)
  obtain ⟨p_h, hp_mem, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := h)
  have hL_deg : ampBlockAvgOp (dualNegDist ψ) (dualPosDist ψ) p_h ∈
      lowDegree ℝ (Fin n) (approxDegree ε h / d) :=
    lemma_3_9_L_decreases_deg hdpos hdiff_orth hp_mem
  have hL_approx : ∀ z : BitString n,
      |ampBlockAvgOp (dualNegDist ψ) (dualPosDist ψ) p_h z - bitVal ℝ (f z)| ≤
        ((δ + ε : ℝ≥0) : ℝ) :=
    lemma_3_10_approx_f hn f g hε0 hε1 hnorm hbal hcorr hk hp_approx
  have hf_le : approxDegree (δ + ε) f ≤ approxDegree ε h / d :=
    approxDegree_le_of_mem_lowDegree hL_deg hL_approx
  exact (Nat.le_div_iff_mul_le hdpos).1 hf_le

/-- Odd-arity form of Lemma 1.3 (`lem: Maj as amplification function`): There exists a universal
constant `C > 0` such that for all `n ≥ 1`, all `f : {0,1}^n → {0,1}`, all
`g : {0,1}^m → {0,1}`, and every odd `t = 2k + 1` with `k ≥ 2 * Nat.clog 2 (n + 1) + 4`,
`adeg_{1/3}(f) * adeg_{1/3}(g) ≤ C * adeg_{1/3}(f ∘ Maj_t ∘ g)`. -/
theorem lemma_1_3_maj_amplification_odd :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m k : ℕ}, 1 ≤ n → 2 * Nat.clog 2 (n + 1) + 4 ≤ k →
      ∀ (f : BooleanFunction n) (g : BooleanFunction m),
        approxDegree (1 / 3) f * approxDegree (1 / 3) g ≤
          C * approxDegree (1 / 3) (boolComp f (boolComp (majority (2 * k + 1)) g)) := by
  -- Use `ε = 1/6`, `δ = 1/6`, so `δ + ε = 1/3` and `(1 - ε) / 2 = 5/12 < 1/2`.
  obtain ⟨c₁, c₂, hc₁, hc₂, hred_g⟩ :=
    lemma_2_4_error_reduction (ε := (5 / 12 : ℝ≥0)) (by norm_num) (by norm_num)
  obtain ⟨c₃, c₄, hc₃, hc₄, hred_h⟩ :=
    lemma_2_4_error_reduction (ε := (1 / 6 : ℝ≥0)) (by norm_num) (by norm_num)
  refine ⟨c₂ * c₃, by positivity, fun {n m k} hn hk f g => ?_⟩
  have h16_add : (1 / 6 : ℝ≥0) + (1 / 6 : ℝ≥0) = (1 / 3 : ℝ≥0) := by
    ext; norm_num
  have h512 : (⟨(1 - ((1 / 6 : ℝ≥0) : ℝ)) / 2, by norm_num⟩ : ℝ≥0) = (5 / 12 : ℝ≥0) := by
    ext; norm_num
  have hk_bound : (1 / 2 : ℝ) * (1 - (1 - 2 * ((1 / 6 : ℝ≥0) : ℝ)) ^ 2) ^ k ≤
      ((1 / 6 : ℝ≥0) : ℝ) / n := by
    have hbase : 1 - (1 - 2 * ((1 / 6 : ℝ≥0) : ℝ)) ^ 2 = 5 / 9 := by norm_num
    rw [hbase]
    have hsq : (5 / 9 : ℝ) ^ 2 ≤ 2⁻¹ := by norm_num
    have hclog : (n + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    have hpow : (5 / 9 : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ (Nat.clog 2 (n + 1) + 2) := by
      calc (5 / 9 : ℝ) ^ k
          ≤ (5 / 9 : ℝ) ^ (2 * (Nat.clog 2 (n + 1) + 2)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = ((5 / 9 : ℝ) ^ 2) ^ (Nat.clog 2 (n + 1) + 2) := by rw [pow_mul]
        _ ≤ (2⁻¹ : ℝ) ^ (Nat.clog 2 (n + 1) + 2) := pow_le_pow_left₀ (by positivity) hsq _
    have hinv : (2⁻¹ : ℝ) ^ (Nat.clog 2 (n + 1) + 2) ≤ 1 / (4 * (n : ℝ)) := by
      rw [pow_add, inv_pow, inv_pow]
      have h22 : ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 := by norm_num
      rw [h22]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ ≤ (n : ℝ)⁻¹ :=
        inv_anti₀ hn_pos (by linarith)
      calc ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (1 / 4)
          ≤ (n : ℝ)⁻¹ * (1 / 4) := by gcongr
        _ = 1 / (4 * (n : ℝ)) := by field_simp
    have : (1 / 2 : ℝ) * (1 / (4 * (n : ℝ))) ≤ ((1 / 6 : ℝ≥0) : ℝ) / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [show (1 / 2 : ℝ) * (1 / (4 * (n : ℝ))) = (1 / 8 : ℝ) / (n : ℝ) by
        field_simp [hn_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith [hpow, hinv]
  have hexact := approxDegree_mul_le_comp_maj_exact hn f g (ε := 1 / 6) (δ := 1 / 6)
    (by norm_num) (by norm_num) hk_bound
  rw [h16_add, h512] at hexact
  have hg_red := (hred_g g).2
  have hh_red := (hred_h (boolComp f (boolComp (majority (2 * k + 1)) g))).1
  calc approxDegree (1 / 3) f * approxDegree (1 / 3) g
      ≤ approxDegree (1 / 3) f * (c₂ * approxDegree (5 / 12) g) :=
        Nat.mul_le_mul_left _ hg_red
    _ = c₂ * (approxDegree (1 / 3) f * approxDegree (5 / 12) g) := by ring
    _ ≤ c₂ * approxDegree (1 / 6) (boolComp f (boolComp (majority (2 * k + 1)) g)) :=
        Nat.mul_le_mul_left _ hexact
    _ ≤ c₂ * (c₃ * approxDegree (1 / 3) (boolComp f (boolComp (majority (2 * k + 1)) g))) :=
        Nat.mul_le_mul_left _ hh_red
    _ = c₂ * c₃ * approxDegree (1 / 3) (boolComp f (boolComp (majority (2 * k + 1)) g)) := by ring

/-- `Maj_{2k+1}` is a projection of `Maj_{2k+2}` by fixing the extra bit to `false`. -/
theorem isProjection_majority_odd_succ (k : ℕ) :
    IsProjection (majority (2 * k + 1)) (majority (2 * k + 2)) := by
  refine ⟨fun j => if h : j.1 < 2 * k + 1 then Sum.inr ⟨j.1, h⟩ else Sum.inl false, fun x => ?_⟩
  set y : BitString (2 * k + 2) :=
    fun j => Sum.elim id x (if h : j.1 < 2 * k + 1 then Sum.inr ⟨j.1, h⟩ else Sum.inl false)
  have hw : weight y = weight x := by
    rw [weight_eq_sum_toNat, Fin.sum_univ_castSucc, weight_eq_sum_toNat]
    have hlast : (y (Fin.last (2 * k + 1))).toNat = 0 := by
      simp [y]
    have hinit : ∀ i : Fin (2 * k + 1), y i.castSucc = x i := fun i => by
      dsimp only [y]
      split_ifs with h
      · rfl
      · exact absurd i.isLt h
    simp [hlast, hinit]
  simp only [majority, threshold_apply, hw]
  congr 2
  omega

/-- Lemma 1.3 (`lem: Maj as amplification function`): There exists a universal constant `C > 0`
such that for all `n ≥ 1`, all `f : {0,1}^n → {0,1}`, all `g : {0,1}^m → {0,1}`, and every
`t ≥ 4 * Nat.clog 2 (n + 1) + 9` (whether odd or even),
`adeg_{1/3}(f) * adeg_{1/3}(g) ≤ C * adeg_{1/3}(f ∘ Maj_t ∘ g)`. -/
theorem lemma_1_3_maj_amplification :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m t : ℕ}, 1 ≤ n → 4 * Nat.clog 2 (n + 1) + 9 ≤ t →
      ∀ (f : BooleanFunction n) (g : BooleanFunction m),
        approxDegree (1 / 3) f * approxDegree (1 / 3) g ≤
          C * approxDegree (1 / 3) (boolComp f (boolComp (majority t) g)) := by
  obtain ⟨C, hC, hodd⟩ := lemma_1_3_maj_amplification_odd
  refine ⟨C, hC, fun {n m t} hn ht f g => ?_⟩
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : 2 * Nat.clog 2 (n + 1) + 4 ≤ k' := by omega
    by_cases hx0 : ∃ x₀ : BitString m, g x₀ = false
    · by_cases hx1 : ∃ x₁ : BitString m, g x₁ = true
      · have hproj_maj : IsProjection (majority (2 * k' + 1)) (majority (2 * (k' + 1))) := by
          have heq : ∀ a b : ℕ, a = b → IsProjection (majority a) (majority b) :=
            fun _ _ h => h ▸ IsProjection.refl _
          exact (isProjection_majority_odd_succ k').trans (heq _ _ (by ring))
        have hproj : IsProjection
            (boolComp f (boolComp (majority (2 * k' + 1)) g))
            (boolComp f (boolComp (majority (2 * (k' + 1))) g)) :=
          IsProjection.boolComp_right f (IsProjection.boolComp_left g hproj_maj hx0 hx1)
        exact (hodd hn hk' f g).trans (Nat.mul_le_mul_left _ (hproj.approxDegree_le (1 / 3)))
      · have hg1 : ∀ x : BitString m, g x = false := fun x => by
          cases hgx : g x <;> [rfl; exact absurd ⟨x, hgx⟩ hx1]
        have hadeg0 : approxDegree (1 / 3) g = 0 := Nat.le_zero.1 <|
          approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (bitVal ℝ false)) fun x => by
            simp [hg1 x]
        rw [hadeg0, mul_zero]
        exact Nat.zero_le _
    · have hg0 : ∀ x : BitString m, g x = true := fun x => by
        cases hgx : g x <;> [exact absurd ⟨x, hgx⟩ hx0; rfl]
      have hadeg0 : approxDegree (1 / 3) g = 0 := Nat.le_zero.1 <|
        approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (bitVal ℝ true)) fun x => by
          simp [hg0 x]
      rw [hadeg0, mul_zero]
      exact Nat.zero_le _
  · exact hodd hn (by omega) f g

end Papers.arxiv_2407_08385
