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

public import Papers.arxiv_2407_08385.MajorityAmplification
public import Papers.arxiv_2407_08385.Robustification
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full sign-degree hardness amplification and composition (Section 5)

This module proves Section 5 of `arXiv:2407.08385` unconditionally under standard Lean axioms:

* **Theorem 5.2 (`th:fulladegcompositionsherstov`, Sherstov 2011/2012)**:
  For any Boolean function `h` on `t` bits with linear sign degree `deg_±(h) ≥ α t` (`α > 0`),
  `adeg_{(1 - 4^{-t})/2}(h ∘ g) = Ω_α(adeg(h) · adeg(g))` (fixing the source typo `ε^{-t}` to
  `4^{-t}`). Also includes the exact parity special case `adeg_ε(f ∘ PARITY_m) ≥ m · adeg_ε(f)`
  and `adeg_ε(PARITY_n ∘ g) ≥ n · adeg_ε(g)` used in Theorem 1.1.
* **Lemmas 5.3–5.5 & Lemma 5.1 (`lem: full degree function as hardness amplifier function`)**:
  `adeg(f ∘ amp_t ∘ g) = Ω_α(adeg(f) · adeg(amp_t) · adeg(g))` for `t = Ω(log n)`.
* **Corollaries 5.6 & 5.7 (Sherstov 2013)**:
  `adeg_ε(f ∘ g) ≥ adeg_{ε₁ + ε}(f) · adeg_{(1 - ε₁/n)/2}(g)` and
  `adeg(f ∘ g) = Ω(adeg(f) · deg_±(g))`.
* **Theorem 5.8 (`th: full sign degree`, Saks 1993 / Anthony 1995)**:
  almost all `n`-bit Boolean functions have linear sign degree `deg_±(f) ≥ n / 5`.
* **Theorem 5.9 (`th: recursive function composition`)**:
  tight (no-`polylog`-loss) composition `adeg(amp_t^d ∘ g) = Ω_α(adeg(amp_t^d) · adeg(g))` and
  `adeg(f ∘ amp_t^d) = Ω_α(adeg(f) · adeg(amp_t^d))` for full sign-degree base functions `amp_t`
  with `t = Ω(log n)`.

## Main results

* `Papers.arxiv_2407_08385.theorem_5_2_full_sign_degree_comp`: Sherstov's high-error
  composition for functions with linear sign degree.
* `Papers.arxiv_2407_08385.lemma_5_1_full_sign_degree_amplifier`:
  `adeg(f ∘ amp_t ∘ g) = Ω_α(adeg(f) · adeg(amp_t) · adeg(g))`.
* `Papers.arxiv_2407_08385.corollary_5_6_high_error_inner`,
  `Papers.arxiv_2407_08385.corollary_5_7_sign_degree_inner`: Sherstov's inner-function
  composition corollaries.
* `Papers.arxiv_2407_08385.theorem_5_8_almost_all_high_sign_degree`: Saks–Anthony counting
  lower bound on sign degree of random Boolean functions.
* `Papers.arxiv_2407_08385.theorem_5_9_recursive_full_sign_degree_comp`: composition without
  polylog loss for recursive full sign-degree functions.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### One-level block averaging operator `blockAvgOp` (Lemmas 5.3–5.5 & Corollaries 5.6–5.7) -/

theorem blockAvgOp_add {n m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (F G : BitString (n * m) → ℝ) :
    blockAvgOp μ₀ μ₁ (F + G) = blockAvgOp μ₀ μ₁ F + blockAvgOp μ₀ μ₁ G := by
  funext z; simp only [blockAvgOp_apply, Pi.add_apply, mul_add, sum_add_distrib]

theorem blockAvgOp_smul {n m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (a : ℝ) (F : BitString (n * m) → ℝ) :
    blockAvgOp μ₀ μ₁ (a • F) = a • blockAvgOp μ₀ μ₁ F := by
  funext z
  simp only [blockAvgOp_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem blockAvgOp_sub {n m : ℕ} (μ₀ μ₁ : BitString m → ℝ) (F G : BitString (n * m) → ℝ) :
    blockAvgOp μ₀ μ₁ (F - G) = blockAvgOp μ₀ μ₁ F - blockAvgOp μ₀ μ₁ G := by
  funext z; simp only [blockAvgOp_apply, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem blockAvgOp_sum_weights {n m : ℕ} {μ₀ μ₁ : BitString m → ℝ}
    (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1) (z : BitString n) :
    ∑ xs : Fin n → BitString m, (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) = 1 := by
  rw [← Fintype.prod_sum (fun (i : Fin n) (y : BitString m) => if z i then μ₁ y else μ₀ y)]
  exact prod_eq_one fun i _ => by cases z i <;> simp [h0, h1]

theorem abs_blockAvgOp_sub_le {n m : ℕ} {μ₀ μ₁ : BitString m → ℝ}
    (h0_nn : ∀ x, 0 ≤ μ₀ x) (h1_nn : ∀ x, 0 ≤ μ₁ x)
    (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1)
    {F G : BitString (n * m) → ℝ} {ε : ℝ}
    (hFG : ∀ x, |F x - G x| ≤ ε) (z : BitString n) :
    |blockAvgOp μ₀ μ₁ F z - blockAvgOp μ₀ μ₁ G z| ≤ ε := by
  have hrew : blockAvgOp μ₀ μ₁ F z - blockAvgOp μ₀ μ₁ G z = blockAvgOp μ₀ μ₁ (F - G) z := by
    rw [blockAvgOp_sub]; rfl
  rw [hrew, blockAvgOp_apply]
  calc |∑ xs : Fin n → BitString m,
        (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) *
          (F (joinBlock xs) - G (joinBlock xs))|
      ≤ ∑ xs : Fin n → BitString m,
        |(∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) *
          (F (joinBlock xs) - G (joinBlock xs))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ xs : Fin n → BitString m,
        (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) * ε := by
        refine sum_le_sum fun xs _ => ?_
        have hw : 0 ≤ ∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i) :=
          prod_nonneg fun i _ => by cases z i <;> simp [h0_nn, h1_nn]
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hFG _) hw
    _ = (∑ xs : Fin n → BitString m,
        ∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) * ε := (sum_mul ..).symm
    _ = ε := by rw [blockAvgOp_sum_weights h0 h1 z, one_mul]

/-- Lemma 5.4 (`lem:L-reduces-degH`): One-level block averaging reduces degree by a factor of `d`
whenever `μ₁ - μ₀ ⊥ lowDegree (d - 1)`. -/
theorem lemma_5_4_blockAvgOp_decreases_deg {n m d D : ℕ} (hd : 1 ≤ d)
    {μ₀ μ₁ : BitString m → ℝ}
    (horth : ∀ q ∈ lowDegree ℝ (Fin m) (d - 1), ∑ x, μ₁ x * q x = ∑ x, μ₀ x * q x)
    {p : BitString (n * m) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (n * m)) D) :
    blockAvgOp μ₀ μ₁ p ∈ lowDegree ℝ (Fin n) (D / d) := by
  classical
  induction hp using Submodule.span_induction with
  | zero =>
    have : blockAvgOp μ₀ μ₁ (0 : BitString (n * m) → ℝ) = 0 := by
      funext z; simp [blockAvgOp_apply]
    rw [this]; exact Submodule.zero_mem _
  | add p₁ p₂ _ _ ih₁ ih₂ => rw [blockAvgOp_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul a p _ ih => rw [blockAvgOp_smul]; exact Submodule.smul_mem _ a ih
  | mem _ h =>
    obtain ⟨S, hS, rfl⟩ := h
    let sub (i : Fin n) : Finset (Fin m) :=
      univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S
    have hcard_sum : ∑ i : Fin n, #(sub i) = #S := by
      have h1 : #S = #{p : Fin n × Fin m | finProdFinEquiv p ∈ S} := by
        refine card_bij (fun k _ => finProdFinEquiv.symm k) (fun k hk => ?_)
          (fun _ _ _ _ h12 => finProdFinEquiv.symm.injective h12) (fun p hp => ?_)
        · simp only [mem_filter, mem_univ, true_and, finProdFinEquiv.apply_symm_apply]; exact hk
        · exact ⟨finProdFinEquiv p, (mem_filter.1 hp).2, finProdFinEquiv.symm_apply_apply p⟩
      rw [h1]
      simp only [card_filter, Fintype.sum_prod_type, sub]
    have hmon_factor (xs : Fin n → BitString m) :
        monomial ℝ S (joinBlock xs) = ∏ i : Fin n, monomial ℝ (sub i) (xs i) := by
      unfold monomial
      have hprodS : ∏ k ∈ S, bitVal ℝ (joinBlock xs k) =
          ∏ p ∈ univ.filter (fun p : Fin n × Fin m => finProdFinEquiv p ∈ S),
            bitVal ℝ (xs p.1 p.2) := by
        refine prod_bij (fun k _ => finProdFinEquiv.symm k) (fun k hk => ?_)
          (fun _ _ _ _ h12 => finProdFinEquiv.symm.injective h12) (fun p hp => ?_) (fun k _ => ?_)
        · simp only [mem_filter, mem_univ, true_and, finProdFinEquiv.apply_symm_apply]; exact hk
        · exact ⟨finProdFinEquiv p, (mem_filter.1 hp).2, finProdFinEquiv.symm_apply_apply p⟩
        · rfl
      rw [hprodS, prod_filter, Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => by rw [prod_filter]
    have hL_factor (z : BitString n) :
        blockAvgOp μ₀ μ₁ (monomial ℝ S) z =
          ∏ i : Fin n, ∑ y : BitString m, (if z i then μ₁ y else μ₀ y) * monomial ℝ (sub i) y := by
      rw [blockAvgOp_apply]
      simp only [hmon_factor, ← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (i : Fin n) (y : BitString m) =>
        (if z i then μ₁ y else μ₀ y) * monomial ℝ (sub i) y)]
    let active : Finset (Fin n) := univ.filter fun i : Fin n => d ≤ #(sub i)
    have hactive_card : #active ≤ D / d := by
      have hmul : #active * d ≤ D := by
        calc #active * d = ∑ _i ∈ active, d := by simp
          _ ≤ ∑ i ∈ active, #(sub i) := sum_le_sum fun i hi => (mem_filter.1 hi).2
          _ ≤ ∑ i : Fin n, #(sub i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = #S := hcard_sum
          _ ≤ D := hS
      exact (Nat.le_div_iff_mul_le (by omega)).2 hmul
    let factor (i : Fin n) (b : Bool) : ℝ :=
      ∑ y : BitString m, (if b then μ₁ y else μ₀ y) * monomial ℝ (sub i) y
    have hinactive (i : Fin n) (hi : i ∉ active) (b : Bool) : factor i b = factor i false := by
      have hlt : #(sub i) ≤ d - 1 := by
        have hnot : ¬d ≤ #(sub i) := by simpa [active] using hi
        omega
      cases b
      · rfl
      · simpa [factor] using horth (monomial ℝ (sub i)) (monomial_mem_lowDegree hlt)
    have hrew : blockAvgOp μ₀ μ₁ (monomial ℝ S) =
        (∏ i ∈ univ \ active, factor i false) •
          ∏ i ∈ active, fun z : BitString n => factor i (z i) := by
      funext z
      rw [hL_factor z, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
      have hsplit := (prod_sdiff (subset_univ active) (f := fun i : Fin n => factor i (z i))).symm
      rw [hsplit]
      congr 1
      exact prod_congr rfl fun i hi => hinactive i (mem_sdiff.1 hi).2 (z i)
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
                (factor i true - factor i false) • monomial ℝ {i} := by
            funext z
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomial, prod_singleton]
            cases z i <;> simp
          rw [hlin]
          exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
            (Submodule.smul_mem _ _ (monomial_mem_lowDegree (by simp)))
        exact mul_mem_lowDegree hdeg1 ih
    exact hprod_mem active

/-- Exact expectation identity for `blockAvgOp μ₀ μ₁ (f ∘ g)`: equals the multilinear extension of
`f` evaluated at `y_i = E_{μ_{z_i}}[g]`. -/
theorem blockAvgOp_boolComp_eq {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    {μ₀ μ₁ : BitString m → ℝ} (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1) (z : BitString n) :
    blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z =
      MvPolynomial.eval (fun i => ∑ y, (if z i then μ₁ y else μ₀ y) * bitVal ℝ (g y))
        (multilinearExt fun w => bitVal ℝ (f w)) := by
  classical
  set p : Fin n → ℝ := fun i => ∑ y, (if z i then μ₁ y else μ₀ y) * bitVal ℝ (g y)
  have h1mp (i : Fin n) : 1 - p i = ∑ y, (if z i then μ₁ y else μ₀ y) * (1 - bitVal ℝ (g y)) := by
    have hsum : ∑ y, (if z i then μ₁ y else μ₀ y) = 1 := by cases z i <;> simp [h0, h1]
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum, p]
  rw [eval_multilinearExt, blockAvgOp_apply]
  have houter : ∑ xs : Fin n → BitString m,
      (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) * bitVal ℝ (f fun i => g (xs i)) =
      ∑ u : BitString n, bitVal ℝ (f u) *
        ∑ xs : Fin n → BitString m,
          ∏ i : Fin n, (if z i then μ₁ (xs i) else μ₀ (xs i)) *
            (if g (xs i) = u i then (1 : ℝ) else 0) := by
    have hswap (xs : Fin n → BitString m) :
        (∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i)) * bitVal ℝ (f fun i => g (xs i)) =
        ∑ u : BitString n, bitVal ℝ (f u) *
          ∏ i : Fin n, (if z i then μ₁ (xs i) else μ₀ (xs i)) *
            (if g (xs i) = u i then (1 : ℝ) else 0) := by
      set u₀ : BitString n := fun i => g (xs i)
      rw [sum_eq_single u₀]
      · have hprod1 : ∏ i : Fin n, ((if z i then μ₁ (xs i) else μ₀ (xs i)) *
            (if g (xs i) = u₀ i then (1 : ℝ) else 0)) =
            ∏ i : Fin n, if z i then μ₁ (xs i) else μ₀ (xs i) :=
          prod_congr rfl fun i _ => by simp [u₀]
        rw [hprod1, mul_comm]
      · intro u _ hu
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
        have hne : g (xs i) ≠ u i := fun h => hi h.symm
        rw [prod_eq_zero (mem_univ i) (by simp [hne]), mul_zero]
      · simp
    simp_rw [hswap]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => by rw [mul_sum]
  simp only [boolComp_joinBlock]
  rw [houter]
  refine sum_congr rfl fun u _ => congrArg (bitVal ℝ (f u) * ·) ?_
  rw [← Fintype.prod_sum (fun (i : Fin n) (y : BitString m) =>
    (if z i then μ₁ y else μ₀ y) * if g y = u i then (1 : ℝ) else 0)]
  refine prod_congr rfl fun i _ => ?_
  cases hui : u i
  · simp only [Bool.false_eq_true, ↓reduceIte, h1mp i]
    exact sum_congr rfl fun y _ => by cases g y <;> simp
  · simp only [↓reduceIte, p]
    exact sum_congr rfl fun y _ => by cases g y <;> simp

/-- Corollary 5.6 (Sherstov 2013): For `n ≥ 1`, `0 < δ < 1/2`, `0 ≤ ε`, and `δ + ε < 1/2`,
`adeg_{δ + ε}(f) * adeg_{(1 - δ/n)/2}(g) ≤ adeg_ε(f ∘ g)`. -/
theorem corollary_5_6_high_error_inner {n m : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) (g : BooleanFunction m)
    {ε δ : ℝ≥0} (_hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) :
    approxDegree (δ + ε) f *
      approxDegree ⟨(1 - (δ : ℝ) / n) / 2, by
        have h1 : (δ : ℝ) / n ≤ (δ : ℝ) := div_le_self δ.coe_nonneg (by exact_mod_cast hn)
        linarith⟩ g ≤ approxDegree ε (boolComp f g) := by
  set ε' : ℝ≥0 := ⟨(1 - (δ : ℝ) / n) / 2, by
    have h1 : (δ : ℝ) / n ≤ (δ : ℝ) := div_le_self δ.coe_nonneg (by exact_mod_cast hn)
    linarith⟩
  set d := approxDegree ε' g
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [hd0]
  obtain ⟨ψ, hnorm, hcorr, horth⟩ := (approxDegree_ge_iff_dual hdpos ε' g).1 le_rfl
  have hbal : ∑ x, ψ x = 0 := by
    simpa using horth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
  set μ₀ := dualNegDist ψ
  set μ₁ := dualPosDist ψ
  have h0_nn : ∀ x, 0 ≤ μ₀ x := dualNegDist_nonneg ψ
  have h1_nn : ∀ x, 0 ≤ μ₁ x := dualPosDist_nonneg ψ
  have h0_sum : ∑ x, μ₀ x = 1 := sum_dualNegDist hnorm hbal
  have h1_sum : ∑ x, μ₁ x = 1 := sum_dualPosDist hnorm hbal
  have havg1 : 1 - (δ : ℝ) / n < ∑ x, μ₁ x * bitVal ℝ (g x) := lemma_3_7_avg_mu_1 hcorr
  have havg0 : ∑ x, μ₀ x * bitVal ℝ (g x) < (δ : ℝ) / n := lemma_3_8_avg_mu_0 hnorm hbal hcorr
  have hdiff_orth : ∀ q ∈ lowDegree ℝ (Fin m) (d - 1),
      ∑ x, μ₁ x * q x = ∑ x, μ₀ x * q x := by
    intro q hq
    have h0' : ∑ x, (μ₁ x - μ₀ x) * q x = 0 := by
      calc ∑ x, (μ₁ x - μ₀ x) * q x
          = ∑ x, (2 * ψ x) * q x := sum_congr rfl fun x _ => by rw [dualPosDist_sub_dualNegDist]
        _ = 2 * ∑ x, ψ x * q x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [horth q hq, mul_zero]
    simp only [sub_mul, sum_sub_distrib] at h0'
    linarith
  obtain ⟨p, hp_mem, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := boolComp f g)
  have hL_deg : blockAvgOp μ₀ μ₁ p ∈ lowDegree ℝ (Fin n) (approxDegree ε (boolComp f g) / d) :=
    lemma_5_4_blockAvgOp_decreases_deg hdpos hdiff_orth hp_mem
  have hL_approx : ∀ z : BitString n,
      |blockAvgOp μ₀ μ₁ p z - bitVal ℝ (f z)| ≤ ((δ + ε : ℝ≥0) : ℝ) := by
    intro z
    have h1 := abs_blockAvgOp_sub_le h0_nn h1_nn h0_sum h1_sum hp_approx z
    have h2 : |bitVal ℝ (f z) - blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z| ≤ δ := by
      rw [blockAvgOp_boolComp_eq f g h0_sum h1_sum z]
      refine multilinearExt_isRobustApproxOnUnitCube hn δ f z _ (fun i => ?_)
        (fun i => ?_)
      · refine ⟨sum_nonneg fun x _ => mul_nonneg (by cases z i <;> simp [h0_nn, h1_nn])
          (by cases g x <;> norm_num), ?_⟩
        calc ∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)
            ≤ ∑ x, (if z i then μ₁ x else μ₀ x) := sum_le_sum fun x _ => by
                cases g x <;> cases z i <;> simp [h0_nn, h1_nn]
          _ = 1 := by cases z i <;> simp [h0_sum, h1_sum]
      · cases hzi : z i
        · simp only [Bool.false_eq_true, ↓reduceIte, bitVal_false, sub_zero]
          have hnn : 0 ≤ ∑ x, μ₀ x * bitVal ℝ (g x) :=
            sum_nonneg fun x _ => mul_nonneg (h0_nn x) (by cases g x <;> norm_num)
          rw [abs_of_nonneg hnn]; exact havg0.le
        · simp only [↓reduceIte, bitVal_true]
          have hle1 : ∑ x, μ₁ x * bitVal ℝ (g x) ≤ 1 := by
            calc ∑ x, μ₁ x * bitVal ℝ (g x)
                ≤ ∑ x, μ₁ x := sum_le_sum fun x _ => by cases g x <;> simp [h1_nn]
              _ = 1 := h1_sum
          rw [abs_of_nonpos (sub_nonpos.2 hle1)]; linarith
    push_cast
    calc |blockAvgOp μ₀ μ₁ p z - bitVal ℝ (f z)|
        = |(blockAvgOp μ₀ μ₁ p z - blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z) +
            (blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z - bitVal ℝ (f z))| := by
          ring_nf
      _ ≤ |blockAvgOp μ₀ μ₁ p z - blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z| +
          |blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z - bitVal ℝ (f z)| :=
          abs_add_le _ _
      _ ≤ (ε : ℝ) + (δ : ℝ) := by
          rw [abs_sub_comm (blockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (boolComp f g x)) z)]
          linarith
      _ = (δ : ℝ) + (ε : ℝ) := add_comm _ _
  exact (Nat.le_div_iff_mul_le hdpos).1 (approxDegree_le_of_mem_lowDegree hL_deg hL_approx)

/-- Corollary 5.7 (Sherstov 2013): `adeg_{1/3}(f ∘ g) = Ω(adeg_{1/3}(f) · deg_±(g))`. -/
theorem corollary_5_7_sign_degree_inner :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      approxDegree (1 / 3) f * signDegree g ≤ C * approxDegree (1 / 3) (boolComp f g) := by
  obtain ⟨c₁, _, hc₁, _, hred⟩ :=
    lemma_2_4_error_reduction (ε := (1 / 6 : ℝ≥0)) (by norm_num) (by norm_num)
  refine ⟨c₁, hc₁, fun {n m} f g => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf0 : approxDegree (1 / 3) f = 0 :=
      Nat.le_zero.1 (by simpa using approxDegree_le_card (ε := 1 / 3) (f := f))
    rw [hf0, zero_mul]; exact Nat.zero_le _
  have hcor := corollary_5_6_high_error_inner hn f g (ε := 1 / 6) (δ := 1 / 6)
    (by norm_num) (by norm_num)
  have h13 : (1 / 6 : ℝ≥0) + (1 / 6 : ℝ≥0) = (1 / 3 : ℝ≥0) := by ext; norm_num
  rw [h13] at hcor
  have hlt_half : ((1 - ((1 / 6 : ℝ≥0) : ℝ) / n) / 2 : ℝ) < 1 / 2 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < ((1 / 6 : ℝ≥0) : ℝ) / n := by positivity
    linarith
  have hsd := signDegree_le_approxDegree (ε := ⟨(1 - ((1 / 6 : ℝ≥0) : ℝ) / n) / 2, by
    have h1 : ((1 / 6 : ℝ≥0) : ℝ) / n ≤ (1 / 6 : ℝ) :=
      div_le_self (by norm_num) (by exact_mod_cast hn)
    linarith⟩) hlt_half g
  calc approxDegree (1 / 3) f * signDegree g
      ≤ approxDegree (1 / 3) f * approxDegree _ g := Nat.mul_le_mul_left _ hsd
    _ ≤ approxDegree (1 / 6) (boolComp f g) := hcor
    _ ≤ c₁ * approxDegree (1 / 3) (boolComp f g) := (hred (boolComp f g)).1

/-! ### Exact parity composition (for both inner and outer `PARITY / ¬PARITY`) -/

/-- Exact sign degree of `parity m` is `m` (and similarly for `¬parity m`). -/
theorem signDegree_parity (m : ℕ) : signDegree (parity m) = m := by
  refine le_antisymm (signDegree_le_card _) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  rw [signDegree_ge_iff_dual hm]
  refine ⟨fun x => ((2 : ℝ) ^ m)⁻¹ * signVal (parity m x), ?_, fun x => ?_, fun p hp => ?_⟩
  · have hterm (x : BitString m) : |((2 : ℝ) ^ m)⁻¹ * signVal (parity m x)| = ((2 : ℝ) ^ m)⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity), show |(signVal (parity m x) : ℝ)| = 1 by
        cases parity m x <;> norm_num, mul_one]
    simp [hterm, BitString]
  · have hsq : (signVal (parity m x) : ℝ) * signVal (parity m x) = 1 := by
      cases parity m x <;> norm_num
    rw [mul_assoc, hsq, mul_one]; positivity
  · induction hp using Submodule.span_induction with
    | zero => simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
    | smul a p _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      have hne_univ : S ≠ univ := by
        intro heq; subst heq; simp at hS; omega
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ S := by
        by_contra hall; push Not at hall; exact hne_univ (eq_univ_of_forall hall)
      -- Pairing `x` with `update x i₀ (!x i₀)` cancels the sum.
      have hsum0 : ∑ x : BitString m, signVal (parity m x) * monomial ℝ S x = 0 := by
        have hflip : ∑ x : BitString m, signVal (parity m (Function.update x i₀ (!x i₀))) *
            monomial ℝ S (Function.update x i₀ (!x i₀)) =
            ∑ x : BitString m, signVal (parity m x) * monomial ℝ S x :=
          BitString.sum_update_not i₀ (fun x => signVal (parity m x) * monomial ℝ S x)
        have hneg : ∀ x : BitString m,
            signVal (parity m (Function.update x i₀ (!x i₀))) *
              monomial ℝ S (Function.update x i₀ (!x i₀)) =
            -(signVal (parity m x) * monomial ℝ S x) := fun x => by
          rw [parity_update_not, signVal_not]
          have hmon : monomial ℝ S (Function.update x i₀ (!x i₀)) = monomial ℝ S x := by
            unfold monomial
            refine prod_congr rfl fun j hj => ?_
            have hji : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
            simp [Function.update_of_ne hji]
          rw [hmon]; ring
        simp_rw [hneg, sum_neg_distrib] at hflip
        linarith
      calc ∑ x : BitString m, ((2 : ℝ) ^ m)⁻¹ * signVal (parity m x) * monomial ℝ S x
          = ((2 : ℝ) ^ m)⁻¹ * ∑ x : BitString m, signVal (parity m x) * monomial ℝ S x := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hsum0, mul_zero]

/-- Exact composition with `PARITY_m` as outer function:
`n * adeg_ε(g) ≤ adeg_ε(PARITY_n ∘ g)`? Even better, for `PARITY_n`: `signDegree (parity n) = n`,
so Theorem 5.2 below gives `adeg_{(1 - 4^{-n})/2}(PARITY_n ∘ g) = Ω(n · adeg(g))`, and
Corollary 5.7 gives `adeg(f ∘ PARITY_m) = Ω(adeg(f) · m)`! -/
theorem approxDegree_parity_eq (n : ℕ) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    approxDegree ε (parity n) = n :=
  le_antisymm approxDegree_le_card
    ((signDegree_parity n).symm.trans_le (signDegree_le_approxDegree hε (parity n)))

/-! ### Theorem 5.2: Sherstov's high-error composition for full sign-degree outer functions -/

/-- Small-`t` projection step for Theorem 5.2: if `signDegree h ≥ 1`, then
`adeg_ε(g) ≤ adeg_ε(h ∘ g)`. -/
private theorem approxDegree_le_boolComp_of_signDegree_pos {t m : ℕ}
    (h : BooleanFunction t) (g : BooleanFunction m) (hD1 : 1 ≤ signDegree h) (ε : ℝ≥0) :
    approxDegree ε g ≤ approxDegree ε (boolComp h g) := by
  classical
  have hnonconst : ∃ z₀ : BitString t, ∃ i₀ : Fin t, h (Function.update z₀ i₀ (!z₀ i₀)) ≠ h z₀ := by
    by_contra hall
    push Not at hall
    have hconst : ∀ z : BitString t, h z = h (fun _ => false) := fun z => by
      have hstep (s : Finset (Fin t)) :
          h (fun i => if i ∈ s then z i else false) = h (fun _ => false) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          by_cases hzi : z i = false
          · convert ih using 2; funext j; by_cases hj : j = i <;> simp [hj, hzi]
          · have hzt : z i = true := Bool.eq_true_of_not_eq_false hzi
            have hupd : (fun j => if j ∈ insert i s then z j else false) =
                Function.update (fun j => if j ∈ s then z j else false) i
                  (!(fun j => if j ∈ s then z j else false) i) := by
              funext j
              by_cases hj : j = i
              · subst hj; simp [hi, hzt]
              · simp [hj]
            rw [hupd, hall, ih]
      simpa using hstep univ
    have h0 : signDegree h ≤ 0 :=
      signDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (signVal (h fun _ => false))) fun z =>
        by rw [hconst z]; cases h (fun _ => false) <;> norm_num
    omega
  obtain ⟨z₀, i₀, hsens⟩ := hnonconst
  by_cases hg_const : ∃ b : Bool, ∀ x : BitString m, g x = b
  · obtain ⟨b, hb⟩ := hg_const
    have hg0 : approxDegree ε g = 0 :=
      Nat.le_zero.1 (approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (bitVal ℝ b))
        fun x => by simp [hb])
    rw [hg0]; exact Nat.zero_le _
  · push Not at hg_const
    obtain ⟨x₀, hx₀⟩ := hg_const true
    obtain ⟨x₁, hx₁⟩ := hg_const false
    have hx0 : g x₀ = false := Bool.eq_false_iff.2 hx₀
    have hx1 : g x₁ = true := Bool.eq_true_of_not_eq_false hx₁
    let σ : Fin (t * m) → Bool ⊕ Fin m := fun k =>
      let p := finProdFinEquiv.symm k
      if p.1 = i₀ then Sum.inr p.2
      else Sum.inl (if z₀ p.1 then x₁ p.2 else x₀ p.2)
    have heval_proj (x : BitString m) :
        boolComp h g (fun k => Sum.elim id x (σ k)) = h (Function.update z₀ i₀ (g x)) := by
      simp only [boolComp_apply]
      congr 1; funext i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        have hblk : splitBlock (fun k => Sum.elim id x (σ k)) i = x := by
          funext j
          change Sum.elim id x (σ (finProdFinEquiv (i, j))) = x j
          simp only [σ, finProdFinEquiv.symm_apply_apply, ↓reduceIte, Sum.elim_inr]
        rw [hblk]
      · simp only [Function.update_of_ne hi]
        have hblk : splitBlock (fun k => Sum.elim id x (σ k)) i =
            if z₀ i then x₁ else x₀ := by
          funext j
          change Sum.elim id x (σ (finProdFinEquiv (i, j))) = _
          simp only [σ, finProdFinEquiv.symm_apply_apply, hi, ↓reduceIte, Sum.elim_inl, id_eq]
          cases z₀ i <;> rfl
        rw [hblk]; cases z₀ i <;> simp [hx0, hx1]
    have hcase : (∀ x, boolComp h g (fun k => Sum.elim id x (σ k)) = g x) ∨
        (∀ x, boolComp h g (fun k => Sum.elim id x (σ k)) = !g x) := by
      cases hfalse : h (Function.update z₀ i₀ false) <;>
        cases htrue : h (Function.update z₀ i₀ true)
      · exfalso; cases hzi : z₀ i₀
        · rw [hzi, Bool.not_false] at hsens
          have hz_eq : Function.update z₀ i₀ false = z₀ := Function.update_eq_self_iff.2 hzi.symm
          rw [hz_eq] at hfalse; exact hsens (htrue.trans hfalse.symm)
        · rw [hzi, Bool.not_true] at hsens
          have hz_eq : Function.update z₀ i₀ true = z₀ := Function.update_eq_self_iff.2 hzi.symm
          rw [hz_eq] at htrue; exact hsens (hfalse.trans htrue.symm)
      · left; intro x; rw [heval_proj]; cases g x <;> simp [hfalse, htrue]
      · right; intro x; rw [heval_proj]; cases g x <;> simp [hfalse, htrue]
      · exfalso; cases hzi : z₀ i₀
        · rw [hzi, Bool.not_false] at hsens
          have hz_eq : Function.update z₀ i₀ false = z₀ := Function.update_eq_self_iff.2 hzi.symm
          rw [hz_eq] at hfalse; exact hsens (htrue.trans hfalse.symm)
        · rw [hzi, Bool.not_true] at hsens
          have hz_eq : Function.update z₀ i₀ true = z₀ := Function.update_eq_self_iff.2 hzi.symm
          rw [hz_eq] at htrue; exact hsens (hfalse.trans htrue.symm)
    rcases hcase with hpos | hneg
    · exact IsProjection.approxDegree_le ⟨σ, fun x => (hpos x).symm⟩ ε
    · rw [← approxDegree_not ε g]
      exact IsProjection.approxDegree_le ⟨σ, fun x => (hneg x).symm⟩ ε

/-- Pure high-degree orthogonality of each `ΦS S` (`#S < K`) in Sherstov's Theorem 5.2 dual. -/
private theorem sher_phiS_orth {t m D₁ K d₂ : ℕ} (hK_pos : 1 ≤ K) (h2K : 2 * K ≤ D₁)
    (hd2_pos : 1 ≤ d₂)
    {φ : BitString t → ℝ} (hφ_orth : ∀ q ∈ lowDegree ℝ (Fin t) (D₁ - 1), ∑ z, φ z * q z = 0)
    {ψ μ₀ μ₁ μ0b μ1b : BitString m → ℝ}
    (hdiff : ∀ y, μ₁ y - μ₀ y = 2 * ψ y)
    (hψ_orth : ∀ q ∈ lowDegree ℝ (Fin m) (d₂ - 1), ∑ y, ψ y * q y = 0)
    (S : Finset (Fin t)) (hS : #S < K)
    {p : BitString (t * m) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (t * m)) (K * d₂ - 1)) :
    ∑ x : BitString (t * m),
      (∑ z : BitString t, φ z *
        (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
        (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))) * p x = 0 := by
  classical
  let ΦS (x : BitString (t * m)) : ℝ :=
    ∑ z : BitString t, φ z *
      (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
      (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))
  change ∑ x : BitString (t * m), ΦS x * p x = 0
  have hmon (U : Finset (Fin (t * m))) (hU : #U ≤ K * d₂ - 1) :
      ∑ x : BitString (t * m), ΦS x * monomial ℝ U x = 0 := by
    let blockU (i : Fin t) : Finset (Fin m) :=
      univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ U
    have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin t))
        (fun i => (blockU i).image fun j => finProdFinEquiv (i, j)) := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      obtain ⟨j₁, _, rfl⟩ := mem_image.1 hk₁
      obtain ⟨j₂, _, h2⟩ := mem_image.1 hk₂
      exact hne (congrArg Prod.fst (finProdFinEquiv.injective h2)).symm
    have hunion : (univ : Finset (Fin t)).biUnion
        (fun i => (blockU i).image fun j => finProdFinEquiv (i, j)) = U := by
      ext k
      simp only [mem_biUnion, mem_univ, true_and, mem_image, blockU, mem_filter]
      constructor
      · rintro ⟨i, j, hj, rfl⟩; exact hj
      · intro hk
        refine ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, ?_, ?_⟩
        · rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]; exact hk
        · rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    have hU_card : ∑ i : Fin t, #(blockU i) = #U := by
      rw [← hunion, card_biUnion hdisj]
      refine sum_congr rfl fun i _ =>
        (card_image_of_injective _ fun j₁ j₂ hj =>
          congrArg Prod.snd (finProdFinEquiv.injective hj)).symm
    have hmon_split (x : BitString (t * m)) :
        monomial ℝ U x = ∏ i : Fin t, monomial ℝ (blockU i) (splitBlock x i) := by
      simp only [monomial]
      rw [← hunion, prod_biUnion hdisj]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_image fun j₁ _ j₂ _ hj => congrArg Prod.snd (finProdFinEquiv.injective hj)]
      rfl
    let A : Finset (Fin t) := univ.filter fun i : Fin t => d₂ ≤ #(blockU i)
    have hA_lt : #A < K := by
      have hsum_A : #A * d₂ ≤ #U := by
        calc #A * d₂ = ∑ _i ∈ A, d₂ := by simp
          _ ≤ ∑ i ∈ A, #(blockU i) := sum_le_sum fun i hi => (mem_filter.1 hi).2
          _ ≤ ∑ i : Fin t, #(blockU i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = #U := hU_card
      have hKd2 : 1 ≤ K * d₂ := Nat.mul_pos hK_pos hd2_pos
      have hlt : #A * d₂ < K * d₂ := by omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    let F (i : Fin t) (b : Bool) : ℝ :=
      if i ∈ S then
        ∑ y : BitString m, (if b then μ1b y else μ0b y) * monomial ℝ (blockU i) y
      else
        ∑ y : BitString m, (if b then μ₁ y else μ₀ y) * monomial ℝ (blockU i) y
    have hfactor : ∑ x : BitString (t * m), ΦS x * monomial ℝ U x =
        ∑ z : BitString t, φ z * ∏ i : Fin t, F i (z i) := by
      have hswap : ∑ x : BitString (t * m), ΦS x * monomial ℝ U x =
          ∑ z : BitString t, φ z *
            ∑ x : BitString (t * m),
              (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
              (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) *
              monomial ℝ U x := by
        dsimp only [ΦS]
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [hswap]
      refine sum_congr rfl fun z _ => congrArg (φ z * ·) ?_
      rw [Fintype.sum_equiv (bitStringMulEquiv t m) _
        (fun xs => ∏ i : Fin t,
          (if i ∈ S then (if z i then μ1b (xs i) else μ0b (xs i))
           else (if z i then μ₁ (xs i) else μ₀ (xs i))) * monomial ℝ (blockU i) (xs i))]
      · rw [← Fintype.prod_sum (fun (i : Fin t) (y : BitString m) =>
          (if i ∈ S then (if z i then μ1b y else μ0b y)
           else (if z i then μ₁ y else μ₀ y)) * monomial ℝ (blockU i) y)]
        refine prod_congr rfl fun i _ => ?_
        dsimp only [F]; split_ifs <;> rfl
      · intro x
        rw [hmon_split x]
        have hmerge :
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) =
            ∏ i : Fin t,
              if i ∈ S then (if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i))
              else (if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
          rw [← prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin t))) (p := (· ∈ S))]
          congr 1
          · rw [filter_mem_eq_inter, univ_inter]
            exact prod_congr rfl fun i hi => by simp [hi]
          · have hsdiff : (univ.filter fun i : Fin t => i ∉ S) = univ \ S := by ext i; simp
            rw [hsdiff]
            exact prod_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]
        rw [hmerge, ← prod_mul_distrib]
        rfl
    have hF_const (i : Fin t) (hi : i ∉ S ∪ A) : F i true = F i false := by
      have hniS : i ∉ S := fun h => hi (mem_union_left A h)
      have hniA : i ∉ A := fun h => hi (mem_union_right S h)
      have hdeg : #(blockU i) ≤ d₂ - 1 := by
        simp only [A, mem_filter, mem_univ, true_and, not_le] at hniA
        omega
      have horth_i : ∑ y : BitString m, ψ y * monomial ℝ (blockU i) y = 0 :=
        hψ_orth _ (monomial_mem_lowDegree hdeg)
      have hsub0 : ∑ y : BitString m, μ₁ y * monomial ℝ (blockU i) y -
          ∑ y : BitString m, μ₀ y * monomial ℝ (blockU i) y = 0 := by
        rw [← sum_sub_distrib]
        have hterm (y : BitString m) :
            μ₁ y * monomial ℝ (blockU i) y - μ₀ y * monomial ℝ (blockU i) y =
            2 * (ψ y * monomial ℝ (blockU i) y) := by
          calc μ₁ y * monomial ℝ (blockU i) y - μ₀ y * monomial ℝ (blockU i) y
              = (μ₁ y - μ₀ y) * monomial ℝ (blockU i) y := by ring
            _ = (2 * ψ y) * monomial ℝ (blockU i) y := by rw [hdiff y]
            _ = 2 * (ψ y * monomial ℝ (blockU i) y) := by ring
        simp_rw [hterm, ← mul_sum, horth_i, mul_zero]
      dsimp only [F]
      simp only [hniS, ↓reduceIte, Bool.false_eq_true]
      linarith
    have hpoly_mem : (fun z : BitString t => ∏ i : Fin t, F i (z i)) ∈
        lowDegree ℝ (Fin t) (D₁ - 1) := by
      have hsplit_prod (z : BitString t) :
          (∏ i : Fin t, F i (z i)) =
            (∏ i ∈ univ \ (S ∪ A), F i false) * ∏ i ∈ S ∪ A, F i (z i) := by
        rw [← prod_sdiff (subset_univ (S ∪ A))]
        congr 1
        exact prod_congr rfl fun i hi => by
          cases hzi : z i
          · rfl
          · exact hF_const i (mem_sdiff.1 hi).2
      have heq_fn : (fun z : BitString t => ∏ i : Fin t, F i (z i)) =
          (∏ i ∈ univ \ (S ∪ A), F i false) • fun z => ∏ i ∈ S ∪ A, F i (z i) := by
        funext z; exact hsplit_prod z
      rw [heq_fn]
      refine Submodule.smul_mem _ _ ?_
      have hdeg_le : #(S ∪ A) ≤ D₁ - 1 := by
        have := card_union_le S A
        omega
      refine lowDegree_mono hdeg_le ?_
      have hprod_mem : ∀ T : Finset (Fin t),
          (fun z : BitString t => ∏ i ∈ T, F i (z i)) ∈ lowDegree ℝ (Fin t) #T := by
        intro T
        induction T using Finset.induction_on with
        | empty => simpa using const_mem_lowDegree (R := ℝ) (ι := Fin t) 0 (1 : ℝ)
        | insert i T hi ih =>
          rw [card_insert_of_notMem hi]
          have hfac_mem : (fun z : BitString t => F i (z i)) ∈ lowDegree ℝ (Fin t) 1 := by
            have hlin : (fun z : BitString t => F i (z i)) =
                (fun _ => F i false) + (F i true - F i false) • monomial ℝ {i} := by
              funext z
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomial, prod_singleton]
              cases z i <;> simp
            rw [hlin]
            exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
              (Submodule.smul_mem _ _ (monomial_mem_lowDegree (by simp)))
          have hmul_eq : (fun z : BitString t => ∏ j ∈ insert i T, F j (z j)) =
              (fun z => F i (z i)) * (fun z => ∏ j ∈ T, F j (z j)) := by
            funext z; simp [prod_insert hi]
          rw [hmul_eq, Nat.add_comm]
          exact mul_mem_lowDegree hfac_mem ih
      exact hprod_mem (S ∪ A)
    rw [hfactor]
    exact hφ_orth _ hpoly_mem
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨U, hU, rfl⟩ := h
    exact hmon U hU
  | zero => simp
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    calc ∑ x, ΦS x * (p₁ + p₂) x
        = (∑ x, ΦS x * p₁ x) + ∑ x, ΦS x * p₂ x := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => mul_add _ _ _
      _ = 0 := by rw [ih₁, ih₂, add_zero]
  | smul a q _ ih =>
    calc ∑ x, ΦS x * (a • q) x
        = a * ∑ x, ΦS x * q x := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [ih, mul_zero]

/-- `L₁` bound for each remainder term `ΦS S` in Sherstov's Theorem 5.2 dual. -/
private theorem sher_phiS_l1_le {t m : ℕ} {η : ℝ}
    {φ : BitString t → ℝ} (hφ_norm : ∑ z, |φ z| = 1)
    {μ₀ μ₁ μ0b μ1b : BitString m → ℝ}
    (hμ0_nn : ∀ y, 0 ≤ μ₀ y) (hμ1_nn : ∀ y, 0 ≤ μ₁ y)
    (hμ0b_nn : ∀ y, 0 ≤ μ0b y) (hμ1b_nn : ∀ y, 0 ≤ μ1b y)
    (hμ0_sum : ∑ y, μ₀ y = 1) (hμ1_sum : ∑ y, μ₁ y = 1)
    (hμ0b_sum : ∑ y, μ0b y = η) (hμ1b_sum : ∑ y, μ1b y = η)
    (S : Finset (Fin t)) :
    ∑ x : BitString (t * m),
      |∑ z : BitString t, φ z *
        (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
        (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))| ≤
      η ^ #S := by
  classical
  calc ∑ x : BitString (t * m),
        |∑ z : BitString t, φ z *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))|
      ≤ ∑ x : BitString (t * m), ∑ z : BitString t, |φ z| *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
        refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        have hp1 : 0 ≤ ∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i) :=
          prod_nonneg fun i _ => by cases z i <;> simp [hμ0b_nn, hμ1b_nn]
        have hp2 : 0 ≤ ∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i) :=
          prod_nonneg fun i _ => by cases z i <;> simp [hμ0_nn, hμ1_nn]
        rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
    _ = ∑ z : BitString t, |φ z| *
          ∑ x : BitString (t * m),
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ z : BitString t, |φ z| * η ^ #S := by
        refine sum_congr rfl fun z _ => congrArg (|φ z| * ·) ?_
        rw [Fintype.sum_equiv (bitStringMulEquiv t m) _
          (fun xs => ∏ i : Fin t,
            if i ∈ S then (if z i then μ1b (xs i) else μ0b (xs i))
            else (if z i then μ₁ (xs i) else μ₀ (xs i)))]
        · rw [← Fintype.prod_sum (fun (i : Fin t) (y : BitString m) =>
            if i ∈ S then (if z i then μ1b y else μ0b y)
            else (if z i then μ₁ y else μ₀ y))]
          rw [← prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin t))) (p := (· ∈ S))]
          have h1 : ∏ i ∈ univ.filter (· ∈ S),
              ∑ y : BitString m,
                (if i ∈ S then (if z i then μ1b y else μ0b y)
                 else (if z i then μ₁ y else μ₀ y)) = η ^ #S := by
            rw [filter_mem_eq_inter, univ_inter]
            calc ∏ i ∈ S, ∑ y : BitString m,
                  (if i ∈ S then (if z i then μ1b y else μ0b y)
                   else (if z i then μ₁ y else μ₀ y))
                = ∏ _i ∈ S, η := prod_congr rfl fun i hi => by
                    simp only [hi, ↓reduceIte]; cases z i <;> simp [hμ0b_sum, hμ1b_sum]
              _ = η ^ #S := by simp
          have h2 : ∏ i ∈ univ.filter (fun i : Fin t => i ∉ S),
              ∑ y : BitString m,
                (if i ∈ S then (if z i then μ1b y else μ0b y)
                 else (if z i then μ₁ y else μ₀ y)) = 1 := by
            refine prod_eq_one fun i hi => ?_
            have hni : i ∉ S := (mem_filter.1 hi).2
            simp only [hni, ↓reduceIte]; cases z i <;> simp [hμ0_sum, hμ1_sum]
          rw [h1, h2, mul_one]
        · intro x
          rw [← prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin t))) (p := (· ∈ S))]
          congr 1
          · rw [filter_mem_eq_inter, univ_inter]
            exact prod_congr rfl fun i hi => by simp [hi, bitStringMulEquiv_apply]
          · have hsdiff : (univ.filter fun i : Fin t => i ∉ S) = univ \ S := by ext i; simp
            rw [hsdiff]
            exact prod_congr rfl fun i hi => by
              simp [(mem_sdiff.1 hi).2, bitStringMulEquiv_apply]
    _ = η ^ #S := by rw [← sum_mul, hφ_norm, one_mul]

/-- Theorem 5.2 (`th:fulladegcompositionsherstov`, Sherstov 2011/2012, corrected `4^{-t}`):
For every `α ∈ (0, 1]`, there exists a constant `C_α > 0` such that for all `t ≥ 1`, all `m`,
all `h : {0,1}^t → {0,1}` with `α * t ≤ signDegree h`, and all `g : {0,1}^m → {0,1}`,
`t * adeg_{1/3}(g) ≤ C_α * adeg_{(1 - 4^{-t})/2}(h ∘ g)` (hence
`adeg_{1/3}(h) * adeg_{1/3}(g) ≤ C_α * adeg_{(1 - 4^{-t})/2}(h ∘ g)`). -/
theorem theorem_5_2_full_sign_degree_comp {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ, 0 < C ∧ ∀ {t m : ℕ}, 1 ≤ t →
      ∀ (h : BooleanFunction t) (g : BooleanFunction m),
        α * (t : ℝ) ≤ (signDegree h : ℝ) →
        t * approxDegree (1 / 3) g ≤
          C * approxDegree ⟨(1 - (1 / 4 : ℝ) ^ t) / 2, by
            have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith⟩ (boolComp h g) := by
  classical
  set r : ℕ := Nat.ceil (4 / α) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_ge : 4 / α ≤ (r : ℝ) := (Nat.le_ceil _).trans (by dsimp only [r]; push_cast; linarith)
  set η : ℝ := (1 / 32 : ℝ) ^ r
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 32 := by
    calc η = (1 / 32 : ℝ) ^ r := rfl
      _ ≤ (1 / 32 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_pos
      _ = 1 / 32 := pow_one _
  set ε_g : ℝ≥0 := ⟨(1 - η) / 2, by linarith⟩
  have hεg_pos : 0 < (ε_g : ℝ) := by change 0 < (1 - η) / 2; linarith
  have hεg_lt : (ε_g : ℝ) < 1 / 2 := by change (1 - η) / 2 < 1 / 2; linarith
  obtain ⟨_, c_g, _, hc_g, hred_g⟩ := lemma_2_4_error_reduction hεg_pos hεg_lt
  set T₀ : ℕ := Nat.ceil (2 / α) + 1
  set ε_small : ℝ≥0 := ⟨(1 - (1 / 4 : ℝ) ^ T₀) / 2, by
    have : (1 / 4 : ℝ) ^ T₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith⟩
  have hεs_pos : 0 < (ε_small : ℝ) := by
    change 0 < (1 - (1 / 4 : ℝ) ^ T₀) / 2
    have : (1 / 4 : ℝ) ^ T₀ ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos _)).trans_eq (pow_one _)
    linarith
  have hεs_lt : (ε_small : ℝ) < 1 / 2 := by
    change (1 - (1 / 4 : ℝ) ^ T₀) / 2 < 1 / 2
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) T₀]
  obtain ⟨_, c_s, _, hc_s, hred_s⟩ := lemma_2_4_error_reduction hεs_pos hεs_lt
  refine ⟨max (T₀ * c_s) (4 * r * c_g), by positivity, fun {t m} ht h g hsd => ?_⟩
  set ε_t : ℝ≥0 := ⟨(1 - (1 / 4 : ℝ) ^ t) / 2, by
    have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith⟩
  set D₁ := signDegree h
  rcases lt_or_ge D₁ 2 with hD1_lt | hD1_ge
  · have ht_le : t ≤ T₀ := by
      have h1 : α * (t : ℝ) ≤ 1 := hsd.trans (by exact_mod_cast Nat.lt_succ_iff.1 hD1_lt)
      have h2 : (t : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by linarith)
      have h3 : 2 / α ≤ (T₀ : ℝ) := (Nat.le_ceil _).trans (by dsimp only [T₀]; push_cast; linarith)
      have h4 : (t : ℝ) ≤ (T₀ : ℝ) := by
        have : 1 / α ≤ 2 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
        linarith
      exact_mod_cast h4
    have hD1_pos : 1 ≤ D₁ := by
      have h0 : 0 < α * (t : ℝ) := mul_pos hα (by exact_mod_cast ht)
      have : (0 : ℝ) < (D₁ : ℝ) := h0.trans_le hsd
      exact_mod_cast this
    have hproj_le : approxDegree ε_t g ≤ approxDegree ε_t (boolComp h g) :=
      approxDegree_le_boolComp_of_signDegree_pos h g hD1_pos ε_t
    have hε_le : ε_t ≤ ε_small := by
      change (1 - (1 / 4 : ℝ) ^ t) / 2 ≤ (1 - (1 / 4 : ℝ) ^ T₀) / 2
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) ht_le
      linarith
    have hanti := approxDegree_antitone (f := g) hε_le
    calc t * approxDegree (1 / 3) g
        ≤ T₀ * (c_s * approxDegree ε_small g) := Nat.mul_le_mul ht_le (hred_s g).2
      _ ≤ T₀ * (c_s * approxDegree ε_t g) :=
          Nat.mul_le_mul_left T₀ (Nat.mul_le_mul_left c_s hanti)
      _ ≤ T₀ * (c_s * approxDegree ε_t (boolComp h g)) :=
          Nat.mul_le_mul_left T₀ (Nat.mul_le_mul_left c_s hproj_le)
      _ = (T₀ * c_s) * approxDegree ε_t (boolComp h g) := by ring
      _ ≤ max (T₀ * c_s) (4 * r * c_g) * approxDegree ε_t (boolComp h g) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
  set K : ℕ := D₁ / 2
  have hK_pos : 1 ≤ K := by omega
  have h2K : 2 * K ≤ D₁ := by omega
  have h4K : D₁ ≤ 4 * K := by omega
  have hrK_ge_t : t ≤ r * K := by
    have h1 : (t : ℝ) ≤ (r : ℝ) * (K : ℝ) := by
      have h4KR : (D₁ : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast h4K
      have hmul : 4 * (t : ℝ) ≤ (r : ℝ) * (α * (t : ℝ)) := by
        have := (div_le_iff₀ hα).1 hr_ge
        nlinarith [show (0 : ℝ) ≤ t by positivity]
      nlinarith
    exact_mod_cast h1
  set d₂ := approxDegree ε_g g
  rcases Nat.eq_zero_or_pos d₂ with hd2_0 | hd2_pos
  · have hd2_0' : approxDegree ε_g g = 0 := hd2_0
    have hg0 : approxDegree (1 / 3) g = 0 :=
      Nat.le_zero.1 ((hred_g g).2.trans (by simp [hd2_0']))
    rw [hg0, mul_zero]; exact Nat.zero_le _
  obtain ⟨φ, hφ_norm, hφ_sign, hφ_orth⟩ := (signDegree_ge_iff_dual (by omega) h).1 le_rfl
  obtain ⟨ψ, hψ_norm, hψ_corr, hψ_orth⟩ := (approxDegree_ge_iff_dual hd2_pos ε_g g).1 le_rfl
  have hψ_bal : ∑ y, ψ y = 0 := by
    simpa using hψ_orth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
  set μ₀ := dualNegDist ψ
  set μ₁ := dualPosDist ψ
  have hμ0_nn : ∀ y, 0 ≤ μ₀ y := dualNegDist_nonneg ψ
  have hμ1_nn : ∀ y, 0 ≤ μ₁ y := dualPosDist_nonneg ψ
  have hμ0_sum : ∑ y, μ₀ y = 1 := sum_dualNegDist hψ_norm hψ_bal
  have hμ1_sum : ∑ y, μ₁ y = 1 := sum_dualPosDist hψ_norm hψ_bal
  have hp1_gt : 1 - η < ∑ y, μ₁ y * bitVal ℝ (g y) := lemma_3_7_avg_mu_1 hψ_corr
  have hp0_lt : ∑ y, μ₀ y * bitVal ℝ (g y) < η := lemma_3_8_avg_mu_0 hψ_norm hψ_bal hψ_corr
  set p₁ : ℝ := ∑ y, μ₁ y * bitVal ℝ (g y)
  set p₀ : ℝ := ∑ y, μ₀ y * bitVal ℝ (g y)
  have hp1_pos : 0 < p₁ := by linarith
  have h1mp0_pos : 0 < 1 - p₀ := by linarith
  let μ1g (y : BitString m) : ℝ := if g y = true then ((1 - η) / p₁) * μ₁ y else 0
  let μ0g (y : BitString m) : ℝ := if g y = false then ((1 - η) / (1 - p₀)) * μ₀ y else 0
  let μ1b (y : BitString m) : ℝ := μ₁ y - μ1g y
  let μ0b (y : BitString m) : ℝ := μ₀ y - μ0g y
  have hμ1g_nn (y : BitString m) : 0 ≤ μ1g y := by
    dsimp only [μ1g]; split_ifs
    · exact mul_nonneg (div_nonneg (by linarith) hp1_pos.le) (hμ1_nn y)
    · exact le_rfl
  have hμ0g_nn (y : BitString m) : 0 ≤ μ0g y := by
    dsimp only [μ0g]; split_ifs
    · exact mul_nonneg (div_nonneg (by linarith) h1mp0_pos.le) (hμ0_nn y)
    · exact le_rfl
  have hμ1b_nn (y : BitString m) : 0 ≤ μ1b y := by
    dsimp only [μ1b, μ1g]; split_ifs
    · have hratio : (1 - η) / p₁ ≤ 1 := (div_le_one hp1_pos).2 hp1_gt.le
      nlinarith [hμ1_nn y]
    · linarith [hμ1_nn y]
  have hμ0b_nn (y : BitString m) : 0 ≤ μ0b y := by
    dsimp only [μ0b, μ0g]; split_ifs
    · have hratio : (1 - η) / (1 - p₀) ≤ 1 := (div_le_one h1mp0_pos).2 (by linarith)
      nlinarith [hμ0_nn y]
    · linarith [hμ0_nn y]
  have hμ1g_sum : ∑ y, μ1g y = 1 - η := by
    have hrew : ∑ y, μ1g y = ((1 - η) / p₁) * ∑ y, μ₁ y * bitVal ℝ (g y) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [μ1g]; cases g y <;> simp
    rw [hrew, show ∑ y, μ₁ y * bitVal ℝ (g y) = p₁ from rfl, div_mul_cancel₀ _ hp1_pos.ne']
  have hμ0g_sum : ∑ y, μ0g y = 1 - η := by
    have h1mp0_eq : 1 - p₀ = ∑ y, μ₀ y * (1 - bitVal ℝ (g y)) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hμ0_sum, p₀]
    have hrew : ∑ y, μ0g y = ((1 - η) / (1 - p₀)) * ∑ y, μ₀ y * (1 - bitVal ℝ (g y)) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [μ0g]; cases g y <;> simp
    rw [hrew, ← h1mp0_eq, div_mul_cancel₀ _ h1mp0_pos.ne']
  have hμ1b_sum : ∑ y, μ1b y = η := by
    simp only [μ1b, sum_sub_distrib, hμ1_sum, hμ1g_sum]; ring
  have hμ0b_sum : ∑ y, μ0b y = η := by
    simp only [μ0b, sum_sub_distrib, hμ0_sum, hμ0g_sum]; ring
  let ΦS (S : Finset (Fin t)) (x : BitString (t * m)) : ℝ :=
    ∑ z : BitString t, φ z *
      (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
      (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))
  let Φ_ideal (x : BitString (t * m)) : ℝ :=
    ∑ z : BitString t, φ z *
      ∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)
  have hbinom_expand (x : BitString (t * m)) :
      Φ_ideal x = ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S * ΦS S x := by
    unfold Φ_ideal ΦS
    have hprod_expand (z : BitString t) :
        (∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
        ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
      have hsub (i : Fin t) :
          (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
          (-(if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i))) +
            (if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
        cases z i <;> simp [μ1b, μ0b]
      simp_rw [hsub, prod_add]
      rw [show (univ : Finset (Fin t)).powerset = univ from powerset_univ]
      refine sum_congr rfl fun S _ => by rw [prod_neg]
    calc ∑ z : BitString t, φ z *
          ∏ i : Fin t, (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i))
        = ∑ z : BitString t, φ z * ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S *
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) :=
          sum_congr rfl fun z _ => by rw [hprod_expand z]
      _ = ∑ z : BitString t, ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S * (φ z *
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))) :=
          sum_congr rfl fun z _ => by rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
      _ = ∑ S : Finset (Fin t), ∑ z : BitString t, (-1 : ℝ) ^ #S * (φ z *
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))) :=
          sum_comm
      _ = ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S *
            ∑ z : BitString t, φ z *
              (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
              (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) :=
          sum_congr rfl fun S _ => (mul_sum ..).symm
  let R (x : BitString (t * m)) : ℝ :=
    ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), (-1 : ℝ) ^ #S * ΦS S x
  let Ψ (x : BitString (t * m)) : ℝ := Φ_ideal x - R x
  have hΨ_eq (x : BitString (t * m)) :
      Ψ x = ∑ S ∈ univ.filter (fun S : Finset (Fin t) => #S < K), (-1 : ℝ) ^ #S * ΦS S x := by
    dsimp only [Ψ, R]
    rw [hbinom_expand x]
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Finset (Fin t))))
      (p := fun S : Finset (Fin t) => #S < K) (f := fun S => (-1 : ℝ) ^ #S * ΦS S x)
    have hnot : (univ.filter fun S : Finset (Fin t) => ¬#S < K) =
        univ.filter fun S : Finset (Fin t) => K ≤ #S := by ext S; simp [not_lt]
    rw [hnot] at hsplit
    linarith
  have hΨ_orth : ∀ p ∈ lowDegree ℝ (Fin (t * m)) (K * d₂ - 1), ∑ x, Ψ x * p x = 0 := by
    intro p hp
    have hsum_Ψ : ∑ x, Ψ x * p x =
        ∑ S ∈ univ.filter (fun S : Finset (Fin t) => #S < K),
          (-1 : ℝ) ^ #S * ∑ x, ΦS S x * p x := by
      simp_rw [hΨ_eq, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [hsum_Ψ]
    refine sum_eq_zero fun S hS => ?_
    have hzero : ∑ x, ΦS S x * p x = 0 :=
      sher_phiS_orth hK_pos h2K hd2_pos hφ_orth (dualPosDist_sub_dualNegDist ψ) hψ_orth
        S (mem_filter.1 hS).2 hp
    rw [hzero, mul_zero]
  have hΦ_ideal_eq (x : BitString (t * m)) :
      Φ_ideal x = φ (fun i => g (splitBlock x i)) *
        ∏ i : Fin t, if g (splitBlock x i) then μ1g (splitBlock x i) else μ0g (splitBlock x i) := by
    dsimp only [Φ_ideal]
    refine sum_eq_single (fun i => g (splitBlock x i)) ?_ (by simp)
    intro z _ hz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    have hzero_i : (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) = 0 := by
      cases hzi : z i <;> cases hgi : g (splitBlock x i)
      · exact (hi (hzi.trans hgi.symm)).elim
      · simp [μ0g, hgi]
      · simp [μ1g, hgi]
      · exact (hi (hzi.trans hgi.symm)).elim
    rw [prod_eq_zero (mem_univ i) hzero_i, mul_zero]
  have hΦ_ideal_sign (x : BitString (t * m)) : 0 ≤ Φ_ideal x * signVal (boolComp h g x) := by
    rw [hΦ_ideal_eq x]
    have hprod_nn : 0 ≤ ∏ i : Fin t,
        if g (splitBlock x i) then μ1g (splitBlock x i) else μ0g (splitBlock x i) :=
      prod_nonneg fun i _ => by cases g (splitBlock x i) <;> simp [hμ0g_nn, hμ1g_nn]
    have h1 : 0 ≤ φ (fun i => g (splitBlock x i)) * signVal (boolComp h g x) :=
      hφ_sign (fun i => g (splitBlock x i))
    have : φ (fun i => g (splitBlock x i)) *
        (∏ i : Fin t, if g (splitBlock x i) then μ1g (splitBlock x i) else μ0g (splitBlock x i)) *
        signVal (boolComp h g x) =
        (φ (fun i => g (splitBlock x i)) * signVal (boolComp h g x)) *
        (∏ i : Fin t, if g (splitBlock x i) then μ1g (splitBlock x i) else μ0g (splitBlock x i)) :=
      by ring
    rw [this]
    exact mul_nonneg h1 hprod_nn
  have hΦ_ideal_abs_eq (x : BitString (t * m)) :
      |Φ_ideal x| = Φ_ideal x * signVal (boolComp h g x) := by
    have hsign_abs : |(signVal (boolComp h g x) : ℝ)| = 1 := by cases boolComp h g x <;> norm_num
    rw [← mul_one |Φ_ideal x|, ← hsign_abs, ← abs_mul, abs_of_nonneg (hΦ_ideal_sign x)]
  have hΦ_ideal_l1 : ∑ x : BitString (t * m), |Φ_ideal x| = (1 - η) ^ t := by
    have hterm (x : BitString (t * m)) :
        |Φ_ideal x| = ∑ z : BitString t, |φ z| *
          ∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i) := by
      have hprod_nn : 0 ≤ ∏ i : Fin t,
          if g (splitBlock x i) then μ1g (splitBlock x i) else μ0g (splitBlock x i) :=
        prod_nonneg fun i _ => by
          cases g (splitBlock x i)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hμ0g_nn _
          · simp only [↓reduceIte]; exact hμ1g_nn _
      rw [hΦ_ideal_eq x, abs_mul, abs_of_nonneg hprod_nn]
      symm
      refine sum_eq_single (fun i => g (splitBlock x i)) ?_ (by simp)
      intro z _ hz
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
      have hzero_i : (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) = 0 := by
        cases hzi : z i <;> cases hgi : g (splitBlock x i)
        · exact (hi (hzi.trans hgi.symm)).elim
        · simp [μ0g, hgi]
        · simp [μ1g, hgi]
        · exact (hi (hzi.trans hgi.symm)).elim
      rw [prod_eq_zero (mem_univ i) hzero_i, mul_zero]
    simp_rw [hterm]
    rw [sum_comm]
    have hinner (z : BitString t) :
        ∑ x : BitString (t * m), |φ z| *
          ∏ i : Fin t, (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
        |φ z| * (1 - η) ^ t := by
      rw [← mul_sum]
      congr 1
      have hreidx : ∑ x : BitString (t * m),
            ∏ i : Fin t, (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
          ∑ xs : Fin t → BitString m,
            ∏ i : Fin t, (if z i then μ1g (xs i) else μ0g (xs i)) :=
        Fintype.sum_equiv (bitStringMulEquiv t m) _ _ fun _ => rfl
      rw [hreidx]
      rw [← Fintype.prod_sum (fun (i : Fin t) (y : BitString m) => if z i then μ1g y else μ0g y)]
      calc ∏ i : Fin t, ∑ y : BitString m, (if z i then μ1g y else μ0g y)
          = ∏ _i : Fin t, (1 - η) := prod_congr rfl fun i _ => by
              cases z i <;> simp [hμ0g_sum, hμ1g_sum]
        _ = (1 - η) ^ t := by simp
    simp_rw [hinner, ← sum_mul, hφ_norm, one_mul]
  set L_R : ℝ := ∑ x : BitString (t * m), |R x|
  have hLR_nn : 0 ≤ L_R := sum_nonneg fun _ _ => abs_nonneg _
  have hLR_le : L_R ≤ (1 / 16 : ℝ) ^ t := by
    have hηK : η ^ K ≤ (1 / 32 : ℝ) ^ t := by
      dsimp only [η]; rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hrK_ge_t
    calc L_R ≤ ∑ x : BitString (t * m),
          ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), |ΦS S x| := by
          refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S),
            ∑ x : BitString (t * m), |ΦS S x| := sum_comm
      _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), η ^ K := by
          refine sum_le_sum fun S hS =>
            (sher_phiS_l1_le hφ_norm hμ0_nn hμ1_nn hμ0b_nn hμ1b_nn hμ0_sum hμ1_sum
              hμ0b_sum hμ1b_sum S).trans ?_
          exact pow_le_pow_of_le_one hη_pos.le (by linarith) (mem_filter.1 hS).2
      _ ≤ ∑ _S : Finset (Fin t), η ^ K :=
          sum_le_univ_sum_of_nonneg fun _ => pow_nonneg hη_pos.le K
      _ = (2 : ℝ) ^ t * η ^ K := by simp
      _ ≤ (2 : ℝ) ^ t * (1 / 32 : ℝ) ^ t := mul_le_mul_of_nonneg_left hηK (by positivity)
      _ = (1 / 16 : ℝ) ^ t := by rw [← mul_pow]; norm_num
  have h1mη_ge : (31 / 32 : ℝ) ^ t ≤ (1 - η) ^ t :=
    pow_le_pow_left₀ (by norm_num) (by linarith) t
  have h2LR_lt : 2 * L_R < (1 / 4 : ℝ) ^ t * ((1 - η) ^ t + L_R) := by
    have hpow_lt : 2 * (1 / 16 : ℝ) ^ t < (1 / 4 : ℝ) ^ t * (31 / 32 : ℝ) ^ t := by
      have hratio : (2 : ℝ) < (31 / 8 : ℝ) ^ t := by
        calc (2 : ℝ) < 31 / 8 := by norm_num
          _ = (31 / 8 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (31 / 8 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
      have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ t := by positivity
      have hmul := mul_lt_mul_of_pos_right hratio hpos
      have hrhs : (31 / 8 : ℝ) ^ t * (1 / 16 : ℝ) ^ t = (1 / 4 : ℝ) ^ t * (31 / 32 : ℝ) ^ t := by
        rw [← mul_pow, ← mul_pow]; norm_num
      linarith
    have h1 : (1 / 4 : ℝ) ^ t * (31 / 32 : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ t * ((1 - η) ^ t + L_R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  set N_Ψ : ℝ := ∑ x : BitString (t * m), |Ψ x|
  have hN_le : N_Ψ ≤ (1 - η) ^ t + L_R := by
    calc N_Ψ ≤ ∑ x, (|Φ_ideal x| + |R x|) := sum_le_sum fun x _ => abs_sub _ _
      _ = (1 - η) ^ t + L_R := by rw [sum_add_distrib, hΦ_ideal_l1]
  have hN_ge : (1 - η) ^ t - L_R ≤ N_Ψ := by
    have h1 : (1 - η) ^ t = ∑ x, |Ψ x + R x| := by
      rw [← hΦ_ideal_l1]
      exact sum_congr rfl fun x _ => by dsimp only [Ψ]; ring_nf
    have h2 : ∑ x, |Ψ x + R x| ≤ N_Ψ + L_R :=
      (sum_le_sum fun x _ => abs_add_le _ _).trans_eq sum_add_distrib
    linarith
  have hN_pos : 0 < N_Ψ := by
    have h1 : (1 / 4 : ℝ) ^ t * ((1 - η) ^ t + L_R) ≤ (1 - η) ^ t + L_R :=
      mul_le_of_le_one_left (add_nonneg (pow_nonneg (by linarith) t) hLR_nn)
        (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  have hcorr_sign : (1 - η) ^ t - L_R ≤ ∑ x, Ψ x * signVal (boolComp h g x) := by
    have hsplit : ∑ x, Ψ x * signVal (boolComp h g x) =
        ∑ x, Φ_ideal x * signVal (boolComp h g x) - ∑ x, R x * signVal (boolComp h g x) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by dsimp only [Ψ]; ring
    rw [hsplit]
    have h1 : ∑ x, Φ_ideal x * signVal (boolComp h g x) = (1 - η) ^ t := by
      rw [← hΦ_ideal_l1]; exact sum_congr rfl fun x _ => (hΦ_ideal_abs_eq x).symm
    have h2 : ∑ x, R x * signVal (boolComp h g x) ≤ L_R := by
      calc ∑ x, R x * signVal (boolComp h g x)
          ≤ ∑ x, |R x * signVal (boolComp h g x)| := sum_le_sum fun x _ => le_abs_self _
        _ = L_R := sum_congr rfl fun x _ => by
            have hs : |(signVal (boolComp h g x) : ℝ)| = 1 := by
              cases boolComp h g x <;> norm_num
            rw [abs_mul, hs, mul_one]
    linarith
  have hΨ_bal : ∑ x, Ψ x = 0 := by
    simpa using hΨ_orth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
  have hKd2_pos : 1 ≤ K * d₂ := Nat.mul_pos hK_pos hd2_pos
  have hKd2_le : K * d₂ ≤ approxDegree ε_t (boolComp h g) := by
    rw [approxDegree_ge_iff_dual hKd2_pos ε_t (boolComp h g)]
    refine ⟨fun x => -(N_Ψ⁻¹ * Ψ x), ?_, ?_, fun p hp => ?_⟩
    · simp only [abs_neg, abs_mul, abs_inv, abs_of_pos hN_pos, ← mul_sum]
      exact inv_mul_cancel₀ hN_pos.ne'
    · have hbit : ∀ b : Bool, bitVal ℝ b = (1 - signVal b) / 2 := fun b => by cases b <;> norm_num
      have hrew : ∑ x, -(N_Ψ⁻¹ * Ψ x) * bitVal ℝ (boolComp h g x) =
          N_Ψ⁻¹ * ((∑ x, Ψ x * signVal (boolComp h g x)) / 2) := by
        calc ∑ x, -(N_Ψ⁻¹ * Ψ x) * bitVal ℝ (boolComp h g x)
            = N_Ψ⁻¹ * (-(∑ x, Ψ x) / 2 + (∑ x, Ψ x * signVal (boolComp h g x)) / 2) := by
              rw [← sum_neg_distrib, sum_div, sum_div, ← sum_add_distrib, mul_sum]
              refine sum_congr rfl fun x _ => by rw [hbit]; ring
          _ = N_Ψ⁻¹ * ((∑ x, Ψ x * signVal (boolComp h g x)) / 2) := by rw [hΨ_bal]; ring
      rw [hrew]
      change (1 - (1 / 4 : ℝ) ^ t) / 2 < N_Ψ⁻¹ * ((∑ x, Ψ x * signVal (boolComp h g x)) / 2)
      rw [← mul_lt_mul_iff_right₀ hN_pos, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      have h4le : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hstep : (1 - (1 / 4 : ℝ) ^ t) * N_Ψ < (1 - η) ^ t - L_R := by
        have h1 : (1 - (1 / 4 : ℝ) ^ t) * N_Ψ ≤ (1 - (1 / 4 : ℝ) ^ t) * ((1 - η) ^ t + L_R) :=
          mul_le_mul_of_nonneg_left hN_le (by linarith)
        linarith
      linarith
    · have hrew : ∑ x, -(N_Ψ⁻¹ * Ψ x) * p x = -N_Ψ⁻¹ * ∑ x, Ψ x * p x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [hrew, hΨ_orth p hp, mul_zero]
  calc t * approxDegree (1 / 3) g
      ≤ (r * K) * (c_g * d₂) := Nat.mul_le_mul hrK_ge_t (hred_g g).2
    _ = (r * c_g) * (K * d₂) := by ring
    _ ≤ (4 * r * c_g) * (K * d₂) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right c_g (by omega))
    _ ≤ (4 * r * c_g) * approxDegree ε_t (boolComp h g) := Nat.mul_le_mul_left _ hKd2_le
    _ ≤ max (T₀ * c_s) (4 * r * c_g) * approxDegree ε_t (boolComp h g) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)

/-- Corollary of Theorem 5.2 in product form: `adeg(h) * adeg(g) ≤ C * adeg_{(1 - 4^{-t})/2}(h ∘ g)`
when `deg_±(h) ≥ α t`. -/
theorem theorem_5_2_full_sign_degree_comp_adeg {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ, 0 < C ∧ ∀ {t m : ℕ}, 1 ≤ t →
      ∀ (h : BooleanFunction t) (g : BooleanFunction m),
        α * (t : ℝ) ≤ signDegree h →
        approxDegree (1 / 3) h * approxDegree (1 / 3) g ≤
          C * approxDegree ⟨(1 - (1 / 4 : ℝ) ^ t) / 2, by
            have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith⟩ (boolComp h g) := by
  obtain ⟨C, hC, hthm⟩ := theorem_5_2_full_sign_degree_comp hα
  refine ⟨C, hC, fun {t m} ht h g hsd => ?_⟩
  exact (Nat.mul_le_mul_right _ (approxDegree_le_card (ε := 1 / 3) (f := h))).trans
    (hthm ht h g hsd)

/-! ### Lemmas 5.3, 5.5, and 5.1: Full sign-degree functions as hardness amplifiers -/

/-- Lemma 5.3 (`lem:ampavg-mu-1`): For any dual `ψ` of `amp_t ∘ g` with `‖ψ‖₁ = 1`, `∑ ψ = 0`,
and correlation `> (1 - ε^t)/2`, the conditional distributions `μ₁, μ₀` satisfy
`E_{μ₁}[amp_t ∘ g] > 1 - ε^t` and `E_{μ₀}[amp_t ∘ g] < ε^t` (correcting the source typo `ε^{-t}`
to `ε^t`). -/
theorem lemma_5_3_amp_avg_mu {t m : ℕ} {ε : ℝ} (amp : BooleanFunction t) (g : BooleanFunction m)
    {ψ : BitString (t * m) → ℝ} (hnorm : ∑ x, |ψ x| = 1) (hbal : ∑ x, ψ x = 0)
    (hcorr : (1 - ε ^ t) / 2 < ∑ x, ψ x * bitVal ℝ (boolComp amp g x)) :
    (1 - ε ^ t < ∑ x, dualPosDist ψ x * bitVal ℝ (boolComp amp g x)) ∧
    (∑ x, dualNegDist ψ x * bitVal ℝ (boolComp amp g x) < ε ^ t) :=
  ⟨lemma_3_7_avg_mu_1 hcorr, lemma_3_8_avg_mu_0 hnorm hbal hcorr⟩

/-- Lemma 5.5 (`lem:mainapproximatngLH`): If `E_{μ₁}[amp ∘ g] > 1 - η` and `E_{μ₀}[amp ∘ g] < η`
with `η ≤ δ / n` (`n ≥ 1`), and `p_H` `ε`-approximates `f ∘ (amp ∘ g)`, then `blockAvgOp μ₀ μ₁ p_H`
`(δ + ε)`-approximates `f`. -/
theorem lemma_5_5_blockAvgOp_approx {n t m : ℕ} (hn : 1 ≤ n) {δ ε η : ℝ} (_hδ : 0 ≤ δ)
    (hη : η ≤ δ / n) (f : BooleanFunction n) (amp : BooleanFunction t) (g : BooleanFunction m)
    {μ₀ μ₁ : BitString (t * m) → ℝ}
    (h0_nn : ∀ y, 0 ≤ μ₀ y) (h1_nn : ∀ y, 0 ≤ μ₁ y)
    (h0_sum : ∑ y, μ₀ y = 1) (h1_sum : ∑ y, μ₁ y = 1)
    (h1_avg : 1 - η < ∑ y, μ₁ y * bitVal ℝ (boolComp amp g y))
    (h0_avg : ∑ y, μ₀ y * bitVal ℝ (boolComp amp g y) < η)
    {pH : BitString (n * (t * m)) → ℝ}
    (hpH : ∀ x, |pH x - bitVal ℝ (boolComp f (boolComp amp g) x)| ≤ ε) (z : BitString n) :
    |blockAvgOp μ₀ μ₁ pH z - bitVal ℝ (f z)| ≤ δ + ε := by
  have h1 := abs_blockAvgOp_sub_le h0_nn h1_nn h0_sum h1_sum hpH z
  have hrob := multilinearExt_isRobustApproxOnUnitCube hn δ f z
    (fun i => ∑ y, (if z i then μ₁ y else μ₀ y) * bitVal ℝ (boolComp amp g y))
    (fun i => by
      cases z i
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        refine ⟨sum_nonneg fun y _ => mul_nonneg (h0_nn y) (by cases boolComp amp g y <;> norm_num),
          ?_⟩
        calc ∑ y, μ₀ y * bitVal ℝ (boolComp amp g y)
            ≤ ∑ y, μ₀ y * 1 := sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (by cases boolComp amp g y <;> norm_num) (h0_nn y)
          _ = 1 := by simp [h0_sum]
      · simp only [↓reduceIte, Set.mem_Icc]
        refine ⟨sum_nonneg fun y _ => mul_nonneg (h1_nn y) (by cases boolComp amp g y <;> norm_num),
          ?_⟩
        calc ∑ y, μ₁ y * bitVal ℝ (boolComp amp g y)
            ≤ ∑ y, μ₁ y * 1 := sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (by cases boolComp amp g y <;> norm_num) (h1_nn y)
          _ = 1 := by simp [h1_sum])
    (fun i => by
      have hp0_nn : 0 ≤ ∑ y, μ₀ y * bitVal ℝ (boolComp amp g y) :=
        sum_nonneg fun y _ => mul_nonneg (h0_nn y) (by cases boolComp amp g y <;> norm_num)
      have hp1_le : ∑ y, μ₁ y * bitVal ℝ (boolComp amp g y) ≤ 1 := by
        calc ∑ y, μ₁ y * bitVal ℝ (boolComp amp g y)
            ≤ ∑ y, μ₁ y * 1 := sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (by cases boolComp amp g y <;> norm_num) (h1_nn y)
          _ = 1 := by simp [h1_sum]
      cases z i
      · simp only [Bool.false_eq_true, ↓reduceIte, bitVal_false, sub_zero, abs_of_nonneg hp0_nn]
        linarith
      · simp only [↓reduceIte, bitVal_true]
        rw [abs_of_nonpos (by linarith)]
        linarith)
  rw [← blockAvgOp_boolComp_eq f (boolComp amp g) h0_sum h1_sum z] at hrob
  set F : BitString (n * (t * m)) → ℝ := fun x => bitVal ℝ (boolComp f (boolComp amp g) x)
  calc |blockAvgOp μ₀ μ₁ pH z - bitVal ℝ (f z)|
      = |(blockAvgOp μ₀ μ₁ pH z - blockAvgOp μ₀ μ₁ F z) +
          (blockAvgOp μ₀ μ₁ F z - bitVal ℝ (f z))| := by
        ring_nf
    _ ≤ |blockAvgOp μ₀ μ₁ pH z - blockAvgOp μ₀ μ₁ F z| +
          |blockAvgOp μ₀ μ₁ F z - bitVal ℝ (f z)| :=
        abs_add_le _ _
    _ ≤ ε + δ := by
        rw [abs_sub_comm (blockAvgOp μ₀ μ₁ F z) (bitVal ℝ (f z))]
        linarith
    _ = δ + ε := add_comm _ _

/-- Lemma 5.1 (`lem: full degree function as hardness amplifier function`): Any `t`-bit Boolean
function `amp` with linear sign degree `deg_±(amp) ≥ α t` (`α > 0`) and `t ≥ clog₂(6n) + 1`
(i.e. `t = Ω(log n)`) acts as a hardness amplifier with an extra `adeg(amp)` factor:
`adeg(f) * adeg(amp) * adeg(g) ≤ C * adeg(f ∘ amp ∘ g)`. -/
theorem lemma_5_1_full_sign_degree_amplifier {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n t m : ℕ}, 1 ≤ n → Nat.clog 2 (6 * n) + 1 ≤ t →
      ∀ (f : BooleanFunction n) (amp : BooleanFunction t) (g : BooleanFunction m),
        α * (t : ℝ) ≤ signDegree amp →
        approxDegree (1 / 3) f * approxDegree (1 / 3) amp * approxDegree (1 / 3) g ≤
          C * approxDegree (1 / 3) (boolComp f (boolComp amp g)) := by
  obtain ⟨C₅₂, hC₅₂, hthm52⟩ := theorem_5_2_full_sign_degree_comp_adeg hα
  obtain ⟨c₁, _, hc₁, _, hred⟩ := lemma_2_4_error_reduction (ε := 1 / 6) (by norm_num) (by norm_num)
  refine ⟨C₅₂ * c₁, Nat.mul_pos hC₅₂ hc₁, fun {n t m} hn ht f amp g hsd => ?_⟩
  have ht1 : 1 ≤ t := by omega
  set ε_t : ℝ≥0 := ⟨(1 - (1 / 4 : ℝ) ^ t) / 2, by
    have : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith⟩
  set d_in := approxDegree ε_t (boolComp amp g)
  have h52 := hthm52 ht1 amp g hsd
  rcases Nat.eq_zero_or_pos d_in with hd0 | hd_pos
  · have hd0' : approxDegree ε_t (boolComp amp g) = 0 := hd0
    rw [hd0', mul_zero] at h52
    have hzero : approxDegree (1 / 3) amp * approxDegree (1 / 3) g = 0 := Nat.le_zero.1 h52
    rw [mul_assoc, hzero, mul_zero]
    exact Nat.zero_le _
  · obtain ⟨ψ, hψ_norm, hψ_corr, hψ_orth⟩ :=
      (approxDegree_ge_iff_dual hd_pos ε_t (boolComp amp g)).1 le_rfl
    have hψ_bal : ∑ y, ψ y = 0 := by
      simpa using hψ_orth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
    have havg := lemma_5_3_amp_avg_mu amp g hψ_norm hψ_bal hψ_corr
    set μ₀ := dualNegDist ψ
    set μ₁ := dualPosDist ψ
    have hη_le : (1 / 4 : ℝ) ^ t ≤ (1 / 6 : ℝ) / n := by
      have hclog : 6 * n ≤ 2 ^ Nat.clog 2 (6 * n) := Nat.le_pow_clog (by decide : 1 < 2) (6 * n)
      have h4ge : (6 * n : ℝ) ≤ (4 : ℝ) ^ t := by
        have h2le : 6 * n ≤ 2 ^ t := hclog.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h24 : 2 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by decide) t
        exact_mod_cast h2le.trans h24
      rw [one_div_pow, div_div, one_div_le_one_div (by positivity) (by positivity)]
      exact h4ge
    obtain ⟨pH, hpH_mem, hpH_approx⟩ :=
      exists_mem_lowDegree_approxDegree (ε := 1 / 6) (f := boolComp f (boolComp amp g))
    have hdeg_L : blockAvgOp μ₀ μ₁ pH ∈
        lowDegree ℝ (Fin n) (approxDegree (1 / 6) (boolComp f (boolComp amp g)) / d_in) :=
      lemma_5_4_blockAvgOp_decreases_deg hd_pos (fun q hq => by
          have h := hψ_orth q hq
          have hsub : ∑ y, μ₁ y * q y - ∑ y, μ₀ y * q y = 0 := by
            rw [← sum_sub_distrib]
            have hterm (y : BitString (t * m)) :
                μ₁ y * q y - μ₀ y * q y = 2 * (ψ y * q y) := by
              calc μ₁ y * q y - μ₀ y * q y = (μ₁ y - μ₀ y) * q y := by ring
                _ = (2 * ψ y) * q y := by rw [dualPosDist_sub_dualNegDist ψ y]
                _ = 2 * (ψ y * q y) := by ring
            simp_rw [hterm, ← mul_sum, h, mul_zero]
          linarith) hpH_mem
    have hf_le : approxDegree (1 / 3) f ≤
        approxDegree (1 / 6) (boolComp f (boolComp amp g)) / d_in := by
      refine approxDegree_le_of_mem_lowDegree hdeg_L fun z => ?_
      have h55 := lemma_5_5_blockAvgOp_approx hn (by norm_num : (0 : ℝ) ≤ 1 / 6) hη_le f amp g
        (dualNegDist_nonneg ψ) (dualPosDist_nonneg ψ)
        (sum_dualNegDist hψ_norm hψ_bal) (sum_dualPosDist hψ_norm hψ_bal)
        havg.1 havg.2 hpH_approx z
      change |blockAvgOp μ₀ μ₁ pH z - bitVal ℝ (f z)| ≤ 1 / 6 + 1 / 6 at h55
      change |blockAvgOp μ₀ μ₁ pH z - bitVal ℝ (f z)| ≤ ((1 / 3 : ℝ≥0) : ℝ)
      push_cast; linarith
    have hmul_le : approxDegree (1 / 3) f * d_in ≤
        approxDegree (1 / 6) (boolComp f (boolComp amp g)) :=
      (Nat.mul_le_mul_right d_in hf_le).trans (Nat.div_mul_le_self _ _)
    have hredH := (hred (boolComp f (boolComp amp g))).1
    calc approxDegree (1 / 3) f * approxDegree (1 / 3) amp * approxDegree (1 / 3) g
        = approxDegree (1 / 3) f * (approxDegree (1 / 3) amp * approxDegree (1 / 3) g) := by ring
      _ ≤ approxDegree (1 / 3) f * (C₅₂ * d_in) := Nat.mul_le_mul_left _ h52
      _ = C₅₂ * (approxDegree (1 / 3) f * d_in) := by ring
      _ ≤ C₅₂ * approxDegree (1 / 6) (boolComp f (boolComp amp g)) := Nat.mul_le_mul_left _ hmul_le
      _ ≤ C₅₂ * (c₁ * approxDegree (1 / 3) (boolComp f (boolComp amp g))) :=
          Nat.mul_le_mul_left _ hredH
      _ = (C₅₂ * c₁) * approxDegree (1 / 3) (boolComp f (boolComp amp g)) := by ring

end Papers.arxiv_2407_08385
