module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2403_09033.BinomialEstimators
public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.JacksonNoisePairs
public import Papers.arxiv_2403_09033.MomentMatching
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Foundations: Fannes–Audenaert, Plug-In Median-of-Means, and `Ω(k / log k)` Lower Bound

This module establishes the foundational entropy results of Section 4.1 (`main.tex:574-613`) from
Trinh and Yu (`arXiv:2403.09033`):

## Main definitions

- `natEntropy`: Natural-logarithm Shannon entropy `H_nat(P) = -∑_a P(a) log P(a)`.
- `pluginEntropyNat`: Empirical plug-in natural-logarithm entropy on `N` samples.
- `medianPluginEntropy`: Median-of-means plug-in base-2 entropy estimator over `B` blocks of
  size `N₀`.

## Main results

- `abs_shannonEntropy_sub_le` & `fannes_audenaert_pauli`: Fannes–Audenaert inequality
  `|H(P̂) - H(P)| ≤ TV(P̂, P) log₂(|α| - 1) + h_bin(TV(P̂, P))` (`main.tex:580`), proved via maximal
  coupling and `Cslib.Probability.PMF.conditionalEntropy_le_binEntropy_add_mul_logb`.
- `medianPluginEntropy_failure_le`: For `N₀ ≥ (512 (log |α|)² + 2048) / ε² + 32 |α| / ε` and
  `B * N₀ ≤ N`, `medianPluginEntropy` achieves additive error `< ε` with failure probability at most
  `exp (-B / 8)`.
- `disproof_entropy_literal_inv_eps_sq`: Public refutation of the literal `Ω(k / (ε² log k))`
  optimality claim across arbitrarily small `ε → 0⁺` (`main.tex:611`), witnessed by
  `medianPluginEntropy` achieving failure probability `≤ exp (-k ^ (1 / 8))` in
  `O(k ^ (1 / 8) (log k)² / ε²)` samples as `ε → 0⁺`.
- `lemma6_entropy_lower`: Unconditional `Ω(k / log k)` lower bound for constant `ε ≤ 1 / 8192`
  via `momentMatching_lower_bound_engine` and `entropy_jackson_pair`.
-/

open scoped BigOperators
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Elementary helpers and Fannes–Audenaert inequality (`main.tex:580`) -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) he
    _ = 1 := Real.log_exp 1

private lemma log_le_mul_rpow {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    Real.log x ≤ a * x ^ (1 / a) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x ^ (1 / a) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (1 / a)) = (1 / a) * Real.log x := Real.log_rpow hx0 _
  have hle : (1 / a) * Real.log x ≤ x ^ (1 / a) := by linarith [Real.log_le_sub_one_of_pos hu]
  have hmul := mul_le_mul_of_nonneg_left hle ha.le
  rwa [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at hmul

private lemma rpow_ge_of_pow_two_le {k m n : ℕ} {r : ℝ}
    (hk : 2 ^ m ≤ k) (hr : 0 ≤ r) (hmn : (n : ℝ) ≤ (m : ℝ) * r) :
    (2 : ℝ) ^ n ≤ (k : ℝ) ^ r := by
  have hk_r : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk
  calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmn
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ r := Real.rpow_mul (by norm_num) (m : ℝ) r
    _ = ((2 : ℝ) ^ m) ^ r := by rw [Real.rpow_natCast]
    _ ≤ (k : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hk_r hr

private lemma sum_iid_indicator_eq_toOuterMeasure {α : Type*} [Fintype α] {N : ℕ}
    (P : PMF α) (A : (Fin N → α) → Prop) [DecidablePred A] :
    ∑ x : Fin N → α, (iid P N x).toReal * (if A x then (1 : ℝ) else 0) =
      ((iid P N).toOuterMeasure {x | A x}).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => by
    by_cases hx : A x
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [Set.indicator, hx]

/-- Natural-logarithm Shannon entropy `H_nat(P) = -∑_a P(a) log P(a)`. -/
noncomputable def natEntropy {α : Type*} [Fintype α] (P : PMF α) : ℝ :=
  ∑ a : α, Real.negMulLog (P a).toReal

theorem shannonEntropy_eq_natEntropy_div_log_two {α : Type*} [Fintype α] (P : PMF α) :
    shannonEntropy P = natEntropy P / Real.log 2 := by
  unfold natEntropy
  exact Cslib.Probability.PMF.entropy_eq_sum P

theorem binEntropy_div_log_two_eq (ε : ℝ) :
    Real.binEntropy ε / Real.log 2 =
      -(ε * Real.logb 2 ε) - (1 - ε) * Real.logb 2 (1 - ε) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]
  ring

private lemma shannonEntropy_sub_le_fannes {α : Type*} [Fintype α] (P Q : PMF α) :
    shannonEntropy Q - shannonEntropy P ≤
      ((1 / 2 : ℝ) * lpDist 1 P Q) * Real.logb 2 ((Fintype.card α : ℝ) - 1) +
        Real.binEntropy ((1 / 2 : ℝ) * lpDist 1 P Q) / Real.log 2 := by
  classical
  set ε : ℝ := (1 / 2 : ℝ) * lpDist 1 P Q with hε_def
  have hε_nn : 0 ≤ ε := mul_nonneg (by norm_num) (lpDist_nonneg 1 P Q)
  rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
  · have hlp0 : lpDist 1 P Q = 0 := by linarith
    have hPQ : P = Q := by
      ext a
      rw [lpDist_one_eq] at hlp0
      have hterm : |(P a).toReal - (Q a).toReal| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hlp0 a (Finset.mem_univ a)
      have heq : (P a).toReal = (Q a).toReal := sub_eq_zero.mp (abs_eq_zero.mp hterm)
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top P a) (PMF.apply_ne_top Q a)).mp heq
    rw [hPQ, sub_self, ← hε0, zero_mul, Real.binEntropy_zero, zero_div, add_zero]
  · -- Maximal coupling `joint : PMF (α × α)` with marginals `P`, `Q` and `Pr[z.1 ≠ z.2] = ε`.
    have hpos_sum : ∑ a : α, max ((P a).toReal - (Q a).toReal) 0 = ε ∧
        ∑ a : α, max ((Q a).toReal - (P a).toReal) 0 = ε := by
      have hadd : (∑ a : α, max ((P a).toReal - (Q a).toReal) 0) +
          (∑ a : α, max ((Q a).toReal - (P a).toReal) 0) = 2 * ε := by
        rw [← Finset.sum_add_distrib, show 2 * ε = lpDist 1 P Q by rw [hε_def]; ring, lpDist_one_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases le_total (P a).toReal (Q a).toReal with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith),
          abs_of_nonneg (by linarith)]; ring
      have hsub : (∑ a : α, max ((P a).toReal - (Q a).toReal) 0) -
          (∑ a : α, max ((Q a).toReal - (P a).toReal) 0) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ a : α, max ((P a).toReal - (Q a).toReal) 0 -
            max ((Q a).toReal - (P a).toReal) 0 = (P a).toReal - (Q a).toReal := fun a => by
          rcases le_total (P a).toReal (Q a).toReal with h | h
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, sum_toReal P, sum_toReal Q, sub_self]
      constructor <;> linarith
    let w : α × α → ℝ := fun z =>
      (if z.1 = z.2 then min (P z.1).toReal (Q z.1).toReal else 0) +
        max ((P z.1).toReal - (Q z.1).toReal) 0 * max ((Q z.2).toReal - (P z.2).toReal) 0 / ε
    have hw_nn : ∀ z, 0 ≤ w z := fun z =>
      add_nonneg (by split_ifs <;> simp [ENNReal.toReal_nonneg])
        (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hε_pos.le)
    have hw_fst : ∀ a : α, ∑ b : α, w (a, b) = (P a).toReal := fun a => by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ b : α, max ((P a).toReal - (Q a).toReal) 0 *
            max ((Q b).toReal - (P b).toReal) 0 / ε =
          max ((P a).toReal - (Q a).toReal) 0 := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hpos_sum.2,
          div_self hε_pos.ne', mul_one]
      rw [h2]
      rcases le_total (P a).toReal (Q a).toReal with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hw_snd : ∀ b : α, ∑ a : α, w (a, b) = (Q b).toReal := fun b => by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ a : α, max ((P a).toReal - (Q a).toReal) 0 *
            max ((Q b).toReal - (P b).toReal) 0 / ε =
          max ((Q b).toReal - (P b).toReal) 0 := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul, hpos_sum.1,
          mul_div_cancel_left₀ _ hε_pos.ne']
      rw [h2]
      rcases le_total (P b).toReal (Q b).toReal with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith), add_zero]
    have hw_sum : ∑ z : α × α, ENNReal.ofReal (w z) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hw_nn z, Fintype.sum_prod_type]
      simp_rw [hw_fst, sum_toReal P, ENNReal.ofReal_one]
    let joint : PMF (α × α) := PMF.ofFintype (fun z => ENNReal.ofReal (w z)) hw_sum
    have hfst : joint.map Prod.fst = P := by
      ext a; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      have hsum_eq : ∑ a' : α, ∑ b : α, (if a = a' then joint (a', b) else 0) =
          ∑ b : α, ENNReal.ofReal (w (a, b)) := by
        rw [Finset.sum_eq_single a]
        · exact Finset.sum_congr rfl fun b _ => by simp [joint]
        · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun b _ => hw_nn (a, b), hw_fst a,
        ENNReal.ofReal_toReal (PMF.apply_ne_top P a)]
    have hsnd : joint.map Prod.snd = Q := by
      ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
      have hsum_eq : ∑ b' : α, ∑ a : α, (if b = b' then joint (a, b') else 0) =
          ∑ a : α, ENNReal.ofReal (w (a, b)) := by
        rw [Finset.sum_eq_single b]
        · exact Finset.sum_congr rfl fun a _ => by simp [joint]
        · intro b' _ hb'; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ b)).elim
      rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun a _ => hw_nn (a, b), hw_snd b,
        ENNReal.ofReal_toReal (PMF.apply_ne_top Q b)]
    have hPe : (joint.toOuterMeasure {z : α × α | id z.1 ≠ z.2}).toReal = ε := by
      rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun z _ => by
        by_cases hz : z.1 ≠ z.2
        · rw [Set.indicator_of_mem hz]; exact PMF.apply_ne_top _ _
        · rw [Set.indicator_of_notMem hz]; exact ENNReal.zero_ne_top)]
      have hdiag : ∑ z : α × α, (if z.1 = z.2 then w z else 0) = 1 - ε := by
        rw [Fintype.sum_prod_type]
        have hrow : ∀ a : α, ∑ b : α, (if a = b then w (a, b) else 0) =
            (P a).toReal - max ((P a).toReal - (Q a).toReal) 0 := fun a => by
          rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte, w]
          have hzero : max ((P a).toReal - (Q a).toReal) 0 *
              max ((Q a).toReal - (P a).toReal) 0 = 0 := by
            rcases le_total (P a).toReal (Q a).toReal with h | h
            · rw [max_eq_right (by linarith), zero_mul]
            · have hq0 : max ((Q a).toReal - (P a).toReal) 0 = 0 := max_eq_right (by linarith)
              rw [hq0, mul_zero]
          rw [hzero, zero_div, add_zero]
          rcases le_total (P a).toReal (Q a).toReal with h | h
          · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [min_eq_right h, max_eq_left (by linarith)]; ring
        simp_rw [hrow, Finset.sum_sub_distrib, sum_toReal P, hpos_sum.1]
      have htot : ∑ z : α × α, w z = 1 := by
        rw [Fintype.sum_prod_type]; simp_rw [hw_fst, sum_toReal P]
      have hsplit : ∑ z : α × α, (Set.indicator {z : α × α | id z.1 ≠ z.2} joint z).toReal =
          ∑ z : α × α, (w z - if z.1 = z.2 then w z else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z.1 = z.2
        · simp [Set.indicator, hz]
        · simp [Set.indicator, hz, joint, ENNReal.toReal_ofReal (hw_nn z)]
      rw [hsplit, Finset.sum_sub_distrib, htot, hdiag]; ring
    have hfano := Cslib.Probability.PMF.conditionalEntropy_le_binEntropy_add_mul_logb joint id
    rw [hPe] at hfano
    have hsub_le : shannonEntropy Q - shannonEntropy P ≤ conditionalEntropy joint := by
      rw [show shannonEntropy Q = entropy (joint.map Prod.snd) by rw [hsnd],
        show shannonEntropy P = entropy (joint.map Prod.fst) by rw [hfst]]
      unfold conditionalEntropy
      linarith [Cslib.Probability.PMF.entropy_map_le joint Prod.snd]
    linarith

/-- **Fannes–Audenaert Inequality (`main.tex:580`)** for arbitrary finite distributions `P, Q`:
`|H(P) - H(Q)| ≤ TV(P, Q) log₂(|α| - 1) + h_bin(TV(P, Q))` where `TV(P, Q) = (1/2) ‖P - Q‖₁`. -/
theorem abs_shannonEntropy_sub_le {α : Type*} [Fintype α] (P Q : PMF α) :
    |shannonEntropy P - shannonEntropy Q| ≤
      ((1 / 2 : ℝ) * lpDist 1 P Q) * Real.logb 2 ((Fintype.card α : ℝ) - 1) +
        Real.binEntropy ((1 / 2 : ℝ) * lpDist 1 P Q) / Real.log 2 := by
  rw [abs_le]
  have h1 := shannonEntropy_sub_le_fannes Q P
  have h2 := shannonEntropy_sub_le_fannes P Q
  rw [lpDist_comm 1 Q P] at h1
  constructor <;> linarith

/-- **Fannes–Audenaert Inequality for `n`-Qubit Pauli Channels (`main.tex:580`)**:
`|H(P̂) - H(P)| ≤ ε log₂(4^n - 1) + h_bin(ε)` for `ε = TV(P̂, P) = (1 / 2) ‖P̂ - P‖₁`. -/
theorem fannes_audenaert_pauli {n : ℕ} (P Phat : PMF (Fin n → Fin 4)) :
    |shannonEntropy Phat - shannonEntropy P| ≤
      ((1 / 2 : ℝ) * lpDist 1 Phat P) * Real.logb 2 ((4 : ℝ) ^ n - 1) +
        Real.binEntropy ((1 / 2 : ℝ) * lpDist 1 Phat P) / Real.log 2 := by
  have h := abs_shannonEntropy_sub_le Phat P
  have hcard : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rwa [hcard] at h

/-! ### Part 2: Plug-in entropy estimator, KL decomposition, and median-of-means booster -/

/-- Empirical plug-in natural-logarithm entropy on `N` i.i.d. samples. -/
noncomputable def pluginEntropyNat {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (x : Fin N → α) : ℝ :=
  ∑ a : α, Real.negMulLog ((occurrenceCount x a : ℝ) / (N : ℝ))

/-- Median-of-means plug-in base-2 entropy estimator on `N` samples using `B` disjoint blocks of
size `N₀` (`B * N₀ ≤ N`). -/
noncomputable def medianPluginEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (N₀ B N : ℕ) (hBN : B * N₀ ≤ N) (x : Fin N → α) : ℝ :=
  medianFin fun b : Fin B =>
    pluginEntropyNat (fun j : Fin N₀ =>
      x ⟨b.1 * N₀ + j.1, by
        have hb : b.1 + 1 ≤ B := b.2
        have h1 : (b.1 + 1) * N₀ ≤ B * N₀ := Nat.mul_le_mul_right N₀ hb
        have h2 : b.1 * N₀ + j.1 < (b.1 + 1) * N₀ := by rw [Nat.succ_mul]; omega
        omega⟩) / Real.log 2

private lemma sum_occurrenceCount_eq {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (x : Fin N → α) :
    ∑ a : α, (occurrenceCount x a : ℝ) = (N : ℝ) := by
  simp_rw [occurrenceCount_eq_sum]; rw [Finset.sum_comm]
  have hrow : ∀ i : Fin N, ∑ a : α, (if x i = a then (1 : ℝ) else 0) = 1 := fun i => by
    rw [Finset.sum_ite_eq]; simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_fn_sample_eq_sum_occurrenceCount {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (x : Fin N → α) (g : α → ℝ) :
    ∑ i : Fin N, g (x i) = ∑ a : α, (occurrenceCount x a : ℝ) * g a := by
  have hpt : ∀ a : α, (occurrenceCount x a : ℝ) * g a =
      ∑ i : Fin N, (if x i = a then g a else 0) := fun a => by
    rw [occurrenceCount_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  simp_rw [hpt]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp

private lemma empKL_nonneg {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF α) (x : Fin N → α) (hsupp : ∀ i : Fin N, P (x i) ≠ 0) :
    0 ≤ ∑ a : α, ((occurrenceCount x a : ℝ) / (N : ℝ)) *
      Real.log (((occurrenceCount x a : ℝ) / (N : ℝ)) / (P a).toReal) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ a : α,
      ((occurrenceCount x a : ℝ) / (N : ℝ)) - (P a).toReal ≤
        ((occurrenceCount x a : ℝ) / (N : ℝ)) *
          Real.log (((occurrenceCount x a : ℝ) / (N : ℝ)) / (P a).toReal) := fun a => by
    by_cases hc : occurrenceCount x a = 0
    · simp only [hc, Nat.cast_zero, zero_div, zero_mul, zero_sub]
      linarith [ENNReal.toReal_nonneg (a := P a)]
    · have hq_pos : 0 < (occurrenceCount x a : ℝ) / (N : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) hN_pos
      have hpa_ne : P a ≠ 0 := by
        by_contra h0; apply hc
        have hz : (occurrenceCount x a : ℝ) = 0 := by
          rw [occurrenceCount_eq_sum]
          exact Finset.sum_eq_zero fun i _ => by
            have hne : x i ≠ a := fun heq => hsupp i (heq ▸ h0); simp [hne]
        exact_mod_cast hz
      have hp_pos : 0 < (P a).toReal := ENNReal.toReal_pos hpa_ne (PMF.apply_ne_top P a)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
      rw [show Real.log (((occurrenceCount x a : ℝ) / (N : ℝ)) / (P a).toReal) =
          -Real.log ((P a).toReal / ((occurrenceCount x a : ℝ) / (N : ℝ))) by
        rw [← Real.log_inv, inv_div]]
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hq_pos.le
      have hcancel : ((occurrenceCount x a : ℝ) / (N : ℝ)) *
          -((P a).toReal / ((occurrenceCount x a : ℝ) / (N : ℝ)) - 1) =
          ((occurrenceCount x a : ℝ) / (N : ℝ)) - (P a).toReal := by
        field_simp [hq_pos.ne']; ring
      linarith
  calc (0 : ℝ) = ∑ a : α, (((occurrenceCount x a : ℝ) / (N : ℝ)) - (P a).toReal) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_occurrenceCount_eq,
          div_self hN_pos.ne', sum_toReal P, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun a _ => hpt a

private lemma binomialProb_second_central {N : ℕ} (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2 =
      (N : ℝ) * p * (1 - p) := by
  have hdesc2 : ∀ n : ℕ, (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n => by
    rcases n with _ | n
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  have h2 := binomialProb_sum_descFactorial N 2 p
  simp_rw [hdesc2] at h2
  have hsq : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2 =
      (∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1))) +
        (1 - 2 * (N : ℝ) * p) * (∑ r ∈ Finset.range (N + 1), binomialProb N r p * (r : ℝ)) +
        ((N : ℝ) * p) ^ 2 * (∑ r ∈ Finset.range (N + 1), binomialProb N r p) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsq, h2, binomialProb_mean, sum_binomialProb_eq_one]; ring

private lemma sum_iid_empKL_le {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (P : PMF α) :
    ∑ x : Fin N → α, (iid P N x).toReal *
        (∑ a : α, ((occurrenceCount x a : ℝ) / (N : ℝ)) *
          Real.log (((occurrenceCount x a : ℝ) / (N : ℝ)) / (P a).toReal)) ≤
      (Fintype.card α : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ a : α, ∑ x : Fin N → α, (iid P N x).toReal *
          (((occurrenceCount x a : ℝ) / (N : ℝ)) *
            Real.log (((occurrenceCount x a : ℝ) / (N : ℝ)) / (P a).toReal))
      ≤ ∑ _a : α, (1 / (N : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [sum_iid_mul_fn_occurrenceCount P a N (fun r =>
          ((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / (P a).toReal))]
        by_cases hpa : P a = 0
        · simp only [hpa, ENNReal.toReal_zero, div_zero, Real.log_zero, mul_zero,
            Finset.sum_const_zero]
          positivity
        · have hp_pos : 0 < (P a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top P a)
          have hp1 : (P a).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a)
          have hpt : ∀ r : ℕ,
              ((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / (P a).toReal) ≤
                (((r : ℝ) / (N : ℝ) - (P a).toReal) ^ 2 / (P a).toReal) +
                  ((r : ℝ) / (N : ℝ) - (P a).toReal) := fun r => by
            rcases Nat.eq_zero_or_pos r with rfl | hr
            · simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub, neg_sq]
              rw [sq, mul_div_cancel_right₀ _ hp_pos.ne', add_neg_cancel]
            · have hq_pos : 0 < (r : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hr) hN_pos
              have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
              have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
              have halg : ((r : ℝ) / (N : ℝ)) * (((r : ℝ) / (N : ℝ)) / (P a).toReal - 1) =
                  (((r : ℝ) / (N : ℝ) - (P a).toReal) ^ 2 / (P a).toReal) +
                    ((r : ℝ) / (N : ℝ) - (P a).toReal) := by
                field_simp [hp_pos.ne']; ring
              linarith
          have hle := Finset.sum_le_sum (s := Finset.range (N + 1)) fun r _ =>
            mul_le_mul_of_nonneg_left (hpt r) (binomialProb_nonneg N r hp_pos.le hp1)
          have hsum_rhs : ∑ r ∈ Finset.range (N + 1), binomialProb N r (P a).toReal *
                ((((r : ℝ) / (N : ℝ) - (P a).toReal) ^ 2 / (P a).toReal) +
                  ((r : ℝ) / (N : ℝ) - (P a).toReal)) =
              (1 - (P a).toReal) / (N : ℝ) := by
            have h1 : ∀ r : ℕ, binomialProb N r (P a).toReal *
                  ((((r : ℝ) / (N : ℝ) - (P a).toReal) ^ 2 / (P a).toReal) +
                    ((r : ℝ) / (N : ℝ) - (P a).toReal)) =
                (1 / ((N : ℝ) ^ 2 * (P a).toReal)) *
                    (binomialProb N r (P a).toReal * ((r : ℝ) - (N : ℝ) * (P a).toReal) ^ 2) +
                  (1 / (N : ℝ)) * (binomialProb N r (P a).toReal * (r : ℝ)) -
                  (P a).toReal * binomialProb N r (P a).toReal := fun r => by
              field_simp [hN_pos.ne', hp_pos.ne']; ring
            simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              binomialProb_second_central, binomialProb_mean, sum_binomialProb_eq_one]
            field_simp [hN_pos.ne', hp_pos.ne']; ring
          refine hle.trans (hsum_rhs.le.trans ?_)
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    _ = (Fintype.card α : ℝ) / (N : ℝ) := by simp [div_eq_mul_inv]

private lemma sum_p_mul_log_sq_le {α : Type*} [Fintype α] [Nonempty α] (P : PMF α) :
    ∑ a : α, (P a).toReal * (Real.log (P a).toReal) ^ 2 ≤
      4 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 16 := by
  have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ge1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hlogk_nn : 0 ≤ Real.log (Fintype.card α : ℝ) := Real.log_nonneg hk_ge1
  have hpt : ∀ a : α, (P a).toReal * (Real.log (P a).toReal) ^ 2 ≤
      (P a).toReal * (4 * (Real.log (Fintype.card α : ℝ)) ^ 2) +
        16 / (Fintype.card α : ℝ) := fun a => by
    by_cases hpa : P a = 0
    · simp only [hpa, ENNReal.toReal_zero, Real.log_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      positivity
    · have hp_pos : 0 < (P a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top P a)
      have hp1 : (P a).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a)
      have hlog_np : Real.log (P a).toReal ≤ 0 := Real.log_nonpos hp_pos.le hp1
      by_cases hbig : ((Fintype.card α : ℝ) ^ 2)⁻¹ ≤ (P a).toReal
      · have hneg_log : -Real.log (P a).toReal ≤ 2 * Real.log (Fintype.card α : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hbig
          rw [Real.log_inv, Real.log_pow] at h1; push_cast at h1; linarith
        have hsq : (Real.log (P a).toReal) ^ 2 ≤ 4 * (Real.log (Fintype.card α : ℝ)) ^ 2 := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq hp_pos.le
        have hpos16 : (0 : ℝ) ≤ 16 / (Fintype.card α : ℝ) := by positivity
        linarith
      · push Not at hbig
        have hinv_ge1 : 1 ≤ ((P a).toReal)⁻¹ := (one_le_inv₀ hp_pos).mpr hp1
        have hlog_inv : -Real.log (P a).toReal ≤ 4 * ((P a).toReal)⁻¹ ^ (1 / 4 : ℝ) := by
          have h := log_le_mul_rpow hinv_ge1 (a := 4) (by norm_num)
          rwa [Real.log_inv] at h
        have hsq : (Real.log (P a).toReal) ^ 2 ≤ 16 * ((P a).toReal)⁻¹ ^ (1 / 2 : ℝ) := by
          have hrp : (((P a).toReal)⁻¹ ^ (1 / 4 : ℝ)) ^ (2 : ℕ) =
            ((P a).toReal)⁻¹ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have h1 : (-Real.log (P a).toReal) ^ 2 ≤ (4 * ((P a).toReal)⁻¹ ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlog_inv 2
          rw [neg_sq, mul_pow, hrp] at h1; linarith
        have hprod : (P a).toReal * (((P a).toReal)⁻¹ ^ (1 / 2 : ℝ)) =
            (P a).toReal ^ (1 / 2 : ℝ) := by
          calc (P a).toReal * (((P a).toReal)⁻¹ ^ (1 / 2 : ℝ))
              = (P a).toReal ^ (1 : ℝ) * (P a).toReal ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_one, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
            _ = (P a).toReal ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
        have hrp_le : (P a).toReal ^ (1 / 2 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := by
          calc (P a).toReal ^ (1 / 2 : ℝ)
              ≤ (((Fintype.card α : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hp_pos.le hbig.le (by norm_num)
            _ = (((Fintype.card α : ℝ)⁻¹) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by rw [inv_pow]
            _ = (Fintype.card α : ℝ)⁻¹ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h16 : (P a).toReal * (Real.log (P a).toReal) ^ 2 ≤ 16 / (Fintype.card α : ℝ) := by
          calc (P a).toReal * (Real.log (P a).toReal) ^ 2
              ≤ (P a).toReal * (16 * ((P a).toReal)⁻¹ ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsq hp_pos.le
            _ = 16 * ((P a).toReal * ((P a).toReal)⁻¹ ^ (1 / 2 : ℝ)) := by ring
            _ = 16 * (P a).toReal ^ (1 / 2 : ℝ) := by rw [hprod]
            _ ≤ 16 * (Fintype.card α : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrp_le (by norm_num)
            _ = 16 / (Fintype.card α : ℝ) := by rw [div_eq_mul_inv]
        have hnn : 0 ≤ (P a).toReal * (4 * (Real.log (Fintype.card α : ℝ)) ^ 2) := by positivity
        linarith
  calc ∑ a : α, (P a).toReal * (Real.log (P a).toReal) ^ 2
      ≤ ∑ a : α, ((P a).toReal * (4 * (Real.log (Fintype.card α : ℝ)) ^ 2) +
          16 / (Fintype.card α : ℝ)) := Finset.sum_le_sum fun a _ => hpt a
    _ = 4 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 16 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal P, one_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        field_simp [hk_pos.ne']

private lemma sum_iid_sum_sq_eq {α : Type*} [Fintype α] {N : ℕ} (P : PMF α) (f : α → ℝ)
    (hmean : ∑ a : α, (P a).toReal * f a = 0) :
    ∑ x : Fin N → α, (iid P N x).toReal * (∑ i : Fin N, f (x i)) ^ 2 =
      (N : ℝ) * ∑ a : α, (P a).toReal * (f a) ^ 2 := by
  have hsq : ∀ x : Fin N → α, (∑ i : Fin N, f (x i)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, f (x i) * f (x j) := fun x => by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hrew : ∑ x : Fin N → α, (iid P N x).toReal * (∑ i : Fin N, f (x i)) ^ 2 =
      ∑ x : Fin N → α, ∑ i : Fin N, ∑ j : Fin N, (iid P N x).toReal * (f (x i) * f (x j)) :=
    Finset.sum_congr rfl fun x _ => by
      rw [hsq x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ i : Fin N,
      ∑ x : Fin N → α, ∑ j : Fin N, (iid P N x).toReal * (f (x i) * f (x j)) =
        ∑ a : α, (P a).toReal * (f a) ^ 2 := fun i => by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp_rw [← sq]
      rw [iid_eq_pi]
      exact sum_pi_mul_eval (fun _ : Fin N => P) i (fun a => (f a) ^ 2)
    · intro j _ hji
      -- Factor out coordinates `i` and `j` via `pi` independence (`j ≠ i`).
      let g : α → ℝ := fun a => (P a).toReal * f a
      have hfactor : ∀ x : Fin N → α,
          (iid P N x).toReal * (f (x i) * f (x j)) =
            (∏ l ∈ (Finset.univ.erase i).erase j, (P (x l)).toReal) *
              (g (x i) * g (x j)) := fun x => by
        rw [iid_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        simp only [g]; ring
      simp_rw [hfactor]
      have hterm : ∑ x : Fin N → α,
            (∏ l ∈ (Finset.univ.erase i).erase j, (P (x l)).toReal) * (g (x i) * g (x j)) =
          ∏ l : Fin N, ∑ a : α, (if l = i ∨ l = j then g a else (P a).toReal) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        simp only [true_or, or_true, ↓reduceIte]
        have hrest : ∏ l ∈ (Finset.univ.erase i).erase j,
              (if l = i ∨ l = j then g (x l) else (P (x l)).toReal) =
            ∏ l ∈ (Finset.univ.erase i).erase j, (P (x l)).toReal :=
          Finset.prod_congr rfl fun l hl => by
            have hne1 : l ≠ j := Finset.ne_of_mem_erase hl
            have hne2 : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
            simp [hne1, hne2]
        rw [hrest]; ring
      rw [hterm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [g] using hmean)
    · intro h; exact (h (Finset.mem_univ i)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Single-block plug-in base-2 entropy failure probability is at most `1 / 4` once
`N₀ ≥ (512 (log |α|)² + 2048) / ε² + 32 |α| / ε`. -/
theorem pluginEntropy_failure_le_quarter {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {N₀ : ℕ} {ε : ℝ} (hε : 0 < ε) (P : PMF α)
    (hN₀ : (512 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 2048) / ε ^ 2 +
        32 * (Fintype.card α : ℝ) / ε ≤ (N₀ : ℝ)) :
    ∑ x : Fin N₀ → α, (iid P N₀ x).toReal *
        (if ε ≤ |pluginEntropyNat x / Real.log 2 - shannonEntropy P| then (1 : ℝ) else 0) ≤
      1 / 4 := by
  have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
    have : 0 < 32 * (Fintype.card α : ℝ) / ε := by positivity
    have : 0 ≤ (512 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 2048) / ε ^ 2 := by positivity
    linarith
  have hN₀_ge1 : 1 ≤ N₀ := Nat.cast_pos.mp hN₀_pos
  let g : α → ℝ := fun a => -Real.log (P a).toReal
  let empS : (Fin N₀ → α) → ℝ := fun x => (1 / (N₀ : ℝ)) * ∑ i : Fin N₀, g (x i)
  let empKL : (Fin N₀ → α) → ℝ := fun x =>
    ∑ a : α, ((occurrenceCount x a : ℝ) / (N₀ : ℝ)) *
      Real.log (((occurrenceCount x a : ℝ) / (N₀ : ℝ)) / (P a).toReal)
  have hdecomp : ∀ x : Fin N₀ → α, (iid P N₀ x).toReal ≠ 0 →
      natEntropy P - pluginEntropyNat x = (natEntropy P - empS x) + empKL x := fun x hx => by
    have hsupp : ∀ i : Fin N₀, P (x i) ≠ 0 := fun i h0 => hx (by
      have hiid : iid P N₀ x = 0 := by
        rw [iid_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [hiid])
    suffices h : empS x - pluginEntropyNat x = empKL x by linarith
    dsimp only [empS, empKL, pluginEntropyNat]
    rw [sum_fn_sample_eq_sum_occurrenceCount, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : occurrenceCount x a = 0
    · simp [hc, Real.negMulLog]
    · have hq_pos : 0 < (occurrenceCount x a : ℝ) / (N₀ : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) hN₀_pos
      have hpa : P a ≠ 0 := by
        by_contra h0; apply hc
        have hz : (occurrenceCount x a : ℝ) = 0 := by
          rw [occurrenceCount_eq_sum]
          exact Finset.sum_eq_zero fun i _ => by
            have : x i ≠ a := fun heq => hsupp i (heq ▸ h0); simp [this]
        exact_mod_cast hz
      have hp_pos : 0 < (P a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top P a)
      rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.negMulLog]
      dsimp only [g]; ring
  have hsplit_ind : ∀ x : Fin N₀ → α,
      (iid P N₀ x).toReal *
          (if ε ≤ |pluginEntropyNat x / Real.log 2 - shannonEntropy P| then (1 : ℝ) else 0) ≤
        (iid P N₀ x).toReal * ((16 / ε ^ 2) * (empS x - natEntropy P) ^ 2) +
        (iid P N₀ x).toReal * ((4 / ε) * empKL x) := fun x => by
    by_cases hx : (iid P N₀ x).toReal = 0
    · rw [hx, zero_mul, zero_mul, zero_mul, add_zero]
    · have hsupp : ∀ i : Fin N₀, P (x i) ≠ 0 := fun i h0 => hx (by
        have hiid : iid P N₀ x = 0 := by
          rw [iid_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        simp [hiid])
      have hkl_nn : 0 ≤ empKL x := empKL_nonneg hN₀_ge1 P x hsupp
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with hfail
      · have hnat_ge : ε / 2 ≤ |natEntropy P - pluginEntropyNat x| := by
          rw [shannonEntropy_eq_natEntropy_div_log_two, ← sub_div, abs_div,
            abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
            le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), abs_sub_comm] at hfail
          nlinarith [half_le_log_two]
        have htri : |natEntropy P - pluginEntropyNat x| ≤ |empS x - natEntropy P| + empKL x := by
          rw [hdecomp x hx]
          have := abs_add_le (natEntropy P - empS x) (empKL x)
          rw [abs_sub_comm, abs_of_nonneg hkl_nn] at this
          exact this
        by_cases h1 : ε / 4 ≤ |empS x - natEntropy P|
        · have hsq : 1 ≤ (16 / ε ^ 2) * (empS x - natEntropy P) ^ 2 := by
            have h1sq : (ε / 4) ^ 2 ≤ (empS x - natEntropy P) ^ 2 := by
              rw [← sq_abs (empS x - natEntropy P)]
              exact pow_le_pow_left₀ (by positivity) h1 2
            have hmul := mul_le_mul_of_nonneg_left h1sq (by positivity : 0 ≤ 16 / ε ^ 2)
            have h1eq : (16 / ε ^ 2) * (ε / 4) ^ 2 = 1 := by field_simp [hε.ne']; ring
            linarith
          have hnn2 : 0 ≤ (4 / ε) * empKL x := by positivity
          linarith
        · have h2 : ε / 4 ≤ empKL x := by linarith
          have hkl1 : 1 ≤ (4 / ε) * empKL x := by
            have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 / ε)
            have h1eq : (4 / ε) * (ε / 4) = 1 := by field_simp [hε.ne']
            linarith
          have hnn1 : 0 ≤ (16 / ε ^ 2) * (empS x - natEntropy P) ^ 2 := by positivity
          linarith
      · positivity
  have hsum_le :
      ∑ x : Fin N₀ → α, (iid P N₀ x).toReal *
          (if ε ≤ |pluginEntropyNat x / Real.log 2 - shannonEntropy P| then (1 : ℝ) else 0) ≤
      (16 / ε ^ 2) * (∑ x : Fin N₀ → α, (iid P N₀ x).toReal * (empS x - natEntropy P) ^ 2) +
      (4 / ε) * (∑ x : Fin N₀ → α, (iid P N₀ x).toReal * empKL x) := by
    calc ∑ x : Fin N₀ → α, (iid P N₀ x).toReal *
            (if ε ≤ |pluginEntropyNat x / Real.log 2 - shannonEntropy P| then (1 : ℝ) else 0)
        ≤ ∑ x : Fin N₀ → α, ((iid P N₀ x).toReal * ((16 / ε ^ 2) * (empS x - natEntropy P) ^ 2) +
            (iid P N₀ x).toReal * ((4 / ε) * empKL x)) :=
          Finset.sum_le_sum fun x _ => hsplit_ind x
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
  have hvar : ∑ x : Fin N₀ → α, (iid P N₀ x).toReal * (empS x - natEntropy P) ^ 2 ≤
      (4 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 16) / (N₀ : ℝ) := by
    let f : α → ℝ := fun a => g a - natEntropy P
    have hmean_f : ∑ a : α, (P a).toReal * f a = 0 := by
      simp_rw [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal P, one_mul]
      have hH : ∑ a : α, (P a).toReal * g a = natEntropy P := by
        unfold natEntropy; refine Finset.sum_congr rfl fun a _ => ?_
        simp only [g, Real.negMulLog]; ring
      rw [hH, sub_self]
    have hrew : ∀ x : Fin N₀ → α, (empS x - natEntropy P) ^ 2 =
        (1 / (N₀ : ℝ) ^ 2) * (∑ i : Fin N₀, f (x i)) ^ 2 := fun x => by
      have h1 : empS x - natEntropy P = (1 / (N₀ : ℝ)) * ∑ i : Fin N₀, f (x i) := by
        dsimp only [empS, f]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hN₀_pos.ne']
      rw [h1, mul_pow, one_div_pow]
    simp_rw [hrew, show ∀ x, (iid P N₀ x).toReal *
        ((1 / (N₀ : ℝ) ^ 2) * (∑ i : Fin N₀, f (x i)) ^ 2) =
        (1 / (N₀ : ℝ) ^ 2) * ((iid P N₀ x).toReal * (∑ i : Fin N₀, f (x i)) ^ 2) from fun _ => by
      ring, ← Finset.mul_sum, sum_iid_sum_sq_eq P f hmean_f]
    have hvar_le : ∑ a : α, (P a).toReal * (f a) ^ 2 ≤
        ∑ a : α, (P a).toReal * (Real.log (P a).toReal) ^ 2 := by
      have hexp : ∑ a : α, (P a).toReal * (f a) ^ 2 =
          (∑ a : α, (P a).toReal * (Real.log (P a).toReal) ^ 2) - (natEntropy P) ^ 2 := by
        have hH : ∑ a : α, (P a).toReal * g a = natEntropy P := by
          unfold natEntropy; refine Finset.sum_congr rfl fun a _ => ?_
          simp only [g, Real.negMulLog]; ring
        have hpt : ∀ a : α, (P a).toReal * (f a) ^ 2 =
            (P a).toReal * (Real.log (P a).toReal) ^ 2 -
              2 * natEntropy P * ((P a).toReal * g a) +
              (natEntropy P) ^ 2 * (P a).toReal := fun a => by
          simp only [f, g]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hH, sum_toReal P]
        ring
      rw [hexp]; linarith [sq_nonneg (natEntropy P)]
    calc (1 / (N₀ : ℝ) ^ 2) * ((N₀ : ℝ) * ∑ a : α, (P a).toReal * (f a) ^ 2)
        = (∑ a : α, (P a).toReal * (f a) ^ 2) / (N₀ : ℝ) := by field_simp [hN₀_pos.ne']
      _ ≤ (4 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 16) / (N₀ : ℝ) :=
          div_le_div_of_nonneg_right (hvar_le.trans (sum_p_mul_log_sq_le P)) hN₀_pos.le
  have hkl_le := sum_iid_empKL_le hN₀_ge1 P
  have hterm1 : (16 / ε ^ 2) * ((4 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 16) / (N₀ : ℝ)) ≤
      1 / 8 := by
    have h1 : (512 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 2048) / ε ^ 2 ≤ (N₀ : ℝ) := by
      have : 0 ≤ 32 * (Fintype.card α : ℝ) / ε := by positivity
      linarith
    rw [show (16 / ε ^ 2) * ((4 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 16) / (N₀ : ℝ)) =
        (64 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 256) / (ε ^ 2 * (N₀ : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
    linarith
  have hterm2 : (4 / ε) * ((Fintype.card α : ℝ) / (N₀ : ℝ)) ≤ 1 / 8 := by
    have h2 : 32 * (Fintype.card α : ℝ) / ε ≤ (N₀ : ℝ) := by
      have : 0 ≤ (512 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 2048) / ε ^ 2 := by positivity
      linarith
    rw [show (4 / ε) * ((Fintype.card α : ℝ) / (N₀ : ℝ)) =
        (4 * (Fintype.card α : ℝ)) / (ε * (N₀ : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hε).mp h2
    linarith
  have h1 := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 16 / ε ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hkl_le (by positivity : 0 ≤ 4 / ε)
  linarith

private lemma sum_iid_block_eq_sum_pi {α : Type*} [Fintype α]
    (P : PMF α) (N₀ B N : ℕ) (hN₀ : 0 < N₀) (hBN : B * N₀ ≤ N)
    (G : (Fin B → Fin N₀ → α) → ℝ) :
    ∑ x : Fin N → α, (iid P N x).toReal *
        G (fun b j => x ⟨b.1 * N₀ + j.1, by
          have hb : b.1 + 1 ≤ B := b.2
          have h1 : (b.1 + 1) * N₀ ≤ B * N₀ := Nat.mul_le_mul_right N₀ hb
          have h2 : b.1 * N₀ + j.1 < (b.1 + 1) * N₀ := by rw [Nat.succ_mul]; omega
          omega⟩) =
      ∑ z : Fin B → Fin N₀ → α, (pi (fun _ : Fin B => iid P N₀) z).toReal * G z := by
  let e : Fin (B * N₀) ⊕ Fin (N - B * N₀) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega : B * N₀ + (N - B * N₀) = N))
  let eProd : Fin B × Fin N₀ ≃ Fin (B * N₀) :=
    { toFun := fun p => ⟨p.1.1 * N₀ + p.2.1, by
        have h1 : (p.1.1 + 1) * N₀ ≤ B * N₀ := Nat.mul_le_mul_right N₀ p.1.2
        have h2 : p.1.1 * N₀ + p.2.1 < (p.1.1 + 1) * N₀ := by rw [Nat.succ_mul]; omega
        omega⟩
      invFun := fun idx => (⟨idx.1 / N₀, (Nat.div_lt_iff_lt_mul hN₀).mpr idx.2⟩,
        ⟨idx.1 % N₀, Nat.mod_lt _ hN₀⟩)
      left_inv := fun ⟨b, j⟩ => by
        ext
        · dsimp only
          rw [mul_comm b.1 N₀, Nat.mul_add_div hN₀, Nat.div_eq_of_lt j.2, add_zero]
        · dsimp only
          rw [mul_comm b.1 N₀, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx => by
        apply Fin.ext; dsimp only
        rw [mul_comm]; exact Nat.div_add_mod idx.1 N₀ }
  let φ : (Fin N → α) → (Fin B → Fin N₀ → α) := fun x b j =>
    x ⟨b.1 * N₀ + j.1, by
      have hb : b.1 + 1 ≤ B := b.2
      have h1 : (b.1 + 1) * N₀ ≤ B * N₀ := Nat.mul_le_mul_right N₀ hb
      have h2 : b.1 * N₀ + j.1 < (b.1 + 1) * N₀ := by rw [Nat.succ_mul]; omega
      omega⟩
  let eqv : ((Fin B → Fin N₀ → α) × (Fin (N - B * N₀) → α)) ≃ (Fin N → α) :=
    { toFun := fun p i =>
        match e.symm i with
        | Sum.inl idx => p.1 (eProd.symm idx).1 (eProd.symm idx).2
        | Sum.inr idx => p.2 idx
      invFun := fun x => (φ x, fun r => x (e (Sum.inr r)))
      left_inv := fun ⟨z, y⟩ => by
        ext b j
        · simp only [φ]
          have hidx : e.symm ⟨b.1 * N₀ + j.1, by
              have hb : b.1 + 1 ≤ B := b.2
              have h1 : (b.1 + 1) * N₀ ≤ B * N₀ := Nat.mul_le_mul_right N₀ hb
              have h2 : b.1 * N₀ + j.1 < (b.1 + 1) * N₀ := by rw [Nat.succ_mul]; omega
              omega⟩ = Sum.inl (eProd (b, j)) := by
            apply e.injective
            rw [Equiv.apply_symm_apply]
            apply Fin.ext
            simp only [e, eProd, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
              Fin.val_cast, Fin.val_castAdd, Equiv.coe_fn_mk]
          rw [hidx]; simp
        · simp
      right_inv := fun x => by
        ext i
        dsimp only
        cases h : e.symm i with
        | inl idx =>
          simp only [φ]
          congr 1
          rw [← e.apply_symm_apply i, h]
          apply Fin.ext
          have hprod : (eProd.symm idx).1.1 * N₀ + (eProd.symm idx).2.1 = idx.1 :=
            congrArg Fin.val (eProd.apply_symm_apply idx)
          simpa [e, finSumFinEquiv_apply_left] using hprod
        | inr idx =>
          rw [← e.apply_symm_apply i, h] }
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hφ : ∀ y : Fin (N - B * N₀) → α, φ (eqv (z, y)) = z := fun y => by
    have := congrArg Prod.fst (eqv.left_inv (z, y))
    simpa [eqv] using this
  have hwt : ∀ y : Fin (N - B * N₀) → α,
      (iid P N (eqv (z, y))).toReal =
        (pi (fun _ : Fin B => iid P N₀) z).toReal * (iid P (N - B * N₀) y).toReal := fun y => by
    rw [iid_apply, pi_apply, iid_apply, ← ENNReal.toReal_mul]
    congr 1
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · rw [← Equiv.prod_comp eProd, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [iid_apply]
      refine Finset.prod_congr rfl fun j _ => by
        simp only [eqv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    · refine Finset.prod_congr rfl fun r _ => by
        simp only [eqv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  have hterm : ∀ y : Fin (N - B * N₀) → α,
      (iid P N (eqv (z, y))).toReal * G (φ (eqv (z, y))) =
        (iid P (N - B * N₀) y).toReal * ((pi (fun _ : Fin B => iid P N₀) z).toReal * G z) :=
    fun y => by rw [hφ y, hwt y]; ring
  change ∑ y : Fin (N - B * N₀) → α, (iid P N (eqv (z, y))).toReal * G (φ (eqv (z, y))) = _
  simp_rw [hterm, ← Finset.sum_mul, sum_toReal (iid P (N - B * N₀)), one_mul]

/-- **Median-of-Means Plug-In Entropy Bound**: for `B ≥ 1`, `B * N₀ ≤ N`, and
`N₀ ≥ (512 (log |α|)² + 2048) / ε² + 32 |α| / ε`, `medianPluginEntropy N₀ B N hBN` is an
`(ε, exp (-B / 8))`-entropy estimator on `α`. -/
theorem medianPluginEntropy_failure_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {N₀ B N : ℕ} (hB : 1 ≤ B) (hBN : B * N₀ ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hN₀ : (512 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 2048) / ε ^ 2 +
        32 * (Fintype.card α : ℝ) / ε ≤ (N₀ : ℝ)) :
    IsEntropyEstimator (medianPluginEntropy (α := α) N₀ B N hBN) ε (Real.exp (-(B : ℝ) / 8)) := by
  classical
  rw [isEntropyEstimator_iff]
  intro P
  rw [← sum_iid_indicator_eq_toOuterMeasure]
  have hN₀_pos : 0 < N₀ := by
    have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos : (0 : ℝ) < (N₀ : ℝ) := by
      have : 0 < 32 * (Fintype.card α : ℝ) / ε := by positivity
      have : 0 ≤ (512 * (Real.log (Fintype.card α : ℝ)) ^ 2 + 2048) / ε ^ 2 := by positivity
      linarith
    exact Nat.cast_pos.mp hpos
  have hrew : ∑ x : Fin N → α, (iid P N x).toReal *
        (if ε ≤ |medianPluginEntropy N₀ B N hBN x - shannonEntropy P| then (1 : ℝ) else 0) =
      ∑ z : Fin B → Fin N₀ → α, (pi (fun _ : Fin B => iid P N₀) z).toReal *
        (if ε ≤ |medianFin (fun b => pluginEntropyNat (z b) / Real.log 2) - shannonEntropy P|
          then (1 : ℝ) else 0) :=
    sum_iid_block_eq_sum_pi P N₀ B N hN₀_pos hBN (fun z =>
      if ε ≤ |medianFin (fun b => pluginEntropyNat (z b) / Real.log 2) - shannonEntropy P|
        then (1 : ℝ) else 0)
  rw [hrew]
  exact medianOfMeans_failure_le P N₀ B hB (fun x => pluginEntropyNat x / Real.log 2)
    (shannonEntropy P) ε (pluginEntropy_failure_le_quarter hε P hN₀)

/-! ### Part 3: Public small-`ε` disproof for literal `Ω(k / (ε² log k))` (`main.tex:611`) -/

/-- **Public Refutation of Literal `Ω(k / (ε² log k))` Optimality for Entropy Estimation
(`main.tex:611`)**:
In the small-`ε` regime (`ε → 0⁺`), the literal `Ω(k / (ε² log k))` lower bound stated in Lemma 6
fails because `medianPluginEntropy` achieves failure probability `≤ exp (-k ^ (1 / 8))` using only
`O(k ^ (1 / 8) (log k)² / ε²)` samples as `ε → 0⁺`, beating `c * k / (ε² log k)` for large `k`. -/
theorem disproof_entropy_literal_inv_eps_sq :
    ¬ (∃ (k₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ,
        (∃ E : (Fin N → Fin k) → ℝ,
          IsEntropyEstimator E ε (Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)))) →
        c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) ≤ (N : ℝ)) := by
  rintro ⟨k₀, c, hc, hbound⟩
  let k : ℕ := max (max k₀ (2 ^ 160)) (Nat.ceil ((2 * 10 ^ 8 / c + 1) ^ 2))
  have hk_k₀ : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_2160 : 2 ^ 160 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_c : ((2 * 10 ^ 8 / c + 1) ^ 2 : ℝ) ≤ (k : ℝ) := by
    have hmax : Nat.ceil ((2 * 10 ^ 8 / c + 1) ^ 2) ≤ k := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hmax)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_ge : 80 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (160 : ℕ) ≤ (k : ℝ) by exact_mod_cast hk_2160)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlog_le : Real.log (k : ℝ) ≤ 16 * (k : ℝ) ^ (1 / 16 : ℝ) :=
    log_le_mul_rpow hk_ge1 (a := 16) (by norm_num)
  let ε : ℝ := 1 / (k : ℝ) ^ 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]; rw [div_lt_one (sq_pos_of_pos hk_pos)]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith
  let B : ℕ := Nat.ceil (8 * (k : ℝ) ^ (1 / 8 : ℝ))
  let N₀ : ℕ := Nat.ceil ((512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε ^ 2 + 32 * (k : ℝ) / ε)
  let N : ℕ := B * N₀
  have hB1 : 1 ≤ B := by
    have hk18 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
    have : (1 : ℝ) ≤ (B : ℝ) :=
      (show (1 : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 8 : ℝ) by linarith).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hN₀_ge : (512 * (Real.log (Fintype.card (Fin k) : ℝ)) ^ 2 + 2048) / ε ^ 2 +
      32 * (Fintype.card (Fin k) : ℝ) / ε ≤ (N₀ : ℝ) := by
    simp only [Fintype.card_fin]; exact Nat.le_ceil _
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hest : IsEntropyEstimator (medianPluginEntropy (α := Fin k) N₀ B N le_rfl) ε
      (Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ))) := by
    have hbase := medianPluginEntropy_failure_le (α := Fin k) hB1 le_rfl hε0 hN₀_ge
    rw [isEntropyEstimator_iff] at hbase ⊢
    intro P
    refine (hbase P).trans (Real.exp_le_exp.mpr ?_)
    have hB_ge : 8 * (k : ℝ) ^ (1 / 8 : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
    linarith
  have hlb := hbound k hk_k₀ ε hε0 hε1 N ⟨medianPluginEntropy (α := Fin k) N₀ B N le_rfl, hest⟩
  have hB_hi : (B : ℝ) ≤ 16 * (k : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (k : ℝ) ^ (1 / 8 : ℝ))
    have hk18 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
    linarith
  have hN₀_hi : (N₀ : ℝ) ≤ (512 * (Real.log (k : ℝ)) ^ 2 + 2081) / ε ^ 2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity :
      0 ≤ (512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε ^ 2 + 32 * (k : ℝ) / ε)
    have h32 : 32 * (k : ℝ) / ε ≤ 32 / ε ^ 2 := by
      dsimp only [ε]; field_simp [hk_pos.ne']
      have : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith [pow_nonneg hk_pos.le 3]
      linarith
    have h1le : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith
    have hsum : (512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε ^ 2 + 32 / ε ^ 2 + 1 / ε ^ 2 =
        (512 * (Real.log (k : ℝ)) ^ 2 + 2081) / ε ^ 2 := by ring
    linarith
  have hN_hi : (N : ℝ) ≤ 16 * (k : ℝ) ^ (1 / 8 : ℝ) *
      ((512 * (Real.log (k : ℝ)) ^ 2 + 2081) / ε ^ 2) :=
    (Nat.cast_mul B N₀).le.trans (mul_le_mul hB_hi hN₀_hi (Nat.cast_nonneg N₀) (by positivity))
  have hcontra : 16 * (k : ℝ) ^ (1 / 8 : ℝ) *
      ((512 * (Real.log (k : ℝ)) ^ 2 + 2081) / ε ^ 2) <
      c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) := by
    have hrew1 : 16 * (k : ℝ) ^ (1 / 8 : ℝ) *
          ((512 * (Real.log (k : ℝ)) ^ 2 + 2081) / ε ^ 2) =
        (16 * (k : ℝ) ^ (1 / 8 : ℝ) * (512 * (Real.log (k : ℝ)) ^ 2 + 2081) * Real.log (k : ℝ)) /
          (ε ^ 2 * Real.log (k : ℝ)) := by
      field_simp [hε0.ne', hlog_pos.ne']
    have hrew2 : c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) =
        (c * (k : ℝ)) / (ε ^ 2 * Real.log (k : ℝ)) := by ring
    rw [hrew1, hrew2]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hlog3 : (Real.log (k : ℝ)) ^ 3 ≤ 4096 * (k : ℝ) ^ (3 / 16 : ℝ) := by
      have hrp : ((k : ℝ) ^ (1 / 16 : ℝ)) ^ (3 : ℕ) = (k : ℝ) ^ (3 / 16 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      have h3 := pow_le_pow_left₀ hlog_pos.le hlog_le 3
      rw [mul_pow, hrp] at h3; linarith
    have hquad : (512 * (Real.log (k : ℝ)) ^ 2 + 2081) * Real.log (k : ℝ) ≤
        2600 * (Real.log (k : ℝ)) ^ 3 := by
      have h1 : (Real.log (k : ℝ)) ≤ (Real.log (k : ℝ)) ^ 3 := by nlinarith
      nlinarith
    have hpow : (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ) * (k : ℝ) ^ (11 / 16 : ℝ) =
        (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
    have hk_root : 2 * 10 ^ 8 / c < (k : ℝ) ^ (11 / 16 : ℝ) := by
      have hhalf : 2 * 10 ^ 8 / c + 1 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        have hrp : (((2 * 10 ^ 8 / c + 1) : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 2 * 10 ^ 8 / c + 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        exact hrp ▸ Real.rpow_le_rpow (by positivity) hk_c (by norm_num)
      have hmono : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (11 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      linarith
    have hnum : (16 * 2600 * 4096 : ℝ) ≤ 2 * 10 ^ 8 := by norm_num
    have hck : 16 * 2600 * 4096 < c * (k : ℝ) ^ (11 / 16 : ℝ) := by
      have := (div_lt_iff₀ hc).mp hk_root
      linarith
    calc 16 * (k : ℝ) ^ (1 / 8 : ℝ) * (512 * (Real.log (k : ℝ)) ^ 2 + 2081) * Real.log (k : ℝ)
        = 16 * (k : ℝ) ^ (1 / 8 : ℝ) *
            ((512 * (Real.log (k : ℝ)) ^ 2 + 2081) * Real.log (k : ℝ)) := by ring
      _ ≤ 16 * (k : ℝ) ^ (1 / 8 : ℝ) * (2600 * (Real.log (k : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ ≤ 16 * (k : ℝ) ^ (1 / 8 : ℝ) * (2600 * (4096 * (k : ℝ) ^ (3 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) (by positivity)
      _ = (16 * 2600 * 4096) * ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ)) := by ring
      _ < (c * (k : ℝ) ^ (11 / 16 : ℝ)) * ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ)) :=
          mul_lt_mul_of_pos_right hck (by positivity)
      _ = c * ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ) * (k : ℝ) ^ (11 / 16 : ℝ)) := by ring
      _ = c * (k : ℝ) := by rw [hpow]
  linarith

/-! ### Part 4: Sharp `Ω(k / log k)` lower bound for entropy estimation (`lemma6_entropy_lower`) -/

private lemma x_mul_log_bounds {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM1 : 1 ≤ M) :
    -1 ≤ x * Real.log x ∧ x * Real.log x ≤ M * Real.log M := by
  constructor
  · rcases eq_or_lt_of_le hx0 with rfl | hxp
    · simp
    · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hxp)
      rw [Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h) hxp.le
      have hcancel : x * -(x⁻¹ - 1) = x - 1 := by field_simp [hxp.ne']; ring
      linarith
  · rcases le_or_gt x 1 with hx1 | hx1
    · rcases eq_or_lt_of_le hx0 with rfl | hxp
      · simp only [Real.log_zero, mul_zero]; exact mul_nonneg (by linarith) (Real.log_nonneg hM1)
      · have hnp : x * Real.log x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
        exact hnp.trans (mul_nonneg (by linarith) (Real.log_nonneg hM1))
    · exact mul_le_mul hxM (Real.log_le_log (by linarith) hxM)
        (Real.log_nonneg hx1.le) (by linarith)

private lemma abs_log_le_two_mul_abs_sub_one {u : ℝ} (hu : 1 / 2 ≤ u) :
    |Real.log u| ≤ 2 * |u - 1| := by
  have hu0 : 0 < u := by linarith
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
    rw [Real.log_inv] at h
    have hdiff : -(u⁻¹ - 1) = (u - 1) / u := by field_simp [hu0.ne']; ring
    have hlb : -2 * |u - 1| ≤ (u - 1) / u := by
      rcases le_total u 1 with h1 | h1
      · rw [abs_of_nonpos (by linarith), le_div_iff₀ hu0]; nlinarith
      · rw [abs_of_nonneg (by linarith), le_div_iff₀ hu0]; nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hu0
    linarith [le_abs_self (u - 1), abs_nonneg (u - 1)]

private lemma natEntropy_pmfOfWeights {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < ∑ i : Fin k, w i) :
    natEntropy (pmfOfWeights w hw hS) =
      Real.log (∑ i : Fin k, w i) -
        (1 / ∑ i : Fin k, w i) * ∑ i : Fin k, w i * Real.log (w i) := by
  unfold natEntropy
  set S : ℝ := ∑ i : Fin k, w i
  have hpt : ∀ i : Fin k, Real.negMulLog ((pmfOfWeights w hw hS i).toReal) =
      (w i / S) * Real.log S - (1 / S) * (w i * Real.log (w i)) := fun i => by
    rw [pmfOfWeights_toReal, Real.negMulLog]
    rcases eq_or_lt_of_le (hw i) with hi0 | hip
    · simp [← hi0]
    · rw [Real.log_div hip.ne' hS.ne']; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
  rw [div_self hS.ne', one_mul]

private lemma entropy_lower_chebyshev {k d : ℕ} (hk : 2 ^ 200 ≤ k) (hd_ge : 4 ≤ d)
    (hd_le_2log : (d : ℝ) ≤ 2 * Real.log (k : ℝ))
    {μ v : Fin (6 * d) → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hsum : ∑ r, μ r = 1)
    (hv_bd : ∀ r, 0 ≤ v r ∧ v r ≤ 2 * (d : ℝ) ^ 2) (hmv : ∑ r, μ r * v r = 1) :
    let g : Fin (6 * d) → ℝ := fun r => v r * Real.log (v r)
    let hμ_val : ℝ := ∑ r : Fin (6 * d), μ r * g r
    ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if |∑ i : Fin k, v (ω i) - (k : ℝ)| ≤ (k : ℝ) ^ (3 / 4 : ℝ) ∧
            |∑ i : Fin k, g (ω i) - (k : ℝ) * hμ_val| < (k : ℝ) / 8192
          then (0 : ℝ) else 1) ≤ 1 / 50 := by
  intro g hμ_val
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_ge : 100 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (200 : ℕ) ≤ (k : ℝ) by exact_mod_cast hk)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two]
  have hlog_le40 : Real.log (k : ℝ) ≤ 40 * (k : ℝ) ^ (1 / 40 : ℝ) :=
    log_le_mul_rpow hk_ge1 (a := 40) (by norm_num)
  have hsum_le :
      ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if |∑ i : Fin k, v (ω i) - (k : ℝ)| ≤ (k : ℝ) ^ (3 / 4 : ℝ) ∧
            |∑ i : Fin k, g (ω i) - (k : ℝ) * hμ_val| < (k : ℝ) / 8192
          then (0 : ℝ) else 1) ≤
      (∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) ^ (3 / 4 : ℝ) ≤ |∑ i : Fin k, v (ω i) - (k : ℝ)| then (1 : ℝ) else 0)) +
      (∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) / 8192 ≤ |∑ i : Fin k, g (ω i) - (k : ℝ) * hμ_val| then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (prodPrior_nonneg hμ ω)
    by_cases h1 : |∑ i : Fin k, v (ω i) - (k : ℝ)| ≤ (k : ℝ) ^ (3 / 4 : ℝ)
    · by_cases h2 : |∑ i : Fin k, g (ω i) - (k : ℝ) * hμ_val| < (k : ℝ) / 8192
      · simp only [h1, h2, and_self, ↓reduceIte]; positivity
      · simp only [h1, h2, and_false, ↓reduceIte, not_lt.mp h2]; split_ifs <;> norm_num
    · simp only [h1, false_and, ↓reduceIte, le_of_not_ge h1]; split_ifs <;> norm_num
  have hc1 : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) ^ (3 / 4 : ℝ) ≤ |∑ i : Fin k, v (ω i) - (k : ℝ)| then (1 : ℝ) else 0) ≤
      1 / 100 := by
    have hc := prodPrior_chebyshev (k := k) hμ hsum v (B := 2 * (d : ℝ) ^ 2)
      (t := (k : ℝ) ^ (3 / 4 : ℝ)) (by positivity) (fun r => by
        rw [hmv, abs_le]; constructor <;> nlinarith [(hv_bd r).1, (hv_bd r).2,
          show (4 : ℝ) ≤ d by exact_mod_cast hd_ge])
    rw [hmv] at hc; dsimp only at hc; rw [mul_one] at hc
    refine hc.trans ?_
    have hd_le : (d : ℝ) ≤ 80 * (k : ℝ) ^ (1 / 40 : ℝ) := by linarith
    have hB2 : (2 * (d : ℝ) ^ 2) ^ 2 ≤ 4 * (80 : ℝ) ^ 4 * (k : ℝ) ^ (1 / 10 : ℝ) := by
      have hd4 : (d : ℝ) ^ 4 ≤ (80 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hd_pos.le hd_le 4
      have hrp : ((k : ℝ) ^ (1 / 40 : ℝ)) ^ (4 : ℕ) = (k : ℝ) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      rw [mul_pow, hrp] at hd4; nlinarith
    have hk25 : (400 * (80 : ℝ) ^ 4 : ℝ) ≤ (k : ℝ) ^ (2 / 5 : ℝ) :=
      (by norm_num : (400 * (80 : ℝ) ^ 4 : ℝ) ≤ (2 : ℝ) ^ (80 : ℕ)).trans
        (rpow_ge_of_pow_two_le (m := 200) (n := 80) hk (by norm_num) (by norm_num))
    rw [div_le_iff₀ (by positivity)]
    have hsq : ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have hprod : (k : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ) * (k : ℝ) ^ (2 / 5 : ℝ) =
        (k : ℝ) ^ (3 / 2 : ℝ) := by
      calc (k : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ) * (k : ℝ) ^ (2 / 5 : ℝ)
          = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ) * (k : ℝ) ^ (2 / 5 : ℝ) := by
            rw [Real.rpow_one]
        _ = (k : ℝ) ^ (1 + 1 / 10 + 2 / 5 : ℝ) := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        _ = (k : ℝ) ^ (3 / 2 : ℝ) := by norm_num
    rw [hsq]
    calc (k : ℝ) * (2 * (d : ℝ) ^ 2) ^ 2
        ≤ (k : ℝ) * (4 * (80 : ℝ) ^ 4 * (k : ℝ) ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hB2 hk_pos.le
      _ = (4 * (80 : ℝ) ^ 4) * ((k : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ ≤ ((1 / 100 : ℝ) * (k : ℝ) ^ (2 / 5 : ℝ)) * ((k : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 100 : ℝ) * ((k : ℝ) * (k : ℝ) ^ (1 / 10 : ℝ) * (k : ℝ) ^ (2 / 5 : ℝ)) := by ring
      _ = (1 / 100 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by rw [hprod]
  have hc2 : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) / 8192 ≤ |∑ i : Fin k, g (ω i) - (k : ℝ) * hμ_val| then (1 : ℝ) else 0) ≤
      1 / 100 := by
    have hg_bd : ∀ r, |g r| ≤ 24 * (Real.log (k : ℝ)) ^ 3 := fun r => by
      have hv_hi : v r ≤ 8 * (Real.log (k : ℝ)) ^ 2 := by nlinarith [(hv_bd r).2, hd_le_2log]
      have hM1 : 1 ≤ 8 * (Real.log (k : ℝ)) ^ 2 := by nlinarith
      have hxb := x_mul_log_bounds (hv_bd r).1 hv_hi hM1
      have hlogM : Real.log (8 * (Real.log (k : ℝ)) ^ 2) ≤ 3 * Real.log (k : ℝ) := by
        have h1 : Real.log (8 * (Real.log (k : ℝ)) ^ 2) =
            Real.log 8 + 2 * Real.log (Real.log (k : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        have h8 : Real.log 8 ≤ 8 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
        have hll : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (k : ℝ))]
        linarith
      have hupper : g r ≤ 24 * (Real.log (k : ℝ)) ^ 3 := by
        calc g r ≤ 8 * (Real.log (k : ℝ)) ^ 2 * Real.log (8 * (Real.log (k : ℝ)) ^ 2) := hxb.2
          _ ≤ 8 * (Real.log (k : ℝ)) ^ 2 * (3 * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogM (by positivity)
          _ = 24 * (Real.log (k : ℝ)) ^ 3 := by ring
      rw [abs_le]; constructor <;> nlinarith [hxb.1]
    have hhμ_bd : |hμ_val| ≤ 24 * (Real.log (k : ℝ)) ^ 3 := by
      calc |hμ_val| ≤ ∑ r : Fin (6 * d), |μ r * g r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin (6 * d), μ r * (24 * (Real.log (k : ℝ)) ^ 3) :=
            Finset.sum_le_sum fun r _ => by
              rw [abs_mul, abs_of_nonneg (hμ r)]
              exact mul_le_mul_of_nonneg_left (hg_bd r) (hμ r)
        _ = 24 * (Real.log (k : ℝ)) ^ 3 := by rw [← Finset.sum_mul, hsum, one_mul]
    have hc := prodPrior_chebyshev (k := k) hμ hsum g (B := 48 * (Real.log (k : ℝ)) ^ 3)
      (t := (k : ℝ) / 8192) (by positivity) (fun r =>
        (abs_sub _ _).trans (by linarith [hg_bd r, hhμ_bd]))
    refine hc.trans ?_
    have hlog6 : (Real.log (k : ℝ)) ^ 6 ≤ (40 : ℝ) ^ 6 * (k : ℝ) ^ (3 / 20 : ℝ) := by
      have hrp : ((k : ℝ) ^ (1 / 40 : ℝ)) ^ (6 : ℕ) = (k : ℝ) ^ (3 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      have h6 := pow_le_pow_left₀ (by linarith) hlog_le40 6
      rw [mul_pow, hrp] at h6; exact h6
    have hk17 : (100 * 8192 ^ 2 * 48 ^ 2 * (40 : ℝ) ^ 6 : ℝ) ≤ (k : ℝ) ^ (17 / 20 : ℝ) := by
      have hnum : (100 * 8192 ^ 2 * 48 ^ 2 * (40 : ℝ) ^ 6 : ℝ) ≤ (2 : ℝ) ^ (80 : ℕ) := by norm_num
      have hpow2 : (2 : ℝ) ^ (80 : ℕ) ≤ (2 : ℝ) ^ (170 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact hnum.trans (hpow2.trans
        (rpow_ge_of_pow_two_le (m := 200) (n := 170) hk (by norm_num) (by norm_num)))
    have hprod : (k : ℝ) ^ (3 / 20 : ℝ) * (k : ℝ) ^ (17 / 20 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    rw [div_le_iff₀ (by positivity)]
    calc (k : ℝ) * (48 * (Real.log (k : ℝ)) ^ 3) ^ 2
        = (k : ℝ) * (48 ^ 2 * (Real.log (k : ℝ)) ^ 6) := by ring
      _ ≤ (k : ℝ) * (48 ^ 2 * ((40 : ℝ) ^ 6 * (k : ℝ) ^ (3 / 20 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog6 (by positivity)) hk_pos.le
      _ = (48 ^ 2 * (40 : ℝ) ^ 6) * ((k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)) := by ring
      _ ≤ ((1 / (100 * 8192 ^ 2 : ℝ)) * (k : ℝ) ^ (17 / 20 : ℝ)) *
            ((k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 100 : ℝ) * (((k : ℝ) * ((k : ℝ) ^ (3 / 20 : ℝ) * (k : ℝ) ^ (17 / 20 : ℝ))) /
            8192 ^ 2) := by ring
      _ = (1 / 100 : ℝ) * ((k : ℝ) / 8192) ^ 2 := by rw [hprod]; ring
  linarith

/-- **Lemma 6 (Entropy `Ω(k / log k)` Lower Bound)**:
For `k ≥ 2 ^ 200` and any `ε ≤ 1 / 8192`, every classical entropy estimator on `Fin k` succeeding
with additive error `< ε` and failure probability `≤ 1 / 8` requires at least `k / (96 * log k)`
samples. -/
theorem lemma6_entropy_lower {k N : ℕ} (hk : 2 ^ 200 ≤ k) {ε : ℝ}
    (hε_hi : ε ≤ 1 / 8192)
    {E : (Fin N → Fin k) → ℝ} (hE : IsEntropyEstimator E ε (1 / 8)) :
    (k : ℝ) / (96 * Real.log (k : ℝ)) ≤ (N : ℝ) := by
  classical
  rw [isEntropyEstimator_iff] at hE
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_ge : 100 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (200 : ℕ) ≤ (k : ℝ) by exact_mod_cast hk)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  by_contra hN_lt
  push Not at hN_lt
  generalize hd_eq : Nat.log 2 k + 10 = d
  have hd_ge : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_le_2log : (d : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rw [Real.log_pow] at h1
    have hlt : (0.693 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
    rw [← hd_eq]; push_cast; nlinarith only [h1, hlt, hlog_ge]
  have hk_lt_pow : (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (d + 1)) < 1 / 100 := by
    have hlt : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have hsplit : (1 / 2 : ℝ) ^ (d + 1) = ((2 : ℝ) ^ (Nat.log 2 k + 1))⁻¹ * (1 / 2 : ℝ) ^ 10 := by
      rw [← hd_eq, show Nat.log 2 k + 10 + 1 = (Nat.log 2 k + 1) + 10 by omega, pow_add, one_div,
        inv_pow]
    rw [hsplit]
    have h1 : (k : ℝ) * ((2 : ℝ) ^ (Nat.log 2 k + 1))⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]; linarith only [hlt]
    nlinarith only [h1, show 3 * (1 / 2 : ℝ) ^ 10 < 1 / 100 by norm_num,
      show (0 : ℝ) < (1 / 2 : ℝ) ^ 10 by positivity]
  obtain ⟨μP, μM, v, hμP, hsumP, hμM, hsumM, hv_bd, hmeanP, hmeanM, hmom_raw, hgap⟩ :=
    entropy_jackson_pair hd_ge
  have hv_nn : ∀ j, 0 ≤ v j := fun j => (hv_bd j).1
  let M : ℝ := 2 * (d : ℝ) ^ 2
  have hM_pos : 0 < M := by positivity
  let lam : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * Real.exp 1 * M)
  have hlam_pos : 0 < lam := by positivity
  let μ₀ : ℝ := lam * (M / 2)
  let D : ℝ := lam * (M / 2)
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hbound : ∀ j : Fin (6 * d), |lam * v j - μ₀| ≤ D := fun j => by
    rw [abs_le]; constructor <;> dsimp only [μ₀, D, M] <;> nlinarith [(hv_bd j).1, (hv_bd j).2,
      hlam_pos]
  have hmom : ∀ r ≤ d,
      ∑ j : Fin (6 * d), μP j * (lam * v j - μ₀) ^ r =
      ∑ j : Fin (6 * d), μM j * (lam * v j - μ₀) ^ r := fun r hr => by
    have hexp : ∀ (μ : Fin (6 * d) → ℝ),
        ∑ j : Fin (6 * d), μ j * (lam * v j - μ₀) ^ r =
        ∑ s ∈ Finset.range (r + 1),
          ((r.choose s : ℝ) * lam ^ s * (-μ₀) ^ (r - s)) *
            ∑ j : Fin (6 * d), μ j * v j ^ s := fun μ => by
      simp_rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    rw [hexp μP, hexp μM]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ d := by have := Finset.mem_range.mp hs; omega
    rw [hmom_raw s hs']
  have hcond : 4 * Real.exp 1 * D ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * μ₀ := by
    have hlamM : 4 * Real.exp 1 * (lam * (M / 2)) = ((d + 1 : ℕ) : ℝ) := by
      dsimp only [lam]; field_simp [(Real.exp_pos 1).ne', hM_pos.ne']; ring
    have : 4 * Real.exp 1 * D ^ 2 = (4 * Real.exp 1 * (lam * (M / 2))) * μ₀ := by
      dsimp only [D, μ₀]; ring
    rw [this, hlamM]
  let g : Fin (6 * d) → ℝ := fun j => v j * Real.log (v j)
  let hP : ℝ := ∑ j : Fin (6 * d), μP j * g j
  let hM : ℝ := ∑ j : Fin (6 * d), μM j * g j
  let τ_nat : ℝ := Real.log (k : ℝ) - (hP + hM) / 2
  let τ : ℝ := τ_nat / Real.log 2
  let T : (Fin N → Fin k) → ℝ := fun y => if E y < τ then (1 : ℝ) else 0
  have hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1 := fun y => by dsimp only [T]; split_ifs <;> norm_num
  let GP : (Fin k → Fin (6 * d)) → Prop := fun ω =>
    |∑ i : Fin k, v (ω i) - (k : ℝ)| ≤ (k : ℝ) ^ (3 / 4 : ℝ) ∧
    |∑ i : Fin k, g (ω i) - (k : ℝ) * hP| < (k : ℝ) / 8192
  let GM : (Fin k → Fin (6 * d)) → Prop := fun ω =>
    |∑ i : Fin k, v (ω i) - (k : ℝ)| ≤ (k : ℝ) ^ (3 / 4 : ℝ) ∧
    |∑ i : Fin k, g (ω i) - (k : ℝ) * hM| < (k : ℝ) / 8192
  have hk34_half : (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) / 2 := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ)).trans
        (rpow_ge_of_pow_two_le (m := 200) (n := 50) hk (by norm_num) (by norm_num))
    have hprod : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hk_pos (3 / 4 : ℝ)).le
    linarith
  have hGP_S : ∀ ω, GP ω → 0 < ∑ i : Fin k, v (ω i) := fun ω hω => by
    have := (abs_le.mp hω.1).1; linarith only [this, hk34_half, hk_pos]
  have hGM_S : ∀ ω, GM ω → 0 < ∑ i : Fin k, v (ω i) := fun ω hω => by
    have := (abs_le.mp hω.1).1; linarith only [this, hk34_half, hk_pos]
  let μ_min : ℝ := (k : ℝ) / (48 * Real.log (k : ℝ))
  have hGP_lam : ∀ ω, GP ω →
      2 * (N : ℝ) ≤ lam * ∑ i : Fin k, v (ω i) ∧ μ_min ≤ lam * ∑ i : Fin k, v (ω i) := by
    intro ω hω
    have hS_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ ∑ i : Fin k, v (ω i) := by
      have := (abs_le.mp hω.1).1; linarith only [this, hk34_half]
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hlam_ge : 1 / (12 * (d : ℝ)) ≤ lam := by
      dsimp only [lam, M]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith only [he3, hd_pos, sq_nonneg (d : ℝ)]
    have hprod_ge : μ_min ≤ lam * ∑ i : Fin k, v (ω i) := by
      calc μ_min = (k : ℝ) / (48 * Real.log (k : ℝ)) := rfl
        _ ≤ (k : ℝ) / (24 * (d : ℝ)) :=
            div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith only [hd_le_2log])
        _ = (1 / (12 * (d : ℝ))) * ((1 / 2 : ℝ) * (k : ℝ)) := by field_simp [hd_pos.ne']; ring
        _ ≤ lam * ∑ i : Fin k, v (ω i) := mul_le_mul hlam_ge hS_ge (by positivity) hlam_pos.le
    refine ⟨?_, hprod_ge⟩
    have h2N : 2 * (N : ℝ) ≤ μ_min := by
      have hmul : 2 * ((k : ℝ) / (96 * Real.log (k : ℝ))) = (k : ℝ) / (48 * Real.log (k : ℝ)) := by
        ring
      dsimp only [μ_min]; linarith only [hN_lt, hmul]
    exact h2N.trans hprod_ge
  -- Perturbation bound on `natEntropy (pmfOfWeights ...)` when `|S - k| ≤ k^{3/4}`.
  have hpert : ∀ (ω : Fin k → Fin (6 * d)) (hS : 0 < ∑ i : Fin k, v (ω i)),
      |∑ i : Fin k, v (ω i) - (k : ℝ)| ≤ (k : ℝ) ^ (3 / 4 : ℝ) →
      |natEntropy (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) hS) -
        (Real.log (k : ℝ) - (∑ i : Fin k, g (ω i)) / (k : ℝ))| ≤ 2 / 8192 := by
    intro ω hS hSk
    rw [natEntropy_pmfOfWeights]
    set S : ℝ := ∑ i : Fin k, v (ω i)
    set G : ℝ := ∑ i : Fin k, g (ω i)
    have hS_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ S := by
      have := (abs_le.mp hSk).1; linarith only [this, hk34_half]
    have hlog_err : |Real.log S - Real.log (k : ℝ)| ≤ 1 / 8192 := by
      rw [← Real.log_div hS.ne' hk_pos.ne']
      have hu : 1 / 2 ≤ S / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith only [hS_ge])
      refine (abs_log_le_two_mul_abs_sub_one hu).trans ?_
      have hsub : |S / (k : ℝ) - 1| ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [show S / (k : ℝ) - 1 = (S - (k : ℝ)) / (k : ℝ) by field_simp [hk_pos.ne'],
          abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
        have hprod : (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (3 / 4 : ℝ) := by
          calc (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ)
              = (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (k : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [hSk, hprod]
      have hk14 : (2 * 8192 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
        (by norm_num : (2 * 8192 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ)).trans
          (rpow_ge_of_pow_two_le (m := 200) (n := 50) hk (by norm_num) (by norm_num))
      have hinv : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / (2 * 8192) := by
        rw [Real.rpow_neg hk_pos.le, show (1 : ℝ) / (2 * 8192) = (2 * 8192 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hk14
      linarith only [hsub, hinv]
    have hG_bd : |G| ≤ 24 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) := by
      have hg_bd : ∀ j, |g j| ≤ 24 * (Real.log (k : ℝ)) ^ 3 := fun j => by
        have hv_hi : v j ≤ 8 * (Real.log (k : ℝ)) ^ 2 := by nlinarith [(hv_bd j).2, hd_le_2log]
        have hxb := x_mul_log_bounds (hv_bd j).1 hv_hi (by nlinarith)
        have hlogM : Real.log (8 * (Real.log (k : ℝ)) ^ 2) ≤ 3 * Real.log (k : ℝ) := by
          have h1 : Real.log (8 * (Real.log (k : ℝ)) ^ 2) =
              Real.log 8 + 2 * Real.log (Real.log (k : ℝ)) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
          have h8 : Real.log 8 ≤ 8 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
          have hll : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hlog_pos]
          linarith only [h1, h8, hll, hlog_ge]
        have hup : g j ≤ 24 * (Real.log (k : ℝ)) ^ 3 :=
          hxb.2.trans ((mul_le_mul_of_nonneg_left hlogM (by positivity)).trans_eq (by ring))
        have h1le : (1 : ℝ) ≤ 24 * (Real.log (k : ℝ)) ^ 3 := by
          have hsq : (100 : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hlog_ge 2
          nlinarith only [hlog_ge, hsq]
        dsimp only [g] at hup ⊢
        rw [abs_le]; exact ⟨by linarith only [hxb.1, h1le], hup⟩
      calc |G| ≤ ∑ i : Fin k, |g (ω i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, (24 * (Real.log (k : ℝ)) ^ 3) := Finset.sum_le_sum fun i _ => hg_bd (ω i)
        _ = 24 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) := by simp [mul_comm]
    have hdiv_err : |G / (k : ℝ) - (1 / S) * G| ≤ 1 / 8192 := by
      have heq : G / (k : ℝ) - (1 / S) * G = ((S - (k : ℝ)) / (S * (k : ℝ))) * G := by
        field_simp [hS.ne', hk_pos.ne']
      rw [heq, abs_mul, abs_div, abs_of_pos (mul_pos hS hk_pos)]
      have hfrac : |S - (k : ℝ)| / (S * (k : ℝ)) ≤ 2 * (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos hS hk_pos) (sq_pos_of_pos hk_pos)]
        calc |S - (k : ℝ)| * (k : ℝ) ^ 2
            ≤ (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hSk (sq_nonneg _)
          _ = 2 * (k : ℝ) ^ (3 / 4 : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) * (k : ℝ)) := by ring
          _ ≤ 2 * (k : ℝ) ^ (3 / 4 : ℝ) * (S * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_ge hk_pos.le) (by positivity)
      have hlog3 : (Real.log (k : ℝ)) ^ 3 ≤ 64000 * (k : ℝ) ^ (3 / 40 : ℝ) := by
        have hrp : ((k : ℝ) ^ (1 / 40 : ℝ)) ^ (3 : ℕ) = (k : ℝ) ^ (3 / 40 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        have h40 := log_le_mul_rpow hk_ge1 (a := 40) (by norm_num)
        have h3 := pow_le_pow_left₀ hlog_pos.le h40 3
        rw [mul_pow, hrp] at h3; linarith
      have hk740 : (8192 * 48 * 64000 : ℝ) ≤ (k : ℝ) ^ (7 / 40 : ℝ) :=
        (by norm_num : (8192 * 48 * 64000 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ)).trans
          (rpow_ge_of_pow_two_le (m := 200) (n := 35) hk (by norm_num) (by norm_num))
      have hpow : (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 40 : ℝ) * (k : ℝ) ^ (7 / 40 : ℝ) =
          (k : ℝ) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
      calc |S - (k : ℝ)| / (S * (k : ℝ)) * |G|
          ≤ (2 * (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) ^ 2) *
              (24 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ)) :=
            mul_le_mul hfrac hG_bd (abs_nonneg _) (by positivity)
        _ ≤ (2 * (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) ^ 2) *
              (24 * (64000 * (k : ℝ) ^ (3 / 40 : ℝ)) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) hk_pos.le)
              (by positivity)
        _ = (48 * 64000) * ((k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 40 : ℝ)) / (k : ℝ) := by
            field_simp [hk_pos.ne']; ring
        _ ≤ ((1 / 8192 : ℝ) * (k : ℝ) ^ (7 / 40 : ℝ)) *
              ((k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 40 : ℝ)) / (k : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith only [hk740]) (by positivity)) hk_pos.le
        _ = (1 / 8192 : ℝ) *
              (((k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 40 : ℝ) * (k : ℝ) ^ (7 / 40 : ℝ)) /
                (k : ℝ)) := by ring
        _ = 1 / 8192 := by rw [hpow, div_self hk_pos.ne', mul_one]
    have htri := abs_add_le (Real.log S - Real.log (k : ℝ)) (G / (k : ℝ) - (1 / S) * G)
    have halg : (Real.log S - (1 / S) * G) - (Real.log (k : ℝ) - G / (k : ℝ)) =
        (Real.log S - Real.log (k : ℝ)) + (G / (k : ℝ) - (1 / S) * G) := by ring
    rw [halg]; linarith only [htri, hlog_err, hdiv_err]
  have hGP_acc : ∀ ω (hω : GP ω),
      7 / 8 ≤ ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGP_S ω hω)) N y).toReal *
          T y := by
    intro ω hω
    let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGP_S ω hω)
    have hfail := hE Pω
    rw [← sum_iid_indicator_eq_toOuterMeasure] at hfail
    have hH_lt : shannonEntropy Pω < τ - 1 / 8192 := by
      have hp := (abs_le.mp (hpert ω (hGP_S ω hω) hω.1)).2
      have hg : (∑ i : Fin k, g (ω i)) / (k : ℝ) > hP - 1 / 8192 := by
        have h1 := (abs_lt.mp hω.2).1
        rw [gt_iff_lt, lt_div_iff₀ hk_pos]; linarith only [h1]
      have hnat_lt : natEntropy Pω < τ_nat - 1 / 8192 := by
        dsimp only [τ_nat]; linarith only [hp, hg, hgap]
      rw [shannonEntropy_eq_natEntropy_div_log_two]
      dsimp only [τ]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (natEntropy Pω - τ_nat) / Real.log 2 < -(1 / 8192) := by
        rw [div_lt_iff₀ hlog2_pos]; nlinarith only [hnat_lt, log_two_le_one]
      rw [sub_div] at h1; linarith only [h1]
    have hcompl : ∑ y : Fin N → Fin k, (iid Pω N y).toReal * T y +
        ∑ y : Fin N → Fin k, (iid Pω N y).toReal * (if τ ≤ E y then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ y, (iid Pω N y).toReal * T y +
          (iid Pω N y).toReal * (if τ ≤ E y then (1 : ℝ) else 0) = (iid Pω N y).toReal :=
            fun y => by
        dsimp only [T]
        by_cases h : E y < τ
        · simp [h, not_le.mpr h]
        · simp [h, le_of_not_gt h]
      simp_rw [hpt]; exact sum_toReal (iid Pω N)
    have hle_fail : ∑ y : Fin N → Fin k, (iid Pω N y).toReal * (if τ ≤ E y then (1 : ℝ) else 0) ≤
        1 / 8 :=
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rw [abs_of_pos (by linarith only [h1, hH_lt])]
          linarith only [h1, hH_lt, hε_hi]
        · norm_num
        · exact le_rfl) ENNReal.toReal_nonneg).trans hfail
    linarith only [hcompl, hle_fail]
  have hGM_acc : ∀ ω (hω : GM ω),
      ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGM_S ω hω)) N y).toReal *
          T y ≤ 1 / 8 := by
    intro ω hω
    let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGM_S ω hω)
    have hfail := hE Pω
    rw [← sum_iid_indicator_eq_toOuterMeasure] at hfail
    have hH_gt : τ + 1 / 8192 < shannonEntropy Pω := by
      have hp := (abs_le.mp (hpert ω (hGM_S ω hω) hω.1)).1
      have hg : (∑ i : Fin k, g (ω i)) / (k : ℝ) < hM + 1 / 8192 := by
        have h1 := (abs_lt.mp hω.2).2
        rw [div_lt_iff₀ hk_pos]; linarith only [h1]
      have hnat_gt : τ_nat + 1 / 8192 < natEntropy Pω := by
        dsimp only [τ_nat]; linarith only [hp, hg, hgap]
      rw [shannonEntropy_eq_natEntropy_div_log_two]
      dsimp only [τ]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : 1 / 8192 < (natEntropy Pω - τ_nat) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]; nlinarith only [hnat_gt, log_two_le_one]
      rw [sub_div] at h1; linarith only [h1]
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
      dsimp only [T]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [abs_of_neg (by linarith only [h1, hH_gt])]
        linarith only [h1, hH_gt, hε_hi]
      · norm_num
      · exact le_rfl) ENNReal.toReal_nonneg).trans hfail
  have hηP : ∑ ω : Fin k →
    Fin (6 * d), prodPrior μP ω * (if GP ω then (0 : ℝ) else 1) ≤ 1 / 50 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
      (entropy_lower_chebyshev hk hd_ge hd_le_2log hμP hsumP hv_bd hmeanP)
    by_cases h : GP ω <;> simp only [h, ↓reduceIte] <;> simp only [GP, hP, g] at h <;>
      simp only [h, and_self, ↓reduceIte]
  have hηM : ∑ ω : Fin k →
    Fin (6 * d), prodPrior μM ω * (if GM ω then (0 : ℝ) else 1) ≤ 1 / 50 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
      (entropy_lower_chebyshev hk hd_ge hd_le_2log hμM hsumM hv_bd hmeanM)
    by_cases h : GM ω <;> simp only [h, ↓reduceIte] <;> simp only [GM, hM, g] at h <;>
      simp only [h, and_self, ↓reduceIte]
  have heng := momentMatching_lower_bound_engine hμP hsumP hμM hsumM hv_nn hlam_pos hμ₀_pos
    hbound hmom hcond hT GP GM hGP_S hGP_lam hGP_acc hGM_S hGM_acc hηP hηM
    (by norm_num) (by norm_num)
  have hexp_μ : Real.exp (-μ_min / 12) ≤ 1 / 100 := by
    have hμ_ge : 1200 ≤ μ_min := by
      dsimp only [μ_min]
      rw [le_div_iff₀ (by positivity)]
      have hk16 := log_le_mul_rpow hk_ge1 (a := 16) (by norm_num)
      have hk1516 : (1200 * 48 * 16 : ℝ) ≤ (k : ℝ) ^ (15 / 16 : ℝ) := by
        have h1 : (1200 * 48 * 16 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
        have h2 : (2 : ℝ) ^ (40 : ℕ) ≤ (2 : ℝ) ^ (187 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact h1.trans (h2.trans
          (rpow_ge_of_pow_two_le (m := 200) (n := 187) hk (by norm_num) (by norm_num)))
      calc 1200 * (48 * Real.log (k : ℝ))
          ≤ 1200 * (48 * (16 * (k : ℝ) ^ (1 / 16 : ℝ))) := by linarith only [hk16]
        _ = (1200 * 48 * 16) * (k : ℝ) ^ (1 / 16 : ℝ) := by ring
        _ ≤ (k : ℝ) ^ (15 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hk1516 (Real.rpow_pos_of_pos hk_pos _).le
        _ = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    have h100 : (100 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
    calc Real.exp (-μ_min / 12) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith only [hμ_ge])
      _ = (Real.exp 100)⁻¹ := Real.exp_neg 100
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h100
  linarith only [heng, hexp_μ, hk_lt_pow]

end

end Papers.arxiv_2403_09033
