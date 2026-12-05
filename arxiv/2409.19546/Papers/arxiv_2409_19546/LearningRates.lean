module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Learning-Rate Estimates and Moment Summability

Deterministic step-size estimates and additive-noise summability lemmas for the Markovian
stochastic Krasnoselskii–Mann iteration in Blaser–Zhang (`arXiv:2409.19546v1`).

## Main results

* `alphaProd_skmStep_mono_left`, `alphaProd_skmStep_le_skmStep`: `lem:bravo b1`.
* `sum_alphaProd_skmStep_sq_le`: `lem:bravo_b.2`.
* `tauClock_skmStep_le_rpow`, `tauClock_skmStep_one_le_log`, `rpow_le_tauClock_skmStep`,
  `log_le_tauClock_skmStep_one`, `tendsto_tauClock_skmStep_atTop`,
  `tendsto_skmStep_mul_tauClock_zero`: two-sided order bounds and limits for `τ_n`.
* `summable_skmStep_sq_mul_tauClock` ..
  `bdd_sum_skmStep_mul_sqrt_sum_alphaProd_sq_mul_tauClock_sq`: all six series of `lem:lr`.
* `e1_first_moment_le_div_sqrt` .. `bdd_sum_skmStep_mul_sum_alphaProd_integral_norm_e1`:
  all five moment and summability claims of `lem: e1 lr` (plus deterministic versions).

## Source correspondence

* `icml2025.tex`: `lem:bravo b1`, `lem:bravo_b.2`, `lem:lr`,
  `lem: e1 lr`.
-/

public section

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2409_19546

/-! ### Elementary Power and Summability Helpers -/

section Helpers

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma tauClock_skmStep_nonneg {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) :
    0 ≤ tauClock (skmStep b) n :=
  tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0) n

private lemma tauClock_skmStep_mono {b : ℝ} (hb0 : 0 ≤ b) : Monotone (tauClock (skmStep b)) :=
  tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0)

private lemma alphaProd_skmStep_nonneg {b : ℝ} (hb0 : 0 ≤ b) (j k : ℕ) :
    0 ≤ alphaProd (skmStep b) j k :=
  alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0) j k

private lemma skmStep_mul_nonneg {b : ℝ} {m : ℕ → ℝ} (hm : ∀ n ≥ 1, 0 ≤ m n) (k : ℕ) :
    0 ≤ skmStep b k * m k := by
  by_cases hk : k = 0 <;> [simp [hk]; exact mul_nonneg (skmStep_nonneg b k) (hm k (by omega))]

private lemma rpow_le_one_add_mul_sub_one {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a ^ b ≤ 1 + b * (a - 1) := by
  have hconv := (convexOn_rpow_left ha).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hb1) hb0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.rpow_zero, Real.rpow_one] at hconv
  linarith

private lemma rpow_add_one_sub_rpow_le_one {b x : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 1 ≤ x) :
    (x + 1) ^ b - x ^ b ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hber := rpow_le_one_add_mul_sub_one (by positivity : 0 < (x + 1) / x) hb0.le hb1
  have hmul : (x + 1) ^ b = x ^ b * ((x + 1) / x) ^ b := by
    rw [Real.div_rpow (by positivity) hx0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx0 b).ne']
  have hcalc : x ^ b * (1 + b * ((x + 1) / x - 1)) = x ^ b + b * x ^ (b - 1) := by
    rw [Real.rpow_sub hx0 b 1, Real.rpow_one]; field_simp; ring
  have hpow1 := Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr hb1)
  have hle := (mul_le_mul_of_nonneg_left hber (Real.rpow_pos_of_pos hx0 b).le).trans_eq hcalc
  rw [← hmul] at hle; nlinarith

private lemma bravo_b2_quad_step {b x a : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hx : 3 ≤ x)
    (ha_lo : 1 / x ≤ a) (ha_hi : a ≤ 1 - b * (x - 1) / x) :
    ((1 - a) ^ 2 * (1 - b / (x - 1) ^ 2) + a) * (1 + b / x) ≤ 1 - b / x ^ 2 := by
  set c := 1 - b / (x - 1) ^ 2; set u := 1 - a
  set u₀ := b * (x - 1) / x; set u₁ := (x - 1) / x
  have hx0 : 0 < x := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hc0 : 0 ≤ c := by
    have : b / (x - 1) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
    dsimp only [c]; linarith
  have hu_lo : u₀ ≤ u := by dsimp only [u, u₀]; linarith
  have hu_hi : u ≤ u₁ := by
    have : 1 - 1 / x = (x - 1) / x := by field_simp
    dsimp only [u, u₁]; linarith
  have hq0 : (c * u₀ ^ 2 + (1 - u₀)) * (1 + b / x) ≤ 1 - b / x ^ 2 := by
    have hd : (1 - b / x ^ 2) - (c * u₀ ^ 2 + (1 - u₀)) * (1 + b / x) =
        b * (1 - b) * ((x ^ 3 - 2 * x ^ 2 - x) + b * (x ^ 2 - 3 * x) - b ^ 2) / x ^ 3 := by
      dsimp only [c, u₀]; field_simp; ring
    have hn := mul_nonneg (mul_nonneg hb0.le (sub_nonneg.mpr hb1))
      (by nlinarith : 0 ≤ (x ^ 3 - 2 * x ^ 2 - x) + b * (x ^ 2 - 3 * x) - b ^ 2)
    linarith [div_nonneg hn (pow_nonneg hx0.le 3)]
  have hq1 : (c * u₁ ^ 2 + (1 - u₁)) * (1 + b / x) ≤ 1 - b / x ^ 2 := by
    have hd : (1 - b / x ^ 2) - (c * u₁ ^ 2 + (1 - u₁)) * (1 + b / x) =
        (1 - b) * (x ^ 2 - x - b) / x ^ 3 := by dsimp only [c, u₁]; field_simp; ring
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hb1) (by nlinarith : 0 ≤ x ^ 2 - x - b))
      (pow_nonneg hx0.le 3)]
  have hq_le : c * u ^ 2 + (1 - u) ≤ max (c * u₀ ^ 2 + (1 - u₀)) (c * u₁ ^ 2 + (1 - u₁)) := by
    by_cases hbeq : b = 1
    · rw [show u = u₁ by simp only [u₀, hbeq, one_mul] at hu_lo; dsimp only [u₁]; linarith]
      exact le_max_right _ _
    · have hgap : 0 < u₁ - u₀ := by
        rw [show u₁ - u₀ = (1 - b) * (x - 1) / x by dsimp only [u₀, u₁]; ring]
        exact div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hb1 hbeq)) (by linarith)) hx0
      have hid : (u₁ - u₀) * (c * u ^ 2 + (1 - u)) = (u₁ - u) * (c * u₀ ^ 2 + (1 - u₀)) +
          (u - u₀) * (c * u₁ ^ 2 + (1 - u₁)) - c * (u₁ - u₀) * (u - u₀) * (u₁ - u) := by ring
      have hr : 0 ≤ c * (u₁ - u₀) * (u - u₀) * (u₁ - u) := mul_nonneg
        (mul_nonneg (mul_nonneg hc0 hgap.le) (sub_nonneg.mpr hu_lo)) (sub_nonneg.mpr hu_hi)
      have h1 := mul_le_mul_of_nonneg_left
        (le_max_left (c * u₀ ^ 2 + (1 - u₀)) (c * u₁ ^ 2 + (1 - u₁))) (sub_nonneg.mpr hu_hi)
      have h2 := mul_le_mul_of_nonneg_left
        (le_max_right (c * u₀ ^ 2 + (1 - u₀)) (c * u₁ ^ 2 + (1 - u₁))) (sub_nonneg.mpr hu_lo)
      exact le_of_mul_le_mul_left (by linarith) hgap
  rw [show (1 - a) ^ 2 * (1 - b / (x - 1) ^ 2) + a = c * u ^ 2 + (1 - u) by
    dsimp only [c, u]; ring]
  have h1bx : 0 ≤ 1 + b / x := by positivity
  exact ((mul_le_mul_of_nonneg_right hq_le h1bx).trans_eq (max_mul_of_nonneg _ _ h1bx)).trans
    (max_le hq0 hq1)

private lemma sum_alphaProd_skmStep_sq_le_aux {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∀ n ≥ 1, ∑ k ∈ Finset.Icc 1 n, alphaProd (skmStep b) k n ^ 2 ≤
      skmStep b (n + 1) * (1 - b / ((n : ℝ) + 1) ^ 2) := by
  refine Nat.le_induction ?_ ?_
  · rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, alphaProd_self,
      show (1 : ℕ) + 1 = 2 by rfl, skmStep_succ, skmStep_succ]; norm_num
    have hlhs : ((2 : ℝ) ^ (-b)) ^ 2 = (3 : ℝ) ^ (-b) * (3 / 4 : ℝ) ^ b := by
      have h3ne : (3 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) b).ne'
      rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 2 = 4 by norm_num,
        Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_neg (by norm_num)]; field_simp
    have hber := rpow_le_one_add_mul_sub_one (by norm_num : (0 : ℝ) < 3 / 4) hb0.le hb1
    rw [hlhs]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro n hn ih
    set x : ℝ := (n : ℝ) + 2; set a : ℝ := skmStep b (n + 1)
    have hx3 : 3 ≤ x := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; dsimp [x]; linarith
    have hx0 : 0 < x := by linarith
    have ha_val : a = x ^ (-b) := by dsimp only [a, x]; rw [skmStep_succ]
    have hsum_rec : ∑ k ∈ Finset.Icc 1 (n + 1), alphaProd (skmStep b) k (n + 1) ^ 2 =
        (1 - a) ^ 2 * ∑ k ∈ Finset.Icc 1 n, alphaProd (skmStep b) k n ^ 2 + a ^ 2 := by
      rw [Icc_one_succ, Finset.sum_insert (by simp), alphaProd_self, Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [alphaProd_succ_right (skmStep b) (Finset.mem_Icc.mp hk).2, mul_pow]
    have hstep1 : ∑ k ∈ Finset.Icc 1 (n + 1), alphaProd (skmStep b) k (n + 1) ^ 2 ≤
        a * ((1 - a) ^ 2 * (1 - b / (x - 1) ^ 2) + a) := by
      have hm := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - a))
      rw [show (n : ℝ) + 1 = x - 1 by dsimp only [x]; ring] at hm
      rw [hsum_rec]; linarith [show a * ((1 - a) ^ 2 * (1 - b / (x - 1) ^ 2) + a) =
        (1 - a) ^ 2 * (a * (1 - b / (x - 1) ^ 2)) + a ^ 2 by ring]
    have ha_ratio : a = skmStep b (n + 2) * ((x + 1) / x) ^ b := by
      have hx1ne : (x + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) b).ne'
      rw [ha_val, skmStep_succ, show ((n + 1 : ℕ) : ℝ) + 2 = x + 1 by push_cast; dsimp [x]; ring,
        Real.div_rpow (by positivity) hx0.le, Real.rpow_neg hx0.le, Real.rpow_neg (by positivity)]
      field_simp
    have hber_ratio : ((x + 1) / x) ^ b ≤ 1 + b / x := by
      have := rpow_le_one_add_mul_sub_one (by positivity : 0 < (x + 1) / x) hb0.le hb1
      rw [show 1 + b * ((x + 1) / x - 1) = 1 + b / x by field_simp; ring] at this; exact this
    have ha_lo : 1 / x ≤ a := by
      rw [ha_val, Real.rpow_neg hx0.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0 b)
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hb1)
    have ha_hi : a ≤ 1 - b * (x - 1) / x := by
      have h1x : a = (1 / x) ^ b := by
        rw [ha_val, one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
      have := rpow_le_one_add_mul_sub_one (by positivity : 0 < 1 / x) hb0.le hb1
      rw [show 1 + b * (1 / x - 1) = 1 - b * (x - 1) / x by field_simp; ring] at this
      linarith
    have hpos_inner : 0 ≤ (1 - a) ^ 2 * (1 - b / (x - 1) ^ 2) + a := by
      have : b / (x - 1) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
      exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (skmStep_pos b n.succ_ne_zero).le
    have hstep2 : a * ((1 - a) ^ 2 * (1 - b / (x - 1) ^ 2) + a) ≤
        skmStep b (n + 2) * (1 - b / x ^ 2) := by
      conv_lhs => arg 1; rw [ha_ratio]
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (skmStep_nonneg b (n + 2))
      exact ((mul_le_mul_of_nonneg_right hber_ratio hpos_inner).trans_eq (mul_comm _ _)).trans
        (bravo_b2_quad_step hb0 hb1 hx3 ha_lo ha_hi)
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = x by push_cast; dsimp only [x]; ring]
    exact hstep1.trans hstep2

private lemma skmStep_rpow_le {b p : ℝ} (hb0 : 0 ≤ b) (hp0 : 0 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    skmStep b k ^ p ≤ (k : ℝ) ^ (-(p * b)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : skmStep b k ≤ (k : ℝ) ^ (-b) := by
    rw [skmStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos b)
      (Real.rpow_le_rpow hk_pos.le (by linarith) hb0)
  have h2 := Real.rpow_le_rpow (skmStep_nonneg b k) h1 hp0
  rwa [← Real.rpow_mul hk_pos.le, show (-b) * p = -(p * b) by ring] at h2

private lemma skmStep_succ_mul_one_sub_le {b : ℝ} (hb0 : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    skmStep b (n + 1) * (1 - skmStep b (n + 1)) ≤ ((n : ℝ) + 1) ^ (-b) := by
  have h1 := mul_le_of_le_one_right (skmStep_nonneg b (n + 1))
    (b := 1 - skmStep b (n + 1)) (by linarith [skmStep_nonneg b (n + 1)])
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (h1.trans (skmStep_antitone_pos hb0 hn (Nat.le_succ _))).trans_eq
    (by rw [skmStep_succ]; push_cast; ring_nf)

private lemma summable_of_nonneg_of_le_const_mul_rpow {f : ℕ → ℝ} {C p : ℝ} (hp : 1 < p)
    (hf0 : ∀ k, 0 ≤ f k) (hfc : ∀ k ≥ 1, f k ≤ C * (k : ℝ) ^ (-p)) : Summable f := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ hf0 (k + 1)) (fun k ↦ hfc (k + 1) (by omega)) ?_
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-p)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using
      Real.summable_one_div_nat_rpow.mpr hp
  exact ((summable_nat_add_iff 1).mpr hs).mul_left C

end Helpers

/-- Uniform `Icc 1 n` partial-sum upper bound from `Summable` of nonnegative terms. -/
theorem bdd_sum_Icc_of_summable {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hfs : Summable f) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k ≤ C :=
  ⟨∑' k, f k, tsum_nonneg hf0, fun n ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun _ _ _ ↦ hf0 _).trans
      (hfs.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ hf0 _)⟩

/-! ### Weight Monotonicity and Square-Sum Bounds (`lem:bravo b1`, `lem:bravo_b.2`) -/

section BravoBounds

/-- Monotonicity of `alphaProd (skmStep b) k n` in `k` (`lem:bravo b1`). -/
theorem alphaProd_skmStep_mono_left {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    alphaProd (skmStep b) k n ≤ alphaProd (skmStep b) (k + 1) n := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [alphaProd_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k' + 1 ≤ n) h),
    alphaProd_def, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
    show Finset.Icc (k' + 1 + 1) n = insert (k' + 2) (Finset.Icc (k' + 2 + 1) n) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (skmStep_le_one hb0.le j))
  rw [skmStep_succ, show k' + 1 + 1 = k' + 2 by ring, skmStep_succ,
    show ((k' + 1 : ℕ) : ℝ) + 2 = ((k' : ℝ) + 2) + 1 by push_cast; ring]
  set x : ℝ := (k' : ℝ) + 2
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hune : x ^ b ≠ 0 := (Real.rpow_pos_of_pos hx0 b).ne'
  have hvne : (x + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by linarith : 0 < x + 1) b).ne'
  have hsub := rpow_add_one_sub_rpow_le_one hb0 hb1 (by dsimp only [x]; linarith : 1 ≤ x)
  refine le_of_mul_le_mul_right ?_ (mul_pos (Real.rpow_pos_of_pos hx0 b)
    (Real.rpow_pos_of_pos (by linarith : 0 < x + 1) b))
  rw [Real.rpow_neg hx0.le, Real.rpow_neg (by linarith : 0 ≤ x + 1),
    show (x ^ b)⁻¹ * (1 - ((x + 1) ^ b)⁻¹) * (x ^ b * (x + 1) ^ b) = (x + 1) ^ b - 1 by
      field_simp, show ((x + 1) ^ b)⁻¹ * (x ^ b * (x + 1) ^ b) = x ^ b by field_simp]
  linarith

/-- Ordering `α_{j,n} ≤ α_{k,n}` for `1 ≤ j ≤ k ≤ n` (`lem:bravo b1`). -/
theorem alphaProd_skmStep_le_of_le {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {j k n : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n) :
    alphaProd (skmStep b) j n ≤ alphaProd (skmStep b) k n := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (alphaProd_skmStep_mono_left hb0 hb1 (by omega) hkn)

/-- Upper bound `α_{k,n} ≤ α_n` for `1 ≤ k ≤ n` (`lem:bravo b1`). -/
theorem alphaProd_skmStep_le_skmStep {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : alphaProd (skmStep b) k n ≤ skmStep b n := by
  simpa using alphaProd_skmStep_le_of_le hb0 hb1 hk hkn le_rfl

/-- Sum-of-squares bound `∑_{k=1}^n α_{k,n}^2 ≤ α_{n+1}` for `0 < b ≤ 1` and `n ≥ 1`
(`lem:bravo_b.2`). -/
theorem sum_alphaProd_skmStep_sq_le {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, alphaProd (skmStep b) k n ^ 2 ≤ skmStep b (n + 1) :=
  (sum_alphaProd_skmStep_sq_le_aux hb0 hb1 n hn).trans
    (mul_le_of_le_one_right (skmStep_nonneg b (n + 1)) (sub_le_self _ (by positivity)))

end BravoBounds

/-! ### Effective Clock `τ_n` Bounds and Limits (`eq: tau_n order`) -/

section TauClockOrders

/-- `τ_n ≤ ∑_{k=1}^n α_k`. -/
theorem tauClock_skmStep_le_sum (b : ℝ) (n : ℕ) :
    tauClock (skmStep b) n ≤ ∑ k ∈ Finset.Icc 1 n, skmStep b k := by
  rw [tauClock_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_of_le_one_right (skmStep_nonneg b k) (by linarith [skmStep_nonneg b k])

/-- Lower comparison `(1 - 2 ^ (-b)) * ∑_{k=1}^n α_k ≤ τ_n` for `0 ≤ b`. -/
theorem one_sub_two_rpow_mul_sum_skmStep_le_tauClock {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) :
    (1 - (2 : ℝ) ^ (-b)) * ∑ k ∈ Finset.Icc 1 n, skmStep b k ≤ tauClock (skmStep b) n := by
  rw [tauClock_def, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hle : skmStep b k ≤ (2 : ℝ) ^ (-b) := by
    simpa [skmStep_succ] using skmStep_antitone_pos hb0 le_rfl (Finset.mem_Icc.mp hk).1
  exact (mul_le_mul_of_nonneg_right (by linarith : 1 - (2 : ℝ) ^ (-b) ≤ 1 - skmStep b k)
    (skmStep_nonneg b k)).trans_eq (mul_comm _ _)

/-- Upper comparison `∑_{k=1}^n α_k ≤ (1 - 2 ^ (-b))⁻¹ * τ_n` for `0 < b`. -/
theorem sum_skmStep_le_inv_one_sub_mul_tauClock {b : ℝ} (hb0 : 0 < b) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, skmStep b k ≤ (1 - (2 : ℝ) ^ (-b))⁻¹ * tauClock (skmStep b) n := by
  have hc : 0 < 1 - (2 : ℝ) ^ (-b) :=
    sub_pos.mpr (by simpa [skmStep_succ] using skmStep_lt_one hb0 1)
  exact (le_inv_mul_iff₀ hc).mpr (one_sub_two_rpow_mul_sum_skmStep_le_tauClock hb0.le n)

/-- For `b = 1`, `∑_{k=1}^n α_k ≤ 2 * τ_n`. -/
theorem sum_skmStep_le_two_mul_tauClock_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, skmStep 1 k ≤ 2 * tauClock (skmStep 1) n := by
  have h := sum_skmStep_le_inv_one_sub_mul_tauClock one_pos n; norm_num at h; exact h

/-- Upper bound `τ_n ≤ n ^ (1 - b) / (1 - b)` for `0 < b < 1`, `n ≥ 1` (`eq: tau_n order`). -/
theorem tauClock_skmStep_le_rpow {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {n : ℕ} (hn : 1 ≤ n) :
    tauClock (skmStep b) n ≤ (n : ℝ) ^ (1 - b) / (1 - b) := by
  have hb1' : 0 < 1 - b := sub_pos.mpr hb1
  induction n, hn using Nat.le_induction with
  | base =>
    rw [tauClock_one, skmStep_succ]; simp only [Nat.cast_one, Real.one_rpow]
    have ha1 : (2 : ℝ) ^ (-b) ≤ 1 := by simpa [skmStep_succ] using skmStep_le_one hb0.le 1
    nlinarith [(one_le_div hb1').mpr (by linarith : 1 - b ≤ 1),
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-b)]
  | succ n hn ih =>
    rw [tauClock_succ]
    have hber := rpow_le_one_add_mul_sub_one (by positivity : (0 : ℝ) < n / (n + 1))
      hb1'.le (by linarith)
    rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity) (1 - b)] at hber
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ (1 - b) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hber hpos.le
    rw [div_mul_cancel₀ _ hpos.ne', show (1 + (1 - b) * ((n : ℝ) / (n + 1) - 1)) *
        ((n : ℝ) + 1) ^ (1 - b) = ((n : ℝ) + 1) ^ (1 - b) - (1 - b) * ((n : ℝ) + 1) ^ (-b) by
      rw [show (n : ℝ) / (n + 1) - 1 = -1 / (n + 1) by field_simp; ring,
        show ((n : ℝ) + 1) ^ (-b) = ((n : ℝ) + 1) ^ (1 - b) / (n + 1) by
          rw [show -b = (1 - b) - 1 by ring, Real.rpow_sub (by positivity), Real.rpow_one]]
      field_simp; ring] at hmul
    have hdiff := (le_div_iff₀' hb1').mpr (by
      linarith : (1 - b) * ((n : ℝ) + 1) ^ (-b) ≤ ((n : ℝ) + 1) ^ (1 - b) - (n : ℝ) ^ (1 - b))
    rw [sub_div] at hdiff; push_cast; linarith [skmStep_succ_mul_one_sub_le hb0.le hn]

/-- Upper bound `τ_n ≤ log n + 1 / 2` for `b = 1` and `n ≥ 1`. -/
theorem tauClock_skmStep_one_le_log_add_half {n : ℕ} (hn : 1 ≤ n) :
    tauClock (skmStep 1) n ≤ Real.log n + 1 / 2 := by
  induction n, hn using Nat.le_induction with
  | base => rw [tauClock_one, skmStep_succ]; norm_num
  | succ n hn ih =>
    rw [tauClock_succ]
    have hterm : skmStep 1 (n + 1) * (1 - skmStep 1 (n + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      simpa [Real.rpow_neg_one, one_div] using skmStep_succ_mul_one_sub_le zero_le_one hn
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1))
    rw [Real.log_div (Nat.cast_pos.mpr hn).ne' (by positivity),
      show (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) by field_simp; ring] at hlog
    push_cast; linarith

/-- Upper bound `τ_n ≤ 2 * log n` for `b = 1` and `n ≥ 2` (`eq: tau_n order`). -/
theorem tauClock_skmStep_one_le_log {n : ℕ} (hn : 2 ≤ n) :
    tauClock (skmStep 1) n ≤ 2 * Real.log n := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at hh
  have hlogn : 1 / 2 ≤ Real.log n := (by linarith : 1 / 2 ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  linarith [tauClock_skmStep_one_le_log_add_half (by omega : 1 ≤ n)]

/-- Polynomial lower bound `c * n ^ (1 - b) ≤ τ_n` for `0 < b`. -/
theorem rpow_le_tauClock_skmStep {b : ℝ} (hb0 : 0 < b) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - b) ≤ tauClock (skmStep b) n := by
  have h2b : (2 : ℝ) ^ (-b) < 1 := by simpa [skmStep_succ] using skmStep_lt_one hb0 1
  refine ⟨(1 - (2 : ℝ) ^ (-b)) * (2 : ℝ) ^ (-b),
    mul_pos (sub_pos.mpr h2b) (Real.rpow_pos_of_pos (by norm_num) (-b)), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : (2 : ℝ) ^ (-b) * (n : ℝ) ^ (1 - b) ≤ ∑ k ∈ Finset.Icc 1 n, skmStep b k := by
    calc (2 : ℝ) ^ (-b) * (n : ℝ) ^ (1 - b)
        = ∑ _k ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-b) * (n : ℝ) ^ (-b) := by
          simp [Nat.card_Icc, show (1 - b : ℝ) = 1 + -b by ring, Real.rpow_add hn_pos]; ring
      _ ≤ ∑ k ∈ Finset.Icc 1 n, skmStep b k := Finset.sum_le_sum fun k hk ↦ by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [skmStep_succ, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity), ← mul_inv, ← Real.mul_rpow (by norm_num) hn_pos.le]
          refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ hb0.le)
          have : (k' + 1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          linarith
  linarith [one_sub_two_rpow_mul_sum_skmStep_le_tauClock hb0.le n,
    mul_le_mul_of_nonneg_left hsum (sub_pos.mpr h2b).le]

/-- Logarithmic lower bound `c * log n ≤ τ_n` for `b = 1`. -/
theorem log_le_tauClock_skmStep_one :
    ∃ c > 0, ∀ n : ℕ, 2 ≤ n → c * Real.log n ≤ tauClock (skmStep 1) n := by
  refine ⟨1 / 4, by norm_num, fun n hn ↦ ?_⟩
  have hlog_sum : ∀ m : ℕ, Real.log ((m : ℝ) + 2) - Real.log 2 ≤
      ∑ k ∈ Finset.Icc 1 m, skmStep 1 k := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Icc_one_succ, Finset.sum_insert (by simp), skmStep_succ, Real.rpow_neg (by positivity),
        Real.rpow_one]
      have hst := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m + 3) / (m + 2))
      rw [Real.log_div (by positivity) (by positivity),
        show ((m : ℝ) + 3) / (m + 2) - 1 = ((m : ℝ) + 2)⁻¹ by field_simp; ring] at hst
      rw [show ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 by push_cast; ring]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr := Real.log_le_log (Real.sqrt_pos.mpr hn_pos)
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩ : Real.sqrt n ≤ ((n : ℝ) + 2) / 2)
  rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos, Real.log_div (by positivity) (by norm_num)] at hr
  have hlow := one_sub_two_rpow_mul_sum_skmStep_le_tauClock zero_le_one n
  norm_num at hlow; linarith [hlog_sum n]

/-- Divergence `τ_n → ∞` for `0 < b ≤ 1`. -/
theorem tendsto_tauClock_skmStep_atTop {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Tendsto (tauClock (skmStep b)) atTop atTop := by
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · obtain ⟨c, hc, hle⟩ := rpow_le_tauClock_skmStep hb0
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun n hn ↦ hle n hn)
      (Tendsto.const_mul_atTop hc
        ((tendsto_rpow_atTop (sub_pos.mpr hb_lt)).comp tendsto_natCast_atTop_atTop))
  · obtain ⟨c, hc, hle⟩ := log_le_tauClock_skmStep_one
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn ↦ hle n hn)
      (Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tauClock_skmStep_one_le_sixteen_rpow {n : ℕ} (hn : 1 ≤ n) :
    tauClock (skmStep 1) n ≤ 16 * (n : ℝ) ^ (1 / 8 : ℝ) := by
  linarith [tauClock_skmStep_one_le_log_add_half hn,
    Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 1 / 8),
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num : (0 : ℝ) ≤ 1 / 8)]

/-- Convergence `α_n * τ_n → 0` for `1 / 2 < b ≤ 1`. -/
theorem tendsto_skmStep_mul_tauClock_zero {b : ℝ} (hb : 1 / 2 < b) (hb1 : b ≤ 1) :
    Tendsto (fun n ↦ skmStep b n * tauClock (skmStep b) n) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  have ht : ∀ C q : ℝ, (∀ k ≥ 1, tauClock (skmStep b) k ≤ C * (k : ℝ) ^ q) → 0 < b - q →
      Tendsto (fun n ↦ skmStep b n * tauClock (skmStep b) n) atTop (𝓝 0) := fun C q hτ hbq ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_neg_atTop hbq).comp tendsto_natCast_atTop_atTop).const_mul C)
      (Eventually.of_forall fun n ↦ mul_nonneg (skmStep_nonneg b n)
        (tauClock_skmStep_nonneg hb0.le n))
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have h1 := mul_le_mul (by simpa using skmStep_rpow_le (p := 1) hb0.le zero_le_one hn)
          (hτ n hn) (tauClock_skmStep_nonneg hb0.le n) (by positivity)
        rwa [mul_left_comm, ← Real.rpow_add (Nat.cast_pos.mpr hn),
          show -b + q = -(b - q) by ring] at h1)
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · exact ht (1 - b)⁻¹ (1 - b)
      (fun k hk ↦ (tauClock_skmStep_le_rpow hb0 hb_lt hk).trans_eq (div_eq_inv_mul _ _))
      (by linarith)
  · exact ht 16 (1 / 8) (fun _ hk ↦ tauClock_skmStep_one_le_sixteen_rpow hk) (by norm_num)

end TauClockOrders

/-! ### Learning-Rate Series (`lem:lr`) -/

section LearningRateSeries

private lemma summable_skmStep_rpow_mul_tauClock_pow_of {b p C q : ℝ} {m : ℕ}
    (hb0 : 0 ≤ b) (hp0 : 0 ≤ p) (hpq : 1 < p * b - (m : ℝ) * q)
    (hτ : ∀ k ≥ 1, tauClock (skmStep b) k ≤ C * (k : ℝ) ^ q) :
    Summable (fun k ↦ skmStep b k ^ p * tauClock (skmStep b) k ^ m) := by
  refine summable_of_nonneg_of_le_const_mul_rpow (C := C ^ m) (p := p * b - (m : ℝ) * q) hpq
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (skmStep_nonneg b k) _)
      (pow_nonneg (tauClock_skmStep_nonneg hb0 k) m)) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hτm : tauClock (skmStep b) k ^ m ≤ C ^ m * (k : ℝ) ^ ((m : ℝ) * q) := by
    have h := pow_le_pow_left₀ (tauClock_skmStep_nonneg hb0 k) (hτ k hk) m
    rwa [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ q) m, ← Real.rpow_mul hk_pos.le,
      mul_comm q (m : ℝ)] at h
  refine (mul_le_mul (skmStep_rpow_le hb0 hp0 hk) hτm
    (pow_nonneg (tauClock_skmStep_nonneg hb0 k) m) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hk_pos]; congr 2; ring

private lemma summable_skmStep_rpow_mul_tauClock_pow {b p : ℝ} {m : ℕ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hp0 : 0 ≤ p)
    (hlt : b < 1 → 1 < p * b - (m : ℝ) * (1 - b))
    (heq : b = 1 → 1 < p - (m : ℝ) * (1 / 8 : ℝ)) :
    Summable (fun k ↦ skmStep b k ^ p * tauClock (skmStep b) k ^ m) := by
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · exact summable_skmStep_rpow_mul_tauClock_pow_of hb0.le hp0 (hlt hb_lt) fun k hk ↦
      (tauClock_skmStep_le_rpow hb0 hb_lt hk).trans_eq (div_eq_inv_mul _ _)
  · exact summable_skmStep_rpow_mul_tauClock_pow_of zero_le_one hp0 (by simpa using heq rfl)
      fun _ hk ↦ tauClock_skmStep_one_le_sixteen_rpow hk

/-- Summability of `α_k^2 * τ_k` for `4 / 5 < b ≤ 1` (`eq: ai2 ti`). -/
theorem summable_skmStep_sq_mul_tauClock {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k ^ 2 * tauClock (skmStep b) k) := by
  simpa using summable_skmStep_rpow_mul_tauClock_pow (p := 2) (m := 1)
    (by linarith) hb1 (by norm_num) (fun _ ↦ by push_cast; linarith) (fun _ ↦ by norm_num)

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k^2 * τ_k` (`eq: ai2 ti`). -/
theorem bdd_sum_skmStep_sq_mul_tauClock {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k ^ 2 * tauClock (skmStep b) k ≤ C :=
  bdd_sum_Icc_of_summable
    (fun k ↦ mul_nonneg (sq_nonneg _) (tauClock_skmStep_nonneg (by linarith) k))
    (summable_skmStep_sq_mul_tauClock hb45 hb1)

/-- Summability of `α_k^2 * τ_k^2` for `4 / 5 < b ≤ 1` (`eq: ai2 ti2`). -/
theorem summable_skmStep_sq_mul_tauClock_sq {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k ^ 2 * tauClock (skmStep b) k ^ 2) := by
  simpa using summable_skmStep_rpow_mul_tauClock_pow (p := 2) (m := 2)
    (by linarith) hb1 (by norm_num) (fun _ ↦ by push_cast; linarith) (fun _ ↦ by norm_num)

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k^2 * τ_k^2` (`eq: ai2 ti2`). -/
theorem bdd_sum_skmStep_sq_mul_tauClock_sq {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k ^ 2 * tauClock (skmStep b) k ^ 2 ≤ C :=
  bdd_sum_Icc_of_summable (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (summable_skmStep_sq_mul_tauClock_sq hb45 hb1)

/-- Summability of `α_k^{3/2} * τ_k` for `4 / 5 < b ≤ 1`. -/
theorem summable_skmStep_rpow_three_halves_mul_tauClock {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) k) := by
  simpa using summable_skmStep_rpow_mul_tauClock_pow (p := 3 / 2) (m := 1)
    (by linarith) hb1 (by norm_num) (fun _ ↦ by push_cast; linarith) (fun _ ↦ by norm_num)

/-- Summability of `α_k^{3/2} * τ_{k-1}` for `4 / 5 < b ≤ 1` (`eq: ai32 ti`). -/
theorem summable_skmStep_rpow_three_halves_mul_tauClock_pred {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) (k - 1)) := by
  have hb0 : 0 ≤ b := by linarith
  refine (summable_skmStep_rpow_three_halves_mul_tauClock hb45 hb1).of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (skmStep_nonneg b k) _) (tauClock_skmStep_nonneg hb0 _))
    (fun k ↦ mul_le_mul_of_nonneg_left (tauClock_skmStep_mono hb0 (Nat.sub_le k 1))
      (Real.rpow_nonneg (skmStep_nonneg b k) _))

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k^{3/2} * τ_{k-1}` (`eq: ai32 ti`). -/
theorem bdd_sum_skmStep_rpow_three_halves_mul_tauClock_pred {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) (k - 1) ≤ C :=
  bdd_sum_Icc_of_summable (fun k ↦ mul_nonneg (Real.rpow_nonneg (skmStep_nonneg b k) _)
    (tauClock_skmStep_nonneg (by linarith) (k - 1)))
    (summable_skmStep_rpow_three_halves_mul_tauClock_pred hb45 hb1)

/-- Summability of `|α_k - α_{k+1}| * τ_k` for `4 / 5 < b ≤ 1` (`eq: abs ai ti`). -/
theorem summable_abs_skmStep_sub_succ_mul_tauClock {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ |skmStep b k - skmStep b (k + 1)| * tauClock (skmStep b) k) := by
  have hb0 : 0 ≤ b := by linarith
  have hsq : Summable (fun k ↦ skmStep b (k + 1) ^ 2) := (summable_nat_add_iff 1).mpr (by
    simpa using summable_skmStep_rpow_mul_tauClock_pow (p := 2) (m := 0)
      (by linarith) hb1 (by norm_num) (fun _ ↦ by push_cast; linarith) (fun _ ↦ by norm_num))
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, |skmStep b k - skmStep b (k + 1)| * tauClock (skmStep b) k ≤
        skmStep b 1 * tauClock (skmStep b) 1 - skmStep b n * tauClock (skmStep b) n +
          ∑ k ∈ Finset.range n, skmStep b (k + 1) ^ 2 := by
    intro n; induction n with
    | zero =>
      simp only [Finset.sum_range_zero, skmStep_zero, tauClock_zero, mul_zero, sub_zero, add_zero]
      exact mul_nonneg (skmStep_nonneg b 1) (tauClock_skmStep_nonneg hb0 1)
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      cases n with
      | zero => simp [sq_nonneg]
      | succ n =>
        rw [abs_of_nonneg (sub_nonneg.mpr
          (skmStep_antitone_pos hb0 (by omega) (Nat.le_succ _)))]
        have hinc : skmStep b (n + 2) * (tauClock (skmStep b) (n + 2) -
            tauClock (skmStep b) (n + 1)) ≤ skmStep b (n + 2) ^ 2 := by
          rw [tauClock_succ, add_sub_cancel_left, ← mul_assoc, ← sq]
          exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [skmStep_nonneg b (n + 2)])
        linarith
  refine summable_of_sum_range_le
    (fun k ↦ mul_nonneg (abs_nonneg _) (tauClock_skmStep_nonneg hb0 k))
    (c := skmStep b 1 * tauClock (skmStep b) 1 + ∑' k, skmStep b (k + 1) ^ 2) fun n ↦ ?_
  have hn0 : 0 ≤ skmStep b n * tauClock (skmStep b) n :=
    mul_nonneg (skmStep_nonneg b n) (tauClock_skmStep_nonneg hb0 n)
  linarith [htel n, hsq.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _]

/-- Uniform partial-sum bound for `∑_{k=0}^{n-1} |α_k - α_{k+1}| * τ_k` (`eq: abs ai ti`). -/
theorem bdd_sum_abs_skmStep_sub_succ_mul_tauClock {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∑ k ∈ Finset.range n, |skmStep b k - skmStep b (k + 1)| * tauClock (skmStep b) k ≤ C := by
  have hf0 : ∀ k, 0 ≤ |skmStep b k - skmStep b (k + 1)| * tauClock (skmStep b) k := fun k ↦
    mul_nonneg (abs_nonneg _) (tauClock_skmStep_nonneg (by linarith) k)
  exact ⟨_, tsum_nonneg hf0, fun n ↦
    (summable_abs_skmStep_sub_succ_mul_tauClock hb45 hb1).sum_le_tsum
      (Finset.range n) fun _ _ ↦ hf0 _⟩

/-- Summability of `α_k^2 * ∑_{j=1}^k α_j τ_j` for `4 / 5 < b ≤ 1`. -/
theorem summable_skmStep_sq_mul_sum_skmStep_mul_tauClock_self {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦
      skmStep b k ^ 2 * ∑ j ∈ Finset.Icc 1 k, skmStep b j * tauClock (skmStep b) j) := by
  have hb0 : 0 < b := by linarith
  refine ((summable_skmStep_sq_mul_tauClock_sq hb45 hb1).mul_left
    (1 - (2 : ℝ) ^ (-b))⁻¹).of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (skmStep_nonneg b j) (tauClock_skmStep_nonneg hb0.le j))) fun k ↦ ?_
  have h1 : ∑ j ∈ Finset.Icc 1 k, skmStep b j * tauClock (skmStep b) j ≤
      tauClock (skmStep b) k * ∑ j ∈ Finset.Icc 1 k, skmStep b j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ (mul_le_mul_of_nonneg_left
      (tauClock_skmStep_mono hb0.le (Finset.mem_Icc.mp hj).2) (skmStep_nonneg b j)).trans_eq
      (mul_comm _ _)
  have h2 := mul_le_mul_of_nonneg_left (sum_skmStep_le_inv_one_sub_mul_tauClock hb0 k)
    (tauClock_skmStep_nonneg hb0.le k)
  exact (mul_le_mul_of_nonneg_left (by nlinarith [sq (tauClock (skmStep b) k)] :
    ∑ j ∈ Finset.Icc 1 k, skmStep b j * tauClock (skmStep b) j ≤
      (1 - (2 : ℝ) ^ (-b))⁻¹ * tauClock (skmStep b) k ^ 2) (sq_nonneg _)).trans_eq (by ring)

/-- Summability of `α_k^2 * ∑_{j=1}^{k-1} α_j τ_j` for `4 / 5 < b ≤ 1` (`eq: ai2 sum aj tj`). -/
theorem summable_skmStep_sq_mul_sum_skmStep_mul_tauClock {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦
      skmStep b k ^ 2 * ∑ j ∈ Finset.Icc 1 (k - 1), skmStep b j * tauClock (skmStep b) j) := by
  have hb0 : 0 ≤ b := by linarith
  exact (summable_skmStep_sq_mul_sum_skmStep_mul_tauClock_self hb45 hb1).of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (skmStep_nonneg b j) (tauClock_skmStep_nonneg hb0 j)))
    fun k ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le k 1))
        fun j _ _ ↦ mul_nonneg (skmStep_nonneg b j) (tauClock_skmStep_nonneg hb0 j)) (sq_nonneg _)

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k^2 * ∑_{j=1}^{k-1} α_j τ_j`
(`eq: ai2 sum aj tj`). -/
theorem bdd_sum_skmStep_sq_mul_sum_skmStep_mul_tauClock {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n,
      skmStep b k ^ 2 * ∑ j ∈ Finset.Icc 1 (k - 1), skmStep b j * tauClock (skmStep b) j ≤ C :=
  bdd_sum_Icc_of_summable (fun k ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (skmStep_nonneg b j) (tauClock_skmStep_nonneg (by linarith) j)))
    (summable_skmStep_sq_mul_sum_skmStep_mul_tauClock hb45 hb1)

/-- Summability of `α_k * √(∑_{j=1}^{k-1} α_{j,k-1}^2 τ_j^2)` for `4 / 5 < b ≤ 1`. -/
theorem summable_skmStep_mul_sqrt_sum_alphaProd_sq_mul_tauClock_sq' {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k * Real.sqrt (∑ j ∈ Finset.Icc 1 (k - 1),
      alphaProd (skmStep b) j (k - 1) ^ 2 * tauClock (skmStep b) j ^ 2)) := by
  have hb0 : 0 < b := by linarith
  refine (summable_skmStep_rpow_three_halves_mul_tauClock_pred hb45 hb1).of_nonneg_of_le
    (fun k ↦ mul_nonneg (skmStep_nonneg b k) (Real.sqrt_nonneg _)) fun k ↦ ?_
  by_cases hk : k ≤ 1
  · simp only [show k - 1 = 0 by omega, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty,
      Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (skmStep_nonneg b k) _) (tauClock_skmStep_nonneg hb0.le 0)
  · have hbr := sum_alphaProd_skmStep_sq_le hb0 hb1 (by omega : 1 ≤ k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hbr
    have hsum : ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) ^ 2 *
        tauClock (skmStep b) j ^ 2 ≤ tauClock (skmStep b) (k - 1) ^ 2 * skmStep b k := by
      refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tauClock_skmStep_nonneg hb0.le j)
          (tauClock_skmStep_mono hb0.le (Finset.mem_Icc.mp hj).2) 2) (sq_nonneg _)).trans ?_
      rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hbr (sq_nonneg _)
    have hsqrt : Real.sqrt (∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) ^ 2 *
        tauClock (skmStep b) j ^ 2) ≤ tauClock (skmStep b) (k - 1) * Real.sqrt (skmStep b k) :=
      (Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (tauClock_skmStep_nonneg hb0.le (k - 1))])
    have hrpow : skmStep b k * Real.sqrt (skmStep b k) = skmStep b k ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (skmStep_pos b (by omega : k ≠ 0)), Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hsqrt (skmStep_nonneg b k)).trans_eq (by rw [← hrpow]; ring)

/-- Summability of `α_k * √(∑_{j=1}^{k-1} α_{j,k-1}^2 τ_{j-1}^2)` for `4 / 5 < b ≤ 1`
(`eq: ai aj^2 tj^2`). -/
theorem summable_skmStep_mul_sqrt_sum_alphaProd_sq_mul_tauClock_sq {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    Summable (fun k ↦ skmStep b k * Real.sqrt (∑ j ∈ Finset.Icc 1 (k - 1),
      alphaProd (skmStep b) j (k - 1) ^ 2 * tauClock (skmStep b) (j - 1) ^ 2)) := by
  have hb0 : 0 ≤ b := by linarith
  refine (summable_skmStep_mul_sqrt_sum_alphaProd_sq_mul_tauClock_sq' hb45 hb1).of_nonneg_of_le
    (fun k ↦ mul_nonneg (skmStep_nonneg b k) (Real.sqrt_nonneg _)) fun k ↦
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tauClock_skmStep_nonneg hb0 (j - 1))
          (tauClock_skmStep_mono hb0 (Nat.sub_le j 1)) 2) (sq_nonneg _))) (skmStep_nonneg b k)

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k * √(∑_{j=1}^{k-1} α_{j,k-1}^2 τ_{j-1}^2)`
(`eq: ai aj^2 tj^2`). -/
theorem bdd_sum_skmStep_mul_sqrt_sum_alphaProd_sq_mul_tauClock_sq {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k *
      Real.sqrt (∑ j ∈ Finset.Icc 1 (k - 1),
        alphaProd (skmStep b) j (k - 1) ^ 2 * tauClock (skmStep b) (j - 1) ^ 2) ≤ C :=
  bdd_sum_Icc_of_summable (fun k ↦ mul_nonneg (skmStep_nonneg b k) (Real.sqrt_nonneg _))
    (summable_skmStep_mul_sqrt_sum_alphaProd_sq_mul_tauClock_sq hb45 hb1)

end LearningRateSeries

/-! ### Additive-Noise Learning-Rate Estimates (`lem: e1 lr`) -/

section AdditiveNoiseRates

private lemma sum_one_div_sqrt_le (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, 1 / Real.sqrt j ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have hprod : Real.sqrt m * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 / 2 :=
      (Real.sqrt_mul (Nat.cast_nonneg m) _).symm.trans_le
        (Real.sqrt_le_iff.mpr ⟨by positivity, by push_cast; nlinarith⟩)
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt m :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by nlinarith)
    linarith

private lemma summable_skmStep_mul_of_le_const_mul_rpow {b q C : ℝ} (hb0 : 0 ≤ b)
    (hbq : 1 < b + q) {m : ℕ → ℝ} (hm_nn : ∀ n ≥ 1, 0 ≤ m n)
    (hm_bd : ∀ n ≥ 1, m n ≤ C * (n : ℝ) ^ (-q)) :
    Summable (fun k ↦ skmStep b k * m k) := by
  refine summable_of_nonneg_of_le_const_mul_rpow (C := C) (p := b + q) hbq
    (skmStep_mul_nonneg hm_nn) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine (mul_le_mul (by simpa using skmStep_rpow_le (p := 1) hb0 zero_le_one hk)
    (hm_bd k hk) (hm_nn k hk) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hk_pos]; congr 2; ring

/-- Deterministic first-moment `O(1 / √n)` bound from a `O(1 / n)` second-moment bound
(`eq: first moment`). -/
theorem seq_first_moment_le_div_sqrt {m₁ m₂ : ℕ → ℝ}
    (hm₁_nn : ∀ n ≥ 1, 0 ≤ m₁ n) (hm₁_sq : ∀ n ≥ 1, m₁ n ^ 2 ≤ m₂ n)
    (hm₂_bound : ∃ C ≥ 0, ∀ n ≥ 1, m₂ n ≤ C / (n : ℝ)) :
    ∃ C₁ ≥ 0, ∀ n ≥ 1, m₁ n ≤ C₁ / Real.sqrt n := by
  obtain ⟨C, hC0, hC⟩ := hm₂_bound
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun n hn ↦ ?_⟩
  have h2 := Real.sqrt_le_sqrt ((hm₁_sq n hn).trans (hC n hn))
  rwa [Real.sqrt_sq (hm₁_nn n hn), Real.sqrt_div hC0] at h2

/-- Deterministic summability of `α_k * m₁ k` when `m₁ k ≤ C₁ / √k` (`eq: e1 lr ake1`). -/
theorem summable_skmStep_mul_of_le_div_sqrt {b : ℝ} (hb45 : 4 / 5 < b)
    {m₁ : ℕ → ℝ} (hm₁_nn : ∀ n ≥ 1, 0 ≤ m₁ n)
    (hm₁_bound : ∃ C₁ ≥ 0, ∀ n ≥ 1, m₁ n ≤ C₁ / Real.sqrt n) :
    Summable (fun k ↦ skmStep b k * m₁ k) := by
  obtain ⟨C₁, _, hbd⟩ := hm₁_bound
  refine summable_skmStep_mul_of_le_const_mul_rpow (q := 1 / 2) (C := C₁) (by linarith)
    (by linarith) hm₁_nn fun n hn ↦ (hbd n hn).trans_eq ?_
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]

/-- Deterministic summability of `α_k * m₂ k` when `m₂ k ≤ C / k` (`eq: e1 lr akek2`). -/
theorem summable_skmStep_mul_of_le_div {b : ℝ} (hb45 : 4 / 5 < b)
    {m₂ : ℕ → ℝ} (hm₂_nn : ∀ n ≥ 1, 0 ≤ m₂ n)
    (hm₂_bound : ∃ C ≥ 0, ∀ n ≥ 1, m₂ n ≤ C / (n : ℝ)) :
    Summable (fun k ↦ skmStep b k * m₂ k) := by
  obtain ⟨C, _, hbd⟩ := hm₂_bound
  refine summable_skmStep_mul_of_le_const_mul_rpow (q := 1) (C := C) (by linarith) (by linarith)
    hm₂_nn fun n hn ↦ (hbd n hn).trans_eq (by rw [div_eq_mul_inv, Real.rpow_neg_one])

/-- Deterministic summability of `α_k^2 * m₂ k` when `m₂ k ≤ C / k` (`eq: e1 lr ak2ek2`). -/
theorem summable_skmStep_sq_mul_of_le_div {b : ℝ} (hb45 : 4 / 5 < b)
    {m₂ : ℕ → ℝ} (hm₂_nn : ∀ n ≥ 1, 0 ≤ m₂ n)
    (hm₂_bound : ∃ C ≥ 0, ∀ n ≥ 1, m₂ n ≤ C / (n : ℝ)) :
    Summable (fun k ↦ skmStep b k ^ 2 * m₂ k) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_skmStep_mul_of_le_div hb45 hm₂_nn hm₂_bound)
  · intro k; rw [sq, mul_assoc]
    exact mul_nonneg (skmStep_nonneg b k) (skmStep_mul_nonneg hm₂_nn k)
  · intro k; rw [sq, mul_assoc]
    exact mul_le_of_le_one_left (skmStep_mul_nonneg hm₂_nn k) (skmStep_le_one (by linarith) k)

/-- Deterministic summability of `α_k * ∑_{j=1}^{k-1} α_{j,k-1} * m₁ j`
(`eq: e1 lr ak sum ake1`). -/
theorem summable_skmStep_mul_sum_alphaProd_mul_of_le_div_sqrt {b : ℝ}
    (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) {m₁ : ℕ → ℝ} (hm₁_nn : ∀ n ≥ 1, 0 ≤ m₁ n)
    (hm₁_bound : ∃ C₁ ≥ 0, ∀ n ≥ 1, m₁ n ≤ C₁ / Real.sqrt n) :
    Summable (fun k ↦ skmStep b k *
      ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) * m₁ j) := by
  obtain ⟨C₁, hC₁, hbound⟩ := hm₁_bound
  have hb0 : 0 < b := by linarith
  have hsnn : ∀ k, 0 ≤ ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) * m₁ j :=
    fun k ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg (alphaProd_skmStep_nonneg hb0.le j (k - 1))
      (hm₁_nn j (Finset.mem_Icc.mp hj).1)
  refine summable_of_nonneg_of_le_const_mul_rpow (C := 2 * C₁) (p := 2 * b - 1 / 2)
    (by linarith) (fun k ↦ mul_nonneg (skmStep_nonneg b k) (hsnn k)) fun k hk ↦ ?_
  by_cases hk1 : k ≤ 1
  · simp only [show k - 1 = 0 by omega, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty,
      mul_zero]; positivity
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hα_pred : skmStep b (k - 1) = (k : ℝ) ^ (-b) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
      rw [hm, skmStep_succ, show ((m : ℝ) + 2) = k by exact_mod_cast (by omega : m + 2 = k)]
    have h1 : ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) * m₁ j ≤
        skmStep b (k - 1) * C₁ * ∑ j ∈ Finset.Icc 1 (k - 1), 1 / Real.sqrt j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      exact (mul_le_mul (alphaProd_skmStep_le_skmStep hb0 hb1 hj1 (Finset.mem_Icc.mp hj).2)
        (hbound j hj1) (hm₁_nn j hj1) (skmStep_nonneg b (k - 1))).trans_eq (by ring)
    have hinner : ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) * m₁ j ≤
        (k : ℝ) ^ (-b) * (2 * C₁ * Real.sqrt k) := by
      have h2 := mul_le_mul_of_nonneg_left (sum_one_div_sqrt_le (k - 1))
        (mul_nonneg (skmStep_nonneg b (k - 1)) hC₁)
      have hsq := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le k 1))
      rw [hα_pred] at h1 h2
      have hnn := mul_nonneg (Real.rpow_pos_of_pos hk_pos (-b)).le hC₁
      nlinarith
    refine (mul_le_mul (by simpa using skmStep_rpow_le (p := 1) hb0.le zero_le_one hk)
      hinner (hsnn k) (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, show -(2 * b - 1 / 2) = -b + (-b + 1 / 2) by ring,
      Real.rpow_add hk_pos, Real.rpow_add hk_pos]; ring

section StochasticNoise

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

/-- Cauchy–Schwarz / Jensen inequality `(∫ ‖f‖ dμ)^2 ≤ ∫ ‖f‖^2 dμ` on a probability space. -/
theorem sq_integral_norm_le_integral_norm_sq [IsProbabilityMeasure μ] {f : Ω → E}
    (hf : MemLp f 2 μ) : (∫ ω, ‖f ω‖ ∂μ) ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have h1 := hf.norm.integrable one_le_two; have h2 := hf.norm.integrable_sq
  set c : ℝ := ∫ ω, ‖f ω‖ ∂μ
  have hvar : 0 ≤ ∫ ω, (‖f ω‖ - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) μ :=
    h2.sub (h1.const_mul (2 * c))
  have hint_eq : ∫ ω, (‖f ω‖ - c) ^ 2 ∂μ = ∫ ω, (‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) + c ^ 2 ∂μ := by
    congr 1; ext ω; ring
  rw [hint_eq, integral_add hsub (integrable_const (c ^ 2)), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
  change 0 ≤ (∫ ω, ‖f ω‖ ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hvar; linarith

/-- First-moment `O(1 / √n)` decay of `E[‖ε^{(1)}_n‖]` (`eq: first moment`). -/
theorem e1_first_moment_le_div_sqrt [IsProbabilityMeasure μ] {e₁ : ℕ → Ω → E}
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C₁ ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ∂μ ≤ C₁ / Real.sqrt n :=
  seq_first_moment_le_div_sqrt (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun n hn ↦ sq_integral_norm_le_integral_norm_sq (he₁_L2 n hn)) he₁_sq

/-- Summability of `α_k * E[‖ε^{(1)}_k‖]` (`eq: e1 lr ake1`). -/
theorem summable_skmStep_mul_integral_norm_e1 [IsProbabilityMeasure μ] {b : ℝ}
    (hb45 : 4 / 5 < b) {e₁ : ℕ → Ω → E} (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    Summable (fun k ↦ skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ) :=
  summable_skmStep_mul_of_le_div_sqrt hb45 (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (e1_first_moment_le_div_sqrt he₁_L2 he₁_sq)

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k * E[‖ε^{(1)}_k‖]` (`eq: e1 lr ake1`). -/
theorem bdd_sum_skmStep_mul_integral_norm_e1 [IsProbabilityMeasure μ] {b : ℝ}
    (hb45 : 4 / 5 < b) {e₁ : ℕ → Ω → E} (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ B ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ ≤ B :=
  bdd_sum_Icc_of_summable (skmStep_mul_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (summable_skmStep_mul_integral_norm_e1 hb45 he₁_L2 he₁_sq)

/-- Summability of `α_k * E[‖ε^{(1)}_k‖^2]` (`eq: e1 lr akek2`). -/
theorem summable_skmStep_mul_integral_norm_sq_e1 {b : ℝ} (hb45 : 4 / 5 < b)
    {e₁ : ℕ → Ω → E} (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    Summable (fun k ↦ skmStep b k * ∫ ω, ‖e₁ k ω‖ ^ 2 ∂μ) :=
  summable_skmStep_mul_of_le_div hb45 (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) he₁_sq

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k * E[‖ε^{(1)}_k‖^2]` (`eq: e1 lr akek2`). -/
theorem bdd_sum_skmStep_mul_integral_norm_sq_e1 {b : ℝ} (hb45 : 4 / 5 < b)
    {e₁ : ℕ → Ω → E} (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ B ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ^ 2 ∂μ ≤ B :=
  bdd_sum_Icc_of_summable (skmStep_mul_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (summable_skmStep_mul_integral_norm_sq_e1 hb45 he₁_sq)

/-- Summability of `α_k^2 * E[‖ε^{(1)}_k‖^2]` (`eq: e1 lr ak2ek2`). -/
theorem summable_skmStep_sq_mul_integral_norm_sq_e1 {b : ℝ} (hb45 : 4 / 5 < b)
    {e₁ : ℕ → Ω → E} (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    Summable (fun k ↦ skmStep b k ^ 2 * ∫ ω, ‖e₁ k ω‖ ^ 2 ∂μ) :=
  summable_skmStep_sq_mul_of_le_div hb45 (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) he₁_sq

/-- Uniform partial-sum bound for `∑_{k=1}^n α_k^2 * E[‖ε^{(1)}_k‖^2]` (`eq: e1 lr ak2ek2`). -/
theorem bdd_sum_skmStep_sq_mul_integral_norm_sq_e1 {b : ℝ} (hb45 : 4 / 5 < b)
    {e₁ : ℕ → Ω → E} (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ B ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k ^ 2 * ∫ ω, ‖e₁ k ω‖ ^ 2 ∂μ ≤ B :=
  bdd_sum_Icc_of_summable
    (fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (summable_skmStep_sq_mul_integral_norm_sq_e1 hb45 he₁_sq)

/-- Summability of `α_k * ∑_{j=1}^{k-1} α_{j,k-1} * E[‖ε^{(1)}_j‖]`
(`eq: e1 lr ak sum ake1`). -/
theorem summable_skmStep_mul_sum_alphaProd_integral_norm_e1 [IsProbabilityMeasure μ]
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) {e₁ : ℕ → Ω → E}
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    Summable (fun k ↦ skmStep b k *
      ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) * ∫ ω, ‖e₁ j ω‖ ∂μ) :=
  summable_skmStep_mul_sum_alphaProd_mul_of_le_div_sqrt hb45 hb1
    (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (e1_first_moment_le_div_sqrt he₁_L2 he₁_sq)

/-- Uniform partial-sum bound for
`∑_{k=1}^n α_k * ∑_{j=1}^{k-1} α_{j,k-1} * E[‖ε^{(1)}_j‖]` (`eq: e1 lr ak sum ake1`). -/
theorem bdd_sum_skmStep_mul_sum_alphaProd_integral_norm_e1 [IsProbabilityMeasure μ]
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) {e₁ : ℕ → Ω → E}
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ B ≥ 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, skmStep b k *
      ∑ j ∈ Finset.Icc 1 (k - 1), alphaProd (skmStep b) j (k - 1) * ∫ ω, ‖e₁ j ω‖ ∂μ ≤ B :=
  bdd_sum_Icc_of_summable (fun k ↦ mul_nonneg (skmStep_nonneg b k) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (alphaProd_skmStep_nonneg (by linarith) j (k - 1))
      (integral_nonneg fun _ ↦ norm_nonneg _)))
    (summable_skmStep_mul_sum_alphaProd_integral_norm_e1 hb45 hb1 he₁_L2 he₁_sq)

end StochasticNoise

end AdditiveNoiseRates

end Papers.arxiv_2409_19546
