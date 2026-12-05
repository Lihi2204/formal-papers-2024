/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Maclaurin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_12919.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eventual Periodicity for Generalized Ramsey–Turán Density

Formalization of Section 4.1 ("Eventual Periodicity") of Gao–Jiang–Liu–Sankar,
*Generalized Ramsey–Turán density for cliques*: strict concavity of the falling-density function,
extremality of the complete balanced weighted graph for odd $t > s^2(s-1)/2$, and part-size rigidity
for even $t > s^2(s-1)/2 + s$.

## Main declarations

- **Falling-density concavity**: `RamseyTuran.fallingDensity`,
  `RamseyTuran.fallingDensity_def`, `RamseyTuran.fallingDensity_natCast`,
  `RamseyTuran.strictConcaveOn_fallingDensity_two`, `RamseyTuran.deriv2_fallingDensity_neg`,
  `RamseyTuran.strictConcaveOn_fallingDensity`, `RamseyTuran.fallingDensity_midpoint_le`,
  `RamseyTuran.fallingDensity_midpoint_eq_iff`.
- **Odd $t$ extremality**: `RamseyTuran.odd_cliqueDensity_le_completeBalanced_of_hasBlockPartition`,
  `RamseyTuran.odd_cliqueDensity_le_completeBalanced`.
- **Even $t$ part-size rigidity**: `RamseyTuran.even_extremal_part_sizes`,
  `RamseyTuran.even_extremal_part_card_eq`.
- **Witnesses**: `RamseyTuran.witness_fallingDensity_three_three`,
  `RamseyTuran.witness_fallingDensity_three_strict_midpoint`,
  `RamseyTuran.witness_fallingDensity_two_two`.

## Source correspondence

Corresponds to `main.tex`, Section 4.1 (`\label{sec:case 1}`,
lines 1324–1392):
- Strict concavity of $f(x) = \prod_{i=1}^{s-1}(1 - i/x)$ (lines 1347–1367):
  `RamseyTuran.fallingDensity`, `RamseyTuran.strictConcaveOn_fallingDensity`.
- Lemma 4.1(1) (lines 1328–1331, 1337–1373): `RamseyTuran.odd_cliqueDensity_le_completeBalanced`.
- Lemma 4.1(2) (lines 1328–1333, 1375–1392): `RamseyTuran.even_extremal_part_sizes`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Strict Concavity of the Falling-Density Function -/

section FallingDensity

/-- The falling-density function $f_s(x) = \prod_{i=1}^{s-1} (1 - i / x)$ on $\mathbb{R}$. -/
noncomputable def fallingDensity (s : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.Ico 1 s, (1 - (i : ℝ) / x)

lemma fallingDensity_def (s : ℕ) (x : ℝ) :
    fallingDensity s x = ∏ i ∈ Finset.Ico 1 s, (1 - (i : ℝ) / x) := rfl

@[simp] lemma fallingDensity_zero (x : ℝ) : fallingDensity 0 x = 1 := by simp [fallingDensity_def]

@[simp] lemma fallingDensity_one (x : ℝ) : fallingDensity 1 x = 1 := by simp [fallingDensity_def]

lemma fallingDensity_two (x : ℝ) : fallingDensity 2 x = 1 - 1 / x := by
  rw [fallingDensity_def, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]; simp

/-- At any positive integer $r$, `fallingDensity s r` equals $d_{K_s}(K_r^w) = (r)_s / r^s$. -/
theorem fallingDensity_natCast (s : ℕ) {r : ℕ} (hr : 0 < r) :
    fallingDensity s (r : ℝ) = (completeBalancedWeightedGraph r hr).cliqueDensity s := by
  rw [cliqueDensity_completeBalancedWeightedGraph r hr s, fallingDensity_def]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · by_cases hrs : r < s
    · rw [Nat.descFactorial_of_lt hrs, Nat.cast_zero, zero_div]
      exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hr, hrs⟩)
        (by simp [Nat.cast_ne_zero.mpr hr.ne'])
    · have hsr : s ≤ r := Nat.le_of_not_lt hrs
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hcast : ∏ i ∈ Finset.range s, ((r - i : ℕ) : ℝ) =
          ∏ i ∈ Finset.range s, ((r : ℝ) - (i : ℝ)) :=
        Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hsr)
      have hpow : (r : ℝ) ^ s = ∏ _i ∈ Finset.range s, (r : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      have hsub : ∏ i ∈ Finset.range s, ((r : ℝ) - (i : ℝ)) / (r : ℝ) =
          ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (r : ℝ)) :=
        Finset.prod_congr rfl fun _ _ ↦ by field_simp [hr0]
      rw [hcast, hpow, ← Finset.prod_div_distrib, hsub,
        show Finset.range s = insert 0 (Finset.Ico 1 s) by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp)]; simp

private lemma hasDerivAt_one_sub_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - c / y) (c / x ^ 2) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x c).mul (hasDerivAt_inv hx))
    using 1 <;> [ext y; ring]
  simp [div_eq_mul_inv]

private lemma hasDerivAt_fallingDensity (s : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fallingDensity s) (∑ i ∈ Finset.Ico 1 s,
      (∏ j ∈ (Finset.Ico 1 s).erase i, (1 - (j : ℝ) / x)) * ((i : ℝ) / x ^ 2)) x := by
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.Ico 1 s)
    (f := fun i (y : ℝ) ↦ (1 : ℝ) - (i : ℝ) / y) (f' := fun i ↦ (i : ℝ) / x ^ 2)
    (fun i _ ↦ hasDerivAt_one_sub_div (i : ℝ) x hx)
  simp only [smul_eq_mul] at hprod; exact hprod

private lemma hasDerivAt_div_sq (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c / y ^ 2) (-2 * c / x ^ 3) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  convert (hasDerivAt_const x c).mul (hpow.inv (pow_ne_zero 2 hx)) using 1 <;>
    [ext y; (field_simp [hx]; ring)]
  simp [div_eq_mul_inv]

private lemma hasDerivAt_deriv_fallingDensity (s : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fallingDensity s)) (∑ i ∈ Finset.Ico 1 s,
      ((∏ j ∈ (Finset.Ico 1 s).erase i, (1 - (j : ℝ) / x)) * (-2 * (i : ℝ) / x ^ 3) +
        (∑ j ∈ (Finset.Ico 1 s).erase i,
          (∏ k ∈ ((Finset.Ico 1 s).erase i).erase j, (1 - (k : ℝ) / x)) *
            ((j : ℝ) / x ^ 2)) * ((i : ℝ) / x ^ 2))) x := by
  let g : ℝ → ℝ := fun y ↦ ∑ i ∈ Finset.Ico 1 s,
    (∏ j ∈ (Finset.Ico 1 s).erase i, ((1 : ℝ) - (j : ℝ) / y)) * ((i : ℝ) / y ^ 2)
  have hderiv_eq : deriv (fallingDensity s) =ᶠ[nhds x] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_fallingDensity s (Set.mem_Ioi.mp hy).ne').deriv
  have hg : HasDerivAt g (∑ i ∈ Finset.Ico 1 s,
      ((∏ j ∈ (Finset.Ico 1 s).erase i, ((1 : ℝ) - (j : ℝ) / x)) * (-2 * (i : ℝ) / x ^ 3) +
        (∑ j ∈ (Finset.Ico 1 s).erase i,
          (∏ k ∈ ((Finset.Ico 1 s).erase i).erase j, ((1 : ℝ) - (k : ℝ) / x)) *
            ((j : ℝ) / x ^ 2)) * ((i : ℝ) / x ^ 2))) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.Ico 1 s).erase i)
      (f := fun j (y : ℝ) ↦ (1 : ℝ) - (j : ℝ) / y) (f' := fun j ↦ (j : ℝ) / x ^ 2)
      (fun j _ ↦ hasDerivAt_one_sub_div (j : ℝ) x hx.ne')
    simp only [smul_eq_mul] at hprod
    convert hprod.mul (hasDerivAt_div_sq (i : ℝ) x hx.ne') using 1; ring
  exact hg.congr_of_eventuallyEq hderiv_eq

private lemma continuousOn_fallingDensity (s : ℕ) :
    ContinuousOn (fallingDensity s) (Set.Ioi (0 : ℝ)) :=
  continuousOn_finsetProd (Finset.Ico 1 s) fun _ _ ↦ continuousOn_const.sub
    (continuousOn_const.div continuousOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')

/-- For $s = 2$, `fallingDensity 2 x = 1 - 1 / x` is strictly concave on $(0, \infty)$. -/
theorem strictConcaveOn_fallingDensity_two :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fallingDensity 2) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi 0) (continuousOn_fallingDensity 2)
    fun x hx ↦ ?_
  have hxpos : 0 < x := Set.mem_Ioi.mp hx; change deriv (deriv (fallingDensity 2)) x < 0
  rw [(hasDerivAt_deriv_fallingDensity 2 hxpos).deriv, show Finset.Ico 1 2 = {1} by decide]
  simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty,
    Finset.sum_empty, zero_mul, add_zero, one_mul, Nat.cast_one]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hxpos 3)

private lemma deriv2_fallingDensity_eq_factored {s : ℕ} {x : ℝ}
    (hx : ((s - 1 : ℕ) : ℝ) < x) :
    deriv^[2] (fallingDensity s) x = ∑ i ∈ Finset.Ico 1 s,
      (∏ j ∈ (Finset.Ico 1 s).erase i, (1 - (j : ℝ) / x)) * (2 * (i : ℝ) / x ^ 3) *
        (-1 + ∑ j ∈ (Finset.Ico 1 s).erase i, (j : ℝ) / (2 * (x - (j : ℝ)))) := by
  have hxpos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx
  change deriv (deriv (fallingDensity s)) x = _
  rw [(hasDerivAt_deriv_fallingDensity s hxpos).deriv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub_ne : ∀ j ∈ (Finset.Ico 1 s).erase i, x - (j : ℝ) ≠ 0 := fun j hj ↦ sub_ne_zero.mpr
    (lt_of_le_of_lt (Nat.cast_le.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).2; omega)) hx).ne'
  have hterm : ∀ j ∈ (Finset.Ico 1 s).erase i,
      (∏ k ∈ ((Finset.Ico 1 s).erase i).erase j, (1 - (k : ℝ) / x)) * ((j : ℝ) / x ^ 2) =
        (∏ k ∈ (Finset.Ico 1 s).erase i, (1 - (k : ℝ) / x)) *
          ((j : ℝ) / (x * (x - (j : ℝ)))) := fun j hj ↦ by
    have hfac_ne : 1 - (j : ℝ) / x ≠ 0 := by
      rw [show 1 - (j : ℝ) / x = (x - (j : ℝ)) / x by field_simp [hxpos.ne']]
      exact div_ne_zero (hsub_ne j hj) hxpos.ne'
    have hdiv : ∏ k ∈ ((Finset.Ico 1 s).erase i).erase j, (1 - (k : ℝ) / x) =
        (∏ k ∈ (Finset.Ico 1 s).erase i, (1 - (k : ℝ) / x)) / (1 - (j : ℝ) / x) :=
      eq_div_of_mul_eq hfac_ne (by
        rw [mul_comm]
        exact Finset.mul_prod_erase ((Finset.Ico 1 s).erase i) (fun k ↦ (1 : ℝ) - (k : ℝ) / x) hj)
    rw [hdiv]; field_simp [hxpos.ne', hsub_ne j hj]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfinal :
      (∑ j ∈ (Finset.Ico 1 s).erase i, (j : ℝ) / (x * (x - (j : ℝ)))) * ((i : ℝ) / x ^ 2) =
        (2 * (i : ℝ) / x ^ 3) *
          ∑ j ∈ (Finset.Ico 1 s).erase i, (j : ℝ) / (2 * (x - (j : ℝ))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by field_simp [hxpos.ne', hsub_ne j hj]
  rw [mul_assoc, hfinal]; ring

private lemma sum_Ico_one_eq_choose (s : ℕ) :
    ∑ j ∈ Finset.Ico 1 s, (j : ℝ) = (Nat.choose s 2 : ℝ) := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [show Finset.range s = insert 0 (Finset.Ico 1 s) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), zero_add, Nat.cast_sum]

private lemma prod_Ico_erase_pos {s : ℕ} {x : ℝ} (hx : ((s - 1 : ℕ) : ℝ) < x) (i : ℕ) :
    0 < ∏ j ∈ (Finset.Ico 1 s).erase i, (1 - (j : ℝ) / x) :=
  Finset.prod_pos fun _ hj ↦ sub_pos.mpr
    ((div_lt_one (lt_of_le_of_lt (Nat.cast_nonneg _) hx)).mpr (lt_of_le_of_lt (Nat.cast_le.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).2; omega)) hx))

/-- For $s \ge 3$ and $x \ge \binom{s}{2}$, the second derivative of `fallingDensity s` at $x$ is
strictly negative. -/
theorem deriv2_fallingDensity_neg {s : ℕ} (hs : 3 ≤ s) {x : ℝ}
    (hx : (Nat.choose s 2 : ℝ) ≤ x) : deriv^[2] (fallingDensity s) x < 0 := by
  have hchoose_gt : s - 1 < Nat.choose s 2 := by
    rw [Nat.choose_two_right]; obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
    have hmul : 2 * (k + 2) + 2 ≤ (k + 3) * (k + 2) := by nlinarith
    rw [show k + 3 - 1 = k + 2 from rfl]; exact (Nat.lt_div_iff_mul_lt (by norm_num)).mpr (by omega)
  have hx_gt : ((s - 1 : ℕ) : ℝ) < x := lt_of_lt_of_le (Nat.cast_lt.mpr hchoose_gt) hx
  have hxpos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx_gt
  rw [deriv2_fallingDensity_eq_factored hx_gt]
  rcases eq_or_lt_of_le hs with rfl | hs4
  · have hx3 : (3 : ℝ) ≤ x := by simpa [Nat.choose] using hx
    have hico : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
    rw [hico, Finset.sum_pair (by decide), ← hico]
    refine add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (prod_Ico_erase_pos hx_gt 1).le (by positivity)) ?_)
      (mul_neg_of_pos_of_neg (mul_pos (prod_Ico_erase_pos hx_gt 2) (by positivity)) ?_)
    · rw [show (Finset.Ico (1 : ℕ) 3).erase 1 = {2} by decide, Finset.sum_singleton]
      norm_num; rw [div_le_one (by linarith)]; linarith
    · rw [show (Finset.Ico (1 : ℕ) 3).erase 2 = {1} by decide, Finset.sum_singleton]
      have hdiv : ((1 : ℕ) : ℝ) / (2 * (x - ((1 : ℕ) : ℝ))) < 1 := by
        rw [div_lt_one (by norm_num; linarith)]; norm_num; linarith
      linarith
  · refine Finset.sum_neg (fun i hi ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Ico.mp hi).1
    refine mul_neg_of_pos_of_neg (mul_pos (prod_Ico_erase_pos hx_gt i) (by positivity)) ?_
    have hsum_le : ∑ j ∈ (Finset.Ico 1 s).erase i, (j : ℝ) / (2 * (x - (j : ℝ))) ≤
        ∑ j ∈ (Finset.Ico 1 s).erase i, (j : ℝ) / x := Finset.sum_le_sum fun j hj ↦ by
      have hj_lt : j ≤ s - 1 := by
        have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).2; omega
      have h2j : 2 * j ≤ Nat.choose s 2 := by
        rw [Nat.choose_two_right]
        have h4 : 4 * (s - 1) ≤ s * (s - 1) := Nat.mul_le_mul_right (s - 1) hs4
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      have h2j_le_x : 2 * (j : ℝ) ≤ x := by
        have h := (Nat.cast_le.mpr h2j).trans hx; push_cast at h; exact h
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) hxpos (by linarith)
    have hsum_erase : ∑ j ∈ (Finset.Ico 1 s).erase i, (j : ℝ) / x =
        (Nat.choose s 2 : ℝ) / x - (i : ℝ) / x := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_erase_eq_sub hi, sum_Ico_one_eq_choose, sub_mul]
    have hch_div : (Nat.choose s 2 : ℝ) / x ≤ 1 := (div_le_one hxpos).mpr hx
    have hi_div : 0 < (i : ℝ) / x := div_pos hipos hxpos
    linarith

/-- For every $s \ge 2$, `fallingDensity s` is strictly concave on $[\binom{s}{2}, \infty)$. -/
theorem strictConcaveOn_fallingDensity {s : ℕ} (hs : 2 ≤ s) :
    StrictConcaveOn ℝ (Set.Ici ((Nat.choose s 2 : ℕ) : ℝ)) (fallingDensity s) := by
  rcases eq_or_lt_of_le hs with rfl | hs3
  · refine strictConcaveOn_fallingDensity_two.subset (fun x hx ↦ ?_) (convex_Ici _)
    have h1 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num [Nat.choose]
    rw [Set.mem_Ici, h1] at hx; exact Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx)
  · have hpos : (0 : ℝ) < (Nat.choose s 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact strictConcaveOn_of_deriv2_neg' (convex_Ici _)
      ((continuousOn_fallingDensity s).mono fun _ hx ↦
        Set.mem_Ioi.mpr (lt_of_lt_of_le hpos (Set.mem_Ici.mp hx)))
      fun _ hx ↦ deriv2_fallingDensity_neg hs3 (Set.mem_Ici.mp hx)

/-- Midpoint Jensen inequality for `fallingDensity s` on $[\binom{s}{2}, \infty)$. -/
theorem fallingDensity_midpoint_le {s : ℕ} (hs : 2 ≤ s) {a b : ℝ}
    (ha : (Nat.choose s 2 : ℝ) ≤ a) (hb : (Nat.choose s 2 : ℝ) ≤ b) :
    (fallingDensity s a + fallingDensity s b) / 2 ≤ fallingDensity s ((a + b) / 2) := by
  have hc := (strictConcaveOn_fallingDensity hs).concaveOn.2
    (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring] at hc; linarith

/-- Equality characterization in the midpoint Jensen inequality for `fallingDensity s`. -/
theorem fallingDensity_midpoint_eq_iff {s : ℕ} (hs : 2 ≤ s) {a b : ℝ}
    (ha : (Nat.choose s 2 : ℝ) ≤ a) (hb : (Nat.choose s 2 : ℝ) ≤ b) :
    (fallingDensity s a + fallingDensity s b) / 2 = fallingDensity s ((a + b) / 2) ↔ a = b := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; ring_nf⟩; by_contra hne
  have hlt := (strictConcaveOn_fallingDensity hs).2
    (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring] at hlt; linarith

end FallingDensity

/-! ### 2. Lemma 4.1(1): Odd $t > s^2(s-1)/2$ -/

section OddCase

private lemma sum_inj_prod_eq_factorial_mul_esymmSum {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (w : V → ℝ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → V ↦ Function.Injective σ), ∏ i : Fin m, w (σ i) =
      (m.factorial : ℝ) * (Finset.univ : Finset V).esymmSum m w := by
  rw [Finset.esymmSum_def, Finset.mul_sum]
  let S : Finset (Fin m → V) := Finset.univ.filter (fun σ : Fin m → V ↦ Function.Injective σ)
  rw [← Finset.sum_fiberwise_of_maps_to (fun σ hσ ↦ Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hσ).2,
      Finset.card_univ, Fintype.card_fin]⟩) (g := fun σ ↦ Finset.univ.image σ)]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
  have hconst : ∀ σ ∈ S.filter (fun σ ↦ Finset.univ.image σ = T),
      ∏ i : Fin m, w (σ i) = ∏ v ∈ T, w v := fun σ hσ ↦ by
    rcases Finset.mem_filter.mp hσ with ⟨hσS, himg⟩
    rw [← himg, Finset.prod_image (fun a _ b _ h ↦ (Finset.mem_filter.mp hσS).2 h)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hbij : (S.filter (fun σ ↦ Finset.univ.image σ = T)).card = Fintype.card (Fin m ↪ T) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun σ hσ ↦ ⟨fun i ↦ ⟨σ i, (Finset.mem_filter.mp hσ).2 ▸
      Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩, fun i j h ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2 (congrArg Subtype.val h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ funext fun i ↦ congrArg Subtype.val (DFunLike.congr_fun heq i))
      (fun e _ ↦ ⟨fun i ↦ (e i).val, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.val_injective.comp e.injective⟩,
        Finset.eq_of_subset_of_card_le (fun _ hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (e i).property)
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ e.injective (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin, hTcard])⟩, by ext i; rfl⟩)
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hTcard, Fintype.card_fin,
    Nat.descFactorial_self]

private noncomputable def replaceHalfGraph {V : Type*} [Fintype V]
    (R : WeightedGraph V) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : WeightedGraph V where
  vWeight := R.vWeight; eWeight u v := if R.eWeight u v = 1 / 2 then c else R.eWeight u v
  vWeight_nonneg := R.vWeight_nonneg; sum_vWeight := R.sum_vWeight
  eWeight_nonneg u v := by split_ifs <;> [exact hc0; exact R.eWeight_nonneg u v]
  eWeight_le_one u v := by split_ifs <;> [exact hc1; exact R.eWeight_le_one u v]
  eWeight_symm u v := by simp [R.eWeight_symm u v]
  eWeight_self v := by simp [R.eWeight_self v]

private noncomputable abbrev zeroHalfGraph {V : Type*} [Fintype V] (R : WeightedGraph V) :=
  replaceHalfGraph R 0 le_rfl zero_le_one

private noncomputable abbrev oneHalfGraph {V : Type*} [Fintype V] (R : WeightedGraph V) :=
  replaceHalfGraph R 1 zero_le_one le_rfl

private lemma prod_eWeight_le_avg {V : Type*} [Fintype V]
    (R : WeightedGraph V) (hA1 : R.SatisfiesA1) {m : ℕ} (σ : Fin m → V) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j)) ≤
      ((∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (zeroHalfGraph R).eWeight (σ i) (σ j)) +
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (oneHalfGraph R).eWeight (σ i) (σ j))) / 2 := by
  by_cases hinj : Function.Injective σ
  · have hval : ∀ i : Fin m, ∀ j ∈ Finset.univ.filter (fun j ↦ i < j),
        R.eWeight (σ i) (σ j) = 1 / 2 ∨ R.eWeight (σ i) (σ j) = 1 := fun i j hj ↦
      hA1 (σ i) (σ j) (hinj.ne (ne_of_lt (Finset.mem_filter.mp hj).2))
    have h1 : ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (oneHalfGraph R).eWeight (σ i) (σ j) = 1 := Finset.prod_eq_one fun i _ ↦
      Finset.prod_eq_one fun j hj ↦ by rcases hval i j hj with h | h <;> simp [replaceHalfGraph, h]
    rw [h1]
    by_cases hall : ∀ i : Fin m, ∀ j ∈ Finset.univ.filter (fun j ↦ i < j),
        R.eWeight (σ i) (σ j) = 1
    · rw [Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one (hall i),
        Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
          simp [replaceHalfGraph, hall i j hj]]; norm_num
    · push Not at hall; rcases hall with ⟨i₀, j₀, hj₀, hne1⟩
      have hhalf : R.eWeight (σ i₀) (σ j₀) = 1 / 2 := (hval i₀ j₀ hj₀).resolve_right hne1
      have h0 : ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (zeroHalfGraph R).eWeight (σ i) (σ j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Finset.prod_eq_zero hj₀ (by simp [replaceHalfGraph, hhalf]))
      have hle_row : ∏ j ∈ Finset.univ.filter (fun j ↦ i₀ < j),
          R.eWeight (σ i₀) (σ j) ≤ 1 / 2 := by
        rw [← Finset.mul_prod_erase _ (fun j ↦ R.eWeight (σ i₀) (σ j)) hj₀, hhalf]
        exact mul_le_of_le_one_right (by norm_num)
          (Finset.prod_le_one₀ (fun _ _ ↦ R.eWeight_nonneg _ _) fun _ _ ↦ R.eWeight_le_one _ _)
      rw [h0, zero_add, ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j))
        (Finset.mem_univ i₀)]
      exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)
        (Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)
          fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ R.eWeight_nonneg _ _)
            fun _ _ ↦ R.eWeight_le_one _ _)).trans hle_row
  · simp only [Function.Injective, not_forall] at hinj; rcases hinj with ⟨i, j, hij, hne⟩
    have hzero : ∀ (G : WeightedGraph V),
        ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), G.eWeight (σ a) (σ b) = 0 :=
      fun G ↦ by rcases lt_or_gt_of_ne hne with hlt | hgt
                 · exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
                     (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by rw [hij, G.eWeight_self]))
                 · exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero
                     (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (by rw [hij, G.eWeight_self]))
    rw [hzero R, hzero _, hzero _]; norm_num

private lemma cliqueDensity_le_avg_zeroHalf_oneHalf {V : Type*} [Fintype V]
    (R : WeightedGraph V) (hA1 : R.SatisfiesA1) (m : ℕ) :
    R.cliqueDensity m ≤ ((zeroHalfGraph R).cliqueDensity m +
      (oneHalfGraph R).cliqueDensity m) / 2 := by
  classical
  rw [WeightedGraph.cliqueDensity_def, WeightedGraph.cliqueDensity_def,
    WeightedGraph.cliqueDensity_def, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hv0 : (zeroHalfGraph R).vWeight = R.vWeight := rfl
  have hv1 : (oneHalfGraph R).vWeight = R.vWeight := rfl
  rw [hv0, hv1]
  have hp : 0 ≤ ∏ i : Fin m, R.vWeight (σ i) :=
    Finset.prod_nonneg fun (_ : Fin m) _ ↦ R.vWeight_nonneg _
  linarith [mul_le_mul_of_nonneg_left (prod_eWeight_le_avg R hA1 σ) hp]

private lemma zeroHalfGraph_cliqueDensity_eq {V : Type*} [Fintype V]
    {R : WeightedGraph V} {a : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) (m : ℕ) :
    (zeroHalfGraph R).cliqueDensity m = (m.factorial : ℝ) *
      (Finset.univ : Finset (Fin a)).esymmSum m (fun i ↦ ∑ v ∈ B i, R.vWeight v) := by
  classical
  choose part hpart using hB.2.2.1
  have hpart_unique : ∀ v i, v ∈ B i → part v = i := fun v i hvi ↦ by
    by_contra hne; exact (Finset.disjoint_left.mp (hB.2.1 _ _ hne) (hpart v) hvi).elim
  rw [WeightedGraph.cliqueDensity_def]
  have hterm : ∀ σ : Fin m → V,
      (∏ i : Fin m, (zeroHalfGraph R).vWeight (σ i)) *
      (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (zeroHalfGraph R).eWeight (σ i) (σ j)) =
      if Function.Injective (fun i ↦ part (σ i)) then ∏ i : Fin m, R.vWeight (σ i) else 0 := by
    intro σ; split_ifs with hinj
    · rw [Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
        simp [replaceHalfGraph, hB.2.2.2.2.2 _ _ (hinj.ne (ne_of_lt (Finset.mem_filter.mp hj).2))
          (σ i) (hpart _) (σ j) (hpart _)], mul_one]; rfl
    · simp only [Function.Injective, not_forall] at hinj; rcases hinj with ⟨i, j, hpeq, hne⟩
      have hpair : ∀ x y : Fin m, part (σ x) = part (σ y) →
          (zeroHalfGraph R).eWeight (σ x) (σ y) = 0 := fun x y hxy ↦
        if heqv : σ x = σ y then by rw [heqv, (zeroHalfGraph R).eWeight_self]
        else by simp [replaceHalfGraph, hB.2.2.2.2.1 (part (σ x)) (σ x) (hpart _) (σ y)
          (hxy ▸ hpart _) heqv]
      have hzero : ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (zeroHalfGraph R).eWeight (σ a) (σ b) = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (hpair i j hpeq))
        · exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (hpair j i hpeq.symm))
      rw [hzero, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Fin m → V ↦
      Function.Injective (fun i ↦ part (σ i))), (fun i ↦ part (σ i)) ∈ Finset.univ.filter
        (fun τ : Fin m → Fin a ↦ Function.Injective τ) := fun σ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ τ ∈ Finset.univ.filter (fun τ : Fin m → Fin a ↦ Function.Injective τ),
      (∑ σ ∈ (Finset.univ.filter (fun σ : Fin m → V ↦
          Function.Injective (fun i ↦ part (σ i)))).filter (fun σ ↦ (fun i ↦ part (σ i)) = τ),
        ∏ i : Fin m, R.vWeight (σ i)) = ∏ i : Fin m, ∑ v ∈ B (τ i), R.vWeight v := fun τ hτ ↦ by
    have hset : (Finset.univ.filter (fun σ : Fin m → V ↦
        Function.Injective (fun i ↦ part (σ i)))).filter (fun σ ↦ (fun i ↦ part (σ i)) = τ) =
        Fintype.piFinset (fun i ↦ B (τ i)) := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      refine ⟨fun ⟨_, rfl⟩ i ↦ hpart (σ i), fun hmem ↦ ?_⟩
      have hpeq : (fun i ↦ part (σ i)) = τ := funext fun i ↦ hpart_unique (σ i) (τ i) (hmem i)
      exact ⟨hpeq ▸ (Finset.mem_filter.mp hτ).2, hpeq⟩
    rw [hset, ← Finset.prod_univ_sum]
  rw [Finset.sum_congr rfl hfiber]
  exact sum_inj_prod_eq_factorial_mul_esymmSum m (fun i ↦ ∑ v ∈ B i, R.vWeight v)

private lemma oneHalfGraph_cliqueDensity_eq {V : Type*} [Fintype V]
    (R : WeightedGraph V) (hA1 : R.SatisfiesA1) (m : ℕ) :
    (oneHalfGraph R).cliqueDensity m =
      (m.factorial : ℝ) * (Finset.univ : Finset V).esymmSum m R.vWeight := by
  classical
  rw [(oneHalfGraph R).cliqueDensity_eq_sum_inj m]
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Fin m → V ↦ Function.Injective σ),
      (∏ i : Fin m, (oneHalfGraph R).vWeight (σ i)) *
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (oneHalfGraph R).eWeight (σ i) (σ j)) = ∏ i : Fin m, R.vWeight (σ i) := fun σ hσ ↦ by
    rw [Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
      rcases hA1 (σ i) (σ j) ((Finset.mem_filter.mp hσ).2.ne
        (ne_of_lt (Finset.mem_filter.mp hj).2)) with h | h <;> simp [replaceHalfGraph, h], mul_one]
    rfl
  rw [Finset.sum_congr rfl hterm, sum_inj_prod_eq_factorial_mul_esymmSum]

private lemma factorial_mul_choose_mul_inv_pow_eq_fallingDensity (n m : ℕ) (hn : 0 < n) :
    (m.factorial : ℝ) * (Nat.choose n m : ℝ) * (1 / (n : ℝ)) ^ m = fallingDensity m (n : ℝ) := by
  rw [fallingDensity_natCast m hn, cliqueDensity_completeBalancedWeightedGraph n hn m]
  have hdesc : (Nat.descFactorial n m : ℝ) = (m.factorial : ℝ) * (Nat.choose n m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  rw [hdesc, one_div, inv_pow, div_eq_mul_inv]

private lemma esymmSum_cliqueDensity_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hn : 0 < Fintype.card ι) (m : ℕ) :
    (m.factorial : ℝ) * (Finset.univ : Finset ι).esymmSum m w ≤
      fallingDensity m (Fintype.card ι : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  · by_cases hmn : m ≤ Fintype.card ι
    · have hmac := Finset.esymmSum_le_choose_mul_avg_pow (Finset.univ : Finset ι) hm0
        (by simpa using hmn) (x := w) (fun i _ ↦ hw i)
      simp only [Finset.card_univ] at hmac; rw [hsum] at hmac
      exact (mul_le_mul_of_nonneg_left hmac (Nat.cast_nonneg _)).trans_eq (by
        rw [← mul_assoc]; exact factorial_mul_choose_mul_inv_pow_eq_fallingDensity _ m hn)
    · have hnm : Fintype.card ι < m := Nat.lt_of_not_ge hmn
      rw [Finset.esymmSum_of_gt _ (by simpa using hnm), mul_zero, fallingDensity_natCast m hn,
        cliqueDensity_completeBalancedWeightedGraph (Fintype.card ι) hn m,
        Nat.descFactorial_of_lt hnm, Nat.cast_zero, zero_div]

private lemma zeroHalfGraph_cliqueDensity_le {V : Type*} [Fintype V]
    {R : WeightedGraph V} {a : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) (ha_pos : 0 < a) (m : ℕ) :
    (zeroHalfGraph R).cliqueDensity m ≤ fallingDensity m (a : ℝ) := by
  classical
  rw [zeroHalfGraph_cliqueDensity_eq hB m]
  simpa using esymmSum_cliqueDensity_le (fun i ↦ ∑ v ∈ B i, R.vWeight v)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ R.vWeight_nonneg _)
    (by rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hB.2.1 i j hij), hB.biUnion_eq_univ,
      R.sum_vWeight]) (by simpa using ha_pos) m

private lemma oneHalfGraph_cliqueDensity_le {V : Type*} [Fintype V]
    (R : WeightedGraph V) (hA1 : R.SatisfiesA1) (hb_pos : 0 < Fintype.card V) (m : ℕ) :
    (oneHalfGraph R).cliqueDensity m ≤ fallingDensity m (Fintype.card V : ℝ) := by
  classical
  rw [oneHalfGraph_cliqueDensity_eq R hA1 m]
  exact esymmSum_cliqueDensity_le R.vWeight R.vWeight_nonneg R.sum_vWeight hb_pos m

/-- General odd-$t$ inequality for any clique size $m$ with $\binom{m}{2} \le a$:
$d_{K_m}(R) \le d_{K_m}(K_r^w)$, with full equality characterization for $m \ge 2$. -/
theorem odd_cliqueDensity_le_completeBalanced_of_hasBlockPartition {V : Type*} [Fintype V]
    (R : WeightedGraph V) {a b t m : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) (hb : Fintype.card V = b)
    (ht : Odd t) (hab : a + b = t - 1) (hm : Nat.choose m 2 ≤ a) :
    let hr : 0 < (t - 1) / 2 := by
      obtain ⟨v⟩ := R.nonempty_of_weightedGraph; obtain ⟨i, _⟩ := hB.2.2.1 v
      have ha0 : 0 < a := Fin.pos i; have hb0 : 0 < b := hb ▸ Fintype.card_pos_iff.mpr ⟨v⟩
      rcases ht with ⟨k, rfl⟩; omega
    R.cliqueDensity m ≤ (completeBalancedWeightedGraph ((t - 1) / 2) hr).cliqueDensity m ∧
      (2 ≤ m →
        (R.cliqueDensity m = (completeBalancedWeightedGraph ((t - 1) / 2) hr).cliqueDensity m ↔
          a = (t - 1) / 2 ∧ b = (t - 1) / 2 ∧
            (∀ v : V, R.vWeight v = 1 / (((t - 1) / 2 : ℕ) : ℝ)) ∧
            (∀ u v : V, u ≠ v → R.eWeight u v = 1))) := by
  obtain ⟨v₀⟩ := R.nonempty_of_weightedGraph
  have ha0 : 0 < a := by obtain ⟨i, _⟩ := hB.2.2.1 v₀; exact Fin.pos i
  have hb0 : 0 < b := hb ▸ Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases ht with ⟨k, rfl⟩; have hr : 0 < (2 * k + 1 - 1) / 2 := by omega
  have hab_le : a ≤ b := calc a = ∑ _i : Fin a, 1 := by simp
    _ ≤ ∑ i : Fin a, (B i).card := Finset.sum_le_sum fun i _ ↦ (hB.1 i).card_pos
    _ = b := by rw [hB.sum_card_eq, hb]
  have hmid : (((2 * k + 1 - 1) / 2 : ℕ) : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := by
    have : (2 : ℝ) * (((2 * k + 1 - 1) / 2 : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by
      exact_mod_cast (by omega : 2 * ((2 * k + 1 - 1) / 2) = a + b)
    linarith
  have hA1 := WeightedGraph.satisfiesA1_of_hasBlockPartition hB
  have hbound : ∀ hm2 : 2 ≤ m,
      R.cliqueDensity m ≤ (fallingDensity m (a : ℝ) + fallingDensity m (b : ℝ)) / 2 ∧
      (fallingDensity m (a : ℝ) + fallingDensity m (b : ℝ)) / 2 ≤
        (completeBalancedWeightedGraph ((2 * k + 1 - 1) / 2) hr).cliqueDensity m := fun hm2 ↦ by
    have hconc := fallingDensity_midpoint_le hm2 (Nat.cast_le.mpr hm)
      (Nat.cast_le.mpr (hm.trans hab_le))
    rw [← hmid, fallingDensity_natCast m hr] at hconc
    exact ⟨by linarith [cliqueDensity_le_avg_zeroHalf_oneHalf R hA1 m,
        zeroHalfGraph_cliqueDensity_le hB ha0 m,
        hb ▸ oneHalfGraph_cliqueDensity_le R hA1 (hb ▸ hb0) m], hconc⟩
  have hmain : R.cliqueDensity m ≤
      (completeBalancedWeightedGraph ((2 * k + 1 - 1) / 2) hr).cliqueDensity m := by
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · have : m = 0 := by omega
      subst this; simp
    · simp
    · exact (hbound hm2).1.trans (hbound hm2).2
  refine ⟨hmain, fun hm2 ↦ ⟨fun heq ↦ ?_, fun ⟨har, hbr, hv, he⟩ ↦ ?_⟩⟩
  · have hmid_eq : (fallingDensity m (a : ℝ) + fallingDensity m (b : ℝ)) / 2 =
        fallingDensity m (((a : ℝ) + (b : ℝ)) / 2) := by
      rw [← hmid, fallingDensity_natCast m hr]; linarith [(hbound hm2).1, (hbound hm2).2]
    have hab_nat : a = b := Nat.cast_injective ((fallingDensity_midpoint_eq_iff hm2
      (Nat.cast_le.mpr hm) (Nat.cast_le.mpr (hm.trans hab_le))).mp hmid_eq)
    have h1_eq : (oneHalfGraph R).cliqueDensity m = fallingDensity m (b : ℝ) := by
      have : fallingDensity m (a : ℝ) = fallingDensity m (b : ℝ) := by rw [hab_nat]
      have := (hbound hm2).2; linarith [cliqueDensity_le_avg_zeroHalf_oneHalf R hA1 m,
        zeroHalfGraph_cliqueDensity_le hB ha0 m,
        hb ▸ oneHalfGraph_cliqueDensity_le R hA1 (hb ▸ hb0) m]
    have hpart_ones : ∀ i : Fin a, (B i).card = 1 := fun i ↦ by
      by_contra hne
      have hsum_lt : a < ∑ j : Fin a, (B j).card := calc a = ∑ _j : Fin a, 1 := by simp
        _ < ∑ j : Fin a, (B j).card := Finset.sum_lt_sum
            (fun j _ ↦ Nat.succ_le_of_lt (hB.1 j).card_pos)
            ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hB.1 i).card_pos (Ne.symm hne)⟩
      rw [hB.sum_card_eq, hb] at hsum_lt; omega
    have he_eq : ∀ u v : V, u ≠ v → R.eWeight u v = 1 := fun u v huv ↦ by
      obtain ⟨i, hui⟩ := hB.2.2.1 u; obtain ⟨j, hvj⟩ := hB.2.2.1 v
      have hij : i ≠ j := by
        rintro rfl; obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hpart_ones i)
        rw [hw, Finset.mem_singleton] at hui hvj; exact huv (hui.trans hvj.symm)
      exact hB.2.2.2.2.2 i j hij u hui v hvj
    have hbr : b = (2 * k + 1 - 1) / 2 := by omega
    have hv_eq : ∀ v : V, R.vWeight v = 1 / (((2 * k + 1 - 1) / 2 : ℕ) : ℝ) := by
      by_cases hb1 : b = 1
      · intro v; have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hb.trans hb1).le
        have huniv : (Finset.univ : Finset V) = {v} := by ext u; simp [Subsingleton.elim u v]
        have hsum := R.sum_vWeight; rw [huniv, Finset.sum_singleton] at hsum
        rw [hsum, ← hbr, hb1]; norm_num
      · have hm_le_b : m ≤ b := by
          by_cases hm3 : 3 ≤ m
          · have hmb_le : m ≤ Nat.choose m 2 := by
              rw [Nat.choose_two_right]; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr
                (Nat.mul_le_mul_left m (by omega : 2 ≤ m - 1))
            exact hmb_le.trans (hm.trans hab_le)
          · omega
        rw [oneHalfGraph_cliqueDensity_eq R hA1 m,
          ← factorial_mul_choose_mul_inv_pow_eq_fallingDensity b m hb0] at h1_eq
        have : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hes_eq : (Finset.univ : Finset V).esymmSum m R.vWeight =
            (Nat.choose (Finset.univ : Finset V).card m : ℝ) *
              ((∑ v : V, R.vWeight v) / ((Finset.univ : Finset V).card : ℝ)) ^ m := by
          have : (Finset.univ : Finset V).card = b := by simp [hb]
          rw [this, R.sum_vWeight]; nlinarith
        have hconst := (Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg
          (Finset.univ : Finset V) hm2 (by simpa [hb] using hm_le_b)
          (fun v _ ↦ R.vWeight_nonneg v)).mp hes_eq
        intro v; have := R.sum_vWeight
        have hsum' : ∑ u : V, R.vWeight u = (b : ℝ) * R.vWeight v := by
          rw [Finset.sum_congr rfl fun u _ ↦ hconst u (Finset.mem_univ _) v (Finset.mem_univ _),
            Finset.sum_const, Finset.card_univ, hb, nsmul_eq_mul]
        rw [← hbr]; exact eq_one_div_of_mul_eq_one_right (by linarith)
    exact ⟨by omega, hbr, hv_eq, he_eq⟩
  · let e : V ≃ Fin ((2 * k + 1 - 1) / 2) := Fintype.equivFinOfCardEq (hb.trans hbr)
    rw [← WeightedGraph.cliqueDensity_reindex e R m]
    refine congrArg (fun G : WeightedGraph (Fin ((2 * k + 1 - 1) / 2)) ↦ G.cliqueDensity m)
      (WeightedGraph.ext (by ext v; simp [WeightedGraph.reindex_vWeight, hv]) (by
        ext u v; simp only [WeightedGraph.reindex_eWeight, completeBalancedWeightedGraph_eWeight]
        by_cases huv : u = v <;> [ (subst huv; simp [R.eWeight_self]);
          simp [huv, he _ _ (e.symm.injective.ne huv)] ]))

private lemma even_sq_mul_pred (s : ℕ) : Even (s ^ 2 * (s - 1)) := by
  rcases s with _ | k
  · simp
  · rcases Nat.even_mul_succ_self k with ⟨m, hm⟩
    exact ⟨(k + 1) * m, by rw [Nat.add_sub_cancel, show (k + 1) ^ 2 * k =
      (k + 1) * (k * (k + 1)) by ring, hm]; ring⟩

private lemma choose_two_le_of_part_bound {s a b : ℕ} (hs : 1 ≤ s) (hb_le : b ≤ (s - 1) * a)
    (hbound : s ^ 2 * (s - 1) ≤ 2 * (a + b)) : Nat.choose s 2 ≤ a := by
  have hsa : a + b ≤ s * a := calc a + b ≤ a + (s - 1) * a := Nat.add_le_add_left hb_le a
    _ = 1 * a + (s - 1) * a := by rw [one_mul]
    _ = s * a := by rw [← Nat.add_mul, Nat.add_sub_of_le hs]
  have h2sa : s ^ 2 * (s - 1) ≤ 2 * s * a :=
    hbound.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hsa)
  have h2a : s * (s - 1) ≤ 2 * a := by nlinarith
  rw [Nat.choose_two_right]; exact Nat.div_le_of_le_mul (by linarith)

/-- For odd $t > s^2(s-1)/2$ ($s \ge 3$, $t \ge s + 2$), every weighted graph $R$ admitting a
$(b,a)$-partition with $a + b = t - 1$ satisfies $d_{K_s}(R) \le d_{K_s}(K_{(t-1)/2}^w)$, with
equality if and only if $R$ is the complete balanced weighted graph on $(t-1)/2$ vertices. -/
theorem odd_cliqueDensity_le_completeBalanced {V : Type*} [Fintype V]
    {s t a b : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t) (ht : Odd t)
    (hlarge : s ^ 2 * (s - 1) < 2 * t) (R : WeightedGraph V)
    (hpart : R.AdmitsWeightedPartition s b a) (hab : a + b = t - 1) :
    let hr : 0 < (t - 1) / 2 := by omega
    R.cliqueDensity s ≤ (completeBalancedWeightedGraph ((t - 1) / 2) hr).cliqueDensity s ∧
      (R.cliqueDensity s = (completeBalancedWeightedGraph ((t - 1) / 2) hr).cliqueDensity s ↔
        a = (t - 1) / 2 ∧ b = (t - 1) / 2 ∧
          (∀ v : V, R.vWeight v = 1 / (((t - 1) / 2 : ℕ) : ℝ)) ∧
          (∀ u v : V, u ≠ v → R.eWeight u v = 1)) := by
  rcases hpart with ⟨hb, _, _, _, _, B, hB, _, _, hA5⟩
  have ha_ge : Nat.choose s 2 ≤ a := by
    rcases hA5 with ⟨rfl, hcard⟩ | ⟨_, hcard⟩
    · have hb_eq : b = s := by
        have := hcard 0; have := hB.sum_card_eq; rw [Fin.sum_univ_one, hb] at *; omega
      exfalso; have hs1 : 2 ≤ s - 1 := by omega
      have hsq : 2 * (s + 2) ≤ s ^ 2 * (s - 1) := by nlinarith
      omega
    · have hb_le : b ≤ (s - 1) * a := by
        rw [← hb, ← hB.sum_card_eq]
        exact (Finset.sum_le_sum fun i _ ↦ hcard i).trans_eq (by simp [mul_comm])
      have hle : s ^ 2 * (s - 1) ≤ 2 * (a + b) := by
        rcases even_sq_mul_pred s with ⟨m, hm⟩; rw [hm] at hlarge; omega
      exact choose_two_le_of_part_bound (by omega) hb_le hle
  have hgen := odd_cliqueDensity_le_completeBalanced_of_hasBlockPartition R hB hb ht hab ha_ge
  exact ⟨hgen.1, hgen.2 (by omega)⟩

end OddCase

/-! ### 3. Lemma 4.1(2): Even $t > s^2(s-1)/2 + s$ -/

section EvenCase

private lemma pos_weightedTuranDensity {s t : ℕ} (hs : 1 ≤ s) (ht : 2 * s + 1 ≤ t) :
    0 < weightedTuranDensity s t := by
  let K : WeightedGraph (Fin s) := completeBalancedWeightedGraph s hs
  have hfree : K.IsWeightedCliqueFree t := fun S₁ S₂ hwc ↦ by
    have h₁ : S₁.card ≤ s := by simpa using Finset.card_le_univ S₁
    have h₂ : S₂.card ≤ s := by simpa using Finset.card_le_univ S₂
    have := hwc.2.2.2.1; omega
  have hpos : 0 < K.cliqueDensity s := by
    rw [cliqueDensity_completeBalancedWeightedGraph]
    exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl))
      (pow_pos (Nat.cast_pos.mpr hs) s)
  exact lt_of_lt_of_le hpos (cliqueDensity_le_weightedTuranDensity K hfree)

private noncomputable def subDensity {A B : Type*} [Fintype A] [Fintype B]
    (R : WeightedGraph (A ⊕ B)) (k : ℕ) : ℝ :=
  ∑ τ : Fin k → B, (∏ i : Fin k, R.vWeight (Sum.inr (τ i))) *
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (Sum.inr (τ i)) (Sum.inr (τ j))

@[simp] private lemma subDensity_zero {A B : Type*} [Fintype A] [Fintype B]
    (R : WeightedGraph (A ⊕ B)) : subDensity R 0 = 1 := by simp [subDensity]

private lemma subDensity_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (R : WeightedGraph (A ⊕ B)) (k : ℕ) : 0 ≤ subDensity R k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)

private lemma prod_lt_eq_prod_pair {s : ℕ} (f : Fin s → Fin s → ℝ) :
    (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin s × Fin s ↦ p.1 < p.2), f p.1 p.2 := by
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin s ↦ Finset.univ.filter (fun j ↦ i < j)) f]
  refine Finset.prod_bij (fun q _ ↦ (q.1, q.2))
    (fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma exists_left {A B : Type*} {s : ℕ} {I : Finset (Fin s)} (e₁ : Fin I.card ≃o I)
    (σ : Fin s → A ⊕ B) (hσ : Finset.univ.filter (fun i ↦ (σ i).isLeft) = I) (i : Fin I.card) :
    ∃ a, σ (e₁ i).1 = Sum.inl a := by
  have hm : (e₁ i).1 ∈ Finset.univ.filter (fun k ↦ (σ k).isLeft) := hσ ▸ (e₁ i).2
  cases h : σ (e₁ i).1 with | inl a => exact ⟨a, rfl⟩ | inr _ => simp [h] at hm

private noncomputable def extractLeft {A B : Type*} {s : ℕ} {I : Finset (Fin s)}
    (e₁ : Fin I.card ≃o I) (σ : Fin s → A ⊕ B)
    (hσ : Finset.univ.filter (fun i ↦ (σ i).isLeft) = I) (i : Fin I.card) : A :=
  Classical.choose (exists_left e₁ σ hσ i)

private lemma extractLeft_spec {A B : Type*} {s : ℕ} {I : Finset (Fin s)} (e₁ : Fin I.card ≃o I)
    (σ : Fin s → A ⊕ B) (hσ : Finset.univ.filter (fun i ↦ (σ i).isLeft) = I) (i : Fin I.card) :
    σ (e₁ i).1 = Sum.inl (extractLeft e₁ σ hσ i) := Classical.choose_spec (exists_left e₁ σ hσ i)

private lemma exists_right {A B : Type*} {s m : ℕ} {Ic : Finset (Fin s)} (e₂ : Fin m ≃o Ic)
    (σ : Fin s → A ⊕ B) (hσ : Finset.univ.filter (fun i ↦ ¬ (σ i).isLeft) = Ic) (i : Fin m) :
    ∃ b, σ (e₂ i).1 = Sum.inr b := by
  have hm : (e₂ i).1 ∈ Finset.univ.filter (fun k ↦ ¬ (σ k).isLeft) := hσ ▸ (e₂ i).2
  cases h : σ (e₂ i).1 with | inr b => exact ⟨b, rfl⟩ | inl _ => simp [h] at hm

private noncomputable def extractRight {A B : Type*} {s m : ℕ} {Ic : Finset (Fin s)}
    (e₂ : Fin m ≃o Ic) (σ : Fin s → A ⊕ B)
    (hσ : Finset.univ.filter (fun i ↦ ¬ (σ i).isLeft) = Ic) (i : Fin m) : B :=
  Classical.choose (exists_right e₂ σ hσ i)

private lemma extractRight_spec {A B : Type*} {s m : ℕ} {Ic : Finset (Fin s)} (e₂ : Fin m ≃o Ic)
    (σ : Fin s → A ⊕ B) (hσ : Finset.univ.filter (fun i ↦ ¬ (σ i).isLeft) = Ic) (i : Fin m) :
    σ (e₂ i).1 = Sum.inr (extractRight e₂ σ hσ i) := Classical.choose_spec (exists_right e₂ σ hσ i)

private lemma prod_lt_relabel {s m : ℕ} {I : Finset (Fin s)} (e : Fin m ≃o I)
    (g : Fin s → Fin s → ℝ) :
    ∏ p ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin s × Fin s ↦ p.1 < p.2)).filter
        (fun p ↦ p.1 ∈ I ∧ p.2 ∈ I), g p.1 p.2 =
      ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), g (e i).1 (e j).1 := by
  rw [prod_lt_eq_prod_pair (fun i j ↦ g (e i).1 (e j).1)]; symm
  refine Finset.prod_bij (fun q _ ↦ ((e q.1).1, (e q.2).1))
    (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, e.strictMono (Finset.mem_filter.mp hq).2⟩,
      (e q.1).2, (e q.2).2⟩)
    (fun _ _ _ _ heq ↦ Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst heq)))
      (e.injective (Subtype.ext (congrArg Prod.snd heq))))
    (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨hpP, hp1, hp2⟩
                   exact ⟨(e.symm ⟨p.1, hp1⟩, e.symm ⟨p.2, hp2⟩), Finset.mem_filter.mpr
                     ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                       e.symm.strictMono (Finset.mem_filter.mp hpP).2⟩, by simp⟩) (fun _ _ ↦ rfl)

private lemma prod_eWeight_join_split {A B : Type*} [Fintype A] [Fintype B]
    (R : WeightedGraph (A ⊕ B)) (R₀ : WeightedGraph A)
    (hcross : ∀ a b, R.eWeight (Sum.inl a) (Sum.inr b) = 1)
    (he₀ : ∀ a₁ a₂, R.eWeight (Sum.inl a₁) (Sum.inl a₂) = R₀.eWeight a₁ a₂)
    {s : ℕ} (I Ic : Finset (Fin s)) (hIc_eq : Ic = Iᶜ)
    (e₁ : Fin I.card ≃o I) (e₂ : Fin (s - I.card) ≃o Ic)
    (σ : Fin s → A ⊕ B) (hσ : Finset.univ.filter (fun i ↦ (σ i).isLeft) = I)
    (hσc : Finset.univ.filter (fun i ↦ ¬ (σ i).isLeft) = Ic) :
    (∏ k : Fin s, ∏ l ∈ Finset.univ.filter (fun l ↦ k < l), R.eWeight (σ k) (σ l)) =
      (∏ i : Fin I.card, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        R₀.eWeight (extractLeft e₁ σ hσ i) (extractLeft e₁ σ hσ j)) *
      (∏ i : Fin (s - I.card), ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        R.eWeight (Sum.inr (extractRight e₂ σ hσc i)) (Sum.inr (extractRight e₂ σ hσc j))) := by
  classical
  rw [prod_lt_eq_prod_pair (fun k l ↦ R.eWeight (σ k) (σ l))]
  let P := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin s × Fin s ↦ p.1 < p.2)
  let P₁ := P.filter (fun p : Fin s × Fin s ↦ p.1 ∈ I ∧ p.2 ∈ I)
  let P₂ := P.filter (fun p : Fin s × Fin s ↦ p.1 ∈ Ic ∧ p.2 ∈ Ic)
  have hmem_Ic : ∀ k, k ∈ Ic ↔ k ∉ I := fun k ↦ by rw [hIc_eq, Finset.mem_compl]
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    (hmem_Ic _).mp (Finset.mem_filter.mp hp₂).2.1 (Finset.mem_filter.mp hp₁).2.1
  have hcross_one : ∀ p ∈ P, p ∉ P₁ ∪ P₂ → R.eWeight (σ p.1) (σ p.2) = 1 := fun p hp hnot ↦ by
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, hp, true_and, not_or, not_and] at hnot
    by_cases hp1 : p.1 ∈ I
    · have hm1 : p.1 ∈ Finset.univ.filter (fun k ↦ (σ k).isLeft) := hσ ▸ hp1
      have hm2 : p.2 ∉ Finset.univ.filter (fun k ↦ (σ k).isLeft) := hσ ▸ hnot.1 hp1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
      rcases h1' : σ p.1 with a | _ <;> rcases h2' : σ p.2 with _ | b <;> simp_all
    · have hp2 : p.2 ∈ I := by by_contra h2; exact hnot.2 ((hmem_Ic _).mpr hp1) ((hmem_Ic _).mpr h2)
      have hm1 : p.1 ∉ Finset.univ.filter (fun k ↦ (σ k).isLeft) := hσ ▸ hp1
      have hm2 : p.2 ∈ Finset.univ.filter (fun k ↦ (σ k).isLeft) := hσ ▸ hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
      rcases h1' : σ p.1 with _ | b <;> rcases h2' : σ p.2 with a | _ <;> simp_all [R.eWeight_symm]
  rw [← Finset.prod_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) hcross_one, Finset.prod_union hdisj,
    prod_lt_relabel e₁ (fun k l ↦ R.eWeight (σ k) (σ l)),
    prod_lt_relabel e₂ (fun k l ↦ R.eWeight (σ k) (σ l))]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
    (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
  · rw [extractLeft_spec e₁ σ hσ i, extractLeft_spec e₁ σ hσ j, he₀]
  · rw [extractRight_spec e₂ σ hσc i, extractRight_spec e₂ σ hσc j]

private lemma cliqueDensity_join {A B : Type*} [Fintype A] [Fintype B]
    (R : WeightedGraph (A ⊕ B)) (R₀ : WeightedGraph A) (q : ℝ)
    (hcross : ∀ a b, R.eWeight (Sum.inl a) (Sum.inr b) = 1)
    (hv₀ : ∀ a, R.vWeight (Sum.inl a) = q * R₀.vWeight a)
    (he₀ : ∀ a₁ a₂, R.eWeight (Sum.inl a₁) (Sum.inl a₂) = R₀.eWeight a₁ a₂) (s : ℕ) :
    R.cliqueDensity s = ∑ m ∈ Finset.range (s + 1),
      (Nat.choose s m : ℝ) * (q ^ m * R₀.cliqueDensity m) * subDensity R (s - m) := by
  classical
  rw [WeightedGraph.cliqueDensity_def, ← Finset.sum_fiberwise_of_maps_to
    (fun (_ : Fin s → A ⊕ B) _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (g := fun σ ↦ Finset.univ.filter (fun i : Fin s ↦ (σ i).isLeft))]
  have hpart_sum : ∀ I ∈ (Finset.univ : Finset (Fin s)).powerset,
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin s → A ⊕ B ↦
          Finset.univ.filter (fun i ↦ (σ i).isLeft) = I),
        (∏ i : Fin s, R.vWeight (σ i)) *
          ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j)) =
        (q ^ I.card * R₀.cliqueDensity I.card) * subDensity R (s - I.card) := by
    intro I _
    let m := I.card; let Ic : Finset (Fin s) := Iᶜ
    let e₁ : Fin m ≃o I := I.orderIsoOfFin rfl
    let e₂ : Fin (s - m) ≃o Ic := Ic.orderIsoOfFin (by simp [Ic, m, Finset.card_compl])
    have hc_of : ∀ {σ : Fin s → A ⊕ B}, Finset.univ.filter (fun i ↦ (σ i).isLeft) = I →
        Finset.univ.filter (fun i ↦ ¬ (σ i).isLeft) = Ic := fun hσ ↦ by
      ext k; simp only [Ic, Finset.mem_compl, ← hσ, Finset.mem_filter, Finset.mem_univ, true_and]
    let fx : (Fin m → A) → ℝ := fun x ↦ q ^ m * ((∏ i : Fin m, R₀.vWeight (x i)) *
      ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R₀.eWeight (x i) (x j))
    let gy : (Fin (s - m) → B) → ℝ := fun y ↦ (∏ i : Fin (s - m), R.vWeight (Sum.inr (y i))) *
      ∏ i : Fin (s - m), ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        R.eWeight (Sum.inr (y i)) (Sum.inr (y j))
    have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : Fin s → A ⊕ B ↦
            Finset.univ.filter (fun i ↦ (σ i).isLeft) = I), (∏ i : Fin s, R.vWeight (σ i)) *
            ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j)) =
          ∑ p ∈ (Finset.univ : Finset ((Fin m → A) × (Fin (s - m) → B))), fx p.1 * gy p.2 := by
      refine Finset.sum_bij (fun σ hσ ↦ (extractLeft e₁ σ (Finset.mem_filter.mp hσ).2,
          extractRight e₂ σ (hc_of (Finset.mem_filter.mp hσ).2))) (fun _ _ ↦ Finset.mem_univ _)
        (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
          ext k; by_cases hk : k ∈ I
          · obtain ⟨i, hi⟩ := e₁.surjective ⟨k, hk⟩
            have hik : k = (e₁ i).1 := (congrArg Subtype.val hi).symm
            have hf := congrArg (fun p ↦ p.1 i) heq; dsimp only at hf
            rw [hik, extractLeft_spec e₁ σ₁ (Finset.mem_filter.mp hσ₁).2 i,
              extractLeft_spec e₁ σ₂ (Finset.mem_filter.mp hσ₂).2 i, hf]
          · obtain ⟨i, hi⟩ := e₂.surjective ⟨k, Finset.mem_compl.mpr hk⟩
            have hik : k = (e₂ i).1 := (congrArg Subtype.val hi).symm
            have hf := congrArg (fun p ↦ p.2 i) heq; dsimp only at hf
            rw [hik, extractRight_spec e₂ σ₁ (hc_of (Finset.mem_filter.mp hσ₁).2) i,
              extractRight_spec e₂ σ₂ (hc_of (Finset.mem_filter.mp hσ₂).2) i, hf])
        (fun p _ ↦ by
          let σ : Fin s → A ⊕ B := fun k ↦ if hk : k ∈ I then Sum.inl (p.1 (e₁.symm ⟨k, hk⟩))
            else Sum.inr (p.2 (e₂.symm ⟨k, Finset.mem_compl.mpr hk⟩))
          have hσI : Finset.univ.filter (fun i ↦ (σ i).isLeft) = I := by
            ext k; simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> simp_all
          refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσI⟩, Prod.ext ?_ ?_⟩
          · ext i; exact Sum.inl.inj
              ((extractLeft_spec e₁ σ hσI i).symm.trans (by simp [σ, (e₁ i).2]))
          · ext i; exact Sum.inr.inj ((extractRight_spec e₂ σ (hc_of hσI) i).symm.trans
              (by simp [σ, Finset.mem_compl.mp (e₂ i).2])))
        (fun σ hσ ↦ by
          have hσI := (Finset.mem_filter.mp hσ).2; have hσIc := hc_of hσI
          have hL : ∏ k ∈ I, R.vWeight (σ k) =
              q ^ m * ∏ i : Fin m, R₀.vWeight (extractLeft e₁ σ hσI i) := by
            rw [← Finset.prod_coe_sort I (fun k ↦ R.vWeight (σ k)),
              ← Equiv.prod_comp e₁.toEquiv (fun x : I ↦ R.vWeight (σ x.1)),
              show q ^ m = ∏ _i : Fin m, q by simp, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ ↦ by
              rw [RelIso.coe_fn_toEquiv, extractLeft_spec e₁ σ hσI i, hv₀]
          have hR : ∏ k ∈ Iᶜ, R.vWeight (σ k) =
              ∏ i : Fin (s - m), R.vWeight (Sum.inr (extractRight e₂ σ hσIc i)) := by
            change ∏ k ∈ Ic, R.vWeight (σ k) = _
            rw [← Finset.prod_coe_sort Ic (fun k ↦ R.vWeight (σ k)),
              ← Equiv.prod_comp e₂.toEquiv (fun x : Ic ↦ R.vWeight (σ x.1))]
            exact Finset.prod_congr rfl fun i _ ↦ by
              rw [RelIso.coe_fn_toEquiv, extractRight_spec e₂ σ hσIc i]
          rw [← Finset.prod_mul_prod_compl I (fun k ↦ R.vWeight (σ k)), hL, hR,
            prod_eWeight_join_split R R₀ hcross he₀ I Ic rfl e₁ e₂ σ hσI hσIc]
          dsimp [fx, gy]; ring)
    rw [hbij, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    dsimp only [fx, gy]; rw [← Finset.mul_sum, ← WeightedGraph.cliqueDensity_def, ← subDensity]
  rw [Finset.sum_congr rfl hpart_sum, ← Finset.sum_fiberwise_of_maps_to
    (fun (I : Finset (Fin s)) _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I))) (g := Finset.card)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl (fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]), Finset.sum_const,
    nsmul_eq_mul, show ((Finset.univ : Finset (Fin s)).powerset.filter (·.card = m)).card =
      Nat.choose s m by rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]]; ring

private lemma compl_weight_pos_of_extremal {V : Type*} [Fintype V]
    {s t a : ℕ} (hs : 3 ≤ s) (hlarge : s ^ 2 * (s - 1) + 2 * s < 2 * t)
    (R : WeightedGraph V) {B : Fin a → Finset V} (k : Fin a)
    (hBk_le : (B k).card ≤ s - 1) (hext : R.cliqueDensity s = weightedTuranDensity s t) :
    0 < 1 - ∑ v ∈ B k, R.vWeight v := by
  classical
  have hs1 : 2 ≤ s - 1 := by omega
  have h2s1 : 2 * s + 1 ≤ t := by nlinarith
  have htur_pos := pos_weightedTuranDensity (by omega) h2s1
  have hq_eq : 1 - ∑ v ∈ B k, R.vWeight v = ∑ v ∈ (B k)ᶜ, R.vWeight v := by
    have := R.sum_vWeight; rw [← Finset.sum_add_sum_compl (B k)] at this; linarith
  by_contra hle
  have hq0 : 1 - ∑ v ∈ B k, R.vWeight v = 0 :=
    le_antisymm (not_lt.mp hle) (hq_eq ▸ Finset.sum_nonneg fun v _ ↦ R.vWeight_nonneg v)
  have hv_zero : ∀ v ∉ B k, R.vWeight v = 0 := fun v hv ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ R.vWeight_nonneg v).mp
      (hq0 ▸ hq_eq).symm v (Finset.mem_compl.mpr hv)
  have hdens0 : R.cliqueDensity s = 0 := by
    rw [R.cliqueDensity_eq_sum_inj]; refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    by_cases hall : ∀ i : Fin s, σ i ∈ B k
    · have hle' := Fintype.card_le_of_injective (fun i : Fin s ↦ (⟨σ i, hall i⟩ : B k))
        fun i j h ↦ (Finset.mem_filter.mp hσ).2 (congrArg Subtype.val h)
      simp only [Fintype.card_fin, Fintype.card_coe] at hle'; omega
    · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hv_zero _ hi₀), zero_mul]
  linarith

private noncomputable def erasePartGraph {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (S : Finset V) (q : ℝ) (hq : 0 < q)
    (hsum : ∑ u : {v : V // v ∉ S}, R.vWeight u.1 = q) : WeightedGraph {v : V // v ∉ S} where
  vWeight u := R.vWeight u.1 / q; eWeight u v := R.eWeight u.1 v.1
  vWeight_nonneg u := div_nonneg (R.vWeight_nonneg u.1) hq.le
  sum_vWeight := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hq.ne']
  eWeight_nonneg u v := R.eWeight_nonneg u.1 v.1; eWeight_le_one u v := R.eWeight_le_one u.1 v.1
  eWeight_symm u v := R.eWeight_symm u.1 v.1; eWeight_self u := R.eWeight_self u.1

private lemma hasBlockPartition_erasePart {V : Type*} [Fintype V] [DecidableEq V]
    {R : WeightedGraph V} {a a' : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) (k : Fin a) (ha_eq : a = a' + 1)
    {q : ℝ} (hq : 0 < q) (hsum : ∑ u : {v : V // v ∉ B k}, R.vWeight u.1 = q) :
    (erasePartGraph R (B k) q hq hsum).HasBlockPartition a'
      (fun i ↦ (B (Fin.cast ha_eq.symm ((Fin.cast ha_eq k).succAbove i))).subtype
        (fun v ↦ v ∉ B k)) := by
  let k' : Fin (a' + 1) := Fin.cast ha_eq k
  have hcast_ne : ∀ {i j : Fin a'}, i ≠ j →
      Fin.cast ha_eq.symm (k'.succAbove i) ≠ Fin.cast ha_eq.symm (k'.succAbove j) :=
    fun hij heq ↦ hij (Fin.succAbove_right_injective
      (Fin.ext (by simpa using congrArg Fin.val heq)))
  refine ⟨fun i ↦ ?_, fun i j hij ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
      Finset.disjoint_left.mp (hB.2.1 _ _ (hcast_ne hij))
        (Finset.mem_subtype.mp hu₁) (Finset.mem_subtype.mp hu₂),
    fun u ↦ ?_, fun i u hu v hv ↦ congrArg (· / q)
      (hB.2.2.2.1 _ u.1 (Finset.mem_subtype.mp hu) v.1 (Finset.mem_subtype.mp hv)),
    fun i u hu v hv huv ↦ hB.2.2.2.2.1 _ u.1 (Finset.mem_subtype.mp hu) v.1
      (Finset.mem_subtype.mp hv) (fun h ↦ huv (Subtype.ext h)),
    fun i j hij u hu v hv ↦ hB.2.2.2.2.2 _ _ (hcast_ne hij) u.1 (Finset.mem_subtype.mp hu) v.1
      (Finset.mem_subtype.mp hv)⟩
  · have hne_k : Fin.cast ha_eq.symm (k'.succAbove i) ≠ k := fun heq ↦
      Fin.succAbove_ne k' i (by simpa [k'] using congrArg (Fin.cast ha_eq) heq)
    obtain ⟨v, hv⟩ := hB.1 (Fin.cast ha_eq.symm (k'.succAbove i))
    exact ⟨⟨v, Finset.disjoint_left.mp (hB.2.1 _ k hne_k) hv⟩, Finset.mem_subtype.mpr hv⟩
  · obtain ⟨j, hj⟩ := hB.2.2.1 u.1; have hjk : j ≠ k := by rintro rfl; exact u.2 hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun heq ↦
      hjk (Fin.ext (by simpa [k'] using congrArg Fin.val heq)) : Fin.cast ha_eq j ≠ k')
    exact ⟨i, Finset.mem_subtype.mpr (by
      rw [show Fin.cast ha_eq.symm (k'.succAbove i) = j from
        Fin.ext (by simpa using congrArg Fin.val hi)]; exact hj)⟩

private noncomputable def replaceComplGraph {V : Type*} [Fintype V]
    (R : WeightedGraph V) (S : Finset V) (r : ℕ) (hr : 0 < r)
    (q : ℝ) (hq : 0 ≤ q) (hq_sum : q + ∑ v ∈ S, R.vWeight v = 1) :
    WeightedGraph (Fin r ⊕ {v : V // v ∈ S}) where
  vWeight := Sum.elim (fun _ ↦ q / (r : ℝ)) (fun v ↦ R.vWeight v.1)
  eWeight x y := match x, y with
    | Sum.inl u₁, Sum.inl u₂ => (completeBalancedWeightedGraph r hr).eWeight u₁ u₂
    | Sum.inr v₁, Sum.inr v₂ => R.eWeight v₁.1 v₂.1 | _, _ => 1
  vWeight_nonneg x := by
    rcases x with u | v <;> [exact div_nonneg hq (Nat.cast_nonneg r); exact R.vWeight_nonneg v.1]
  sum_vWeight := by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (r : ℝ) * (q / (r : ℝ)) = q := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')
    have h2 : ∑ v : {v : V // v ∈ S}, R.vWeight v.1 = ∑ v ∈ S, R.vWeight v :=
      Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, h2, hq_sum]
  eWeight_nonneg x y := by rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> first
    | exact (completeBalancedWeightedGraph r hr).eWeight_nonneg u₁ u₂
    | exact zero_le_one | exact R.eWeight_nonneg v₁.1 v₂.1
  eWeight_le_one x y := by rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> first
    | exact (completeBalancedWeightedGraph r hr).eWeight_le_one u₁ u₂
    | exact le_rfl | exact R.eWeight_le_one v₁.1 v₂.1
  eWeight_symm x y := by rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;> first
    | exact (completeBalancedWeightedGraph r hr).eWeight_symm u₁ u₂
    | rfl | exact R.eWeight_symm v₁.1 v₂.1
  eWeight_self x := by rcases x with u | v <;> first
    | exact (completeBalancedWeightedGraph r hr).eWeight_self u | exact R.eWeight_self v.1

private lemma replaceComplGraph_isWeightedCliqueFree {V : Type*} [Fintype V]
    {R : WeightedGraph V} {a : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) (k : Fin a) {r t : ℕ} (hr : 0 < r)
    (ht : 2 * r + (B k).card + 2 = t)
    (q : ℝ) (hq : 0 ≤ q) (hq_sum : q + ∑ v ∈ B k, R.vWeight v = 1) :
    (replaceComplGraph R (B k) r hr q hq hq_sum).IsWeightedCliqueFree t := by
  classical
  intro S₁ S₂ hwc
  have hS₁ : S₁.card ≤ r + (B k).card := by simpa [Fintype.card_sum] using Finset.card_le_univ S₁
  let S₂L := S₂.filter (fun x : Fin r ⊕ {v : V // v ∈ B k} ↦ x.isLeft)
  let S₂R := S₂.filter (fun x : Fin r ⊕ {v : V // v ∈ B k} ↦ ¬ x.isLeft)
  have hcard_split : S₂.card = S₂L.card + S₂R.card :=
    (Finset.card_filter_add_card_filter_not (fun x : Fin r ⊕ {v : V // v ∈ B k} ↦ x.isLeft)).symm
  have hL_le : S₂L.card ≤ r := by
    have hinj : Function.Injective (fun x : S₂L ↦ match x.1 with
        | Sum.inl u => u | Sum.inr _ => ⟨0, hr⟩) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
      have hxL := (Finset.mem_filter.mp hx).2; have hyL := (Finset.mem_filter.mp hy).2
      rcases x with ux | _ <;> rcases y with uy | _ <;> simp_all
    simpa using Fintype.card_le_of_injective _ hinj
  have hR_le : S₂R.card ≤ 1 := by
    rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
    have hcl := (hwc.2.2.2.2.2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy).2
    have hxR := (Finset.mem_filter.mp hx).2; have hyR := (Finset.mem_filter.mp hy).2
    rcases x with _ | vx <;> rcases y with _ | vy <;> simp at hxR hyR ⊢
    have hew := hB.2.2.2.2.1 k vx.1 vx.2 vy.1 vy.2
      (fun h ↦ hxy (congrArg Sum.inr (Subtype.ext h)))
    simp only [replaceComplGraph] at hcl; linarith
  have hsum := hwc.2.2.2.1; omega

/-- For even $t > s^2(s-1)/2 + s$ ($s \ge 3$, $t \ge s + 2$), if a weighted graph $R$ on $b$
vertices has a block partition $B_1, \dots, B_a$ satisfying `SatisfiesA3` and `SatisfiesA5` with
$a + b = t - 1$ and extremal density $d_{K_s}(R) = \pi_s(\mathcal{K}_t)$, then one part $B_k$ has
size $2$ and all other $a - 1$ parts have size $1$. -/
theorem even_extremal_part_sizes {V : Type*} [Fintype V]
    {s t a b : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t) (ht : Even t)
    (hlarge : s ^ 2 * (s - 1) + 2 * s < 2 * t) (R : WeightedGraph V)
    (B : Fin a → Finset V) (hB : R.HasBlockPartition a B)
    (hA3 : WeightedGraph.SatisfiesA3 B) (hA5 : WeightedGraph.SatisfiesA5 B s)
    (hb : Fintype.card V = b) (hab : a + b = t - 1)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) :
    ∃ k : Fin a, (B k).card = 2 ∧ ∀ i : Fin a, i ≠ k → (B i).card = 1 := by
  classical
  have ha2 : 2 ≤ a := by
    rcases hA5 with ⟨rfl, hcard⟩ | ⟨ha2, _⟩
    · have := hcard 0; have := hB.sum_card_eq; rw [Fin.sum_univ_one, hb] at *
      have hs1 : 2 ≤ s - 1 := by omega
      have hsq : 4 ≤ s ^ 2 * (s - 1) := by nlinarith
      omega
    · exact ha2
  have hle_s1 : ∀ i : Fin a, (B i).card ≤ s - 1 := by
    rcases hA5 with ⟨rfl, _⟩ | ⟨_, hcard⟩ <;> [omega; exact hcard]
  have hk_exists : ∃ k : Fin a, Even (B k).card := by
    by_contra hall; push Not at hall
    have heven_sum : Even (∑ i : Fin a, ((B i).card + 1)) := Finset.induction_on Finset.univ
      ⟨0, rfl⟩ fun i _ hi ih ↦ by
        rw [Finset.sum_insert hi]; exact (hall i).add_one.add ih
    have hsum_eq : ∑ i : Fin a, ((B i).card + 1) = a + b := by
      rw [Finset.sum_add_distrib, hB.sum_card_eq, hb, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
    rw [hsum_eq, hab] at heven_sum; rcases ht with ⟨m, rfl⟩
    exact (Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩) heven_sum
  rcases hk_exists with ⟨k, hk_even⟩
  let q : ℝ := 1 - ∑ v ∈ B k, R.vWeight v
  have hq_pos : 0 < q := compl_weight_pos_of_extremal hs hlarge R k (hle_s1 k) hext
  have hq_eq : q = ∑ v ∈ (B k)ᶜ, R.vWeight v := by
    have := R.sum_vWeight; rw [← Finset.sum_add_sum_compl (B k)] at this; dsimp only [q]; linarith
  let V₀ := {v : V // v ∉ B k}; let V₁ := {v : V // v ∈ B k}
  let a' := a - 1; let b' := b - (B k).card; let t' := t - (B k).card - 1; let r := (t' - 1) / 2
  have ha_eq : a = a' + 1 := by omega
  have hBk_le_b : (B k).card ≤ b := hb ▸ Finset.card_le_univ (B k)
  have hV₀_card : Fintype.card V₀ = b' := by simp [V₀, b', hb]
  have ht'_odd : Odd t' := by
    rcases ht with ⟨m, rfl⟩; rcases hk_even with ⟨n, hn⟩; exact ⟨m - n - 1, by dsimp [t']; omega⟩
  have hr_pos : 0 < r := by
    rcases ht with ⟨m, rfl⟩; rcases hk_even with ⟨n, hn⟩; have := hle_s1 k; dsimp [r, t']; omega
  have hsum_V₀ : ∑ u : V₀, R.vWeight u.1 = q := by
    rw [hq_eq]; exact Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_compl.mpr u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.mem_compl.mp hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  let R₀ := erasePartGraph R (B k) q hq_pos hsum_V₀
  let B₀ := fun i ↦ (B (Fin.cast ha_eq.symm ((Fin.cast ha_eq k).succAbove i))).subtype
    (fun v ↦ v ∉ B k)
  have hB₀ := hasBlockPartition_erasePart hB k ha_eq hq_pos hsum_V₀
  have hab' : a' + b' = t' - 1 := by dsimp [a', b', t']; omega
  have ha'_ge_s : Nat.choose s 2 ≤ a' := by
    have hb'_le : b' ≤ (s - 1) * a' := by
      rw [← hV₀_card, ← hB₀.sum_card_eq]
      exact (Finset.sum_le_sum fun i _ ↦ (Finset.card_le_card_of_injOn (fun x ↦ x.1)
        (fun _ hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)).trans
          (hle_s1 _)).trans_eq (by simp [mul_comm])
    have h2t_ge : s ^ 2 * (s - 1) + 2 * s + 2 ≤ 2 * t := by
      rcases even_sq_mul_pred s with ⟨p, hp⟩; rcases ht with ⟨q', rfl⟩
      rcases (⟨p + s, by rw [hp]; ring⟩ : Even (s ^ 2 * (s - 1) + 2 * s)) with ⟨m, hm⟩; omega
    have h2t'_ge : s ^ 2 * (s - 1) ≤ 2 * (a' + b') := by
      have := hle_s1 k; dsimp only [t'] at *; omega
    exact choose_two_le_of_part_bound (by omega) hb'_le h2t'_ge
  have hodd_m : ∀ m ≤ s,
      R₀.cliqueDensity m ≤ (completeBalancedWeightedGraph r hr_pos).cliqueDensity m :=
    fun m hm_le ↦ (odd_cliqueDensity_le_completeBalanced_of_hasBlockPartition
      R₀ hB₀ hV₀_card ht'_odd hab' ((Nat.choose_le_choose 2 hm_le).trans ha'_ge_s)).1
  let e : V ≃ V₀ ⊕ V₁ :=
    { toFun := fun v ↦ if hv : v ∈ B k then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ B k <;> simp [hv]
      right_inv := fun x ↦ by rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [hv] }
  let Re := R.reindex e; let K := completeBalancedWeightedGraph r hr_pos
  have hRe_join : Re.cliqueDensity s = ∑ j ∈ Finset.range (s + 1),
      (Nat.choose s j : ℝ) * (q ^ j * R₀.cliqueDensity j) * subDensity Re (s - j) := by
    refine cliqueDensity_join Re R₀ q (fun a₁ b₁ ↦ ?_) (fun _ ↦ (mul_div_cancel₀ _ hq_pos.ne').symm)
      (fun _ _ ↦ rfl) s
    obtain ⟨ia, hia⟩ := hB.2.2.1 a₁.1
    exact hB.2.2.2.2.2 ia k (by rintro rfl; exact a₁.2 hia) a₁.1 hia b₁.1 b₁.2
  have hq_sum : q + ∑ v ∈ B k, R.vWeight v = 1 := by dsimp [q]; ring
  let R' := replaceComplGraph R (B k) r hr_pos q hq_pos.le hq_sum
  have hR'_join : R'.cliqueDensity s = ∑ j ∈ Finset.range (s + 1),
      (Nat.choose s j : ℝ) * (q ^ j * K.cliqueDensity j) * subDensity R' (s - j) :=
    cliqueDensity_join R' K q (fun _ _ ↦ rfl)
      (fun u ↦ by simp [R', replaceComplGraph, K, completeBalancedWeightedGraph_vWeight]; ring)
      (fun _ _ ↦ rfl) s
  have hsub_eq : ∀ j, subDensity R' j = subDensity Re j := fun j ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by simp [R', replaceComplGraph, Re, e])
      (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun l _ ↦ by
        simp [R', replaceComplGraph, Re, e])
  have h2r_eq : 2 * r + (B k).card + 2 = t := by
    rcases ht'_odd with ⟨m, hm⟩; have := hle_s1 k; dsimp only [r, t'] at *; omega
  have hR'_free : R'.IsWeightedCliqueFree t :=
    replaceComplGraph_isWeightedCliqueFree hB k hr_pos h2r_eq q hq_pos.le hq_sum
  have hrest_one : ∀ i : Fin a, i ≠ k → (B i).card = 1 := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨j, hjk, _⟩
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq (fun heq ↦
      hjk (Fin.ext (by simpa using congrArg Fin.val heq)) : Fin.cast ha_eq j ≠ Fin.cast ha_eq k)
    have hi₀_gt1 : 1 < (B₀ i₀).card := by
      have hsub_eq_B : (B₀ i₀).card = (B j).card := by
        dsimp only [B₀]; rw [show Fin.cast ha_eq.symm ((Fin.cast ha_eq k).succAbove i₀) = j from
          Fin.ext (by simp [hi₀])]
        exact Finset.card_bij (fun u _ ↦ u.1) (fun _ hu ↦ Finset.mem_subtype.mp hu)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦
            ⟨⟨v, Finset.disjoint_left.mp (hB.2.1 j k hjk) hv⟩, Finset.mem_subtype.mpr hv, rfl⟩)
      have := (hB.1 j).card_pos; omega
    have ha'_lt_b' : a' < b' := calc a' = ∑ _i : Fin a', 1 := by simp
      _ < ∑ i : Fin a', (B₀ i).card := Finset.sum_lt_sum
          (fun i _ ↦ Nat.succ_le_of_lt (hB₀.1 i).card_pos) ⟨i₀, Finset.mem_univ i₀, hi₀_gt1⟩
      _ = b' := by rw [hB₀.sum_card_eq, hV₀_card]
    have ha'_ne_r : a' ≠ r := by rcases ht'_odd with ⟨m, hm⟩; dsimp only [r] at *; omega
    have hR₀_lt : R₀.cliqueDensity s < K.cliqueDensity s := by
      have hgen := odd_cliqueDensity_le_completeBalanced_of_hasBlockPartition
        R₀ hB₀ hV₀_card ht'_odd hab' ha'_ge_s
      exact lt_of_le_of_ne hgen.1 fun heq ↦ ha'_ne_r ((hgen.2 (by omega)).mp heq).1
    have hR_lt_R' : R.cliqueDensity s < R'.cliqueDensity s := by
      rw [← WeightedGraph.cliqueDensity_reindex e R s]
      change Re.cliqueDensity s < R'.cliqueDensity s; rw [hRe_join, hR'_join]
      refine Finset.sum_lt_sum ?_ ⟨s, Finset.mem_range.mpr (Nat.lt_succ_self s), ?_⟩
      · intro m hm; rw [hsub_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hodd_m m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
            (pow_nonneg hq_pos.le m)) (Nat.cast_nonneg _)) (subDensity_nonneg Re (s - m))
      · rw [hsub_eq, Nat.sub_self, subDensity_zero, mul_one, mul_one, Nat.choose_self,
          Nat.cast_one, one_mul, one_mul]; exact mul_lt_mul_of_pos_left hR₀_lt (pow_pos hq_pos s)
    linarith [cliqueDensity_le_weightedTuranDensity (s := s) R' hR'_free]
  refine ⟨k, ?_, hrest_one⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin a, i₀ ≠ k := if hk0 : k.1 = 0
    then ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hk0] at h⟩
    else ⟨⟨0, by omega⟩, fun h ↦ hk0 (congrArg Fin.val h).symm⟩
  have := hA3 k i₀; have := hrest_one i₀ hi₀; have := (hB.1 k).card_pos
  rcases hk_even with ⟨m, hm⟩; omega

/-- Corollary of `even_extremal_part_sizes`: for even $t > s^2(s-1)/2 + s$, any extremal
$(b,a)$-partitioned weighted graph with $a + b = t - 1$ satisfies $b = t / 2$ and
$a = t - 1 - t / 2$. -/
theorem even_extremal_part_card_eq {V : Type*} [Fintype V]
    {s t a b : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t) (ht : Even t)
    (hlarge : s ^ 2 * (s - 1) + 2 * s < 2 * t) (R : WeightedGraph V)
    (hpart : R.AdmitsWeightedPartition s b a) (hab : a + b = t - 1)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) : b = t / 2 ∧ a = t - 1 - t / 2 := by
  rcases hpart with ⟨hb, _, _, _, _, B, hB, hA3, _, hA5⟩
  obtain ⟨k, hk2, hrest⟩ :=
    even_extremal_part_sizes hs hst ht hlarge R B hB hA3 hA5 hb hab hext
  have hsum : b = a + 1 := by
    rw [← hb, ← hB.sum_card_eq, ← Finset.add_sum_erase Finset.univ (fun i ↦ (B i).card)
        (Finset.mem_univ k),
      Finset.sum_congr rfl (fun i hi ↦ hrest i (Finset.ne_of_mem_erase hi)), hk2,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]; have := Fin.pos k; omega
  rcases ht with ⟨m, rfl⟩; omega

end EvenCase

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: `fallingDensity 3 3 = 2 / 9`. -/
theorem witness_fallingDensity_three_three : fallingDensity 3 3 = 2 / 9 := by
  rw [fallingDensity_def, show Finset.Ico 1 3 = {1, 2} by decide, Finset.prod_pair (by decide)]
  norm_num

/-- Concrete strict-concavity witness: $(f_3(3) + f_3(5)) / 2 < f_3(4)$. -/
theorem witness_fallingDensity_three_strict_midpoint :
    (fallingDensity 3 3 + fallingDensity 3 5) / 2 < fallingDensity 3 4 := by
  have hlt := (strictConcaveOn_fallingDensity (s := 3) (by omega)).2
    (Set.mem_Ici.mpr (by norm_num [Nat.choose] : ((Nat.choose 3 2 : ℕ) : ℝ) ≤ 3))
    (Set.mem_Ici.mpr (by norm_num [Nat.choose] : ((Nat.choose 3 2 : ℕ) : ℝ) ≤ 5)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hlt; linarith

/-- Concrete witness: `fallingDensity 2 2 = 1 / 2`. -/
theorem witness_fallingDensity_two_two : fallingDensity 2 2 = 1 / 2 := by
  rw [fallingDensity_two]; norm_num

end Witnesses

end RamseyTuran

end Papers.arxiv_2403_12919
