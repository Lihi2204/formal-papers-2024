module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Xie, Zhiyuan Li, "Implicit Bias of
   AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454 (v1),
   https://arxiv.org/abs/2404.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Amortized Update Size Bound for Adam

This module formalizes the scalar amortized update size bound for Adam-type updates and the
$\epsilon$-stabilized second-moment recurrence inequality from Xie and Li
("Implicit Bias of AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454v1).

## Main declarations

- `Papers.arxiv_2404_04454.adamRatio`: the scalar update ratio `m / √v`.
- `Papers.arxiv_2404_04454.IsAdamScalarSeq`: the scalar Adam recurrence predicate relating
  gradient sequence `g`, momentum sequence `m`, and second-moment majorant `v`.
- `Papers.arxiv_2404_04454.abs_adamRatio_le_one_of_eq`: pointwise bound `|m t / √(v t)| ≤ 1`
  when `β₁ = β₂`.
- `Papers.arxiv_2404_04454.abs_sum_mul_adamRatio_div_le`: amortized update bound for weighted
  averages of `adamRatio (m t) (v t)` when `0 ≤ β₁ ≤ β₂ < 1`.
- `Papers.arxiv_2404_04454.eps_stabilized_v_bound`: second-moment recurrence inequality for the
  $\epsilon$-stabilized denominator `√v + ε`.

## Source correspondence

- `adamRatio`, `IsAdamScalarSeq`, `abs_adamRatio_le_one_of_eq`, `abs_sum_mul_adamRatio_div_le`:
  `sections/adamw.tex` (`lem:amortized_update_bound`, `eq:amortized_bound`) and
  `sections/ANSDW.tex` (`sec:proof_amortized_update_bound`).
- `eps_stabilized_v_bound`: `sections/adamw.tex`, lines 28–33.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_04454

@[expose] public section

/-- The scalar Adam update ratio `m / √v`. When `v = 0`, Lean's division convention gives `0`,
matching the convention `0 / √0 = 0` when `m = 0`. -/
noncomputable def adamRatio (m v : ℝ) : ℝ := m / Real.sqrt v

/-- Unfolding lemma for `adamRatio`. -/
theorem adamRatio_def (m v : ℝ) : adamRatio m v = m / Real.sqrt v := rfl

/-- When the second-moment term `v` vanishes, `adamRatio m 0` is `0`. -/
@[simp]
theorem adamRatio_zero_right (m : ℝ) : adamRatio m 0 = 0 := by
  simp [adamRatio]

/-- When the momentum term `m` vanishes, `adamRatio 0 v` is `0`. -/
@[simp]
theorem adamRatio_zero_left (v : ℝ) : adamRatio 0 v = 0 := by
  simp [adamRatio]

/-- Predicate expressing that scalar sequences `v`, `g`, `m` satisfy the Adam momentum recurrence
and second-moment lower-bound recurrence with parameters `β₁`, `β₂`. -/
def IsAdamScalarSeq (β₁ β₂ : ℝ) (v g m : ℕ → ℝ) : Prop :=
  0 ≤ v 0 ∧
    (∀ t : ℕ, 1 ≤ t → v t - β₂ * v (t - 1) ≥ (1 - β₂) * g t ^ 2) ∧
    |m 0| ≤ Real.sqrt (v 0) ∧
    ∀ t : ℕ, 1 ≤ t → m t = β₁ * m (t - 1) + (1 - β₁) * g t

/-- Definitional unfolding of `IsAdamScalarSeq`. -/
theorem isAdamScalarSeq_def (β₁ β₂ : ℝ) (v g m : ℕ → ℝ) :
    IsAdamScalarSeq β₁ β₂ v g m =
      (0 ≤ v 0 ∧
        (∀ t : ℕ, 1 ≤ t → v t - β₂ * v (t - 1) ≥ (1 - β₂) * g t ^ 2) ∧
        |m 0| ≤ Real.sqrt (v 0) ∧
        ∀ t : ℕ, 1 ≤ t → m t = β₁ * m (t - 1) + (1 - β₁) * g t) := rfl

/-- Equivalence characterization of `IsAdamScalarSeq`. -/
@[simp, grind =]
theorem isAdamScalarSeq_iff (β₁ β₂ : ℝ) (v g m : ℕ → ℝ) :
    IsAdamScalarSeq β₁ β₂ v g m ↔
      0 ≤ v 0 ∧
        (∀ t : ℕ, 1 ≤ t → v t - β₂ * v (t - 1) ≥ (1 - β₂) * g t ^ 2) ∧
        |m 0| ≤ Real.sqrt (v 0) ∧
        ∀ t : ℕ, 1 ≤ t → m t = β₁ * m (t - 1) + (1 - β₁) * g t := Iff.rfl

/-- Unrolling the momentum recurrence expresses `m t` as `β₁ ^ t * m 0` plus a discounted sum of
gradients `g (t - i)`. -/
theorem m_eq_pow_add_sum {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (h : IsAdamScalarSeq β₁ β₂ v g m) (t : ℕ) :
    m t = β₁ ^ t * m 0 + (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hm := h.2.2.2 (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hm
    rw [hm, ih, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
    have hshift :
        ∑ x ∈ Finset.range t, β₁ ^ (x + 1) * g (t + 1 - (x + 1)) =
          β₁ * ∑ x ∈ Finset.range t, β₁ ^ x * g (t - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub : t + 1 - (x + 1) = t - x := by omega
      rw [hsub, pow_succ', mul_assoc]
    rw [hshift]
    ring

/-- When `0 ≤ β₂ ≤ 1`, the second-moment sequence `v t` is nonnegative for all `t`. -/
theorem v_nonneg {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) (h : IsAdamScalarSeq β₁ β₂ v g m) (t : ℕ) :
    0 ≤ v t := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    have hv := h.2.1 (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hv
    nlinarith [sq_nonneg (g (t + 1))]

/-- When `0 < β₂ ≤ 1` and `0 < v 1`, the second-moment sequence `v t` remains strictly positive for
all `t ≥ 1`. -/
theorem v_pos_of_pos {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ ≤ 1) (hv₁ : 0 < v 1)
    (h : IsAdamScalarSeq β₁ β₂ v g m) (t : ℕ) (ht : 1 ≤ t) :
    0 < v t := by
  induction t, ht using Nat.le_induction with
  | base => exact hv₁
  | succ t ht ih =>
    have hv := h.2.1 (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hv
    nlinarith [sq_nonneg (g (t + 1))]

/-- When `0 ≤ β₂`, unrolling the second-moment recurrence yields a geometric lower bound on `v t`
in terms of `v 0` and squared gradients `g (t - i) ^ 2`. -/
theorem v_ge_pow_add_sum {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₂ : 0 ≤ β₂) (h : IsAdamScalarSeq β₁ β₂ v g m) (t : ℕ) :
    v t ≥ β₂ ^ t * v 0 + (1 - β₂) * ∑ i ∈ Finset.range t, β₂ ^ i * g (t - i) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hv := h.2.1 (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hv
    have hmul := mul_le_mul_of_nonneg_left ih hβ₂
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
    have hshift :
        ∑ x ∈ Finset.range t, β₂ ^ (x + 1) * g (t + 1 - (x + 1)) ^ 2 =
          β₂ * ∑ x ∈ Finset.range t, β₂ ^ x * g (t - x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub : t + 1 - (x + 1) = t - x := by omega
      rw [hsub, pow_succ', mul_assoc]
    rw [hshift]
    linarith [show β₂ ^ (t + 1) * v 0 = β₂ * (β₂ ^ t * v 0) by ring]

private theorem m_sq_le {β₁ m₀ : ℝ} {g : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (t : ℕ) :
    (β₁ ^ t * m₀ + (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i)) ^ 2 ≤
      β₁ ^ t * m₀ ^ 2 + (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) ^ 2 := by
  have h1β : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁₁.le
  let a : ℕ → ℝ := fun k ↦
    if k < t then Real.sqrt ((1 - β₁) * β₁ ^ k) * g (t - k) else Real.sqrt (β₁ ^ t) * m₀
  let b : ℕ → ℝ := fun k ↦
    if k < t then Real.sqrt ((1 - β₁) * β₁ ^ k) else Real.sqrt (β₁ ^ t)
  have hab :
      ∑ k ∈ Finset.range (t + 1), a k * b k =
        β₁ ^ t * m₀ + (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) := by
    rw [Finset.sum_range_succ]
    have hlt :
        ∑ k ∈ Finset.range t, a k * b k =
          (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      simp only [a, b, hkt, ↓reduceIte]
      have hnn : 0 ≤ (1 - β₁) * β₁ ^ k := mul_nonneg h1β (pow_nonneg hβ₁₀ k)
      calc
        Real.sqrt ((1 - β₁) * β₁ ^ k) * g (t - k) * Real.sqrt ((1 - β₁) * β₁ ^ k)
            = (Real.sqrt ((1 - β₁) * β₁ ^ k) * Real.sqrt ((1 - β₁) * β₁ ^ k)) * g (t - k) := by
          ring
        _ = (1 - β₁) * (β₁ ^ k * g (t - k)) := by
          rw [Real.mul_self_sqrt hnn, mul_assoc]
    have hlast : a t * b t = β₁ ^ t * m₀ := by
      simp only [a, b, lt_self_iff_false, ↓reduceIte]
      calc
        Real.sqrt (β₁ ^ t) * m₀ * Real.sqrt (β₁ ^ t)
            = (Real.sqrt (β₁ ^ t) * Real.sqrt (β₁ ^ t)) * m₀ := by ring
        _ = β₁ ^ t * m₀ := by rw [Real.mul_self_sqrt (pow_nonneg hβ₁₀ t)]
    rw [hlt, hlast, add_comm]
  have ha2 :
      ∑ k ∈ Finset.range (t + 1), a k ^ 2 =
        β₁ ^ t * m₀ ^ 2 + (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) ^ 2 := by
    rw [Finset.sum_range_succ]
    have hlt :
        ∑ k ∈ Finset.range t, a k ^ 2 =
          (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      simp only [a, hkt, ↓reduceIte, mul_pow]
      have hnn : 0 ≤ (1 - β₁) * β₁ ^ k := mul_nonneg h1β (pow_nonneg hβ₁₀ k)
      rw [Real.sq_sqrt hnn, mul_assoc]
    have hlast : a t ^ 2 = β₁ ^ t * m₀ ^ 2 := by
      simp only [a, lt_self_iff_false, ↓reduceIte, mul_pow, Real.sq_sqrt (pow_nonneg hβ₁₀ t)]
    rw [hlt, hlast, add_comm]
  have hb2 : ∑ k ∈ Finset.range (t + 1), b k ^ 2 = 1 := by
    rw [Finset.sum_range_succ]
    have hlt : ∑ k ∈ Finset.range t, b k ^ 2 = (1 - β₁) * ∑ i ∈ Finset.range t, β₁ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      simp only [b, hkt, ↓reduceIte]
      exact Real.sq_sqrt (mul_nonneg h1β (pow_nonneg hβ₁₀ k))
    have hlast : b t ^ 2 = β₁ ^ t := by
      simp only [b, lt_self_iff_false, ↓reduceIte]
      exact Real.sq_sqrt (pow_nonneg hβ₁₀ t)
    rw [hlt, hlast]
    have hgeom := geom_sum_mul_neg β₁ t
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1)) a b
  rw [hab, ha2, hb2, mul_one] at hcs
  exact hcs

/-- When `β₁ = β₂ ∈ [0, 1)`, the scalar Adam update ratio satisfies `|m t / √(v t)| ≤ 1` for
every step `t ≥ 1` (including the degenerate case `v t = 0`, where `m t = 0`). -/
theorem abs_adamRatio_le_one_of_eq {β : ℝ} {v g m : ℕ → ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (h : IsAdamScalarSeq β β v g m) :
    ∀ t : ℕ, 1 ≤ t → |adamRatio (m t) (v t)| ≤ 1 := by
  intro t _
  have hm0_sq : m 0 ^ 2 ≤ v 0 := by
    have h1 : |m 0| ^ 2 ≤ Real.sqrt (v 0) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h.2.2.1 2
    rwa [sq_abs, Real.sq_sqrt h.1] at h1
  have hm_sq : m t ^ 2 ≤ v t := by
    rw [m_eq_pow_add_sum h t]
    calc
      (β ^ t * m 0 + (1 - β) * ∑ i ∈ Finset.range t, β ^ i * g (t - i)) ^ 2
          ≤ β ^ t * m 0 ^ 2 + (1 - β) * ∑ i ∈ Finset.range t, β ^ i * g (t - i) ^ 2 :=
        m_sq_le hβ₀ hβ₁ t
      _ ≤ β ^ t * v 0 + (1 - β) * ∑ i ∈ Finset.range t, β ^ i * g (t - i) ^ 2 := by
        gcongr
      _ ≤ v t := v_ge_pow_add_sum hβ₀ h t
  have hv_nn : 0 ≤ v t := v_nonneg hβ₀ hβ₁.le h t
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hm0 : m t = 0 := by
      have : m t ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    simp [adamRatio, hm0]
  · have hsqrt_pos : 0 < Real.sqrt (v t) := Real.sqrt_pos.mpr hv_pos
    rw [adamRatio, abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
    rw [← abs_of_nonneg hsqrt_pos.le, ← sq_le_sq, Real.sq_sqrt hv_nn]
    exact hm_sq

private theorem sum_range_v_diff (β₁ β₂ : ℝ) (v : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.range t, β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1)) =
      v t - β₁ ^ (t - 1) * β₂ * v 0 +
        ∑ j ∈ Finset.range (t - 1), (β₁ ^ (j + 1) - β₂ * β₁ ^ j) * v (t - 1 - j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hexpand :
      ∑ i ∈ Finset.range (n + 1), β₁ ^ i * (v (n + 1 - i) - β₂ * v (n + 1 - i - 1)) =
        (∑ i ∈ Finset.range (n + 1), β₁ ^ i * v (n + 1 - i)) -
          β₂ * ∑ i ∈ Finset.range (n + 1), β₁ ^ i * v (n - i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n + 1 - i - 1 = n - i := by omega
    rw [hsub]
    ring
  have hfirst :
      ∑ i ∈ Finset.range (n + 1), β₁ ^ i * v (n + 1 - i) =
        (∑ j ∈ Finset.range n, β₁ ^ (j + 1) * v (n - j)) + v (n + 1) := by
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
    refine congrArg (· + v (n + 1)) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub]
  have hsecond :
      ∑ i ∈ Finset.range (n + 1), β₁ ^ i * v (n - i) =
        (∑ j ∈ Finset.range n, β₁ ^ j * v (n - j)) + β₁ ^ n * v 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self]
  rw [hexpand, hfirst, hsecond]
  have hcomb :
      ∑ j ∈ Finset.range n, β₁ ^ (j + 1) * v (n - j) -
          β₂ * ∑ j ∈ Finset.range n, β₁ ^ j * v (n - j) =
        ∑ j ∈ Finset.range n, (β₁ ^ (j + 1) - β₂ * β₁ ^ j) * v (n - j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private theorem adamRatio_sq_le_log_sum {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ < β₂) (hβ₂₁ : β₂ < 1)
    (hv_pos : ∀ s : ℕ, 1 ≤ s → 0 < v s) (h : IsAdamScalarSeq β₁ β₂ v g m)
    {t : ℕ} (ht : 1 ≤ t) :
    adamRatio (m t) (v t) ^ 2 ≤
      1 + (β₂ - β₁) / (1 - β₂) *
        (β₁ ^ (t - 1) +
          (1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) := by
  have hβ₁₁ : β₁ < 1 := lt_trans hβ₁₂ hβ₂₁
  have h1β₁ : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁₁.le
  have h1β₂_pos : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hvt_pos : 0 < v t := hv_pos t ht
  have hm0_sq : m 0 ^ 2 ≤ v 0 := by
    have h1 : |m 0| ^ 2 ≤ Real.sqrt (v 0) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h.2.2.1 2
    rwa [sq_abs, Real.sq_sqrt h.1] at h1
  have hstep1 :
      m t ^ 2 ≤
        β₁ ^ t * v 0 +
          (1 - β₁) / (1 - β₂) *
            ∑ i ∈ Finset.range t, β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1)) := by
    rw [m_eq_pow_add_sum h t]
    have hcs := m_sq_le hβ₁₀ hβ₁₁ (g := g) (m₀ := m 0) t
    have hg_bound :
        ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) ^ 2 ≤
          (1 / (1 - β₂)) *
            ∑ i ∈ Finset.range t, β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < t := Finset.mem_range.mp hi
      have hrec := h.2.1 (t - i) (by omega)
      have hgi : g (t - i) ^ 2 ≤ (v (t - i) - β₂ * v (t - i - 1)) / (1 - β₂) :=
        (le_div_iff₀' h1β₂_pos).mpr hrec
      calc
        β₁ ^ i * g (t - i) ^ 2
            ≤ β₁ ^ i * ((v (t - i) - β₂ * v (t - i - 1)) / (1 - β₂)) :=
          mul_le_mul_of_nonneg_left hgi (pow_nonneg hβ₁₀ i)
        _ = 1 / (1 - β₂) * (β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1))) := by ring
    have hv0_term : β₁ ^ t * m 0 ^ 2 ≤ β₁ ^ t * v 0 :=
      mul_le_mul_of_nonneg_left hm0_sq (pow_nonneg hβ₁₀ t)
    have hscaled := mul_le_mul_of_nonneg_left hg_bound h1β₁
    have hmul_eq :
        (1 - β₁) * (1 / (1 - β₂) *
          ∑ i ∈ Finset.range t, β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1))) =
        (1 - β₁) / (1 - β₂) *
          ∑ i ∈ Finset.range t, β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1)) := by ring
    linarith
  have hstep2 :
      adamRatio (m t) (v t) ^ 2 ≤
        1 + (β₂ - β₁) / (1 - β₂) *
          (1 - β₁ ^ (t - 1) * (v 0 / v t) -
            (1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (v (t - 1 - j) / v t)) := by
    have hsq : adamRatio (m t) (v t) ^ 2 = m t ^ 2 / v t := by
      rw [adamRatio, div_pow, Real.sq_sqrt hvt_pos.le]
    rw [hsq]
    have hdiv : m t ^ 2 / v t ≤
        (β₁ ^ t * v 0 +
          (1 - β₁) / (1 - β₂) *
            ∑ i ∈ Finset.range t, β₁ ^ i * (v (t - i) - β₂ * v (t - i - 1))) / v t :=
      div_le_div_of_nonneg_right hstep1 hvt_pos.le
    refine hdiv.trans_eq ?_
    rw [sum_range_v_diff β₁ β₂ v ht]
    have hβt : β₁ ^ t = β₁ ^ (t - 1) * β₁ := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp [pow_succ]
    have hsum_eq :
        ∑ j ∈ Finset.range (t - 1), (β₁ ^ (j + 1) - β₂ * β₁ ^ j) * v (t - 1 - j) =
          (β₁ - β₂) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * v (t - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    have hsum_div :
        (∑ j ∈ Finset.range (t - 1), β₁ ^ j * (v (t - 1 - j) / v t)) =
          (∑ j ∈ Finset.range (t - 1), β₁ ^ j * v (t - 1 - j)) / v t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, hsum_div, hβt]
    have hne1 : 1 - β₂ ≠ 0 := h1β₂_pos.ne'
    have hne2 : v t ≠ 0 := hvt_pos.ne'
    field_simp
    ring
  have hgeom : β₁ ^ (t - 1) + (1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j = 1 := by
    linarith [geom_sum_mul_neg β₁ (t - 1)]
  have hdecomp :
      1 - β₁ ^ (t - 1) * (v 0 / v t) -
          (1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (v (t - 1 - j) / v t) =
        β₁ ^ (t - 1) * (1 - v 0 / v t) +
          (1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (1 - v (t - 1 - j) / v t) := by
    have hsplit :
        ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (1 - v (t - 1 - j) / v t) =
          (∑ j ∈ Finset.range (t - 1), β₁ ^ j) -
            ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (v (t - 1 - j) / v t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    linarith
  have hv0_part : β₁ ^ (t - 1) * (1 - v 0 / v t) ≤ β₁ ^ (t - 1) := by
    have hfrac : 0 ≤ v 0 / v t := div_nonneg h.1 hvt_pos.le
    nlinarith [pow_nonneg hβ₁₀ (t - 1)]
  have hlog_part :
      ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (1 - v (t - 1 - j) / v t) ≤
        ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < t - 1 := Finset.mem_range.mp hj
    have hvj_pos : 0 < v (t - 1 - j) := hv_pos (t - 1 - j) (by omega)
    have hratio_pos : 0 < v t / v (t - 1 - j) := div_pos hvt_pos hvj_pos
    have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
    rw [inv_div] at hlog
    exact mul_le_mul_of_nonneg_left hlog (pow_nonneg hβ₁₀ j)
  have hcoeff : 0 ≤ (β₂ - β₁) / (1 - β₂) := div_nonneg (sub_nonneg.mpr hβ₁₂.le) h1β₂_pos.le
  calc
    adamRatio (m t) (v t) ^ 2
        ≤ 1 + (β₂ - β₁) / (1 - β₂) *
            (β₁ ^ (t - 1) * (1 - v 0 / v t) +
              (1 - β₁) *
                ∑ j ∈ Finset.range (t - 1), β₁ ^ j * (1 - v (t - 1 - j) / v t)) := by
          rwa [← hdecomp]
    _ ≤ 1 + (β₂ - β₁) / (1 - β₂) *
          (β₁ ^ (t - 1) +
            (1 - β₁) *
              ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) := by
      gcongr

private theorem sum_Icc_sum_range_swap (η : ℕ → ℝ) (β₁ : ℝ) (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T,
      ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j * f (t - 1 - j) =
    ∑ s ∈ Finset.Icc 1 T,
      (∑ i ∈ Finset.Icc 1 (T - s), η (s + i) * β₁ ^ (i - 1)) * f s := by
  have h1 :
      ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j * f (t - 1 - j) =
        ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 T,
          if s < t then η t * β₁ ^ (t - s - 1) * f s else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hflt : (Finset.Icc 1 T).filter (fun s ↦ s < t) = Finset.Icc 1 (t - 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      omega
    rw [← Finset.sum_filter, hflt]
    refine Finset.sum_bij (fun j _ ↦ t - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_range] at ha₁ ha₂
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      refine ⟨t - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hexp : t - (t - 1 - j) - 1 = j := by omega
      rw [hexp]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun i _ ↦ s + i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hs hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro a₁ _ a₂ _ heq
    omega
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_Icc] at hs
    refine ⟨t - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hexp : s + i - s - 1 = i - 1 := by omega
    rw [hexp]

private theorem sum_weighted_log_eq {β₁ : ℝ} (hβ₁ : β₁ < 1) {v η : ℕ → ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hv_pos : ∀ s : ℕ, 1 ≤ s → 0 < v s) :
    ∑ t ∈ Finset.Icc 1 T,
      η t * ((1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) =
    (1 - β₁) * ∑ t ∈ Finset.Icc 2 T,
      (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
        ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
      Real.log (v t / v 1) := by
  have h1β₁_ne : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ₁).ne'
  let α : ℕ → ℝ := fun t ↦
    η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
      ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)
  have hsplit :
      ∑ t ∈ Finset.Icc 1 T,
        η t * ((1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) =
      (1 - β₁) *
        ((∑ t ∈ Finset.Icc 1 T, η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) * Real.log (v t)) -
          ∑ t ∈ Finset.Icc 1 T,
            ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j * Real.log (v (t - 1 - j))) := by
    have hinner :
        ∑ t ∈ Finset.Icc 1 T,
          η t * ((1 - β₁) * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) =
        (1 - β₁) *
          ∑ t ∈ Finset.Icc 1 T,
            ((η t * ∑ j ∈ Finset.range (t - 1), β₁ ^ j) * Real.log (v t) -
              ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j * Real.log (v (t - 1 - j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hvt : 0 < v t := hv_pos t ht1
      have hsub :
          ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j)) =
            (∑ j ∈ Finset.range (t - 1), β₁ ^ j) * Real.log (v t) -
              ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v (t - 1 - j)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < t - 1 := Finset.mem_range.mp hj
        have hvj : 0 < v (t - 1 - j) := hv_pos (t - 1 - j) (by omega)
        rw [Real.log_div hvt.ne' hvj.ne']
        ring
      have hp2 :
          η t * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v (t - 1 - j)) =
            ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j * Real.log (v (t - 1 - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      calc
        η t *
            ((1 - β₁) *
              ((∑ j ∈ Finset.range (t - 1), β₁ ^ j) * Real.log (v t) -
                ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v (t - 1 - j))))
            = (1 - β₁) *
                ((η t * ∑ j ∈ Finset.range (t - 1), β₁ ^ j) * Real.log (v t) -
                  η t * ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v (t - 1 - j))) := by
              ring
        _ = (1 - β₁) *
              ((η t * ∑ j ∈ Finset.range (t - 1), β₁ ^ j) * Real.log (v t) -
                ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j * Real.log (v (t - 1 - j))) := by
              rw [hp2]
    rw [hinner, Finset.sum_sub_distrib]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hgeom : ∑ j ∈ Finset.range (t - 1), β₁ ^ j = (1 - β₁ ^ (t - 1)) / (1 - β₁) :=
      eq_div_of_mul_eq h1β₁_ne (geom_sum_mul_neg β₁ (t - 1))
    rw [hgeom]
  rw [hsplit, sum_Icc_sum_range_swap η β₁ T (fun s ↦ Real.log (v s))]
  have hcomb :
      (∑ t ∈ Finset.Icc 1 T, η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) * Real.log (v t)) -
        ∑ s ∈ Finset.Icc 1 T, (∑ i ∈ Finset.Icc 1 (T - s), η (s + i) * β₁ ^ (i - 1)) *
          Real.log (v s) =
        ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by dsimp [α]; ring
  have hα_sum : ∑ t ∈ Finset.Icc 1 T, α t = 0 := by
    have hswap1 := sum_Icc_sum_range_swap η β₁ T (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hswap1
    have hfirst :
        ∑ t ∈ Finset.Icc 1 T, η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) =
          ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range (t - 1), η t * β₁ ^ j := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hgeom : ∑ j ∈ Finset.range (t - 1), β₁ ^ j = (1 - β₁ ^ (t - 1)) / (1 - β₁) :=
        eq_div_of_mul_eq h1β₁_ne (geom_sum_mul_neg β₁ (t - 1))
      rw [← Finset.mul_sum, hgeom]
    dsimp [α]
    rw [Finset.sum_sub_distrib, hfirst, hswap1, sub_self]
  have hshift_log :
      ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t) =
        ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t / v 1) := by
    have hv1 : 0 < v 1 := hv_pos 1 (le_refl 1)
    calc
      ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t)
          = ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t) -
              (∑ t ∈ Finset.Icc 1 T, α t) * Real.log (v 1) := by
            rw [hα_sum, zero_mul, sub_zero]
      _ = ∑ t ∈ Finset.Icc 1 T, α t * (Real.log (v t) - Real.log (v 1)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t / v 1) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hvt : 0 < v t := hv_pos t (Finset.mem_Icc.mp ht).1
            rw [Real.log_div hvt.ne' hv1.ne']
  have hdrop1 :
      ∑ t ∈ Finset.Icc 1 T, α t * Real.log (v t / v 1) =
        ∑ t ∈ Finset.Icc 2 T, α t * Real.log (v t / v 1) := by
    have hIcc : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_not : 1 ∉ Finset.Icc 2 T := by simp
    have hv1 : 0 < v 1 := hv_pos 1 (le_refl 1)
    rw [hIcc, Finset.sum_insert h1_not, div_self hv1.ne', Real.log_one, mul_zero, zero_add]
  rw [hcomb, hshift_log, hdrop1]

/-- Amortized update size bound for scalar Adam-type updates (`0 ≤ β₁ ≤ β₂ < 1`). -/
theorem abs_sum_mul_adamRatio_div_le {β₁ β₂ : ℝ} {v g m η : ℕ → ℝ} {T : ℕ}
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hv₁ : 0 < v 1)
    (h : IsAdamScalarSeq β₁ β₂ v g m)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    (hη_pos : 0 < ∑ t ∈ Finset.Icc 1 T, η t) :
    |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| / (∑ t ∈ Finset.Icc 1 T, η t) ≤
      Real.sqrt (1 + (β₂ - β₁) / (1 - β₂) *
        ((∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) / (∑ t ∈ Finset.Icc 1 T, η t)) +
        ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * (∑ t ∈ Finset.Icc 1 T, η t)) *
        ∑ t ∈ Finset.Icc 2 T,
          (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
            ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
          Real.log (v t / v 1)) := by
  set S : ℝ := ∑ t ∈ Finset.Icc 1 T, η t
  rcases eq_or_lt_of_le hβ₁₂ with rfl | hlt
  · have hpt := abs_adamRatio_le_one_of_eq hβ₁ hβ₂ h
    have htri : |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| ≤ S := by
      calc
        |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)|
            ≤ ∑ t ∈ Finset.Icc 1 T, |η t * adamRatio (m t) (v t)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ Finset.Icc 1 T, η t * |adamRatio (m t) (v t)| := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [abs_mul, abs_of_nonneg (hη t ht)]
        _ ≤ ∑ t ∈ Finset.Icc 1 T, η t := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          exact mul_le_of_le_one_right (hη t ht) (hpt t ht1)
    have hdiv1 : |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| / S ≤ 1 :=
      (div_le_one hη_pos).mpr htri
    simpa [sub_self] using hdiv1
  · have hT : 1 ≤ T := by
      by_contra hT0
      have hT_eq : T = 0 := by omega
      subst hT_eq
      simp [S] at hη_pos
    have hβ₂₀ : 0 < β₂ := lt_of_le_of_lt hβ₁ hlt
    have hv_pos : ∀ s : ℕ, 1 ≤ s → 0 < v s := v_pos_of_pos hβ₂₀ hβ₂.le hv₁ h
    have hβ₁₁ : β₁ < 1 := lt_trans hlt hβ₂
    have hcs :
        (∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)) ^ 2 ≤
          (∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) ^ 2) * S := by
      let a : ℕ → ℝ := fun t ↦ Real.sqrt (η t) * adamRatio (m t) (v t)
      let b : ℕ → ℝ := fun t ↦ Real.sqrt (η t)
      have hab :
          ∑ t ∈ Finset.Icc 1 T, a t * b t =
            ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        calc
          a t * b t = (Real.sqrt (η t) * Real.sqrt (η t)) * adamRatio (m t) (v t) := by
            dsimp [a, b]; ring
          _ = η t * adamRatio (m t) (v t) := by rw [Real.mul_self_sqrt (hη t ht)]
      have ha2 :
          ∑ t ∈ Finset.Icc 1 T, a t ^ 2 =
            ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) ^ 2 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        dsimp [a]
        rw [mul_pow, Real.sq_sqrt (hη t ht)]
      have hb2 : ∑ t ∈ Finset.Icc 1 T, b t ^ 2 = S := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        exact Real.sq_sqrt (hη t ht)
      have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) a b
      rwa [hab, ha2, hb2] at hraw
    have hsum_bound :
        ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) ^ 2 ≤
          S + (β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) +
            ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
              ∑ t ∈ Finset.Icc 2 T,
                (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
                  ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
                Real.log (v t / v 1) := by
      have hterm :
          ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) ^ 2 ≤
            ∑ t ∈ Finset.Icc 1 T, η t *
              (1 + (β₂ - β₁) / (1 - β₂) *
                (β₁ ^ (t - 1) +
                  (1 - β₁) *
                    ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j)))) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        exact mul_le_mul_of_nonneg_left (adamRatio_sq_le_log_sum hβ₁ hlt hβ₂ hv_pos h ht1) (hη t ht)
      refine hterm.trans_eq ?_
      have hexpand :
          ∑ t ∈ Finset.Icc 1 T, η t *
              (1 + (β₂ - β₁) / (1 - β₂) *
                (β₁ ^ (t - 1) +
                  (1 - β₁) *
                    ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j)))) =
            S + (β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) +
              (β₂ - β₁) / (1 - β₂) *
                ∑ t ∈ Finset.Icc 1 T,
                  η t * ((1 - β₁) *
                    ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ t ∈ Finset.Icc 1 T, η t * 1 = S := by
          refine Finset.sum_congr rfl fun t _ ↦ mul_one _
        have h2 :
            ∑ t ∈ Finset.Icc 1 T, η t * ((β₂ - β₁) / (1 - β₂) * β₁ ^ (t - 1)) =
              (β₂ - β₁) / (1 - β₂) * ∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        have h3 :
            ∑ t ∈ Finset.Icc 1 T,
                η t * ((β₂ - β₁) / (1 - β₂) *
                  ((1 - β₁) *
                    ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j)))) =
              (β₂ - β₁) / (1 - β₂) *
                ∑ t ∈ Finset.Icc 1 T,
                  η t * ((1 - β₁) *
                    ∑ j ∈ Finset.range (t - 1), β₁ ^ j * Real.log (v t / v (t - 1 - j))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        rw [h1, h2, h3, ← add_assoc]
      rw [hexpand, sum_weighted_log_eq hβ₁₁ hT hv_pos]
      ring
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_div :
        (|∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| / S) ^ 2 ≤
          (S + (β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) +
            ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
              ∑ t ∈ Finset.Icc 2 T,
                (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
                  ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
                Real.log (v t / v 1)) / S := by
      have hS2 : 0 < S ^ 2 := sq_pos_of_pos hη_pos
      have hnum :
          (∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)) ^ 2 ≤
            (S + (β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) +
              ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
                ∑ t ∈ Finset.Icc 2 T,
                  (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
                    ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
                  Real.log (v t / v 1)) * S :=
        hcs.trans (mul_le_mul_of_nonneg_right hsum_bound hη_pos.le)
      calc
        (|∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| / S) ^ 2
            = (∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)) ^ 2 / S ^ 2 := by
          rw [div_pow, sq_abs]
        _ ≤ _ := by
          have := div_le_div_of_nonneg_right hnum hS2.le
          refine this.trans_eq ?_
          have hSne : S ≠ 0 := hη_pos.ne'
          field_simp
    refine hsq_div.trans_eq ?_
    have hSne : S ≠ 0 := hη_pos.ne'
    have h1β₂_ne : 1 - β₂ ≠ 0 := (sub_pos.mpr hβ₂).ne'
    field_simp

/-- The $\epsilon$-stabilized second-moment denominator `(√v + ε) ^ 2` satisfies the same
recurrence lower bound `(1 - β₂) * g ^ 2` whenever `vCurr = β₂ * vPrev + (1 - β₂) * g ^ 2`. -/
theorem eps_stabilized_v_bound {β₂ vPrev g eps vCurr : ℝ}
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) (hv : 0 ≤ vPrev) (heps : 0 ≤ eps)
    (hvCurr : vCurr = β₂ * vPrev + (1 - β₂) * g ^ 2) :
    (1 - β₂) * g ^ 2 ≤ (Real.sqrt vCurr + eps) ^ 2 - β₂ * (Real.sqrt vPrev + eps) ^ 2 := by
  have hvCurr_nn : 0 ≤ vCurr := by
    rw [hvCurr]
    nlinarith [sq_nonneg g]
  have hsqrt_cmp : β₂ * Real.sqrt vPrev ≤ Real.sqrt vCurr := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hv, hvCurr]
    have hβ2 : β₂ ^ 2 ≤ β₂ := by nlinarith
    have hβ2v : β₂ ^ 2 * vPrev ≤ β₂ * vPrev := mul_le_mul_of_nonneg_right hβ2 hv
    have hg2 : 0 ≤ (1 - β₂) * g ^ 2 := mul_nonneg (sub_nonneg.mpr hβ₂₁) (sq_nonneg g)
    linarith
  have hdiff :
      (Real.sqrt vCurr + eps) ^ 2 - β₂ * (Real.sqrt vPrev + eps) ^ 2 =
        (vCurr - β₂ * vPrev) + 2 * eps * (Real.sqrt vCurr - β₂ * Real.sqrt vPrev) +
          (1 - β₂) * eps ^ 2 := by
    have hs1 : Real.sqrt vCurr ^ 2 = vCurr := Real.sq_sqrt hvCurr_nn
    have hs2 : Real.sqrt vPrev ^ 2 = vPrev := Real.sq_sqrt hv
    calc
      (Real.sqrt vCurr + eps) ^ 2 - β₂ * (Real.sqrt vPrev + eps) ^ 2
          = (Real.sqrt vCurr ^ 2 - β₂ * Real.sqrt vPrev ^ 2) +
              2 * eps * (Real.sqrt vCurr - β₂ * Real.sqrt vPrev) +
              (1 - β₂) * eps ^ 2 := by ring
      _ = (vCurr - β₂ * vPrev) + 2 * eps * (Real.sqrt vCurr - β₂ * Real.sqrt vPrev) +
            (1 - β₂) * eps ^ 2 := by rw [hs1, hs2]
  have hvdiff : vCurr - β₂ * vPrev = (1 - β₂) * g ^ 2 := by linarith
  rw [hdiff, hvdiff]
  have h1 : 0 ≤ 2 * eps * (Real.sqrt vCurr - β₂ * Real.sqrt vPrev) :=
    mul_nonneg (mul_nonneg (by norm_num) heps) (sub_nonneg.mpr hsqrt_cmp)
  have h2 : 0 ≤ (1 - β₂) * eps ^ 2 := mul_nonneg (sub_nonneg.mpr hβ₂₁) (sq_nonneg eps)
  linarith

end

end Papers.arxiv_2404_04454
