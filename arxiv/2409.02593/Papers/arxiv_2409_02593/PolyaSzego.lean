module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "The First Zagreb Index Conditions
   for Some Hamiltonian Properties of Graphs", arXiv:2409.02593,
   https://arxiv.org/abs/2409.02593v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pólya–Szegő Inequality and Equality Conditions

This module formalizes under standard Lean axioms the Pólya–Szegő complementary Cauchy–Schwarz
inequality and its complete equality characterizations (after Diaz and Metcalf), together with
finite-set specializations to bounded real-valued functions (such as vertex degrees on an
independent set).

For positive bounds `0 < m₁ ≤ a k ≤ M₁` and `0 < m₂ ≤ b k ≤ M₂` on `Fin s` (`1 ≤ s`), pointwise
nonnegativity of `(M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k)` yields the Diaz–Metcalf linear
inequality and hence the Pólya–Szegő bound on `(∑ k, a k ^ 2) * (∑ k, b k ^ 2)`. When
`m₁ * m₂ < M₁ * M₂`, equality holds if and only if every pair `(a k, b k)` equals either
`(m₁, M₂)` or `(M₁, m₂)` with exact multiplicity `ν = M₁ * m₂ / (M₁ * m₂ + m₁ * M₂) * s`. When
`M₁ * M₂ = m₁ * m₂`, both sequences are necessarily constant (`m₁ = M₁`, `m₂ = M₂`) and equality
always holds.

## Main declarations

- `Papers.arxiv_2409_02593.polya_szego_ineq`: the Pólya–Szegő upper bound on
  `(∑ k, a k ^ 2) * (∑ k, b k ^ 2)` for bounded positive sequences `a, b : Fin s → ℝ`.
- `Papers.arxiv_2409_02593.polya_szego_eq_iff_of_lt`: exact necessary and sufficient condition
  for equality in the Pólya–Szegő inequality when `m₁ * m₂ < M₁ * M₂`.
- `Papers.arxiv_2409_02593.polya_szego_const_of_eq`: constancy `m₁ = M₁`, `m₂ = M₂`,
  `a k = m₁`, `b k = m₂` when `M₁ * M₂ = m₁ * m₂`.
- `Papers.arxiv_2409_02593.polya_szego_eq_of_eq`: unconditional equality in the Pólya–Szegő
  inequality when `M₁ * M₂ = m₁ * m₂`.
- `Papers.arxiv_2409_02593.sum_sq_le_of_bounds`: `Finset` specialization bounding
  `∑ u ∈ I, d u ^ 2` in terms of `(∑ u ∈ I, d u) ^ 2` when `0 < δ ≤ d u ≤ M` on `I` (`1 ≤ #I`).
- `Papers.arxiv_2409_02593.sum_sq_eq_iff_of_lt`: two-value partition characterization of equality
  in `sum_sq_le_of_bounds` when `δ < M`.
- `Papers.arxiv_2409_02593.sum_sq_eq_of_eq`: constancy and equality in `sum_sq_le_of_bounds` when
  `M = δ`.

## Source correspondence

- `arXiv:2409.02593v1`, Section 2, Lemma 3 (`main.tex`,
  lines 74–80):
  `Papers.arxiv_2409_02593.polya_szego_ineq`,
  `Papers.arxiv_2409_02593.polya_szego_eq_iff_of_lt`,
  `Papers.arxiv_2409_02593.polya_szego_const_of_eq`,
  `Papers.arxiv_2409_02593.polya_szego_eq_of_eq`.
- `arXiv:2409.02593v1`, Section 3, `a_i = 1` degree-sum applications of Lemma 3
  (`main.tex`, lines 106–116, 129–132, 154–165, 181–183, 199–222):
  `Papers.arxiv_2409_02593.sum_sq_le_of_bounds`,
  `Papers.arxiv_2409_02593.sum_sq_eq_iff_of_lt`,
  `Papers.arxiv_2409_02593.sum_sq_eq_of_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_02593

open Finset

/-! ### Pointwise Diaz–Metcalf Factors and Algebraic Decomposition -/

private lemma upper_bounds_pos {s : ℕ} {a b : Fin s → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hs : 1 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ k : Fin s, m₁ ≤ a k ∧ a k ≤ M₁) (hb : ∀ k : Fin s, m₂ ≤ b k ∧ b k ≤ M₂) :
    m₁ ≤ M₁ ∧ m₂ ≤ M₂ ∧ 0 < M₁ ∧ 0 < M₂ := by
  let k₀ : Fin s := ⟨0, by omega⟩
  have hle₁ : m₁ ≤ M₁ := (ha k₀).1.trans (ha k₀).2
  have hle₂ : m₂ ≤ M₂ := (hb k₀).1.trans (hb k₀).2
  exact ⟨hle₁, hle₂, hm₁.trans_le hle₁, hm₂.trans_le hle₂⟩

private lemma diaz_metcalf_term_nonneg {m₁ M₁ m₂ M₂ x y : ℝ}
    (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hm₂ : 0 < m₂) (hM₂ : 0 < M₂)
    (hx₁ : m₁ ≤ x) (hx₂ : x ≤ M₁) (hy₁ : m₂ ≤ y) (hy₂ : y ≤ M₂) :
    0 ≤ (M₂ * x - m₁ * y) * (M₁ * y - m₂ * x) := by
  have h₁ : 0 ≤ M₂ * x - m₁ * y := by nlinarith
  have h₂ : 0 ≤ M₁ * y - m₂ * x := by nlinarith
  exact mul_nonneg h₁ h₂

private lemma diaz_metcalf_term_eq_zero_iff {m₁ M₁ m₂ M₂ x y : ℝ}
    (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hm₂ : 0 < m₂) (hM₂ : 0 < M₂)
    (hx₁ : m₁ ≤ x) (hx₂ : x ≤ M₁) (hy₁ : m₂ ≤ y) (hy₂ : y ≤ M₂) :
    (M₂ * x - m₁ * y) * (M₁ * y - m₂ * x) = 0 ↔
      (x = m₁ ∧ y = M₂) ∨ (x = M₁ ∧ y = m₂) := by
  rw [mul_eq_zero]
  have h₁ : M₂ * x - m₁ * y = 0 ↔ x = m₁ ∧ y = M₂ := by
    constructor
    · intro h
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩
      ring
  have h₂ : M₁ * y - m₂ * x = 0 ↔ x = M₁ ∧ y = m₂ := by
    constructor
    · intro h
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩
      ring
  rw [h₁, h₂]

private lemma diaz_metcalf_sum_eq {s : ℕ} (a b : Fin s → ℝ) (m₁ M₁ m₂ M₂ : ℝ) :
    ∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k) =
      (M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k) -
        (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2)) := by
  have hterm : ∀ k : Fin s,
      (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k) =
        (M₁ * M₂ + m₁ * m₂) * (a k * b k) - (m₂ * M₂ * a k ^ 2 + m₁ * M₁ * b k ^ 2) := by
    intro k
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]

private lemma polya_szego_deficit_eq {s : ℕ} (a b : Fin s → ℝ) (m₁ M₁ m₂ M₂ : ℝ) :
    ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k)) ^ 2 -
        4 * m₁ * m₂ * M₁ * M₂ * ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2)) =
      (∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k)) *
          ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k) +
            (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2))) +
        (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) - m₁ * M₁ * (∑ k : Fin s, b k ^ 2)) ^ 2 := by
  rw [diaz_metcalf_sum_eq]
  ring

private lemma polya_szego_eq_iff_dichotomy {s : ℕ} {a b : Fin s → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hs : 1 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ k : Fin s, m₁ ≤ a k ∧ a k ≤ M₁) (hb : ∀ k : Fin s, m₂ ≤ b k ∧ b k ≤ M₂) :
    ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2) =
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) * (∑ k : Fin s, a k * b k) ^ 2) ↔
      (∀ k : Fin s, (a k = m₁ ∧ b k = M₂) ∨ (a k = M₁ ∧ b k = m₂)) ∧
        m₂ * M₂ * (∑ k : Fin s, a k ^ 2) = m₁ * M₁ * (∑ k : Fin s, b k ^ 2) := by
  obtain ⟨_, _, hM₁, hM₂⟩ := upper_bounds_pos hs hm₁ hm₂ ha hb
  have hden : 0 < 4 * m₁ * m₂ * M₁ * M₂ := by positivity
  let k₀ : Fin s := ⟨0, by omega⟩
  have hA_pos : 0 < ∑ k : Fin s, a k ^ 2 := by
    have hk₀ : 0 < a k₀ ^ 2 := sq_pos_of_pos (hm₁.trans_le (ha k₀).1)
    exact hk₀.trans_le (Finset.single_le_sum (fun k _ ↦ sq_nonneg (a k)) (Finset.mem_univ k₀))
  have hB_nonneg : 0 ≤ ∑ k : Fin s, b k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)
  have hX_pos : 0 < m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2) := by
    positivity
  have hS_nonneg : 0 ≤ ∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k) :=
    Finset.sum_nonneg fun k _ ↦
      diaz_metcalf_term_nonneg hm₁ hM₁ hm₂ hM₂ (ha k).1 (ha k).2 (hb k).1 (hb k).2
  have hYX_pos :
      0 < (M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k) +
        (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2)) := by
    have hdiff := diaz_metcalf_sum_eq a b m₁ M₁ m₂ M₂
    linarith
  have hdef := polya_szego_deficit_eq a b m₁ M₁ m₂ M₂
  have heq_mul :
      ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2) =
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) * (∑ k : Fin s, a k * b k) ^ 2) ↔
      ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k)) ^ 2 -
        4 * m₁ * m₂ * M₁ * M₂ * ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2)) = 0 := by
    have hne : 4 * m₁ * m₂ * M₁ * M₂ ≠ 0 := hden.ne'
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      have h' : 4 * m₁ * m₂ * M₁ * M₂ * ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2)) =
          ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k)) ^ 2 := by linarith
      apply mul_left_cancel₀ hne
      rw [h']
      field_simp
  rw [heq_mul, hdef]
  have hS_zero_iff :
      (∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k) = 0) ↔
        ∀ k : Fin s, (a k = m₁ ∧ b k = M₂) ∨ (a k = M₁ ∧ b k = m₂) := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      diaz_metcalf_term_nonneg hm₁ hM₁ hm₂ hM₂ (ha k).1 (ha k).2 (hb k).1 (hb k).2]
    simp only [Finset.mem_univ, forall_true_left]
    exact forall_congr' fun k ↦
      diaz_metcalf_term_eq_zero_iff hm₁ hM₁ hm₂ hM₂ (ha k).1 (ha k).2 (hb k).1 (hb k).2
  rw [← hS_zero_iff]
  have hsq_nonneg :
      0 ≤ (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) - m₁ * M₁ * (∑ k : Fin s, b k ^ 2)) ^ 2 :=
    sq_nonneg _
  constructor
  · intro hzero
    have hS0 : ∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k) = 0 := by nlinarith
    have hsq0 : (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) - m₁ * M₁ * (∑ k : Fin s, b k ^ 2)) ^ 2 = 0 := by
      nlinarith
    exact ⟨hS0, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)⟩
  · rintro ⟨hS0, hbal⟩
    have hsub0 : m₂ * M₂ * (∑ k : Fin s, a k ^ 2) - m₁ * M₁ * (∑ k : Fin s, b k ^ 2) = 0 :=
      sub_eq_zero.mpr hbal
    rw [hS0, hsub0]
    ring

/-! ### Pólya–Szegő Inequality and Equality Conditions on `Fin s` -/

/-- **Pólya–Szegő Inequality**: for real sequences `a b : Fin s → ℝ` (`1 ≤ s`) bounded by
`0 < m₁ ≤ a k ≤ M₁` and `0 < m₂ ≤ b k ≤ M₂`,
`(∑ k, a k ^ 2) * (∑ k, b k ^ 2) ≤ (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) *
  (∑ k, a k * b k) ^ 2`. -/
theorem polya_szego_ineq {s : ℕ} {a b : Fin s → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hs : 1 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ k : Fin s, m₁ ≤ a k ∧ a k ≤ M₁) (hb : ∀ k : Fin s, m₂ ≤ b k ∧ b k ≤ M₂) :
    (∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2) ≤
      (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) * (∑ k : Fin s, a k * b k) ^ 2 := by
  obtain ⟨_, _, hM₁, hM₂⟩ := upper_bounds_pos hs hm₁ hm₂ ha hb
  have hden : 0 < 4 * m₁ * m₂ * M₁ * M₂ := by positivity
  have hS_nonneg : 0 ≤ ∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k) :=
    Finset.sum_nonneg fun k _ ↦
      diaz_metcalf_term_nonneg hm₁ hM₁ hm₂ hM₂ (ha k).1 (ha k).2 (hb k).1 (hb k).2
  have hA_nonneg : 0 ≤ ∑ k : Fin s, a k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)
  have hB_nonneg : 0 ≤ ∑ k : Fin s, b k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)
  have hX_nonneg : 0 ≤ m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2) := by
    positivity
  have hYX_nonneg :
      0 ≤ (M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k) +
        (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2)) := by
    have hdiff := diaz_metcalf_sum_eq a b m₁ M₁ m₂ M₂
    linarith
  have hdef_nonneg :
      0 ≤ ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k)) ^ 2 -
        4 * m₁ * m₂ * M₁ * M₂ * ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2)) := by
    rw [polya_szego_deficit_eq]
    have hprod : 0 ≤ (∑ k : Fin s, (M₂ * a k - m₁ * b k) * (M₁ * b k - m₂ * a k)) *
        ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k) +
          (m₂ * M₂ * (∑ k : Fin s, a k ^ 2) + m₁ * M₁ * (∑ k : Fin s, b k ^ 2))) :=
      mul_nonneg hS_nonneg hYX_nonneg
    exact add_nonneg hprod (sq_nonneg _)
  rw [← mul_le_mul_iff_right₀ hden]
  have hne : 4 * m₁ * m₂ * M₁ * M₂ ≠ 0 := hden.ne'
  have hrhs :
      4 * m₁ * m₂ * M₁ * M₂ *
          ((M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) * (∑ k : Fin s, a k * b k) ^ 2) =
        ((M₁ * M₂ + m₁ * m₂) * (∑ k : Fin s, a k * b k)) ^ 2 := by
    field_simp
  linarith

/-- **Equality Characterization for the Pólya–Szegő Inequality (`m₁ * m₂ < M₁ * M₂`)**: when
`1 ≤ s`, `0 < m₁ ≤ a k ≤ M₁`, `0 < m₂ ≤ b k ≤ M₂`, and `m₁ * m₂ < M₁ * M₂`, equality holds in the
Pólya–Szegő inequality if and only if there exists a natural number `ν` with
`(ν : ℝ) = M₁ * m₂ / (M₁ * m₂ + m₁ * M₂) * s` such that `(a k, b k) = (m₁, M₂)` for `ν` indices `k`
and `(a k, b k) = (M₁, m₂)` for the remaining `s - ν` indices `k`. -/
theorem polya_szego_eq_iff_of_lt {s : ℕ} {a b : Fin s → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hs : 1 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ k : Fin s, m₁ ≤ a k ∧ a k ≤ M₁) (hb : ∀ k : Fin s, m₂ ≤ b k ∧ b k ≤ M₂)
    (hlt : m₁ * m₂ < M₁ * M₂) :
    ((∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2) =
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) * (∑ k : Fin s, a k * b k) ^ 2) ↔
      ∃ ν : ℕ, (ν : ℝ) = M₁ * m₂ / (M₁ * m₂ + m₁ * M₂) * (s : ℝ) ∧
        #{k : Fin s | a k = m₁ ∧ b k = M₂} = ν ∧
        #{k : Fin s | a k = M₁ ∧ b k = m₂} = s - ν := by
  obtain ⟨_, _, hM₁, hM₂⟩ := upper_bounds_pos hs hm₁ hm₂ ha hb
  rw [polya_szego_eq_iff_dichotomy hs hm₁ hm₂ ha hb]
  let P₁ : Finset (Fin s) := {k : Fin s | a k = m₁ ∧ b k = M₂}
  let P₂ : Finset (Fin s) := {k : Fin s | a k = M₁ ∧ b k = m₂}
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have heq₁ : m₁ = M₁ := hk₁.1.symm.trans hk₂.1
    have heq₂ : m₂ = M₂ := hk₂.2.symm.trans hk₁.2
    rw [heq₁, heq₂] at hlt
    exact lt_irrefl _ hlt
  have hsum_denom_pos : 0 < M₁ * m₂ + m₁ * M₂ := by positivity
  have hfactor : ∀ ν_r : ℝ,
      m₂ * M₂ * (ν_r * m₁ ^ 2 + ((s : ℝ) - ν_r) * M₁ ^ 2) -
          m₁ * M₁ * (ν_r * M₂ ^ 2 + ((s : ℝ) - ν_r) * m₂ ^ 2) =
        (M₁ * M₂ - m₁ * m₂) * (M₁ * m₂ * (s : ℝ) - (M₁ * m₂ + m₁ * M₂) * ν_r) := by
    intro ν_r
    ring
  have hsums_of_union (hU : P₁ ∪ P₂ = Finset.univ) :
      (∑ k : Fin s, a k ^ 2 = (#P₁ : ℝ) * m₁ ^ 2 + (#P₂ : ℝ) * M₁ ^ 2) ∧
        (∑ k : Fin s, b k ^ 2 = (#P₁ : ℝ) * M₂ ^ 2 + (#P₂ : ℝ) * m₂ ^ 2) := by
    constructor
    · rw [← hU, Finset.sum_union hdisj]
      have h₁ : ∑ k ∈ P₁, a k ^ 2 = (#P₁ : ℝ) * m₁ ^ 2 := by
        calc ∑ k ∈ P₁, a k ^ 2 = ∑ _k ∈ P₁, m₁ ^ 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [hk.1]
          _ = (#P₁ : ℝ) * m₁ ^ 2 := by simp [nsmul_eq_mul]
      have h₂ : ∑ k ∈ P₂, a k ^ 2 = (#P₂ : ℝ) * M₁ ^ 2 := by
        calc ∑ k ∈ P₂, a k ^ 2 = ∑ _k ∈ P₂, M₁ ^ 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [hk.1]
          _ = (#P₂ : ℝ) * M₁ ^ 2 := by simp [nsmul_eq_mul]
      rw [h₁, h₂]
    · rw [← hU, Finset.sum_union hdisj]
      have h₁ : ∑ k ∈ P₁, b k ^ 2 = (#P₁ : ℝ) * M₂ ^ 2 := by
        calc ∑ k ∈ P₁, b k ^ 2 = ∑ _k ∈ P₁, M₂ ^ 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [hk.2]
          _ = (#P₁ : ℝ) * M₂ ^ 2 := by simp [nsmul_eq_mul]
      have h₂ : ∑ k ∈ P₂, b k ^ 2 = (#P₂ : ℝ) * m₂ ^ 2 := by
        calc ∑ k ∈ P₂, b k ^ 2 = ∑ _k ∈ P₂, m₂ ^ 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [hk.2]
          _ = (#P₂ : ℝ) * m₂ ^ 2 := by simp [nsmul_eq_mul]
      rw [h₁, h₂]
  constructor
  · rintro ⟨hdich, hbal⟩
    have hU : P₁ ∪ P₂ = Finset.univ := by
      ext k
      simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hdich k
    have hcard_sum : #P₁ + #P₂ = s := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hU, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    refine ⟨#P₁, ?_, rfl, ?_⟩
    · have hP₂_real : (#P₂ : ℝ) = (s : ℝ) - (#P₁ : ℝ) := by
        have hle : #P₁ ≤ s := by omega
        have hsub : #P₂ = s - #P₁ := by omega
        rw [hsub, Nat.cast_sub hle]
      obtain ⟨hA_eq, hB_eq⟩ := hsums_of_union hU
      rw [hA_eq, hB_eq, hP₂_real] at hbal
      have hsub0 : m₂ * M₂ * ((#P₁ : ℝ) * m₁ ^ 2 + ((s : ℝ) - (#P₁ : ℝ)) * M₁ ^ 2) -
          m₁ * M₁ * ((#P₁ : ℝ) * M₂ ^ 2 + ((s : ℝ) - (#P₁ : ℝ)) * m₂ ^ 2) = 0 :=
        sub_eq_zero.mpr hbal
      rw [hfactor (#P₁ : ℝ)] at hsub0
      have hlin : M₁ * m₂ * (s : ℝ) - (M₁ * m₂ + m₁ * M₂) * (#P₁ : ℝ) = 0 := by
        rcases mul_eq_zero.mp hsub0 with hlt0 | hlin
        · linarith
        · exact hlin
      have hne : M₁ * m₂ + m₁ * M₂ ≠ 0 := hsum_denom_pos.ne'
      apply mul_left_cancel₀ hne
      field_simp
      linarith
    · change #P₂ = s - #P₁
      omega
  · rintro ⟨ν, hν_eq, hP₁, hP₂⟩
    have hν_le : ν ≤ s := by
      rw [← hP₁]
      exact (Finset.card_le_univ P₁).trans_eq (Fintype.card_fin s)
    have hU : P₁ ∪ P₂ = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hP₁, hP₂, Fintype.card_fin]
      omega
    have hdich : ∀ k : Fin s, (a k = m₁ ∧ b k = M₂) ∨ (a k = M₁ ∧ b k = m₂) := by
      intro k
      have hk : k ∈ P₁ ∪ P₂ := hU.symm ▸ Finset.mem_univ k
      simpa only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    obtain ⟨hA_eq, hB_eq⟩ := hsums_of_union hU
    refine ⟨hdich, ?_⟩
    rw [hA_eq, hB_eq, hP₁, hP₂, Nat.cast_sub hν_le]
    apply sub_eq_zero.mp
    rw [hfactor (ν : ℝ), hν_eq]
    have hne : M₁ * m₂ + m₁ * M₂ ≠ 0 := hsum_denom_pos.ne'
    field_simp
    ring

/-- **Constancy in the Degenerate Case (`M₁ * M₂ = m₁ * m₂`)**: when `1 ≤ s`,
`0 < m₁ ≤ a k ≤ M₁`, `0 < m₂ ≤ b k ≤ M₂`, and `M₁ * M₂ = m₁ * m₂`, the lower and upper bounds
coincide (`m₁ = M₁` and `m₂ = M₂`) and both sequences are constant (`a k = m₁` and `b k = m₂`). -/
theorem polya_szego_const_of_eq {s : ℕ} {a b : Fin s → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hs : 1 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ k : Fin s, m₁ ≤ a k ∧ a k ≤ M₁) (hb : ∀ k : Fin s, m₂ ≤ b k ∧ b k ≤ M₂)
    (heq : M₁ * M₂ = m₁ * m₂) :
    m₁ = M₁ ∧ m₂ = M₂ ∧ ∀ k : Fin s, a k = m₁ ∧ b k = m₂ := by
  obtain ⟨hle₁, hle₂, hM₁, hM₂⟩ := upper_bounds_pos hs hm₁ hm₂ ha hb
  have hm₁_eq : m₁ = M₁ := by nlinarith
  have hm₂_eq : m₂ = M₂ := by nlinarith
  refine ⟨hm₁_eq, hm₂_eq, fun k ↦ ⟨?_, ?_⟩⟩
  · linarith [(ha k).1, (ha k).2]
  · linarith [(hb k).1, (hb k).2]

/-- **Equality in the Degenerate Case (`M₁ * M₂ = m₁ * m₂`)**: when `1 ≤ s`,
`0 < m₁ ≤ a k ≤ M₁`, `0 < m₂ ≤ b k ≤ M₂`, and `M₁ * M₂ = m₁ * m₂`, equality always holds in the
Pólya–Szegő inequality. -/
theorem polya_szego_eq_of_eq {s : ℕ} {a b : Fin s → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hs : 1 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ k : Fin s, m₁ ≤ a k ∧ a k ≤ M₁) (hb : ∀ k : Fin s, m₂ ≤ b k ∧ b k ≤ M₂)
    (heq : M₁ * M₂ = m₁ * m₂) :
    (∑ k : Fin s, a k ^ 2) * (∑ k : Fin s, b k ^ 2) =
      (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) * (∑ k : Fin s, a k * b k) ^ 2 := by
  obtain ⟨hm₁_eq, hm₂_eq, hconst⟩ := polya_szego_const_of_eq hs hm₁ hm₂ ha hb heq
  subst hm₁_eq hm₂_eq
  have ha_eq : ∀ k : Fin s, a k = m₁ := fun k ↦ (hconst k).1
  have hb_eq : ∀ k : Fin s, b k = m₂ := fun k ↦ (hconst k).2
  simp_rw [ha_eq, hb_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm₁_ne : m₁ ≠ 0 := hm₁.ne'
  have hm₂_ne : m₂ ≠ 0 := hm₂.ne'
  field_simp
  ring

/-! ### `Finset` Specializations for Bounded Real Functions -/

private lemma sum_comp_equivFin_symm {α : Type*} (I : Finset α) (f : α → ℝ) :
    ∑ k : Fin #I, f (I.equivFin.symm k).1 = ∑ u ∈ I, f u := by
  rw [Equiv.sum_comp I.equivFin.symm (fun x : I ↦ f x.1), Finset.sum_coe_sort I f]

private lemma card_filter_equivFin_symm {α : Type*} (I : Finset α) (p : α → Prop)
    [DecidablePred p] :
    #{k : Fin #I | p (I.equivFin.symm k).1} = #(I.filter p) := by
  refine Finset.card_bij (fun k _ ↦ (I.equivFin.symm k).1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr ⟨(I.equivFin.symm k).2, hk⟩
  · intro k₁ _ k₂ _ h
    exact I.equivFin.symm.injective (Subtype.ext h)
  · intro u hu
    obtain ⟨huI, hpu⟩ := Finset.mem_filter.mp hu
    refine ⟨I.equivFin ⟨u, huI⟩, ?_, by simp⟩
    simp [hpu]

/-- **`Finset` Pólya–Szegő Bound (`a_k = 1` Specialization)**: for any finite set `I : Finset α`
with `1 ≤ #I` and any function `d : α → ℝ` satisfying `0 < δ ≤ d u ≤ M` for all `u ∈ I`,
`∑ u ∈ I, d u ^ 2 ≤ (δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2`. -/
theorem sum_sq_le_of_bounds {α : Type*} {I : Finset α} {d : α → ℝ} {δ M : ℝ}
    (hI : 1 ≤ #I) (hδ : 0 < δ) (hd : ∀ u ∈ I, δ ≤ d u ∧ d u ≤ M) :
    ∑ u ∈ I, d u ^ 2 ≤ (δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hI
  have hM : 0 < M := hδ.trans_le ((hd u₀ hu₀).1.trans (hd u₀ hu₀).2)
  have hI_pos : (0 : ℝ) < #I := Nat.cast_pos.mpr hI
  let a : Fin #I → ℝ := fun _ ↦ 1
  let b : Fin #I → ℝ := fun k ↦ d (I.equivFin.symm k).1
  have ha : ∀ k : Fin #I, (1 : ℝ) ≤ a k ∧ a k ≤ 1 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hb : ∀ k : Fin #I, δ ≤ b k ∧ b k ≤ M := fun k ↦ hd _ (I.equivFin.symm k).2
  have hps := polya_szego_ineq hI one_pos hδ ha hb
  have hsum_a : ∑ k : Fin #I, a k ^ 2 = (#I : ℝ) := by
    simp [a]
  have hsum_b : ∑ k : Fin #I, b k ^ 2 = ∑ u ∈ I, d u ^ 2 :=
    sum_comp_equivFin_symm I (fun u ↦ d u ^ 2)
  have hsum_ab : ∑ k : Fin #I, a k * b k = ∑ u ∈ I, d u := by
    simpa [a, b] using sum_comp_equivFin_symm I d
  rw [hsum_a, hsum_b, hsum_ab] at hps
  rw [← mul_le_mul_iff_right₀ hI_pos]
  have hI_ne : (#I : ℝ) ≠ 0 := hI_pos.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  have hrhs :
      (#I : ℝ) * ((δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2) =
        (1 * M + 1 * δ) ^ 2 / (4 * 1 * δ * 1 * M) * (∑ u ∈ I, d u) ^ 2 := by
    field_simp
    ring
  linarith

/-- **Equality Characterization for `sum_sq_le_of_bounds` (`δ < M`)**: for `1 ≤ #I`,
`0 < δ ≤ d u ≤ M` on `I`, and `δ < M`, equality holds in `sum_sq_le_of_bounds` if and only if
every `u ∈ I` takes value `M` or `δ`, with `#(I.filter (d · = M)) = δ * #I / (δ + M)` and
`#(I.filter (d · = δ)) = M * #I / (δ + M)` in `ℝ`. -/
theorem sum_sq_eq_iff_of_lt {α : Type*} {I : Finset α} {d : α → ℝ} {δ M : ℝ}
    (hI : 1 ≤ #I) (hδ : 0 < δ) (hd : ∀ u ∈ I, δ ≤ d u ∧ d u ≤ M) (hlt : δ < M) :
    ∑ u ∈ I, d u ^ 2 = (δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2 ↔
      (∀ u ∈ I, d u = M ∨ d u = δ) ∧
        (#(I.filter fun u ↦ d u = M) : ℝ) = δ * #I / (δ + M) ∧
        (#(I.filter fun u ↦ d u = δ) : ℝ) = M * #I / (δ + M) := by
  classical
  have hM : 0 < M := hδ.trans hlt
  have hI_pos : (0 : ℝ) < #I := Nat.cast_pos.mpr hI
  have hsum_pos : 0 < δ + M := by positivity
  let a : Fin #I → ℝ := fun _ ↦ 1
  let b : Fin #I → ℝ := fun k ↦ d (I.equivFin.symm k).1
  have ha : ∀ k : Fin #I, (1 : ℝ) ≤ a k ∧ a k ≤ 1 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hb : ∀ k : Fin #I, δ ≤ b k ∧ b k ≤ M := fun k ↦ hd _ (I.equivFin.symm k).2
  have hlt' : 1 * δ < 1 * M := by linarith
  have hps := polya_szego_eq_iff_of_lt hI one_pos hδ ha hb hlt'
  have hsum_a : ∑ k : Fin #I, a k ^ 2 = (#I : ℝ) := by
    simp [a]
  have hsum_b : ∑ k : Fin #I, b k ^ 2 = ∑ u ∈ I, d u ^ 2 :=
    sum_comp_equivFin_symm I (fun u ↦ d u ^ 2)
  have hsum_ab : ∑ k : Fin #I, a k * b k = ∑ u ∈ I, d u := by
    simpa [a, b] using sum_comp_equivFin_symm I d
  rw [hsum_a, hsum_b, hsum_ab] at hps
  have hlhs :
      (∑ u ∈ I, d u ^ 2 = (δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2) ↔
        (#I : ℝ) * (∑ u ∈ I, d u ^ 2) =
          (1 * M + 1 * δ) ^ 2 / (4 * 1 * δ * 1 * M) * (∑ u ∈ I, d u) ^ 2 := by
    have hI_ne : (#I : ℝ) ≠ 0 := hI_pos.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hM_ne : M ≠ 0 := hM.ne'
    have hrhs :
        (#I : ℝ) * ((δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2) =
          (1 * M + 1 * δ) ^ 2 / (4 * 1 * δ * 1 * M) * (∑ u ∈ I, d u) ^ 2 := by
      field_simp
      ring
    rw [← mul_right_inj' hI_ne, hrhs]
  rw [hlhs, hps]
  have hcard_M :
      #{k : Fin #I | a k = 1 ∧ b k = M} = #(I.filter fun u ↦ d u = M) := by
    simpa [a, b] using card_filter_equivFin_symm I (fun u ↦ d u = M)
  have hcard_δ :
      #{k : Fin #I | a k = 1 ∧ b k = δ} = #(I.filter fun u ↦ d u = δ) := by
    simpa [a, b] using card_filter_equivFin_symm I (fun u ↦ d u = δ)
  rw [hcard_M, hcard_δ]
  let P := I.filter fun u ↦ d u = M
  let Q := I.filter fun u ↦ d u = δ
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro u huP huQ
    simp only [P, Q, Finset.mem_filter] at huP huQ
    have : δ = M := huQ.2.symm.trans huP.2
    exact hlt.ne this
  constructor
  · rintro ⟨ν, hν_eq, hP, hQ⟩
    have hν_le : ν ≤ #I := by
      rw [← hP]
      exact Finset.card_le_card (Finset.filter_subset _ I)
    have hPQ_eq : P ∪ Q = I := by
      apply Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.filter_subset _ I) (Finset.filter_subset _ I))
      rw [Finset.card_union_of_disjoint hdisj, hP, hQ]
      omega
    have hdich : ∀ u ∈ I, d u = M ∨ d u = δ := by
      intro u hu
      have hu' : u ∈ P ∪ Q := hPQ_eq.symm ▸ hu
      rcases Finset.mem_union.mp hu' with huP | huQ
      · exact Or.inl (Finset.mem_filter.mp huP).2
      · exact Or.inr (Finset.mem_filter.mp huQ).2
    have hP_real : (#P : ℝ) = δ * #I / (δ + M) := by
      rw [hP, hν_eq]
      ring
    have hQ_real : (#Q : ℝ) = M * #I / (δ + M) := by
      rw [hQ, Nat.cast_sub hν_le, ← hP, hP_real]
      have hne : δ + M ≠ 0 := hsum_pos.ne'
      field_simp
      ring
    exact ⟨hdich, hP_real, hQ_real⟩
  · rintro ⟨_, hP_real, hQ_real⟩
    have hsum_card : #P + #Q = #I := by
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_add, hP_real, hQ_real]
      have hne : δ + M ≠ 0 := hsum_pos.ne'
      field_simp
    refine ⟨#P, ?_, rfl, ?_⟩
    · rw [hP_real]
      ring
    · change #Q = #I - #P
      omega

/-- **Constancy and Equality for `sum_sq_le_of_bounds` (`M = δ`)**: for `1 ≤ #I`,
`0 < δ ≤ d u ≤ M` on `I`, and `M = δ`, every `u ∈ I` satisfies `d u = δ` and equality holds in
`sum_sq_le_of_bounds`. -/
theorem sum_sq_eq_of_eq {α : Type*} {I : Finset α} {d : α → ℝ} {δ M : ℝ}
    (hI : 1 ≤ #I) (hδ : 0 < δ) (hd : ∀ u ∈ I, δ ≤ d u ∧ d u ≤ M) (heq : M = δ) :
    (∀ u ∈ I, d u = δ) ∧
      ∑ u ∈ I, d u ^ 2 = (δ + M) ^ 2 / (4 * δ * M * #I) * (∑ u ∈ I, d u) ^ 2 := by
  rcases heq with rfl
  have hconst : ∀ u ∈ I, d u = M := fun u hu ↦ le_antisymm (hd u hu).2 (hd u hu).1
  refine ⟨hconst, ?_⟩
  have hsq : ∑ u ∈ I, d u ^ 2 = (#I : ℝ) * M ^ 2 := by
    calc ∑ u ∈ I, d u ^ 2 = ∑ _u ∈ I, M ^ 2 := Finset.sum_congr rfl fun u hu ↦ by rw [hconst u hu]
      _ = (#I : ℝ) * M ^ 2 := by simp [nsmul_eq_mul]
  have hlin : ∑ u ∈ I, d u = (#I : ℝ) * M := by
    calc ∑ u ∈ I, d u = ∑ _u ∈ I, M := Finset.sum_congr rfl fun u hu ↦ hconst u hu
      _ = (#I : ℝ) * M := by simp [nsmul_eq_mul]
  rw [hsq, hlin]
  have hI_ne : (#I : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI).ne'
  have hM_ne : M ≠ 0 := hδ.ne'
  field_simp
  ring

end Papers.arxiv_2409_02593

end
