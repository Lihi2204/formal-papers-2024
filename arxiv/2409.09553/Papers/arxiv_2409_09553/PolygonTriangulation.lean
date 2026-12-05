module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Convex Hull Triangulation by Origin-Anchored Triangles

This module provides Carathéodory-based convex hull decomposition helpers in `ℂ`, reducing the
convex hull of any finite vertex set `V : Finset ℂ` into a union of triangles with one vertex at
`0` and two vertices in `V`, for use in Tamás Erdélyi, *The number of real zeros of polynomials
with constrained coefficients* (`arXiv:2409.09553`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2409_09553.mem_convexHull_triple_iff`: barycentric characterization of the
  convex hull of three complex points.
* `Papers.arxiv_2409_09553.mem_convexHull_zero_pair_iff`: characterization of the convex hull
  of `{0, u, v}` via nonnegative weights summing to at most `1`.
* `Papers.arxiv_2409_09553.convexHull_finset_subset_zero_pairs`: Carathéodory covering of the
  convex hull of `V : Finset ℂ` by origin-anchored triangles `convexHull ℝ {0, p.1, p.2}` with
  `p ∈ V ×ˢ V`.

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  `arXiv:2409.09553` (Section 5, reduction of polygonal convex hulls to sector triangles).
-/

public section

open Metric Set

namespace Papers.arxiv_2409_09553

/-- Membership in the real convex hull of three complex points `{a, b, c}` is equivalent to
being a convex combination with nonnegative real weights summing to `1`. -/
theorem mem_convexHull_triple_iff {a b c z : ℂ} :
    z ∈ convexHull ℝ ({a, b, c} : Set ℂ) ↔
      ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
        t₁ • a + t₂ • b + t₃ • c = z := by
  have hbc : ∀ y : ℂ, y ∈ convexHull ℝ ({b, c} : Set ℂ) ↔
      ∃ u₁ u₂ : ℝ, 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₁ + u₂ = 1 ∧ u₁ • b + u₂ • c = y := by
    intro y
    rw [convexHull_insert (singleton_nonempty c), convexHull_singleton, mem_convexJoin]
    constructor
    · rintro ⟨x, hx, w, hw, hseg⟩
      rw [mem_singleton_iff] at hx
      rw [mem_singleton_iff] at hw
      subst hx; subst hw
      rcases hseg with ⟨u₁, u₂, hu₁, hu₂, hsum, rfl⟩
      exact ⟨u₁, u₂, hu₁, hu₂, hsum, rfl⟩
    · rintro ⟨u₁, u₂, hu₁, hu₂, hsum, rfl⟩
      exact ⟨b, mem_singleton b, c, mem_singleton c, ⟨u₁, u₂, hu₁, hu₂, hsum, rfl⟩⟩
  have habc : ({a, b, c} : Set ℂ) = insert a ({b, c} : Set ℂ) := rfl
  rw [habc, convexHull_insert (insert_nonempty b {c}), mem_convexJoin]
  constructor
  · rintro ⟨x, hx, y, hy, hseg⟩
    rw [mem_singleton_iff] at hx
    subst hx
    rcases (hbc y).mp hy with ⟨u₁, u₂, hu₁, hu₂, husum, rfl⟩
    rcases hseg with ⟨t₁, s, ht₁, hs, htsum, rfl⟩
    refine ⟨t₁, s * u₁, s * u₂, ht₁, mul_nonneg hs hu₁, mul_nonneg hs hu₂, ?_, ?_⟩
    · calc
        t₁ + s * u₁ + s * u₂ = t₁ + s * (u₁ + u₂) := by ring
        _ = t₁ + s * 1 := by rw [husum]
        _ = 1 := by linarith
    · simp only [smul_add, mul_smul, add_assoc]
  · rintro ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hsum, rfl⟩
    by_cases hs0 : t₂ + t₃ = 0
    · have ht₂0 : t₂ = 0 := by linarith
      have ht₃0 : t₃ = 0 := by linarith
      have ht₁1 : t₁ = 1 := by linarith
      refine ⟨a, mem_singleton a, b, subset_convexHull ℝ _ (by simp),
        ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩⟩
      simp [ht₁1, ht₂0, ht₃0]
    · have hs : 0 < t₂ + t₃ := lt_of_le_of_ne (add_nonneg ht₂ ht₃) (Ne.symm hs0)
      set s := t₂ + t₃
      refine ⟨a, mem_singleton a, (t₂ / s) • b + (t₃ / s) • c, ?_,
        ⟨t₁, s, ht₁, hs.le, by linarith, ?_⟩⟩
      · refine (hbc _).mpr ⟨t₂ / s, t₃ / s, div_nonneg ht₂ hs.le, div_nonneg ht₃ hs.le, ?_, rfl⟩
        rw [← add_div, div_self hs.ne']
      · simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs.ne', add_assoc]

/-- Membership in the real convex hull of `{0, u, v}` in `ℂ` is equivalent to being a linear
combination `t₁ • u + t₂ • v` with `0 ≤ t₁`, `0 ≤ t₂`, and `t₁ + t₂ ≤ 1`. -/
theorem mem_convexHull_zero_pair_iff {u v z : ℂ} :
    z ∈ convexHull ℝ ({0, u, v} : Set ℂ) ↔
      ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ ≤ 1 ∧ t₁ • u + t₂ • v = z := by
  rw [mem_convexHull_triple_iff]
  constructor
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₂, by linarith, ?_⟩
    simp
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    refine ⟨1 - (t₁ + t₂), t₁, t₂, by linarith, ht₁, ht₂, by linarith, ?_⟩
    simp

private lemma convexHull_triple_reduce_pos {x y w : ℂ} {t₁ t₂ t₃ d₁ d₂ d₃ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (htsum : t₁ + t₂ + t₃ = 1)
    (hrel : (d₁ : ℂ) * x + (d₂ : ℂ) * y + (d₃ : ℂ) * w = 0)
    (hdsum : 0 ≤ d₁ + d₂ + d₃) (hdpos : 0 < d₁ ∨ 0 < d₂ ∨ 0 < d₃) :
    t₁ • x + t₂ • y + t₃ • w ∈
      convexHull ℝ ({0, x, y} : Set ℂ) ∪
        convexHull ℝ ({0, y, w} : Set ℂ) ∪
        convexHull ℝ ({0, w, x} : Set ℂ) := by
  have hshift : ∀ s : ℝ,
      (t₁ - s * d₁) • x + (t₂ - s * d₂) • y + (t₃ - s * d₃) • w =
        t₁ • x + t₂ • y + t₃ • w := by
    intro s
    have h0 : (s : ℂ) * ((d₁ : ℂ) * x + (d₂ : ℂ) * y + (d₃ : ℂ) * w) = 0 := by
      rw [hrel, mul_zero]
    rw [← sub_zero (t₁ • x + t₂ • y + t₃ • w), ← h0]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hcase1 : 0 < d₁ → (d₂ ≤ 0 ∨ t₁ / d₁ ≤ t₂ / d₂) → (d₃ ≤ 0 ∨ t₁ / d₁ ≤ t₃ / d₃) →
      t₁ • x + t₂ • y + t₃ • w ∈ convexHull ℝ ({0, y, w} : Set ℂ) := by
    intro hd₁ h12 h13
    set s := t₁ / d₁
    have hs : 0 ≤ s := div_nonneg ht₁ hd₁.le
    have h1 : t₁ - s * d₁ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ t₁ hd₁.ne').symm
    have h2 : 0 ≤ t₂ - s * d₂ := by
      rcases le_or_gt d₂ 0 with hd₂ | hd₂'
      · nlinarith
      · rcases h12 with hd₂0 | hle
        · linarith
        · have := (mul_le_mul_iff_of_pos_right hd₂').mpr hle
          rw [div_mul_cancel₀ t₂ hd₂'.ne'] at this
          linarith
    have h3 : 0 ≤ t₃ - s * d₃ := by
      rcases le_or_gt d₃ 0 with hd₃ | hd₃'
      · nlinarith
      · rcases h13 with hd₃0 | hle
        · linarith
        · have := (mul_le_mul_iff_of_pos_right hd₃').mpr hle
          rw [div_mul_cancel₀ t₃ hd₃'.ne'] at this
          linarith
    rw [← hshift s, h1, zero_smul, zero_add]
    refine mem_convexHull_zero_pair_iff.mpr ⟨t₂ - s * d₂, t₃ - s * d₃, h2, h3, ?_, rfl⟩
    have : (t₂ - s * d₂) + (t₃ - s * d₃) =
        (t₁ + t₂ + t₃) - s * (d₁ + d₂ + d₃) - (t₁ - s * d₁) := by
      ring
    nlinarith
  have hcase2 : 0 < d₂ → (d₁ ≤ 0 ∨ t₂ / d₂ ≤ t₁ / d₁) → (d₃ ≤ 0 ∨ t₂ / d₂ ≤ t₃ / d₃) →
      t₁ • x + t₂ • y + t₃ • w ∈ convexHull ℝ ({0, w, x} : Set ℂ) := by
    intro hd₂ h21 h23
    set s := t₂ / d₂
    have hs : 0 ≤ s := div_nonneg ht₂ hd₂.le
    have h2 : t₂ - s * d₂ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ t₂ hd₂.ne').symm
    have h1 : 0 ≤ t₁ - s * d₁ := by
      rcases le_or_gt d₁ 0 with hd₁ | hd₁'
      · nlinarith
      · rcases h21 with hd₁0 | hle
        · linarith
        · have := (mul_le_mul_iff_of_pos_right hd₁').mpr hle
          rw [div_mul_cancel₀ t₁ hd₁'.ne'] at this
          linarith
    have h3 : 0 ≤ t₃ - s * d₃ := by
      rcases le_or_gt d₃ 0 with hd₃ | hd₃'
      · nlinarith
      · rcases h23 with hd₃0 | hle
        · linarith
        · have := (mul_le_mul_iff_of_pos_right hd₃').mpr hle
          rw [div_mul_cancel₀ t₃ hd₃'.ne'] at this
          linarith
    have heq : t₁ • x + t₂ • y + t₃ • w = (t₃ - s * d₃) • w + (t₁ - s * d₁) • x := by
      rw [← hshift s, h2, zero_smul, add_zero, add_comm]
    rw [heq]
    refine mem_convexHull_zero_pair_iff.mpr ⟨t₃ - s * d₃, t₁ - s * d₁, h3, h1, ?_, rfl⟩
    have : (t₃ - s * d₃) + (t₁ - s * d₁) =
        (t₁ + t₂ + t₃) - s * (d₁ + d₂ + d₃) - (t₂ - s * d₂) := by
      ring
    nlinarith
  have hcase3 : 0 < d₃ → (d₁ ≤ 0 ∨ t₃ / d₃ ≤ t₁ / d₁) → (d₂ ≤ 0 ∨ t₃ / d₃ ≤ t₂ / d₂) →
      t₁ • x + t₂ • y + t₃ • w ∈ convexHull ℝ ({0, x, y} : Set ℂ) := by
    intro hd₃ h31 h32
    set s := t₃ / d₃
    have hs : 0 ≤ s := div_nonneg ht₃ hd₃.le
    have h3 : t₃ - s * d₃ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ t₃ hd₃.ne').symm
    have h1 : 0 ≤ t₁ - s * d₁ := by
      rcases le_or_gt d₁ 0 with hd₁ | hd₁'
      · nlinarith
      · rcases h31 with hd₁0 | hle
        · linarith
        · have := (mul_le_mul_iff_of_pos_right hd₁').mpr hle
          rw [div_mul_cancel₀ t₁ hd₁'.ne'] at this
          linarith
    have h2 : 0 ≤ t₂ - s * d₂ := by
      rcases le_or_gt d₂ 0 with hd₂ | hd₂'
      · nlinarith
      · rcases h32 with hd₂0 | hle
        · linarith
        · have := (mul_le_mul_iff_of_pos_right hd₂').mpr hle
          rw [div_mul_cancel₀ t₂ hd₂'.ne'] at this
          linarith
    have heq : t₁ • x + t₂ • y + t₃ • w = (t₁ - s * d₁) • x + (t₂ - s * d₂) • y := by
      rw [← hshift s, h3, zero_smul, add_zero]
    rw [heq]
    refine mem_convexHull_zero_pair_iff.mpr ⟨t₁ - s * d₁, t₂ - s * d₂, h1, h2, ?_, rfl⟩
    have : (t₁ - s * d₁) + (t₂ - s * d₂) =
        (t₁ + t₂ + t₃) - s * (d₁ + d₂ + d₃) - (t₃ - s * d₃) := by
      ring
    nlinarith
  by_cases hd₁ : 0 < d₁
  · by_cases hd₂ : 0 < d₂
    · by_cases hd₃ : 0 < d₃
      · rcases le_total (t₁ / d₁) (t₂ / d₂) with h12 | h21
        · rcases le_total (t₁ / d₁) (t₃ / d₃) with h13 | h31
          · exact Or.inl (Or.inr (hcase1 hd₁ (Or.inr h12) (Or.inr h13)))
          · exact Or.inl (Or.inl (hcase3 hd₃ (Or.inr h31) (Or.inr (h31.trans h12))))
        · rcases le_total (t₂ / d₂) (t₃ / d₃) with h23 | h32
          · exact Or.inr (hcase2 hd₂ (Or.inr h21) (Or.inr h23))
          · exact Or.inl (Or.inl (hcase3 hd₃ (Or.inr (h32.trans h21)) (Or.inr h32)))
      · have hd₃' : d₃ ≤ 0 := le_of_not_gt hd₃
        rcases le_total (t₁ / d₁) (t₂ / d₂) with h12 | h21
        · exact Or.inl (Or.inr (hcase1 hd₁ (Or.inr h12) (Or.inl hd₃')))
        · exact Or.inr (hcase2 hd₂ (Or.inr h21) (Or.inl hd₃'))
    · have hd₂' : d₂ ≤ 0 := le_of_not_gt hd₂
      by_cases hd₃ : 0 < d₃
      · rcases le_total (t₁ / d₁) (t₃ / d₃) with h13 | h31
        · exact Or.inl (Or.inr (hcase1 hd₁ (Or.inl hd₂') (Or.inr h13)))
        · exact Or.inl (Or.inl (hcase3 hd₃ (Or.inr h31) (Or.inl hd₂')))
      · exact Or.inl (Or.inr (hcase1 hd₁ (Or.inl hd₂') (Or.inl (le_of_not_gt hd₃))))
  · have hd₁' : d₁ ≤ 0 := le_of_not_gt hd₁
    by_cases hd₂ : 0 < d₂
    · by_cases hd₃ : 0 < d₃
      · rcases le_total (t₂ / d₂) (t₃ / d₃) with h23 | h32
        · exact Or.inr (hcase2 hd₂ (Or.inl hd₁') (Or.inr h23))
        · exact Or.inl (Or.inl (hcase3 hd₃ (Or.inl hd₁') (Or.inr h32)))
      · exact Or.inr (hcase2 hd₂ (Or.inl hd₁') (Or.inl (le_of_not_gt hd₃)))
    · have hd₂' : d₂ ≤ 0 := le_of_not_gt hd₂
      have hd₃ : 0 < d₃ := by
        rcases hdpos with h | h | h
        · exact absurd h hd₁
        · exact absurd h hd₂
        · exact h
      exact Or.inl (Or.inl (hcase3 hd₃ (Or.inl hd₁') (Or.inl hd₂')))

private lemma convexHull_triple_subset_zero_pairs (a b c : ℂ) :
    convexHull ℝ ({a, b, c} : Set ℂ) ⊆
      convexHull ℝ ({0, a, b} : Set ℂ) ∪
        convexHull ℝ ({0, b, c} : Set ℂ) ∪
        convexHull ℝ ({0, c, a} : Set ℂ) := by
  intro z hz
  rcases mem_convexHull_triple_iff.mp hz with ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, htsum, rfl⟩
  set D₁ := b.re * c.im - b.im * c.re
  set D₂ := c.re * a.im - c.im * a.re
  set D₃ := a.re * b.im - a.im * b.re
  have hdet : (D₁ : ℂ) * a + (D₂ : ℂ) * b + (D₃ : ℂ) * c = 0 := by
    apply Complex.ext <;> simp [D₁, D₂, D₃] <;> ring
  by_cases hsum_pos : 0 < D₁ + D₂ + D₃
  · have hdpos : 0 < D₁ ∨ 0 < D₂ ∨ 0 < D₃ := by
      by_contra h
      push Not at h
      linarith
    exact convexHull_triple_reduce_pos ht₁ ht₂ ht₃ htsum hdet hsum_pos.le hdpos
  · by_cases hsum_neg : D₁ + D₂ + D₃ < 0
    · have hdet_neg : ((-D₁ : ℝ) : ℂ) * a + ((-D₂ : ℝ) : ℂ) * b + ((-D₃ : ℝ) : ℂ) * c = 0 := by
        push_cast
        linear_combination -hdet
      have hdpos : 0 < -D₁ ∨ 0 < -D₂ ∨ 0 < -D₃ := by
        by_contra h
        push Not at h
        linarith
      exact convexHull_triple_reduce_pos ht₁ ht₂ ht₃ htsum hdet_neg (by linarith) hdpos
    · have hsum0 : D₁ + D₂ + D₃ = 0 := le_antisymm (le_of_not_gt hsum_pos) (le_of_not_gt hsum_neg)
      by_cases hdpos : 0 < D₁ ∨ 0 < D₂ ∨ 0 < D₃
      · exact convexHull_triple_reduce_pos ht₁ ht₂ ht₃ htsum hdet hsum0.ge hdpos
      · push Not at hdpos
        have hD₁ : D₁ = 0 := le_antisymm hdpos.1 (by linarith)
        have hD₂ : D₂ = 0 := le_antisymm hdpos.2.1 (by linarith)
        have hD₃ : D₃ = 0 := le_antisymm hdpos.2.2 (by linarith)
        by_cases ha : a = 0
        · subst ha
          simp only [smul_zero, zero_add]
          exact Or.inl (Or.inr (mem_convexHull_zero_pair_iff.mpr
            ⟨t₂, t₃, ht₂, ht₃, by linarith, rfl⟩))
        · have hr : 0 < a.re ^ 2 + a.im ^ 2 := by
            have hne : a.re ≠ 0 ∨ a.im ≠ 0 := by
              by_contra h
              push Not at h
              exact ha (Complex.ext h.1 h.2)
            rcases hne with hre | him
            · positivity
            · positivity
          set r := a.re ^ 2 + a.im ^ 2
          set l₂ := (a.re * b.re + a.im * b.im) / r
          set l₃ := (a.re * c.re + a.im * c.im) / r
          have hb_eq : b = l₂ • a := by
            apply Complex.ext
            · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, l₂]
              field_simp [hr.ne']
              linear_combination -a.im * hD₃
            · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, l₂]
              field_simp [hr.ne']
              linear_combination a.re * hD₃
          have hc_eq : c = l₃ • a := by
            apply Complex.ext
            · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, l₃]
              field_simp [hr.ne']
              linear_combination a.im * hD₂
            · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, l₃]
              field_simp [hr.ne']
              linear_combination -a.re * hD₂
          set σ := t₁ + t₂ * l₂ + t₃ * l₃
          have hz_eq : t₁ • a + t₂ • b + t₃ • c = σ • a := by
            rw [hb_eq, hc_eq]
            simp only [σ, add_smul, mul_smul]
          rw [hz_eq]
          have htpos : 0 < t₁ ∨ 0 < t₂ ∨ 0 < t₃ := by
            by_contra h
            push Not at h
            linarith
          by_cases hσ : 0 ≤ σ
          · by_cases hσ1 : σ ≤ 1
            · refine Or.inl (Or.inl (mem_convexHull_zero_pair_iff.mpr
                ⟨σ, 0, hσ, le_rfl, by linarith, by simp⟩))
            · push Not at hσ1
              have hmax : σ ≤ l₂ ∨ σ ≤ l₃ := by
                by_contra h
                push Not at h
                have hsumσ : t₁ * σ + t₂ * σ + t₃ * σ = σ := by
                  calc
                    t₁ * σ + t₂ * σ + t₃ * σ = (t₁ + t₂ + t₃) * σ := by ring
                    _ = 1 * σ := by rw [htsum]
                    _ = σ := one_mul σ
                rcases htpos with ht1 | ht2 | ht3
                · have hlt : t₁ * 1 + t₂ * l₂ + t₃ * l₃ < t₁ * σ + t₂ * σ + t₃ * σ := by
                    nlinarith
                  linarith
                · have hlt : t₁ * 1 + t₂ * l₂ + t₃ * l₃ < t₁ * σ + t₂ * σ + t₃ * σ := by
                    nlinarith
                  linarith
                · have hlt : t₁ * 1 + t₂ * l₂ + t₃ * l₃ < t₁ * σ + t₂ * σ + t₃ * σ := by
                    nlinarith
                  linarith
              rcases hmax with hσ2 | hσ3
              · have hl₂ : 0 < l₂ := lt_of_lt_of_le (zero_lt_one.trans hσ1) hσ2
                refine Or.inl (Or.inl (mem_convexHull_zero_pair_iff.mpr
                  ⟨0, σ / l₂, le_rfl, div_nonneg hσ hl₂.le, ?_, ?_⟩))
                · rw [zero_add]
                  exact (div_le_one hl₂).mpr hσ2
                · rw [hb_eq, zero_smul, zero_add, smul_smul, div_mul_cancel₀ _ hl₂.ne']
              · have hl₃ : 0 < l₃ := lt_of_lt_of_le (zero_lt_one.trans hσ1) hσ3
                refine Or.inl (Or.inr (mem_convexHull_zero_pair_iff.mpr
                  ⟨0, σ / l₃, le_rfl, div_nonneg hσ hl₃.le, ?_, ?_⟩))
                · rw [zero_add]
                  exact (div_le_one hl₃).mpr hσ3
                · rw [hc_eq, zero_smul, zero_add, smul_smul, div_mul_cancel₀ _ hl₃.ne']
          · push Not at hσ
            have hmin : l₂ ≤ σ ∨ l₃ ≤ σ := by
              by_contra h
              push Not at h
              have hsumσ : t₁ * σ + t₂ * σ + t₃ * σ = σ := by
                calc
                  t₁ * σ + t₂ * σ + t₃ * σ = (t₁ + t₂ + t₃) * σ := by ring
                  _ = 1 * σ := by rw [htsum]
                  _ = σ := one_mul σ
              rcases htpos with ht1 | ht2 | ht3
              · have hlt : t₁ * σ + t₂ * σ + t₃ * σ < t₁ * 1 + t₂ * l₂ + t₃ * l₃ := by
                  nlinarith
                linarith
              · have hlt : t₁ * σ + t₂ * σ + t₃ * σ < t₁ * 1 + t₂ * l₂ + t₃ * l₃ := by
                  nlinarith
                linarith
              · have hlt : t₁ * σ + t₂ * σ + t₃ * σ < t₁ * 1 + t₂ * l₂ + t₃ * l₃ := by
                  nlinarith
                linarith
            rcases hmin with hσ2 | hσ3
            · have hl₂ : l₂ < 0 := lt_of_le_of_lt hσ2 hσ
              refine Or.inl (Or.inr (mem_convexHull_zero_pair_iff.mpr
                ⟨σ / l₂, 0, div_nonneg_of_nonpos hσ.le hl₂.le, le_rfl, ?_, ?_⟩))
              · rw [add_zero]
                exact (div_le_one_of_neg hl₂).mpr hσ2
              · rw [hb_eq, zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ hl₂.ne]
            · have hl₃ : l₃ < 0 := lt_of_le_of_lt hσ3 hσ
              refine Or.inr (mem_convexHull_zero_pair_iff.mpr
                ⟨σ / l₃, 0, div_nonneg_of_nonpos hσ.le hl₃.le, le_rfl, ?_, ?_⟩)
              · rw [add_zero]
                exact (div_le_one_of_neg hl₃).mpr hσ3
              · rw [hc_eq, zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ hl₃.ne]

/-- The real convex hull of a finite vertex set `V : Finset ℂ` is covered by the union of the
origin-anchored triangles `convexHull ℝ {0, p.1, p.2}` over `p ∈ V ×ˢ V`. -/
theorem convexHull_finset_subset_zero_pairs (V : Finset ℂ) :
    convexHull ℝ (V : Set ℂ) ⊆
      ⋃ p ∈ V ×ˢ V, convexHull ℝ ({0, p.1, p.2} : Set ℂ) := by
  intro z hz
  rw [convexHull_eq_union] at hz
  rcases mem_iUnion.mp hz with ⟨T, hzT⟩
  rcases mem_iUnion.mp hzT with ⟨hTV, hzT⟩
  rcases mem_iUnion.mp hzT with ⟨haff, hzT⟩
  have hcard_le : T.card ≤ 3 := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → ℂ))) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq Complex.finrank_real_complex
    simpa using le_trans h1 (Nat.add_le_add_right h2 1)
  rcases hcard : T.card with _ | _ | _ | _ | k
  · rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, convexHull_empty] at hzT
    exact hzT.elim
  · rcases Finset.card_eq_one.mp hcard with ⟨a, haT⟩
    have haV : a ∈ V := Finset.mem_coe.mp (hTV (by simp [haT]))
    rw [haT, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzT
    rw [hzT]
    refine mem_iUnion.mpr ⟨(a, a), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨haV, haV⟩, ?_⟩⟩
    exact subset_convexHull ℝ _ (by simp)
  · rcases Finset.card_eq_two.mp hcard with ⟨a, b, _, habT⟩
    have haV : a ∈ V := Finset.mem_coe.mp (hTV (by simp [habT]))
    have hbV : b ∈ V := Finset.mem_coe.mp (hTV (by simp [habT]))
    rw [habT, Finset.coe_pair] at hzT
    refine mem_iUnion.mpr ⟨(a, b), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨haV, hbV⟩, ?_⟩⟩
    refine convexHull_mono (fun x hx ↦ ?_) hzT
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, _, _, _, habcT⟩
    have haV : a ∈ V := Finset.mem_coe.mp (hTV (by simp [habcT]))
    have hbV : b ∈ V := Finset.mem_coe.mp (hTV (by simp [habcT]))
    have hcV : c ∈ V := Finset.mem_coe.mp (hTV (by simp [habcT]))
    rw [habcT, Finset.coe_insert, Finset.coe_pair] at hzT
    rcases convexHull_triple_subset_zero_pairs a b c hzT with (hab | hbc) | hca
    · exact mem_iUnion.mpr ⟨(a, b), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨haV, hbV⟩, hab⟩⟩
    · exact mem_iUnion.mpr ⟨(b, c), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hbV, hcV⟩, hbc⟩⟩
    · exact mem_iUnion.mpr ⟨(c, a), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hcV, haV⟩, hca⟩⟩
  · omega

end Papers.arxiv_2409_09553
