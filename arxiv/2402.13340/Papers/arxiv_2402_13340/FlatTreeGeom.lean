module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_13340.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FlatTree Geometry and Outer-Tangent Construction (Section 2)

Core geometric definitions, outer-tangent square point construction, and the unified
tangent-point-in-triangle lemma for the `FlatTree(ℓ, ε, δ)` instance of Section 2
(`main.tex:180-220`) of Steven van den Broek, Wouter Meulemans, and Bettina Speckmann,
*Greedy Monochromatic Island Partitions* (`arXiv:2402.13340`).

## Main definitions

* `Papers.arxiv_2402_13340.SquareIdx`: indices `(top, height, pos)` of opposing binary trees.
* `Papers.arxiv_2402_13340.squareCenter`, `Papers.arxiv_2402_13340.outerTangentSqPt`,
  `Papers.arxiv_2402_13340.flatTreeBlueAt`, `Papers.arxiv_2402_13340.flatTreePoints`,
  `Papers.arxiv_2402_13340.verticalRedIslands`: the `FlatTree(ℓ, ε, δ)` point set and vertical
  red islands `V`.

## Main results

* `Papers.arxiv_2402_13340.outerTangentSqPt_spec`: exact boundary and ray specification of the
  blue outer-tangent square points.
* `Papers.arxiv_2402_13340.outerTangentSqPt_mem_triangle`: for any non-collinear triple of
  centers and sufficiently small `ε`, `δ ≪ ε`, one outer-tangent point lies inside every perturbed
  triangle.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### FlatTree Geometry and Construction -/

/-- Node index in the two opposing binary trees of height `ℓ`: `top = true` denotes the top tree
(`P^+_{i, j}`), `top = false` denotes the bottom tree (`P^-_{i, j}` mirrored over the `x`-axis). -/
@[ext] structure SquareIdx (ℓ : ℕ) where
  /-- `true` for the top tree (`+`), `false` for the bottom tree (`-`). -/
  top : Bool
  /-- Tree height `i ∈ {0, ..., ℓ - 1}`. -/
  height : Fin ℓ
  /-- Horizontal index `j ∈ {0, ..., 2^(ℓ - 1 - i) - 1}`. -/
  pos : Fin (2 ^ (ℓ - 1 - height.val))
  deriving DecidableEq

/-- Equivalence between `SquareIdx ℓ` and a sigma-product type, giving `Fintype`. -/
def squareIdxEquiv (ℓ : ℕ) :
    SquareIdx ℓ ≃ Bool × Σ i : Fin ℓ, Fin (2 ^ (ℓ - 1 - i.val)) where
  toFun s := (s.top, ⟨s.height, s.pos⟩)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSquareIdx (ℓ : ℕ) : Fintype (SquareIdx ℓ) :=
  Fintype.ofEquiv _ (squareIdxEquiv ℓ).symm

/-- Integer `x`-coordinate `2^i + j * 2^(i+1) = 2^i * (2j + 1)` of square `(i, j)`. -/
@[expose] def xCoord (i j : ℕ) : ℕ :=
  2 ^ i + j * 2 ^ (i + 1)

theorem xCoord_eq (i j : ℕ) : xCoord i j = 2 ^ i + j * 2 ^ (i + 1) := rfl

/-- Positive `y`-coordinate `5/2 - 2^(1 - i)` of a top-tree square at height `i`. -/
@[expose] noncomputable def yHeight (i : ℕ) : ℝ :=
  5 / 2 - 2 / (2 : ℝ) ^ i

theorem yHeight_eq (i : ℕ) : yHeight i = 5 / 2 - 2 / (2 : ℝ) ^ i := rfl

/-- Number of red points `r_i = 2^(i + 6)` at height `i` (`main.tex:155, 191`). -/
@[expose] def redCount (i : ℕ) : ℕ :=
  2 ^ (i + 6)

theorem redCount_eq (i : ℕ) : redCount i = 2 ^ (i + 6) := rfl

/-- Center `P^±_{i, j}` of a purple square (`main.tex:184-189`, mirrored over the `x`-axis). -/
noncomputable def squareCenter {ℓ : ℕ} (s : SquareIdx ℓ) : Point :=
  pt (xCoord s.height.val s.pos.val : ℝ)
    (if s.top then yHeight s.height.val else - yHeight s.height.val)

/-- 2D determinant (signed cross product) `a₀ b₁ - a₁ b₀`. -/
@[expose] def det2 (a b : Point) : ℝ :=
  a 0 * b 1 - a 1 * b 0

theorem det2_apply (a b : Point) : det2 a b = a 0 * b 1 - a 1 * b 0 := rfl

private lemma det2_self (a : Point) : det2 a a = 0 := by
  simp [det2]; ring

private lemma det2_anticomm (a b : Point) : det2 a b = - det2 b a := by
  simp [det2]; ring

private lemma det2_add_left (a b c : Point) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring

private lemma det2_add_right (a b c : Point) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring

private lemma det2_sub_left (a b c : Point) : det2 (a - b) c = det2 a c - det2 b c := by
  simp [det2]; ring

private lemma det2_sub_right (a b c : Point) : det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2]; ring

private lemma det2_smul_left (t : ℝ) (a b : Point) : det2 (t • a) b = t * det2 a b := by
  simp [det2]; ring

private lemma det2_smul_right (t : ℝ) (a b : Point) : det2 a (t • b) = t * det2 a b := by
  simp [det2]; ring

private lemma abs_det2_le (a b : Point) : |det2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : (det2 a b) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have ha : ‖a‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have hb : ‖b‖ ^ 2 = (b 0) ^ 2 + (b 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    rw [ha, hb]
    simp only [det2]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1)]
  have hnonneg : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [sq_abs (det2 a b), abs_nonneg (det2 a b), mul_pow ‖a‖ ‖b‖ 2]

/-- Cramer's rule triangle membership test: if the three oriented edge determinants of `b` with
respect to `(p₁, p₂, p₃)` are nonnegative and their sum `det2 (p₂ - p₁) (p₃ - p₁)` is positive,
then `b ∈ convexHull ℝ {p₁, p₂, p₃}`. -/
private lemma mem_convexHull_triangle_of_det2_nonneg {p₁ p₂ p₃ b : Point}
    (h1 : 0 ≤ det2 (p₃ - p₂) (b - p₂))
    (h2 : 0 ≤ det2 (b - p₁) (p₃ - p₁))
    (h3 : 0 ≤ det2 (p₂ - p₁) (b - p₁))
    (hD : 0 < det2 (p₂ - p₁) (p₃ - p₁)) :
    b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
  let D := det2 (p₂ - p₁) (p₃ - p₁)
  let w₁ := det2 (p₃ - p₂) (b - p₂) / D
  let w₂ := det2 (b - p₁) (p₃ - p₁) / D
  let w₃ := det2 (p₂ - p₁) (b - p₁) / D
  have hw₁ : 0 ≤ w₁ := div_nonneg h1 hD.le
  have hw₂ : 0 ≤ w₂ := div_nonneg h2 hD.le
  have hw₃ : 0 ≤ w₃ := div_nonneg h3 hD.le
  have hsum_num :
      det2 (p₃ - p₂) (b - p₂) + det2 (b - p₁) (p₃ - p₁) + det2 (p₂ - p₁) (b - p₁) = D := by
    simp only [D, det2, PiLp.sub_apply]; ring
  have hsum : w₁ + w₂ + w₃ = 1 := by
    simp only [w₁, w₂, w₃]
    rw [← add_div, ← add_div, hsum_num, div_self hD.ne']
  have hb_eq : b = w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
    ext c
    fin_cases c
    · change b 0 = (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        eq_div_iff hD.ne']
      simp only [det2, PiLp.sub_apply]; ring
    · change b 1 = (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        eq_div_iff hD.ne']
      simp only [det2, PiLp.sub_apply]; ring
  rw [hb_eq]
  have hp₁ : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hp₂ : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hp₃ : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := subset_convexHull ℝ _ (by simp)
  by_cases h12 : w₁ + w₂ = 0
  · have hw₁0 : w₁ = 0 := by linarith
    have hw₂0 : w₂ = 0 := by linarith
    have hw₃1 : w₃ = 1 := by linarith
    simpa [hw₁0, hw₂0, hw₃1] using hp₃
  · have h12pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    let q := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
    have hq : q ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) :=
      (convex_convexHull ℝ _) hp₁ hp₂ (div_nonneg hw₁ h12pos.le) (div_nonneg hw₂ h12pos.le)
        (by rw [← add_div, div_self h12pos.ne'])
    have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = (w₁ + w₂) • q + w₃ • p₃ := by
      simp only [q, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ h12pos.ne', mul_div_cancel₀ _ h12pos.ne']
    rw [hcomb]
    exact (convex_convexHull ℝ _) hq hp₃ h12pos.le hw₃ (by linarith)

/-- Exact intersection of the outer common tangent ray (side `σ ∈ {+1, -1}`) of the balls
`B_{δ/2}(c₁)` and `B_{δ/2}(c₂)` with the boundary of the closed square `Q̄_ε(c₁)` facing `c₂`
(`main.tex:201-203`). -/
noncomputable def outerTangentSqPt (ε δ : ℝ) (c₁ c₂ : Point) (σ : Bool) : Point :=
  let v := c₂ - c₁
  let L := ‖v‖
  let u := (1 / L) • v
  let sgn : ℝ := if σ then 1 else -1
  let n := pt (- u 1) (u 0)
  let d₀ := sgn * (δ / 2) * n 0
  let d₁ := sgn * (δ / 2) * n 1
  let t₀ := if u 0 > 0 then (ε / 2 - d₀) / u 0
            else if u 0 < 0 then (ε / 2 + d₀) / (- u 0)
            else ε + δ
  let t₁ := if u 1 > 0 then (ε / 2 - d₁) / u 1
            else if u 1 < 0 then (ε / 2 + d₁) / (- u 1)
            else ε + δ
  let t := min t₀ t₁
  c₁ + (sgn * (δ / 2)) • n + t • u

theorem outerTangentSqPt_spec {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {c₁ c₂ : Point} (hne : c₁ ≠ c₂) (σ : Bool) :
    let v := c₂ - c₁
    let u := (1 / ‖v‖) • v
    let sgn : ℝ := if σ then 1 else -1
    let n := pt (- u 1) (u 0)
    let b := outerTangentSqPt ε δ c₁ c₂ σ
    ∃ t : ℝ,
      b = c₁ + (sgn * (δ / 2)) • n + t • u ∧
      (ε - δ) / 2 ≤ t ∧ t ≤ ε + δ ∧
      |b 0 - c₁ 0| ≤ ε / 2 ∧ |b 1 - c₁ 1| ≤ ε / 2 ∧
      max |b 0 - c₁ 0| |b 1 - c₁ 1| = ε / 2 := by
  intro v u sgn n b
  have hL : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hu_norm : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have hnorm1 : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]
      field_simp [hL.ne']
    have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith
  have hu0_le : |u 0| ≤ 1 := by nlinarith [sq_abs (u 0), sq_nonneg (u 1)]
  have hu1_le : |u 1| ≤ 1 := by nlinarith [sq_abs (u 1), sq_nonneg (u 0)]
  have hsgn_abs : |sgn| = 1 := by cases σ <;> simp [sgn]
  let d₀ := sgn * (δ / 2) * n 0
  let d₁ := sgn * (δ / 2) * n 1
  have hd₀ : |d₀| ≤ δ / 2 := by
    simp only [d₀, n, pt_zero, abs_mul, abs_neg, hsgn_abs, one_mul, abs_of_pos (half_pos hδ)]
    nlinarith [abs_nonneg (u 1)]
  have hd₁ : |d₁| ≤ δ / 2 := by
    simp only [d₁, n, pt_one, abs_mul, hsgn_abs, one_mul, abs_of_pos (half_pos hδ)]
    nlinarith [abs_nonneg (u 0)]
  let t₀ := if u 0 > 0 then (ε / 2 - d₀) / u 0
            else if u 0 < 0 then (ε / 2 + d₀) / (- u 0)
            else ε + δ
  let t₁ := if u 1 > 0 then (ε / 2 - d₁) / u 1
            else if u 1 < 0 then (ε / 2 + d₁) / (- u 1)
            else ε + δ
  have hb_def : b = c₁ + (sgn * (δ / 2)) • n + min t₀ t₁ • u := rfl
  have hdiff0 : b 0 - c₁ 0 = d₀ + min t₀ t₁ * u 0 := by
    rw [hb_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d₀]
    ring
  have hdiff1 : b 1 - c₁ 1 = d₁ + min t₀ t₁ * u 1 := by
    rw [hb_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d₁]
    ring
  have ht_lo : (ε - δ) / 2 ≤ min t₀ t₁ := by
    apply le_min
    · by_cases hpos : u 0 > 0
      · simp only [t₀, hpos, ↓reduceIte]
        rw [le_div_iff₀ hpos]
        have hu0_le1 : u 0 ≤ 1 := (le_abs_self _).trans hu0_le
        have hd₀_le : d₀ ≤ δ / 2 := (le_abs_self _).trans hd₀
        nlinarith
      · by_cases hneg : u 0 < 0
        · simp only [t₀, hpos, hneg, ↓reduceIte]
          rw [le_div_iff₀ (by linarith)]
          have hu0_ge : -1 ≤ u 0 := by linarith [(neg_le_abs (u 0)).trans hu0_le]
          have hd₀_ge : -(δ / 2) ≤ d₀ := by linarith [(neg_le_abs d₀).trans hd₀]
          nlinarith
        · simp only [t₀, hpos, hneg, ↓reduceIte]; linarith
    · by_cases hpos : u 1 > 0
      · simp only [t₁, hpos, ↓reduceIte]
        rw [le_div_iff₀ hpos]
        have hu1_le1 : u 1 ≤ 1 := (le_abs_self _).trans hu1_le
        have hd₁_le : d₁ ≤ δ / 2 := (le_abs_self _).trans hd₁
        nlinarith
      · by_cases hneg : u 1 < 0
        · simp only [t₁, hpos, hneg, ↓reduceIte]
          rw [le_div_iff₀ (by linarith)]
          have hu1_ge : -1 ≤ u 1 := by linarith [(neg_le_abs (u 1)).trans hu1_le]
          have hd₁_ge : -(δ / 2) ≤ d₁ := by linarith [(neg_le_abs d₁).trans hd₁]
          nlinarith
        · simp only [t₁, hpos, hneg, ↓reduceIte]; linarith
  have ht_nonneg : 0 ≤ min t₀ t₁ := by linarith
  have hle0 : |b 0 - c₁ 0| ≤ ε / 2 := by
    rw [hdiff0, abs_le]
    have hd₀_bounds := abs_le.mp hd₀
    by_cases hp : u 0 > 0
    · have ht₀_eq : t₀ = (ε / 2 - d₀) / u 0 := by simp [t₀, hp]
      have h1 : min t₀ t₁ * u 0 ≤ ε / 2 - d₀ :=
        (le_div_iff₀ hp).mp (ht₀_eq ▸ min_le_left t₀ t₁)
      exact ⟨by nlinarith only [ht_nonneg, hp, hd₀_bounds.1, hδε], by linarith only [h1]⟩
    · by_cases hn : u 0 < 0
      · have ht₀_eq : t₀ = (ε / 2 + d₀) / (- u 0) := by simp [t₀, hp, hn]
        have h1 : min t₀ t₁ * (- u 0) ≤ ε / 2 + d₀ :=
          (le_div_iff₀ (by linarith only [hn])).mp (ht₀_eq ▸ min_le_left t₀ t₁)
        exact ⟨by linarith only [h1], by nlinarith only [ht_nonneg, hn, hd₀_bounds.2, hδε]⟩
      · have h0 : u 0 = 0 := by linarith only [hp, hn]
        rw [h0, mul_zero, add_zero]
        exact ⟨by linarith only [hd₀_bounds.1, hδε], by linarith only [hd₀_bounds.2, hδε]⟩
  have hle1 : |b 1 - c₁ 1| ≤ ε / 2 := by
    rw [hdiff1, abs_le]
    have hd₁_bounds := abs_le.mp hd₁
    by_cases hp : u 1 > 0
    · have ht₁_eq : t₁ = (ε / 2 - d₁) / u 1 := by simp [t₁, hp]
      have h1 : min t₀ t₁ * u 1 ≤ ε / 2 - d₁ :=
        (le_div_iff₀ hp).mp (ht₁_eq ▸ min_le_right t₀ t₁)
      exact ⟨by nlinarith only [ht_nonneg, hp, hd₁_bounds.1, hδε], by linarith only [h1]⟩
    · by_cases hn : u 1 < 0
      · have ht₁_eq : t₁ = (ε / 2 + d₁) / (- u 1) := by simp [t₁, hp, hn]
        have h1 : min t₀ t₁ * (- u 1) ≤ ε / 2 + d₁ :=
          (le_div_iff₀ (by linarith only [hn])).mp (ht₁_eq ▸ min_le_right t₀ t₁)
        exact ⟨by linarith only [h1], by nlinarith only [ht_nonneg, hn, hd₁_bounds.2, hδε]⟩
      · have h0 : u 1 = 0 := by linarith only [hp, hn]
        rw [h0, mul_zero, add_zero]
        exact ⟨by linarith only [hd₁_bounds.1, hδε], by linarith only [hd₁_bounds.2, hδε]⟩
  have hmin_lt : min t₀ t₁ < ε + δ := by
    have hbig : (3 / 5 : ℝ) ≤ |u 0| ∨ (3 / 5 : ℝ) ≤ |u 1| := by
      by_contra h
      push Not at h
      have h0 : (u 0) ^ 2 < 9 / 25 := by nlinarith only [h.1, sq_abs (u 0), abs_nonneg (u 0)]
      have h1 : (u 1) ^ 2 < 9 / 25 := by nlinarith only [h.2, sq_abs (u 1), abs_nonneg (u 1)]
      linarith only [h0, h1, hu_norm]
    rcases hbig with h0 | h1
    · refine lt_of_le_of_lt (min_le_left _ _) ?_
      have hu0_ne : u 0 ≠ 0 := fun h ↦ by rw [h, abs_zero] at h0; linarith only [h0]
      rcases lt_or_gt_of_ne hu0_ne with hneg | hpos
      · simp only [t₀, show ¬ u 0 > 0 by linarith only [hneg], hneg, ↓reduceIte]
        rw [div_lt_iff₀ (by linarith only [hneg])]
        have ha : 3 / 5 ≤ -u 0 := by rwa [abs_of_neg hneg] at h0
        have hb : d₀ ≤ δ / 2 := (le_abs_self _).trans hd₀
        nlinarith only [ha, hb, hδ, hδε]
      · simp only [t₀, hpos, ↓reduceIte]
        rw [div_lt_iff₀ hpos]
        have ha : 3 / 5 ≤ u 0 := by rwa [abs_of_pos hpos] at h0
        have hb : -(δ / 2) ≤ d₀ := by linarith only [(neg_le_abs d₀).trans hd₀]
        nlinarith only [ha, hb, hδ, hδε]
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      have hu1_ne : u 1 ≠ 0 := fun h ↦ by rw [h, abs_zero] at h1; linarith only [h1]
      rcases lt_or_gt_of_ne hu1_ne with hneg | hpos
      · simp only [t₁, show ¬ u 1 > 0 by linarith only [hneg], hneg, ↓reduceIte]
        rw [div_lt_iff₀ (by linarith only [hneg])]
        have ha : 3 / 5 ≤ -u 1 := by rwa [abs_of_neg hneg] at h1
        have hb : d₁ ≤ δ / 2 := (le_abs_self _).trans hd₁
        nlinarith only [ha, hb, hδ, hδε]
      · simp only [t₁, hpos, ↓reduceIte]
        rw [div_lt_iff₀ hpos]
        have ha : 3 / 5 ≤ u 1 := by rwa [abs_of_pos hpos] at h1
        have hb : -(δ / 2) ≤ d₁ := by linarith only [(neg_le_abs d₁).trans hd₁]
        nlinarith only [ha, hb, hδ, hδε]
  refine ⟨min t₀ t₁, hb_def, ht_lo, hmin_lt.le, hle0, hle1, ?_⟩
  apply le_antisymm (max_le hle0 hle1)
  rcases le_total t₀ t₁ with h01 | h10
  · rw [min_eq_left h01] at hdiff0 hmin_lt
    have hu0_ne : u 0 ≠ 0 := by
      intro h0; simp [t₀, h0] at hmin_lt
    apply le_max_of_le_left
    rcases lt_or_gt_of_ne hu0_ne with hn | hp
    · have : b 0 - c₁ 0 = -(ε / 2) := by
        rw [hdiff0]; simp only [t₀, show ¬ u 0 > 0 by linarith, hn, ↓reduceIte]
        field_simp [show -u 0 ≠ 0 by linarith]; ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
    · have : b 0 - c₁ 0 = ε / 2 := by
        rw [hdiff0]; simp only [t₀, hp, ↓reduceIte]
        field_simp [hp.ne']; ring
      rw [this, abs_of_pos (by linarith)]
  · rw [min_eq_right h10] at hdiff1 hmin_lt
    have hu1_ne : u 1 ≠ 0 := by
      intro h1; simp [t₁, h1] at hmin_lt
    apply le_max_of_le_right
    rcases lt_or_gt_of_ne hu1_ne with hn | hp
    · have : b 1 - c₁ 1 = -(ε / 2) := by
        rw [hdiff1]; simp only [t₁, show ¬ u 1 > 0 by linarith, hn, ↓reduceIte]
        field_simp [show -u 1 ≠ 0 by linarith]; ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
    · have : b 1 - c₁ 1 = ε / 2 := by
        rw [hdiff1]; simp only [t₁, hp, ↓reduceIte]
        field_simp [hp.ne']; ring
      rw [this, abs_of_pos (by linarith)]

/-- **Unified Tangent-Point-in-Triangle Lemma**: For any three non-collinear centers `c₁, c₂, c₃`,
there exists a side `σ : Bool` such that for sufficiently small `ε` and sufficiently small `δ ≪ ε`,
for any points `p₁ ∈ B_{δ/2}(c₁)`, `p₂ ∈ B_{δ/2}(c₂)`, `p₃ ∈ B_{δ/2}(c₃)`, the blue outer-tangent
point `outerTangentSqPt ε δ c₁ c₂ σ` lies in `convexHull ℝ {p₁, p₂, p₃}`. -/
theorem outerTangentSqPt_mem_triangle {c₁ c₂ c₃ : Point}
    (hnc : det2 (c₂ - c₁) (c₃ - c₁) ≠ 0) :
    ∃ (σ : Bool) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < ε ∧
          ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            ∀ p₁ p₂ p₃ : Point,
              dist p₁ c₁ < δ / 2 → dist p₂ c₂ < δ / 2 → dist p₃ c₃ < δ / 2 →
                outerTangentSqPt ε δ c₁ c₂ σ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
  let v := c₂ - c₁
  have hv_ne : v ≠ 0 := by intro h; apply hnc; simp [v, h, det2]
  have hL : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hc12 : c₁ ≠ c₂ := fun h ↦ hv_ne (sub_eq_zero.mpr h.symm)
  let D₀ := det2 (c₂ - c₁) (c₃ - c₁)
  let σ : Bool := decide (0 < D₀)
  let sgn : ℝ := if σ then 1 else -1
  have hsgnD : 0 < sgn * D₀ := by
    by_cases hpos : 0 < D₀
    · simp [σ, sgn, hpos]
    · have hneg : D₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hnc
      simp only [σ, sgn, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      linarith
  let M : ℝ := ‖c₂ - c₁‖ + ‖c₃ - c₁‖ + ‖c₃ - c₂‖ + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ ‖c₂ - c₁‖ := norm_nonneg _
    have : 0 ≤ ‖c₃ - c₁‖ := norm_nonneg _
    have : 0 ≤ ‖c₃ - c₂‖ := norm_nonneg _
    linarith
  let ε₀ : ℝ := min (‖v‖ / 8) ((sgn * D₀) / (16 * M))
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨σ, ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
  let h_alt : ℝ := (sgn * D₀) / ‖v‖
  have hh_alt : 0 < h_alt := div_pos hsgnD hL
  let δ₀ : ℝ := min (ε / 4) ((ε * h_alt) / (32 * M))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀_lt : δ₀ < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ₀, hδ₀, hδ₀_lt, fun δ hδ hδ_lt p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ ?_⟩
  have hδε : δ < ε := hδ_lt.trans hδ₀_lt
  have hε_L : ε < ‖v‖ / 8 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_D : ε < (sgn * D₀) / (16 * M) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hδ_ε4 : δ < ε / 4 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_alt : δ < (ε * h_alt) / (32 * M) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  let u := (1 / ‖v‖) • v
  let n := pt (- u 1) (u 0)
  let b := outerTangentSqPt ε δ c₁ c₂ σ
  obtain ⟨t, hb_eq, ht_lo, ht_hi, _, _, _⟩ := outerTangentSqPt_spec hδ hδε hc12 σ
  -- Unit vector identities for `u` and `n`.
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]
    field_simp [hL.ne']
  have hn_norm : ‖n‖ = 1 := by
    have hsq1 : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have hsq2 : ‖n‖ ^ 2 = (u 1) ^ 2 + (u 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [n, Fin.sum_univ_two, Real.norm_eq_abs]
    nlinarith [norm_nonneg n]
  have hdet_un : det2 u n = 1 := by
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
      nlinarith only [hu_norm, h1]
    simp only [det2, n, pt_zero, pt_one]; linarith
  have hsgn_sq : sgn * sgn = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_abs_top : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hdet_uc3 : sgn * det2 u (c₃ - c₁) = h_alt := by
    simp only [u, det2_smul_left, h_alt, D₀, v]
    ring
  -- Perturbation vectors `e₁ = p₁ - c₁`, `e₂ = p₂ - c₂`, `e₃ = p₃ - c₃`, each with norm `< δ / 2`.
  let e₁ := p₁ - c₁
  let e₂ := p₂ - c₂
  let e₃ := p₃ - c₃
  have he₁ : ‖e₁‖ < δ / 2 := by simpa [e₁, dist_eq_norm] using hp₁
  have he₂ : ‖e₂‖ < δ / 2 := by simpa [e₂, dist_eq_norm] using hp₂
  have he₃ : ‖e₃‖ < δ / 2 := by simpa [e₃, dist_eq_norm] using hp₃
  -- Component bounds along `u` and `n`: `|⟪e, u⟫| < δ/2` and `|⟪e, n⟫| < δ/2`.
  -- Notice `det2 u x = u 0 * x 1 - u 1 * x 0 = ⟪x, n⟫` and `det2 x n = x 0 * u 0 + x 1 * u 1 = ⟪x,
  -- u⟫`.
  have hcoord : ∀ x : Point, x = (det2 x n) • u + (det2 u x) • n := by
    intro x
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
      nlinarith only [hu_norm, h1]
    ext i
    fin_cases i
    · change x 0 = ((det2 x n) • u + (det2 u x) • n) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2, n, pt_zero, pt_one]
      linear_combination -(x 0) * hsq
    · change x 1 = ((det2 x n) • u + (det2 u x) • n) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2, n, pt_zero, pt_one]
      linear_combination -(x 1) * hsq
  -- (1) Check `sgn * det2 (p₂ - p₁) (b - p₁) > 0` via the exact segment interpolation argument.
  have hw3 : 0 < sgn * det2 (p₂ - p₁) (b - p₁) := by
    have he1_u : |det2 e₁ n| < δ / 2 := by
      calc |det2 e₁ n| ≤ ‖e₁‖ * ‖n‖ := abs_det2_le e₁ n
        _ = ‖e₁‖ := by rw [hn_norm, mul_one]
        _ < δ / 2 := he₁
    have he2_u : |det2 e₂ n| < δ / 2 := by
      calc |det2 e₂ n| ≤ ‖e₂‖ * ‖n‖ := abs_det2_le e₂ n
        _ = ‖e₂‖ := by rw [hn_norm, mul_one]
        _ < δ / 2 := he₂
    have he1_n : |det2 u e₁| < δ / 2 := by
      calc |det2 u e₁| ≤ ‖u‖ * ‖e₁‖ := abs_det2_le u e₁
        _ = ‖e₁‖ := by rw [hu_norm, one_mul]
        _ < δ / 2 := he₁
    have he2_n : |det2 u e₂| < δ / 2 := by
      calc |det2 u e₂| ≤ ‖u‖ * ‖e₂‖ := abs_det2_le u e₂
        _ = ‖e₂‖ := by rw [hu_norm, one_mul]
        _ < δ / 2 := he₂
    -- `p₂ - p₁ = (L + det2 e₂ n - det2 e₁ n) • u + (det2 u e₂ - det2 u e₁) • n`
    -- `b - p₁ = (t - det2 e₁ n) • u + (sgn * (δ / 2) - det2 u e₁) • n`
    have hp12_u : det2 (p₂ - p₁) n = ‖v‖ + det2 e₂ n - det2 e₁ n := by
      have h1 : p₂ - p₁ = v + e₂ - e₁ := by simp [v, e₁, e₂]
      have hv_n : det2 v n = ‖v‖ := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hL.ne']
        conv_lhs => rw [hv_eq]
        rw [det2_smul_left, hdet_un, mul_one]
      rw [h1, det2_sub_left, det2_add_left, hv_n]
    have hp12_n : det2 u (p₂ - p₁) = det2 u e₂ - det2 u e₁ := by
      have h1 : p₂ - p₁ = v + e₂ - e₁ := by simp [v, e₁, e₂]
      have huv : det2 u v = 0 := by
        simp [u, det2_smul_left, det2_self]
      rw [h1, det2_sub_right, det2_add_right, huv, zero_add]
    have hb_eq' : b = c₁ + (sgn * (δ / 2)) • n + t • u := hb_eq
    have hbp1_u : det2 (b - p₁) n = t - det2 e₁ n := by
      have h1 : b - p₁ = (sgn * (δ / 2)) • n + t • u - e₁ := by rw [hb_eq']; simp [e₁]; abel
      rw [h1, det2_sub_left, det2_add_left, det2_smul_left, det2_self, mul_zero, zero_add,
        det2_smul_left, hdet_un, mul_one]
    have hbp1_n : det2 u (b - p₁) = sgn * (δ / 2) - det2 u e₁ := by
      have h1 : b - p₁ = (sgn * (δ / 2)) • n + t • u - e₁ := by rw [hb_eq']; simp [e₁]; abel
      rw [h1, det2_sub_right, det2_add_right, det2_smul_right, hdet_un, mul_one,
        det2_smul_right, det2_self, mul_zero, add_zero]
    -- Expand `det2 (p₂ - p₁) (b - p₁)` in the orthonormal basis `{u, n}`.
    have hdet_exp : det2 (p₂ - p₁) (b - p₁) =
        det2 (p₂ - p₁) n * det2 u (b - p₁) - det2 u (p₂ - p₁) * det2 (b - p₁) n := by
      have hA := hcoord (p₂ - p₁)
      have hB := hcoord (b - p₁)
      conv_lhs => rw [hA, hB]
      simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right, det2_self,
        det2_anticomm n u, hdet_un]
      ring
    rw [hdet_exp, hp12_u, hp12_n, hbp1_u, hbp1_n]
    have hrew :
        sgn * ((‖v‖ + det2 e₂ n - det2 e₁ n) * (sgn * (δ / 2) - det2 u e₁) -
          (det2 u e₂ - det2 u e₁) * (t - det2 e₁ n)) =
        (‖v‖ + det2 e₂ n - t) * (δ / 2 - sgn * det2 u e₁) +
        (t - det2 e₁ n) * (δ / 2 - sgn * det2 u e₂) := by
      linear_combination (δ / 2 * (‖v‖ + det2 e₂ n - det2 e₁ n)) * hsgn_sq
    rw [hrew]
    have ha1 : 0 < ‖v‖ + det2 e₂ n - t := by
      have h1 := (abs_lt.mp he2_u).1
      linarith only [h1, ht_hi, hε_L, hδ_ε4, hε]
    have ha2 : 0 < δ / 2 - sgn * det2 u e₁ := by
      have h1 := abs_lt.mp he1_n
      simp only [sgn]; split_ifs <;> linarith only [h1.1, h1.2]
    have hb1 : 0 < t - det2 e₁ n := by
      have h1 := (abs_lt.mp he1_u).2
      linarith only [h1, ht_lo, hδ_ε4, hδ]
    have hb2 : 0 < δ / 2 - sgn * det2 u e₂ := by
      have h2 := abs_lt.mp he2_n
      simp only [sgn]; split_ifs <;> linarith only [h2.1, h2.2]
    nlinarith only [ha1, ha2, hb1, hb2]
  -- (2) Check `sgn * det2 (b - p₁) (p₃ - p₁) > 0`.
  have hw2 : 0 < sgn * det2 (b - p₁) (p₃ - p₁) := by
    have hb_eq' : b = c₁ + (sgn * (δ / 2)) • n + t • u := hb_eq
    let r₁ := (sgn * (δ / 2)) • n - e₁
    let r₃ := e₃ - e₁
    have hbp1 : b - p₁ = t • u + r₁ := by rw [hb_eq']; simp [r₁, e₁]; abel
    have hp31 : p₃ - p₁ = (c₃ - c₁) + r₃ := by simp [r₃, e₁, e₃]; abel
    have hr₁ : ‖r₁‖ ≤ δ := by
      calc ‖r₁‖ ≤ ‖(sgn * (δ / 2)) • n‖ + ‖e₁‖ := norm_sub_le _ _
        _ = |sgn * (δ / 2)| * ‖n‖ + ‖e₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ δ / 2 + δ / 2 := by
            rw [hn_norm, mul_one, abs_mul, hsgn_abs_top, one_mul,
              abs_of_pos (half_pos hδ)]
            linarith only [he₁]
        _ = δ := by ring
    have hr₃ : ‖r₃‖ ≤ δ := by
      calc ‖r₃‖ ≤ ‖e₃‖ + ‖e₁‖ := norm_sub_le _ _
        _ ≤ δ / 2 + δ / 2 := by linarith only [he₁, he₃]
        _ = δ := by ring
    have hexp : det2 (b - p₁) (p₃ - p₁) =
        t * det2 u (c₃ - c₁) + t * det2 u r₃ + det2 r₁ (c₃ - c₁) + det2 r₁ r₃ := by
      simp only [hbp1, hp31, det2_add_left, det2_add_right, det2_smul_left]
      ring
    have herr1 : |t * det2 u r₃| ≤ (ε + δ) * δ := by
      rw [abs_mul, abs_of_nonneg (by linarith only [ht_lo, hδε])]
      have h1 : |det2 u r₃| ≤ δ := by
        calc |det2 u r₃| ≤ ‖u‖ * ‖r₃‖ := abs_det2_le u r₃
          _ = ‖r₃‖ := by rw [hu_norm, one_mul]
          _ ≤ δ := hr₃
      exact mul_le_mul ht_hi h1 (abs_nonneg _) (by linarith only [hε, hδ])
    have herr2 : |det2 r₁ (c₃ - c₁)| ≤ δ * ‖c₃ - c₁‖ :=
      (abs_det2_le r₁ (c₃ - c₁)).trans (mul_le_mul_of_nonneg_right hr₁ (norm_nonneg _))
    have herr3 : |det2 r₁ r₃| ≤ δ * δ :=
      (abs_det2_le r₁ r₃).trans (mul_le_mul hr₁ hr₃ (norm_nonneg _) hδ.le)
    have hmain : sgn * (t * det2 u (c₃ - c₁)) = t * h_alt := by
      rw [← mul_assoc, mul_comm sgn t, mul_assoc, hdet_uc3]
    have herr_tot : |sgn * (t * det2 u r₃ + det2 r₁ (c₃ - c₁) + det2 r₁ r₃)| ≤ 4 * δ * M := by
      rw [abs_mul, hsgn_abs_top, one_mul]
      have htri : |t * det2 u r₃ + det2 r₁ (c₃ - c₁) + det2 r₁ r₃| ≤
          |t * det2 u r₃| + |det2 r₁ (c₃ - c₁)| + |det2 r₁ r₃| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hε_le_M : ε + δ ≤ M := by
        have h1 : ‖v‖ ≤ M := by
          have : 0 ≤ ‖c₃ - c₁‖ := norm_nonneg _
          have : 0 ≤ ‖c₃ - c₂‖ := norm_nonneg _
          linarith only [this, ‹0 ≤ ‖c₃ - c₁‖›]
        linarith only [hε_L, hδ_ε4, h1, hε]
      have hδ_le_M : δ ≤ M := by linarith only [hε_le_M, hε]
      have hc3_le_M : ‖c₃ - c₁‖ ≤ M := by
        have h1 : 0 ≤ ‖c₂ - c₁‖ := norm_nonneg _
        have h2 : 0 ≤ ‖c₃ - c₂‖ := norm_nonneg _
        linarith only [h1, h2]
      nlinarith only [htri, herr1, herr2, herr3, hε_le_M, hδ_le_M, hc3_le_M, hδ, hM]
    have h1 := (abs_le.mp herr_tot).1
    have hmain_lb : (ε / 4) * h_alt ≤ t * h_alt := by nlinarith only [ht_lo, hδ_ε4, hh_alt, hε]
    have h4δM : 4 * δ * M < (ε / 4) * h_alt := by
      have h32 : δ * (32 * M) < ε * h_alt := (lt_div_iff₀ (by positivity)).mp hδ_alt
      have h32' : 32 * (δ * M) = δ * (32 * M) := by ring
      have h4' : 4 * δ * M = 4 * (δ * M) := by ring
      have hδM : 0 < δ * M := mul_pos hδ (by linarith only [hM])
      linarith only [h32, h32', h4', hδM]
    rw [hexp]
    have hdist : sgn * (t * det2 u (c₃ - c₁) + t * det2 u r₃ + det2 r₁ (c₃ - c₁) + det2 r₁ r₃) =
        sgn * (t * det2 u (c₃ - c₁)) + sgn * (t * det2 u r₃ + det2 r₁ (c₃ - c₁) + det2 r₁ r₃) := by
      ring
    rw [hdist, hmain]
    linarith only [h1, hmain_lb, h4δM]
  -- (3) Check `sgn * det2 (p₃ - p₂) (b - p₂) > 0`.
  have hw1 : 0 < sgn * det2 (p₃ - p₂) (b - p₂) := by
    let d_b := (sgn * (δ / 2)) • n + t • u - e₂
    let d_32 := e₃ - e₂
    have hdb : ‖d_b‖ ≤ ε + 2 * δ := by
      calc ‖d_b‖ ≤ ‖(sgn * (δ / 2)) • n + t • u‖ + ‖e₂‖ := norm_sub_le _ _
        _ ≤ ‖(sgn * (δ / 2)) • n‖ + ‖t • u‖ + ‖e₂‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ δ / 2 + (ε + δ) + δ / 2 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn_norm, hu_norm,
              mul_one, mul_one, abs_mul, hsgn_abs_top, one_mul,
              abs_of_pos (half_pos hδ), abs_of_nonneg (by linarith only [ht_lo, hδε])]
            linarith only [ht_hi, he₂]
        _ = ε + 2 * δ := by ring
    have hd32 : ‖d_32‖ ≤ δ := by
      calc ‖d_32‖ ≤ ‖e₃‖ + ‖e₂‖ := norm_sub_le _ _
        _ ≤ δ / 2 + δ / 2 := by linarith only [he₂, he₃]
        _ = δ := by ring
    have hb_eq' : b = c₁ + (sgn * (δ / 2)) • n + t • u := hb_eq
    have hbp2 : b - p₂ = (c₁ - c₂) + d_b := by rw [hb_eq']; simp [d_b, e₂]; abel
    have hp32 : p₃ - p₂ = (c₃ - c₂) + d_32 := by simp [d_32, e₂, e₃]; abel
    have hmain_eq : det2 (c₃ - c₂) (c₁ - c₂) = D₀ := by
      simp only [D₀, det2, PiLp.sub_apply]; ring
    have hexp : det2 (p₃ - p₂) (b - p₂) =
        D₀ + det2 (c₃ - c₂) d_b + det2 d_32 (c₁ - c₂) + det2 d_32 d_b := by
      rw [hp32, hbp2, det2_add_left, det2_add_right, det2_add_right, hmain_eq]
      ring
    have herr : |sgn * (det2 (c₃ - c₂) d_b + det2 d_32 (c₁ - c₂) + det2 d_32 d_b)| ≤
        8 * ε * M := by
      rw [abs_mul, hsgn_abs_top, one_mul]
      have htri : |det2 (c₃ - c₂) d_b + det2 d_32 (c₁ - c₂) + det2 d_32 d_b| ≤
          |det2 (c₃ - c₂) d_b| + |det2 d_32 (c₁ - c₂)| + |det2 d_32 d_b| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h1 : |det2 (c₃ - c₂) d_b| ≤ ‖c₃ - c₂‖ * (ε + 2 * δ) :=
        (abs_det2_le _ _).trans (mul_le_mul_of_nonneg_left hdb (norm_nonneg _))
      have h2 : |det2 d_32 (c₁ - c₂)| ≤ δ * ‖c₂ - c₁‖ := by
        rw [show ‖c₂ - c₁‖ = ‖c₁ - c₂‖ from norm_sub_rev _ _]
        exact (abs_det2_le _ _).trans (mul_le_mul_of_nonneg_right hd32 (norm_nonneg _))
      have h3 : |det2 d_32 d_b| ≤ δ * (ε + 2 * δ) :=
        (abs_det2_le _ _).trans (mul_le_mul hd32 hdb (norm_nonneg _) hδ.le)
      have hc32 : ‖c₃ - c₂‖ ≤ M := by
        have h1' : 0 ≤ ‖c₂ - c₁‖ := norm_nonneg _
        have h2' : 0 ≤ ‖c₃ - c₁‖ := norm_nonneg _
        linarith only [h1', h2']
      have hc21 : ‖c₂ - c₁‖ ≤ M := by
        have h1' : 0 ≤ ‖c₃ - c₁‖ := norm_nonneg _
        have h2' : 0 ≤ ‖c₃ - c₂‖ := norm_nonneg _
        linarith only [h1', h2']
      have hε2δ : ε + 2 * δ ≤ 2 * ε := by linarith only [hδ_ε4, hε]
      have hδM : δ ≤ M := by linarith only [hε_L, hδ_ε4, hc21, hε]
      have hnc32 : 0 ≤ ‖c₃ - c₂‖ := norm_nonneg _
      have hnc21 : 0 ≤ ‖c₂ - c₁‖ := norm_nonneg _
      nlinarith only [htri, h1, h2, h3, hc32, hc21, hε2δ, hδM, hε, hδ, hM, hδ_ε4, hnc32, hnc21]
    have h8εM : 8 * ε * M < sgn * D₀ := by
      have h16 : ε * (16 * M) < sgn * D₀ := (lt_div_iff₀ (by positivity)).mp hε_D
      have h16' : 16 * (ε * M) = ε * (16 * M) := by ring
      have h8' : 8 * ε * M = 8 * (ε * M) := by ring
      have hεM : 0 < ε * M := mul_pos hε (by linarith only [hM])
      linarith only [h16, h16', h8', hεM]
    rw [hexp]
    have hdist : sgn * (D₀ + det2 (c₃ - c₂) d_b + det2 d_32 (c₁ - c₂) + det2 d_32 d_b) =
        sgn * D₀ + sgn * (det2 (c₃ - c₂) d_b + det2 d_32 (c₁ - c₂) + det2 d_32 d_b) := by ring
    rw [hdist]
    linarith only [(abs_le.mp herr).1, h8εM]
  -- Combine via Cramer's rule (if `σ = false`, swap `p₂` and `p₃`).
  by_cases hσ : σ = true
  · simp only [sgn, hσ, ↓reduceIte, one_mul] at hw1 hw2 hw3
    have hD : 0 < det2 (p₂ - p₁) (p₃ - p₁) := by
      have hsum : det2 (p₃ - p₂) (b - p₂) + det2 (b - p₁) (p₃ - p₁) + det2 (p₂ - p₁) (b - p₁) =
          det2 (p₂ - p₁) (p₃ - p₁) := by simp only [det2, PiLp.sub_apply]; ring
      linarith only [hw1, hw2, hw3, hsum]
    exact mem_convexHull_triangle_of_det2_nonneg hw1.le hw2.le hw3.le hD
  · have hσf : σ = false := Bool.eq_false_iff.mpr hσ
    simp only [sgn, hσf, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hw1 hw2 hw3
    have h1' : 0 ≤ det2 (p₂ - p₃) (b - p₃) := by
      have h1'' : det2 (p₂ - p₃) (b - p₃) = - det2 (p₃ - p₂) (b - p₂) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith only [hw1, h1'']
    have h2' : 0 ≤ det2 (b - p₁) (p₂ - p₁) := by
      have h2'' : det2 (b - p₁) (p₂ - p₁) = - det2 (p₂ - p₁) (b - p₁) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith only [hw3, h2'']
    have h3' : 0 ≤ det2 (p₃ - p₁) (b - p₁) := by
      have h3'' : det2 (p₃ - p₁) (b - p₁) = - det2 (b - p₁) (p₃ - p₁) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith only [hw2, h3'']
    have hD' : 0 < det2 (p₃ - p₁) (p₂ - p₁) := by
      have hsum : det2 (p₂ - p₃) (b - p₃) + det2 (b - p₁) (p₂ - p₁) + det2 (p₃ - p₁) (b - p₁) =
          det2 (p₃ - p₁) (p₂ - p₁) := by simp only [det2, PiLp.sub_apply]; ring
      have h1pos : 0 < det2 (p₂ - p₃) (b - p₃) := by
        have h1'' : det2 (p₂ - p₃) (b - p₃) = - det2 (p₃ - p₂) (b - p₂) := by
          simp only [det2, PiLp.sub_apply]; ring
        linarith only [hw1, h1'']
      linarith only [hsum, h1pos, h2', h3']
    have hmem := mem_convexHull_triangle_of_det2_nonneg h1' h2' h3' hD'
    have hswap : ({p₁, p₃, p₂} : Set Point) = {p₁, p₂, p₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hswap ▸ hmem

/-! ### Neighbor List and Blue Points of FlatTree -/

/-- The at most 7 neighbor squares of `s : SquareIdx ℓ` (`main.tex:204-208`):
left/right same-layer siblings, opposing square, and the 4 child squares at height `i - 1`. -/
def squareNeighbors {ℓ : ℕ} (s : SquareIdx ℓ) : List (SquareIdx ℓ) :=
  let leftSib : List (SquareIdx ℓ) :=
    if h : 0 < s.pos.val then [⟨s.top, s.height, ⟨s.pos.val - 1, by omega⟩⟩] else []
  let rightSib : List (SquareIdx ℓ) :=
    if h : s.pos.val + 1 < 2 ^ (ℓ - 1 - s.height.val) then
      [⟨s.top, s.height, ⟨s.pos.val + 1, h⟩⟩]
    else []
  let opp : List (SquareIdx ℓ) := [⟨!s.top, s.height, s.pos⟩]
  let children : List (SquareIdx ℓ) :=
    if h : 0 < s.height.val then
      have hpow : 2 ^ (ℓ - 1 - (s.height.val - 1)) = 2 * 2 ^ (ℓ - 1 - s.height.val) := by
        have hsub : ℓ - 1 - (s.height.val - 1) = (ℓ - 1 - s.height.val) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      let hi : Fin ℓ := ⟨s.height.val - 1, by omega⟩
      let jL : Fin (2 ^ (ℓ - 1 - hi.val)) := ⟨2 * s.pos.val, by simp [hi, hpow]⟩
      let jR : Fin (2 ^ (ℓ - 1 - hi.val)) := ⟨2 * s.pos.val + 1, by simp [hi, hpow]; omega⟩
      [⟨true, hi, jL⟩, ⟨false, hi, jL⟩, ⟨true, hi, jR⟩, ⟨false, hi, jR⟩]
    else []
  leftSib ++ rightSib ++ opp ++ children

theorem length_squareNeighbors_le {ℓ : ℕ} (s : SquareIdx ℓ) :
    (squareNeighbors s).length ≤ 7 := by
  unfold squareNeighbors
  split_ifs <;> simp

/-- The blue points `B^±_{i, j}` belonging to square `s : SquareIdx ℓ` (`main.tex:200-208`):
at most 14 points obtained by intersecting the two outer common tangents with each neighbor ball
against `∂Q̄_ε(squareCenter s)`. -/
noncomputable def flatTreeBlueAt {ℓ : ℕ} (ε δ : ℝ) (s : SquareIdx ℓ) : Finset Point :=
  ((squareNeighbors s).flatMap fun nb ↦
    [outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) true,
     outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) false]).toFinset

theorem card_flatTreeBlueAt_le {ℓ : ℕ} (ε δ : ℝ) (s : SquareIdx ℓ) :
    (flatTreeBlueAt ε δ s).card ≤ 14 := by
  unfold flatTreeBlueAt
  calc ((squareNeighbors s).flatMap _).toFinset.card
      ≤ ((squareNeighbors s).flatMap _).length := List.toFinset_card_le _
    _ = (squareNeighbors s).length * 2 := by
        rw [List.length_flatMap]
        simp
    _ ≤ 7 * 2 := Nat.mul_le_mul_right 2 (length_squareNeighbors_le s)
    _ = 14 := rfl

/-- Specification of a valid red-point placement `R : SquareIdx ℓ → Finset Point` for
`FlatTree(ℓ, ε, δ)`: each `R s` consists of `r_i = 2^(i+6)` distinct points in the open ball
`B_{δ/2}(squareCenter s)` (`main.tex:191-199`, using `r_i` as stated on `main.tex:155, 191`). -/
def IsValidFlatTreeRed {ℓ : ℕ} (δ : ℝ) (R : SquareIdx ℓ → Finset Point) : Prop :=
  ∀ s : SquareIdx ℓ,
    (R s).card = redCount s.height.val ∧
    ∀ p ∈ R s, dist p (squareCenter s) < δ / 2

/-- Canonical explicit red-point placement inside `B_{δ/2}(squareCenter s)` for any `δ > 0`. -/
noncomputable def defaultFlatTreeRed (ℓ : ℕ) (δ : ℝ) (s : SquareIdx ℓ) : Finset Point :=
  (Finset.range (redCount s.height.val)).image fun t : ℕ ↦
    squareCenter s + pt ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))) 0

theorem isValidFlatTreeRed_default {ℓ : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsValidFlatTreeRed δ (defaultFlatTreeRed ℓ δ) := by
  intro s
  have hrc : 0 < (redCount s.height.val : ℝ) := by unfold redCount; positivity
  constructor
  · unfold defaultFlatTreeRed
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hx := congr_arg (fun p : Point ↦ p 0) hab
      simp only [PiLp.add_apply, pt_zero] at hx
      have h1 : (a : ℝ) / (redCount s.height.val : ℝ) = (b : ℝ) / (redCount s.height.val : ℝ) := by
        have hδ4 : δ / 4 ≠ 0 := by linarith
        nlinarith
      have h2 : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hrc.ne').mp h1
      exact Nat.cast_injective h2
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖pt ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))) 0‖ =
        |(δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))| := by
      have hsq : ‖pt ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))) 0‖ ^ 2 =
          ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
      nlinarith [norm_nonneg (pt ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))) 0),
        sq_abs ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ))),
        abs_nonneg ((δ / 4) * ((t : ℝ) / (redCount s.height.val : ℝ)))]
    rw [hnorm, abs_of_nonneg (by positivity)]
    have hlt1 : (t : ℝ) / (redCount s.height.val : ℝ) < 1 :=
      (div_lt_one hrc).mpr (by exact_mod_cast ht)
    nlinarith

/-- All red points of `FlatTree(ℓ, ε, δ)`. -/
noncomputable def flatTreeRedSet {ℓ : ℕ} (R : SquareIdx ℓ → Finset Point) : Finset Point :=
  Finset.univ.biUnion R

/-- All blue points of `FlatTree(ℓ, ε, δ)`. -/
noncomputable def flatTreeBlueSet (ℓ : ℕ) (ε δ : ℝ) : Finset Point :=
  (Finset.univ : Finset (SquareIdx ℓ)).biUnion (flatTreeBlueAt ε δ)

/-- The full point set of `FlatTree(ℓ, ε, δ)` (`main.tex:210`). -/
noncomputable def flatTreePoints {ℓ : ℕ} (ε δ : ℝ)
    (R : SquareIdx ℓ → Finset Point) : Finset Point :=
  flatTreeRedSet R ∪ flatTreeBlueSet ℓ ε δ

/-- Coloring of `FlatTree(ℓ, ε, δ)`: `true` for red, `false` for blue. -/
noncomputable def flatTreeColor {ℓ : ℕ} (R : SquareIdx ℓ → Finset Point) (p : Point) : Bool :=
  @decide (p ∈ flatTreeRedSet R) (Classical.propDecidable _)

/-- Vertical red island `V_{i, j} = R^-_{i, j} ∪ R^+_{i, j}` (`main.tex:217`). -/
noncomputable def verticalRedIsland {ℓ : ℕ} (R : SquareIdx ℓ → Finset Point)
    (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) : Finset Point :=
  R ⟨false, i, j⟩ ∪ R ⟨true, i, j⟩

/-- Layer `V_i = {V_{i, j} | j}` (`main.tex:218`). -/
noncomputable def verticalRedLayer {ℓ : ℕ} (R : SquareIdx ℓ → Finset Point)
    (i : Fin ℓ) : Finset (Finset Point) :=
  Finset.univ.image (verticalRedIsland R i)

/-- The full collection `V = ⋃_i V_i` of vertical red islands (`main.tex:219`). -/
noncomputable def verticalRedIslands {ℓ : ℕ}
    (R : SquareIdx ℓ → Finset Point) : Finset (Finset Point) :=
  Finset.univ.biUnion (verticalRedLayer R)

theorem SquareIdx.ext_val {ℓ : ℕ} {a b : SquareIdx ℓ}
    (ht : a.top = b.top) (hh : a.height.val = b.height.val) (hp : a.pos.val = b.pos.val) :
    a = b := by
  rcases a with ⟨ta, ha, pa⟩
  rcases b with ⟨tb, hb, pb⟩
  simp only at ht hh hp
  subst ht
  have : ha = hb := Fin.ext hh
  subst this
  congr 1
  exact Fin.ext hp


@[simp] theorem squareCenter_zero {ℓ : ℕ} (s : SquareIdx ℓ) :
    squareCenter s 0 = (xCoord s.height.val s.pos.val : ℝ) := by
  unfold squareCenter; simp

@[simp] theorem squareCenter_one {ℓ : ℕ} (s : SquareIdx ℓ) :
    squareCenter s 1 = if s.top then yHeight s.height.val else - yHeight s.height.val := by
  unfold squareCenter; simp

theorem outerTangentSqPt_eq_of_unitDir_eq {ε δ : ℝ} {c₁ c₂ c₂' : Point} (σ : Bool)
    (hdir : (1 / ‖c₂ - c₁‖) • (c₂ - c₁) = (1 / ‖c₂' - c₁‖) • (c₂' - c₁)) :
    outerTangentSqPt ε δ c₁ c₂ σ = outerTangentSqPt ε δ c₁ c₂' σ := by
  unfold outerTangentSqPt
  dsimp only
  rw [hdir]

theorem mem_squareNeighbors_rightSib {ℓ : ℕ} (s : SquareIdx ℓ)
    (h : s.pos.val + 1 < 2 ^ (ℓ - 1 - s.height.val)) :
    (⟨s.top, s.height, ⟨s.pos.val + 1, h⟩⟩ : SquareIdx ℓ) ∈ squareNeighbors s := by
  unfold squareNeighbors
  simp [h]

theorem mem_squareNeighbors_opp {ℓ : ℕ} (s : SquareIdx ℓ) :
    (⟨!s.top, s.height, s.pos⟩ : SquareIdx ℓ) ∈ squareNeighbors s := by
  unfold squareNeighbors
  simp

theorem mem_squareNeighbors_child {ℓ : ℕ} (s₁ s₂ : SquareIdx ℓ)
    (h1pos : 0 < s₁.height.val)
    (h2h : s₂.height.val = s₁.height.val - 1)
    (h2j : s₂.pos.val = 2 * s₁.pos.val ∨ s₂.pos.val = 2 * s₁.pos.val + 1) :
    s₂ ∈ squareNeighbors s₁ := by
  unfold squareNeighbors
  simp only [h1pos, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  right
  cases ht : s₂.top <;> rcases h2j with hj | hj
  · right; left; exact SquareIdx.ext_val ht h2h hj
  · right; right; right; exact SquareIdx.ext_val ht h2h hj
  · left; exact SquareIdx.ext_val ht h2h hj
  · right; right; left; exact SquareIdx.ext_val ht h2h hj

theorem self_notMem_squareNeighbors {ℓ : ℕ} (s : SquareIdx ℓ) :
    s ∉ squareNeighbors s := by
  intro hnb
  unfold squareNeighbors at hnb
  simp only [List.mem_append] at hnb
  rcases hnb with ((hL | hR) | hO) | hC
  · split_ifs at hL with h
    · simp only [List.mem_singleton] at hL
      have := congr_arg (fun q : SquareIdx ℓ ↦ q.pos.val) hL; simp at this; omega
    · simp at hL
  · split_ifs at hR with h
    · simp only [List.mem_singleton] at hR
      have := congr_arg (fun q : SquareIdx ℓ ↦ q.pos.val) hR; simp at this
    · simp at hR
  · simp only [List.mem_singleton] at hO
    have := congr_arg (fun q : SquareIdx ℓ ↦ q.top) hO; simp at this
  · split_ifs at hC with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with h1 | h1 | h1 | h1 <;>
        (have := congr_arg (fun q : SquareIdx ℓ ↦ q.height.val) h1; simp at this; omega)
    · simp at hC

theorem mem_flatTreeBlueAt_iff {ℓ : ℕ} {ε δ : ℝ} {s : SquareIdx ℓ} {b : Point} :
    b ∈ flatTreeBlueAt ε δ s ↔
      ∃ nb ∈ squareNeighbors s, ∃ σ : Bool,
        b = outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ := by
  unfold flatTreeBlueAt
  rw [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨nb, hnb, hb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨nb, hnb, true, rfl⟩
    · exact ⟨nb, hnb, false, rfl⟩
  · rintro ⟨nb, hnb, σ, rfl⟩
    refine ⟨nb, hnb, ?_⟩
    cases σ <;> simp

theorem isValidFlatTreeRed_iff {ℓ : ℕ} {δ : ℝ} {R : SquareIdx ℓ → Finset Point} :
    IsValidFlatTreeRed δ R ↔
      ∀ s : SquareIdx ℓ,
        (R s).card = redCount s.height.val ∧
        ∀ p ∈ R s, dist p (squareCenter s) < δ / 2 := Iff.rfl

theorem mem_flatTreeRedSet_iff {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point} {p : Point} :
    p ∈ flatTreeRedSet R ↔ ∃ s : SquareIdx ℓ, p ∈ R s := by
  unfold flatTreeRedSet; simp

theorem mem_flatTreeBlueSet_iff {ℓ : ℕ} {ε δ : ℝ} {p : Point} :
    p ∈ flatTreeBlueSet ℓ ε δ ↔ ∃ s : SquareIdx ℓ, p ∈ flatTreeBlueAt ε δ s := by
  unfold flatTreeBlueSet; simp

theorem mem_flatTreePoints_iff {ℓ : ℕ} {ε δ : ℝ} {R : SquareIdx ℓ → Finset Point} {p : Point} :
    p ∈ flatTreePoints ε δ R ↔ p ∈ flatTreeRedSet R ∨ p ∈ flatTreeBlueSet ℓ ε δ := by
  unfold flatTreePoints; simp

theorem flatTreeColor_of_mem_red {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point} {p : Point}
    (hp : p ∈ flatTreeRedSet R) : flatTreeColor R p = true := by
  unfold flatTreeColor; simp [hp]

theorem flatTreeColor_of_notMem_red {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point} {p : Point}
    (hp : p ∉ flatTreeRedSet R) : flatTreeColor R p = false := by
  unfold flatTreeColor; simp [hp]

theorem mem_verticalRedIsland_iff {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point}
    {i : Fin ℓ} {j : Fin (2 ^ (ℓ - 1 - i.val))} {p : Point} :
    p ∈ verticalRedIsland R i j ↔ p ∈ R ⟨false, i, j⟩ ∨ p ∈ R ⟨true, i, j⟩ := by
  unfold verticalRedIsland; simp

theorem card_verticalRedIsland_of_disjoint {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point}
    {i : Fin ℓ} {j : Fin (2 ^ (ℓ - 1 - i.val))}
    (hdisj : Disjoint (R ⟨false, i, j⟩) (R ⟨true, i, j⟩)) :
    (verticalRedIsland R i j).card = (R ⟨false, i, j⟩).card + (R ⟨true, i, j⟩).card := by
  unfold verticalRedIsland
  exact Finset.card_union_of_disjoint hdisj

theorem mem_verticalRedLayer_iff {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point}
    {i : Fin ℓ} {I : Finset Point} :
    I ∈ verticalRedLayer R i ↔ ∃ j : Fin (2 ^ (ℓ - 1 - i.val)), verticalRedIsland R i j = I := by
  unfold verticalRedLayer; simp

theorem mem_verticalRedIslands_iff {ℓ : ℕ} {R : SquareIdx ℓ → Finset Point} {I : Finset Point} :
    I ∈ verticalRedIslands R ↔
      ∃ (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))), verticalRedIsland R i j = I := by
  unfold verticalRedIslands verticalRedLayer; simp

end Papers.arxiv_2402_13340
