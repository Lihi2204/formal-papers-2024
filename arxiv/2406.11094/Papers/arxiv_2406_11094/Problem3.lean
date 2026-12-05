module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Evan Chen, "Report on the 12th
   Annual USA Junior Mathematical Olympiad", arXiv:2406.11094 (v1),
   https://arxiv.org/abs/2406.11094v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 12th USAJMO Problem 3: Packing Inverted Unit Equilateral Triangles

This module formalizes Problem 3 (proposed by Alex Zhai) and its asymptotic sharpness remark
from Béla Bajnok and Evan Chen, *Report on the 12th Annual USA Junior Mathematical Olympiad*,
`arXiv:2406.11094v1`.

## Main declarations

- `uprightEquilateral`: the upright equilateral triangle of side length `L` with bottom-left
  vertex `p₀` and horizontal base.
- `invertedUnitTriangle`: the downward-pointing unit equilateral triangle anchored at the
  midpoint `c` of its horizontal top edge.
- `inscribedHexagon`: the regular hexagon of side length `1 / 2` centered at `c` whose upper
  slanted edges lie along the extensions of the slanted edges of `invertedUnitTriangle c`.
- `openUnitHexagon`: the open regular hexagon of side length `1` centered at the origin,
  characterizing non-overlapping pairs of inverted unit triangles via Minkowski difference.
- `inscribedHexagon_subset_uprightEquilateral`: if `invertedUnitTriangle c` lies inside
  `uprightEquilateral p₀ L`, then so does `inscribedHexagon c`.
- `disjoint_interior_invertedUnitTriangle_iff`: two inverted unit triangles have disjoint
  interiors if and only if the difference of their anchors lies outside `openUnitHexagon`.
- `disjoint_interior_inscribedHexagon_iff`: two inscribed hexagons have disjoint interiors if and
  only if the difference of their centers lies outside `openUnitHexagon`.
- `problem3_upper_bound`: if `n` inverted unit equilateral triangles inside an upright
  equilateral triangle of side length `L > 0` have pairwise disjoint interiors, then
  `(n : ℝ) ≤ 2 / 3 * L ^ 2`.
- `problem3_sharpness`: for every `ε > 0`, there exist `L > 0`, `n : ℕ`, and `n` anchors
  yielding pairwise interior-disjoint inverted unit equilateral triangles inside
  `uprightEquilateral 0 L` with `(2 / 3 - ε) * L ^ 2 ≤ (n : ℝ)`.

## Source correspondence

- Compiled `JMO_CMJ_09_10.tex`, lines 113–172 (Problem 3, Solution, and Remark; Figures
  `JMO 3 statement`, `hexagon fig`, and `fig:tessellation`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2406_11094

open MeasureTheory

public section

/-- The closed upright equilateral triangle of side length `L` in `EuclideanSpace ℝ (Fin 2)`
with bottom-left vertex `p₀` and horizontal base. -/
def uprightEquilateral (p₀ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p₀ 1 ≤ p 1 ∧
    0 ≤ Real.sqrt 3 * (p 0 - p₀ 0) - (p 1 - p₀ 1) ∧
    0 ≤ Real.sqrt 3 * (L - (p 0 - p₀ 0)) - (p 1 - p₀ 1)}

/-- Membership characterization for `uprightEquilateral`. -/
@[simp]
theorem mem_uprightEquilateral_iff (p₀ p : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    p ∈ uprightEquilateral p₀ L ↔
      p₀ 1 ≤ p 1 ∧
      0 ≤ Real.sqrt 3 * (p 0 - p₀ 0) - (p 1 - p₀ 1) ∧
      0 ≤ Real.sqrt 3 * (L - (p 0 - p₀ 0)) - (p 1 - p₀ 1) :=
  Iff.rfl

/-- Unfolding identity for `uprightEquilateral`. -/
theorem uprightEquilateral_def (p₀ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    uprightEquilateral p₀ L =
      {p | p₀ 1 ≤ p 1 ∧
        0 ≤ Real.sqrt 3 * (p 0 - p₀ 0) - (p 1 - p₀ 1) ∧
        0 ≤ Real.sqrt 3 * (L - (p 0 - p₀ 0)) - (p 1 - p₀ 1)} := by
  ext p
  exact mem_uprightEquilateral_iff p₀ p L

/-- The closed downward-pointing unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)` whose
horizontal top edge has length `1` and midpoint `c`. -/
def invertedUnitTriangle (c : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 ≤ c 1 ∧
    -(Real.sqrt 3 / 2) ≤ Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1) ∧
    -(Real.sqrt 3 / 2) ≤ -Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)}

/-- Membership characterization for `invertedUnitTriangle`. -/
@[simp]
theorem mem_invertedUnitTriangle_iff (c p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ invertedUnitTriangle c ↔
      p 1 ≤ c 1 ∧
      -(Real.sqrt 3 / 2) ≤ Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1) ∧
      -(Real.sqrt 3 / 2) ≤ -Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1) :=
  Iff.rfl

/-- Unfolding identity for `invertedUnitTriangle`. -/
theorem invertedUnitTriangle_def (c : EuclideanSpace ℝ (Fin 2)) :
    invertedUnitTriangle c =
      {p | p 1 ≤ c 1 ∧
        -(Real.sqrt 3 / 2) ≤ Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1) ∧
        -(Real.sqrt 3 / 2) ≤ -Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)} := by
  ext p
  exact mem_invertedUnitTriangle_iff c p

/-- The closed regular hexagon of side length `1 / 2` centered at `c` with horizontal top and
bottom sides, associated to `invertedUnitTriangle c`. -/
def inscribedHexagon (c : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 1 - c 1| ≤ Real.sqrt 3 / 4 ∧
    |Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| ≤ Real.sqrt 3 / 2 ∧
    |-Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| ≤ Real.sqrt 3 / 2}

/-- Membership characterization for `inscribedHexagon`. -/
@[simp]
theorem mem_inscribedHexagon_iff (c p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ inscribedHexagon c ↔
      |p 1 - c 1| ≤ Real.sqrt 3 / 4 ∧
      |Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| ≤ Real.sqrt 3 / 2 ∧
      |-Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| ≤ Real.sqrt 3 / 2 :=
  Iff.rfl

/-- Unfolding identity for `inscribedHexagon`. -/
theorem inscribedHexagon_def (c : EuclideanSpace ℝ (Fin 2)) :
    inscribedHexagon c =
      {p | |p 1 - c 1| ≤ Real.sqrt 3 / 4 ∧
        |Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| ≤ Real.sqrt 3 / 2 ∧
        |-Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| ≤ Real.sqrt 3 / 2} := by
  ext p
  exact mem_inscribedHexagon_iff c p

/-- The open regular hexagon of side length `1` centered at the origin, representing the
forbidden Minkowski difference region for anchors of interior-disjoint unit triangles. -/
def openUnitHexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  {d | |d 1| < Real.sqrt 3 / 2 ∧
    |Real.sqrt 3 * d 0 + d 1| < Real.sqrt 3 ∧
    |-Real.sqrt 3 * d 0 + d 1| < Real.sqrt 3}

/-- Membership characterization for `openUnitHexagon`. -/
@[simp]
theorem mem_openUnitHexagon_iff (d : EuclideanSpace ℝ (Fin 2)) :
    d ∈ openUnitHexagon ↔
      |d 1| < Real.sqrt 3 / 2 ∧
      |Real.sqrt 3 * d 0 + d 1| < Real.sqrt 3 ∧
      |-Real.sqrt 3 * d 0 + d 1| < Real.sqrt 3 :=
  Iff.rfl

/-- Unfolding identity for `openUnitHexagon`. -/
theorem openUnitHexagon_def :
    openUnitHexagon =
      {d | |d 1| < Real.sqrt 3 / 2 ∧
        |Real.sqrt 3 * d 0 + d 1| < Real.sqrt 3 ∧
        |-Real.sqrt 3 * d 0 + d 1| < Real.sqrt 3} := by
  ext d
  exact mem_openUnitHexagon_iff d

private noncomputable def mkVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma mkVec_zero (x y : ℝ) : mkVec x y 0 = x :=
  rfl

@[simp]
private lemma mkVec_one (x y : ℝ) : mkVec x y 1 = y :=
  rfl

private lemma norm_mkVec_le (a b : ℝ) : ‖mkVec a b‖ ≤ |a| + |b| := by
  have hsq : ‖mkVec a b‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [mkVec_zero, mkVec_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b,
      show a ^ 2 = |a| ^ 2 from (sq_abs a).symm, show b ^ 2 = |b| ^ 2 from (sq_abs b).symm]
  by_contra! hlt
  nlinarith [norm_nonneg (mkVec a b), abs_nonneg a, abs_nonneg b]

/-- If an inverted unit equilateral triangle lies inside an upright equilateral triangle, then
its associated regular hexagon of side length `1 / 2` also lies inside the upright triangle. -/
theorem inscribedHexagon_subset_uprightEquilateral
    {p₀ c : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hsub : invertedUnitTriangle c ⊆ uprightEquilateral p₀ L) :
    inscribedHexagon c ⊆ uprightEquilateral p₀ L := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hvL : mkVec (c 0 - 1 / 2) (c 1) ∈ uprightEquilateral p₀ L := by
    apply hsub
    simp only [mem_invertedUnitTriangle_iff, mkVec_zero, mkVec_one]
    refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
  have hvR : mkVec (c 0 + 1 / 2) (c 1) ∈ uprightEquilateral p₀ L := by
    apply hsub
    simp only [mem_invertedUnitTriangle_iff, mkVec_zero, mkVec_one]
    refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
  have hvB : mkVec (c 0) (c 1 - Real.sqrt 3 / 2) ∈ uprightEquilateral p₀ L := by
    apply hsub
    simp only [mem_invertedUnitTriangle_iff, mkVec_zero, mkVec_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  simp only [mem_uprightEquilateral_iff, mkVec_zero, mkVec_one] at hvL hvR hvB
  intro p hp
  simp only [mem_inscribedHexagon_iff, abs_le] at hp
  simp only [mem_uprightEquilateral_iff]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma interior_invertedUnitTriangle (c : EuclideanSpace ℝ (Fin 2)) :
    interior (invertedUnitTriangle c) =
      {p | p 1 < c 1 ∧
        -(Real.sqrt 3 / 2) < Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1) ∧
        -(Real.sqrt 3 / 2) < -Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)} := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 1 < c 1 ∧
      -(Real.sqrt 3 / 2) < Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1) ∧
      -(Real.sqrt 3 / 2) < -Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)} := by
    have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (isOpen_lt hc1 continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_const.mul (hc0.sub continuous_const)).add
        (hc1.sub continuous_const))).inter
       (isOpen_lt continuous_const ((continuous_const.mul (hc0.sub continuous_const)).add
        (hc1.sub continuous_const))))
  apply Set.Subset.antisymm
  · intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hp_mem : p ∈ invertedUnitTriangle c := hball (Metric.mem_ball_self hε)
    simp only [mem_invertedUnitTriangle_iff] at hp_mem
    have h1 : p + mkVec 0 (ε / 2) ∈ invertedUnitTriangle c := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖mkVec 0 (ε / 2)‖ ≤ |(0 : ℝ)| + |ε / 2| := norm_mkVec_le 0 (ε / 2)
        _ = ε / 2 := by rw [abs_zero, zero_add, abs_of_pos (half_pos hε)]
        _ < ε := half_lt_self hε
    have h2 : p + mkVec (-(ε / 2)) 0 ∈ invertedUnitTriangle c := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖mkVec (-(ε / 2)) 0‖ ≤ |-(ε / 2)| + |(0 : ℝ)| := norm_mkVec_le (-(ε / 2)) 0
        _ = ε / 2 := by rw [abs_neg, abs_zero, add_zero, abs_of_pos (half_pos hε)]
        _ < ε := half_lt_self hε
    have h3 : p + mkVec (ε / 2) 0 ∈ invertedUnitTriangle c := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖mkVec (ε / 2) 0‖ ≤ |ε / 2| + |(0 : ℝ)| := norm_mkVec_le (ε / 2) 0
        _ = ε / 2 := by rw [abs_zero, add_zero, abs_of_pos (half_pos hε)]
        _ < ε := half_lt_self hε
    simp only [mem_invertedUnitTriangle_iff, PiLp.add_apply, mkVec_zero, mkVec_one] at h1 h2 h3
    refine ⟨by linarith, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · exact hopen.subset_interior_iff.mpr fun p hp ↦
      ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩

private lemma interior_inscribedHexagon (c : EuclideanSpace ℝ (Fin 2)) :
    interior (inscribedHexagon c) =
      {p | |p 1 - c 1| < Real.sqrt 3 / 4 ∧
        |Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| < Real.sqrt 3 / 2 ∧
        |-Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| < Real.sqrt 3 / 2} := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | |p 1 - c 1| < Real.sqrt 3 / 4 ∧
      |Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| < Real.sqrt 3 / 2 ∧
      |-Real.sqrt 3 * (p 0 - c 0) + (p 1 - c 1)| < Real.sqrt 3 / 2} := by
    have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (isOpen_lt (hc1.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt ((continuous_const.mul (hc0.sub continuous_const)).add
        (hc1.sub continuous_const)).abs continuous_const).inter
       (isOpen_lt ((continuous_const.mul (hc0.sub continuous_const)).add
        (hc1.sub continuous_const)).abs continuous_const))
  apply Set.Subset.antisymm
  · intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hnorm : ∀ a b : ℝ, |a| ≤ ε / 2 → |b| ≤ ε / 2 → a = 0 ∨ b = 0 →
        p + mkVec a b ∈ inscribedHexagon c := by
      intro a b ha hb hab
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hle : ‖mkVec a b‖ ≤ |a| + |b| := norm_mkVec_le a b
      rcases hab with rfl | rfl <;> simp at hle ha hb <;> linarith
    have h0_le : |(0 : ℝ)| ≤ ε / 2 := by rw [abs_zero]; exact le_of_lt (half_pos hε)
    have hp_le : |ε / 2| ≤ ε / 2 := le_of_eq (abs_of_pos (half_pos hε))
    have hn_le : |-(ε / 2)| ≤ ε / 2 := by rw [abs_neg]; exact hp_le
    have hyP := hnorm 0 (ε / 2) h0_le hp_le (Or.inl rfl)
    have hyN := hnorm 0 (-(ε / 2)) h0_le hn_le (Or.inl rfl)
    have hxP := hnorm (ε / 2) 0 hp_le h0_le (Or.inr rfl)
    have hxN := hnorm (-(ε / 2)) 0 hn_le h0_le (Or.inr rfl)
    simp only [mem_inscribedHexagon_iff, PiLp.add_apply, mkVec_zero, mkVec_one, abs_le]
      at hyP hyN hxP hxN
    simp only [Set.mem_ofPred_eq, abs_lt]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · exact hopen.subset_interior_iff.mpr fun p hp ↦
      ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩

/-- Two inverted unit equilateral triangles have disjoint interiors if and only if the
difference `c₂ - c₁` of their top-edge midpoints lies outside `openUnitHexagon`. -/
theorem disjoint_interior_invertedUnitTriangle_iff
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (interior (invertedUnitTriangle c₁)) (interior (invertedUnitTriangle c₂)) ↔
      c₂ - c₁ ∉ openUnitHexagon := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [interior_invertedUnitTriangle, interior_invertedUnitTriangle, Set.disjoint_left]
  constructor
  · intro hdisj hd
    simp only [mem_openUnitHexagon_iff, PiLp.sub_apply, abs_lt] at hd
    set d0 : ℝ := c₂ 0 - c₁ 0
    set d1 : ℝ := c₂ 1 - c₁ 1
    set A : ℝ := Real.sqrt 3 * d0 + d1
    set B : ℝ := -Real.sqrt 3 * d0 + d1
    set s0 : ℝ := -(Real.sqrt 3 / 2) + max 0 A
    set t0 : ℝ := -(Real.sqrt 3 / 2) + max 0 B
    have hst_lt : s0 + t0 < min 0 (A + B) := by
      have : max 0 A = 0 ∨ max 0 A = A := max_choice 0 A
      have : max 0 B = 0 ∨ max 0 B = B := max_choice 0 B
      have : min 0 (A + B) = 0 ∨ min 0 (A + B) = A + B := min_choice 0 (A + B)
      rcases ‹max 0 A = 0 ∨ max 0 A = A› with hA | hA <;>
        rcases ‹max 0 B = 0 ∨ max 0 B = B› with hB | hB <;>
        rcases ‹min 0 (A + B) = 0 ∨ min 0 (A + B) = A + B› with hAB | hAB <;>
        simp only [s0, t0, hA, hB, hAB] <;> linarith [hd.1.1, hd.1.2, hd.2.1.1, hd.2.1.2,
          hd.2.2.1, hd.2.2.2]
    set δ : ℝ := (min 0 (A + B) - (s0 + t0)) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set s : ℝ := s0 + δ
    set t : ℝ := t0 + δ
    set p : EuclideanSpace ℝ (Fin 2) :=
      mkVec (c₁ 0 + (s - t) / (2 * Real.sqrt 3)) (c₁ 1 + (s + t) / 2)
    have h3ne : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    have hs_eq : Real.sqrt 3 * (p 0 - c₁ 0) + (p 1 - c₁ 1) = s := by
      simp only [p, mkVec_zero, mkVec_one]
      field_simp [h3ne]
      ring
    have ht_eq : -Real.sqrt 3 * (p 0 - c₁ 0) + (p 1 - c₁ 1) = t := by
      simp only [p, mkVec_zero, mkVec_one]
      field_simp [h3ne]
      ring
    have hs0 : -(Real.sqrt 3 / 2) ≤ s0 ∧ -(Real.sqrt 3 / 2) + A ≤ s0 := by
      simp only [s0]
      exact ⟨by linarith [le_max_left (0 : ℝ) A], by linarith [le_max_right (0 : ℝ) A]⟩
    have ht0 : -(Real.sqrt 3 / 2) ≤ t0 ∧ -(Real.sqrt 3 / 2) + B ≤ t0 := by
      simp only [t0]
      exact ⟨by linarith [le_max_left (0 : ℝ) B], by linarith [le_max_right (0 : ℝ) B]⟩
    have hsum_lt : s + t < 0 ∧ s + t < A + B := by
      have h1 : s + t < min 0 (A + B) := by simp only [s, t, δ]; linarith
      exact ⟨lt_of_lt_of_le h1 (min_le_left _ _), lt_of_lt_of_le h1 (min_le_right _ _)⟩
    have hp1 : p ∈ {q | q 1 < c₁ 1 ∧
        -(Real.sqrt 3 / 2) < Real.sqrt 3 * (q 0 - c₁ 0) + (q 1 - c₁ 1) ∧
        -(Real.sqrt 3 / 2) < -Real.sqrt 3 * (q 0 - c₁ 0) + (q 1 - c₁ 1)} := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [p, mkVec_one]; linarith [hsum_lt.1]
      · rw [hs_eq]; simp only [s]; linarith [hs0.1]
      · rw [ht_eq]; simp only [t]; linarith [ht0.1]
    have hp2 : p ∈ {q | q 1 < c₂ 1 ∧
        -(Real.sqrt 3 / 2) < Real.sqrt 3 * (q 0 - c₂ 0) + (q 1 - c₂ 1) ∧
        -(Real.sqrt 3 / 2) < -Real.sqrt 3 * (q 0 - c₂ 0) + (q 1 - c₂ 1)} := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [p, mkVec_one]; linarith [hsum_lt.2]
      · have : Real.sqrt 3 * (p 0 - c₂ 0) + (p 1 - c₂ 1) = s - A := by
          linarith [hs_eq]
        rw [this]; simp only [s]; linarith [hs0.2]
      · have : -Real.sqrt 3 * (p 0 - c₂ 0) + (p 1 - c₂ 1) = t - B := by
          linarith [ht_eq]
        rw [this]; simp only [t]; linarith [ht0.2]
    exact hdisj hp1 hp2
  · intro hnot p hp1 hp2
    apply hnot
    simp only [Set.mem_ofPred_eq] at hp1 hp2
    simp only [mem_openUnitHexagon_iff, PiLp.sub_apply, abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Two regular hexagons of side length `1 / 2` have disjoint interiors if and only if the
difference `c₂ - c₁` of their centers lies outside `openUnitHexagon`. -/
theorem disjoint_interior_inscribedHexagon_iff
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (interior (inscribedHexagon c₁)) (interior (inscribedHexagon c₂)) ↔
      c₂ - c₁ ∉ openUnitHexagon := by
  rw [interior_inscribedHexagon, interior_inscribedHexagon, Set.disjoint_left]
  constructor
  · intro hdisj hd
    simp only [mem_openUnitHexagon_iff, PiLp.sub_apply, abs_lt] at hd
    set p : EuclideanSpace ℝ (Fin 2) := mkVec ((c₁ 0 + c₂ 0) / 2) ((c₁ 1 + c₂ 1) / 2)
    have hp1 : p ∈ {q | |q 1 - c₁ 1| < Real.sqrt 3 / 4 ∧
        |Real.sqrt 3 * (q 0 - c₁ 0) + (q 1 - c₁ 1)| < Real.sqrt 3 / 2 ∧
        |-Real.sqrt 3 * (q 0 - c₁ 0) + (q 1 - c₁ 1)| < Real.sqrt 3 / 2} := by
      simp only [Set.mem_ofPred_eq, p, mkVec_zero, mkVec_one, abs_lt]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    have hp2 : p ∈ {q | |q 1 - c₂ 1| < Real.sqrt 3 / 4 ∧
        |Real.sqrt 3 * (q 0 - c₂ 0) + (q 1 - c₂ 1)| < Real.sqrt 3 / 2 ∧
        |-Real.sqrt 3 * (q 0 - c₂ 0) + (q 1 - c₂ 1)| < Real.sqrt 3 / 2} := by
      simp only [Set.mem_ofPred_eq, p, mkVec_zero, mkVec_one, abs_lt]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    exact hdisj hp1 hp2
  · intro hnot p hp1 hp2
    apply hnot
    simp only [Set.mem_ofPred_eq, abs_lt] at hp1 hp2
    simp only [mem_openUnitHexagon_iff, PiLp.sub_apply, abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Pairwise disjointness of interiors of inverted unit equilateral triangles implies pairwise
disjointness of interiors of their associated regular hexagons of side length `1 / 2`. -/
theorem disjoint_interior_inscribedHexagon_of_disjoint_interior_invertedUnitTriangle
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (h : Disjoint (interior (invertedUnitTriangle c₁))
      (interior (invertedUnitTriangle c₂))) :
    Disjoint (interior (inscribedHexagon c₁)) (interior (inscribedHexagon c₂)) :=
  (disjoint_interior_inscribedHexagon_iff c₁ c₂).mpr
    ((disjoint_interior_invertedUnitTriangle_iff c₁ c₂).mp h)

private noncomputable def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planeEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planeEquiv p = (p 0, p 1) :=
  rfl

private lemma measurePreserving_planeEquiv :
    MeasurePreserving planeEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private lemma volume_real_horiz_slice (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (a b : ℝ) (hab : a ≤ b) (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_nonneg : ∀ y ∈ Set.Icc a b, 0 ≤ w y)
    (hslice_out : ∀ y ∉ Set.Icc a b, {x | (x, y) ∈ S} = ∅)
    (hslice_in : ∀ y ∈ Set.Ioo a b, volume {x | (x, y) ∈ S} = ENNReal.ofReal (w y)) :
    volume.real S = ∫ y in a..b, w y := by
  have hprod : (volume : Measure (ℝ × ℝ)) S =
      ∫⁻ y, volume ((fun x ↦ (x, y)) ⁻¹' S) ∂volume := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.Measure.prod_apply_symm hS
  let f : ℝ → ℝ := (Set.Icc a b).indicator w
  have hnull : volume ({a, b} : Set ℝ) = 0 :=
    ((Set.finite_singleton b).insert a).measure_zero volume
  have hf_ae : (fun y ↦ volume ((fun x ↦ (x, y)) ⁻¹' S)) =ᵐ[volume]
      (fun y ↦ ENNReal.ofReal (f y)) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    by_cases hy_in : y ∈ Set.Icc a b
    · simp only [f, Set.indicator_of_mem hy_in]
      exact hslice_in y ⟨lt_of_le_of_ne hy_in.1 (Ne.symm hy.1), lt_of_le_of_ne hy_in.2 hy.2⟩
    · simp only [f, Set.indicator_of_notMem hy_in, ENNReal.ofReal_zero]
      have hemp : (fun x ↦ (x, y)) ⁻¹' S = ∅ := hslice_out y hy_in
      rw [hemp, measure_empty]
  have hf_nonneg : ∀ y : ℝ, 0 ≤ f y := by
    intro y
    by_cases hy : y ∈ Set.Icc a b
    · simp only [f, Set.indicator_of_mem hy]; exact hw_nonneg y hy
    · simp only [f, Set.indicator_of_notMem hy]; exact le_rfl
  have hf_int : Integrable f volume :=
    hw_cont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hlint : ∫⁻ y, volume ((fun x ↦ (x, y)) ⁻¹' S) ∂volume =
      ENNReal.ofReal (∫ y, f y) := by
    rw [lintegral_congr_ae hf_ae]
    exact (ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall hf_nonneg)).symm
  rw [Measure.real, hprod, hlint, ENNReal.toReal_ofReal (integral_nonneg hf_nonneg)]
  simp only [f]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]

/-- The Lebesgue area of the interior of an inscribed regular hexagon of side length `1 / 2`
is `3 * √3 / 8`. -/
theorem volume_real_interior_inscribedHexagon (c : EuclideanSpace ℝ (Fin 2)) :
    volume.real (interior (inscribedHexagon c)) = 3 * Real.sqrt 3 / 8 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let S : Set (ℝ × ℝ) :=
    {q | |q.2| < Real.sqrt 3 / 4 ∧
      |Real.sqrt 3 * q.1 + q.2| < Real.sqrt 3 / 2 ∧
      |-Real.sqrt 3 * q.1 + q.2| < Real.sqrt 3 / 2}
  have hS_open : IsOpen S := by
    exact (isOpen_lt continuous_snd.abs continuous_const).inter
      ((isOpen_lt ((continuous_const.mul continuous_fst).add continuous_snd).abs
        continuous_const).inter
       (isOpen_lt ((continuous_const.mul continuous_fst).add continuous_snd).abs
        continuous_const))
  have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹' interior (inscribedHexagon c) =
      planeEquiv ⁻¹' S := by
    ext p
    rw [interior_inscribedHexagon]
    simp [S, planeEquiv_apply]
  have hvol_eq : volume.real (interior (inscribedHexagon c)) = volume.real S := by
    have h1 : volume ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹'
        interior (inscribedHexagon c)) = volume (interior (inscribedHexagon c)) :=
      measure_preimage_add_right volume c (interior (inscribedHexagon c))
    have h2 : volume (planeEquiv ⁻¹' S) = volume S :=
      measurePreserving_planeEquiv.measure_preimage hS_open.nullMeasurableSet
    rw [Measure.real, ← h1, hpre, h2, Measure.real]
  rw [hvol_eq]
  let w : ℝ → ℝ := fun y ↦ 1 - 2 * |y| / Real.sqrt 3
  have hw_cont : Continuous w :=
    continuous_const.sub ((continuous_const.mul continuous_abs).div_const _)
  have hab : -(Real.sqrt 3 / 4) ≤ Real.sqrt 3 / 4 := by linarith
  rw [volume_real_horiz_slice S hS_open.measurableSet (-(Real.sqrt 3 / 4)) (Real.sqrt 3 / 4)
    hab w hw_cont]
  · have hsplit : ∫ y in (-(Real.sqrt 3 / 4))..(Real.sqrt 3 / 4), w y =
        (∫ y in (-(Real.sqrt 3 / 4))..0, w y) + (∫ y in (0 : ℝ)..(Real.sqrt 3 / 4), w y) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable _ _) (hw_cont.intervalIntegrable _ _)).symm
    rw [hsplit]
    have hint1 : ∫ y in (-(Real.sqrt 3 / 4))..0, w y =
        (0 + 0 ^ 2 / Real.sqrt 3) -
          (-(Real.sqrt 3 / 4) + (-(Real.sqrt 3 / 4)) ^ 2 / Real.sqrt 3) := by
      have heq : Set.EqOn w (fun y ↦ 1 + 2 * y / Real.sqrt 3)
          (Set.uIcc (-(Real.sqrt 3 / 4)) 0) := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        simp only [w, abs_of_nonpos hy.2]; ring
      rw [intervalIntegral.integral_congr heq]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t + t ^ 2 / Real.sqrt 3)
        (f' := fun y : ℝ ↦ 1 + 2 * y / Real.sqrt 3) (fun y _ ↦ ?_)
        ((continuous_const.add
          ((continuous_const.mul continuous_id).div_const _)).intervalIntegrable _ _)
      have hd1 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / Real.sqrt 3)
          (1 + (2 * y ^ 1) / Real.sqrt 3) y :=
        HasDerivAt.add (hasDerivAt_id y) (HasDerivAt.div_const (hasDerivAt_pow 2 y) _)
      simpa [pow_one] using hd1
    have hint2 : ∫ y in (0 : ℝ)..(Real.sqrt 3 / 4), w y =
        (Real.sqrt 3 / 4 - (Real.sqrt 3 / 4) ^ 2 / Real.sqrt 3) - (0 - 0 ^ 2 / Real.sqrt 3) := by
      have heq : Set.EqOn w (fun y ↦ 1 - 2 * y / Real.sqrt 3)
          (Set.uIcc 0 (Real.sqrt 3 / 4)) := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        simp only [w, abs_of_nonneg hy.1]
      rw [intervalIntegral.integral_congr heq]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t - t ^ 2 / Real.sqrt 3)
        (f' := fun y : ℝ ↦ 1 - 2 * y / Real.sqrt 3) (fun y _ ↦ ?_)
        ((continuous_const.sub
          ((continuous_const.mul continuous_id).div_const _)).intervalIntegrable _ _)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / Real.sqrt 3)
          (1 - (2 * y ^ 1) / Real.sqrt 3) y :=
        HasDerivAt.sub (hasDerivAt_id y) (HasDerivAt.div_const (hasDerivAt_pow 2 y) _)
      simpa [pow_one] using hd2
    rw [hint1, hint2]
    field_simp [ne_of_gt hsqrt]
    nlinarith
  · intro y hy
    simp only [Set.mem_Icc] at hy
    have habs : |y| ≤ Real.sqrt 3 / 4 := abs_le.mpr hy
    simp only [w, sub_nonneg]
    rw [div_le_one hsqrt]
    linarith
  · intro y hy
    ext x
    simp only [Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hy (abs_le.mp (le_of_lt hx.1))
  · intro y hy
    simp only [Set.mem_Ioo] at hy
    have hslice : {x | (x, y) ∈ S} =
        Set.Ioo (-(1 / 2 - |y| / Real.sqrt 3)) (1 / 2 - |y| / Real.sqrt 3) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
      constructor
      · intro hx
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
          constructor <;> nlinarith [mul_div_cancel₀ y (ne_of_gt hsqrt)]
        · rw [abs_of_nonpos hy0]
          constructor <;> nlinarith [mul_div_cancel₀ (-y) (ne_of_gt hsqrt)]
      · intro hx
        refine ⟨⟨hy.1, hy.2⟩, ?_, ?_⟩
        · rcases le_total 0 y with hy0 | hy0
          · rw [abs_of_nonneg hy0] at hx
            constructor <;> nlinarith [mul_div_cancel₀ y (ne_of_gt hsqrt)]
          · rw [abs_of_nonpos hy0] at hx
            constructor <;> nlinarith [mul_div_cancel₀ (-y) (ne_of_gt hsqrt)]
        · rcases le_total 0 y with hy0 | hy0
          · rw [abs_of_nonneg hy0] at hx
            constructor <;> nlinarith [mul_div_cancel₀ y (ne_of_gt hsqrt)]
          · rw [abs_of_nonpos hy0] at hx
            constructor <;> nlinarith [mul_div_cancel₀ (-y) (ne_of_gt hsqrt)]
    rw [hslice, Real.volume_Ioo]
    congr 1
    simp only [w]
    ring

/-- The Lebesgue area of an upright equilateral triangle of side length `L > 0` is
`√3 / 4 * L ^ 2`. -/
theorem volume_real_uprightEquilateral (p₀ : EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : 0 < L) :
    volume.real (uprightEquilateral p₀ L) = Real.sqrt 3 / 4 * L ^ 2 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let S : Set (ℝ × ℝ) :=
    {q | 0 ≤ q.2 ∧ 0 ≤ Real.sqrt 3 * q.1 - q.2 ∧ 0 ≤ Real.sqrt 3 * (L - q.1) - q.2}
  have hS_closed : IsClosed S := by
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_const
          ((continuous_const.mul continuous_fst).sub continuous_snd)).inter
       (isClosed_le continuous_const
          ((continuous_const.mul (continuous_const.sub continuous_fst)).sub
            continuous_snd)))
  have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + p₀) ⁻¹' uprightEquilateral p₀ L =
      planeEquiv ⁻¹' S := by
    ext p
    simp [S, planeEquiv_apply]
  have hvol_eq : volume.real (uprightEquilateral p₀ L) = volume.real S := by
    have h1 : volume ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p + p₀) ⁻¹'
        uprightEquilateral p₀ L) = volume (uprightEquilateral p₀ L) :=
      measure_preimage_add_right volume p₀ (uprightEquilateral p₀ L)
    have h2 : volume (planeEquiv ⁻¹' S) = volume S :=
      measurePreserving_planeEquiv.measure_preimage hS_closed.nullMeasurableSet
    rw [Measure.real, ← h1, hpre, h2, Measure.real]
  rw [hvol_eq]
  let w : ℝ → ℝ := fun y ↦ L - 2 * y / Real.sqrt 3
  have hw_cont : Continuous w :=
    continuous_const.sub ((continuous_const.mul continuous_id).div_const _)
  have hab : (0 : ℝ) ≤ Real.sqrt 3 * L / 2 := by positivity
  rw [volume_real_horiz_slice S hS_closed.measurableSet 0 (Real.sqrt 3 * L / 2) hab w hw_cont]
  · have hint : ∫ y in (0 : ℝ)..(Real.sqrt 3 * L / 2), w y =
        (L * (Real.sqrt 3 * L / 2) - (Real.sqrt 3 * L / 2) ^ 2 / Real.sqrt 3) -
          (L * 0 - 0 ^ 2 / Real.sqrt 3) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ L * t - t ^ 2 / Real.sqrt 3)
        (f' := w) (fun y _ ↦ ?_)
        (hw_cont.intervalIntegrable _ _)
      have hd : HasDerivAt (fun t : ℝ ↦ L * t - t ^ 2 / Real.sqrt 3)
          (L * 1 - (2 * y ^ 1) / Real.sqrt 3) y :=
        HasDerivAt.sub (HasDerivAt.const_mul L (hasDerivAt_id y))
          (HasDerivAt.div_const (hasDerivAt_pow 2 y) _)
      simpa [w, pow_one] using hd
    rw [hint]
    field_simp [ne_of_gt hsqrt]
    nlinarith
  · intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [w, sub_nonneg]
    rw [div_le_iff₀ hsqrt]
    linarith
  · intro y hy
    ext x
    simp only [Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false]
    intro hx
    apply hy
    refine ⟨hx.1, ?_⟩
    linarith [hx.2.1, hx.2.2]
  · intro y hy
    simp only [Set.mem_Ioo] at hy
    have hslice : {x | (x, y) ∈ S} = Set.Icc (y / Real.sqrt 3) (L - y / Real.sqrt 3) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · intro hx
        constructor <;> nlinarith [mul_div_cancel₀ y (ne_of_gt hsqrt)]
      · intro hx
        refine ⟨le_of_lt hy.1, ?_, ?_⟩ <;> nlinarith [mul_div_cancel₀ y (ne_of_gt hsqrt)]
    rw [hslice, Real.volume_Icc]
    congr 1
    simp only [w]
    ring

/-- **12th USAJMO Problem 3**: If `n` inverted unit equilateral triangles inside an upright
equilateral triangle of side length `L > 0` have pairwise disjoint interiors, then
`(n : ℝ) ≤ 2 / 3 * L ^ 2`. -/
theorem problem3_upper_bound {p₀ : EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hL : 0 < L)
    {n : ℕ} {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hsub : ∀ i, invertedUnitTriangle (c i) ⊆ uprightEquilateral p₀ L)
    (hdisj : Pairwise fun i j ↦
      Disjoint (interior (invertedUnitTriangle (c i)))
        (interior (invertedUnitTriangle (c j)))) :
    (n : ℝ) ≤ 2 / 3 * L ^ 2 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let H : Fin n → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ interior (inscribedHexagon (c i))
  have hH_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (H i) :=
    fun _ _ ↦ isOpen_interior.measurableSet
  have hH_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint H := by
    intro i _ j _ hij
    exact disjoint_interior_inscribedHexagon_of_disjoint_interior_invertedUnitTriangle
      (hdisj hij)
  have hH_sub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), H i) ⊆ uprightEquilateral p₀ L := by
    intro p hp
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    exact inscribedHexagon_subset_uprightEquilateral (hsub i) (interior_subset hi)
  have hvol_le : volume (⋃ i ∈ (Finset.univ : Finset (Fin n)), H i) ≤
      volume (uprightEquilateral p₀ L) :=
    measure_mono hH_sub
  rw [measure_biUnion_finset hH_disj hH_meas] at hvol_le
  have hfin_tri : volume (uprightEquilateral p₀ L) ≠ ⊤ := by
    intro htop
    have h0 : volume.real (uprightEquilateral p₀ L) = 0 := by simp [Measure.real, htop]
    rw [volume_real_uprightEquilateral p₀ hL] at h0
    have hpos : 0 < Real.sqrt 3 / 4 * L ^ 2 := by positivity
    linarith
  have hfin_sum : (∑ i : Fin n, volume (H i)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_tri hvol_le
  have hreal_le : (∑ i : Fin n, volume (H i)).toReal ≤
      volume.real (uprightEquilateral p₀ L) :=
    ENNReal.toReal_mono hfin_tri hvol_le
  rw [ENNReal.toReal_sum (fun i _ ↦ ne_top_of_le_ne_top hfin_sum
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)))] at hreal_le
  have hterm : ∀ i : Fin n, (volume (H i)).toReal = 3 * Real.sqrt 3 / 8 :=
    fun i ↦ volume_real_interior_inscribedHexagon (c i)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hreal_le
  rw [volume_real_uprightEquilateral p₀ hL] at hreal_le
  have hmul : (n : ℝ) * (3 * Real.sqrt 3 / 8) * (8 / (3 * Real.sqrt 3)) ≤
      (Real.sqrt 3 / 4 * L ^ 2) * (8 / (3 * Real.sqrt 3)) :=
    mul_le_mul_of_nonneg_right hreal_le (by positivity)
  have hcancel1 : (n : ℝ) * (3 * Real.sqrt 3 / 8) * (8 / (3 * Real.sqrt 3)) = (n : ℝ) := by
    field_simp [ne_of_gt hsqrt]
  have hcancel2 : (Real.sqrt 3 / 4 * L ^ 2) * (8 / (3 * Real.sqrt 3)) = 2 / 3 * L ^ 2 := by
    field_simp [ne_of_gt hsqrt]; ring
  linarith

private noncomputable def honeycombCenter (a b : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  mkVec ((3 / 2 : ℝ) * a + (3 / 4 : ℝ) * b) ((Real.sqrt 3 / 4) * b)

private lemma honeycombCenter_injective :
    Function.Injective (Function.uncurry honeycombCenter) := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hx := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hy := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [Function.uncurry, honeycombCenter, mkVec_zero, mkVec_one] at hx hy
  have hb_eq : (b₁ : ℝ) = b₂ := by nlinarith
  have hb : b₁ = b₂ := Int.cast_injective hb_eq
  subst hb
  have ha_eq : (a₁ : ℝ) = a₂ := by linarith
  have ha : a₁ = a₂ := Int.cast_injective ha_eq
  subst ha
  rfl

private lemma honeycombCenter_diff_not_mem_openUnitHexagon {a₁ b₁ a₂ b₂ : ℤ}
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    honeycombCenter a₂ b₂ - honeycombCenter a₁ b₁ ∉ openUnitHexagon := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro hd
  simp only [mem_openUnitHexagon_iff, honeycombCenter, PiLp.sub_apply, mkVec_zero, mkVec_one,
    abs_lt] at hd
  set da : ℤ := a₂ - a₁
  set db : ℤ := b₂ - b₁
  have hda : (da : ℝ) = (a₂ : ℝ) - a₁ := Int.cast_sub a₂ a₁
  have hdb : (db : ℝ) = (b₂ : ℝ) - b₁ := Int.cast_sub b₂ b₁
  have hy_lt : (db : ℝ) < 2 := by nlinarith
  have hy_gt : (-2 : ℝ) < db := by nlinarith
  have hA_lt : (3 * da + 2 * db : ℝ) < 2 := by nlinarith
  have hA_gt : (-2 : ℝ) < 3 * da + 2 * db := by nlinarith
  have hB_lt : (3 * da + db : ℝ) < 2 := by nlinarith
  have hB_gt : (-2 : ℝ) < 3 * da + db := by nlinarith
  have hy_int : -2 < db ∧ db < 2 := ⟨by exact_mod_cast hy_gt, by exact_mod_cast hy_lt⟩
  have hA_int : -2 < 3 * da + 2 * db ∧ 3 * da + 2 * db < 2 := by
    exact ⟨by exact_mod_cast hA_gt, by exact_mod_cast hA_lt⟩
  have hB_int : -2 < 3 * da + db ∧ 3 * da + db < 2 := by
    exact ⟨by exact_mod_cast hB_gt, by exact_mod_cast hB_lt⟩
  have hzero : da = 0 ∧ db = 0 := by omega
  apply hne
  ext <;> simp only [da, db] at hzero <;> omega

private lemma honeycomb_invertedUnitTriangle_subset {m : ℕ} {a b : ℤ}
    (hb : 2 ≤ b) (hL : 1 - b ≤ 3 * a) (hR : 3 * a + 2 * b ≤ 6 * (m : ℤ) - 1) :
    invertedUnitTriangle (honeycombCenter a b) ⊆ uprightEquilateral 0 (3 * (m : ℝ)) := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL' : (1 : ℝ) ≤ 3 * (a : ℝ) + b := by exact_mod_cast (show 1 ≤ 3 * a + b by omega)
  have hR' : 3 * (a : ℝ) + 2 * (b : ℝ) ≤ 6 * (m : ℝ) - 1 := by exact_mod_cast hR
  intro p hp
  simp only [mem_invertedUnitTriangle_iff, honeycombCenter, mkVec_zero, mkVec_one] at hp
  simp only [mem_uprightEquilateral_iff, PiLp.zero_apply, sub_zero]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private def rowLatticePairs (m : ℕ) (b : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ((3 - b) / 3) ((6 * (m : ℤ) - 1 - 2 * b) / 3)).image (fun a ↦ (a, b))

private lemma card_rowLatticePairs {m : ℕ} {b : ℤ} (hb : b ≤ 6 * (m : ℤ) - 5) :
    (6 * (m : ℤ) - 3 - b) ≤ 3 * ((rowLatticePairs m b).card : ℤ) := by
  have hinj : Function.Injective (fun a : ℤ ↦ (a, b)) := fun a₁ a₂ h ↦ (Prod.mk.inj h).1
  rw [rowLatticePairs, Finset.card_image_of_injective _ hinj, Int.card_Icc]
  set lo : ℤ := (3 - b) / 3
  set hi : ℤ := (6 * (m : ℤ) - 1 - 2 * b) / 3
  have hlo : 3 * lo ≤ 3 - b := by omega
  have hhi : 6 * (m : ℤ) - 3 - 2 * b ≤ 3 * hi := by omega
  have hnonneg : 0 ≤ hi + 1 - lo := by omega
  have hcast : (((hi + 1 - lo).toNat : ℕ) : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnonneg
  omega

private def honeycombLatticeFinset (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (6 * m - 6)).biUnion (fun k ↦ rowLatticePairs m ((k : ℤ) + 2))

private lemma mem_honeycombLatticeFinset {m : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ honeycombLatticeFinset m) :
    2 ≤ p.2 ∧ 1 - p.2 ≤ 3 * p.1 ∧ 3 * p.1 + 2 * p.2 ≤ 6 * (m : ℤ) - 1 := by
  simp only [honeycombLatticeFinset, Finset.mem_biUnion, Finset.mem_range, rowLatticePairs,
    Finset.mem_image, Finset.mem_Icc] at hp
  obtain ⟨k, hk, a, ⟨hlo, hhi⟩, rfl⟩ := hp
  dsimp only
  omega

private lemma card_honeycombLatticeFinset {m : ℕ} (hm : 2 ≤ m) :
    6 * m ^ 2 - 9 * m + 3 ≤ (honeycombLatticeFinset m).card := by
  have hdisj : (Finset.range (6 * m - 6) : Set ℕ).PairwiseDisjoint
      (fun k ↦ rowLatticePairs m ((k : ℤ) + 2)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [rowLatticePairs, Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    have := (Prod.mk.inj h2).2
    omega
  rw [honeycombLatticeFinset, Finset.card_biUnion hdisj]
  have hterm : ∀ k ∈ Finset.range (6 * m - 6),
      (6 * (m : ℤ) - 5 - (k : ℤ)) ≤ 3 * ((rowLatticePairs m ((k : ℤ) + 2)).card : ℤ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hm6 : 6 ≤ 6 * m := by omega
    have hle : (k : ℤ) + 2 ≤ 6 * (m : ℤ) - 5 := by omega
    linarith [card_rowLatticePairs (m := m) hle]
  have hsum_le : ∑ k ∈ Finset.range (6 * m - 6), (6 * (m : ℤ) - 5 - (k : ℤ)) ≤
      3 * ((∑ k ∈ Finset.range (6 * m - 6), (rowLatticePairs m ((k : ℤ) + 2)).card : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  set N : ℕ := 6 * m - 6
  have hm6 : 6 ≤ 6 * m := by linarith
  have hsum_eval : ∑ k ∈ Finset.range N, (6 * (m : ℤ) - 5 - (k : ℤ)) =
      (N : ℤ) * (6 * (m : ℤ) - 5) - ((N * (N - 1) / 2 : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Nat.cast_sum, Finset.sum_range_id]
  have hN_cast : (N : ℤ) = 6 * (m : ℤ) - 6 := by
    simp only [N]
    omega
  have hdiv2 : 2 * ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
    have heven : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
    have hmul := Nat.mul_div_cancel' heven
    have hcast : ((N * (N - 1) : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      have : 1 ≤ N := by simp only [N]; omega
      rw [Nat.cast_mul, Nat.cast_sub this, Nat.cast_one]
    linarith [show (2 : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) = ((N * (N - 1) : ℕ) : ℤ) by
      exact_mod_cast hmul]
  have hquad : 3 * ((∑ k ∈ Finset.range N, (rowLatticePairs m ((k : ℤ) + 2)).card : ℕ) : ℤ) ≥
      3 * (6 * (m : ℤ) ^ 2 - 9 * (m : ℤ) + 3) := by
    nlinarith [hsum_le, hsum_eval, hN_cast, hdiv2]
  have hnat : 6 * m ^ 2 - 9 * m + 3 ≤
      ∑ k ∈ Finset.range N, (rowLatticePairs m ((k : ℤ) + 2)).card := by
    have h1 : 9 * m ≤ 6 * m ^ 2 := by nlinarith
    have hle_int : (6 * (m : ℤ) ^ 2 - 9 * (m : ℤ) + 3) ≤
        ((∑ k ∈ Finset.range N, (rowLatticePairs m ((k : ℤ) + 2)).card : ℕ) : ℤ) := by
      linarith
    have hcast : ((6 * m ^ 2 - 9 * m + 3 : ℕ) : ℤ) = 6 * (m : ℤ) ^ 2 - 9 * (m : ℤ) + 3 := by
      rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_pow]
      push_cast
      ring
    exact Nat.cast_le.mp (hcast ▸ hle_int)
  exact hnat

/-- **Sharpness Remark for 12th USAJMO Problem 3**: The constant `2 / 3` is best possible. For
every `ε > 0`, there exist `L > 0`, `n : ℕ`, and `n` anchors producing pairwise
interior-disjoint inverted unit equilateral triangles inside `uprightEquilateral 0 L` with
`(2 / 3 - ε) * L ^ 2 ≤ (n : ℝ)`. -/
theorem problem3_sharpness {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ n : ℕ, ∃ c : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i, invertedUnitTriangle (c i) ⊆ uprightEquilateral 0 L) ∧
      (Pairwise fun i j ↦
        Disjoint (interior (invertedUnitTriangle (c i)))
          (interior (invertedUnitTriangle (c j)))) ∧
      (2 / 3 - ε) * L ^ 2 ≤ (n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max 2 k
  have hm2 : 2 ≤ m := le_max_left 2 k
  have hmk : (k : ℝ) ≤ m := by exact_mod_cast le_max_right 2 k
  have hm_pos : (0 : ℝ) < m := by positivity
  have hεm : 1 ≤ ε * (m : ℝ) := by
    have h1 : 1 / ε < (m : ℝ) := lt_of_lt_of_le hk hmk
    have h2 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  let S : Finset (ℤ × ℤ) := honeycombLatticeFinset m
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  refine ⟨3 * (m : ℝ), by positivity, S.card,
    fun i ↦ honeycombCenter (e i).1.1 (e i).1.2, ?_, ?_, ?_⟩
  · intro i
    have hmem := mem_honeycombLatticeFinset (e i).2
    exact honeycomb_invertedUnitTriangle_subset hmem.1 hmem.2.1 hmem.2.2
  · intro i j hij
    rw [disjoint_interior_invertedUnitTriangle_iff]
    apply honeycombCenter_diff_not_mem_openUnitHexagon
    intro heq
    apply hij
    apply e.injective
    exact Subtype.ext (Prod.ext (congr_arg Prod.fst heq) (congr_arg Prod.snd heq))
  · have hcard : (6 * (m : ℝ) ^ 2 - 9 * (m : ℝ) + 3) ≤ (S.card : ℝ) := by
      have h1 : 9 * m ≤ 6 * m ^ 2 := by nlinarith
      have hnat := card_honeycombLatticeFinset hm2
      have hcast : ((6 * m ^ 2 - 9 * m + 3 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul] at hcast
    have hεm2 : 9 * (m : ℝ) ≤ 9 * ε * (m : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hεm (show (0 : ℝ) ≤ 9 * (m : ℝ) by positivity)]
    nlinarith

end

end Papers.arxiv_2406_11094
