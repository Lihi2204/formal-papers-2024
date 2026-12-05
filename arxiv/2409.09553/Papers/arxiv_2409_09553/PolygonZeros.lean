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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_09553.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Papers.arxiv_2409_09553.PolygonTriangulation
import Papers.arxiv_2409_09553.SectorCover
import Papers.arxiv_2409_09553.SectorBalls
import Papers.arxiv_2409_09553.TangentCore
import Papers.arxiv_2409_09553.TangentBounds

/-!
# Zeros of Constrained Polynomials in Polygons Inscribed in the Unit Circle

This module formalizes Theorem 3.3 of Tamás Erdélyi, *The number of real zeros of polynomials
with constrained coefficients* (`arXiv:2409.09553`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_09553.sectorTriangle_zeroCount_le`: $O(n^{1/2})$ zero-count bound for
  constrained polynomials ($M = 1$) in a fundamental sector triangle with vertices $0$, $w$, and
  $w^{-1}$, where $w = e^{i\alpha}$ and $\alpha \in (0, \pi / 3]$.
* `Papers.arxiv_2409_09553.theorem_3_3`: Theorem 3.3, bounding the number of zeros of any
  constrained polynomial ($M = 1$) in the convex hull of any finite vertex set on the unit
  circle by $\eta n^{1/2}$.
* `Papers.arxiv_2409_09553.theorem_3_3_interior`: immediate corollary for the open interior of
  any polygon with vertices on the unit circle.
* `Papers.arxiv_2409_09553.headline_hypotheses_nonvacuous_witness`: unconditional
  non-degenerate joint-hypothesis witness for `IsConstrainedPoly` and the parameters of
  Theorems 3.1–3.3.

## Source correspondence

* `main.tex` (Section 3 lines 122–126 and Section 5 lines
  361–373): `sectorTriangle_zeroCount_le`, `theorem_3_3`, `theorem_3_3_interior`.
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-- Core sector-triangle bound (proof of Theorem 3.3, `main.tex:361-373`): for `w = exp (α * I)`
with `α ∈ (0, π / 3]`, any constrained polynomial `P` with `M = 1` has at most `η_α * n ^ (1 / 2)`
zeros in the triangle `convexHull ℝ ({0, w, w⁻¹} : Set ℂ)`. -/
theorem sectorTriangle_zeroCount_le {α : ℝ} (hα : α ∈ Set.Ioc 0 (Real.pi / 3)) :
    let w := Complex.exp ((α : ℝ) * Complex.I)
    ∃ η > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
      (zeroCountIn P (convexHull ℝ ({0, w, w⁻¹} : Set ℂ)) : ℝ) ≤ η * (n : ℝ) ^ (1 / 2 : ℝ) := by
  intro w
  set x₀ := Real.cos α + (1 - Real.cos α) / 2
  set γ := min (1 / 4) ((1 - x₀ ^ 2) / (2 * (1 - x₀ * Real.cos α)))
  set β := 4 / (Real.sin α) ^ 2 + 2
  obtain ⟨N₀, hN₀_ge, hγ_pos, hγ_le, hβ_gt, hγ_dist, hcov⟩ := exists_sector_parameters hα
  obtain ⟨c₆, hc₆_pos, hlem48⟩ := lemma_4_8
  have hr_mem : 1 - γ ∈ Set.Icc (3 / 4) 1 := ⟨by linarith, by linarith⟩
  have hr_lt : 1 - γ < 1 := by linarith
  obtain ⟨cr, hcr_pos, hlem49⟩ := lemma_4_9 hr_mem hr_lt
  refine ⟨max (N₀ : ℝ) (2 * c₆ * (1 + β) + 2 * cr), by positivity, fun {n} {P} hP ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP.natDegree_le
    have hzc0 : zeroCountIn P (convexHull ℝ ({0, w, w⁻¹} : Set ℂ)) = 0 :=
      Nat.eq_zero_of_le_zero ((zeroCountIn_le_natDegree hP.ne_zero _).trans_eq hdeg0)
    rw [hzc0]
    simp
  · by_cases hn_lt : n < N₀
    · have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_le_N₀ : (n : ℝ) ≤ N₀ := Nat.cast_le.mpr hn_lt.le
      have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ N₀ := by
        have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        exact h1.trans hn_le_N₀
      calc
        (zeroCountIn P (convexHull ℝ ({0, w, w⁻¹} : Set ℂ)) : ℝ)
          ≤ (P.natDegree : ℝ) := Nat.cast_le.mpr (zeroCountIn_le_natDegree hP.ne_zero _)
        _ ≤ (n : ℝ) := Nat.cast_le.mpr hP.natDegree_le
        _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_real_pos]
          norm_num
        _ ≤ (N₀ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hn_real_pos.le _)
        _ ≤ max (N₀ : ℝ) (2 * c₆ * (1 + β) + 2 * cr) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_real_pos.le _)
    · push Not at hn_lt
      obtain ⟨hε_pos, hε14, _, _, hballs⟩ := hcov n hn_lt
      set ε := (n : ℝ) ^ (-(1 / 2 : ℝ))
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I α
      have hwinv_norm : ‖w⁻¹‖ = 1 := by simp [hw_norm]
      have hn_mul_ε : (n : ℝ) * ε = (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          (n : ℝ) * ε = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add hn_real_pos _ _).symm
          _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      have hε_inv : ε⁻¹ = (n : ℝ) ^ (1 / 2 : ℝ) := by
        simp only [ε, ← Real.rpow_neg hn_real_pos.le, neg_neg]
      have hS₁ : (zeroCountIn P (Metric.closedBall w (β * ε)) : ℝ) ≤
          c₆ * (1 + β) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hβ_pos : 0 < β := zero_lt_two.trans hβ_gt
        have h1 := hlem48 hP hw_norm (mul_pos hβ_pos hε_pos)
        calc
          (zeroCountIn P (Metric.closedBall w (β * ε)) : ℝ)
            ≤ c₆ * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * (β * ε)) := h1
          _ = c₆ * ((n : ℝ) ^ (1 / 2 : ℝ) + β * ((n : ℝ) * ε)) := by ring
          _ = c₆ * (1 + β) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hn_mul_ε]; ring
      have hS₂ : (zeroCountIn P (Metric.closedBall w⁻¹ (β * ε)) : ℝ) ≤
          c₆ * (1 + β) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hβ_pos : 0 < β := zero_lt_two.trans hβ_gt
        have h2 := hlem48 hP hwinv_norm (mul_pos hβ_pos hε_pos)
        calc
          (zeroCountIn P (Metric.closedBall w⁻¹ (β * ε)) : ℝ)
            ≤ c₆ * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * (β * ε)) := h2
          _ = c₆ * ((n : ℝ) ^ (1 / 2 : ℝ) + β * ((n : ℝ) * ε)) := by ring
          _ = c₆ * (1 + β) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hn_mul_ε]; ring
      have hball₃ : Metric.closedBall ((γ : ℂ) * w) (1 - γ) ⊆ Metric.closedBall (0 : ℂ) 1 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        calc
          ‖z - 0‖ = ‖(z - (γ : ℂ) * w) + (γ : ℂ) * w‖ := by ring_nf
          _ ≤ ‖z - (γ : ℂ) * w‖ + ‖(γ : ℂ) * w‖ := norm_add_le _ _
          _ ≤ (1 - γ) + γ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hw_norm, mul_one]
            linarith
          _ = 1 := by ring
      have htouch₃ : (Metric.sphere ((γ : ℂ) * w) (1 - γ) ∩ Metric.sphere (0 : ℂ) 1).Nonempty := by
        refine ⟨w, ?_, ?_⟩
        · rw [mem_sphere_iff_norm]
          have : w - (γ : ℂ) * w = ((1 - γ : ℝ) : ℂ) * w := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one]
            ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw_norm,
            mul_one]
        · rw [mem_sphere_zero_iff_norm]
          exact hw_norm
      have hS₃ : (zeroCountIn P (Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε)) : ℝ) ≤
          cr * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hε_lt : ε < 1 - γ := by linarith
        have h3 := hlem49 hP hball₃ htouch₃ hε_pos hε_lt
        rw [hε_inv] at h3
        exact h3
      have hball₄ : Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ) ⊆ Metric.closedBall (0 : ℂ) 1 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        calc
          ‖z - 0‖ = ‖(z - (γ : ℂ) * w⁻¹) + (γ : ℂ) * w⁻¹‖ := by ring_nf
          _ ≤ ‖z - (γ : ℂ) * w⁻¹‖ + ‖(γ : ℂ) * w⁻¹‖ := norm_add_le _ _
          _ ≤ (1 - γ) + γ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hwinv_norm, mul_one]
            linarith
          _ = 1 := by ring
      have htouch₄ :
          (Metric.sphere ((γ : ℂ) * w⁻¹) (1 - γ) ∩ Metric.sphere (0 : ℂ) 1).Nonempty := by
        refine ⟨w⁻¹, ?_, ?_⟩
        · rw [mem_sphere_iff_norm]
          have : w⁻¹ - (γ : ℂ) * w⁻¹ = ((1 - γ : ℝ) : ℂ) * w⁻¹ := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one]
            ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hwinv_norm,
            mul_one]
        · rw [mem_sphere_zero_iff_norm]
          exact hwinv_norm
      have hS₄ : (zeroCountIn P (Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ - ε)) : ℝ) ≤
          cr * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hε_lt : ε < 1 - γ := by linarith
        have h4 := hlem49 hP hball₄ htouch₄ hε_pos hε_lt
        rw [hε_inv] at h4
        exact h4
      have hmono : (zeroCountIn P (convexHull ℝ ({0, w, w⁻¹} : Set ℂ)) : ℝ) ≤
          (zeroCountIn P (Metric.closedBall w (β * ε)) : ℝ) +
          (zeroCountIn P (Metric.closedBall w⁻¹ (β * ε)) : ℝ) +
          (zeroCountIn P (Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε)) : ℝ) +
          (zeroCountIn P (Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ - ε)) : ℝ) := by
        have hballs' : convexHull ℝ ({0, w, w⁻¹} : Set ℂ) ⊆
            Metric.closedBall w (β * ε) ∪
            Metric.closedBall w⁻¹ (β * ε) ∪
            Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε) ∪
            Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ - ε) := hballs
        have hm := zeroCountIn_mono P hballs'
        have hu1 := zeroCountIn_union_le P
          (Metric.closedBall w (β * ε) ∪ Metric.closedBall w⁻¹ (β * ε) ∪
            Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε))
          (Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ - ε))
        have hu2 := zeroCountIn_union_le P
          (Metric.closedBall w (β * ε) ∪ Metric.closedBall w⁻¹ (β * ε))
          (Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε))
        have hu3 := zeroCountIn_union_le P
          (Metric.closedBall w (β * ε))
          (Metric.closedBall w⁻¹ (β * ε))
        have hnat : zeroCountIn P (convexHull ℝ ({0, w, w⁻¹} : Set ℂ)) ≤
            zeroCountIn P (Metric.closedBall w (β * ε)) +
            zeroCountIn P (Metric.closedBall w⁻¹ (β * ε)) +
            zeroCountIn P (Metric.closedBall ((γ : ℂ) * w) (1 - γ - ε)) +
            zeroCountIn P (Metric.closedBall ((γ : ℂ) * w⁻¹) (1 - γ - ε)) := by omega
        exact_mod_cast hnat
      have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_real_pos.le _
      calc
        (zeroCountIn P (convexHull ℝ ({0, w, w⁻¹} : Set ℂ)) : ℝ)
          ≤ c₆ * (1 + β) * (n : ℝ) ^ (1 / 2 : ℝ) + c₆ * (1 + β) * (n : ℝ) ^ (1 / 2 : ℝ) +
              cr * (n : ℝ) ^ (1 / 2 : ℝ) + cr * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
        _ = (2 * c₆ * (1 + β) + 2 * cr) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ max (N₀ : ℝ) (2 * c₆ * (1 + β) + 2 * cr) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn

private lemma zero_pair_zeroCount_le {u v : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1) (hv : v ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ η > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
      (zeroCountIn P (convexHull ℝ ({0, u, v} : Set ℂ)) : ℝ) ≤ η * (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨u₁, u₂, α₁, hα₁, α₂, hα₂, hu₁, hu₂, hcov⟩ := exists_sector_cover hu hv
  obtain ⟨η₁, hη₁, hsec₁⟩ := sectorTriangle_zeroCount_le hα₁
  obtain ⟨η₂, hη₂, hsec₂⟩ := sectorTriangle_zeroCount_le hα₂
  refine ⟨η₁ + η₂, add_pos hη₁ hη₂, fun {n} {P} hP ↦ ?_⟩
  have hm := zeroCountIn_mono P hcov
  have hu := zeroCountIn_union_le P
    ((fun z ↦ u₁ * z) '' convexHull ℝ ({0, Complex.exp ((α₁ : ℝ) * Complex.I),
      (Complex.exp ((α₁ : ℝ) * Complex.I))⁻¹} : Set ℂ))
    ((fun z ↦ u₂ * z) '' convexHull ℝ ({0, Complex.exp ((α₂ : ℝ) * Complex.I),
      (Complex.exp ((α₂ : ℝ) * Complex.I))⁻¹} : Set ℂ))
  have hr₁ : (zeroCountIn P ((fun z ↦ u₁ * z) ''
      convexHull ℝ ({0, Complex.exp ((α₁ : ℝ) * Complex.I),
        (Complex.exp ((α₁ : ℝ) * Complex.I))⁻¹} : Set ℂ)) : ℝ) ≤
      η₁ * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hrot := zeroCountIn_image_mul_le_comp_unit hP.ne_zero hu₁
      (convexHull ℝ ({0, Complex.exp ((α₁ : ℝ) * Complex.I),
        (Complex.exp ((α₁ : ℝ) * Complex.I))⁻¹} : Set ℂ))
    exact (Nat.cast_le.mpr hrot).trans (hsec₁ (hP.comp_unit_smul_X hu₁))
  have hr₂ : (zeroCountIn P ((fun z ↦ u₂ * z) ''
      convexHull ℝ ({0, Complex.exp ((α₂ : ℝ) * Complex.I),
        (Complex.exp ((α₂ : ℝ) * Complex.I))⁻¹} : Set ℂ)) : ℝ) ≤
      η₂ * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hrot := zeroCountIn_image_mul_le_comp_unit hP.ne_zero hu₂
      (convexHull ℝ ({0, Complex.exp ((α₂ : ℝ) * Complex.I),
        (Complex.exp ((α₂ : ℝ) * Complex.I))⁻¹} : Set ℂ))
    exact (Nat.cast_le.mpr hrot).trans (hsec₂ (hP.comp_unit_smul_X hu₂))
  have hcast : (zeroCountIn P (convexHull ℝ ({0, u, v} : Set ℂ)) : ℝ) ≤
      (zeroCountIn P ((fun z ↦ u₁ * z) ''
        convexHull ℝ ({0, Complex.exp ((α₁ : ℝ) * Complex.I),
          (Complex.exp ((α₁ : ℝ) * Complex.I))⁻¹} : Set ℂ)) : ℝ) +
      (zeroCountIn P ((fun z ↦ u₂ * z) ''
        convexHull ℝ ({0, Complex.exp ((α₂ : ℝ) * Complex.I),
          (Complex.exp ((α₂ : ℝ) * Complex.I))⁻¹} : Set ℂ)) : ℝ) := by
    exact_mod_cast hm.trans hu
  linarith [show (η₁ + η₂) * (n : ℝ) ^ (1 / 2 : ℝ) =
    η₁ * (n : ℝ) ^ (1 / 2 : ℝ) + η₂ * (n : ℝ) ^ (1 / 2 : ℝ) by ring]

private lemma zeroCountIn_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℂ) (P : ℂ[X]) :
    zeroCountIn P (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, zeroCountIn P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zeroCountIn_def]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (zeroCountIn_union_le P (f a) (⋃ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- Theorem 3.3 (`main.tex:122-126` and `361-373`): for any finite set `V` of vertices on the
unit circle, there exists a constant `η > 0` depending only on `V` such that every polynomial
`P` of the form (1.1) with `M = 1` has at most `η * n ^ (1 / 2)` zeros in the closed polygon
`convexHull ℝ (V : Set ℂ)`. -/
theorem theorem_3_3 {V : Finset ℂ} (hV : ∀ v ∈ V, v ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ η > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
      (zeroCountIn P (convexHull ℝ (V : Set ℂ)) : ℝ) ≤ η * (n : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  have hex : ∀ p : ℂ × ℂ, ∃ η_p > 0, p ∈ V ×ˢ V →
      ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
        (zeroCountIn P (convexHull ℝ ({0, p.1, p.2} : Set ℂ)) : ℝ) ≤
          η_p * (n : ℝ) ^ (1 / 2 : ℝ) := by
    intro p
    by_cases hp : p ∈ V ×ˢ V
    · rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      obtain ⟨η_p, hpos, hbound⟩ := zero_pair_zeroCount_le (hV p.1 hp₁) (hV p.2 hp₂)
      exact ⟨η_p, hpos, fun _ ↦ hbound⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hp h).elim⟩
  choose η_p hη_p_pos hη_p using hex
  refine ⟨1 + ∑ p ∈ V ×ˢ V, η_p p, ?_, fun {n} {P} hP ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ p ∈ V ×ˢ V, η_p p :=
      Finset.sum_nonneg fun p _ ↦ (hη_p_pos p).le
    linarith
  · have hmono : (zeroCountIn P (convexHull ℝ (V : Set ℂ)) : ℝ) ≤
        ∑ p ∈ V ×ˢ V, (zeroCountIn P (convexHull ℝ ({0, p.1, p.2} : Set ℂ)) : ℝ) := by
      have hm := (zeroCountIn_mono P (convexHull_finset_subset_zero_pairs V)).trans
        (zeroCountIn_biUnion_le (V ×ˢ V) (fun p ↦ convexHull ℝ ({0, p.1, p.2} : Set ℂ)) P)
      exact_mod_cast hm
    have hsum : ∑ p ∈ V ×ˢ V, (zeroCountIn P (convexHull ℝ ({0, p.1, p.2} : Set ℂ)) : ℝ) ≤
        (∑ p ∈ V ×ˢ V, η_p p) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p hp ↦ hη_p p hp hP
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      (zeroCountIn P (convexHull ℝ (V : Set ℂ)) : ℝ)
        ≤ (∑ p ∈ V ×ˢ V, η_p p) * (n : ℝ) ^ (1 / 2 : ℝ) := hmono.trans hsum
      _ ≤ (1 + ∑ p ∈ V ×ˢ V, η_p p) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hrpow_nn

/-- Corollary of Theorem 3.3 (`main.tex:122-126`): any constrained polynomial `P` with `M = 1`
has at most `η * n ^ (1 / 2)` zeros in the open interior `interior (convexHull ℝ (V : Set ℂ))` of
any polygon with vertices `V` on the unit circle. -/
theorem theorem_3_3_interior {V : Finset ℂ} (hV : ∀ v ∈ V, v ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ η > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
      (zeroCountIn P (interior (convexHull ℝ (V : Set ℂ))) : ℝ) ≤
        η * (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨η, hη, h33⟩ := theorem_3_3 hV
  exact ⟨η, hη, fun {n} {P} hP ↦
    (Nat.cast_le.mpr (zeroCountIn_mono P interior_subset)).trans (h33 hP)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `IsConstrainedPoly` and the
parameters of `theorem_3_1`, `theorem_3_2`, `theorem_3_3`, `theorem_3_3_interior`, and
`sectorTriangle_zeroCount_le` (`P = 1 - X ^ 2`, `V = {1, -1, I}` with 3 distinct unit-circle
vertices, `a = 1 / 2`, and `α = π / 4`). -/
theorem headline_hypotheses_nonvacuous_witness :
    IsConstrainedPoly 2 1 (1 - X ^ 2) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Real.pi / 4 : ℝ) ∈ Set.Ioc 0 (Real.pi / 3) ∧
      let V : Finset ℂ := {1, -1, Complex.I}
      V.card = 3 ∧ ∀ v ∈ V, v ∈ Metric.sphere (0 : ℂ) 1 := by
  refine ⟨⟨le_rfl, ?_, ?_, fun j ↦ ?_⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · refine (natDegree_sub_le 1 (X ^ 2)).trans (max_le (by simp) ?_)
    simp
  · simp
  · rcases j with _ | _ | _ | j <;> simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  · have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
    have h1i : (1 : ℂ) ≠ Complex.I := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    have hm1i : (-1 : ℂ) ≠ Complex.I := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [Finset.card_insert_of_notMem (by simp [h1m1, h1i]),
      Finset.card_insert_of_notMem (by simp [hm1i]), Finset.card_singleton]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp

end Papers.arxiv_2409_09553
