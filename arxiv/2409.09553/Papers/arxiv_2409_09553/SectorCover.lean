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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Papers.arxiv_2409_09553.PolygonTriangulation

/-!
# Covering Origin-Anchored Unit-Circle Triangles by Fundamental Sectors

This module covers any triangle `convexHull ℝ {0, u, v}` with `u, v` on the unit circle by at
most two rotated copies of fundamental sector triangles `convexHull ℝ {0, w, w⁻¹}`, where
`w = Complex.exp (α * Complex.I)` and `α ∈ Set.Ioc 0 (Real.pi / 3)`, for use in Tamás Erdélyi,
*The number of real zeros of polynomials with constrained coefficients* (`arXiv:2409.09553`),
under standard Lean axioms.

## Main results

* `Papers.arxiv_2409_09553.exists_sector_cover`: any triangle `convexHull ℝ {0, u, v}` with
  `u, v ∈ Metric.sphere (0 : ℂ) 1` is covered by the union of two unit-modulus rotations of
  fundamental sector triangles `convexHull ℝ {0, exp (α * I), (exp (α * I))⁻¹}` with
  `α ∈ Set.Ioc 0 (Real.pi / 3)`.

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  `arXiv:2409.09553` (Section 5, sector-triangle covering for Theorem 3.3).
-/

public section

open Metric Set

namespace Papers.arxiv_2409_09553

private lemma sector_bisect_of_angle {u v : ℂ} {φ : ℝ}
    (hu : u = v * Complex.exp ((2 * φ : ℝ) * Complex.I))
    (hcos0 : 0 ≤ Real.cos φ) (hcos1 : Real.cos φ ≤ 1 / 2) :
    convexHull ℝ ({0, u, v} : Set ℂ) ⊆
      convexHull ℝ ({0, u, v * Complex.exp ((φ : ℝ) * Complex.I)} : Set ℂ) ∪
        convexHull ℝ ({0, v * Complex.exp ((φ : ℝ) * Complex.I), v} : Set ℂ) := by
  set m := v * Complex.exp ((φ : ℝ) * Complex.I)
  have huv : u + v = ((2 * Real.cos φ : ℝ) : ℂ) * m := by
    have hexp2 : Complex.exp ((2 * φ : ℝ) * Complex.I) =
        Complex.exp ((φ : ℝ) * Complex.I) * Complex.exp ((φ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hu, hexp2]
    have h1 : Complex.exp ((φ : ℝ) * Complex.I) * Complex.exp ((φ : ℝ) * Complex.I) + 1 =
        ((2 * Real.cos φ : ℝ) : ℂ) * Complex.exp ((φ : ℝ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, sub_zero]
        have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
        linarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero]
        ring
    calc
      v * (Complex.exp ((φ : ℝ) * Complex.I) * Complex.exp ((φ : ℝ) * Complex.I)) + v
        = v * (Complex.exp ((φ : ℝ) * Complex.I) * Complex.exp ((φ : ℝ) * Complex.I) + 1) := by
          ring
      _ = v * (((2 * Real.cos φ : ℝ) : ℂ) * Complex.exp ((φ : ℝ) * Complex.I)) := by rw [h1]
      _ = ((2 * Real.cos φ : ℝ) : ℂ) * m := by simp only [m]; ring
  intro z hz
  rcases mem_convexHull_zero_pair_iff.mp hz with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
  set c := 2 * Real.cos φ
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hc1 : c ≤ 1 := by simp only [c]; linarith
  rcases le_total t₁ t₂ with h12 | h21
  · refine Or.inr (mem_convexHull_zero_pair_iff.mpr
      ⟨t₁ * c, t₂ - t₁, mul_nonneg ht₁ hc0, sub_nonneg.mpr h12, by nlinarith, ?_⟩)
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, c]
      at huv ⊢
    calc
      ((t₁ : ℂ) * (2 * (Real.cos φ : ℂ))) * m + ((t₂ : ℂ) - (t₁ : ℂ)) * v
        = (t₁ : ℂ) * ((2 * (Real.cos φ : ℂ)) * m) + ((t₂ : ℂ) - (t₁ : ℂ)) * v := by ring
      _ = (t₁ : ℂ) * (u + v) + ((t₂ : ℂ) - (t₁ : ℂ)) * v := by rw [huv]
      _ = (t₁ : ℂ) * u + (t₂ : ℂ) * v := by ring
  · refine Or.inl (mem_convexHull_zero_pair_iff.mpr
      ⟨t₁ - t₂, t₂ * c, sub_nonneg.mpr h21, mul_nonneg ht₂ hc0, by nlinarith, ?_⟩)
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, c]
      at huv ⊢
    calc
      ((t₁ : ℂ) - (t₂ : ℂ)) * u + ((t₂ : ℂ) * (2 * (Real.cos φ : ℂ))) * m
        = ((t₁ : ℂ) - (t₂ : ℂ)) * u + (t₂ : ℂ) * ((2 * (Real.cos φ : ℂ)) * m) := by ring
      _ = ((t₁ : ℂ) - (t₂ : ℂ)) * u + (t₂ : ℂ) * (u + v) := by rw [huv]
      _ = (t₁ : ℂ) * u + (t₂ : ℂ) * v := by ring

private lemma exists_sector_of_small_pos_angle {u v : ℂ} (hv : ‖v‖ = 1) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ ≤ 2 * Real.pi / 3)
    (hu : u = v * Complex.exp ((θ : ℝ) * Complex.I)) :
    ∃ u₀ : ℂ, ∃ α ∈ Set.Ioc 0 (Real.pi / 3), ‖u₀‖ = 1 ∧
      convexHull ℝ ({0, u, v} : Set ℂ) ⊆
        (fun z ↦ u₀ * z) ''
          convexHull ℝ ({0, Complex.exp ((α : ℝ) * Complex.I),
            (Complex.exp ((α : ℝ) * Complex.I))⁻¹} : Set ℂ) := by
  set α := θ / 2
  set w := Complex.exp ((α : ℝ) * Complex.I)
  refine ⟨v * w, α, ⟨by simp only [α]; linarith, by simp only [α]; linarith⟩, ?_, ?_⟩
  · simp [w, hv, Complex.norm_exp_ofReal_mul_I]
  · have hu0w : (v * w) * w = u := by
      have hww : w * w = Complex.exp ((θ : ℝ) * Complex.I) := by
        simp only [w, α, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_assoc, hww, ← hu]
    have hu0winv : (v * w) * w⁻¹ = v := by
      have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
      rw [mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
    have hlin : (LinearMap.mulLeft ℝ (v * w)) ''
        convexHull ℝ ({0, w, w⁻¹} : Set ℂ) =
        convexHull ℝ ((LinearMap.mulLeft ℝ (v * w)) '' ({0, w, w⁻¹} : Set ℂ)) :=
      LinearMap.image_convexHull _ _
    have himg :
        ((LinearMap.mulLeft ℝ (v * w)) '' ({0, w, w⁻¹} : Set ℂ)) = ({0, u, v} : Set ℂ) := by
      ext z
      simp only [mem_image, mem_insert_iff, mem_singleton_iff, LinearMap.mulLeft_apply]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · simp
        · exact Or.inr (Or.inl hu0w)
        · exact Or.inr (Or.inr hu0winv)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, mul_zero _⟩
        · exact ⟨w, Or.inr (Or.inl rfl), hu0w⟩
        · exact ⟨w⁻¹, Or.inr (Or.inr rfl), hu0winv⟩
    rw [himg] at hlin
    exact hlin.symm.subset

private lemma exists_sector_of_pos_angle {u v : ℂ} (hv : ‖v‖ = 1) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi)
    (hu : u = v * Complex.exp ((θ : ℝ) * Complex.I)) :
    ∃ u₁ u₂ : ℂ, ∃ α₁ ∈ Set.Ioc 0 (Real.pi / 3), ∃ α₂ ∈ Set.Ioc 0 (Real.pi / 3),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      convexHull ℝ ({0, u, v} : Set ℂ) ⊆
        ((fun z ↦ u₁ * z) ''
          convexHull ℝ ({0, Complex.exp ((α₁ : ℝ) * Complex.I),
            (Complex.exp ((α₁ : ℝ) * Complex.I))⁻¹} : Set ℂ)) ∪
        ((fun z ↦ u₂ * z) ''
          convexHull ℝ ({0, Complex.exp ((α₂ : ℝ) * Complex.I),
            (Complex.exp ((α₂ : ℝ) * Complex.I))⁻¹} : Set ℂ)) := by
  by_cases hθsmall : θ ≤ 2 * Real.pi / 3
  · obtain ⟨u₁, α₁, hα₁, hu₁, hsub⟩ :=
      exists_sector_of_small_pos_angle hv (θ := θ) hθ0 hθsmall hu
    exact ⟨u₁, u₁, α₁, hα₁, α₁, hα₁, hu₁, hu₁, hsub.trans subset_union_left⟩
  · push Not at hθsmall
    set φ := θ / 2
    have hφ_gt : Real.pi / 3 < φ := by simp only [φ]; linarith
    have hφ_le : φ ≤ Real.pi / 2 := by simp only [φ]; linarith
    have hcos0 : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
    have hcos1 : Real.cos φ ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hφ_gt.le
    have hu2φ : u = v * Complex.exp ((2 * φ : ℝ) * Complex.I) := by
      have : 2 * φ = θ := by simp only [φ]; ring
      rw [this, hu]
    set m := v * Complex.exp ((φ : ℝ) * Complex.I)
    have hm_norm : ‖m‖ = 1 := by simp [m, hv, Complex.norm_exp_ofReal_mul_I]
    have hum : u = m * Complex.exp ((φ : ℝ) * Complex.I) := by
      simp only [m, mul_assoc, ← Complex.exp_add, hu2φ]
      congr 2
      push_cast
      ring
    have hbis := sector_bisect_of_angle hu2φ hcos0 hcos1
    obtain ⟨u₁, α₁, hα₁, hu₁, hsub₁⟩ :=
      exists_sector_of_small_pos_angle hm_norm (θ := φ)
        (by linarith [Real.pi_pos]) (by linarith) hum
    obtain ⟨u₂, α₂, hα₂, hu₂, hsub₂⟩ :=
      exists_sector_of_small_pos_angle hv (θ := φ) (by linarith [Real.pi_pos]) (by linarith) rfl
    exact ⟨u₁, u₂, α₁, hα₁, α₂, hα₂, hu₁, hu₂, hbis.trans (union_subset_union hsub₁ hsub₂)⟩

/-- Any origin-anchored triangle `convexHull ℝ {0, u, v}` with `u, v ∈ Metric.sphere (0 : ℂ) 1`
is covered by the union of at most two unit-modulus rotations of fundamental sector triangles
`convexHull ℝ {0, Complex.exp (α * Complex.I), (Complex.exp (α * Complex.I))⁻¹}` with
`α ∈ Set.Ioc 0 (Real.pi / 3)`. -/
theorem exists_sector_cover {u v : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1) (hv : v ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ u₁ u₂ : ℂ, ∃ α₁ ∈ Set.Ioc 0 (Real.pi / 3), ∃ α₂ ∈ Set.Ioc 0 (Real.pi / 3),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      convexHull ℝ ({0, u, v} : Set ℂ) ⊆
        ((fun z ↦ u₁ * z) ''
          convexHull ℝ ({0, Complex.exp ((α₁ : ℝ) * Complex.I),
            (Complex.exp ((α₁ : ℝ) * Complex.I))⁻¹} : Set ℂ)) ∪
        ((fun z ↦ u₂ * z) ''
          convexHull ℝ ({0, Complex.exp ((α₂ : ℝ) * Complex.I),
            (Complex.exp ((α₂ : ℝ) * Complex.I))⁻¹} : Set ℂ)) := by
  rw [mem_sphere_zero_iff_norm] at hu hv
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  set q := u * v⁻¹
  have hq_norm : ‖q‖ = 1 := by simp [q, hu, hv]
  set θ := Complex.arg q
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc q
  have hq_exp : q = Complex.exp ((θ : ℝ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I q
    rw [hq_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  rcases lt_trichotomy θ 0 with hneg | hzero | hpos
  · have hv_eq : v = u * Complex.exp ((-θ : ℝ) * Complex.I) := by
      have hexp_neg : Complex.exp ((-θ : ℝ) * Complex.I) = q⁻¹ := by
        rw [hq_exp, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [hexp_neg]
      simp only [q, mul_inv, inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
    have hswap : ({0, u, v} : Set ℂ) = ({0, v, u} : Set ℂ) := by
      ext z; simp [or_comm]
    rw [hswap]
    exact exists_sector_of_pos_angle hu (θ := -θ) (by linarith) (by linarith [hθ_mem.1]) hv_eq
  · have hq1 : q = 1 := by rw [hq_exp, hzero]; simp
    have huv : u = v := by
      calc
        u = (u * v⁻¹) * v := by rw [mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
        _ = 1 * v := by rw [show u * v⁻¹ = q from rfl, hq1]
        _ = v := one_mul v
    subst huv
    set u' := u * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    have hsub0 : convexHull ℝ ({0, u, u} : Set ℂ) ⊆ convexHull ℝ ({0, u', u} : Set ℂ) := by
      refine convexHull_mono (fun z hz ↦ ?_)
      simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    obtain ⟨u₁, u₂, α₁, hα₁, α₂, hα₂, hu₁, hu₂, hcov⟩ :=
      exists_sector_of_pos_angle hu (θ := Real.pi / 3) (by positivity)
        (by linarith [Real.pi_pos]) rfl
    exact ⟨u₁, u₂, α₁, hα₁, α₂, hα₂, hu₁, hu₂, hsub0.trans hcov⟩
  · have hu_eq : u = v * Complex.exp ((θ : ℝ) * Complex.I) := by
      calc
        u = v * (u * v⁻¹) := by rw [mul_comm v, mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
        _ = v * Complex.exp ((θ : ℝ) * Complex.I) := by rw [← hq_exp]
    exact exists_sector_of_pos_angle hv (θ := θ) hpos hθ_mem.2 hu_eq

end Papers.arxiv_2409_09553
