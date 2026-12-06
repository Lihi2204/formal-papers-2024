module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.Alternating
public import PaperLib.FieldTheory.Galois.RandomBox
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Positivity

/-!
# Uniform Integer Intervals and Box-Counting Probability Transfer

This module formalizes uniform integer-interval random variables (`IsUniformIntIoc`), the
congruence deviation bound, exact box-counting probability transfer
(`measureReal_preimage_fin_eq_box_card`), and the probability-space specializations of Gallagher's
large-sieve bound and the Bary-Soroker–Koukoulopoulos–Kozma alternating-group theorem for
`arXiv:2404.13559`.

Canonical algebraic definitions (`Polynomial.monicOfCoeffs`, `Polynomial.monicOfFinCoeffs`,
`Polynomial.ContainsAlternatingGaloisGroup`, and Galois–discriminant bridges) are imported from
`PaperLib.FieldTheory.GaloisGroups.Alternating`, and the finite-box counting pillars
(`PaperLib.Polynomial.gallagher_large_sieve_galois`,
`PaperLib.Polynomial.bkk_containsAlternating_of_const_ne_zero`,
`PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_le_bkk`) are imported from
`PaperLib.FieldTheory.Galois.RandomBox`.

## Main declarations

* `Papers.arxiv_2404_13559.IsUniformIntIoc`, `Papers.arxiv_2404_13559.isUniformIntIoc_def`,
  `Papers.arxiv_2404_13559.isUniformIntIoc_iff`,
  `Papers.arxiv_2404_13559.IsUniformIntIoc.measure_preimage_eq`,
  `Papers.arxiv_2404_13559.IsUniformIntIoc.measureReal_preimage_eq`,
  `Papers.arxiv_2404_13559.IsUniformIntIoc.ae_mem_Ioc`,
  `Papers.arxiv_2404_13559.IsUniformIntIoc.symmetric_box`,
  `Papers.arxiv_2404_13559.IsUniformIntIoc.measureReal_modEq_bounds`,
  `Papers.arxiv_2404_13559.IsUniformIntIoc.abs_measureReal_modEq_sub_inv_le`,
  `Papers.arxiv_2404_13559.exists_iIndepFun_isUniformIntIoc`.
* `Papers.arxiv_2404_13559.measureReal_preimage_fin_eq_box_card`.
* `Papers.arxiv_2404_13559.measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher`,
  `Papers.arxiv_2404_13559.measureReal_not_containsAlternatingGaloisGroup_le_bkk`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 1 & Section 4.1:
  `measureReal_preimage_fin_eq_box_card`,
  `measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher`,
  `measureReal_not_containsAlternatingGaloisGroup_le_bkk`.
* Section 4.2: `IsUniformIntIoc`,
  `IsUniformIntIoc.measureReal_modEq_bounds`,
  `IsUniformIntIoc.abs_measureReal_modEq_sub_inv_le`, `exists_iIndepFun_isUniformIntIoc`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal Polynomial

namespace Papers.arxiv_2404_13559

/-! ### 1. Uniform Distributions on Integer Intervals -/

section UniformIntIoc

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An integer-valued random variable `ζ : Ω → ℤ` is uniformly distributed on the integer
interval `Finset.Ioc a (a + L) = (a, a + L] ∩ ℤ` under `μ` if `ζ` is measurable, `0 < L`,
and each point `k ∈ (a, a + L] ∩ ℤ` has mass `L⁻¹` while points outside have mass `0`. -/
def IsUniformIntIoc (μ : Measure Ω) (ζ : Ω → ℤ) (a : ℤ) (L : ℕ) : Prop :=
  Measurable ζ ∧ 0 < L ∧
    ∀ k : ℤ, μ (ζ ⁻¹' {k}) = if k ∈ Finset.Ioc a (a + L) then (L : ℝ≥0∞)⁻¹ else 0

/-- Definitional unfolding of `IsUniformIntIoc`. -/
theorem isUniformIntIoc_def (μ : Measure Ω) (ζ : Ω → ℤ) (a : ℤ) (L : ℕ) :
    IsUniformIntIoc μ ζ a L ↔
      Measurable ζ ∧ 0 < L ∧
        ∀ k : ℤ, μ (ζ ⁻¹' {k}) = if k ∈ Finset.Ioc a (a + L) then (L : ℝ≥0∞)⁻¹ else 0 := by
  unfold IsUniformIntIoc; rfl

/-- Characterization of `IsUniformIntIoc`. -/
@[simp]
theorem isUniformIntIoc_iff (μ : Measure Ω) (ζ : Ω → ℤ) (a : ℤ) (L : ℕ) :
    IsUniformIntIoc μ ζ a L ↔
      Measurable ζ ∧ 0 < L ∧
        ∀ k : ℤ, μ (ζ ⁻¹' {k}) = if k ∈ Finset.Ioc a (a + L) then (L : ℝ≥0∞)⁻¹ else 0 := by
  unfold IsUniformIntIoc; rfl

namespace IsUniformIntIoc

variable {μ : Measure Ω} {ζ : Ω → ℤ} {a : ℤ} {L : ℕ}

/-- A uniform integer random variable is measurable. -/
theorem measurable (h : IsUniformIntIoc μ ζ a L) : Measurable ζ := by
  rw [isUniformIntIoc_def] at h; exact h.1

/-- The support length of a uniform integer random variable is strictly positive. -/
theorem length_pos (h : IsUniformIntIoc μ ζ a L) : 0 < L := by
  rw [isUniformIntIoc_def] at h; exact h.2.1

/-- Point masses of a uniform integer random variable on `(a, a + L] ∩ ℤ`. -/
theorem measure_preimage_singleton (h : IsUniformIntIoc μ ζ a L) (k : ℤ) :
    μ (ζ ⁻¹' {k}) = if k ∈ Finset.Ioc a (a + L) then (L : ℝ≥0∞)⁻¹ else 0 := by
  rw [isUniformIntIoc_def] at h; exact h.2.2 k

/-- Exact `ENNReal` probability of any event `ζ ⁻¹' S` for a uniform integer random variable
on `(a, a + L] ∩ ℤ`. -/
theorem measure_preimage_eq (h : IsUniformIntIoc μ ζ a L) (S : Set ℤ)
    [DecidablePred (· ∈ S)] :
    μ (ζ ⁻¹' S) = (((Finset.Ioc a (a + L)).filter (· ∈ S)).card : ℝ≥0∞) / L := by
  have hpre : ζ ⁻¹' S = ⋃ k : ℤ, if k ∈ S then ζ ⁻¹' {k} else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hω
      exact ⟨ζ ω, by simp [hω]⟩
    · rintro ⟨k, hk⟩
      by_cases hkS : k ∈ S
      · simp only [hkS, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hk
        rwa [hk]
      · simp [hkS] at hk
  have hdisj :
      Pairwise (Function.onFun Disjoint (fun k : ℤ ↦ if k ∈ S then ζ ⁻¹' {k} else ∅)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
    · simp only [hiS, hjS, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hi hj
      exact hij (hi.symm.trans hj)
    · simp [hjS] at hj
    · simp [hiS] at hi
    · simp [hiS] at hi
  have hmeas : ∀ k : ℤ, MeasurableSet (if k ∈ S then ζ ⁻¹' {k} else ∅) := by
    intro k
    split_ifs
    · exact h.measurable (measurableSet_singleton k)
    · exact MeasurableSet.empty
  rw [hpre, measure_iUnion hdisj hmeas]
  have hterm : ∀ k : ℤ, μ (if k ∈ S then ζ ⁻¹' {k} else ∅) =
      if k ∈ (Finset.Ioc a (a + L)).filter (· ∈ S) then (L : ℝ≥0∞)⁻¹ else 0 := by
    intro k
    by_cases hkS : k ∈ S
    · simp only [hkS, ↓reduceIte, Finset.mem_filter, and_true, h.measure_preimage_singleton k]
    · simp [hkS]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := (Finset.Ioc a (a + L)).filter (· ∈ S)) (fun k hk ↦ ite_eq_right hk)]
  have hconst : ∑ k ∈ (Finset.Ioc a (a + L)).filter (· ∈ S),
      (if k ∈ (Finset.Ioc a (a + L)).filter (· ∈ S) then (L : ℝ≥0∞)⁻¹ else 0) =
      ∑ _k ∈ (Finset.Ioc a (a + L)).filter (· ∈ S), (L : ℝ≥0∞)⁻¹ :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
  rw [hconst, Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]

/-- Exact real-valued probability of any event `ζ ⁻¹' S` for a uniform integer random variable
on `(a, a + L] ∩ ℤ`. -/
theorem measureReal_preimage_eq (h : IsUniformIntIoc μ ζ a L) (S : Set ℤ)
    [DecidablePred (· ∈ S)] :
    μ.real (ζ ⁻¹' S) = (((Finset.Ioc a (a + L)).filter (· ∈ S)).card : ℝ) / L := by
  rw [measureReal_def, h.measure_preimage_eq S, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- A uniform integer random variable on `(a, a + L] ∩ ℤ` lands in `(a, a + L] ∩ ℤ` with
probability `1`. -/
theorem ae_mem_Ioc (h : IsUniformIntIoc μ ζ a L) :
    μ (ζ ⁻¹' (Finset.Ioc a (a + L) : Set ℤ)) = 1 := by
  classical
  rw [h.measure_preimage_eq]
  have hfilt : (Finset.Ioc a (a + L)).filter (· ∈ (Finset.Ioc a (a + L) : Set ℤ)) =
      Finset.Ioc a (a + L) := by
    ext k
    simp
  rw [hfilt, Int.card_Ioc]
  have hL : ((a + (L : ℤ) - a).toNat : ℕ) = L := by omega
  rw [hL]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.length_pos))
    (ENNReal.natCast_ne_top L)

/-- The symmetric integer box `[-L, L] ∩ ℤ` equals `Finset.Ioc (-L - 1) (-L - 1 + (2 * L + 1))`,
so `IsUniformIntIoc μ ζ (-(L : ℤ) - 1) (2 * L + 1)` models a uniform sample on `[-L, L] ∩ ℤ`. -/
theorem symmetric_box_Ioc_eq_Icc (L : ℕ) :
    Finset.Ioc (-(L : ℤ) - 1) (-(L : ℤ) - 1 + (2 * L + 1 : ℕ)) = Finset.Icc (-(L : ℤ)) L := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Point-mass characterization of a uniform random variable on the symmetric integer box
`[-L, L] ∩ ℤ`. -/
theorem symmetric_box (h : IsUniformIntIoc μ ζ (-(L : ℤ) - 1) (2 * L + 1)) (k : ℤ) :
    μ (ζ ⁻¹' {k}) =
      if k ∈ Finset.Icc (-(L : ℤ)) L then ((2 * L + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [h.measure_preimage_singleton, symmetric_box_Ioc_eq_Icc]

private lemma card_Ioc_filter_modEq_bounds (a : ℤ) (L d : ℕ) (hd : 0 < d) (u : ℤ) :
    L / d ≤ ((Finset.Ioc a (a + L)).filter (fun k ↦ k ≡ u [ZMOD d])).card ∧
      ((Finset.Ioc a (a + L)).filter (fun k ↦ k ≡ u [ZMOD d])).card ≤ L / d + 1 := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  let r : ℤ := (u - (a + 1)) % (d : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hd_pos)
  have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ hd_pos
  have hmem_iff : ∀ k : ℤ,
      k ∈ (Finset.Ioc a (a + L)).filter (fun k ↦ k ≡ u [ZMOD d]) ↔
        ∃ j : ℕ, k = a + 1 + r + (d : ℤ) * j ∧ r + (d : ℤ) * j < L := by
    intro k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hak, hkaL⟩, hmod⟩
      have hdvd : (d : ℤ) ∣ k - (a + 1 + r) := by
        have h1 : k ≡ u [ZMOD (d : ℤ)] := hmod
        have h2 : a + 1 + r ≡ u [ZMOD (d : ℤ)] := by
          have : r ≡ u - (a + 1) [ZMOD (d : ℤ)] := Int.mod_modEq (u - (a + 1)) (d : ℤ)
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            this.add_left (a + 1)
        exact Int.modEq_iff_dvd.mp (h2.trans h1.symm)
      obtain ⟨t, ht⟩ := hdvd
      have hk_eq : k = a + 1 + r + (d : ℤ) * t := by omega
      have ht_nonneg : 0 ≤ t := by
        by_contra htneg
        have : t ≤ -1 := by omega
        have : (d : ℤ) * t ≤ -(d : ℤ) := by nlinarith
        omega
      refine ⟨t.toNat, ?_, ?_⟩
      · have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht_nonneg
        rw [htn]
        exact hk_eq
      · have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht_nonneg
        rw [htn]
        omega
    · rintro ⟨j, rfl, hlt⟩
      have hdj_nonneg : 0 ≤ (d : ℤ) * (j : ℤ) :=
        mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg j)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : r ≡ u - (a + 1) [ZMOD (d : ℤ)] := Int.mod_modEq (u - (a + 1)) (d : ℤ)
      have h2 : a + 1 + r ≡ u [ZMOD (d : ℤ)] := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1.add_left (a + 1)
      have h3 : (d : ℤ) * (j : ℤ) ≡ 0 [ZMOD (d : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr ⟨(j : ℤ), rfl⟩
      simpa [add_zero] using h2.add h3
  let S : Finset ℕ := (Finset.range (L / d + 1)).filter (fun j ↦ r + (d : ℤ) * j < L)
  have hbij : (Finset.Ioc a (a + L)).filter (fun k ↦ k ≡ u [ZMOD d]) =
      S.image (fun j : ℕ ↦ a + 1 + r + (d : ℤ) * j) := by
    ext k
    rw [hmem_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl, hlt⟩
      refine ⟨j, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hlt⟩
      have hdj : (d : ℤ) * (j : ℤ) < (L : ℤ) := by omega
      have hdj_nat : j * d < L := by
        have : d * j < L := by exact_mod_cast hdj
        rwa [mul_comm] at this
      have hlt_div : j ≤ L / d := (Nat.le_div_iff_mul_le hd).mpr hdj_nat.le
      omega
    · rintro ⟨j, hjS, rfl⟩
      exact ⟨j, rfl, (Finset.mem_filter.mp hjS).2⟩
  have hinj : Function.Injective (fun j : ℕ ↦ a + 1 + r + (d : ℤ) * j) := by
    intro j₁ j₂ h
    have hmul : (d : ℤ) * (j₁ : ℤ) = (d : ℤ) * (j₂ : ℤ) := add_left_cancel h
    have hj : (j₁ : ℤ) = (j₂ : ℤ) := mul_left_cancel₀ (ne_of_gt hd_pos) hmul
    exact Int.ofNat.inj hj
  rw [hbij, Finset.card_image_of_injective _ hinj]
  constructor
  · have hsub : Finset.range (L / d) ⊆ S := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hj1 : j + 1 ≤ L / d := hj
      have hmul : (j + 1) * d ≤ L := (Nat.le_div_iff_mul_le hd).mp hj1
      have hmul_int : ((j : ℤ) + 1) * (d : ℤ) ≤ (L : ℤ) := by exact_mod_cast hmul
      linarith
    simpa [Finset.card_range] using Finset.card_le_card hsub
  · have hsub : S ⊆ Finset.range (L / d + 1) := Finset.filter_subset _ _
    simpa [Finset.card_range] using Finset.card_le_card hsub

/-- **Two-sided congruence probability deviation bound.**
If `ζ` is uniform on `(a, a + L] ∩ ℤ` and `d > 0`, then `ℙ(ζ ≡ u [ZMOD d])` lies in
`[1 / d - 1 / L, 1 / d + 1 / L]`. -/
theorem measureReal_modEq_bounds (h : IsUniformIntIoc μ ζ a L)
    (d : ℕ) (hd : 0 < d) (u : ℤ) :
    1 / (d : ℝ) - 1 / (L : ℝ) ≤ μ.real {ω | ζ ω ≡ u [ZMOD d]} ∧
      μ.real {ω | ζ ω ≡ u [ZMOD d]} ≤ 1 / (d : ℝ) + 1 / (L : ℝ) := by
  have hset : {ω | ζ ω ≡ u [ZMOD d]} = ζ ⁻¹' {k : ℤ | k ≡ u [ZMOD d]} := rfl
  rw [hset, h.measureReal_preimage_eq]
  obtain ⟨hlo, hhi⟩ := card_Ioc_filter_modEq_bounds a L d hd u
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr h.length_pos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set q : ℕ := L / d
  set rem : ℕ := L % d
  have hdiv : d * q + rem = L := Nat.div_add_mod L d
  have hrem_lt : rem < d := Nat.mod_lt L hd
  have hdivR : (d : ℝ) * (q : ℝ) + (rem : ℝ) = (L : ℝ) := by exact_mod_cast hdiv
  have hrem_nonneg : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
  have hrem_ltR : (rem : ℝ) < (d : ℝ) := by exact_mod_cast hrem_lt
  have hloR : (q : ℝ) ≤ (((Finset.Ioc a (a + L)).filter (fun k ↦ k ≡ u [ZMOD d])).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.Ioc a (a + L)).filter (fun k ↦ k ≡ u [ZMOD d])).card : ℝ) ≤
      (q : ℝ) + 1 := by
    exact_mod_cast hhi
  constructor
  · have hq_lo : 1 / (d : ℝ) - 1 / (L : ℝ) ≤ (q : ℝ) / (L : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hdpos hLpos]
      nlinarith
    exact hq_lo.trans (div_le_div_of_nonneg_right hloR hLpos.le)
  · have hq_hi : ((q : ℝ) + 1) / (L : ℝ) ≤ 1 / (d : ℝ) + 1 / (L : ℝ) := by
      rw [add_div, add_le_add_iff_right, div_le_div_iff₀ hLpos hdpos]
      nlinarith
    exact (div_le_div_of_nonneg_right hhiR hLpos.le).trans hq_hi

/-- **Congruence probability deviation bound.** If `ζ` is uniform on `(a, a + L] ∩ ℤ` and
`d > 0`, then `|ℙ(ζ ≡ u [ZMOD d]) - 1 / d| ≤ 1 / L`. -/
theorem abs_measureReal_modEq_sub_inv_le (h : IsUniformIntIoc μ ζ a L)
    (d : ℕ) (hd : 0 < d) (u : ℤ) :
    |μ.real {ω | ζ ω ≡ u [ZMOD d]} - 1 / (d : ℝ)| ≤ 1 / (L : ℝ) := by
  obtain ⟨hlo, hhi⟩ := h.measureReal_modEq_bounds d hd u
  rw [abs_le]
  constructor <;> linarith

end IsUniformIntIoc

/-- **Canonical existence of an i.i.d. infinite sequence of uniform integer random variables.**
For any `a : ℤ` and `L : ℕ` with `0 < L`, the infinite product measure on `ℕ → ℤ` of uniform
measures on `Finset.Ioc a (a + L)` is a genuine probability measure under which the coordinate
projections `ω ↦ ω k` are mutually independent and each satisfies `IsUniformIntIoc`. -/
theorem exists_iIndepFun_isUniformIntIoc (a : ℤ) (L : ℕ) (hL : 0 < L) :
    ∃ (μ : Measure (ℕ → ℤ)), IsProbabilityMeasure μ ∧
      iIndepFun (fun k (ω : ℕ → ℤ) ↦ ω k) μ ∧
      ∀ k : ℕ, IsUniformIntIoc μ (fun ω ↦ ω k) a L := by
  let S : Finset ℤ := Finset.Ioc a (a + L)
  have hScard : S.card = L := by
    simp only [S, Int.card_Ioc]
    omega
  let ν : Measure ℤ := Measure.uniformOfFinset S
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
  let μ : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (z : ℤ) ↦ z)
      (fun _ ↦ measurable_id)
  · intro k
    refine ⟨measurable_pi_apply k, hL, fun z ↦ ?_⟩
    have hmap : μ.map (fun ω : ℕ → ℤ ↦ ω k) = ν := Measure.infinitePi_map_eval (fun _ ↦ ν) k
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton z), hmap]
    simp only [ν, Measure.uniformOfFinset_apply_singleton, S, hScard]

end UniformIntIoc

/-! ### 2. Box-Counting Probability Transfer and Pillar Interfaces -/

section BoxTransfer

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- **Box-counting probability transfer.** Let `μ` be a probability measure on `Ω` and let
`ζ : ℕ → Ω → ℤ` be mutually independent with `IsUniformIntIoc μ (ζ k) a L` for all `k < n`.
Then for every predicate `P : (Fin n → ℤ) → Prop`, the real probability of
`{ω | P (fun i : Fin n ↦ ζ i ω)}` equals the finite counting proportion of `P` on the box
`Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + L))`. -/
theorem measureReal_preimage_fin_eq_box_card {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ζ : ℕ → Ω → ℤ} {n : ℕ} {a : ℤ} {L : ℕ}
    (hind : iIndepFun ζ μ) (hunif : ∀ k < n, IsUniformIntIoc μ (ζ k) a L)
    (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    μ.real {ω | P (fun i : Fin n ↦ ζ i ω)} =
      (((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + L))).filter P).card : ℝ) /
        (L : ℝ) ^ n := by
  let S : Finset ℤ := Finset.Ioc a (a + L)
  let B : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ S)
  let X : Fin n → Ω → ℤ := fun i ω ↦ ζ i ω
  have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦ (hunif i i.2).measurable
  have hX_ind : iIndepFun X μ := hind.precomp Fin.val_injective
  have hmap_single : ∀ i : Fin n, μ.map (X i) = Measure.uniformOfFinset S := by
    intro i
    ext t ht
    rw [Measure.map_apply (hX_meas i) ht]
    classical
    rw [(hunif i i.2).measure_preimage_eq t, Measure.uniformOfFinset_apply]
    have hScard : S.card = L := by
      simp only [S, Int.card_Ioc]
      omega
    rw [hScard]
  have hS_fin : ∀ _ : Fin n, IsFiniteMeasure (Measure.uniformOfFinset S) := by
    intro i
    constructor
    rw [Measure.uniformOfFinset_apply]
    exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by
      have hScard : S.card = L := by
        simp only [S, Int.card_Ioc]
        omega
      rw [hScard]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hunif i i.2).length_pos))
  have _ : ∀ _ : Fin n, SigmaFinite (Measure.uniformOfFinset S) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _ (hS_fin i)
  have hmap_pi : μ.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset S) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp hX_ind]
    congr 1
    ext i : 1
    exact hmap_single i
  have hpoint : ∀ c : Fin n → ℤ,
      μ.map (fun ω (i : Fin n) ↦ X i ω) {c} =
        if c ∈ B then ((L : ℝ≥0∞) ^ n)⁻¹ else 0 := by
    intro c
    rw [hmap_pi, ← Set.univ_pi_singleton, Measure.pi_pi]
    have hScard : S.card = L := by
      simp only [S, Int.card_Ioc]
      omega
    simp_rw [Measure.uniformOfFinset_apply_singleton, hScard]
    by_cases hc : c ∈ B
    · rw [ite_eq_left hc]
      have hall : ∀ i : Fin n, c i ∈ S := Fintype.mem_piFinset.mp hc
      have hprod : ∏ i : Fin n, (if c i ∈ S then (L : ℝ≥0∞)⁻¹ else 0) =
          ∏ _i : Fin n, (L : ℝ≥0∞)⁻¹ :=
        Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    · rw [ite_eq_right hc]
      rw [Fintype.mem_piFinset] at hc
      push Not at hc
      obtain ⟨i₀, hi₀⟩ := hc
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  have hmeas_fun : Measurable (fun ω (i : Fin n) ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  have hmeas_P : MeasurableSet {c : Fin n → ℤ | P c} := MeasurableSet.of_discrete
  have hpre : {ω | P (fun i : Fin n ↦ ζ i ω)} = (fun ω (i : Fin n) ↦ X i ω) ⁻¹' {c | P c} := rfl
  rw [measureReal_def, hpre, ← Measure.map_apply hmeas_fun hmeas_P]
  have hset_union : {c : Fin n → ℤ | P c} = ⋃ c : Fin n → ℤ, if P c then {c} else ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hPc
      exact ⟨c, by simp [hPc]⟩
    · rintro ⟨d, hd⟩
      by_cases hPd : P d
      · simp only [hPd, ↓reduceIte, Set.mem_singleton_iff] at hd
        rwa [hd]
      · simp [hPd] at hd
  have hdisj :
      Pairwise (Function.onFun Disjoint
        (fun c : Fin n → ℤ ↦ if P c then ({c} : Set (Fin n → ℤ)) else ∅)) := by
    intro c₁ c₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro c hc₁ hc₂
    by_cases h1 : P c₁ <;> by_cases h2 : P c₂
    · simp only [h1, h2, ↓reduceIte, Set.mem_singleton_iff] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
    · simp [h2] at hc₂
    · simp [h1] at hc₁
    · simp [h1] at hc₁
  have hmeas_c : ∀ c : Fin n → ℤ, MeasurableSet (if P c then ({c} : Set (Fin n → ℤ)) else ∅) := by
    intro c
    split_ifs
    · exact measurableSet_singleton c
    · exact MeasurableSet.empty
  rw [hset_union, measure_iUnion hdisj hmeas_c]
  have hterm : ∀ c : Fin n → ℤ,
      μ.map (fun ω (i : Fin n) ↦ X i ω) (if P c then {c} else ∅) =
        if c ∈ B.filter P then ((L : ℝ≥0∞) ^ n)⁻¹ else 0 := by
    intro c
    by_cases hPc : P c
    · simp only [hPc, ↓reduceIte, Finset.mem_filter, and_true, hpoint c]
    · simp [hPc]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := B.filter P) (fun c hc ↦ ite_eq_right hc)]
  have hconst : ∑ c ∈ B.filter P,
      (if c ∈ B.filter P then ((L : ℝ≥0∞) ^ n)⁻¹ else 0) =
      ∑ _c ∈ B.filter P, ((L : ℝ≥0∞) ^ n)⁻¹ :=
    Finset.sum_congr rfl fun c hc ↦ ite_eq_left hc
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ENNReal.div_eq_inv_mul,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- **Gallagher's large-sieve bound on an arbitrary probability space.**
Transfers `PaperLib.Polynomial.gallagher_large_sieve_galois` from finite box counting to any
probability space carrying independent uniform integer coefficients on `(a, a + L] ∩ ℤ`. -/
theorem measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ζ : ℕ → Ω → ℤ} {n : ℕ} {a : ℤ} {L : ℕ},
        1 ≤ n → 2 ≤ L → iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
        μ.real {ω | ¬ HasFullSymmetricGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} ≤
          C * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) := by
  obtain ⟨C, hCpos, hG⟩ := PaperLib.Polynomial.gallagher_large_sieve_galois
  refine ⟨C, hCpos, fun {Ω} _ {μ} _ {ζ} {n} {a} {L} hn hL hind hunif ↦ ?_⟩
  classical
  let P : (Fin n → ℤ) → Prop := fun c ↦
    ¬ HasFullSymmetricGaloisGroup ((monicOfFinCoeffs n c).map (Int.castRingHom ℚ))
  have hset :
      {ω | ¬ HasFullSymmetricGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} =
        {ω | P (fun i : Fin n ↦ ζ i ω)} := by
    ext ω
    simp only [P, Set.mem_ofPred_eq]
    rw [monicOfFinCoeffs_eq_monicOfCoeffs n (fun k ↦ ζ k ω)]
  rw [hset, measureReal_preimage_fin_eq_box_card hind hunif P]
  convert hG n a L hn hL

/-- **Unconditioned BKK alternating-group bound on an arbitrary probability space.**
Transfers `PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_le_bkk` from finite box
counting to any probability space carrying independent uniform integer coefficients on
`(a, a + L] ∩ ℤ`, giving `ℙ(A_n ≰ G_f) ≤ 1 / L + C * n ^ (-c)`. -/
theorem measureReal_not_containsAlternatingGaloisGroup_le_bkk :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ζ : ℕ → Ω → ℤ} {n : ℕ} {a : ℤ} {L : ℕ},
        1 ≤ n → 33730 ≤ L →
        (∀ k ∈ Finset.Ioc a (a + (L : ℤ)), |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
        iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
        μ.real {ω | ¬ ContainsAlternatingGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} ≤
          1 / (L : ℝ) + C * (n : ℝ) ^ (-c) := by
  obtain ⟨C, hCpos, c, hcpos, hBKK⟩ :=
    PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_le_bkk
  refine ⟨C, hCpos, c, hcpos, fun {Ω} _ {μ} _ {ζ} {n} {a} {L} hn hL hbox hind hunif ↦ ?_⟩
  classical
  let P : (Fin n → ℤ) → Prop := fun v ↦
    ¬ ContainsAlternatingGaloisGroup ((monicOfFinCoeffs n v).map (Int.castRingHom ℚ))
  have hset :
      {ω | ¬ ContainsAlternatingGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} =
        {ω | P (fun i : Fin n ↦ ζ i ω)} := by
    ext ω
    simp only [P, Set.mem_ofPred_eq]
    rw [monicOfFinCoeffs_eq_monicOfCoeffs n (fun k ↦ ζ k ω)]
  rw [hset, measureReal_preimage_fin_eq_box_card hind hunif P]
  convert hBKK n hn a L hL hbox

end BoxTransfer

end Papers.arxiv_2404_13559
