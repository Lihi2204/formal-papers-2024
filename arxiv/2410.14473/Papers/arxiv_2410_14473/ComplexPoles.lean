module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Cyclotomic Boxes, Poles, and Euclidean Diameter

This module formalizes the complex realization of the cyclotomic hypercube
`{ ∑_{j=1}^{q-1} a_j ω^j : a_j ∈ [-N, N] ∩ ℤ }` (with `ω = exp(2πi / q)`), its set of
vertices (`a_j ∈ {-N, N}`), the four cardinal poles (North, South, East, West), and the
exact Euclidean diameter formula for odd `q ≥ 3`.

## Main declarations

- `Papers.«arxiv-2410.14473».complexOmega`: the fundamental `q`-th root of unity `exp(2πi / q)`.
- `Papers.«arxiv-2410.14473».complexBox`: the finite set of integer combinations of `ω, …, ω^{q-1}`
  with coefficients in `[-N, N]`.
- `Papers.«arxiv-2410.14473».complexVertices`: the vertices of `complexBox` with coefficients in
  `{-N, N}`.
- `Papers.«arxiv-2410.14473».northPole`, `Papers.«arxiv-2410.14473».southPole`,
  `Papers.«arxiv-2410.14473».eastPole`, `Papers.«arxiv-2410.14473».westPole`: the four cardinal
  poles.
- `Papers.«arxiv-2410.14473».northPole_re_eq_zero`,
  `Papers.«arxiv-2410.14473».northPole_re_eq_one_of_even`: `northPole q` is purely imaginary for
  odd `q ≥ 3` and has real part `1` for even `q ≥ 2`.
- `Papers.«arxiv-2410.14473».eastPole_im_eq_zero`: `eastPole q` is real whenever `q ≥ 3` and
  `¬ 4 ∣ q`.
- `Papers.«arxiv-2410.14473».eastPole_im_eq_two_of_four_dvd`: for `4 ∣ q` (`q ≥ 3`), the literal
  floor-sum formula `eastPole q` has imaginary part `2` rather than `0` (counterexample at
  `q = 4`).
- `Papers.«arxiv-2410.14473».complexEuclideanDiameter`: the Euclidean diameter of `complexBox q N`.
- `Papers.«arxiv-2410.14473».complexEuclideanDiameter_eq`,
  `Papers.«arxiv-2410.14473».complexEuclideanDiameter_eq_two_mul`,
  `Papers.«arxiv-2410.14473».complexEuclideanDiameter_eq_div_I`: exact diameter formulas for odd
  `q ≥ 3`.

## Source correspondence

Corresponds to Subsection 2.5 ("The Euclidean diameter of the box") of
`arXiv:2410.14473v1`, including `\label{eqNorthPole}`, `\label{eqEastPole}`, and
`\label{eqBEuclideanDiameter}`.

## Formalization Notes

1. In `\label{eqEastPole}` of `arXiv:2410.14473v1`, a `+` sign before the third sum
   `∑_{j = ⌊3q/4⌋ + 1}^{q - 1} ω^j` was omitted in print; `eastPole` includes this `+` sign.
2. Subsection 2.5 states that `EP(q)` is real for every `q ≥ 3`. With the floor-index formula
   `\label{eqEastPole}`, `eastPole q` is indeed real whenever `¬ 4 ∣ q` (in particular for
   every odd `q ≥ 3`, which is the paper's main regime), whereas when `4 ∣ q` the indices
   `j = q / 4` and `j = 3 * q / 4` receive opposite signs (`+1` and `-1`), giving
   `(eastPole q).im = 2 ≠ 0` (`eastPole_im_eq_two_of_four_dvd`, `eastPole_im_four`).
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Fundamental root of unity and complex boxes -/

/-- The fundamental `q`-th root of unity `exp(2πi / q)` in `ℂ`. -/
noncomputable def complexOmega (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / q)

/-- Definitional unfolding of `complexOmega`. -/
theorem complexOmega_def (q : ℕ) :
    complexOmega q = Complex.exp (2 * Real.pi * Complex.I / q) := by rfl

/-- The complex cyclotomic box of order `q` and radius `N`: all complex numbers of the form
`∑ j : Fin (q - 1), a j * complexOmega q ^ (j.1 + 1)` with integer coefficients `a j ∈ [-N, N]`. -/
noncomputable def complexBox (q N : ℕ) : Finset ℂ := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (q - 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))).image
    (fun a ↦ ∑ j : Fin (q - 1), (a j : ℂ) * complexOmega q ^ (j.1 + 1))

/-- The vertices of the complex cyclotomic box of order `q` and radius `N`: all complex numbers
of the form `∑ j : Fin (q - 1), a j * complexOmega q ^ (j.1 + 1)` with `a j ∈ {-N, N}`. -/
noncomputable def complexVertices (q N : ℕ) : Finset ℂ := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (q - 1) ↦ ({-(N : ℤ), (N : ℤ)} : Finset ℤ))).image
    (fun a ↦ ∑ j : Fin (q - 1), (a j : ℂ) * complexOmega q ^ (j.1 + 1))

/-- Membership characterization for `complexBox q N`. -/
theorem mem_complexBox_iff {q N : ℕ} {z : ℂ} :
    z ∈ complexBox q N ↔
      ∃ a : Fin (q - 1) → ℤ, (∀ j, -(N : ℤ) ≤ a j ∧ a j ≤ (N : ℤ)) ∧
        (∑ j : Fin (q - 1), (a j : ℂ) * complexOmega q ^ (j.1 + 1)) = z := by
  classical
  simp only [complexBox, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Membership characterization for `complexVertices q N`. -/
theorem mem_complexVertices_iff {q N : ℕ} {z : ℂ} :
    z ∈ complexVertices q N ↔
      ∃ a : Fin (q - 1) → ℤ, (∀ j, a j = -(N : ℤ) ∨ a j = (N : ℤ)) ∧
        (∑ j : Fin (q - 1), (a j : ℂ) * complexOmega q ^ (j.1 + 1)) = z := by
  classical
  simp only [complexVertices, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton]

/-- Every vertex of the complex cyclotomic box lies in the complex cyclotomic box. -/
theorem complexVertices_subset_complexBox (q N : ℕ) :
    complexVertices q N ⊆ complexBox q N := by
  intro z hz
  rw [mem_complexVertices_iff] at hz
  rw [mem_complexBox_iff]
  rcases hz with ⟨a, ha, rfl⟩
  refine ⟨a, fun j ↦ ?_, rfl⟩
  rcases ha j with h | h <;> rw [h] <;> omega

/-- The origin `0` belongs to `complexBox q N` for all `q` and `N`. -/
theorem zero_mem_complexBox (q N : ℕ) : (0 : ℂ) ∈ complexBox q N := by
  rw [mem_complexBox_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ ?_, ?_⟩
  · dsimp only
    omega
  · simp

/-- The complex cyclotomic box `complexBox q N` is nonempty. -/
theorem complexBox_nonempty (q N : ℕ) : (complexBox q N).Nonempty :=
  ⟨0, zero_mem_complexBox q N⟩

/-- The vertex set `complexVertices q N` is nonempty. -/
theorem complexVertices_nonempty (q N : ℕ) : (complexVertices q N).Nonempty := by
  refine ⟨∑ j : Fin (q - 1), ((N : ℤ) : ℂ) * complexOmega q ^ (j.1 + 1), ?_⟩
  rw [mem_complexVertices_iff]
  exact ⟨fun _ ↦ (N : ℤ), fun _ ↦ Or.inr rfl, rfl⟩

/-- Scaling the unit-radius vertices `complexVertices q 1` by `N` produces `complexVertices q N`. -/
theorem complexVertices_scale (q N : ℕ) :
    complexVertices q N = (complexVertices q 1).image (fun z ↦ (N : ℂ) * z) := by
  classical
  ext z
  simp only [Finset.mem_image, mem_complexVertices_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    let b : Fin (q - 1) → ℤ := fun j ↦ if a j = (N : ℤ) then 1 else -1
    refine ⟨∑ j : Fin (q - 1), (b j : ℂ) * complexOmega q ^ (j.1 + 1),
      ⟨b, fun j ↦ ?_, rfl⟩, ?_⟩
    · dsimp [b]
      split_ifs <;> simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [b]
      by_cases h : a j = (N : ℤ)
      · simp [h]
      · have hneg : a j = -(N : ℤ) := (ha j).resolve_right h
        rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), hneg]
        push_cast
        ring
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨fun j ↦ (N : ℤ) * b j, fun j ↦ ?_, ?_⟩
    · rcases hb j with h | h <;> simp [h]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring

private lemma neg_mem_complexVertices {q N : ℕ} {z : ℂ} (hz : z ∈ complexVertices q N) :
    -z ∈ complexVertices q N := by
  rw [mem_complexVertices_iff] at hz ⊢
  rcases hz with ⟨a, ha, rfl⟩
  refine ⟨fun j ↦ -a j, fun j ↦ ?_, ?_⟩
  · rcases ha j with h | h <;> simp [h]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring

/-! ### Helper lemmas for powers of `complexOmega` -/

private lemma complexOmega_pow_eq_exp (q j : ℕ) :
    complexOmega q ^ j =
      Complex.exp (((2 * Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold complexOmega
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma complexOmega_pow_re (q j : ℕ) :
    (complexOmega q ^ j).re = Real.cos (2 * Real.pi * (j : ℝ) / (q : ℝ)) := by
  rw [complexOmega_pow_eq_exp, Complex.exp_ofReal_mul_I_re]

private lemma complexOmega_pow_im (q j : ℕ) :
    (complexOmega q ^ j).im = Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ)) := by
  rw [complexOmega_pow_eq_exp, Complex.exp_ofReal_mul_I_im]

private lemma complexOmega_pow_sub_re {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    (complexOmega q ^ (q - j)).re = (complexOmega q ^ j).re := by
  rw [complexOmega_pow_re, complexOmega_pow_re]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcast : ((q - j : ℕ) : ℝ) = (q : ℝ) - (j : ℝ) := Nat.cast_sub hj
  rw [hcast]
  have hangle :
      2 * Real.pi * ((q : ℝ) - (j : ℝ)) / (q : ℝ) =
        2 * Real.pi - 2 * Real.pi * (j : ℝ) / (q : ℝ) := by
    field_simp [hq']
  rw [hangle, Real.cos_two_pi_sub]

private lemma complexOmega_pow_sub_im {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    (complexOmega q ^ (q - j)).im = -(complexOmega q ^ j).im := by
  rw [complexOmega_pow_im, complexOmega_pow_im]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcast : ((q - j : ℕ) : ℝ) = (q : ℝ) - (j : ℝ) := Nat.cast_sub hj
  rw [hcast]
  have hangle :
      2 * Real.pi * ((q : ℝ) - (j : ℝ)) / (q : ℝ) =
        2 * Real.pi - 2 * Real.pi * (j : ℝ) / (q : ℝ) := by
    field_simp [hq']
  rw [hangle, Real.sin_two_pi_sub]

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (q : ℕ) (f : ℕ → α) :
    (∑ j : Fin (q - 1), f (j.1 + 1)) = ∑ j ∈ Finset.Icc 1 (q - 1), f j := by
  refine Finset.sum_nbij (fun j : Fin (q - 1) ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

private lemma sum_Icc_split {α : Type*} [AddCommMonoid α] {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc a c, f j) =
      (∑ j ∈ Finset.Icc a b, f j) + ∑ j ∈ Finset.Icc (b + 1) c, f j := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_Icc] at hx₁ hx₂
    omega

private lemma sum_Icc_reflect_eq {α : Type*} [AddCommMonoid α] {q a b : ℕ}
    (ha : a ≤ q) (hb : b ≤ q) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc (q - b) (q - a), f j) = ∑ j ∈ Finset.Icc a b, f (q - j) := by
  by_cases hle : a ≤ b
  · refine Finset.sum_nbij (fun j ↦ q - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨q - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      congr 1
      omega
  · have h1 : Finset.Icc (q - b) (q - a) = ∅ := by
      ext j
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have h2 : Finset.Icc a b = ∅ := by
      ext j
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [h1, h2, Finset.sum_empty, Finset.sum_empty]

private lemma sum_Icc_reflect_odd {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc (k + 1) (2 * k), f j) = ∑ j ∈ Finset.Icc 1 k, f (2 * k + 1 - j) := by
  have hr := sum_Icc_reflect_eq (q := 2 * k + 1) (a := 1) (b := k) (by omega) (by omega) f
  have ha : 2 * k + 1 - k = k + 1 := by omega
  have hb : 2 * k + 1 - 1 = 2 * k := by omega
  rw [ha, hb] at hr
  exact hr

/-! ### North, South, East, and West Poles -/

/-- The North Pole of the unit-radius complex cyclotomic box of order `q`:
`∑_{j = 1}^{(q - 1) / 2} ω^j - ∑_{j = (q + 1) / 2}^{q - 1} ω^j`. -/
noncomputable def northPole (q : ℕ) : ℂ :=
  (∑ j ∈ Finset.Icc 1 ((q - 1) / 2), complexOmega q ^ j) -
    (∑ j ∈ Finset.Icc ((q + 1) / 2) (q - 1), complexOmega q ^ j)

/-- Definitional unfolding of `northPole`. -/
theorem northPole_def (q : ℕ) :
    northPole q =
      (∑ j ∈ Finset.Icc 1 ((q - 1) / 2), complexOmega q ^ j) -
        (∑ j ∈ Finset.Icc ((q + 1) / 2) (q - 1), complexOmega q ^ j) := by rfl

/-- The South Pole of the unit-radius complex cyclotomic box of order `q`: the opposite of
`northPole q`. -/
noncomputable def southPole (q : ℕ) : ℂ :=
  -northPole q

/-- Definitional unfolding of `southPole`. -/
theorem southPole_def (q : ℕ) : southPole q = -northPole q := by rfl

/-- The East Pole of the unit-radius complex cyclotomic box of order `q`:
`∑_{j = 1}^{⌊q / 4⌋} ω^j - ∑_{j = ⌊q / 4⌋ + 1}^{⌊3q / 4⌋} ω^j + ∑_{j = ⌊3q / 4⌋ + 1}^{q - 1} ω^j`.
-/
noncomputable def eastPole (q : ℕ) : ℂ :=
  (∑ j ∈ Finset.Icc 1 (q / 4), complexOmega q ^ j) -
    (∑ j ∈ Finset.Icc (q / 4 + 1) (3 * q / 4), complexOmega q ^ j) +
    (∑ j ∈ Finset.Icc (3 * q / 4 + 1) (q - 1), complexOmega q ^ j)

/-- Definitional unfolding of `eastPole`. -/
theorem eastPole_def (q : ℕ) :
    eastPole q =
      (∑ j ∈ Finset.Icc 1 (q / 4), complexOmega q ^ j) -
        (∑ j ∈ Finset.Icc (q / 4 + 1) (3 * q / 4), complexOmega q ^ j) +
        (∑ j ∈ Finset.Icc (3 * q / 4 + 1) (q - 1), complexOmega q ^ j) := by rfl

/-- The West Pole of the unit-radius complex cyclotomic box of order `q`: the opposite of
`eastPole q`. -/
noncomputable def westPole (q : ℕ) : ℂ :=
  -eastPole q

/-- Definitional unfolding of `westPole`. -/
theorem westPole_def (q : ℕ) : westPole q = -eastPole q := by rfl

/-- For odd `q ≥ 3`, the North Pole `northPole q` is a vertex of the unit-radius complex
cyclotomic box `complexVertices q 1`. -/
theorem northPole_mem_complexVertices {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    northPole q ∈ complexVertices q 1 := by
  rcases hodd with ⟨k, rfl⟩
  rw [mem_complexVertices_iff]
  let a : Fin (2 * k + 1 - 1) → ℤ := fun j ↦ if j.1 + 1 ≤ k then 1 else -1
  refine ⟨a, fun j ↦ ?_, ?_⟩
  · dsimp [a]
    split_ifs <;> simp
  · have hsum :
        (∑ j : Fin (2 * k + 1 - 1), (a j : ℂ) * complexOmega (2 * k + 1) ^ (j.1 + 1)) =
          ∑ j ∈ Finset.Icc 1 (2 * k),
            ((if j ≤ k then (1 : ℤ) else -1 : ℤ) : ℂ) * complexOmega (2 * k + 1) ^ j := by
      have h1 := sum_fin_eq_sum_Icc (2 * k + 1)
        (fun j ↦ ((if j ≤ k then (1 : ℤ) else -1 : ℤ) : ℂ) * complexOmega (2 * k + 1) ^ j)
      simpa [a] using h1
    rw [hsum, sum_Icc_split (b := k) (by omega) (by omega)]
    have hfirst :
        (∑ j ∈ Finset.Icc 1 k,
          ((if j ≤ k then (1 : ℤ) else -1 : ℤ) : ℂ) * complexOmega (2 * k + 1) ^ j) =
          ∑ j ∈ Finset.Icc 1 k, complexOmega (2 * k + 1) ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      simp [hj.2]
    have hsecond :
        (∑ j ∈ Finset.Icc (k + 1) (2 * k),
          ((if j ≤ k then (1 : ℤ) else -1 : ℤ) : ℂ) * complexOmega (2 * k + 1) ^ j) =
          -(∑ j ∈ Finset.Icc (k + 1) (2 * k), complexOmega (2 * k + 1) ^ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hnot : ¬ j ≤ k := by omega
      simp [hnot]
    rw [hfirst, hsecond, ← sub_eq_add_neg]
    unfold northPole
    have hq1 : (2 * k + 1 - 1) / 2 = k := by omega
    have hq2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hq3 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hq1, hq2, hq3]

/-- For every integer `q ≥ 3`, the East Pole `eastPole q` is a vertex of the unit-radius complex
cyclotomic box `complexVertices q 1`. -/
theorem eastPole_mem_complexVertices {q : ℕ} (hq : 3 ≤ q) :
    eastPole q ∈ complexVertices q 1 := by
  rw [mem_complexVertices_iff]
  let f : ℕ → ℤ := fun j ↦ if j ≤ q / 4 then 1 else if j ≤ 3 * q / 4 then -1 else 1
  refine ⟨fun j ↦ f (j.1 + 1), fun j ↦ ?_, ?_⟩
  · dsimp [f]
    split_ifs <;> simp
  · rw [sum_fin_eq_sum_Icc q (fun j ↦ (f j : ℂ) * complexOmega q ^ j)]
    have h1 : q / 4 ≤ 3 * q / 4 := by omega
    have h2 : 3 * q / 4 ≤ q - 1 := by omega
    rw [sum_Icc_split (b := 3 * q / 4) (by omega) h2,
      sum_Icc_split (b := q / 4) (by omega) h1]
    have hs1 :
        (∑ j ∈ Finset.Icc 1 (q / 4), (f j : ℂ) * complexOmega q ^ j) =
          ∑ j ∈ Finset.Icc 1 (q / 4), complexOmega q ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      simp [f, hj.2]
    have hs2 :
        (∑ j ∈ Finset.Icc (q / 4 + 1) (3 * q / 4), (f j : ℂ) * complexOmega q ^ j) =
          -(∑ j ∈ Finset.Icc (q / 4 + 1) (3 * q / 4), complexOmega q ^ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hnot : ¬ j ≤ q / 4 := by omega
      simp [f, hnot, hj.2]
    have hs3 :
        (∑ j ∈ Finset.Icc (3 * q / 4 + 1) (q - 1), (f j : ℂ) * complexOmega q ^ j) =
          ∑ j ∈ Finset.Icc (3 * q / 4 + 1) (q - 1), complexOmega q ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hnot1 : ¬ j ≤ q / 4 := by omega
      have hnot2 : ¬ j ≤ 3 * q / 4 := by omega
      simp [f, hnot1, hnot2]
    rw [hs1, hs2, hs3, ← sub_eq_add_neg]
    rfl

/-- For odd `q ≥ 3`, the North Pole `northPole q` is purely imaginary (its real part is `0`). -/
theorem northPole_re_eq_zero {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    (northPole q).re = 0 := by
  rcases hodd with ⟨k, rfl⟩
  unfold northPole
  have hq1 : (2 * k + 1 - 1) / 2 = k := by omega
  have hq2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hq3 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hq1, hq2, hq3, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  have hpair :
      (∑ j ∈ Finset.Icc (k + 1) (2 * k), (complexOmega (2 * k + 1) ^ j).re) =
        ∑ j ∈ Finset.Icc 1 k, (complexOmega (2 * k + 1) ^ j).re := by
    rw [sum_Icc_reflect_odd]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    exact complexOmega_pow_sub_re (by omega) (by omega)
  rw [hpair, sub_self]

/-- For even `q ≥ 2`, the North Pole `northPole q` has real part `1` (lying strictly in the
right half-plane, confirming that `northPole q` is purely imaginary only when `q` is odd). -/
theorem northPole_re_eq_one_of_even {q : ℕ} (hq : 2 ≤ q) (heven : Even q) :
    (northPole q).re = 1 := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  unfold northPole
  have hq1 : (k + k - 1) / 2 = k - 1 := by omega
  have hq2 : (k + k + 1) / 2 = k := by omega
  have hq3 : k + k - 1 = 2 * k - 1 := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hq1, hq2, hq3, h2k, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  rw [sum_Icc_split (a := k) (b := k) (c := 2 * k - 1) (by omega) (by omega),
    Finset.Icc_self, Finset.sum_singleton]
  have hmid : (complexOmega (2 * k) ^ k).re = -1 := by
    rw [complexOmega_pow_re]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have harg : 2 * Real.pi * (k : ℝ) / ((2 * k : ℕ) : ℝ) = Real.pi := by
      push_cast; field_simp [hk_ne]
    rw [harg, Real.cos_pi]
  have hpair :
      (∑ j ∈ Finset.Icc (k + 1) (2 * k - 1), (complexOmega (2 * k) ^ j).re) =
        ∑ j ∈ Finset.Icc 1 (k - 1), (complexOmega (2 * k) ^ j).re := by
    have hr := sum_Icc_reflect_eq (q := 2 * k) (a := 1) (b := k - 1) (by omega) (by omega)
      (fun j ↦ (complexOmega (2 * k) ^ j).re)
    have ha : 2 * k - (k - 1) = k + 1 := by omega
    have hb : 2 * k - 1 = 2 * k - 1 := rfl
    rw [ha, hb] at hr
    rw [hr]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    exact complexOmega_pow_sub_re (by omega) (by omega)
  rw [hmid, hpair]
  ring

/-- For odd `q ≥ 3`, the imaginary part of `northPole q` equals
`2 * ∑_{j = 1}^{(q - 1) / 2} sin(2πj / q)`. -/
theorem northPole_im_eq {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    (northPole q).im =
      2 * ∑ j ∈ Finset.Icc 1 ((q - 1) / 2), Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ)) := by
  rcases hodd with ⟨k, rfl⟩
  unfold northPole
  have hq1 : (2 * k + 1 - 1) / 2 = k := by omega
  have hq2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hq3 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hq1, hq2, hq3, Complex.sub_im, Complex.im_sum, Complex.im_sum]
  have hpair :
      (∑ j ∈ Finset.Icc (k + 1) (2 * k), (complexOmega (2 * k + 1) ^ j).im) =
        -(∑ j ∈ Finset.Icc 1 k, (complexOmega (2 * k + 1) ^ j).im) := by
    rw [sum_Icc_reflect_odd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    exact complexOmega_pow_sub_im (by omega) (by omega)
  rw [hpair, sub_neg_eq_add, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ complexOmega_pow_im (2 * k + 1) j

/-- For odd `q ≥ 3`, the North Pole `northPole q` has strictly positive imaginary part. -/
theorem northPole_im_pos {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    0 < (northPole q).im := by
  rw [northPole_im_eq hq hodd]
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hnonempty : (Finset.Icc 1 ((q - 1) / 2)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine mul_pos two_pos (Finset.sum_pos (fun j hj ↦ ?_) hnonempty)
  simp only [Finset.mem_Icc] at hj
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    positivity
  · have hjle : 2 * (j : ℝ) < (q : ℝ) := by
      have : 2 * j < q := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ hqpos]
    nlinarith [Real.pi_pos]

private lemma sum_Icc_im_reflect_zero {q a b : ℕ} (hq : 0 < q) (hsum : a + b = q) :
    (∑ j ∈ Finset.Icc a b, (complexOmega q ^ j).im) = 0 := by
  by_cases hab : a ≤ b
  · have hb : b ≤ q := by omega
    have hr := sum_Icc_reflect_eq (q := q) (a := a) (b := b) (by omega) hb
      (fun j ↦ (complexOmega q ^ j).im)
    have h1 : q - b = a := by omega
    have h2 : q - a = b := by omega
    rw [h1, h2] at hr
    have hneg :
        (∑ j ∈ Finset.Icc a b, (complexOmega q ^ j).im) =
          -(∑ j ∈ Finset.Icc a b, (complexOmega q ^ j).im) := by
      calc
        (∑ j ∈ Finset.Icc a b, (complexOmega q ^ j).im)
            = ∑ j ∈ Finset.Icc a b, (complexOmega q ^ (q - j)).im := hr
        _ = ∑ j ∈ Finset.Icc a b, -(complexOmega q ^ j).im := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp only [Finset.mem_Icc] at hj
              exact complexOmega_pow_sub_im hq (by omega)
        _ = -(∑ j ∈ Finset.Icc a b, (complexOmega q ^ j).im) := Finset.sum_neg_distrib _
    linarith
  · have hempty : Finset.Icc a b = ∅ := by
      ext j
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]

private lemma im_sum_Icc_pair_cancel {q a b : ℕ} (hq : 0 < q) (ha : a ≤ q) (hb : b ≤ q) :
    (∑ j ∈ Finset.Icc (q - b) (q - a), (complexOmega q ^ j).im) =
      -(∑ j ∈ Finset.Icc a b, (complexOmega q ^ j).im) := by
  rw [sum_Icc_reflect_eq ha hb (fun j ↦ (complexOmega q ^ j).im), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  exact complexOmega_pow_sub_im hq (by omega)

/-- For every integer `q ≥ 3` not divisible by `4` (in particular, for every odd `q ≥ 3`),
the East Pole `eastPole q` is real (its imaginary part is `0`). -/
theorem eastPole_im_eq_zero {q : ℕ} (hq : 3 ≤ q) (h4 : ¬ 4 ∣ q) :
    (eastPole q).im = 0 := by
  unfold eastPole
  rw [Complex.add_im, Complex.sub_im, Complex.im_sum, Complex.im_sum, Complex.im_sum]
  have hqpos : 0 < q := by omega
  have hsym : (∑ j ∈ Finset.Icc (q / 4 + 1) (3 * q / 4), (complexOmega q ^ j).im) = 0 :=
    sum_Icc_im_reflect_zero hqpos (by omega)
  have hpair :
      (∑ j ∈ Finset.Icc (3 * q / 4 + 1) (q - 1), (complexOmega q ^ j).im) =
        -(∑ j ∈ Finset.Icc 1 (q / 4), (complexOmega q ^ j).im) := by
    have hc := im_sum_Icc_pair_cancel (q := q) (a := 1) (b := q / 4) hqpos (by omega) (by omega)
    have hlo : q - q / 4 = 3 * q / 4 + 1 := by omega
    rw [hlo] at hc
    exact hc
  rw [hsym, hpair]
  ring

/-- For odd `q ≥ 3`, the East Pole `eastPole q` is real (its imaginary part is `0`). -/
theorem eastPole_im_eq_zero_of_odd {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    (eastPole q).im = 0 := by
  refine eastPole_im_eq_zero hq ?_
  rcases hodd with ⟨k, rfl⟩
  omega

/-- When `4 ∣ q` and `q ≥ 3`, the floor-index formula `eastPole q` has imaginary part `2`
(and is therefore not real). -/
theorem eastPole_im_eq_two_of_four_dvd {q : ℕ} (hq : 3 ≤ q) (h4 : 4 ∣ q) :
    (eastPole q).im = 2 := by
  rcases h4 with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hqpos : 0 < 4 * k := by omega
  unfold eastPole
  rw [Complex.add_im, Complex.sub_im, Complex.im_sum, Complex.im_sum, Complex.im_sum]
  have hq1 : 4 * k / 4 = k := by omega
  have hq2 : 3 * (4 * k) / 4 = 3 * k := by omega
  rw [hq1, hq2]
  have hsplit1 :
      (∑ j ∈ Finset.Icc 1 k, (complexOmega (4 * k) ^ j).im) =
        (∑ j ∈ Finset.Icc 1 (k - 1), (complexOmega (4 * k) ^ j).im) +
          (complexOmega (4 * k) ^ k).im := by
    have hs := sum_Icc_split (a := 1) (b := k - 1) (c := k) (by omega) (by omega)
      (fun j ↦ (complexOmega (4 * k) ^ j).im)
    have hsing : k - 1 + 1 = k := by omega
    simpa [hsing] using hs
  have hsplit2 :
      (∑ j ∈ Finset.Icc (k + 1) (3 * k), (complexOmega (4 * k) ^ j).im) =
        (∑ j ∈ Finset.Icc (k + 1) (3 * k - 1), (complexOmega (4 * k) ^ j).im) +
          (complexOmega (4 * k) ^ (3 * k)).im := by
    have hs := sum_Icc_split (a := k + 1) (b := 3 * k - 1) (c := 3 * k)
      (by omega) (by omega) (fun j ↦ (complexOmega (4 * k) ^ j).im)
    have hsing : 3 * k - 1 + 1 = 3 * k := by omega
    simpa [hsing] using hs
  have hsym :
      (∑ j ∈ Finset.Icc (k + 1) (3 * k - 1), (complexOmega (4 * k) ^ j).im) = 0 :=
    sum_Icc_im_reflect_zero hqpos (by omega)
  have hpair :
      (∑ j ∈ Finset.Icc (3 * k + 1) (4 * k - 1), (complexOmega (4 * k) ^ j).im) =
        -(∑ j ∈ Finset.Icc 1 (k - 1), (complexOmega (4 * k) ^ j).im) := by
    have hc := im_sum_Icc_pair_cancel (q := 4 * k) (a := 1) (b := k - 1) hqpos (by omega)
      (by omega)
    have hlo : 4 * k - (k - 1) = 3 * k + 1 := by omega
    rw [hlo] at hc
    exact hc
  have hk_im : (complexOmega (4 * k) ^ k).im = 1 := by
    rw [complexOmega_pow_im]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hangle : 2 * Real.pi * (k : ℝ) / ((4 * k : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast
      field_simp [hk_ne]
      ring
    rw [hangle, Real.sin_pi_div_two]
  have h3k_im : (complexOmega (4 * k) ^ (3 * k)).im = -1 := by
    have hsub : 3 * k = 4 * k - k := by omega
    rw [hsub, complexOmega_pow_sub_im hqpos (by omega), hk_im]
  rw [hsplit1, hsplit2, hsym, hpair, hk_im, h3k_im]
  ring

/-- Concrete counterexample showing `(eastPole 4).im = 2 ≠ 0`. -/
theorem eastPole_im_four : (eastPole 4).im = 2 :=
  eastPole_im_eq_two_of_four_dvd (by decide) ⟨1, rfl⟩

/-- For odd `q ≥ 3`, the Euclidean norm of `northPole q` equals its imaginary part. -/
theorem norm_northPole_eq {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    ‖northPole q‖ = (northPole q).im := by
  have hre : (northPole q).re = 0 := northPole_re_eq_zero hq hodd
  have him : 0 < (northPole q).im := northPole_im_pos hq hodd
  have hsq : ‖northPole q‖ ^ 2 = (northPole q).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre]
    ring
  nlinarith [norm_nonneg (northPole q)]

/-- For odd `q ≥ 3`, the Euclidean norm of `northPole q` equals
`∑_{j = 1}^{q - 1} |sin(2πj / q)|`. -/
theorem norm_northPole_eq_sum_abs_sin {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    ‖northPole q‖ = ∑ j ∈ Finset.Icc 1 (q - 1), |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ))| := by
  rw [norm_northPole_eq hq hodd, northPole_im_eq hq hodd]
  rcases hodd with ⟨k, rfl⟩
  have hq1 : (2 * k + 1 - 1) / 2 = k := by omega
  have hq3 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hq1, hq3, sum_Icc_split (a := 1) (b := k) (c := 2 * k) (by omega) (by omega)]
  have hqpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hfirst :
      (∑ j ∈ Finset.Icc 1 k, |Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ))|) =
        ∑ j ∈ Finset.Icc 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · positivity
    · rw [div_le_iff₀ hqpos]
      have hjk : 2 * (j : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : 2 * j ≤ 2 * k + 1 := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
  have hsecond :
      (∑ j ∈ Finset.Icc (k + 1) (2 * k),
        |Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ))|) =
        ∑ j ∈ Finset.Icc 1 k, |Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ))| := by
    rw [sum_Icc_reflect_odd]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [← complexOmega_pow_im, complexOmega_pow_sub_im (by omega) (by omega),
      abs_neg, complexOmega_pow_im]
  rw [hsecond, hfirst, two_mul]

/-! ### Trigonometric extremality lemma for odd `q ≥ 3` -/

private lemma abs_sin_zmod_well_defined {q : ℕ} (hq : 0 < q) (φ : ℝ) (a : ℤ) :
    |Real.sin (2 * Real.pi * ((a % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) - φ)| =
      |Real.sin (2 * Real.pi * (a : ℝ) / (q : ℝ) - φ)| := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv : (a : ℝ) = (q : ℝ) * ((a / (q : ℤ) : ℤ) : ℝ) + ((a % (q : ℤ) : ℤ) : ℝ) := by
    have h : (q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) = a := Int.mul_ediv_add_emod a (q : ℤ)
    have h' : (((q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hangle :
      2 * Real.pi * ((a % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) - φ =
        (2 * Real.pi * (a : ℝ) / (q : ℝ) - φ) - ((a / (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    field_simp [hq']
    rw [hdiv]
    ring
  rw [hangle, Real.sin_sub_int_mul_two_pi]

private lemma sum_abs_sin_shift_int_step {q : ℕ} (hodd : Odd q) (φ : ℝ) (m : ℤ) :
    ∃ j₀ ∈ Finset.range q,
      |Real.sin (-φ)| =
        |Real.sin (2 * Real.pi * (j₀ : ℝ) / (q : ℝ) - (φ - (m : ℝ) * (Real.pi / (q : ℝ))))| ∧
      (∑ j ∈ Finset.range q, |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - φ)|) =
        ∑ j ∈ Finset.range q,
          |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) -
            (φ - (m : ℝ) * (Real.pi / (q : ℝ))))| := by
  rcases hodd with ⟨k, rfl⟩
  have hqpos : 0 < 2 * k + 1 := by omega
  have hq' : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  let q' : ℕ := 2 * k + 1
  -- Let s : ℤ := m * k. Note 2π * s / q' + m * π / q' = m * π * (2k + 1) / (2k + 1) = m * π.
  let s : ℤ := m * (k : ℤ)
  let j₀ : ℕ := Int.toNat (s % (q' : ℤ))
  have hs_nonneg : 0 ≤ s % (q' : ℤ) := Int.emod_nonneg s (by omega)
  have hs_lt : s % (q' : ℤ) < (q' : ℤ) := Int.emod_lt_of_pos s (by omega)
  have hj₀_lt : j₀ < q' := by
    have : (j₀ : ℤ) = s % (q' : ℤ) := Int.toNat_of_nonneg hs_nonneg
    omega
  have hj₀_cast : (j₀ : ℝ) = ((s % (q' : ℤ) : ℤ) : ℝ) := by
    have : (j₀ : ℤ) = s % (q' : ℤ) := Int.toNat_of_nonneg hs_nonneg
    exact_mod_cast this
  refine ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_, ?_⟩
  · rw [hj₀_cast, abs_sin_zmod_well_defined hqpos]
    have hangle :
        2 * Real.pi * (s : ℝ) / (q' : ℝ) - (φ - (m : ℝ) * (Real.pi / (q' : ℝ))) =
          (-φ) - ((-m : ℤ) : ℝ) * Real.pi := by
      dsimp [s, q']
      push_cast
      field_simp [hq']
      ring
    rw [hangle, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
  · refine Finset.sum_nbij (fun j ↦ (j + j₀) % q') ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hqpos)
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at h
      have hj₁' : j₁ < q' := hj₁
      have hj₂' : j₂ < q' := hj₂
      have h1 : (j₁ + j₀) % q' = (j₂ + j₀) % q' := h
      have hsub : (j₁ + j₀ + (q' - j₀)) % q' = (j₂ + j₀ + (q' - j₀)) % q' := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hlhs : (j₁ + j₀ + (q' - j₀)) % q' = j₁ := by
        rw [show j₁ + j₀ + (q' - j₀) = j₁ + q' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj₁']
      have hrhs : (j₂ + j₀ + (q' - j₀)) % q' = j₂ := by
        rw [show j₂ + j₀ + (q' - j₀) = j₂ + q' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj₂']
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      have hj' : j < q' := hj
      refine ⟨(j + (q' - j₀)) % q', Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hqpos)),
        ?_⟩
      dsimp only
      rw [Nat.mod_add_mod, show j + (q' - j₀) + j₀ = j + q' by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj']
    · intro j _
      have hmod :
          (((j + j₀) % q' : ℕ) : ℝ) =
            ((((j : ℤ) + s) % (q' : ℤ) : ℤ) : ℝ) := by
        have hj₀z : (j₀ : ℤ) = s % (q' : ℤ) := Int.toNat_of_nonneg hs_nonneg
        have h1 : (((j + j₀) % q' : ℕ) : ℤ) = ((j : ℤ) + (j₀ : ℤ)) % (q' : ℤ) := by
          exact_mod_cast (Int.natCast_mod (j + j₀) q').symm
        have h2 : ((j : ℤ) + (j₀ : ℤ)) % (q' : ℤ) = ((j : ℤ) + s) % (q' : ℤ) := by
          rw [hj₀z, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have h12 : (((j + j₀) % q' : ℕ) : ℤ) = ((j : ℤ) + s) % (q' : ℤ) := h1.trans h2
        rw [← Int.cast_natCast (R := ℝ), h12]
      rw [hmod, abs_sin_zmod_well_defined hqpos]
      have hangle :
          2 * Real.pi * (((j : ℤ) + s : ℤ) : ℝ) / (q' : ℝ) -
              (φ - (m : ℝ) * (Real.pi / (q' : ℝ))) =
            (2 * Real.pi * (j : ℝ) / (q' : ℝ) - φ) - ((-m : ℤ) : ℝ) * Real.pi := by
        dsimp [s, q']
        push_cast
        field_simp [hq']
        ring
      rw [hangle, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul]

private lemma abs_sin_le_of_small_shift {q j : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hj : j ∈ Finset.range q) {ψ : ℝ}
    (hψ : |ψ| ≤ Real.pi / (2 * (q : ℝ))) :
    |Real.sin ψ| ≤ |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - ψ)| := by
  simp only [Finset.mem_range] at hj
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hψ_lo : -(Real.pi / (2 * (q : ℝ))) ≤ ψ := (abs_le.mp hψ).1
  have hψ_hi : ψ ≤ Real.pi / (2 * (q : ℝ)) := (abs_le.mp hψ).2
  have hψ_half : |ψ| ≤ Real.pi / 2 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have h1 : Real.pi / (2 * (q : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hψ.trans h1
  have hsin_abs : |Real.sin ψ| = Real.sin |ψ| := by
    rcases le_total 0 ψ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_of_nonneg h]))]
    · have hneg : 0 ≤ Real.sin (-ψ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h])
      rw [Real.sin_neg] at hneg
      rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hsin_abs]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, Real.sin_neg, abs_neg, hsin_abs,
      le_refl]
  · rcases hodd with ⟨k, rfl⟩
    have hq_eq : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    by_cases hjk : j ≤ k
    · set θ := 2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hθ_ge : |ψ| ≤ θ := by
        have h1 : 2 * Real.pi * (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
            2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
          gcongr
        have h2 : Real.pi / ((2 * k + 1 : ℕ) : ℝ) ≤
            2 * Real.pi * (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hqpos hqpos]
          nlinarith
        have h3 : |ψ| + ψ ≤ Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
          have : 2 * (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) =
              Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by ring
          linarith
        dsimp [θ]
        linarith
      have hθ_le : θ ≤ Real.pi - |ψ| := by
        have h1 : 2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
            Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hqpos]
          nlinarith [hq_eq]
        have h2 : |ψ| - ψ ≤ Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
          have : 2 * (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) =
              Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by ring
          linarith
        dsimp [θ]
        linarith
      have hsin_nonneg : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (le_trans (abs_nonneg ψ) hθ_ge)
          (le_trans hθ_le (by linarith [abs_nonneg ψ]))
      rw [abs_of_nonneg hsin_nonneg]
      rcases le_total θ (Real.pi / 2) with hle | hge
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ψ]) hle hθ_ge
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ψ])
          (by linarith) (by linarith)
    · set α := 2 * Real.pi - (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ)
      have hjlo : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
      have hjhi : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show j ≤ 2 * k by omega)
      have hα_ge : |ψ| ≤ α := by
        have h1 : Real.pi / ((2 * k + 1 : ℕ) : ℝ) ≤
            2 * Real.pi - 2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hqpos]
          nlinarith [hq_eq]
        have h2 : |ψ| - ψ ≤ Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
          have : 2 * (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) =
              Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by ring
          linarith
        dsimp [α]
        linarith
      have hα_le : α ≤ Real.pi - |ψ| := by
        have h1 : 2 * Real.pi - 2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
            Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
          have h2 : Real.pi + Real.pi / ((2 * k + 1 : ℕ) : ℝ) ≤
              2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hqpos]
            have h3 : (Real.pi + Real.pi / ((2 * k + 1 : ℕ) : ℝ)) * ((2 * k + 1 : ℕ) : ℝ) =
                Real.pi * ((2 * k + 1 : ℕ) : ℝ) + Real.pi := by
              field_simp [hqpos.ne']
            rw [h3]
            nlinarith [hq_eq]
          linarith
        have h2 : |ψ| + ψ ≤ Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
          have : 2 * (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) =
              Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by ring
          linarith
        dsimp [α]
        linarith
      have hsin_eq :
          |Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ)| = Real.sin α := by
        have hrew : 2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ = 2 * Real.pi - α := by
          dsimp [α]; ring
        rw [hrew, Real.sin_two_pi_sub, abs_neg]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (le_trans (abs_nonneg ψ) hα_ge) (le_trans hα_le (by linarith [abs_nonneg ψ])))
      rw [hsin_eq]
      rcases le_total α (Real.pi / 2) with hle | hge
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ψ]) hle hα_ge
      · rw [← Real.sin_pi_sub α]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ψ])
          (by linarith) (by linarith)

private lemma sin_nonneg_of_half_odd_shift {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {ψ : ℝ}
    (hψ : |ψ| ≤ Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) :
    0 ≤ Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) + ψ) := by
  have hqpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hq_eq : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hψ_lo : -(Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) ≤ ψ := (abs_le.mp hψ).1
  have hψ_hi : ψ ≤ Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)) := (abs_le.mp hψ).2
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · have h1 : Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)) ≤
        2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hqpos]
      nlinarith [mul_pos hpi hqpos]
    linarith
  · have h1 : 2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) +
        Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)) ≤ Real.pi := by
      have h2 : (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) +
          Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) * (2 * ((2 * k + 1 : ℕ) : ℝ)) =
          4 * Real.pi * (j : ℝ) + Real.pi := by
        field_simp [hqpos.ne']
        ring
      nlinarith [hq_eq]
    linarith

private lemma sum_Icc_abs_sin_small_shift {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) {ψ : ℝ}
    (hψ : |ψ| ≤ Real.pi / (2 * (q : ℝ))) :
    (∑ j ∈ Finset.Icc 1 (q - 1), |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - ψ)|) =
      Real.cos ψ * ‖northPole q‖ := by
  have hnorm := norm_northPole_eq hq hodd
  have him := northPole_im_eq hq hodd
  rcases hodd with ⟨k, rfl⟩
  have hqpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (2 * k + 1 - 1) / 2 = k := by omega
  have hq3 : 2 * k + 1 - 1 = 2 * k := by omega
  have hnegψ : |-ψ| ≤ Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)) := by rwa [abs_neg]
  rw [hq3, sum_Icc_split (a := 1) (b := k) (c := 2 * k) (by omega) (by omega)]
  have hfirst :
      (∑ j ∈ Finset.Icc 1 k,
        |Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ)|) =
        ∑ j ∈ Finset.Icc 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have h := sin_nonneg_of_half_odd_shift hj.1 hj.2 hnegψ
    rw [sub_eq_add_neg]
    exact abs_of_nonneg h
  have hsecond :
      (∑ j ∈ Finset.Icc (k + 1) (2 * k),
        |Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ)|) =
        ∑ j ∈ Finset.Icc 1 k, Real.sin (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) + ψ) := by
    rw [sum_Icc_reflect_odd]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hcast : ((2 * k + 1 - j : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) - (j : ℝ) :=
      Nat.cast_sub (by omega)
    have hangle :
        2 * Real.pi * ((2 * k + 1 - j : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - ψ =
          2 * Real.pi - (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) + ψ) := by
      rw [hcast]
      field_simp [hqpos.ne']
      ring
    rw [hangle, Real.sin_two_pi_sub, abs_neg]
    exact abs_of_nonneg (sin_nonneg_of_half_odd_shift hj.1 hj.2 hψ)
  rw [hfirst, hsecond, ← Finset.sum_add_distrib, hnorm, him, hq1, ← mul_assoc,
    mul_comm (Real.cos ψ) 2, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.sin_sub, Real.sin_add]
  ring

private lemma sum_Icc_abs_cos_sub_le_norm_northPole {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (θ : ℝ) :
    (∑ j ∈ Finset.Icc 1 (q - 1), |Real.cos (2 * Real.pi * (j : ℝ) / (q : ℝ) - θ)|) ≤
      ‖northPole q‖ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hstep_pos : 0 < Real.pi / (q : ℝ) := div_pos Real.pi_pos hqpos
  set φ := θ - Real.pi / 2
  have hcos_eq :
      (∑ j ∈ Finset.Icc 1 (q - 1), |Real.cos (2 * Real.pi * (j : ℝ) / (q : ℝ) - θ)|) =
        ∑ j ∈ Finset.Icc 1 (q - 1), |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - φ)| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrew : 2 * Real.pi * (j : ℝ) / (q : ℝ) - φ =
        (2 * Real.pi * (j : ℝ) / (q : ℝ) - θ) + Real.pi / 2 := by
      dsimp [φ]; ring
    rw [hrew, Real.sin_add_pi_div_two]
  rw [hcos_eq]
  let m : ℤ := round (φ / (Real.pi / (q : ℝ)))
  set ψ := φ - (m : ℝ) * (Real.pi / (q : ℝ))
  have hψ : |ψ| ≤ Real.pi / (2 * (q : ℝ)) := by
    have hround : |φ / (Real.pi / (q : ℝ)) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hrew : ψ = (φ / (Real.pi / (q : ℝ)) - (m : ℝ)) * (Real.pi / (q : ℝ)) := by
      dsimp [ψ]
      field_simp [hstep_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hstep_pos]
    have h1 := mul_le_mul_of_nonneg_right hround hstep_pos.le
    calc
      |φ / (Real.pi / (q : ℝ)) - (m : ℝ)| * (Real.pi / (q : ℝ))
          ≤ 1 / 2 * (Real.pi / (q : ℝ)) := h1
      _ = Real.pi / (2 * (q : ℝ)) := by ring
  obtain ⟨j₀, hj₀, hterm, hsum_eq⟩ := sum_abs_sin_shift_int_step hodd φ m
  have hrange_split (α : ℝ) :
      (∑ j ∈ Finset.range q, |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - α)|) =
        |Real.sin (-α)| +
          ∑ j ∈ Finset.Icc 1 (q - 1), |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - α)| := by
    have hq_succ : q = (q - 1) + 1 := by omega
    have hsplit :
        (∑ j ∈ Finset.range q, |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - α)|) =
          (∑ j ∈ Finset.range (q - 1),
            |Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (q : ℝ) - α)|) +
            |Real.sin (2 * Real.pi * ((0 : ℕ) : ℝ) / (q : ℝ) - α)| := by
      nth_rw 1 [hq_succ]
      exact Finset.sum_range_succ'
        (fun j ↦ |Real.sin (2 * Real.pi * (j : ℝ) / (q : ℝ) - α)|) (q - 1)
    rw [hsplit]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, add_comm]
    congr 1
    refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only
      omega
    · intro _ _
      rfl
  have hfull_φ := hrange_split φ
  have hfull_ψ := hrange_split ψ
  have hψ_small := sum_Icc_abs_sin_small_shift hq hodd hψ
  have hmin : |Real.sin ψ| ≤ |Real.sin (2 * Real.pi * (j₀ : ℝ) / (q : ℝ) - ψ)| :=
    abs_sin_le_of_small_shift hq hodd hj₀ hψ
  have hcos_le : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hnorm_nonneg : 0 ≤ ‖northPole q‖ := norm_nonneg _
  have hsin_neg_ψ : |Real.sin (-ψ)| = |Real.sin ψ| := by rw [Real.sin_neg, abs_neg]
  nlinarith

/-! ### Euclidean diameter of the complex cyclotomic box -/

/-- The Euclidean diameter of the complex cyclotomic box `complexBox q N`: the maximum Euclidean
distance `‖z - w‖` over all pairs `z, w ∈ complexBox q N`. -/
noncomputable def complexEuclideanDiameter (q N : ℕ) : ℝ :=
  ((complexBox q N) ×ˢ (complexBox q N)).sup'
    ((complexBox_nonempty q N).product (complexBox_nonempty q N))
    (fun z ↦ ‖z.1 - z.2‖)

/-- Definitional unfolding of `complexEuclideanDiameter`. -/
theorem complexEuclideanDiameter_def (q N : ℕ) :
    complexEuclideanDiameter q N =
      ((complexBox q N) ×ˢ (complexBox q N)).sup'
        ((complexBox_nonempty q N).product (complexBox_nonempty q N))
        (fun z ↦ ‖z.1 - z.2‖) := by rfl

private lemma norm_sub_le_two_mul_norm_northPole {q N : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    {z w : ℂ} (hz : z ∈ complexBox q N) (hw : w ∈ complexBox q N) :
    ‖z - w‖ ≤ 2 * (N : ℝ) * ‖northPole q‖ := by
  rw [mem_complexBox_iff] at hz hw
  rcases hz with ⟨a, ha, rfl⟩
  rcases hw with ⟨b, hb, rfl⟩
  set d : ℂ :=
    (∑ j : Fin (q - 1), (a j : ℂ) * complexOmega q ^ (j.1 + 1)) -
      (∑ j : Fin (q - 1), (b j : ℂ) * complexOmega q ^ (j.1 + 1))
  set θ : ℝ := Complex.arg d
  have hd_eq : (‖d‖ : ℂ) = d * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I d
    calc
      (‖d‖ : ℂ) = (‖d‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (-(θ : ℂ) * Complex.I) := by
            rw [mul_assoc, ← Complex.exp_add]
            have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, mul_one]
      _ = d * Complex.exp (-(θ : ℂ) * Complex.I) := by rw [h]
  have hnorm_re : ‖d‖ = (d * Complex.exp (-(θ : ℂ) * Complex.I)).re := by
    have := congrArg Complex.re hd_eq
    simpa using this
  rw [hnorm_re]
  have hd_sum :
      d * Complex.exp (-(θ : ℂ) * Complex.I) =
        ∑ j : Fin (q - 1),
          (((a j - b j : ℤ) : ℂ)) *
            (complexOmega q ^ (j.1 + 1) * Complex.exp (-(θ : ℂ) * Complex.I)) := by
    dsimp [d]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hd_sum, Complex.re_sum]
  have hterm_re :
      ∀ j : Fin (q - 1),
        (((a j - b j : ℤ) : ℂ) *
            (complexOmega q ^ (j.1 + 1) * Complex.exp (-(θ : ℂ) * Complex.I))).re =
          ((a j - b j : ℤ) : ℝ) *
            Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ) := by
    intro j
    rw [complexOmega_pow_eq_exp, ← Complex.exp_add]
    have harg :
        ((2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I +
            -(θ : ℂ) * Complex.I =
          (((2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [harg]
    have hcast : ((a j - b j : ℤ) : ℂ) = (((a j - b j : ℤ) : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  calc
    (∑ j : Fin (q - 1),
        (((a j - b j : ℤ) : ℂ) *
          (complexOmega q ^ (j.1 + 1) * Complex.exp (-(θ : ℂ) * Complex.I))).re)
        = ∑ j : Fin (q - 1),
            ((a j - b j : ℤ) : ℝ) *
              Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ) :=
          Finset.sum_congr rfl fun j _ ↦ hterm_re j
    _ ≤ ∑ j : Fin (q - 1),
          (2 * (N : ℝ)) *
            |Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ)| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have haj := ha j
          have hbj := hb j
          have hdiff : |((a j - b j : ℤ) : ℝ)| ≤ 2 * (N : ℝ) := by
            have h1 : -(2 * (N : ℤ)) ≤ a j - b j := by omega
            have h2 : a j - b j ≤ 2 * (N : ℤ) := by omega
            rw [abs_le]
            constructor <;> exact_mod_cast (by assumption)
          calc
            ((a j - b j : ℤ) : ℝ) *
                Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ)
                ≤ |((a j - b j : ℤ) : ℝ) *
                    Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ)| := le_abs_self _
            _ = |((a j - b j : ℤ) : ℝ)| *
                  |Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ)| := abs_mul _ _
            _ ≤ (2 * (N : ℝ)) *
                  |Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ)| :=
              mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    _ = 2 * (N : ℝ) *
          ∑ j : Fin (q - 1),
            |Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (q : ℝ) - θ)| := by
          rw [← Finset.mul_sum]
    _ = 2 * (N : ℝ) *
          ∑ j ∈ Finset.Icc 1 (q - 1),
            |Real.cos (2 * Real.pi * (j : ℝ) / (q : ℝ) - θ)| := by
          rw [sum_fin_eq_sum_Icc q
            (fun j ↦ |Real.cos (2 * Real.pi * (j : ℝ) / (q : ℝ) - θ)|)]
    _ ≤ 2 * (N : ℝ) * ‖northPole q‖ :=
          mul_le_mul_of_nonneg_left
            (sum_Icc_abs_cos_sub_le_norm_northPole hq hodd θ) (by positivity)

/-- For odd `q ≥ 3` and every `N : ℕ`, the Euclidean diameter of `complexBox q N` equals
`2 * N * ‖northPole q‖`. -/
theorem complexEuclideanDiameter_eq_two_mul {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (N : ℕ) :
    complexEuclideanDiameter q N = 2 * (N : ℝ) * ‖northPole q‖ := by
  apply le_antisymm
  · unfold complexEuclideanDiameter
    refine Finset.sup'_le _ _ fun z hz ↦ ?_
    rw [Finset.mem_product] at hz
    exact norm_sub_le_two_mul_norm_northPole hq hodd hz.1 hz.2
  · have hnp : northPole q ∈ complexVertices q 1 := northPole_mem_complexVertices hq hodd
    have hsp : southPole q ∈ complexVertices q 1 := neg_mem_complexVertices hnp
    have hnpN : (N : ℂ) * northPole q ∈ complexBox q N := by
      refine complexVertices_subset_complexBox q N ?_
      rw [complexVertices_scale]
      exact Finset.mem_image_of_mem _ hnp
    have hspN : (N : ℂ) * southPole q ∈ complexBox q N := by
      refine complexVertices_subset_complexBox q N ?_
      rw [complexVertices_scale]
      exact Finset.mem_image_of_mem _ hsp
    have hmem :
        ((N : ℂ) * northPole q, (N : ℂ) * southPole q) ∈
          (complexBox q N) ×ˢ (complexBox q N) :=
      Finset.mem_product.mpr ⟨hnpN, hspN⟩
    have hle :
        ‖(N : ℂ) * northPole q - (N : ℂ) * southPole q‖ ≤ complexEuclideanDiameter q N :=
      Finset.le_sup' (f := fun z : ℂ × ℂ ↦ ‖z.1 - z.2‖) hmem
    have hval :
        ‖(N : ℂ) * northPole q - (N : ℂ) * southPole q‖ = 2 * (N : ℝ) * ‖northPole q‖ := by
      unfold southPole
      have hrew : (N : ℂ) * northPole q - (N : ℂ) * (-northPole q) =
          ((2 * (N : ℝ) : ℝ) : ℂ) * northPole q := by
        push_cast
        ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

/-- For odd `q ≥ 3` and every `N : ℕ`, the Euclidean diameter of `complexBox q N` equals
`N * ‖northPole q - southPole q‖`. -/
theorem complexEuclideanDiameter_eq {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (N : ℕ) :
    complexEuclideanDiameter q N = (N : ℝ) * ‖northPole q - southPole q‖ := by
  rw [complexEuclideanDiameter_eq_two_mul hq hodd N]
  unfold southPole
  rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat]
  ring

/-- For odd `q ≥ 3` and every `N : ℕ`, the Euclidean diameter of `complexBox q N` (cast to `ℂ`)
equals `(2 * N / I) * northPole q`. -/
theorem complexEuclideanDiameter_eq_div_I {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (N : ℕ) :
    (complexEuclideanDiameter q N : ℂ) = (2 * (N : ℂ) / Complex.I) * northPole q := by
  rw [complexEuclideanDiameter_eq_two_mul hq hodd N, norm_northPole_eq hq hodd]
  have hre : (northPole q).re = 0 := northPole_re_eq_zero hq hodd
  have hnp : northPole q = ((northPole q).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
  conv_rhs => rw [hnp]
  push_cast
  field_simp [Complex.I_ne_zero]

end Papers.arxiv_2410_14473
