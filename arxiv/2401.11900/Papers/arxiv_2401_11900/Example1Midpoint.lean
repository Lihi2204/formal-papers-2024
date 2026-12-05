module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, Tomás Recio, M. Pilar Vélez,
   "Showing Proofs, Assessing Difficulty with GeoGebra Discovery", arXiv:2401.11900,
   https://arxiv.org/abs/2401.11900, DOI: https://doi.org/10.4204/EPTCS.398.8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11900.Theory

/-!
# Example 1: Equidistance of a Segment Midpoint

This module formalizes Section 3.1 (Example 1, `main.tex:155-158`) of Zoltán Kovács, Tomás Recio,
and M. Pilar Vélez, *Showing Proofs, Assessing Difficulty with GeoGebra Discovery*
(`arXiv:2401.11900`):

* For `A(a₁, a₂)` and `B(b₁, b₂)` with midpoint `F((a₁ + b₁)/2, (a₂ + b₂)/2)`, the displacement
  vectors are `FA = ((a₁ - b₁)/2, (a₂ - b₂)/2)` and `FB = ((b₁ - a₁)/2, (b₂ - a₂)/2)`, so the
  substituted equidistance thesis polynomial
  `((a₁ - b₁)/2)² + ((a₂ - b₂)/2)² - (((b₁ - a₁)/2)² + ((b₂ - a₂)/2)²)` simplifies identically to
  `0`.
* Hence the substituted statement has direct complexity `⊥` (the degree of the zero polynomial,
  strictly less than `0`, matching `main.tex:158`) and refutation complexity `0`.
* Without eliminating `F`, the 2-hypothesis system `H₁ : f₁ = (a₁ + b₁)/2`, `H₂ : f₂ = (a₂ + b₂)/2`
  with thesis `|FA|² - |FB|²` has exact direct complexity `1` and refutation complexity `2`,
  illustrating the sensitivity of complexity to algebraic encoding.
* The coordinate-plane squared-distance equidistance identity and a concrete non-degenerate witness
  are also proved over any commutative ring with invertible `2`.

## Main definitions

* `Papers.arxiv_2401_11900.example1Thesis`: the substituted thesis polynomial in
  `MvPolynomial (Fin 4) k` (`a₁, a₂, b₁, b₂`).
* `Papers.arxiv_2401_11900.example1FullHyp`,
  `Papers.arxiv_2401_11900.example1FullThesis`: the un-eliminated 6-variable system
  (`a₁, a₂, b₁, b₂, f₁, f₂`).

## Main results

* `Papers.arxiv_2401_11900.example1Thesis_eq_zero`: the substituted thesis is identically `0`.
* `Papers.arxiv_2401_11900.example1_directComplexity_eq_bot`,
  `Papers.arxiv_2401_11900.example1_directComplexity_lt_zero`: the direct complexity is `⊥ < 0`.
* `Papers.arxiv_2401_11900.example1_refutationComplexity_eq_zero`: the refutation complexity is
  `0`.
* `Papers.arxiv_2401_11900.example1Full_directComplexity_eq_one`,
  `Papers.arxiv_2401_11900.example1Full_refutationComplexity_eq_two`: exact complexities of the
  un-eliminated midpoint system.
* `Papers.arxiv_2401_11900.example1_midpoint_sqDist_eq`: planar squared-distance equidistance.
-/

public section

namespace Papers.arxiv_2401_11900

section SubstitutedFormulation

/-- Substituted thesis polynomial for Example 1 (`main.tex:157-158`) in variables
`(a₁, a₂, b₁, b₂) = (X 0, X 1, X 2, X 3)`:
`((a₁ - b₁)/2)² + ((a₂ - b₂)/2)² - (((b₁ - a₁)/2)² + ((b₂ - a₂)/2)²)`. -/
noncomputable def example1Thesis (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 4) k :=
  let h : MvPolynomial (Fin 4) k := MvPolynomial.C (⅟(2 : k))
  let a1 : MvPolynomial (Fin 4) k := MvPolynomial.X 0
  let a2 : MvPolynomial (Fin 4) k := MvPolynomial.X 1
  let b1 : MvPolynomial (Fin 4) k := MvPolynomial.X 2
  let b2 : MvPolynomial (Fin 4) k := MvPolynomial.X 3
  (h * (a1 - b1)) ^ 2 + (h * (a2 - b2)) ^ 2 - ((h * (b1 - a1)) ^ 2 + (h * (b2 - a2)) ^ 2)

/-- Displacement vector identity `A - F = ((a₁ - b₁)/2, (a₂ - b₂)/2)` for midpoint
`F = ((a₁ + b₁)/2, (a₂ + b₂)/2)` (Section 3.1, `main.tex:157`). -/
theorem example1_displacement_FA (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a1 a2 b1 b2 : k) :
    (a1 - ⅟(2 : k) * (a1 + b1), a2 - ⅟(2 : k) * (a2 + b2)) =
      (⅟(2 : k) * (a1 - b1), ⅟(2 : k) * (a2 - b2)) := by
  have h2 : (2 : k) * ⅟(2 : k) = 1 := mul_invOf_self (2 : k)
  ext
  · calc
      a1 - ⅟(2 : k) * (a1 + b1) = (2 * ⅟(2 : k)) * a1 - ⅟(2 : k) * (a1 + b1) := by rw [h2, one_mul]
      _ = ⅟(2 : k) * (a1 - b1) := by ring
  · calc
      a2 - ⅟(2 : k) * (a2 + b2) = (2 * ⅟(2 : k)) * a2 - ⅟(2 : k) * (a2 + b2) := by rw [h2, one_mul]
      _ = ⅟(2 : k) * (a2 - b2) := by ring

/-- Displacement vector identity `B - F = ((b₁ - a₁)/2, (b₂ - a₂)/2)` for midpoint
`F = ((a₁ + b₁)/2, (a₂ + b₂)/2)` (Section 3.1, `main.tex:157`). -/
theorem example1_displacement_FB (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a1 a2 b1 b2 : k) :
    (b1 - ⅟(2 : k) * (a1 + b1), b2 - ⅟(2 : k) * (a2 + b2)) =
      (⅟(2 : k) * (b1 - a1), ⅟(2 : k) * (b2 - a2)) := by
  have h2 : (2 : k) * ⅟(2 : k) = 1 := mul_invOf_self (2 : k)
  ext
  · calc
      b1 - ⅟(2 : k) * (a1 + b1) = (2 * ⅟(2 : k)) * b1 - ⅟(2 : k) * (a1 + b1) := by rw [h2, one_mul]
      _ = ⅟(2 : k) * (b1 - a1) := by ring
  · calc
      b2 - ⅟(2 : k) * (a2 + b2) = (2 * ⅟(2 : k)) * b2 - ⅟(2 : k) * (a2 + b2) := by rw [h2, one_mul]
      _ = ⅟(2 : k) * (b2 - a2) := by ring

/-- In Example 1 (`main.tex:157-158`), the substituted equidistance thesis polynomial simplifies
identically to `0`. -/
theorem example1Thesis_eq_zero (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example1Thesis k = 0 := by
  unfold example1Thesis
  ring

/-- For any hypothesis tuple `H`, the substituted Example 1 thesis has direct complexity `⊥` (the
degree of the zero polynomial, Section 3.1, `main.tex:158`). -/
theorem example1_directComplexity_eq_bot (k : Type*) [CommRing k] [Invertible (2 : k)]
    {m : ℕ} (H : Fin m → MvPolynomial (Fin 4) k) :
    directComplexity H (example1Thesis k) = ((⊥ : WithBot ℕ) : WithTop (WithBot ℕ)) :=
  (directComplexity_eq_bot_iff H (example1Thesis k)).mpr (example1Thesis_eq_zero k)

/-- The direct complexity of Example 1 is strictly negative (`< 0` in `WithTop (WithBot ℕ)`,
matching `main.tex:158, 215`). -/
theorem example1_directComplexity_lt_zero (k : Type*) [CommRing k] [Invertible (2 : k)]
    {m : ℕ} (H : Fin m → MvPolynomial (Fin 4) k) :
    directComplexity H (example1Thesis k) < (((0 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rw [example1_directComplexity_eq_bot k]
  exact WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe 0)

/-- Over any nontrivial commutative ring with invertible `2`, the refutation complexity of the
substituted Example 1 statement is `0` (witnessed by `1 = (-1) * (0 · t - 1)`). -/
theorem example1_refutationComplexity_eq_zero (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] {m : ℕ} (H : Fin m → MvPolynomial (Fin 4) k) :
    refutationComplexity H (example1Thesis k) = (((0 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rw [refutationComplexity_eq_coe_iff]
  refine ⟨?_, fun d hd ↦ absurd hd (Nat.not_lt_zero d)⟩
  rw [hasRefutationSyzygyOfDegree_iff]
  refine ⟨Fin.snoc 0 (-1), ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp [example1Thesis_eq_zero k, negatedThesis_eq]
  · rw [syzygyDegree_le_iff]
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, polyDegree_neg]
      exact polyDegree_C_le (1 : k)
    · simp

end SubstitutedFormulation

section UneliminatedFormulation

/-- Un-eliminated midpoint hypotheses in variables `(a₁, a₂, b₁, b₂, f₁, f₂) = (X 0, …, X 5)`:
`H₀ = f₁ - (a₁ + b₁)/2` and `H₁ = f₂ - (a₂ + b₂)/2`. -/
noncomputable def example1FullHyp (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Fin 2 → MvPolynomial (Fin 6) k :=
  let h : MvPolynomial (Fin 6) k := MvPolynomial.C (⅟(2 : k))
  ![MvPolynomial.X 4 - h * (MvPolynomial.X 0 + MvPolynomial.X 2),
    MvPolynomial.X 5 - h * (MvPolynomial.X 1 + MvPolynomial.X 3)]

/-- Un-eliminated equidistance thesis polynomial `|FA|² - |FB|²` in variables
`(a₁, a₂, b₁, b₂, f₁, f₂) = (X 0, …, X 5)`. -/
noncomputable def example1FullThesis (k : Type*) [CommRing k] : MvPolynomial (Fin 6) k :=
  (MvPolynomial.X 4 - MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 5 - MvPolynomial.X 1) ^ 2 -
    ((MvPolynomial.X 4 - MvPolynomial.X 2) ^ 2 + (MvPolynomial.X 5 - MvPolynomial.X 3) ^ 2)

/-- Explicit degree-`1` direct syzygy for the un-eliminated Example 1 system:
`|FA|² - |FB|² = 2 (b₁ - a₁) H₀ + 2 (b₂ - a₂) H₁`. -/
theorem example1Full_syzygy (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example1FullThesis k =
      (2 * (MvPolynomial.X 2 - MvPolynomial.X 0)) * example1FullHyp k 0 +
        (2 * (MvPolynomial.X 3 - MvPolynomial.X 1)) * example1FullHyp k 1 := by
  unfold example1FullThesis example1FullHyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h2 : (2 : MvPolynomial (Fin 6) k) * MvPolynomial.C (⅟(2 : k)) = 1 := by
    rw [← map_ofNat (MvPolynomial.C : k →+* MvPolynomial (Fin 6) k) 2, ← map_mul,
      mul_invOf_self, map_one]
  rw [← sub_eq_zero]
  set q : MvPolynomial (Fin 6) k := MvPolynomial.C (⅟(2 : k))
  have hfac :
      ((MvPolynomial.X 4 - MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 5 - MvPolynomial.X 1) ^ 2 -
        ((MvPolynomial.X 4 - MvPolynomial.X 2) ^ 2 + (MvPolynomial.X 5 - MvPolynomial.X 3) ^ 2)) -
      (2 * (MvPolynomial.X 2 - MvPolynomial.X 0) *
          (MvPolynomial.X 4 - q * (MvPolynomial.X 0 + MvPolynomial.X 2)) +
        2 * (MvPolynomial.X 3 - MvPolynomial.X 1) *
          (MvPolynomial.X 5 - q * (MvPolynomial.X 1 + MvPolynomial.X 3))) =
      (2 * q - 1) *
        ((MvPolynomial.X 2 - MvPolynomial.X 0) * (MvPolynomial.X 0 + MvPolynomial.X 2) +
          (MvPolynomial.X 3 - MvPolynomial.X 1) * (MvPolynomial.X 1 + MvPolynomial.X 3)) := by
    ring
  rw [hfac, h2, sub_self, zero_mul]

private lemma example1Full_four_point_data (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    let p00 : Fin 6 → k := fun _ ↦ 0
    let p10 : Fin 6 → k := fun j ↦ if j = 2 then 1 else 0
    let p01 : Fin 6 → k := fun j ↦ if j = 4 then 1 else 0
    let p11 : Fin 6 → k := fun j ↦ if j = 2 ∨ j = 4 then 1 else 0
    (∀ j, p11 j + p00 j = p10 j + p01 j) ∧
    (∀ i, MvPolynomial.eval p11 (example1FullHyp k i) -
      MvPolynomial.eval p10 (example1FullHyp k i) -
      MvPolynomial.eval p01 (example1FullHyp k i) +
      MvPolynomial.eval p00 (example1FullHyp k i) = 0) ∧
    MvPolynomial.eval p11 (example1FullThesis k) - MvPolynomial.eval p10 (example1FullThesis k) -
      MvPolynomial.eval p01 (example1FullThesis k) +
      MvPolynomial.eval p00 (example1FullThesis k) ≠ 0 := by
  intro p00 p10 p01 p11
  have h2ne : (2 : k) ≠ 0 := (isUnit_of_invertible (2 : k)).ne_zero
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases j <;> simp [p00, p10, p01, p11]
  · fin_cases i <;> simp [example1FullHyp, p00, p10, p01, p11]
  · have hval :
        MvPolynomial.eval p11 (example1FullThesis k) -
          MvPolynomial.eval p10 (example1FullThesis k) -
          MvPolynomial.eval p01 (example1FullThesis k) +
          MvPolynomial.eval p00 (example1FullThesis k) = 2 := by
      simp [example1FullThesis, p00, p10, p01, p11]
      ring
    rw [hval]
    exact h2ne

private lemma example1FullHyp_totalDegree_le_one (k : Type*) [CommRing k] [Invertible (2 : k)]
    (i : Fin 2) : (example1FullHyp k i).totalDegree ≤ 1 := by
  have hX : ∀ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) k).totalDegree ≤ 1 := fun j ↦
    polyDegree_le_coe_iff.mp (polyDegree_X_le j)
  fin_cases i
  · unfold example1FullHyp
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 4) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hX 0) (hX 2))
  · unfold example1FullHyp
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 5) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hX 1) (hX 3))

/-- The un-eliminated Example 1 midpoint system has exact direct complexity `1` over any
nontrivial commutative ring with invertible `2`. -/
theorem example1Full_directComplexity_eq_one (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    directComplexity (example1FullHyp k) (example1FullThesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rcases example1Full_four_point_data k with ⟨_, hH4, hT4⟩
  have hTne : example1FullThesis k ≠ 0 := by
    intro h0; simp [h0] at hT4
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ ?_⟩
  · rw [hasDirectSyzygyOfDegree_iff]
    refine ⟨![2 * (MvPolynomial.X 2 - MvPolynomial.X 0),
        2 * (MvPolynomial.X 3 - MvPolynomial.X 1)], ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      exact example1Full_syzygy k
    · rw [syzygyDegree_le_coe_iff]
      intro i
      have hX : ∀ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) k).totalDegree ≤ 1 :=
        fun j ↦ polyDegree_le_coe_iff.mp (polyDegree_X_le j)
      have h2C : (2 : MvPolynomial (Fin 6) k) = MvPolynomial.C 2 :=
        (map_ofNat (MvPolynomial.C : k →+* MvPolynomial (Fin 6) k) 2).symm
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [h2C]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 2) (hX 0))
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [h2C]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 3) (hX 1))
  · have hd0 : d = 0 := Nat.lt_one_iff.mp hd
    subst hd0
    exact not_hasDirectSyzygyOfDegree_zero_of_four_points _ _ _ _ hH4 hT4

/-- Concrete non-degenerate witness for Example 1 on `A = (0, 0)`, `B = (2, 4)`, `F = (1, 2)`
over any nontrivial commutative ring with invertible `2`. -/
theorem example1_nondegenerate_witness (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    let x : Fin 6 → k := ![0, 0, 2, 4, 1, 2]
    x 2 ≠ x 0 ∧
    (∀ i, MvPolynomial.eval x (example1FullHyp k i) = 0) ∧
    MvPolynomial.eval x (example1FullThesis k) = 0 := by
  have h2ne : (2 : k) ≠ 0 := (isUnit_of_invertible (2 : k)).ne_zero
  have h2 : ⅟(2 : k) * 2 = 1 := invOf_mul_self (2 : k)
  have h4 : ⅟(2 : k) * 4 = 2 := by
    calc ⅟(2 : k) * (4 : k) = (⅟(2 : k) * 2) * 2 := by ring
      _ = 2 := by rw [h2, one_mul]
  refine ⟨by simpa using h2ne, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp [example1FullHyp, h2]
    · simp [example1FullHyp, h4]
  · simp [example1FullThesis]; ring

/-- The un-eliminated Example 1 midpoint system has exact refutation complexity `2` over any
integral domain with invertible `2`. -/
theorem example1Full_refutationComplexity_eq_two (k : Type*) [CommRing k] [IsDomain k]
    [Invertible (2 : k)] :
    refutationComplexity (example1FullHyp k) (example1FullThesis k) =
      (((2 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rcases example1Full_four_point_data k with ⟨hpar, _, hT4⟩
  have hTdeg : 2 ≤ (example1FullThesis k).totalDegree :=
    two_le_totalDegree_of_parallelogram _ _ _ _ hpar hT4
  rcases example1_nondegenerate_witness k with ⟨_, hxH, _⟩
  exact refutationComplexity_eq_two_of_direct_one (example1Full_directComplexity_eq_one k)
    (fun i ↦ by have := example1FullHyp_totalDegree_le_one k i; omega) ⟨_, hxH⟩

end UneliminatedFormulation

section PlanarBridge

/-- Coordinate-plane squared-distance equidistance of midpoint `F = ((a₁ + b₁)/2, (a₂ + b₂)/2)`
from `A(a₁, a₂)` and `B(b₁, b₂)` over any commutative ring `k` with invertible `2`
(Section 3.1, `main.tex:157`). -/
theorem example1_midpoint_sqDist_eq (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a1 a2 b1 b2 : k) :
    let f1 := ⅟(2 : k) * (a1 + b1)
    let f2 := ⅟(2 : k) * (a2 + b2)
    (a1 - f1) ^ 2 + (a2 - f2) ^ 2 = (b1 - f1) ^ 2 + (b2 - f2) ^ 2 := by
  intro f1 f2
  have hFA := example1_displacement_FA k a1 a2 b1 b2
  have hFB := example1_displacement_FB k a1 a2 b1 b2
  have hFA1 : a1 - f1 = ⅟(2 : k) * (a1 - b1) := congrArg Prod.fst hFA
  have hFA2 : a2 - f2 = ⅟(2 : k) * (a2 - b2) := congrArg Prod.snd hFA
  have hFB1 : b1 - f1 = ⅟(2 : k) * (b1 - a1) := congrArg Prod.fst hFB
  have hFB2 : b2 - f2 = ⅟(2 : k) * (b2 - a2) := congrArg Prod.snd hFB
  rw [hFA1, hFA2, hFB1, hFB2]
  ring

end PlanarBridge

end Papers.arxiv_2401_11900
