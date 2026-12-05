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
# Example 2: Concurrence of the Three Medians of a Triangle

This module formalizes Section 3.2 (Example 2, `main.tex:160-230`) of Zoltán Kovács, Tomás Recio,
and M. Pilar Vélez, *Showing Proofs, Assessing Difficulty with GeoGebra Discovery*
(`arXiv:2401.11900`):

* The 14-variable algebraic encoding of the median concurrence theorem (`H₁, …, H₈` and `Thesis`,
  `main.tex:166-198`), with an explicit degree-`1` direct syzygy and sharp complexity bounds
  `directComplexity = 1` and `refutationComplexity = 2`.
* The `plex` Gröbner-basis decomposition `Thesis = (-g₁ + f₁) G[1] + (-f₂ + g₂) G[2] + G[7]`
  (`main.tex:210-213`), together with a compiling counterexample showing that the literal vector for
  `G[7]` printed at `main.tex:213` was copied from the specialized `A = (0, 0), B = (0, 1)` table
  at `main.tex:226`, and the exact repaired general `plex` expression for `G[7]`.
* The specialized `A = (0, 0), B = (0, 1)` 10-variable system (`main.tex:217-230`), verifying the
  exact `tdeg` Gröbner-basis elements `G[1], G[2], G[6], G[7], G[8]` and identity
  (`main.tex:219-229`), showing that both the `(g₂ - 1/2) G[7]` and `-G[8]` summands carry
  degree-`2` multipliers in the hypotheses while their degree-`2` terms cancel so the minimum
  direct complexity remains `1`.

## Main definitions

* `Papers.arxiv_2401_11900.example2Hyp`, `Papers.arxiv_2401_11900.example2Thesis`: the
  8 hypothesis polynomials and thesis polynomial in `MvPolynomial (Fin 14) k`.
* `Papers.arxiv_2401_11900.example2SpecHyp`, `Papers.arxiv_2401_11900.example2SpecThesis`:
  the specialized `A = (0, 0), B = (0, 1)` system in `MvPolynomial (Fin 10) k`.
* `Papers.arxiv_2401_11900.example2SpecG1`, `example2SpecG2`, `example2SpecG6`,
  `example2SpecG7`, `example2SpecG8`: the exact `tdeg` Gröbner-basis combinations from
  `main.tex:225-229`.

## Main results

* `Papers.arxiv_2401_11900.example2_direct_syzygy`,
  `Papers.arxiv_2401_11900.example2_directComplexity_eq_one`,
  `Papers.arxiv_2401_11900.example2_refutationComplexity_eq_two`: formal truth and exact direct
  (`1`) and refutation (`2`) complexities of the general medians system.
* `Papers.arxiv_2401_11900.example2_plex_identity`,
  `Papers.arxiv_2401_11900.example2_line213_literal_counterexample`: repaired `plex` identity
  and compiling counterexample for the copy-pasted vector at `main.tex:213`.
* `Papers.arxiv_2401_11900.example2Spec_tdeg_identity`,
  `Papers.arxiv_2401_11900.example2Spec_tdeg_G7_degree_two`,
  `Papers.arxiv_2401_11900.example2Spec_tdeg_G8_degree_two`,
  `Papers.arxiv_2401_11900.example2Spec_directComplexity_eq_one`,
  `Papers.arxiv_2401_11900.example2Spec_refutationComplexity_eq_two`: verification of
  `main.tex:219-230` and exact complexities of the specialized system.
-/

public section

namespace Papers.arxiv_2401_11900

section GeneralMedians

/-- The 8 hypothesis polynomials `H₁, …, H₈` of Example 2 (`main.tex:166-194`) in the 14 variables
`(a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, e₁, e₂, f₁, f₂, g₁, g₂) = (X 0, …, X 13)`:
`H₁, H₂` define midpoint `E` of `BC`; `H₃, H₄` define midpoint `D` of `AC`; `H₅, H₆` place `G` on
lines `AE` and `BD`; `H₇, H₈` define midpoint `F` of `AB`. -/
noncomputable def example2Hyp (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Fin 8 → MvPolynomial (Fin 14) k :=
  let h : MvPolynomial (Fin 14) k := MvPolynomial.C (⅟(2 : k))
  let a1 : MvPolynomial (Fin 14) k := MvPolynomial.X 0
  let a2 : MvPolynomial (Fin 14) k := MvPolynomial.X 1
  let b1 : MvPolynomial (Fin 14) k := MvPolynomial.X 2
  let b2 : MvPolynomial (Fin 14) k := MvPolynomial.X 3
  let c1 : MvPolynomial (Fin 14) k := MvPolynomial.X 4
  let c2 : MvPolynomial (Fin 14) k := MvPolynomial.X 5
  let d1 : MvPolynomial (Fin 14) k := MvPolynomial.X 6
  let d2 : MvPolynomial (Fin 14) k := MvPolynomial.X 7
  let e1 : MvPolynomial (Fin 14) k := MvPolynomial.X 8
  let e2 : MvPolynomial (Fin 14) k := MvPolynomial.X 9
  let f1 : MvPolynomial (Fin 14) k := MvPolynomial.X 10
  let f2 : MvPolynomial (Fin 14) k := MvPolynomial.X 11
  let g1 : MvPolynomial (Fin 14) k := MvPolynomial.X 12
  let g2 : MvPolynomial (Fin 14) k := MvPolynomial.X 13
  ![e1 - h * (b1 + c1),
    e2 - h * (b2 + c2),
    d1 - h * (a1 + c1),
    d2 - h * (a2 + c2),
    (g1 - a1) * (e2 - a2) - (g2 - a2) * (e1 - a1),
    (g1 - b1) * (d2 - b2) - (g2 - b2) * (d1 - b1),
    f1 - h * (a1 + b1),
    f2 - h * (a2 + b2)]

/-- The thesis polynomial of Example 2 (`main.tex:198`), expressing `G ∈ line CF`:
`(g₁ - c₁)(f₂ - c₂) - (g₂ - c₂)(f₁ - c₁)`. -/
noncomputable def example2Thesis (k : Type*) [CommRing k] : MvPolynomial (Fin 14) k :=
  (MvPolynomial.X 12 - MvPolynomial.X 4) * (MvPolynomial.X 11 - MvPolynomial.X 5) -
    (MvPolynomial.X 13 - MvPolynomial.X 5) * (MvPolynomial.X 10 - MvPolynomial.X 4)

/-- Explicit degree-`1` multiplier tuple expressing `example2Thesis k` as a combination of
`example2Hyp k`:
`[-(g₂ - a₂), g₁ - a₁, -(g₂ - b₂), g₁ - b₁, -1, -1, -(g₂ - c₂), g₁ - c₁]`. -/
noncomputable def example2DirectMultipliers (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 14) k :=
  ![-(MvPolynomial.X 13 - MvPolynomial.X 1),
    MvPolynomial.X 12 - MvPolynomial.X 0,
    -(MvPolynomial.X 13 - MvPolynomial.X 3),
    MvPolynomial.X 12 - MvPolynomial.X 2,
    -1,
    -1,
    -(MvPolynomial.X 13 - MvPolynomial.X 5),
    MvPolynomial.X 12 - MvPolynomial.X 4]

private lemma two_mul_C_invOf_two {σ k : Type*} [CommRing k] [Invertible (2 : k)] :
    (2 : MvPolynomial σ k) * MvPolynomial.C (⅟(2 : k)) = 1 := by
  rw [← map_ofNat (MvPolynomial.C : k →+* MvPolynomial σ k) 2, ← map_mul, mul_invOf_self, map_one]

/-- Exact polynomial identity showing `example2Thesis k` is a degree-`1` combination of
`example2Hyp k` (`main.tex:206-215`). -/
theorem example2_direct_syzygy (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2Thesis k = ∑ i : Fin 8, example2DirectMultipliers k i * example2Hyp k i := by
  rw [Fin.sum_univ_eight]
  unfold example2Thesis example2DirectMultipliers example2Hyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2q : (2 : MvPolynomial (Fin 14) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  rw [← sub_eq_zero]
  set q : MvPolynomial (Fin 14) k := MvPolynomial.C (⅟(2 : k))
  have hsub :
      ((MvPolynomial.X 12 - MvPolynomial.X 4) * (MvPolynomial.X 11 - MvPolynomial.X 5) -
        (MvPolynomial.X 13 - MvPolynomial.X 5) * (MvPolynomial.X 10 - MvPolynomial.X 4)) -
      (-(MvPolynomial.X 13 - MvPolynomial.X 1) *
          (MvPolynomial.X 8 - q * (MvPolynomial.X 2 + MvPolynomial.X 4)) +
        (MvPolynomial.X 12 - MvPolynomial.X 0) *
          (MvPolynomial.X 9 - q * (MvPolynomial.X 3 + MvPolynomial.X 5)) +
        -(MvPolynomial.X 13 - MvPolynomial.X 3) *
          (MvPolynomial.X 6 - q * (MvPolynomial.X 0 + MvPolynomial.X 4)) +
        (MvPolynomial.X 12 - MvPolynomial.X 2) *
          (MvPolynomial.X 7 - q * (MvPolynomial.X 1 + MvPolynomial.X 5)) +
        -1 * ((MvPolynomial.X 12 - MvPolynomial.X 0) * (MvPolynomial.X 9 - MvPolynomial.X 1) -
          (MvPolynomial.X 13 - MvPolynomial.X 1) * (MvPolynomial.X 8 - MvPolynomial.X 0)) +
        -1 * ((MvPolynomial.X 12 - MvPolynomial.X 2) * (MvPolynomial.X 7 - MvPolynomial.X 3) -
          (MvPolynomial.X 13 - MvPolynomial.X 3) * (MvPolynomial.X 6 - MvPolynomial.X 2)) +
        -(MvPolynomial.X 13 - MvPolynomial.X 5) *
          (MvPolynomial.X 10 - q * (MvPolynomial.X 0 + MvPolynomial.X 2)) +
        (MvPolynomial.X 12 - MvPolynomial.X 4) *
          (MvPolynomial.X 11 - q * (MvPolynomial.X 1 + MvPolynomial.X 3))) =
      (2 * q - 1) *
        ((MvPolynomial.X 12 * MvPolynomial.X 1 - MvPolynomial.X 13 * MvPolynomial.X 0) +
          (MvPolynomial.X 12 * MvPolynomial.X 3 - MvPolynomial.X 13 * MvPolynomial.X 2) +
          (MvPolynomial.X 12 * MvPolynomial.X 5 - MvPolynomial.X 13 * MvPolynomial.X 4)) := by
    ring
  rw [hsub, h2q, sub_self, zero_mul]

/-- Example 2 is formally true over any commutative ring with invertible `2`. -/
theorem example2_isFormallyTrue (k : Type*) [CommRing k] [Invertible (2 : k)] :
    IsFormallyTrue (example2Hyp k) (example2Thesis k) := by
  rw [isFormallyTrue_iff_exists_syzygy]
  exact ⟨example2DirectMultipliers k,
    (isSyzygy_cons_one_neg_iff _ _ _).mpr (example2_direct_syzygy k)⟩

/-- Geometric consequence of Example 2 (`main.tex:160-199`): for any points satisfying the
midpoint and median incidence equations `H₁ = … = H₈ = 0`, the intersection `G` lies on line
`CF`. -/
theorem example2_medians_concurrent (k : Type*) [CommRing k] [Invertible (2 : k)] :
    VanishesOnZeroLocus (example2Hyp k) (example2Thesis k) :=
  isFormallyTrue_imp_vanishesOnZeroLocus (example2_isFormallyTrue k)

private lemma totalDegree_linear_sub_le_one {σ k : Type*} [CommRing k] (i j : σ) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ k).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (polyDegree_le_coe_iff.mp (polyDegree_X_le i))
      (polyDegree_le_coe_iff.mp (polyDegree_X_le j)))

private lemma totalDegree_midpoint_hyp_le_one {σ k : Type*} [CommRing k] [Invertible (2 : k)]
    (a b c : σ) :
    (MvPolynomial.X a - MvPolynomial.C (⅟(2 : k)) *
      (MvPolynomial.X b + MvPolynomial.X c) : MvPolynomial σ k).totalDegree ≤ 1 := by
  have hX : ∀ i : σ, (MvPolynomial.X i : MvPolynomial σ k).totalDegree ≤ 1 := fun i ↦
    polyDegree_le_coe_iff.mp (polyDegree_X_le i)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hX a) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hX b) (hX c))

private lemma totalDegree_line_hyp_le_two {σ k : Type*} [CommRing k]
    (x1 y1 x2 y2 x3 y3 : σ) :
    ((MvPolynomial.X x1 - MvPolynomial.X x2) * (MvPolynomial.X y3 - MvPolynomial.X y2) -
      (MvPolynomial.X y1 - MvPolynomial.X y2) *
        (MvPolynomial.X x3 - MvPolynomial.X x2) : MvPolynomial σ k).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_linear_sub_le_one x1 x2) (totalDegree_linear_sub_le_one y3 y2))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_linear_sub_le_one y1 y2) (totalDegree_linear_sub_le_one x3 x2))

private lemma example2Hyp_totalDegree_le_two (k : Type*) [CommRing k] [Invertible (2 : k)]
    (i : Fin 8) : (example2Hyp k i).totalDegree ≤ 2 := by
  fin_cases i
  · exact (totalDegree_midpoint_hyp_le_one 8 2 4).trans (by decide)
  · exact (totalDegree_midpoint_hyp_le_one 9 3 5).trans (by decide)
  · exact (totalDegree_midpoint_hyp_le_one 6 0 4).trans (by decide)
  · exact (totalDegree_midpoint_hyp_le_one 7 1 5).trans (by decide)
  · exact totalDegree_line_hyp_le_two 12 13 0 1 8 9
  · exact totalDegree_line_hyp_le_two 12 13 2 3 6 7
  · exact (totalDegree_midpoint_hyp_le_one 10 0 2).trans (by decide)
  · exact (totalDegree_midpoint_hyp_le_one 11 1 3).trans (by decide)

private lemma example2_four_point_data (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    let p00 : Fin 14 → k := fun _ ↦ 0
    let p10 : Fin 14 → k := fun i ↦ if i = 12 then 1 else 0
    let p01 : Fin 14 → k := fun i ↦ if i = 11 then 1 else 0
    let p11 : Fin 14 → k := fun i ↦ if i = 12 ∨ i = 11 then 1 else 0
    (∀ j, p11 j + p00 j = p10 j + p01 j) ∧
    (∀ i, MvPolynomial.eval p11 (example2Hyp k i) - MvPolynomial.eval p10 (example2Hyp k i) -
      MvPolynomial.eval p01 (example2Hyp k i) + MvPolynomial.eval p00 (example2Hyp k i) = 0) ∧
    MvPolynomial.eval p11 (example2Thesis k) - MvPolynomial.eval p10 (example2Thesis k) -
      MvPolynomial.eval p01 (example2Thesis k) + MvPolynomial.eval p00 (example2Thesis k) ≠ 0 := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases j <;> simp
  · fin_cases i <;> simp [example2Hyp]
  · simp [example2Thesis]

/-- Exact direct complexity of Example 2 (`main.tex:215`): `directComplexity = 1` over any
nontrivial commutative ring with invertible `2`. -/
theorem example2_directComplexity_eq_one (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    directComplexity (example2Hyp k) (example2Thesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rcases example2_four_point_data k with ⟨_, hH4, hT4⟩
  have hTne : example2Thesis k ≠ 0 := by
    intro h0
    simp [h0] at hT4
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ ?_⟩
  · rw [hasDirectSyzygyOfDegree_iff]
    refine ⟨example2DirectMultipliers k, example2_direct_syzygy k, ?_⟩
    rw [syzygyDegree_le_coe_iff]
    intro i
    fin_cases i
    · simpa [example2DirectMultipliers] using
        totalDegree_linear_sub_le_one (k := k) (1 : Fin 14) 13
    · exact totalDegree_linear_sub_le_one (12 : Fin 14) 0
    · simpa [example2DirectMultipliers] using
        totalDegree_linear_sub_le_one (k := k) (3 : Fin 14) 13
    · exact totalDegree_linear_sub_le_one (12 : Fin 14) 2
    · simp [example2DirectMultipliers]
    · simp [example2DirectMultipliers]
    · simpa [example2DirectMultipliers] using
        totalDegree_linear_sub_le_one (k := k) (5 : Fin 14) 13
    · exact totalDegree_linear_sub_le_one (12 : Fin 14) 4
  · have hd0 : d = 0 := Nat.lt_one_iff.mp hd
    subst hd0
    exact not_hasDirectSyzygyOfDegree_zero_of_four_points _ _ _ _ hH4 hT4

/-- Concrete non-degenerate triangle witness for Example 2 (`A = (0, 0)`, `B = (6, 0)`,
`C = (0, 6)`, midpoints `D = (0, 3)`, `E = (3, 3)`, `F = (3, 0)`, centroid `G = (2, 2)`):
all 8 hypotheses and the thesis vanish simultaneously on a non-collinear triangle. -/
theorem example2_nondegenerate_witness (k : Type*) [CommRing k] [Invertible (2 : k)] :
    let x : Fin 14 → k := ![0, 0, 6, 0, 0, 6, 0, 3, 3, 3, 3, 0, 2, 2]
    ((x 2 - x 0) * (x 5 - x 1) - (x 3 - x 1) * (x 4 - x 0) = 36) ∧
    (∀ i, MvPolynomial.eval x (example2Hyp k i) = 0) ∧
    MvPolynomial.eval x (example2Thesis k) = 0 := by
  have h6 : ⅟(2 : k) * 6 = 3 := by
    have h2 : ⅟(2 : k) * 2 = 1 := invOf_mul_self (2 : k)
    calc
      ⅟(2 : k) * (6 : k) = (⅟(2 : k) * 2) * 3 := by ring
      _ = 3 := by rw [h2, one_mul]
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · simp; ring
  · (fin_cases i <;> simp [example2Hyp, h6]); ring
  · simp [example2Thesis]; ring

/-- Exact refutation complexity of Example 2 over any integral domain with invertible `2`:
`refutationComplexity = 2`. -/
theorem example2_refutationComplexity_eq_two (k : Type*) [CommRing k] [IsDomain k]
    [Invertible (2 : k)] :
    refutationComplexity (example2Hyp k) (example2Thesis k) =
      (((2 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rcases example2_four_point_data k with ⟨hpar, _, hT4⟩
  have hTdeg : 2 ≤ (example2Thesis k).totalDegree :=
    two_le_totalDegree_of_parallelogram _ _ _ _ hpar hT4
  rcases example2_nondegenerate_witness k with ⟨_, hxH, _⟩
  exact refutationComplexity_eq_two_of_direct_one
    (example2_directComplexity_eq_one k)
    (fun i ↦ (example2Hyp_totalDegree_le_two k i).trans hTdeg)
    ⟨_, hxH⟩

end GeneralMedians

section GeneralPlexDecomposition

/-- First `plex` Gröbner-basis element `G[1] = c₂ - d₂ - e₂ + f₂` in `example2Hyp k`
(`main.tex:211-213`), expressed as `-H₂ - H₄ + H₈`. -/
noncomputable def example2PlexG1 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 14) k :=
  -example2Hyp k 1 - example2Hyp k 3 + example2Hyp k 7

/-- Second `plex` Gröbner-basis element `G[2] = c₁ - d₁ - e₁ + f₁` in `example2Hyp k`
(`main.tex:211-213`), expressed as `-H₁ - H₃ + H₇`. -/
noncomputable def example2PlexG2 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 14) k :=
  -example2Hyp k 0 - example2Hyp k 2 + example2Hyp k 6

/-- Repaired seventh `plex` Gröbner-basis element `G[7] = (g₁ - f₁)(2f₂ - d₂ - e₂) -
(g₂ - f₂)(2f₁ - d₁ - e₁)` eliminating `a, b, c` (`main.tex:211-213`), explicitly expressed as a
degree-`1` combination of `example2Hyp k`. -/
noncomputable def example2PlexG7 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 14) k :=
  (MvPolynomial.X 1 - MvPolynomial.X 11) * example2Hyp k 0 +
    (MvPolynomial.X 10 - MvPolynomial.X 0) * example2Hyp k 1 +
    (MvPolynomial.X 3 - MvPolynomial.X 11) * example2Hyp k 2 +
    (MvPolynomial.X 10 - MvPolynomial.X 2) * example2Hyp k 3 -
    example2Hyp k 4 - example2Hyp k 5 +
    (MvPolynomial.X 5 + MvPolynomial.X 11 - 2 * MvPolynomial.X 13) * example2Hyp k 6 +
    (2 * MvPolynomial.X 12 - MvPolynomial.X 4 - MvPolynomial.X 10) * example2Hyp k 7

/-- Closed form `example2PlexG1 k = c₂ - d₂ - e₂ + f₂`. -/
theorem example2PlexG1_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2PlexG1 k = MvPolynomial.X 5 - MvPolynomial.X 7 - MvPolynomial.X 9 +
      MvPolynomial.X 11 := by
  unfold example2PlexG1 example2Hyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2q : (2 : MvPolynomial (Fin 14) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  set q : MvPolynomial (Fin 14) k := MvPolynomial.C (⅟(2 : k))
  have hsub :
      (-(MvPolynomial.X 9 - q * (MvPolynomial.X 3 + MvPolynomial.X 5)) -
        (MvPolynomial.X 7 - q * (MvPolynomial.X 1 + MvPolynomial.X 5)) +
        (MvPolynomial.X 11 - q * (MvPolynomial.X 1 + MvPolynomial.X 3))) -
      (MvPolynomial.X 5 - MvPolynomial.X 7 - MvPolynomial.X 9 + MvPolynomial.X 11) =
      (2 * q - 1) * MvPolynomial.X 5 := by ring
  rw [h2q, sub_self, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Closed form `example2PlexG2 k = c₁ - d₁ - e₁ + f₁`. -/
theorem example2PlexG2_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2PlexG2 k = MvPolynomial.X 4 - MvPolynomial.X 6 - MvPolynomial.X 8 +
      MvPolynomial.X 10 := by
  unfold example2PlexG2 example2Hyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  have h2q : (2 : MvPolynomial (Fin 14) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  rw [← sub_eq_zero]
  set q : MvPolynomial (Fin 14) k := MvPolynomial.C (⅟(2 : k))
  have hsub :
      (-(MvPolynomial.X 8 - q * (MvPolynomial.X 2 + MvPolynomial.X 4)) -
        (MvPolynomial.X 6 - q * (MvPolynomial.X 0 + MvPolynomial.X 4)) +
        (MvPolynomial.X 10 - q * (MvPolynomial.X 0 + MvPolynomial.X 2))) -
      (MvPolynomial.X 4 - MvPolynomial.X 6 - MvPolynomial.X 8 + MvPolynomial.X 10) =
      (2 * q - 1) * MvPolynomial.X 4 := by ring
  rw [hsub, h2q, sub_self, zero_mul]

/-- Repaired `plex` identity (`main.tex:211`):
`Thesis = (-g₁ + f₁) · G[1] + (-f₂ + g₂) · G[2] + G[7]`. -/
theorem example2_plex_identity (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2Thesis k =
      (-MvPolynomial.X 12 + MvPolynomial.X 10) * example2PlexG1 k +
        (-MvPolynomial.X 11 + MvPolynomial.X 13) * example2PlexG2 k +
        example2PlexG7 k := by
  have hdir := example2_direct_syzygy k
  rw [Fin.sum_univ_eight] at hdir
  rw [hdir]
  unfold example2DirectMultipliers example2PlexG1 example2PlexG2 example2PlexG7
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Closed form of the repaired general `plex` element `G[7]` (`main.tex:211-213`):
`G[7] = (g₁ - f₁)(2f₂ - d₂ - e₂) - (g₂ - f₂)(2f₁ - d₁ - e₁)`. -/
theorem example2PlexG7_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2PlexG7 k =
      (MvPolynomial.X 12 - MvPolynomial.X 10) *
          (2 * MvPolynomial.X 11 - MvPolynomial.X 7 - MvPolynomial.X 9) -
        (MvPolynomial.X 13 - MvPolynomial.X 11) *
          (2 * MvPolynomial.X 10 - MvPolynomial.X 6 - MvPolynomial.X 8) := by
  have h := example2_plex_identity k
  rw [example2PlexG1_eq, example2PlexG2_eq] at h
  unfold example2Thesis at h
  linear_combination -h

/-- Counterexample for the literal coefficient vector printed at `main.tex:213` (which repeats the
specialized `A = (0, 0), B = (0, 1)` vector `[0, 2g₂ - 2, -2g₁, -2g₂, 0, 2, 2g₁, -2]` from
`main.tex:226`): evaluating at `e₂ = 1` with all other coordinates `0` shows that the literal
`main.tex:213` right-hand side does not equal `example2Thesis k`. -/
theorem example2_line213_literal_counterexample (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    let H := example2Hyp k
    let c1 : Fin 8 → MvPolynomial (Fin 14) k :=
      ![0, 0, 0, -MvPolynomial.C (⅟(2 : k)), 0, -MvPolynomial.C (⅟(2 : k)), 0,
        MvPolynomial.C (⅟(2 : k))]
    let c2 : Fin 8 → MvPolynomial (Fin 14) k :=
      ![0, 0, -MvPolynomial.C (⅟(2 : k)), 0, -MvPolynomial.C (⅟(2 : k)), 0,
        MvPolynomial.C (⅟(2 : k)), 0]
    let c7 : Fin 8 → MvPolynomial (Fin 14) k :=
      ![0, 2 * MvPolynomial.X 13 - 2, -2 * MvPolynomial.X 12, -2 * MvPolynomial.X 13, 0, 2,
        2 * MvPolynomial.X 12, -2]
    let G1 := ∑ i : Fin 8, c1 i * H i
    let G2 := ∑ i : Fin 8, c2 i * H i
    let G7 := ∑ i : Fin 8, c7 i * H i
    example2Thesis k ≠
      (-MvPolynomial.X 12 + MvPolynomial.X 10) * G1 +
        (-MvPolynomial.X 11 + MvPolynomial.X 13) * G2 + G7 := by
  intro H c1 c2 c7 G1 G2 G7 heq
  -- Evaluate at `e₂ = 1`, all other coordinates `0`: `Thesis = 0`, `G1 = 0`, `G2 = 0`, `G7 = -2`.
  let x : Fin 14 → k := fun i ↦ if i = 9 then 1 else 0
  have hev := congrArg (MvPolynomial.eval x) heq
  have h2ne : (2 : k) ≠ 0 := (isUnit_of_invertible (2 : k)).ne_zero
  simp only [example2Thesis, G1, G2, G7, c1, c2, c7, H, example2Hyp, Fin.sum_univ_eight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_mul,
    map_neg, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C, x] at hev
  norm_num at hev
  exact h2ne hev

end GeneralPlexDecomposition

section SpecializedTdegMedians

/-- The specialized `A = (0, 0), B = (0, 1)` hypothesis tuple (`main.tex:217-229`) in the 10
remaining variables `(c₁, c₂, d₁, d₂, e₁, e₂, f₁, f₂, g₁, g₂) = (X 0, …, X 9)`, ordered as
`[H_{f₁}, H_{d₁}, H_{d₂}, H_{e₁}, H_{f₂}, H_{BD}, H_{e₂}, H_{AE}]` to match the paper's `tdeg`
Gröbner-basis coefficient vectors verbatim. -/
noncomputable def example2SpecHyp (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Fin 8 → MvPolynomial (Fin 10) k :=
  let h : MvPolynomial (Fin 10) k := MvPolynomial.C (⅟(2 : k))
  let c1 : MvPolynomial (Fin 10) k := MvPolynomial.X 0
  let c2 : MvPolynomial (Fin 10) k := MvPolynomial.X 1
  let d1 : MvPolynomial (Fin 10) k := MvPolynomial.X 2
  let d2 : MvPolynomial (Fin 10) k := MvPolynomial.X 3
  let e1 : MvPolynomial (Fin 10) k := MvPolynomial.X 4
  let e2 : MvPolynomial (Fin 10) k := MvPolynomial.X 5
  let f1 : MvPolynomial (Fin 10) k := MvPolynomial.X 6
  let f2 : MvPolynomial (Fin 10) k := MvPolynomial.X 7
  let g1 : MvPolynomial (Fin 10) k := MvPolynomial.X 8
  let g2 : MvPolynomial (Fin 10) k := MvPolynomial.X 9
  ![f1,
    d1 - h * c1,
    d2 - h * c2,
    e1 - h * c1,
    f2 - h,
    g1 * (d2 - 1) - (g2 - 1) * d1,
    e2 - h * (1 + c2),
    g1 * e2 - g2 * e1]

/-- The specialized thesis polynomial (`main.tex:198, 219`):
`(g₁ - c₁)(f₂ - c₂) - (g₂ - c₂)(f₁ - c₁)`. -/
noncomputable def example2SpecThesis (k : Type*) [CommRing k] : MvPolynomial (Fin 10) k :=
  (MvPolynomial.X 8 - MvPolynomial.X 0) * (MvPolynomial.X 7 - MvPolynomial.X 1) -
    (MvPolynomial.X 9 - MvPolynomial.X 1) * (MvPolynomial.X 6 - MvPolynomial.X 0)

/-- Coefficient vector for `G[1]` in `main.tex:225`: `[0, 0, 0, 0, 2, 0, 0, 0]`. -/
noncomputable def example2SpecG1Coeffs (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 10) k :=
  ![0, 0, 0, 0, 2, 0, 0, 0]

/-- Coefficient vector for `G[2]` in `main.tex:225`: `[1, 0, 0, 0, 0, 0, 0, 0]`. -/
noncomputable def example2SpecG2Coeffs (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 10) k :=
  ![1, 0, 0, 0, 0, 0, 0, 0]

/-- Coefficient vector for `G[6]` in `main.tex:225-226`: `[0, 0, 0, 0, 0, 0, -2, 0]`. -/
noncomputable def example2SpecG6Coeffs (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 10) k :=
  ![0, 0, 0, 0, 0, 0, -2, 0]

/-- Coefficient vector for `G[7]` in `main.tex:226-227`:
`[0, 2g₂ - 2, -2g₁, -2g₂, 0, 2, 2g₁, -2]`. -/
noncomputable def example2SpecG7Coeffs (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 10) k :=
  ![0, 2 * MvPolynomial.X 9 - 2, -2 * MvPolynomial.X 8, -2 * MvPolynomial.X 9, 0, 2,
    2 * MvPolynomial.X 8, -2]

/-- Coefficient vector for `G[8]` in `main.tex:227-229`:
`[0, 2(g₂ - 1)g₂, -2g₁g₂, -2(g₂ - 1)g₂, 0, 2g₂, 2g₁g₂, -2g₂ + 2]`. -/
noncomputable def example2SpecG8Coeffs (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 10) k :=
  ![0, 2 * (MvPolynomial.X 9 - 1) * MvPolynomial.X 9, -2 * MvPolynomial.X 8 * MvPolynomial.X 9,
    -2 * (MvPolynomial.X 9 - 1) * MvPolynomial.X 9, 0, 2 * MvPolynomial.X 9,
    2 * MvPolynomial.X 8 * MvPolynomial.X 9, -2 * MvPolynomial.X 9 + 2]

/-- Gröbner-basis element `G[1]` (`main.tex:225`). -/
noncomputable def example2SpecG1 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 10) k :=
  ∑ i : Fin 8, example2SpecG1Coeffs k i * example2SpecHyp k i

/-- Gröbner-basis element `G[2]` (`main.tex:225`). -/
noncomputable def example2SpecG2 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 10) k :=
  ∑ i : Fin 8, example2SpecG2Coeffs k i * example2SpecHyp k i

/-- Gröbner-basis element `G[6]` (`main.tex:225-226`). -/
noncomputable def example2SpecG6 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 10) k :=
  ∑ i : Fin 8, example2SpecG6Coeffs k i * example2SpecHyp k i

/-- Gröbner-basis element `G[7]` (`main.tex:226-227`). -/
noncomputable def example2SpecG7 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 10) k :=
  ∑ i : Fin 8, example2SpecG7Coeffs k i * example2SpecHyp k i

/-- Gröbner-basis element `G[8]` (`main.tex:227-229`). -/
noncomputable def example2SpecG8 (k : Type*) [CommRing k] [Invertible (2 : k)] :
    MvPolynomial (Fin 10) k :=
  ∑ i : Fin 8, example2SpecG8Coeffs k i * example2SpecHyp k i

/-- Simplified polynomial form `G[1] = 2 f₂ - 1`. -/
theorem example2SpecG1_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2SpecG1 k = 2 * MvPolynomial.X 7 - 1 := by
  unfold example2SpecG1 example2SpecG1Coeffs example2SpecHyp
  rw [Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add,
    add_zero]
  have h2q : (2 : MvPolynomial (Fin 10) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  rw [mul_sub, h2q]

/-- Simplified polynomial form `G[2] = f₁`. -/
theorem example2SpecG2_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2SpecG2 k = MvPolynomial.X 6 := by
  unfold example2SpecG2 example2SpecG2Coeffs example2SpecHyp
  rw [Fin.sum_univ_eight]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Simplified polynomial form `G[6] = 1 + c₂ - 2 e₂`. -/
theorem example2SpecG6_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2SpecG6 k = 1 + MvPolynomial.X 1 - 2 * MvPolynomial.X 5 := by
  unfold example2SpecG6 example2SpecG6Coeffs example2SpecHyp
  rw [Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add,
    add_zero]
  have h2q : (2 : MvPolynomial (Fin 10) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  set q : MvPolynomial (Fin 10) k := MvPolynomial.C (⅟(2 : k))
  have hsub : -2 * (MvPolynomial.X 5 - q * (1 + MvPolynomial.X 1)) -
      (1 + MvPolynomial.X 1 - 2 * MvPolynomial.X 5) =
      (2 * q - 1) * (1 + MvPolynomial.X 1) := by ring
  rw [h2q, sub_self, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Simplified polynomial form `G[7] = c₁ - 3 g₁` (the centroid `x`-coordinate equation). -/
theorem example2SpecG7_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2SpecG7 k = MvPolynomial.X 0 - 3 * MvPolynomial.X 8 := by
  unfold example2SpecG7 example2SpecG7Coeffs example2SpecHyp
  rw [Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add,
    add_zero]
  have h2q : (2 : MvPolynomial (Fin 10) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  rw [← sub_eq_zero]
  set q : MvPolynomial (Fin 10) k := MvPolynomial.C (⅟(2 : k))
  have hsub :
      ((2 * MvPolynomial.X 9 - 2) * (MvPolynomial.X 2 - q * MvPolynomial.X 0) +
        -2 * MvPolynomial.X 8 * (MvPolynomial.X 3 - q * MvPolynomial.X 1) +
        -2 * MvPolynomial.X 9 * (MvPolynomial.X 4 - q * MvPolynomial.X 0) +
        2 * (MvPolynomial.X 8 * (MvPolynomial.X 3 - 1) -
          (MvPolynomial.X 9 - 1) * MvPolynomial.X 2) +
        2 * MvPolynomial.X 8 * (MvPolynomial.X 5 - q * (1 + MvPolynomial.X 1)) +
        -2 * (MvPolynomial.X 8 * MvPolynomial.X 5 - MvPolynomial.X 9 * MvPolynomial.X 4)) -
      (MvPolynomial.X 0 - 3 * MvPolynomial.X 8) =
      (2 * q - 1) * (MvPolynomial.X 0 - MvPolynomial.X 8) := by ring
  rw [hsub, h2q, sub_self, zero_mul]

/-- Simplified polynomial form `G[8] = 2 e₂ g₁ - 3 g₁ g₂`. -/
theorem example2SpecG8_eq (k : Type*) [CommRing k] [Invertible (2 : k)] :
    example2SpecG8 k = 2 * MvPolynomial.X 5 * MvPolynomial.X 8 -
      3 * MvPolynomial.X 8 * MvPolynomial.X 9 := by
  unfold example2SpecG8 example2SpecG8Coeffs example2SpecHyp
  rw [Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add,
    add_zero]
  have h2q : (2 : MvPolynomial (Fin 10) k) * MvPolynomial.C (⅟(2 : k)) = 1 := two_mul_C_invOf_two
  rw [← sub_eq_zero]
  set q : MvPolynomial (Fin 10) k := MvPolynomial.C (⅟(2 : k))
  have hsub :
      (2 * (MvPolynomial.X 9 - 1) * MvPolynomial.X 9 * (MvPolynomial.X 2 - q * MvPolynomial.X 0) +
        -2 * MvPolynomial.X 8 * MvPolynomial.X 9 * (MvPolynomial.X 3 - q * MvPolynomial.X 1) +
        -2 * (MvPolynomial.X 9 - 1) * MvPolynomial.X 9 * (MvPolynomial.X 4 - q * MvPolynomial.X 0) +
        2 * MvPolynomial.X 9 *
          (MvPolynomial.X 8 * (MvPolynomial.X 3 - 1) - (MvPolynomial.X 9 - 1) * MvPolynomial.X 2) +
        2 * MvPolynomial.X 8 * MvPolynomial.X 9 * (MvPolynomial.X 5 - q * (1 + MvPolynomial.X 1)) +
        (-2 * MvPolynomial.X 9 + 2) *
          (MvPolynomial.X 8 * MvPolynomial.X 5 - MvPolynomial.X 9 * MvPolynomial.X 4)) -
      (2 * MvPolynomial.X 5 * MvPolynomial.X 8 - 3 * MvPolynomial.X 8 * MvPolynomial.X 9) =
      -(2 * q - 1) * MvPolynomial.X 8 * MvPolynomial.X 9 := by ring
  rw [hsub, h2q, sub_self, neg_zero, zero_mul, zero_mul]

/-- Exact verification of equation (10) (`main.tex:219-229`) for the specialized `A = (0, 0)`,
`B = (0, 1)` medians system:
`Thesis = (-c₁/2 + g₁/2) G[1] + (-g₂ + c₂) G[2] + (-g₁) G[6] + (g₂ - 1/2) G[7] - G[8]`. -/
theorem example2Spec_tdeg_identity (k : Type*) [CommRing k] [Invertible (2 : k)] :
    let h : MvPolynomial (Fin 10) k := MvPolynomial.C (⅟(2 : k))
    example2SpecThesis k =
      (-h * MvPolynomial.X 0 + h * MvPolynomial.X 8) * example2SpecG1 k +
        (-MvPolynomial.X 9 + MvPolynomial.X 1) * example2SpecG2 k +
        (-MvPolynomial.X 8) * example2SpecG6 k +
        (MvPolynomial.X 9 - h) * example2SpecG7 k -
        example2SpecG8 k := by
  intro h
  rw [example2SpecG1_eq, example2SpecG2_eq, example2SpecG6_eq, example2SpecG7_eq,
    example2SpecG8_eq]
  unfold example2SpecThesis
  have h2q : (2 : MvPolynomial (Fin 10) k) * h = 1 := two_mul_C_invOf_two
  rw [← sub_eq_zero]
  have hsub :
      ((MvPolynomial.X 8 - MvPolynomial.X 0) * (MvPolynomial.X 7 - MvPolynomial.X 1) -
        (MvPolynomial.X 9 - MvPolynomial.X 1) * (MvPolynomial.X 6 - MvPolynomial.X 0)) -
      ((-h * MvPolynomial.X 0 + h * MvPolynomial.X 8) * (2 * MvPolynomial.X 7 - 1) +
        (-MvPolynomial.X 9 + MvPolynomial.X 1) * MvPolynomial.X 6 +
        (-MvPolynomial.X 8) * (1 + MvPolynomial.X 1 - 2 * MvPolynomial.X 5) +
        (MvPolynomial.X 9 - h) * (MvPolynomial.X 0 - 3 * MvPolynomial.X 8) -
        (2 * MvPolynomial.X 5 * MvPolynomial.X 8 - 3 * MvPolynomial.X 8 * MvPolynomial.X 9)) =
      -(2 * h - 1) * (MvPolynomial.X 7 * (MvPolynomial.X 8 - MvPolynomial.X 0) +
        MvPolynomial.X 8) := by ring
  rw [hsub, h2q, sub_self, neg_zero, zero_mul]

/-- Both the `(g₂ - 1/2) G[7]` and `-G[8]` summands in `main.tex:219-229` have degree-`2`
hypothesis multipliers (clarifying `main.tex:230`, which attributes degree `2` only to `G[7]`). -/
theorem example2Spec_tdeg_G7_and_G8_degree_two (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    syzygyDegree (fun i ↦ (MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) *
      example2SpecG7Coeffs k i) = ((2 : ℕ) : WithBot ℕ) ∧
    syzygyDegree (fun i ↦ -example2SpecG8Coeffs k i) = ((2 : ℕ) : WithBot ℕ) := by
  have h2ne : (2 : k) ≠ 0 := (isUnit_of_invertible (2 : k)).ne_zero
  have hX : ∀ j : Fin 10, (MvPolynomial.X j : MvPolynomial (Fin 10) k).totalDegree ≤ 1 := fun j ↦
    polyDegree_le_coe_iff.mp (polyDegree_X_le j)
  have h2C : (2 : MvPolynomial (Fin 10) k) = MvPolynomial.C 2 :=
    (map_ofNat (MvPolynomial.C : k →+* MvPolynomial (Fin 10) k) 2).symm
  have h2deg : (2 : MvPolynomial (Fin 10) k).totalDegree = 0 := by
    rw [h2C, MvPolynomial.totalDegree_C]
  have h2mul : ∀ p : MvPolynomial (Fin 10) k, (2 * p).totalDegree ≤ p.totalDegree := fun p ↦ by
    exact (MvPolynomial.totalDegree_mul 2 p).trans (by rw [h2deg, zero_add])
  have hneg2mul : ∀ p : MvPolynomial (Fin 10) k, (-2 * p).totalDegree ≤ p.totalDegree := fun p ↦ by
    have hdeg : (-2 : MvPolynomial (Fin 10) k).totalDegree = 0 := by
      rw [MvPolynomial.totalDegree_neg, h2deg]
    exact (MvPolynomial.totalDegree_mul (-2) p).trans (by rw [hdeg, zero_add])
  have hlin :
      (MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k)) : MvPolynomial (Fin 10) k).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hX 9) (by rw [MvPolynomial.totalDegree_C]; omega))
  have hle_G7 : syzygyDegree (fun i ↦ (MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) *
      example2SpecG7Coeffs k i) ≤ ((2 : ℕ) : WithBot ℕ) := by
    rw [syzygyDegree_le_coe_iff]
    intro i
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi : (example2SpecG7Coeffs k i).totalDegree ≤ 1 := by
      fin_cases i
      · simp [example2SpecG7Coeffs]
      · simp only [Fin.mk_one, example2SpecG7Coeffs, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le ((h2mul _).trans (hX 9)) (by rw [h2deg]; omega))
      · simp only [example2SpecG7Coeffs]
        exact (hneg2mul _).trans (hX 8)
      · simp only [example2SpecG7Coeffs]
        exact (hneg2mul _).trans (hX 9)
      · simp [example2SpecG7Coeffs]
      · simp only [example2SpecG7Coeffs]
        change (2 : MvPolynomial (Fin 10) k).totalDegree ≤ 1
        omega
      · simp only [example2SpecG7Coeffs]
        exact (h2mul _).trans (hX 8)
      · simp only [example2SpecG7Coeffs]
        change (-2 : MvPolynomial (Fin 10) k).totalDegree ≤ 1
        rw [MvPolynomial.totalDegree_neg, h2deg]
        omega
    omega
  have hle_G8 : syzygyDegree (fun i ↦ -example2SpecG8Coeffs k i) ≤ ((2 : ℕ) : WithBot ℕ) := by
    rw [syzygyDegree_le_coe_iff]
    intro i
    rw [MvPolynomial.totalDegree_neg]
    fin_cases i
    · simp [example2SpecG8Coeffs]
    · simp only [Fin.mk_one, example2SpecG8Coeffs, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hX 9))
      exact (h2mul _).trans
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 9) (by simp)))
    · simp only [example2SpecG8Coeffs]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((hneg2mul _).trans (hX 8)) (hX 9))
    · simp only [example2SpecG8Coeffs]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hX 9))
      exact (hneg2mul _).trans
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 9) (by simp)))
    · simp [example2SpecG8Coeffs]
    · simp only [example2SpecG8Coeffs]
      exact ((h2mul _).trans (hX 9)).trans (by decide)
    · simp only [example2SpecG8Coeffs]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((h2mul _).trans (hX 8)) (hX 9))
    · simp only [example2SpecG8Coeffs]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (((hneg2mul _).trans (hX 9)).trans (by decide)) (by rw [h2deg]; omega))
  -- Show lower bound `2` via entry `i = 2` (`-2 g₁ (g₂ - 1/2)` and `2 g₁ g₂`) on `(g₁, g₂)`.
  let p00 : Fin 10 → k := fun _ ↦ 0
  let p10 : Fin 10 → k := fun j ↦ if j = 8 then 1 else 0
  let p01 : Fin 10 → k := fun j ↦ if j = 9 then 1 else 0
  let p11 : Fin 10 → k := fun j ↦ if j = 8 ∨ j = 9 then 1 else 0
  have hpar : ∀ j, p11 j + p00 j = p10 j + p01 j := fun j ↦ by
    fin_cases j <;> simp [p00, p10, p01, p11]
  have hge_G7 : ((2 : ℕ) : WithBot ℕ) ≤
      polyDegree ((MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) * example2SpecG7Coeffs k 2) := by
    have hdiff :
        MvPolynomial.eval p11 ((MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) *
            example2SpecG7Coeffs k 2) -
          MvPolynomial.eval p10 ((MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) *
            example2SpecG7Coeffs k 2) -
          MvPolynomial.eval p01 ((MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) *
            example2SpecG7Coeffs k 2) +
          MvPolynomial.eval p00 ((MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) *
            example2SpecG7Coeffs k 2) ≠ 0 := by
      simp only [example2SpecG7Coeffs, Matrix.cons_val, map_mul, map_sub, map_neg, map_ofNat,
        MvPolynomial.eval_X, MvPolynomial.eval_C, p00, p10, p01, p11]
      norm_num
      exact h2ne
    have htd := two_le_totalDegree_of_parallelogram p00 p10 p01 p11 hpar hdiff
    have hne : (MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) * example2SpecG7Coeffs k 2 ≠ 0 := by
      intro h0; simp [h0] at hdiff
    rw [polyDegree_of_ne_zero hne]
    exact WithBot.coe_le_coe.mpr htd
  have hge_G8 : ((2 : ℕ) : WithBot ℕ) ≤ polyDegree (-example2SpecG8Coeffs k 2) := by
    have hdiff :
        MvPolynomial.eval p11 (-example2SpecG8Coeffs k 2) -
          MvPolynomial.eval p10 (-example2SpecG8Coeffs k 2) -
          MvPolynomial.eval p01 (-example2SpecG8Coeffs k 2) +
          MvPolynomial.eval p00 (-example2SpecG8Coeffs k 2) ≠ 0 := by
      simp only [example2SpecG8Coeffs, Matrix.cons_val, map_neg, map_mul, map_ofNat,
        MvPolynomial.eval_X, p00, p10, p01, p11]
      norm_num
      exact h2ne
    have htd := two_le_totalDegree_of_parallelogram p00 p10 p01 p11 hpar hdiff
    have hne : -example2SpecG8Coeffs k 2 ≠ 0 := by
      intro h0; simp [h0] at hdiff
    rw [polyDegree_of_ne_zero hne]
    exact WithBot.coe_le_coe.mpr htd
  exact ⟨le_antisymm hle_G7
      (hge_G7.trans (polyDegree_apply_le_syzygyDegree
        (fun i ↦ (MvPolynomial.X 9 - MvPolynomial.C (⅟(2 : k))) * example2SpecG7Coeffs k i) 2)),
    le_antisymm hle_G8
      (hge_G8.trans (polyDegree_apply_le_syzygyDegree (fun i ↦ -example2SpecG8Coeffs k i) 2))⟩

/-- Even though the `tdeg` Gröbner-basis representation in `main.tex:219-229` passes through
degree-`2` intermediate summands, their degree-`2` terms cancel so the specialized medians system
still has exact minimum direct complexity `1`. -/
theorem example2Spec_directComplexity_eq_one (k : Type*) [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] :
    directComplexity (example2SpecHyp k) (example2SpecThesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  let p00 : Fin 10 → k := fun _ ↦ 0
  let p10 : Fin 10 → k := fun j ↦ if j = 8 then 1 else 0
  let p01 : Fin 10 → k := fun j ↦ if j = 7 then 1 else 0
  let p11 : Fin 10 → k := fun j ↦ if j = 8 ∨ j = 7 then 1 else 0
  have hH4 : ∀ i, MvPolynomial.eval p11 (example2SpecHyp k i) -
      MvPolynomial.eval p10 (example2SpecHyp k i) -
      MvPolynomial.eval p01 (example2SpecHyp k i) +
      MvPolynomial.eval p00 (example2SpecHyp k i) = 0 := by
    intro i
    fin_cases i <;> simp [example2SpecHyp, p00, p10, p01, p11]
  have hT4 : MvPolynomial.eval p11 (example2SpecThesis k) -
      MvPolynomial.eval p10 (example2SpecThesis k) -
      MvPolynomial.eval p01 (example2SpecThesis k) +
      MvPolynomial.eval p00 (example2SpecThesis k) ≠ 0 := by
    simp [example2SpecThesis, p00, p10, p01, p11]
  have hTne : example2SpecThesis k ≠ 0 := by
    intro h0; simp [h0] at hT4
  -- Direct degree-1 multipliers: `[-(g₂ - c₂), -(g₂ - 1), g₁, -g₂, g₁ - c₁, -1, g₁, -1]`.
  let mult : Fin 8 → MvPolynomial (Fin 10) k :=
    ![-(MvPolynomial.X 9 - MvPolynomial.X 1),
      -(MvPolynomial.X 9 - 1),
      MvPolynomial.X 8,
      -MvPolynomial.X 9,
      MvPolynomial.X 8 - MvPolynomial.X 0,
      -1,
      MvPolynomial.X 8,
      -1]
  have hcomb : example2SpecThesis k = ∑ i : Fin 8, mult i * example2SpecHyp k i := by
    rw [Fin.sum_univ_eight]
    unfold example2SpecThesis example2SpecHyp
    simp only [mult, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2q : (2 : MvPolynomial (Fin 10) k) * MvPolynomial.C (⅟(2 : k)) = 1 :=
      two_mul_C_invOf_two
    set q : MvPolynomial (Fin 10) k := MvPolynomial.C (⅟(2 : k))
    have hsub :
        ((MvPolynomial.X 8 - MvPolynomial.X 0) * (MvPolynomial.X 7 - MvPolynomial.X 1) -
          (MvPolynomial.X 9 - MvPolynomial.X 1) * (MvPolynomial.X 6 - MvPolynomial.X 0)) -
        (-(MvPolynomial.X 9 - MvPolynomial.X 1) * MvPolynomial.X 6 +
          -(MvPolynomial.X 9 - 1) * (MvPolynomial.X 2 - q * MvPolynomial.X 0) +
          MvPolynomial.X 8 * (MvPolynomial.X 3 - q * MvPolynomial.X 1) +
          -MvPolynomial.X 9 * (MvPolynomial.X 4 - q * MvPolynomial.X 0) +
          (MvPolynomial.X 8 - MvPolynomial.X 0) * (MvPolynomial.X 7 - q) +
          -1 * (MvPolynomial.X 8 * (MvPolynomial.X 3 - 1) -
            (MvPolynomial.X 9 - 1) * MvPolynomial.X 2) +
          MvPolynomial.X 8 * (MvPolynomial.X 5 - q * (1 + MvPolynomial.X 1)) +
          -1 * (MvPolynomial.X 8 * MvPolynomial.X 5 - MvPolynomial.X 9 * MvPolynomial.X 4)) =
        (2 * q - 1) * (MvPolynomial.X 8 * MvPolynomial.X 1 -
          MvPolynomial.X 9 * MvPolynomial.X 0 + MvPolynomial.X 8) := by ring
    rw [h2q, sub_self, zero_mul] at hsub
    exact sub_eq_zero.mp hsub
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ ?_⟩
  · rw [hasDirectSyzygyOfDegree_iff]
    refine ⟨mult, hcomb, ?_⟩
    rw [syzygyDegree_le_coe_iff]
    intro i
    have hX : ∀ j : Fin 10, (MvPolynomial.X j : MvPolynomial (Fin 10) k).totalDegree ≤ 1 := fun j ↦
      polyDegree_le_coe_iff.mp (polyDegree_X_le j)
    fin_cases i
    · simpa [mult] using totalDegree_linear_sub_le_one (k := k) (1 : Fin 10) 9
    · simp only [Fin.mk_one, mult, Matrix.cons_val_one, Matrix.cons_val_zero,
        MvPolynomial.totalDegree_neg]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 9) (by simp))
    · exact hX 8
    · simp [mult, MvPolynomial.totalDegree_neg]
    · exact totalDegree_linear_sub_le_one (8 : Fin 10) 0
    · simp [mult]
    · exact hX 8
    · simp [mult]
  · have hd0 : d = 0 := Nat.lt_one_iff.mp hd
    subst hd0
    exact not_hasDirectSyzygyOfDegree_zero_of_four_points p00 p10 p01 p11 hH4 hT4

/-- The specialized `A = (0, 0), B = (0, 1)` medians system has exact refutation complexity `2`
over any integral domain with invertible `2`. -/
theorem example2Spec_refutationComplexity_eq_two (k : Type*) [CommRing k] [IsDomain k]
    [Invertible (2 : k)] :
    refutationComplexity (example2SpecHyp k) (example2SpecThesis k) =
      (((2 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  let p00 : Fin 10 → k := fun _ ↦ 0
  let p10 : Fin 10 → k := fun j ↦ if j = 8 then 1 else 0
  let p01 : Fin 10 → k := fun j ↦ if j = 7 then 1 else 0
  let p11 : Fin 10 → k := fun j ↦ if j = 8 ∨ j = 7 then 1 else 0
  have hpar : ∀ j, p11 j + p00 j = p10 j + p01 j := fun j ↦ by
    fin_cases j <;> simp [p00, p10, p01, p11]
  have hT4 : MvPolynomial.eval p11 (example2SpecThesis k) -
      MvPolynomial.eval p10 (example2SpecThesis k) -
      MvPolynomial.eval p01 (example2SpecThesis k) +
      MvPolynomial.eval p00 (example2SpecThesis k) ≠ 0 := by
    simp [example2SpecThesis, p00, p10, p01, p11]
  have hTdeg : 2 ≤ (example2SpecThesis k).totalDegree :=
    two_le_totalDegree_of_parallelogram p00 p10 p01 p11 hpar hT4
  have hX : ∀ j : Fin 10, (MvPolynomial.X j : MvPolynomial (Fin 10) k).totalDegree ≤ 1 := fun j ↦
    polyDegree_le_coe_iff.mp (polyDegree_X_le j)
  have hdegH : ∀ i, (example2SpecHyp k i).totalDegree ≤ (example2SpecThesis k).totalDegree := by
    intro i
    refine le_trans ?_ hTdeg
    fin_cases i
    · exact (hX 6).trans (by decide)
    · refine ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 2) ?_)).trans (by decide)
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 0)
    · refine ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 3) ?_)).trans (by decide)
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 1)
    · refine ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 4) ?_)).trans (by decide)
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 0)
    · exact ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 7) (by simp))).trans (by decide)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (hX 8)
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 3) (by simp))))
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 9) (by simp))) (hX 2))
    · refine ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hX 5) ?_)).trans (by decide)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hX 1))
    · exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX 8) (hX 5)))
          ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX 9) (hX 4))))
  -- Witness `C = (6, 5)`: `D = (3, 5/2)`, `E = (3, 3)`, `F = (0, 1/2)`, `G = (2, 2)`.
  have h2 : ⅟(2 : k) * 2 = 1 := invOf_mul_self (2 : k)
  have h6 : ⅟(2 : k) * 6 = 3 := by
    calc ⅟(2 : k) * (6 : k) = (⅟(2 : k) * 2) * 3 := by ring
      _ = 3 := by rw [h2, one_mul]
  refine refutationComplexity_eq_two_of_direct_one
    (example2Spec_directComplexity_eq_one k) hdegH
    ⟨![6, 5, 3, ⅟(2 : k) * 5, 3, 3, 0, ⅟(2 : k), 2, 2], fun i ↦ ?_⟩
  fin_cases i
  · simp [example2SpecHyp]
  · simp [example2SpecHyp, h6]
  · simp [example2SpecHyp]
  · simp [example2SpecHyp, h6]
  · simp [example2SpecHyp]
  · simp [example2SpecHyp]
    linear_combination 5 * mul_invOf_self (2 : k)
  · simp [example2SpecHyp]
    linear_combination -3 * invOf_mul_self (2 : k)
  · simp [example2SpecHyp]

end SpecializedTdegMedians

end Papers.arxiv_2401_11900
