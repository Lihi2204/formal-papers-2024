module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sally Andria, Jacqueline Rojas, and
Wállace Mangueira, "Maximal number of Skew lines on Fermat Surfaces", arXiv:2403.15666 (v1),
https://arxiv.org/abs/2403.15666v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2403.15666/README.md.
-/
public import Papers.arxiv_2403_15666.DegreesThreeAndFive
public import Papers.arxiv_2403_15666.GeneralDegrees

/-!
# Maximal Number of Skew Lines on Complex Fermat Surfaces

Synthesis of the exact maximal cardinality `fermatMaxSkew d` of pairwise disjoint (skew) projective
lines on the complex projective Fermat surface `F_d ⊆ ℙ³(ℂ)` cut out by
`x^d - y^d - z^d + w^d = 0` for every degree `3 ≤ d`, following Section 4 of Sally Andria,
Jacqueline Rojas, and Wállace Mangueira, *Maximal number of Skew lines on Fermat Surfaces*
(`arXiv:2403.15666v1`):

* `fermatMaxSkew 3 = 6`,
* `fermatMaxSkew 5 = 13`, and
* `fermatMaxSkew d = 3 * d` for every `3 ≤ d` with `d ≠ 3` and `d ≠ 5`.

## Main declarations

- **Main classification of `s(F_d)`**: `fermatMaxSkew_eq_three_mul`, `fermatMaxSkew_eq`,
  `exists_isSkewFamilyIn_fermatLines_ncard_eq_fermatMaxSkew`,
  `fermatMaxSkew_classification_summary`.

## Source correspondence

- Section 4, `\label{Teo}`: `fermatMaxSkew_eq_three_mul`, `fermatMaxSkew_eq`,
  `exists_isSkewFamilyIn_fermatLines_ncard_eq_fermatMaxSkew`,
  `fermatMaxSkew_classification_summary` (together with `fermatMaxSkew_three` and
  `fermatMaxSkew_five` from `DegreesThreeAndFive`).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

section MainTheorem

/-- For every degree `3 ≤ d` distinct from `3` and `5`, the maximal number of pairwise disjoint
projective lines on the complex Fermat surface `fermatSurface d` is `3 * d`. -/
theorem fermatMaxSkew_eq_three_mul {d : ℕ} (hd : 3 ≤ d) (hd3 : d ≠ 3) (hd5 : d ≠ 5) :
    fermatMaxSkew d = 3 * d :=
  fermatMaxSkew_eq_three_mul_of_four_le (by omega) hd5

/-- Closed-form piecewise formula for the maximal number `fermatMaxSkew d` of pairwise disjoint
projective lines on the complex Fermat surface `fermatSurface d` for every `3 ≤ d`:
`fermatMaxSkew 3 = 6`, `fermatMaxSkew 5 = 13`, and `fermatMaxSkew d = 3 * d` otherwise. -/
theorem fermatMaxSkew_eq {d : ℕ} (hd : 3 ≤ d) :
    fermatMaxSkew d = if d = 3 then 6 else if d = 5 then 13 else 3 * d := by
  split_ifs with h3 h5
  · subst h3; exact fermatMaxSkew_three
  · subst h5; exact fermatMaxSkew_five
  · exact fermatMaxSkew_eq_three_mul hd h3 h5

/-- For every degree `3 ≤ d`, there exists a skew subfamily `C` of `fermatLines d` realizing the
maximal skew-line cardinality `fermatMaxSkew d`, and every skew subfamily of `fermatLines d` has at
most `fermatMaxSkew d` lines. -/
theorem exists_isSkewFamilyIn_fermatLines_ncard_eq_fermatMaxSkew {d : ℕ} (hd : 3 ≤ d) :
    (∃ C, IsSkewFamilyIn (fermatLines d) C ∧ C.ncard = fermatMaxSkew d) ∧
      ∀ C, IsSkewFamilyIn (fermatLines d) C → C.ncard ≤ fermatMaxSkew d := by
  rw [fermatMaxSkew_def, ← maxSkewCard_eq_iff_of_finite (finite_fermatLines hd)]

/-- Complete summary of the maximal number of pairwise disjoint projective lines on the complex
Fermat surface `fermatSurface d`: `fermatMaxSkew 3 = 6`, `fermatMaxSkew 5 = 13`, and
`fermatMaxSkew d = 3 * d` for every `3 ≤ d` with `d ≠ 3` and `d ≠ 5`. -/
theorem fermatMaxSkew_classification_summary :
    fermatMaxSkew 3 = 6 ∧
      fermatMaxSkew 5 = 13 ∧
      ∀ d : ℕ, 3 ≤ d → d ≠ 3 → d ≠ 5 → fermatMaxSkew d = 3 * d :=
  ⟨fermatMaxSkew_three, fermatMaxSkew_five,
    fun _ hd hd3 hd5 ↦ fermatMaxSkew_eq_three_mul hd hd3 hd5⟩

end MainTheorem

end Papers.arxiv_2403_15666
