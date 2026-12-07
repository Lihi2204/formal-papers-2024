module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.PolySLPConstruct
public import Papers.arxiv_2403_00115.SLPConstruct
public import Papers.arxiv_2403_00115.UniformTC0

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2403_00115.LegendreThreeSquares

/-!
# Unconditional Non-Vacuity Witnesses (`arXiv:2403.00115v1`)

Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the main theorem
hypotheses and SLP complexity languages of *PosSLP and Sum of Squares* (`arXiv:2403.00115v1`):

- `nonvacuity_minValPosPoly`: non-constant positive polynomial witness for Theorem 4.2 and
  Lemma 4.1 (`minVal_posPoly_on_Icc` and `minVal_posPoly_on_univ`).
- `nonvacuity_sqPolyRanBound`: non-square `PolySLP` witness for Corollary 4.1 (`sqPolyRanBound`).
- `nonvacuity_dlogtimeUniformTC0`: non-trivial `DlogtimeUniformTC0Family` witness for Lemma B.1.
- `nonvacuity_slpLanguages`: concrete separating instances for `PosSLP`, `TwoSoSSLP`,
  `ThreeSoSSLP`, `SqSLP`, `PosPolySLP`, and `SqPolySLP`.
-/

public section

namespace Papers.arxiv_2403_00115

open scoped Polynomial

/-- Joint-hypothesis non-vacuity witness for `minVal_posPoly_on_Icc` (Theorem 4.2) and
`minVal_posPoly_on_univ` (Lemma 4.1): the non-constant polynomial `f(X) = X^2 + 1` of degree
`2 ≥ 1` and bit-size bound `τ = 2` is strictly positive on `ℝ` and attains `1` at `0`. -/
theorem nonvacuity_minValPosPoly :
    ∃ (f : ℤ[X]) (d τ : ℕ), 1 ≤ d ∧ f.natDegree = d ∧
      (∀ i, |(f.coeff i : ℤ)| < (2 : ℤ) ^ τ) ∧
      (∀ x : ℝ, 0 < Polynomial.aeval x f) ∧
      Polynomial.aeval (0 : ℝ) f = 1 := by
  refine ⟨Polynomial.X ^ 2 + 1, 2, 2, by decide, ?_, ?_, ?_, by simp⟩
  · have h : (Polynomial.X ^ 2 + (1 : ℤ[X])).natDegree = (Polynomial.X ^ 2 : ℤ[X]).natDegree := by
      apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
      simp
    simp [h]
  · intro i
    rcases i with _ | _ | _ | k
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · intro x
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    positivity

/-- Joint-hypothesis non-vacuity witness for `sqPolyRanBound` (Corollary 4.1): the non-square
polynomial SLP `P` computing `X + 1` satisfies `1 ≤ P.size` and `¬ ∃ g : ℤ[X], P.eval = g ^ 2`. -/
theorem nonvacuity_sqPolyRanBound :
    ∃ P : PolySLP, 1 ≤ P.size ∧ P.eval = Polynomial.X + 1 ∧
      ¬ ∃ g : ℤ[X], P.eval = g ^ 2 := by
  refine ⟨PolySLP.add PolySLP.varX PolySLP.one, ?_, by simp, ?_⟩
  · simp [PolySLP.size_add]
  · rintro ⟨g, hg⟩
    have h1 : (PolySLP.add PolySLP.varX PolySLP.one).eval.natDegree = 1 := by
      simp only [PolySLP.eval_add, PolySLP.eval_varX, PolySLP.eval_one]
      have hlt : (1 : ℤ[X]).natDegree < (Polynomial.X : ℤ[X]).natDegree := by simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X]
    have h2 : (g ^ 2).natDegree = 2 * g.natDegree := Polynomial.natDegree_pow' (by
      intro h0
      have hsq : g.leadingCoeff ^ 2 = 0 := by simpa using h0
      have hlc : g.leadingCoeff = 0 := sq_eq_zero_iff.mp hsq
      have hg0 : g = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
      rw [hg0] at hg
      simp only [PolySLP.eval_add, PolySLP.eval_varX, PolySLP.eval_one,
        zero_pow (by decide : 2 ≠ 0)] at hg
      have := congrArg (fun p : ℤ[X] => p.eval 0) hg
      norm_num at this)
    rw [hg, h2] at h1
    omega

/-- Joint-hypothesis non-vacuity witness for `DlogtimeUniformTC0Family` (Lemma B.1):
`lsbZeroTC0Family` accepts the all-zero bitstring on length `4` and rejects a non-zero
bitstring. -/
theorem nonvacuity_dlogtimeUniformTC0 :
    ∃ F : DlogtimeUniformTC0Family,
      F.eval 4 (fun _ => false) = true ∧
      F.eval 4 (fun i => decide (i = 2)) = false := by
  refine ⟨lsbZeroTC0Family, ?_, ?_⟩
  · exact (lsbZeroTC0Family_eval_iff 4 _).mpr fun _ _ => rfl
  · rw [Bool.eq_false_iff]
    intro h
    have h2 := (lsbZeroTC0Family_eval_iff 4 _).mp h 2 (by decide)
    simp at h2

/-- Non-vacuity witness across the integer and polynomial SLP complexity languages: concrete
non-degenerate instances separating `PosSLP`, `TwoSoSSLP`, `ThreeSoSSLP`, `SqSLP`,
`PosPolySLP`, and `SqPolySLP`. -/
theorem nonvacuity_slpLanguages :
    (IntSLP.ofNatBinary 2 ∈ PosSLP ∧ IntSLP.ofNatBinary 2 ∈ TwoSoSSLP ∧
      IntSLP.ofNatBinary 2 ∉ SqSLP) ∧
    (IntSLP.ofNatBinary 7 ∈ PosSLP ∧ IntSLP.ofNatBinary 7 ∉ ThreeSoSSLP) ∧
    (PolySLP.add PolySLP.varX.sq PolySLP.one ∈ PosPolySLP ∧
      PolySLP.add PolySLP.varX.sq PolySLP.one ∉ SqPolySLP) ∧
    (PolySLP.add PolySLP.varX PolySLP.one).sq ∈ SqPolySLP := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_PosSLP]; simp [IntSLP.eval_ofNatBinary]
  · exact ⟨1, 1, by simp [IntSLP.eval_ofNatBinary]⟩
  · rintro ⟨a, ha⟩
    simp only [IntSLP.eval_ofNatBinary] at ha
    have hle : a.natAbs ^ 2 = 2 := by
      have := congrArg Int.natAbs ha
      simpa [Int.natAbs_pow] using this.symm
    have hlt : a.natAbs < 2 := by nlinarith
    interval_cases a.natAbs <;> omega
  · rw [mem_PosSLP]; simp [IntSLP.eval_ofNatBinary]
  · intro h
    have h7 : IsThreeSoS (7 : ℤ) := by
      simpa [mem_ThreeSoSSLP, IntSLP.eval_ofNatBinary] using h
    have hnot : ¬ IsThreeSoS ((4 ^ 0 * (8 * 0 + 7) : ℕ) : ℤ) :=
      not_isThreeSoS_four_pow_mul_eight_add_seven 0 0
    simpa using hnot h7
  · intro x
    simp only [PolySLP.eval_add, PolySLP.eval_sq, PolySLP.eval_varX, PolySLP.eval_one,
      map_add, map_pow, Polynomial.aeval_X, map_one]
    positivity
  · rintro ⟨g, hg⟩
    simp only [PolySLP.eval_add, PolySLP.eval_sq, PolySLP.eval_varX, PolySLP.eval_one] at hg
    have h0 := congrArg (fun p : ℤ[X] => p.eval 0) hg
    have h1 := congrArg (fun p : ℤ[X] => p.eval 1) hg
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h0 h1
    have hsq : (g.eval 1).natAbs ^ 2 = 2 := by
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_pow] using this.symm
    have hlt : (g.eval 1).natAbs < 2 := by nlinarith
    interval_cases (g.eval 1).natAbs <;> omega
  · exact ⟨Polynomial.X + 1, by simp⟩

end Papers.arxiv_2403_00115
