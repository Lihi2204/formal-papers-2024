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
public import Papers.arxiv_2403_00115.Div2SLP
public import Papers.arxiv_2403_00115.Div2SLPCH
public import Papers.arxiv_2403_00115.GRHNonResidue
public import Papers.arxiv_2403_00115.LegendreThreeSquares
public import Papers.arxiv_2403_00115.MDegSLP
public import Papers.arxiv_2403_00115.PolySLPConstruct
public import Papers.arxiv_2403_00115.PosPolySLP
public import Papers.arxiv_2403_00115.RealPosPoly
public import Papers.arxiv_2403_00115.SLPConstruct
public import Papers.arxiv_2403_00115.SqPolyBound
public import Papers.arxiv_2403_00115.SqPolySLP
public import Papers.arxiv_2403_00115.StepanovSieve
public import Papers.arxiv_2403_00115.ThreeSquares
public import Papers.arxiv_2403_00115.TwoSquares
public import Papers.arxiv_2403_00115.UniformTC0

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# PosSLP and Sum of Squares (`arXiv:2403.00115`)

Complete Lean 4 formalization of *PosSLP and Sum of Squares* by Markus Bläser, Julian Dörfler,
and Gorav Jindal (`arXiv:2403.00115`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Architecture

- `Papers.arxiv_2403_00115.Defs`: constant-free integer, univariate polynomial, and
  multivariate polynomial straight-line programs (`IntSLP`, `PolySLP`, `MvSLP`), modular
  evaluation, sum-of-squares predicates, complexity problems (`PosSLP`, `EquSLP`, `BitSLP`,
  `DegSLP`, `OrdSLP`, `MDegSLP`, `ThreeSoSSLP`, `TwoSoSSLP`, `Div2SLP`, `PosPolySLP`, `SqSLP`,
  `SqPolySLP`), the Counting Hierarchy `CH`, and `GeneralizedCramerConjectureA`.
- `Papers.arxiv_2403_00115.SLPConstruct`: polynomial-time `IntSLP` combinators, binary
  integer construction, iterated squaring, and `PolySLP.substIntSLP`.
- `Papers.arxiv_2403_00115.LegendreThreeSquares`: self-contained proof of Legendre's
  three-square theorem (`isThreeSoS_iff`, `thm:threesqtheorem`).
- `Papers.arxiv_2403_00115.ThreeSquares`: `PosSLP ∈ P^{ThreeSoSSLP}` (`thm:3soshard`),
  `EquSLP ≤_P ThreeSoSSLP` (`lem:3sosseqslphard`), and
  `ThreeSoSSLP ∈ P^{{Div2SLP, PosSLP}}` (`thm:threesostodivslp`).
- `Papers.arxiv_2403_00115.TwoSquares`: Fermat–Euler sum-of-two-squares characterization
  (`not_isTwoSoS_iff`, `thm:twososchar`), `EquSLP ≤_P TwoSoSSLP` (`lem:2sosseqslphard`), and
  `PosSLP ∈ NP^{TwoSoSSLP}` under `GeneralizedCramerConjectureA` (`thm:2soshard`).
- `Papers.arxiv_2403_00115.Div2SLP`: polynomial SLP reversal (`reversePolySLP`,
  `lem:reversetheslp`), `OrdSLP ≡_P DegSLP ≤_P Div2SLP` (`thm:divslphardasdegslp`).
- `Papers.arxiv_2403_00115.Div2SLPCH`: unconditional `PosSLP ∈ CH` and `Div2SLP ∈ CH`
  (`lem:divslpinch`) via RNS/CRT bit extraction in `CslibFrontier`.
- `Papers.arxiv_2403_00115.UniformTC0`: dlogtime-uniform `TC₀` circuit families,
  `SLP(B) ∈ CH` (Appendix B), and alternative `Div2SLP ∈ CH` proof.
- `Papers.arxiv_2403_00115.MDegSLP`: `MDegSLP ≡_P DegSLP` (Appendix C,
  `obs:mdegslptodegslp`).
- `Papers.arxiv_2403_00115.RealPosPoly`: real positive polynomials as sums of two squares
  (Appendix A, `lem:realpossumoftwosqr`), Basu–Leroy–Roy lower bound (`minVal_posPoly_on_Icc`,
  `thm:minpolyfval`), real-line extension (`minVal_posPoly_on_univ`, `lem:minvalpospoly`),
  and the `d = 0` boundary counterexample (`minValPosPoly_counterexample_deg_zero`).
- `Papers.arxiv_2403_00115.PolySLPConstruct` & `Papers.arxiv_2403_00115.PosPolySLP`:
  Chebyshev/Dirichlet polynomial SLPs, Perrucci–Sabia encoding (`perrucciSabiaSLP_spec`,
  `thm:pmwsmallcircuit`), and `coNP`-hardness of `PosPolySLP` (`posPolySLP_coNPHard`,
  `thm:pospolyslpsonphard`).
- `Papers.arxiv_2403_00115.StepanovSieve` & `Papers.arxiv_2403_00115.SqPolyBound`:
  Stepanov's polynomial method over `𝔽_p`, Turán's second-moment sieve, Murty's theorem
  (`isSquare_poly_iff_forall_eval_isSquare`, `thm:whenisfsqr`), the quantitative square-value
  bound (`sqPolyRanBound`, `cor:sqpolyranbound`), and its `s = 0` counterexample
  (`sqPolyRanBound_counterexample_size_zero`).
- `Papers.arxiv_2403_00115.GRHNonResidue` & `Papers.arxiv_2403_00115.SqPolySLP`:
  Dirichlet GRH (`PaperLib.NumberTheory.LSeries.DirichletGeneralizedRiemannHypothesis`),
  Perron/contour density bound for quadratic non-residues, polynomial-time binary Jacobi symbol
  (`jacobiSymNegOneBin`), `SqSLP ∈ coRP` under GRH, and `SqPolySLP ∈ coRP` under GRH
  (`sqPolySLP_mem_coRP_of_grh`, `thm:sqpolyslpincorp`).
-/

public section

namespace Papers.arxiv_2403_00115

open scoped Polynomial

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Joint-hypothesis non-vacuity witness for `minVal_posPoly_on_Icc` and
`minVal_posPoly_on_univ`: the non-constant polynomial `f(X) = X^2 + 1` of degree `2 ≥ 1` and
bit-size bound `τ = 2` is strictly positive on `ℝ` and attains `1` at `0`. -/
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

/-- Joint-hypothesis non-vacuity witness for `sqPolyRanBound`: the non-square polynomial SLP
`P` computing `X + 1` satisfies `1 ≤ P.size` and `¬ ∃ g : ℤ[X], P.eval = g ^ 2`. -/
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

/-- Joint-hypothesis non-vacuity witness for `DlogtimeUniformTC0Family`: `lsbZeroTC0Family`
accepts the all-zero bitstring on length `4` and rejects a non-zero bitstring. -/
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
