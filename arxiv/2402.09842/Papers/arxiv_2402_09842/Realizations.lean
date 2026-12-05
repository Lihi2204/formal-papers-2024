module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09842.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Feinberg--Horn--Jackson Chemical Reaction Network Realizations and Second-Order Example

Formalization of all Feinberg--Horn--Jackson (FHJ) mass-action chemical reaction network
realizations (Figures 1--5), the concrete second-order example with global explicit solutions and
perturbed kinetic family (Section 5.1.2), and the denominator nonvanishing proposition
(Appendix Section 6.3) of Kiprono and Tóth (`arXiv:2402.09842v1`).

## Main declarations

- First-order realizations (Figs. 1--2): `Papers.arxiv_2402_09842.firstOrderNegNetwork`,
  `Papers.arxiv_2402_09842.firstOrderPosNetwork`.
- Second-order realizations (Fig. 3): `Papers.arxiv_2402_09842.secondOrderNegNetwork`,
  `Papers.arxiv_2402_09842.secondOrderZeroNetwork`,
  `Papers.arxiv_2402_09842.secondOrderPosNetwork`.
- Third-order realization (Fig. 4): `Papers.arxiv_2402_09842.thirdOrderNegNetwork`.
- Concrete second-order example (Sec. 5.1.2, Fig. 5, App. 6.3):
  `Papers.arxiv_2402_09842.secondExampleNetwork`,
  `Papers.arxiv_2402_09842.secondExampleDenomPoly`,
  `Papers.arxiv_2402_09842.secondExampleDenomPoly_pos`,
  `Papers.arxiv_2402_09842.secondExampleDenom_pos`,
  `Papers.arxiv_2402_09842.secondExampleDenom_ne_zero`,
  `Papers.arxiv_2402_09842.isRoot_secondExampleDenom_iff`,
  `Papers.arxiv_2402_09842.secondExampleSolZ`,
  `Papers.arxiv_2402_09842.secondExampleSolX`,
  `Papers.arxiv_2402_09842.secondExampleSolY`,
  `Papers.arxiv_2402_09842.hasDerivAt_secondExampleSolZ`,
  `Papers.arxiv_2402_09842.hasDerivAt_secondExampleSolX_Y`,
  `Papers.arxiv_2402_09842.secondExampleSol_nonneg`.
- Perturbed kinetic family (Sec. 5.1.2): `Papers.arxiv_2402_09842.perturbedU`,
  `Papers.arxiv_2402_09842.perturbedV`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann2_perturbed_iff`,
  `Papers.arxiv_2402_09842.hasNoNegativeCrossEffect_perturbed`,
  `Papers.arxiv_2402_09842.exists_massActionNetwork_perturbed`.

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`):
  - Section 3.1: `firstOrderNegNetwork`, `firstOrderPosNetwork`.
  - Section 3.2:
    `secondOrderNegNetwork`, `secondOrderZeroNetwork`, `secondOrderPosNetwork`.
  - Section 3.3:
    `thirdOrderNegNetwork`.
  - Section 5.1.2: `secondExampleNetwork`, `secondExampleSolZ`, `secondExampleSolX`,
    `secondExampleSolY`, `secondExampleSol_nonneg`, `perturbedU`, `perturbedV`,
    `satisfiesCauchyRiemann2_perturbed_iff`, `hasNoNegativeCrossEffect_perturbed`,
    `exists_massActionNetwork_perturbed`.
  - Appendix Section 6.3:
    `secondExampleDenomPoly`, `secondExampleDenomPoly_pos`, `secondExampleDenom_pos`,
    `secondExampleDenom_ne_zero`, `isRoot_secondExampleDenom_iff`.

## Formalization Notes

- Figure 1 (`firstorderFHJneg.pdf`) labels `Y → 0` with rate `-c` instead of `-b`;
  `firstOrderNegNetwork` uses `-b` matching `(eq:linearCRkinetic)`.
- Equation `(eq:secondkinetic)` includes an extraneous `+ d y` term in `\dot y` absent from
  `(eq:realsecondy)` and all three panels of Figure 3 (`negfhj.pdf`, `zerofhj.pdf`, `posfhj.pdf`);
  the second-order networks realize the Cauchy--Riemann kinetic system matching Figure 3.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex Matrix MvPolynomial

private def complexMatrixFromCols {k : ℕ} (cols : Fin k → ℕ × ℕ) : Matrix (Fin 2) (Fin k) ℕ :=
  Matrix.of fun i u ↦ match i with
    | 0 => (cols u).1
    | 1 => (cols u).2

private lemma hasDistinctComplexes_of_cols {k m : ℕ} {R : Type*} {cols : Fin k → ℕ × ℕ}
    (M : ODE.MassActionNetwork (Fin 2) (Fin k) (Fin m) R)
    (hM : M.complexMatrix = complexMatrixFromCols cols)
    (h : ∀ u v : Fin k, cols u = cols v → u = v) :
    M.HasDistinctComplexes := by
  rw [ODE.MassActionNetwork.hasDistinctComplexes_iff_forall]
  intro u v huv
  exact h u v (Prod.ext (by simpa [hM, complexMatrixFromCols] using huv 0)
    (by simpa [hM, complexMatrixFromCols] using huv 1))

private lemma massActionDrift_fin2 {k m : ℕ} (M : ODE.MassActionNetwork (Fin 2) (Fin k) (Fin m) ℝ)
    (x y : ℝ) (i : Fin 2) :
    M.massActionDrift ![x, y] i =
      ∑ j : Fin m,
        ((M.complexMatrix i (M.targetComplex j) : ℝ) -
          (M.complexMatrix i (M.sourceComplex j) : ℝ)) *
          (M.rate j * (x ^ M.complexMatrix 0 (M.sourceComplex j) *
            y ^ M.complexMatrix 1 (M.sourceComplex j))) := by
  simp only [ODE.MassActionNetwork.massActionDrift_apply,
    ODE.MassActionNetwork.stoichiometricMatrixRing_apply,
    ODE.MassActionNetwork.massActionFlux_def, ODE.MassActionNetwork.complexMonomial_def,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma massActionDriftPoly_fin2 {k m : ℕ}
    (M : ODE.MassActionNetwork (Fin 2) (Fin k) (Fin m) ℝ) (i : Fin 2) :
    M.massActionDriftPoly i =
      ∑ j : Fin m,
        C ((M.complexMatrix i (M.targetComplex j) : ℝ) -
          (M.complexMatrix i (M.sourceComplex j) : ℝ)) *
          (C (M.rate j) * (X 0 ^ M.complexMatrix 0 (M.sourceComplex j) *
            X 1 ^ M.complexMatrix 1 (M.sourceComplex j))) := by
  simp only [ODE.MassActionNetwork.massActionDriftPoly_apply,
    ODE.MassActionNetwork.stoichiometricMatrixRing_apply,
    ODE.MassActionNetwork.massActionFluxPoly_def, ODE.MassActionNetwork.complexMonomialPoly_def,
    Fin.prod_univ_two]

private lemma sum_fin_eight {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ j : Fin 8, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]; abel

private lemma sum_fin_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ j : Fin 10, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]; abel

private lemma sum_fin_eighteen {M : Type*} [AddCommMonoid M] (f : Fin 18 → M) :
    ∑ j : Fin 18, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
        f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]; abel

/-! ## Section 3.1: First-Order Realizations (Figures 1 and 2) -/

private def firstOrderNegCols : Fin 3 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1)]
private def firstOrderNegSrc : Fin 4 → Fin 3 := ![0, 1, 0, 2]
private def firstOrderNegTgt : Fin 4 → Fin 3 := ![1, 0, 2, 0]

/-- First-order FHJ realization for `b < 0` (Figure 1, with `Y → 0` rate `-b` repairing the `-c`
label): complexes `0, X, Y` and reactions `0 →[a] X`, `X →[-b] 0`, `0 →[A] Y`, `Y →[-b] 0`. -/
def firstOrderNegNetwork (a A b : ℝ) : ODE.MassActionNetwork (Fin 2) (Fin 3) (Fin 4) ℝ where
  complexMatrix := complexMatrixFromCols firstOrderNegCols
  sourceComplex := firstOrderNegSrc
  targetComplex := firstOrderNegTgt
  rate := ![a, -b, A, -b]

/-- Distinctness of the three complexes `0, X, Y` in `firstOrderNegNetwork`. -/
theorem hasDistinctComplexes_firstOrderNegNetwork (a A b : ℝ) :
    (firstOrderNegNetwork a A b).HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl (by decide)

/-- All four reactions of `firstOrderNegNetwork` are loopless. -/
theorem isLoopless_firstOrderNegNetwork (a A b : ℝ) :
    (firstOrderNegNetwork a A b).IsLoopless := by
  change ∀ j : Fin 4, firstOrderNegSrc j ≠ firstOrderNegTgt j; decide

/-- Nonnegativity of reaction rates in `firstOrderNegNetwork` when `a ≥ 0`, `A ≥ 0`, `b ≤ 0`. -/
theorem hasNonnegRates_firstOrderNegNetwork {a A b : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : b ≤ 0) :
    (firstOrderNegNetwork a A b).HasNonnegRates := by
  intro j; fin_cases j <;> simp [firstOrderNegNetwork] <;> linarith

/-- Strict positivity of reaction rates in `firstOrderNegNetwork` when `a > 0`, `A > 0`, `b < 0`. -/
theorem hasPosRates_firstOrderNegNetwork {a A b : ℝ} (ha : 0 < a) (hA : 0 < A) (hb : b < 0) :
    (firstOrderNegNetwork a A b).HasPosRates := by
  intro j; fin_cases j <;> simp [firstOrderNegNetwork] <;> linarith

/-- Mass-action drift of `firstOrderNegNetwork` equals `(a + b x, A + b y)`. -/
theorem massActionDrift_firstOrderNegNetwork (a A b x y : ℝ) :
    (firstOrderNegNetwork a A b).massActionDrift ![x, y] = ![a + b * x, A + b * y] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [firstOrderNegNetwork, complexMatrixFromCols, firstOrderNegCols, firstOrderNegSrc,
      firstOrderNegTgt, Fin.sum_univ_four]

private def firstOrderPosCols : Fin 5 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)]
private def firstOrderPosSrc : Fin 4 → Fin 5 := ![0, 1, 0, 2]
private def firstOrderPosTgt : Fin 4 → Fin 5 := ![1, 3, 2, 4]

/-- First-order FHJ realization for `b > 0` (Figure 2): complexes `0, X, Y, 2X, 2Y` and reactions
`0 →[a] X`, `X →[b] 2X`, `0 →[A] Y`, `Y →[b] 2Y`. -/
def firstOrderPosNetwork (a A b : ℝ) : ODE.MassActionNetwork (Fin 2) (Fin 5) (Fin 4) ℝ where
  complexMatrix := complexMatrixFromCols firstOrderPosCols
  sourceComplex := firstOrderPosSrc
  targetComplex := firstOrderPosTgt
  rate := ![a, b, A, b]

/-- Distinctness of the five complexes `0, X, Y, 2X, 2Y` in `firstOrderPosNetwork`. -/
theorem hasDistinctComplexes_firstOrderPosNetwork (a A b : ℝ) :
    (firstOrderPosNetwork a A b).HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl (by decide)

/-- All four reactions of `firstOrderPosNetwork` are loopless. -/
theorem isLoopless_firstOrderPosNetwork (a A b : ℝ) :
    (firstOrderPosNetwork a A b).IsLoopless := by
  change ∀ j : Fin 4, firstOrderPosSrc j ≠ firstOrderPosTgt j; decide

/-- Nonnegativity of reaction rates in `firstOrderPosNetwork` when `a ≥ 0`, `A ≥ 0`, `b ≥ 0`. -/
theorem hasNonnegRates_firstOrderPosNetwork {a A b : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    (firstOrderPosNetwork a A b).HasNonnegRates := by
  intro j; fin_cases j <;> simp [firstOrderPosNetwork] <;> linarith

/-- Strict positivity of reaction rates in `firstOrderPosNetwork` when `a > 0`, `A > 0`, `b > 0`. -/
theorem hasPosRates_firstOrderPosNetwork {a A b : ℝ} (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) :
    (firstOrderPosNetwork a A b).HasPosRates := by
  intro j; fin_cases j <;> simp [firstOrderPosNetwork] <;> linarith

/-- Mass-action drift of `firstOrderPosNetwork` equals `(a + b x, A + b y)`. -/
theorem massActionDrift_firstOrderPosNetwork (a A b x y : ℝ) :
    (firstOrderPosNetwork a A b).massActionDrift ![x, y] = ![a + b * x, A + b * y] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [firstOrderPosNetwork, complexMatrixFromCols, firstOrderPosCols, firstOrderPosSrc,
      firstOrderPosTgt, Fin.sum_univ_four] <;> ring

/-! ## Section 3.2: Second-Order Canonical Realizations (Figure 3) -/

private def secondOrderCols : Fin 8 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2)]

private lemma secondOrderCols_inj : ∀ u v : Fin 8, secondOrderCols u = secondOrderCols v → u = v :=
  by decide

private def secondOrderNegSrc : Fin 10 → Fin 8 := ![0, 1, 0, 2, 3, 3, 4, 4, 5, 5]
private def secondOrderNegTgt : Fin 10 → Fin 8 := ![1, 0, 2, 0, 1, 6, 1, 2, 2, 7]

/-- Canonical second-order FHJ realization for `b < 0` (Figure 3, left panel): complexes
`0, X, Y, 2X, X+Y, 2Y, 2X+Y, X+2Y` and 10 reactions. -/
noncomputable def secondOrderNegNetwork (a A b d e : ℝ) :
    ODE.MassActionNetwork (Fin 2) (Fin 8) (Fin 10) ℝ where
  complexMatrix := complexMatrixFromCols secondOrderCols
  sourceComplex := secondOrderNegSrc
  targetComplex := secondOrderNegTgt
  rate := ![a, -b, A, -b, -d, -(e / 2), -(2 * d), -e, -(e / 2), -d]

/-- Distinctness of the eight complexes in `secondOrderNegNetwork`. -/
theorem hasDistinctComplexes_secondOrderNegNetwork (a A b d e : ℝ) :
    (secondOrderNegNetwork a A b d e).HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl secondOrderCols_inj

/-- All ten reactions of `secondOrderNegNetwork` are loopless. -/
theorem isLoopless_secondOrderNegNetwork (a A b d e : ℝ) :
    (secondOrderNegNetwork a A b d e).IsLoopless := by
  change ∀ j : Fin 10, secondOrderNegSrc j ≠ secondOrderNegTgt j; decide

/-- Nonnegativity of reaction rates in `secondOrderNegNetwork` when `a, A ≥ 0` and
`b, d, e ≤ 0`. -/
theorem hasNonnegRates_secondOrderNegNetwork {a A b d e : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : b ≤ 0) (hd : d ≤ 0) (he : e ≤ 0) :
    (secondOrderNegNetwork a A b d e).HasNonnegRates := by
  intro j; fin_cases j <;> simp [secondOrderNegNetwork] <;> linarith

/-- Mass-action drift of `secondOrderNegNetwork` equals the second-degree Cauchy--Riemann kinetic
vector field. -/
theorem massActionDrift_secondOrderNegNetwork (a A b d e x y : ℝ) :
    (secondOrderNegNetwork a A b d e).massActionDrift ![x, y] =
      ![a + b * x + d * x ^ 2 + e * x * y - d * y ^ 2,
        A + b * y - e / 2 * x ^ 2 + 2 * d * x * y + e / 2 * y ^ 2] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [secondOrderNegNetwork, complexMatrixFromCols, secondOrderCols, secondOrderNegSrc,
      secondOrderNegTgt, sum_fin_ten] <;> ring

private def secondOrderZeroSrc : Fin 8 → Fin 8 := ![0, 0, 3, 3, 4, 4, 5, 5]
private def secondOrderZeroTgt : Fin 8 → Fin 8 := ![1, 2, 1, 6, 1, 2, 2, 7]

/-- Canonical second-order FHJ realization for `b = 0` (Figure 3, middle panel): the same eight
complexes and 8 reactions without the linear decay steps. -/
noncomputable def secondOrderZeroNetwork (a A d e : ℝ) :
    ODE.MassActionNetwork (Fin 2) (Fin 8) (Fin 8) ℝ where
  complexMatrix := complexMatrixFromCols secondOrderCols
  sourceComplex := secondOrderZeroSrc
  targetComplex := secondOrderZeroTgt
  rate := ![a, A, -d, -(e / 2), -(2 * d), -e, -(e / 2), -d]

/-- Distinctness of the eight complexes in `secondOrderZeroNetwork`. -/
theorem hasDistinctComplexes_secondOrderZeroNetwork (a A d e : ℝ) :
    (secondOrderZeroNetwork a A d e).HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl secondOrderCols_inj

/-- All eight reactions of `secondOrderZeroNetwork` are loopless. -/
theorem isLoopless_secondOrderZeroNetwork (a A d e : ℝ) :
    (secondOrderZeroNetwork a A d e).IsLoopless := by
  change ∀ j : Fin 8, secondOrderZeroSrc j ≠ secondOrderZeroTgt j; decide

/-- Nonnegativity of reaction rates in `secondOrderZeroNetwork` when `a, A ≥ 0` and
`d, e ≤ 0`. -/
theorem hasNonnegRates_secondOrderZeroNetwork {a A d e : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hd : d ≤ 0) (he : e ≤ 0) :
    (secondOrderZeroNetwork a A d e).HasNonnegRates := by
  intro j; fin_cases j <;> simp [secondOrderZeroNetwork] <;> linarith

/-- Mass-action drift of `secondOrderZeroNetwork` equals the `b = 0` second-degree Cauchy--Riemann
kinetic vector field. -/
theorem massActionDrift_secondOrderZeroNetwork (a A d e x y : ℝ) :
    (secondOrderZeroNetwork a A d e).massActionDrift ![x, y] =
      ![a + d * x ^ 2 + e * x * y - d * y ^ 2,
        A - e / 2 * x ^ 2 + 2 * d * x * y + e / 2 * y ^ 2] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [secondOrderZeroNetwork, complexMatrixFromCols, secondOrderCols, secondOrderZeroSrc,
      secondOrderZeroTgt, sum_fin_eight] <;> ring

private def secondOrderPosSrc : Fin 10 → Fin 8 := ![0, 1, 0, 2, 3, 3, 4, 4, 5, 5]
private def secondOrderPosTgt : Fin 10 → Fin 8 := ![1, 3, 2, 5, 1, 6, 1, 2, 2, 7]

/-- Canonical second-order FHJ realization for `b > 0` (Figure 3, right panel): replaces
`X →[-b] 0, Y →[-b] 0` by autocatalytic steps `X →[b] 2X, Y →[b] 2Y`. -/
noncomputable def secondOrderPosNetwork (a A b d e : ℝ) :
    ODE.MassActionNetwork (Fin 2) (Fin 8) (Fin 10) ℝ where
  complexMatrix := complexMatrixFromCols secondOrderCols
  sourceComplex := secondOrderPosSrc
  targetComplex := secondOrderPosTgt
  rate := ![a, b, A, b, -d, -(e / 2), -(2 * d), -e, -(e / 2), -d]

/-- Distinctness of the eight complexes in `secondOrderPosNetwork`. -/
theorem hasDistinctComplexes_secondOrderPosNetwork (a A b d e : ℝ) :
    (secondOrderPosNetwork a A b d e).HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl secondOrderCols_inj

/-- All ten reactions of `secondOrderPosNetwork` are loopless. -/
theorem isLoopless_secondOrderPosNetwork (a A b d e : ℝ) :
    (secondOrderPosNetwork a A b d e).IsLoopless := by
  change ∀ j : Fin 10, secondOrderPosSrc j ≠ secondOrderPosTgt j; decide

/-- Nonnegativity of reaction rates in `secondOrderPosNetwork` when `a, A, b ≥ 0` and
`d, e ≤ 0`. -/
theorem hasNonnegRates_secondOrderPosNetwork {a A b d e : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : 0 ≤ b) (hd : d ≤ 0) (he : e ≤ 0) :
    (secondOrderPosNetwork a A b d e).HasNonnegRates := by
  intro j; fin_cases j <;> simp [secondOrderPosNetwork] <;> linarith

/-- Mass-action drift of `secondOrderPosNetwork` equals the second-degree Cauchy--Riemann kinetic
vector field. -/
theorem massActionDrift_secondOrderPosNetwork (a A b d e x y : ℝ) :
    (secondOrderPosNetwork a A b d e).massActionDrift ![x, y] =
      ![a + b * x + d * x ^ 2 + e * x * y - d * y ^ 2,
        A + b * y - e / 2 * x ^ 2 + 2 * d * x * y + e / 2 * y ^ 2] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [secondOrderPosNetwork, complexMatrixFromCols, secondOrderCols, secondOrderPosSrc,
      secondOrderPosTgt, sum_fin_ten] <;> ring

/-! ## Section 3.3: Third-Order Canonical Realization (Figure 4) -/

private def thirdOrderCols : Fin 14 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2),
    (3, 0), (0, 3), (2, 2), (1, 3), (3, 1), (0, 4)]

private def thirdOrderNegSrc : Fin 18 → Fin 14 :=
  ![0, 1, 0, 2, 3, 3, 4, 4, 5, 5, 8, 8, 6, 6, 7, 7, 9, 9]

private def thirdOrderNegTgt : Fin 18 → Fin 14 :=
  ![1, 0, 2, 0, 1, 6, 1, 2, 2, 7, 3, 12, 4, 3, 10, 4, 13, 11]

/-- Canonical third-order FHJ realization for `b < 0, g < 0` (Figure 4): 14 complexes (the 10
monomial complexes of degree `≤ 3` plus `2X+2Y, X+3Y, 3X+Y, 4Y`) and 18 reactions. -/
noncomputable def thirdOrderNegNetwork (a A b d e g h : ℝ) :
    ODE.MassActionNetwork (Fin 2) (Fin 14) (Fin 18) ℝ where
  complexMatrix := complexMatrixFromCols thirdOrderCols
  sourceComplex := thirdOrderNegSrc
  targetComplex := thirdOrderNegTgt
  rate := ![a, -b, A, -b, -d, -(e / 2), -(2 * d), -e, -(e / 2), -d,
    -g, -(h / 3), -h, -(3 * g), -(3 * g), -h, -g, -(h / 3)]

/-- Distinctness of the fourteen complexes in `thirdOrderNegNetwork`. -/
theorem hasDistinctComplexes_thirdOrderNegNetwork (a A b d e g h : ℝ) :
    (thirdOrderNegNetwork a A b d e g h).HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl (by decide)

/-- All eighteen reactions of `thirdOrderNegNetwork` are loopless. -/
theorem isLoopless_thirdOrderNegNetwork (a A b d e g h : ℝ) :
    (thirdOrderNegNetwork a A b d e g h).IsLoopless := by
  change ∀ j : Fin 18, thirdOrderNegSrc j ≠ thirdOrderNegTgt j; decide

/-- Nonnegativity of reaction rates in `thirdOrderNegNetwork` when `a, A ≥ 0` and
`b, d, e, g, h ≤ 0`. -/
theorem hasNonnegRates_thirdOrderNegNetwork {a A b d e g h : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : b ≤ 0) (hd : d ≤ 0) (he : e ≤ 0)
    (hg : g ≤ 0) (hh : h ≤ 0) :
    (thirdOrderNegNetwork a A b d e g h).HasNonnegRates := by
  intro j; fin_cases j <;> simp [thirdOrderNegNetwork] <;> linarith

/-- Mass-action drift of `thirdOrderNegNetwork` equals the third-degree Cauchy--Riemann kinetic
vector field `(eq:thirdCRkinetic)`. -/
theorem massActionDrift_thirdOrderNegNetwork (a A b d e g h x y : ℝ) :
    (thirdOrderNegNetwork a A b d e g h).massActionDrift ![x, y] =
      ![a + b * x + d * x ^ 2 + e * x * y - d * y ^ 2 +
          g * x ^ 3 + h * x ^ 2 * y - 3 * g * x * y ^ 2 - h / 3 * y ^ 3,
        A + b * y - e / 2 * x ^ 2 + 2 * d * x * y + e / 2 * y ^ 2 -
          h / 3 * x ^ 3 + 3 * g * x ^ 2 * y + h * x * y ^ 2 - g * y ^ 3] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [thirdOrderNegNetwork, complexMatrixFromCols, thirdOrderCols, thirdOrderNegSrc,
      thirdOrderNegTgt, sum_fin_eighteen] <;> ring

/-! ## Section 5.1.2 and Appendix Section 6.3: Concrete Second-Order Example -/

private def secondExampleCols : Fin 4 → ℕ × ℕ := ![(0, 0), (2, 0), (1, 1), (0, 2)]
private def secondExampleSrc : Fin 4 → Fin 4 := ![1, 0, 2, 3]
private def secondExampleTgt : Fin 4 → Fin 4 := ![2, 2, 0, 2]

/-- Concrete second-order FHJ chemical reaction network from Section 5.1.2 (Figure 5,
Eq. `(eq:secondex)`): complexes `0, 2X, X+Y, 2Y` and reactions `2X →[1] X+Y`, `0 →[1] X+Y`,
`X+Y →[2] 0`, `2Y →[1] X+Y`. -/
def secondExampleNetwork : ODE.MassActionNetwork (Fin 2) (Fin 4) (Fin 4) ℝ where
  complexMatrix := complexMatrixFromCols secondExampleCols
  sourceComplex := secondExampleSrc
  targetComplex := secondExampleTgt
  rate := ![1, 1, 2, 1]

/-- Distinctness of the four complexes `0, 2X, X+Y, 2Y` in `secondExampleNetwork`. -/
theorem hasDistinctComplexes_secondExampleNetwork :
    secondExampleNetwork.HasDistinctComplexes :=
  hasDistinctComplexes_of_cols _ rfl (by decide)

/-- All four reactions of `secondExampleNetwork` are loopless. -/
theorem isLoopless_secondExampleNetwork : secondExampleNetwork.IsLoopless := by
  change ∀ j : Fin 4, secondExampleSrc j ≠ secondExampleTgt j; decide

/-- All reaction rates of `secondExampleNetwork` are strictly positive. -/
theorem hasPosRates_secondExampleNetwork : secondExampleNetwork.HasPosRates := by
  intro j; fin_cases j <;> simp [secondExampleNetwork]

/-- Mass-action drift of `secondExampleNetwork` equals `(1 - x² - 2xy + y², 1 + x² - 2xy - y²)`
(Eq. `(eq:second01)`). -/
theorem massActionDrift_secondExampleNetwork (x y : ℝ) :
    secondExampleNetwork.massActionDrift ![x, y] =
      ![1 - x ^ 2 - 2 * x * y + y ^ 2, 1 + x ^ 2 - 2 * x * y - y ^ 2] := by
  ext i; rw [massActionDrift_fin2]; fin_cases i <;>
    simp [secondExampleNetwork, complexMatrixFromCols, secondExampleCols, secondExampleSrc,
      secondExampleTgt, Fin.sum_univ_four] <;> ring

/-- Denominator quadratic `3 (2 + √2) y² - 8 y + (6 - 3 √2)` from Appendix Section 6.3,
Eq. `(eq:denom)`. -/
noncomputable def secondExampleDenomPoly (y : ℝ) : ℝ :=
  3 * (2 + Real.sqrt 2) * y ^ 2 - 8 * y + (6 - 3 * Real.sqrt 2)

/-- Definitional unfolding of `secondExampleDenomPoly`. -/
theorem secondExampleDenomPoly_def (y : ℝ) :
    secondExampleDenomPoly y =
      3 * (2 + Real.sqrt 2) * y ^ 2 - 8 * y + (6 - 3 * Real.sqrt 2) := by rfl

/-- **Appendix Proposition (`prop:nonzero`, polynomial form)**: the denominator quadratic
`3 (2 + √2) y² - 8 y + (6 - 3 √2)` is strictly positive for all `y ∈ ℝ`. -/
theorem secondExampleDenomPoly_pos (y : ℝ) : 0 < secondExampleDenomPoly y := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 6 + 3 * Real.sqrt 2 := by positivity
  have hident : (6 + 3 * Real.sqrt 2) * secondExampleDenomPoly y =
      ((6 + 3 * Real.sqrt 2) * y - 4) ^ 2 + 2 := by
    rw [secondExampleDenomPoly_def]; linear_combination -9 * hsq2
  exact pos_of_mul_pos_right (by rw [hident]; positivity) hpos.le

/-- **Appendix Proposition (`prop:nonzero`, time-domain form)**: the denominator of the explicit
solutions `(eq:nicesol1)`--`(eq:nicesol2)` is strictly positive for all `t ∈ ℝ`. -/
theorem secondExampleDenom_pos (t : ℝ) :
    0 < -8 * Real.exp (2 * Real.sqrt 2 * t) +
      3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2) := by
  have hexp : Real.exp (4 * Real.sqrt 2 * t) = Real.exp (2 * Real.sqrt 2 * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpos := secondExampleDenomPoly_pos (Real.exp (2 * Real.sqrt 2 * t))
  rw [secondExampleDenomPoly_def] at hpos
  rw [hexp]; linarith

/-- **Appendix Proposition (`prop:nonzero`, nonvanishing form)**: the denominator of the explicit
solutions `(eq:nicesol1)`--`(eq:nicesol2)` is nonzero for all `t ∈ ℝ`. -/
theorem secondExampleDenom_ne_zero (t : ℝ) :
    -8 * Real.exp (2 * Real.sqrt 2 * t) +
      3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2) ≠ 0 :=
  (secondExampleDenom_pos t).ne'

/-- **Appendix Proposition (`prop:nonzero`, complex roots)**: exact complex roots
`(4 ± i √2) / (6 + 3 √2)` of the denominator polynomial `(eq:denom)`. -/
theorem isRoot_secondExampleDenom_iff (y : ℂ) :
    3 * (2 + (Real.sqrt 2 : ℂ)) * y ^ 2 - 8 * y + (6 - 3 * (Real.sqrt 2 : ℂ)) = 0 ↔
      y = (4 - I * (Real.sqrt 2 : ℂ)) / (6 + 3 * (Real.sqrt 2 : ℂ)) ∨
        y = (4 + I * (Real.sqrt 2 : ℂ)) / (6 + 3 * (Real.sqrt 2 : ℂ)) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hden : (6 + 3 * (Real.sqrt 2 : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (6 + 3 * Real.sqrt 2 : ℝ) ≠ 0)
  have hfac :
      (6 + 3 * (Real.sqrt 2 : ℂ)) *
          (3 * (2 + (Real.sqrt 2 : ℂ)) * y ^ 2 - 8 * y + (6 - 3 * (Real.sqrt 2 : ℂ))) =
        ((6 + 3 * (Real.sqrt 2 : ℂ)) * y - (4 - I * (Real.sqrt 2 : ℂ))) *
          ((6 + 3 * (Real.sqrt 2 : ℂ)) * y - (4 + I * (Real.sqrt 2 : ℂ))) := by
    linear_combination (-9 + I ^ 2) * hsq2 + 2 * Complex.I_sq
  constructor
  · intro h
    have h0 :
        ((6 + 3 * (Real.sqrt 2 : ℂ)) * y - (4 - I * (Real.sqrt 2 : ℂ))) *
          ((6 + 3 * (Real.sqrt 2 : ℂ)) * y - (4 + I * (Real.sqrt 2 : ℂ))) = 0 := by
      rw [← hfac, h, mul_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; rw [eq_div_iff hden, mul_comm]; exact sub_eq_zero.mp h1
    · right; rw [eq_div_iff hden, mul_comm]; exact sub_eq_zero.mp h2
  · rintro (rfl | rfl) <;>
      apply (mul_eq_zero_iff_left hden).mp <;>
      rw [hfac, mul_div_cancel₀ _ hden, sub_self] <;> simp

/-- Explicit global complex solution `z(t)` of `(eq:seconcomplex01)` with `z(0) = 2 + i`. -/
noncomputable def secondExampleSolZ (t : ℝ) : ℂ :=
  (1 + I) *
    (-2 * I * (Real.exp (2 * Real.sqrt 2 * t) : ℂ) +
      3 * (1 + (Real.sqrt 2 : ℂ)) * (Real.exp (4 * Real.sqrt 2 * t) : ℂ) +
      (3 - 3 * (Real.sqrt 2 : ℂ))) /
    ((-8 * Real.exp (2 * Real.sqrt 2 * t) +
      3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2) : ℝ) : ℂ)

/-- Definitional unfolding of `secondExampleSolZ`. -/
theorem secondExampleSolZ_def (t : ℝ) :
    secondExampleSolZ t =
      (1 + I) *
        (-2 * I * (Real.exp (2 * Real.sqrt 2 * t) : ℂ) +
          3 * (1 + (Real.sqrt 2 : ℂ)) * (Real.exp (4 * Real.sqrt 2 * t) : ℂ) +
          (3 - 3 * (Real.sqrt 2 : ℂ))) /
        ((-8 * Real.exp (2 * Real.sqrt 2 * t) +
          3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) +
          (6 - 3 * Real.sqrt 2) : ℝ) : ℂ) := by rfl

/-- Explicit global first coordinate `x(t)` of the solution of `(eq:second01)`
(Eq. `(eq:nicesol1)`). -/
noncomputable def secondExampleSolX (t : ℝ) : ℝ :=
  (2 * Real.exp (2 * Real.sqrt 2 * t) +
    3 * (1 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (3 - 3 * Real.sqrt 2)) /
    (-8 * Real.exp (2 * Real.sqrt 2 * t) +
      3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2))

/-- Definitional unfolding of `secondExampleSolX`. -/
theorem secondExampleSolX_def (t : ℝ) :
    secondExampleSolX t =
      (2 * Real.exp (2 * Real.sqrt 2 * t) +
        3 * (1 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (3 - 3 * Real.sqrt 2)) /
        (-8 * Real.exp (2 * Real.sqrt 2 * t) +
          3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2)) := by rfl

/-- Explicit global second coordinate `y(t)` of the solution of `(eq:second01)`
(Eq. `(eq:nicesol2)`). -/
noncomputable def secondExampleSolY (t : ℝ) : ℝ :=
  (-2 * Real.exp (2 * Real.sqrt 2 * t) +
    3 * (1 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (3 - 3 * Real.sqrt 2)) /
    (-8 * Real.exp (2 * Real.sqrt 2 * t) +
      3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2))

/-- Definitional unfolding of `secondExampleSolY`. -/
theorem secondExampleSolY_def (t : ℝ) :
    secondExampleSolY t =
      (-2 * Real.exp (2 * Real.sqrt 2 * t) +
        3 * (1 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (3 - 3 * Real.sqrt 2)) /
        (-8 * Real.exp (2 * Real.sqrt 2 * t) +
          3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) + (6 - 3 * Real.sqrt 2)) := by rfl

/-- Real and imaginary decomposition `secondExampleSolZ t = x(t) + i y(t)`. -/
theorem secondExampleSolZ_re_im (t : ℝ) :
    secondExampleSolZ t = (secondExampleSolX t : ℂ) + (secondExampleSolY t : ℂ) * I := by
  rw [secondExampleSolZ_def, secondExampleSolX_def, secondExampleSolY_def,
    Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  linear_combination -2 * (Real.exp (2 * Real.sqrt 2 * t) : ℂ) * Complex.I_sq

/-- Real part of `secondExampleSolZ t` equals `secondExampleSolX t`. -/
@[simp]
theorem secondExampleSolZ_re (t : ℝ) : (secondExampleSolZ t).re = secondExampleSolX t := by
  rw [secondExampleSolZ_re_im]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]

/-- Imaginary part of `secondExampleSolZ t` equals `secondExampleSolY t`. -/
@[simp]
theorem secondExampleSolZ_im (t : ℝ) : (secondExampleSolZ t).im = secondExampleSolY t := by
  rw [secondExampleSolZ_re_im]
  simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, add_zero,
    zero_add]

/-- Initial condition `x(0) = 2` for `secondExampleSolX`. -/
@[simp]
theorem secondExampleSolX_zero : secondExampleSolX 0 = 2 := by
  rw [secondExampleSolX_def]; simp only [mul_zero, Real.exp_zero, mul_one]; ring

/-- Initial condition `y(0) = 1` for `secondExampleSolY`. -/
@[simp]
theorem secondExampleSolY_zero : secondExampleSolY 0 = 1 := by
  rw [secondExampleSolY_def]; simp only [mul_zero, Real.exp_zero, mul_one]; ring

/-- Initial condition `z(0) = 2 + i` for `secondExampleSolZ`. -/
@[simp]
theorem secondExampleSolZ_zero : secondExampleSolZ 0 = 2 + I := by
  rw [secondExampleSolZ_re_im, secondExampleSolX_zero, secondExampleSolY_zero]; simp

private lemma hasDerivAt_ofReal_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (c * s) : ℂ)) ((c : ℂ) * (Real.exp (c * t) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
  rw [mul_one] at h1
  exact h1.exp.ofReal_comp.congr_deriv (by rw [← Complex.ofReal_mul, mul_comm])

private lemma secondExample_ode_poly_ident (u s : ℂ) (hs : s ^ 2 = 2) :
    (1 + I) *
        ((-2 * I * (2 * s * u) + 3 * (1 + s) * (4 * s * u ^ 2)) *
            (-8 * u + 3 * (2 + s) * u ^ 2 + (6 - 3 * s)) -
          (-2 * I * u + 3 * (1 + s) * u ^ 2 + (3 - 3 * s)) *
            (-8 * (2 * s * u) + 3 * (2 + s) * (4 * s * u ^ 2))) =
      (1 + I) * (-8 * u + 3 * (2 + s) * u ^ 2 + (6 - 3 * s)) ^ 2 +
        (-1 + I) * ((1 + I) * (-2 * I * u + 3 * (1 + s) * u ^ 2 + (3 - 3 * s))) ^ 2 := by
  have h1 :
      (-2 * I * (2 * s * u) + 3 * (1 + s) * (4 * s * u ^ 2)) *
          (-8 * u + 3 * (2 + s) * u ^ 2 + (6 - 3 * s)) -
        (-2 * I * u + 3 * (1 + s) * u ^ 2 + (3 - 3 * s)) *
          (-8 * (2 * s * u) + 3 * (2 + s) * (4 * s * u ^ 2)) =
      (-8 * u + 3 * (2 + s) * u ^ 2 + (6 - 3 * s)) ^ 2 -
        2 * (-2 * I * u + 3 * (1 + s) * u ^ 2 + (3 - 3 * s)) ^ 2 := by
    linear_combination
      (9 * u ^ 4 + (12 * I - 48) * u ^ 3 + 54 * u ^ 2 + (12 * I - 48) * u + 9) * hs +
        (8 * u ^ 2) * Complex.I_sq
  have h2 : (-1 + I) * (1 + I) ^ 2 = -2 * (1 + I) := by
    linear_combination (I + 1) * Complex.I_sq
  calc
    (1 + I) * _ = (1 + I) *
        ((-8 * u + 3 * (2 + s) * u ^ 2 + (6 - 3 * s)) ^ 2 -
          2 * (-2 * I * u + 3 * (1 + s) * u ^ 2 + (3 - 3 * s)) ^ 2) := by rw [h1]
    _ = (1 + I) * (-8 * u + 3 * (2 + s) * u ^ 2 + (6 - 3 * s)) ^ 2 +
          ((-1 + I) * (1 + I) ^ 2) *
            (-2 * I * u + 3 * (1 + s) * u ^ 2 + (3 - 3 * s)) ^ 2 := by rw [h2]; ring
    _ = _ := by ring

/-- `secondExampleSolZ` solves the complex Riccati equation `z' = (1 + i) + (-1 + i) z²`
(Eq. `(eq:seconcomplex01)`) globally for every `t ∈ ℝ`. -/
theorem hasDerivAt_secondExampleSolZ (t : ℝ) :
    HasDerivAt secondExampleSolZ ((1 + I) + (-1 + I) * secondExampleSolZ t ^ 2) t := by
  have he2 := hasDerivAt_ofReal_exp_mul (2 * Real.sqrt 2) t
  have he4 := hasDerivAt_ofReal_exp_mul (4 * Real.sqrt 2) t
  have hnum : HasDerivAt
      (fun s : ℝ ↦ (1 + I) *
        (-2 * I * (Real.exp (2 * Real.sqrt 2 * s) : ℂ) +
          3 * (1 + (Real.sqrt 2 : ℂ)) * (Real.exp (4 * Real.sqrt 2 * s) : ℂ) +
          (3 - 3 * (Real.sqrt 2 : ℂ))))
      ((1 + I) *
        (-2 * I * (((2 * Real.sqrt 2 : ℝ) : ℂ) * (Real.exp (2 * Real.sqrt 2 * t) : ℂ)) +
          3 * (1 + (Real.sqrt 2 : ℂ)) *
            (((4 * Real.sqrt 2 : ℝ) : ℂ) * (Real.exp (4 * Real.sqrt 2 * t) : ℂ)))) t := by
    have ha := (he2.const_mul (-2 * I)).fun_add (he4.const_mul (3 * (1 + (Real.sqrt 2 : ℂ))))
    exact (ha.add_const (3 - 3 * (Real.sqrt 2 : ℂ))).const_mul (1 + I)
  have hden_d : HasDerivAt
      (fun s : ℝ ↦ ((-8 * Real.exp (2 * Real.sqrt 2 * s) +
        3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * s) +
        (6 - 3 * Real.sqrt 2) : ℝ) : ℂ))
      (-8 * (((2 * Real.sqrt 2 : ℝ) : ℂ) * (Real.exp (2 * Real.sqrt 2 * t) : ℂ)) +
        3 * (2 + (Real.sqrt 2 : ℂ)) *
          (((4 * Real.sqrt 2 : ℝ) : ℂ) * (Real.exp (4 * Real.sqrt 2 * t) : ℂ))) t := by
    have ha := (he2.const_mul (-8 : ℂ)).fun_add (he4.const_mul (3 * (2 + (Real.sqrt 2 : ℂ))))
    refine (ha.add_const (6 - 3 * (Real.sqrt 2 : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
  have hden_ne :
      ((-8 * Real.exp (2 * Real.sqrt 2 * t) +
        3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) +
        (6 - 3 * Real.sqrt 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (secondExampleDenom_pos t).ne'
  refine (hnum.div hden_d hden_ne).congr_deriv ?_
  rw [secondExampleSolZ_def]
  have hexp4 : (Real.exp (4 * Real.sqrt 2 * t) : ℂ) =
      (Real.exp (2 * Real.sqrt 2 * t) : ℂ) ^ 2 := by
    exact_mod_cast (by rw [sq, ← Real.exp_add]; congr 1; ring :
      Real.exp (4 * Real.sqrt 2 * t) = Real.exp (2 * Real.sqrt 2 * t) ^ 2)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hident := secondExample_ode_poly_ident (Real.exp (2 * Real.sqrt 2 * t) : ℂ)
    (Real.sqrt 2 : ℂ) hsq2
  have hden_eq :
      ((-8 * Real.exp (2 * Real.sqrt 2 * t) +
        3 * (2 + Real.sqrt 2) * Real.exp (4 * Real.sqrt 2 * t) +
        (6 - 3 * Real.sqrt 2) : ℝ) : ℂ) =
      -8 * (Real.exp (2 * Real.sqrt 2 * t) : ℂ) +
        3 * (2 + (Real.sqrt 2 : ℂ)) * (Real.exp (2 * Real.sqrt 2 * t) : ℂ) ^ 2 +
        (6 - 3 * (Real.sqrt 2 : ℂ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, hexp4]
  rw [hden_eq] at hden_ne ⊢
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, hexp4]
  rw [div_pow, mul_div_assoc', add_div' _ _ _ (pow_ne_zero 2 hden_ne)]
  congr 1
  linear_combination hident

/-- `secondExampleSolX` and `secondExampleSolY` solve the real kinetic differential system
`(eq:second01)` globally for every `t ∈ ℝ`. -/
theorem hasDerivAt_secondExampleSolX_Y (t : ℝ) :
    HasDerivAt secondExampleSolX
        (1 - secondExampleSolX t ^ 2 - 2 * secondExampleSolX t * secondExampleSolY t +
          secondExampleSolY t ^ 2) t ∧
      HasDerivAt secondExampleSolY
        (1 + secondExampleSolX t ^ 2 - 2 * secondExampleSolX t * secondExampleSolY t -
          secondExampleSolY t ^ 2) t := by
  rw [← hasDerivAt_complex_of_real_pair]
  have hfun : (fun s : ℝ ↦ (secondExampleSolX s : ℂ) + (secondExampleSolY s : ℂ) * I) =
      secondExampleSolZ := funext fun s ↦ (secondExampleSolZ_re_im s).symm
  rw [hfun]
  refine (hasDerivAt_secondExampleSolZ t).congr_deriv ?_
  rw [secondExampleSolZ_re_im t]
  push_cast
  linear_combination
    (-(secondExampleSolY t : ℂ) ^ 2 + (secondExampleSolY t : ℂ) ^ 2 * I +
      2 * (secondExampleSolX t : ℂ) * (secondExampleSolY t : ℂ)) * Complex.I_sq

/-- Forward invariance of the nonnegative orthant for the concrete second-order solution
`(secondExampleSolX, secondExampleSolY)`: for every `t ≥ 0`, both concentrations stay nonnegative,
obtained directly from `ODE.MassActionNetwork.nonneg_along_trajectory_of_hasDerivAt` on
`secondExampleNetwork`. -/
theorem secondExampleSol_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ secondExampleSolX t ∧ 0 ≤ secondExampleSolY t := by
  let γ : ℝ → Fin 2 → ℝ := fun s ↦ ![secondExampleSolX s, secondExampleSolY s]
  have hderiv : ∀ s : ℝ, HasDerivAt γ (secondExampleNetwork.massActionDrift (γ s)) s := by
    intro s; rw [hasDerivAt_pi]; intro i
    have hxy := hasDerivAt_secondExampleSolX_Y s
    change HasDerivAt (fun r ↦ ![secondExampleSolX r, secondExampleSolY r] i)
      (secondExampleNetwork.massActionDrift ![secondExampleSolX s, secondExampleSolY s] i) s
    rw [massActionDrift_secondExampleNetwork]
    fin_cases i
    · simpa using hxy.1
    · simpa using hxy.2
  have hcont : ContinuousOn γ (Set.Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
  have hinit : ∀ i : Fin 2, 0 ≤ γ 0 i := by intro i; fin_cases i <;> simp [γ]
  have hnn := secondExampleNetwork.nonneg_along_trajectory_of_hasDerivAt
    hasPosRates_secondExampleNetwork.hasNonnegRates hcont
    (fun s _ ↦ hderiv s) hinit t ⟨ht, le_rfl⟩
  exact ⟨by simpa [γ] using hnn 0, by simpa [γ] using hnn 1⟩

/-! ## Section 5.1.2: Perturbed Kinetic Family `(eq:epsilon)` -/

/-- First right-hand-side polynomial `1 - (1 + ε) x² - 2 x y + y²` of the perturbed system
`(eq:epsilon)`. -/
noncomputable def perturbedU (ε : ℝ) : MvPolynomial (Fin 2) ℝ :=
  1 - C (1 + ε) * X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2

/-- Definitional unfolding of `perturbedU`. -/
theorem perturbedU_def (ε : ℝ) :
    perturbedU ε = 1 - C (1 + ε) * X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2 := by rfl

/-- Evaluation of `perturbedU ε` at `(x, y)`. -/
@[simp]
theorem eval_perturbedU (ε x y : ℝ) :
    MvPolynomial.eval ![x, y] (perturbedU ε) = 1 - (1 + ε) * x ^ 2 - 2 * x * y + y ^ 2 := by
  simp [perturbedU_def]

/-- Second right-hand-side polynomial `1 + x² - 2 x y - y²` of the perturbed system
`(eq:epsilon)`. -/
noncomputable def perturbedV : MvPolynomial (Fin 2) ℝ :=
  1 + X 0 ^ 2 - 2 * X 0 * X 1 - X 1 ^ 2

/-- Definitional unfolding of `perturbedV`. -/
theorem perturbedV_def : perturbedV = 1 + X 0 ^ 2 - 2 * X 0 * X 1 - X 1 ^ 2 := by rfl

/-- Evaluation of `perturbedV` at `(x, y)`. -/
@[simp]
theorem eval_perturbedV (x y : ℝ) :
    MvPolynomial.eval ![x, y] perturbedV = 1 + x ^ 2 - 2 * x * y - y ^ 2 := by
  simp [perturbedV_def]

private lemma pderiv_two (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
  rw [← map_ofNat C 2, pderiv_C]

/-- The perturbed system `(eq:epsilon)` satisfies the two-variable Cauchy--Riemann condition if
and only if `ε = 0`. -/
theorem satisfiesCauchyRiemann2_perturbed_iff (ε : ℝ) :
    SatisfiesCauchyRiemann2 (perturbedU ε) perturbedV ↔ ε = 0 := by
  rw [satisfiesCauchyRiemann2_iff, perturbedU_def, perturbedV_def]
  have hp0u : pderiv 0 (1 - C (1 + ε) * X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) = -2 * C (1 + ε) * X 0 - 2 * X 1 := by
    simp only [map_add, map_sub, pderiv_one, pderiv_C, pderiv_mul, pderiv_two, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_ofNat]
    ring
  have hp1u : pderiv 1 (1 - C (1 + ε) * X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) = -2 * X 0 + 2 * X 1 := by
    simp only [map_add, map_sub, pderiv_one, pderiv_C, pderiv_mul, pderiv_two, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.cast_ofNat]
    ring
  have hp0v : pderiv 0 (1 + X 0 ^ 2 - 2 * X 0 * X 1 - X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) = 2 * X 0 - 2 * X 1 := by
    simp only [map_add, map_sub, pderiv_one, pderiv_mul, pderiv_two, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_ofNat]
    ring
  have hp1v : pderiv 1 (1 + X 0 ^ 2 - 2 * X 0 * X 1 - X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ) = -2 * X 0 - 2 * X 1 := by
    simp only [map_add, map_sub, pderiv_one, pderiv_mul, pderiv_two, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.cast_ofNat]
    ring
  rw [hp0u, hp1u, hp0v, hp1v]
  constructor
  · rintro ⟨h1, _⟩
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)) h1
    simp only [map_sub, map_mul, map_neg, map_ofNat, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero] at hev
    linarith
  · rintro rfl
    refine ⟨?_, by ring⟩
    simp only [add_zero, map_one, mul_one]

private def perturbedNegCols : Fin 6 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (2, 0), (1, 1), (0, 2), (2, 1)]
private def perturbedPosCols : Fin 6 → ℕ × ℕ :=
  ![(0, 0), (3, 0), (2, 0), (1, 1), (0, 2), (2, 1)]
private def perturbedSrc : Fin 5 → Fin 6 := ![0, 3, 4, 2, 2]
private def perturbedTgt : Fin 5 → Fin 6 := ![3, 0, 3, 5, 1]

private def perturbedNegBranchNetwork (ε : ℝ) :
    ODE.MassActionNetwork (Fin 2) (Fin 6) (Fin 5) ℝ where
  complexMatrix := complexMatrixFromCols perturbedNegCols
  sourceComplex := perturbedSrc
  targetComplex := perturbedTgt
  rate := ![1, 2, 1, 1, 1 + ε]

private def perturbedPosBranchNetwork (ε : ℝ) :
    ODE.MassActionNetwork (Fin 2) (Fin 6) (Fin 5) ℝ where
  complexMatrix := complexMatrixFromCols perturbedPosCols
  sourceComplex := perturbedSrc
  targetComplex := perturbedTgt
  rate := ![1, 2, 1, 1, -(1 + ε)]

private lemma perturbed_isLoopless : ∀ j : Fin 5, perturbedSrc j ≠ perturbedTgt j := by decide

private lemma massActionDriftPoly_perturbedNegBranchNetwork (ε : ℝ) :
    (perturbedNegBranchNetwork ε).massActionDriftPoly = ![perturbedU ε, perturbedV] := by
  funext i; rw [massActionDriftPoly_fin2]; fin_cases i <;>
    simp [perturbedNegBranchNetwork, complexMatrixFromCols, perturbedNegCols, perturbedSrc,
      perturbedTgt, perturbedU_def, perturbedV_def, Fin.sum_univ_five, map_ofNat] <;> ring

private lemma massActionDriftPoly_perturbedPosBranchNetwork (ε : ℝ) :
    (perturbedPosBranchNetwork ε).massActionDriftPoly = ![perturbedU ε, perturbedV] := by
  funext i; rw [massActionDriftPoly_fin2]; fin_cases i <;>
    simp [perturbedPosBranchNetwork, complexMatrixFromCols, perturbedPosCols, perturbedSrc,
      perturbedTgt, perturbedU_def, perturbedV_def, Fin.sum_univ_five, map_ofNat] <;> ring

private lemma massActionDrift_of_perturbedPoly {M : ODE.MassActionNetwork (Fin 2) (Fin 6) (Fin 5) ℝ}
    {ε : ℝ} (hpoly : M.massActionDriftPoly = ![perturbedU ε, perturbedV]) (x y : ℝ) :
    M.massActionDrift ![x, y] =
      ![1 - (1 + ε) * x ^ 2 - 2 * x * y + y ^ 2, 1 + x ^ 2 - 2 * x * y - y ^ 2] := by
  rw [← ODE.MassActionNetwork.eval_massActionDriftPoly, hpoly]
  ext i; fin_cases i <;> simp

/-- For every real perturbation `ε ∈ ℝ`, the system `(eq:epsilon)` is realized by an explicit
loopless mass-action network on 6 distinct complexes and 5 reactions with nonnegative rate
constants (using `2X →[1+ε] X` when `0 ≤ 1 + ε` and `2X →[-(1+ε)] 3X` when `1 + ε < 0`). -/
theorem exists_massActionNetwork_perturbed (ε : ℝ) :
    ∃ M : ODE.MassActionNetwork (Fin 2) (Fin 6) (Fin 5) ℝ,
      M.HasDistinctComplexes ∧ M.IsLoopless ∧ M.HasNonnegRates ∧
        M.massActionDriftPoly = ![perturbedU ε, perturbedV] ∧
        ∀ x y : ℝ, M.massActionDrift ![x, y] =
          ![1 - (1 + ε) * x ^ 2 - 2 * x * y + y ^ 2, 1 + x ^ 2 - 2 * x * y - y ^ 2] := by
  rcases le_or_gt 0 (1 + ε) with hε | hε
  · refine ⟨perturbedNegBranchNetwork ε, hasDistinctComplexes_of_cols _ rfl (by decide),
      perturbed_isLoopless, ?_, massActionDriftPoly_perturbedNegBranchNetwork ε,
      massActionDrift_of_perturbedPoly (massActionDriftPoly_perturbedNegBranchNetwork ε)⟩
    intro j; fin_cases j <;> simp [perturbedNegBranchNetwork, hε]
  · refine ⟨perturbedPosBranchNetwork ε, hasDistinctComplexes_of_cols _ rfl (by decide),
      perturbed_isLoopless, ?_, massActionDriftPoly_perturbedPosBranchNetwork ε,
      massActionDrift_of_perturbedPoly (massActionDriftPoly_perturbedPosBranchNetwork ε)⟩
    intro j; fin_cases j <;> simp [perturbedPosBranchNetwork]; linarith

/-- For every real parameter `ε ∈ ℝ`, the perturbed vector field `(eq:epsilon)` is kinetic (has no
negative cross-effects). -/
theorem hasNoNegativeCrossEffect_perturbed (ε : ℝ) :
    HasNoNegativeCrossEffect ![perturbedU ε, perturbedV] := by
  obtain ⟨M, _, _, hrate, hpoly, _⟩ := exists_massActionNetwork_perturbed ε
  rw [← hpoly]
  exact hasNoNegativeCrossEffect_massActionDriftPoly M hrate

end Papers.arxiv_2402_09842
