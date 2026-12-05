module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonglun Cao, "On Hamiltonian Structures of
   Partial Difference Equations", arXiv:2404.02055 (v1), https://arxiv.org/abs/2404.02055.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2404_02055.ShiftOperators
public import Papers.arxiv_2404_02055.DifferenceHamiltonian
public import Papers.arxiv_2404_02055.HirotaMiwa

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `(2, 1, 0)`-Reduction of the Hirota–Miwa Equation and Tri-Hamiltonian Structure

This module formalizes Example 5.2 (`main2.tex:1108-1322`) of Zhonglun Cao, *On Hamiltonian
Structures of Partial Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms:
the 3D quiver `red210Quiver3D` on `-2 ≤ l - 2m + 2n ≤ 2` satisfying Principles 1 and 2, its
`(2, 1, 0)`-reduction to `\eqref{equ:reduction210}` and 1D quiver `red210Matrix`, the odd
piecewise-linear function `red210PiecewiseF`, the full classification of log-canonical Hamiltonian
structures parameterized by `(a₀, b₀, q)` with `q(-k) = -q(k)`, and the resulting tri-Hamiltonian
structure.

## Main declarations

* `Papers.«arxiv-2404.02055».red210Quiver3D`,
  `Papers.«arxiv-2404.02055».red210Quiver3D_isPeriodicSlabQuiver`: 3D slab quiver on
  `-2 ≤ l - 2m + 2n ≤ 2` (`main2.tex:1110-1228`).
* `Papers.«arxiv-2404.02055».reduce210Hom`, `Papers.«arxiv-2404.02055».red210Eq`,
  `Papers.«arxiv-2404.02055».red210System`,
  `Papers.«arxiv-2404.02055».reduce210Hom_hirotaMiwaEq`: `(2, 1, 0)`-reduction sending the
  Hirota–Miwa equation to `\eqref{equ:reduction210}`.
* `Papers.«arxiv-2404.02055».red210Matrix`,
  `Papers.«arxiv-2404.02055».red210Quiver3D_reduce210_eq_red210Matrix`,
  `Papers.«arxiv-2404.02055».red210Matrix_mul_eq_zero_iff`,
  `Papers.«arxiv-2404.02055».red210Matrix_no_left_inverse`: reduced 2D/1D exchange matrix, exact
  equivalence with `main2.tex:1288-1292`, and unconditional non-existence of a left inverse.
* `Papers.«arxiv-2404.02055».red210PiecewiseF`, `Papers.«arxiv-2404.02055».red210PoissonCoeff`,
  `Papers.«arxiv-2404.02055».isHamiltonianStructure2D_red210_iff`,
  `Papers.«arxiv-2404.02055».isTrihamiltonianStructure2D_red210`: full classification and
  tri-Hamiltonian structure for `\eqref{equ:reduction210}` (`main2.tex:1309-1322`).

## Source correspondence

* 3D quiver (`main2.tex:1108-1228`): `red210Quiver3D`, `red210Quiver3D_isPeriodicSlabQuiver`.
  Note on source TikZ (`main2.tex:1112-1227`): line 1152 duplicates `(0, 0, 0) → (0, 0, 1)` (already
  at line 1132), and line 1184 draws `(3, 0, -1) → (2, 1, -1)` reversed relative to the slab
  pattern `(2, 1, -1) → (3, 0, -1)`.
* `(2, 1, 0)`-reduction (`main2.tex:1230-1306`): `reduce210Hom`, `red210Eq`,
  `red210Quiver3D_reduce210_eq_red210Matrix`, `red210Matrix_mul_eq_zero_iff`,
  `red210PoissonCoeff_pullback_L1298`, `red210PoissonCoeff_pullback_L1299`,
  `red210PoissonCoeff_pullback_L1300`. Note on source TikZ (`main2.tex:1234-1274`): line 1251
  duplicates `(2, 0) → (2, 1)` (already at line 1240), and `main2.tex:1288-1291` negate columns
  `5k, ..., 5k + 3` of `red210Matrix`.
* General Hamiltonian structure and tri-Hamiltonian theorem (`main2.tex:1309-1322`):
  `red210PiecewiseF`, `red210PoissonCoeff`, `isHamiltonianStructure2D_red210_iff`,
  `isTrihamiltonianStructure2D_red210`. Note: `main2.tex:1316` writes `\ref{equ:reduction111}`
  where `\ref{equ:reduction210}` is meant.
-/

public section

namespace Papers.arxiv_2404_02055

section Reduction210Quiver3D

/-- Directed arrow rule for the 3D `(2, 1, 0)` quiver (`main2.tex:1111-1228`) on the slab
`-2 ≤ l - 2m + 2n ≤ 2`. -/
def red210Quiver3DRule (s : ℤ) (d : ℤ × ℤ × ℤ) : ℤ :=
  if s = -2 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
  else if s = -1 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
  else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
  else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, 0) ∨ d = (1, 0, -1) then 1 else 0
  else if s = 2 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
  else 0

theorem red210Quiver3DRule_def (s : ℤ) (d : ℤ × ℤ × ℤ) :
    red210Quiver3DRule s d =
      if s = -2 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
      else if s = -1 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
      else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
      else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, 0) ∨ d = (1, 0, -1) then 1 else 0
      else if s = 2 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
      else 0 := by rfl

private theorem red210Quiver3DRule_bd (s : ℤ) (d : ℤ × ℤ × ℤ)
    (hd : ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧ (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1))) :
    red210Quiver3DRule s d = 0 := by
  rw [red210Quiver3DRule_def]
  split_ifs <;> try rfl
  all_goals exfalso; apply hd; rcases ‹_› with h | h <;>
    first | (rcases h with h | h <;> simp [h]) | simp [h]

/-- Linear slab level `l - 2m + 2n` for `red210Quiver3D`. -/
def red210Quiver3DFn (u : ℤ × ℤ × ℤ) : ℤ := slabLevelFn (-2) 2 u

theorem red210Quiver3DFn_def (u : ℤ × ℤ × ℤ) : red210Quiver3DFn u = slabLevelFn (-2) 2 u := by rfl

@[simp]
theorem red210Quiver3DFn_apply (l m n : ℤ) : red210Quiver3DFn (l, m, n) = l - 2 * m + 2 * n := by
  rw [red210Quiver3DFn_def, slabLevelFn_apply]; ring

/-- 3D `(2, 1, 0)` Hirota–Miwa quiver (`main2.tex:1111-1228`) supported on
`-2 ≤ l - 2m + 2n ≤ 2`. -/
def red210Quiver3D : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ :=
  slabQuiverOf red210Quiver3DRule (-2) 2 (-2) 2

theorem red210Quiver3D_def : red210Quiver3D = slabQuiverOf red210Quiver3DRule (-2) 2 (-2) 2 := by
  rfl

theorem red210Quiver3D_skew : IsSkewSymmetricMatrix red210Quiver3D :=
  slabQuiverOf_skew red210Quiver3DRule (-2) 2 (-2) 2

theorem red210Quiver3D_locallyFinite : IsLocallyFiniteMatrix red210Quiver3D :=
  slabQuiverOf_locallyFinite red210Quiver3DRule (-2) 2 (-2) 2 red210Quiver3DRule_bd

/-- Both Principle 1 (`HasPrinciple1Forward` on `l - 2m + 2n = -2`) and Principle 2 periodicity
hold for `red210Quiver3D`. -/
theorem red210Quiver3D_isPeriodicSlabQuiver :
    IsPeriodicSlabQuiver red210Quiver3D red210Quiver3DFn (-2) 2 := by
  refine slabQuiverOf_isPeriodicSlabQuiver red210Quiver3DRule (-2) 2 (-2) 2
    (by decide) (by decide) (by decide) red210Quiver3DRule_bd (by decide) (by decide) (by decide)

end Reduction210Quiver3D

section Reduction210Map

/-- `(2, 1, 0)`-reduction algebra homomorphism sending `τ(l, m, n)` to `σ(l - 2m + 2, n)`
(`main2.tex:1281`). -/
noncomputable def reduce210Hom : MvPolynomial (ℤ × ℤ × ℤ) ℚ →ₐ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  MvPolynomial.rename fun u ↦ (u.1 - 2 * u.2.1 + 2, u.2.2)

theorem reduce210Hom_def :
    reduce210Hom =
      MvPolynomial.rename (R := ℚ) fun u : ℤ × ℤ × ℤ ↦ (u.1 - 2 * u.2.1 + 2, u.2.2) := by
  rfl

@[simp]
theorem reduce210Hom_X (l m n : ℤ) :
    reduce210Hom (MvPolynomial.X (l, m, n)) = MvPolynomial.X (l - 2 * m + 2, n) := by
  rw [reduce210Hom_def, MvPolynomial.rename_X]

/-- Cleared-denominator `(2, 1, 0)`-reduced difference equation `\eqref{equ:reduction210}`
(`main2.tex:1281`): `σ_{l+3}^{n+1} σ_l^n - σ_{l+1}^n σ_{l+2}^{n+1} - σ_l^{n+1} σ_{l+3}^n`. -/
noncomputable def red210Eq : MvPolynomial (ℤ × ℤ) ℚ :=
  MvPolynomial.X (3, 1) * MvPolynomial.X (0, 0) -
    MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (3, 0)

theorem red210Eq_def :
    red210Eq =
      MvPolynomial.X (3, 1) * MvPolynomial.X (0, 0) -
        MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (3, 0) := by rfl

theorem shift2DAlgEquiv_red210Eq (l n : ℤ) :
    shift2DAlgEquiv ℚ l n red210Eq =
      MvPolynomial.X (l + 3, n + 1) * MvPolynomial.X (l, n) -
        MvPolynomial.X (l + 1, n) * MvPolynomial.X (l + 2, n + 1) -
        MvPolynomial.X (l, n + 1) * MvPolynomial.X (l + 3, n) := by
  rw [red210Eq_def]
  simp only [map_sub, map_mul, shift2DAlgEquiv_X, zero_add]
  have h1 : (3 : ℤ) + l = l + 3 := add_comm 3 l
  have h2 : (1 : ℤ) + n = n + 1 := add_comm 1 n
  have h3 : (1 : ℤ) + l = l + 1 := add_comm 1 l
  have h4 : (2 : ℤ) + l = l + 2 := add_comm 2 l
  rw [h1, h2, h3, h4]

/-- Single-equation 2D difference system for `\eqref{equ:reduction210}`. -/
noncomputable def red210System : Unit → MvPolynomial (ℤ × ℤ) ℚ :=
  fun _ ↦ red210Eq

@[simp]
theorem red210System_apply (u : Unit) : red210System u = red210Eq := by rfl

/-- The `(2, 1, 0)`-reduction sends `hirotaMiwaEq` to `red210Eq` (`main2.tex:1281`). -/
theorem reduce210Hom_hirotaMiwaEq : reduce210Hom hirotaMiwaEq = red210Eq := by
  rw [hirotaMiwaEq_def, red210Eq_def]
  simp only [map_sub, map_mul, reduce210Hom_X]
  norm_num; ring

/-- Shifted version: `reduce210Hom` sends any translate of `hirotaMiwaEq` to the corresponding
translate of `red210Eq`. -/
theorem reduce210Hom_shift3D_hirotaMiwaEq (l m n : ℤ) :
    reduce210Hom (shift3DAlgEquiv ℚ l m n hirotaMiwaEq) =
      shift2DAlgEquiv ℚ (l - 2 * m) n red210Eq := by
  rw [shift3DAlgEquiv_hirotaMiwaEq, shift2DAlgEquiv_red210Eq]
  simp only [map_sub, map_mul, reduce210Hom_X]
  have e1 : l - 2 * (m + 1) + 2 = l - 2 * m := by ring
  have e2 : l + 1 - 2 * m + 2 = l - 2 * m + 3 := by ring
  have e3 : l - 2 * m + 2 = l - 2 * m + 2 := rfl
  have e4 : l + 1 - 2 * (m + 1) + 2 = l - 2 * m + 1 := by ring
  rw [e1, e2, e4]
  ring

/-- `(2, 1, 0)`-reduction of a 3D exchange matrix at slice `m₀`, matching
`∑ᶠ t : ℤ, B (u.1, m₀, u.2) (v.1 + 2 * t, m₀ + t, v.2)` for unit-step slab quivers. -/
def red210Reduce (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (m₀ : ℤ) (u v : ℤ × ℤ) : ℤ :=
  ∑ t ∈ Finset.Icc (-5 : ℤ) 5, B (u.1, m₀, u.2) (v.1 + 2 * t, m₀ + t, v.2)

theorem red210Reduce_def (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (m₀ : ℤ) (u v : ℤ × ℤ) :
    red210Reduce B m₀ u v =
      ∑ t ∈ Finset.Icc (-5 : ℤ) 5, B (u.1, m₀, u.2) (v.1 + 2 * t, m₀ + t, v.2) := by rfl

theorem red210Reduce_eq_finsum (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0) (m₀ : ℤ) (u v : ℤ × ℤ) :
    red210Reduce (slabQuiverOf rule c₂ c₃ sMin sMax) m₀ u v =
      ∑ᶠ t : ℤ, slabQuiverOf rule c₂ c₃ sMin sMax (u.1, m₀, u.2) (v.1 + 2 * t, m₀ + t, v.2) := by
  rw [red210Reduce_def]; symm
  refine finsum_eq_sum_of_support_subset _ fun t ht ↦ ?_
  rw [Function.mem_support] at ht; by_contra hmem
  simp only [Finset.coe_Icc, Set.mem_Icc, not_and, not_le] at hmem
  exact ht (slabQuiverOf_eq_zero_of_large rule c₂ c₃ sMin sMax hbd _ _ (by dsimp only; omega))

/-- Bijection `x_{5k+r} ↦ σ_{2k + r}^{-k}` (`0 ≤ r < 5`) onto the strip `0 ≤ l + 2n ≤ 4`. -/
def red210ToLattice (i : ℤ) : ℤ × ℤ := (2 * (i / 5) + i % 5, -(i / 5))

theorem red210ToLattice_def (i : ℤ) :
    red210ToLattice i = (2 * (i / 5) + i % 5, -(i / 5)) := by rfl

/-- Inverse map `(l, n) ↦ l - 3 * n` from the strip `0 ≤ l + 2n ≤ 4` to `ℤ`. -/
def red210FromLattice (u : ℤ × ℤ) : ℤ := u.1 - 3 * u.2

theorem red210FromLattice_def (u : ℤ × ℤ) : red210FromLattice u = u.1 - 3 * u.2 := by rfl

theorem red210ToLattice_mem_strip (i : ℤ) :
    0 ≤ (red210ToLattice i).1 + 2 * (red210ToLattice i).2 ∧
      (red210ToLattice i).1 + 2 * (red210ToLattice i).2 ≤ 4 := by
  rw [red210ToLattice_def]; omega

theorem red210FromLattice_red210ToLattice (i : ℤ) :
    red210FromLattice (red210ToLattice i) = i := by
  rw [red210FromLattice_def, red210ToLattice_def]; omega

theorem red210ToLattice_red210FromLattice {u : ℤ × ℤ} (h0 : 0 ≤ u.1 + 2 * u.2)
    (h4 : u.1 + 2 * u.2 ≤ 4) :
    red210ToLattice (red210FromLattice u) = u := by
  rw [red210ToLattice_def, red210FromLattice_def]
  ext <;> dsimp only <;> omega

theorem red210ToLattice_injective : Function.Injective red210ToLattice :=
  Function.LeftInverse.injective red210FromLattice_red210ToLattice

/-- Exchange matrix `B` of the 1D reduced `(2, 1, 0)` quiver (`main2.tex:1233-1293`). -/
def red210Matrix : Matrix ℤ ℤ ℤ := fun i j ↦
  let d := j - i
  if i % 5 = 0 then if d = -3 ∨ d = 3 then 1 else if d = -1 ∨ d = 1 then -1 else 0
  else if i % 5 = 1 then
    if d = -3 ∨ d = -1 ∨ d = 3 then 1 else if d = -4 ∨ d = 1 ∨ d = 2 then -1 else 0
  else if i % 5 = 2 then
    if d = -3 ∨ d = -1 ∨ d = 4 then 1 else if d = -4 ∨ d = 1 ∨ d = 3 then -1 else 0
  else if i % 5 = 3 then
    if d = -2 ∨ d = -1 ∨ d = 4 then 1 else if d = -3 ∨ d = 1 ∨ d = 3 then -1 else 0
  else if d = -1 ∨ d = 1 then 1 else if d = -3 ∨ d = 3 then -1 else 0

theorem red210Matrix_def (i j : ℤ) :
    red210Matrix i j =
      let d := j - i
      if i % 5 = 0 then if d = -3 ∨ d = 3 then 1 else if d = -1 ∨ d = 1 then -1 else 0
      else if i % 5 = 1 then
        if d = -3 ∨ d = -1 ∨ d = 3 then 1 else if d = -4 ∨ d = 1 ∨ d = 2 then -1 else 0
      else if i % 5 = 2 then
        if d = -3 ∨ d = -1 ∨ d = 4 then 1 else if d = -4 ∨ d = 1 ∨ d = 3 then -1 else 0
      else if i % 5 = 3 then
        if d = -2 ∨ d = -1 ∨ d = 4 then 1 else if d = -3 ∨ d = 1 ∨ d = 3 then -1 else 0
      else if d = -1 ∨ d = 1 then 1 else if d = -3 ∨ d = 3 then -1 else 0 := by rfl

theorem red210Matrix_eq_zero_of_large {i j : ℤ} (h : 4 < |j - i|) : red210Matrix i j = 0 := by
  rw [lt_abs] at h
  rw [red210Matrix_def]; dsimp only; split_ifs <;> omega

theorem red210Matrix_skew : IsSkewSymmetricMatrix red210Matrix := by
  rw [isSkewSymmetricMatrix_iff]
  intro i j
  by_cases hoff : -4 ≤ j - i ∧ j - i ≤ 4
  · have hrb : 0 ≤ i % 5 ∧ i % 5 ≤ 4 := by omega
    set r : ℤ := i % 5
    set off : ℤ := j - i
    have hr_eq : i % 5 = r := rfl
    have hoff_eq : j - i = off := rfl
    have hjmod : j % 5 = (r + off) % 5 := by omega
    have hji : i - j = -off := by ring
    rw [red210Matrix_def, red210Matrix_def]
    simp only [hr_eq, hoff_eq, hjmod, hji]
    have hfin : ∀ r' ∈ Finset.Icc (0 : ℤ) 4, ∀ off' ∈ Finset.Icc (-4 : ℤ) 4,
        (if r' = 0 then if off' = -3 ∨ off' = 3 then 1 else if off' = -1 ∨ off' = 1 then -1 else 0
          else if r' = 1 then
            if off' = -3 ∨ off' = -1 ∨ off' = 3 then 1
            else if off' = -4 ∨ off' = 1 ∨ off' = 2 then -1 else 0
          else if r' = 2 then
            if off' = -3 ∨ off' = -1 ∨ off' = 4 then 1
            else if off' = -4 ∨ off' = 1 ∨ off' = 3 then -1 else 0
          else if r' = 3 then
            if off' = -2 ∨ off' = -1 ∨ off' = 4 then 1
            else if off' = -3 ∨ off' = 1 ∨ off' = 3 then -1 else 0
          else if off' = -1 ∨ off' = 1 then 1 else if off' = -3 ∨ off' = 3 then -1 else 0) =
        -(if (r' + off') % 5 = 0 then
            if -off' = -3 ∨ -off' = 3 then 1 else if -off' = -1 ∨ -off' = 1 then -1 else 0
          else if (r' + off') % 5 = 1 then
            if -off' = -3 ∨ -off' = -1 ∨ -off' = 3 then 1
            else if -off' = -4 ∨ -off' = 1 ∨ -off' = 2 then -1 else 0
          else if (r' + off') % 5 = 2 then
            if -off' = -3 ∨ -off' = -1 ∨ -off' = 4 then 1
            else if -off' = -4 ∨ -off' = 1 ∨ -off' = 3 then -1 else 0
          else if (r' + off') % 5 = 3 then
            if -off' = -2 ∨ -off' = -1 ∨ -off' = 4 then 1
            else if -off' = -3 ∨ -off' = 1 ∨ -off' = 3 then -1 else 0
          else if -off' = -1 ∨ -off' = 1 then 1
          else if -off' = -3 ∨ -off' = 3 then -1 else 0) := by decide
    exact hfin r (Finset.mem_Icc.mpr hrb) off (Finset.mem_Icc.mpr hoff)
  · have h1 : red210Matrix i j = 0 := red210Matrix_eq_zero_of_large (lt_abs.mpr (by omega))
    have h2 : red210Matrix j i = 0 := red210Matrix_eq_zero_of_large (lt_abs.mpr (by omega))
    rw [h1, h2, neg_zero]

theorem red210Matrix_locallyFinite : IsLocallyFiniteMatrix red210Matrix := by
  refine isLocallyFiniteMatrix_of_skew red210Matrix_skew fun j ↦ ?_
  refine (Finset.Icc (j - 4) (j + 4)).finite_toSet.subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq] at hi
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  exact hi (red210Matrix_eq_zero_of_large (lt_abs.mpr (by omega)))

/-- The `(2, 1, 0)`-reduction of `red210Quiver3D` at `m₀ = 1` reproduces `red210Matrix`
(`main2.tex:1233-1293`) identically. -/
theorem red210Quiver3D_reduce210_eq_red210Matrix (i j : ℤ) :
    red210Reduce red210Quiver3D 1 (red210ToLattice i) (red210ToLattice j) = red210Matrix i j := by
  have hr_bd : 0 ≤ i % 5 ∧ i % 5 ≤ 4 := by omega
  by_cases hoff : -6 ≤ j - i ∧ j - i ≤ 6
  · set r : ℤ := i % 5
    set off : ℤ := j - i
    have hr_eq : i % 5 = r := rfl
    have hoff_eq : j - i = off := rfl
    have hjdiv : j / 5 = i / 5 + (r + off) / 5 := by omega
    have hjmod : j % 5 = (r + off) % 5 := by omega
    rw [red210Reduce_def, red210Matrix_def]
    simp only [red210Quiver3D_def, slabQuiverOf_apply, red210ToLattice_def, slabLevelFn_apply,
      hjdiv, hjmod, hr_eq, hoff_eq]
    have hs : (2 * (i / 5) + r) + -2 * 1 + 2 * -(i / 5) = r - 2 := by ring
    have hd1 : ∀ t : ℤ, (2 * (i / 5 + (r + off) / 5) + (r + off) % 5 + 2 * t) -
        (2 * (i / 5) + r) = 2 * ((r + off) / 5) + (r + off) % 5 - r + 2 * t := fun t ↦ by ring
    have hd2 : ∀ t : ℤ, 1 + t - 1 = t := fun t ↦ by ring
    have hd3 : -(i / 5 + (r + off) / 5) - -(i / 5) = -((r + off) / 5) := by ring
    simp_rw [hs, hd1, hd2, hd3]
    have hfin : ∀ r' ∈ Finset.Icc (0 : ℤ) 4, ∀ off' ∈ Finset.Icc (-6 : ℤ) 6,
        (∑ t ∈ Finset.Icc (-5 : ℤ) 5, slabMatrixFormula red210Quiver3DRule (-2) 2 (-2) 2 (r' - 2)
          (2 * ((r' + off') / 5) + (r' + off') % 5 - r' + 2 * t, t, -((r' + off') / 5))) =
        if r' = 0 then if off' = -3 ∨ off' = 3 then 1 else if off' = -1 ∨ off' = 1 then -1 else 0
        else if r' = 1 then
          if off' = -3 ∨ off' = -1 ∨ off' = 3 then 1
          else if off' = -4 ∨ off' = 1 ∨ off' = 2 then -1 else 0
        else if r' = 2 then
          if off' = -3 ∨ off' = -1 ∨ off' = 4 then 1
          else if off' = -4 ∨ off' = 1 ∨ off' = 3 then -1 else 0
        else if r' = 3 then
          if off' = -2 ∨ off' = -1 ∨ off' = 4 then 1
          else if off' = -3 ∨ off' = 1 ∨ off' = 3 then -1 else 0
        else if off' = -1 ∨ off' = 1 then 1 else if off' = -3 ∨ off' = 3 then -1 else 0 := by
      decide
    exact hfin r (Finset.mem_Icc.mpr hr_bd) off (Finset.mem_Icc.mpr hoff)
  · rw [red210Reduce_def, red210Matrix_def]
    have hsum0 : (∑ t ∈ Finset.Icc (-5 : ℤ) 5,
        red210Quiver3D ((red210ToLattice i).1, 1, (red210ToLattice i).2)
          ((red210ToLattice j).1 + 2 * t, 1 + t, (red210ToLattice j).2)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ slabQuiverOf_eq_zero_of_large red210Quiver3DRule (-2) 2
        (-2) 2 red210Quiver3DRule_bd _ _ ?_
      rw [red210ToLattice_def, red210ToLattice_def]; dsimp only; omega
    rw [hsum0]; dsimp only; split_ifs <;> omega

private theorem red210Matrix_col_eq_finsum {R : Type*} [CommRing R] (f : ℤ → R) (j : ℤ) :
    (∑ᶠ m : ℤ, f m * (red210Matrix m j : R)) =
      ∑ m ∈ Finset.Icc (j - 4) (j + 4), f m * (red210Matrix m j : R) := by
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  rw [Function.mem_support] at hm
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnot
  have h0 : red210Matrix m j = 0 := red210Matrix_eq_zero_of_large (lt_abs.mpr (by omega))
  simp [h0] at hm

private theorem sum_Icc_neg4_4 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    (∑ x ∈ Finset.Icc (-4 : ℤ) 4, f x) =
      f (-4) + (f (-3) + (f (-2) + (f (-1) + (f 0 +
        (f 1 + (f 2 + (f 3 + f 4))))))) := by
  have hs : Finset.Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  rw [hs]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

/-- Exact equivalence between `P * red210Matrix = 0` and the five-equation system at
`main2.tex:1288-1292` (columns `5k, ..., 5k + 3` negate `L1288-1291`, and column `5k + 4` matches
`L1292`). -/
theorem red210Matrix_mul_eq_zero_iff (P : Matrix ℤ ℤ ℚ) :
    (∀ i j : ℤ, (∑ᶠ m : ℤ, P i m * (red210Matrix m j : ℚ)) = 0) ↔
      (∀ i k : ℤ,
        P i (5 * k - 3) - P i (5 * k - 1) - P i (5 * k + 1) + P i (5 * k + 3) = 0 ∧
        -P i (5 * k - 3) + P i (5 * k - 2) + P i (5 * k) - P i (5 * k + 2) -
          P i (5 * k + 3) + P i (5 * k + 4) = 0 ∧
        -P i (5 * k - 2) + P i (5 * k - 1) + P i (5 * k + 1) - P i (5 * k + 3) -
          P i (5 * k + 5) + P i (5 * k + 6) = 0 ∧
        -P i (5 * k) + P i (5 * k + 1) + P i (5 * k + 2) - P i (5 * k + 4) -
          P i (5 * k + 6) + P i (5 * k + 7) = 0 ∧
        P i (5 * k + 1) - P i (5 * k + 3) - P i (5 * k + 5) + P i (5 * k + 7) = 0) := by
  have hcol : ∀ (i k : ℤ) (r : ℤ), 0 ≤ r → r < 5 →
      (∑ᶠ m : ℤ, P i m * (red210Matrix m (5 * k + r) : ℚ)) =
        if r = 0 then -(P i (5 * k - 3) - P i (5 * k - 1) - P i (5 * k + 1) + P i (5 * k + 3))
        else if r = 1 then
          -(-P i (5 * k - 3) + P i (5 * k - 2) + P i (5 * k) - P i (5 * k + 2) -
            P i (5 * k + 3) + P i (5 * k + 4))
        else if r = 2 then
          -(-P i (5 * k - 2) + P i (5 * k - 1) + P i (5 * k + 1) - P i (5 * k + 3) -
            P i (5 * k + 5) + P i (5 * k + 6))
        else if r = 3 then
          -(-P i (5 * k) + P i (5 * k + 1) + P i (5 * k + 2) - P i (5 * k + 4) -
            P i (5 * k + 6) + P i (5 * k + 7))
        else P i (5 * k + 1) - P i (5 * k + 3) - P i (5 * k + 5) + P i (5 * k + 7) := by
    intro i k r hr0 hr5
    rw [red210Matrix_col_eq_finsum]
    have hshift : ∑ m ∈ Finset.Icc (5 * k + r - 4) (5 * k + r + 4),
          P i m * (red210Matrix m (5 * k + r) : ℚ) =
        ∑ d ∈ Finset.Icc (-4 : ℤ) 4,
          P i (5 * k + r + d) * (red210Matrix (5 * k + r + d) (5 * k + r) : ℚ) := by
      refine Finset.sum_bij (fun m _ ↦ m - (5 * k + r)) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_)
        (fun d hd ↦ ⟨5 * k + r + d, ?_, by ring⟩) (fun m _ ↦ ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · omega
      · simp only [Finset.mem_Icc] at hd ⊢; omega
      · have heq : 5 * k + r + (m - (5 * k + r)) = m := by ring
        rw [heq]
    rw [hshift]
    have hmat : ∀ d ∈ Finset.Icc (-4 : ℤ) 4,
        red210Matrix (5 * k + r + d) (5 * k + r) =
          let s := (r + d) % 5
          if s = 0 then if -d = -3 ∨ -d = 3 then 1 else if -d = -1 ∨ -d = 1 then -1 else 0
          else if s = 1 then
            if -d = -3 ∨ -d = -1 ∨ -d = 3 then 1
            else if -d = -4 ∨ -d = 1 ∨ -d = 2 then -1 else 0
          else if s = 2 then
            if -d = -3 ∨ -d = -1 ∨ -d = 4 then 1
            else if -d = -4 ∨ -d = 1 ∨ -d = 3 then -1 else 0
          else if s = 3 then
            if -d = -2 ∨ -d = -1 ∨ -d = 4 then 1
            else if -d = -3 ∨ -d = 1 ∨ -d = 3 then -1 else 0
          else if -d = -1 ∨ -d = 1 then 1 else if -d = -3 ∨ -d = 3 then -1 else 0 := by
      intro d _
      rw [red210Matrix_def]
      have hm : (5 * k + r + d) % 5 = (r + d) % 5 := by omega
      have hdiff : (5 * k + r) - (5 * k + r + d) = -d := by ring
      rw [hm, hdiff]
    have hsum : ∑ d ∈ Finset.Icc (-4 : ℤ) 4,
          P i (5 * k + r + d) * (red210Matrix (5 * k + r + d) (5 * k + r) : ℚ) =
        ∑ d ∈ Finset.Icc (-4 : ℤ) 4, P i (5 * k + r + d) *
          ((let s := (r + d) % 5
            if s = 0 then if -d = -3 ∨ -d = 3 then 1 else if -d = -1 ∨ -d = 1 then -1 else 0
            else if s = 1 then
              if -d = -3 ∨ -d = -1 ∨ -d = 3 then 1
              else if -d = -4 ∨ -d = 1 ∨ -d = 2 then -1 else 0
            else if s = 2 then
              if -d = -3 ∨ -d = -1 ∨ -d = 4 then 1
              else if -d = -4 ∨ -d = 1 ∨ -d = 3 then -1 else 0
            else if s = 3 then
              if -d = -2 ∨ -d = -1 ∨ -d = 4 then 1
              else if -d = -3 ∨ -d = 1 ∨ -d = 3 then -1 else 0
            else if -d = -1 ∨ -d = 1 then 1
            else if -d = -3 ∨ -d = 3 then -1 else 0 : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [hmat d hd]
    rw [hsum, sum_Icc_neg4_4]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;>
    · norm_num; ring
  constructor
  · intro h i k
    have h0 := hcol i k 0 (by omega) (by omega)
    have h1 := hcol i k 1 (by omega) (by omega)
    have h2 := hcol i k 2 (by omega) (by omega)
    have h3 := hcol i k 3 (by omega) (by omega)
    have h4 := hcol i k 4 (by omega) (by omega)
    rw [h i (5 * k + 0)] at h0
    rw [h i (5 * k + 1)] at h1
    rw [h i (5 * k + 2)] at h2
    rw [h i (5 * k + 3)] at h3
    rw [h i (5 * k + 4)] at h4
    norm_num at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro h i j
    have hj : j = 5 * (j / 5) + j % 5 := by omega
    have hr0 : 0 ≤ j % 5 := by omega
    have hr5 : j % 5 < 5 := by omega
    rw [hj, hcol i (j / 5) (j % 5) hr0 hr5]
    rcases h i (j / 5) with ⟨e0, e1, e2, e3, e4⟩
    split_ifs <;> simp [e0, e1, e2, e3, e4]

/-- Unconditional non-existence of a left inverse of `red210Matrix`: the five columns
`0, 1, 2, 3, 4` sum to `0` (`∑ j ∈ Icc 0 4, red210Matrix k j = 0` for every `k : ℤ`), so
summing row `0` of `M * red210Matrix` over `0..4` yields `0 ≠ 1` for every `M : Matrix ℤ ℤ ℚ`. -/
theorem red210Matrix_no_left_inverse (M : Matrix ℤ ℤ ℚ) :
    ∃ i j : ℤ, (∑ᶠ k : ℤ, M i k * (red210Matrix k j : ℚ)) ≠ if i = j then 1 else 0 := by
  by_contra hnot
  push Not at hnot
  have hcol_sum : ∀ k : ℤ,
      (∑ j ∈ Finset.Icc (0 : ℤ) 4, (red210Matrix k j : ℚ)) = 0 := by
    intro k
    by_cases hk : -4 ≤ k ∧ k ≤ 8
    · have hfin : ∀ k' ∈ Finset.Icc (-4 : ℤ) 8,
          (∑ j ∈ Finset.Icc (0 : ℤ) 4, red210Matrix k' j) = 0 := by decide
      exact_mod_cast hfin k (Finset.mem_Icc.mpr hk)
    · have hz : ∀ j ∈ Finset.Icc (0 : ℤ) 4, (red210Matrix k j : ℚ) = 0 := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [red210Matrix_eq_zero_of_large (lt_abs.mpr (by omega)), Int.cast_zero]
      exact Finset.sum_eq_zero hz
  have h1 : (∑ j ∈ Finset.Icc (0 : ℤ) 4, ∑ᶠ k : ℤ, M 0 k * (red210Matrix k j : ℚ)) = 1 := by
    have heq : (∑ j ∈ Finset.Icc (0 : ℤ) 4, ∑ᶠ k : ℤ, M 0 k * (red210Matrix k j : ℚ)) =
        ∑ j ∈ Finset.Icc (0 : ℤ) 4, (if (0 : ℤ) = j then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ hnot 0 j
    rw [heq, Finset.sum_ite_eq]
    simp
  have h2 : (∑ j ∈ Finset.Icc (0 : ℤ) 4, ∑ᶠ k : ℤ, M 0 k * (red210Matrix k j : ℚ)) = 0 := by
    have hbox : ∀ j ∈ Finset.Icc (0 : ℤ) 4,
        (∑ᶠ k : ℤ, M 0 k * (red210Matrix k j : ℚ)) =
          ∑ k ∈ Finset.Icc (-4 : ℤ) 8, M 0 k * (red210Matrix k j : ℚ) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
      rw [Function.mem_support] at hk
      simp only [Finset.coe_Icc, Set.mem_Icc]
      by_contra hnotk
      have h0 : red210Matrix k j = 0 := red210Matrix_eq_zero_of_large (lt_abs.mpr (by omega))
      simp [h0] at hk
    rw [Finset.sum_congr rfl hbox, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, hcol_sum k, mul_zero]
  linarith

end Reduction210Map

section Reduction210HamiltonianClassification

/-- Unique integer `k = ⌊(n + 1) / 3⌋` such that `-1 ≤ n - 3k ≤ 1` (`main2.tex:1309`). -/
def red210PiecewiseK (n : ℤ) : ℤ := (n + 1) / 3

theorem red210PiecewiseK_def (n : ℤ) : red210PiecewiseK n = (n + 1) / 3 := by rfl

/-- Bounds `-1 ≤ n - 3 * red210PiecewiseK n ≤ 1` (`main2.tex:1309`). -/
theorem red210PiecewiseK_bounds (n : ℤ) :
    -1 ≤ n - 3 * red210PiecewiseK n ∧ n - 3 * red210PiecewiseK n ≤ 1 := by
  rw [red210PiecewiseK_def]; omega

/-- Uniqueness of `k = red210PiecewiseK n` satisfying `n - 3k ∈ {-1, 0, 1}` (`main2.tex:1309`). -/
theorem red210PiecewiseK_unique {n k : ℤ} (hlo : -1 ≤ n - 3 * k) (hhi : n - 3 * k ≤ 1) :
    k = red210PiecewiseK n := by
  rw [red210PiecewiseK_def]; omega

/-- Piecewise-linear odd map `f(n) = (n - 2k) * a₀ + k * b₀` where `k = red210PiecewiseK n`
(`main2.tex:1309-1313`). -/
def red210PiecewiseF (a₀ b₀ : ℚ) (n : ℤ) : ℚ :=
  let k : ℤ := red210PiecewiseK n
  ((n - 2 * k : ℤ) : ℚ) * a₀ + (k : ℚ) * b₀

theorem red210PiecewiseF_def (a₀ b₀ : ℚ) (n : ℤ) :
    red210PiecewiseF a₀ b₀ n =
      let k : ℤ := red210PiecewiseK n
      ((n - 2 * k : ℤ) : ℚ) * a₀ + (k : ℚ) * b₀ := by rfl

@[simp]
theorem red210PiecewiseF_neg (a₀ b₀ : ℚ) (n : ℤ) :
    red210PiecewiseF a₀ b₀ (-n) = -red210PiecewiseF a₀ b₀ n := by
  have hk : red210PiecewiseK (-n) = -red210PiecewiseK n := by
    simp only [red210PiecewiseK_def]; omega
  simp only [red210PiecewiseF_def, hk]
  push_cast; ring

@[simp]
theorem red210PiecewiseF_zero (a₀ b₀ : ℚ) : red210PiecewiseF a₀ b₀ 0 = 0 := by
  simp only [red210PiecewiseF_def]
  have hk : red210PiecewiseK 0 = 0 := by simp only [red210PiecewiseK_def]; omega
  rw [hk]; simp

@[simp]
theorem red210PiecewiseF_one (a₀ b₀ : ℚ) : red210PiecewiseF a₀ b₀ 1 = a₀ := by
  simp only [red210PiecewiseF_def]
  have hk : red210PiecewiseK 1 = 0 := by simp only [red210PiecewiseK_def]; omega
  rw [hk]; simp

@[simp]
theorem red210PiecewiseF_two (a₀ b₀ : ℚ) : red210PiecewiseF a₀ b₀ 2 = b₀ := by
  simp only [red210PiecewiseF_def]
  have hk : red210PiecewiseK 2 = 1 := by simp only [red210PiecewiseK_def]; omega
  rw [hk]; simp

@[simp]
theorem red210PiecewiseF_three (a₀ b₀ : ℚ) : red210PiecewiseF a₀ b₀ 3 = a₀ + b₀ := by
  simp only [red210PiecewiseF_def]
  have hk : red210PiecewiseK 3 = 1 := by simp only [red210PiecewiseK_def]; omega
  rw [hk]; push_cast; ring

theorem red210PiecewiseF_recurrence (a₀ b₀ : ℚ) (m : ℤ) :
    red210PiecewiseF a₀ b₀ m + red210PiecewiseF a₀ b₀ (m - 4) =
      red210PiecewiseF a₀ b₀ (m - 1) + red210PiecewiseF a₀ b₀ (m - 3) := by
  simp only [red210PiecewiseF_def]
  have hk : red210PiecewiseK m + red210PiecewiseK (m - 4) =
      red210PiecewiseK (m - 1) + red210PiecewiseK (m - 3) := by
    simp only [red210PiecewiseK_def]; omega
  push_cast
  have hq : (red210PiecewiseK m : ℚ) + (red210PiecewiseK (m - 4) : ℚ) =
      (red210PiecewiseK (m - 1) : ℚ) + (red210PiecewiseK (m - 3) : ℚ) := by
    exact_mod_cast hk
  linear_combination (b₀ - 2 * a₀) * hq

/-- General log-canonical Poisson coefficient matrix for `\eqref{equ:reduction210}`
(`main2.tex:1318-1321`): `q(n - n') + f(n' + l' - n - l)`. -/
def red210PoissonCoeff (a₀ b₀ : ℚ) (q : ℤ → ℚ) (u v : ℤ × ℤ) : ℚ :=
  q (u.2 - v.2) + red210PiecewiseF a₀ b₀ (v.2 + v.1 - u.2 - u.1)

theorem red210PoissonCoeff_def (a₀ b₀ : ℚ) (q : ℤ → ℚ) (u v : ℤ × ℤ) :
    red210PoissonCoeff a₀ b₀ q u v =
      q (u.2 - v.2) + red210PiecewiseF a₀ b₀ (v.2 + v.1 - u.2 - u.1) := by rfl

theorem red210PoissonCoeff_self (a₀ b₀ : ℚ) {q : ℤ → ℚ} (hq : ∀ k, q (-k) = -q k)
    (u : ℤ × ℤ) : red210PoissonCoeff a₀ b₀ q u u = 0 := by
  have hq0 : q 0 = 0 := by have h := hq 0; rw [neg_zero] at h; linarith
  rw [red210PoissonCoeff_def]
  have h1 : u.2 - u.2 = 0 := sub_self u.2
  have h2 : u.2 + u.1 - u.2 - u.1 = 0 := by ring
  rw [h1, h2, hq0, red210PiecewiseF_zero, add_zero]

theorem red210PoissonCoeff_skew (a₀ b₀ : ℚ) {q : ℤ → ℚ} (hq : ∀ k, q (-k) = -q k)
    (u v : ℤ × ℤ) : red210PoissonCoeff a₀ b₀ q u v = -red210PoissonCoeff a₀ b₀ q v u := by
  rw [red210PoissonCoeff_def, red210PoissonCoeff_def]
  have h1 : u.2 - v.2 = -(v.2 - u.2) := by ring
  have h2 : v.2 + v.1 - u.2 - u.1 = -(u.2 + u.1 - v.2 - v.1) := by ring
  rw [h1, h2, hq, red210PiecewiseF_neg]
  ring

theorem red210PoissonCoeff_traninvariant (a₀ b₀ : ℚ) (q : ℤ → ℚ) (dl dn : ℤ) (u v : ℤ × ℤ) :
    red210PoissonCoeff a₀ b₀ q (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) =
      red210PoissonCoeff a₀ b₀ q u v := by
  rw [red210PoissonCoeff_def, red210PoissonCoeff_def]
  have h1 : (u.2 + dn) - (v.2 + dn) = u.2 - v.2 := by ring
  have h2 : (v.2 + dn) + (v.1 + dl) - (u.2 + dn) - (u.1 + dl) = v.2 + v.1 - u.2 - u.1 := by ring
  rw [h1, h2]

theorem red210PoissonCoeff_pullback_L1298 (a₀ b₀ : ℚ) (q : ℤ → ℚ) {i k : ℤ}
    (hi : i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4) :
    let p := fun r s ↦ red210PoissonCoeff a₀ b₀ q (red210ToLattice r) (red210ToLattice s)
    p i (5 * k - 1) + p i (5 * k + 1) - p i (5 * k) = p (i - 1) (5 * k - 1) := by
  dsimp only
  simp only [red210PoissonCoeff_def, red210ToLattice_def]
  have hi_div : (i - 1) / 5 = i / 5 := by omega
  have hi_mod : (i - 1) % 5 = i % 5 - 1 := by omega
  have h1 : (5 * k - 1) / 5 = k - 1 := by omega
  have h1m : (5 * k - 1) % 5 = 4 := by omega
  have h2 : (5 * k + 1) / 5 = k := by omega
  have h2m : (5 * k + 1) % 5 = 1 := by omega
  have h3 : (5 * k) / 5 = k := by omega
  have h3m : (5 * k) % 5 = 0 := by omega
  rw [hi_div, hi_mod, h1, h1m, h2, h2m, h3, h3m]
  let m : ℤ := k + 4 - i / 5 - i % 5
  have he : -(k - 1) + (2 * (k - 1) + 4) - -(i / 5) - (2 * (i / 5) + i % 5) = m - 1 := by
    dsimp only [m]; ring
  have hf : -k + (2 * k + 1) - -(i / 5) - (2 * (i / 5) + i % 5) = m - 3 := by
    dsimp only [m]; ring
  have hg : -k + (2 * k + 0) - -(i / 5) - (2 * (i / 5) + i % 5) = m - 4 := by
    dsimp only [m]; ring
  have hh : -(k - 1) + (2 * (k - 1) + 4) - -(i / 5) - (2 * (i / 5) + (i % 5 - 1)) = m := by
    dsimp only [m]; ring
  have hrec := red210PiecewiseF_recurrence a₀ b₀ m
  rw [he, hf, hg, hh]
  have hqeq : -(i / 5) - -(k - 1) = k - 1 - i / 5 := by ring
  have hqeq2 : -(i / 5) - -k = k - i / 5 := by ring
  rw [hqeq, hqeq2]
  linarith

theorem red210PoissonCoeff_pullback_L1299 (a₀ b₀ : ℚ) (q : ℤ → ℚ) {i k : ℤ}
    (hi : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3) :
    let p := fun r s ↦ red210PoissonCoeff a₀ b₀ q (red210ToLattice r) (red210ToLattice s)
    p i (5 * k) + p i (5 * k - 2) - p i (5 * k - 1) = p (i + 1) (5 * k) := by
  dsimp only
  simp only [red210PoissonCoeff_def, red210ToLattice_def]
  have hi_div : (i + 1) / 5 = i / 5 := by omega
  have hi_mod : (i + 1) % 5 = i % 5 + 1 := by omega
  have h1 : (5 * k) / 5 = k := by omega
  have h1m : (5 * k) % 5 = 0 := by omega
  have h2 : (5 * k - 2) / 5 = k - 1 := by omega
  have h2m : (5 * k - 2) % 5 = 3 := by omega
  have h3 : (5 * k - 1) / 5 = k - 1 := by omega
  have h3m : (5 * k - 1) % 5 = 4 := by omega
  rw [hi_div, hi_mod, h1, h1m, h2, h2m, h3, h3m]
  let m : ℤ := k + 3 - i / 5 - i % 5
  have he : -k + (2 * k + 0) - -(i / 5) - (2 * (i / 5) + i % 5) = m - 3 := by
    dsimp only [m]; ring
  have hf : -(k - 1) + (2 * (k - 1) + 3) - -(i / 5) - (2 * (i / 5) + i % 5) = m - 1 := by
    dsimp only [m]; ring
  have hg : -(k - 1) + (2 * (k - 1) + 4) - -(i / 5) - (2 * (i / 5) + i % 5) = m := by
    dsimp only [m]; ring
  have hh : -k + (2 * k + 0) - -(i / 5) - (2 * (i / 5) + (i % 5 + 1)) = m - 4 := by
    dsimp only [m]; ring
  have hrec := red210PiecewiseF_recurrence a₀ b₀ m
  rw [he, hf, hg, hh]
  have hqeq : -(i / 5) - -(k - 1) = k - 1 - i / 5 := by ring
  have hqeq2 : -(i / 5) - -k = k - i / 5 := by ring
  rw [hqeq, hqeq2]
  linarith

theorem red210PoissonCoeff_pullback_L1300 (a₀ b₀ : ℚ) (q : ℤ → ℚ) {i j : ℤ}
    (hi : i % 5 ≠ 0) (hj : j % 5 ≠ 0) :
    let p := fun r s ↦ red210PoissonCoeff a₀ b₀ q (red210ToLattice r) (red210ToLattice s)
    p i j = p (i - 1) (j - 1) := by
  dsimp only
  simp only [red210PoissonCoeff_def, red210ToLattice_def]
  have hi_div : (i - 1) / 5 = i / 5 := by omega
  have hi_mod : (i - 1) % 5 = i % 5 - 1 := by omega
  have hj_div : (j - 1) / 5 = j / 5 := by omega
  have hj_mod : (j - 1) % 5 = j % 5 - 1 := by omega
  rw [hi_div, hi_mod, hj_div, hj_mod]
  have hs : -(j / 5) + (2 * (j / 5) + (j % 5 - 1)) - -(i / 5) - (2 * (i / 5) + (i % 5 - 1)) =
      -(j / 5) + (2 * (j / 5) + j % 5) - -(i / 5) - (2 * (i / 5) + i % 5) := by ring
  rw [hs]

/-- Every `(a₀, b₀, q)` with `q` odd defines a valid Hamiltonian structure of
`\eqref{equ:reduction210}`. -/
theorem isHamiltonianStructure2D_red210PoissonCoeff (a₀ b₀ : ℚ) {q : ℤ → ℚ}
    (hq : ∀ k, q (-k) = -q k) :
    IsHamiltonianStructure2D ℚ red210System
      (logCanonicalBracket ℚ (ℤ × ℤ) (red210PoissonCoeff a₀ b₀ q)) := by
  have hB : (logCanonicalBracket ℚ (ℤ × ℤ) (red210PoissonCoeff a₀ b₀ q)).IsPoissonBracket :=
    isPoissonBracket_logCanonicalBracket _
      (red210PoissonCoeff_self a₀ b₀ hq) (red210PoissonCoeff_skew a₀ b₀ hq)
  have hT : IsTranslationInvariantBracket2D ℚ
      (logCanonicalBracket ℚ (ℤ × ℤ) (red210PoissonCoeff a₀ b₀ q)) :=
    isTranslationInvariantBracket2D_logCanonicalBracket _
      (red210PoissonCoeff_traninvariant a₀ b₀ q)
  rw [isHamiltonianStructure2D_iff_generators red210System hB hT]
  intro _ x
  rw [red210System_apply, red210Eq_def]
  simp only [map_sub, LinearMap.sub_apply, logCanonicalBracket_mul_left, logCanonicalBracket_X_X]
  have hsum : red210PoissonCoeff a₀ b₀ q (3, 1) x + red210PoissonCoeff a₀ b₀ q (0, 0) x =
      red210PoissonCoeff a₀ b₀ q (1, 0) x + red210PoissonCoeff a₀ b₀ q (2, 1) x ∧
      red210PoissonCoeff a₀ b₀ q (3, 1) x + red210PoissonCoeff a₀ b₀ q (0, 0) x =
        red210PoissonCoeff a₀ b₀ q (0, 1) x + red210PoissonCoeff a₀ b₀ q (3, 0) x := by
    simp only [red210PoissonCoeff_def]
    have hr := red210PiecewiseF_recurrence a₀ b₀ (x.2 + x.1)
    have e1 : x.2 + x.1 - 1 - 3 = x.2 + x.1 - 4 := by ring
    have e2 : x.2 + x.1 - 0 - 0 = x.2 + x.1 := by ring
    have e3 : x.2 + x.1 - 0 - 1 = x.2 + x.1 - 1 := by ring
    have e4 : x.2 + x.1 - 1 - 2 = x.2 + x.1 - 3 := by ring
    have e5 : x.2 + x.1 - 1 - 0 = x.2 + x.1 - 1 := by ring
    have e6 : x.2 + x.1 - 0 - 3 = x.2 + x.1 - 3 := by ring
    rw [e1, e2, e3, e4, e5, e6]
    constructor <;> linarith
  let k : ℚ := red210PoissonCoeff a₀ b₀ q (3, 1) x + red210PoissonCoeff a₀ b₀ q (0, 0) x
  have hk1 : red210PoissonCoeff a₀ b₀ q (1, 0) x + red210PoissonCoeff a₀ b₀ q (2, 1) x = k :=
    hsum.1.symm
  have hk2 : red210PoissonCoeff a₀ b₀ q (0, 1) x + red210PoissonCoeff a₀ b₀ q (3, 0) x = k :=
    hsum.2.symm
  have hfac :
      (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (3, 1) x) * MvPolynomial.X (3, 1) *
          MvPolynomial.X x * MvPolynomial.X (0, 0) +
        MvPolynomial.X (3, 1) * (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (0, 0) x) *
          MvPolynomial.X (0, 0) * MvPolynomial.X x)) -
      (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (1, 0) x) * MvPolynomial.X (1, 0) *
          MvPolynomial.X x * MvPolynomial.X (2, 1) +
        MvPolynomial.X (1, 0) * (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (2, 1) x) *
          MvPolynomial.X (2, 1) * MvPolynomial.X x)) -
      (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (0, 1) x) * MvPolynomial.X (0, 1) *
          MvPolynomial.X x * MvPolynomial.X (3, 0) +
        MvPolynomial.X (0, 1) * (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (3, 0) x) *
          MvPolynomial.X (3, 0) * MvPolynomial.X x)) =
      (MvPolynomial.C k * MvPolynomial.X x) *
        (MvPolynomial.X (3, 1) * MvPolynomial.X (0, 0) -
          MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (3, 0)) := by
    have hmap0 : (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (3, 1) x) +
        MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (0, 0) x) : MvPolynomial (ℤ × ℤ) ℚ) =
        MvPolynomial.C k := by
      rw [← map_add]
    have hmap1 : (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (1, 0) x) +
        MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (2, 1) x) : MvPolynomial (ℤ × ℤ) ℚ) =
        MvPolynomial.C k := by
      rw [← map_add, hk1]
    have hmap2 : (MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (0, 1) x) +
        MvPolynomial.C (red210PoissonCoeff a₀ b₀ q (3, 0) x) : MvPolynomial (ℤ × ℤ) ℚ) =
        MvPolynomial.C k := by
      rw [← map_add, hk2]
    linear_combination
      (MvPolynomial.X (3, 1) * MvPolynomial.X (0, 0) * MvPolynomial.X x) * hmap0 -
      (MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) * MvPolynomial.X x) * hmap1 -
      (MvPolynomial.X (0, 1) * MvPolynomial.X (3, 0) * MvPolynomial.X x) * hmap2
  rw [hfac]
  exact (diffEqIdeal2D ℚ red210System).mul_mem_left _
    (by rw [← red210Eq_def]; exact mem_diffEqIdeal2D_self ℚ red210System ())

private theorem red210_linear_relations_of_hamiltonian {p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ}
    (hH : IsHamiltonianStructure2D ℚ red210System (logCanonicalBracket ℚ (ℤ × ℤ) p)) :
    (∀ u, p u u = 0) ∧
      (∀ u v, p u v = -p v u) ∧
      (∀ dl dn u v, p (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) = p u v) ∧
      ∀ l n : ℤ,
        p (0, 0) (l, n) + p (0, 0) (l - 3, n - 1) =
          p (0, 0) (l - 1, n) + p (0, 0) (l - 2, n - 1) ∧
        p (0, 0) (l, n) + p (0, 0) (l - 3, n - 1) =
          p (0, 0) (l, n - 1) + p (0, 0) (l - 3, n) := by
  have ⟨hB, hT, hI⟩ := (isHamiltonianStructure2D_def _ _ _).mp hH
  have hdiag : ∀ u, p u u = 0 := by
    intro u
    have h0 := hB.apply_self (MvPolynomial.X u)
    rw [logCanonicalBracket_X_X] at h0
    have he := congrArg (MvPolynomial.eval (fun _ : ℤ × ℤ ↦ (1 : ℚ))) h0
    simpa using he
  have hskew : ∀ u v, p u v = -p v u := by
    intro u v
    have h0 := hB.skew (MvPolynomial.X u) (MvPolynomial.X v)
    rw [logCanonicalBracket_X_X, logCanonicalBracket_X_X] at h0
    have he := congrArg (MvPolynomial.eval (fun _ : ℤ × ℤ ↦ (1 : ℚ))) h0
    simpa using he
  have htran : ∀ dl dn u v, p (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) = p u v := by
    intro dl dn u v
    have h0 := (isTranslationInvariantBracket2D_def _ _).mp hT dl dn
      (MvPolynomial.X u) (MvPolynomial.X v)
    rw [shift2DAlgEquiv_X, shift2DAlgEquiv_X, logCanonicalBracket_X_X, logCanonicalBracket_X_X,
      map_mul, map_mul, shift2DAlgEquiv_C, shift2DAlgEquiv_X, shift2DAlgEquiv_X] at h0
    have he := congrArg (MvPolynomial.eval (fun _ : ℤ × ℤ ↦ (1 : ℚ))) h0
    simpa using he
  refine ⟨hdiag, hskew, htran, ?_⟩
  let I₃ : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 3 - Polynomial.X ^ 2 - 1}
  let mk₃ : Polynomial ℚ →+* (Polynomial ℚ ⧸ I₃) := Ideal.Quotient.mk I₃
  let T₃ : Polynomial ℚ ⧸ I₃ := mk₃ Polynomial.X
  have hT₃_cub : T₃ ^ 3 = T₃ ^ 2 + 1 := by
    have hz : mk₃ (Polynomial.X ^ 3 - Polynomial.X ^ 2 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have heq : T₃ ^ 3 - (T₃ ^ 2 + 1) = 0 := by
      simpa only [map_sub, map_pow, map_one, T₃] using (show _ = (0 : Polynomial ℚ ⧸ I₃) by
        rw [← hz]; simp only [map_sub, map_pow, map_one]; ring)
    exact sub_eq_zero.mp heq
  let uT₃ : (Polynomial ℚ ⧸ I₃)ˣ :=
    { val := T₃
      inv := T₃ ^ 2 - T₃
      val_inv := by linear_combination hT₃_cub
      inv_val := by linear_combination hT₃_cub }
  let ev₃ : MvPolynomial (ℤ × ℤ) ℚ →+* (Polynomial ℚ ⧸ I₃) :=
    MvPolynomial.eval₂Hom (mk₃.comp Polynomial.C)
      (fun q ↦ ((uT₃ ^ (q.1 * q.2) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃))
  have hev₃_X : ∀ l n : ℤ,
      ev₃ (MvPolynomial.X (l, n)) =
        ((uT₃ ^ (l * n) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) :=
    fun l n ↦ MvPolynomial.eval₂Hom_X' _ _ (l, n)
  have hev₃_C : ∀ c : ℚ, ev₃ (MvPolynomial.C c) = mk₃ (Polynomial.C c) :=
    fun c ↦ MvPolynomial.eval₂Hom_C _ _ c
  have hker : diffEqIdeal2D ℚ red210System ≤ RingHom.ker ev₃ := by
    rw [diffEqIdeal2D_def, Ideal.span_le]
    rintro _ ⟨_, dl, dn, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, red210System_apply, shift2DAlgEquiv_red210Eq]
    simp only [map_sub, map_mul, hev₃_X]
    let E : ℤ := 2 * dl * dn + dl + 3 * dn
    have e1 : (dl + 3) * (dn + 1) + dl * dn = E + 3 := by dsimp only [E]; ring
    have e2 : (dl + 1) * dn + (dl + 2) * (dn + 1) = E + 2 := by dsimp only [E]; ring
    have e3 : dl * (dn + 1) + (dl + 3) * dn = E := by dsimp only [E]; ring
    have hp1 : ((uT₃ ^ ((dl + 3) * (dn + 1)) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
          ((uT₃ ^ (dl * dn) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) =
        ((uT₃ ^ E : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) * T₃ ^ 3 := by
      rw [← Units.val_mul, ← zpow_add, e1, zpow_add, Units.val_mul, zpow_ofNat]; rfl
    have hp2 : ((uT₃ ^ ((dl + 1) * dn) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
          ((uT₃ ^ ((dl + 2) * (dn + 1)) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) =
        ((uT₃ ^ E : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) * T₃ ^ 2 := by
      rw [← Units.val_mul, ← zpow_add, e2, zpow_add, Units.val_mul, zpow_ofNat]; rfl
    have hp3 : ((uT₃ ^ (dl * (dn + 1)) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
          ((uT₃ ^ ((dl + 3) * dn) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) =
        ((uT₃ ^ E : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) := by
      rw [← Units.val_mul, ← zpow_add, e3]
    rw [hp1, hp2, hp3]
    linear_combination ((uT₃ ^ E : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) * hT₃_cub
  intro l n
  have hmem : logCanonicalBracket ℚ (ℤ × ℤ) p red210Eq (MvPolynomial.X (l, n)) ∈
      diffEqIdeal2D ℚ red210System := by
    have hgen := (isHamiltonianStructure2D_iff_generators red210System hB hT).mp hH () (l, n)
    simpa only [red210System_apply] using hgen
  have hev0 := RingHom.mem_ker.mp (hker hmem)
  rw [red210Eq_def] at hev0
  simp only [map_sub, map_add, map_mul, LinearMap.sub_apply, logCanonicalBracket_mul_left,
    logCanonicalBracket_X_X, hev₃_X, hev₃_C] at hev0
  let A : ℚ := p (3, 1) (l, n) + p (0, 0) (l, n)
  let B : ℚ := p (1, 0) (l, n) + p (2, 1) (l, n)
  let C' : ℚ := p (0, 1) (l, n) + p (3, 0) (l, n)
  let ex : ℤ := l * n
  have hk1 : ((uT₃ ^ ((3 : ℤ) * 1) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
      ((uT₃ ^ ((0 : ℤ) * 0) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) = T₃ ^ 3 := by
    have he : ((3 : ℤ) * 1) + (0 : ℤ) * 0 = 3 := by decide
    rw [← Units.val_mul, ← zpow_add, he, zpow_ofNat]; rfl
  have hk2 : ((uT₃ ^ ((1 : ℤ) * 0) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
      ((uT₃ ^ ((2 : ℤ) * 1) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) = T₃ ^ 2 := by
    have he : ((1 : ℤ) * 0) + (2 : ℤ) * 1 = 2 := by decide
    rw [← Units.val_mul, ← zpow_add, he, zpow_ofNat]; rfl
  have hk3 : ((uT₃ ^ ((0 : ℤ) * 1) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
      ((uT₃ ^ ((3 : ℤ) * 0) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) = 1 := by
    have he : ((0 : ℤ) * 1) + (3 : ℤ) * 0 = 0 := by decide
    rw [← Units.val_mul, ← zpow_add, he, zpow_zero, Units.val_one]
  have hev1 : ((uT₃ ^ ex : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
      (mk₃ (Polynomial.C A) * T₃ ^ 3 - mk₃ (Polynomial.C B) * T₃ ^ 2 -
        mk₃ (Polynomial.C C')) = 0 := by
    have hA : mk₃ (Polynomial.C (p (3, 1) (l, n))) + mk₃ (Polynomial.C (p (0, 0) (l, n))) =
        mk₃ (Polynomial.C A) := by simp only [A, ← map_add]
    have hB : mk₃ (Polynomial.C (p (1, 0) (l, n))) + mk₃ (Polynomial.C (p (2, 1) (l, n))) =
        mk₃ (Polynomial.C B) := by simp only [B, ← map_add]
    have hC : mk₃ (Polynomial.C (p (0, 1) (l, n))) + mk₃ (Polynomial.C (p (3, 0) (l, n))) =
        mk₃ (Polynomial.C C') := by simp only [C', ← map_add]
    have hev0' : ((uT₃ ^ ex : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
        ((mk₃ (Polynomial.C (p (3, 1) (l, n))) + mk₃ (Polynomial.C (p (0, 0) (l, n)))) *
          (((uT₃ ^ ((3 : ℤ) * 1) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
           ((uT₃ ^ ((0 : ℤ) * 0) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃)) -
         (mk₃ (Polynomial.C (p (1, 0) (l, n))) + mk₃ (Polynomial.C (p (2, 1) (l, n)))) *
          (((uT₃ ^ ((1 : ℤ) * 0) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
           ((uT₃ ^ ((2 : ℤ) * 1) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃)) -
         (mk₃ (Polynomial.C (p (0, 1) (l, n))) + mk₃ (Polynomial.C (p (3, 0) (l, n)))) *
          (((uT₃ ^ ((0 : ℤ) * 1) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
           ((uT₃ ^ ((3 : ℤ) * 0) : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃))) = 0 := by
      rw [← hev0]; ring
    rw [hA, hB, hC, hk1, hk2, hk3, mul_one] at hev0'
    exact hev0'
  have hev2 : ((uT₃ ^ ex : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) *
      (mk₃ (Polynomial.C (A - C')) + mk₃ (Polynomial.C (A - B)) * T₃ ^ 2) = 0 := by
    rw [map_sub Polynomial.C, map_sub Polynomial.C, map_sub mk₃, map_sub mk₃]
    linear_combination hev1 -
      ((uT₃ ^ ex : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) * mk₃ (Polynomial.C A) * hT₃_cub
  have hred : mk₃ (Polynomial.C (A - C') + Polynomial.C (A - B) * Polynomial.X ^ 2) = 0 := by
    have hmul := congrArg (fun z ↦
      (((uT₃ ^ ex)⁻¹ : (Polynomial ℚ ⧸ I₃)ˣ) : Polynomial ℚ ⧸ I₃) * z) hev2
    simp only [mul_zero, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul] at hmul
    simpa only [map_add, map_mul, map_pow, T₃] using hmul
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hred
  rcases hred with ⟨q, hq⟩
  have hdegf :
      (Polynomial.C (A - C') + Polynomial.C (A - B) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    refine max_le (by simp) ?_
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hdeg_mod : (Polynomial.X ^ 3 - Polynomial.X ^ 2 - 1 : Polynomial ℚ).natDegree = 3 := by
    compute_degree!
  have hq0 : q = 0 := by
    by_contra hqne
    have hne_mod : (Polynomial.X ^ 3 - Polynomial.X ^ 2 - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_mod; omega
    have hdeg_rhs :
        ((Polynomial.X ^ 3 - Polynomial.X ^ 2 - 1 : Polynomial ℚ) * q).natDegree ≥ 3 := by
      rw [Polynomial.natDegree_mul hne_mod hqne, hdeg_mod]; omega
    rw [hq] at hdegf; omega
  rw [hq0, mul_zero] at hq
  have hc0 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hq
  have hc2 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) hq
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc0 hc2
  norm_num at hc0 hc2
  have hAC : A = C' := sub_eq_zero.mp hc0
  have hAB : A = B := sub_eq_zero.mp hc2
  have t1 : p (3, 1) (l, n) = p (0, 0) (l - 3, n - 1) := by
    have he := htran (-3) (-1) (3, 1) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t2 : p (1, 0) (l, n) = p (0, 0) (l - 1, n) := by
    have he := htran (-1) 0 (1, 0) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t3 : p (2, 1) (l, n) = p (0, 0) (l - 2, n - 1) := by
    have he := htran (-2) (-1) (2, 1) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t4 : p (0, 1) (l, n) = p (0, 0) (l, n - 1) := by
    have he := htran 0 (-1) (0, 1) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t5 : p (3, 0) (l, n) = p (0, 0) (l - 3, n) := by
    have he := htran (-3) 0 (3, 0) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  dsimp only [A, B, C'] at hAB hAC
  rw [t1, t2, t3] at hAB
  rw [t1, t4, t5] at hAC
  exact ⟨by linarith, by linarith⟩

private theorem red210_diff_zero_of_relations {d : ℤ × ℤ → ℚ}
    (h0n : ∀ n : ℤ, d (0, n) = 0) (h10 : d (1, 0) = 0) (h20 : d (2, 0) = 0)
    (hskew : ∀ l n : ℤ, d (-l, -n) = -d (l, n))
    (hE1 : ∀ l n : ℤ, d (l, n) + d (l - 3, n - 1) = d (l - 1, n) + d (l - 2, n - 1))
    (hE2 : ∀ l n : ℤ, d (l, n) + d (l - 3, n - 1) = d (l, n - 1) + d (l - 3, n)) :
    ∀ l n : ℤ, d (l, n) = 0 := by
  have hm10 : d (-1, 0) = 0 := by have h := hskew 1 0; rw [neg_zero] at h; linarith
  have hm20 : d (-2, 0) = 0 := by have h := hskew 2 0; rw [neg_zero] at h; linarith
  have hstrip_nat : ∀ k : ℕ, d (1, (k : ℤ)) = 0 ∧ d (2, (k : ℤ)) = 0 ∧
      d (-1, (k : ℤ)) = 0 ∧ d (-2, (k : ℤ)) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨h10, h20, hm10, hm20⟩
    | succ k ih =>
      rcases ih with ⟨i1, i2, im1, im2⟩
      have eq1 := hE1 1 ((k : ℤ) + 1)
      have eq2 := hE2 1 ((k : ℤ) + 1)
      have eq3 := hE1 2 ((k : ℤ) + 1)
      have eq4 := hE2 2 ((k : ℤ) + 1)
      norm_num at eq1 eq2 eq3 eq4
      have h0s := h0n ((k : ℤ) + 1)
      have h0k := h0n (k : ℤ)
      have d1 : d (1, (k : ℤ) + 1) = 0 := by linarith
      have dm2 : d (-2, (k : ℤ) + 1) = 0 := by linarith
      have d2 : d (2, (k : ℤ) + 1) = 0 := by linarith
      have dm1 : d (-1, (k : ℤ) + 1) = 0 := by linarith
      exact ⟨d1, d2, dm1, dm2⟩
  have hstrip : ∀ n : ℤ, d (-2, n) = 0 ∧ d (-1, n) = 0 ∧ d (0, n) = 0 ∧
      d (1, n) = 0 ∧ d (2, n) = 0 := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rcases hstrip_nat k with ⟨h1, h2, hm1, hm2⟩
      exact ⟨hm2, hm1, h0n k, h1, h2⟩
    · rcases hstrip_nat k with ⟨h1, h2, hm1, hm2⟩
      have s1 := hskew (-2) (k : ℤ)
      have s2 := hskew (-1) (k : ℤ)
      have s3 := hskew 1 (k : ℤ)
      have s4 := hskew 2 (k : ℤ)
      norm_num at s1 s2 s3 s4
      exact ⟨by linarith, by linarith, h0n (-(k : ℤ)), by linarith, by linarith⟩
  have hstep3 : ∀ l n : ℤ, d (l, n + 1) - d (l, n) = d (l - 3, n + 1) - d (l - 3, n) := by
    intro l n
    have eq2 := hE2 l (n + 1)
    rw [add_sub_cancel_right] at eq2
    linarith
  have hdiff0 : ∀ n l : ℤ, d (l, n + 1) - d (l, n) = 0 := by
    intro n
    have hnonneg : ∀ k : ℕ, d ((k : ℤ), n + 1) - d ((k : ℤ), n) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases lt_or_ge k 3 with hk | hk
        · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · have a := (hstrip (n + 1)).2.2.1; have b := (hstrip n).2.2.1
            norm_num; linarith
          · have a := (hstrip (n + 1)).2.2.2.1; have b := (hstrip n).2.2.2.1
            norm_num; linarith
          · have a := (hstrip (n + 1)).2.2.2.2; have b := (hstrip n).2.2.2.2
            norm_num; linarith
        · have hk3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
          have ih3 := ih (k - 3) (by omega)
          rw [hk3] at ih3
          rw [hstep3 (k : ℤ) n, ih3]
    have hneg : ∀ k : ℕ, d (-(k : ℤ), n + 1) - d (-(k : ℤ), n) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases lt_or_ge k 3 with hk | hk
        · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · have a := (hstrip (n + 1)).2.2.1; have b := (hstrip n).2.2.1
            norm_num; linarith
          · have a := (hstrip (n + 1)).2.1; have b := (hstrip n).2.1
            norm_num; linarith
          · have a := (hstrip (n + 1)).1; have b := (hstrip n).1
            norm_num; linarith
        · have hk3 : -((k - 3 : ℕ) : ℤ) = -(k : ℤ) + 3 := by omega
          have hs := hstep3 (-(k : ℤ) + 3) n
          have heq : -(k : ℤ) + 3 - 3 = -(k : ℤ) := by ring
          rw [heq, ← hk3] at hs
          rw [← hs, ih (k - 3) (by omega)]
    intro l
    rcases Int.eq_nat_or_neg l with ⟨k, rfl | rfl⟩
    · exact hnonneg k
    · exact hneg k
  have hconst : ∀ l n : ℤ, d (l, n) = d (l, 0) := by
    intro l n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · induction k with
      | zero => rfl
      | succ k ih =>
        have h := hdiff0 (k : ℤ) l
        rw [Nat.cast_succ]
        linarith
    · induction k with
      | zero => simp
      | succ k ih =>
        have h := hdiff0 (-((k : ℤ) + 1)) l
        have heq : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
        rw [heq] at h
        have hneg : -((k + 1 : ℕ) : ℤ) = -((k : ℤ) + 1) := by push_cast; ring
        rw [hneg]
        linarith
  have hrow_rec : ∀ l : ℤ, d (l, 0) + d (l - 3, 0) = d (l - 1, 0) + d (l - 2, 0) := by
    intro l
    have eq1 := hE1 l 1
    rw [hconst l 1, hconst (l - 1) 1] at eq1
    simpa only [sub_self] using eq1
  have hrow0 : ∀ k : ℕ, d ((k : ℤ), 0) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 3 with hk | hk
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · exact h0n 0
        · exact h10
        · exact h20
      · have h1 := ih (k - 1) (by omega)
        have h2 := ih (k - 2) (by omega)
        have h3 := ih (k - 3) (by omega)
        have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have e2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
        have e3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
        rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
        have hr := hrow_rec (k : ℤ)
        linarith
  intro l n
  rw [hconst l n]
  rcases Int.eq_nat_or_neg l with ⟨k, rfl | rfl⟩
  · exact hrow0 k
  · have hs := hskew (k : ℤ) 0
    rw [neg_zero] at hs
    rw [hs, hrow0 k, neg_zero]

/-- Complete classification of translation-invariant log-canonical Hamiltonian structures of
`\eqref{equ:reduction210}` (`main2.tex:1309-1321`). -/
theorem isHamiltonianStructure2D_red210_iff (p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ) :
    IsHamiltonianStructure2D ℚ red210System (logCanonicalBracket ℚ (ℤ × ℤ) p) ↔
      ∃ (a₀ b₀ : ℚ) (q : ℤ → ℚ), (∀ k, q (-k) = -q k) ∧ p = red210PoissonCoeff a₀ b₀ q := by
  constructor
  · intro hH
    rcases red210_linear_relations_of_hamiltonian hH with ⟨_, hskew, htran, hrel⟩
    let a₀ : ℚ := p (0, 0) (1, 0)
    let b₀ : ℚ := p (0, 0) (2, 0)
    let q : ℤ → ℚ := fun k ↦ p (0, 0) (0, -k) + red210PiecewiseF a₀ b₀ k
    have hq : ∀ k : ℤ, q (-k) = -q k := by
      intro k
      have hp1 : p (0, 0) (0, -(-k)) = p (0, -k) (0, 0) := by
        have ht := htran 0 k (0, -k) (0, 0)
        rw [neg_neg]
        simpa [add_zero, zero_add, neg_add_cancel] using ht
      have hp2 : p (0, -k) (0, 0) = -p (0, 0) (0, -k) := hskew _ _
      dsimp only [q]
      rw [hp1, hp2, red210PiecewiseF_neg]
      ring
    refine ⟨a₀, b₀, q, hq, ?_⟩
    let d : ℤ × ℤ → ℚ := fun x ↦ p (0, 0) x - red210PoissonCoeff a₀ b₀ q (0, 0) x
    have hd0n : ∀ n : ℤ, d (0, n) = 0 := by
      intro n
      simp only [d, red210PoissonCoeff_def, zero_sub, add_zero, sub_zero]
      have hq' : q (-n) = p (0, 0) (0, n) + red210PiecewiseF a₀ b₀ (-n) := by
        dsimp only [q]; rw [neg_neg]
      rw [hq', red210PiecewiseF_neg]
      ring
    have hd10 : d (1, 0) = 0 := by
      have hq0 : q 0 = 0 := by have h := hq 0; rw [neg_zero] at h; linarith
      dsimp only [d]; rw [red210PoissonCoeff_def]; dsimp only; norm_num
      rw [hq0]; dsimp only [a₀]; ring
    have hd20 : d (2, 0) = 0 := by
      have hq0 : q 0 = 0 := by have h := hq 0; rw [neg_zero] at h; linarith
      dsimp only [d]; rw [red210PoissonCoeff_def]; dsimp only; norm_num
      rw [hq0]; dsimp only [b₀]; ring
    have hdskew : ∀ l n : ℤ, d (-l, -n) = -d (l, n) := by
      intro l n
      have hp1 : p (0, 0) (-l, -n) = p (l, n) (0, 0) := by
        have ht := htran (-l) (-n) (l, n) (0, 0)
        simpa [add_neg_cancel, zero_add] using ht
      have hp2 : p (l, n) (0, 0) = -p (0, 0) (l, n) := hskew _ _
      have hr1 : red210PoissonCoeff a₀ b₀ q (0, 0) (-l, -n) =
          -red210PoissonCoeff a₀ b₀ q (0, 0) (l, n) := by
        have ht := red210PoissonCoeff_traninvariant a₀ b₀ q (-l) (-n) (l, n) (0, 0)
        have hs := red210PoissonCoeff_skew a₀ b₀ hq (l, n) (0, 0)
        dsimp only at ht
        simp only [add_neg_cancel, zero_add] at ht
        exact ht.trans hs
      dsimp only [d]; rw [hp1, hp2, hr1]; ring
    have hdE1 : ∀ l n : ℤ, d (l, n) + d (l - 3, n - 1) = d (l - 1, n) + d (l - 2, n - 1) := by
      intro l n
      have hr := (hrel l n).1
      have hb : red210PoissonCoeff a₀ b₀ q (0, 0) (l, n) +
            red210PoissonCoeff a₀ b₀ q (0, 0) (l - 3, n - 1) =
          red210PoissonCoeff a₀ b₀ q (0, 0) (l - 1, n) +
            red210PoissonCoeff a₀ b₀ q (0, 0) (l - 2, n - 1) := by
        simp only [red210PoissonCoeff_def, zero_sub, sub_zero]
        have hf := red210PiecewiseF_recurrence a₀ b₀ (n + l)
        have e1 : n - 1 + (l - 3) = n + l - 4 := by ring
        have e2 : n + (l - 1) = n + l - 1 := by ring
        have e3 : n - 1 + (l - 2) = n + l - 3 := by ring
        rw [e1, e2, e3]
        linarith
      dsimp only [d]; linarith
    have hdE2 : ∀ l n : ℤ, d (l, n) + d (l - 3, n - 1) = d (l, n - 1) + d (l - 3, n) := by
      intro l n
      have hr := (hrel l n).2
      have hb : red210PoissonCoeff a₀ b₀ q (0, 0) (l, n) +
            red210PoissonCoeff a₀ b₀ q (0, 0) (l - 3, n - 1) =
          red210PoissonCoeff a₀ b₀ q (0, 0) (l, n - 1) +
            red210PoissonCoeff a₀ b₀ q (0, 0) (l - 3, n) := by
        simp only [red210PoissonCoeff_def, zero_sub, sub_zero]
        have hf := red210PiecewiseF_recurrence a₀ b₀ (n + l)
        have e1 : n - 1 + (l - 3) = n + l - 4 := by ring
        have e2 : n - 1 + l = n + l - 1 := by ring
        have e3 : n + (l - 3) = n + l - 3 := by ring
        rw [e1, e2, e3]
        linarith
      dsimp only [d]; linarith
    have hd_all := red210_diff_zero_of_relations hd0n hd10 hd20 hdskew hdE1 hdE2
    funext u v
    have hpu : p u v = p (0, 0) (v.1 - u.1, v.2 - u.2) := by
      have ht := htran (-u.1) (-u.2) u v
      simpa [add_neg_cancel, ← sub_eq_add_neg] using ht.symm
    have hbu : red210PoissonCoeff a₀ b₀ q u v =
        red210PoissonCoeff a₀ b₀ q (0, 0) (v.1 - u.1, v.2 - u.2) := by
      have ht := red210PoissonCoeff_traninvariant a₀ b₀ q (-u.1) (-u.2) u v
      simpa [add_neg_cancel, ← sub_eq_add_neg] using ht.symm
    have hz := hd_all (v.1 - u.1) (v.2 - u.2)
    dsimp only [d] at hz
    rw [hpu, hbu]
    exact sub_eq_zero.mp hz
  · rintro ⟨a₀, b₀, q, hq, rfl⟩
    exact isHamiltonianStructure2D_red210PoissonCoeff a₀ b₀ hq

/-- First canonical Poisson bracket (`a₀ = 1, b₀ = 0, q = 0`) of `\eqref{equ:reduction210}`. -/
noncomputable def red210Bracket1 :
    MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  logCanonicalBracket ℚ (ℤ × ℤ) (red210PoissonCoeff 1 0 (fun _ ↦ 0))

/-- Second canonical Poisson bracket (`a₀ = 0, b₀ = 1, q = 0`) of `\eqref{equ:reduction210}`. -/
noncomputable def red210Bracket2 :
    MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  logCanonicalBracket ℚ (ℤ × ℤ) (red210PoissonCoeff 0 1 (fun _ ↦ 0))

/-- Third canonical Poisson bracket (`a₀ = 0, b₀ = 0, q k = k`) of `\eqref{equ:reduction210}`. -/
noncomputable def red210Bracket3 :
    MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  logCanonicalBracket ℚ (ℤ × ℤ) (red210PoissonCoeff 0 0 (fun k ↦ (k : ℚ)))

/-- Tri-Hamiltonian theorem for `\eqref{equ:reduction210}` (`main2.tex:1321`):
`(red210Bracket1, red210Bracket2, red210Bracket3)` forms a tri-Hamiltonian structure. -/
theorem isTrihamiltonianStructure2D_red210 :
    IsTrihamiltonianStructure2D ℚ red210System red210Bracket1 red210Bracket2 red210Bracket3 := by
  have hq0 : ∀ k : ℤ, (0 : ℚ) = -(0 : ℚ) := fun _ ↦ by ring
  have hqid : ∀ k : ℤ, ((-k : ℤ) : ℚ) = -(k : ℚ) := fun k ↦ by push_cast; ring
  refine isTrihamiltonianStructure2D_logCanonical
    (red210PoissonCoeff_self 1 0 hq0) (red210PoissonCoeff_skew 1 0 hq0)
    (red210PoissonCoeff_self 0 1 hq0) (red210PoissonCoeff_skew 0 1 hq0)
    (red210PoissonCoeff_self 0 0 hqid) (red210PoissonCoeff_skew 0 0 hqid)
    (isHamiltonianStructure2D_red210PoissonCoeff 1 0 hq0)
    (isHamiltonianStructure2D_red210PoissonCoeff 0 1 hq0)
    (isHamiltonianStructure2D_red210PoissonCoeff 0 0 hqid)

/-- The three basis brackets `red210Bracket1`, `red210Bracket2`, `red210Bracket3` are `ℚ`-linearly
independent. -/
theorem red210Brackets_linearIndependent (c₁ c₂ c₃ : ℚ)
    (h0 : c₁ • red210Bracket1 + c₂ • red210Bracket2 + c₃ • red210Bracket3 = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have heq : c₁ • red210Bracket1 + c₂ • red210Bracket2 + c₃ • red210Bracket3 =
      logCanonicalBracket ℚ (ℤ × ℤ)
        (red210PoissonCoeff c₁ c₂ (fun k ↦ c₃ * (k : ℚ))) := by
    rw [red210Bracket1, red210Bracket2, red210Bracket3, logCanonicalBracket_linear_comb3]
    congr 1; funext u v
    simp only [red210PoissonCoeff_def, red210PiecewiseF_def]
    ring
  rw [heq] at h0
  have heval : ∀ u v : ℤ × ℤ, red210PoissonCoeff c₁ c₂ (fun k ↦ c₃ * (k : ℚ)) u v = 0 := by
    intro u v
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun h0 (MvPolynomial.X u)) (MvPolynomial.X v)
    rw [logCanonicalBracket_X_X, LinearMap.zero_apply, LinearMap.zero_apply] at hxy
    have he := congrArg (MvPolynomial.eval (fun _ : ℤ × ℤ ↦ (1 : ℚ))) hxy
    simpa using he
  have h10 := heval (0, 0) (1, 0)
  have h20 := heval (0, 0) (2, 0)
  have h01 := heval (0, 0) (0, -1)
  rw [red210PoissonCoeff_def] at h10 h20 h01
  dsimp only at h10 h20 h01
  norm_num at h10 h20 h01
  exact ⟨by linarith, by linarith, by linarith⟩

end Reduction210HamiltonianClassification

end Papers.arxiv_2404_02055
