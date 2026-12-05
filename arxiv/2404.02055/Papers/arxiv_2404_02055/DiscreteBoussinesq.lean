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
# Discrete Boussinesq Equation from `(1, 1, 1)`-Reduction of Hirota–Miwa

This module formalizes Example 5.1 (`main2.tex:900-1105`) of Zhonglun Cao, *On Hamiltonian
Structures of Partial Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms:
the 3D quiver `bsqQuiver3D` on `-2 ≤ l - 2m + n ≤ 1` satisfying Principles 1 and 2, its
`(1, 1, 1)`-reduction to the discrete Boussinesq equation `\eqref{equ:reduction111}` and 1D quiver
`bsqMatrix1D`, the full 3-parameter classification and tri-Hamiltonian structure of log-canonical
Hamiltonian structures for `\eqref{equ:reduction111}`, and a verified counterexample disproving
the literal mutation compatibility equations at `main2.tex:1089-1090`.

## Main declarations

* `Papers.«arxiv-2404.02055».bsqQuiver3D`,
  `Papers.«arxiv-2404.02055».bsqQuiver3D_isPeriodicSlabQuiver`: 3D Boussinesq slab quiver on
  `-2 ≤ l - 2m + n ≤ 1` (`main2.tex:905-1023`).
* `Papers.«arxiv-2404.02055».reduce111Hom`, `Papers.«arxiv-2404.02055».boussinesqEq`,
  `Papers.«arxiv-2404.02055».boussinesqSystem`,
  `Papers.«arxiv-2404.02055».reduce111Hom_hirotaMiwaEq`: `(1, 1, 1)`-reduction sending the
  Hirota–Miwa equation to the discrete Boussinesq equation `\eqref{equ:reduction111}`.
* `Papers.«arxiv-2404.02055».bsqMatrix1D`,
  `Papers.«arxiv-2404.02055».bsqQuiver3D_reduce111_eq_bsqMatrix1D`,
  `Papers.«arxiv-2404.02055».bsqMatrix1D_mul_eq_zero_iff`,
  `Papers.«arxiv-2404.02055».bsqMatrix1D_no_left_inverse`: reduced 2D/1D exchange matrix, exact
  equivalence with `main2.tex:1080-1083`, and non-existence of a row-finite left inverse.
* `Papers.«arxiv-2404.02055».bsqPiecewiseStep`, `Papers.«arxiv-2404.02055».bsqPoissonCoeff`,
  `Papers.«arxiv-2404.02055».isHamiltonianStructure2D_boussinesq_iff`,
  `Papers.«arxiv-2404.02055».isTrihamiltonianStructure2D_boussinesq`: full 3-parameter
  classification and tri-Hamiltonian theorem for `\eqref{equ:reduction111}`.
* `Papers.«arxiv-2404.02055».bsqErrCoeff`,
  `Papers.«arxiv-2404.02055».bsqErr_refutes_L1089`,
  `Papers.«arxiv-2404.02055».bsqErr_refutes_L1090`: valid Hamiltonian structure satisfying
  `main2.tex:1080-1083, 1091, 1096` and refuting literal `main2.tex:1089-1090`.

## Source correspondence

* 3D quiver (`main2.tex:901-1023`): `bsqQuiver3D`, `bsqQuiver3D_isPeriodicSlabQuiver` (matches all
  52 vertices and 109 arrows of the TikZ diagram).
* `(1, 1, 1)`-reduction (`main2.tex:1027-1085`): `reduce111Hom`, `boussinesqEq`,
  `bsqQuiver3D_reduce111_eq_bsqMatrix1D`, `bsqMatrix1D_mul_eq_zero_iff`. Note on `main2.tex`: the
  2D TikZ diagram (`main2.tex:1036-1073`) draws two vertical arrows reversed relative to the
  `(1, 1, 1)`-reduction and `main2.tex:1081-1082` (`L1057`: `(2, 1) → (2, 0)`; `L1058`:
  `(1, 0) → (1, -1)`), and `main2.tex:1083` negates the `4k + 3` column of `bsqMatrix1D`.
* Hamiltonian classification (`main2.tex:1099-1104`): `bsqPoissonCoeff`,
  `isHamiltonianStructure2D_boussinesq_paper`, `isHamiltonianStructure2D_boussinesq_iff`,
  `isTrihamiltonianStructure2D_boussinesq`.
* Source erratum (`main2.tex:1089-1090`): the literal index `4k - 1` on the right of `L1089` should
  be `4k - 5`, and `4k` on the right of `L1090` should be `4k + 4`; proved via `bsqErrCoeff`.
-/

public section

namespace Papers.arxiv_2404_02055

section BoussinesqQuiver3D

/-- Directed arrow rule for the 3D Boussinesq quiver (`main2.tex:905-1023`) on the slab
`-2 ≤ l - 2m + n ≤ 1`. -/
def bsqQuiver3DRule (s : ℤ) (d : ℤ × ℤ × ℤ) : ℤ :=
  if s = -2 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
  else if s = -1 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
  else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
  else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
  else 0

theorem bsqQuiver3DRule_def (s : ℤ) (d : ℤ × ℤ × ℤ) :
    bsqQuiver3DRule s d =
      if s = -2 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
      else if s = -1 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
      else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
      else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
      else 0 := by rfl

private theorem bsqQuiver3DRule_bd (s : ℤ) (d : ℤ × ℤ × ℤ)
    (hd : ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧ (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1))) :
    bsqQuiver3DRule s d = 0 := by
  rw [bsqQuiver3DRule_def]
  split_ifs <;> try rfl
  all_goals exfalso; apply hd; rcases ‹_› with h | h <;>
    first | (rcases h with h | h <;> simp [h]) | simp [h]

/-- Linear slab level `l - 2m + n` for `bsqQuiver3D`. -/
def bsqQuiver3DFn (u : ℤ × ℤ × ℤ) : ℤ := slabLevelFn (-2) 1 u

theorem bsqQuiver3DFn_def (u : ℤ × ℤ × ℤ) : bsqQuiver3DFn u = slabLevelFn (-2) 1 u := by rfl

@[simp]
theorem bsqQuiver3DFn_apply (l m n : ℤ) : bsqQuiver3DFn (l, m, n) = l - 2 * m + n := by
  rw [bsqQuiver3DFn_def, slabLevelFn_apply]; ring

/-- 3D Boussinesq quiver (`main2.tex:905-1023`) supported on `-2 ≤ l - 2m + n ≤ 1`. -/
def bsqQuiver3D : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ :=
  slabQuiverOf bsqQuiver3DRule (-2) 1 (-2) 1

theorem bsqQuiver3D_def : bsqQuiver3D = slabQuiverOf bsqQuiver3DRule (-2) 1 (-2) 1 := by rfl

theorem bsqQuiver3D_skew : IsSkewSymmetricMatrix bsqQuiver3D :=
  slabQuiverOf_skew bsqQuiver3DRule (-2) 1 (-2) 1

theorem bsqQuiver3D_locallyFinite : IsLocallyFiniteMatrix bsqQuiver3D :=
  slabQuiverOf_locallyFinite bsqQuiver3DRule (-2) 1 (-2) 1 bsqQuiver3DRule_bd

/-- Both Principle 1 (`HasPrinciple1Forward` on `l - 2m + n = -2`) and Principle 2 periodicity
hold for `bsqQuiver3D`. -/
theorem bsqQuiver3D_isPeriodicSlabQuiver :
    IsPeriodicSlabQuiver bsqQuiver3D bsqQuiver3DFn (-2) 1 := by
  refine slabQuiverOf_isPeriodicSlabQuiver bsqQuiver3DRule (-2) 1 (-2) 1
    (by decide) (by decide) (by decide) bsqQuiver3DRule_bd (by decide) (by decide) (by decide)

end BoussinesqQuiver3D

section Reduction111

/-- `(1, 1, 1)`-reduction algebra homomorphism sending `τ(l, m, n)` to `σ(l - m + 1, n - m + 1)`
(`main2.tex:1027`). -/
noncomputable def reduce111Hom : MvPolynomial (ℤ × ℤ × ℤ) ℚ →ₐ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  MvPolynomial.rename fun u ↦ (u.1 - u.2.1 + 1, u.2.2 - u.2.1 + 1)

theorem reduce111Hom_def :
    reduce111Hom =
      MvPolynomial.rename (R := ℚ) fun u : ℤ × ℤ × ℤ ↦ (u.1 - u.2.1 + 1, u.2.2 - u.2.1 + 1) := by
  rfl

@[simp]
theorem reduce111Hom_X (l m n : ℤ) :
    reduce111Hom (MvPolynomial.X (l, m, n)) = MvPolynomial.X (l - m + 1, n - m + 1) := by
  rw [reduce111Hom_def, MvPolynomial.rename_X]

/-- Cleared-denominator discrete Boussinesq equation `\eqref{equ:reduction111}`
(`main2.tex:1030`): `σ_{l+2}^{n+2} σ_l^n - σ_{l+1}^n σ_{l+1}^{n+2} - σ_l^{n+1} σ_{l+2}^{n+1}`. -/
noncomputable def boussinesqEq : MvPolynomial (ℤ × ℤ) ℚ :=
  MvPolynomial.X (2, 2) * MvPolynomial.X (0, 0) -
    MvPolynomial.X (1, 0) * MvPolynomial.X (1, 2) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1)

theorem boussinesqEq_def :
    boussinesqEq =
      MvPolynomial.X (2, 2) * MvPolynomial.X (0, 0) -
        MvPolynomial.X (1, 0) * MvPolynomial.X (1, 2) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) := by rfl

theorem shift2DAlgEquiv_boussinesqEq (l n : ℤ) :
    shift2DAlgEquiv ℚ l n boussinesqEq =
      MvPolynomial.X (l + 2, n + 2) * MvPolynomial.X (l, n) -
        MvPolynomial.X (l + 1, n) * MvPolynomial.X (l + 1, n + 2) -
        MvPolynomial.X (l, n + 1) * MvPolynomial.X (l + 2, n + 1) := by
  rw [boussinesqEq_def]
  simp only [map_sub, map_mul, shift2DAlgEquiv_X, zero_add]
  have h1 : (2 : ℤ) + l = l + 2 := add_comm 2 l
  have h2 : (2 : ℤ) + n = n + 2 := add_comm 2 n
  have h3 : (1 : ℤ) + l = l + 1 := add_comm 1 l
  have h4 : (1 : ℤ) + n = n + 1 := add_comm 1 n
  rw [h1, h2, h3, h4]

/-- Single-equation 2D difference system for the discrete Boussinesq equation. -/
noncomputable def boussinesqSystem : Unit → MvPolynomial (ℤ × ℤ) ℚ :=
  fun _ ↦ boussinesqEq

@[simp]
theorem boussinesqSystem_apply (u : Unit) : boussinesqSystem u = boussinesqEq := by rfl

/-- The `(1, 1, 1)`-reduction sends `hirotaMiwaEq` to `boussinesqEq` (`main2.tex:1027-1030`). -/
theorem reduce111Hom_hirotaMiwaEq : reduce111Hom hirotaMiwaEq = boussinesqEq := by
  rw [hirotaMiwaEq_def, boussinesqEq_def]
  simp only [map_sub, map_mul, reduce111Hom_X]
  norm_num; ring

/-- Shifted version: `reduce111Hom` sends any translate of `hirotaMiwaEq` to the corresponding
translate of `boussinesqEq`. -/
theorem reduce111Hom_shift3D_hirotaMiwaEq (l m n : ℤ) :
    reduce111Hom (shift3DAlgEquiv ℚ l m n hirotaMiwaEq) =
      shift2DAlgEquiv ℚ (l - m) (n - m) boussinesqEq := by
  rw [shift3DAlgEquiv_hirotaMiwaEq, shift2DAlgEquiv_boussinesqEq]
  simp only [map_sub, map_mul, reduce111Hom_X]
  rw [show l - (m + 1) + 1 = l - m by ring, show n - (m + 1) + 1 = n - m by ring,
    show l + 1 - m + 1 = l - m + 2 by ring, show n + 1 - m + 1 = n - m + 2 by ring,
    show n + 1 - (m + 1) + 1 = n - m + 1 by ring, show l + 1 - (m + 1) + 1 = l - m + 1 by ring]
  ring

/-- `(1, 1, 1)`-reduction of a 3D exchange matrix at slice `m₀`, matching
`∑ᶠ t : ℤ, B (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2 + t)` for unit-step slab quivers. -/
def bsqReduce111 (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (m₀ : ℤ) (u v : ℤ × ℤ) : ℤ :=
  ∑ t ∈ Finset.Icc (-5 : ℤ) 5, B (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2 + t)

theorem bsqReduce111_def (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (m₀ : ℤ) (u v : ℤ × ℤ) :
    bsqReduce111 B m₀ u v =
      ∑ t ∈ Finset.Icc (-5 : ℤ) 5, B (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2 + t) := by rfl

theorem bsqReduce111_eq_finsum (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0) (m₀ : ℤ) (u v : ℤ × ℤ) :
    bsqReduce111 (slabQuiverOf rule c₂ c₃ sMin sMax) m₀ u v =
      ∑ᶠ t : ℤ, slabQuiverOf rule c₂ c₃ sMin sMax (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2 + t) := by
  rw [bsqReduce111_def]; symm
  refine finsum_eq_sum_of_support_subset _ fun t ht ↦ ?_
  rw [Function.mem_support] at ht; by_contra hmem
  simp only [Finset.coe_Icc, Set.mem_Icc, not_and, not_le] at hmem
  exact ht (slabQuiverOf_eq_zero_of_large rule c₂ c₃ sMin sMax hbd _ _ (by dsimp only; omega))

/-- Bijection `x_{4k+r} ↦ σ_{k + r}^{-k}` (`0 ≤ r < 4`) onto the strip `0 ≤ l + n ≤ 3`. -/
def bsqToLattice (i : ℤ) : ℤ × ℤ := (i / 4 + i % 4, -(i / 4))

theorem bsqToLattice_def (i : ℤ) : bsqToLattice i = (i / 4 + i % 4, -(i / 4)) := by rfl

/-- Inverse map `(l, n) ↦ l - 3 * n` from the strip `0 ≤ l + n ≤ 3` to `ℤ`. -/
def bsqFromLattice (u : ℤ × ℤ) : ℤ := u.1 - 3 * u.2

theorem bsqFromLattice_def (u : ℤ × ℤ) : bsqFromLattice u = u.1 - 3 * u.2 := by rfl

theorem bsqToLattice_mem_strip (i : ℤ) :
    0 ≤ (bsqToLattice i).1 + (bsqToLattice i).2 ∧
      (bsqToLattice i).1 + (bsqToLattice i).2 ≤ 3 := by
  rw [bsqToLattice_def]; omega

theorem bsqFromLattice_bsqToLattice (i : ℤ) : bsqFromLattice (bsqToLattice i) = i := by
  rw [bsqFromLattice_def, bsqToLattice_def]; omega

theorem bsqToLattice_bsqFromLattice {u : ℤ × ℤ} (h0 : 0 ≤ u.1 + u.2) (h3 : u.1 + u.2 ≤ 3) :
    bsqToLattice (bsqFromLattice u) = u := by
  rw [bsqToLattice_def, bsqFromLattice_def]
  ext <;> dsimp only <;> omega

theorem bsqToLattice_injective : Function.Injective bsqToLattice :=
  Function.LeftInverse.injective bsqFromLattice_bsqToLattice

/-- Exchange matrix `B` of the 1D reduced discrete Boussinesq quiver (`main2.tex:1034-1084`). -/
def bsqMatrix1D : Matrix ℤ ℤ ℤ := fun i j ↦
  let d := j - i
  if i % 4 = 0 then if d = -3 ∨ d = -1 then 1 else if d = -5 ∨ d = 1 then -1 else 0
  else if i % 4 = 1 ∨ i % 4 = 2 then
    if d = -3 ∨ d = -1 ∨ d = 4 then 1 else if d = -4 ∨ d = 1 ∨ d = 3 then -1 else 0
  else if d = -1 ∨ d = 5 then 1 else if d = 1 ∨ d = 3 then -1 else 0

theorem bsqMatrix1D_def (i j : ℤ) :
    bsqMatrix1D i j =
      let d := j - i
      if i % 4 = 0 then if d = -3 ∨ d = -1 then 1 else if d = -5 ∨ d = 1 then -1 else 0
      else if i % 4 = 1 ∨ i % 4 = 2 then
        if d = -3 ∨ d = -1 ∨ d = 4 then 1 else if d = -4 ∨ d = 1 ∨ d = 3 then -1 else 0
      else if d = -1 ∨ d = 5 then 1 else if d = 1 ∨ d = 3 then -1 else 0 := by rfl

theorem bsqMatrix1D_skew : IsSkewSymmetricMatrix bsqMatrix1D := by
  rw [isSkewSymmetricMatrix_iff]
  intro i j
  by_cases hoff : -5 ≤ j - i ∧ j - i ≤ 5
  · have hrb : 0 ≤ i % 4 ∧ i % 4 ≤ 3 := by omega
    set r : ℤ := i % 4
    set off : ℤ := j - i
    have hr_eq : i % 4 = r := rfl
    have hoff_eq : j - i = off := rfl
    have hjmod : j % 4 = (r + off) % 4 := by omega
    have hji : i - j = -off := by ring
    rw [bsqMatrix1D_def, bsqMatrix1D_def]
    simp only [hr_eq, hoff_eq, hjmod, hji]
    have hfin : ∀ r' ∈ Finset.Icc (0 : ℤ) 3, ∀ off' ∈ Finset.Icc (-5 : ℤ) 5,
        (if r' = 0 then
            if off' = -3 ∨ off' = -1 then 1 else if off' = -5 ∨ off' = 1 then -1 else 0
          else if r' = 1 ∨ r' = 2 then
            if off' = -3 ∨ off' = -1 ∨ off' = 4 then 1
            else if off' = -4 ∨ off' = 1 ∨ off' = 3 then -1 else 0
          else if off' = -1 ∨ off' = 5 then 1 else if off' = 1 ∨ off' = 3 then -1 else 0) =
        -(if (r' + off') % 4 = 0 then
            if -off' = -3 ∨ -off' = -1 then 1 else if -off' = -5 ∨ -off' = 1 then -1 else 0
          else if (r' + off') % 4 = 1 ∨ (r' + off') % 4 = 2 then
            if -off' = -3 ∨ -off' = -1 ∨ -off' = 4 then 1
            else if -off' = -4 ∨ -off' = 1 ∨ -off' = 3 then -1 else 0
          else if -off' = -1 ∨ -off' = 5 then 1
          else if -off' = 1 ∨ -off' = 3 then -1 else 0) := by decide
    exact hfin r (Finset.mem_Icc.mpr hrb) off (Finset.mem_Icc.mpr hoff)
  · rw [bsqMatrix1D_def, bsqMatrix1D_def]
    dsimp only
    split_ifs <;> omega

theorem bsqMatrix1D_eq_zero_of_large {i j : ℤ} (h : 5 < |j - i|) : bsqMatrix1D i j = 0 := by
  rw [lt_abs] at h
  rw [bsqMatrix1D_def]; dsimp only; split_ifs <;> omega

theorem bsqMatrix1D_locallyFinite : IsLocallyFiniteMatrix bsqMatrix1D := by
  refine isLocallyFiniteMatrix_of_skew bsqMatrix1D_skew fun j ↦ ?_
  refine (Finset.Icc (j - 5) (j + 5)).finite_toSet.subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq] at hi
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  exact hi (bsqMatrix1D_eq_zero_of_large (lt_abs.mpr (by omega)))

/-- The `(1, 1, 1)`-reduction of `bsqQuiver3D` at `m₀ = 1` reproduces `bsqMatrix1D`
(`main2.tex:1034-1084`) identically. -/
theorem bsqQuiver3D_reduce111_eq_bsqMatrix1D (i j : ℤ) :
    bsqReduce111 bsqQuiver3D 1 (bsqToLattice i) (bsqToLattice j) = bsqMatrix1D i j := by
  have hr_bd : 0 ≤ i % 4 ∧ i % 4 ≤ 3 := by omega
  by_cases hoff : -6 ≤ j - i ∧ j - i ≤ 6
  · set r : ℤ := i % 4
    set off : ℤ := j - i
    have hr_eq : i % 4 = r := rfl
    have hoff_eq : j - i = off := rfl
    have hjdiv : j / 4 = i / 4 + (r + off) / 4 := by omega
    have hjmod : j % 4 = (r + off) % 4 := by omega
    rw [bsqReduce111_def, bsqMatrix1D_def]
    simp only [bsqQuiver3D_def, slabQuiverOf_apply, bsqToLattice_def, slabLevelFn_apply,
      hjdiv, hjmod, hr_eq, hoff_eq]
    have hs : (i / 4 + r) + -2 * 1 + 1 * -(i / 4) = r - 2 := by ring
    have hd1 : ∀ t : ℤ, (i / 4 + (r + off) / 4 + (r + off) % 4 + t) - (i / 4 + r) =
        (r + off) / 4 + (r + off) % 4 - r + t := fun t ↦ by ring
    have hd2 : ∀ t : ℤ, 1 + t - 1 = t := fun t ↦ by ring
    have hd3 : ∀ t : ℤ, -(i / 4 + (r + off) / 4) + t - -(i / 4) =
        -((r + off) / 4) + t := fun t ↦ by ring
    simp_rw [hs, hd1, hd2, hd3]
    have hfin : ∀ r' ∈ Finset.Icc (0 : ℤ) 3, ∀ off' ∈ Finset.Icc (-6 : ℤ) 6,
        (∑ t ∈ Finset.Icc (-5 : ℤ) 5, slabMatrixFormula bsqQuiver3DRule (-2) 1 (-2) 1 (r' - 2)
          ((r' + off') / 4 + (r' + off') % 4 - r' + t, t, -((r' + off') / 4) + t)) =
        if r' = 0 then
          if off' = -3 ∨ off' = -1 then 1 else if off' = -5 ∨ off' = 1 then -1 else 0
        else if r' = 1 ∨ r' = 2 then
          if off' = -3 ∨ off' = -1 ∨ off' = 4 then 1
          else if off' = -4 ∨ off' = 1 ∨ off' = 3 then -1 else 0
        else if off' = -1 ∨ off' = 5 then 1 else if off' = 1 ∨ off' = 3 then -1 else 0 := by
      decide
    exact hfin r (Finset.mem_Icc.mpr hr_bd) off (Finset.mem_Icc.mpr hoff)
  · rw [bsqReduce111_def, bsqMatrix1D_def]
    have hsum0 : (∑ t ∈ Finset.Icc (-5 : ℤ) 5,
        bsqQuiver3D ((bsqToLattice i).1, 1, (bsqToLattice i).2)
          ((bsqToLattice j).1 + t, 1 + t, (bsqToLattice j).2 + t)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦
        slabQuiverOf_eq_zero_of_large bsqQuiver3DRule (-2) 1 (-2) 1 bsqQuiver3DRule_bd _ _ ?_
      rw [bsqToLattice_def, bsqToLattice_def]; dsimp only; omega
    rw [hsum0]; dsimp only; split_ifs <;> omega

private theorem bsqMatrix1D_col_eq_finsum {R : Type*} [CommRing R] (f : ℤ → R) (j : ℤ) :
    (∑ᶠ m : ℤ, f m * (bsqMatrix1D m j : R)) =
      ∑ m ∈ Finset.Icc (j - 5) (j + 5), f m * (bsqMatrix1D m j : R) := by
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  rw [Function.mem_support] at hm
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnot
  have h0 : bsqMatrix1D m j = 0 := bsqMatrix1D_eq_zero_of_large (lt_abs.mpr (by omega))
  simp [h0] at hm

private theorem sum_Icc_neg5_5 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    (∑ x ∈ Finset.Icc (-5 : ℤ) 5, f x) =
      f (-5) + (f (-4) + (f (-3) + (f (-2) + (f (-1) + (f 0 +
        (f 1 + (f 2 + (f 3 + (f 4 + f 5))))))))) := by
  have hs : Finset.Icc (-5 : ℤ) 5 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by decide
  rw [hs]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

/-- Exact equivalence between `P * bsqMatrix1D = 0` and the four-equation system at
`main2.tex:1080-1083` (where `L1083` is the negation of column `4k + 3`). -/
theorem bsqMatrix1D_mul_eq_zero_iff (P : Matrix ℤ ℤ ℚ) :
    (∀ i j : ℤ, (∑ᶠ m : ℤ, P i m * (bsqMatrix1D m j : ℚ)) = 0) ↔
      (∀ i k : ℤ,
        P i (4 * k - 5) - P i (4 * k - 3) - P i (4 * k - 1) + P i (4 * k + 1) = 0 ∧
        P i (4 * k - 3) - P i (4 * k - 2) - P i (4 * k) + P i (4 * k + 2) +
          P i (4 * k + 4) - P i (4 * k + 5) = 0 ∧
        P i (4 * k - 2) - P i (4 * k - 1) - P i (4 * k + 1) + P i (4 * k + 3) +
          P i (4 * k + 5) - P i (4 * k + 6) = 0 ∧
        P i (4 * k + 2) - P i (4 * k + 4) - P i (4 * k + 6) + P i (4 * k + 8) = 0) := by
  have hcol : ∀ (i k : ℤ) (r : ℤ), 0 ≤ r → r < 4 →
      (∑ᶠ m : ℤ, P i m * (bsqMatrix1D m (4 * k + r) : ℚ)) =
        if r = 0 then P i (4 * k - 5) - P i (4 * k - 3) - P i (4 * k - 1) + P i (4 * k + 1)
        else if r = 1 then
          P i (4 * k - 3) - P i (4 * k - 2) - P i (4 * k) + P i (4 * k + 2) +
            P i (4 * k + 4) - P i (4 * k + 5)
        else if r = 2 then
          P i (4 * k - 2) - P i (4 * k - 1) - P i (4 * k + 1) + P i (4 * k + 3) +
            P i (4 * k + 5) - P i (4 * k + 6)
        else -(P i (4 * k + 2) - P i (4 * k + 4) - P i (4 * k + 6) + P i (4 * k + 8)) := by
    intro i k r hr0 hr4
    rw [bsqMatrix1D_col_eq_finsum]
    have hshift : ∑ m ∈ Finset.Icc (4 * k + r - 5) (4 * k + r + 5),
          P i m * (bsqMatrix1D m (4 * k + r) : ℚ) =
        ∑ d ∈ Finset.Icc (-5 : ℤ) 5,
          P i (4 * k + r + d) * (bsqMatrix1D (4 * k + r + d) (4 * k + r) : ℚ) := by
      refine Finset.sum_bij (fun m _ ↦ m - (4 * k + r)) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_)
        (fun d hd ↦ ⟨4 * k + r + d, ?_, by ring⟩) (fun m _ ↦ ?_)
      · simp only [Finset.mem_Icc] at hm ⊢; omega
      · omega
      · simp only [Finset.mem_Icc] at hd ⊢; omega
      · have heq : 4 * k + r + (m - (4 * k + r)) = m := by ring
        rw [heq]
    rw [hshift]
    have hmat : ∀ d ∈ Finset.Icc (-5 : ℤ) 5,
        bsqMatrix1D (4 * k + r + d) (4 * k + r) =
          let s := (r + d) % 4
          if s = 0 then if -d = -3 ∨ -d = -1 then 1 else if -d = -5 ∨ -d = 1 then -1 else 0
          else if s = 1 ∨ s = 2 then
            if -d = -3 ∨ -d = -1 ∨ -d = 4 then 1
            else if -d = -4 ∨ -d = 1 ∨ -d = 3 then -1 else 0
          else if -d = -1 ∨ -d = 5 then 1 else if -d = 1 ∨ -d = 3 then -1 else 0 := by
      intro d _
      rw [bsqMatrix1D_def]
      have hm : (4 * k + r + d) % 4 = (r + d) % 4 := by omega
      have hdiff : (4 * k + r) - (4 * k + r + d) = -d := by ring
      rw [hm, hdiff]
    have hsum : ∑ d ∈ Finset.Icc (-5 : ℤ) 5,
          P i (4 * k + r + d) * (bsqMatrix1D (4 * k + r + d) (4 * k + r) : ℚ) =
        ∑ d ∈ Finset.Icc (-5 : ℤ) 5, P i (4 * k + r + d) *
          ((let s := (r + d) % 4
            if s = 0 then if -d = -3 ∨ -d = -1 then 1 else if -d = -5 ∨ -d = 1 then -1 else 0
            else if s = 1 ∨ s = 2 then
              if -d = -3 ∨ -d = -1 ∨ -d = 4 then 1
              else if -d = -4 ∨ -d = 1 ∨ -d = 3 then -1 else 0
            else if -d = -1 ∨ -d = 5 then 1
            else if -d = 1 ∨ -d = 3 then -1 else 0 : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [hmat d hd]
    rw [hsum, sum_Icc_neg5_5]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl <;>
    · norm_num; ring
  constructor
  · intro h i k
    have h0 := hcol i k 0 (by omega) (by omega)
    have h1 := hcol i k 1 (by omega) (by omega)
    have h2 := hcol i k 2 (by omega) (by omega)
    have h3 := hcol i k 3 (by omega) (by omega)
    rw [h i (4 * k + 0)] at h0
    rw [h i (4 * k + 1)] at h1
    rw [h i (4 * k + 2)] at h2
    rw [h i (4 * k + 3)] at h3
    norm_num at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro h i j
    have hj : j = 4 * (j / 4) + j % 4 := by omega
    have hr0 : 0 ≤ j % 4 := by omega
    have hr4 : j % 4 < 4 := by omega
    rw [hj, hcol i (j / 4) (j % 4) hr0 hr4]
    rcases h i (j / 4) with ⟨e0, e1, e2, e3⟩
    split_ifs <;> simp [e0, e1, e2, e3]

/-- `bsqMatrix1D` has no row-finite left inverse: since every row of `bsqMatrix1D` sums to `0`,
summing row `0` of `M * bsqMatrix1D` over a sufficiently large finite interval yields `0 ≠ 1`. -/
theorem bsqMatrix1D_no_left_inverse (M : Matrix ℤ ℤ ℚ)
    (hfin : ∀ i : ℤ, Set.Finite { k | M i k ≠ 0 }) :
    ∃ i j : ℤ, (∑ᶠ k : ℤ, M i k * (bsqMatrix1D k j : ℚ)) ≠ if i = j then 1 else 0 := by
  by_contra hnot
  push Not at hnot
  rcases (hfin 0).bddAbove with ⟨U, hU⟩
  rcases (hfin 0).bddBelow with ⟨L, hL⟩
  let N : ℤ := max (max |U| |L|) 0 + 6
  have hUN : U ≤ N - 6 := by
    have h1 : U ≤ |U| := le_abs_self U
    have h2 : |U| ≤ max |U| |L| := le_max_left _ _
    have h3 : max |U| |L| ≤ max (max |U| |L|) 0 := le_max_left _ _
    dsimp only [N]; omega
  have hLN : -(N - 6) ≤ L := by
    have h1 : -|L| ≤ L := neg_abs_le L
    have h2 : |L| ≤ max |U| |L| := le_max_right _ _
    have h3 : max |U| |L| ≤ max (max |U| |L|) 0 := le_max_left _ _
    dsimp only [N]; omega
  have hrowsum : ∀ k : ℤ, -(N - 6) ≤ k ∧ k ≤ N - 6 →
      ∑ j ∈ Finset.Icc (-N) N, (bsqMatrix1D k j : ℚ) = 0 := by
    intro k hk
    have hfull : ∑ j ∈ Finset.Icc (k - 5) (k + 5), (bsqMatrix1D k j : ℚ) = 0 := by
      have hr : 0 ≤ k % 4 ∧ k % 4 < 4 := by omega
      have hshift : ∑ j ∈ Finset.Icc (k - 5) (k + 5), (bsqMatrix1D k j : ℚ) =
          ∑ d ∈ Finset.Icc (-5 : ℤ) 5, (bsqMatrix1D k (k + d) : ℚ) := by
        refine Finset.sum_bij (fun j _ ↦ j - k) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega)
          (fun d hd ↦ ⟨k + d, ?_, by ring⟩) (fun j _ ↦ ?_)
        · simp only [Finset.mem_Icc] at hj ⊢; omega
        · simp only [Finset.mem_Icc] at hd ⊢; omega
        · have heq : k + (j - k) = j := by ring
          rw [heq]
      rw [hshift]
      have hsub : ∀ d ∈ Finset.Icc (-5 : ℤ) 5, (bsqMatrix1D k (k + d) : ℚ) =
          ((if k % 4 = 0 then
              if d = -3 ∨ d = -1 then 1 else if d = -5 ∨ d = 1 then -1 else 0
            else if k % 4 = 1 ∨ k % 4 = 2 then
              if d = -3 ∨ d = -1 ∨ d = 4 then 1
              else if d = -4 ∨ d = 1 ∨ d = 3 then -1 else 0
            else if d = -1 ∨ d = 5 then 1 else if d = 1 ∨ d = 3 then -1 else 0 : ℤ) : ℚ) := by
        intro d _
        rw [bsqMatrix1D_def]
        have hd : (k + d) - k = d := by ring
        rw [hd]
      rw [Finset.sum_congr rfl hsub, sum_Icc_neg5_5]
      have hk_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk_cases with h | h | h | h <;>
      · simp only [h]
        norm_num
    have heq_sum : ∑ j ∈ Finset.Icc (-N) N, (bsqMatrix1D k j : ℚ) =
        ∑ j ∈ Finset.Icc (k - 5) (k + 5), (bsqMatrix1D k j : ℚ) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢
        exact ⟨by linarith [hk.1, hj.1], by linarith [hk.2, hj.2]⟩
      · intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hj
        rw [bsqMatrix1D_eq_zero_of_large (lt_abs.mpr (by omega)), Int.cast_zero]
    rw [heq_sum, hfull]
  have h1 : (∑ j ∈ Finset.Icc (-N) N, ∑ᶠ k : ℤ, M 0 k * (bsqMatrix1D k j : ℚ)) = 1 := by
    have heq : (∑ j ∈ Finset.Icc (-N) N, ∑ᶠ k : ℤ, M 0 k * (bsqMatrix1D k j : ℚ)) =
        ∑ j ∈ Finset.Icc (-N) N, (if (0 : ℤ) = j then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ hnot 0 j
    rw [heq, Finset.sum_ite_eq]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-N) N := by
      rw [Finset.mem_Icc]; dsimp only [N]; constructor <;> omega
    simp [h0mem]
  have h2 : (∑ j ∈ Finset.Icc (-N) N, ∑ᶠ k : ℤ, M 0 k * (bsqMatrix1D k j : ℚ)) = 0 := by
    have hbox : ∀ j : ℤ, (∑ᶠ k : ℤ, M 0 k * (bsqMatrix1D k j : ℚ)) =
        ∑ k ∈ Finset.Icc (-(N - 6)) (N - 6), M 0 k * (bsqMatrix1D k j : ℚ) := by
      intro j
      refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
      rw [Function.mem_support] at hk
      have hmk : M 0 k ≠ 0 := by intro h0; simp [h0] at hk
      have hlo : L ≤ k := hL hmk
      have hhi : k ≤ U := hU hmk
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    rw [Finset.sum_congr rfl fun j _ ↦ hbox j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.mul_sum, hrowsum k hk, mul_zero]
  linarith

end Reduction111

section BoussinesqHamiltonianClassification

/-- Piecewise-linear integer step `⌊(m + 1) / 3⌋` (`bsqPiecewiseStep m` is the unique `q` with
`-1 ≤ m - 3 * q ≤ 1`). -/
def bsqPiecewiseStep (m : ℤ) : ℤ := (m + 1) / 3

theorem bsqPiecewiseStep_def (m : ℤ) : bsqPiecewiseStep m = (m + 1) / 3 := by rfl

theorem bsqPiecewiseStep_bounds (m : ℤ) :
    -1 ≤ m - 3 * bsqPiecewiseStep m ∧ m - 3 * bsqPiecewiseStep m ≤ 1 := by
  rw [bsqPiecewiseStep_def]; omega

theorem bsqPiecewiseStep_unique {m q : ℤ} (hlo : -1 ≤ m - 3 * q) (hhi : m - 3 * q ≤ 1) :
    q = bsqPiecewiseStep m := by
  rw [bsqPiecewiseStep_def]; omega

@[simp]
theorem bsqPiecewiseStep_neg (m : ℤ) : bsqPiecewiseStep (-m) = -bsqPiecewiseStep m := by
  symm
  refine bsqPiecewiseStep_unique ?_ ?_ <;> have h := bsqPiecewiseStep_bounds m <;> omega

@[simp]
theorem bsqPiecewiseStep_zero : bsqPiecewiseStep 0 = 0 := by
  rw [bsqPiecewiseStep_def]; omega

@[simp]
theorem bsqPiecewiseStep_one : bsqPiecewiseStep 1 = 0 := by
  rw [bsqPiecewiseStep_def]; omega

@[simp]
theorem bsqPiecewiseStep_two : bsqPiecewiseStep 2 = 1 := by
  rw [bsqPiecewiseStep_def]; omega

theorem bsqPiecewiseStep_recurrence (m : ℤ) :
    bsqPiecewiseStep m + bsqPiecewiseStep (m - 4) =
      bsqPiecewiseStep (m - 1) + bsqPiecewiseStep (m - 3) := by
  simp only [bsqPiecewiseStep_def]; omega

/-- General 3-parameter log-canonical coefficient matrix for `\eqref{equ:reduction111}`:
`c₁ * (l' - l) + c₂ * (n' - n) + c₃ * bsqPiecewiseStep (l' + n' - l - n)`. -/
def bsqPoissonCoeff (c₁ c₂ c₃ : ℚ) (u v : ℤ × ℤ) : ℚ :=
  c₁ * ((v.1 - u.1 : ℤ) : ℚ) + c₂ * ((v.2 - u.2 : ℤ) : ℚ) +
    c₃ * (bsqPiecewiseStep (v.1 + v.2 - u.1 - u.2) : ℚ)

theorem bsqPoissonCoeff_def (c₁ c₂ c₃ : ℚ) (u v : ℤ × ℤ) :
    bsqPoissonCoeff c₁ c₂ c₃ u v =
      c₁ * ((v.1 - u.1 : ℤ) : ℚ) + c₂ * ((v.2 - u.2 : ℤ) : ℚ) +
        c₃ * (bsqPiecewiseStep (v.1 + v.2 - u.1 - u.2) : ℚ) := by rfl

theorem bsqPoissonCoeff_self (c₁ c₂ c₃ : ℚ) (u : ℤ × ℤ) :
    bsqPoissonCoeff c₁ c₂ c₃ u u = 0 := by
  rw [bsqPoissonCoeff_def]
  have h1 : u.1 - u.1 = 0 := sub_self u.1
  have h2 : u.2 - u.2 = 0 := sub_self u.2
  have h3 : u.1 + u.2 - u.1 - u.2 = 0 := by ring
  rw [h1, h2, h3, bsqPiecewiseStep_zero]
  simp

theorem bsqPoissonCoeff_skew (c₁ c₂ c₃ : ℚ) (u v : ℤ × ℤ) :
    bsqPoissonCoeff c₁ c₂ c₃ u v = -bsqPoissonCoeff c₁ c₂ c₃ v u := by
  rw [bsqPoissonCoeff_def, bsqPoissonCoeff_def]
  have h1 : u.1 - v.1 = -(v.1 - u.1) := by ring
  have h2 : u.2 - v.2 = -(v.2 - u.2) := by ring
  have h3 : u.1 + u.2 - v.1 - v.2 = -(v.1 + v.2 - u.1 - u.2) := by ring
  rw [h1, h2, h3, bsqPiecewiseStep_neg]
  push_cast; ring

theorem bsqPoissonCoeff_traninvariant (c₁ c₂ c₃ : ℚ) (dl dn : ℤ) (u v : ℤ × ℤ) :
    bsqPoissonCoeff c₁ c₂ c₃ (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) =
      bsqPoissonCoeff c₁ c₂ c₃ u v := by
  rw [bsqPoissonCoeff_def, bsqPoissonCoeff_def]
  have h1 : (v.1 + dl) - (u.1 + dl) = v.1 - u.1 := by ring
  have h2 : (v.2 + dn) - (u.2 + dn) = v.2 - u.2 := by ring
  have h3 : (v.1 + dl) + (v.2 + dn) - (u.1 + dl) - (u.2 + dn) = v.1 + v.2 - u.1 - u.2 := by ring
  rw [h1, h2, h3]

/-- Every `(c₁, c₂, c₃)` defines a valid Hamiltonian structure of `\eqref{equ:reduction111}`. -/
theorem isHamiltonianStructure2D_bsqPoissonCoeff (c₁ c₂ c₃ : ℚ) :
    IsHamiltonianStructure2D ℚ boussinesqSystem
      (logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff c₁ c₂ c₃)) := by
  have hB : (logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff c₁ c₂ c₃)).IsPoissonBracket :=
    isPoissonBracket_logCanonicalBracket _
      (bsqPoissonCoeff_self c₁ c₂ c₃) (bsqPoissonCoeff_skew c₁ c₂ c₃)
  have hT : IsTranslationInvariantBracket2D ℚ
      (logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff c₁ c₂ c₃)) :=
    isTranslationInvariantBracket2D_logCanonicalBracket _
      (bsqPoissonCoeff_traninvariant c₁ c₂ c₃)
  rw [isHamiltonianStructure2D_iff_generators boussinesqSystem hB hT]
  intro _ x
  rw [boussinesqSystem_apply, boussinesqEq_def]
  simp only [map_sub, LinearMap.sub_apply, logCanonicalBracket_mul_left, logCanonicalBracket_X_X]
  have hsum : bsqPoissonCoeff c₁ c₂ c₃ (2, 2) x + bsqPoissonCoeff c₁ c₂ c₃ (0, 0) x =
      bsqPoissonCoeff c₁ c₂ c₃ (1, 0) x + bsqPoissonCoeff c₁ c₂ c₃ (1, 2) x ∧
      bsqPoissonCoeff c₁ c₂ c₃ (2, 2) x + bsqPoissonCoeff c₁ c₂ c₃ (0, 0) x =
        bsqPoissonCoeff c₁ c₂ c₃ (0, 1) x + bsqPoissonCoeff c₁ c₂ c₃ (2, 1) x := by
    simp only [bsqPoissonCoeff_def]
    have hs1 : bsqPiecewiseStep (x.1 + x.2 - 2 - 2) + bsqPiecewiseStep (x.1 + x.2 - 0 - 0) =
        bsqPiecewiseStep (x.1 + x.2 - 1 - 0) + bsqPiecewiseStep (x.1 + x.2 - 1 - 2) := by
      rw [show x.1 + x.2 - 2 - 2 = (x.1 + x.2) - 4 by ring, show x.1 + x.2 - 0 - 0 = x.1 + x.2
          by ring, show x.1 + x.2 - 1 - 0 = (x.1 + x.2) - 1 by ring,
        show x.1 + x.2 - 1 - 2 = (x.1 + x.2) - 3 by ring,
        add_comm (bsqPiecewiseStep ((x.1 + x.2) - 4)), bsqPiecewiseStep_recurrence]
    have hs2 : bsqPiecewiseStep (x.1 + x.2 - 2 - 2) + bsqPiecewiseStep (x.1 + x.2 - 0 - 0) =
        bsqPiecewiseStep (x.1 + x.2 - 0 - 1) + bsqPiecewiseStep (x.1 + x.2 - 2 - 1) := by
      rw [show x.1 + x.2 - 2 - 2 = (x.1 + x.2) - 4 by ring, show x.1 + x.2 - 0 - 0 = x.1 + x.2
          by ring, show x.1 + x.2 - 0 - 1 = (x.1 + x.2) - 1 by ring,
        show x.1 + x.2 - 2 - 1 = (x.1 + x.2) - 3 by ring,
        add_comm (bsqPiecewiseStep ((x.1 + x.2) - 4)), bsqPiecewiseStep_recurrence]
    have hs1Q : (bsqPiecewiseStep (x.1 + x.2 - 2 - 2) : ℚ) +
        (bsqPiecewiseStep (x.1 + x.2 - 0 - 0) : ℚ) =
        (bsqPiecewiseStep (x.1 + x.2 - 1 - 0) : ℚ) +
        (bsqPiecewiseStep (x.1 + x.2 - 1 - 2) : ℚ) := by exact_mod_cast hs1
    have hs2Q : (bsqPiecewiseStep (x.1 + x.2 - 2 - 2) : ℚ) +
        (bsqPiecewiseStep (x.1 + x.2 - 0 - 0) : ℚ) =
        (bsqPiecewiseStep (x.1 + x.2 - 0 - 1) : ℚ) +
        (bsqPiecewiseStep (x.1 + x.2 - 2 - 1) : ℚ) := by exact_mod_cast hs2
    push_cast
    constructor
    · linear_combination c₃ * hs1Q
    · linear_combination c₃ * hs2Q
  let k : ℚ := bsqPoissonCoeff c₁ c₂ c₃ (2, 2) x + bsqPoissonCoeff c₁ c₂ c₃ (0, 0) x
  have hk1 : bsqPoissonCoeff c₁ c₂ c₃ (1, 0) x + bsqPoissonCoeff c₁ c₂ c₃ (1, 2) x = k :=
    hsum.1.symm
  have hk2 : bsqPoissonCoeff c₁ c₂ c₃ (0, 1) x + bsqPoissonCoeff c₁ c₂ c₃ (2, 1) x = k :=
    hsum.2.symm
  have hfac :
      (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (2, 2) x) * MvPolynomial.X (2, 2) *
          MvPolynomial.X x * MvPolynomial.X (0, 0) +
        MvPolynomial.X (2, 2) * (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (0, 0) x) *
          MvPolynomial.X (0, 0) * MvPolynomial.X x)) -
      (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (1, 0) x) * MvPolynomial.X (1, 0) *
          MvPolynomial.X x * MvPolynomial.X (1, 2) +
        MvPolynomial.X (1, 0) * (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (1, 2) x) *
          MvPolynomial.X (1, 2) * MvPolynomial.X x)) -
      (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (0, 1) x) * MvPolynomial.X (0, 1) *
          MvPolynomial.X x * MvPolynomial.X (2, 1) +
        MvPolynomial.X (0, 1) * (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (2, 1) x) *
          MvPolynomial.X (2, 1) * MvPolynomial.X x)) =
      (MvPolynomial.C k * MvPolynomial.X x) *
        (MvPolynomial.X (2, 2) * MvPolynomial.X (0, 0) -
          MvPolynomial.X (1, 0) * MvPolynomial.X (1, 2) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1)) := by
    have hmap0 : (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (2, 2) x) +
        MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (0, 0) x) : MvPolynomial (ℤ × ℤ) ℚ) =
        MvPolynomial.C k := by
      rw [← map_add]
    have hmap1 : (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (1, 0) x) +
        MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (1, 2) x) : MvPolynomial (ℤ × ℤ) ℚ) =
        MvPolynomial.C k := by
      rw [← map_add, hk1]
    have hmap2 : (MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (0, 1) x) +
        MvPolynomial.C (bsqPoissonCoeff c₁ c₂ c₃ (2, 1) x) : MvPolynomial (ℤ × ℤ) ℚ) =
        MvPolynomial.C k := by
      rw [← map_add, hk2]
    linear_combination
      (MvPolynomial.X (2, 2) * MvPolynomial.X (0, 0) * MvPolynomial.X x) * hmap0 -
      (MvPolynomial.X (1, 0) * MvPolynomial.X (1, 2) * MvPolynomial.X x) * hmap1 -
      (MvPolynomial.X (0, 1) * MvPolynomial.X (2, 1) * MvPolynomial.X x) * hmap2
  rw [hfac]
  exact (diffEqIdeal2D ℚ boussinesqSystem).mul_mem_left _
    (by rw [← boussinesqEq_def]; exact mem_diffEqIdeal2D_self ℚ boussinesqSystem ())

/-- Specialization `c₁ = c₂ = a₀, c₃ = 0` matching the explicit formula at
`main2.tex:1100-1102`. -/
theorem isHamiltonianStructure2D_boussinesq_paper (a₀ : ℚ) :
    IsHamiltonianStructure2D ℚ boussinesqSystem
      (logCanonicalBracket ℚ (ℤ × ℤ)
        (fun u v ↦ a₀ * ((v.2 + v.1 - u.2 - u.1 : ℤ) : ℚ))) := by
  have hfun : (fun u v : ℤ × ℤ ↦ a₀ * ((v.2 + v.1 - u.2 - u.1 : ℤ) : ℚ)) =
      bsqPoissonCoeff a₀ a₀ 0 := by
    funext u v
    rw [bsqPoissonCoeff_def]
    push_cast; ring
  rw [hfun]
  exact isHamiltonianStructure2D_bsqPoissonCoeff a₀ a₀ 0

private def triInt (n : ℤ) : ℤ :=
  if n % 2 = 0 then (n / 2) * (n - 1) else n * ((n - 1) / 2)

private theorem triInt_step (n : ℤ) : triInt (n + 1) - triInt n = n := by
  simp only [triInt]
  set q : ℤ := n / 2
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have hn_eq : n = 2 * q := by omega
    have hq1 : (n + 1 - 1) / 2 = q := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn)), hq1, hn_eq]
    ring
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hn_eq : n = 2 * q + 1 := by omega
    have hq1 : (n + 1) / 2 = q + 1 := by omega
    have hq2 : (n - 1) / 2 = q := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)), hq1, hq2, hn_eq]
    ring

private theorem triInt_two_step (n : ℤ) : triInt (n + 2) + triInt n = 2 * triInt (n + 1) + 1 := by
  have h1 := triInt_step (n + 1)
  have h2 := triInt_step n
  rw [show n + 1 + 1 = n + 2 by ring] at h1
  omega

private theorem bsq_linear_relations_of_hamiltonian {p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ}
    (hH : IsHamiltonianStructure2D ℚ boussinesqSystem (logCanonicalBracket ℚ (ℤ × ℤ) p)) :
    (∀ u, p u u = 0) ∧
      (∀ u v, p u v = -p v u) ∧
      (∀ dl dn u v, p (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) = p u v) ∧
      ∀ l n : ℤ,
        p (0, 0) (l, n) + p (0, 0) (l - 2, n - 2) =
          p (0, 0) (l - 1, n) + p (0, 0) (l - 1, n - 2) ∧
        p (0, 0) (l, n) + p (0, 0) (l - 2, n - 2) =
          p (0, 0) (l, n - 1) + p (0, 0) (l - 2, n - 1) := by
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
  let I₂ : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 2 - Polynomial.X - 1}
  let mk₂ : Polynomial ℚ →+* (Polynomial ℚ ⧸ I₂) := Ideal.Quotient.mk I₂
  let T₂ : Polynomial ℚ ⧸ I₂ := mk₂ Polynomial.X
  have hT₂_sq : T₂ ^ 2 = T₂ + 1 := by
    have hz : mk₂ (Polynomial.X ^ 2 - Polynomial.X - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have heq : T₂ ^ 2 - (T₂ + 1) = 0 := by
      simpa only [map_sub, map_pow, map_one, T₂] using (show _ = (0 : Polynomial ℚ ⧸ I₂) by
        rw [← hz]; simp only [map_sub, map_pow, map_one]; ring)
    exact sub_eq_zero.mp heq
  let uT₂ : (Polynomial ℚ ⧸ I₂)ˣ :=
    { val := T₂
      inv := T₂ - 1
      val_inv := by linear_combination hT₂_sq
      inv_val := by linear_combination hT₂_sq }
  let ev₂ : MvPolynomial (ℤ × ℤ) ℚ →+* (Polynomial ℚ ⧸ I₂) :=
    MvPolynomial.eval₂Hom (mk₂.comp Polynomial.C)
      (fun q ↦ ((uT₂ ^ (q.1 * (q.1 - 1) + triInt q.2) : (Polynomial ℚ ⧸ I₂)ˣ) :
        Polynomial ℚ ⧸ I₂))
  have hev₂_X : ∀ l n : ℤ,
      ev₂ (MvPolynomial.X (l, n)) =
        ((uT₂ ^ (l * (l - 1) + triInt n) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) :=
    fun l n ↦ MvPolynomial.eval₂Hom_X' _ _ (l, n)
  have hev₂_C : ∀ c : ℚ, ev₂ (MvPolynomial.C c) = mk₂ (Polynomial.C c) :=
    fun c ↦ MvPolynomial.eval₂Hom_C _ _ c
  have hker : diffEqIdeal2D ℚ boussinesqSystem ≤ RingHom.ker ev₂ := by
    rw [diffEqIdeal2D_def, Ideal.span_le]
    rintro _ ⟨_, dl, dn, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, boussinesqSystem_apply, shift2DAlgEquiv_boussinesqEq]
    simp only [map_sub, map_mul, hev₂_X]
    let E : ℤ := 2 * dl * (dl + 1) + 2 * triInt (dn + 1)
    have ht := triInt_two_step dn
    have e1 : (dl + 2) * (dl + 2 - 1) + triInt (dn + 2) + (dl * (dl - 1) + triInt dn) = E + 3 := by
      dsimp only [E]; linarith
    have e2 : (dl + 1) * (dl + 1 - 1) + triInt dn + ((dl + 1) * (dl + 1 - 1) + triInt (dn + 2)) =
        E + 1 := by
      dsimp only [E]; linarith
    have e3 : dl * (dl - 1) + triInt (dn + 1) + ((dl + 2) * (dl + 2 - 1) + triInt (dn + 1)) =
        E + 2 := by
      dsimp only [E]; linarith
    have hp1 : ((uT₂ ^ ((dl + 2) * (dl + 2 - 1) + triInt (dn + 2)) :
          (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
          ((uT₂ ^ (dl * (dl - 1) + triInt dn) : (Polynomial ℚ ⧸ I₂)ˣ) :
            Polynomial ℚ ⧸ I₂) =
        ((uT₂ ^ E : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * T₂ ^ 3 := by
      rw [← Units.val_mul, ← zpow_add, e1, zpow_add, Units.val_mul, zpow_ofNat]
      rfl
    have hp2 : ((uT₂ ^ ((dl + 1) * (dl + 1 - 1) + triInt dn) :
          (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
          ((uT₂ ^ ((dl + 1) * (dl + 1 - 1) + triInt (dn + 2)) : (Polynomial ℚ ⧸ I₂)ˣ) :
            Polynomial ℚ ⧸ I₂) =
        ((uT₂ ^ E : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * T₂ := by
      rw [← Units.val_mul, ← zpow_add, e2, zpow_add_one, Units.val_mul]
    have hp3 : ((uT₂ ^ (dl * (dl - 1) + triInt (dn + 1)) :
          (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
          ((uT₂ ^ ((dl + 2) * (dl + 2 - 1) + triInt (dn + 1)) : (Polynomial ℚ ⧸ I₂)ˣ) :
            Polynomial ℚ ⧸ I₂) =
        ((uT₂ ^ E : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * T₂ ^ 2 := by
      rw [← Units.val_mul, ← zpow_add, e3, zpow_add, Units.val_mul, zpow_ofNat]
      rfl
    rw [hp1, hp2, hp3]
    linear_combination (((uT₂ ^ E : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * T₂) * hT₂_sq
  intro l n
  have hmem : logCanonicalBracket ℚ (ℤ × ℤ) p boussinesqEq (MvPolynomial.X (l, n)) ∈
      diffEqIdeal2D ℚ boussinesqSystem := by
    have hgen := (isHamiltonianStructure2D_iff_generators boussinesqSystem hB hT).mp hH () (l, n)
    simpa only [boussinesqSystem_apply] using hgen
  have hev0 := RingHom.mem_ker.mp (hker hmem)
  rw [boussinesqEq_def] at hev0
  simp only [map_sub, map_add, map_mul, LinearMap.sub_apply, logCanonicalBracket_mul_left,
    logCanonicalBracket_X_X, hev₂_X, hev₂_C] at hev0
  let A : ℚ := p (2, 2) (l, n) + p (0, 0) (l, n)
  let B : ℚ := p (1, 0) (l, n) + p (1, 2) (l, n)
  let C' : ℚ := p (0, 1) (l, n) + p (2, 1) (l, n)
  let ex : ℤ := l * (l - 1) + triInt n
  have hk1 : ((uT₂ ^ (2 * (2 - 1) + triInt 2) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
      ((uT₂ ^ (0 * (0 - 1) + triInt 0) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) = T₂ ^ 3 := by
    have he : (2 * (2 - 1) + triInt 2) + (0 * (0 - 1) + triInt 0 : ℤ) = 3 := by decide
    rw [← Units.val_mul, ← zpow_add, he, zpow_ofNat]; rfl
  have hk2 : ((uT₂ ^ (1 * (1 - 1) + triInt 0) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
      ((uT₂ ^ (1 * (1 - 1) + triInt 2) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) = T₂ := by
    have he : (1 * (1 - 1) + triInt 0) + (1 * (1 - 1) + triInt 2 : ℤ) = 1 := by decide
    rw [← Units.val_mul, ← zpow_add, he, zpow_one]
  have hk3 : ((uT₂ ^ (0 * (0 - 1) + triInt 1) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
      ((uT₂ ^ (2 * (2 - 1) + triInt 1) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) = T₂ ^ 2 := by
    have he : (0 * (0 - 1) + triInt 1) + (2 * (2 - 1) + triInt 1 : ℤ) = 2 := by decide
    rw [← Units.val_mul, ← zpow_add, he, zpow_ofNat]; rfl
  have hev1 : ((uT₂ ^ ex : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
      (mk₂ (Polynomial.C A) * T₂ ^ 3 - mk₂ (Polynomial.C B) * T₂ -
        mk₂ (Polynomial.C C') * T₂ ^ 2) = 0 := by
    have hA : mk₂ (Polynomial.C (p (2, 2) (l, n))) + mk₂ (Polynomial.C (p (0, 0) (l, n))) =
        mk₂ (Polynomial.C A) := by
      simp only [A, ← map_add]
    have hB : mk₂ (Polynomial.C (p (1, 0) (l, n))) + mk₂ (Polynomial.C (p (1, 2) (l, n))) =
        mk₂ (Polynomial.C B) := by
      simp only [B, ← map_add]
    have hC : mk₂ (Polynomial.C (p (0, 1) (l, n))) + mk₂ (Polynomial.C (p (2, 1) (l, n))) =
        mk₂ (Polynomial.C C') := by
      simp only [C', ← map_add]
    have hev0' : ((uT₂ ^ ex : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
        ((mk₂ (Polynomial.C (p (2, 2) (l, n))) + mk₂ (Polynomial.C (p (0, 0) (l, n)))) *
          (((uT₂ ^ (2 * (2 - 1) + triInt 2) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
           ((uT₂ ^ (0 * (0 - 1) + triInt 0) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂)) -
         (mk₂ (Polynomial.C (p (1, 0) (l, n))) + mk₂ (Polynomial.C (p (1, 2) (l, n)))) *
          (((uT₂ ^ (1 * (1 - 1) + triInt 0) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
           ((uT₂ ^ (1 * (1 - 1) + triInt 2) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂)) -
         (mk₂ (Polynomial.C (p (0, 1) (l, n))) + mk₂ (Polynomial.C (p (2, 1) (l, n)))) *
          (((uT₂ ^ (0 * (0 - 1) + triInt 1) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
           ((uT₂ ^ (2 * (2 - 1) + triInt 1) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂))) = 0 := by
      rw [← hev0]; ring
    rw [hA, hB, hC, hk1, hk2, hk3] at hev0'
    exact hev0'
  have hev2 : ((uT₂ ^ (ex + 1) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) *
      (mk₂ (Polynomial.C (A - B)) + mk₂ (Polynomial.C (A - C')) * T₂) = 0 := by
    have hu : ((uT₂ ^ (ex + 1) : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) =
        ((uT₂ ^ ex : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * T₂ := by
      rw [zpow_add_one, Units.val_mul]
    rw [hu, map_sub Polynomial.C, map_sub Polynomial.C, map_sub mk₂, map_sub mk₂]
    linear_combination hev1 -
      ((uT₂ ^ ex : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * mk₂ (Polynomial.C A) * T₂ * hT₂_sq
  have hred : mk₂ (Polynomial.C (A - B) + Polynomial.C (A - C') * Polynomial.X) = 0 := by
    have hmul := congrArg (fun z ↦
      (((uT₂ ^ (ex + 1))⁻¹ : (Polynomial ℚ ⧸ I₂)ˣ) : Polynomial ℚ ⧸ I₂) * z) hev2
    simp only [mul_zero, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul] at hmul
    simpa only [map_add, map_mul, T₂] using hmul
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hred
  rcases hred with ⟨q, hq⟩
  have hdegf : (Polynomial.C (A - B) + Polynomial.C (A - C') * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    refine max_le (by simp) ?_
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hdeg_mod : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  have hq0 : q = 0 := by
    by_contra hqne
    have hne_mod : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_mod; omega
    have hdeg_rhs : ((Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ) * q).natDegree ≥ 2 := by
      rw [Polynomial.natDegree_mul hne_mod hqne, hdeg_mod]; omega
    rw [hq] at hdegf; omega
  rw [hq0, mul_zero] at hq
  have hc0 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hq
  have hc1 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 1) hq
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_zero] at hc0 hc1
  norm_num at hc0 hc1
  have hAB : A = B := sub_eq_zero.mp hc0
  have hAC : A = C' := sub_eq_zero.mp hc1
  have t1 : p (2, 2) (l, n) = p (0, 0) (l - 2, n - 2) := by
    have he := htran (-2) (-2) (2, 2) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t2 : p (1, 0) (l, n) = p (0, 0) (l - 1, n) := by
    have he := htran (-1) 0 (1, 0) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t3 : p (1, 2) (l, n) = p (0, 0) (l - 1, n - 2) := by
    have he := htran (-1) (-2) (1, 2) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t4 : p (0, 1) (l, n) = p (0, 0) (l, n - 1) := by
    have he := htran 0 (-1) (0, 1) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  have t5 : p (2, 1) (l, n) = p (0, 0) (l - 2, n - 1) := by
    have he := htran (-2) (-1) (2, 1) (l, n)
    simpa [add_neg_cancel, ← sub_eq_add_neg] using he.symm
  dsimp only [A, B, C'] at hAB hAC
  rw [t1, t2, t3] at hAB
  rw [t1, t4, t5] at hAC
  exact ⟨by linarith, by linarith⟩

private theorem bsq_diff_zero_of_relations {d : ℤ × ℤ → ℚ}
    (h00 : d (0, 0) = 0) (h10 : d (1, 0) = 0) (h01 : d (0, 1) = 0) (h11 : d (1, 1) = 0)
    (hskew : ∀ l n : ℤ, d (-l, -n) = -d (l, n))
    (hE1 : ∀ l n : ℤ, d (l, n) + d (l - 2, n - 2) = d (l - 1, n) + d (l - 1, n - 2))
    (hE2 : ∀ l n : ℤ, d (l, n) + d (l - 2, n - 2) = d (l, n - 1) + d (l - 2, n - 1)) :
    ∀ l n : ℤ, d (l, n) = 0 := by
  have hm10 : d (-1, 0) = 0 := by have h := hskew 1 0; rw [neg_zero] at h; linarith
  have h0m1 : d (0, -1) = 0 := by have h := hskew 0 1; rw [neg_zero] at h; linarith
  have e12_1 := hE1 1 2
  have e12_2 := hE2 1 2
  have e21_1 := hE1 2 1
  have e21_2 := hE2 2 1
  have e22_1 := hE1 2 2
  have e22_2 := hE2 2 2
  have e20_1 := hE1 2 0
  have e20_2 := hE2 2 0
  have hskew_1m1 := hskew 1 (-1)
  have hskew_02 := hskew 0 2
  norm_num at e12_1 e12_2 e21_1 e21_2 e22_1 e22_2 e20_1 e20_2 hskew_1m1 hskew_02
  have h1m1 : d (1, -1) = 0 := by linarith
  have hm11 : d (-1, 1) = 0 := by linarith
  have h21 : d (2, 1) = 0 := by linarith
  have h20 : d (2, 0) = 0 := by linarith
  have h12 : d (1, 2) = 0 := by linarith
  have h02 : d (0, 2) = 0 := by linarith
  have h22 : d (2, 2) = 0 := by linarith
  have h1m2 : d (1, -2) = 0 := by linarith
  have h2m1 : d (2, -1) = 0 := by linarith
  have hbound : ∀ k : ℕ, 2 ≤ k →
      ∀ l n : ℤ, |l| ≤ (k : ℤ) → |n| ≤ (k : ℤ) →
        (l, n) ≠ ((k : ℤ), -(k : ℤ)) → (l, n) ≠ (-(k : ℤ), (k : ℤ)) → d (l, n) = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro l n hl hn hne1 hne2
      rw [abs_le] at hl hn
      have hl_cases : l = -2 ∨ l = -1 ∨ l = 0 ∨ l = 1 ∨ l = 2 := by omega
      have hn_cases : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hl_cases with rfl | rfl | rfl | rfl | rfl <;>
        rcases hn_cases with rfl | rfl | rfl | rfl | rfl
      · have h := hskew 2 2; linarith
      · have h := hskew 2 1; linarith
      · have h := hskew 2 0; rw [neg_zero] at h; linarith
      · have h := hskew 2 (-1); norm_num at h; linarith
      · exfalso; exact hne2 rfl
      · have h := hskew 1 2; linarith
      · have h := hskew 1 1; linarith
      · exact hm10
      · exact hm11
      · have h := hskew 1 (-2); norm_num at h; linarith
      · have h := hskew 0 2; rw [neg_zero] at h; linarith
      · exact h0m1
      · exact h00
      · exact h01
      · exact h02
      · exact h1m2
      · exact h1m1
      · exact h10
      · exact h11
      · exact h12
      · exfalso; exact hne1 rfl
      · exact h2m1
      · exact h20
      · exact h21
      · exact h22
    | succ k hk ih =>
      have hk2 : (2 : ℤ) ≤ k := by omega
      have hmid_col : ∀ n : ℤ, -(k : ℤ) + 3 ≤ n → n ≤ (k : ℤ) → d ((k : ℤ) + 1, n) = 0 := by
        intro n hn1 hn2
        have eq1 := hE1 ((k : ℤ) + 1) n
        have ha : ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 := by ring
        have hb : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
        rw [ha, hb] at eq1
        have z1 : d ((k : ℤ) - 1, n - 2) = 0 :=
          ih ((k : ℤ) - 1) (n - 2) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        have z2 : d ((k : ℤ), n) = 0 :=
          ih (k : ℤ) n (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        have z3 : d ((k : ℤ), n - 2) = 0 :=
          ih (k : ℤ) (n - 2) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        linarith
      have htop_right : d ((k : ℤ) + 1, (k : ℤ) + 1) = 0 := by
        have eq2 := hE2 ((k : ℤ) + 1) ((k : ℤ) + 1)
        have ha : ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 := by ring
        rw [ha, add_sub_cancel_right] at eq2
        have z1 : d ((k : ℤ) - 1, (k : ℤ) - 1) = 0 :=
          ih ((k : ℤ) - 1) ((k : ℤ) - 1) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        have z2 : d ((k : ℤ) + 1, (k : ℤ)) = 0 := hmid_col (k : ℤ) (by omega) (by omega)
        have z3 : d ((k : ℤ) - 1, (k : ℤ)) = 0 :=
          ih ((k : ℤ) - 1) (k : ℤ) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        linarith
      have hcol_m2 : d ((k : ℤ) + 1, -(k : ℤ) + 2) = 0 := by
        have eq2 := hE2 ((k : ℤ) + 1) (-(k : ℤ) + 3)
        have ha : ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 := by ring
        have hc : -(k : ℤ) + 3 - 1 = -(k : ℤ) + 2 := by ring
        have hd : -(k : ℤ) + 3 - 2 = -(k : ℤ) + 1 := by ring
        rw [ha, hc, hd] at eq2
        have z0 : d ((k : ℤ) + 1, -(k : ℤ) + 3) = 0 :=
          hmid_col (-(k : ℤ) + 3) (by omega) (by omega)
        have z1 : d ((k : ℤ) - 1, -(k : ℤ) + 1) = 0 :=
          ih ((k : ℤ) - 1) (-(k : ℤ) + 1) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        have z2 : d ((k : ℤ) - 1, -(k : ℤ) + 2) = 0 :=
          ih ((k : ℤ) - 1) (-(k : ℤ) + 2) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        linarith
      have hcorner1 : d ((k : ℤ), -(k : ℤ)) = 0 := by
        have eq1 := hE1 ((k : ℤ) + 1) (-(k : ℤ) + 2)
        have ha : ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 := by ring
        have hb : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
        have hc : -(k : ℤ) + 2 - 2 = -(k : ℤ) := by ring
        rw [ha, hb, hc] at eq1
        have z1 : d ((k : ℤ) - 1, -(k : ℤ)) = 0 :=
          ih ((k : ℤ) - 1) (-(k : ℤ)) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        have z2 : d ((k : ℤ), -(k : ℤ) + 2) = 0 :=
          ih (k : ℤ) (-(k : ℤ) + 2) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
        linarith
      have hcorner2 : d (-(k : ℤ), (k : ℤ)) = 0 := by
        have hs := hskew (k : ℤ) (-(k : ℤ))
        have heq : -(-(k : ℤ)) = (k : ℤ) := by ring
        rw [heq] at hs; linarith
      have ih_full : ∀ l n : ℤ, |l| ≤ (k : ℤ) → |n| ≤ (k : ℤ) → d (l, n) = 0 := by
        intro l n hl hn
        by_cases h1 : (l, n) = ((k : ℤ), -(k : ℤ))
        · simp only [Prod.mk.injEq] at h1; rw [h1.1, h1.2, hcorner1]
        · by_cases h2 : (l, n) = (-(k : ℤ), (k : ℤ))
          · simp only [Prod.mk.injEq] at h2; rw [h2.1, h2.2, hcorner2]
          · exact ih l n hl hn h1 h2
      have hcol_m1 : d ((k : ℤ) + 1, -(k : ℤ) + 1) = 0 := by
        have eq2 := hE2 ((k : ℤ) + 1) (-(k : ℤ) + 2)
        have ha : ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 := by ring
        have hc : -(k : ℤ) + 2 - 1 = -(k : ℤ) + 1 := by ring
        have hd : -(k : ℤ) + 2 - 2 = -(k : ℤ) := by ring
        rw [ha, hc, hd] at eq2
        have z1 := ih_full ((k : ℤ) - 1) (-(k : ℤ))
          (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        have z2 := ih_full ((k : ℤ) - 1) (-(k : ℤ) + 1)
          (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        linarith
      have hmid_row : ∀ l : ℤ, -(k : ℤ) + 2 ≤ l → l ≤ (k : ℤ) → d (l, (k : ℤ) + 1) = 0 := by
        intro l hl1 hl2
        have eq2 := hE2 l ((k : ℤ) + 1)
        rw [add_sub_cancel_right, show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by ring] at eq2
        have z1 := ih_full (l - 2) ((k : ℤ) - 1) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        have z2 := ih_full l (k : ℤ) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        have z3 := ih_full (l - 2) (k : ℤ) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        linarith
      have hrow_m1 : d (-(k : ℤ) + 1, (k : ℤ) + 1) = 0 := by
        have eq1 := hE1 (-(k : ℤ) + 2) ((k : ℤ) + 1)
        have ha : -(k : ℤ) + 2 - 2 = -(k : ℤ) := by ring
        have hb : -(k : ℤ) + 2 - 1 = -(k : ℤ) + 1 := by ring
        have hc : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        rw [ha, hb, hc] at eq1
        have z0 := hmid_row (-(k : ℤ) + 2) (by omega) (by omega)
        have z1 := ih_full (-(k : ℤ)) ((k : ℤ) - 1)
          (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        have z2 := ih_full (-(k : ℤ) + 1) ((k : ℤ) - 1)
          (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        linarith
      have hrow_m0 : d (-(k : ℤ), (k : ℤ) + 1) = 0 := by
        have eq1 := hE1 (-(k : ℤ) + 1) ((k : ℤ) + 1)
        have ha : -(k : ℤ) + 1 - 2 = -(k : ℤ) - 1 := by ring
        have hb : -(k : ℤ) + 1 - 1 = -(k : ℤ) := by ring
        have hc : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        rw [ha, hb, hc] at eq1
        have hs := hskew (-(k : ℤ) - 1) ((k : ℤ) - 1)
        have hneg1 : -(-(k : ℤ) - 1) = (k : ℤ) + 1 := by ring
        have hneg2 : -((k : ℤ) - 1) = -(k : ℤ) + 1 := by ring
        rw [hneg1, hneg2] at hs
        have z1 : d (-(k : ℤ) - 1, (k : ℤ) - 1) = 0 := by linarith
        have z2 := ih_full (-(k : ℤ)) ((k : ℤ) - 1)
          (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        linarith
      have hcol_m0 : d ((k : ℤ) + 1, -(k : ℤ)) = 0 := by
        have eq2 := hE2 ((k : ℤ) + 1) (-(k : ℤ) + 1)
        have ha : ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 := by ring
        have hc : -(k : ℤ) + 1 - 1 = -(k : ℤ) := by ring
        have hd : -(k : ℤ) + 1 - 2 = -(k : ℤ) - 1 := by ring
        rw [ha, hc, hd] at eq2
        have hs := hskew ((k : ℤ) - 1) (-(k : ℤ) - 1)
        have hneg1 : -((k : ℤ) - 1) = -(k : ℤ) + 1 := by ring
        have hneg2 : -(-(k : ℤ) - 1) = (k : ℤ) + 1 := by ring
        rw [hneg1, hneg2] at hs
        have z1 : d ((k : ℤ) - 1, -(k : ℤ) - 1) = 0 := by linarith
        have z2 := ih_full ((k : ℤ) - 1) (-(k : ℤ))
          (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
        linarith
      have hcol_all : ∀ n : ℤ, -(k : ℤ) ≤ n → n ≤ (k : ℤ) + 1 → d ((k : ℤ) + 1, n) = 0 := by
        intro n hn1 hn2
        by_cases htop : n = (k : ℤ) + 1
        · subst htop; exact htop_right
        · by_cases hmid : -(k : ℤ) + 3 ≤ n
          · exact hmid_col n hmid (by omega)
          · have hsmall : n = -(k : ℤ) ∨ n = -(k : ℤ) + 1 ∨ n = -(k : ℤ) + 2 := by omega
            rcases hsmall with rfl | rfl | rfl
            · exact hcol_m0
            · exact hcol_m1
            · exact hcol_m2
      have hrow_all : ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ (k : ℤ) + 1 → d (l, (k : ℤ) + 1) = 0 := by
        intro l hl1 hl2
        by_cases htop : l = (k : ℤ) + 1
        · subst htop; exact htop_right
        · by_cases hmid : -(k : ℤ) + 2 ≤ l
          · exact hmid_row l hmid (by omega)
          · have hsmall : l = -(k : ℤ) ∨ l = -(k : ℤ) + 1 := by omega
            rcases hsmall with rfl | rfl
            · exact hrow_m0
            · exact hrow_m1
      intro l n hl hn hne1 hne2
      rw [abs_le, Nat.cast_succ] at hl hn
      push_cast at hne1 hne2
      rw [ne_eq, Prod.mk.injEq, not_and_or] at hne1 hne2
      by_cases hlk : l = (k : ℤ) + 1
      · subst hlk; exact hcol_all n (by omega) (by omega)
      · by_cases hlmk : l = -((k : ℤ) + 1)
        · subst hlmk
          have hskew_ln := hskew ((k : ℤ) + 1) (-n)
          have hn' : -(-n) = n := by ring
          rw [hn'] at hskew_ln
          have hz := hcol_all (-n) (by omega) (by omega)
          linarith
        · by_cases hnk : n = (k : ℤ) + 1
          · subst hnk; exact hrow_all l (by omega) (by omega)
          · by_cases hnmk : n = -((k : ℤ) + 1)
            · subst hnmk
              have hskew_ln := hskew (-l) ((k : ℤ) + 1)
              have hn' : -(-l) = l := by ring
              rw [hn'] at hskew_ln
              have hz := hrow_all (-l) (by omega) (by omega)
              linarith
            · exact ih_full l n (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  intro l n
  let k : ℕ := max (max l.natAbs n.natAbs) 2 + 1
  have hle_l : |l| ≤ (k : ℤ) := by
    have h1 : l ≤ (l.natAbs : ℤ) := Int.le_natAbs
    have h2 : -l ≤ ((-l).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h2
    rw [abs_le]; dsimp only [k]; constructor <;> omega
  have hle_n : |n| ≤ (k : ℤ) := by
    have h1 : n ≤ (n.natAbs : ℤ) := Int.le_natAbs
    have h2 : -n ≤ ((-n).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h2
    rw [abs_le]; dsimp only [k]; constructor <;> omega
  exact hbound k (by omega) l n hle_l hle_n
    (by intro h; simp only [Prod.mk.injEq] at h; dsimp only [k] at h; omega)
    (by intro h; simp only [Prod.mk.injEq] at h; dsimp only [k] at h; omega)

/-- Complete 3-parameter classification of translation-invariant log-canonical Hamiltonian
structures of the discrete Boussinesq equation `\eqref{equ:reduction111}` (`main2.tex:1099-1104`).
-/
theorem isHamiltonianStructure2D_boussinesq_iff (p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ) :
    IsHamiltonianStructure2D ℚ boussinesqSystem (logCanonicalBracket ℚ (ℤ × ℤ) p) ↔
      ∃ c₁ c₂ c₃ : ℚ, p = bsqPoissonCoeff c₁ c₂ c₃ := by
  constructor
  · intro hH
    rcases bsq_linear_relations_of_hamiltonian hH with ⟨_, hskew, htran, hrel⟩
    let c₁ : ℚ := p (0, 0) (1, 0)
    let c₂ : ℚ := p (0, 0) (0, 1)
    let c₃ : ℚ := p (0, 0) (1, 1) - p (0, 0) (1, 0) - p (0, 0) (0, 1)
    refine ⟨c₁, c₂, c₃, ?_⟩
    let d : ℤ × ℤ → ℚ := fun x ↦ p (0, 0) x - bsqPoissonCoeff c₁ c₂ c₃ (0, 0) x
    have hd00 : d (0, 0) = 0 := by
      dsimp only [d]; rw [bsqPoissonCoeff_self]; have h := hskew (0, 0) (0, 0); linarith
    have hd10 : d (1, 0) = 0 := by
      dsimp only [d]; rw [bsqPoissonCoeff_def]; dsimp only; norm_num
      dsimp only [c₁]; ring
    have hd01 : d (0, 1) = 0 := by
      dsimp only [d]; rw [bsqPoissonCoeff_def]; dsimp only; norm_num
      dsimp only [c₂]; ring
    have hd11 : d (1, 1) = 0 := by
      dsimp only [d]; rw [bsqPoissonCoeff_def]; dsimp only; norm_num
      dsimp only [c₁, c₂, c₃]; ring
    have hdskew : ∀ l n : ℤ, d (-l, -n) = -d (l, n) := by
      intro l n
      have hp1 : p (0, 0) (-l, -n) = p (l, n) (0, 0) := by
        have ht := htran (-l) (-n) (l, n) (0, 0)
        simpa [add_neg_cancel, zero_add] using ht
      have hp2 : p (l, n) (0, 0) = -p (0, 0) (l, n) := hskew _ _
      have hb1 : bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (-l, -n) =
          -bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l, n) := by
        have ht := bsqPoissonCoeff_traninvariant c₁ c₂ c₃ (-l) (-n) (l, n) (0, 0)
        have hs := bsqPoissonCoeff_skew c₁ c₂ c₃ (l, n) (0, 0)
        dsimp only at ht
        simp only [add_neg_cancel, zero_add] at ht
        exact ht.trans hs
      dsimp only [d]; rw [hp1, hp2, hb1]; ring
    have hdE1 : ∀ l n : ℤ, d (l, n) + d (l - 2, n - 2) = d (l - 1, n) + d (l - 1, n - 2) := by
      intro l n
      have hr := (hrel l n).1
      have hb : bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l, n) +
            bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l - 2, n - 2) =
          bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l - 1, n) +
            bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l - 1, n - 2) := by
        simp only [bsqPoissonCoeff_def, sub_zero]
        have hs := bsqPiecewiseStep_recurrence (l + n)
        have e1 : l - 2 + (n - 2) = (l + n) - 4 := by ring
        have e2 : l - 1 + n = (l + n) - 1 := by ring
        have e3 : l - 1 + (n - 2) = (l + n) - 3 := by ring
        rw [e1, e2, e3]
        have hsQ : (bsqPiecewiseStep (l + n) : ℚ) + (bsqPiecewiseStep (l + n - 4) : ℚ) =
            (bsqPiecewiseStep (l + n - 1) : ℚ) + (bsqPiecewiseStep (l + n - 3) : ℚ) := by
          exact_mod_cast hs
        push_cast; linear_combination c₃ * hsQ
      dsimp only [d]; linarith
    have hdE2 : ∀ l n : ℤ, d (l, n) + d (l - 2, n - 2) = d (l, n - 1) + d (l - 2, n - 1) := by
      intro l n
      have hr := (hrel l n).2
      have hb : bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l, n) +
            bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l - 2, n - 2) =
          bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l, n - 1) +
            bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (l - 2, n - 1) := by
        simp only [bsqPoissonCoeff_def, sub_zero]
        have hs := bsqPiecewiseStep_recurrence (l + n)
        have e1 : l - 2 + (n - 2) = (l + n) - 4 := by ring
        have e2 : l + (n - 1) = (l + n) - 1 := by ring
        have e3 : l - 2 + (n - 1) = (l + n) - 3 := by ring
        rw [e1, e2, e3]
        have hsQ : (bsqPiecewiseStep (l + n) : ℚ) + (bsqPiecewiseStep (l + n - 4) : ℚ) =
            (bsqPiecewiseStep (l + n - 1) : ℚ) + (bsqPiecewiseStep (l + n - 3) : ℚ) := by
          exact_mod_cast hs
        push_cast; linear_combination c₃ * hsQ
      dsimp only [d]; linarith
    have hd_all := bsq_diff_zero_of_relations hd00 hd10 hd01 hd11 hdskew hdE1 hdE2
    funext u v
    have hpu : p u v = p (0, 0) (v.1 - u.1, v.2 - u.2) := by
      have ht := htran (-u.1) (-u.2) u v
      simpa [add_neg_cancel, ← sub_eq_add_neg] using ht.symm
    have hbu : bsqPoissonCoeff c₁ c₂ c₃ u v =
        bsqPoissonCoeff c₁ c₂ c₃ (0, 0) (v.1 - u.1, v.2 - u.2) := by
      have ht := bsqPoissonCoeff_traninvariant c₁ c₂ c₃ (-u.1) (-u.2) u v
      simpa [add_neg_cancel, ← sub_eq_add_neg] using ht.symm
    have hz := hd_all (v.1 - u.1) (v.2 - u.2)
    dsimp only [d] at hz
    rw [hpu, hbu]
    exact sub_eq_zero.mp hz
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    exact isHamiltonianStructure2D_bsqPoissonCoeff c₁ c₂ c₃

/-- First canonical Poisson bracket of the tri-Hamiltonian family for `\eqref{equ:reduction111}`
(`c₁ = 1, c₂ = 0, c₃ = 0`). -/
noncomputable def bsqBracket1 :
    MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff 1 0 0)

/-- Second canonical Poisson bracket of the tri-Hamiltonian family for `\eqref{equ:reduction111}`
(`c₁ = 0, c₂ = 1, c₃ = 0`). -/
noncomputable def bsqBracket2 :
    MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff 0 1 0)

/-- Third piecewise-linear canonical Poisson bracket for `\eqref{equ:reduction111}`
(`c₁ = 0, c₂ = 0, c₃ = 1`). -/
noncomputable def bsqBracket3 :
    MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff 0 0 1)

/-- Tri-Hamiltonian theorem for the discrete Boussinesq equation `\eqref{equ:reduction111}`:
`(bsqBracket1, bsqBracket2, bsqBracket3)` forms a 3-parameter tri-Hamiltonian structure, refining
the 1-parameter diagonal family noted at `main2.tex:1100-1104`. -/
theorem isTrihamiltonianStructure2D_boussinesq :
    IsTrihamiltonianStructure2D ℚ boussinesqSystem bsqBracket1 bsqBracket2 bsqBracket3 := by
  refine isTrihamiltonianStructure2D_logCanonical
    (bsqPoissonCoeff_self 1 0 0) (bsqPoissonCoeff_skew 1 0 0)
    (bsqPoissonCoeff_self 0 1 0) (bsqPoissonCoeff_skew 0 1 0)
    (bsqPoissonCoeff_self 0 0 1) (bsqPoissonCoeff_skew 0 0 1)
    (isHamiltonianStructure2D_bsqPoissonCoeff 1 0 0)
    (isHamiltonianStructure2D_bsqPoissonCoeff 0 1 0)
    (isHamiltonianStructure2D_bsqPoissonCoeff 0 0 1)

/-- The three basis brackets `bsqBracket1`, `bsqBracket2`, `bsqBracket3` are `ℚ`-linearly
independent. -/
theorem bsqBrackets_linearIndependent (c₁ c₂ c₃ : ℚ)
    (h0 : c₁ • bsqBracket1 + c₂ • bsqBracket2 + c₃ • bsqBracket3 = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have heq : c₁ • bsqBracket1 + c₂ • bsqBracket2 + c₃ • bsqBracket3 =
      logCanonicalBracket ℚ (ℤ × ℤ) (bsqPoissonCoeff c₁ c₂ c₃) := by
    rw [bsqBracket1, bsqBracket2, bsqBracket3, logCanonicalBracket_linear_comb3]
    congr 1; funext u v; simp only [bsqPoissonCoeff_def]; ring
  rw [heq] at h0
  have heval : ∀ u v : ℤ × ℤ, bsqPoissonCoeff c₁ c₂ c₃ u v = 0 := by
    intro u v
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun h0 (MvPolynomial.X u)) (MvPolynomial.X v)
    rw [logCanonicalBracket_X_X, LinearMap.zero_apply, LinearMap.zero_apply] at hxy
    have he := congrArg (MvPolynomial.eval (fun _ : ℤ × ℤ ↦ (1 : ℚ))) hxy
    simpa using he
  have h10 := heval (0, 0) (1, 0)
  have h01 := heval (0, 0) (0, 1)
  have h11 := heval (0, 0) (1, 1)
  rw [bsqPoissonCoeff_def] at h10 h01 h11
  dsimp only at h10 h01 h11
  norm_num at h10 h01 h11
  exact ⟨by linarith, by linarith, by linarith⟩

end BoussinesqHamiltonianClassification

section BoussinesqErratumDisproof

/-- Valid Hamiltonian coefficient matrix `(c₁, c₂, c₃) = (0, -1, 0)` giving `p(u, v) = u.2 - v.2`,
used to refute the literal mutation compatibility equations at `main2.tex:1089-1090`. -/
def bsqErrCoeff (u v : ℤ × ℤ) : ℚ := ((u.2 - v.2 : ℤ) : ℚ)

theorem bsqErrCoeff_def (u v : ℤ × ℤ) : bsqErrCoeff u v = ((u.2 - v.2 : ℤ) : ℚ) := by rfl

theorem bsqErrCoeff_eq_poissonCoeff : bsqErrCoeff = bsqPoissonCoeff 0 (-1) 0 := by
  funext u v
  rw [bsqErrCoeff_def, bsqPoissonCoeff_def]
  push_cast; ring

theorem isHamiltonianStructure2D_bsqErrCoeff :
    IsHamiltonianStructure2D ℚ boussinesqSystem (logCanonicalBracket ℚ (ℤ × ℤ) bsqErrCoeff) := by
  rw [bsqErrCoeff_eq_poissonCoeff]
  exact isHamiltonianStructure2D_bsqPoissonCoeff 0 (-1) 0

/-- Pullback of `bsqErrCoeff` to 1D coordinates `x_i = bsqToLattice i`. -/
def bsqErr1D (i j : ℤ) : ℚ := bsqErrCoeff (bsqToLattice i) (bsqToLattice j)

theorem bsqErr1D_def (i j : ℤ) :
    bsqErr1D i j = ((j / 4 - i / 4 : ℤ) : ℚ) := by
  rw [bsqErr1D, bsqErrCoeff_def, bsqToLattice_def, bsqToLattice_def]
  push_cast; ring

theorem bsqErr1D_mul_bsqMatrix1D_eq_zero (i j : ℤ) :
    (∑ᶠ m : ℤ, bsqErr1D i m * (bsqMatrix1D m j : ℚ)) = 0 := by
  rw [bsqMatrix1D_col_eq_finsum]
  have hshift : ∑ m ∈ Finset.Icc (j - 5) (j + 5), bsqErr1D i m * (bsqMatrix1D m j : ℚ) =
      ∑ d ∈ Finset.Icc (-5 : ℤ) 5, bsqErr1D i (j + d) * (bsqMatrix1D (j + d) j : ℚ) := by
    refine Finset.sum_bij (fun m _ ↦ m - j) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega)
      (fun d hd ↦ ⟨j + d, ?_, by ring⟩) (fun m _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hd ⊢; omega
    · have heq : j + (m - j) = m := by ring
      rw [heq]
  rw [hshift]
  set r : ℤ := j % 4
  have hr_bd : 0 ≤ r ∧ r < 4 := by omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hdiv : ∀ d : ℤ, (j + d) / 4 = j / 4 + (r + d) / 4 := fun d ↦ by omega
  have hmod : ∀ d : ℤ, (j + d) % 4 = (r + d) % 4 := fun d ↦ by omega
  have hmat : ∀ d : ℤ, bsqMatrix1D (j + d) j =
      let s := (r + d) % 4
      if s = 0 then if -d = -3 ∨ -d = -1 then 1 else if -d = -5 ∨ -d = 1 then -1 else 0
      else if s = 1 ∨ s = 2 then
        if -d = -3 ∨ -d = -1 ∨ -d = 4 then 1
        else if -d = -4 ∨ -d = 1 ∨ -d = 3 then -1 else 0
      else if -d = -1 ∨ -d = 5 then 1 else if -d = 1 ∨ -d = 3 then -1 else 0 := by
    intro d
    rw [bsqMatrix1D_def, hmod d]
    have hd : j - (j + d) = -d := by ring
    rw [hd]
  have hsum : ∑ d ∈ Finset.Icc (-5 : ℤ) 5, bsqErr1D i (j + d) * (bsqMatrix1D (j + d) j : ℚ) =
      ∑ d ∈ Finset.Icc (-5 : ℤ) 5, ((((j / 4 - i / 4 : ℤ) : ℚ) + (((r + d) / 4 : ℤ) : ℚ)) *
        ((let s := (r + d) % 4
          if s = 0 then if -d = -3 ∨ -d = -1 then 1 else if -d = -5 ∨ -d = 1 then -1 else 0
          else if s = 1 ∨ s = 2 then
            if -d = -3 ∨ -d = -1 ∨ -d = 4 then 1
            else if -d = -4 ∨ -d = 1 ∨ -d = 3 then -1 else 0
          else if -d = -1 ∨ -d = 5 then 1
          else if -d = 1 ∨ -d = 3 then -1 else 0 : ℤ) : ℚ)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [bsqErr1D_def, hdiv d, hmat d]
    push_cast; ring
  rw [hsum, sum_Icc_neg5_5]
  rcases hr_cases with h | h | h | h
  · simp only [h]; norm_num; ring
  · simp only [h]; norm_num
  · simp only [h]; norm_num
  · simp only [h]; norm_num; ring

theorem bsqErr1D_diag_shift {i j : ℤ} (hi : i % 4 ≠ 0) (hj : j % 4 ≠ 0) :
    bsqErr1D i j = bsqErr1D (i - 1) (j - 1) := by
  rw [bsqErr1D_def, bsqErr1D_def]
  have hi' : (i - 1) / 4 = i / 4 := by omega
  have hj' : (j - 1) / 4 = j / 4 := by omega
  rw [hi', hj']

/-- Sharp corrected form of `main2.tex:1089` satisfied by `bsqErr1D` (with `4k - 5` on the right
instead of `4k - 1`). -/
theorem bsqErr1D_sharp_L1089 {i k : ℤ} (hi : i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) :
    bsqErr1D i (4 * k - 3) + bsqErr1D i (4 * k - 1) - bsqErr1D i (4 * k) =
      bsqErr1D (i - 1) (4 * k - 5) := by
  rw [bsqErr1D_def, bsqErr1D_def, bsqErr1D_def, bsqErr1D_def]
  have hi' : (i - 1) / 4 = i / 4 := by omega
  have h1 : (4 * k - 3) / 4 = k - 1 := by omega
  have h2 : (4 * k - 1) / 4 = k - 1 := by omega
  have h3 : (4 * k) / 4 = k := by omega
  have h4 : (4 * k - 5) / 4 = k - 2 := by omega
  rw [hi', h1, h2, h3, h4]
  push_cast; ring

/-- Sharp corrected form of `main2.tex:1090` satisfied by `bsqErr1D` (with `4k + 4` on the right
instead of `4k`). -/
theorem bsqErr1D_sharp_L1090 {i k : ℤ} (hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2) :
    bsqErr1D i (4 * k) + bsqErr1D i (4 * k + 2) - bsqErr1D i (4 * k - 1) =
      bsqErr1D (i + 1) (4 * k + 4) := by
  rw [bsqErr1D_def, bsqErr1D_def, bsqErr1D_def, bsqErr1D_def]
  have hi' : (i + 1) / 4 = i / 4 := by omega
  have h1 : (4 * k) / 4 = k := by omega
  have h2 : (4 * k + 2) / 4 = k := by omega
  have h3 : (4 * k - 1) / 4 = k - 1 := by omega
  have h4 : (4 * k + 4) / 4 = k + 1 := by omega
  rw [hi', h1, h2, h3, h4]
  push_cast; ring

/-- Disproof of the literal `main2.tex:1089` mutation compatibility relation at `(i = 1, k = 0)`
under all standing hypotheses (`-2 ≠ -1`). -/
theorem bsqErr_refutes_L1089 :
    bsqErr1D 1 (4 * 0 - 3) + bsqErr1D 1 (4 * 0 - 1) - bsqErr1D 1 (4 * 0) ≠
      bsqErr1D (1 - 1) (4 * 0 - 1) := by
  rw [bsqErr1D_def, bsqErr1D_def, bsqErr1D_def, bsqErr1D_def]
  norm_num

/-- Disproof of the literal `main2.tex:1090` mutation compatibility relation at `(i = 0, k = 0)`
under all standing hypotheses (`1 ≠ 0`). -/
theorem bsqErr_refutes_L1090 :
    bsqErr1D 0 (4 * 0) + bsqErr1D 0 (4 * 0 + 2) - bsqErr1D 0 (4 * 0 - 1) ≠
      bsqErr1D (0 + 1) (4 * 0) := by
  rw [bsqErr1D_def, bsqErr1D_def, bsqErr1D_def, bsqErr1D_def]
  norm_num

end BoussinesqErratumDisproof

end Papers.arxiv_2404_02055
