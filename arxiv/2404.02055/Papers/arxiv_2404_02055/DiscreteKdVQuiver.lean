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

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2404_02055.ClusterQuivers
public import Papers.arxiv_2404_02055.ShiftOperators
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quivers of the Discrete KdV Equation

This module formalizes Subsection 4.1 of Zhonglun Cao, *On Hamiltonian Structures of Partial
Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms. It defines the discrete
KdV equation (`\label{equ:kdv}`), Okubo's first 3-periodic infinite quiver $G$
(`\label{quiver:dkdv1}`, `\label{quiver:number}`) together with its lattice translation
`\label{equ:trans}`, proves skew-symmetry, local finiteness, exact arrow correspondence, and the
absence of a left inverse, verifies single-vertex mutation and seed exchange relations, proves
periodicity under composite mutations $\tilde{\mu}_0$ and $\tilde{\mu}_2$, and formalizes the
second 4-periodic discrete KdV quiver (`\label{quiver:dkdv2}`) together with its periodicity and
reduction to the Somos-4 quiver (`\label{qui:somos4}`).

## Main declarations

* `Papers.«arxiv-2404.02055».discreteKdVEq`, `Papers.«arxiv-2404.02055».discreteKdVSystem`:
  the discrete KdV difference polynomial and system on `MvPolynomial (ℤ × ℤ) ℚ`.
* `Papers.«arxiv-2404.02055».dkdvToLattice`, `Papers.«arxiv-2404.02055».dkdvCoord`,
  `Papers.«arxiv-2404.02055».dkdvMatrix1`, `Papers.«arxiv-2404.02055».dkdvExchangeMatrix1`:
  the 1D-to-2D translation bijection and exchange matrix of Okubo's first discrete KdV quiver.
* `Papers.«arxiv-2404.02055».dkdvMatrix1_no_left_inverse`: proof that `dkdvMatrix1` admits no
  left inverse.
* `Papers.«arxiv-2404.02055».finiteBoxMutation`,
  `Papers.«arxiv-2404.02055».compositeMutateResidue`,
  `Papers.«arxiv-2404.02055».dkdv1MutateMod0_shift`,
  `Papers.«arxiv-2404.02055».dkdv1MutateMod2_shift`: finite-box sequential `TauCeti.matrixMutation`
  equivalence and horizontal shift periodicity under $\tilde{\mu}_0$ and $\tilde{\mu}_2$.
* `Papers.«arxiv-2404.02055».dkdv2ToLattice`, `Papers.«arxiv-2404.02055».dkdvMatrix2`,
  `Papers.«arxiv-2404.02055».dkdv2MutateMod0_shift`,
  `Papers.«arxiv-2404.02055».somos4Matrix`,
  `Papers.«arxiv-2404.02055».dkdvMatrix2_somos4_reduction`: the second discrete KdV quiver, its
  periodicity, and its `(2, -1)` reduction to the Somos-4 exchange matrix.

## Source correspondence

* Discrete KdV equation (`\label{equ:kdv}`): `discreteKdVEq`, `discreteKdVSystem`,
  `shift2DAlgEquiv_discreteKdVEq`.
* Okubo's quiver and matrix (`\label{quiver:dkdv1}`, `\label{quiver:number}`, `\label{equ:trans}`):
  `dkdvToLattice`, `dkdvCoord`, `dkdvMatrix1`, `quiver_dkdv1_arrows`,
  `dkdvMatrix1_col_sum_three_eq_zero`, `dkdvMatrix1_no_left_inverse`.
* Single and composite mutations $\tilde{\mu}_0, \tilde{\mu}_2$: `dkdvMatrix1_mutate_zero_arrows`,
  `dkdvMatrix1_exchange_relation`, `dkdv1MutateMod0_shift`, `dkdv1MutateMod2_shift`.
* Second quiver and Somos-4 reduction (`\label{quiver:dkdv2}`, `\label{qui:somos4}`):
  `dkdv2ToLattice`, `dkdvMatrix2`, `quiver_dkdv2_arrows`, `dkdv2MutateMod0_shift`,
  `somos4Matrix`, `dkdvMatrix2_somos4_reduction`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_02055

section DiscreteKdVEquation

/-- The discrete KdV polynomial
$\sigma_{1}^{1} \sigma_{-1}^{0} - \sigma_{1}^{0} \sigma_{-1}^{1} - \sigma_{0}^{1} \sigma_{0}^{0}$
in `MvPolynomial (ℤ × ℤ) ℚ`, whose $(l, n)$-shifts generate the discrete KdV equation
`\label{equ:kdv}`. -/
noncomputable def discreteKdVEq : MvPolynomial (ℤ × ℤ) ℚ :=
  MvPolynomial.X (1, 1) * MvPolynomial.X (-1, 0) -
    MvPolynomial.X (1, 0) * MvPolynomial.X (-1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (0, 0)

theorem discreteKdVEq_def :
    discreteKdVEq =
      MvPolynomial.X (1, 1) * MvPolynomial.X (-1, 0) -
        MvPolynomial.X (1, 0) * MvPolynomial.X (-1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (0, 0) := by
  rfl

/-- Single-equation difference system `Unit → MvPolynomial (ℤ × ℤ) ℚ` for the discrete KdV
equation. -/
noncomputable def discreteKdVSystem : Unit → MvPolynomial (ℤ × ℤ) ℚ :=
  fun _ ↦ discreteKdVEq

theorem discreteKdVSystem_def : discreteKdVSystem = fun _ ↦ discreteKdVEq := by rfl

@[simp]
theorem discreteKdVSystem_apply (u : Unit) : discreteKdVSystem u = discreteKdVEq := by rfl

/-- Shifting `discreteKdVEq` by `(l, n)` gives the discrete KdV relation centered at `(l, n)`. -/
theorem shift2DAlgEquiv_discreteKdVEq (l n : ℤ) :
    shift2DAlgEquiv ℚ l n discreteKdVEq =
      MvPolynomial.X (l + 1, n + 1) * MvPolynomial.X (l - 1, n) -
        MvPolynomial.X (l + 1, n) * MvPolynomial.X (l - 1, n + 1) -
        MvPolynomial.X (l, n + 1) * MvPolynomial.X (l, n) := by
  rw [discreteKdVEq_def, map_sub, map_sub, map_mul, map_mul, map_mul]
  simp only [shift2DAlgEquiv_X]
  have h1 : (1 : ℤ) + l = l + 1 := by ring
  have h2 : (1 : ℤ) + n = n + 1 := by ring
  have h3 : (-1 : ℤ) + l = l - 1 := by ring
  have h4 : (0 : ℤ) + n = n := by ring
  have h5 : (0 : ℤ) + l = l := by ring
  rw [h1, h2, h3, h4, h5]

/-- Over any field `F` extending `ℚ`, vanishing of the `(l, n)`-shift of `discreteKdVEq` at `σ`
is equivalent to the rational discrete KdV recurrence when `σ (l - 1, n) ≠ 0`. -/
theorem aeval_shift2DAlgEquiv_discreteKdVEq_eq_zero_iff {F : Type*} [Field F] [Algebra ℚ F]
    (σ : ℤ × ℤ → F) {l n : ℤ} (hdenom : σ (l - 1, n) ≠ 0) :
    MvPolynomial.aeval σ (shift2DAlgEquiv ℚ l n discreteKdVEq) = 0 ↔
      σ (l + 1, n + 1) =
        (σ (l + 1, n) * σ (l - 1, n + 1) + σ (l, n + 1) * σ (l, n)) / σ (l - 1, n) := by
  rw [shift2DAlgEquiv_discreteKdVEq]
  simp only [map_sub, map_mul, MvPolynomial.aeval_X]
  constructor
  · intro h
    have hmul : σ (l + 1, n + 1) * σ (l - 1, n) =
        σ (l + 1, n) * σ (l - 1, n + 1) + σ (l, n + 1) * σ (l, n) := by
      calc
        σ (l + 1, n + 1) * σ (l - 1, n) =
            (σ (l + 1, n + 1) * σ (l - 1, n) - σ (l + 1, n) * σ (l - 1, n + 1) -
              σ (l, n + 1) * σ (l, n)) +
              (σ (l + 1, n) * σ (l - 1, n + 1) + σ (l, n + 1) * σ (l, n)) := by ring
        _ = σ (l + 1, n) * σ (l - 1, n + 1) + σ (l, n + 1) * σ (l, n) := by
          rw [h, zero_add]
    exact eq_div_of_mul_eq hdenom hmul
  · intro h
    rw [h, div_mul_cancel₀ _ hdenom]
    ring

end DiscreteKdVEquation

section FirstQuiver

/-- Translation map from 1D quiver indices `i : ℤ` to 2D lattice coordinates `(l, n)` with
`0 ≤ l + n ≤ 2` (`\label{equ:trans}`). -/
def dkdvToLattice (i : ℤ) : ℤ × ℤ :=
  (i / 3 + i % 3, -(i / 3))

theorem dkdvToLattice_def (i : ℤ) : dkdvToLattice i = (i / 3 + i % 3, -(i / 3)) := by rfl

@[simp]
theorem dkdvToLattice_three_mul (k : ℤ) : dkdvToLattice (3 * k) = (k, -k) := by
  rw [dkdvToLattice_def]
  have h1 : (3 * k) / 3 = k := by omega
  have h2 : (3 * k) % 3 = 0 := by omega
  simp [h1, h2]

@[simp]
theorem dkdvToLattice_three_mul_add_one (k : ℤ) :
    dkdvToLattice (3 * k + 1) = (k + 1, -k) := by
  rw [dkdvToLattice_def]
  have h1 : (3 * k + 1) / 3 = k := by omega
  have h2 : (3 * k + 1) % 3 = 1 := by omega
  simp [h1, h2]

@[simp]
theorem dkdvToLattice_three_mul_add_two (k : ℤ) :
    dkdvToLattice (3 * k + 2) = (k + 2, -k) := by
  rw [dkdvToLattice_def]
  have h1 : (3 * k + 2) / 3 = k := by omega
  have h2 : (3 * k + 2) % 3 = 2 := by omega
  simp [h1, h2]

/-- Inverse coordinate map `(l, n) ↦ l - 2 * n` on the strip `0 ≤ l + n ≤ 2`. -/
def dkdvFromLattice (u : ℤ × ℤ) : ℤ := u.1 - 2 * u.2

theorem dkdvFromLattice_def (u : ℤ × ℤ) : dkdvFromLattice u = u.1 - 2 * u.2 := by rfl

@[simp]
theorem dkdvFromLattice_apply (l n : ℤ) : dkdvFromLattice (l, n) = l - 2 * n := by rfl

@[simp]
theorem dkdvFromLattice_dkdvToLattice (i : ℤ) : dkdvFromLattice (dkdvToLattice i) = i := by
  rw [dkdvToLattice_def, dkdvFromLattice_apply]
  omega

theorem dkdvToLattice_dkdvFromLattice {u : ℤ × ℤ} (h0 : 0 ≤ u.1 + u.2) (h2 : u.1 + u.2 ≤ 2) :
    dkdvToLattice (dkdvFromLattice u) = u := by
  rw [dkdvFromLattice_def, dkdvToLattice_def]
  ext <;> dsimp <;> omega

theorem dkdvToLattice_sum_bounds (i : ℤ) :
    0 ≤ (dkdvToLattice i).1 + (dkdvToLattice i).2 ∧
      (dkdvToLattice i).1 + (dkdvToLattice i).2 ≤ 2 := by
  rw [dkdvToLattice_def]
  dsimp
  omega

theorem dkdvToLattice_injective : Function.Injective dkdvToLattice := by
  intro i j hij
  have h := congrArg dkdvFromLattice hij
  simpa using h

/-- Equivalence between `ℤ` and the diagonal lattice strip `{ u : ℤ × ℤ // 0 ≤ u.1 + u.2 ≤ 2 }`.
-/
def dkdvCoord : ℤ ≃ { u : ℤ × ℤ // 0 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ 2 } where
  toFun i := ⟨dkdvToLattice i, dkdvToLattice_sum_bounds i⟩
  invFun u := dkdvFromLattice u.1
  left_inv i := dkdvFromLattice_dkdvToLattice i
  right_inv u := Subtype.ext (dkdvToLattice_dkdvFromLattice u.2.1 u.2.2)

@[simp]
theorem dkdvCoord_apply (i : ℤ) :
    (dkdvCoord i : ℤ × ℤ) = dkdvToLattice i := by rfl

@[simp]
theorem dkdvCoord_symm_apply (u : { u : ℤ × ℤ // 0 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ 2 }) :
    dkdvCoord.symm u = dkdvFromLattice u.1 := by rfl

theorem dkdvToLattice_sub_one {i : ℤ} (hi : i % 3 ≠ 0) :
    dkdvToLattice (i - 1) = ((dkdvToLattice i).1 - 1, (dkdvToLattice i).2) := by
  rw [dkdvToLattice_def, dkdvToLattice_def]
  ext <;> dsimp <;> omega

theorem dkdvToLattice_add_one {i : ℤ} (hi : i % 3 = 0 ∨ i % 3 = 1) :
    dkdvToLattice (i + 1) = ((dkdvToLattice i).1 + 1, (dkdvToLattice i).2) := by
  rw [dkdvToLattice_def, dkdvToLattice_def]
  ext <;> dsimp <;> omega

theorem dkdvToLattice_add_three (i : ℤ) :
    dkdvToLattice (i + 3) = ((dkdvToLattice i).1 + 1, (dkdvToLattice i).2 - 1) := by
  rw [dkdvToLattice_def, dkdvToLattice_def]
  ext <;> dsimp <;> omega

/-- Skew-symmetric integer exchange matrix of Okubo's first discrete KdV quiver
(`\label{quiver:dkdv1}`, `\label{quiver:number}`). -/
def dkdvMatrix1 : Matrix ℤ ℤ ℤ :=
  Matrix.of fun i j ↦
    let d := j - i
    if i % 3 = 0 then
      if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0
    else if i % 3 = 1 then
      if d = -2 ∨ d = -1 ∨ d = 3 then 1 else if d = -3 ∨ d = 1 ∨ d = 2 then -1 else 0
    else
      if d = -1 ∨ d = 1 then 1 else if d = -2 ∨ d = 2 then -1 else 0

theorem dkdvMatrix1_def :
    dkdvMatrix1 = Matrix.of fun i j ↦
      let d := j - i
      if i % 3 = 0 then
        if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0
      else if i % 3 = 1 then
        if d = -2 ∨ d = -1 ∨ d = 3 then 1 else if d = -3 ∨ d = 1 ∨ d = 2 then -1 else 0
      else
        if d = -1 ∨ d = 1 then 1 else if d = -2 ∨ d = 2 then -1 else 0 := by
  rfl

theorem dkdvMatrix1_apply (i j : ℤ) :
    dkdvMatrix1 i j =
      let d := j - i
      if i % 3 = 0 then
        if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0
      else if i % 3 = 1 then
        if d = -2 ∨ d = -1 ∨ d = 3 then 1 else if d = -3 ∨ d = 1 ∨ d = 2 then -1 else 0
      else
        if d = -1 ∨ d = 1 then 1 else if d = -2 ∨ d = 2 then -1 else 0 := by
  rfl

theorem dkdvMatrix1_three_mul (k j : ℤ) :
    dkdvMatrix1 (3 * k) j =
      let d := j - 3 * k
      if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0 := by
  rw [dkdvMatrix1_apply]
  have hm : (3 * k) % 3 = 0 := by omega
  simp [hm]

theorem dkdvMatrix1_three_mul_add_one (k j : ℤ) :
    dkdvMatrix1 (3 * k + 1) j =
      let d := j - (3 * k + 1)
      if d = -2 ∨ d = -1 ∨ d = 3 then 1 else if d = -3 ∨ d = 1 ∨ d = 2 then -1 else 0 := by
  rw [dkdvMatrix1_apply]
  have hm : (3 * k + 1) % 3 = 1 := by omega
  simp [hm]

theorem dkdvMatrix1_three_mul_add_two (k j : ℤ) :
    dkdvMatrix1 (3 * k + 2) j =
      let d := j - (3 * k + 2)
      if d = -1 ∨ d = 1 then 1 else if d = -2 ∨ d = 2 then -1 else 0 := by
  rw [dkdvMatrix1_apply]
  have hm : (3 * k + 2) % 3 = 2 := by omega
  simp [hm]

theorem dkdvMatrix1_skew (i j : ℤ) : dkdvMatrix1 i j = -dkdvMatrix1 j i := by
  simp only [dkdvMatrix1_apply]
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hi with h | h | h <;> rcases hj with g | g | g <;> omega

@[simp]
theorem dkdvMatrix1_diag (i : ℤ) : dkdvMatrix1 i i = 0 := by
  have h := dkdvMatrix1_skew i i
  omega

theorem dkdvMatrix1_periodic (i j : ℤ) : dkdvMatrix1 (i + 3) (j + 3) = dkdvMatrix1 i j := by
  simp only [dkdvMatrix1_apply]
  have hi : (i + 3) % 3 = i % 3 := by omega
  have hd : j + 3 - (i + 3) = j - i := by omega
  rw [hi, hd]

theorem dkdvMatrix1_eq_zero_of_three_lt {i j : ℤ} (h : 3 < |j - i|) : dkdvMatrix1 i j = 0 := by
  rw [lt_abs] at h
  rw [dkdvMatrix1_apply]
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hi with hi | hi | hi <;> simp only [hi] <;> omega

theorem dkdvMatrix1_col_support (j : ℤ) :
    { i : ℤ | dkdvMatrix1 i j ≠ 0 } ⊆ ↑(Finset.Icc (j - 3) (j + 3)) := by
  intro i hi
  simp only [Set.mem_ofPred_eq] at hi
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  apply hi
  apply dkdvMatrix1_eq_zero_of_three_lt
  rw [lt_abs]
  omega

theorem dkdvMatrix1_row_support (i : ℤ) :
    { j : ℤ | dkdvMatrix1 i j ≠ 0 } ⊆ ↑(Finset.Icc (i - 3) (i + 3)) := by
  intro j hj
  simp only [Set.mem_ofPred_eq] at hj
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  apply hj
  apply dkdvMatrix1_eq_zero_of_three_lt
  rw [lt_abs]
  omega

/-- `dkdvMatrix1` bundled as a `TauCeti.ExchangeMatrix` with unit skew-symmetrizer. -/
def dkdvExchangeMatrix1 : TauCeti.ExchangeMatrix (Function.Embedding.refl ℤ) where
  matrix := dkdvMatrix1
  symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer :=
    { pos := fun _ ↦ by decide
      mul_apply := fun i j ↦ by
        change 1 * dkdvMatrix1 i j = -(1 * dkdvMatrix1 j i)
        simp [dkdvMatrix1_skew i j] }

@[simp]
theorem dkdvExchangeMatrix1_matrix : dkdvExchangeMatrix1.matrix = dkdvMatrix1 := by rfl

@[simp]
theorem dkdvExchangeMatrix1_symmetrizer (i : ℤ) : dkdvExchangeMatrix1.symmetrizer i = 1 := by
  rfl

/-- Exact match between `dkdvMatrix1` (under `dkdvFromLattice`) and all 24 arrows of the TikZ
quiver `\label{quiver:dkdv1}`. -/
theorem quiver_dkdv1_arrows :
    dkdvMatrix1 (dkdvFromLattice (0, 0)) (dkdvFromLattice (0, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (0, 1)) (dkdvFromLattice (0, 2)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (0, 1)) (dkdvFromLattice (-1, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, 1)) (dkdvFromLattice (0, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, 0)) (dkdvFromLattice (1, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, -1)) (dkdvFromLattice (1, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, 0)) (dkdvFromLattice (0, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (2, 0)) (dkdvFromLattice (1, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (2, -1)) (dkdvFromLattice (2, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (2, -1)) (dkdvFromLattice (1, -1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (-1, 1)) (dkdvFromLattice (-1, 2)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (0, 2)) (dkdvFromLattice (-1, 2)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (-1, 2)) (dkdvFromLattice (-2, 2)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (3, -1)) (dkdvFromLattice (2, -1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (2, 0)) (dkdvFromLattice (1, -1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (0, 0)) (dkdvFromLattice (2, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (-1, 1)) (dkdvFromLattice (1, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, -1)) (dkdvFromLattice (3, -1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (-2, 2)) (dkdvFromLattice (0, 2)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (0, 2)) (dkdvFromLattice (-1, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (-1, 2)) (dkdvFromLattice (0, 1)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, 1)) (dkdvFromLattice (0, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (0, 1)) (dkdvFromLattice (1, 0)) = 1 ∧
    dkdvMatrix1 (dkdvFromLattice (1, 0)) (dkdvFromLattice (2, -1)) = 1 := by
  simp only [dkdvFromLattice_apply, dkdvMatrix1_apply]
  decide

/-- Three-column sum vanishing in `dkdvMatrix1`: $b_{j, 3k} + b_{j, 3k+1} + b_{j, 3k+2} = 0$. -/
theorem dkdvMatrix1_col_sum_three_eq_zero (j k : ℤ) :
    dkdvMatrix1 j (3 * k) + dkdvMatrix1 j (3 * k + 1) + dkdvMatrix1 j (3 * k + 2) = 0 := by
  simp only [dkdvMatrix1_apply]
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hj with h | h | h <;> simp [h] <;> omega

/-- Because every column block $\{3k, 3k+1, 3k+2\}$ sums to zero, `dkdvMatrix1` has no left
inverse over `ℚ`. -/
theorem dkdvMatrix1_no_left_inverse :
    ¬ ∃ M : ℤ → ℤ → ℚ, ∀ i k : ℤ,
      (∑ l ∈ Finset.Icc (k - 3) (k + 3), M i l * (dkdvMatrix1 l k : ℚ)) =
        if i = k then 1 else 0 := by
  rintro ⟨M, hM⟩
  have hsum_extend : ∀ (i : ℤ) {k : ℤ}, k ∈ ({0, 1, 2} : Finset ℤ) →
      ∑ l ∈ Finset.Icc (-3 : ℤ) 5, M i l * (dkdvMatrix1 l k : ℚ) =
        ∑ l ∈ Finset.Icc (k - 3) (k + 3), M i l * (dkdvMatrix1 l k : ℚ) := by
    intro i k hk
    have hsub : Finset.Icc (k - 3) (k + 3) ⊆ Finset.Icc (-3 : ℤ) 5 := by
      intro l hl
      simp only [Finset.mem_Icc] at hl ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    symm
    refine Finset.sum_subset hsub fun l _ hlnot ↦ ?_
    have hzero : dkdvMatrix1 l k = 0 := by
      apply dkdvMatrix1_eq_zero_of_three_lt
      rw [lt_abs]
      simp only [Finset.mem_Icc] at hlnot
      omega
    simp [hzero]
  have hs0 : ∑ l ∈ Finset.Icc (-3 : ℤ) 5, M 0 l * (dkdvMatrix1 l 0 : ℚ) = 1 := by
    rw [hsum_extend 0 (by decide), hM 0 0]; simp
  have hs1 : ∑ l ∈ Finset.Icc (-3 : ℤ) 5, M 0 l * (dkdvMatrix1 l 1 : ℚ) = 0 := by
    rw [hsum_extend 0 (by decide), hM 0 1]; simp
  have hs2 : ∑ l ∈ Finset.Icc (-3 : ℤ) 5, M 0 l * (dkdvMatrix1 l 2 : ℚ) = 0 := by
    rw [hsum_extend 0 (by decide), hM 0 2]; simp
  have htot :
      ∑ l ∈ Finset.Icc (-3 : ℤ) 5,
        M 0 l * ((dkdvMatrix1 l 0 : ℚ) + dkdvMatrix1 l 1 + dkdvMatrix1 l 2) = 1 := by
    have hadd :
        ∑ l ∈ Finset.Icc (-3 : ℤ) 5,
          (M 0 l * (dkdvMatrix1 l 0 : ℚ) + M 0 l * (dkdvMatrix1 l 1 : ℚ) +
            M 0 l * (dkdvMatrix1 l 2 : ℚ)) = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs0, hs1, hs2]
      ring
    rw [← hadd]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hzero :
      ∑ l ∈ Finset.Icc (-3 : ℤ) 5,
        M 0 l * ((dkdvMatrix1 l 0 : ℚ) + dkdvMatrix1 l 1 + dkdvMatrix1 l 2) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hcol : dkdvMatrix1 l (3 * 0) + dkdvMatrix1 l (3 * 0 + 1) + dkdvMatrix1 l (3 * 0 + 2) = 0 :=
      dkdvMatrix1_col_sum_three_eq_zero l 0
    have hcolQ : (dkdvMatrix1 l 0 : ℚ) + dkdvMatrix1 l 1 + dkdvMatrix1 l 2 = 0 := by
      exact_mod_cast hcol
    rw [hcolQ, mul_zero]
  linarith

/-- No left inverse for `dkdvMatrix1` even over arbitrary finite support families containing
`Finset.Icc (k - 3) (k + 3)`. -/
theorem dkdvMatrix1_no_left_inverse_of_support (S : ℤ → Finset ℤ)
    (hS : ∀ k, Finset.Icc (k - 3) (k + 3) ⊆ S k) :
    ¬ ∃ M : ℤ → ℤ → ℚ, ∀ i k : ℤ,
      (∑ l ∈ S k, M i l * (dkdvMatrix1 l k : ℚ)) = if i = k then 1 else 0 := by
  rintro ⟨M, hM⟩
  apply dkdvMatrix1_no_left_inverse
  refine ⟨M, fun i k ↦ ?_⟩
  rw [← hM i k]
  refine Finset.sum_subset (hS k) fun l _ hlnot ↦ ?_
  have hzero : dkdvMatrix1 l k = 0 := by
    apply dkdvMatrix1_eq_zero_of_three_lt
    rw [lt_abs]
    simp only [Finset.mem_Icc] at hlnot
    omega
  simp [hzero]

end FirstQuiver

section FirstQuiverMutations

/-- Verification of the quiver obtained by mutating `dkdvMatrix1` at `0` ($\sigma_0^0$), including
the weight-`2` arrow $\sigma_1^1 \to \sigma_0^1$, inverted arrows incident to vertex `0`,
cancelled arrows $\sigma_1^0 \to \sigma_0^1$ and $\sigma_2^0 \to \sigma_1^0$, and the new arrow
$\sigma_1^1 \to \sigma_2^0$. -/
theorem dkdvMatrix1_mutate_zero_arrows :
    let B' := TauCeti.matrixMutation (Function.Embedding.refl ℤ) dkdvMatrix1 0
    B' (-1) (-2) = 2 ∧
    B' 0 (-1) = 1 ∧
    B' 0 1 = 1 ∧
    B' (-2) 0 = 1 ∧
    B' 2 0 = 1 ∧
    B' (-1) 2 = 1 ∧
    B' (-2) 1 = 0 ∧
    B' 2 1 = 0 := by
  dsimp
  simp only [TauCeti.matrixMutation_apply, dkdvMatrix1_apply]
  decide

/-- Cluster seed exchange numerator at vertex `m` of a locally finite skew-symmetric matrix `B`,
evaluated on a finite support `s` containing the neighbors of `m`. -/
def clusterExchangeNum {F : Type*} [CommRing F] (B : Matrix ℤ ℤ ℤ) (m : ℤ) (s : Finset ℤ)
    (x : ℤ → F) : F :=
  (∏ j ∈ s.filter (fun j ↦ 0 < B m j), x j ^ (B m j).toNat) +
    (∏ j ∈ s.filter (fun j ↦ B m j < 0), x j ^ (-B m j).toNat)

theorem clusterExchangeNum_def {F : Type*} [CommRing F] (B : Matrix ℤ ℤ ℤ) (m : ℤ) (s : Finset ℤ)
    (x : ℤ → F) :
    clusterExchangeNum B m s x =
      (∏ j ∈ s.filter (fun j ↦ 0 < B m j), x j ^ (B m j).toNat) +
        (∏ j ∈ s.filter (fun j ↦ B m j < 0), x j ^ (-B m j).toNat) := by
  rfl

private theorem dkdvMatrix1_exchange_pos_filter (k : ℤ) :
    (Finset.Icc (3 * k - 3) (3 * k + 3)).filter (fun j ↦ 0 < dkdvMatrix1 (3 * k) j) =
      {3 * k - 2, 3 * k + 2} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    dkdvMatrix1_three_mul]
  omega

private theorem dkdvMatrix1_exchange_neg_filter (k : ℤ) :
    (Finset.Icc (3 * k - 3) (3 * k + 3)).filter (fun j ↦ dkdvMatrix1 (3 * k) j < 0) =
      {3 * k - 1, 3 * k + 1} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    dkdvMatrix1_three_mul]
  omega

/-- Seed exchange relation at vertex `3 * k` ($\sigma_k^{-k}$) of `dkdvMatrix1` reproduces the
`(k + 1, -k)` shift of `discreteKdVEq`. -/
theorem dkdvMatrix1_exchange_relation (k : ℤ) :
    clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
        (fun j ↦ MvPolynomial.X (dkdvToLattice j)) -
      MvPolynomial.X (k + 2, 1 - k) * MvPolynomial.X (dkdvToLattice (3 * k)) =
      -(shift2DAlgEquiv ℚ (k + 1) (-k) discreteKdVEq) := by
  rw [clusterExchangeNum_def, dkdvMatrix1_exchange_pos_filter, dkdvMatrix1_exchange_neg_filter]
  have hne1 : (3 * k - 2 : ℤ) ≠ 3 * k + 2 := by omega
  have hne2 : (3 * k - 1 : ℤ) ≠ 3 * k + 1 := by omega
  rw [Finset.prod_pair hne1, Finset.prod_pair hne2]
  have hb1 : dkdvMatrix1 (3 * k) (3 * k - 2) = 1 := by
    rw [dkdvMatrix1_three_mul]; dsimp; omega
  have hb2 : dkdvMatrix1 (3 * k) (3 * k + 2) = 1 := by
    rw [dkdvMatrix1_three_mul]; dsimp; omega
  have hb3 : dkdvMatrix1 (3 * k) (3 * k - 1) = -1 := by
    rw [dkdvMatrix1_three_mul]; dsimp; omega
  have hb4 : dkdvMatrix1 (3 * k) (3 * k + 1) = -1 := by
    rw [dkdvMatrix1_three_mul]; dsimp; omega
  rw [hb1, hb2, hb3, hb4]
  have hl1 : dkdvToLattice (3 * k - 2) = (k, 1 - k) := by
    have h : 3 * k - 2 = 3 * (k - 1) + 1 := by ring
    rw [h, dkdvToLattice_three_mul_add_one]
    ext <;> dsimp <;> ring
  have hl2 : dkdvToLattice (3 * k - 1) = (k + 1, 1 - k) := by
    have h : 3 * k - 1 = 3 * (k - 1) + 2 := by ring
    rw [h, dkdvToLattice_three_mul_add_two]
    ext <;> dsimp <;> ring
  rw [hl1, hl2, dkdvToLattice_three_mul_add_two, dkdvToLattice_three_mul_add_one,
    dkdvToLattice_three_mul, shift2DAlgEquiv_discreteKdVEq]
  have h1 : k + 1 + 1 = k + 2 := by ring
  have h2 : (-k) + 1 = 1 - k := by ring
  have h3 : k + 1 - 1 = k := by ring
  rw [h1, h2, h3]
  simp only [Int.toNat_one, pow_one, neg_neg]
  ring

/-- Rational field form of the seed exchange relation at vertex `3 * k` of `dkdvMatrix1`. -/
theorem dkdvMatrix1_exchange_div_iff {F : Type*} [Field F] [Algebra ℚ F] (σ : ℤ × ℤ → F)
    (k : ℤ) (hdenom : σ (k, -k) ≠ 0) :
    clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
        (fun j ↦ σ (dkdvToLattice j)) / σ (dkdvToLattice (3 * k)) = σ (k + 2, 1 - k) ↔
      MvPolynomial.aeval σ (shift2DAlgEquiv ℚ (k + 1) (-k) discreteKdVEq) = 0 := by
  have hpoly := congrArg (MvPolynomial.aeval σ) (dkdvMatrix1_exchange_relation k)
  have hhom :
      clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
          (fun j ↦ σ (dkdvToLattice j)) -
        σ (k + 2, 1 - k) * σ (dkdvToLattice (3 * k)) =
        -(MvPolynomial.aeval σ (shift2DAlgEquiv ℚ (k + 1) (-k) discreteKdVEq)) := by
    have hnum :
        MvPolynomial.aeval σ
            (clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
              (fun j ↦ MvPolynomial.X (R := ℚ) (dkdvToLattice j))) =
          clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
            (fun j ↦ σ (dkdvToLattice j)) := by
      rw [clusterExchangeNum_def, clusterExchangeNum_def, map_add, map_prod, map_prod]
      simp only [map_pow, MvPolynomial.aeval_X]
    simpa only [map_sub, map_mul, map_neg, MvPolynomial.aeval_X, hnum] using hpoly
  have hden' : σ (dkdvToLattice (3 * k)) ≠ 0 := by simpa using hdenom
  constructor
  · intro hdiv
    have hmul :
        clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
            (fun j ↦ σ (dkdvToLattice j)) =
          σ (k + 2, 1 - k) * σ (dkdvToLattice (3 * k)) :=
      (div_eq_iff hden').mp hdiv
    have hneg : -(MvPolynomial.aeval σ (shift2DAlgEquiv ℚ (k + 1) (-k) discreteKdVEq)) = 0 := by
      rw [← hhom, hmul, sub_self]
    exact neg_eq_zero.mp hneg
  · intro hzero
    have hsub :
        clusterExchangeNum dkdvMatrix1 (3 * k) (Finset.Icc (3 * k - 3) (3 * k + 3))
            (fun j ↦ σ (dkdvToLattice j)) -
          σ (k + 2, 1 - k) * σ (dkdvToLattice (3 * k)) = 0 := by
      rw [hhom, hzero, neg_zero]
    exact (div_eq_iff hden').mpr (sub_eq_zero.mp hsub)

/-- Sequential `TauCeti.matrixMutation` applied along a finite list of vertices `verts : List ℤ`.
-/
def finiteBoxMutation (B : Matrix ℤ ℤ ℤ) (verts : List ℤ) : Matrix ℤ ℤ ℤ :=
  verts.foldl (TauCeti.matrixMutation (Function.Embedding.refl ℤ)) B

theorem finiteBoxMutation_def (B : Matrix ℤ ℤ ℤ) (verts : List ℤ) :
    finiteBoxMutation B verts =
      verts.foldl (TauCeti.matrixMutation (Function.Embedding.refl ℤ)) B := by rfl

@[simp]
theorem finiteBoxMutation_nil (B : Matrix ℤ ℤ ℤ) : finiteBoxMutation B [] = B := by rfl

@[simp]
theorem finiteBoxMutation_cons (B : Matrix ℤ ℤ ℤ) (m : ℤ) (ms : List ℤ) :
    finiteBoxMutation B (m :: ms) =
      finiteBoxMutation (TauCeti.matrixMutation (Function.Embedding.refl ℤ) B m) ms := by rfl

/-- Simultaneous composite mutation along a residue class `{ m : ℤ | m % step = r }` of an
independent set for a locally finite matrix of band width `R`. -/
def compositeMutateResidue (step r R : ℤ) (B : Matrix ℤ ℤ ℤ) : Matrix ℤ ℤ ℤ :=
  Matrix.of fun i j ↦
    if i % step = r ∨ j % step = r then -B i j
    else
      B i j +
        ∑ m ∈ (Finset.Icc (i - R) (i + R)).filter (fun m ↦ m % step = r),
          ((B i m)⁺ * (B m j)⁺ - (B i m)⁻ * (B m j)⁻)

theorem compositeMutateResidue_def (step r R : ℤ) (B : Matrix ℤ ℤ ℤ) :
    compositeMutateResidue step r R B = Matrix.of fun i j ↦
      if i % step = r ∨ j % step = r then -B i j
      else
        B i j +
          ∑ m ∈ (Finset.Icc (i - R) (i + R)).filter (fun m ↦ m % step = r),
            ((B i m)⁺ * (B m j)⁺ - (B i m)⁻ * (B m j)⁻) := by rfl

theorem compositeMutateResidue_apply (step r R : ℤ) (B : Matrix ℤ ℤ ℤ) (i j : ℤ) :
    compositeMutateResidue step r R B i j =
      if i % step = r ∨ j % step = r then -B i j
      else
        B i j +
          ∑ m ∈ (Finset.Icc (i - R) (i + R)).filter (fun m ↦ m % step = r),
            ((B i m)⁺ * (B m j)⁺ - (B i m)⁻ * (B m j)⁻) := by rfl

private theorem finiteBoxMutation_step_indep (step r : ℤ) (verts : List ℤ)
    (hnodup : verts.Nodup) (hres : ∀ m ∈ verts, m % step = r) :
    ∀ (B : Matrix ℤ ℤ ℤ),
      (∀ m₁ m₂, m₁ % step = r → m₂ % step = r → B m₁ m₂ = 0) →
      ∀ i j : ℤ,
        finiteBoxMutation B verts i j =
          if i % step = r ∧ j % step = r then 0
          else if i % step = r then (if i ∈ verts then -B i j else B i j)
          else if j % step = r then (if j ∈ verts then -B i j else B i j)
          else
            B i j +
              (verts.map fun m ↦ (B i m)⁺ * (B m j)⁺ - (B i m)⁻ * (B m j)⁻).sum := by
  induction verts with
  | nil =>
    intro B hindep i j
    by_cases hi : i % step = r <;> by_cases hj : j % step = r
    · simp [hi, hj, hindep i j hi hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  | cons m ms ih =>
    intro B hindep i j
    rw [finiteBoxMutation_cons]
    have hnodup' : ms.Nodup := (List.nodup_cons.mp hnodup).2
    have hm_not : m ∉ ms := (List.nodup_cons.mp hnodup).1
    have hm_res : m % step = r := hres m (List.mem_cons_self ..)
    have hres' : ∀ x ∈ ms, x % step = r := fun x hx ↦ hres x (List.mem_cons_of_mem m hx)
    let B₁ := TauCeti.matrixMutation (Function.Embedding.refl ℤ) B m
    have hindep₁ : ∀ m₁ m₂, m₁ % step = r → m₂ % step = r → B₁ m₁ m₂ = 0 := by
      intro m₁ m₂ hm₁ hm₂
      have h0 := hindep m₁ m₂ hm₁ hm₂
      have hm₁m : B m₁ m = 0 := hindep m₁ m hm₁ hm_res
      have hmm₂ : B m m₂ = 0 := hindep m m₂ hm_res hm₂
      dsimp [B₁]
      rw [TauCeti.matrixMutation_apply]
      split_ifs <;> simp [h0, hm₁m, hmm₂]
    have hIH := ih hnodup' hres' B₁ hindep₁ i j
    rw [hIH]
    by_cases hi : i % step = r <;> by_cases hj : j % step = r
    · simp [hi, hj]
    · simp only [hi, hj, and_false, ↓reduceIte, List.mem_cons]
      by_cases him : i = m
      · subst him
        have him_not : i ∉ ms := hm_not
        simp only [him_not, ↓reduceIte, true_or]
        change TauCeti.matrixMutation (Function.Embedding.refl ℤ) B i i j = -B i j
        exact TauCeti.matrixMutation_refl_apply_row B i j
      · have hBim : B i m = 0 := hindep i m hi hm_res
        have hB₁ij : B₁ i j = B i j := by
          dsimp [B₁]
          rw [TauCeti.matrixMutation_apply]
          have hj_ne : j ≠ m := fun h ↦ hj (h ▸ hm_res)
          simp [him, hj_ne, hBim]
        simp [him, hB₁ij]
    · simp only [hi, hj, false_and, ↓reduceIte, List.mem_cons]
      by_cases hjm : j = m
      · subst hjm
        have hjm_not : j ∉ ms := hm_not
        simp only [hjm_not, ↓reduceIte, true_or]
        change TauCeti.matrixMutation (Function.Embedding.refl ℤ) B j i j = -B i j
        exact TauCeti.matrixMutation_apply_col i
      · have hBmj : B m j = 0 := hindep m j hm_res hj
        have hB₁ij : B₁ i j = B i j := by
          dsimp [B₁]
          rw [TauCeti.matrixMutation_apply]
          have hi_ne : i ≠ m := fun h ↦ hi (h ▸ hm_res)
          simp [hi_ne, hjm, hBmj]
        simp [hjm, hB₁ij]
    · simp only [hi, hj, and_false, ↓reduceIte, List.map_cons, List.sum_cons]
      have hi_ne : i ≠ m := fun h ↦ hi (h ▸ hm_res)
      have hj_ne : j ≠ m := fun h ↦ hj (h ▸ hm_res)
      have hB₁ij : B₁ i j = B i j + (B i m)⁺ * (B m j)⁺ - (B i m)⁻ * (B m j)⁻ :=
        TauCeti.matrixMutation_refl_apply_of_ne hi_ne hj_ne
      have hmap :
          (ms.map fun x ↦ (B₁ i x)⁺ * (B₁ x j)⁺ - (B₁ i x)⁻ * (B₁ x j)⁻) =
            (ms.map fun x ↦ (B i x)⁺ * (B x j)⁺ - (B i x)⁻ * (B x j)⁻) := by
        refine List.map_congr_left fun x hx ↦ ?_
        have hx_res : x % step = r := hres' x hx
        have hx_ne : x ≠ m := fun h ↦ hm_not (h ▸ hx)
        have hBx : B x m = 0 := hindep x m hx_res hm_res
        have hmx : B m x = 0 := hindep m x hm_res hx_res
        have h1 : B₁ i x = B i x := by
          dsimp [B₁]
          rw [TauCeti.matrixMutation_apply]
          simp [hi_ne, hx_ne, hmx]
        have h2 : B₁ x j = B x j := by
          dsimp [B₁]
          rw [TauCeti.matrixMutation_apply]
          simp [hx_ne, hj_ne, hBx]
        rw [h1, h2]
      rw [hmap, hB₁ij]
      ring

private theorem list_sum_map_filter_eq {f : ℤ → ℤ} {p : ℤ → Bool} :
    ∀ l : List ℤ, (∀ m ∈ l, p m = false → f m = 0) →
      (l.map f).sum = ((l.filter p).map f).sum
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have hl : ∀ m ∈ l, p m = false → f m = 0 := fun m hm ↦ h m (List.mem_cons_of_mem a hm)
    by_cases hp : p a = true
    · simp [hp, list_sum_map_filter_eq l hl]
    · have hf : p a = false := Bool.eq_false_iff.mpr hp
      have ha0 : f a = 0 := h a (List.mem_cons_self ..) hf
      simp [hf, ha0, list_sum_map_filter_eq l hl]

/-- Any sequential `TauCeti.matrixMutation` pass `finiteBoxMutation` over a duplicate-free list
`verts` of vertices in `{ m | m % step = r }` covering `[i - R, i + R]` coincides at `(i, j)`
with the simultaneous composite mutation `compositeMutateResidue step r R B i j`. -/
theorem finiteBoxMutation_eq_compositeMutateResidue {step r R : ℤ} {B : Matrix ℤ ℤ ℤ}
    (hindep : ∀ m₁ m₂, m₁ % step = r → m₂ % step = r → B m₁ m₂ = 0)
    (hband : ∀ a b, R < |b - a| → B a b = 0)
    {verts : List ℤ} (hnodup : verts.Nodup) (hres : ∀ m ∈ verts, m % step = r)
    {i j : ℤ} (hi_mem : i % step = r → i ∈ verts) (hj_mem : j % step = r → j ∈ verts)
    (hcover : ∀ m ∈ Finset.Icc (i - R) (i + R), m % step = r → m ∈ verts) :
    finiteBoxMutation B verts i j = compositeMutateResidue step r R B i j := by
  rw [finiteBoxMutation_step_indep step r verts hnodup hres B hindep i j,
    compositeMutateResidue_apply]
  by_cases hi : i % step = r <;> by_cases hj : j % step = r
  · simp [hi, hj, hindep i j hi hj]
  · simp [hi, hj, hi_mem hi]
  · simp [hi, hj, hj_mem hj]
  · simp only [hi, hj, and_false, ↓reduceIte, or_self]
    congr 1
    have hnodup_filter :
        (verts.filter fun m ↦ decide (m ∈ Finset.Icc (i - R) (i + R))).Nodup :=
      hnodup.filter _
    have hzero_out :
        ∀ m ∈ verts, decide (m ∈ Finset.Icc (i - R) (i + R)) = false →
          (B i m)⁺ * (B m j)⁺ - (B i m)⁻ * (B m j)⁻ = 0 := by
      intro m _ hm
      have hm' : m ∉ Finset.Icc (i - R) (i + R) := by simpa using hm
      have hBim : B i m = 0 := by
        apply hband
        rw [lt_abs]
        simp only [Finset.mem_Icc] at hm'
        omega
      simp [hBim]
    rw [list_sum_map_filter_eq verts hzero_out, ← List.sum_toFinset _ hnodup_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
    exact ⟨fun ⟨hmv, hmi⟩ ↦ ⟨hmi, hres m hmv⟩, fun ⟨hmi, hmr⟩ ↦ ⟨hcover m hmi hmr, hmi⟩⟩

private theorem compositeMutateResidue_add_mul_step {step r R : ℤ} {B : Matrix ℤ ℤ ℤ}
    (hper : ∀ k a b : ℤ, B (a + k * step) (b + k * step) = B a b)
    (k i j : ℤ) :
    compositeMutateResidue step r R B (i + k * step) (j + k * step) =
      compositeMutateResidue step r R B i j := by
  simp only [compositeMutateResidue_apply, Int.add_mul_emod_self_right, hper]
  split_ifs with h
  · rfl
  · congr 1
    refine Finset.sum_bij (fun m _ ↦ m - k * step) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨by omega, ?_⟩
      have heq : m - k * step + k * step = m := by ring
      have hmod : (m - k * step + k * step) % step = (m - k * step) % step :=
        Int.add_mul_emod_self_right _ k step
      rw [heq] at hmod
      rw [← hmod]
      exact hm.2
    · intro m₁ _ m₂ _ hm
      omega
    · intro m' hm'
      refine ⟨m' + k * step, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm' ⊢
      refine ⟨by omega, ?_⟩
      rw [Int.add_mul_emod_self_right]
      exact hm'.2
    · intro m _
      have hm1 : (m - k * step) + k * step = m := by ring
      have hL : B (i + k * step) m = B i (m - k * step) := by
        simpa [hm1] using hper k i (m - k * step)
      have hR : B m (j + k * step) = B (m - k * step) j := by
        simpa [hm1] using hper k (m - k * step) j
      rw [hL, hR]

private theorem compositeMutateResidue_sum_pair (step r : ℤ) {B : Matrix ℤ ℤ ℤ}
    (hband : ∀ {a b : ℤ}, 3 < |b - a| → B a b = 0)
    {x y a b : ℤ} (hne : a ≠ b) (ha : a % step = r) (hb : b % step = r)
    (hsub : (Finset.Icc (x - 3) (x + 3)).filter (fun m ↦ m % step = r) ⊆ {a, b}) :
    ∑ m ∈ (Finset.Icc (x - 3) (x + 3)).filter (fun m ↦ m % step = r),
        ((B x m)⁺ * (B m y)⁺ - (B x m)⁻ * (B m y)⁻) =
      ((B x a)⁺ * (B a y)⁺ - (B x a)⁻ * (B a y)⁻) +
        ((B x b)⁺ * (B b y)⁺ - (B x b)⁻ * (B b y)⁻) := by
  have hsum_sub :
      ∑ m ∈ (Finset.Icc (x - 3) (x + 3)).filter (fun m ↦ m % step = r),
          ((B x m)⁺ * (B m y)⁺ - (B x m)⁻ * (B m y)⁻) =
        ∑ m ∈ ({a, b} : Finset ℤ), ((B x m)⁺ * (B m y)⁺ - (B x m)⁻ * (B m y)⁻) := by
    refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hnot
    have hmod : m % step = r := by rcases hm with rfl | rfl <;> assumption
    have h0 : B x m = 0 := by
      apply hband
      rw [lt_abs]
      omega
    simp [h0]
  rw [hsum_sub, Finset.sum_pair hne]

private theorem compositeMutateResidue_shift_delta (step r R delta : ℤ) (hstep : 0 < step)
    (hR : R ≤ 4) {B : Matrix ℤ ℤ ℤ}
    (hper : ∀ k a b : ℤ, B (a + k * step) (b + k * step) = B a b)
    (hskew : ∀ a b : ℤ, B a b = -B b a)
    (hband : ∀ {a b : ℤ}, R < |b - a| → B a b = 0)
    (hres_band : ∀ m x : ℤ, m % step = r → 2 < |x - m| → B m x = 0)
    (hsmall : ∀ i₀ : ℤ, 0 ≤ i₀ → i₀ < step → ∀ j₀ : ℤ, |j₀ - i₀| ≤ 4 →
      compositeMutateResidue step r R B (i₀ + delta) (j₀ + delta) = B i₀ j₀)
    (i j : ℤ) :
    compositeMutateResidue step r R B (i + delta) (j + delta) = B i j := by
  let k := i / step
  let i₀ := i % step
  let j₀ := j - k * step
  have hi_mod : i = i₀ + k * step := by
    have hdiv := Int.emod_add_mul_ediv i step
    rw [mul_comm] at hdiv
    dsimp [i₀, k]
    omega
  have hj_mod : j = j₀ + k * step := by dsimp [j₀]; omega
  have hi_eq : i + delta = (i₀ + delta) + k * step := by omega
  have hj_eq : j + delta = (j₀ + delta) + k * step := by omega
  rw [hi_eq, hj_eq, compositeMutateResidue_add_mul_step hper]
  rw [hi_mod, hj_mod, hper]
  by_cases hfar : 4 < |j₀ - i₀|
  · have hB0 : B i₀ j₀ = 0 := by
      apply hband
      rw [lt_abs] at hfar ⊢
      omega
    have hB1 : B (i₀ + delta) (j₀ + delta) = 0 := by
      apply hband
      rw [lt_abs] at hfar ⊢
      omega
    rw [compositeMutateResidue_apply, hB0]
    split_ifs with h
    · rw [hB1, neg_zero]
    · rw [hB1, zero_add]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hmj : 2 < |(j₀ + delta) - m| ∨ 2 < |m - (i₀ + delta)| := by
        rw [lt_abs] at hfar
        rw [lt_abs, lt_abs]
        omega
      rcases hmj with hmj | hmi
      · have h0 : B m (j₀ + delta) = 0 := hres_band m (j₀ + delta) hm.2 hmj
        simp [h0]
      · have h0 : B (i₀ + delta) m = 0 := by
          rw [hskew, hres_band m (i₀ + delta) hm.2 (by rwa [abs_sub_comm]), neg_zero]
        simp [h0]
  · exact hsmall i₀ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hstep) j₀
      (not_lt.mp hfar)

private theorem dkdvMatrix1_add_mul_three (k a b : ℤ) :
    dkdvMatrix1 (a + k * 3) (b + k * 3) = dkdvMatrix1 a b := by
  simp only [dkdvMatrix1_apply]
  have hi : (a + k * 3) % 3 = a % 3 := by omega
  have hd : b + k * 3 - (a + k * 3) = b - a := by omega
  rw [hi, hd]

/-- Composite mutation $\tilde{\mu}_0$ of `dkdvMatrix1` at `{ 3 * k | k : ℤ }` (`{l + n = 0}`). -/
def dkdv1MutateMod0 : Matrix ℤ ℤ ℤ := compositeMutateResidue 3 0 3 dkdvMatrix1

theorem dkdv1MutateMod0_def :
    dkdv1MutateMod0 = compositeMutateResidue 3 0 3 dkdvMatrix1 := by rfl

/-- Periodicity of Okubo's first discrete KdV quiver under $\tilde{\mu}_0$ (`main2.tex:374-407`):
the mutated matrix has the exact same entries as `dkdvMatrix1` shifted by horizontal coordinate `+1`
(`i ↦ i + 1`). -/
theorem dkdv1MutateMod0_shift (i j : ℤ) : dkdv1MutateMod0 (i + 1) (j + 1) = dkdvMatrix1 i j := by
  rw [dkdv1MutateMod0_def]
  refine compositeMutateResidue_shift_delta 3 0 3 1 (by omega) (by omega)
    dkdvMatrix1_add_mul_three dkdvMatrix1_skew dkdvMatrix1_eq_zero_of_three_lt ?_ ?_ i j
  · intro m x hm hx
    rw [lt_abs] at hx
    have hm' : m = 3 * (m / 3) := by omega
    rw [hm', dkdvMatrix1_three_mul]
    dsimp
    omega
  · intro i₀ hi0 hi3 j₀ hj0
    rw [abs_le] at hj0
    rw [compositeMutateResidue_apply]
    have hi_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by omega
    have hj_cases : j₀ = -4 ∨ j₀ = -3 ∨ j₀ = -2 ∨ j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 ∨
        j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 ∨ j₀ = 6 := by omega
    split_ifs with h
    · rcases hi_cases with rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd h (by decide)
        | (simp only [dkdvMatrix1_apply]; decide)
    · have hxi : (i₀ + 1) % 3 ≠ 0 := fun h0 ↦ h (Or.inl h0)
      rw [compositeMutateResidue_sum_pair 3 0 dkdvMatrix1_eq_zero_of_three_lt
        (a := 3 * ((i₀ + 1) / 3)) (b := 3 * ((i₀ + 1) / 3) + 3)
        (by omega) (by omega) (by omega) (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega)]
      rcases hi_cases with rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd (by decide) h
        | (simp only [dkdvMatrix1_apply]; decide)

/-- Finite-box `TauCeti.matrixMutation` agreement for $\tilde{\mu}_0$ on `dkdvMatrix1`. -/
theorem finiteBoxMutation_dkdvMatrix1_mod0 {verts : List ℤ} (hnodup : verts.Nodup)
    (hres : ∀ m ∈ verts, m % 3 = 0) {i j : ℤ}
    (hi_mem : (i + 1) % 3 = 0 → i + 1 ∈ verts)
    (hj_mem : (j + 1) % 3 = 0 → j + 1 ∈ verts)
    (hcover : ∀ m ∈ Finset.Icc (i - 2) (i + 4), m % 3 = 0 → m ∈ verts) :
    finiteBoxMutation dkdvMatrix1 verts (i + 1) (j + 1) = dkdvMatrix1 i j := by
  have hcover' : ∀ m ∈ Finset.Icc (i + 1 - 3) (i + 1 + 3), m % 3 = 0 → m ∈ verts := by
    intro m hm hmr
    apply hcover m _ hmr
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hindep : ∀ m₁ m₂, m₁ % 3 = 0 → m₂ % 3 = 0 → dkdvMatrix1 m₁ m₂ = 0 := by
    intro m₁ m₂ hm₁ hm₂
    rw [dkdvMatrix1_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm₁))]
    omega
  have hband : ∀ a b, (3 : ℤ) < |b - a| → dkdvMatrix1 a b = 0 := fun _ _ h ↦
    dkdvMatrix1_eq_zero_of_three_lt h
  rw [finiteBoxMutation_eq_compositeMutateResidue hindep hband hnodup hres hi_mem hj_mem hcover']
  exact dkdv1MutateMod0_shift i j

/-- Composite mutation $\tilde{\mu}_2$ of `dkdvMatrix1` at `{ 3 * k + 2 | k : ℤ }` (`{l + n = 2}`).
-/
def dkdv1MutateMod2 : Matrix ℤ ℤ ℤ := compositeMutateResidue 3 2 3 dkdvMatrix1

theorem dkdv1MutateMod2_def :
    dkdv1MutateMod2 = compositeMutateResidue 3 2 3 dkdvMatrix1 := by rfl

/-- Periodicity of Okubo's first discrete KdV quiver under $\tilde{\mu}_2$ (`main2.tex:409-411`):
the mutated matrix has the exact same entries as `dkdvMatrix1` shifted by horizontal coordinate `-1`
(`i ↦ i - 1`). -/
theorem dkdv1MutateMod2_shift (i j : ℤ) : dkdv1MutateMod2 (i - 1) (j - 1) = dkdvMatrix1 i j := by
  have heq : dkdv1MutateMod2 (i - 1) (j - 1) = dkdv1MutateMod2 (i + (-1)) (j + (-1)) := rfl
  rw [heq, dkdv1MutateMod2_def]
  refine compositeMutateResidue_shift_delta 3 2 3 (-1) (by omega) (by omega)
    dkdvMatrix1_add_mul_three dkdvMatrix1_skew dkdvMatrix1_eq_zero_of_three_lt ?_ ?_ i j
  · intro m x hm hx
    rw [lt_abs] at hx
    have hm' : m = 3 * ((m - 2) / 3) + 2 := by omega
    rw [hm', dkdvMatrix1_three_mul_add_two]
    dsimp
    omega
  · intro i₀ hi0 hi3 j₀ hj0
    rw [abs_le] at hj0
    rw [compositeMutateResidue_apply]
    have hi_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by omega
    have hj_cases : j₀ = -4 ∨ j₀ = -3 ∨ j₀ = -2 ∨ j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 ∨
        j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 ∨ j₀ = 6 := by omega
    split_ifs with h
    · rcases hi_cases with rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd h (by decide)
        | (simp only [dkdvMatrix1_apply]; decide)
    · have hxi : (i₀ + (-1)) % 3 ≠ 2 := fun h2 ↦ h (Or.inl h2)
      rw [compositeMutateResidue_sum_pair 3 2 dkdvMatrix1_eq_zero_of_three_lt
        (a := 3 * ((i₀ + (-1)) / 3) - 1) (b := 3 * ((i₀ + (-1)) / 3) + 2)
        (by omega) (by omega) (by omega) (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega)]
      rcases hi_cases with rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd (by decide) h
        | (simp only [dkdvMatrix1_apply]; decide)

/-- Finite-box `TauCeti.matrixMutation` agreement for $\tilde{\mu}_2$ on `dkdvMatrix1`. -/
theorem finiteBoxMutation_dkdvMatrix1_mod2 {verts : List ℤ} (hnodup : verts.Nodup)
    (hres : ∀ m ∈ verts, m % 3 = 2) {i j : ℤ}
    (hi_mem : (i - 1) % 3 = 2 → i - 1 ∈ verts)
    (hj_mem : (j - 1) % 3 = 2 → j - 1 ∈ verts)
    (hcover : ∀ m ∈ Finset.Icc (i - 4) (i + 2), m % 3 = 2 → m ∈ verts) :
    finiteBoxMutation dkdvMatrix1 verts (i - 1) (j - 1) = dkdvMatrix1 i j := by
  have hcover' : ∀ m ∈ Finset.Icc (i - 1 - 3) (i - 1 + 3), m % 3 = 2 → m ∈ verts := by
    intro m hm hmr
    apply hcover m _ hmr
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hindep : ∀ m₁ m₂, m₁ % 3 = 2 → m₂ % 3 = 2 → dkdvMatrix1 m₁ m₂ = 0 := by
    intro m₁ m₂ hm₁ hm₂
    have h0 : m₁ % 3 ≠ 0 := by omega
    have h1 : m₁ % 3 ≠ 1 := by omega
    rw [dkdvMatrix1_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    omega
  have hband : ∀ a b, (3 : ℤ) < |b - a| → dkdvMatrix1 a b = 0 := fun _ _ h ↦
    dkdvMatrix1_eq_zero_of_three_lt h
  rw [finiteBoxMutation_eq_compositeMutateResidue hindep hband hnodup hres hi_mem hj_mem hcover']
  exact dkdv1MutateMod2_shift i j

end FirstQuiverMutations

section SecondQuiverAndSomos4

/-- Translation map from 1D indices `i : ℤ` of the second discrete KdV quiver
(`\label{quiver:dkdv2}`) to 2D lattice coordinates `(l, n)` with `0 ≤ l + 2 * n ≤ 3`. -/
def dkdv2ToLattice (i : ℤ) : ℤ × ℤ :=
  (2 * (i / 4) + i % 4, -(i / 4))

theorem dkdv2ToLattice_def (i : ℤ) :
    dkdv2ToLattice i = (2 * (i / 4) + i % 4, -(i / 4)) := by rfl

@[simp]
theorem dkdv2ToLattice_four_mul (k : ℤ) : dkdv2ToLattice (4 * k) = (2 * k, -k) := by
  rw [dkdv2ToLattice_def]
  have h1 : (4 * k) / 4 = k := by omega
  have h2 : (4 * k) % 4 = 0 := by omega
  simp [h1, h2]

@[simp]
theorem dkdv2ToLattice_four_mul_add_one (k : ℤ) :
    dkdv2ToLattice (4 * k + 1) = (2 * k + 1, -k) := by
  rw [dkdv2ToLattice_def]
  have h1 : (4 * k + 1) / 4 = k := by omega
  have h2 : (4 * k + 1) % 4 = 1 := by omega
  simp [h1, h2]

@[simp]
theorem dkdv2ToLattice_four_mul_add_two (k : ℤ) :
    dkdv2ToLattice (4 * k + 2) = (2 * k + 2, -k) := by
  rw [dkdv2ToLattice_def]
  have h1 : (4 * k + 2) / 4 = k := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  simp [h1, h2]

@[simp]
theorem dkdv2ToLattice_four_mul_add_three (k : ℤ) :
    dkdv2ToLattice (4 * k + 3) = (2 * k + 3, -k) := by
  rw [dkdv2ToLattice_def]
  have h1 : (4 * k + 3) / 4 = k := by omega
  have h2 : (4 * k + 3) % 4 = 3 := by omega
  simp [h1, h2]

/-- Inverse coordinate map `(l, n) ↦ l - 2 * n` on the strip `0 ≤ l + 2 * n ≤ 3`. -/
def dkdv2FromLattice (u : ℤ × ℤ) : ℤ := u.1 - 2 * u.2

theorem dkdv2FromLattice_def (u : ℤ × ℤ) : dkdv2FromLattice u = u.1 - 2 * u.2 := by rfl

@[simp]
theorem dkdv2FromLattice_apply (l n : ℤ) : dkdv2FromLattice (l, n) = l - 2 * n := by rfl

@[simp]
theorem dkdv2FromLattice_dkdv2ToLattice (i : ℤ) :
    dkdv2FromLattice (dkdv2ToLattice i) = i := by
  rw [dkdv2ToLattice_def, dkdv2FromLattice_apply]
  omega

theorem dkdv2ToLattice_dkdv2FromLattice {u : ℤ × ℤ} (h0 : 0 ≤ u.1 + 2 * u.2)
    (h3 : u.1 + 2 * u.2 ≤ 3) : dkdv2ToLattice (dkdv2FromLattice u) = u := by
  rw [dkdv2FromLattice_def, dkdv2ToLattice_def]
  ext <;> dsimp <;> omega

theorem dkdv2ToLattice_sum_bounds (i : ℤ) :
    0 ≤ (dkdv2ToLattice i).1 + 2 * (dkdv2ToLattice i).2 ∧
      (dkdv2ToLattice i).1 + 2 * (dkdv2ToLattice i).2 ≤ 3 := by
  rw [dkdv2ToLattice_def]
  dsimp
  omega

theorem dkdv2ToLattice_injective : Function.Injective dkdv2ToLattice := by
  intro i j hij
  have h := congrArg dkdv2FromLattice hij
  simpa using h

/-- Equivalence between `ℤ` and the strip `{ u : ℤ × ℤ // 0 ≤ u.1 + 2 * u.2 ≤ 3 }`. -/
def dkdv2Coord : ℤ ≃ { u : ℤ × ℤ // 0 ≤ u.1 + 2 * u.2 ∧ u.1 + 2 * u.2 ≤ 3 } where
  toFun i := ⟨dkdv2ToLattice i, dkdv2ToLattice_sum_bounds i⟩
  invFun u := dkdv2FromLattice u.1
  left_inv i := dkdv2FromLattice_dkdv2ToLattice i
  right_inv u := Subtype.ext (dkdv2ToLattice_dkdv2FromLattice u.2.1 u.2.2)

@[simp]
theorem dkdv2Coord_apply (i : ℤ) : (dkdv2Coord i : ℤ × ℤ) = dkdv2ToLattice i := by rfl

@[simp]
theorem dkdv2Coord_symm_apply (u : { u : ℤ × ℤ // 0 ≤ u.1 + 2 * u.2 ∧ u.1 + 2 * u.2 ≤ 3 }) :
    dkdv2Coord.symm u = dkdv2FromLattice u.1 := by rfl

/-- Skew-symmetric integer exchange matrix of the second discrete KdV quiver
(`\label{quiver:dkdv2}`). -/
def dkdvMatrix2 : Matrix ℤ ℤ ℤ :=
  Matrix.of fun i j ↦
    let d := j - i
    if i % 4 = 0 then
      if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0
    else if i % 4 = 1 then
      if d = -3 then -1
      else if d = -2 ∨ d = -1 ∨ d = 2 then 1
      else if d = 1 then -2
      else 0
    else if i % 4 = 2 then
      if d = 1 then -1
      else if d = -1 then 2
      else if d = -2 ∨ d = 2 then -1
      else if d = 3 then 1
      else 0
    else
      if d = -2 ∨ d = 2 then -1 else if d = -1 ∨ d = 1 then 1 else 0

theorem dkdvMatrix2_def :
    dkdvMatrix2 = Matrix.of fun i j ↦
      let d := j - i
      if i % 4 = 0 then
        if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0
      else if i % 4 = 1 then
        if d = -3 then -1
        else if d = -2 ∨ d = -1 ∨ d = 2 then 1
        else if d = 1 then -2
        else 0
      else if i % 4 = 2 then
        if d = 1 then -1
        else if d = -1 then 2
        else if d = -2 ∨ d = 2 then -1
        else if d = 3 then 1
        else 0
      else
        if d = -2 ∨ d = 2 then -1 else if d = -1 ∨ d = 1 then 1 else 0 := by rfl

theorem dkdvMatrix2_apply (i j : ℤ) :
    dkdvMatrix2 i j =
      let d := j - i
      if i % 4 = 0 then
        if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0
      else if i % 4 = 1 then
        if d = -3 then -1
        else if d = -2 ∨ d = -1 ∨ d = 2 then 1
        else if d = 1 then -2
        else 0
      else if i % 4 = 2 then
        if d = 1 then -1
        else if d = -1 then 2
        else if d = -2 ∨ d = 2 then -1
        else if d = 3 then 1
        else 0
      else
        if d = -2 ∨ d = 2 then -1 else if d = -1 ∨ d = 1 then 1 else 0 := by rfl

theorem dkdvMatrix2_four_mul (k j : ℤ) :
    dkdvMatrix2 (4 * k) j =
      let d := j - 4 * k
      if d = -2 ∨ d = 2 then 1 else if d = -1 ∨ d = 1 then -1 else 0 := by
  rw [dkdvMatrix2_apply]
  have hm : (4 * k) % 4 = 0 := by omega
  simp [hm]

theorem dkdvMatrix2_skew (i j : ℤ) : dkdvMatrix2 i j = -dkdvMatrix2 j i := by
  simp only [dkdvMatrix2_apply]
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hi with h | h | h | h <;> rcases hj with g | g | g | g <;> omega

@[simp]
theorem dkdvMatrix2_diag (i : ℤ) : dkdvMatrix2 i i = 0 := by
  have h := dkdvMatrix2_skew i i
  omega

theorem dkdvMatrix2_periodic (i j : ℤ) : dkdvMatrix2 (i + 4) (j + 4) = dkdvMatrix2 i j := by
  simp only [dkdvMatrix2_apply]
  have hi : (i + 4) % 4 = i % 4 := by omega
  have hd : j + 4 - (i + 4) = j - i := by omega
  rw [hi, hd]

theorem dkdvMatrix2_eq_zero_of_three_lt {i j : ℤ} (h : 3 < |j - i|) : dkdvMatrix2 i j = 0 := by
  rw [lt_abs] at h
  rw [dkdvMatrix2_apply]
  have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> simp only [hi] <;> omega

/-- `dkdvMatrix2` bundled as a `TauCeti.ExchangeMatrix` with unit skew-symmetrizer. -/
def dkdvExchangeMatrix2 : TauCeti.ExchangeMatrix (Function.Embedding.refl ℤ) where
  matrix := dkdvMatrix2
  symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer :=
    { pos := fun _ ↦ by decide
      mul_apply := fun i j ↦ by
        change 1 * dkdvMatrix2 i j = -(1 * dkdvMatrix2 j i)
        simp [dkdvMatrix2_skew i j] }

@[simp]
theorem dkdvExchangeMatrix2_matrix : dkdvExchangeMatrix2.matrix = dkdvMatrix2 := by rfl

@[simp]
theorem dkdvExchangeMatrix2_symmetrizer (i : ℤ) : dkdvExchangeMatrix2.symmetrizer i = 1 := by
  rfl

/-- Exact match between `dkdvMatrix2` (under `dkdv2FromLattice`) and all 26 arrows of the TikZ
quiver `\label{quiver:dkdv2}`. -/
theorem quiver_dkdv2_arrows :
    dkdvMatrix2 (dkdv2FromLattice (1, 1)) (dkdv2FromLattice (0, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (1, 0)) (dkdv2FromLattice (1, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (2, -1)) (dkdv2FromLattice (2, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (3, -1)) (dkdv2FromLattice (2, -1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (3, 0)) (dkdv2FromLattice (2, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (2, 0)) (dkdv2FromLattice (1, 0)) = 2 ∧
    dkdvMatrix2 (dkdv2FromLattice (3, -1)) (dkdv2FromLattice (3, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (2, 0)) (dkdv2FromLattice (3, -1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (3, 0)) (dkdv2FromLattice (2, -1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (4, -1)) (dkdv2FromLattice (3, -1)) = 2 ∧
    dkdvMatrix2 (dkdv2FromLattice (2, -1)) (dkdv2FromLattice (4, -1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (1, 0)) (dkdv2FromLattice (3, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (1, 0)) (dkdv2FromLattice (0, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (0, 0)) (dkdv2FromLattice (0, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (1, 1)) (dkdv2FromLattice (0, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (0, 1)) (dkdv2FromLattice (1, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (0, 0)) (dkdv2FromLattice (2, 0)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (0, 1)) (dkdv2FromLattice (-1, 1)) = 2 ∧
    dkdvMatrix2 (dkdv2FromLattice (-1, 1)) (dkdv2FromLattice (-1, 2)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-1, 1)) (dkdv2FromLattice (-2, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-1, 2)) (dkdv2FromLattice (-2, 2)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-2, 1)) (dkdv2FromLattice (-2, 2)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-1, 2)) (dkdv2FromLattice (-2, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-2, 2)) (dkdv2FromLattice (-1, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-2, 1)) (dkdv2FromLattice (0, 1)) = 1 ∧
    dkdvMatrix2 (dkdv2FromLattice (-1, 1)) (dkdv2FromLattice (1, 1)) = 1 := by
  simp only [dkdv2FromLattice_apply, dkdvMatrix2_apply]
  decide

private theorem dkdvMatrix2_exchange_pos_filter (k : ℤ) :
    (Finset.Icc (4 * k - 3) (4 * k + 3)).filter (fun j ↦ 0 < dkdvMatrix2 (4 * k) j) =
      {4 * k - 2, 4 * k + 2} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    dkdvMatrix2_four_mul]
  omega

private theorem dkdvMatrix2_exchange_neg_filter (k : ℤ) :
    (Finset.Icc (4 * k - 3) (4 * k + 3)).filter (fun j ↦ dkdvMatrix2 (4 * k) j < 0) =
      {4 * k - 1, 4 * k + 1} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
    dkdvMatrix2_four_mul]
  omega

/-- Seed exchange relation at vertex `4 * k` ($\sigma_{2k}^{-k}$) of `dkdvMatrix2` reproduces
the `(2 * k + 1, -k)` shift of `discreteKdVEq`. -/
theorem dkdvMatrix2_exchange_relation (k : ℤ) :
    clusterExchangeNum dkdvMatrix2 (4 * k) (Finset.Icc (4 * k - 3) (4 * k + 3))
        (fun j ↦ MvPolynomial.X (dkdv2ToLattice j)) -
      MvPolynomial.X (2 * k + 2, 1 - k) * MvPolynomial.X (dkdv2ToLattice (4 * k)) =
      -(shift2DAlgEquiv ℚ (2 * k + 1) (-k) discreteKdVEq) := by
  rw [clusterExchangeNum_def, dkdvMatrix2_exchange_pos_filter, dkdvMatrix2_exchange_neg_filter]
  have hne1 : (4 * k - 2 : ℤ) ≠ 4 * k + 2 := by omega
  have hne2 : (4 * k - 1 : ℤ) ≠ 4 * k + 1 := by omega
  rw [Finset.prod_pair hne1, Finset.prod_pair hne2]
  have hb1 : dkdvMatrix2 (4 * k) (4 * k - 2) = 1 := by
    rw [dkdvMatrix2_four_mul]; dsimp; omega
  have hb2 : dkdvMatrix2 (4 * k) (4 * k + 2) = 1 := by
    rw [dkdvMatrix2_four_mul]; dsimp; omega
  have hb3 : dkdvMatrix2 (4 * k) (4 * k - 1) = -1 := by
    rw [dkdvMatrix2_four_mul]; dsimp; omega
  have hb4 : dkdvMatrix2 (4 * k) (4 * k + 1) = -1 := by
    rw [dkdvMatrix2_four_mul]; dsimp; omega
  rw [hb1, hb2, hb3, hb4]
  have hl1 : dkdv2ToLattice (4 * k - 2) = (2 * k, 1 - k) := by
    have h : 4 * k - 2 = 4 * (k - 1) + 2 := by ring
    rw [h, dkdv2ToLattice_four_mul_add_two]
    ext <;> dsimp <;> ring
  have hl2 : dkdv2ToLattice (4 * k - 1) = (2 * k + 1, 1 - k) := by
    have h : 4 * k - 1 = 4 * (k - 1) + 3 := by ring
    rw [h, dkdv2ToLattice_four_mul_add_three]
    ext <;> dsimp <;> ring
  rw [hl1, hl2, dkdv2ToLattice_four_mul_add_two, dkdv2ToLattice_four_mul_add_one,
    dkdv2ToLattice_four_mul, shift2DAlgEquiv_discreteKdVEq]
  have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  have h2 : (-k) + 1 = 1 - k := by ring
  have h3 : 2 * k + 1 - 1 = 2 * k := by ring
  rw [h1, h2, h3]
  simp only [Int.toNat_one, pow_one, neg_neg]
  ring

private theorem dkdvMatrix2_add_mul_four (k a b : ℤ) :
    dkdvMatrix2 (a + k * 4) (b + k * 4) = dkdvMatrix2 a b := by
  simp only [dkdvMatrix2_apply]
  have hi : (a + k * 4) % 4 = a % 4 := by omega
  have hd : b + k * 4 - (a + k * 4) = b - a := by omega
  rw [hi, hd]

/-- Composite mutation of `dkdvMatrix2` at `{ 4 * k | k : ℤ }` (`{l + 2n = 0}`). -/
def dkdv2MutateMod0 : Matrix ℤ ℤ ℤ := compositeMutateResidue 4 0 3 dkdvMatrix2

theorem dkdv2MutateMod0_def :
    dkdv2MutateMod0 = compositeMutateResidue 4 0 3 dkdvMatrix2 := by rfl

/-- Periodicity of the second discrete KdV quiver under composite mutation at `{ 4 * k | k : ℤ }`:
horizontal coordinate shifts by `+1` (`i ↦ i + 1`). -/
theorem dkdv2MutateMod0_shift (i j : ℤ) : dkdv2MutateMod0 (i + 1) (j + 1) = dkdvMatrix2 i j := by
  rw [dkdv2MutateMod0_def]
  refine compositeMutateResidue_shift_delta 4 0 3 1 (by omega) (by omega)
    dkdvMatrix2_add_mul_four dkdvMatrix2_skew dkdvMatrix2_eq_zero_of_three_lt ?_ ?_ i j
  · intro m x hm hx
    rw [lt_abs] at hx
    have hm' : m = 4 * (m / 4) := by omega
    rw [hm', dkdvMatrix2_four_mul]
    dsimp
    omega
  · intro i₀ hi0 hi4 j₀ hj0
    rw [abs_le] at hj0
    rw [compositeMutateResidue_apply]
    have hi_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by omega
    have hj_cases : j₀ = -4 ∨ j₀ = -3 ∨ j₀ = -2 ∨ j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 ∨
        j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 ∨ j₀ = 6 ∨ j₀ = 7 := by omega
    split_ifs with h
    · rcases hi_cases with rfl | rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd h (by decide)
        | (simp only [dkdvMatrix2_apply]; decide)
    · have hxi : (i₀ + 1) % 4 ≠ 0 := fun h0 ↦ h (Or.inl h0)
      rw [compositeMutateResidue_sum_pair 4 0 dkdvMatrix2_eq_zero_of_three_lt
        (a := 4 * ((i₀ + 1) / 4)) (b := 4 * ((i₀ + 1) / 4) + 4)
        (by omega) (by omega) (by omega) (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega)]
      rcases hi_cases with rfl | rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd (by decide) h
        | (simp only [dkdvMatrix2_apply]; decide)

/-- Finite-box `TauCeti.matrixMutation` agreement for the composite mutation at `{4k | k : ℤ}`
on `dkdvMatrix2`. -/
theorem finiteBoxMutation_dkdvMatrix2_mod0 {verts : List ℤ} (hnodup : verts.Nodup)
    (hres : ∀ m ∈ verts, m % 4 = 0) {i j : ℤ}
    (hi_mem : (i + 1) % 4 = 0 → i + 1 ∈ verts)
    (hj_mem : (j + 1) % 4 = 0 → j + 1 ∈ verts)
    (hcover : ∀ m ∈ Finset.Icc (i - 2) (i + 4), m % 4 = 0 → m ∈ verts) :
    finiteBoxMutation dkdvMatrix2 verts (i + 1) (j + 1) = dkdvMatrix2 i j := by
  have hcover' : ∀ m ∈ Finset.Icc (i + 1 - 3) (i + 1 + 3), m % 4 = 0 → m ∈ verts := by
    intro m hm hmr
    apply hcover m _ hmr
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hindep : ∀ m₁ m₂, m₁ % 4 = 0 → m₂ % 4 = 0 → dkdvMatrix2 m₁ m₂ = 0 := by
    intro m₁ m₂ hm₁ hm₂
    rw [dkdvMatrix2_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm₁))]
    omega
  have hband : ∀ a b, (3 : ℤ) < |b - a| → dkdvMatrix2 a b = 0 := fun _ _ h ↦
    dkdvMatrix2_eq_zero_of_three_lt h
  rw [finiteBoxMutation_eq_compositeMutateResidue hindep hband hnodup hres hi_mem hj_mem hcover']
  exact dkdv2MutateMod0_shift i j

theorem somos4Matrix_skew (r s : Fin 4) : somos4Matrix r s = -somos4Matrix s r :=
  (isSkewSymmetricMatrix_iff _).mp isSkewSymmetricMatrix_somos4Matrix r s

/-- Somos-4 exchange matrix bundled as a `TauCeti.ExchangeMatrix`. -/
def somos4ExchangeMatrix : TauCeti.ExchangeMatrix (Function.Embedding.refl (Fin 4)) where
  matrix := somos4Matrix
  symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer :=
    { pos := fun _ ↦ by decide
      mul_apply := fun r s ↦ by
        change 1 * somos4Matrix r s = -(1 * somos4Matrix s r)
        simp [somos4Matrix_skew r s] }

@[simp]
theorem somos4ExchangeMatrix_matrix : somos4ExchangeMatrix.matrix = somos4Matrix := by rfl

@[simp]
theorem somos4ExchangeMatrix_symmetrizer (r : Fin 4) : somos4ExchangeMatrix.symmetrizer r = 1 := by
  rfl

/-- Exact match between `somos4Matrix` and the arrows of `\label{qui:somos4}` (`1..4 ↔ 0..3`).
-/
theorem quiver_somos4_arrows :
    somos4Matrix 1 0 = 1 ∧
    somos4Matrix 3 2 = 1 ∧
    somos4Matrix 2 1 = 3 ∧
    somos4Matrix 0 2 = 2 ∧
    somos4Matrix 1 3 = 2 ∧
    somos4Matrix 3 0 = 1 := by
  rw [somos4Matrix_def]
  decide

private theorem finset_Icc_neg_one_one : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- `(2, -1)` reduction of `dkdvMatrix2` along fibers `l + 2n ≡ s (mod 4)` equals `somos4Matrix`.
-/
theorem dkdvMatrix2_somos4_reduction (r s : Fin 4) {a b : ℤ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    (∑ k ∈ Finset.Icc a b, dkdvMatrix2 (r : ℤ) (4 * k + (s : ℤ))) = somos4Matrix r s := by
  have hsub : Finset.Icc (-1 : ℤ) 1 ⊆ Finset.Icc a b := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.Icc a b, k ∉ Finset.Icc (-1 : ℤ) 1 →
      dkdvMatrix2 (r : ℤ) (4 * k + (s : ℤ)) = 0 := by
    intro k _ hk
    apply dkdvMatrix2_eq_zero_of_three_lt
    rw [lt_abs]
    simp only [Finset.mem_Icc] at hk
    have hr : (0 : ℤ) ≤ r ∧ (r : ℤ) ≤ 3 := ⟨Int.natCast_nonneg _, by omega⟩
    have hs : (0 : ℤ) ≤ s ∧ (s : ℤ) ≤ 3 := ⟨Int.natCast_nonneg _, by omega⟩
    omega
  have hsum_eq :
      (∑ k ∈ Finset.Icc a b, dkdvMatrix2 (r : ℤ) (4 * k + (s : ℤ))) =
        ∑ k ∈ Finset.Icc (-1 : ℤ) 1, dkdvMatrix2 (r : ℤ) (4 * k + (s : ℤ)) :=
    (Finset.sum_subset hsub hzero).symm
  rw [hsum_eq, finset_Icc_neg_one_one]
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, somos4Matrix_def]
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, dkdvMatrix2_apply] <;>
    decide

end SecondQuiverAndSomos4

end Papers.arxiv_2404_02055
