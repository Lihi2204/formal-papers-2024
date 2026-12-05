module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, "Exact Eigenvalues and
   Eigenvectors for Some n-Dimensional Matrices", arXiv:2411.08239,
   https://arxiv.org/abs/2411.08239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Structured Matrices, Trigonometric Modes, and Ghost-Folding Identities

This module defines the structured matrix families and trigonometric eigenvector modes studied in
Quanling Deng, *Exact Eigenvalues and Eigenvectors for Some n-Dimensional Matrices*
(`arXiv:2411.08239`), built on `Matrix.bandedToeplitz` (`PaperLib.Analysis.Toeplitz.Basic`),
`Matrix.antitranspose` (`TauCeti.LinearAlgebra.Matrix.Antitranspose`), and
`Matrix.discreteSineMode` (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson`).

## Main declarations

* `Papers.arxiv_2411_08239.symmBandedToeplitz`: symmetric `(2m + 1)`-banded Toeplitz matrix
  `T^{(\alpha, m)}` via `Matrix.bandedToeplitz`.
* `Papers.arxiv_2411_08239.hankelSet1`, `Papers.arxiv_2411_08239.antiHankelSet2`,
  `Papers.arxiv_2411_08239.hankelSetMixed`, `Papers.arxiv_2411_08239.hankelSetMixedLiteral`:
  the non-persymmetric Hankel boundary correction matrices in Section 2.1.
* `Papers.arxiv_2411_08239.altSymmTridiag`, `Papers.arxiv_2411_08239.altTridiag`:
  symmetric and non-symmetric row-alternating tridiagonal matrices `G^{(\alpha)}` in Sections 2.2
  and 3.1.
* `Papers.arxiv_2411_08239.altPentadiag`, `Papers.arxiv_2411_08239.altBanded`:
  row-alternating pentadiagonal and `(2m + 1)`-banded matrices `G^{(\alpha)}` and `G^{(\alpha,m)}`
  in Sections 3.2 and 3.3.
* `Papers.arxiv_2411_08239.modeSet1`, `Papers.arxiv_2411_08239.modeSet2`,
  `Papers.arxiv_2411_08239.modeMixed`, `Papers.arxiv_2411_08239.modeAltEven`,
  `Papers.arxiv_2411_08239.modeSet5`: discrete trigonometric mode families with nonzero,
  orthogonality, linear independence, and ghost-folding matrix-vector action identities.

## Source correspondence

Corresponds to matrix definitions \eqref{eq:T}, \eqref{eq:h1}, \eqref{eq:h2}, \eqref{eq:g1},
\eqref{eq:g2}, \eqref{eq:g3}, \eqref{eq:g4} and eigenvector forms in `gmevp.tex`
(`arXiv:2411.08239`).

## Formalization Notes

See `README.md#formalization-notes` for discrepancies between the literal formulas
\eqref{eq:h2}/\eqref{eq:set22} and the ghost-reflection boundary structure (captured here via
`hankelSetMixed` vs. `hankelSetMixedLiteral`).
-/

@[expose] public section

namespace Papers.arxiv_2411_08239

/-! ### 1. Matrix Constructors and Entry APIs -/

section MatrixDefs

/-- Symmetric `(2m + 1)`-banded Toeplitz matrix `T^{(\xi, m)}` with diagonal `ξ 0` and `l`-th
sub- and super-diagonal `ξ l` (`1 ≤ l ≤ m`), implemented via `Matrix.bandedToeplitz`. -/
def symmBandedToeplitz (n m : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.bandedToeplitz n m (fun r ↦ ξ (r.1 + 1)) (ξ 0) (fun r ↦ ξ (r.1 + 1))

/-- Definitional expansion of `symmBandedToeplitz`. -/
theorem symmBandedToeplitz_def (n m : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) :
    symmBandedToeplitz n m ξ =
      Matrix.bandedToeplitz n m (fun r ↦ ξ (r.1 + 1)) (ξ 0) (fun r ↦ ξ (r.1 + 1)) :=
  rfl

/-- Symmetry of `symmBandedToeplitz n m ξ`. -/
theorem isSymm_symmBandedToeplitz (n m : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) :
    (symmBandedToeplitz n m ξ).IsSymm :=
  Matrix.isSymm_bandedToeplitz_of_eq (fun r ↦ ξ (r.1 + 1)) (ξ 0)

/-- Entry formula for `symmBandedToeplitz` in terms of `Int.natAbs ((i : ℤ) - j)`. -/
@[simp, grind =]
theorem symmBandedToeplitz_apply (n m : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) (i j : Fin n) :
    symmBandedToeplitz n m ξ i j =
      if ((i : ℤ) - j).natAbs ≤ m then ξ ((i : ℤ) - j).natAbs else 0 := by
  by_cases h0 : i = j
  · subst h0
    rw [symmBandedToeplitz_def, Matrix.bandedToeplitz_apply_self]
    simp
  · by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ m
    · rw [symmBandedToeplitz_def, Matrix.bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
      have hle : ((i : ℤ) - j).natAbs ≤ m := by omega
      have hd : (⟨j.1 - i.1 - 1, by omega⟩ : Fin m).1 + 1 = ((i : ℤ) - j).natAbs := by
        dsimp; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hd]
    · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ m
      · rw [symmBandedToeplitz_def, Matrix.bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
        have hle : ((i : ℤ) - j).natAbs ≤ m := by omega
        have hd : (⟨i.1 - j.1 - 1, by omega⟩ : Fin m).1 + 1 = ((i : ℤ) - j).natAbs := by
          dsimp; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hd]
      · have hgt : i.1 + m < j.1 ∨ j.1 + m < i.1 := by
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
          omega
        rw [symmBandedToeplitz_def, Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ hgt]
        have hnotle : ¬((i : ℤ) - j).natAbs ≤ m := by omega
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnotle).symm

/-- Non-persymmetric Hankel matrix `H^{(\xi, m)}` for Set 1 (\eqref{eq:h1} in `arXiv:2411.08239`),
satisfying `H_{j,k} = \xi_{j+k-1}` in the upper-left triangle (`j + k ≤ m + 1`, 1-based) and
`H_{n-j+1,n-k+1} = \xi_{j+k}` in the bottom-right triangle (`j + k ≤ m`, 1-based). -/
def hankelSet1 (n m : ℕ) {R : Type*} [AddZeroClass R] (ξ : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    (if i.1 + j.1 + 1 ≤ m then ξ (i.1 + j.1 + 1) else 0) +
    (if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
      ξ ((n - 1 - i.1) + (n - 1 - j.1) + 2) else 0)

/-- Definitional expansion of `hankelSet1`. -/
theorem hankelSet1_def (n m : ℕ) {R : Type*} [AddZeroClass R] (ξ : ℕ → R) :
    hankelSet1 n m ξ = Matrix.of fun i j : Fin n ↦
      (if i.1 + j.1 + 1 ≤ m then ξ (i.1 + j.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 2) else 0) :=
  rfl

/-- Entry formula for `hankelSet1`. -/
@[simp, grind =]
theorem hankelSet1_apply (n m : ℕ) {R : Type*} [AddZeroClass R] (ξ : ℕ → R) (i j : Fin n) :
    hankelSet1 n m ξ i j =
      (if i.1 + j.1 + 1 ≤ m then ξ (i.1 + j.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 2) else 0) :=
  rfl

/-- `hankelSet1` simplifies to a single non-overlapping sum whenever `m ≤ n - 1` (and when
`m = n` the two corners touch only along `i + j = n - 1` where `i + j + 1 = n` vs
`2n - i - j = n + 1`, actually remaining disjoint for all `m ≤ n`). -/
theorem hankelSet1_apply_of_le (n m : ℕ) {R : Type*} [AddZeroClass R] (hm : m ≤ n)
    (ξ : ℕ → R) (i j : Fin n) :
    hankelSet1 n m ξ i j =
      if i.1 + j.1 + 1 ≤ m then ξ (i.1 + j.1 + 1)
      else if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 2)
      else 0 := by
  have hi : i.1 < n := i.isLt
  have hj : j.1 < n := j.isLt
  rw [hankelSet1_apply]
  split_ifs with h1 h2
  · exfalso; omega
  · rw [add_zero]
  · rw [zero_add]
  · rw [zero_add]

/-- Symmetry of `hankelSet1 n m ξ`. -/
theorem isSymm_hankelSet1 (n m : ℕ) {R : Type*} [AddCommMonoid R] (ξ : ℕ → R) :
    (hankelSet1 n m ξ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [hankelSet1_apply, add_comm i.1 j.1, add_comm (n - 1 - i.1) (n - 1 - j.1)]

/-- Anti-diagonal transpose `G^{(\xi, m)} = (H^{(\xi, m)})^{\mathrm{antitranspose}}` for Set 2,
defined via `Matrix.antitranspose` from `TauCeti.LinearAlgebra.Matrix.Antitranspose`. -/
def antiHankelSet2 (n m : ℕ) {R : Type*} [AddZeroClass R] (ξ : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  (hankelSet1 n m ξ).antitranspose

/-- Definitional expansion of `antiHankelSet2`. -/
theorem antiHankelSet2_def (n m : ℕ) {R : Type*} [AddZeroClass R] (ξ : ℕ → R) :
    antiHankelSet2 n m ξ = (hankelSet1 n m ξ).antitranspose :=
  rfl

/-- Entry formula for `antiHankelSet2`. -/
@[simp, grind =]
theorem antiHankelSet2_apply (n m : ℕ) {R : Type*} [AddZeroClass R] (ξ : ℕ → R) (i j : Fin n) :
    antiHankelSet2 n m ξ i j = hankelSet1 n m ξ j.rev i.rev :=
  Matrix.antitranspose_apply _ i j

/-- Repaired mixed Dirichlet-Neumann Hankel perturbation `H^{(\alpha, m)}` from the Remark in
Section 2.1: upper-left entries equal `-\alpha_{i+j+1}` (`i+j+1 ≤ m`) and bottom-right entries
equal `+\alpha_{(n-1-i)+(n-1-j)+1}` (`(n-1-i)+(n-1-j)+1 ≤ m`), matching the ghost reflection
and the explicit matrix display in \eqref{eq:h2}. -/
def hankelSetMixed (n m : ℕ) {R : Type*} [AddGroup R] (ξ : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    (if i.1 + j.1 + 1 ≤ m then -ξ (i.1 + j.1 + 1) else 0) +
    (if (n - 1 - i.1) + (n - 1 - j.1) + 1 ≤ m then
      ξ ((n - 1 - i.1) + (n - 1 - j.1) + 1) else 0)

/-- Definitional expansion of `hankelSetMixed`. -/
theorem hankelSetMixed_def (n m : ℕ) {R : Type*} [AddGroup R] (ξ : ℕ → R) :
    hankelSetMixed n m ξ = Matrix.of fun i j : Fin n ↦
      (if i.1 + j.1 + 1 ≤ m then -ξ (i.1 + j.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - j.1) + 1 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 1) else 0) :=
  rfl

/-- Entry formula for `hankelSetMixed`. -/
@[simp, grind =]
theorem hankelSetMixed_apply (n m : ℕ) {R : Type*} [AddGroup R] (ξ : ℕ → R) (i j : Fin n) :
    hankelSetMixed n m ξ i j =
      (if i.1 + j.1 + 1 ≤ m then -ξ (i.1 + j.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - j.1) + 1 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 1) else 0) :=
  rfl

/-- Symmetry of `hankelSetMixed n m ξ`. -/
theorem isSymm_hankelSetMixed (n m : ℕ) {R : Type*} [AddCommGroup R] (ξ : ℕ → R) :
    (hankelSetMixed n m ξ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [hankelSetMixed_apply, add_comm i.1 j.1, add_comm (n - 1 - i.1) (n - 1 - j.1)]

/-- Literal formula \eqref{eq:h2} as printed in the source (used only to document and disprove
the literal Remark statement in `README.md#formalization-notes`). -/
def hankelSetMixedLiteral (n m : ℕ) {R : Type*} [AddGroup R] (ξ : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    (if i.1 + j.1 + 1 ≤ m then -ξ (i.1 + j.1 + 1) else 0) +
    (if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
      ξ ((n - 1 - i.1) + (n - 1 - j.1) + 3) else 0)

/-- Definitional expansion of `hankelSetMixedLiteral`. -/
theorem hankelSetMixedLiteral_def (n m : ℕ) {R : Type*} [AddGroup R] (ξ : ℕ → R) :
    hankelSetMixedLiteral n m ξ = Matrix.of fun i j : Fin n ↦
      (if i.1 + j.1 + 1 ≤ m then -ξ (i.1 + j.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 3) else 0) :=
  rfl

/-- Entry formula for `hankelSetMixedLiteral`. -/
@[simp, grind =]
theorem hankelSetMixedLiteral_apply (n m : ℕ) {R : Type*} [AddGroup R] (ξ : ℕ → R)
    (i j : Fin n) :
    hankelSetMixedLiteral n m ξ i j =
      (if i.1 + j.1 + 1 ≤ m then -ξ (i.1 + j.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - j.1) + 2 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - j.1) + 3) else 0) :=
  rfl

/-- Non-symmetric row-alternating tridiagonal matrix `G^{(\xi)}` (\eqref{eq:g2}):
zero-based even rows have diagonal `ξ 0` and super- and sub-diagonals `ξ 1`, while odd rows have
diagonal `ξ 2` and super- and sub-diagonals `ξ 3`. -/
def altTridiag (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 % 2 = 0 then ξ 0 else ξ 2)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (if i.1 % 2 = 0 then ξ 1 else ξ 3)
    else 0

/-- Definitional expansion of `altTridiag`. -/
theorem altTridiag_def (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) :
    altTridiag n ξ = Matrix.of fun i j : Fin n ↦
      if i = j then (if i.1 % 2 = 0 then ξ 0 else ξ 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (if i.1 % 2 = 0 then ξ 1 else ξ 3)
      else 0 :=
  rfl

/-- Entry formula for `altTridiag`. -/
@[simp, grind =]
theorem altTridiag_apply (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) (i j : Fin n) :
    altTridiag n ξ i j =
      if i = j then (if i.1 % 2 = 0 then ξ 0 else ξ 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (if i.1 % 2 = 0 then ξ 1 else ξ 3)
      else 0 :=
  rfl

/-- Symmetric row-alternating tridiagonal matrix `G^{(\xi)}` (\eqref{eq:g1}), obtained from
`altTridiag` by setting `ξ 3 = ξ 1`. -/
def altSymmTridiag (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  altTridiag n (fun k ↦ if k = 3 then ξ 1 else ξ k)

/-- Definitional expansion of `altSymmTridiag`. -/
theorem altSymmTridiag_def (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) :
    altSymmTridiag n ξ = altTridiag n (fun k ↦ if k = 3 then ξ 1 else ξ k) :=
  rfl

/-- Entry formula for `altSymmTridiag`. -/
@[simp, grind =]
theorem altSymmTridiag_apply (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) (i j : Fin n) :
    altSymmTridiag n ξ i j =
      if i = j then (if i.1 % 2 = 0 then ξ 0 else ξ 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then ξ 1
      else 0 := by
  rw [altSymmTridiag_def, altTridiag_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · simp [h0, h1]
    · simp [h0, h1]

/-- Symmetry of `altSymmTridiag n ξ`. -/
theorem isSymm_altSymmTridiag (n : ℕ) {R : Type*} [Zero R] (ξ : ℕ → R) :
    (altSymmTridiag n ξ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [altSymmTridiag_apply]
  by_cases h1 : i = j
  · subst h1; rfl
  · have h1' : j ≠ i := Ne.symm h1
    by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · simp [h1, h1', h2, h2.symm]
    · have h2' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h ↦ h2 h.symm
      simp [h1, h1', h2, h2']

/-- Row-alternating `(2m + 1)`-banded matrix `G^{(\alpha, m)}` (\eqref{eq:g4}) constructed by
folding ghost Dirichlet zeros `x_{-1} = 0`, `x_{-2-r} = -x_r` and `x_n = 0`, `x_{2n-r} = -x_r`
for `l = 0, …, m`, using `α l` on even offsets `l` or 0-based even rows and `αhat l` on odd
offsets `l` in 0-based odd rows. -/
def altBanded (n m : ℕ) {R : Type*} [AddCommMonoid R] [Sub R] (α αhat : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    ∑ l ∈ Finset.range (m + 1),
      let c := if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l
      if l = 0 then (if i = j then c else 0)
      else
        (if i.1 + l = j.1 then c else 0) +
        (if j.1 + l = i.1 then c else 0) -
        (if i.1 + j.1 + 2 = l then c else 0) -
        (if 2 * n = i.1 + j.1 + l then c else 0)

/-- Definitional expansion of `altBanded`. -/
theorem altBanded_def (n m : ℕ) {R : Type*} [AddCommMonoid R] [Sub R] (α αhat : ℕ → R) :
    altBanded n m α αhat = Matrix.of fun i j : Fin n ↦
      ∑ l ∈ Finset.range (m + 1),
        let c := if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l
        if l = 0 then (if i = j then c else 0)
        else
          (if i.1 + l = j.1 then c else 0) +
          (if j.1 + l = i.1 then c else 0) -
          (if i.1 + j.1 + 2 = l then c else 0) -
          (if 2 * n = i.1 + j.1 + l then c else 0) :=
  rfl

/-- Entry formula for `altBanded`. -/
@[simp, grind =]
theorem altBanded_apply (n m : ℕ) {R : Type*} [AddCommMonoid R] [Sub R] (α αhat : ℕ → R)
    (i j : Fin n) :
    altBanded n m α αhat i j =
      ∑ l ∈ Finset.range (m + 1),
        let c := if i.1 % 2 = 0 ∨ l % 2 = 0 then α l else αhat l
        if l = 0 then (if i = j then c else 0)
        else
          (if i.1 + l = j.1 then c else 0) +
          (if j.1 + l = i.1 then c else 0) -
          (if i.1 + j.1 + 2 = l then c else 0) -
          (if 2 * n = i.1 + j.1 + l then c else 0) :=
  rfl

/-- Row-alternating pentadiagonal matrix `G^{(\alpha)}` (\eqref{eq:g3}) for Set 5, with main
diagonal `α 0` (except `α 0 - α 2` at `(0, 0)` and `(n-1, n-1)` when `n ≥ 4`), alternating
sub- and super-diagonal `α 1` (0-based even rows) / `α 3` (0-based odd rows), and second diagonal
`α 2`. -/
def altPentadiag (n : ℕ) {R : Type*} [AddCommGroup R] (α : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  altBanded n 2 α (fun _ ↦ α 3)

/-- Definitional expansion of `altPentadiag`. -/
theorem altPentadiag_def (n : ℕ) {R : Type*} [AddCommGroup R] (α : ℕ → R) :
    altPentadiag n α = altBanded n 2 α (fun _ ↦ α 3) :=
  rfl

/-- Explicit entry formula for `altPentadiag` matching \eqref{eq:g3} for `n ≥ 2`. -/
@[simp, grind =]
theorem altPentadiag_apply (n : ℕ) {R : Type*} [AddCommGroup R] (α : ℕ → R) (hn : 2 ≤ n)
    (i j : Fin n) :
    altPentadiag n α i j =
      if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then α 0 - α 2 else α 0)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (if i.1 % 2 = 0 then α 1 else α 3)
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then α 2
      else 0 := by
  rw [altPentadiag_def, altBanded_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  dsimp only
  have hi : i.1 < n := i.isLt
  have hj : j.1 < n := j.isLt
  have h1a : i.1 + j.1 + 2 ≠ 1 := by omega
  have h1b : 2 * n ≠ i.1 + j.1 + 1 := by omega
  have hn1 : ¬(1 % 2 = 0) := by omega
  simp only [Nat.zero_mod, Nat.mod_self, or_true, ↓reduceIte, OfNat.ofNat_ne_zero, hn1,
    or_false, h1a, h1b, sub_zero]
  by_cases hij : i = j
  · subst hij
    have h01 : i.1 + 1 ≠ i.1 := by omega
    have h02 : i.1 + 2 ≠ i.1 := by omega
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02, add_zero]
    by_cases hi0 : i.1 = 0
    · have h2a : i.1 + i.1 + 2 = 2 := by omega
      have h2b : 2 * n ≠ i.1 + i.1 + 2 := by omega
      rw [ite_eq_left h2a, ite_eq_right h2b, ite_eq_left (Or.inl hi0), sub_zero]
      abel
    · by_cases hin : i.1 + 1 = n
      · have h2a : i.1 + i.1 + 2 ≠ 2 := by omega
        have h2b : 2 * n = i.1 + i.1 + 2 := by omega
        rw [ite_eq_right h2a, ite_eq_left h2b, ite_eq_left (Or.inr hin), sub_zero]
        abel
      · have h2a : i.1 + i.1 + 2 ≠ 2 := by omega
        have h2b : 2 * n ≠ i.1 + i.1 + 2 := by omega
        have hnor : ¬(i.1 = 0 ∨ i.1 + 1 = n) := fun h ↦ h.elim hi0 hin
        rw [ite_eq_right h2a, ite_eq_right h2b, ite_eq_right hnor]
        abel
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have h2a : i.1 + j.1 + 2 ≠ 2 := by omega
    have h2b : 2 * n ≠ i.1 + j.1 + 2 := by omega
    rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right h2a, ite_eq_right h2b,
      zero_add, sub_zero, sub_zero]
    by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · have h' : ¬(i.1 + 2 = j.1) ∧ ¬(j.1 + 2 = i.1) := by omega
      rw [ite_eq_left h1, ite_eq_right h'.1, ite_eq_right h'.2, add_zero, add_zero]
      rcases h1 with h1a | h1b
      · rw [ite_eq_left h1a, ite_eq_right (by omega : j.1 + 1 ≠ i.1), add_zero]
      · rw [ite_eq_right (by omega : i.1 + 1 ≠ j.1), ite_eq_left h1b, zero_add]
    · have h1a' : i.1 + 1 ≠ j.1 := fun h ↦ h1 (Or.inl h)
      have h1b' : j.1 + 1 ≠ i.1 := fun h ↦ h1 (Or.inr h)
      rw [ite_eq_right h1, ite_eq_right h1a', ite_eq_right h1b', add_zero, zero_add]
      by_cases h2 : i.1 + 2 = j.1 ∨ j.1 + 2 = i.1
      · rw [ite_eq_left h2]
        rcases h2 with h2a' | h2b'
        · rw [ite_eq_left h2a', ite_eq_right (by omega : j.1 + 2 ≠ i.1), add_zero]
        · rw [ite_eq_right (by omega : i.1 + 2 ≠ j.1), ite_eq_left h2b', zero_add]
      · have h2a' : i.1 + 2 ≠ j.1 := fun h ↦ h2 (Or.inl h)
        have h2b' : j.1 + 2 ≠ i.1 := fun h ↦ h2 (Or.inr h)
        rw [ite_eq_right h2, ite_eq_right h2a', ite_eq_right h2b', add_zero]

end MatrixDefs

/-! ### 2. Mode Vectors, Orthogonality, and Ghost-Folding Identities -/

section ModesAndTrig

/-- Set 1 eigenvector mode: `v_{j, k} = \sin((j + 1) \pi (k + 1/2) / (n + 1/2))`
(using 0-based `j, k : Fin n`, matching `(j+1) \pi ((k+1)-1/2) / (n+1/2)`). -/
noncomputable def modeSet1 (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  fun k ↦ Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2))

/-- Definitional expansion of `modeSet1`. -/
theorem modeSet1_def (n : ℕ) (j : Fin n) :
    modeSet1 n j =
      fun k ↦ Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) :=
  rfl

/-- Component formula for `modeSet1`. -/
@[simp, grind =]
theorem modeSet1_apply (n : ℕ) (j k : Fin n) :
    modeSet1 n j k =
      Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) :=
  rfl

/-- Set 2 eigenvector mode obtained by reversing indices: `modeSet2 n j = modeSet1 n j ∘ Fin.rev`.
-/
noncomputable def modeSet2 (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  fun k ↦ Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((n : ℝ) - (k.1 : ℝ) - 1 / 2) /
    ((n : ℝ) + 1 / 2))

/-- Definitional expansion of `modeSet2`. -/
theorem modeSet2_def (n : ℕ) (j : Fin n) :
    modeSet2 n j = fun k ↦
      Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((n : ℝ) - (k.1 : ℝ) - 1 / 2) /
        ((n : ℝ) + 1 / 2)) :=
  rfl

/-- Component formula for `modeSet2`. -/
@[simp, grind =]
theorem modeSet2_apply (n : ℕ) (j k : Fin n) :
    modeSet2 n j k =
      Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((n : ℝ) - (k.1 : ℝ) - 1 / 2) /
        ((n : ℝ) + 1 / 2)) :=
  rfl

/-- `modeSet2 n j` equals `modeSet1 n j ∘ Fin.rev`. -/
theorem modeSet2_eq_comp_rev (n : ℕ) (j : Fin n) : modeSet2 n j = modeSet1 n j ∘ Fin.rev := by
  ext k
  have hk : k.1 < n := k.isLt
  have hrev : ((Fin.rev k).1 : ℝ) = (n : ℝ) - 1 - (k.1 : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  simp only [Function.comp_apply, modeSet1_apply, modeSet2_apply, hrev]
  congr 1
  ring

/-- Mixed Dirichlet-Neumann eigenvector mode from the Remark in Section 2.1:
`w_{j, k} = \sin((j + 1/2) \pi (k + 1/2) / n)` for 0-based `j, k : Fin n`. -/
noncomputable def modeMixed (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  fun k ↦ Real.sin (((j.1 : ℝ) + 1 / 2) * Real.pi * ((k.1 : ℝ) + 1 / 2) / (n : ℝ))

/-- Definitional expansion of `modeMixed`. -/
theorem modeMixed_def (n : ℕ) (j : Fin n) :
    modeMixed n j =
      fun k ↦ Real.sin (((j.1 : ℝ) + 1 / 2) * Real.pi * ((k.1 : ℝ) + 1 / 2) / (n : ℝ)) :=
  rfl

/-- Component formula for `modeMixed`. -/
@[simp, grind =]
theorem modeMixed_apply (n : ℕ) (j k : Fin n) :
    modeMixed n j k =
      Real.sin (((j.1 : ℝ) + 1 / 2) * Real.pi * ((k.1 : ℝ) + 1 / 2) / (n : ℝ)) :=
  rfl

/-- Alternating-amplitude vector on `Fin (2 * m)` associated to a core vector `y : Fin m → ℂ`
and scalar `(u, v) : ℂ × ℂ`: `x_{2k} = u * y_k` and `x_{2k+1} = v * (y_k + y_{k+1})`
(with `y_m = 0`). -/
def modeAltEven (m : ℕ) (u v : ℂ) (y : Fin m → ℂ) : Fin (2 * m) → ℂ :=
  fun i ↦
    if i.1 % 2 = 0 then u * y ⟨i.1 / 2, by omega⟩
    else v * (y ⟨i.1 / 2, by omega⟩ +
      if h : i.1 / 2 + 1 < m then y ⟨i.1 / 2 + 1, h⟩ else 0)

/-- Definitional expansion of `modeAltEven`. -/
theorem modeAltEven_def (m : ℕ) (u v : ℂ) (y : Fin m → ℂ) :
    modeAltEven m u v y = fun i : Fin (2 * m) ↦
      if i.1 % 2 = 0 then u * y ⟨i.1 / 2, by omega⟩
      else v * (y ⟨i.1 / 2, by omega⟩ +
        if h : i.1 / 2 + 1 < m then y ⟨i.1 / 2 + 1, h⟩ else 0) :=
  rfl

/-- Even-index component of `modeAltEven`. -/
@[simp, grind =]
theorem modeAltEven_apply_even (m : ℕ) (u v : ℂ) (y : Fin m → ℂ) (k : Fin m) :
    modeAltEven m u v y ⟨2 * k.1, by omega⟩ = u * y k := by
  have hk : (2 * k.1) % 2 = 0 := by omega
  have hd : (2 * k.1) / 2 = k.1 := by omega
  simp [modeAltEven_def, hk, hd]

/-- Odd-index component of `modeAltEven`. -/
@[simp, grind =]
theorem modeAltEven_apply_odd (m : ℕ) (u v : ℂ) (y : Fin m → ℂ) (k : Fin m) :
    modeAltEven m u v y ⟨2 * k.1 + 1, by omega⟩ =
      v * (y k + if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ else 0) := by
  have hk : (2 * k.1 + 1) % 2 ≠ 0 := by omega
  have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp only [modeAltEven_def, hk, ↓reduceIte]
  congr 1
  simp_rw [hd]

/-- Dual alternating-amplitude vector on `Fin (2 * m)` for odd-row elimination:
`x_{2k} = p * (z_{k-1} + z_k)` (with `z_{-1} = 0`) and `x_{2k+1} = r * z_k`. -/
def modeAltOdd (m : ℕ) (p r : ℂ) (z : Fin m → ℂ) : Fin (2 * m) → ℂ :=
  fun i ↦
    if i.1 % 2 = 0 then
      p * ((if h : 0 < i.1 / 2 then z ⟨i.1 / 2 - 1, by omega⟩ else 0) +
        z ⟨i.1 / 2, by omega⟩)
    else r * z ⟨i.1 / 2, by omega⟩

/-- Definitional expansion of `modeAltOdd`. -/
theorem modeAltOdd_def (m : ℕ) (p r : ℂ) (z : Fin m → ℂ) :
    modeAltOdd m p r z = fun i : Fin (2 * m) ↦
      if i.1 % 2 = 0 then
        p * ((if h : 0 < i.1 / 2 then z ⟨i.1 / 2 - 1, by omega⟩ else 0) +
          z ⟨i.1 / 2, by omega⟩)
      else r * z ⟨i.1 / 2, by omega⟩ :=
  rfl

/-- Even-index component of `modeAltOdd`. -/
@[simp, grind =]
theorem modeAltOdd_apply_even (m : ℕ) (p r : ℂ) (z : Fin m → ℂ) (k : Fin m) :
    modeAltOdd m p r z ⟨2 * k.1, by omega⟩ =
      p * ((if h : 0 < k.1 then z ⟨k.1 - 1, by omega⟩ else 0) + z k) := by
  have hk : (2 * k.1) % 2 = 0 := by omega
  have hd : (2 * k.1) / 2 = k.1 := by omega
  simp only [modeAltOdd_def, hk, ↓reduceIte]
  congr 1
  simp_rw [hd]

/-- Odd-index component of `modeAltOdd`. -/
@[simp, grind =]
theorem modeAltOdd_apply_odd (m : ℕ) (p r : ℂ) (z : Fin m → ℂ) (k : Fin m) :
    modeAltOdd m p r z ⟨2 * k.1 + 1, by omega⟩ = r * z k := by
  have hk : (2 * k.1 + 1) % 2 ≠ 0 := by omega
  have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp [modeAltOdd_def, hd]

/-- Alternating-amplitude Dirichlet sine vector for Sets 5 and 6 (using `Matrix.discreteSineMode`
from `PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson`):
`x_k = a * \sin((j+1)(k+1)\pi/(n+1))` for 0-based even `k`, and `b * \sin((j+1)(k+1)\pi/(n+1))`
for 0-based odd `k`. -/
noncomputable def modeSet5 (n : ℕ) (a b : ℂ) (j : Fin n) : Fin n → ℂ :=
  fun k ↦ (if k.1 % 2 = 0 then a else b) * (Matrix.discreteSineMode n j k : ℂ)

/-- Definitional expansion of `modeSet5`. -/
theorem modeSet5_def (n : ℕ) (a b : ℂ) (j : Fin n) :
    modeSet5 n a b j =
      fun k ↦ (if k.1 % 2 = 0 then a else b) * (Matrix.discreteSineMode n j k : ℂ) :=
  rfl

/-- Component formula for `modeSet5`. -/
@[simp, grind =]
theorem modeSet5_apply (n : ℕ) (a b : ℂ) (j k : Fin n) :
    modeSet5 n a b j k =
      (if k.1 % 2 = 0 then a else b) * (Matrix.discreteSineMode n j k : ℂ) :=
  rfl

/-- Every `modeSet1 n j` vector is nonzero (`k = 0` entry is strictly positive). -/
theorem modeSet1_ne_zero (n : ℕ) (j : Fin n) : modeSet1 n j ≠ 0 := by
  intro h0
  have hk0 : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hval := congr_fun h0 ⟨0, hk0⟩
  simp only [modeSet1_apply, Nat.cast_zero, zero_add, Pi.zero_apply] at hval
  have hpos : 0 < (((j.1 : ℝ) + 1) * Real.pi * (1 / 2)) / ((n : ℝ) + 1 / 2) := by positivity
  have hlt : (((j.1 : ℝ) + 1) * Real.pi * (1 / 2)) / ((n : ℝ) + 1 / 2) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hval

/-- Every `modeSet2 n j` vector is nonzero. -/
theorem modeSet2_ne_zero (n : ℕ) (j : Fin n) : modeSet2 n j ≠ 0 := by
  rw [modeSet2_eq_comp_rev]
  intro h0
  apply modeSet1_ne_zero n j
  ext k
  have h := congr_fun h0 k.rev
  simpa only [Function.comp_apply, Fin.rev_rev, Pi.zero_apply] using h

/-- Every `modeMixed n j` vector is nonzero (`k = 0` entry is strictly positive). -/
theorem modeMixed_ne_zero (n : ℕ) (j : Fin n) : modeMixed n j ≠ 0 := by
  intro h0
  have hk0 : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hval := congr_fun h0 ⟨0, hk0⟩
  simp only [modeMixed_apply, Nat.cast_zero, zero_add, Pi.zero_apply] at hval
  have hpos : 0 < (((j.1 : ℝ) + 1 / 2) * Real.pi * (1 / 2)) / (n : ℝ) := by positivity
  have hlt : (((j.1 : ℝ) + 1 / 2) * Real.pi * (1 / 2)) / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hval

/-- Complex lifting `Complex.ofReal ∘ modeSet1 n j` is nonzero. -/
theorem ofReal_comp_modeSet1_ne_zero (n : ℕ) (j : Fin n) :
    (Complex.ofReal ∘ modeSet1 n j) ≠ 0 := by
  intro h0
  apply modeSet1_ne_zero n j
  ext k
  exact Complex.ofReal_eq_zero.mp (congr_fun h0 k)

/-- Complex lifting `Complex.ofReal ∘ modeSet2 n j` is nonzero. -/
theorem ofReal_comp_modeSet2_ne_zero (n : ℕ) (j : Fin n) :
    (Complex.ofReal ∘ modeSet2 n j) ≠ 0 := by
  intro h0
  apply modeSet2_ne_zero n j
  ext k
  exact Complex.ofReal_eq_zero.mp (congr_fun h0 k)

/-- Complex lifting `Complex.ofReal ∘ modeMixed n j` is nonzero. -/
theorem ofReal_comp_modeMixed_ne_zero (n : ℕ) (j : Fin n) :
    (Complex.ofReal ∘ modeMixed n j) ≠ 0 := by
  intro h0
  apply modeMixed_ne_zero n j
  ext k
  exact Complex.ofReal_eq_zero.mp (congr_fun h0 k)

/-- When `a ≠ 0` and `b ≠ 0`, every `modeSet5 n a b j` is nonzero. -/
theorem modeSet5_ne_zero {n : ℕ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (j : Fin n) :
    modeSet5 n a b j ≠ 0 := by
  intro h0
  apply Matrix.discreteSineMode_ne_zero n j
  ext k
  have hk := congr_fun h0 k
  simp only [modeSet5_apply, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hk
  rcases hk with hcoeff | hsin
  · split_ifs at hcoeff
    · exact absurd hcoeff ha
    · exact absurd hcoeff hb
  · exact hsin

/-- Even-row-elimination vector `modeAltEven m u v y` is nonzero whenever `y ≠ 0` and
`(u ≠ 0 ∨ v ≠ 0)`. -/
theorem modeAltEven_ne_zero {m : ℕ} {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) {y : Fin m → ℂ}
    (hy : y ≠ 0) : modeAltEven m u v y ≠ 0 := by
  intro h0
  rcases huv with hu | hv
  · apply hy
    ext k
    have hk := congr_fun h0 ⟨2 * k.1, by omega⟩
    rw [modeAltEven_apply_even, Pi.zero_apply, mul_eq_zero] at hk
    exact hk.resolve_left hu
  · have hstep : ∀ k : ℕ, (hk : k < m) →
        y ⟨k, hk⟩ + (if h : k + 1 < m then y ⟨k + 1, h⟩ else 0) = 0 := fun k hk ↦ by
      have hev := congr_fun h0 ⟨2 * k + 1, by omega⟩
      change modeAltEven m u v y ⟨2 * (⟨k, hk⟩ : Fin m).1 + 1, by omega⟩ = 0 at hev
      rw [modeAltEven_apply_odd, mul_eq_zero] at hev
      exact hev.resolve_left hv
    have hall : ∀ r : ℕ, (hr : r < m) → y ⟨m - 1 - r, by omega⟩ = 0 := by
      intro r
      induction r with
      | zero =>
        intro hr
        have hs := hstep (m - 1) (by omega)
        have hnot : ¬(m - 1 + 1 < m) := by omega
        rw [dite_eq_right hnot, add_zero] at hs
        exact hs
      | succ r ih =>
        intro hr
        have hs := hstep (m - 1 - (r + 1)) (by omega)
        have hlt : m - 1 - (r + 1) + 1 < m := by omega
        rw [dite_eq_left hlt] at hs
        have heq : (⟨m - 1 - (r + 1) + 1, hlt⟩ : Fin m) = ⟨m - 1 - r, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, ih (by omega), add_zero] at hs
        exact hs
    apply hy
    ext k
    have hk := hall (m - 1 - k.1) (by omega)
    have hidx : (⟨m - 1 - (m - 1 - k.1), by omega⟩ : Fin m) = k :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at hk

/-- Odd-row-elimination vector `modeAltOdd m p r z` is nonzero whenever `z ≠ 0` and
`(p ≠ 0 ∨ r ≠ 0)`. -/
theorem modeAltOdd_ne_zero {m : ℕ} {p r : ℂ} (hpr : p ≠ 0 ∨ r ≠ 0) {z : Fin m → ℂ}
    (hz : z ≠ 0) : modeAltOdd m p r z ≠ 0 := by
  intro h0
  rcases hpr with hp | hr
  · have hstep : ∀ k : ℕ, (hk : k < m) →
        (if h : 0 < k then z ⟨k - 1, by omega⟩ else 0) + z ⟨k, hk⟩ = 0 := fun k hk ↦ by
      have hev := congr_fun h0 ⟨2 * k, by omega⟩
      change modeAltOdd m p r z ⟨2 * (⟨k, hk⟩ : Fin m).1, by omega⟩ = 0 at hev
      rw [modeAltOdd_apply_even, mul_eq_zero] at hev
      exact hev.resolve_left hp
    have hall : ∀ k : ℕ, (hk : k < m) → z ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hs := hstep 0 hk
        simpa using hs
      | succ k ih =>
        intro hk
        have hs := hstep (k + 1) hk
        have hlt : 0 < k + 1 := Nat.succ_pos k
        rw [dite_eq_left hlt] at hs
        have hidx : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel k 1)
        rw [hidx, ih (by omega), zero_add] at hs
        exact hs
    apply hz
    ext k
    exact hall k.1 k.isLt
  · apply hz
    ext k
    have hk := congr_fun h0 ⟨2 * k.1 + 1, by omega⟩
    rw [modeAltOdd_apply_odd, Pi.zero_apply, mul_eq_zero] at hk
    exact hk.resolve_left hr

/-! ### 3. Orthogonality and Linear Independence of Mode Families -/

private lemma sum_cos_odd_step_eq {n : ℕ} {θ target : ℝ} (htheta0 : Real.sin (θ / 2) ≠ 0)
    (hsinN : Real.sin ((n : ℝ) * θ) = 2 * Real.sin (θ / 2) * target) :
    (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θ)) = target := by
  let f : ℕ → ℝ := fun r ↦ Real.sin ((r : ℝ) * θ)
  have hstep : ∀ r : ℕ, 2 * Real.sin (θ / 2) * Real.cos (((r : ℝ) + 1 / 2) * θ) =
      f (r + 1) - f r := fun r ↦ by
    dsimp [f]
    have h1 : ((r + 1 : ℕ) : ℝ) * θ = ((r : ℝ) + 1 / 2) * θ + θ / 2 := by push_cast; ring
    have h2 : (r : ℝ) * θ = ((r : ℝ) + 1 / 2) * θ - θ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have htel : (2 * Real.sin (θ / 2)) *
      (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θ)) = f n - f 0 := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range n, 2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1 / 2) * θ) =
          ∑ k ∈ Finset.range n, (f (k + 1) - f k) := Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = f n - f 0 := Finset.sum_range_sub f n
  have hf0 : f 0 = 0 := by simp [f]
  have hmul : (2 * Real.sin (θ / 2)) *
      (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θ)) =
      (2 * Real.sin (θ / 2)) * target := by
    rw [htel, show f n = 2 * Real.sin (θ / 2) * target from hsinN, hf0, sub_zero]
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero htheta0) hmul

private lemma sum_cos_odd_step_eq_zero {n : ℕ} {θ : ℝ} (htheta0 : Real.sin (θ / 2) ≠ 0)
    (hsinN : Real.sin ((n : ℝ) * θ) = 0) :
    (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θ)) = 0 :=
  sum_cos_odd_step_eq htheta0 (by rw [hsinN, mul_zero])

private lemma sin_pos_of_int_mul_pi_div {m d : ℕ} (hd_pos : 0 < d) (hd_lt : d < m) :
    Real.sin ((d : ℝ) * Real.pi / (m : ℝ)) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_trans hd_pos hd_lt)
  have hpos : 0 < (d : ℝ) * Real.pi / (m : ℝ) := by positivity
  have hlt : (d : ℝ) * Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hd_real : (d : ℝ) < (m : ℝ) := by exact_mod_cast hd_lt
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

/-- Exact self-dot product of `modeSet1 n j`: `v_j ⬝ᵥ v_j = (n + 1/2) / 2`. -/
theorem dotProduct_modeSet1_self (n : ℕ) (j : Fin n) :
    dotProduct (modeSet1 n j) (modeSet1 n j) = ((n : ℝ) + 1 / 2) / 2 := by
  let θ : ℝ := 2 * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hjlt : j.1 < n := j.isLt
  have hhalf_ne : Real.sin (θ / 2) ≠ 0 := by
    have hθ2 : θ / 2 = ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2) := by dsimp [θ]; ring
    rw [hθ2]
    have hpos : 0 < ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2) := by positivity
    have hlt : ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2) < Real.pi := by
      rw [div_lt_iff₀ hden_pos]
      have hjr : (j.1 : ℝ) + 1 < (n : ℝ) + 1 / 2 := by
        have : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
        linarith
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hsinN : Real.sin ((n : ℝ) * θ) = -Real.sin (θ / 2) := by
    have harg : (n : ℝ) * θ = ((2 * (j.1 + 1) : ℕ) : ℝ) * Real.pi - θ / 2 := by
      dsimp [θ]
      push_cast
      field_simp
      ring
    rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have heven : (-1 : ℝ) ^ (2 * (j.1 + 1)) = 1 := by rw [pow_mul]; norm_num
    rw [heven]
    ring
  have hcos : (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θ)) = -1 / 2 :=
    sum_cos_odd_step_eq hhalf_ne (by rw [hsinN]; ring)
  have hterm : ∀ k : Fin n,
      modeSet1 n j k * modeSet1 n j k =
        (1 - Real.cos (((k.1 : ℝ) + 1 / 2) * θ)) / 2 := fun k ↦ by
    have harg : ((j.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
        (((k.1 : ℝ) + 1 / 2) * θ) / 2 := by
      dsimp [θ]
      ring
    simp only [modeSet1_apply, harg, ← sq]
    have hcos2 := Real.cos_two_mul (((k.1 : ℝ) + 1 / 2) * θ / 2)
    rw [show 2 * (((k.1 : ℝ) + 1 / 2) * θ / 2) = ((k.1 : ℝ) + 1 / 2) * θ by ring] at hcos2
    rw [hcos2, Real.cos_sq']
    ring
  rw [dotProduct]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θ)), hcos]
  ring

private lemma sum_cos_odd_step_eq_alt {n d : ℕ} (hd_pos : 0 < d) (hd_lt : d < 2 * n + 1) :
    (∑ k ∈ Finset.range n,
      Real.cos (((k : ℝ) + 1 / 2) * ((d : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)))) =
      -((-1 : ℝ) ^ d) * (1 / 2) := by
  let θ : ℝ := (d : ℝ) * Real.pi / ((n : ℝ) + 1 / 2)
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hsin_half : Real.sin (θ / 2) ≠ 0 := by
    rw [show θ / 2 = (d : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ) by
      dsimp [θ]; push_cast; field_simp]
    exact sin_pos_of_int_mul_pi_div hd_pos hd_lt
  have hsinN : Real.sin ((n : ℝ) * θ) =
      2 * Real.sin (θ / 2) * (-((-1 : ℝ) ^ d) * (1 / 2)) := by
    have harg : (n : ℝ) * θ = (d : ℝ) * Real.pi - θ / 2 := by
      dsimp [θ]; field_simp; ring
    rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  exact sum_cos_odd_step_eq hsin_half hsinN

private lemma sin_mul_sin_eq_half_cos_diff_sub_cos_sum (θplus θminus k : ℝ) :
    Real.sin ((k + 1 / 2) * (θplus - θminus) / 2) *
        Real.sin ((k + 1 / 2) * (θplus + θminus) / 2) =
      (Real.cos ((k + 1 / 2) * θminus) - Real.cos ((k + 1 / 2) * θplus)) / 2 := by
  let A : ℝ := (k + 1 / 2) * θplus / 2
  let B : ℝ := (k + 1 / 2) * θminus / 2
  have hsm : (k + 1 / 2) * (θplus - θminus) / 2 = A - B := by dsimp [A, B]; ring
  have hsp : (k + 1 / 2) * (θplus + θminus) / 2 = A + B := by dsimp [A, B]; ring
  have hcos_p : Real.cos ((k + 1 / 2) * θplus) = 2 * Real.cos A ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; dsimp [A]; ring
  have hcos_m : Real.cos ((k + 1 / 2) * θminus) = 2 * Real.cos B ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; dsimp [B]; ring
  rw [hsm, hsp, Real.sin_sub, Real.sin_add, hcos_p, hcos_m]
  have hsc : Real.sin A ^ 2 + Real.cos A ^ 2 = 1 := Real.sin_sq_add_cos_sq A
  have hsc2 : Real.sin B ^ 2 + Real.cos B ^ 2 = 1 := Real.sin_sq_add_cos_sq B
  nlinarith

/-- Mutual orthogonality of distinct `modeSet1` vectors: `v_i ⬝ᵥ v_j = 0` for `i ≠ j`. -/
theorem dotProduct_modeSet1_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dotProduct (modeSet1 n i) (modeSet1 n j) = 0 := by
  let h : ℝ := 1 / ((n : ℝ) + 1 / 2)
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hsum_pair : ∀ {a b : Fin n}, a.1 < b.1 →
      dotProduct (modeSet1 n a) (modeSet1 n b) = 0 := fun {a b} hab ↦ by
    let θminus : ℝ := ((b.1 : ℝ) - a.1) * Real.pi * h
    let θplus : ℝ := ((a.1 : ℝ) + b.1 + 2) * Real.pi * h
    have hterm : ∀ k : Fin n,
        modeSet1 n a k * modeSet1 n b k =
          (Real.cos (((k.1 : ℝ) + 1 / 2) * θminus) -
            Real.cos (((k.1 : ℝ) + 1 / 2) * θplus)) / 2 := fun k ↦ by
      have ha1 : ((a.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
          (((k.1 : ℝ) + 1 / 2) * (θplus - θminus)) / 2 := by
        dsimp [θplus, θminus, h]; ring
      have hb1 : ((b.1 : ℝ) + 1) * Real.pi * ((k.1 : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
          (((k.1 : ℝ) + 1 / 2) * (θplus + θminus)) / 2 := by
        dsimp [θplus, θminus, h]; ring
      simp only [modeSet1_apply, ha1, hb1]
      exact sin_mul_sin_eq_half_cos_diff_sub_cos_sum θplus θminus (k.1 : ℝ)
    have hm_sum : (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θminus)) =
        -((-1 : ℝ) ^ (b.1 - a.1)) * (1 / 2) := by
      have ha_le : a.1 ≤ b.1 := hab.le
      have hblt : b.1 < n := b.isLt
      have hlt : b.1 - a.1 < 2 * n + 1 := by omega
      have heq := sum_cos_odd_step_eq_alt (n := n) (Nat.sub_pos_of_lt hab) hlt
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) heq
      congr 2
      dsimp [θminus, h]
      rw [Nat.cast_sub ha_le]
      ring
    have hp_sum : (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θplus)) =
        -((-1 : ℝ) ^ (a.1 + b.1 + 2)) * (1 / 2) := by
      have ha : a.1 < n := a.isLt
      have hb : b.1 < n := b.isLt
      have hpos : 0 < a.1 + b.1 + 2 := by omega
      have hlt : a.1 + b.1 + 2 < 2 * n + 1 := by omega
      have heq := sum_cos_odd_step_eq_alt (n := n) hpos hlt
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) heq
      congr 2
      dsimp [θplus, h]
      push_cast
      ring
    have hpar : (-1 : ℝ) ^ (b.1 - a.1) = (-1 : ℝ) ^ (a.1 + b.1 + 2) := by
      have hev : (b.1 - a.1) % 2 = (a.1 + b.1 + 2) % 2 := by omega
      have h1 : (-1 : ℝ) ^ (b.1 - a.1) = (-1 : ℝ) ^ ((b.1 - a.1) % 2) := by
        rw [← Nat.div_add_mod (b.1 - a.1) 2, pow_add, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (a.1 + b.1 + 2) = (-1 : ℝ) ^ ((a.1 + b.1 + 2) % 2) := by
        rw [← Nat.div_add_mod (a.1 + b.1 + 2) 2, pow_add, pow_mul]; norm_num
      rw [h1, h2, hev]
    rw [dotProduct]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θminus)),
      Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θplus))]
    rw [hm_sum, hp_sum, hpar]
    ring
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hsum_pair hlt
  · exact absurd (Fin.ext heq) hij
  · rw [dotProduct_comm]
    exact hsum_pair hgt

/-- Mutual orthogonality of distinct `modeSet2` vectors. -/
theorem dotProduct_modeSet2_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dotProduct (modeSet2 n i) (modeSet2 n j) = 0 := by
  simp_rw [modeSet2_eq_comp_rev, dotProduct, Function.comp_apply]
  have hrev : (∑ k : Fin n, modeSet1 n i k.rev * modeSet1 n j k.rev) =
      ∑ k : Fin n, modeSet1 n i k * modeSet1 n j k :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  rw [hrev]
  exact dotProduct_modeSet1_eq_zero hij

/-- Exact self-dot product of `modeMixed n j`: `w_j ⬝ᵥ w_j = n / 2`. -/
theorem dotProduct_modeMixed_self (n : ℕ) (j : Fin n) :
    dotProduct (modeMixed n j) (modeMixed n j) = (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  let θ : ℝ := 2 * (((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ))
  have hhalf_ne : Real.sin (θ / 2) ≠ 0 := by
    have hθ2 : θ / 2 = ((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ) := by dsimp [θ]; ring
    rw [hθ2]
    have hpos : 0 < ((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ) := by positivity
    have hlt : ((j.1 : ℝ) + 1 / 2) * Real.pi / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hsinN : Real.sin ((n : ℝ) * θ) = 0 := by
    have harg : (n : ℝ) * θ = ((2 * j.1 + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [θ]; push_cast; field_simp
    rw [harg, Real.sin_nat_mul_pi]
  have hcos : (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θ)) = 0 :=
    sum_cos_odd_step_eq_zero hhalf_ne hsinN
  have hterm : ∀ k : Fin n,
      modeMixed n j k * modeMixed n j k =
        (1 - Real.cos (((k.1 : ℝ) + 1 / 2) * θ)) / 2 := fun k ↦ by
    have harg : ((j.1 : ℝ) + 1 / 2) * Real.pi * ((k.1 : ℝ) + 1 / 2) / (n : ℝ) =
        (((k.1 : ℝ) + 1 / 2) * θ) / 2 := by
      dsimp [θ]; ring
    simp only [modeMixed_apply, harg, ← sq]
    have hcos2 := Real.cos_two_mul (((k.1 : ℝ) + 1 / 2) * θ / 2)
    rw [show 2 * (((k.1 : ℝ) + 1 / 2) * θ / 2) = ((k.1 : ℝ) + 1 / 2) * θ by ring] at hcos2
    rw [hcos2, Real.cos_sq']
    ring
  rw [dotProduct]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θ)), hcos, sub_zero]

/-- Mutual orthogonality of distinct `modeMixed` vectors: `w_i ⬝ᵥ w_j = 0` for `i ≠ j`. -/
theorem dotProduct_modeMixed_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dotProduct (modeMixed n i) (modeMixed n j) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hsum_pair : ∀ {a b : Fin n}, a.1 < b.1 →
      dotProduct (modeMixed n a) (modeMixed n b) = 0 := fun {a b} hab ↦ by
    let θminus : ℝ := ((b.1 : ℝ) - a.1) * Real.pi / (n : ℝ)
    let θplus : ℝ := ((a.1 : ℝ) + b.1 + 1) * Real.pi / (n : ℝ)
    have hterm : ∀ k : Fin n,
        modeMixed n a k * modeMixed n b k =
          (Real.cos (((k.1 : ℝ) + 1 / 2) * θminus) -
            Real.cos (((k.1 : ℝ) + 1 / 2) * θplus)) / 2 := fun k ↦ by
      have ha1 : ((a.1 : ℝ) + 1 / 2) * Real.pi * ((k.1 : ℝ) + 1 / 2) / (n : ℝ) =
          (((k.1 : ℝ) + 1 / 2) * (θplus - θminus)) / 2 := by
        dsimp [θplus, θminus]; ring
      have hb1 : ((b.1 : ℝ) + 1 / 2) * Real.pi * ((k.1 : ℝ) + 1 / 2) / (n : ℝ) =
          (((k.1 : ℝ) + 1 / 2) * (θplus + θminus)) / 2 := by
        dsimp [θplus, θminus]; ring
      simp only [modeMixed_apply, ha1, hb1]
      exact sin_mul_sin_eq_half_cos_diff_sub_cos_sum θplus θminus (k.1 : ℝ)
    have hm_sum : (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θminus)) = 0 := by
      let d : ℕ := b.1 - a.1
      have hd_pos : 0 < d := by omega
      have hb : b.1 < n := b.isLt
      have hd_lt : d < 2 * n := by omega
      have hhalf : Real.sin (θminus / 2) ≠ 0 := by
        rw [show θminus / 2 = (d : ℝ) * Real.pi / ((2 * n : ℕ) : ℝ) by
          dsimp [θminus, d]; rw [Nat.cast_sub hab.le]; push_cast; field_simp]
        exact sin_pos_of_int_mul_pi_div hd_pos hd_lt
      have hsinN : Real.sin ((n : ℝ) * θminus) = 0 := by
        have harg : (n : ℝ) * θminus = (d : ℝ) * Real.pi := by
          dsimp [θminus, d]; rw [Nat.cast_sub hab.le]; field_simp
        rw [harg, Real.sin_nat_mul_pi]
      exact sum_cos_odd_step_eq_zero hhalf hsinN
    have hp_sum : (∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1 / 2) * θplus)) = 0 := by
      let d : ℕ := a.1 + b.1 + 1
      have hd_pos : 0 < d := by omega
      have hd_lt : d < 2 * n := by
        have ha : a.1 < n := a.isLt
        have hb : b.1 < n := b.isLt
        omega
      have hhalf : Real.sin (θplus / 2) ≠ 0 := by
        rw [show θplus / 2 = (d : ℝ) * Real.pi / ((2 * n : ℕ) : ℝ) by
          dsimp [θplus, d]; push_cast; field_simp]
        exact sin_pos_of_int_mul_pi_div hd_pos hd_lt
      have hsinN : Real.sin ((n : ℝ) * θplus) = 0 := by
        have harg : (n : ℝ) * θplus = (d : ℝ) * Real.pi := by
          dsimp [θplus, d]; push_cast; field_simp
        rw [harg, Real.sin_nat_mul_pi]
      exact sum_cos_odd_step_eq_zero hhalf hsinN
    rw [dotProduct]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θminus)),
      Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θplus))]
    rw [hm_sum, hp_sum, sub_zero, zero_div]
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hsum_pair hlt
  · exact absurd (Fin.ext heq) hij
  · rw [dotProduct_comm]
    exact hsum_pair hgt

private lemma linearIndependent_complex_ofReal_of_ortho {n : ℕ} (v : Fin n → Fin n → ℝ)
    (hne : ∀ j : Fin n, v j ≠ 0)
    (hortho : ∀ ⦃i j : Fin n⦄, i ≠ j → dotProduct (v i) (v j) = 0) :
    LinearIndependent ℂ (fun j : Fin n ↦ Complex.ofReal ∘ v j) := by
  have hreal : LinearIndependent ℝ (fun j : Fin n ↦ WithLp.toLp 2 (v j)) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun j hj ↦ hne j (congr_arg WithLp.ofLp hj))
      (fun i j hij ↦ by
        change inner ℝ (WithLp.toLp 2 (v i)) (WithLp.toLp 2 (v j)) = 0
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        exact hortho hij)
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hre : (∑ i : Fin n, (c i).re • v i) = 0 := by
    ext k
    have hkc := congrArg Complex.re (congr_fun hc k)
    simpa [Finset.sum_apply, Complex.re_sum, Function.comp_apply, Complex.mul_re] using hkc
  have him : (∑ i : Fin n, (c i).im • v i) = 0 := by
    ext k
    have hkc := congrArg Complex.im (congr_fun hc k)
    simpa [Finset.sum_apply, Complex.im_sum, Function.comp_apply, Complex.mul_im] using hkc
  have hcre : ∀ i : Fin n, (c i).re = 0 := by
    rw [Fintype.linearIndependent_iff] at hreal
    refine hreal (fun i ↦ (c i).re) ?_
    ext k
    have hk := congr_fun hre k
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply] using hk
  have hcim : ∀ i : Fin n, (c i).im = 0 := by
    rw [Fintype.linearIndependent_iff] at hreal
    refine hreal (fun i ↦ (c i).im) ?_
    ext k
    have hk := congr_fun him k
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply] using hk
  exact Complex.ext (hcre j) (hcim j)

/-- Linear independence of the complexified Set 1 mode family `{Complex.ofReal ∘ modeSet1 n j}`. -/
theorem linearIndependent_ofReal_modeSet1 (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n ↦ Complex.ofReal ∘ modeSet1 n j) :=
  linearIndependent_complex_ofReal_of_ortho (modeSet1 n) (modeSet1_ne_zero n)
    (fun _ _ hij ↦ dotProduct_modeSet1_eq_zero hij)

/-- Linear independence of the complexified Set 2 mode family `{Complex.ofReal ∘ modeSet2 n j}`. -/
theorem linearIndependent_ofReal_modeSet2 (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n ↦ Complex.ofReal ∘ modeSet2 n j) :=
  linearIndependent_complex_ofReal_of_ortho (modeSet2 n) (modeSet2_ne_zero n)
    (fun _ _ hij ↦ dotProduct_modeSet2_eq_zero hij)

/-- Linear independence of the complexified mixed Dirichlet-Neumann mode family
`{Complex.ofReal ∘ modeMixed n j}`. -/
theorem linearIndependent_ofReal_modeMixed (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n ↦ Complex.ofReal ∘ modeMixed n j) :=
  linearIndependent_complex_ofReal_of_ortho (modeMixed n) (modeMixed_ne_zero n)
    (fun _ _ hij ↦ dotProduct_modeMixed_eq_zero hij)

/-- Linear independence of the alternating Dirichlet sine modes `{modeSet5 n a b j}` whenever
`a ≠ 0` and `b ≠ 0`. -/
theorem linearIndependent_modeSet5 {n : ℕ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℂ (modeSet5 n a b) := by
  have hdst := linearIndependent_complex_ofReal_of_ortho (Matrix.discreteSineMode n)
    (Matrix.discreteSineMode_ne_zero n)
    (fun _ _ hij ↦ Matrix.dotProduct_discreteSineMode_eq_zero hij)
  rw [Fintype.linearIndependent_iff] at hdst ⊢
  intro c hc j
  refine hdst c ?_ j
  ext k
  have hk := congr_fun hc k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, modeSet5_apply,
    Pi.zero_apply] at hk ⊢
  have hfac : (∑ i : Fin n, c i * ((if k.1 % 2 = 0 then a else b) *
      (Matrix.discreteSineMode n i k : ℂ))) =
      (if k.1 % 2 = 0 then a else b) *
        ∑ i : Fin n, c i * (Matrix.discreteSineMode n i k : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfac, mul_eq_zero] at hk
  refine hk.resolve_left ?_
  split_ifs <;> assumption

end ModesAndTrig

/-! ### 4. Ghost-Folding `mulVec` Identities and Schur Reduction -/

section GhostFolding

private lemma sin_sub_add_sin_add (α β : ℝ) :
    Real.sin (α - β) + Real.sin (α + β) = 2 * Real.sin α * Real.cos β := by
  rw [Real.sin_sub, Real.sin_add]
  ring

private lemma cos_sub_add_cos_add (α β : ℝ) :
    Real.cos (α - β) + Real.cos (α + β) = 2 * Real.cos α * Real.cos β := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma sin_ghost_fold_left {θ φ : ℝ} (k : ℕ) :
    Real.sin (((k : ℝ) + 1 / 2) * θ - φ) = -Real.sin (-(k : ℝ) * θ - θ / 2 + φ) := by
  rw [← Real.sin_neg]
  congr 1
  ring

/-- Ghost-extended Set 1 trigonometric mode `g_1 : ℤ → ℝ` satisfying `g_1(-1 - k) = -g_1(k)`
and `g_1(2n - 1 - k) = g_1(k)`. -/
private noncomputable def ghostSet1 (n : ℕ) (j : Fin n) (r : ℤ) : ℝ :=
  Real.sin (((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2))

private lemma ghostSet1_nonneg (n : ℕ) (j : Fin n) {k : ℕ} (hk : k < n) :
    ghostSet1 n j (k : ℤ) = modeSet1 n j ⟨k, hk⟩ := rfl

private lemma ghostSet1_neg_reflect (n : ℕ) (j : Fin n) (r : ℤ) :
    ghostSet1 n j (-1 - r) = -ghostSet1 n j r := by
  simp only [ghostSet1]
  rw [← Real.sin_neg]
  congr 1
  push_cast
  ring

private lemma ghostSet1_right_reflect (n : ℕ) (j : Fin n) (r : ℤ) :
    ghostSet1 n j (2 * (n : ℤ) - r) = -ghostSet1 n j r := by
  simp only [ghostSet1]
  have hden : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have harg : ((j.1 : ℝ) + 1) * Real.pi * (((2 * (n : ℤ) - r : ℤ) : ℝ) + 1 / 2) /
      ((n : ℝ) + 1 / 2) =
      ((2 * (j.1 + 1) : ℕ) : ℝ) * Real.pi -
        ((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) := by
    push_cast
    field_simp
    ring
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have hev : (-1 : ℝ) ^ (2 * (j.1 + 1)) = 1 := by rw [pow_mul]; norm_num
  rw [hev]
  ring

private lemma ghostSet1_at_n (n : ℕ) (j : Fin n) : ghostSet1 n j (n : ℤ) = 0 := by
  simp only [ghostSet1, Int.cast_natCast]
  have hden : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have harg : ((j.1 : ℝ) + 1) * Real.pi * ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
      ((j.1 + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [harg, Real.sin_nat_mul_pi]

private lemma ghostSet1_shift_sum (n : ℕ) (j : Fin n) (r : ℤ) (l : ℕ) :
    ghostSet1 n j (r - l) + ghostSet1 n j (r + l) =
      2 * Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) *
        ghostSet1 n j r := by
  simp only [ghostSet1]
  have h1 : ((j.1 : ℝ) + 1) * Real.pi * (((r - l : ℤ) : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
      ((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) -
        (l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2)) := by
    push_cast; ring
  have h2 : ((j.1 : ℝ) + 1) * Real.pi * (((r + l : ℤ) : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
      ((j.1 : ℝ) + 1) * Real.pi * ((r : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) +
        (l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2)) := by
    push_cast; ring
  rw [h1, h2, sin_sub_add_sin_add]
  ring

/-- Core `(T^{(\xi, m)} - H^{(\xi, m)}) *ᵥ (Complex.ofReal ∘ modeSet1 n j)` identity for
Theorem 2.1 (Set 1), valid over `ℂ` for all `1 ≤ m ≤ n - 1` (`n ≥ 2`) and any `ξ : ℕ → ℂ`. -/
theorem symmBandedToeplitz_sub_hankelSet1_mulVec {n m : ℕ} (hm : m ≤ n) (ξ : ℕ → ℂ)
    (j : Fin n) :
    Matrix.mulVec (symmBandedToeplitz n m ξ - hankelSet1 n m ξ)
        (Complex.ofReal ∘ modeSet1 n j) =
      (ξ 0 + 2 * ∑ l ∈ Finset.Icc 1 m, ξ l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ)) •
        (Complex.ofReal ∘ modeSet1 n j) := by
  ext i
  dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hsum_split :
      (∑ k : Fin n, (symmBandedToeplitz n m ξ - hankelSet1 n m ξ) i k *
        (modeSet1 n j k : ℂ)) =
      ξ 0 * (modeSet1 n j i : ℂ) +
        ∑ l ∈ Finset.Icc 1 m, ξ l *
          ((ghostSet1 n j ((i.1 : ℤ) - l) : ℂ) + (ghostSet1 n j ((i.1 : ℤ) + l) : ℂ)) := by
    let term : ℕ → Fin n → ℂ := fun l k ↦
      if l = 0 then (if i = k then ξ 0 else 0)
      else
        ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
          (if i.1 + l = k.1 then 1 else 0) -
          (if i.1 + k.1 + 1 = l then 1 else 0) -
          (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then 1 else 0))
    have hentry : ∀ k : Fin n,
        (symmBandedToeplitz n m ξ - hankelSet1 n m ξ) i k =
          ∑ l ∈ Finset.range (m + 1), term l k := fun k ↦ by
      rw [Matrix.sub_apply, symmBandedToeplitz_apply, hankelSet1_apply_of_le n m hm]
      have hk1 : ∀ l ∈ Finset.range (m + 1),
          (if l = 0 then (if i = k then ξ 0 else 0)
          else ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
            (if i.1 + l = k.1 then 1 else 0))) =
          if l = ((i : ℤ) - k).natAbs then ξ ((i : ℤ) - k).natAbs else 0 := fun l _ ↦ by
        by_cases hl0 : l = 0
        · subst hl0
          have heq0 : ((i : ℤ) - k).natAbs = 0 ↔ i = k := by
            rw [Fin.ext_iff]; omega
          by_cases hik : i = k
          · have hnat : ((i : ℤ) - k).natAbs = 0 := heq0.mpr hik
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hnat.symm h), hnat]
          · have hnat : 0 ≠ ((i : ℤ) - k).natAbs := fun h ↦ hik (heq0.mp h.symm)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnat)]
        · have hdist : k.1 + l = i.1 ∨ i.1 + l = k.1 ↔ l = ((i : ℤ) - k).natAbs := by omega
          by_cases hl : l = ((i : ℤ) - k).natAbs
          · subst hl
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
            rcases hdist.mpr rfl with hlo | hup
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlo h),
                ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero, mul_one,
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd hup h), zero_add, mul_one,
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
            have hnot : ¬ (k.1 + l = i.1 ∨ i.1 + l = k.1) := mt hdist.mp hl
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Or.inl h) hnot),
              ite_eq_right_iff.mpr (fun h ↦ absurd (Or.inr h) hnot), add_zero, mul_zero]
      have hexp : (∑ l ∈ Finset.range (m + 1), term l k) =
          (∑ l ∈ Finset.range (m + 1),
            (if l = 0 then (if i = k then ξ 0 else 0)
            else ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
              (if i.1 + l = k.1 then 1 else 0)))) -
          (∑ l ∈ Finset.range (m + 1),
            if l = 0 then (0 : ℂ)
            else ξ l * (if i.1 + k.1 + 1 = l then 1 else 0)) -
          (∑ l ∈ Finset.range (m + 1),
            if l = 0 then (0 : ℂ)
            else ξ l * (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then 1 else 0)) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [term]
        split_ifs <;> ring
      rw [hexp]
      have hs1 : (∑ l ∈ Finset.range (m + 1),
          (if l = 0 then (if i = k then ξ 0 else 0)
          else ξ l * ((if k.1 + l = i.1 then (1 : ℂ) else 0) +
            (if i.1 + l = k.1 then 1 else 0)))) =
          if ((i : ℤ) - k).natAbs ≤ m then ξ ((i : ℤ) - k).natAbs else 0 := by
        rw [Finset.sum_congr rfl hk1]
        simp [Finset.mem_range]
      have hs2 : (∑ l ∈ Finset.range (m + 1),
          (if l = 0 then (0 : ℂ) else ξ l * (if i.1 + k.1 + 1 = l then 1 else 0))) =
          if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1) else 0 := by
        have hk2 : ∀ l ∈ Finset.range (m + 1),
            (if l = 0 then (0 : ℂ) else ξ l * (if i.1 + k.1 + 1 = l then 1 else 0)) =
            if l = i.1 + k.1 + 1 then ξ (i.1 + k.1 + 1) else 0 := fun l _ ↦ by
          by_cases hl0 : l = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl0 h),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
            by_cases h : l = i.1 + k.1 + 1
            · subst h; simp
            · have hne : i.1 + k.1 + 1 ≠ l := Ne.symm h
              simp [h, hne]
        rw [Finset.sum_congr rfl hk2]
        simp [Finset.mem_range]
      have hs3 : (∑ l ∈ Finset.range (m + 1),
          (if l = 0 then (0 : ℂ) else
            ξ l * (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then 1 else 0))) =
          if (n - 1 - i.1) + (n - 1 - k.1) + 2 ≤ m then
            ξ ((n - 1 - i.1) + (n - 1 - k.1) + 2) else 0 := by
        have hk3 : ∀ l ∈ Finset.range (m + 1),
            (if l = 0 then (0 : ℂ) else
              ξ l * (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then 1 else 0)) =
            if l = (n - 1 - i.1) + (n - 1 - k.1) + 2 then
              ξ ((n - 1 - i.1) + (n - 1 - k.1) + 2) else 0 := fun l _ ↦ by
          by_cases hl0 : l = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl0 h),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
            by_cases h : l = (n - 1 - i.1) + (n - 1 - k.1) + 2
            · subst h; simp
            · have hne : (n - 1 - i.1) + (n - 1 - k.1) + 2 ≠ l := Ne.symm h
              simp [h, hne]
        rw [Finset.sum_congr rfl hk3]
        simp [Finset.mem_range]
      rw [hs1, hs2, hs3]
      have hi : i.1 < n := i.isLt
      have hk : k.1 < n := k.isLt
      by_cases hA : i.1 + k.1 + 1 ≤ m
      · have hB : ¬ ((n - 1 - i.1) + (n - 1 - k.1) + 2 ≤ m) := by omega
        simp [hA, hB]
      · simp [hA]
    simp_rw [hentry, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    have hzero : (∑ k : Fin n, term 0 k * (modeSet1 n j k : ℂ)) =
        ξ 0 * (modeSet1 n j i : ℂ) := by
      have hk0 : ∀ k : Fin n, term 0 k * (modeSet1 n j k : ℂ) =
          if k = i then ξ 0 * (modeSet1 n j i : ℂ) else 0 := fun k ↦ by
        dsimp only [term]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Ne.symm hki]
      simp_rw [hk0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hzero]
    congr 1
    rw [show Finset.Ico 1 (m + 1) = Finset.Icc 1 m from rfl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_ge : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl_le : l ≤ m := (Finset.mem_Icc.mp hl).2
    have hl0 : l ≠ 0 := by omega
    have hsplit : (∑ k : Fin n, term l k * (modeSet1 n j k : ℂ)) =
        ξ l * ((∑ k : Fin n, ((if k.1 + l = i.1 then (modeSet1 n j k : ℂ) else 0) -
          (if i.1 + k.1 + 1 = l then (modeSet1 n j k : ℂ) else 0))) +
          (∑ k : Fin n, ((if i.1 + l = k.1 then (modeSet1 n j k : ℂ) else 0) -
          (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then (modeSet1 n j k : ℂ) else 0)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0)]
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    have hL : (∑ k : Fin n, ((if k.1 + l = i.1 then (modeSet1 n j k : ℂ) else 0) -
        (if i.1 + k.1 + 1 = l then (modeSet1 n j k : ℂ) else 0))) =
        (ghostSet1 n j ((i.1 : ℤ) - l) : ℂ) := by
      by_cases hil : l ≤ i.1
      · have hlt : i.1 - l < n := by omega
        have hpos : ∀ k : Fin n, (if k.1 + l = i.1 then (modeSet1 n j k : ℂ) else 0) =
            if k = ⟨i.1 - l, hlt⟩ then (modeSet1 n j ⟨i.1 - l, hlt⟩ : ℂ) else 0 := fun k ↦ by
          by_cases hk : k = ⟨i.1 - l, hlt⟩
          · subst hk; simp [show (i.1 - l) + l = i.1 by omega]
          · have hkval : k.1 + l ≠ i.1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
            simp [hk, hkval]
        have hneg : ∀ k : Fin n, (if i.1 + k.1 + 1 = l then (modeSet1 n j k : ℂ) else 0) = 0 :=
          fun k ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const_zero, sub_zero]
        congr 1
        rw [show ((i.1 : ℤ) - l) = ((i.1 - l : ℕ) : ℤ) by omega, ghostSet1_nonneg n j hlt]
      · have hlt : l - i.1 - 1 < n := by omega
        have hpos : ∀ k : Fin n, (if k.1 + l = i.1 then (modeSet1 n j k : ℂ) else 0) = 0 :=
          fun k ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hneg : ∀ k : Fin n, (if i.1 + k.1 + 1 = l then (modeSet1 n j k : ℂ) else 0) =
            if k = ⟨l - i.1 - 1, hlt⟩ then (modeSet1 n j ⟨l - i.1 - 1, hlt⟩ : ℂ) else 0 :=
          fun k ↦ by
            by_cases hk : k = ⟨l - i.1 - 1, hlt⟩
            · subst hk; simp [show i.1 + (l - i.1 - 1) + 1 = l by omega]
            · have hkval : i.1 + k.1 + 1 ≠ l := fun h ↦ hk (Fin.ext (by dsimp; omega))
              simp [hk, hkval]
        simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, zero_sub]
        have hgh : ghostSet1 n j ((i.1 : ℤ) - l) = -modeSet1 n j ⟨l - i.1 - 1, hlt⟩ := by
          rw [← ghostSet1_nonneg n j hlt, ← ghostSet1_neg_reflect n j ((l - i.1 - 1 : ℕ) : ℤ)]
          congr 1
          omega
        rw [hgh, Complex.ofReal_neg]
    have hR : (∑ k : Fin n, ((if i.1 + l = k.1 then (modeSet1 n j k : ℂ) else 0) -
        (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then (modeSet1 n j k : ℂ) else 0))) =
        (ghostSet1 n j ((i.1 : ℤ) + l) : ℂ) := by
      have hi : i.1 < n := i.isLt
      by_cases hil : i.1 + l < n
      · have hpos : ∀ k : Fin n, (if i.1 + l = k.1 then (modeSet1 n j k : ℂ) else 0) =
            if k = ⟨i.1 + l, hil⟩ then (modeSet1 n j ⟨i.1 + l, hil⟩ : ℂ) else 0 := fun k ↦ by
          by_cases hk : k = ⟨i.1 + l, hil⟩
          · subst hk; simp
          · have hkval : i.1 + l ≠ k.1 := fun h ↦ hk (Fin.ext (by dsimp; exact h.symm))
            simp [hk, hkval]
        have hneg : ∀ k : Fin n,
            (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then (modeSet1 n j k : ℂ) else 0) = 0 :=
          fun k ↦ by
            have hk := k.isLt
            exact ite_eq_right_iff.mpr fun h ↦ by omega
        simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const_zero, sub_zero]
        rw [show ((i.1 : ℤ) + l) = ((i.1 + l : ℕ) : ℤ) by omega, ghostSet1_nonneg n j hil]
      · by_cases heqn : i.1 + l = n
        · have hpos : ∀ k : Fin n, (if i.1 + l = k.1 then (modeSet1 n j k : ℂ) else 0) = 0 :=
            fun k ↦ by
              have hk := k.isLt
              exact ite_eq_right_iff.mpr fun h ↦ by omega
          have hneg : ∀ k : Fin n,
              (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then (modeSet1 n j k : ℂ) else 0) = 0 :=
            fun k ↦ by
              have hk := k.isLt
              exact ite_eq_right_iff.mpr fun h ↦ by omega
          simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_const_zero, sub_zero]
          rw [show (i.1 : ℤ) + l = (n : ℤ) by omega, ghostSet1_at_n, Complex.ofReal_zero]
        · have hlt : 2 * n - (i.1 + l) < n := by omega
          have hpos : ∀ k : Fin n, (if i.1 + l = k.1 then (modeSet1 n j k : ℂ) else 0) = 0 :=
            fun k ↦ by
              have hk := k.isLt
              exact ite_eq_right_iff.mpr fun h ↦ by omega
          have hneg : ∀ k : Fin n,
              (if (n - 1 - i.1) + (n - 1 - k.1) + 2 = l then (modeSet1 n j k : ℂ) else 0) =
              if k = ⟨2 * n - (i.1 + l), hlt⟩ then
                (modeSet1 n j ⟨2 * n - (i.1 + l), hlt⟩ : ℂ) else 0 := fun k ↦ by
            have hklt := k.isLt
            by_cases hk : k = ⟨2 * n - (i.1 + l), hlt⟩
            · subst hk; simp [show (n - 1 - i.1) + (n - 1 - (2 * n - (i.1 + l))) + 2 = l by omega]
            · have hkval : (n - 1 - i.1) + (n - 1 - k.1) + 2 ≠ l :=
                fun h ↦ hk (Fin.ext (by dsimp; omega))
              simp [hk, hkval]
          simp_rw [Finset.sum_sub_distrib, hpos, hneg, Finset.sum_const_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, zero_sub]
          have hgh : ghostSet1 n j ((i.1 : ℤ) + l) =
              -modeSet1 n j ⟨2 * n - (i.1 + l), hlt⟩ := by
            rw [← ghostSet1_nonneg n j hlt,
              ← ghostSet1_right_reflect n j ((2 * n - (i.1 + l) : ℕ) : ℤ)]
            congr 1
            omega
          rw [hgh, Complex.ofReal_neg]
    rw [hL, hR]
  rw [hsum_split]
  have hfold : ∀ l ∈ Finset.Icc 1 m,
      ξ l * ((ghostSet1 n j ((i.1 : ℤ) - l) : ℂ) + (ghostSet1 n j ((i.1 : ℤ) + l) : ℂ)) =
      2 * (ξ l *
        (Real.cos ((l : ℝ) * (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))) : ℂ)) *
        (modeSet1 n j i : ℂ) := fun l _ ↦ by
    have hr := ghostSet1_shift_sum n j (i.1 : ℤ) l
    have h0 : ghostSet1 n j (i.1 : ℤ) = modeSet1 n j i := rfl
    rw [h0] at hr
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc
    rw [hc]
    ring
  rw [Finset.sum_congr rfl hfold, ← Finset.sum_mul, ← Finset.mul_sum, add_mul]
  ring

end GhostFolding

end Papers.arxiv_2411_08239

