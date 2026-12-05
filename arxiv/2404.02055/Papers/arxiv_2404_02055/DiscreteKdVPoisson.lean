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
public import Papers.arxiv_2404_02055.DifferenceHamiltonian
public import Papers.arxiv_2404_02055.DiscreteKdVQuiver

import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poisson and Bihamiltonian Structures of the Discrete KdV Equation

This module formalizes Subsection 4.2 of Zhonglun Cao, *On Hamiltonian Structures of Partial
Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms. It formalizes the
Inoue–Nakanishi parametrization (`\label{thm:inoue}`, `\label{equ:inoue}`) of skew-symmetric
solutions to $PB = O$ for Okubo's discrete KdV matrix `dkdvMatrix1`, proves its equivalence with
the compatibility equations (`\label{equ:pb01}`, `\label{equ:pb02}`), derives the quiver-extension
compatibility relations (`\label{equ:relation}`), proves the complete classification theorem
(`Theorem 4.2`, `\label{equ:poisson}`) for log-canonical Hamiltonian and bihamiltonian structures
of the discrete KdV equation, verifies compatibility with the second discrete KdV quiver
`dkdvMatrix2`, and records a translation-invariant constant-bracket counterexample showing why the
log-canonical assumption is essential.

## Main declarations

* `Papers.«arxiv-2404.02055».ZeroProductLeft`: finite-column matrix product condition $PB = O$.
* `Papers.«arxiv-2404.02055».inoueBlock`, `Papers.«arxiv-2404.02055».inoueBlockMatrix`,
  `Papers.«arxiv-2404.02055».thm_inoue_iff`: 3×3 block parametrization `\label{equ:inoue}` and
  its equivalence with `ZeroProductLeft P dkdvMatrix1` for skew-symmetric `P`.
* `Papers.«arxiv-2404.02055».equ_pb01_pb02_iff_zeroProduct`,
  `Papers.«arxiv-2404.02055».SatisfiesKdVRelations`,
  `Papers.«arxiv-2404.02055».satisfiesKdVRelations_of_hamiltonian`: equivalence of
  `\label{equ:pb01}`–`\label{equ:pb02}` with $PB = O$ and derivation of `\label{equ:relation}`
  from any log-canonical Hamiltonian structure of `discreteKdVSystem`.
* `Papers.«arxiv-2404.02055».dkdvPoissonCoeff`,
  `Papers.«arxiv-2404.02055».isHamiltonianStructure2D_discreteKdV_iff`,
  `Papers.«arxiv-2404.02055».isBihamiltonianStructure2D_discreteKdV`: complete classification
  (`Theorem 4.2`) and bihamiltonian pencil of the discrete KdV equation.
* `Papers.«arxiv-2404.02055».dkdvPoissonCoeff_simplified`,
  `Papers.«arxiv-2404.02055».zeroProductLeft_dkdvPoissonCoeff_dkdvMatrix2`,
  `Papers.«arxiv-2404.02055».not_isHamiltonianStructure2D_constBiderivation_discreteKdV`:
  simplified bracket form, compatibility with `dkdvMatrix2`, and non-Hamiltonian constant-bracket
  counterexample.

## Source correspondence

* Inoue–Nakanishi $PB = O$ parametrization (`\label{thm:inoue}`, `\label{equ:inoue}`):
  `ZeroProductLeft`, `blockSubmatrix3`, `blockMatS`, `blockMatQ`, `blockP00`, `inoueDiagBlock`,
  `inoueBlock`, `inoueBlockMatrix`, `thm_inoue_iff`.
* Compatibility equations (`\label{equ:pb01}`, `\label{equ:pb02}`, `\label{equ:relation}`):
  `equ_pb01_pb02_iff_zeroProduct`, `SatisfiesKdVRelations`,
  `satisfiesKdVRelations_of_hamiltonian`.
* Classification and bihamiltonian structure (`\label{equ:poisson}`): `dkdvPoissonCoeff`,
  `isHamiltonianStructure2D_discreteKdV_iff`, `isBihamiltonianStructure2D_discreteKdV`.
* Remarks and quiver independence: `dkdvPoissonCoeff_simplified`,
  `isHamiltonianStructure2D_discreteKdV_simplified_iff`,
  `zeroProductLeft_dkdvPoissonCoeff_dkdvMatrix2`,
  `not_isHamiltonianStructure2D_constBiderivation_discreteKdV`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_02055

section InoueParametrization

/-- Left matrix product condition $P B = O$ for an integer-indexed matrix `P : ℤ → ℤ → ℚ` and a
locally finite matrix `B : Matrix ℤ ℤ ℤ` supported within `|m - c| ≤ 3`. -/
def ZeroProductLeft (P : ℤ → ℤ → ℚ) (B : Matrix ℤ ℤ ℤ) : Prop :=
  ∀ r c : ℤ, (∑ m ∈ Finset.Icc (c - 3) (c + 3), P r m * (B m c : ℚ)) = 0

theorem zeroProductLeft_def (P : ℤ → ℤ → ℚ) (B : Matrix ℤ ℤ ℤ) :
    ZeroProductLeft P B =
      ∀ r c : ℤ, (∑ m ∈ Finset.Icc (c - 3) (c + 3), P r m * (B m c : ℚ)) = 0 := by rfl

/-- The 3×3 submatrix `P(i, j)` of `P : ℤ → ℤ → ℚ` at block coordinates `(i, j)`. -/
def blockSubmatrix3 (P : ℤ → ℤ → ℚ) (i j : ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun (r s : Fin 3) ↦ P (3 * i + (r : ℤ)) (3 * j + (s : ℤ))

theorem blockSubmatrix3_def (P : ℤ → ℤ → ℚ) (i j : ℤ) :
    blockSubmatrix3 P i j =
      Matrix.of fun (r s : Fin 3) ↦ P (3 * i + (r : ℤ)) (3 * j + (s : ℤ)) := by rfl

@[simp]
theorem blockSubmatrix3_apply (P : ℤ → ℤ → ℚ) (i j : ℤ) (r s : Fin 3) :
    blockSubmatrix3 P i j r s = P (3 * i + (r : ℤ)) (3 * j + (s : ℤ)) := by rfl

/-- The 3×3 all-ones matrix $S$ in `\label{equ:inoue}`. -/
def blockMatS : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun _ _ ↦ 1

theorem blockMatS_def : blockMatS = Matrix.of (fun (_ _ : Fin 3) ↦ (1 : ℚ)) := by rfl

@[simp]
theorem blockMatS_apply (r s : Fin 3) : blockMatS r s = 1 := by rfl

/-- The diagonal 3×3 matrix $Q_{i, j}$ in `\label{equ:inoue}`. -/
def blockMatQ (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun r s ↦
    if r = s then
      if r = 0 then q i j
      else if r = 1 then q i j + a i - a j
      else q i j + b i - b j
    else 0

theorem blockMatQ_def (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) :
    blockMatQ a b q i j =
      Matrix.of fun r s ↦
        if r = s then
          if r = 0 then q i j
          else if r = 1 then q i j + a i - a j
          else q i j + b i - b j
        else 0 := by rfl

@[simp]
theorem blockMatQ_apply (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) (r s : Fin 3) :
    blockMatQ a b q i j r s =
      if r = s then
        if r = 0 then q i j
        else if r = 1 then q i j + a i - a j
        else q i j + b i - b j
      else 0 := by rfl

/-- The initial 3×3 skew-symmetric block $P(0, 0)$ in `\label{equ:inoue}`. -/
def blockP00 (a₀ b₀ c₀ : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![0, a₀, b₀], ![-a₀, 0, c₀], ![-b₀, -c₀, 0]]

theorem blockP00_def (a₀ b₀ c₀ : ℚ) :
    blockP00 a₀ b₀ c₀ = Matrix.of ![![0, a₀, b₀], ![-a₀, 0, c₀], ![-b₀, -c₀, 0]] := by rfl

private theorem blockP00_skew (a₀ b₀ c₀ : ℚ) (r s : Fin 3) :
    blockP00 a₀ b₀ c₀ r s = -blockP00 a₀ b₀ c₀ s r := by
  rw [blockP00_def]
  fin_cases r <;> fin_cases s <;> simp

/-- Diagonal block $P(i, i) = P(0, 0) + Q_{0, i} S - S Q_{0, i}$ in `\label{equ:inoue}`. -/
def inoueDiagBlock (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i : ℤ) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  blockP00 a₀ b₀ c₀ + blockMatQ a b q 0 i * blockMatS - blockMatS * blockMatQ a b q 0 i

theorem inoueDiagBlock_def (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i : ℤ) :
    inoueDiagBlock a₀ b₀ c₀ a b q i =
      blockP00 a₀ b₀ c₀ + blockMatQ a b q 0 i * blockMatS - blockMatS * blockMatQ a b q 0 i := by
  rfl

/-- General 3×3 block $P(i, j)$ in `\label{equ:inoue}`. -/
def inoueBlock (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  if i < j then inoueDiagBlock a₀ b₀ c₀ a b q i + blockMatQ a b q i j * blockMatS
  else if j < i then
    -Matrix.transpose (inoueDiagBlock a₀ b₀ c₀ a b q j + blockMatQ a b q j i * blockMatS)
  else inoueDiagBlock a₀ b₀ c₀ a b q i

theorem inoueBlock_def (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) :
    inoueBlock a₀ b₀ c₀ a b q i j =
      if i < j then inoueDiagBlock a₀ b₀ c₀ a b q i + blockMatQ a b q i j * blockMatS
      else if j < i then
        -Matrix.transpose (inoueDiagBlock a₀ b₀ c₀ a b q j + blockMatQ a b q j i * blockMatS)
      else inoueDiagBlock a₀ b₀ c₀ a b q i := by rfl

/-- The full `ℤ × ℤ → ℚ` matrix assembled from the 3×3 blocks `inoueBlock`. -/
def inoueBlockMatrix (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (x y : ℤ) : ℚ :=
  inoueBlock a₀ b₀ c₀ a b q (x / 3) (y / 3)
    ⟨(x % 3).toNat, by omega⟩ ⟨(y % 3).toNat, by omega⟩

theorem inoueBlockMatrix_def (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (x y : ℤ) :
    inoueBlockMatrix a₀ b₀ c₀ a b q x y =
      inoueBlock a₀ b₀ c₀ a b q (x / 3) (y / 3)
        ⟨(x % 3).toNat, by omega⟩ ⟨(y % 3).toNat, by omega⟩ := by rfl

@[simp]
theorem blockSubmatrix3_inoueBlockMatrix (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ)
    (i j : ℤ) :
    blockSubmatrix3 (inoueBlockMatrix a₀ b₀ c₀ a b q) i j = inoueBlock a₀ b₀ c₀ a b q i j := by
  ext r s
  rw [blockSubmatrix3_apply, inoueBlockMatrix_def]
  have hdiv1 : (3 * i + (r : ℤ)) / 3 = i := by have hr := r.isLt; omega
  have hdiv2 : (3 * j + (s : ℤ)) / 3 = j := by have hs := s.isLt; omega
  have hm1 : (3 * i + (r : ℤ)) % 3 = (r : ℤ) := by have hr := r.isLt; omega
  have hm2 : (3 * j + (s : ℤ)) % 3 = (s : ℤ) := by have hs := s.isLt; omega
  have hmod1 : (⟨((3 * i + (r : ℤ)) % 3).toNat, by omega⟩ : Fin 3) = r := by
    simp only [hm1, Int.toNat_natCast, Fin.eta]
  have hmod2 : (⟨((3 * j + (s : ℤ)) % 3).toNat, by omega⟩ : Fin 3) = s := by
    simp only [hm2, Int.toNat_natCast, Fin.eta]
  rw [hdiv1, hdiv2, hmod1, hmod2]

private def inoueShift (a b : ℤ → ℚ) (r : Fin 3) (k : ℤ) : ℚ :=
  if r = 0 then 0 else if r = 1 then a 0 - a k else b 0 - b k

private theorem blockMatQ_mul_S_apply (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) (r s : Fin 3) :
    (blockMatQ a b q i j * blockMatS) r s =
      q i j + (inoueShift a b r j - inoueShift a b r i) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> simp [inoueShift] <;> ring

private theorem S_mul_blockMatQ_apply (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ) (i j : ℤ) (r s : Fin 3) :
    (blockMatS * blockMatQ a b q i j) r s =
      q i j + (inoueShift a b s j - inoueShift a b s i) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases s <;> simp [inoueShift] <;> ring

private theorem inoueDiagBlock_apply (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ)
    (i : ℤ) (r s : Fin 3) :
    inoueDiagBlock a₀ b₀ c₀ a b q i r s =
      blockP00 a₀ b₀ c₀ r s + inoueShift a b r i - inoueShift a b s i := by
  rw [inoueDiagBlock_def, Matrix.sub_apply, Matrix.add_apply,
    blockMatQ_mul_S_apply, S_mul_blockMatQ_apply]
  have h0 : ∀ u : Fin 3, inoueShift a b u 0 = 0 := fun u ↦ by
    fin_cases u <;> simp [inoueShift]
  rw [h0 r, h0 s]
  ring

private theorem inoueBlock_apply (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ)
    (hq : ∀ i j : ℤ, q i j = -q j i) (i j : ℤ) (r s : Fin 3) :
    inoueBlock a₀ b₀ c₀ a b q i j r s =
      blockP00 a₀ b₀ c₀ r s + q i j + inoueShift a b r j - inoueShift a b s i := by
  rw [inoueBlock_def]
  split_ifs with h1 h2
  · rw [Matrix.add_apply, inoueDiagBlock_apply, blockMatQ_mul_S_apply]
    ring
  · rw [Matrix.neg_apply, Matrix.transpose_apply, Matrix.add_apply,
      inoueDiagBlock_apply, blockMatQ_mul_S_apply, blockP00_skew a₀ b₀ c₀ r s, hq i j]
    ring
  · have hij : i = j := by omega
    subst hij
    have hq0 : q i i = 0 := by
      have h := hq i i
      linarith
    rw [inoueDiagBlock_apply, hq0]
    ring

theorem inoueBlockMatrix_skew (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ)
    (hq : ∀ i j : ℤ, q i j = -q j i) (x y : ℤ) :
    inoueBlockMatrix a₀ b₀ c₀ a b q x y = -inoueBlockMatrix a₀ b₀ c₀ a b q y x := by
  rw [inoueBlockMatrix_def, inoueBlockMatrix_def,
    inoueBlock_apply a₀ b₀ c₀ a b q hq, inoueBlock_apply a₀ b₀ c₀ a b q hq,
    blockP00_skew a₀ b₀ c₀, hq (x / 3) (y / 3)]
  ring

private theorem finset_Icc_sub_three_add_three (c : ℤ) :
    Finset.Icc (c - 3) (c + 3) =
      {c - 3, c - 2, c - 1, c, c + 1, c + 2, c + 3} := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem sum_Icc_sub_three_add_three (f : ℤ → ℚ) (c : ℤ) :
    (∑ m ∈ Finset.Icc (c - 3) (c + 3), f m) =
      f (c - 3) + f (c - 2) + f (c - 1) + f c + f (c + 1) + f (c + 2) + f (c + 3) := by
  rw [finset_Icc_sub_three_add_three]
  have h1 : c - 3 ∉ ({c - 2, c - 1, c, c + 1, c + 2, c + 3} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : c - 2 ∉ ({c - 1, c, c + 1, c + 2, c + 3} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : c - 1 ∉ ({c, c + 1, c + 2, c + 3} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : c ∉ ({c + 1, c + 2, c + 3} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h5 : c + 1 ∉ ({c + 2, c + 3} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h6 : c + 2 ∉ ({c + 3} : Finset ℤ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_singleton]
  ring

private theorem sum_dkdvMatrix1_col_three_mul (P : ℤ → ℤ → ℚ) (r j : ℤ) :
    (∑ m ∈ Finset.Icc (3 * j - 3) (3 * j + 3), P r m * (dkdvMatrix1 m (3 * j) : ℚ)) =
      P r (3 * j - 1) + P r (3 * j + 1) - P r (3 * j - 2) - P r (3 * j + 2) := by
  rw [sum_Icc_sub_three_add_three]
  have h0 : dkdvMatrix1 (3 * j - 3) (3 * j) = 0 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul]; dsimp; omega
  have h1 : dkdvMatrix1 (3 * j - 2) (3 * j) = -1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul]; dsimp; omega
  have h2 : dkdvMatrix1 (3 * j - 1) (3 * j) = 1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul]; dsimp; omega
  have h3 : dkdvMatrix1 (3 * j) (3 * j) = 0 := dkdvMatrix1_diag _
  have h4 : dkdvMatrix1 (3 * j + 1) (3 * j) = 1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul]; dsimp; omega
  have h5 : dkdvMatrix1 (3 * j + 2) (3 * j) = -1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul]; dsimp; omega
  have h6 : dkdvMatrix1 (3 * j + 3) (3 * j) = 0 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul]; dsimp; omega
  rw [h0, h1, h2, h3, h4, h5, h6]
  norm_num
  ring

private theorem sum_dkdvMatrix1_col_three_mul_add_two (P : ℤ → ℤ → ℚ) (r j : ℤ) :
    (∑ m ∈ Finset.Icc (3 * j + 2 - 3) (3 * j + 2 + 3),
        P r m * (dkdvMatrix1 m (3 * j + 2) : ℚ)) =
      P r (3 * j) + P r (3 * j + 4) - P r (3 * j + 1) - P r (3 * j + 3) := by
  rw [sum_Icc_sub_three_add_three]
  have hm2 : 3 * j + 2 - 2 = 3 * j := by ring
  have hm1 : 3 * j + 2 - 1 = 3 * j + 1 := by ring
  have hp1 : 3 * j + 2 + 1 = 3 * j + 3 := by ring
  have hp2 : 3 * j + 2 + 2 = 3 * j + 4 := by ring
  have h0 : dkdvMatrix1 (3 * j + 2 - 3) (3 * j + 2) = 0 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul_add_two]; dsimp; omega
  have h1 : dkdvMatrix1 (3 * j + 2 - 2) (3 * j + 2) = 1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul_add_two]; dsimp; omega
  have h2 : dkdvMatrix1 (3 * j + 2 - 1) (3 * j + 2) = -1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul_add_two]; dsimp; omega
  have h3 : dkdvMatrix1 (3 * j + 2) (3 * j + 2) = 0 := dkdvMatrix1_diag _
  have h4 : dkdvMatrix1 (3 * j + 2 + 1) (3 * j + 2) = -1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul_add_two]; dsimp; omega
  have h5 : dkdvMatrix1 (3 * j + 2 + 2) (3 * j + 2) = 1 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul_add_two]; dsimp; omega
  have h6 : dkdvMatrix1 (3 * j + 2 + 3) (3 * j + 2) = 0 := by
    rw [dkdvMatrix1_skew, dkdvMatrix1_three_mul_add_two]; dsimp; omega
  rw [h0, h1, h2, h3, h4, h5, h6, hm2, hm1, hp1, hp2]
  norm_num
  ring

/-- Equivalence between the compatibility equations `\label{equ:pb01}`–`\label{equ:pb02}` and the
left zero-product condition $PB = O$ (`ZeroProductLeft P dkdvMatrix1`). -/
theorem equ_pb01_pb02_iff_zeroProduct (P : ℤ → ℤ → ℚ) :
    ((∀ i j : ℤ, P i (3 * j + 1) + P i (3 * j - 1) = P i (3 * j + 2) + P i (3 * j - 2)) ∧
      (∀ i j : ℤ, P i (3 * j + 1) + P i (3 * j + 3) = P i (3 * j) + P i (3 * j + 4))) ↔
      ZeroProductLeft P dkdvMatrix1 := by
  constructor
  · rintro ⟨h1, h2⟩ r c
    have hc : c = 3 * (c / 3) ∨ c = 3 * (c / 3) + 1 ∨ c = 3 * (c / 3) + 2 := by omega
    rcases hc with hc0 | hc1 | hc2
    · rw [hc0, sum_dkdvMatrix1_col_three_mul]
      linarith [h1 r (c / 3)]
    · rw [hc1]
      have hsub0 : Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 3) ⊆
          Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5) := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      have hsub1 : Finset.Icc ((3 * (c / 3) + 1) - 3) ((3 * (c / 3) + 1) + 3) ⊆
          Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5) := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      have hsub2 : Finset.Icc (3 * (c / 3) + 2 - 3) (3 * (c / 3) + 2 + 3) ⊆
          Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5) := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      have hext (k : ℤ) (hk : Finset.Icc (k - 3) (k + 3) ⊆
          Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5)) :
          ∑ m ∈ Finset.Icc (k - 3) (k + 3), P r m * (dkdvMatrix1 m k : ℚ) =
            ∑ m ∈ Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5),
              P r m * (dkdvMatrix1 m k : ℚ) := by
        refine Finset.sum_subset hk fun m _ hmnot ↦ ?_
        have h0 : dkdvMatrix1 m k = 0 := by
          apply dkdvMatrix1_eq_zero_of_three_lt
          rw [lt_abs]
          simp only [Finset.mem_Icc] at hmnot
          omega
        simp [h0]
      have hs0 :
          (∑ m ∈ Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5),
            P r m * (dkdvMatrix1 m (3 * (c / 3)) : ℚ)) = 0 := by
        rw [← hext _ hsub0, sum_dkdvMatrix1_col_three_mul]
        linarith [h1 r (c / 3)]
      have hs2 :
          (∑ m ∈ Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5),
            P r m * (dkdvMatrix1 m (3 * (c / 3) + 2) : ℚ)) = 0 := by
        rw [← hext _ hsub2, sum_dkdvMatrix1_col_three_mul_add_two]
        linarith [h2 r (c / 3)]
      rw [hext _ hsub1]
      have htot :
          (∑ m ∈ Finset.Icc (3 * (c / 3) - 3) (3 * (c / 3) + 5),
            (P r m * (dkdvMatrix1 m (3 * (c / 3)) : ℚ) +
              P r m * (dkdvMatrix1 m (3 * (c / 3) + 1) : ℚ) +
              P r m * (dkdvMatrix1 m (3 * (c / 3) + 2) : ℚ))) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hcol : (dkdvMatrix1 m (3 * (c / 3)) : ℚ) + dkdvMatrix1 m (3 * (c / 3) + 1) +
            dkdvMatrix1 m (3 * (c / 3) + 2) = 0 := by
          exact_mod_cast dkdvMatrix1_col_sum_three_eq_zero m (c / 3)
        calc
          P r m * (dkdvMatrix1 m (3 * (c / 3)) : ℚ) +
              P r m * (dkdvMatrix1 m (3 * (c / 3) + 1) : ℚ) +
              P r m * (dkdvMatrix1 m (3 * (c / 3) + 2) : ℚ) =
              P r m * ((dkdvMatrix1 m (3 * (c / 3)) : ℚ) +
                dkdvMatrix1 m (3 * (c / 3) + 1) + dkdvMatrix1 m (3 * (c / 3) + 2)) := by ring
          _ = 0 := by rw [hcol, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs0, hs2] at htot
      linarith
    · rw [hc2, sum_dkdvMatrix1_col_three_mul_add_two]
      linarith [h2 r (c / 3)]
  · intro hZ
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := hZ i (3 * j)
      rw [sum_dkdvMatrix1_col_three_mul] at h
      linarith
    · have h := hZ i (3 * j + 2)
      rw [sum_dkdvMatrix1_col_three_mul_add_two] at h
      linarith

private theorem shift_const_of_step {f : ℤ → ℚ} (hf : ∀ j : ℤ, f (j + 1) = f j) (j : ℤ) :
    f j = f 0 := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [← ih, hf k]
  | pred k ih =>
    have h := hf (-k - 1)
    have h1 : (-k - 1 : ℤ) + 1 = -k := by ring
    rw [h1] at h
    linarith [h, ih]

private theorem zeroProductLeft_diff1_const {P : ℤ → ℤ → ℚ} (hZ : ZeroProductLeft P dkdvMatrix1)
    (r j : ℤ) : P r (3 * j + 1) - P r (3 * j) = P r 1 - P r 0 := by
  have hpb := (equ_pb01_pb02_iff_zeroProduct P).mpr hZ
  have hstep : ∀ k : ℤ,
      P r (3 * (k + 1) + 1) - P r (3 * (k + 1)) = P r (3 * k + 1) - P r (3 * k) := by
    intro k
    have h2 := hpb.2 r k
    have h4 : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
    have h3 : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [h4, h3]
    linarith
  simpa using shift_const_of_step (f := fun k ↦ P r (3 * k + 1) - P r (3 * k)) hstep j

private theorem zeroProductLeft_diff2_const {P : ℤ → ℤ → ℚ} (hZ : ZeroProductLeft P dkdvMatrix1)
    (r j : ℤ) : P r (3 * j + 2) - P r (3 * j + 1) = P r 2 - P r 1 := by
  have hpb := (equ_pb01_pb02_iff_zeroProduct P).mpr hZ
  have hstep : ∀ k : ℤ,
      P r (3 * (k + 1) + 2) - P r (3 * (k + 1) + 1) = P r (3 * k + 2) - P r (3 * k + 1) := by
    intro k
    have h1 := hpb.1 r (k + 1)
    have h3 : 3 * (k + 1) - 1 = 3 * k + 2 := by ring
    have h4 : 3 * (k + 1) - 2 = 3 * k + 1 := by ring
    rw [h3, h4] at h1
    linarith
  simpa using shift_const_of_step (f := fun k ↦ P r (3 * k + 2) - P r (3 * k + 1)) hstep j

private theorem zeroProductLeft_split_col {P : ℤ → ℤ → ℚ} (hZ : ZeroProductLeft P dkdvMatrix1)
    (x j : ℤ) (s : Fin 3) :
    P x (3 * j + (s : ℤ)) = P x (3 * j) + P x (s : ℤ) - P x 0 := by
  have d1 := zeroProductLeft_diff1_const hZ x j
  have d2 := zeroProductLeft_diff2_const hZ x j
  fin_cases s <;> simp <;> linarith

/-- Theorem 4.1 (`\label{thm:inoue}`, `\label{equ:inoue}`): a skew-symmetric matrix `P : ℤ → ℤ → ℚ`
satisfies $PB = O$ for `B = dkdvMatrix1` if and only if `P` has the 3×3 block form
`inoueBlockMatrix a₀ b₀ c₀ a b q` with `q i j = -q j i`. -/
theorem thm_inoue_iff {P : ℤ → ℤ → ℚ} (hskew : ∀ i j : ℤ, P i j = -P j i) :
    ZeroProductLeft P dkdvMatrix1 ↔
      ∃ (a₀ b₀ c₀ : ℚ) (a b : ℤ → ℚ) (q : ℤ → ℤ → ℚ),
        (∀ i j : ℤ, q i j = -q j i) ∧ P = inoueBlockMatrix a₀ b₀ c₀ a b q := by
  constructor
  · intro hZ
    refine ⟨P 0 1, P 0 2, P 1 2,
      fun k ↦ P 0 (3 * k) - P 1 (3 * k),
      fun k ↦ P 0 (3 * k) - P 2 (3 * k),
      fun i j ↦ P (3 * i) (3 * j),
      fun i j ↦ hskew (3 * i) (3 * j), ?_⟩
    ext x y
    let i := x / 3
    let j := y / 3
    let r : Fin 3 := ⟨(x % 3).toNat, by omega⟩
    let s : Fin 3 := ⟨(y % 3).toNat, by omega⟩
    have hr : (r : ℤ) = x % 3 := by dsimp [r]; omega
    have hs : (s : ℤ) = y % 3 := by dsimp [s]; omega
    rw [inoueBlockMatrix_def]
    change P x y = inoueBlock (P 0 1) (P 0 2) (P 1 2)
      (fun k ↦ P 0 (3 * k) - P 1 (3 * k))
      (fun k ↦ P 0 (3 * k) - P 2 (3 * k))
      (fun u v ↦ P (3 * u) (3 * v)) i j r s
    rw [inoueBlock_apply _ _ _ _ _ _ (fun u v ↦ hskew (3 * u) (3 * v))]
    have hP0 : P 0 0 = 0 := by have h := hskew 0 0; linarith
    have hP1 : P 1 1 = 0 := by have h := hskew 1 1; linarith
    have hP2 : P 2 2 = 0 := by have h := hskew 2 2; linarith
    have hx' : x = 3 * i + (r : ℤ) := by dsimp [i]; omega
    have hy' : y = 3 * j + (s : ℤ) := by dsimp [j]; omega
    rw [hx', hy']
    have hsplit1 := zeroProductLeft_split_col hZ (3 * i + (r : ℤ)) j s
    have hsplit2 : P (3 * i + (r : ℤ)) (3 * j) =
        P (3 * i) (3 * j) + P (r : ℤ) (3 * j) - P 0 (3 * j) := by
      have h := zeroProductLeft_split_col hZ (3 * j) i r
      rw [hskew (3 * i + (r : ℤ)) (3 * j), hskew (3 * i) (3 * j),
        hskew (r : ℤ) (3 * j), hskew 0 (3 * j)]
      linarith
    have hsplit3 (t : Fin 3) : P (3 * i + (r : ℤ)) (t : ℤ) =
        P (3 * i) (t : ℤ) + P (r : ℤ) (t : ℤ) - P 0 (t : ℤ) := by
      have h := zeroProductLeft_split_col hZ (t : ℤ) i r
      rw [hskew (3 * i + (r : ℤ)) (t : ℤ), hskew (3 * i) (t : ℤ),
        hskew (r : ℤ) (t : ℤ), hskew 0 (t : ℤ)]
      linarith
    have hsplit30 : P (3 * i + (r : ℤ)) 0 = P (3 * i) 0 + P (r : ℤ) 0 - P 0 0 := by
      simpa using hsplit3 0
    rw [hsplit1, hsplit2, hsplit3 s, hsplit30]
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := fun t ↦ by fin_cases t <;> simp
    rcases hfin3 r with hr' | hr' | hr' <;> rcases hfin3 s with hs' | hs' | hs' <;>
      (rw [hr', hs']; simp [blockP00_def, inoueShift])
    all_goals
      linarith [hP0, hP1, hP2, hskew 0 1, hskew 0 2, hskew 1 2,
        hskew (3 * i) 0, hskew (3 * i) 1, hskew (3 * i) 2]
  · rintro ⟨a₀, b₀, c₀, a, b, q, hq, rfl⟩
    rw [← equ_pb01_pb02_iff_zeroProduct]
    have he (i : ℤ) (r : Fin 3) (k : ℤ) (s : Fin 3) :
        inoueBlockMatrix a₀ b₀ c₀ a b q (3 * i + (r : ℤ)) (3 * k + (s : ℤ)) =
          blockP00 a₀ b₀ c₀ r s + q i k + inoueShift a b r k - inoueShift a b s i := by
      rw [← blockSubmatrix3_apply (inoueBlockMatrix a₀ b₀ c₀ a b q) i k r s,
        blockSubmatrix3_inoueBlockMatrix, inoueBlock_apply _ _ _ _ _ _ hq]
    constructor
    · intro x j
      let i := x / 3
      let r : Fin 3 := ⟨(x % 3).toNat, by omega⟩
      have hx : x = 3 * i + (r : ℤ) := by dsimp [i, r]; omega
      have h1 : 3 * j + 1 = 3 * j + ((1 : Fin 3) : ℤ) := by simp
      have h2 : 3 * j - 1 = 3 * (j - 1) + ((2 : Fin 3) : ℤ) := by simp; ring
      have h3 : 3 * j + 2 = 3 * j + ((2 : Fin 3) : ℤ) := by simp
      have h4 : 3 * j - 2 = 3 * (j - 1) + ((1 : Fin 3) : ℤ) := by simp; ring
      rw [hx, h1, h2, h3, h4, he i r j 1, he i r (j - 1) 2, he i r j 2, he i r (j - 1) 1]
      ring
    · intro x j
      let i := x / 3
      let r : Fin 3 := ⟨(x % 3).toNat, by omega⟩
      have hx : x = 3 * i + (r : ℤ) := by dsimp [i, r]; omega
      have h1 : 3 * j + 1 = 3 * j + ((1 : Fin 3) : ℤ) := by simp
      have h2 : 3 * j + 3 = 3 * (j + 1) + ((0 : Fin 3) : ℤ) := by simp; ring
      have h4 : 3 * j + 4 = 3 * (j + 1) + ((1 : Fin 3) : ℤ) := by simp; ring
      have h3' : inoueBlockMatrix a₀ b₀ c₀ a b q (3 * i + (r : ℤ)) (3 * j) =
          inoueBlockMatrix a₀ b₀ c₀ a b q (3 * i + (r : ℤ)) (3 * j + ((0 : Fin 3) : ℤ)) := by
        simp
      rw [hx, h1, h2, h4, h3', he i r j 1, he i r (j + 1) 0, he i r j 0, he i r (j + 1) 1]
      ring

end InoueParametrization

section Somos4Evaluation

private def somos4Step (v : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (v.2.1, v.2.2.1, v.2.2.2, (v.2.2.2 * v.2.1 + v.2.2.1 ^ 2) / v.1)

private def somos4Back (v : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  ((v.2.2.1 * v.1 + v.2.1 ^ 2) / v.2.2.2, v.1, v.2.1, v.2.2.1)

private def somos4Pos (v : ℚ × ℚ × ℚ × ℚ) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2

private theorem somos4Step_pos {v : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v) :
    somos4Pos (somos4Step v) := by
  refine ⟨hv.2.1, hv.2.2.1, hv.2.2.2, ?_⟩
  exact div_pos (add_pos (mul_pos hv.2.2.2 hv.2.1) (sq_pos_of_pos hv.2.2.1)) hv.1

private theorem somos4Back_pos {v : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v) :
    somos4Pos (somos4Back v) := by
  refine ⟨?_, hv.1, hv.2.1, hv.2.2.1⟩
  exact div_pos (add_pos (mul_pos hv.2.2.1 hv.1) (sq_pos_of_pos hv.2.1)) hv.2.2.2

private theorem somos4Step_somos4Back {v : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v) :
    somos4Step (somos4Back v) = v := by
  rcases v with ⟨x₀, x₁, x₂, x₃⟩
  dsimp [somos4Pos] at hv
  have hnum : x₂ * x₀ + x₁ ^ 2 ≠ 0 :=
    ne_of_gt (add_pos (mul_pos hv.2.2.1 hv.1) (sq_pos_of_pos hv.2.1))
  simp only [somos4Step, somos4Back]
  ext <;> dsimp
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum]

private def somos4Vec (v₀ : ℚ × ℚ × ℚ × ℚ) (k : ℤ) : ℚ × ℚ × ℚ × ℚ :=
  if 0 ≤ k then Nat.iterate somos4Step k.toNat v₀
  else Nat.iterate somos4Back (-k).toNat v₀

private theorem somos4Vec_pos {v₀ : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v₀) (k : ℤ) :
    somos4Pos (somos4Vec v₀ k) := by
  rw [somos4Vec]
  split_ifs with hk
  · induction k.toNat with
    | zero => exact hv
    | succ n ih => rw [Function.iterate_succ_apply']; exact somos4Step_pos ih
  · induction (-k).toNat with
    | zero => exact hv
    | succ n ih => rw [Function.iterate_succ_apply']; exact somos4Back_pos ih

private theorem somos4Vec_succ {v₀ : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v₀) (k : ℤ) :
    somos4Vec v₀ (k + 1) = somos4Step (somos4Vec v₀ k) := by
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    have hto : (k + 1).toNat = k.toNat + 1 := by omega
    rw [somos4Vec, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk1)),
      somos4Vec, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)), hto, Function.iterate_succ_apply']
  · have hkn : ¬ 0 ≤ k := hk
    by_cases hk1 : k + 1 = 0
    · have hk' : k = -1 := by omega
      subst hk'
      rw [somos4Vec, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
        somos4Vec, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      simp only [neg_neg, Int.toNat_one, Function.iterate_one]
      exact (somos4Step_somos4Back hv).symm
    · have hk1n : ¬ 0 ≤ k + 1 := by omega
      have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      have hstep := (somos4Step_somos4Back (somos4Vec_pos hv (k + 1))).symm
      rw [somos4Vec, ite_eq_right_iff.mpr (fun h ↦ False.elim (hk1n h))] at hstep
      rw [somos4Vec, ite_eq_right_iff.mpr (fun h ↦ False.elim (hk1n h)),
        somos4Vec, ite_eq_right_iff.mpr (fun h ↦ False.elim (hkn h)), hto,
        Function.iterate_succ_apply']
      exact hstep

private def dkdvSomos4Seq (v₀ : ℚ × ℚ × ℚ × ℚ) (k : ℤ) : ℚ :=
  (somos4Vec v₀ k).1

private theorem dkdvSomos4Seq_pos {v₀ : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v₀) (k : ℤ) :
    0 < dkdvSomos4Seq v₀ k :=
  (somos4Vec_pos hv k).1

private theorem dkdvSomos4Seq_recurrence {v₀ : ℚ × ℚ × ℚ × ℚ} (hv : somos4Pos v₀) (k : ℤ) :
    dkdvSomos4Seq v₀ (k + 3) * dkdvSomos4Seq v₀ (k - 1) -
        dkdvSomos4Seq v₀ (k + 1) * dkdvSomos4Seq v₀ (k + 1) -
        dkdvSomos4Seq v₀ (k + 2) * dkdvSomos4Seq v₀ k = 0 := by
  have h1 : somos4Vec v₀ k = somos4Step (somos4Vec v₀ (k - 1)) := by
    simpa using somos4Vec_succ hv (k - 1)
  have h2 : somos4Vec v₀ (k + 1) = somos4Step (somos4Vec v₀ k) := somos4Vec_succ hv k
  have h3 : somos4Vec v₀ (k + 2) = somos4Step (somos4Vec v₀ (k + 1)) := by
    have e : k + 2 = (k + 1) + 1 := by ring
    rw [e]
    exact somos4Vec_succ hv (k + 1)
  have h4 : somos4Vec v₀ (k + 3) = somos4Step (somos4Vec v₀ (k + 2)) := by
    have e : k + 3 = (k + 2) + 1 := by ring
    rw [e]
    exact somos4Vec_succ hv (k + 2)
  have hs0 : dkdvSomos4Seq v₀ k = (somos4Vec v₀ (k - 1)).2.1 := by rw [dkdvSomos4Seq, h1]; rfl
  have hs1 : dkdvSomos4Seq v₀ (k + 1) = (somos4Vec v₀ (k - 1)).2.2.1 := by
    rw [dkdvSomos4Seq, h2, h1]; rfl
  have hs2 : dkdvSomos4Seq v₀ (k + 2) = (somos4Vec v₀ (k - 1)).2.2.2 := by
    rw [dkdvSomos4Seq, h3, h2, h1]; rfl
  have hs3 : dkdvSomos4Seq v₀ (k + 3) =
      ((somos4Vec v₀ (k - 1)).2.2.2 * (somos4Vec v₀ (k - 1)).2.1 +
        (somos4Vec v₀ (k - 1)).2.2.1 ^ 2) / (somos4Vec v₀ (k - 1)).1 := by
    rw [dkdvSomos4Seq, h4, h3, h2, h1]; rfl
  have hm1 : (somos4Vec v₀ (k - 1)).1 ≠ 0 := ne_of_gt (dkdvSomos4Seq_pos hv (k - 1))
  rw [hs0, hs1, hs2, hs3]
  change (((somos4Vec v₀ (k - 1)).2.2.2 * (somos4Vec v₀ (k - 1)).2.1 +
      (somos4Vec v₀ (k - 1)).2.2.1 ^ 2) / (somos4Vec v₀ (k - 1)).1) *
      (somos4Vec v₀ (k - 1)).1 -
      (somos4Vec v₀ (k - 1)).2.2.1 * (somos4Vec v₀ (k - 1)).2.2.1 -
      (somos4Vec v₀ (k - 1)).2.2.2 * (somos4Vec v₀ (k - 1)).2.1 = 0
  rw [div_mul_cancel₀ _ hm1]
  ring

private theorem aeval_diffEqIdeal2D_discreteKdV_eq_zero {v₀ : ℚ × ℚ × ℚ × ℚ}
    (hv : somos4Pos v₀) {f : MvPolynomial (ℤ × ℤ) ℚ}
    (hf : f ∈ diffEqIdeal2D ℚ discreteKdVSystem) :
    MvPolynomial.aeval (fun u : ℤ × ℤ ↦ dkdvSomos4Seq v₀ (u.1 + 2 * u.2)) f = 0 := by
  let σ : ℤ × ℤ → ℚ := fun u ↦ dkdvSomos4Seq v₀ (u.1 + 2 * u.2)
  have hle : diffEqIdeal2D ℚ discreteKdVSystem ≤ RingHom.ker (MvPolynomial.aeval σ) := by
    rw [diffEqIdeal2D_def, Ideal.span_le]
    rintro _ ⟨_, dl, dn, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, discreteKdVSystem_apply, shift2DAlgEquiv_discreteKdVEq]
    simp only [map_sub, map_mul, MvPolynomial.aeval_X, σ]
    have e1 : dl + 1 + 2 * (dn + 1) = (dl + 2 * dn) + 3 := by ring
    have e2 : dl - 1 + 2 * dn = (dl + 2 * dn) - 1 := by ring
    have e3 : dl + 1 + 2 * dn = (dl + 2 * dn) + 1 := by ring
    have e4 : dl - 1 + 2 * (dn + 1) = (dl + 2 * dn) + 1 := by ring
    have e5 : dl + 2 * (dn + 1) = (dl + 2 * dn) + 2 := by ring
    rw [e1, e2, e3, e4, e5]
    exact dkdvSomos4Seq_recurrence hv (dl + 2 * dn)
  exact RingHom.mem_ker.mp (hle hf)

private theorem bracket_discreteKdVEq_X (p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ) (x : ℤ × ℤ) :
    logCanonicalBracket ℚ (ℤ × ℤ) p discreteKdVEq (MvPolynomial.X x) =
      (MvPolynomial.C (p (1, 1) x + p (-1, 0) x) *
          (MvPolynomial.X (1, 1) * MvPolynomial.X (-1, 0)) -
        MvPolynomial.C (p (1, 0) x + p (-1, 1) x) *
          (MvPolynomial.X (1, 0) * MvPolynomial.X (-1, 1)) -
        MvPolynomial.C (p (0, 1) x + p (0, 0) x) *
          (MvPolynomial.X (0, 1) * MvPolynomial.X (0, 0))) *
        MvPolynomial.X x := by
  rw [discreteKdVEq_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    logCanonicalBracket_mul_left, logCanonicalBracket_mul_left, logCanonicalBracket_mul_left,
    logCanonicalBracket_X_X, logCanonicalBracket_X_X, logCanonicalBracket_X_X,
    logCanonicalBracket_X_X, logCanonicalBracket_X_X, logCanonicalBracket_X_X]
  simp only [map_add]
  ring

private theorem isHamiltonianStructure2D_discreteKdV_coeff_eq {p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ}
    (hH : IsHamiltonianStructure2D ℚ discreteKdVSystem (logCanonicalBracket ℚ (ℤ × ℤ) p))
    (x : ℤ × ℤ) :
    p (1, 1) x + p (-1, 0) x = p (1, 0) x + p (-1, 1) x ∧
      p (1, 0) x + p (-1, 1) x = p (0, 1) x + p (0, 0) x := by
  rw [isHamiltonianStructure2D_def] at hH
  have hmem : logCanonicalBracket ℚ (ℤ × ℤ) p discreteKdVEq (MvPolynomial.X x) ∈
      diffEqIdeal2D ℚ discreteKdVSystem := by
    have h := (isHamiltonianStructure2D_iff_generators discreteKdVSystem hH.1 hH.2.1).mp
      ((isHamiltonianStructure2D_def _ _ _).mpr hH) () x
    simpa only [discreteKdVSystem_apply] using h
  have hv1 : somos4Pos (1, 1, 1, 1) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hv2 : somos4Pos (1, 1, 2, 1) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hev1 := aeval_diffEqIdeal2D_discreteKdV_eq_zero hv1 hmem
  have hev2 := aeval_diffEqIdeal2D_discreteKdV_eq_zero hv2 hmem
  rw [bracket_discreteKdVEq_X] at hev1 hev2
  simp only [map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at hev1 hev2
  have hnz1 : dkdvSomos4Seq (1, 1, 1, 1) (x.1 + 2 * x.2) ≠ 0 :=
    ne_of_gt (dkdvSomos4Seq_pos hv1 _)
  have hnz2 : dkdvSomos4Seq (1, 1, 2, 1) (x.1 + 2 * x.2) ≠ 0 :=
    ne_of_gt (dkdvSomos4Seq_pos hv2 _)
  have hfac1 := mul_eq_zero.mp hev1 |>.resolve_right hnz1
  have hfac2 := mul_eq_zero.mp hev2 |>.resolve_right hnz2
  have s10 : dkdvSomos4Seq (1, 1, 1, 1) 0 = 1 := rfl
  have s11 : dkdvSomos4Seq (1, 1, 1, 1) 1 = 1 := rfl
  have s12 : dkdvSomos4Seq (1, 1, 1, 1) 2 = 1 := rfl
  have s13 : dkdvSomos4Seq (1, 1, 1, 1) 3 = 1 := rfl
  have s1m1 : dkdvSomos4Seq (1, 1, 1, 1) (-1) = 2 := by
    change (somos4Back (1, 1, 1, 1)).1 = 2; norm_num [somos4Back]
  have s20 : dkdvSomos4Seq (1, 1, 2, 1) 0 = 1 := rfl
  have s21 : dkdvSomos4Seq (1, 1, 2, 1) 1 = 1 := rfl
  have s22 : dkdvSomos4Seq (1, 1, 2, 1) 2 = 2 := rfl
  have s23 : dkdvSomos4Seq (1, 1, 2, 1) 3 = 1 := rfl
  have s2m1 : dkdvSomos4Seq (1, 1, 2, 1) (-1) = 3 := by
    change (somos4Back (1, 1, 2, 1)).1 = 3; norm_num [somos4Back]
  change (p (1, 1) x + p (-1, 0) x) * (dkdvSomos4Seq (1, 1, 1, 1) (1 + 2 * 1) *
      dkdvSomos4Seq (1, 1, 1, 1) (-1 + 2 * 0)) -
      (p (1, 0) x + p (-1, 1) x) * (dkdvSomos4Seq (1, 1, 1, 1) (1 + 2 * 0) *
        dkdvSomos4Seq (1, 1, 1, 1) (-1 + 2 * 1)) -
      (p (0, 1) x + p (0, 0) x) * (dkdvSomos4Seq (1, 1, 1, 1) (0 + 2 * 1) *
        dkdvSomos4Seq (1, 1, 1, 1) (0 + 2 * 0)) = 0 at hfac1
  change (p (1, 1) x + p (-1, 0) x) * (dkdvSomos4Seq (1, 1, 2, 1) (1 + 2 * 1) *
      dkdvSomos4Seq (1, 1, 2, 1) (-1 + 2 * 0)) -
      (p (1, 0) x + p (-1, 1) x) * (dkdvSomos4Seq (1, 1, 2, 1) (1 + 2 * 0) *
        dkdvSomos4Seq (1, 1, 2, 1) (-1 + 2 * 1)) -
      (p (0, 1) x + p (0, 0) x) * (dkdvSomos4Seq (1, 1, 2, 1) (0 + 2 * 1) *
        dkdvSomos4Seq (1, 1, 2, 1) (0 + 2 * 0)) = 0 at hfac2
  norm_num [s10, s11, s12, s13, s1m1] at hfac1
  norm_num [s20, s21, s22, s23, s2m1] at hfac2
  exact ⟨by linarith, by linarith⟩

private theorem logCanonical_skew_of_isPoissonBracket {p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ}
    (hB : (logCanonicalBracket ℚ (ℤ × ℤ) p).IsPoissonBracket) :
    (∀ u : ℤ × ℤ, p u u = 0) ∧ (∀ u v : ℤ × ℤ, p u v = -p v u) := by
  have hskew : ∀ u v : ℤ × ℤ, p u v = -p v u := by
    intro u v
    have h := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (hB.skew (MvPolynomial.X u) (MvPolynomial.X v))
    simpa [logCanonicalBracket_X_X] using h
  refine ⟨fun u ↦ ?_, hskew⟩
  have h := hskew u u
  linarith

private theorem logCanonical_trans_of_isTranslationInvariant {p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ}
    (hT : IsTranslationInvariantBracket2D ℚ (logCanonicalBracket ℚ (ℤ × ℤ) p))
    (dl dn : ℤ) (u v : ℤ × ℤ) :
    p (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) = p u v := by
  rw [isTranslationInvariantBracket2D_def] at hT
  have h := hT dl dn (MvPolynomial.X u) (MvPolynomial.X v)
  rw [shift2DAlgEquiv_X, shift2DAlgEquiv_X,
    logCanonicalBracket_X_X, logCanonicalBracket_X_X, map_mul, map_mul,
    shift2DAlgEquiv_C, shift2DAlgEquiv_X, shift2DAlgEquiv_X] at h
  have h' := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℚ)) h
  simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] using h'

end Somos4Evaluation

section CompatibilityRelations

/-- Compatibility relations (`\label{equ:relation}`) satisfied by the pulled-back log-canonical
Poisson matrix $p_{i,j}$ along Okubo's first discrete KdV quiver `quiver:dkdv1`. -/
def SatisfiesKdVRelations (p : ℤ → ℤ → ℚ) : Prop :=
  (∀ i j : ℤ, i % 3 = 1 ∨ i % 3 = 2 →
    p i (3 * j + 1) + p i (3 * j - 1) - p i (3 * j) = p (i - 1) (3 * j - 1)) ∧
  (∀ i j : ℤ, i % 3 = 0 ∨ i % 3 = 1 →
    p i (3 * j + 1) + p i (3 * j + 3) - p i (3 * j + 2) = p (i + 1) (3 * j + 3)) ∧
  (∀ i j : ℤ, i % 3 ≠ 0 → j % 3 ≠ 0 → p i j = p (i - 1) (j - 1))

theorem satisfiesKdVRelations_def (p : ℤ → ℤ → ℚ) :
    SatisfiesKdVRelations p =
      ((∀ i j : ℤ, i % 3 = 1 ∨ i % 3 = 2 →
        p i (3 * j + 1) + p i (3 * j - 1) - p i (3 * j) = p (i - 1) (3 * j - 1)) ∧
      (∀ i j : ℤ, i % 3 = 0 ∨ i % 3 = 1 →
        p i (3 * j + 1) + p i (3 * j + 3) - p i (3 * j + 2) = p (i + 1) (3 * j + 3)) ∧
      (∀ i j : ℤ, i % 3 ≠ 0 → j % 3 ≠ 0 → p i j = p (i - 1) (j - 1))) := by rfl

/-- Any log-canonical Hamiltonian structure of `discreteKdVSystem` pulls back along
`dkdvToLattice` to a skew-symmetric matrix `p1D` satisfying `ZeroProductLeft p1D dkdvMatrix1`
(hence `\label{equ:inoue}` and `\label{equ:pb01}`–`\label{equ:pb02}`) together with
`SatisfiesKdVRelations p1D` (`\label{equ:relation}`). -/
theorem satisfiesKdVRelations_of_hamiltonian {p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ}
    (hH : IsHamiltonianStructure2D ℚ discreteKdVSystem (logCanonicalBracket ℚ (ℤ × ℤ) p)) :
    let p1D : ℤ → ℤ → ℚ := fun i j ↦ p (dkdvToLattice i) (dkdvToLattice j)
    (∀ i j : ℤ, p1D i j = -p1D j i) ∧
      ZeroProductLeft p1D dkdvMatrix1 ∧
      SatisfiesKdVRelations p1D := by
  have hH' := (isHamiltonianStructure2D_def _ _ _).mp hH
  have ⟨hdiag, hskew⟩ := logCanonical_skew_of_isPoissonBracket hH'.1
  have htrans := logCanonical_trans_of_isTranslationInvariant hH'.2.1
  have hrel (dl dn : ℤ) (u : ℤ × ℤ) :
      p (1 + dl, 1 + dn) u + p (-1 + dl, 0 + dn) u =
        p (1 + dl, 0 + dn) u + p (-1 + dl, 1 + dn) u ∧
      p (1 + dl, 0 + dn) u + p (-1 + dl, 1 + dn) u =
        p (0 + dl, 1 + dn) u + p (0 + dl, 0 + dn) u := by
    have h := isHamiltonianStructure2D_discreteKdV_coeff_eq hH (u.1 - dl, u.2 - dn)
    have ht (a b : ℤ) : p (a, b) (u.1 - dl, u.2 - dn) = p (a + dl, b + dn) u := by
      have := htrans dl dn (a, b) (u.1 - dl, u.2 - dn)
      have hu1 : u.1 - dl + dl = u.1 := by ring
      have hu2 : u.2 - dn + dn = u.2 := by ring
      simpa [hu1, hu2] using this.symm
    rw [ht 1 1, ht (-1) 0, ht 1 0, ht (-1) 1, ht 0 1, ht 0 0] at h
    exact h
  have hpb1 : ∀ i j : ℤ,
      p (dkdvToLattice i) (dkdvToLattice (3 * j + 1)) +
        p (dkdvToLattice i) (dkdvToLattice (3 * j - 1)) =
      p (dkdvToLattice i) (dkdvToLattice (3 * j + 2)) +
        p (dkdvToLattice i) (dkdvToLattice (3 * j - 2)) := by
    intro i j
    have h := (hrel (j + 1) (-j) (dkdvToLattice i)).2
    have l1 : (1 + (j + 1), 0 + -j) = dkdvToLattice (3 * j + 2) := by
      rw [dkdvToLattice_three_mul_add_two]; ext <;> dsimp <;> ring
    have l2 : (-1 + (j + 1), 1 + -j) = dkdvToLattice (3 * j - 2) := by
      have hm : 3 * j - 2 = 3 * (j - 1) + 1 := by ring
      rw [hm, dkdvToLattice_three_mul_add_one]; ext <;> dsimp <;> ring
    have l3 : (0 + (j + 1), 1 + -j) = dkdvToLattice (3 * j - 1) := by
      have hm : 3 * j - 1 = 3 * (j - 1) + 2 := by ring
      rw [hm, dkdvToLattice_three_mul_add_two]; ext <;> dsimp <;> ring
    have l4 : (0 + (j + 1), 0 + -j) = dkdvToLattice (3 * j + 1) := by
      rw [dkdvToLattice_three_mul_add_one]; ext <;> dsimp <;> ring
    rw [l1, l2, l3, l4] at h
    rw [hskew (dkdvToLattice i) _, hskew (dkdvToLattice i) _,
      hskew (dkdvToLattice i) _, hskew (dkdvToLattice i) _]
    linarith
  have hpb2 : ∀ i j : ℤ,
      p (dkdvToLattice i) (dkdvToLattice (3 * j + 1)) +
        p (dkdvToLattice i) (dkdvToLattice (3 * j + 3)) =
      p (dkdvToLattice i) (dkdvToLattice (3 * j)) +
        p (dkdvToLattice i) (dkdvToLattice (3 * j + 4)) := by
    intro i j
    have h := (hrel (j + 1) (-j - 1) (dkdvToLattice i)).2
    have l1 : (1 + (j + 1), 0 + (-j - 1)) = dkdvToLattice (3 * j + 4) := by
      have hp : 3 * j + 4 = 3 * (j + 1) + 1 := by ring
      rw [hp, dkdvToLattice_three_mul_add_one]; ext <;> dsimp <;> ring
    have l2 : (-1 + (j + 1), 1 + (-j - 1)) = dkdvToLattice (3 * j) := by
      rw [dkdvToLattice_three_mul]; ext <;> dsimp <;> ring
    have l3 : (0 + (j + 1), 1 + (-j - 1)) = dkdvToLattice (3 * j + 1) := by
      rw [dkdvToLattice_three_mul_add_one]; ext <;> dsimp <;> ring
    have l4 : (0 + (j + 1), 0 + (-j - 1)) = dkdvToLattice (3 * j + 3) := by
      have hp : 3 * j + 3 = 3 * (j + 1) := by ring
      rw [hp, dkdvToLattice_three_mul]; ext <;> dsimp <;> ring
    rw [l1, l2, l3, l4] at h
    rw [hskew (dkdvToLattice i) _, hskew (dkdvToLattice i) _,
      hskew (dkdvToLattice i) _, hskew (dkdvToLattice i) _]
    linarith
  refine ⟨fun i j ↦ hskew _ _, (equ_pb01_pb02_iff_zeroProduct _).mp ⟨hpb1, hpb2⟩,
    ⟨fun i j hi ↦ ?_, fun i j hi ↦ ?_, fun i j hi hj ↦ ?_⟩⟩
  · have h1 := (hrel (j + 1) (-j) (dkdvToLattice i)).1
    have h2 := (hrel (j + 1) (-j) (dkdvToLattice i)).2
    have l2 : (-1 + (j + 1), 0 + -j) = dkdvToLattice (3 * j) := by
      rw [dkdvToLattice_three_mul]; ext <;> dsimp <;> ring
    have l3 : (0 + (j + 1), 1 + -j) = dkdvToLattice (3 * j - 1) := by
      have hm : 3 * j - 1 = 3 * (j - 1) + 2 := by ring
      rw [hm, dkdvToLattice_three_mul_add_two]; ext <;> dsimp <;> ring
    have l4 : (0 + (j + 1), 0 + -j) = dkdvToLattice (3 * j + 1) := by
      rw [dkdvToLattice_three_mul_add_one]; ext <;> dsimp <;> ring
    have hi0 : i % 3 ≠ 0 := by omega
    have hs : p (1 + (j + 1), 1 + -j) (dkdvToLattice i) =
        p (dkdvToLattice (3 * j - 1)) (dkdvToLattice (i - 1)) := by
      have ht := htrans (-1) 0 (1 + (j + 1), 1 + -j) (dkdvToLattice i)
      have hlat : ((dkdvToLattice i).1 + -1, (dkdvToLattice i).2 + 0) =
          dkdvToLattice (i - 1) := by
        rw [dkdvToLattice_sub_one hi0]; ext <;> dsimp <;> ring
      rw [← l3, ← hlat]
      simpa using ht.symm
    rw [l2, hs] at h1
    rw [l3, l4] at h2
    dsimp
    rw [hskew (dkdvToLattice i) _, hskew (dkdvToLattice i) _,
      hskew (dkdvToLattice i) _, hskew (dkdvToLattice (i - 1)) _]
    linarith
  · have h1 := (hrel (j + 1) (-j - 1) (dkdvToLattice i)).1
    have h2 := (hrel (j + 1) (-j - 1) (dkdvToLattice i)).2
    have l1 : (1 + (j + 1), 1 + (-j - 1)) = dkdvToLattice (3 * j + 2) := by
      rw [dkdvToLattice_three_mul_add_two]; ext <;> dsimp <;> ring
    have l3 : (0 + (j + 1), 1 + (-j - 1)) = dkdvToLattice (3 * j + 1) := by
      rw [dkdvToLattice_three_mul_add_one]; ext <;> dsimp <;> ring
    have l4 : (0 + (j + 1), 0 + (-j - 1)) = dkdvToLattice (3 * j + 3) := by
      have hp : 3 * j + 3 = 3 * (j + 1) := by ring
      rw [hp, dkdvToLattice_three_mul]; ext <;> dsimp <;> ring
    have hi01 : i % 3 = 0 ∨ i % 3 = 1 := hi
    have hs : p (-1 + (j + 1), 0 + (-j - 1)) (dkdvToLattice i) =
        p (dkdvToLattice (3 * j + 3)) (dkdvToLattice (i + 1)) := by
      have ht := htrans 1 0 (-1 + (j + 1), 0 + (-j - 1)) (dkdvToLattice i)
      have hlat : ((dkdvToLattice i).1 + 1, (dkdvToLattice i).2 + 0) =
          dkdvToLattice (i + 1) := by
        rw [dkdvToLattice_add_one hi01]; ext <;> dsimp; ring
      rw [← l4, ← hlat]
      simpa using ht.symm
    rw [l1, hs] at h1
    rw [l3, l4] at h2
    dsimp
    rw [hskew (dkdvToLattice i) _, hskew (dkdvToLattice i) _,
      hskew (dkdvToLattice i) _, hskew (dkdvToLattice (i + 1)) _]
    linarith
  · have ht := htrans (-1) 0 (dkdvToLattice i) (dkdvToLattice j)
    have hi' : ((dkdvToLattice i).1 + -1, (dkdvToLattice i).2 + 0) = dkdvToLattice (i - 1) := by
      rw [dkdvToLattice_sub_one hi]; ext <;> dsimp <;> ring
    have hj' : ((dkdvToLattice j).1 + -1, (dkdvToLattice j).2 + 0) = dkdvToLattice (j - 1) := by
      rw [dkdvToLattice_sub_one hj]; ext <;> dsimp <;> ring
    rw [hi', hj'] at ht
    exact ht.symm

end CompatibilityRelations

section DiscreteKdVClassification

/-- Coefficient function of the log-canonical Hamiltonian Poisson bracket for the discrete KdV
equation (`\label{equ:poisson}`):
`p (l, n) (l', n') = q (n - n') + a₀ * (n' + l' - n - l)`. -/
def dkdvPoissonCoeff (a₀ : ℚ) (q : ℤ → ℚ) (u v : ℤ × ℤ) : ℚ :=
  q (u.2 - v.2) + a₀ * ((v.2 + v.1 - u.2 - u.1 : ℤ) : ℚ)

theorem dkdvPoissonCoeff_def (a₀ : ℚ) (q : ℤ → ℚ) (u v : ℤ × ℤ) :
    dkdvPoissonCoeff a₀ q u v = q (u.2 - v.2) + a₀ * ((v.2 + v.1 - u.2 - u.1 : ℤ) : ℚ) := by rfl

theorem dkdvPoissonCoeff_diag (a₀ : ℚ) {q : ℤ → ℚ} (hq : ∀ k : ℤ, q (-k) = -q k)
    (u : ℤ × ℤ) : dkdvPoissonCoeff a₀ q u u = 0 := by
  have hq0 : q 0 = 0 := by have h := hq 0; norm_num at h; linarith
  rw [dkdvPoissonCoeff_def]
  simp [hq0]

theorem dkdvPoissonCoeff_skew (a₀ : ℚ) {q : ℤ → ℚ} (hq : ∀ k : ℤ, q (-k) = -q k)
    (u v : ℤ × ℤ) : dkdvPoissonCoeff a₀ q u v = -dkdvPoissonCoeff a₀ q v u := by
  rw [dkdvPoissonCoeff_def, dkdvPoissonCoeff_def]
  have h1 : u.2 - v.2 = -(v.2 - u.2) := by ring
  rw [h1, hq]
  push_cast
  ring

theorem dkdvPoissonCoeff_trans (a₀ : ℚ) (q : ℤ → ℚ) (dl dn : ℤ) (u v : ℤ × ℤ) :
    dkdvPoissonCoeff a₀ q (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) =
      dkdvPoissonCoeff a₀ q u v := by
  rw [dkdvPoissonCoeff_def, dkdvPoissonCoeff_def]
  have h1 : u.2 + dn - (v.2 + dn) = u.2 - v.2 := by ring
  have h2 : v.2 + dn + (v.1 + dl) - (u.2 + dn) - (u.1 + dl) =
      v.2 + v.1 - u.2 - u.1 := by ring
  rw [h1, h2]

private theorem dkdv_diff_induction {d : ℤ → ℤ → ℚ}
    (h1 : ∀ l n : ℤ, d l n + d (l - 2) (n - 1) = d l (n - 1) + d (l - 2) n)
    (h2 : ∀ l n : ℤ, d l (n - 1) + d (l - 2) n = d (l - 1) n + d (l - 1) (n - 1))
    (hskew : ∀ l n : ℤ, d (-l) (-n) = -d l n)
    (hd0 : ∀ n : ℤ, d 0 n = 0) (hd10 : d 1 0 = 0) (l n : ℤ) : d l n = 0 := by
  have h2const : ∀ k : ℤ, d 2 k = d 2 0 := by
    intro k
    refine shift_const_of_step (f := d 2) (fun m ↦ ?_) k
    have hm := h1 2 (m + 1)
    have h0a := hd0 m
    have h0b := hd0 (m + 1)
    have h22 : (2 : ℤ) - 2 = 0 := by ring
    have hsub : (m + 1 : ℤ) - 1 = m := by ring
    rw [h22, hsub] at hm
    linarith
  have hd1_sym : ∀ k : ℤ, d 1 (k - 1) = d 1 (-k) := by
    intro k
    have hm := h2 1 k
    have h0a := hd0 k
    have h0b := hd0 (k - 1)
    have hm1 : (1 : ℤ) - 2 = -1 := by ring
    have hm2 : (1 : ℤ) - 1 = 0 := by ring
    rw [hm1, hm2] at hm
    have hs := hskew 1 (-k)
    have hnk : -(-k) = k := by ring
    rw [hnk] at hs
    linarith
  have hd1m1 : d 1 (-1) = 0 := by
    have h := hd1_sym 0
    norm_num at h
    linarith [hd10]
  have hd20 : d 2 0 = 0 := by
    have hm := h2 2 0
    have h2m1 := h2const (-1)
    have h00 := hd0 0
    norm_num at hm
    linarith
  have hd2 : ∀ k : ℤ, d 2 k = 0 := fun k ↦ (h2const k).trans hd20
  have hd1_step : ∀ k : ℤ, d 1 (k + 1) = -d 1 k := by
    intro k
    have hm := h2 2 (k + 1)
    have hs1 : (k + 1 : ℤ) - 1 = k := by ring
    have hs2 : (2 : ℤ) - 2 = 0 := by ring
    have hs3 : (2 : ℤ) - 1 = 1 := by ring
    rw [hs1, hs2, hs3] at hm
    linarith [hd2 k, hd0 (k + 1)]
  have hd1 : ∀ k : ℤ, d 1 k = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact hd10
    | succ m ih => rw [hd1_step m, ih, neg_zero]
    | pred m ih => have h := hd1_step (-m - 1); have hsub : (-m - 1 : ℤ) + 1 = -m := by ring
                   rw [hsub] at h; linarith [h, ih]
  have hnonneg : ∀ m : ℕ, ∀ k : ℤ, d (m : ℤ) k = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k
      rcases m with _ | _ | m
      · exact hd0 k
      · exact hd1 k
      · have hm := h2 (m + 2 : ℕ) (k + 1)
        have hstep1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have hstep2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
        have hsub : (k + 1 : ℤ) - 1 = k := by ring
        rw [hstep1, hstep2, hsub] at hm
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        linarith [ih1 (k + 1), ih1 k, ih0 (k + 1)]
  by_cases hl : 0 ≤ l
  · lift l to ℕ using hl
    exact hnonneg l n
  · have hneg : 0 ≤ -l := by omega
    lift -l to ℕ using hneg with m hm
    have hl' : l = -(m : ℤ) := by omega
    rw [hl']
    have hs := hskew (m : ℤ) (-n)
    have hnn : -(-n) = n := by ring
    rw [hnn] at hs
    linarith [hnonneg m (-n)]

/-- Theorem 4.2 (`\label{equ:poisson}`): a log-canonical bracket `logCanonicalBracket ℚ (ℤ × ℤ) p`
is a Hamiltonian structure of `discreteKdVSystem` if and only if `p = dkdvPoissonCoeff a₀ q` for
some `a₀ : ℚ` and `q : ℤ → ℚ` satisfying `q (-k) = -q k`. -/
theorem isHamiltonianStructure2D_discreteKdV_iff (p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ) :
    IsHamiltonianStructure2D ℚ discreteKdVSystem (logCanonicalBracket ℚ (ℤ × ℤ) p) ↔
      ∃ (a₀ : ℚ) (q : ℤ → ℚ), (∀ k : ℤ, q (-k) = -q k) ∧ p = dkdvPoissonCoeff a₀ q := by
  constructor
  · intro hH
    have hH' := (isHamiltonianStructure2D_def _ _ _).mp hH
    have ⟨hdiag, hskew⟩ := logCanonical_skew_of_isPoissonBracket hH'.1
    have htrans := logCanonical_trans_of_isTranslationInvariant hH'.2.1
    let w : ℤ × ℤ → ℚ := fun u ↦ p (0, 0) u
    have hw_skew : ∀ l n : ℤ, w (-l, -n) = -w (l, n) := by
      intro l n
      have ht := htrans l n (0, 0) (-l, -n)
      simp only [zero_add, neg_add_cancel] at ht
      change p (0, 0) (-l, -n) = -p (0, 0) (l, n)
      rw [← ht, hskew (l, n) (0, 0)]
    have hw_eq : ∀ l n : ℤ,
        w (l, n) + w (l - 2, n - 1) = w (l, n - 1) + w (l - 2, n) ∧
        w (l, n - 1) + w (l - 2, n) = w (l - 1, n) + w (l - 1, n - 1) := by
      intro l n
      have hc := isHamiltonianStructure2D_discreteKdV_coeff_eq hH (1 - l, 1 - n)
      have hs (a b : ℤ) : p (a, b) (1 - l, 1 - n) = -w (a + l - 1, b + n - 1) := by
        have ht := htrans (-a) (-b) (a, b) (1 - l, 1 - n)
        have h1 : a + -a = 0 := by ring
        have h2 : b + -b = 0 := by ring
        have h3 : 1 - l + -a = -(a + l - 1) := by ring
        have h4 : 1 - n + -b = -(b + n - 1) := by ring
        rw [h1, h2, h3, h4] at ht
        change p (a, b) (1 - l, 1 - n) = -p (0, 0) (a + l - 1, b + n - 1)
        rw [← ht, ← hw_skew (a + l - 1) (b + n - 1)]
      rw [hs 1 1, hs (-1) 0, hs 1 0, hs (-1) 1, hs 0 1, hs 0 0] at hc
      have e1 : (1 + l - 1, 1 + n - 1) = (l, n) := by ext <;> ring
      have e2 : (-1 + l - 1, 0 + n - 1) = (l - 2, n - 1) := by ext <;> ring
      have e3 : (1 + l - 1, 0 + n - 1) = (l, n - 1) := by ext <;> ring
      have e4 : (-1 + l - 1, 1 + n - 1) = (l - 2, n) := by ext <;> ring
      have e5 : (0 + l - 1, 1 + n - 1) = (l - 1, n) := by ext <;> ring
      have e6 : (0 + l - 1, 0 + n - 1) = (l - 1, n - 1) := by ext <;> ring
      rw [e1, e2, e3, e4, e5, e6] at hc
      exact ⟨by linarith, by linarith⟩
    let a₀ : ℚ := w (1, 0)
    let q : ℤ → ℚ := fun k ↦ w (0, -k) + a₀ * (k : ℚ)
    have hq : ∀ k : ℤ, q (-k) = -q k := by
      intro k
      dsimp [q]
      rw [neg_neg]
      have hs0 := hw_skew 0 (-k)
      simp only [neg_zero, neg_neg] at hs0
      linarith
    refine ⟨a₀, q, hq, ?_⟩
    let d : ℤ → ℤ → ℚ := fun l n ↦ w (l, n) - (w (0, n) + a₀ * (l : ℚ))
    have hd_all : ∀ l n : ℤ, d l n = 0 := by
      refine dkdv_diff_induction (d := d) ?_ ?_ ?_ ?_ ?_
      · intro l n
        dsimp [d]
        push_cast
        linarith [(hw_eq l n).1]
      · intro l n
        dsimp [d]
        push_cast
        linarith [(hw_eq l n).2]
      · intro l n
        dsimp [d]
        have hs0 := hw_skew 0 (-n)
        simp only [neg_zero, neg_neg] at hs0
        linarith [hw_skew l n]
      · intro n; dsimp [d]; simp
      · dsimp [d, a₀]; simp [w, hdiag (0, 0)]
    ext u v
    have hpt : p u v = w (v.1 - u.1, v.2 - u.2) := by
      have ht := htrans (-u.1) (-u.2) u v
      have h1 : (u.1 + -u.1, u.2 + -u.2) = (0, 0) := by ext <;> ring
      have h2 : (v.1 + -u.1, v.2 + -u.2) = (v.1 - u.1, v.2 - u.2) := by ext <;> ring
      rw [h1, h2] at ht
      exact ht.symm
    have hd_uv := hd_all (v.1 - u.1) (v.2 - u.2)
    dsimp [d] at hd_uv
    rw [hpt, dkdvPoissonCoeff_def]
    dsimp [q]
    have hs : -(u.2 - v.2) = v.2 - u.2 := by ring
    rw [hs]
    push_cast at hd_uv ⊢
    linarith
  · rintro ⟨a₀, q, hq, rfl⟩
    have hB : (logCanonicalBracket ℚ (ℤ × ℤ) (dkdvPoissonCoeff a₀ q)).IsPoissonBracket :=
      isPoissonBracket_logCanonicalBracket _ (dkdvPoissonCoeff_diag a₀ hq)
        (dkdvPoissonCoeff_skew a₀ hq)
    have hT : IsTranslationInvariantBracket2D ℚ
        (logCanonicalBracket ℚ (ℤ × ℤ) (dkdvPoissonCoeff a₀ q)) :=
      isTranslationInvariantBracket2D_logCanonicalBracket _ (dkdvPoissonCoeff_trans a₀ q)
    rw [isHamiltonianStructure2D_iff_generators discreteKdVSystem hB hT]
    intro _ x
    rw [discreteKdVSystem_apply, bracket_discreteKdVEq_X]
    have hc1 : dkdvPoissonCoeff a₀ q (1, 1) x + dkdvPoissonCoeff a₀ q (-1, 0) x =
        q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ) := by
      simp only [dkdvPoissonCoeff_def]
      have h0 : (0 : ℤ) - x.2 = -x.2 := by ring
      rw [h0]
      push_cast
      ring
    have hc2 : dkdvPoissonCoeff a₀ q (1, 0) x + dkdvPoissonCoeff a₀ q (-1, 1) x =
        q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ) := by
      simp only [dkdvPoissonCoeff_def]
      have h0 : (0 : ℤ) - x.2 = -x.2 := by ring
      rw [h0]
      push_cast
      ring
    have hc3 : dkdvPoissonCoeff a₀ q (0, 1) x + dkdvPoissonCoeff a₀ q (0, 0) x =
        q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ) := by
      simp only [dkdvPoissonCoeff_def]
      have h0 : (0 : ℤ) - x.2 = -x.2 := by ring
      rw [h0]
      push_cast
      ring
    rw [hc1, hc2, hc3]
    have hfac :
        (MvPolynomial.C (q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ)) *
            (MvPolynomial.X (1, 1) * MvPolynomial.X (-1, 0)) -
          MvPolynomial.C (q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ)) *
            (MvPolynomial.X (1, 0) * MvPolynomial.X (-1, 1)) -
          MvPolynomial.C (q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ)) *
            (MvPolynomial.X (0, 1) * MvPolynomial.X (0, 0))) * MvPolynomial.X x =
          (MvPolynomial.C (q (1 - x.2) + q (-x.2) + a₀ * ((2 * x.2 + 2 * x.1 - 1 : ℤ) : ℚ)) *
            MvPolynomial.X x) * discreteKdVEq := by
      rw [discreteKdVEq_def]
      ring
    rw [hfac]
    have hmem : discreteKdVEq ∈ diffEqIdeal2D ℚ discreteKdVSystem := by
      simpa only [discreteKdVSystem_apply] using mem_diffEqIdeal2D_self ℚ discreteKdVSystem ()
    exact (diffEqIdeal2D ℚ discreteKdVSystem).mul_mem_left _ hmem

/-- Bihamiltonian structure of the discrete KdV equation (`Theorem 4.2`): any pair of Poisson
brackets from the family `dkdvPoissonCoeff` forms a bihamiltonian structure of `discreteKdVSystem`.
-/
theorem isBihamiltonianStructure2D_discreteKdV (a₀₁ a₀₂ : ℚ) (q₁ q₂ : ℤ → ℚ)
    (hq₁ : ∀ k : ℤ, q₁ (-k) = -q₁ k) (hq₂ : ∀ k : ℤ, q₂ (-k) = -q₂ k) :
    IsBihamiltonianStructure2D ℚ discreteKdVSystem
      (logCanonicalBracket ℚ (ℤ × ℤ) (dkdvPoissonCoeff a₀₁ q₁))
      (logCanonicalBracket ℚ (ℤ × ℤ) (dkdvPoissonCoeff a₀₂ q₂)) :=
  isBihamiltonianStructure2D_logCanonical
    (dkdvPoissonCoeff_diag a₀₁ hq₁) (dkdvPoissonCoeff_skew a₀₁ hq₁)
    (dkdvPoissonCoeff_diag a₀₂ hq₂) (dkdvPoissonCoeff_skew a₀₂ hq₂)
    ((isHamiltonianStructure2D_discreteKdV_iff _).mpr ⟨a₀₁, q₁, hq₁, rfl⟩)
    ((isHamiltonianStructure2D_discreteKdV_iff _).mpr ⟨a₀₂, q₂, hq₂, rfl⟩)

/-- Explicit nontrivial bihamiltonian witness on `discreteKdVSystem` generated by `a₀` and `q(k)=k`.
-/
theorem isBihamiltonianStructure2D_discreteKdV_nontrivial_witness :
    let B₁ := logCanonicalBracket ℚ (ℤ × ℤ) (dkdvPoissonCoeff 1 (fun _ ↦ 0))
    let B₂ := logCanonicalBracket ℚ (ℤ × ℤ) (dkdvPoissonCoeff 0 (fun k ↦ (k : ℚ)))
    IsBihamiltonianStructure2D ℚ discreteKdVSystem B₁ B₂ ∧
      B₁ (MvPolynomial.X (0, 0)) (MvPolynomial.X (1, 0)) =
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) ∧
      B₂ (MvPolynomial.X (0, 0)) (MvPolynomial.X (0, 1)) =
        -MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) := by
  refine ⟨isBihamiltonianStructure2D_discreteKdV 1 0 (fun _ ↦ 0) (fun k ↦ (k : ℚ))
    (fun _ ↦ by ring) (fun k ↦ by push_cast; ring), ?_, ?_⟩
  · simp [logCanonicalBracket_X_X, dkdvPoissonCoeff_def]
  · simp [logCanonicalBracket_X_X, dkdvPoissonCoeff_def]

end DiscreteKdVClassification

section RemarksAndCounterexample

/-- Remark (`main2.tex:863-870`): shifting `q k ↦ q k - a₀ * k` simplifies `dkdvPoissonCoeff` to
`q' (n - n') + a₀ * (l' - l)`. -/
theorem dkdvPoissonCoeff_simplified (a₀ : ℚ) (q : ℤ → ℚ) (l n l' n' : ℤ) :
    dkdvPoissonCoeff a₀ q (l, n) (l', n') =
      (q (n - n') - a₀ * ((n - n' : ℤ) : ℚ)) + a₀ * ((l' - l : ℤ) : ℚ) := by
  rw [dkdvPoissonCoeff_def]
  push_cast
  ring

/-- Simplified classification (`main2.tex:863-870`): `logCanonicalBracket ℚ (ℤ × ℤ) p` is a
Hamiltonian structure of `discreteKdVSystem` if and only if `p (l, n) (l', n')` has the form
`q' (n - n') + a₀ * (l' - l)` for `a₀ : ℚ` and an odd function `q' : ℤ → ℚ`. -/
theorem isHamiltonianStructure2D_discreteKdV_simplified_iff (p : (ℤ × ℤ) → (ℤ × ℤ) → ℚ) :
    IsHamiltonianStructure2D ℚ discreteKdVSystem (logCanonicalBracket ℚ (ℤ × ℤ) p) ↔
      ∃ (a₀ : ℚ) (q' : ℤ → ℚ), (∀ k : ℤ, q' (-k) = -q' k) ∧
        p = fun u v ↦ q' (u.2 - v.2) + a₀ * ((v.1 - u.1 : ℤ) : ℚ) := by
  rw [isHamiltonianStructure2D_discreteKdV_iff]
  constructor
  · rintro ⟨a₀, q, hq, rfl⟩
    refine ⟨a₀, fun k ↦ q k - a₀ * (k : ℚ), fun k ↦ ?_, ?_⟩
    · dsimp; rw [hq k]; ring
    · ext ⟨l, n⟩ ⟨l', n'⟩
      exact dkdvPoissonCoeff_simplified a₀ q l n l' n'
  · rintro ⟨a₀, q', hq', rfl⟩
    refine ⟨a₀, fun k ↦ q' k + a₀ * (k : ℚ), fun k ↦ ?_, ?_⟩
    · dsimp; rw [hq' k]; ring
    · ext ⟨l, n⟩ ⟨l', n'⟩
      rw [dkdvPoissonCoeff_simplified]
      ring

private theorem dkdvMatrix2_entry_periodic (i d : ℤ) :
    dkdvMatrix2 (i + d) i = dkdvMatrix2 (i % 4 + d) (i % 4) := by
  have hper : ∀ k a b : ℤ, dkdvMatrix2 (a + k * 4) (b + k * 4) = dkdvMatrix2 a b := by
    intro k a b
    simp only [dkdvMatrix2_apply]
    have ha : (a + k * 4) % 4 = a % 4 := by omega
    have hdiff : b + k * 4 - (a + k * 4) = b - a := by ring
    rw [ha, hdiff]
  have hi : i + d = (i % 4 + d) + (i / 4) * 4 := by
    have h := Int.emod_add_mul_ediv i 4
    rw [mul_comm] at h
    omega
  have hi' : i = (i % 4) + (i / 4) * 4 := by
    have h := Int.emod_add_mul_ediv i 4
    rw [mul_comm] at h
    omega
  have := hper (i / 4) (i % 4 + d) (i % 4)
  rwa [← hi, ← hi'] at this

private theorem dkdvMatrix2_entry_sub (i d : ℤ) :
    dkdvMatrix2 (i - d) i = dkdvMatrix2 (i % 4 - d) (i % 4) := by
  rw [sub_eq_add_neg, dkdvMatrix2_entry_periodic i (-d), ← sub_eq_add_neg]

/-- Quiver independence (`main2.tex:872`): pulling back `dkdvPoissonCoeff a₀ q` along the second
discrete KdV quiver `dkdv2ToLattice` also satisfies $P B_2 = O$ for `dkdvMatrix2`. -/
theorem zeroProductLeft_dkdvPoissonCoeff_dkdvMatrix2 (a₀ : ℚ) (q : ℤ → ℚ) :
    ZeroProductLeft
      (fun i j ↦ dkdvPoissonCoeff a₀ q (dkdv2ToLattice i) (dkdv2ToLattice j)) dkdvMatrix2 := by
  intro r c
  rw [sum_Icc_sub_three_add_three]
  have hq (j : ℤ) : dkdvPoissonCoeff a₀ q (dkdv2ToLattice r) (dkdv2ToLattice j) =
      q ((dkdv2ToLattice r).2 + j / 4) +
        a₀ * (((j / 4 + j % 4 - (dkdv2ToLattice r).2 - (dkdv2ToLattice r).1 : ℤ) : ℚ)) := by
    rw [dkdvPoissonCoeff_def, dkdv2ToLattice_def j]
    have h1 : (dkdv2ToLattice r).2 - -(j / 4) = (dkdv2ToLattice r).2 + j / 4 := by ring
    have h2 : -(j / 4) + (2 * (j / 4) + j % 4) - (dkdv2ToLattice r).2 - (dkdv2ToLattice r).1 =
        j / 4 + j % 4 - (dkdv2ToLattice r).2 - (dkdv2ToLattice r).1 := by ring
    rw [h1, h2]
  rw [dkdvMatrix2_entry_sub c 3, dkdvMatrix2_entry_sub c 2, dkdvMatrix2_entry_sub c 1,
    dkdvMatrix2_diag c, dkdvMatrix2_entry_periodic c 1, dkdvMatrix2_entry_periodic c 2,
    dkdvMatrix2_entry_periodic c 3]
  have hc_cases : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases hc_cases with hc | hc | hc | hc
  · simp only [hc, dkdvMatrix2_apply]
    have hm2' : (c - 2) / 4 = c / 4 - 1 ∧ (c - 2) % 4 = 2 := ⟨by omega, by omega⟩
    have hm1' : (c - 1) / 4 = c / 4 - 1 ∧ (c - 1) % 4 = 3 := ⟨by omega, by omega⟩
    have hp1' : (c + 1) / 4 = c / 4 ∧ (c + 1) % 4 = 1 := ⟨by omega, by omega⟩
    have hp2' : (c + 2) / 4 = c / 4 ∧ (c + 2) % 4 = 2 := ⟨by omega, by omega⟩
    norm_num
    rw [hq (c - 2), hq (c - 1), hq (c + 1), hq (c + 2),
      hm2'.1, hm2'.2, hm1'.1, hm1'.2, hp1'.1, hp1'.2, hp2'.1, hp2'.2]
    push_cast
    ring
  · simp only [hc, dkdvMatrix2_apply]
    have hm3' : (c - 3) / 4 = c / 4 - 1 ∧ (c - 3) % 4 = 2 := ⟨by omega, by omega⟩
    have hm2' : (c - 2) / 4 = c / 4 - 1 ∧ (c - 2) % 4 = 3 := ⟨by omega, by omega⟩
    have hm1' : (c - 1) / 4 = c / 4 ∧ (c - 1) % 4 = 0 := ⟨by omega, by omega⟩
    have hp1' : (c + 1) / 4 = c / 4 ∧ (c + 1) % 4 = 2 := ⟨by omega, by omega⟩
    have hp2' : (c + 2) / 4 = c / 4 ∧ (c + 2) % 4 = 3 := ⟨by omega, by omega⟩
    norm_num
    rw [hq (c - 3), hq (c - 2), hq (c - 1), hq (c + 1), hq (c + 2),
      hm3'.1, hm3'.2, hm2'.1, hm2'.2, hm1'.1, hm1'.2, hp1'.1, hp1'.2, hp2'.1, hp2'.2]
    push_cast
    ring
  · simp only [hc, dkdvMatrix2_apply]
    have hm2' : (c - 2) / 4 = c / 4 ∧ (c - 2) % 4 = 0 := ⟨by omega, by omega⟩
    have hm1' : (c - 1) / 4 = c / 4 ∧ (c - 1) % 4 = 1 := ⟨by omega, by omega⟩
    have hp1' : (c + 1) / 4 = c / 4 ∧ (c + 1) % 4 = 3 := ⟨by omega, by omega⟩
    have hp2' : (c + 2) / 4 = c / 4 + 1 ∧ (c + 2) % 4 = 0 := ⟨by omega, by omega⟩
    have hp3' : (c + 3) / 4 = c / 4 + 1 ∧ (c + 3) % 4 = 1 := ⟨by omega, by omega⟩
    norm_num
    rw [hq (c - 2), hq (c - 1), hq (c + 1), hq (c + 2), hq (c + 3),
      hm2'.1, hm2'.2, hm1'.1, hm1'.2, hp1'.1, hp1'.2, hp2'.1, hp2'.2, hp3'.1, hp3'.2]
    push_cast
    ring
  · simp only [hc, dkdvMatrix2_apply]
    have hm2' : (c - 2) / 4 = c / 4 ∧ (c - 2) % 4 = 1 := ⟨by omega, by omega⟩
    have hm1' : (c - 1) / 4 = c / 4 ∧ (c - 1) % 4 = 2 := ⟨by omega, by omega⟩
    have hp1' : (c + 1) / 4 = c / 4 + 1 ∧ (c + 1) % 4 = 0 := ⟨by omega, by omega⟩
    have hp2' : (c + 2) / 4 = c / 4 + 1 ∧ (c + 2) % 4 = 1 := ⟨by omega, by omega⟩
    norm_num
    rw [hq (c - 2), hq (c - 1), hq (c + 1), hq (c + 2),
      hm2'.1, hm2'.2, hm1'.1, hm1'.2, hp1'.1, hp1'.2, hp2'.1, hp2'.2]
    push_cast
    ring

/-- Standing-assumption counterexample showing why Theorem 4.2 restricts to log-canonical brackets
(`main2.tex:763`): the nonzero constant bracket with $\omega((l,n),(l',n')) = l - l'$ is a
translation-invariant Poisson bracket on `MvPolynomial (ℤ × ℤ) ℚ`, yet fails to preserve
`diffEqIdeal2D ℚ discreteKdVSystem`. -/
theorem not_isHamiltonianStructure2D_constBiderivation_discreteKdV :
    let ω : (ℤ × ℤ) → (ℤ × ℤ) → ℚ := fun u v ↦ (u.1 - v.1 : ℤ)
    let B : MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ]
        MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
      MvPolynomial.constBiderivation ω
    B.IsPoissonBracket ∧
      IsTranslationInvariantBracket2D ℚ B ∧
      ¬ IsHamiltonianStructure2D ℚ discreteKdVSystem B := by
  let ω : (ℤ × ℤ) → (ℤ × ℤ) → ℚ := fun u v ↦ (u.1 - v.1 : ℤ)
  let B : MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ]
      MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
    MvPolynomial.constBiderivation ω
  have hP : B.IsPoissonBracket :=
    MvPolynomial.isPoissonBracket_constBiderivation
      (fun u ↦ by dsimp [ω]; simp)
      (fun u v ↦ by dsimp [ω]; push_cast; ring)
  have hT : IsTranslationInvariantBracket2D ℚ B := by
    rw [isTranslationInvariantBracket2D_def]
    intro dl dn
    let e := shift2DAlgEquiv ℚ dl dn
    let B' : MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ]
        MvPolynomial (ℤ × ℤ) ℚ →ₗ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
      { toFun := fun f ↦
          { toFun := fun g ↦ e.symm (B (e f) (e g))
            map_add' := fun g₁ g₂ ↦ by simp only [map_add]
            map_smul' := fun c g ↦ by simp only [map_smul, RingHom.id_apply] }
        map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
          simp only [map_add, LinearMap.add_apply]; rfl
        map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]; rfl }
    have hB' : B' = B := by
      rw [show B = MvPolynomial.constBiderivation ω from rfl, MvPolynomial.constBiderivation_def]
      refine MvPolynomial.eq_polyBiderivation_of_biderivation (B := B')
        (fun u v ↦ MvPolynomial.C (ω u v)) ?_ ?_ ?_
      · intro f₁ f₂ g
        simp only [B', LinearMap.coe_mk, AddHom.coe_mk, map_mul, B,
          MvPolynomial.constBiderivation_def, MvPolynomial.polyBiderivation_mul_left,
          map_add, AlgEquiv.symm_apply_apply]
      · intro f g₁ g₂
        simp only [B', LinearMap.coe_mk, AddHom.coe_mk, map_mul, B,
          MvPolynomial.constBiderivation_def, MvPolynomial.polyBiderivation_mul_right,
          map_add, AlgEquiv.symm_apply_apply]
      · intro u v
        rcases u with ⟨l, n⟩
        rcases v with ⟨l', n'⟩
        change e.symm (B (e (MvPolynomial.X (l, n))) (e (MvPolynomial.X (l', n')))) =
          MvPolynomial.C (ω (l, n) (l', n'))
        simp only [e, shift2DAlgEquiv_X, B, MvPolynomial.constBiderivation_X_X,
          shift2DAlgEquiv_symm, shift2DAlgEquiv_C]
        congr 1
        dsimp [ω]
        push_cast
        ring
    intro f g
    have hfg := LinearMap.congr_fun (LinearMap.congr_fun hB' f) g
    have heq : e (B' f g) = e (B f g) := congrArg e hfg
    simpa only [B', LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply] using heq
  refine ⟨hP, hT, fun hH ↦ ?_⟩
  have hmem : B discreteKdVEq (MvPolynomial.X (0, 0)) ∈ diffEqIdeal2D ℚ discreteKdVSystem := by
    have h := (isHamiltonianStructure2D_iff_generators discreteKdVSystem hP hT).mp hH () (0, 0)
    simpa only [discreteKdVSystem_apply] using h
  let σ : ℤ × ℤ → ℚ := fun v ↦ if v = (1, 1) then 1 else 0
  have hker : diffEqIdeal2D ℚ discreteKdVSystem ≤ RingHom.ker (MvPolynomial.eval σ) := by
    rw [diffEqIdeal2D_def, Ideal.span_le]
    rintro _ ⟨_, dl, dn, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, discreteKdVSystem_apply, shift2DAlgEquiv_discreteKdVEq]
    simp only [map_sub, map_mul, MvPolynomial.eval_X, σ]
    have hterm (a b c d : ℤ) (hne : a ≠ c ∨ b ≠ d) :
        (if (a, b) = (1, 1) then (1 : ℚ) else 0) *
          (if (c, d) = (1, 1) then (1 : ℚ) else 0) = 0 := by
      split_ifs <;> simp_all
    rw [hterm (dl + 1) (dn + 1) (dl - 1) dn (Or.inl (by omega)),
      hterm (dl + 1) dn (dl - 1) (dn + 1) (Or.inl (by omega)),
      hterm dl (dn + 1) dl dn (Or.inr (by omega))]
    ring
  have heval0 : MvPolynomial.eval σ (B discreteKdVEq (MvPolynomial.X (0, 0))) = 0 :=
    RingHom.mem_ker.mp (hker hmem)
  have hcomp : B discreteKdVEq (MvPolynomial.X (0, 0)) =
      MvPolynomial.X (-1, 0) - MvPolynomial.X (1, 1) -
        MvPolynomial.X (-1, 1) + MvPolynomial.X (1, 0) := by
    dsimp [B]
    rw [discreteKdVEq_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      MvPolynomial.constBiderivation_def, MvPolynomial.polyBiderivation_mul_left,
      MvPolynomial.polyBiderivation_mul_left, MvPolynomial.polyBiderivation_mul_left,
      MvPolynomial.polyBiderivation_X_X, MvPolynomial.polyBiderivation_X_X,
      MvPolynomial.polyBiderivation_X_X, MvPolynomial.polyBiderivation_X_X,
      MvPolynomial.polyBiderivation_X_X, MvPolynomial.polyBiderivation_X_X]
    simp only [ω]
    norm_num
    ring
  rw [hcomp] at heval0
  simp only [map_sub, map_add, MvPolynomial.eval_X, σ] at heval0
  norm_num at heval0

end RemarksAndCounterexample

end Papers.arxiv_2404_02055
