module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Camps, Thomas Mach, Raf Vandebril,
   David S. Watkins, "The RQR algorithm", arXiv:2411.17671, https://arxiv.org/abs/2411.17671.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Core Transformations, Block Embeddings, and Constructive Eliminations

This module formalizes under standard Lean axioms the elementary `2 × 2` and embedded
`(n + 1) × (n + 1)` unitary core transformations, block embeddings (`liftTop`, `liftBot`),
row/column locality, non-overlapping commutation, single-bulge upper Hessenberg bounds, and
constructive `RCLike` coordinate elimination primitives underlying `DescendingCores` and the
RQR eigenvalue algorithm of Camps, Mach, Vandebril, and Watkins (`arXiv:2411.17671`).

## Main declarations

* `Papers.arxiv_2411_17671.coreBlock`, `Papers.arxiv_2411_17671.coreMatrix`,
  `Papers.arxiv_2411_17671.IsCoreAt`, `Papers.arxiv_2411_17671.activeBlock`: planar `2 × 2`
  core blocks `[[c, -star s], [s, star c]]`, embedded `(n + 1) × (n + 1)` core matrices acting on
  `{k.castSucc, k.succ}`, active-support predicate, fusion, conjugate transpose, determinant,
  unitary group membership, `SU(2)` characterization, locality, commutation, and upper Hessenberg
  preservation / single-bulge bounds.
* `Papers.arxiv_2411_17671.liftTop`, `Papers.arxiv_2411_17671.liftBot`: top and bottom matrix
  embeddings preserving multiplication, conjugate transpose, determinant, unitarity, and upper
  Hessenberg structure.
* `Papers.arxiv_2411_17671.hypotNorm`, `Papers.arxiv_2411_17671.elimLeftBottom`,
  `Papers.arxiv_2411_17671.elimLeftTop`, `Papers.arxiv_2411_17671.elimRightLeft`,
  `Papers.arxiv_2411_17671.elimRightRight`: constructive unitary core parameters over `RCLike`
  scalar fields for column and row coordinate annihilation.

## Source correspondence

* `rqr.tex`, Section 2:
  * Equation `(2.1)` and lines 185–201: `coreBlock`, `coreMatrix`, `IsCoreAt`, fusion, unitarity,
    and commutation of non-overlapping cores.
  * Lines 224–252, 285–363: constructive annihilation primitives (`hypotNorm`, `elimLeftBottom`,
    `elimLeftTop`, `elimRightLeft`, `elimRightRight`) and single-bulge locality bounds.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. Planar `2 × 2` core blocks (`coreBlock`) -/

section CoreBlockDef

variable {𝕜 : Type*} [Neg 𝕜] [Star 𝕜]

/-- Planar `2 × 2` core block `[[c, -star s], [s, star c]]`. When `s` is self-adjoint (for
instance real), the `(0, 1)` entry reduces to `-s`. -/
def coreBlock (c s : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![c, -star s], ![s, star c]]

/-- Definitional formula for `coreBlock`. -/
theorem coreBlock_def (c s : 𝕜) :
    coreBlock c s = Matrix.of ![![c, -star s], ![s, star c]] := rfl

/-- The `(0, 0)` entry of `coreBlock c s` equals `c`. -/
@[simp, grind =]
theorem coreBlock_apply_zero_zero (c s : 𝕜) : coreBlock c s 0 0 = c := rfl

/-- The `(0, 1)` entry of `coreBlock c s` equals `-star s`. -/
@[simp, grind =]
theorem coreBlock_apply_zero_one (c s : 𝕜) : coreBlock c s 0 1 = -star s := rfl

/-- The `(1, 0)` entry of `coreBlock c s` equals `s`. -/
@[simp, grind =]
theorem coreBlock_apply_one_zero (c s : 𝕜) : coreBlock c s 1 0 = s := rfl

/-- The `(1, 1)` entry of `coreBlock c s` equals `star c`. -/
@[simp, grind =]
theorem coreBlock_apply_one_one (c s : 𝕜) : coreBlock c s 1 1 = star c := rfl

/-- When `s` is self-adjoint (`star s = s`), the `(0, 1)` entry of `coreBlock c s` is `-s`. -/
theorem coreBlock_apply_zero_one_of_star_eq {c s : 𝕜} (hs : star s = s) :
    coreBlock c s 0 1 = -s := by
  simp [hs]

end CoreBlockDef

section CoreBlockAlg

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- At parameters `(1, 0)`, `coreBlock` is the `2 × 2` identity matrix. -/
@[simp, grind =]
theorem coreBlock_one_zero : coreBlock (1 : 𝕜) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreBlock]

/-- Conjugate transpose of `coreBlock`: `(coreBlock c s)ᴴ = coreBlock (star c) (-s)`. -/
@[simp, grind =]
theorem conjTranspose_coreBlock (c s : 𝕜) :
    (coreBlock c s)ᴴ = coreBlock (star c) (-s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreBlock]

/-- Multiplicative fusion of two `2 × 2` core blocks. -/
theorem coreBlock_mul_coreBlock (c₁ s₁ c₂ s₂ : 𝕜) :
    coreBlock c₁ s₁ * coreBlock c₂ s₂ =
      coreBlock (c₁ * c₂ - star s₁ * s₂) (s₁ * c₂ + star c₁ * s₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Determinant of `coreBlock c s`: `c * star c + s * star s`. -/
@[simp, grind =]
theorem det_coreBlock (c s : 𝕜) : (coreBlock c s).det = c * star c + s * star s := by
  rw [Matrix.det_fin_two]
  simp only [coreBlock_apply_zero_zero, coreBlock_apply_one_one, coreBlock_apply_zero_one,
    coreBlock_apply_one_zero]
  ring

/-- Norm-preservation identity for fused core parameters. -/
theorem core_unitary_mul {c₁ s₁ c₂ s₂ : 𝕜}
    (h₁ : c₁ * star c₁ + s₁ * star s₁ = 1) (h₂ : c₂ * star c₂ + s₂ * star s₂ = 1) :
    (c₁ * c₂ - star s₁ * s₂) * star (c₁ * c₂ - star s₁ * s₂) +
      (s₁ * c₂ + star c₁ * s₂) * star (s₁ * c₂ + star c₁ * s₂) = 1 := by
  calc
    (c₁ * c₂ - star s₁ * s₂) * star (c₁ * c₂ - star s₁ * s₂) +
        (s₁ * c₂ + star c₁ * s₂) * star (s₁ * c₂ + star c₁ * s₂)
      = (coreBlock (c₁ * c₂ - star s₁ * s₂) (s₁ * c₂ + star c₁ * s₂)).det :=
          (det_coreBlock _ _).symm
    _ = (coreBlock c₁ s₁ * coreBlock c₂ s₂).det := by rw [coreBlock_mul_coreBlock]
    _ = (coreBlock c₁ s₁).det * (coreBlock c₂ s₂).det := Matrix.det_mul _ _
    _ = 1 := by rw [det_coreBlock, det_coreBlock, h₁, h₂, mul_one]

/-- Left unitary cancellation `(coreBlock c s)ᴴ * coreBlock c s = 1` when
`c * star c + s * star s = 1`. -/
theorem conjTranspose_coreBlock_mul_self {c s : 𝕜} (h : c * star c + s * star s = 1) :
    (coreBlock c s)ᴴ * coreBlock c s = 1 := by
  rw [conjTranspose_coreBlock, coreBlock_mul_coreBlock]
  have hc : star c * c - star (-s) * s = 1 := by
    simpa [mul_comm, sub_neg_eq_add] using h
  have hs : -s * c + star (star c) * s = 0 := by
    simp [star_star]
    ring
  rw [hc, hs, coreBlock_one_zero]

/-- Right unitary cancellation `coreBlock c s * (coreBlock c s)ᴴ = 1` when
`c * star c + s * star s = 1`. -/
theorem coreBlock_mul_conjTranspose_self {c s : 𝕜} (h : c * star c + s * star s = 1) :
    coreBlock c s * (coreBlock c s)ᴴ = 1 := by
  rw [conjTranspose_coreBlock, coreBlock_mul_coreBlock]
  have hc : c * star c - star s * (-s) = 1 := by
    simpa [mul_neg, sub_neg_eq_add, mul_comm (star s) s] using h
  have hs : s * star c + star c * (-s) = 0 := by ring
  rw [hc, hs, coreBlock_one_zero]

/-- When `c * star c + s * star s = 1`, `coreBlock c s` lies in `Matrix.unitaryGroup (Fin 2) 𝕜`. -/
theorem coreBlock_mem_unitaryGroup {c s : 𝕜} (h : c * star c + s * star s = 1) :
    coreBlock c s ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact coreBlock_mul_conjTranspose_self h

/-- Every `2 × 2` unitary matrix of determinant `1` has the form `coreBlock (B 0 0) (B 1 0)` with
unit-norm parameters. -/
theorem eq_coreBlock_of_unitary_det_one {B : Matrix (Fin 2) (Fin 2) 𝕜}
    (hU : B ∈ Matrix.unitaryGroup (Fin 2) 𝕜) (hdet : B.det = 1) :
    B = coreBlock (B 0 0) (B 1 0) ∧ B 0 0 * star (B 0 0) + B 1 0 * star (B 1 0) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![B 1 1, -B 0 1], ![-B 1 0, B 0 0]]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (Matrix.det_fin_two B).symm.trans hdet
    · ring
    · ring
    · linear_combination (Matrix.det_fin_two B).symm.trans hdet
  have hBBstar : B * Bᴴ = 1 := by
    rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  have hBstar_eq : Bᴴ = A := by
    calc
      Bᴴ = (A * B) * Bᴴ := by rw [hAB, Matrix.one_mul]
      _ = A * (B * Bᴴ) := Matrix.mul_assoc A B Bᴴ
      _ = A := by rw [hBBstar, Matrix.mul_one]
  have h11 : B 1 1 = star (B 0 0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ star (M 1 1)) hBstar_eq
    simpa [A] using h
  have h01 : B 0 1 = -star (B 1 0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ -(M 0 1)) hBstar_eq
    simpa [A] using h.symm
  have hBeq : B = coreBlock (B 0 0) (B 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coreBlock, h01, h11]
  refine ⟨hBeq, ?_⟩
  rw [← det_coreBlock, ← hBeq, hdet]

end CoreBlockAlg

/-! ### 2. Embedded `(n + 1) × (n + 1)` core matrices (`coreMatrix`) and `IsCoreAt` -/

section CoreMatrixDef

variable {n : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] [Neg 𝕜] [Star 𝕜]

/-- Adjacent core transformation matrix in dimension `n + 1` acting as `coreBlock c s` on rows and
columns `{k.castSucc, k.succ}` and as the identity matrix elsewhere. -/
def coreMatrix (k : Fin n) (c s : 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    if i = k.castSucc then
      if j = k.castSucc then c else if j = k.succ then -star s else 0
    else if i = k.succ then
      if j = k.castSucc then s else if j = k.succ then star c else 0
    else if i = j then 1 else 0

/-- Definitional formula for `coreMatrix`. -/
theorem coreMatrix_def (k : Fin n) (c s : 𝕜) :
    coreMatrix k c s =
      Matrix.of fun i j ↦
        if i = k.castSucc then
          if j = k.castSucc then c else if j = k.succ then -star s else 0
        else if i = k.succ then
          if j = k.castSucc then s else if j = k.succ then star c else 0
        else if i = j then 1 else 0 := rfl

private lemma castSucc_ne_succ_local (k : Fin n) : k.castSucc ≠ k.succ :=
  Fin.castSucc_lt_succ.ne

/-- Entry `(k.castSucc, k.castSucc)` of `coreMatrix k c s` equals `c`. -/
@[simp, grind =]
theorem coreMatrix_apply_castSucc_castSucc (k : Fin n) (c s : 𝕜) :
    coreMatrix k c s k.castSucc k.castSucc = c := by
  simp [coreMatrix]

/-- Entry `(k.castSucc, k.succ)` of `coreMatrix k c s` equals `-star s`. -/
@[simp, grind =]
theorem coreMatrix_apply_castSucc_succ (k : Fin n) (c s : 𝕜) :
    coreMatrix k c s k.castSucc k.succ = -star s := by
  simp [coreMatrix, (castSucc_ne_succ_local k).symm]

/-- When `star s = s`, entry `(k.castSucc, k.succ)` of `coreMatrix k c s` equals `-s`. -/
theorem coreMatrix_apply_castSucc_succ_of_star_eq (k : Fin n) {c s : 𝕜} (hs : star s = s) :
    coreMatrix k c s k.castSucc k.succ = -s := by
  simp [hs]

/-- Entry `(k.succ, k.castSucc)` of `coreMatrix k c s` equals `s`. -/
@[simp, grind =]
theorem coreMatrix_apply_succ_castSucc (k : Fin n) (c s : 𝕜) :
    coreMatrix k c s k.succ k.castSucc = s := by
  simp [coreMatrix, (castSucc_ne_succ_local k).symm]

/-- Entry `(k.succ, k.succ)` of `coreMatrix k c s` equals `star c`. -/
@[simp, grind =]
theorem coreMatrix_apply_succ_succ (k : Fin n) (c s : 𝕜) :
    coreMatrix k c s k.succ k.succ = star c := by
  simp [coreMatrix, (castSucc_ne_succ_local k).symm]

/-- Outside active rows `{k.castSucc, k.succ}`, `coreMatrix k c s` agrees with `1`. -/
@[simp, grind =]
theorem coreMatrix_apply_of_ne_row {k : Fin n} {i : Fin (n + 1)}
    (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ) (c s : 𝕜) (j : Fin (n + 1)) :
    coreMatrix k c s i j = if i = j then 1 else 0 := by
  simp [coreMatrix, hi1, hi2]

/-- Outside active columns `{k.castSucc, k.succ}`, `coreMatrix k c s` agrees with `1`. -/
@[simp, grind =]
theorem coreMatrix_apply_of_ne_col {k : Fin n} {j : Fin (n + 1)}
    (hj1 : j ≠ k.castSucc) (hj2 : j ≠ k.succ) (c s : 𝕜) (i : Fin (n + 1)) :
    coreMatrix k c s i j = if i = j then 1 else 0 := by
  by_cases hi1 : i = k.castSucc
  · subst hi1; simp [coreMatrix, hj1, hj2, hj1.symm]
  · by_cases hi2 : i = k.succ
    · subst hi2; simp [coreMatrix, hi1, hj1, hj2, hj2.symm]
    · simp [coreMatrix, hi1, hi2]

/-- Outside the `2 × 2` principal block `{k.castSucc, k.succ}`, `coreMatrix k c s` agrees with the
identity matrix. -/
theorem coreMatrix_apply_of_ne {k : Fin n} {i j : Fin (n + 1)}
    (h : (i ≠ k.castSucc ∧ i ≠ k.succ) ∨ (j ≠ k.castSucc ∧ j ≠ k.succ)) (c s : 𝕜) :
    coreMatrix k c s i j = if i = j then 1 else 0 := by
  rcases h with ⟨hi1, hi2⟩ | ⟨hj1, hj2⟩
  · exact coreMatrix_apply_of_ne_row hi1 hi2 c s j
  · exact coreMatrix_apply_of_ne_col hj1 hj2 c s i

/-- On `Fin 2` (`n = 1`, `k = 0`), `coreMatrix 0 c s` coincides with `coreBlock c s`. -/
@[simp, grind =]
theorem coreMatrix_zero_fin_two (c s : 𝕜) :
    coreMatrix (0 : Fin 1) c s = coreBlock c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Predicate stating that `G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜` acts as the identity outside
the adjacent active block `{k.castSucc, k.succ}`. -/
def IsCoreAt {R : Type*} [Zero R] [One R] (k : Fin n)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  ∀ i j : Fin (n + 1),
    (i ≠ k.castSucc ∧ i ≠ k.succ) ∨ (j ≠ k.castSucc ∧ j ≠ k.succ) →
      G i j = if i = j then 1 else 0

/-- Definitional unfolding of `IsCoreAt`. -/
theorem isCoreAt_def {R : Type*} [Zero R] [One R] (k : Fin n)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsCoreAt k G ↔
      ∀ i j : Fin (n + 1),
        (i ≠ k.castSucc ∧ i ≠ k.succ) ∨ (j ≠ k.castSucc ∧ j ≠ k.succ) →
          G i j = if i = j then 1 else 0 := Iff.rfl

/-- Characterization of `IsCoreAt`. -/
@[simp, grind =]
theorem isCoreAt_iff {R : Type*} [Zero R] [One R] {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsCoreAt k G ↔
      ∀ i j : Fin (n + 1),
        (i ≠ k.castSucc ∧ i ≠ k.succ) ∨ (j ≠ k.castSucc ∧ j ≠ k.succ) →
          G i j = if i = j then 1 else 0 := Iff.rfl

/-- The identity matrix satisfies `IsCoreAt k` for every `k`. -/
theorem isCoreAt_one {R : Type*} [Zero R] [One R] (k : Fin n) :
    IsCoreAt k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
  fun _ _ _ ↦ Matrix.one_apply

/-- Every `coreMatrix k c s` satisfies `IsCoreAt k`. -/
theorem isCoreAt_coreMatrix (k : Fin n) (c s : 𝕜) : IsCoreAt k (coreMatrix k c s) :=
  fun _ _ h ↦ coreMatrix_apply_of_ne h c s

/-- Active `2 × 2` principal block of a matrix at `{k.castSucc, k.succ}`. -/
def activeBlock {R : Type*} (k : Fin n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![G k.castSucc k.castSucc, G k.castSucc k.succ],
    ![G k.succ k.castSucc, G k.succ k.succ]]

/-- Definitional formula for `activeBlock`. -/
theorem activeBlock_def {R : Type*} (k : Fin n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    activeBlock k G =
      Matrix.of ![![G k.castSucc k.castSucc, G k.castSucc k.succ],
        ![G k.succ k.castSucc, G k.succ k.succ]] := rfl

/-- The active `2 × 2` block of `coreMatrix k c s` is `coreBlock c s`. -/
@[simp, grind =]
theorem activeBlock_coreMatrix (k : Fin n) (c s : 𝕜) :
    activeBlock k (coreMatrix k c s) = coreBlock c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [activeBlock, coreBlock]

end CoreMatrixDef

/-! ### 3. Block embeddings (`liftTop`, `liftBot`), fusion, unitarity, locality, and Hessenberg -/

section BlockEmbeddingsDef

variable {m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]

/-- Embed an `m × m` matrix into `(m + 1) × (m + 1)` at rows and columns `Fin.succ`, placing `1`
at `(0, 0)`. -/
def liftTop (M : Matrix (Fin m) (Fin m) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

/-- Embed an `m × m` matrix into `(m + 1) × (m + 1)` at rows and columns `Fin.castSucc`, placing
`1` at `(Fin.last m, Fin.last m)`. -/
def liftBot (M : Matrix (Fin m) (Fin m) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ M i' j') j) i

@[simp, grind =] theorem liftTop_zero_zero (M : Matrix (Fin m) (Fin m) 𝕜) :
    liftTop M 0 0 = 1 := rfl
@[simp, grind =] theorem liftTop_zero_succ (M : Matrix (Fin m) (Fin m) 𝕜) (j : Fin m) :
    liftTop M 0 j.succ = 0 := rfl
@[simp, grind =] theorem liftTop_succ_zero (M : Matrix (Fin m) (Fin m) 𝕜) (i : Fin m) :
    liftTop M i.succ 0 = 0 := rfl
@[simp, grind =] theorem liftTop_succ_succ (M : Matrix (Fin m) (Fin m) 𝕜) (i j : Fin m) :
    liftTop M i.succ j.succ = M i j := rfl
@[simp, grind =] theorem liftBot_castSucc_castSucc (M : Matrix (Fin m) (Fin m) 𝕜) (i j : Fin m) :
    liftBot M i.castSucc j.castSucc = M i j := by simp [liftBot]
@[simp, grind =] theorem liftBot_castSucc_last (M : Matrix (Fin m) (Fin m) 𝕜) (i : Fin m) :
    liftBot M i.castSucc (Fin.last m) = 0 := by simp [liftBot]
@[simp, grind =] theorem liftBot_last_castSucc (M : Matrix (Fin m) (Fin m) 𝕜) (j : Fin m) :
    liftBot M (Fin.last m) j.castSucc = 0 := by simp [liftBot]
@[simp, grind =] theorem liftBot_last_last (M : Matrix (Fin m) (Fin m) 𝕜) :
    liftBot M (Fin.last m) (Fin.last m) = 1 := by simp [liftBot]

@[simp, grind =] theorem liftTop_one : liftTop (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

@[simp, grind =] theorem liftBot_one : liftBot (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']

theorem liftTop_injective : Function.Injective (liftTop (m := m) (𝕜 := 𝕜)) := by
  intro A B h; ext i j; simpa using congrFun (congrFun h i.succ) j.succ

theorem liftBot_injective : Function.Injective (liftBot (m := m) (𝕜 := 𝕜)) := by
  intro A B h; ext i j; simpa using congrFun (congrFun h i.castSucc) j.castSucc

/-- `liftTop` preserves upper Hessenberg structure. -/
theorem isUpperHessenberg_liftTop_iff {M : Matrix (Fin m) (Fin m) 𝕜} :
    (liftTop M).IsUpperHessenberg ↔ M.IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff, Matrix.isUpperHessenberg_fin_iff]
  constructor
  · intro h i j hij; simpa using h i.succ j.succ (by simpa using hij)
  · intro h i j hij; cases i using Fin.cases with
    | zero => simp at hij
    | succ i' => cases j using Fin.cases with
      | zero =>
        have hi' : i' ≠ ⟨0, i'.pos⟩ := fun heq ↦ by simp [heq] at hij
        exact liftTop_succ_zero M i'
      | succ j' => simpa using h i' j' (by simp at hij ⊢; omega)

/-- `liftBot` preserves upper Hessenberg structure. -/
theorem isUpperHessenberg_liftBot_iff {M : Matrix (Fin m) (Fin m) 𝕜} :
    (liftBot M).IsUpperHessenberg ↔ M.IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff, Matrix.isUpperHessenberg_fin_iff]
  constructor
  · intro h i j hij; simpa using h i.castSucc j.castSucc (by simpa using hij)
  · intro h i j hij; cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with | last => simp at hij | cast _ => simp
    | cast i' => cases j using Fin.lastCases with
      | last => exfalso; have := i'.isLt; simp at hij; omega
      | cast j' => simpa using h i' j' (by simp at hij ⊢; omega)

end BlockEmbeddingsDef

section BlockEmbeddingsCommRing

variable {m : ℕ} {𝕜 : Type*} [CommRing 𝕜]

theorem liftTop_mul (A B : Matrix (Fin m) (Fin m) 𝕜) :
    liftTop (A * B) = liftTop A * liftTop B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

theorem liftBot_mul (A B : Matrix (Fin m) (Fin m) 𝕜) :
    liftBot (A * B) = liftBot A * liftBot B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [Matrix.mul_apply]

@[simp, grind =] theorem det_liftTop (M : Matrix (Fin m) (Fin m) 𝕜) :
    (liftTop M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, liftTop_zero_zero, Fin.succAbove_zero,
    liftTop_zero_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; rfl

@[simp, grind =] theorem det_liftBot (M : Matrix (Fin m) (Fin m) 𝕜) :
    (liftBot M).det = M.det := by
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have hsum : ∑ j : Fin m, (-1) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
      liftBot M (Fin.last m) j.castSucc *
      ((liftBot M).submatrix (Fin.last m).succAbove j.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  have hsign : (-1 : 𝕜) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul]; simp [pow_mul]
  rw [hsum, zero_add, hsign, one_mul, liftBot_last_last, one_mul]
  congr 1; ext i j; simp [Fin.succAbove_last]

end BlockEmbeddingsCommRing

section BlockEmbeddingsStar

variable {m : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

@[simp, grind =] theorem conjTranspose_liftTop (M : Matrix (Fin m) (Fin m) 𝕜) :
    (liftTop M)ᴴ = liftTop Mᴴ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

@[simp, grind =] theorem conjTranspose_liftBot (M : Matrix (Fin m) (Fin m) 𝕜) :
    (liftBot M)ᴴ = liftBot Mᴴ := by
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

theorem liftTop_mem_unitaryGroup_iff {M : Matrix (Fin m) (Fin m) 𝕜} :
    liftTop M ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜 ↔ M ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
  simp only [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_liftTop,
    ← liftTop_mul, ← liftTop_one, liftTop_injective.eq_iff]

theorem liftBot_mem_unitaryGroup_iff {M : Matrix (Fin m) (Fin m) 𝕜} :
    liftBot M ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜 ↔ M ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
  simp only [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_liftBot,
    ← liftBot_mul, ← liftBot_one, liftBot_injective.eq_iff]

/-- Shifting a core matrix up by one index coincides with `liftTop`. -/
@[simp, grind =]
theorem liftTop_coreMatrix {n : ℕ} (k : Fin n) (c s : 𝕜) :
    liftTop (coreMatrix k c s) = coreMatrix k.succ c s := by
  ext i j
  have hk1 : (0 : Fin (n + 2)) ≠ k.succ.castSucc := by
    rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm
  have hk2 : (0 : Fin (n + 2)) ≠ k.succ.succ := (Fin.succ_ne_zero _).symm
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => rw [liftTop_zero_zero, coreMatrix_apply_of_ne_row hk1 hk2]; simp
    | succ j' =>
      rw [liftTop_zero_succ, coreMatrix_apply_of_ne_row hk1 hk2]
      simp [(Fin.succ_ne_zero j').symm]
  | succ i' => cases j using Fin.cases with
    | zero => rw [liftTop_succ_zero, coreMatrix_apply_of_ne_col hk1 hk2]; simp [Fin.succ_ne_zero i']
    | succ j' =>
      rw [liftTop_succ_succ]
      simp only [coreMatrix, Matrix.of_apply, ← Fin.succ_castSucc, Fin.succ_inj]

/-- Embedding a core matrix via `Fin.castSucc` coincides with `liftBot`. -/
@[simp, grind =]
theorem liftBot_coreMatrix {n : ℕ} (k : Fin n) (c s : 𝕜) :
    liftBot (coreMatrix k c s) = coreMatrix k.castSucc c s := by
  ext i j
  have h1 : Fin.last (n + 1) ≠ k.castSucc.castSucc := (Fin.castSucc_lt_last _).ne'
  have h2 : Fin.last (n + 1) ≠ k.castSucc.succ := by
    rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_last _).ne'
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases with
    | last => rw [liftBot_last_last, coreMatrix_apply_of_ne_row h1 h2]; simp
    | cast j' =>
      rw [liftBot_last_castSucc, coreMatrix_apply_of_ne_row h1 h2]
      simp [(Fin.castSucc_lt_last j').ne']
  | cast i' => cases j using Fin.lastCases with
    | last =>
      rw [liftBot_castSucc_last, coreMatrix_apply_of_ne_col h1 h2]
      simp [(Fin.castSucc_lt_last i').ne]
    | cast j' =>
      rw [liftBot_castSucc_castSucc]
      simp only [coreMatrix, Matrix.of_apply, Fin.succ_castSucc, Fin.castSucc_inj]

end BlockEmbeddingsStar

section CoreMatrixLocality

variable {n : ℕ} {𝕜 : Type*} [Semiring 𝕜]

/-- Row locality for left multiplication by `G` satisfying `IsCoreAt k G` outside active rows. -/
theorem IsCoreAt.mul_apply_of_ne {J : Type*} {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (M : Matrix (Fin (n + 1)) J 𝕜) {i : Fin (n + 1)} (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ)
    (j : J) : (G * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hG i i (Or.inl ⟨hi1, hi2⟩)]; simp
  · intro l _ hli; rw [hG i l (Or.inl ⟨hi1, hi2⟩)]; simp [hli.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm

/-- Active row `k.castSucc` formula for left multiplication by `IsCoreAt k G`. -/
theorem IsCoreAt.mul_apply_castSucc {J : Type*} {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (M : Matrix (Fin (n + 1)) J 𝕜) (j : J) :
    (G * M) k.castSucc j =
      G k.castSucc k.castSucc * M k.castSucc j + G k.castSucc k.succ * M k.succ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ Fin.castSucc_lt_succ.ne]
  · intro l _ hl; rw [hG k.castSucc l (Or.inr hl)]; simp [hl.1.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Active row `k.succ` formula for left multiplication by `IsCoreAt k G`. -/
theorem IsCoreAt.mul_apply_succ {J : Type*} {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (M : Matrix (Fin (n + 1)) J 𝕜) (j : J) :
    (G * M) k.succ j =
      G k.succ k.castSucc * M k.castSucc j + G k.succ k.succ * M k.succ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ Fin.castSucc_lt_succ.ne]
  · intro l _ hl; rw [hG k.succ l (Or.inr hl)]; simp [hl.2.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Column locality for right multiplication by `G` satisfying `IsCoreAt k G` outside active
columns. -/
theorem IsCoreAt.apply_mul_of_ne {I : Type*} {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (M : Matrix I (Fin (n + 1)) 𝕜) (i : I) {j : Fin (n + 1)}
    (hj1 : j ≠ k.castSucc) (hj2 : j ≠ k.succ) : (M * G) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hG j j (Or.inr ⟨hj1, hj2⟩)]; simp
  · intro l _ hlj; rw [hG l j (Or.inr ⟨hj1, hj2⟩)]; simp [hlj]
  · exact fun hm ↦ absurd (Finset.mem_univ j) hm

/-- Active column `k.castSucc` formula for right multiplication by `IsCoreAt k G`. -/
theorem IsCoreAt.apply_mul_castSucc {I : Type*} {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (M : Matrix I (Fin (n + 1)) 𝕜) (i : I) :
    (M * G) i k.castSucc =
      M i k.castSucc * G k.castSucc k.castSucc + M i k.succ * G k.succ k.castSucc := by
  rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ Fin.castSucc_lt_succ.ne]
  · intro l _ hl; rw [hG l k.castSucc (Or.inl hl)]; simp [hl.1]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Active column `k.succ` formula for right multiplication by `IsCoreAt k G`. -/
theorem IsCoreAt.apply_mul_succ {I : Type*} {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (M : Matrix I (Fin (n + 1)) 𝕜) (i : I) :
    (M * G) i k.succ =
      M i k.castSucc * G k.castSucc k.succ + M i k.succ * G k.succ k.succ := by
  rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ Fin.castSucc_lt_succ.ne]
  · intro l _ hl; rw [hG l k.succ (Or.inl hl)]; simp [hl.2]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Two matrices satisfying `IsCoreAt k` are equal iff their active `2 × 2` blocks agree. -/
theorem IsCoreAt.ext_activeBlock {k : Fin n}
    {G₁ G₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (h₁ : IsCoreAt k G₁) (h₂ : IsCoreAt k G₂) (hB : activeBlock k G₁ = activeBlock k G₂) :
    G₁ = G₂ := by
  ext i j
  by_cases hi : i = k.castSucc ∨ i = k.succ
  · by_cases hj : j = k.castSucc ∨ j = k.succ
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact congrFun (congrFun hB 0) 0
      · exact congrFun (congrFun hB 0) 1
      · exact congrFun (congrFun hB 1) 0
      · exact congrFun (congrFun hB 1) 1
    · push Not at hj; rw [h₁ i j (Or.inr hj), h₂ i j (Or.inr hj)]
  · push Not at hi; rw [h₁ i j (Or.inl hi), h₂ i j (Or.inl hi)]

/-- Closure of `IsCoreAt k` under matrix multiplication (fusion of two cores at index `k`). -/
theorem IsCoreAt.mul {k : Fin n} {G₁ G₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (h₁ : IsCoreAt k G₁) (h₂ : IsCoreAt k G₂) : IsCoreAt k (G₁ * G₂) := by
  intro i j hij; rcases hij with ⟨hi1, hi2⟩ | ⟨hj1, hj2⟩
  · rw [h₁.mul_apply_of_ne G₂ hi1 hi2 j, h₂ i j (Or.inl ⟨hi1, hi2⟩)]
  · rw [h₂.apply_mul_of_ne G₁ i hj1 hj2, h₁ i j (Or.inr ⟨hj1, hj2⟩)]

/-- Active block homomorphism when the left factor satisfies `IsCoreAt k`. -/
theorem IsCoreAt.activeBlock_mul {k : Fin n} {G₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (h₁ : IsCoreAt k G₁) (G₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    activeBlock k (G₁ * G₂) = activeBlock k G₁ * activeBlock k G₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [activeBlock, h₁.mul_apply_castSucc, h₁.mul_apply_succ]

/-- Non-overlapping cores with `(k : ℕ) + 1 < (l : ℕ)` commute. -/
theorem IsCoreAt.mul_comm_of_lt {k l : Fin n} (hkl : (k : ℕ) + 1 < (l : ℕ))
    {G₁ G₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (h₁ : IsCoreAt k G₁) (h₂ : IsCoreAt l G₂) : G₁ * G₂ = G₂ * G₁ := by
  have h1 : (k.castSucc : Fin (n + 1)) ≠ l.castSucc ∧ (k.castSucc : Fin (n + 1)) ≠ l.succ :=
    ⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
     by intro h; have := congrArg Fin.val h; simp at this; omega⟩
  have h2 : (k.succ : Fin (n + 1)) ≠ l.castSucc ∧ (k.succ : Fin (n + 1)) ≠ l.succ :=
    ⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
     by intro h; have := congrArg Fin.val h; simp at this; omega⟩
  have g1 : (l.castSucc : Fin (n + 1)) ≠ k.castSucc ∧ (l.castSucc : Fin (n + 1)) ≠ k.succ :=
    ⟨h1.1.symm, h2.1.symm⟩
  have g2 : (l.succ : Fin (n + 1)) ≠ k.castSucc ∧ (l.succ : Fin (n + 1)) ≠ k.succ :=
    ⟨h1.2.symm, h2.2.symm⟩
  ext i j
  by_cases hi_k : i = k.castSucc ∨ i = k.succ
  · have hi_l : i ≠ l.castSucc ∧ i ≠ l.succ := by rcases hi_k with rfl | rfl <;> assumption
    rw [h₂.mul_apply_of_ne G₁ hi_l.1 hi_l.2 j]
    by_cases hj_l : j = l.castSucc ∨ j = l.succ
    · have hj_k : j ≠ k.castSucc ∧ j ≠ k.succ := by rcases hj_l with rfl | rfl <;> assumption
      have hij : i ≠ j := by
        rcases hi_k with rfl | rfl <;> rcases hj_l with rfl | rfl <;>
          first | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2
      rw [h₁ i j (Or.inr hj_k)]; simp only [hij, ↓reduceIte]
      rcases hi_k with rfl | rfl
      · rw [h₁.mul_apply_castSucc, h₂ _ j (Or.inl h1), h₂ _ j (Or.inl h2)]
        simp [hj_k.1.symm, hj_k.2.symm]
      · rw [h₁.mul_apply_succ, h₂ _ j (Or.inl h1), h₂ _ j (Or.inl h2)]
        simp [hj_k.1.symm, hj_k.2.symm]
    · push Not at hj_l; exact h₂.apply_mul_of_ne G₁ i hj_l.1 hj_l.2
  · push Not at hi_k; rw [h₁.mul_apply_of_ne G₂ hi_k.1 hi_k.2 j]
    by_cases hj_k : j = k.castSucc ∨ j = k.succ
    · have hj_l : j ≠ l.castSucc ∧ j ≠ l.succ := by rcases hj_k with rfl | rfl <;> assumption
      rw [h₂ i j (Or.inr hj_l)]
      by_cases hi_l : i = l.castSucc ∨ i = l.succ
      · have hij : i ≠ j := by
          rcases hi_l with rfl | rfl <;> rcases hj_k with rfl | rfl <;>
            first | exact g1.1 | exact g1.2 | exact g2.1 | exact g2.2
        simp only [hij, ↓reduceIte]
        rcases hi_l with rfl | rfl
        · rw [h₂.mul_apply_castSucc, h₁ _ j (Or.inl g1), h₁ _ j (Or.inl g2)]
          simp [hj_l.1.symm, hj_l.2.symm]
        · rw [h₂.mul_apply_succ, h₁ _ j (Or.inl g1), h₁ _ j (Or.inl g2)]
          simp [hj_l.1.symm, hj_l.2.symm]
      · push Not at hi_l; rw [h₂.mul_apply_of_ne G₁ hi_l.1 hi_l.2 j, h₁ i j (Or.inl hi_k)]
    · push Not at hj_k; exact (h₁.apply_mul_of_ne G₂ i hj_k.1 hj_k.2).symm

/-- Non-overlapping cores with `|(k : ℤ) - (l : ℤ)| ≥ 2` commute. -/
theorem IsCoreAt.mul_comm {k l : Fin n}
    (hkl : (k : ℕ) + 1 < (l : ℕ) ∨ (l : ℕ) + 1 < (k : ℕ))
    {G₁ G₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (h₁ : IsCoreAt k G₁) (h₂ : IsCoreAt l G₂) : G₁ * G₂ = G₂ * G₁ := by
  rcases hkl with h | h
  · exact h₁.mul_comm_of_lt h h₂
  · exact (h₂.mul_comm_of_lt h h₁).symm

/-- Left multiplication of an upper Hessenberg matrix by a core at `k` can only create a single
sub-subdiagonal bulge at `(k + 1, k - 1)`. -/
theorem IsCoreAt.left_mul_below_subdiag_eq_zero {k : Fin n}
    {Q A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hQ : IsCoreAt k Q)
    (hA : A.IsUpperHessenberg) {i j : Fin (n + 1)} (hij : (j : ℕ) + 1 < (i : ℕ))
    (hbulge : ¬ ((i : ℕ) = (k : ℕ) + 1 ∧ (j : ℕ) + 1 = (k : ℕ))) :
    (Q * A) i j = 0 := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hA
  by_cases hi1 : i = k.castSucc
  · subst hi1
    rw [hQ.mul_apply_castSucc, hA k.castSucc j hij, hA k.succ j (by simp at hij ⊢; omega)]
    simp
  · by_cases hi2 : i = k.succ
    · subst hi2; have hjk : (j : ℕ) + 1 < (k : ℕ) := by simp at hij hbulge; omega
      rw [hQ.mul_apply_succ, hA k.castSucc j (by simpa using hjk), hA k.succ j (by simp; omega)]
      simp
    · rw [hQ.mul_apply_of_ne A hi1 hi2 j, hA i j hij]

/-- Right multiplication of an upper Hessenberg matrix by a core at `k` can only create a single
sub-subdiagonal bulge at `(k + 2, k)`. -/
theorem IsCoreAt.right_mul_below_subdiag_eq_zero {k : Fin n}
    {A Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hZ : IsCoreAt k Z)
    (hA : A.IsUpperHessenberg) {i j : Fin (n + 1)} (hij : (j : ℕ) + 1 < (i : ℕ))
    (hbulge : ¬ ((i : ℕ) = (k : ℕ) + 2 ∧ (j : ℕ) = (k : ℕ))) :
    (A * Z) i j = 0 := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hA
  by_cases hj1 : j = k.castSucc
  · subst hj1; have hik : (k : ℕ) + 2 < (i : ℕ) := by simp at hij hbulge; omega
    rw [hZ.apply_mul_castSucc, hA i k.castSucc (by simp; omega), hA i k.succ (by simp; omega)]
    simp
  · by_cases hj2 : j = k.succ
    · subst hj2
      rw [hZ.apply_mul_succ, hA i k.castSucc (by simp at hij ⊢; omega), hA i k.succ hij]
      simp
    · rw [hZ.apply_mul_of_ne A i hj1 hj2, hA i j hij]

/-- Left multiplication by a top core (`(k : ℕ) = 0`) preserves upper Hessenberg form. -/
theorem IsCoreAt.isUpperHessenberg_left_mul_of_val_zero {k : Fin n} (hk : (k : ℕ) = 0)
    {Q A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hQ : IsCoreAt k Q)
    (hA : A.IsUpperHessenberg) : (Q * A).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_fin_iff.mpr fun _ _ hij ↦
    hQ.left_mul_below_subdiag_eq_zero hA hij (by omega)

/-- Right multiplication by a bottom core (`(k : ℕ) + 1 = n`) preserves upper Hessenberg form. -/
theorem IsCoreAt.isUpperHessenberg_right_mul_of_succ_eq {k : Fin n} (hk : (k : ℕ) + 1 = n)
    {A Z : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hZ : IsCoreAt k Z)
    (hA : A.IsUpperHessenberg) : (A * Z).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_fin_iff.mpr fun i _ hij ↦
    hZ.right_mul_below_subdiag_eq_zero hA hij (by have := i.isLt; omega)

end CoreMatrixLocality

section CoreMatrixAlg

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Closure of `IsCoreAt k` under conjugate transposition. -/
theorem IsCoreAt.conjTranspose {k : Fin n} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hG : IsCoreAt k G) : IsCoreAt k Gᴴ := by
  intro i j hij; rw [Matrix.conjTranspose_apply, hG j i hij.symm]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Active block of the conjugate transpose of any matrix at index `k`. -/
@[simp, grind =]
theorem activeBlock_conjTranspose (k : Fin n) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    activeBlock k Gᴴ = (activeBlock k G)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- At parameters `(1, 0)`, `coreMatrix k 1 0` is the identity matrix. -/
@[simp, grind =]
theorem coreMatrix_one_zero (k : Fin n) : coreMatrix k (1 : 𝕜) 0 = 1 := by
  refine (isCoreAt_coreMatrix k 1 0).ext_activeBlock (isCoreAt_one k) ?_
  rw [activeBlock_coreMatrix, coreBlock_one_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [activeBlock, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']

/-- Conjugate transpose of `coreMatrix`: `(coreMatrix k c s)ᴴ = coreMatrix k (star c) (-s)`. -/
@[simp, grind =]
theorem conjTranspose_coreMatrix (k : Fin n) (c s : 𝕜) :
    (coreMatrix k c s)ᴴ = coreMatrix k (star c) (-s) := by
  refine (isCoreAt_coreMatrix k c s).conjTranspose.ext_activeBlock
    (isCoreAt_coreMatrix k (star c) (-s)) ?_
  rw [activeBlock_conjTranspose, activeBlock_coreMatrix, activeBlock_coreMatrix,
    conjTranspose_coreBlock]

/-- Exact fusion formula for multiplying two `coreMatrix` factors at the same index `k`. -/
theorem coreMatrix_mul_coreMatrix (k : Fin n) (c₁ s₁ c₂ s₂ : 𝕜) :
    coreMatrix k c₁ s₁ * coreMatrix k c₂ s₂ =
      coreMatrix k (c₁ * c₂ - star s₁ * s₂) (s₁ * c₂ + star c₁ * s₂) := by
  refine ((isCoreAt_coreMatrix k c₁ s₁).mul (isCoreAt_coreMatrix k c₂ s₂)).ext_activeBlock
    (isCoreAt_coreMatrix k _ _) ?_
  rw [(isCoreAt_coreMatrix k c₁ s₁).activeBlock_mul _, activeBlock_coreMatrix,
    activeBlock_coreMatrix, activeBlock_coreMatrix, coreBlock_mul_coreBlock]

/-- Non-overlapping `coreMatrix` factors commute. -/
theorem coreMatrix_mul_comm {k l : Fin n}
    (hkl : (k : ℕ) + 1 < (l : ℕ) ∨ (l : ℕ) + 1 < (k : ℕ)) (c₁ s₁ c₂ s₂ : 𝕜) :
    coreMatrix k c₁ s₁ * coreMatrix l c₂ s₂ = coreMatrix l c₂ s₂ * coreMatrix k c₁ s₁ :=
  (isCoreAt_coreMatrix k c₁ s₁).mul_comm hkl (isCoreAt_coreMatrix l c₂ s₂)

/-- Left unitary cancellation `(coreMatrix k c s)ᴴ * coreMatrix k c s = 1`. -/
theorem conjTranspose_coreMatrix_mul_self (k : Fin n) {c s : 𝕜}
    (h : c * star c + s * star s = 1) : (coreMatrix k c s)ᴴ * coreMatrix k c s = 1 := by
  rw [conjTranspose_coreMatrix, coreMatrix_mul_coreMatrix]
  have hc : star c * c - star (-s) * s = 1 := by simpa [mul_comm, sub_neg_eq_add] using h
  have hs : -s * c + star (star c) * s = 0 := by simp [star_star]; ring
  rw [hc, hs, coreMatrix_one_zero]

/-- Right unitary cancellation `coreMatrix k c s * (coreMatrix k c s)ᴴ = 1`. -/
theorem coreMatrix_mul_conjTranspose_self (k : Fin n) {c s : 𝕜}
    (h : c * star c + s * star s = 1) : coreMatrix k c s * (coreMatrix k c s)ᴴ = 1 := by
  rw [conjTranspose_coreMatrix, coreMatrix_mul_coreMatrix]
  have hc : c * star c - star s * (-s) = 1 := by
    simpa [mul_neg, sub_neg_eq_add, mul_comm (star s) s] using h
  have hs : s * star c + star c * (-s) = 0 := by ring
  rw [hc, hs, coreMatrix_one_zero]

/-- Unitary group membership of `coreMatrix k c s` when `c * star c + s * star s = 1`. -/
theorem coreMatrix_mem_unitaryGroup (k : Fin n) {c s : 𝕜}
    (h : c * star c + s * star s = 1) :
    coreMatrix k c s ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact coreMatrix_mul_conjTranspose_self k h

/-- Determinant of `coreMatrix k c s` equals `c * star c + s * star s`. -/
@[simp, grind =]
theorem det_coreMatrix (k : Fin n) (c s : 𝕜) :
    (coreMatrix k c s).det = c * star c + s * star s := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih => cases m with
    | zero =>
      have hk : k = 0 := Fin.ext (by omega); subst hk
      rw [coreMatrix_zero_fin_two, det_coreBlock]
    | succ m' => cases k using Fin.cases with
      | zero =>
        change (coreMatrix (0 : Fin (m' + 1)).castSucc c s).det = _
        rw [← liftBot_coreMatrix, det_liftBot, ih]
      | succ k' => rw [← liftTop_coreMatrix, det_liftTop, ih]

/-- Every unitary `coreMatrix k c s` has determinant `1`. -/
theorem det_coreMatrix_of_unitary (k : Fin n) {c s : 𝕜}
    (h : c * star c + s * star s = 1) : (coreMatrix k c s).det = 1 := by rw [det_coreMatrix, h]

end CoreMatrixAlg

section CoreMatrixDet

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]

private lemma isCoreAt_liftBot_castSucc {m : ℕ} {R : Type*} [Zero R] [One R]
    {G : Matrix (Fin (m + 3)) (Fin (m + 3)) R} (hG : IsCoreAt (0 : Fin (m + 2)) G) :
    IsCoreAt (0 : Fin (m + 1)) (G.submatrix Fin.castSucc Fin.castSucc) := by
  intro i j hij
  have hij' : (i.castSucc ≠ (0 : Fin (m + 2)).castSucc ∧ i.castSucc ≠ (0 : Fin (m + 2)).succ) ∨
      (j.castSucc ≠ (0 : Fin (m + 2)).castSucc ∧ j.castSucc ≠ (0 : Fin (m + 2)).succ) := by
    rcases hij with ⟨hi1, hi2⟩ | ⟨hj1, hj2⟩
    · exact Or.inl ⟨by simpa using hi1, by intro h; exact hi2 (Fin.castSucc_inj.mp h)⟩
    · exact Or.inr ⟨by simpa using hj1, by intro h; exact hj2 (Fin.castSucc_inj.mp h)⟩
  simpa [Fin.castSucc_inj] using hG i.castSucc j.castSucc hij'

private lemma eq_liftBot_of_isCoreAt_zero {m : ℕ} {R : Type*} [Zero R] [One R]
    {G : Matrix (Fin (m + 3)) (Fin (m + 3)) R} (hG : IsCoreAt (0 : Fin (m + 2)) G) :
    G = liftBot (G.submatrix Fin.castSucc Fin.castSucc) := by
  ext i j
  have h1 : Fin.last (m + 2) ≠ (0 : Fin (m + 2)).castSucc := (Fin.castSucc_lt_last _).ne'
  have h2 : Fin.last (m + 2) ≠ (0 : Fin (m + 2)).succ := by
    change Fin.last (m + 2) ≠ ((0 : Fin (m + 1)).succ).castSucc; exact (Fin.castSucc_lt_last _).ne'
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases with
    | last => rw [liftBot_last_last, hG _ _ (Or.inl ⟨h1, h2⟩)]; simp
    | cast j' =>
      rw [liftBot_last_castSucc, hG _ _ (Or.inl ⟨h1, h2⟩)]
      simp [(Fin.castSucc_lt_last j').ne']
  | cast i' => cases j using Fin.lastCases with
    | last =>
      rw [liftBot_castSucc_last, hG _ _ (Or.inr ⟨h1, h2⟩)]
      simp [(Fin.castSucc_lt_last i').ne]
    | cast j' => simp [liftBot]

private lemma isCoreAt_liftTop_succ {m : ℕ} {R : Type*} [Zero R] [One R] {k : Fin (m + 1)}
    {G : Matrix (Fin (m + 3)) (Fin (m + 3)) R} (hG : IsCoreAt k.succ G) :
    IsCoreAt k (G.submatrix Fin.succ Fin.succ) := by
  intro i j hij
  have hij' : (i.succ ≠ k.succ.castSucc ∧ i.succ ≠ k.succ.succ) ∨
      (j.succ ≠ k.succ.castSucc ∧ j.succ ≠ k.succ.succ) := by
    rw [← Fin.succ_castSucc]
    rcases hij with ⟨hi1, hi2⟩ | ⟨hj1, hj2⟩
    · exact Or.inl ⟨Fin.succ_inj.not.mpr hi1, Fin.succ_inj.not.mpr hi2⟩
    · exact Or.inr ⟨Fin.succ_inj.not.mpr hj1, Fin.succ_inj.not.mpr hj2⟩
  simpa [Fin.succ_inj] using hG i.succ j.succ hij'

private lemma eq_liftTop_of_isCoreAt_succ {m : ℕ} {R : Type*} [Zero R] [One R] {k : Fin (m + 1)}
    {G : Matrix (Fin (m + 3)) (Fin (m + 3)) R} (hG : IsCoreAt k.succ G) :
    G = liftTop (G.submatrix Fin.succ Fin.succ) := by
  ext i j
  have h1 : (0 : Fin (m + 3)) ≠ k.succ.castSucc := by
    rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm
  have h2 : (0 : Fin (m + 3)) ≠ k.succ.succ := (Fin.succ_ne_zero _).symm
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => rw [liftTop_zero_zero, hG _ _ (Or.inl ⟨h1, h2⟩)]; simp
    | succ j' =>
      rw [liftTop_zero_succ, hG _ _ (Or.inl ⟨h1, h2⟩)]
      simp [(Fin.succ_ne_zero j').symm]
  | succ i' => cases j using Fin.cases with
    | zero => rw [liftTop_succ_zero, hG _ _ (Or.inr ⟨h1, h2⟩)]; simp [Fin.succ_ne_zero i']
    | succ j' => simp [liftTop]

/-- Determinant of any matrix satisfying `IsCoreAt k` equals the determinant of its active
`2 × 2` block. -/
theorem IsCoreAt.det_eq_det_activeBlock {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G) :
    G.det = (activeBlock k G).det := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih => cases m with
    | zero =>
      have hk : k = 0 := Fin.ext (by omega); subst hk
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ m' => cases k using Fin.cases with
      | zero =>
        rw [eq_liftBot_of_isCoreAt_zero hG, det_liftBot, ih (isCoreAt_liftBot_castSucc hG)]
        congr 1; ext a b; rw [← eq_liftBot_of_isCoreAt_zero hG]
        fin_cases a <;> fin_cases b <;>
          simp [activeBlock, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one]
      | succ k' =>
        rw [eq_liftTop_of_isCoreAt_succ hG, det_liftTop, ih (isCoreAt_liftTop_succ hG)]
        congr 1

end CoreMatrixDet

section CoreMatrixUnitary

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Characterization of unitary matrices with determinant `1` supported on `{k.castSucc, k.succ}`:
every such matrix equals `coreMatrix k (G k.castSucc k.castSucc) (G k.succ k.castSucc)`. -/
theorem eq_coreMatrix_of_isCoreAt_unitary_det_one {k : Fin n}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hG : IsCoreAt k G)
    (hU : G ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜) (hdet : G.det = 1) :
    G = coreMatrix k (G k.castSucc k.castSucc) (G k.succ k.castSucc) ∧
      G k.castSucc k.castSucc * star (G k.castSucc k.castSucc) +
        G k.succ k.castSucc * star (G k.succ k.castSucc) = 1 := by
  have hBU : activeBlock k G ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← activeBlock_conjTranspose,
      ← hG.activeBlock_mul _]
    have hGG : G * Gᴴ = 1 := by
      rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
    rw [hGG]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [activeBlock, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
  have hBdet : (activeBlock k G).det = 1 := by rw [← hG.det_eq_det_activeBlock, hdet]
  obtain ⟨hBeq, hcs⟩ := eq_coreBlock_of_unitary_det_one hBU hBdet
  refine ⟨hG.ext_activeBlock (isCoreAt_coreMatrix k _ _) ?_, hcs⟩
  rw [activeBlock_coreMatrix]; exact hBeq

end CoreMatrixUnitary

/-! ### 4. Constructive unitary eliminations over `RCLike` (`hypotNorm`, `elim*`) -/

section Elimination

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Bridge between star-product unitarity and squared-norm unitarity over `[RCLike 𝕜]`. -/
theorem coreUnitary_iff_norm_sq {c s : 𝕜} :
    c * star c + s * star s = 1 ↔ ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
  have hcast : c * star c + s * star s = ((‖c‖ ^ 2 + ‖s‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj]; push_cast; rfl
  rw [hcast, ← RCLike.ofReal_one, RCLike.ofReal_inj]

/-- Unitary group membership of `coreBlock c s` from `‖c‖ ^ 2 + ‖s‖ ^ 2 = 1`. -/
theorem coreBlock_mem_unitaryGroup_of_norm_sq {c s : 𝕜} (h : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    coreBlock c s ∈ Matrix.unitaryGroup (Fin 2) 𝕜 :=
  coreBlock_mem_unitaryGroup (coreUnitary_iff_norm_sq.mpr h)

/-- Unitary group membership of `coreMatrix k c s` from `‖c‖ ^ 2 + ‖s‖ ^ 2 = 1`. -/
theorem coreMatrix_mem_unitaryGroup_of_norm_sq {n : ℕ} (k : Fin n) {c s : 𝕜}
    (h : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    coreMatrix k c s ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜 :=
  coreMatrix_mem_unitaryGroup k (coreUnitary_iff_norm_sq.mpr h)

/-- Euclidean `2`-norm `√(‖x‖² + ‖y‖²)` of a pair `(x, y) : 𝕜 × 𝕜`. -/
noncomputable def hypotNorm (x y : 𝕜) : ℝ := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- Definitional formula for `hypotNorm`. -/
theorem hypotNorm_def (x y : 𝕜) : hypotNorm x y = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) := rfl

@[simp, grind =] theorem hypotNorm_zero_zero : hypotNorm (0 : 𝕜) 0 = 0 := by simp [hypotNorm]
theorem hypotNorm_nonneg (x y : 𝕜) : 0 ≤ hypotNorm x y := Real.sqrt_nonneg _
@[simp, grind =] theorem sq_hypotNorm (x y : 𝕜) :
    hypotNorm x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem hypotNorm_pos_of_ne {x y : 𝕜} (h : ¬ (x = 0 ∧ y = 0)) : 0 < hypotNorm x y := by
  refine Real.sqrt_pos.mpr ?_
  rcases not_and_or.mp h with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hy))

@[simp, grind =]
theorem hypotNorm_eq_zero_iff {x y : 𝕜} : hypotNorm x y = 0 ↔ x = 0 ∧ y = 0 :=
  ⟨fun h ↦ by by_contra hne; exact (hypotNorm_pos_of_ne hne).ne' h,
   fun ⟨hx, hy⟩ ↦ by subst hx hy; exact hypotNorm_zero_zero⟩

/-- Constructive unitary core parameters `(c, s)` such that
`(coreBlock c s)ᴴ *ᵥ ![x, y] = ![(hypotNorm x y : 𝕜), 0]` (annihilating the bottom entry). -/
noncomputable def elimLeftBottom (x y : 𝕜) : 𝕜 × 𝕜 :=
  if x = 0 ∧ y = 0 then (1, 0) else (x / (hypotNorm x y : 𝕜), y / (hypotNorm x y : 𝕜))

/-- Definitional formula for `elimLeftBottom`. -/
theorem elimLeftBottom_def (x y : 𝕜) :
    elimLeftBottom x y =
      if x = 0 ∧ y = 0 then (1, 0) else (x / (hypotNorm x y : 𝕜), y / (hypotNorm x y : 𝕜)) := rfl

/-- Constructive unitary core parameters `(c, s)` such that
`(coreBlock c s)ᴴ *ᵥ ![x, y] = ![0, (hypotNorm x y : 𝕜)]` (annihilating the top entry). -/
noncomputable def elimLeftTop (x y : 𝕜) : 𝕜 × 𝕜 :=
  if x = 0 ∧ y = 0 then (1, 0) else (star y / (hypotNorm x y : 𝕜), -star x / (hypotNorm x y : 𝕜))

/-- Definitional formula for `elimLeftTop`. -/
theorem elimLeftTop_def (x y : 𝕜) :
    elimLeftTop x y =
      if x = 0 ∧ y = 0 then (1, 0)
      else (star y / (hypotNorm x y : 𝕜), -star x / (hypotNorm x y : 𝕜)) := rfl

/-- Constructive unitary core parameters `(c, s)` such that
`![x, y] ᵥ* coreBlock c s = ![0, (hypotNorm x y : 𝕜)]` (annihilating the first column entry). -/
noncomputable def elimRightLeft (x y : 𝕜) : 𝕜 × 𝕜 :=
  if x = 0 ∧ y = 0 then (1, 0) else (y / (hypotNorm x y : 𝕜), -x / (hypotNorm x y : 𝕜))

/-- Definitional formula for `elimRightLeft`. -/
theorem elimRightLeft_def (x y : 𝕜) :
    elimRightLeft x y =
      if x = 0 ∧ y = 0 then (1, 0) else (y / (hypotNorm x y : 𝕜), -x / (hypotNorm x y : 𝕜)) := rfl

/-- Constructive unitary core parameters `(c, s)` such that
`![x, y] ᵥ* coreBlock c s = ![(hypotNorm x y : 𝕜), 0]` (annihilating the second column entry). -/
noncomputable def elimRightRight (x y : 𝕜) : 𝕜 × 𝕜 :=
  if x = 0 ∧ y = 0 then (1, 0) else (star x / (hypotNorm x y : 𝕜), star y / (hypotNorm x y : 𝕜))

/-- Definitional formula for `elimRightRight`. -/
theorem elimRightRight_def (x y : 𝕜) :
    elimRightRight x y =
      if x = 0 ∧ y = 0 then (1, 0)
      else (star x / (hypotNorm x y : 𝕜), star y / (hypotNorm x y : 𝕜)) := rfl

private lemma div_hypot_norm_sq {x y a b : 𝕜} (h : ¬ (x = 0 ∧ y = 0))
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) :
    ‖a / (hypotNorm x y : 𝕜)‖ ^ 2 + ‖b / (hypotNorm x y : 𝕜)‖ ^ 2 = 1 := by
  have hr : 0 < hypotNorm x y := hypotNorm_pos_of_ne h
  simp only [norm_div, RCLike.norm_ofReal, abs_of_pos hr, div_pow, ← add_div, hab, ← sq_hypotNorm]
  exact div_self (pow_ne_zero 2 hr.ne')

private lemma conj_mul_self_add_eq_hypotNorm_sq (x y : 𝕜) :
    (starRingEnd 𝕜) x * x + (starRingEnd 𝕜) y * y = ((hypotNorm x y : 𝕜)) ^ 2 := by
  rw [RCLike.conj_mul, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_add, ← sq_hypotNorm, RCLike.ofReal_pow]

/-- Unit-norm identity for `elimLeftBottom x y`. -/
@[simp, grind =] theorem norm_sq_elimLeftBottom (x y : 𝕜) :
    ‖(elimLeftBottom x y).1‖ ^ 2 + ‖(elimLeftBottom x y).2‖ ^ 2 = 1 := by
  by_cases h : x = 0 ∧ y = 0
  · simp [elimLeftBottom, h]
  · simp only [elimLeftBottom, h, ↓reduceIte]; exact div_hypot_norm_sq h rfl

/-- Action of `(coreBlock (elimLeftBottom x y).1 (elimLeftBottom x y).2)ᴴ` on `![x, y]`. -/
@[grind =] theorem conjTranspose_coreBlock_elimLeftBottom_mulVec (x y : 𝕜) :
    (coreBlock (elimLeftBottom x y).1 (elimLeftBottom x y).2)ᴴ *ᵥ ![x, y] =
      ![(hypotNorm x y : 𝕜), 0] := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp [elimLeftBottom]
  · have hr : (hypotNorm x y : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne h).ne'
    ext i; fin_cases i
    · have h0 : ((coreBlock (elimLeftBottom x y).1 (elimLeftBottom x y).2)ᴴ *ᵥ ![x, y]) 0 =
          ((starRingEnd 𝕜) x * x + (starRingEnd 𝕜) y * y) / (hypotNorm x y : 𝕜) := by
        simp [elimLeftBottom, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      dsimp; rw [h0, conj_mul_self_add_eq_hypotNorm_sq x y, sq, mul_div_cancel_right₀ _ hr]
    · simp [elimLeftBottom, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Unit-norm identity for `elimLeftTop x y`. -/
@[simp, grind =] theorem norm_sq_elimLeftTop (x y : 𝕜) :
    ‖(elimLeftTop x y).1‖ ^ 2 + ‖(elimLeftTop x y).2‖ ^ 2 = 1 := by
  by_cases h : x = 0 ∧ y = 0
  · simp [elimLeftTop, h]
  · simp only [elimLeftTop, h, ↓reduceIte]; exact div_hypot_norm_sq h (by simp [add_comm])

/-- Action of `(coreBlock (elimLeftTop x y).1 (elimLeftTop x y).2)ᴴ` on `![x, y]`. -/
@[grind =] theorem conjTranspose_coreBlock_elimLeftTop_mulVec (x y : 𝕜) :
    (coreBlock (elimLeftTop x y).1 (elimLeftTop x y).2)ᴴ *ᵥ ![x, y] =
      ![0, (hypotNorm x y : 𝕜)] := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp [elimLeftTop]
  · have hr : (hypotNorm x y : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne h).ne'
    ext i; fin_cases i
    · simp [elimLeftTop, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · have h1 : ((coreBlock (elimLeftTop x y).1 (elimLeftTop x y).2)ᴴ *ᵥ ![x, y]) 1 =
          ((starRingEnd 𝕜) x * x + (starRingEnd 𝕜) y * y) / (hypotNorm x y : 𝕜) := by
        simp [elimLeftTop, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      dsimp; rw [h1, conj_mul_self_add_eq_hypotNorm_sq x y, sq, mul_div_cancel_right₀ _ hr]

/-- Unit-norm identity for `elimRightLeft x y`. -/
@[simp, grind =] theorem norm_sq_elimRightLeft (x y : 𝕜) :
    ‖(elimRightLeft x y).1‖ ^ 2 + ‖(elimRightLeft x y).2‖ ^ 2 = 1 := by
  by_cases h : x = 0 ∧ y = 0
  · simp [elimRightLeft, h]
  · simp only [elimRightLeft, h, ↓reduceIte]; exact div_hypot_norm_sq h (by simp [add_comm])

/-- Action of `coreBlock (elimRightLeft x y).1 (elimRightLeft x y).2` on row `![x, y]`. -/
@[simp, grind =] theorem vecMul_coreBlock_elimRightLeft (x y : 𝕜) :
    ![x, y] ᵥ* coreBlock (elimRightLeft x y).1 (elimRightLeft x y).2 =
      ![0, (hypotNorm x y : 𝕜)] := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩
    ext j; fin_cases j <;> simp [elimRightLeft, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · have hr : (hypotNorm x y : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne h).ne'
    ext j; fin_cases j
    · simp [elimRightLeft, h, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    · have h1 : (![x, y] ᵥ* coreBlock (elimRightLeft x y).1 (elimRightLeft x y).2) 1 =
          ((starRingEnd 𝕜) x * x + (starRingEnd 𝕜) y * y) / (hypotNorm x y : 𝕜) := by
        simp [elimRightLeft, h, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      dsimp; rw [h1, conj_mul_self_add_eq_hypotNorm_sq x y, sq, mul_div_cancel_right₀ _ hr]

/-- Unit-norm identity for `elimRightRight x y`. -/
@[simp, grind =] theorem norm_sq_elimRightRight (x y : 𝕜) :
    ‖(elimRightRight x y).1‖ ^ 2 + ‖(elimRightRight x y).2‖ ^ 2 = 1 := by
  by_cases h : x = 0 ∧ y = 0
  · simp [elimRightRight, h]
  · simp only [elimRightRight, h, ↓reduceIte]; exact div_hypot_norm_sq h (by simp)

/-- Action of `coreBlock (elimRightRight x y).1 (elimRightRight x y).2` on row `![x, y]`. -/
@[simp, grind =] theorem vecMul_coreBlock_elimRightRight (x y : 𝕜) :
    ![x, y] ᵥ* coreBlock (elimRightRight x y).1 (elimRightRight x y).2 =
      ![(hypotNorm x y : 𝕜), 0] := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩
    ext j; fin_cases j <;> simp [elimRightRight, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · have hr : (hypotNorm x y : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne h).ne'
    ext j; fin_cases j
    · have h0 : (![x, y] ᵥ* coreBlock (elimRightRight x y).1 (elimRightRight x y).2) 0 =
          ((starRingEnd 𝕜) x * x + (starRingEnd 𝕜) y * y) / (hypotNorm x y : 𝕜) := by
        simp [elimRightRight, h, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      dsimp; rw [h0, conj_mul_self_add_eq_hypotNorm_sq x y, sq, mul_div_cancel_right₀ _ hr]
    · simp [elimRightRight, h, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

end Elimination

end Papers.arxiv_2411_17671
