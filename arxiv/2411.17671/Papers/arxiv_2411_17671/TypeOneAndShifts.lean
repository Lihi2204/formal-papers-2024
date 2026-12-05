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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2411_17671.CoreChain
public import Papers.arxiv_2411_17671.Pencils

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moves of Type I and Rayleigh/Wilkinson Shifting Strategies

This module formalizes under standard Lean axioms the boundary pole-insertion moves (moves of
Type I at the top and bottom of a unitary Hessenberg pencil) together with the Rayleigh-quotient
and Wilkinson shift/pole selection strategies for the rational QR (RQR) algorithm of Camps, Mach,
Vandebril, and Watkins (`arXiv:2411.17671`).

## Main declarations

* `Papers.arxiv_2411_17671.typeOneTopVec`, `Papers.arxiv_2411_17671.TypeOneTopResult`,
  `Papers.arxiv_2411_17671.typeOneTop`: constructive Type I move at the top of an
  `(n + 2) × (n + 2)` pencil `(A, U.toMatrix)` inserting an arbitrary shift/pole `ρ` at subdiagonal
  position `0` via left multiplication by `(coreMatrix 0 cQ sQ)ᴴ` and top core fusion into `U`,
  with unitary pencil equivalence, upper Hessenberg preservation, unconditional homogeneous pole
  insertion, exact nondegeneracy and finite pole insertion under `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`,
  and preservation of all remaining subdiagonal poles at `k.succ`.
* `Papers.arxiv_2411_17671.TypeOneBottomResult`,
  `Papers.arxiv_2411_17671.typeOneBottomHomog`,
  `Papers.arxiv_2411_17671.typeOneBottom`,
  `Papers.arxiv_2411_17671.typeOneBottomInf`: unified homogeneous Type I move at the bottom of
  `(A, U.toMatrix)` together with its finite pole specialization `(α, β) = (τ, 1)` and infinite
  pole specialization `(α, β) = (1, 0)` (which unconditionally sets `U'.s (Fin.last n) = 0` and
  `projPole = ⊤`, preserving upper-triangular/diagonal structure of `U` as in QZ/QR), while
  leaving all earlier subdiagonal poles at `k.castSucc` unchanged.
* `Papers.arxiv_2411_17671.rayleighShift`, `Papers.arxiv_2411_17671.rayleighPole`:
  Rayleigh-quotient shift `a_{n,n} / b_{n,n}` at the bottom-right corner and Rayleigh-quotient pole
  `a_{1,1} / b_{1,1}` at the top-left corner over any field.
* `Papers.arxiv_2411_17671.topLeft2x2`, `Papers.arxiv_2411_17671.botRight2x2`,
  `Papers.arxiv_2411_17671.pencil2x2Eigenvalues`, `Papers.arxiv_2411_17671.closerEigenvalue`,
  `Papers.arxiv_2411_17671.wilkinsonShift`, `Papers.arxiv_2411_17671.wilkinsonPole`:
  `2 × 2` corner subpencils, constructive quadratic generalized eigenvalues of `2 × 2` complex
  pencils, and the Wilkinson shift and Wilkinson pole selecting the corner subpencil eigenvalue
  closest to the corresponding Rayleigh quotient.

## Source correspondence

* `rqr.tex`, Section 2, subsection "Moves of type I" (lines
  502–544): `typeOneTopVec`, `typeOneTop`, `typeOneBottomHomog`, `typeOneBottom`, first-column
  sparsity, left/right core fusion into `DescendingCores`, Hessenberg preservation, replacement of
  the top or bottom pole, and invariance of all interior poles.
* `rqr.tex`, Section 3 (lines 548–562): `rayleighShift`,
  `rayleighPole`, `topLeft2x2`, `botRight2x2`, `pencil2x2Eigenvalues`, `closerEigenvalue`,
  `wilkinsonShift`, `wilkinsonPole`.
* `rqr.tex`, Section 4 (lines 598–614): `typeOneBottomInf`
  inserting an infinite pole at the bottom to maintain upper-triangular and diagonal `U` in QZ/QR,
  contrasted with finite pole insertion `typeOneBottom` in RQR.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. Moves of Type I at the Top of the Pencil (`typeOneTop`) -/

section TypeOneTopVec

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

private lemma mulVec_single_zero_one {m : ℕ} {R : Type*} [NonAssocSemiring R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) :
    (M *ᵥ Pi.single 0 1) i = M i 0 := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- First column `x = (A - ρ U) e₁` of `evalPencil A U.toMatrix ρ`. -/
def typeOneTopVec (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜)
    (ρ : 𝕜) : Fin (n + 2) → 𝕜 :=
  evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1

theorem typeOneTopVec_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    typeOneTopVec A U ρ = evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1 := by rfl

/-- Entrywise formula for `evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1`. -/
theorem evalPencil_toMatrix_mulVec_single_zero_apply
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜)
    (i : Fin (n + 2)) :
    (evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1) i = A i 0 - ρ * U.toMatrix i 0 := by
  rw [mulVec_single_zero_one, evalPencil_apply]

/-- Coordinate `0` of `evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1` equals `A 0 0 - ρ * U.c 0`. -/
@[grind =]
theorem evalPencil_toMatrix_mulVec_single_zero_zero
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1) 0 = A 0 0 - ρ * U.c 0 := by
  rw [evalPencil_toMatrix_mulVec_single_zero_apply, U.toMatrix_apply_zero_zero]

@[simp, grind =]
theorem typeOneTopVec_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    typeOneTopVec A U ρ 0 = A 0 0 - ρ * U.c 0 := by
  rw [typeOneTopVec_def, evalPencil_toMatrix_mulVec_single_zero_zero]

/-- Coordinate `1` of `evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1` equals `A 1 0 - ρ * U.s 0`. -/
@[grind =]
theorem evalPencil_toMatrix_mulVec_single_zero_one
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1) 1 = A 1 0 - ρ * U.s 0 := by
  rw [evalPencil_toMatrix_mulVec_single_zero_apply, U.toMatrix_apply_one_zero]

@[simp, grind =]
theorem typeOneTopVec_one (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    typeOneTopVec A U ρ 1 = A 1 0 - ρ * U.s 0 := by
  rw [typeOneTopVec_def, evalPencil_toMatrix_mulVec_single_zero_one]

/-- When `A` is upper Hessenberg, all coordinates `i.succ` (`i ≠ 0`) of the first column vanish. -/
theorem evalPencil_toMatrix_mulVec_single_zero_succ_eq_zero
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) {i : Fin (n + 1)} (hi : i ≠ 0) :
    (evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1) i.succ = 0 := by
  rw [evalPencil_toMatrix_mulVec_single_zero_apply,
    (Matrix.isUpperHessenberg_fin_iff.mp hA) i.succ 0 (by simp [Fin.pos_iff_ne_zero.mpr hi]),
    U.toMatrix_apply_succ_zero hi, mul_zero, sub_zero]

theorem typeOneTopVec_succ_eq_zero {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) {i : Fin (n + 1)}
    (hi : i ≠ 0) : typeOneTopVec A U ρ i.succ = 0 := by
  rw [typeOneTopVec_def]; exact evalPencil_toMatrix_mulVec_single_zero_succ_eq_zero hA U ρ hi

end TypeOneTopVec

section TypeOneTopMove

/-- Output of a Type I pole-insertion move at the top of an `(n + 2) × (n + 2)` unitary Hessenberg
pencil `(A, U.toMatrix)`. -/
structure TypeOneTopResult (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Updated left pencil matrix `(coreMatrix 0 cQ sQ)ᴴ * A`. -/
  A' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Updated descending core chain obtained by fusing `(coreMatrix 0 cQ sQ)ᴴ` into factor `0`. -/
  U' : DescendingCores (n + 1) 𝕜
  /-- Cosine parameter of `Q₁ = coreMatrix 0 cQ sQ`. -/
  cQ : 𝕜
  /-- Sine parameter of `Q₁ = coreMatrix 0 cQ sQ`. -/
  sQ : 𝕜

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma conjTranspose_coreMatrix_zero_mul_zero (c s : 𝕜)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (j : Fin (n + 2)) :
    ((coreMatrix (0 : Fin (n + 1)) c s)ᴴ * M) 0 j = star c * M 0 j + star s * M 1 j := by
  have h00 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have h01 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [conjTranspose_coreMatrix]
  conv_lhs => rw [h00, (isCoreAt_coreMatrix (0 : Fin (n + 1)) (star c) (-s)).mul_apply_castSucc]
  rw [coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_castSucc_succ, ← h00, ← h01]; simp

private lemma conjTranspose_coreMatrix_zero_mul_one (c s : 𝕜)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (j : Fin (n + 2)) :
    ((coreMatrix (0 : Fin (n + 1)) c s)ᴴ * M) 1 j = -s * M 0 j + c * M 1 j := by
  have h00 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have h01 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [conjTranspose_coreMatrix]
  conv_lhs => rw [h01, (isCoreAt_coreMatrix (0 : Fin (n + 1)) (star c) (-s)).mul_apply_succ]
  rw [coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, ← h00, ← h01, star_star]

/-- Action of `Q₁ᴴ` on `x = evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1` when `A` is upper
Hessenberg: `Q₁ᴴ *ᵥ x = (hypotNorm (x 0) (x 1) : 𝕜) • Pi.single 0 1`. -/
theorem conjTranspose_coreMatrix_elimLeftBottom_mulVec_evalPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    let x := evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1
    let p := elimLeftBottom (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0)
    (coreMatrix (0 : Fin (n + 1)) p.1 p.2)ᴴ *ᵥ x =
      (hypotNorm (x 0) (x 1) : 𝕜) • Pi.single 0 1 := by
  intro x p
  have hp : p = elimLeftBottom (x 0) (x 1) := by
    rw [show x 0 = A 0 0 - ρ * U.c 0 from evalPencil_toMatrix_mulVec_single_zero_zero A U ρ,
      show x 1 = A 1 0 - ρ * U.s 0 from evalPencil_toMatrix_mulVec_single_zero_one A U ρ]
  have hQ_eq : (coreMatrix (0 : Fin (n + 1)) p.1 p.2)ᴴ *ᵥ x =
      ((coreMatrix (0 : Fin (n + 1)) p.1 p.2)ᴴ * evalPencil A U.toMatrix ρ) *ᵥ Pi.single 0 1 := by
    dsimp only [x]
    exact Matrix.mulVec_mulVec (Pi.single 0 1) (coreMatrix (0 : Fin (n + 1)) p.1 p.2)ᴴ
      (evalPencil A U.toMatrix ρ)
  have he0 : evalPencil A U.toMatrix ρ 0 0 = x 0 := (mulVec_single_zero_one _ 0).symm
  have he1 : evalPencil A U.toMatrix ρ 1 0 = x 1 := (mulVec_single_zero_one _ 1).symm
  ext r
  rw [hQ_eq, mulVec_single_zero_one]
  cases r using Fin.cases with
  | zero =>
    rw [conjTranspose_coreMatrix_zero_mul_zero, he0, he1]
    have hact : ((coreBlock p.1 p.2)ᴴ *ᵥ ![x 0, x 1]) 0 = (hypotNorm (x 0) (x 1) : 𝕜) := by
      rw [hp, conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hact
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one, conjTranspose_coreMatrix_zero_mul_one, he0, he1]
      have hact : ((coreBlock p.1 p.2)ᴴ *ᵥ ![x 0, x 1]) 1 = 0 := by
        rw [hp, conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
      have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (n + 1))
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] using hact
    | succ i' =>
      have hne0 : (i'.succ.succ : Fin (n + 2)) ≠ (0 : Fin (n + 1)).castSucc := Fin.succ_ne_zero _
      have hne1 : (i'.succ.succ : Fin (n + 2)) ≠ (0 : Fin (n + 1)).succ :=
        Fin.succ_inj.ne.mpr (Fin.succ_ne_zero _)
      have he_succ : evalPencil A U.toMatrix ρ i'.succ.succ 0 = 0 :=
        (mulVec_single_zero_one _ i'.succ.succ).symm.trans
          (evalPencil_toMatrix_mulVec_single_zero_succ_eq_zero hA U ρ (Fin.succ_ne_zero i'))
      rw [conjTranspose_coreMatrix,
        (isCoreAt_coreMatrix (0 : Fin (n + 1)) (star p.1) (-p.2)).mul_apply_of_ne _ hne0 hne1 0,
        he_succ]
      simp [Fin.succ_ne_zero]

/-- The norm scalar `(hypotNorm (x 0) (x 1) : 𝕜)` in `Q₁ᴴ *ᵥ x = α • e₁` is nonzero iff at least
one of the first two coordinates of `x` is nonzero. -/
theorem hypotNorm_typeOneTopVec_ne_zero_iff
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (hypotNorm (typeOneTopVec A U ρ 0) (typeOneTopVec A U ρ 1) : 𝕜) ≠ 0 ↔
      (A 0 0 - ρ * U.c 0 ≠ 0 ∨ A 1 0 - ρ * U.s 0 ≠ 0) := by
  rw [typeOneTopVec_zero, typeOneTopVec_one, Ne, RCLike.ofReal_eq_zero, hypotNorm_eq_zero_iff,
    not_and_or]

/-- Constructive Type I move at the top of an `(n + 2) × (n + 2)` pencil `(A, U.toMatrix)`,
inserting shift/pole `ρ` at subdiagonal index `0`. -/
noncomputable def typeOneTop (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) : TypeOneTopResult n 𝕜 :=
  let p := elimLeftBottom (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0)
  have hp_adj : star p.1 * star (star p.1) + (-p.2) * star (-p.2) = 1 := by
    simpa [mul_comm] using coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)
  { A' := (coreMatrix (0 : Fin (n + 1)) p.1 p.2)ᴴ * A
    U' := U.fuseTop (star p.1) (-p.2) hp_adj
    cQ := p.1
    sQ := p.2 }

section TypeOneTopAPI

variable (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜)

theorem typeOneTop_def :
    typeOneTop A U ρ =
      let p := elimLeftBottom (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0)
      have hp_adj : star p.1 * star (star p.1) + (-p.2) * star (-p.2) = 1 := by
        simpa [mul_comm] using coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)
      { A' := (coreMatrix (0 : Fin (n + 1)) p.1 p.2)ᴴ * A
        U' := U.fuseTop (star p.1) (-p.2) hp_adj
        cQ := p.1
        sQ := p.2 } := by rfl

theorem typeOneTop_cQ :
    (typeOneTop A U ρ).cQ = (elimLeftBottom (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0)).1 := by rfl

theorem typeOneTop_sQ :
    (typeOneTop A U ρ).sQ = (elimLeftBottom (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0)).2 := by rfl

theorem typeOneTop_A' :
    (typeOneTop A U ρ).A' =
      (coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ)ᴴ * A := by rfl

/-- Unit-norm identity for `(cQ, sQ)` produced by `typeOneTop`. -/
@[grind =]
theorem typeOneTop_unitary :
    (typeOneTop A U ρ).cQ * star (typeOneTop A U ρ).cQ +
      (typeOneTop A U ρ).sQ * star (typeOneTop A U ρ).sQ = 1 := by
  exact coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)

theorem typeOneTop_coreMatrix_mem_unitaryGroup :
    coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ ∈
      Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  coreMatrix_mem_unitaryGroup 0 (typeOneTop_unitary A U ρ)

/-- Exact matrix identity `(typeOneTop A U ρ).U'.toMatrix = Q₁ᴴ * U.toMatrix`. -/
theorem typeOneTop_U'_toMatrix :
    (typeOneTop A U ρ).U'.toMatrix =
      (coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ)ᴴ *
        U.toMatrix := by
  dsimp only [typeOneTop]; rw [U.fuseTop_toMatrix, conjTranspose_coreMatrix]

/-- `typeOneTop` produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem typeOneTop_areUnitarilyEquiv :
    AreUnitarilyEquiv A U.toMatrix (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix := by
  rw [typeOneTop_A', typeOneTop_U'_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_left A U.toMatrix
    (typeOneTop_coreMatrix_mem_unitaryGroup A U ρ)

/-- Unconditional subdiagonal pole equation `(typeOneTop A U ρ).A' 1 0 = ρ * U'.toMatrix 1 0`. -/
theorem typeOneTop_apply_one_zero :
    (typeOneTop A U ρ).A' 1 0 = ρ * (typeOneTop A U ρ).U'.toMatrix 1 0 := by
  have hdiff : evalPencil (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix ρ 1 0 = 0 := by
    rw [typeOneTop_A', typeOneTop_U'_toMatrix, ← mul_evalPencil,
      conjTranspose_coreMatrix_zero_mul_one, typeOneTop_cQ, typeOneTop_sQ,
      evalPencil_apply, evalPencil_apply, U.toMatrix_apply_zero_zero, U.toMatrix_apply_one_zero]
    set p := elimLeftBottom (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0)
    have hact : ((coreBlock p.1 p.2)ᴴ *ᵥ ![A 0 0 - ρ * U.c 0, A 1 0 - ρ * U.s 0]) 1 = 0 := by
      rw [conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p] using hact
  rwa [evalPencil_apply, sub_eq_zero] at hdiff

/-- Unconditional homogeneous pole insertion at index `0` after `typeOneTop A U ρ`. -/
theorem typeOneTop_hasHomogPole_zero :
    HasHomogPole (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix 0 ρ 1 := by
  rw [hasHomogPole_iff, one_mul]; exact typeOneTop_apply_one_zero A U ρ

theorem typeOneTop_U'_c_zero :
    (typeOneTop A U ρ).U'.c 0 =
      star (typeOneTop A U ρ).cQ * U.c 0 + star (typeOneTop A U ρ).sQ * U.s 0 := by
  rw [← (typeOneTop A U ρ).U'.toMatrix_apply_zero_zero, typeOneTop_U'_toMatrix,
    conjTranspose_coreMatrix_zero_mul_zero, U.toMatrix_apply_zero_zero, U.toMatrix_apply_one_zero]

theorem typeOneTop_U'_s_zero :
    (typeOneTop A U ρ).U'.s 0 =
      -(typeOneTop A U ρ).sQ * U.c 0 + (typeOneTop A U ρ).cQ * U.s 0 := by
  rw [← (typeOneTop A U ρ).U'.toMatrix_apply_one_zero, typeOneTop_U'_toMatrix,
    conjTranspose_coreMatrix_zero_mul_one, U.toMatrix_apply_zero_zero, U.toMatrix_apply_one_zero]

/-- Unconditional product identity
`(hypotNorm x₀ x₁ : 𝕜) * res.U'.s 0 = A 0 0 * U.s 0 - A 1 0 * U.c 0`. -/
theorem hypotNorm_mul_typeOneTop_s_zero :
    (hypotNorm (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0) : 𝕜) * (typeOneTop A U ρ).U'.s 0 =
      A 0 0 * U.s 0 - A 1 0 * U.c 0 := by
  set x₀ := A 0 0 - ρ * U.c 0
  set x₁ := A 1 0 - ρ * U.s 0
  by_cases h : x₀ = 0 ∧ x₁ = 0
  · rw [hypotNorm_eq_zero_iff.mpr h, RCLike.ofReal_zero, zero_mul, sub_eq_zero.mp h.1,
      sub_eq_zero.mp h.2]; ring
  · have hr : (hypotNorm x₀ x₁ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne h).ne'
    have hcQ : (typeOneTop A U ρ).cQ = x₀ / (hypotNorm x₀ x₁ : 𝕜) := by
      rw [typeOneTop_cQ, elimLeftBottom_def]
      split_ifs with h0
      · exact absurd h0 h
      · rfl
    have hsQ : (typeOneTop A U ρ).sQ = x₁ / (hypotNorm x₀ x₁ : 𝕜) := by
      rw [typeOneTop_sQ, elimLeftBottom_def]
      split_ifs with h0
      · exact absurd h0 h
      · rfl
    rw [typeOneTop_U'_s_zero, hcQ, hsQ]
    calc
      (hypotNorm x₀ x₁ : 𝕜) * (-(x₁ / (hypotNorm x₀ x₁ : 𝕜)) * U.c 0 +
          x₀ / (hypotNorm x₀ x₁ : 𝕜) * U.s 0) =
        -((hypotNorm x₀ x₁ : 𝕜) * (x₁ / (hypotNorm x₀ x₁ : 𝕜))) * U.c 0 +
          ((hypotNorm x₀ x₁ : 𝕜) * (x₀ / (hypotNorm x₀ x₁ : 𝕜))) * U.s 0 := by ring
      _ = -x₁ * U.c 0 + x₀ * U.s 0 := by rw [mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr]
      _ = A 0 0 * U.s 0 - A 1 0 * U.c 0 := by simp only [x₀, x₁]; ring

/-- Invariance of `A 0 0 * U.s 0 - A 1 0 * U.c 0` under `typeOneTop`. -/
theorem typeOneTop_det_col_zero_invariant :
    (typeOneTop A U ρ).A' 0 0 * (typeOneTop A U ρ).U'.s 0 -
        (typeOneTop A U ρ).A' 1 0 * (typeOneTop A U ρ).U'.c 0 =
      A 0 0 * U.s 0 - A 1 0 * U.c 0 := by
  have hA0 : (typeOneTop A U ρ).A' 0 0 =
      star (typeOneTop A U ρ).cQ * A 0 0 + star (typeOneTop A U ρ).sQ * A 1 0 := by
    rw [typeOneTop_A', conjTranspose_coreMatrix_zero_mul_zero]
  have hA1 : (typeOneTop A U ρ).A' 1 0 =
      -(typeOneTop A U ρ).sQ * A 0 0 + (typeOneTop A U ρ).cQ * A 1 0 := by
    rw [typeOneTop_A', conjTranspose_coreMatrix_zero_mul_one]
  rw [hA0, hA1, typeOneTop_U'_c_zero, typeOneTop_U'_s_zero]
  linear_combination (A 0 0 * U.s 0 - A 1 0 * U.c 0) * typeOneTop_unitary A U ρ

/-- `typeOneTop` leaves every row `k.succ.succ` (`k : Fin n`) of `A` unchanged. -/
theorem typeOneTop_A'_apply_succ_succ (k : Fin n) (j : Fin (n + 2)) :
    (typeOneTop A U ρ).A' k.succ.succ j = A k.succ.succ j := by
  have hne0 : (k.succ.succ : Fin (n + 2)) ≠ (0 : Fin (n + 1)).castSucc := Fin.succ_ne_zero _
  have hne1 : (k.succ.succ : Fin (n + 2)) ≠ (0 : Fin (n + 1)).succ :=
    Fin.succ_inj.ne.mpr (Fin.succ_ne_zero _)
  rw [typeOneTop_A', conjTranspose_coreMatrix,
    (isCoreAt_coreMatrix (0 : Fin (n + 1)) _ _).mul_apply_of_ne A hne0 hne1 j]

/-- `typeOneTop` leaves every subdiagonal entry `k.succ` (`k : Fin n`) of `A` unchanged. -/
@[grind =]
theorem typeOneTop_A'_subdiag_succ (k : Fin n) :
    (typeOneTop A U ρ).A' k.succ.succ k.succ.castSucc = A k.succ.succ k.succ.castSucc :=
  typeOneTop_A'_apply_succ_succ A U ρ k k.succ.castSucc

@[simp, grind =]
theorem typeOneTop_U'_tail : (typeOneTop A U ρ).U'.tail = U.tail := by
  dsimp only [typeOneTop]; exact U.fuseTop_tail _ _ _

@[simp, grind =]
theorem typeOneTop_U'_c_succ (k : Fin n) : (typeOneTop A U ρ).U'.c k.succ = U.c k.succ := by
  rw [← (typeOneTop A U ρ).U'.tail_c, typeOneTop_U'_tail, U.tail_c]

@[simp, grind =]
theorem typeOneTop_U'_s_succ (k : Fin n) : (typeOneTop A U ρ).U'.s k.succ = U.s k.succ := by
  rw [← (typeOneTop A U ρ).U'.tail_s, typeOneTop_U'_tail, U.tail_s]

theorem typeOneTop_U'_toMatrix_subdiag_succ (k : Fin n) :
    (typeOneTop A U ρ).U'.toMatrix k.succ.succ k.succ.castSucc =
      U.toMatrix k.succ.succ k.succ.castSucc := by
  rw [(typeOneTop A U ρ).U'.toMatrix_subdiag, U.toMatrix_subdiag, typeOneTop_U'_s_succ]

/-- `typeOneTop` preserves `HasHomogPole` at every remaining index `k.succ` (`k : Fin n`). -/
@[grind =]
theorem typeOneTop_hasHomogPole_succ_iff (k : Fin n) (α β : 𝕜) :
    HasHomogPole (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix k.succ α β ↔
      HasHomogPole A U.toMatrix k.succ α β := by
  rw [hasHomogPole_iff, hasHomogPole_iff, typeOneTop_A'_subdiag_succ,
    typeOneTop_U'_toMatrix_subdiag_succ]

/-- `typeOneTop` preserves `HasRegularSubdiag` at every remaining index `k.succ` (`k : Fin n`). -/
@[grind =]
theorem typeOneTop_hasRegularSubdiag_succ_iff (k : Fin n) :
    HasRegularSubdiag (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix k.succ ↔
      HasRegularSubdiag A U.toMatrix k.succ := by
  rw [hasRegularSubdiag_iff, hasRegularSubdiag_iff, typeOneTop_A'_subdiag_succ,
    typeOneTop_U'_toMatrix_subdiag_succ]

/-- `typeOneTop` preserves `subdiagPole` at every remaining index `k.succ` (`k : Fin n`). -/
@[grind =]
theorem typeOneTop_subdiagPole_succ (k : Fin n) :
    subdiagPole (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix k.succ =
      subdiagPole A U.toMatrix k.succ := by
  rw [subdiagPole_def, subdiagPole_def, typeOneTop_A'_subdiag_succ,
    typeOneTop_U'_toMatrix_subdiag_succ]

/-- `typeOneTop` preserves `projPole` at every remaining index `k.succ` (`k : Fin n`). -/
@[grind =]
theorem typeOneTop_projPole_succ (k : Fin n) :
    projPole (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix k.succ =
      projPole A U.toMatrix k.succ := by
  have hU := typeOneTop_U'_toMatrix_subdiag_succ A U ρ k
  by_cases hb : U.toMatrix k.succ.succ k.succ.castSucc = 0
  · rw [projPole_of_eq_zero (hU.trans hb), projPole_of_eq_zero hb]
  · have hb' : (typeOneTop A U ρ).U'.toMatrix k.succ.succ k.succ.castSucc ≠ 0 := by rwa [hU]
    rw [projPole_of_ne_zero hb', projPole_of_ne_zero hb, typeOneTop_subdiagPole_succ]

end TypeOneTopAPI

/-- `typeOneTop` preserves upper Hessenberg structure of `A`. -/
theorem typeOneTop_isUpperHessenberg {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (typeOneTop A U ρ).A'.IsUpperHessenberg := by
  rw [typeOneTop_A', conjTranspose_coreMatrix]
  exact (isCoreAt_coreMatrix (0 : Fin (n + 1)) _ _).isUpperHessenberg_left_mul_of_val_zero rfl hA

/-- When `A` is upper Hessenberg, `typeOneTop` preserves `IsUnitaryHessenbergPencil`. -/
theorem typeOneTop_isUnitaryHessenbergPencil {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    IsUnitaryHessenbergPencil (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨typeOneTop_isUpperHessenberg hA U ρ, (typeOneTop A U ρ).U'.isUpperHessenberg,
    (typeOneTop A U ρ).U'.mem_unitaryGroup⟩

theorem typeOneTop_conjTranspose_mulVec_typeOneTopVec
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ)ᴴ *ᵥ
        typeOneTopVec A U ρ =
      (hypotNorm (typeOneTopVec A U ρ 0) (typeOneTopVec A U ρ 1) : 𝕜) • Pi.single 0 1 := by
  rw [typeOneTop_cQ, typeOneTop_sQ, typeOneTopVec_def]
  exact conjTranspose_coreMatrix_elimLeftBottom_mulVec_evalPencil hA U ρ

/-- When `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`, the shifted top pair is nonzero for every `ρ : 𝕜`. -/
theorem typeOneTop_vec_ne_zero_of_indep {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0) (ρ : 𝕜) :
    A 0 0 - ρ * U.c 0 ≠ 0 ∨ A 1 0 - ρ * U.s 0 ≠ 0 := by
  have hsub : A 0 0 * U.s 0 - A 1 0 * U.c 0 ≠ 0 := sub_ne_zero.mpr hnd
  rw [← hypotNorm_mul_typeOneTop_s_zero A U ρ] at hsub
  have hr := left_ne_zero_of_mul hsub
  rwa [Ne, RCLike.ofReal_eq_zero, hypotNorm_eq_zero_iff, not_and_or] at hr

/-- When `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`, `(typeOneTop A U ρ).U'.s 0 ≠ 0` for every `ρ : 𝕜`. -/
theorem typeOneTop_s_zero_ne_zero_of_indep {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0) (ρ : 𝕜) :
    (typeOneTop A U ρ).U'.s 0 ≠ 0 := by
  have hsub : A 0 0 * U.s 0 - A 1 0 * U.c 0 ≠ 0 := sub_ne_zero.mpr hnd
  rw [← hypotNorm_mul_typeOneTop_s_zero A U ρ] at hsub
  exact right_ne_zero_of_mul hsub

/-- When `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`, the updated top subdiagonal pair is regular. -/
theorem typeOneTop_hasRegularSubdiag_zero_of_indep {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0) (ρ : 𝕜) :
    HasRegularSubdiag (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix 0 := by
  rw [hasRegularSubdiag_iff, (typeOneTop A U ρ).U'.toMatrix_subdiag]
  exact Or.inr (typeOneTop_s_zero_ne_zero_of_indep hnd ρ)

/-- When `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`, `typeOneTop A U ρ` sets `subdiagPole ... 0 = ρ`. -/
theorem typeOneTop_subdiagPole_zero_of_indep {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0) (ρ : 𝕜) :
    subdiagPole (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix 0 = ρ := by
  have hb : (typeOneTop A U ρ).U'.toMatrix (0 : Fin (n + 1)).succ (0 : Fin (n + 1)).castSucc ≠ 0 :=
    by rw [(typeOneTop A U ρ).U'.toMatrix_subdiag]; exact typeOneTop_s_zero_ne_zero_of_indep hnd ρ
  exact (subdiagPole_eq_iff hb).mpr (typeOneTop_apply_one_zero A U ρ)

/-- When `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`, `typeOneTop A U ρ` sets `projPole ... 0 = ↑ρ`. -/
theorem typeOneTop_projPole_zero_of_indep {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0) (ρ : 𝕜) :
    projPole (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix 0 = ↑ρ := by
  rw [projPole_eq_coe_iff, (typeOneTop A U ρ).U'.toMatrix_subdiag]
  exact ⟨typeOneTop_s_zero_ne_zero_of_indep hnd ρ, typeOneTop_subdiagPole_zero_of_indep hnd ρ⟩

/-- `typeOneTop` preserves the top column-independence condition `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`. -/
theorem typeOneTop_indep_preserved {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0) (ρ : 𝕜) :
    (typeOneTop A U ρ).A' 0 0 * (typeOneTop A U ρ).U'.s 0 ≠
      (typeOneTop A U ρ).A' 1 0 * (typeOneTop A U ρ).U'.c 0 := by
  rw [← sub_ne_zero, typeOneTop_det_col_zero_invariant A U ρ, sub_ne_zero]; exact hnd

/-- For `U = DescendingCores.one (n + 1) 𝕜`, any `A` with `A 1 0 ≠ 0` satisfies top nondegeneracy,
so `typeOneTop` inserts `ρ` as a finite regular first pole for every `ρ : 𝕜`. -/
theorem typeOneTop_projPole_zero_one_of_subdiag_ne_zero
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA10 : A 1 0 ≠ 0) (ρ : 𝕜) :
    let res := typeOneTop A (DescendingCores.one (n + 1) 𝕜) ρ
    res.U'.s 0 ≠ 0 ∧ HasRegularSubdiag res.A' res.U'.toMatrix 0 ∧
      subdiagPole res.A' res.U'.toMatrix 0 = ρ ∧
      projPole res.A' res.U'.toMatrix 0 = ↑ρ := by
  have hc0 : (DescendingCores.one (n + 1) 𝕜).c 0 = 1 := by
    rw [← (DescendingCores.one (n + 1) 𝕜).toMatrix_apply_zero_zero, DescendingCores.one_toMatrix,
      Matrix.one_apply_eq]
  have hs0 : (DescendingCores.one (n + 1) 𝕜).s 0 = 0 := by
    have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (n + 1))
    rw [← (DescendingCores.one (n + 1) 𝕜).toMatrix_apply_one_zero, DescendingCores.one_toMatrix,
      Matrix.one_apply_ne h10]
  have hnd : A 0 0 * (DescendingCores.one (n + 1) 𝕜).s 0 ≠
      A 1 0 * (DescendingCores.one (n + 1) 𝕜).c 0 := by
    rw [hc0, hs0, mul_zero, mul_one]; exact hA10.symm
  exact ⟨typeOneTop_s_zero_ne_zero_of_indep hnd ρ,
    typeOneTop_hasRegularSubdiag_zero_of_indep hnd ρ,
    typeOneTop_subdiagPole_zero_of_indep hnd ρ,
    typeOneTop_projPole_zero_of_indep hnd ρ⟩

end TypeOneTopMove

/-! ### 2. Moves of Type I at the Bottom of the Pencil -/

section DescendingCoresTriangular

variable {m : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- `U.toMatrix` is upper triangular if and only if all sine parameters `U.s k` vanish. -/
theorem DescendingCores.isUpperTriangular_toMatrix_iff (U : DescendingCores m 𝕜) :
    U.toMatrix.IsUpperTriangular ↔ ∀ k : Fin m, U.s k = 0 := by
  constructor
  · intro hT k; rw [← U.toMatrix_subdiag k]; exact hT Fin.castSucc_lt_succ
  · intro hs i j hij
    change (j : ℕ) < (i : ℕ) at hij
    by_cases hgt : (j : ℕ) + 1 < (i : ℕ)
    · exact (Matrix.isUpperHessenberg_fin_iff.mp U.isUpperHessenberg) i j hgt
    · have hik : (i : ℕ) = (j : ℕ) + 1 := by omega
      let k : Fin m := ⟨(j : ℕ), by have := i.isLt; omega⟩
      have hj : k.castSucc = j := Fin.ext rfl
      have hi : k.succ = i := Fin.ext (by simp [k, hik])
      rw [← hi, ← hj, U.toMatrix_subdiag k, hs k]

/-- If all sine parameters of `U : DescendingCores m 𝕜` vanish, then `U.toMatrix` is diagonal. -/
theorem DescendingCores.isDiag_toMatrix_of_s_eq_zero {U : DescendingCores m 𝕜}
    (hs : ∀ k : Fin m, U.s k = 0) : U.toMatrix.IsDiag :=
  isDiag_of_isUpperTriangular_of_mem_unitaryGroup
    (U.isUpperTriangular_toMatrix_iff.mpr hs) U.mem_unitaryGroup

end DescendingCoresTriangular

section TypeOneBottomMove

/-- Output of a Type I pole-insertion move at the bottom of an `(n + 2) × (n + 2)` unitary
Hessenberg pencil `(A, U.toMatrix)`. -/
structure TypeOneBottomResult (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Updated left pencil matrix `A * coreMatrix (Fin.last n) cZ sZ`. -/
  A' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Updated descending core chain obtained by fusing `coreMatrix (Fin.last n) cZ sZ` into factor
  `Fin.last n`. -/
  U' : DescendingCores (n + 1) 𝕜
  /-- Cosine parameter of `Z = coreMatrix (Fin.last n) cZ sZ`. -/
  cZ : 𝕜
  /-- Sine parameter of `Z = coreMatrix (Fin.last n) cZ sZ`. -/
  sZ : 𝕜

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Homogeneous Type I move at the bottom of an `(n + 2) × (n + 2)` pencil `(A, U.toMatrix)`,
inserting homogeneous pole `(α, β)` at subdiagonal index `Fin.last n`. -/
noncomputable def typeOneBottomHomog (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (α β : 𝕜) : TypeOneBottomResult n 𝕜 :=
  let y₀ := β * A (Fin.last (n + 1)) (Fin.last n).castSucc - α * U.s (Fin.last n)
  let y₁ := β * A (Fin.last (n + 1)) (Fin.last (n + 1)) - α * star (U.c (Fin.last n))
  let p := elimRightLeft y₀ y₁
  have hp : p.1 * star p.1 + p.2 * star p.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimRightLeft _ _)
  { A' := A * coreMatrix (Fin.last n) p.1 p.2
    U' := U.fuseBottom p.1 p.2 hp
    cZ := p.1
    sZ := p.2 }

/-- Type I move at the bottom replacing the bottom pole by a finite pole `τ : 𝕜`. -/
noncomputable def typeOneBottom (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (τ : 𝕜) : TypeOneBottomResult n 𝕜 :=
  typeOneBottomHomog A U τ 1

/-- Type I move at the bottom replacing the bottom pole by `∞` (`(α, β) = (1, 0)`). -/
noncomputable def typeOneBottomInf (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) : TypeOneBottomResult n 𝕜 :=
  typeOneBottomHomog A U 1 0

section TypeOneBottomAPI

variable (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜)

theorem typeOneBottomHomog_def (α β : 𝕜) :
    typeOneBottomHomog A U α β =
      let y₀ := β * A (Fin.last (n + 1)) (Fin.last n).castSucc - α * U.s (Fin.last n)
      let y₁ := β * A (Fin.last (n + 1)) (Fin.last (n + 1)) - α * star (U.c (Fin.last n))
      let p := elimRightLeft y₀ y₁
      have hp : p.1 * star p.1 + p.2 * star p.2 = 1 :=
        coreUnitary_iff_norm_sq.mpr (norm_sq_elimRightLeft _ _)
      { A' := A * coreMatrix (Fin.last n) p.1 p.2
        U' := U.fuseBottom p.1 p.2 hp
        cZ := p.1
        sZ := p.2 } := by rfl

theorem typeOneBottom_def (τ : 𝕜) : typeOneBottom A U τ = typeOneBottomHomog A U τ 1 := by rfl

theorem typeOneBottomInf_def : typeOneBottomInf A U = typeOneBottomHomog A U 1 0 := by rfl

theorem typeOneBottomHomog_cZ (α β : 𝕜) :
    (typeOneBottomHomog A U α β).cZ =
      (elimRightLeft (β * A (Fin.last (n + 1)) (Fin.last n).castSucc - α * U.s (Fin.last n))
        (β * A (Fin.last (n + 1)) (Fin.last (n + 1)) - α * star (U.c (Fin.last n)))).1 := by rfl

theorem typeOneBottomHomog_sZ (α β : 𝕜) :
    (typeOneBottomHomog A U α β).sZ =
      (elimRightLeft (β * A (Fin.last (n + 1)) (Fin.last n).castSucc - α * U.s (Fin.last n))
        (β * A (Fin.last (n + 1)) (Fin.last (n + 1)) - α * star (U.c (Fin.last n)))).2 := by rfl

theorem typeOneBottomHomog_A' (α β : 𝕜) :
    (typeOneBottomHomog A U α β).A' =
      A * coreMatrix (Fin.last n) (typeOneBottomHomog A U α β).cZ
        (typeOneBottomHomog A U α β).sZ := by rfl

/-- Unit-norm identity for `(cZ, sZ)` produced by `typeOneBottomHomog`. -/
@[grind =]
theorem typeOneBottomHomog_unitary (α β : 𝕜) :
    (typeOneBottomHomog A U α β).cZ * star (typeOneBottomHomog A U α β).cZ +
      (typeOneBottomHomog A U α β).sZ * star (typeOneBottomHomog A U α β).sZ = 1 := by
  exact coreUnitary_iff_norm_sq.mpr (norm_sq_elimRightLeft _ _)

theorem typeOneBottomHomog_coreMatrix_mem_unitaryGroup (α β : 𝕜) :
    coreMatrix (Fin.last n) (typeOneBottomHomog A U α β).cZ (typeOneBottomHomog A U α β).sZ ∈
      Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  coreMatrix_mem_unitaryGroup (Fin.last n) (typeOneBottomHomog_unitary A U α β)

/-- Exact matrix identity `res.U'.toMatrix = U.toMatrix * coreMatrix (Fin.last n) res.cZ res.sZ`. -/
theorem typeOneBottomHomog_U'_toMatrix (α β : 𝕜) :
    (typeOneBottomHomog A U α β).U'.toMatrix =
      U.toMatrix * coreMatrix (Fin.last n) (typeOneBottomHomog A U α β).cZ
        (typeOneBottomHomog A U α β).sZ := by
  dsimp only [typeOneBottomHomog]; exact U.fuseBottom_toMatrix _ _ _

/-- `typeOneBottomHomog` produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem typeOneBottomHomog_areUnitarilyEquiv (α β : 𝕜) :
    AreUnitarilyEquiv A U.toMatrix (typeOneBottomHomog A U α β).A'
      (typeOneBottomHomog A U α β).U'.toMatrix := by
  rw [typeOneBottomHomog_A', typeOneBottomHomog_U'_toMatrix]
  exact areUnitarilyEquiv_mul_right A U.toMatrix
    (typeOneBottomHomog_coreMatrix_mem_unitaryGroup A U α β)

theorem typeOneBottom_areUnitarilyEquiv (τ : 𝕜) :
    AreUnitarilyEquiv A U.toMatrix (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix := by
  rw [typeOneBottom_def]; exact typeOneBottomHomog_areUnitarilyEquiv A U τ 1

theorem typeOneBottomInf_areUnitarilyEquiv :
    AreUnitarilyEquiv A U.toMatrix (typeOneBottomInf A U).A' (typeOneBottomInf A U).U'.toMatrix :=
  by rw [typeOneBottomInf_def]; exact typeOneBottomHomog_areUnitarilyEquiv A U 1 0

theorem typeOneBottomHomog_U'_s_last (α β : 𝕜) :
    (typeOneBottomHomog A U α β).U'.s (Fin.last n) =
      U.s (Fin.last n) * (typeOneBottomHomog A U α β).cZ +
        star (U.c (Fin.last n)) * (typeOneBottomHomog A U α β).sZ := by
  have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [← (typeOneBottomHomog A U α β).U'.toMatrix_subdiag (Fin.last n),
    typeOneBottomHomog_U'_toMatrix, (isCoreAt_coreMatrix (Fin.last n) _ _).apply_mul_castSucc,
    coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_succ_castSucc,
    U.toMatrix_subdiag (Fin.last n), h1, U.toMatrix_apply_last_last]

theorem typeOneBottomHomog_U'_c_last (α β : 𝕜) :
    (typeOneBottomHomog A U α β).U'.c (Fin.last n) =
      U.c (Fin.last n) * (typeOneBottomHomog A U α β).cZ -
        star (U.s (Fin.last n)) * (typeOneBottomHomog A U α β).sZ := by
  have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
  refine star_injective ?_
  rw [← (typeOneBottomHomog A U α β).U'.toMatrix_apply_last_last,
    typeOneBottomHomog_U'_toMatrix, ← h1,
    (isCoreAt_coreMatrix (Fin.last n) _ _).apply_mul_succ,
    coreMatrix_apply_castSucc_succ, coreMatrix_apply_succ_succ,
    U.toMatrix_subdiag (Fin.last n), h1, U.toMatrix_apply_last_last]
  simp only [star_sub, star_mul, star_star]; ring

/-- Unconditional homogeneous pole insertion at `Fin.last n` after `typeOneBottomHomog A U α β`. -/
theorem typeOneBottomHomog_hasHomogPole_last (α β : 𝕜) :
    HasHomogPole (typeOneBottomHomog A U α β).A' (typeOneBottomHomog A U α β).U'.toMatrix
      (Fin.last n) α β := by
  rw [hasHomogPole_iff]
  have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
  set y₀ := β * A (Fin.last (n + 1)) (Fin.last n).castSucc - α * U.s (Fin.last n)
  set y₁ := β * A (Fin.last (n + 1)) (Fin.last (n + 1)) - α * star (U.c (Fin.last n))
  set p := elimRightLeft y₀ y₁
  have hA_sub : (typeOneBottomHomog A U α β).A' (Fin.last n).succ (Fin.last n).castSucc =
      A (Fin.last (n + 1)) (Fin.last n).castSucc * p.1 +
        A (Fin.last (n + 1)) (Fin.last (n + 1)) * p.2 := by
    rw [typeOneBottomHomog_A', (isCoreAt_coreMatrix (Fin.last n) _ _).apply_mul_castSucc,
      coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_succ_castSucc, h1,
      typeOneBottomHomog_cZ, typeOneBottomHomog_sZ]
  have hU_sub : (typeOneBottomHomog A U α β).U'.toMatrix (Fin.last n).succ (Fin.last n).castSucc =
      U.s (Fin.last n) * p.1 + star (U.c (Fin.last n)) * p.2 := by
    rw [(typeOneBottomHomog A U α β).U'.toMatrix_subdiag, typeOneBottomHomog_U'_s_last,
      typeOneBottomHomog_cZ, typeOneBottomHomog_sZ]
  have hact : (![y₀, y₁] ᵥ* coreBlock p.1 p.2) 0 = 0 := by
    rw [vecMul_coreBlock_elimRightLeft]; rfl
  have hy : y₀ * p.1 + y₁ * p.2 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hact
  rw [hA_sub, hU_sub, ← sub_eq_zero]; linear_combination hy

theorem typeOneBottom_hasHomogPole_last (τ : 𝕜) :
    HasHomogPole (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix (Fin.last n) τ 1 := by
  rw [typeOneBottom_def]; exact typeOneBottomHomog_hasHomogPole_last A U τ 1

theorem typeOneBottomInf_hasHomogPole_last :
    HasHomogPole (typeOneBottomInf A U).A' (typeOneBottomInf A U).U'.toMatrix (Fin.last n) 1 0 := by
  rw [typeOneBottomInf_def]; exact typeOneBottomHomog_hasHomogPole_last A U 1 0

/-- Unconditional product identity relating `hypotNorm` of the active bottom row, the updated bottom
sine `res.U'.s (Fin.last n)`, and `β` times the `2 × 2` bottom-row determinant. -/
theorem hypotNorm_mul_typeOneBottomHomog_s_last (α β : 𝕜) :
    let y₀ := β * A (Fin.last (n + 1)) (Fin.last n).castSucc - α * U.s (Fin.last n)
    let y₁ := β * A (Fin.last (n + 1)) (Fin.last (n + 1)) - α * star (U.c (Fin.last n))
    (hypotNorm y₀ y₁ : 𝕜) * (typeOneBottomHomog A U α β).U'.s (Fin.last n) =
      β * (A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n) -
        A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n))) := by
  intro y₀ y₁
  by_cases h : y₀ = 0 ∧ y₁ = 0
  · have hy0 := sub_eq_zero.mp h.1
    have hy1 := sub_eq_zero.mp h.2
    rw [hypotNorm_eq_zero_iff.mpr h, RCLike.ofReal_zero, zero_mul]
    calc
      0 = (α * star (U.c (Fin.last n))) * U.s (Fin.last n) -
            (α * U.s (Fin.last n)) * star (U.c (Fin.last n)) := by ring
      _ = (β * A (Fin.last (n + 1)) (Fin.last (n + 1))) * U.s (Fin.last n) -
            (β * A (Fin.last (n + 1)) (Fin.last n).castSucc) * star (U.c (Fin.last n)) := by
          rw [← hy1, ← hy0]
      _ = β * (A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n) -
            A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n))) := by ring
  · have hr : (hypotNorm y₀ y₁ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne h).ne'
    have hcZ : (typeOneBottomHomog A U α β).cZ = y₁ / (hypotNorm y₀ y₁ : 𝕜) := by
      rw [typeOneBottomHomog_cZ, elimRightLeft_def]
      split_ifs with h0
      · exact absurd h0 h
      · rfl
    have hsZ : (typeOneBottomHomog A U α β).sZ = -y₀ / (hypotNorm y₀ y₁ : 𝕜) := by
      rw [typeOneBottomHomog_sZ, elimRightLeft_def]
      split_ifs with h0
      · exact absurd h0 h
      · rfl
    rw [typeOneBottomHomog_U'_s_last, hcZ, hsZ]
    calc
      (hypotNorm y₀ y₁ : 𝕜) * (U.s (Fin.last n) * (y₁ / (hypotNorm y₀ y₁ : 𝕜)) +
          star (U.c (Fin.last n)) * (-y₀ / (hypotNorm y₀ y₁ : 𝕜))) =
        U.s (Fin.last n) * ((hypotNorm y₀ y₁ : 𝕜) * (y₁ / (hypotNorm y₀ y₁ : 𝕜))) +
          star (U.c (Fin.last n)) * ((hypotNorm y₀ y₁ : 𝕜) * (-y₀ / (hypotNorm y₀ y₁ : 𝕜))) := by
        ring
      _ = U.s (Fin.last n) * y₁ + star (U.c (Fin.last n)) * (-y₀) := by
        rw [mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr]
      _ = β * (A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n) -
            A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n))) := by
        simp only [y₀, y₁]; ring

/-- Invariance of the `2 × 2` bottom-row determinant under `typeOneBottomHomog`. -/
theorem typeOneBottomHomog_det_row_last_invariant (α β : 𝕜) :
    let res := typeOneBottomHomog A U α β
    res.A' (Fin.last (n + 1)) (Fin.last n).castSucc * star (res.U'.c (Fin.last n)) -
        res.A' (Fin.last (n + 1)) (Fin.last (n + 1)) * res.U'.s (Fin.last n) =
      A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) -
        A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n) := by
  intro res
  have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
  have hA0 : res.A' (Fin.last (n + 1)) (Fin.last n).castSucc =
      A (Fin.last (n + 1)) (Fin.last n).castSucc * res.cZ +
        A (Fin.last (n + 1)) (Fin.last (n + 1)) * res.sZ := by
    rw [typeOneBottomHomog_A', (isCoreAt_coreMatrix (Fin.last n) _ _).apply_mul_castSucc,
      coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_succ_castSucc, h1]
  have hA1 : res.A' (Fin.last (n + 1)) (Fin.last (n + 1)) =
      A (Fin.last (n + 1)) (Fin.last n).castSucc * (-star res.sZ) +
        A (Fin.last (n + 1)) (Fin.last (n + 1)) * star res.cZ := by
    rw [typeOneBottomHomog_A', ← h1, (isCoreAt_coreMatrix (Fin.last n) _ _).apply_mul_succ,
      coreMatrix_apply_castSucc_succ, coreMatrix_apply_succ_succ]
  have hUc : star (res.U'.c (Fin.last n)) =
      star (U.c (Fin.last n)) * star res.cZ - U.s (Fin.last n) * star res.sZ := by
    dsimp only [res]; rw [typeOneBottomHomog_U'_c_last]; simp only [star_sub, star_mul, star_star]
    ring
  rw [hA0, hA1, hUc, typeOneBottomHomog_U'_s_last]
  linear_combination (A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) -
    A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n)) *
    typeOneBottomHomog_unitary A U α β

/-- Unconditionally (for every `A` and `U`), `(typeOneBottomInf A U).U'.s (Fin.last n) = 0`. -/
@[simp, grind =]
theorem typeOneBottomInf_U'_s_last : (typeOneBottomInf A U).U'.s (Fin.last n) = 0 := by
  rw [typeOneBottomInf_def]
  have hprod := hypotNorm_mul_typeOneBottomHomog_s_last A U 1 0
  dsimp only at hprod; simp only [zero_mul, zero_sub, one_mul] at hprod
  have hsq : hypotNorm (-U.s (Fin.last n)) (-star (U.c (Fin.last n))) ^ 2 = 1 := by
    rw [sq_hypotNorm, norm_neg, norm_neg, norm_star, add_comm]
    exact coreUnitary_iff_norm_sq.mp (U.unitary (Fin.last n))
  have hr_ne : (hypotNorm (-U.s (Fin.last n)) (-star (U.c (Fin.last n))) : 𝕜) ≠ 0 := by
    rw [Ne, RCLike.ofReal_eq_zero]; intro h0; rw [h0] at hsq; norm_num at hsq
  exact (mul_eq_zero.mp hprod).resolve_left hr_ne

/-- Unconditionally (for every `A` and `U`), `typeOneBottomInf A U` sets the bottom projective pole
to `⊤` (`∞`). -/
@[grind =]
theorem typeOneBottomInf_projPole_last :
    projPole (typeOneBottomInf A U).A' (typeOneBottomInf A U).U'.toMatrix (Fin.last n) = ⊤ := by
  refine projPole_of_eq_zero ?_
  rw [(typeOneBottomInf A U).U'.toMatrix_subdiag, typeOneBottomInf_U'_s_last]

/-- `typeOneBottomHomog` leaves every column `k.castSucc.castSucc` (`k : Fin n`) of `A`
unchanged. -/
theorem typeOneBottomHomog_A'_apply_castSucc_castSucc (α β : 𝕜) (i : Fin (n + 2)) (k : Fin n) :
    (typeOneBottomHomog A U α β).A' i k.castSucc.castSucc = A i k.castSucc.castSucc := by
  have hne0 : (k.castSucc.castSucc : Fin (n + 2)) ≠ (Fin.last n).castSucc :=
    Fin.castSucc_inj.ne.mpr (Fin.castSucc_lt_last k).ne
  have hne1 : (k.castSucc.castSucc : Fin (n + 2)) ≠ (Fin.last n).succ :=
    (Fin.castSucc_lt_last k.castSucc).ne
  rw [typeOneBottomHomog_A', (isCoreAt_coreMatrix (Fin.last n) _ _).apply_mul_of_ne A i hne0 hne1]

@[simp, grind =]
theorem typeOneBottomHomog_A'_subdiag_castSucc (α β : 𝕜) (k : Fin n) :
    (typeOneBottomHomog A U α β).A' k.castSucc.succ k.castSucc.castSucc =
      A k.castSucc.succ k.castSucc.castSucc :=
  typeOneBottomHomog_A'_apply_castSucc_castSucc A U α β k.castSucc.succ k

@[simp, grind =]
theorem typeOneBottomHomog_U'_init (α β : 𝕜) :
    (typeOneBottomHomog A U α β).U'.init = U.init := by
  dsimp only [typeOneBottomHomog]; exact U.fuseBottom_init _ _ _

@[simp, grind =]
theorem typeOneBottomHomog_U'_c_castSucc (α β : 𝕜) (k : Fin n) :
    (typeOneBottomHomog A U α β).U'.c k.castSucc = U.c k.castSucc := by
  rw [← (typeOneBottomHomog A U α β).U'.init_c, typeOneBottomHomog_U'_init, U.init_c]

@[simp, grind =]
theorem typeOneBottomHomog_U'_s_castSucc (α β : 𝕜) (k : Fin n) :
    (typeOneBottomHomog A U α β).U'.s k.castSucc = U.s k.castSucc := by
  rw [← (typeOneBottomHomog A U α β).U'.init_s, typeOneBottomHomog_U'_init, U.init_s]

theorem typeOneBottomHomog_U'_toMatrix_subdiag_castSucc (α β : 𝕜) (k : Fin n) :
    (typeOneBottomHomog A U α β).U'.toMatrix k.castSucc.succ k.castSucc.castSucc =
      U.toMatrix k.castSucc.succ k.castSucc.castSucc := by
  rw [(typeOneBottomHomog A U α β).U'.toMatrix_subdiag, U.toMatrix_subdiag,
    typeOneBottomHomog_U'_s_castSucc]

/-- `typeOneBottomHomog` preserves `HasHomogPole` at every earlier index `k.castSucc`. -/
@[grind =]
theorem typeOneBottomHomog_hasHomogPole_castSucc_iff (α β γ δ : 𝕜) (k : Fin n) :
    HasHomogPole (typeOneBottomHomog A U α β).A' (typeOneBottomHomog A U α β).U'.toMatrix
        k.castSucc γ δ ↔
      HasHomogPole A U.toMatrix k.castSucc γ δ := by
  rw [hasHomogPole_iff, hasHomogPole_iff, typeOneBottomHomog_A'_subdiag_castSucc,
    typeOneBottomHomog_U'_toMatrix_subdiag_castSucc]

/-- `typeOneBottomHomog` preserves `HasRegularSubdiag` at every earlier index `k.castSucc`. -/
@[grind =]
theorem typeOneBottomHomog_hasRegularSubdiag_castSucc_iff (α β : 𝕜) (k : Fin n) :
    HasRegularSubdiag (typeOneBottomHomog A U α β).A' (typeOneBottomHomog A U α β).U'.toMatrix
        k.castSucc ↔
      HasRegularSubdiag A U.toMatrix k.castSucc := by
  rw [hasRegularSubdiag_iff, hasRegularSubdiag_iff, typeOneBottomHomog_A'_subdiag_castSucc,
    typeOneBottomHomog_U'_toMatrix_subdiag_castSucc]

/-- `typeOneBottomHomog` preserves `subdiagPole` at every earlier index `k.castSucc`. -/
@[grind =]
theorem typeOneBottomHomog_subdiagPole_castSucc (α β : 𝕜) (k : Fin n) :
    subdiagPole (typeOneBottomHomog A U α β).A' (typeOneBottomHomog A U α β).U'.toMatrix
        k.castSucc =
      subdiagPole A U.toMatrix k.castSucc := by
  rw [subdiagPole_def, subdiagPole_def, typeOneBottomHomog_A'_subdiag_castSucc,
    typeOneBottomHomog_U'_toMatrix_subdiag_castSucc]

/-- `typeOneBottomHomog` preserves `projPole` at every earlier index `k.castSucc`. -/
@[grind =]
theorem typeOneBottomHomog_projPole_castSucc (α β : 𝕜) (k : Fin n) :
    projPole (typeOneBottomHomog A U α β).A' (typeOneBottomHomog A U α β).U'.toMatrix k.castSucc =
      projPole A U.toMatrix k.castSucc := by
  have hU := typeOneBottomHomog_U'_toMatrix_subdiag_castSucc A U α β k
  by_cases hb : U.toMatrix k.castSucc.succ k.castSucc.castSucc = 0
  · rw [projPole_of_eq_zero (hU.trans hb), projPole_of_eq_zero hb]
  · have hb' : (typeOneBottomHomog A U α β).U'.toMatrix k.castSucc.succ k.castSucc.castSucc ≠ 0 :=
      by rwa [hU]
    rw [projPole_of_ne_zero hb', projPole_of_ne_zero hb, typeOneBottomHomog_subdiagPole_castSucc]

theorem typeOneBottom_projPole_castSucc (τ : 𝕜) (k : Fin n) :
    projPole (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix k.castSucc =
      projPole A U.toMatrix k.castSucc := by
  rw [typeOneBottom_def]; exact typeOneBottomHomog_projPole_castSucc A U τ 1 k

end TypeOneBottomAPI

/-- `typeOneBottomHomog` preserves upper Hessenberg structure of `A`. -/
theorem typeOneBottomHomog_isUpperHessenberg {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) (α β : 𝕜) :
    (typeOneBottomHomog A U α β).A'.IsUpperHessenberg := by
  rw [typeOneBottomHomog_A']
  exact (isCoreAt_coreMatrix (Fin.last n) _ _).isUpperHessenberg_right_mul_of_succ_eq (by simp) hA

/-- When `A` is upper Hessenberg, `typeOneBottomHomog` preserves `IsUnitaryHessenbergPencil`. -/
theorem typeOneBottomHomog_isUnitaryHessenbergPencil {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) (α β : 𝕜) :
    IsUnitaryHessenbergPencil (typeOneBottomHomog A U α β).A'
      (typeOneBottomHomog A U α β).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨typeOneBottomHomog_isUpperHessenberg hA U α β,
    (typeOneBottomHomog A U α β).U'.isUpperHessenberg,
    (typeOneBottomHomog A U α β).U'.mem_unitaryGroup⟩

theorem typeOneBottom_isUnitaryHessenbergPencil {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) (τ : 𝕜) :
    IsUnitaryHessenbergPencil (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix := by
  rw [typeOneBottom_def]; exact typeOneBottomHomog_isUnitaryHessenbergPencil hA U τ 1

theorem typeOneBottomInf_isUnitaryHessenbergPencil {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    (hA : A.IsUpperHessenberg) (U : DescendingCores (n + 1) 𝕜) :
    IsUnitaryHessenbergPencil (typeOneBottomInf A U).A' (typeOneBottomInf A U).U'.toMatrix := by
  rw [typeOneBottomInf_def]; exact typeOneBottomHomog_isUnitaryHessenbergPencil hA U 1 0

/-- Under bottom row independence, `(typeOneBottom A U τ).U'.s (Fin.last n) ≠ 0` for all `τ`. -/
theorem typeOneBottom_s_last_ne_zero_of_indep {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}
    {U : DescendingCores (n + 1) 𝕜}
    (hnd : A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) ≠
      A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n))
    (τ : 𝕜) : (typeOneBottom A U τ).U'.s (Fin.last n) ≠ 0 := by
  rw [typeOneBottom_def]
  have hsub : (1 : 𝕜) * (A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n) -
      A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n))) ≠ 0 := by
    rw [one_mul]; exact sub_ne_zero.mpr hnd.symm
  rw [← hypotNorm_mul_typeOneBottomHomog_s_last A U τ 1] at hsub
  exact right_ne_zero_of_mul hsub

theorem typeOneBottom_hasRegularSubdiag_last_of_indep
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    (hnd : A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) ≠
      A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n))
    (τ : 𝕜) :
    HasRegularSubdiag (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix (Fin.last n) := by
  rw [hasRegularSubdiag_iff, (typeOneBottom A U τ).U'.toMatrix_subdiag]
  exact Or.inr (typeOneBottom_s_last_ne_zero_of_indep hnd τ)

/-- Under bottom row independence, `typeOneBottom A U τ` sets `subdiagPole ... (Fin.last n) = τ`. -/
theorem typeOneBottom_subdiagPole_last_of_indep
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    (hnd : A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) ≠
      A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n))
    (τ : 𝕜) :
    subdiagPole (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix (Fin.last n) = τ := by
  have hb : (typeOneBottom A U τ).U'.toMatrix (Fin.last n).succ (Fin.last n).castSucc ≠ 0 := by
    rw [(typeOneBottom A U τ).U'.toMatrix_subdiag]
    exact typeOneBottom_s_last_ne_zero_of_indep hnd τ
  exact ((hasHomogPole_one_iff hb).mp (typeOneBottom_hasHomogPole_last A U τ)).symm

/-- Under bottom row independence, `typeOneBottom A U τ` sets `projPole ... (Fin.last n) = ↑τ`. -/
theorem typeOneBottom_projPole_last_of_indep
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    (hnd : A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) ≠
      A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n))
    (τ : 𝕜) :
    projPole (typeOneBottom A U τ).A' (typeOneBottom A U τ).U'.toMatrix (Fin.last n) = ↑τ := by
  rw [projPole_eq_coe_iff, (typeOneBottom A U τ).U'.toMatrix_subdiag]
  exact ⟨typeOneBottom_s_last_ne_zero_of_indep hnd τ,
    typeOneBottom_subdiagPole_last_of_indep hnd τ⟩

/-- When `U.s (Fin.last n) = 0`, bottom row independence reduces to
`A (Fin.last (n + 1)) (Fin.last n).castSucc ≠ 0`. -/
theorem typeOneBottom_projPole_last_of_s_last_eq_zero
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    (hs : U.s (Fin.last n) = 0)
    (hA_sub : A (Fin.last (n + 1)) (Fin.last n).castSucc ≠ 0) (τ : 𝕜) :
    let res := typeOneBottom A U τ
    res.U'.s (Fin.last n) ≠ 0 ∧ HasRegularSubdiag res.A' res.U'.toMatrix (Fin.last n) ∧
      subdiagPole res.A' res.U'.toMatrix (Fin.last n) = τ ∧
      projPole res.A' res.U'.toMatrix (Fin.last n) = ↑τ := by
  have hc_unit : U.c (Fin.last n) * star (U.c (Fin.last n)) = 1 := by
    simpa [hs] using U.unitary (Fin.last n)
  have hnd : A (Fin.last (n + 1)) (Fin.last n).castSucc * star (U.c (Fin.last n)) ≠
      A (Fin.last (n + 1)) (Fin.last (n + 1)) * U.s (Fin.last n) := by
    rw [hs, mul_zero]; exact mul_ne_zero hA_sub (right_ne_zero_of_mul_eq_one hc_unit)
  exact ⟨typeOneBottom_s_last_ne_zero_of_indep hnd τ,
    typeOneBottom_hasRegularSubdiag_last_of_indep hnd τ,
    typeOneBottom_subdiagPole_last_of_indep hnd τ,
    typeOneBottom_projPole_last_of_indep hnd τ⟩

/-- If all earlier sines `U.s k.castSucc` (`k : Fin n`) vanish, then `typeOneBottomInf A U` restores
an upper-triangular and diagonal unitary matrix `U'.toMatrix`. -/
theorem typeOneBottomInf_isUpperTriangular_and_isDiag
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) {U : DescendingCores (n + 1) 𝕜}
    (hs : ∀ k : Fin n, U.s k.castSucc = 0) :
    (typeOneBottomInf A U).U'.toMatrix.IsUpperTriangular ∧
      (typeOneBottomInf A U).U'.toMatrix.IsDiag := by
  have hall : ∀ j : Fin (n + 1), (typeOneBottomInf A U).U'.s j = 0 := fun j ↦
    Fin.lastCases (typeOneBottomInf_U'_s_last A U)
      (fun k ↦ by rw [typeOneBottomInf_def, typeOneBottomHomog_U'_s_castSucc]; exact hs k) j
  exact ⟨(typeOneBottomInf A U).U'.isUpperTriangular_toMatrix_iff.mpr hall,
    DescendingCores.isDiag_toMatrix_of_s_eq_zero hall⟩

/-- When `A` is upper Hessenberg and all earlier sines `U.s k.castSucc` vanish, `typeOneBottomInf`
yields a Hessenberg-triangular pencil `(res.A', res.U'.toMatrix)`. -/
theorem typeOneBottomInf_isHessenbergTriangularPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hs : ∀ k : Fin n, U.s k.castSucc = 0) :
    IsHessenbergTriangularPencil (typeOneBottomInf A U).A' (typeOneBottomInf A U).U'.toMatrix := by
  rw [isHessenbergTriangularPencil_iff, typeOneBottomInf_def]
  exact ⟨typeOneBottomHomog_isUpperHessenberg hA U 1 0,
    by rw [← typeOneBottomInf_def]; exact (typeOneBottomInf_isUpperTriangular_and_isDiag A hs).1⟩

end TypeOneBottomMove

/-! ### 3. Rayleigh-Quotient and Wilkinson Shifts & Poles -/

section RayleighShiftsAndPoles

/-- Rayleigh-quotient shift `a_{n,n} / b_{n,n}` at `(Fin.last n, Fin.last n)`. -/
def rayleighShift {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) : 𝔽 :=
  A (Fin.last n) (Fin.last n) / B (Fin.last n) (Fin.last n)

theorem rayleighShift_def {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) :
    rayleighShift A B = A (Fin.last n) (Fin.last n) / B (Fin.last n) (Fin.last n) := by rfl

/-- Formula for `rayleighShift A U.toMatrix` in terms of `star (U.c (Fin.last n))`. -/
@[grind =]
theorem rayleighShift_toMatrix {n : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) :
    rayleighShift A U.toMatrix =
      A (Fin.last (n + 1)) (Fin.last (n + 1)) / star (U.c (Fin.last n)) := by
  rw [rayleighShift_def, U.toMatrix_apply_last_last]

/-- When `(A, U)` deflates at the bottom subdiagonal, `rayleighShift A U` is a generalized
eigenvalue of `(A, U)`. -/
theorem IsUnitaryHessenbergPencil.isGenEigenvalue_rayleighShift_of_deflate
    {m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {A U : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜} (h : IsUnitaryHessenbergPencil A U)
    (hA0 : A (Fin.last (m + 1)) (Fin.last m).castSucc = 0)
    (hU0 : U (Fin.last (m + 1)) (Fin.last m).castSucc = 0) :
    IsGenEigenvalue A U (rayleighShift A U) := by
  rw [rayleighShift_def]; exact (h.deflate_last_isGenEigenvalue_iff hA0 hU0).mpr (Or.inr rfl)

/-- Rayleigh-quotient pole `a_{1,1} / b_{1,1}` at `(0, 0)`. -/
def rayleighPole {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) : 𝔽 :=
  A 0 0 / B 0 0

theorem rayleighPole_def {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) :
    rayleighPole A B = A 0 0 / B 0 0 := by rfl

/-- Formula for `rayleighPole A U.toMatrix` in terms of `U.c 0`. -/
@[grind =]
theorem rayleighPole_toMatrix {n : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) :
    rayleighPole A U.toMatrix = A 0 0 / U.c 0 := by
  rw [rayleighPole_def, U.toMatrix_apply_zero_zero]

end RayleighShiftsAndPoles

section CornerSubpencils

/-- Top-left `2 × 2` principal submatrix of an `(n + 2) × (n + 2)` matrix `M` on `{0, 1}`. -/
def topLeft2x2 {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    Matrix (Fin 2) (Fin 2) R :=
  M.submatrix ![0, 1] ![0, 1]

theorem topLeft2x2_def {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    topLeft2x2 M = M.submatrix ![0, 1] ![0, 1] := by rfl

@[simp, grind =]
theorem topLeft2x2_apply_zero_zero {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : topLeft2x2 M 0 0 = M 0 0 := by rfl

@[simp, grind =]
theorem topLeft2x2_apply_zero_one {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : topLeft2x2 M 0 1 = M 0 1 := by rfl

@[simp, grind =]
theorem topLeft2x2_apply_one_zero {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : topLeft2x2 M 1 0 = M 1 0 := by rfl

@[simp, grind =]
theorem topLeft2x2_apply_one_one {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : topLeft2x2 M 1 1 = M 1 1 := by rfl

@[simp, grind =]
theorem topLeft2x2_evalPencil {n : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (μ : R) :
    topLeft2x2 (evalPencil A B μ) = evalPencil (topLeft2x2 A) (topLeft2x2 B) μ := by
  exact submatrix_evalPencil A B μ ![0, 1] ![0, 1]

@[simp, grind =]
theorem topLeft2x2_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    topLeft2x2 (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) = 1 := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (n + 1))
  ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft2x2, Matrix.one_apply, h10, h10.symm]

/-- Determinant of `topLeft2x2 U.toMatrix` for `U : DescendingCores (n + 2) 𝕜` equals `U.c 1`. -/
@[grind =]
theorem det_topLeft2x2_toMatrix {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (U : DescendingCores (n + 2) 𝕜) : (topLeft2x2 U.toMatrix).det = U.c 1 := by
  have h11 : U.toMatrix 1 1 = star (U.c 0) * U.c 1 :=
    U.toMatrix_apply_diag_succ (0 : Fin (n + 1))
  rw [Matrix.det_fin_two, topLeft2x2_apply_zero_zero, topLeft2x2_apply_zero_one,
    topLeft2x2_apply_one_zero, topLeft2x2_apply_one_one, U.toMatrix_apply_zero_zero,
    U.toMatrix_apply_zero_one, U.toMatrix_apply_one_zero, h11]
  linear_combination U.c 1 * U.unitary 0

/-- Bottom-right `2 × 2` principal submatrix of an `(n + 2) × (n + 2)` matrix `M` on
`{(Fin.last n).castSucc, Fin.last (n + 1)}`. -/
def botRight2x2 {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    Matrix (Fin 2) (Fin 2) R :=
  M.submatrix ![(Fin.last n).castSucc, Fin.last (n + 1)]
    ![(Fin.last n).castSucc, Fin.last (n + 1)]

theorem botRight2x2_def {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    botRight2x2 M =
      M.submatrix ![(Fin.last n).castSucc, Fin.last (n + 1)]
        ![(Fin.last n).castSucc, Fin.last (n + 1)] := by rfl

@[simp, grind =]
theorem botRight2x2_apply_zero_zero {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    botRight2x2 M 0 0 = M (Fin.last n).castSucc (Fin.last n).castSucc := by rfl

@[simp, grind =]
theorem botRight2x2_apply_zero_one {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    botRight2x2 M 0 1 = M (Fin.last n).castSucc (Fin.last (n + 1)) := by rfl

@[simp, grind =]
theorem botRight2x2_apply_one_zero {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    botRight2x2 M 1 0 = M (Fin.last (n + 1)) (Fin.last n).castSucc := by rfl

@[simp, grind =]
theorem botRight2x2_apply_one_one {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    botRight2x2 M 1 1 = M (Fin.last (n + 1)) (Fin.last (n + 1)) := by rfl

@[simp, grind =]
theorem botRight2x2_evalPencil {n : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (μ : R) :
    botRight2x2 (evalPencil A B μ) = evalPencil (botRight2x2 A) (botRight2x2 B) μ := by
  exact submatrix_evalPencil A B μ ![(Fin.last n).castSucc, Fin.last (n + 1)]
    ![(Fin.last n).castSucc, Fin.last (n + 1)]

@[simp, grind =]
theorem botRight2x2_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    botRight2x2 (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) = 1 := by
  have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
  ext i j; fin_cases i <;> fin_cases j <;> simp [botRight2x2, Matrix.one_apply, hne, hne.symm]

/-- Determinant of `botRight2x2 U.toMatrix` for `U : DescendingCores (n + 2) 𝕜` equals
`star (U.c (Fin.last n).castSucc)`. -/
@[grind =]
theorem det_botRight2x2_toMatrix {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (U : DescendingCores (n + 2) 𝕜) :
    (botRight2x2 U.toMatrix).det = star (U.c (Fin.last n).castSucc) := by
  have h00 : U.toMatrix (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).castSucc =
      star (U.c (Fin.last n).castSucc) * U.c (Fin.last (n + 1)) := by
    have hidx : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
    rw [hidx]; exact U.toMatrix_apply_diag_succ (Fin.last n)
  have h10 : U.toMatrix (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc =
      U.s (Fin.last (n + 1)) := U.toMatrix_subdiag (Fin.last (n + 1))
  rw [Matrix.det_fin_two, botRight2x2_apply_zero_zero, botRight2x2_apply_zero_one,
    botRight2x2_apply_one_zero, botRight2x2_apply_one_one, h00,
    U.toMatrix_apply_last_castSucc_last, h10, U.toMatrix_apply_last_last]
  linear_combination star (U.c (Fin.last n).castSucc) * U.unitary (Fin.last (n + 1))

end CornerSubpencils

section WilkinsonShiftsAndPoles

/-- Quadratic polynomial expansion of `det (A₂ - μ • B₂)` for any `2 × 2` pencil over a commutative
ring. -/
theorem det_evalPencil_fin_two_quadratic {R : Type*} [CommRing R]
    (A₂ B₂ : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    (evalPencil A₂ B₂ μ).det =
      B₂.det * μ ^ 2 -
        (A₂ 0 0 * B₂ 1 1 + B₂ 0 0 * A₂ 1 1 - A₂ 0 1 * B₂ 1 0 - B₂ 0 1 * A₂ 1 0) * μ +
        A₂.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [evalPencil_apply]
  ring

/-- Constructive pair of generalized eigenvalues of a `2 × 2` complex matrix pencil `A₂ - λ B₂`,
solving `det(B₂) * μ^2 - b * μ + det(A₂) = 0` when `det(B₂) ≠ 0` (with fallback `(det(A₂) / b,
det(A₂) / b)` when `det(B₂) = 0`). -/
noncomputable def pencil2x2Eigenvalues (A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ × ℂ :=
  let a := B₂.det
  let b := A₂ 0 0 * B₂ 1 1 + B₂ 0 0 * A₂ 1 1 - A₂ 0 1 * B₂ 1 0 - B₂ 0 1 * A₂ 1 0
  let c := A₂.det
  let s := (IsAlgClosed.isSquare (b ^ 2 - 4 * a * c)).choose
  if a = 0 then (c / b, c / b) else ((b + s) / (2 * a), (b - s) / (2 * a))

theorem pencil2x2Eigenvalues_def (A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    pencil2x2Eigenvalues A₂ B₂ =
      let a := B₂.det
      let b := A₂ 0 0 * B₂ 1 1 + B₂ 0 0 * A₂ 1 1 - A₂ 0 1 * B₂ 1 0 - B₂ 0 1 * A₂ 1 0
      let c := A₂.det
      let s := (IsAlgClosed.isSquare (b ^ 2 - 4 * a * c)).choose
      if a = 0 then (c / b, c / b) else ((b + s) / (2 * a), (b - s) / (2 * a)) := by rfl

/-- Exact linear factorization of `det (A₂ - μ • B₂)` over `ℂ` when `B₂.det ≠ 0`. -/
theorem det_evalPencil_eq_mul_pencil2x2Eigenvalues {A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B₂.det ≠ 0) (μ : ℂ) :
    (evalPencil A₂ B₂ μ).det =
      B₂.det * (μ - (pencil2x2Eigenvalues A₂ B₂).1) *
        (μ - (pencil2x2Eigenvalues A₂ B₂).2) := by
  set a := B₂.det
  set b := A₂ 0 0 * B₂ 1 1 + B₂ 0 0 * A₂ 1 1 - A₂ 0 1 * B₂ 1 0 - B₂ 0 1 * A₂ 1 0
  set c := A₂.det
  set s := (IsAlgClosed.isSquare (b ^ 2 - 4 * a * c)).choose
  have hs : b ^ 2 - 4 * a * c = s * s := (IsAlgClosed.isSquare (b ^ 2 - 4 * a * c)).choose_spec
  have hr1 : (pencil2x2Eigenvalues A₂ B₂).1 = (b + s) / (2 * a) := by
    rw [pencil2x2Eigenvalues_def]; dsimp only
    split_ifs with ha
    · exact absurd ha hB
    · rfl
  have hr2 : (pencil2x2Eigenvalues A₂ B₂).2 = (b - s) / (2 * a) := by
    rw [pencil2x2Eigenvalues_def]; dsimp only
    split_ifs with ha
    · exact absurd ha hB
    · rfl
  have hsum : (b + s) / (2 * a) + (b - s) / (2 * a) = b / a := by
    rw [← add_div, show (b + s) + (b - s) = 2 * b by ring,
      mul_div_mul_left b a (two_ne_zero : (2 : ℂ) ≠ 0)]
  have hprod : ((b + s) / (2 * a)) * ((b - s) / (2 * a)) = c / a := by
    have h4a : (4 * a : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hB
    rw [div_mul_div_comm, show (b + s) * (b - s) = b ^ 2 - s * s by ring, ← hs,
      show b ^ 2 - (b ^ 2 - 4 * a * c) = (4 * a) * c by ring,
      show (2 * a) * (2 * a) = (4 * a) * a by ring, mul_div_mul_left c a h4a]
  rw [det_evalPencil_fin_two_quadratic, hr1, hr2]
  calc
    a * μ ^ 2 - b * μ + c = a * μ ^ 2 - a * (b / a) * μ + a * (c / a) := by
      rw [mul_div_cancel₀ b hB, mul_div_cancel₀ c hB]
    _ = a * μ ^ 2 - a * ((b + s) / (2 * a) + (b - s) / (2 * a)) * μ +
          a * (((b + s) / (2 * a)) * ((b - s) / (2 * a))) := by rw [hsum, hprod]
    _ = a * (μ - (b + s) / (2 * a)) * (μ - (b - s) / (2 * a)) := by ring

/-- When `B₂.det ≠ 0`, the finite generalized eigenvalues of `A₂ - λ B₂` are precisely the two
components of `pencil2x2Eigenvalues A₂ B₂`. -/
theorem isGenEigenvalue_fin_two_iff {A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ} (hB : B₂.det ≠ 0)
    {μ : ℂ} :
    IsGenEigenvalue A₂ B₂ μ ↔
      μ = (pencil2x2Eigenvalues A₂ B₂).1 ∨ μ = (pencil2x2Eigenvalues A₂ B₂).2 := by
  rw [isGenEigenvalue_def, det_evalPencil_eq_mul_pencil2x2Eigenvalues hB μ, mul_eq_zero,
    mul_eq_zero]; simp [hB, sub_eq_zero]

/-- In the rank-one linear fallback (`B₂.det = 0` and `b ≠ 0`), `(pencil2x2Eigenvalues A₂ B₂).1` is
the unique finite generalized eigenvalue of `A₂ - λ B₂`. -/
theorem isGenEigenvalue_fin_two_of_det_eq_zero_iff {A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hB0 : B₂.det = 0)
    (hb : A₂ 0 0 * B₂ 1 1 + B₂ 0 0 * A₂ 1 1 - A₂ 0 1 * B₂ 1 0 - B₂ 0 1 * A₂ 1 0 ≠ 0) {μ : ℂ} :
    IsGenEigenvalue A₂ B₂ μ ↔ μ = (pencil2x2Eigenvalues A₂ B₂).1 := by
  have hr : (pencil2x2Eigenvalues A₂ B₂).1 =
      A₂.det / (A₂ 0 0 * B₂ 1 1 + B₂ 0 0 * A₂ 1 1 - A₂ 0 1 * B₂ 1 0 - B₂ 0 1 * A₂ 1 0) := by
    rw [pencil2x2Eigenvalues_def]; dsimp only; simp only [hB0, ↓reduceIte]
  rw [isGenEigenvalue_def, det_evalPencil_fin_two_quadratic, hB0, zero_mul, zero_sub, hr,
    neg_add_eq_zero, mul_comm _ μ, eq_div_iff hb]

/-- Selects whichever root in `roots : ℂ × ℂ` is closer in Euclidean norm to `target : ℂ`
(breaking ties in favor of `roots.1`). -/
noncomputable def closerEigenvalue (target : ℂ) (roots : ℂ × ℂ) : ℂ :=
  if ‖roots.1 - target‖ ≤ ‖roots.2 - target‖ then roots.1 else roots.2

theorem closerEigenvalue_def (target : ℂ) (roots : ℂ × ℂ) :
    closerEigenvalue target roots =
      if ‖roots.1 - target‖ ≤ ‖roots.2 - target‖ then roots.1 else roots.2 := by rfl

theorem closerEigenvalue_eq_fst_or_snd (target : ℂ) (roots : ℂ × ℂ) :
    closerEigenvalue target roots = roots.1 ∨ closerEigenvalue target roots = roots.2 := by
  rw [closerEigenvalue_def]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem norm_closerEigenvalue_sub_le_fst (target : ℂ) (roots : ℂ × ℂ) :
    ‖closerEigenvalue target roots - target‖ ≤ ‖roots.1 - target‖ := by
  rw [closerEigenvalue_def]
  split_ifs with h
  · exact le_rfl
  · exact le_of_lt (lt_of_not_ge h)

theorem norm_closerEigenvalue_sub_le_snd (target : ℂ) (roots : ℂ × ℂ) :
    ‖closerEigenvalue target roots - target‖ ≤ ‖roots.2 - target‖ := by
  rw [closerEigenvalue_def]
  split_ifs with h
  · exact h
  · exact le_rfl

@[simp, grind =]
theorem norm_closerEigenvalue_sub_eq_min (target : ℂ) (roots : ℂ × ℂ) :
    ‖closerEigenvalue target roots - target‖ = min ‖roots.1 - target‖ ‖roots.2 - target‖ := by
  refine le_antisymm (le_min (norm_closerEigenvalue_sub_le_fst target roots)
    (norm_closerEigenvalue_sub_le_snd target roots)) ?_
  rcases closerEigenvalue_eq_fst_or_snd target roots with h | h <;> rw [h]
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Wilkinson shift of an `(n + 2) × (n + 2)` complex pencil `A - λ B`: the generalized eigenvalue
of `(botRight2x2 A, botRight2x2 B)` closer to `rayleighShift A B`. -/
noncomputable def wilkinsonShift {n : ℕ} (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) : ℂ :=
  closerEigenvalue (rayleighShift A B) (pencil2x2Eigenvalues (botRight2x2 A) (botRight2x2 B))

theorem wilkinsonShift_def {n : ℕ} (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) :
    wilkinsonShift A B =
      closerEigenvalue (rayleighShift A B)
        (pencil2x2Eigenvalues (botRight2x2 A) (botRight2x2 B)) := by rfl

/-- Wilkinson pole of an `(n + 2) × (n + 2)` complex pencil `A - λ B`: the generalized eigenvalue
of `(topLeft2x2 A, topLeft2x2 B)` closer to `rayleighPole A B`. -/
noncomputable def wilkinsonPole {n : ℕ} (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) : ℂ :=
  closerEigenvalue (rayleighPole A B) (pencil2x2Eigenvalues (topLeft2x2 A) (topLeft2x2 B))

theorem wilkinsonPole_def {n : ℕ} (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) :
    wilkinsonPole A B =
      closerEigenvalue (rayleighPole A B)
        (pencil2x2Eigenvalues (topLeft2x2 A) (topLeft2x2 B)) := by rfl

/-- When `(botRight2x2 B).det ≠ 0`, `wilkinsonShift A B` is a generalized eigenvalue of
`(botRight2x2 A, botRight2x2 B)`. -/
theorem isGenEigenvalue_wilkinsonShift {n : ℕ} {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hB : (botRight2x2 B).det ≠ 0) :
    IsGenEigenvalue (botRight2x2 A) (botRight2x2 B) (wilkinsonShift A B) := by
  rw [wilkinsonShift_def, isGenEigenvalue_fin_two_iff hB]; exact closerEigenvalue_eq_fst_or_snd _ _

/-- When `(botRight2x2 B).det ≠ 0`, `wilkinsonShift A B` minimizes distance to `rayleighShift A B`
among all generalized eigenvalues of `(botRight2x2 A, botRight2x2 B)`. -/
theorem norm_wilkinsonShift_sub_rayleighShift_le {n : ℕ}
    {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} (hB : (botRight2x2 B).det ≠ 0)
    {μ : ℂ} (hμ : IsGenEigenvalue (botRight2x2 A) (botRight2x2 B) μ) :
    ‖wilkinsonShift A B - rayleighShift A B‖ ≤ ‖μ - rayleighShift A B‖ := by
  rw [wilkinsonShift_def]
  rcases (isGenEigenvalue_fin_two_iff hB).mp hμ with rfl | rfl
  · exact norm_closerEigenvalue_sub_le_fst _ _
  · exact norm_closerEigenvalue_sub_le_snd _ _

theorem wilkinsonShift_spec {n : ℕ} {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hB : (botRight2x2 B).det ≠ 0) :
    IsGenEigenvalue (botRight2x2 A) (botRight2x2 B) (wilkinsonShift A B) ∧
      ∀ μ : ℂ, IsGenEigenvalue (botRight2x2 A) (botRight2x2 B) μ →
        ‖wilkinsonShift A B - rayleighShift A B‖ ≤ ‖μ - rayleighShift A B‖ :=
  ⟨isGenEigenvalue_wilkinsonShift hB, fun _ hμ ↦ norm_wilkinsonShift_sub_rayleighShift_le hB hμ⟩

/-- When `(topLeft2x2 B).det ≠ 0`, `wilkinsonPole A B` is a generalized eigenvalue of
`(topLeft2x2 A, topLeft2x2 B)`. -/
theorem isGenEigenvalue_wilkinsonPole {n : ℕ} {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hB : (topLeft2x2 B).det ≠ 0) :
    IsGenEigenvalue (topLeft2x2 A) (topLeft2x2 B) (wilkinsonPole A B) := by
  rw [wilkinsonPole_def, isGenEigenvalue_fin_two_iff hB]; exact closerEigenvalue_eq_fst_or_snd _ _

/-- When `(topLeft2x2 B).det ≠ 0`, `wilkinsonPole A B` minimizes distance to `rayleighPole A B`
among all generalized eigenvalues of `(topLeft2x2 A, topLeft2x2 B)`. -/
theorem norm_wilkinsonPole_sub_rayleighPole_le {n : ℕ}
    {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ} (hB : (topLeft2x2 B).det ≠ 0)
    {μ : ℂ} (hμ : IsGenEigenvalue (topLeft2x2 A) (topLeft2x2 B) μ) :
    ‖wilkinsonPole A B - rayleighPole A B‖ ≤ ‖μ - rayleighPole A B‖ := by
  rw [wilkinsonPole_def]
  rcases (isGenEigenvalue_fin_two_iff hB).mp hμ with rfl | rfl
  · exact norm_closerEigenvalue_sub_le_fst _ _
  · exact norm_closerEigenvalue_sub_le_snd _ _

theorem wilkinsonPole_spec {n : ℕ} {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hB : (topLeft2x2 B).det ≠ 0) :
    IsGenEigenvalue (topLeft2x2 A) (topLeft2x2 B) (wilkinsonPole A B) ∧
      ∀ μ : ℂ, IsGenEigenvalue (topLeft2x2 A) (topLeft2x2 B) μ →
        ‖wilkinsonPole A B - rayleighPole A B‖ ≤ ‖μ - rayleighPole A B‖ :=
  ⟨isGenEigenvalue_wilkinsonPole hB, fun _ hμ ↦ norm_wilkinsonPole_sub_rayleighPole_le hB hμ⟩

/-- Benchmark instantiation on `watkinsTestMatrix (n + 2) ℂ` and `DescendingCores.one (n + 1) ℂ`:
`wilkinsonShift` is an exact eigenvalue of the bottom-right `2 × 2` corner subpencil, and
`typeOneTop` inserts it as a finite regular first pole while preserving `IsUnitaryHessenbergPencil`
and keeping all remaining projective poles at `⊤`. -/
theorem typeOneTop_wilkinsonShift_watkinsTestMatrix (n : ℕ) :
    let A := watkinsTestMatrix (n + 2) ℂ
    let U := DescendingCores.one (n + 1) ℂ
    let ρ := wilkinsonShift A U.toMatrix
    let res := typeOneTop A U ρ
    IsGenEigenvalue (botRight2x2 A) (botRight2x2 U.toMatrix) ρ ∧
      IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      projPole res.A' res.U'.toMatrix 0 = ↑ρ ∧
      ∀ k : Fin n, projPole res.A' res.U'.toMatrix k.succ = ⊤ := by
  intro A U ρ res
  have hdet : (botRight2x2 U.toMatrix).det ≠ 0 := by
    rw [DescendingCores.one_toMatrix, botRight2x2_one, Matrix.det_one]; exact one_ne_zero
  have hA10 : A 1 0 ≠ 0 :=
    (watkinsTestMatrix_subdiag (n + 1) ℂ (0 : Fin (n + 1))).trans_ne (by norm_num)
  refine ⟨isGenEigenvalue_wilkinsonShift hdet,
    typeOneTop_isUnitaryHessenbergPencil (isUpperHessenberg_watkinsTestMatrix (n + 2) ℂ) U ρ,
    (typeOneTop_projPole_zero_one_of_subdiag_ne_zero hA10 ρ).2.2.2, ?_⟩
  intro k
  rw [typeOneTop_projPole_succ, DescendingCores.one_toMatrix, projPole_one_right]

end WilkinsonShiftsAndPoles

end Papers.arxiv_2411_17671
