module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selime Beyza Özçevik, Abdullah Dertli,
   Savaş Karaahmetoğlu, "Fibonacci-Lucas Spinors Obtained from Hybrid Numbers", arXiv:2406.15393
   (v1), https://arxiv.org/abs/2406.15393v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.HybridNumber

import Mathlib.Tactic.Ring

/-!
# Hybrid Spinors and the Spinor Representation of Hybrid Numbers

This module formalizes Sections 2 and 3 of Selime Beyza Özçevik, Abdullah Dertli, and
Savaş Karaahmetoğlu, *"Fibonacci-Lucas Spinors Obtained from Hybrid Numbers"*
(`arXiv:2406.15393v1`), over an arbitrary commutative ring `R`.

A **hybrid spinor** (`HybridSpinor R`) is a two-component column vector `Fin 2 → SplitComplex R`
over the hyperbolic (split-complex) algebra `SplitComplex R = QuadraticAlgebra R 1 0` with
hyperbolic unit `hUnit = QuadraticAlgebra.omega` ($h^2 = 1$). The linear isomorphism
`chi R : HybridNumber R →ₗ[R] HybridSpinor R` maps $a + b i + c \varepsilon + d h$ to
$[a + h c, (c - b) + h d]^T$, intertwines hybrid conjugation `star` with componentwise hyperbolic
conjugation `hypConj` ($\overline{SH}$), and intertwines left multiplication $q \mapsto p q$ in
`HybridNumber R` with left matrix multiplication by the $2 \times 2$ hyperbolic spinor matrix
`spinorMatrix p` ($\hat{Q}$).

## Main declarations

* `Papers.arxiv_2406_15393.HybridSpinor`: two-component hyperbolic spinor space
  `Fin 2 → SplitComplex R`.
* `Papers.arxiv_2406_15393.hUnit`, `Papers.arxiv_2406_15393.hypConj`,
  `Papers.arxiv_2406_15393.pauliH`: hyperbolic unit $h$, componentwise hyperbolic conjugation,
  and hyperbolic reflection matrix $H = \mathrm{diag}(1, -1)$.
* `Papers.arxiv_2406_15393.chi`, `Papers.arxiv_2406_15393.chiLinearEquiv`,
  `Papers.arxiv_2406_15393.chi_star`: the hybrid-to-spinor $R$-linear isomorphism and its
  compatibility with conjugation.
* `Papers.arxiv_2406_15393.spinorMatrix`, `Papers.arxiv_2406_15393.spinorMatrixAlgHom`,
  `Papers.arxiv_2406_15393.spinorMatrix_mulVec_chi`, `Papers.arxiv_2406_15393.det_spinorMatrix`:
  the $2 \times 2$ hyperbolic spinor matrix $\hat{Q}(p)$, its $R$-algebra homomorphism property,
  intertwining law $\hat{Q}(p) \chi(q) = \chi(p q)$, and determinant $\det(\hat{Q}(p)) = N(p)$.

## Source correspondence

* `Manuscript.tex` Section 2 (lines 114–158): hybrid numbers,
  conjugate, scalar product, and vector product (`QuaternionAlgebra.HybridNumber`).
* `Manuscript.tex` Section 3 (lines 160–201):
  - Spinor map $\chi : \mathbb{K} \to \mathbb{HS}$ (lines 165–172): `chi`, `chiLinearEquiv`,
    `chi_apply_zero`, `chi_apply_one`.
  - Conjugate hybrid spinor $\overline{SH}$ (lines 174–181): `hypConj`, `chi_star`.
  - Spinor matrix $\hat{Q}$ and reflection matrix $H$ (lines 183–201): `spinorMatrix`, `pauliH`,
    `spinorMatrix_mulVec_chi`, `spinorMatrixAlgHom`, `det_spinorMatrix`.

## Formalization Notes

* Line 120 states $i h = -h i = \varepsilon + i^2$; the associative multiplication matching the
  paper's scalar product (line 147) is $i h = -h i = i + \varepsilon$, formalized in
  `QuaternionAlgebra.HybridNumber`.
* Line 186 writes $p \times q \to L(p) q \to -h \hat{Q} H$; for the spinor map $\chi$ defined in
  lines 168–172, left multiplication $L(p) q = p q$ corresponds directly to $\hat{Q}(p) \chi(q) =
  \chi(p q)$ (`spinorMatrix_mulVec_chi`), whereas $(-h \hat{Q}(p) H) [1, 0]^T = -h \chi(p)$
  (`neg_hUnit_smul_spinorMatrix_mul_pauliH_mulVec_basisZero`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15393

open QuaternionAlgebra HybridNumber
open scoped Matrix

/-- A hybrid spinor over `R` is a two-component column vector over the hyperbolic
(split-complex) algebra `SplitComplex R = QuadraticAlgebra R 1 0`. -/
abbrev HybridSpinor (R : Type*) [Zero R] [One R] : Type _ :=
  Fin 2 → SplitComplex R

section CommRing

variable {R : Type*} [CommRing R]

/-- The hyperbolic unit $h = \omega$ in `SplitComplex R`, satisfying $h^2 = 1$. -/
def hUnit : SplitComplex R := QuadraticAlgebra.omega

/-- Unfolding lemma for `hUnit`. -/
theorem hUnit_def : (hUnit : SplitComplex R) = QuadraticAlgebra.omega := rfl

@[simp] theorem hUnit_re : (hUnit : SplitComplex R).re = 0 := rfl
@[simp] theorem hUnit_im : (hUnit : SplitComplex R).im = 1 := rfl

@[simp] theorem hUnit_mul_hUnit : (hUnit : SplitComplex R) * hUnit = 1 :=
  SplitComplex.omega_mul_omega

@[simp] theorem hUnit_sq : (hUnit : SplitComplex R) ^ 2 = 1 :=
  SplitComplex.omega_sq

@[simp] theorem star_hUnit : star (hUnit : SplitComplex R) = -hUnit := by
  apply QuadraticAlgebra.ext <;> simp [hUnit]

/-- Componentwise hyperbolic conjugation $(s_0, s_1)^* = (\overline{s_0}, \overline{s_1})$ on
`HybridSpinor R`. -/
def hypConj (s : HybridSpinor R) : HybridSpinor R :=
  fun i ↦ star (s i)

@[simp] theorem hypConj_apply (s : HybridSpinor R) (i : Fin 2) : hypConj s i = star (s i) := rfl

@[simp] theorem hypConj_hypConj (s : HybridSpinor R) : hypConj (hypConj s) = s := by
  ext i : 1
  apply QuadraticAlgebra.ext <;> simp

@[simp] theorem hypConj_add (s t : HybridSpinor R) : hypConj (s + t) = hypConj s + hypConj t := by
  ext i : 1
  apply QuadraticAlgebra.ext <;> simp

@[simp] theorem hypConj_neg (s : HybridSpinor R) : hypConj (-s) = -hypConj s := by
  ext i : 1
  apply QuadraticAlgebra.ext <;> simp

@[simp] theorem hypConj_sub (s t : HybridSpinor R) : hypConj (s - t) = hypConj s - hypConj t := by
  ext i : 1
  apply QuadraticAlgebra.ext <;> simp

variable (R) in
/-- The $2 \times 2$ reflection matrix $H = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ over
`SplitComplex R`. -/
def pauliH : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

@[simp] theorem pauliH_zero_zero : pauliH R 0 0 = 1 := rfl
@[simp] theorem pauliH_zero_one : pauliH R 0 1 = 0 := rfl
@[simp] theorem pauliH_one_zero : pauliH R 1 0 = 0 := rfl
@[simp] theorem pauliH_one_one : pauliH R 1 1 = -1 := rfl

@[simp] theorem pauliH_mul_pauliH : pauliH R * pauliH R = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable (R) in
/-- The hybrid-to-spinor $R$-linear map $\chi : \mathbb{K}(R) \to \mathbb{HS}(R)$ sending
$a + b i + c \varepsilon + d h \mapsto \begin{bmatrix} a + h c \\ (c - b) + h d \end{bmatrix}$. -/
def chi : HybridNumber R →ₗ[R] HybridSpinor R where
  toFun z i :=
    match i with
    | 0 => ⟨z.re, z.imEps⟩
    | 1 => ⟨z.imEps - z.imI, z.imH⟩
  map_add' z w := by
    ext i : 1
    fin_cases i <;> apply QuadraticAlgebra.ext <;> simp
    ring
  map_smul' r z := by
    ext i : 1
    fin_cases i <;> apply QuadraticAlgebra.ext <;> simp
    ring

@[simp] theorem chi_apply_zero (z : HybridNumber R) :
    chi R z 0 =
      algebraMap R (SplitComplex R) z.re + hUnit * algebraMap R (SplitComplex R) z.imEps := by
  apply QuadraticAlgebra.ext <;> simp [chi]

@[simp] theorem chi_apply_one (z : HybridNumber R) :
    chi R z 1 =
      algebraMap R (SplitComplex R) (z.imEps - z.imI) +
        hUnit * algebraMap R (SplitComplex R) z.imH := by
  apply QuadraticAlgebra.ext <;> simp [chi]

variable (R) in
/-- `chi R` upgraded to an $R$-linear isomorphism `HybridNumber R ≃ₗ[R] HybridSpinor R`. -/
noncomputable def chiLinearEquiv : HybridNumber R ≃ₗ[R] HybridSpinor R :=
  LinearEquiv.ofBijective (chi R)
    ⟨Function.LeftInverse.injective (g := fun s : HybridSpinor R ↦
        { re := (s 0).re
          imI := (s 0).im - (s 1).re
          imEps := (s 0).im
          imH := (s 1).im }) fun z ↦ by
        ext <;> simp [chi],
      Function.RightInverse.surjective (g := fun s : HybridSpinor R ↦
        { re := (s 0).re
          imI := (s 0).im - (s 1).re
          imEps := (s 0).im
          imH := (s 1).im }) fun s ↦ by
        ext i : 1
        fin_cases i <;> apply QuadraticAlgebra.ext <;> simp [chi]⟩

@[simp] theorem coe_chiLinearEquiv :
    (chiLinearEquiv R : HybridNumber R →ₗ[R] HybridSpinor R) = chi R :=
  rfl

/-- Hybrid-conjugate spinor involution
$\overline{SH} = \begin{bmatrix} x_0 - h y_0 \\ -x_1 - h y_1 \end{bmatrix}$ induced by
hybrid conjugation $\bar{z}$ under $\chi$. -/
def spinorConj (s : HybridSpinor R) : HybridSpinor R
  | 0 => star (s 0)
  | 1 => -(s 1)

@[simp] theorem spinorConj_zero (s : HybridSpinor R) : spinorConj s 0 = star (s 0) := rfl

@[simp] theorem spinorConj_one (s : HybridSpinor R) : spinorConj s 1 = -(s 1) := rfl

/-- Applying $\chi$ to the hybrid conjugate $\bar{z} = a - b i - c \varepsilon - d h$ yields
$\overline{SH} = \begin{bmatrix} a - h c \\ (b - c) - h d \end{bmatrix}$. -/
theorem chi_star (z : HybridNumber R) : chi R (star z) = spinorConj (chi R z) := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;> simp [chi]
  ring

/-- The $2 \times 2$ hyperbolic spinor matrix
$\hat{Q}(p) = \begin{bmatrix} a + h c & (b - c) + h d \\ (c - b) + h d & a - h c \end{bmatrix}$
associated to $p = a + b i + c \varepsilon + d h \in \mathbb{K}(R)$. -/
def spinorMatrix (p : HybridNumber R) : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ⟨p.re, p.imEps⟩
    | 0, 1 => ⟨p.imI - p.imEps, p.imH⟩
    | 1, 0 => ⟨p.imEps - p.imI, p.imH⟩
    | 1, 1 => ⟨p.re, -p.imEps⟩

@[simp] theorem spinorMatrix_zero_zero (p : HybridNumber R) :
    spinorMatrix p 0 0 =
      algebraMap R (SplitComplex R) p.re + hUnit * algebraMap R (SplitComplex R) p.imEps := by
  apply QuadraticAlgebra.ext <;> simp [spinorMatrix]

@[simp] theorem spinorMatrix_zero_one (p : HybridNumber R) :
    spinorMatrix p 0 1 =
      algebraMap R (SplitComplex R) (p.imI - p.imEps) +
        hUnit * algebraMap R (SplitComplex R) p.imH := by
  apply QuadraticAlgebra.ext <;> simp [spinorMatrix]

@[simp] theorem spinorMatrix_one_zero (p : HybridNumber R) :
    spinorMatrix p 1 0 =
      algebraMap R (SplitComplex R) (p.imEps - p.imI) +
        hUnit * algebraMap R (SplitComplex R) p.imH := by
  apply QuadraticAlgebra.ext <;> simp [spinorMatrix]

@[simp] theorem spinorMatrix_one_one (p : HybridNumber R) :
    spinorMatrix p 1 1 =
      algebraMap R (SplitComplex R) p.re - hUnit * algebraMap R (SplitComplex R) p.imEps := by
  apply QuadraticAlgebra.ext <;> simp [spinorMatrix]

/-- Left multiplication $q \mapsto p q$ in `HybridNumber R` corresponds under $\chi$ to
matrix-vector multiplication by $\hat{Q}(p)$: $\hat{Q}(p)\,\chi(q) = \chi(p q)$. -/
theorem spinorMatrix_mulVec_chi (p q : HybridNumber R) :
    spinorMatrix p *ᵥ chi R q = chi R (p * q) := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, spinorMatrix, chi] <;> ring

variable (R) in
/-- `spinorMatrix` as an injective $R$-algebra homomorphism
`HybridNumber R →ₐ[R] Matrix (Fin 2) (Fin 2) (SplitComplex R)`. -/
def spinorMatrixAlgHom : HybridNumber R →ₐ[R] Matrix (Fin 2) (Fin 2) (SplitComplex R) where
  toFun := spinorMatrix
  map_one' := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [spinorMatrix]
  map_mul' p q := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, spinorMatrix] <;> ring
  map_zero' := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [spinorMatrix]
  map_add' p q := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [spinorMatrix] <;> ring
  commutes' r := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [spinorMatrix, Matrix.algebraMap_eq_diagonal]

/-- The determinant of $\hat{Q}(p)$ equals the quadratic norm $N(p) = a^2 + b^2 - 2 b c - d^2$
embedded into `SplitComplex R`. -/
@[simp] theorem det_spinorMatrix (p : HybridNumber R) :
    (spinorMatrix p).det = algebraMap R (SplitComplex R) (normSq p) := by
  rw [Matrix.det_fin_two]
  apply QuadraticAlgebra.ext <;>
    simp only [spinorMatrix, normSq_def, Matrix.of_apply, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] <;> ring

/-- Action of the signed modified matrix $-h \hat{Q}(p) H$ on the first basis spinor
$[1, 0]^T = \chi(1)$: it yields $-h \chi(p)$ rather than $\chi(p)$. -/
theorem neg_hUnit_smul_spinorMatrix_mul_pauliH_mulVec_basisZero (p : HybridNumber R) :
    (-(hUnit : SplitComplex R) • (spinorMatrix p * pauliH R)) *ᵥ ![(1 : SplitComplex R), 0] =
      -(hUnit : SplitComplex R) • chi R p := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, spinorMatrix, chi]

end CommRing

end Papers.arxiv_2406_15393
