module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Murat
   Tosun, "Generalized Tribonacci Hyperbolic Spinors", arXiv:2405.13184 (v1),
   https://arxiv.org/abs/2405.13184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Algebra.Quaternion.SplitQuaternion
public import PaperLib.Algebra.LinearRecurrence.Basic

import Mathlib.Tactic.FinCases

/-!
# Definitions, Spinor–Split-Quaternion Isomorphism, and Recurrence Relation

This module sets up the foundational definitions and Section 2–3 preliminaries for
*Generalized Tribonacci Hyperbolic Spinors* (`arXiv:2405.13184v1`):

1. Generalized Tribonacci recurrence `genTribRec` and sequence `genTribSeq` (`V_n`) realized on
   `Mathlib`'s `LinearRecurrence`.
2. Generalized Tribonacci split quaternions `genTribSplitQuat` (`V̌_n`) on
   `PaperLib`'s `SplitQuaternion R`.
3. Section 2.2 hyperbolic spinor conjugation, mate, symmetric hyperbolic matrices `σ₁, σ₂, σ₃`,
   spinor products, and isotropic vector identities (`\eqref{spinor}`–`\eqref{zz}`).
4. Section 2.3 isomorphism `splitQuatToSpinor : SplitQuaternion R ≃ₗ[R] (Fin 2 → SplitComplex R)`
   and Definition `\label{generalized Tribonaccispinor}` (`genTribSpinor`).
5. Initial values `\eqref{values}`, algebraic operations, and Theorem `\label{recurrencerelation}`
   (`genTribSpinor_add_three`, `genTribSpinor_recurrence_ge_three`).

## Main declarations

* `Papers.arxiv_2405_13184.genTribRec`, `Papers.arxiv_2405_13184.genTribSeq`: third-order
  linear recurrence and its solution sequence.
* `Papers.arxiv_2405_13184.genTribSplitQuat`: generalized Tribonacci split quaternion sequence.
* `Papers.arxiv_2405_13184.spinorConj`, `Papers.arxiv_2405_13184.spinorCMat`,
  `Papers.arxiv_2405_13184.spinorMate`, `Papers.arxiv_2405_13184.spinorCartanConj`,
  `Papers.arxiv_2405_13184.spinorSigma`: Section 2.2 hyperbolic spinor operators.
* `Papers.arxiv_2405_13184.splitQuatToSpinor`: `R`-linear equivalence between split
  quaternions and 2-component hyperbolic spinors.
* `Papers.arxiv_2405_13184.genTribSpinor`: generalized Tribonacci hyperbolic spinor sequence.
* `Papers.arxiv_2405_13184.genTribSpinor_add_three`,
  `Papers.arxiv_2405_13184.genTribSpinor_recurrence_ge_three`: generalized Tribonacci hyperbolic
  spinor recurrence theorem (`n ≥ 3`).

## Source correspondence

* Section 2.1 (`main.tex:222–248`): split-quaternion algebra via `SplitQuaternion`.
* Section 2.2 (`main.tex:250–337`): `spinorConj`, `spinorCMat`, `spinorMate`,
  `spinorSigma`, `\eqref{spinor}`, `\eqref{prop2}`, `\eqref{prop1}`, `\eqref{prop3}`,
  `\eqref{zz}`.
* Section 2.3 (`main.tex:340–358`, `\eqref{3}`): `splitQuatToSpinor`,
  `splitQuatToSpinor_star`.
* Section 2.5 (`main.tex:556–577`): `genTribSplitQuat`, `genTribSplitQuat_add_three`,
  `genTribSplitQuat_zero`, `genTribSplitQuat_one`, `genTribSplitQuat_two`,
  `star_genTribSplitQuat`.
* Section 3, Definition `\label{generalized Tribonaccispinor}` (`main.tex:583–641`):
  `genTribSpinor`, `genTribSpinor_zero`, `genTribSpinor_one`, `genTribSpinor_two`,
  `genTribSpinor_add`, `genTribSpinor_sub`, `smul_genTribSpinor`.
* Section 3, Theorem `\label{recurrencerelation}` (`main.tex:643–673`):
  `genTribSpinor_add_three`, `genTribSpinor_recurrence_ge_three`,
  `isSolution_genTribSpinor_comp`.

## Formalization notes

* Section 2.1 (`main.tex:231, 236`): prose product formula has minor sign/term typos (`-q₁ p₀`
  for `+q₁ p₀`, `-q₁ p₂` for `+q₁ p₂`, and `-q₀ p₀` inside `g`).
* Definition 3.1 (`main.tex:626`): displays `V_{n+3} j` instead of `V_{m+3} j` inside the
  addition/subtraction proof display.
-/

public section

namespace Papers.arxiv_2405_13184

open Polynomial
open scoped Matrix

section HyperbolicSpinorOps

variable {R : Type*}

/-- The hyperbolic split-imaginary unit `j = QuadraticAlgebra.omega` in `SplitComplex R`,
satisfying `j^2 = 1`. -/
@[expose]
def hypJ [Zero R] [One R] : SplitComplex R := QuadraticAlgebra.omega

/-- Definitional expansion of `hypJ`. -/
theorem hypJ_def [Zero R] [One R] : (hypJ : SplitComplex R) = QuadraticAlgebra.omega := rfl

@[simp, grind =]
theorem re_hypJ [Zero R] [One R] : (hypJ : SplitComplex R).re = 0 := rfl

@[simp, grind =]
theorem im_hypJ [Zero R] [One R] : (hypJ : SplitComplex R).im = 1 := rfl

@[simp, grind =]
theorem hypJ_mul_hypJ [CommSemiring R] : (hypJ : SplitComplex R) * hypJ = 1 :=
  SplitComplex.omega_mul_omega

@[simp, grind =]
theorem hypJ_sq [CommSemiring R] : (hypJ : SplitComplex R) ^ 2 = 1 :=
  SplitComplex.omega_sq

@[simp]
theorem star_hypJ [CommRing R] : star (hypJ : SplitComplex R) = -hypJ := by
  ext <;> simp [hypJ_def]

variable [CommRing R]

/-- Componentwise hyperbolic conjugation `ψ ↦ ψ̄` on two-component hyperbolic spinors
`Fin 2 → SplitComplex R`. -/
def spinorConj (ψ : Fin 2 → SplitComplex R) : Fin 2 → SplitComplex R :=
  fun k ↦ star (ψ k)

/-- Definitional expansion of `spinorConj`. -/
theorem spinorConj_def (ψ : Fin 2 → SplitComplex R) :
    spinorConj ψ = fun k ↦ star (ψ k) := by rfl

@[simp, grind =]
theorem spinorConj_apply (ψ : Fin 2 → SplitComplex R) (k : Fin 2) :
    spinorConj ψ k = star (ψ k) := by rfl

@[simp]
theorem spinorConj_spinorConj (ψ : Fin 2 → SplitComplex R) :
    spinorConj (spinorConj ψ) = ψ := by
  ext k <;> simp

@[simp]
theorem spinorConj_add (ψ φ : Fin 2 → SplitComplex R) :
    spinorConj (ψ + φ) = spinorConj ψ + spinorConj φ := by
  ext k <;> simp

@[simp]
theorem spinorConj_sub (ψ φ : Fin 2 → SplitComplex R) :
    spinorConj (ψ - φ) = spinorConj ψ - spinorConj φ := by
  ext k <;> simp

@[simp]
theorem spinorConj_neg (ψ : Fin 2 → SplitComplex R) :
    spinorConj (-ψ) = -spinorConj ψ := by
  ext k <;> simp

@[simp]
theorem spinorConj_smul (ν : SplitComplex R) (ψ : Fin 2 → SplitComplex R) :
    spinorConj (ν • ψ) = star ν • spinorConj ψ := by
  ext k <;> simp [mul_comm]

/-- The skew-symmetric `2 × 2` spinor charge-conjugation matrix
`C = [[0, 1], [-1, 0]]` over `SplitComplex R`. -/
def spinorCMat : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional expansion of `spinorCMat`. -/
theorem spinorCMat_def :
    (spinorCMat : Matrix (Fin 2) (Fin 2) (SplitComplex R)) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

@[simp, grind =]
theorem spinorCMat_apply (i j : Fin 2) :
    (spinorCMat : Matrix (Fin 2) (Fin 2) (SplitComplex R)) i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

/-- The square of `spinorCMat` is `-1`. -/
theorem spinorCMat_mul_self :
    (spinorCMat : Matrix (Fin 2) (Fin 2) (SplitComplex R)) * spinorCMat = -1 := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The Cartan hyperbolic conjugate `ψ̃ = j C ψ̄` (`\eqref{3.1}` context in Section 3). -/
def spinorCartanConj (ψ : Fin 2 → SplitComplex R) : Fin 2 → SplitComplex R :=
  (hypJ : SplitComplex R) • (spinorCMat *ᵥ spinorConj ψ)

/-- Definitional expansion of `spinorCartanConj`. -/
theorem spinorCartanConj_def (ψ : Fin 2 → SplitComplex R) :
    spinorCartanConj ψ = (hypJ : SplitComplex R) • (spinorCMat *ᵥ spinorConj ψ) := by rfl

@[simp, grind =]
theorem spinorCartanConj_zero (ψ : Fin 2 → SplitComplex R) :
    spinorCartanConj ψ 0 = hypJ * star (ψ 1) := by
  simp [spinorCartanConj_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem spinorCartanConj_one (ψ : Fin 2 → SplitComplex R) :
    spinorCartanConj ψ 1 = -(hypJ * star (ψ 0)) := by
  simp [spinorCartanConj_def, Matrix.mulVec, dotProduct]

/-- The hyperbolic mate `ψ̂ = -C ψ̄ = [-ψ̄₁, ψ̄₀]` (`main.tex:275–289`). -/
def spinorMate (ψ : Fin 2 → SplitComplex R) : Fin 2 → SplitComplex R :=
  -(spinorCMat *ᵥ spinorConj ψ)

/-- Definitional expansion of `spinorMate`. -/
theorem spinorMate_def (ψ : Fin 2 → SplitComplex R) :
    spinorMate ψ = -(spinorCMat *ᵥ spinorConj ψ) := by rfl

@[simp, grind =]
theorem spinorMate_zero (ψ : Fin 2 → SplitComplex R) :
    spinorMate ψ 0 = -star (ψ 1) := by
  simp [spinorMate_def, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem spinorMate_one (ψ : Fin 2 → SplitComplex R) :
    spinorMate ψ 1 = star (ψ 0) := by
  simp [spinorMate_def, Matrix.mulVec, dotProduct]

/-- Linearity with conjugation (`\eqref{prop3}`, `main.tex:310`):
`(ν₁ • ψ + ν₂ • φ)̂ = star ν₁ • ψ̂ + star ν₂ • φ̂`. -/
theorem spinorMate_linear_comb (ν₁ ν₂ : SplitComplex R)
    (ψ φ : Fin 2 → SplitComplex R) :
    spinorMate (ν₁ • ψ + ν₂ • φ) = star ν₁ • spinorMate ψ + star ν₂ • spinorMate φ := by
  funext k
  fin_cases k <;> ext <;> simp <;> ring

/-- The three symmetric `2 × 2` hyperbolic Pauli-like matrices `ς₁, ς₂, ς₃`
(`\eqref{matrices}`, `main.tex:291–302`). -/
def spinorSigma (k : Fin 3) : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  match k with
  | 0 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  | 1 => Matrix.of fun i j ↦ if i = j then hypJ else 0
  | 2 => Matrix.of fun i j ↦ if i ≠ j then -1 else 0

/-- Definitional expansion of `spinorSigma`. -/
theorem spinorSigma_def (k : Fin 3) :
    (spinorSigma k : Matrix (Fin 2) (Fin 2) (SplitComplex R)) =
      match k with
      | 0 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
      | 1 => Matrix.of fun i j ↦ if i = j then hypJ else 0
      | 2 => Matrix.of fun i j ↦ if i ≠ j then -1 else 0 := by rfl

@[simp]
theorem spinorSigma_transpose (k : Fin 3) :
    (spinorSigma k : Matrix (Fin 2) (Fin 2) (SplitComplex R))ᵀ = spinorSigma k := by
  ext i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [spinorSigma_def]

/-- Symmetry of the spinor pairing `\eqref{prop2}` (`main.tex:306`):
`ψ ⬝ᵥ (ςₖ *ᵥ φ) = φ ⬝ᵥ (ςₖ *ᵥ ψ)`. -/
theorem dotProduct_spinorSigma_symm (k : Fin 3) (ψ φ : Fin 2 → SplitComplex R) :
    ψ ⬝ᵥ (spinorSigma k *ᵥ φ) = φ ⬝ᵥ (spinorSigma k *ᵥ ψ) := by
  fin_cases k <;> simp [spinorSigma_def, dotProduct, Matrix.mulVec] <;> ring

/-- Conjugation–mate pairing identity `\eqref{prop1}` (`main.tex:308`):
`star (ψ ⬝ᵥ (ςₖ *ᵥ φ)) = -(ψ̂ ⬝ᵥ (ςₖ *ᵥ φ̂))`. -/
theorem star_dotProduct_spinorSigma (k : Fin 3) (ψ φ : Fin 2 → SplitComplex R) :
    star (ψ ⬝ᵥ (spinorSigma k *ᵥ φ)) =
      -(spinorMate ψ ⬝ᵥ (spinorSigma k *ᵥ spinorMate φ)) := by
  fin_cases k <;> simp [spinorSigma_def, dotProduct, Matrix.mulVec]

/-- Explicit vector components of `ψ ⬝ᵥ (ςₖ *ᵥ ψ)` (`\eqref{zz}`, `main.tex:333`). -/
theorem dotProduct_spinorSigma_self (ψ : Fin 2 → SplitComplex R) :
    ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ) = ψ 0 ^ 2 - ψ 1 ^ 2 ∧
      ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ) = hypJ * (ψ 0 ^ 2 + ψ 1 ^ 2) ∧
      ψ ⬝ᵥ (spinorSigma 2 *ᵥ ψ) = -2 * ψ 0 * ψ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [spinorSigma_def, dotProduct, Matrix.mulVec] <;> ring

/-- Isotropic relation for `ξ = (ψ^t ς₁ ψ, ψ^t ς₂ ψ, ψ^t ς₃ ψ)` under the Minkowski signature
`(1, -1, 1)` (`main.tex:314–318`): `ξ₀² - ξ₁² + ξ₂² = 0`. -/
theorem dotProduct_spinorSigma_self_isotropic (ψ : Fin 2 → SplitComplex R) :
    (ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)) ^ 2 - (ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ)) ^ 2 +
      (ψ ⬝ᵥ (spinorSigma 2 *ᵥ ψ)) ^ 2 = 0 := by
  rcases dotProduct_spinorSigma_self ψ with ⟨h0, h1, h2⟩
  rw [h0, h1, h2, mul_pow, hypJ_sq, one_mul]
  ring

/-- Explicit vector components of `-ψ̂ ⬝ᵥ (ςₖ *ᵥ ψ)` (`\eqref{zz}`, `main.tex:334`). -/
theorem neg_dotProduct_spinorMate_spinorSigma_self (ψ : Fin 2 → SplitComplex R) :
    -(spinorMate ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ)) = ψ 0 * star (ψ 1) + star (ψ 0) * ψ 1 ∧
      -(spinorMate ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ)) = hypJ * (ψ 0 * star (ψ 1) - star (ψ 0) * ψ 1) ∧
      -(spinorMate ψ ⬝ᵥ (spinorSigma 2 *ᵥ ψ)) =
        ψ 0 * star (ψ 0) - ψ 1 * star (ψ 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [spinorSigma_def, dotProduct, Matrix.mulVec] <;> ring

/-- Minkowski norm identity for `c = (-ψ̂^t ς₁ ψ, -ψ̂^t ς₂ ψ, -ψ̂^t ς₃ ψ)` (`main.tex:323`):
`c₀² - c₁² + c₂² = (ψ̄^t ψ)²`. -/
theorem neg_dotProduct_spinorMate_spinorSigma_norm (ψ : Fin 2 → SplitComplex R) :
    (-(spinorMate ψ ⬝ᵥ (spinorSigma 0 *ᵥ ψ))) ^ 2 -
        (-(spinorMate ψ ⬝ᵥ (spinorSigma 1 *ᵥ ψ))) ^ 2 +
        (-(spinorMate ψ ⬝ᵥ (spinorSigma 2 *ᵥ ψ))) ^ 2 =
      (spinorConj ψ ⬝ᵥ ψ) ^ 2 := by
  rcases neg_dotProduct_spinorMate_spinorSigma_self ψ with ⟨h0, h1, h2⟩
  rw [h0, h1, h2, mul_pow, hypJ_sq, one_mul]
  simp only [dotProduct, Fin.sum_univ_two, spinorConj_apply]
  ring

end HyperbolicSpinorOps

section SplitQuatIso

variable {R : Type*} [CommRing R]

/-- The `R`-linear isomorphism `f : SplitQuaternion R ≃ₗ[R] (Fin 2 → SplitComplex R)` from
Section 2.3 (`\eqref{3}`, `main.tex:342–357`), sending
`q₀ + q₁ i + q₂ j + q₃ k ↦ [q₀ + q₃ j, -q₁ + q₂ j]`. -/
def splitQuatToSpinor : SplitQuaternion R ≃ₗ[R] (Fin 2 → SplitComplex R) where
  toFun q := ![⟨q.re, q.imK⟩, ⟨-q.imI, q.imJ⟩]
  map_add' p q := by
    funext k
    fin_cases k <;> ext <;> simp [neg_add_rev, add_comm]
  map_smul' r q := by
    funext k
    fin_cases k <;> ext <;> simp
  invFun ψ := ⟨(ψ 0).re, -(ψ 1).re, (ψ 1).im, (ψ 0).im⟩
  left_inv q := by ext <;> simp
  right_inv ψ := by
    funext k
    fin_cases k <;> ext <;> simp

/-- Definitional expansion of `splitQuatToSpinor`. -/
theorem splitQuatToSpinor_def (q : SplitQuaternion R) :
    splitQuatToSpinor q = ![⟨q.re, q.imK⟩, ⟨-q.imI, q.imJ⟩] := by rfl

@[simp, grind =]
theorem splitQuatToSpinor_zero_comp (q : SplitQuaternion R) :
    splitQuatToSpinor q 0 = ⟨q.re, q.imK⟩ := by rfl

@[simp, grind =]
theorem splitQuatToSpinor_one_comp (q : SplitQuaternion R) :
    splitQuatToSpinor q 1 = ⟨-q.imI, q.imJ⟩ := by rfl

@[simp, grind =]
theorem splitQuatToSpinor_symm_apply (ψ : Fin 2 → SplitComplex R) :
    (splitQuatToSpinor (R := R)).symm ψ = ⟨(ψ 0).re, -(ψ 1).re, (ψ 1).im, (ψ 0).im⟩ := by rfl

/-- Injectivity of `splitQuatToSpinor` (`ker f = {0}`, `main.tex:351`). -/
theorem splitQuatToSpinor_injective :
    Function.Injective (splitQuatToSpinor (R := R)) :=
  splitQuatToSpinor.injective

/-- Surjectivity of `splitQuatToSpinor` on `SplitQuaternion R` (`main.tex:351`). -/
theorem splitQuatToSpinor_surjective :
    Function.Surjective (splitQuatToSpinor (R := R)) :=
  splitQuatToSpinor.surjective

/-- Image of the conjugate split quaternion `star q` under `splitQuatToSpinor`
(`main.tex:353–356`). -/
theorem splitQuatToSpinor_star (q : SplitQuaternion R) :
    splitQuatToSpinor (star q) = ![⟨q.re, -q.imK⟩, ⟨q.imI, -q.imJ⟩] := by
  funext k
  fin_cases k <;> ext <;> simp

end SplitQuatIso

section GenTribDefs

variable {R : Type*} [CommRing R]

/-- The third-order generalized Tribonacci linear recurrence
`V_{n+3} = r V_{n+2} + s V_{n+1} + t V_n` (`main.tex:199–202`). -/
@[expose]
def genTribRec (r s t : R) : LinearRecurrence R :=
  ⟨3, ![t, s, r]⟩

/-- Definitional expansion of `genTribRec`. -/
theorem genTribRec_def (r s t : R) :
    genTribRec r s t = ⟨3, ![t, s, r]⟩ := rfl

@[simp, grind =]
theorem genTribRec_order (r s t : R) : (genTribRec r s t).order = 3 := rfl

@[simp, grind =]
theorem genTribRec_coeffs (r s t : R) : (genTribRec r s t).coeffs = ![t, s, r] := rfl

/-- Characterization of solutions to `genTribRec r s t`. -/
theorem isSolution_genTribRec_iff (r s t : R) (u : ℕ → R) :
    (genTribRec r s t).IsSolution u ↔
      ∀ n : ℕ, u (n + 3) = r * u (n + 2) + s * u (n + 1) + t * u n := by
  dsimp only [LinearRecurrence.IsSolution, genTribRec]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero,
    Matrix.cons_val_zero, Nat.one_mod, Matrix.cons_val_one, Nat.mod_succ, Matrix.cons_val]
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩ <;> linear_combination h n

/-- Characteristic polynomial `X^3 - r X^2 - s X - t` of `genTribRec r s t` (`\eqref{chareq}`,
`main.tex:362–364`). -/
theorem charPoly_genTribRec (r s t : R) :
    (genTribRec r s t).charPoly = X ^ 3 - C r * X ^ 2 - C s * X - C t := by
  dsimp only [LinearRecurrence.charPoly, genTribRec]
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Matrix.cons_val_zero,
    Nat.one_mod, Matrix.cons_val_one, Nat.mod_succ, Matrix.cons_val, ← C_mul_X_pow_eq_monomial,
    pow_zero, mul_one, pow_one, map_one, one_mul]
  ring

/-- The generalized Tribonacci sequence `V_n(a, b, c; r, s, t)` (`main.tex:199–202`). -/
def genTribSeq (r s t a b c : R) : ℕ → R :=
  (genTribRec r s t).mkSol ![a, b, c]

/-- Definitional expansion of `genTribSeq`. -/
theorem genTribSeq_def (r s t a b c : R) :
    genTribSeq r s t a b c = (genTribRec r s t).mkSol ![a, b, c] := by rfl

@[simp, grind =]
theorem genTribSeq_zero (r s t a b c : R) : genTribSeq r s t a b c 0 = a := by
  simpa [genTribSeq_def] using (genTribRec r s t).mkSol_eq_init ![a, b, c] (0 : Fin 3)

@[simp, grind =]
theorem genTribSeq_one (r s t a b c : R) : genTribSeq r s t a b c 1 = b := by
  simpa [genTribSeq_def] using (genTribRec r s t).mkSol_eq_init ![a, b, c] (1 : Fin 3)

@[simp, grind =]
theorem genTribSeq_two (r s t a b c : R) : genTribSeq r s t a b c 2 = c := by
  simpa [genTribSeq_def] using (genTribRec r s t).mkSol_eq_init ![a, b, c] (2 : Fin 3)

/-- Recurrence relation satisfied by `genTribSeq`
(`\eqref{recurrencerelationgeneralizedgeneralized Tribonacci}`, `main.tex:200`). -/
theorem genTribSeq_add_three (r s t a b c : R) (n : ℕ) :
    genTribSeq r s t a b c (n + 3) =
      r * genTribSeq r s t a b c (n + 2) +
        s * genTribSeq r s t a b c (n + 1) +
        t * genTribSeq r s t a b c n :=
  (isSolution_genTribRec_iff r s t _).mp ((genTribRec r s t).is_sol_mkSol _) n

/-- `genTribSeq r s t a b c` is a solution of `genTribRec r s t`. -/
theorem isSolution_genTribSeq (r s t a b c : R) :
    (genTribRec r s t).IsSolution (genTribSeq r s t a b c) :=
  (genTribRec r s t).is_sol_mkSol _

/-- Index-3 recurrence for `genTribSeq` (`n ≥ 3`). -/
theorem genTribSeq_of_ge_three (r s t a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    genTribSeq r s t a b c n =
      r * genTribSeq r s t a b c (n - 1) +
        s * genTribSeq r s t a b c (n - 2) +
        t * genTribSeq r s t a b c (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simpa using genTribSeq_add_three r s t a b c m

/-- Value `V₃` of `genTribSeq`. -/
theorem genTribSeq_three (r s t a b c : R) :
    genTribSeq r s t a b c 3 = r * c + s * b + t * a := by
  simpa using genTribSeq_add_three r s t a b c 0

/-- Value `V₄` of `genTribSeq`. -/
theorem genTribSeq_four (r s t a b c : R) :
    genTribSeq r s t a b c 4 =
      (r ^ 2 + s) * c + (r * s + t) * b + r * t * a := by
  rw [show (4 : ℕ) = 1 + 3 by decide, genTribSeq_add_three, genTribSeq_three,
    genTribSeq_two, genTribSeq_one]
  ring

/-- Value `V₅` of `genTribSeq`. -/
theorem genTribSeq_five (r s t a b c : R) :
    genTribSeq r s t a b c 5 =
      (r ^ 3 + 2 * r * s + t) * c + (r ^ 2 * s + s ^ 2 + r * t) * b +
        (r ^ 2 * t + s * t) * a := by
  rw [show (5 : ℕ) = 2 + 3 by decide, genTribSeq_add_three, genTribSeq_four,
    genTribSeq_three, genTribSeq_two]
  ring

/-- The `n`-th generalized Tribonacci split quaternion
`V̌_n = V_n + V_{n+1} i + V_{n+2} j + V_{n+3} k ∈ SplitQuaternion R` (`main.tex:559`). -/
def genTribSplitQuat (r s t a b c : R) (n : ℕ) : SplitQuaternion R :=
  ⟨genTribSeq r s t a b c n, genTribSeq r s t a b c (n + 1),
    genTribSeq r s t a b c (n + 2), genTribSeq r s t a b c (n + 3)⟩

/-- Definitional expansion of `genTribSplitQuat`. -/
theorem genTribSplitQuat_def (r s t a b c : R) (n : ℕ) :
    genTribSplitQuat r s t a b c n =
      ⟨genTribSeq r s t a b c n, genTribSeq r s t a b c (n + 1),
        genTribSeq r s t a b c (n + 2), genTribSeq r s t a b c (n + 3)⟩ := by rfl

@[simp, grind =]
theorem re_genTribSplitQuat (r s t a b c : R) (n : ℕ) :
    (genTribSplitQuat r s t a b c n).re = genTribSeq r s t a b c n := by rfl

@[simp, grind =]
theorem imI_genTribSplitQuat (r s t a b c : R) (n : ℕ) :
    (genTribSplitQuat r s t a b c n).imI = genTribSeq r s t a b c (n + 1) := by rfl

@[simp, grind =]
theorem imJ_genTribSplitQuat (r s t a b c : R) (n : ℕ) :
    (genTribSplitQuat r s t a b c n).imJ = genTribSeq r s t a b c (n + 2) := by rfl

@[simp, grind =]
theorem imK_genTribSplitQuat (r s t a b c : R) (n : ℕ) :
    (genTribSplitQuat r s t a b c n).imK = genTribSeq r s t a b c (n + 3) := by rfl

/-- Initial value `V̌₀` (`main.tex:569`). -/
theorem genTribSplitQuat_zero (r s t a b c : R) :
    genTribSplitQuat r s t a b c 0 = ⟨a, b, c, r * c + s * b + t * a⟩ := by
  ext <;> simp [genTribSeq_three]

/-- Initial value `V̌₁` (`main.tex:570`). -/
theorem genTribSplitQuat_one (r s t a b c : R) :
    genTribSplitQuat r s t a b c 1 =
      ⟨b, c, r * c + s * b + t * a, (r ^ 2 + s) * c + (r * s + t) * b + r * t * a⟩ := by
  ext <;> simp [genTribSeq_three, genTribSeq_four]

/-- Initial value `V̌₂` (`main.tex:571–572`). -/
theorem genTribSplitQuat_two (r s t a b c : R) :
    genTribSplitQuat r s t a b c 2 =
      ⟨c, r * c + s * b + t * a, (r ^ 2 + s) * c + (r * s + t) * b + r * t * a,
        (r ^ 3 + 2 * r * s + t) * c + (r ^ 2 * s + s ^ 2 + r * t) * b +
          (r ^ 2 * t + s * t) * a⟩ := by
  ext <;> simp [genTribSeq_three, genTribSeq_four, genTribSeq_five]

/-- Recurrence relation for `genTribSplitQuat` (`main.tex:564`). -/
theorem genTribSplitQuat_add_three (r s t a b c : R) (n : ℕ) :
    genTribSplitQuat r s t a b c (n + 3) =
      r • genTribSplitQuat r s t a b c (n + 2) +
        s • genTribSplitQuat r s t a b c (n + 1) +
        t • genTribSplitQuat r s t a b c n := by
  ext <;> simp [genTribSeq_add_three]

/-- Conjugate of the `n`-th generalized Tribonacci split quaternion (`main.tex:575`). -/
theorem star_genTribSplitQuat (r s t a b c : R) (n : ℕ) :
    star (genTribSplitQuat r s t a b c n) =
      ⟨genTribSeq r s t a b c n, -genTribSeq r s t a b c (n + 1),
        -genTribSeq r s t a b c (n + 2), -genTribSeq r s t a b c (n + 3)⟩ := by
  ext <;> simp

/-- **Definition (`\label{generalized Tribonaccispinor}`, `main.tex:583–595`)**:
the `n`-th generalized Tribonacci hyperbolic spinor
`φ_n = splitQuatToSpinor (V̌_n) = [V_n + V_{n+3} j, -V_{n+1} + V_{n+2} j]`. -/
def genTribSpinor (r s t a b c : R) (n : ℕ) : Fin 2 → SplitComplex R :=
  splitQuatToSpinor (genTribSplitQuat r s t a b c n)

/-- Definitional expansion of `genTribSpinor`. -/
theorem genTribSpinor_def (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n =
      splitQuatToSpinor (genTribSplitQuat r s t a b c n) := by rfl

@[simp, grind =]
theorem genTribSpinor_zero_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n 0 = ⟨genTribSeq r s t a b c n, genTribSeq r s t a b c (n + 3)⟩ :=
  by rfl

@[simp, grind =]
theorem genTribSpinor_one_comp (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c n 1 =
      ⟨-genTribSeq r s t a b c (n + 1), genTribSeq r s t a b c (n + 2)⟩ := by rfl

/-- Initial value `φ₀` (`\eqref{values}`, `main.tex:602–605`). -/
theorem genTribSpinor_zero (r s t a b c : R) :
    genTribSpinor r s t a b c 0 = ![⟨a, r * c + s * b + t * a⟩, ⟨-b, c⟩] := by
  funext k
  fin_cases k <;> ext <;> simp [genTribSeq_three]

/-- Initial value `φ₁` (`\eqref{values}`, `main.tex:606–609`). -/
theorem genTribSpinor_one (r s t a b c : R) :
    genTribSpinor r s t a b c 1 =
      ![⟨b, (r ^ 2 + s) * c + (r * s + t) * b + r * t * a⟩,
        ⟨-c, r * c + s * b + t * a⟩] := by
  funext k
  fin_cases k <;> ext <;> simp [genTribSeq_three, genTribSeq_four]

/-- Initial value `φ₂` (`\eqref{values}`, `main.tex:610–613`). -/
theorem genTribSpinor_two (r s t a b c : R) :
    genTribSpinor r s t a b c 2 =
      ![⟨c, (r ^ 3 + 2 * r * s + t) * c + (r ^ 2 * s + s ^ 2 + r * t) * b +
          (r ^ 2 * t + s * t) * a⟩,
        ⟨-(r * c + s * b + t * a), (r ^ 2 + s) * c + (r * s + t) * b + r * t * a⟩] := by
  funext k
  fin_cases k <;> ext <;>
    simp [genTribSeq_three, genTribSeq_four, genTribSeq_five]

/-- Addition formula for `φ_n + φ_m` (`main.tex:620–633`). -/
theorem genTribSpinor_add (r s t a b c : R) (n m : ℕ) :
    genTribSpinor r s t a b c n + genTribSpinor r s t a b c m =
      ![⟨genTribSeq r s t a b c n + genTribSeq r s t a b c m,
          genTribSeq r s t a b c (n + 3) + genTribSeq r s t a b c (m + 3)⟩,
        ⟨-(genTribSeq r s t a b c (n + 1) + genTribSeq r s t a b c (m + 1)),
          genTribSeq r s t a b c (n + 2) + genTribSeq r s t a b c (m + 2)⟩] := by
  funext k
  fin_cases k <;> ext <;> simp; ring

/-- Subtraction formula for `φ_n - φ_m` (`main.tex:620–633`). -/
theorem genTribSpinor_sub (r s t a b c : R) (n m : ℕ) :
    genTribSpinor r s t a b c n - genTribSpinor r s t a b c m =
      ![⟨genTribSeq r s t a b c n - genTribSeq r s t a b c m,
          genTribSeq r s t a b c (n + 3) - genTribSeq r s t a b c (m + 3)⟩,
        ⟨-(genTribSeq r s t a b c (n + 1) - genTribSeq r s t a b c (m + 1)),
          genTribSeq r s t a b c (n + 2) - genTribSeq r s t a b c (m + 2)⟩] := by
  funext k
  fin_cases k <;> ext <;> simp; ring

/-- Scalar multiplication formula `λ • φ_n` (`main.tex:635–640`). -/
theorem smul_genTribSpinor (r s t a b c lam : R) (n : ℕ) :
    lam • genTribSpinor r s t a b c n =
      ![⟨lam * genTribSeq r s t a b c n, lam * genTribSeq r s t a b c (n + 3)⟩,
        ⟨-(lam * genTribSeq r s t a b c (n + 1)), lam * genTribSeq r s t a b c (n + 2)⟩] := by
  funext k
  fin_cases k <;> ext <;> simp

/-- **Theorem (`\label{recurrencerelation}`, `main.tex:643–648`, repaired to `n + 3`)**:
`φ_{n+3} = r • φ_{n+2} + s • φ_{n+1} + t • φ_n` for every `n : ℕ`. -/
theorem genTribSpinor_add_three (r s t a b c : R) (n : ℕ) :
    genTribSpinor r s t a b c (n + 3) =
      r • genTribSpinor r s t a b c (n + 2) +
        s • genTribSpinor r s t a b c (n + 1) +
        t • genTribSpinor r s t a b c n := by
  rw [genTribSpinor_def, genTribSplitQuat_add_three, map_add, map_add, map_smul, map_smul,
    map_smul]
  rfl

/-- **Theorem (`\label{recurrencerelation}`, `n ≥ 3` form)**:
`φ_n = r • φ_{n-1} + s • φ_{n-2} + t • φ_{n-3}` whenever `3 ≤ n`. -/
theorem genTribSpinor_recurrence_ge_three (r s t a b c : R) {n : ℕ} (hn : 3 ≤ n) :
    genTribSpinor r s t a b c n =
      r • genTribSpinor r s t a b c (n - 1) +
        s • genTribSpinor r s t a b c (n - 2) +
        t • genTribSpinor r s t a b c (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simpa using genTribSpinor_add_three r s t a b c m

/-- Componentwise `LinearRecurrence.IsSolution` along the pushforward of `genTribRec r s t` into
`SplitComplex R`. -/
theorem isSolution_genTribSpinor_comp (r s t a b c : R) (k : Fin 2) :
    ((genTribRec r s t).map (algebraMap R (SplitComplex R))).IsSolution
      (fun n ↦ genTribSpinor r s t a b c n k) := by
  rw [LinearRecurrence.map_def, genTribRec_def]
  dsimp only [LinearRecurrence.IsSolution]
  intro n
  have hrec := congrFun (genTribSpinor_add_three r s t a b c n) k
  simp only [Pi.add_apply, Pi.smul_apply] at hrec
  simp only [Algebra.smul_def] at hrec
  rw [hrec, Fin.sum_univ_three]
  simp only [Function.comp_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Matrix.cons_val_zero, Nat.one_mod, Matrix.cons_val_one, Nat.mod_succ, Matrix.cons_val,
    Nat.add_comm n]
  ring

end GenTribDefs

end Papers.arxiv_2405_13184
