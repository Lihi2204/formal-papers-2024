module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On some Properties
   of Generalized Tribonacci Spinors", arXiv:2404.11620 (v1), https://arxiv.org/abs/2404.11620v1,
   DOI: https://doi.org/10.32513/asetmj/1932200825016. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11620.SpinorQuaternion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugates, Norm, and Binet Formula for Generalized Tribonacci Spinors

Formalizes the first part of Section 2 of Gamaliel Cerda-Morales, *On some Properties of
Generalized Tribonacci Spinors* (`arXiv:2404.11620v1`): the four conjugates of generalized
Tribonacci spinors, their linear-algebraic relations (`cor:1`), the spinor norm and its
quaternion norm-square identity, and the Binet formulas for generalized Tribonacci spinors
(`teo:1`) and classic Tribonacci spinors, together with existence of distinct complex roots of
the Tribonacci characteristic polynomial.

## Main declarations

- `Papers.arxiv_2404_11620.genTribonacciQuatConjSpinor`,
  `Papers.arxiv_2404_11620.genTribonacciComplexConjSpinor`,
  `Papers.arxiv_2404_11620.genTribonacciCartanConjSpinor`,
  `Papers.arxiv_2404_11620.genTribonacciMateSpinor`: quaternion-conjugate, complex-conjugate,
  Cartan-conjugate, and mate spinors (`main.tex:154-164`).
- `Papers.arxiv_2404_11620.cartanC_mulVec_genTribonacciMateSpinor`,
  `Papers.arxiv_2404_11620.I_smul_genTribonacciCartanConjSpinor`,
  `Papers.arxiv_2404_11620.I_smul_cartanC_mulVec_genTribonacciCartanConjSpinor`: relations
  between spinor conjugates (`cor:1`, equations `cor:1`, `cor:2`, `cor:3`).
- `Papers.arxiv_2404_11620.genTribonacciSpinorNorm`,
  `Papers.arxiv_2404_11620.genTribonacciSpinorNorm_eq_quat_normSq`,
  `Papers.arxiv_2404_11620.genTribonacciSpinorNorm_eq_mate_cartanC`,
  `Papers.arxiv_2404_11620.genTribonacciSpinorNorm_eq_cartanConj_cartanC`: spinor norm and
  its matrix-transpose identities (`main.tex:182-186`).
- `Papers.arxiv_2404_11620.binetCoeffP`, `binetCoeffQ`, `binetCoeffR`, `binetRootSpinor`,
  `Papers.arxiv_2404_11620.genTribonacciSpinor_binet`: Binet formula for $\mathrm{A}_{v,n}$
  (`teo:1`, `eq:10`).
- `Papers.arxiv_2404_11620.tribonacciSpinor_binet`,
  `Papers.arxiv_2404_11620.exists_tribonacci_distinct_roots`: Binet formula for classic
  Tribonacci spinors $\mathrm{T}_n$ (`main.tex:210-219`) and non-vacuity of distinct roots.

## Source correspondence

- `main.tex`, Section 2 (`main.tex:154-219`), Definition
  (Conjugates), Corollary `cor:1` (`cor:1`, `cor:2`, `cor:3`), Definition (Norm), Theorem
  `teo:1` (`eq:10`), and Corollary (`main.tex:210-219`), proved under standard Lean axioms.

## Formalization Notes

- In `main.tex:185` (Definition (Norm)), the author writes
  $\overline{\mathrm{A}}_{v,n}^t \mathrm{A}_{v,n} = -\widehat{\mathrm{A}}_{v,n}^t \mathrm{C}^t
  \mathrm{A}_{v,n} = -i\widetilde{\mathrm{A}}_{v,n}^t \mathrm{C}^t \mathrm{A}_{v,n}$ with
  spurious leading minus signs: because $\mathrm{C}^T = -\mathrm{C}$ (`transpose_cartanC`),
  Corollary `cor:1` gives $\widehat{\mathrm{A}}_{v,n}^t \mathrm{C}^t =
  (\mathrm{C}\widehat{\mathrm{A}}_{v,n})^t = \overline{\mathrm{A}}_{v,n}^t$ and
  $i\widetilde{\mathrm{A}}_{v,n}^t \mathrm{C}^t = (i\mathrm{C}\widetilde{\mathrm{A}}_{v,n})^t =
  \overline{\mathrm{A}}_{v,n}^t$ with positive signs. Both corrected identities and explicit
  counterexamples disproving the printed minus signs at $n = 0$ for the classic Tribonacci
  spinor are formalized below.
-/

namespace Papers.arxiv_2404_11620

public section

open Complex Matrix

/-! ### Spinor conjugates (`main.tex:154-164`) -/

/-- The generalized Tribonacci spinor $\mathrm{A}_{v,n}^* = \sigma(Q_{v,n}^*)$ associated to
the conjugate quaternion $Q_{v,n}^*$ (`main.tex:155`). -/
def genTribonacciQuatConjSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Spinor :=
  vivarelliMap (star (genTribonacciQuat V₀ V₁ V₂ r s t n))

theorem genTribonacciQuatConjSpinor_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciQuatConjSpinor V₀ V₁ V₂ r s t n =
      vivarelliMap (star (genTribonacciQuat V₀ V₁ V₂ r s t n)) := by
  unfold genTribonacciQuatConjSpinor; rfl

/-- Coordinate form of $\mathrm{A}_{v,n}^* = [-V_{n+3} + i V_n, -V_{n+1} - i V_{n+2}]^T$
(`main.tex:155`). -/
theorem genTribonacciQuatConjSpinor_eq_mkSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciQuatConjSpinor V₀ V₁ V₂ r s t n =
      mkSpinor
        (-(genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ) +
          I * (genTribonacci V₀ V₁ V₂ r s t n : ℂ))
        (-(genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ) -
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ)) := by
  rw [genTribonacciQuatConjSpinor_def, vivarelliMap_star]
  simp

/-- Ordinary componentwise complex conjugate $\overline{\mathrm{A}}_{v,n}$ of a generalized
Tribonacci spinor (`main.tex:157`). -/
def genTribonacciComplexConjSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Spinor :=
  spinorConj (genTribonacciSpinor V₀ V₁ V₂ r s t n)

theorem genTribonacciComplexConjSpinor_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciComplexConjSpinor V₀ V₁ V₂ r s t n =
      spinorConj (genTribonacciSpinor V₀ V₁ V₂ r s t n) := by
  unfold genTribonacciComplexConjSpinor; rfl

/-- Coordinate form of $\overline{\mathrm{A}}_{v,n} = [V_{n+3} - i V_n, V_{n+1} - i V_{n+2}]^T$
(`main.tex:157`). -/
theorem genTribonacciComplexConjSpinor_eq_mkSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciComplexConjSpinor V₀ V₁ V₂ r s t n =
      mkSpinor
        ((genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ) -
          I * (genTribonacci V₀ V₁ V₂ r s t n : ℂ))
        ((genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ) -
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ)) := by
  rw [genTribonacciComplexConjSpinor_def]
  apply spinor_ext
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]

/-- Cartan spinor conjugate $\widetilde{\mathrm{A}}_{v,n} = i \mathrm{C}
\overline{\mathrm{A}}_{v,n}$ of a generalized Tribonacci spinor (`main.tex:159-160`). -/
def genTribonacciCartanConjSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Spinor :=
  cartanSpinorConj (genTribonacciSpinor V₀ V₁ V₂ r s t n)

theorem genTribonacciCartanConjSpinor_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciCartanConjSpinor V₀ V₁ V₂ r s t n =
      cartanSpinorConj (genTribonacciSpinor V₀ V₁ V₂ r s t n) := by
  unfold genTribonacciCartanConjSpinor; rfl

/-- Coordinate form of $\widetilde{\mathrm{A}}_{v,n} = [V_{n+2} + i V_{n+1}, -V_n - i V_{n+3}]^T$
(`main.tex:160`). -/
theorem genTribonacciCartanConjSpinor_eq_mkSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciCartanConjSpinor V₀ V₁ V₂ r s t n =
      mkSpinor
        ((genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) +
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ))
        (-(genTribonacci V₀ V₁ V₂ r s t n : ℂ) -
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ)) := by
  rw [genTribonacciCartanConjSpinor_def, cartanSpinorConj_eq_mkSpinor]
  apply spinor_ext
  · simp only [mkSpinor_zero, genTribonacciSpinor_one_coord, star_add, star_mul,
      Complex.star_def, conj_ofReal, conj_I]
    linear_combination -(genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) * I_sq
  · simp only [mkSpinor_one, genTribonacciSpinor_zero_coord, star_add, star_mul,
      Complex.star_def, conj_ofReal, conj_I]
    linear_combination (genTribonacci V₀ V₁ V₂ r s t n : ℂ) * I_sq

/-- Spinor mate $\widehat{\mathrm{A}}_{v,n} = -\mathrm{C} \overline{\mathrm{A}}_{v,n}$ of a
generalized Tribonacci spinor (`main.tex:162-163`). -/
def genTribonacciMateSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Spinor :=
  spinorMate (genTribonacciSpinor V₀ V₁ V₂ r s t n)

theorem genTribonacciMateSpinor_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciMateSpinor V₀ V₁ V₂ r s t n =
      spinorMate (genTribonacciSpinor V₀ V₁ V₂ r s t n) := by
  unfold genTribonacciMateSpinor; rfl

/-- Coordinate form of $\widehat{\mathrm{A}}_{v,n} = [-V_{n+1} + i V_{n+2}, V_{n+3} - i V_n]^T$
(`main.tex:163`). -/
theorem genTribonacciMateSpinor_eq_mkSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciMateSpinor V₀ V₁ V₂ r s t n =
      mkSpinor
        (-(genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ) +
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ))
        ((genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ) -
          I * (genTribonacci V₀ V₁ V₂ r s t n : ℂ)) := by
  rw [genTribonacciMateSpinor_def, spinorMate_eq_mkSpinor]
  apply spinor_ext
  · simp [sub_eq_add_neg]; ring
  · simp [sub_eq_add_neg]

/-! ### Relations between spinor conjugates (`cor:1`, `main.tex:168-180`) -/

/-- First relation of Corollary `cor:1`: $\mathrm{C} \widehat{\mathrm{A}}_{v,n} =
\overline{\mathrm{A}}_{v,n}$ (`eq:cor:1`). -/
theorem cartanC_mulVec_genTribonacciMateSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    cartanC *ᵥ genTribonacciMateSpinor V₀ V₁ V₂ r s t n =
      genTribonacciComplexConjSpinor V₀ V₁ V₂ r s t n := by
  rw [genTribonacciMateSpinor_eq_mkSpinor, genTribonacciComplexConjSpinor_eq_mkSpinor]
  apply spinor_ext
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Second relation of Corollary `cor:1`: $i \widetilde{\mathrm{A}}_{v,n} =
\widehat{\mathrm{A}}_{v,n}$ (`eq:cor:2`). -/
theorem I_smul_genTribonacciCartanConjSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    I • genTribonacciCartanConjSpinor V₀ V₁ V₂ r s t n =
      genTribonacciMateSpinor V₀ V₁ V₂ r s t n := by
  rw [genTribonacciCartanConjSpinor_eq_mkSpinor, genTribonacciMateSpinor_eq_mkSpinor]
  apply spinor_ext
  · simp only [Pi.smul_apply, smul_eq_mul, mkSpinor_zero]
    calc
      I * ((genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) +
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ))
        = I * (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) +
            I ^ 2 * (genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ) := by ring
      _ = -(genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ) +
            I * (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) := by rw [I_sq]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mkSpinor_one]
    calc
      I * (-(genTribonacci V₀ V₁ V₂ r s t n : ℂ) -
          I * (genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ))
        = -I * (genTribonacci V₀ V₁ V₂ r s t n : ℂ) -
            I ^ 2 * (genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ) := by ring
      _ = (genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ) -
            I * (genTribonacci V₀ V₁ V₂ r s t n : ℂ) := by rw [I_sq]; ring

/-- Third relation of Corollary `cor:1`: $i \mathrm{C} \widetilde{\mathrm{A}}_{v,n} =
\overline{\mathrm{A}}_{v,n}$ (`eq:cor:3`). -/
theorem I_smul_cartanC_mulVec_genTribonacciCartanConjSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    I • (cartanC *ᵥ genTribonacciCartanConjSpinor V₀ V₁ V₂ r s t n) =
      genTribonacciComplexConjSpinor V₀ V₁ V₂ r s t n := by
  rw [← Matrix.mulVec_smul, I_smul_genTribonacciCartanConjSpinor,
    cartanC_mulVec_genTribonacciMateSpinor]

/-! ### Spinor norm and erratum correction (`main.tex:182-186`) -/

/-- Norm $\overline{\mathrm{A}}_{v,n}^t \mathrm{A}_{v,n}$ of a generalized Tribonacci spinor
(`main.tex:183`). -/
def genTribonacciSpinorNorm (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : ℂ :=
  dotProduct (genTribonacciComplexConjSpinor V₀ V₁ V₂ r s t n)
    (genTribonacciSpinor V₀ V₁ V₂ r s t n)

theorem genTribonacciSpinorNorm_def (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinorNorm V₀ V₁ V₂ r s t n =
      dotProduct (genTribonacciComplexConjSpinor V₀ V₁ V₂ r s t n)
        (genTribonacciSpinor V₀ V₁ V₂ r s t n) := by
  unfold genTribonacciSpinorNorm; rfl

/-- Equality of the generalized Tribonacci spinor norm and the quaternion norm-square
$Nr(Q_{v,n})$ (`main.tex:183`). -/
theorem genTribonacciSpinorNorm_eq_quat_normSq (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinorNorm V₀ V₁ V₂ r s t n =
      ((genTribonacciQuat V₀ V₁ V₂ r s t n).normSq : ℂ) := by
  rw [genTribonacciSpinorNorm_def, genTribonacciComplexConjSpinor_eq_mkSpinor]
  simp [dotProduct, Fin.sum_univ_two, Quaternion.normSq_def]
  linear_combination
    -(genTribonacci V₀ V₁ V₂ r s t n : ℂ) ^ 2 * I_sq -
    (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) ^ 2 * I_sq

/-- Corrected mate-transpose formula for the spinor norm (`main.tex:185`):
$\overline{\mathrm{A}}_{v,n}^t \mathrm{A}_{v,n} =
\widehat{\mathrm{A}}_{v,n}^t \mathrm{C}^t \mathrm{A}_{v,n}$. -/
theorem genTribonacciSpinorNorm_eq_mate_cartanC (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinorNorm V₀ V₁ V₂ r s t n =
      dotProduct (genTribonacciMateSpinor V₀ V₁ V₂ r s t n)
        (cartanCᵀ *ᵥ genTribonacciSpinor V₀ V₁ V₂ r s t n) := by
  rw [genTribonacciSpinorNorm_def, ← cartanC_mulVec_genTribonacciMateSpinor,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Corrected Cartan-conjugate transpose formula for the spinor norm (`main.tex:185`):
$\overline{\mathrm{A}}_{v,n}^t \mathrm{A}_{v,n} =
i \widetilde{\mathrm{A}}_{v,n}^t \mathrm{C}^t \mathrm{A}_{v,n}$. -/
theorem genTribonacciSpinorNorm_eq_cartanConj_cartanC (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinorNorm V₀ V₁ V₂ r s t n =
      I * dotProduct (genTribonacciCartanConjSpinor V₀ V₁ V₂ r s t n)
        (cartanCᵀ *ᵥ genTribonacciSpinor V₀ V₁ V₂ r s t n) := by
  rw [genTribonacciSpinorNorm_def, ← I_smul_cartanC_mulVec_genTribonacciCartanConjSpinor,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Counterexample at $n = 0$ for the classic Tribonacci spinor disproving the printed minus
sign in $-\widehat{\mathrm{A}}_{v,n}^t \mathrm{C}^t \mathrm{A}_{v,n}$ (`main.tex:185`). -/
theorem erratum_norm_mate_sign_counterexample :
    genTribonacciSpinorNorm 0 1 1 1 1 1 0 ≠
      -dotProduct (genTribonacciMateSpinor 0 1 1 1 1 1 0)
        (cartanCᵀ *ᵥ genTribonacciSpinor 0 1 1 1 1 1 0) := by
  rw [← genTribonacciSpinorNorm_eq_mate_cartanC, genTribonacciSpinorNorm_eq_quat_normSq]
  simp [Quaternion.normSq_def, ← tribonacciSeq_def]
  norm_num

/-- Counterexample at $n = 0$ for the classic Tribonacci spinor disproving the printed minus
sign in $-i\widetilde{\mathrm{A}}_{v,n}^t \mathrm{C}^t \mathrm{A}_{v,n}$ (`main.tex:185`). -/
theorem erratum_norm_cartanConj_sign_counterexample :
    genTribonacciSpinorNorm 0 1 1 1 1 1 0 ≠
      -I * dotProduct (genTribonacciCartanConjSpinor 0 1 1 1 1 1 0)
        (cartanCᵀ *ᵥ genTribonacciSpinor 0 1 1 1 1 1 0) := by
  rw [neg_mul, ← genTribonacciSpinorNorm_eq_cartanConj_cartanC,
    genTribonacciSpinorNorm_eq_quat_normSq]
  simp [Quaternion.normSq_def, ← tribonacciSeq_def]
  norm_num

/-! ### Binet formula for Tribonacci spinors (`teo:1`, `main.tex:189-219`) -/

/-- Binet coefficient $\mathrm{P} = V_2 - (\omega_1 + \omega_2) V_1 + \omega_1 \omega_2 V_0$
(`eq:66`, `main.tex:118`). -/
def binetCoeffP (V₀ V₁ V₂ : ℝ) (ω₁ ω₂ : ℂ) : ℂ :=
  (V₂ : ℂ) - (ω₁ + ω₂) * (V₁ : ℂ) + ω₁ * ω₂ * (V₀ : ℂ)

/-- Binet coefficient $\mathrm{Q} = V_2 - (\alpha + \omega_2) V_1 + \alpha \omega_2 V_0$
(`eq:66`, `main.tex:118`). -/
def binetCoeffQ (V₀ V₁ V₂ : ℝ) (α ω₂ : ℂ) : ℂ :=
  (V₂ : ℂ) - (α + ω₂) * (V₁ : ℂ) + α * ω₂ * (V₀ : ℂ)

/-- Binet coefficient $\mathrm{R} = V_2 - (\alpha + \omega_1) V_1 + \alpha \omega_1 V_0$
(`eq:66`, `main.tex:118`). -/
def binetCoeffR (V₀ V₁ V₂ : ℝ) (α ω₁ : ℂ) : ℂ :=
  (V₂ : ℂ) - (α + ω₁) * (V₁ : ℂ) + α * ω₁ * (V₀ : ℂ)

/-- Characteristic root spinor $[z^3 + i, z + i z^2]^T$ appearing in the Binet formula
(`eq:10`, `main.tex:193-194`). -/
def binetRootSpinor (z : ℂ) : Spinor :=
  mkSpinor (z ^ 3 + I) (z + I * z ^ 2)

@[simp]
theorem binetRootSpinor_zero (z : ℂ) : binetRootSpinor z 0 = z ^ 3 + I := by
  unfold binetRootSpinor; rfl

@[simp]
theorem binetRootSpinor_one (z : ℂ) : binetRootSpinor z 1 = z + I * z ^ 2 := by
  unfold binetRootSpinor; rfl

private noncomputable def scalarBinet (V₀ V₁ V₂ : ℝ) (α ω₁ ω₂ : ℂ) (k : ℕ) : ℂ :=
  (binetCoeffP V₀ V₁ V₂ ω₁ ω₂ * α ^ k) / ((α - ω₁) * (α - ω₂)) -
    (binetCoeffQ V₀ V₁ V₂ α ω₂ * ω₁ ^ k) / ((α - ω₁) * (ω₁ - ω₂)) +
    (binetCoeffR V₀ V₁ V₂ α ω₁ * ω₂ ^ k) / ((α - ω₂) * (ω₁ - ω₂))

private theorem scalarBinet_zero (V₀ V₁ V₂ : ℝ) {α ω₁ ω₂ : ℂ}
    (h1 : α ≠ ω₁) (h2 : α ≠ ω₂) (h3 : ω₁ ≠ ω₂) :
    scalarBinet V₀ V₁ V₂ α ω₁ ω₂ 0 = (V₀ : ℂ) := by
  have d1 : α - ω₁ ≠ 0 := sub_ne_zero.mpr h1
  have d2 : α - ω₂ ≠ 0 := sub_ne_zero.mpr h2
  have d3 : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr h3
  unfold scalarBinet binetCoeffP binetCoeffQ binetCoeffR
  simp only [pow_zero, mul_one]
  field_simp [d1, d2, d3]
  ring

private theorem scalarBinet_one (V₀ V₁ V₂ : ℝ) {α ω₁ ω₂ : ℂ}
    (h1 : α ≠ ω₁) (h2 : α ≠ ω₂) (h3 : ω₁ ≠ ω₂) :
    scalarBinet V₀ V₁ V₂ α ω₁ ω₂ 1 = (V₁ : ℂ) := by
  have d1 : α - ω₁ ≠ 0 := sub_ne_zero.mpr h1
  have d2 : α - ω₂ ≠ 0 := sub_ne_zero.mpr h2
  have d3 : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr h3
  unfold scalarBinet binetCoeffP binetCoeffQ binetCoeffR
  simp only [pow_one]
  field_simp [d1, d2, d3]
  ring

private theorem scalarBinet_two (V₀ V₁ V₂ : ℝ) {α ω₁ ω₂ : ℂ}
    (h1 : α ≠ ω₁) (h2 : α ≠ ω₂) (h3 : ω₁ ≠ ω₂) :
    scalarBinet V₀ V₁ V₂ α ω₁ ω₂ 2 = (V₂ : ℂ) := by
  have d1 : α - ω₁ ≠ 0 := sub_ne_zero.mpr h1
  have d2 : α - ω₂ ≠ 0 := sub_ne_zero.mpr h2
  have d3 : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr h3
  unfold scalarBinet binetCoeffP binetCoeffQ binetCoeffR
  field_simp [d1, d2, d3]
  ring

private theorem scalarBinet_add_three (V₀ V₁ V₂ r s t : ℝ) {α ω₁ ω₂ : ℂ}
    (hα : α ^ 3 = (r : ℂ) * α ^ 2 + (s : ℂ) * α + (t : ℂ))
    (hω₁ : ω₁ ^ 3 = (r : ℂ) * ω₁ ^ 2 + (s : ℂ) * ω₁ + (t : ℂ))
    (hω₂ : ω₂ ^ 3 = (r : ℂ) * ω₂ ^ 2 + (s : ℂ) * ω₂ + (t : ℂ)) (k : ℕ) :
    scalarBinet V₀ V₁ V₂ α ω₁ ω₂ (k + 3) =
      (r : ℂ) * scalarBinet V₀ V₁ V₂ α ω₁ ω₂ (k + 2) +
        (s : ℂ) * scalarBinet V₀ V₁ V₂ α ω₁ ω₂ (k + 1) +
        (t : ℂ) * scalarBinet V₀ V₁ V₂ α ω₁ ω₂ k := by
  have pα : α ^ (k + 3) =
      (r : ℂ) * α ^ (k + 2) + (s : ℂ) * α ^ (k + 1) + (t : ℂ) * α ^ k := by
    calc
      α ^ (k + 3) = α ^ k * α ^ 3 := by ring
      _ = α ^ k * ((r : ℂ) * α ^ 2 + (s : ℂ) * α + (t : ℂ)) := by rw [hα]
      _ = (r : ℂ) * α ^ (k + 2) + (s : ℂ) * α ^ (k + 1) + (t : ℂ) * α ^ k := by ring
  have pω₁ : ω₁ ^ (k + 3) =
      (r : ℂ) * ω₁ ^ (k + 2) + (s : ℂ) * ω₁ ^ (k + 1) + (t : ℂ) * ω₁ ^ k := by
    calc
      ω₁ ^ (k + 3) = ω₁ ^ k * ω₁ ^ 3 := by ring
      _ = ω₁ ^ k * ((r : ℂ) * ω₁ ^ 2 + (s : ℂ) * ω₁ + (t : ℂ)) := by rw [hω₁]
      _ = (r : ℂ) * ω₁ ^ (k + 2) + (s : ℂ) * ω₁ ^ (k + 1) + (t : ℂ) * ω₁ ^ k := by ring
  have pω₂ : ω₂ ^ (k + 3) =
      (r : ℂ) * ω₂ ^ (k + 2) + (s : ℂ) * ω₂ ^ (k + 1) + (t : ℂ) * ω₂ ^ k := by
    calc
      ω₂ ^ (k + 3) = ω₂ ^ k * ω₂ ^ 3 := by ring
      _ = ω₂ ^ k * ((r : ℂ) * ω₂ ^ 2 + (s : ℂ) * ω₂ + (t : ℂ)) := by rw [hω₂]
      _ = (r : ℂ) * ω₂ ^ (k + 2) + (s : ℂ) * ω₂ ^ (k + 1) + (t : ℂ) * ω₂ ^ k := by ring
  unfold scalarBinet
  rw [pα, pω₁, pω₂]
  ring

private theorem genTribonacci_eq_scalarBinet (V₀ V₁ V₂ r s t : ℝ) {α ω₁ ω₂ : ℂ}
    (hpoly : ∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) =
      x ^ 3 - (r : ℂ) * x ^ 2 - (s : ℂ) * x - (t : ℂ))
    (h1 : α ≠ ω₁) (h2 : α ≠ ω₂) (h3 : ω₁ ≠ ω₂) (k : ℕ) :
    (genTribonacci V₀ V₁ V₂ r s t k : ℂ) = scalarBinet V₀ V₁ V₂ α ω₁ ω₂ k := by
  have hα : α ^ 3 = (r : ℂ) * α ^ 2 + (s : ℂ) * α + (t : ℂ) := by
    have h := hpoly α
    linear_combination -h
  have hω₁ : ω₁ ^ 3 = (r : ℂ) * ω₁ ^ 2 + (s : ℂ) * ω₁ + (t : ℂ) := by
    have h := hpoly ω₁
    linear_combination -h
  have hω₂ : ω₂ ^ 3 = (r : ℂ) * ω₂ ^ 2 + (s : ℂ) * ω₂ + (t : ℂ) := by
    have h := hpoly ω₂
    linear_combination -h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [scalarBinet_zero V₀ V₁ V₂ h1 h2 h3]
    | 1 => simp [scalarBinet_one V₀ V₁ V₂ h1 h2 h3]
    | 2 => simp [scalarBinet_two V₀ V₁ V₂ h1 h2 h3]
    | m + 3 =>
      rw [genTribonacci_add_three, scalarBinet_add_three V₀ V₁ V₂ r s t hα hω₁ hω₂]
      simp only [ofReal_add, ofReal_mul]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]

/-- Binet formula for the $n$-th generalized Tribonacci spinor $\mathrm{A}_{v,n}$
(`teo:1`, `eq:10`, `main.tex:189-208`). -/
theorem genTribonacciSpinor_binet (V₀ V₁ V₂ r s t : ℝ) {α ω₁ ω₂ : ℂ}
    (hpoly : ∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) =
      x ^ 3 - (r : ℂ) * x ^ 2 - (s : ℂ) * x - (t : ℂ))
    (h1 : α ≠ ω₁) (h2 : α ≠ ω₂) (h3 : ω₁ ≠ ω₂) (n : ℕ) :
    genTribonacciSpinor V₀ V₁ V₂ r s t n =
      ((binetCoeffP V₀ V₁ V₂ ω₁ ω₂ * α ^ n) / ((α - ω₁) * (α - ω₂))) • binetRootSpinor α -
        ((binetCoeffQ V₀ V₁ V₂ α ω₂ * ω₁ ^ n) / ((α - ω₁) * (ω₁ - ω₂))) • binetRootSpinor ω₁ +
        ((binetCoeffR V₀ V₁ V₂ α ω₁ * ω₂ ^ n) / ((α - ω₂) * (ω₁ - ω₂))) • binetRootSpinor ω₂ := by
  have hB := genTribonacci_eq_scalarBinet V₀ V₁ V₂ r s t hpoly h1 h2 h3
  apply spinor_ext
  · rw [genTribonacciSpinor_zero_coord, hB (n + 3), hB n]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, binetRootSpinor_zero,
      scalarBinet]
    ring
  · rw [genTribonacciSpinor_one_coord, hB (n + 1), hB (n + 2)]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, binetRootSpinor_one,
      scalarBinet]
    ring

private theorem sum_roots_tribonacci {α ω₁ ω₂ : ℂ}
    (hpoly : ∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) = x ^ 3 - x ^ 2 - x - 1) :
    α + ω₁ + ω₂ = 1 := by
  have h0 := hpoly 0
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  linear_combination -(h1 + hm1) / 2 + h0

/-- Binet formula for the $n$-th classic Tribonacci spinor $\mathrm{T}_n$
(`main.tex:210-219`). -/
theorem tribonacciSpinor_binet {α ω₁ ω₂ : ℂ}
    (hpoly : ∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) = x ^ 3 - x ^ 2 - x - 1)
    (h1 : α ≠ ω₁) (h2 : α ≠ ω₂) (h3 : ω₁ ≠ ω₂) (n : ℕ) :
    tribonacciSpinor n =
      (α ^ (n + 1) / ((α - ω₁) * (α - ω₂))) • binetRootSpinor α -
        (ω₁ ^ (n + 1) / ((α - ω₁) * (ω₁ - ω₂))) • binetRootSpinor ω₁ +
        (ω₂ ^ (n + 1) / ((α - ω₂) * (ω₁ - ω₂))) • binetRootSpinor ω₂ := by
  have hsum := sum_roots_tribonacci hpoly
  have hP : binetCoeffP 0 1 1 ω₁ ω₂ = α := by
    unfold binetCoeffP; simp; linear_combination -hsum
  have hQ : binetCoeffQ 0 1 1 α ω₂ = ω₁ := by
    unfold binetCoeffQ; simp; linear_combination -hsum
  have hR : binetCoeffR 0 1 1 α ω₁ = ω₂ := by
    unfold binetCoeffR; simp; linear_combination -hsum
  rw [tribonacciSpinor_def, genTribonacciSpinor_binet 0 1 1 1 1 1 (by simpa using hpoly) h1 h2 h3 n,
    hP, hQ, hR]
  simp [pow_succ']

private theorem tribonacci_poly_no_double_root {r : ℂ}
    (hr : r ^ 3 - r ^ 2 - r - 1 = 0) (hr' : 3 * r ^ 2 - 2 * r - 1 = 0) : False := by
  have h22 : (22 : ℂ) = 0 := by
    calc
      (22 : ℂ) = (12 * r - 23) * (r ^ 3 - r ^ 2 - r - 1) +
          (-4 * r ^ 2 + 9 * r + 1) * (3 * r ^ 2 - 2 * r - 1) := by ring
      _ = 0 := by rw [hr, hr']; ring
  norm_num at h22

private theorem tribonacci_roots_distinct {α ω₁ ω₂ : ℂ}
    (hpoly : ∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) = x ^ 3 - x ^ 2 - x - 1) :
    α ≠ ω₁ ∧ α ≠ ω₂ ∧ ω₁ ≠ ω₂ := by
  have h0 := hpoly 0
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  have e1 : α + ω₁ + ω₂ = 1 := by linear_combination -(h1 + hm1) / 2 + h0
  have e2 : α * ω₁ + α * ω₂ + ω₁ * ω₂ = -1 := by linear_combination (h1 - hm1) / 2
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst h
    have hr : α ^ 3 - α ^ 2 - α - 1 = 0 := by
      have := hpoly α
      linear_combination -this
    have hr' : 3 * α ^ 2 - 2 * α - 1 = 0 := by
      linear_combination 2 * α * e1 - e2
    exact tribonacci_poly_no_double_root hr hr'
  · intro h
    subst h
    have hr : α ^ 3 - α ^ 2 - α - 1 = 0 := by
      have := hpoly α
      linear_combination -this
    have hr' : 3 * α ^ 2 - 2 * α - 1 = 0 := by
      linear_combination 2 * α * e1 - e2
    exact tribonacci_poly_no_double_root hr hr'
  · intro h
    subst h
    have hr : ω₁ ^ 3 - ω₁ ^ 2 - ω₁ - 1 = 0 := by
      have := hpoly ω₁
      linear_combination -this
    have hr' : 3 * ω₁ ^ 2 - 2 * ω₁ - 1 = 0 := by
      linear_combination 2 * ω₁ * e1 - e2
    exact tribonacci_poly_no_double_root hr hr'

/-- Existence of three pairwise distinct complex roots of the classic Tribonacci characteristic
polynomial $x^3 - x^2 - x - 1$, establishing non-vacuity of `tribonacciSpinor_binet`. -/
theorem exists_tribonacci_distinct_roots :
    ∃ α ω₁ ω₂ : ℂ,
      (∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) = x ^ 3 - x ^ 2 - x - 1) ∧
        α ≠ ω₁ ∧ α ≠ ω₂ ∧ ω₁ ≠ ω₂ := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1
  have hp_deg : 0 < p.degree := by
    by_contra! hle
    have hc := Polynomial.eq_C_of_degree_le_zero hle
    have h0 : p.eval 0 = p.coeff 0 := by rw [hc]; simp
    have h2 : p.eval 2 = p.coeff 0 := by rw [hc]; simp
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at h0 h2
    norm_num at h0 h2
  obtain ⟨α, hα_root⟩ := Complex.exists_root hp_deg
  have hα : α ^ 3 - α ^ 2 - α - 1 = 0 := by
    simpa [p] using hα_root
  let q : Polynomial ℂ :=
    Polynomial.X ^ 2 + Polynomial.C (α - 1) * Polynomial.X + Polynomial.C (α ^ 2 - α - 1)
  have hq_deg : 0 < q.degree := by
    by_contra! hle
    have hc := Polynomial.eq_C_of_degree_le_zero hle
    have h0 : q.eval 0 = q.coeff 0 := by rw [hc]; simp
    have h1 : q.eval 1 = q.coeff 0 := by rw [hc]; simp
    have hm1 : q.eval (-1) = q.coeff 0 := by rw [hc]; simp
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h0 h1 hm1
    have h2 : (2 : ℂ) = 0 := by linear_combination h1 + hm1 - 2 * h0
    norm_num at h2
  obtain ⟨ω₁, hω₁_root⟩ := Complex.exists_root hq_deg
  have hω₁ : ω₁ ^ 2 + (α - 1) * ω₁ + (α ^ 2 - α - 1) = 0 := by
    simpa [q] using hω₁_root
  let ω₂ : ℂ := 1 - α - ω₁
  have hpoly : ∀ x : ℂ, (x - α) * (x - ω₁) * (x - ω₂) = x ^ 3 - x ^ 2 - x - 1 := by
    intro x
    dsimp [ω₂]
    linear_combination -(x - α) * hω₁ - hα
  obtain ⟨h1, h2, h3⟩ := tribonacci_roots_distinct hpoly
  exact ⟨α, ω₁, ω₂, hpoly, h1, h2, h3⟩

end

end Papers.arxiv_2404_11620
