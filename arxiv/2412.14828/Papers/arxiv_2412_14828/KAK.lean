module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.MagicBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.LinearAlgebra.Matrix.UnitarySymmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KAK Decomposition, Weyl Chamber Uniqueness, and Local Equivalence (`main.tex:258-334`)

Proves the Cartan (KAK) decomposition of `SU(4)` (`main.tex:260-266`), the uniqueness of Weyl
chamber interaction coefficients (`main.tex:260-270`), the local-equivalence characterization
(Definition 2, `main.tex:306-308`), the quotient identification `W = ℝ³ / ≈` (`main.tex:328-333`),
and the exact Weyl coordinates of standard 2-qubit gates (Fig. 1, `main.tex:276-303`),
unconditionally under standard Lean axioms.

## Main definitions

- `makhlinMatrix`: the matrix `M(U) = (Q† U Q)ᵀ (Q† U Q)` encoding local-equivalence invariants.
- `interactionCoeffs`: the unique Weyl chamber interaction vector `k(U) ∈ W` for any `U : Gate 2`.

## Main results

- `kak_decomposition`: every `U ∈ SU(4)` admits a unique `k ∈ W`, `A₀, A₁, B₀, B₁ ∈ SU(2)`, and
  `g ∈ {1, i}` with `U = g • (A₀ ⊗ A₁) · canonicalMatrix k · (B₀ ⊗ B₁)` (`main.tex:260-266`).
- `locallyEquiv_iff_interactionCoeffs_eq`: two 2-qubit unitaries are locally equivalent iff they
  share the same interaction coefficients in `W` (`main.tex:306-308`).
- `existsUnique_weylChamber_weylEquiv`: every `k ∈ ℝ³` has a unique Weyl-equivalent point in `W`.
- `interactionCoeffs_sqisw`, `interactionCoeffs_cnot`, `interactionCoeffs_cz`,
  `interactionCoeffs_swap`, `interactionCoeffs_iswap`, `interactionCoeffs_rzz_mem_W'`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

private lemma sqrt_two_sq_k : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma ofReal_map_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma ofReal_map_one :
    (1 : Matrix (Fin 4) (Fin 4) ℝ).map ((↑) : ℝ → ℂ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

private lemma exp_I_mul_conj_k (r : ℝ) :
    Complex.exp (I * (r : ℂ)) * (starRingEnd ℂ) (Complex.exp (I * (r : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : I * (r : ℂ) + (starRingEnd ℂ) (I * (r : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h, Complex.exp_zero]

/-! ### Makhlin matrix `M(U)` and trace invariants for KAK uniqueness -/

/-- The Makhlin matrix `M(U) = (Q† U Q)ᵀ (Q† U Q)` in the magic basis for
`U : Matrix (Fin 4) (Fin 4) ℂ`. -/
noncomputable def makhlinMatrix (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (star magicQ * U * magicQ)ᵀ * (star magicQ * U * magicQ)

/-- Formula for `makhlinMatrix`. -/
theorem makhlinMatrix_eq (U : Matrix (Fin 4) (Fin 4) ℂ) :
    makhlinMatrix U = (star magicQ * U * magicQ)ᵀ * (star magicQ * U * magicQ) := by rfl

/-- Conjugating `U` on the left by `A₀ ⊗ A₁` (`Aᵢ ∈ SU(2)`) leaves `makhlinMatrix` unchanged;
multiplying on the right by `B₀ ⊗ B₁` conjugates `makhlinMatrix` by `O ∈ SO(4)`. -/
theorem makhlinMatrix_kak_form {A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hA₀ : A₀ ∈ specialUnitaryGroup (Fin 2) ℂ) (hA₁ : A₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hB₀ : B₀ ∈ specialUnitaryGroup (Fin 2) ℂ) (hB₁ : B₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (g : ℂ) (k : ℝ × ℝ × ℝ) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O ∈ specialOrthogonalGroup (Fin 4) ℝ ∧
      makhlinMatrix (g • (kronFin2 A₀ A₁ * canonicalMatrix k * kronFin2 B₀ B₁)) =
        g ^ 2 • ((O.map ((↑) : ℝ → ℂ))ᵀ * (magicDiag k * magicDiag k) *
          (O.map ((↑) : ℝ → ℂ))) := by
  obtain ⟨OA, hOA, hOAm⟩ := exists_specialOrthogonal_of_specialUnitary_kron hA₀ hA₁
  obtain ⟨OB, hOB, hOBm⟩ := exists_specialOrthogonal_of_specialUnitary_kron hB₀ hB₁
  refine ⟨OB, hOB, ?_⟩
  have hUQ : star magicQ * (g • (kronFin2 A₀ A₁ * canonicalMatrix k * kronFin2 B₀ B₁)) * magicQ =
      g • (OA.map ((↑) : ℝ → ℂ) * magicDiag k * OB.map ((↑) : ℝ → ℂ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [canonicalMatrix_eq_magicQ_mul_magicDiag]
    calc
      star magicQ * (kronFin2 A₀ A₁ * (magicQ * magicDiag k * star magicQ) * kronFin2 B₀ B₁) *
          magicQ
          = (star magicQ * kronFin2 A₀ A₁ * magicQ) * magicDiag k *
              (star magicQ * kronFin2 B₀ B₁ * magicQ) := by simp only [Matrix.mul_assoc]
      _ = OA.map ((↑) : ℝ → ℂ) * magicDiag k * OB.map ((↑) : ℝ → ℂ) := by rw [hOAm, hOBm]
  rw [makhlinMatrix, hUQ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq]
  congr 1
  have hOAt : (OA.map ((↑) : ℝ → ℂ))ᵀ * OA.map ((↑) : ℝ → ℂ) = 1 := by
    have h1 := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hOA.1
    have h2 : (OAᵀ * OA).map ((↑) : ℝ → ℂ) = (1 : Matrix (Fin 4) (Fin 4) ℝ).map ((↑) : ℝ → ℂ) :=
      congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
    rw [ofReal_map_mul, ofReal_map_one] at h2
    exact h2
  have hDt : (magicDiag k)ᵀ = magicDiag k := by rw [magicDiag_eq]; exact Matrix.diagonal_transpose _
  calc
    (OA.map ((↑) : ℝ → ℂ) * magicDiag k * OB.map ((↑) : ℝ → ℂ))ᵀ *
        (OA.map ((↑) : ℝ → ℂ) * magicDiag k * OB.map ((↑) : ℝ → ℂ))
        = (OB.map ((↑) : ℝ → ℂ))ᵀ * (magicDiag k)ᵀ *
            ((OA.map ((↑) : ℝ → ℂ))ᵀ * OA.map ((↑) : ℝ → ℂ)) *
            magicDiag k * OB.map ((↑) : ℝ → ℂ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (OB.map ((↑) : ℝ → ℂ))ᵀ * (magicDiag k * magicDiag k) * OB.map ((↑) : ℝ → ℂ) := by
          rw [hDt, hOAt, mul_one]; simp only [Matrix.mul_assoc]

private lemma trace_orth_conj (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O ∈ orthogonalGroup (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    ((O.map ((↑) : ℝ → ℂ))ᵀ * A * O.map ((↑) : ℝ → ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle]
  have h1 : O.map ((↑) : ℝ → ℂ) * (O.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
    have h := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hO
    have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h
    rw [ofReal_map_mul, ofReal_map_one] at h2
    exact h2
  rw [h1, one_mul]

private lemma orth_conj_pow (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O ∈ orthogonalGroup (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
    ((O.map ((↑) : ℝ → ℂ))ᵀ * A * O.map ((↑) : ℝ → ℂ)) ^ n =
      (O.map ((↑) : ℝ → ℂ))ᵀ * A ^ n * O.map ((↑) : ℝ → ℂ) := by
  have h1 : O.map ((↑) : ℝ → ℂ) * (O.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
    have h := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hO
    have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h
    rw [ofReal_map_mul, ofReal_map_one] at h2
    exact h2
  have h2 : (O.map ((↑) : ℝ → ℂ))ᵀ * O.map ((↑) : ℝ → ℂ) = 1 := by
    have h := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO
    have h3 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h
    rw [ofReal_map_mul, ofReal_map_one] at h3
    exact h3
  induction n with
  | zero => simp [h2]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (O.map ((↑) : ℝ → ℂ))ᵀ * A ^ m * O.map ((↑) : ℝ → ℂ) *
          ((O.map ((↑) : ℝ → ℂ))ᵀ * A * O.map ((↑) : ℝ → ℂ))
          = (O.map ((↑) : ℝ → ℂ))ᵀ * A ^ m *
              (O.map ((↑) : ℝ → ℂ) * (O.map ((↑) : ℝ → ℂ))ᵀ) * A * O.map ((↑) : ℝ → ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = (O.map ((↑) : ℝ → ℂ))ᵀ * (A ^ m * A) * O.map ((↑) : ℝ → ℂ) := by
            rw [h1, mul_one]; simp only [Matrix.mul_assoc]

/-- Trace of `magicDiag k ^ 2` expressed via `cos` and `sin`. -/
theorem trace_magicDiag_sq (k : ℝ × ℝ × ℝ) :
    (magicDiag k * magicDiag k).trace =
      (4 * Real.cos (2 * k.1) * Real.cos (2 * k.2.1) * Real.cos (2 * k.2.2) : ℝ) +
        I * (4 * Real.sin (2 * k.1) * Real.sin (2 * k.2.1) * Real.sin (2 * k.2.2) : ℝ) := by
  rcases k with ⟨x, y, z⟩
  rw [magicDiag_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
  simp only [← Complex.exp_add, magicAngles_zero, magicAngles_one, magicAngles_two,
    magicAngles_three]
  have hsum (a : ℝ) : I * (a : ℂ) + I * (a : ℂ) = ((2 * a : ℝ) : ℂ) * I := by push_cast; ring
  simp only [hsum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e0 : 2 * (x - y + z) = 2 * x + (2 * z - 2 * y) := by ring
  have e1 : 2 * (x + y - z) = 2 * x - (2 * z - 2 * y) := by ring
  have e2 : 2 * (-x - y - z) = -(2 * x) - (2 * y + 2 * z) := by ring
  have e3 : 2 * (-x + y + z) = -(2 * x) + (2 * y + 2 * z) := by ring
  apply Complex.ext <;>
    simp [e0, e1, e2, e3, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

private lemma magicDiag_pow_eq (k : ℝ × ℝ × ℝ) (m : ℕ) :
    magicDiag k ^ m = magicDiag (m * k.1, m * k.2.1, m * k.2.2) := by
  induction m with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [magicDiag_eq, magicAngles_zero, magicAngles_one, magicAngles_two, magicAngles_three]
  | succ m ih =>
    rw [pow_succ, ih, magicDiag_eq, magicDiag_eq, magicDiag_eq, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← Complex.exp_add]
      congr 1
      fin_cases i <;>
        simp [magicAngles_zero, magicAngles_one, magicAngles_two, magicAngles_three] <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Exact trace invariants of `M = makhlinMatrix U` for `U` in KAK form with `(x, y, z)` and
`g ∈ {1, i}`: all three elementary symmetric invariants of `(cos 4x, cos 4y, cos 4z)` and
`sin 4x * sin 4y * sin 4z` are independent of `g`. -/
theorem trace_invariants_of_kak {U : Matrix (Fin 4) (Fin 4) ℂ}
    {A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hA₀ : A₀ ∈ specialUnitaryGroup (Fin 2) ℂ) (hA₁ : A₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hB₀ : B₀ ∈ specialUnitaryGroup (Fin 2) ℂ) (hB₁ : B₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    {g : ℂ} (hg : g = 1 ∨ g = I) {k : ℝ × ℝ × ℝ}
    (hU : U = g • (kronFin2 A₀ A₁ * canonicalMatrix k * kronFin2 B₀ B₁)) :
    let M := makhlinMatrix U
    ((M.trace ^ 2 - (M ^ 2).trace) / 4).re =
        Real.cos (4 * k.1) + Real.cos (4 * k.2.1) + Real.cos (4 * k.2.2) ∧
    ((M ^ 2).trace).re / 4 =
        Real.cos (4 * k.1) * Real.cos (4 * k.2.1) * Real.cos (4 * k.2.2) ∧
    ((((M ^ 2).trace ^ 2 - (M ^ 4).trace) / 2 + 6) / 4).re =
        Real.cos (4 * k.1) ^ 2 + Real.cos (4 * k.2.1) ^ 2 + Real.cos (4 * k.2.2) ^ 2 ∧
    (M.trace ^ 2).im / 4 =
        Real.sin (4 * k.1) * Real.sin (4 * k.2.1) * Real.sin (4 * k.2.2) := by
  obtain ⟨O, hO, hM⟩ := makhlinMatrix_kak_form hA₀ hA₁ hB₀ hB₁ g k
  rw [← hU] at hM
  have hg4 : (g ^ 2) ^ 2 = 1 := by rcases hg with rfl | rfl <;> simp
  have hg8 : (g ^ 2) ^ 4 = 1 := by
    rcases hg with rfl | rfl
    · simp
    · norm_num [pow_succ]
  have htr1 : (makhlinMatrix U).trace = g ^ 2 * (magicDiag k * magicDiag k).trace := by
    rw [hM, Matrix.trace_smul, trace_orth_conj O hO.1]; rfl
  have htr2 : ((makhlinMatrix U) ^ 2).trace = ((magicDiag k) ^ 4).trace := by
    rw [hM, smul_pow, hg4, one_smul, orth_conj_pow O hO.1, trace_orth_conj O hO.1]
    have : (magicDiag k * magicDiag k) ^ 2 = magicDiag k ^ 4 := by rw [← sq, ← pow_mul]
    rw [this]
  have htr4 : ((makhlinMatrix U) ^ 4).trace = ((magicDiag k) ^ 8).trace := by
    rw [hM, smul_pow, hg8, one_smul, orth_conj_pow O hO.1, trace_orth_conj O hO.1]
    have : (magicDiag k * magicDiag k) ^ 4 = magicDiag k ^ 8 := by rw [← sq, ← pow_mul]
    rw [this]
  have hD2 := trace_magicDiag_sq k
  have hD4 : ((magicDiag k) ^ 4).trace =
      (4 * Real.cos (4 * k.1) * Real.cos (4 * k.2.1) * Real.cos (4 * k.2.2) : ℝ) +
        I * (4 * Real.sin (4 * k.1) * Real.sin (4 * k.2.1) * Real.sin (4 * k.2.2) : ℝ) := by
    have h4 : magicDiag k ^ 4 =
        magicDiag (2 * k.1, 2 * k.2.1, 2 * k.2.2) * magicDiag (2 * k.1, 2 * k.2.1, 2 * k.2.2) := by
      rw [← sq, magicDiag_pow_eq, magicDiag_pow_eq]
      congr 1; ext <;> ring
    rw [h4, trace_magicDiag_sq]
    have h1 : 2 * (2 * k.1) = 4 * k.1 := by ring
    have h2 : 2 * (2 * k.2.1) = 4 * k.2.1 := by ring
    have h3 : 2 * (2 * k.2.2) = 4 * k.2.2 := by ring
    rw [h1, h2, h3]
  have hD8 : ((magicDiag k) ^ 8).trace =
      (4 * Real.cos (8 * k.1) * Real.cos (8 * k.2.1) * Real.cos (8 * k.2.2) : ℝ) +
        I * (4 * Real.sin (8 * k.1) * Real.sin (8 * k.2.1) * Real.sin (8 * k.2.2) : ℝ) := by
    have h8 : magicDiag k ^ 8 =
        magicDiag (4 * k.1, 4 * k.2.1, 4 * k.2.2) * magicDiag (4 * k.1, 4 * k.2.1, 4 * k.2.2) := by
      rw [← sq, magicDiag_pow_eq, magicDiag_pow_eq]
      congr 1; ext <;> ring
    rw [h8, trace_magicDiag_sq]
    have h1 : 2 * (4 * k.1) = 8 * k.1 := by ring
    have h2 : 2 * (4 * k.2.1) = 8 * k.2.1 := by ring
    have h3 : 2 * (4 * k.2.2) = 8 * k.2.2 := by ring
    rw [h1, h2, h3]
  have htr1_sq : (makhlinMatrix U).trace ^ 2 = (magicDiag k * magicDiag k).trace ^ 2 := by
    rw [htr1, mul_pow, hg4, one_mul]
  dsimp only
  rw [htr1_sq, htr2, htr4, hD2, hD4, hD8]
  rcases k with ⟨x, y, z⟩
  have c4x : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
    have : 4 * x = 2 * (2 * x) := by ring
    rw [this, Real.cos_two_mul]
  have c4y : Real.cos (4 * y) = 2 * Real.cos (2 * y) ^ 2 - 1 := by
    have : 4 * y = 2 * (2 * y) := by ring
    rw [this, Real.cos_two_mul]
  have c4z : Real.cos (4 * z) = 2 * Real.cos (2 * z) ^ 2 - 1 := by
    have : 4 * z = 2 * (2 * z) := by ring
    rw [this, Real.cos_two_mul]
  have s4x : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
    have : 4 * x = 2 * (2 * x) := by ring
    rw [this, Real.sin_two_mul]
  have s4y : Real.sin (4 * y) = 2 * Real.sin (2 * y) * Real.cos (2 * y) := by
    have : 4 * y = 2 * (2 * y) := by ring
    rw [this, Real.sin_two_mul]
  have s4z : Real.sin (4 * z) = 2 * Real.sin (2 * z) * Real.cos (2 * z) := by
    have : 4 * z = 2 * (2 * z) := by ring
    rw [this, Real.sin_two_mul]
  have c8x : Real.cos (8 * x) = 2 * Real.cos (4 * x) ^ 2 - 1 := by
    have : 8 * x = 2 * (4 * x) := by ring
    rw [this, Real.cos_two_mul]
  have c8y : Real.cos (8 * y) = 2 * Real.cos (4 * y) ^ 2 - 1 := by
    have : 8 * y = 2 * (4 * y) := by ring
    rw [this, Real.cos_two_mul]
  have c8z : Real.cos (8 * z) = 2 * Real.cos (4 * z) ^ 2 - 1 := by
    have : 8 * z = 2 * (4 * z) := by ring
    rw [this, Real.cos_two_mul]
  have sx2 : Real.sin (2 * x) ^ 2 = 1 - Real.cos (2 * x) ^ 2 := Real.sin_sq (2 * x)
  have sy2 : Real.sin (2 * y) ^ 2 = 1 - Real.cos (2 * y) ^ 2 := Real.sin_sq (2 * y)
  have sz2 : Real.sin (2 * z) ^ 2 = 1 - Real.cos (2 * z) ^ 2 := Real.sin_sq (2 * z)
  have s4x2 : Real.sin (4 * x) ^ 2 = 1 - Real.cos (4 * x) ^ 2 := Real.sin_sq (4 * x)
  have s4y2 : Real.sin (4 * y) ^ 2 = 1 - Real.cos (4 * y) ^ 2 := Real.sin_sq (4 * y)
  have s4z2 : Real.sin (4 * z) ^ 2 = 1 - Real.cos (4 * z) ^ 2 := Real.sin_sq (4 * z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sub_re, div_ofNat_re, sq, mul_re, add_re, ofReal_re, I_re, zero_mul, I_im,
      ofReal_im, one_mul, sub_zero, add_zero, add_im, mul_im, zero_add]
    rw [c4x, c4y, c4z]
    linear_combination -4 * (sx2) * Real.sin (2 * y) ^ 2 * Real.sin (2 * z) ^ 2 -
      4 * (1 - Real.cos (2 * x) ^ 2) * sy2 * Real.sin (2 * z) ^ 2 -
      4 * (1 - Real.cos (2 * x) ^ 2) * (1 - Real.cos (2 * y) ^ 2) * sz2
  · simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, one_mul, sub_zero,
      add_zero]
    ring
  · have h6re : (6 : ℂ).re = 6 := by norm_num
    simp only [add_re, div_ofNat_re, sub_re, sq, mul_re, ofReal_re, I_re, zero_mul, I_im,
      ofReal_im, one_mul, sub_zero, add_zero, add_im, mul_im, zero_add, h6re]
    rw [c8x, c8y, c8z]
    linear_combination -2 * s4x2 * Real.sin (4 * y) ^ 2 * Real.sin (4 * z) ^ 2 -
      2 * (1 - Real.cos (4 * x) ^ 2) * s4y2 * Real.sin (4 * z) ^ 2 -
      2 * (1 - Real.cos (4 * x) ^ 2) * (1 - Real.cos (4 * y) ^ 2) * s4z2
  · simp only [sq, mul_im, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
      ofReal_im, one_mul, sub_zero, add_zero, add_im, zero_add]
    rw [s4x, s4y, s4z]
    ring

/-- **KAK Uniqueness (`main.tex:260-266`)**: Two points in the Weyl chamber `W` with the same four
trace invariants are identical. -/
theorem weylChamber_eq_of_invariants {k₁ k₂ : ℝ × ℝ × ℝ}
    (hk₁ : k₁ ∈ WeylChamber) (hk₂ : k₂ ∈ WeylChamber)
    (he1 : Real.cos (4 * k₁.1) + Real.cos (4 * k₁.2.1) + Real.cos (4 * k₁.2.2) =
      Real.cos (4 * k₂.1) + Real.cos (4 * k₂.2.1) + Real.cos (4 * k₂.2.2))
    (he3 : Real.cos (4 * k₁.1) * Real.cos (4 * k₁.2.1) * Real.cos (4 * k₁.2.2) =
      Real.cos (4 * k₂.1) * Real.cos (4 * k₂.2.1) * Real.cos (4 * k₂.2.2))
    (hsq : Real.cos (4 * k₁.1) ^ 2 + Real.cos (4 * k₁.2.1) ^ 2 + Real.cos (4 * k₁.2.2) ^ 2 =
      Real.cos (4 * k₂.1) ^ 2 + Real.cos (4 * k₂.2.1) ^ 2 + Real.cos (4 * k₂.2.2) ^ 2)
    (hsin : Real.sin (4 * k₁.1) * Real.sin (4 * k₁.2.1) * Real.sin (4 * k₁.2.2) =
      Real.sin (4 * k₂.1) * Real.sin (4 * k₂.2.1) * Real.sin (4 * k₂.2.2)) :
    k₁ = k₂ := by
  rcases k₁ with ⟨x₁, y₁, z₁⟩
  rcases k₂ with ⟨x₂, y₂, z₂⟩
  rw [mem_weylChamber_iff] at hk₁ hk₂
  rcases hk₁ with ⟨hx1u, hy1x, hz1y, hbd1⟩
  rcases hk₂ with ⟨hx2u, hy2x, hz2y, hbd2⟩
  set a₁ := Real.cos (4 * x₁); set b₁ := Real.cos (4 * y₁); set c₁ := Real.cos (4 * z₁)
  set a₂ := Real.cos (4 * x₂); set b₂ := Real.cos (4 * y₂); set c₂ := Real.cos (4 * z₂)
  have he2 : a₁ * b₁ + b₁ * c₁ + c₁ * a₁ = a₂ * b₂ + b₂ * c₂ + c₂ * a₂ := by
    have h1 : (a₁ + b₁ + c₁) ^ 2 = (a₂ + b₂ + c₂) ^ 2 := by rw [he1]
    linarith [hsq]
  let P₁ : Polynomial ℝ := (Polynomial.X - Polynomial.C a₁) *
    (Polynomial.X - Polynomial.C b₁) * (Polynomial.X - Polynomial.C c₁)
  let P₂ : Polynomial ℝ := (Polynomial.X - Polynomial.C a₂) *
    (Polynomial.X - Polynomial.C b₂) * (Polynomial.X - Polynomial.C c₂)
  have hPeq : P₁ = P₂ := by
    have expand (a b c : ℝ) :
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c) =
        Polynomial.X ^ 3 - Polynomial.C (a + b + c) * Polynomial.X ^ 2 +
          Polynomial.C (a * b + b * c + c * a) * Polynomial.X -
          Polynomial.C (a * b * c) := by
      simp only [map_add, map_mul]
      ring
    dsimp only [P₁, P₂]
    rw [expand, expand, he1, he2, he3]
  have hroots : ({a₁, b₁, c₁} : Multiset ℝ) = {a₂, b₂, c₂} := by
    have h1 : P₁.roots = {a₁, b₁, c₁} := by
      dsimp only [P₁]
      rw [Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      · rfl
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a₁) (Polynomial.X_sub_C_ne_zero b₁)
      · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero a₁)
          (Polynomial.X_sub_C_ne_zero b₁)) (Polynomial.X_sub_C_ne_zero c₁)
    have h2 : P₂.roots = {a₂, b₂, c₂} := by
      dsimp only [P₂]
      rw [Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      · rfl
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a₂) (Polynomial.X_sub_C_ne_zero b₂)
      · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero a₂)
          (Polynomial.X_sub_C_ne_zero b₂)) (Polynomial.X_sub_C_ne_zero c₂)
    rw [← h1, ← h2, hPeq]
  have h0z1 : 0 ≤ |z₁| := abs_nonneg z₁
  have h0z2 : 0 ≤ |z₂| := abs_nonneg z₂
  have hc1_abs : c₁ = Real.cos (4 * |z₁|) := by
    rcases le_or_gt 0 z₁ with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, mul_neg, Real.cos_neg]
  have hc2_abs : c₂ = Real.cos (4 * |z₂|) := by
    rcases le_or_gt 0 z₂ with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, mul_neg, Real.cos_neg]
  have hab1 : a₁ ≤ b₁ := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hbc1 : b₁ ≤ c₁ := by
    rw [hc1_abs]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hab2 : a₂ ≤ b₂ := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hbc2 : b₂ ≤ c₂ := by
    rw [hc2_abs]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsorted : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    have ha_le : a₂ ≤ a₁ := by
      have hmem : a₁ ∈ ({a₂, b₂, c₂} : Multiset ℝ) := hroots ▸ by simp
      rcases (by simpa using hmem : a₁ = a₂ ∨ a₁ = b₂ ∨ a₁ = c₂) with h | h | h <;> linarith
    have ha_ge : a₁ ≤ a₂ := by
      have hmem : a₂ ∈ ({a₁, b₁, c₁} : Multiset ℝ) := hroots.symm ▸ by simp
      rcases (by simpa using hmem : a₂ = a₁ ∨ a₂ = b₁ ∨ a₂ = c₁) with h | h | h <;> linarith
    have ha_eq : a₁ = a₂ := le_antisymm ha_ge ha_le
    have hroots2 : ({b₁, c₁} : Multiset ℝ) = {b₂, c₂} := by
      have hcons : a₁ ::ₘ ({b₁, c₁} : Multiset ℝ) = a₁ ::ₘ ({b₂, c₂} : Multiset ℝ) := by
        simpa [ha_eq] using hroots
      exact Multiset.cons_inj_right a₁ |>.mp hcons
    have hb_le : b₂ ≤ b₁ := by
      have hmem : b₁ ∈ ({b₂, c₂} : Multiset ℝ) := hroots2 ▸ by simp
      rcases (by simpa using hmem : b₁ = b₂ ∨ b₁ = c₂) with h | h <;> linarith
    have hb_ge : b₁ ≤ b₂ := by
      have hmem : b₂ ∈ ({b₁, c₁} : Multiset ℝ) := hroots2.symm ▸ by simp
      rcases (by simpa using hmem : b₂ = b₁ ∨ b₂ = c₁) with h | h <;> linarith
    have hb_eq : b₁ = b₂ := le_antisymm hb_ge hb_le
    have hroots3 : ({c₁} : Multiset ℝ) = {c₂} := by
      have hcons : b₁ ::ₘ ({c₁} : Multiset ℝ) = b₁ ::ₘ ({c₂} : Multiset ℝ) := by
        simpa [hb_eq] using hroots2
      exact Multiset.cons_inj_right b₁ |>.mp hcons
    exact ⟨ha_eq, hb_eq, Multiset.singleton_inj.mp hroots3⟩
  rcases hsorted with ⟨ha_eq, hb_eq, hc_eq⟩
  have hx_eq : x₁ = x₂ := by
    have h4 := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ha_eq
    linarith
  have hy_eq : y₁ = y₂ := by
    have h4 := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hb_eq
    linarith
  have habsz_eq : |z₁| = |z₂| := by
    rw [hc1_abs, hc2_abs] at hc_eq
    have h4 := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hc_eq
    linarith
  have hz_eq : z₁ = z₂ := by
    by_cases hz0 : z₁ = 0
    · subst hz0; exact (abs_eq_zero.mp (by simpa using habsz_eq.symm)).symm
    · by_cases hxpi : x₁ = Real.pi / 4
      · have h1 := hbd1 hxpi
        have h2 := hbd2 (hx_eq ▸ hxpi)
        rw [abs_of_nonneg h1, abs_of_nonneg h2] at habsz_eq
        exact habsz_eq
      · have hxlt : x₁ < Real.pi / 4 := lt_of_le_of_ne hx1u hxpi
        have hzpos : 0 < |z₁| := abs_pos.mpr hz0
        have hsinx : 0 < Real.sin (4 * x₁) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hsiny : 0 < Real.sin (4 * y₁) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [← hx_eq, ← hy_eq] at hsin
        have hsinz : Real.sin (4 * z₁) = Real.sin (4 * z₂) := by
          have hmul : Real.sin (4 * x₁) * Real.sin (4 * y₁) ≠ 0 :=
            mul_ne_zero hsinx.ne' hsiny.ne'
          exact mul_left_cancel₀ hmul (by linarith)
        rcases abs_eq_abs.mp habsz_eq with h | h
        · exact h
        · rw [h, mul_neg, Real.sin_neg] at hsinz
          have hsz0 : Real.sin (4 * z₂) = 0 := by linarith
          have h4z : 0 < 4 * |z₂| ∧ 4 * |z₂| < Real.pi := ⟨by linarith, by linarith⟩
          have hsin_abs : Real.sin (4 * |z₂|) = 0 := by
            rcases le_or_gt 0 z₂ with h2 | h2
            · rwa [abs_of_nonneg h2]
            · rw [abs_of_neg h2, mul_neg, Real.sin_neg, hsz0, neg_zero]
          exact absurd hsin_abs (Real.sin_pos_of_pos_of_lt_pi h4z.1 h4z.2).ne'
  exact Prod.ext hx_eq (Prod.ext hy_eq hz_eq)

/-! ### Existence of KAK decomposition (`main.tex:260-266`) -/

/-- **KAK Decomposition Existence (`main.tex:260-266`)**: Every `U ∈ SU(4)` admits `k ∈ W`,
`A₀, A₁, B₀, B₁ ∈ SU(2)`, and `g ∈ {1, i}` with
`U = g • (A₀ ⊗ A₁) · canonicalMatrix k · (B₀ ⊗ B₁)`. -/
theorem kak_decomposition_exists {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 4) ℂ) :
    ∃ k ∈ WeylChamber, ∃ A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ,
      A₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ A₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      B₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ B₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      ∃ g : ℂ, (g = 1 ∨ g = I) ∧
        U = g • (kronFin2 A₀ A₁ * canonicalMatrix k * kronFin2 B₀ B₁) := by
  let UQ : Matrix (Fin 4) (Fin 4) ℂ := star magicQ * U * magicQ
  have hUQ_u : UQ ∈ unitaryGroup (Fin 4) ℂ :=
    mul_mem (mul_mem (Unitary.star_mem magicQ_mem_unitaryGroup)
      (specialUnitaryGroup_le_unitaryGroup hU)) magicQ_mem_unitaryGroup
  have hUQ_det : UQ.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, (mem_specialUnitaryGroup_iff.mp hU).2, mul_one,
      mul_comm, ← Matrix.det_mul, magicQ_mul_star_magicQ, Matrix.det_one]
  let M : Matrix (Fin 4) (Fin 4) ℂ := UQᵀ * UQ
  have hM_u : M ∈ unitaryGroup (Fin 4) ℂ :=
    mul_mem (Matrix.transpose_mem_unitaryGroup_iff.mpr hUQ_u) hUQ_u
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨QR, d, hQR_orth, hd_u, hM_diag⟩ := hM_symm.exists_realOrthogonal_diagonal hM_u
  have hQR_det : QR.det = 1 ∨ QR.det = -1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hQR_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact sq_eq_one_iff.mp (by simpa [sq] using h)
  let flip0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => if i = 0 then -1 else 1
  have hflip0_orth : flip0 ∈ orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [flip0, Matrix.mul_apply, Fin.sum_univ_four]
  have hflip0_det : flip0.det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp
  let O₂ : Matrix (Fin 4) (Fin 4) ℝ := if QR.det = 1 then QR else QR * flip0
  have hO₂_so : O₂ ∈ specialOrthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    dsimp only [O₂]
    split_ifs with h1
    · exact ⟨hQR_orth, h1⟩
    · refine ⟨mul_mem hQR_orth hflip0_orth, ?_⟩
      rw [Matrix.det_mul, hflip0_det]
      rcases hQR_det with h | hm1
      · exact absurd h h1
      · rw [hm1]; ring
  have hM_diag₂ : M = O₂.map ((↑) : ℝ → ℂ) * Matrix.diagonal d * (O₂.map ((↑) : ℝ → ℂ))ᵀ := by
    dsimp only [O₂]
    split_ifs with h1
    · exact hM_diag
    · rw [ofReal_map_mul, Matrix.transpose_mul, hM_diag]
      have hfc : flip0.map ((↑) : ℝ → ℂ) * Matrix.diagonal d * (flip0.map ((↑) : ℝ → ℂ))ᵀ =
          Matrix.diagonal d := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [flip0, Matrix.mul_apply, Fin.sum_univ_four]
      calc
        QR.map ((↑) : ℝ → ℂ) * Matrix.diagonal d * (QR.map ((↑) : ℝ → ℂ))ᵀ
            = QR.map ((↑) : ℝ → ℂ) *
                (flip0.map ((↑) : ℝ → ℂ) * Matrix.diagonal d * (flip0.map ((↑) : ℝ → ℂ))ᵀ) *
                (QR.map ((↑) : ℝ → ℂ))ᵀ := by rw [hfc]
        _ = QR.map ((↑) : ℝ → ℂ) * flip0.map ((↑) : ℝ → ℂ) * Matrix.diagonal d *
              ((flip0.map ((↑) : ℝ → ℂ))ᵀ * (QR.map ((↑) : ℝ → ℂ))ᵀ) := by
            simp only [Matrix.mul_assoc]
  have hα : ∀ i : Fin 4, ∃ α : ℝ, Complex.exp (I * (α : ℂ)) ^ 2 = d i := fun i => by
    have hnorm : ‖d i‖ = 1 := by
      have hu := hd_u i
      rw [Unitary.mem_iff, Complex.star_def, Complex.mul_conj] at hu
      have hnsq : Complex.normSq (d i) = 1 := by exact_mod_cast hu.2
      rw [Complex.norm_def, hnsq, Real.sqrt_one]
    refine ⟨Complex.arg (d i) / 2, ?_⟩
    rw [sq, ← Complex.exp_add]
    have harg : I * ((Complex.arg (d i) / 2 : ℝ) : ℂ) +
        I * ((Complex.arg (d i) / 2 : ℝ) : ℂ) = (Complex.arg (d i) : ℂ) * I := by
      push_cast; ring
    rw [harg]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (d i)
  choose α hα using hα
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => Complex.exp (I * (α i : ℂ))
  have hD_u : D ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_four, exp_I_mul_conj_k]
  have hD_sq : D * D = Matrix.diagonal d := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simpa [sq] using hα i
    · simp [Matrix.diagonal_apply_ne _ hij]
  let O₂C : Matrix (Fin 4) (Fin 4) ℂ := O₂.map ((↑) : ℝ → ℂ)
  have hO₂C_t_mul : O₂Cᵀ * O₂C = 1 := by
    have h := congrArg (Matrix.map · ((↑) : ℝ → ℂ))
      ((mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO₂_so.1)
    rw [ofReal_map_mul, ofReal_map_one] at h
    exact h
  have hO₂C_mul_t : O₂C * O₂Cᵀ = 1 := by
    have h := congrArg (Matrix.map · ((↑) : ℝ → ℂ))
      ((mem_orthogonalGroup_iff (Fin 4) ℝ).mp hO₂_so.1)
    rw [ofReal_map_mul, ofReal_map_one] at h
    exact h
  have hO₂C_u : O₂C ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff]
    have hst : star O₂C = O₂Cᵀ := by
      ext i j; simp [O₂C, star_apply]
    rw [hst, hO₂C_mul_t]
  let O₁C : Matrix (Fin 4) (Fin 4) ℂ := UQ * O₂C * star D
  have hO₁C_u : O₁C ∈ unitaryGroup (Fin 4) ℂ :=
    mul_mem (mul_mem hUQ_u hO₂C_u) (Unitary.star_mem hD_u)
  have hO₁C_t_mul : O₁Cᵀ * O₁C = 1 := by
    have hDt : (star D)ᵀ = star D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, star_apply]
      · simp [D, star_apply, hij, Ne.symm hij]
    have hDstar_D : star D * D = 1 := mem_unitaryGroup_iff'.mp hD_u
    have hD_Dstar : D * star D = 1 := mem_unitaryGroup_iff.mp hD_u
    calc
      O₁Cᵀ * O₁C = (star D)ᵀ * O₂Cᵀ * (UQᵀ * UQ) * O₂C * star D := by
        simp only [O₁C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = star D * O₂Cᵀ * (O₂C * (D * D) * O₂Cᵀ) * O₂C * star D := by
        rw [hDt, show UQᵀ * UQ = M from rfl, hM_diag₂, ← hD_sq]
      _ = star D * (O₂Cᵀ * O₂C) * D * D * (O₂Cᵀ * O₂C) * star D := by
        simp only [Matrix.mul_assoc]
      _ = (star D * D) * (D * star D) := by
        rw [hO₂C_t_mul, mul_one, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDstar_D, hD_Dstar, mul_one]
  have hO₁C_real : O₁C = (O₁C.map Complex.re).map ((↑) : ℝ → ℂ) := by
    have hconj : O₁C.map (starRingEnd ℂ) = O₁C := by
      have hst : O₁Cᵀ * O₁C = 1 := hO₁C_t_mul
      have hu2 : O₁C * star O₁C = 1 := mem_unitaryGroup_iff.mp hO₁C_u
      have heq : star O₁C = O₁Cᵀ := by
        calc
          star O₁C = 1 * star O₁C := (one_mul _).symm
          _ = (O₁Cᵀ * O₁C) * star O₁C := by rw [hst]
          _ = O₁Cᵀ * (O₁C * star O₁C) := Matrix.mul_assoc _ _ _
          _ = O₁Cᵀ := by rw [hu2, mul_one]
      ext i j
      have hij := congrFun (congrFun heq j) i
      simpa [star_apply] using hij
    ext i j
    have hij := congrFun (congrFun hconj i) j
    have him : (O₁C i j).im = 0 := by
      have := congrArg Complex.im hij
      simp only [Matrix.map_apply, Complex.conj_im] at this
      linarith
    exact Complex.ext (by simp) (by simp [him])
  let O₁raw : Matrix (Fin 4) (Fin 4) ℝ := O₁C.map Complex.re
  have hO₁raw_orth : O₁raw ∈ orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have hij := congrFun (congrFun hO₁C_t_mul i) j
    have hmap : (O₁rawᵀ * O₁raw).map ((↑) : ℝ → ℂ) = O₁Cᵀ * O₁C := by
      rw [ofReal_map_mul]
      have hr : O₁raw.map ((↑) : ℝ → ℂ) = O₁C := hO₁C_real.symm
      rw [show O₁rawᵀ.map ((↑) : ℝ → ℂ) = (O₁raw.map ((↑) : ℝ → ℂ))ᵀ from rfl, hr]
    have h2 : ((O₁rawᵀ * O₁raw).map ((↑) : ℝ → ℂ)) i j =
        ((1 : Matrix (Fin 4) (Fin 4) ℝ).map ((↑) : ℝ → ℂ)) i j := by
      rw [hmap, ofReal_map_one, hij]
    exact Complex.ofReal_injective h2
  have hO₁raw_det : O₁raw.det = 1 ∨ O₁raw.det = -1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO₁raw_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact sq_eq_one_iff.mp (by simpa [sq] using h)
  let O₁ : Matrix (Fin 4) (Fin 4) ℝ := if O₁raw.det = 1 then O₁raw else O₁raw * flip0
  let β : Fin 4 → ℝ := fun i =>
    if O₁raw.det = 1 then α i else if i = 0 then α 0 + Real.pi else α i
  let D' : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => Complex.exp (I * (β i : ℂ))
  have hO₁_so : O₁ ∈ specialOrthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    dsimp only [O₁]
    split_ifs with h1
    · exact ⟨hO₁raw_orth, h1⟩
    · refine ⟨mul_mem hO₁raw_orth hflip0_orth, ?_⟩
      rw [Matrix.det_mul, hflip0_det]
      rcases hO₁raw_det with h | hm1
      · exact absurd h h1
      · rw [hm1]; ring
  have hUQ_fact : UQ = O₁.map ((↑) : ℝ → ℂ) * D' * O₂Cᵀ := by
    have h0 : UQ = O₁raw.map ((↑) : ℝ → ℂ) * D * O₂Cᵀ := by
      rw [← hO₁C_real]
      dsimp only [O₁C]
      have hds : star D * D = 1 := mem_unitaryGroup_iff'.mp hD_u
      calc
        UQ = UQ * (O₂C * O₂Cᵀ) := by rw [hO₂C_mul_t, mul_one]
        _ = UQ * O₂C * (star D * D) * O₂Cᵀ := by rw [hds, mul_one]; simp only [Matrix.mul_assoc]
        _ = UQ * O₂C * star D * D * O₂Cᵀ := by simp only [Matrix.mul_assoc]
    rw [h0]
    dsimp only [O₁, D', β]
    split_ifs with h1
    · rfl
    · rw [ofReal_map_mul]
      have hFD : flip0.map ((↑) : ℝ → ℂ) *
          Matrix.diagonal
            (fun i => Complex.exp (I * (↑(if i = 0 then α 0 + Real.pi else α i) : ℂ))) = D := by
        have hpi : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
          rw [mul_comm, Complex.exp_pi_mul_I]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [flip0, D, Matrix.mul_apply, Fin.sum_univ_four, Complex.exp_add, mul_add, hpi]
      rw [Matrix.mul_assoc (O₁raw.map ((↑) : ℝ → ℂ)) (flip0.map ((↑) : ℝ → ℂ)), hFD]
  have hD'_det : D'.det = 1 := by
    have hdet := congrArg Matrix.det hUQ_fact
    rw [hUQ_det, Matrix.det_mul, Matrix.det_mul] at hdet
    have hO1d : (O₁.map ((↑) : ℝ → ℂ)).det = 1 := by
      have h1 : (O₁.map ((↑) : ℝ → ℂ)).det = (O₁.det : ℂ) := by
        simpa using (RingHom.map_det (algebraMap ℝ ℂ) O₁).symm
      rw [h1, (Matrix.mem_specialOrthogonalGroup_iff.mp hO₁_so).2, Complex.ofReal_one]
    have hO2d : O₂Cᵀ.det = 1 := by
      have h2 : (O₂.map ((↑) : ℝ → ℂ)).det = (O₂.det : ℂ) := by
        simpa using (RingHom.map_det (algebraMap ℝ ℂ) O₂).symm
      rw [Matrix.det_transpose, show O₂C = O₂.map ((↑) : ℝ → ℂ) from rfl, h2,
        (Matrix.mem_specialOrthogonalGroup_iff.mp hO₂_so).2, Complex.ofReal_one]
    rw [hO1d, hO2d, one_mul, mul_one] at hdet
    exact hdet.symm
  have hsum_β : ∃ m : ℤ, β 0 + β 1 + β 2 + β 3 = m * (2 * Real.pi) := by
    have hexp1 : Complex.exp (((β 0 + β 1 + β 2 + β 3 : ℝ) : ℂ) * I) = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_four, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add] at hD'_det
      convert hD'_det using 2
      push_cast; ring
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨m, ?_⟩
    have hm' : ((β 0 + β 1 + β 2 + β 3 : ℝ) : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      convert hm using 1
      push_cast; ring
    exact Complex.ofReal_injective hm'
  obtain ⟨m, hm⟩ := hsum_β
  let β' : Fin 4 → ℝ := fun i => β i - m * (Real.pi / 2)
  have hsum_β' : β' 0 + β' 1 + β' 2 + β' 3 = 0 := by
    dsimp only [β']; linarith
  let k0 : ℝ × ℝ × ℝ := ((β' 0 + β' 1) / 2, (β' 1 + β' 3) / 2, (β' 0 + β' 3) / 2)
  have hD'_eq : D' = (I ^ m) • magicDiag k0 := by
    have hIm : Complex.exp (I * ((m * (Real.pi / 2) : ℝ) : ℂ)) = I ^ m := by
      have h1 : I * ((m * (Real.pi / 2) : ℝ) : ℂ) = (m : ℂ) * (I * (Real.pi / 2 : ℂ)) := by
        push_cast; ring
      rw [h1, Complex.exp_int_mul, mul_comm I, Complex.exp_pi_div_two_mul_I]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D', magicDiag_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, ← hIm,
        ← Complex.exp_add]
      congr 1
      have hma : magicAngles k0 i = β' i := by
        fin_cases i <;>
          simp [magicAngles_zero, magicAngles_one, magicAngles_two, magicAngles_three, k0] <;>
          linarith
      rw [hma]
      dsimp only [β']
      push_cast; ring
    · simp [D', magicDiag_eq, Matrix.diagonal_apply_ne _ hij]
  obtain ⟨k, hkW, hweyl⟩ := exists_weylChamber_weylEquiv k0
  obtain ⟨C₀, C₁, D₀, D₁, hC₀, hC₁, hD₀, hD₁, g₁, hg₁, hk0_eq⟩ :=
    su2_locallyEquiv_of_weylEquiv ((weylEquiv_iff _ _).mpr
      (Relation.EqvGen.symm _ _ ((weylEquiv_iff _ _).mp hweyl)))
  obtain ⟨A₀, A₁, hA₀, hA₁, hO₁_eq⟩ := exists_specialUnitary_kron_of_specialOrthogonal hO₁_so
  have hO₂t_so : O₂ᵀ ∈ specialOrthogonalGroup (Fin 4) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · rw [mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO₂_so.1
    · rw [Matrix.det_transpose]
      exact (Matrix.mem_specialOrthogonalGroup_iff.mp hO₂_so).2
  obtain ⟨B₀, B₁, hB₀, hB₁, hO₂_eq⟩ := exists_specialUnitary_kron_of_specialOrthogonal hO₂t_so
  have hU_raw : U = (I ^ m * g₁) •
      (kronFin2 (A₀ * C₀) (A₁ * C₁) * canonicalMatrix k * kronFin2 (D₀ * B₀) (D₁ * B₁)) := by
    have hU_from_UQ : U = magicQ * UQ * star magicQ := by
      calc
        U = (magicQ * star magicQ) * U * (magicQ * star magicQ) := by
          rw [magicQ_mul_star_magicQ, one_mul, mul_one]
        _ = magicQ * UQ * star magicQ := by simp only [UQ, Matrix.mul_assoc]
    have hA_eq : magicQ * O₁.map ((↑) : ℝ → ℂ) * star magicQ = kronFin2 A₀ A₁ := by
      rw [← hO₁_eq]
      calc
        magicQ * (star magicQ * kronFin2 A₀ A₁ * magicQ) * star magicQ
            = (magicQ * star magicQ) * kronFin2 A₀ A₁ * (magicQ * star magicQ) := by
              simp only [Matrix.mul_assoc]
        _ = kronFin2 A₀ A₁ := by rw [magicQ_mul_star_magicQ, one_mul, mul_one]
    have hB_eq : magicQ * O₂Cᵀ * star magicQ = kronFin2 B₀ B₁ := by
      have htr : O₂Cᵀ = O₂ᵀ.map ((↑) : ℝ → ℂ) := rfl
      rw [htr, ← hO₂_eq]
      calc
        magicQ * (star magicQ * kronFin2 B₀ B₁ * magicQ) * star magicQ
            = (magicQ * star magicQ) * kronFin2 B₀ B₁ * (magicQ * star magicQ) := by
              simp only [Matrix.mul_assoc]
        _ = kronFin2 B₀ B₁ := by rw [magicQ_mul_star_magicQ, one_mul, mul_one]
    have h1 : U = (I ^ m) • (kronFin2 A₀ A₁ * canonicalMatrix k0 * kronFin2 B₀ B₁) := by
      rw [hU_from_UQ, hUQ_fact, hD'_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      congr 1
      rw [← hA_eq, ← hB_eq, canonicalMatrix_eq_magicQ_mul_magicDiag]
      calc
        magicQ * (O₁.map ((↑) : ℝ → ℂ) * magicDiag k0 * O₂Cᵀ) * star magicQ
            = magicQ * O₁.map ((↑) : ℝ → ℂ) * (star magicQ * magicQ) * magicDiag k0 *
                (star magicQ * magicQ) * O₂Cᵀ * star magicQ := by
              rw [star_magicQ_mul_magicQ]; simp only [mul_one, Matrix.mul_assoc]
        _ = magicQ * O₁.map ((↑) : ℝ → ℂ) * star magicQ *
              (magicQ * magicDiag k0 * star magicQ) *
              (magicQ * O₂Cᵀ * star magicQ) := by
              simp only [Matrix.mul_assoc]
    rw [h1, hk0_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← kronFin2_mul, ← kronFin2_mul]
    simp only [Matrix.mul_assoc]
  have hIm_cases : I ^ m = 1 ∨ I ^ m = I ∨ I ^ m = -1 ∨ I ^ m = -I := by
    have h4 : (I : ℂ) ^ (4 : ℤ) = 1 := by norm_num
    have hmod : I ^ m = I ^ (m % 4) := by
      have hdiv : m = 4 * (m / 4) + m % 4 := by omega
      conv_lhs =>
        rw [hdiv, zpow_add₀ Complex.I_ne_zero, _root_.zpow_mul, h4, _root_.one_zpow, one_mul]
    rw [hmod]
    have h0 : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
    have hlt : m % 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
    interval_cases (m % 4) <;> simp
  have hnegAC : (-(A₀ * C₀)) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    have h := mul_mem hA₀ hC₀
    rw [mem_specialUnitaryGroup_iff] at h ⊢
    refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · rw [star_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact mem_unitaryGroup_iff.mp h.1
    · rw [Matrix.det_neg, Fintype.card_fin]; simp [h.2]
  have hnegK : kronFin2 (-(A₀ * C₀)) (A₁ * C₁) = -(kronFin2 (A₀ * C₀) (A₁ * C₁)) := by
    ext i j; simp [kronFin2_apply]
  have hprod_cases : I ^ m * g₁ = 1 ∨ I ^ m * g₁ = I ∨ I ^ m * g₁ = -1 ∨ I ^ m * g₁ = -I := by
    rcases hIm_cases with h | h | h | h <;> rcases hg₁ with rfl | rfl <;> simp [h]
  rcases hprod_cases with hp | hp | hp | hp
  · exact ⟨k, hkW, A₀ * C₀, A₁ * C₁, D₀ * B₀, D₁ * B₁, mul_mem hA₀ hC₀, mul_mem hA₁ hC₁,
      mul_mem hD₀ hB₀, mul_mem hD₁ hB₁, 1, Or.inl rfl, by rwa [hp] at hU_raw⟩
  · exact ⟨k, hkW, A₀ * C₀, A₁ * C₁, D₀ * B₀, D₁ * B₁, mul_mem hA₀ hC₀, mul_mem hA₁ hC₁,
      mul_mem hD₀ hB₀, mul_mem hD₁ hB₁, I, Or.inr rfl, by rwa [hp] at hU_raw⟩
  · refine ⟨k, hkW, -(A₀ * C₀), A₁ * C₁, D₀ * B₀, D₁ * B₁, hnegAC, mul_mem hA₁ hC₁,
      mul_mem hD₀ hB₀, mul_mem hD₁ hB₁, 1, Or.inl rfl, ?_⟩
    rw [hU_raw, hp, hnegK, Matrix.neg_mul, Matrix.neg_mul, one_smul, neg_one_smul]
  · refine ⟨k, hkW, -(A₀ * C₀), A₁ * C₁, D₀ * B₀, D₁ * B₁, hnegAC, mul_mem hA₁ hC₁,
      mul_mem hD₀ hB₀, mul_mem hD₁ hB₁, I, Or.inr rfl, ?_⟩
    rw [hU_raw, hp, hnegK, Matrix.neg_mul, Matrix.neg_mul, smul_neg, neg_smul]

/-- **KAK decomposition (`main.tex:260-266`)**: For every `U ∈ SU(4)`, there exists a **unique**
interaction vector `k ∈ W` such that `U = g • (A₀ ⊗ A₁) exp(i k · σ) (B₀ ⊗ B₁)` for some
`A₀, A₁, B₀, B₁ ∈ SU(2)` and `g ∈ {1, i}`. -/
theorem kak_decomposition {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 4) ℂ) :
    ∃! k : ℝ × ℝ × ℝ, k ∈ WeylChamber ∧
      ∃ A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ,
        A₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ A₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
        B₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ B₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
        ∃ g : ℂ, (g = 1 ∨ g = I) ∧
          U = g • (kronFin2 A₀ A₁ * canonicalMatrix k * kronFin2 B₀ B₁) := by
  obtain ⟨k, hkW, A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g, hg, hUeq⟩ :=
    kak_decomposition_exists hU
  refine ⟨k, ⟨hkW, A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g, hg, hUeq⟩, ?_⟩
  rintro k' ⟨hk'W, C₀, C₁, D₀, D₁, hC₀, hC₁, hD₀, hD₁, g', hg', hUeq'⟩
  have inv1 := trace_invariants_of_kak hA₀ hA₁ hB₀ hB₁ hg hUeq
  have inv2 := trace_invariants_of_kak hC₀ hC₁ hD₀ hD₁ hg' hUeq'
  exact weylChamber_eq_of_invariants hk'W hkW
    (inv2.1.symm.trans inv1.1) (inv2.2.1.symm.trans inv1.2.1)
    (inv2.2.2.1.symm.trans inv1.2.2.1) (inv2.2.2.2.symm.trans inv1.2.2.2)

/-! ### Interaction coefficients `k(U)` on `U(4)` / `Gate 2` and Local Equivalence -/

/-- Every `U ∈ U(4)` can be rescaled by a unit complex phase `exp(i φ)` to lie in `SU(4)`. -/
theorem exists_phase_mul_mem_specialUnitaryGroup {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U ∈ unitaryGroup (Fin 4) ℂ) :
    ∃ φ : ℝ, Complex.exp (I * (φ : ℂ)) • U ∈ specialUnitaryGroup (Fin 4) ℂ := by
  have hdet_norm : ‖U.det‖ = 1 := by
    have h := congrArg Matrix.det (mem_unitaryGroup_iff.mp hU)
    rw [Matrix.det_mul, Matrix.det_one] at h
    have hst : (star U).det = star U.det := by
      rw [star_eq_conjTranspose, Matrix.det_conjTranspose]
    rw [hst, Complex.star_def, Complex.mul_conj] at h
    have hnsq : Complex.normSq U.det = 1 := by exact_mod_cast h
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  refine ⟨-(Complex.arg U.det / 4), ?_⟩
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mem_unitaryGroup_iff.mp hU, Complex.star_def, exp_I_mul_conj_k, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
    have h4 : (4 : ℕ) * (I * ((-(Complex.arg U.det / 4) : ℝ) : ℂ)) =
        -((Complex.arg U.det : ℂ) * I) := by push_cast; ring
    rw [h4, Complex.exp_neg]
    have harg := Complex.norm_mul_exp_arg_mul_I U.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at harg
    conv_lhs => rhs; rw [← harg]
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

/-- Every 2-qubit gate `U : Gate 2` is locally equivalent to `canonicalGate k` for a **unique**
`k ∈ W`. -/
theorem existsUnique_weylChamber_locallyEquiv (U : Gate 2) :
    ∃! k : ℝ × ℝ × ℝ, k ∈ WeylChamber ∧ LocallyEquiv U (canonicalGate k) := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := gate2EquivUnitaryFin4 U
  obtain ⟨φ, hφ⟩ := exists_phase_mul_mem_specialUnitaryGroup (gate2EquivUnitaryFin4 U).2
  obtain ⟨k, ⟨hkW, A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g, hg, heq⟩, _⟩ :=
    kak_decomposition hφ
  have hloc : LocallyEquiv U (canonicalGate k) := by
    rw [locallyEquiv_iff]
    let c : ℂ := Complex.exp (I * ((-φ : ℝ) : ℂ)) * g
    have hcA₀ : c • A₀ ∈ unitaryGroup (Fin 2) ℂ := by
      have hc : c * star c = 1 := by
        dsimp only [c]
        rcases hg with rfl | rfl
        · simpa [Complex.star_def] using exp_I_mul_conj_k (-φ)
        · have h1 := exp_I_mul_conj_k (-φ)
          simp only [star_mul', Complex.star_def, Complex.conj_I]
          calc
            Complex.exp (I * ((-φ : ℝ) : ℂ)) * I *
                ((starRingEnd ℂ) (Complex.exp (I * ((-φ : ℝ) : ℂ))) * -I)
                = (Complex.exp (I * ((-φ : ℝ) : ℂ)) *
                    (starRingEnd ℂ) (Complex.exp (I * ((-φ : ℝ) : ℂ)))) * (-(I * I)) := by ring
            _ = 1 := by rw [h1, Complex.I_mul_I]; ring
      rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hc, one_smul, mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hA₀)]
    refine ⟨gate1OfFin2 (c • A₀) hcA₀, gate1OfFin2 A₁ (specialUnitaryGroup_le_unitaryGroup hA₁),
      gate1OfFin2 B₀ (specialUnitaryGroup_le_unitaryGroup hB₀),
      gate1OfFin2 B₁ (specialUnitaryGroup_le_unitaryGroup hB₁), ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_canonicalGate]
    simp only [gate1EquivUnitaryFin2_gate1OfFin2]
    have hsm : kronFin2 (c • A₀) A₁ = c • kronFin2 A₀ A₁ := by
      ext i j; simp [kronFin2_apply, mul_assoc]
    rw [hsm, Matrix.smul_mul, Matrix.smul_mul]
    have hM_eq : M = Complex.exp (I * ((-φ : ℝ) : ℂ)) • (Complex.exp (I * (φ : ℂ)) • M) := by
      rw [smul_smul, ← Complex.exp_add]
      have h0 : I * ((-φ : ℝ) : ℂ) + I * (φ : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]
    change M = _
    rw [hM_eq, heq, smul_smul]
  refine ⟨k, ⟨hkW, hloc⟩, ?_⟩
  rintro k' ⟨hk'W, hloc'⟩
  have hkk : LocallyEquiv (canonicalGate k') (canonicalGate k) :=
    locallyEquiv_trans (locallyEquiv_symm hloc') hloc
  rw [locallyEquiv_iff] at hkk
  rcases hkk with ⟨P₀, P₁, Q₀, Q₁, hPQ⟩
  have hM' : canonicalMatrix k' =
      kronFin2 (gate1EquivUnitaryFin2 P₀ : Matrix (Fin 2) (Fin 2) ℂ)
        (gate1EquivUnitaryFin2 P₁ : Matrix (Fin 2) (Fin 2) ℂ) *
      canonicalMatrix k *
      kronFin2 (gate1EquivUnitaryFin2 Q₀ : Matrix (Fin 2) (Fin 2) ℂ)
        (gate1EquivUnitaryFin2 Q₁ : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := congrArg (fun X => (gate2EquivUnitaryFin4 X : Matrix (Fin 4) (Fin 4) ℂ)) hPQ
    simpa [map_mul, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_canonicalGate] using h
  have factor_u2 (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X ∈ unitaryGroup (Fin 2) ℂ) :
      ∃ (θ : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ),
        Y ∈ specialUnitaryGroup (Fin 2) ℂ ∧ X = Complex.exp (I * (θ : ℂ)) • Y := by
    have hdn : ‖X.det‖ = 1 := by
      have h := congrArg Matrix.det (mem_unitaryGroup_iff.mp hX)
      rw [Matrix.det_mul, Matrix.det_one] at h
      have hst : (star X).det = star X.det := by
        rw [star_eq_conjTranspose, Matrix.det_conjTranspose]
      rw [hst, Complex.star_def, Complex.mul_conj] at h
      have hnsq : Complex.normSq X.det = 1 := by exact_mod_cast h
      rw [Complex.norm_def, hnsq, Real.sqrt_one]
    let θ : ℝ := Complex.arg X.det / 2
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (I * ((-θ : ℝ) : ℂ)) • X
    refine ⟨θ, Y, ?_, ?_⟩
    · rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mem_unitaryGroup_iff.mp hX, Complex.star_def, exp_I_mul_conj_k, one_smul]
      · rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
        have h2 : (2 : ℕ) * (I * ((-θ : ℝ) : ℂ)) = -((Complex.arg X.det : ℂ) * I) := by
          dsimp only [θ]; push_cast; ring
        rw [h2, Complex.exp_neg]
        have harg := Complex.norm_mul_exp_arg_mul_I X.det
        rw [hdn, Complex.ofReal_one, one_mul] at harg
        conv_lhs => rhs; rw [← harg]
        exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
    · dsimp only [Y]
      rw [smul_smul, ← Complex.exp_add]
      have h0 : I * (θ : ℂ) + I * ((-θ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]
  obtain ⟨θ₁, S₀, hS₀, hP₀⟩ := factor_u2 _ (gate1EquivUnitaryFin2 P₀).2
  obtain ⟨θ₂, S₁, hS₁, hP₁⟩ := factor_u2 _ (gate1EquivUnitaryFin2 P₁).2
  obtain ⟨θ₃, T₀, hT₀, hQ₀⟩ := factor_u2 _ (gate1EquivUnitaryFin2 Q₀).2
  obtain ⟨θ₄, T₁, hT₁, hQ₁⟩ := factor_u2 _ (gate1EquivUnitaryFin2 Q₁).2
  let c : ℂ := Complex.exp (I * ((θ₁ + θ₂ + θ₃ + θ₄ : ℝ) : ℂ))
  have hM'' : canonicalMatrix k' = c • (kronFin2 S₀ S₁ * canonicalMatrix k * kronFin2 T₀ T₁) := by
    rw [hM', hP₀, hP₁, hQ₀, hQ₁]
    have hsm (a b : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
        kronFin2 (a • X) (b • Y) = (a * b) • kronFin2 X Y := by
      ext i j; simp [kronFin2_apply]; ring
    rw [hsm, hsm, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    dsimp only [c]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hc4 : c ^ 4 = 1 := by
    have hd := congrArg Matrix.det hM''
    rw [canonicalMatrix_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      canonicalMatrix_det, det_kronFin2, det_kronFin2, (mem_specialUnitaryGroup_iff.mp hS₀).2,
      (mem_specialUnitaryGroup_iff.mp hS₁).2, (mem_specialUnitaryGroup_iff.mp hT₀).2,
      (mem_specialUnitaryGroup_iff.mp hT₁).2] at hd
    simpa using hd.symm
  have hc_cases : c = 1 ∨ c = -1 ∨ c = I ∨ c = -I := by
    have h : (c ^ 2 - 1) * (c ^ 2 + 1) = 0 := by linear_combination hc4
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h1) with hc1 | hc1
      · exact Or.inl hc1
      · exact Or.inr (Or.inl hc1)
    · have h3 : (c - I) * (c + I) = 0 := by linear_combination h2 - I_sq
      rcases mul_eq_zero.mp h3 with h4 | h5
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h4)))
      · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h5)))
  have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
  have inv1 := trace_invariants_of_kak (one_mem _) (one_mem _) (one_mem _) (one_mem _)
    (Or.inl rfl) (show canonicalMatrix k' =
      (1 : ℂ) • (kronFin2 1 1 * canonicalMatrix k' * kronFin2 1 1) by simp [h11])
  have inv2 :
      let M := makhlinMatrix (canonicalMatrix k')
      ((M.trace ^ 2 - (M ^ 2).trace) / 4).re =
          Real.cos (4 * k.1) + Real.cos (4 * k.2.1) + Real.cos (4 * k.2.2) ∧
      ((M ^ 2).trace).re / 4 =
          Real.cos (4 * k.1) * Real.cos (4 * k.2.1) * Real.cos (4 * k.2.2) ∧
      ((((M ^ 2).trace ^ 2 - (M ^ 4).trace) / 2 + 6) / 4).re =
          Real.cos (4 * k.1) ^ 2 + Real.cos (4 * k.2.1) ^ 2 + Real.cos (4 * k.2.2) ^ 2 ∧
      (M.trace ^ 2).im / 4 =
          Real.sin (4 * k.1) * Real.sin (4 * k.2.1) * Real.sin (4 * k.2.2) := by
    have hnegS₀ : (-S₀) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff] at hS₀ ⊢
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · rw [star_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        exact mem_unitaryGroup_iff.mp hS₀.1
      · rw [Matrix.det_neg, Fintype.card_fin]; simp [hS₀.2]
    have hnegK : kronFin2 (-S₀) S₁ = -kronFin2 S₀ S₁ := by ext i j; simp [kronFin2_apply]
    rcases hc_cases with hc | hc | hc | hc
    · exact trace_invariants_of_kak hS₀ hS₁ hT₀ hT₁ (Or.inl rfl) (by rwa [hc] at hM'')
    · exact trace_invariants_of_kak hnegS₀ hS₁ hT₀ hT₁ (Or.inl rfl) (by
        rw [hM'', hc, hnegK, Matrix.neg_mul, Matrix.neg_mul, one_smul, neg_one_smul])
    · exact trace_invariants_of_kak hS₀ hS₁ hT₀ hT₁ (Or.inr rfl) (by rwa [hc] at hM'')
    · exact trace_invariants_of_kak hnegS₀ hS₁ hT₀ hT₁ (Or.inr rfl) (by
        rw [hM'', hc, hnegK, Matrix.neg_mul, Matrix.neg_mul, smul_neg, neg_smul])
  exact weylChamber_eq_of_invariants hk'W hkW
    (inv1.1.symm.trans inv2.1) (inv1.2.1.symm.trans inv2.2.1)
    (inv1.2.2.1.symm.trans inv2.2.2.1) (inv1.2.2.2.symm.trans inv2.2.2.2)

/-- **Interaction coefficients `k(U) ∈ W`** (`main.tex:267-270`) of any 2-qubit gate `U : Gate 2`.
-/
noncomputable def interactionCoeffs (U : Gate 2) : ℝ × ℝ × ℝ :=
  (existsUnique_weylChamber_locallyEquiv U).choose

theorem interactionCoeffs_mem_weylChamber (U : Gate 2) :
    interactionCoeffs U ∈ WeylChamber :=
  (existsUnique_weylChamber_locallyEquiv U).choose_spec.1.1

theorem locallyEquiv_canonicalGate_interactionCoeffs (U : Gate 2) :
    LocallyEquiv U (canonicalGate (interactionCoeffs U)) :=
  (existsUnique_weylChamber_locallyEquiv U).choose_spec.1.2

theorem interactionCoeffs_eq_iff {U : Gate 2} {k : ℝ × ℝ × ℝ} (hk : k ∈ WeylChamber) :
    interactionCoeffs U = k ↔ LocallyEquiv U (canonicalGate k) := by
  constructor
  · rintro rfl
    exact locallyEquiv_canonicalGate_interactionCoeffs U
  · intro h
    exact ((existsUnique_weylChamber_locallyEquiv U).choose_spec.2 k ⟨hk, h⟩).symm

/-- **Definition 2 (Local equivalence, `main.tex:306-308`)**: Two 2-qubit unitaries `U` and `V` are
locally equivalent if and only if they share the same interaction coefficients in the Weyl chamber
`W`. -/
theorem locallyEquiv_iff_interactionCoeffs_eq (U V : Gate 2) :
    LocallyEquiv U V ↔ interactionCoeffs U = interactionCoeffs V := by
  constructor
  · intro hUV
    have hV : LocallyEquiv U (canonicalGate (interactionCoeffs V)) :=
      locallyEquiv_trans hUV (locallyEquiv_canonicalGate_interactionCoeffs V)
    exact (interactionCoeffs_eq_iff (interactionCoeffs_mem_weylChamber V)).mpr hV
  · intro heq
    have hU := locallyEquiv_canonicalGate_interactionCoeffs U
    have hV := locallyEquiv_canonicalGate_interactionCoeffs V
    rw [heq] at hU
    exact locallyEquiv_trans hU (locallyEquiv_symm hV)

/-- **Quotient representation `W = ℝ³ / ≈` (`main.tex:328-333`)**: Every point in `ℝ³` has a
**unique** Weyl-equivalent representative in `W`. -/
theorem existsUnique_weylChamber_weylEquiv (k : ℝ × ℝ × ℝ) :
    ∃! k' : ℝ × ℝ × ℝ, k' ∈ WeylChamber ∧ WeylEquiv k k' := by
  obtain ⟨k', hk'W, hweyl⟩ := exists_weylChamber_weylEquiv k
  refine ⟨k', ⟨hk'W, hweyl⟩, ?_⟩
  rintro k'' ⟨hk''W, hweyl''⟩
  have hloc : LocallyEquiv (canonicalGate k'') (canonicalGate k') :=
    property_1_locallyEquiv_of_weylEquiv ((weylEquiv_iff _ _).mpr
      (Relation.EqvGen.trans _ k _
        (Relation.EqvGen.symm _ _ ((weylEquiv_iff _ _).mp hweyl))
        ((weylEquiv_iff _ _).mp hweyl'')))
  have h1 : interactionCoeffs (canonicalGate k'') = k'' :=
    (interactionCoeffs_eq_iff hk''W).mpr (locallyEquiv_refl _)
  have h2 : interactionCoeffs (canonicalGate k') = k' :=
    (interactionCoeffs_eq_iff hk'W).mpr (locallyEquiv_refl _)
  rw [← h1, ← h2]
  exact (locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc

/-! ### Exact interaction coefficients of standard gates (Fig. 1, `main.tex:276-303`) -/

theorem interactionCoeffs_one : interactionCoeffs 1 = (0, 0, 0) := by
  rw [interactionCoeffs_eq_iff ((mem_weylChamber_iff _).mpr
    ⟨by positivity, le_rfl, by rw [abs_zero], fun _ => le_rfl⟩), canonicalGate_zero]
  exact locallyEquiv_refl 1

theorem interactionCoeffs_sqisw :
    interactionCoeffs sqisw = (Real.pi / 8, Real.pi / 8, 0) := by
  rw [interactionCoeffs_eq_iff ((mem_weylChamber_iff _).mpr
    ⟨by linarith [Real.pi_pos], le_rfl, by rw [abs_zero]; positivity,
      fun h => by linarith [Real.pi_pos]⟩)]
  rw [canonicalGate_sqisw]
  exact locallyEquiv_refl sqisw

theorem interactionCoeffs_iswap :
    interactionCoeffs iswap = (Real.pi / 4, Real.pi / 4, 0) := by
  rw [interactionCoeffs_eq_iff ((mem_weylChamber_iff _).mpr
    ⟨le_rfl, le_rfl, by rw [abs_zero]; positivity, fun _ => le_rfl⟩)]
  have h : canonicalGate (Real.pi / 4, Real.pi / 4, 0) = iswap := by
    rw [← sqisw_sq_eq_iswap, ← canonicalGate_sqisw, canonicalGate_add]
    congr 1; ext <;> ring
  rw [h]
  exact locallyEquiv_refl iswap

theorem interactionCoeffs_cz :
    interactionCoeffs cz = (Real.pi / 4, 0, 0) := by
  rw [interactionCoeffs_eq_iff ((mem_weylChamber_iff _).mpr
    ⟨le_rfl, by positivity, by simp, fun _ => le_rfl⟩)]
  have hcz_rzz : LocallyEquiv cz (rzz (-(Real.pi / 2))) := by
    rw [locallyEquiv_iff]
    refine ⟨gatePhase (Real.pi / 4) * gateRz (Real.pi / 2), gateRz (Real.pi / 2), 1, 1, ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      map_mul, Submonoid.coe_mul, map_one, Submonoid.coe_one,
      gate2EquivUnitaryFin4_cz, gate2EquivUnitaryFin4_rzz,
      gate1EquivUnitaryFin2_gatePhase, gate1EquivUnitaryFin2_gateRz]
    have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    rw [h11, mul_one]
    have h00 : I * (↑Real.pi / 4) + -(I * (↑Real.pi / 2 / 2)) +
        -(I * (↑Real.pi / 2 / 2)) + -(I * (-(↑Real.pi / 2) / 2)) = 0 := by ring
    have h11' : I * (↑Real.pi / 4) + I * (-(↑Real.pi / 2) / 2) = 0 := by ring
    have h33 : I * (↑Real.pi / 4) + I * (↑Real.pi / 2 / 2) +
        I * (↑Real.pi / 2 / 2) + -(I * (-(↑Real.pi / 2) / 2)) = (Real.pi : ℂ) * I := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [czMatrix_apply, rzzMatrix_apply, kronFin2_apply, matPhase_apply, matRz_apply,
        Matrix.mul_apply, ← Complex.exp_add, h00, h11', h33, Complex.exp_pi_mul_I]
  have hrzz : rzz (-(Real.pi / 2)) = canonicalGate (0, 0, Real.pi / 4) := by
    rw [← canonicalGate_rzz]; congr 1; ext <;> ring
  rw [hrzz] at hcz_rzz
  exact locallyEquiv_trans hcz_rzz
    (property_1_locallyEquiv_of_weylEquiv
      ((weylEquiv_iff _ _).mpr (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXZ _ _ _))))

theorem interactionCoeffs_cnot :
    interactionCoeffs Gate.cnot = (Real.pi / 4, 0, 0) := by
  have hloc : LocallyEquiv Gate.cnot cz := by
    rw [locallyEquiv_iff]
    refine ⟨1, Gate.hadamard, 1, Gate.hadamard, ?_⟩
    rw [cz_eq_hadamard_cnot_hadamard]
    have hh : kroneckerGate 1 Gate.hadamard * kroneckerGate 1 Gate.hadamard = 1 := by
      rw [kroneckerGate_mul, mul_one, Gate.hadamard_mul_self, kroneckerGate_one]
    calc
      Gate.cnot = 1 * Gate.cnot * 1 := by simp
      _ = (kroneckerGate 1 Gate.hadamard * kroneckerGate 1 Gate.hadamard) * Gate.cnot *
            (kroneckerGate 1 Gate.hadamard * kroneckerGate 1 Gate.hadamard) := by rw [hh]
      _ = kroneckerGate 1 Gate.hadamard *
            (kroneckerGate 1 Gate.hadamard * Gate.cnot * kroneckerGate 1 Gate.hadamard) *
            kroneckerGate 1 Gate.hadamard := by simp only [mul_assoc]
  rw [(locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc, interactionCoeffs_cz]

theorem interactionCoeffs_swap :
    interactionCoeffs swap = (Real.pi / 4, Real.pi / 4, Real.pi / 4) := by
  rw [interactionCoeffs_eq_iff ((mem_weylChamber_iff _).mpr
    ⟨le_rfl, le_rfl, by rw [abs_of_nonneg (by positivity)], fun _ => by positivity⟩)]
  rw [locallyEquiv_iff]
  refine ⟨gatePhase (-(Real.pi / 4)), 1, 1, 1, ?_⟩
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate, map_one,
    Submonoid.coe_one, gate2EquivUnitaryFin4_swap, gate2EquivUnitaryFin4_canonicalGate,
    gate1EquivUnitaryFin2_gatePhase, canonicalMatrix_eq_magicQ_mul_magicDiag]
  have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
  have hph : kronFin2 (matPhase (-(Real.pi / 4))) 1 =
      Complex.exp (I * ((-(Real.pi / 4) : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply, matPhase_apply]
  rw [h11, mul_one, hph, Matrix.smul_mul, one_mul]
  have hd : Complex.exp (I * ((-(Real.pi / 4) : ℝ) : ℂ)) •
      magicDiag (Real.pi / 4, Real.pi / 4, Real.pi / 4) =
      Matrix.diagonal ![1, 1, -1, 1] := by
    have h00 : Complex.exp (-(I * (↑Real.pi / 4))) * Complex.exp (I * (↑Real.pi / 4)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h22 : Complex.exp (-(I * (↑Real.pi / 4))) *
        Complex.exp (I * (-(↑Real.pi / 4) - ↑Real.pi / 4 - ↑Real.pi / 4)) = -1 := by
      rw [← Complex.exp_add]
      have h : -(I * (↑Real.pi / 4)) + I * (-(↑Real.pi / 4) - ↑Real.pi / 4 - ↑Real.pi / 4) =
          -((Real.pi : ℂ) * I) := by ring
      rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [magicDiag_eq, magicAngles_zero, magicAngles_one, magicAngles_two,
        magicAngles_three, h00, h22]
  have hstep : Complex.exp (I * ((-(Real.pi / 4) : ℝ) : ℂ)) •
      (magicQ * magicDiag (Real.pi / 4, Real.pi / 4, Real.pi / 4) * star magicQ) =
      magicQ * (Complex.exp (I * ((-(Real.pi / 4) : ℝ) : ℂ)) •
        magicDiag (Real.pi / 4, Real.pi / 4, Real.pi / 4)) * star magicQ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hstep, hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix_apply, magicQ_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_k] <;> norm_num

/-- Every `R_{zz}(θ)` gate has interaction coefficients in `W'` (two zeros: `(a, 0, 0)`). -/
theorem interactionCoeffs_rzz_mem_W' (θ : ℝ) :
    interactionCoeffs (rzz θ) ∈ WeylChamberTwoSQiSW := by
  rw [← canonicalGate_rzz]
  obtain ⟨n, hnl, hnu⟩ := exists_shift_Ioc (-(θ / 2))
  let t := -(θ / 2) + n * (Real.pi / 2)
  have ht_abs : |t| ≤ Real.pi / 4 := abs_le.mpr ⟨by dsimp only [t]; linarith, hnu⟩
  have hweyl : WeylEquiv (0, 0, -(θ / 2)) (|t|, 0, 0) := by
    rw [weylEquiv_iff]
    have h1 := (weylEquiv_iff _ _).mp (weylEquiv_shiftZ_zsmul n 0 0 (-(θ / 2)))
    have h2 : Relation.EqvGen WeylEquivStep (0, 0, t) (t, 0, 0) :=
      Relation.EqvGen.rel _ _ (WeylEquivStep.swapXZ 0 0 t)
    have h3 : Relation.EqvGen WeylEquivStep (t, 0, 0) (|t|, 0, 0) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]; exact Relation.EqvGen.refl _
      · rw [abs_of_neg ht]
        simpa using Relation.EqvGen.rel _ _ (WeylEquivStep.negXY t 0 0)
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
  have hkW : (|t|, 0, 0) ∈ WeylChamber :=
    (mem_weylChamber_iff _).mpr ⟨ht_abs, abs_nonneg t, by simp, fun _ => le_rfl⟩
  have heq : interactionCoeffs (canonicalGate (0, 0, -(θ / 2))) = (|t|, 0, 0) :=
    (interactionCoeffs_eq_iff hkW).mpr
      (locallyEquiv_symm (property_1_locallyEquiv_of_weylEquiv hweyl))
  rw [heq]
  exact (mem_weylChamberTwoSQiSW_iff _).mpr ⟨hkW, by simp [abs_nonneg]⟩

attribute [nolint defsWithUnderscore] makhlinMatrix interactionCoeffs

end Papers.arxiv_2412_14828
