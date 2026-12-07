/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Garetto, Bolys Sabitbek,
   "$C^\infty$ well-posedness of higher order hyperbolic pseudo-differential equations with
   multiplicities", arXiv:2405.04927 (v1), https://arxiv.org/abs/2405.04927. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04927.Defs

/-!
# Symbol-Level Schur Upper-Triangularization and Transformed Matrices

Formalizes Proposition 2.1 (Section 2.1) and Proposition 3.1 (Section 3.1)
of Garetto and Sabitbek (`arXiv:2405.04927v1`):
- pointwise matrix evaluation `evalSymMatrix` of `A(t, ξ)`, `T(t, ξ)`, `T⁻¹(t, ξ)`, and
  `P(t, ξ) = (T⁻¹ A T)(t, ξ)`;
- exact symbol-level left/right inverse identities `T⁻¹ T = I`, `T T⁻¹ = I`, downward recursion for
  `(T⁻¹)_{i, j}`, conjugation `A T = T P` and `T⁻¹ A T = P`, and symbol-level non-unitarity
  witnesses (`Tᴴ T ≠ I` for `m = 2`);
- Section 3.1 Proposition: invariance `T⁻¹ B = B` on bottom-row perturbations, `D = T⁻¹ B T = B T`,
  strict lower-triangularity of `E = T⁻¹ D_t T`, and explicit entry formulas for `d_{m, k}` and
  `e_{i, j}` (using `coefficient_japaneseBracket_one` for Japanese-bracket scalar evaluation).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution
open scoped Matrix

namespace Papers.arxiv_2405_04927

section SymbolSchurDecomposition

variable {n m : ℕ}

/-- Scalar complex evaluation `(a.coefficient (x, ξ)) 1` of an `m × m` symbol matrix at `(t, x, ξ)`.
-/
def evalSymMatrix {ord : ℝ} (M : Fin m → Fin m → ℝ → Symbol n ℂ ℂ ord) (t : ℝ)
    (x ξ : CoordinateSpace n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ ((M i j t).coefficient (x, ξ)) 1

@[simp]
theorem evalSymMatrix_apply {ord : ℝ} (M : Fin m → Fin m → ℝ → Symbol n ℂ ℂ ord) (t : ℝ)
    (x ξ : CoordinateSpace n) (i j : Fin m) :
    evalSymMatrix M t x ξ i j = ((M i j t).coefficient (x, ξ)) 1 := by
  rfl

/-- Scalar Japanese bracket value `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}` in `ℂ`. -/
def jbScalar (ξ : CoordinateSpace n) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)

/-- Inverse scalar Japanese bracket value `⟨ξ⟩⁻¹ = (1 + ‖ξ‖²)^{-1/2}` in `ℂ`. -/
def jbInvScalar (ξ : CoordinateSpace n) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)

theorem jbScalar_def (ξ : CoordinateSpace n) :
    jbScalar ξ = (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  rfl

theorem jbInvScalar_def (ξ : CoordinateSpace n) :
    jbInvScalar ξ = (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem jbScalar_zero : jbScalar (0 : CoordinateSpace n) = 1 := by
  simp [jbScalar_def]

@[simp]
theorem jbInvScalar_zero : jbInvScalar (0 : CoordinateSpace n) = 1 := by
  simp [jbInvScalar_def]

theorem jbInvScalar_mul_jbScalar (ξ : CoordinateSpace n) :
    jbInvScalar ξ * jbScalar ξ = 1 := by
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [jbInvScalar, jbScalar, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
  norm_num

theorem jbScalar_mul_jbInvScalar (ξ : CoordinateSpace n) :
    jbScalar ξ * jbInvScalar ξ = 1 := by
  rw [mul_comm, jbInvScalar_mul_jbScalar]

theorem coefficient_japaneseBracket_one (r : ℝ) (x ξ : CoordinateSpace n) :
    ((japaneseBracket n ℂ r).coefficient (x, ξ)) 1 =
      (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) := by
  simp [coefficient_japaneseBracket]

/-- Two scalar symbols `a, b : Symbol n ℂ ℂ ord` are equal iff their evaluations on `1 : ℂ` agree
at every `(x, ξ)`. -/
theorem symbol_scalar_ext {ord : ℝ} {a b : Symbol n ℂ ℂ ord}
    (h : ∀ x ξ : CoordinateSpace n, (a.coefficient (x, ξ)) 1 = (b.coefficient (x, ξ)) 1) :
    a = b := by
  ext1
  funext p
  apply ContinuousLinearMap.ext
  intro z
  have ha := (a.coefficient p).map_smul z (1 : ℂ)
  have hb := (b.coefficient p).map_smul z (1 : ℂ)
  rw [smul_eq_mul, mul_one, smul_eq_mul] at ha hb
  rw [ha, hb, h p.1 p.2]

/-- Homogeneity of `completeHomog`: `h_d(f · c) = h_d(f) · c^d`. -/
theorem completeHomog_mul_scalar (k d : ℕ) (f : ℕ → ℂ) (c : ℂ) :
    completeHomog k d (fun r ↦ f r * c) = completeHomog k d f * c ^ d := by
  induction k generalizing d with
  | zero =>
    cases d <;> simp
  | succ k ihk =>
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [completeHomog_succ_succ, completeHomog_succ_succ, ihk (d + 1), ihd]
      ring

/-- Homogeneity of `elemSymm`: `e_d(f · c) = e_d(f) · c^d`. -/
theorem elemSymm_mul_scalar (k d : ℕ) (f : ℕ → ℂ) (c : ℂ) :
    elemSymm k d (fun r ↦ f r * c) = elemSymm k d f * c ^ d := by
  induction k generalizing d with
  | zero =>
    cases d <;> simp
  | succ k ihk =>
    cases d with
    | zero => simp
    | succ d =>
      rw [elemSymm_succ_succ, elemSymm_succ_succ, ihk (d + 1), ihk d]
      ring

/-- Pointwise evaluation of `schurMatrixSym lam` equals `schurCompanionTransform`. -/
theorem evalSymMatrix_schurMatrixSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ =
      schurCompanionTransform (jbInvScalar ξ)
        (fun r ↦ ((lam r t).coefficient (x, ξ)) 1) := by
  ext i j
  rw [evalSymMatrix_apply, schurMatrixSym_def, schurCompanionTransform_apply]
  by_cases hji : j.1 ≤ i.1
  · simp only [hji, ↓reduceIte, schurEntry_of_le _ _ hji]
    have hsc := completeHomog_mul_scalar (j.1 + 1) (i.1 - j.1)
      (fun r ↦ ((lam r t).coefficient (x, ξ)) 1) (jbInvScalar ξ)
    simpa only [coefficient_completeHomogSym_one, coefficient_normRootSym_one, jbInvScalar]
      using hsc
  · have hij : i.1 < j.1 := by omega
    simp [hji, hij]

/-- Pointwise evaluation of `schurInvSym lam` equals `schurCompanionInv`. -/
theorem evalSymMatrix_schurInvSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    evalSymMatrix (m := m) (schurInvSym lam) t x ξ =
      schurCompanionInv (jbInvScalar ξ)
        (fun r ↦ ((lam r t).coefficient (x, ξ)) 1) := by
  ext i j
  rw [evalSymMatrix_apply, schurInvSym_def]
  by_cases hji : j.1 ≤ i.1
  · simp only [hji, ↓reduceIte, schurCompanionInv_of_le _ _ hji, Symbol.coefficient_smul,
      Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, coefficient_elemSymmSym_one,
      coefficient_normRootSym_one]
    rw [elemSymm_mul_scalar]
    dsimp only [jbInvScalar]
    ring
  · have hij : i.1 < j.1 := by omega
    simp [hji, hij]

/-- Pointwise evaluation of `companionMatrixSym Aprin` equals `sylvesterCompanion`. -/
theorem evalSymMatrix_companionMatrixSym
    (Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    evalSymMatrix (companionMatrixSym Aprin) t x ξ =
      sylvesterCompanion (jbScalar ξ)
        (fun j ↦ ((bPrincipalSym Aprin j t).coefficient (x, ξ)) 1) := by
  ext i j
  rw [evalSymMatrix_apply, companionMatrixSym_def]
  by_cases hi : i.1 + 1 < m
  · simp only [hi, ↓reduceIte, sylvesterCompanion_apply_of_lt _ _ hi]
    split_ifs with hj
    · simp [jbScalar]
    · simp
  · have hilast : i.1 + 1 = m := by have := i.isLt; omega
    simp [hilast]

/-- Pointwise evaluation of `upperTriPrincipalSym lam` equals `upperTriangularPrincipal`. -/
theorem evalSymMatrix_upperTriPrincipalSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ)
    (x ξ : CoordinateSpace n) :
    evalSymMatrix (m := m) (upperTriPrincipalSym lam) t x ξ =
      upperTriangularPrincipal (jbScalar ξ)
        (fun k : Fin m ↦ ((lam k.1 t).coefficient (x, ξ)) 1) := by
  ext i j
  rw [evalSymMatrix_apply, upperTriPrincipalSym_def]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hsup : j.1 = i.1 + 1
    · simp [hij, hsup, jbScalar]
    · simp [hij, hsup]

/-- Diagonal entries of `schurMatrixSym` equal `1 ∈ S^0`. -/
@[simp]
theorem schurMatrixSym_diag (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i : Fin m) (t : ℝ) :
    schurMatrixSym lam i i t = oneSym0 n := by
  simp [schurMatrixSym_def]

/-- Strictly upper-triangular entries of `schurMatrixSym` vanish. -/
theorem schurMatrixSym_of_lt (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) {i j : Fin m} (hij : i.1 < j.1)
    (t : ℝ) : schurMatrixSym lam i j t = 0 := by
  simp [schurMatrixSym_def, show ¬(j.1 ≤ i.1) by omega]

/-- Diagonal entries of `schurInvSym` equal `1 ∈ S^0`. -/
@[simp]
theorem schurInvSym_diag (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i : Fin m) (t : ℝ) :
    schurInvSym lam i i t = oneSym0 n := by
  simp [schurInvSym_def]

/-- Strictly upper-triangular entries of `schurInvSym` vanish. -/
theorem schurInvSym_of_lt (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) {i j : Fin m} (hij : i.1 < j.1)
    (t : ℝ) : schurInvSym lam i j t = 0 := by
  simp [schurInvSym_def, show ¬(j.1 ≤ i.1) by omega]

/-- Diagonal and superdiagonal entries of `schurMatrixDerivSym` vanish (`∂_t T_{i, j} = 0` for
`i ≤ j`, since `T_{i, i} = 1` and `T_{i, j} = 0` for `i < j`). -/
theorem schurMatrixDerivSym_of_le (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) {i j : Fin m}
    (hij : i.1 ≤ j.1) (t : ℝ) : schurMatrixDerivSym lam dlam i j t = 0 := by
  rw [schurMatrixDerivSym_def]
  split_ifs with hji
  · have heq : i.1 - j.1 = 0 := by omega
    rw [heq, completeHomogDerivSym_zero_deg]
  · rfl

/-- Exact symbol-level left inverse `∑_k (T⁻¹)_{i, k} T_{k, j} = δ_{i, j}`. -/
theorem sum_schurInvSym_mul_schurMatrixSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    ∑ k : Fin m, mulSym0 (schurInvSym lam i k t) (schurMatrixSym lam k j t) =
      if i = j then oneSym0 n else 0 := by
  apply symbol_scalar_ext
  intro x ξ
  have hmat := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)
    (schurCompanionInv_mul_transform m (jbInvScalar ξ)
      (fun r ↦ ((lam r t).coefficient (x, ξ)) 1))
  rw [← evalSymMatrix_schurInvSym, ← evalSymMatrix_schurMatrixSym, Matrix.mul_apply,
    Matrix.one_apply] at hmat
  simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
    coefficient_mulSym0_one]
  simp only [evalSymMatrix_apply] at hmat
  rw [hmat]
  split_ifs <;> simp

/-- Exact symbol-level right inverse `∑_k T_{i, k} (T⁻¹)_{k, j} = δ_{i, j}`. -/
theorem sum_schurMatrixSym_mul_schurInvSym (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    ∑ k : Fin m, mulSym0 (schurMatrixSym lam i k t) (schurInvSym lam k j t) =
      if i = j then oneSym0 n else 0 := by
  apply symbol_scalar_ext
  intro x ξ
  have hmat := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)
    (schurCompanionTransform_mul_inv m (jbInvScalar ξ)
      (fun r ↦ ((lam r t).coefficient (x, ξ)) 1))
  rw [← evalSymMatrix_schurMatrixSym, ← evalSymMatrix_schurInvSym, Matrix.mul_apply,
    Matrix.one_apply] at hmat
  simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
    coefficient_mulSym0_one]
  simp only [evalSymMatrix_apply] at hmat
  rw [hmat]
  split_ifs <;> simp

/-- Recursive symbol-level formula for `(T⁻¹)_{i, j}` (`j < i`), matching Proposition 2.1
(lines 451 and 579):
`(T⁻¹)_{i, j} = - ω_{i, j} - ∑_{j < k < i} ω_{i, k} (T⁻¹)_{k, j}`. -/
theorem schurInvSym_eq_rec (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) {i j : Fin m} (hij : j.1 < i.1)
    (t : ℝ) :
    schurInvSym lam i j t =
      -schurMatrixSym lam i j t -
        ∑ k : Fin m, if j.1 < k.1 ∧ k.1 < i.1 then
          mulSym0 (schurMatrixSym lam i k t) (schurInvSym lam k j t) else 0 := by
  apply symbol_scalar_ext
  intro x ξ
  have hrec := schurCompanionInv_eq_rec (jbInvScalar ξ)
    (fun r ↦ ((lam r t).coefficient (x, ξ)) 1) hij
  have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)
    (evalSymMatrix_schurInvSym (m := m) lam t x ξ)
  have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)
    (evalSymMatrix_schurMatrixSym (m := m) lam t x ξ)
  simp only [evalSymMatrix_apply] at h1 h2
  rw [h1, hrec, ← schurCompanionTransform_apply, ← h2]
  simp only [Symbol.coefficient_sub, Symbol.coefficient_neg, Symbol.coefficient_sum,
    Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, sub_apply, neg_apply, FunLike.coe_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [coefficient_mulSym0_one]
    have h3 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i k)
      (evalSymMatrix_schurMatrixSym (m := m) lam t x ξ)
    have h4 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M k j)
      (evalSymMatrix_schurInvSym (m := m) lam t x ξ)
    simp only [evalSymMatrix_apply] at h3 h4
    rw [h3, h4, schurCompanionTransform_apply]
  · simp

/-- **Proposition 2.1 (Symbol-level Schur upper-triangularization)**:
under `IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam`, for every `t ∈ [0, T]` and `(x, ξ)`:
1. `det T(t, ξ) = 1`;
2. `A(t, ξ) * T(t, ξ) = T(t, ξ) * P(t, ξ)` and `T⁻¹(t, ξ) * A(t, ξ) * T(t, ξ) = P(t, ξ)`;
3. at the symbol level `∑_k A_{i, k}(t) ∘ T_{k, j}(t) = ∑_k T_{i, k}(t) ∘ P_{k, j}(t)` and
   `∑_{r, k} (T⁻¹)_{i, r}(t) ∘ A_{r, k}(t) ∘ T_{k, j}(t) = P_{i, j}(t)`. -/
theorem prop_schur_decomposition {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ x ξ : CoordinateSpace n,
      (evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ).det = 1) ∧
    (∀ x ξ : CoordinateSpace n,
      evalSymMatrix (m := m) (schurInvSym lam) t x ξ *
        evalSymMatrix (companionMatrixSym Aprin) t x ξ *
        evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ =
      evalSymMatrix (m := m) (upperTriPrincipalSym lam) t x ξ) ∧
    (∀ i j : Fin m,
      ∑ k : Fin m,
        Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
          ((companionMatrixSym Aprin i k t).comp (schurMatrixSym lam k j t)) =
      ∑ k : Fin m,
        Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          ((schurMatrixSym lam i k t).comp (upperTriPrincipalSym lam k j t))) ∧
    ∀ i j : Fin m,
      ∑ r : Fin m, ∑ k : Fin m,
        Symbol.inclusion (by norm_num : (0 : ℝ) + (1 + 0) ≤ 1)
          ((schurInvSym lam i r t).comp
            ((companionMatrixSym Aprin r k t).comp (schurMatrixSym lam k j t))) =
      upperTriPrincipalSym lam i j t := by
  have hchar_pt : ∀ x ξ : CoordinateSpace n,
      Polynomial.X ^ m -
        ∑ j : Fin m,
          Polynomial.C (((bPrincipalSym Aprin j t).coefficient (x, ξ)) 1 *
            jbScalar ξ ^ (m - 1 - j.1)) * Polynomial.X ^ j.1 =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (((lam k.1 t).coefficient (x, ξ)) 1)) := by
    intro x ξ
    rw [← hHyp.2.2.2.2.2.2.2.2.2.2.2.2 t ht x ξ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    simp only [bPrincipalSym_def, bFullSym_def, Symbol.coefficient_inclusion,
      Symbol.coefficient_comp, ContinuousLinearMap.comp_apply, coefficient_japaneseBracket]
    have hsm := ((Aprin j t).coefficient (x, ξ)).map_smul
      ((((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ)) (1 : ℂ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at hsm
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one]
    rw [hsm]
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have hpow : jbScalar ξ ^ (m - 1 - j.1) =
        (((1 + ‖ξ‖ ^ 2) ^ (((m - 1 - j.1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      dsimp only [jbScalar]
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 2
      ring
    rw [hpow]
    have hr : (((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) *
        (((1 + ‖ξ‖ ^ 2) ^ (((m - 1 - j.1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
      have hexp : ((j.1 : ℝ) + 1 - (m : ℝ)) / 2 + ((m - 1 - j.1 : ℕ) : ℝ) / 2 = 0 := by
        have hj : j.1 ≤ m - 1 := by have := j.isLt; omega
        rw [Nat.cast_sub hj, Nat.cast_sub (by have := j.isLt; omega : 1 ≤ m)]
        norm_num
        ring
      rw [hexp, Real.rpow_zero, Complex.ofReal_one]
    calc (((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) *
          (((Aprin j t).coefficient (x, ξ)) 1) *
          (((1 + ‖ξ‖ ^ 2) ^ (((m - 1 - j.1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
        = (((Aprin j t).coefficient (x, ξ)) 1) *
            ((((1 + ‖ξ‖ ^ 2) ^ (((j.1 : ℝ) + 1 - (m : ℝ)) / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ‖ ^ 2) ^ (((m - 1 - j.1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) := by ring
      _ = ((Aprin j t).coefficient (x, ξ)) 1 := by rw [hr, mul_one]
  have hAT : ∀ x ξ : CoordinateSpace n,
      evalSymMatrix (companionMatrixSym Aprin) t x ξ *
        evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ =
      evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ *
        evalSymMatrix (m := m) (upperTriPrincipalSym lam) t x ξ := by
    intro x ξ
    rw [evalSymMatrix_companionMatrixSym, evalSymMatrix_schurMatrixSym,
      evalSymMatrix_upperTriPrincipalSym]
    exact sylvesterCompanion_mul_schurCompanionTransform
      (jbInvScalar_mul_jbScalar ξ) (hchar_pt x ξ)
  have hTAT : ∀ x ξ : CoordinateSpace n,
      evalSymMatrix (m := m) (schurInvSym lam) t x ξ *
        evalSymMatrix (companionMatrixSym Aprin) t x ξ *
        evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ =
      evalSymMatrix (m := m) (upperTriPrincipalSym lam) t x ξ := by
    intro x ξ
    rw [evalSymMatrix_schurInvSym, evalSymMatrix_companionMatrixSym, evalSymMatrix_schurMatrixSym,
      evalSymMatrix_upperTriPrincipalSym]
    exact schurCompanionInv_mul_sylvesterCompanion_mul_transform
      (jbInvScalar_mul_jbScalar ξ) (hchar_pt x ξ)
  refine ⟨fun x ξ ↦ ?_, hTAT, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [evalSymMatrix_schurMatrixSym]
    exact det_schurCompanionTransform m _ _
  · apply symbol_scalar_ext
    intro x ξ
    have hpt := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) (hAT x ξ)
    simp only [Matrix.mul_apply, evalSymMatrix_apply] at hpt
    simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
      Symbol.coefficient_inclusion, Symbol.coefficient_comp, ContinuousLinearMap.comp_apply]
    have hL : ∀ k : Fin m,
        ((companionMatrixSym Aprin i k t).coefficient (x, ξ))
          (((schurMatrixSym lam k j t).coefficient (x, ξ)) 1) =
        (((companionMatrixSym Aprin i k t).coefficient (x, ξ)) 1) *
          (((schurMatrixSym lam k j t).coefficient (x, ξ)) 1) := fun k ↦ by
      have h := ((companionMatrixSym Aprin i k t).coefficient (x, ξ)).map_smul
        (((schurMatrixSym lam k j t).coefficient (x, ξ)) 1) (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
      exact h
    have hR : ∀ k : Fin m,
        ((schurMatrixSym lam i k t).coefficient (x, ξ))
          (((upperTriPrincipalSym lam k j t).coefficient (x, ξ)) 1) =
        (((schurMatrixSym lam i k t).coefficient (x, ξ)) 1) *
          (((upperTriPrincipalSym lam k j t).coefficient (x, ξ)) 1) := fun k ↦ by
      have h := ((schurMatrixSym lam i k t).coefficient (x, ξ)).map_smul
        (((upperTriPrincipalSym lam k j t).coefficient (x, ξ)) 1) (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
      exact h
    simp_rw [hL, hR]
    exact hpt
  · apply symbol_scalar_ext
    intro x ξ
    have hpt := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) (hTAT x ξ)
    rw [Matrix.mul_assoc] at hpt
    simp only [Matrix.mul_apply, evalSymMatrix_apply, Finset.mul_sum] at hpt
    simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
      Symbol.coefficient_inclusion, Symbol.coefficient_comp, ContinuousLinearMap.comp_apply]
    rw [← hpt]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := ((companionMatrixSym Aprin r k t).coefficient (x, ξ)).map_smul
      (((schurMatrixSym lam k j t).coefficient (x, ξ)) 1) (1 : ℂ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h1
    have h2 := ((schurInvSym lam i r t).coefficient (x, ξ)).map_smul
      ((((schurMatrixSym lam k j t).coefficient (x, ξ)) 1) *
        (((companionMatrixSym Aprin r k t).coefficient (x, ξ)) 1)) (1 : ℂ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h2
    rw [h1, h2]
    ring

/-- Constant characteristic root family `λ_r(t, ξ) = ⟨ξ⟩` used for the `m = 2` non-unitarity
witness. -/
abbrev constBracketLam (n : ℕ) : ℕ → ℝ → Symbol n ℂ ℂ 1 :=
  fun _ _ ↦ japaneseBracket n ℂ 1

/-- Evaluation formula for `constBracketLam`. -/
theorem constBracketLam_apply (n r : ℕ) (t : ℝ) :
    constBracketLam n r t = japaneseBracket n ℂ 1 := rfl

/-- **Symbol-level non-unitarity of `T` (Remark after Proposition 2.1)**:
for `m = 2` and repeated real root `λ_0 = λ_1 = ⟨ξ⟩`, `T(t, ξ)` is not unitary (`Tᴴ T ≠ I`) at
`ξ = 0`, and no unitary matrix `U` conjugates `A(t, 0)` to `P(t, 0)`. -/
theorem schurMatrixSym_not_unitary_two (t : ℝ) (x : CoordinateSpace n) :
    (evalSymMatrix (m := 2) (schurMatrixSym (constBracketLam n)) t x 0).conjTranspose *
      evalSymMatrix (m := 2) (schurMatrixSym (constBracketLam n)) t x 0 ≠ 1 := by
  let lam := constBracketLam n
  let T0 : Matrix (Fin 2) (Fin 2) ℂ := evalSymMatrix (m := 2) (schurMatrixSym lam) t x 0
  have heq : T0 = schurCompanionTransform (1 : ℂ) (fun _ ↦ (1 : ℂ)) := by
    dsimp only [T0]
    rw [evalSymMatrix_schurMatrixSym]
    have hjb : jbInvScalar (0 : CoordinateSpace n) = 1 := by
      simp [jbInvScalar]
    have hlam : (fun r ↦ ((lam r t).coefficient (x, 0)) 1) = fun _ ↦ (1 : ℂ) := by
      funext r
      simp [lam, constBracketLam]
    rw [hjb, hlam]
  change T0.conjTranspose * T0 ≠ 1
  rw [heq]
  exact not_unitary_schurCompanionTransform_two

/-- **Section 3.1 Proposition (Part 1: `T⁻¹ B = B` and `T⁻¹ B T = D`)**:
because `lowerOrderMatrixSym Bdiff` is supported in the last row and `(T⁻¹)_{m-1, m-1} = 1`,
1. `∑_k (T⁻¹)_{i, k} B_{k, j} = B_{i, j}`;
2. `∑_{r, j} (T⁻¹)_{i, r} B_{r, j} T_{j, k} = D_{i, k}` (`dMatrixSym`), whose last row equals
   `d_{m, k} = ∑_{j ≥ k} (b_j - b_{(j)}) ω_{j, k}`. -/
theorem prop_section3_1_dMatrix (lam : ℕ → ℝ → Symbol n ℂ ℂ 1)
    (Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0) (t : ℝ) :
    (∀ i j : Fin m,
      ∑ k : Fin m, mulSym0 (schurInvSym lam i k t) (lowerOrderMatrixSym Bdiff k j t) =
        lowerOrderMatrixSym Bdiff i j t) ∧
    (∀ i k : Fin m,
      ∑ r : Fin m, ∑ j : Fin m,
        mulSym0 (mulSym0 (schurInvSym lam i r t) (lowerOrderMatrixSym Bdiff r j t))
          (schurMatrixSym lam j k t) =
        dMatrixSym lam Bdiff i k t) ∧
    ∀ k : Fin m,
      dLastRowSym lam Bdiff k t =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1),
          mulSym0 (Bdiff j t) (schurMatrixSym lam j k t) := by
  have hTB : ∀ i j : Fin m,
      ∑ k : Fin m, mulSym0 (schurInvSym lam i k t) (lowerOrderMatrixSym Bdiff k j t) =
        lowerOrderMatrixSym Bdiff i j t := by
    intro i j
    by_cases hi : i.1 + 1 < m
    · simp only [lowerOrderMatrixSym_def, hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 + 1 < m
      · simp [hk]
      · rw [schurInvSym_of_lt lam (by omega) t, zero_mulSym0]
    · simp only [lowerOrderMatrixSym_def, hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceIte, schurInvSym_diag]
        apply symbol_scalar_ext
        intro x ξ
        simp
      · intro k _ hki
        by_cases hk : k.1 + 1 < m
        · simp [hk]
        · exact (hki (Fin.ext (by have := i.isLt; have := k.isLt; omega))).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨hTB, fun i k ↦ ?_, fun k ↦ ?_⟩
  · have hsum_mul : ∀ (f : Fin m → Symbol n ℂ ℂ 0) (c : Symbol n ℂ ℂ 0),
        (∑ r : Fin m, mulSym0 (f r) c) = mulSym0 (∑ r : Fin m, f r) c := by
      intro f c
      apply symbol_scalar_ext
      intro x ξ
      simp [Symbol.coefficient_sum, Finset.sum_mul]
    calc ∑ r : Fin m, ∑ j : Fin m,
          mulSym0 (mulSym0 (schurInvSym lam i r t) (lowerOrderMatrixSym Bdiff r j t))
            (schurMatrixSym lam j k t)
        = ∑ j : Fin m, ∑ r : Fin m,
            mulSym0 (mulSym0 (schurInvSym lam i r t) (lowerOrderMatrixSym Bdiff r j t))
              (schurMatrixSym lam j k t) := Finset.sum_comm
      _ = ∑ j : Fin m,
            mulSym0 (∑ r : Fin m, mulSym0 (schurInvSym lam i r t) (lowerOrderMatrixSym Bdiff r j t))
              (schurMatrixSym lam j k t) := by
            refine Finset.sum_congr rfl fun j _ ↦ hsum_mul _ _
      _ = ∑ j : Fin m, mulSym0 (lowerOrderMatrixSym Bdiff i j t) (schurMatrixSym lam j k t) := by
            simp_rw [hTB]
      _ = dMatrixSym lam Bdiff i k t := by
            rw [dMatrixSym_def, dLastRowSym_def]
            by_cases hi : i.1 + 1 < m
            · simp only [hi, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp [lowerOrderMatrixSym_def, hi]
            · simp [lowerOrderMatrixSym_def, hi]
  · rw [dLastRowSym_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : k.1 ≤ j.1
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]
      rw [schurMatrixSym_of_lt lam (by omega) t, mulSym0_zero]

/-- **Section 3.1 Proposition (Part 2: strict lower-triangularity and entry formula for `E`)**:
`E = T⁻¹ D_t T` (`eMatrixSym`) vanishes on and above the diagonal (`j ≥ i`), and for `j < i`
equals `(-i) ∑_{j < k ≤ i} (T⁻¹)_{i, k} ∂_t ω_{k, j}` (`D_t ω_{k, j} = -i ∂_t ω_{k, j}`). -/
theorem prop_section3_1_eMatrix (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    (∀ i j : Fin m, i.1 ≤ j.1 → eMatrixSym lam dlam i j t = 0) ∧
    ∀ i j : Fin m, j.1 < i.1 →
      eMatrixSym lam dlam i j t =
        (-I : ℂ) • ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.1 < k.1 ∧ k.1 ≤ i.1),
          mulSym0 (schurInvSym lam i k t) (schurMatrixDerivSym lam dlam k j t) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · rw [eMatrixSym_def]
    suffices h0 : (∑ k : Fin m,
        mulSym0 (schurInvSym lam i k t) (schurMatrixDerivSym lam dlam k j t)) = 0 by
      rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 < k.1
    · rw [schurInvSym_of_lt lam hik t, zero_mulSym0]
    · rw [schurMatrixDerivSym_of_le lam dlam (by omega) t, mulSym0_zero]
  · rw [eMatrixSym_def]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : j.1 < k.1 ∧ k.1 ≤ i.1
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rcases not_and_or.mp hk with hkj | hik
      · rw [schurMatrixDerivSym_of_le lam dlam (by omega) t, mulSym0_zero]
      · rw [schurInvSym_of_lt lam (by omega) t, zero_mulSym0]

end SymbolSchurDecomposition

end Papers.arxiv_2405_04927
