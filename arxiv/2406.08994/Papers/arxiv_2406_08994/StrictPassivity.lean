module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delin Chu, Volker Mehrmann, "Asymptotic
   Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback",
   arXiv:2406.08994 (v1), https://arxiv.org/abs/2406.08994v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08994.PortHamiltonianSystem
public import Papers.arxiv_2406_08994.Section2Lemmas

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Strict Passivity via Structure-Preserving State Feedback

This module formalizes Theorem 3.2 and the Question 2 characterization of Delin Chu
and Volker Mehrmann, *Asymptotic Stability and Strict Passivity of Port-Hamiltonian Descriptor
Systems via State Feedback* (`arXiv:2406.08994v1`), together with non-degenerate intended-domain
stabilization/strict-passivity witnesses and sharpness counterexamples.

## Main declarations

- `Papers.arxiv_2406_08994.strictPassivitySchurMatrix`: Schur-complement matrix
  $R + \frac{1}{2}(G - P)(S + N)^{-1}(G + P)^\top + \frac{1}{2}(G + P)(S + N)^{-\top}(G - P)^\top$
  appearing in `\eqref{con2}`.
- `Papers.arxiv_2406_08994.theorem2StrictlyPassiveFeedback`: explicit feedback matrix
  $F = -(S + N)^{-1}(G + P)^\top - (S + N)^{-\top}(G - P)^\top$ achieving closed-loop strict
  passivity.
- `Papers.arxiv_2406_08994.theorem2StrictlyPassiveFeedback_spec`: sufficiency proof that
  `theorem2StrictlyPassiveFeedback` achieves strict passivity and preserves port-Hamiltonian
  structure when $S > 0$ and `\eqref{con2}` holds.
- `Papers.arxiv_2406_08994.theorem2_strictlyPassive_iff`: necessary and sufficient
  characterization for strict passivity via state feedback.
- `Papers.arxiv_2406_08994.IsClosedLoopStrictlyPassive.regular_indexAtMostOne_and_openLHP` and
  `Papers.arxiv_2406_08994.question2_regular_indexAtMostOne_strictlyPassive_iff`: automatic
  regularity, index at most one, and asymptotic stability under strict passivity, answering
  Question 2.

## Source correspondence

- `main.tex` (`arXiv:2406.08994v1`), Section ,
  Question 2 (, lines 335–338), and Section , Theorem
  (`\eqref{con2}`, lines 943–963):
  `strictPassivitySchurMatrix`, `theorem2StrictlyPassiveFeedback`,
  `theorem2StrictlyPassiveFeedback_spec`, `theorem2_strictlyPassive_iff`,
  `IsClosedLoopStrictlyPassive.regular_indexAtMostOne_and_openLHP`, and
  `question2_regular_indexAtMostOne_strictlyPassive_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2406_08994

/-! ### 1. Schur-complement matrix and explicit strictly passive feedback -/

section Theorem2

variable {n m : Type*} [Fintype m]

/-- Schur-complement matrix
$$R + \frac{1}{2}(G - P)(S + N)^{-1}(G + P)^\top + \frac{1}{2}(G + P)(S + N)^{-\top}(G - P)^\top$$
from condition `\eqref{con2}` of Theorem 3.2. -/
noncomputable def strictPassivitySchurMatrix [DecidableEq m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) : Matrix n n ℝ :=
  R + (1 / 2 : ℝ) • ((G - P) * (S + N)⁻¹ * (G + P)ᵀ) +
    (1 / 2 : ℝ) • ((G + P) * (S + N)ᵀ⁻¹ * (G - P)ᵀ)

/-- Definitional unfolding of `strictPassivitySchurMatrix`. -/
theorem strictPassivitySchurMatrix_def [DecidableEq m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    strictPassivitySchurMatrix R G P S N =
      R + (1 / 2 : ℝ) • ((G - P) * (S + N)⁻¹ * (G + P)ᵀ) +
        (1 / 2 : ℝ) • ((G + P) * (S + N)ᵀ⁻¹ * (G - P)ᵀ) := rfl

/-- Entrywise evaluation of `strictPassivitySchurMatrix`. -/
@[simp, grind =] theorem strictPassivitySchurMatrix_apply [DecidableEq m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (i j : n) :
    strictPassivitySchurMatrix R G P S N i j =
      R i j + (1 / 2 : ℝ) * (((G - P) * (S + N)⁻¹ * (G + P)ᵀ) i j) +
        (1 / 2 : ℝ) * (((G + P) * (S + N)ᵀ⁻¹ * (G - P)ᵀ) i j) := rfl

/-- Symmetry of `strictPassivitySchurMatrix` whenever `Rᵀ = R`. -/
theorem transpose_strictPassivitySchurMatrix_eq_self_of_transpose_eq [DecidableEq m]
    {R : Matrix n n ℝ} (hR : Rᵀ = R) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    (strictPassivitySchurMatrix R G P S N)ᵀ = strictPassivitySchurMatrix R G P S N := by
  rw [strictPassivitySchurMatrix_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose, hR, Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply]
  ring

/-- Algebraic expansion of `strictPassivitySchurMatrix` in terms of $B = G - P$, $D = S + N$, and
$S = \frac{1}{2}(D + D^\top)$ when $S$ is positive definite and $N$ is skew-symmetric. -/
theorem strictPassivitySchurMatrix_eq_expanded [DecidableEq m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) {S N : Matrix m m ℝ}
    (hS : S.PosDef) (hN : Nᵀ = -N) :
    strictPassivitySchurMatrix R G P S N =
      R + (G - P) * (S + N)⁻¹ * Pᵀ + P * (S + N)ᵀ⁻¹ * (G - P)ᵀ +
        (G - P) * (S + N)⁻¹ * S * (S + N)ᵀ⁻¹ * (G - P)ᵀ := by
  have hD : IsUnit (S + N) := isUnit_add_of_posDef_skewSymm hS hN
  have hDT : IsUnit (S + N)ᵀ := isUnit_transpose_add_of_posDef_skewSymm hS hN
  have hDinv_mul : (S + N)⁻¹ * (S + N) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hmul_DTinv : (S + N)ᵀ * (S + N)ᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDT)
  have hSsym : Sᵀ = S := hS.isHermitian
  have hS2 : (2 : ℝ) • S = (S + N) + (S + N)ᵀ := by
    rw [Matrix.transpose_add, hSsym, hN]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hGP : G + P = (G - P) + (2 : ℝ) • P := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let B := G - P
  let D := S + N
  have hDinv_mul' : D⁻¹ * D = 1 := hDinv_mul
  have hmul_DTinv' : Dᵀ * Dᵀ⁻¹ = 1 := hmul_DTinv
  have hS2' : (2 : ℝ) • S = D + Dᵀ := hS2
  have hmid :
      B * D⁻¹ * Bᵀ + B * Dᵀ⁻¹ * Bᵀ = (2 : ℝ) • (B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ) := by
    calc B * D⁻¹ * Bᵀ + B * Dᵀ⁻¹ * Bᵀ
        = B * (D⁻¹ * (Dᵀ * Dᵀ⁻¹)) * Bᵀ + B * ((D⁻¹ * D) * Dᵀ⁻¹) * Bᵀ := by
            rw [hmul_DTinv', Matrix.mul_one, hDinv_mul', Matrix.one_mul]
      _ = B * (D⁻¹ * (Dᵀ * Dᵀ⁻¹) + D⁻¹ * D * Dᵀ⁻¹) * Bᵀ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = B * (D⁻¹ * (D + Dᵀ) * Dᵀ⁻¹) * Bᵀ := by
            congr 2
            rw [← Matrix.mul_assoc D⁻¹ Dᵀ Dᵀ⁻¹, ← Matrix.add_mul, ← Matrix.mul_add, add_comm Dᵀ D]
      _ = (2 : ℝ) • (B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ) := by
            rw [← hS2', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
  have hterm :
      B * D⁻¹ * (G + P)ᵀ + (G + P) * Dᵀ⁻¹ * Bᵀ =
        (2 : ℝ) • (B * D⁻¹ * Pᵀ + P * Dᵀ⁻¹ * Bᵀ + B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ) := by
    calc B * D⁻¹ * (G + P)ᵀ + (G + P) * Dᵀ⁻¹ * Bᵀ
        = B * D⁻¹ * (Bᵀ + (2 : ℝ) • Pᵀ) + (B + (2 : ℝ) • P) * Dᵀ⁻¹ * Bᵀ := by
            rw [hGP, Matrix.transpose_add, Matrix.transpose_smul]
      _ = (B * D⁻¹ * Bᵀ + B * Dᵀ⁻¹ * Bᵀ) +
            (2 : ℝ) • (B * D⁻¹ * Pᵀ + P * Dᵀ⁻¹ * Bᵀ) := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
              Matrix.smul_mul, Matrix.smul_mul, smul_add]
            abel
      _ = (2 : ℝ) • (B * D⁻¹ * Pᵀ + P * Dᵀ⁻¹ * Bᵀ + B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ) := by
            rw [hmid, ← smul_add]
            congr 1
            abel
  rw [strictPassivitySchurMatrix_def, add_assoc, ← smul_add]
  change R + (1 / 2 : ℝ) • (B * D⁻¹ * (G + P)ᵀ + (G + P) * Dᵀ⁻¹ * Bᵀ) =
    R + B * D⁻¹ * Pᵀ + P * Dᵀ⁻¹ * Bᵀ + B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ
  rw [hterm, smul_smul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul,
    ← add_assoc, ← add_assoc]

/-- Explicit closed-form state feedback matrix
$$F = -(S + N)^{-1}(G + P)^\top - (S + N)^{-\top}(G - P)^\top$$
achieving strict passivity in Theorem 3.2. -/
noncomputable def theorem2StrictlyPassiveFeedback [DecidableEq m]
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) : Matrix m n ℝ :=
  -(S + N)⁻¹ * (G + P)ᵀ - (S + N)ᵀ⁻¹ * (G - P)ᵀ

/-- Definitional unfolding of `theorem2StrictlyPassiveFeedback`. -/
theorem theorem2StrictlyPassiveFeedback_def [DecidableEq m]
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    theorem2StrictlyPassiveFeedback G P S N =
      -(S + N)⁻¹ * (G + P)ᵀ - (S + N)ᵀ⁻¹ * (G - P)ᵀ := rfl

/-- Entrywise evaluation of `theorem2StrictlyPassiveFeedback`. -/
@[simp, grind =] theorem theorem2StrictlyPassiveFeedback_apply [DecidableEq m]
    (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (i : m) (j : n) :
    theorem2StrictlyPassiveFeedback G P S N i j =
      (-(S + N)⁻¹ * (G + P)ᵀ - (S + N)ᵀ⁻¹ * (G - P)ᵀ) i j := rfl

/-- Equivalence of the two feedback formulas displayed in the proof of Theorem 3.2:
$$-(S + N)^{-1}(G + P)^\top - (S + N)^{-\top}(G - P)^\top =
  -2 (S + N)^{-1}\bigl(P^\top + S (S + N)^{-\top}(G - P)^\top\bigr).$$ -/
theorem theorem2StrictlyPassiveFeedback_eq_two_mul [DecidableEq m]
    (G P : Matrix n m ℝ) {S N : Matrix m m ℝ}
    (hS : S.PosDef) (hN : Nᵀ = -N) :
    theorem2StrictlyPassiveFeedback G P S N =
      -(2 : ℝ) • ((S + N)⁻¹ * (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ)) := by
  have hD : IsUnit (S + N) := isUnit_add_of_posDef_skewSymm hS hN
  have hDT : IsUnit (S + N)ᵀ := isUnit_transpose_add_of_posDef_skewSymm hS hN
  have hDinv_mul : (S + N)⁻¹ * (S + N) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hmul_DTinv : (S + N)ᵀ * (S + N)ᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDT)
  have hSsym : Sᵀ = S := hS.isHermitian
  have hS2 : (2 : ℝ) • S = (S + N) + (S + N)ᵀ := by
    rw [Matrix.transpose_add, hSsym, hN]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hGP : G + P = (G - P) + (2 : ℝ) • P := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hSterm : (2 : ℝ) • ((S + N)⁻¹ * (S * (S + N)ᵀ⁻¹ * (G - P)ᵀ)) =
      (S + N)⁻¹ * (G - P)ᵀ + (S + N)ᵀ⁻¹ * (G - P)ᵀ := by
    calc (2 : ℝ) • ((S + N)⁻¹ * (S * (S + N)ᵀ⁻¹ * (G - P)ᵀ))
        = (S + N)⁻¹ * ((2 : ℝ) • (S * (S + N)ᵀ⁻¹ * (G - P)ᵀ)) :=
            (Matrix.mul_smul (S + N)⁻¹ (2 : ℝ) _).symm
      _ = (S + N)⁻¹ * (((2 : ℝ) • S) * (S + N)ᵀ⁻¹ * (G - P)ᵀ) := by
            rw [Matrix.smul_mul, Matrix.smul_mul]
      _ = (S + N)⁻¹ * (((S + N) + (S + N)ᵀ) * (S + N)ᵀ⁻¹ * (G - P)ᵀ) := by rw [hS2]
      _ = ((S + N)⁻¹ * (S + N)) * ((S + N)ᵀ⁻¹ * (G - P)ᵀ) +
            (S + N)⁻¹ * (((S + N)ᵀ * (S + N)ᵀ⁻¹) * (G - P)ᵀ) := by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
              Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (S + N)ᵀ⁻¹ * (G - P)ᵀ + (S + N)⁻¹ * (G - P)ᵀ := by
            rw [hDinv_mul, Matrix.one_mul, hmul_DTinv, Matrix.one_mul]
      _ = (S + N)⁻¹ * (G - P)ᵀ + (S + N)ᵀ⁻¹ * (G - P)ᵀ := add_comm _ _
  calc theorem2StrictlyPassiveFeedback G P S N
      = -(S + N)⁻¹ * ((G - P)ᵀ + (2 : ℝ) • Pᵀ) - (S + N)ᵀ⁻¹ * (G - P)ᵀ := by
          rw [theorem2StrictlyPassiveFeedback_def, hGP, Matrix.transpose_add,
            Matrix.transpose_smul]
    _ = -((S + N)⁻¹ * (G - P)ᵀ + (S + N)ᵀ⁻¹ * (G - P)ᵀ) -
          (2 : ℝ) • ((S + N)⁻¹ * Pᵀ) := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.neg_mul, Matrix.neg_mul]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
    _ = -(2 : ℝ) • ((S + N)⁻¹ * (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ)) := by
          rw [← hSterm, Matrix.mul_add, smul_add, neg_smul, neg_smul, sub_eq_add_neg, add_comm]

private lemma closedLoopP_theorem2StrictlyPassiveFeedback [DecidableEq m]
    (G P : Matrix n m ℝ) {S N : Matrix m m ℝ}
    (hS : S.PosDef) (hN : Nᵀ = -N) :
    closedLoopP P S N (theorem2StrictlyPassiveFeedback G P S N) =
      -(G - P) * (S + N)⁻¹ * S := by
  have hD : IsUnit (S + N) := isUnit_add_of_posDef_skewSymm hS hN
  have hmul_Dinv : (S + N) * (S + N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hSsym : Sᵀ = S := hS.isHermitian
  apply Matrix.transpose_injective
  rw [transpose_closedLoopP, theorem2StrictlyPassiveFeedback_eq_two_mul G P hS hN]
  have hprod : (S + N) * (-(2 : ℝ) • ((S + N)⁻¹ * (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ))) =
      -(2 : ℝ) • (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ) := by
    calc (S + N) * (-(2 : ℝ) • ((S + N)⁻¹ * (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ)))
        = -(2 : ℝ) • (((S + N) * (S + N)⁻¹) * (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ)) := by
            rw [Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = -(2 : ℝ) • (Pᵀ + S * (S + N)ᵀ⁻¹ * (G - P)ᵀ) := by
            rw [hmul_Dinv, Matrix.one_mul]
  rw [hprod, smul_smul, show (1 / 2 : ℝ) * (-(2 : ℝ)) = -1 by norm_num, neg_one_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, hSsym, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply]
  ring

private lemma schur_identity_closedLoop [DecidableEq m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) {S N : Matrix m m ℝ}
    (hS : S.PosDef) (hN : Nᵀ = -N) (F : Matrix m n ℝ) :
    let K := (G - P) * (S + N)⁻¹ + closedLoopP P S N F * S⁻¹
    (closedLoopR R G P F - closedLoopP P S N F * S⁻¹ * (closedLoopP P S N F)ᵀ) +
      K * S * Kᵀ = strictPassivitySchurMatrix R G P S N := by
  intro K
  have hD : IsUnit (S + N) := isUnit_add_of_posDef_skewSymm hS hN
  have hDT : IsUnit (S + N)ᵀ := isUnit_transpose_add_of_posDef_skewSymm hS hN
  have hS_unit : IsUnit S := hS.isUnit
  have hSsym : Sᵀ = S := hS.isHermitian
  have hDinv_mul : (S + N)⁻¹ * (S + N) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hDT_mul_DTinv : (S + N)ᵀ * (S + N)ᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDT)
  have hSinv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
  have hS_mul_Sinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
  have hSinv_sym : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSsym]
  let B := G - P
  let D := S + N
  let Ptilde := closedLoopP P S N F
  have hKSK : K * S * Kᵀ =
      B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ + B * D⁻¹ * Ptildeᵀ + Ptilde * Dᵀ⁻¹ * Bᵀ +
        Ptilde * S⁻¹ * Ptildeᵀ := by
    have hKT : Kᵀ = Dᵀ⁻¹ * Bᵀ + S⁻¹ * Ptildeᵀ := by
      dsimp only [K, B, D, Ptilde]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        Matrix.transpose_mul, hSinv_sym]
    have hKS : K * S = B * D⁻¹ * S + Ptilde := by
      calc K * S = B * D⁻¹ * S + Ptilde * (S⁻¹ * S) := by
            dsimp only [K, B, D, Ptilde]
            rw [Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = B * D⁻¹ * S + Ptilde := by rw [hSinv_mul, Matrix.mul_one]
    calc K * S * Kᵀ = (B * D⁻¹ * S + Ptilde) * (Dᵀ⁻¹ * Bᵀ + S⁻¹ * Ptildeᵀ) := by
          rw [hKS, hKT]
      _ = B * D⁻¹ * S * (Dᵀ⁻¹ * Bᵀ) + B * D⁻¹ * (S * S⁻¹) * Ptildeᵀ +
            Ptilde * (Dᵀ⁻¹ * Bᵀ) + Ptilde * (S⁻¹ * Ptildeᵀ) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.mul_assoc, add_assoc]
      _ = B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ + B * D⁻¹ * Ptildeᵀ + Ptilde * Dᵀ⁻¹ * Bᵀ +
            Ptilde * S⁻¹ * Ptildeᵀ := by
          rw [hS_mul_Sinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hcross : B * D⁻¹ * Ptildeᵀ + Ptilde * Dᵀ⁻¹ * Bᵀ =
      B * D⁻¹ * Pᵀ + P * Dᵀ⁻¹ * Bᵀ + (1 / 2 : ℝ) • (B * F + Fᵀ * Bᵀ) := by
    have hP1 : B * D⁻¹ * Ptildeᵀ = B * D⁻¹ * Pᵀ + (1 / 2 : ℝ) • (B * F) := by
      dsimp only [Ptilde]
      rw [transpose_closedLoopP, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_assoc B D⁻¹ D, hDinv_mul, Matrix.mul_one]
    have hP2 : Ptilde * Dᵀ⁻¹ * Bᵀ = P * Dᵀ⁻¹ * Bᵀ + (1 / 2 : ℝ) • (Fᵀ * Bᵀ) := by
      dsimp only [Ptilde]
      rw [closedLoopP_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc Fᵀ Dᵀ Dᵀ⁻¹, hDT_mul_DTinv, Matrix.mul_one]
    rw [hP1, hP2, smul_add]
    abel
  rw [hKSK]
  have hsum_eq :
      (closedLoopR R G P F - Ptilde * S⁻¹ * Ptildeᵀ) +
        (B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ + B * D⁻¹ * Ptildeᵀ + Ptilde * Dᵀ⁻¹ * Bᵀ +
          Ptilde * S⁻¹ * Ptildeᵀ) =
      (closedLoopR R G P F + (B * D⁻¹ * Ptildeᵀ + Ptilde * Dᵀ⁻¹ * Bᵀ)) +
        B * D⁻¹ * S * Dᵀ⁻¹ * Bᵀ := by abel
  rw [hsum_eq, hcross, closedLoopR_def, strictPassivitySchurMatrix_eq_expanded R G P hS hN]
  dsimp only [B, D]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma dotProduct_closedLoopW_schur_decomp [Fintype n] [DecidableEq m]
    (R : Matrix n n ℝ) (G P : Matrix n m ℝ) {S N : Matrix m m ℝ}
    (hS : S.PosDef) (F : Matrix m n ℝ) (x : n → ℝ) (u : m → ℝ) :
    let Ptilde := closedLoopP P S N F
    let z := u + S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)
    Sum.elim x u ⬝ᵥ closedLoopW R G P S N F *ᵥ Sum.elim x u =
      x ⬝ᵥ ((closedLoopR R G P F - Ptilde * S⁻¹ * Ptildeᵀ) *ᵥ x) +
        z ⬝ᵥ (S *ᵥ z) := by
  intro Ptilde z
  have hS_unit : IsUnit S := hS.isUnit
  have hSsym : Sᵀ = S := hS.isHermitian
  have hS_Sinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
  have hSinv_S : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
  have hSinv_sym : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSsym]
  have hzS : z ⬝ᵥ (S *ᵥ z) =
      u ⬝ᵥ (S *ᵥ u) + 2 * (x ⬝ᵥ (Ptilde *ᵥ u)) +
        x ⬝ᵥ ((Ptilde * S⁻¹ * Ptildeᵀ) *ᵥ x) := by
    dsimp only [z]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have h1 : (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ u) = x ⬝ᵥ (Ptilde *ᵥ u) := by
      calc (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ u)
          = ((Ptildeᵀ *ᵥ x) ᵥ* (S⁻¹)ᵀ) ⬝ᵥ (S *ᵥ u) := by rw [Matrix.vecMul_transpose]
        _ = (Ptildeᵀ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (S *ᵥ u)) := by
              rw [hSinv_sym, ← Matrix.dotProduct_mulVec]
        _ = (Ptildeᵀ *ᵥ x) ⬝ᵥ u := by
              rw [Matrix.mulVec_mulVec, hSinv_S, Matrix.one_mulVec]
        _ = (x ᵥ* Ptilde) ⬝ᵥ u := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        _ = x ⬝ᵥ (Ptilde *ᵥ u) := (Matrix.dotProduct_mulVec x Ptilde u).symm
    have h2 : u ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x))) = x ⬝ᵥ (Ptilde *ᵥ u) := by
      calc u ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)))
          = u ⬝ᵥ (Ptildeᵀ *ᵥ x) := by
              rw [Matrix.mulVec_mulVec, hS_Sinv, Matrix.one_mulVec]
        _ = (Ptildeᵀ *ᵥ x) ⬝ᵥ u := dotProduct_comm _ _
        _ = (x ᵥ* Ptilde) ⬝ᵥ u := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        _ = x ⬝ᵥ (Ptilde *ᵥ u) := (Matrix.dotProduct_mulVec x Ptilde u).symm
    have h3 : (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x))) =
        x ⬝ᵥ ((Ptilde * S⁻¹ * Ptildeᵀ) *ᵥ x) := by
      calc (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)))
          = (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) ⬝ᵥ (Ptildeᵀ *ᵥ x) := by
              rw [Matrix.mulVec_mulVec (Ptildeᵀ *ᵥ x) S S⁻¹, hS_Sinv, Matrix.one_mulVec]
        _ = ((Ptildeᵀ *ᵥ x) ᵥ* (S⁻¹)ᵀ) ⬝ᵥ (Ptildeᵀ *ᵥ x) := by
              rw [Matrix.vecMul_transpose]
        _ = (Ptildeᵀ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) := by
              rw [hSinv_sym, ← Matrix.dotProduct_mulVec]
        _ = (x ᵥ* Ptilde) ⬝ᵥ (S⁻¹ *ᵥ (Ptildeᵀ *ᵥ x)) := by
              rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        _ = x ⬝ᵥ ((Ptilde * S⁻¹ * Ptildeᵀ) *ᵥ x) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec]
    rw [h1, h2, h3]
    ring
  rw [closedLoopW_def, dotProduct_phDissipationMatrix_mulVec, Matrix.sub_mulVec, dotProduct_sub,
    hzS]
  dsimp only [Ptilde]
  ring

/-- **Sufficiency of Theorem 3.2**: whenever $S > 0$, $N^\top = -N$, and
`strictPassivitySchurMatrix R G P S N` is positive definite, the explicit feedback
`F := theorem2StrictlyPassiveFeedback G P S N` makes the closed-loop system strictly passive (and
preserves the port-Hamiltonian descriptor structure whenever $E \ge 0$ and $J^\top = -J$). -/
theorem theorem2StrictlyPassiveFeedback_spec [Finite n] [DecidableEq m]
    {R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hS : S.PosDef) (hN : Nᵀ = -N)
    (hSchur : (strictPassivitySchurMatrix R G P S N).PosDef) :
    IsClosedLoopStrictlyPassive R G P S N (theorem2StrictlyPassiveFeedback G P S N) := by
  have := Fintype.ofFinite n
  set F := theorem2StrictlyPassiveFeedback G P S N
  have hS_unit : IsUnit S := hS.isUnit
  have hK0 : (G - P) * (S + N)⁻¹ + closedLoopP P S N F * S⁻¹ = 0 := by
    rw [closedLoopP_theorem2StrictlyPassiveFeedback G P hS hN, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit), Matrix.mul_one,
      Matrix.neg_mul, add_neg_cancel]
  have hSchur_eq :
      closedLoopR R G P F - closedLoopP P S N F * S⁻¹ * (closedLoopP P S N F)ᵀ =
        strictPassivitySchurMatrix R G P S N := by
    have hid := schur_identity_closedLoop R G P hS hN F
    dsimp only at hid
    rw [hK0, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hid
    exact hid
  rw [isClosedLoopStrictlyPassive_iff]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, closedLoopW_def,
      transpose_phDissipationMatrix_eq_self_iff, transpose_closedLoopR_eq_self_iff]
    have hRsym : Rᵀ = R := by
      have hM := hSchur.isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
      have h0 := transpose_strictPassivitySchurMatrix_eq_self_of_transpose_eq
        (R := 0) Matrix.transpose_zero G P S N
      have hsplit : strictPassivitySchurMatrix R G P S N =
          R + strictPassivitySchurMatrix 0 G P S N := by
        ext i j; simp [strictPassivitySchurMatrix_apply, add_assoc]
      rw [hsplit, Matrix.transpose_add, h0] at hM
      exact add_right_cancel hM
    exact ⟨hRsym, hS.isHermitian⟩
  · have hw_decomp : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (_ | _) <;> rfl
    let x : n → ℝ := w ∘ Sum.inl
    let u : m → ℝ := w ∘ Sum.inr
    let z : m → ℝ := u + S⁻¹ *ᵥ ((closedLoopP P S N F)ᵀ *ᵥ x)
    rw [hw_decomp, star_trivial, dotProduct_closedLoopW_schur_decomp R G P hS F x u, hSchur_eq]
    by_cases hx : x = 0
    · have hu : u ≠ 0 := fun hu0 ↦
        hw (hw_decomp.trans (by ext (i | j) <;> simp [x, u, hx, hu0]))
      have hz : z ≠ 0 := by
        dsimp only [z]
        rw [hx, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
        exact hu
      have hpos := hS.dotProduct_mulVec_pos hz
      simp only [star_trivial] at hpos
      have hz_eq : z = u := by
        dsimp only [z]
        rw [hx, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
      rw [hz_eq] at hpos
      have hzero_x : (0 : n → ℝ) ⬝ᵥ (strictPassivitySchurMatrix R G P S N *ᵥ (0 : n → ℝ)) = 0 := by
        simp
      change x ⬝ᵥ (strictPassivitySchurMatrix R G P S N *ᵥ x) + z ⬝ᵥ (S *ᵥ z) > 0
      rw [hx, hzero_x, zero_add, hz_eq]
      exact hpos
    · have hpos1 : 0 < x ⬝ᵥ (strictPassivitySchurMatrix R G P S N *ᵥ x) := by
        simpa only [star_trivial] using hSchur.dotProduct_mulVec_pos hx
      have hnonneg2 : 0 ≤ z ⬝ᵥ (S *ᵥ z) := by
        simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg z
      linarith

/-- **Theorem 3.2**: for $N^\top = -N$, there exists a state feedback matrix `F`
making the closed-loop system strictly passive if and only if $S > 0$ and
`strictPassivitySchurMatrix R G P S N > 0`. -/
theorem theorem2_strictlyPassive_iff [Finite n] [DecidableEq m]
    {R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hN : Nᵀ = -N) :
    (∃ F : Matrix m n ℝ, IsClosedLoopStrictlyPassive R G P S N F) ↔
      S.PosDef ∧ (strictPassivitySchurMatrix R G P S N).PosDef := by
  have := Fintype.ofFinite n
  refine ⟨?_, fun ⟨hS, hSchur⟩ ↦
    ⟨theorem2StrictlyPassiveFeedback G P S N, theorem2StrictlyPassiveFeedback_spec hS hN hSchur⟩⟩
  rintro ⟨F, hsp⟩
  have hS : S.PosDef := hsp.posDef_S
  have hRsym : Rᵀ = R :=
    transpose_closedLoopR_eq_self_iff.mp
      (transpose_left_of_posSemidef_phDissipationMatrix
        (closedLoopW_def R G P S N F ▸ hsp.posSemidef_closedLoopW))
  refine ⟨hS, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_strictPassivitySchurMatrix_eq_self_of_transpose_eq hRsym G P S N
  · simp only [star_trivial]
    let u : m → ℝ := -S⁻¹ *ᵥ ((closedLoopP P S N F)ᵀ *ᵥ x)
    have hne : Sum.elim x u ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    have hpos_W : 0 < Sum.elim x u ⬝ᵥ closedLoopW R G P S N F *ᵥ Sum.elim x u := by
      simpa only [star_trivial] using
        (isClosedLoopStrictlyPassive_iff.mp hsp).dotProduct_mulVec_pos hne
    have hz0 : u + S⁻¹ *ᵥ ((closedLoopP P S N F)ᵀ *ᵥ x) = 0 := by
      dsimp only [u]
      rw [Matrix.neg_mulVec, neg_add_cancel]
    rw [dotProduct_closedLoopW_schur_decomp R G P hS F x u, hz0, Matrix.mulVec_zero,
      dotProduct_zero, add_zero] at hpos_W
    let K := (G - P) * (S + N)⁻¹ + closedLoopP P S N F * S⁻¹
    have hid := schur_identity_closedLoop R G P hS hN F
    dsimp only at hid
    have hK_quad : 0 ≤ x ⬝ᵥ ((K * S * Kᵀ) *ᵥ x) := by
      have hq : x ⬝ᵥ ((K * S * Kᵀ) *ᵥ x) = (Kᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Kᵀ *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      rw [hq]
      simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (Kᵀ *ᵥ x)
    have hsum : x ⬝ᵥ ((closedLoopR R G P F -
          closedLoopP P S N F * S⁻¹ * (closedLoopP P S N F)ᵀ) *ᵥ x) +
        x ⬝ᵥ ((K * S * Kᵀ) *ᵥ x) =
        x ⬝ᵥ (strictPassivitySchurMatrix R G P S N *ᵥ x) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hid]
    linarith

/-- Specialization of `theorem2_strictlyPassive_iff` to an open-loop port-Hamiltonian descriptor
system (`IsPHDescriptorSystem E J R G P S N`). -/
theorem IsPHDescriptorSystem.exists_closedLoopStrictlyPassive_iff [Finite n] [DecidableEq m]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    (∃ F : Matrix m n ℝ, IsClosedLoopStrictlyPassive R G P S N F) ↔
      S.PosDef ∧ (strictPassivitySchurMatrix R G P S N).PosDef :=
  theorem2_strictlyPassive_iff hsys.skewSymm_N

/-! ### 2. Question 2: automatic regularity, index at most one, and stability -/

/-- Any feedback `F` making the closed-loop dissipation matrix strictly passive automatically
preserves the port-Hamiltonian descriptor structure and makes the closed-loop pencil
$s E - (\tilde{J} - \tilde{R})$ regular, of index at most one, and asymptotically stable
(all finite eigenvalues in `openLHP`). -/
theorem IsClosedLoopStrictlyPassive.regular_indexAtMostOne_and_openLHP
    [Fintype n] [DecidableEq n]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {F : Matrix m n ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N)
    (hsp : IsClosedLoopStrictlyPassive R G P S N F) :
    IsClosedLoopPH E J R G P S N F ∧
      IsRegularPencil E (closedLoopJ J G P F - closedLoopR R G P F) ∧
      IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F) ∧
      HasFiniteEigenvaluesInOpenLHP E (closedLoopJ J G P F - closedLoopR R G P F) := by
  have hcl : IsClosedLoopPH E J R G P S N F :=
    hsp.isClosedLoopPH hsys.posSemidef_E hsys.skewSymm_J hsys.skewSymm_N
  have hcl' : IsPHDescriptorSystem E (closedLoopJ J G P F) (closedLoopR R G P F)
      (closedLoopG G S N F) (closedLoopP P S N F) S N :=
    isClosedLoopPH_iff.mp hcl
  set tildeJ := closedLoopJ J G P F
  set tildeR := closedLoopR R G P F
  have htildeR_pd : tildeR.PosDef := hsp.posDef_closedLoopR
  have hE : E.PosSemidef := hcl'.posSemidef_E
  have htildeJ : tildeJᵀ = -tildeJ := hcl'.skewSymm_J
  have hR0 : (tildeR - (1 / 2 : ℝ) • ((0 : Matrix n (Fin 0) ℝ) * (0 : Matrix (Fin 0) n ℝ) +
      (0 : Matrix (Fin 0) n ℝ)ᵀ * (0 : Matrix n (Fin 0) ℝ)ᵀ)).PosSemidef := by
    simpa using htildeR_pd.posSemidef
  have hrank0 : (tildeR - (1 / 2 : ℝ) • ((0 : Matrix n (Fin 0) ℝ) * (0 : Matrix (Fin 0) n ℝ) +
      (0 : Matrix (Fin 0) n ℝ)ᵀ * (0 : Matrix n (Fin 0) ℝ)ᵀ)).rank =
      (Matrix.fromCols tildeR (0 : Matrix n (Fin 0) ℝ)).rank := by
    have h1 : (tildeR - (1 / 2 : ℝ) • ((0 : Matrix n (Fin 0) ℝ) * (0 : Matrix (Fin 0) n ℝ) +
        (0 : Matrix (Fin 0) n ℝ)ᵀ * (0 : Matrix n (Fin 0) ℝ)ᵀ)).rank = Fintype.card n := by
      simpa using Matrix.rank_of_isUnit tildeR htildeR_pd.isUnit
    have h2 : (Matrix.fromCols tildeR (0 : Matrix n (Fin 0) ℝ)).rank = Fintype.card n := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.rank]
        exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)
      · rw [← Matrix.rank_of_isUnit tildeR htildeR_pd.isUnit, Matrix.rank, Matrix.rank,
          range_mulVecLin_fromCols]
        exact Submodule.finrank_mono le_sup_left
    omega
  have hstab0 : ∀ s ∈ imagAxis,
      (Matrix.fromCols (pencilEval E (tildeJ - tildeR) s)
        (toComplexMatrix (0 : Matrix n (Fin 0) ℝ))).rank = Fintype.card n := by
    intro s hs
    have hstar : star s = -s := star_eq_neg_of_mem_imagAxis hs
    have hunit : IsUnit (pencilEval E (tildeJ - tildeR) s) := by
      rw [isUnit_iff_mulVec_injective_field, ← Matrix.coe_mulVecLin,
        injective_iff_map_eq_zero]
      intro z hz
      rw [Matrix.mulVecLin_apply] at hz
      have hquad : (star z ⬝ᵥ (pencilEval E (tildeJ - tildeR) s *ᵥ z)).re = 0 := by
        rw [hz, dotProduct_zero, Complex.zero_re]
      have hexp : pencilEval E (tildeJ - tildeR) s *ᵥ z =
          s • (toComplexMatrix E *ᵥ z) - toComplexMatrix tildeJ *ᵥ z +
            toComplexMatrix tildeR *ᵥ z := by
        simp only [pencilEval_def, toComplexMatrix_sub, Matrix.sub_mulVec, Matrix.smul_mulVec]
        abel
      have hJ_re : (star z ⬝ᵥ (toComplexMatrix tildeJ *ᵥ z)).re = 0 := by
        have hconj : star (star z ⬝ᵥ (toComplexMatrix tildeJ *ᵥ z)) =
            -(star z ⬝ᵥ (toComplexMatrix tildeJ *ᵥ z)) := by
          calc star (star z ⬝ᵥ (toComplexMatrix tildeJ *ᵥ z))
              = star (toComplexMatrix tildeJ *ᵥ z) ⬝ᵥ z := by
                  rw [Matrix.star_dotProduct, star_star]
            _ = (star z ᵥ* (toComplexMatrix tildeJ)ᴴ) ⬝ᵥ z := by rw [Matrix.star_mulVec]
            _ = star z ⬝ᵥ ((toComplexMatrix tildeJ)ᴴ *ᵥ z) :=
                  (Matrix.dotProduct_mulVec (star z) (toComplexMatrix tildeJ)ᴴ z).symm
            _ = -(star z ⬝ᵥ (toComplexMatrix tildeJ *ᵥ z)) := by
                  rw [toComplexMatrix_conjTranspose, htildeJ, toComplexMatrix_neg,
                    Matrix.neg_mulVec, dotProduct_neg]
        have hre := congrArg Complex.re hconj
        simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
        linarith
      have hE_psd : (toComplexMatrix E).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
        · rw [Matrix.IsHermitian, toComplexMatrix_conjTranspose, show Eᵀ = E from hE.isHermitian]
        · rw [Complex.le_def]
          have hre_w : (star w ⬝ᵥ (toComplexMatrix E *ᵥ w)).re =
              (fun i ↦ (w i).re) ⬝ᵥ (E *ᵥ fun i ↦ (w i).re) +
              (fun i ↦ (w i).im) ⬝ᵥ (E *ᵥ fun i ↦ (w i).im) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, toComplexMatrix_apply,
              Complex.re_sum, Finset.mul_sum, RCLike.star_def, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          have him_w : (star w ⬝ᵥ (toComplexMatrix E *ᵥ w)).im = 0 := by
            have hconj : star (star w ⬝ᵥ (toComplexMatrix E *ᵥ w)) =
                star w ⬝ᵥ (toComplexMatrix E *ᵥ w) := by
              calc star (star w ⬝ᵥ (toComplexMatrix E *ᵥ w))
                  = star (toComplexMatrix E *ᵥ w) ⬝ᵥ w := by
                      rw [Matrix.star_dotProduct, star_star]
                _ = (star w ᵥ* (toComplexMatrix E)ᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
                _ = star w ⬝ᵥ ((toComplexMatrix E)ᴴ *ᵥ w) :=
                      (Matrix.dotProduct_mulVec (star w) (toComplexMatrix E)ᴴ w).symm
                _ = star w ⬝ᵥ (toComplexMatrix E *ᵥ w) := by
                      rw [toComplexMatrix_conjTranspose, show Eᵀ = E from hE.isHermitian]
            have him0 := congrArg Complex.im hconj
            simp only [RCLike.star_def, Complex.conj_im] at him0
            linarith
          refine ⟨?_, by simp [him_w]⟩
          rw [Complex.zero_re, hre_w]
          have h1 := hE.dotProduct_mulVec_nonneg (fun i ↦ (w i).re)
          have h2 := hE.dotProduct_mulVec_nonneg (fun i ↦ (w i).im)
          simp only [star_trivial] at h1 h2
          linarith
      have hEs : (s * (star z ⬝ᵥ (toComplexMatrix E *ᵥ z))).re = 0 := by
        have hEim : (star z ⬝ᵥ (toComplexMatrix E *ᵥ z)).im = 0 :=
          (Complex.le_def.mp (hE_psd.dotProduct_mulVec_nonneg z)).2.symm
        simp [Complex.mul_re, mem_imagAxis_iff.mp hs, hEim]
      rw [hexp, dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
        hJ_re, sub_zero, smul_eq_mul, hEs, zero_add] at hquad
      by_contra hzne
      have hre_pos : 0 < (star z ⬝ᵥ (toComplexMatrix tildeR *ᵥ z)).re := by
        have hre_w : (star z ⬝ᵥ (toComplexMatrix tildeR *ᵥ z)).re =
            (fun i ↦ (z i).re) ⬝ᵥ (tildeR *ᵥ fun i ↦ (z i).re) +
            (fun i ↦ (z i).im) ⬝ᵥ (tildeR *ᵥ fun i ↦ (z i).im) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, toComplexMatrix_apply,
            Complex.re_sum, Finset.mul_sum, RCLike.star_def, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hre_w]
        by_cases hre0 : (fun i ↦ (z i).re) = 0
        · have him0 : (fun i ↦ (z i).im) ≠ 0 := fun him ↦
            hzne (funext fun i ↦ Complex.ext (congrFun hre0 i) (congrFun him i))
          have hp := htildeR_pd.dotProduct_mulVec_pos him0
          simp only [star_trivial] at hp
          rw [hre0]; simpa using hp
        · have hp := htildeR_pd.dotProduct_mulVec_pos hre0
          have hnn := htildeR_pd.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
          simp only [star_trivial] at hp hnn
          linarith
      linarith
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank]
      exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ)
    · rw [← Matrix.rank_of_isUnit _ hunit, Matrix.rank, Matrix.rank, range_mulVecLin_fromCols]
      exact Submodule.finrank_mono le_sup_left
  have hlhp0 : HasFiniteEigenvaluesInOpenLHP E
      (tildeJ - tildeR + (0 : Matrix n (Fin 0) ℝ) * (0 : Matrix (Fin 0) n ℝ)) :=
    lemma2_finiteEigenvalues_in_openLHP hE htildeR_pd.posSemidef htildeJ hstab0 hR0 hrank0
  have hind0 : (Matrix.fromCols E
      (Matrix.fromCols ((tildeJ - tildeR) * rightNullBasis E)
        (0 : Matrix n (Fin 0) ℝ))).rank = Fintype.card n := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank]
      exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)
    · have hker_bot : LinearMap.ker
          (Matrix.fromCols E
            (Matrix.fromCols ((tildeJ - tildeR) * rightNullBasis E)
              (0 : Matrix n (Fin 0) ℝ)))ᵀ.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.transpose_fromCols,
          Matrix.fromRows_mulVec] at hw
        have hETw : Eᵀ *ᵥ w = 0 := by simpa using congrArg (· ∘ Sum.inl) hw
        have hAKw : ((tildeJ - tildeR) * rightNullBasis E)ᵀ *ᵥ w = 0 := by
          have hr := congrArg (· ∘ Sum.inr) hw
          rw [Matrix.transpose_fromCols, Matrix.fromRows_mulVec] at hr
          simpa using congrArg (· ∘ Sum.inl) hr
        have hEw : E *ᵥ w = 0 := by rwa [← (show Eᵀ = E from hE.isHermitian)]
        obtain ⟨c, hc⟩ := (range_rightNullBasis E).symm ▸ (LinearMap.mem_ker.mpr hEw)
        rw [Matrix.mulVecLin_apply] at hc
        have hw_quad : w ⬝ᵥ ((tildeJ - tildeR) *ᵥ w) = 0 := by
          calc w ⬝ᵥ ((tildeJ - tildeR) *ᵥ w)
              = w ⬝ᵥ (((tildeJ - tildeR) * rightNullBasis E) *ᵥ c) := by
                  rw [← hc, Matrix.mulVec_mulVec]
            _ = (w ᵥ* ((tildeJ - tildeR) * rightNullBasis E)) ⬝ᵥ c :=
                  Matrix.dotProduct_mulVec _ _ _
            _ = (((tildeJ - tildeR) * rightNullBasis E)ᵀ *ᵥ w) ⬝ᵥ c := by
                  rw [← Matrix.mulVec_transpose]
            _ = 0 := by rw [hAKw, zero_dotProduct]
        have hJw : w ⬝ᵥ (tildeJ *ᵥ w) = 0 := by
          have h : w ⬝ᵥ (tildeJ *ᵥ w) = -(w ⬝ᵥ (tildeJ *ᵥ w)) := by
            calc w ⬝ᵥ (tildeJ *ᵥ w) = (tildeJ *ᵥ w) ⬝ᵥ w := dotProduct_comm _ _
              _ = (w ᵥ* tildeJᵀ) ⬝ᵥ w := by rw [← Matrix.vecMul_transpose]
              _ = w ⬝ᵥ (tildeJᵀ *ᵥ w) := (Matrix.dotProduct_mulVec w tildeJᵀ w).symm
              _ = -(w ⬝ᵥ (tildeJ *ᵥ w)) := by rw [htildeJ, Matrix.neg_mulVec, dotProduct_neg]
          linarith
        rw [Matrix.sub_mulVec, dotProduct_sub, hJw, zero_sub, neg_eq_zero] at hw_quad
        by_contra hwne
        have hp := htildeR_pd.dotProduct_mulVec_pos hwne
        simp only [star_trivial] at hp
        linarith
      have hfin := LinearMap.finrank_range_add_finrank_ker
        (Matrix.fromCols E
          (Matrix.fromCols ((tildeJ - tildeR) * rightNullBasis E)
            (0 : Matrix n (Fin 0) ℝ)))ᵀ.mulVecLin
      change (Matrix.fromCols E
          (Matrix.fromCols ((tildeJ - tildeR) * rightNullBasis E)
            (0 : Matrix n (Fin 0) ℝ)))ᵀ.rank +
        Module.finrank ℝ (LinearMap.ker _) = Module.finrank ℝ (n → ℝ) at hfin
      rw [Matrix.rank_transpose, hker_bot, finrank_bot, add_zero,
        Module.finrank_fintype_fun_eq_card] at hfin
      omega
  have hreg_idx0 :=
    lemma3_regular_and_indexAtMostOne hE htildeR_pd.posSemidef htildeJ hind0 hR0 hrank0
  rw [Matrix.zero_mul, add_zero] at hlhp0 hreg_idx0
  exact ⟨hcl, hreg_idx0.1, hreg_idx0.2, hlhp0⟩

/-- **Question 2**: for a linear port-Hamiltonian descriptor system
`(E, J, R, G, P, S, N)`, there exists a state feedback matrix `F` such that the closed-loop system
is port-Hamiltonian, regular, of index at most one, and strictly passive if and only if $S > 0$ and
`strictPassivitySchurMatrix R G P S N > 0`. -/
theorem question2_regular_indexAtMostOne_strictlyPassive_iff
    [Fintype n] [DecidableEq n] [DecidableEq m]
    {E J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hsys : IsPHDescriptorSystem E J R G P S N) :
    (∃ F : Matrix m n ℝ,
      IsClosedLoopPH E J R G P S N F ∧
        IsRegularPencil E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        IsClosedLoopStrictlyPassive R G P S N F) ↔
      S.PosDef ∧ (strictPassivitySchurMatrix R G P S N).PosDef := by
  refine ⟨fun ⟨F, _, _, _, hsp⟩ ↦ hsys.exists_closedLoopStrictlyPassive_iff.mp ⟨F, hsp⟩,
    fun ⟨hS, hSchur⟩ ↦ ?_⟩
  let F := theorem2StrictlyPassiveFeedback G P S N
  have hsp : IsClosedLoopStrictlyPassive R G P S N F :=
    theorem2StrictlyPassiveFeedback_spec hS hsys.skewSymm_N hSchur
  obtain ⟨hcl, hreg, hidx, _⟩ := hsp.regular_indexAtMostOne_and_openLHP hsys
  exact ⟨F, hcl, hreg, hidx, hsp⟩

end Theorem2

/-! ### 3. Non-degenerate singular descriptor witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

private lemma witness_E_rank_eq_one :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let u : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let v : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hfac : E = u * v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, u, v]
  have hle : E.rank ≤ 1 := by
    rw [hfac]
    refine (Matrix.rank_mul_le_right u v).trans ?_
    rw [Matrix.rank]
    exact (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_fintype_fun_eq_card])
  have hge : 1 ≤ E.rank := by
    by_contra hlt
    have h0 : E.rank = 0 := by omega
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have hc := congrFun (LinearMap.congr_fun h0 ![1, 0]) 0
    simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc
  exact le_antisymm hle hge

/-- Concrete `2 × 2` singular index-2 port-Hamiltonian descriptor system with $S = 0$ (hence
admitting no strictly passive feedback) that becomes regular, of index at most one, and
asymptotically stable under structure-preserving state feedback (`theorem1_stabilization_iff`),
whereas setting $G = 0$ violates `\eqref{con1-2}` and prevents index reduction. -/
theorem exists_singular_indexTwo_phDescriptorSystem_stabilizable_and_sharp :
    ∃ (E J R : Matrix (Fin 2) (Fin 2) ℝ) (G P : Matrix (Fin 2) (Fin 1) ℝ)
      (S N : Matrix (Fin 1) (Fin 1) ℝ) (F : Matrix (Fin 1) (Fin 2) ℝ),
      E ≠ 0 ∧ E.det = 0 ∧ J ≠ 0 ∧
        IsPHDescriptorSystem E J R G P S N ∧
        ¬ IsIndexAtMostOne E (J - R) ∧
        (¬ ∃ F₀ : Matrix (Fin 1) (Fin 2) ℝ, IsClosedLoopStrictlyPassive R G P S N F₀) ∧
        IsClosedLoopPH E J R G P S N F ∧
        IsRegularPencil E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        HasFiniteEigenvaluesInOpenLHP E (closedLoopJ J G P F - closedLoopR R G P F) ∧
        (¬ ∃ F₀ : Matrix (Fin 1) (Fin 2) ℝ,
          IsIndexAtMostOne E
            (closedLoopJ J 0 P F₀ - closedLoopR R 0 P F₀)) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := 0
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let P : Matrix (Fin 2) (Fin 1) ℝ := 0
  let S : Matrix (Fin 1) (Fin 1) ℝ := 0
  let N : Matrix (Fin 1) (Fin 1) ℝ := 0
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -1]]
  have hE_ne : E ≠ 0 := fun h ↦ by simpa [E] using congrFun (congrFun h 0) 0
  have hE_det : E.det = 0 := by simp [E, Matrix.det_fin_two]
  have hJ_ne : J ≠ 0 := fun h ↦ by simpa [J] using congrFun (congrFun h 0) 1
  have hE_psd : E.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    · have hx : x ⬝ᵥ E *ᵥ x = x 0 * x 0 := by
        simp [E, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [star_trivial, hx]
      exact mul_self_nonneg (x 0)
  have hJ_skew : Jᵀ = -J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hN_skew : Nᵀ = -N := by simp [N]
  have hW_psd : (phDissipationMatrix R P S).PosSemidef := by
    have hW0 : phDissipationMatrix R P S = 0 := by
      ext (i | i) (j | j) <;> simp [R, P, S]
    rw [hW0]
    exact Matrix.PosSemidef.zero
  have hsys : IsPHDescriptorSystem E J R G P S N :=
    isPHDescriptorSystem_iff_blocks.mpr ⟨hE_psd, hJ_skew, hN_skew, hW_psd⟩
  have hopen_not_idx : ¬ IsIndexAtMostOne E (J - R) := by
    intro hidx
    obtain ⟨_, hdeg⟩ := isIndexAtMostOne_iff_natDegree_det.mp hidx
    have hpoly : (pencilPoly E (J - R)).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [E, J, R, pencilPoly_apply]
    rw [hpoly, Polynomial.natDegree_one, witness_E_rank_eq_one] at hdeg
    omega
  have hnot_sp : ¬ ∃ F₀ : Matrix (Fin 1) (Fin 2) ℝ, IsClosedLoopStrictlyPassive R G P S N F₀ := by
    rintro ⟨F₀, hsp⟩
    have hS_pd : S.PosDef := hsp.posDef_S
    have hpos := hS_pd.dotProduct_mulVec_pos (x := ![1]) (by simp)
    simp [S] at hpos
  have hclR_eq : closedLoopR R G P F = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [closedLoopR_apply, Matrix.mul_apply, R, G, P, F]
  have hcl : IsClosedLoopPH E J R G P S N F := by
    rw [isClosedLoopPH_iff_posSemidef_closedLoopW hsys]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, closedLoopW_def,
        transpose_phDissipationMatrix_eq_self_iff, transpose_closedLoopR_eq_self_iff]
      exact ⟨hsys.transpose_R, hsys.transpose_S⟩
    · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hz, star_trivial, closedLoopW_def, dotProduct_phDissipationMatrix_mulVec, hclR_eq]
      have hP_cl : closedLoopP P S N F = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [closedLoopP_apply, P, S, N, F]
      rw [hP_cl]
      have hq : (z ∘ Sum.inl) ⬝ᵥ (Matrix.of ![![0, 0], ![0, 1]] *ᵥ (z ∘ Sum.inl)) =
          z (Sum.inl 1) * z (Sum.inl 1) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hq]
      simp only [S, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
      exact mul_self_nonneg _
  have hcl_poly :
      (pencilPoly E (closedLoopJ J G P F - closedLoopR R G P F)).det =
        Polynomial.X + 1 := by
    rw [closedLoopJ_sub_closedLoopR, Matrix.det_fin_two]
    simp [E, J, R, G, P, F, pencilPoly_apply]
  have hcl_reg : IsRegularPencil E (closedLoopJ J G P F - closedLoopR R G P F) := by
    rw [isRegularPencil_iff, hcl_poly]
    intro h0
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0
    simp at hc
  have hcl_idx : IsIndexAtMostOne E (closedLoopJ J G P F - closedLoopR R G P F) := by
    rw [isIndexAtMostOne_iff_natDegree_det]
    refine ⟨hcl_reg, ?_⟩
    rw [hcl_poly, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    exact witness_E_rank_eq_one.symm
  have hcl_lhp :
      HasFiniteEigenvaluesInOpenLHP E (closedLoopJ J G P F - closedLoopR R G P F) := by
    intro s hs
    rw [isFiniteEigenvalue_iff_det_eq_zero, det_pencilEval, hcl_poly, map_add,
      Polynomial.aeval_X, map_one, add_eq_zero_iff_eq_neg] at hs
    rw [mem_openLHP_iff, hs]
    norm_num
  have hsharp : ¬ ∃ F₀ : Matrix (Fin 1) (Fin 2) ℝ,
      IsIndexAtMostOne E (closedLoopJ J 0 P F₀ - closedLoopR R 0 P F₀) := by
    rintro ⟨F₀, hidx⟩
    have hzero : closedLoopJ J 0 P F₀ - closedLoopR R 0 P F₀ = J - R := by
      rw [closedLoopJ_sub_closedLoopR]
      simp [P]
    rw [hzero] at hidx
    exact hopen_not_idx hidx
  exact ⟨E, J, R, G, P, S, N, F, hE_ne, hE_det, hJ_ne, hsys, hopen_not_idx, hnot_sp,
    hcl, hcl_reg, hcl_idx, hcl_lhp, hsharp⟩

end WitnessesAndSharpness

end Papers.arxiv_2406_08994
