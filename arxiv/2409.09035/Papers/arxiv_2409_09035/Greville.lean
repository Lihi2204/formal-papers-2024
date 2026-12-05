module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.MainResultCore

/-!
# Greville's Reverse Order Law and Riccati Equivalence

Formalizes the Greville–Riccati equivalence for the Moore–Penrose reverse order law
`(A * B).pinv = B.pinv * A.pinv` used in Section 2 (`notation.tex`) and Section 6
(`order_law.tex`) of Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*
(`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Greville implications**: `greville_of_pinv_mul_eq_pinv_mul_pinv` and `riccati_of_greville`.
2. **Riccati and Greville equivalences** (`\label{eq:greville}`, `\label{thm:rev_and_riccati}`):
   `pinv_mul_eq_pinv_mul_pinv_iff_riccati` and `pinv_mul_eq_pinv_mul_pinv_iff_greville`.
3. **Concrete witnesses**: `reverseOrder_witness_pos` and `reverseOrder_witness_neg`.

## Source correspondence

- `notation.tex` and `order_law.tex`:
  - Greville reverse-order condition: `greville_of_pinv_mul_eq_pinv_mul_pinv`,
    `riccati_of_greville`, `pinv_mul_eq_pinv_mul_pinv_iff_greville`.
  - `\label{thm:rev_and_riccati}` (`order_law.tex:34-44`): `pinv_mul_eq_pinv_mul_pinv_iff_riccati`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Greville Conditions -/

section Greville

variable {𝕜 m k n : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [Fintype n]

private lemma pinv_mul_commute_mul_conjTranspose_of_pinv_mul
    {A : Matrix m k 𝕜} {B : Matrix k n 𝕜} (h : (A * B).pinv = B.pinv * A.pinv) :
    (A.pinv * A) * (B * Bᴴ) = (B * Bᴴ) * (A.pinv * A) := by
  classical
  let P : Matrix k k 𝕜 := A.pinv * A
  let Q : Matrix k k 𝕜 := B * B.pinv
  have hPH : P.IsHermitian := isHermitian_pinv_mul A
  have hQH : Q.IsHermitian := isHermitian_mul_pinv B
  have hPP : P * P = P :=
    (isReflexiveInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right.eq
  have hXW_H : (B.pinv * P * B).IsHermitian := by
    have heq : B.pinv * P * B = (A * B).pinv * (A * B) := by
      rw [h]; simp only [P, Matrix.mul_assoc]
    rw [heq]; exact isHermitian_pinv_mul (A * B)
  have hW_inner : A * Q * P * B = A * B := by
    have heq := mul_pinv_mul_self (A * B)
    rw [h] at heq; simpa only [Q, P, Matrix.mul_assoc] using heq
  have hPB : P * B = P * Q * P * B := by
    simpa only [P, Q, Matrix.mul_assoc] using (congrArg (A.pinv * ·) hW_inner).symm
  have hQP_B : (1 - Q) * (P * B) = 0 := by
    have hsq : ((1 - Q) * (P * B))ᴴ * ((1 - Q) * (P * B)) = 0 := by
      have h1Q_H : (1 - Q).IsHermitian := isHermitian_one_sub_mul_pinv B
      have h1Q_I : (1 - Q) * (1 - Q) = 1 - Q := (isIdempotentElem_one_sub_mul_pinv B).eq
      calc ((1 - Q) * (P * B))ᴴ * ((1 - Q) * (P * B))
          = (P * B)ᴴ * ((1 - Q)ᴴ * (1 - Q)) * (P * B) := by
              rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Bᴴ * Pᴴ * (1 - Q) * (P * B) := by
              rw [h1Q_H.eq, h1Q_I, conjTranspose_mul, Matrix.mul_assoc]
        _ = Bᴴ * (P * B) - Bᴴ * (P * Q * P * B) := by
              rw [hPH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P P B, hPP]
        _ = 0 := by
              conv_lhs => rw [hPB]
              simp only [Matrix.mul_assoc, sub_self]
    exact conjTranspose_mul_self_eq_zero.mp hsq
  have hQPB : P * B = Q * P * B := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hQP_B
    simpa only [Matrix.mul_assoc] using hQP_B
  have hPBB : P * (B * Bᴴ) = Q * P * (B * Bᴴ) := by
    calc P * (B * Bᴴ) = (P * B) * Bᴴ := (Matrix.mul_assoc P B Bᴴ).symm
      _ = (Q * P * B) * Bᴴ := by rw [hQPB]
      _ = Q * P * (B * Bᴴ) := by simp only [Matrix.mul_assoc]
  have hcomm_QP : P * Q = Q * P := by
    have hPQ_Q : P * Q = Q * P * Q := by
      calc P * Q = (P * B) * B.pinv := by simp only [Q, Matrix.mul_assoc]
        _ = (Q * P * B) * B.pinv := by rw [hQPB]
        _ = Q * P * Q := by simp only [Q, Matrix.mul_assoc]
    have hQP_Q : Q * P = Q * P * Q := by
      simpa only [conjTranspose_mul, hPH.eq, hQH.eq, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose hPQ_Q
    exact hPQ_Q.trans hQP_Q.symm
  have hQBB : Q * P * (B * Bᴴ) = (B * Bᴴ) * P * Q := by
    have hBpinv : B.pinvᴴ * Bᴴ = Q := by
      calc B.pinvᴴ * Bᴴ = (B * B.pinv)ᴴ := (conjTranspose_mul B B.pinv).symm
        _ = Q := hQH.eq
    calc Q * P * (B * Bᴴ) = B * (B.pinv * P * B) * Bᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = B * (B.pinv * P * B)ᴴ * Bᴴ := by rw [hXW_H.eq]
      _ = B * Bᴴ * Pᴴ * B.pinvᴴ * Bᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = B * Bᴴ * P * (B.pinvᴴ * Bᴴ) := by
          rw [hPH.eq]; simp only [Matrix.mul_assoc]
      _ = (B * Bᴴ) * P * Q := by rw [hBpinv]
  have hBQ : (B * Bᴴ) * Q = B * Bᴴ := by
    calc (B * Bᴴ) * Q = B * (Bᴴ * B * B.pinv) := by simp only [Q, Matrix.mul_assoc]
      _ = B * Bᴴ := by
          rw [(isMoorePenroseInverse_pinv B).isLeastSquaresInverse.conjTranspose_mul_self_mul]
  calc P * (B * Bᴴ) = Q * P * (B * Bᴴ) := hPBB
    _ = (B * Bᴴ) * P * Q := hQBB
    _ = (B * Bᴴ) * (P * Q) := Matrix.mul_assoc _ _ _
    _ = (B * Bᴴ) * (Q * P) := by rw [hcomm_QP]
    _ = ((B * Bᴴ) * Q) * P := (Matrix.mul_assoc _ _ _).symm
    _ = (B * Bᴴ) * P := by rw [hBQ]

/-- If `(A * B).pinv = B.pinv * A.pinv`, then Greville's condition
`A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv = B * Bᴴ * Aᴴ * A` holds. -/
theorem greville_of_pinv_mul_eq_pinv_mul_pinv {A : Matrix m k 𝕜} {B : Matrix k n 𝕜}
    (h : (A * B).pinv = B.pinv * A.pinv) :
    A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv = B * Bᴴ * Aᴴ * A := by
  classical
  have hPBB := pinv_mul_commute_mul_conjTranspose_of_pinv_mul h
  have hct : (Bᴴ * Aᴴ).pinv = Aᴴ.pinv * Bᴴ.pinv := by
    rw [← conjTranspose_mul, pinv_conjTranspose, h, conjTranspose_mul, pinv_conjTranspose,
      pinv_conjTranspose]
  have hQAA' := pinv_mul_commute_mul_conjTranspose_of_pinv_mul hct
  have hQAA : (B * B.pinv) * (Aᴴ * A) = (Aᴴ * A) * (B * B.pinv) := by
    have h1 : Bᴴ.pinv * Bᴴ = B * B.pinv := by
      calc Bᴴ.pinv * Bᴴ = B.pinvᴴ * Bᴴ := by rw [pinv_conjTranspose]
        _ = (B * B.pinv)ᴴ := (conjTranspose_mul B B.pinv).symm
        _ = B * B.pinv := (isHermitian_mul_pinv B).eq
    simpa only [h1, conjTranspose_conjTranspose] using hQAA'
  have hPAA : (A.pinv * A) * (Aᴴ * A) = Aᴴ * A := by
    have h1 : A.pinv * A * Aᴴ = Aᴴ := by
      calc A.pinv * A * Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
        _ = (A * (A.pinv * A))ᴴ := (conjTranspose_mul _ _).symm
        _ = (A * A.pinv * A)ᴴ := by rw [Matrix.mul_assoc]
        _ = Aᴴ := by rw [mul_pinv_mul_self]
    calc (A.pinv * A) * (Aᴴ * A) = (A.pinv * A * Aᴴ) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [h1]
  have hBBQ : (B * Bᴴ) * (B * B.pinv) = B * Bᴴ := by
    calc (B * Bᴴ) * (B * B.pinv) = B * (Bᴴ * B * B.pinv) := by simp only [Matrix.mul_assoc]
      _ = B * Bᴴ := by
          rw [(isMoorePenroseInverse_pinv B).isLeastSquaresInverse.conjTranspose_mul_self_mul]
  calc A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv
      = ((A.pinv * A) * (B * Bᴴ)) * (Aᴴ * A) * (B * B.pinv) := by simp only [Matrix.mul_assoc]
    _ = ((B * Bᴴ) * (A.pinv * A)) * (Aᴴ * A) * (B * B.pinv) := by rw [hPBB]
    _ = (B * Bᴴ) * ((A.pinv * A) * (Aᴴ * A)) * (B * B.pinv) := by simp only [Matrix.mul_assoc]
    _ = (B * Bᴴ) * ((Aᴴ * A) * (B * B.pinv)) := by rw [hPAA, Matrix.mul_assoc]
    _ = (B * Bᴴ) * ((B * B.pinv) * (Aᴴ * A)) := by rw [hQAA]
    _ = ((B * Bᴴ) * (B * B.pinv)) * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
    _ = B * Bᴴ * Aᴴ * A := by rw [hBBQ]; simp only [Matrix.mul_assoc]

/-- Greville's condition implies the Riccati equation for `W = A * B` and
`X = B.pinv * A.pinv`. -/
theorem riccati_of_greville {A : Matrix m k 𝕜} {B : Matrix k n 𝕜}
    (h : A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv = B * Bᴴ * Aᴴ * A) :
    (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ := by
  have h1 : B.pinv * (B * Bᴴ) = Bᴴ := by
    calc B.pinv * (B * Bᴴ) = (B.pinv * B) * Bᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (B.pinv * B)ᴴ * Bᴴ := by rw [(isHermitian_pinv_mul B).eq]
      _ = (B * (B.pinv * B))ᴴ := (conjTranspose_mul _ _).symm
      _ = (B * B.pinv * B)ᴴ := by rw [Matrix.mul_assoc]
      _ = Bᴴ := by rw [mul_pinv_mul_self]
  have h2 : Aᴴ * A * A.pinv = Aᴴ :=
    (isMoorePenroseInverse_pinv A).isLeastSquaresInverse.conjTranspose_mul_self_mul
  calc (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv)
      = B.pinv * (A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv) * A.pinv := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = B.pinv * (B * Bᴴ * Aᴴ * A) * A.pinv := by rw [h]
    _ = (B.pinv * (B * Bᴴ)) * (Aᴴ * A * A.pinv) := by simp only [Matrix.mul_assoc]
    _ = Bᴴ * Aᴴ := by rw [h1, h2]
    _ = (A * B)ᴴ := (conjTranspose_mul A B).symm

end Greville

/-! ### 2. Reverse Order Law Equivalence via the Riccati Equation -/

section ReverseOrderRiccati

private lemma mul_pinv_mul_eq_neg_eig_zero {𝕜 : Type*} [RCLike 𝕜] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin n) 𝕜) (v : Fin m → 𝕜)
    (hv : (A * B * (B.pinv * A.pinv)) *ᵥ v = -v) : v = 0 := by
  let P : Matrix (Fin k) (Fin k) 𝕜 := A.pinv * A
  let Q : Matrix (Fin k) (Fin k) 𝕜 := B * B.pinv
  let w : Fin k → 𝕜 := A.pinv *ᵥ v
  have hPH : P.IsHermitian := isHermitian_pinv_mul A
  have hQH : Q.IsHermitian := isHermitian_mul_pinv B
  have hPI : P * P = P :=
    (isReflexiveInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right.eq
  have hQI : Q * Q = Q :=
    (isReflexiveInverse_pinv B).isInnerInverse.isIdempotentElem_mul_left.eq
  have hAQw : A *ᵥ (Q *ᵥ w) = -v := by
    simpa only [Q, w, mulVec_mulVec, Matrix.mul_assoc] using hv
  have hPQw : P *ᵥ (Q *ᵥ w) = -w := by
    have hmul := congrArg (A.pinv *ᵥ ·) hAQw
    simpa only [P, w, mulVec_mulVec, mulVec_neg, Matrix.mul_assoc] using hmul
  have hneg : star (P *ᵥ (Q *ᵥ w)) ⬝ᵥ (P *ᵥ (Q *ᵥ w)) =
      -(star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)) := by
    calc star (P *ᵥ (Q *ᵥ w)) ⬝ᵥ (P *ᵥ (Q *ᵥ w))
        = (star (Q *ᵥ w) ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ (Q *ᵥ w)) := by simp [star_mulVec]
      _ = star (Q *ᵥ w) ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ (Q *ᵥ w))) := (dotProduct_mulVec _ _ _).symm
      _ = star (Q *ᵥ w) ⬝ᵥ ((P * P) *ᵥ (Q *ᵥ w)) := by
            rw [hPH.eq, mulVec_mulVec (Q *ᵥ w) P P]
      _ = star (Q *ᵥ w) ⬝ᵥ (P *ᵥ (Q *ᵥ w)) := by rw [hPI]
      _ = star (Q *ᵥ w) ⬝ᵥ (-w) := by rw [hPQw]
      _ = -(star (Q *ᵥ w) ⬝ᵥ w) := dotProduct_neg _ _
      _ = -(star w ⬝ᵥ (Qᴴ *ᵥ w)) := by simp [star_mulVec, dotProduct_mulVec]
      _ = -(star w ⬝ᵥ ((Q * Q) *ᵥ w)) := by rw [hQH.eq, hQI]
      _ = -((star w ᵥ* Qᴴ) ⬝ᵥ (Q *ᵥ w)) := by rw [← mulVec_mulVec, dotProduct_mulVec, hQH.eq]
      _ = -(star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)) := by simp [star_mulVec]
  have hp1 : (0 : 𝕜) ≤ star (P *ᵥ (Q *ᵥ w)) ⬝ᵥ (P *ᵥ (Q *ᵥ w)) := dotProduct_star_self_nonneg _
  have hp2 : (0 : 𝕜) ≤ star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) := dotProduct_star_self_nonneg _
  have hle : star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) ≤ (0 : 𝕜) := by
    rw [hneg] at hp1
    exact neg_nonneg.mp hp1
  have hQ0 : Q *ᵥ w = 0 := dotProduct_star_self_eq_zero.mp (le_antisymm hle hp2)
  have hvneg : -v = 0 := by rw [← hAQw, hQ0, mulVec_zero]
  exact neg_eq_zero.mp hvneg

private lemma svd_core_diag_of_pinv_mul_riccati {𝕜 : Type*} [RCLike 𝕜] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin n) 𝕜)
    {D : UnitarySVD 𝕜 m n} (hSVD : D.IsUnitarySVD (A * B))
    {M : Matrix (Fin m) (Fin m) 𝕜} {Y : Matrix (Fin n) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D (A * B) M)
    (hX_eq : B.pinv * A.pinv = D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
      (1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv)) :
    D.V * D.pinvSigmaMatrix * M * D.Uᴴ = (A * B).pinv := by
  let W : Matrix (Fin m) (Fin n) 𝕜 := A * B
  let X : Matrix (Fin n) (Fin m) 𝕜 := B.pinv * A.pinv
  have hWX_eq : W * X = D.U * M * D.Uᴴ := by
    have hZ0 : W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) = 0 := by
      calc W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv))
          = (W * (1 - W.pinv * W)) * Y * (1 - W * W.pinv) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [mul_one_sub_pinv_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hSM : D.sigmaMatrix * D.pinvSigmaMatrix * M = M := by
      rw [hSVD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
      ext i j; rw [Matrix.diagonal_mul]
      by_cases hi : i.1 < (A * B).rank
      · simp [hi]
      · simp [hM.1 i j (Or.inl (not_lt.mp hi))]
    calc W * X = (A * B) * (B.pinv * A.pinv) := rfl
      _ = (A * B) * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) +
            W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) := by rw [hX_eq, Matrix.mul_add]
      _ = (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) := by
            rw [hZ0, add_zero, hSVD.eq_eval, UnitarySVD.eval_def]
      _ = D.U * (D.sigmaMatrix * (D.Vᴴ * D.V) * D.pinvSigmaMatrix * M) * D.Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.pinvSigmaMatrix * M) * D.Uᴴ := by
            rw [hSVD.conjTranspose_mul_right, Matrix.mul_one, Matrix.mul_assoc]
      _ = D.U * M * D.Uᴴ := by rw [hSM]
  have hM_diag : M = diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0 := by
    ext j i; rw [diagonal_apply]
    by_cases hi : i.1 < W.rank
    · let u : Fin m → 𝕜 := Pi.single i 1 - M *ᵥ Pi.single i 1
      let v : Fin m → 𝕜 := D.U *ᵥ u
      have hMu : M *ᵥ u = -u := by
        calc M *ᵥ u = M *ᵥ Pi.single i 1 - (M * M) *ᵥ Pi.single i 1 := by
              rw [mulVec_sub, mulVec_mulVec]
          _ = M *ᵥ Pi.single i 1 - Pi.single i 1 := by
              rw [hM.2.2, diagonal_mulVec_single, ite_eq_left hi, mul_one]
          _ = -u := by simp [u]
      have hWXv : (W * X) *ᵥ v = -v := by
        calc (W * X) *ᵥ v = D.U *ᵥ (M *ᵥ ((D.Uᴴ * D.U) *ᵥ u)) := by
              simp only [v, hWX_eq, mulVec_mulVec, Matrix.mul_assoc]
          _ = D.U *ᵥ (M *ᵥ u) := by rw [hSVD.conjTranspose_mul_left, one_mulVec]
          _ = D.U *ᵥ (-u) := by rw [hMu]
          _ = -v := by simp [v, mulVec_neg]
      have hv0 : v = 0 := mul_pinv_mul_eq_neg_eig_zero A B v hWXv
      have hu0 : u = 0 := by
        calc u = (D.Uᴴ * D.U) *ᵥ u := by rw [hSVD.conjTranspose_mul_left, one_mulVec]
          _ = D.Uᴴ *ᵥ v := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv0, mulVec_zero]
      have hcol : M *ᵥ Pi.single i 1 = Pi.single i 1 := (eq_of_sub_eq_zero hu0).symm
      have hj := congrFun hcol j
      rw [mulVec_single_one, col_apply, Pi.single_apply, eq_comm] at hj
      rw [← hj]
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    · by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, ite_eq_right hi, hM.1 j j (Or.inr (not_lt.mp hi))]
      · rw [ite_eq_right hji, hM.1 j i (Or.inr (not_lt.mp hi))]
  have hPM : D.pinvSigmaMatrix * M = D.pinvSigmaMatrix := by
    rw [hM_diag]; ext j i; rw [Matrix.mul_diagonal]
    by_cases hi : i.1 < W.rank
    · simp [hi]
    · by_cases hji : j.1 = i.1
      · have hm : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
        have hσ0 : D.σ ⟨i.1, hm⟩ = 0 := (hSVD.sigma_eq_zero_iff ⟨i.1, hm⟩).mpr (not_lt.mp hi)
        have hσeq : D.σ ⟨j.1, Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩⟩ = D.σ ⟨i.1, hm⟩ :=
          congrArg D.σ (Fin.ext hji)
        rw [UnitarySVD.pinvSigmaMatrix_apply, dite_eq_left hji, ite_eq_right hi, mul_zero,
          hσeq, hσ0]; simp
      · simp [UnitarySVD.pinvSigmaMatrix_apply, hji]
  rw [Matrix.mul_assoc D.V D.pinvSigmaMatrix M, hPM, hSVD.pinv_eq]

private lemma bmat_decomp_and_rank_of_pinv_mul_riccati {𝕜 : Type*} [RCLike 𝕜] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin n) 𝕜)
    {D : UnitarySVD 𝕜 m n} (hSVD : D.IsUnitarySVD (A * B)) (Y : Matrix (Fin n) (Fin m) 𝕜)
    (hX_alt : B.pinv * A.pinv = (A * B).pinv +
      (1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv)) :
    let Bmat : Matrix (Fin n) (Fin m) 𝕜 := D.Vᴴ * (B.pinv * A.pinv) * D.U
    Bmat.rank = (A * B).rank ∧
      Bmat = D.pinvSigmaMatrix +
        (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * Y * D.U) *
          (1 - D.sigmaMatrix * D.pinvSigmaMatrix) := by
  intro Bmat
  let X : Matrix (Fin n) (Fin m) 𝕜 := B.pinv * A.pinv
  have hX_back : X = D.V * Bmat * D.Uᴴ := by
    calc X = (D.V * D.Vᴴ) * X * (D.U * D.Uᴴ) := by
          rw [hSVD.mul_conjTranspose_right, hSVD.mul_conjTranspose_left, Matrix.one_mul,
            Matrix.mul_one]
      _ = D.V * Bmat * D.Uᴴ := by simp only [Bmat, X, Matrix.mul_assoc]
  have hBmat_rank : Bmat.rank = (A * B).rank := by
    have hle1 : Bmat.rank ≤ X.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have hle2 : X.rank ≤ Bmat.rank := by
      rw [hX_back]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact (le_antisymm hle1 hle2).trans (rank_pinv_mul_pinv A B)
  have hX_svd : X = D.V * (D.pinvSigmaMatrix +
      (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * Y * D.U) *
        (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
    dsimp only [X]
    rw [hX_alt, hSVD.one_sub_pinv_mul_eq, hSVD.one_sub_mul_pinv_eq, hSVD.pinv_eq]
    calc D.V * D.pinvSigmaMatrix * D.Uᴴ +
          (D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ) * Y *
            (D.U * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ)
        = D.V * D.pinvSigmaMatrix * D.Uᴴ +
            D.V * ((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * Y * D.U) *
              (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (D.pinvSigmaMatrix + (1 - D.pinvSigmaMatrix * D.sigmaMatrix) *
            (D.Vᴴ * Y * D.U) * (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
  refine ⟨hBmat_rank, ?_⟩
  calc Bmat = D.Vᴴ * (D.V * (D.pinvSigmaMatrix +
          (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * Y * D.U) *
            (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ) * D.U := by rw [← hX_svd]
    _ = (D.Vᴴ * D.V) * (D.pinvSigmaMatrix +
          (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * Y * D.U) *
            (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * (D.Uᴴ * D.U) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hSVD.conjTranspose_mul_right, hSVD.conjTranspose_mul_left, Matrix.one_mul,
          Matrix.mul_one]

private lemma null_proj_support {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hSVD : D.IsUnitarySVD W)
    (Z : Matrix (Fin n) (Fin m) 𝕜) (j : Fin n) (i : Fin m)
    (hne : (((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * Z *
      (1 - D.sigmaMatrix * D.pinvSigmaMatrix) : Matrix (Fin n) (Fin m) 𝕜) j i) ≠ 0) :
    W.rank ≤ j.1 ∧ W.rank ≤ i.1 := by
  rw [hSVD.pinvSigmaMatrix_mul_sigmaMatrix_eq, hSVD.sigmaMatrix_mul_pinvSigmaMatrix_eq] at hne
  let D₁ : Matrix (Fin n) (Fin n) 𝕜 := 1 - diagonal fun j' ↦ if j'.1 < W.rank then 1 else 0
  let D₂ : Matrix (Fin m) (Fin m) 𝕜 := 1 - diagonal fun i' ↦ if i'.1 < W.rank then 1 else 0
  have hproj : (D₁ * Z * D₂) j i =
      if ¬ j.1 < W.rank ∧ ¬ i.1 < W.rank then Z j i else 0 := by
    dsimp only [D₁, D₂]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hj : j.1 < W.rank <;> by_cases hi : i.1 < W.rank <;> simp [hj, hi]
  change (D₁ * Z * D₂) j i ≠ 0 at hne
  rw [hproj] at hne
  by_contra hnot
  rw [ite_eq_right (fun ⟨hj, hi⟩ ↦ hnot ⟨not_lt.mp hj, not_lt.mp hi⟩)] at hne
  exact hne rfl

private lemma null_proj_zero_of_rank_eq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hSVD : D.IsUnitarySVD W)
    {Bmat Z : Matrix (Fin n) (Fin m) 𝕜} (hBmat_rank : Bmat.rank = W.rank)
    (hBmat_decomp : Bmat = D.pinvSigmaMatrix +
      (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * Z * (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) :
    (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * Z * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) = 0 := by
  let R := (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * Z * (1 - D.sigmaMatrix * D.pinvSigmaMatrix)
  have hR_entry : ∀ j i, R j i ≠ 0 → W.rank ≤ j.1 ∧ W.rank ≤ i.1 := null_proj_support hSVD Z
  by_contra hRne
  have hex : ∃ j₀ i₀, R j₀ i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hRne (Matrix.ext hnone)
  rcases hex with ⟨j₀, i₀, hj₀i₀⟩
  obtain ⟨hj₀_ge, hi₀_ge⟩ := hR_entry j₀ i₀ hj₀i₀
  have hr_le : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  let f : Fin (W.rank + 1) → Fin n → 𝕜 := fun t ↦
    if ht : t.1 < W.rank then Bmat.col (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨t.1, ht⟩)
    else Bmat.col i₀
  have hf_mem : ∀ t, f t ∈ LinearMap.range Bmat.mulVecLin := fun t ↦ by
    dsimp only [f]
    split_ifs with ht
    · exact ⟨Pi.single (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨t.1, ht⟩) 1,
        by ext k; rw [mulVecLin_apply, mulVec_single_one, col_apply]⟩
    · exact ⟨Pi.single i₀ 1, by ext k; rw [mulVecLin_apply, mulVec_single_one, col_apply]⟩
  have hf_lin : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have hcoord : (∑ s : Fin (W.rank + 1), c s • f s) = 0 := hc
    by_cases ht : t.1 < W.rank
    · have hj_n : t.1 < n := lt_of_lt_of_le ht (le_trans hr_le (min_le_right m n))
      have hev := congrFun hcoord ⟨t.1, hj_n⟩
      rw [Finset.sum_apply, Pi.zero_apply] at hev
      have hsing : ∀ s : Fin (W.rank + 1),
          (c s • f s) ⟨t.1, hj_n⟩ =
            if s = t then c t * (((D.σ ⟨t.1, lt_of_lt_of_le ht hr_le⟩)⁻¹ : ℝ) : 𝕜) else 0 := by
        intro s; rw [Pi.smul_apply, smul_eq_mul]
        by_cases hs : s.1 < W.rank
        · simp only [f, dite_eq_left hs, col_apply, hBmat_decomp, Matrix.add_apply]
          have hRs0 : R ⟨t.1, hj_n⟩
              (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨s.1, hs⟩) = 0 := by
            by_contra hne; exact (not_lt.mpr (hR_entry _ _ hne).1) ht
          dsimp only [R] at hRs0
          rw [hRs0, add_zero, UnitarySVD.pinvSigmaMatrix_apply]
          by_cases hval : t.1 = s.1
          · have hseq : s = t := Fin.ext hval.symm
            have hval' : (⟨t.1, hj_n⟩ : Fin n).1 =
                (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨s.1, hs⟩).1 := hval
            rw [dite_eq_left hval', ite_eq_left hseq]; subst hseq; rfl
          · have hne : s ≠ t := fun h ↦ hval (congrArg Fin.val h).symm
            have hval' : (⟨t.1, hj_n⟩ : Fin n).1 ≠
                (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨s.1, hs⟩).1 := hval
            rw [dite_eq_right hval', ite_eq_right hne, mul_zero]
        · have hne : s ≠ t := fun h ↦ hs (h ▸ ht)
          simp only [f, dite_eq_right hs, col_apply, hBmat_decomp, Matrix.add_apply,
            ite_eq_right hne]
          have hRs0 : R ⟨t.1, hj_n⟩ i₀ = 0 := by
            by_contra hne'; exact (not_lt.mpr (hR_entry _ _ hne').1) ht
          dsimp only [R] at hRs0
          have hP0 : D.pinvSigmaMatrix ⟨t.1, hj_n⟩ i₀ = 0 := by
            rw [UnitarySVD.pinvSigmaMatrix_apply]
            exact dite_eq_right (fun he ↦ (not_le.mpr (he ▸ ht)) hi₀_ge)
          rw [hP0, hRs0, add_zero, mul_zero]
      simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial] at hev
      have hinv : (((D.σ ⟨t.1, lt_of_lt_of_le ht hr_le⟩)⁻¹ : ℝ) : 𝕜) ≠ 0 := by
        simpa only [ne_eq, RCLike.ofReal_eq_zero, inv_eq_zero] using
          ((hSVD.sigma_pos_iff_lt_rank _).mpr ht).ne'
      exact (mul_eq_zero.mp hev).resolve_right hinv
    · have htl : t.1 = W.rank := by omega
      have hev := congrFun hcoord j₀
      rw [Finset.sum_apply, Pi.zero_apply] at hev
      have hsing : ∀ s : Fin (W.rank + 1),
          (c s • f s) j₀ = if s = t then c t * R j₀ i₀ else 0 := by
        intro s; rw [Pi.smul_apply, smul_eq_mul]
        by_cases hs : s.1 < W.rank
        · have hne : s ≠ t := fun h ↦ ht (h ▸ hs)
          simp only [f, dite_eq_left hs, col_apply, hBmat_decomp, Matrix.add_apply,
            ite_eq_right hne]
          have hP0 : D.pinvSigmaMatrix j₀
              (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨s.1, hs⟩) = 0 := by
            rw [UnitarySVD.pinvSigmaMatrix_apply]
            exact dite_eq_right (fun he ↦ (not_le.mpr (he ▸ hs)) hj₀_ge)
          have hRs0 :
              R j₀ (Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨s.1, hs⟩) = 0 := by
            by_contra hne'; exact (not_lt.mpr (hR_entry _ _ hne').2) hs
          dsimp only [R] at hRs0; rw [hP0, hRs0, add_zero, mul_zero]
        · have hst : s = t := Fin.ext (by omega)
          subst hst
          have hP0 : D.pinvSigmaMatrix j₀ i₀ = 0 := by
            rw [UnitarySVD.pinvSigmaMatrix_apply]
            by_cases hj0i0 : j₀.1 = i₀.1
            · rw [dite_eq_left hj0i0]
              have hm : j₀.1 < min m n := Nat.lt_min.2 ⟨hj0i0 ▸ i₀.2, j₀.2⟩
              have hσ0 : D.σ ⟨j₀.1, hm⟩ = 0 := (hSVD.sigma_eq_zero_iff _).mpr hj₀_ge
              have hσeq : D.σ ⟨j₀.1, Nat.lt_min.2 ⟨hj0i0 ▸ i₀.2, j₀.2⟩⟩ = D.σ ⟨j₀.1, hm⟩ := rfl
              rw [hσeq, hσ0]; simp
            · rw [dite_eq_right hj0i0]
          simp only [f, dite_eq_right hs, col_apply, hBmat_decomp, Matrix.add_apply, hP0,
            zero_add, ite_true]; rfl
      simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial] at hev
      exact (mul_eq_zero.mp hev).resolve_right hj₀i₀
  have hcard_le : W.rank + 1 ≤ Bmat.rank := by
    have hsub : Submodule.span 𝕜 (Set.range f) ≤ LinearMap.range Bmat.mulVecLin :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hf_mem)
    have hfin := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hf_lin, Fintype.card_fin] at hfin
  omega

private lemma pinv_mul_eq_pinv_mul_pinv_of_riccati_fin {𝕜 : Type*} [RCLike 𝕜] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin n) 𝕜)
    (hric : (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ) :
    (A * B).pinv = B.pinv * A.pinv := by
  let W : Matrix (Fin m) (Fin n) 𝕜 := A * B
  let X : Matrix (Fin n) (Fin m) 𝕜 := B.pinv * A.pinv
  obtain ⟨D, hSVD⟩ := exists_unitarySVD W
  obtain ⟨M, Y, hM, hX_eq⟩ := (riccati_iff_exists_svd_blockDiag hSVD X).mp hric
  have hX₀_pinv : D.V * D.pinvSigmaMatrix * M * D.Uᴴ = W.pinv :=
    svd_core_diag_of_pinv_mul_riccati A B hSVD hM hX_eq
  have hX_alt : X = W.pinv + (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
    rw [hX_eq, hX₀_pinv]
  let Bmat : Matrix (Fin n) (Fin m) 𝕜 := D.Vᴴ * X * D.U
  obtain ⟨hBmat_rank, hBmat_decomp⟩ := bmat_decomp_and_rank_of_pinv_mul_riccati A B hSVD Y hX_alt
  have hrem_zero := null_proj_zero_of_rank_eq hSVD hBmat_rank hBmat_decomp
  have hBmat_pinv : Bmat = D.pinvSigmaMatrix := by
    dsimp only [Bmat, X]
    rw [hBmat_decomp, hrem_zero, add_zero]
  calc (A * B).pinv = W.pinv := rfl
    _ = D.V * D.pinvSigmaMatrix * D.Uᴴ := hSVD.pinv_eq
    _ = D.V * Bmat * D.Uᴴ := by rw [hBmat_pinv]
    _ = (D.V * D.Vᴴ) * X * (D.U * D.Uᴴ) := by simp only [Bmat, Matrix.mul_assoc]
    _ = B.pinv * A.pinv := by
          rw [hSVD.mul_conjTranspose_right, hSVD.mul_conjTranspose_left, Matrix.one_mul,
            Matrix.mul_one]

/-- **Riccati characterization of the reverse order law**: `(A * B).pinv = B.pinv * A.pinv` if
and only if `X = B.pinv * A.pinv` solves `X * W * Wᴴ * W * X = Wᴴ` for `W = A * B`. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff_riccati {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype n] (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    (A * B).pinv = B.pinv * A.pinv ↔
      (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ := by
  constructor
  · intro h
    rw [← h]
    exact riccati_pinv (A * B)
  · intro hric
    let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
    let e₂ : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
    let e₃ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let A' := reindex e₁ e₂ A
    let B' := reindex e₂ e₃ B
    have hmul : A' * B' = reindex e₁ e₃ (A * B) := by
      simp only [A', B', reindex_apply, submatrix_mul_equiv]
    have hpinvA' : A'.pinv = reindex e₂ e₁ A.pinv := reindex_pinv e₁ e₂ A
    have hpinvB' : B'.pinv = reindex e₃ e₂ B.pinv := reindex_pinv e₂ e₃ B
    have hmulPinv : B'.pinv * A'.pinv = reindex e₃ e₁ (B.pinv * A.pinv) := by
      simp only [hpinvB', hpinvA', reindex_apply, submatrix_mul_equiv]
    have hric' : (B'.pinv * A'.pinv) * (A' * B') * (A' * B')ᴴ * (A' * B') *
        (B'.pinv * A'.pinv) = (A' * B')ᴴ := by
      calc (B'.pinv * A'.pinv) * (A' * B') * (A' * B')ᴴ * (A' * B') * (B'.pinv * A'.pinv)
          = reindex e₃ e₁ ((B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) *
              (B.pinv * A.pinv)) := by
              rw [hmul, hmulPinv, conjTranspose_reindex]
              simp only [reindex_apply, submatrix_mul_equiv]
        _ = reindex e₃ e₁ (A * B)ᴴ := by rw [hric]
        _ = (A' * B')ᴴ := by rw [hmul, conjTranspose_reindex]
    have hmp' := pinv_mul_eq_pinv_mul_pinv_of_riccati_fin A' B' hric'
    apply (reindex e₃ e₁).injective
    rw [← reindex_pinv, ← hmul, hmp', hmulPinv]

/-- **Greville's reverse order law**: `(A * B).pinv = B.pinv * A.pinv` if and only if
`A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv = B * Bᴴ * Aᴴ * A`. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff_greville {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype n] (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    (A * B).pinv = B.pinv * A.pinv ↔
      A.pinv * A * B * Bᴴ * Aᴴ * A * B * B.pinv = B * Bᴴ * Aᴴ * A :=
  ⟨greville_of_pinv_mul_eq_pinv_mul_pinv,
    fun h ↦ (pinv_mul_eq_pinv_mul_pinv_iff_riccati A B).mpr (riccati_of_greville h)⟩

end ReverseOrderRiccati

/-! ### 3. Concrete Reverse-Order Law Witnesses -/

section Witnesses

/-- Positive rectangular witness for the reverse order law `(A * B).pinv = B.pinv * A.pinv` and
the Riccati criterion. -/
theorem reverseOrder_witness_pos :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 2 else 0
    let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 3 else 0
    (A * B).pinv = B.pinv * A.pinv ∧
      (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ := by
  intro A B
  have hAB : (A * B).pinv = B.pinv * A.pinv := by
    have hmpA :
        IsMoorePenroseInverse A (Matrix.of fun i j ↦ if i.1 = j.1 then (1 / 2 : ℝ) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    have hmpB :
        IsMoorePenroseInverse B (Matrix.of fun i j ↦ if i.1 = j.1 then (1 / 3 : ℝ) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [B, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    have hmpAB :
        IsMoorePenroseInverse (A * B) (Matrix.of fun i j ↦ if i = j then (1 / 6 : ℝ) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    rw [← hmpAB.eq_pinv, ← hmpA.eq_pinv, ← hmpB.eq_pinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hAB, (pinv_mul_eq_pinv_mul_pinv_iff_riccati A B).mp hAB⟩

/-- Negative `Fin 2` witness failing both `(A * B).pinv = B.pinv * A.pinv` and the Riccati
criterion. -/
theorem reverseOrder_witness_neg :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    (A * B).pinv ≠ B.pinv * A.pinv ∧
      (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) ≠ (A * B)ᴴ := by
  intro A B
  have hmpA : IsMoorePenroseInverse A (Matrix.of fun i j ↦ if j = 0 then (1 / 2 : ℝ) else 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  have hmpB : IsMoorePenroseInverse B B := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  have hAB_eq : A * B = B := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : (A * B).pinv ≠ B.pinv * A.pinv := by
    intro heq
    rw [hAB_eq, ← hmpB.eq_pinv, ← hmpA.eq_pinv] at heq
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    norm_num [B, Matrix.mul_apply, Fin.sum_univ_two] at h10
  exact ⟨hne, fun hric ↦ hne ((pinv_mul_eq_pinv_mul_pinv_iff_riccati A B).mpr hric)⟩

end Witnesses

end Papers.arxiv_2409_09035
