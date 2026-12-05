module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Morales, "Unrestricted modified
   third-order Jacobsthal quaternions", arXiv:2409.18975 (v1), https://arxiv.org/abs/2409.18975v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18975.GeneratingAndMatrix

import Mathlib.Tactic.NormNum

/-!
# Explicit Counterexamples for Source Discrepancies in `arXiv:2409.18975v1`

Concrete counterexamples on canonical `Quaternion ℝ` and `Matrix (Fin 3) (Fin 3) ℍ[ℝ]` carriers
demonstrating the four printed algebraic discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2409_18975.erratum_special_case_neg_self_ne`: Section 2 (line 156), showing
  `\mathcal{QK}_1^{(-1,-1,-1)} ≠ K_1^{(3)}` because `K_0^{(3)} = 3 ≠ 0`.
* `Papers.arxiv_2409_18975.erratum_normSq_thm_ne`: Theorem 2.5 (line 243), showing that at
  `(a, b, c, n) = (1, 2, 3, 0)` the actual norm `119` differs from the printed formula `121`.
* `Papers.arxiv_2409_18975.erratum_matrix_thm_ne`: Theorem 2.10 (line 379), showing that at
  `(a, b, c, n) = (1, 2, 3, 0)` the left-hand side `\mathbf{J}_0(\mathcal{QK})` differs from
  `\mathbf{J}_0(\mathcal{QM}) \cdot A^0`.
* `Papers.arxiv_2409_18975.erratum_appendix_normSq_ne`: Section 3 Appendix (line 441),
  showing that at `n = 0` the norm `119` differs from the printed specialization `121`.

## Source correspondence

* `modified.quaternions.tex` lines 156–158: special cases for `b = c = -n`.
* `modified.quaternions.tex` line 243: Theorem 2.5 norm formula.
* `modified.quaternions.tex` line 379: Theorem 2.10 matrix representation.
* `modified.quaternions.tex` line 441: Section 3 Appendix norm formula.

## Formalization Notes

Each theorem in this module refutes the literal printed expression at a concrete parameter
choice; the sharp repaired statements are proved in `Identities.lean` and
`GeneratingAndMatrix.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18975

open scoped Quaternion

/-- Discrepancy 1 (Section 2, line 156): `\mathcal{QK}_1^{(-1,-1,-1)} ≠ K_1^{(3)}` because
`K_{1 + (-1)}^{(3)} = K_0^{(3)} = 3 ≠ 0`. -/
theorem erratum_special_case_neg_self_ne :
    unrestrictedModJacobsthalQuat (-1) (-1) (-1) 1 ≠ (modThirdOrderJacobsthal 1 : ℍ[ℝ]) := by
  intro h
  have him : (unrestrictedModJacobsthalQuat (-1) (-1) (-1) 1).imI =
      ((modThirdOrderJacobsthal 1 : ℍ[ℝ])).imI := congrArg QuaternionAlgebra.imI h
  simp at him

/-- Discrepancy 2 (Theorem 2.5, line 243): for `(a, b, c, n) = (1, 2, 3, 0)`,
`Nr(\mathcal{QK}_0^{(1,2,3)}) = 119`, whereas the printed formula evaluates to `121` due to the
spurious leading `1 +` inside the `M_{n-1}` factor. -/
theorem erratum_normSq_thm_ne :
    Quaternion.normSq (unrestrictedModJacobsthalQuat 1 2 3 0) ≠
      (2 : ℝ) ^ (2 * (0 : ℤ)) * Quaternion.normSq (thetaQuat 1 2 3) +
        (2 : ℝ) ^ ((0 : ℤ) + 1) * (modJacobsthalPeriod 0 : ℝ) *
          (1 + (2 : ℝ) ^ (1 : ℤ) * (modJacobsthalAux (1 + 1) : ℝ) +
            (2 : ℝ) ^ (2 : ℤ) * (modJacobsthalAux (2 + 1) : ℝ) +
            (2 : ℝ) ^ (3 : ℤ) * (modJacobsthalAux (3 + 1) : ℝ)) -
        (2 : ℝ) ^ ((0 : ℤ) + 1) * (modJacobsthalPeriod (0 - 1) : ℝ) *
          (1 + (2 : ℝ) ^ (1 : ℤ) * (modJacobsthalAux 1 : ℝ) +
            (2 : ℝ) ^ (2 : ℤ) * (modJacobsthalAux 2 : ℝ) +
            (2 : ℝ) ^ (3 : ℤ) * (modJacobsthalAux 3 : ℝ)) +
        (modJacobsthalPeriod (2 * 0) : ℝ) + (modJacobsthalPeriod (2 * (0 + 1)) : ℝ) +
        (modJacobsthalPeriod (2 * (0 + 2)) : ℝ) + (modJacobsthalPeriod (2 * (0 + 3)) : ℝ) + 8 := by
  rw [normSq_unrestrictedModJacobsthalQuat]
  have hT : Quaternion.normSq (thetaQuat 1 2 3) = 85 := by
    rw [Quaternion.normSq_def']; simp; norm_num
  have ha2 : modJacobsthalAux (1 + 1) = -1 := rfl
  have ha3 : modJacobsthalAux (2 + 1) = 0 := rfl
  have ha4 : modJacobsthalAux (3 + 1) = 1 := rfl
  have ha3' : modJacobsthalAux 3 = 0 := rfl
  have hm1 : modJacobsthalPeriod (0 - 1) = -1 := rfl
  have hm2 : modJacobsthalPeriod (2 * (0 + 1)) = -1 := rfl
  have hm4 : modJacobsthalPeriod (2 * (0 + 2)) = -1 := rfl
  have hm6 : modJacobsthalPeriod (2 * (0 + 3)) = 2 := rfl
  rw [hT, ha2, ha3, ha4, ha3', modJacobsthalAux_one, modJacobsthalAux_two,
    modJacobsthalPeriod_zero, hm1, hm2, hm4, hm6]
  norm_num

/-- Discrepancy 3 (Theorem 2.10, line 379): at `(a, b, c, n) = (1, 2, 3, 0)`,
`\mathbf{J}_0(\mathcal{QK})` differs from `\mathbf{J}_0(\mathcal{QM}) \cdot A^0`. -/
theorem erratum_matrix_thm_ne :
    let j0QM : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
      Matrix.of ![
        ![unrestrictedModPeriodQuat 1 2 3 3,
          unrestrictedModPeriodQuat 1 2 3 4 - unrestrictedModPeriodQuat 1 2 3 3,
          (2 : ℝ) • unrestrictedModPeriodQuat 1 2 3 2],
        ![unrestrictedModPeriodQuat 1 2 3 2,
          unrestrictedModPeriodQuat 1 2 3 3 - unrestrictedModPeriodQuat 1 2 3 2,
          (2 : ℝ) • unrestrictedModPeriodQuat 1 2 3 1],
        ![unrestrictedModPeriodQuat 1 2 3 1,
          unrestrictedModPeriodQuat 1 2 3 2 - unrestrictedModPeriodQuat 1 2 3 1,
          (2 : ℝ) • unrestrictedModPeriodQuat 1 2 3 0]]
    jacobsthalQuatMatrix 1 2 3 0 ≠ j0QM * jacobsthalGenMatrix ^ 0 := by
  intro j0QM h
  have h00 : (jacobsthalQuatMatrix 1 2 3 0 0 0).re = ((j0QM * jacobsthalGenMatrix ^ 0) 0 0).re :=
    congrArg (fun M ↦ (M 0 0).re) h
  rw [jacobsthalQuatMatrix_zero_zero] at h00
  simp only [pow_zero, mul_one, j0QM, Matrix.of_apply,
    Matrix.cons_val_zero, zero_add, unrestrictedModJacobsthalQuat_re,
    unrestrictedModPeriodQuat_re] at h00
  have hk3 : modThirdOrderJacobsthal 3 = 10 := by
    rw [modThirdOrderJacobsthal_def]
    have hm3 : modJacobsthalPeriod 3 = 2 := rfl
    rw [hm3]; norm_num
  have hm3 : modJacobsthalPeriod 3 = 2 := rfl
  rw [hk3, hm3] at h00
  norm_num at h00

/-- Discrepancy 4 (Section 3 Appendix, line 441): at `n = 0`,
`Nr(\mathcal{QK}_0^{(1,2,3)}) = 119`, whereas the printed Appendix formula evaluates to `121`. -/
theorem erratum_appendix_normSq_ne :
    Quaternion.normSq (modJacobsthalQuat 0) ≠
      85 * (2 : ℝ) ^ (2 * (0 : ℤ)) +
        7 * (2 : ℝ) ^ ((0 : ℤ) + 1) * (modJacobsthalPeriod 0 : ℝ) +
        (2 : ℝ) ^ ((0 : ℤ) + 1) * (modJacobsthalPeriod (0 - 1) : ℝ) +
        (modJacobsthalPeriod (2 * 0) : ℝ) + (modJacobsthalPeriod (2 * (0 + 1)) : ℝ) +
        (modJacobsthalPeriod (2 * (0 + 2)) : ℝ) + (modJacobsthalPeriod (2 * (0 + 3)) : ℝ) + 8 := by
  rw [normSq_modJacobsthalQuat]
  have hm1 : modJacobsthalPeriod (0 - 1) = -1 := rfl
  have hm2 : modJacobsthalPeriod (2 * (0 + 1)) = -1 := rfl
  have hm4 : modJacobsthalPeriod (2 * (0 + 2)) = -1 := rfl
  have hm6 : modJacobsthalPeriod (2 * (0 + 3)) = 2 := rfl
  rw [modJacobsthalPeriod_zero, hm1, hm2, hm4, hm6]
  norm_num

end Papers.arxiv_2409_18975
