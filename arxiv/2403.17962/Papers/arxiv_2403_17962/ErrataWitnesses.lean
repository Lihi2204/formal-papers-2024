module

/- Source paper attribution (adapted work):
   Adapted from: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   "X-matrices", arXiv:2403.17962, https://arxiv.org/abs/2403.17962.
   Copyright (c) 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2403_17962.Companion
public import Papers.arxiv_2403_17962.Eigenvalues

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Source Discrepancy Witnesses for `XMatrices240219.tex`

This module constructs concrete, non-degenerate counterexample witnesses on genuine matrix
carriers (satisfying all standing and local hypotheses of the source preprint `arXiv:2403.17962`)
documenting the five places where literal formulas or boundary indices in `XMatrices240219.tex`
differ from the repaired statements formalized in the preceding modules:

1. **Subsection 4.2** (`XMatrices240219.tex`, lines 555 and 573–577): omission of the inverse on
   `E` in `J (I - G G^{\AT})^{-1} (I - G J) E`, the entry condition `a_{i,i} = e_{i,i} ≠ 0`
   vs. `a_{i, n-i+1} = e_{i,i} ≠ 0`, and the index `n - i` vs. `n - i + 1`.
2. **Section 5** (`XMatrices240219.tex`, lines 661–665): vanishing of `e_i - e_{n-i+1}` at the
   odd-`n` center `i = (n + 1) / 2`, and non-invertibility / defectiveness of `J_2` over `ZMod 2`.
3. **Subsection 6.1** (`XMatrices240219.tex`, lines 779–784 and 816–831): swapped coefficients in
   `[[0, -β_j], [1, -γ_j]]` for `t^2 + β_j t + γ_j`.
4. **Subsection 6.2 Remark** (`XMatrices240219.tex`, lines 896–906): omission of `i = n / 2` in
   `i < n / 2` for even `n`, and center-entry modification for odd `n`.
5. **Section 8 Appendix** (`XMatrices240219.tex`, lines 937–938 and 945–949): negated radicand
   `4 δ_i - θ_i^2` in the quadratic root formula, and zero-vector collapse of the general
   eigenvector formulas on diagonal blocks.

## Main declarations

- `Matrix.errata_sec4_2_missing_E_inv`, `Matrix.errata_sec4_2_diag_vs_antiDiag_hyp`,
  `Matrix.errata_sec4_2_index_shift`.
- `Matrix.errata_sec5_odd_dim_center_minus_eq_zero`,
  `Matrix.errata_sec5_char_two_not_invertible_and_defective`.
- `Matrix.errata_sec6_1_swapped_companion_block`.
- `Matrix.errata_sec6_2_even_half_index_omitted`, `Matrix.errata_sec6_2_odd_center_clobbered`.
- `Matrix.errata_sec8_sqrt_sign`, `Matrix.errata_sec8_degenerate_eigenvector_vanishes`.

## Source correspondence

- `XMatrices240219.tex` (`arXiv:2403.17962`), formalization notes
  corresponding to `README.md#formalization-notes`.
-/

@[expose] public section

namespace Matrix

open Polynomial

section Sec4Errata

/-- Witness for Subsection 4.2 (`XMatrices240219.tex`, lines 573–577): on the invertible `2 × 2`
real X-matrix `A = I + 2 J` (with `a_{i,i} = 1 ≠ 0`, `e_{i,i} = 2 ≠ 0`, and
`e_0 e_1 = 4 ≠ 1 = d_0 d_1`), the literal formula `J (I - G G^{\AT})^{-1} (I - G J) E` is not
`A⁻¹` (giving `4 • A⁻¹`), whereas `xMatrix_inv_eq_of_antiDiag_ne_zero` with `E⁻¹` equals `A⁻¹`. -/
theorem errata_sec4_2_missing_E_inv :
    let d : Fin 2 → ℝ := ![1, 1]
    let e : Fin 2 → ℝ := ![2, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d + diagonal e * antiIdentity 2 ℝ
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ (e i)⁻¹ * d i
    let YPaper : Matrix (Fin 2) (Fin 2) ℝ :=
      antiIdentity 2 ℝ * (1 - G * G.antitranspose)⁻¹ * (1 - G * antiIdentity 2 ℝ) * diagonal e
    let YRepaired : Matrix (Fin 2) (Fin 2) ℝ :=
      antiIdentity 2 ℝ * (1 - G * G.antitranspose)⁻¹ * (1 - G * antiIdentity 2 ℝ) *
        (diagonal e)⁻¹
    A.IsXMatrix ∧ IsUnit A.det ∧ (∀ i : Fin 2, A i i ≠ 0) ∧ (∀ i : Fin 2, e i ≠ 0) ∧
      (∀ i : Fin 2, e i * e i.rev ≠ d i * d i.rev) ∧
      YPaper ≠ A⁻¹ ∧ YPaper * A ≠ 1 ∧ YRepaired = A⁻¹ := by
  intro d e A G YPaper YRepaired
  have hAX : A.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hAdiag : ∀ i : Fin 2, A i i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [A, d, e, Matrix.add_apply]
  have he : ∀ i : Fin 2, e i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [e]
  have hdet : ∀ i : Fin 2, e i * e i.rev ≠ d i * d i.rev := fun i ↦ by
    fin_cases i <;> norm_num [d, e, Fin.rev]
  obtain ⟨_, hAunit, hAinv⟩ := xMatrix_inv_eq_of_antiDiag_ne_zero d e he hdet
  have hE_mul : (diagonal e)⁻¹ * diagonal e = 1 := by
    refine nonsing_inv_mul _ ?_
    rw [det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ he i)
  have hE_sq : diagonal e * diagonal e = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, Matrix.mul_apply, diagonal_apply] <;> norm_num
  have hYP : YPaper = A⁻¹ * ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    calc
      YPaper
        = (antiIdentity 2 ℝ * (1 - G * G.antitranspose)⁻¹ * (1 - G * antiIdentity 2 ℝ) *
            ((diagonal e)⁻¹ * diagonal e)) * diagonal e := by
          rw [hE_mul, Matrix.mul_one]
      _ = YRepaired * (diagonal e * diagonal e) := by
          dsimp only [YRepaired]
          simp only [Matrix.mul_assoc]
      _ = A⁻¹ * ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
          dsimp only [YRepaired, A, G] at hAinv ⊢
          rw [← hAinv, hE_sq]
  have hYmul : YPaper * A = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hYP, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, nonsing_inv_mul A hAunit]
  have hnot_one : YPaper * A ≠ 1 := by
    intro h
    rw [h] at hYmul
    have h00 := congrFun₂ hYmul 0 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  have hne_inv : YPaper ≠ A⁻¹ := by
    intro h
    apply hnot_one
    rw [h, nonsing_inv_mul A hAunit]
  exact ⟨hAX, hAunit, hAdiag, he, hdet, hne_inv, hnot_one, hAinv.symm⟩

/-- Witness for Subsection 4.2 (`XMatrices240219.tex`, line 577): `A = J` is an invertible `2 × 2`
real X-matrix satisfying `e_i ≠ 0` and `e_i e_{i.rev} ≠ d_i d_{i.rev}`, yet `A i i = 0 ≠ e i`. -/
theorem errata_sec4_2_diag_vs_antiDiag_hyp :
    let d : Fin 2 → ℝ := 0
    let e : Fin 2 → ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d + diagonal e * antiIdentity 2 ℝ
    A.IsXMatrix ∧ IsUnit A.det ∧ (∀ i : Fin 2, e i ≠ 0) ∧
      (∀ i : Fin 2, e i * e i.rev ≠ d i * d i.rev) ∧ A 0 0 ≠ e 0 := by
  intro d e A
  have hAX : A.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hA : A = antiIdentity 2 ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, d, e]
  have hAunit : IsUnit A.det := by
    rw [hA]
    exact (Matrix.isUnit_iff_isUnit_det _).mp isUnit_antiIdentity
  refine ⟨hAX, hAunit, fun _ ↦ one_ne_zero, fun _ ↦ by simp [d, e], ?_⟩
  rw [hA]
  simp [e]

/-- Witness for Subsection 4.2 (`XMatrices240219.tex`, lines 555 and 577): for `n = 4`, the
off-by-one condition `e_i e_{n-i} ≠ d_i d_{n-i}` (for `1 ≤ i < n` in 1-based indexing) holds for
`d = ![1, 2, 2, 1]` and `e = ![1, 1, 1, 1]`, yet `A = diagonal d + diagonal e * J` has `det A = 0`
because the paired corner condition `e_0 e_{0.rev} ≠ d_0 d_{0.rev}` fails. -/
theorem errata_sec4_2_index_shift :
    let d : Fin 4 → ℝ := ![1, 2, 2, 1]
    let e : Fin 4 → ℝ := ![1, 1, 1, 1]
    let A : Matrix (Fin 4) (Fin 4) ℝ := diagonal d + diagonal e * antiIdentity 4 ℝ
    A.IsXMatrix ∧ (∀ i : Fin 4, d i ≠ 0) ∧
      (e 0 * e 2 ≠ d 0 * d 2 ∧ e 1 * e 1 ≠ d 1 * d 1 ∧ e 2 * e 0 ≠ d 2 * d 0) ∧
      A.det = 0 ∧ ¬ IsUnit A := by
  intro d e A
  have hAX : A.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hd : ∀ i : Fin 4, d i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hshift : e 0 * e 2 ≠ d 0 * d 2 ∧ e 1 * e 1 ≠ d 1 * d 1 ∧ e 2 * e 0 ≠ d 2 * d 0 := by
    norm_num [d, e]
  have hdet : A.det = 0 := by
    rw [hAX.det_eq_even (by decide : Even 4)]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_
    have hA00 : A 0 0 = 1 := by simp [A, d, e, Matrix.add_apply]
    have hA33 : A 3 3 = 1 := by simp [A, d, e, Matrix.add_apply]
    have hA03 : A 0 3 = 1 := by simp [A, d, e, Matrix.add_apply]
    have hA30 : A 3 0 = 1 := by simp [A, d, e, Matrix.add_apply]
    change A 0 0 * A (0 : Fin 4).rev (0 : Fin 4).rev - A 0 (0 : Fin 4).rev * A (0 : Fin 4).rev 0 = 0
    rw [show (0 : Fin 4).rev = 3 by decide, hA00, hA33, hA03, hA30]
    norm_num
  have hnot : ¬ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact ⟨hAX, hd, hshift, hdet, hnot⟩

end Sec4Errata

section Sec5Errata

/-- Witness for Section 5 (`XMatrices240219.tex`, lines 661–665): when `n` is odd, evaluating
`e_i - e_{n-i+1}` at the upper bound `i = (n + 1) / 2` (0-based center `c = ⟨n / 2, _⟩`) produces
the zero vector `0`. -/
theorem errata_sec5_odd_dim_center_minus_eq_zero {n : ℕ} (hn : Odd n)
    {R : Type*} [Ring R] :
    let c : Fin n := ⟨n / 2, Nat.div_lt_self hn.pos (by decide : 1 < 2)⟩
    (Pi.single c (1 : R) - Pi.single c.rev 1 : Fin n → R) = 0 := by
  intro c
  have hcrev : c.rev = c := by
    ext
    simp only [Fin.val_rev, c]
    obtain ⟨m, rfl⟩ := hn
    omega
  rw [hcrev, sub_self]

/-- Witness for Section 5 (`XMatrices240219.tex`, lines 661–665): over `ZMod 2`, the `2 × 2`
eigenvector matrix `bisymmetricEigenMatrix 2 (ZMod 2)` is singular (`det = 0`), and the `2 × 2`
bi-symmetric X-matrix `J_2 = antiIdentity 2 (ZMod 2)` is defective (`¬ J_2.IsNondefective`). -/
theorem errata_sec5_char_two_not_invertible_and_defective :
    let C : Matrix (Fin 2) (Fin 2) (ZMod 2) := bisymmetricEigenMatrix 2 (ZMod 2)
    let J₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := antiIdentity 2 (ZMod 2)
    C.det = 0 ∧ ¬ IsUnit C ∧ J₂.IsXMatrix ∧ J₂.IsBisymmetric ∧ ¬ J₂.IsNondefective := by
  intro C J₂
  have hC00 : C 0 0 = 1 := by decide
  have hC01 : C 0 1 = 1 := by decide
  have hC10 : C 1 0 = 1 := by decide
  have hC11 : C 1 1 = 1 := by decide
  have hCdet : C.det = 0 := by
    rw [Matrix.det_fin_two, hC00, hC01, hC10, hC11]
    decide
  have hCnot : ¬ IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det, hCdet]
    exact not_isUnit_zero
  have hJX : J₂.IsXMatrix := isXMatrix_antiIdentity
  have hJB : J₂.IsBisymmetric := isBisymmetric_antiIdentity
  have hJnot : ¬ J₂.IsNondefective := by
    intro hnd
    rw [isNondefective_iff_exists_conj_diagonal] at hnd
    obtain ⟨P, d, hP⟩ := hnd
    have hnilp : (J₂ - 1) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    have hPdet : IsUnit (P : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have hdiag_sq : (diagonal d - 1) ^ 2 = 0 := by
      have hsub : diagonal d - 1 = (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) * P := by
        rw [← hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPdet]
      have hconj_sq :
          ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) * P) ^ 2 =
            (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) ^ 2 * P := by
        calc
          ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) * P) ^ 2
            = ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) * P) *
                ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) * P) := sq _
          _ = (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) *
                (P * (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹) * (J₂ - 1) * P := by
              simp only [Matrix.mul_assoc]
          _ = (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * (J₂ - 1) ^ 2 * P := by
              rw [Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one, sq]
              simp only [Matrix.mul_assoc]
      rw [hsub, hconj_sq, hnilp, Matrix.mul_zero, Matrix.zero_mul]
    have hd_one : ∀ i : Fin 2, d i = 1 := by
      intro i
      have hi := congrFun₂ hdiag_sq i i
      have hdiff : diagonal d - 1 = diagonal (fun k ↦ d k - 1) := by
        ext a b
        by_cases hab : a = b <;> simp [hab]
      rw [hdiff] at hi
      simp only [sq, Matrix.mul_apply, diagonal_apply, Matrix.zero_apply] at hi
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun h ↦ absurd (Finset.mem_univ i) h)] at hi
      simp only [↓reduceIte] at hi
      exact sub_eq_zero.mp (mul_self_eq_zero.mp hi)
    have hdiag1 : diagonal d = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hd_one]
      · simp [hij]
    rw [hdiag1] at hP
    have hJ1 : J₂ = 1 := by
      calc
        J₂ = P * ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * J₂ * P) *
              (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ := by
            rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) (ZMod 2)),
              ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) (ZMod 2)),
              Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one]
        _ = P * 1 * (P : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ := by rw [hP]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hPdet]
    have h01 := congrFun₂ hJ1 0 1
    simp [J₂] at h01
  exact ⟨hCdet, hCnot, hJX, hJB, hJnot⟩

end Sec5Errata

section Sec6Errata

/-- Witness for Subsection 6.1 (`XMatrices240219.tex`, lines 779–784 and 816–831): for
`f = X ^ 2 + X` (`β = 1`, `γ = 0`), the literal `2 × 2` block `[[0, -β], [1, -γ]]` has
characteristic polynomial `X ^ 2 + 1 ≠ f`, whereas `xCompanionBlock 2 ![1] ![0] 0` realizes `f`. -/
theorem errata_sec6_1_swapped_companion_block :
    let f : ℝ[X] := X ^ 2 + C 1 * X + C 0
    let BPaper : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -(1 : ℝ)], ![1, -(0 : ℝ)]]
    let BRepaired : Matrix (Fin 2) (Fin 2) ℝ := xCompanionBlock 2 ![1] ![0] 0
    BPaper.IsXMatrix ∧ BPaper.charpoly ≠ f ∧
      BRepaired.IsXMatrix ∧ BRepaired.charpoly = f := by
  intro f BPaper BRepaired
  have hBPX : BPaper.IsXMatrix := isXMatrix_of_le_two (by decide : 2 ≤ 2) BPaper
  have hcharPaper : BPaper.charpoly = X ^ 2 + 1 := by
    have huniv : (Finset.univ : Finset (Fin (2 / 2))) = {0} := by decide
    rw [hBPX.charpoly_eq_even (by decide : Even 2), huniv, Finset.prod_singleton]
    have hx0 : xMatrixPairIdx (0 : Fin (2 / 2)) = (0 : Fin 2) := rfl
    rw [hx0, show (0 : Fin 2).rev = 1 by decide]
    have h00 : BPaper 0 0 = 0 := rfl
    have h11 : BPaper 1 1 = 0 := neg_zero
    have h01 : BPaper 0 1 = -1 := rfl
    have h10 : BPaper 1 0 = 1 := rfl
    rw [h00, h11, h01, h10]
    simp only [C_0, sub_zero, neg_mul, one_mul, C_neg, C_1, sub_neg_eq_add, sq]
  have hne : BPaper.charpoly ≠ f := by
    intro h
    rw [hcharPaper] at h
    have hev := congrArg (eval (0 : ℝ)) h
    simp [f] at hev
  have hBRX : BRepaired.IsXMatrix := isXMatrix_xCompanionBlock 2 ![1] ![0] 0
  have hcharRep : BRepaired.charpoly = f := by
    dsimp only [BRepaired]
    rw [charpoly_xCompanionBlock_even (by decide : Even 2)]
    simp [f]
  exact ⟨hBPX, hne, hBRX, hcharRep⟩

/-- Witness for Subsection 6.2 Remark (`XMatrices240219.tex`, lines 896–906): for `n = 4` and the
example data `d = ![6, -5, 6, 1]`, `e = ![6, -8, -4, -5]`, applying the literal strict index bound
`i < n / 2` (1-based `i = 1`, omitting `i = 2`) changes the characteristic polynomial, whereas
`isospectralCompanionTransform d e` preserves it. -/
theorem errata_sec6_2_even_half_index_omitted :
    let d : Fin 4 → ℝ := ![6, -5, 6, 1]
    let e : Fin 4 → ℝ := ![6, -8, -4, -5]
    let Xmat : Matrix (Fin 4) (Fin 4) ℝ := diagonal d + diagonal e * antiIdentity 4 ℝ
    let gLit : Fin 4 → ℝ := fun j ↦ if j.val + 1 < 4 / 2 then 0 else d j.rev + d j
    let fLit : Fin 4 → ℝ := fun j ↦
      if j.val + 1 < 4 / 2 then 1 else -(d j.rev * d j) + e j.rev * e j
    let YLit : Matrix (Fin 4) (Fin 4) ℝ := diagonal gLit + diagonal fLit * antiIdentity 4 ℝ
    let YRep : Matrix (Fin 4) (Fin 4) ℝ := isospectralCompanionTransform d e
    YLit.IsXMatrix ∧ YLit 1 2 ≠ 1 ∧ YLit.charpoly ≠ Xmat.charpoly ∧
      YRep.charpoly = Xmat.charpoly := by
  intro d e Xmat gLit fLit YLit YRep
  have hX : Xmat.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hYX : YLit.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity gLit fLit
  have hY12 : YLit 1 2 = 62 := by
    dsimp only [YLit]
    rw [Matrix.add_apply, mul_antiIdentity_apply, show (2 : Fin 4).rev = 1 by decide,
      diagonal_apply, diagonal_apply, ite_eq_right (by decide : (1 : Fin 4) ≠ 2), ite_eq_left rfl]
    dsimp only [fLit]
    rw [ite_eq_right (by decide : ¬ (1 : Fin 4).val + 1 < 4 / 2),
      show (1 : Fin 4).rev = 2 by decide]
    norm_num [d, e]
  have hY12_ne : YLit 1 2 ≠ 1 := by rw [hY12]; norm_num
  have huniv : (Finset.univ : Finset (Fin (4 / 2))) = {0, 1} := by decide
  have hx0 : xMatrixPairIdx (0 : Fin (4 / 2)) = (0 : Fin 4) := rfl
  have hx1 : xMatrixPairIdx (1 : Fin (4 / 2)) = (1 : Fin 4) := Fin.ext (val_xMatrixPairIdx 1)
  have heval_X : Xmat.charpoly.eval 0 = -2232 := by
    rw [hX.charpoly_eq_even (by decide : Even 4), huniv, Finset.prod_pair (by decide), eval_mul,
      hx0, hx1, show (0 : Fin 4).rev = 3 by decide, show (1 : Fin 4).rev = 2 by decide]
    simp [Xmat, d, e]
    norm_num
  have heval_Y : YLit.charpoly.eval 0 = -138348 := by
    rw [hYX.charpoly_eq_even (by decide : Even 4), huniv, Finset.prod_pair (by decide), eval_mul,
      hx0, hx1, show (0 : Fin 4).rev = 3 by decide, show (1 : Fin 4).rev = 2 by decide]
    simp [YLit, gLit, fLit, d, e, Fin.rev]
    norm_num
  have hchar_ne : YLit.charpoly ≠ Xmat.charpoly := by
    intro h
    have h0 := congrArg (eval 0) h
    rw [heval_Y, heval_X] at h0
    norm_num at h0
  have hchar_rep : YRep.charpoly = Xmat.charpoly :=
    charpoly_isospectralCompanionTransform d e fun j hj ↦ by fin_cases j <;> simp at hj
  exact ⟨hYX, hY12_ne, hchar_ne, hchar_rep⟩

/-- Witness for Subsection 6.2 Remark (`XMatrices240219.tex`, lines 896–900): for odd `n = 3`,
applying the `else` branch `g_c = 2 d_c`, `f_c = -d_c^2 + e_c^2` at the center entry `c = 1` of
`X = diagonal ![0, 2, 0]` (`e_1 = 0`) alters the center diagonal entry from `2` to `0`, changing the
characteristic polynomial from `X ^ 2 * (X - 2)` to `X ^ 3`. -/
theorem errata_sec6_2_odd_center_clobbered :
    let d : Fin 3 → ℝ := ![0, 2, 0]
    let e : Fin 3 → ℝ := ![0, 0, 0]
    let Xmat : Matrix (Fin 3) (Fin 3) ℝ := diagonal d + diagonal e * antiIdentity 3 ℝ
    let gBad : Fin 3 → ℝ := fun j ↦ if j.val < j.rev.val then 0 else d j.rev + d j
    let fBad : Fin 3 → ℝ := fun j ↦
      if j.val < j.rev.val then 1 else -(d j.rev * d j) + e j.rev * e j
    let YBad : Matrix (Fin 3) (Fin 3) ℝ := diagonal gBad + diagonal fBad * antiIdentity 3 ℝ
    let YRep : Matrix (Fin 3) (Fin 3) ℝ := isospectralCompanionTransform d e
    Xmat.IsXMatrix ∧ (∀ j : Fin 3, j = j.rev → e j = 0) ∧
      YBad.IsXMatrix ∧ YBad 1 1 = 0 ∧ Xmat 1 1 = 2 ∧
      YBad.charpoly ≠ Xmat.charpoly ∧ YRep.charpoly = Xmat.charpoly := by
  intro d e Xmat gBad fBad YBad YRep
  have hX : Xmat.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity d e
  have hec : ∀ j : Fin 3, j = j.rev → e j = 0 := fun j _ ↦ by fin_cases j <;> rfl
  have hYX : YBad.IsXMatrix := isXMatrix_diagonal_add_mul_antiIdentity gBad fBad
  have hY11 : YBad 1 1 = 0 := by
    dsimp only [YBad]
    rw [Matrix.add_apply, mul_antiIdentity_apply, show (1 : Fin 3).rev = 1 by decide,
      diagonal_apply, ite_eq_left rfl]
    dsimp only [gBad, fBad]
    rw [ite_eq_right (by decide : ¬ (1 : Fin 3).val < (1 : Fin 3).rev.val),
      show (1 : Fin 3).rev = 1 by decide]
    norm_num [d, e]
  have hX11 : Xmat 1 1 = 2 := by
    dsimp only [Xmat]
    rw [Matrix.add_apply, mul_antiIdentity_apply, show (1 : Fin 3).rev = 1 by decide,
      diagonal_apply, ite_eq_left rfl]
    norm_num [d, e]
  have hrootX : Xmat.charpoly.IsRoot 2 := by
    simpa [hX11] using hX.isRoot_charpoly_center_of_odd (by decide : Odd 3)
  have hYchar : YBad.charpoly = X ^ 3 := by
    have huniv : (Finset.univ : Finset (Fin (3 / 2))) = {0} := by decide
    have hx0 : xMatrixPairIdx (0 : Fin (3 / 2)) = (0 : Fin 3) := rfl
    have hc : (⟨3 / 2, Nat.div_lt_self (by decide : Odd 3).pos (by decide : 1 < 2)⟩ :
        Fin 3) = (1 : Fin 3) := rfl
    rw [hYX.charpoly_eq_odd (by decide : Odd 3), huniv, Finset.prod_singleton, hx0,
      show (0 : Fin 3).rev = 2 by decide, hc, hY11]
    simp [YBad, gBad, fBad, d, e, Fin.rev]
    ring
  have hne : YBad.charpoly ≠ Xmat.charpoly := by
    intro h
    have hev := congrArg (eval 2) h
    rw [hYchar, IsRoot.def.mp hrootX] at hev
    simp only [eval_pow, eval_X] at hev
    norm_num at hev
  have hrep : YRep.charpoly = Xmat.charpoly := charpoly_isospectralCompanionTransform d e hec
  exact ⟨hX, hec, hYX, hY11, hX11, hne, hrep⟩

end Sec6Errata

section Sec8Errata

/-- Witness for Section 8 Appendix (`XMatrices240219.tex`, lines 937–938): on the real diagonal
X-matrix `A = diagonal ![1, 0]`, the literal formula `(θ + √(4 δ - θ^2)) / 2` yields `(1 + i) / 2`,
which is not a root of `A.charpoly = X * (X - 1)`, whereas `xMatrixEigvalPos A 0 = 1` and
`xMatrixEigvalNeg A 0 = 0` are roots. -/
theorem errata_sec8_sqrt_sign :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    let lamPaper : ℂ :=
      (xBlockTrace A 0 + Complex.sqrt (4 * xBlockDet A 0 - xBlockTrace A 0 ^ 2)) / 2
    A.IsXMatrix ∧ ¬ A.charpoly.IsRoot lamPaper ∧
      A.charpoly.IsRoot (xMatrixEigvalPos A 0) ∧ A.charpoly.IsRoot (xMatrixEigvalNeg A 0) := by
  intro A lamPaper
  have hAX : A.IsXMatrix := isXMatrix_diagonal _
  have hθ : xBlockTrace A 0 = 1 := by
    rw [xBlockTrace_def, show xMatrixPairIdx (0 : Fin (2 / 2)) = (0 : Fin 2) from rfl,
      show (0 : Fin 2).rev = 1 by decide]
    simp [A]
  have hδ : xBlockDet A 0 = 0 := by
    rw [xBlockDet_def, show xMatrixPairIdx (0 : Fin (2 / 2)) = (0 : Fin 2) from rfl,
      show (0 : Fin 2).rev = 1 by decide]
    simp [A]
  have hchar : A.charpoly = X * (X - 1) := by
    rw [charpoly_diagonal, Fin.prod_univ_two]
    simp [mul_comm]
  have hnot : ¬ A.charpoly.IsRoot lamPaper := by
    intro hroot
    rw [IsRoot.def, hchar] at hroot
    have hval : lamPaper = (1 + Complex.I) / 2 := by
      dsimp only [lamPaper]
      rw [hθ, hδ]
      norm_num [Complex.sqrt_neg_one]
    rw [hval] at hroot
    simp only [eval_mul, eval_sub, eval_X, eval_one] at hroot
    have hre := congrArg Complex.re hroot
    simp [div_eq_mul_inv, Complex.mul_re] at hre
    norm_num at hre
  exact ⟨hAX, hnot, isRoot_charpoly_xMatrixEigvalPos hAX 0,
    isRoot_charpoly_xMatrixEigvalNeg hAX 0⟩

/-- Witness for Section 8 Appendix (`XMatrices240219.tex`, lines 945–949): on the diagonal
X-matrix `A = diagonal ![2, 1]` (distinct eigenvalues `2` and `1`), both literal eigenvector
formulas `(a_{i, n-i+1}, (a_{n-i+1,n-i+1} - a_{i,i} + √(θ_i^2 - 4 δ_i)) / 2)` and
`((a_{i,i} - a_{n-i+1,n-i+1} - √(θ_i^2 - 4 δ_i)) / 2, a_{n-i+1,i})` vanish identically (`= 0`),
while `IsXMatrix.exists_block_eigenvector` provides nonzero eigenvectors. -/
theorem errata_sec8_degenerate_eigenvector_vanishes :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 1]
    let p : Fin 2 := xMatrixPairIdx (0 : Fin 1)
    let v₁ : Fin 2 → ℂ := A p p.rev • Pi.single p 1 +
      ((A p.rev p.rev - A p p + Complex.sqrt (xBlockTrace A 0 ^ 2 - 4 * xBlockDet A 0)) / 2) •
        Pi.single p.rev 1
    let v₂ : Fin 2 → ℂ :=
      ((A p p - A p.rev p.rev - Complex.sqrt (xBlockTrace A 0 ^ 2 - 4 * xBlockDet A 0)) / 2) •
        Pi.single p 1 + A p.rev p • Pi.single p.rev 1
    A.IsXMatrix ∧ v₁ = 0 ∧ v₂ = 0 ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A *ᵥ v = xMatrixEigvalPos A 0 • v) := by
  intro A p v₁ v₂
  have hAX : A.IsXMatrix := isXMatrix_diagonal _
  have hp0 : p = 0 := rfl
  have hp0r : p.rev = 1 := by decide
  have hθ : xBlockTrace A 0 = 3 := by
    rw [xBlockTrace_def, show xMatrixPairIdx (0 : Fin (2 / 2)) = (0 : Fin 2) from rfl,
      show (0 : Fin 2).rev = 1 by decide]
    simp [A]
    norm_num
  have hδ : xBlockDet A 0 = 2 := by
    rw [xBlockDet_def, show xMatrixPairIdx (0 : Fin (2 / 2)) = (0 : Fin 2) from rfl,
      show (0 : Fin 2).rev = 1 by decide]
    simp [A]
  have hdisc : xBlockTrace A 0 ^ 2 - 4 * xBlockDet A 0 = 1 := by
    rw [hθ, hδ]
    norm_num
  have hv1 : v₁ = 0 := by
    dsimp only [v₁]
    rw [hdisc, Complex.sqrt_one]
    have ha01 : A p p.rev = 0 := by rw [hp0r, hp0]; simp [A]
    have ha00 : A p p = 2 := by rw [hp0]; simp [A]
    have ha11 : A p.rev p.rev = 1 := by rw [hp0r]; simp [A]
    rw [ha01, ha00, ha11]
    norm_num
  have hv2 : v₂ = 0 := by
    dsimp only [v₂]
    rw [hdisc, Complex.sqrt_one]
    have ha10 : A p.rev p = 0 := by rw [hp0r, hp0]; simp [A]
    have ha00 : A p p = 2 := by rw [hp0]; simp [A]
    have ha11 : A p.rev p.rev = 1 := by rw [hp0r]; simp [A]
    rw [ha10, ha00, ha11]
    norm_num
  have hex : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A *ᵥ v = xMatrixEigvalPos A 0 • v := by
    have hroot := isRoot_charpoly_xMatrixEigvalPos hAX 0
    have huniv : (Finset.univ : Finset (Fin (2 / 2))) = {0} := by decide
    have hx0 : xMatrixPairIdx (0 : Fin (2 / 2)) = p := rfl
    rw [IsRoot.def, hAX.charpoly_eq_even (by decide : Even 2), huniv, Finset.prod_singleton,
      hx0] at hroot
    have hroot' : (xMatrixEigvalPos A 0 - A p p) * (xMatrixEigvalPos A 0 - A p.rev p.rev) -
        A p p.rev * A p.rev p = 0 := by
      simpa only [eval_sub, eval_mul, eval_X, eval_C] using hroot
    obtain ⟨α, β, -, hvnz, hvAx⟩ := hAX.exists_block_eigenvector 0 hroot'
    exact ⟨_, hvnz, hvAx⟩
  exact ⟨hAX, hv1, hv2, hex⟩

end Sec8Errata

end Matrix
