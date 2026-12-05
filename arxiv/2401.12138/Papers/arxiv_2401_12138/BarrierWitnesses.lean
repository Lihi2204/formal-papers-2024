/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.BarrierGradientDescent

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Barrier Calculus and Gradient Descent Witnesses in Odd Dimension

Concrete `Fin 3` intended-domain non-vacuity witnesses and symmetry-breaking counterexamples for
Section 3.3 (`\eqref{eq:sdp}`) and Appendix A (`\label{app1}`) of Yuwei Geng, Jasdeep Singh, Lili
Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order
Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **Odd-dimensional witnesses (`Witnesses`)**:
  `Papers.«arxiv-2401.12138».fin3_intended_domain_witness`,
  `Papers.«arxiv-2401.12138».fin3_nonsymm_dissipative_witness`,
  `Papers.«arxiv-2401.12138».fin3_barrierGDStep_nonsymm_witness`.

## Source correspondence

- `manuscript_R1.tex`, strictly before `\end{document}`:
  - Section 3.3 (`\eqref{eq:sdp}`) and Appendix A (`\label{app1}`, L1833–1898): non-vacuity
    witnesses and non-symmetric step counterexample in odd dimension `r = 3`.

## Formalization notes

- **Non-symmetric gradient step (`manuscript_R1.tex`, L1883, `arXiv:2401.12138`)**:
  `Papers.«arxiv-2401.12138».fin3_barrierGDStep_nonsymm_witness` demonstrates on `Fin 3 × Fin 2`
  snapshot matrices that the unsymmetrized update `barrierGDStep` leaves the symmetric
  negative-definite cone starting from a diagonal negative-definite iterate, whereas
  `symBarrierGDStep` preserves symmetry and `(-X_sym).PosDef` while strictly decreasing
  `augmentedBarrierObj`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2401_12138

/-! ### Concrete Three-Dimensional Intended-Domain Witnesses -/

section Witnesses

/-- Concrete `Fin 3` (odd dimension `r = 3`, rectangular `s = 2`) intended-domain witness verifying
`logBarrier`, the uniform gradients of `logBarrier`, `frobFitObj`, and `augmentedBarrierObj`, and an
explicit gradient descent step `τ = 1 / 4` preserving `(-X').PosDef` and strictly decreasing
`augmentedBarrierObj`. -/
theorem fin3_intended_domain_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(-1 : ℝ), -2, -3]
    let Ydot : Matrix (Fin 3) (Fin 2) ℝ := 0
    let F : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    let beta : ℝ := 1
    let tau : ℝ := 1 / 4
    let X' : Matrix (Fin 3) (Fin 3) ℝ := barrierGDStep Ydot F beta tau X
    (-X).PosDef ∧
    X.det = -6 ∧
    logBarrier X = Real.log 6 ∧
    HasGradientAt logBarrier X⁻¹ᵀ X ∧
    HasGradientAt (frobFitObj Ydot F) ((-2 : ℝ) • ((Ydot - X * F) * Fᵀ)) X ∧
    HasGradientAt (augmentedBarrierObj Ydot F beta) (barrierObjGrad Ydot F beta X) X ∧
    barrierObjGrad Ydot F beta X ≠ 0 ∧
    (-X').PosDef ∧
    augmentedBarrierObj Ydot F beta X' < augmentedBarrierObj Ydot F beta X := by
  intro X Ydot F beta tau X'
  have hnegX : -X = Matrix.diagonal ![(1 : ℝ), 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hpdX : (-X).PosDef := by
    rw [hnegX, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hdetX : X.det = -6 := by
    simp only [X, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hlogX : logBarrier X = Real.log 6 := by
    rw [logBarrier_def, hnegX, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hgrad_g := hasGradientAt_logBarrier_of_neg_posDef hpdX
  have hgrad_f := hasGradientAt_frobFitObj Ydot F X
  have hgrad_aug := hasGradientAt_augmentedBarrierObj_of_neg_posDef Ydot F beta hpdX
  have hXinv : X⁻¹ = Matrix.diagonal ![(-1 : ℝ), -(1 / 2), -(1 / 3)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three]
  have hXinvT : X⁻¹ᵀ = Matrix.diagonal ![(-1 : ℝ), -(1 / 2), -(1 / 3)] := by
    rw [hXinv, Matrix.diagonal_transpose]
  have hgrad_eq : barrierObjGrad Ydot F beta X =
      Matrix.diagonal ![(-1 : ℝ), -(7 / 2), 1 / 3] := by
    rw [barrierObjGrad_def, hXinvT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Ydot, F, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hgrad_ne : barrierObjGrad Ydot F beta X ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hgrad_eq] at h00
    norm_num at h00
  have hX' : X' = Matrix.diagonal ![-(3 / 4 : ℝ), -(9 / 8), -(37 / 12)] := by
    rw [show X' = barrierGDStep Ydot F beta tau X from rfl, barrierGDStep_def, hgrad_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, tau] <;> norm_num
  have hnegX' : -X' = Matrix.diagonal ![(3 / 4 : ℝ), 9 / 8, 37 / 12] := by
    rw [hX']
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hpdX' : (-X').PosDef := by
    rw [hnegX', Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hfX : frobFitObj Ydot F X = 5 := by
    rw [frobFitObj_eq_trace_mul_transpose]
    simp [X, Ydot, F, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hfX' : frobFitObj Ydot F X' = 117 / 64 := by
    rw [frobFitObj_eq_trace_mul_transpose, hX']
    simp [Ydot, F, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hlogX' : logBarrier X' = Real.log (333 / 128) := by
    rw [logBarrier_def, hnegX', Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hdesc : augmentedBarrierObj Ydot F beta X' < augmentedBarrierObj Ydot F beta X := by
    rw [augmentedBarrierObj_def, augmentedBarrierObj_def, hfX, hfX', hlogX, hlogX']
    have hlog_diff : Real.log 6 - Real.log (333 / 128) = Real.log (256 / 111) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlog_ub : Real.log (256 / 111) ≤ 256 / 111 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  exact ⟨hpdX, hdetX, hlogX, hgrad_g, hgrad_f, hgrad_aug, hgrad_ne, hpdX', hdesc⟩

private lemma fin3_quad_pos_of_diag_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < a * (v 0) ^ 2 + b * (v 1) ^ 2 + c * (v 2) ^ 2 := by
  by_contra hle
  rw [not_lt] at hle
  have hna := mul_nonneg ha.le (sq_nonneg (v 0))
  have hnb := mul_nonneg hb.le (sq_nonneg (v 1))
  have hnc := mul_nonneg hc.le (sq_nonneg (v 2))
  have h0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')
  have h1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne')
  have h2 : v 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hc.ne')
  exact hv (by ext i; fin_cases i <;> assumption)

/-- Concrete non-symmetric `Fin 3` dissipative witness: `M` is not symmetric (`M 0 1 ≠ M 1 0`),
satisfies `∀ v ≠ 0, 0 < v ⬝ᵥ (-M) *ᵥ v` and `M.det = -8 < 0`, `(-M).det = 8 > 0`, and admits
the exact Frobenius gradient `M⁻¹ᵀ` of `logBarrier` at `M`. -/
theorem fin3_nonsymm_dissipative_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then -2 else if i = 0 ∧ j = 1 then 1 else 0
    ¬ M.IsSymm ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-M) *ᵥ v) ∧
    M.det < 0 ∧
    0 < (-M).det ∧
    HasGradientAt logBarrier M⁻¹ᵀ M := by
  intro M
  have hnsym : ¬ M.IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    simp [M] at h01
  have hquad : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-M) *ᵥ v := by
    intro v hv
    have hexpand : v ⬝ᵥ (-M) *ᵥ v =
        (v 0 - v 1 / 2) ^ 2 + 1 * (v 0) ^ 2 + (7 / 4 : ℝ) * (v 1) ^ 2 + 2 * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_three, M,
        Matrix.of_apply]
      norm_num
      ring
    rw [hexpand]
    linarith [sq_nonneg (v 0 - v 1 / 2),
      fin3_quad_pos_of_diag_pos one_pos (by norm_num : (0 : ℝ) < 7 / 4) two_pos hv]
  have hdet_pos : 0 < (-M).det := det_pos_of_forall_dotProduct_mulVec_pos hquad
  have hdet_neg : M.det < 0 := by
    have hneg : (-M).det = -M.det := by
      rw [Matrix.det_neg, Fintype.card_fin]
      norm_num
    linarith
  exact ⟨hnsym, hquad, hdet_neg, hdet_pos, hasGradientAt_logBarrier_of_det_ne_zero hdet_neg.ne⟩

/-- Concrete `Fin 3` gradient-descent symmetry-breaking witness starting from symmetric
`(-X).PosDef` with nonsymmetric `Ydot * Fᵀ`: `barrierGDStep` breaks symmetry (`¬ X_step.IsSymm`,
hence `¬ (-X_step).PosDef`), whereas `symBarrierGDStep` preserves `X_sym.IsSymm` and
`(-X_sym).PosDef` while strictly decreasing `augmentedBarrierObj`. -/
theorem fin3_barrierGDStep_nonsymm_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(-1 : ℝ), -2, -3]
    let Ydot : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0
    let F : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    let beta : ℝ := 1
    let tau : ℝ := 1 / 4
    let X_step : Matrix (Fin 3) (Fin 3) ℝ := barrierGDStep Ydot F beta tau X
    let X_sym : Matrix (Fin 3) (Fin 3) ℝ := symBarrierGDStep Ydot F beta tau X
    (-X).PosDef ∧
    ¬ (Ydot * Fᵀ).IsSymm ∧
    ¬ (barrierObjGrad Ydot F beta X).IsSymm ∧
    ¬ X_step.IsSymm ∧
    ¬ (-X_step).PosDef ∧
    X_sym.IsSymm ∧
    (-X_sym).PosDef ∧
    augmentedBarrierObj Ydot F beta X_sym < augmentedBarrierObj Ydot F beta X := by
  intro X Ydot F beta tau X_step X_sym
  have hnegX : -X = Matrix.diagonal ![(1 : ℝ), 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hpdX : (-X).PosDef := by
    rw [hnegX, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hXinv : X⁻¹ = Matrix.diagonal ![(-1 : ℝ), -(1 / 2), -(1 / 3)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three]
  have hXinvT : X⁻¹ᵀ = Matrix.diagonal ![(-1 : ℝ), -(1 / 2), -(1 / 3)] := by
    rw [hXinv, Matrix.diagonal_transpose]
  have hYF_nsym : ¬ (Ydot * Fᵀ).IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    simp [Ydot, F, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hG_eq : barrierObjGrad Ydot F beta X =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then -1
        else if i = 0 ∧ j = 1 then -2
        else if i = 1 ∧ j = 1 then -(7 / 2)
        else if i = 2 ∧ j = 2 then 1 / 3
        else 0 := by
    rw [barrierObjGrad_def, hXinvT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Ydot, F, beta, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num
  have hG_nsym : ¬ (barrierObjGrad Ydot F beta X).IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    rw [hG_eq] at h01
    norm_num at h01
  have hXstep_eq : X_step =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then -(3 / 4 : ℝ)
        else if i = 0 ∧ j = 1 then 1 / 2
        else if i = 1 ∧ j = 1 then -(9 / 8)
        else if i = 2 ∧ j = 2 then -(37 / 12)
        else 0 := by
    rw [show X_step = barrierGDStep Ydot F beta tau X from rfl, barrierGDStep_def, hG_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, tau] <;> norm_num
  have hXstep_nsym : ¬ X_step.IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    rw [hXstep_eq] at h01
    norm_num at h01
  have hXstep_not_pd : ¬ (-X_step).PosDef := by
    intro hpd
    apply hXstep_nsym
    have hneg := Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian
    rw [Matrix.IsSymm, Matrix.transpose_neg] at hneg
    exact neg_inj.mp hneg
  have hX_symm : X.IsSymm := Matrix.isSymm_diagonal _
  have hXsym_symm : X_sym.IsSymm := symBarrierGDStep_isSymm_of_isSymm Ydot F beta tau hX_symm
  have hXsym_eq : X_sym =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then -(3 / 4 : ℝ)
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 4
        else if i = 1 ∧ j = 1 then -(9 / 8)
        else if i = 2 ∧ j = 2 then -(37 / 12)
        else 0 := by
    rw [show X_sym = symBarrierGDStep Ydot F beta tau X from rfl, symBarrierGDStep_def, hG_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, tau] <;> norm_num
  have hXsym_pd : (-X_sym).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hXsym_symm.neg) fun v hv ↦ ?_
    rw [star_trivial]
    have hexp : v ⬝ᵥ (-X_sym) *ᵥ v =
        (v 0 / 2 - v 1 / 2) ^ 2 + (1 / 2 : ℝ) * (v 0) ^ 2 +
          (7 / 8 : ℝ) * (v 1) ^ 2 + (37 / 12 : ℝ) * (v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_three, hXsym_eq,
        Matrix.of_apply]
      norm_num
      ring
    rw [hexp]
    linarith [sq_nonneg (v 0 / 2 - v 1 / 2),
      fin3_quad_pos_of_diag_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num : (0 : ℝ) < 37 / 12) hv]
  have hfX : frobFitObj Ydot F X = 6 := by
    rw [frobFitObj_eq_trace_mul_transpose]
    simp [X, Ydot, F, Function.swap, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two]
    norm_num
  have hfXsym : frobFitObj Ydot F X_sym = 157 / 64 := by
    rw [frobFitObj_eq_trace_mul_transpose, hXsym_eq]
    simp [Ydot, F, Function.swap, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two]
    norm_num
  have hlogX : logBarrier X = Real.log 6 := by
    rw [logBarrier_def, hnegX, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hlogXsym : logBarrier X_sym = Real.log (925 / 384) := by
    rw [logBarrier_def]
    have hdet : (-X_sym).det = 925 / 384 := by
      rw [Matrix.det_fin_three]
      simp [hXsym_eq]
      norm_num
    rw [hdet]
  have hdesc : augmentedBarrierObj Ydot F beta X_sym < augmentedBarrierObj Ydot F beta X := by
    rw [augmentedBarrierObj_def, augmentedBarrierObj_def, hfX, hfXsym, hlogX, hlogXsym,
      show beta = 1 from rfl, one_mul, one_mul]
    have hlog_diff : Real.log 6 - Real.log (925 / 384) = Real.log (2304 / 925) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlog_ub : Real.log (2304 / 925) ≤ 2304 / 925 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  exact ⟨hpdX, hYF_nsym, hG_nsym, hXstep_nsym, hXstep_not_pd, hXsym_symm, hXsym_pd, hdesc⟩

end Witnesses

end Papers.arxiv_2401_12138
