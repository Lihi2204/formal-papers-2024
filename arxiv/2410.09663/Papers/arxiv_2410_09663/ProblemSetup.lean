module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.PDF
public import Papers.arxiv_2410_09663.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Problem Setup: Vectorized MPC Geometry, Well-Posedness, and Matrix-Normal Appendix

This module proves the Kronecker vectorization, positivity, uniqueness, Weierstrass existence, and
Appendix matrix-normal distribution results for Section III and the Appendix of Ali Vaziri and
Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks* (`arXiv:2410.09663v1`):

1. **Kronecker vectorization and MPC optimization analysis (`mpcStageCost_eq_vec_dotProduct`,
   `mpcStageCost_nonneg`, `mpcStageCost_eq_zero_iff`, `isMinOn_univ_mpcRolloutCost_iff_eq_zero`,
   `exists_isMinOn_mpcRolloutCost`)**: proves the exact identity between the matrix-trace MPC stage
   cost and the vectorized quadratic form with Kronecker weights `(I_m ⊗ R)⁻¹`, `(I_m ⊗ Q_U)⁻¹`,
   and `(I_m ⊗ Q_{ΔU})⁻¹`, establishes nonnegativity and zero-cost characterizations under
   positive-definite weights, proves unique global optimality of zero increments at a steady-state
   reference, and proves Weierstrass existence of global nonlinear CNN MPC minimizers over nonempty
   compact constraint sets.
2. **Appendix matrix-normal overview and normalization analysis (`literalAppendixPDFReal`)**:
   specializes the Lebesgue density, set-probability integral, row-stacking Gaussian pushforward,
   first and second matrix moments, and bilinear transformations of
   `TauCeti.Probability.matrixNormalMeasure` to `Fin n × Fin m` matrices, and proves both agreement
   at `n = m` and a concrete rectangular `(n, m) = (1, 2)` non-unit integral (`= 2 ≠ 1`) for the
   literal determinant-exponent formula printed in the Appendix.

## Main declarations (`Papers.arxiv_2410_09663.*`)

- Kronecker vectorization and MPC optimization well-posedness:
  `mpcStageCost_eq_vec_dotProduct`, `mpcStageCost_nonneg`, `mpcHorizonCost_nonneg`,
  `mpcRolloutCost_nonneg`, `mpcActiveRolloutCost_nonneg`, `mpcStageCost_eq_zero_iff`,
  `mpcHorizonCost_eq_zero_iff`, `mpcRolloutCost_zero_of_isSteadyState`,
  `mpcActiveRolloutCost_zero_of_isSteadyState`, `mpcActiveRolloutCost_eq_zero_iff_of_isSteadyState`,
  `mpcRolloutCost_eq_zero_iff_of_isSteadyState`, `isMinOn_univ_mpcRolloutCost_iff_eq_zero`,
  `continuous_mpcStageCost`, `continuous_mpcRolloutCost`, `exists_isMinOn_mpcRolloutCost`.
- Appendix matrix-normal overview and normalization exponent analysis:
  `matrixNormalPDFReal_fin_of_posDef`, `matrixNormalPDFReal_setIntegral_eq_measureReal`,
  `appendix_matrixNormal_pdf_overview`, `appendix_map_vec_transpose_matrixNormalMeasure`,
  `appendix_matrixNormal_moments`, `appendix_map_mul_mul_matrixNormalMeasure`,
  `literalAppendixPDFReal`, `literalAppendixPDFReal_eq_mul_matrixNormalPDFReal`,
  `integral_literalAppendixPDFReal_of_posDef`,
  `literalAppendixPDFReal_eq_matrixNormalPDFReal_of_eq`,
  `integral_literalAppendixPDFReal_eq_one_of_eq`, `integral_literalAppendixPDFReal_counterexample`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- Section III, Eqs. (2)–(3) (incremental-input model, MPC objective, and
  vectorized stage-cost display):
  `mpcStageCost_eq_vec_dotProduct`, `mpcStageCost_nonneg`, `mpcStageCost_eq_zero_iff`,
  `isMinOn_univ_mpcRolloutCost_iff_eq_zero`, `exists_isMinOn_mpcRolloutCost`.
- Appendix (matrix-normal distribution overview, moments, and conditioning):
  `matrixNormalPDFReal_fin_of_posDef`, `appendix_matrixNormal_pdf_overview`,
  `appendix_map_vec_transpose_matrixNormalMeasure`, `appendix_matrixNormal_moments`,
  `appendix_map_mul_mul_matrixNormalMeasure`, `literalAppendixPDFReal`,
  `integral_literalAppendixPDFReal_counterexample`.

## Formalization Notes

- **Appendix matrix-normal PDF determinant exponents**:
  For `X ∈ ℝ^{n × m}` with `Σ ∈ ℝ^{n × n}` and `Ψ ∈ ℝ^{m × m}` positive definite, the Appendix
  writes the normalizing factor `(2π)^{-nm/2} |Σ|^{-n/2} |Ψ|^{-m/2}`, swapping the exponents on
  `|Σ|` and `|Ψ|` relative to the standard matrix-normal normalization
  `(2π)^{-nm/2} |Σ|^{-m/2} |Ψ|^{-n/2}` (`TauCeti.Probability.matrixNormalPDFReal`). When `n = m`
  both expressions coincide (`literalAppendixPDFReal_eq_matrixNormalPDFReal_of_eq`), whereas for
  `(n, m) = (1, 2)`, `M = 0`, `Σ = 4 • I_1`, `Ψ = I_2`, the literal expression integrates to
  `2 ≠ 1` (`integral_literalAppendixPDFReal_counterexample`).
-/

public section

namespace Papers.arxiv_2410_09663

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped Kronecker Matrix

/-! ### Vectorization–Kronecker Identity and MPC Well-Posedness -/

section MPCOptimization

private lemma trace_transpose_mul_inv_mul_eq_vec {p m : ℕ}
    (W : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin m) ℝ) :
    (Zᵀ * W⁻¹ * Z).trace =
      Z.vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)⁻¹ *ᵥ Z.vec) := by
  rw [Matrix.inv_kronecker, inv_one, Matrix.vec_dotProduct_kronecker_mulVec_vec,
    Matrix.transpose_one, Matrix.mul_one]

/-- **Vectorization–Kronecker stage-cost identity**: the matrix-trace stage cost `mpcStageCost`
equals the sum of column-stacked quadratic forms weighted by `(I_m ⊗ R)⁻¹`, `(I_m ⊗ Q_U)⁻¹`, and
`(I_m ⊗ Q_{ΔU})⁻¹`. -/
theorem mpcStageCost_eq_vec_dotProduct {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageCost Xref Uref R QU QdU Xt Ut dUt =
      (Xt - Xref).vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R)⁻¹ *ᵥ (Xt - Xref).vec) +
        (Ut - Uref).vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU)⁻¹ *ᵥ (Ut - Uref).vec) +
        dUt.vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU)⁻¹ *ᵥ dUt.vec) := by
  rw [mpcStageCost_eq_add_trace, trace_transpose_mul_inv_mul_eq_vec R (Xt - Xref),
    trace_transpose_mul_inv_mul_eq_vec QU (Ut - Uref), trace_transpose_mul_inv_mul_eq_vec QdU dUt]

private lemma trace_transpose_mul_inv_mul_nonneg {p m : ℕ}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) (Z : Matrix (Fin p) (Fin m) ℝ) :
    0 ≤ (Zᵀ * W⁻¹ * Z).trace := by
  rw [trace_transpose_mul_inv_mul_eq_vec]
  simpa only [star_trivial] using
    (Matrix.PosDef.one.kronecker hW).inv.posSemidef.dotProduct_mulVec_nonneg Z.vec

private lemma trace_transpose_mul_inv_mul_eq_zero_iff {p m : ℕ}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) (Z : Matrix (Fin p) (Fin m) ℝ) :
    (Zᵀ * W⁻¹ * Z).trace = 0 ↔ Z = 0 := by
  rw [trace_transpose_mul_inv_mul_eq_vec]
  have hPD : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)⁻¹.PosDef :=
    (Matrix.PosDef.one.kronecker hW).inv
  constructor
  · intro h0
    by_contra hne
    have hvec_ne : Z.vec ≠ 0 := fun hv ↦ hne (Matrix.ext fun i j ↦ congrFun hv (j, i))
    have hpos : 0 < star Z.vec ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ W)⁻¹ *ᵥ Z.vec) :=
      hPD.dotProduct_mulVec_pos hvec_ne
    simp only [star_trivial] at hpos
    linarith
  · rintro rfl; simp

/-- Under positive-definite weighting matrices `R`, `QU`, `QdU`, `mpcStageCost` is nonnegative. -/
theorem mpcStageCost_nonneg {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    0 ≤ mpcStageCost Xref Uref R QU QdU Xt Ut dUt := by
  rw [mpcStageCost_eq_add_trace]
  exact add_nonneg
    (add_nonneg (trace_transpose_mul_inv_mul_nonneg hR (Xt - Xref))
      (trace_transpose_mul_inv_mul_nonneg hQU (Ut - Uref)))
    (trace_transpose_mul_inv_mul_nonneg hQdU dUt)

/-- Under positive-definite weighting matrices `R`, `QU`, `QdU`, `mpcHorizonCost` is nonnegative. -/
theorem mpcHorizonCost_nonneg {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    0 ≤ mpcHorizonCost Xref Uref R QU QdU X U dU := by
  rw [mpcHorizonCost_def]
  exact Finset.sum_nonneg fun t _ ↦ mpcStageCost_nonneg Xref Uref hR hQU hQdU (X t) (U t) (dU t)

/-- Under positive-definite weighting matrices `R`, `QU`, `QdU`, `mpcRolloutCost` is nonnegative. -/
theorem mpcRolloutCost_nonneg {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    0 ≤ mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w := by
  rw [mpcRolloutCost_def]
  exact mpcHorizonCost_nonneg Xref Uref hR hQU hQdU _ _ _

/-- Under positive-definite weighting matrices `R`, `QU`, `QdU`, `mpcActiveRolloutCost` is
nonnegative. -/
theorem mpcActiveRolloutCost_nonneg {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    0 ≤ mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w := by
  rw [mpcActiveRolloutCost_def]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (trace_transpose_mul_inv_mul_nonneg hR _) (trace_transpose_mul_inv_mul_nonneg hQU _))
    (Finset.sum_nonneg fun _ _ ↦ trace_transpose_mul_inv_mul_nonneg hQdU _)

/-- Under positive-definite weighting matrices `R`, `QU`, `QdU`, `mpcStageCost` vanishes if and only
if `Xt = Xref`, `Ut = Uref`, and `dUt = 0`. -/
theorem mpcStageCost_eq_zero_iff {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageCost Xref Uref R QU QdU Xt Ut dUt = 0 ↔
      Xt = Xref ∧ Ut = Uref ∧ dUt = 0 := by
  rw [mpcStageCost_eq_add_trace]
  have h1 := trace_transpose_mul_inv_mul_nonneg hR (Xt - Xref)
  have h2 := trace_transpose_mul_inv_mul_nonneg hQU (Ut - Uref)
  have h3 := trace_transpose_mul_inv_mul_nonneg hQdU dUt
  constructor
  · intro hsum
    have h12 : ((Xt - Xref)ᵀ * R⁻¹ * (Xt - Xref)).trace +
        ((Ut - Uref)ᵀ * QU⁻¹ * (Ut - Uref)).trace = 0 ∧
        (dUtᵀ * QdU⁻¹ * dUt).trace = 0 :=
      (add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3).mp hsum
    have h1_0 : ((Xt - Xref)ᵀ * R⁻¹ * (Xt - Xref)).trace = 0 ∧
        ((Ut - Uref)ᵀ * QU⁻¹ * (Ut - Uref)).trace = 0 :=
      (add_eq_zero_iff_of_nonneg h1 h2).mp h12.1
    exact ⟨sub_eq_zero.mp ((trace_transpose_mul_inv_mul_eq_zero_iff hR _).mp h1_0.1),
      sub_eq_zero.mp ((trace_transpose_mul_inv_mul_eq_zero_iff hQU _).mp h1_0.2),
      (trace_transpose_mul_inv_mul_eq_zero_iff hQdU _).mp h12.2⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- Under positive-definite weights, `mpcHorizonCost` vanishes iff every horizon stage matches
`(Xref, Uref, 0)`. -/
theorem mpcHorizonCost_eq_zero_iff {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    mpcHorizonCost Xref Uref R QU QdU X U dU = 0 ↔
      ∀ t : Fin (H + 1), X t = Xref ∧ U t = Uref ∧ dU t = 0 := by
  rw [mpcHorizonCost_def, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    mpcStageCost_nonneg Xref Uref hR hQU hQdU (X t) (U t) (dU t)]
  simp_rw [Finset.mem_univ, forall_true_left, mpcStageCost_eq_zero_iff Xref Uref hR hQU hQdU]

/-- At a steady-state reference `(Xref, Uref)`, starting from `(Xref, Uref, 0)` with zero control
increments `w = 0` achieves `mpcRolloutCost = 0`. -/
theorem mpcRolloutCost_zero_of_isSteadyState {n l m H : ℕ} {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) (R : Matrix (Fin n) (Fin n) ℝ)
    (QU QdU : Matrix (Fin l) (Fin l) ℝ) :
    mpcRolloutCost Θ Xref Uref R QU QdU Xref Uref 0 (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) = 0 := by
  rw [mpcRolloutCost_def, mpcHorizonCost_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [rolloutState_eq_of_isSteadyState hss t, rolloutControl_zero_seq, rolloutIncrement_zero_zero,
    mpcStageCost_eq_add_trace]
  simp

/-- At a steady-state reference `(Xref, Uref)`, `mpcActiveRolloutCost` at `w = 0` vanishes. -/
theorem mpcActiveRolloutCost_zero_of_isSteadyState {n l m H : ℕ} {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) (R : Matrix (Fin n) (Fin n) ℝ)
    (QU QdU : Matrix (Fin l) (Fin l) ℝ) :
    mpcActiveRolloutCost Θ Xref Uref R QU QdU Xref Uref
      (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) = 0 := by
  have h := mpcRolloutCost_zero_of_isSteadyState (H := H) hss R QU QdU
  rw [mpcRolloutCost_eq_active_add_const] at h
  simpa using h

/-- Under positive-definite weights and `Θ.IsSteadyState Xref Uref`, starting at `(Xref, Uref)` an
increment sequence `w` achieves `mpcActiveRolloutCost = 0` if and only if `w = 0`. -/
theorem mpcActiveRolloutCost_eq_zero_iff_of_isSteadyState {n l m H : ℕ}
    {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) {R : Matrix (Fin n) (Fin n) ℝ}
    {QU QdU : Matrix (Fin l) (Fin l) ℝ} (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcActiveRolloutCost Θ Xref Uref R QU QdU Xref Uref w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [mpcActiveRolloutCost_def] at h0
    have htrack_nonneg : 0 ≤ ∑ t : Fin (H + 1),
        (((rolloutState Θ Xref Uref w t - Xref)ᵀ * R⁻¹ *
            (rolloutState Θ Xref Uref w t - Xref)).trace +
          ((rolloutControl Uref w t - Uref)ᵀ * QU⁻¹ *
            (rolloutControl Uref w t - Uref)).trace) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg
        (trace_transpose_mul_inv_mul_nonneg hR _) (trace_transpose_mul_inv_mul_nonneg hQU _)
    have hw_nonneg : 0 ≤ ∑ s : Fin H, ((w s)ᵀ * QdU⁻¹ * w s).trace :=
      Finset.sum_nonneg fun _ _ ↦ trace_transpose_mul_inv_mul_nonneg hQdU _
    have hw_each := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      trace_transpose_mul_inv_mul_nonneg hQdU (w s)).mp
        ((add_eq_zero_iff_of_nonneg htrack_nonneg hw_nonneg).mp h0).2
    ext s i j
    have hws : w s = 0 :=
      (trace_transpose_mul_inv_mul_eq_zero_iff hQdU (w s)).mp (hw_each s (Finset.mem_univ s))
    simp [hws]
  · rintro rfl; exact mpcActiveRolloutCost_zero_of_isSteadyState hss R QU QdU

/-- Under positive-definite weights and `Θ.IsSteadyState Xref Uref`, starting from
`(Xref, Uref, 0)` an increment sequence `w` achieves `mpcRolloutCost = 0` if and only if `w = 0`. -/
theorem mpcRolloutCost_eq_zero_iff_of_isSteadyState {n l m H : ℕ}
    {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) {R : Matrix (Fin n) (Fin n) ℝ}
    {QU QdU : Matrix (Fin l) (Fin l) ℝ} (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcRolloutCost Θ Xref Uref R QU QdU Xref Uref 0 w = 0 ↔ w = 0 := by
  rw [mpcRolloutCost_eq_active_add_const]
  simp [mpcActiveRolloutCost_eq_zero_iff_of_isSteadyState hss hR hQU hQdU]

/-- **Unique global MPC minimizer at a steady-state reference**: if `Θ.IsSteadyState Xref Uref` and
`R`, `QU`, `QdU` are positive definite, then starting from `(Xref, Uref, dU₀)` the zero increment
sequence `w = 0` is the unique global minimizer of `mpcRolloutCost` on `Set.univ`. -/
theorem isMinOn_univ_mpcRolloutCost_iff_eq_zero {n l m H : ℕ} {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) {R : Matrix (Fin n) (Fin n) ℝ}
    {QU QdU : Matrix (Fin l) (Fin l) ℝ} (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (dU₀ : Matrix (Fin l) (Fin m) ℝ) (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU Xref Uref dU₀) Set.univ w ↔ w = 0 := by
  rw [isMinOn_mpcRolloutCost_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : mpcActiveRolloutCost Θ Xref Uref R QU QdU Xref Uref w ≤
        mpcActiveRolloutCost Θ Xref Uref R QU QdU Xref Uref 0 := hmin (Set.mem_univ 0)
    rw [mpcActiveRolloutCost_zero_of_isSteadyState hss R QU QdU] at hle
    exact (mpcActiveRolloutCost_eq_zero_iff_of_isSteadyState hss hR hQU hQdU w).mp
      (le_antisymm hle (mpcActiveRolloutCost_nonneg Θ Xref Uref hR hQU hQdU Xref Uref w))
  · rintro rfl w' _
    rw [mpcActiveRolloutCost_zero_of_isSteadyState hss R QU QdU]
    exact mpcActiveRolloutCost_nonneg Θ Xref Uref hR hQU hQdU Xref Uref w'

/-- Joint continuity of `mpcStageCost` in `(Xt, Ut, dUt)`. -/
theorem continuous_mpcStageCost {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ) :
    Continuous fun p :
        Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦
      mpcStageCost Xref Uref R QU QdU p.1 p.2.1 p.2.2 := by
  have hquad {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) :
      Continuous fun Z : Matrix (Fin p) (Fin m) ℝ ↦ (Zᵀ * W⁻¹ * Z).trace :=
    (((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_trace)
  have hfun : (fun p :
      Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦
      mpcStageCost Xref Uref R QU QdU p.1 p.2.1 p.2.2) =
      fun p ↦ ((p.1 - Xref)ᵀ * R⁻¹ * (p.1 - Xref)).trace +
        ((p.2.1 - Uref)ᵀ * QU⁻¹ * (p.2.1 - Uref)).trace +
        (p.2.2ᵀ * QdU⁻¹ * p.2.2).trace :=
    funext fun p ↦ mpcStageCost_eq_add_trace Xref Uref R QU QdU p.1 p.2.1 p.2.2
  rw [hfun]
  exact (((hquad R).comp (continuous_fst.sub continuous_const)).add
    ((hquad QU).comp ((continuous_fst.comp continuous_snd).sub continuous_const))).add
    ((hquad QdU).comp (continuous_snd.comp continuous_snd))

/-- Whenever `Θ.act` is continuous, the nonlinear CNN MPC rollout objective `mpcRolloutCost` is
continuous on `Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
theorem continuous_mpcRolloutCost {n l m : ℕ} (H : ℕ)
    (Θ : SpatiotemporalConvNet n l m) (hact : Continuous Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ) :
    Continuous (mpcRolloutCost (H := H) Θ Xref Uref R QU QdU X₀ U₀ dU₀) := by
  have hquad {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ)
      {f : (Fin H → Matrix (Fin l) (Fin m) ℝ) → Matrix (Fin p) (Fin m) ℝ} (hf : Continuous f) :
      Continuous fun w ↦ ((f w)ᵀ * W⁻¹ * f w).trace :=
    ((hf.matrix_transpose.matrix_mul continuous_const).matrix_mul hf).matrix_trace
  have hfun : mpcRolloutCost (H := H) Θ Xref Uref R QU QdU X₀ U₀ dU₀ =
      fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦
        ∑ t : Fin (H + 1),
          (((rolloutState Θ X₀ U₀ w t - Xref)ᵀ * R⁻¹ * (rolloutState Θ X₀ U₀ w t - Xref)).trace +
            ((rolloutControl U₀ w t - Uref)ᵀ * QU⁻¹ * (rolloutControl U₀ w t - Uref)).trace +
            ((rolloutIncrement dU₀ w t)ᵀ * QdU⁻¹ * rolloutIncrement dU₀ w t).trace) := by
    funext w
    rw [mpcRolloutCost_def, mpcHorizonCost_def]
    exact Finset.sum_congr rfl fun t _ ↦ mpcStageCost_eq_add_trace Xref Uref R QU QdU _ _ _
  rw [hfun]
  exact continuous_finsetSum _ fun t _ ↦
    ((hquad R ((continuous_rolloutState Θ hact X₀ U₀ t).sub continuous_const)).add
      (hquad QU ((continuous_rolloutControl U₀ t).sub continuous_const))).add
      (hquad QdU (continuous_rolloutIncrement dU₀ t))

/-- **Weierstrass global minimizer existence for nonlinear CNN MPC**: if `Θ.act` is continuous and
`S` is a nonempty compact set of control-increment sequences, then `mpcRolloutCost` attains a global
minimum on `S`. -/
theorem exists_isMinOn_mpcRolloutCost {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Continuous Θ.act)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    ∃ wStar ∈ S, IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar :=
  hS_comp.exists_isMinOn hS_ne
    (continuous_mpcRolloutCost H Θ hact Xref Uref R QU QdU X₀ U₀ dU₀).continuousOn

end MPCOptimization

/-! ### Matrix-Normal Trace, Density, and Moment Helpers -/

section MatrixNormalMomentsHelpers

private lemma trace_inv_mul_sub_mul_inv_mul_transpose_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M X : Matrix ι κ ℝ)
    (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace = (V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace := by
  rw [Matrix.mul_assoc (U⁻¹ * (X - M)), Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (M X : Matrix ι κ ℝ) (hV : V.PosDef) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace =
      (X - M).vec ⬝ᵥ ((V ⊗ₖ U)⁻¹ *ᵥ (X - M).vec) := by
  rw [trace_inv_mul_sub_mul_inv_mul_transpose_eq, Matrix.inv_kronecker,
    hV.isHermitian.isSymm.inv.vec_dotProduct_kronecker_mulVec_vec,
    Matrix.mul_assoc V⁻¹, Matrix.mul_assoc V⁻¹, Matrix.trace_mul_comm]

lemma trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec_transpose {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (M X : Matrix ι κ ℝ) (hU : U.PosDef) :
    (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace =
      (X - M)ᵀ.vec ⬝ᵥ ((U ⊗ₖ V)⁻¹ *ᵥ (X - M)ᵀ.vec) := by
  rw [Matrix.inv_kronecker, hU.isHermitian.isSymm.inv.vec_dotProduct_kronecker_mulVec_vec,
    Matrix.transpose_transpose, Matrix.mul_assoc U⁻¹, Matrix.mul_assoc U⁻¹, Matrix.trace_mul_comm]

lemma log_matrixNormalPDFReal_of_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (M X : Matrix ι κ ℝ) (hU : U.PosDef) (hV : V.PosDef) :
    Real.log (matrixNormalPDFReal M U V X) =
      Real.log ((2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
          U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2)) -
        (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace / 2 := by
  have hdetU := hU.det_pos
  have hdetV := hV.det_pos
  rw [matrixNormalPDFReal_of_posDef M X hU hV,
    ← trace_inv_mul_sub_mul_inv_mul_transpose_eq M X U V,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma matrixNormalPDFReal_self_of_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (M : Matrix ι κ ℝ) (hU : U.PosDef) (hV : V.PosDef) :
    matrixNormalPDFReal M U V M =
      (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
        U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2) := by
  rw [matrixNormalPDFReal_of_posDef M M hU hV]
  simp

lemma matrixNormalPDFReal_le_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (M X : Matrix ι κ ℝ) (hU : U.PosDef) (hV : V.PosDef) :
    matrixNormalPDFReal M U V X ≤ matrixNormalPDFReal M U V M := by
  have hdetU := hU.det_pos
  have hdetV := hV.det_pos
  have hquad_nn : 0 ≤ (V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace := by
    rw [← trace_inv_mul_sub_mul_inv_mul_transpose_eq M X U V,
      trace_inv_mul_sub_mul_inv_mul_transpose_eq_vec M X hV]
    have hpsd : (V ⊗ₖ U)⁻¹.PosSemidef := (hV.kronecker hU).inv.posSemidef
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (X - M).vec
  rw [matrixNormalPDFReal_of_posDef M X hU hV, matrixNormalPDFReal_self_of_posDef M hU hV]
  have hexp : Real.exp (-(V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hc : 0 ≤ (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card κ) / 2) *
      U.det ^ (-(Fintype.card κ : ℝ) / 2) * V.det ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  nlinarith

lemma map_vec_transpose_matrixNormalMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (matrixNormalMeasure M U V).map (fun X ↦ WithLp.toLp 2 Xᵀ.vec) =
      multivariateGaussian (WithLp.toLp 2 Mᵀ.vec) (U ⊗ₖ V) := by
  have hcomp : (fun X : Matrix ι κ ℝ ↦ WithLp.toLp 2 Xᵀ.vec) =
      (fun Y : Matrix κ ι ℝ ↦ WithLp.toLp 2 Y.vec) ∘ Matrix.transpose := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_transpose_matrixNormalMeasure, map_vec_matrixNormalMeasure Mᵀ hV hU]

section MatrixNormMoments
open scoped Matrix.Norms.Elementwise

private lemma integral_matrix_apply {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [Fintype κ] {f : Ω → Matrix ι κ ℝ}
    (hf : ∀ i j, Integrable (fun ω ↦ f ω i j) μ) (i : ι) (j : κ) :
    (∫ ω, f ω ∂μ) i j = ∫ ω, f ω i j ∂μ := by
  let g : Ω → ι → κ → ℝ := f
  have h1 := eval_integral (f := g) (fun a ↦ integrable_pi_iff.mpr fun b ↦ hf a b) i
  have h2 := eval_integral (f := fun ω ↦ g ω i) (fun b ↦ hf i b) j
  exact (congrFun h1 j).trans h2

lemma integral_matrixNormalMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    ∫ X, X ∂matrixNormalMeasure M U V = M := by
  ext i j
  rw [integral_matrix_apply (fun a b ↦ (memLp_apply_matrixNormalMeasure M U V a b 1).integrable
    le_rfl), integral_apply_matrixNormalMeasure]

lemma integral_sub_mul_transpose_matrixNormalMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, (X - M) * (X - M)ᵀ ∂matrixNormalMeasure M U V = V.trace • U := by
  have hterm (a b : ι) (j : κ) :
      Integrable (fun X : Matrix ι κ ℝ ↦ (X a j - M a j) * (X b j - M b j))
        (matrixNormalMeasure M U V) := by
    have h1 : MemLp (fun X : Matrix ι κ ℝ ↦ X a j - M a j) 2 (matrixNormalMeasure M U V) :=
      (memLp_apply_matrixNormalMeasure M U V a j 2).sub (memLp_const _)
    have h2 : MemLp (fun X : Matrix ι κ ℝ ↦ X b j - M b j) 2 (matrixNormalMeasure M U V) :=
      (memLp_apply_matrixNormalMeasure M U V b j 2).sub (memLp_const _)
    exact h1.integrable_mul h2
  have hentry (a b : ι) :
      Integrable (fun X : Matrix ι κ ℝ ↦ ((X - M) * (X - M)ᵀ) a b)
        (matrixNormalMeasure M U V) := by
    have heq : (fun X : Matrix ι κ ℝ ↦ ((X - M) * (X - M)ᵀ) a b) =
        fun X ↦ ∑ j : κ, (X a j - M a j) * (X b j - M b j) := by
      funext X; simp [Matrix.mul_apply]
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦ hterm a b j
  ext i k
  rw [integral_matrix_apply hentry i k]
  have hmul : (fun X : Matrix ι κ ℝ ↦ ((X - M) * (X - M)ᵀ) i k) =
      fun X ↦ ∑ j : κ, (X i j - M i j) * (X k j - M k j) := by
    funext X; simp [Matrix.mul_apply]
  rw [hmul, integral_finsetSum _ fun j _ ↦ hterm i k j]
  have hcov (j : κ) :
      ∫ X, (X i j - M i j) * (X k j - M k j) ∂matrixNormalMeasure M U V = U i k * V j j := by
    have hi2 : MemLp (fun X : Matrix ι κ ℝ ↦ X i j) 2 (matrixNormalMeasure M U V) :=
      memLp_apply_matrixNormalMeasure M U V i j 2
    have hk2 : MemLp (fun X : Matrix ι κ ℝ ↦ X k j) 2 (matrixNormalMeasure M U V) :=
      memLp_apply_matrixNormalMeasure M U V k j 2
    have hi1 := (memLp_apply_matrixNormalMeasure M U V i j 1).integrable le_rfl
    have hk1 := (memLp_apply_matrixNormalMeasure M U V k j 1).integrable le_rfl
    have hik : Integrable (fun X : Matrix ι κ ℝ ↦ X i j * X k j) (matrixNormalMeasure M U V) :=
      hi2.integrable_mul hk2
    have h := covariance_matrixNormalMeasure M hU hV i k j j
    rw [covariance_eq_sub hi2 hk2,
      integral_apply_matrixNormalMeasure, integral_apply_matrixNormalMeasure] at h
    simp only [Pi.mul_apply] at h
    rw [← h]
    have hexp : ∫ X, (X i j - M i j) * (X k j - M k j) ∂matrixNormalMeasure M U V =
        ∫ X, (X i j * X k j - M i j * X k j - X i j * M k j + M i j * M k j)
          ∂matrixNormalMeasure M U V := by
      congr 1; funext X; ring
    have hsub1 : Integrable (fun X : Matrix ι κ ℝ ↦ X i j * X k j - M i j * X k j)
        (matrixNormalMeasure M U V) := hik.sub (hk1.const_mul _)
    have hsub2 : Integrable (fun X : Matrix ι κ ℝ ↦ X i j * X k j - M i j * X k j - X i j * M k j)
        (matrixNormalMeasure M U V) := hsub1.sub (hi1.mul_const _)
    rw [hexp, integral_add hsub2 (integrable_const _),
      integral_sub hsub1 (hi1.mul_const _),
      integral_sub hik (hk1.const_mul _), integral_const_mul, integral_mul_const,
      integral_const, probReal_univ, one_smul, integral_apply_matrixNormalMeasure,
      integral_apply_matrixNormalMeasure]
    ring
  simp_rw [hcov]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (U i k) (V j j)

lemma integral_transpose_mul_sub_matrixNormalMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, (X - M)ᵀ * (X - M) ∂matrixNormalMeasure M U V = U.trace • V := by
  have h := integral_sub_mul_transpose_matrixNormalMeasure Mᵀ hV hU
  rw [← map_transpose_matrixNormalMeasure M U V] at h
  have hentry (p q : κ) :
      Integrable (fun X : Matrix ι κ ℝ ↦ ((X - M)ᵀ * (X - M)) p q)
        (matrixNormalMeasure M U V) := by
    have heq : (fun X : Matrix ι κ ℝ ↦ ((X - M)ᵀ * (X - M)) p q) =
        fun X ↦ ∑ i : ι, (X i p - M i p) * (X i q - M i q) := by
      funext X; simp [Matrix.mul_apply]
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have h1 : MemLp (fun X : Matrix ι κ ℝ ↦ X i p - M i p) 2 (matrixNormalMeasure M U V) :=
      (memLp_apply_matrixNormalMeasure M U V i p 2).sub (memLp_const _)
    have h2 : MemLp (fun X : Matrix ι κ ℝ ↦ X i q - M i q) 2 (matrixNormalMeasure M U V) :=
      (memLp_apply_matrixNormalMeasure M U V i q 2).sub (memLp_const _)
    exact h1.integrable_mul h2
  have hentryT (p q : κ) :
      Integrable (fun Y : Matrix κ ι ℝ ↦ ((Y - Mᵀ) * (Y - Mᵀ)ᵀ) p q)
        ((matrixNormalMeasure M U V).map Matrix.transpose) := by
    rw [map_transpose_matrixNormalMeasure]
    have heq : (fun Y : Matrix κ ι ℝ ↦ ((Y - Mᵀ) * (Y - Mᵀ)ᵀ) p q) =
        fun Y ↦ ∑ i : ι, (Y p i - Mᵀ p i) * (Y q i - Mᵀ q i) := by
      funext Y; simp [Matrix.mul_apply]
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have h1 : MemLp (fun Y : Matrix κ ι ℝ ↦ Y p i - Mᵀ p i) 2 (matrixNormalMeasure Mᵀ V U) :=
      (memLp_apply_matrixNormalMeasure Mᵀ V U p i 2).sub (memLp_const _)
    have h2 : MemLp (fun Y : Matrix κ ι ℝ ↦ Y q i - Mᵀ q i) 2 (matrixNormalMeasure Mᵀ V U) :=
      (memLp_apply_matrixNormalMeasure Mᵀ V U q i 2).sub (memLp_const _)
    exact h1.integrable_mul h2
  ext a b
  have hab := congrFun (congrFun h a) b
  have hcont : Continuous fun Y : Matrix κ ι ℝ ↦ ((Y - Mᵀ) * (Y - Mᵀ)ᵀ) a b := by
    simp only [Matrix.mul_apply]; fun_prop
  rw [integral_matrix_apply hentryT a b,
    integral_map (by fun_prop) hcont.aestronglyMeasurable] at hab
  rw [integral_matrix_apply hentry a b]
  simpa only [← Matrix.transpose_sub, Matrix.transpose_transpose] using hab

end MatrixNormMoments

end MatrixNormalMomentsHelpers

/-! ### Appendix Matrix-Normal Overview and PDF Exponent Discrepancy Analysis -/

section AppendixMatrixNormal

/-- Explicit row-first trace formula for `matrixNormalPDFReal` on `Matrix (Fin n) (Fin m) ℝ` with
positive-definite row covariance `U` and column covariance `Ψ`, exhibiting the corrected
normalizing exponents `|U|^{-m/2} |Ψ|^{-n/2}`. -/
theorem matrixNormalPDFReal_fin_of_posDef {n m : ℕ} (M X : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef) :
    matrixNormalPDFReal M U Ψ X =
      (2 * Real.pi) ^ (-((n : ℝ) * m) / 2) * U.det ^ (-(m : ℝ) / 2) * Ψ.det ^ (-(n : ℝ) / 2) *
        Real.exp (-(U⁻¹ * (X - M) * Ψ⁻¹ * (X - M)ᵀ).trace / 2) := by
  rw [matrixNormalPDFReal_of_posDef M X hU hΨ,
    ← trace_inv_mul_sub_mul_inv_mul_transpose_eq M X U Ψ]
  simp [Fintype.card_fin]

/-- For positive-definite covariances `U` and `Ψ` and any measurable subset
`S : Set (Matrix (Fin n) (Fin m) ℝ)`, the probability `(matrixNormalMeasure M U Ψ).real S` equals
the Lebesgue set integral `∫ X in S, matrixNormalPDFReal M U Ψ X`. -/
theorem matrixNormalPDFReal_setIntegral_eq_measureReal {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef)
    {S : Set (Matrix (Fin n) (Fin m) ℝ)} (hS : MeasurableSet S) :
    (matrixNormalMeasure M U Ψ).real S = ∫ X in S, matrixNormalPDFReal M U Ψ X := by
  rw [Measure.real_def, matrixNormalMeasure_eq_withDensity M hU hΨ, withDensity_apply _ hS]
  simp_rw [← toReal_matrixNormalPDF]
  rw [integral_toReal (measurable_matrixNormalPDF M U Ψ).aemeasurable
    (ae_of_all _ fun X ↦ matrixNormalPDF_lt_top M U Ψ X)]

/-- Summary of the three probability-density properties stated in the Appendix for
`matrixNormalPDFReal M U Ψ` on `Matrix (Fin n) (Fin m) ℝ`: nonnegativity, unit total integral, and
set-probability integration over measurable sets. -/
theorem appendix_matrixNormal_pdf_overview {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef) :
    (∀ X, 0 ≤ matrixNormalPDFReal M U Ψ X) ∧
      (∫ X, matrixNormalPDFReal M U Ψ X = 1) ∧
      (∀ S : Set (Matrix (Fin n) (Fin m) ℝ), MeasurableSet S →
        (matrixNormalMeasure M U Ψ).real S = ∫ X in S, matrixNormalPDFReal M U Ψ X) :=
  ⟨matrixNormalPDFReal_nonneg M U Ψ, integral_matrixNormalPDFReal_eq_one M hU hΨ,
    fun _ hS ↦ matrixNormalPDFReal_setIntegral_eq_measureReal M hU hΨ hS⟩

/-- Row-stacking vectorization `X ↦ WithLp.toLp 2 Xᵀ.vec` pushes `matrixNormalMeasure M U Ψ` on
`Matrix (Fin n) (Fin m) ℝ` to `multivariateGaussian (WithLp.toLp 2 Mᵀ.vec) (U ⊗ₖ Ψ)`. -/
theorem appendix_map_vec_transpose_matrixNormalMeasure {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosSemidef) (hΨ : Ψ.PosSemidef) :
    (matrixNormalMeasure M U Ψ).map (fun X ↦ WithLp.toLp 2 Xᵀ.vec) =
      multivariateGaussian (WithLp.toLp 2 Mᵀ.vec) (U ⊗ₖ Ψ) :=
  map_vec_transpose_matrixNormalMeasure M hU hΨ

section MomentsOverview
open scoped Matrix.Norms.Elementwise

/-- First- and centered second-moment identities for `matrixNormalMeasure M U Ψ` on
`Matrix (Fin n) (Fin m) ℝ`: `E[X] = M`, `E[(X - M)(X - M)ᵀ] = tr(Ψ) U`, and
`E[(X - M)ᵀ(X - M)] = tr(U) Ψ`. -/
theorem appendix_matrixNormal_moments {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosSemidef) (hΨ : Ψ.PosSemidef) :
    (∫ X, X ∂matrixNormalMeasure M U Ψ = M) ∧
      (∫ X, (X - M) * (X - M)ᵀ ∂matrixNormalMeasure M U Ψ = Ψ.trace • U) ∧
      (∫ X, (X - M)ᵀ * (X - M) ∂matrixNormalMeasure M U Ψ = U.trace • Ψ) :=
  ⟨integral_matrixNormalMeasure M U Ψ,
    integral_sub_mul_transpose_matrixNormalMeasure M hU hΨ,
    integral_transpose_mul_sub_matrixNormalMeasure M hU hΨ⟩

end MomentsOverview

/-- Linear two-sided transformation `X ↦ A * X * B` pushes `matrixNormalMeasure M U Ψ` on
`Matrix (Fin n) (Fin m) ℝ` to `matrixNormalMeasure (A * M * B) (A * U * Aᵀ) (Bᵀ * Ψ * B)`. -/
theorem appendix_map_mul_mul_matrixNormalMeasure {n m r s : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosSemidef) (hΨ : Ψ.PosSemidef)
    (A : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin m) (Fin s) ℝ) :
    (matrixNormalMeasure M U Ψ).map (fun X ↦ A * X * B) =
      matrixNormalMeasure (A * M * B) (A * U * Aᵀ) (Bᵀ * Ψ * B) := by
  simpa only [add_zero] using map_mul_mul_add_matrixNormalMeasure M hU hΨ A B 0

/-- Literal PDF expression printed in the Appendix with normalizing exponents `|U|^{-n/2}` and
`|Ψ|^{-m/2}` on `Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def literalAppendixPDFReal {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((n : ℝ) * m) / 2) * U.det ^ (-(n : ℝ) / 2) * Ψ.det ^ (-(m : ℝ) / 2) *
    Real.exp (-(U⁻¹ * (X - M) * Ψ⁻¹ * (X - M)ᵀ).trace / 2)

lemma literalAppendixPDFReal_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    literalAppendixPDFReal M U Ψ X =
      (2 * Real.pi) ^ (-((n : ℝ) * m) / 2) * U.det ^ (-(n : ℝ) / 2) * Ψ.det ^ (-(m : ℝ) / 2) *
        Real.exp (-(U⁻¹ * (X - M) * Ψ⁻¹ * (X - M)ᵀ).trace / 2) := by rfl

/-- For positive-definite `U` and `Ψ`, `literalAppendixPDFReal M U Ψ X` differs from the true
Lebesgue density `matrixNormalPDFReal M U Ψ X` by the constant determinant ratio
`|U|^{(m - n)/2} |Ψ|^{(n - m)/2}`. -/
theorem literalAppendixPDFReal_eq_mul_matrixNormalPDFReal {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef) (X : Matrix (Fin n) (Fin m) ℝ) :
    literalAppendixPDFReal M U Ψ X =
      (U.det ^ (((m : ℝ) - n) / 2) * Ψ.det ^ (((n : ℝ) - m) / 2)) *
        matrixNormalPDFReal M U Ψ X := by
  rw [literalAppendixPDFReal_def, matrixNormalPDFReal_fin_of_posDef M X hU hΨ]
  have hU_exp : U.det ^ (((m : ℝ) - n) / 2) * U.det ^ (-(m : ℝ) / 2) =
      U.det ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_add hU.det_pos]; congr 1; ring
  have hΨ_exp : Ψ.det ^ (((n : ℝ) - m) / 2) * Ψ.det ^ (-(n : ℝ) / 2) =
      Ψ.det ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add hΨ.det_pos]; congr 1; ring
  calc
    (2 * Real.pi) ^ (-((n : ℝ) * m) / 2) * U.det ^ (-(n : ℝ) / 2) * Ψ.det ^ (-(m : ℝ) / 2) *
        Real.exp (-(U⁻¹ * (X - M) * Ψ⁻¹ * (X - M)ᵀ).trace / 2)
      = (2 * Real.pi) ^ (-((n : ℝ) * m) / 2) *
          (U.det ^ (((m : ℝ) - n) / 2) * U.det ^ (-(m : ℝ) / 2)) *
          (Ψ.det ^ (((n : ℝ) - m) / 2) * Ψ.det ^ (-(n : ℝ) / 2)) *
          Real.exp (-(U⁻¹ * (X - M) * Ψ⁻¹ * (X - M)ᵀ).trace / 2) := by rw [hU_exp, hΨ_exp]
    _ = (U.det ^ (((m : ℝ) - n) / 2) * Ψ.det ^ (((n : ℝ) - m) / 2)) *
          ((2 * Real.pi) ^ (-((n : ℝ) * m) / 2) * U.det ^ (-(m : ℝ) / 2) *
            Ψ.det ^ (-(n : ℝ) / 2) *
            Real.exp (-(U⁻¹ * (X - M) * Ψ⁻¹ * (X - M)ᵀ).trace / 2)) := by ring

/-- Exact closed-form integral of `literalAppendixPDFReal` for positive-definite `U` and `Ψ`:
`∫ X, literalAppendixPDFReal M U Ψ X = |U|^{(m - n)/2} |Ψ|^{(n - m)/2}`. -/
theorem integral_literalAppendixPDFReal_of_posDef {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef) :
    ∫ X, literalAppendixPDFReal M U Ψ X =
      U.det ^ (((m : ℝ) - n) / 2) * Ψ.det ^ (((n : ℝ) - m) / 2) := by
  simp_rw [literalAppendixPDFReal_eq_mul_matrixNormalPDFReal M hU hΨ]
  rw [integral_const_mul, integral_matrixNormalPDFReal_eq_one M hU hΨ, mul_one]

/-- When `n = m` and `U`, `Ψ` are positive definite, `literalAppendixPDFReal` coincides pointwise
with `matrixNormalPDFReal`. -/
theorem literalAppendixPDFReal_eq_matrixNormalPDFReal_of_eq {n m : ℕ} (hnm : n = m)
    (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef) (X : Matrix (Fin n) (Fin m) ℝ) :
    literalAppendixPDFReal M U Ψ X = matrixNormalPDFReal M U Ψ X := by
  subst hnm
  rw [literalAppendixPDFReal_eq_mul_matrixNormalPDFReal M hU hΨ]
  simp

/-- When `n = m` and `U`, `Ψ` are positive definite, `literalAppendixPDFReal` integrates to `1`. -/
theorem integral_literalAppendixPDFReal_eq_one_of_eq {n m : ℕ} (hnm : n = m)
    (M : Matrix (Fin n) (Fin m) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} {Ψ : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hΨ : Ψ.PosDef) :
    ∫ X, literalAppendixPDFReal M U Ψ X = 1 := by
  subst hnm
  rw [integral_literalAppendixPDFReal_of_posDef M hU hΨ]
  simp

/-- **Rectangular counterexample to the literal Appendix PDF normalization**: at `(n, m) = (1, 2)`,
`M = 0`, `U = 4 • I_1`, and `Ψ = I_2`, both `U` and `Ψ` are positive definite and
`matrixNormalPDFReal` integrates to `1`, whereas `literalAppendixPDFReal` integrates to `2 ≠ 1`. -/
theorem integral_literalAppendixPDFReal_counterexample :
    ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (∫ X, literalAppendixPDFReal (0 : Matrix (Fin 1) (Fin 2) ℝ)
        ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) X = 2) ∧
      (∫ X, literalAppendixPDFReal (0 : Matrix (Fin 1) (Fin 2) ℝ)
        ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) X ≠ 1) ∧
      (∫ X, matrixNormalPDFReal (0 : Matrix (Fin 1) (Fin 2) ℝ)
        ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) X = 1) := by
  have hU : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hΨ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hint_lit : ∫ X, literalAppendixPDFReal (0 : Matrix (Fin 1) (Fin 2) ℝ)
      ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) X = 2 := by
    rw [integral_literalAppendixPDFReal_of_posDef _ hU hΨ]
    have hdetU : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = (2 : ℝ) ^ (2 : ℕ) := by
      rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one]; norm_num
    rw [hdetU, Matrix.det_one, Real.one_rpow, mul_one, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨hU, hΨ, hint_lit, by rw [hint_lit]; norm_num,
    integral_matrixNormalPDFReal_eq_one _ hU hΨ⟩

end AppendixMatrixNormal

section MatrixNormalCondPDFHelpers

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped Kronecker Matrix

theorem gaussianCondCov_eq_sub_transpose_of_isSymm {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hS : S.IsSymm) (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    S.gaussianCondCov = S.submatrix Sum.inl Sum.inl -
      S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        (S.submatrix Sum.inl Sum.inr)ᵀ := by
  rw [S.gaussianCondCov_of_posDef hS₂₂]
  have h21 : S.submatrix Sum.inr Sum.inl = (S.submatrix Sum.inl Sum.inr)ᵀ := by
    ext i j; exact hS.apply (Sum.inl j) (Sum.inr i)
  rw [h21]

theorem gaussianCondCov_ne_add_transpose_of_posDef {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hS : S.IsSymm) (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef)
    (hS₁₂ : S.submatrix Sum.inl Sum.inr ≠ 0) :
    S.gaussianCondCov ≠ S.submatrix Sum.inl Sum.inl +
      S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        (S.submatrix Sum.inl Sum.inr)ᵀ := by
  intro heq
  rw [gaussianCondCov_eq_sub_transpose_of_isSymm hS hS₂₂] at heq
  set A := S.submatrix Sum.inl Sum.inr
  set B := S.submatrix Sum.inr Sum.inr
  have hzero : A * B⁻¹ * Aᵀ = 0 := by
    ext i j
    have hij := congrFun (congrFun heq i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hij ⊢
    linarith
  have hne : ∃ i j, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS₁₂ (Matrix.ext fun i j ↦ hall i j)
  rcases hne with ⟨i, j, hij⟩
  let v : ι₂ → ℝ := fun k ↦ A i k
  have hv : v ≠ 0 := fun h0 ↦ hij (congrFun h0 j)
  have hpos : 0 < star v ⬝ᵥ (B⁻¹ *ᵥ v) := hS₂₂.inv.dotProduct_mulVec_pos hv
  have hdiag : (A * B⁻¹ * Aᵀ) i i = star v ⬝ᵥ (B⁻¹ *ᵥ v) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
      star_trivial, v, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h0 : (A * B⁻¹ * Aᵀ) i i = 0 := by rw [hzero]; rfl
  linarith

/-- Matrix-normal conditional mean `M₁ + U₁₂ U₂₂⁺ (X₂ - M₂)` of the upper row block given the
lower row block `X₂`. -/
noncomputable def matrixNormalCondMean {ι₁ ι₂ κ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (X₂ : Matrix ι₂ κ ℝ) : Matrix ι₁ κ ℝ :=
  M.submatrix Sum.inl id +
    U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
      (X₂ - M.submatrix Sum.inr id)

theorem matrixNormalCondMean_def {ι₁ ι₂ κ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (X₂ : Matrix ι₂ κ ℝ) :
    matrixNormalCondMean M U X₂ =
      M.submatrix Sum.inl id +
        U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          (X₂ - M.submatrix Sum.inr id) := by rfl

theorem matrixNormalCondMean_of_posDef {ι₁ ι₂ κ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hU₂₂ : (U.submatrix Sum.inr Sum.inr).PosDef) (X₂ : Matrix ι₂ κ ℝ) :
    matrixNormalCondMean M U X₂ =
      M.submatrix Sum.inl id +
        U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr)⁻¹ *
          (X₂ - M.submatrix Sum.inr id) := by
  rw [matrixNormalCondMean_def, Matrix.covariancePseudoInverse_of_posDef hU₂₂]

theorem matrixNormalPDFReal_fromRows_eq_mul {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosDef) (hV : V.PosDef)
    (X₁ : Matrix ι₁ κ ℝ) (X₂ : Matrix ι₂ κ ℝ) :
    matrixNormalPDFReal M U V (Matrix.fromRows X₁ X₂) =
      matrixNormalPDFReal (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V X₂ *
        matrixNormalPDFReal (matrixNormalCondMean M U X₂) U.gaussianCondCov V X₁ := by
  let U₁₁ := U.submatrix Sum.inl Sum.inl
  let U₁₂ := U.submatrix Sum.inl Sum.inr
  let U₂₁ := U.submatrix Sum.inr Sum.inl
  let U₂₂ := U.submatrix Sum.inr Sum.inr
  let S := U.gaussianCondCov
  have hU₂₂ : U₂₂.PosDef := hU.submatrix Sum.inr_injective
  have hS : S.PosDef := hU.gaussianCondCov
  let A : Matrix ι₁ ι₂ ℝ := U₁₂ * U₂₂⁻¹
  let L : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks 1 A 0 1
  let Linv : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks 1 (-A) 0 1
  have hU₂₁ : U₂₁ = U₁₂ᵀ := by ext i j; exact (hU.isHermitian.apply _ _).symm
  have hU₂₂_inv_mul : U₂₂⁻¹ * U₂₂ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU₂₂.det_pos.ne')
  have hU₂₂_mul_inv : U₂₂ * U₂₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU₂₂.det_pos.ne')
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hU₂₂_inv_sym : U₂₂⁻¹ᵀ = U₂₂⁻¹ := hU₂₂.inv.isHermitian.isSymm.eq
  have hLDU : U = L * Matrix.fromBlocks S 0 0 U₂₂ * Lᵀ := by
    have hblk : Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = U := by ext (i | i) (j | j) <;> rfl
    rw [← hblk]
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    congr 1
    · dsimp only [S]
      rw [Matrix.gaussianCondCov_of_posDef hU₂₂]
      have h1 : A * U₂₂ * Aᵀ = U₁₂ * U₂₂⁻¹ * U₂₁ := by
        simp only [A, Matrix.transpose_mul, hU₂₂_inv_sym, hU₂₁, Matrix.mul_assoc, hU₂₂_inv_mul,
          Matrix.mul_one]
      rw [h1, sub_add_cancel]
    · simp only [A, Matrix.mul_assoc, hU₂₂_inv_mul, Matrix.mul_one]
    · simp only [A, Matrix.transpose_mul, hU₂₂_inv_sym, hU₂₁, ← Matrix.mul_assoc, hU₂₂_mul_inv,
        Matrix.one_mul]
  have hdetU : U.det = S.det * U₂₂.det := by
    rw [hLDU, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdetL : L.det = 1 := by simp [L]
    have hdetD : (Matrix.fromBlocks S 0 0 U₂₂).det = S.det * U₂₂.det := by simp
    rw [hdetL, hdetD, one_mul, mul_one]
  have hLinvL : Linv * L = 1 := by
    simp [Linv, L, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hLLinv : L * Linv = 1 := by
    simp [Linv, L, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hUinv : U⁻¹ = Linvᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Linv := by
    apply Matrix.inv_eq_right_inv
    calc U * (Linvᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Linv)
        = L * Matrix.fromBlocks S 0 0 U₂₂ * (Lᵀ * Linvᵀ) *
            Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Linv := by
          rw [hLDU]; simp only [Matrix.mul_assoc]
      _ = L * (Matrix.fromBlocks S 0 0 U₂₂ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹) * Linv := by
          rw [← Matrix.transpose_mul, hLinvL, Matrix.transpose_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = L * Linv := by
          have hD : Matrix.fromBlocks S 0 0 U₂₂ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ = 1 := by
            simp [Matrix.fromBlocks_multiply, hS_mul_inv, hU₂₂_mul_inv, Matrix.fromBlocks_one]
          rw [hD, Matrix.mul_one]
      _ = 1 := hLLinv
  let E : Matrix (ι₁ ⊕ ι₂) κ ℝ := Matrix.fromRows X₁ X₂ - M
  let E₁ : Matrix ι₁ κ ℝ := X₁ - matrixNormalCondMean M U X₂
  let E₂ : Matrix ι₂ κ ℝ := X₂ - M.submatrix Sum.inr id
  have hLinvE : Linv * E = Matrix.fromRows E₁ E₂ := by
    have hE : E = Matrix.fromRows (X₁ - M.submatrix Sum.inl id) E₂ := by
      ext (i | i) j <;> rfl
    rw [hE]
    simp only [Linv, Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    dsimp only [E₁]
    rw [matrixNormalCondMean_of_posDef M hU₂₂ X₂]
    simp only [A, U₁₂, U₂₂, E₂, Matrix.neg_mul]
    abel
  have hquad :
      (V⁻¹ * Eᵀ * U⁻¹ * E).trace =
        (V⁻¹ * E₂ᵀ * U₂₂⁻¹ * E₂).trace + (V⁻¹ * E₁ᵀ * S⁻¹ * E₁).trace := by
    have h1 : Eᵀ * U⁻¹ * E = E₁ᵀ * S⁻¹ * E₁ + E₂ᵀ * U₂₂⁻¹ * E₂ := by
      calc Eᵀ * U⁻¹ * E
          = (Linv * E)ᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * (Linv * E) := by
            rw [hUinv, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Matrix.fromCols E₁ᵀ E₂ᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Matrix.fromRows E₁ E₂ := by
            rw [hLinvE, Matrix.transpose_fromRows]
        _ = E₁ᵀ * S⁻¹ * E₁ + E₂ᵀ * U₂₂⁻¹ * E₂ := by
            simp [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    calc (V⁻¹ * Eᵀ * U⁻¹ * E).trace
        = (V⁻¹ * (Eᵀ * U⁻¹ * E)).trace := by simp only [Matrix.mul_assoc]
      _ = (V⁻¹ * (E₁ᵀ * S⁻¹ * E₁) + V⁻¹ * (E₂ᵀ * U₂₂⁻¹ * E₂)).trace := by
          rw [h1, Matrix.mul_add]
      _ = (V⁻¹ * E₂ᵀ * U₂₂⁻¹ * E₂).trace + (V⁻¹ * E₁ᵀ * S⁻¹ * E₁).trace := by
          rw [Matrix.trace_add, add_comm]
          simp only [Matrix.mul_assoc]
  rw [matrixNormalPDFReal_of_posDef M (Matrix.fromRows X₁ X₂) hU hV,
    matrixNormalPDFReal_of_posDef (M.submatrix Sum.inr id) X₂ hU₂₂ hV,
    matrixNormalPDFReal_of_posDef (matrixNormalCondMean M U X₂) X₁ hS hV]
  have hcard : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) = Fintype.card ι₁ + Fintype.card ι₂ := by
    simp [Fintype.card_sum]
  have h2pi : (2 * Real.pi) ^ (-((Fintype.card (ι₁ ⊕ ι₂) : ℝ) * Fintype.card κ) / 2) =
      (2 * Real.pi) ^ (-((Fintype.card ι₂ : ℝ) * Fintype.card κ) / 2) *
        (2 * Real.pi) ^ (-((Fintype.card ι₁ : ℝ) * Fintype.card κ) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), hcard]
    congr 1; ring
  have hdetU_pow : U.det ^ (-(Fintype.card κ : ℝ) / 2) =
      U₂₂.det ^ (-(Fintype.card κ : ℝ) / 2) * S.det ^ (-(Fintype.card κ : ℝ) / 2) := by
    rw [hdetU, Real.mul_rpow hS.det_pos.le hU₂₂.det_pos.le, mul_comm]
  have hdetV_pow : V.det ^ (-(Fintype.card (ι₁ ⊕ ι₂) : ℝ) / 2) =
      V.det ^ (-(Fintype.card ι₂ : ℝ) / 2) * V.det ^ (-(Fintype.card ι₁ : ℝ) / 2) := by
    rw [← Real.rpow_add hV.det_pos, hcard]
    congr 1; ring
  have hexp :
      Real.exp (-(V⁻¹ * Eᵀ * U⁻¹ * E).trace / 2) =
        Real.exp (-(V⁻¹ * E₂ᵀ * U₂₂⁻¹ * E₂).trace / 2) *
          Real.exp (-(V⁻¹ * E₁ᵀ * S⁻¹ * E₁).trace / 2) := by
    rw [← Real.exp_add, hquad]
    congr 1; ring
  rw [h2pi, hdetU_pow, hdetV_pow]
  change _ * Real.exp (-(V⁻¹ * Eᵀ * U⁻¹ * E).trace / 2) =
    (_ * Real.exp (-(V⁻¹ * E₂ᵀ * U₂₂⁻¹ * E₂).trace / 2)) *
      (_ * Real.exp (-(V⁻¹ * E₁ᵀ * S⁻¹ * E₁).trace / 2))
  rw [hexp]
  ring

theorem matrixNormalPDFReal_fromRows_div_eq {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosDef) (hV : V.PosDef)
    (X₁ : Matrix ι₁ κ ℝ) (X₂ : Matrix ι₂ κ ℝ) :
    matrixNormalPDFReal M U V (Matrix.fromRows X₁ X₂) /
      matrixNormalPDFReal (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V X₂ =
      matrixNormalPDFReal (matrixNormalCondMean M U X₂) U.gaussianCondCov V X₁ := by
  have hU₂₂ : (U.submatrix Sum.inr Sum.inr).PosDef := hU.submatrix Sum.inr_injective
  have hpos :
      0 < matrixNormalPDFReal (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V X₂ := by
    rw [matrixNormalPDFReal_of_posDef _ _ hU₂₂ hV]
    have := hU₂₂.det_pos
    have := hV.det_pos
    positivity
  rw [matrixNormalPDFReal_fromRows_eq_mul M hU hV X₁ X₂, mul_div_cancel_left₀ _ hpos.ne']

end MatrixNormalCondPDFHelpers

end Papers.arxiv_2410_09663
