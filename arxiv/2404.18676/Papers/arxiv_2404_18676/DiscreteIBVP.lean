module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP
public import PaperLib.NumericalAnalysis.SummationByParts.SatSpectrum
public import PaperLib.NumericalAnalysis.SummationByParts.TensorSAT
public import Papers.arxiv_2404_18676.MetricGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `(d + 1)`D Discrete IBVP Action, `SBP121` $\pi$-Mode, and Poincaré Invariance

Discretized `(d + 1)`-dimensional initial boundary value problem on a hypercubic parameter grid
using summation-by-parts (SBP) finite-difference operators and simultaneous-approximation-term
(SAT) boundary regularization, following Rothkopf, Horowitz, and Nordström
(`arXiv:2404.18676`, Section 3 `sec:discrIBVP`).

## Main declarations

- **Grid indexing & `SBP121` $\pi$-mode**: `gridIndex2D`, `lexMultiIndexEquiv_2d_val`,
  `lexMultiIndexEquiv_gridIndex2D_val`, `lexMultiIndexEquiv_horner_val`, `sbp121PiMode`,
  `sbp121PiMode_ne_zero`, `diagonal_sbp121Weights_mulVec_piMode_ne_zero`,
  `sbp121Diff_transpose_mulVec_weights_piMode`, `sbp121Diff_transpose_mulVec_diagonal_piMode`,
  `satDiffLinear_sbp121_no_left_zero_mode`, `satDiffLinear_sbp121_transpose_piMode_zero`,
  `satDiffLinear_sbp121_eigenvalue_ne_zero`, `axisSatDiffLinear_sbp121_eigenvalue_pos`,
  `axisSatAffineBlockMatrix_sbp121_eigenvalue_one_and_pos`.
- **Discrete induced metric, action & Poincaré invariance**: `discreteCoordDeriv`,
  `discreteFieldDeriv`, `discreteJacobian`, `discreteInducedMetric`,
  `discreteInducedMetric_det_apply`, `discreteBVPAction`, `discreteBVPAction_eq_mulVec_one`,
  `discretePoincare`, `discreteCoordDeriv_poincare`, `discreteCoordDeriv_poincare_unreg`,
  `discreteJacobian_poincare`, `discreteInducedMetric_poincare`,
  `discreteInducedMetric_poincare_unreg`, `discreteBVPAction_poincare_invariant`,
  `discreteBVPAction_poincare_invariant_unreg`.
- **Discrete functional derivatives & Dirac delta**: `hasDerivAt_dotProduct_multiQuadMatrix_update`,
  `hasDerivAt_inv_weight_dotProduct_multiQuadMatrix_update`,
  `discreteDelta_dotProduct_multiQuadMatrix`.

## Source correspondence

- `main.tex` (Section 3 `sec:discrIBVP`, lines 615–755, strictly
  before `\end{document}` at line 1303, and Section 4.3 lines 981–984 / `fig:SBP121EValSpec`):
  - Grid indexing (lines 626–628): `gridIndex2D`, `lexMultiIndexEquiv_2d_val`,
    `lexMultiIndexEquiv_gridIndex2D_val`, `lexMultiIndexEquiv_horner_val`.
  - Unregularized `SBP121` left $\pi$-mode & SAT regularization (lines 681–691, 981–984):
    `sbp121PiMode`, `sbp121Diff_transpose_mulVec_weights_piMode`,
    `sbp121Diff_transpose_mulVec_diagonal_piMode`, `satDiffLinear_sbp121_no_left_zero_mode`,
    `satDiffLinear_sbp121_transpose_piMode_zero`, `satDiffLinear_sbp121_eigenvalue_ne_zero`,
    `axisSatDiffLinear_sbp121_eigenvalue_pos`,
    `axisSatAffineBlockMatrix_sbp121_eigenvalue_one_and_pos`.
  - `\label{eq:discrg}`, `\label{eq:discrEBVP}` & Poincaré invariance (lines 728–741):
    `discreteCoordDeriv`, `discreteFieldDeriv`, `discreteJacobian`, `discreteInducedMetric`,
    `discreteInducedMetric_det_apply`, `discreteBVPAction`, `discretePoincare`,
    `discreteInducedMetric_poincare`, `discreteBVPAction_poincare_invariant`.
  - `\label{eq:defdeltas}` & discrete functional derivative (lines 748–755):
    `hasDerivAt_dotProduct_multiQuadMatrix_update`,
    `hasDerivAt_inv_weight_dotProduct_multiQuadMatrix_update`,
    `discreteDelta_dotProduct_multiQuadMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_18676

open Matrix NumericalAnalysis.SummationByParts
open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Hypercubic Grid Indexing and `SBP121` Left $\pi$-Mode -/

section GridAndPiMode

/-- Two-dimensional dependent multi-index `(i, j)` on a grid of shape `![N_τ, N_σ]`. -/
def gridIndex2D (N_τ N_σ : ℕ) (i : Fin N_τ) (j : Fin N_σ) :
    ∀ a : Fin 2, Fin (![N_τ, N_σ] a) := fun a ↦
  match a with
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

lemma gridIndex2D_def (N_τ N_σ : ℕ) (i : Fin N_τ) (j : Fin N_σ) :
    gridIndex2D N_τ N_σ i j = fun a ↦ match a with | ⟨0, _⟩ => i | ⟨1, _⟩ => j := by rfl

@[simp, grind =]
lemma gridIndex2D_zero (N_τ N_σ : ℕ) (i : Fin N_τ) (j : Fin N_σ) :
    gridIndex2D N_τ N_σ i j 0 = i := by rfl

@[simp, grind =]
lemma gridIndex2D_one (N_τ N_σ : ℕ) (i : Fin N_τ) (j : Fin N_σ) :
    gridIndex2D N_τ N_σ i j 1 = j := by rfl

/-- Explicit 2D row-major lexicographic index formula `index(n_τ, n_σ) = n_τ * N_σ + n_σ`
(Section 3, line 627). -/
theorem lexMultiIndexEquiv_2d_val (N_τ N_σ : ℕ)
    (idx : ∀ a : Fin 2, Fin (![N_τ, N_σ] a)) :
    (Matrix.lexMultiIndexEquiv ![N_τ, N_σ] idx).1 = (idx 0).1 * N_σ + (idx 1).1 := by
  rw [Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_two, Matrix.lexStride_zero,
    show Matrix.lexStride ![N_τ, N_σ] 1 = 1 from Matrix.lexStride_last ![N_τ, N_σ],
    Fin.prod_univ_one]
  simp

/-- Explicit 2D lexicographic index formula evaluated at `gridIndex2D N_τ N_σ i j`. -/
theorem lexMultiIndexEquiv_gridIndex2D_val (N_τ N_σ : ℕ) (i : Fin N_τ) (j : Fin N_σ) :
    (Matrix.lexMultiIndexEquiv ![N_τ, N_σ] (gridIndex2D N_τ N_σ i j)).1 = i.1 * N_σ + j.1 :=
  lexMultiIndexEquiv_2d_val N_τ N_σ (gridIndex2D N_τ N_σ i j)

/-- General `(d + 1)`-dimensional Horner recurrence for row-major indexing
`index(n_0, ..., n_d) = index(n_0, ..., n_{d-1}) * N_d + n_d` (Section 3, line 627). -/
theorem lexMultiIndexEquiv_horner_val {d : ℕ} (N : Fin (d + 1) → ℕ)
    (idx : ∀ a : Fin (d + 1), Fin (N a)) :
    (Matrix.lexMultiIndexEquiv N idx).1 =
      (Matrix.lexMultiIndexEquiv (fun s : Fin d ↦ N s.castSucc)
        (fun s ↦ idx s.castSucc)).1 * N (Fin.last d) + (idx (Fin.last d)).1 := by
  have h := congrArg Fin.val (Matrix.lexMultiIndexEquiv_castSucc N idx)
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val] at h
  rw [h]; ring

/-- Alternating $\pi$-mode vector `i ↦ (-1) ^ i` on an `N`-node grid (Section 3, line 681). -/
def sbp121PiMode (N : ℕ) : Fin N → ℝ := fun i ↦ (-1 : ℝ) ^ i.1

lemma sbp121PiMode_def (N : ℕ) : sbp121PiMode N = fun i ↦ (-1 : ℝ) ^ i.1 := by rfl

@[simp, grind =]
lemma sbp121PiMode_apply (N : ℕ) (i : Fin N) : sbp121PiMode N i = (-1 : ℝ) ^ i.1 := by rfl

/-- `sbp121PiMode N` is nonzero whenever `0 < N`. -/
theorem sbp121PiMode_ne_zero {N : ℕ} (hN : 0 < N) : sbp121PiMode N ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hN⟩
  simp [sbp121PiMode_apply] at h0

/-- The quadrature-weighted $\pi$-mode `diag(sbp121Weights Δ N) *ᵥ sbp121PiMode N` is nonzero
whenever `Δ ≠ 0` and `0 < N`. -/
theorem diagonal_sbp121Weights_mulVec_piMode_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 0 < N) :
    Matrix.diagonal (sbp121Weights Δ N) *ᵥ sbp121PiMode N ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hN⟩
  simp only [Matrix.mulVec_diagonal, sbp121Weights_apply, sbp121PiMode_apply, Pi.zero_apply,
    pow_zero, mul_one, true_or, ↓reduceIte] at h0
  exact hΔ (by linarith)

private lemma sbp121_weight_mul_diff {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (i j : Fin N) :
    sbp121Weights Δ N i * sbp121Diff Δ N i j =
      if i.1 = 0 then if j.1 = 0 then -2⁻¹ else if j.1 = 1 then 2⁻¹ else 0
      else if i.1 = N - 1 then
        if j.1 + 1 = N - 1 then -2⁻¹ else if j.1 = N - 1 then 2⁻¹ else 0
      else if j.1 + 1 = i.1 then -2⁻¹ else if j.1 = i.1 + 1 then 2⁻¹ else 0 := by
  rw [sbp121Weights_apply, sbp121Diff_apply]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, true_or, ↓reduceIte]; split_ifs <;> field_simp; ring
  · by_cases hiN : i.1 = N - 1
    · simp only [hiN, or_true, ↓reduceIte]; split_ifs <;> field_simp <;> ring
    · simp only [hi0, hiN, or_self, ↓reduceIte]; split_ifs <;> field_simp; ring

private lemma sum_two_fin {N : ℕ} {a b : Fin N} (hab : a ≠ b) (f : Fin N → ℝ)
    (hzero : ∀ i : Fin N, i ≠ a → i ≠ b → f i = 0) :
    ∑ i : Fin N, f i = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero (fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi; exact hzero i hi.2.1 hi.1),
    add_zero]

/-- **Unregularized `SBP121` alternating left $\pi$-mode (Section 3, line 681)**: for every
`2 ≤ N` and `Δ ≠ 0`, `sbp121PiMode N` is a left zero mode of `sbp121Diff Δ N` in the
`sbp121Weights Δ N`-inner product, i.e.
`(sbp121Diff Δ N)ᵀ *ᵥ (fun i ↦ sbp121Weights Δ N i * sbp121PiMode N i) = 0`. -/
theorem sbp121Diff_transpose_mulVec_weights_piMode {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    (sbp121Diff Δ N)ᵀ *ᵥ (fun i ↦ sbp121Weights Δ N i * sbp121PiMode N i) = 0 := by
  ext j
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin N,
      (sbp121Diff Δ N)ᵀ j i * (sbp121Weights Δ N i * sbp121PiMode N i) =
        (sbp121Weights Δ N i * sbp121Diff Δ N i j) * (-1 : ℝ) ^ i.1 := fun i ↦ by
    rw [Matrix.transpose_apply, sbp121PiMode_apply]; ring
  simp_rw [hterm, sbp121_weight_mul_diff hΔ]
  have hjLt := j.isLt
  by_cases hj0 : j.1 = 0
  · rw [sum_two_fin (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
      (fun h ↦ by have := congrArg Fin.val h; simp at this)]
    · by_cases hN2 : N = 2
      · simp [hj0, hN2]
      · simp [hj0, show (1 : ℕ) ≠ N - 1 by omega]
    · intro i hi0 hi1
      have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      have hiLt := i.isLt
      simp [h0, hj0, show (0 : ℕ) + 1 ≠ i.1 by omega, show (0 : ℕ) ≠ N - 1 by omega]
      omega
  · by_cases hjN : j.1 = N - 1
    · rw [sum_two_fin (a := ⟨N - 2, by omega⟩) (b := ⟨N - 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      · have hN10 : N - 1 ≠ 0 := by omega
        have hpow : (-1 : ℝ) ^ (N - 1) = -(-1 : ℝ) ^ (N - 2) := by
          rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]; ring
        by_cases hN2 : N = 2
        · subst hN2; simp [hjN]
        · simp [hjN, hN10, show N - 2 ≠ 0 by omega, show N - 2 ≠ N - 1 by omega,
            show N - 1 + 1 ≠ N - 2 by omega, show N - 2 + 1 = N - 1 by omega, hpow]
      · intro i hi2 hi1
        have h2 : i.1 ≠ N - 2 := fun h ↦ hi2 (Fin.ext h)
        have h1 : i.1 ≠ N - 1 := fun h ↦ hi1 (Fin.ext h)
        have hiLt := i.isLt
        simp only [h1, hjN, ↓reduceIte]
        split_ifs <;> (first | (simp; done) | omega)
    · rw [sum_two_fin (a := ⟨j.1 - 1, by omega⟩) (b := ⟨j.1 + 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      · have hpow : (-1 : ℝ) ^ (j.1 + 1) = (-1 : ℝ) ^ (j.1 - 1) := by
          rw [show j.1 + 1 = (j.1 - 1) + 2 by omega, pow_add]; norm_num
        dsimp only
        have h1 : (if j.1 - 1 = 0 then if j.1 = 0 then (-2⁻¹ : ℝ) else if j.1 = 1 then 2⁻¹ else 0
            else if j.1 - 1 = N - 1 then
              if j.1 + 1 = N - 1 then -2⁻¹ else if j.1 = N - 1 then 2⁻¹ else 0
            else if j.1 + 1 = j.1 - 1 then -2⁻¹ else if j.1 = j.1 - 1 + 1 then 2⁻¹ else 0) =
            2⁻¹ := by
          by_cases hj1 : j.1 = 1
          · simp [hj1]
          · simp [show j.1 - 1 ≠ 0 by omega, show j.1 - 1 ≠ N - 1 by omega,
              show j.1 + 1 ≠ j.1 - 1 by omega, show j.1 - 1 + 1 = j.1 by omega]
        have h2 : (if j.1 + 1 = 0 then if j.1 = 0 then (-2⁻¹ : ℝ) else if j.1 = 1 then 2⁻¹ else 0
            else if j.1 + 1 = N - 1 then
              if j.1 + 1 = N - 1 then -2⁻¹ else if j.1 = N - 1 then 2⁻¹ else 0
            else if j.1 + 1 = j.1 + 1 then -2⁻¹ else if j.1 = j.1 + 1 + 1 then 2⁻¹ else 0) =
            -2⁻¹ := by
          by_cases hj2 : j.1 + 1 = N - 1
          · simp [hj2, show N - 1 ≠ 0 by omega]
          · simp [hj2]
        rw [h1, h2, hpow]; ring
      · intro i him hip
        have hm : i.1 ≠ j.1 - 1 := fun h ↦ him (Fin.ext h)
        have hp : i.1 ≠ j.1 + 1 := fun h ↦ hip (Fin.ext h)
        have hiLt := i.isLt
        split_ifs <;> (first | (simp; done) | omega)

/-- Matrix-diagonal form of `sbp121Diff_transpose_mulVec_weights_piMode`. -/
theorem sbp121Diff_transpose_mulVec_diagonal_piMode {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    (sbp121Diff Δ N)ᵀ *ᵥ (Matrix.diagonal (sbp121Weights Δ N) *ᵥ sbp121PiMode N) = 0 := by
  have hdiag : Matrix.diagonal (sbp121Weights Δ N) *ᵥ sbp121PiMode N =
      fun i ↦ sbp121Weights Δ N i * sbp121PiMode N i := by
    ext i; rw [Matrix.mulVec_diagonal]
  rw [hdiag]
  exact sbp121Diff_transpose_mulVec_weights_piMode hΔ hN

/-- SAT boundary regularization eliminates all left zero modes of `SBP121` whenever `σ₀ ≠ 0`,
`Δ ≠ 0`, and `2 ≤ N`. -/
theorem satDiffLinear_sbp121_no_left_zero_mode {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) {w : Fin N → ℝ}
    (hw : (satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N))ᵀ *ᵥ w = 0) : w = 0 := by
  have hunit : IsUnit (satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N))ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_det_satDiffLinear_sbp121 hΔ hσ hN
  exact Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hw

/-- Explicit evaluation showing SAT regularization lifts the `SBP121` $\pi$-mode at boundary node
`0` to `σ₀`. -/
theorem satDiffLinear_sbp121_transpose_piMode_zero {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    ((satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N))ᵀ *ᵥ
      (Matrix.diagonal (sbp121Weights Δ N) *ᵥ sbp121PiMode N)) ⟨0, by omega⟩ = σ₀ := by
  rw [satDiffLinear_def, Matrix.transpose_add, Matrix.add_mulVec,
    sbp121Diff_transpose_mulVec_diagonal_piMode hΔ hN, zero_add]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [Matrix.transpose_apply, satPenaltyMatrix_apply, Matrix.mulVec_diagonal,
      sbp121Weights_apply, sbp121PiMode_apply, div_mul_cancel₀ _ (show Δ / 2 ≠ 0 by
        exact div_ne_zero hΔ two_ne_zero)]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [Matrix.transpose_apply, satPenaltyMatrix_apply, hi0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For `σ₀ ≥ 1 / 2`, `Δ > 0`, and `2 ≤ N`, every complex eigenvalue of SAT-regularized `SBP121`
has strictly positive real part and is therefore nonzero. -/
theorem satDiffLinear_sbp121_eigenvalue_ne_zero {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀)
    {N : ℕ} (hN : 2 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N)).map Complex.ofReal)) μ) :
    0 < μ.re ∧ μ ≠ 0 := by
  have hpos := satDiffLinear_sbp121_eigenvalue_re_pos hΔ hσ hN hμ
  exact ⟨hpos, fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩

/-- **Multidimensional regularized `SBP121` spectral positivity (`main.tex:691`)**: on any
non-degenerate `(d + 1)`D grid (`∀ b, 0 < N b`) with `0 < Δ`, `2⁻¹ ≤ σ₀`, `2 ≤ N a`, and
`p a = sbp121Weights Δ (N a)`, every complex eigenvalue `μ` of
`axisSatDiffLinear σ₀ p a (sbp121Diff Δ (N a))` satisfies `0 < μ.re` and `μ ≠ 0`. -/
theorem axisSatDiffLinear_sbp121_eigenvalue_pos {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀) (a : Fin m)
    (hNa : 2 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp121Weights Δ (N a))
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((axisSatDiffLinear σ₀ p a (sbp121Diff Δ (N a))).map Complex.ofReal)) μ) :
    0 < μ.re ∧ μ ≠ 0 :=
  axisSatDiffLinear_sbp121_eigenvalue_re_pos hN hΔ hσ a hNa hp hμ

/-- **Affine-block spectral lift (`main.tex:981–984`, `fig:SBP121EValSpec`)**: for
`axisSatAffineBlockMatrix σ₀ p a (sbp121Diff Δ (N a)) fBnd` (`0 < Δ`, `2⁻¹ ≤ σ₀`, `2 ≤ N a`,
`p a = sbp121Weights Δ (N a)`), `1` is a real and complex eigenvalue, every complex eigenvalue has
`0 < μ.re` and `μ ≠ 0`, and the matrix is invertible (`IsUnit det`). -/
theorem axisSatAffineBlockMatrix_sbp121_eigenvalue_one_and_pos {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀) (a : Fin m)
    (hNa : 2 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp121Weights Δ (N a))
    (fBnd : Fin (totVol N) → ℝ) :
    let M := axisSatAffineBlockMatrix σ₀ p a (sbp121Diff Δ (N a)) fBnd
    Module.End.HasEigenvalue (Matrix.toLin' M) 1 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) 1 ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) μ →
        0 < μ.re ∧ μ ≠ 0) ∧
      IsUnit M.det := by
  have hσ_ne : σ₀ ≠ 0 := by linarith
  exact ⟨hasEigenvalue_axisSatAffineBlockMatrix_one_real σ₀ p a _ fBnd,
    hasEigenvalue_axisSatAffineBlockMatrix_one_complex σ₀ p a _ fBnd,
    fun μ hμ ↦ axisSatAffineBlockMatrix_sbp121_eigenvalue_re_pos hN hΔ hσ a hNa hp fBnd hμ,
    isUnit_det_axisSatAffineBlockMatrix_sbp121 hN hΔ.ne' hσ_ne a hNa hp fBnd⟩

end GridAndPiMode

/-! ### 2. Discrete Induced Metric, Discrete BVP Action, and Poincaré Invariance -/

section DiscreteActionAndPoincare

section Defs
variable {d : ℕ} {N : Fin (d + 1) → ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
variable (T : ℝ) (V : ℝ → ℝ) (σX σφ : Fin (d + 1) → ℝ)
variable (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
variable (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
variable (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
variable (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
variable (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)

/-- Discrete SAT-regularized derivative $\bar{\mathds{D}}_a^\mu \bm{X}^\mu$ of coordinate
component `μ` along axis `a` with per-axis regularization `σX a` (`eq:regSBP`). -/
noncomputable def discreteCoordDeriv (a μ : Fin (d + 1)) : Fin (totVol N) → ℝ :=
  axisSatOp (σX a) p a (D a) (X_bnd a μ) (X μ)

lemma discreteCoordDeriv_def (a μ : Fin (d + 1)) :
    discreteCoordDeriv σX p D X_bnd X a μ =
      axisSatOp (σX a) p a (D a) (X_bnd a μ) (X μ) := by rfl

@[simp, grind =]
lemma discreteCoordDeriv_apply (a μ : Fin (d + 1)) (k : Fin (totVol N)) :
    discreteCoordDeriv σX p D X_bnd X a μ k =
      axisSatOp (σX a) p a (D a) (X_bnd a μ) (X μ) k := by rfl

/-- Discrete SAT-regularized derivative $\bar{\mathds{D}}_a^\phi \bm{\phi}$ of the scalar field
along axis `a` with per-axis regularization `σφ a` (`eq:regSBP`). -/
noncomputable def discreteFieldDeriv (a : Fin (d + 1)) : Fin (totVol N) → ℝ :=
  axisSatOp (σφ a) p a (D a) (φ_bnd a) φ

lemma discreteFieldDeriv_def (a : Fin (d + 1)) :
    discreteFieldDeriv σφ p D φ_bnd φ a = axisSatOp (σφ a) p a (D a) (φ_bnd a) φ := by rfl

@[simp, grind =]
lemma discreteFieldDeriv_apply (a : Fin (d + 1)) (k : Fin (totVol N)) :
    discreteFieldDeriv σφ p D φ_bnd φ a k = axisSatOp (σφ a) p a (D a) (φ_bnd a) φ k := by rfl

/-- Pointwise discrete Jacobian matrix `J[k]_{μ, a} = (\bar{\mathds{D}}_a^\mu \bm{X}^\mu)[k]` at
grid node `k`. -/
noncomputable def discreteJacobian (k : Fin (totVol N)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun μ a ↦ discreteCoordDeriv σX p D X_bnd X a μ k

lemma discreteJacobian_def (k : Fin (totVol N)) :
    discreteJacobian σX p D X_bnd X k =
      Matrix.of fun μ a ↦ discreteCoordDeriv σX p D X_bnd X a μ k := by rfl

@[simp, grind =]
lemma discreteJacobian_apply (k : Fin (totVol N)) (μ a : Fin (d + 1)) :
    discreteJacobian σX p D X_bnd X k μ a = discreteCoordDeriv σX p D X_bnd X a μ k := by rfl

/-- Pointwise discrete induced metric `g[k] = J[k]ᵀ G J[k]` at grid node `k` (`eq:discrg`). -/
noncomputable def discreteInducedMetric (k : Fin (totVol N)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  inducedMetric G (discreteJacobian σX p D X_bnd X k)

lemma discreteInducedMetric_def (k : Fin (totVol N)) :
    discreteInducedMetric G σX p D X_bnd X k =
      inducedMetric G (discreteJacobian σX p D X_bnd X k) := by rfl

/-- Entrywise expansion of `discreteInducedMetric` matching `eq:discrg` (line 730). -/
@[simp, grind =]
theorem discreteInducedMetric_apply (k : Fin (totVol N)) (a b : Fin (d + 1)) :
    discreteInducedMetric G σX p D X_bnd X k a b =
      ∑ μ : Fin (d + 1), ∑ ν : Fin (d + 1),
        G μ ν * discreteCoordDeriv σX p D X_bnd X a μ k *
          discreteCoordDeriv σX p D X_bnd X b ν k := by
  rw [discreteInducedMetric_def, inducedMetric_apply]; rfl

/-- Leibniz determinant expansion of `discreteInducedMetric` matching `eq:discrg` (line 730). -/
theorem discreteInducedMetric_det_apply (k : Fin (totVol N)) :
    (discreteInducedMetric G σX p D X_bnd X k).det =
      ∑ σ : Equiv.Perm (Fin (d + 1)),
        Equiv.Perm.sign σ • ∏ a : Fin (d + 1),
          discreteInducedMetric G σX p D X_bnd X k a (σ a) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]; rfl

/-- Discretized squared BVP action $\mathds{E}_{\mathrm{BVP}}$ (`eq:discrEBVP`, line 735). -/
noncomputable def discreteBVPAction : ℝ :=
  (fun k ↦ novelSquaredBVPLagrangian G T V (discreteJacobian σX p D X_bnd X k) (φ k)
    (fun a ↦ discreteFieldDeriv σφ p D φ_bnd φ a k)) ⬝ᵥ multiQuadWeights p

lemma discreteBVPAction_def :
    discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X φ =
      (fun k ↦ novelSquaredBVPLagrangian G T V (discreteJacobian σX p D X_bnd X k) (φ k)
        (fun a ↦ discreteFieldDeriv σφ p D φ_bnd φ a k)) ⬝ᵥ multiQuadWeights p := by rfl

/-- Quadrature-matrix presentation `f ⬝ᵥ (multiQuadMatrix p *ᵥ 1)` matching `{...}^T h`
(`eq:discrEBVP`, lines 732–735). -/
theorem discreteBVPAction_eq_mulVec_one :
    discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X φ =
      (fun k ↦ novelSquaredBVPLagrangian G T V (discreteJacobian σX p D X_bnd X k) (φ k)
        (fun a ↦ discreteFieldDeriv σφ p D φ_bnd φ a k)) ⬝ᵥ
        (multiQuadMatrix p *ᵥ (fun _ ↦ 1)) := by
  rw [discreteBVPAction_def, multiQuadMatrix_mulVec_one]

end Defs

/-- Discrete Poincaré transformation `(Λ, c)` acting nodewise on coordinate arrays
`X : Fin (d + 1) → Fin (totVol N) → ℝ` (Section 3, line 738). -/
def discretePoincare {d : ℕ} {N : Fin (d + 1) → ℕ}
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (c : Fin (d + 1) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) : Fin (d + 1) → Fin (totVol N) → ℝ :=
  fun μ k ↦ ∑ ν : Fin (d + 1), Λ μ ν * X ν k + c μ

lemma discretePoincare_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (c : Fin (d + 1) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) :
    discretePoincare Λ c X = fun μ k ↦ ∑ ν : Fin (d + 1), Λ μ ν * X ν k + c μ := by rfl

@[simp, grind =]
lemma discretePoincare_apply {d : ℕ} {N : Fin (d + 1) → ℕ}
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (c : Fin (d + 1) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (μ : Fin (d + 1)) (k : Fin (totVol N)) :
    discretePoincare Λ c X μ k = ∑ ν : Fin (d + 1), Λ μ ν * X ν k + c μ := by rfl

private lemma axisSatOp_linear_comb {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m)
    (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) {ι : Type*} [Fintype ι]
    (coeff : ι → ℝ) (fBnd f : ι → Fin (totVol N) → ℝ) :
    axisSatOp σ₀ p a D (fun k ↦ ∑ ν : ι, coeff ν * fBnd ν k) (fun k ↦ ∑ ν : ι, coeff ν * f ν k) =
      fun k ↦ ∑ ν : ι, coeff ν * axisSatOp σ₀ p a D (fBnd ν) (f ν) k := by
  have hvec : ∀ g : ι → Fin (totVol N) → ℝ,
      (fun k ↦ ∑ ν : ι, coeff ν * g ν k) = ∑ ν : ι, coeff ν • g ν := fun g ↦ by
    ext k; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [axisSatOp_def, hvec fBnd, hvec f, Matrix.mulVec_sum, Matrix.mulVec_sum,
    ← Finset.sum_sub_distrib]
  ext k
  simp only [Finset.sum_apply, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    axisSatOp_def]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

section Poincare
variable {d : ℕ} {N : Fin (d + 1) → ℕ} (σX σφ : Fin (d + 1) → ℝ)
variable (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
variable (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
variable (hD : ∀ a, D a *ᵥ (fun _ ↦ 1) = 0)
variable (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (c : Fin (d + 1) → ℝ)
variable (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
variable (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
variable (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
include hD

/-- Under a discrete Poincaré transformation `(Λ, c)` applied covariantly to `X` and `X_bnd`,
`discreteCoordDeriv` transforms linearly under `Λ` and annihilates the shift `c`. -/
theorem discreteCoordDeriv_poincare (a μ : Fin (d + 1)) (k : Fin (totVol N)) :
    discreteCoordDeriv σX p D (fun b ↦ discretePoincare Λ c (X_bnd b))
        (discretePoincare Λ c X) a μ k =
      ∑ ν : Fin (d + 1), Λ μ ν * discreteCoordDeriv σX p D X_bnd X a ν k := by
  rw [discreteCoordDeriv_apply]
  have h1 : discretePoincare Λ c (X_bnd a) μ =
      (fun j ↦ ∑ ν : Fin (d + 1), Λ μ ν * X_bnd a ν j) + (fun _ ↦ c μ) := rfl
  have h2 : discretePoincare Λ c X μ =
      (fun j ↦ ∑ ν : Fin (d + 1), Λ μ ν * X ν j) + (fun _ ↦ c μ) := rfl
  rw [h1, h2, axisSatOp_add_const (σX a) p a (hD a), axisSatOp_linear_comb]; rfl

/-- For unregularized derivatives (`σX = 0`), `discreteCoordDeriv` transforms linearly under `Λ`
and annihilates `c` for arbitrary fixed `X_bnd`. -/
theorem discreteCoordDeriv_poincare_unreg (a μ : Fin (d + 1)) (k : Fin (totVol N)) :
    discreteCoordDeriv 0 p D X_bnd (discretePoincare Λ c X) a μ k =
      ∑ ν : Fin (d + 1), Λ μ ν * discreteCoordDeriv 0 p D X_bnd X a ν k := by
  have hzero : ∀ (fBnd f : Fin (totVol N) → ℝ),
      axisSatOp 0 p a (D a) fBnd f = axisDiffMatrix N a (D a) *ᵥ f := fun fBnd f ↦ by
    rw [axisSatOp_eq_add]
    have hpen : axisSatPenalty 0 p a = 0 := by ext r col; simp [axisSatPenalty_apply]
    rw [hpen, Matrix.zero_mulVec, add_zero]
  have h0 : discreteCoordDeriv 0 p D X_bnd (discretePoincare Λ c X) a μ k =
      discreteCoordDeriv 0 p D (fun b ↦ discretePoincare Λ c (X_bnd b))
        (discretePoincare Λ c X) a μ k := by
    simp only [discreteCoordDeriv_apply, Pi.zero_apply, hzero]
  rw [h0, discreteCoordDeriv_poincare 0 p D hD Λ c X_bnd X a μ k]

/-- Covariant discrete Jacobian transformation `J(Λ X + c) = Λ * J(X)` at every grid node `k`. -/
theorem discreteJacobian_poincare (k : Fin (totVol N)) :
    discreteJacobian σX p D (fun b ↦ discretePoincare Λ c (X_bnd b))
        (discretePoincare Λ c X) k =
      Λ * discreteJacobian σX p D X_bnd X k := by
  ext μ a
  rw [discreteJacobian_apply, discreteCoordDeriv_poincare σX p D hD Λ c X_bnd X a μ k,
    Matrix.mul_apply]; rfl

/-- Unregularized (`σX = 0`) discrete Jacobian transformation `J(Λ X + c) = Λ * J(X)`. -/
theorem discreteJacobian_poincare_unreg (k : Fin (totVol N)) :
    discreteJacobian 0 p D X_bnd (discretePoincare Λ c X) k =
      Λ * discreteJacobian 0 p D X_bnd X k := by
  ext μ a
  rw [discreteJacobian_apply, discreteCoordDeriv_poincare_unreg p D hD Λ c X_bnd X a μ k,
    Matrix.mul_apply]; rfl

/-- **Exact discrete Poincaré invariance of the induced metric** (`eq:discrg`, line 738). -/
theorem discreteInducedMetric_poincare {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : IsLorentzTransform G Λ) (k : Fin (totVol N)) :
    discreteInducedMetric G σX p D (fun b ↦ discretePoincare Λ c (X_bnd b))
        (discretePoincare Λ c X) k =
      discreteInducedMetric G σX p D X_bnd X k := by
  rw [discreteInducedMetric_def, discreteInducedMetric_def,
    discreteJacobian_poincare σX p D hD Λ c X_bnd X k,
    inducedMetric_mul_left_of_isLorentzTransform hΛ]

/-- Unregularized (`σX = 0`) discrete Poincaré invariance of `discreteInducedMetric`. -/
theorem discreteInducedMetric_poincare_unreg {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : IsLorentzTransform G Λ) (k : Fin (totVol N)) :
    discreteInducedMetric G 0 p D X_bnd (discretePoincare Λ c X) k =
      discreteInducedMetric G 0 p D X_bnd X k := by
  rw [discreteInducedMetric_def, discreteInducedMetric_def,
    discreteJacobian_poincare_unreg p D hD Λ c X_bnd X k,
    inducedMetric_mul_left_of_isLorentzTransform hΛ]

/-- **Exact discrete Poincaré invariance of the discretized BVP action** (`eq:discrEBVP`,
line 738). -/
theorem discreteBVPAction_poincare_invariant {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : IsLorentzTransform G Λ) (T : ℝ) (V : ℝ → ℝ) :
    discreteBVPAction G T V σX σφ p D (fun b ↦ discretePoincare Λ c (X_bnd b)) φ_bnd
        (discretePoincare Λ c X) φ =
      discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X φ := by
  rw [discreteBVPAction_def, discreteBVPAction_def]
  congr 1; funext k
  rw [discreteJacobian_poincare σX p D hD Λ c X_bnd X k,
    novelSquaredBVPLagrangian_lorentz_invariant T V _ _ hΛ]

/-- Unregularized (`σX = 0`) discrete Poincaré invariance of `discreteBVPAction`. -/
theorem discreteBVPAction_poincare_invariant_unreg {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΛ : IsLorentzTransform G Λ) (T : ℝ) (V : ℝ → ℝ) :
    discreteBVPAction G T V 0 σφ p D X_bnd φ_bnd (discretePoincare Λ c X) φ =
      discreteBVPAction G T V 0 σφ p D X_bnd φ_bnd X φ := by
  rw [discreteBVPAction_def, discreteBVPAction_def]
  congr 1; funext k
  rw [discreteJacobian_poincare_unreg p D hD Λ c X_bnd X k,
    novelSquaredBVPLagrangian_lorentz_invariant T V _ _ hΛ]

end Poincare

end DiscreteActionAndPoincare

/-! ### 3. Discrete Functional Derivatives and Dirac Delta Pairing -/

section DiscreteFunctionalDeriv

/-- Exact entrywise derivative of the discrete inner product `(f, g)_H` with respect to `f k`
(`eq:defdeltas`, line 754): differentiating `s ↦ Function.update f k s ⬝ᵥ (H *ᵥ g)` at `f k`
yields `multiQuadWeights p k * g k`. -/
theorem hasDerivAt_dotProduct_multiQuadMatrix_update {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (f g : Fin (totVol N) → ℝ) (k : Fin (totVol N)) :
    HasDerivAt (fun s ↦ Function.update f k s ⬝ᵥ (multiQuadMatrix p *ᵥ g))
      (multiQuadWeights p k * g k) (f k) := by
  have hfun : ∀ s : ℝ,
      Function.update f k s ⬝ᵥ (multiQuadMatrix p *ᵥ g) =
        s * (multiQuadWeights p k * g k) +
          ∑ i ∈ Finset.univ.erase k, f i * (multiQuadMatrix p *ᵥ g) i := fun s ↦ by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    rw [multiQuadMatrix_def, Matrix.mulVec_diagonal]
  simpa only [one_mul] using
    (((hasDerivAt_id (f k)).mul_const (multiQuadWeights p k * g k)).add_const
      (∑ i ∈ Finset.univ.erase k, f i * (multiQuadMatrix p *ᵥ g) i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfun)

/-- Discrete functional derivative $\partial(\bm{f},\bm{g})/\partial \bm{f}[k] = \bm{g}[k]$
(`eq:defdeltas`, line 754) obtained by dividing the entrywise derivative by the quadrature weight
`multiQuadWeights p k`. -/
theorem hasDerivAt_inv_weight_dotProduct_multiQuadMatrix_update {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (hp : ∀ a i, p a i ≠ 0)
    (f g : Fin (totVol N) → ℝ) (k : Fin (totVol N)) :
    HasDerivAt
      (fun s ↦ (multiQuadWeights p k)⁻¹ * (Function.update f k s ⬝ᵥ (multiQuadMatrix p *ᵥ g)))
      (g k) (f k) := by
  have hw := multiQuadWeights_ne_zero hp k
  refine ((hasDerivAt_dotProduct_multiQuadMatrix_update p f g k).const_mul
    (multiQuadWeights p k)⁻¹).congr_deriv ?_
  rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- Symmetric discrete Dirac reproducing identity $(\mathfrak{d}[k], \bm{g})_H = \bm{g}[k]$
(`eq:defdeltas`, line 754). -/
theorem discreteDelta_dotProduct_multiQuadMatrix {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (hp : ∀ a i, p a i ≠ 0)
    (g : Fin (totVol N) → ℝ) (k : Fin (totVol N)) :
    discreteDelta p k ⬝ᵥ (multiQuadMatrix p *ᵥ g) = g k := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, multiQuadMatrix_transpose,
    dotProduct_comm, dotProduct_multiQuadMatrix_discreteDelta hp g k]

end DiscreteFunctionalDeriv


end Papers.arxiv_2404_18676
