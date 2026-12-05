module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Henrique Silva Coutinho, Iury Bessa,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, "A Systematic LMI Approach to Design
   Multivariable Sliding Mode Controllers", arXiv:2411.10592, https://arxiv.org/abs/2411.10592v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10592.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Robust Multivariable Variable Structure Control (VSC): LMI Design and Reaching-Time Optimization

This module formalizes, under standard Lean axioms, the linear matrix inequality (LMI) synthesis
and convex reaching-time optimization theory for multivariable variable structure control (VSC) of
polytopic uncertain MIMO systems.

## Main declarations

- **LMI synthesis matrices and gain recovery**:
  `vscSynthesisBlock`, `vscGain`, `vscLyapunovMatrix`, `vscDecayMatrix`, `isDiag_vscLyapunovMatrix`,
  `posDef_vscLyapunovMatrix`, `posDef_vscDecayMatrix`, `posDef_X_of_vscSynthesisBlock_neg`.
- **Algebraic Lyapunov inequality and polytopic extension**:
  `lyapunov_ineq_vertex_of_vscSynthesisBlock`, `lyapunov_ineq_polytope_of_vertices`,
  `lyapunov_ineq_polytope_of_vscSynthesisBlock`, `isUnit_det_mul_of_lyapunov_ineq`.
- **Lyapunov dissipation and Theorem 1 (robust VSC global finite-time & asymptotic stability)**:
  `ae_deriv_persidskiiLyapunov_le_of_lyapunov_ineq`,
  `persidskiiLyapunov_le_sub_of_ne_zero`, `vsc_reaching_time_bound_of_lyapunov_ineq`,
  `vsc_isGloballyFiniteTimeStable_of_lmi`, `vsc_isGloballyAsymptoticallyStable_of_lmi`.
- **Reaching-time & initial-condition LMI constraints and convex optimization**:
  `vscMaximizeQBlock`, `vscMaximizeV0Block`, `minEigenvalue_vscDecayMatrix_ge_of_vscMaximizeQBlock`,
  `vscLyapunovMatrix_le_smul_one_of_vscMaximizeV0Block`,
  `vscBallSigmaSet_subset_vscOmegaSet_of_vscMaximizeV0Block`,
  `vsc_guaranteed_reaching_time_of_omega`, `vsc_guaranteed_reaching_time_of_ball`,
  `IsVSCDesignFeasible`, `convex_vscFeasibleSet`.

## Source correspondence

- `autosam.tex`:
  - `\label{thm:1}`, `\eqref{eq:thm-1}`, `\eqref{eq:thm-2}`, `\eqref{eq:reaching_time}`
    (`autosam.tex:228–330`): `vscSynthesisBlock`, `vscGain`, `vscLyapunovMatrix`, `vscDecayMatrix`,
    `posDef_X_of_vscSynthesisBlock_neg`, `lyapunov_ineq_polytope_of_vscSynthesisBlock`,
    `ae_deriv_persidskiiLyapunov_le_of_lyapunov_ineq`, `vsc_reaching_time_bound_of_lyapunov_ineq`,
    `vsc_isGloballyFiniteTimeStable_of_lmi`, `vsc_isGloballyAsymptoticallyStable_of_lmi`.
  - `\label{sec:optimization_VSC}`, `\eqref{eq:maximize_Q}`, `\eqref{eq:maximize_V0}`,
    `\eqref{eq:Omega-set}`, `\eqref{eq:optmization_problem-1}` (`autosam.tex:333–398`):
    `vscMaximizeQBlock`, `vscMaximizeV0Block`,
    `minEigenvalue_vscDecayMatrix_ge_of_vscMaximizeQBlock`,
    `vscLyapunovMatrix_le_smul_one_of_vscMaximizeV0Block`,
    `vscBallSigmaSet_subset_vscOmegaSet_of_vscMaximizeV0Block`,
    `vsc_guaranteed_reaching_time_of_omega`, `vsc_guaranteed_reaching_time_of_ball`,
    `IsVSCDesignFeasible`, `convex_vscFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix MatrixOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_10592

noncomputable section

/-! ### 1. VSC Synthesis Block LMI and Algebraic Matrix Lemmas -/

/-- The `2n × 2n` symmetric synthesis block matrix of the VSC design LMI:
$$\begin{bmatrix}
  B Z + Z^\top B^\top + R & W - X + \xi Z^\top B^\top \\
  W - X + \xi B Z & -2 \xi X
\end{bmatrix}.$$ -/
def vscSynthesisBlock {n m : ℕ} (ξ : ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W X R : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (B * Z + Zᵀ * Bᵀ + R) (W - X + ξ • (Zᵀ * Bᵀ))
    (W - X + ξ • (B * Z)) (-(2 * ξ) • X)

/-- Definitional unfolding of `vscSynthesisBlock`. -/
theorem vscSynthesisBlock_def {n m : ℕ} (ξ : ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W X R : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    vscSynthesisBlock ξ B W X R Z =
      Matrix.fromBlocks
        (B * Z + Zᵀ * Bᵀ + R) (W - X + ξ • (Zᵀ * Bᵀ))
        (W - X + ξ • (B * Z)) (-(2 * ξ) • X) := rfl

/-- Synthesized VSC relay gain matrix $K = Z X^{-1}$. -/
def vscGain {n m : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Z * X⁻¹

/-- Definitional unfolding of `vscGain`. -/
theorem vscGain_def {n m : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    vscGain Z X = Z * X⁻¹ := rfl

/-- Synthesized diagonal Persidskii Lyapunov matrix $P = X^{-1} W X^{-1}$. -/
def vscLyapunovMatrix {n : ℕ} (W X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X⁻¹ * W * X⁻¹

/-- Definitional unfolding of `vscLyapunovMatrix`. -/
theorem vscLyapunovMatrix_def {n : ℕ} (W X : Matrix (Fin n) (Fin n) ℝ) :
    vscLyapunovMatrix W X = X⁻¹ * W * X⁻¹ := rfl

/-- Synthesized Lyapunov decay-rate matrix $Q = X^{-1} R X^{-1}$. -/
def vscDecayMatrix {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X⁻¹ * R * X⁻¹

/-- Definitional unfolding of `vscDecayMatrix`. -/
theorem vscDecayMatrix_def {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℝ) :
    vscDecayMatrix R X = X⁻¹ * R * X⁻¹ := rfl

private lemma isDiag_inv_of_isDiag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsDiag) :
    X⁻¹.IsDiag := by
  rw [← hX.diagonal_diag, Matrix.inv_diagonal]
  exact Matrix.isDiag_diagonal _

private lemma isDiag_mul_of_isDiag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

/-- When `W` and `X` are diagonal, `vscLyapunovMatrix W X = X⁻¹ * W * X⁻¹` is diagonal. -/
theorem isDiag_vscLyapunovMatrix {n : ℕ} {W X : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsDiag) (hX : X.IsDiag) : (vscLyapunovMatrix W X).IsDiag :=
  isDiag_mul_of_isDiag (isDiag_mul_of_isDiag (isDiag_inv_of_isDiag hX) hW) (isDiag_inv_of_isDiag hX)

/-- Every diagonal matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_of_isDiag {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsDiag) :
    D.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← hD.diagonal_diag,
    Matrix.diagonal_transpose]

/-- When `W` and `X` are positive definite and `X` is symmetric, `vscLyapunovMatrix W X` is
positive definite. -/
theorem posDef_vscLyapunovMatrix {n : ℕ} {W X : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hX : X.PosDef) : (vscLyapunovMatrix W X).PosDef := by
  have hinv_symm : (X⁻¹)ᴴ = X⁻¹ := hX.inv.isHermitian
  have heq : vscLyapunovMatrix W X = (X⁻¹)ᴴ * W * X⁻¹ := by rw [vscLyapunovMatrix_def, hinv_symm]
  rw [heq]
  exact hW.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hX.inv.isUnit)

/-- When `R` and `X` are positive definite, `vscDecayMatrix R X` is positive definite. -/
theorem posDef_vscDecayMatrix {n : ℕ} {R X : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hX : X.PosDef) : (vscDecayMatrix R X).PosDef := by
  have hinv_symm : (X⁻¹)ᴴ = X⁻¹ := hX.inv.isHermitian
  have heq : vscDecayMatrix R X = (X⁻¹)ᴴ * R * X⁻¹ := by rw [vscDecayMatrix_def, hinv_symm]
  rw [heq]
  exact hR.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hX.inv.isUnit)

/-- Extracting `X > 0` from the `(2, 2)` block `-2 ξ X < 0` of `(-vscSynthesisBlock ξ B W X R Z)`
being positive definite when `ξ > 0`. -/
theorem posDef_X_of_vscSynthesisBlock_neg {n m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {B : Matrix (Fin n) (Fin m) ℝ} {W X R : Matrix (Fin n) (Fin n) ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX_diag : X.IsDiag) (hlmi : (-vscSynthesisBlock ξ B W X R Z).PosDef) :
    X.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isDiag hX_diag) fun v hv ↦ ?_
  have hv_sum : ((0 : Fin n → ℝ) ⊕ᵥ v) ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by
    simpa using congrFun h0 (Sum.inr i)
  have hpos := hlmi.dotProduct_mulVec_pos hv_sum
  have heval : star ((0 : Fin n → ℝ) ⊕ᵥ v) ⬝ᵥ
      (-vscSynthesisBlock ξ B W X R Z) *ᵥ ((0 : Fin n → ℝ) ⊕ᵥ v) =
      (2 * ξ) * (v ⬝ᵥ X *ᵥ v) := by
    simp [vscSynthesisBlock_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heval] at hpos
  simpa only [star_trivial] using (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * ξ)).mp hpos

/-- Congruence and projection step in the proof of Theorem 1: if `-vscSynthesisBlock ξ B W X R Z` is
positive definite (`ξ > 0`) for diagonal `X`, then `-(P * B * K + Kᵀ * Bᵀ * P + Q)` is positive
definite for `K = Z X⁻¹`, `P = X⁻¹ W X⁻¹`, and `Q = X⁻¹ R X⁻¹`. -/
theorem lyapunov_ineq_vertex_of_vscSynthesisBlock {n m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {B : Matrix (Fin n) (Fin m) ℝ} {W X R : Matrix (Fin n) (Fin n) ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hX_diag : X.IsDiag)
    (hlmi : (-vscSynthesisBlock ξ B W X R Z).PosDef) :
    let K := vscGain Z X
    let P := vscLyapunovMatrix W X
    let Q := vscDecayMatrix R X
    (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef := by
  intro K P Q
  have hX : X.PosDef := posDef_X_of_vscSynthesisBlock_neg hξ hX_diag hlmi
  have hXinv_symm : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdetX
  have hXX' : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hdetX
  have hBZX : B * Z * X⁻¹ = B * K := by dsimp only [K, vscGain_def]; rw [Matrix.mul_assoc]
  have hZBX : X⁻¹ * Zᵀ * Bᵀ = Kᵀ * Bᵀ := by
    have ht := congrArg Matrix.transpose hBZX
    simpa [Matrix.transpose_mul, hXinv_symm, Matrix.mul_assoc] using ht
  let G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks X⁻¹ 0 (X⁻¹ * B * K) 0
  let F : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := G.submatrix id Sum.inl
  have hF_inj : Function.Injective F.mulVec := by
    intro v₁ v₂ hv
    have hXinv_eq : X⁻¹ *ᵥ v₁ = X⁻¹ *ᵥ v₂ := funext fun i ↦ by
      simpa [F, G, Matrix.mulVec, dotProduct] using congrFun hv (Sum.inl i)
    calc v₁ = (X * X⁻¹) *ᵥ v₁ := by rw [hXX, Matrix.one_mulVec]
      _ = X *ᵥ (X⁻¹ *ᵥ v₁) := (Matrix.mulVec_mulVec v₁ X X⁻¹).symm
      _ = X *ᵥ (X⁻¹ *ᵥ v₂) := by rw [hXinv_eq]
      _ = (X * X⁻¹) *ᵥ v₂ := Matrix.mulVec_mulVec v₂ X X⁻¹
      _ = v₂ := by rw [hXX, Matrix.one_mulVec]
  have hpos := hlmi.conjTranspose_mul_mul_same hF_inj
  have hG_top : (Gᴴ * (-vscSynthesisBlock ξ B W X R Z) * G).toBlocks₁₁ =
      -(P * B * K + Kᵀ * Bᵀ * P + Q) := by
    have hGh : Gᴴ = Matrix.fromBlocks X⁻¹ (Kᵀ * Bᵀ * X⁻¹) 0 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G, Matrix.fromBlocks_transpose, Matrix.transpose_mul, hXinv_symm, Matrix.mul_assoc]
    rw [hGh, vscSynthesisBlock_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
    let A := X⁻¹ * B * K
    let At := Kᵀ * Bᵀ * X⁻¹
    let Mξ := At * B * K
    have h1 : X⁻¹ * -(B * Z + Zᵀ * Bᵀ + R) * X⁻¹ = -(A + At + Q) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, Matrix.mul_add, Matrix.add_mul,
        vscDecayMatrix_def, A, At, Q]
      congr 1; congr 1
      · calc X⁻¹ * (B * Z) * X⁻¹ = X⁻¹ * (B * Z * X⁻¹) := by simp [Matrix.mul_assoc]
          _ = X⁻¹ * B * K := by rw [hBZX, Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc X⁻¹ Zᵀ Bᵀ, hZBX]
    have h2 : At * -(W - X + ξ • (B * Z)) * X⁻¹ = -(Kᵀ * Bᵀ * P - At + ξ • Mξ) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · congr 1
        · simp [At, P, vscLyapunovMatrix_def, Matrix.mul_assoc]
        · calc At * X * X⁻¹ = At * (X * X⁻¹) := by simp [Matrix.mul_assoc]
            _ = At := by rw [hXX, Matrix.mul_one]
      · congr 1
        calc At * (B * Z) * X⁻¹ = At * (B * Z * X⁻¹) := by simp [Matrix.mul_assoc]
          _ = Mξ := by rw [hBZX]; simp [At, Mξ, Matrix.mul_assoc]
    have h3 : X⁻¹ * -(W - X + ξ • (Zᵀ * Bᵀ)) * A = -(P * B * K - A + ξ • Mξ) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · congr 1
        · simp [A, P, vscLyapunovMatrix_def, Matrix.mul_assoc]
        · rw [hXX', Matrix.one_mul]
      · congr 1
        calc X⁻¹ * (Zᵀ * Bᵀ) * A = (X⁻¹ * Zᵀ * Bᵀ) * A := by simp [Matrix.mul_assoc]
          _ = Mξ := by rw [hZBX]; simp [A, At, Mξ, Matrix.mul_assoc]
    have h4 : At * -(-(2 * ξ) • X) * A = (2 * ξ) • Mξ := by
      simp only [neg_smul, neg_neg, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc At * X * A = At * (X * X⁻¹) * B * K := by simp [A, Matrix.mul_assoc]
        _ = Mξ := by rw [hXX, Matrix.mul_one]
    change (X⁻¹ * -(B * Z + Zᵀ * Bᵀ + R) + At * -(W - X + ξ • (B * Z))) * X⁻¹ +
        (X⁻¹ * -(W - X + ξ • (Zᵀ * Bᵀ)) + At * -(-(2 * ξ) • X)) * (X⁻¹ * B * K) = _
    rw [Matrix.add_mul, Matrix.add_mul, h1, h2, show X⁻¹ * B * K = A from rfl, h3, h4, two_mul,
      add_smul]
    abel
  have hsub : Fᴴ * (-vscSynthesisBlock ξ B W X R Z) * F =
      (Gᴴ * (-vscSynthesisBlock ξ B W X R Z) * G).toBlocks₁₁ := by
    ext i j
    simp [F, Matrix.mul_apply, Matrix.toBlocks₁₁]
  rwa [hsub, hG_top] at hpos

/-- Convexity of the Lyapunov LMI across the polytopic input-matrix domain: if
`-(P * B_vert i * K + Kᵀ * (B_vert i)ᵀ * P + Q)` is positive definite at every vertex `i`, then
`-(P * B * K + Kᵀ * Bᵀ * P + Q)` is positive definite for every `B ∈ polytopicSet B_vert`. -/
theorem lyapunov_ineq_polytope_of_vertices {n m N : ℕ}
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hvert : ∀ i : Fin N, (-(P * B_vert i * K + Kᵀ * (B_vert i)ᵀ * P + Q)).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef := by
  obtain ⟨α, hα, rfl⟩ := mem_polytopicSet_iff.mp hB
  let M : Fin N → Matrix (Fin n) (Fin n) ℝ :=
    fun i ↦ -(P * B_vert i * K + Kᵀ * (B_vert i)ᵀ * P + Q)
  have hconv_M : (∑ i : Fin N, α i • M i).PosDef := by
    have hnonempty : (Finset.univ.filter fun i : Fin N ↦ 0 < α i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i : Fin N, α i = 0 := fun i ↦ by
        have hn : ¬ 0 < α i := fun hpos ↦ by
          have hmem : i ∈ (∅ : Finset (Fin N)) :=
            hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
          exact Finset.notMem_empty i hmem
        exact le_antisymm (not_lt.mp hn) (hα.1 i)
      have hsum0 : ∑ i : Fin N, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
      linarith [hα.2]
    have hsum_eq : (∑ i : Fin N, α i • M i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < α i), α i • M i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hle : α i ≤ 0 := not_lt.mp fun hpos ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      rw [le_antisymm hle (hα.1 i), zero_smul]
    rw [hsum_eq]
    exact Matrix.PosDef.finset_sum hnonempty fun i hi ↦
      (hvert i).smul (Finset.mem_filter.mp hi).2
  have hexpand : -(P * (∑ i, α i • B_vert i) * K + Kᵀ * (∑ i, α i • B_vert i)ᵀ * P + Q) =
      ∑ i : Fin N, α i • M i := by
    have hQ : Q = ∑ i : Fin N, α i • Q := by
      rw [← Finset.sum_smul, hα.2, one_smul]
    conv_lhs => rw [hQ]
    simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_sum, Matrix.transpose_smul, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, smul_add, smul_neg]
  rwa [hexpand]

/-- Polytopic Lyapunov inequality directly from the vertex LMIs `vscSynthesisBlock < 0`. -/
theorem lyapunov_ineq_polytope_of_vscSynthesisBlock {n m N : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {W X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX_diag : X.IsDiag)
    (hlmi : ∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    let K := vscGain Z X
    let P := vscLyapunovMatrix W X
    let Q := vscDecayMatrix R X
    (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef :=
  lyapunov_ineq_polytope_of_vertices
    (fun i ↦ lyapunov_ineq_vertex_of_vscSynthesisBlock hξ hX_diag (hlmi i)) hB

/-- Nonsingularity of `B * K` from the strict Lyapunov inequality
`P * B * K + Kᵀ * Bᵀ * P + Q < 0` with symmetric `P` and positive-semidefinite `Q`. -/
theorem isUnit_det_mul_of_lyapunov_ineq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP_symm : P.IsSymm) (hQ : Q.PosSemidef)
    (hlyap : (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef) :
    IsUnit (B * K).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv_eq
  by_contra hne
  let v : Fin n → ℝ := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hBKv : (B * K) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv_eq, sub_self]
  have hpos := hlyap.dotProduct_mulVec_pos hv_ne
  have h1 : v ⬝ᵥ (P * B * K) *ᵥ v = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hBKv, Matrix.mulVec_zero, dotProduct_zero]
  have h2 : v ⬝ᵥ (Kᵀ * Bᵀ * P) *ᵥ v = 0 := by
    have ht : Kᵀ * Bᵀ * P = (P * (B * K))ᵀ := by
      simp [Matrix.transpose_mul, hP_symm.eq, Matrix.mul_assoc]
    rw [ht, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      ← Matrix.mulVec_mulVec, hBKv, Matrix.mulVec_zero, zero_dotProduct]
  have hQ_nn : 0 ≤ v ⬝ᵥ Q *ᵥ v := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec,
    dotProduct_add, h1, h2, zero_add] at hpos
  linarith

/-! ### 2. Persidskii Lyapunov Dissipation and Theorem 1 (Robust VSC Stability) -/

/-- Quadratic-form bound from the Lyapunov matrix inequality: if `P` is symmetric and
`-(P * B * K + Kᵀ * Bᵀ * P + Q)` is positive semidefinite, then for every `η`,
`⟪P η, (B * K) η⟫ ≤ -(1 / 2) * ⟪η, Q η⟫`. -/
theorem inner_vsc_dissipation_le {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP_symm : P.IsSymm) (hlyap : (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosSemidef)
    (η : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (P.toEuclideanLin η) ((B * K).toEuclideanLin η) ≤
      -(1 / 2 : ℝ) * inner ℝ η (Q.toEuclideanLin η) := by
  have hnn : 0 ≤ η.ofLp ⬝ᵥ (-(P * B * K + Kᵀ * Bᵀ * P + Q)) *ᵥ η.ofLp := by
    simpa only [star_trivial] using hlyap.dotProduct_mulVec_nonneg η.ofLp
  have h1 : inner ℝ (P.toEuclideanLin η) ((B * K).toEuclideanLin η) =
      η.ofLp ⬝ᵥ (P * B * K) *ᵥ η.ofLp := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    change (P *ᵥ η.ofLp) ⬝ᵥ ((B * K) *ᵥ η.ofLp) = _
    rw [← hP_symm.eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hP_symm.eq,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : η.ofLp ⬝ᵥ (Kᵀ * Bᵀ * P) *ᵥ η.ofLp = η.ofLp ⬝ᵥ (P * B * K) *ᵥ η.ofLp := by
    have ht : Kᵀ * Bᵀ * P = (P * B * K)ᵀ := by
      simp [Matrix.transpose_mul, hP_symm.eq, Matrix.mul_assoc]
    rw [ht, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  have hQ : inner ℝ η (Q.toEuclideanLin η) = η.ofLp ⬝ᵥ Q *ᵥ η.ofLp :=
    Matrix.inner_toEuclideanLin_eq_dotProduct Q η η
  simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add, h2] at hnn
  rw [h1, hQ]
  linarith

/-- Almost-everywhere dissipation of the Persidskii Lyapunov function along any finite-horizon VSC
Filippov solution: when `P` is diagonal, `Q > 0`, and `P B K + Kᵀ Bᵀ P + Q < 0`, almost everywhere
on `[a, b]` (`a ≤ b`) where `σ t ≠ 0` one has
`deriv (persidskiiLyapunov P ∘ σ) t ≤ -((1 / 2) * Matrix.minEigenvalue Q)`. -/
theorem ae_deriv_persidskiiLyapunov_le_of_lyapunov_ineq {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP_diag : P.IsDiag) (hQ : Q.PosDef)
    (hlyap : (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef)
    {a b : ℝ} (hab : a ≤ b) {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsVSCSolutionOn B K a b σ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      σ t ≠ 0 →
        deriv (persidskiiLyapunov P ∘ σ) t ≤ -((1 / 2 : ℝ) * Matrix.minEigenvalue Q) := by
  have hP_symm : P.IsSymm := (isHermitian_of_isDiag hP_diag).isSymm
  have hdet : IsUnit (B * K).det := isUnit_det_mul_of_lyapunov_ineq hP_symm hQ.posSemidef hlyap
  filter_upwards [ae_deriv_persidskiiLyapunov_eq hP_diag hab hsol.isAbsolutelyContinuousOn,
    ae_extendedEquivControl_mem hdet hab hsol] with t hchain ⟨hBK_eq, hu_mem⟩ hσt
  let u := extendedEquivControl B K σ t
  rw [hchain u hu_mem, ← hBK_eq]
  have hdiss := inner_vsc_dissipation_le hP_symm hlyap.posSemidef u
  have hu_norm : 1 ≤ ‖u‖ := one_le_norm_of_mem_euclideanSetValuedSgn_of_ne_zero hσt hu_mem
  have hQ_min : 0 < Matrix.minEigenvalue Q := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim (σ t) 0) hσt
    · have : NeZero n := ⟨hn.ne'⟩
      exact (Matrix.minEigenvalue_pos_iff_posDef hQ.isHermitian.isSymm).mpr hQ
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hQ_low : Matrix.minEigenvalue Q ≤ inner ℝ u (Q.toEuclideanLin u) := by
    have h1 := Matrix.minEigenvalue_mul_dotProduct_le Q u.ofLp
    rw [hu_dot, ← Matrix.inner_toEuclideanLin_eq_dotProduct] at h1
    have hsq1 : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma isVSCSolutionOn_of_isVSCSolution {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsVSCSolution B K σ) {T : ℝ} (hT : 0 ≤ T) :
    IsVSCSolutionOn B K 0 T σ := by
  rcases hT.eq_or_lt with rfl | hpos
  · exact (hsol.2 1 zero_lt_one).mono le_rfl le_rfl zero_le_one
  · exact hsol.2 T hpos

/-- Linear decay of `persidskiiLyapunov P (σ T)` along any global VSC solution `σ` while
`σ T ≠ 0` (`T ≥ 0`):
`persidskiiLyapunov P (σ T) ≤ persidskiiLyapunov P (σ 0) - (1 / 2) * Matrix.minEigenvalue Q * T`.
-/
theorem persidskiiLyapunov_le_sub_of_ne_zero {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP_diag : P.IsDiag) (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsVSCSolution B K σ)
    {T : ℝ} (hT : 0 ≤ T) (hσT : σ T ≠ 0) :
    persidskiiLyapunov P (σ T) ≤
      persidskiiLyapunov P (σ 0) - (1 / 2 : ℝ) * Matrix.minEigenvalue Q * T := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim (σ T) 0) hσT
    · exact hn
  have : NeZero n := ⟨hn.ne'⟩
  have hP_min : 0 < Matrix.minEigenvalue P :=
    (Matrix.minEigenvalue_pos_iff_posDef hP.isHermitian.isSymm).mpr hP
  have hQ_min : 0 < Matrix.minEigenvalue Q :=
    (Matrix.minEigenvalue_pos_iff_posDef hQ.isHermitian.isSymm).mpr hQ
  exact lyapunov_le_sub_mul_of_ne_zero hT hP_min (by positivity)
    (persidskiiLyapunov_zero P) (minEigenvalue_mul_norm_le_persidskiiLyapunov hP)
    (fun S hS ↦ isAbsolutelyContinuousOn_persidskiiLyapunov_comp P hS
      (ODE.IsNonautDiffInclusionSolFrom.isAbsolutelyContinuousOn hsol hS))
    (fun S hS ↦ ae_deriv_persidskiiLyapunov_le_of_lyapunov_ineq hP_diag hQ hlyap hS
      (isVSCSolutionOn_of_isVSCSolution hsol hS)) hσT

/-- Explicit finite-time reaching bound for the closed-loop VSC system: under diagonal `P > 0`,
`Q > 0`, and `P B K + Kᵀ Bᵀ P + Q < 0`, every global VSC solution `σ` satisfies `σ t = 0` for all
`t ≥ 2 * persidskiiLyapunov P (σ 0) / Matrix.minEigenvalue Q`. -/
theorem vsc_reaching_time_bound_of_lyapunov_ineq {n m : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP_diag : P.IsDiag) (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsVSCSolution B K σ)
    {t : ℝ} (ht : 2 * persidskiiLyapunov P (σ 0) / Matrix.minEigenvalue Q ≤ t) :
    σ t = 0 := by
  have hP_min : 0 < Matrix.minEigenvalue P :=
    (Matrix.minEigenvalue_pos_iff_posDef hP.isHermitian.isSymm).mpr hP
  have hQ_min : 0 < Matrix.minEigenvalue Q :=
    (Matrix.minEigenvalue_pos_iff_posDef hQ.isHermitian.isSymm).mpr hQ
  have hdiv : persidskiiLyapunov P (σ 0) / ((1 / 2 : ℝ) * Matrix.minEigenvalue Q) ≤ t := by
    have heq : persidskiiLyapunov P (σ 0) / ((1 / 2 : ℝ) * Matrix.minEigenvalue Q) =
        2 * persidskiiLyapunov P (σ 0) / Matrix.minEigenvalue Q := by
      field_simp [hQ_min.ne']
    exact heq.trans_le ht
  exact eq_zero_of_lyapunov_ae_dissipation hP_min (by positivity) (persidskiiLyapunov_zero P)
    (minEigenvalue_mul_norm_le_persidskiiLyapunov hP)
    (fun T hT ↦ isAbsolutelyContinuousOn_persidskiiLyapunov_comp P hT
      (ODE.IsNonautDiffInclusionSolFrom.isAbsolutelyContinuousOn hsol hT))
    (fun T hT ↦ ae_deriv_persidskiiLyapunov_le_of_lyapunov_ineq hP_diag hQ hlyap hT
      (isVSCSolutionOn_of_isVSCSolution hsol hT)) hdiv

/-- **Robust multivariable VSC global finite-time stability.**
Given `ξ > 0`, diagonal matrices `W, X : Matrix (Fin n) (Fin n) ℝ`, a symmetric matrix `R`, and a
full matrix `Z : Matrix (Fin m) (Fin n) ℝ` satisfying `W > 0`, `R > 0`, and
`vscSynthesisBlock ξ (B_vert i) W X R Z < 0` for all `i : Fin N`, the origin of the closed-loop
VSC Filippov system with gain `K = Z X⁻¹` is globally finite-time stable for every input matrix
`B ∈ polytopicSet B_vert`. -/
theorem vsc_isGloballyFiniteTimeStable_of_lmi {n m N : ℕ} [NeZero N] {ξ : ℝ} (hξ : 0 < ξ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {W X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hW_diag : W.IsDiag) (hX_diag : X.IsDiag) (hW_pos : W.PosDef) (hR_pos : R.PosDef)
    (hlmi : ∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    IsGloballyFiniteTimeStable (vscClosedLoopField B (vscGain Z X)) := by
  let K := vscGain Z X
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨fun σ₀ ↦ ?_, fun ε hε ↦ ⟨1, zero_lt_one, fun σ _ _ t _ ↦ ?_⟩, fun σ _ ↦ ?_⟩,
      fun σ _ ↦ ⟨0, le_rfl, fun t _ ↦ Subsingleton.elim _ _⟩⟩
    · obtain ⟨σ, h0, hs⟩ := exists_isVSCSolution B K σ₀
      exact ⟨σ, h0, hs⟩
    · rw [Subsingleton.elim (σ t) 0, norm_zero]; exact hε
    · exact tendsto_const_nhds.congr fun t ↦ Subsingleton.elim 0 (σ t)
  · have : NeZero n := ⟨hn.ne'⟩
    have hX_pos : X.PosDef := posDef_X_of_vscSynthesisBlock_neg hξ hX_diag (hlmi 0)
    let P := vscLyapunovMatrix W X
    let Q := vscDecayMatrix R X
    have hP_diag : P.IsDiag := isDiag_vscLyapunovMatrix hW_diag hX_diag
    have hP_pos : P.PosDef := posDef_vscLyapunovMatrix hW_pos hX_pos
    have hQ_pos : Q.PosDef := posDef_vscDecayMatrix hR_pos hX_pos
    have hlyap : (-(P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef :=
      lyapunov_ineq_polytope_of_vscSynthesisBlock hξ hX_diag hlmi hB
    have hP_min : 0 < Matrix.minEigenvalue P :=
      (Matrix.minEigenvalue_pos_iff_posDef hP_pos.isHermitian.isSymm).mpr hP_pos
    have hQ_min : 0 < Matrix.minEigenvalue Q :=
      (Matrix.minEigenvalue_pos_iff_posDef hQ_pos.isHermitian.isSymm).mpr hQ_pos
    have hsum_pos : 0 < ∑ i : Fin n, |P i i| := by
      refine Finset.sum_pos (fun i _ ↦ abs_pos.mpr (diag_pos_of_posDef hP_pos i).ne')
        Finset.univ_nonempty
    exact isGloballyFiniteTimeStable_of_lyapunov_ae_dissipation hP_min hsum_pos
      (by positivity : 0 < (1 / 2 : ℝ) * Matrix.minEigenvalue Q)
      (minEigenvalue_mul_norm_le_persidskiiLyapunov hP_pos)
      (persidskiiLyapunov_le_sum_abs_mul_norm P)
      (exists_isVSCSolution B K)
      (fun σ hσ T hT ↦ isAbsolutelyContinuousOn_persidskiiLyapunov_comp P hT
        (hσ.isAbsolutelyContinuousOn hT))
      (fun σ hσ T hT ↦ ae_deriv_persidskiiLyapunov_le_of_lyapunov_ineq hP_diag hQ_pos hlyap hT
        (isVSCSolutionOn_of_isVSCSolution hσ hT))

/-- **Robust multivariable VSC global asymptotic stability** (the literal conclusion of the main VSC
synthesis theorem). -/
theorem vsc_isGloballyAsymptoticallyStable_of_lmi {n m N : ℕ} [NeZero N] {ξ : ℝ} (hξ : 0 < ξ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {W X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hW_diag : W.IsDiag) (hX_diag : X.IsDiag) (hW_pos : W.PosDef) (hR_pos : R.PosDef)
    (hlmi : ∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    IsGloballyAsymptoticallyStable (vscClosedLoopField B (vscGain Z X)) :=
  (vsc_isGloballyFiniteTimeStable_of_lmi hξ hW_diag hX_diag hW_pos hR_pos hlmi
    hB).isGloballyAsymptoticallyStable

/-! ### 3. Reaching-Time and Initial-Condition LMI Constraints and Convex Optimization -/

/-- Reaching-time decay-rate LMI block
$$\begin{bmatrix} R & X \\ X & \rho_{\mathrm{vsc}} I \end{bmatrix}.$$ -/
def vscMaximizeQBlock {n : ℕ} (ρ : ℝ) (R X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks R X X (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `vscMaximizeQBlock`. -/
theorem vscMaximizeQBlock_def {n : ℕ} (ρ : ℝ) (R X : Matrix (Fin n) (Fin n) ℝ) :
    vscMaximizeQBlock ρ R X =
      Matrix.fromBlocks R X X (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Initial-condition domain enlargement LMI block
$$\begin{bmatrix} \varphi_{\mathrm{vsc}} I & I \\ I & 2 X - W \end{bmatrix}.$$ -/
def vscMaximizeV0Block {n : ℕ} (φ : ℝ) (W X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 (2 • X - W)

/-- Definitional unfolding of `vscMaximizeV0Block`. -/
theorem vscMaximizeV0Block_def {n : ℕ} (φ : ℝ) (W X : Matrix (Fin n) (Fin n) ℝ) :
    vscMaximizeV0Block φ W X =
      Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 (2 • X - W) := rfl

/-- Schur complement consequence of `vscMaximizeQBlock ρ R X ≥ 0` (`ρ > 0`, `X > 0`):
`Q = X⁻¹ R X⁻¹ ≥ ρ⁻¹ • 1` in Loewner order. -/
theorem vscDecayMatrix_ge_inv_smul_one_of_vscMaximizeQBlock {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {R X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (hblock : (vscMaximizeQBlock ρ R X).PosSemidef) :
    ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ vscDecayMatrix R X := by
  have hD : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hρ
  let _ : Invertible (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) := hD.isUnit.invertible
  have hX_herm : Xᴴ = X := hX.isHermitian
  have hblock' : (Matrix.fromBlocks R X Xᴴ (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
    rwa [hX_herm]
  have hschur : (R - X * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Xᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ R X hD).mp hblock'
  have hinv_D : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hρ.ne',
      one_smul]
  rw [hinv_D, hX_herm] at hschur
  have hconj := hschur.conjTranspose_mul_mul_same X⁻¹
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hXinv_herm : (X⁻¹)ᴴ = X⁻¹ := hX.inv.isHermitian
  have hsimp : (X⁻¹)ᴴ * (R - X * (ρ⁻¹ • 1) * X) * X⁻¹ =
      vscDecayMatrix R X - ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hXinv_herm, Matrix.mul_sub, Matrix.sub_mul, vscDecayMatrix_def]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc X⁻¹ X X, Matrix.nonsing_inv_mul X hdetX, Matrix.one_mul,
      Matrix.mul_nonsing_inv X hdetX]
  rw [hsimp, ← Matrix.le_iff] at hconj
  exact hconj

/-- Minimum-eigenvalue bound `ρ⁻¹ ≤ Matrix.minEigenvalue (vscDecayMatrix R X)` deduced from
`vscMaximizeQBlock ρ R X ≥ 0` (`ρ > 0`, `X > 0`). -/
theorem minEigenvalue_vscDecayMatrix_ge_of_vscMaximizeQBlock {n : ℕ} [NeZero n]
    {ρ : ℝ} (hρ : 0 < ρ) {R X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (hblock : (vscMaximizeQBlock ρ R X).PosSemidef) :
    ρ⁻¹ ≤ Matrix.minEigenvalue (vscDecayMatrix R X) := by
  have hloew := vscDecayMatrix_ge_inv_smul_one_of_vscMaximizeQBlock hρ hX hblock
  rw [Matrix.le_iff] at hloew
  obtain ⟨v, hv, hmin⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (vscDecayMatrix R X)
  rw [← hmin]
  have hnn : 0 ≤ v ⬝ᵥ (vscDecayMatrix R X - ρ⁻¹ • 1) *ᵥ v := by
    simpa only [star_trivial] using hloew.dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hv, mul_one] at hnn
  linarith

/-- Schur complement and matrix Young inequality consequence of `vscMaximizeV0Block φ W X ≥ 0`
(`φ > 0`, `W > 0`, `X > 0`): `vscLyapunovMatrix W X ≤ φ • 1` in Loewner order. -/
theorem vscLyapunovMatrix_le_smul_one_of_vscMaximizeV0Block {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {W X : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (hX : X.PosDef)
    (hblock : (vscMaximizeV0Block φ W X).PosSemidef) :
    vscLyapunovMatrix W X ≤ φ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let P := vscLyapunovMatrix W X
  have hP : P.PosDef := posDef_vscLyapunovMatrix hW hX
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdetX
  have hXX' : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hdetX
  have hXPX : X * P * X = W := by
    calc X * (X⁻¹ * W * X⁻¹) * X
        = (X * X⁻¹) * W * (X⁻¹ * X) := by simp [Matrix.mul_assoc]
      _ = W := by rw [hXX, hXX', Matrix.one_mul, Matrix.mul_one]
  have hA : (φ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hφ
  let _ : Invertible (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) := hA.isUnit.invertible
  have hblock' :
      (Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 (1 : Matrix (Fin n) (Fin n) ℝ)ᴴ
        (2 • X - W)).PosSemidef := by
    simpa [vscMaximizeV0Block_def] using hblock
  have hschur : ((2 • X - W) - 1ᴴ * (φ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * 1).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ 1 (2 • X - W) hA).mp hblock'
  have hinv_A : (φ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = φ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hφ.ne',
      one_smul]
  rw [hinv_A, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.le_iff] at hschur
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdetP
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdetP
  have hX_herm : Xᴴ = X := hX.isHermitian
  have hPinv_herm : (P⁻¹)ᴴ = P⁻¹ := hP.inv.isHermitian
  have hyoung : 2 • X - W ≤ P⁻¹ := by
    rw [Matrix.le_iff]
    have hsq_psd : ((P⁻¹ - X)ᴴ * P * (P⁻¹ - X)).PosSemidef :=
      hP.posSemidef.conjTranspose_mul_mul_same (P⁻¹ - X)
    have hsq_eq : (P⁻¹ - X)ᴴ * P * (P⁻¹ - X) = P⁻¹ - (2 • X - W) := by
      rw [Matrix.conjTranspose_sub, hPinv_herm, hX_herm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.sub_mul, hPP', Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_assoc X P P⁻¹, hPP, Matrix.mul_one, hXPX, two_smul]
      abel
    rwa [← hsq_eq]
  have hchain : φ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P⁻¹ := hschur.trans hyoung
  have hinv_ord := (Matrix.PosDef.one.smul (inv_pos.mpr hφ)).inv_le_inv hchain
  have hinv_inv_P : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hdetP
  have hinv_phi :
      (φ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = φ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hφ.ne',
      one_smul]
  rwa [hinv_inv_P, hinv_phi] at hinv_ord

/-- Initial-condition domain inclusion $\mathcal{B}_{\mathrm{vsc}} \subseteq \Omega_{\mathrm{vsc}}$:
under `vscMaximizeV0Block φ W X ≥ 0` (`φ > 0`, diagonal `W > 0`, diagonal `X > 0`),
`vscBallSigmaSet n φ ⊆ vscOmegaSet (vscLyapunovMatrix W X)`. -/
theorem vscBallSigmaSet_subset_vscOmegaSet_of_vscMaximizeV0Block {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {W X : Matrix (Fin n) (Fin n) ℝ} (hW_diag : W.IsDiag) (hX_diag : X.IsDiag)
    (hW : W.PosDef) (hX : X.PosDef) (hblock : (vscMaximizeV0Block φ W X).PosSemidef) :
    vscBallSigmaSet n φ ⊆ vscOmegaSet (vscLyapunovMatrix W X) := by
  intro σ hσ
  let P := vscLyapunovMatrix W X
  have hP_diag : P.IsDiag := isDiag_vscLyapunovMatrix hW_diag hX_diag
  have hP_le : P ≤ φ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    vscLyapunovMatrix_le_smul_one_of_vscMaximizeV0Block hφ hW hX hblock
  rw [Matrix.le_iff] at hP_le
  rw [mem_vscOmegaSet_iff, persidskiiLyapunov_eq_quadForm_vscSqrtCoord hP_diag,
    Matrix.inner_toEuclideanLin_eq_dotProduct]
  let x := vscSqrtCoord σ
  have hnn : 0 ≤ x.ofLp ⬝ᵥ (φ • (1 : Matrix (Fin n) (Fin n) ℝ) - P) *ᵥ x.ofLp := by
    simpa only [star_trivial] using hP_le.dotProduct_mulVec_nonneg x.ofLp
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hnn
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = inner ℝ x x := by
    simpa using (Matrix.inner_toEuclideanLin_eq_dotProduct 1 x x).symm
  rw [hx_dot] at hnn
  have hball : inner ℝ x x ≤ φ⁻¹ := mem_vscBallSigmaSet_iff.mp hσ
  have hmul : φ * inner ℝ x x ≤ 1 := by
    calc φ * inner ℝ x x ≤ φ * φ⁻¹ := mul_le_mul_of_nonneg_left hball hφ.le
      _ = 1 := mul_inv_cancel₀ hφ.ne'
  linarith

/-- Guaranteed reaching-time bound `σ t = 0` for all `t ≥ 2 * ρ` when `σ 0 ∈ vscOmegaSet P` and the
synthesis + decay-rate LMIs hold (`n > 0`). -/
theorem vsc_guaranteed_reaching_time_of_omega {n m N : ℕ} [NeZero n] [NeZero N]
    {ξ ρ : ℝ} (hξ : 0 < ξ) (hρ : 0 < ρ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {W X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hW_diag : W.IsDiag) (hX_diag : X.IsDiag) (hW_pos : W.PosDef) (hR_pos : R.PosDef)
    (hlmi : ∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef)
    (hmaxQ : (vscMaximizeQBlock ρ R X).PosSemidef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsVSCSolution B (vscGain Z X) σ)
    (hinit : σ 0 ∈ vscOmegaSet (vscLyapunovMatrix W X))
    {t : ℝ} (ht : 2 * ρ ≤ t) :
    σ t = 0 := by
  have hX_pos : X.PosDef := posDef_X_of_vscSynthesisBlock_neg hξ hX_diag (hlmi 0)
  let P := vscLyapunovMatrix W X
  let Q := vscDecayMatrix R X
  have hP_diag : P.IsDiag := isDiag_vscLyapunovMatrix hW_diag hX_diag
  have hP_pos : P.PosDef := posDef_vscLyapunovMatrix hW_pos hX_pos
  have hQ_pos : Q.PosDef := posDef_vscDecayMatrix hR_pos hX_pos
  have hlyap := lyapunov_ineq_polytope_of_vscSynthesisBlock hξ hX_diag hlmi hB
  have hQ_ge : ρ⁻¹ ≤ Matrix.minEigenvalue Q :=
    minEigenvalue_vscDecayMatrix_ge_of_vscMaximizeQBlock hρ hX_pos hmaxQ
  have hQ_min_pos : 0 < Matrix.minEigenvalue Q :=
    (Matrix.minEigenvalue_pos_iff_posDef hQ_pos.isHermitian.isSymm).mpr hQ_pos
  have hV0_nn : 0 ≤ persidskiiLyapunov P (σ 0) := persidskiiLyapunov_nonneg hP_pos (σ 0)
  have hV0_le1 : persidskiiLyapunov P (σ 0) ≤ 1 := mem_vscOmegaSet_iff.mp hinit
  have hbound : 2 * persidskiiLyapunov P (σ 0) / Matrix.minEigenvalue Q ≤ 2 * ρ := by
    rw [div_le_iff₀ hQ_min_pos]
    calc 2 * persidskiiLyapunov P (σ 0) ≤ 2 * 1 := by linarith
      _ = 2 * ρ * ρ⁻¹ := by field_simp [hρ.ne']
      _ ≤ 2 * ρ * Matrix.minEigenvalue Q :=
          mul_le_mul_of_nonneg_left hQ_ge (by positivity)
  exact vsc_reaching_time_bound_of_lyapunov_ineq hP_diag hP_pos hQ_pos hlyap hsol (hbound.trans ht)

/-- Guaranteed reaching-time bound `σ t = 0` for all `t ≥ 2 * ρ` when `σ 0 ∈ vscBallSigmaSet n φ`
and all four VSC optimization LMIs hold (`n > 0`). -/
theorem vsc_guaranteed_reaching_time_of_ball {n m N : ℕ} [NeZero n] [NeZero N]
    {ξ ρ φ : ℝ} (hξ : 0 < ξ) (hρ : 0 < ρ) (hφ : 0 < φ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {W X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hW_diag : W.IsDiag) (hX_diag : X.IsDiag) (hW_pos : W.PosDef) (hR_pos : R.PosDef)
    (hlmi : ∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef)
    (hmaxQ : (vscMaximizeQBlock ρ R X).PosSemidef)
    (hmaxV0 : (vscMaximizeV0Block φ W X).PosSemidef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsVSCSolution B (vscGain Z X) σ)
    (hinit : σ 0 ∈ vscBallSigmaSet n φ) {t : ℝ} (ht : 2 * ρ ≤ t) :
    σ t = 0 := by
  have hX_pos : X.PosDef := posDef_X_of_vscSynthesisBlock_neg hξ hX_diag (hlmi 0)
  exact vsc_guaranteed_reaching_time_of_omega hξ hρ hW_diag hX_diag hW_pos hR_pos hlmi hmaxQ hB hsol
    (vscBallSigmaSet_subset_vscOmegaSet_of_vscMaximizeV0Block hφ hW_diag hX_diag hW_pos hX_pos
      hmaxV0 hinit) ht

/-- Feasibility predicate for the VSC convex reaching-time optimization problem at fixed tuning
parameter `ξ > 0` and initial-condition radius parameter `φ > 0`. -/
def IsVSCDesignFeasible {n m N : ℕ} (ξ φ : ℝ) (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (ρ : ℝ) (R W X : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  W.IsDiag ∧ X.IsDiag ∧ W.PosDef ∧ R.PosDef ∧
    (∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef) ∧
    (vscMaximizeQBlock ρ R X).PosSemidef ∧
    (vscMaximizeV0Block φ W X).PosSemidef

/-- Definitional unfolding of `IsVSCDesignFeasible`. -/
theorem isVSCDesignFeasible_def {n m N : ℕ} (ξ φ : ℝ)
    (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (ρ : ℝ) (R W X : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    IsVSCDesignFeasible ξ φ B_vert ρ R W X Z =
      (W.IsDiag ∧ X.IsDiag ∧ W.PosDef ∧ R.PosDef ∧
        (∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef) ∧
        (vscMaximizeQBlock ρ R X).PosSemidef ∧
        (vscMaximizeV0Block φ W X).PosSemidef) := rfl

/-- Characterization of `IsVSCDesignFeasible`. -/
@[simp, grind =]
theorem isVSCDesignFeasible_iff {n m N : ℕ} {ξ φ : ℝ}
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {ρ : ℝ} {R W X : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} :
    IsVSCDesignFeasible ξ φ B_vert ρ R W X Z ↔
      W.IsDiag ∧ X.IsDiag ∧ W.PosDef ∧ R.PosDef ∧
        (∀ i : Fin N, (-vscSynthesisBlock ξ (B_vert i) W X R Z).PosDef) ∧
        (vscMaximizeQBlock ρ R X).PosSemidef ∧
        (vscMaximizeV0Block φ W X).PosSemidef := Iff.rfl

/-- Joint convexity of the feasible decision-variable set `(ρ, R, W, X, Z)` of the VSC reaching-time
semidefinite program for fixed `ξ` and `φ`. -/
theorem convex_vscFeasibleSet {n m N : ℕ} (ξ φ : ℝ)
    (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ) :
    Convex ℝ {p : ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ |
      IsVSCDesignFeasible ξ φ B_vert p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  rw [convex_iff_forall_pos]
  rintro ⟨ρ₁, R₁, W₁, X₁, Z₁⟩ h₁ ⟨ρ₂, R₂, W₂, X₂, Z₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isVSCDesignFeasible_iff] at h₁ h₂ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rcases h₁ with ⟨hW₁d, hX₁d, hW₁p, hR₁p, hlmi₁, hQ₁, hV₁⟩
  rcases h₂ with ⟨hW₂d, hX₂d, hW₂p, hR₂p, hlmi₂, hQ₂, hV₂⟩
  refine ⟨(hW₁d.smul a).add (hW₂d.smul b), (hX₁d.smul a).add (hX₂d.smul b),
    (hW₁p.smul ha).add (hW₂p.smul hb), (hR₁p.smul ha).add (hR₂p.smul hb),
    fun i ↦ ?_, ?_, ?_⟩
  · have hlin : -vscSynthesisBlock ξ (B_vert i) (a • W₁ + b • W₂) (a • X₁ + b • X₂)
        (a • R₁ + b • R₂) (a • Z₁ + b • Z₂) =
        a • (-vscSynthesisBlock ξ (B_vert i) W₁ X₁ R₁ Z₁) +
          b • (-vscSynthesisBlock ξ (B_vert i) W₂ X₂ R₂ Z₂) := by
      ext (r | r) (c | c) <;>
        simp [vscSynthesisBlock_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul] <;> ring
    rw [hlin]
    exact ((hlmi₁ i).smul ha).add ((hlmi₂ i).smul hb)
  · have hlin : vscMaximizeQBlock (a * ρ₁ + b * ρ₂) (a • R₁ + b • R₂) (a • X₁ + b • X₂) =
        a • vscMaximizeQBlock ρ₁ R₁ X₁ + b • vscMaximizeQBlock ρ₂ R₂ X₂ := by
      ext (r | r) (c | c) <;> simp [vscMaximizeQBlock_def, add_mul, mul_assoc]
    rw [hlin]
    exact (hQ₁.smul ha.le).add (hQ₂.smul hb.le)
  · have hlin : vscMaximizeV0Block φ (a • W₁ + b • W₂) (a • X₁ + b • X₂) =
        a • vscMaximizeV0Block φ W₁ X₁ + b • vscMaximizeV0Block φ W₂ X₂ := by
      ext (r | r) (c | c)
      · simp only [vscMaximizeV0Block_def, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hrc : r = c
        · subst hrc; simp; linear_combination -φ * hab
        · simp [Matrix.one_apply_ne hrc]
      · simp only [vscMaximizeV0Block_def, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hrc : r = c
        · subst hrc; simp [hab]
        · simp [Matrix.one_apply_ne hrc]
      · simp only [vscMaximizeV0Block_def, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hrc : r = c
        · subst hrc; simp [hab]
        · simp [Matrix.one_apply_ne hrc]
      · simp [vscMaximizeV0Block_def]; ring
    rw [hlin]
    exact (hV₁.smul ha.le).add (hV₂.smul hb.le)

end

end Papers.arxiv_2411_10592
