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

public import Papers.arxiv_2411_10592.VSCDesign

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Robust Multivariable Unit Vector Control (UVC): Design and Optimization

This module formalizes, under standard Lean axioms, the linear matrix inequality (LMI) synthesis
and convex reaching-time optimization theory for multivariable unit vector control (UVC) of
polytopic uncertain MIMO systems.

## Main declarations

- **UVC synthesis LMI, Schur complement, and projection Young inequality**:
  `uvcSynthesisBlock`, `uvcGain`, `uvcLyapunovMatrix`, `uvcDecayMatrix`, `posDef_uvcLyapunovMatrix`,
  `posDef_uvcDecayMatrix`, `uvc_riccati_vertex_of_uvcSynthesisBlock`,
  `uvc_riccati_polytope_of_uvcSynthesisBlock`, `uvc_projection_young_ineq`,
  `uvc_dissipation_matrix_posDef`.
- **UVC Lyapunov dissipation and Theorem 2 (robust UVC global finite-time & asymptotic stability)**:
  `ae_deriv_uvcLyapunov_le_of_dissipation_matrix`, `uvcLyapunov_le_sub_of_ne_zero`,
  `uvc_reaching_time_bound_of_lmi`, `uvc_isGloballyFiniteTimeStable_of_lmi`,
  `uvc_isGloballyAsymptoticallyStable_of_lmi`.
- **UVC reaching-time & initial-condition LMI constraints and convex optimization**:
  `uvcMaximizeU0Block`, `uvcLyapunovMatrix_le_smul_one_of_uvcMaximizeU0Block`,
  `uvcBallSigmaSet_subset_uvcOmegaSet_of_uvcMaximizeU0Block`,
  `uvc_guaranteed_reaching_time_of_omega`, `uvc_guaranteed_reaching_time_of_ball`,
  `IsUVCDesignFeasible`, `convex_uvcFeasibleSet`.

## Source correspondence

- `autosam.tex`:
  - `\label{thm:2}`, `\eqref{eq:thm-1-2}`, `\eqref{eq:thm-2-2}`, `\eqref{eq:proof-thm2-2}`,
    `\eqref{eq:proof-thm2-3}`, `\eqref{eq:proof-thm2-4}`, `\eqref{eq:proof-thm2-5}`
    (`autosam.tex:449–511`): `uvcSynthesisBlock`, `uvcGain`, `uvcLyapunovMatrix`, `uvcDecayMatrix`,
    `uvc_riccati_polytope_of_uvcSynthesisBlock`, `uvc_projection_young_ineq`,
    `uvc_dissipation_matrix_posDef`, `ae_deriv_uvcLyapunov_le_of_dissipation_matrix`,
    `uvc_reaching_time_bound_of_lmi`, `uvc_isGloballyFiniteTimeStable_of_lmi`,
    `uvc_isGloballyAsymptoticallyStable_of_lmi`.
  - `\eqref{eq:maximize_U0}`, `\eqref{eq:Omega-set-2}`, `\eqref{eq:optmization_problem-3}`
    (`autosam.tex:514–543`): `uvcMaximizeU0Block`,
    `uvcLyapunovMatrix_le_smul_one_of_uvcMaximizeU0Block`,
    `uvcBallSigmaSet_subset_uvcOmegaSet_of_uvcMaximizeU0Block`,
    `uvc_guaranteed_reaching_time_of_omega`, `uvc_guaranteed_reaching_time_of_ball`,
    `IsUVCDesignFeasible`, `convex_uvcFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix MatrixOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_10592

noncomputable section

/-! ### 1. UVC Synthesis Block LMI, Schur Complement, and Projection Young Inequality -/

/-- The `2n × 2n` symmetric synthesis block matrix of the UVC design LMI:
$$\begin{bmatrix}
  B Z + Z^\top B^\top + \frac{\mu}{4} I + R & Z^\top B^\top \\
  B Z & -\mu I
\end{bmatrix}.$$ -/
def uvcSynthesisBlock {n m : ℕ} (μ : ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X R : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let _ := X
  Matrix.fromBlocks
    (B * Z + Zᵀ * Bᵀ + (μ / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) + R) (Zᵀ * Bᵀ)
    (B * Z) (-μ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `uvcSynthesisBlock`. -/
theorem uvcSynthesisBlock_def {n m : ℕ} (μ : ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (X R : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    uvcSynthesisBlock μ B X R Z =
      Matrix.fromBlocks
        (B * Z + Zᵀ * Bᵀ + (μ / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) + R) (Zᵀ * Bᵀ)
        (B * Z) (-μ • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Synthesized UVC gain matrix $K = Z X^{-1}$. -/
def uvcGain {n m : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Z * X⁻¹

/-- Definitional unfolding of `uvcGain`. -/
theorem uvcGain_def {n m : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    uvcGain Z X = Z * X⁻¹ := rfl

/-- Synthesized symmetric UVC Lyapunov matrix $P = X^{-1}$. -/
def uvcLyapunovMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := X⁻¹

/-- Definitional unfolding of `uvcLyapunovMatrix`. -/
theorem uvcLyapunovMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    uvcLyapunovMatrix X = X⁻¹ := rfl

/-- Synthesized UVC decay-rate matrix $Q = X^{-1} R X^{-1}$. -/
def uvcDecayMatrix {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X⁻¹ * R * X⁻¹

/-- Definitional unfolding of `uvcDecayMatrix`. -/
theorem uvcDecayMatrix_def {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℝ) :
    uvcDecayMatrix R X = X⁻¹ * R * X⁻¹ := rfl

/-- When `X > 0`, `uvcLyapunovMatrix X = X⁻¹` is positive definite. -/
theorem posDef_uvcLyapunovMatrix {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (uvcLyapunovMatrix X).PosDef := hX.inv

/-- When `R > 0` and `X > 0`, `uvcDecayMatrix R X = X⁻¹ R X⁻¹` is positive definite. -/
theorem posDef_uvcDecayMatrix {n : ℕ} {R X : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hX : X.PosDef) : (uvcDecayMatrix R X).PosDef :=
  posDef_vscDecayMatrix hR hX

/-- Congruence and Schur-complement step at a single vertex `B`: if `μ > 0`, `X > 0`, and
`-uvcSynthesisBlock μ B X R Z` is positive definite, then
`-(μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) + P * B * K + Kᵀ * Bᵀ * P + Q)` is positive
definite for `K = Z X⁻¹`, `P = X⁻¹`, and `Q = X⁻¹ R X⁻¹`. -/
theorem uvc_riccati_vertex_of_uvcSynthesisBlock {n m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {B : Matrix (Fin n) (Fin m) ℝ} {X R : Matrix (Fin n) (Fin n) ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hX : X.PosDef)
    (hlmi : (-uvcSynthesisBlock μ B X R Z).PosDef) :
    let K := uvcGain Z X
    let P := uvcLyapunovMatrix X
    let Q := uvcDecayMatrix R X
    (-(μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) + P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef := by
  intro K P Q
  have hXinv_symm : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdetX
  have hBZX : B * Z * X⁻¹ = B * K := by dsimp only [K, uvcGain_def]; rw [Matrix.mul_assoc]
  have hZBX : X⁻¹ * Zᵀ * Bᵀ = Kᵀ * Bᵀ := by
    have ht := congrArg Matrix.transpose hBZX
    simpa [Matrix.transpose_mul, hXinv_symm, Matrix.mul_assoc] using ht
  let G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks X⁻¹ 0 (μ⁻¹ • (B * K)) 0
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
  have hG_top : (Gᴴ * (-uvcSynthesisBlock μ B X R Z) * G).toBlocks₁₁ =
      -(μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) + P * B * K + Kᵀ * Bᵀ * P + Q) := by
    have hGh : Gᴴ = Matrix.fromBlocks X⁻¹ (μ⁻¹ • (Kᵀ * Bᵀ)) 0 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G, Matrix.fromBlocks_transpose, Matrix.transpose_mul, hXinv_symm]
    rw [hGh, uvcSynthesisBlock_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
    have h1 : X⁻¹ * -(B * Z + Zᵀ * Bᵀ + (μ / 4) • 1 + R) * X⁻¹ =
        -(P * B * K + Kᵀ * Bᵀ * P + (μ / 4) • (P * P) + Q) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, P, Q, uvcLyapunovMatrix_def,
        uvcDecayMatrix_def]
      congr 1; congr 1; congr 1
      · calc X⁻¹ * (B * Z) * X⁻¹ = X⁻¹ * (B * Z * X⁻¹) := by simp [Matrix.mul_assoc]
          _ = X⁻¹ * B * K := by rw [hBZX, Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc X⁻¹ Zᵀ Bᵀ, hZBX]
    have h2 : μ⁻¹ • (Kᵀ * Bᵀ) * -(B * Z) * X⁻¹ = -(μ⁻¹ • (Kᵀ * Bᵀ * B * K)) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, Matrix.smul_mul]
      congr 1
      calc Kᵀ * Bᵀ * (B * Z) * X⁻¹ = Kᵀ * Bᵀ * (B * Z * X⁻¹) := by simp [Matrix.mul_assoc]
        _ = Kᵀ * Bᵀ * B * K := by rw [hBZX]; simp [Matrix.mul_assoc]
    have h3 : X⁻¹ * -(Zᵀ * Bᵀ) * (μ⁻¹ • (B * K)) = -(μ⁻¹ • (Kᵀ * Bᵀ * B * K)) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, smul_neg]
      congr 2
      calc X⁻¹ * (Zᵀ * Bᵀ) * (B * K) = (X⁻¹ * Zᵀ * Bᵀ) * (B * K) := by simp [Matrix.mul_assoc]
        _ = Kᵀ * Bᵀ * B * K := by rw [hZBX]; simp [Matrix.mul_assoc]
    have h4 : μ⁻¹ • (Kᵀ * Bᵀ) * -(-μ • 1) * (μ⁻¹ • (B * K)) = μ⁻¹ • (Kᵀ * Bᵀ * B * K) := by
      simp only [neg_smul, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      have hscalar : μ⁻¹ * (μ * μ⁻¹) = μ⁻¹ := by field_simp [hμ.ne']
      rw [hscalar]
      simp [Matrix.mul_assoc]
    change (X⁻¹ * -(B * Z + Zᵀ * Bᵀ + (μ / 4) • 1 + R) + μ⁻¹ • (Kᵀ * Bᵀ) * -(B * Z)) * X⁻¹ +
        (X⁻¹ * -(Zᵀ * Bᵀ) + μ⁻¹ • (Kᵀ * Bᵀ) * -(-μ • 1)) * (μ⁻¹ • (B * K)) = _
    rw [Matrix.add_mul, Matrix.add_mul, h1, h2, h3, h4]
    abel
  have hsub : Fᴴ * (-uvcSynthesisBlock μ B X R Z) * F =
      (Gᴴ * (-uvcSynthesisBlock μ B X R Z) * G).toBlocks₁₁ := by
    ext i j
    simp [F, Matrix.mul_apply, Matrix.toBlocks₁₁]
  rwa [hsub, hG_top] at hpos

/-- Polytopic extension of the UVC Riccati-type inequality: if `μ > 0`, `X > 0`, and
`-uvcSynthesisBlock μ (B_vert i) X R Z` is positive definite for every vertex `i : Fin N`, then
for every `B ∈ polytopicSet B_vert`,
`-(μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) + P * B * K + Kᵀ * Bᵀ * P + Q)` is positive
definite. -/
theorem uvc_riccati_polytope_of_uvcSynthesisBlock {n m N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    let K := uvcGain Z X
    let P := uvcLyapunovMatrix X
    let Q := uvcDecayMatrix R X
    (-(μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) + P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef := by
  obtain ⟨α, hα, rfl⟩ := mem_polytopicSet_iff.mp hB
  have hconv : (-uvcSynthesisBlock μ (∑ i, α i • B_vert i) X R Z).PosDef := by
    have hnonempty : (Finset.univ.filter fun i : Fin N ↦ 0 < α i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i : Fin N, α i = 0 := fun i ↦ by
        have hn : ¬ 0 < α i := fun hpos ↦
          Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        exact le_antisymm (not_lt.mp hn) (hα.1 i)
      have hsum0 : ∑ i : Fin N, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
      linarith [hα.2]
    let M : Fin N → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun i ↦ -uvcSynthesisBlock μ (B_vert i) X R Z
    have hexp : -uvcSynthesisBlock μ (∑ i, α i • B_vert i) X R Z = ∑ i : Fin N, α i • M i := by
      ext (r | r) (c | c)
      · simp only [M, uvcSynthesisBlock_def, Matrix.neg_apply, Matrix.sum_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_sum,
          Matrix.transpose_smul]
        have hconst : ∀ c₀ : ℝ, c₀ = ∑ i : Fin N, α i * c₀ := fun c₀ ↦ by
          rw [← Finset.sum_mul, hα.2, one_mul]
        conv_lhs =>
          rw [neg_add_rev, neg_add_rev, neg_add_rev, hconst (R r c),
            hconst (μ / 4 * (1 : Matrix (Fin n) (Fin n) ℝ) r c)]
        simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp only [M, uvcSynthesisBlock_def, Matrix.neg_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, smul_eq_mul, Matrix.transpose_sum,
          Matrix.transpose_smul, Matrix.mul_sum, Matrix.mul_smul, Finset.sum_neg_distrib, mul_neg]
      · simp only [M, uvcSynthesisBlock_def, Matrix.neg_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, smul_eq_mul, Matrix.sum_mul,
          Matrix.smul_mul, Finset.sum_neg_distrib, mul_neg]
      · simp only [M, uvcSynthesisBlock_def, Matrix.neg_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul, neg_mul, neg_neg,
          ← Finset.sum_mul, hα.2, one_mul]
    have hsum_filt : (∑ i : Fin N, α i • M i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < α i), α i • M i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hle : α i ≤ 0 := not_lt.mp fun hpos ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      rw [le_antisymm hle (hα.1 i), zero_smul]
    rw [hexp, hsum_filt]
    exact Matrix.PosDef.finset_sum hnonempty fun i hi ↦
      (hlmi i).smul (Finset.mem_filter.mp hi).2
  exact uvc_riccati_vertex_of_uvcSynthesisBlock hμ hX hconv

/-- Matrix Young inequality with radial projection $\Pi_\sigma$: for `μ > 0` and symmetric `P`,
`-(1 / 2) • (Kᵀ * Bᵀ * projMatrix σ * P) - (1 / 2) • (P * projMatrix σ * B * K) ≤
μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P)` in Loewner order for every `σ`. -/
theorem uvc_projection_young_ineq {n m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (σ : EuclideanSpace ℝ (Fin n)) :
    -(1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix σ * P) - (1 / 2 : ℝ) • (P * projMatrix σ * B * K) ≤
      μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) := by
  rw [Matrix.le_iff]
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq_mu : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  let Y : Matrix (Fin n) (Fin n) ℝ :=
    (Real.sqrt μ)⁻¹ • (B * K) + (Real.sqrt μ / 2) • (projMatrix σ * P)
  have hY_psd : (Yᴴ * Y).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  have hproj_le : P * projMatrix σ * P ≤ P * P := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_sub, Matrix.transpose_mul, hP.eq, transpose_projMatrix,
        Matrix.mul_assoc]
    · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P *ᵥ v)
      have hw_norm := opNorm_toEuclideanLin_projMatrix_le_one σ
      let L := ((projMatrix σ).toEuclideanLin).toContinuousLinearMap
      have hLw : ‖L w‖ ≤ ‖w‖ := (L.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hw_norm
        (norm_nonneg w)).trans_eq (one_mul _))
      have hidem : w.ofLp ⬝ᵥ projMatrix σ *ᵥ w.ofLp = ‖L w‖ ^ 2 := by
        have hproj2 : projMatrix σ = (projMatrix σ)ᵀ * projMatrix σ := by
          rw [transpose_projMatrix, projMatrix_mul_self]
        conv_lhs => rw [hproj2]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, EuclideanSpace.norm_sq_eq]
        change ∑ i, ((projMatrix σ *ᵥ w.ofLp) i) * ((projMatrix σ *ᵥ w.ofLp) i) = _
        exact Finset.sum_congr rfl fun i _ ↦ by
          change ((L w) i) * ((L w) i) = ‖(L w) i‖ ^ 2
          rw [Real.norm_eq_abs, sq_abs, sq]
      have hLHS : v ⬝ᵥ (P * projMatrix σ * P) *ᵥ v = w.ofLp ⬝ᵥ projMatrix σ *ᵥ w.ofLp := by
        simp only [w, Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec v P (projMatrix σ * P), Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hP.eq]
        congr 1
        exact (Matrix.mulVec_mulVec v (projMatrix σ) P).symm
      have hRHS : v ⬝ᵥ (P * P) *ᵥ v = ‖w‖ ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq,
          EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change w i * w i = ‖w i‖ ^ 2
          rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hLHS, hRHS, hidem]
      nlinarith [norm_nonneg (L w), norm_nonneg w]
  have hdiff_eq : (μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P)) -
      (-(1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix σ * P) - (1 / 2 : ℝ) • (P * projMatrix σ * B * K)) =
      Yᴴ * Y + (μ / 4) • (P * P - P * projMatrix σ * P) := by
    have hYh : Yᴴ = (Real.sqrt μ)⁻¹ • (Kᵀ * Bᵀ) + (Real.sqrt μ / 2) • (P * projMatrix σ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Y, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hP.eq,
        transpose_projMatrix]
    have hs1 : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ = μ⁻¹ := by rw [← mul_inv, hsq_mu]
    have hs2 : (Real.sqrt μ)⁻¹ * (Real.sqrt μ / 2) = 1 / 2 := by field_simp [hsq_pos.ne']
    have hs3 : Real.sqrt μ / 2 * (Real.sqrt μ)⁻¹ = 1 / 2 := by field_simp [hsq_pos.ne']
    have hs4 : Real.sqrt μ / 2 * (Real.sqrt μ / 2) = μ / 4 := by
      calc Real.sqrt μ / 2 * (Real.sqrt μ / 2)
          = (Real.sqrt μ * Real.sqrt μ) / 4 := by ring
        _ = μ / 4 := by rw [hsq_mu]
    rw [hYh]
    dsimp only [Y]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    rw [← Matrix.mul_assoc (P * projMatrix σ) (projMatrix σ) P,
      Matrix.mul_assoc P (projMatrix σ) (projMatrix σ), projMatrix_mul_self,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      hs1, hs2, hs3, hs4, smul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg, neg_smul]
    abel
  rw [hdiff_eq]
  exact hY_psd.add ((Matrix.le_iff.mp hproj_le).smul (by positivity))

/-- Strict state-dependent UVC dissipation matrix inequality: for every `σ` and every
`B ∈ polytopicSet B_vert`,
`-(-(1 / 2) • (P * Π_σ * B * K) - (1 / 2) • (Kᵀ * Bᵀ * Π_σ * P) + P * B * K + Kᵀ * Bᵀ * P + Q)`
is positive definite. -/
theorem uvc_dissipation_matrix_posDef {n m N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    (σ : EuclideanSpace ℝ (Fin n)) :
    let K := uvcGain Z X
    let P := uvcLyapunovMatrix X
    let Q := uvcDecayMatrix R X
    (-(-(1 / 2 : ℝ) • (P * projMatrix σ * B * K) - (1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix σ * P) +
      P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef := by
  intro K P Q
  have hric := uvc_riccati_polytope_of_uvcSynthesisBlock hμ hX hlmi hB
  have hP_symm : P.IsSymm := hX.inv.isHermitian.isSymm
  have hyoung := uvc_projection_young_ineq hμ B K hP_symm σ
  rw [Matrix.le_iff] at hyoung
  have hsplit : -(-(1 / 2 : ℝ) • (P * projMatrix σ * B * K) -
      (1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix σ * P) + P * B * K + Kᵀ * Bᵀ * P + Q) =
      (-(μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P) + P * B * K + Kᵀ * Bᵀ * P + Q)) +
        ((μ⁻¹ • (Kᵀ * Bᵀ * B * K) + (μ / 4) • (P * P)) -
          (-(1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix σ * P) -
            (1 / 2 : ℝ) • (P * projMatrix σ * B * K))) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg, neg_smul]
    abel
  rw [hsplit]
  exact hric.add_posSemidef hyoung

/-! ### 2. UVC Lyapunov Dissipation and Theorem 2 (Robust UVC Stability) -/

/-- Almost-everywhere dissipation of `uvcLyapunov P` along any finite-horizon UVC Filippov solution:
on `[a, b]` (`a ≤ b`), almost everywhere where `σ t ≠ 0`,
`deriv (uvcLyapunov P ∘ σ) t ≤ -Matrix.minEigenvalue Q`. -/
theorem ae_deriv_uvcLyapunov_le_of_dissipation_matrix {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (hdiss_mat : ∀ σ : EuclideanSpace ℝ (Fin n),
      (-(-(1 / 2 : ℝ) • (P * projMatrix σ * B * K) -
        (1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix σ * P) + P * B * K + Kᵀ * Bᵀ * P + Q)).PosDef)
    {a b : ℝ} (hab : a ≤ b) {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsUVCSolutionOn B K a b σ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      σ t ≠ 0 → deriv (uvcLyapunov P ∘ σ) t ≤ -Matrix.minEigenvalue Q := by
  filter_upwards [hsol.ae_hasDerivAt_mem hab] with t ⟨hdσ, hmem⟩ hσt
  obtain ⟨η, hη, hBKη⟩ := mem_uvcClosedLoopField_iff.mp hmem
  have hη_eq : η = ‖σ t‖⁻¹ • σ t := by
    simpa [unitVectorFilippov_of_ne_zero hσt] using hη
  rw [hη_eq] at hBKη
  have hd_u := hasDerivAt_uvcLyapunov_comp hP hσt (hBKη ▸ hdσ)
  rw [hd_u.deriv]
  let u : EuclideanSpace ℝ (Fin n) := ‖σ t‖⁻¹ • σ t
  have hu_eq : uvcScale (σ t) • uvcCoord (σ t) = u := uvcScale_smul_uvcCoord (σ t)
  have hu_norm : ‖u‖ = 1 := by
    have hpos : 0 < ‖σ t‖ := norm_pos_iff.mpr hσt
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hderiv_quad :
      2 * inner ℝ (uvcCoord (σ t))
        (P.toEuclideanLin
          (-(1 / 2 : ℝ) • uvcScale (σ t) •
              (projMatrix (σ t)).toEuclideanLin ((B * K).toEuclideanLin u) +
            uvcScale (σ t) • (B * K).toEuclideanLin u)) =
      u.ofLp ⬝ᵥ (-(1 / 2 : ℝ) • (P * projMatrix (σ t) * B * K) -
        (1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix (σ t) * P) + P * B * K + Kᵀ * Bᵀ * P) *ᵥ u.ofLp := by
    have hpull : 2 * inner ℝ (uvcCoord (σ t))
        (P.toEuclideanLin
          (-(1 / 2 : ℝ) • uvcScale (σ t) •
              (projMatrix (σ t)).toEuclideanLin ((B * K).toEuclideanLin u) +
            uvcScale (σ t) • (B * K).toEuclideanLin u)) =
        2 * inner ℝ u (P.toEuclideanLin
          (-(1 / 2 : ℝ) • (projMatrix (σ t)).toEuclideanLin ((B * K).toEuclideanLin u) +
            (B * K).toEuclideanLin u)) := by
      rw [← hu_eq, real_inner_smul_left, smul_comm (-(1 / 2 : ℝ)) (uvcScale (σ t)),
        ← smul_add, map_smul, real_inner_smul_right]
    rw [hpull, map_add, map_smul, inner_add_right, real_inner_smul_right]
    have ht1 : inner ℝ u (P.toEuclideanLin
        ((projMatrix (σ t)).toEuclideanLin ((B * K).toEuclideanLin u))) =
        u.ofLp ⬝ᵥ (P * projMatrix (σ t) * B * K) *ᵥ u.ofLp := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    have ht1_sym : u.ofLp ⬝ᵥ (Kᵀ * Bᵀ * projMatrix (σ t) * P) *ᵥ u.ofLp =
        u.ofLp ⬝ᵥ (P * projMatrix (σ t) * B * K) *ᵥ u.ofLp := by
      have htr : Kᵀ * Bᵀ * projMatrix (σ t) * P = (P * projMatrix (σ t) * B * K)ᵀ := by
        simp [Matrix.transpose_mul, hP.eq, transpose_projMatrix, Matrix.mul_assoc]
      rw [htr, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have ht2 : inner ℝ u (P.toEuclideanLin ((B * K).toEuclideanLin u)) =
        u.ofLp ⬝ᵥ (P * B * K) *ᵥ u.ofLp := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    have ht2_sym : u.ofLp ⬝ᵥ (Kᵀ * Bᵀ * P) *ᵥ u.ofLp = u.ofLp ⬝ᵥ (P * B * K) *ᵥ u.ofLp := by
      have htr : Kᵀ * Bᵀ * P = (P * B * K)ᵀ := by
        simp [Matrix.transpose_mul, hP.eq, Matrix.mul_assoc]
      rw [htr, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    rw [ht1, ht2]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ht1_sym, ht2_sym]
    ring
  rw [hderiv_quad]
  have hpsd := (hdiss_mat (σ t)).posSemidef
  have hnn : 0 ≤ u.ofLp ⬝ᵥ (-(-(1 / 2 : ℝ) • (P * projMatrix (σ t) * B * K) -
      (1 / 2 : ℝ) • (Kᵀ * Bᵀ * projMatrix (σ t) * P) + P * B * K + Kᵀ * Bᵀ * P + Q)) *ᵥ u.ofLp := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg u.ofLp
  simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
    neg_add, neg_neg, sub_eq_add_neg] at hnn
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg,
    sub_eq_add_neg]
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← one_pow 2, ← hu_norm, EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hQ_low : Matrix.minEigenvalue Q ≤ u.ofLp ⬝ᵥ Q *ᵥ u.ofLp :=
    Matrix.minEigenvalue_le_dotProduct Q hu_dot
  linarith

private lemma isUVCSolutionOn_of_isUVCSolution {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsUVCSolution B K σ) {T : ℝ} (hT : 0 ≤ T) :
    IsUVCSolutionOn B K 0 T σ := by
  rcases hT.eq_or_lt with rfl | hpos
  · exact (hsol.2 1 zero_lt_one).mono le_rfl le_rfl zero_le_one
  · exact hsol.2 T hpos

private lemma minEigenvalues_uvc_pos {n : ℕ} [NeZero n] {X R : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef) :
    0 < Matrix.minEigenvalue (uvcLyapunovMatrix X) ∧
      0 < Matrix.minEigenvalue (uvcDecayMatrix R X) := by
  have hP : (uvcLyapunovMatrix X).PosDef := posDef_uvcLyapunovMatrix hX
  have hQ : (uvcDecayMatrix R X).PosDef := posDef_uvcDecayMatrix hR hX
  exact ⟨(Matrix.minEigenvalue_pos_iff_posDef hP.isHermitian.isSymm).mpr hP,
    (Matrix.minEigenvalue_pos_iff_posDef hQ.isHermitian.isSymm).mpr hQ⟩

/-- Linear decay of `uvcLyapunov P (σ T)` along any global UVC solution `σ` while `σ T ≠ 0`
(`T ≥ 0`) under the UVC synthesis LMIs:
`uvcLyapunov P (σ T) ≤ uvcLyapunov P (σ 0) - Matrix.minEigenvalue Q * T`. -/
theorem uvcLyapunov_le_sub_of_ne_zero {n m N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef)
    (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsUVCSolution B (uvcGain Z X) σ)
    {T : ℝ} (hT : 0 ≤ T) (hσT : σ T ≠ 0) :
    let P := uvcLyapunovMatrix X
    let Q := uvcDecayMatrix R X
    uvcLyapunov P (σ T) ≤ uvcLyapunov P (σ 0) - Matrix.minEigenvalue Q * T := by
  intro P Q
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim (σ T) 0) hσT
    · exact hn
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hP_min, hQ_min⟩ := minEigenvalues_uvc_pos hX hR
  exact lyapunov_le_sub_mul_of_ne_zero hT hP_min hQ_min.le (uvcLyapunov_zero P)
    (minEigenvalue_mul_norm_le_uvcLyapunov P)
    (fun S hS ↦ isAbsolutelyContinuousOn_uvcLyapunov_comp P hS (hsol.isAbsolutelyContinuousOn hS))
    (fun S hS ↦ ae_deriv_uvcLyapunov_le_of_dissipation_matrix
      (posDef_uvcLyapunovMatrix hX).isHermitian.isSymm
      (uvc_dissipation_matrix_posDef hμ hX hlmi hB) hS
      (isUVCSolutionOn_of_isUVCSolution hsol hS)) hσT

/-- Explicit finite-time reaching bound for the closed-loop UVC system (`n > 0`): under the UVC
synthesis LMIs, every global UVC solution `σ` satisfies `σ t = 0` for all
`t ≥ uvcLyapunov P (σ 0) / Matrix.minEigenvalue Q`. -/
theorem uvc_reaching_time_bound_of_lmi {n m N : ℕ} [NeZero n] {μ : ℝ} (hμ : 0 < μ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef)
    (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsUVCSolution B (uvcGain Z X) σ)
    {t : ℝ}
    (ht : uvcLyapunov (uvcLyapunovMatrix X) (σ 0) /
        Matrix.minEigenvalue (uvcDecayMatrix R X) ≤ t) :
    σ t = 0 := by
  let P := uvcLyapunovMatrix X
  let Q := uvcDecayMatrix R X
  obtain ⟨hP_min, hQ_min⟩ := minEigenvalues_uvc_pos hX hR
  exact eq_zero_of_lyapunov_ae_dissipation hP_min hQ_min (uvcLyapunov_zero P)
    (minEigenvalue_mul_norm_le_uvcLyapunov P)
    (fun T hT ↦ isAbsolutelyContinuousOn_uvcLyapunov_comp P hT (hsol.isAbsolutelyContinuousOn hT))
    (fun T hT ↦ ae_deriv_uvcLyapunov_le_of_dissipation_matrix
      (posDef_uvcLyapunovMatrix hX).isHermitian.isSymm
      (uvc_dissipation_matrix_posDef hμ hX hlmi hB) hT
      (isUVCSolutionOn_of_isUVCSolution hsol hT)) ht

/-- **Robust multivariable UVC global finite-time stability.**
Given `μ > 0`, symmetric matrices `X, R : Matrix (Fin n) (Fin n) ℝ`, and a full matrix
`Z : Matrix (Fin m) (Fin n) ℝ` satisfying `X > 0`, `R > 0`, and
`uvcSynthesisBlock μ (B_vert i) X R Z < 0` for all `i : Fin N`, the origin of the closed-loop UVC
Filippov system with gain `K = Z X⁻¹` is globally finite-time stable for every input matrix
`B ∈ polytopicSet B_vert`. -/
theorem uvc_isGloballyFiniteTimeStable_of_lmi {n m N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef)
    (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    IsGloballyFiniteTimeStable (uvcClosedLoopField B (uvcGain Z X)) := by
  let K := uvcGain Z X
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨fun σ₀ ↦ ?_, fun ε hε ↦ ⟨1, zero_lt_one, fun σ _ _ t _ ↦ ?_⟩, fun σ _ ↦ ?_⟩,
      fun σ _ ↦ ⟨0, le_rfl, fun t _ ↦ Subsingleton.elim _ _⟩⟩
    · obtain ⟨σ, h0, hs⟩ := exists_isUVCSolution B K σ₀
      exact ⟨σ, h0, hs⟩
    · rw [Subsingleton.elim (σ t) 0, norm_zero]; exact hε
    · exact tendsto_const_nhds.congr fun t ↦ Subsingleton.elim 0 (σ t)
  · have : NeZero n := ⟨hn.ne'⟩
    let P := uvcLyapunovMatrix X
    let Q := uvcDecayMatrix R X
    obtain ⟨hP_min, hQ_min⟩ := minEigenvalues_uvc_pos hX hR
    let L := (P.toEuclideanLin).toContinuousLinearMap
    have hL_pos : 0 < ‖L‖ := by
      let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single 0 1)
      have he0_norm : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by simp [e0]
        nlinarith [norm_nonneg e0]
      have hlow := minEigenvalue_mul_norm_le_uvcLyapunov P e0
      have hup := uvcLyapunov_le_opNorm_mul_norm P e0
      rw [he0_norm, mul_one] at hlow hup
      exact hP_min.trans_le (hlow.trans hup)
    exact isGloballyFiniteTimeStable_of_lyapunov_ae_dissipation hP_min hL_pos hQ_min
      (minEigenvalue_mul_norm_le_uvcLyapunov P)
      (uvcLyapunov_le_opNorm_mul_norm P)
      (exists_isUVCSolution B K)
      (fun σ hσ T hT ↦ isAbsolutelyContinuousOn_uvcLyapunov_comp P hT
        (hσ.isAbsolutelyContinuousOn hT))
      (fun σ hσ T hT ↦ ae_deriv_uvcLyapunov_le_of_dissipation_matrix
        (posDef_uvcLyapunovMatrix hX).isHermitian.isSymm
        (uvc_dissipation_matrix_posDef hμ hX hlmi hB) hT
        (isUVCSolutionOn_of_isUVCSolution hσ hT))

/-- **Robust multivariable UVC global asymptotic stability** (the literal conclusion of the main UVC
synthesis theorem). -/
theorem uvc_isGloballyAsymptoticallyStable_of_lmi {n m N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef)
    (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert) :
    IsGloballyAsymptoticallyStable (uvcClosedLoopField B (uvcGain Z X)) :=
  (uvc_isGloballyFiniteTimeStable_of_lmi hμ hX hR hlmi hB).isGloballyAsymptoticallyStable

/-! ### 3. UVC Reaching-Time and Initial-Condition LMI Constraints and Convex Optimization -/

/-- UVC initial-condition domain enlargement LMI block
$$\begin{bmatrix} \varphi_{\mathrm{uvc}} I & I \\ I & X \end{bmatrix}.$$ -/
def uvcMaximizeU0Block {n : ℕ} (φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 X

/-- Definitional unfolding of `uvcMaximizeU0Block`. -/
theorem uvcMaximizeU0Block_def {n : ℕ} (φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    uvcMaximizeU0Block φ X =
      Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 X := rfl

/-- Schur complement consequence of `uvcMaximizeU0Block φ X ≥ 0` (`X > 0`):
`uvcLyapunovMatrix X = X⁻¹ ≤ φ • 1` in Loewner order. -/
theorem uvcLyapunovMatrix_le_smul_one_of_uvcMaximizeU0Block {n : ℕ} {φ : ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (hblock : (uvcMaximizeU0Block φ X).PosSemidef) :
    uvcLyapunovMatrix X ≤ φ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let _ : Invertible X := hX.isUnit.invertible
  have hblock' :
      (Matrix.fromBlocks (φ • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 (1 : Matrix (Fin n) (Fin n) ℝ)ᴴ
        X).PosSemidef := by
    simpa [uvcMaximizeU0Block_def] using hblock
  have hschur : (φ • (1 : Matrix (Fin n) (Fin n) ℝ) - 1 * X⁻¹ * 1ᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ (φ • 1) 1 hX).mp hblock'
  simpa [uvcLyapunovMatrix_def, Matrix.le_iff] using hschur

/-- Initial-condition domain inclusion $\mathcal{B}_{\mathrm{uvc}} \subseteq \Omega_{\mathrm{uvc}}$:
under `uvcMaximizeU0Block φ X ≥ 0` (`φ > 0`, `X > 0`),
`uvcBallSigmaSet n φ ⊆ uvcOmegaSet (uvcLyapunovMatrix X)`. -/
theorem uvcBallSigmaSet_subset_uvcOmegaSet_of_uvcMaximizeU0Block {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (hblock : (uvcMaximizeU0Block φ X).PosSemidef) :
    uvcBallSigmaSet n φ ⊆ uvcOmegaSet (uvcLyapunovMatrix X) := by
  intro σ hσ
  let P := uvcLyapunovMatrix X
  have hP_le : P ≤ φ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    uvcLyapunovMatrix_le_smul_one_of_uvcMaximizeU0Block hX hblock
  rw [Matrix.le_iff] at hP_le
  rw [mem_uvcOmegaSet_iff, uvcLyapunov_eq_quadForm_uvcCoord,
    Matrix.inner_toEuclideanLin_eq_dotProduct]
  let z := uvcCoord σ
  have hnn : 0 ≤ z.ofLp ⬝ᵥ (φ • (1 : Matrix (Fin n) (Fin n) ℝ) - P) *ᵥ z.ofLp := by
    simpa only [star_trivial] using hP_le.dotProduct_mulVec_nonneg z.ofLp
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hnn
  have hz_dot : z.ofLp ⬝ᵥ z.ofLp = inner ℝ z z := by
    simpa using (Matrix.inner_toEuclideanLin_eq_dotProduct 1 z z).symm
  rw [hz_dot] at hnn
  have hball : inner ℝ z z ≤ φ⁻¹ := mem_uvcBallSigmaSet_iff.mp hσ
  have hmul : φ * inner ℝ z z ≤ 1 := by
    calc φ * inner ℝ z z ≤ φ * φ⁻¹ := mul_le_mul_of_nonneg_left hball hφ.le
      _ = 1 := mul_inv_cancel₀ hφ.ne'
  linarith

/-- Guaranteed UVC reaching-time bound `σ t = 0` for all `t ≥ ρ` when `σ 0 ∈ uvcOmegaSet P` and the
UVC synthesis + decay-rate LMIs hold (`n > 0`). -/
theorem uvc_guaranteed_reaching_time_of_omega {n m N : ℕ} [NeZero n]
    {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef)
    (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    (hmaxQ : (vscMaximizeQBlock ρ R X).PosSemidef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsUVCSolution B (uvcGain Z X) σ)
    (hinit : σ 0 ∈ uvcOmegaSet (uvcLyapunovMatrix X))
    {t : ℝ} (ht : ρ ≤ t) :
    σ t = 0 := by
  let P := uvcLyapunovMatrix X
  let Q := uvcDecayMatrix R X
  have hP : P.PosDef := posDef_uvcLyapunovMatrix hX
  have hQ : Q.PosDef := posDef_uvcDecayMatrix hR hX
  have hQ_ge : ρ⁻¹ ≤ Matrix.minEigenvalue Q :=
    minEigenvalue_vscDecayMatrix_ge_of_vscMaximizeQBlock hρ hX hmaxQ
  have hQ_min_pos : 0 < Matrix.minEigenvalue Q :=
    (Matrix.minEigenvalue_pos_iff_posDef hQ.isHermitian.isSymm).mpr hQ
  have hU0_le1 : uvcLyapunov P (σ 0) ≤ 1 := mem_uvcOmegaSet_iff.mp hinit
  have hbound : uvcLyapunov P (σ 0) / Matrix.minEigenvalue Q ≤ ρ := by
    rw [div_le_iff₀ hQ_min_pos]
    calc uvcLyapunov P (σ 0) ≤ 1 := hU0_le1
      _ = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * Matrix.minEigenvalue Q := mul_le_mul_of_nonneg_left hQ_ge hρ.le
  exact uvc_reaching_time_bound_of_lmi hμ hX hR hlmi hB hsol (hbound.trans ht)

/-- Guaranteed UVC reaching-time bound `σ t = 0` for all `t ≥ ρ` when `σ 0 ∈ uvcBallSigmaSet n φ`
and all four UVC optimization LMIs hold (`n > 0`). -/
theorem uvc_guaranteed_reaching_time_of_ball {n m N : ℕ} [NeZero n]
    {μ ρ φ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hφ : 0 < φ)
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {X R : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.PosDef) (hR : R.PosDef)
    (hlmi : ∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef)
    (hmaxQ : (vscMaximizeQBlock ρ R X).PosSemidef)
    (hmaxU0 : (uvcMaximizeU0Block φ X).PosSemidef)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : B ∈ polytopicSet B_vert)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsUVCSolution B (uvcGain Z X) σ)
    (hinit : σ 0 ∈ uvcBallSigmaSet n φ) {t : ℝ} (ht : ρ ≤ t) :
    σ t = 0 :=
  uvc_guaranteed_reaching_time_of_omega hμ hρ hX hR hlmi hmaxQ hB hsol
    (uvcBallSigmaSet_subset_uvcOmegaSet_of_uvcMaximizeU0Block hφ hX hmaxU0 hinit) ht

/-- Feasibility predicate for the UVC convex reaching-time optimization problem at fixed tuning
parameter `μ > 0` and initial-condition radius parameter `φ > 0`. -/
def IsUVCDesignFeasible {n m N : ℕ} (μ φ : ℝ) (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (ρ : ℝ) (R X : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X.PosDef ∧ R.PosDef ∧
    (∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef) ∧
    (vscMaximizeQBlock ρ R X).PosSemidef ∧
    (uvcMaximizeU0Block φ X).PosSemidef

/-- Definitional unfolding of `IsUVCDesignFeasible`. -/
theorem isUVCDesignFeasible_def {n m N : ℕ} (μ φ : ℝ)
    (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (ρ : ℝ) (R X : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    IsUVCDesignFeasible μ φ B_vert ρ R X Z =
      (X.PosDef ∧ R.PosDef ∧
        (∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef) ∧
        (vscMaximizeQBlock ρ R X).PosSemidef ∧
        (uvcMaximizeU0Block φ X).PosSemidef) := rfl

/-- Characterization of `IsUVCDesignFeasible`. -/
@[simp, grind =]
theorem isUVCDesignFeasible_iff {n m N : ℕ} {μ φ : ℝ}
    {B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ}
    {ρ : ℝ} {R X : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} :
    IsUVCDesignFeasible μ φ B_vert ρ R X Z ↔
      X.PosDef ∧ R.PosDef ∧
        (∀ i : Fin N, (-uvcSynthesisBlock μ (B_vert i) X R Z).PosDef) ∧
        (vscMaximizeQBlock ρ R X).PosSemidef ∧
        (uvcMaximizeU0Block φ X).PosSemidef := Iff.rfl

/-- Joint convexity of the feasible decision-variable set `(ρ, R, X, Z)` of the UVC reaching-time
semidefinite program for fixed `μ` and `φ`. -/
theorem convex_uvcFeasibleSet {n m N : ℕ} (μ φ : ℝ)
    (B_vert : Fin N → Matrix (Fin n) (Fin m) ℝ) :
    Convex ℝ {p : ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin m) (Fin n) ℝ |
      IsUVCDesignFeasible μ φ B_vert p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rw [convex_iff_forall_pos]
  rintro ⟨ρ₁, R₁, X₁, Z₁⟩ h₁ ⟨ρ₂, R₂, X₂, Z₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isUVCDesignFeasible_iff] at h₁ h₂ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rcases h₁ with ⟨hX₁p, hR₁p, hlmi₁, hQ₁, hU₁⟩
  rcases h₂ with ⟨hX₂p, hR₂p, hlmi₂, hQ₂, hU₂⟩
  refine ⟨(hX₁p.smul ha).add (hX₂p.smul hb), (hR₁p.smul ha).add (hR₂p.smul hb),
    fun i ↦ ?_, ?_, ?_⟩
  · have hlin : -uvcSynthesisBlock μ (B_vert i) (a • X₁ + b • X₂) (a • R₁ + b • R₂)
        (a • Z₁ + b • Z₂) =
        a • (-uvcSynthesisBlock μ (B_vert i) X₁ R₁ Z₁) +
          b • (-uvcSynthesisBlock μ (B_vert i) X₂ R₂ Z₂) := by
      ext (r | r) (c | c)
      · simp only [uvcSynthesisBlock_def, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul,
          Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul]
        have h1 : (a + b) * (μ / 4 * (1 : Matrix (Fin n) (Fin n) ℝ) r c) =
            a * (μ / 4 * (1 : Matrix (Fin n) (Fin n) ℝ) r c) +
              b * (μ / 4 * (1 : Matrix (Fin n) (Fin n) ℝ) r c) := add_mul _ _ _
        rw [hab, one_mul] at h1
        linarith
      · simp [uvcSynthesisBlock_def, Matrix.add_mul, Matrix.smul_mul]; ring
      · simp [uvcSynthesisBlock_def, Matrix.mul_add, Matrix.mul_smul]; ring
      · simp only [uvcSynthesisBlock_def, Matrix.neg_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have h2 : (a + b) * (μ * (1 : Matrix (Fin n) (Fin n) ℝ) r c) =
            a * (μ * (1 : Matrix (Fin n) (Fin n) ℝ) r c) +
              b * (μ * (1 : Matrix (Fin n) (Fin n) ℝ) r c) := add_mul _ _ _
        rw [hab, one_mul] at h2
        linarith
    rw [hlin]
    exact ((hlmi₁ i).smul ha).add ((hlmi₂ i).smul hb)
  · have hlin : vscMaximizeQBlock (a * ρ₁ + b * ρ₂) (a • R₁ + b • R₂) (a • X₁ + b • X₂) =
        a • vscMaximizeQBlock ρ₁ R₁ X₁ + b • vscMaximizeQBlock ρ₂ R₂ X₂ := by
      ext (r | r) (c | c) <;> simp [vscMaximizeQBlock_def, add_mul, mul_assoc]
    rw [hlin]
    exact (hQ₁.smul ha.le).add (hQ₂.smul hb.le)
  · have hlin : uvcMaximizeU0Block φ (a • X₁ + b • X₂) =
        a • uvcMaximizeU0Block φ X₁ + b • uvcMaximizeU0Block φ X₂ := by
      ext (r | r) (c | c)
      · simp only [uvcMaximizeU0Block_def, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination -(φ * (1 : Matrix (Fin n) (Fin n) ℝ) r c) * hab
      · simp only [uvcMaximizeU0Block_def, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination -((1 : Matrix (Fin n) (Fin n) ℝ) r c) * hab
      · simp only [uvcMaximizeU0Block_def, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination -((1 : Matrix (Fin n) (Fin n) ℝ) r c) * hab
      · simp [uvcMaximizeU0Block_def]
    rw [hlin]
    exact (hU₁.smul ha.le).add (hU₂.smul hb.le)

end

end Papers.arxiv_2411_10592
