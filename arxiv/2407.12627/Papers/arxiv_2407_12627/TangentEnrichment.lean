module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Entropy-Stable Model Reduction of One-Dimensional
   Hyperbolic Systems using Rational Quadratic Manifolds", arXiv:2407.12627v1,
   https://arxiv.org/abs/2407.12627v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Papers.arxiv_2407_12627.BurgersShallowWater
public import Papers.arxiv_2407_12627.ManifoldROM
public import Papers.arxiv_2407_12627.RationalManifold
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic

/-!
# Entropy Projection Error Bounds and Tangent Space Enrichment

Formalization of Section 3.3 (`\label{sec:tse}`, `sections/ROM.tex`, lines 113–175) and the
corresponding tangent-space-enrichment and error-metric constructions in Section 5
(`sections/Experiments.tex`, lines 42–45, 121, 396–425) of Klein, Sanderse, Costa, Pecnik,
and Henkes (`arXiv:2407.12627v1`), proved under standard Lean axioms:

1. **Entropy projection error and repaired segment-MVT bound**:
   `entropyProjError`, `relEntropyProjError`, `cellBlockDiag` (with symmetry, positive
   semidefiniteness, positive definiteness, multiplication, and grid-Hessian derivative),
   weighted operator norm bound `weightedNorm_omegaH_mulVec_le`, cell-diagonal Hessian inverse
   commutation `omegaSqrt_mul_inv_mul_omegaSqrtInv_eq_inv`, Rayleigh minimum eigenvalue norm
   `norm_omegaSqrt_mul_inv_mul_omegaSqrtInv_eq_inv_minEig`, and segment-MVT bounds
   `entropyProjError_le_segment_mvt`, `entropyProjError_le_inv_minEig_mul`, and
   `relEntropyProjError_le_inv_minEig_mul`.
2. **Tangent space enrichment (TSE)**:
   `tseMap`, `tseParam` (over `Fin (r + 1)` via `Fin.snoc` / `Fin.init`), `tseJacobianBlock`,
   `tseJacobian`, `tseParamJacobian`, `tseMap_zero_alpha`, `tse_lifting_distance`,
   `tse_lifting_distance_euclid`, `hasFDerivAt_gridEntropyVars`, `hasFDerivAt_tseParam`,
   `hasFDerivAt_tseMap_fst`, `hasFDerivAt_tseMap_snd`, `tseJacobian_zero_alpha`,
   `injective_tseJacobian_zero_iff`, exact zero projection error at `α = 0`
   (`tse_projection_residual_zero`, `tse_manifoldProjectedEntropyVars_zero_alpha`,
   `tse_entropy_projected_state_eq_of_strictConvexOn`, `tse_entropyProjError_zero`), enriched
   ROM stability and conservation (`tse_rom_entropy_stability`, `tse_rom_entropy_rate_split`,
   `tse_rom_entropy_conservation`), and the Burgers TSE formula (`burgers_tseMap`,
   `burgers_tse_initial_condition`).
3. **Non-degenerate Shallow Water joint witness**:
   `shallowWater_tse_ratQuad_joint_witness`, instantiating `ratQuadMap` (`g = 3`, `N = 2`,
   `r = 1`, `Δx = ![1/2, 1/2]`) at `a = ![1]`, `α = 0` with `rank([J, η_r]) = 2`, `tseMap` inside
   `shallowWaterDomain`, exact projection recovery `η̃_r = η_r`, and both conservative (`D = 0`)
   and strictly dissipative (`D = 1`) enriched ROM entropy evolution.
-/

public section

namespace Papers.arxiv_2407_12627

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace ContDiff
open NumericalAnalysis.SummationByParts

/-! ### 1. Entropy Projection Error, Cell-Block Operators, and Segment-MVT Bound -/

/-- Absolute `Ω_h`-weighted entropy projection error `ε_s = ‖u_r - ũ_r‖_{Ω_h}`
(`ROM.tex`, line 116). -/
noncomputable def entropyProjError {n N : ℕ} (Δx : Fin N → ℝ) (u uTilde : Fin n × Fin N → ℝ) :
    ℝ :=
  Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (u - uTilde))

/-- Unfolded definition of `entropyProjError`. -/
theorem entropyProjError_def {n N : ℕ} (Δx : Fin N → ℝ) (u uTilde : Fin n × Fin N → ℝ) :
    entropyProjError Δx u uTilde =
      Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (u - uTilde)) := by rfl

/-- Evaluation lemma for `entropyProjError`. -/
@[simp] theorem entropyProjError_apply {n N : ℕ} (Δx : Fin N → ℝ)
    (u uTilde : Fin n × Fin N → ℝ) :
    entropyProjError Δx u uTilde =
      Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (u - uTilde)) := by rfl

/-- Nonnegativity of `entropyProjError`. -/
theorem entropyProjError_nonneg {n N : ℕ} (Δx : Fin N → ℝ) (u uTilde : Fin n × Fin N → ℝ) :
    0 ≤ entropyProjError Δx u uTilde :=
  Matrix.weightedNorm_nonneg _ _

/-- Vanishing of `entropyProjError` when `uTilde = u`. -/
theorem entropyProjError_self {n N : ℕ} (Δx : Fin N → ℝ) (u : Fin n × Fin N → ℝ) :
    entropyProjError Δx u u = 0 := by
  simp

/-- Relative `Ω_h`-weighted entropy projection error `ε_Π = ‖u_r - ũ_r‖_{Ω_h} / ‖u_r‖_{Ω_h}`
(`Experiments.tex`, line 398). -/
noncomputable def relEntropyProjError {n N : ℕ} (Δx : Fin N → ℝ)
    (u uTilde : Fin n × Fin N → ℝ) : ℝ :=
  entropyProjError Δx u uTilde / Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 u)

/-- Unfolded definition of `relEntropyProjError`. -/
theorem relEntropyProjError_def {n N : ℕ} (Δx : Fin N → ℝ) (u uTilde : Fin n × Fin N → ℝ) :
    relEntropyProjError Δx u uTilde =
      entropyProjError Δx u uTilde / Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 u) := by rfl

/-- Evaluation lemma for `relEntropyProjError`. -/
@[simp] theorem relEntropyProjError_apply {n N : ℕ} (Δx : Fin N → ℝ)
    (u uTilde : Fin n × Fin N → ℝ) :
    relEntropyProjError Δx u uTilde =
      entropyProjError Δx u uTilde / Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 u) := by rfl

/-- Nonnegativity of `relEntropyProjError`. -/
theorem relEntropyProjError_nonneg {n N : ℕ} (Δx : Fin N → ℝ) (u uTilde : Fin n × Fin N → ℝ) :
    0 ≤ relEntropyProjError Δx u uTilde :=
  div_nonneg (entropyProjError_nonneg Δx u uTilde) (Matrix.weightedNorm_nonneg _ _)

/-- Vanishing of `relEntropyProjError` when `uTilde = u`. -/
theorem relEntropyProjError_self {n N : ℕ} (Δx : Fin N → ℝ) (u : Fin n × Fin N → ℝ) :
    relEntropyProjError Δx u u = 0 := by
  simp

/-- Cellwise block-diagonal matrix on `Fin n × Fin N` assembled from per-cell `n × n` blocks. -/
def cellBlockDiag {n N : ℕ} (B : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then B p.2 p.1 q.1 else 0

/-- Unfolded definition of `cellBlockDiag`. -/
theorem cellBlockDiag_def {n N : ℕ} (B : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    cellBlockDiag B = Matrix.of fun p q ↦ if p.2 = q.2 then B p.2 p.1 q.1 else 0 := by rfl

/-- Entrywise evaluation lemma for `cellBlockDiag`. -/
@[simp] theorem cellBlockDiag_apply {n N : ℕ} (B : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n × Fin N) :
    cellBlockDiag B p q = if p.2 = q.2 then B p.2 p.1 q.1 else 0 := by rfl

/-- Off-diagonal cell entries of `cellBlockDiag B` vanish identically. -/
theorem cellBlockDiag_off_cell {n N : ℕ} (B : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {k₁ k₂ : Fin n} {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂) :
    cellBlockDiag B (k₁, i₁) (k₂, i₂) = 0 := by
  simp [hi]

/-- Matrix-vector product `(cellBlockDiag B *ᵥ v) (k, i) = (B i *ᵥ cellState v i) k`. -/
@[simp] theorem cellBlockDiag_mulVec_apply {n N : ℕ} (B : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin N → ℝ) (k : Fin n) (i : Fin N) :
    (cellBlockDiag B *ᵥ v) (k, i) = (B i *ᵥ cellState v i) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cellBlockDiag_apply,
    cellState_apply]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

/-- Block-diagonal multiplication identity
`cellBlockDiag A * cellBlockDiag B = cellBlockDiag (A · * B ·)`. -/
theorem cellBlockDiag_mul {n N : ℕ} (A B : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    cellBlockDiag A * cellBlockDiag B = cellBlockDiag (fun i ↦ A i * B i) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cellBlockDiag_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hmem; exact (hmem (Finset.mem_univ i₁)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i₁ = i
    · subst h1; simp [hi]
    · simp [h1]

/-- Identity block-diagonal matrix `cellBlockDiag (fun _ ↦ 1) = 1`. -/
@[simp] theorem cellBlockDiag_one {n N : ℕ} :
    cellBlockDiag (fun _ : Fin N ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [cellBlockDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : k₁ = k₂ <;> by_cases h2 : i₁ = i₂ <;> simp [h1, h2]

/-- Symmetry of `cellBlockDiag B` when every cell block `B i` is symmetric. -/
theorem isSymm_cellBlockDiag {n N : ℕ} {B : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i : Fin N, (B i).IsSymm) : (cellBlockDiag B).IsSymm := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.transpose_apply, cellBlockDiag_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp [hB i₁ |>.apply k₂ k₁]
  · simp [hi, Ne.symm hi]

/-- Positive semidefiniteness of `cellBlockDiag B` when every cell block `B i` is `PosSemidef`. -/
theorem posSemidef_cellBlockDiag {n N : ℕ} {B : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i : Fin N, (B i).PosSemidef) : (cellBlockDiag B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_cellBlockDiag fun i ↦ (hB i).isHermitian.isSymm) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (cellBlockDiag B *ᵥ x) =
      ∑ i : Fin N, star (cellState x i) ⬝ᵥ (B i *ᵥ cellState x i) := by
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type, cellBlockDiag_mulVec_apply,
      cellState_apply]
    exact Finset.sum_comm
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ (hB i).dotProduct_mulVec_nonneg (cellState x i)

/-- Positive definiteness of `cellBlockDiag B` when every cell block `B i` is `PosDef`. -/
theorem posDef_cellBlockDiag {n N : ℕ} {B : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i : Fin N, (B i).PosDef) : (cellBlockDiag B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isSymm_cellBlockDiag fun i ↦ (hB i).isHermitian.isSymm) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (cellBlockDiag B *ᵥ x) =
      ∑ i : Fin N, star (cellState x i) ⬝ᵥ (B i *ᵥ cellState x i) := by
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type, cellBlockDiag_mulVec_apply,
      cellState_apply]
    exact Finset.sum_comm
  rw [hquad]
  have hne : ∃ p : Fin n × Fin N, x p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨⟨k₀, i₀⟩, hk₀⟩ := hne
  have hi₀_ne : cellState x i₀ ≠ 0 := fun h ↦ hk₀ (by simpa [cellState_apply] using congrFun h k₀)
  refine Finset.sum_pos' (fun i _ ↦ (hB i).posSemidef.dotProduct_mulVec_nonneg (cellState x i))
    ⟨i₀, Finset.mem_univ i₀, (hB i₀).dotProduct_mulVec_pos hi₀_ne⟩

/-- Invertibility (`IsUnit`) of `omegaSqrt n Δx` when `Δx_i > 0` for every cell `i`. -/
theorem isUnit_omegaSqrt {n N : ℕ} {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i) :
    IsUnit (omegaSqrt n Δx) :=
  ⟨⟨omegaSqrt n Δx, omegaSqrtInv n Δx,
    omegaSqrt_mul_omegaSqrtInv n hΔx, omegaSqrtInv_mul_omegaSqrt n hΔx⟩, rfl⟩

/-- Matrix inverse identity `(omegaSqrt n Δx)⁻¹ = omegaSqrtInv n Δx` for `Δx_i > 0`. -/
theorem inv_omegaSqrt_eq_omegaSqrtInv {n N : ℕ} {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i) :
    (omegaSqrt n Δx)⁻¹ = omegaSqrtInv n Δx :=
  Matrix.inv_eq_right_inv (omegaSqrt_mul_omegaSqrtInv n hΔx)

/-- `Ω_h`-weighted operator norm bound: for any `M` and `Δx_i > 0`,
`‖M v‖_{Ω_h} ≤ ‖Ω_h^{1/2} M Ω_h^{-1/2}‖ ‖v‖_{Ω_h}`. -/
theorem weightedNorm_omegaH_mulVec_le {n N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (M : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (v : Fin n × Fin N → ℝ) :
    Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (M *ᵥ v)) ≤
      ‖omegaSqrt n Δx * M * omegaSqrtInv n Δx‖ *
        Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 v) := by
  have hlin : M.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := rfl
  have hbound := Matrix.weightedNorm_toEuclideanLin_le_stretchingFactor_mul
    (omegaSqrt_transpose_mul_self n fun i ↦ (hΔx i).le)
    (omegaSqrt_transpose_mul_self n fun i ↦ (hΔx i).le)
    (isUnit_omegaSqrt hΔx) M (WithLp.toLp 2 v)
  rw [hlin, Matrix.stretchingFactor_def, inv_omegaSqrt_eq_omegaSqrtInv hΔx] at hbound
  exact hbound

/-- Any cell-diagonal matrix `H` commutes with `omegaSqrt n Δx`. -/
theorem omegaSqrt_mul_eq_mul_omegaSqrt_of_cellDiag {n N : ℕ} (Δx : Fin N → ℝ)
    {H : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hdiag : ∀ k₁ k₂ : Fin n, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → H (k₁, i₁) (k₂, i₂) = 0) :
    omegaSqrt n Δx * H = H * omegaSqrt n Δx := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rw [omegaSqrt_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i₁ = i₂
  · subst hi; rw [mul_comm]
  · simp [hdiag k₁ k₂ i₁ i₂ hi]

/-- For an invertible cell-diagonal matrix `H` and `Δx_i > 0`, conjugation by `Ω_h^{1/2}` fixes
`H⁻¹`: `Ω_h^{1/2} H⁻¹ Ω_h^{-1/2} = H⁻¹`. -/
theorem omegaSqrt_mul_inv_mul_omegaSqrtInv_eq_inv {n N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) {H : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hH : IsUnit H)
    (hdiag : ∀ k₁ k₂ : Fin n, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → H (k₁, i₁) (k₂, i₂) = 0) :
    omegaSqrt n Δx * H⁻¹ * omegaSqrtInv n Δx = H⁻¹ := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hcomm_inv : omegaSqrt n Δx * H⁻¹ = H⁻¹ * omegaSqrt n Δx := by
    calc omegaSqrt n Δx * H⁻¹
        = H⁻¹ * H * omegaSqrt n Δx * H⁻¹ := by
          rw [Matrix.nonsing_inv_mul H hdet, Matrix.one_mul]
      _ = H⁻¹ * (H * omegaSqrt n Δx) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * (omegaSqrt n Δx * H) * H⁻¹ := by
          rw [omegaSqrt_mul_eq_mul_omegaSqrt_of_cellDiag Δx hdiag]
      _ = H⁻¹ * omegaSqrt n Δx * (H * H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * omegaSqrt n Δx := by rw [Matrix.mul_nonsing_inv H hdet, Matrix.mul_one]
  calc omegaSqrt n Δx * H⁻¹ * omegaSqrtInv n Δx
      = H⁻¹ * (omegaSqrt n Δx * omegaSqrtInv n Δx) := by
        rw [hcomm_inv, Matrix.mul_assoc]
    _ = H⁻¹ := by rw [omegaSqrt_mul_omegaSqrtInv n hΔx, Matrix.mul_one]

/-- Spectral norm of `Ω_h^{1/2} H⁻¹ Ω_h^{-1/2}` for a cell-diagonal `PosDef` matrix `H`:
`‖Ω_h^{1/2} H⁻¹ Ω_h^{-1/2}‖ = (minEig H)⁻¹`. -/
theorem norm_omegaSqrt_mul_inv_mul_omegaSqrtInv_eq_inv_minEig {n N : ℕ} [NeZero n] [NeZero N]
    {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i)
    {H : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} (hH : H.PosDef)
    (hdiag : ∀ k₁ k₂ : Fin n, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → H (k₁, i₁) (k₂, i₂) = 0) :
    ‖omegaSqrt n Δx * H⁻¹ * omegaSqrtInv n Δx‖ = (Matrix.minEig H)⁻¹ := by
  rw [omegaSqrt_mul_inv_mul_omegaSqrtInv_eq_inv hΔx hH.isUnit hdiag,
    Matrix.l2_opNorm_inv_eq_inv_minEig hH]

/-- Repaired segment-MVT bound on the entropy projection error (`ROM.tex`, lines 120–124):
if `uInv` is differentiable along the segment `η(t) = (1 - t) • η_r + t • η̃_r` with Jacobian
`DuInv (η(t))` satisfying `‖Ω_h^{1/2} DuInv(η(t)) Ω_h^{-1/2}‖ ≤ C` on `[0, 1]`, then
`ε_s ≤ C ‖(I - J J†) η_r‖_{Ω_h}`. -/
theorem entropyProjError_le_segment_mvt {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (η : (Fin n → ℝ) → Fin n → ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ)
    {uTilde : Fin n × Fin N → ℝ} {uInv : (Fin n × Fin N → ℝ) → Fin n × Fin N → ℝ}
    {DuInv : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} {C : ℝ}
    (hu_r : uInv (gridEntropyVars η (φ a)) = φ a)
    (huTilde : uInv (manifoldProjectedEntropyVars Δx η J φ a) = uTilde)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ηt := (1 - t) • gridEntropyVars η (φ a) + t • manifoldProjectedEntropyVars Δx η J φ a
      HasFDerivAt uInv (DuInv ηt).mulVecLin.toContinuousLinearMap ηt)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ηt := (1 - t) • gridEntropyVars η (φ a) + t • manifoldProjectedEntropyVars Δx η J φ a
      ‖omegaSqrt n Δx * DuInv ηt * omegaSqrtInv n Δx‖ ≤ C) :
    entropyProjError Δx (φ a) uTilde ≤
      C * Matrix.weightedNorm (omegaH n Δx)
        (WithLp.toLp 2 ((1 - J a * omegaDagger Δx (J a)) *ᵥ gridEntropyVars η (φ a))) := by
  let ηr := gridEntropyVars η (φ a)
  let ηp := manifoldProjectedEntropyVars Δx η J φ a
  let γ : ℝ → Fin n × Fin N → ℝ := fun t ↦ (1 - t) • ηr + t • ηp
  let toEuc : (Fin n × Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin N ↦ ℝ)).symm.toContinuousLinearMap
  let L : (Fin n × Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin N) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaSqrt n Δx)).comp toEuc
  let g : ℝ → EuclideanSpace ℝ (Fin n × Fin N) := fun t ↦ L (uInv (γ t))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (ηp - ηr) t := fun t ↦ by
    have hline : γ = fun τ ↦ AffineMap.lineMap ηr ηp τ := by
      ext τ p; simp only [γ, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hline]; exact AffineMap.hasDerivAt_lineMap
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (L (DuInv (γ t) *ᵥ (ηp - ηr))) t := fun t ht ↦ by
    have hcomp := (hdiff t ht).comp_hasDerivAt t (hγ_deriv t)
    exact L.hasFDerivAt.comp_hasDerivAt t hcomp
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_right : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt g (L (DuInv (γ t) *ᵥ (ηp - ηr))) (Set.Ici t) t :=
    fun t ht ↦ (hg_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hres : ηp - ηr = -((1 - J a * omegaDagger Δx (J a)) *ᵥ ηr) := by
    dsimp only [ηp, ηr]
    rw [manifoldProjectedEntropyVars_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hg_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖L (DuInv (γ t) *ᵥ (ηp - ηr))‖ ≤
        C * Matrix.weightedNorm (omegaH n Δx)
          (WithLp.toLp 2 ((1 - J a * omegaDagger Δx (J a)) *ᵥ ηr)) := by
    intro t ht
    have hL : L (DuInv (γ t) *ᵥ (ηp - ηr)) =
        (omegaSqrt n Δx).toEuclideanLin (WithLp.toLp 2 (DuInv (γ t) *ᵥ (ηp - ηr))) := rfl
    rw [hL, ← weightedNorm_omegaH_eq_norm_omegaSqrt n fun i ↦ (hΔx i).le]
    have hstep := weightedNorm_omegaH_mulVec_le hΔx (DuInv (γ t)) (ηp - ηr)
    have hnorm_res : Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (ηp - ηr)) =
        Matrix.weightedNorm (omegaH n Δx)
          (WithLp.toLp 2 ((1 - J a * omegaDagger Δx (J a)) *ᵥ ηr)) := by
      rw [hres, WithLp.toLp_neg, Matrix.weightedNorm_neg]
    rw [hnorm_res] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (hC t (Set.Ico_subset_Icc_self ht))
      (Matrix.weightedNorm_nonneg _ _))
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont hg_right hg_bound 1
    (Set.right_mem_Icc.mpr zero_le_one)
  have hsub : g 1 - g 0 = -((omegaSqrt n Δx).toEuclideanLin (WithLp.toLp 2 (φ a - uTilde))) := by
    have h0 : γ 0 = ηr := by simp [γ]
    have h1 : γ 1 = ηp := by simp [γ]
    have hg0 : g 0 = (omegaSqrt n Δx).toEuclideanLin (WithLp.toLp 2 (φ a)) := by
      dsimp only [g, L, toEuc]; rw [h0, hu_r]; rfl
    have hg1 : g 1 = (omegaSqrt n Δx).toEuclideanLin (WithLp.toLp 2 uTilde) := by
      dsimp only [g, L, toEuc]; rw [h1, huTilde]; rfl
    rw [hg1, hg0, ← map_sub, ← WithLp.toLp_sub,
      show uTilde - φ a = -(φ a - uTilde) by abel, WithLp.toLp_neg, map_neg]
  rw [hsub, norm_neg, ← weightedNorm_omegaH_eq_norm_omegaSqrt n fun i ↦ (hΔx i).le, sub_zero,
    mul_one] at hmvt
  exact hmvt

/-- Repaired segment-MVT bound specialized to a cell-diagonal positive-definite entropy Hessian
`H(t)` with uniform minimum eigenvalue lower bound `c ≤ minEig (H(t))` (`ROM.tex`, lines
123–125): `ε_s ≤ c⁻¹ ‖(I - J J†) η_r‖_{Ω_h}`. -/
theorem entropyProjError_le_inv_minEig_mul {n N r : ℕ} [NeZero n] [NeZero N]
    {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i) (η : (Fin n → ℝ) → Fin n → ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ)
    {uTilde : Fin n × Fin N → ℝ} {uInv : (Fin n × Fin N → ℝ) → Fin n × Fin N → ℝ}
    {DuInv : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    {H : ℝ → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} {c : ℝ} (hc : 0 < c)
    (hu_r : uInv (gridEntropyVars η (φ a)) = φ a)
    (huTilde : uInv (manifoldProjectedEntropyVars Δx η J φ a) = uTilde)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ηt := (1 - t) • gridEntropyVars η (φ a) + t • manifoldProjectedEntropyVars Δx η J φ a
      HasFDerivAt uInv (DuInv ηt).mulVecLin.toContinuousLinearMap ηt)
    (hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H t).PosDef)
    (hH_diag : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ k₁ k₂ : Fin n, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → H t (k₁, i₁) (k₂, i₂) = 0)
    (hH_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ηt := (1 - t) • gridEntropyVars η (φ a) + t • manifoldProjectedEntropyVars Δx η J φ a
      H t * DuInv ηt = 1)
    (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ Matrix.minEig (H t)) :
    entropyProjError Δx (φ a) uTilde ≤
      c⁻¹ * Matrix.weightedNorm (omegaH n Δx)
        (WithLp.toLp 2 ((1 - J a * omegaDagger Δx (J a)) *ᵥ gridEntropyVars η (φ a))) := by
  refine entropyProjError_le_segment_mvt hΔx η J φ a hu_r huTilde hdiff fun t ht ↦ ?_
  have hDu_eq : DuInv ((1 - t) • gridEntropyVars η (φ a) +
      t • manifoldProjectedEntropyVars Δx η J φ a) = (H t)⁻¹ :=
    (Matrix.inv_eq_right_inv (hH_inv t ht)).symm
  dsimp only
  rw [hDu_eq, norm_omegaSqrt_mul_inv_mul_omegaSqrtInv_eq_inv_minEig hΔx (hH_pos t ht)
    (hH_diag t ht)]
  exact inv_anti₀ hc (hmin t ht)

/-- Repaired segment-MVT bound for the relative entropy projection error `ε_Π`
(`Experiments.tex`, line 398). -/
theorem relEntropyProjError_le_inv_minEig_mul {n N r : ℕ} [NeZero n] [NeZero N]
    {Δx : Fin N → ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i) (η : (Fin n → ℝ) → Fin n → ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ) (hφ : φ a ≠ 0)
    {uTilde : Fin n × Fin N → ℝ} {uInv : (Fin n × Fin N → ℝ) → Fin n × Fin N → ℝ}
    {DuInv : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    {H : ℝ → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} {c : ℝ} (hc : 0 < c)
    (hu_r : uInv (gridEntropyVars η (φ a)) = φ a)
    (huTilde : uInv (manifoldProjectedEntropyVars Δx η J φ a) = uTilde)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ηt := (1 - t) • gridEntropyVars η (φ a) + t • manifoldProjectedEntropyVars Δx η J φ a
      HasFDerivAt uInv (DuInv ηt).mulVecLin.toContinuousLinearMap ηt)
    (hH_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H t).PosDef)
    (hH_diag : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ k₁ k₂ : Fin n, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → H t (k₁, i₁) (k₂, i₂) = 0)
    (hH_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ηt := (1 - t) • gridEntropyVars η (φ a) + t • manifoldProjectedEntropyVars Δx η J φ a
      H t * DuInv ηt = 1)
    (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ Matrix.minEig (H t)) :
    relEntropyProjError Δx (φ a) uTilde ≤
      (c⁻¹ * Matrix.weightedNorm (omegaH n Δx)
        (WithLp.toLp 2 ((1 - J a * omegaDagger Δx (J a)) *ᵥ gridEntropyVars η (φ a)))) /
        Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (φ a)) := by
  rw [relEntropyProjError_apply]
  have hnorm_pos : 0 < Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (φ a)) := by
    rw [weightedNorm_omegaH_eq_norm_omegaSqrt n fun i ↦ (hΔx i).le, norm_pos_iff]
    intro hzero
    apply hφ
    have hmul : omegaSqrtInv n Δx *ᵥ (omegaSqrt n Δx *ᵥ φ a) = omegaSqrtInv n Δx *ᵥ 0 :=
      congrArg (fun v ↦ omegaSqrtInv n Δx *ᵥ WithLp.ofLp v) hzero
    rw [Matrix.mulVec_mulVec, omegaSqrtInv_mul_omegaSqrt n hΔx, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  exact (div_le_div_iff_of_pos_right hnorm_pos).mpr
    (entropyProjError_le_inv_minEig_mul hΔx η J φ a hc hu_r huTilde hdiff hH_pos hH_diag hH_inv
      hmin)

/-! ### 2. Tangent Space Enrichment (TSE) -/

/-- Tangent-space-enriched manifold parameterization `φ̂(a, α) = φ(a) + α η_h(φ(a))`
(`ROM.tex`, eq. (22)). -/
def tseMap {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) (α : ℝ) : Fin n × Fin N → ℝ :=
  φ a + α • gridEntropyVars η (φ a)

/-- Unfolded definition of `tseMap`. -/
theorem tseMap_def {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) :
    tseMap φ η = fun a α ↦ φ a + α • gridEntropyVars η (φ a) := by rfl

/-- Evaluation lemma for `tseMap`. -/
@[simp] theorem tseMap_apply {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) (α : ℝ) (p : Fin n × Fin N) :
    tseMap φ η a α p = φ a p + α * gridEntropyVars η (φ a) p := by rfl

/-- Single-vector `(Fin (r + 1) → ℝ)` parameterization of the enriched manifold via
`Fin.init` and `Fin.last r`. -/
def tseParam {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (x : Fin (r + 1) → ℝ) : Fin n × Fin N → ℝ :=
  tseMap φ η (Fin.init x) (x (Fin.last r))

/-- Unfolded definition of `tseParam`. -/
theorem tseParam_def {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) :
    tseParam φ η = fun x ↦ tseMap φ η (Fin.init x) (x (Fin.last r)) := by rfl

/-- Evaluation lemma for `tseParam`. -/
@[simp] theorem tseParam_apply {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (x : Fin (r + 1) → ℝ) (p : Fin n × Fin N) :
    tseParam φ η x p = φ (Fin.init x) p + x (Fin.last r) * gridEntropyVars η (φ (Fin.init x)) p :=
  by rfl

/-- Evaluation of `tseParam` on `Fin.snoc a α` recovers `tseMap φ η a α`. -/
@[simp] theorem tseParam_snoc {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) (α : ℝ) :
    tseParam φ η (Fin.snoc a α) = tseMap φ η a α := by
  simp only [tseParam_def, Fin.init_snoc, Fin.snoc_last]

/-- Left Jacobian block `(I + α Dη) J` of the enriched parameterization (`ROM.tex`, eq. (24)). -/
def tseJacobianBlock {n N r : ℕ} (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (α : ℝ) : Matrix (Fin n × Fin N) (Fin r) ℝ :=
  (1 + α • Dη) * J

/-- Unfolded definition of `tseJacobianBlock`. -/
theorem tseJacobianBlock_def {n N r : ℕ} (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (α : ℝ) :
    tseJacobianBlock Dη J α = (1 + α • Dη) * J := by rfl

/-- Entrywise evaluation lemma for `tseJacobianBlock`. -/
@[simp] theorem tseJacobianBlock_apply {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (α : ℝ) (p : Fin n × Fin N) (j : Fin r) :
    tseJacobianBlock Dη J α p j = J p j + α * (Dη * J) p j := by
  simp [tseJacobianBlock_def, Matrix.add_mul, Matrix.smul_mul]

/-- Enriched Jacobian `Ĵ = [(I + α Dη) J, ηVec]` with `r + 1` columns (`ROM.tex`, eqs.
(23)–(24)). -/
def tseJacobian {n N r : ℕ} (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (ηVec : Fin n × Fin N → ℝ) (α : ℝ) :
    Matrix (Fin n × Fin N) (Fin (r + 1)) ℝ :=
  Matrix.of fun p j ↦ Fin.lastCases (ηVec p) (fun k ↦ tseJacobianBlock Dη J α p k) j

/-- Unfolded definition of `tseJacobian`. -/
theorem tseJacobian_def {n N r : ℕ} (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (ηVec : Fin n × Fin N → ℝ) (α : ℝ) :
    tseJacobian Dη J ηVec α =
      Matrix.of fun p j ↦ Fin.lastCases (ηVec p) (fun k ↦ tseJacobianBlock Dη J α p k) j := by
  rfl

/-- First `r` columns of `tseJacobian` equal `tseJacobianBlock Dη J α`. -/
@[simp] theorem tseJacobian_apply_castSucc {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (ηVec : Fin n × Fin N → ℝ) (α : ℝ) (p : Fin n × Fin N) (k : Fin r) :
    tseJacobian Dη J ηVec α p k.castSucc = tseJacobianBlock Dη J α p k := by
  simp [tseJacobian_def]

/-- Last column of `tseJacobian` equals `ηVec`. -/
@[simp] theorem tseJacobian_apply_last {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (ηVec : Fin n × Fin N → ℝ) (α : ℝ) (p : Fin n × Fin N) :
    tseJacobian Dη J ηVec α p (Fin.last r) = ηVec p := by
  simp [tseJacobian_def]

/-- Matrix-vector action of `tseJacobian` splits into `Fin.init v` and `v (Fin.last r)`. -/
theorem tseJacobian_mulVec_apply {n N r : ℕ} (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (ηVec : Fin n × Fin N → ℝ) (α : ℝ)
    (v : Fin (r + 1) → ℝ) :
    tseJacobian Dη J ηVec α *ᵥ v =
      tseJacobianBlock Dη J α *ᵥ Fin.init v + v (Fin.last r) • ηVec := by
  ext p
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [tseJacobian_apply_castSucc, tseJacobian_apply_last, Fin.init_def, Matrix.mulVec,
    dotProduct, mul_comm (v (Fin.last r))]

/-- Matrix-vector action of `tseJacobian` on `Fin.snoc c β`. -/
@[simp] theorem tseJacobian_mulVec_snoc {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (ηVec : Fin n × Fin N → ℝ) (α : ℝ) (c : Fin r → ℝ) (β : ℝ) :
    tseJacobian Dη J ηVec α *ᵥ Fin.snoc c β = tseJacobianBlock Dη J α *ᵥ c + β • ηVec := by
  rw [tseJacobian_mulVec_apply, Fin.init_snoc, Fin.snoc_last]

/-- Selecting the `(r + 1)`-th unit basis vector recovers the enrichment vector `ηVec`. -/
theorem tseJacobian_mulVec_single_last {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (ηVec : Fin n × Fin N → ℝ) (α : ℝ) :
    tseJacobian Dη J ηVec α *ᵥ Pi.single (Fin.last r) 1 = ηVec := by
  rw [tseJacobian_mulVec_apply]
  have hinit : Fin.init (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℝ) = 0 := by
    ext k; simp [Fin.init_def, (Fin.castSucc_lt_last k).ne]
  simp [hinit]

/-- Enriched Jacobian as a function of `x : Fin (r + 1) → ℝ` matching `ManifoldROM.lean`. -/
def tseParamJacobian {n N r : ℕ}
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (x : Fin (r + 1) → ℝ) : Matrix (Fin n × Fin N) (Fin (r + 1)) ℝ :=
  tseJacobian (Dη (φ (Fin.init x))) (J (Fin.init x)) (gridEntropyVars η (φ (Fin.init x)))
    (x (Fin.last r))

/-- Unfolded definition of `tseParamJacobian`. -/
theorem tseParamJacobian_def {n N r : ℕ}
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) :
    tseParamJacobian Dη J η φ = fun x ↦
      tseJacobian (Dη (φ (Fin.init x))) (J (Fin.init x)) (gridEntropyVars η (φ (Fin.init x)))
        (x (Fin.last r)) := by rfl

/-- Evaluation lemma for `tseParamJacobian`. -/
@[simp] theorem tseParamJacobian_apply {n N r : ℕ}
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (x : Fin (r + 1) → ℝ) :
    tseParamJacobian Dη J η φ x =
      tseJacobian (Dη (φ (Fin.init x))) (J (Fin.init x)) (gridEntropyVars η (φ (Fin.init x)))
        (x (Fin.last r)) := by rfl

/-- Evaluation of `tseParamJacobian` at `Fin.snoc a α`. -/
theorem tseParamJacobian_snoc {n N r : ℕ}
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (a : Fin r → ℝ) (α : ℝ) :
    tseParamJacobian Dη J η φ (Fin.snoc a α) =
      tseJacobian (Dη (φ a)) (J a) (gridEntropyVars η (φ a)) α := by
  simp [tseParamJacobian_apply]

/-- Setting `α = 0` in `tseMap` recovers `φ a` (`M ⊂ M̂`, `ROM.tex`, line 146). -/
@[simp] theorem tseMap_zero_alpha {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) : tseMap φ η a 0 = φ a := by
  simp [tseMap_def]

/-- Setting `α = 0` in `tseParam` recovers `φ a`. -/
theorem tseParam_snoc_zero {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) :
    tseParam φ η (Fin.snoc a 0) = φ a := by
  simp

/-- The original reduced manifold `M = range(φ)` is a subset of the enriched manifold
`M̂ = range(tseParam φ η)` (`ROM.tex`, line 131). -/
theorem range_subset_range_tseParam {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) : Set.range φ ⊆ Set.range (tseParam φ η) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨Fin.snoc a 0, tseParam_snoc_zero φ η a⟩

/-- Lifting distance in the `Ω_h`-weighted norm (`ROM.tex`, line 146):
`‖φ̂(a, α) - φ(a)‖_{Ω_h} = |α| ‖η_h(φ(a))‖_{Ω_h}`. -/
theorem tse_lifting_distance {n N r : ℕ} (Δx : Fin N → ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (η : (Fin n → ℝ) → Fin n → ℝ)
    (a : Fin r → ℝ) (α : ℝ) :
    Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (tseMap φ η a α - φ a)) =
      |α| * Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (gridEntropyVars η (φ a))) := by
  rw [tseMap_def]
  simp only [add_sub_cancel_left, WithLp.toLp_smul, Matrix.weightedNorm_smul]

/-- Lifting distance in the Euclidean `ℓ₂` norm (`ROM.tex`, line 146):
`‖φ̂(a, α) - φ(a)‖₂ = |α| ‖η_h(φ(a))‖₂`. -/
theorem tse_lifting_distance_euclid {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) (α : ℝ) :
    ‖WithLp.toLp 2 (tseMap φ η a α - φ a)‖ =
      |α| * ‖WithLp.toLp 2 (gridEntropyVars η (φ a))‖ := by
  rw [tseMap_def]
  simp only [add_sub_cancel_left, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private noncomputable def cellStateCLM (n N : ℕ) (i : Fin N) :
    (Fin n × Fin N → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin N ↦ ℝ) (k, i)

private lemma cellStateCLM_apply (n N : ℕ) (i : Fin N) (u : Fin n × Fin N → ℝ) :
    cellStateCLM n N i u = cellState u i := by
  ext k; simp [cellStateCLM, cellState_apply]

private noncomputable def finInitCLM (r : ℕ) : (Fin (r + 1) → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) ↦ ℝ) k.castSucc

private lemma finInitCLM_apply (r : ℕ) (x : Fin (r + 1) → ℝ) : finInitCLM r x = Fin.init x := by
  ext k; simp [finInitCLM, Fin.init_def]

/-- Fréchet derivative of `gridEntropyVars η` via cell-block-diagonal Jacobian `cellBlockDiag`. -/
theorem hasFDerivAt_gridEntropyVars {n N : ℕ} {η : (Fin n → ℝ) → Fin n → ℝ}
    {H_loc : Fin N → Matrix (Fin n) (Fin n) ℝ} {u : Fin n × Fin N → ℝ}
    (hη : ∀ i : Fin N,
      HasFDerivAt η ((H_loc i).mulVecLin.toContinuousLinearMap) (cellState u i)) :
    HasFDerivAt (gridEntropyVars η)
      ((cellBlockDiag H_loc).mulVecLin.toContinuousLinearMap) u := by
  rw [show gridEntropyVars η = fun w (p : Fin n × Fin N) ↦ η (cellState w p.2) p.1 from
    funext fun w ↦ funext fun p ↦ gridEntropyVars_apply η w p]
  have hcell (i : Fin N) :
      HasFDerivAt (fun w : Fin n × Fin N → ℝ ↦ cellState w i) (cellStateCLM n N i) u := by
    rw [show (fun w : Fin n × Fin N → ℝ ↦ cellState w i) = cellStateCLM n N i from
      funext fun w ↦ (cellStateCLM_apply n N i w).symm]
    exact (cellStateCLM n N i).hasFDerivAt
  refine (hasFDerivAt_pi.mpr fun (p : Fin n × Fin N) ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p.1).hasFDerivAt).comp u
      ((hη p.2).comp u (hcell p.2))).congr_fderiv ?_
  ext v ⟨k, i⟩
  simp [cellStateCLM_apply, cellBlockDiag_mulVec_apply]

/-- Full Fréchet derivative of the enriched parameterization `tseParam φ η` on `Fin (r + 1) → ℝ`
(`ROM.tex`, eqs. (23)–(24)). -/
theorem hasFDerivAt_tseParam {n N r : ℕ} {φ : (Fin r → ℝ) → Fin n × Fin N → ℝ}
    {η : (Fin n → ℝ) → Fin n → ℝ} {J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ}
    {Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    {x : Fin (r + 1) → ℝ}
    (hφ : HasFDerivAt φ ((J (Fin.init x)).mulVecLin.toContinuousLinearMap) (Fin.init x))
    (hη : HasFDerivAt (gridEntropyVars η)
      ((Dη (φ (Fin.init x))).mulVecLin.toContinuousLinearMap) (φ (Fin.init x))) :
    HasFDerivAt (tseParam φ η)
      ((tseParamJacobian Dη J η φ x).mulVecLin.toContinuousLinearMap) x := by
  have hinit : HasFDerivAt (Fin.init : (Fin (r + 1) → ℝ) → Fin r → ℝ) (finInitCLM r) x := by
    simpa only [show ⇑(finInitCLM r) = Fin.init from funext (finInitCLM_apply r)] using
      (finInitCLM r).hasFDerivAt
  have hlast : HasFDerivAt (fun y : Fin (r + 1) → ℝ ↦ y (Fin.last r))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)).hasFDerivAt
  have hφc := hφ.comp x hinit
  have hηc := hη.comp x hφc
  have hsum := hφc.add (hlast.smul hηc)
  refine hsum.congr_fderiv ?_
  ext v p
  have hv :
      ((tseParamJacobian Dη J η φ x).mulVecLin.toContinuousLinearMap v) p =
        (J (Fin.init x) *ᵥ Fin.init v) p +
          (x (Fin.last r) * (Dη (φ (Fin.init x)) *ᵥ (J (Fin.init x) *ᵥ Fin.init v)) p +
            v (Fin.last r) * gridEntropyVars η (φ (Fin.init x)) p) := by
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, tseParamJacobian_apply,
      tseJacobian_mulVec_apply, tseJacobianBlock_def, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv]
  simp [finInitCLM_apply, ContinuousLinearMap.smulRight_apply]

/-- Partial Fréchet derivative of `a ↦ tseMap φ η a α` equals `tseJacobianBlock`
(`ROM.tex`, eq. (24)). -/
theorem hasFDerivAt_tseMap_fst {n N r : ℕ} {φ : (Fin r → ℝ) → Fin n × Fin N → ℝ}
    {η : (Fin n → ℝ) → Fin n → ℝ} {J : Matrix (Fin n × Fin N) (Fin r) ℝ}
    {Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} {a : Fin r → ℝ} (α : ℝ)
    (hφ : HasFDerivAt φ (J.mulVecLin.toContinuousLinearMap) a)
    (hη : HasFDerivAt (gridEntropyVars η) (Dη.mulVecLin.toContinuousLinearMap) (φ a)) :
    HasFDerivAt (fun b ↦ tseMap φ η b α)
      ((tseJacobianBlock Dη J α).mulVecLin.toContinuousLinearMap) a := by
  have hsum := hφ.add ((hη.comp a hφ).const_smul α)
  refine hsum.congr_fderiv ?_
  ext v p
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, tseJacobianBlock_def,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Derivative of `α ↦ tseMap φ η a α` equals `gridEntropyVars η (φ a)` (`ROM.tex`, eq. (24)). -/
theorem hasDerivAt_tseMap_snd {n N r : ℕ} (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) (α : ℝ) :
    HasDerivAt (fun β ↦ tseMap φ η a β) (gridEntropyVars η (φ a)) α := by
  rw [hasDerivAt_pi]
  intro p
  simpa only [tseMap_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id' α).mul_const (gridEntropyVars η (φ a) p)).const_add (φ a p)

/-- Specialization of `tseJacobianBlock` at `α = 0`: `tseJacobianBlock Dη J 0 = J`. -/
@[simp] theorem tseJacobianBlock_zero_alpha {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    tseJacobianBlock Dη J 0 = J := by
  simp [tseJacobianBlock_def]

/-- At `α = 0`, the first `r` columns of `tseJacobian` equal `J` and the `(r + 1)`-th column
equals `ηVec` (`ROM.tex`, line 155). -/
theorem tseJacobian_zero_alpha {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (ηVec : Fin n × Fin N → ℝ) :
    (∀ (p : Fin n × Fin N) (j : Fin r), tseJacobian Dη J ηVec 0 p j.castSucc = J p j) ∧
      (∀ p : Fin n × Fin N, tseJacobian Dη J ηVec 0 p (Fin.last r) = ηVec p) := by
  simp

/-- When `J.mulVec` is injective, `tseJacobian Dη J ηVec 0` has full column rank if and only if
`ηVec` does not already lie in the column space of `J`. -/
theorem injective_tseJacobian_zero_iff {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) {J : Matrix (Fin n × Fin N) (Fin r) ℝ}
    (hJ : Function.Injective J.mulVec) (ηVec : Fin n × Fin N → ℝ) :
    Function.Injective (tseJacobian Dη J ηVec 0).mulVec ↔
      ηVec ∉ LinearMap.range J.mulVecLin := by
  refine ⟨fun hJhat ⟨c, hc⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have heq : tseJacobian Dη J ηVec 0 *ᵥ Fin.snoc c (-1) = 0 := by
      rw [tseJacobian_mulVec_snoc, tseJacobianBlock_zero_alpha,
        show J *ᵥ c = ηVec from hc]
      simp
    have hzero : Fin.snoc c (-1) = 0 := hJhat (heq.trans (Matrix.mulVec_zero _).symm)
    have hlast := congrFun hzero (Fin.last r)
    simp at hlast
  · intro v₁ v₂ hv
    have hvsub : tseJacobian Dη J ηVec 0 *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    rw [tseJacobian_mulVec_apply, tseJacobianBlock_zero_alpha] at hvsub
    have hlast : (v₁ - v₂) (Fin.last r) = 0 := by
      by_contra hne
      apply hnot
      refine ⟨-((v₁ - v₂) (Fin.last r))⁻¹ • Fin.init (v₁ - v₂), ?_⟩
      have hlin : ((v₁ - v₂) (Fin.last r)) • ηVec = -(J *ᵥ Fin.init (v₁ - v₂)) :=
        eq_neg_of_add_eq_zero_right hvsub
      calc J.mulVecLin (-((v₁ - v₂) (Fin.last r))⁻¹ • Fin.init (v₁ - v₂))
          = -((v₁ - v₂) (Fin.last r))⁻¹ • J.mulVecLin (Fin.init (v₁ - v₂)) := by
            rw [map_smul]
        _ = ((v₁ - v₂) (Fin.last r))⁻¹ • (-(J *ᵥ Fin.init (v₁ - v₂))) := by
            rw [neg_smul, smul_neg]; rfl
        _ = ((v₁ - v₂) (Fin.last r))⁻¹ • (((v₁ - v₂) (Fin.last r)) • ηVec) := by
            rw [← hlin]
        _ = ηVec := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hinit : Fin.init (v₁ - v₂) = 0 := by
      rw [hlast, zero_smul, add_zero] at hvsub
      exact hJ (hvsub.trans (Matrix.mulVec_zero J).symm)
    have hsub0 : v₁ - v₂ = 0 := by
      rw [← Fin.snoc_init_self (v₁ - v₂), hinit, hlast]
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    exact sub_eq_zero.mp hsub0

/-- The unprojected entropy variables `η_h(φ(a))` always belong to the column space of
`tseJacobian Dη J (gridEntropyVars η (φ a)) α`. -/
theorem gridEntropyVars_mem_range_tseJacobian {n N r : ℕ}
    (Dη : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (J : Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (a : Fin r → ℝ) (α : ℝ) :
    gridEntropyVars η (φ a) ∈
      LinearMap.range (tseJacobian Dη J (gridEntropyVars η (φ a)) α).mulVecLin :=
  ⟨Pi.single (Fin.last r) (1 : ℝ),
    tseJacobian_mulVec_single_last Dη J (gridEntropyVars η (φ a)) α⟩

/-- Any vector `v ∈ range(W)` is fixed by the `Ω_h`-orthogonal projector `W W†`. -/
theorem mul_omegaDagger_mulVec_of_mem_range {n N m : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) {W : Matrix (Fin n × Fin N) (Fin m) ℝ}
    (hW : Function.Injective W.mulVec) {v : Fin n × Fin N → ℝ}
    (hv : v ∈ LinearMap.range W.mulVecLin) : (W * omegaDagger Δx W) *ᵥ v = v := by
  rcases hv with ⟨c, rfl⟩
  change (W * omegaDagger Δx W) *ᵥ (W *ᵥ c) = W *ᵥ c
  rw [Matrix.mulVec_mulVec, mul_omegaDagger_mul_self hΔx hW]

/-- Exact vanishing of the tangent-space projection residual `(I - Ĵ Ĵ†) η_r = 0` at `α = 0`
(`ROM.tex`, lines 131–132, 155–156). -/
theorem tse_projection_residual_zero {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ)
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (Fin.snoc a 0)).mulVec) :
    (1 - tseParamJacobian Dη J η φ (Fin.snoc a 0) *
      omegaDagger Δx (tseParamJacobian Dη J η φ (Fin.snoc a 0))) *ᵥ
        gridEntropyVars η (φ a) = 0 := by
  have hmem : gridEntropyVars η (φ a) ∈
      LinearMap.range (tseParamJacobian Dη J η φ (Fin.snoc a 0)).mulVecLin := by
    rw [tseParamJacobian_snoc]
    exact gridEntropyVars_mem_range_tseJacobian (Dη (φ a)) (J a) η φ a 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, mul_omegaDagger_mulVec_of_mem_range hΔx hJ hmem,
    sub_self]

/-- At `α = 0`, the TSE manifold-projected entropy variables coincide identically with
`gridEntropyVars η (φ a)` (`ROM.tex`, lines 131–132, 155–156). -/
theorem tse_manifoldProjectedEntropyVars_zero_alpha {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ)
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (Fin.snoc a 0)).mulVec) :
    manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η)
        (Fin.snoc a 0) =
      gridEntropyVars η (φ a) := by
  rw [manifoldProjectedEntropyVars_def]
  dsimp only
  rw [tseParam_snoc_zero]
  have hres := tse_projection_residual_zero hΔx Dη J η φ a hJ
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hres
  exact hres.symm

/-- Exact entropy-projected state recovery `ũ_r = φ(a)` and zero projection error at `α = 0`
under strictly convex entropy `s` (`ROM.tex`, lines 131–132, 155–156). -/
theorem tse_entropy_projected_state_eq_of_strictConvexOn {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) {Ω : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ℝ}
    {η : (Fin n → ℝ) → Fin n → ℝ}
    (hs : StrictConvexOn ℝ Ω s) (hdiff : ∀ u ∈ Ω, DifferentiableAt ℝ s u)
    (hη : ∀ u ∈ Ω, ∀ v : Fin n → ℝ, fderiv ℝ s u v = η u ⬝ᵥ v)
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ) {uTilde : Fin n × Fin N → ℝ}
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (Fin.snoc a 0)).mulVec)
    (hmem_φ : ∀ i : Fin N, cellState (φ a) i ∈ Ω)
    (hmem_u : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (huTilde : gridEntropyVars η uTilde =
      manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η)
        (Fin.snoc a 0)) :
    uTilde = φ a ∧ entropyProjError Δx (φ a) uTilde = 0 := by
  have heq : gridEntropyVars η uTilde = gridEntropyVars η (φ a) :=
    huTilde.trans (tse_manifoldProjectedEntropyVars_zero_alpha hΔx Dη J η φ a hJ)
  have hu : uTilde = φ a := eq_of_gridEntropyVars_eq hs hdiff hη hmem_u hmem_φ heq
  exact ⟨hu, by simp [hu]⟩

/-- Zero projection error at `α = 0` for an explicit inverse map `uInv` satisfying
`uInv (η_h (φ a)) = φ a`. -/
theorem tse_entropyProjError_zero {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ)
    (uInv : (Fin n × Fin N → ℝ) → Fin n × Fin N → ℝ)
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (Fin.snoc a 0)).mulVec)
    (huInv : uInv (gridEntropyVars η (φ a)) = φ a) :
    uInv (manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η)
        (Fin.snoc a 0)) = φ a ∧
      entropyProjError Δx (φ a)
        (uInv (manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η)
          (Fin.snoc a 0))) = 0 := by
  rw [tse_manifoldProjectedEntropyVars_zero_alpha hΔx Dη J η φ a hJ, huInv]
  exact ⟨rfl, entropyProjError_self Δx (φ a)⟩

section EnrichedROM

variable {n N r : ℕ} [NeZero N] {Δx : Fin N → ℝ} {Ω : Set (Fin n → ℝ)}
  {f : (Fin n → ℝ) → Fin n → ℝ} {s F : (Fin n → ℝ) → ℝ}
  {η : (Fin n → ℝ) → Fin n → ℝ} {fEC : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
  {Dη : (Fin n × Fin N → ℝ) → Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
  {J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ}
  {φ : (Fin r → ℝ) → Fin n × Fin N → ℝ}
  {x : ℝ → Fin (r + 1) → ℝ} {x' : Fin (r + 1) → ℝ} {t : ℝ} {uTilde : Fin n × Fin N → ℝ}

/-- Semi-discrete entropy stability of the tangent-space-enriched entropy-projected nonlinear
manifold Galerkin ROM (`ROM.tex`, lines 164–174). -/
theorem tse_rom_entropy_stability {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (x t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (hx : HasDerivAt x x' t)
    (hφ : HasFDerivAt φ ((J (Fin.init (x t))).mulVecLin.toContinuousLinearMap) (Fin.init (x t)))
    (hη : HasFDerivAt (gridEntropyVars η)
      ((Dη (φ (Fin.init (x t)))).mulVecLin.toContinuousLinearMap) (φ (Fin.init (x t))))
    (huTilde : gridEntropyVars η uTilde =
      manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (tseParam φ η (x t)) i))
    (hgrad : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (tseParam φ η (x t)) i) v =
        η (cellState (tseParam φ η (x t)) i) ⬝ᵥ v)
    (hrom : x' + omegaPlus Δx (tseParamJacobian Dη J η φ (x t)) *ᵥ
        (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      omegaPlus Δx (tseParamJacobian Dη J η φ (x t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ
          manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (tseParam φ η (x τ)))
        (-(deltaI n N *ᵥ
            manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ
            manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η)
              (x t))))) t ∧
      -(deltaI n N *ᵥ
          manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ
          manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t)))) ≤
        0 :=
  manifold_rom_entropy_stability hΔx hJ hEC hD hx (hasFDerivAt_tseParam hφ hη) huTilde hmem hs
    hgrad hrom

/-- Split entropy-production form for the tangent-space-enriched ROM
(`Experiments.tex`, lines 259–267; `ROM.tex`, lines 164–174). -/
theorem tse_rom_entropy_rate_split {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (x t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (hx : HasDerivAt x x' t)
    (hφ : HasFDerivAt φ ((J (Fin.init (x t))).mulVecLin.toContinuousLinearMap) (Fin.init (x t)))
    (hη : HasFDerivAt (gridEntropyVars η)
      ((Dη (φ (Fin.init (x t)))).mulVecLin.toContinuousLinearMap) (φ (Fin.init (x t))))
    (huTilde : gridEntropyVars η uTilde =
      manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (tseParam φ η (x t)) i))
    (hgrad : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (tseParam φ η (x t)) i) v =
        η (cellState (tseParam φ η (x t)) i) ⬝ᵥ v)
    (hrom : x' + omegaPlus Δx (tseParamJacobian Dη J η φ (x t)) *ᵥ
        (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      omegaPlus Δx (tseParamJacobian Dη J η φ (x t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ
          manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (tseParam φ η (x τ)))
        (manifoldEntropyConsRate Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) fEC uTilde
            (x t) +
          manifoldEntropyDissRate Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) D (x t)) t ∧
      manifoldEntropyConsRate Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) fEC uTilde
        (x t) = 0 ∧
      manifoldEntropyDissRate Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) D (x t) ≤ 0 :=
  manifold_rom_entropy_rate_split hΔx hJ hEC hD hx (hasFDerivAt_tseParam hφ hη) huTilde hmem hs
    hgrad hrom

/-- Exact semi-discrete entropy conservation `d/dt S_r[a, α] = 0` for the dissipation-free
tangent-space-enriched ROM (`D = 0`). -/
theorem tse_rom_entropy_conservation
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective (tseParamJacobian Dη J η φ (x t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hx : HasDerivAt x x' t)
    (hφ : HasFDerivAt φ ((J (Fin.init (x t))).mulVecLin.toContinuousLinearMap) (Fin.init (x t)))
    (hη : HasFDerivAt (gridEntropyVars η)
      ((Dη (φ (Fin.init (x t)))).mulVecLin.toContinuousLinearMap) (φ (Fin.init (x t))))
    (huTilde : gridEntropyVars η uTilde =
      manifoldProjectedEntropyVars Δx η (tseParamJacobian Dη J η φ) (tseParam φ η) (x t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (tseParam φ η (x t)) i))
    (hgrad : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (tseParam φ η (x t)) i) v =
        η (cellState (tseParam φ η (x t)) i) ⬝ᵥ v)
    (hrom : x' + omegaPlus Δx (tseParamJacobian Dη J η φ (x t)) *ᵥ
        (deltaV n N *ᵥ gridFluxVec fEC uTilde) = 0) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (tseParam φ η (x τ))) 0 t :=
  manifold_rom_entropy_conservation hΔx hJ hEC hx (hasFDerivAt_tseParam hφ hη) huTilde hmem hs
    hgrad hrom

end EnrichedROM

/-- Inviscid Burgers TSE parameterization simplifies to `φ̂(a, α) = (1 + α) • φ(a)`
(`Experiments.tex`, lines 42–45). -/
theorem burgers_tseMap {N r : ℕ} (φ : (Fin r → ℝ) → Fin 1 × Fin N → ℝ) (a : Fin r → ℝ)
    (α : ℝ) : tseMap φ burgersEntropyVar a α = (1 + α) • φ a := by
  ext ⟨k, i⟩
  simp only [tseMap_apply, gridEntropyVars_apply, burgersEntropyVar_apply, cellState_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Inviscid Burgers `tseParam` simplifies to `(1 + α) • φ(a)`. -/
theorem burgers_tseParam_snoc {N r : ℕ} (φ : (Fin r → ℝ) → Fin 1 × Fin N → ℝ) (a : Fin r → ℝ)
    (α : ℝ) : tseParam φ burgersEntropyVar (Fin.snoc a α) = (1 + α) • φ a := by
  rw [tseParam_snoc, burgers_tseMap]

/-- Inviscid Burgers left Jacobian block equals `(1 + α) • J` since `Dη = I`. -/
theorem burgers_tseJacobianBlock {N r : ℕ} (J : Matrix (Fin 1 × Fin N) (Fin r) ℝ) (α : ℝ) :
    tseJacobianBlock (1 : Matrix (Fin 1 × Fin N) (Fin 1 × Fin N) ℝ) J α = (1 + α) • J := by
  ext p j; simp [tseJacobianBlock_apply]; ring

/-- At `t = 0` with `α = 0` (`Experiments.tex`, line 121), the Burgers TSE state and lifting
distance satisfy `φ̂(a₀, 0) = φ(a₀)` and `‖φ̂(a₀, 0) - φ(a₀)‖_{Ω_h} = 0`. -/
theorem burgers_tse_initial_condition {N r : ℕ} (Δx : Fin N → ℝ)
    (φ : (Fin r → ℝ) → Fin 1 × Fin N → ℝ) (a₀ : Fin r → ℝ) :
    tseParam φ burgersEntropyVar (Fin.snoc a₀ 0) = φ a₀ ∧
      Matrix.weightedNorm (omegaH 1 Δx)
        (WithLp.toLp 2 (tseMap φ burgersEntropyVar a₀ 0 - φ a₀)) = 0 := by
  simp

/-! ### 3. Non-Degenerate Shallow Water Rational-Manifold TSE Joint Witness -/

/-- Non-degenerate concrete Shallow Water (`g = 3`, `N = 2`, `r = 1`, `Δx = ![1/2, 1/2]`) joint
witness on a genuine nonlinear `ratQuadMap` (`G p = ![![1]]`) evaluated at `a₀ = ![1]`, `α = 0`:
1. Every denominator slice `G p` is positive definite (`G p = ![![1]]`) and `φ` is `C^∞`.
2. `φ a₀` lies in `shallowWaterDomain²` with non-constant cell states `(3/2, 3/2)` and `(1, 0)`.
3. For all `α ≥ 0`, `tseMap φ (shallowWaterEntropyVar 3) a₀ α` lies in `shallowWaterDomain²`.
4. `η_r = gridEntropyVars (shallowWaterEntropyVar 3) (φ a₀) = (4, 1, 3, 0)` does not lie in
   `range(J₀)` (`J₀ = (-1/2, 1/2, 1/2, 0)ᵀ`), so `J_hat = [J₀, η_r]` is injective with
   `J_hat.rank = 2`.
5. `manifoldProjectedEntropyVars` recovers `η_r` identically (`entropyProjError = 0` and
   `relEntropyProjError = 0` at `ũ_r = φ a₀`).
6. Both conservative (`D = 0`) and strictly dissipative (`D = 1`, rate `-4 < 0`) enriched ROM
   trajectories satisfy `tse_rom_entropy_conservation` and `tse_rom_entropy_stability`. -/
theorem shallowWater_tse_ratQuad_joint_witness :
    let g : ℝ := 3
    let Δx : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let H2 : (Fin 2 × Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun p ↦
      if p = (0, 0) then 0 else ![![1]]
    let H1 : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := Matrix.of fun p _ ↦
      match p with
      | (0, 0) => 2
      | (1, 0) => 2
      | (0, 1) => 1
      | (1, 1) => -2
    let uRef : (Fin 2 × Fin 2) → ℝ := fun p ↦
      match p with
      | (0, 0) => 1
      | (1, 0) => 0
      | (0, 1) => 0
      | (1, 1) => 1
    let G : (Fin 2 × Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ ![![1]]
    let φ : (Fin 1 → ℝ) → Fin 2 × Fin 2 → ℝ := ratQuadMap H2 H1 uRef G
    let J : (Fin 1 → ℝ) → Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := ratQuadJacobian H2 H1 uRef G
    let η := shallowWaterEntropyVar g
    let Dη : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun u ↦
      cellBlockDiag (fun i ↦ shallowWaterEntropyHessian g (cellState u i))
    let φ_hat := tseParam φ η
    let J_hat := tseParamJacobian Dη J η φ
    let a₀ : Fin 1 → ℝ := ![1]
    let x₀ : Fin 2 → ℝ := Fin.snoc a₀ 0
    (∀ p, (G p).PosDef) ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ i : Fin 2, cellState (φ a₀) i ∈ shallowWaterDomain) ∧
      (∀ α : ℝ, 0 ≤ α → ∀ i : Fin 2, cellState (tseMap φ η a₀ α) i ∈ shallowWaterDomain) ∧
      Function.Injective (J a₀).mulVec ∧
      gridEntropyVars η (φ a₀) ∉ LinearMap.range (J a₀).mulVecLin ∧
      Function.Injective (J_hat x₀).mulVec ∧ (J_hat x₀).rank = 2 ∧
      manifoldProjectedEntropyVars Δx η J_hat φ_hat x₀ = gridEntropyVars η (φ a₀) ∧
      entropyProjError Δx (φ a₀) (φ a₀) = 0 ∧ relEntropyProjError Δx (φ a₀) (φ a₀) = 0 ∧
      (∃ (x : ℝ → Fin 2 → ℝ) (x' : Fin 2 → ℝ), x 0 = x₀ ∧ HasDerivAt x x' 0 ∧
        (x' + omegaPlus Δx (J_hat (x 0)) *ᵥ
          (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)) = 0) ∧
        HasDerivAt (fun τ ↦ discreteTotalEntropy Δx (shallowWaterEntropy g) (φ_hat (x τ))) 0 0) ∧
      (∃ (x : ℝ → Fin 2 → ℝ) (x' : Fin 2 → ℝ), x 0 = x₀ ∧ HasDerivAt x x' 0 ∧
        (x' + omegaPlus Δx (J_hat (x 0)) *ᵥ
            (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)) =
          omegaPlus Δx (J_hat (x 0)) *ᵥ (deltaV 2 2 *ᵥ
            ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) *ᵥ (deltaI 2 2 *ᵥ
              manifoldProjectedEntropyVars Δx η J_hat φ_hat (x 0))))) ∧
        HasDerivAt (fun τ ↦ discreteTotalEntropy Δx (shallowWaterEntropy g) (φ_hat (x τ)))
          (-4) 0 ∧
        (-4 : ℝ) < 0) := by
  dsimp only
  set g : ℝ := 3
  set Δx : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set H2 : (Fin 2 × Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun p ↦
    if p = (0, 0) then 0 else ![![1]]
  set H1 : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := Matrix.of fun p _ ↦
    match p with
    | (0, 0) => 2
    | (1, 0) => 2
    | (0, 1) => 1
    | (1, 1) => -2
  set uRef : (Fin 2 × Fin 2) → ℝ := fun p ↦
    match p with
    | (0, 0) => 1
    | (1, 0) => 0
    | (0, 1) => 0
    | (1, 1) => 1
  set G : (Fin 2 × Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ ![![1]]
  set φ : (Fin 1 → ℝ) → Fin 2 × Fin 2 → ℝ := ratQuadMap H2 H1 uRef G
  set J : (Fin 1 → ℝ) → Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := ratQuadJacobian H2 H1 uRef G
  set η := shallowWaterEntropyVar g
  set Dη : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun u ↦
    cellBlockDiag (fun i ↦ shallowWaterEntropyHessian g (cellState u i))
  set φ_hat := tseParam φ η
  set J_hat := tseParamJacobian Dη J η φ
  set a₀ : Fin 1 → ℝ := ![1]
  set x₀ : Fin 2 → ℝ := Fin.snoc a₀ 0
  have hΔx : ∀ i : Fin 2, 0 < Δx i := fun i ↦ by fin_cases i <;> norm_num [Δx]
  have hG_pd : ∀ p : Fin 2 × Fin 2, (G p).PosDef := fun _ ↦ by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i; fin_cases j; rfl) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    simpa [dotProduct, Matrix.mulVec, G] using mul_self_pos.mpr hx0
  have hG_psd : ∀ p : Fin 2 × Fin 2, (G p).PosSemidef := fun p ↦ (hG_pd p).posSemidef
  have hH2_symm : ∀ p : Fin 2 × Fin 2, (H2 p).IsSymm := fun p ↦ by
    ext i j; fin_cases i; fin_cases j; rfl
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_ratQuadMap H2 H1 uRef hG_psd
  have hφ_eval : φ a₀ (0, 0) = 3 / 2 ∧ φ a₀ (1, 0) = 3 / 2 ∧
      φ a₀ (0, 1) = 1 ∧ φ a₀ (1, 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [φ]
      rw [ratQuadMap_apply, ratQuadNum_apply, ratQuadDen_apply]
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, H2, H1, uRef, G, a₀, Matrix.of_apply, Matrix.cons_val_zero,
        Fin.isValue]
      norm_num
  have hφ_mem : ∀ i : Fin 2, cellState (φ a₀) i ∈ shallowWaterDomain := fun i ↦ by
    rw [mem_shallowWaterDomain_iff, cellState_apply]
    fin_cases i
    · dsimp; rw [hφ_eval.1]; norm_num
    · dsimp; rw [hφ_eval.2.2.1]; norm_num
  have hη_eval : gridEntropyVars η (φ a₀) (0, 0) = 4 ∧ gridEntropyVars η (φ a₀) (1, 0) = 1 ∧
      gridEntropyVars η (φ a₀) (0, 1) = 3 ∧ gridEntropyVars η (φ a₀) (1, 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [gridEntropyVars_apply, η, shallowWaterEntropyVar_apply_zero,
        shallowWaterEntropyVar_apply_one, cellState_apply, hφ_eval.1, hφ_eval.2.1,
        hφ_eval.2.2.1, hφ_eval.2.2.2, g]; norm_num
  have htse_mem : ∀ α : ℝ, 0 ≤ α → ∀ i : Fin 2,
      cellState (tseMap φ η a₀ α) i ∈ shallowWaterDomain := fun α hα i ↦ by
    rw [mem_shallowWaterDomain_iff, cellState_apply]
    fin_cases i
    · dsimp; rw [tseMap_apply, hφ_eval.1, hη_eval.1]; linarith
    · dsimp; rw [tseMap_apply, hφ_eval.2.2.1, hη_eval.2.2.1]; linarith
  have hJ_eval : J a₀ (0, 0) 0 = -1 / 2 ∧ J a₀ (1, 0) 0 = 1 / 2 ∧
      J a₀ (0, 1) 0 = 1 / 2 ∧ J a₀ (1, 1) 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [J]
      rw [ratQuadJacobian_apply, ratQuadNum_apply, ratQuadDen_apply]
      simp [Matrix.mulVec, dotProduct, H2, H1, uRef, G, a₀]; norm_num
  have hJ_inj : Function.Injective (J a₀).mulVec := fun c₁ c₂ hc ↦ by
    have h0 := congrFun hc (0, 0)
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hJ_eval.1] at h0
    ext k; rw [Fin.fin_one_eq_zero k]; linarith
  have hnot : gridEntropyVars η (φ a₀) ∉ LinearMap.range (J a₀).mulVecLin := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc (0, 0)
    have h1 := congrFun hc (1, 0)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hJ_eval.1, hJ_eval.2.1, hη_eval.1,
      hη_eval.2.1] at h0 h1
    linarith
  have hJhat_inj : Function.Injective (J_hat x₀).mulVec := by
    rw [show J_hat x₀ = tseJacobian (Dη (φ a₀)) (J a₀) (gridEntropyVars η (φ a₀)) 0 from
      tseParamJacobian_snoc Dη J η φ a₀ 0]
    exact (injective_tseJacobian_zero_iff (Dη (φ a₀)) hJ_inj (gridEntropyVars η (φ a₀))).mpr hnot
  have hrank : (J_hat x₀).rank = 2 := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective (J_hat x₀)).mpr hJhat_inj, Fintype.card_fin]
  have hproj : manifoldProjectedEntropyVars Δx η J_hat φ_hat x₀ = gridEntropyVars η (φ a₀) :=
    tse_manifoldProjectedEntropyVars_zero_alpha hΔx Dη J η φ a₀ hJhat_inj
  have hφ_deriv : HasFDerivAt φ ((J (Fin.init x₀)).mulVecLin.toContinuousLinearMap)
      (Fin.init x₀) :=
    hasFDerivAt_ratQuadMap H2 H1 uRef G hH2_symm hG_psd (Fin.init x₀)
  have hinit_x₀ : Fin.init x₀ = a₀ := by simp [x₀]
  have hη_deriv : HasFDerivAt (gridEntropyVars η)
      ((Dη (φ (Fin.init x₀))).mulVecLin.toContinuousLinearMap) (φ (Fin.init x₀)) := by
    rw [hinit_x₀]
    refine hasFDerivAt_gridEntropyVars fun i ↦ ?_
    exact (hasFDerivAt_shallowWaterEntropyVar (g := g) (hφ_mem i)).congr_fderiv (by ext v; rfl)
  have hs_diff : ∀ i : Fin 2, DifferentiableAt ℝ (shallowWaterEntropy g)
      (cellState (φ_hat x₀) i) := fun i ↦ by
    simpa only [φ_hat, x₀, tseParam_snoc_zero] using
      differentiableAt_shallowWaterEntropy (g := g) (hφ_mem i)
  have hs_grad : ∀ i : Fin 2, ∀ v : Fin 2 → ℝ,
      fderiv ℝ (shallowWaterEntropy g) (cellState (φ_hat x₀) i) v =
        η (cellState (φ_hat x₀) i) ⬝ᵥ v := fun i v ↦ by
    simpa only [φ_hat, x₀, tseParam_snoc_zero] using
      fderiv_shallowWaterEntropy_apply (g := g) (hφ_mem i) v
  have hEC := isEntropyConservativeFlux_shallowWaterECFlux g
  have hcons_traj : ∃ (x : ℝ → Fin 2 → ℝ) (x' : Fin 2 → ℝ), x 0 = x₀ ∧ HasDerivAt x x' 0 ∧
      (x' + omegaPlus Δx (J_hat (x 0)) *ᵥ
        (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)) = 0) ∧
      HasDerivAt (fun τ ↦ discreteTotalEntropy Δx (shallowWaterEntropy g) (φ_hat (x τ))) 0 0 := by
    let x' : Fin 2 → ℝ := -(omegaPlus Δx (J_hat x₀) *ᵥ
      (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)))
    let x : ℝ → Fin 2 → ℝ := fun τ ↦ x₀ + τ • x'
    have hx0 : x 0 = x₀ := by simp [x]
    have hx_deriv : HasDerivAt x x' 0 := by
      rw [hasDerivAt_pi]
      intro j
      simpa only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (x' j)).const_add (x₀ j)
    have hrom : x' + omegaPlus Δx (J_hat (x 0)) *ᵥ
        (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)) = 0 := by
      rw [hx0]; simp [x']
    refine ⟨x, x', hx0, hx_deriv, hrom, tse_rom_entropy_conservation hΔx
      (by simpa only [hx0] using hJhat_inj) hEC hx_deriv ?_ ?_ ?_ hφ_mem ?_ ?_ hrom⟩
    · simpa only [hx0] using hφ_deriv
    · simpa only [hx0] using hη_deriv
    · rw [hx0, hproj]
    · simpa only [hx0] using hs_diff
    · simpa only [hx0] using hs_grad
  have hdiss_traj : ∃ (x : ℝ → Fin 2 → ℝ) (x' : Fin 2 → ℝ), x 0 = x₀ ∧ HasDerivAt x x' 0 ∧
      (x' + omegaPlus Δx (J_hat (x 0)) *ᵥ
          (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)) =
        omegaPlus Δx (J_hat (x 0)) *ᵥ (deltaV 2 2 *ᵥ
          ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) *ᵥ (deltaI 2 2 *ᵥ
            manifoldProjectedEntropyVars Δx η J_hat φ_hat (x 0))))) ∧
      HasDerivAt (fun τ ↦ discreteTotalEntropy Δx (shallowWaterEntropy g) (φ_hat (x τ)))
        (-4) 0 ∧ (-4 : ℝ) < 0 := by
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let ηr := manifoldProjectedEntropyVars Δx η J_hat φ_hat x₀
    let x' : Fin 2 → ℝ :=
      -(omegaPlus Δx (J_hat x₀) *ᵥ (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀))) +
        omegaPlus Δx (J_hat x₀) *ᵥ (deltaV 2 2 *ᵥ (D *ᵥ (deltaI 2 2 *ᵥ ηr)))
    let x : ℝ → Fin 2 → ℝ := fun τ ↦ x₀ + τ • x'
    have hx0 : x 0 = x₀ := by simp [x]
    have hx_deriv : HasDerivAt x x' 0 := by
      rw [hasDerivAt_pi]
      intro j
      simpa only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (x' j)).const_add (x₀ j)
    have hrom : x' + omegaPlus Δx (J_hat (x 0)) *ᵥ
        (deltaV 2 2 *ᵥ gridFluxVec (shallowWaterECFlux g) (φ a₀)) =
        omegaPlus Δx (J_hat (x 0)) *ᵥ (deltaV 2 2 *ᵥ (D *ᵥ (deltaI 2 2 *ᵥ
          manifoldProjectedEntropyVars Δx η J_hat φ_hat (x 0)))) := by
      rw [hx0]; dsimp only [x', ηr]; abel
    have hstab := (tse_rom_entropy_stability (D := D) hΔx (by simpa only [hx0] using hJhat_inj)
      hEC Matrix.PosDef.one.posSemidef hx_deriv (by simpa only [hx0] using hφ_deriv)
      (by simpa only [hx0] using hη_deriv) (by rw [hx0, hproj]) hφ_mem
      (by simpa only [hx0] using hs_diff) (by simpa only [hx0] using hs_grad) hrom).1
    have hval : -(deltaI 2 2 *ᵥ manifoldProjectedEntropyVars Δx η J_hat φ_hat (x 0) ⬝ᵥ
        (D *ᵥ (deltaI 2 2 *ᵥ manifoldProjectedEntropyVars Δx η J_hat φ_hat (x 0)))) =
          (-4 : ℝ) := by
      rw [hx0, hproj]
      simp only [D, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        deltaI_mulVec_apply, Fin.isValue]
      have h01 : (0 : Fin 2) + 1 = 1 := rfl
      have h11 : (1 : Fin 2) + 1 = 0 := rfl
      rw [h01, h11, hη_eval.1, hη_eval.2.1, hη_eval.2.2.1, hη_eval.2.2.2]
      norm_num
    rw [hval] at hstab
    exact ⟨x, x', hx0, hx_deriv, hrom, hstab, by norm_num⟩
  exact ⟨hG_pd, hφ_cd, hφ_mem, htse_mem, hJ_inj, hnot, hJhat_inj, hrank, hproj,
    entropyProjError_self Δx (φ a₀), relEntropyProjError_self Δx (φ a₀), hcons_traj, hdiss_traj⟩

end Papers.arxiv_2407_12627
