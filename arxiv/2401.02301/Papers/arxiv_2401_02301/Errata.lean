module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adelina Bärligea, Philipp Hochstaffl, Franz
   Schreier, "A Generalized Variable Projection Algorithm for Least Squares Problems in
   Atmospheric Remote Sensing", arXiv:2401.02301 (v1), https://arxiv.org/abs/2401.02301, DOI:
   https://doi.org/10.3390/math11132839. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02301.ProjectorDerivative
public import Papers.arxiv_2401_02301.MultipleRHS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Compiled Source Statement Discrepancies

Provides explicit compiling counterexamples on genuine carriers under all standing assumptions of
Bärligea, Hochstaffl, and Schreier (`arXiv:2401.02301v1`) for two compiled equation discrepancies:

1. **Appendix `eq:AP15`–`eq:AP17` (lines 648–666)**: `eq:AP15` states `Q₂ᵀ P_Φ = Q₂ᵀ`, conflating
   `P_Φ = Q₁ Q₁ᵀ` with `I_m = Q₁ Q₁ᵀ + Q₂ Q₂ᵀ`; in truth `Q₂ᵀ P_Φ = 0`, which causes the
   right-hand side `-Q₂ᵀ (∂_l Φ) Φ† + Q₂ᵀ (∂_l P_Φ)` of `eq:AP17` to vanish identically even
   when `∂_l(Q₂ᵀ) ≠ 0`.
2. **Section 2.3 `eq:THdz(a)/dalnew` (line 295)**: the `l`-th Jacobian column `∂z(α)/∂α_l` of
   `z(α) ∈ ℝ^{m₁ + ... + m_s}` is written in `ℝ^{(m₁ + ... + m_s)s}` instead of
   `ℝ^{m₁ + ... + m_s}`.

## Main declarations

- `Papers.«arxiv-2401.02301».rotatingPhi`, `Papers.«arxiv-2401.02301».rotatingQ₁`,
  `Papers.«arxiv-2401.02301».rotatingQ₂`, `Papers.«arxiv-2401.02301».rotatingThinQR`: rotating
  orthonormal `2 × 2` QR family (`m = 2`, `n = 1`, `k = 1`, `p = 1`).
- `Papers.«arxiv-2401.02301».erratum_ap15_counterexample`: disproof of `Q₂ᵀ P_Φ = Q₂ᵀ`.
- `Papers.«arxiv-2401.02301».erratum_ap17_counterexample`: disproof of
  `∂₀(Q₂ᵀ) = -Q₂ᵀ (∂₀ Φ) Φ† + Q₂ᵀ (∂₀ P_Φ)`.
- `Papers.«arxiv-2401.02301».erratum_jacobianColumn_ambientDim_ne`: dimensional discrepancy
  `m₀ + m₁ ≠ (m₀ + m₁) * s` for `s = 2`, `m₀ = 1`, `m₁ = 2`.

## Source correspondence

Anchored to `reference.tex` (`arXiv:2401.02301v1`):
- `eq:AP15`, `eq:AP17` (lines 648–666): repaired in `IsThinQR.Q₂_transpose_mul_orthProjPerp`
  (`SingleRHS.lean`) and `partial_Q₂_transpose_eq` (`ProjectorDerivative.lean`).
- `eq:THdz(a)/dalnew` (line 295): repaired in `genVpResidual_partial_eq` (`MultipleRHS.lean`).
-/

namespace Papers.arxiv_2401_02301

open Matrix

attribute [local instance] RCLike.toStarOrderedRing

public section

/-- One-parameter rotating column vector `Φ(α) = (cos α₀, sin α₀)ᵀ ∈ ℝ^{2 × 1}`. -/
noncomputable def rotatingPhi (α : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then Real.cos (α.ofLp 0) else Real.sin (α.ofLp 0)

/-- First orthonormal QR factor `Q₁(α) = Φ(α) ∈ ℝ^{2 × 1}`. -/
noncomputable def rotatingQ₁ (α : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 1) ℝ :=
  rotatingPhi α

/-- Orthogonal complement QR factor `Q₂(α) = (-sin α₀, cos α₀)ᵀ ∈ ℝ^{2 × 1}`. -/
noncomputable def rotatingQ₂ (α : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then -Real.sin (α.ofLp 0) else Real.cos (α.ofLp 0)

/-- Verification that `(Q₁(α), Q₂(α), 1)` is a valid thin QR decomposition of `rotatingPhi α`
for every `α ∈ ℝ¹` (`IsThinQR`). -/
theorem rotatingThinQR (α : EuclideanSpace ℝ (Fin 1)) :
    IsThinQR (rotatingPhi α) (rotatingQ₁ α) (rotatingQ₂ α) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, isUnit_one⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rotatingPhi, rotatingQ₁]
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply_eq, rotatingQ₁, rotatingPhi, ↓reduceIte, one_ne_zero]
    have h := Real.cos_sq_add_sin_sq (α.ofLp 0)
    linarith [sq (Real.cos (α.ofLp 0)), sq (Real.sin (α.ofLp 0))]
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply_eq, rotatingQ₂, ↓reduceIte, one_ne_zero]
    have h := Real.sin_sq_add_cos_sq (α.ofLp 0)
    linarith [sq (Real.sin (α.ofLp 0)), sq (Real.cos (α.ofLp 0))]
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.zero_apply, rotatingQ₂, rotatingQ₁, rotatingPhi, ↓reduceIte, one_ne_zero]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, rotatingQ₁, rotatingQ₂, rotatingPhi]
    · have h := Real.cos_sq_add_sin_sq (α.ofLp 0)
      linarith [sq (Real.cos (α.ofLp 0)), sq (Real.sin (α.ofLp 0))]
    · ring
    · ring
    · have h := Real.sin_sq_add_cos_sq (α.ofLp 0)
      linarith [sq (Real.sin (α.ofLp 0)), sq (Real.cos (α.ofLp 0))]

/-- Counterexample to `eq:AP15`: for the valid thin QR decomposition `rotatingThinQR 0`,
`Q₂(0)ᵀ P_{Φ(0)} ≠ Q₂(0)ᵀ` because `Q₂(0)ᵀ P_{Φ(0)} = 0` while `Q₂(0)ᵀ 0 1 = 1`. -/
theorem erratum_ap15_counterexample :
    (rotatingQ₂ 0)ᵀ * orthProj (rotatingPhi 0) ≠ (rotatingQ₂ 0)ᵀ := by
  rw [(rotatingThinQR 0).Q₂_transpose_mul_orthProj]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [rotatingQ₂] at h01

/-- Differentiability of `rotatingPhi` at `0`. -/
theorem differentiableAt_rotatingPhi_zero : DifferentiableAt ℝ rotatingPhi 0 := by
  change DifferentiableAt ℝ (fun α : EuclideanSpace ℝ (Fin 1) ↦
    fun (i : Fin 2) (j : Fin 1) ↦ rotatingPhi α i j) 0
  rw [differentiableAt_pi]
  intro i
  rw [differentiableAt_pi]
  intro j
  have hcoord : DifferentiableAt ℝ (fun α : EuclideanSpace ℝ (Fin 1) ↦ α.ofLp 0) 0 :=
    (PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
  fin_cases i
  · fin_cases j
    simpa [rotatingPhi] using hcoord.cos
  · fin_cases j
    simpa [rotatingPhi] using hcoord.sin

/-- Differentiability of `rotatingQ₂` at `0`. -/
theorem differentiableAt_rotatingQ₂_zero : DifferentiableAt ℝ rotatingQ₂ 0 := by
  change DifferentiableAt ℝ (fun α : EuclideanSpace ℝ (Fin 1) ↦
    fun (i : Fin 2) (j : Fin 1) ↦ rotatingQ₂ α i j) 0
  rw [differentiableAt_pi]
  intro i
  rw [differentiableAt_pi]
  intro j
  have hcoord : DifferentiableAt ℝ (fun α : EuclideanSpace ℝ (Fin 1) ↦ α.ofLp 0) 0 :=
    (PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
  fin_cases i
  · fin_cases j
    simpa [rotatingQ₂] using hcoord.sin.neg
  · fin_cases j
    simpa [rotatingQ₂] using hcoord.cos

/-- Counterexample to `eq:AP17`: at `α = 0` for the rotating QR family, the literal right-hand
side `-(Q₂(0)ᵀ * ∂₀Φ(0) * Φ(0)†) + Q₂(0)ᵀ * ∂₀P_Φ(0)` of `eq:AP17` vanishes identically,
whereas `∂₀(Q₂ᵀ)(0) ≠ 0` (its `(0, 0)` entry is `-1`). -/
theorem erratum_ap17_counterexample :
    partialMatrix (fun α ↦ (rotatingQ₂ α)ᵀ) 0 0 ≠
      -(rotatingQ₂ 0)ᵀ * partialMatrix rotatingPhi 0 0 * (rotatingPhi 0).pinv +
        (rotatingQ₂ 0)ᵀ * partialMatrix (fun α ↦ orthProj (rotatingPhi α)) 0 0 := by
  have hthin := rotatingThinQR 0
  have hvanish :
      -(rotatingQ₂ 0)ᵀ * partialMatrix rotatingPhi 0 0 * (rotatingPhi 0).pinv +
        (rotatingQ₂ 0)ᵀ * partialMatrix (fun α ↦ orthProj (rotatingPhi α)) 0 0 = 0 := by
    have hq := Q₂_transpose_mul_fderiv_orthProj hthin differentiableAt_rotatingPhi_zero
      (partialDir 1 0)
    simp only [partialMatrix_def]
    rw [hq]
    ext i j
    simp
  rw [hvanish]
  let ev00 : (Fin 1 → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 2 → ℝ) (0 : Fin 1))
  have hd : HasFDerivAt (fun α : EuclideanSpace ℝ (Fin 1) ↦ ev00 ((rotatingQ₂ α)ᵀ))
      (ev00.comp (fderiv ℝ (fun α ↦ (rotatingQ₂ α)ᵀ) 0)) 0 :=
    ev00.hasFDerivAt.comp 0
      (hasFDerivAt_matrix_transpose
        differentiableAt_rotatingQ₂_zero.hasFDerivAt).differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ ↦ t • partialDir 1 0) (partialDir 1 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (partialDir 1 0)
  have hd' : HasDerivAt (fun t : ℝ ↦ ev00 ((rotatingQ₂ (t • partialDir 1 0))ᵀ))
      ((ev00.comp (fderiv ℝ (fun α ↦ (rotatingQ₂ α)ᵀ) 0)) (partialDir 1 0)) 0 := by
    have hd0 : HasFDerivAt (fun α : EuclideanSpace ℝ (Fin 1) ↦ ev00 ((rotatingQ₂ α)ᵀ))
        (ev00.comp (fderiv ℝ (fun α ↦ (rotatingQ₂ α)ᵀ) 0)) ((0 : ℝ) • partialDir 1 0) := by
      simpa using hd
    exact hd0.comp_hasDerivAt 0 hpath
  have hfun : (fun t : ℝ ↦ ev00 ((rotatingQ₂ (t • partialDir 1 0))ᵀ)) =
      fun t : ℝ ↦ -Real.sin t := by
    ext t
    change ((rotatingQ₂ (t • partialDir 1 0))ᵀ) 0 0 = -Real.sin t
    simp [rotatingQ₂, partialDir_def]
  rw [hfun] at hd'
  have heval00 : partialMatrix (fun α ↦ (rotatingQ₂ α)ᵀ) 0 0 0 0 = -1 := by
    have hsin : HasDerivAt (fun t : ℝ ↦ -Real.sin t) (-1) 0 := by
      convert (Real.hasDerivAt_sin 0).neg using 1
      simp
    exact hd'.unique hsin
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [heval00] at h00

/-- Dimensional discrepancy in `eq:THdz(a)/dalnew` (line 295): for `s = 2` datasets of lengths
`m₀ = 1` and `m₁ = 2`, the stacked `l`-th Jacobian column `∂z(α)/∂α_l` has ambient dimension
`m₀ + m₁ = 3`, whereas `eq:THdz(a)/dalnew` writes `(m₀ + m₁) * s = 6`. -/
theorem erratum_jacobianColumn_ambientDim_ne :
    let m : Fin 2 → ℕ := ![1, 2]
    (∑ k : Fin 2, m k) ≠ (∑ k : Fin 2, m k) * 2 := by
  decide

end

end Papers.arxiv_2401_02301
