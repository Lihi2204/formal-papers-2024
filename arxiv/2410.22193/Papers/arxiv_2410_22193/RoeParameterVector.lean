

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v3, https://arxiv.org/abs/2410.22193v3,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22193.HyperbolicSystems

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Straight-Line Jacobian Integration and Roe Parameter-Vector Linearization

Formalization of straight-line Jacobian averaging, general Roe parameter-vector linearization, and
the concrete 2D quadratic Roe parameter map from Appendix B (`\label{app:linRiem}`,
`\label{app:RoeLin}`) and Appendices C.3–C.4 (`\label{eq:SWroe1}`, `\label{eq:Proe1}`) of
Patsatzis, di Bernardo, Russo, and Siettos (*GoRINNs*, `arXiv:2410.22193`).

1. **Straight-line Jacobian integration** (`\label{app:linRiem}`):
   `lineAvgJacobian`, the vector fundamental-theorem-of-calculus identity
   `lineAvgJacobian_mulVec` (`f qr - f ql = lineAvgJacobian f ql qr *ᵥ (qr - ql)`), and
   diagonal consistency convergence `tendsto_lineAvgJacobian`.
2. **General Roe parameter-vector linearization** (`\label{app:RoeLin}`, `\eqref{eq:Roe1}`,
   `\eqref{eq:Roe2}`): chain-rule composition `jacobianMatrix_comp`, averaged parameter-Jacobian
   matrices `roeParamB` and `roeParamC` with exact jump identities `roeParamB_mulVec` and
   `roeParamC_mulVec`, the Roe matrix `roeParamMatrix = roeParamC * roeParamB⁻¹`, the Roe
   Rankine–Hugoniot theorem `roeParamMatrix_mulVec` (`satisfiesRankineHugoniotOn_roeParamMatrix`),
   and the Roe consistency theorem `tendsto_roeParamMatrix` (`isRoeConsistentOn_roeParamMatrix`).
3. **2D quadratic Roe parameter map** (`\eqref{eq:SWroe1}`, `\eqref{eq:Proe1}`):
   `quadStateParam q = (√(q₀), q₁ / √(q₀))`, `quadParamInverse z = (z₀², z₀ z₁)`, mutual-inverse
   laws on `{q | 0 < q 0}` and `{z | 0 < z 0}` (with boundary non-invertibility witness at
   `q₀ = 0`), continuity on `{q | 0 < q 0}`, global `C^ω` smoothness of `quadParamInverse`, exact
   Jacobian `jacobianMatrix_quadParamInverse`, closed-form integral `roeParamB_quadParamInverse`,
   strictly positive determinant `det_roeParamB_quadParamInverse` and explicit inverse
   `inv_roeParamB_quadParamInverse`, Roe velocity average `quadStateParam_avg_ratio`, and concrete
   non-vacuity witnesses on `(1, 2)` and `(4, 6)`.

## Main declarations

- **Straight-line Jacobian integration**:
  `Papers.«arxiv-2410.22193».lineAvgJacobian`,
  `Papers.«arxiv-2410.22193».lineAvgJacobian_def`,
  `Papers.«arxiv-2410.22193».lineAvgJacobian_apply`,
  `Papers.«arxiv-2410.22193».lineAvgJacobian_self`,
  `Papers.«arxiv-2410.22193».lineAvgJacobian_linear`,
  `Papers.«arxiv-2410.22193».lineAvgJacobian_mulVec`,
  `Papers.«arxiv-2410.22193».tendsto_lineAvgJacobian`.
- **Roe parameter-vector linearization**:
  `Papers.«arxiv-2410.22193».jacobianMatrix_comp`,
  `Papers.«arxiv-2410.22193».roeParamB`,
  `Papers.«arxiv-2410.22193».roeParamB_def`,
  `Papers.«arxiv-2410.22193».roeParamB_apply`,
  `Papers.«arxiv-2410.22193».roeParamB_self`,
  `Papers.«arxiv-2410.22193».roeParamB_mulVec`,
  `Papers.«arxiv-2410.22193».roeParamC`,
  `Papers.«arxiv-2410.22193».roeParamC_def`,
  `Papers.«arxiv-2410.22193».roeParamC_apply`,
  `Papers.«arxiv-2410.22193».roeParamC_self`,
  `Papers.«arxiv-2410.22193».roeParamC_mulVec`,
  `Papers.«arxiv-2410.22193».roeParamMatrix`,
  `Papers.«arxiv-2410.22193».roeParamMatrix_def`,
  `Papers.«arxiv-2410.22193».roeParamMatrix_apply`,
  `Papers.«arxiv-2410.22193».roeParamMatrix_self`,
  `Papers.«arxiv-2410.22193».roeParamMatrix_mulVec`,
  `Papers.«arxiv-2410.22193».satisfiesRankineHugoniotOn_roeParamMatrix`,
  `Papers.«arxiv-2410.22193».tendsto_roeParamMatrix`,
  `Papers.«arxiv-2410.22193».isRoeConsistentOn_roeParamMatrix`,
  `Papers.«arxiv-2410.22193».isRoeMatrixOn_roeParamMatrix`.
- **2D quadratic parameter map and witnesses**:
  `Papers.«arxiv-2410.22193».quadStateParam`,
  `Papers.«arxiv-2410.22193».quadStateParam_def`,
  `Papers.«arxiv-2410.22193».quadStateParam_apply`,
  `Papers.«arxiv-2410.22193».quadParamInverse`,
  `Papers.«arxiv-2410.22193».quadParamInverse_def`,
  `Papers.«arxiv-2410.22193».quadParamInverse_apply`,
  `Papers.«arxiv-2410.22193».quadParamInverse_quadStateParam`,
  `Papers.«arxiv-2410.22193».quadStateParam_quadParamInverse`,
  `Papers.«arxiv-2410.22193».quadParamInverse_quadStateParam_zero_ne`,
  `Papers.«arxiv-2410.22193».continuousAt_quadStateParam`,
  `Papers.«arxiv-2410.22193».continuousOn_quadStateParam`,
  `Papers.«arxiv-2410.22193».contDiff_quadParamInverse`,
  `Papers.«arxiv-2410.22193».contDiffAt_quadParamInverse`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_quadParamInverse`,
  `Papers.«arxiv-2410.22193».det_jacobianMatrix_quadParamInverse`,
  `Papers.«arxiv-2410.22193».isUnit_det_jacobianMatrix_quadParamInverse`,
  `Papers.«arxiv-2410.22193».roeParamB_quadParamInverse`,
  `Papers.«arxiv-2410.22193».det_roeParamB_quadParamInverse`,
  `Papers.«arxiv-2410.22193».det_roeParamB_quadParamInverse_pos`,
  `Papers.«arxiv-2410.22193».isUnit_det_roeParamB_quadParamInverse`,
  `Papers.«arxiv-2410.22193».inv_roeParamB_quadParamInverse`,
  `Papers.«arxiv-2410.22193».quadStateParam_avg_ratio`,
  `Papers.«arxiv-2410.22193».quadStateParam_roeParamB_witness`,
  `Papers.«arxiv-2410.22193».quadStateParam_roeParamMatrix_witness`.

## Source correspondence

- `template2.tex` (`arXiv:2410.22193`):
  - Appendix B (`\label{app:linRiem}`, lines 807–810): `lineAvgJacobian`,
    `lineAvgJacobian_mulVec`, `tendsto_lineAvgJacobian`.
  - Appendix B.1 (`\label{app:RoeLin}`, `\label{eq:Roe1}`, `\label{eq:Roe2}`, lines 813–826):
    `roeParamB`, `roeParamC`, `roeParamMatrix`, `roeParamB_mulVec`, `roeParamC_mulVec`,
    `roeParamMatrix_mulVec`, `tendsto_roeParamMatrix`.
  - Appendix C.3 (`\label{eq:SWroe1}`, lines 944–978) and Appendix C.4 (`\label{eq:Proe1}`,
    lines 1161–1168): `quadStateParam`, `quadParamInverse`, `quadParamInverse_quadStateParam`,
    `quadStateParam_quadParamInverse`, `jacobianMatrix_quadParamInverse`,
    `roeParamB_quadParamInverse`, `det_roeParamB_quadParamInverse`,
    `inv_roeParamB_quadParamInverse`, `quadStateParam_avg_ratio`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2410_22193

/-! ### 1. Straight-Line Jacobian Integration -/

section LineAvgJacobian

/-- Entrywise straight-line integral average of the Jacobian matrix `jacobianMatrix f` along the
affine segment `ξ ↦ ql + ξ • (qr - ql)` for `ξ ∈ [0, 1]`. -/
def lineAvgJacobian {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (ql qr : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ in (0 : ℝ)..1, jacobianMatrix f (ql + ξ • (qr - ql)) i j

/-- Equational unfolding of `lineAvgJacobian`. -/
theorem lineAvgJacobian_def {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (ql qr : Fin D → ℝ) :
    lineAvgJacobian f ql qr =
      Matrix.of fun i j ↦ ∫ ξ in (0 : ℝ)..1, jacobianMatrix f (ql + ξ • (qr - ql)) i j :=
  rfl

/-- Entrywise evaluation of `lineAvgJacobian` in simp normal form. -/
@[simp, grind =]
theorem lineAvgJacobian_apply {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (ql qr : Fin D → ℝ)
    (i j : Fin D) :
    lineAvgJacobian f ql qr i j =
      ∫ ξ in (0 : ℝ)..1, fderiv ℝ f (ql + ξ • (qr - ql)) (Pi.single j 1) i := by
  simp [lineAvgJacobian_def]

/-- Diagonal evaluation of `lineAvgJacobian`: when `ql = qr = q`, the line integral collapses to
`jacobianMatrix f q`. -/
@[simp]
theorem lineAvgJacobian_self {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (q : Fin D → ℝ) :
    lineAvgJacobian f q q = jacobianMatrix f q := by
  ext i j
  simp

/-- Straight-line Jacobian average of a linear flux `v ↦ A *ᵥ v` is identically `A`. -/
@[simp]
theorem lineAvgJacobian_linear {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (ql qr : Fin D → ℝ) :
    lineAvgJacobian (fun v ↦ A *ᵥ v) ql qr = A := by
  ext i j
  rw [lineAvgJacobian_def, Matrix.of_apply]
  simp_rw [jacobianMatrix_linear]
  simp

private lemma continuousOn_jacobianMatrix_segment {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)}
    {ql qr : Fin D → ℝ} (hf : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (ql + ξ • (qr - ql)))
    (i j : Fin D) :
    ContinuousOn (fun ξ : ℝ ↦ jacobianMatrix f (ql + ξ • (qr - ql)) i j) (Icc (0 : ℝ) 1) := by
  intro ξ hξ
  have hcont_seg : ContinuousAt (fun τ : ℝ ↦ ql + τ • (qr - ql)) ξ := by
    fun_prop
  have hcont_jac : ContinuousAt (jacobianMatrix f) (ql + ξ • (qr - ql)) :=
    continuousAt_jacobianMatrix_of_contDiffAt (hf ξ hξ)
  have hcomp : ContinuousAt (fun τ : ℝ ↦ jacobianMatrix f (ql + τ • (qr - ql))) ξ :=
    ContinuousAt.comp (g := jacobianMatrix f) (f := fun τ : ℝ ↦ ql + τ • (qr - ql))
      hcont_jac hcont_seg
  have hev : ContinuousAt (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i j)
      (jacobianMatrix f (ql + ξ • (qr - ql))) :=
    (continuous_apply j).continuousAt.comp (continuous_apply i).continuousAt
  exact (ContinuousAt.comp (g := fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i j)
    (f := fun τ : ℝ ↦ jacobianMatrix f (ql + τ • (qr - ql))) hev hcomp).continuousWithinAt

/-- Vector fundamental-theorem-of-calculus identity along a straight line:
if `f` is `C¹` at every point of the closed segment `[ql, qr]`, then
`lineAvgJacobian f ql qr *ᵥ (qr - ql) = f qr - f ql`. -/
theorem lineAvgJacobian_mulVec {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {ql qr : Fin D → ℝ}
    (hf : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (ql + ξ • (qr - ql))) :
    lineAvgJacobian f ql qr *ᵥ (qr - ql) = f qr - f ql := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin D)),
      IntervalIntegrable (fun ξ : ℝ ↦ jacobianMatrix f (ql + ξ • (qr - ql)) i j *
        (qr j - ql j)) MeasureTheory.volume 0 1 := by
    intro j _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (continuousOn_jacobianMatrix_segment hf i j).mul continuousOn_const
  have hsum_eq :
      (∑ j : Fin D, lineAvgJacobian f ql qr i j * (qr j - ql j)) =
        ∫ ξ in (0 : ℝ)..1, ∑ j : Fin D,
          jacobianMatrix f (ql + ξ • (qr - ql)) i j * (qr j - ql j) := by
    rw [intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lineAvgJacobian_def, Matrix.of_apply]
    simp
  rw [hsum_eq]
  have hmulvec :
      (fun ξ : ℝ ↦ ∑ j : Fin D, jacobianMatrix f (ql + ξ • (qr - ql)) i j * (qr j - ql j)) =
        fun ξ : ℝ ↦ fderiv ℝ f (ql + ξ • (qr - ql)) (qr - ql) i := by
    ext ξ
    have hmv := congr_fun (jacobianMatrix_mulVec f (ql + ξ • (qr - ql)) (qr - ql)) i
    simpa [Matrix.mulVec, dotProduct, Pi.sub_apply] using hmv
  rw [hmulvec]
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ f (ql + τ • (qr - ql)) i)
        (fderiv ℝ f (ql + ξ • (qr - ql)) (qr - ql) i) ξ := by
    intro ξ hξ
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hξ
    have hline : HasDerivAt (fun τ : ℝ ↦ ql + τ • (qr - ql)) (qr - ql) ξ := by
      have h := (hasDerivAt_const ξ ql).fun_add ((hasDerivAt_id ξ).smul_const (qr - ql))
      simpa using h
    have hfdiff : DifferentiableAt ℝ f (ql + ξ • (qr - ql)) :=
      (hf ξ hξ).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun τ : ℝ ↦ f (ql + τ • (qr - ql)))
        (fderiv ℝ f (ql + ξ • (qr - ql)) (qr - ql)) ξ :=
      hfdiff.hasFDerivAt.comp_hasDerivAt ξ hline
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      ξ hcomp
  have hint_deriv : IntervalIntegrable
      (fun ξ : ℝ ↦ fderiv ℝ f (ql + ξ • (qr - ql)) (qr - ql) i) MeasureTheory.volume 0 1 := by
    rw [← hmulvec]
    convert IntervalIntegrable.sum Finset.univ hint using 1
    ext ξ
    simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  simpa using hftc

/-- Diagonal consistency of `lineAvgJacobian`: if `f` is `C¹` at `qHat`,
then `lineAvgJacobian f p.1 p.2 → jacobianMatrix f qHat` as `(p.1, p.2) → (qHat, qHat)`. -/
theorem tendsto_lineAvgJacobian {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {qHat : Fin D → ℝ}
    (hf : ContDiffAt ℝ 1 f qHat) :
    Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ lineAvgJacobian f p.1 p.2)
      (nhds (qHat, qHat)) (nhds (jacobianMatrix f qHat)) := by
  change Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ fun i j ↦ lineAvgJacobian f p.1 p.2 i j)
    (nhds (qHat, qHat)) (nhds (fun i j ↦ jacobianMatrix f qHat i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_c1 : ∀ᶠ y in nhds qHat, ContDiffAt ℝ 1 f y :=
    hf.eventually (by decide)
  have hcont_jac : ContinuousAt (jacobianMatrix f) qHat :=
    continuousAt_jacobianMatrix_of_contDiffAt hf
  have hev : Continuous (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hcont_entry : ContinuousAt (fun y : Fin D → ℝ ↦ jacobianMatrix f y i j) qHat :=
    hev.continuousAt.comp (f := jacobianMatrix f) hcont_jac
  have hball_close : ∀ᶠ y in nhds qHat,
      dist (jacobianMatrix f y i j) (jacobianMatrix f qHat i j) < ε / 2 :=
    hcont_entry (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hev_c1.and hball_close)
  rw [nhds_prod_eq, Filter.eventually_prod_iff]
  refine ⟨fun x ↦ x ∈ Metric.ball qHat δ, Metric.ball_mem_nhds qHat hδ_pos,
    fun y ↦ y ∈ Metric.ball qHat δ, Metric.ball_mem_nhds qHat hδ_pos, ?_⟩
  intro ql hql qr hqr
  have hseg_mem : ∀ ξ ∈ Icc (0 : ℝ) 1, ql + ξ • (qr - ql) ∈ Metric.ball qHat δ :=
    fun ξ hξ ↦ (convex_ball qHat δ).add_smul_sub_mem hql hqr hξ
  have hseg_c1 : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (ql + ξ • (qr - ql)) :=
    fun ξ hξ ↦ (hδ (hseg_mem ξ hξ)).1
  have hint_f : IntervalIntegrable (fun ξ : ℝ ↦ jacobianMatrix f (ql + ξ • (qr - ql)) i j)
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact continuousOn_jacobianMatrix_segment hseg_c1 i j
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ jacobianMatrix f qHat i j)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hsub_int :
      lineAvgJacobian f ql qr i j - jacobianMatrix f qHat i j =
        ∫ ξ in (0 : ℝ)..1,
          (jacobianMatrix f (ql + ξ • (qr - ql)) i j - jacobianMatrix f qHat i j) := by
    rw [lineAvgJacobian_def, Matrix.of_apply, intervalIntegral.integral_sub hint_f hint_c]
    simp
  have hbound : ∀ ξ ∈ Set.uIoc (0 : ℝ) 1,
      ‖jacobianMatrix f (ql + ξ • (qr - ql)) i j - jacobianMatrix f qHat i j‖ ≤ ε / 2 := by
    intro ξ hξ
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hξ
    have hdist := (hδ (hseg_mem ξ (Set.Ioc_subset_Icc_self hξ))).2
    rw [Real.dist_eq] at hdist
    exact (le_of_lt hdist)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [← hsub_int, Real.norm_eq_abs, ← Real.dist_eq] at hnorm
  have hlt : (ε / 2) * |(1 : ℝ) - 0| < ε := by
    norm_num
    exact hε
  exact lt_of_le_of_lt hnorm hlt

end LineAvgJacobian

/-! ### 2. General Roe Parameter-Vector Linearization -/

section RoeParameterLinearization

/-- Chain rule for Jacobian matrices: if `u` is differentiable at `z` and `f` is differentiable at
`u z`, then `jacobianMatrix (f ∘ u) z = jacobianMatrix f (u z) * jacobianMatrix u z`. -/
theorem jacobianMatrix_comp {D : ℕ} {f u : (Fin D → ℝ) → (Fin D → ℝ)} {z : Fin D → ℝ}
    (hf : DifferentiableAt ℝ f (u z)) (hu : DifferentiableAt ℝ u z) :
    jacobianMatrix (f ∘ u) z = jacobianMatrix f (u z) * jacobianMatrix u z := by
  rw [jacobianMatrix_def, jacobianMatrix_def, jacobianMatrix_def, fderiv_comp z hf hu]
  rw [← LinearMap.toMatrix_comp (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin D))
    (Pi.basisFun ℝ (Fin D))]
  rfl

/-- Parameter-to-state averaged Jacobian matrix `B̂(zl, zr) = ∫₀¹ ∂_z u(z(ξ)) dξ` along the
straight line `z(ξ) = zl + ξ (zr - zl)`. -/
def roeParamB {D : ℕ} (u : (Fin D → ℝ) → (Fin D → ℝ)) (zl zr : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  lineAvgJacobian u zl zr

/-- Equational unfolding of `roeParamB`. -/
theorem roeParamB_def {D : ℕ} (u : (Fin D → ℝ) → (Fin D → ℝ)) (zl zr : Fin D → ℝ) :
    roeParamB u zl zr = lineAvgJacobian u zl zr :=
  rfl

/-- Entrywise evaluation of `roeParamB` in simp normal form. -/
@[simp, grind =]
theorem roeParamB_apply {D : ℕ} (u : (Fin D → ℝ) → (Fin D → ℝ)) (zl zr : Fin D → ℝ)
    (i j : Fin D) :
    roeParamB u zl zr i j =
      ∫ ξ in (0 : ℝ)..1, fderiv ℝ u (zl + ξ • (zr - zl)) (Pi.single j 1) i := by
  simp [roeParamB_def]

/-- Diagonal evaluation of `roeParamB`: `roeParamB u z z = jacobianMatrix u z`. -/
theorem roeParamB_self {D : ℕ} (u : (Fin D → ℝ) → (Fin D → ℝ)) (z : Fin D → ℝ) :
    roeParamB u z z = jacobianMatrix u z :=
  lineAvgJacobian_self u z

/-- State jump identity for `roeParamB`: if `u` is `C¹` along `[zl, zr]`,
then `roeParamB u zl zr *ᵥ (zr - zl) = u zr - u zl`. -/
theorem roeParamB_mulVec {D : ℕ} {u : (Fin D → ℝ) → (Fin D → ℝ)} {zl zr : Fin D → ℝ}
    (hu : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (zl + ξ • (zr - zl))) :
    roeParamB u zl zr *ᵥ (zr - zl) = u zr - u zl :=
  lineAvgJacobian_mulVec hu

/-- Parameter-to-flux averaged Jacobian matrix `Ĉ(zl, zr) = ∫₀¹ ∂_z (f ∘ u)(z(ξ)) dξ` along the
straight line `z(ξ) = zl + ξ (zr - zl)`. -/
def roeParamC {D : ℕ} (f u : (Fin D → ℝ) → (Fin D → ℝ)) (zl zr : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  lineAvgJacobian (f ∘ u) zl zr

/-- Equational unfolding of `roeParamC`. -/
theorem roeParamC_def {D : ℕ} (f u : (Fin D → ℝ) → (Fin D → ℝ)) (zl zr : Fin D → ℝ) :
    roeParamC f u zl zr = lineAvgJacobian (f ∘ u) zl zr :=
  rfl

/-- Entrywise evaluation of `roeParamC` in simp normal form. -/
@[simp, grind =]
theorem roeParamC_apply {D : ℕ} (f u : (Fin D → ℝ) → (Fin D → ℝ)) (zl zr : Fin D → ℝ)
    (i j : Fin D) :
    roeParamC f u zl zr i j =
      ∫ ξ in (0 : ℝ)..1, fderiv ℝ (f ∘ u) (zl + ξ • (zr - zl)) (Pi.single j 1) i := by
  simp [roeParamC_def]

/-- Diagonal evaluation of `roeParamC`: `roeParamC f u z z = jacobianMatrix (f ∘ u) z`. -/
theorem roeParamC_self {D : ℕ} (f u : (Fin D → ℝ) → (Fin D → ℝ)) (z : Fin D → ℝ) :
    roeParamC f u z z = jacobianMatrix (f ∘ u) z :=
  lineAvgJacobian_self (f ∘ u) z

/-- Flux jump identity for `roeParamC`: if `f ∘ u` is `C¹` along `[zl, zr]`,
then `roeParamC f u zl zr *ᵥ (zr - zl) = f (u zr) - f (u zl)`. -/
theorem roeParamC_mulVec {D : ℕ} {f u : (Fin D → ℝ) → (Fin D → ℝ)} {zl zr : Fin D → ℝ}
    (hfu : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (f ∘ u) (zl + ξ • (zr - zl))) :
    roeParamC f u zl zr *ᵥ (zr - zl) = f (u zr) - f (u zl) :=
  lineAvgJacobian_mulVec hfu

/-- Roe linearized matrix constructed from a parameter map `z : (Fin D → ℝ) → (Fin D → ℝ)` and
its state recovery map `u : (Fin D → ℝ) → (Fin D → ℝ)` via
`Â(ql, qr) = Ĉ(z ql, z qr) * B̂(z ql, z qr)⁻¹`. -/
def roeParamMatrix {D : ℕ} (f u z : (Fin D → ℝ) → (Fin D → ℝ)) (ql qr : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  roeParamC f u (z ql) (z qr) * (roeParamB u (z ql) (z qr))⁻¹

/-- Equational unfolding of `roeParamMatrix`. -/
theorem roeParamMatrix_def {D : ℕ} (f u z : (Fin D → ℝ) → (Fin D → ℝ)) (ql qr : Fin D → ℝ) :
    roeParamMatrix f u z ql qr =
      roeParamC f u (z ql) (z qr) * (roeParamB u (z ql) (z qr))⁻¹ :=
  rfl

/-- Evaluation formula for `roeParamMatrix`. -/
@[simp, grind =]
theorem roeParamMatrix_apply {D : ℕ} (f u z : (Fin D → ℝ) → (Fin D → ℝ)) (ql qr : Fin D → ℝ) :
    roeParamMatrix f u z ql qr =
      roeParamC f u (z ql) (z qr) * (roeParamB u (z ql) (z qr))⁻¹ :=
  rfl

/-- Diagonal evaluation of `roeParamMatrix`: at `ql = qr = q`, if `u (z q) = q`, `f` is
differentiable at `q`, `u` is differentiable at `z q`, and `jacobianMatrix u (z q)` is invertible,
then `roeParamMatrix f u z q q = jacobianMatrix f q`. -/
theorem roeParamMatrix_self {D : ℕ} {f u z : (Fin D → ℝ) → (Fin D → ℝ)} {q : Fin D → ℝ}
    (hq : u (z q) = q) (hf : DifferentiableAt ℝ f q) (hu : DifferentiableAt ℝ u (z q))
    (hdet : IsUnit (jacobianMatrix u (z q)).det) :
    roeParamMatrix f u z q q = jacobianMatrix f q := by
  rw [roeParamMatrix_def, roeParamC_self, roeParamB_self]
  have hf_uz : DifferentiableAt ℝ f (u (z q)) := by
    rw [hq]
    exact hf
  have hcomp : jacobianMatrix (f ∘ u) (z q) = jacobianMatrix f q * jacobianMatrix u (z q) := by
    rw [jacobianMatrix_comp hf_uz hu, hq]
  rw [hcomp, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]

/-- **Roe Rankine–Hugoniot theorem**: if `u (z ql) = ql`, `u (z qr) = qr`,
`u` and `f ∘ u` are `C¹` along the straight line `[z ql, z qr]`, and `roeParamB u (z ql) (z qr)`
is invertible (`IsUnit det`), then `roeParamMatrix f u z ql qr *ᵥ (qr - ql) = f qr - f ql`. -/
theorem roeParamMatrix_mulVec {D : ℕ} {f u z : (Fin D → ℝ) → (Fin D → ℝ)} {ql qr : Fin D → ℝ}
    (hql : u (z ql) = ql) (hqr : u (z qr) = qr)
    (hu : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (z ql + ξ • (z qr - z ql)))
    (hfu : ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (f ∘ u) (z ql + ξ • (z qr - z ql)))
    (hdet : IsUnit (roeParamB u (z ql) (z qr)).det) :
    roeParamMatrix f u z ql qr *ᵥ (qr - ql) = f qr - f ql := by
  have hB : roeParamB u (z ql) (z qr) *ᵥ (z qr - z ql) = qr - ql := by
    simpa [hql, hqr] using roeParamB_mulVec hu
  have hC : roeParamC f u (z ql) (z qr) *ᵥ (z qr - z ql) = f qr - f ql := by
    simpa [hql, hqr] using roeParamC_mulVec hfu
  calc roeParamMatrix f u z ql qr *ᵥ (qr - ql)
      = (roeParamC f u (z ql) (z qr) * (roeParamB u (z ql) (z qr))⁻¹) *ᵥ
          (roeParamB u (z ql) (z qr) *ᵥ (z qr - z ql)) := by
        rw [roeParamMatrix_def, hB]
    _ = roeParamC f u (z ql) (z qr) *ᵥ
          (((roeParamB u (z ql) (z qr))⁻¹ * roeParamB u (z ql) (z qr)) *ᵥ (z qr - z ql)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = roeParamC f u (z ql) (z qr) *ᵥ (z qr - z ql) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = f qr - f ql := hC

/-- Domain-level Rankine–Hugoniot condition (`SatisfiesRankineHugoniotOn`) for `roeParamMatrix`
on `U`. -/
theorem satisfiesRankineHugoniotOn_roeParamMatrix {D : ℕ}
    {f u z : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    (hinv : ∀ q ∈ U, u (z q) = q)
    (hu : ∀ ql ∈ U, ∀ qr ∈ U,
      ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (z ql + ξ • (z qr - z ql)))
    (hfu : ∀ ql ∈ U, ∀ qr ∈ U,
      ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (f ∘ u) (z ql + ξ • (z qr - z ql)))
    (hdet : ∀ ql ∈ U, ∀ qr ∈ U, IsUnit (roeParamB u (z ql) (z qr)).det) :
    SatisfiesRankineHugoniotOn f U (roeParamMatrix f u z) := by
  rw [satisfiesRankineHugoniotOn_iff]
  intro ql hql qr hqr
  exact roeParamMatrix_mulVec (hinv ql hql) (hinv qr hqr) (hu ql hql qr hqr)
    (hfu ql hql qr hqr) (hdet ql hql qr hqr)

/-- **Roe consistency theorem**: if `z` is continuous within `U` at `qHat`,
`u` and `f ∘ u` are `C¹` at `z qHat`, `u (z qHat) = qHat`, `f` is differentiable at `qHat`, and
`jacobianMatrix u (z qHat)` is invertible (`IsUnit det`), then `roeParamMatrix f u z p.1 p.2`
converges to `jacobianMatrix f qHat` as `(p.1, p.2) → (qHat, qHat)` within `U ×ˢ U`. -/
theorem tendsto_roeParamMatrix {D : ℕ} {f u z : (Fin D → ℝ) → (Fin D → ℝ)}
    {U : Set (Fin D → ℝ)} {qHat : Fin D → ℝ}
    (hz : ContinuousWithinAt z U qHat)
    (hu : ContDiffAt ℝ 1 u (z qHat))
    (hfu : ContDiffAt ℝ 1 (f ∘ u) (z qHat))
    (huz : u (z qHat) = qHat)
    (hf : DifferentiableAt ℝ f qHat)
    (hdet : IsUnit (jacobianMatrix u (z qHat)).det) :
    Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ roeParamMatrix f u z p.1 p.2)
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (jacobianMatrix f qHat)) := by
  have hz_pair := hz.prodMap hz
  have hC_lim := (tendsto_lineAvgJacobian hfu).comp hz_pair
  have hB_lim := (tendsto_lineAvgJacobian hu).comp hz_pair
  have hdet_ne : (jacobianMatrix u (z qHat)).det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  have hring_inv : ContinuousAt (Ring.inverse : ℝ → ℝ) (jacobianMatrix u (z qHat)).det := by
    have hinv_eq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [hinv_eq]
    exact continuousAt_inv₀ hdet_ne
  have hmat_inv : ContinuousAt Inv.inv (jacobianMatrix u (z qHat)) :=
    continuousAt_matrix_inv (jacobianMatrix u (z qHat)) hring_inv
  have hBinv_lim := hmat_inv.tendsto.comp hB_lim
  have hprod_lim := hC_lim.mul hBinv_lim
  have hf_uz : DifferentiableAt ℝ f (u (z qHat)) := by
    rw [huz]
    exact hf
  have hcomp :
      jacobianMatrix (f ∘ u) (z qHat) * (jacobianMatrix u (z qHat))⁻¹ = jacobianMatrix f qHat := by
    rw [jacobianMatrix_comp hf_uz (hu.differentiableAt one_ne_zero), huz, mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, mul_one]
  rw [hcomp] at hprod_lim
  simp_rw [roeParamMatrix_def, roeParamC_def, roeParamB_def]
  exact hprod_lim

/-- Domain-level Roe consistency (`IsRoeConsistentOn`) for `roeParamMatrix` on `U`. -/
theorem isRoeConsistentOn_roeParamMatrix {D : ℕ}
    {f u z : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    (hz : ∀ q ∈ U, ContinuousWithinAt z U q)
    (hu : ∀ q ∈ U, ContDiffAt ℝ 1 u (z q))
    (hfu : ∀ q ∈ U, ContDiffAt ℝ 1 (f ∘ u) (z q))
    (huz : ∀ q ∈ U, u (z q) = q)
    (hf : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hdet : ∀ q ∈ U, IsUnit (jacobianMatrix u (z q)).det) :
    IsRoeConsistentOn f U (roeParamMatrix f u z) := by
  rw [isRoeConsistentOn_iff]
  intro qHat hq
  exact tendsto_roeParamMatrix (hz qHat hq) (hu qHat hq) (hfu qHat hq)
    (huz qHat hq) (hf qHat hq) (hdet qHat hq)

/-- Full Roe matrix theorem (`IsRoeMatrixOn`) for `roeParamMatrix` on `U` given hyperbolicity of
the resulting linearized matrices. -/
theorem isRoeMatrixOn_roeParamMatrix {D : ℕ}
    {f u z : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    (hz : ∀ q ∈ U, ContinuousWithinAt z U q)
    (hu_pt : ∀ q ∈ U, ContDiffAt ℝ 1 u (z q))
    (hfu_pt : ∀ q ∈ U, ContDiffAt ℝ 1 (f ∘ u) (z q))
    (huz : ∀ q ∈ U, u (z q) = q)
    (hf : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hdet_pt : ∀ q ∈ U, IsUnit (jacobianMatrix u (z q)).det)
    (hhyp : IsRoeHyperbolicOn U (roeParamMatrix f u z))
    (hu_seg : ∀ ql ∈ U, ∀ qr ∈ U,
      ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (z ql + ξ • (z qr - z ql)))
    (hfu_seg : ∀ ql ∈ U, ∀ qr ∈ U,
      ∀ ξ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (f ∘ u) (z ql + ξ • (z qr - z ql)))
    (hdet_seg : ∀ ql ∈ U, ∀ qr ∈ U, IsUnit (roeParamB u (z ql) (z qr)).det) :
    IsRoeMatrixOn f U (roeParamMatrix f u z) := by
  rw [isRoeMatrixOn_iff]
  exact ⟨isRoeConsistentOn_roeParamMatrix hz hu_pt hfu_pt huz hf hdet_pt, hhyp,
    satisfiesRankineHugoniotOn_roeParamMatrix huz hu_seg hfu_seg hdet_seg⟩

end RoeParameterLinearization

/-! ### 3. Concrete 2D Roe Quadratic Parameter Map -/

section QuadraticParameterMap

/-- Concrete 2D Roe quadratic parameter map `z(q) = (√(q₀), q₁ / √(q₀))` for hyperbolic
systems with quadratic momentum convection. -/
def quadStateParam (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then Real.sqrt (q 0) else q 1 / Real.sqrt (q 0)

/-- Equational unfolding of `quadStateParam`. -/
theorem quadStateParam_def (q : Fin 2 → ℝ) :
    quadStateParam q = fun i ↦ if i = 0 then Real.sqrt (q 0) else q 1 / Real.sqrt (q 0) :=
  rfl

/-- Coordinatewise evaluation of `quadStateParam`. -/
@[simp, grind =]
theorem quadStateParam_apply (q : Fin 2 → ℝ) (i : Fin 2) :
    quadStateParam q i = if i = 0 then Real.sqrt (q 0) else q 1 / Real.sqrt (q 0) :=
  rfl

/-- First coordinate of `quadStateParam`: `quadStateParam q 0 = Real.sqrt (q 0)`. -/
theorem quadStateParam_zero (q : Fin 2 → ℝ) : quadStateParam q 0 = Real.sqrt (q 0) :=
  rfl

/-- Second coordinate of `quadStateParam`: `quadStateParam q 1 = q 1 / Real.sqrt (q 0)`. -/
theorem quadStateParam_one (q : Fin 2 → ℝ) : quadStateParam q 1 = q 1 / Real.sqrt (q 0) :=
  rfl

/-- Strict positivity of the first coordinate of `quadStateParam q` when `0 < q 0`. -/
theorem quadStateParam_zero_pos {q : Fin 2 → ℝ} (hq : 0 < q 0) : 0 < quadStateParam q 0 :=
  Real.sqrt_pos.mpr hq

/-- Inverse quadratic parameter-to-state map `u(z) = (z₀², z₀ z₁)`. -/
def quadParamInverse (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (z 0) ^ 2 else z 0 * z 1

/-- Equational unfolding of `quadParamInverse`. -/
theorem quadParamInverse_def (z : Fin 2 → ℝ) :
    quadParamInverse z = fun i ↦ if i = 0 then (z 0) ^ 2 else z 0 * z 1 :=
  rfl

/-- Coordinatewise evaluation of `quadParamInverse`. -/
@[simp, grind =]
theorem quadParamInverse_apply (z : Fin 2 → ℝ) (i : Fin 2) :
    quadParamInverse z i = if i = 0 then (z 0) ^ 2 else z 0 * z 1 :=
  rfl

/-- First coordinate of `quadParamInverse`: `quadParamInverse z 0 = (z 0) ^ 2`. -/
theorem quadParamInverse_zero (z : Fin 2 → ℝ) : quadParamInverse z 0 = (z 0) ^ 2 :=
  rfl

/-- Second coordinate of `quadParamInverse`: `quadParamInverse z 1 = z 0 * z 1`. -/
theorem quadParamInverse_one (z : Fin 2 → ℝ) : quadParamInverse z 1 = z 0 * z 1 :=
  rfl

/-- Strict positivity of `quadParamInverse z 0` whenever `z 0 ≠ 0`. -/
theorem quadParamInverse_zero_pos {z : Fin 2 → ℝ} (hz : z 0 ≠ 0) :
    0 < quadParamInverse z 0 :=
  sq_pos_of_ne_zero hz

/-- Left-inverse identity on `{q : Fin 2 → ℝ | 0 < q 0}`:
`quadParamInverse (quadStateParam q) = q`. Requires strict positivity `0 < q 0` because at `q 0 = 0`
totalized division gives `q 1 / 0 = 0`. -/
theorem quadParamInverse_quadStateParam {q : Fin 2 → ℝ} (hq : 0 < q 0) :
    quadParamInverse (quadStateParam q) = q := by
  ext i
  fin_cases i
  · simp [Real.sq_sqrt hq.le]
  · simp [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hq)]

/-- Right-inverse identity on `{z : Fin 2 → ℝ | 0 < z 0}`:
`quadStateParam (quadParamInverse z) = z`. -/
theorem quadStateParam_quadParamInverse {z : Fin 2 → ℝ} (hz : 0 < z 0) :
    quadStateParam (quadParamInverse z) = z := by
  ext i
  fin_cases i
  · simp [Real.sqrt_sq hz.le]
  · simp [Real.sqrt_sq hz.le, mul_div_cancel_left₀ _ hz.ne']

/-- Sharpness witness for strict positivity `0 < q 0` in `quadParamInverse_quadStateParam`:
at `q = (0, 1)`, `quadParamInverse (quadStateParam q) = (0, 0) ≠ (0, 1)`. -/
theorem quadParamInverse_quadStateParam_zero_ne :
    let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    quadParamInverse (quadStateParam q) ≠ q := by
  intro q h
  have h1 := congr_fun h 1
  simp [q] at h1

/-- Continuity of `quadStateParam` at any point `q` with `0 < q 0`. -/
theorem continuousAt_quadStateParam {q : Fin 2 → ℝ} (hq : 0 < q 0) :
    ContinuousAt quadStateParam q := by
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · change ContinuousAt (fun x : Fin 2 → ℝ ↦ Real.sqrt (x 0)) q
    exact Real.continuous_sqrt.continuousAt.comp (f := fun x : Fin 2 → ℝ ↦ x 0)
      (continuous_apply (0 : Fin 2)).continuousAt
  · change ContinuousAt (fun x : Fin 2 → ℝ ↦ x 1 / Real.sqrt (x 0)) q
    have hsqrt_ne : Real.sqrt (q 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hq
    have hnum : ContinuousAt (fun x : Fin 2 → ℝ ↦ x 1) q :=
      (continuous_apply (1 : Fin 2)).continuousAt
    have hden : ContinuousAt (fun x : Fin 2 → ℝ ↦ Real.sqrt (x 0)) q :=
      Real.continuous_sqrt.continuousAt.comp (f := fun x : Fin 2 → ℝ ↦ x 0)
        (continuous_apply (0 : Fin 2)).continuousAt
    exact hnum.div hden hsqrt_ne

/-- Continuity of `quadStateParam` on the positive-first-coordinate half-plane `{q | 0 < q 0}`. -/
theorem continuousOn_quadStateParam :
    ContinuousOn quadStateParam {q : Fin 2 → ℝ | 0 < q 0} :=
  fun _ hq ↦ (continuousAt_quadStateParam hq).continuousWithinAt

/-- Global analytic (`C^ω` / `ContDiff ℝ ⊤`) smoothness of `quadParamInverse`. -/
theorem contDiff_quadParamInverse : ContDiff ℝ ⊤ quadParamInverse := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, quadParamInverse_apply, ↓reduceIte]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, quadParamInverse_apply, one_ne_zero, ↓reduceIte]
    fun_prop

/-- Local `ContDiffAt` smoothness of `quadParamInverse` at any order `n : WithTop ℕ∞`. -/
theorem contDiffAt_quadParamInverse (n : WithTop ℕ∞) (z : Fin 2 → ℝ) :
    ContDiffAt ℝ n quadParamInverse z :=
  (contDiff_quadParamInverse.of_le le_top).contDiffAt

/-- Closed-form Jacobian matrix of `quadParamInverse`: `∂_z u(z) = [[2 z₀, 0], [z₁, z₀]]`. -/
theorem jacobianMatrix_quadParamInverse (z : Fin 2 → ℝ) :
    jacobianMatrix quadParamInverse z =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2 * z 0
        | 0, 1 => 0
        | 1, 0 => z 1
        | 1, 1 => z 0 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2) ((2 * z 0) • p0) z := by
    have hp := (p0.hasFDerivAt (x := z)).pow 2
    simpa [p0, smul_smul, pow_one, mul_comm] using hp
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (z 0 • p1 + z 1 • p0) z :=
    (p0.hasFDerivAt (x := z)).mul (p1.hasFDerivAt (x := z))
  have hpi : HasFDerivAt quadParamInverse
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (2 * z 0) • p0 else z 0 • p1 + z 1 • p0) z := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [quadParamInverse_def] using h0
    · simpa [quadParamInverse_def] using h1
  ext i j
  rw [jacobianMatrix_apply, hpi.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1]

/-- Determinant of `jacobianMatrix quadParamInverse z` equals `2 * (z 0) ^ 2`. -/
theorem det_jacobianMatrix_quadParamInverse (z : Fin 2 → ℝ) :
    (jacobianMatrix quadParamInverse z).det = 2 * (z 0) ^ 2 := by
  rw [jacobianMatrix_quadParamInverse, Matrix.det_fin_two]
  simp
  ring

/-- Invertibility of `jacobianMatrix quadParamInverse z` whenever `z 0 ≠ 0`. -/
theorem isUnit_det_jacobianMatrix_quadParamInverse {z : Fin 2 → ℝ} (hz : z 0 ≠ 0) :
    IsUnit (jacobianMatrix quadParamInverse z).det := by
  rw [det_jacobianMatrix_quadParamInverse]
  exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz)).isUnit

private lemma integral_affine_unit (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (a + ξ * (b - a)) = (a + b) / 2 := by
  let F : ℝ → ℝ := fun ξ ↦ a * ξ + (b - a) * (ξ ^ 2 / 2)
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (a + ξ * (b - a)) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun τ : ℝ ↦ a * τ) (a * 1) ξ :=
      (hasDerivAt_id ξ).const_mul a
    have h2 : HasDerivAt (fun τ : ℝ ↦ (b - a) * (τ ^ 2 / 2))
        ((b - a) * (2 * ξ ^ (2 - 1) / 2)) ξ :=
      (((hasDerivAt_pow 2 ξ).div_const 2).const_mul (b - a))
    have hsum := h1.fun_add h2
    convert hsum using 1
    ring
  have hint : IntervalIntegrable (fun ξ : ℝ ↦ a + ξ * (b - a)) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp only [F] at hftc
  rw [hftc]
  ring

/-- Exact closed-form evaluation of `roeParamB quadParamInverse zl zr`:
`[[zl 0 + zr 0, 0], [(zl 1 + zr 1) / 2, (zl 0 + zr 0) / 2]]`. -/
theorem roeParamB_quadParamInverse (zl zr : Fin 2 → ℝ) :
    roeParamB quadParamInverse zl zr =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => zl 0 + zr 0
        | 0, 1 => 0
        | 1, 0 => (zl 1 + zr 1) / 2
        | 1, 1 => (zl 0 + zr 0) / 2 := by
  ext i j
  rw [roeParamB_def, lineAvgJacobian_def, Matrix.of_apply]
  have hseg : ∀ ξ : ℝ,
      jacobianMatrix quadParamInverse (zl + ξ • (zr - zl)) i j =
        match i, j with
        | 0, 0 => 2 * (zl 0 + ξ * (zr 0 - zl 0))
        | 0, 1 => 0
        | 1, 0 => zl 1 + ξ * (zr 1 - zl 1)
        | 1, 1 => zl 0 + ξ * (zr 0 - zl 0) := by
    intro ξ
    rw [jacobianMatrix_quadParamInverse]
    fin_cases i <;> fin_cases j <;> simp
  simp_rw [hseg]
  fin_cases i <;> fin_cases j
  · simp only [Matrix.of_apply]
    rw [intervalIntegral.integral_const_mul, integral_affine_unit]
    ring
  · simp [intervalIntegral.integral_zero]
  · simp only [Matrix.of_apply]
    exact integral_affine_unit (zl 1) (zr 1)
  · simp only [Matrix.of_apply]
    exact integral_affine_unit (zl 0) (zr 0)

/-- Exact determinant of `roeParamB quadParamInverse zl zr`: `(zl 0 + zr 0) ^ 2 / 2`. -/
theorem det_roeParamB_quadParamInverse (zl zr : Fin 2 → ℝ) :
    (roeParamB quadParamInverse zl zr).det = (zl 0 + zr 0) ^ 2 / 2 := by
  rw [roeParamB_quadParamInverse, Matrix.det_fin_two]
  simp
  ring

/-- Strict positivity of `(roeParamB quadParamInverse zl zr).det` when `0 < zl 0` and
`0 < zr 0`. -/
theorem det_roeParamB_quadParamInverse_pos {zl zr : Fin 2 → ℝ} (hzl : 0 < zl 0) (hzr : 0 < zr 0) :
    0 < (roeParamB quadParamInverse zl zr).det := by
  rw [det_roeParamB_quadParamInverse]
  have hsum : 0 < zl 0 + zr 0 := add_pos hzl hzr
  positivity

/-- Invertibility of `roeParamB quadParamInverse zl zr` whenever `zl 0 + zr 0 ≠ 0`. -/
theorem isUnit_det_roeParamB_quadParamInverse {zl zr : Fin 2 → ℝ} (h : zl 0 + zr 0 ≠ 0) :
    IsUnit (roeParamB quadParamInverse zl zr).det := by
  rw [det_roeParamB_quadParamInverse]
  exact (div_ne_zero (pow_ne_zero 2 h) two_ne_zero).isUnit

/-- Exact inverse matrix of `roeParamB quadParamInverse zl zr` whenever `zl 0 + zr 0 ≠ 0`. -/
theorem inv_roeParamB_quadParamInverse {zl zr : Fin 2 → ℝ} (h : zl 0 + zr 0 ≠ 0) :
    (roeParamB quadParamInverse zl zr)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (zl 0 + zr 0)⁻¹
        | 0, 1 => 0
        | 1, 0 => -(zl 1 + zr 1) / (zl 0 + zr 0) ^ 2
        | 1, 1 => 2 / (zl 0 + zr 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (zl 0 + zr 0)⁻¹
      | 0, 1 => 0
      | 1, 0 => -(zl 1 + zr 1) / (zl 0 + zr 0) ^ 2
      | 1, 1 => 2 / (zl 0 + zr 0)
  refine Matrix.inv_eq_right_inv ?_
  rw [roeParamB_quadParamInverse]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [h]
  · field_simp [h]
    ring
  · field_simp [h]

/-- Roe velocity average identity: for `0 < ql 0` and `0 < qr 0`, the ratio of the averaged
second and first parameter components equals
`(ql 1 / √(ql 0) + qr 1 / √(qr 0)) / (√(ql 0) + √(qr 0))`. -/
theorem quadStateParam_avg_ratio {ql qr : Fin 2 → ℝ} (hql : 0 < ql 0) (hqr : 0 < qr 0) :
    ((quadStateParam ql 1 + quadStateParam qr 1) / 2) /
      ((quadStateParam ql 0 + quadStateParam qr 0) / 2) =
      (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
        (Real.sqrt (ql 0) + Real.sqrt (qr 0)) := by
  have hsum : 0 < Real.sqrt (ql 0) + Real.sqrt (qr 0) :=
    add_pos (Real.sqrt_pos.mpr hql) (Real.sqrt_pos.mpr hqr)
  simp only [quadStateParam_one, quadStateParam_zero]
  field_simp [hsum.ne']

end QuadraticParameterMap

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness on `ql = (1, 2)` and `qr = (4, 6)`: verifies exact
`quadStateParam`, `roeParamB quadParamInverse`, strictly positive determinant `9 / 2`, and the
jump identity `roeParamB quadParamInverse zl zr *ᵥ (zr - zl) = qr - ql`. -/
theorem quadStateParam_roeParamB_witness :
    let ql : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let qr : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 6
    let zl := quadStateParam ql
    let zr := quadStateParam qr
    zl = (fun i : Fin 2 ↦ if i = 0 then 1 else 2) ∧
      zr = (fun i : Fin 2 ↦ if i = 0 then 2 else 3) ∧
      roeParamB quadParamInverse zl zr =
        (Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 3
          | 0, 1 => 0
          | 1, 0 => 5 / 2
          | 1, 1 => 3 / 2) ∧
      0 < (roeParamB quadParamInverse zl zr).det ∧
      (roeParamB quadParamInverse zl zr).det = 9 / 2 ∧
      roeParamB quadParamInverse zl zr *ᵥ (zr - zl) = qr - ql := by
  intro ql qr zl zr
  have hzl : zl = fun i : Fin 2 ↦ if i = 0 then 1 else 2 := by
    ext i
    fin_cases i <;> simp [zl, ql]
  have hzr : zr = fun i : Fin 2 ↦ if i = 0 then 2 else 3 := by
    ext i
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> simp [zr, qr, h4]; norm_num
  have hB : roeParamB quadParamInverse zl zr =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 3
        | 0, 1 => 0
        | 1, 0 => 5 / 2
        | 1, 1 => 3 / 2 := by
    rw [roeParamB_quadParamInverse, hzl, hzr]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet_eq : (roeParamB quadParamInverse zl zr).det = 9 / 2 := by
    rw [det_roeParamB_quadParamInverse, hzl, hzr]
    norm_num
  have hdet_pos : 0 < (roeParamB quadParamInverse zl zr).det := by
    rw [hdet_eq]
    norm_num
  have hmul : roeParamB quadParamInverse zl zr *ᵥ (zr - zl) = qr - ql := by
    rw [hB, hzl, hzr]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, ql, qr] <;> norm_num
  exact ⟨hzl, hzr, hB, hdet_pos, hdet_eq, hmul⟩

/-- Concrete nonlinear 2D Roe-matrix non-vacuity witness on `ql = (1, 2)` and `qr = (4, 6)` for
the pressureless momentum flux `f (q₀, q₁) = (q₁, q₁² / q₀)`: verifies the Rankine–Hugoniot jump
condition `roeParamMatrix f quadParamInverse quadStateParam ql qr *ᵥ (qr - ql) = f qr - f ql`
and `IsRoeConsistentOn` on `{q : Fin 2 → ℝ | 0 < q 0}`. -/
theorem quadStateParam_roeParamMatrix_witness :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q i ↦ if i = 0 then q 1 else q 1 ^ 2 / q 0
    let U : Set (Fin 2 → ℝ) := {q : Fin 2 → ℝ | 0 < q 0}
    let ql : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let qr : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 6
    IsRoeConsistentOn f U (roeParamMatrix f quadParamInverse quadStateParam) ∧
      roeParamMatrix f quadParamInverse quadStateParam ql qr *ᵥ (qr - ql) = f qr - f ql := by
  intro f U ql qr
  have hf_c1 : ∀ q ∈ U, ContDiffAt ℝ 1 f q := by
    intro q hq
    have hne : q 0 ≠ 0 := hq.ne'
    have hp0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.of_le le_top
    have hp1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.of_le le_top
    have hcont : ContDiffAt ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1 ^ 2 / x 0) q :=
      (hp1.contDiffAt.pow 2).div hp0.contDiffAt hne
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [f] using hp1.contDiffAt
    · simpa [f] using hcont
  have hcons : IsRoeConsistentOn f U (roeParamMatrix f quadParamInverse quadStateParam) := by
    refine isRoeConsistentOn_roeParamMatrix
      (fun q hq ↦ (continuousAt_quadStateParam hq).continuousWithinAt)
      (fun q _ ↦ contDiffAt_quadParamInverse 1 (quadStateParam q))
      (fun q hq ↦ ?_)
      (fun q hq ↦ quadParamInverse_quadStateParam hq)
      (fun q hq ↦ (hf_c1 q hq).differentiableAt one_ne_zero)
      (fun q hq ↦ isUnit_det_jacobianMatrix_quadParamInverse
        (quadStateParam_zero_pos hq).ne')
    have hf_at : ContDiffAt ℝ 1 f (quadParamInverse (quadStateParam q)) := by
      simpa [quadParamInverse_quadStateParam hq] using hf_c1 q hq
    exact hf_at.comp (quadStateParam q) (contDiffAt_quadParamInverse 1 (quadStateParam q))
  have hql_mem : ql ∈ U := by simp [U, ql]
  have hqr_mem : qr ∈ U := by simp [U, qr]
  have hseg_pos : ∀ ξ ∈ Icc (0 : ℝ) 1,
      0 < (quadStateParam ql + ξ • (quadStateParam qr - quadStateParam ql)) 0 := by
    intro ξ hξ
    have h1 : 0 < quadStateParam ql 0 := quadStateParam_zero_pos hql_mem
    have h2 : 0 < quadStateParam qr 0 := quadStateParam_zero_pos hqr_mem
    have hlin : (quadStateParam ql + ξ • (quadStateParam qr - quadStateParam ql)) 0 =
        (1 - ξ) * quadStateParam ql 0 + ξ * quadStateParam qr 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    rw [hlin]
    rcases eq_or_lt_of_le hξ.1 with rfl | hξ_pos
    · simpa using h1
    · have h1mξ : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2
      nlinarith [mul_nonneg h1mξ h1.le, mul_pos hξ_pos h2]
  have hseg_u : ∀ ξ ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 quadParamInverse
        (quadStateParam ql + ξ • (quadStateParam qr - quadStateParam ql)) :=
    fun ξ _ ↦ contDiffAt_quadParamInverse 1 _
  have hseg_fu : ∀ ξ ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (f ∘ quadParamInverse)
        (quadStateParam ql + ξ • (quadStateParam qr - quadStateParam ql)) := by
    intro ξ hξ
    have hz_pos := hseg_pos ξ hξ
    have hu_pos : 0 < quadParamInverse
        (quadStateParam ql + ξ • (quadStateParam qr - quadStateParam ql)) 0 :=
      quadParamInverse_zero_pos hz_pos.ne'
    exact (hf_c1 _ hu_pos).comp _ (hseg_u ξ hξ)
  have hdet_seg :
      IsUnit (roeParamB quadParamInverse (quadStateParam ql) (quadStateParam qr)).det :=
    isUnit_det_roeParamB_quadParamInverse
      (add_pos (quadStateParam_zero_pos hql_mem) (quadStateParam_zero_pos hqr_mem)).ne'
  refine ⟨hcons, roeParamMatrix_mulVec (quadParamInverse_quadStateParam hql_mem)
    (quadParamInverse_quadStateParam hqr_mem) hseg_u hseg_fu hdet_seg⟩

end NonVacuity

end Papers.arxiv_2410_22193
