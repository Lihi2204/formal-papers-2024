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

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import PaperLib.NumericalAnalysis.ModelReduction.LogLipschitz
public import Papers.arxiv_2401_12138.GPOpInfFramework

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dissipative 2D Allen--Cahn Gradient-Flow Model

Formalization of Section 5.3.2 (lines 1671--1763) of Yuwei Geng, Jasdeep Singh, Lili Ju,
Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order
Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **2D Allen--Cahn Kronecker Laplacian, Lyapunov functional, and gradient**:
  `Papers.«arxiv-2401.12138».ac2DDx2`, `Papers.«arxiv-2401.12138».ac2DDy2`,
  `Papers.«arxiv-2401.12138».ac2DLaplacian`, `Papers.«arxiv-2401.12138».ac2DLaplacian_mulVec`,
  `Papers.«arxiv-2401.12138».ac2DLaplacian_eq_neg_smul_periodicLaplacian2D`,
  `Papers.«arxiv-2401.12138».isSymm_ac2DLaplacian`,
  `Papers.«arxiv-2401.12138».neg_ac2DLaplacian_posSemidef`,
  `Papers.«arxiv-2401.12138».isNegSemidef_ac2DLaplacian`,
  `Papers.«arxiv-2401.12138».dotProduct_neg_ac2DLaplacian_mulVec`,
  `Papers.«arxiv-2401.12138».ac2DH`, `Papers.«arxiv-2401.12138».ac2DBarH`,
  `Papers.«arxiv-2401.12138».ac2DH_eq_quadratic_add_quartic`,
  `Papers.«arxiv-2401.12138».neg_card_sq_div_four_le_ac2DH`,
  `Papers.«arxiv-2401.12138».neg_card_sq_div_four_le_ac2D_reducedH`,
  `Papers.«arxiv-2401.12138».ac2DGradH`, `Papers.«arxiv-2401.12138».continuous_ac2DGradH`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_ac2DH`,
  `Papers.«arxiv-2401.12138».fomRhs_neg_one_ac2DGradH`,
  `Papers.«arxiv-2401.12138».fomRhs_neg_one_ac2DGradH_apply`.
- **2D FOM, *SP-G*, and *GP-OpInf* dissipation laws & global log-Lipschitz bound**:
  `Papers.«arxiv-2401.12138».ac2D_hasDerivAt_H_comp_fomTrajectory`,
  `Papers.«arxiv-2401.12138».ac2D_H_antitoneOn_fom`, `Papers.«arxiv-2401.12138».ac2D_H_le_H_fom`,
  `Papers.«arxiv-2401.12138».ac2D_H_sub_H_eq_integral_fom`,
  `Papers.«arxiv-2401.12138».ac2D_H_lt_H_fom`,
  `Papers.«arxiv-2401.12138».ac2D_H_lt_H_fom_of_exists_ne_zero`,
  `Papers.«arxiv-2401.12138».ac2D_spg_H_le_H`,
  `Papers.«arxiv-2401.12138».ac2D_spg_H_sub_H_eq_integral_of_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».ac2D_spg_H_lt_H_of_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».ac2D_gpOpInf_H_le_H`, `Papers.«arxiv-2401.12138».ac2D_gpOpInf_H_lt_H`,
  `Papers.«arxiv-2401.12138».ac2D_fomRhs_one_sided_bound`,
  `Papers.«arxiv-2401.12138».ac2D_qLogLipschitzConst_fomRhs_le_one`,
  `Papers.«arxiv-2401.12138».ac2D_qLogLipschitzConst_spgRhs_le_one`.
- **2D two-disk parametric initial condition (L1699--1703)**:
  `Papers.«arxiv-2401.12138».ac2DInitialU`, `Papers.«arxiv-2401.12138».neg_one_lt_ac2DInitialU`,
  `Papers.«arxiv-2401.12138».ac2DInitialU_lt_one`,
  `Papers.«arxiv-2401.12138».abs_ac2DInitialU_lt_one`,
  `Papers.«arxiv-2401.12138».ac2DInitialU_neg_neg_eq`,
  `Papers.«arxiv-2401.12138».ac2DInitialU_center_ge`,
  `Papers.«arxiv-2401.12138».ac2DInitialU_center_pos`.

## Source correspondence

- `manuscript_R1.tex`, Section 5.3.2
  (lines 1671--1763, `arXiv:2401.12138`):
  - Semi-discrete gradient system and Kronecker-sum Laplacian (L1686--1691):
    `ac2DDx2`, `ac2DDy2`, `ac2DLaplacian`, `ac2DH`, `ac2DBarH`, `ac2DGradH`,
    `hasFDerivAt_ac2DH`, `fomRhs_neg_one_ac2DGradH`.
  - Twin-disk parametric initial condition (L1699--1703): `ac2DInitialU`,
    `abs_ac2DInitialU_lt_one`, `ac2DInitialU_center_ge`, `ac2DInitialU_center_pos`.
-/

public section

noncomputable section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix Kronecker

namespace Papers.arxiv_2401_12138

section LocalHelpers

private lemma isNegDef_neg_one_2d (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsNegDef (-1 : Matrix ι ι ℝ) := by
  refine neg_posDef_imp_isNegDef ?_; rw [neg_neg]; exact Matrix.PosDef.one

private lemma reducedOperator_neg_one_of_isQOrthonormal_2d {m r : Type*} [Fintype m]
    [DecidableEq m] [DecidableEq r] {Phi : Matrix m r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Phi) :
    reducedOperator Phi (-1 : Matrix m m ℝ) = (-1 : Matrix r r ℝ) := by
  rw [reducedOperator_def, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
  have h1 : Phiᵀ * (1 : Matrix m m ℝ) * Phi = 1 :=
    (Matrix.isQOrthonormal_def (1 : Matrix m m ℝ) Phi).mp hPhi
  rw [Matrix.mul_one] at h1; rw [h1]

private lemma quartic_sum_hasFDerivAt_2d {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ (1 / 4 : ℝ) * ∑ j : ι, y j ^ 4)
      (Dynamics.dotProductCLM (fun j ↦ u j ^ 3)) u := by
  have hterm : ∀ j : ι, HasFDerivAt (fun y : ι → ℝ ↦ y j ^ 4)
      (((4 : ℝ) * u j ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u :=
    fun j ↦ by
      have hp :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt (x := u)).pow 4
      simpa only [ContinuousLinearMap.proj_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
        nsmul_eq_mul] using hp
  have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ hterm j
  refine (hsum.const_mul (1 / 4 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Dynamics.dotProductCLM_apply,
    smul_eq_mul, dotProduct]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma cubic_diff_mul_nonneg_2d (a b : ℝ) : 0 ≤ (a - b) * (a ^ 3 - b ^ 3) := by
  have hfac : (a - b) * (a ^ 3 - b ^ 3) = (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by ring
  have hquad : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  rw [hfac]; exact mul_nonneg (sq_nonneg _) hquad

private lemma double_well_term_ge_2d (x : ℝ) :
    -(1 / 4 : ℝ) ≤ -(1 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

private lemma qLogLipschitzConst_one_le_of_forall_2d {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hbound : ∀ u v : ι → ℝ, dotProduct (u - v) (F u - F v) ≤ c * dotProduct (u - v) (u - v)) :
    Matrix.qLogLipschitzConst (1 : Matrix ι ι ℝ) F ≤ c := by
  rw [Matrix.qLogLipschitzConst_def]
  simp only [Matrix.qInner_one, Matrix.qNormSq_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u₀ : ι → ℝ := fun _ ↦ 1
  have hu₀ : u₀ ≠ (0 : ι → ℝ) := fun h ↦ by have h0 := congrFun h i₀; simp [u₀] at h0
  refine csSup_le ⟨_, u₀, 0, hu₀, rfl⟩ ?_
  rintro _ ⟨u, v, huv, rfl⟩
  have hpos : 0 < dotProduct (u - v) (u - v) := by
    simpa only [Matrix.qNormSq_one] using
      Matrix.qNormSq_pos Matrix.PosDef.one (sub_ne_zero.mpr huv)
  exact (div_le_iff₀ hpos).mpr (hbound u v)

end LocalHelpers

/-! ### 1. Two-Dimensional Allen--Cahn Operators, Lyapunov Functional, and Dissipation -/

section AllenCahn2D

/-- 1D second-order finite-difference operator `\mathbf{D}_x^2 = (1 / \Delta x^2) \mathbf{L}_n`
in the horizontal (`x`) direction. -/
def ac2DDx2 (dx : ℝ) (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (1 / dx ^ 2) • (-Matrix.periodicLaplacian n)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DDx2`. -/
theorem ac2DDx2_def (dx : ℝ) (n : ℕ) [NeZero n] :
    ac2DDx2 dx n = (1 / dx ^ 2) • (-Matrix.periodicLaplacian n) := by rfl

@[simp, grind =] theorem ac2DDx2_apply (dx : ℝ) (n : ℕ) [NeZero n] (i j : ZMod n) :
    ac2DDx2 dx n i j =
      (1 / dx ^ 2) *
        (-((if j = i then (2 : ℝ) else 0) - (if j = i + 1 then 1 else 0) -
          (if j = i - 1 then 1 else 0))) := by
  rw [ac2DDx2_def, Matrix.smul_apply, Matrix.neg_apply, Matrix.periodicLaplacian_apply, smul_eq_mul]

/-- 1D second-order finite-difference operator `\mathbf{D}_y^2 = (1 / \Delta y^2) \mathbf{L}_n`
in the vertical (`y`) direction. -/
def ac2DDy2 (dy : ℝ) (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (1 / dy ^ 2) • (-Matrix.periodicLaplacian n)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DDy2`. -/
theorem ac2DDy2_def (dy : ℝ) (n : ℕ) [NeZero n] :
    ac2DDy2 dy n = (1 / dy ^ 2) • (-Matrix.periodicLaplacian n) := by rfl

@[simp, grind =] theorem ac2DDy2_apply (dy : ℝ) (n : ℕ) [NeZero n] (i j : ZMod n) :
    ac2DDy2 dy n i j =
      (1 / dy ^ 2) *
        (-((if j = i then (2 : ℝ) else 0) - (if j = i + 1 then 1 else 0) -
          (if j = i - 1 then 1 else 0))) := by
  rw [ac2DDy2_def, Matrix.smul_apply, Matrix.neg_apply, Matrix.periodicLaplacian_apply, smul_eq_mul]

/-- 2D Kronecker-sum finite-difference Laplacian
`\mathbf{L} = \mathbf{I}_n \otimes \mathbf{D}_x^2 + \mathbf{D}_y^2 \otimes \mathbf{I}_n`. -/
def ac2DLaplacian (dx dy : ℝ) (n : ℕ) [NeZero n] :
    Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ :=
  (1 : Matrix (ZMod n) (ZMod n) ℝ) ⊗ₖ ac2DDx2 dx n +
    ac2DDy2 dy n ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℝ)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DLaplacian`. -/
theorem ac2DLaplacian_def (dx dy : ℝ) (n : ℕ) [NeZero n] :
    ac2DLaplacian dx dy n =
      (1 : Matrix (ZMod n) (ZMod n) ℝ) ⊗ₖ ac2DDx2 dx n +
        ac2DDy2 dy n ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℝ) := by rfl

@[simp, grind =] theorem ac2DLaplacian_apply (dx dy : ℝ) (n : ℕ) [NeZero n]
    (p q : ZMod n × ZMod n) :
    ac2DLaplacian dx dy n p q =
      (1 : Matrix (ZMod n) (ZMod n) ℝ) p.1 q.1 * ac2DDx2 dx n p.2 q.2 +
        ac2DDy2 dy n p.1 q.1 * (1 : Matrix (ZMod n) (ZMod n) ℝ) p.2 q.2 := by
  rw [ac2DLaplacian_def, Matrix.add_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]

private lemma kronecker_neg_right {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_neg_left {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma one_kronecker_periodicLaplacian_eq (n : ℕ) [NeZero n] :
    (1 : Matrix (ZMod n) (ZMod n) ℝ) ⊗ₖ Matrix.periodicLaplacian n =
      (Matrix.periodicDiffX n)ᵀ * Matrix.periodicDiffX n := by
  have htx : (Matrix.periodicDiffX n)ᵀ =
      (1 : Matrix (ZMod n) (ZMod n) ℝ) ⊗ₖ (Matrix.periodicDiffMatrix n)ᵀ := by
    rw [Matrix.periodicDiffX_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  rw [htx, Matrix.periodicDiffX_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.periodicLaplacian_def]

private lemma periodicLaplacian_kronecker_one_eq (n : ℕ) [NeZero n] :
    Matrix.periodicLaplacian n ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℝ) =
      (Matrix.periodicDiffY n)ᵀ * Matrix.periodicDiffY n := by
  have hty : (Matrix.periodicDiffY n)ᵀ =
      (Matrix.periodicDiffMatrix n)ᵀ ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℝ) := by
    rw [Matrix.periodicDiffY_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  rw [hty, Matrix.periodicDiffY_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.periodicLaplacian_def]

private lemma neg_ac2DLaplacian_eq_sum_diff (dx dy : ℝ) (n : ℕ) [NeZero n] :
    -ac2DLaplacian dx dy n =
      (1 / dx ^ 2) • ((Matrix.periodicDiffX n)ᵀ * Matrix.periodicDiffX n) +
        (1 / dy ^ 2) • ((Matrix.periodicDiffY n)ᵀ * Matrix.periodicDiffY n) := by
  rw [ac2DLaplacian_def, ac2DDx2_def, ac2DDy2_def, Matrix.kronecker_smul, Matrix.smul_kronecker,
    kronecker_neg_right, kronecker_neg_left, smul_neg, smul_neg, neg_add, neg_neg, neg_neg,
    one_kronecker_periodicLaplacian_eq, periodicLaplacian_kronecker_one_eq]

/-- When `dx = dy`, `ac2DLaplacian dx dx n` agrees with
`-(1 / dx ^ 2) • Matrix.periodicLaplacian2D n`. -/
theorem ac2DLaplacian_eq_neg_smul_periodicLaplacian2D (dx : ℝ) (n : ℕ) [NeZero n] :
    ac2DLaplacian dx dx n = -(1 / dx ^ 2) • Matrix.periodicLaplacian2D n := by
  rw [ac2DLaplacian_def, ac2DDx2_def, ac2DDy2_def, Matrix.kronecker_smul, Matrix.smul_kronecker,
    ← smul_add, kronecker_neg_right, kronecker_neg_left, ← neg_add,
    ← Matrix.periodicLaplacian2D_eq_kroneckerSum, smul_neg, neg_smul]

/-- Five-point anisotropic stencil action of `ac2DLaplacian`. -/
theorem ac2DLaplacian_mulVec (dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ)
    (i j : ZMod n) :
    (ac2DLaplacian dx dy n *ᵥ u) (i, j) =
      (1 / dx ^ 2) * (u (i, j + 1) - 2 * u (i, j) + u (i, j - 1)) +
        (1 / dy ^ 2) * (u (i + 1, j) - 2 * u (i, j) + u (i - 1, j)) := by
  have hx : (((1 : Matrix (ZMod n) (ZMod n) ℝ) ⊗ₖ ac2DDx2 dx n) *ᵥ u) (i, j) =
      (1 / dx ^ 2) * (u (i, j + 1) - 2 * u (i, j) + u (i, j - 1)) := by
    have hmul : (((1 : Matrix (ZMod n) (ZMod n) ℝ) ⊗ₖ ac2DDx2 dx n) *ᵥ u) (i, j) =
        (ac2DDx2 dx n *ᵥ fun q₂ ↦ u (i, q₂)) j := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.one_apply, ite_mul, zero_mul, one_mul]
      have hinner : ∀ q₁ : ZMod n,
          (∑ q₂ : ZMod n, if i = q₁ then ac2DDx2 dx n j q₂ * u (q₁, q₂) else 0) =
            if i = q₁ then ∑ q₂ : ZMod n, ac2DDx2 dx n j q₂ * u (i, q₂) else 0 :=
        fun q₁ ↦ by by_cases h : i = q₁ <;> simp [h]
      simp_rw [hinner]; rw [Finset.sum_ite_eq Finset.univ i]; simp
    rw [hmul, ac2DDx2_def, Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply,
      Matrix.periodicLaplacian_mulVec, smul_eq_mul]; ring
  have hy : ((ac2DDy2 dy n ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℝ)) *ᵥ u) (i, j) =
      (1 / dy ^ 2) * (u (i + 1, j) - 2 * u (i, j) + u (i - 1, j)) := by
    have hmul : ((ac2DDy2 dy n ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℝ)) *ᵥ u) (i, j) =
        (ac2DDy2 dy n *ᵥ fun q₁ ↦ u (q₁, j)) i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.one_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ j]; simp
    rw [hmul, ac2DDy2_def, Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply,
      Matrix.periodicLaplacian_mulVec, smul_eq_mul]; ring
  rw [ac2DLaplacian_def, Matrix.add_mulVec, Pi.add_apply, hx, hy]

/-- Symmetry of the 2D Allen--Cahn Kronecker Laplacian `ac2DLaplacian`. -/
theorem isSymm_ac2DLaplacian (dx dy : ℝ) (n : ℕ) [NeZero n] :
    (ac2DLaplacian dx dy n).IsSymm := by
  rw [Matrix.IsSymm, ← neg_inj, ← Matrix.transpose_neg, neg_ac2DLaplacian_eq_sum_diff,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Positive semi-definiteness of `-ac2DLaplacian dx dy n`. -/
theorem neg_ac2DLaplacian_posSemidef (dx dy : ℝ) (n : ℕ) [NeZero n] :
    (-ac2DLaplacian dx dy n).PosSemidef := by
  rw [neg_ac2DLaplacian_eq_sum_diff]
  have hx : ((Matrix.periodicDiffX n)ᵀ * Matrix.periodicDiffX n).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Matrix.periodicDiffX n)
  have hy : ((Matrix.periodicDiffY n)ᵀ * Matrix.periodicDiffY n).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Matrix.periodicDiffY n)
  exact (hx.smul (by positivity)).add (hy.smul (by positivity))

/-- Negative semi-definiteness of `ac2DLaplacian dx dy n`. -/
theorem isNegSemidef_ac2DLaplacian (dx dy : ℝ) (n : ℕ) [NeZero n] :
    IsNegSemidef (ac2DLaplacian dx dy n) := by
  exact neg_posSemidef_imp_isNegSemidef (neg_ac2DLaplacian_posSemidef dx dy n)

/-- Discrete 2D Dirichlet quadratic form identity for `-ac2DLaplacian dx dy n`. -/
theorem dotProduct_neg_ac2DLaplacian_mulVec (dx dy : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) :
    u ⬝ᵥ ((-ac2DLaplacian dx dy n) *ᵥ u) =
      (1 / dx ^ 2) * ∑ p : ZMod n × ZMod n, (u (p.1, p.2 + 1) - u p) ^ 2 +
        (1 / dy ^ 2) * ∑ p : ZMod n × ZMod n, (u (p.1 + 1, p.2) - u p) ^ 2 := by
  have hx : u ⬝ᵥ (((Matrix.periodicDiffX n)ᵀ * Matrix.periodicDiffX n) *ᵥ u) =
      ∑ p : ZMod n × ZMod n, (u (p.1, p.2 + 1) - u p) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_; rw [Matrix.periodicDiffX_mulVec, sq]
  have hy : u ⬝ᵥ (((Matrix.periodicDiffY n)ᵀ * Matrix.periodicDiffY n) *ᵥ u) =
      ∑ p : ZMod n × ZMod n, (u (p.1 + 1, p.2) - u p) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_; rw [Matrix.periodicDiffY_mulVec, sq]
  rw [neg_ac2DLaplacian_eq_sum_diff, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx, hy]

/-- Discrete 2D Allen--Cahn Lyapunov functional `H(u)` on `ZMod n × ZMod n → ℝ`. -/
def ac2DH (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) : ℝ :=
  ∑ p : ZMod n × ZMod n,
    ((eps ^ 2 / (2 * dx ^ 2)) * (u (p.1, p.2 + 1) - u p) ^ 2 +
      (eps ^ 2 / (2 * dy ^ 2)) * (u (p.1 + 1, p.2) - u p) ^ 2 -
      (1 / 2 : ℝ) * u p ^ 2 + (1 / 4 : ℝ) * u p ^ 4)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DH`. -/
theorem ac2DH_def (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) :
    ac2DH eps dx dy n u = ∑ p : ZMod n × ZMod n,
      ((eps ^ 2 / (2 * dx ^ 2)) * (u (p.1, p.2 + 1) - u p) ^ 2 +
        (eps ^ 2 / (2 * dy ^ 2)) * (u (p.1 + 1, p.2) - u p) ^ 2 -
        (1 / 2 : ℝ) * u p ^ 2 + (1 / 4 : ℝ) * u p ^ 4) := by rfl

/-- Consistent scaled 2D discrete Lyapunov functional
`\overline{H}(u) = \Delta x \Delta y \, H(u)`. -/
def ac2DBarH (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) : ℝ :=
  (dx * dy) * ac2DH eps dx dy n u

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DBarH`. -/
theorem ac2DBarH_def (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) :
    ac2DBarH eps dx dy n u = (dx * dy) * ac2DH eps dx dy n u := by rfl

/-- Quadratic-plus-quartic decomposition of `ac2DH`. -/
theorem ac2DH_eq_quadratic_add_quartic (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) :
    ac2DH eps dx dy n u =
      (1 / 2 : ℝ) * (u ⬝ᵥ (eps ^ 2 • (-ac2DLaplacian dx dy n)) *ᵥ u) -
        (1 / 2 : ℝ) * (u ⬝ᵥ (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) *ᵥ u) +
        (1 / 4 : ℝ) * ∑ p : ZMod n × ZMod n, u p ^ 4 := by
  rw [ac2DH_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_neg_ac2DLaplacian_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Coercive lower bound `-(n ^ 2 : ℝ) / 4 ≤ ac2DH eps dx dy n u` on `ZMod n × ZMod n → ℝ`. -/
theorem neg_card_sq_div_four_le_ac2DH (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) :
    -(n ^ 2 : ℝ) / 4 ≤ ac2DH eps dx dy n u := by
  rw [ac2DH_def]
  have hsum : ∑ _p : ZMod n × ZMod n, -(1 / 4 : ℝ) ≤ ∑ p : ZMod n × ZMod n,
      ((eps ^ 2 / (2 * dx ^ 2)) * (u (p.1, p.2 + 1) - u p) ^ 2 +
        (eps ^ 2 / (2 * dy ^ 2)) * (u (p.1 + 1, p.2) - u p) ^ 2 -
        (1 / 2 : ℝ) * u p ^ 2 + (1 / 4 : ℝ) * u p ^ 4) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hdx : 0 ≤ (eps ^ 2 / (2 * dx ^ 2)) * (u (p.1, p.2 + 1) - u p) ^ 2 := by positivity
    have hdy : 0 ≤ (eps ^ 2 / (2 * dy ^ 2)) * (u (p.1 + 1, p.2) - u p) ^ 2 := by positivity
    linarith [double_well_term_ge_2d (u p)]
  have hcard : ∑ _p : ZMod n × ZMod n, -(1 / 4 : ℝ) = -(n ^ 2 : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul]; ring
  linarith

/-- Coercive lower bound `-(n ^ 2 : ℝ) / 4 ≤ reducedH (ac2DH eps dx dy n) Phi ur`. -/
theorem neg_card_sq_div_four_le_ac2D_reducedH {r : Type*} [Fintype r] (eps dx dy : ℝ) (n : ℕ)
    [NeZero n] (Phi : Matrix (ZMod n × ZMod n) r ℝ) (ur : r → ℝ) :
    -(n ^ 2 : ℝ) / 4 ≤ reducedH (ac2DH eps dx dy n) Phi ur := by
  rw [reducedH_def]; exact neg_card_sq_div_four_le_ac2DH eps dx dy n (Phi *ᵥ ur)

/-- Exact gradient of the 2D Allen--Cahn Lyapunov functional:
`\nabla_u H(u) = -\epsilon^2 \mathbf{L} u - u + u^3`. -/
def ac2DGradH (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) :
    ZMod n × ZMod n → ℝ :=
  -(eps ^ 2 • (ac2DLaplacian dx dy n *ᵥ u)) - u + fun p ↦ u p ^ 3

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DGradH`. -/
theorem ac2DGradH_def (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) :
    ac2DGradH eps dx dy n u =
      -(eps ^ 2 • (ac2DLaplacian dx dy n *ᵥ u)) - u + fun p ↦ u p ^ 3 := by rfl

@[simp, grind =] theorem ac2DGradH_apply (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    ac2DGradH eps dx dy n u p =
      -(eps ^ 2 * (ac2DLaplacian dx dy n *ᵥ u) p) - u p + u p ^ 3 := by rfl

/-- Continuity of `ac2DGradH eps dx dy n` on `ZMod n × ZMod n → ℝ`. -/
theorem continuous_ac2DGradH (eps dx dy : ℝ) (n : ℕ) [NeZero n] :
    Continuous (ac2DGradH eps dx dy n) := by
  have hfun : ac2DGradH eps dx dy n = fun u ↦
      -(eps ^ 2 • Dynamics.mulVecCLM (ac2DLaplacian dx dy n) u) - u + fun p ↦ u p ^ 3 := by
    ext u p
    rw [ac2DGradH_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Dynamics.mulVecCLM_apply, smul_eq_mul]
  rw [hfun]
  refine ((((Dynamics.mulVecCLM (ac2DLaplacian dx dy n)).continuous.const_smul
    (eps ^ 2)).neg).sub continuous_id).add ?_
  exact continuous_pi fun p ↦ (continuous_apply p).pow 3

/-- Exact Fréchet derivative of `ac2DH eps dx dy n` everywhere on `ZMod n × ZMod n → ℝ`. -/
theorem hasFDerivAt_ac2DH (eps dx dy : ℝ) (n : ℕ) [NeZero n] (u : ZMod n × ZMod n → ℝ) :
    HasFDerivAt (ac2DH eps dx dy n) (Dynamics.dotProductCLM (ac2DGradH eps dx dy n u)) u := by
  have hfun : ac2DH eps dx dy n = fun y ↦
      (1 / 2 : ℝ) * (y ⬝ᵥ (eps ^ 2 • (-ac2DLaplacian dx dy n)) *ᵥ y) -
        (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) *ᵥ y) +
        (1 / 4 : ℝ) * ∑ p : ZMod n × ZMod n, y p ^ 4 :=
    funext (ac2DH_eq_quadratic_add_quartic eps dx dy n)
  rw [hfun]
  have hsymm : (eps ^ 2 • (-ac2DLaplacian dx dy n))ᵀ = eps ^ 2 • (-ac2DLaplacian dx dy n) := by
    rw [Matrix.transpose_smul, Matrix.transpose_neg, (isSymm_ac2DLaplacian dx dy n).eq]
  have h1 := Dynamics.hasFDerivAt_quadraticForm hsymm u
  have h2 := Dynamics.hasFDerivAt_quadraticForm
    (Matrix.transpose_one :
      (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ)ᵀ = 1) u
  have h3 := quartic_sum_hasFDerivAt_2d u
  refine ((h1.sub h2).add h3).congr_fderiv ?_
  ext h
  simp only [add_apply, sub_apply, Dynamics.dotProductCLM_apply, Matrix.smul_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg, ac2DGradH_def]
  rw [← sub_dotProduct, ← add_dotProduct]

/-- 2D Allen--Cahn FOM vector field:
`fomRhs (-1) (ac2DGradH eps dx dy n) u = eps^2 • (ac2DLaplacian dx dy n *ᵥ u) + u - (u^3)`. -/
theorem fomRhs_neg_one_ac2DGradH (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) :
    fomRhs (-1) (ac2DGradH eps dx dy n) u =
      eps ^ 2 • (ac2DLaplacian dx dy n *ᵥ u) + u - fun p ↦ u p ^ 3 := by
  rw [fomRhs_def, Matrix.neg_mulVec, Matrix.one_mulVec, ac2DGradH_def]
  ext p
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Componentwise five-point finite-difference 2D Allen--Cahn FOM ODE right-hand side. -/
theorem fomRhs_neg_one_ac2DGradH_apply (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) (i j : ZMod n) :
    fomRhs (-1) (ac2DGradH eps dx dy n) u (i, j) =
      eps ^ 2 * ((1 / dx ^ 2) * (u (i, j + 1) - 2 * u (i, j) + u (i, j - 1)) +
        (1 / dy ^ 2) * (u (i + 1, j) - 2 * u (i, j) + u (i - 1, j))) +
        u (i, j) - u (i, j) ^ 3 := by
  rw [fomRhs_neg_one_ac2DGradH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ac2DLaplacian_mulVec]

/-- Instantaneous dissipation rate along a 2D Allen--Cahn FOM trajectory:
`d/dt ac2DH eps dx dy n (u t) = - Matrix.qNormSq 1 (ac2DGradH eps dx dy n (u t)) ≤ 0`. -/
theorem ac2D_hasDerivAt_H_comp_fomTrajectory (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    {u : ℝ → ZMod n × ZMod n → ℝ} {s : Set ℝ}
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy n) u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ ac2DH eps dx dy n (u τ))
        (-Matrix.qNormSq (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ)
          (ac2DGradH eps dx dy n (u t))) t ∧
      -Matrix.qNormSq (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ)
        (ac2DGradH eps dx dy n (u t)) ≤ 0 := by
  have hd := hasDerivAt_H_comp_fomTrajectory (hasFDerivAt_ac2DH eps dx dy n) htraj ht
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, ← Matrix.qNormSq_one] at hd
  exact ⟨hd, neg_nonpos.mpr (Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _)⟩

/-- Monotonicity of `ac2DH eps dx dy n ∘ u` along a 2D Allen--Cahn FOM trajectory on any convex
interval `s`. -/
theorem ac2D_H_antitoneOn_fom (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    {u : ℝ → ZMod n × ZMod n → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy n) u s) :
    AntitoneOn (fun t ↦ ac2DH eps dx dy n (u t)) s := by
  exact H_antitoneOn_of_isNegSemidef (isNegDef_neg_one_2d (ZMod n × ZMod n)).isNegSemidef hs
    (hasFDerivAt_ac2DH eps dx dy n) htraj

/-- Energy decay `ac2DH eps dx dy n (u t₂) ≤ ac2DH eps dx dy n (u t₁)` along a 2D Allen--Cahn
FOM trajectory on `[t₁, t₂]`. -/
theorem ac2D_H_le_H_fom (eps dx dy : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n × ZMod n → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy n) u (Set.Icc t₁ t₂)) :
    ac2DH eps dx dy n (u t₂) ≤ ac2DH eps dx dy n (u t₁) := by
  exact H_le_H_of_isNegSemidef (isNegDef_neg_one_2d (ZMod n × ZMod n)).isNegSemidef ht
    (hasFDerivAt_ac2DH eps dx dy n) htraj

/-- Exact integral energy dissipation balance for a 2D Allen--Cahn FOM trajectory on `[t₁, t₂]`. -/
theorem ac2D_H_sub_H_eq_integral_fom (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    {u : ℝ → ZMod n × ZMod n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy n) u (Set.Icc t₁ t₂)) :
    ac2DH eps dx dy n (u t₂) - ac2DH eps dx dy n (u t₁) =
      -∫ t in t₁..t₂,
        Matrix.qNormSq (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ)
          (ac2DGradH eps dx dy n (u t)) := by
  have hcont : ContinuousOn (fun t ↦ ac2DGradH eps dx dy n (u t)) (Set.Icc t₁ t₂) :=
    (continuous_ac2DGradH eps dx dy n).comp_continuousOn htraj.continuousOn
  have hbal := (H_sub_H_eq_integral_nonpos_of_continuous
    (isNegDef_neg_one_2d (ZMod n × ZMod n)).isNegSemidef ht (hasFDerivAt_ac2DH eps dx dy n) htraj
    hcont).1
  have hintegrand : (fun t ↦ ac2DGradH eps dx dy n (u t) ⬝ᵥ
      (-1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) *ᵥ ac2DGradH eps dx dy n (u t)) =
      fun t ↦ -Matrix.qNormSq (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ)
        (ac2DGradH eps dx dy n (u t)) := by
    ext t
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, ← Matrix.qNormSq_one]
  rwa [hintegrand, intervalIntegral.integral_neg] at hbal

/-- Strict Lyapunov decrease for 2D Allen--Cahn FOM trajectories when `ac2DGradH` never vanishes
on `[t₁, t₂]`. -/
theorem ac2D_H_lt_H_fom (eps dx dy : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n × ZMod n → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy n) u (Set.Icc t₁ t₂))
    (hgrad : ∀ t ∈ Set.Icc t₁ t₂, ac2DGradH eps dx dy n (u t) ≠ 0) :
    ac2DH eps dx dy n (u t₂) < ac2DH eps dx dy n (u t₁) := by
  exact H_lt_H_of_isNegDef (isNegDef_neg_one_2d (ZMod n × ZMod n)) ht
    (hasFDerivAt_ac2DH eps dx dy n) htraj hgrad

/-- Sharp strict Lyapunov decrease for 2D Allen--Cahn FOM trajectories when `ac2DGradH ∘ u` is
nonzero at some point of `[t₁, t₂]`. -/
theorem ac2D_H_lt_H_fom_of_exists_ne_zero (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    {u : ℝ → ZMod n × ZMod n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac2DGradH eps dx dy n) u (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, ac2DGradH eps dx dy n (u t) ≠ 0) :
    ac2DH eps dx dy n (u t₂) < ac2DH eps dx dy n (u t₁) := by
  exact H_lt_H_of_isNegDef_of_continuous (isNegDef_neg_one_2d (ZMod n × ZMod n)) ht
    (hasFDerivAt_ac2DH eps dx dy n) htraj
    ((continuous_ac2DGradH eps dx dy n).comp_continuousOn htraj.continuousOn) hne

/-- Intrusive *SP-G* ROM energy decay for 2D Allen--Cahn for any projection matrix `Phi`. -/
theorem ac2D_spg_H_le_H {r : Type*} [Fintype r] (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (Phi : Matrix (ZMod n × ZMod n) r ℝ) {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac2DGradH eps dx dy n) Phi) ur (Set.Icc t₁ t₂)) :
    reducedH (ac2DH eps dx dy n) Phi (ur t₂) ≤ reducedH (ac2DH eps dx dy n) Phi (ur t₁) := by
  exact spg_H_le_H_of_isNegSemidef (isNegDef_neg_one_2d (ZMod n × ZMod n)).isNegSemidef Phi ht
    (hasFDerivAt_ac2DH eps dx dy n) htraj

/-- Integral dissipation balance for the *SP-G* ROM of 2D Allen--Cahn under orthonormal `Phi`. -/
theorem ac2D_spg_H_sub_H_eq_integral_of_isQOrthonormal {r : Type*} [Fintype r] [DecidableEq r]
    (eps dx dy : ℝ) (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n × ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) Phi)
    {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac2DGradH eps dx dy n) Phi) ur (Set.Icc t₁ t₂)) :
    reducedH (ac2DH eps dx dy n) Phi (ur t₂) - reducedH (ac2DH eps dx dy n) Phi (ur t₁) =
      -∫ t in t₁..t₂, Matrix.qNormSq (1 : Matrix r r ℝ)
        (reducedGradH (ac2DGradH eps dx dy n) Phi (ur t)) := by
  have hcont : ContinuousOn (fun t ↦ reducedGradH (ac2DGradH eps dx dy n) Phi (ur t))
      (Set.Icc t₁ t₂) :=
    (continuous_reducedGradH (continuous_ac2DGradH eps dx dy n) Phi).comp_continuousOn
      htraj.continuousOn
  have hbal := (H_sub_H_eq_integral_nonpos_of_continuous
    (reducedOperator_isNegSemidef (isNegDef_neg_one_2d (ZMod n × ZMod n)).isNegSemidef Phi) ht
    (fun z ↦ hasFDerivAt_reducedH Phi z (hasFDerivAt_ac2DH eps dx dy n (Phi *ᵥ z))) htraj
    hcont).1
  have hred : reducedOperator Phi (-1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) = -1 :=
    reducedOperator_neg_one_of_isQOrthonormal_2d hPhi
  have hintegrand : (fun t ↦ reducedGradH (ac2DGradH eps dx dy n) Phi (ur t) ⬝ᵥ
      reducedOperator Phi (-1) *ᵥ reducedGradH (ac2DGradH eps dx dy n) Phi (ur t)) =
      fun t ↦ -Matrix.qNormSq (1 : Matrix r r ℝ)
        (reducedGradH (ac2DGradH eps dx dy n) Phi (ur t)) := by
    ext t
    rw [hred, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, ← Matrix.qNormSq_one]
  rwa [hintegrand, intervalIntegral.integral_neg] at hbal

/-- Strict Lyapunov decrease for the 2D Allen--Cahn *SP-G* ROM under orthonormal `Phi`. -/
theorem ac2D_spg_H_lt_H_of_isQOrthonormal {r : Type*} [Fintype r] [DecidableEq r]
    (eps dx dy : ℝ) (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n × ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) Phi)
    {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac2DGradH eps dx dy n) Phi) ur (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, reducedGradH (ac2DGradH eps dx dy n) Phi (ur t) ≠ 0) :
    reducedH (ac2DH eps dx dy n) Phi (ur t₂) < reducedH (ac2DH eps dx dy n) Phi (ur t₁) := by
  exact spg_H_lt_H_of_isNegDef_of_continuous (isNegDef_neg_one_2d (ZMod n × ZMod n))
    hPhi.mulVec_injective ht (hasFDerivAt_ac2DH eps dx dy n) htraj
    ((continuous_reducedGradH (continuous_ac2DGradH eps dx dy n) Phi).comp_continuousOn
      htraj.continuousOn)
    hne

/-- Dissipative *GP-OpInf* ROM energy decay for 2D Allen--Cahn when `IsNegSemidef Dr`. -/
theorem ac2D_gpOpInf_H_le_H {r : Type*} [Fintype r] (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    {Dr : Matrix r r ℝ} (hDr : IsNegSemidef Dr) (Phi : Matrix (ZMod n × ZMod n) r ℝ)
    {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGPOpInfTrajectoryOn Dr (ac2DGradH eps dx dy n) Phi ur (Set.Icc t₁ t₂)) :
    reducedH (ac2DH eps dx dy n) Phi (ur t₂) ≤ reducedH (ac2DH eps dx dy n) Phi (ur t₁) := by
  exact gpOpInf_H_le_H_of_isNegSemidef hDr Phi ht (hasFDerivAt_ac2DH eps dx dy n) htraj

/-- Strict *GP-OpInf* ROM energy decrease for 2D Allen--Cahn when `IsNegDef Dr` and the reduced
gradient is nonzero at some point of `[t₁, t₂]`. -/
theorem ac2D_gpOpInf_H_lt_H {r : Type*} [Fintype r] (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    {Dr : Matrix r r ℝ} (hDr : IsNegDef Dr) (Phi : Matrix (ZMod n × ZMod n) r ℝ)
    {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGPOpInfTrajectoryOn Dr (ac2DGradH eps dx dy n) Phi ur (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, reducedGradH (ac2DGradH eps dx dy n) Phi (ur t) ≠ 0) :
    reducedH (ac2DH eps dx dy n) Phi (ur t₂) < reducedH (ac2DH eps dx dy n) Phi (ur t₁) := by
  exact gpOpInf_H_lt_H_of_isNegDef_of_continuous hDr Phi ht (hasFDerivAt_ac2DH eps dx dy n) htraj
    ((continuous_reducedGradH (continuous_ac2DGradH eps dx dy n) Phi).comp_continuousOn
      ((isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj).continuousOn))
    hne

/-- Global one-sided dissipativity inequality for the 2D Allen--Cahn FOM vector field:
`(u - v) ⬝ᵥ (fomRhs (-1) (ac2DGradH eps dx dy n) u - fomRhs (-1) (ac2DGradH eps dx dy n) v)
≤ (u - v) ⬝ᵥ (u - v)`. -/
theorem ac2D_fomRhs_one_sided_bound (eps dx dy : ℝ) (n : ℕ) [NeZero n]
    (u v : ZMod n × ZMod n → ℝ) :
    (u - v) ⬝ᵥ
        (fomRhs (-1) (ac2DGradH eps dx dy n) u - fomRhs (-1) (ac2DGradH eps dx dy n) v) ≤
      (u - v) ⬝ᵥ (u - v) := by
  have hdiff : fomRhs (-1) (ac2DGradH eps dx dy n) u - fomRhs (-1) (ac2DGradH eps dx dy n) v =
      eps ^ 2 • (ac2DLaplacian dx dy n *ᵥ (u - v)) + (u - v) - fun p ↦ u p ^ 3 - v p ^ 3 := by
    rw [fomRhs_neg_one_ac2DGradH, fomRhs_neg_one_ac2DGradH, Matrix.mulVec_sub, smul_sub]
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hmat : eps ^ 2 * ((u - v) ⬝ᵥ (ac2DLaplacian dx dy n *ᵥ (u - v))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg eps)
      ((isNegSemidef_iff.mp (isNegSemidef_ac2DLaplacian dx dy n)) (u - v))
  have hcub : 0 ≤ (u - v) ⬝ᵥ (fun p ↦ u p ^ 3 - v p ^ 3) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ cubic_diff_mul_nonneg_2d (u p) (v p)
  linarith

/-- Global logarithmic Lipschitz bound
`Matrix.qLogLipschitzConst 1 (fomRhs (-1) (ac2DGradH eps dx dy n)) ≤ 1` for the 2D Allen--Cahn FOM
vector field. -/
theorem ac2D_qLogLipschitzConst_fomRhs_le_one (eps dx dy : ℝ) (n : ℕ) [NeZero n] :
    Matrix.qLogLipschitzConst (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ)
      (fomRhs (-1) (ac2DGradH eps dx dy n)) ≤ 1 := by
  refine qLogLipschitzConst_one_le_of_forall_2d fun u v ↦ ?_
  simpa only [one_mul] using ac2D_fomRhs_one_sided_bound eps dx dy n u v

/-- Global logarithmic Lipschitz bound for the 2D Allen--Cahn *SP-G* ROM vector field under an
orthonormal basis `Phi`. -/
theorem ac2D_qLogLipschitzConst_spgRhs_le_one {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    (eps dx dy : ℝ) (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n × ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) Phi) :
    Matrix.qLogLipschitzConst (1 : Matrix r r ℝ)
      (gpOpInfRhs (-1) (ac2DGradH eps dx dy n) Phi) ≤ 1 := by
  refine qLogLipschitzConst_one_le_of_forall_2d fun yr₁ yr₂ ↦ ?_
  have hrhs : ∀ yr : r → ℝ,
      gpOpInfRhs (-1) (ac2DGradH eps dx dy n) Phi yr =
        Phiᵀ *ᵥ fomRhs (-1) (ac2DGradH eps dx dy n) (Phi *ᵥ yr) := fun yr ↦ by
    rw [gpOpInfRhs_def, reducedGradH_def, fomRhs_def, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
  rw [hrhs, hrhs, ← Matrix.mulVec_sub, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnorm : dotProduct (yr₁ - yr₂) (yr₁ - yr₂) =
      dotProduct (Phi *ᵥ (yr₁ - yr₂)) (Phi *ᵥ (yr₁ - yr₂)) := by
    simpa only [Matrix.qNormSq_one] using (hPhi.qNormSq_mulVec (yr₁ - yr₂)).symm
  rw [one_mul, hnorm, Matrix.mulVec_sub]
  exact ac2D_fomRhs_one_sided_bound eps dx dy n (Phi *ᵥ yr₁) (Phi *ᵥ yr₂)

/-- Two-disk parametric initial condition for the 2D Allen--Cahn equation. -/
def ac2DInitialU (r eps x y mu : ℝ) : ℝ :=
  max
    (Real.tanh ((r - Real.sqrt ((x - r * (7 / 10 - mu)) ^ 2 + (y + r * mu) ^ 2)) / eps))
    (Real.tanh ((r - Real.sqrt ((x + r * (7 / 10 - mu)) ^ 2 + (y - r * mu) ^ 2)) / eps))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac2DInitialU`. -/
theorem ac2DInitialU_def (r eps x y mu : ℝ) :
    ac2DInitialU r eps x y mu =
      max
        (Real.tanh ((r - Real.sqrt ((x - r * (7 / 10 - mu)) ^ 2 + (y + r * mu) ^ 2)) / eps))
        (Real.tanh ((r - Real.sqrt ((x + r * (7 / 10 - mu)) ^ 2 + (y - r * mu) ^ 2)) / eps)) := by
  rfl

/-- Strict lower bound `-1 < ac2DInitialU r eps x y mu`. -/
theorem neg_one_lt_ac2DInitialU (r eps x y mu : ℝ) : -1 < ac2DInitialU r eps x y mu := by
  rw [ac2DInitialU_def]; exact lt_max_of_lt_left (Real.neg_one_lt_tanh _)

/-- Strict upper bound `ac2DInitialU r eps x y mu < 1`. -/
theorem ac2DInitialU_lt_one (r eps x y mu : ℝ) : ac2DInitialU r eps x y mu < 1 := by
  rw [ac2DInitialU_def]; exact max_lt (Real.tanh_lt_one _) (Real.tanh_lt_one _)

/-- Strict phase-field interval bound `|ac2DInitialU r eps x y mu| < 1`. -/
theorem abs_ac2DInitialU_lt_one (r eps x y mu : ℝ) : |ac2DInitialU r eps x y mu| < 1 := by
  exact abs_lt.mpr ⟨neg_one_lt_ac2DInitialU r eps x y mu, ac2DInitialU_lt_one r eps x y mu⟩

/-- Central inversion symmetry `ac2DInitialU r eps (-x) (-y) mu = ac2DInitialU r eps x y mu`. -/
theorem ac2DInitialU_neg_neg_eq (r eps x y mu : ℝ) :
    ac2DInitialU r eps (-x) (-y) mu = ac2DInitialU r eps x y mu := by
  have h1 : (-x - r * (7 / 10 - mu)) ^ 2 + (-y + r * mu) ^ 2 =
      (x + r * (7 / 10 - mu)) ^ 2 + (y - r * mu) ^ 2 := by ring
  have h2 : (-x + r * (7 / 10 - mu)) ^ 2 + (-y - r * mu) ^ 2 =
      (x - r * (7 / 10 - mu)) ^ 2 + (y + r * mu) ^ 2 := by ring
  rw [ac2DInitialU_def, ac2DInitialU_def, h1, h2, max_comm]

/-- At the first disk center `(r * (7 / 10 - mu), -r * mu)`, `ac2DInitialU` is at least
`Real.tanh (r / eps)`. -/
theorem ac2DInitialU_center_ge (r eps mu : ℝ) :
    Real.tanh (r / eps) ≤ ac2DInitialU r eps (r * (7 / 10 - mu)) (-r * mu) mu := by
  rw [ac2DInitialU_def]
  have hzero : (r * (7 / 10 - mu) - r * (7 / 10 - mu)) ^ 2 + (-r * mu + r * mu) ^ 2 = 0 := by
    ring
  rw [hzero, Real.sqrt_zero, sub_zero]
  exact le_max_left _ _

/-- Strict positivity of `ac2DInitialU` at the first disk center `(r * (7 / 10 - mu), -r * mu)`
when `0 < r` and `0 < eps`. -/
theorem ac2DInitialU_center_pos {r eps : ℝ} (hr : 0 < r) (heps : 0 < eps) (mu : ℝ) :
    0 < ac2DInitialU r eps (r * (7 / 10 - mu)) (-r * mu) mu := by
  have hq : 0 < r / eps := div_pos hr heps
  have hsinh : 0 < Real.sinh (r / eps) := by
    rw [Real.sinh_eq]
    linarith [Real.one_lt_exp_iff.mpr hq, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)]
  have htanh : 0 < Real.tanh (r / eps) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh (Real.cosh_pos (r / eps))
  exact lt_of_lt_of_le htanh (ac2DInitialU_center_ge r eps mu)

end AllenCahn2D

end Papers.arxiv_2401_12138
