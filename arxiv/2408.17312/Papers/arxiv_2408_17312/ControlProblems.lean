module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, James R. Maddison, and
   John W. Pearson, "Automatic Differentiation for All-at-once Systems Arising in Certain
   PDE-Constrained Optimization Problems", arXiv:2408.17312 (v1, Control_Class.tex),
   https://arxiv.org/abs/2408.17312. Original paper copyright (c) 2024 Santolo Leveque,
   James R. Maddison, and John W. Pearson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_17312.InstationaryKKT
public import Papers.arxiv_2408_17312.MatchingPreconditioner
public import Papers.arxiv_2408_17312.StationaryKKT

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Incompressible Saddle-Point KKT Systems, Linearizations, and Model Control Problems

Formalization of the incompressible coupled KKT saddle-point formulation, Picard vs.
Gauss–Newton nonlinear iteration analysis, and benchmark PDE-constrained optimal control
problems of Santolo Leveque, James R. Maddison, and John W. Pearson, *Automatic Differentiation
for All-at-once Systems Arising in Certain PDE-Constrained Optimization Problems*
(`arXiv:2408.17312v1`, `Control_Class.tex`):

1. **Incompressible coupled KKT system and inf–sup Schur positivity**:
   `incompressibleDivBlock`, `incompressibleAllAtOnceMatrix`, `incompressibleSchurComplement`,
   `incompressibleIdealPrecond`, and `incompressiblePCDPrecond`, proving that discrete inf–sup
   stability (`Function.Injective Divᵀ.mulVec`) implies positive definiteness of the exact Schur
   complement `incompressibleSchurComplement`, invertibility of the coupled saddle-point system,
   spectrum `{1}` and minimal polynomial degree `2` for the ideal outer preconditioner, and
   nonsingularity of the outer PCD preconditioner.
2. **Picard vs. Gauss–Newton linearization**:
   `picardConvectionDiffOp` and `gaussNewtonPrimalBlock`, proving that skew-symmetric discrete
   convection preserves positive definiteness of `B + Bᵀ` under Picard linearization, whereas an
   unsymmetrized or negative-definite Gauss–Newton adjoint-convection block destroys symmetry or
   positive definiteness of the `(1,1)` block.
3. **Model PDE-constrained optimal control problems (Sections 3.2, 4.1, and 4.2)**:
   - Heat control (`heatDesiredState`, `heatForcing`, `heatDesiredState_eq_zero_of_boundary`,
     `heatTrapezoidalKKT_isUnit`).
   - Poisson control on `(-1, 1)^2` (`poissonDesiredState`, `poissonExactOptimalState`,
     `poissonExactOptimalControl`, `poissonExactOptimalAdjoint`, exact boundary condition,
     Laplacian, and continuous KKT PDE verification).
   - Time-dependent Navier–Stokes control on `(-1, 1)^2 × (0, 2)` (`nsBoundaryVelocity`,
     `nsVortexC1`, `nsVortexC2`, `nsDesiredVelocity`, vortex support disjointness, boundary
     vanishing, and exact pointwise divergence-freeness).

## Main declarations

- Incompressible KKT & preconditioning: `incompressibleDivBlock`, `incompressibleDivBlock_def`,
  `incompressibleAllAtOnceMatrix`, `incompressibleAllAtOnceMatrix_def`,
  `incompressibleSchurComplement`, `incompressibleSchurComplement_def`,
  `incompressibleIdealPrecond`, `incompressibleIdealPrecond_def`, `incompressiblePCDPrecond`,
  `incompressiblePCDPrecond_def`, `injective_incompressibleDivBlock_transpose`,
  `posDef_incompressibleSchurComplement`, `isSymm_incompressibleAllAtOnceMatrix`,
  `isUnit_incompressibleAllAtOnceMatrix`, `spectrum_incompressibleIdealPrecond_real`,
  `minpoly_natDegree_incompressibleIdealPrecond_eq_two`,
  `gmresIterate_incompressibleIdealPrecond_two`, `isUnit_incompressiblePCDPrecond`.
- Picard vs. Gauss–Newton linearization: `picardConvectionDiffOp`, `picardConvectionDiffOp_def`,
  `picardConvectionDiffOp_add_transpose`, `posDef_picardConvectionDiffOp_add_transpose`,
  `gaussNewtonPrimalBlock`, `gaussNewtonPrimalBlock_def`,
  `not_isSymm_gaussNewtonPrimalBlock`, `not_posDef_gaussNewtonPrimalBlock_of_neg_shift`.
- Heat control (Section 3.2): `heatDesiredState`, `heatDesiredState_def`, `heatForcing`,
  `heatForcing_def`, `heatDesiredState_eq_zero_of_boundary`, `heatForcing_eq_zero_of_boundary`,
  `heatTrapezoidalKKT_isUnit`.
- Poisson control (Section 4.1): `poissonDesiredState`, `poissonDesiredState_def`,
  `poissonDesiredState_eq_one_of_boundary`, `neg_laplacian_poissonDesiredState`,
  `poissonExactOptimalState`, `poissonExactOptimalControl`, `poissonExactOptimalAdjoint`,
  `poissonExactOptimalState_eq_one_of_boundary`, `neg_laplacian_poissonExactOptimalState`,
  `poissonExact_adjoint_pde`, `poissonExact_control_optimality`.
- Navier–Stokes control (Section 4.2): `nsBoundaryVelocity`, `nsBoundaryVelocity_def`,
  `nsVortexC1`, `nsVortexC1_def`, `nsVortexC2`, `nsVortexC2_def`, `nsDesiredVelocity`,
  `nsDesiredVelocity_def`, `nsVortexC1_nonneg_imp_bounds`, `nsVortexC2_nonneg_imp_bounds`,
  `not_nsVortexC1_and_nsVortexC2_nonneg`, `nsDesiredVelocity_eq_zero_of_boundary`,
  `nsDesiredVelocity_div_free_vortex1`.

## Source correspondence

Formalizes `Control_Class.tex` (`arXiv:2408.17312v1`, strictly
compiled content before `\end{document}`):
- Coupled incompressible saddle-point system and inf–sup stability (`Control_Class.tex`,
  lines 431–437, 575–578, and `\label{incompressible_Schur_appr}` at lines 749–783):
  `incompressibleDivBlock`, `incompressibleAllAtOnceMatrix`, `incompressibleSchurComplement`,
  `incompressibleIdealPrecond`, `incompressiblePCDPrecond`,
  `injective_incompressibleDivBlock_transpose`, `posDef_incompressibleSchurComplement`,
  `isUnit_incompressibleAllAtOnceMatrix`, `spectrum_incompressibleIdealPrecond_real`,
  `minpoly_natDegree_incompressibleIdealPrecond_eq_two`,
  `gmresIterate_incompressibleIdealPrecond_two`, `isUnit_incompressiblePCDPrecond`.
- Picard vs. Gauss–Newton linearization (`Control_Class.tex`, lines 584–586, 798–802, and
  Table `\label{table_problems}`): `picardConvectionDiffOp`,
  `posDef_picardConvectionDiffOp_add_transpose`, `gaussNewtonPrimalBlock`,
  `not_isSymm_gaussNewtonPrimalBlock`, `not_posDef_gaussNewtonPrimalBlock_of_neg_shift`.
- Heat control problem (`Control_Class.tex`, `\label{sec_3_2}`, lines 479–497 and Figure
  `\label{heat_control_code}`): `heatDesiredState`, `heatForcing`,
  `heatDesiredState_eq_zero_of_boundary`, `heatTrapezoidalKKT_isUnit`.
- Poisson control problem (`Control_Class.tex`, `\label{sec_4_1}`, lines 833–855 and Figure
  `\label{Poisson_control_code}`): `poissonDesiredState`,
  `poissonDesiredState_eq_one_of_boundary`, `neg_laplacian_poissonDesiredState`,
  `poissonExactOptimalState`, `poissonExactOptimalControl`, `poissonExactOptimalAdjoint`,
  `neg_laplacian_poissonExactOptimalState`, `poissonExact_adjoint_pde`.
- Navier–Stokes control problem (`Control_Class.tex`, `\label{sec_4_2}`, lines 949–1012 and Figure
  `\label{Navier_Stokes_code}`): `nsBoundaryVelocity`, `nsVortexC1`, `nsVortexC2`,
  `nsDesiredVelocity`, `not_nsVortexC1_and_nsVortexC2_nonneg`,
  `nsDesiredVelocity_eq_zero_of_boundary`, `nsDesiredVelocity_div_free_vortex1`,
  `nsDesiredVelocity_div_free_vortex2`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17312

open Matrix
open scoped Kronecker MatrixOrder

/-! ### 1. Incompressible Coupled KKT Saddle-Point System and Inf–Sup Schur Positivity -/

section IncompressibleBasic

variable {v p : Type*}

/-- Block-diagonal negative divergence operator `(I_m ⊗ₖ (-Div))` coupling `m` space–time
velocity levels to `m` pressure levels (`Control_Class.tex`, lines 751–755). -/
def incompressibleDivBlock (m : ℕ) (Div : Matrix p v ℝ) :
    Matrix (Fin m × p) (Fin m × v) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div)

/-- Definitional unfolding of `incompressibleDivBlock`. -/
theorem incompressibleDivBlock_def (m : ℕ) (Div : Matrix p v ℝ) :
    incompressibleDivBlock m Div = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div) := rfl

/-- Coupled velocity–pressure KKT saddle-point matrix `[[A, Bᵀ], [B, 0]]` with
`B = incompressibleDivBlock m Div` and zero `(2,2)` pressure block. -/
def incompressibleAllAtOnceMatrix (m : ℕ) (A : Matrix (Fin m × v) (Fin m × v) ℝ)
    (Div : Matrix p v ℝ) :
    Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ :=
  allAtOnceMatrix A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0

/-- Definitional unfolding of `incompressibleAllAtOnceMatrix`. -/
theorem incompressibleAllAtOnceMatrix_def (m : ℕ) (A : Matrix (Fin m × v) (Fin m × v) ℝ)
    (Div : Matrix p v ℝ) :
    incompressibleAllAtOnceMatrix m A Div =
      allAtOnceMatrix A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0 := rfl

/-- Symmetry of `incompressibleAllAtOnceMatrix` when `A` is symmetric. -/
theorem isSymm_incompressibleAllAtOnceMatrix (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.IsSymm) (Div : Matrix p v ℝ) :
    (incompressibleAllAtOnceMatrix m A Div).IsSymm := by
  rw [incompressibleAllAtOnceMatrix_def, allAtOnceMatrix_same_eq_stabilizedSaddleMatrix]
  exact isSymm_stabilizedSaddleMatrix hA isSymm_zero _

/-- Discrete inf–sup / full row-rank preservation: if `Divᵀ` is injective (no spurious pressure
modes), then `(incompressibleDivBlock m Div)ᵀ` is injective for every `m : ℕ`. -/
theorem injective_incompressibleDivBlock_transpose [Fintype p] (m : ℕ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec) :
    Function.Injective (incompressibleDivBlock m Div)ᵀ.mulVec := by
  have htr : (incompressibleDivBlock m Div)ᵀ =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Divᵀ) := by
    ext ⟨k, j⟩ ⟨k', i⟩
    simp only [incompressibleDivBlock, transpose_apply, kroneckerMap_apply]
    by_cases hk : k' = k
    · subst hk
      simp
    · have hk' : k ≠ k' := Ne.symm hk
      simp [hk, hk']
  have heval : ∀ (q : Fin m × p → ℝ) (k : Fin m) (j : v),
      (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Divᵀ)) *ᵥ q) (k, j) =
        -(Divᵀ *ᵥ fun i ↦ q (k, i)) j := by
    intro q k j
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · simp [Finset.sum_neg_distrib]
    · intro k' _ hk'
      simp [Ne.symm hk']
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  intro q₁ q₂ heq
  ext ⟨k, j⟩
  have hslice : (fun i ↦ q₁ (k, i)) = (fun i ↦ q₂ (k, i)) := by
    apply hDiv
    ext i
    have h1 : (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Divᵀ)) *ᵥ q₁) (k, i) =
        (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Divᵀ)) *ᵥ q₂) (k, i) := by
      rw [← htr]
      exact congrFun heq (k, i)
    rw [heval q₁ k i, heval q₂ k i, neg_inj] at h1
    exact h1
  exact congrFun hslice j

end IncompressibleBasic

section IncompressibleSchurAndPrecond

variable {v p : Type*} [Fintype v] [DecidableEq v]

/-- Exact negative pressure Schur complement `B * A⁻¹ * Bᵀ` for `incompressibleAllAtOnceMatrix`. -/
noncomputable def incompressibleSchurComplement (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    Matrix (Fin m × p) (Fin m × p) ℝ :=
  negSchurComplement A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0

/-- Definitional unfolding of `incompressibleSchurComplement`. -/
theorem incompressibleSchurComplement_def (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    incompressibleSchurComplement m A Div =
      negSchurComplement A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0 := rfl

/-- Ideal outer block lower-triangular preconditioner `[[A, 0], [B, -S]]` for the coupled
incompressible system. -/
noncomputable def incompressibleIdealPrecond (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ :=
  idealBlockPrecond A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0

/-- Definitional unfolding of `incompressibleIdealPrecond`. -/
theorem incompressibleIdealPrecond_def (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    incompressibleIdealPrecond m A Div =
      idealBlockPrecond A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0 := rfl

/-- **Inf–sup Schur complement positivity**: when `A` is symmetric positive definite and `Divᵀ`
is injective, `incompressibleSchurComplement m A Div` is symmetric positive definite. -/
theorem posDef_incompressibleSchurComplement [Fintype p] (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.PosDef)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    (incompressibleSchurComplement m A Div).PosDef := by
  let B := incompressibleDivBlock m Div
  have hAinv : A⁻¹.PosDef := by
    have hHerm : A⁻¹.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv,
        hA.isHermitian.isSymm.eq]
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hAx : A *ᵥ (A⁻¹ *ᵥ x) = x := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
        one_mulVec]
    have hne : A⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx (by rw [← hAx, h0, mulVec_zero])
    have hpos := hA.dotProduct_mulVec_pos hne
    rw [star_trivial, hAx] at hpos
    have hsym : (A⁻¹ *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_comm _ _
    linarith
  have hHermS : (incompressibleSchurComplement m A Div).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, incompressibleSchurComplement_def,
      negSchurComplement_def, zero_add, Matrix.transpose_mul, Matrix.transpose_mul,
      transpose_transpose, hAinv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHermS, fun q hq ↦ ?_⟩
  rw [star_trivial, incompressibleSchurComplement_def, negSchurComplement_def, zero_add]
  have hBtq : Bᵀ *ᵥ q ≠ 0 := fun h0 ↦
    hq (injective_incompressibleDivBlock_transpose m hDiv (by rw [h0, mulVec_zero]))
  have hquad : q ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm, ← mulVec_mulVec, dotProduct_comm]
  rw [hquad]
  simpa only [star_trivial] using hAinv.dotProduct_mulVec_pos hBtq

/-- Approximate outer block lower-triangular preconditioner using `pcdSchurApprox m Kp Ap Mp`. -/
noncomputable def incompressiblePCDPrecond [Fintype p] [DecidableEq p] (m : ℕ)
    (ATilde : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ)
    (Kp : Matrix p p ℝ) (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ :=
  approxBlockPrecond ATilde (incompressibleDivBlock m Div) (pcdSchurApprox m Kp Ap Mp)

omit [Fintype v] [DecidableEq v] in
/-- Definitional unfolding of `incompressiblePCDPrecond`. -/
theorem incompressiblePCDPrecond_def [Fintype p] [DecidableEq p] (m : ℕ)
    (ATilde : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ)
    (Kp : Matrix p p ℝ) (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    incompressiblePCDPrecond m ATilde Div Kp Ap Mp =
      approxBlockPrecond ATilde (incompressibleDivBlock m Div) (pcdSchurApprox m Kp Ap Mp) := rfl

variable [Fintype p] [DecidableEq p]

/-- Invertibility of `incompressibleAllAtOnceMatrix` under `A.PosDef` and inf–sup stability. -/
theorem isUnit_incompressibleAllAtOnceMatrix (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.PosDef)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    IsUnit (incompressibleAllAtOnceMatrix m A Div) := by
  rw [incompressibleAllAtOnceMatrix_def,
    isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement _ _ _ hA.isUnit]
  exact (posDef_incompressibleSchurComplement m hA hDiv).isUnit

/-- Real spectrum of the ideally preconditioned incompressible system equals `{1}`. -/
theorem spectrum_incompressibleIdealPrecond_real (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.PosDef)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ
      ((incompressibleIdealPrecond m A Div)⁻¹ * incompressibleAllAtOnceMatrix m A Div)) :
    μ = 1 := by
  by_cases hne : Nonempty ((Fin m × v) ⊕ (Fin m × p))
  · rw [incompressibleIdealPrecond_def, incompressibleAllAtOnceMatrix_def,
      spectrum_idealPrecond_real hA.isUnit
        (posDef_incompressibleSchurComplement m hA hDiv).isUnit] at hμ
    exact Set.mem_singleton_iff.mp hμ
  · have : IsEmpty ((Fin m × v) ⊕ (Fin m × p)) := not_nonempty_iff.mp hne
    have : Subsingleton
        (Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ) := inferInstance
    rw [spectrum.of_subsingleton] at hμ
    exact False.elim hμ

/-- Minimal polynomial degree of `(incompressibleIdealPrecond m A Div)⁻¹ *
incompressibleAllAtOnceMatrix m A Div` is `2` whenever `0 < m` and `Div ≠ 0`. -/
theorem minpoly_natDegree_incompressibleIdealPrecond_eq_two (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.PosDef)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec)
    (hm : 0 < m) (hDiv_ne : Div ≠ 0) :
    (minpoly ℝ
      ((incompressibleIdealPrecond m A Div)⁻¹ *
        incompressibleAllAtOnceMatrix m A Div)).natDegree = 2 := by
  refine (minpoly_natDegree_idealPrecond_eq_two_iff hA.isUnit
    (posDef_incompressibleSchurComplement m hA hDiv).isUnit).mpr ?_
  intro hB0
  rw [incompressibleDivBlock_def] at hB0
  apply hDiv_ne
  ext i j
  have h00 : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div)) (⟨0, hm⟩, i) (⟨0, hm⟩, j) =
      (0 : Matrix (Fin m × p) (Fin m × v) ℝ) (⟨0, hm⟩, i) (⟨0, hm⟩, j) :=
    congrFun (congrFun hB0 (⟨0, hm⟩, i)) (⟨0, hm⟩, j)
  simp only [kroneckerMap_apply, one_apply_eq, one_mul] at h00
  exact neg_eq_zero.mp h00

/-- Exact 2-iteration GMRES convergence for `incompressibleIdealPrecond`. -/
theorem gmresIterate_incompressibleIdealPrecond_two (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.PosDef)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec)
    (b : (Fin m × v) ⊕ (Fin m × p) → ℝ)
    (x₀ : EuclideanSpace ℝ ((Fin m × v) ⊕ (Fin m × p))) :
    ((incompressibleIdealPrecond m A Div)⁻¹ * incompressibleAllAtOnceMatrix m A Div).gmresIterate
        ((incompressibleIdealPrecond m A Div)⁻¹.toEuclideanLin (WithLp.toLp 2 b)) x₀ 2 =
      (incompressibleAllAtOnceMatrix m A Div)⁻¹.toEuclideanLin (WithLp.toLp 2 b) :=
  gmresIterate_idealPrecond_two hA.isUnit
    (posDef_incompressibleSchurComplement m hA hDiv).isUnit b x₀

/-- Invertibility of the outer PCD preconditioner `incompressiblePCDPrecond`. -/
theorem isUnit_incompressiblePCDPrecond (m : ℕ)
    {ATilde : Matrix (Fin m × v) (Fin m × v) ℝ} (Div : Matrix p v ℝ)
    {Kp : Matrix p p ℝ} {Ap : Matrix (Fin m × p) (Fin m × p) ℝ} {Mp : Matrix p p ℝ}
    (hATilde : IsUnit ATilde) (hKp : IsUnit Kp) (hAp : IsUnit Ap) (hMp : IsUnit Mp) :
    IsUnit (incompressiblePCDPrecond m ATilde Div Kp Ap Mp) :=
  isUnit_incompressibleBlockPrecond m Div hATilde hKp hAp hMp

end IncompressibleSchurAndPrecond

/-! ### 2. Picard vs. Gauss–Newton Linearization of Convective Nonlinearities -/

section PicardVsGaussNewton

variable {v : Type*}

/-- Picard-linearized time-stepped convection–diffusion operator `M + τ • (ν • K + N)`, where `N`
represents the skew-symmetric discrete convection matrix around the previous iterate
(`Control_Class.tex`, lines 584–586 and Table `\label{table_problems}`). -/
def picardConvectionDiffOp (M K N : Matrix v v ℝ) (ν τ : ℝ) : Matrix v v ℝ :=
  M + τ • (ν • K + N)

/-- Definitional unfolding of `picardConvectionDiffOp`. -/
theorem picardConvectionDiffOp_def (M K N : Matrix v v ℝ) (ν τ : ℝ) :
    picardConvectionDiffOp M K N ν τ = M + τ • (ν • K + N) := rfl

/-- When `M` and `K` are symmetric and `N` is skew-symmetric (`Nᵀ = -N`), the symmetric part of
`picardConvectionDiffOp M K N ν τ` cancels `N` completely. -/
theorem picardConvectionDiffOp_add_transpose {M K N : Matrix v v ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hN : Nᵀ = -N) (ν τ : ℝ) :
    picardConvectionDiffOp M K N ν τ + (picardConvectionDiffOp M K N ν τ)ᵀ =
      (2 : ℝ) • M + (2 * τ * ν) • K := by
  rw [picardConvectionDiffOp_def]
  ext i j
  have hMij : M j i = M i j := congrFun (congrFun hM.eq i) j
  have hKij : K j i = K i j := congrFun (congrFun hK.eq i) j
  have hNij : N j i = -N i j := congrFun (congrFun hN i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hMij,
    hKij, hNij]
  ring

/-- **Picard positive-definiteness preservation**: for `M.PosDef`, `K.PosSemidef`, `0 < ν`,
`0 < τ`, and skew-symmetric discrete convection `Nᵀ = -N`, the symmetric part `B + Bᵀ` of the
Picard operator is strictly positive definite, guaranteeing the `[1 / 2, 1)` proportional
matching spectral enclosure. -/
theorem posDef_picardConvectionDiffOp_add_transpose {M K N : Matrix v v ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hN : Nᵀ = -N) {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    (picardConvectionDiffOp M K N ν τ + (picardConvectionDiffOp M K N ν τ)ᵀ).PosDef := by
  rw [picardConvectionDiffOp_add_transpose hM.isHermitian.isSymm hK.isHermitian.isSymm hN ν τ]
  exact (hM.smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef
    (hK.smul (by positivity : 0 ≤ 2 * τ * ν))

/-- Gauss–Newton `(1,1)` primal Hessian block `Mv + G`, incorporating the adjoint-convection
second-derivative coupling matrix `G` (`Control_Class.tex`, lines 798–802). -/
def gaussNewtonPrimalBlock (Mv G : Matrix v v ℝ) : Matrix v v ℝ := Mv + G

/-- Definitional unfolding of `gaussNewtonPrimalBlock`. -/
theorem gaussNewtonPrimalBlock_def (Mv G : Matrix v v ℝ) :
    gaussNewtonPrimalBlock Mv G = Mv + G := rfl

/-- When the adjoint-convection coupling `G` is non-symmetric (`G ≠ Gᵀ`), `gaussNewtonPrimalBlock`
is non-symmetric, so symmetric PCD and matching-square-root preconditioners do not apply. -/
theorem not_isSymm_gaussNewtonPrimalBlock {Mv G : Matrix v v ℝ}
    (hMv : Mv.IsSymm) (hG : G ≠ Gᵀ) :
    ¬ (gaussNewtonPrimalBlock Mv G).IsSymm := by
  intro hsym
  apply hG
  have h1 : (Mv + G)ᵀ = Mv + G := hsym.eq
  rw [transpose_add, hMv.eq] at h1
  exact (add_right_injective Mv h1).symm

/-- Even for symmetric `G`, a sufficiently negative adjoint-convection shift `G = (-c) • Mv`
(`1 ≤ c`) destroys positive definiteness of `gaussNewtonPrimalBlock Mv G`. -/
theorem not_posDef_gaussNewtonPrimalBlock_of_neg_shift [Finite v] [Nonempty v]
    {Mv : Matrix v v ℝ} (hMv : Mv.PosDef) {c : ℝ} (hc : 1 ≤ c) :
    ¬ (gaussNewtonPrimalBlock Mv ((-c) • Mv)).PosDef := by
  have := Fintype.ofFinite v
  intro hpd
  obtain ⟨i₀⟩ := ‹Nonempty v›
  let x : v → ℝ := fun _ ↦ 1
  have hx : x ≠ 0 := fun h0 ↦ by have hval := congrFun h0 i₀; simp [x] at hval
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [star_trivial, gaussNewtonPrimalBlock_def, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hpos
  have hMx : 0 < x ⬝ᵥ (Mv *ᵥ x) := by
    simpa only [star_trivial] using hMv.dotProduct_mulVec_pos hx
  nlinarith

end PicardVsGaussNewton

/-! ### 3. Section 3.2 Heat Control Problem -/

section HeatControlBenchmark

/-- Desired state `v_d(x₁, x₂, t) = t * cos(π(x₁ - 1)/2) * cos(π(x₂ - 1)/2)` from Section 3.2
(`Control_Class.tex`, Figure `\label{heat_control_code}`, line 521). -/
noncomputable def heatDesiredState (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  t * Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2)

/-- Definitional unfolding of `heatDesiredState`. -/
theorem heatDesiredState_def (x : ℝ × ℝ) (t : ℝ) :
    heatDesiredState x t =
      t * Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2) := rfl

/-- Distributed forcing `f(x₁, x₂) = cos(π(x₁ - 1)/2) * cos(π(x₂ - 1)/2)` from Section 3.2
(`Control_Class.tex`, Figure `\label{heat_control_code}`, line 533). -/
noncomputable def heatForcing (x : ℝ × ℝ) : ℝ :=
  Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2)

/-- Definitional unfolding of `heatForcing`. -/
theorem heatForcing_def (x : ℝ × ℝ) :
    heatForcing x =
      Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2) := rfl

/-- Homogeneous Dirichlet boundary vanishing of `heatDesiredState` on `∂(0, 2)^2`. -/
theorem heatDesiredState_eq_zero_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 2 ∨ x.2 = 0 ∨ x.2 = 2) (t : ℝ) :
    heatDesiredState x t = 0 := by
  rw [heatDesiredState_def]
  rcases hx with h1 | h1 | h2 | h2
  · have harg : Real.pi * (x.1 - 1) / 2 = -(Real.pi / 2) := by rw [h1]; ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_mul]
  · have harg : Real.pi * (x.1 - 1) / 2 = Real.pi / 2 := by rw [h1]; ring
    rw [harg, Real.cos_pi_div_two, mul_zero, zero_mul]
  · have harg : Real.pi * (x.2 - 1) / 2 = -(Real.pi / 2) := by rw [h2]; ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · have harg : Real.pi * (x.2 - 1) / 2 = Real.pi / 2 := by rw [h2]; ring
    rw [harg, Real.cos_pi_div_two, mul_zero]

/-- Homogeneous Dirichlet boundary vanishing of `heatForcing` on `∂(0, 2)^2`. -/
theorem heatForcing_eq_zero_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 2 ∨ x.2 = 0 ∨ x.2 = 2) :
    heatForcing x = 0 := by
  have h := heatDesiredState_eq_zero_of_boundary hx 1
  simpa [heatDesiredState_def, heatForcing_def] using h

/-- Well-posedness of the trapezoidal all-at-once KKT matrix (`β = 10⁻⁴`, `τ = 2 / 9`, `K = 10`)
for the Section 3.2 heat control benchmark (`Control_Class.tex`, lines 497 and 540–543). -/
theorem heatTrapezoidalKKT_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) :
    IsUnit (trapezoidalKKTMatrix Mv D (2 / 9 : ℝ) (1e-4 : ℝ) 10) :=
  isUnit_trapezoidalKKTMatrix hMv D (by norm_num) (by norm_num) 10

end HeatControlBenchmark

/-! ### 4. Section 4.1 Poisson Control Problem and Exact Analytical Solution -/

section PoissonControlBenchmark

/-- Desired state `v_d(x₁, x₂) = cos(π x₁ / 2) cos(π x₂ / 2) + 1` on `Ω = (-1, 1)^2`
(`Control_Class.tex`, Section 4.1, lines 851–854). -/
noncomputable def poissonDesiredState (x : ℝ × ℝ) : ℝ :=
  Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) + 1

/-- Definitional unfolding of `poissonDesiredState`. -/
theorem poissonDesiredState_def (x : ℝ × ℝ) :
    poissonDesiredState x =
      Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) + 1 := rfl

private lemma cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one {z : ℝ} (hz : z = -1 ∨ z = 1) :
    Real.cos (Real.pi * z / 2) = 0 := by
  rcases hz with h | h
  · have harg : Real.pi * z / 2 = -(Real.pi / 2) := by rw [h]; ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_two]
  · have harg : Real.pi * z / 2 = Real.pi / 2 := by rw [h]; ring
    rw [harg, Real.cos_pi_div_two]

/-- `poissonDesiredState` satisfies the inhomogeneous Dirichlet boundary condition `v = 1` on
`∂(-1, 1)^2` (`Control_Class.tex`, line 846). -/
theorem poissonDesiredState_eq_one_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1) :
    poissonDesiredState x = 1 := by
  rw [poissonDesiredState_def]
  rcases hx with h1 | h1 | h2 | h2
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl h1), zero_mul, zero_add]
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr h1), zero_mul, zero_add]
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl h2), mul_zero, zero_add]
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr h2), mul_zero, zero_add]

private lemma deriv_cos_pi_div_two (z : ℝ) :
    deriv (fun s : ℝ ↦ Real.cos (Real.pi * s / 2)) z =
      -(Real.pi / 2) * Real.sin (Real.pi * z / 2) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul Real.pi).div_const 2
  rw [hd.cos.deriv]
  ring

private lemma deriv_sin_pi_div_two (z : ℝ) :
    deriv (fun s : ℝ ↦ Real.sin (Real.pi * s / 2)) z =
      (Real.pi / 2) * Real.cos (Real.pi * z / 2) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul Real.pi).div_const 2
  rw [hd.sin.deriv]
  ring

private lemma second_deriv_cos_pi_div_two (z : ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.cos (Real.pi * r / 2)) s) z =
      -(Real.pi ^ 2 / 4) * Real.cos (Real.pi * z / 2) := by
  have hfun : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.cos (Real.pi * r / 2)) s) =
      fun s : ℝ ↦ -(Real.pi / 2) * Real.sin (Real.pi * s / 2) :=
    funext deriv_cos_pi_div_two
  rw [hfun, deriv_const_mul_field, deriv_sin_pi_div_two]
  ring

private lemma second_deriv_const_add_mul_cos (a c z : ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ a + c * Real.cos (Real.pi * r / 2)) s) z =
      c * (-(Real.pi ^ 2 / 4) * Real.cos (Real.pi * z / 2)) := by
  have h1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ a + c * Real.cos (Real.pi * r / 2)) s =
      c * deriv (fun r : ℝ ↦ Real.cos (Real.pi * r / 2)) s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi * r / 2) (Real.pi / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const 2
    have hd : HasDerivAt (fun r : ℝ ↦ a + c * Real.cos (Real.pi * r / 2))
        (c * (-Real.sin (Real.pi * s / 2) * (Real.pi / 2))) s := by
      simpa using (hasDerivAt_const s a).fun_add (hlin.cos.const_mul c)
    rw [hd.deriv, deriv_cos_pi_div_two]
    ring
  rw [funext h1, deriv_const_mul_field, second_deriv_cos_pi_div_two]

private lemma neg_laplacian_sep_cos (a b : ℝ) (x : ℝ × ℝ) :
    -(deriv (fun s ↦ deriv (fun r ↦
        a + b * Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦
        a + b * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2)) s) x.2) =
      b * (Real.pi ^ 2 / 2) * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) := by
  have h1 : (fun r ↦ a + b * Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2)) =
      fun r ↦ a + (b * Real.cos (Real.pi * x.2 / 2)) * Real.cos (Real.pi * r / 2) := by
    ext r; ring
  have h2 : (fun r ↦ a + b * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2)) =
      fun r ↦ a + (b * Real.cos (Real.pi * x.1 / 2)) * Real.cos (Real.pi * r / 2) := by
    ext r; ring
  rw [h1, h2, second_deriv_const_add_mul_cos, second_deriv_const_add_mul_cos]
  ring

/-- **Exact negative Laplacian of `poissonDesiredState`**:
`-Δ v_d(x₁, x₂) = (π² / 2) cos(π x₁ / 2) cos(π x₂ / 2)`. -/
theorem neg_laplacian_poissonDesiredState (x : ℝ × ℝ) :
    -(deriv (fun s ↦ deriv (fun r ↦ poissonDesiredState (r, x.2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦ poissonDesiredState (x.1, r)) s) x.2) =
      (Real.pi ^ 2 / 2) * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) := by
  have h1 : (fun r ↦ poissonDesiredState (r, x.2)) =
      fun r ↦ 1 + (1 : ℝ) * Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2) := by
    ext r; simp [poissonDesiredState_def]; ring
  have h2 : (fun r ↦ poissonDesiredState (x.1, r)) =
      fun r ↦ 1 + (1 : ℝ) * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2) := by
    ext r; simp [poissonDesiredState_def]; ring
  rw [h1, h2, neg_laplacian_sep_cos]
  ring

/-- Analytical optimal state `v*(x₁, x₂)` for the continuous Section 4.1 Poisson control problem
with standard `(1/2)‖v - v_d‖² + (β/2)‖u‖²` scaling. -/
noncomputable def poissonExactOptimalState (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  1 + (1 / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) *
    Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2)

/-- Analytical optimal control `u*(x₁, x₂)` for the continuous Section 4.1 Poisson control
problem. -/
noncomputable def poissonExactOptimalControl (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) *
    Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2)

/-- Analytical optimal adjoint state `ζ*(x₁, x₂) = β u*(x₁, x₂)` for Section 4.1. -/
noncomputable def poissonExactOptimalAdjoint (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  β * poissonExactOptimalControl β x

/-- `poissonExactOptimalState β` satisfies the Dirichlet boundary condition `v* = 1` on
`∂(-1, 1)^2`. -/
theorem poissonExactOptimalState_eq_one_of_boundary (β : ℝ) {x : ℝ × ℝ}
    (hx : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1) :
    poissonExactOptimalState β x = 1 := by
  dsimp only [poissonExactOptimalState]
  rcases hx with h1 | h1 | h2 | h2
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl h1), mul_zero, zero_mul, add_zero]
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr h1), mul_zero, zero_mul, add_zero]
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl h2), mul_zero, add_zero]
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr h2), mul_zero, add_zero]

/-- **Exact state PDE**: `-Δ v* = u*` everywhere on `ℝ × ℝ` for `poissonExactOptimalState β`. -/
theorem neg_laplacian_poissonExactOptimalState (β : ℝ) (x : ℝ × ℝ) :
    -(deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalState β (r, x.2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalState β (x.1, r)) s) x.2) =
      poissonExactOptimalControl β x := by
  dsimp only [poissonExactOptimalState, poissonExactOptimalControl]
  rw [neg_laplacian_sep_cos]
  ring

/-- **Exact adjoint PDE**: `(v* - v_d) - Δ ζ* = 0` everywhere on `ℝ × ℝ` for every `β ≥ 0`. -/
theorem poissonExact_adjoint_pde {β : ℝ} (hβ : 0 ≤ β) (x : ℝ × ℝ) :
    (poissonExactOptimalState β x - poissonDesiredState x) +
      (-(deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalAdjoint β (r, x.2)) s) x.1 +
        deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalAdjoint β (x.1, r)) s) x.2)) = 0 := by
  have hden : 1 + β * (Real.pi ^ 2 / 2) ^ 2 ≠ 0 := by positivity
  have h1 : (fun r ↦ poissonExactOptimalAdjoint β (r, x.2)) =
      fun r ↦ 0 + (β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2))) *
        Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2) := by
    ext r; simp [poissonExactOptimalAdjoint, poissonExactOptimalControl]; ring
  have h2 : (fun r ↦ poissonExactOptimalAdjoint β (x.1, r)) =
      fun r ↦ 0 + (β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2))) *
        Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2) := by
    ext r; simp [poissonExactOptimalAdjoint, poissonExactOptimalControl]; ring
  rw [h1, h2, neg_laplacian_sep_cos]
  dsimp only [poissonExactOptimalState, poissonDesiredState]
  have hcoeff :
      (1 / (1 + β * (Real.pi ^ 2 / 2) ^ 2) - 1 +
        β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) * (Real.pi ^ 2 / 2)) = 0 := by
    field_simp [hden]
    ring
  calc
    1 + 1 / (1 + β * (Real.pi ^ 2 / 2) ^ 2) *
          Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) -
        (Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) + 1) +
        β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) * (Real.pi ^ 2 / 2) *
          Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2)
      = (1 / (1 + β * (Real.pi ^ 2 / 2) ^ 2) - 1 +
          β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) * (Real.pi ^ 2 / 2)) *
          (Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2)) := by ring
    _ = 0 := by rw [hcoeff, zero_mul]

/-- **Exact control optimality condition**: `u* = (1 / β) ζ*` for every `β > 0`. -/
theorem poissonExact_control_optimality {β : ℝ} (hβ : 0 < β) (x : ℝ × ℝ) :
    poissonExactOptimalControl β x = (1 / β) * poissonExactOptimalAdjoint β x := by
  dsimp only [poissonExactOptimalAdjoint]
  field_simp [hβ.ne']

end PoissonControlBenchmark

/-! ### 5. Section 4.2 Navier–Stokes Control Benchmark Functions -/

section NavierStokesBenchmark

/-- Lid-driven cavity boundary velocity `g(x, t)` on `∂(-1, 1)^2 × (0, 2)`
(`Control_Class.tex`, Section 4.2, lines 974–986). -/
noncomputable def nsBoundaryVelocity (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if x.2 = 1 ∧ (-1 < x.1 ∧ x.1 < 1) then
    if 0 < t ∧ t < 1 then (t, 0)
    else if 1 ≤ t ∧ t < 2 then (1, 0)
    else (0, 0)
  else (0, 0)

/-- Definitional unfolding of `nsBoundaryVelocity`. -/
theorem nsBoundaryVelocity_def (x : ℝ × ℝ) (t : ℝ) :
    nsBoundaryVelocity x t =
      if x.2 = 1 ∧ (-1 < x.1 ∧ x.1 < 1) then
        if 0 < t ∧ t < 1 then (t, 0)
        else if 1 ≤ t ∧ t < 2 then (1, 0)
        else (0, 0)
      else (0, 0) := rfl

/-- Right-hand vortex radial level-set function `c₁(x₁, x₂)` (`Control_Class.tex`, line 1007). -/
noncomputable def nsVortexC1 (x : ℝ × ℝ) : ℝ :=
  1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)

/-- Definitional unfolding of `nsVortexC1`. -/
theorem nsVortexC1_def (x : ℝ × ℝ) :
    nsVortexC1 x =
      1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2) := rfl

/-- Left-hand vortex radial level-set function `c₂(x₁, x₂)` (`Control_Class.tex`, line 1009). -/
noncomputable def nsVortexC2 (x : ℝ × ℝ) : ℝ :=
  1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)

/-- Definitional unfolding of `nsVortexC2`. -/
theorem nsVortexC2_def (x : ℝ × ℝ) :
    nsVortexC2 x =
      1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2) := rfl

/-- Double-vortex desired velocity field `v_d(x₁, x₂, t)` (`Control_Class.tex`, lines 989–1003).
-/
noncomputable def nsDesiredVelocity (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if 0 ≤ nsVortexC1 x then
    (nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2),
      -(nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 - 1 / 2))))
  else if 0 ≤ nsVortexC2 x then
    (-(nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2)),
      nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 + 1 / 2)))
  else (0, 0)

/-- Definitional unfolding of `nsDesiredVelocity`. -/
theorem nsDesiredVelocity_def (x : ℝ × ℝ) (t : ℝ) :
    nsDesiredVelocity x t =
      if 0 ≤ nsVortexC1 x then
        (nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2),
          -(nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 - 1 / 2))))
      else if 0 ≤ nsVortexC2 x then
        (-(nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2)),
          nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 + 1 / 2)))
      else (0, 0) := rfl

/-- Coordinate bounds on the right vortex support `{x | 0 ≤ nsVortexC1 x}`:
`1 / 100 ≤ x₁ ≤ 99 / 100` and `|x₂| ≤ 99 / 100`. -/
theorem nsVortexC1_nonneg_imp_bounds {x : ℝ × ℝ} (hc : 0 ≤ nsVortexC1 x) :
    (1 / 100 : ℝ) ≤ x.1 ∧ x.1 ≤ 99 / 100 ∧ -(99 / 100 : ℝ) ≤ x.2 ∧ x.2 ≤ 99 / 100 := by
  rw [nsVortexC1_def, sub_nonneg, Real.sqrt_le_iff] at hc
  rcases hc with ⟨_, hsq⟩
  have hx1_sq : ((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg ((100 / 99 : ℝ) * x.2)]
  have hx2_sq : ((100 / 99 : ℝ) * x.2) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg ((100 / 49 : ℝ) * (x.1 - 1 / 2))]
  have hx1_abs : |(100 / 49 : ℝ) * (x.1 - 1 / 2)| ≤ 1 := by
    nlinarith [sq_abs ((100 / 49 : ℝ) * (x.1 - 1 / 2)), abs_nonneg ((100 / 49 : ℝ) * (x.1 - 1 / 2))]
  have hx2_abs : |(100 / 99 : ℝ) * x.2| ≤ 1 := by
    nlinarith [sq_abs ((100 / 99 : ℝ) * x.2), abs_nonneg ((100 / 99 : ℝ) * x.2)]
  rw [abs_le] at hx1_abs hx2_abs
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate bounds on the left vortex support `{x | 0 ≤ nsVortexC2 x}`:
`-(99 / 100) ≤ x₁ ≤ -(1 / 100)` and `|x₂| ≤ 99 / 100`. -/
theorem nsVortexC2_nonneg_imp_bounds {x : ℝ × ℝ} (hc : 0 ≤ nsVortexC2 x) :
    -(99 / 100 : ℝ) ≤ x.1 ∧ x.1 ≤ -(1 / 100 : ℝ) ∧ -(99 / 100 : ℝ) ≤ x.2 ∧ x.2 ≤ 99 / 100 := by
  rw [nsVortexC2_def, sub_nonneg, Real.sqrt_le_iff] at hc
  rcases hc with ⟨_, hsq⟩
  have hx1_sq : ((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg ((100 / 99 : ℝ) * x.2)]
  have hx2_sq : ((100 / 99 : ℝ) * x.2) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg ((100 / 49 : ℝ) * (x.1 + 1 / 2))]
  have hx1_abs : |(100 / 49 : ℝ) * (x.1 + 1 / 2)| ≤ 1 := by
    nlinarith [sq_abs ((100 / 49 : ℝ) * (x.1 + 1 / 2)), abs_nonneg ((100 / 49 : ℝ) * (x.1 + 1 / 2))]
  have hx2_abs : |(100 / 99 : ℝ) * x.2| ≤ 1 := by
    nlinarith [sq_abs ((100 / 99 : ℝ) * x.2), abs_nonneg ((100 / 99 : ℝ) * x.2)]
  rw [abs_le] at hx1_abs hx2_abs
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Disjointness of the two vortex supports**: no point `(x₁, x₂)` can lie in both
`{x | 0 ≤ nsVortexC1 x}` and `{x | 0 ≤ nsVortexC2 x}`. -/
theorem not_nsVortexC1_and_nsVortexC2_nonneg (x : ℝ × ℝ) :
    ¬ (0 ≤ nsVortexC1 x ∧ 0 ≤ nsVortexC2 x) := by
  rintro ⟨h1, h2⟩
  obtain ⟨h1_lo, _, _, _⟩ := nsVortexC1_nonneg_imp_bounds h1
  obtain ⟨_, h2_hi, _, _⟩ := nsVortexC2_nonneg_imp_bounds h2
  linarith

/-- **Boundary vanishing of `nsDesiredVelocity`**: `nsDesiredVelocity x t = (0, 0)` on the entire
boundary `∂(-1, 1)^2`. -/
theorem nsDesiredVelocity_eq_zero_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1) (t : ℝ) :
    nsDesiredVelocity x t = (0, 0) := by
  have hc1 : ¬ (0 ≤ nsVortexC1 x) := by
    intro h
    obtain ⟨h1, h2, h3, h4⟩ := nsVortexC1_nonneg_imp_bounds h
    rcases hx with hb | hb | hb | hb <;> linarith
  have hc2 : ¬ (0 ≤ nsVortexC2 x) := by
    intro h
    obtain ⟨h1, h2, h3, h4⟩ := nsVortexC2_nonneg_imp_bounds h
    rcases hx with hb | hb | hb | hb <;> linarith
  simp only [nsDesiredVelocity_def, hc1, hc2, ↓reduceIte]

/-- **Exact pointwise divergence-freeness of `nsDesiredVelocity`** inside the open punctured
right vortex `{x | 0 < nsVortexC1 x ∧ x ≠ (1 / 2, 0)}`. -/
theorem nsDesiredVelocity_div_free_vortex1 {x : ℝ × ℝ} (hc1 : 0 < nsVortexC1 x)
    (hne : x ≠ (1 / 2, 0)) (t : ℝ) :
    deriv (fun r ↦ (nsDesiredVelocity (r, x.2) t).1) x.1 +
      deriv (fun s ↦ (nsDesiredVelocity (x.1, s) t).2) x.2 = 0 := by
  let a : ℝ := (100 / 49 : ℝ) ^ 2
  let b : ℝ := (100 / 99 : ℝ) ^ 2
  let q : ℝ × ℝ → ℝ := fun y ↦
    ((100 / 49 : ℝ) * (y.1 - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * y.2) ^ 2
  have hq_pos : 0 < q x := by
    by_contra hle
    push Not at hle
    dsimp only [q] at hle
    have hsq1 : ((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((100 / 99 : ℝ) * x.2)]) (sq_nonneg _)
    have hsq2 : ((100 / 99 : ℝ) * x.2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((100 / 49 : ℝ) * (x.1 - 1 / 2))]) (sq_nonneg _)
    have h1 : (100 / 49 : ℝ) * (x.1 - 1 / 2) = 0 := sq_eq_zero_iff.mp hsq1
    have h2 : (100 / 99 : ℝ) * x.2 = 0 := sq_eq_zero_iff.mp hsq2
    apply hne
    ext
    · dsimp only; linarith
    · dsimp only; linarith
  have hc1_eq : ∀ y : ℝ × ℝ, nsVortexC1 y = 1 - Real.sqrt (q y) := fun _ ↦ rfl
  have hcont_c1 : Continuous (fun y : ℝ × ℝ ↦ nsVortexC1 y) := by
    unfold nsVortexC1
    fun_prop
  have hopen : IsOpen {y : ℝ × ℝ | 0 < nsVortexC1 y} := isOpen_lt continuous_const hcont_c1
  have hnhds1 : ∀ᶠ r in nhds x.1, (nsDesiredVelocity (r, x.2) t).1 =
      (1 - Real.sqrt (q (r, x.2))) * Real.cos (Real.pi * t / 2) * (b * x.2) := by
    have hmem : {r : ℝ | 0 < nsVortexC1 (r, x.2)} ∈ nhds x.1 :=
      (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hc1
    filter_upwards [hmem] with r hr
    rw [nsDesiredVelocity_def]
    split_ifs with hcond
    · rw [hc1_eq]
    · exact False.elim (hcond hr.le)
    · exact False.elim (hcond hr.le)
  have hnhds2 : ∀ᶠ s in nhds x.2, (nsDesiredVelocity (x.1, s) t).2 =
      -((1 - Real.sqrt (q (x.1, s))) * Real.cos (Real.pi * t / 2) * (a * (x.1 - 1 / 2))) := by
    have hmem : {s : ℝ | 0 < nsVortexC1 (x.1, s)} ∈ nhds x.2 :=
      (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hc1
    filter_upwards [hmem] with s hs
    rw [nsDesiredVelocity_def]
    split_ifs with hcond
    · rw [hc1_eq]
    · exact False.elim (hcond hs.le)
    · exact False.elim (hcond hs.le)
  rw [Filter.EventuallyEq.deriv_eq hnhds1, Filter.EventuallyEq.deriv_eq hnhds2]
  have hdq1 : HasDerivAt (fun r ↦ q (r, x.2)) (2 * a * (x.1 - 1 / 2)) x.1 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (100 / 49 : ℝ) * (r - 1 / 2)) (100 / 49 : ℝ) x.1 := by
      simpa using ((hasDerivAt_id x.1).sub_const (1 / 2 : ℝ)).const_mul (100 / 49 : ℝ)
    have hsq := hlin.pow 2
    have hadd := hsq.add_const (((100 / 99 : ℝ) * x.2) ^ 2)
    convert hadd using 1
    dsimp only [a]; ring
  have hdq2 : HasDerivAt (fun s ↦ q (x.1, s)) (2 * b * x.2) x.2 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (100 / 99 : ℝ) * s) (100 / 99 : ℝ) x.2 := by
      simpa using (hasDerivAt_id x.2).const_mul (100 / 99 : ℝ)
    have hsq := hlin.pow 2
    have hadd := hsq.const_add (((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2)
    convert hadd using 1
    dsimp only [b]; ring
  have hdsqrt1 : HasDerivAt (fun r ↦ 1 - Real.sqrt (q (r, x.2)))
      (-(2 * a * (x.1 - 1 / 2)) / (2 * Real.sqrt (q x))) x.1 := by
    have hs : HasDerivAt (fun r ↦ Real.sqrt (q (r, x.2)))
        (1 / (2 * Real.sqrt (q x)) * (2 * a * (x.1 - 1 / 2))) x.1 :=
      (Real.hasDerivAt_sqrt hq_pos.ne').comp x.1 hdq1
    have hsub := (hasDerivAt_const x.1 (1 : ℝ)).fun_sub hs
    convert hsub using 1
    ring
  have hdsqrt2 : HasDerivAt (fun s ↦ 1 - Real.sqrt (q (x.1, s)))
      (-(2 * b * x.2) / (2 * Real.sqrt (q x))) x.2 := by
    have hs : HasDerivAt (fun s ↦ Real.sqrt (q (x.1, s)))
        (1 / (2 * Real.sqrt (q x)) * (2 * b * x.2)) x.2 :=
      (Real.hasDerivAt_sqrt hq_pos.ne').comp x.2 hdq2
    have hsub := (hasDerivAt_const x.2 (1 : ℝ)).fun_sub hs
    convert hsub using 1
    ring
  have hd1 : deriv (fun r ↦ (1 - Real.sqrt (q (r, x.2))) * Real.cos (Real.pi * t / 2) * (b * x.2))
      x.1 =
      (-(2 * a * (x.1 - 1 / 2)) / (2 * Real.sqrt (q x))) *
        Real.cos (Real.pi * t / 2) * (b * x.2) :=
    ((hdsqrt1.mul_const _).mul_const _).deriv
  have hd2 : deriv (fun s ↦
      -((1 - Real.sqrt (q (x.1, s))) * Real.cos (Real.pi * t / 2) * (a * (x.1 - 1 / 2)))) x.2 =
      -(-(2 * b * x.2) / (2 * Real.sqrt (q x))) *
        Real.cos (Real.pi * t / 2) * (a * (x.1 - 1 / 2)) := by
    have h := (((hdsqrt2.mul_const (Real.cos (Real.pi * t / 2))).mul_const
      (a * (x.1 - 1 / 2))).neg).deriv
    convert h using 1
    ring
  rw [hd1, hd2]
  ring

/-- **Exact pointwise divergence-freeness of `nsDesiredVelocity`** inside the open punctured
left vortex `{x | 0 < nsVortexC2 x ∧ x ≠ (-1 / 2, 0)}`. -/
theorem nsDesiredVelocity_div_free_vortex2 {x : ℝ × ℝ} (hc2 : 0 < nsVortexC2 x)
    (hne : x ≠ (-1 / 2, 0)) (t : ℝ) :
    deriv (fun r ↦ (nsDesiredVelocity (r, x.2) t).1) x.1 +
      deriv (fun s ↦ (nsDesiredVelocity (x.1, s) t).2) x.2 = 0 := by
  let a : ℝ := (100 / 49 : ℝ) ^ 2
  let b : ℝ := (100 / 99 : ℝ) ^ 2
  let q : ℝ × ℝ → ℝ := fun y ↦
    ((100 / 49 : ℝ) * (y.1 + 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * y.2) ^ 2
  have hq_pos : 0 < q x := by
    by_contra hle
    push Not at hle
    dsimp only [q] at hle
    have hsq1 : ((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((100 / 99 : ℝ) * x.2)]) (sq_nonneg _)
    have hsq2 : ((100 / 99 : ℝ) * x.2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((100 / 49 : ℝ) * (x.1 + 1 / 2))]) (sq_nonneg _)
    have h1 : (100 / 49 : ℝ) * (x.1 + 1 / 2) = 0 := sq_eq_zero_iff.mp hsq1
    have h2 : (100 / 99 : ℝ) * x.2 = 0 := sq_eq_zero_iff.mp hsq2
    apply hne
    ext
    · dsimp only; linarith
    · dsimp only; linarith
  have hc2_eq : ∀ y : ℝ × ℝ, nsVortexC2 y = 1 - Real.sqrt (q y) := fun _ ↦ rfl
  have hcont_c1 : Continuous (fun y : ℝ × ℝ ↦ nsVortexC1 y) := by
    unfold nsVortexC1
    fun_prop
  have hcont_c2 : Continuous (fun y : ℝ × ℝ ↦ nsVortexC2 y) := by
    unfold nsVortexC2
    fun_prop
  have hc1_neg : nsVortexC1 x < 0 := by
    by_contra hle
    push Not at hle
    exact not_nsVortexC1_and_nsVortexC2_nonneg x ⟨hle, hc2.le⟩
  have hopen : IsOpen {y : ℝ × ℝ | nsVortexC1 y < 0 ∧ 0 < nsVortexC2 y} :=
    (isOpen_lt hcont_c1 continuous_const).inter (isOpen_lt continuous_const hcont_c2)
  have hnhds1 : ∀ᶠ r in nhds x.1, (nsDesiredVelocity (r, x.2) t).1 =
      -((1 - Real.sqrt (q (r, x.2))) * Real.cos (Real.pi * t / 2) * (b * x.2)) := by
    have hmem : {r : ℝ | nsVortexC1 (r, x.2) < 0 ∧ 0 < nsVortexC2 (r, x.2)} ∈ nhds x.1 :=
      (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds ⟨hc1_neg, hc2⟩
    filter_upwards [hmem] with r ⟨hr1, hr2⟩
    rw [nsDesiredVelocity_def]
    split_ifs with hcond1 hcond2
    · exact False.elim (not_lt.mpr hcond1 hr1)
    · rw [hc2_eq]
    · exact False.elim (hcond2 hr2.le)
  have hnhds2 : ∀ᶠ s in nhds x.2, (nsDesiredVelocity (x.1, s) t).2 =
      (1 - Real.sqrt (q (x.1, s))) * Real.cos (Real.pi * t / 2) * (a * (x.1 + 1 / 2)) := by
    have hmem : {s : ℝ | nsVortexC1 (x.1, s) < 0 ∧ 0 < nsVortexC2 (x.1, s)} ∈ nhds x.2 :=
      (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds ⟨hc1_neg, hc2⟩
    filter_upwards [hmem] with s ⟨hs1, hs2⟩
    rw [nsDesiredVelocity_def]
    split_ifs with hcond1 hcond2
    · exact False.elim (not_lt.mpr hcond1 hs1)
    · rw [hc2_eq]
    · exact False.elim (hcond2 hs2.le)
  rw [Filter.EventuallyEq.deriv_eq hnhds1, Filter.EventuallyEq.deriv_eq hnhds2]
  have hdq1 : HasDerivAt (fun r ↦ q (r, x.2)) (2 * a * (x.1 + 1 / 2)) x.1 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (100 / 49 : ℝ) * (r + 1 / 2)) (100 / 49 : ℝ) x.1 := by
      simpa using ((hasDerivAt_id x.1).add_const (1 / 2 : ℝ)).const_mul (100 / 49 : ℝ)
    have hsq := hlin.pow 2
    have hadd := hsq.add_const (((100 / 99 : ℝ) * x.2) ^ 2)
    convert hadd using 1
    dsimp only [a]; ring
  have hdq2 : HasDerivAt (fun s ↦ q (x.1, s)) (2 * b * x.2) x.2 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (100 / 99 : ℝ) * s) (100 / 99 : ℝ) x.2 := by
      simpa using (hasDerivAt_id x.2).const_mul (100 / 99 : ℝ)
    have hsq := hlin.pow 2
    have hadd := hsq.const_add (((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2)
    convert hadd using 1
    dsimp only [b]; ring
  have hdsqrt1 : HasDerivAt (fun r ↦ 1 - Real.sqrt (q (r, x.2)))
      (-(2 * a * (x.1 + 1 / 2)) / (2 * Real.sqrt (q x))) x.1 := by
    have hs : HasDerivAt (fun r ↦ Real.sqrt (q (r, x.2)))
        (1 / (2 * Real.sqrt (q x)) * (2 * a * (x.1 + 1 / 2))) x.1 :=
      (Real.hasDerivAt_sqrt hq_pos.ne').comp x.1 hdq1
    have hsub := (hasDerivAt_const x.1 (1 : ℝ)).fun_sub hs
    convert hsub using 1
    ring
  have hdsqrt2 : HasDerivAt (fun s ↦ 1 - Real.sqrt (q (x.1, s)))
      (-(2 * b * x.2) / (2 * Real.sqrt (q x))) x.2 := by
    have hs : HasDerivAt (fun s ↦ Real.sqrt (q (x.1, s)))
        (1 / (2 * Real.sqrt (q x)) * (2 * b * x.2)) x.2 :=
      (Real.hasDerivAt_sqrt hq_pos.ne').comp x.2 hdq2
    have hsub := (hasDerivAt_const x.2 (1 : ℝ)).fun_sub hs
    convert hsub using 1
    ring
  have hd1 : deriv (fun r ↦ -((1 - Real.sqrt (q (r, x.2))) * Real.cos (Real.pi * t / 2) *
      (b * x.2))) x.1 =
      -(-(2 * a * (x.1 + 1 / 2)) / (2 * Real.sqrt (q x))) *
        Real.cos (Real.pi * t / 2) * (b * x.2) := by
    have h := (((hdsqrt1.mul_const (Real.cos (Real.pi * t / 2))).mul_const (b * x.2)).neg).deriv
    convert h using 1
    ring
  have hd2 : deriv (fun s ↦
      (1 - Real.sqrt (q (x.1, s))) * Real.cos (Real.pi * t / 2) * (a * (x.1 + 1 / 2))) x.2 =
      (-(2 * b * x.2) / (2 * Real.sqrt (q x))) *
        Real.cos (Real.pi * t / 2) * (a * (x.1 + 1 / 2)) :=
    ((hdsqrt2.mul_const _).mul_const _).deriv
  rw [hd1, hd2]
  ring

end NavierStokesBenchmark

end Papers.arxiv_2408_17312
