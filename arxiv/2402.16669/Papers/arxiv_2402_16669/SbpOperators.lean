module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Lampert, Hendrik Ranocha,
   "Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave
   Equations", arXiv:2402.16669, https://arxiv.org/abs/2402.16669, DOI:
   https://doi.org/10.1007/s44207-025-00006-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summation-by-Parts Operators for Dispersive Shallow Water Equations

Formalization of the 1D summation-by-parts (SBP) operator framework from Subsection 3.1
(`\label{sect:numerical-methods}`, lines 373–558) and the reflecting boundary operators from
Subsection 3.2 (lines 651–674) of Lampert and Ranocha (`arXiv:2402.16669`), built on canonical
Mathlib carriers (`Matrix (Fin N) (Fin N) ℝ`, `Fin N → ℝ`) and
`NumericalAnalysis.SummationByParts.sbpBoundaryOp`, under standard Lean axioms.

## Main declarations

- **Discrete operations**: `hadamardMul`, `hadamardSq`, `hadamardPow`, `onesVec`, `leftUnitVec`,
  `rightUnitVec`, `interiorProjMat`, `massInner`, `massInner_diagonal_hadamardMul`,
  `interiorProjMat_mul_sbpBoundaryOp_eq_zero`.
- **Mass matrices**: `IsSpdMatrix`, `IsDiagPosWeights`, `IsDiagPosWeights.isSpdMatrix_diagonal`,
  `IsSpdMatrix.nonneg`, `IsSpdMatrix.eq_zero_iff`, `IsSpdMatrix.isUnit`.
- **SBP predicates & periodic lemma**: `IsOrderAccurateDerivMatrix`, `IsConsistentDerivMatrix`,
  `IsFirstDerivSBP`,
  `IsPeriodicFirstDerivSBP`, `IsUpwindFirstDerivSBP`,
  `IsPeriodicUpwindFirstDerivSBP`, `IsSecondDerivSBP`,
  `IsPeriodicSecondDerivSBP`, `periodic_sbp_properties`.
- **Second-order central SBP examples**: `uniformGrid`,
  `uniformTrapezoidalWeights`, `uniformTrapezoidalMassMat`, `uniformCentralFirstDiffMat`,
  `isFirstDerivSBP_uniform`, `uniformPeriodicMassMat`, `uniformPeriodicFirstDiffMat`,
  `isPeriodicFirstDerivSBP_uniform`.
- **Reflecting boundary operators**: `dirichletSecondDerivOp`, `IsDirichletSecondDerivOp`,
  `neumannSecondDerivOp`, `dirichlet_operator_apply_iff`,
  `IsFirstDerivSBP.transpose_mul_mass_mul_interiorProjMat`, `neumann_operator_eq`.

## Source correspondence

- `dispersive_SWE.tex`: Subsection 3.1 (lines 373–558) and
  Subsection 3.2 (lines 651–674).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_16669

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Discrete Vector and Matrix Operations -/

section DiscreteOps

/-- Componentwise (Hadamard) product $(\mathbf{u}\mathbf{v})_j = u_j v_j$. -/
@[expose] def hadamardMul {N : ℕ} (u v : Fin N → ℝ) : Fin N → ℝ := fun i ↦ u i * v i
theorem hadamardMul_def {N : ℕ} (u v : Fin N → ℝ) : hadamardMul u v = fun i ↦ u i * v i := rfl
@[simp, grind =] theorem hadamardMul_apply {N : ℕ} (u v : Fin N → ℝ) (i : Fin N) :
    hadamardMul u v i = u i * v i := rfl

/-- Componentwise square $(\mathbf{u}^2)_j = u_j^2$. -/
@[expose] def hadamardSq {N : ℕ} (u : Fin N → ℝ) : Fin N → ℝ := fun i ↦ u i ^ 2
theorem hadamardSq_def {N : ℕ} (u : Fin N → ℝ) : hadamardSq u = fun i ↦ u i ^ 2 := rfl
@[simp, grind =] theorem hadamardSq_apply {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    hadamardSq u i = u i ^ 2 := rfl

/-- Componentwise $k$-th power $(\mathbf{u}^k)_j = u_j^k$. -/
@[expose] def hadamardPow {N : ℕ} (u : Fin N → ℝ) (k : ℕ) : Fin N → ℝ := fun i ↦ u i ^ k
theorem hadamardPow_def {N : ℕ} (u : Fin N → ℝ) (k : ℕ) :
    hadamardPow u k = fun i ↦ u i ^ k := rfl
@[simp, grind =] theorem hadamardPow_apply {N : ℕ} (u : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    hadamardPow u k i = u i ^ k := rfl

/-- All-ones vector $\mathbf{1} = (1, \dots, 1)^T \in \mathbb{R}^N$. -/
@[expose] def onesVec (N : ℕ) : Fin N → ℝ := fun _ ↦ 1
theorem onesVec_def (N : ℕ) : onesVec N = fun _ ↦ 1 := rfl
@[simp, grind =] theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := rfl

/-- Left boundary unit vector $\mathbf{e}_L = (1, 0, \dots, 0)^T \in \mathbb{R}^N$. -/
@[expose] def leftUnitVec (N : ℕ) : Fin N → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
theorem leftUnitVec_def (N : ℕ) : leftUnitVec N = fun i ↦ if i.1 = 0 then 1 else 0 := rfl
@[simp, grind =] theorem leftUnitVec_apply (N : ℕ) (i : Fin N) :
    leftUnitVec N i = if i.1 = 0 then 1 else 0 := rfl

/-- Right boundary unit vector $\mathbf{e}_R = (0, \dots, 0, 1)^T \in \mathbb{R}^N$. -/
@[expose] def rightUnitVec (N : ℕ) : Fin N → ℝ := fun i ↦ if i.1 = N - 1 then 1 else 0
theorem rightUnitVec_def (N : ℕ) : rightUnitVec N = fun i ↦ if i.1 = N - 1 then 1 else 0 := rfl
@[simp, grind =] theorem rightUnitVec_apply (N : ℕ) (i : Fin N) :
    rightUnitVec N i = if i.1 = N - 1 then 1 else 0 := rfl

/-- Diagonal interior projection $P_D = \mathrm{diag}(0, 1, \dots, 1, 0)$. -/
@[expose] def interiorProjMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then 0 else 1
theorem interiorProjMat_def (N : ℕ) :
    interiorProjMat N = Matrix.diagonal fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then 0 else 1 := rfl
@[simp, grind =] theorem interiorProjMat_apply (N : ℕ) (i j : Fin N) :
    interiorProjMat N i j =
      if i = j then (if i.1 = 0 ∨ i.1 = N - 1 then 0 else 1) else 0 := by
  rw [interiorProjMat_def, Matrix.diagonal_apply]

/-- Discrete $M$-weighted inner product $\langle \mathbf{u}, \mathbf{v} \rangle_M =
\mathbf{u}^T M \mathbf{v}$. -/
@[expose] def massInner {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) : ℝ :=
  u ⬝ᵥ (M *ᵥ v)
theorem massInner_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    massInner M u v = u ⬝ᵥ (M *ᵥ v) := rfl
@[simp, grind =] theorem massInner_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    massInner M u v = u ⬝ᵥ (M *ᵥ v) := rfl

theorem hadamardMul_comm {N : ℕ} (u v : Fin N → ℝ) : hadamardMul u v = hadamardMul v u :=
  funext fun i ↦ mul_comm (u i) (v i)
theorem hadamardMul_assoc {N : ℕ} (u v w : Fin N → ℝ) :
    hadamardMul (hadamardMul u v) w = hadamardMul u (hadamardMul v w) :=
  funext fun i ↦ mul_assoc (u i) (v i) (w i)
@[simp, grind =] theorem hadamardMul_onesVec {N : ℕ} (u : Fin N → ℝ) :
    hadamardMul u (onesVec N) = u := by ext i; simp
@[simp, grind =] theorem onesVec_hadamardMul {N : ℕ} (u : Fin N → ℝ) :
    hadamardMul (onesVec N) u = u := by ext i; simp
@[simp, grind =] theorem hadamardMul_zero {N : ℕ} (u : Fin N → ℝ) :
    hadamardMul u 0 = 0 := by ext i; simp
@[simp, grind =] theorem zero_hadamardMul {N : ℕ} (u : Fin N → ℝ) :
    hadamardMul 0 u = 0 := by ext i; simp
@[simp, grind =] theorem hadamardPow_zero {N : ℕ} (u : Fin N → ℝ) :
    hadamardPow u 0 = onesVec N := by ext i; simp
@[simp, grind =] theorem hadamardPow_one {N : ℕ} (u : Fin N → ℝ) :
    hadamardPow u 1 = u := by ext i; simp
theorem hadamardPow_succ {N : ℕ} (u : Fin N → ℝ) (k : ℕ) :
    hadamardPow u (k + 1) = hadamardMul (hadamardPow u k) u := by ext i; simp [pow_succ]
theorem hadamardSq_eq_hadamardMul {N : ℕ} (u : Fin N → ℝ) :
    hadamardSq u = hadamardMul u u := by ext i; simp [sq]
theorem hadamardSq_eq_hadamardPow {N : ℕ} (u : Fin N → ℝ) :
    hadamardSq u = hadamardPow u 2 := rfl

theorem massInner_mulVec_left {N : ℕ} (M A : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    massInner M (A *ᵥ u) v = u ⬝ᵥ ((Aᵀ * M) *ᵥ v) := by
  rw [massInner_def, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
theorem massInner_symm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (u v : Fin N → ℝ) : massInner M u v = massInner M v u := by
  rw [massInner_def, massInner_def, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, hM.eq]
theorem massInner_add_left {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u₁ u₂ v : Fin N → ℝ) :
    massInner M (u₁ + u₂) v = massInner M u₁ v + massInner M u₂ v := by
  simp only [massInner_def, add_dotProduct]
theorem massInner_add_right {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v₁ v₂ : Fin N → ℝ) :
    massInner M u (v₁ + v₂) = massInner M u v₁ + massInner M u v₂ := by
  simp only [massInner_def, Matrix.mulVec_add, dotProduct_add]
theorem massInner_sub_left {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u₁ u₂ v : Fin N → ℝ) :
    massInner M (u₁ - u₂) v = massInner M u₁ v - massInner M u₂ v := by
  simp only [massInner_def, sub_dotProduct]
theorem massInner_sub_right {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u v₁ v₂ : Fin N → ℝ) :
    massInner M u (v₁ - v₂) = massInner M u v₁ - massInner M u v₂ := by
  simp only [massInner_def, Matrix.mulVec_sub, dotProduct_sub]
theorem massInner_smul_left {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (u v : Fin N → ℝ) :
    massInner M (c • u) v = c * massInner M u v := by
  simp only [massInner_def, smul_dotProduct, smul_eq_mul]
theorem massInner_smul_right {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (u v : Fin N → ℝ) :
    massInner M u (c • v) = c * massInner M u v := by
  simp only [massInner_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
@[grind =] theorem massInner_zero_left {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) : massInner M 0 v = 0 := by simp [massInner]
@[grind =] theorem massInner_zero_right {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) : massInner M u 0 = 0 := by simp [massInner]

/-- For $M = \mathrm{diag}(m)$, $\langle \mathbf{u}\mathbf{v}, \mathbf{w} \rangle_M =
\langle \mathbf{u}, \mathbf{v}\mathbf{w} \rangle_M$ (`dispersive_SWE.tex`, line 539). -/
theorem massInner_diagonal_hadamardMul {N : ℕ} (m u v w : Fin N → ℝ) :
    massInner (Matrix.diagonal m) (hadamardMul u v) w =
      massInner (Matrix.diagonal m) u (hadamardMul v w) := by
  simp only [massInner_def, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

theorem massInner_diagonal_eq_weightedInner {N : ℕ} (m u v : Fin N → ℝ) :
    massInner (Matrix.diagonal m) u v = weightedInner m u v := by
  simp only [massInner_def, weightedInner_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

theorem sbpBoundaryOp_eq_vecMulVec (N : ℕ) :
    sbpBoundaryOp N =
      Matrix.vecMulVec (rightUnitVec N) (rightUnitVec N) -
        Matrix.vecMulVec (leftUnitVec N) (leftUnitVec N) := by
  ext i j
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · exact absurd i.2 (by omega)
  · fin_cases i; fin_cases j; rw [sbpBoundaryOp_def]
    simp [Matrix.mul_apply, Fin.sum_univ_two, boundaryRestriction_apply, Matrix.vecMulVec_apply]
  · rw [sbpBoundaryOp_apply_of_two_le (by omega) i j]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, rightUnitVec_apply, leftUnitVec_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> first | omega | norm_num
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; split_ifs <;> first | omega | norm_num

theorem interiorProjMat_isSymm (N : ℕ) : (interiorProjMat N).IsSymm := Matrix.isSymm_diagonal _
theorem interiorProjMat_mul_self (N : ℕ) :
    interiorProjMat N * interiorProjMat N = interiorProjMat N := by
  rw [interiorProjMat_def, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

/-- Annihilation $P_D R^T B R = 0$ for $N \ge 2$ (`dispersive_SWE.tex`, line 660). -/
theorem interiorProjMat_mul_sbpBoundaryOp_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    interiorProjMat N * sbpBoundaryOp N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, interiorProjMat_apply, sbpBoundaryOp_apply_of_two_le hN,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; split_ifs <;> first | omega | norm_num
  · simp [hik]

theorem sbpBoundaryOp_mul_interiorProjMat_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    sbpBoundaryOp N * interiorProjMat N = 0 := by
  have hT := congrArg Matrix.transpose (interiorProjMat_mul_sbpBoundaryOp_eq_zero hN)
  rw [Matrix.transpose_mul, Matrix.transpose_zero, (interiorProjMat_isSymm N).eq] at hT
  have hsym : (sbpBoundaryOp N)ᵀ = sbpBoundaryOp N := by
    rw [sbpBoundaryOp_eq_diagonal hN, Matrix.diagonal_transpose]
  rwa [hsym] at hT

end DiscreteOps

/-! ### Mass Matrix Predicates -/

section MassMatrices

/-- Symmetric positive-definite mass matrix: $M^T = M$ and $\langle \mathbf{u}, \mathbf{u}
\rangle_M > 0$ for all $\mathbf{u} \ne \mathbf{0}$. -/
@[expose] def IsSpdMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  M.IsSymm ∧ ∀ u : Fin N → ℝ, u ≠ 0 → 0 < massInner M u u
theorem isSpdMatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsSpdMatrix M = (M.IsSymm ∧ ∀ u : Fin N → ℝ, u ≠ 0 → 0 < massInner M u u) := rfl
@[simp, grind =] theorem isSpdMatrix_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsSpdMatrix M ↔ M.IsSymm ∧ ∀ u : Fin N → ℝ, u ≠ 0 → 0 < massInner M u u := Iff.rfl

/-- Strict positivity of diagonal quadrature weights $m_i > 0$. -/
@[expose] def IsDiagPosWeights {N : ℕ} (m : Fin N → ℝ) : Prop := ∀ i : Fin N, 0 < m i
theorem isDiagPosWeights_def {N : ℕ} (m : Fin N → ℝ) :
    IsDiagPosWeights m = ∀ i : Fin N, 0 < m i := rfl
@[simp, grind =] theorem isDiagPosWeights_iff {N : ℕ} (m : Fin N → ℝ) :
    IsDiagPosWeights m ↔ ∀ i : Fin N, 0 < m i := Iff.rfl

theorem IsDiagPosWeights.isSpdMatrix_diagonal {N : ℕ} {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) : IsSpdMatrix (Matrix.diagonal m) := by
  refine ⟨Matrix.isSymm_diagonal m, fun u hu ↦ ?_⟩
  rw [massInner_diagonal_eq_weightedInner]
  have hnonneg : 0 ≤ weightedNormSq m u := weightedNormSq_nonneg (fun i ↦ (hm i).le) u
  have hne : weightedNormSq m u ≠ 0 := by rwa [ne_eq, weightedNormSq_eq_zero_iff hm]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

namespace IsSpdMatrix

variable {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
theorem isSymm (hM : IsSpdMatrix M) : M.IsSymm := hM.1
theorem nonneg (hM : IsSpdMatrix M) (u : Fin N → ℝ) : 0 ≤ massInner M u u := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (hM.2 u hu).le
theorem eq_zero_iff (hM : IsSpdMatrix M) (u : Fin N → ℝ) : massInner M u u = 0 ↔ u = 0 := by
  constructor
  · intro h; by_contra hu; exact absurd h (hM.2 u hu).ne'
  · rintro rfl; simp
theorem posDef (hM : IsSpdMatrix M) : M.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hM.1, fun u hu ↦ by simpa [massInner_def] using hM.2 u hu⟩
theorem isUnit (hM : IsSpdMatrix M) : IsUnit M := hM.posDef.isUnit

end IsSpdMatrix

end MassMatrices

/-! ### Summation-by-Parts Operator Definitions -/

section SBPOperators

/-- Order of accuracy of an $i$-th derivative matrix $D_i$:
$D_i \mathbf{x}^k = k(k-1)\cdots(k-i+1)\mathbf{x}^{k-i}$ for $0 \le k \le p$. -/
@[expose] def IsOrderAccurateDerivMatrix {N : ℕ} (i p : ℕ) (x : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ k : ℕ, k ≤ p → D *ᵥ hadamardPow x k = (Nat.descFactorial k i : ℝ) • hadamardPow x (k - i)
theorem isOrderAccurateDerivMatrix_def {N : ℕ} (i p : ℕ) (x : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : IsOrderAccurateDerivMatrix i p x D = ∀ k : ℕ, k ≤ p →
      D *ᵥ hadamardPow x k = (Nat.descFactorial k i : ℝ) • hadamardPow x (k - i) := rfl
@[simp, grind =] theorem isOrderAccurateDerivMatrix_iff {N : ℕ} (i p : ℕ) (x : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : IsOrderAccurateDerivMatrix i p x D ↔ ∀ k : ℕ, k ≤ p →
      D *ᵥ hadamardPow x k = (Nat.descFactorial k i : ℝ) • hadamardPow x (k - i) := Iff.rfl

/-- Consistency of a derivative matrix $D$: $D \mathbf{1} = \mathbf{0}$. -/
@[expose] def IsConsistentDerivMatrix {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  D *ᵥ onesVec N = 0
theorem isConsistentDerivMatrix_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    IsConsistentDerivMatrix D = (D *ᵥ onesVec N = 0) := rfl
@[simp, grind =] theorem isConsistentDerivMatrix_iff {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    IsConsistentDerivMatrix D ↔ D *ᵥ onesVec N = 0 := Iff.rfl

theorem IsOrderAccurateDerivMatrix.isConsistentDerivMatrix {N i p : ℕ} (hi : 1 ≤ i)
    {x : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : IsOrderAccurateDerivMatrix i p x D) : IsConsistentDerivMatrix D := by
  have h0 := hD 0 (Nat.zero_le p)
  have hdesc : Nat.descFactorial 0 i = 0 := Nat.descFactorial_of_lt (by omega)
  simpa [hadamardPow_zero, hdesc] using h0

/-- First-derivative SBP operator. -/
@[expose] def IsFirstDerivSBP {N : ℕ} (D₁ M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsConsistentDerivMatrix D₁ ∧ IsSpdMatrix M ∧ M * D₁ + D₁ᵀ * M = sbpBoundaryOp N
theorem isFirstDerivSBP_def {N : ℕ} (D₁ M : Matrix (Fin N) (Fin N) ℝ) : IsFirstDerivSBP D₁ M =
    (IsConsistentDerivMatrix D₁ ∧ IsSpdMatrix M ∧ M * D₁ + D₁ᵀ * M = sbpBoundaryOp N) := rfl
@[simp, grind =] theorem isFirstDerivSBP_iff {N : ℕ} (D₁ M : Matrix (Fin N) (Fin N) ℝ) :
    IsFirstDerivSBP D₁ M ↔
      IsConsistentDerivMatrix D₁ ∧ IsSpdMatrix M ∧ M * D₁ + D₁ᵀ * M = sbpBoundaryOp N := Iff.rfl

/-- Periodic first-derivative SBP operator. -/
@[expose] def IsPeriodicFirstDerivSBP {N : ℕ} (D₁ M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsConsistentDerivMatrix D₁ ∧ IsSpdMatrix M ∧ M * D₁ + D₁ᵀ * M = 0
theorem isPeriodicFirstDerivSBP_def {N : ℕ} (D₁ M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicFirstDerivSBP D₁ M =
      (IsConsistentDerivMatrix D₁ ∧ IsSpdMatrix M ∧ M * D₁ + D₁ᵀ * M = 0) := rfl
@[simp, grind =] theorem isPeriodicFirstDerivSBP_iff {N : ℕ} (D₁ M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicFirstDerivSBP D₁ M ↔
      IsConsistentDerivMatrix D₁ ∧ IsSpdMatrix M ∧ M * D₁ + D₁ᵀ * M = 0 := Iff.rfl

/-- First-derivative upwind SBP operator (`dispersive_SWE.tex`, lines 466–470). -/
@[expose] def IsUpwindFirstDerivSBP {N : ℕ} (D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsConsistentDerivMatrix D₁p ∧ IsConsistentDerivMatrix D₁m ∧ IsSpdMatrix M ∧
    M * D₁p + D₁mᵀ * M = sbpBoundaryOp N ∧
    ∀ u : Fin N → ℝ, massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u ≤ 0
theorem isUpwindFirstDerivSBP_def {N : ℕ} (D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ) :
    IsUpwindFirstDerivSBP D₁p D₁m M = (IsConsistentDerivMatrix D₁p ∧ IsConsistentDerivMatrix D₁m ∧
      IsSpdMatrix M ∧ M * D₁p + D₁mᵀ * M = sbpBoundaryOp N ∧
      ∀ u : Fin N → ℝ, massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u ≤ 0) := rfl
@[simp, grind =] theorem isUpwindFirstDerivSBP_iff {N : ℕ}
    (D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ) :
    IsUpwindFirstDerivSBP D₁p D₁m M ↔ IsConsistentDerivMatrix D₁p ∧ IsConsistentDerivMatrix D₁m ∧
      IsSpdMatrix M ∧ M * D₁p + D₁mᵀ * M = sbpBoundaryOp N ∧
      ∀ u : Fin N → ℝ, massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u ≤ 0 := Iff.rfl

/-- Periodic first-derivative upwind SBP operator (`dispersive_SWE.tex`, lines 471–475). -/
@[expose] def IsPeriodicUpwindFirstDerivSBP {N : ℕ}
    (D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsConsistentDerivMatrix D₁p ∧ IsConsistentDerivMatrix D₁m ∧ IsSpdMatrix M ∧
    M * D₁p + D₁mᵀ * M = 0 ∧
    ∀ u : Fin N → ℝ, massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u ≤ 0
theorem isPeriodicUpwindFirstDerivSBP_def {N : ℕ} (D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicUpwindFirstDerivSBP D₁p D₁m M = (IsConsistentDerivMatrix D₁p ∧
      IsConsistentDerivMatrix D₁m ∧ IsSpdMatrix M ∧ M * D₁p + D₁mᵀ * M = 0 ∧
      ∀ u : Fin N → ℝ, massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u ≤ 0) := rfl
@[simp, grind =] theorem isPeriodicUpwindFirstDerivSBP_iff {N : ℕ}
    (D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicUpwindFirstDerivSBP D₁p D₁m M ↔ IsConsistentDerivMatrix D₁p ∧
      IsConsistentDerivMatrix D₁m ∧ IsSpdMatrix M ∧ M * D₁p + D₁mᵀ * M = 0 ∧
      ∀ u : Fin N → ℝ, massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u ≤ 0 := Iff.rfl

private theorem sbpBoundaryOp_isSymm (N : ℕ) : (sbpBoundaryOp N).IsSymm := by
  rw [Matrix.IsSymm, sbpBoundaryOp_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, boundaryMatrix_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The average $D_1 = \frac{1}{2}(D_{1,+} + D_{1,-})$ of an upwind SBP operator is an SBP
operator (`dispersive_SWE.tex`, line 482). -/
theorem IsUpwindFirstDerivSBP.isFirstDerivSBP_avg {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsUpwindFirstDerivSBP D₁p D₁m M) :
    IsFirstDerivSBP ((1 / 2 : ℝ) • (D₁p + D₁m)) M := by
  rcases h with ⟨hcp, hcm, hM, hsbp, _⟩
  refine ⟨?_, hM, ?_⟩
  · rw [isConsistentDerivMatrix_iff, Matrix.smul_mulVec, Matrix.add_mulVec, hcp, hcm,
      add_zero, smul_zero]
  · have hT : (M * D₁p + D₁mᵀ * M)ᵀ = (sbpBoundaryOp N)ᵀ := congrArg Matrix.transpose hsbp
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.isSymm.eq, (sbpBoundaryOp_isSymm N).eq] at hT
    calc M * ((1 / 2 : ℝ) • (D₁p + D₁m)) + ((1 / 2 : ℝ) • (D₁p + D₁m))ᵀ * M
        = (1 / 2 : ℝ) • ((M * D₁p + D₁mᵀ * M) + (D₁pᵀ * M + M * D₁m)) := by
            rw [Matrix.mul_smul, Matrix.mul_add, Matrix.transpose_smul, Matrix.transpose_add,
              Matrix.smul_mul, Matrix.add_mul, ← smul_add]; congr 1; abel
      _ = (1 / 2 : ℝ) • (sbpBoundaryOp N + sbpBoundaryOp N) := by rw [hsbp, hT]
      _ = sbpBoundaryOp N := by rw [← two_smul ℝ (sbpBoundaryOp N), smul_smul]; norm_num

/-- The average $D_1 = \frac{1}{2}(D_{1,+} + D_{1,-})$ of a periodic upwind SBP operator is a
periodic SBP operator (`dispersive_SWE.tex`, line 482). -/
theorem IsPeriodicUpwindFirstDerivSBP.isPeriodicFirstDerivSBP_avg {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M) :
    IsPeriodicFirstDerivSBP ((1 / 2 : ℝ) • (D₁p + D₁m)) M := by
  rcases h with ⟨hcp, hcm, hM, hsbp, _⟩
  refine ⟨?_, hM, ?_⟩
  · rw [isConsistentDerivMatrix_iff, Matrix.smul_mulVec, Matrix.add_mulVec, hcp, hcm,
      add_zero, smul_zero]
  · have hT : (M * D₁p + D₁mᵀ * M)ᵀ = (0 : Matrix (Fin N) (Fin N) ℝ)ᵀ :=
      congrArg Matrix.transpose hsbp
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.isSymm.eq, Matrix.transpose_zero] at hT
    calc M * ((1 / 2 : ℝ) • (D₁p + D₁m)) + ((1 / 2 : ℝ) • (D₁p + D₁m))ᵀ * M
        = (1 / 2 : ℝ) • ((M * D₁p + D₁mᵀ * M) + (D₁pᵀ * M + M * D₁m)) := by
            rw [Matrix.mul_smul, Matrix.mul_add, Matrix.transpose_smul, Matrix.transpose_add,
              Matrix.smul_mul, Matrix.add_mul, ← smul_add]; congr 1; abel
      _ = (1 / 2 : ℝ) • (0 + 0) := by rw [hsbp, hT]
      _ = 0 := by simp

/-- Second-derivative SBP operator (`\label{def:second-derivative-SBP}`, line 486). -/
@[expose] def IsSecondDerivSBP {N : ℕ} (D₂ M : Matrix (Fin N) (Fin N) ℝ)
    (dL dR : Fin N → ℝ) : Prop :=
  IsConsistentDerivMatrix D₂ ∧ IsSpdMatrix M ∧
    M * D₂ = D₂ᵀ * M + Matrix.vecMulVec (rightUnitVec N) dR -
      Matrix.vecMulVec (leftUnitVec N) dL - Matrix.vecMulVec dR (rightUnitVec N) +
      Matrix.vecMulVec dL (leftUnitVec N)
theorem isSecondDerivSBP_def {N : ℕ} (D₂ M : Matrix (Fin N) (Fin N) ℝ) (dL dR : Fin N → ℝ) :
    IsSecondDerivSBP D₂ M dL dR = (IsConsistentDerivMatrix D₂ ∧ IsSpdMatrix M ∧
      M * D₂ = D₂ᵀ * M + Matrix.vecMulVec (rightUnitVec N) dR -
        Matrix.vecMulVec (leftUnitVec N) dL - Matrix.vecMulVec dR (rightUnitVec N) +
        Matrix.vecMulVec dL (leftUnitVec N)) := rfl
@[simp, grind =] theorem isSecondDerivSBP_iff {N : ℕ} (D₂ M : Matrix (Fin N) (Fin N) ℝ)
    (dL dR : Fin N → ℝ) :
    IsSecondDerivSBP D₂ M dL dR ↔ IsConsistentDerivMatrix D₂ ∧ IsSpdMatrix M ∧
      M * D₂ = D₂ᵀ * M + Matrix.vecMulVec (rightUnitVec N) dR -
        Matrix.vecMulVec (leftUnitVec N) dL - Matrix.vecMulVec dR (rightUnitVec N) +
        Matrix.vecMulVec dL (leftUnitVec N) := Iff.rfl

/-- Periodic second-derivative SBP operator. -/
@[expose] def IsPeriodicSecondDerivSBP {N : ℕ} (D₂ M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsConsistentDerivMatrix D₂ ∧ IsSpdMatrix M ∧ M * D₂ = D₂ᵀ * M
theorem isPeriodicSecondDerivSBP_def {N : ℕ} (D₂ M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicSecondDerivSBP D₂ M =
      (IsConsistentDerivMatrix D₂ ∧ IsSpdMatrix M ∧ M * D₂ = D₂ᵀ * M) := rfl
@[simp, grind =] theorem isPeriodicSecondDerivSBP_iff {N : ℕ} (D₂ M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicSecondDerivSBP D₂ M ↔
      IsConsistentDerivMatrix D₂ ∧ IsSpdMatrix M ∧ M * D₂ = D₂ᵀ * M := Iff.rfl

end SBPOperators

/-! ### Properties of Periodic SBP Operators -/

section PeriodicSBPProperties

theorem IsPeriodicFirstDerivSBP.massInner_skew {N : ℕ} {D₁ M : Matrix (Fin N) (Fin N) ℝ}
    (h : IsPeriodicFirstDerivSBP D₁ M) (u v : Fin N → ℝ) :
    massInner M (D₁ *ᵥ u) v = -massInner M u (D₁ *ᵥ v) := by
  rcases h with ⟨_, _, hsbp⟩
  have hDT : D₁ᵀ * M = -(M * D₁) := eq_neg_of_add_eq_zero_right hsbp
  rw [massInner_mulVec_left, hDT, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
    massInner_def]

theorem IsPeriodicUpwindFirstDerivSBP.massInner_adjoint {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M)
    (u v : Fin N → ℝ) :
    massInner M (D₁p *ᵥ u) v = -massInner M u (D₁m *ᵥ v) := by
  rcases h with ⟨_, _, hM, hsbp, _⟩
  have hT : (M * D₁p + D₁mᵀ * M)ᵀ = (0 : Matrix (Fin N) (Fin N) ℝ)ᵀ :=
    congrArg Matrix.transpose hsbp
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.isSymm.eq, Matrix.transpose_zero] at hT
  have hDpT : D₁pᵀ * M = -(M * D₁m) := eq_neg_of_add_eq_zero_left hT
  rw [massInner_mulVec_left, hDpT, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
    massInner_def]

theorem IsPeriodicSecondDerivSBP.massInner_symm {N : ℕ} {D₂ M : Matrix (Fin N) (Fin N) ℝ}
    (h : IsPeriodicSecondDerivSBP D₂ M) (u v : Fin N → ℝ) :
    massInner M (D₂ *ᵥ u) v = massInner M u (D₂ *ᵥ v) := by
  rcases h with ⟨_, _, hsbp⟩
  rw [massInner_mulVec_left, ← hsbp, ← Matrix.mulVec_mulVec, massInner_def]

/-- Lemma `\label{le:per-SBP-prop}`, item 1 (periodic $D_1$). -/
theorem IsPeriodicFirstDerivSBP.onesVec_dotProduct_mulVec {N : ℕ}
    {D₁ M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBP D₁ M) (u : Fin N → ℝ) :
    onesVec N ⬝ᵥ (M *ᵥ (D₁ *ᵥ u)) = 0 := by
  have hskew := h.massInner_skew (onesVec N) u
  rw [h.1, massInner_zero_left] at hskew
  linarith [show massInner M (onesVec N) (D₁ *ᵥ u) = onesVec N ⬝ᵥ (M *ᵥ (D₁ *ᵥ u)) from rfl]

/-- Lemma `\label{le:per-SBP-prop}`, item 1 (periodic $D_2$). -/
theorem IsPeriodicSecondDerivSBP.onesVec_dotProduct_mulVec {N : ℕ}
    {D₂ M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicSecondDerivSBP D₂ M) (u : Fin N → ℝ) :
    onesVec N ⬝ᵥ (M *ᵥ (D₂ *ᵥ u)) = 0 := by
  have hsym := h.massInner_symm (onesVec N) u
  rw [h.1, massInner_zero_left] at hsym; exact hsym.symm

/-- Lemma `\label{le:per-SBP-prop}`, item 1 (periodic upwind $D_{1,+}$). -/
theorem IsPeriodicUpwindFirstDerivSBP.onesVec_dotProduct_mulVec_left {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M)
    (u : Fin N → ℝ) :
    onesVec N ⬝ᵥ (M *ᵥ (D₁p *ᵥ u)) = 0 := by
  calc onesVec N ⬝ᵥ (M *ᵥ (D₁p *ᵥ u)) = massInner M (D₁p *ᵥ u) (onesVec N) :=
        massInner_symm h.2.2.1.isSymm _ _
    _ = -massInner M u (D₁m *ᵥ onesVec N) := h.massInner_adjoint u (onesVec N)
    _ = 0 := by rw [h.2.1, massInner_zero_right, neg_zero]

/-- Lemma `\label{le:per-SBP-prop}`, item 1 (periodic upwind $D_{1,-}$). -/
theorem IsPeriodicUpwindFirstDerivSBP.onesVec_dotProduct_mulVec_right {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M)
    (u : Fin N → ℝ) :
    onesVec N ⬝ᵥ (M *ᵥ (D₁m *ᵥ u)) = 0 := by
  have hadj := h.massInner_adjoint (onesVec N) u
  rw [h.1, massInner_zero_left] at hadj
  linarith [show massInner M (onesVec N) (D₁m *ᵥ u) = onesVec N ⬝ᵥ (M *ᵥ (D₁m *ᵥ u)) from rfl]

/-- Lemma `\label{le:per-SBP-prop}`, item 2: $\langle D_1 \mathbf{u}, \mathbf{u} \rangle_M = 0$. -/
theorem IsPeriodicFirstDerivSBP.massInner_mulVec_self {N : ℕ}
    {D₁ M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBP D₁ M) (u : Fin N → ℝ) :
    massInner M (D₁ *ᵥ u) u = 0 := by
  have hskew := h.massInner_skew u u
  rw [massInner_symm h.2.1.isSymm u (D₁ *ᵥ u)] at hskew; linarith

/-- Lemma `\label{le:per-SBP-prop}`, item 3a: $\langle D_{1,-} \mathbf{u}, \mathbf{u} \rangle_M
\ge 0$. -/
theorem IsPeriodicUpwindFirstDerivSBP.massInner_mulVec_right_nonneg {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M)
    (u : Fin N → ℝ) :
    0 ≤ massInner M (D₁m *ᵥ u) u := by
  have hM : M.IsSymm := h.2.2.1.isSymm
  have hdiss := h.2.2.2.2 u
  have hadj : massInner M (D₁p *ᵥ u) u = -massInner M (D₁m *ᵥ u) u := by
    rw [h.massInner_adjoint u u, massInner_symm hM u (D₁m *ᵥ u)]
  have hexpand :
      massInner ((1 / 2 : ℝ) • (M * (D₁p - D₁m))) u u =
        (1 / 2 : ℝ) * (massInner M (D₁p *ᵥ u) u - massInner M (D₁m *ᵥ u) u) := by
    rw [massInner_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_sub,
      Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← massInner_def, ← massInner_def, massInner_symm hM u (D₁p *ᵥ u),
      massInner_symm hM u (D₁m *ᵥ u)]
  rw [hexpand, hadj] at hdiss; linarith

/-- Lemma `\label{le:per-SBP-prop}`, item 3b: $\langle D_{1,+} \mathbf{u}, \mathbf{u} \rangle_M
\le 0$. -/
theorem IsPeriodicUpwindFirstDerivSBP.massInner_mulVec_left_nonpos {N : ℕ}
    {D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M)
    (u : Fin N → ℝ) :
    massInner M (D₁p *ᵥ u) u ≤ 0 := by
  have hnonneg := h.massInner_mulVec_right_nonneg u
  have hadj : massInner M (D₁p *ᵥ u) u = -massInner M (D₁m *ᵥ u) u := by
    rw [h.massInner_adjoint u u, massInner_symm h.2.2.1.isSymm u (D₁m *ᵥ u)]
  linarith

/-- Bundled statement of Lemma `\label{le:per-SBP-prop}` (`dispersive_SWE.tex`, lines 547–554). -/
theorem periodic_sbp_properties {N : ℕ} {D₁ D₂ D₁p D₁m M : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsPeriodicFirstDerivSBP D₁ M) (h₂ : IsPeriodicSecondDerivSBP D₂ M)
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m M) (u : Fin N → ℝ) :
    (onesVec N ⬝ᵥ (M *ᵥ (D₁ *ᵥ u)) = 0 ∧ onesVec N ⬝ᵥ (M *ᵥ (D₂ *ᵥ u)) = 0 ∧
      onesVec N ⬝ᵥ (M *ᵥ (D₁p *ᵥ u)) = 0 ∧ onesVec N ⬝ᵥ (M *ᵥ (D₁m *ᵥ u)) = 0) ∧
    massInner M (D₁ *ᵥ u) u = 0 ∧
    (0 ≤ massInner M (D₁m *ᵥ u) u ∧ massInner M (D₁p *ᵥ u) u ≤ 0) :=
  ⟨⟨h₁.onesVec_dotProduct_mulVec u, h₂.onesVec_dotProduct_mulVec u,
      hu.onesVec_dotProduct_mulVec_left u, hu.onesVec_dotProduct_mulVec_right u⟩,
    h₁.massInner_mulVec_self u,
    ⟨hu.massInner_mulVec_right_nonneg u, hu.massInner_mulVec_left_nonpos u⟩⟩

end PeriodicSBPProperties

/-! ### Explicit Second-Order Central SBP Operators -/

section UniformExamples

/-- Uniform grid $x_i = x_{\min} + i\,\Delta x$ for $i \in \{0, \dots, N - 1\}$. -/
@[expose] def uniformGrid (N : ℕ) (xMin dx : ℝ) : Fin N → ℝ := fun i ↦ xMin + (i.1 : ℝ) * dx
theorem uniformGrid_def (N : ℕ) (xMin dx : ℝ) :
    uniformGrid N xMin dx = fun i ↦ xMin + (i.1 : ℝ) * dx := rfl
@[simp, grind =] theorem uniformGrid_apply (N : ℕ) (xMin dx : ℝ) (i : Fin N) :
    uniformGrid N xMin dx i = xMin + (i.1 : ℝ) * dx := rfl

theorem isClosedGrid_uniformGrid {N : ℕ} (hN : 2 ≤ N) (xMin : ℝ) {dx : ℝ} (hdx : 0 < dx) :
    IsClosedGrid xMin (xMin + ((N - 1 : ℕ) : ℝ) * dx) (uniformGrid N xMin dx) := by
  refine ⟨hN, ?_, ?_, rfl⟩
  · intro i j hij
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    simp only [uniformGrid_apply]; nlinarith
  · simp [uniformGrid_apply]

/-- Trapezoidal quadrature weights $\Delta x \, (\frac{1}{2}, 1, \dots, 1, \frac{1}{2})$. -/
@[expose] noncomputable def uniformTrapezoidalWeights (N : ℕ) (dx : ℝ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then dx / 2 else dx
theorem uniformTrapezoidalWeights_def (N : ℕ) (dx : ℝ) :
    uniformTrapezoidalWeights N dx =
      fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then dx / 2 else dx := rfl
@[simp, grind =] theorem uniformTrapezoidalWeights_apply (N : ℕ) (dx : ℝ) (i : Fin N) :
    uniformTrapezoidalWeights N dx i = if i.1 = 0 ∨ i.1 = N - 1 then dx / 2 else dx := rfl

/-- Diagonal trapezoidal mass matrix $M = \Delta x \, \mathrm{diag}(\frac{1}{2}, 1, \dots, 1,
\frac{1}{2})$ (`\label{ex:first-sbp-operators}`, lines 443–449). -/
@[expose] noncomputable def uniformTrapezoidalMassMat (N : ℕ) (dx : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (uniformTrapezoidalWeights N dx)
theorem uniformTrapezoidalMassMat_def (N : ℕ) (dx : ℝ) :
    uniformTrapezoidalMassMat N dx = Matrix.diagonal (uniformTrapezoidalWeights N dx) := rfl

theorem isSpdMatrix_uniformTrapezoidalMassMat (N : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    IsSpdMatrix (uniformTrapezoidalMassMat N dx) := by
  refine IsDiagPosWeights.isSpdMatrix_diagonal fun i ↦ ?_
  rw [uniformTrapezoidalWeights_apply]; split_ifs <;> linarith

/-- Second-order central finite-difference SBP first-derivative matrix
(`\label{ex:first-sbp-operators}`, lines 436–442). -/
@[expose] noncomputable def uniformCentralFirstDiffMat (N : ℕ) (dx : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then -1 / dx else if j.1 = 1 then 1 / dx else 0
    else if i.1 = N - 1 then if j.1 = N - 2 then -1 / dx else if j.1 = N - 1 then 1 / dx else 0
    else if j.1 + 1 = i.1 then -1 / (2 * dx) else if j.1 = i.1 + 1 then 1 / (2 * dx) else 0
theorem uniformCentralFirstDiffMat_def (N : ℕ) (dx : ℝ) :
    uniformCentralFirstDiffMat N dx = Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 then -1 / dx else if j.1 = 1 then 1 / dx else 0
      else if i.1 = N - 1 then if j.1 = N - 2 then -1 / dx else if j.1 = N - 1 then 1 / dx else 0
      else if j.1 + 1 = i.1 then -1 / (2 * dx)
        else if j.1 = i.1 + 1 then 1 / (2 * dx) else 0 := rfl
@[simp, grind =] theorem uniformCentralFirstDiffMat_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    uniformCentralFirstDiffMat N dx i j =
      if i.1 = 0 then if j.1 = 0 then -1 / dx else if j.1 = 1 then 1 / dx else 0
      else if i.1 = N - 1 then if j.1 = N - 2 then -1 / dx else if j.1 = N - 1 then 1 / dx else 0
      else if j.1 + 1 = i.1 then -1 / (2 * dx)
        else if j.1 = i.1 + 1 then 1 / (2 * dx) else 0 :=
  Matrix.of_apply _ _ _

private theorem sum_fin_eq_two_of_val {N : ℕ} (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (f : Fin N → ℝ) (h0 : ∀ j : Fin N, j.1 ≠ a → j.1 ≠ b → f j = 0) :
    ∑ j : Fin N, f j = f ⟨a, ha⟩ + f ⟨b, hb⟩ :=
  Finset.sum_eq_add_of_mem ⟨a, ha⟩ ⟨b, hb⟩ (Finset.mem_univ _) (Finset.mem_univ _)
    (fun h ↦ hab (congrArg Fin.val h))
    (fun j _ ⟨hja, hjb⟩ ↦ h0 j (fun h ↦ hja (Fin.ext h)) (fun h ↦ hjb (Fin.ext h)))

theorem isConsistentDerivMatrix_uniformCentralFirstDiffMat {N : ℕ} (hN : 3 ≤ N) (dx : ℝ) :
    IsConsistentDerivMatrix (uniformCentralFirstDiffMat N dx) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, uniformCentralFirstDiffMat_apply, onesVec_apply,
    Pi.zero_apply, mul_one]
  by_cases hi0 : i.1 = 0
  · rw [sum_fin_eq_two_of_val 0 1 (by omega) (by omega) (by omega) _
      (fun j hv0 hv1 ↦ by split_ifs; first | omega | rfl)]
    dsimp only at *; split_ifs <;> first | contradiction | omega | ring
  · by_cases hiN : i.1 = N - 1
    · rw [sum_fin_eq_two_of_val (N - 2) (N - 1) (by omega) (by omega) (by omega) _
        (fun j hv2 hv1 ↦ by split_ifs; first | omega | rfl)]
      dsimp only at *; split_ifs <;> first | omega | ring
    · rw [sum_fin_eq_two_of_val (i.1 - 1) (i.1 + 1) (by omega) (by omega) (by omega) _
        (fun j hvL hvR ↦ by split_ifs <;> first | omega | rfl)]
      dsimp only at *; split_ifs <;> first | omega | ring

theorem isOrderAccurateDerivMatrix_one_uniformCentral {N : ℕ} (hN : 3 ≤ N)
    (xMin : ℝ) {dx : ℝ} (hdx : 0 < dx) :
    IsOrderAccurateDerivMatrix 1 1 (uniformGrid N xMin dx)
      (uniformCentralFirstDiffMat N dx) := by
  have hdx0 : dx ≠ 0 := hdx.ne'
  intro k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simpa [hadamardPow_zero] using isConsistentDerivMatrix_uniformCentralFirstDiffMat hN dx
  · ext i
    simp only [Matrix.mulVec, dotProduct, uniformCentralFirstDiffMat_apply, hadamardPow_apply,
      pow_one, uniformGrid_apply, Nat.descFactorial_self, Nat.factorial_one, Nat.cast_one,
      Nat.sub_self, pow_zero, Pi.smul_apply, smul_eq_mul, mul_one]
    by_cases hi0 : i.1 = 0
    · rw [sum_fin_eq_two_of_val 0 1 (by omega) (by omega) (by omega) _
        (fun j hv0 hv1 ↦ by split_ifs; first | omega | ring)]
      dsimp only at *; split_ifs <;>
        first | contradiction | omega | (simp only [Nat.cast_zero, Nat.cast_one]; field_simp; ring)
    · by_cases hiN : i.1 = N - 1
      · rw [sum_fin_eq_two_of_val (N - 2) (N - 1) (by omega) (by omega) (by omega) _
          (fun j hv2 hv1 ↦ by split_ifs; first | omega | ring)]
        have hcast : ((N - 1 : ℕ) : ℝ) = ((N - 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show N - 1 = (N - 2) + 1 by omega)
        dsimp only at *; split_ifs <;> first | omega | (rw [hcast]; field_simp; ring)
      · rw [sum_fin_eq_two_of_val (i.1 - 1) (i.1 + 1) (by omega) (by omega) (by omega) _
          (fun j hvL hvR ↦ by split_ifs <;> first | omega | ring)]
        have hcastL : (i.1 : ℝ) = ((i.1 - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show i.1 = (i.1 - 1) + 1 by omega)
        dsimp only at *; split_ifs <;>
          first | omega | (simp only [Nat.cast_add, Nat.cast_one]; rw [hcastL]; field_simp; ring)

private theorem uniformQ_apply {N : ℕ} {dx : ℝ} (hdx : 0 < dx) (i j : Fin N) :
    uniformTrapezoidalWeights N dx i * uniformCentralFirstDiffMat N dx i j =
      if i.1 = 0 then (if j.1 = 0 then -1 / 2 else if j.1 = 1 then 1 / 2 else 0)
      else if i.1 = N - 1 then (if j.1 = N - 2 then -1 / 2 else if j.1 = N - 1 then 1 / 2 else 0)
      else (if j.1 + 1 = i.1 then -1 / 2 else if j.1 = i.1 + 1 then 1 / 2 else 0) := by
  have hdx0 : dx ≠ 0 := hdx.ne'
  simp only [uniformTrapezoidalWeights_apply, uniformCentralFirstDiffMat_apply]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, true_or, ↓reduceIte]; split_ifs <;> field_simp; ring
  · by_cases hiN : i.1 = N - 1
    · simp only [hiN, or_true, ↓reduceIte]; split_ifs <;> field_simp <;> ring
    · simp only [hi0, hiN, or_self, ↓reduceIte]; split_ifs <;> field_simp; ring

/-- Example `\label{ex:first-sbp-operators}` (non-periodic case): for $N \ge 3$ and $\Delta x > 0$,
`(uniformCentralFirstDiffMat N dx, uniformTrapezoidalMassMat N dx)` is a first-derivative SBP
operator. -/
theorem isFirstDerivSBP_uniform {N : ℕ} (hN : 3 ≤ N) {dx : ℝ} (hdx : 0 < dx) :
    IsFirstDerivSBP (uniformCentralFirstDiffMat N dx) (uniformTrapezoidalMassMat N dx) := by
  refine ⟨isConsistentDerivMatrix_uniformCentralFirstDiffMat hN dx,
    isSpdMatrix_uniformTrapezoidalMassMat N hdx, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, uniformTrapezoidalMassMat_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, sbpBoundaryOp_apply_of_two_le (by omega) i j]
  rw [mul_comm (uniformCentralFirstDiffMat N dx j i), uniformQ_apply hdx i j,
    uniformQ_apply hdx j i]
  by_cases hij : i = j
  · subst hij; split_ifs <;> first | omega | norm_num
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; split_ifs <;> first | omega | norm_num

/-- Periodic uniform mass matrix $M = \Delta x \, I$ (`\label{ex:first-sbp-operators}`,
line 451). -/
@[expose] def uniformPeriodicMassMat (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun _ ↦ dx
theorem uniformPeriodicMassMat_def (N : ℕ) (dx : ℝ) :
    uniformPeriodicMassMat N dx = Matrix.diagonal fun _ ↦ dx := rfl

theorem isSpdMatrix_uniformPeriodicMassMat (N : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    IsSpdMatrix (uniformPeriodicMassMat N dx) :=
  IsDiagPosWeights.isSpdMatrix_diagonal fun _ ↦ hdx

/-- Second-order central periodic finite-difference SBP first-derivative matrix
(`\label{ex:first-sbp-operators}`, lines 453–460). -/
@[expose] noncomputable def uniformPeriodicFirstDiffMat (N : ℕ) (dx : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 1 then 1 / (2 * dx) else if j.1 = N - 1 then -1 / (2 * dx) else 0
    else if i.1 = N - 1 then if j.1 = 0 then 1 / (2 * dx)
      else if j.1 = N - 2 then -1 / (2 * dx) else 0
    else if j.1 + 1 = i.1 then -1 / (2 * dx) else if j.1 = i.1 + 1 then 1 / (2 * dx) else 0
theorem uniformPeriodicFirstDiffMat_def (N : ℕ) (dx : ℝ) :
    uniformPeriodicFirstDiffMat N dx = Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 1 then 1 / (2 * dx) else if j.1 = N - 1 then -1 / (2 * dx) else 0
      else if i.1 = N - 1 then if j.1 = 0 then 1 / (2 * dx)
        else if j.1 = N - 2 then -1 / (2 * dx) else 0
      else if j.1 + 1 = i.1 then -1 / (2 * dx)
        else if j.1 = i.1 + 1 then 1 / (2 * dx) else 0 := rfl
@[simp, grind =] theorem uniformPeriodicFirstDiffMat_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    uniformPeriodicFirstDiffMat N dx i j =
      if i.1 = 0 then if j.1 = 1 then 1 / (2 * dx) else if j.1 = N - 1 then -1 / (2 * dx) else 0
      else if i.1 = N - 1 then if j.1 = 0 then 1 / (2 * dx)
        else if j.1 = N - 2 then -1 / (2 * dx) else 0
      else if j.1 + 1 = i.1 then -1 / (2 * dx)
        else if j.1 = i.1 + 1 then 1 / (2 * dx) else 0 :=
  Matrix.of_apply _ _ _

theorem isConsistentDerivMatrix_uniformPeriodicFirstDiffMat {N : ℕ} (hN : 3 ≤ N) (dx : ℝ) :
    IsConsistentDerivMatrix (uniformPeriodicFirstDiffMat N dx) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, uniformPeriodicFirstDiffMat_apply, onesVec_apply,
    Pi.zero_apply, mul_one]
  by_cases hi0 : i.1 = 0
  · rw [sum_fin_eq_two_of_val 1 (N - 1) (by omega) (by omega) (by omega) _
      (fun j hv1 hvN ↦ by split_ifs; first | omega | rfl)]
    dsimp only at *; split_ifs <;> first | omega | ring
  · by_cases hiN : i.1 = N - 1
    · rw [sum_fin_eq_two_of_val 0 (N - 2) (by omega) (by omega) (by omega) _
        (fun j hv0 hv2 ↦ by split_ifs; first | omega | rfl)]
      dsimp only at *; split_ifs <;> first | omega | ring
    · rw [sum_fin_eq_two_of_val (i.1 - 1) (i.1 + 1) (by omega) (by omega) (by omega) _
        (fun j hvL hvR ↦ by split_ifs <;> first | omega | rfl)]
      dsimp only at *; split_ifs <;> first | omega | ring

private theorem uniformPeriodicQ_apply {N : ℕ} {dx : ℝ} (hdx : 0 < dx) (i j : Fin N) :
    dx * uniformPeriodicFirstDiffMat N dx i j =
      if i.1 = 0 then (if j.1 = 1 then 1 / 2 else if j.1 = N - 1 then -1 / 2 else 0)
      else if i.1 = N - 1 then (if j.1 = 0 then 1 / 2 else if j.1 = N - 2 then -1 / 2 else 0)
      else (if j.1 + 1 = i.1 then -1 / 2 else if j.1 = i.1 + 1 then 1 / 2 else 0) := by
  have hdx0 : dx ≠ 0 := hdx.ne'
  simp only [uniformPeriodicFirstDiffMat_apply]
  split_ifs <;> field_simp <;> ring

/-- Example `\label{ex:first-sbp-operators}` (periodic case): for $N \ge 3$ and $\Delta x > 0$,
`(uniformPeriodicFirstDiffMat N dx, uniformPeriodicMassMat N dx)` is a periodic first-derivative
SBP operator. -/
theorem isPeriodicFirstDerivSBP_uniform {N : ℕ} (hN : 3 ≤ N) {dx : ℝ} (hdx : 0 < dx) :
    IsPeriodicFirstDerivSBP (uniformPeriodicFirstDiffMat N dx) (uniformPeriodicMassMat N dx) := by
  refine ⟨isConsistentDerivMatrix_uniformPeriodicFirstDiffMat hN dx,
    isSpdMatrix_uniformPeriodicMassMat N hdx, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, uniformPeriodicMassMat_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  rw [mul_comm (uniformPeriodicFirstDiffMat N dx j i), uniformPeriodicQ_apply hdx i j,
    uniformPeriodicQ_apply hdx j i]
  split_ifs <;> first | omega | norm_num

end UniformExamples

/-! ### Reflecting Boundary Operators (`dispersive_SWE.tex`, lines 651–674) -/

section ReflectingOperators

/-- Induced second-derivative Dirichlet operator $D_{2,D} = P_D D_1^2$
(`dispersive_SWE.tex`, line 667). -/
@[expose] def dirichletSecondDerivOp {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  interiorProjMat N * (D₁ * D₁)
theorem dirichletSecondDerivOp_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) :
    dirichletSecondDerivOp D₁ = interiorProjMat N * (D₁ * D₁) := rfl

/-- Predicate asserting that $D_{2,D}$ imposes homogeneous Dirichlet boundary conditions
$(I - P_D) D_{2,D} = 0$ and agrees with $D_1^2$ on interior nodes $P_D D_{2,D} = P_D D_1^2$
(`dispersive_SWE.tex`, lines 663–667). -/
@[expose] def IsDirichletSecondDerivOp {N : ℕ} (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  interiorProjMat N * D₂D = interiorProjMat N * (D₁ * D₁) ∧ (1 - interiorProjMat N) * D₂D = 0
theorem isDirichletSecondDerivOp_def {N : ℕ} (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ) :
    IsDirichletSecondDerivOp D₁ D₂D =
      (interiorProjMat N * D₂D = interiorProjMat N * (D₁ * D₁) ∧
        (1 - interiorProjMat N) * D₂D = 0) := rfl
@[simp, grind =] theorem isDirichletSecondDerivOp_iff {N : ℕ} (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ) :
    IsDirichletSecondDerivOp D₁ D₂D ↔
      interiorProjMat N * D₂D = interiorProjMat N * (D₁ * D₁) ∧
        (1 - interiorProjMat N) * D₂D = 0 := Iff.rfl

theorem isDirichletSecondDerivOp_dirichletSecondDerivOp {N : ℕ}
    (D₁ : Matrix (Fin N) (Fin N) ℝ) :
    IsDirichletSecondDerivOp D₁ (dirichletSecondDerivOp D₁) := by
  refine ⟨?_, ?_⟩
  · rw [dirichletSecondDerivOp_def, ← Matrix.mul_assoc, interiorProjMat_mul_self]
  · rw [dirichletSecondDerivOp_def, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      interiorProjMat_mul_self, sub_self, Matrix.zero_mul]

/-- Characterization of the homogeneous Dirichlet system (`dispersive_SWE.tex`, line 665):
whenever $(I - P_D) D_{2,D} = 0$ and $(I - P_D)\mathbf{w} = \mathbf{0}$,
$(I - \delta D_{2,D} K)\mathbf{v} = \mathbf{w}$ holds if and only if
$P_D(I - \delta D_{2,D} K)\mathbf{v} = P_D \mathbf{w}$ and $(I - P_D)\mathbf{v} = \mathbf{0}$. -/
theorem dirichlet_operator_apply_iff {N : ℕ} {D₂D K : Matrix (Fin N) (Fin N) ℝ}
    (hD : (1 - interiorProjMat N) * D₂D = 0) (δ : ℝ) {v w : Fin N → ℝ}
    (hw : (1 - interiorProjMat N) *ᵥ w = 0) :
    (1 - δ • (D₂D * K)) *ᵥ v = w ↔
      interiorProjMat N *ᵥ ((1 - δ • (D₂D * K)) *ᵥ v) = interiorProjMat N *ᵥ w ∧
        (1 - interiorProjMat N) *ᵥ v = 0 := by
  have hmat : (1 - interiorProjMat N) * (1 - δ • (D₂D * K)) = 1 - interiorProjMat N := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      hD, Matrix.zero_mul, smul_zero, sub_zero]
  have hbnd : (1 - interiorProjMat N) *ᵥ ((1 - δ • (D₂D * K)) *ᵥ v) =
      (1 - interiorProjMat N) *ᵥ v := by rw [Matrix.mulVec_mulVec, hmat]
  constructor
  · intro h; refine ⟨by rw [h], ?_⟩; rw [← hbnd, h, hw]
  · rintro ⟨hint, hzero⟩
    have hsplit : ∀ x : Fin N → ℝ,
        interiorProjMat N *ᵥ x + (1 - interiorProjMat N) *ᵥ x = x := by
      intro x; rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rw [← hsplit ((1 - δ • (D₂D * K)) *ᵥ v), ← hsplit w, hint, hbnd, hzero, hw]

/-- Weak-strong Neumann second-derivative operator $D_{2,N}^K = D_1 P_D K D_1$
(`dispersive_SWE.tex`, line 672). -/
@[expose] def neumannSecondDerivOp {N : ℕ} (D₁ K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  D₁ * interiorProjMat N * K * D₁
theorem neumannSecondDerivOp_def {N : ℕ} (D₁ K : Matrix (Fin N) (Fin N) ℝ) :
    neumannSecondDerivOp D₁ K = D₁ * interiorProjMat N * K * D₁ := rfl

/-- SBP boundary-annihilation identity for the weak-strong Neumann operator
(`dispersive_SWE.tex`, line 672): $D_1^T M P_D = -M D_1 P_D$. -/
theorem IsFirstDerivSBP.transpose_mul_mass_mul_interiorProjMat {N : ℕ} (hN : 2 ≤ N)
    {D₁ M : Matrix (Fin N) (Fin N) ℝ} (hSBP : IsFirstDerivSBP D₁ M) :
    D₁ᵀ * M * interiorProjMat N = -(M * D₁ * interiorProjMat N) := by
  have hDT : D₁ᵀ * M = sbpBoundaryOp N - M * D₁ := eq_sub_of_add_eq' hSBP.2.2
  rw [hDT, Matrix.sub_mul, sbpBoundaryOp_mul_interiorProjMat_eq_zero hN, zero_sub]

/-- Equivalence of the weak-strong Neumann operator forms (`dispersive_SWE.tex`,
lines 670–672): $I + \delta M^{-1} D_1^T M P_D K D_1 = I - \delta D_{2,N}^K$. -/
theorem neumann_operator_eq {N : ℕ} (hN : 2 ≤ N) {D₁ M K : Matrix (Fin N) (Fin N) ℝ}
    (hSBP : IsFirstDerivSBP D₁ M) (hMinv : M⁻¹ * M = 1) (δ : ℝ) :
    1 + δ • (M⁻¹ * D₁ᵀ * M * interiorProjMat N * K * D₁) =
      1 - δ • neumannSecondDerivOp D₁ K := by
  have h1 : M⁻¹ * D₁ᵀ * M * interiorProjMat N = -(D₁ * interiorProjMat N) := by
    calc M⁻¹ * D₁ᵀ * M * interiorProjMat N
        = M⁻¹ * (D₁ᵀ * M * interiorProjMat N) := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (-(M * D₁ * interiorProjMat N)) := by
          rw [hSBP.transpose_mul_mass_mul_interiorProjMat hN]
      _ = -((M⁻¹ * M) * (D₁ * interiorProjMat N)) := by
          rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -(D₁ * interiorProjMat N) := by rw [hMinv, Matrix.one_mul]
  calc 1 + δ • (M⁻¹ * D₁ᵀ * M * interiorProjMat N * K * D₁)
      = 1 + δ • ((-(D₁ * interiorProjMat N)) * K * D₁) := by rw [h1]
    _ = 1 - δ • neumannSecondDerivOp D₁ K := by
        rw [neumannSecondDerivOp_def, Matrix.neg_mul, Matrix.neg_mul, smul_neg, sub_eq_add_neg]

end ReflectingOperators

end Papers.arxiv_2402_16669
