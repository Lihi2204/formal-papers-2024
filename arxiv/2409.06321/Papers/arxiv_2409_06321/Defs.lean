module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Core-Conditioned
   Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems",
   arXiv:2409.06321, https://arxiv.org/abs/2409.06321. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Optimization.BlockCoordinateDescent.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Core Definitions for Regularized Matrix Tri-Factorization

This module defines the fundamental mathematical objects of Katende's core-conditioned regularized
matrix tri-factorization (`arXiv:2409.06321`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

* `modelClass`: the rank-$r$ tri-factorized matrix class $\mathcal{M}_r = \{P D Q\}$.
* `condNumber`: the extended spectral condition number $\kappa(B) \in [1, \infty]$ taking $\top$ on
  singular square matrices.
* `quadraticReg`, `mainObjective`, `quadraticObjective`, `weightedObjective`: the regularized
  full-data and weighted/masked tri-factorization objectives ($F$, $\Phi_A$, $F_W$, $\Psi_A$).
* `coreAdmissibleSet`: the explicit core-conditioning constraint set
  $\mathcal{D}_{\delta, M} = \{D \in \mathbb{R}^{r \times r} :
  \sigma_{\min}(D) \ge \delta,\, \|D\|_2 \le M\}$.
* `IsCoerciveReg`: Assumption 1 (proper, lower semicontinuous, bounded-below, norm-coercive
  regularizer).

## Main declarations

* `Papers.arxiv_2409_06321.modelClass`, `mem_modelClass_iff`
* `Papers.arxiv_2409_06321.condNumber`, `condNumber_of_isUnit`, `condNumber_of_not_isUnit`,
  `condNumber_eq_div_singularValues`
* `Papers.arxiv_2409_06321.quadraticReg`, `mainObjective`, `quadraticObjective`,
  `weightedObjective`
* `Papers.arxiv_2409_06321.coreAdmissibleSet`, `isClosed_coreAdmissibleSet`,
  `isBounded_coreAdmissibleSet`, `isCompact_coreAdmissibleSet`,
  `smul_one_mem_coreAdmissibleSet`, `isUnit_of_mem_coreAdmissibleSet`,
  `condNumber_le_of_mem_coreAdmissibleSet`
* `Papers.arxiv_2409_06321.IsCoerciveReg`, `IsCoerciveReg.hasBoundedSublevels`,
  `isCoerciveReg_quadraticReg`

## Source correspondence

Corresponds to `preprint.tex`, Section 2
(`\label{eq:main_objective}`, Assumption 1) and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06321

open Filter Matrix Set Topology
open scoped ENNReal

section NormsAndHelpers

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm expressed explicitly as the double sum of squared entries. -/
theorem frob_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Squared Frobenius norm expressed via trace of `Aᵀ * A`. -/
theorem frob_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frob_norm_sq_eq_sum_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Frobenius inner product expansion of `‖A + B‖^2`. -/
theorem frob_norm_add_sq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * (Aᵀ * B).trace + ‖B‖ ^ 2 := by
  rw [frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, Matrix.trace]
  simp only [Matrix.add_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦ A i j * B i j)]
  simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- Squared Frobenius norm of `s • 1` on `Fin r × Fin r`. -/
theorem frob_norm_smul_one_sq (r : ℕ) (s : ℝ) :
    ‖s • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 = (r : ℝ) * s ^ 2 := by
  rw [frob_norm_sq_eq_sum_sq]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  trans ∑ i : Fin r, s ^ 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · simp

end NormsAndHelpers

section CoreDefinitions

/-- The tri-factorized rank-`r` model class
`ℳ_r = { P * D * Q | P : Matrix (Fin m) (Fin r) ℝ, D : Matrix (Fin r) (Fin r) ℝ,
Q : Matrix (Fin r) (Fin n) ℝ }`. -/
def modelClass (m n r : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  { X | ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin n) ℝ), X = P * D * Q }

/-- Definitional unfolding of `modelClass`. -/
theorem modelClass_def (m n r : ℕ) :
    modelClass m n r =
      { X | ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
          (Q : Matrix (Fin r) (Fin n) ℝ), X = P * D * Q } := by
  rfl

@[simp, grind =]
theorem mem_modelClass_iff {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ modelClass m n r ↔
      ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
        (Q : Matrix (Fin r) (Fin n) ℝ), X = P * D * Q :=
  Iff.rfl

/-- Extended spectral condition number `κ(B) ∈ ℝ≥0∞`: equals `ENNReal.ofReal B.l2CondNumber`
when `B` is nonsingular (`IsUnit B`), and `⊤` when `B` is singular (`¬ IsUnit B`). -/
noncomputable def condNumber {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (IsUnit B) (Classical.propDecidable (IsUnit B)) (ENNReal.ofReal B.l2CondNumber) ⊤

/-- Definitional unfolding of `condNumber`. -/
theorem condNumber_def {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    condNumber B =
      @ite ℝ≥0∞ (IsUnit B) (Classical.propDecidable (IsUnit B))
        (ENNReal.ofReal B.l2CondNumber) ⊤ := by
  rfl

/-- On a nonsingular matrix, `condNumber B = ENNReal.ofReal B.l2CondNumber`. -/
@[simp]
theorem condNumber_of_isUnit {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B) :
    condNumber B = ENNReal.ofReal B.l2CondNumber := by
  rw [condNumber_def]
  exact ite_eq_left hB

/-- On a singular matrix, `condNumber B = ⊤`. -/
@[simp]
theorem condNumber_of_not_isUnit {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : ¬ IsUnit B) :
    condNumber B = ⊤ := by
  rw [condNumber_def]
  exact ite_eq_right hB

/-- On `[NeZero r]`, the identity matrix has `condNumber 1 = 1`. -/
theorem condNumber_one {r : ℕ} [NeZero r] :
    condNumber (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  rw [condNumber_of_isUnit isUnit_one, Matrix.l2CondNumber_one, ENNReal.ofReal_one]

/-- Singular-value ratio formula for `condNumber` on a nonsingular `r × r` matrix with
`[NeZero r]`. -/
theorem condNumber_eq_div_singularValues {r : ℕ} [NeZero r] {B : Matrix (Fin r) (Fin r) ℝ}
    (hB : IsUnit B) :
    condNumber B =
      ENNReal.ofReal
        (B.toEuclideanLin.singularValues 0 / B.toEuclideanLin.singularValues (r - 1)) := by
  rw [condNumber_of_isUnit hB, Matrix.l2CondNumber_eq_div_singularValues hB]

/-- For `[NeZero r]`, every square matrix satisfies `1 ≤ condNumber B`. -/
theorem one_le_condNumber {r : ℕ} [NeZero r] (B : Matrix (Fin r) (Fin r) ℝ) :
    1 ≤ condNumber B := by
  by_cases hB : IsUnit B
  · rw [condNumber_of_isUnit hB, ENNReal.one_le_ofReal]
    exact Matrix.one_le_l2CondNumber hB
  · rw [condNumber_of_not_isUnit hB]
    exact le_top

/-- Bounding `condNumber B` from an explicit `L2Operator` norm and inverse norm bound on a
nonsingular matrix. -/
theorem condNumber_le_of_isUnit_of_mul_le {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B)
    {c : ℝ} (hc : (open scoped Matrix.Norms.L2Operator in ‖B‖ * ‖B⁻¹‖) ≤ c) :
    condNumber B ≤ ENNReal.ofReal c := by
  rw [condNumber_of_isUnit hB]
  exact ENNReal.ofReal_le_ofReal (by simpa [Matrix.l2CondNumber_def] using hc)

section FrobeniusObjectives

open scoped Matrix.Norms.Frobenius

/-- The quadratic regularizer
`ℛ(P, D, Q) = (α_P / 2) * ‖P‖_F^2 + (α_D / 2) * ‖D‖_F^2 + (α_Q / 2) * ‖Q‖_F^2`. -/
noncomputable def quadraticReg {m r n : ℕ} (αP αD αQ : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (αP / 2) * ‖P‖ ^ 2 + (αD / 2) * ‖D‖ ^ 2 + (αQ / 2) * ‖Q‖ ^ 2

/-- Definitional formula for `quadraticReg`. -/
theorem quadraticReg_def {m r n : ℕ} (αP αD αQ : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    quadraticReg αP αD αQ P D Q =
      (αP / 2) * ‖P‖ ^ 2 + (αD / 2) * ‖D‖ ^ 2 + (αQ / 2) * ‖Q‖ ^ 2 := by
  rfl

/-- Nonnegativity of `quadraticReg` for nonnegative regularization parameters. -/
theorem quadraticReg_nonneg {m r n : ℕ} {αP αD αQ : ℝ}
    (hP : 0 ≤ αP) (hD : 0 ≤ αD) (hQ : 0 ≤ αQ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ quadraticReg αP αD αQ P D Q := by
  rw [quadraticReg_def]
  positivity

@[simp]
theorem quadraticReg_zero {m r n : ℕ} (αP αD αQ : ℝ) :
    quadraticReg αP αD αQ (0 : Matrix (Fin m) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin r) ℝ)
      (0 : Matrix (Fin r) (Fin n) ℝ) = 0 := by
  simp [quadraticReg_def]

/-- Continuity of `quadraticReg` on the product factor space. -/
theorem continuous_quadraticReg {m r n : ℕ} (αP αD αQ : ℝ) :
    Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ quadraticReg αP αD αQ z.1 z.2.1 z.2.2) := by
  simp only [quadraticReg_def]
  fun_prop

/-- The general regularized full-data tri-factorization objective
`F(P, D, Q) = (1 / 2) * ‖A - P * D * Q‖_F^2 + ℛ(P, D, Q)` with extended-real regularizer `ℛ`. -/
noncomputable def mainObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : EReal :=
  (((1 / 2 : ℝ) * ‖A - P * D * Q‖ ^ 2 : ℝ) : EReal) + R (P, D, Q)

/-- Definitional formula for `mainObjective`. -/
theorem mainObjective_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    mainObjective A R P D Q =
      (((1 / 2 : ℝ) * ‖A - P * D * Q‖ ^ 2 : ℝ) : EReal) + R (P, D, Q) := by
  rfl

/-- Whenever `R` never takes `⊥`, `mainObjective` never takes `⊥`. -/
theorem mainObjective_ne_bot {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : ∀ z, R z ≠ ⊥) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    mainObjective A R P D Q ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR (P, D, Q)⟩

/-- The quadratic-regularized full-data objective `Φ_A(P, D, Q)`. -/
noncomputable def quadraticObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖A - P * D * Q‖ ^ 2 + quadraticReg αP αD αQ P D Q

/-- Definitional formula for `quadraticObjective`. -/
theorem quadraticObjective_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    quadraticObjective A αP αD αQ P D Q =
      (1 / 2 : ℝ) * ‖A - P * D * Q‖ ^ 2 + quadraticReg αP αD αQ P D Q := by
  rfl

/-- Bridge equating coerced `quadraticObjective` with `mainObjective` of `quadraticReg`. -/
theorem coe_quadraticObjective_eq_mainObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    (quadraticObjective A αP αD αQ P D Q : EReal) =
      mainObjective A (fun z ↦ (quadraticReg αP αD αQ z.1 z.2.1 z.2.2 : EReal)) P D Q := by
  simp [quadraticObjective_def, mainObjective_def, EReal.coe_add]

/-- Nonnegativity of `quadraticObjective` when `αP, αD, αQ ≥ 0`. -/
theorem quadraticObjective_nonneg {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hP : 0 ≤ αP) (hD : 0 ≤ αD) (hQ : 0 ≤ αQ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ quadraticObjective A αP αD αQ P D Q := by
  rw [quadraticObjective_def]
  exact add_nonneg (by positivity) (quadraticReg_nonneg hP hD hQ P D Q)

/-- Continuity of `quadraticObjective` on the product factor space. -/
theorem continuous_quadraticObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) :
    Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2) := by
  simp only [quadraticObjective_def]
  have hres : Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖A - z.1 * z.2.1 * z.2.2‖ ^ 2) := by
    have hmul : Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ z.1 * z.2.1 * z.2.2) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop
    refine Continuous.mul continuous_const (Continuous.pow ?_ 2)
    exact Continuous.norm (continuous_const.sub hmul)
  exact hres.add (continuous_quadraticReg αP αD αQ)

/-- The weighted/masked tri-factorization objective
`Ψ_A(P, D, Q) = (1 / 2) * ‖W ⊙ (A - P * D * Q)‖_F^2 + ℛ(P, D, Q)`. -/
noncomputable def weightedObjective {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖W ⊙ (A - P * D * Q)‖ ^ 2 + R (P, D, Q)

/-- Definitional formula for `weightedObjective`. -/
theorem weightedObjective_def {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    weightedObjective A W R P D Q =
      (1 / 2 : ℝ) * ‖W ⊙ (A - P * D * Q)‖ ^ 2 + R (P, D, Q) := by
  rfl

/-- Extended-real weighted objective for extended-real regularizers `ℛ`. -/
noncomputable def weightedObjectiveEReal {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : EReal :=
  (((1 / 2 : ℝ) * ‖W ⊙ (A - P * D * Q)‖ ^ 2 : ℝ) : EReal) + R (P, D, Q)

/-- Definitional formula for `weightedObjectiveEReal`. -/
theorem weightedObjectiveEReal_def {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    weightedObjectiveEReal A W R P D Q =
      (((1 / 2 : ℝ) * ‖W ⊙ (A - P * D * Q)‖ ^ 2 : ℝ) : EReal) + R (P, D, Q) := by
  rfl

/-- When `W` is the all-ones matrix `Matrix.of 1`, `weightedObjective` reduces to the full-data
objective. -/
@[simp]
theorem weightedObjective_of_ones {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    weightedObjective A (Matrix.of 1) R P D Q =
      (1 / 2 : ℝ) * ‖A - P * D * Q‖ ^ 2 + R (P, D, Q) := by
  rw [weightedObjective_def, Matrix.of_one_hadamard]

end FrobeniusObjectives

section CoreAdmissibleSet

open scoped Matrix.Norms.L2Operator

/-- The explicit core-conditioning admissible set
`𝒟_{δ, M} = { D : Matrix (Fin r) (Fin r) ℝ | δ ≤ D.minSingularValue ∧ ‖D‖_2 ≤ M }`. -/
def coreAdmissibleSet (r : ℕ) (δ M : ℝ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  { D | δ ≤ D.minSingularValue ∧ ‖D‖ ≤ M }

/-- Definitional unfolding of `coreAdmissibleSet`. -/
theorem coreAdmissibleSet_def (r : ℕ) (δ M : ℝ) :
    coreAdmissibleSet r δ M = { D | δ ≤ D.minSingularValue ∧ ‖D‖ ≤ M } := by
  rfl

@[simp, grind =]
theorem mem_coreAdmissibleSet_iff {r : ℕ} {δ M : ℝ} {D : Matrix (Fin r) (Fin r) ℝ} :
    D ∈ coreAdmissibleSet r δ M ↔ δ ≤ D.minSingularValue ∧ ‖D‖ ≤ M :=
  Iff.rfl

/-- Every matrix in `coreAdmissibleSet r δ M` with `0 < δ` is nonsingular (`IsUnit`). -/
theorem isUnit_of_mem_coreAdmissibleSet {r : ℕ} {δ M : ℝ} (hδ : 0 < δ)
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D ∈ coreAdmissibleSet r δ M) :
    IsUnit D := by
  have hpos : 0 < D.minSingularValue := hδ.trans_le hD.1
  have hinj : Function.Injective D.toEuclideanLin := (D.minSingularValue_pos_iff.mp hpos).2
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hlin : D.toEuclideanLin (WithLp.toLp 2 x) = D.toEuclideanLin (WithLp.toLp 2 y) := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin] using hxy
  exact congrArg WithLp.ofLp (hinj hlin)

/-- Every matrix `D ∈ coreAdmissibleSet r δ M` with `0 < δ` satisfies `κ(D) ≤ M / δ`. -/
theorem condNumber_le_of_mem_coreAdmissibleSet {r : ℕ} {δ M : ℝ} (hδ : 0 < δ)
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D ∈ coreAdmissibleSet r δ M) :
    condNumber D ≤ ENNReal.ofReal (M / δ) := by
  have hpos : 0 < D.minSingularValue := hδ.trans_le hD.1
  have hne : Nonempty (Fin r) := (D.minSingularValue_pos_iff.mp hpos).1
  have hr : NeZero r := ⟨Fintype.card_fin r ▸ Fintype.card_ne_zero⟩
  have hunit : IsUnit D := isUnit_of_mem_coreAdmissibleSet hδ hD
  rw [condNumber_eq_div_singularValues hunit, ← Matrix.l2_opNorm_eq_singularValues_zero]
  have hmin_eq : D.toEuclideanLin.singularValues (r - 1) = D.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
  rw [hmin_eq]
  exact ENNReal.ofReal_le_ofReal (div_le_div₀ ((norm_nonneg D).trans hD.2) hD.2 hδ hD.1)

/-- For `[NeZero r]` and `0 < δ ≤ M`, the scaled identity `δ • 1` belongs to
`coreAdmissibleSet r δ M`. -/
theorem smul_one_mem_coreAdmissibleSet {r : ℕ} [NeZero r] {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) :
    (δ • (1 : Matrix (Fin r) (Fin r) ℝ)) ∈ coreAdmissibleSet r δ M := by
  have hdiag : δ • (1 : Matrix (Fin r) (Fin r) ℝ) = Matrix.diagonal (fun _ ↦ δ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hnorm : ‖δ • (1 : Matrix (Fin r) (Fin r) ℝ)‖ = δ := by
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hδ.le]
      intro i
      simp [Real.norm_eq_abs, abs_of_pos hδ]
    · have h0 := norm_le_pi_norm (fun _ : Fin r ↦ δ) 0
      rwa [Real.norm_eq_abs, abs_of_pos hδ] at h0
  have hmin : (δ • (1 : Matrix (Fin r) (Fin r) ℝ)).minSingularValue = δ := by
    rw [Matrix.minSingularValue_def, hdiag]
    let e : Matrix.unitaryGroup (Fin r) ℝ := 1
    have hmul : Matrix.diagonal (fun _ : Fin r ↦ δ) =
        (e : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal (fun _ : Fin r ↦ δ) * e := by
      simp [e]
    have hsv := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (Matrix.diagonal (fun _ : Fin r ↦ δ)) (fun _ : Fin r ↦ δ) (fun _ ↦ hδ.le)
      (fun _ _ _ ↦ le_rfl) e e hmul ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
    simpa using hsv
  exact ⟨hmin.ge, hnorm.le.trans hδM⟩

/-- `coreAdmissibleSet r δ M` is bounded in `Matrix (Fin r) (Fin r) ℝ`. -/
theorem isBounded_coreAdmissibleSet (r : ℕ) (δ M : ℝ) :
    Bornology.IsBounded (coreAdmissibleSet r δ M) := by
  rw [isBounded_iff_forall_norm_le]
  exact ⟨max M 0, fun D hD ↦ hD.2.trans (le_max_left M 0)⟩

private lemma continuous_minSingularValue (r : ℕ) :
    Continuous (fun D : Matrix (Fin r) (Fin r) ℝ ↦ D.minSingularValue) := by
  rw [Metric.continuous_iff]
  intro D ε hε
  refine ⟨ε, hε, fun {D'} hDD' ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff_le : |D'.minSingularValue - D.minSingularValue| ≤ ‖D' - D‖ := by
    rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def, Fintype.card_fin]
    calc |D'.toEuclideanLin.singularValues (r - 1) - D.toEuclideanLin.singularValues (r - 1)|
        ≤ ‖LinearMap.toContinuousLinearMap (D'.toEuclideanLin - D.toEuclideanLin)‖ :=
          LinearMap.abs_singularValues_sub_singularValues_le _ _ (r - 1)
      _ = ‖D' - D‖ := by
          rw [← map_sub, Matrix.l2_opNorm_def]
          rfl
  exact hdiff_le.trans_lt (by simpa [dist_eq_norm] using hDD')

/-- `coreAdmissibleSet r δ M` is closed in `Matrix (Fin r) (Fin r) ℝ`. -/
theorem isClosed_coreAdmissibleSet (r : ℕ) (δ M : ℝ) :
    IsClosed (coreAdmissibleSet r δ M) := by
  have h1 : IsClosed { D : Matrix (Fin r) (Fin r) ℝ | δ ≤ D.minSingularValue } :=
    isClosed_le continuous_const (continuous_minSingularValue r)
  have h2 : IsClosed { D : Matrix (Fin r) (Fin r) ℝ | ‖D‖ ≤ M } :=
    isClosed_le continuous_norm continuous_const
  exact h1.inter h2

/-- `coreAdmissibleSet r δ M` is compact in `Matrix (Fin r) (Fin r) ℝ`. -/
theorem isCompact_coreAdmissibleSet (r : ℕ) (δ M : ℝ) :
    IsCompact (coreAdmissibleSet r δ M) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_coreAdmissibleSet r δ M)
    (isBounded_coreAdmissibleSet r δ M)

end CoreAdmissibleSet

section CoerciveRegularization

open scoped Matrix.Norms.Frobenius

/-- **Assumption 1 (Coercive regularization)**: the regularizer `ℛ` on `(P, D, Q)` is proper,
lower semicontinuous, bounded from below, and coercive (`ℛ(P, D, Q) → +∞` as
`‖P‖_F + ‖D‖_F + ‖Q‖_F → +∞`). -/
def IsCoerciveReg {m r n : ℕ}
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal) : Prop :=
  Optimization.IsProperEReal R ∧
    LowerSemicontinuous R ∧
    (∃ c : ℝ, ∀ z, (c : EReal) ≤ R z) ∧
    Filter.Tendsto R
      (Filter.comap (fun z ↦ ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) Filter.atTop)
      (nhds (⊤ : EReal))

/-- Definitional unfolding of `IsCoerciveReg`. -/
theorem isCoerciveReg_def {m r n : ℕ}
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal) :
    IsCoerciveReg R =
      (Optimization.IsProperEReal R ∧
        LowerSemicontinuous R ∧
        (∃ c : ℝ, ∀ z, (c : EReal) ≤ R z) ∧
        Filter.Tendsto R
          (Filter.comap (fun z ↦ ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) Filter.atTop)
          (nhds (⊤ : EReal))) := by
  rfl

/-- `IsCoerciveReg` implies `Optimization.IsProperEReal R`. -/
theorem IsCoerciveReg.isProperEReal {m r n : ℕ}
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal} (hR : IsCoerciveReg R) :
    Optimization.IsProperEReal R :=
  hR.1

/-- `IsCoerciveReg` implies `LowerSemicontinuous R`. -/
theorem IsCoerciveReg.lowerSemicontinuous {m r n : ℕ}
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal} (hR : IsCoerciveReg R) :
    LowerSemicontinuous R :=
  hR.2.1

/-- `IsCoerciveReg` implies `R` is bounded below by a real constant. -/
theorem IsCoerciveReg.bddBelow_real {m r n : ℕ}
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal} (hR : IsCoerciveReg R) :
    ∃ c : ℝ, ∀ z, (c : EReal) ≤ R z :=
  hR.2.2.1

/-- `IsCoerciveReg` implies `Optimization.HasBoundedSublevels R`. -/
theorem IsCoerciveReg.hasBoundedSublevels {m r n : ℕ}
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal} (hR : IsCoerciveReg R) :
    Optimization.HasBoundedSublevels R := by
  intro μ
  have hmem : Set.Ioi (μ : EReal) ∈ nhds (⊤ : EReal) := Ioi_mem_nhds (EReal.coe_lt_top μ)
  have hpre := hR.2.2.2 hmem
  rw [Filter.mem_map, Filter.mem_comap] at hpre
  rcases hpre with ⟨s, hs, hsub⟩
  obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp hs
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max B 0, fun z hz ↦ ?_⟩
  rw [Optimization.mem_erealSublevelSet_iff] at hz
  by_contra hlt
  push Not at hlt
  have hsum : B ≤ ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖ := by
    have hmax : max B 0 < ‖z‖ := hlt
    have hnorm : ‖z‖ = max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) := by
      simp [Prod.norm_def]
    have hn1 : B ≤ ‖z‖ := (le_max_left B 0).trans hmax.le
    have hle_sum : ‖z‖ ≤ ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖ := by
      rw [hnorm]
      exact max_le (by linarith [norm_nonneg z.2.1, norm_nonneg z.2.2])
        (max_le (by linarith [norm_nonneg z.1, norm_nonneg z.2.2])
          (by linarith [norm_nonneg z.1, norm_nonneg z.2.1]))
    exact hn1.trans hle_sum
  have hgt : (μ : EReal) < R z := hsub (hB _ hsum)
  exact (not_le_of_gt hgt) hz

/-- For strictly positive ridge parameters `αP, αD, αQ > 0`, the quadratic regularizer satisfies
`IsCoerciveReg`. -/
theorem isCoerciveReg_quadraticReg {m r n : ℕ} {αP αD αQ : ℝ}
    (hP : 0 < αP) (hD : 0 < αD) (hQ : 0 < αQ) :
    IsCoerciveReg
      (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦
        (quadraticReg αP αD αQ z.1 z.2.1 z.2.2 : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩⟩,
    EReal.continuous_coe_iff.mpr (continuous_quadraticReg αP αD αQ) |>.lowerSemicontinuous,
    ⟨0, fun z ↦ EReal.coe_nonneg.mpr (quadraticReg_nonneg hP.le hD.le hQ.le z.1 z.2.1 z.2.2)⟩, ?_⟩
  rw [tendsto_def]
  intro s hs
  obtain ⟨μ, hμ⟩ := EReal.mem_nhds_top_iff.mp hs
  let α := min αP (min αD αQ)
  have hα : 0 < α := lt_min hP (lt_min hD hQ)
  let B := Real.sqrt (6 * max (μ + 1) 0 / α)
  rw [Filter.mem_comap]
  refine ⟨Set.Ici B, Filter.Ici_mem_atTop B, fun z hz ↦ ?_⟩
  change B ≤ ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖ at hz
  have hsq_sum : (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 ≤
      3 * (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2.1‖), sq_nonneg (‖z.1‖ - ‖z.2.2‖),
      sq_nonneg (‖z.2.1‖ - ‖z.2.2‖)]
  have hB2 : 6 * max (μ + 1) 0 / α ≤ (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 := by
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hB_nn hz 2
    change B ^ 2 ≤ (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have hreg_ge : (α / 6) * (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 ≤
      quadraticReg αP αD αQ z.1 z.2.1 z.2.2 := by
    rw [quadraticReg_def]
    have hαP : α ≤ αP := min_le_left _ _
    have hαD : α ≤ αD := (min_le_right _ _).trans (min_le_left _ _)
    have hαQ : α ≤ αQ := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [norm_nonneg z.1, norm_nonneg z.2.1, norm_nonneg z.2.2,
      sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2‖]
  have hgt : μ < quadraticReg αP αD αQ z.1 z.2.1 z.2.2 := by
    have h1 : max (μ + 1) 0 ≤ (α / 6) * (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ α / 6)
      have hα_ne : α ≠ 0 := hα.ne'
      calc max (μ + 1) 0 = (α / 6) * (6 * max (μ + 1) 0 / α) := by field_simp
        _ ≤ (α / 6) * (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 := this
    linarith [le_max_left (μ + 1) 0]
  exact hμ (EReal.coe_lt_coe_iff.mpr hgt)

end CoerciveRegularization

end CoreDefinitions

end Papers.arxiv_2409_06321
