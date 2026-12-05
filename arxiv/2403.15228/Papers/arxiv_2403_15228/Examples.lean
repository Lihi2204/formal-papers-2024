module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Sheng Gao, Hao Zhang,
   Carsten W. Scherer, Christian Ebenbauer, "On moment relaxations for linear state feedback
   controller synthesis with non-convex quadratic costs and constraints", arXiv:2403.15228,
   https://arxiv.org/abs/2403.15228. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15228.Defs
public import Papers.arxiv_2403_15228.TimeVarying
public import Papers.arxiv_2403_15228.TimeInvariant
public import Papers.arxiv_2403_15228.Duality
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Sections 6–7 Formulations and Joint Non-Vacuity Witnesses

This file formalizes the mathematical formulations from Sections 6 and 7 of `arXiv:2403.15228`
together with concrete, non-degenerate joint non-vacuity witnesses for Theorem 3.1, Lemma 4.1,
and Lemma 5.1:

* Section 6 (`eq:exampleProblem`, `main.tex:803-835`): explicit symmetric quadratic cost and
  non-convex obstacle-avoidance constraint matrices embedding the planar integrator problem into
  the general LTV framework `eq:timeVaryingProblem`, plus the exact Dirac initial-moment matrix.
* Section 7 (`eq:excitationConstraint`, `main.tex:923-926`): Schur-complement LMI convexification
  of the persistence-of-excitation constraint `𝔼[u uᵀ] - 𝔼[u xᵀ] (𝔼[x xᵀ])⁻¹ 𝔼[x uᵀ] ⪰ α I`.
* Non-degenerate joint non-vacuity witnesses on `Fin 2` / `Fin 1` confirming that the hypotheses
  of Theorem 3.1, Lemma 4.1, and Lemma 5.1 are jointly inhabited on genuine intended-domain data.
-/

namespace Papers.arxiv_2403_15228

open Matrix MeasureTheory ProbabilityTheory Filter Topology

public section

variable {n m : Type*}

/-! ### Section 6: Non-convex obstacle avoidance quadratic formulation (`eq:exampleProblem`) -/

/-- Stage cost matrix `R_t` encoding `‖x‖² + ‖u‖²` on augmented vectors `(1, x, u)`
(`main.tex:810`). -/
def obstacleStageCostMatrix [DecidableEq n] [DecidableEq m] :
    Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (1 : Matrix n n ℝ)) 0 0
    (1 : Matrix m m ℝ)

theorem obstacleStageCostMatrix_def [DecidableEq n] [DecidableEq m] :
    (obstacleStageCostMatrix : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) =
      Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (1 : Matrix n n ℝ)) 0 0
        (1 : Matrix m m ℝ) := by rfl

theorem obstacleStageCostMatrix_isSymm [DecidableEq n] [DecidableEq m] :
    (obstacleStageCostMatrix : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ).IsSymm := by
  ext a b
  cases a with
  | inl a1 =>
    cases a1 <;> cases b with
    | inl b1 => cases b1 <;> simp [obstacleStageCostMatrix_def, Matrix.one_apply, eq_comm]
    | inr b2 => simp [obstacleStageCostMatrix_def]
  | inr a2 =>
    cases b with
    | inl b1 => cases b1 <;> simp [obstacleStageCostMatrix_def]
    | inr b2 => simp [obstacleStageCostMatrix_def, Matrix.one_apply, eq_comm]

theorem augStateInput_obstacleStageCost [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (x : n → ℝ) (u : m → ℝ) :
    augStateInput x u ⬝ᵥ (obstacleStageCostMatrix *ᵥ augStateInput x u) =
      (∑ i : n, x i ^ 2) + ∑ j : m, u j ^ 2 := by
  simp [obstacleStageCostMatrix_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Matrix.one_apply, sq]

/-- Terminal cost matrix `R_N` encoding `100 ‖x‖²` on augmented vectors `(1, x, u)`
(`main.tex:810`). -/
def obstacleTerminalCostMatrix [DecidableEq n] :
    Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 ((100 : ℝ) • (1 : Matrix n n ℝ))) 0 0 0

theorem obstacleTerminalCostMatrix_def [DecidableEq n] :
    (obstacleTerminalCostMatrix : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) =
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 ((100 : ℝ) • (1 : Matrix n n ℝ)))
        0 0 0 := by rfl

theorem augStateInput_obstacleTerminalCost [Fintype n] [Fintype m] [DecidableEq n]
    (x : n → ℝ) (u : m → ℝ) :
    augStateInput x u ⬝ᵥ (obstacleTerminalCostMatrix *ᵥ augStateInput x u) =
      100 * ∑ i : n, x i ^ 2 := by
  simp only [obstacleTerminalCostMatrix_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    augStateInput_inl, augStateInput_inr, augState_inl, augState_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    mul_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Input-energy constraint matrix `H^{in}` encoding `‖u‖² ≤ bound`
(`main.tex:812`, `bound = 0.1`). -/
def obstacleInputConstraintMatrix [DecidableEq m] (bound : ℝ) :
    Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => -bound) 0 0 (0 : Matrix n n ℝ)) 0 0
    (1 : Matrix m m ℝ)

theorem obstacleInputConstraintMatrix_def [DecidableEq m] (bound : ℝ) :
    (obstacleInputConstraintMatrix bound : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => -bound) 0 0 (0 : Matrix n n ℝ)) 0 0
        (1 : Matrix m m ℝ) := by rfl

theorem obstacleInputConstraintMatrix_isSymm [DecidableEq m] (bound : ℝ) :
    (obstacleInputConstraintMatrix bound : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ).IsSymm := by
  ext a b
  cases a with
  | inl a1 =>
    cases a1 <;> cases b with
    | inl b1 => cases b1 <;> simp [obstacleInputConstraintMatrix_def]
    | inr b2 => simp [obstacleInputConstraintMatrix_def]
  | inr a2 =>
    cases b with
    | inl b1 => cases b1 <;> simp [obstacleInputConstraintMatrix_def]
    | inr b2 => simp [obstacleInputConstraintMatrix_def, Matrix.one_apply, eq_comm]

theorem augStateInput_obstacleInputConstraint_le_zero_iff [Fintype n] [Fintype m] [DecidableEq m]
    (bound : ℝ) (x : n → ℝ) (u : m → ℝ) :
    augStateInput x u ⬝ᵥ (obstacleInputConstraintMatrix bound *ᵥ augStateInput x u) ≤ 0 ↔
      ∑ j : m, u j ^ 2 ≤ bound := by
  have hval :
      augStateInput x u ⬝ᵥ (obstacleInputConstraintMatrix bound *ᵥ augStateInput x u) =
        (∑ j : m, u j ^ 2) - bound := by
    simp only [obstacleInputConstraintMatrix_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      augStateInput_inl, augStateInput_inr, augState_inl, augState_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.one_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.univ_unique, Finset.sum_singleton]
    have hsq : ∑ j : m, u j * u j = ∑ j : m, u j ^ 2 :=
      Finset.sum_congr rfl fun j _ => (sq (u j)).symm
    rw [hsq]; ring
  rw [hval, sub_nonpos]

/-- Non-convex obstacle avoidance matrix `H_i^{obs}` encoding `‖x - xhat‖² ≥ radius²`, i.e.,
`radius² - ‖x - xhat‖² ≤ 0` (`main.tex:813`). -/
def obstacleAvoidanceMatrix [Fintype n] [DecidableEq n] (xhat : n → ℝ) (radius : ℝ) :
    Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.of fun (_ _ : Unit) => radius ^ 2 - ∑ i : n, xhat i ^ 2)
      (Matrix.of fun (_ : Unit) (j : n) => xhat j)
      (Matrix.of fun (i : n) (_ : Unit) => xhat i)
      (-(1 : Matrix n n ℝ)))
    0 0 0

theorem obstacleAvoidanceMatrix_def [Fintype n] [DecidableEq n] (xhat : n → ℝ) (radius : ℝ) :
    (obstacleAvoidanceMatrix xhat radius : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.of fun (_ _ : Unit) => radius ^ 2 - ∑ i : n, xhat i ^ 2)
          (Matrix.of fun (_ : Unit) (j : n) => xhat j)
          (Matrix.of fun (i : n) (_ : Unit) => xhat i)
          (-(1 : Matrix n n ℝ)))
        0 0 0 := by rfl

theorem obstacleAvoidanceMatrix_isSymm [Fintype n] [DecidableEq n] (xhat : n → ℝ) (radius : ℝ) :
    (obstacleAvoidanceMatrix xhat radius :
      Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ).IsSymm := by
  ext a b
  cases a with
  | inl a1 =>
    cases a1 <;> cases b with
    | inl b1 => cases b1 <;> simp [obstacleAvoidanceMatrix_def, Matrix.one_apply, eq_comm]
    | inr b2 => simp [obstacleAvoidanceMatrix_def]
  | inr a2 =>
    cases b with
    | inl b1 => cases b1 <;> simp [obstacleAvoidanceMatrix_def]
    | inr b2 => simp [obstacleAvoidanceMatrix_def]

/-- Exact quadratic identity for `obstacleAvoidanceMatrix`: the constraint `zᵀ H_i z ≤ 0`
is equivalent to the non-convex Euclidean distance lower bound `‖x - xhat‖² ≥ radius²`. -/
theorem augStateInput_obstacleAvoidance_le_zero_iff [Fintype n] [Fintype m] [DecidableEq n]
    (xhat : n → ℝ) (radius : ℝ) (x : n → ℝ) (u : m → ℝ) :
    augStateInput x u ⬝ᵥ
        ((obstacleAvoidanceMatrix xhat radius :
          Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) *ᵥ augStateInput x u) ≤ 0 ↔
      radius ^ 2 ≤ ∑ i : n, (x i - xhat i) ^ 2 := by
  have hval :
      augStateInput x u ⬝ᵥ
          ((obstacleAvoidanceMatrix xhat radius :
            Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) *ᵥ augStateInput x u) =
        radius ^ 2 - ∑ i : n, (x i - xhat i) ^ 2 := by
    simp only [obstacleAvoidanceMatrix_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      augStateInput_inl, augStateInput_inr, augState_inl, augState_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.neg_apply,
      Matrix.one_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.univ_unique, Finset.sum_singleton, one_mul, mul_one, neg_mul, ite_mul,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcomm : ∑ i : n, xhat i * x i = ∑ i : n, x i * xhat i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h1 :
        ∑ i : n, x i * (xhat i + -x i) = (∑ i : n, x i * xhat i) - ∑ i : n, x i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 :
        ∑ i : n, (x i - xhat i) ^ 2 =
          (∑ i : n, x i ^ 2) - 2 * (∑ i : n, x i * xhat i) + ∑ i : n, xhat i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcomm, h1, h2]
    ring
  rw [hval, sub_nonpos]

/-- The obstacle avoidance constraint matrix is never positive semidefinite when `Nonempty n`
(confirming genuine non-convexity of `eq:exObstacles`). -/
theorem obstacleAvoidanceMatrix_not_posSemidef [Fintype n] [Finite m] [DecidableEq n]
    [Nonempty n] (xhat : n → ℝ) (radius : ℝ) :
    ¬ (obstacleAvoidanceMatrix xhat radius :
        Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ).PosSemidef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  intro hpsd
  obtain ⟨i0⟩ := ‹Nonempty n›
  let v : (Unit ⊕ n) ⊕ m → ℝ := fun a => if a = Sum.inl (Sum.inr i0) then 1 else 0
  have hnonneg : 0 ≤ star v ⬝ᵥ
      ((obstacleAvoidanceMatrix xhat radius :
        Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hcalc : star v ⬝ᵥ
      ((obstacleAvoidanceMatrix xhat radius :
        Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) *ᵥ v) = -1 := by
    simp [v, obstacleAvoidanceMatrix_def, dotProduct, Matrix.mulVec]
  linarith

/-- Moment matrix of a Dirac initial distribution `δ_{xbar}` (`main.tex:818-831`). -/
theorem augStateMoment_dirac (xbar : n → ℝ) :
    augStateMoment (Measure.dirac xbar) id =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
        (Matrix.of fun (_ : Unit) (j : n) => xbar j)
        (Matrix.of fun (i : n) (_ : Unit) => xbar i)
        (Matrix.vecMulVec xbar xbar) := by
  ext a b
  cases a with
  | inl u =>
    cases b with
    | inl v => cases u; cases v; simp
    | inr j =>
      simpa using integral_dirac' (f := fun ω : n → ℝ => ω j) xbar
        (measurable_pi_apply j).stronglyMeasurable
  | inr i =>
    cases b with
    | inl v =>
      simpa using integral_dirac' (f := fun ω : n → ℝ => ω i) xbar
        (measurable_pi_apply i).stronglyMeasurable
    | inr j =>
      simpa [Matrix.vecMulVec_apply] using
        integral_dirac' (f := fun ω : n → ℝ => ω i * ω j) xbar
          ((measurable_pi_apply i).mul (measurable_pi_apply j)).stronglyMeasurable

/-! ### Section 7: Schur-complement convexification of the excitation constraint
(`main.tex:923-926`) -/

/-- Schur-complement LMI convexification of `eq:excitationConstraint` (`main.tex:923-926`):
for positive definite state second-moment block `S22 ≻ 0` and any excitation threshold `α ∈ ℝ`,
`S33 - S32 * S22⁻¹ * S23 ⪰ α I` holds if and only if the block matrix
`[[S22, S23], [S32, S33 - α I]]` is positive semidefinite (linear in the moment matrix `S`). -/
theorem excitationConstraint_iff_lmi [Fintype n] [Finite m] [DecidableEq n] [DecidableEq m]
    {S : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ} (hS : S.IsSymm)
    (h22 : S.toBlocks₁₁.toBlocks₂₂.PosDef) (α : ℝ) :
    let S22 : Matrix n n ℝ := S.toBlocks₁₁.toBlocks₂₂
    let S23 : Matrix n m ℝ := Matrix.of fun i j => S (Sum.inl (Sum.inr i)) (Sum.inr j)
    let S32 : Matrix m n ℝ := Matrix.of fun j i => S (Sum.inr j) (Sum.inl (Sum.inr i))
    let S33 : Matrix m m ℝ := S.toBlocks₂₂
    (S33 - S32 * S22⁻¹ * S23 - α • (1 : Matrix m m ℝ)).PosSemidef ↔
      (Matrix.fromBlocks S22 S23 S32 (S33 - α • (1 : Matrix m m ℝ))).PosSemidef := by
  have : Fintype m := Fintype.ofFinite m
  dsimp only
  set S22 : Matrix n n ℝ := S.toBlocks₁₁.toBlocks₂₂
  set S23 : Matrix n m ℝ := Matrix.of fun i j => S (Sum.inl (Sum.inr i)) (Sum.inr j)
  set S32 : Matrix m n ℝ := Matrix.of fun j i => S (Sum.inr j) (Sum.inl (Sum.inr i))
  set S33 : Matrix m m ℝ := S.toBlocks₂₂
  have hS32_eq : S32 = S23ᵀ := by
    ext j i
    change S (Sum.inr j) (Sum.inl (Sum.inr i)) = S (Sum.inl (Sum.inr i)) (Sum.inr j)
    exact (congr_fun (congr_fun hS (Sum.inr j)) (Sum.inl (Sum.inr i))).symm
  have hS23_eq : S23 = S32ᵀ := by rw [hS32_eq, Matrix.transpose_transpose]
  have hS22_symm : S22.IsSymm := h22.isHermitian
  have hS22_det : IsUnit S22.det := (Matrix.isUnit_iff_isUnit_det S22).mp h22.isUnit
  have hS22_inv_symm : S22⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS22_symm]
  have hS22_mul_inv : S22 * S22⁻¹ = 1 := Matrix.mul_nonsing_inv S22 hS22_det
  have hS22_inv_mul : S22⁻¹ * S22 = 1 := Matrix.nonsing_inv_mul S22 hS22_det
  let L : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks (1 : Matrix n n ℝ) 0 (-S32 * S22⁻¹) (1 : Matrix m m ℝ)
  let R : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks (1 : Matrix n n ℝ) 0 (S32 * S22⁻¹) (1 : Matrix m m ℝ)
  have hRL : R * L = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  let Bmat : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks S22 S23 S32 (S33 - α • (1 : Matrix m m ℝ))
  let Dmat : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks S22 0 0 (S33 - S32 * S22⁻¹ * S23 - α • (1 : Matrix m m ℝ))
  have hLT : Lᵀ = Matrix.fromBlocks (1 : Matrix n n ℝ) (-S22⁻¹ * S23) 0 (1 : Matrix m m ℝ) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_mul, hS22_inv_symm, Matrix.transpose_neg, ← hS23_eq,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_one]
  have hcong : L * Bmat * Lᵀ = Dmat := by
    rw [hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h12 : S22 * (-S22⁻¹ * S23) + S23 = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hS22_mul_inv, Matrix.one_mul,
        neg_add_cancel]
    have h21 : -S32 * S22⁻¹ * S22 + S32 = 0 := by
      rw [Matrix.mul_assoc, hS22_inv_mul, Matrix.mul_one, neg_add_cancel]
    have h22' : (0 : Matrix m n ℝ) * (-S22⁻¹ * S23) +
        (-S32 * S22⁻¹ * S23 + (S33 - α • (1 : Matrix m m ℝ))) =
        S33 - S32 * S22⁻¹ * S23 - α • (1 : Matrix m m ℝ) := by
      rw [Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.neg_mul]
      abel
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [h12, h21, h22']
  have hBmat : Bmat = R * Dmat * Rᵀ := by
    calc
      Bmat = (R * L) * Bmat * (R * L)ᵀ := by
            rw [hRL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = R * (L * Bmat * Lᵀ) * Rᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R * Dmat * Rᵀ := by rw [hcong]
  change (S33 - S32 * S22⁻¹ * S23 - α • (1 : Matrix m m ℝ)).PosSemidef ↔ Bmat.PosSemidef
  constructor
  · intro hschur
    have hD : Dmat.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext a b
        cases a <;> cases b
        · exact congr_fun (congr_fun hS22_symm _) _
        · simp [Dmat]
        · simp [Dmat]
        · exact congr_fun (congr_fun hschur.isHermitian _) _
      · have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h22.posSemidef).2 (v ∘ Sum.inl)
        have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hschur).2 (v ∘ Sum.inr)
        have hsplit : star v ⬝ᵥ (Dmat *ᵥ v) =
            star (v ∘ Sum.inl) ⬝ᵥ (S22 *ᵥ (v ∘ Sum.inl)) +
              star (v ∘ Sum.inr) ⬝ᵥ ((S33 - S32 * S22⁻¹ * S23 - α • 1) *ᵥ (v ∘ Sum.inr)) := by
          simp [Dmat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        rw [hsplit]
        exact add_nonneg h1 h2
    rw [hBmat]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same R
  · intro hB
    have hD : Dmat.PosSemidef := by
      rw [← hcong]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same L
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hD ⊢
    refine ⟨?_, fun w => ?_⟩
    · ext i j
      exact congr_fun (congr_fun hD.1 (Sum.inr i)) (Sum.inr j)
    · have hw := hD.2 (Sum.elim 0 w)
      simpa [Dmat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using hw

/-! ### Joint non-vacuity witnesses for Theorem 3.1, Lemma 4.1, and Lemma 5.1 -/

/-- Non-degenerate joint non-vacuity witness for Lemma 4.1 (`lem:sigmaConvergence`) and
Theorem 3.1 (`thm:controllerParametrization`) on `n = Fin 2`, `m = Fin 1`:
non-zero affine drift `f ≠ 0`, non-diagonal open-loop `A` stabilized by `K2`, positive definite
noise `Sw ≻ 0`, stochastic randomization `Sv ≻ 0`, and stationary PSD moment matrix `S` with
`σ¹¹ = 1` and `F̃(S, S, Sw) = 0`. -/
theorem lemma41_nonvacuity_witness :
    ∃ (f : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Sw : Matrix (Fin 2) (Fin 2) ℝ) (k1 : Fin 1 → ℝ) (K2 : Matrix (Fin 1) (Fin 2) ℝ)
      (Sv : Matrix (Fin 1) (Fin 1) ℝ)
      (S : Matrix ((Unit ⊕ Fin 2) ⊕ Fin 1) ((Unit ⊕ Fin 2) ⊕ Fin 1) ℝ),
      f ≠ 0 ∧ Sv ≠ 0 ∧ Sw.PosDef ∧ S.PosSemidef ∧
        S.toBlocks₁₁ (Sum.inl ()) (Sum.inl ()) = 1 ∧
        IsControllerParams S k1 K2 Sv ∧
        momentOperator f A B S S Sw = 0 ∧
        (A + B * K2).IsSchurStable := by
  let f : Fin 2 → ℝ := ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 0, 1]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let k1 : Fin 1 → ℝ := ![0]
  let K2 : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1 / 2]
  let Sv : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let μ : Fin 2 → ℝ := ![2, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, 0; 0, 8 / 3]
  let S22 : Matrix (Fin 2) (Fin 2) ℝ := !![16 / 3, 0; 0, 8 / 3]
  let Sw : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 6, -1 / 3; -1 / 3, 1]
  let Sbar : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
      (Matrix.of fun (_ : Unit) (j : Fin 2) => μ j)
      (Matrix.of fun (i : Fin 2) (_ : Unit) => μ i)
      S22
  let K : Matrix (Fin 1) (Unit ⊕ Fin 2) ℝ := gainMatrix k1 K2
  let S : Matrix ((Unit ⊕ Fin 2) ⊕ Fin 1) ((Unit ⊕ Fin 2) ⊕ Fin 1) ℝ :=
    Matrix.fromRows (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) K * Sbar *
      (Matrix.fromRows (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) K)ᵀ +
    Matrix.fromBlocks (0 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) 0 0 Sv
  have hf_ne : f ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [f] at this
  have hSv_ne : Sv ≠ 0 := by
    intro h
    have := congr_fun (congr_fun h 0) 0
    simp [Sv] at this
  have hSv_psd : Sv.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v => ?_⟩
    simp only [Sv, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.star_apply, star_trivial, one_mul]
    exact mul_self_nonneg (v 0)
  have hSw_pd : Sw.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Sw], fun v hv => ?_⟩
    simp only [Sw, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_trivial]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · have h0sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
    · have h1sq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]
  have hC_psd : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [C], fun v => ?_⟩
    simp only [C, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_trivial]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hSbar_psd : Sbar.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      cases a with
      | inl u => cases b with | inl u' => cases u; cases u'; rfl | inr j => simp [Sbar]
      | inr i => cases b with
        | inl u' => simp [Sbar]
        | inr j => fin_cases i <;> fin_cases j <;> simp [Sbar, S22]
    · have hC_v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (v ∘ Sum.inr)
      have hexp :
          star v ⬝ᵥ (Sbar *ᵥ v) =
            (v (Sum.inl ()) + μ ⬝ᵥ (v ∘ Sum.inr)) ^ 2 +
              star (v ∘ Sum.inr) ⬝ᵥ (C *ᵥ (v ∘ Sum.inr)) := by
        simp only [Sbar, S22, C, μ, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.star_apply, star_trivial, Function.comp, ↓reduceIte]
        ring
      rw [hexp]
      linarith [sq_nonneg (v (Sum.inl ()) + μ ⬝ᵥ (v ∘ Sum.inr))]
  have hS_psd : S.PosSemidef := by
    have h1 :
        (Matrix.fromRows (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) K * Sbar *
          (Matrix.fromRows (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) K)ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSbar_psd.mul_mul_conjTranspose_same
          (Matrix.fromRows (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) K)
    have h2 :
        (Matrix.fromBlocks (0 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ) 0 0 Sv).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; cases a <;> cases b <;> simp [Sv], fun v => ?_⟩
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSv_psd).2 (v ∘ Sum.inr)
      simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using hv
    exact h1.add h2
  have hS11 : S.toBlocks₁₁ = Sbar := by
    ext a b
    simp [S, Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.one_apply]
  have h11 : S.toBlocks₁₁ (Sum.inl ()) (Sum.inl ()) = 1 := by
    rw [hS11]; rfl
  have hK : IsControllerParams S k1 K2 Sv := by
    rw [isControllerParams_iff]
    have hSbar_symm : Sbar.IsSymm := hSbar_psd.isHermitian
    have h21 : S.toBlocks₂₁ = K * Sbar := by
      ext j a
      simp [S, Matrix.toBlocks₂₁, Matrix.mul_apply, Matrix.one_apply]
    have h22 : S.toBlocks₂₂ = K * Sbar * Kᵀ + Sv := by
      ext i j
      simp [S, Matrix.toBlocks₂₂, Matrix.mul_apply]
    refine ⟨by rw [hS11, h21], ?_, hSv_psd⟩
    rw [h22, h21, Matrix.transpose_mul, hSbar_symm, Matrix.mul_assoc]
    abel
  have hS_symm : S.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian
  have hBSvB : B * Sv * Bᵀ = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Sv, Matrix.mul_apply, Fin.sum_univ_one]
  have hF : momentOperator f A B S S Sw = 0 := by
    rw [momentOperator_eq_closedLoop f A B hS_symm S Sw hK, hS11, hBSvB]
    ext a b
    cases a with
    | inl u =>
      cases u
      cases b with
      | inl v => cases v; simp [Sbar, Matrix.mul_apply, Fintype.sum_sum_type]
      | inr j =>
        fin_cases j <;>
          norm_num [Sbar, S22, f, A, B, k1, K2, μ, Sw, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, dotProduct]
    | inr i =>
      cases b with
      | inl v =>
        cases v
        fin_cases i <;>
          norm_num [Sbar, S22, f, A, B, k1, K2, μ, Sw, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, dotProduct]
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          norm_num [Sbar, S22, f, A, B, k1, K2, μ, Sw, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, dotProduct]
  have hstab : (A + B * K2).IsSchurStable :=
    closedLoop_isSchurStable_of_momentOperator_eq_zero f A B hS_psd h11 hF hSw_pd hK
  exact ⟨f, A, B, Sw, k1, K2, Sv, S, hf_ne, hSv_ne, hSw_pd, hS_psd, h11, hK, hF, hstab⟩

/-- Non-degenerate joint non-vacuity witness for Lemma 5.1 (`lem:dualizationLemma`):
an indefinite real symmetric nonsingular `4 × 4` block matrix `M` (`Fin 2 ⊕ Fin 2`) and
non-zero `W ≠ 0` satisfying both the primal and dual matrix inequalities. -/
theorem lemma51_nonvacuity_witness :
    ∃ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      M.IsSymm ∧ IsUnit M ∧ ¬ M.PosSemidef ∧ ¬ (-M).PosSemidef ∧ W ≠ 0 ∧
      (-((Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) W)ᵀ * M *
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) W)).PosSemidef ∧
      ((Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * M *
          Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      ((Matrix.fromRows Wᵀ (-1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * M⁻¹ *
          Matrix.fromRows Wᵀ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      (-((Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * M⁻¹ *
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (0 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 0, 1 / 2]
  have hM_symm : M.IsSymm := by
    ext a b; cases a <;> cases b <;> simp [M, Matrix.one_apply, eq_comm]
  have hMM : M * M = 1 := by
    ext a b
    cases a <;> cases b <;> simp [M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hM_unit : IsUnit M := isUnit_iff_exists.mpr ⟨M, hMM, hMM⟩
  have hM_not_psd : ¬ M.PosSemidef := by
    intro h
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 (Sum.elim ![1, 0] 0)
    simp [M, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two] at h0
    norm_num at h0
  have hnegM_not_psd : ¬ (-M).PosSemidef := by
    intro h
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 (Sum.elim 0 ![1, 0])
    simp [M, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two] at h0
    norm_num at h0
  have hW_ne : W ≠ 0 := by
    intro h
    have := congr_fun (congr_fun h 0) 0
    simp [W] at this
  have hprimal1_eq :
      -((Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) W)ᵀ * M *
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) W) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) - Wᵀ * W := by
    ext i j
    simp only [M, Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, mul_zero,
      add_zero, zero_add]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hprimal1 :
      (-((Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) W)ᵀ * M *
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) W)).PosSemidef := by
    rw [hprimal1_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · simp only [W, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_trivial, ↓reduceIte]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h01, h10, ↓reduceIte]
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hprimal2 :
      ((Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * M *
          Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    have heq :
        (Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * M *
            Matrix.fromRows (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [heq]
    exact Matrix.PosDef.one
  have hdual := (dualizationLemma hM_symm hM_unit W).mp ⟨hprimal1, hprimal2⟩
  exact ⟨M, W, hM_symm, hM_unit, hM_not_psd, hnegM_not_psd, hW_ne, hprimal1, hprimal2,
    hdual.1, hdual.2⟩

end

end Papers.arxiv_2403_15228
