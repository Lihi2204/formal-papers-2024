module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli, Anastasios Tsiamis, John
   Lygeros, "Data-Driven Distributionally Robust System Level Synthesis", arXiv:2405.18142 (v1),
   https://arxiv.org/abs/2405.18142. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Optimization.Control.SystemLevelSynthesis
public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Definitions and System Level Synthesis Foundations (`arXiv:2405.18142v1`, Sections I.B and II)

This module formalizes the batch LTI dynamics, causal linear state-feedback policies, System Level
Synthesis (SLS) closed-loop response parameterization, closed-loop resolvent under model mismatch,
1-Wasserstein distance and Conditional Value-at-Risk ($\mathrm{CVaR}_{1-\beta}$), Sample Average
Approximation (SAA), and the decision-dependent Distributionally Robust (DR) optimization problem
from Sections I.B and II (and the resolvent algebra at the start of Section III) of Micheli,
Tsiamis, and Lygeros (`arXiv:2405.18142v1`).

## Main declarations

- `Papers.arxiv_2405_18142.L1Space`, `Papers.arxiv_2405_18142.toL1`,
  `Papers.arxiv_2405_18142.l1OpNorm_mul_le`, `Papers.arxiv_2405_18142.norm_toL1_mulVec_le`:
  finite-dimensional $\ell_1$ vector carrier and induced matrix $\ell_1$ norm properties.
- `Papers.arxiv_2405_18142.StateIdx`, `Papers.arxiv_2405_18142.InputIdx`,
  `Papers.arxiv_2405_18142.TrajIdx`, `Papers.arxiv_2405_18142.NoiseIdx`:
  stacked finite-horizon index types over horizon $T$.
- `Papers.arxiv_2405_18142.stackDisturbance`, `Papers.arxiv_2405_18142.stackStateInput`,
  `Papers.arxiv_2405_18142.batchStateMatrix`, `Papers.arxiv_2405_18142.batchInputMatrix`,
  `Papers.arxiv_2405_18142.batchModelMatrix`, `Papers.arxiv_2405_18142.slsResponse`,
  `Papers.arxiv_2405_18142.ltiDynamics_iff_batch`:
  batch LTI dynamics (`eq:dynamics_matrix_form`) and SLS stacked response (`eq:phi_dynamics`).
- `Papers.arxiv_2405_18142.IsNominalSLSAchievable`,
  `Papers.arxiv_2405_18142.slsAchievable_iff_matrix_eq`,
  `Papers.arxiv_2405_18142.modelMismatchMatrix`, `Papers.arxiv_2405_18142.slsResolvent`,
  `Papers.arxiv_2405_18142.isUnit_one_add_slsPerturbation`,
  `Papers.arxiv_2405_18142.slsResolvent_mul_slsResponse_eq`,
  `Papers.arxiv_2405_18142.closedLoopTrajectory_eq_slsResolvent`:
  nominal SLS achievability (`eq:SLS_dynamics_constraint_nominal`), resolvent invertibility,
  Footnote 1 push-through identity, and exact closed-loop response under model mismatch
  (`eq:closed-loop_distribution_actual`).
- `Papers.arxiv_2405_18142.wassersteinDist1`, `Papers.arxiv_2405_18142.cvar1Sub`,
  `Papers.arxiv_2405_18142.liftedDisturbanceLaw`, `Papers.arxiv_2405_18142.closedLoopLaw`,
  `Papers.arxiv_2405_18142.reconstructedDisturbance`,
  `Papers.arxiv_2405_18142.nominalEmpiricalDisturbanceLaw`,
  `Papers.arxiv_2405_18142.predictedTrajectory`,
  `Papers.arxiv_2405_18142.predictiveEmpiricalLaw`,
  `Papers.arxiv_2405_18142.trueEmpiricalDisturbanceLaw`,
  `Papers.arxiv_2405_18142.empiricalClosedLoopLaw`,
  `Papers.arxiv_2405_18142.trueClosedLoopCost`, `Papers.arxiv_2405_18142.saaCost`,
  `Papers.arxiv_2405_18142.IsSAAFeasible`, `Papers.arxiv_2405_18142.drWorstCaseCost`,
  `Papers.arxiv_2405_18142.IsDRFeasible`:
  probabilistic, empirical, SAA, and DR optimal control objects from Sections I.B and II.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_18142

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

/-! ### 1. Finite-dimensional $\ell_1$ vector norm and induced matrix $\ell_1$ operator norm -/

/-- Canonical $\ell_1$-normed vector space $\mathbb{R}^\iota$ (`PiLp 1`). -/
abbrev L1Space (ι : Type*) : Type _ := PiLp 1 (fun _ : ι ↦ ℝ)

/-- Canonical linear bijection `ι → ℝ` to `L1Space ι`. -/
abbrev toL1 {ι : Type*} (v : ι → ℝ) : L1Space ι := WithLp.toLp 1 v

/-- Evaluation of the $\ell_1$ norm on `L1Space ι`. -/
theorem norm_toL1_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖toL1 v‖ = ∑ i : ι, |v i| := by
  rw [PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]

/-- Column absolute-sum bound for `Matrix.l1OpNorm`. -/
theorem sum_abs_col_le_l1OpNorm {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (j : c) :
    (∑ i : r, |M i j|) ≤ M.l1OpNorm := by
  rw [Matrix.l1OpNorm_def, Matrix.linftyOpNorm_def]
  have hs : (∑ i : r, |M i j|) = (((∑ i : r, ‖Mᵀ j i‖₊) : ℝ≥0) : ℝ) := by
    simp only [transpose_apply, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  rw [hs]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : c ↦ ∑ i : r, ‖Mᵀ k i‖₊)
    (Finset.mem_univ j))

/-- Least-upper-bound characterization of `Matrix.l1OpNorm`. -/
theorem l1OpNorm_le_iff {r c : Type*} [Fintype r] [Fintype c]
    {M : Matrix r c ℝ} {B : ℝ} (hB : 0 ≤ B) :
    M.l1OpNorm ≤ B ↔ ∀ j : c, (∑ i : r, |M i j|) ≤ B := by
  constructor
  · intro h j
    exact (sum_abs_col_le_l1OpNorm M j).trans h
  · intro h
    rw [Matrix.l1OpNorm_def, Matrix.linftyOpNorm_def]
    rw [← NNReal.coe_mk B hB, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro j _
    rw [← NNReal.coe_le_coe]
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using h j

/-- Submultiplicativity $\|A B\|_1 \le \|A\|_1 \|B\|_1$ of the induced $\ell_1$ matrix norm. -/
theorem l1OpNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).l1OpNorm ≤ A.l1OpNorm * B.l1OpNorm := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := l) (α := ℝ)
  let _ := Matrix.linftyOpNormedAddCommGroup (m := n) (n := m) (α := ℝ)
  let _ := Matrix.linftyOpNormedAddCommGroup (m := n) (n := l) (α := ℝ)
  rw [Matrix.l1OpNorm_def, transpose_mul, Matrix.linftyOpNorm_eq_norm,
    Matrix.l1OpNorm_def, Matrix.linftyOpNorm_eq_norm,
    Matrix.l1OpNorm_def, Matrix.linftyOpNorm_eq_norm, mul_comm]
  exact Matrix.linfty_opNorm_mul Bᵀ Aᵀ

/-- Matrix-vector $\ell_1$ operator bound $\|M v\|_1 \le \|M\|_1 \|v\|_1$. -/
theorem norm_toL1_mulVec_le {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (v : c → ℝ) :
    ‖toL1 (M *ᵥ v)‖ ≤ M.l1OpNorm * ‖toL1 v‖ := by
  rw [norm_toL1_eq_sum, norm_toL1_eq_sum]
  calc
    ∑ i : r, |(M *ᵥ v) i|
        = ∑ i : r, |∑ j : c, M i j * v j| := by simp only [mulVec, dotProduct]
    _ ≤ ∑ i : r, ∑ j : c, |M i j| * |v j| :=
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ abs_mul (M i j) (v j))
    _ = ∑ j : c, (∑ i : r, |M i j|) * |v j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul Finset.univ _ |v j|).symm
    _ ≤ ∑ j : c, M.l1OpNorm * |v j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (sum_abs_col_le_l1OpNorm M j) (abs_nonneg (v j))
    _ = M.l1OpNorm * ∑ j : c, |v j| := (Finset.mul_sum Finset.univ _ _).symm

/-- Continuous linear map induced on `L1Space` by matrix multiplication `M *ᵥ ·`. -/
def matrixToL1CLM {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℝ) :
    L1Space c →L[ℝ] L1Space r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toL1 (M *ᵥ WithLp.ofLp v)
      map_add' := fun u v ↦ by
        ext i
        simp [mulVec_add]
      map_smul' := fun a v ↦ by
        ext i
        simp [mulVec_smul] }

/-- Pointwise evaluation of `matrixToL1CLM`. -/
@[simp]
theorem matrixToL1CLM_apply {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (v : c → ℝ) :
    matrixToL1CLM M (toL1 v) = toL1 (M *ᵥ v) := by
  rfl

/-! ### 2. Stacked finite-horizon indices, batch LTI dynamics, and SLS parameterization -/

/-- Stacked state index type `Fin (T + 1) × Fin n` representing $\mathbf{x} = x_{0:T}$. -/
abbrev StateIdx (T n : ℕ) : Type := Fin (T + 1) × Fin n

/-- Stacked control-input index type `Fin (T + 1) × Fin m` representing $\mathbf{u} = u_{0:T}$. -/
abbrev InputIdx (T m : ℕ) : Type := Fin (T + 1) × Fin m

/-- Stacked state-input trajectory index type representing
$\mathbf{y} = [\mathbf{x}^\top, \mathbf{u}^\top]^\top$. -/
abbrev TrajIdx (T n m : ℕ) : Type := StateIdx T n ⊕ InputIdx T m

/-- Stacked process-disturbance index type `Fin T × Fin n` representing $w_{0:T-1}$. -/
abbrev NoiseIdx (T n : ℕ) : Type := Fin T × Fin n

/-- Stacked disturbance vector $\mathbf{w} = [x_0^\top, w_{0:T-1}^\top]^\top$ on `StateIdx T n`
(`sections/SLS_fomulation.tex`, lines 20–23). -/
def stackDisturbance {T n : ℕ} (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) : StateIdx T n → ℝ :=
  fun p ↦ Fin.cases x₀ w p.1 p.2

/-- Definitional unfolding of `stackDisturbance`. -/
theorem stackDisturbance_def {T n : ℕ} (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) :
    stackDisturbance x₀ w = fun p ↦ Fin.cases x₀ w p.1 p.2 := by
  rfl

/-- Evaluation of `stackDisturbance` at initial time `0`. -/
@[simp]
theorem stackDisturbance_zero {T n : ℕ} (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) (i : Fin n) :
    stackDisturbance x₀ w (0, i) = x₀ i := by
  rfl

/-- Evaluation of `stackDisturbance` at successor time `k.succ`. -/
@[simp]
theorem stackDisturbance_succ {T n : ℕ} (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ)
    (k : Fin T) (i : Fin n) :
    stackDisturbance x₀ w (k.succ, i) = w k i := by
  rfl

/-- `stackDisturbance` agrees with `Matrix.disturbanceInputLift T 1` applied to
`Sum.elim x₀ (stackVec w)`. -/
theorem stackDisturbance_eq_disturbanceInputLift {T n : ℕ}
    (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) :
    stackDisturbance x₀ w =
      Matrix.disturbanceInputLift T (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        Sum.elim x₀ (Matrix.stackVec w) := by
  ext ⟨t, i⟩
  refine Fin.cases ?_ ?_ t
  · simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · intro k
    simp only [stackDisturbance_succ, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.disturbanceInputLift_apply_inl, Matrix.disturbanceInputLift_apply_inr,
      Matrix.stackVec_def, Fin.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      zero_add, Fintype.sum_prod_type, ite_mul]
    rw [Finset.sum_eq_single k]
    · simp [Fin.val_succ, Matrix.one_apply]
    · intro τ _ hτ
      have hne : k.val ≠ τ.val := fun h ↦ hτ (Fin.ext h.symm)
      simp [Fin.val_succ, hne]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))

/-- Stacked state-input vector $\mathbf{y} = [\mathbf{x}^\top, \mathbf{u}^\top]^\top$ on
`TrajIdx T n m`. -/
def stackStateInput {T n m : ℕ}
    (x : Fin (T + 1) → Fin n → ℝ) (u : Fin (T + 1) → Fin m → ℝ) : TrajIdx T n m → ℝ :=
  Sum.elim (Matrix.stackVec x) (Matrix.stackVec u)

/-- Definitional unfolding of `stackStateInput`. -/
theorem stackStateInput_def {T n m : ℕ}
    (x : Fin (T + 1) → Fin n → ℝ) (u : Fin (T + 1) → Fin m → ℝ) :
    stackStateInput x u = Sum.elim (Matrix.stackVec x) (Matrix.stackVec u) := by
  rfl

/-- Left (`StateIdx`) component of `stackStateInput`. -/
@[simp]
theorem stackStateInput_inl {T n m : ℕ}
    (x : Fin (T + 1) → Fin n → ℝ) (u : Fin (T + 1) → Fin m → ℝ) (p : StateIdx T n) :
    stackStateInput x u (Sum.inl p) = Matrix.stackVec x p := by
  rfl

/-- Right (`InputIdx`) component of `stackStateInput`. -/
@[simp]
theorem stackStateInput_inr {T n m : ℕ}
    (x : Fin (T + 1) → Fin n → ℝ) (u : Fin (T + 1) → Fin m → ℝ) (q : InputIdx T m) :
    stackStateInput x u (Sum.inr q) = Matrix.stackVec u q := by
  rfl

/-- Batch state matrix $\mathcal{A} = \mathrm{blkdiag}(A, \dots, A)$ ($T + 1$ blocks). -/
abbrev batchStateMatrix (T : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (StateIdx T n) (StateIdx T n) ℝ :=
  Matrix.perfLiftMatrix T A

/-- Batch input matrix $\mathcal{B} = \mathrm{blkdiag}(B, \dots, B)$ ($T + 1$ blocks). -/
abbrev batchInputMatrix (T : ℕ) {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (StateIdx T n) (InputIdx T m) ℝ :=
  Matrix.perfLiftMatrix T B

/-- Combined batch dynamics matrix $\mathcal{M} = [\mathcal{A}\ \ \mathcal{B}]$
(`sections/SLS_fomulation.tex`, line 64). -/
def batchModelMatrix (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (StateIdx T n) (TrajIdx T n m) ℝ :=
  Matrix.fromCols (batchStateMatrix T A) (batchInputMatrix T B)

/-- Definitional unfolding of `batchModelMatrix`. -/
theorem batchModelMatrix_def (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    batchModelMatrix T A B = Matrix.fromCols (batchStateMatrix T A) (batchInputMatrix T B) := by
  rfl

/-- Stacked SLS closed-loop response matrix $\Phi = [\Phi_x^\top, \Phi_u^\top]^\top$
(`eq:phi_dynamics`, `sections/SLS_fomulation.tex`, lines 127–129). -/
def slsResponse {T n m : ℕ}
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    Matrix (TrajIdx T n m) (StateIdx T n) ℝ :=
  Matrix.fromRows Φ_x Φ_u

/-- Definitional unfolding of `slsResponse`. -/
theorem slsResponse_def {T n m : ℕ}
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    slsResponse Φ_x Φ_u = Matrix.fromRows Φ_x Φ_u := by
  rfl

/-- Action of `slsResponse Φ_x Φ_u` on a stacked disturbance vector. -/
@[simp]
theorem slsResponse_mulVec {T n m : ℕ}
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) (w : StateIdx T n → ℝ) :
    slsResponse Φ_x Φ_u *ᵥ w = Sum.elim (Φ_x *ᵥ w) (Φ_u *ᵥ w) := by
  ext p
  cases p <;> rfl

/-- Product of `batchModelMatrix T A B` with `slsResponse Φ_x Φ_u`. -/
@[simp]
theorem batchModelMatrix_mul_slsResponse {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    batchModelMatrix T A B * slsResponse Φ_x Φ_u =
      batchStateMatrix T A * Φ_x + batchInputMatrix T B * Φ_u := by
  rw [batchModelMatrix_def, slsResponse_def, Matrix.fromCols_mul_fromRows]

/-- Equivalence between the step-by-step discrete-time LTI recursion
$x_0 = x_{\mathrm{init}}$, $x_{k+1} = A x_k + B u_k + w_k$ and the batch equation
$\mathbf{x} = Z \mathcal{A} \mathbf{x} + Z \mathcal{B} \mathbf{u} + \mathbf{w}$
(`eq:dynamics_matrix_form`, `sections/SLS_fomulation.tex`, line 12). -/
theorem ltiDynamics_iff_batch {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (x : Fin (T + 1) → Fin n → ℝ)
    (u : Fin (T + 1) → Fin m → ℝ) (w : Fin T → Fin n → ℝ) :
    (x 0 = x₀ ∧ ∀ k : Fin T, x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k.castSucc + w k) ↔
      Matrix.stackVec x =
        Matrix.blockDownshift T (Fin n) ℝ *ᵥ (batchStateMatrix T A *ᵥ Matrix.stackVec x) +
          Matrix.blockDownshift T (Fin n) ℝ *ᵥ (batchInputMatrix T B *ᵥ Matrix.stackVec u) +
          stackDisturbance x₀ w := by
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  have h1 := Matrix.slsDynamics_iff_lifted A B (1 : Matrix (Fin n) (Fin n) ℝ) x u w
  simp only [one_mulVec] at h1
  constructor
  · rintro ⟨hx₀, hstep⟩
    have hlift := h1.mp hstep
    rw [← hx₀, stackDisturbance_eq_disturbanceInputLift]
    ext p
    have hp := congrFun hlift p
    simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, Pi.add_apply] at hp ⊢
    linarith
  · intro hbatch
    have hx₀ : x 0 = x₀ := by
      ext i
      have hi := congrFun hbatch (0, i)
      have hz1 : (Z *ᵥ (batchStateMatrix T A *ᵥ Matrix.stackVec x)) (0, i) = 0 := by
        simp [Z, mulVec, dotProduct]
      have hz2 : (Z *ᵥ (batchInputMatrix T B *ᵥ Matrix.stackVec u)) (0, i) = 0 := by
        simp [Z, mulVec, dotProduct]
      simp only [Pi.add_apply, stackDisturbance_zero] at hi
      have hxi : Matrix.stackVec x (0, i) = x 0 i := rfl
      rw [hxi, hz1, hz2] at hi
      linarith
    refine ⟨hx₀, h1.mpr ?_⟩
    rw [hx₀, ← stackDisturbance_eq_disturbanceInputLift]
    ext p
    have hp := congrFun hbatch p
    simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, Pi.add_apply] at hp ⊢
    linarith

/-- Nominal SLS achievability predicate (`eq:causality` and `eq:SLS_dynamics_constraint_nominal`,
`sections/SLS_fomulation.tex`, lines 131–159): causality of $(\Phi_x, \Phi_u)$ and
$[I - Z \hat{\mathcal{A}}, -Z \hat{\mathcal{B}}] \Phi = I$. -/
abbrev IsNominalSLSAchievable (T : ℕ) {n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) : Prop :=
  Matrix.IsSLSAchievable T A_hat B_hat Φ_x Φ_u

/-- Block-matrix form `[I - Z A_hat, -Z B_hat] Φ = I` of the SLS affine constraint
(`eq:SLS_dynamics_constraint` / `eq:SLS_dynamics_constraint_nominal`). -/
theorem slsAchievable_iff_matrix_eq {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    Matrix.IsSLSAchievable T A B Φ_x Φ_u ↔
      Φ_x.IsBlockLowerTriangular ∧ Φ_u.IsBlockLowerTriangular ∧
        Matrix.fromCols (1 - Matrix.blockDownshift T (Fin n) ℝ * batchStateMatrix T A)
          (-(Matrix.blockDownshift T (Fin n) ℝ * batchInputMatrix T B)) *
          slsResponse Φ_x Φ_u = 1 := by
  rw [Matrix.isSLSAchievable_iff, slsResponse_def, Matrix.fromCols_mul_fromRows,
    Matrix.neg_mul, ← sub_eq_add_neg]

/-! ### 3. Model mismatch matrix, closed-loop resolvent $R_\Phi$, and exact closed-loop map -/

/-- Batch model mismatch matrix
$\Delta\mathcal{M} = [\Delta\mathcal{A}\ \ \Delta\mathcal{B}] = \hat{\mathcal{M}} - \mathcal{M}$
(`eq:uncertainty_bounds_on_matrices`, `sections/SLS_fomulation.tex`, lines 96–104). -/
def modelMismatchMatrix (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (StateIdx T n) (TrajIdx T n m) ℝ :=
  batchModelMatrix T (A_hat - A) (B_hat - B)

/-- Definitional unfolding of `modelMismatchMatrix`. -/
theorem modelMismatchMatrix_def (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ) :
    modelMismatchMatrix T A B A_hat B_hat = batchModelMatrix T (A_hat - A) (B_hat - B) := by
  rfl

/-- `modelMismatchMatrix` equals `batchModelMatrix T A_hat B_hat - batchModelMatrix T A B`. -/
theorem modelMismatchMatrix_eq_sub (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ) :
    modelMismatchMatrix T A B A_hat B_hat =
      batchModelMatrix T A_hat B_hat - batchModelMatrix T A B := by
  ext r c
  cases c with
  | inl p =>
    simp only [modelMismatchMatrix, batchModelMatrix, Matrix.fromCols_apply_inl,
      batchStateMatrix, Matrix.perfLiftMatrix_apply, Matrix.sub_apply]
    split_ifs <;> ring
  | inr q =>
    simp only [modelMismatchMatrix, batchModelMatrix, Matrix.fromCols_apply_inr,
      batchInputMatrix, Matrix.perfLiftMatrix_apply, Matrix.sub_apply]
    split_ifs <;> ring

/-- Closed-loop resolvent $R_\Phi = (I + \Phi Z \Delta\mathcal{M})^{-1}$
(`eq:closed-loop_distribution_actual`, `sections/SLS_distribution_shift.tex`, line 12). -/
def slsResolvent (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    Matrix (TrajIdx T n m) (TrajIdx T n m) ℝ :=
  (1 + slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
    modelMismatchMatrix T A B A_hat B_hat)⁻¹

/-- Definitional unfolding of `slsResolvent`. -/
theorem slsResolvent_def (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    slsResolvent T A B A_hat B_hat Φ_x Φ_u =
      (1 + slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
        modelMismatchMatrix T A B A_hat B_hat)⁻¹ := by
  rfl

private lemma isBlockLowerTriangular_perfLift {T : ℕ} {a b : Type*}
    (D : Matrix a b ℝ) :
    (Matrix.perfLiftMatrix T D).IsBlockLowerTriangular := by
  intro t τ i j hlt
  rw [Matrix.perfLiftMatrix_apply]
  simp [hlt.ne]

/-- For block lower-triangular $(\Phi_x, \Phi_u)$, the inner perturbation matrix
$Z \Delta\mathcal{M} \Phi$ on `StateIdx T n` is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_innerPerturbation {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular) :
    (Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat *
      slsResponse Φ_x Φ_u).IsStrictBlockLowerTriangular := by
  have hZ : (Matrix.blockDownshift T (Fin n) ℝ).IsStrictBlockLowerTriangular :=
    Matrix.isStrictBlockLowerTriangular_blockDownshift T (Fin n) ℝ
  have hmul :
      Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat *
        slsResponse Φ_x Φ_u =
      Matrix.blockDownshift T (Fin n) ℝ *
        (batchStateMatrix T (A_hat - A) * Φ_x + batchInputMatrix T (B_hat - B) * Φ_u) := by
    rw [Matrix.mul_assoc, modelMismatchMatrix_def, batchModelMatrix_mul_slsResponse]
  rw [hmul]
  exact hZ.mul_left
    (((isBlockLowerTriangular_perfLift (A_hat - A)).mul hΦx).add
      ((isBlockLowerTriangular_perfLift (B_hat - B)).mul hΦu))

private lemma pow_succ_outerPerturbation {T n m : ℕ}
    (P : Matrix (TrajIdx T n m) (StateIdx T n) ℝ)
    (Q : Matrix (StateIdx T n) (TrajIdx T n m) ℝ) (k : ℕ) :
    (P * Q) ^ (k + 1) = P * (Q * P) ^ k * Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (P * Q) ^ (k + 2)
          = (P * Q) ^ (k + 1) * (P * Q) := pow_succ (P * Q) (k + 1)
      _ = (P * (Q * P) ^ k * Q) * (P * Q) := by rw [ih]
      _ = P * ((Q * P) ^ k * (Q * P)) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (Q * P) ^ (k + 1) * Q := by rw [← pow_succ (Q * P) k]

/-- By causality of $(\Phi_x, \Phi_u)$, the outer perturbation
$\tilde{\Delta} = \Phi Z \Delta\mathcal{M}$ is nilpotent ($\tilde{\Delta}^{T + 2} = 0$), so
$I + \Phi Z \Delta\mathcal{M}$ is always invertible
(`sections/SLS_distribution_shift.tex`, line 13). -/
theorem isUnit_one_add_slsPerturbation {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular) :
    IsUnit (1 + slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
      modelMismatchMatrix T A B A_hat B_hat) := by
  set P := slsResponse Φ_x Φ_u
  set Q := Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat
  have hQP_strict : (Q * P).IsStrictBlockLowerTriangular := by
    simpa only [Q, P, Matrix.mul_assoc] using
      isStrictBlockLowerTriangular_innerPerturbation A B A_hat B_hat hΦx hΦu
  have hQP_nil : (Q * P) ^ (T + 1) = 0 := hQP_strict.pow_eq_zero
  have hPQ_assoc : P * Matrix.blockDownshift T (Fin n) ℝ *
      modelMismatchMatrix T A B A_hat B_hat = P * Q := by
    simp only [Q, Matrix.mul_assoc]
  rw [hPQ_assoc]
  have hnil : IsNilpotent (-(P * Q)) := by
    refine ⟨T + 2, ?_⟩
    rw [neg_pow, pow_succ_outerPerturbation P Q (T + 1), hQP_nil, Matrix.mul_zero,
      Matrix.zero_mul, mul_zero]
  simpa [sub_neg_eq_add] using hnil.isUnit_one_sub

/-- Left-right inverse identities for `slsResolvent`:
$R_\Phi (I + \Phi Z \Delta\mathcal{M}) = I$ and $(I + \Phi Z \Delta\mathcal{M}) R_\Phi = I$. -/
theorem slsResolvent_mul_one_add {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular) :
    let Δtilde := slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
      modelMismatchMatrix T A B A_hat B_hat
    slsResolvent T A B A_hat B_hat Φ_x Φ_u * (1 + Δtilde) = 1 ∧
      (1 + Δtilde) * slsResolvent T A B A_hat B_hat Φ_x Φ_u = 1 := by
  dsimp only
  have hu := isUnit_one_add_slsPerturbation A B A_hat B_hat hΦx hΦu
  have hdet : IsUnit (1 + slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
      modelMismatchMatrix T A B A_hat B_hat).det :=
    (isUnit_iff_isUnit_det _).mp hu
  exact ⟨nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet⟩

/-- Algebraic identity $I - R_\Phi = R_\Phi \Phi Z \Delta\mathcal{M}$ used in Lemma 1
(`sections/appendix.tex`, line 17). -/
theorem one_sub_slsResolvent_eq {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular) :
    1 - slsResolvent T A B A_hat B_hat Φ_x Φ_u =
      slsResolvent T A B A_hat B_hat Φ_x Φ_u *
        (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
          modelMismatchMatrix T A B A_hat B_hat) := by
  have hR := (slsResolvent_mul_one_add A B A_hat B_hat hΦx hΦu).1
  rw [Matrix.mul_add, Matrix.mul_one] at hR
  exact sub_eq_of_eq_add' hR.symm

/-- Push-through identity $R_\Phi \Phi = \Phi (I + Z \Delta\mathcal{M} \Phi)^{-1}$
(`sections/SLS_distribution_shift.tex`, Footnote 1, line 10). -/
theorem slsResolvent_mul_slsResponse_eq {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular) :
    slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u =
      slsResponse Φ_x Φ_u *
        (1 + Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat *
          slsResponse Φ_x Φ_u)⁻¹ := by
  set Φ := slsResponse Φ_x Φ_u
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  have hinner_strict := isStrictBlockLowerTriangular_innerPerturbation A B A_hat B_hat hΦx hΦu
  have hu_inner : IsUnit (1 + Z * ΔM * Φ) := hinner_strict.isUnit_one_add
  have hdet_inner : IsUnit (1 + Z * ΔM * Φ).det := (isUnit_iff_isUnit_det _).mp hu_inner
  have hR := (slsResolvent_mul_one_add A B A_hat B_hat hΦx hΦu).1
  have hinter : (1 + Φ * Z * ΔM) * Φ = Φ * (1 + Z * ΔM * Φ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    slsResolvent T A B A_hat B_hat Φ_x Φ_u * Φ
        = slsResolvent T A B A_hat B_hat Φ_x Φ_u *
            (Φ * ((1 + Z * ΔM * Φ) * (1 + Z * ΔM * Φ)⁻¹)) := by
              rw [mul_nonsing_inv _ hdet_inner, Matrix.mul_one]
    _ = slsResolvent T A B A_hat B_hat Φ_x Φ_u *
          ((Φ * (1 + Z * ΔM * Φ)) * (1 + Z * ΔM * Φ)⁻¹) := by
            simp only [Matrix.mul_assoc]
    _ = (slsResolvent T A B A_hat B_hat Φ_x Φ_u * (1 + Φ * Z * ΔM)) *
          (Φ * (1 + Z * ΔM * Φ)⁻¹) := by
            rw [← hinter]
            simp only [Matrix.mul_assoc]
    _ = Φ * (1 + Z * ΔM * Φ)⁻¹ := by rw [hR, Matrix.one_mul]

/-- Exact closed-loop trajectory formula under model mismatch (`eq:closed-loop_distribution_actual`,
`sections/SLS_distribution_shift.tex`, lines 7–13): if $(\Phi_x, \Phi_u)$ satisfies nominal SLS
achievability for $(\hat{A}, \hat{B})$ and $\mathcal{K} = \Phi_u \Phi_x^{-1}$, then every
trajectory $(\mathbf{x}, \mathbf{u})$ of the true system $(A, B)$ under
$\mathbf{u} = \mathcal{K} \mathbf{x}$ satisfies $\mathbf{y} = R_\Phi \Phi \mathbf{w}$. -/
theorem closedLoopTrajectory_eq_slsResolvent {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦ : IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u)
    (x₀ : Fin n → ℝ) (x : Fin (T + 1) → Fin n → ℝ)
    (u : Fin (T + 1) → Fin m → ℝ) (w : Fin T → Fin n → ℝ)
    (hdyn : x 0 = x₀ ∧ ∀ k : Fin T, x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k.castSucc + w k)
    (hpol : Matrix.stackVec u = (Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) :
    stackStateInput x u =
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u) *ᵥ
        stackDisturbance x₀ w := by
  have hconv := Matrix.sls_feedback_of_achievable T A_hat B_hat (1 : Matrix (Fin n) (Fin n) ℝ) hΦ
  have huΦx : IsUnit Φ_x := hconv.1
  have hK_blt : (Φ_u * Φ_x⁻¹).IsBlockLowerTriangular := hconv.2.1
  have hdetΦx : IsUnit Φ_x.det := (isUnit_iff_isUnit_det _).mp huΦx
  set K := Φ_u * Φ_x⁻¹
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  set Φ := slsResponse Φ_x Φ_u
  have hdyn1 : ∀ t : Fin T,
      x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc +
        (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w t := by
    intro t
    simpa [one_mulVec] using hdyn.2 t
  have htrue := (Matrix.sls_achievable_of_feedback T A B (1 : Matrix (Fin n) (Fin n) ℝ) hK_blt).2
    x u w hdyn1 hpol
  rw [hdyn.1, ← stackDisturbance_eq_disturbanceInputLift] at htrue
  have hcl_factor :
      (1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K)) * Φ_x =
        1 + Z * ΔM * Φ := by
    have hKΦ : K * Φ_x = Φ_u := by
      simp only [K, Matrix.mul_assoc, nonsing_inv_mul _ hdetΦx, Matrix.mul_one]
    have hnom : (1 - Z * batchStateMatrix T A_hat) * Φ_x -
        Z * batchInputMatrix T B_hat * Φ_u = 1 := hΦ.2.2
    have hΔ : Z * ΔM * Φ =
        Z * batchStateMatrix T (A_hat - A) * Φ_x +
          Z * batchInputMatrix T (B_hat - B) * Φ_u := by
      change Z * modelMismatchMatrix T A B A_hat B_hat * slsResponse Φ_x Φ_u = _
      rw [Matrix.mul_assoc, modelMismatchMatrix_def, batchModelMatrix_mul_slsResponse,
        Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    have hsubA : batchStateMatrix T (A_hat - A) =
        batchStateMatrix T A_hat - batchStateMatrix T A := by
      ext p q
      simp only [batchStateMatrix, Matrix.perfLiftMatrix_apply, Matrix.sub_apply]
      split_ifs <;> ring
    have hsubB : batchInputMatrix T (B_hat - B) =
        batchInputMatrix T B_hat - batchInputMatrix T B := by
      ext p q
      simp only [batchInputMatrix, Matrix.perfLiftMatrix_apply, Matrix.sub_apply]
      split_ifs <;> ring
    calc
      (1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K)) * Φ_x
          = Φ_x - Z * batchStateMatrix T A * Φ_x -
              Z * batchInputMatrix T B * (K * Φ_x) := by
                rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul,
                  sub_add_eq_sub_sub]
                simp only [Matrix.mul_assoc]
      _ = Φ_x - Z * batchStateMatrix T A * Φ_x - Z * batchInputMatrix T B * Φ_u := by rw [hKΦ]
      _ = ((1 - Z * batchStateMatrix T A_hat) * Φ_x - Z * batchInputMatrix T B_hat * Φ_u) +
            (Z * batchStateMatrix T (A_hat - A) * Φ_x +
              Z * batchInputMatrix T (B_hat - B) * Φ_u) := by
              rw [hsubA, hsubB]
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
              abel
      _ = 1 + Z * ΔM * Φ := by rw [hnom, hΔ]
  have hinner_strict := isStrictBlockLowerTriangular_innerPerturbation A B A_hat B_hat hΦ.1 hΦ.2.1
  have hdet_inner : IsUnit (1 + Z * ΔM * Φ).det :=
    (isUnit_iff_isUnit_det _).mp hinner_strict.isUnit_one_add
  have hZ_strict : Z.IsStrictBlockLowerTriangular :=
    Matrix.isStrictBlockLowerTriangular_blockDownshift T (Fin n) ℝ
  have hcl_strict :
      (Z * (batchStateMatrix T A + batchInputMatrix T B * K)).IsStrictBlockLowerTriangular :=
    hZ_strict.mul_left
      ((isBlockLowerTriangular_perfLift A).add ((isBlockLowerTriangular_perfLift B).mul hK_blt))
  have hdet_cl : IsUnit (1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K)).det :=
    (isUnit_iff_isUnit_det _).mp hcl_strict.isUnit_one_sub
  have hΦx_inv_eq :
      Matrix.slsStateResponse T A B K = Φ_x * (1 + Z * ΔM * Φ)⁻¹ := by
    rw [Matrix.slsStateResponse_def]
    calc
      (1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K))⁻¹
          = (1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K))⁻¹ *
              ((1 + Z * ΔM * Φ) * (1 + Z * ΔM * Φ)⁻¹) := by
                rw [mul_nonsing_inv _ hdet_inner, Matrix.mul_one]
      _ = ((1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K))⁻¹ *
            (1 - Z * (batchStateMatrix T A + batchInputMatrix T B * K))) *
              (Φ_x * (1 + Z * ΔM * Φ)⁻¹) := by
                rw [← hcl_factor]
                simp only [Matrix.mul_assoc]
      _ = Φ_x * (1 + Z * ΔM * Φ)⁻¹ := by rw [nonsing_inv_mul _ hdet_cl, Matrix.one_mul]
  have hΦu_inv_eq :
      Matrix.slsInputResponse T A B K = Φ_u * (1 + Z * ΔM * Φ)⁻¹ := by
    rw [Matrix.slsInputResponse_def, hΦx_inv_eq]
    simp only [K, Matrix.mul_assoc, ← Matrix.mul_assoc Φ_x⁻¹ Φ_x,
      nonsing_inv_mul _ hdetΦx, Matrix.one_mul]
  rw [slsResolvent_mul_slsResponse_eq A B A_hat B_hat hΦ.1 hΦ.2.1]
  ext p
  cases p with
  | inl q =>
    have hx := congrFun htrue.1 q
    rw [hΦx_inv_eq] at hx
    simpa [stackStateInput_inl, Φ, slsResponse_def, Matrix.fromRows_mul] using hx
  | inr q =>
    have hu := congrFun htrue.2 q
    rw [hΦu_inv_eq] at hu
    simpa [stackStateInput_inr, Φ, slsResponse_def, Matrix.fromRows_mul] using hu

/-! ### 4. Wasserstein metric, CVaR, empirical predictive law, SAA, and DR formulations -/

/-- Real-valued 1-Wasserstein distance $d_W(\mathbb{Q}_1, \mathbb{Q}_2)$ (`eq:Wasserstein_distance`,
`main.tex`, line 151) on `L1Space ι`. -/
def wassersteinDist1 {ι : Type*} [Fintype ι]
    (Q₁ Q₂ : Measure (L1Space ι)) : ℝ :=
  (TauCeti.wassersteinEDist 1 Q₁ Q₂).toReal

/-- Definitional unfolding of `wassersteinDist1`. -/
theorem wassersteinDist1_def {ι : Type*} [Fintype ι]
    (Q₁ Q₂ : Measure (L1Space ι)) :
    wassersteinDist1 Q₁ Q₂ = (TauCeti.wassersteinEDist 1 Q₁ Q₂).toReal := by
  rfl

/-- Symmetry of `wassersteinDist1`. -/
theorem wassersteinDist1_comm {ι : Type*} [Fintype ι]
    (Q₁ Q₂ : Measure (L1Space ι)) :
    wassersteinDist1 Q₁ Q₂ = wassersteinDist1 Q₂ Q₁ := by
  rw [wassersteinDist1_def, wassersteinDist1_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Nonnegativity of `wassersteinDist1`. -/
@[simp]
theorem wassersteinDist1_nonneg {ι : Type*} [Fintype ι]
    (Q₁ Q₂ : Measure (L1Space ι)) :
    0 ≤ wassersteinDist1 Q₁ Q₂ :=
  ENNReal.toReal_nonneg

/-- Conditional Value-at-Risk $\mathrm{CVaR}_{1-\beta}^{\omega \sim P}(\psi(\omega)) :=
\inf_{t \in \mathbb{R}} [\beta^{-1} \mathbb{E}_P[(\psi(\omega) + t)_+] - t]$
(`main.tex`, line 144). -/
def cvar1Sub {Ω : Type*} [MeasurableSpace Ω] (β : ℝ) (P : Measure Ω) (ψ : Ω → ℝ) : ℝ :=
  sInf (Set.range (ChanceConstrained.cvarShiftObj P ψ β))

/-- Definitional unfolding of `cvar1Sub`. -/
theorem cvar1Sub_def {Ω : Type*} [MeasurableSpace Ω] (β : ℝ) (P : Measure Ω) (ψ : Ω → ℝ) :
    cvar1Sub β P ψ = sInf (Set.range (ChanceConstrained.cvarShiftObj P ψ β)) := by
  rfl

/-- Equivalence between `cvar1Sub β P ψ ≤ 0` (with integrability) and
`ChanceConstrained.IsMeasureCVaRFeasible P ψ β` for $\beta \in (0, 1)$. -/
theorem integrable_and_cvar1Sub_le_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → ℝ} {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (Integrable ψ P ∧ cvar1Sub β P ψ ≤ 0) ↔ ChanceConstrained.IsMeasureCVaRFeasible P ψ β := by
  rw [cvar1Sub_def, ChanceConstrained.isMeasureCVaRFeasible_iff_sInf_le_zero hβ]

/-- Upper bound `cvar1Sub β P ψ ≤ β⁻¹ * ∫ ω, max (ψ ω + t) 0 ∂P - t` for any $t \in \mathbb{R}$
when $\psi$ is $P$-integrable and $\beta \in (0, 1)$. -/
theorem cvar1Sub_le_cvarShiftObj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → ℝ} (hψ : Integrable ψ P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    cvar1Sub β P ψ ≤ ChanceConstrained.cvarShiftObj P ψ β t := by
  rw [cvar1Sub_def, (ChanceConstrained.isLeast_range_cvarShiftObj hψ hβ).csInf_eq]
  exact ChanceConstrained.rvExpectedShortfall_le_cvarShiftObj hψ hβ t

/-- Isometric embedding $\iota_{x_0} : \mathbb{R}^{T n} \to \mathbb{R}^{(T+1)n}$ prepending a
deterministic initial condition $x_0$ to a stacked process disturbance $w_{0:T-1}$. -/
def prependInitL1 {T n : ℕ} (x₀ : Fin n → ℝ) (w : L1Space (NoiseIdx T n)) :
    L1Space (StateIdx T n) :=
  toL1 (stackDisturbance x₀ (fun k i ↦ WithLp.ofLp w (k, i)))

/-- Definitional unfolding of `prependInitL1`. -/
theorem prependInitL1_def {T n : ℕ} (x₀ : Fin n → ℝ) (w : L1Space (NoiseIdx T n)) :
    prependInitL1 x₀ w = toL1 (stackDisturbance x₀ (fun k i ↦ WithLp.ofLp w (k, i))) := by
  rfl

/-- Initial-block evaluation of `prependInitL1`. -/
@[simp]
theorem prependInitL1_zero {T n : ℕ} (x₀ : Fin n → ℝ) (w : L1Space (NoiseIdx T n)) (j : Fin n) :
    (WithLp.ofLp (prependInitL1 x₀ w) : StateIdx T n → ℝ) (0, j) = x₀ j := by
  rfl

/-- Successor-block evaluation of `prependInitL1`. -/
@[simp]
theorem prependInitL1_succ {T n : ℕ} (x₀ : Fin n → ℝ) (w : L1Space (NoiseIdx T n))
    (k : Fin T) (j : Fin n) :
    (WithLp.ofLp (prependInitL1 x₀ w) : StateIdx T n → ℝ) (k.succ, j) =
      (WithLp.ofLp w : NoiseIdx T n → ℝ) (k, j) := by
  rfl

/-- `prependInitL1 x₀` is a metric isometry with respect to the $\ell_1$ norm. -/
theorem isometry_prependInitL1 {T n : ℕ} (x₀ : Fin n → ℝ) :
    Isometry (prependInitL1 (T := T) x₀) := by
  rw [isometry_iff_dist_eq]
  intro w₁ w₂
  rw [dist_eq_norm, dist_eq_norm]
  have hsub :
      prependInitL1 x₀ w₁ - prependInitL1 x₀ w₂ =
        toL1 (stackDisturbance 0 (fun k i ↦ WithLp.ofLp w₁ (k, i) - WithLp.ofLp w₂ (k, i))) := by
    ext ⟨t, i⟩
    refine Fin.cases ?_ ?_ t
    · simp [prependInitL1]
    · intro k
      simp [prependInitL1]
  rw [hsub, norm_toL1_eq_sum, PiLp.norm_eq_of_L1]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, Real.norm_eq_abs]

/-- Distribution $\mathbb{P}_{\mathbf{w}}$ of the stacked disturbance
$\mathbf{w} = [x_0; w_{0:T-1}]$ induced by a process-disturbance law $P_w$ and fixed $x_0$. -/
def liftedDisturbanceLaw {T n : ℕ} (x₀ : Fin n → ℝ)
    (P_w : Measure (L1Space (NoiseIdx T n))) : Measure (L1Space (StateIdx T n)) :=
  P_w.map (prependInitL1 x₀)

/-- Definitional unfolding of `liftedDisturbanceLaw`. -/
theorem liftedDisturbanceLaw_def {T n : ℕ} (x₀ : Fin n → ℝ)
    (P_w : Measure (L1Space (NoiseIdx T n))) :
    liftedDisturbanceLaw x₀ P_w = P_w.map (prependInitL1 x₀) := by
  rfl

/-- `liftedDisturbanceLaw x₀ P_w` is a probability measure when `P_w` is a probability measure. -/
instance isProbabilityMeasure_liftedDisturbanceLaw {T n : ℕ} (x₀ : Fin n → ℝ)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w] :
    IsProbabilityMeasure (liftedDisturbanceLaw x₀ P_w) :=
  ⟨by
    rw [liftedDisturbanceLaw_def,
      Measure.map_apply (isometry_prependInitL1 x₀).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Actual closed-loop state-input distribution $\mathbb{P}_\pi^{\mathcal{M}} = (R_\Phi \Phi)_\#
\mathbb{P}_{\mathbf{w}}$ (`eq:closed-loop_distribution_actual`,
`sections/SLS_distribution_shift.tex`, lines 8–12). -/
def closedLoopLaw (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (P_bw : Measure (L1Space (StateIdx T n))) : Measure (L1Space (TrajIdx T n m)) :=
  P_bw.map (matrixToL1CLM (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u))

/-- Definitional unfolding of `closedLoopLaw`. -/
theorem closedLoopLaw_def (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (P_bw : Measure (L1Space (StateIdx T n))) :
    closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P_bw =
      P_bw.map (matrixToL1CLM (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u)) := by
  rfl

/-- `closedLoopLaw` is a probability measure whenever `P_bw` is a probability measure. -/
instance isProbabilityMeasure_closedLoopLaw (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (P_bw : Measure (L1Space (StateIdx T n))) [IsProbabilityMeasure P_bw] :
    IsProbabilityMeasure (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P_bw) :=
  ⟨by
    rw [closedLoopLaw_def,
      Measure.map_apply (ContinuousLinearMap.continuous _).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Reconstructed nominal disturbance sample
$\hat{\mathbf{w}}^i = \mathbf{x}^i - Z \hat{\mathcal{A}} \mathbf{x}^i -
Z \hat{\mathcal{B}} \mathbf{u}^i$ (`eq:nominal_empirical_distribution_of_the_disturbances`,
`sections/SLS_fomulation.tex`, line 177). -/
def reconstructedDisturbance (T : ℕ) {n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ) : StateIdx T n → ℝ :=
  Matrix.stackVec x_i -
    Matrix.blockDownshift T (Fin n) ℝ *ᵥ (batchStateMatrix T A_hat *ᵥ Matrix.stackVec x_i) -
    Matrix.blockDownshift T (Fin n) ℝ *ᵥ (batchInputMatrix T B_hat *ᵥ Matrix.stackVec u_i)

/-- Definitional unfolding of `reconstructedDisturbance`. -/
theorem reconstructedDisturbance_def (T : ℕ) {n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ) :
    reconstructedDisturbance T A_hat B_hat x_i u_i =
      Matrix.stackVec x_i -
        Matrix.blockDownshift T (Fin n) ℝ *ᵥ (batchStateMatrix T A_hat *ᵥ Matrix.stackVec x_i) -
        Matrix.blockDownshift T (Fin n) ℝ *ᵥ (batchInputMatrix T B_hat *ᵥ Matrix.stackVec u_i) := by
  rfl

/-- Nominal empirical disturbance distribution
$\bar{\mathbb{P}}_{\hat{\mathbf{w}}} = \frac{1}{N} \sum_{i=1}^N \delta_{\hat{\mathbf{w}}^i}$
(`eq:nominal_empirical_distribution_of_the_disturbances`,
`sections/SLS_fomulation.tex`, line 176). -/
def nominalEmpiricalDisturbanceLaw {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) : Measure (L1Space (StateIdx T n)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype
    (fun i : Fin N ↦ toL1 (reconstructedDisturbance T A_hat B_hat (x_sample i) (u_sample i))) :
    Measure (L1Space (StateIdx T n)))

/-- Definitional unfolding of `nominalEmpiricalDisturbanceLaw`. -/
theorem nominalEmpiricalDisturbanceLaw_def {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) :
    nominalEmpiricalDisturbanceLaw A_hat B_hat x_sample u_sample =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦
          toL1 (reconstructedDisturbance T A_hat B_hat (x_sample i) (u_sample i))) :
        Measure (L1Space (StateIdx T n))) := by
  rfl

/-- Nominal predicted trajectory $\hat{\mathbf{y}}^i = \Phi \hat{\mathbf{w}}^i$
(`eq:prediction_y_i`, `sections/SLS_fomulation.tex`, line 188). -/
def predictedTrajectory {T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ) : TrajIdx T n m → ℝ :=
  slsResponse Φ_x Φ_u *ᵥ reconstructedDisturbance T A_hat B_hat x_i u_i

/-- Definitional unfolding of `predictedTrajectory`. -/
theorem predictedTrajectory_def {T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ) :
    predictedTrajectory A_hat B_hat Φ_x Φ_u x_i u_i =
      slsResponse Φ_x Φ_u *ᵥ reconstructedDisturbance T A_hat B_hat x_i u_i := by
  rfl

/-- Empirical predictive state-input distribution
$\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}} = \frac{1}{N} \sum_{i=1}^N \delta_{\hat{\mathbf{y}}^i}$
(`eq:predictive_empirical_distribution`, `sections/SLS_fomulation.tex`, line 184). -/
def predictiveEmpiricalLaw {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) : Measure (L1Space (TrajIdx T n m)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype
    (fun i : Fin N ↦ toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) :
    Measure (L1Space (TrajIdx T n m)))

/-- Definitional unfolding of `predictiveEmpiricalLaw`. -/
theorem predictiveEmpiricalLaw_def {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) :
    predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦
          toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) :
        Measure (L1Space (TrajIdx T n m))) := by
  rfl

/-- `predictiveEmpiricalLaw` is a probability measure. -/
instance isProbabilityMeasure_predictiveEmpiricalLaw {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) :
    IsProbabilityMeasure (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) := by
  rw [predictiveEmpiricalLaw_def]
  infer_instance

/-- Empirical true disturbance distribution
$\bar{\mathbb{P}}_{\mathbf{w}} = \frac{1}{N} \sum_{i=1}^N \delta_{\mathbf{w}^i}$
(`sections/SLS_distribution_shift.tex`, line 28). -/
def trueEmpiricalDisturbanceLaw {N T n : ℕ} [NeZero N]
    (w_sample : Fin N → StateIdx T n → ℝ) : Measure (L1Space (StateIdx T n)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ toL1 (w_sample i)) :
    Measure (L1Space (StateIdx T n)))

/-- Definitional unfolding of `trueEmpiricalDisturbanceLaw`. -/
theorem trueEmpiricalDisturbanceLaw_def {N T n : ℕ} [NeZero N]
    (w_sample : Fin N → StateIdx T n → ℝ) :
    trueEmpiricalDisturbanceLaw w_sample =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ toL1 (w_sample i)) :
        Measure (L1Space (StateIdx T n))) := by
  rfl

/-- `trueEmpiricalDisturbanceLaw` is a probability measure. -/
instance isProbabilityMeasure_trueEmpiricalDisturbanceLaw {N T n : ℕ} [NeZero N]
    (w_sample : Fin N → StateIdx T n → ℝ) :
    IsProbabilityMeasure (trueEmpiricalDisturbanceLaw w_sample) := by
  rw [trueEmpiricalDisturbanceLaw_def]
  infer_instance

/-- Empirical closed-loop trajectory $\mathbf{y}_{\mathrm{cl}}^i = R_\Phi \Phi \mathbf{w}^i$
(`sections/SLS_distribution_shift.tex`, line 23). -/
def empiricalClosedLoopTrajectory (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (w_i : StateIdx T n → ℝ) : TrajIdx T n m → ℝ :=
  (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u) *ᵥ w_i

/-- Definitional unfolding of `empiricalClosedLoopTrajectory`. -/
theorem empiricalClosedLoopTrajectory_def (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (w_i : StateIdx T n → ℝ) :
    empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u w_i =
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u) *ᵥ w_i := by
  rfl

/-- Empirical closed-loop distribution
$\bar{\mathbb{P}}_\pi^{\mathcal{M}} = \frac{1}{N} \sum_{i=1}^N \delta_{\mathbf{y}_{\mathrm{cl}}^i}$
(`eq:empirical_closed_loop_distribution`, `sections/SLS_distribution_shift.tex`, line 21). -/
def empiricalClosedLoopLaw {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (w_sample : Fin N → StateIdx T n → ℝ) : Measure (L1Space (TrajIdx T n m)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype
    (fun i : Fin N ↦ toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u (w_sample i))) :
    Measure (L1Space (TrajIdx T n m)))

/-- Definitional unfolding of `empiricalClosedLoopLaw`. -/
theorem empiricalClosedLoopLaw_def {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (w_sample : Fin N → StateIdx T n → ℝ) :
    empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u w_sample =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦
          toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u (w_sample i))) :
        Measure (L1Space (TrajIdx T n m))) := by
  rfl

/-- `empiricalClosedLoopLaw` is a probability measure. -/
instance isProbabilityMeasure_empiricalClosedLoopLaw {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (w_sample : Fin N → StateIdx T n → ℝ) :
    IsProbabilityMeasure (empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u w_sample) := by
  rw [empiricalClosedLoopLaw_def]
  infer_instance

/-- True closed-loop expected cost
$J(\pi) = \mathbb{E}^{\mathbf{y} \sim \mathbb{P}_\pi^{\mathcal{M}}} [h(\mathbf{y})]$
(`eq:original_problem_y` / `eq:original_problem_phi`). -/
def trueClosedLoopCost (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (P_bw : Measure (L1Space (StateIdx T n)))
    (h : L1Space (TrajIdx T n m) → ℝ) : ℝ :=
  ∫ y, h y ∂(closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P_bw)

/-- Definitional unfolding of `trueClosedLoopCost`. -/
theorem trueClosedLoopCost_def (T : ℕ) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (P_bw : Measure (L1Space (StateIdx T n)))
    (h : L1Space (TrajIdx T n m) → ℝ) :
    trueClosedLoopCost T A B A_hat B_hat Φ_x Φ_u P_bw h =
      ∫ y, h y ∂(closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P_bw) := by
  rfl

/-- Sample Average Approximation (SAA) expected cost (`eq:problem_SAA`,
`sections/SLS_fomulation.tex`, line 195). -/
def saaCost {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (h : L1Space (TrajIdx T n m) → ℝ) : ℝ :=
  ∫ y, h y ∂(predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample)

/-- Definitional unfolding of `saaCost`. -/
theorem saaCost_def {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (h : L1Space (TrajIdx T n m) → ℝ) :
    saaCost A_hat B_hat Φ_x Φ_u x_sample u_sample h =
      ∫ y, h y ∂(predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) := by
  rfl

/-- SAA problem feasibility (`eq:problem_SAA`, `sections/SLS_fomulation.tex`, lines 196–197). -/
def IsSAAFeasible {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (β : ℝ) (g : L1Space (TrajIdx T n m) → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) : Prop :=
  IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
    cvar1Sub β (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) g ≤ 0

/-- Characterization of `IsSAAFeasible`. -/
@[simp]
theorem isSAAFeasible_iff {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (β : ℝ) (g : L1Space (TrajIdx T n m) → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    IsSAAFeasible A_hat B_hat x_sample u_sample β g Φ_x Φ_u ↔
      IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
        cvar1Sub β (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) g ≤ 0 := by
  rfl

/-- Decision-dependent 1-Wasserstein ambiguity ball
$\mathcal{B}^\varepsilon(\mathbb{P}) =
\{\mathbb{Q} \in \mathcal{M}_1 \mid d_W(\mathbb{P}, \mathbb{Q}) \le \varepsilon\}$
on `L1Space (TrajIdx T n m)` (`sections/SLS_fomulation.tex`, line 212). -/
def wassersteinBall {T n m : ℕ}
    (P : Measure (L1Space (TrajIdx T n m))) (ε : ℝ) :
    Set (Measure (L1Space (TrajIdx T n m))) :=
  {Q | IsProbabilityMeasure Q ∧ MeasureTheory.MemLp id 1 Q ∧
    TauCeti.wassersteinEDist 1 P Q ≤ ENNReal.ofReal ε}

/-- Membership characterization for `wassersteinBall`. -/
@[simp]
theorem mem_wassersteinBall_iff {T n m : ℕ}
    {P Q : Measure (L1Space (TrajIdx T n m))} {ε : ℝ} :
    Q ∈ wassersteinBall P ε ↔
      IsProbabilityMeasure Q ∧ MeasureTheory.MemLp id 1 Q ∧
        TauCeti.wassersteinEDist 1 P Q ≤ ENNReal.ofReal ε := by
  rfl

/-- Worst-case expected cost $\hat{J}^{DR}(\Phi) =
\sup_{\mathbb{Q} \in \mathcal{B}^{\varepsilon(\Phi)}(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}})}
\mathbb{E}^{\mathbb{Q}}[h(\mathbf{y})]$ (`eq:DR_problem`, `sections/SLS_fomulation.tex`,
lines 226–227). -/
def drWorstCaseCost {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (ε : ℝ) (h : L1Space (TrajIdx T n m) → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) : ℝ :=
  sSup ((fun Q : Measure (L1Space (TrajIdx T n m)) ↦ ∫ y, h y ∂Q) ''
    wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε)

/-- Definitional unfolding of `drWorstCaseCost`. -/
theorem drWorstCaseCost_def {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (ε : ℝ) (h : L1Space (TrajIdx T n m) → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    drWorstCaseCost A_hat B_hat x_sample u_sample ε h Φ_x Φ_u =
      sSup ((fun Q : Measure (L1Space (TrajIdx T n m)) ↦ ∫ y, h y ∂Q) ''
        wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε) := by
  rfl

/-- Distributionally robust SLS feasibility (`eq:DR_problem`, `sections/SLS_fomulation.tex`,
lines 228–230): nominal SLS achievability, upper-boundedness/integrability of the DR objective, and
worst-case $\mathrm{CVaR}_{1-\beta}$ nonpositivity across the ambiguity ball. -/
def IsDRFeasible {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (ε : ℝ) (β : ℝ)
    (h g : L1Space (TrajIdx T n m) → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) : Prop :=
  IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
    BddAbove ((fun Q : Measure (L1Space (TrajIdx T n m)) ↦ ∫ y, h y ∂Q) ''
      wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε) ∧
    ∀ Q ∈ wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε,
      Integrable g Q ∧ cvar1Sub β Q g ≤ 0

/-- Characterization of `IsDRFeasible`. -/
@[simp]
theorem isDRFeasible_iff {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (ε : ℝ) (β : ℝ)
    (h g : L1Space (TrajIdx T n m) → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ) :
    IsDRFeasible A_hat B_hat x_sample u_sample ε β h g Φ_x Φ_u ↔
      IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
        BddAbove ((fun Q : Measure (L1Space (TrajIdx T n m)) ↦ ∫ y, h y ∂Q) ''
          wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε) ∧
        ∀ Q ∈ wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε,
          Integrable g Q ∧ cvar1Sub β Q g ≤ 0 := by
  rfl

end Papers.arxiv_2405_18142
