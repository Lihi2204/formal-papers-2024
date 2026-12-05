module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.Conic.RankOneLift
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Statistics.HighDimensional.SoftThresholding

/-!
# Primitive Steps, Proximal Operators, and Performance Verification for Parametric QPs

Formalizes the parametric convex quadratic programming model, fixed-point verification problem
`(VP)`, operator-chain composition, primitive affine and element-wise maximum steps, derived
gradient, Nesterov momentum, and proximal operators (including the quadratic proximal operator
discrepancy and its sharp repairs), and initial/parameter convex set encodings.

## Main declarations

- **Parametric convex QPs**: `IsPQPFeasible`, `pqpFeasibleSet`, `IsPQPOptimal`,
  `qpObj_eq_half_quad_add_lin`, `isPQPFeasible_coe_coe_iff`, `isPQPFeasible_eq_iff`,
  `isPQPFeasible_bot_coe_iff`, `isPQPOptimal_bot_coe_iff`, `convex_pqpFeasibleSet`.
- **Fixed-point residuals, operator chains, and `(VP)`**: `fixedPointResidual`, `IsFOMTrajectory`,
  `vpResidualSq`, `vpOptVal`, `IsVerifiedWithin`, `isVerifiedWithin_iff_trajectory`,
  `isVerifiedWithin_iff_vpOptVal_le`, `isVerifiedWithin_of_vpOptVal_lt`, `operatorChain`.
- **Primitive affine and element-wise maximum steps**: `IsAffineStep`, `affineStepOp`,
  `isAffineStep_iff_eq_affineStepOp`, `existsUnique_isAffineStep`, `affineTrajectoryRollout`,
  `forall_isAffineStep_iff_eq_affineTrajectoryRollout`, `eq_vecMax_param_iff`.
- **Gradient, Nesterov momentum, and proximal operators**: `gradStepVec`, `nesterovMatA`,
  `nesterovMatB`, `isAffineStep_nesterov_iff`, `IsCoordProxMin`, `IsSetProxMin`,
  `softThresholdMax`, `softThresholdMax_eq_posPart_sub`,
  `isCoordProxMin_l1_iff_eq_softThresholdMax`, `exists_l1ProxConstraints_iff_eq_softThresholdMax`,
  `posDef_one_add_of_posSemidef`, `isCoordProxMin_quad_iff_mulVec_eq`,
  `table1_quadProx_counterexample`, `isCoordProxMin_scaledQuad_iff_mulVec_eq`,
  `isCoordProxMin_scaledHalfQuad_iff_mulVec_eq`,
  `isCoordProxMin_scaledHalfQuad_iff_inv_smul_mulVec_eq`, `boxClip`, `min_max_eq_boxClip`,
  `isSetProxMin_boxSet_iff_eq_boxClip`, `eq_vecMax_zero_iff_nonneg_and_dotProduct_eq_zero`,
  `exists_boxProxConstraints_iff_eq_min_max`,
  `isSetProxMin_extendedBox_iff_eq_extendedEuclideanBoxProj`.
- **Initial/parameter sets & `Fin 2` witnesses**: `mem_extendedBox_coe_coe_iff_mem_boxSet`,
  `polyhedron_le_iff_exists_nonneg_slack`, `l1Ball_norm_le_iff_exists_epigraph`,
  `linfBall_norm_le_iff_mem_boxSet`, `l2Ball_norm_le_iff_dotProduct_le_sq`, and `Fin 2` witnesses.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{sec:introPQP}`, `\label{prob:pqp}` (lines 207–226): `IsPQPFeasible`, `pqpFeasibleSet`,
  `IsPQPOptimal`, `qpObj_eq_half_quad_add_lin`, `isPQPFeasible_eq_iff`, `convex_pqpFeasibleSet`.
- `\label{eqn:fom}`,
  `\label{eqn:operator_chain}` (lines 235–260, 337–356): `fixedPointResidual`, `IsFOMTrajectory`,
  `vpResidualSq`, `vpOptVal`, `IsVerifiedWithin`, `isVerifiedWithin_iff_trajectory`,
  `isVerifiedWithin_iff_vpOptVal_le`, `isVerifiedWithin_of_vpOptVal_lt`, `operatorChain`.
- `\label{sec:fixedpt_core}`, `\label{eqn:generalmaxconstraints}`
  (lines 357–378): `IsAffineStep`, `affineStepOp`, `isAffineStep_iff_eq_affineStepOp`,
  `existsUnique_isAffineStep`, `affineTrajectoryRollout`, `eq_vecMax_param_iff`.
- `\label{sec:fixedpt_extrasteps}` (lines 383–446) and `\label{tab:proxoper_constraints}`
  (lines 835–952): `gradStepVec`, `nesterovMatA`, `nesterovMatB`, `isAffineStep_nesterov_iff`,
  `IsCoordProxMin`, `IsSetProxMin`, `softThresholdMax`, `isCoordProxMin_l1_iff_eq_softThresholdMax`,
  `exists_l1ProxConstraints_iff_eq_softThresholdMax`, `isCoordProxMin_quad_iff_mulVec_eq`,
  `boxClip`, `isSetProxMin_boxSet_iff_eq_boxClip`, `exists_boxProxConstraints_iff_eq_min_max`.
- `\label{sec:verifyprob_initsets}` (lines 448–464, 1016–1035):
  `mem_extendedBox_coe_coe_iff_mem_boxSet`, `polyhedron_le_iff_exists_nonneg_slack`,
  `l1Ball_norm_le_iff_exists_epigraph`, `linfBall_norm_le_iff_mem_boxSet`.

## Formalization notes

- **Table 1 Row 1 (`\label{tab:proxoper_constraints}`, line 845)**: For
  $f(x) = x^\top A x + b^\top x$ (or $\tfrac{1}{2} x^\top A x + b^\top x$ in Section 2.2, line 437),
  Table 1 Row 1 claims
  $z = \mathrm{prox}_{\lambda f}(v) = (A + \lambda I)^{-1}(v - b)$ and $(A + \lambda I) z = v - b$.
  On `Fin 1` with $A = 1$, $b = 1$, $\lambda = 2 > 0$, $v = 6$, this yields $z = 5/3$, failing
  `IsCoordProxMin` for both $\lambda(x^\top A x + b^\top x)$ and
  $\lambda(\tfrac{1}{2} x^\top A x + b^\top x)$ (`table1_quadProx_counterexample`). The sharp
  repairs are $(I + 2\lambda A) z = v - \lambda b$ (`isCoordProxMin_scaledQuad_iff_mulVec_eq`) and
  $(I + \lambda A) z = v - \lambda b$, equivalently $(A + \lambda^{-1} I) z = \lambda^{-1} v - b$
  for $\lambda > 0$ (`isCoordProxMin_scaledHalfQuad_iff_mulVec_eq`,
  `isCoordProxMin_scaledHalfQuad_iff_inv_smul_mulVec_eq`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. Parametric Convex Quadratic Programs -/

section ParametricQP
variable {m n : Type*} [Fintype n]

/-- Rearranged form `(1 / 2) * (x ⬝ᵥ (P *ᵥ x)) + q ⬝ᵥ x` of `Optimization.qpObj P q x`. -/
theorem qpObj_eq_half_quad_add_lin (P : Matrix n n ℝ) (q x : n → ℝ) :
    Optimization.qpObj P q x = (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) + q ⬝ᵥ x := by
  rw [Optimization.qpObj_def, add_comm]

/-- Feasibility predicate `Ax ∈ [l, u]` with extended-real bounds `l, u : m → EReal`. -/
def IsPQPFeasible (A : Matrix m n ℝ) (l u : m → EReal) (x : n → ℝ) : Prop :=
  WithLp.toLp 2 (A *ᵥ x) ∈ BoxProjection.extendedBox l u
lemma isPQPFeasible_def (A : Matrix m n ℝ) (l u : m → EReal) (x : n → ℝ) :
    IsPQPFeasible A l u x = (WithLp.toLp 2 (A *ᵥ x) ∈ BoxProjection.extendedBox l u) := rfl
@[simp, grind =] lemma isPQPFeasible_iff {A : Matrix m n ℝ} {l u : m → EReal} {x : n → ℝ} :
    IsPQPFeasible A l u x ↔
      ∀ i, l i ≤ ((A *ᵥ x) i : EReal) ∧ ((A *ᵥ x) i : EReal) ≤ u i := by
  rw [isPQPFeasible_def, BoxProjection.mem_extendedBox_iff]
  exact forall_congr' fun _ ↦ BoxProjection.mem_extendedScalarInterval_iff

/-- Feasible set `{x : n → ℝ | IsPQPFeasible A l u x}` of an extended-box constrained QP. -/
def pqpFeasibleSet (A : Matrix m n ℝ) (l u : m → EReal) : Set (n → ℝ) := {x | IsPQPFeasible A l u x}
lemma pqpFeasibleSet_def (A : Matrix m n ℝ) (l u : m → EReal) :
    pqpFeasibleSet A l u = {x | IsPQPFeasible A l u x} := rfl
@[simp, grind =] lemma mem_pqpFeasibleSet_iff {A : Matrix m n ℝ} {l u : m → EReal} {x : n → ℝ} :
    x ∈ pqpFeasibleSet A l u ↔ IsPQPFeasible A l u x := Iff.rfl

/-- Unconstrained specialization `l = ⊥`, `u = ⊤` of `IsPQPFeasible`. -/
theorem isPQPFeasible_bot_top (A : Matrix m n ℝ) (x : n → ℝ) :
    IsPQPFeasible A (fun _ ↦ ⊥) (fun _ ↦ ⊤) x := isPQPFeasible_iff.mpr fun _ ↦ ⟨bot_le, le_top⟩

/-- Finite-bound specialization of `IsPQPFeasible`: `A *ᵥ x ∈ Set.boxSet l u`. -/
theorem isPQPFeasible_coe_coe_iff (A : Matrix m n ℝ) (l u : m → ℝ) (x : n → ℝ) :
    IsPQPFeasible A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x ↔
      A *ᵥ x ∈ Set.boxSet l u := by
  rw [isPQPFeasible_iff, Set.mem_boxSet_iff]
  exact forall_congr' fun _ ↦ by rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]

/-- Equality constraint encoding `l_i = u_i = b_i`: `IsPQPFeasible` holds iff `A *ᵥ x = b`. -/
theorem isPQPFeasible_eq_iff (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsPQPFeasible A (fun i ↦ (b i : EReal)) (fun i ↦ (b i : EReal)) x ↔ A *ᵥ x = b := by
  rw [isPQPFeasible_coe_coe_iff, Set.mem_boxSet_iff, funext_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Coordinatewise equality extraction when `l i = r` and `u i = r`. -/
theorem mulVec_apply_eq_of_isPQPFeasible {A : Matrix m n ℝ} {l u : m → EReal} {x : n → ℝ}
    (hx : IsPQPFeasible A l u x) {i : m} {r : ℝ} (hl : l i = (r : EReal))
    (hu : u i = (r : EReal)) : (A *ᵥ x) i = r := by
  obtain ⟨h1, h2⟩ := isPQPFeasible_iff.mp hx i
  rw [hl, EReal.coe_le_coe_iff] at h1; rw [hu, EReal.coe_le_coe_iff] at h2
  exact le_antisymm h2 h1

/-- Upper-bounded polyhedral specialization bridging `IsPQPFeasible` to `Optimization.IsQPFeasible`.
-/
theorem isPQPFeasible_bot_coe_iff (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsPQPFeasible A (fun _ ↦ ⊥) (fun i ↦ (b i : EReal)) x ↔ Optimization.IsQPFeasible A b x := by
  rw [isPQPFeasible_iff, Optimization.isQPFeasible_iff]
  exact forall_congr' fun _ ↦ by simp [EReal.coe_le_coe_iff]

/-- Lower-bounded polyhedral specialization `l = b`, `u = ⊤` of `IsPQPFeasible`. -/
theorem isPQPFeasible_coe_top_iff (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsPQPFeasible A (fun i ↦ (b i : EReal)) (fun _ ↦ ⊤) x ↔ ∀ i, b i ≤ (A *ᵥ x) i := by
  rw [isPQPFeasible_iff]; exact forall_congr' fun _ ↦ by simp [EReal.coe_le_coe_iff]

/-- Convexity of `pqpFeasibleSet A l u` for arbitrary extended-real bounds `l, u : m → EReal`. -/
theorem convex_pqpFeasibleSet (A : Matrix m n ℝ) (l u : m → EReal) :
    Convex ℝ (pqpFeasibleSet A l u) := by
  intro x hx y hy a b ha hb hab
  rw [mem_pqpFeasibleSet_iff, isPQPFeasible_def] at hx hy ⊢
  have hlin : WithLp.toLp 2 (A *ᵥ (a • x + b • y)) =
      a • WithLp.toLp 2 (A *ᵥ x) + b • WithLp.toLp 2 (A *ᵥ y) := by
    ext i; simp [mulVec_add, mulVec_smul]
  rw [hlin]; exact BoxProjection.convex_extendedBox l u hx hy ha hb hab

/-- Global primal optimality predicate for an extended-box constrained quadratic program. -/
def IsPQPOptimal (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → EReal)
    (x : n → ℝ) : Prop :=
  IsPQPFeasible A l u x ∧
    ∀ y, IsPQPFeasible A l u y → Optimization.qpObj P q x ≤ Optimization.qpObj P q y
lemma isPQPOptimal_def (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → EReal)
    (x : n → ℝ) : IsPQPOptimal P q A l u x = (IsPQPFeasible A l u x ∧
      ∀ y, IsPQPFeasible A l u y → Optimization.qpObj P q x ≤ Optimization.qpObj P q y) := rfl
@[simp, grind =] lemma isPQPOptimal_iff {P : Matrix n n ℝ} {q : n → ℝ} {A : Matrix m n ℝ}
    {l u : m → EReal} {x : n → ℝ} : IsPQPOptimal P q A l u x ↔ IsPQPFeasible A l u x ∧
      ∀ y, IsPQPFeasible A l u y → Optimization.qpObj P q x ≤ Optimization.qpObj P q y := Iff.rfl

/-- Bridge from `IsPQPOptimal` with `l = ⊥`, `u = b` to `Optimization.IsQPPrimalOpt`. -/
theorem isPQPOptimal_bot_coe_iff (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (x : n → ℝ) :
    IsPQPOptimal P q A (fun _ ↦ ⊥) (fun i ↦ (b i : EReal)) x ↔
      Optimization.IsQPPrimalOpt P q A b x := by
  rw [isPQPOptimal_iff, Optimization.isQPPrimalOpt_iff, isPQPFeasible_bot_coe_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by rw [isPQPFeasible_bot_coe_iff]

end ParametricQP

/-! ### 2. First-Order Fixed-Point Operators, Residuals, Chains, and Verification `(VP)` -/

section VerificationProblem

/-- Euclidean norm-squared identity `‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v` on `d → ℝ`. -/
theorem norm_toLp_two_sq_eq_dotProduct {d : Type*} [Fintype d] (v : d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [dotProduct, Real.norm_eq_abs, ← sq]
  exact Finset.sum_congr rfl fun i _ ↦ sq_abs (v i)

section BasicResidual
variable {Θ d : Type*}

/-- Fixed-point residual `T θ z - z` of a parametric operator `T : Θ → (d → ℝ) → (d → ℝ)`. -/
def fixedPointResidual (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ) (z : d → ℝ) : d → ℝ := T θ z - z
lemma fixedPointResidual_def (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ) (z : d → ℝ) :
    fixedPointResidual T θ z = T θ z - z := rfl
@[simp, grind =] lemma fixedPointResidual_apply (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ)
    (z : d → ℝ) (i : d) : fixedPointResidual T θ z i = T θ z i - z i := rfl

/-- The fixed-point residual vanishes at `z` if and only if `z` is a fixed point of `T θ`. -/
@[simp, grind =] theorem fixedPointResidual_eq_zero_iff {T : Θ → (d → ℝ) → (d → ℝ)} {θ : Θ}
    {z : d → ℝ} : fixedPointResidual T θ z = 0 ↔ Function.IsFixedPt (T θ) z := by
  rw [fixedPointResidual_def, sub_eq_zero, Function.IsFixedPt]

/-- Finite-horizon trajectory predicate `z^{k+1} = T_θ(z^k)` for `k = 0, ..., K - 1`. -/
def IsFOMTrajectory (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ) (K : ℕ) (z : ℕ → d → ℝ) : Prop :=
  ∀ k < K, z (k + 1) = T θ (z k)
lemma isFOMTrajectory_def (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ) (K : ℕ) (z : ℕ → d → ℝ) :
    IsFOMTrajectory T θ K z = ∀ k < K, z (k + 1) = T θ (z k) := rfl
@[simp, grind =] lemma isFOMTrajectory_iff {T : Θ → (d → ℝ) → (d → ℝ)} {θ : Θ} {K : ℕ}
    {z : ℕ → d → ℝ} : IsFOMTrajectory T θ K z ↔ ∀ k < K, z (k + 1) = T θ (z k) := Iff.rfl

/-- Canonical iterate sequence `k ↦ (T θ)^[k] z₀` satisfies `IsFOMTrajectory T θ K`. -/
theorem isFOMTrajectory_iterate (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ) (K : ℕ) (z₀ : d → ℝ) :
    IsFOMTrajectory T θ K (fun k ↦ (T θ)^[k] z₀) :=
  fun k _ ↦ Function.iterate_succ_apply' (T θ) k z₀

/-- Every `IsFOMTrajectory T θ K z` sequence agrees with `(T θ)^[k] (z 0)` for all `k ≤ K`. -/
theorem eq_iterate_of_isFOMTrajectory {T : Θ → (d → ℝ) → (d → ℝ)} {θ : Θ} {K : ℕ}
    {z : ℕ → d → ℝ} (hz : IsFOMTrajectory T θ K z) : ∀ k ≤ K, z k = (T θ)^[k] (z 0) := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    rw [hz k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']

/-- For `1 ≤ K`, `(T θ)^[K] z₀ - (T θ)^[K - 1] z₀` equals `fixedPointResidual T θ` at `K - 1`. -/
theorem iterate_sub_pred_eq_fixedPointResidual (T : Θ → (d → ℝ) → (d → ℝ)) (θ : Θ) {K : ℕ}
    (hK : 1 ≤ K) (z₀ : d → ℝ) :
    (T θ)^[K] z₀ - (T θ)^[K - 1] z₀ = fixedPointResidual T θ ((T θ)^[K - 1] z₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp [Function.iterate_succ_apply', fixedPointResidual_def]

end BasicResidual

section NormAndVP
variable {Θ d : Type*} [Fintype d]

/-- Squared Euclidean step residual `‖(T θ)^[K] z₀ - (T θ)^[K - 1] z₀‖_2^2` at `(z₀, θ)`. -/
noncomputable def vpResidualSq (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ) (p : (d → ℝ) × Θ) : ℝ :=
  ‖WithLp.toLp 2 ((T p.2)^[K] p.1 - (T p.2)^[K - 1] p.1)‖ ^ 2
lemma vpResidualSq_def (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ) (p : (d → ℝ) × Θ) :
    vpResidualSq T K p = ‖WithLp.toLp 2 ((T p.2)^[K] p.1 - (T p.2)^[K - 1] p.1)‖ ^ 2 := rfl
@[simp, grind =] lemma vpResidualSq_mk (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ) (z₀ : d → ℝ) (θ : Θ) :
    vpResidualSq T K (z₀, θ) = ‖WithLp.toLp 2 ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀)‖ ^ 2 := rfl

/-- `vpResidualSq` is always nonnegative. -/
theorem vpResidualSq_nonneg (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ) (p : (d → ℝ) × Θ) :
    0 ≤ vpResidualSq T K p := sq_nonneg _

/-- Optimal worst-case squared residual `sSup (vpResidualSq T K '' (Z ×ˢ Θ_set))` of `(VP)`. -/
noncomputable def vpOptVal (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ)) (Θ_set : Set Θ)
    (K : ℕ) : ℝ := sSup (vpResidualSq T K '' (Z ×ˢ Θ_set))
lemma vpOptVal_def (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ)) (Θ_set : Set Θ) (K : ℕ) :
    vpOptVal T Z Θ_set K = sSup (vpResidualSq T K '' (Z ×ˢ Θ_set)) := rfl

/-- Exact identification of `vpResidualSq T K '' (Z ×ˢ Θ_set)` with the trajectory objective set. -/
theorem image_vpResidualSq_eq_trajectorySet (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ))
    (Θ_set : Set Θ) (K : ℕ) :
    vpResidualSq T K '' (Z ×ˢ Θ_set) = {r : ℝ | ∃ (z : ℕ → d → ℝ) (θ : Θ),
      z 0 ∈ Z ∧ θ ∈ Θ_set ∧ IsFOMTrajectory T θ K z ∧
        r = ‖WithLp.toLp 2 (z K - z (K - 1))‖ ^ 2} := by
  ext r; refine ⟨?_, ?_⟩
  · rintro ⟨⟨z₀, θ⟩, ⟨hz₀, hθ⟩, rfl⟩
    exact ⟨fun k ↦ (T θ)^[k] z₀, θ, hz₀, hθ, isFOMTrajectory_iterate T θ K z₀, rfl⟩
  · rintro ⟨z, θ, hz₀, hθ, htraj, rfl⟩
    exact ⟨(z 0, θ), ⟨hz₀, hθ⟩, by simp [eq_iterate_of_isFOMTrajectory htraj K le_rfl,
      eq_iterate_of_isFOMTrajectory htraj (K - 1) (Nat.sub_le K 1)]⟩

/-- Finite-step verification predicate `‖T_θ^K(z⁰) - T_θ^{K-1}(z⁰)‖_2^2 ≤ ε` on `Z` and `Θ_set`. -/
def IsVerifiedWithin (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ)) (Θ_set : Set Θ) (K : ℕ)
    (ε : ℝ) : Prop :=
  ∀ z₀ ∈ Z, ∀ θ ∈ Θ_set, ‖WithLp.toLp 2 ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀)‖ ^ 2 ≤ ε
lemma isVerifiedWithin_def (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ)) (Θ_set : Set Θ)
    (K : ℕ) (ε : ℝ) : IsVerifiedWithin T Z Θ_set K ε =
      (∀ z₀ ∈ Z, ∀ θ ∈ Θ_set, ‖WithLp.toLp 2 ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀)‖ ^ 2 ≤ ε) := rfl
@[simp, grind =] lemma isVerifiedWithin_iff {T : Θ → (d → ℝ) → (d → ℝ)} {Z : Set (d → ℝ)}
    {Θ_set : Set Θ} {K : ℕ} {ε : ℝ} : IsVerifiedWithin T Z Θ_set K ε ↔
      ∀ z₀ ∈ Z, ∀ θ ∈ Θ_set, ‖WithLp.toLp 2 ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀)‖ ^ 2 ≤ ε := Iff.rfl

/-- Dot-product characterization of `IsVerifiedWithin`. -/
theorem isVerifiedWithin_iff_dotProduct (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ))
    (Θ_set : Set Θ) (K : ℕ) (ε : ℝ) :
    IsVerifiedWithin T Z Θ_set K ε ↔ ∀ z₀ ∈ Z, ∀ θ ∈ Θ_set,
      ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀) ⬝ᵥ ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀) ≤ ε := by
  rw [isVerifiedWithin_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by rw [norm_toLp_two_sq_eq_dotProduct]

/-- For `1 ≤ K`, `IsVerifiedWithin` bounds `‖fixedPointResidual T θ ((T θ)^[K - 1] z₀)‖_2^2 ≤ ε`. -/
theorem isVerifiedWithin_iff_fixedPointResidual (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ))
    (Θ_set : Set Θ) {K : ℕ} (hK : 1 ≤ K) (ε : ℝ) :
    IsVerifiedWithin T Z Θ_set K ε ↔ ∀ z₀ ∈ Z, ∀ θ ∈ Θ_set,
      ‖WithLp.toLp 2 (fixedPointResidual T θ ((T θ)^[K - 1] z₀))‖ ^ 2 ≤ ε := by
  rw [isVerifiedWithin_iff]
  exact forall₂_congr fun z₀ _ ↦ forall₂_congr fun θ _ ↦ by
    rw [iterate_sub_pred_eq_fixedPointResidual T θ hK z₀]

/-- Cold-start specialization `Z = {0}` of `IsVerifiedWithin`. -/
theorem isVerifiedWithin_singleton_zero_iff (T : Θ → (d → ℝ) → (d → ℝ)) (Θ_set : Set Θ) (K : ℕ)
    (ε : ℝ) : IsVerifiedWithin T {0} Θ_set K ε ↔
      ∀ θ ∈ Θ_set, ‖WithLp.toLp 2 ((T θ)^[K] 0 - (T θ)^[K - 1] 0)‖ ^ 2 ≤ ε := by
  rw [isVerifiedWithin_iff]
  exact ⟨fun h θ hθ ↦ h 0 (Set.mem_singleton 0) θ hθ,
    fun h _ hz₀ θ hθ ↦ Set.mem_singleton_iff.mp hz₀ ▸ h θ hθ⟩

/-- Exact equivalence between `IsVerifiedWithin` and trajectory-constrained `(VP)` feasibility. -/
theorem isVerifiedWithin_iff_trajectory (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ))
    (Θ_set : Set Θ) (K : ℕ) (ε : ℝ) :
    IsVerifiedWithin T Z Θ_set K ε ↔
      ∀ (z : ℕ → d → ℝ) (θ : Θ), z 0 ∈ Z → θ ∈ Θ_set → IsFOMTrajectory T θ K z →
        ‖WithLp.toLp 2 (z K - z (K - 1))‖ ^ 2 ≤ ε := by
  rw [isVerifiedWithin_iff]
  refine ⟨fun h z θ hz₀ hθ htraj ↦ ?_,
    fun h z₀ hz₀ θ hθ ↦ h (fun k ↦ (T θ)^[k] z₀) θ hz₀ hθ (isFOMTrajectory_iterate T θ K z₀)⟩
  rw [eq_iterate_of_isFOMTrajectory htraj K le_rfl,
    eq_iterate_of_isFOMTrajectory htraj (K - 1) (Nat.sub_le K 1)]
  exact h (z 0) hz₀ θ hθ

/-- `IsVerifiedWithin T Z Θ_set K ε` implies `BddAbove` of the `(VP)` objective image. -/
theorem bddAbove_vpResidualSq_of_isVerifiedWithin {T : Θ → (d → ℝ) → (d → ℝ)} {Z : Set (d → ℝ)}
    {Θ_set : Set Θ} {K : ℕ} {ε : ℝ} (h : IsVerifiedWithin T Z Θ_set K ε) :
    BddAbove (vpResidualSq T K '' (Z ×ˢ Θ_set)) :=
  ⟨ε, by rintro r ⟨⟨z₀, θ⟩, ⟨hz₀, hθ⟩, rfl⟩; exact h z₀ hz₀ θ hθ⟩

/-- Exact equivalence between `IsVerifiedWithin` and `vpOptVal T Z Θ_set K ≤ ε` when `Z ×ˢ Θ_set` is
nonempty and the `(VP)` objective image is bounded above. -/
theorem isVerifiedWithin_iff_vpOptVal_le {T : Θ → (d → ℝ) → (d → ℝ)} {Z : Set (d → ℝ)}
    {Θ_set : Set Θ} {K : ℕ} (hne : (Z ×ˢ Θ_set).Nonempty)
    (hbdd : BddAbove (vpResidualSq T K '' (Z ×ˢ Θ_set))) (ε : ℝ) :
    IsVerifiedWithin T Z Θ_set K ε ↔ vpOptVal T Z Θ_set K ≤ ε := by
  rw [vpOptVal_def, isVerifiedWithin_iff]
  refine ⟨fun h ↦ csSup_le (hne.image _) ?_,
    fun hle z₀ hz₀ θ hθ ↦ (le_csSup hbdd ⟨(z₀, θ), ⟨hz₀, hθ⟩, rfl⟩).trans hle⟩
  rintro r ⟨⟨z₀, θ⟩, ⟨hz₀, hθ⟩, rfl⟩; exact h z₀ hz₀ θ hθ

/-- Strict-threshold sufficiency: `vpOptVal T Z Θ_set K < ε` implies strict `< ε` residual bounds
and `IsVerifiedWithin T Z Θ_set K ε` whenever the `(VP)` objective image is bounded above. -/
theorem isVerifiedWithin_of_vpOptVal_lt {T : Θ → (d → ℝ) → (d → ℝ)} {Z : Set (d → ℝ)}
    {Θ_set : Set Θ} {K : ℕ} {ε : ℝ} (hbdd : BddAbove (vpResidualSq T K '' (Z ×ˢ Θ_set)))
    (hlt : vpOptVal T Z Θ_set K < ε) :
    (∀ z₀ ∈ Z, ∀ θ ∈ Θ_set, ‖WithLp.toLp 2 ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀)‖ ^ 2 < ε) ∧
      IsVerifiedWithin T Z Θ_set K ε := by
  have hstrict : ∀ z₀ ∈ Z, ∀ θ ∈ Θ_set,
      ‖WithLp.toLp 2 ((T θ)^[K] z₀ - (T θ)^[K - 1] z₀)‖ ^ 2 < ε := fun z₀ hz₀ θ hθ ↦
    (le_csSup hbdd ⟨(z₀, θ), ⟨hz₀, hθ⟩, rfl⟩).trans_lt hlt
  exact ⟨hstrict, fun z₀ hz₀ θ hθ ↦ (hstrict z₀ hz₀ θ hθ).le⟩

end NormAndVP

section OperatorChain
variable {Θ α : Type*}

/-- Operator-chain composition `(S_θ^1 ∘ S_θ^2 ∘ ⋯ ∘ S_θ^l)(z)` via right fold over `ops`. -/
def operatorChain (ops : List (Θ → α → α)) (θ : Θ) (z : α) : α :=
  ops.foldr (fun S acc ↦ S θ acc) z
lemma operatorChain_def (ops : List (Θ → α → α)) (θ : Θ) (z : α) :
    operatorChain ops θ z = ops.foldr (fun S acc ↦ S θ acc) z := rfl
@[simp, grind =] lemma operatorChain_nil (θ : Θ) (z : α) :
    operatorChain ([] : List (Θ → α → α)) θ z = z := rfl
@[simp, grind =] lemma operatorChain_cons (S : Θ → α → α) (ops : List (Θ → α → α)) (θ : Θ)
    (z : α) : operatorChain (S :: ops) θ z = S θ (operatorChain ops θ z) := rfl

/-- Concatenation of operator chains corresponds to sequential functional composition. -/
@[simp, grind =] theorem operatorChain_append (ops₁ ops₂ : List (Θ → α → α)) (θ : Θ) (z : α) :
    operatorChain (ops₁ ++ ops₂) θ z = operatorChain ops₁ θ (operatorChain ops₂ θ z) := by
  induction ops₁ with
  | nil => rfl
  | cons S ops ih => simp [ih]

/-- Intermediate-iterate decomposition of a non-empty operator chain `S :: ops`. -/
theorem eq_operatorChain_cons_iff (S : Θ → α → α) (ops : List (Θ → α → α)) (θ : Θ) (x y : α) :
    y = operatorChain (S :: ops) θ x ↔ ∃ w : α, w = operatorChain ops θ x ∧ y = S θ w :=
  ⟨fun hy ↦ ⟨operatorChain ops θ x, rfl, hy⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩

end OperatorChain
end VerificationProblem

/-! ### 3. Primitive Affine and Element-Wise Maximum Steps -/

section PrimitiveSteps

section AffineRel
variable {k d d₁ n : Type*} [Fintype d] [Fintype d₁] [Fintype n]

/-- Primitive affine-step relation `D *ᵥ y = A *ᵥ x + B *ᵥ q`. -/
def IsAffineStep (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ) (B : Matrix k n ℝ) (q : n → ℝ)
    (x : d₁ → ℝ) (y : d → ℝ) : Prop := D *ᵥ y = A *ᵥ x + B *ᵥ q
lemma isAffineStep_def (D : Matrix k d ℝ) (A : Matrix k d₁ ℝ) (B : Matrix k n ℝ) (q : n → ℝ)
    (x : d₁ → ℝ) (y : d → ℝ) : IsAffineStep D A B q x y = (D *ᵥ y = A *ᵥ x + B *ᵥ q) := rfl
@[simp, grind =] lemma isAffineStep_iff {D : Matrix k d ℝ} {A : Matrix k d₁ ℝ}
    {B : Matrix k n ℝ} {q : n → ℝ} {x : d₁ → ℝ} {y : d → ℝ} :
    IsAffineStep D A B q x y ↔ D *ᵥ y = A *ᵥ x + B *ᵥ q := Iff.rfl

end AffineRel

section AffineOp
variable {d d₁ n : Type*} [Fintype d] [DecidableEq d] [Fintype d₁] [Fintype n]

/-- Explicit inverse affine-step operator `D⁻¹ *ᵥ (A *ᵥ x + B *ᵥ q)`. -/
noncomputable def affineStepOp (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ)
    (q : n → ℝ) (x : d₁ → ℝ) : d → ℝ := D⁻¹ *ᵥ (A *ᵥ x + B *ᵥ q)
lemma affineStepOp_def (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ) (q : n → ℝ)
    (x : d₁ → ℝ) : affineStepOp D A B q x = D⁻¹ *ᵥ (A *ᵥ x + B *ᵥ q) := rfl
@[simp, grind =] lemma affineStepOp_apply (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d n ℝ) (q : n → ℝ) (x : d₁ → ℝ) (i : d) :
    affineStepOp D A B q x i = (D⁻¹ *ᵥ (A *ᵥ x + B *ᵥ q)) i := rfl
@[simp] lemma affineStepOp_one (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ) (q : n → ℝ) (x : d₁ → ℝ) :
    affineStepOp (1 : Matrix d d ℝ) A B q x = A *ᵥ x + B *ᵥ q := by simp [affineStepOp_def]

/-- When `IsUnit D.det`, `IsAffineStep D A B q x y` holds iff `y = affineStepOp D A B q x`. -/
theorem isAffineStep_iff_eq_affineStepOp {D : Matrix d d ℝ} (hD : IsUnit D.det)
    (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ) (q : n → ℝ) (x : d₁ → ℝ) (y : d → ℝ) :
    IsAffineStep D A B q x y ↔ y = affineStepOp D A B q x := by
  rw [isAffineStep_iff, affineStepOp_def]; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hmul := congrArg (D⁻¹ *ᵥ ·) hy
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul D hD, one_mulVec] at hmul
  · rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv D hD, one_mulVec]

/-- Unique solvability of `IsAffineStep D A B q x y` whenever `IsUnit D.det`. -/
theorem existsUnique_isAffineStep {D : Matrix d d ℝ} (hD : IsUnit D.det)
    (A : Matrix d d₁ ℝ) (B : Matrix d n ℝ) (q : n → ℝ) (x : d₁ → ℝ) :
    ∃! y : d → ℝ, IsAffineStep D A B q x y :=
  ⟨affineStepOp D A B q x, (isAffineStep_iff_eq_affineStepOp hD A B q x _).mpr rfl,
    fun _ hy ↦ (isAffineStep_iff_eq_affineStepOp hD A B q x _).mp hy⟩

end AffineOp

section AffineRollout
variable {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]

/-- Trajectory rollout for iteration-varying affine steps `D^k y = A^k x + B^k q`. -/
noncomputable def affineTrajectoryRollout (D : ℕ → Matrix d d ℝ) (A : ℕ → Matrix d d ℝ)
    (B : ℕ → Matrix d n ℝ) (q : n → ℝ) (z₀ : d → ℝ) : ℕ → d → ℝ
  | 0 => z₀
  | k + 1 => affineStepOp (D k) (A k) (B k) q (affineTrajectoryRollout D A B q z₀ k)
@[simp, grind =] lemma affineTrajectoryRollout_zero (D : ℕ → Matrix d d ℝ)
    (A : ℕ → Matrix d d ℝ) (B : ℕ → Matrix d n ℝ) (q : n → ℝ) (z₀ : d → ℝ) :
    affineTrajectoryRollout D A B q z₀ 0 = z₀ := rfl
@[simp, grind =] lemma affineTrajectoryRollout_succ (D : ℕ → Matrix d d ℝ)
    (A : ℕ → Matrix d d ℝ) (B : ℕ → Matrix d n ℝ) (q : n → ℝ) (z₀ : d → ℝ) (k : ℕ) :
    affineTrajectoryRollout D A B q z₀ (k + 1) =
      affineStepOp (D k) (A k) (B k) q (affineTrajectoryRollout D A B q z₀ k) := rfl

/-- Characterization of a `K`-step varying-coefficient affine trajectory when each `D k` (`k < K`)
has invertible determinant. -/
theorem forall_isAffineStep_iff_eq_affineTrajectoryRollout {D : ℕ → Matrix d d ℝ}
    (A : ℕ → Matrix d d ℝ) (B : ℕ → Matrix d n ℝ) (q : n → ℝ) {K : ℕ}
    (hD : ∀ k < K, IsUnit (D k).det) {z : ℕ → d → ℝ} {z₀ : d → ℝ} (hz₀ : z 0 = z₀) :
    (∀ k < K, IsAffineStep (D k) (A k) (B k) q (z k) (z (k + 1))) ↔
      ∀ k ≤ K, z k = affineTrajectoryRollout D A B q z₀ k := by
  refine ⟨fun hstep k hk ↦ ?_, fun heq k hk ↦ ?_⟩
  · induction k with
    | zero => exact hz₀
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      rw [(isAffineStep_iff_eq_affineStepOp (hD k hk_lt) (A k) (B k) q (z k) (z (k + 1))).mp
          (hstep k hk_lt),
        ih (Nat.le_of_succ_le hk), affineTrajectoryRollout_succ]
  · rw [heq k (Nat.le_of_lt hk), heq (k + 1) (Nat.succ_le_of_lt hk), affineTrajectoryRollout_succ]
    exact (isAffineStep_iff_eq_affineStepOp (hD k hk) (A k) (B k) q _ _).mpr rfl

end AffineRollout

/-- Parametric element-wise maximum characterization reusing `Optimization.vecMax`. -/
theorem eq_vecMax_param_iff {Θ d : Type*} [Fintype d] {l : Θ → d → ℝ} {θ : Θ} {x y : d → ℝ} :
    y = Optimization.vecMax x (l θ) ↔
      (∀ i, l θ i ≤ y i ∧ x i ≤ y i) ∧ (y - l θ) ⬝ᵥ (y - x) = 0 := by
  rw [Optimization.vecMax_def]; exact Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero

end PrimitiveSteps

/-! ### 4. Gradient, Nesterov Momentum, and Proximal Operators (Including Quadratic Prox Repair) -/

section GradientAndMomentum

section MatricesOnly
variable {d : Type*} [DecidableEq d]

/-- Block state-transition matrix `[[0, 1 - t • P], [-β • 1, (1 + β) • (1 - t • P)]]` for Nesterov
momentum on `(w, r)`. -/
def nesterovMatA (P : Matrix d d ℝ) (t β : ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.fromBlocks 0 (1 - t • P) (-β • 1) ((1 + β) • (1 - t • P))
lemma nesterovMatA_def (P : Matrix d d ℝ) (t β : ℝ) :
    nesterovMatA P t β = Matrix.fromBlocks 0 (1 - t • P) (-β • 1) ((1 + β) • (1 - t • P)) := rfl
@[simp, grind =] lemma nesterovMatA_inl_inl (P : Matrix d d ℝ) (t β : ℝ) (i j : d) :
    nesterovMatA P t β (Sum.inl i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma nesterovMatA_inl_inr (P : Matrix d d ℝ) (t β : ℝ) (i j : d) :
    nesterovMatA P t β (Sum.inl i) (Sum.inr j) = (1 - t • P) i j := rfl
@[simp, grind =] lemma nesterovMatA_inr_inl (P : Matrix d d ℝ) (t β : ℝ) (i j : d) :
    nesterovMatA P t β (Sum.inr i) (Sum.inl j) = (-β • (1 : Matrix d d ℝ)) i j := rfl
@[simp, grind =] lemma nesterovMatA_inr_inr (P : Matrix d d ℝ) (t β : ℝ) (i j : d) :
    nesterovMatA P t β (Sum.inr i) (Sum.inr j) = ((1 + β) • (1 - t • P)) i j := rfl

/-- Stacked parameter-input matrix `[[-t • 1], [(-t * (1 + β)) • 1]]` for Nesterov momentum. -/
def nesterovMatB (t β : ℝ) : Matrix (d ⊕ d) d ℝ :=
  Matrix.fromRows (-t • (1 : Matrix d d ℝ)) ((-t * (1 + β)) • (1 : Matrix d d ℝ))
lemma nesterovMatB_def (t β : ℝ) : nesterovMatB (d := d) t β =
    Matrix.fromRows (-t • (1 : Matrix d d ℝ)) ((-t * (1 + β)) • (1 : Matrix d d ℝ)) := rfl
@[simp, grind =] lemma nesterovMatB_inl (t β : ℝ) (i j : d) :
    nesterovMatB t β (Sum.inl i) j = (-t • (1 : Matrix d d ℝ)) i j := rfl
@[simp, grind =] lemma nesterovMatB_inr (t β : ℝ) (i j : d) :
    nesterovMatB t β (Sum.inr i) j = ((-t * (1 + β)) • (1 : Matrix d d ℝ)) i j := rfl

end MatricesOnly

section WithFintype
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Gradient-descent step `(1 - t • P) *ᵥ x - t • q` for the quadratic gradient `P *ᵥ x + q`. -/
def gradStepVec (P : Matrix d d ℝ) (t : ℝ) (q x : d → ℝ) : d → ℝ := (1 - t • P) *ᵥ x - t • q
lemma gradStepVec_def (P : Matrix d d ℝ) (t : ℝ) (q x : d → ℝ) :
    gradStepVec P t q x = (1 - t • P) *ᵥ x - t • q := rfl
@[simp, grind =] lemma gradStepVec_apply (P : Matrix d d ℝ) (t : ℝ) (q x : d → ℝ) (i : d) :
    gradStepVec P t q x i = ((1 - t • P) *ᵥ x) i - t * q i := rfl

/-- Gradient-descent form `x - t • (P *ᵥ x + q)` of `gradStepVec P t q x`. -/
theorem gradStepVec_eq_sub_smul_grad (P : Matrix d d ℝ) (t : ℝ) (q x : d → ℝ) :
    gradStepVec P t q x = x - t • (P *ᵥ x + q) := by
  rw [gradStepVec_def, sub_mulVec, one_mulVec, smul_mulVec, smul_add]; abel

/-- `gradStepVec P t q x` equals `affineStepOp 1 (1 - t • P) (-t • 1) q x`. -/
theorem gradStepVec_eq_affineStepOp (P : Matrix d d ℝ) (t : ℝ) (q x : d → ℝ) :
    gradStepVec P t q x = affineStepOp 1 (1 - t • P) (-t • 1) q x := by
  rw [affineStepOp_one, gradStepVec_def, smul_mulVec, neg_smul, one_mulVec, sub_eq_add_neg]

/-- Equivalence between `IsAffineStep 1 (1 - t • P) (-t • 1) q x y` and `y = gradStepVec P t q x`.
-/
theorem isAffineStep_gradStep_iff (P : Matrix d d ℝ) (t : ℝ) (q x y : d → ℝ) :
    IsAffineStep 1 (1 - t • P) (-t • 1) q x y ↔ y = gradStepVec P t q x := by
  rw [isAffineStep_iff_eq_affineStepOp (by simp : IsUnit (1 : Matrix d d ℝ).det),
    ← gradStepVec_eq_affineStepOp]

/-- Exact equivalence between the affine-step encoding on `(w, r) ↦ (w', r')` and Nesterov's
two-stage momentum equations `w' = (1 - t • P) *ᵥ r - t • q` and `r' = (1 + β) • w' - β • w`. -/
theorem isAffineStep_nesterov_iff (P : Matrix d d ℝ) (t β : ℝ) (q w r w' r' : d → ℝ) :
    IsAffineStep 1 (nesterovMatA P t β) (nesterovMatB t β) q (Sum.elim w r) (Sum.elim w' r') ↔
      w' = (1 - t • P) *ᵥ r - t • q ∧ r' = (1 + β) • w' - β • w := by
  rw [isAffineStep_iff, one_mulVec, nesterovMatA_def, nesterovMatB_def, fromBlocks_mulVec,
    fromRows_mulVec]
  have hsum : ∀ (a₁ a₂ b₁ b₂ : d → ℝ),
      Sum.elim w' r' = Sum.elim a₁ a₂ + Sum.elim b₁ b₂ ↔ w' = a₁ + b₁ ∧ r' = a₂ + b₂ :=
    fun a₁ a₂ b₁ b₂ ↦ ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun i ↦ congrFun h (Sum.inr i)⟩,
      fun ⟨hw, hr⟩ ↦ by ext (i | i) <;> [exact congrFun hw i; exact congrFun hr i]⟩
  rw [hsum]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, smul_mulVec, one_mulVec]
  refine ⟨fun ⟨hw', hr'⟩ ↦ ⟨by rw [hw', neg_smul, ← sub_eq_add_neg], ?_⟩,
    fun ⟨hw', hr'⟩ ↦ ⟨by rw [hw', neg_smul, ← sub_eq_add_neg], ?_⟩⟩ <;>
  · ext i; have hwi := congrFun hw' i; have hri := congrFun hr' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hwi hri ⊢
    rw [hri, hwi]; ring

end WithFintype
end GradientAndMomentum

section ProximalOperators

private lemma neg_max_neg_eq_min (a b : ℝ) : -max (-a) (-b) = min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
  · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]

private lemma eq_of_sub_dotProduct_self_nonpos {d : Type*} [Fintype d] {x y : d → ℝ}
    (h : (x - y) ⬝ᵥ (x - y) ≤ 0) : x = y := by
  have hnn : ∀ i ∈ (Finset.univ : Finset d), 0 ≤ (x i - y i) * (x i - y i) :=
    fun _ _ ↦ mul_self_nonneg _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h (Finset.sum_nonneg hnn))
  ext i; exact sub_eq_zero.mp (mul_self_eq_zero.mp (hzero i (Finset.mem_univ i)))

section PointwiseOps
variable {d : Type*}

/-- Difference-of-maxima soft-thresholding operator `vecMax v λ - vecMax (-v) λ`. -/
def softThresholdMax (v : d → ℝ) (lam : ℝ) : d → ℝ :=
  Optimization.vecMax v (fun _ ↦ lam) - Optimization.vecMax (-v) (fun _ ↦ lam)
lemma softThresholdMax_def (v : d → ℝ) (lam : ℝ) : softThresholdMax v lam =
    Optimization.vecMax v (fun _ ↦ lam) - Optimization.vecMax (-v) (fun _ ↦ lam) := rfl
@[simp, grind =] lemma softThresholdMax_apply (v : d → ℝ) (lam : ℝ) (i : d) :
    softThresholdMax v lam i = max (v i) lam - max (-v i) lam := by simp [softThresholdMax_def]

/-- Positive-part decomposition `softThresholdMax v lam i = max (v i - lam) 0 - max (-v i - lam) 0`,
holding unconditionally for all `v : d → ℝ` and `lam : ℝ`. -/
theorem softThresholdMax_eq_posPart_sub (v : d → ℝ) (lam : ℝ) (i : d) :
    softThresholdMax v lam i = max (v i - lam) 0 - max (-v i - lam) 0 := by
  rw [softThresholdMax_apply]
  have hmax : ∀ a : ℝ, max a lam = max (a - lam) 0 + lam := fun a ↦ by
    rcases le_total lam a with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  rw [hmax (v i), hmax (-v i)]; ring

/-- Identification of `softThresholdMax v lam i` with `Real.softThreshold lam (v i)`. -/
theorem softThresholdMax_apply_eq_softThreshold (v : d → ℝ) (lam : ℝ) (i : d) :
    softThresholdMax v lam i = Real.softThreshold lam (v i) := by
  rw [softThresholdMax_eq_posPart_sub, Real.softThreshold_def]

/-- Nested element-wise maximum box-clipping operator `vecMax (-vecMax (-v) (-u)) l`. -/
def boxClip (l u v : d → ℝ) : d → ℝ := Optimization.vecMax (-Optimization.vecMax (-v) (-u)) l
lemma boxClip_def (l u v : d → ℝ) :
    boxClip l u v = Optimization.vecMax (-Optimization.vecMax (-v) (-u)) l := rfl
@[simp, grind =] lemma boxClip_apply (l u v : d → ℝ) (i : d) :
    boxClip l u v i = max (min (v i) (u i)) (l i) := by
  rw [boxClip_def, Optimization.vecMax_apply, Pi.neg_apply, Optimization.vecMax_apply,
    Pi.neg_apply, Pi.neg_apply, neg_max_neg_eq_min]

/-- When `l ≤ u`, `min (u i) (max (v i) (l i))` coincides with `boxClip l u v i`. -/
theorem min_max_eq_boxClip {l u : d → ℝ} (hlu : ∀ i, l i ≤ u i) (v : d → ℝ) (i : d) :
    min (u i) (max (v i) (l i)) = boxClip l u v i := by
  rw [boxClip_apply]; have hi := hlu i
  rcases le_total (v i) (l i) with hvl | hlv
  · rw [max_eq_right hvl, min_eq_right hi, min_eq_left (hvl.trans hi), max_eq_right hvl]
  · rcases le_total (v i) (u i) with hvu | huv
    · rw [max_eq_left hlv, min_eq_right hvu, min_eq_left hvu, max_eq_left hlv]
    · rw [max_eq_left hlv, min_eq_left huv, min_eq_right huv, max_eq_left hi]

/-- Identification of `boxClip l u v` with `BoxProjection.extendedEuclideanBoxProj` on finite
bounds `(l i : EReal)` and `(u i : EReal)`. -/
theorem extendedEuclideanBoxProj_coe_coe_eq_boxClip (l u v : d → ℝ) :
    (BoxProjection.extendedEuclideanBoxProj (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))
        (WithLp.toLp 2 v)).ofLp = boxClip l u v := by
  ext i
  change BoxProjection.extendedEuclideanBoxProj (fun j ↦ (l j : EReal)) (fun j ↦ (u j : EReal))
      (WithLp.toLp 2 v) i = boxClip l u v i
  rw [BoxProjection.extendedEuclideanBoxProj_apply, BoxProjection.extendedScalarBoxProj_coe_coe,
    boxClip_apply]

end PointwiseOps

section FiniteProx
variable {d : Type*} [Fintype d]

/-- Coordinate proximal minimizer predicate `y ∈ argmin_v (f v + (1/2) ‖v - x‖_2^2)` on `d → ℝ`. -/
def IsCoordProxMin (f : (d → ℝ) → ℝ) (x y : d → ℝ) : Prop :=
  ∀ v : d → ℝ, f y + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (y - x)) ≤ f v + (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x))
lemma isCoordProxMin_def (f : (d → ℝ) → ℝ) (x y : d → ℝ) : IsCoordProxMin f x y = ∀ v : d → ℝ,
    f y + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (y - x)) ≤ f v + (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x)) := rfl
@[simp, grind =] lemma isCoordProxMin_iff {f : (d → ℝ) → ℝ} {x y : d → ℝ} :
    IsCoordProxMin f x y ↔ ∀ v : d → ℝ,
      f y + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (y - x)) ≤ f v + (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x)) := Iff.rfl

/-- Indicator-function proximal minimizer (Euclidean projection) predicate onto `C : Set (d → ℝ)`.
-/
def IsSetProxMin (C : Set (d → ℝ)) (x y : d → ℝ) : Prop :=
  y ∈ C ∧ ∀ v ∈ C, (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (y - x)) ≤ (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x))
lemma isSetProxMin_def (C : Set (d → ℝ)) (x y : d → ℝ) : IsSetProxMin C x y =
    (y ∈ C ∧
      ∀ v ∈ C, (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (y - x)) ≤ (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x))) := rfl
@[simp, grind =] lemma isSetProxMin_iff {C : Set (d → ℝ)} {x y : d → ℝ} : IsSetProxMin C x y ↔
    y ∈ C ∧ ∀ v ∈ C, (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (y - x)) ≤ (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x)) :=
  Iff.rfl

/-- Unique global optimality of `softThresholdMax x lam` for `ℓ₁`-norm proximal minimization when
`0 ≤ lam`. -/
theorem isCoordProxMin_l1_iff_eq_softThresholdMax {lam : ℝ} (hlam : 0 ≤ lam) (x y : d → ℝ) :
    IsCoordProxMin (fun u ↦ lam * ∑ i : d, |u i|) x y ↔ y = softThresholdMax x lam := by
  have hgap : ∀ v : d → ℝ,
      (lam * ∑ i : d, |softThresholdMax x lam i|) +
        (1 / 2 : ℝ) * ((softThresholdMax x lam - x) ⬝ᵥ (softThresholdMax x lam - x)) +
        (1 / 2 : ℝ) * ((v - softThresholdMax x lam) ⬝ᵥ (v - softThresholdMax x lam)) ≤
      (lam * ∑ i : d, |v i|) + (1 / 2 : ℝ) * ((v - x) ⬝ᵥ (v - x)) := fun v ↦ by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsc := Real.proximal_gap_softThreshold hlam (x i) (v i)
    rw [← softThresholdMax_apply_eq_softThreshold x lam i] at hsc
    linarith [sq (x i - softThresholdMax x lam i), sq (softThresholdMax x lam i - x i),
      sq (v i - softThresholdMax x lam i), sq (x i - v i), sq (v i - x i)]
  rw [isCoordProxMin_iff]; refine ⟨fun hmin ↦ ?_, fun hy ↦ ?_⟩
  · exact eq_of_sub_dotProduct_self_nonpos (by linarith [hmin (softThresholdMax x lam), hgap y])
  · rw [hy]; intro v
    have hsq : 0 ≤ (1 / 2 : ℝ) *
        ((v - softThresholdMax x lam) ⬝ᵥ (v - softThresholdMax x lam)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    linarith [hgap v]

/-- Equivalence between the two-auxiliary `‖x‖₁` complementarity system and `softThresholdMax`. -/
theorem exists_l1ProxConstraints_iff_eq_softThresholdMax (v z : d → ℝ) (lam : ℝ) :
    (∃ y w : d → ℝ,
      (∀ i, lam ≤ y i ∧ v i ≤ y i) ∧ (y - fun _ ↦ lam) ⬝ᵥ (y - v) = 0 ∧
      (∀ i, lam ≤ w i ∧ -v i ≤ w i) ∧ (w - fun _ ↦ lam) ⬝ᵥ (w + v) = 0 ∧
      z = y - w) ↔ z = softThresholdMax v lam := by
  constructor
  · rintro ⟨y, w, hy_le, hy_dot, hw_le, hw_dot, rfl⟩
    have hy : y = Optimization.vecMax v (fun _ ↦ lam) :=
      (Optimization.vecMax_def v _).trans
        (Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mpr ⟨hy_le, hy_dot⟩).symm |>.symm
    have hw_sub : w + v = w - (-v) := (sub_neg_eq_add w v).symm
    have hw : w = Optimization.vecMax (-v) (fun _ ↦ lam) := by
      rw [Optimization.vecMax_def]
      exact Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mpr ⟨hw_le, hw_sub ▸ hw_dot⟩
    rw [softThresholdMax_def, hy, hw]
  · rintro rfl
    obtain ⟨hy_le, hy_dot⟩ := Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mp
      (Optimization.vecMax_def v (fun _ ↦ lam))
    obtain ⟨hw_le, hw_dot⟩ := Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mp
      (Optimization.vecMax_def (-v) (fun _ ↦ lam))
    have hw_add : Optimization.vecMax (-v) (fun _ ↦ lam) - (-v) =
        Optimization.vecMax (-v) (fun _ ↦ lam) + v := sub_neg_eq_add _ _
    exact ⟨Optimization.vecMax v (fun _ ↦ lam), Optimization.vecMax (-v) (fun _ ↦ lam),
      hy_le, hy_dot, hw_le, hw_add ▸ hw_dot, rfl⟩

/-- Under `BoxProjection.IsExtendedBox l u`, `IsSetProxMin` onto `extendedBox l u` is uniquely
attained at `BoxProjection.extendedEuclideanBoxProj l u (WithLp.toLp 2 v)`. -/
theorem isSetProxMin_extendedBox_iff_eq_extendedEuclideanBoxProj {l u : d → EReal}
    (hlu : BoxProjection.IsExtendedBox l u) (v z : d → ℝ) :
    IsSetProxMin {w : d → ℝ | WithLp.toLp 2 w ∈ BoxProjection.extendedBox l u} v z ↔
      WithLp.toLp 2 z = BoxProjection.extendedEuclideanBoxProj l u (WithLp.toLp 2 v) := by
  let p : EuclideanSpace ℝ d := BoxProjection.extendedEuclideanBoxProj l u (WithLp.toLp 2 v)
  have hp_mem : p ∈ BoxProjection.extendedBox l u :=
    BoxProjection.extendedEuclideanBoxProj_mem hlu (WithLp.toLp 2 v)
  have hp_vi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj hlu
    (WithLp.toLp 2 v)).2
  have hgap : ∀ w : d → ℝ, WithLp.toLp 2 w ∈ BoxProjection.extendedBox l u →
      (p.ofLp - v) ⬝ᵥ (p.ofLp - v) + (w - p.ofLp) ⬝ᵥ (w - p.ofLp) ≤ (w - v) ⬝ᵥ (w - v) := by
    intro w hw; have hvi := hp_vi (WithLp.toLp 2 w) hw
    have hinner : 0 ≤ (p.ofLp - v) ⬝ᵥ (w - p.ofLp) := by
      have heq : ⟪p - WithLp.toLp 2 v, WithLp.toLp 2 w - p⟫_ℝ = (p.ofLp - v) ⬝ᵥ (w - p.ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
          WithLp.ofLp_sub, Pi.sub_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rwa [← heq]
    have hid : (w - v) ⬝ᵥ (w - v) - (p.ofLp - v) ⬝ᵥ (p.ofLp - v) -
        (w - p.ofLp) ⬝ᵥ (w - p.ofLp) = 2 * ((p.ofLp - v) ⬝ᵥ (w - p.ofLp)) := by
      have hsplit : w - v = (w - p.ofLp) + (p.ofLp - v) := by abel
      rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (w - p.ofLp) (p.ofLp - v)]; ring
    linarith
  rw [isSetProxMin_iff]; refine ⟨fun ⟨hz_mem, hz_min⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hzp : z = p.ofLp :=
      eq_of_sub_dotProduct_self_nonpos (by linarith [hz_min p.ofLp hp_mem, hgap z hz_mem])
    exact congrArg (WithLp.toLp 2) hzp
  · have hz' : z = p.ofLp := congrArg WithLp.ofLp hz
    rw [hz']; refine ⟨hp_mem, fun w hw ↦ ?_⟩
    have hsq : 0 ≤ (w - p.ofLp) ⬝ᵥ (w - p.ofLp) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [hgap w hw]

/-- When `∀ i, l i ≤ u i`, `IsSetProxMin (Set.boxSet l u) v z` holds iff `z = boxClip l u v`. -/
theorem isSetProxMin_boxSet_iff_eq_boxClip {l u : d → ℝ} (hlu : ∀ i, l i ≤ u i) (v z : d → ℝ) :
    IsSetProxMin (Set.boxSet l u) v z ↔ z = boxClip l u v := by
  have hext : BoxProjection.IsExtendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) :=
    fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (hlu i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hset : {w : d → ℝ | WithLp.toLp 2 w ∈
      BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))} =
      Set.boxSet l u := by ext w; simp [BoxProjection.mem_extendedBox_iff, Set.mem_boxSet_iff]
  rw [← hset, isSetProxMin_extendedBox_iff_eq_extendedEuclideanBoxProj hext v z,
    ← extendedEuclideanBoxProj_coe_coe_eq_boxClip l u v]
  exact ⟨congrArg WithLp.ofLp, congrArg (WithLp.toLp 2)⟩

/-- Nonnegative-orthant complementarity `z = vecMax v 0 ↔ (∀ i, 0 ≤ z i ∧ v i ≤ z i) ∧ ...`. -/
theorem eq_vecMax_zero_iff_nonneg_and_dotProduct_eq_zero (v z : d → ℝ) :
    z = Optimization.vecMax v 0 ↔ (∀ i, 0 ≤ z i ∧ v i ≤ z i) ∧ z ⬝ᵥ (z - v) = 0 := by
  rw [Optimization.vecMax_def, Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero, sub_zero]; rfl

/-- Nonnegative-orthant indicator proximal minimization characterization `z = vecMax v 0`. -/
theorem isSetProxMin_nonneg_iff_eq_vecMax_zero (v z : d → ℝ) :
    IsSetProxMin {w : d → ℝ | ∀ i, 0 ≤ w i} v z ↔ z = Optimization.vecMax v 0 := by
  have hext : BoxProjection.IsExtendedBox (fun _ : d ↦ (0 : EReal)) (fun _ : d ↦ ⊤) :=
    fun _ ↦ ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
  have hset : {w : d → ℝ | WithLp.toLp 2 w ∈
      BoxProjection.extendedBox (fun _ : d ↦ (0 : EReal)) (fun _ : d ↦ ⊤)} =
      {w : d → ℝ | ∀ i, 0 ≤ w i} := by ext w; simp [BoxProjection.mem_extendedBox_iff]
  rw [← hset, isSetProxMin_extendedBox_iff_eq_extendedEuclideanBoxProj hext v z]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · ext i; simpa [BoxProjection.extendedEuclideanBoxProj_apply] using
      congrArg (fun u : EuclideanSpace ℝ d ↦ u i) hz
  · ext i
    rw [hz, BoxProjection.extendedEuclideanBoxProj_apply,
      BoxProjection.extendedScalarBoxProj_zero_top]
    exact Optimization.vecMax_apply v 0 i

/-- Unconditional equivalence between two-stage box complementarity constraints and
`z = fun i ↦ min (u i) (max (v i) (l i))` (holding even without `l ≤ u`). -/
theorem exists_boxProxConstraints_iff_eq_min_max (l u v z : d → ℝ) :
    (∃ y : d → ℝ,
      (∀ i, l i ≤ y i ∧ v i ≤ y i) ∧ (y - l) ⬝ᵥ (y - v) = 0 ∧
      (∀ i, z i ≤ u i ∧ z i ≤ y i) ∧ (u - z) ⬝ᵥ (y - z) = 0) ↔
      z = fun i ↦ min (u i) (max (v i) (l i)) := by
  have hmin : ∀ y : d → ℝ, ((∀ i, z i ≤ u i ∧ z i ≤ y i) ∧ (u - z) ⬝ᵥ (y - z) = 0) ↔
      z = fun i ↦ min (u i) (y i) := fun y ↦ by
    have hdot : (u - z) ⬝ᵥ (y - z) = (-z - -u) ⬝ᵥ (-z - -y) := by
      simp only [dotProduct, Pi.sub_apply, Pi.neg_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle : (∀ i, z i ≤ u i ∧ z i ≤ y i) ↔ ∀ i, (-u) i ≤ (-z) i ∧ (-y) i ≤ (-z) i :=
      forall_congr' fun _ ↦ ⟨fun h ↦ ⟨neg_le_neg h.1, neg_le_neg h.2⟩,
        fun h ↦ ⟨le_of_neg_le_neg h.1, le_of_neg_le_neg h.2⟩⟩
    rw [hle, hdot, ← Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero]
    refine ⟨fun hneg ↦ ?_, fun hz ↦ ?_⟩
    · ext i; simpa [neg_max_neg_eq_min, min_comm] using congrArg Neg.neg (congrFun hneg i)
    · ext i; rw [hz, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
        ← neg_max_neg_eq_min (u i) (y i), neg_neg, max_comm]
  constructor
  · rintro ⟨y, hy_le, hy_dot, hz_le, hz_dot⟩
    rw [(hmin y).mp ⟨hz_le, hz_dot⟩,
      Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mpr ⟨hy_le, hy_dot⟩]
  · rintro rfl
    let y : d → ℝ := fun i ↦ max (v i) (l i)
    obtain ⟨hy_le, hy_dot⟩ :=
      Optimization.eq_vecMax_iff_le_and_dotProduct_eq_zero.mp (rfl : y = fun i ↦ max (v i) (l i))
    exact ⟨y, hy_le, hy_dot, ((hmin y).mpr rfl).1, ((hmin y).mpr rfl).2⟩

/-- When `∀ i, l i ≤ u i`, the box complementarity constraints hold iff `z = boxClip l u v`. -/
theorem exists_boxProxConstraints_iff_eq_boxClip {l u : d → ℝ} (hlu : ∀ i, l i ≤ u i)
    (v z : d → ℝ) :
    (∃ y : d → ℝ,
      (∀ i, l i ≤ y i ∧ v i ≤ y i) ∧ (y - l) ⬝ᵥ (y - v) = 0 ∧
      (∀ i, z i ≤ u i ∧ z i ≤ y i) ∧ (u - z) ⬝ᵥ (y - z) = 0) ↔ z = boxClip l u v := by
  rw [exists_boxProxConstraints_iff_eq_min_max,
    show (fun i ↦ min (u i) (max (v i) (l i))) = boxClip l u v from
      funext fun i ↦ min_max_eq_boxClip hlu v i]

end FiniteProx

section QuadraticProx

/-- If `P : Matrix d d ℝ` is positive semidefinite, then `1 + P` is positive definite. -/
theorem posDef_one_add_of_posSemidef {d : Type*} [DecidableEq d] {P : Matrix d d ℝ}
    (hP : P.PosSemidef) : (1 + P).PosDef := Matrix.PosDef.one.add_posSemidef hP

section QuadFinite
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- If `P : Matrix d d ℝ` is positive semidefinite, then `(1 + P).det` is a unit. -/
theorem isUnit_det_one_add_of_posSemidef {P : Matrix d d ℝ} (hP : P.PosSemidef) :
    IsUnit (1 + P).det :=
  ((1 + P).isUnit_iff_isUnit_det).mp (posDef_one_add_of_posSemidef hP).isUnit

private lemma quad_prox_obj_eq_qpObj (P : Matrix d d ℝ) (q x u : d → ℝ) (c : ℝ) :
    ((1 / 2 : ℝ) * (u ⬝ᵥ (P *ᵥ u)) + q ⬝ᵥ u + c) + (1 / 2 : ℝ) * ((u - x) ⬝ᵥ (u - x)) =
      Optimization.qpObj (1 + P) (q - x) u + (c + (1 / 2 : ℝ) * (x ⬝ᵥ x)) := by
  rw [Optimization.qpObj_def, add_mulVec, one_mulVec, dotProduct_add, sub_dotProduct,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm u x]; ring

private lemma one_add_smul_mulVec_eq_iff {c : ℝ} (hc : c ≠ 0) (A : Matrix d d ℝ) (z rhs : d → ℝ) :
    (1 + c • A) *ᵥ z = rhs ↔ (A + c⁻¹ • (1 : Matrix d d ℝ)) *ᵥ z = c⁻¹ • rhs := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (c⁻¹ • ·) h; ext i; have hi := congrFun hmul i
    simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      at hi ⊢
    field_simp [hc] at hi ⊢; linarith
  · have hmul := congrArg (c • ·) h; ext i; have hi := congrFun hmul i
    simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      at hi ⊢
    field_simp [hc] at hi ⊢; linarith

/-- Exact linear-system characterization `(1 + P) *ᵥ y = x - q` of the unit-step quadratic proximal
minimizer for `u ↦ (1/2) (u ⬝ᵥ (P *ᵥ u)) + q ⬝ᵥ u + c` under `P.PosSemidef`. -/
theorem isCoordProxMin_quad_iff_mulVec_eq {P : Matrix d d ℝ} (hP : P.PosSemidef)
    (q : d → ℝ) (c : ℝ) (x y : d → ℝ) :
    IsCoordProxMin (fun u ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (P *ᵥ u)) + q ⬝ᵥ u + c) x y ↔
      (1 + P) *ᵥ y = x - q := by
  have hPD : (1 + P).PosDef := posDef_one_add_of_posSemidef hP
  have hdet : IsUnit (1 + P).det := isUnit_det_one_add_of_posSemidef hP
  have hmin_iff : IsCoordProxMin (fun u ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (P *ᵥ u)) + q ⬝ᵥ u + c) x y ↔
      IsMinOn (Optimization.qpObj (1 + P) (q - x)) Set.univ y := by
    rw [isCoordProxMin_iff, isMinOn_univ_iff]; exact forall_congr' fun v ↦ by
      rw [quad_prox_obj_eq_qpObj P q x y c, quad_prox_obj_eq_qpObj P q x v c]
      exact add_le_add_iff_right _
  rw [hmin_iff]; refine ⟨fun hmin ↦ ?_, fun heq ↦ ?_⟩
  · rw [Optimization.eq_qpUnconstrainedMin_of_isMin hPD hmin, Optimization.qpUnconstrainedMin_def,
      mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv (1 + P) hdet, one_mulVec, neg_sub]
  · have hmul := congrArg ((1 + P)⁻¹ *ᵥ ·) heq
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul (1 + P) hdet, one_mulVec] at hmul
    have hy : y = Optimization.qpUnconstrainedMin (1 + P) (q - x) := by
      rw [Optimization.qpUnconstrainedMin_def, hmul, ← mulVec_neg, neg_sub]
    rw [hy]; exact Optimization.isMin_qpUnconstrainedMin hPD (q - x)

/-- Closed-form inverse characterization `y = (1 + P)⁻¹ *ᵥ (x - q)` under `P.PosSemidef`. -/
theorem isCoordProxMin_quad_iff_eq_inv_mulVec {P : Matrix d d ℝ} (hP : P.PosSemidef)
    (q : d → ℝ) (c : ℝ) (x y : d → ℝ) :
    IsCoordProxMin (fun u ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (P *ᵥ u)) + q ⬝ᵥ u + c) x y ↔
      y = (1 + P)⁻¹ *ᵥ (x - q) := by
  rw [isCoordProxMin_quad_iff_mulVec_eq hP q c x y]
  have haff := isAffineStep_iff_eq_affineStepOp (isUnit_det_one_add_of_posSemidef hP)
    (1 : Matrix d d ℝ) (-1 : Matrix d d ℝ) q x y
  rwa [isAffineStep_iff, affineStepOp_def, one_mulVec, neg_mulVec, one_mulVec,
    ← sub_eq_add_neg] at haff

/-- Sharp repaired proximal characterization `(1 + (2 * lam) • A) *ᵥ z = v - lam • b` for
`f(x) = xᵀ A x + bᵀ x` when `0 ≤ lam` and `A.PosSemidef`. -/
theorem isCoordProxMin_scaledQuad_iff_mulVec_eq {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b v z : d → ℝ) :
    IsCoordProxMin (fun x ↦ lam * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)) v z ↔
      (1 + (2 * lam) • A) *ᵥ z = v - lam • b := by
  have hfun : (fun x : d → ℝ ↦ lam * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)) =
      (fun u : d → ℝ ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (((2 * lam) • A) *ᵥ u)) + (lam • b) ⬝ᵥ u + 0) := by
    ext u; rw [smul_mulVec, dotProduct_smul, smul_dotProduct]; simp only [smul_eq_mul]; ring
  rw [hfun]; exact isCoordProxMin_quad_iff_mulVec_eq (hA.smul (by positivity)) (lam • b) 0 v z

/-- Sharp repaired `(A + (2 * lam)⁻¹ • 1) *ᵥ z = (2 * lam)⁻¹ • v - (1 / 2) • b` characterization
for `f(x) = xᵀ A x + bᵀ x` when `0 < lam` and `A.PosSemidef`. -/
theorem isCoordProxMin_scaledQuad_iff_inv_smul_mulVec_eq {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (b v z : d → ℝ) :
    IsCoordProxMin (fun x ↦ lam * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)) v z ↔
      (A + (2 * lam)⁻¹ • (1 : Matrix d d ℝ)) *ᵥ z = (2 * lam)⁻¹ • v - (1 / 2 : ℝ) • b := by
  have h2ne : 2 * lam ≠ 0 := (mul_pos two_pos hlam).ne'
  rw [isCoordProxMin_scaledQuad_iff_mulVec_eq hA hlam.le b v z,
    one_add_smul_mulVec_eq_iff h2ne A z (v - lam • b)]
  have hrhs : (2 * lam)⁻¹ • (v - lam • b) = (2 * lam)⁻¹ • v - (1 / 2 : ℝ) • b := by
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hlam.ne', h2ne]
  rw [hrhs]

/-- Sharp repaired proximal characterization `(1 + lam • A) *ᵥ z = v - lam • b` for
`f(x) = (1 / 2) * xᵀ A x + bᵀ x` when `0 ≤ lam` and `A.PosSemidef`. -/
theorem isCoordProxMin_scaledHalfQuad_iff_mulVec_eq {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (b v z : d → ℝ) :
    IsCoordProxMin (fun x ↦ lam * ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)) v z ↔
      (1 + lam • A) *ᵥ z = v - lam • b := by
  have hfun : (fun x : d → ℝ ↦ lam * ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)) =
      (fun u : d → ℝ ↦ (1 / 2 : ℝ) * (u ⬝ᵥ ((lam • A) *ᵥ u)) + (lam • b) ⬝ᵥ u + 0) := by
    ext u; rw [smul_mulVec, dotProduct_smul, smul_dotProduct]; simp only [smul_eq_mul]; ring
  rw [hfun]; exact isCoordProxMin_quad_iff_mulVec_eq (hA.smul hlam) (lam • b) 0 v z

/-- Sharp repaired `(A + lam⁻¹ • 1) *ᵥ z = lam⁻¹ • v - b` characterization for
`f(x) = (1 / 2) * xᵀ A x + bᵀ x` when `0 < lam` and `A.PosSemidef`. -/
theorem isCoordProxMin_scaledHalfQuad_iff_inv_smul_mulVec_eq {A : Matrix d d ℝ}
    (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (b v z : d → ℝ) :
    IsCoordProxMin (fun x ↦ lam * ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)) v z ↔
      (A + lam⁻¹ • (1 : Matrix d d ℝ)) *ᵥ z = lam⁻¹ • v - b := by
  rw [isCoordProxMin_scaledHalfQuad_iff_mulVec_eq hA hlam.le b v z,
    one_add_smul_mulVec_eq_iff hlam.ne' A z (v - lam • b), smul_sub, inv_smul_smul₀ hlam.ne']

end QuadFinite

/-- Counterexample on `Fin 1` (`A = 1`, `b = 1`, `lam = 2 > 0`, `v = 6`, `A.PosSemidef`) showing
that `z = (A + lam • 1)⁻¹ *ᵥ (v - b)` fails `IsCoordProxMin` for both
`x ↦ lam * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)` and `x ↦ lam * ((1 / 2) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)`. -/
theorem table1_quadProx_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let lam : ℝ := 2
    let v : Fin 1 → ℝ := fun _ ↦ 6
    let z : Fin 1 → ℝ := (A + lam • 1)⁻¹ *ᵥ (v - b)
    0 < lam ∧ A.PosSemidef ∧ IsUnit (A + lam • 1).det ∧ (A + lam • 1) *ᵥ z = v - b ∧
      ¬ IsCoordProxMin (fun x ↦ lam * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)) v z ∧
      ¬ IsCoordProxMin (fun x ↦ lam * ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)) v z := by
  intro A b lam v z
  have hM : A + lam • 1 = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, lam]; norm_num
  have hdet : IsUnit (A + lam • 1).det := by
    rw [hM, det_smul, Fintype.card_fin, det_one]; norm_num
  have hz_eq : (A + lam • 1) *ᵥ z = v - b := by
    dsimp [z]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hz0 : z 0 = 5 / 3 := by
    have h0 := congrFun hz_eq 0; rw [hM, smul_mulVec, one_mulVec] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, v, b] at h0; linarith
  refine ⟨by norm_num [lam], Matrix.PosDef.one.posSemidef, hdet, hz_eq, ?_, ?_⟩ <;>
  · intro hmin; have hle := isCoordProxMin_iff.mp hmin (fun _ ↦ (4 / 3 : ℝ))
    simp only [dotProduct, Fin.sum_univ_one, one_mulVec, Pi.sub_apply, A, b, v, lam] at hle
    rw [hz0] at hle; norm_num at hle

end QuadraticProx
end ProximalOperators

/-! ### 5. Initial Iterate and Parameter Set Encodings -/

section InitialAndParameterSets

/-- Finite-bound hypercube equivalence between `BoxProjection.extendedBox` and `Set.boxSet`. -/
theorem mem_extendedBox_coe_coe_iff_mem_boxSet {d : Type*} (l u v : d → ℝ) :
    WithLp.toLp 2 v ∈ BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) ↔
      v ∈ Set.boxSet l u := by
  rw [BoxProjection.mem_extendedBox_iff, Set.mem_boxSet_iff]; exact forall_congr' fun _ ↦ by
    rw [BoxProjection.mem_extendedScalarInterval_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]

/-- Cold-start set `{0}` equals the degenerate hypercube `Set.boxSet 0 0`. -/
theorem boxSet_zero_zero_eq_singleton {d : Type*} : Set.boxSet (0 : d → ℝ) 0 = {0} := by
  ext v; simp only [Set.mem_boxSet_iff, Pi.zero_apply, Set.mem_singleton_iff, funext_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Polyhedral slack-variable embedding `(∀ i, (A *ᵥ v) i ≤ b i) ↔ ∃ s ≥ 0, A *ᵥ v + s = b`. -/
theorem polyhedron_le_iff_exists_nonneg_slack {d ℓ : Type*} [Fintype d]
    (A : Matrix ℓ d ℝ) (b : ℓ → ℝ) (v : d → ℝ) :
    (∀ i, (A *ᵥ v) i ≤ b i) ↔ ∃ s : ℓ → ℝ, A *ᵥ v + s = b ∧ ∀ i, 0 ≤ s i := by
  refine ⟨fun h ↦ ⟨b - A *ᵥ v, add_sub_cancel (A *ᵥ v) b, fun i ↦ sub_nonneg.mpr (h i)⟩, ?_⟩
  rintro ⟨s, hs_eq, hs_nn⟩ i
  have hi := congrFun hs_eq i; simp only [Pi.add_apply] at hi; linarith [hs_nn i]

/-- Exact linear-epigraph characterization of the `ℓ₁`-ball `‖WithLp.toLp 1 (v - c)‖ ≤ r`. -/
theorem l1Ball_norm_le_iff_exists_epigraph {d : Type*} [Fintype d] (c v : d → ℝ) (r : ℝ) :
    ‖WithLp.toLp 1 (v - c)‖ ≤ r ↔
      ∃ u : d → ℝ, (∀ i, v i - c i ≤ u i) ∧ (∀ i, -v i + c i ≤ u i) ∧ (∑ i : d, u i) ≤ r := by
  rw [PiLp.norm_eq_of_L1]; simp only [Pi.sub_apply, Real.norm_eq_abs]
  refine ⟨fun hr ↦ ⟨fun i ↦ |v i - c i|, fun i ↦ le_abs_self _,
    fun i ↦ by linarith [neg_le_abs (v i - c i)], hr⟩, ?_⟩
  rintro ⟨u, hpos, hneg, hsum⟩
  exact (Finset.sum_le_sum fun i _ ↦ abs_le.mpr ⟨by linarith [hneg i], hpos i⟩).trans hsum

/-- Exact hypercube characterization of the `ℓ_∞`-ball `‖WithLp.toLp ⊤ (v - c)‖ ≤ r`. -/
theorem linfBall_norm_le_iff_mem_boxSet {d : Type*} [Fintype d] [Nonempty d]
    (c v : d → ℝ) (r : ℝ) :
    ‖WithLp.toLp ⊤ (v - c)‖ ≤ r ↔ v ∈ Set.boxSet (fun i ↦ c i - r) (fun i ↦ c i + r) := by
  rw [Set.mem_boxSet_iff, PiLp.norm_eq_ciSup, ciSup_le_iff (Finite.bddAbove_range _)]
  exact forall_congr' fun i ↦ by
    rw [PiLp.toLp_apply, Pi.sub_apply, Real.norm_eq_abs]
    exact ⟨fun h ↦ ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩,
      fun h ↦ abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- Squared dot-product characterization of the `ℓ₂`-ball `‖WithLp.toLp 2 (v - c)‖ ≤ r` (`0 ≤ r`).
-/
theorem l2Ball_norm_le_iff_dotProduct_le_sq {d : Type*} [Fintype d] (c v : d → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : ‖WithLp.toLp 2 (v - c)‖ ≤ r ↔ (v - c) ⬝ᵥ (v - c) ≤ r ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_toLp_two_sq_eq_dotProduct]

end InitialAndParameterSets

/-! ### 6. Concrete `[Nontrivial]` `Fin 2` Witnesses -/

section Witnesses

/-- Active positive and negative witnesses on `Fin 2` for `IsPQPFeasible` and `IsPQPOptimal`. -/
theorem pqpFeasible_and_optimal_witness_fin2 :
    let l : Fin 2 → EReal := ![((2 : ℝ) : EReal), ((0 : ℝ) : EReal)]
    let u : Fin 2 → EReal := ![((2 : ℝ) : EReal), ⊤]
    IsPQPFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) l u ![2, 3] ∧
      IsPQPOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) l u ![2, 0] ∧
      ¬ IsPQPFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) l u ![1, 3] ∧
      ¬ IsPQPFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) l u ![2, -1] := by
  intro l u
  have hfeas20 : IsPQPFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) l u ![2, 0] := by
    rw [isPQPFeasible_iff]; intro i; fin_cases i <;> simp [l, u]
  refine ⟨?_, ⟨hfeas20, fun y hy ↦ ?_⟩, ?_, ?_⟩
  · rw [isPQPFeasible_iff]; intro i; rw [one_mulVec]; fin_cases i
    · simp [l, u]
    · change ((0 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal) ∧ ((3 : ℝ) : EReal) ≤ ⊤
      exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), le_top⟩
  · have hy0 : y 0 = 2 := by
      simpa using mulVec_apply_eq_of_isPQPFeasible hy (i := 0) (r := 2) rfl rfl
    rw [Optimization.qpObj_zero_grad, Optimization.qpObj_zero_grad]
    simp only [one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hy0]
    linarith [mul_self_nonneg (y 1)]
  · intro hbad
    have h0 := mulVec_apply_eq_of_isPQPFeasible hbad (i := 0) (r := 2) rfl rfl; simp at h0
  · intro hbad; have h1 := (isPQPFeasible_iff.mp hbad 1).1
    simp only [one_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero, l, EReal.coe_le_coe_iff] at h1
    norm_num at h1

/-- Active positive and negative witnesses on `Fin 2` for `IsVerifiedWithin` on `[-1, 1]^2`. -/
theorem isVerifiedWithin_witness_fin2 :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ z ↦ (1 / 2 : ℝ) • z + θ
    let Z : Set (Fin 2 → ℝ) := Set.boxSet ![-1, -1] ![1, 1]
    IsVerifiedWithin T Z {0} 2 (1 / 8) ∧ ¬ IsVerifiedWithin T Z {0} 2 (1 / 16) := by
  intro T Z
  have hres : ∀ z₀ : Fin 2 → ℝ,
      ((T 0)^[2] z₀ - (T 0)^[1] z₀) ⬝ᵥ ((T 0)^[2] z₀ - (T 0)^[1] z₀) =
        (1 / 16 : ℝ) * (z₀ 0 ^ 2 + z₀ 1 ^ 2) := fun z₀ ↦ by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, T, add_zero, dotProduct,
      Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [isVerifiedWithin_iff_dotProduct]; intro z₀ hz₀ θ hθ
    rw [Set.mem_singleton_iff.mp hθ, hres]; rw [Set.mem_boxSet_iff] at hz₀
    have h0 := hz₀ 0; have h1 := hz₀ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; nlinarith
  · rw [isVerifiedWithin_iff_dotProduct]; intro hbad
    have hcorner : (![1, 1] : Fin 2 → ℝ) ∈ Z := fun i ↦ by fin_cases i <;> norm_num
    have hle := hbad ![1, 1] hcorner 0 (Set.mem_singleton 0); rw [hres] at hle; norm_num at hle

/-- Active positive and negative witnesses on `Fin 2` for `IsAffineStep` with invertible `D`. -/
theorem isAffineStep_witness_fin2 :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    IsUnit D.det ∧ IsAffineStep D 1 1 ![1, 3] ![3, 1] ![2, 1] ∧
      ¬ IsAffineStep D 1 1 ![1, 3] ![3, 1] ![0, 0] := by
  intro D; refine ⟨by simp [D, det_diagonal, Fin.prod_univ_two], ?_, ?_⟩
  · rw [isAffineStep_iff]; ext i; fin_cases i <;> norm_num [D, mulVec_diagonal]
  · rw [isAffineStep_iff]; intro hbad
    have h0 := congrFun hbad 0; norm_num [D, mulVec_diagonal] at h0

/-- Active positive and negative witnesses on `Fin 2` for `IsCoordProxMin` and `IsSetProxMin`. -/
theorem proxMin_witnesses_fin2 :
    IsCoordProxMin (fun u : Fin 2 → ℝ ↦ 1 * ∑ i : Fin 2, |u i|) ![3, -1 / 2] ![2, 0] ∧
      ¬ IsCoordProxMin (fun u : Fin 2 → ℝ ↦ 1 * ∑ i : Fin 2, |u i|) ![3, -1 / 2] ![3, 0] ∧
      IsSetProxMin (Set.boxSet ![0, -1] ![2, 1]) ![5, -3] ![2, -1] ∧
      ¬ IsSetProxMin (Set.boxSet ![0, -1] ![2, 1]) ![5, -3] ![1, 0] ∧
      ¬ IsSetProxMin (Set.boxSet ![0, -1] ![2, 1]) ![5, -3] ![5, -3] := by
  have hl1 := isCoordProxMin_l1_iff_eq_softThresholdMax (d := Fin 2) zero_le_one ![3, -1 / 2]
  have hbox_lu : ∀ i : Fin 2, (![0, -1] : Fin 2 → ℝ) i ≤ (![2, 1] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hbox := isSetProxMin_boxSet_iff_eq_boxClip hbox_lu ![5, -3]
  have hst_eq : softThresholdMax (![3, -1 / 2] : Fin 2 → ℝ) 1 = ![2, 0] := by
    ext i; fin_cases i <;> norm_num [softThresholdMax_apply]
  have hclip_eq : boxClip (![0, -1] : Fin 2 → ℝ) ![2, 1] ![5, -3] = ![2, -1] := by
    ext i; fin_cases i <;> norm_num [boxClip_apply]
  refine ⟨(hl1 ![2, 0]).mpr hst_eq.symm, ?_, (hbox ![2, -1]).mpr hclip_eq.symm, ?_, ?_⟩
  · intro hbad; have heq := (hl1 ![3, 0]).mp hbad; rw [hst_eq] at heq
    have h0 := congrFun heq 0; norm_num at h0
  · intro hbad; have heq := (hbox ![1, 0]).mp hbad; rw [hclip_eq] at heq
    have h0 := congrFun heq 0; norm_num at h0
  · intro hbad; have h0 := (Set.mem_boxSet_iff.mp hbad.1 0).2; norm_num at h0

/-- Active positive and negative witnesses on `Fin 2` for the polyhedral slack, `ℓ₁`-ball, and
`ℓ_∞`-ball initial-set encodings, separating `ℓ₁` from `ℓ_∞` at `![1, 1]`. -/
theorem initialSets_witnesses_fin2 :
    (∃ s : Fin 2 → ℝ, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] + s = ![1, 1] ∧ ∀ i, 0 ≤ s i) ∧
      ¬ (∃ s : Fin 2 → ℝ, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![2, 1] + s = ![1, 1] ∧ ∀ i, 0 ≤ s i) ∧
      ‖WithLp.toLp 1 ((![1, 0] : Fin 2 → ℝ) - 0)‖ ≤ 1 ∧
      ¬ ‖WithLp.toLp 1 ((![1, 1] : Fin 2 → ℝ) - 0)‖ ≤ 1 ∧
      ‖WithLp.toLp ⊤ ((![1, 1] : Fin 2 → ℝ) - 0)‖ ≤ 1 ∧
      ¬ ‖WithLp.toLp ⊤ ((![2, 0] : Fin 2 → ℝ) - 0)‖ ≤ 1 := by
  rw [← polyhedron_le_iff_exists_nonneg_slack, ← polyhedron_le_iff_exists_nonneg_slack,
    linfBall_norm_le_iff_mem_boxSet, linfBall_norm_le_iff_mem_boxSet]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun hbad ↦ ?_, ?_, ?_,
    fun i ↦ by fin_cases i <;> norm_num, fun hbad ↦ ?_⟩
  · have h0 := hbad 0; norm_num at h0
  · rw [PiLp.norm_eq_of_L1]; simp [Fin.sum_univ_two]
  · rw [PiLp.norm_eq_of_L1]; simp [Fin.sum_univ_two]
  · have h0 := (Set.mem_boxSet_iff.mp hbad 0).2; norm_num at h0

end Witnesses

end Papers.arxiv_2403_03331
