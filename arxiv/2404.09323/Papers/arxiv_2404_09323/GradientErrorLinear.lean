module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09323.LinearPDESchemes

/-!
# Gradient Error Bound for Linear Time-Dependent PDE Constraints (`thm1`)

Formalization of Section 4.2.1 and Appendix A (`\label{thm1}`, discrete Grönwall stability,
backward-Euler forward/adjoint well-posedness, Helmholtz operator, and 2D unit-disc witness) of
Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for PDE-constrained
optimization with a data assimilation application" (`arXiv:2404.09323`), built on
`Papers.arxiv_2404_09323.LinearPDESchemes`.

## Main declarations

* `Papers.arxiv_2404_09323.LinearPDE.linear_adjoint_error_weak_eq`,
  `linear_adjoint_error_pre_gronwall`, `linear_adjoint_error_spacetime_bound`,
  `linear_pde_gradient_error_bound_of_subspace`, `linear_pde_gradient_error_bound`:
  discrete adjoint error equation, pre-Grönwall and spacetime stability estimates, and Theorem
  `thm1`.
* `Papers.arxiv_2404_09323.LinearPDE.existsUnique_linearForwardTrajectory`,
  `existsUnique_linearAdjointTrajectory`, `helmholtzBilin`, `helmholtzBilin_self`, `unitDisc2D`,
  `unitDisc2D_linear_pde_gradient_error_witness`: trajectory well-posedness and non-degenerate 2D
  unit-disc witness with strictly positive gradient error.

## Source correspondence

Section 4.2.1 and Appendix A of `sn-article.tex`: `\label{eqnequ}`,
`\label{In3}`, `\label{In4}` (`linear_adjoint_error_weak_eq`, `linear_adjoint_error_pre_gronwall`,
`linear_adjoint_error_spacetime_bound`), `\label{thm1}`
(`linear_pde_gradient_error_bound_of_subspace`, `linear_pde_gradient_error_bound`,
`unitDisc2D_linear_pde_gradient_error_witness`).

## Formalization notes: None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_09323.LinearPDE

/-! ### Section 1: Adjoint Error Equation, Discrete Grönwall Stability, and Gradient Error Bound -/

section ErrorAnalysis
variable {d m n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V_h : Submodule ℝ (W1p volume Ω 2)}

/-- Weak adjoint error equation obtained by subtracting exact from compressed adjoint trajectories
(`e_h^j = u_{h,r}^{*j} - u_h^{*j}`). -/
theorem linear_adjoint_error_weak_eq {τ : ℝ}
    {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    {uHat : Fin n → DomainL2 Ω} {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : IsLinearAdjointTrajectory τ AStar uHat uFwd uStar)
    (huStarR : IsLinearAdjointTrajectory τ AStar uHat uFwdR uStarR) :
    uStarR (Fin.last n) - uStar (Fin.last n) = 0 ∧ ∀ (j : Fin n) (v : V_h),
      -⟪W1p.value ((uStarR j.succ - uStar j.succ : V_h) : W1p volume Ω 2) -
          W1p.value ((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2),
        W1p.value (v : W1p volume Ω 2)⟫_ℝ / τ +
        AStar (uStarR j.castSucc - uStar j.castSucc : V_h) v =
        ⟪W1p.value (uFwd j : W1p volume Ω 2) - W1p.value (uFwdR j : W1p volume Ω 2),
          W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
  abstract_adjoint_weak_sub (w1pValueLM Ω) huStar huStarR

/-- Summed pre-Grönwall backward-Euler adjoint error inequality. -/
theorem linear_adjoint_error_pre_gronwall {τ C₁ C₂ C_P : ℝ} (hτ : 0 < τ) (hC₂ : 0 < C₂)
    {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖W1p.value v‖ ^ 2)
    (hPoincare : ∀ v ∈ V_h, ‖W1p.value v‖ ≤ C_P * ‖v‖)
    {uHat : Fin n → DomainL2 Ω} {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : IsLinearAdjointTrajectory τ AStar uHat uFwd uStar)
    (huStarR : IsLinearAdjointTrajectory τ AStar uHat uFwdR uStarR) :
    ‖W1p.value ((uStarR 0 - uStar 0 : V_h) : W1p volume Ω 2)‖ ^ 2 +
      C₂ * τ * ∑ j : Fin n, ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2)‖ ^ 2 +
      ∑ j : Fin n, ‖W1p.value ((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2) -
        W1p.value ((uStarR j.succ - uStar j.succ : V_h) : W1p volume Ω 2)‖ ^ 2 ≤
      2 * C₁ * τ * ∑ j : Fin n,
          ‖W1p.value ((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2)‖ ^ 2 +
        (C_P ^ 2 / C₂) * ∑ j : Fin n,
          τ * ‖W1p.value (uFwd j : W1p volume Ω 2) - W1p.value (uFwdR j : W1p volume Ω 2)‖ ^ 2 :=
  abstract_pre_gronwall (w1pValueLM Ω) hτ hC₂ hCoercive hPoincare huStar huStarR

/-- Full space-time discrete Grönwall stability bound for the backward-Euler linear adjoint error
`e_h^j = u_{h,r}^{*j} - u_h^{*j}` under `1 - 2 * C₁ * τ > 0`. -/
theorem linear_adjoint_error_spacetime_bound {τ C₁ C₂ C_P : ℝ} (hτ : 0 < τ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (hStep : 0 < 1 - 2 * C₁ * τ)
    {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖W1p.value v‖ ^ 2)
    (hPoincare : ∀ v ∈ V_h, ‖W1p.value v‖ ≤ C_P * ‖v‖)
    {uHat : Fin n → DomainL2 Ω} {uFwd uFwdR : Fin n → V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : IsLinearAdjointTrajectory τ AStar uHat uFwd uStar)
    (huStarR : IsLinearAdjointTrajectory τ AStar uHat uFwdR uStarR) :
    let C₃ := 2 * C₁ / (1 - 2 * C₁ * τ)
    let T := (n : ℝ) * τ
    ‖W1p.value ((uStarR 0 - uStar 0 : V_h) : W1p volume Ω 2)‖ ^ 2 +
      C₂ * τ * ∑ j : Fin n, ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2)‖ ^ 2 +
      ∑ j : Fin n, ‖W1p.value ((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2) -
        W1p.value ((uStarR j.succ - uStar j.succ : V_h) : W1p volume Ω 2)‖ ^ 2 ≤
      (Real.exp (C₃ * T) * C_P ^ 2 / C₂) * ∑ j : Fin n,
        τ * ‖W1p.value (uFwd j : W1p volume Ω 2) - W1p.value (uFwdR j : W1p volume Ω 2)‖ ^ 2 :=
  abstract_spacetime_gronwall (w1pValueLM Ω) hτ hC₁ hC₂ hStep hCoercive hPoincare huStar huStarR

/-- Subspace-coercive gradient error bound for a linear PDE constraint localized to `V_h`. -/
theorem linear_pde_gradient_error_bound_of_subspace {τ γ C₁ C₂ C_P ε : ℝ} (hτ : 0 < τ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hCP : 0 < C_P) (hStep : 0 < 1 - 2 * C₁ * τ)
    (φ : Module.Basis (Fin m) ℝ V_h) {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖W1p.value v‖ ^ 2)
    (hPoincare : ∀ v ∈ V_h, ‖W1p.value v‖ ≤ C_P * ‖v‖) {uHat : Fin n → DomainL2 Ω}
    {uVec uApproxVec : Fin n → Fin m → ℝ} {u₀ : V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : IsLinearAdjointTrajectory τ AStar uHat (fun j ↦ feExpand φ (uVec j)) uStar)
    (huStarR : IsLinearAdjointTrajectory τ AStar uHat (fun j ↦ feExpand φ (uApproxVec j)) uStarR)
    (hCompress : (weightedMatrixOp (posDef_l2MassMatrix φ)
        (scaledSnapshotMatrix τ uVec - scaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ≤ ε) :
    let C₃ := 2 * C₁ / (1 - 2 * C₁ * τ)
    let T := (n : ℝ) * τ
    ‖discreteLinearGrad γ u₀ (uStarR 0) - discreteLinearGrad γ u₀ (uStar 0)‖ ≤
      C_P * Real.sqrt (Real.exp (C₃ * T) / C₂) * ε := by
  intro C₃ T
  set hsNorm := (weightedMatrixOp (posDef_l2MassMatrix φ)
    (scaledSnapshotMatrix τ uVec - scaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm
  have hHS_nn : 0 ≤ hsNorm := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  have hε_nn : 0 ≤ ε := hHS_nn.trans hCompress
  have hst :=
    linear_adjoint_error_spacetime_bound hτ hC₁ hC₂ hStep hCoercive hPoincare huStar huStarR
  have hterm_nn : 0 ≤ C₂ * τ *
      ∑ j : Fin n, ‖((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2)‖ ^ 2 +
      ∑ j : Fin n, ‖W1p.value ((uStarR j.castSucc - uStar j.castSucc : V_h) : W1p volume Ω 2) -
        W1p.value ((uStarR j.succ - uStar j.succ : V_h) : W1p volume Ω 2)‖ ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have he0_sq : ‖W1p.value ((uStarR 0 - uStar 0 : V_h) : W1p volume Ω 2)‖ ^ 2 ≤
      (Real.exp (C₃ * T) * C_P ^ 2 / C₂) * ε ^ 2 := by
    have h1 : ‖W1p.value ((uStarR 0 - uStar 0 : V_h) : W1p volume Ω 2)‖ ^ 2 ≤
        (Real.exp (C₃ * T) * C_P ^ 2 / C₂) * hsNorm ^ 2 := by
      dsimp only [hsNorm]
      rw [sq_hilbertSchmidtNorm_scaledSnapshotMatrix_sub hτ.le φ uVec uApproxVec]
      dsimp only at hst; linarith
    exact h1.trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHS_nn hCompress 2) (by positivity)
  rw [norm_discreteLinearGrad_sub_eq]
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hCP.le (Real.sqrt_nonneg _)) hε_nn)
  have hrhs_sq : (C_P * Real.sqrt (Real.exp (C₃ * T) / C₂) * ε) ^ 2 =
      (Real.exp (C₃ * T) * C_P ^ 2 / C₂) * ε ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rwa [hrhs_sq]

/-- Gradient error bound for a linear PDE constraint: assuming `F = 0`, Gårding coercivity
`AStar v v + C₁ * ‖v‖_{L^2(Ω)}^2 ≥ C₂ * ‖v‖_{H^1(Ω)}^2` and Poincaré inequality
`‖v‖_{L^2(Ω)} ≤ C_P * ‖v‖_{H^1(Ω)}` on `H^1(Ω)`, step-size stability `1 - 2 * C₁ * τ > 0`, and
`L^2(Ω)` mass-matrix Hilbert–Schmidt snapshot compression error `‖U - U_r‖_HS ≤ ε`, the `L^2(Ω)`
gradient error `ξ` satisfies `‖ξ‖_{L^2(Ω)} ≤ C_P * √(exp(C₃ * T) / C₂) * ε`. -/
theorem linear_pde_gradient_error_bound {τ γ C₁ C₂ C_P ε : ℝ} (hτ : 0 < τ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hCP : 0 < C_P) (hStep : 0 < 1 - 2 * C₁ * τ)
    (φ : Module.Basis (Fin m) ℝ V_h) {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v : W1p volume Ω 2, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖W1p.value v‖ ^ 2)
    (hPoincare : ∀ v : W1p volume Ω 2, ‖W1p.value v‖ ≤ C_P * ‖v‖) {uHat : Fin n → DomainL2 Ω}
    {uVec uApproxVec : Fin n → Fin m → ℝ} {u₀ : V_h} {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : IsLinearAdjointTrajectory τ AStar uHat (fun j ↦ feExpand φ (uVec j)) uStar)
    (huStarR : IsLinearAdjointTrajectory τ AStar uHat (fun j ↦ feExpand φ (uApproxVec j)) uStarR)
    (hCompress : (weightedMatrixOp (posDef_l2MassMatrix φ)
        (scaledSnapshotMatrix τ uVec - scaledSnapshotMatrix τ uApproxVec)).hilbertSchmidtNorm ≤ ε) :
    let C₃ := 2 * C₁ / (1 - 2 * C₁ * τ)
    let T := (n : ℝ) * τ
    ‖discreteLinearGrad γ u₀ (uStarR 0) - discreteLinearGrad γ u₀ (uStar 0)‖ ≤
      C_P * Real.sqrt (Real.exp (C₃ * T) / C₂) * ε :=
  linear_pde_gradient_error_bound_of_subspace hτ hC₁ hC₂ hCP hStep φ
    (fun v _ ↦ hCoercive v) (fun v _ ↦ hPoincare v) huStar huStarR hCompress
end ErrorAnalysis

/-! ### Section 2: Trajectory Well-Posedness and Concrete 2D Unit-Disc Witness -/

section WellPosednessAndWitness
section TrajectoryExistence
variable {d n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {V_h : Submodule ℝ (W1p volume Ω 2)} [FiniteDimensional ℝ V_h]

/-- Unconditional existence and uniqueness of the finite element backward-Euler forward trajectory
(`IsLinearForwardTrajectory`) on any finite-dimensional `V_h ≤ W1p volume Ω 2`. -/
theorem existsUnique_linearForwardTrajectory {τ C₁ C₂ : ℝ} (hτ : 0 < τ) (hC₂ : 0 < C₂)
    (hStep : 0 < 1 - 2 * C₁ * τ) {A : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ A v v + C₁ * ‖W1p.value v‖ ^ 2)
    (f : Fin n → V_h →ₗ[ℝ] ℝ) (u₀ : V_h) :
    ∃! u : Fin (n + 1) → V_h, IsLinearForwardTrajectory τ A f u₀ u :=
  abstract_existsUnique_forward (w1pValueLM Ω) hτ hC₂ hStep hCoercive f u₀

/-- Unconditional existence and uniqueness of the finite element backward-Euler adjoint trajectory
(`IsLinearAdjointTrajectory`) on any finite-dimensional `V_h ≤ W1p volume Ω 2`. -/
theorem existsUnique_linearAdjointTrajectory {τ C₁ C₂ : ℝ} (hτ : 0 < τ) (hC₂ : 0 < C₂)
    (hStep : 0 < 1 - 2 * C₁ * τ) {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hCoercive : ∀ v ∈ V_h, C₂ * ‖v‖ ^ 2 ≤ AStar v v + C₁ * ‖W1p.value v‖ ^ 2)
    (uHat : Fin n → DomainL2 Ω) (uFwd : Fin n → V_h) :
    ∃! uStar : Fin (n + 1) → V_h, IsLinearAdjointTrajectory τ AStar uHat uFwd uStar :=
  abstract_existsUnique_adjoint (w1pValueLM Ω) hτ hC₂ hStep hCoercive uHat uFwd
end TrajectoryExistence

/-- Symmetric elliptic Helmholtz bilinear form
`A(u, v) = ⟪∇u, ∇v⟫_{L^2(Ω)} + ⟪u, v⟫_{L^2(Ω)}` on `W1p volume Ω 2`. -/
def helmholtzBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ)
    (fun _ _ _ ↦ by rw [W1p.gradient_add, w1p_value_add, inner_add_left, inner_add_left]; ring)
    (fun _ _ _ ↦ by
      rw [w1p_gradient_smul, w1p_value_smul, real_inner_smul_left, real_inner_smul_left]
      simp only [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by rw [W1p.gradient_add, w1p_value_add, inner_add_right, inner_add_right]; ring)
    (fun _ _ _ ↦ by
      rw [w1p_gradient_smul, w1p_value_smul, real_inner_smul_right, real_inner_smul_right]
      simp only [smul_eq_mul]; ring)

theorem helmholtzBilin_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : W1p volume Ω 2) :
    helmholtzBilin Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ := rfl

@[simp, grind =] theorem helmholtzBilin_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : W1p volume Ω 2) :
    helmholtzBilin Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ := rfl

@[simp] theorem helmholtzBilin_flip {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (helmholtzBilin Ω).flip = helmholtzBilin Ω := by ext u v; simp [real_inner_comm]

/-- Diagonal identity `helmholtzBilin Ω v v = ‖v‖_{W^{1,2}(Ω)}^2`. -/
theorem helmholtzBilin_self {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v : W1p volume Ω 2) : helmholtzBilin Ω v v = ‖v‖ ^ 2 := by
  rw [helmholtzBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_comm]

/-- The open unit disc `B(0, 1)` in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
def unitDisc2D : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitDisc2D_def :
    unitDisc2D = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ := rfl

@[simp] theorem coe_unitDisc2D :
    (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := rfl

section WitnessConstruction
section AbstractOneMode
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V_h : Submodule ℝ (W1p volume Ω 2)}

private lemma feExpand_fin_one (φ : Module.Basis (Fin 1) ℝ V_h) (c : Fin 1 → ℝ) :
    feExpand φ c = c 0 • φ 0 :=
  (feExpand_def φ c).trans (Fin.sum_univ_one _)

private lemma coe_basis_one_eq (φ : Module.Basis (Fin 1) ℝ V_h) (z : V_h) :
    (z : W1p volume Ω 2) = feCoords φ z 0 • ((φ 0 : V_h) : W1p volume Ω 2) :=
  congrArg Subtype.val ((feExpand_feCoords φ z).symm.trans (feExpand_fin_one φ _))

private lemma oneMode_inner_val_eq (φ : Module.Basis (Fin 1) ℝ V_h) (x y : V_h) :
    ⟪W1p.value (x : W1p volume Ω 2) - W1p.value (y : W1p volume Ω 2),
        W1p.value ((φ 0 : V_h) : W1p volume Ω 2)⟫_ℝ =
      (feCoords φ x 0 - feCoords φ y 0) * ‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 := by
  let v₀ : DomainL2 Ω := W1p.value ((φ 0 : V_h) : W1p volume Ω 2)
  have hx : W1p.value (x : W1p volume Ω 2) = feCoords φ x 0 • v₀ :=
    (congrArg (w1pValueLM Ω) (coe_basis_one_eq φ x)).trans ((w1pValueLM Ω).map_smul _ _)
  have hy : W1p.value (y : W1p volume Ω 2) = feCoords φ y 0 • v₀ :=
    (congrArg (w1pValueLM Ω) (coe_basis_one_eq φ y)).trans ((w1pValueLM Ω).map_smul _ _)
  have hsub : feCoords φ x 0 • v₀ - feCoords φ y 0 • v₀ = (feCoords φ x 0 - feCoords φ y 0) • v₀ :=
    (sub_smul (feCoords φ x 0) (feCoords φ y 0) v₀).symm
  calc ⟪W1p.value (x : W1p volume Ω 2) - W1p.value (y : W1p volume Ω 2), v₀⟫_ℝ
      = ⟪feCoords φ x 0 • v₀ - feCoords φ y 0 • v₀, v₀⟫_ℝ := by rw [hx, hy]
    _ = ⟪(feCoords φ x 0 - feCoords φ y 0) • v₀, v₀⟫_ℝ := by rw [hsub]
    _ = (feCoords φ x 0 - feCoords φ y 0) * ‖v₀‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]

private lemma oneMode_bilin_eq (φ : Module.Basis (Fin 1) ℝ V_h)
    (A : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ) (x : V_h) :
    A (x : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) =
      feCoords φ x 0 * A ((φ 0 : V_h) : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) := by
  let v₀ : W1p volume Ω 2 := (φ 0 : V_h)
  have h1 : A (x : W1p volume Ω 2) v₀ = A (feCoords φ x 0 • v₀) v₀ :=
    congrArg (fun w ↦ A w v₀) (coe_basis_one_eq φ x)
  have h2 : A (feCoords φ x 0 • v₀) = feCoords φ x 0 • A v₀ := A.map_smul (feCoords φ x 0) v₀
  exact h1.trans ((LinearMap.congr_fun h2 v₀).trans (smul_eq_mul _ _))

private lemma scalar_fwd_eq {a b c d x y τ : ℝ} (hc : a / τ + b = 0)
    (ha : a = (x - y) * c) (hb : b = x * d) : (c / τ + d) * x = (c / τ) * y := by
  rw [ha, hb] at hc; have h0 : (x - y) * c / τ = c / τ * x - c / τ * y := by ring
  linarith

private lemma scalar_adj_eq {a b r c d x y v τ : ℝ} (hc : -a / τ + b = r)
    (ha : a = (y - x) * c) (hb : b = x * d) (hr : r = v * c) :
    (c / τ + d) * x - (c / τ) * y = v * c := by
  rw [ha, hb, hr] at hc; have h0 : -((y - x) * c) / τ = c / τ * x - c / τ * y := by ring
  linarith

private lemma oneMode_fwd_step_eq {n : ℕ} (φ : Module.Basis (Fin 1) ℝ V_h)
    {τ h2 : ℝ} {A : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hA : A ((φ 0 : V_h) : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) = h2)
    {u₀ : V_h} {u : Fin (n + 1) → V_h} (hu : IsLinearForwardTrajectory τ A 0 u₀ u) (k : Fin n) :
    (‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 / τ + h2) * feCoords φ (u k.succ) 0 =
      (‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 / τ) * feCoords φ (u k.castSucc) 0 := by
  have hb : A ((u k.succ : V_h) : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) =
      feCoords φ (u k.succ) 0 * h2 :=
    (oneMode_bilin_eq φ A (u k.succ)).trans (congrArg (feCoords φ (u k.succ) 0 * ·) hA)
  exact scalar_fwd_eq (hu.2 k (φ 0)) (oneMode_inner_val_eq φ (u k.succ) (u k.castSucc)) hb

private lemma oneMode_adj_pair_eq (φ : Module.Basis (Fin 1) ℝ V_h)
    {τ h2 c0 : ℝ} {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hA : AStar ((φ 0 : V_h) : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) = h2)
    {rhs : ℝ} (hrhs : rhs = c0 * ‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2)
    (z1 z0 : V_h)
    (heq : -⟪W1p.value (z1 : W1p volume Ω 2) - W1p.value (z0 : W1p volume Ω 2),
        W1p.value ((φ 0 : V_h) : W1p volume Ω 2)⟫_ℝ / τ +
      AStar (z0 : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) = rhs) :
    (‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 / τ + h2) * feCoords φ z0 0 -
      (‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 / τ) * feCoords φ z1 0 =
      c0 * ‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 := by
  have hb : AStar (z0 : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) = feCoords φ z0 0 * h2 :=
    (oneMode_bilin_eq φ AStar z0).trans (congrArg (feCoords φ z0 0 * ·) hA)
  exact scalar_adj_eq heq (oneMode_inner_val_eq φ z1 z0) hb hrhs

private lemma oneMode_adj_err_step_eq {n : ℕ} (φ : Module.Basis (Fin 1) ℝ V_h)
    {τ h2 : ℝ} {AStar : W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ}
    (hA : AStar ((φ 0 : V_h) : W1p volume Ω 2) ((φ 0 : V_h) : W1p volume Ω 2) = h2)
    {uHat : Fin n → DomainL2 Ω} {uVec : Fin n → Fin 1 → ℝ}
    {uStar uStarR : Fin (n + 1) → V_h}
    (huStar : IsLinearAdjointTrajectory τ AStar uHat (fun j ↦ feExpand φ (uVec j)) uStar)
    (huStarR : IsLinearAdjointTrajectory τ AStar uHat
      (fun j ↦ feExpand φ ((0 : Fin n → Fin 1 → ℝ) j)) uStarR) (j : Fin n) :
    (‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 / τ + h2) *
        feCoords φ (uStarR j.castSucc - uStar j.castSucc) 0 -
      (‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 / τ) *
        feCoords φ (uStarR j.succ - uStar j.succ) 0 =
      uVec j 0 * ‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ ^ 2 := by
  have hweak := (abstract_adjoint_weak_sub (w1pValueLM Ω) huStar huStarR).2 j (φ 0)
  let v₀ : DomainL2 Ω := W1p.value ((φ 0 : V_h) : W1p volume Ω 2)
  have hfe : (feExpand φ (uVec j) : W1p volume Ω 2) =
      uVec j 0 • ((φ 0 : V_h) : W1p volume Ω 2) :=
    congrArg Subtype.val (feExpand_fin_one φ (uVec j))
  have hrhs_val : W1p.value (feExpand φ (uVec j) : W1p volume Ω 2) -
      W1p.value (feExpand φ ((0 : Fin n → Fin 1 → ℝ) j) : W1p volume Ω 2) =
      uVec j 0 • v₀ := by
    have h0 : W1p.value (feExpand φ ((0 : Fin n → Fin 1 → ℝ) j) : W1p volume Ω 2) = 0 := by
      rw [Pi.zero_apply, feExpand_zero, Submodule.coe_zero, w1p_value_zero]
    rw [h0, sub_zero]
    exact (congrArg (w1pValueLM Ω) hfe).trans ((w1pValueLM Ω).map_smul _ _)
  have hrhs : ⟪W1p.value (feExpand φ (uVec j) : W1p volume Ω 2) -
      W1p.value (feExpand φ ((0 : Fin n → Fin 1 → ℝ) j) : W1p volume Ω 2), v₀⟫_ℝ =
      uVec j 0 * ‖v₀‖ ^ 2 :=
    (congrArg (⟪·, v₀⟫_ℝ) hrhs_val).trans
      ((real_inner_smul_left _ _ _).trans (congrArg (uVec j 0 * ·) (real_inner_self_eq_norm_sq v₀)))
  exact oneMode_adj_pair_eq φ hA hrhs (uStarR j.succ - uStar j.succ)
    (uStarR j.castSucc - uStar j.castSucc) hweak

private lemma oneMode_val_norm_eq (φ : Module.Basis (Fin 1) ℝ V_h) (z : V_h) :
    ‖W1p.value (z : W1p volume Ω 2)‖ =
      |feCoords φ z 0| * ‖W1p.value ((φ 0 : V_h) : W1p volume Ω 2)‖ := by
  have hz : W1p.value (z : W1p volume Ω 2) =
      feCoords φ z 0 • W1p.value ((φ 0 : V_h) : W1p volume Ω 2) :=
    (congrArg (w1pValueLM Ω) (coe_basis_one_eq φ z)).trans ((w1pValueLM Ω).map_smul _ _)
  rw [hz, norm_smul, Real.norm_eq_abs]
end AbstractOneMode

private noncomputable def witnessW0 : W1p0 volume unitDisc2D 2 :=
  (W1p0.exists_value_ne_zero (mu := volume) (Omega := unitDisc2D) (p := 2) ⟨0, by simp⟩).choose

private lemma witnessW0_value_ne : W1p.value (witnessW0 : W1p volume unitDisc2D 2) ≠ 0 :=
  (W1p0.exists_value_ne_zero (mu := volume) (Omega := unitDisc2D) (p := 2) ⟨0, by simp⟩).choose_spec

private lemma witnessFam_li :
    LinearIndependent ℝ (fun _ : Fin 1 ↦ (witnessW0 : W1p volume unitDisc2D 2)) :=
  Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg; rw [Fin.eq_zero i]
    exact (smul_eq_zero.mp hg).resolve_right fun h0 ↦
      witnessW0_value_ne (by rw [h0, w1p_value_zero])

private def witnessSubspace : Submodule ℝ (W1p volume unitDisc2D 2) :=
  Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ (witnessW0 : W1p volume unitDisc2D 2))

private noncomputable def witnessBasis : Module.Basis (Fin 1) ℝ witnessSubspace :=
  Module.Basis.span witnessFam_li

private instance instFiniteDimWitnessSubspace : FiniteDimensional ℝ witnessSubspace :=
  Module.Finite.of_basis witnessBasis

private lemma witnessBasis_zero_value_ne :
    W1p.value ((witnessBasis 0 : witnessSubspace) : W1p volume unitDisc2D 2) ≠ 0 := by
  have hcoe : ((witnessBasis 0 : witnessSubspace) : W1p volume unitDisc2D 2) = witnessW0 :=
    congrArg Subtype.val (Module.Basis.span_apply witnessFam_li 0)
  rw [hcoe]; exact witnessW0_value_ne

private lemma witness_coercive (v : W1p volume unitDisc2D 2) :
    (1 : ℝ) * ‖v‖ ^ 2 ≤ helmholtzBilin unitDisc2D v v + (0 : ℝ) * ‖W1p.value v‖ ^ 2 := by
  rw [helmholtzBilin_self, one_mul, zero_mul, add_zero]

private lemma witnessUFwd_ex :
    ∃! u : Fin 3 → witnessSubspace,
      IsLinearForwardTrajectory (1 / 4) (helmholtzBilin unitDisc2D) 0 (witnessBasis 0) u :=
  existsUnique_linearForwardTrajectory (V_h := witnessSubspace) (by norm_num) zero_lt_one
    (by norm_num) (fun v _ ↦ witness_coercive v) 0 (witnessBasis 0)

private noncomputable def witnessUFwd : Fin 3 → witnessSubspace := witnessUFwd_ex.choose

private lemma witnessUFwd1_ne : witnessUFwd 1 ≠ 0 :=
  abstract_forward_step1_ne_zero (w1pValueLM unitDisc2D) (by norm_num)
    witnessBasis_zero_value_ne witnessUFwd_ex.choose_spec.1

private noncomputable def witnessUVec : Fin 2 → Fin 1 → ℝ :=
  fun j ↦ feCoords witnessBasis (witnessUFwd j.succ)

private lemma witnessUVec_pos (j : Fin 2) : 0 < witnessUVec j 0 := by
  let φ0 := ((witnessBasis 0 : witnessSubspace) : W1p volume unitDisc2D 2)
  let v2 : ℝ := ‖W1p.value φ0‖ ^ 2
  let h2 : ℝ := ‖φ0‖ ^ 2
  have hv2_pos : 0 < v2 := sq_pos_of_pos (norm_pos_iff.mpr witnessBasis_zero_value_ne)
  have hh2_nn : 0 ≤ h2 := sq_nonneg _
  have hbil : helmholtzBilin unitDisc2D φ0 φ0 = h2 := helmholtzBilin_self unitDisc2D φ0
  have hstep (k : Fin 2) :
      (4 * v2 + h2) * feCoords witnessBasis (witnessUFwd k.succ) 0 =
        4 * v2 * feCoords witnessBasis (witnessUFwd k.castSucc) 0 := by
    have h0 := oneMode_fwd_step_eq witnessBasis hbil witnessUFwd_ex.choose_spec.1 k
    have hdiv : v2 / (1 / 4 : ℝ) = 4 * v2 := by ring
    change (v2 / (1 / 4 : ℝ) + h2) * feCoords witnessBasis (witnessUFwd k.succ) 0 =
      (v2 / (1 / 4 : ℝ)) * feCoords witnessBasis (witnessUFwd k.castSucc) 0 at h0
    rwa [hdiv] at h0
  have hc0 : feCoords witnessBasis (witnessUFwd 0) 0 = 1 := by
    have h00 : witnessUFwd 0 = witnessBasis 0 := witnessUFwd_ex.choose_spec.1.1
    rw [h00, feCoords_apply, witnessBasis.repr_self, Finsupp.single_eq_same]
  have hc1_pos : 0 < feCoords witnessBasis (witnessUFwd 1) 0 := by
    have h0 := hstep 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hc0, mul_one] at h0
    nlinarith
  have hc2_pos : 0 < feCoords witnessBasis (witnessUFwd 2) 0 := by
    have h1 := hstep 1
    simp only [Fin.succ_one_eq_two, Fin.castSucc_one] at h1
    nlinarith
  fin_cases j
  · exact hc1_pos
  · exact hc2_pos

private noncomputable def witnessUHat : Fin 2 → DomainL2 unitDisc2D :=
  fun _ ↦ W1p.value ((witnessBasis 0 : witnessSubspace) : W1p volume unitDisc2D 2)

private lemma witnessAdjSol_ex (uF : Fin 2 → witnessSubspace) :
    ∃! uStar : Fin 3 → witnessSubspace,
      IsLinearAdjointTrajectory (1 / 4) (helmholtzBilin unitDisc2D).flip witnessUHat uF uStar :=
  existsUnique_linearAdjointTrajectory (V_h := witnessSubspace) (by norm_num) zero_lt_one
    (by norm_num) (fun v _ ↦ garding_coercive_flip witness_coercive v) witnessUHat uF

private noncomputable def witnessUStar : Fin 3 → witnessSubspace :=
  (witnessAdjSol_ex (fun j ↦ feExpand witnessBasis (witnessUVec j))).choose

private noncomputable def witnessUStarR : Fin 3 → witnessSubspace :=
  (witnessAdjSol_ex (fun j ↦ feExpand witnessBasis ((0 : Fin 2 → Fin 1 → ℝ) j))).choose

private lemma witnessUStar_traj :
    IsLinearAdjointTrajectory (1 / 4) (helmholtzBilin unitDisc2D).flip witnessUHat
      (fun j ↦ feExpand witnessBasis (witnessUVec j)) witnessUStar :=
  (witnessAdjSol_ex (fun j ↦ feExpand witnessBasis (witnessUVec j))).choose_spec.1

private lemma witnessUStarR_traj :
    IsLinearAdjointTrajectory (1 / 4) (helmholtzBilin unitDisc2D).flip witnessUHat
      (fun j ↦ feExpand witnessBasis ((0 : Fin 2 → Fin 1 → ℝ) j)) witnessUStarR :=
  (witnessAdjSol_ex (fun j ↦ feExpand witnessBasis ((0 : Fin 2 → Fin 1 → ℝ) j))).choose_spec.1

private noncomputable def witnessEps : ℝ :=
  (weightedMatrixOp (posDef_l2MassMatrix witnessBasis)
    (scaledSnapshotMatrix (1 / 4) witnessUVec -
      scaledSnapshotMatrix (1 / 4) (0 : Fin 2 → Fin 1 → ℝ))).hilbertSchmidtNorm

private lemma witnessEps_pos : 0 < witnessEps := by
  have hsq := sq_hilbertSchmidtNorm_scaledSnapshotMatrix_sub (by norm_num : (0 : ℝ) ≤ 1 / 4)
    witnessBasis witnessUVec 0
  have hterm0_pos : 0 < (1 / 4 : ℝ) *
      ‖W1p.value (feExpand witnessBasis (witnessUVec 0) : W1p volume unitDisc2D 2) -
        W1p.value (feExpand witnessBasis ((0 : Fin 2 → Fin 1 → ℝ) 0) : W1p volume unitDisc2D 2)‖ ^
        2 := by
    have h0v : W1p.value ((0 : witnessSubspace) : W1p volume unitDisc2D 2) = 0 := w1p_value_zero
    rw [show feExpand witnessBasis (witnessUVec 0) = witnessUFwd 1 from
        feExpand_feCoords witnessBasis (witnessUFwd 1), Pi.zero_apply, feExpand_zero, h0v, sub_zero]
    have hval1_ne : W1p.value ((witnessUFwd 1 : witnessSubspace) : W1p volume unitDisc2D 2) ≠ 0 :=
      fun hv0 ↦ witnessUFwd1_ne (Subtype.ext (W1p.ext_value (hv0.trans w1p_value_zero.symm)))
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hval1_ne))
  have hsum_pos : 0 < witnessEps ^ 2 := by
    rw [witnessEps, hsq, Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg hterm0_pos (mul_nonneg (by norm_num) (sq_nonneg _))
  have hnn : 0 ≤ witnessEps := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  nlinarith

private lemma witnessAdj_err_pos :
    witnessUStar 0 ≠ witnessUStarR 0 ∧
      0 < ‖discreteLinearGrad 1 (witnessBasis 0) (witnessUStarR 0) -
        discreteLinearGrad 1 (witnessBasis 0) (witnessUStar 0)‖ := by
  have hweak := linear_adjoint_error_weak_eq witnessUStar_traj witnessUStarR_traj
  let e : Fin 3 → witnessSubspace := fun k ↦ witnessUStarR k - witnessUStar k
  let φ0 := ((witnessBasis 0 : witnessSubspace) : W1p volume unitDisc2D 2)
  let v2 : ℝ := ‖W1p.value φ0‖ ^ 2
  let h2 : ℝ := ‖φ0‖ ^ 2
  have hv2_pos : 0 < v2 := sq_pos_of_pos (norm_pos_iff.mpr witnessBasis_zero_value_ne)
  have hh2_nn : 0 ≤ h2 := sq_nonneg _
  have hbil : (helmholtzBilin unitDisc2D).flip φ0 φ0 = h2 := by
    rw [LinearMap.flip_apply]; exact helmholtzBilin_self unitDisc2D φ0
  have he_step (j : Fin 2) :
      (4 * v2 + h2) * feCoords witnessBasis (e j.castSucc) 0 -
        4 * v2 * feCoords witnessBasis (e j.succ) 0 = witnessUVec j 0 * v2 := by
    have hs := oneMode_adj_err_step_eq witnessBasis hbil witnessUStar_traj witnessUStarR_traj j
    have hdiv : v2 / (1 / 4 : ℝ) = 4 * v2 := by ring
    change (v2 / (1 / 4 : ℝ) + h2) * feCoords witnessBasis (e j.castSucc) 0 -
      (v2 / (1 / 4 : ℝ)) * feCoords witnessBasis (e j.succ) 0 = witnessUVec j 0 * v2 at hs
    rwa [hdiv] at hs
  have hβ2 : feCoords witnessBasis (e 2) 0 = 0 := by
    have he2 : e 2 = 0 := hweak.1
    rw [he2, feCoords_def, LinearEquiv.map_zero, Pi.zero_apply]
  have hβ1_pos : 0 < feCoords witnessBasis (e 1) 0 := by
    have h1 := he_step 1
    simp only [Fin.castSucc_one, Fin.succ_one_eq_two, hβ2, mul_zero, sub_zero] at h1
    have hrhs : 0 < witnessUVec 1 0 * v2 := mul_pos (witnessUVec_pos 1) hv2_pos
    nlinarith
  have hβ0_pos : 0 < feCoords witnessBasis (e 0) 0 := by
    have h0 := he_step 0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    have hrhs : 0 < 4 * v2 * feCoords witnessBasis (e 1) 0 + witnessUVec 0 0 * v2 :=
      add_pos (mul_pos (by positivity) hβ1_pos) (mul_pos (witnessUVec_pos 0) hv2_pos)
    nlinarith
  have hgrad_pos : 0 < ‖discreteLinearGrad 1 (witnessBasis 0) (witnessUStarR 0) -
      discreteLinearGrad 1 (witnessBasis 0) (witnessUStar 0)‖ := by
    rw [norm_discreteLinearGrad_sub_eq, oneMode_val_norm_eq witnessBasis (e 0),
      abs_of_pos hβ0_pos]
    exact mul_pos hβ0_pos (norm_pos_iff.mpr witnessBasis_zero_value_ne)
  have hu_ne : witnessUStar 0 ≠ witnessUStarR 0 := fun heq ↦ by
    have hsub : discreteLinearGrad 1 (witnessBasis 0) (witnessUStarR 0) -
        discreteLinearGrad 1 (witnessBasis 0) (witnessUStar 0) = 0 :=
      sub_eq_zero.mpr (congrArg (discreteLinearGrad 1 (witnessBasis 0)) heq.symm)
    have h0 : ‖discreteLinearGrad 1 (witnessBasis 0) (witnessUStarR 0) -
        discreteLinearGrad 1 (witnessBasis 0) (witnessUStar 0)‖ = 0 :=
      (congrArg norm hsub).trans norm_zero
    exact lt_irrefl 0 (h0 ▸ hgrad_pos)
  exact ⟨hu_ne, hgrad_pos⟩

private lemma witnessGrad_bound :
    ‖discreteLinearGrad 1 (witnessBasis 0) (witnessUStarR 0) -
      discreteLinearGrad 1 (witnessBasis 0) (witnessUStar 0)‖ ≤ witnessEps := by
  have hbound := linear_pde_gradient_error_bound (γ := 1) (u₀ := witnessBasis 0)
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 - 2 * (0 : ℝ) * (1 / 4)) witnessBasis
    (garding_coercive_flip witness_coercive) poincare_h1_one
    witnessUStar_traj witnessUStarR_traj (le_refl witnessEps)
  have hsimp : (1 : ℝ) * Real.sqrt (Real.exp ((2 * (0 : ℝ) / (1 - 2 * (0 : ℝ) * (1 / 4))) *
      (((2 : ℕ) : ℝ) * (1 / 4))) / 1) * witnessEps = witnessEps := by norm_num
  dsimp only at hbound; rwa [hsimp] at hbound

private lemma witnessEps_eq :
    (weightedMatrixOp (posDef_l2MassMatrix witnessBasis)
      (scaledSnapshotMatrix (1 / 4) witnessUVec -
        scaledSnapshotMatrix (1 / 4) (0 : Fin 2 → Fin 1 → ℝ))).hilbertSchmidtNorm = witnessEps :=
  rfl
end WitnessConstruction

/-- Concrete non-degenerate intended-domain witness on the open unit disc `unitDisc2D ⊆ ℝ²`:
constructs a nontrivial zero-boundary FE subspace `V_h ≤ (w1p0Submodule volume unitDisc2D 2)` with
basis `φ`, a nonzero forward PDE trajectory `uFwd` (`uVec ≠ uApproxVec`, `0 < ε`), unique exact and
compressed adjoint trajectories `uStar ≠ uStarR`, nonzero gradient error `0 < ‖ξ‖`, and the verified
gradient error bound `‖ξ‖ ≤ ε`. -/
theorem unitDisc2D_linear_pde_gradient_error_witness :
    ∃ (V_h : Submodule ℝ (W1p volume unitDisc2D 2)) (φ : Module.Basis (Fin 1) ℝ V_h)
      (u₀ : V_h) (uFwd : Fin 3 → V_h) (uHat : Fin 2 → DomainL2 unitDisc2D)
      (uVec uApproxVec : Fin 2 → Fin 1 → ℝ) (uStar uStarR : Fin 3 → V_h) (ε : ℝ),
      V_h ≤ (w1p0Submodule volume unitDisc2D 2).toSubmodule ∧ Nontrivial V_h ∧
      uVec ≠ uApproxVec ∧ 0 < ε ∧ uStar 0 ≠ uStarR 0 ∧
      0 < ‖discreteLinearGrad 1 u₀ (uStarR 0) - discreteLinearGrad 1 u₀ (uStar 0)‖ ∧
      IsLinearForwardTrajectory (1 / 4) (helmholtzBilin unitDisc2D) 0 u₀ uFwd ∧
      (∀ j : Fin 2, feExpand φ (uVec j) = uFwd j.succ) ∧
      IsLinearAdjointTrajectory (1 / 4) (helmholtzBilin unitDisc2D).flip uHat
        (fun j ↦ feExpand φ (uVec j)) uStar ∧
      IsLinearAdjointTrajectory (1 / 4) (helmholtzBilin unitDisc2D).flip uHat
        (fun j ↦ feExpand φ (uApproxVec j)) uStarR ∧
      (weightedMatrixOp (posDef_l2MassMatrix φ)
          (scaledSnapshotMatrix (1 / 4) uVec -
            scaledSnapshotMatrix (1 / 4) uApproxVec)).hilbertSchmidtNorm = ε ∧
      ‖discreteLinearGrad 1 u₀ (uStarR 0) - discreteLinearGrad 1 u₀ (uStar 0)‖ ≤ ε :=
  have hu₀_ne : witnessBasis 0 ≠ 0 := fun h0 ↦ witnessBasis_zero_value_ne <|
    (congrArg (fun x : witnessSubspace ↦ W1p.value (x : W1p volume unitDisc2D 2)) h0).trans
      w1p_value_zero
  have hVh_le : witnessSubspace ≤ (w1p0Submodule volume unitDisc2D 2).toSubmodule :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun _ ↦ witnessW0.2)
  have huVec_ne : witnessUVec ≠ 0 := fun heq ↦ witnessUFwd1_ne <|
    (feExpand_feCoords witnessBasis (witnessUFwd 1)).symm.trans
      ((congrArg (feExpand witnessBasis) (congrFun heq 0)).trans (feExpand_zero witnessBasis))
  ⟨witnessSubspace, witnessBasis, witnessBasis 0, witnessUFwd, witnessUHat, witnessUVec,
    (0 : Fin 2 → Fin 1 → ℝ), witnessUStar, witnessUStarR, witnessEps, hVh_le,
    ⟨⟨witnessBasis 0, 0, hu₀_ne⟩⟩, huVec_ne, witnessEps_pos, witnessAdj_err_pos.1,
    witnessAdj_err_pos.2, witnessUFwd_ex.choose_spec.1,
    fun j ↦ feExpand_feCoords witnessBasis (witnessUFwd j.succ), witnessUStar_traj,
    witnessUStarR_traj, witnessEps_eq, witnessGrad_bound⟩

end WellPosednessAndWitness

end Papers.arxiv_2404_09323.LinearPDE
