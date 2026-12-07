module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2406_11708.PolarExpectations
public import Papers.arxiv_2406_11708.TimeFractional

/-!
# Tempered Fractional PDE Operators, PINN Loss Formulations, and Fabricated Benchmarks

This module formalizes the tempered fractional advection-diffusion PDE operator, hard-constrained
PINN ansatzes, forward and inverse empirical loss functions, and high-dimensional two-body and
three-body fabricated benchmark solutions from Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, and
George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional and Tempered Fractional
PDEs with Physics-Informed Neural Networks* (`arXiv:2406.11708v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_11708.temperedFractionalPdeOp`,
  `Papers.arxiv_2406_11708.temperedFractionalPdeOp_untempered`,
  `Papers.arxiv_2406_11708.hardBoundaryAnsatz`,
  `Papers.arxiv_2406_11708.hardBoundaryAnsatz_eq_zero_of_notMem`,
  `Papers.arxiv_2406_11708.unitBallHardFactor`,
  `Papers.arxiv_2406_11708.spaceTimeUnitBallAnsatz`,
  `Papers.arxiv_2406_11708.spaceTimeUnitBallAnsatz_at_zero`,
  `Papers.arxiv_2406_11708.spaceTimeUnitBallAnsatz_eq_zero_of_notMem_ball`,
  `Papers.arxiv_2406_11708.pinnInitialLoss`,
  `Papers.arxiv_2406_11708.pinnResidualLoss`,
  `Papers.arxiv_2406_11708.pinnDataLoss`,
  `Papers.arxiv_2406_11708.pinnForwardLoss`,
  `Papers.arxiv_2406_11708.pinnInverseLoss`:
  tempered fractional advection-diffusion operator, hard-constrained boundary/initial surrogate
  ansatzes, and PINN loss functionals (Eqs. (1)–(3), (6)–(12), (33)–(34)).
* `Papers.arxiv_2406_11708.twoBodyFabricatedSol`,
  `Papers.arxiv_2406_11708.threeBodyFabricatedSol`,
  `Papers.arxiv_2406_11708.timeDependentTwoBodySol`,
  `Papers.arxiv_2406_11708.tendsto_principalValue_twoBodyFabricatedSol`,
  `Papers.arxiv_2406_11708.twoBodyFabricatedSol_gamma_sphere_expectation`,
  `Papers.arxiv_2406_11708.threeBodyFabricatedSol_gamma_sphere_expectation`,
  `Papers.arxiv_2406_11708.timeDependentTwoBodySol_gamma_sphere_expectation`:
  high-dimensional two-body and three-body fabricated solutions (Eqs. (30)–(31), (35)), exterior
  vanishing, interior `C²` regularity, boundedness, Cauchy principal value convergence, and
  `Gamma(2 - α, λ)` spherical expectation representations.

## Source correspondence

`0_main_tfPINN.tex` (`arXiv:2406.11708v1`):
* Eqs. (1)–(3) and Eq. (6) (lines 167–171, 189–193, 213): `temperedFractionalPdeOp`,
  `temperedFractionalPdeOp_untempered`.
* Section 3.2, Eqs. (7)–(12) and lines 260, 264, 456, 550: `hardBoundaryAnsatz`,
  `unitBallHardFactor`, `spaceTimeUnitBallAnsatz`, `pinnInitialLoss`, `pinnResidualLoss`,
  `pinnDataLoss`, `pinnForwardLoss`, `pinnInverseLoss`.
* Sections 5.2–5.4, Eqs. (30)–(31), (35) (lines 485–490, 542): `twoBodyFabricatedSol`,
  `threeBodyFabricatedSol`, `timeDependentTwoBodySol`, and their principal value and
  Gamma-sphere expectation theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Tempered Fractional PDE Operator and PINN Formulations (Eqs. (1)–(3), (6)–(12)) -/

section PdeAndPinn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Time-tempered space-tempered fractional advection-diffusion PDE operator (Eqs. (1), (6)):
`L^φ[u](x, t) = ∂^{γ, λ_t} u(x, t) / ∂t^γ + c (-Δ_{λ_x})^{α / 2} u(x, t) + ⟨v, ∇_x u(x, t)⟩`. -/
def temperedFractionalPdeOp (γ lam_t c lam_x α : ℝ) (v : E)
    (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  temperedCaputoIntegral γ lam_t (u x) t +
    c * temperedFracLaplacian lam_x α (fun y ↦ u y t) x +
    inner ℝ v (gradient (fun y ↦ u y t) x)

/-- Definitional expansion of `temperedFractionalPdeOp`. -/
theorem temperedFractionalPdeOp_def (γ lam_t c lam_x α : ℝ) (v : E)
    (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    temperedFractionalPdeOp γ lam_t c lam_x α v u x t =
      temperedCaputoIntegral γ lam_t (u x) t +
        c * temperedFracLaplacian lam_x α (fun y ↦ u y t) x +
        inner ℝ v (gradient (fun y ↦ u y t) x) := by
  unfold temperedFractionalPdeOp; rfl

/-- At zero tempering `λ_t = λ_x = 0`, `temperedFractionalPdeOp` reduces to the fractional
advection-diffusion operator with `MeasureTheory.caputoDeriv` (line 213). -/
theorem temperedFractionalPdeOp_untempered (γ c α : ℝ) (v : E)
    (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    temperedFractionalPdeOp γ 0 c 0 α v u x t =
      caputoDeriv γ 0 (u x) t +
        c * temperedFracLaplacian 0 α (fun y ↦ u y t) x +
        inner ℝ v (gradient (fun y ↦ u y t) x) := by
  rw [temperedFractionalPdeOp_def, temperedCaputoIntegral_lam_zero]

/-- Hard-constrained exterior-boundary PINN ansatz `u_θ(x, t) = ρ(x) * u_θ^{NN}(x, t)`
(Eq. (7), line 232). -/
def hardBoundaryAnsatz {F : Type*} (ρ : F → ℝ) (uNN : F → ℝ → ℝ) (x : F) (t : ℝ) : ℝ :=
  ρ x * uNN x t

/-- Definitional expansion of `hardBoundaryAnsatz`. -/
theorem hardBoundaryAnsatz_def {F : Type*} (ρ : F → ℝ) (uNN : F → ℝ → ℝ) (x : F) (t : ℝ) :
    hardBoundaryAnsatz ρ uNN x t = ρ x * uNN x t := by
  unfold hardBoundaryAnsatz; rfl

/-- Whenever `ρ` vanishes on `Ωᶜ`, `hardBoundaryAnsatz ρ uNN` satisfies the exterior Dirichlet
condition `u(x, t) = 0` for all `x ∈ Ωᶜ` and all `t : ℝ` (Eq. (3)). -/
theorem hardBoundaryAnsatz_eq_zero_of_notMem {F : Type*} {Ω : Set F} {ρ : F → ℝ}
    (hρ : ∀ x ∉ Ω, ρ x = 0) (uNN : F → ℝ → ℝ) {x : F} (hx : x ∉ Ω) (t : ℝ) :
    hardBoundaryAnsatz ρ uNN x t = 0 := by
  rw [hardBoundaryAnsatz_def, hρ x hx, zero_mul]

/-- Unit-ball hard-constraint distance factor `ReLU(1 - ‖x‖²) = max 0 (1 - ‖x‖²)`
(lines 456, 486, 489, 504, 550, 607). -/
def unitBallHardFactor {F : Type*} [NormedAddCommGroup F] (x : F) : ℝ :=
  max 0 (1 - ‖x‖ ^ 2)

/-- Definitional expansion of `unitBallHardFactor`. -/
theorem unitBallHardFactor_def {F : Type*} [NormedAddCommGroup F] (x : F) :
    unitBallHardFactor x = max 0 (1 - ‖x‖ ^ 2) := by
  unfold unitBallHardFactor; rfl

/-- On the open unit ball `Metric.ball 0 1`, `unitBallHardFactor x = 1 - ‖x‖²`. -/
theorem unitBallHardFactor_eq_on_ball {F : Type*} [NormedAddCommGroup F] {x : F}
    (hx : x ∈ Metric.ball (0 : F) 1) :
    unitBallHardFactor x = 1 - ‖x‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hx
  have hle : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [unitBallHardFactor_def, max_eq_right (sub_nonneg.mpr hle)]

/-- Strict positivity of `unitBallHardFactor` on `Metric.ball 0 1`. -/
theorem unitBallHardFactor_pos_of_mem_ball {F : Type*} [NormedAddCommGroup F] {x : F}
    (hx : x ∈ Metric.ball (0 : F) 1) :
    0 < unitBallHardFactor x := by
  rw [unitBallHardFactor_eq_on_ball hx]
  rw [mem_ball_zero_iff] at hx
  nlinarith [norm_nonneg x]

/-- Exterior vanishing of `unitBallHardFactor` on `(Metric.ball 0 1)ᶜ`. -/
theorem unitBallHardFactor_eq_zero_of_notMem_ball {F : Type*} [NormedAddCommGroup F] {x : F}
    (hx : x ∉ Metric.ball (0 : F) 1) :
    unitBallHardFactor x = 0 := by
  rw [mem_ball_zero_iff, not_lt] at hx
  have hge : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  rw [unitBallHardFactor_def, max_eq_left (sub_nonpos.mpr hge)]

/-- Boundedness of `unitBallHardFactor` in `[0, 1]` on any normed space. -/
theorem unitBallHardFactor_mem_Icc {F : Type*} [NormedAddCommGroup F] (x : F) :
    unitBallHardFactor x ∈ Icc (0 : ℝ) 1 := by
  rw [unitBallHardFactor_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [sq_nonneg ‖x‖])⟩

/-- Continuity of `unitBallHardFactor` on any normed space. -/
theorem continuous_unitBallHardFactor {F : Type*} [NormedAddCommGroup F] :
    Continuous (unitBallHardFactor (F := F)) := by
  unfold unitBallHardFactor
  fun_prop

/-- Smoothness (`ContDiffOn ℝ n`) of `unitBallHardFactor` on the open unit ball of a real inner
product space. -/
theorem contDiffOn_unitBallHardFactor {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (unitBallHardFactor (F := F)) (Metric.ball 0 1) := by
  have hv : ContDiff ℝ n (fun x : F ↦ 1 - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  exact hv.contDiffOn.congr fun x hx ↦ unitBallHardFactor_eq_on_ball hx

/-- Space-time unit-ball hard-constrained PINN ansatz `t * ReLU(1 - ‖x‖²) * u_θ(x, t)`
(line 550), automatically enforcing both `u(x, 0) = 0` and `u(x, t) = 0` for `‖x‖ ≥ 1`. -/
def spaceTimeUnitBallAnsatz {F : Type*} [NormedAddCommGroup F]
    (uNN : F → ℝ → ℝ) (x : F) (t : ℝ) : ℝ :=
  t * unitBallHardFactor x * uNN x t

/-- Definitional expansion of `spaceTimeUnitBallAnsatz`. -/
theorem spaceTimeUnitBallAnsatz_def {F : Type*} [NormedAddCommGroup F]
    (uNN : F → ℝ → ℝ) (x : F) (t : ℝ) :
    spaceTimeUnitBallAnsatz uNN x t = t * unitBallHardFactor x * uNN x t := by
  unfold spaceTimeUnitBallAnsatz; rfl

/-- `spaceTimeUnitBallAnsatz` satisfies the zero initial condition `u(x, 0) = 0` identically
(Eq. (33)). -/
@[simp]
theorem spaceTimeUnitBallAnsatz_at_zero {F : Type*} [NormedAddCommGroup F]
    (uNN : F → ℝ → ℝ) (x : F) :
    spaceTimeUnitBallAnsatz uNN x 0 = 0 := by
  simp [spaceTimeUnitBallAnsatz_def]

/-- `spaceTimeUnitBallAnsatz` satisfies the exterior boundary condition `u(x, t) = 0` for all
`x ∉ Metric.ball 0 1` (Eq. (34)). -/
theorem spaceTimeUnitBallAnsatz_eq_zero_of_notMem_ball {F : Type*} [NormedAddCommGroup F]
    (uNN : F → ℝ → ℝ) {x : F} (hx : x ∉ Metric.ball (0 : F) 1) (t : ℝ) :
    spaceTimeUnitBallAnsatz uNN x t = 0 := by
  rw [spaceTimeUnitBallAnsatz_def, unitBallHardFactor_eq_zero_of_notMem_ball hx, mul_zero,
    zero_mul]

/-- Empirical initial-condition mean-squared loss `L_initial` (Eq. (8), line 240). -/
def pinnInitialLoss {F : Type*} {N : ℕ} (pts : Fin N → F)
    (u : F → ℝ → ℝ) (g : F → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, (u (pts n) 0 - g (pts n)) ^ 2

/-- Definitional expansion of `pinnInitialLoss`. -/
theorem pinnInitialLoss_def {F : Type*} {N : ℕ} (pts : Fin N → F)
    (u : F → ℝ → ℝ) (g : F → ℝ) :
    pinnInitialLoss pts u g = (N : ℝ)⁻¹ * ∑ n : Fin N, (u (pts n) 0 - g (pts n)) ^ 2 := by
  unfold pinnInitialLoss; rfl

/-- Empirical PDE residual mean-squared loss `L_residual` (Eq. (9), line 245). -/
def pinnResidualLoss {N : ℕ} (pts : Fin N → E × ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N,
    (temperedFractionalPdeOp γ lam_t c lam_x α v u (pts n).1 (pts n).2 - f (pts n).1 (pts n).2) ^ 2

/-- Definitional expansion of `pinnResidualLoss`. -/
theorem pinnResidualLoss_def {N : ℕ} (pts : Fin N → E × ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) :
    pinnResidualLoss pts γ lam_t c lam_x α v u f =
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        (temperedFractionalPdeOp γ lam_t c lam_x α v u (pts n).1 (pts n).2 -
          f (pts n).1 (pts n).2) ^ 2 := by
  unfold pinnResidualLoss; rfl

/-- Empirical observation data mean-squared loss `L_data` (Eq. (10), line 251). -/
def pinnDataLoss {F : Type*} {N : ℕ} (pts : Fin N → F × ℝ) (obs : Fin N → ℝ)
    (u : F → ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, (u (pts n).1 (pts n).2 - obs n) ^ 2

/-- Definitional expansion of `pinnDataLoss`. -/
theorem pinnDataLoss_def {F : Type*} {N : ℕ} (pts : Fin N → F × ℝ) (obs : Fin N → ℝ)
    (u : F → ℝ → ℝ) :
    pinnDataLoss pts obs u = (N : ℝ)⁻¹ * ∑ n : Fin N, (u (pts n).1 (pts n).2 - obs n) ^ 2 := by
  unfold pinnDataLoss; rfl

/-- Weighted composite PINN loss for the forward problem (Eq. (11), line 260). -/
def pinnForwardLoss {N_init N_res : ℕ}
    (w_init w_res : ℝ) (pts_init : Fin N_init → E) (pts_res : Fin N_res → E × ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) (g : E → ℝ) : ℝ :=
  w_init * pinnInitialLoss pts_init u g +
    w_res * pinnResidualLoss pts_res γ lam_t c lam_x α v u f

/-- Definitional expansion of `pinnForwardLoss`. -/
theorem pinnForwardLoss_def {N_init N_res : ℕ}
    (w_init w_res : ℝ) (pts_init : Fin N_init → E) (pts_res : Fin N_res → E × ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) (g : E → ℝ) :
    pinnForwardLoss w_init w_res pts_init pts_res γ lam_t c lam_x α v u f g =
      w_init * pinnInitialLoss pts_init u g +
        w_res * pinnResidualLoss pts_res γ lam_t c lam_x α v u f := by
  unfold pinnForwardLoss; rfl

/-- Weighted composite PINN loss for the inverse problem (Eq. (12), line 264). -/
def pinnInverseLoss {N_init N_res N_data : ℕ}
    (w_init w_res w_data : ℝ) (pts_init : Fin N_init → E) (pts_res : Fin N_res → E × ℝ)
    (pts_data : Fin N_data → E × ℝ) (obs : Fin N_data → ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) (g : E → ℝ) : ℝ :=
  w_init * pinnInitialLoss pts_init u g +
    w_res * pinnResidualLoss pts_res γ lam_t c lam_x α v u f +
    w_data * pinnDataLoss pts_data obs u

/-- Definitional expansion of `pinnInverseLoss`. -/
theorem pinnInverseLoss_def {N_init N_res N_data : ℕ}
    (w_init w_res w_data : ℝ) (pts_init : Fin N_init → E) (pts_res : Fin N_res → E × ℝ)
    (pts_data : Fin N_data → E × ℝ) (obs : Fin N_data → ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) (g : E → ℝ) :
    pinnInverseLoss w_init w_res w_data pts_init pts_res pts_data obs γ lam_t c lam_x α v u f g =
      w_init * pinnInitialLoss pts_init u g +
        w_res * pinnResidualLoss pts_res γ lam_t c lam_x α v u f +
        w_data * pinnDataLoss pts_data obs u := by
  unfold pinnInverseLoss; rfl

/-- Nonnegativity of `pinnInitialLoss`, `pinnResidualLoss`, and `pinnDataLoss`. -/
theorem pinnLosses_nonneg {N_init N_res N_data : ℕ}
    (pts_init : Fin N_init → E) (pts_res : Fin N_res → E × ℝ)
    (pts_data : Fin N_data → E × ℝ) (obs : Fin N_data → ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) (g : E → ℝ) :
    0 ≤ pinnInitialLoss pts_init u g ∧
      0 ≤ pinnResidualLoss pts_res γ lam_t c lam_x α v u f ∧
      0 ≤ pinnDataLoss pts_data obs u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pinnInitialLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [pinnResidualLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [pinnDataLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every exact solution of the PDE, initial condition, and observation data achieves zero
`pinnInverseLoss` (and hence zero `pinnForwardLoss`). -/
theorem pinnInverseLoss_eq_zero_of_exact {N_init N_res N_data : ℕ}
    (w_init w_res w_data : ℝ) (pts_init : Fin N_init → E) (pts_res : Fin N_res → E × ℝ)
    (pts_data : Fin N_data → E × ℝ) (obs : Fin N_data → ℝ)
    (γ lam_t c lam_x α : ℝ) (v : E) (u f : E → ℝ → ℝ) (g : E → ℝ)
    (hinit : ∀ n, u (pts_init n) 0 = g (pts_init n))
    (hres : ∀ n, temperedFractionalPdeOp γ lam_t c lam_x α v u (pts_res n).1 (pts_res n).2 =
      f (pts_res n).1 (pts_res n).2)
    (hdata : ∀ n, u (pts_data n).1 (pts_data n).2 = obs n) :
    pinnInverseLoss w_init w_res w_data pts_init pts_res pts_data obs
      γ lam_t c lam_x α v u f g = 0 := by
  simp [pinnInverseLoss, pinnInitialLoss_def, pinnResidualLoss_def, pinnDataLoss_def,
    hinit, hres, hdata]

end PdeAndPinn

/-! ### 2. Two-Body and Three-Body High-Dimensional Fabricated Solutions (Eqs. (30)–(31), (35)) -/

section FabricatedBenchmarks

/-- High-dimensional two-body interaction fabricated solution (Eq. (30), line 486):
`u_{two-body}(x) = ReLU(1 - ‖x‖²) ∑_{i = 1}^{d - 1}
  c_i sin(x_i + cos(x_{i + 1}) + x_{i + 1} cos(x_i))`. -/
def twoBodyFabricatedSol {d : ℕ} (c : Fin (d - 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unitBallHardFactor x *
    ∑ i : Fin (d - 1),
      c i * Real.sin (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
        x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩))

/-- Definitional expansion of `twoBodyFabricatedSol`. -/
theorem twoBodyFabricatedSol_def {d : ℕ} (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoBodyFabricatedSol c x =
      unitBallHardFactor x *
        ∑ i : Fin (d - 1),
          c i * Real.sin (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
            x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩)) := by
  unfold twoBodyFabricatedSol; rfl

/-- High-dimensional three-body interaction fabricated solution (Eq. (31), line 489):
`u_{three-body}(x) = ReLU(1 - ‖x‖²) ∑_{i = 1}^{d - 2} c_i exp(x_i x_{i + 1} x_{i + 2})`. -/
def threeBodyFabricatedSol {d : ℕ} (c : Fin (d - 2) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unitBallHardFactor x *
    ∑ i : Fin (d - 2),
      c i * Real.exp (x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ * x ⟨i.val + 2, by omega⟩)

/-- Definitional expansion of `threeBodyFabricatedSol`. -/
theorem threeBodyFabricatedSol_def {d : ℕ} (c : Fin (d - 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    threeBodyFabricatedSol c x =
      unitBallHardFactor x *
        ∑ i : Fin (d - 2),
          c i * Real.exp (x ⟨i.val, by omega⟩ *
            x ⟨i.val + 1, by omega⟩ * x ⟨i.val + 2, by omega⟩) := by
  unfold threeBodyFabricatedSol; rfl

/-- Time-dependent coupled two-body fabricated solution (Eq. (35), line 542):
`u_{two-body}(x, t) = ReLU(1 - ‖x‖²) ∑_{i = 1}^{d - 1}
  c_i sin(t (x_i + cos(x_{i + 1}) + x_{i + 1} cos(x_i)))`. -/
def timeDependentTwoBodySol {d : ℕ} (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  unitBallHardFactor x *
    ∑ i : Fin (d - 1),
      c i * Real.sin (t * (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
        x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩)))

/-- Definitional expansion of `timeDependentTwoBodySol`. -/
theorem timeDependentTwoBodySol_def {d : ℕ} (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeDependentTwoBodySol c x t =
      unitBallHardFactor x *
        ∑ i : Fin (d - 1),
          c i * Real.sin (t * (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
            x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩))) := by
  unfold timeDependentTwoBodySol; rfl

/-- Exterior vanishing of `twoBodyFabricatedSol` outside `Metric.ball 0 1`. -/
theorem twoBodyFabricatedSol_eq_zero_of_notMem_ball {d : ℕ} (c : Fin (d - 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball 0 1) :
    twoBodyFabricatedSol c x = 0 := by
  rw [twoBodyFabricatedSol, unitBallHardFactor_eq_zero_of_notMem_ball hx, zero_mul]

/-- Exterior vanishing of `threeBodyFabricatedSol` outside `Metric.ball 0 1`. -/
theorem threeBodyFabricatedSol_eq_zero_of_notMem_ball {d : ℕ} (c : Fin (d - 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball 0 1) :
    threeBodyFabricatedSol c x = 0 := by
  rw [threeBodyFabricatedSol, unitBallHardFactor_eq_zero_of_notMem_ball hx, zero_mul]

/-- Initial vanishing `timeDependentTwoBodySol c x 0 = 0` (Eq. (33)). -/
@[simp]
theorem timeDependentTwoBodySol_at_zero {d : ℕ} (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    timeDependentTwoBodySol c x 0 = 0 := by
  simp [timeDependentTwoBodySol]

/-- Exterior vanishing of `timeDependentTwoBodySol` outside `Metric.ball 0 1` (Eq. (34)). -/
theorem timeDependentTwoBodySol_eq_zero_of_notMem_ball {d : ℕ} (c : Fin (d - 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball 0 1) (t : ℝ) :
    timeDependentTwoBodySol c x t = 0 := by
  rw [timeDependentTwoBodySol, unitBallHardFactor_eq_zero_of_notMem_ball hx, zero_mul]

private lemma contDiff_coord_euclideanSpace {d : ℕ} (k : Fin d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) :=
  ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

/-- Smoothness (`ContDiffOn ℝ n`, including `n = ⊤`) of `twoBodyFabricatedSol` on
`Metric.ball 0 1`. -/
theorem contDiffOn_twoBodyFabricatedSol {d : ℕ} (c : Fin (d - 1) → ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (twoBodyFabricatedSol c) (Metric.ball 0 1) := by
  refine contDiffOn_unitBallHardFactor.mul (ContDiff.sum fun i _ ↦ ?_).contDiffOn
  have h1 := contDiff_coord_euclideanSpace (d := d) ⟨i.val, by omega⟩ (n := n)
  have h2 := contDiff_coord_euclideanSpace (d := d) ⟨i.val + 1, by omega⟩ (n := n)
  exact contDiff_const.mul (Real.contDiff_sin.comp ((h1.add (Real.contDiff_cos.comp h2)).add
    (h2.mul (Real.contDiff_cos.comp h1))))

/-- Smoothness (`ContDiffOn ℝ n`) of `threeBodyFabricatedSol` on `Metric.ball 0 1`. -/
theorem contDiffOn_threeBodyFabricatedSol {d : ℕ} (c : Fin (d - 2) → ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (threeBodyFabricatedSol c) (Metric.ball 0 1) := by
  refine contDiffOn_unitBallHardFactor.mul (ContDiff.sum fun i _ ↦ ?_).contDiffOn
  have h1 := contDiff_coord_euclideanSpace (d := d) ⟨i.val, by omega⟩ (n := n)
  have h2 := contDiff_coord_euclideanSpace (d := d) ⟨i.val + 1, by omega⟩ (n := n)
  have h3 := contDiff_coord_euclideanSpace (d := d) ⟨i.val + 2, by omega⟩ (n := n)
  exact contDiff_const.mul (Real.contDiff_exp.comp ((h1.mul h2).mul h3))

/-- Spatial smoothness (`ContDiffOn ℝ n`) of `x ↦ timeDependentTwoBodySol c x t` on
`Metric.ball 0 1`. -/
theorem contDiffOn_timeDependentTwoBodySol_space {d : ℕ} (c : Fin (d - 1) → ℝ) (t : ℝ)
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun x ↦ timeDependentTwoBodySol c x t) (Metric.ball 0 1) := by
  refine contDiffOn_unitBallHardFactor.mul (ContDiff.sum fun i _ ↦ ?_).contDiffOn
  have h1 := contDiff_coord_euclideanSpace (d := d) ⟨i.val, by omega⟩ (n := n)
  have h2 := contDiff_coord_euclideanSpace (d := d) ⟨i.val + 1, by omega⟩ (n := n)
  exact contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul ((h1.add (Real.contDiff_cos.comp h2)).add
      (h2.mul (Real.contDiff_cos.comp h1)))))

/-- Global boundedness of `twoBodyFabricatedSol c` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_range_twoBodyFabricatedSol {d : ℕ} (c : Fin (d - 1) → ℝ) :
    Bornology.IsBounded (Set.range (twoBodyFabricatedSol c)) := by
  let B : ℝ := ∑ i : Fin (d - 1), |c i|
  refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨B, ?_⟩ ⟨-B, ?_⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only [twoBodyFabricatedSol]
    have hf := unitBallHardFactor_mem_Icc x
    have hs : ∑ i : Fin (d - 1),
        c i * Real.sin (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
          x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩)) ≤ B := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc c i * Real.sin _ ≤ |c i * Real.sin _| := le_abs_self _
        _ = |c i| * |Real.sin _| := abs_mul _ _
        _ ≤ |c i| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |c i| := mul_one _
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [hf.1, hf.2]
  · rintro _ ⟨x, rfl⟩
    dsimp only [twoBodyFabricatedSol]
    have hf := unitBallHardFactor_mem_Icc x
    have hs : -B ≤ ∑ i : Fin (d - 1),
        c i * Real.sin (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
          x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩)) := by
      have h_abs : |∑ i : Fin (d - 1),
          c i * Real.sin (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
            x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩))| ≤ B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
            |>.trans_eq (mul_one _))
      exact (abs_le.mp h_abs).1
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [hf.1, hf.2]

private lemma abs_triple_mul_le_one {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b * c| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have hab : |a| * |b| ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right hab (abs_nonneg c)).trans (by linarith)

/-- Global boundedness of `threeBodyFabricatedSol c` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_range_threeBodyFabricatedSol {d : ℕ} (c : Fin (d - 2) → ℝ) :
    Bornology.IsBounded (Set.range (threeBodyFabricatedSol c)) := by
  let B : ℝ := ∑ i : Fin (d - 2), |c i| * Real.exp 1
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨B, ?_⟩ ⟨-B, ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · dsimp only [threeBodyFabricatedSol]
      have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hcoord : ∀ k : Fin d, |x k| ≤ 1 := fun k ↦
        (Real.norm_eq_abs (x k) ▸ PiLp.norm_apply_le x k).trans hx_norm.le
      have hf := unitBallHardFactor_mem_Icc x
      have hs : ∑ i : Fin (d - 2), c i *
          Real.exp (x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ * x ⟨i.val + 2, by omega⟩) ≤
          B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have harg : x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ * x ⟨i.val + 2, by omega⟩ ≤ 1 :=
          (le_abs_self _).trans (abs_triple_mul_le_one
            (hcoord ⟨i.val, by omega⟩) (hcoord ⟨i.val + 1, by omega⟩)
            (hcoord ⟨i.val + 2, by omega⟩))
        calc c i * Real.exp _ ≤ |c i| * Real.exp _ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
          _ ≤ |c i| * Real.exp 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)
      nlinarith [hf.1, hf.2]
    · rw [threeBodyFabricatedSol_eq_zero_of_notMem_ball c hx]
      exact hB_nonneg
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · dsimp only [threeBodyFabricatedSol]
      have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hcoord : ∀ k : Fin d, |x k| ≤ 1 := fun k ↦
        (Real.norm_eq_abs (x k) ▸ PiLp.norm_apply_le x k).trans hx_norm.le
      have hf := unitBallHardFactor_mem_Icc x
      have hs : -B ≤ ∑ i : Fin (d - 2), c i *
          Real.exp (x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ * x ⟨i.val + 2, by omega⟩) := by
        have h_abs : |∑ i : Fin (d - 2), c i *
            Real.exp (x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ *
              x ⟨i.val + 2, by omega⟩)| ≤ B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          have harg :
              x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ * x ⟨i.val + 2, by omega⟩ ≤ 1 :=
            (le_abs_self _).trans (abs_triple_mul_le_one
              (hcoord ⟨i.val, by omega⟩) (hcoord ⟨i.val + 1, by omega⟩)
              (hcoord ⟨i.val + 2, by omega⟩))
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)
        exact (abs_le.mp h_abs).1
      nlinarith [hf.1, hf.2]
    · rw [threeBodyFabricatedSol_eq_zero_of_notMem_ball c hx]
      linarith

/-- Global spatial boundedness of `x ↦ timeDependentTwoBodySol c x t` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_range_timeDependentTwoBodySol {d : ℕ} (c : Fin (d - 1) → ℝ) (t : ℝ) :
    Bornology.IsBounded (Set.range fun x ↦ timeDependentTwoBodySol c x t) := by
  let B : ℝ := ∑ i : Fin (d - 1), |c i|
  refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨B, ?_⟩ ⟨-B, ?_⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only [timeDependentTwoBodySol]
    have hf := unitBallHardFactor_mem_Icc x
    have hs : ∑ i : Fin (d - 1),
        c i * Real.sin (t * (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
          x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩))) ≤ B := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc c i * Real.sin _ ≤ |c i * Real.sin _| := le_abs_self _
        _ = |c i| * |Real.sin _| := abs_mul _ _
        _ ≤ |c i| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |c i| := mul_one _
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [hf.1, hf.2]
  · rintro _ ⟨x, rfl⟩
    dsimp only [timeDependentTwoBodySol]
    have hf := unitBallHardFactor_mem_Icc x
    have hs : -B ≤ ∑ i : Fin (d - 1),
        c i * Real.sin (t * (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
          x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩))) := by
      have h_abs : |∑ i : Fin (d - 1),
          c i * Real.sin (t * (x ⟨i.val, by omega⟩ + Real.cos (x ⟨i.val + 1, by omega⟩) +
            x ⟨i.val + 1, by omega⟩ * Real.cos (x ⟨i.val, by omega⟩)))| ≤ B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
            |>.trans_eq (mul_one _))
      exact (abs_le.mp h_abs).1
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [hf.1, hf.2]

private lemma continuous_finset_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    {g : ι → α → ℝ} (hg : ∀ i, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i : ι, g i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih
  exact h Finset.univ

private lemma continuous_euclideanSpace_proj {d : ℕ} (k : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) :=
  (EuclideanSpace.proj k).continuous

private lemma continuous_twoBodyFabricatedSol {d : ℕ} (c : Fin (d - 1) → ℝ) :
    Continuous (twoBodyFabricatedSol c) := by
  unfold twoBodyFabricatedSol
  refine continuous_unitBallHardFactor.mul (continuous_finset_sum_univ fun i ↦ ?_)
  have h1 := continuous_euclideanSpace_proj (d := d) ⟨i.val, by omega⟩
  have h2 := continuous_euclideanSpace_proj (d := d) ⟨i.val + 1, by omega⟩
  fun_prop

private lemma continuous_threeBodyFabricatedSol {d : ℕ} (c : Fin (d - 2) → ℝ) :
    Continuous (threeBodyFabricatedSol c) := by
  unfold threeBodyFabricatedSol
  refine continuous_unitBallHardFactor.mul (continuous_finset_sum_univ fun i ↦ ?_)
  have h1 := continuous_euclideanSpace_proj (d := d) ⟨i.val, by omega⟩
  have h2 := continuous_euclideanSpace_proj (d := d) ⟨i.val + 1, by omega⟩
  have h3 := continuous_euclideanSpace_proj (d := d) ⟨i.val + 2, by omega⟩
  fun_prop

private lemma continuous_timeDependentTwoBodySol_space {d : ℕ} (c : Fin (d - 1) → ℝ) (t : ℝ) :
    Continuous (fun x ↦ timeDependentTwoBodySol c x t) := by
  unfold timeDependentTwoBodySol
  refine continuous_unitBallHardFactor.mul (continuous_finset_sum_univ fun i ↦ ?_)
  have h1 := continuous_euclideanSpace_proj (d := d) ⟨i.val, by omega⟩
  have h2 := continuous_euclideanSpace_proj (d := d) ⟨i.val + 1, by omega⟩
  fun_prop

/-- Cauchy principal value convergence of the tempered singular integral for `twoBodyFabricatedSol`
at every interior point `x ∈ Metric.ball 0 1` (`0 < α < 2`, `0 ≤ λ`). -/
theorem tendsto_principalValue_twoBodyFabricatedSol {d : ℕ} (c : Fin (d - 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) {lam α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 ≤ lam) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y in {y : EuclideanSpace ℝ (Fin d) | ε < ‖x - y‖},
        (twoBodyFabricatedSol c x - twoBodyFabricatedSol c y) /
          (Real.exp (lam * ‖x - y‖) * ‖x - y‖ ^ ((d : ℝ) + α)))
      (𝓝[>] 0)
      (𝓝 (temperedSingularIntegral lam α (twoBodyFabricatedSol c) x)) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  simpa only [hd] using tendsto_principalValue_tempered
    ((contDiffOn_twoBodyFabricatedSol c).contDiffAt (isOpen_ball.mem_nhds hx))
    (continuous_twoBodyFabricatedSol c).aestronglyMeasurable
    (isBounded_range_twoBodyFabricatedSol c) hα0 hα2 hlam

/-- `Gamma(2 - α, λ)` spherical expectation representation (Eq. (19)) for `twoBodyFabricatedSol`
at every interior point `x ∈ Metric.ball 0 1` (`1 ≤ d`, `0 < α < 2`, `0 < λ`). -/
theorem twoBodyFabricatedSol_gamma_sphere_expectation {d : ℕ} [NeZero d]
    (c : Fin (d - 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1)
    {lam α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    temperedSingularIntegral lam α (twoBodyFabricatedSol c) x =
      (1 / 2 : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
        (Real.Gamma (2 - α) / lam ^ (2 - α)) *
        ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ,
          secondDiff (twoBodyFabricatedSol c) x (p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) /
            p.2 ^ 2
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
              (gammaMeasure (2 - α) lam)) :=
  temperedSingularIntegral_eq_gamma_sphere_expectation hα0 hα2 hlam
    ((contDiffOn_twoBodyFabricatedSol c).contDiffAt (isOpen_ball.mem_nhds hx))
    (continuous_twoBodyFabricatedSol c).aestronglyMeasurable
    (isBounded_range_twoBodyFabricatedSol c)

/-- `Gamma(2 - α, λ)` spherical expectation representation (Eq. (19)) for `threeBodyFabricatedSol`
at every interior point `x ∈ Metric.ball 0 1` (`1 ≤ d`, `0 < α < 2`, `0 < λ`). -/
theorem threeBodyFabricatedSol_gamma_sphere_expectation {d : ℕ} [NeZero d]
    (c : Fin (d - 2) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1)
    {lam α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    temperedSingularIntegral lam α (threeBodyFabricatedSol c) x =
      (1 / 2 : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
        (Real.Gamma (2 - α) / lam ^ (2 - α)) *
        ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ,
          secondDiff (threeBodyFabricatedSol c) x (p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) /
            p.2 ^ 2
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
              (gammaMeasure (2 - α) lam)) :=
  temperedSingularIntegral_eq_gamma_sphere_expectation hα0 hα2 hlam
    ((contDiffOn_threeBodyFabricatedSol c).contDiffAt (isOpen_ball.mem_nhds hx))
    (continuous_threeBodyFabricatedSol c).aestronglyMeasurable
    (isBounded_range_threeBodyFabricatedSol c)

/-- `Gamma(2 - α, λ)` spherical expectation representation (Eq. (19)) for
`timeDependentTwoBodySol` at every interior point `x ∈ Metric.ball 0 1` and time `t : ℝ`. -/
theorem timeDependentTwoBodySol_gamma_sphere_expectation {d : ℕ} [NeZero d]
    (c : Fin (d - 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) (t : ℝ)
    {lam α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    temperedSingularIntegral lam α (fun y ↦ timeDependentTwoBodySol c y t) x =
      (1 / 2 : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
        (Real.Gamma (2 - α) / lam ^ (2 - α)) *
        ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ,
          secondDiff (fun y ↦ timeDependentTwoBodySol c y t) x
              (p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) /
            p.2 ^ 2
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
              (gammaMeasure (2 - α) lam)) :=
  temperedSingularIntegral_eq_gamma_sphere_expectation hα0 hα2 hlam
    ((contDiffOn_timeDependentTwoBodySol_space c t).contDiffAt (isOpen_ball.mem_nhds hx))
    (continuous_timeDependentTwoBodySol_space c t).aestronglyMeasurable
    (isBounded_range_timeDependentTwoBodySol c t)

end FabricatedBenchmarks

end Papers.arxiv_2406_11708
