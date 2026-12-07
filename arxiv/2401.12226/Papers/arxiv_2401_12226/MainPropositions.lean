module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v2),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12226.SpatialDiscretization
public import Papers.arxiv_2401_12226.CrankNicolsonManufactured
public import Papers.arxiv_2401_12226.GhostPointOperators
public import Papers.arxiv_2401_12226.PicardScheme
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete Multiscale Advection-Diffusion Propositions and Benchmark Non-Vacuity

Concrete synthesis of the fourth-order spatial discretizations on uniform Cartesian grids and
curved ghost-point domains with the recursive oscillatory Picard time-integration schemes up to
third order, together with oscillatory velocity profiles, Gaussian initial data, and joint
intended-domain non-vacuity verification under standard Lean axioms (`arXiv:2401.12226v2`).

## Main declarations

* `Papers.arxiv_2401_12226.pro_1st`, `Papers.arxiv_2401_12226.pro_2nd`,
  `Papers.arxiv_2401_12226.pro_3rd` (plus `*_scalarModulated`): concrete uniform first-,
  second-, and third-order oscillatory convergence for the Cartesian fourth-order spatial system.
* `Papers.arxiv_2401_12226.pro_1st_ghost`, `Papers.arxiv_2401_12226.pro_2nd_ghost`,
  `Papers.arxiv_2401_12226.pro_3rd_ghost`,
  `Papers.arxiv_2401_12226.pro_3rd_ghost_scalarModulated`,
  `Papers.arxiv_2401_12226.pro_3rd_dirichletGhost`: coupled active-grid uniform convergence for
  curved surfactant-adsorption Robin/Wentzell ghost rows and boundary value-interpolation ghost
  rows.
* `Papers.arxiv_2401_12226.cubicOscVelocity`, `Papers.arxiv_2401_12226.radialOscVelocity`,
  `Papers.arxiv_2401_12226.radialActiveOscVelocity`, `Papers.arxiv_2401_12226.gaussianProfile`,
  `Papers.arxiv_2401_12226.squareDomain_benchmark_nonvacuous`,
  `Papers.arxiv_2401_12226.perforatedBenchmark_active_coord_sq_pos`,
  `Papers.arxiv_2401_12226.perforatedBubble_benchmark_nonvacuous`: oscillatory test velocities,
  Gaussian initial data, and joint intended-domain non-vacuity witnesses.

## Source correspondence

* Section 2.3 (`arXiv:2401.12226v2`, lines 579–591 and 675–802): Propositions 1, 2, and 3 coupled to
  `\label{eq_4th_space_variable}` and `\label{eq_ghost_linear_system}` (plus
  `dirichletGhostLaplacianOp` associated with `\label{eq:Dirichlet_arbitrary}`).
* Section 3 (`arXiv:2401.12226v2`, lines 958–1000): Gaussian initial condition
  `\label{eq_expr_IC_tests}` and oscillatory velocity benchmarks `\label{eq_expr_velocity}` and
  `\label{eq_expr_velocity_2}`.
-/

namespace Papers.arxiv_2401_12226

public section

/-! ### Concrete Multiscale Convergence Theorems on Cartesian and Ghost-Point Grids -/

section ConcretePropositions

/-- Uniform invertibility of `schemeOp1` and `ε`-uniform `O(Δt)` global convergence for the
fourth-order variable-velocity Cartesian spatial discretization on `GridState N`. -/
theorem pro_1st (D h : ℝ) (N : ℕ)
    {u_h : ℝ → GridVelocity N} (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → GridState N} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp1 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
          u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            u_h ε (c₀ ε) (n * Δt) -
          schemeIter1 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            u_h ε Δt (c₀ ε) n‖ ≤ K * Δt) :=
  picard_first_order_uniform (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
    hu_cont hu_per hc₀ ht_fin

/-- Uniform invertibility of `schemeOp2` and `ε`-uniform `O(Δt²)` global convergence for the
fourth-order variable-velocity Cartesian spatial discretization with ordered operator products
(`schemeM2`). -/
theorem pro_2nd (D h : ℝ) (N : ℕ)
    {u_h : ℝ → GridVelocity N} (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → GridState N} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp2 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
          u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            u_h ε (c₀ ε) (n * Δt) -
          schemeIter2 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            u_h ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 2) :=
  picard_second_order_uniform (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
    hu_cont hu_per hc₀ ht_fin

/-- Uniform invertibility of `schemeOp3` and `ε`-uniform `O(Δt³)` global convergence for the
fourth-order variable-velocity Cartesian spatial discretization with ordered operator products
(`schemeM3`). -/
theorem pro_3rd (D h : ℝ) (N : ℕ)
    {u_h : ℝ → GridVelocity N} (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → GridState N} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
          u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            u_h ε (c₀ ε) (n * Δt) -
          schemeIter3 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            u_h ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) :=
  picard_third_order_uniform (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
    hu_cont hu_per hc₀ ht_fin

/-- First-order `ε`-uniform `O(Δt)` convergence for a scalar-modulated velocity
`u_h(τ) = ψ(τ) • w_h` on `GridState N` using `schemeOp1Scalar` and `schemeIter1Scalar`. -/
theorem pro_1st_scalarModulated (D h : ℝ) (N : ℕ) (w_h : GridVelocity N)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → GridState N} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp1Scalar (fourthOrderLaplacianOp D h N)
          (fourthOrderAdvectionOp h N w_h) ψ ε (n * Δt) ((n + 1) * Δt))) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            (fun τ ↦ ψ τ • w_h) ε (c₀ ε) (n * Δt) -
          schemeIter1Scalar (fourthOrderLaplacianOp D h N)
            (fourthOrderAdvectionOp h N w_h) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt) :=
  picard_first_order_uniform_smul (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
    w_h hψ_cont hψ_per hc₀ ht_fin

/-- Second-order `ε`-uniform `O(Δt²)` convergence for a scalar-modulated velocity
`u_h(τ) = ψ(τ) • w_h` on `GridState N` using the factored scalar integral operator
`schemeM2Scalar` (`schemeOp2ScalarStep`). -/
theorem pro_2nd_scalarModulated (D h : ℝ) (N : ℕ) (w_h : GridVelocity N)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → GridState N} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp2ScalarStep (fourthOrderLaplacianOp D h N)
          (fourthOrderAdvectionOp h N w_h) ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            (fun τ ↦ ψ τ • w_h) ε (c₀ ε) (n * Δt) -
          schemeIter2Scalar (fourthOrderLaplacianOp D h N)
            (fourthOrderAdvectionOp h N w_h) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 2) :=
  picard_second_order_uniform_smul (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
    w_h hψ_cont hψ_per hc₀ ht_fin

/-- Third-order `ε`-uniform `O(Δt³)` convergence for a scalar-modulated velocity
`u_h(τ) = ψ(τ) • w_h` on `GridState N` using the factored scalar integral operator
`schemeM3Scalar` (`schemeOp3ScalarStep`). -/
theorem pro_3rd_scalarModulated (D h : ℝ) (N : ℕ) (w_h : GridVelocity N)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → GridState N} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀) {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3ScalarStep (fourthOrderLaplacianOp D h N)
          (fourthOrderAdvectionOp h N w_h) ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
            (fun τ ↦ ψ τ • w_h) ε (c₀ ε) (n * Δt) -
          schemeIter3Scalar (fourthOrderLaplacianOp D h N)
            (fourthOrderAdvectionOp h N w_h) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) :=
  picard_third_order_uniform_smul (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
    w_h hψ_cont hψ_per hc₀ ht_fin

/-- First-order `ε`-uniform `O(Δt)` global convergence on `ActiveGridState a h N φ` for the
coupled surfactant-adsorption ghost-point operators `ghostLaplacianOp` and `ghostAdvectionOp`. -/
theorem pro_1st_ghost (D M_ads a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ)
    {u_h : ℝ → ActiveGridVelocity a h N φ}
    (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → ActiveGridState a h N φ} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀)
    {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    let L_gh := ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt
    let Q_gh := ghostAdvectionOp a h N φ
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp1 L_gh Q_gh u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L_gh Q_gh u_h ε (c₀ ε) (n * Δt) -
          schemeIter1 L_gh Q_gh u_h ε Δt (c₀ ε) n‖ ≤ K * Δt) :=
  picard_first_order_uniform
    (ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt) (ghostAdvectionOp a h N φ)
    hu_cont hu_per hc₀ ht_fin

/-- Second-order `ε`-uniform `O(Δt²)` global convergence on `ActiveGridState a h N φ` for the
coupled surfactant-adsorption ghost-point operators `ghostLaplacianOp` and `ghostAdvectionOp`. -/
theorem pro_2nd_ghost (D M_ads a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ)
    {u_h : ℝ → ActiveGridVelocity a h N φ}
    (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → ActiveGridState a h N φ} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀)
    {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    let L_gh := ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt
    let Q_gh := ghostAdvectionOp a h N φ
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp2 L_gh Q_gh u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L_gh Q_gh u_h ε (c₀ ε) (n * Δt) -
          schemeIter2 L_gh Q_gh u_h ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 2) :=
  picard_second_order_uniform
    (ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt) (ghostAdvectionOp a h N φ)
    hu_cont hu_per hc₀ ht_fin

/-- Third-order `ε`-uniform `O(Δt³)` global convergence on `ActiveGridState a h N φ` for the
coupled surfactant-adsorption ghost-point operators `ghostLaplacianOp` and `ghostAdvectionOp`. -/
theorem pro_3rd_ghost (D M_ads a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ)
    {u_h : ℝ → ActiveGridVelocity a h N φ}
    (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → ActiveGridState a h N φ} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀)
    {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    let L_gh := ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt
    let Q_gh := ghostAdvectionOp a h N φ
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3 L_gh Q_gh u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L_gh Q_gh u_h ε (c₀ ε) (n * Δt) -
          schemeIter3 L_gh Q_gh u_h ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) :=
  picard_third_order_uniform
    (ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt) (ghostAdvectionOp a h N φ)
    hu_cont hu_per hc₀ ht_fin

/-- Third-order `ε`-uniform `O(Δt³)` global convergence on `ActiveGridState a h N φ` for a
scalar-modulated velocity `u_h(τ) = ψ(τ) • w_h` coupled to `ghostLaplacianOp` and
`ghostAdvectionOp`. -/
theorem pro_3rd_ghost_scalarModulated (D M_ads a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (w_h : ActiveGridVelocity a h N φ)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ 1)
    {c₀ : ℝ → ActiveGridState a h N φ} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀)
    {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    let L_gh := ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt
    let Q_gh := ghostAdvectionOp a h N φ
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3ScalarStep L_gh (Q_gh w_h) ψ ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L_gh Q_gh (fun τ ↦ ψ τ • w_h) ε (c₀ ε) (n * Δt) -
          schemeIter3Scalar L_gh (Q_gh w_h) ψ ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) :=
  picard_third_order_uniform_smul
    (ghostLaplacianOp D M_ads a h N φ boundaryProj normalAt) (ghostAdvectionOp a h N φ)
    w_h hψ_cont hψ_per hc₀ ht_fin

/-- Third-order `ε`-uniform `O(Δt³)` global convergence on `ActiveGridState a h N φ` for the
linear evolution generated by `dirichletGhostLaplacianOp` (combining 9-point interior Laplacian
rows with 16-point boundary value-interpolation ghost rows `dirichletGhostStencil`) and
`ghostAdvectionOp`. -/
theorem pro_3rd_dirichletGhost (D a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj : GridIdx N → ℝ × ℝ)
    {u_h : ℝ → ActiveGridVelocity a h N φ}
    (hu_cont : Continuous u_h) (hu_per : Function.Periodic u_h 1)
    {c₀ : ℝ → ActiveGridState a h N φ} (hc₀ : ∃ C₀, ∀ ε > 0, ‖c₀ ε‖ ≤ C₀)
    {t_fin : ℝ} (ht_fin : 0 < t_fin) :
    let L_dir := dirichletGhostLaplacianOp D a h N φ boundaryProj
    let Q_gh := ghostAdvectionOp a h N φ
    ∃ Δt₀ > 0, ∃ K ≥ 0,
      (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
        IsUnit (schemeOp3 L_dir Q_gh u_h ε Δt n)) ∧
      (∀ ε > 0, ∀ M : ℕ, 0 < M → t_fin / (M : ℝ) < Δt₀ → ∀ n ≤ M,
        let Δt := t_fin / (M : ℝ)
        ‖oscillatorySol L_dir Q_gh u_h ε (c₀ ε) (n * Δt) -
          schemeIter3 L_dir Q_gh u_h ε Δt (c₀ ε) n‖ ≤ K * Δt ^ 3) :=
  picard_third_order_uniform
    (dirichletGhostLaplacianOp D a h N φ boundaryProj) (ghostAdvectionOp a h N φ)
    hu_cont hu_per hc₀ ht_fin

end ConcretePropositions

/-! ### Benchmark Oscillatory Velocities and Intended-Domain Non-Vacuity -/

section BenchmarkNonVacuity

/-- Cosine time-modulation factor `ψ(τ) = A cos(2π τ)` with period `1`. -/
noncomputable def cubicOscTimeFactor (A τ : ℝ) : ℝ := A * Real.cos (2 * Real.pi * τ)
theorem cubicOscTimeFactor_def :
    cubicOscTimeFactor = fun A τ ↦ A * Real.cos (2 * Real.pi * τ) := by rfl
@[simp] theorem cubicOscTimeFactor_apply (A τ : ℝ) :
    cubicOscTimeFactor A τ = A * Real.cos (2 * Real.pi * τ) := by rfl

/-- Continuity of `cubicOscTimeFactor A`. -/
theorem continuous_cubicOscTimeFactor (A : ℝ) : Continuous (cubicOscTimeFactor A) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Exact `1`-periodicity of `cubicOscTimeFactor A`. -/
theorem periodic_cubicOscTimeFactor (A : ℝ) : Function.Periodic (cubicOscTimeFactor A) 1 := by
  intro τ; simp only [cubicOscTimeFactor_apply]
  rw [show 2 * Real.pi * (τ + 1) = 2 * Real.pi * τ + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Cubic oscillatory test velocity `(u^x, u^y) = (A x³ cos(2π τ), A y³ cos(2π τ))` on
`GridVelocity N`. -/
noncomputable def cubicOscVelocity (A a h : ℝ) (N : ℕ) (τ : ℝ) : GridVelocity N :=
  cubicOscTimeFactor A τ • cubicSpatialTestVelocity a h N
theorem cubicOscVelocity_def (A a h : ℝ) (N : ℕ) (τ : ℝ) :
    cubicOscVelocity A a h N τ = cubicOscTimeFactor A τ • cubicSpatialTestVelocity a h N := by rfl
@[simp] theorem cubicOscVelocity_apply_ofLp (A a h : ℝ) (N : ℕ) (τ : ℝ) (p : GridIdx N)
    (k : Fin 2) :
    (cubicOscVelocity A a h N τ).ofLp (p, k) =
      A * Real.cos (2 * Real.pi * τ) *
        (if k = 0 then (gridCoord a h p).1 ^ 3 else (gridCoord a h p).2 ^ 3) := by
  rw [cubicOscVelocity_def]
  exact congrArg (fun r : ℝ ↦ A * Real.cos (2 * Real.pi * τ) * r)
    (cubicSpatialTestVelocity_apply_ofLp a h N p k)

theorem continuous_cubicOscVelocity (A a h : ℝ) (N : ℕ) :
    Continuous (cubicOscVelocity A a h N) :=
  (continuous_cubicOscTimeFactor A).smul continuous_const

theorem periodic_cubicOscVelocity (A a h : ℝ) (N : ℕ) :
    Function.Periodic (cubicOscVelocity A a h N) 1 := fun τ ↦ by
  simp only [cubicOscVelocity_def, periodic_cubicOscTimeFactor A τ]

/-- Stationary regularized radial velocity `(x / (x² + y² + γ), y / (x² + y² + γ))` sampled on
`GridVelocity N`. -/
noncomputable def radialSpatialVelocity (γ a h : ℝ) (N : ℕ) : GridVelocity N :=
  WithLp.toLp 2 fun q ↦
    let c := gridCoord a h q.1
    (if q.2 = 0 then c.1 else c.2) / (c.1 ^ 2 + c.2 ^ 2 + γ)
theorem radialSpatialVelocity_def (γ a h : ℝ) (N : ℕ) :
    radialSpatialVelocity γ a h N = WithLp.toLp 2 fun q ↦
      let c := gridCoord a h q.1
      (if q.2 = 0 then c.1 else c.2) / (c.1 ^ 2 + c.2 ^ 2 + γ) := by rfl
@[simp] theorem radialSpatialVelocity_apply_ofLp (γ a h : ℝ) (N : ℕ) (p : GridIdx N)
    (k : Fin 2) :
    (radialSpatialVelocity γ a h N).ofLp (p, k) =
      (if k = 0 then (gridCoord a h p).1 else (gridCoord a h p).2) /
        ((gridCoord a h p).1 ^ 2 + (gridCoord a h p).2 ^ 2 + γ) := by rfl

/-- Time-modulated radial oscillatory velocity `A cos(2π τ) (x, y) / (x² + y² + γ)` on
`GridVelocity N`. -/
noncomputable def radialOscVelocity (A γ a h : ℝ) (N : ℕ) (τ : ℝ) : GridVelocity N :=
  cubicOscTimeFactor A τ • radialSpatialVelocity γ a h N
theorem radialOscVelocity_def (A γ a h : ℝ) (N : ℕ) (τ : ℝ) :
    radialOscVelocity A γ a h N τ =
      cubicOscTimeFactor A τ • radialSpatialVelocity γ a h N := by rfl
@[simp] theorem radialOscVelocity_apply_ofLp (A γ a h : ℝ) (N : ℕ) (τ : ℝ) (p : GridIdx N)
    (k : Fin 2) :
    (radialOscVelocity A γ a h N τ).ofLp (p, k) =
      A * Real.cos (2 * Real.pi * τ) *
        ((if k = 0 then (gridCoord a h p).1 else (gridCoord a h p).2) /
          ((gridCoord a h p).1 ^ 2 + (gridCoord a h p).2 ^ 2 + γ)) := by rfl

theorem continuous_radialOscVelocity (A γ a h : ℝ) (N : ℕ) :
    Continuous (radialOscVelocity A γ a h N) :=
  (continuous_cubicOscTimeFactor A).smul continuous_const

theorem periodic_radialOscVelocity (A γ a h : ℝ) (N : ℕ) :
    Function.Periodic (radialOscVelocity A γ a h N) 1 := fun τ ↦ by
  simp only [radialOscVelocity_def, periodic_cubicOscTimeFactor A τ]

/-- Stationary radial velocity sampled on `ActiveGridVelocity a h N φ` for perforated domains. -/
noncomputable def radialActiveSpatialVelocity (γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    ActiveGridVelocity a h N φ :=
  WithLp.toLp 2 fun q ↦
    let c := gridCoord a h q.1.1
    (if q.2 = 0 then c.1 else c.2) / (c.1 ^ 2 + c.2 ^ 2 + γ)
theorem radialActiveSpatialVelocity_def (γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    radialActiveSpatialVelocity γ a h N φ = WithLp.toLp 2 fun q ↦
      let c := gridCoord a h q.1.1
      (if q.2 = 0 then c.1 else c.2) / (c.1 ^ 2 + c.2 ^ 2 + γ) := by rfl
@[simp] theorem radialActiveSpatialVelocity_apply_ofLp (γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (p : ActiveGridIdx a h N φ) (k : Fin 2) :
    (radialActiveSpatialVelocity γ a h N φ).ofLp (p, k) =
      (if k = 0 then (gridCoord a h p.1).1 else (gridCoord a h p.1).2) /
        ((gridCoord a h p.1).1 ^ 2 + (gridCoord a h p.1).2 ^ 2 + γ) := by rfl

/-- Time-modulated radial oscillatory velocity on `ActiveGridVelocity a h N φ`. -/
noncomputable def radialActiveOscVelocity (A γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (τ : ℝ) : ActiveGridVelocity a h N φ :=
  cubicOscTimeFactor A τ • radialActiveSpatialVelocity γ a h N φ
theorem radialActiveOscVelocity_def (A γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) (τ : ℝ) :
    radialActiveOscVelocity A γ a h N φ τ =
      cubicOscTimeFactor A τ • radialActiveSpatialVelocity γ a h N φ := by rfl

theorem continuous_radialActiveOscVelocity (A γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    Continuous (radialActiveOscVelocity A γ a h N φ) :=
  (continuous_cubicOscTimeFactor A).smul continuous_const

theorem periodic_radialActiveOscVelocity (A γ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    Function.Periodic (radialActiveOscVelocity A γ a h N φ) 1 := fun τ ↦ by
  simp only [radialActiveOscVelocity_def, periodic_cubicOscTimeFactor A τ]

/-- Gaussian initial concentration profile `exp(-((x - x_{m₁})² + (y - y_{m₁})²) / (2 σ²))`. -/
noncomputable def gaussianProfile (m₁ : ℝ × ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2))
theorem gaussianProfile_def :
    gaussianProfile = fun m₁ σ p ↦
      Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2)) := by rfl
@[simp] theorem gaussianProfile_apply (m₁ : ℝ × ℝ) (σ : ℝ) (p : ℝ × ℝ) :
    gaussianProfile m₁ σ p =
      Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Exact agreement of `gaussianProfile` with `manufacturedExactSol` at `t = 0`. -/
theorem gaussianProfile_eq_manufacturedExactSol_zero (m₁ m₂ : ℝ × ℝ) (σ : ℝ) (p : ℝ × ℝ) :
    gaussianProfile m₁ σ p = manufacturedExactSol m₁ m₂ σ 0 p := by
  simp [gaussianProfile_apply]

/-- Gaussian initial condition sampled on `GridState N`. -/
noncomputable def gaussianInitialGridState (m₁ : ℝ × ℝ) (σ a h : ℝ) (N : ℕ) : GridState N :=
  sampleToGridState a h N (gaussianProfile m₁ σ)
theorem gaussianInitialGridState_def (m₁ : ℝ × ℝ) (σ a h : ℝ) (N : ℕ) :
    gaussianInitialGridState m₁ σ a h N = sampleToGridState a h N (gaussianProfile m₁ σ) := by rfl
@[simp] theorem gaussianInitialGridState_apply_ofLp (m₁ : ℝ × ℝ) (σ a h : ℝ) (N : ℕ)
    (p : GridIdx N) :
    (gaussianInitialGridState m₁ σ a h N).ofLp p = gaussianProfile m₁ σ (gridCoord a h p) := by
  rw [gaussianInitialGridState_def, sampleToGridState_apply_ofLp]

/-- Gaussian initial condition sampled on `ActiveGridState a h N φ` for perforated domains. -/
noncomputable def gaussianActiveInitialState (m₁ : ℝ × ℝ) (σ a h : ℝ) (N : ℕ)
    (φ : ℝ × ℝ → ℝ) : ActiveGridState a h N φ :=
  WithLp.toLp 2 fun p ↦ gaussianProfile m₁ σ (gridCoord a h p.1)
theorem gaussianActiveInitialState_def (m₁ : ℝ × ℝ) (σ a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    gaussianActiveInitialState m₁ σ a h N φ =
      WithLp.toLp 2 fun p ↦ gaussianProfile m₁ σ (gridCoord a h p.1) := by rfl
@[simp] theorem gaussianActiveInitialState_apply_ofLp (m₁ : ℝ × ℝ) (σ a h : ℝ) (N : ℕ)
    (φ : ℝ × ℝ → ℝ) (p : ActiveGridIdx a h N φ) :
    (gaussianActiveInitialState m₁ σ a h N φ).ofLp p =
      gaussianProfile m₁ σ (gridCoord a h p.1) := by rfl

private lemma gridExtendZero_basis_of_ne {N : ℕ} (p₀ : GridIdx N) (q : ℤ × ℤ)
    (hq : q ≠ ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ))) :
    gridExtendZero (WithLp.toLp 2 fun p : GridIdx N ↦ if p = p₀ then (1 : ℝ) else 0) q = 0 := by
  rw [gridExtendZero_def]; dsimp only
  by_cases hb : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ)
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    change (if (⟨q.1.toNat, _⟩, ⟨q.2.toNat, _⟩) = p₀ then (1 : ℝ) else 0) = 0
    rw [ite_eq_right_iff.mpr]; intro heq; exfalso; apply hq
    have h1 : q.1.toNat = p₀.1.1 := congrArg (fun p : GridIdx N ↦ p.1.1) heq
    have h2 : q.2.toNat = p₀.2.1 := congrArg (fun p : GridIdx N ↦ p.2.1) heq
    ext <;> omega
  · rw [dite_eq_right_of_eq_false (eq_false hb)]

private lemma squareBenchmark_laplacianOp_ne_zero :
    fourthOrderLaplacianOp (1 / 50) (1 / 5) 10 ≠ 0 := by
  intro hzero
  let p₅ : GridIdx 10 := (⟨5, by omega⟩, ⟨5, by omega⟩)
  let e₅ : GridState 10 := WithLp.toLp 2 fun p ↦ if p = p₅ then 1 else 0
  have heval : (fourthOrderLaplacianOp (1 / 50) (1 / 5) 10 e₅).ofLp p₅ = 0 := by rw [hzero]; rfl
  have hnb : ¬ IsBoundaryIdx p₅ := by simp [p₅, isBoundaryIdx_iff]
  have hdi : IsDeepInteriorIdx p₅ := by simp [p₅, isDeepInteriorIdx_iff]
  rw [fourthOrderLaplacianOp_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ absurd h hnb,
    ite_eq_left_iff.mpr fun h ↦ absurd hdi h] at heval
  change fourthOrderLaplacianStencil (1 / 50) (1 / 5) (gridExtendZero e₅) (5, 5) = 0 at heval
  rw [fourthOrderLaplacianStencil_apply,
    show ((5 : ℤ), (5 : ℤ)) = ((p₅.1.1 : ℤ), (p₅.2.1 : ℤ)) by rfl,
    gridExtendZero_coe e₅ p₅] at heval
  simp only [e₅, p₅, reduceIte] at heval
  repeat rw [gridExtendZero_basis_of_ne (⟨5, by omega⟩, ⟨5, by omega⟩) _ (by decide)] at heval
  norm_num at heval

private lemma squareBenchmark_advectionOp_ne_zero :
    fourthOrderAdvectionOp (1 / 5) 10 (cubicSpatialTestVelocity (-1) (1 / 5) 10) ≠ 0 := by
  intro hzero
  let p₅ : GridIdx 10 := (⟨5, by omega⟩, ⟨5, by omega⟩)
  let p₆ : GridIdx 10 := (⟨6, by omega⟩, ⟨5, by omega⟩)
  let e₆ : GridState 10 := WithLp.toLp 2 fun p ↦ if p = p₆ then 1 else 0
  have heval : ((fourthOrderAdvectionOp (1 / 5) 10
      (cubicSpatialTestVelocity (-1) (1 / 5) 10)) e₆).ofLp p₅ = 0 := by rw [hzero]; rfl
  have hnb : ¬ IsBoundaryIdx p₅ := by simp [p₅, isBoundaryIdx_iff]
  rw [fourthOrderAdvectionOp_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ absurd h hnb] at heval
  change fourthOrderVarAdvectionStencil (1 / 5)
    (gridVelExtendZeroX (cubicSpatialTestVelocity (-1) (1 / 5) 10))
    (gridVelExtendZeroY (cubicSpatialTestVelocity (-1) (1 / 5) 10))
    (gridExtendZero e₆) (5, 5) = 0 at heval
  rw [fourthOrderVarAdvectionStencil_apply,
    show ((5 : ℤ) + 1, (5 : ℤ)) = ((p₆.1.1 : ℤ), (p₆.2.1 : ℤ)) by rfl,
    gridExtendZero_coe e₆ p₆,
    gridVelExtendZeroX_coe (cubicSpatialTestVelocity (-1) (1 / 5) 10) p₆] at heval
  simp only [e₆, p₆, cubicSpatialTestVelocity_apply_ofLp, gridCoord_apply, reduceIte] at heval
  repeat rw [gridExtendZero_basis_of_ne (⟨6, by omega⟩, ⟨5, by omega⟩) _ (by decide)] at heval
  norm_num at heval

private lemma squareBenchmark_initialState_ne_zero :
    gaussianInitialGridState (0, 0) (1 / 10) (-1) (1 / 5) 10 ≠ 0 := by
  intro hzero
  let p₅ : GridIdx 10 := (⟨5, by omega⟩, ⟨5, by omega⟩)
  have heval : (gaussianInitialGridState (0, 0) (1 / 10) (-1) (1 / 5) 10).ofLp p₅ = 0 := by
    rw [hzero]; rfl
  simp only [gaussianInitialGridState_apply_ofLp, gaussianProfile_apply, gridCoord_apply, p₅]
    at heval
  exact (Real.exp_pos _).ne' heval

/-- Joint intended-domain non-vacuity witness on the square domain `[-1, 1]²`
(`a = -1`, `h = 1 / 5 > 0`, `N = 10`, `D = 1 / 50 > 0`, `A = 1`, `σ = 1 / 10 > 0`,
`t_fin = 1 / 10 > 0`), proving non-degeneracy of the discrete Laplacian, cubic advection
operator, radial velocity denominator (`γ = 1 / 10`), and Gaussian initial state together with
simultaneous `ε`-uniform `O(Δt³)` convergence via `pro_3rd` and `pro_3rd_scalarModulated`. -/
theorem squareDomain_benchmark_nonvacuous :
    let h := gridStep (-1) 1 10
    let L_sq := fourthOrderLaplacianOp (1 / 50) h 10
    let Q_sq := fourthOrderAdvectionOp h 10
    let w_cub := cubicSpatialTestVelocity (-1) h 10
    let u_cub := cubicOscVelocity 1 (-1) h 10
    let c_init := gaussianInitialGridState (0, 0) (1 / 10) (-1) h 10
    h = 1 / 5 ∧ L_sq ≠ 0 ∧ Q_sq w_cub ≠ 0 ∧ c_init ≠ 0 ∧
      (∀ p : GridIdx 10, 0 < (gridCoord (-1) h p).1 ^ 2 + (gridCoord (-1) h p).2 ^ 2 + 1 / 10) ∧
      (∃ Δt₀ > 0, ∃ K ≥ 0,
        (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
          IsUnit (schemeOp3 L_sq Q_sq u_cub ε Δt n) ∧
          IsUnit (schemeOp3ScalarStep L_sq (Q_sq w_cub) (cubicOscTimeFactor 1) ε Δt n)) ∧
        (∀ ε > 0, ∀ M : ℕ, 0 < M → (1 / 10 : ℝ) / (M : ℝ) < Δt₀ → ∀ n ≤ M,
          let Δt := (1 / 10 : ℝ) / (M : ℝ)
          ‖oscillatorySol L_sq Q_sq u_cub ε c_init (n * Δt) -
              schemeIter3 L_sq Q_sq u_cub ε Δt c_init n‖ ≤ K * Δt ^ 3 ∧
          ‖oscillatorySol L_sq Q_sq u_cub ε c_init (n * Δt) -
              schemeIter3Scalar L_sq (Q_sq w_cub) (cubicOscTimeFactor 1) ε Δt c_init n‖ ≤
            K * Δt ^ 3)) := by
  have hh : gridStep (-1) 1 10 = 1 / 5 := by rw [gridStep_apply]; norm_num
  refine ⟨hh, hh ▸ squareBenchmark_laplacianOp_ne_zero,
    hh ▸ squareBenchmark_advectionOp_ne_zero,
    hh ▸ squareBenchmark_initialState_ne_zero, fun p ↦ by positivity, ?_⟩
  obtain ⟨Δt₁, hΔt₁, K₁, hK₁, hu₁, hc₁⟩ := pro_3rd (1 / 50) (gridStep (-1) 1 10) 10
    (continuous_cubicOscVelocity 1 (-1) (gridStep (-1) 1 10) 10)
    (periodic_cubicOscVelocity 1 (-1) (gridStep (-1) 1 10) 10)
    (c₀ := fun _ ↦ gaussianInitialGridState (0, 0) (1 / 10) (-1) (gridStep (-1) 1 10) 10)
    ⟨‖gaussianInitialGridState (0, 0) (1 / 10) (-1) (gridStep (-1) 1 10) 10‖, fun _ _ ↦ le_rfl⟩
    (t_fin := 1 / 10) (by norm_num)
  obtain ⟨Δt₂, hΔt₂, K₂, hK₂, hu₂, hc₂⟩ := pro_3rd_scalarModulated (1 / 50)
    (gridStep (-1) 1 10) 10 (cubicSpatialTestVelocity (-1) (gridStep (-1) 1 10) 10)
    (continuous_cubicOscTimeFactor 1) (periodic_cubicOscTimeFactor 1)
    (c₀ := fun _ ↦ gaussianInitialGridState (0, 0) (1 / 10) (-1) (gridStep (-1) 1 10) 10)
    ⟨‖gaussianInitialGridState (0, 0) (1 / 10) (-1) (gridStep (-1) 1 10) 10‖, fun _ _ ↦ le_rfl⟩
    (t_fin := 1 / 10) (by norm_num)
  refine ⟨min Δt₁ Δt₂, lt_min hΔt₁ hΔt₂, max K₁ K₂, le_trans hK₁ (le_max_left _ _),
    fun ε hε n Δt hpos hlt ↦
      ⟨hu₁ ε hε n Δt hpos (hlt.trans_le (min_le_left _ _)),
       hu₂ ε hε n Δt hpos (hlt.trans_le (min_le_right _ _))⟩,
    fun ε hε M hM hlt n hn ↦ ?_⟩
  have hdt0 : 0 ≤ ((1 / 10 : ℝ) / (M : ℝ)) ^ 3 := by positivity
  exact ⟨(hc₁ ε hε M hM (hlt.trans_le (min_le_left _ _)) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hdt0),
    (hc₂ ε hε M hM (hlt.trans_le (min_le_right _ _)) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hdt0)⟩

/-- Strict positivity of `x² + y²` at every active node of the perforated square
`[-1, 1]² \ ℬ((0, 0), 3 / 10)` (`a = -1`, `h = 1 / 5`, `N = 10`), certifying that the unregularized
(`γ = 0`) radial velocity never encounters division by zero on `ActiveGridIdx`. -/
theorem perforatedBenchmark_active_coord_sq_pos
    (p : ActiveGridIdx (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10))) :
    0 < (gridCoord (-1) (1 / 5) p.1).1 ^ 2 + (gridCoord (-1) (1 / 5) p.1).2 ^ 2 := by
  by_contra hnot; have hle := le_of_not_gt hnot
  have hx0 : (gridCoord (-1) (1 / 5) p.1).1 = 0 := by
    nlinarith [sq_nonneg (gridCoord (-1) (1 / 5) p.1).1, sq_nonneg (gridCoord (-1) (1 / 5) p.1).2]
  have hy0 : (gridCoord (-1) (1 / 5) p.1).2 = 0 := by
    nlinarith [sq_nonneg (gridCoord (-1) (1 / 5) p.1).1, sq_nonneg (gridCoord (-1) (1 / 5) p.1).2]
  rw [gridCoord_apply] at hx0 hy0
  have hi5 : p.1.1.1 = 5 := by exact_mod_cast (show (p.1.1.1 : ℝ) = 5 by linarith)
  have hj5 : p.1.2.1 = 5 := by exact_mod_cast (show (p.1.2.1 : ℝ) = 5 by linarith)
  rcases (mem_activeGridFinset_iff _ _ _ _ _).mp p.2 with hint | hgh
  · simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply] at hint
    have hsq : (-1 + (p.1.1.1 : ℝ) * (1 / 5) - 0) ^ 2 +
        (-1 + (p.1.2.1 : ℝ) * (1 / 5) - 0) ^ 2 = 0 := by rw [hi5, hj5]; norm_num
    rw [hsq, Real.sqrt_zero] at hint; norm_num at hint
  · rw [mem_ghostGridFinset_iff, hasInternalNeighbor_iff] at hgh
    rcases hgh with ⟨_, q, hq, hax⟩
    simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply] at hq
    rw [isAxialNeighbor_iff] at hax; dsimp at hax
    have hcoord : (q.1.1 = 6 ∧ q.2.1 = 5) ∨ (q.1.1 = 4 ∧ q.2.1 = 5) ∨
        (q.1.1 = 5 ∧ q.2.1 = 6) ∨ (q.1.1 = 5 ∧ q.2.1 = 4) := by
      rcases hax with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, (congrArg Fin.val h2).trans hj5⟩
      · exact Or.inr (Or.inl ⟨by omega, (congrArg Fin.val h2).trans hj5⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(congrArg Fin.val h1).trans hi5, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(congrArg Fin.val h1).trans hi5, by omega⟩))
    rcases hcoord with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> {
      have hsq : (-1 + (q.1.1 : ℝ) * (1 / 5) - 0) ^ 2 +
          (-1 + (q.2.1 : ℝ) * (1 / 5) - 0) ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [hx, hy]; norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)] at hq; norm_num at hq }

private lemma activeExtendZero_basis_of_ne {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (p₀ : GridIdx N) (q : ℤ × ℤ) (hq : q ≠ ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ))) :
    activeExtendZero
      (WithLp.toLp 2 fun r : ActiveGridIdx a h N φ ↦ if r.1 = p₀ then (1 : ℝ) else 0) q = 0 := by
  rw [activeExtendZero_def]; dsimp only
  by_cases hb : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ)
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    by_cases hact : ((⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩) : GridIdx N) ∈
        activeGridFinset a h N φ
    · rw [dite_eq_left_of_eq_true (eq_true hact)]
      change (if (⟨q.1.toNat, _⟩, ⟨q.2.toNat, _⟩) = p₀ then (1 : ℝ) else 0) = 0
      rw [ite_eq_right_iff.mpr]; intro heq; exfalso; apply hq
      have h1 : q.1.toNat = p₀.1.1 := congrArg (fun p : GridIdx N ↦ p.1.1) heq
      have h2 : q.2.toNat = p₀.2.1 := congrArg (fun p : GridIdx N ↦ p.2.1) heq
      ext <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hact)]
  · rw [dite_eq_right_of_eq_false (eq_false hb)]

private lemma perforated_int57_mem :
    ((⟨5, by omega⟩, ⟨7, by omega⟩) : GridIdx 10) ∈
      internalGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10)) := by
  simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply,
    Nat.cast_ofNat]
  have hsq : ((-1 + (5 : ℝ) * (1 / 5) - 0) ^ 2 + (-1 + (7 : ℝ) * (1 / 5) - 0) ^ 2) =
      (2 / 5 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

private lemma perforated_int58_mem :
    ((⟨5, by omega⟩, ⟨8, by omega⟩) : GridIdx 10) ∈
      internalGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10)) := by
  simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply,
    Nat.cast_ofNat]
  have hsq : ((-1 + (5 : ℝ) * (1 / 5) - 0) ^ 2 + (-1 + (8 : ℝ) * (1 / 5) - 0) ^ 2) =
      (3 / 5 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

private lemma perforatedBenchmark_laplacianOp_ne_zero
    (M_ads : ℝ) (boundaryProj normalAt : GridIdx 10 → ℝ × ℝ) :
    ghostLaplacianOp (1 / 100) M_ads (-1) (1 / 5) 10
      (circularBubbleLevelSet (0, 0) (3 / 10)) boundaryProj normalAt ≠ 0 := by
  intro hzero
  set φ_b := circularBubbleLevelSet (0, 0) (3 / 10)
  let p₅₇ : GridIdx 10 := (⟨5, by omega⟩, ⟨7, by omega⟩)
  have hact : p₅₇ ∈ activeGridFinset (-1) (1 / 5) 10 φ_b :=
    (mem_activeGridFinset_iff _ _ _ _ _).mpr (Or.inl perforated_int57_mem)
  let q₅₇ : ActiveGridIdx (-1) (1 / 5) 10 φ_b := ⟨p₅₇, hact⟩
  let e₅₇ : ActiveGridState (-1) (1 / 5) 10 φ_b :=
    WithLp.toLp 2 fun r ↦ if r.1 = p₅₇ then 1 else 0
  have heval : (ghostLaplacianOp (1 / 100) M_ads (-1) (1 / 5) 10 φ_b
      boundaryProj normalAt e₅₇).ofLp q₅₇ = 0 := by rw [hzero]; rfl
  rw [ghostLaplacianOp_of_internal _ _ _ _ _ _ e₅₇ perforated_int57_mem] at heval
  change fourthOrderLaplacianStencil (1 / 100) (1 / 5) (activeExtendZero e₅₇) (5, 7) = 0 at heval
  rw [fourthOrderLaplacianStencil_apply,
    show ((5 : ℤ), (7 : ℤ)) = ((q₅₇.1.1.1 : ℤ), (q₅₇.1.2.1 : ℤ)) by rfl,
    activeExtendZero_coe e₅₇ q₅₇] at heval
  simp only [e₅₇, q₅₇, p₅₇, reduceIte] at heval
  repeat rw [activeExtendZero_basis_of_ne (⟨5, by omega⟩, ⟨7, by omega⟩) _ (by decide)] at heval
  norm_num at heval

private lemma perforatedBenchmark_advectionOp_ne_zero :
    ghostAdvectionOp (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10))
      (radialActiveSpatialVelocity 0 (-1) (1 / 5) 10
        (circularBubbleLevelSet (0, 0) (3 / 10))) ≠ 0 := by
  intro hzero
  set φ_b := circularBubbleLevelSet (0, 0) (3 / 10)
  let p₅₇ : GridIdx 10 := (⟨5, by omega⟩, ⟨7, by omega⟩)
  let p₅₈ : GridIdx 10 := (⟨5, by omega⟩, ⟨8, by omega⟩)
  have hact₅₇ : p₅₇ ∈ activeGridFinset (-1) (1 / 5) 10 φ_b :=
    (mem_activeGridFinset_iff _ _ _ _ _).mpr (Or.inl perforated_int57_mem)
  have hact₅₈ : p₅₈ ∈ activeGridFinset (-1) (1 / 5) 10 φ_b :=
    (mem_activeGridFinset_iff _ _ _ _ _).mpr (Or.inl perforated_int58_mem)
  let q₅₇ : ActiveGridIdx (-1) (1 / 5) 10 φ_b := ⟨p₅₇, hact₅₇⟩
  let q₅₈ : ActiveGridIdx (-1) (1 / 5) 10 φ_b := ⟨p₅₈, hact₅₈⟩
  let e₅₈ : ActiveGridState (-1) (1 / 5) 10 φ_b :=
    WithLp.toLp 2 fun r ↦ if r.1 = p₅₈ then 1 else 0
  set w_rad := radialActiveSpatialVelocity 0 (-1) (1 / 5) 10 φ_b
  have heval : ((ghostAdvectionOp (-1) (1 / 5) 10 φ_b w_rad) e₅₈).ofLp q₅₇ = 0 := by
    rw [hzero]; rfl
  rw [ghostAdvectionOp_apply_ofLp,
    ite_eq_left_iff.mpr fun hnot ↦ absurd perforated_int57_mem hnot] at heval
  change fourthOrderVarAdvectionStencil (1 / 5)
    (activeVelExtendZeroX w_rad) (activeVelExtendZeroY w_rad)
    (activeExtendZero e₅₈) (5, 7) = 0 at heval
  rw [fourthOrderVarAdvectionStencil_apply,
    show ((5 : ℤ), (7 : ℤ) + 1) = ((q₅₈.1.1.1 : ℤ), (q₅₈.1.2.1 : ℤ)) by rfl,
    activeExtendZero_coe e₅₈ q₅₈, activeVelExtendZeroY_coe w_rad q₅₈] at heval
  simp only [e₅₈, q₅₈, p₅₈, w_rad, radialActiveSpatialVelocity_apply_ofLp, gridCoord_apply,
    Fin.one_eq_zero_iff, reduceIte] at heval
  repeat rw [activeExtendZero_basis_of_ne (⟨5, by omega⟩, ⟨8, by omega⟩) _ (by decide)] at heval
  norm_num at heval

private lemma perforatedBenchmark_initialState_ne_zero :
    gaussianActiveInitialState (0, 0) (1 / 10) (-1) (1 / 5) 10
      (circularBubbleLevelSet (0, 0) (3 / 10)) ≠ 0 := by
  intro hzero
  set φ_b := circularBubbleLevelSet (0, 0) (3 / 10)
  have hact : ((⟨5, by omega⟩, ⟨7, by omega⟩) : GridIdx 10) ∈
      activeGridFinset (-1) (1 / 5) 10 φ_b :=
    (mem_activeGridFinset_iff _ _ _ _ _).mpr (Or.inl perforated_int57_mem)
  let q₅₇ : ActiveGridIdx (-1) (1 / 5) 10 φ_b := ⟨(⟨5, by omega⟩, ⟨7, by omega⟩), hact⟩
  have heval : (gaussianActiveInitialState (0, 0) (1 / 10) (-1) (1 / 5) 10 φ_b).ofLp q₅₇ = 0 := by
    rw [hzero]; rfl
  simp only [gaussianActiveInitialState_apply_ofLp, gaussianProfile_apply] at heval
  exact (Real.exp_pos _).ne' heval

/-- Joint intended-domain non-vacuity witness on the perforated surfactant-bubble domain
`[-1, 1]² \ ℬ((0, 0), 3 / 10)` (`a = -1`, `h = 1 / 5 > 0`, `N = 10`, `D = 1 / 100 > 0`,
`M_ads = adsorptionParam (1 / 100) 2 1 > 0`, `γ = 0`, `A = 1`, `σ = 1 / 10`, `t_fin = 1 / 10`),
certifying simultaneously nonempty internal, ghost, and inactive node sets, positive radial
denominators on all active nodes, nontrivial coupled ghost operators, and `ε`-uniform `O(Δt³)`
convergence via `pro_3rd_ghost` and `pro_3rd_ghost_scalarModulated`. -/
theorem perforatedBubble_benchmark_nonvacuous :
    let φ_b := circularBubbleLevelSet (0, 0) (3 / 10)
    let M_ads := adsorptionParam (1 / 100) 2 1
    let bProj : GridIdx 10 → ℝ × ℝ := fun p ↦
      closestCirclePoint (0, 0) (3 / 10) (gridCoord (-1) (1 / 5) p)
    let nAt : GridIdx 10 → ℝ × ℝ := fun p ↦
      circularBubbleNormal (0, 0) (gridCoord (-1) (1 / 5) p)
    let L_gh := ghostLaplacianOp (1 / 100) M_ads (-1) (1 / 5) 10 φ_b bProj nAt
    let Q_gh := ghostAdvectionOp (-1) (1 / 5) 10 φ_b
    let w_rad := radialActiveSpatialVelocity 0 (-1) (1 / 5) 10 φ_b
    let u_rad := radialActiveOscVelocity 1 0 (-1) (1 / 5) 10 φ_b
    let c_init := gaussianActiveInitialState (0, 0) (1 / 10) (-1) (1 / 5) 10 φ_b
    0 < M_ads ∧
      (internalGridFinset (-1) (1 / 5) 10 φ_b).Nonempty ∧
      (ghostGridFinset (-1) (1 / 5) 10 φ_b).Nonempty ∧
      (inactiveGridFinset (-1) (1 / 5) 10 φ_b).Nonempty ∧
      L_gh ≠ 0 ∧ Q_gh w_rad ≠ 0 ∧ c_init ≠ 0 ∧
      (∃ Δt₀ > 0, ∃ K ≥ 0,
        (∀ ε > 0, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₀ →
          IsUnit (schemeOp3 L_gh Q_gh u_rad ε Δt n) ∧
          IsUnit (schemeOp3ScalarStep L_gh (Q_gh w_rad) (cubicOscTimeFactor 1) ε Δt n)) ∧
        (∀ ε > 0, ∀ M : ℕ, 0 < M → (1 / 10 : ℝ) / (M : ℝ) < Δt₀ → ∀ n ≤ M,
          let Δt := (1 / 10 : ℝ) / (M : ℝ)
          ‖oscillatorySol L_gh Q_gh u_rad ε c_init (n * Δt) -
              schemeIter3 L_gh Q_gh u_rad ε Δt c_init n‖ ≤ K * Δt ^ 3 ∧
          ‖oscillatorySol L_gh Q_gh u_rad ε c_init (n * Δt) -
              schemeIter3Scalar L_gh (Q_gh w_rad) (cubicOscTimeFactor 1) ε Δt c_init n‖ ≤
            K * Δt ^ 3)) := by
  intro φ_b M_ads bProj nAt L_gh Q_gh w_rad u_rad c_init
  refine ⟨adsorptionParam_pos (by norm_num) (by norm_num) (by norm_num),
    benchmarkInternalGridFinset_nonempty, benchmarkGhostGridFinset_nonempty,
    benchmarkInactiveGridFinset_nonempty,
    perforatedBenchmark_laplacianOp_ne_zero M_ads bProj nAt,
    perforatedBenchmark_advectionOp_ne_zero,
    perforatedBenchmark_initialState_ne_zero, ?_⟩
  obtain ⟨Δt₁, hΔt₁, K₁, hK₁, hu₁, hc₁⟩ := pro_3rd_ghost (1 / 100) M_ads (-1) (1 / 5) 10
    φ_b bProj nAt
    (continuous_radialActiveOscVelocity 1 0 (-1) (1 / 5) 10 φ_b)
    (periodic_radialActiveOscVelocity 1 0 (-1) (1 / 5) 10 φ_b)
    (c₀ := fun _ ↦ c_init) ⟨‖c_init‖, fun _ _ ↦ le_rfl⟩ (t_fin := 1 / 10) (by norm_num)
  obtain ⟨Δt₂, hΔt₂, K₂, hK₂, hu₂, hc₂⟩ := pro_3rd_ghost_scalarModulated (1 / 100) M_ads
    (-1) (1 / 5) 10 φ_b bProj nAt w_rad
    (continuous_cubicOscTimeFactor 1) (periodic_cubicOscTimeFactor 1)
    (c₀ := fun _ ↦ c_init) ⟨‖c_init‖, fun _ _ ↦ le_rfl⟩ (t_fin := 1 / 10) (by norm_num)
  refine ⟨min Δt₁ Δt₂, lt_min hΔt₁ hΔt₂, max K₁ K₂, le_trans hK₁ (le_max_left _ _),
    fun ε hε n Δt hpos hlt ↦
      ⟨hu₁ ε hε n Δt hpos (hlt.trans_le (min_le_left _ _)),
       hu₂ ε hε n Δt hpos (hlt.trans_le (min_le_right _ _))⟩,
    fun ε hε M hM hlt n hn ↦ ?_⟩
  have hdt0 : 0 ≤ ((1 / 10 : ℝ) / (M : ℝ)) ^ 3 := by positivity
  exact ⟨(hc₁ ε hε M hM (hlt.trans_le (min_le_left _ _)) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hdt0),
    (hc₂ ε hε M hM (hlt.trans_le (min_le_right _ _)) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hdt0)⟩

end BenchmarkNonVacuity

end

end Papers.arxiv_2401_12226
