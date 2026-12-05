module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets, "Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities", arXiv:2410.04096 (v1),
https://arxiv.org/abs/2410.04096, DOI: https://doi.org/10.1016/j.neunet.2026.109033. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_04096/README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

/-!
# Physics-Informed Neural Network PDE Formulation and Loss (`arXiv:2410.04096v1`, Section 2.1)

This module formalizes the time-dependent and time-independent PDE systems and the
physics-informed neural network (PINN) collocation loss in Section 2.1 of Tianchi
Yu, Jingwei Qiu, Jiang Yang, and Ivan Oseledets, *Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities* (`arXiv:2410.04096v1`):

1. **PDE solution predicates**: `timeDeriv`, `IsTimeDependentPDESolution`,
   `IsTimeIndependentPDESolution`, and the stationary reduction
   `isTimeDependentPDESolution_const_time` (`∂_t u ≡ 0`).
2. **Composite PINN loss**: `pinnResidualLoss`, `pinnInitialLoss`,
   `pinnBoundaryLoss`, and `pinnTotalLoss = pinnInitialLoss + pinnBoundaryLoss + pinnResidualLoss`,
   bridged to `NeuralNetwork.physicsLoss`, `NeuralNetwork.dirichletBoundaryLoss`, and
   `NeuralNetwork.boundaryLoss`, together with nonnegativity (`pinnTotalLoss_nonneg`), exact-zero
   iff characterization on nonempty collocation grids (`pinnTotalLoss_eq_zero_iff`), and global
   optimality (`isMinOn_pinnTotalLoss_of_exact`) of exact PDE solutions.

## Main declarations

* `Papers.arxiv_2410_04096.timeDeriv`, `IsTimeDependentPDESolution`,
  `IsTimeIndependentPDESolution`, `isTimeDependentPDESolution_const_time`.
* `Papers.arxiv_2410_04096.pinnResidualLoss`, `pinnInitialLoss`, `pinnBoundaryLoss`,
  `pinnTotalLoss`, `pinnResidualLoss_eq_physicsLoss`,
  `pinnInitialLoss_eq_dirichletBoundaryLoss`, `pinnBoundaryLoss_eq_boundaryLoss`,
  `pinnTotalLoss_nonneg`, `pinnTotalLoss_eq_zero_iff`, `isMinOn_pinnTotalLoss_of_exact`.

## Source correspondence

`main/sinckan.tex` (`\label{Section: Methods}`, Section 2.1):
* `\label{PDE}`: `timeDeriv`, `IsTimeDependentPDESolution`, `IsTimeIndependentPDESolution`,
  `isTimeDependentPDESolution_const_time`.
* `\label{PINN}`: `pinnResidualLoss`, `pinnInitialLoss`, `pinnBoundaryLoss`, `pinnTotalLoss`,
  `pinnTotalLoss_eq_zero_iff`, `isMinOn_pinnTotalLoss_of_exact`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2410_04096

/-- Partial derivative with respect to time `∂_t u(t, x)` for a time-dependent field
`u : ℝ × (Fin d → ℝ) → (Fin m → ℝ)`. -/
noncomputable def timeDeriv {d m : ℕ} (u : ℝ × (Fin d → ℝ) → (Fin m → ℝ))
    (tx : ℝ × (Fin d → ℝ)) : Fin m → ℝ :=
  deriv (fun s : ℝ ↦ u (s, tx.2)) tx.1

/-- Defining formula for `timeDeriv`. -/
theorem timeDeriv_def {d m : ℕ} (u : ℝ × (Fin d → ℝ) → (Fin m → ℝ))
    (tx : ℝ × (Fin d → ℝ)) :
    timeDeriv u tx = deriv (fun s : ℝ ↦ u (s, tx.2)) tx.1 := rfl

/-- Pointwise evaluation of `timeDeriv`. -/
@[simp, grind =]
theorem timeDeriv_apply {d m : ℕ} (u : ℝ × (Fin d → ℝ) → (Fin m → ℝ))
    (t : ℝ) (x : Fin d → ℝ) :
    timeDeriv u (t, x) = deriv (fun s : ℝ ↦ u (s, x)) t := rfl

/-- A time-independent field `u(t, x) = u₀(x)` has identically zero time derivative `∂_t u ≡ 0`. -/
@[simp]
theorem timeDeriv_const_time {d m : ℕ} (u₀ : (Fin d → ℝ) → (Fin m → ℝ))
    (tx : ℝ × (Fin d → ℝ)) :
    timeDeriv (fun p : ℝ × (Fin d → ℝ) ↦ u₀ p.2) tx = 0 := by
  rw [timeDeriv_def]
  dsimp only
  exact deriv_const tx.1 (u₀ tx.2)

/-- Exact solution predicate for the time-dependent PDE system `\label{PDE}`:
$$\partial_t \boldsymbol{u} + \mathcal{N}[\boldsymbol{u}] = 0 \text{ on } [0, T] \times \Omega,
\qquad \boldsymbol{u}(0, \boldsymbol{x}) = \boldsymbol{g}(\boldsymbol{x}) \text{ on } \Omega,
\qquad \mathcal{B}[\boldsymbol{u}] = 0 \text{ on } [0, T] \times \partial\Omega.$$ -/
def IsTimeDependentPDESolution {d m b : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ) (T : ℝ) (Ω : Set (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Ω, timeDeriv u (t, x) + N_op u (t, x) = 0) ∧
    (∀ x ∈ Ω, u (0, x) = g x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, B_op u (t, x) = 0)

/-- Defining equivalence for `IsTimeDependentPDESolution`. -/
theorem isTimeDependentPDESolution_iff {d m b : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ) (T : ℝ) (Ω : Set (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    IsTimeDependentPDESolution N_op B_op g T Ω u ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Ω, timeDeriv u (t, x) + N_op u (t, x) = 0) ∧
        (∀ x ∈ Ω, u (0, x) = g x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, B_op u (t, x) = 0) :=
  Iff.rfl

/-- Exact solution predicate for the time-independent PDE system (`∂_t u ≡ 0`):
$\mathcal{N}[\boldsymbol{u}] = 0$ on $\Omega$ and $\mathcal{B}[\boldsymbol{u}] = 0$ on
$\partial\Omega$. -/
def IsTimeIndependentPDESolution {d m b : ℕ}
    (N_op : ((Fin d → ℝ) → Fin m → ℝ) → (Fin d → ℝ) → Fin m → ℝ)
    (B_op : ((Fin d → ℝ) → Fin m → ℝ) → (Fin d → ℝ) → Fin b → ℝ)
    (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → Fin m → ℝ) : Prop :=
  (∀ x ∈ Ω, N_op u x = 0) ∧ (∀ x ∈ frontier Ω, B_op u x = 0)

/-- Defining equivalence for `IsTimeIndependentPDESolution`. -/
theorem isTimeIndependentPDESolution_iff {d m b : ℕ}
    (N_op : ((Fin d → ℝ) → Fin m → ℝ) → (Fin d → ℝ) → Fin m → ℝ)
    (B_op : ((Fin d → ℝ) → Fin m → ℝ) → (Fin d → ℝ) → Fin b → ℝ)
    (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → Fin m → ℝ) :
    IsTimeIndependentPDESolution N_op B_op Ω u ↔
      (∀ x ∈ Ω, N_op u x = 0) ∧ (∀ x ∈ frontier Ω, B_op u x = 0) :=
  Iff.rfl

/-- When `u(t, x) = u₀(x)` is stationary (`∂_t u ≡ 0`) and `T ≥ 0`, the time-dependent PDE system
`\label{PDE}` with initial condition `g = u₀` reduces identically to the time-independent PDE
system. -/
theorem isTimeDependentPDESolution_const_time {d m b : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (N₀ : ((Fin d → ℝ) → Fin m → ℝ) → (Fin d → ℝ) → Fin m → ℝ)
    (B₀ : ((Fin d → ℝ) → Fin m → ℝ) → (Fin d → ℝ) → Fin b → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (Ω : Set (Fin d → ℝ)) (u₀ : (Fin d → ℝ) → Fin m → ℝ)
    (hN : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Ω,
      N_op (fun p ↦ u₀ p.2) (t, x) = N₀ u₀ x)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ frontier Ω,
      B_op (fun p ↦ u₀ p.2) (t, x) = B₀ u₀ x) :
    IsTimeDependentPDESolution N_op B_op u₀ T Ω (fun p ↦ u₀ p.2) ↔
      IsTimeIndependentPDESolution N₀ B₀ Ω u₀ := by
  rw [isTimeDependentPDESolution_iff, isTimeIndependentPDESolution_iff]
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  constructor
  · rintro ⟨hPDE, _, hBC⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hPDE 0 h0T x hx
      rw [timeDeriv_const_time, zero_add, hN 0 h0T x hx] at h1
      exact h1
    · have h1 := hBC 0 h0T x hx
      rw [hB 0 h0T x hx] at h1
      exact h1
  · rintro ⟨hPDE, hBC⟩
    refine ⟨fun t ht x hx ↦ ?_, fun _ _ ↦ rfl, fun t ht x hx ↦ ?_⟩
    · rw [timeDeriv_const_time, zero_add, hN t ht x hx]
      exact hPDE x hx
    · rw [hB t ht x hx]
      exact hBC x hx

/-- Mean-squared PDE residual loss
$\mathcal{L}_r(\theta) = \frac{1}{N_r} \sum_{i=1}^{N_r}
\|\partial_t \boldsymbol{u}(t_r^i, \boldsymbol{x}_r^i) +
\mathcal{N}[\boldsymbol{u}](t_r^i, \boldsymbol{x}_r^i)\|_2^2$. -/
noncomputable def pinnResidualLoss {d m N_r : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) : ℝ :=
  (∑ i : Fin N_r, ‖WithLp.toLp 2 (timeDeriv u (pts_r i) + N_op u (pts_r i))‖ ^ 2) / (N_r : ℝ)

/-- Defining formula for `pinnResidualLoss`. -/
theorem pinnResidualLoss_def {d m N_r : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnResidualLoss N_op pts_r u =
      (∑ i : Fin N_r, ‖WithLp.toLp 2 (timeDeriv u (pts_r i) + N_op u (pts_r i))‖ ^ 2) /
        (N_r : ℝ) := rfl

/-- Mean-squared initial condition loss
$\mathcal{L}_{ic}(\theta) = \frac{1}{N_{ic}} \sum_{i=1}^{N_{ic}}
\|\boldsymbol{u}(0, \boldsymbol{x}_{ic}^i) - \boldsymbol{g}(\boldsymbol{x}_{ic}^i)\|_2^2$. -/
noncomputable def pinnInitialLoss {d m N_ic : ℕ}
    (g : (Fin d → ℝ) → Fin m → ℝ) (pts_ic : Fin N_ic → Fin d → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) : ℝ :=
  (∑ i : Fin N_ic, ‖WithLp.toLp 2 (u (0, pts_ic i) - g (pts_ic i))‖ ^ 2) / (N_ic : ℝ)

/-- Defining formula for `pinnInitialLoss`. -/
theorem pinnInitialLoss_def {d m N_ic : ℕ}
    (g : (Fin d → ℝ) → Fin m → ℝ) (pts_ic : Fin N_ic → Fin d → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnInitialLoss g pts_ic u =
      (∑ i : Fin N_ic, ‖WithLp.toLp 2 (u (0, pts_ic i) - g (pts_ic i))‖ ^ 2) /
        (N_ic : ℝ) := rfl

/-- Mean-squared boundary condition loss
$\mathcal{L}_{bc}(\theta) = \frac{1}{N_{bc}} \sum_{i=1}^{N_{bc}}
\|\mathcal{B}[\boldsymbol{u}](t_{bc}^i, \boldsymbol{x}_{bc}^i)\|_2^2$. -/
noncomputable def pinnBoundaryLoss {d m b N_bc : ℕ}
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) : ℝ :=
  (∑ i : Fin N_bc, ‖WithLp.toLp 2 (B_op u (pts_bc i))‖ ^ 2) / (N_bc : ℝ)

/-- Defining formula for `pinnBoundaryLoss`. -/
theorem pinnBoundaryLoss_def {d m b N_bc : ℕ}
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnBoundaryLoss B_op pts_bc u =
      (∑ i : Fin N_bc, ‖WithLp.toLp 2 (B_op u (pts_bc i))‖ ^ 2) / (N_bc : ℝ) := rfl

/-- Composite PINN loss `\label{PINN}`:
$\mathcal{L}(\theta) = \mathcal{L}_{ic}(\theta) + \mathcal{L}_{bc}(\theta) + \mathcal{L}_r(\theta)$.
-/
noncomputable def pinnTotalLoss {d m b N_r N_ic N_bc : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ)) (pts_ic : Fin N_ic → Fin d → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ)) (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) : ℝ :=
  pinnInitialLoss g pts_ic u + pinnBoundaryLoss B_op pts_bc u + pinnResidualLoss N_op pts_r u

/-- Defining formula for `pinnTotalLoss`. -/
theorem pinnTotalLoss_def {d m b N_r N_ic N_bc : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ)) (pts_ic : Fin N_ic → Fin d → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ)) (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc u =
      pinnInitialLoss g pts_ic u + pinnBoundaryLoss B_op pts_bc u +
        pinnResidualLoss N_op pts_r u := rfl

/-- Bridge expressing `pinnResidualLoss` in terms of `NeuralNetwork.physicsLoss`. -/
theorem pinnResidualLoss_eq_physicsLoss {d m N_r : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnResidualLoss N_op pts_r u =
      NeuralNetwork.physicsLoss
        (fun v tx ↦ WithLp.toLp 2 (timeDeriv v tx + N_op v tx)) 0 pts_r u := by
  rw [pinnResidualLoss_def, NeuralNetwork.physicsLoss_def]
  simp [NeuralNetwork.physicsResidual_apply]

/-- Bridge expressing `pinnInitialLoss` in terms of `NeuralNetwork.dirichletBoundaryLoss`. -/
theorem pinnInitialLoss_eq_dirichletBoundaryLoss {d m N_ic : ℕ}
    (g : (Fin d → ℝ) → Fin m → ℝ) (pts_ic : Fin N_ic → Fin d → ℝ)
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnInitialLoss g pts_ic u =
      NeuralNetwork.dirichletBoundaryLoss
        (fun x ↦ WithLp.toLp 2 (g x)) pts_ic (fun x ↦ WithLp.toLp 2 (u (0, x))) := by
  rw [pinnInitialLoss_def, NeuralNetwork.dirichletBoundaryLoss_eq]
  simp only [Fintype.card_fin]
  rfl

/-- Bridge expressing `pinnBoundaryLoss` in terms of `NeuralNetwork.boundaryLoss`. -/
theorem pinnBoundaryLoss_eq_boundaryLoss {d m b N_bc : ℕ}
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ))
    (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnBoundaryLoss B_op pts_bc u =
      NeuralNetwork.boundaryLoss (fun v tx ↦ WithLp.toLp 2 (B_op v tx)) 0 pts_bc u := by
  rw [pinnBoundaryLoss_def, NeuralNetwork.boundaryLoss_def]
  simp

/-- Nonnegativity of `pinnTotalLoss` for all candidate functions `u`. -/
theorem pinnTotalLoss_nonneg {d m b N_r N_ic N_bc : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ)) (pts_ic : Fin N_ic → Fin d → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ)) (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    0 ≤ pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc u := by
  rw [pinnTotalLoss_def, pinnInitialLoss_eq_dirichletBoundaryLoss,
    pinnBoundaryLoss_eq_boundaryLoss, pinnResidualLoss_eq_physicsLoss]
  exact add_nonneg
    (add_nonneg (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _)
      (NeuralNetwork.boundaryLoss_nonneg _ _ _ _))
    (NeuralNetwork.physicsLoss_nonneg _ _ _ _)

/-- On nonempty collocation grids (`0 < N_r`, `0 < N_ic`, `0 < N_bc`), `pinnTotalLoss`
vanishes if and only if the initial condition, boundary condition, and PDE residual vanish at
every sampled collocation point. -/
theorem pinnTotalLoss_eq_zero_iff {d m b N_r N_ic N_bc : ℕ}
    (hNr : 0 < N_r) (hNic : 0 < N_ic) (hNbc : 0 < N_bc)
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ)
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ)) (pts_ic : Fin N_ic → Fin d → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ)) (u : ℝ × (Fin d → ℝ) → Fin m → ℝ) :
    pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc u = 0 ↔
      (∀ i : Fin N_ic, u (0, pts_ic i) = g (pts_ic i)) ∧
      (∀ i : Fin N_bc, B_op u (pts_bc i) = 0) ∧
      (∀ i : Fin N_r, timeDeriv u (pts_r i) + N_op u (pts_r i) = 0) := by
  rw [pinnTotalLoss_def, pinnInitialLoss_eq_dirichletBoundaryLoss,
    pinnBoundaryLoss_eq_boundaryLoss, pinnResidualLoss_eq_physicsLoss]
  have h1 : 0 ≤ NeuralNetwork.dirichletBoundaryLoss (fun x ↦ WithLp.toLp 2 (g x)) pts_ic
      (fun x ↦ WithLp.toLp 2 (u (0, x))) := NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _
  have h2 : 0 ≤ NeuralNetwork.boundaryLoss (fun v tx ↦ WithLp.toLp 2 (B_op v tx)) 0 pts_bc u :=
    NeuralNetwork.boundaryLoss_nonneg _ _ _ _
  have h3 : 0 ≤ NeuralNetwork.physicsLoss
      (fun v tx ↦ WithLp.toLp 2 (timeDeriv v tx + N_op v tx)) 0 pts_r u :=
    NeuralNetwork.physicsLoss_nonneg _ _ _ _
  have h1_iff :=
    @NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff
      (Fin d → ℝ) (EuclideanSpace ℝ (Fin m)) (Fin N_ic) _ _ ⟨⟨0, hNic⟩⟩
      (fun x ↦ WithLp.toLp 2 (g x)) pts_ic (fun x ↦ WithLp.toLp 2 (u (0, x)))
  have h2_iff :=
    @NeuralNetwork.boundaryLoss_eq_zero_iff
      (ℝ × (Fin d → ℝ)) (Fin m → ℝ) (Fin N_bc) _ (EuclideanSpace ℝ (Fin b)) _ ⟨⟨0, hNbc⟩⟩
      (fun v tx ↦ WithLp.toLp 2 (B_op v tx)) 0 pts_bc u
  have h3_iff :=
    @NeuralNetwork.physicsLoss_eq_zero_iff
      (ℝ × (Fin d → ℝ)) (Fin m → ℝ) (Fin N_r) _ (EuclideanSpace ℝ (Fin m)) _ ⟨⟨0, hNr⟩⟩
      (fun v tx ↦ WithLp.toLp 2 (timeDeriv v tx + N_op v tx)) 0 pts_r u
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2,
    h1_iff, h2_iff, h3_iff]
  have h1' : (∀ i : Fin N_ic,
      (WithLp.toLp 2 (u (0, pts_ic i)) : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 (g (pts_ic i))) ↔
      ∀ i : Fin N_ic, u (0, pts_ic i) = g (pts_ic i) :=
    ⟨fun h i ↦ congrArg WithLp.ofLp (h i), fun h i ↦ congrArg (WithLp.toLp 2) (h i)⟩
  have h2' : (∀ i : Fin N_bc,
      (WithLp.toLp 2 (B_op u (pts_bc i)) : EuclideanSpace ℝ (Fin b)) =
        (0 : (ℝ × (Fin d → ℝ)) → EuclideanSpace ℝ (Fin b)) (pts_bc i)) ↔
      ∀ i : Fin N_bc, B_op u (pts_bc i) = 0 :=
    ⟨fun h i ↦ congrArg WithLp.ofLp (h i), fun h i ↦ congrArg (WithLp.toLp 2) (h i)⟩
  have h3' : (∀ i : Fin N_r,
      (WithLp.toLp 2 (timeDeriv u (pts_r i) + N_op u (pts_r i)) : EuclideanSpace ℝ (Fin m)) =
        (0 : ℝ × (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)) (pts_r i)) ↔
      ∀ i : Fin N_r, timeDeriv u (pts_r i) + N_op u (pts_r i) = 0 :=
    ⟨fun h i ↦ congrArg WithLp.ofLp (h i), fun h i ↦ congrArg (WithLp.toLp 2) (h i)⟩
  rw [h1', h2', h3']
  tauto

/-- Every exact solution of the PDE system `\label{PDE}` achieves zero loss and is a global
minimizer (`IsMinOn`) of `pinnTotalLoss` over all trial functions `u`. -/
theorem isMinOn_pinnTotalLoss_of_exact {d m b N_r N_ic N_bc : ℕ}
    (N_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin m → ℝ)
    (B_op : (ℝ × (Fin d → ℝ) → Fin m → ℝ) → ℝ × (Fin d → ℝ) → Fin b → ℝ)
    (g : (Fin d → ℝ) → Fin m → ℝ) (T : ℝ) (Ω : Set (Fin d → ℝ))
    (pts_r : Fin N_r → ℝ × (Fin d → ℝ)) (pts_ic : Fin N_ic → Fin d → ℝ)
    (pts_bc : Fin N_bc → ℝ × (Fin d → ℝ))
    (hpts_r : ∀ i, pts_r i ∈ Set.Icc (0 : ℝ) T ×ˢ Ω)
    (hpts_ic : ∀ i, pts_ic i ∈ Ω)
    (hpts_bc : ∀ i, pts_bc i ∈ Set.Icc (0 : ℝ) T ×ˢ frontier Ω)
    {u : ℝ × (Fin d → ℝ) → Fin m → ℝ}
    (hu : IsTimeDependentPDESolution N_op B_op g T Ω u) :
    pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc u = 0 ∧
      IsMinOn (pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc) Set.univ u := by
  obtain ⟨hPDE, hIC, hBC⟩ := hu
  have hzero : pinnTotalLoss N_op B_op g pts_r pts_ic pts_bc u = 0 := by
    rw [pinnTotalLoss_def, pinnInitialLoss_eq_dirichletBoundaryLoss,
      pinnBoundaryLoss_eq_boundaryLoss, pinnResidualLoss_eq_physicsLoss,
      NeuralNetwork.dirichletBoundaryLoss_eq,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ pts_bc (fun i ↦
        congrArg (WithLp.toLp 2) (hBC (pts_bc i).1 (hpts_bc i).1 (pts_bc i).2 (hpts_bc i).2)),
      NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts_r (fun i ↦
        congrArg (WithLp.toLp 2) (hPDE (pts_r i).1 (hpts_r i).1 (pts_r i).2 (hpts_r i).2))]
    have h0ic : ∀ i : Fin N_ic,
        ‖(WithLp.toLp 2 (u (0, pts_ic i)) : EuclideanSpace ℝ (Fin m)) -
          WithLp.toLp 2 (g (pts_ic i))‖ ^ 2 = 0 := fun i ↦ by
      rw [congrArg (WithLp.toLp 2) (hIC (pts_ic i) (hpts_ic i)), sub_self, norm_zero, sq,
        mul_zero]
    simp [h0ic]
  refine ⟨hzero, fun v _ ↦ hzero.symm ▸ pinnTotalLoss_nonneg N_op B_op g pts_r pts_ic pts_bc v⟩

end Papers.arxiv_2410_04096

end
