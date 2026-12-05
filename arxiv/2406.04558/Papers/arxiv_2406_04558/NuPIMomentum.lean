module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Juan Ramirez, Tianyue H.
   Zhang, Simon Lacoste-Julien, Jose Gallego-Posada, "On PI Controllers for Updating Lagrange
   Multipliers in Constrained Optimization", arXiv:2406.04558 (v1),
   https://arxiv.org/abs/2406.04558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04558.ConstrainedOpt
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import PaperLib.Optimization.Minimax.OptimisticGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The νPI Algorithm, Closed-Loop Primal-Dual Pipeline, and Momentum Equivalences

Formalization of Section 4 and Appendix B of Sohrabi et al.,
*On PI Controllers for Updating Lagrange Multipliers in Constrained Optimization*
(`arXiv:2406.04558v1`), under standard Lean axioms:

1. **νPI algorithm (`algo:nupi`) and recursive equivalence (`thm:nupi_update_recursive`)**:
   exponential moving average `nupiXi`, cumulative multiplier `nupiTheta`, recursive form
   `nupiRecTheta`, and full equivalence `eq_nupiTheta_iff_recursive`.
2. **Closed-loop primal-dual control pipeline (`fig:plant_diagram`)**: `nupiPlantStep`,
   `nupiPlantSeq`, and `nupiPlantGDSeq` on `ConstrainedOptProblem`, proving inequality
   non-negativity, exact equality-multiplier equivalence with `nupiTheta`, and recovery of
   alternating projected gradient descent-ascent (`altGDASeq`) at `ν = 0, κp = 0, κi = lrD`.
3. **UnifiedMomentum (`algo:um`, `thm:um_update_recursive`)**: `umPhi`, `umTheta`, recursive
   two-step equivalence `eq_umTheta_zero_iff_recursive`.
4. **Theorem `thm:um_as_nupi`**: hyperparameter map `umNuPIKp` and `umNuPIKi`, the 3×3 linear
   system (`umNuPI_system_eq`, `umNuPI_system_unique`, `umNuPI_system_unique_of_ne_zero`), and
   exact trajectory equivalence `umTheta_eq_nupiTheta` for `β ≠ 1`.
5. **Method equivalences (`tab:momentum_as_nupi_summary`, `eq:momentum_betas`)**: Polyak
   sign theorems and exact bridge to `Optimization.heavyBallIter`; Nesterov sign theorem and
   lookahead two-sequence equivalence; gradient ascent and traditional PI specializations;
   generalized and standard optimistic gradient and exact bridge to
   `Optimization.optimisticGradStep` and `Optimization.optimisticGradSeq` on `Set.univ` (matching
   `nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) e t` for all `t ≥ 1`, accounting for the
   single-step initialization `z₁ = z₀ - α • F z₀` of `optimisticGradSeq`).
6. **Strict generality and `EuclideanSpace ℝ (Fin 2)` witness**: separation showing `(0, 1, 1)`
   lies outside the Polyak/UnifiedMomentum sheet and `κp > 0` lies outside Nesterov, plus an
   explicit `Fin 2` witness exercising `heavyBallIter`, `optimisticGradSeq`, and `nupiPlantGDSeq`.
-/

public section

namespace Papers.arxiv_2406_04558

open scoped BigOperators Gradient InnerProductSpace

/-! ### 1. The νPI Algorithm and Recursive Equivalence -/

section NuPIAlgorithm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exponential moving average `ξ_t` of the error signal `e` in `algo:nupi`, initialized at `ξ₀`
and updated for `t ≥ 1` via `ξ_{t+1} = ν • ξ_t + (1 - ν) • e (t + 1)`. -/
def nupiXi (ν : ℝ) (ξ₀ : E) (e : ℕ → E) : ℕ → E
  | 0 => ξ₀
  | t + 1 => ν • nupiXi ν ξ₀ e t + (1 - ν) • e (t + 1)

/-- Definitional unfolding of `nupiXi`. -/
theorem nupiXi_def (ν : ℝ) (ξ₀ : E) (e : ℕ → E) :
    nupiXi ν ξ₀ e =
      Nat.rec ξ₀ (fun t prev ↦ ν • prev + (1 - ν) • e (t + 1)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => change ν • nupiXi ν ξ₀ e t + (1 - ν) • e (t + 1) = _; rw [ih]

@[simp, grind =] theorem nupiXi_zero (ν : ℝ) (ξ₀ : E) (e : ℕ → E) :
    nupiXi ν ξ₀ e 0 = ξ₀ := by rfl

@[simp, grind =] theorem nupiXi_succ (ν : ℝ) (ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiXi ν ξ₀ e (t + 1) = ν • nupiXi ν ξ₀ e t + (1 - ν) • e (t + 1) := by rfl

/-- Evaluation of `nupiXi` at `t = 1`. -/
theorem nupiXi_one (ν : ℝ) (ξ₀ : E) (e : ℕ → E) :
    nupiXi ν ξ₀ e 1 = ν • ξ₀ + (1 - ν) • e 1 := by rfl

/-- Increment `ξ_{t+1} - ξ_t = (1 - ν) • (e (t + 1) - ξ_t)` for `nupiXi`. -/
theorem nupiXi_succ_sub (ν : ℝ) (ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiXi ν ξ₀ e (t + 1) - nupiXi ν ξ₀ e t = (1 - ν) • (e (t + 1) - nupiXi ν ξ₀ e t) := by
  rw [nupiXi_succ, smul_sub]
  have hξ : (1 - ν) • nupiXi ν ξ₀ e t = nupiXi ν ξ₀ e t - ν • nupiXi ν ξ₀ e t := by
    rw [sub_smul, one_smul]
  rw [hξ]
  abel

/-- Cumulative `νPI` iterate sequence `θ_t` (`algo:nupi`), with `θ_0 = θ₀` and
`θ_{t+1} = θ₀ + κp • ξ_t + κi • ∑ τ ∈ Finset.range (t + 1), e τ`. -/
def nupiTheta (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) : ℕ → E
  | 0 => θ₀
  | t + 1 => θ₀ + κp • nupiXi ν ξ₀ e t + κi • ∑ τ ∈ Finset.range (t + 1), e τ

/-- Definitional unfolding of `nupiTheta`. -/
theorem nupiTheta_def (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) :
    nupiTheta ν κp κi θ₀ ξ₀ e = fun t ↦
      match t with
      | 0 => θ₀
      | k + 1 => θ₀ + κp • nupiXi ν ξ₀ e k + κi • ∑ τ ∈ Finset.range (k + 1), e τ := by
  funext t
  cases t <;> rfl

@[simp, grind =] theorem nupiTheta_zero (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) :
    nupiTheta ν κp κi θ₀ ξ₀ e 0 = θ₀ := by rfl

@[simp, grind =] theorem nupiTheta_succ (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta ν κp κi θ₀ ξ₀ e (t + 1) =
      θ₀ + κp • nupiXi ν ξ₀ e t + κi • ∑ τ ∈ Finset.range (t + 1), e τ := by rfl

/-- First step of `nupiTheta`: `θ_1 = θ₀ + κi • e 0 + κp • ξ₀` (`eq:nupi_recursive_first`). -/
theorem nupiTheta_one (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) :
    nupiTheta ν κp κi θ₀ ξ₀ e 1 = θ₀ + κi • e 0 + κp • ξ₀ := by
  rw [nupiTheta_succ, nupiXi_zero, Finset.range_one, Finset.sum_singleton]
  abel

/-- Recursive form of `nupiTheta` using `ξ_{t+1} - ξ_t` (`eq:nupi_recursive`). -/
theorem nupiTheta_succ_succ_xi (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta ν κp κi θ₀ ξ₀ e (t + 2) =
      nupiTheta ν κp κi θ₀ ξ₀ e (t + 1) + κi • e (t + 1) +
        κp • (nupiXi ν ξ₀ e (t + 1) - nupiXi ν ξ₀ e t) := by
  rw [nupiTheta_succ, nupiTheta_succ, Finset.sum_range_succ, smul_add, smul_sub]
  abel

/-- Recursive form of `nupiTheta` (`thm:nupi_update_recursive`, `eq:nupi_recursive_inductive`). -/
theorem nupiTheta_succ_succ (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta ν κp κi θ₀ ξ₀ e (t + 2) =
      nupiTheta ν κp κi θ₀ ξ₀ e (t + 1) + κi • e (t + 1) +
        (κp * (1 - ν)) • (e (t + 1) - nupiXi ν ξ₀ e t) := by
  rw [nupiTheta_succ_succ_xi, nupiXi_succ_sub, mul_smul]

/-- Recursive formulation of `νPI` (`thm:nupi_update_recursive`). -/
def nupiRecTheta (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) : ℕ → E
  | 0 => θ₀
  | 1 => θ₀ + κi • e 0 + κp • ξ₀
  | t + 2 =>
      nupiRecTheta ν κp κi θ₀ ξ₀ e (t + 1) + κi • e (t + 1) +
        (κp * (1 - ν)) • (e (t + 1) - nupiXi ν ξ₀ e t)

/-- Definitional unfolding of `nupiRecTheta`. -/
theorem nupiRecTheta_def (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiRecTheta ν κp κi θ₀ ξ₀ e t =
      match t with
      | 0 => θ₀
      | 1 => θ₀ + κi • e 0 + κp • ξ₀
      | k + 2 =>
          nupiRecTheta ν κp κi θ₀ ξ₀ e (k + 1) + κi • e (k + 1) +
            (κp * (1 - ν)) • (e (k + 1) - nupiXi ν ξ₀ e k) := by
  rcases t with _ | _ | k <;> rfl

@[simp, grind =] theorem nupiRecTheta_zero (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) :
    nupiRecTheta ν κp κi θ₀ ξ₀ e 0 = θ₀ := by rfl

@[simp, grind =] theorem nupiRecTheta_one (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) :
    nupiRecTheta ν κp κi θ₀ ξ₀ e 1 = θ₀ + κi • e 0 + κp • ξ₀ := by rfl

@[simp, grind =] theorem nupiRecTheta_succ_succ (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiRecTheta ν κp κi θ₀ ξ₀ e (t + 2) =
      nupiRecTheta ν κp κi θ₀ ξ₀ e (t + 1) + κi • e (t + 1) +
        (κp * (1 - ν)) • (e (t + 1) - nupiXi ν ξ₀ e t) := by rfl

/-- Equivalence between `nupiTheta` and `nupiRecTheta` (`thm:nupi_update_recursive`). -/
theorem nupiTheta_eq_nupiRecTheta (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta ν κp κi θ₀ ξ₀ e t = nupiRecTheta ν κp κi θ₀ ξ₀ e t := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => rw [nupiTheta_one, nupiRecTheta_one]
  | more t _ ih1 => rw [nupiTheta_succ_succ, nupiRecTheta_succ_succ, ih1]

/-- Full recursive characterization of `nupiTheta` (`thm:nupi_update_recursive`). -/
theorem eq_nupiTheta_iff_recursive (ν κp κi : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (θ : ℕ → E) :
    θ = nupiTheta ν κp κi θ₀ ξ₀ e ↔
      θ 0 = θ₀ ∧
      θ 1 = θ₀ + κi • e 0 + κp • ξ₀ ∧
      ∀ t, θ (t + 2) = θ (t + 1) + κi • e (t + 1) +
        (κp * (1 - ν)) • (e (t + 1) - nupiXi ν ξ₀ e t) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨nupiTheta_zero ν κp κi θ₀ ξ₀ e, nupiTheta_one ν κp κi θ₀ ξ₀ e,
      nupiTheta_succ_succ ν κp κi θ₀ ξ₀ e⟩
  · rintro ⟨h0, h1, hrec⟩
    funext t
    induction t using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => rw [h1, nupiTheta_one]
    | more t _ ih1 => rw [hrec, nupiTheta_succ_succ, ih1]

end NuPIAlgorithm

/-! ### 2. Closed-Loop Primal-Dual Control Pipeline -/

section PlantPipeline

namespace ConstrainedOptProblem

section PlantDefs

variable {E ιIneq ιEq : Type*}

/-- One step of the closed-loop `νPI` primal-dual control pipeline (`fig:plant_diagram`).
Given state `((x, lam, mu), (xiIneqPrev, xiEqPrev))` at step `t`, measures constraint errors
`g(x) - 0` and `h(x) - 0`, updates inequality and equality `νPI` controllers (projecting `lam`
onto the non-negative orthant via `projNonneg` and leaving `mu` unprojected), and calls the
black-box primal optimizer `primalStep x lamNext muNext`. -/
def nupiPlantStep (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E) (ν κp κi : ℝ) (t : ℕ)
    (state : (E × (ιIneq → ℝ) × (ιEq → ℝ)) × ((ιIneq → ℝ) × (ιEq → ℝ))) :
    (E × (ιIneq → ℝ) × (ιEq → ℝ)) × ((ιIneq → ℝ) × (ιEq → ℝ)) :=
  let x := state.1.1
  let lam := state.1.2.1
  let mu := state.1.2.2
  let xiIneqPrev := state.2.1
  let xiEqPrev := state.2.2
  let eIneq : ιIneq → ℝ := fun j ↦ P.ineqCon x j - 0
  let eEq : ιEq → ℝ := fun i ↦ P.eqCon x i - 0
  match t with
  | 0 =>
    let lamNext := projNonneg (fun j ↦ lam j + κi * eIneq j + κp * xiIneqPrev j)
    let muNext := fun i ↦ mu i + κi * eEq i + κp * xiEqPrev i
    ((primalStep x lamNext muNext, lamNext, muNext), (xiIneqPrev, xiEqPrev))
  | _ + 1 =>
    let xiIneq := fun j ↦ ν * xiIneqPrev j + (1 - ν) * eIneq j
    let xiEq := fun i ↦ ν * xiEqPrev i + (1 - ν) * eEq i
    let lamNext := projNonneg (fun j ↦ lam j + κi * eIneq j + κp * (xiIneq j - xiIneqPrev j))
    let muNext := fun i ↦ mu i + κi * eEq i + κp * (xiEq i - xiEqPrev i)
    ((primalStep x lamNext muNext, lamNext, muNext), (xiIneq, xiEq))

/-- Definitional unfolding of `ConstrainedOptProblem.nupiPlantStep`. -/
theorem nupiPlantStep_def (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E) (ν κp κi : ℝ) :
    P.nupiPlantStep primalStep ν κp κi = fun t state ↦
      let x := state.1.1
      let lam := state.1.2.1
      let mu := state.1.2.2
      let xiIneqPrev := state.2.1
      let xiEqPrev := state.2.2
      let eIneq : ιIneq → ℝ := fun j ↦ P.ineqCon x j - 0
      let eEq : ιEq → ℝ := fun i ↦ P.eqCon x i - 0
      match t with
      | 0 =>
        let lamNext := projNonneg (fun j ↦ lam j + κi * eIneq j + κp * xiIneqPrev j)
        let muNext := fun i ↦ mu i + κi * eEq i + κp * xiEqPrev i
        ((primalStep x lamNext muNext, lamNext, muNext), (xiIneqPrev, xiEqPrev))
      | _ + 1 =>
        let xiIneq := fun j ↦ ν * xiIneqPrev j + (1 - ν) * eIneq j
        let xiEq := fun i ↦ ν * xiEqPrev i + (1 - ν) * eEq i
        let lamNext :=
          projNonneg (fun j ↦ lam j + κi * eIneq j + κp * (xiIneq j - xiIneqPrev j))
        let muNext := fun i ↦ mu i + κi * eEq i + κp * (xiEq i - xiEqPrev i)
        ((primalStep x lamNext muNext, lamNext, muNext), (xiIneq, xiEq)) := by
  rfl

@[simp, grind =] theorem nupiPlantStep_zero (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E) (ν κp κi : ℝ)
    (state : (E × (ιIneq → ℝ) × (ιEq → ℝ)) × ((ιIneq → ℝ) × (ιEq → ℝ))) :
    P.nupiPlantStep primalStep ν κp κi 0 state =
      let lamNext := projNonneg (fun j ↦ state.1.2.1 j + κi * (P.ineqCon state.1.1 j - 0) +
        κp * state.2.1 j)
      let muNext := fun i ↦ state.1.2.2 i + κi * (P.eqCon state.1.1 i - 0) + κp * state.2.2 i
      ((primalStep state.1.1 lamNext muNext, lamNext, muNext), state.2) := by
  rcases state with ⟨⟨x, lam, mu⟩, ⟨xiI, xiE⟩⟩
  rfl

@[simp, grind =] theorem nupiPlantStep_succ (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E) (ν κp κi : ℝ) (t : ℕ)
    (state : (E × (ιIneq → ℝ) × (ιEq → ℝ)) × ((ιIneq → ℝ) × (ιEq → ℝ))) :
    P.nupiPlantStep primalStep ν κp κi (t + 1) state =
      let xiIneq := fun j ↦ ν * state.2.1 j + (1 - ν) * (P.ineqCon state.1.1 j - 0)
      let xiEq := fun i ↦ ν * state.2.2 i + (1 - ν) * (P.eqCon state.1.1 i - 0)
      let lamNext := projNonneg (fun j ↦ state.1.2.1 j + κi * (P.ineqCon state.1.1 j - 0) +
        κp * (xiIneq j - state.2.1 j))
      let muNext := fun i ↦ state.1.2.2 i + κi * (P.eqCon state.1.1 i - 0) +
        κp * (xiEq i - state.2.2 i)
      ((primalStep state.1.1 lamNext muNext, lamNext, muNext), (xiIneq, xiEq)) := by
  rcases state with ⟨⟨x, lam, mu⟩, ⟨xiI, xiE⟩⟩
  rfl

/-- Trajectory of the closed-loop `νPI` primal-dual control pipeline (`fig:plant_diagram`). -/
def nupiPlantSeq (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) :
    ℕ → (E × (ιIneq → ℝ) × (ιEq → ℝ)) × ((ιIneq → ℝ) × (ιEq → ℝ))
  | 0 => ((x₀, lam₀, mu₀), (ξIneq₀, ξEq₀))
  | t + 1 => P.nupiPlantStep primalStep ν κp κi t
      (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t)

/-- Definitional unfolding of `ConstrainedOptProblem.nupiPlantSeq`. -/
theorem nupiPlantSeq_def (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) :
    P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ =
      Nat.rec ((x₀, lam₀, mu₀), (ξIneq₀, ξEq₀))
        (fun t s ↦ P.nupiPlantStep primalStep ν κp κi t s) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => change P.nupiPlantStep primalStep ν κp κi t _ = _; rw [ih]

@[simp, grind =] theorem nupiPlantSeq_zero (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) :
    P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ 0 =
      ((x₀, lam₀, mu₀), (ξIneq₀, ξEq₀)) := by rfl

@[simp, grind =] theorem nupiPlantSeq_succ (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) :
    P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1) =
      P.nupiPlantStep primalStep ν κp κi t
        (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t) := by rfl

/-- Inequality multipliers produced by `nupiPlantSeq` remain non-negative for all `t ≥ 1`. -/
theorem nupiPlantSeq_lam_nonneg (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ιIneq) :
    0 ≤ (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.1 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  cases k with
  | zero => simp only [nupiPlantSeq_succ, nupiPlantStep_zero]; exact projNonneg_nonneg _ j
  | succ m => simp only [nupiPlantSeq_succ, nupiPlantStep_succ]; exact projNonneg_nonneg _ j

/-- If `0 ≤ lam₀`, inequality multipliers produced by `nupiPlantSeq` are non-negative for all
`t : ℕ`. -/
theorem nupiPlantSeq_lam_nonneg_of_nonneg (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) {lam₀ : ιIneq → ℝ} (hlam₀ : ∀ j, 0 ≤ lam₀ j) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) (j : ιIneq) :
    0 ≤ (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.1 j := by
  cases t with
  | zero => exact hlam₀ j
  | succ k =>
      exact P.nupiPlantSeq_lam_nonneg primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀
        (Nat.succ_pos k) j

/-- The EMA state `(nupiPlantSeq ... (t + 1)).2.2` for equality constraints equals `nupiXi` on
the measured constraint error sequence `fun k i ↦ P.eqCon x_k i - 0`. -/
theorem nupiPlantSeq_xiEq_eq_nupiXi (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) :
    (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).2.2 =
      nupiXi ν ξEq₀
        (fun k i ↦ P.eqCon
          (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ k).1.1 i - 0) t := by
  induction t with
  | zero => simp
  | succ t ih =>
      ext i
      rw [nupiPlantSeq_succ, nupiPlantStep_succ, nupiXi_succ]
      simp only [ih, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The unprojected equality multipliers in `nupiPlantSeq` match `nupiTheta` on the measured
constraint error sequence `fun k i ↦ P.eqCon x_k i - 0`. -/
theorem nupiPlantSeq_mu_eq_nupiTheta (P : ConstrainedOptProblem E ιIneq ιEq)
    (primalStep : E → (ιIneq → ℝ) → (ιEq → ℝ) → E)
    (ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) :
    (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.2 =
      nupiTheta ν κp κi mu₀ ξEq₀
        (fun k i ↦ P.eqCon
          (P.nupiPlantSeq primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ k).1.1 i - 0) t := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one =>
      ext i
      rw [nupiTheta_one]
      simp only [nupiPlantSeq_succ, nupiPlantStep_zero, nupiPlantSeq_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
  | more t _ ih1 =>
      ext i
      rw [nupiTheta_succ_succ, nupiPlantSeq_succ, nupiPlantStep_succ, ih1,
        P.nupiPlantSeq_xiEq_eq_nupiXi primalStep ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

end PlantDefs

section PlantGD

variable {E ιIneq ιEq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιIneq] [Fintype ιEq]

/-- Closed-loop `νPI` control trajectory instantiating `primalStep` with primal gradient descent
`x - lrP • ∇ (fun y ↦ P.lagrangianSplit y lam mu) x` on the split Lagrangian. -/
noncomputable def nupiPlantGDSeq (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) :
    ℕ → (E × (ιIneq → ℝ) × (ιEq → ℝ)) × ((ιIneq → ℝ) × (ιEq → ℝ)) :=
  P.nupiPlantSeq (fun x lam mu ↦ x - lrP • ∇ (fun y ↦ P.lagrangianSplit y lam mu) x)
    ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀

/-- Definitional unfolding of `ConstrainedOptProblem.nupiPlantGDSeq`. -/
theorem nupiPlantGDSeq_def (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) :
    P.nupiPlantGDSeq lrP ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ =
      P.nupiPlantSeq (fun x lam mu ↦ x - lrP • ∇ (fun y ↦ P.lagrangianSplit y lam mu) x)
        ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ := by rfl

@[simp, grind =] theorem nupiPlantGDSeq_apply (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) :
    P.nupiPlantGDSeq lrP ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t =
      P.nupiPlantSeq (fun x lam mu ↦ x - lrP • ∇ (fun y ↦ P.lagrangianSplit y lam mu) x)
        ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t := by rfl

/-- Inequality multipliers in `nupiPlantGDSeq` remain non-negative for all `t ≥ 1`. -/
theorem nupiPlantGDSeq_lam_nonneg (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP ν κp κi : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ιIneq) :
    0 ≤ (P.nupiPlantGDSeq lrP ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.1 j :=
  P.nupiPlantSeq_lam_nonneg _ ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ ht j

/-- If `0 ≤ lam₀`, inequality multipliers in `nupiPlantGDSeq` are non-negative for all `t : ℕ`. -/
theorem nupiPlantGDSeq_lam_nonneg_of_nonneg (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP ν κp κi : ℝ) (x₀ : E) {lam₀ : ιIneq → ℝ} (hlam₀ : ∀ j, 0 ≤ lam₀ j) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) (j : ιIneq) :
    0 ≤ (P.nupiPlantGDSeq lrP ν κp κi x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.1 j :=
  P.nupiPlantSeq_lam_nonneg_of_nonneg _ ν κp κi x₀ hlam₀ mu₀ ξIneq₀ ξEq₀ t j

/-- When `ν = 0`, `κp = 0`, `κi = lrD`, the dual update of `nupiPlantGDSeq` matches projected
gradient ascent `lam_{t+1} = projNonneg (lam_t + lrD * g(x_t))`,
`mu_{t+1} = mu_t + lrD * h(x_t)`. -/
theorem nupiPlantGDSeq_dual_eq_ga (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP lrD : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) :
    (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.2.1 =
      projNonneg (fun j ↦
        (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.1 j +
          lrD * P.ineqCon (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.1 j) ∧
    (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.2.2 =
      fun i ↦
        (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.2 i +
          lrD * P.eqCon (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.1 i := by
  cases t with
  | zero =>
      simp only [nupiPlantGDSeq_apply, nupiPlantSeq_succ, nupiPlantStep_zero,
        sub_zero, zero_mul, add_zero]
      exact ⟨trivial, trivial⟩
  | succ k =>
      simp only [nupiPlantGDSeq_apply, nupiPlantSeq_succ, nupiPlantStep_succ,
        sub_zero, zero_mul, add_zero]
      exact ⟨trivial, trivial⟩

/-- When `ν = 0`, `κp = 0`, `κi = lrD`, the primal-dual trajectory of `nupiPlantGDSeq` equals
alternating gradient descent-ascent `P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀)`. -/
theorem nupiPlantGDSeq_eq_altGDASeq (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP lrD : ℝ) (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ)
    (ξIneq₀ : ιIneq → ℝ) (ξEq₀ : ιEq → ℝ) (t : ℕ) :
    (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.1 =
      (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) t).1 ∧
    (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.1 =
      (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) t).2 ∘ Sum.inl ∧
    (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.2.2 =
      (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) t).2 ∘ Sum.inr := by
  induction t with
  | zero =>
      refine ⟨by simp, ?_, ?_⟩
      · ext j; simp
      · ext i; simp
  | succ t ih =>
      rcases ih with ⟨ihx, ihlam, ihmu⟩
      have hdual := P.nupiPlantGDSeq_dual_eq_ga lrP lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t
      have hlamNext :
          (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.2.1 =
            (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) (t + 1)).2 ∘ Sum.inl := by
        ext j
        rw [hdual.1, altGDASeq_succ, altGDAStep_apply]
        dsimp only
        rw [Function.comp_apply, projDual_apply, Sum.elim_inl, projNonneg_apply, projNonneg_apply,
          Function.comp_apply, P.stackedCon_apply_inl, ihx, ihlam]
        rfl
      have hmuNext :
          (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.2.2 =
            (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) (t + 1)).2 ∘ Sum.inr := by
        ext i
        rw [hdual.2, altGDASeq_succ, altGDAStep_apply]
        dsimp only
        rw [Function.comp_apply, projDual_apply, Sum.elim_inr, Function.comp_apply,
          P.stackedCon_apply_inr, ihx, ihmu]
        rfl
      have hxNext :
          (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.1 =
            (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) (t + 1)).1 := by
        have hxstep :
            (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.1 =
              (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.1 -
                lrP • ∇ (fun y ↦ P.lagrangianSplit y
                  (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.2.1
                  (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ (t + 1)).1.2.2)
                  (P.nupiPlantGDSeq lrP 0 0 lrD x₀ lam₀ mu₀ ξIneq₀ ξEq₀ t).1.1 := by
          cases t with
          | zero => simp [nupiPlantGDSeq_apply, nupiPlantSeq_succ, nupiPlantStep_zero]
          | succ k => simp [nupiPlantGDSeq_apply, nupiPlantSeq_succ, nupiPlantStep_succ]
        rw [hxstep, altGDASeq_succ, P.altGDAStep_primal_eq_gradient_lagrangian, ihx, hlamNext,
          hmuNext]
        have hL :
            (fun y ↦ P.lagrangianSplit y
              ((P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) (t + 1)).2 ∘ Sum.inl)
              ((P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) (t + 1)).2 ∘ Sum.inr)) =
              fun y ↦ P.lagrangian y (P.altGDASeq lrP lrD x₀ (Sum.elim lam₀ mu₀) (t + 1)).2 := by
          ext y
          exact (P.lagrangian_eq_lagrangianSplit y _).symm
        rw [hL, ← P.altGDASeq_succ]
      exact ⟨hxNext, hlamNext, hmuNext⟩

end PlantGD

end ConstrainedOptProblem

end PlantPipeline

/-! ### 3. UnifiedMomentum and Two-Step Recurrence (`algo:um`, `thm:um_update_recursive`) -/

section UnifiedMomentum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Momentum state sequence `φ_t` in `algo:um` (`UnifiedMomentum`, Shen et al. 2018):
`φ_0 = φ₀` and `φ_{t+1} = β • φ_t + α • e t`. -/
def umPhi (α β : ℝ) (φ₀ : E) (e : ℕ → E) : ℕ → E
  | 0 => φ₀
  | t + 1 => β • umPhi α β φ₀ e t + α • e t

/-- Definitional unfolding of `umPhi`. -/
theorem umPhi_def (α β : ℝ) (φ₀ : E) (e : ℕ → E) :
    umPhi α β φ₀ e = Nat.rec φ₀ (fun t prev ↦ β • prev + α • e t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => change β • umPhi α β φ₀ e t + α • e t = _; rw [ih]

@[simp, grind =] theorem umPhi_zero (α β : ℝ) (φ₀ : E) (e : ℕ → E) :
    umPhi α β φ₀ e 0 = φ₀ := by rfl

@[simp, grind =] theorem umPhi_succ (α β : ℝ) (φ₀ : E) (e : ℕ → E) (t : ℕ) :
    umPhi α β φ₀ e (t + 1) = β • umPhi α β φ₀ e t + α • e t := by rfl

/-- Iterate sequence `θ_t` in `algo:um` (`UnifiedMomentum`):
`θ_{t+1} = θ_t + φ_{t+1} + (β * γ) • (φ_{t+1} - φ_t)`. -/
def umTheta (α β γ : ℝ) (θ₀ φ₀ : E) (e : ℕ → E) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
      umTheta α β γ θ₀ φ₀ e t + umPhi α β φ₀ e (t + 1) +
        (β * γ) • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t)

/-- Definitional unfolding of `umTheta`. -/
theorem umTheta_def (α β γ : ℝ) (θ₀ φ₀ : E) (e : ℕ → E) :
    umTheta α β γ θ₀ φ₀ e =
      Nat.rec θ₀ (fun t prev ↦
        prev + umPhi α β φ₀ e (t + 1) +
          (β * γ) • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
      change umTheta α β γ θ₀ φ₀ e t + umPhi α β φ₀ e (t + 1) +
        (β * γ) • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t) = _
      rw [ih]

@[simp, grind =] theorem umTheta_zero (α β γ : ℝ) (θ₀ φ₀ : E) (e : ℕ → E) :
    umTheta α β γ θ₀ φ₀ e 0 = θ₀ := by rfl

@[simp, grind =] theorem umTheta_succ (α β γ : ℝ) (θ₀ φ₀ : E) (e : ℕ → E) (t : ℕ) :
    umTheta α β γ θ₀ φ₀ e (t + 1) =
      umTheta α β γ θ₀ φ₀ e t + umPhi α β φ₀ e (t + 1) +
        (β * γ) • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t) := by rfl

/-- First iterate of `umTheta` when initialized at `φ₀ = 0` (`eq:um_recursive_first`). -/
theorem umTheta_one_zero (α β γ : ℝ) (θ₀ : E) (e : ℕ → E) :
    umTheta α β γ θ₀ 0 e 1 = θ₀ + (α * (1 + β * γ)) • e 0 := by
  rw [umTheta_succ, umTheta_zero, umPhi_succ, umPhi_zero, smul_zero, zero_add, sub_zero,
    ← mul_smul, add_assoc, ← add_smul]
  congr 2
  ring

/-- Single-sequence two-step recurrence for `umTheta` (`thm:um_update_recursive`,
`eq:um_recursive_inductive`). -/
theorem umTheta_succ_succ (α β γ : ℝ) (θ₀ φ₀ : E) (e : ℕ → E) (t : ℕ) :
    umTheta α β γ θ₀ φ₀ e (t + 2) =
      umTheta α β γ θ₀ φ₀ e (t + 1) + α • e (t + 1) +
        β • (umTheta α β γ θ₀ φ₀ e (t + 1) - umTheta α β γ θ₀ φ₀ e t) +
        (α * β * γ) • (e (t + 1) - e t) := by
  have hphi : umPhi α β φ₀ e (t + 2) = β • umPhi α β φ₀ e (t + 1) + α • e (t + 1) :=
    umPhi_succ α β φ₀ e (t + 1)
  have hphi_sub : umPhi α β φ₀ e (t + 2) - umPhi α β φ₀ e (t + 1) =
      β • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t) + α • (e (t + 1) - e t) := by
    rw [umPhi_succ α β φ₀ e (t + 1), umPhi_succ α β φ₀ e t]
    simp only [smul_sub]
    abel
  have hs1 : (β * γ) • (β • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t)) =
      β • ((β * γ) • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t)) := by
    rw [← mul_smul, mul_comm (β * γ) β, mul_smul]
  have hs2 : (β * γ) • (α • (e (t + 1) - e t)) = (α * β * γ) • (e (t + 1) - e t) := by
    rw [← mul_smul]
    congr 1
    ring
  rw [umTheta_succ, hphi_sub, hphi, smul_add, hs1, hs2]
  have hdiff : umTheta α β γ θ₀ φ₀ e (t + 1) - umTheta α β γ θ₀ φ₀ e t =
      umPhi α β φ₀ e (t + 1) + (β * γ) • (umPhi α β φ₀ e (t + 1) - umPhi α β φ₀ e t) := by
    rw [umTheta_succ]
    abel
  rw [hdiff, smul_add]
  abel

/-- Full recursive characterization of `umTheta` initialized at `φ₀ = 0`
(`thm:um_update_recursive`). -/
theorem eq_umTheta_zero_iff_recursive (α β γ : ℝ) (θ₀ : E) (e : ℕ → E) (θ : ℕ → E) :
    θ = umTheta α β γ θ₀ 0 e ↔
      θ 0 = θ₀ ∧
      θ 1 = θ₀ + (α * (1 + β * γ)) • e 0 ∧
      ∀ t, θ (t + 2) = θ (t + 1) + α • e (t + 1) + β • (θ (t + 1) - θ t) +
        (α * β * γ) • (e (t + 1) - e t) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨umTheta_zero α β γ θ₀ 0 e, umTheta_one_zero α β γ θ₀ e,
      umTheta_succ_succ α β γ θ₀ 0 e⟩
  · rintro ⟨h0, h1, hrec⟩
    funext t
    induction t using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => rw [h1, umTheta_one_zero]
    | more t ih0 ih1 => rw [hrec, umTheta_succ_succ, ih0, ih1]

end UnifiedMomentum

/-! ### 4. Equivalence Between `UnifiedMomentum` and `νPI` (`thm:um_as_nupi`) -/

section UMAsNuPI

/-- Proportional gain `κp = -(α * β) / (1 - β)^2 * (1 - γ * (1 - β))` realizing
`UnifiedMomentum(α, β, γ)` inside `νPI` (`thm:um_as_nupi`). -/
noncomputable def umNuPIKp (α β γ : ℝ) : ℝ := -(α * β) / (1 - β) ^ 2 * (1 - γ * (1 - β))

/-- Definitional unfolding of `umNuPIKp`. -/
theorem umNuPIKp_def :
    umNuPIKp = fun α β γ ↦ -(α * β) / (1 - β) ^ 2 * (1 - γ * (1 - β)) := by rfl

@[simp, grind =] theorem umNuPIKp_apply (α β γ : ℝ) :
    umNuPIKp α β γ = -(α * β) / (1 - β) ^ 2 * (1 - γ * (1 - β)) := by rfl

/-- Integral gain `κi = α / (1 - β)` realizing `UnifiedMomentum(α, β, γ)` inside `νPI`
(`thm:um_as_nupi`). -/
noncomputable def umNuPIKi (α β : ℝ) : ℝ := α / (1 - β)

/-- Definitional unfolding of `umNuPIKi`. -/
theorem umNuPIKi_def :
    umNuPIKi = fun α β ↦ α / (1 - β) := by rfl

@[simp, grind =] theorem umNuPIKi_apply (α β : ℝ) :
    umNuPIKi α β = α / (1 - β) := by rfl

/-- The choices `ν = β`, `κp = umNuPIKp α β γ`, `κi = umNuPIKi α β` solve the 3×3 linear
system `eq:nupi_um_system` (`appendix.tex:141-147`) whenever `β ≠ 1`. -/
theorem umNuPI_system_eq {α β γ : ℝ} (hβ : β ≠ 1) :
    umNuPIKi α β + (1 - β) * umNuPIKp α β γ = α * (1 + β * γ) ∧
    β * umNuPIKi α β + (1 - β) * (1 - β + β) * umNuPIKp α β γ = α * β * γ ∧
    (1 - β) * (β - β) * umNuPIKp α β γ = 0 := by
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  refine ⟨?_, ?_, by ring⟩
  · rw [umNuPIKi_apply, umNuPIKp_apply]; field_simp [h1b]; ring
  · rw [umNuPIKi_apply, umNuPIKp_apply]; field_simp [h1b]; ring

/-- Uniqueness of solutions to `eq:nupi_um_system` under `β ≠ 1`, `ν ≠ 1`, and `κp ≠ 0`. -/
theorem umNuPI_system_unique {α β γ ν κp κi : ℝ} (hβ : β ≠ 1) (hν : ν ≠ 1) (hκp : κp ≠ 0)
    (h1 : κi + (1 - ν) * κp = α * (1 + β * γ))
    (h2 : β * κi + (1 - ν) * (1 - ν + β) * κp = α * β * γ)
    (h3 : (1 - ν) * (β - ν) * κp = 0) :
    ν = β ∧ κp = umNuPIKp α β γ ∧ κi = umNuPIKi α β := by
  have h1n : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hbn : β - ν = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hκp)).resolve_left h1n
  have hνeq : ν = β := (sub_eq_zero.mp hbn).symm
  rcases hνeq with rfl
  have hdiff : (1 - ν) ^ 2 * κp = -(α * ν * (1 - γ * (1 - ν))) := by
    calc (1 - ν) ^ 2 * κp = (ν * κi + (1 - ν) * (1 - ν + ν) * κp) - ν * (κi + (1 - ν) * κp) := by
          ring
      _ = α * ν * γ - ν * (α * (1 + ν * γ)) := by rw [h2, h1]
      _ = -(α * ν * (1 - γ * (1 - ν))) := by ring
  have hkp : κp = umNuPIKp α ν γ := by
    rw [umNuPIKp_apply]
    field_simp [h1b]
    linarith [hdiff]
  have hsys := (umNuPI_system_eq (α := α) (β := ν) (γ := γ) hβ).1
  rw [hkp] at h1
  have hki : κi = umNuPIKi α ν := by linarith [h1, hsys]
  exact ⟨rfl, hkp, hki⟩

/-- Uniqueness of solutions to `eq:nupi_um_system` when `β ≠ 1` and
`α * β * (1 - γ * (1 - β)) ≠ 0` (no prior assumptions on `ν` or `κp`). -/
theorem umNuPI_system_unique_of_ne_zero {α β γ ν κp κi : ℝ} (hβ : β ≠ 1)
    (hne : α * β * (1 - γ * (1 - β)) ≠ 0)
    (h1 : κi + (1 - ν) * κp = α * (1 + β * γ))
    (h2 : β * κi + (1 - ν) * (1 - ν + β) * κp = α * β * γ)
    (h3 : (1 - ν) * (β - ν) * κp = 0) :
    ν = β ∧ κp = umNuPIKp α β γ ∧ κi = umNuPIKi α β := by
  have hquad : (1 - ν) ^ 2 * κp = -(α * β * (1 - γ * (1 - β))) := by
    calc (1 - ν) ^ 2 * κp = (β * κi + (1 - ν) * (1 - ν + β) * κp) - β * (κi + (1 - ν) * κp) := by
          ring
      _ = α * β * γ - β * (α * (1 + β * γ)) := by rw [h2, h1]
      _ = -(α * β * (1 - γ * (1 - β))) := by ring
  have hprod_ne : (1 - ν) ^ 2 * κp ≠ 0 := by rw [hquad]; exact neg_ne_zero.mpr hne
  have hν : ν ≠ 1 := fun h ↦ hprod_ne (by rw [h, sub_self, zero_pow two_ne_zero, zero_mul])
  have hκp : κp ≠ 0 := right_ne_zero_of_mul hprod_ne
  exact umNuPI_system_unique hβ hν hκp h1 h2 h3

/-- Matrix-vector factorization from `appendix.tex:130-136` comparing the recursive `νPI` and
`UnifiedMomentum` increments at step `t + 2` (`t ≥ 2` in paper indexing). -/
theorem nupi_um_step_difference_decomp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ν κp κi α β γ : ℝ) (ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    (κi + (1 - ν) * κp - α * (1 + β * γ)) • e (t + 2) +
      (-β * κi - (1 - ν) * (1 + β - ν) * κp + α * β * γ) • e (t + 1) +
      ((1 - ν) * (β - ν) * κp) • nupiXi ν ξ₀ e t =
      (κi • e (t + 2) + κp • (nupiXi ν ξ₀ e (t + 2) - nupiXi ν ξ₀ e (t + 1))) -
        (α • e (t + 2) + β • (κi • e (t + 1) +
          κp • (nupiXi ν ξ₀ e (t + 1) - nupiXi ν ξ₀ e t)) +
          (α * β * γ) • (e (t + 2) - e (t + 1))) := by
  have hxi2 : nupiXi ν ξ₀ e (t + 2) - nupiXi ν ξ₀ e (t + 1) =
      (1 - ν) • (e (t + 2) - (ν • nupiXi ν ξ₀ e t + (1 - ν) • e (t + 1))) := by
    rw [show t + 2 = (t + 1) + 1 from rfl, nupiXi_succ_sub, nupiXi_succ]
  have hxi1 : nupiXi ν ξ₀ e (t + 1) - nupiXi ν ξ₀ e t =
      (1 - ν) • (e (t + 1) - nupiXi ν ξ₀ e t) := nupiXi_succ_sub ν ξ₀ e t
  rw [hxi2, hxi1]
  simp only [smul_add, smul_sub, ← mul_smul]
  have h2 : (κi + (1 - ν) * κp - α * (1 + β * γ)) • e (t + 2) =
      κi • e (t + 2) + (κp * (1 - ν)) • e (t + 2) - α • e (t + 2) -
        (α * β * γ) • e (t + 2) := by
    have hc : κi + (1 - ν) * κp - α * (1 + β * γ) = κi + κp * (1 - ν) - α - α * β * γ := by
      ring
    rw [hc]
    simp only [add_smul, sub_smul]
  have h1 : (-β * κi - (1 - ν) * (1 + β - ν) * κp + α * β * γ) • e (t + 1) =
      -((β * κi) • e (t + 1)) - (κp * ((1 - ν) * (1 - ν))) • e (t + 1) -
        (β * (κp * (1 - ν))) • e (t + 1) + (α * β * γ) • e (t + 1) := by
    have hc : -β * κi - (1 - ν) * (1 + β - ν) * κp + α * β * γ =
        -(β * κi) - κp * ((1 - ν) * (1 - ν)) - β * (κp * (1 - ν)) + α * β * γ := by ring
    rw [hc]
    simp only [add_smul, sub_smul, neg_smul]
  have h0 : ((1 - ν) * (β - ν) * κp) • nupiXi ν ξ₀ e t =
      (β * (κp * (1 - ν))) • nupiXi ν ξ₀ e t - (κp * ((1 - ν) * ν)) • nupiXi ν ξ₀ e t := by
    have hc : (1 - ν) * (β - ν) * κp = β * (κp * (1 - ν)) - κp * ((1 - ν) * ν) := by ring
    rw [hc, sub_smul]
  rw [h2, h1, h0]
  abel

/-- Function-level equivalence of `UnifiedMomentum(α, β, γ; φ₀ = 0)` and `νPI` (`thm:um_as_nupi`)
for any `β ≠ 1`. -/
theorem umTheta_zero_eq_nupiTheta_fun {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β γ : ℝ} (hβ : β ≠ 1) (θ₀ : E) (e : ℕ → E) :
    umTheta α β γ θ₀ 0 e =
      nupiTheta β (umNuPIKp α β γ) (umNuPIKi α β) θ₀ ((1 - β) • e 0) e := by
  symm
  rw [eq_umTheta_zero_iff_recursive]
  have hsys := umNuPI_system_eq (α := α) (β := β) (γ := γ) hβ
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  refine ⟨nupiTheta_zero _ _ _ _ _ _, ?_, fun t ↦ ?_⟩
  · rw [nupiTheta_one, ← mul_smul, add_assoc, ← add_smul]
    rw [show umNuPIKi α β + umNuPIKp α β γ * (1 - β) = α * (1 + β * γ) by linarith [hsys.1]]
  · cases t with
    | zero =>
        rw [nupiTheta_succ_succ, nupiTheta_one, nupiTheta_zero, nupiXi_zero, ← mul_smul]
        simp only [smul_add, smul_sub, ← mul_smul]
        have hc1 : umNuPIKi α β + umNuPIKp α β γ * (1 - β) = α + α * β * γ := by
          linarith [hsys.1]
        have hc0 : -(umNuPIKp α β γ * (1 - β) * (1 - β)) =
            β * umNuPIKi α β + β * (umNuPIKp α β γ * (1 - β)) - α * β * γ := by
          rw [umNuPIKp_apply, umNuPIKi_apply]; field_simp [h1b]; ring
        have hstep :
            umNuPIKi α β • e 1 +
              ((umNuPIKp α β γ * (1 - β)) • e 1 - (umNuPIKp α β γ * (1 - β) * (1 - β)) • e 0) =
              α • e 1 + (β * umNuPIKi α β) • e 0 + (β * (umNuPIKp α β γ * (1 - β))) • e 0 +
                ((α * β * γ) • e 1 - (α * β * γ) • e 0) := by
          have hl :
              umNuPIKi α β • e 1 +
                ((umNuPIKp α β γ * (1 - β)) • e 1 -
                  (umNuPIKp α β γ * (1 - β) * (1 - β)) • e 0) =
                (umNuPIKi α β + umNuPIKp α β γ * (1 - β)) • e 1 +
                  (-(umNuPIKp α β γ * (1 - β) * (1 - β))) • e 0 := by
            simp only [add_smul, neg_smul]; abel
          have hr :
              α • e 1 + (β * umNuPIKi α β) • e 0 + (β * (umNuPIKp α β γ * (1 - β))) • e 0 +
                ((α * β * γ) • e 1 - (α * β * γ) • e 0) =
                (α + α * β * γ) • e 1 +
                  (β * umNuPIKi α β + β * (umNuPIKp α β γ * (1 - β)) - α * β * γ) • e 0 := by
            simp only [add_smul, sub_smul]; abel
          rw [hl, hr, hc1, hc0]
        calc
          θ₀ + umNuPIKi α β • e 0 + (umNuPIKp α β γ * (1 - β)) • e 0 + umNuPIKi α β • e 1 +
              ((umNuPIKp α β γ * (1 - β)) • e 1 - (umNuPIKp α β γ * (1 - β) * (1 - β)) • e 0)
            = θ₀ + umNuPIKi α β • e 0 + (umNuPIKp α β γ * (1 - β)) • e 0 +
                (umNuPIKi α β • e 1 + ((umNuPIKp α β γ * (1 - β)) • e 1 -
                  (umNuPIKp α β γ * (1 - β) * (1 - β)) • e 0)) := by abel
          _ = _ := by rw [hstep]; abel
    | succ s =>
        have hdecomp := nupi_um_step_difference_decomp β (umNuPIKp α β γ) (umNuPIKi α β)
          α β γ ((1 - β) • e 0) e s
        have hc2 : umNuPIKi α β + (1 - β) * umNuPIKp α β γ - α * (1 + β * γ) = 0 := by
          linarith [hsys.1]
        have hc1 : -β * umNuPIKi α β - (1 - β) * (1 + β - β) * umNuPIKp α β γ + α * β * γ =
            0 := by linarith [hsys.2.1]
        have hc0 : (1 - β) * (β - β) * umNuPIKp α β γ = 0 := by ring
        rw [hc2, hc1, hc0, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hdecomp
        have hdiff := sub_eq_zero.mp hdecomp.symm
        let θ := nupiTheta β (umNuPIKp α β γ) (umNuPIKi α β) θ₀ ((1 - β) • e 0) e
        let ξ := nupiXi β ((1 - β) • e 0) e
        have hA : θ (s + 3) - θ (s + 2) =
            umNuPIKi α β • e (s + 2) + umNuPIKp α β γ • (ξ (s + 2) - ξ (s + 1)) := by
          dsimp only [θ, ξ]
          rw [show s + 3 = (s + 1) + 2 from rfl, show s + 2 = (s + 1) + 1 from rfl,
            nupiTheta_succ_succ_xi]
          abel
        have hB : θ (s + 2) - θ (s + 1) =
            umNuPIKi α β • e (s + 1) + umNuPIKp α β γ • (ξ (s + 1) - ξ s) := by
          dsimp only [θ, ξ]
          rw [nupiTheta_succ_succ_xi]
          abel
        have hrec : θ (s + 3) - θ (s + 2) =
            α • e (s + 2) + β • (θ (s + 2) - θ (s + 1)) +
              (α * β * γ) • (e (s + 2) - e (s + 1)) := by
          rw [hA, hB]
          exact hdiff
        calc θ ((s + 1) + 2) = θ (s + 2) + (θ (s + 3) - θ (s + 2)) := by abel
          _ = θ (s + 2) + (α • e (s + 2) + β • (θ (s + 2) - θ (s + 1)) +
                (α * β * γ) • (e (s + 2) - e (s + 1))) := by rw [hrec]
          _ = _ := by abel

/-- Pointwise equivalence between `UnifiedMomentum(α, β, γ; φ₀ = 0)` and `νPI` (`thm:um_as_nupi`)
for `β ≠ 1`. -/
theorem umTheta_eq_nupiTheta {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β γ : ℝ} (hβ : β ≠ 1) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    umTheta α β γ θ₀ 0 e t =
      nupiTheta β (umNuPIKp α β γ) (umNuPIKi α β) θ₀ ((1 - β) • e 0) e t :=
  congrFun (umTheta_zero_eq_nupiTheta_fun hβ θ₀ e) t

end UMAsNuPI

/-! ### 5. Classical Optimization Method Equivalences (`tab:momentum_as_nupi_summary`) -/

section MethodEquivalences

/-! #### 5.1 Polyak Heavy Ball (`γ = 0`) -/

/-- Polyak proportional gain formula (`eq:momentum_betas`): `κp = -(α * β) / (1 - β)^2`. -/
theorem umNuPIKp_polyak (α β : ℝ) :
    umNuPIKp α β 0 = -(α * β) / (1 - β) ^ 2 := by
  rw [umNuPIKp_apply, zero_mul, sub_zero, mul_one]

/-- Positive Polyak momentum (`β > 0, β ≠ 1`, `α > 0`) induces strictly negative `κp`. -/
theorem umNuPIKp_polyak_neg_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≠ 1) :
    umNuPIKp α β 0 < 0 := by
  rw [umNuPIKp_polyak]
  have hsq : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hβ1.symm)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hα hβ)) hsq

/-- Negative Polyak momentum (`β < 0`, `α > 0`) induces strictly positive `κp`. -/
theorem umNuPIKp_polyak_pos_of_neg {α β : ℝ} (hα : 0 < α) (hβ : β < 0) :
    0 < umNuPIKp α β 0 := by
  rw [umNuPIKp_polyak]
  have hsq : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (by linarith)
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hα hβ)) hsq

/-- Exact bridge between `Optimization.heavyBallIter` (with `x_{-1} = θ₀`) and
`UnifiedMomentum(α, β, 0)` on `e_k = -g (x_k)`. -/
theorem heavyBallIter_eq_umTheta_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α β : ℝ) (θ₀ : E) (t : ℕ) :
    Optimization.heavyBallIter g α β θ₀ θ₀ t =
      umTheta α β 0 θ₀ 0 (fun k ↦ -g (Optimization.heavyBallIter g α β θ₀ θ₀ k)) t := by
  have hfun :
      Optimization.heavyBallIter g α β θ₀ θ₀ =
        umTheta α β 0 θ₀ 0 (fun k ↦ -g (Optimization.heavyBallIter g α β θ₀ θ₀ k)) := by
    rw [eq_umTheta_zero_iff_recursive]
    refine ⟨Optimization.heavyBallIter_zero g α β θ₀ θ₀, ?_, fun k ↦ ?_⟩
    · rw [Optimization.heavyBallIter_one, Optimization.heavyBallIter_zero, sub_self, smul_zero,
        add_zero, mul_zero, add_zero, mul_one, smul_neg, sub_eq_add_neg]
    · rw [Optimization.heavyBallIter_succ_succ]
      simp only [mul_zero, zero_smul, add_zero, smul_neg, sub_eq_add_neg]
  exact congrFun hfun t

/-- Exact realization of `Optimization.heavyBallIter` (`x_{-1} = θ₀`, `β ≠ 1`) as `νPI`. -/
theorem heavyBallIter_eq_nupiTheta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α : ℝ) {β : ℝ} (hβ : β ≠ 1) (θ₀ : E) (t : ℕ) :
    Optimization.heavyBallIter g α β θ₀ θ₀ t =
      nupiTheta β (umNuPIKp α β 0) (umNuPIKi α β) θ₀ ((1 - β) • (-g θ₀))
        (fun k ↦ -g (Optimization.heavyBallIter g α β θ₀ θ₀ k)) t := by
  rw [heavyBallIter_eq_umTheta_zero, umTheta_eq_nupiTheta hβ]
  simp

/-! #### 5.2 Constant-Momentum Nesterov (`γ = 1`) -/

/-- Nesterov proportional gain formula (`eq:momentum_betas`): `κp = -(α * β^2) / (1 - β)^2`. -/
theorem umNuPIKp_nesterov (α β : ℝ) :
    umNuPIKp α β 1 = -(α * β ^ 2) / (1 - β) ^ 2 := by
  rw [umNuPIKp_apply, one_mul]
  ring

/-- For `α ≥ 0`, Nesterov's `νPI` proportional gain `umNuPIKp α β 1` is non-positive for all
`β : ℝ` (`eq:momentum_betas`). -/
theorem umNuPIKp_nesterov_nonpos {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    umNuPIKp α β 1 ≤ 0 := by
  rw [umNuPIKp_nesterov]
  have hnum : -(α * β ^ 2) ≤ 0 := neg_nonpos.mpr (mul_nonneg hα (sq_nonneg β))
  exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg (1 - β))

/-- Two-sequence lookahead pair `(θ_t, y_t)` for constant-momentum Nesterov's method:
`y_{t+1} = θ_t + α • e t`, `θ_{t+1} = y_{t+1} + β • (y_{t+1} - y_t)`, initialized at `(θ₀, θ₀)`. -/
def nesterovLookaheadPair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) : ℕ → E × E
  | 0 => (θ₀, θ₀)
  | t + 1 =>
      let p := nesterovLookaheadPair α β θ₀ e t
      let yNext := p.1 + α • e t
      (yNext + β • (yNext - p.2), yNext)

/-- Definitional unfolding of `nesterovLookaheadPair`. -/
theorem nesterovLookaheadPair_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) :
    nesterovLookaheadPair α β θ₀ e =
      Nat.rec (θ₀, θ₀) (fun t p ↦
        let yNext := p.1 + α • e t
        (yNext + β • (yNext - p.2), yNext)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
      change (let yNext := (nesterovLookaheadPair α β θ₀ e t).1 + α • e t;
        (yNext + β • (yNext - (nesterovLookaheadPair α β θ₀ e t).2), yNext)) = _
      rw [ih]

@[simp, grind =] theorem nesterovLookaheadPair_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) :
    nesterovLookaheadPair α β θ₀ e 0 = (θ₀, θ₀) := by rfl

@[simp, grind =] theorem nesterovLookaheadPair_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nesterovLookaheadPair α β θ₀ e (t + 1) =
      let p := nesterovLookaheadPair α β θ₀ e t
      let yNext := p.1 + α • e t
      (yNext + β • (yNext - p.2), yNext) := by rfl

/-- Primary sequence `θ_t` of constant-momentum Nesterov's lookahead form. -/
def nesterovLookaheadTheta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) : E :=
  (nesterovLookaheadPair α β θ₀ e t).1

/-- Lookahead sequence `y_t` of constant-momentum Nesterov's method. -/
def nesterovLookaheadY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) : E :=
  (nesterovLookaheadPair α β θ₀ e t).2

theorem nesterovLookaheadTheta_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) :
    nesterovLookaheadTheta α β θ₀ e = fun t ↦ (nesterovLookaheadPair α β θ₀ e t).1 := by rfl

theorem nesterovLookaheadY_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) :
    nesterovLookaheadY α β θ₀ e = fun t ↦ (nesterovLookaheadPair α β θ₀ e t).2 := by rfl

@[simp, grind =] theorem nesterovLookaheadTheta_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) :
    nesterovLookaheadTheta α β θ₀ e 0 = θ₀ := by rfl

@[simp, grind =] theorem nesterovLookaheadY_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) :
    nesterovLookaheadY α β θ₀ e 0 = θ₀ := by rfl

@[simp, grind =] theorem nesterovLookaheadY_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nesterovLookaheadY α β θ₀ e (t + 1) =
      nesterovLookaheadTheta α β θ₀ e t + α • e t := by rfl

@[simp, grind =] theorem nesterovLookaheadTheta_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nesterovLookaheadTheta α β θ₀ e (t + 1) =
      nesterovLookaheadY α β θ₀ e (t + 1) +
        β • (nesterovLookaheadY α β θ₀ e (t + 1) - nesterovLookaheadY α β θ₀ e t) := by rfl

/-- Equivalence between constant-momentum Nesterov lookahead and `UnifiedMomentum(α, β, 1)`. -/
theorem nesterovLookaheadTheta_eq_umTheta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nesterovLookaheadTheta α β θ₀ e t = umTheta α β 1 θ₀ 0 e t := by
  have hfun : nesterovLookaheadTheta α β θ₀ e = umTheta α β 1 θ₀ 0 e := by
    rw [eq_umTheta_zero_iff_recursive]
    refine ⟨nesterovLookaheadTheta_zero α β θ₀ e, ?_, fun k ↦ ?_⟩
    · simp only [nesterovLookaheadTheta_succ, nesterovLookaheadY_succ, nesterovLookaheadTheta_zero,
        nesterovLookaheadY_zero, add_sub_cancel_left, mul_one, ← mul_smul, add_assoc]
      rw [← add_smul]
      congr 2
      ring
    · rw [nesterovLookaheadTheta_succ, nesterovLookaheadY_succ, nesterovLookaheadY_succ,
        nesterovLookaheadTheta_succ]
      have hcomm : (α * β) • e (k + 1) = β • (α • e (k + 1)) := by rw [mul_comm, mul_smul]
      have hcomm' : (α * β) • e k = β • (α • e k) := by rw [mul_comm, mul_smul]
      simp only [mul_one, smul_add, smul_sub, hcomm, hcomm']
      abel
  exact congrFun hfun t

/-- Exact realization of constant-momentum Nesterov lookahead (`β ≠ 1`) as `νPI`. -/
theorem nesterovLookaheadTheta_eq_nupiTheta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) {β : ℝ} (hβ : β ≠ 1) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nesterovLookaheadTheta α β θ₀ e t =
      nupiTheta β (umNuPIKp α β 1) (umNuPIKi α β) θ₀ ((1 - β) • e 0) e t := by
  rw [nesterovLookaheadTheta_eq_umTheta, umTheta_eq_nupiTheta hβ]

/-! #### 5.3 Gradient Ascent, Traditional PI, and Optimistic Gradient -/

section NuPISpecializations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Gradient ascent specialization (`ν = 0, κp = 0, κi = α`):
`θ_{t+1} = θ_t + α • e t` for arbitrary `ξ₀`. -/
theorem nupiTheta_ga_succ (α : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta 0 0 α θ₀ ξ₀ e (t + 1) = nupiTheta 0 0 α θ₀ ξ₀ e t + α • e t := by
  cases t with
  | zero => simp
  | succ k => simp [Finset.sum_range_succ, smul_add, add_assoc]

/-- Closed-form gradient ascent trajectory (`ν = 0, κp = 0, κi = α`), independent of `ξ₀`. -/
theorem nupiTheta_ga_eq_add_sum (α : ℝ) (θ₀ ξ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta 0 0 α θ₀ ξ₀ e t = θ₀ + α • ∑ τ ∈ Finset.range t, e τ := by
  cases t with
  | zero => simp
  | succ k => simp

/-- When `ν = 0` and `ξ₀ = e 0`, `nupiXi` equals `e` at every step `t : ℕ`. -/
theorem nupiXi_zero_nu (e : ℕ → E) (t : ℕ) :
    nupiXi 0 (e 0) e t = e t := by
  cases t with
  | zero => rfl
  | succ k => simp

/-- Traditional PI (`ν = 0, ξ₀ = e 0`) first step: `θ_1 = θ₀ + (κi + κp) • e 0`. -/
theorem nupiTheta_pi_one (κp κi : ℝ) (θ₀ : E) (e : ℕ → E) :
    nupiTheta 0 κp κi θ₀ (e 0) e 1 = θ₀ + (κi + κp) • e 0 := by
  rw [nupiTheta_one, add_assoc, ← add_smul]

/-- Traditional PI (`ν = 0, ξ₀ = e 0`) / generalized Optimistic Gradient two-step recurrence:
`θ_{t+2} = θ_{t+1} + κi • e (t + 1) + κp • (e (t + 1) - e t)`. -/
theorem nupiTheta_pi_succ_succ (κp κi : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta 0 κp κi θ₀ (e 0) e (t + 2) =
      nupiTheta 0 κp κi θ₀ (e 0) e (t + 1) + κi • e (t + 1) + κp • (e (t + 1) - e t) := by
  rw [nupiTheta_succ_succ, sub_zero, mul_one, nupiXi_zero_nu]

/-- Generalized Optimistic Gradient (Mokhtari et al. 2020) recurrence from `ν = 0, ξ₀ = e 0`:
`θ_{t+2} = θ_{t+1} + (κi + κp) • e (t + 1) - κp • e t`. -/
theorem nupiTheta_generalizedOG_succ_succ (κp κi : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta 0 κp κi θ₀ (e 0) e (t + 2) =
      nupiTheta 0 κp κi θ₀ (e 0) e (t + 1) + (κi + κp) • e (t + 1) - κp • e t := by
  rw [nupiTheta_pi_succ_succ, add_smul, smul_sub]
  abel

/-- Standard Optimistic Gradient (`ν = 0, κp = κi = α, ξ₀ = e 0`) first step:
`θ_1 = θ₀ + (2 * α) • e 0`. -/
theorem nupiTheta_og_one (α : ℝ) (θ₀ : E) (e : ℕ → E) :
    nupiTheta 0 α α θ₀ (e 0) e 1 = θ₀ + (2 * α) • e 0 := by
  rw [nupiTheta_pi_one, two_mul]

/-- Standard Optimistic Gradient (`ν = 0, κp = κi = α, ξ₀ = e 0`) two-step recurrence:
`θ_{t+2} = θ_{t+1} + (2 * α) • e (t + 1) - α • e t`. -/
theorem nupiTheta_og_succ_succ (α : ℝ) (θ₀ : E) (e : ℕ → E) (t : ℕ) :
    nupiTheta 0 α α θ₀ (e 0) e (t + 2) =
      nupiTheta 0 α α θ₀ (e 0) e (t + 1) + (2 * α) • e (t + 1) - α • e t := by
  rw [nupiTheta_generalizedOG_succ_succ, two_mul]

end NuPISpecializations

section OptimisticGradientBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On the unconstrained domain `Set.univ`, `Optimization.optimisticGradStep` simplifies to
`zCurr + (2 * α) • (-F zCurr) - α • (-F zPrev)`. -/
theorem optimisticGradStep_univ (F : H → H) (α : ℝ) (zCurr zPrev : H) :
    Optimization.optimisticGradStep Set.univ Set.univ_nonempty
        (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ F α zCurr zPrev =
      zCurr + (2 * α) • (-F zCurr) - α • (-F zPrev) := by
  rw [Optimization.optimisticGradStep_apply,
    GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
  simp only [two_mul, add_smul, smul_sub, smul_neg]
  abel

/-- For all `t : ℕ`, unconstrained `Optimization.optimisticGradSeq` satisfies the two-step
Optimistic Gradient recurrence matching `nupiTheta 0 α α` (`nupiTheta_og_succ_succ`). -/
theorem optimisticGradSeq_univ_succ_succ (F : H → H) (α : ℝ) (z₀ : H) (t : ℕ) :
    let z := Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
      (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ F α z₀
    z (t + 2) = z (t + 1) + (2 * α) • (-F (z (t + 1))) - α • (-F (z t)) := by
  intro z
  dsimp only [z]
  rw [Optimization.optimisticGradSeq_succ_succ, optimisticGradStep_univ]

/-- Exact bridge between unconstrained `Optimization.optimisticGradSeq` and `nupiTheta 0 α α`
for all `t ≥ 1`. Shifting the `νPI` origin to `z₀ + α • F z₀` with `ξ₀ = -F z₀` matches
`optimisticGradSeq`'s single-step initialization `z₁ = z₀ - α • F z₀` at `t = 1` and its
two-step recurrence for all `t ≥ 2`. -/
theorem optimisticGradSeq_univ_eq_nupiTheta_of_pos (F : H → H) (α : ℝ) (z₀ : H)
    {t : ℕ} (ht : 1 ≤ t) :
    let z := Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
      (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ F α z₀
    z t = nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun k ↦ -F (z k)) t := by
  intro z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hz1 : z 1 = z₀ - α • F z₀ := by
    dsimp only [z]
    rw [Optimization.optimisticGradSeq_one, optimisticGradStep_univ, two_mul, add_smul, smul_neg]
    abel
  have hn1 : nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun k ↦ -F (z k)) 1 = z₀ - α • F z₀ := by
    rw [nupiTheta_one]
    simp only [smul_neg]
    change z₀ + α • F z₀ + -(α • F (z 0)) + -(α • F z₀) = z₀ - α • F z₀
    have hz0 : z 0 = z₀ := rfl
    rw [hz0]
    abel
  induction k using Nat.twoStepInduction with
  | zero => exact hz1.trans hn1.symm
  | one =>
      change z 2 = nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) 2
      have h1 : z 1 = nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) 1 :=
        hz1.trans hn1.symm
      have hz2 : z 2 = z 1 + (2 * α) • (-F (z 1)) - α • (-F (z 0)) :=
        optimisticGradSeq_univ_succ_succ F α z₀ 0
      have hz0 : z 0 = z₀ := rfl
      have hn2 :
          nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) 2 =
            nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) 1 +
              (2 * α) • (-F (z 1)) - α • (-F (z 0)) := by
        rw [← hz0]
        exact nupiTheta_og_succ_succ α (z₀ + α • F z₀) (fun m ↦ -F (z m)) 0
      rw [hz2, hn2, h1]
  | more k _ ih1 =>
      have hsucc := optimisticGradSeq_univ_succ_succ F α z₀ (k + 1)
      have hz0 : z 0 = z₀ := rfl
      have hn : nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) (k + 3) =
          nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) (k + 2) +
            (2 * α) • (-F (z (k + 2))) - α • (-F (z (k + 1))) := by
        rw [← hz0]
        exact nupiTheta_og_succ_succ α (z₀ + α • F z₀) (fun m ↦ -F (z m)) (k + 1)
      change z (k + 3) = z (k + 2) + (2 * α) • (-F (z (k + 2))) - α • (-F (z (k + 1))) at hsucc
      change z (k + 3) = nupiTheta 0 α α (z₀ + α • F z₀) (-F z₀) (fun m ↦ -F (z m)) (k + 3)
      rw [hsucc, hn, ih1 (Nat.succ_pos (k + 1))]

/-- For `t ≤ 1` (`t = 0` or `t = 1`), unconstrained `Optimization.optimisticGradSeq` coincides
with `nupiTheta 0 α α z₀ 0 (fun k ↦ -F (z k)) t`. -/
theorem optimisticGradSeq_univ_eq_nupiTheta_zero_le_one (F : H → H) (α : ℝ) (z₀ : H)
    {t : ℕ} (ht : t ≤ 1) :
    let z := Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
      (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ F α z₀
    z t = nupiTheta 0 α α z₀ 0 (fun k ↦ -F (z k)) t := by
  intro z
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · simp [z]
  · dsimp only [z]
    rw [Optimization.optimisticGradSeq_one, optimisticGradStep_univ, nupiTheta_one, smul_zero,
      add_zero, two_mul, add_smul, smul_neg]
    have hz0 : Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
        (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ F α z₀ 0 = z₀ := rfl
    rw [hz0, smul_neg]
    abel

/-- At a zero `F z₀ = 0`, unconstrained `Optimization.optimisticGradSeq` equals
`nupiTheta 0 α α z₀ 0 (fun k ↦ -F (z k)) t` for all `t : ℕ`. -/
theorem optimisticGradSeq_univ_eq_nupiTheta_of_map_zero (F : H → H) (α : ℝ)
    {z₀ : H} (hz₀ : F z₀ = 0) (t : ℕ) :
    let z := Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
      (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ F α z₀
    z t = nupiTheta 0 α α z₀ 0 (fun k ↦ -F (z k)) t := by
  intro z
  cases t with
  | zero => simp [z]
  | succ k =>
      have hpos := optimisticGradSeq_univ_eq_nupiTheta_of_pos F α z₀ (Nat.succ_pos k)
      change z (k + 1) = _ at hpos
      rw [hpos, hz₀, smul_zero, add_zero, neg_zero]

end OptimisticGradientBridge

end MethodEquivalences

/-! ### 6. Strict Generality and `EuclideanSpace ℝ (Fin 2)` Witness -/

section GeneralityAndWitness

/-- Any `νPI` configuration with `ν = 0` and `κp ≠ 0` lies strictly outside the
`UnifiedMomentum` surface `(β, umNuPIKp α β γ, umNuPIKi α β)` (`fig:nupi_sheet`). -/
theorem nupi_strictly_more_general_than_um {ν κp : ℝ} (hν : ν = 0) (hκp : κp ≠ 0) (κi : ℝ) :
    ¬ ∃ α β γ : ℝ, ν = β ∧ κp = umNuPIKp α β γ ∧ κi = umNuPIKi α β := by
  rintro ⟨α, β, γ, hβ, hkp, _⟩
  have hβ0 : β = 0 := by linarith
  subst hβ0
  rw [umNuPIKp_apply, mul_zero, neg_zero, zero_div, zero_mul] at hkp
  exact hκp hkp

/-- Concrete strict generality (`fig:nupi_sheet`): `(ν, κp, κi) = (0, 1, 1)` does not lie in the
Polyak surface `(β, umNuPIKp α β 0, umNuPIKi α β)`. -/
theorem nupi_unit_not_in_polyak_image :
    ¬ ∃ α β : ℝ, β ≠ 1 ∧ (0 : ℝ) = β ∧ (1 : ℝ) = umNuPIKp α β 0 ∧ (1 : ℝ) = umNuPIKi α β := by
  rintro ⟨α, β, _, hβ, hkp, hki⟩
  exact nupi_strictly_more_general_than_um rfl one_ne_zero 1 ⟨α, β, 0, hβ, hkp, hki⟩

/-- No Nesterov configuration (`γ = 1, α ≥ 0`) can realize `κp > 0` (`eq:momentum_betas`). -/
theorem nupi_pos_kp_not_in_nesterov_image {κp : ℝ} (hκp : 0 < κp) :
    ¬ ∃ α β : ℝ, 0 ≤ α ∧ κp = umNuPIKp α β 1 := by
  rintro ⟨α, β, hα, rfl⟩
  linarith [umNuPIKp_nesterov_nonpos hα β]

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def witnessQuadCMP : ConstrainedOptProblem R2 (Fin 1) (Fin 1) where
  obj x := ‖x‖ ^ 2
  ineqCon x _ := 2 - x 0
  eqCon x _ := x 0 + x 1 - 3

private lemma witness_quad_obj_eq (x : R2) : witnessQuadCMP.obj x = x 0 ^ 2 + x 1 ^ 2 := by
  change ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma witness_quad_gradient_obj (x : R2) : ∇ witnessQuadCMP.obj x = (2 : ℝ) • x := by
  have hfun : witnessQuadCMP.obj = fun y : R2 ↦ ‖y - 0‖ ^ 2 := by
    ext y; simp [witnessQuadCMP]
  rw [hfun, TauCeti.gradient_norm_sq_sub (0 : R2) x, sub_zero]

private lemma witness_quad_gradient_ineq (x : R2) :
    ∇ (fun y : R2 ↦ witnessQuadCMP.ineqCon y 0) x = -WithLp.toLp 2 ![1, 0] := by
  have hfd0 := ((hasFDerivAt_const (2 : ℝ) x).sub
    (InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![1, 0])).hasFDerivAt)
  have hfd : HasFDerivAt (fun y : R2 ↦ witnessQuadCMP.ineqCon y 0)
      (InnerProductSpace.toDual ℝ R2 (-WithLp.toLp 2 ![1, 0])) x := by
    refine (hfd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [witnessQuadCMP, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · ext v; simp [map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma witness_quad_gradient_eq (x : R2) :
    ∇ (fun y : R2 ↦ witnessQuadCMP.eqCon y 0) x = WithLp.toLp 2 ![1, 1] := by
  have hdual : (fun y : R2 ↦ y 0 + y 1 - 3) =
      fun y ↦ (InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![1, 1])) y - 3 := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hgrad : HasGradientAt (fun y : R2 ↦ y 0 + y 1 - 3) (WithLp.toLp 2 ![1, 1]) x := by
    rw [hdual, hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![1, 1])).hasFDerivAt.sub_const 3
  exact hgrad.gradient

private lemma witness_quad_obj_differentiableAt (x : R2) :
    DifferentiableAt ℝ witnessQuadCMP.obj x := by
  have hfun : witnessQuadCMP.obj = fun y : R2 ↦ y 0 ^ 2 + y 1 ^ 2 := funext witness_quad_obj_eq
  rw [hfun]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.pow 2)

private lemma witness_quad_gradient_lagrangianSplit (x : R2) (lam mu : Fin 1 → ℝ) :
    ∇ (fun y : R2 ↦ witnessQuadCMP.lagrangianSplit y lam mu) x =
      (2 : ℝ) • x + lam 0 • (-WithLp.toLp 2 ![1, 0]) + mu 0 • WithLp.toLp 2 ![1, 1] := by
  have hf : DifferentiableAt ℝ witnessQuadCMP.obj x := witness_quad_obj_differentiableAt x
  have hg : ∀ j, DifferentiableAt ℝ (fun y ↦ witnessQuadCMP.ineqCon y j) x := fun j ↦ by
    fin_cases j
    exact (differentiableAt_const _).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hh : ∀ i, DifferentiableAt ℝ (fun y ↦ witnessQuadCMP.eqCon y i) x := fun i ↦ by
    fin_cases i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).sub (differentiableAt_const _)
  rw [witnessQuadCMP.gradient_lagrangianSplit lam mu hf hg hh, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton, witness_quad_gradient_obj,
    witness_quad_gradient_ineq, witness_quad_gradient_eq]

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`:
1. Explicit equivalence between `heavyBallIter`, `umTheta`, and `nupiTheta` for `g x = 2 • x`,
   `α = 1 / 4`, `β = -1 / 3` (`κp = 3 / 64 > 0`, `κi = 3 / 16`), with non-zero iterate
   `x₂ = (5 / 12, 5 / 6)`.
2. Explicit equivalence between `optimisticGradSeq` on `Set.univ` and `nupiTheta` (`α = 1 / 8`),
   with `z₂ = (5 / 8, 5 / 4)` and strict separation from unshifted `ξ₀ = 0` at `t = 2`.
3. Non-trivial two-step closed-loop `nupiPlantGDSeq` trajectory on the quadratic program
   `min ‖x‖^2` s.t. `2 - x 0 ≤ 0, x 0 + x 1 - 3 = 0` with `(ν, κp, κi) = (0, 1, 1)` (outside
   the Polyak surface), yielding `x₂ = (7, 4)`, `λ₂ 0 = 6 > 0`, `μ₂ 0 = -8`, plus exact match
   with `altGDASeq` at `(0, 0, 1)`. -/
theorem nupi_momentum_plant_witness_fin2 :
    ∃ (P : ConstrainedOptProblem (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1)),
      (∀ x, P.obj x = ‖x‖ ^ 2) ∧
      (∀ x j, P.ineqCon x j = 2 - x 0) ∧
      (∀ x i, P.eqCon x i = x 0 + x 1 - 3) ∧
      let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
      let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
      let eHB : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun k ↦ -g (Optimization.heavyBallIter g (1 / 4) (-1 / 3) θ₀ θ₀ k)
      let zOG := Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
        (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ g (1 / 8) θ₀
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
      let seqNuPI := P.nupiPlantGDSeq (1 / 2) 0 1 1 x₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 0
      let seqGA := P.nupiPlantGDSeq (1 / 2) 0 0 1 x₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 0
      Optimization.heavyBallIter g (1 / 4) (-1 / 3) θ₀ θ₀ 2 =
          umTheta (1 / 4) (-1 / 3) 0 θ₀ 0 eHB 2 ∧
        umTheta (1 / 4) (-1 / 3) 0 θ₀ 0 eHB 2 =
          nupiTheta (-1 / 3) (3 / 64) (3 / 16) θ₀ ((4 / 3 : ℝ) • (-g θ₀)) eHB 2 ∧
        Optimization.heavyBallIter g (1 / 4) (-1 / 3) θ₀ θ₀ 2 =
          WithLp.toLp 2 ![5 / 12, 5 / 6] ∧
        zOG 2 = nupiTheta 0 (1 / 8) (1 / 8) (θ₀ + (1 / 8 : ℝ) • g θ₀) (-g θ₀)
          (fun k ↦ -g (zOG k)) 2 ∧
        zOG 2 = WithLp.toLp 2 ![5 / 8, 5 / 4] ∧
        zOG 2 ≠ nupiTheta 0 (1 / 8) (1 / 8) θ₀ 0 (fun k ↦ -g (zOG k)) 2 ∧
        (seqNuPI 2).1.1 = WithLp.toLp 2 ![7, 4] ∧
        0 < (seqNuPI 2).1.2.1 0 ∧ (seqNuPI 2).1.2.1 0 = 6 ∧ (seqNuPI 2).1.2.2 0 = -8 ∧
        (seqGA 1).1.1 = (P.altGDASeq (1 / 2) 1 x₀ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) 1).1 := by
  refine ⟨witnessQuadCMP, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  dsimp only
  set g : R2 → R2 := fun x ↦ (2 : ℝ) • x
  set θ₀ : R2 := WithLp.toLp 2 ![1, 2]
  set zOG := Optimization.optimisticGradSeq Set.univ Set.univ_nonempty
    (completeSpace_iff_isComplete_univ.mp inferInstance) convex_univ g (1 / 8) θ₀
  set x₀ : R2 := WithLp.toLp 2 ![3, 1]
  set seqNuPI := witnessQuadCMP.nupiPlantGDSeq (1 / 2) 0 1 1 x₀ (fun _ ↦ 0) (fun _ ↦ 1) 0 0
  have hβ : (-1 / 3 : ℝ) ≠ 1 := by norm_num
  have hkp : umNuPIKp (1 / 4) (-1 / 3) 0 = 3 / 64 := by rw [umNuPIKp_polyak]; norm_num
  have hki : umNuPIKi (1 / 4) (-1 / 3) = 3 / 16 := by rw [umNuPIKi_apply]; norm_num
  have h1b : (1 - (-1 / 3 : ℝ)) = 4 / 3 := by norm_num
  have hhb_um := heavyBallIter_eq_umTheta_zero g (1 / 4) (-1 / 3) θ₀ 2
  have hhb_nupi := heavyBallIter_eq_nupiTheta g (1 / 4) hβ θ₀ 2
  rw [hkp, hki, h1b] at hhb_nupi
  have hhb_val : Optimization.heavyBallIter g (1 / 4) (-1 / 3) θ₀ θ₀ 2 =
      WithLp.toLp 2 ![5 / 12, 5 / 6] := by
    rw [Optimization.heavyBallIter_succ_succ, Optimization.heavyBallIter_one,
      Optimization.heavyBallIter_zero, sub_self, smul_zero, add_zero]
    ext r
    fin_cases r <;> simp [g, θ₀] <;> norm_num
  have hog_eq := optimisticGradSeq_univ_eq_nupiTheta_of_pos g (1 / 8) θ₀ (t := 2) (by decide)
  have hog1 : zOG 1 = WithLp.toLp 2 ![3 / 4, 3 / 2] := by
    dsimp only [zOG]
    rw [Optimization.optimisticGradSeq_one, optimisticGradStep_univ]
    ext r
    fin_cases r <;> simp [g, θ₀] <;> norm_num
  have hog2 : zOG 2 = WithLp.toLp 2 ![5 / 8, 5 / 4] := by
    have hs := optimisticGradSeq_univ_succ_succ g (1 / 8) θ₀ 0
    change zOG 2 = zOG 1 + (2 * (1 / 8 : ℝ)) • (-g (zOG 1)) - (1 / 8 : ℝ) • (-g (zOG 0)) at hs
    have hz0 : zOG 0 = θ₀ := rfl
    rw [hs, hog1, hz0]
    ext r
    fin_cases r <;> simp [g, θ₀] <;> norm_num
  have hog_sep : zOG 2 ≠ nupiTheta 0 (1 / 8) (1 / 8) θ₀ 0 (fun k ↦ -g (zOG k)) 2 := by
    intro heq
    have h0 := congr_arg (fun v : R2 ↦ v 0) heq
    have hz0 : zOG 0 = θ₀ := rfl
    rw [hog2] at h0
    simp only [nupiTheta_succ, nupiXi_succ, nupiXi_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hz0, hog1] at h0
    simp only [g, θ₀, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h0
    norm_num at h0
  have hseq1_lam : (seqNuPI 1).1.2.1 = fun _ ↦ 0 := by
    ext j; fin_cases j; simp [seqNuPI, witnessQuadCMP, x₀]; norm_num
  have hseq1_mu : (seqNuPI 1).1.2.2 = fun _ ↦ 2 := by
    ext i; fin_cases i; simp [seqNuPI, witnessQuadCMP, x₀]; norm_num
  have hseq1_x : (seqNuPI 1).1.1 = WithLp.toLp 2 ![-1, -1] := by
    have hstep1 : (seqNuPI 1).1.1 = x₀ - (1 / 2 : ℝ) •
        ∇ (fun y ↦ witnessQuadCMP.lagrangianSplit y (seqNuPI 1).1.2.1 (seqNuPI 1).1.2.2) x₀ := by
      rfl
    rw [hstep1, hseq1_lam, hseq1_mu, witness_quad_gradient_lagrangianSplit]
    ext r
    fin_cases r <;> simp [x₀]
  have hseq2_lam : (seqNuPI 2).1.2.1 = fun _ ↦ 6 := by
    ext j; fin_cases j
    change (seqNuPI 2).1.2.1 0 = 6
    dsimp only [seqNuPI]
    rw [ConstrainedOptProblem.nupiPlantGDSeq_apply, ConstrainedOptProblem.nupiPlantSeq_succ,
      ConstrainedOptProblem.nupiPlantStep_succ]
    change projNonneg (fun j ↦ (seqNuPI 1).1.2.1 j +
      1 * (witnessQuadCMP.ineqCon (seqNuPI 1).1.1 j - 0) +
      1 * ((0 * (seqNuPI 1).2.1 j +
        (1 - 0) * (witnessQuadCMP.ineqCon (seqNuPI 1).1.1 j - 0)) - (seqNuPI 1).2.1 j)) 0 = 6
    have hxi : (seqNuPI 1).2.1 = 0 := by rfl
    rw [hseq1_lam, hseq1_x, hxi]
    simp [witnessQuadCMP]; norm_num
  have hseq2_mu : (seqNuPI 2).1.2.2 = fun _ ↦ -8 := by
    ext i; fin_cases i
    change (seqNuPI 2).1.2.2 0 = -8
    dsimp only [seqNuPI]
    rw [ConstrainedOptProblem.nupiPlantGDSeq_apply, ConstrainedOptProblem.nupiPlantSeq_succ,
      ConstrainedOptProblem.nupiPlantStep_succ]
    change (seqNuPI 1).1.2.2 0 + 1 * (witnessQuadCMP.eqCon (seqNuPI 1).1.1 0 - 0) +
      1 * ((0 * (seqNuPI 1).2.2 0 +
        (1 - 0) * (witnessQuadCMP.eqCon (seqNuPI 1).1.1 0 - 0)) - (seqNuPI 1).2.2 0) = -8
    have hxi : (seqNuPI 1).2.2 = 0 := by rfl
    rw [hseq1_mu, hseq1_x, hxi]
    simp [witnessQuadCMP]; norm_num
  have hseq2_x : (seqNuPI 2).1.1 = WithLp.toLp 2 ![7, 4] := by
    have hstep : (seqNuPI 2).1.1 = (seqNuPI 1).1.1 - (1 / 2 : ℝ) •
        ∇ (fun y ↦ witnessQuadCMP.lagrangianSplit y (seqNuPI 2).1.2.1 (seqNuPI 2).1.2.2)
          (seqNuPI 1).1.1 := by
      rfl
    rw [hstep, hseq1_x, hseq2_lam, hseq2_mu, witness_quad_gradient_lagrangianSplit]
    ext r
    fin_cases r <;> simp <;> norm_num
  have hga := (witnessQuadCMP.nupiPlantGDSeq_eq_altGDASeq (1 / 2) 1 x₀
    (fun _ ↦ 0) (fun _ ↦ 1) 0 0 1).1
  refine ⟨hhb_um, hhb_um.symm.trans hhb_nupi, hhb_val, hog_eq, hog2, hog_sep, hseq2_x, ?_, ?_, ?_,
    hga⟩
  · rw [hseq2_lam]; norm_num
  · rw [hseq2_lam]
  · rw [hseq2_mu]

end GeneralityAndWitness

end Papers.arxiv_2406_04558
