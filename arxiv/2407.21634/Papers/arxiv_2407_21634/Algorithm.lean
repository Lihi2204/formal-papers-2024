module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Brilli, Ana L. Custódio, Giampaolo
   Liuzzi, Everton J. Silva, "Nonlinear Derivative-free Constrained Optimization with a
   Penalty-Interior Point Method and Direct Search", arXiv:2407.21634,
   https://arxiv.org/abs/2407.21634. Original paper copyright (c) 2024-2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21634.Problem

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# LOG-DS Algorithm and Penalty-Barrier Convergence

Formalizes the LOG-DS algorithmic specification, configuration parameters, iteration index sets
(`Ks`, `Ku`, `Krho`), step invariants, sequence existence, and penalty-barrier convergence theorem
for `arXiv:2407.21634` under standard Lean axioms.

## Main declarations

- **Minimum interior constraint gap**: `ProblemP.gMin`, `ProblemP.gMin_def`,
  `ProblemP.gMin_nonneg`, `ProblemP.exists_eq_gMin`, `ProblemP.gMin_pos_of_mem_strictOmegaInt`.
- **Algorithm configuration & sequence specification**: `LOGDSConfig`, `IsSuccessfulStep`,
  `IsUnsuccessfulStep`, `IsLOGDSSeq`, `exists_isLOGDSSeq`.
- **Iteration index sets & invariants**: `Ks`, `Ku`, `Krho`, `IsLOGDSSeq.αSeq_pos`,
  `IsLOGDSSeq.ρSeq_pos`, `IsLOGDSSeq.ρSeq_antitone`, `IsLOGDSSeq.xSeq_mem_polyhedron`,
  `IsLOGDSSeq.xSeq_mem_strictOmegaInt`, `IsLOGDSSeq.meritFunction_xSeq_lt_top`,
  `IsLOGDSSeq.Krho_subset_Ku`, `IsLOGDSSeq.successful_iff_mem_Ks`,
  `IsLOGDSSeq.unsuccessful_of_mem_Ku`, `IsLOGDSSeq.mem_Krho_iff`,
  `IsLOGDSSeq.ρSeq_succ_eq_of_mem_Krho`, `IsLOGDSSeq.ρSeq_succ_eq_of_not_mem_Krho`.
- **Penalty-barrier convergence**: `convergence_eps_of_continuous`, `theorem_convergence_eps`,
  `tendsto_subseq_of_subset_Krho`.

## Source correspondence

Anchored to `Brilli_Custodio_Liuzzi_Silva_2025.tex`:
- Section 2.1 (`LOG-DS`, Steps 1–3): `ProblemP.gMin`, `LOGDSConfig`, `IsSuccessfulStep`,
  `IsUnsuccessfulStep`, `IsLOGDSSeq`, `Ks`, `Ku`.
- Section 2.3 (Definition of `K_\rho`, penalty-update criterion, Theorem 2.7):
  `Krho`, `IsLOGDSSeq.Krho_subset_Ku`, `IsLOGDSSeq.mem_Krho_iff`, `theorem_convergence_eps`,
  `tendsto_subseq_of_subset_Krho`.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2407_21634

/-! ### 1. Minimum Interior Constraint Magnitude -/

namespace ProblemP

section GMin

variable {n m p q : ℕ}

/-- Minimum absolute value `min_{l ∈ Gint x₀} |ineq l x|` among interior barrier constraints,
defaulting to `0` when `P.Gint x₀` is empty. -/
def gMin (P : ProblemP n m p q) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (P.Gint x₀).Nonempty then (P.Gint x₀).inf' h (fun l ↦ |P.ineq l x|) else 0

/-- Definitional unfolding of `ProblemP.gMin`. -/
theorem gMin_def (P : ProblemP n m p q) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    P.gMin x₀ x =
      if h : (P.Gint x₀).Nonempty then (P.Gint x₀).inf' h (fun l ↦ |P.ineq l x|) else 0 :=
  rfl

/-- Evaluation of `ProblemP.gMin` when `P.Gint x₀` is nonempty. -/
theorem gMin_of_nonempty (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : (P.Gint x₀).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    P.gMin x₀ x = (P.Gint x₀).inf' h (fun l ↦ |P.ineq l x|) :=
  dite_eq_left h

/-- `ProblemP.gMin` is always nonnegative. -/
theorem gMin_nonneg (P : ProblemP n m p q) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.gMin x₀ x := by
  unfold gMin
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    exact fun l _ ↦ abs_nonneg _
  · exact le_rfl

/-- `ProblemP.gMin` is bounded above by `|P.ineq l x|` for every `l ∈ P.Gint x₀`. -/
theorem gMin_le_abs (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) {l : Fin m} (hl : l ∈ P.Gint x₀) :
    P.gMin x₀ x ≤ |P.ineq l x| := by
  rw [gMin_of_nonempty P ⟨l, hl⟩]
  exact Finset.inf'_le (fun l ↦ |P.ineq l x|) hl

/-- Lower-bound characterization for `ProblemP.gMin` when `P.Gint x₀` is nonempty. -/
theorem le_gMin_iff (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : (P.Gint x₀).Nonempty) (x : EuclideanSpace ℝ (Fin n)) {c : ℝ} :
    c ≤ P.gMin x₀ x ↔ ∀ l ∈ P.Gint x₀, c ≤ |P.ineq l x| := by
  rw [gMin_of_nonempty P h, Finset.le_inf'_iff]

/-- When `P.Gint x₀` is nonempty, the minimum `P.gMin x₀ x` is attained by some
`l ∈ P.Gint x₀`. -/
theorem exists_eq_gMin (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : (P.Gint x₀).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ l ∈ P.Gint x₀, |P.ineq l x| = P.gMin x₀ x := by
  rw [gMin_of_nonempty P h]
  obtain ⟨l, hl, hEq⟩ := Finset.exists_mem_eq_inf' h (fun l ↦ |P.ineq l x|)
  exact ⟨l, hl, hEq.symm⟩

/-- On `P.strictOmegaInt x₀`, when `P.Gint x₀` is nonempty, `P.gMin x₀ x` is strictly positive. -/
theorem gMin_pos_of_mem_strictOmegaInt (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : (P.Gint x₀).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.strictOmegaInt x₀) :
    0 < P.gMin x₀ x := by
  rw [P.gMin_of_nonempty h, Finset.lt_inf'_iff]
  intro l hl
  exact abs_pos.2 (hx l hl).ne

end GMin

end ProblemP

/-! ### 2. LOG-DS Configuration, Step Specification, and Index Sets -/

section AlgorithmDef

variable {n m p q : ℕ}

/-- Input configuration data and standing parameter hypotheses for Algorithm LOG-DS on
problem `P`. -/
@[ext]
structure LOGDSConfig (P : ProblemP n m p q) where
  /-- Initial point `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Sequence of poll-direction sets `D_k`. -/
  D : ℕ → Finset (EuclideanSpace ℝ (Fin n))
  /-- Sufficient-decrease forcing function `ξ`. -/
  ξ : ℝ → ℝ
  /-- Initial step-size `α₀`. -/
  α₀ : ℝ
  /-- Initial penalty-barrier parameter `ρ₀`. -/
  ρ₀ : ℝ
  /-- Exterior penalty smoothing exponent `ν`. -/
  ν : ℝ
  /-- Step-size contraction factor `θ_α`. -/
  θα : ℝ
  /-- Penalty-barrier contraction factor `θ_ρ`. -/
  θρ : ℝ
  /-- Step-size expansion factor `φ`. -/
  φ : ℝ
  /-- Penalty-barrier update threshold exponent `β`. -/
  β : ℝ
  /-- The initial point lies in the linear polyhedron `P.polyhedron`. -/
  hx₀_poly : x₀ ∈ P.polyhedron
  /-- At least one nonlinear inequality constraint is strictly satisfied at `x₀`. -/
  hGint_ne : (P.Gint x₀).Nonempty
  /-- `ξ` is a forcing function in the sense of `IsForcingFunction`. -/
  hξ : IsForcingFunction ξ
  /-- Positivity of the initial step-size `α₀`. -/
  hα₀ : 0 < α₀
  /-- Positivity of the initial penalty-barrier parameter `ρ₀`. -/
  hρ₀ : 0 < ρ₀
  /-- Smoothing exponent `ν ∈ (1, 2]`. -/
  hν : ν ∈ Set.Ioc 1 2
  /-- Step-size contraction parameter `θ_α ∈ (0, 1)`. -/
  hθα : θα ∈ Set.Ioo 0 1
  /-- Penalty-barrier contraction parameter `θ_ρ ∈ (0, 1)`. -/
  hθρ : θρ ∈ Set.Ioo 0 1
  /-- Step-size expansion parameter `φ ≥ 1`. -/
  hφ : 1 ≤ φ
  /-- Penalty-barrier update exponent `β > 1`. -/
  hβ : 1 < β

namespace LOGDSConfig

/-- The initial point `cfg.x₀` automatically belongs to `P.strictOmegaInt cfg.x₀`. -/
theorem hx₀_strictOmegaInt {P : ProblemP n m p q} (cfg : LOGDSConfig P) :
    cfg.x₀ ∈ P.strictOmegaInt cfg.x₀ :=
  P.self_mem_strictOmegaInt cfg.x₀

/-- Positivity of the step-size contraction factor `cfg.θα`. -/
theorem hθα_pos {P : ProblemP n m p q} (cfg : LOGDSConfig P) : 0 < cfg.θα := cfg.hθα.1

/-- Strict upper bound `cfg.θα < 1`. -/
theorem hθα_lt_one {P : ProblemP n m p q} (cfg : LOGDSConfig P) : cfg.θα < 1 := cfg.hθα.2

/-- Positivity of the penalty-barrier contraction factor `cfg.θρ`. -/
theorem hθρ_pos {P : ProblemP n m p q} (cfg : LOGDSConfig P) : 0 < cfg.θρ := cfg.hθρ.1

/-- Strict upper bound `cfg.θρ < 1`. -/
theorem hθρ_lt_one {P : ProblemP n m p q} (cfg : LOGDSConfig P) : cfg.θρ < 1 := cfg.hθρ.2

/-- Strict lower bound `1 < cfg.ν`. -/
theorem hν_gt_one {P : ProblemP n m p q} (cfg : LOGDSConfig P) : 1 < cfg.ν := cfg.hν.1

/-- Positivity of the smoothing exponent `cfg.ν`. -/
theorem hν_pos {P : ProblemP n m p q} (cfg : LOGDSConfig P) : 0 < cfg.ν :=
  lt_trans zero_lt_one cfg.hν.1

/-- Positivity of the step-size expansion factor `cfg.φ`. -/
theorem hφ_pos {P : ProblemP n m p q} (cfg : LOGDSConfig P) : 0 < cfg.φ :=
  lt_of_lt_of_le zero_lt_one cfg.hφ

/-- Positivity of the penalty-barrier update exponent `cfg.β`. -/
theorem hβ_pos {P : ProblemP n m p q} (cfg : LOGDSConfig P) : 0 < cfg.β :=
  lt_trans zero_lt_one cfg.hβ

end LOGDSConfig

/-- Condition for iteration `k` of LOG-DS to be a successful step (Step 1 or Step 2). -/
def IsSuccessfulStep {P : ProblemP n m p q} (cfg : LOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) : Prop :=
  xSeq (k + 1) ∈ P.polyhedron ∧
    P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq (k + 1)) ≤
      P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) ∧
    αSeq (k + 1) = cfg.φ * αSeq k ∧
    ρSeq (k + 1) = ρSeq k

/-- Definitional unfolding of `IsSuccessfulStep`. -/
theorem isSuccessfulStep_def {P : ProblemP n m p q} (cfg : LOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) :
    IsSuccessfulStep cfg xSeq αSeq ρSeq k =
      (xSeq (k + 1) ∈ P.polyhedron ∧
        P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq (k + 1)) ≤
          P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) ∧
        αSeq (k + 1) = cfg.φ * αSeq k ∧
        ρSeq (k + 1) = ρSeq k) :=
  rfl

/-- Condition for iteration `k` of LOG-DS to be an unsuccessful step (Step 2 fails, followed by
the Step 3 penalty-barrier update). -/
def IsUnsuccessfulStep {P : ProblemP n m p q} (cfg : LOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) : Prop :=
  xSeq (k + 1) = xSeq k ∧
    (∀ d ∈ cfg.D k, xSeq k + αSeq k • d ∈ P.polyhedron →
      P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) <
        P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k + αSeq k • d)) ∧
    αSeq (k + 1) = cfg.θα * αSeq k ∧
    ρSeq (k + 1) =
      if αSeq (k + 1) ≤ min ((ρSeq k) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq k)) ^ 2) then
        cfg.θρ * ρSeq k
      else ρSeq k

/-- Definitional unfolding of `IsUnsuccessfulStep`. -/
theorem isUnsuccessfulStep_def {P : ProblemP n m p q} (cfg : LOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) :
    IsUnsuccessfulStep cfg xSeq αSeq ρSeq k =
      (xSeq (k + 1) = xSeq k ∧
        (∀ d ∈ cfg.D k, xSeq k + αSeq k • d ∈ P.polyhedron →
          P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) <
            P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k + αSeq k • d)) ∧
        αSeq (k + 1) = cfg.θα * αSeq k ∧
        ρSeq (k + 1) =
          if αSeq (k + 1) ≤ min ((ρSeq k) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq k)) ^ 2) then
            cfg.θρ * ρSeq k
          else ρSeq k) :=
  rfl

/-- Predicate stating that `(xSeq, αSeq, ρSeq)` is generated by Algorithm LOG-DS from
configuration `cfg`. -/
def IsLOGDSSeq (P : ProblemP n m p q) (cfg : LOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) : Prop :=
  (xSeq 0 = cfg.x₀ ∧ αSeq 0 = cfg.α₀ ∧ ρSeq 0 = cfg.ρ₀) ∧
    ∀ k : ℕ, IsSuccessfulStep cfg xSeq αSeq ρSeq k ∨ IsUnsuccessfulStep cfg xSeq αSeq ρSeq k

/-- Definitional unfolding of `IsLOGDSSeq`. -/
theorem isLOGDSSeq_def (P : ProblemP n m p q) (cfg : LOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) :
    IsLOGDSSeq P cfg xSeq αSeq ρSeq =
      ((xSeq 0 = cfg.x₀ ∧ αSeq 0 = cfg.α₀ ∧ ρSeq 0 = cfg.ρ₀) ∧
        ∀ k : ℕ, IsSuccessfulStep cfg xSeq αSeq ρSeq k ∨
          IsUnsuccessfulStep cfg xSeq αSeq ρSeq k) :=
  rfl

/-- Non-vacuity witness: every valid configuration `cfg : LOGDSConfig P` admits at least one
LOG-DS trajectory `(xSeq, αSeq, ρSeq)`. -/
theorem exists_isLOGDSSeq (P : ProblemP n m p q) (cfg : LOGDSConfig P) :
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ),
      IsLOGDSSeq P cfg xSeq αSeq ρSeq := by
  classical
  let stepFn : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ × ℝ := fun k s ↦
    let x := s.1
    let α := s.2.1
    let ρ := s.2.2
    if h : ∃ d ∈ cfg.D k, x + α • d ∈ P.polyhedron ∧
        P.meritFunction cfg.x₀ ρ cfg.ν (x + α • d) ≤
          P.meritFunction cfg.x₀ ρ cfg.ν x - (cfg.ξ α : EReal) then
      let d := h.choose
      (x + α • d, cfg.φ * α, ρ)
    else
      let α' := cfg.θα * α
      let ρ' :=
        if α' ≤ min (ρ ^ cfg.β) ((P.gMin cfg.x₀ x) ^ 2) then cfg.θρ * ρ else ρ
      (x, α', ρ')
  let stateSeq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ :=
    Nat.rec (cfg.x₀, cfg.α₀, cfg.ρ₀) fun k s ↦ stepFn k s
  refine ⟨fun k ↦ (stateSeq k).1, fun k ↦ (stateSeq k).2.1, fun k ↦ (stateSeq k).2.2,
    ⟨rfl, rfl, rfl⟩, fun k ↦ ?_⟩
  change IsSuccessfulStep cfg (fun i ↦ (stateSeq i).1) (fun i ↦ (stateSeq i).2.1)
      (fun i ↦ (stateSeq i).2.2) k ∨
    IsUnsuccessfulStep cfg (fun i ↦ (stateSeq i).1) (fun i ↦ (stateSeq i).2.1)
      (fun i ↦ (stateSeq i).2.2) k
  have hrec : stateSeq (k + 1) = stepFn k (stateSeq k) := rfl
  dsimp only [stepFn] at hrec
  by_cases h : ∃ d ∈ cfg.D k, (stateSeq k).1 + (stateSeq k).2.1 • d ∈ P.polyhedron ∧
      P.meritFunction cfg.x₀ (stateSeq k).2.2 cfg.ν ((stateSeq k).1 + (stateSeq k).2.1 • d) ≤
        P.meritFunction cfg.x₀ (stateSeq k).2.2 cfg.ν (stateSeq k).1 -
          (cfg.ξ (stateSeq k).2.1 : EReal)
  · rw [dite_eq_left h] at hrec
    left
    obtain ⟨_, hpoly, hdec⟩ := h.choose_spec
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp; rw [hrec]; exact hpoly
    · dsimp; rw [hrec]; exact hdec
    · dsimp; rw [hrec]
    · dsimp; rw [hrec]
  · rw [dite_eq_right h] at hrec
    right
    push Not at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp; rw [hrec]
    · intro d hd hpoly
      exact h d hd hpoly
    · dsimp; simp [hrec]
    · dsimp; simp [hrec]

/-- Index set `K_s` of successful iterations (`x_{k+1} ≠ x_k`). -/
def Ks (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Set ℕ :=
  {k | xSeq (k + 1) ≠ xSeq k}

/-- Definitional unfolding of `Ks`. -/
theorem Ks_def (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Ks xSeq = {k | xSeq (k + 1) ≠ xSeq k} :=
  rfl

/-- Membership characterization for `Ks`. -/
@[simp, grind =]
theorem mem_Ks_iff (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} :
    k ∈ Ks xSeq ↔ xSeq (k + 1) ≠ xSeq k :=
  Iff.rfl

/-- Index set `K_u` of unsuccessful iterations (`x_{k+1} = x_k`). -/
def Ku (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Set ℕ :=
  {k | xSeq (k + 1) = xSeq k}

/-- Definitional unfolding of `Ku`. -/
theorem Ku_def (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Ku xSeq = {k | xSeq (k + 1) = xSeq k} :=
  rfl

/-- Membership characterization for `Ku`. -/
@[simp, grind =]
theorem mem_Ku_iff (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} :
    k ∈ Ku xSeq ↔ xSeq (k + 1) = xSeq k :=
  Iff.rfl

/-- Index set `K_ρ` of penalty-barrier update iterations (`ρ_{k+1} < ρ_k`). -/
def Krho (ρSeq : ℕ → ℝ) : Set ℕ :=
  {k | ρSeq (k + 1) < ρSeq k}

/-- Definitional unfolding of `Krho`. -/
theorem Krho_def (ρSeq : ℕ → ℝ) :
    Krho ρSeq = {k | ρSeq (k + 1) < ρSeq k} :=
  rfl

/-- Definitional membership characterization for `Krho`. -/
@[simp, grind =]
theorem mem_Krho_def (ρSeq : ℕ → ℝ) {k : ℕ} :
    k ∈ Krho ρSeq ↔ ρSeq (k + 1) < ρSeq k :=
  Iff.rfl

/-- `Ks xSeq` and `Ku xSeq` partition `ℕ`. -/
theorem Ks_union_Ku (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Ks xSeq ∪ Ku xSeq = Set.univ := by
  ext k
  simp only [Set.mem_union, mem_Ks_iff, mem_Ku_iff, Set.mem_univ, iff_true]
  exact ne_or_eq (xSeq (k + 1)) (xSeq k)

/-- `Ks xSeq` and `Ku xSeq` are disjoint. -/
theorem Ks_disjoint_Ku (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Disjoint (Ks xSeq) (Ku xSeq) := by
  rw [Set.disjoint_left]
  intro k hk1 hk2
  exact hk1 hk2

/-- Negated membership in `Ks` is equivalent to membership in `Ku`. -/
theorem not_mem_Ks_iff_mem_Ku (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} :
    k ∉ Ks xSeq ↔ k ∈ Ku xSeq := by
  simp

/-- Negated membership in `Ku` is equivalent to membership in `Ks`. -/
theorem not_mem_Ku_iff_mem_Ks (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} :
    k ∉ Ku xSeq ↔ k ∈ Ks xSeq := by
  simp

end AlgorithmDef

/-! ### 3. Invariants of LOG-DS Sequences -/

namespace IsLOGDSSeq

section Invariants

variable {n m p q : ℕ} {P : ProblemP n m p q} {cfg : LOGDSConfig P}
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}

/-- Initial iterate value `xSeq 0 = cfg.x₀`. -/
theorem xSeq_zero (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) : xSeq 0 = cfg.x₀ := hSeq.1.1

/-- Initial step-size `αSeq 0 = cfg.α₀`. -/
theorem αSeq_zero (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) : αSeq 0 = cfg.α₀ := hSeq.1.2.1

/-- Initial penalty-barrier parameter `ρSeq 0 = cfg.ρ₀`. -/
theorem ρSeq_zero (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) : ρSeq 0 = cfg.ρ₀ := hSeq.1.2.2

/-- Step-wise transition disjunction at iteration `k`. -/
theorem step (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    IsSuccessfulStep cfg xSeq αSeq ρSeq k ∨ IsUnsuccessfulStep cfg xSeq αSeq ρSeq k :=
  hSeq.2 k

/-- Every step-size `αSeq k` is strictly positive. -/
theorem αSeq_pos (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) : ∀ k, 0 < αSeq k := by
  intro k
  induction k with
  | zero => rw [hSeq.αSeq_zero]; exact cfg.hα₀
  | succ k ih =>
    rcases hSeq.step k with hsucc | hunsucc
    · rw [hsucc.2.2.1]
      exact mul_pos cfg.hφ_pos ih
    · rw [hunsucc.2.2.1]
      exact mul_pos cfg.hθα_pos ih

/-- Every penalty-barrier parameter `ρSeq k` is strictly positive. -/
theorem ρSeq_pos (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) : ∀ k, 0 < ρSeq k := by
  intro k
  induction k with
  | zero => rw [hSeq.ρSeq_zero]; exact cfg.hρ₀
  | succ k ih =>
    rcases hSeq.step k with hsucc | hunsucc
    · rw [hsucc.2.2.2]
      exact ih
    · rw [hunsucc.2.2.2]
      split_ifs
      · exact mul_pos cfg.hθρ_pos ih
      · exact ih

/-- The penalty-barrier sequence `ρSeq` is antitone (nonincreasing). -/
theorem ρSeq_antitone (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) : Antitone ρSeq := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases hSeq.step k with hsucc | hunsucc
  · rw [hsucc.2.2.2]
  · rw [hunsucc.2.2.2]
    split_ifs
    · exact mul_le_of_le_one_left (hSeq.ρSeq_pos k).le cfg.hθρ_lt_one.le
    · exact le_rfl

/-- Upper bound `ρSeq k ≤ cfg.ρ₀` for all `k`. -/
theorem ρSeq_le_ρ₀ (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) : ρSeq k ≤ cfg.ρ₀ := by
  rw [← hSeq.ρSeq_zero]
  exact hSeq.ρSeq_antitone (Nat.zero_le k)

/-- Combined invariant: every iterate `xSeq k` lies in
`P.polyhedron ∩ P.strictOmegaInt cfg.x₀`. -/
theorem xSeq_mem_inter (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) :
    ∀ k, xSeq k ∈ P.polyhedron ∧ xSeq k ∈ P.strictOmegaInt cfg.x₀ := by
  intro k
  induction k with
  | zero =>
    rw [hSeq.xSeq_zero]
    exact ⟨cfg.hx₀_poly, cfg.hx₀_strictOmegaInt⟩
  | succ k ih =>
    rcases hSeq.step k with hsucc | hunsucc
    · have hlt_top_k : P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) < ⊤ :=
        (P.meritFunction_lt_top_iff cfg.x₀ (ρSeq k) cfg.ν).2 ih
      have hsub_lt : P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) -
          (cfg.ξ (αSeq k) : EReal) < ⊤ := by
        rw [P.meritFunction_of_mem cfg.x₀ (ρSeq k) cfg.ν ih.1 ih.2]
        have hsub : ((P.meritReal cfg.x₀ (ρSeq k) cfg.ν (xSeq k) : EReal) -
            (cfg.ξ (αSeq k) : EReal)) =
            ((P.meritReal cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - cfg.ξ (αSeq k) : ℝ) : EReal) :=
          (EReal.coe_sub _ _).symm
        rw [hsub]
        exact EReal.coe_lt_top _
      have hlt_top_succ : P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq (k + 1)) < ⊤ :=
        lt_of_le_of_lt hsucc.2.1 hsub_lt
      exact (P.meritFunction_lt_top_iff cfg.x₀ (ρSeq k) cfg.ν).1 hlt_top_succ
    · rw [hunsucc.1]
      exact ih

/-- Every iterate `xSeq k` lies in the linear polyhedron `P.polyhedron`. -/
theorem xSeq_mem_polyhedron (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    xSeq k ∈ P.polyhedron :=
  (hSeq.xSeq_mem_inter k).1

/-- Every iterate `xSeq k` lies in the strict barrier domain `P.strictOmegaInt cfg.x₀`. -/
theorem xSeq_mem_strictOmegaInt (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    xSeq k ∈ P.strictOmegaInt cfg.x₀ :=
  (hSeq.xSeq_mem_inter k).2

/-- Every iterate `xSeq k` lies in `P.omegaInt cfg.x₀`. -/
theorem xSeq_mem_omegaInt (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    xSeq k ∈ P.omegaInt cfg.x₀ :=
  P.strictOmegaInt_subset_omegaInt cfg.x₀ (hSeq.xSeq_mem_strictOmegaInt k)

/-- At any iterate `xSeq k` and any `ρ : ℝ`,
`meritFunction` agrees with `(meritReal : EReal)`. -/
theorem meritFunction_xSeq_eq (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) (ρ : ℝ) :
    P.meritFunction cfg.x₀ ρ cfg.ν (xSeq k) = (P.meritReal cfg.x₀ ρ cfg.ν (xSeq k) : EReal) :=
  P.meritFunction_of_mem cfg.x₀ ρ cfg.ν (hSeq.xSeq_mem_polyhedron k)
    (hSeq.xSeq_mem_strictOmegaInt k)

/-- At every iteration `k`, the merit function value `P.meritFunction cfg.x₀ (ρSeq k) cfg.ν
(xSeq k)` is finite (`< ⊤`). -/
theorem meritFunction_xSeq_lt_top (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) < ⊤ :=
  (P.meritFunction_lt_top_iff cfg.x₀ (ρSeq k) cfg.ν).2 (hSeq.xSeq_mem_inter k)

/-- At every iteration `k`, `0 < P.gMin cfg.x₀ (xSeq k)`. -/
theorem gMin_xSeq_pos (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    0 < P.gMin cfg.x₀ (xSeq k) :=
  P.gMin_pos_of_mem_strictOmegaInt cfg.hGint_ne (hSeq.xSeq_mem_strictOmegaInt k)

/-- On any successful step, `xSeq (k + 1) ≠ xSeq k` (so `k ∈ Ks xSeq`), because strict forcing
decrease on a finite merit value forbids `xSeq (k + 1) = xSeq k`. -/
private theorem ne_of_sufficient_decrease (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hdec : P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq (k + 1)) ≤
      P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal)) :
    xSeq (k + 1) ≠ xSeq k := by
  intro heq
  rw [heq, hSeq.meritFunction_xSeq_eq k (ρSeq k)] at hdec
  have hsub : ((P.meritReal cfg.x₀ (ρSeq k) cfg.ν (xSeq k) : EReal) -
      (cfg.ξ (αSeq k) : EReal)) =
      ((P.meritReal cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - cfg.ξ (αSeq k) : ℝ) : EReal) :=
    (EReal.coe_sub _ _).symm
  rw [hsub, EReal.coe_le_coe_iff] at hdec
  have hξ_pos : 0 < cfg.ξ (αSeq k) := cfg.hξ.pos_of_pos (hSeq.αSeq_pos k)
  linarith

/-- Characterization of `IsSuccessfulStep` by membership in `Ks xSeq`. -/
theorem isSuccessfulStep_iff_mem_Ks (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    IsSuccessfulStep cfg xSeq αSeq ρSeq k ↔ k ∈ Ks xSeq := by
  constructor
  · intro hsucc
    exact hSeq.ne_of_sufficient_decrease hsucc.2.1
  · intro hk
    rcases hSeq.step k with hsucc | hunsucc
    · exact hsucc
    · exact absurd hunsucc.1 hk

/-- Characterization of the successful iteration updates by membership in `Ks xSeq`. -/
theorem successful_iff_mem_Ks (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    (P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq (k + 1)) ≤
        P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) ∧
      αSeq (k + 1) = cfg.φ * αSeq k ∧
      ρSeq (k + 1) = ρSeq k) ↔ k ∈ Ks xSeq := by
  constructor
  · intro h
    exact hSeq.ne_of_sufficient_decrease h.1
  · intro hk
    have hsucc := (hSeq.isSuccessfulStep_iff_mem_Ks k).2 hk
    exact hsucc.2

/-- Characterization of `IsUnsuccessfulStep` by membership in `Ku xSeq`. -/
theorem isUnsuccessfulStep_iff_mem_Ku (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    IsUnsuccessfulStep cfg xSeq αSeq ρSeq k ↔ k ∈ Ku xSeq := by
  constructor
  · intro hunsucc
    exact hunsucc.1
  · intro hk
    rcases hSeq.step k with hsucc | hunsucc
    · exact absurd hk (hSeq.ne_of_sufficient_decrease hsucc.2.1)
    · exact hunsucc

/-- Unpacked update relations at an unsuccessful iteration `k ∈ Ku xSeq`. -/
theorem unsuccessful_of_mem_Ku (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ku xSeq) :
    xSeq (k + 1) = xSeq k ∧
      αSeq (k + 1) = cfg.θα * αSeq k ∧
      (∀ d ∈ cfg.D k, xSeq k + αSeq k • d ∈ P.polyhedron →
        P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) <
          P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k + αSeq k • d)) ∧
      ρSeq (k + 1) =
        if αSeq (k + 1) ≤ min ((ρSeq k) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq k)) ^ 2) then
          cfg.θρ * ρSeq k
        else ρSeq k := by
  have h := (hSeq.isUnsuccessfulStep_iff_mem_Ku k).2 hk
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

/-- Every penalty-barrier update index belongs to the unsuccessful index set: `Krho ⊆ Ku`. -/
theorem Krho_subset_Ku (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) :
    Krho ρSeq ⊆ Ku xSeq := by
  intro k hk
  by_contra hnot
  have hk_s : k ∈ Ks xSeq := (not_mem_Ku_iff_mem_Ks xSeq).1 hnot
  have hρ_eq : ρSeq (k + 1) = ρSeq k := ((hSeq.successful_iff_mem_Ks k).2 hk_s).2.2
  rw [mem_Krho_def, hρ_eq] at hk
  exact lt_irrefl _ hk

/-- Exact characterization of `Krho`: `k ∈ Krho` iff `k ∈ Ku` and the Step 3 update criterion
holds. -/
theorem mem_Krho_iff (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    k ∈ Krho ρSeq ↔
      k ∈ Ku xSeq ∧ αSeq (k + 1) ≤ min ((ρSeq k) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq k)) ^ 2) := by
  constructor
  · intro hk
    have hku : k ∈ Ku xSeq := hSeq.Krho_subset_Ku hk
    refine ⟨hku, ?_⟩
    have hρ := (hSeq.unsuccessful_of_mem_Ku hku).2.2.2
    rw [mem_Krho_def, hρ] at hk
    by_contra hnot
    rw [ite_eq_right hnot] at hk
    exact lt_irrefl _ hk
  · rintro ⟨hku, hcrit⟩
    have hρ := (hSeq.unsuccessful_of_mem_Ku hku).2.2.2
    rw [mem_Krho_def, hρ, ite_eq_left hcrit]
    exact mul_lt_of_lt_one_left (hSeq.ρSeq_pos k) cfg.hθρ_lt_one

/-- On a penalty-barrier update iteration `k ∈ Krho`, `ρSeq (k + 1) = cfg.θρ * ρSeq k`. -/
theorem ρSeq_succ_eq_of_mem_Krho (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Krho ρSeq) : ρSeq (k + 1) = cfg.θρ * ρSeq k := by
  obtain ⟨hku, hcrit⟩ := (hSeq.mem_Krho_iff k).1 hk
  rw [(hSeq.unsuccessful_of_mem_Ku hku).2.2.2, ite_eq_left hcrit]

/-- Outside `Krho`, the penalty-barrier parameter stays unchanged: `ρSeq (k + 1) = ρSeq k`. -/
theorem ρSeq_succ_eq_of_not_mem_Krho (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∉ Krho ρSeq) : ρSeq (k + 1) = ρSeq k :=
  le_antisymm (hSeq.ρSeq_antitone (Nat.le_succ k)) (not_lt.1 hk)

/-- On an unsuccessful iteration `k ∈ Ku`, `αSeq (k + 1) = cfg.θα * αSeq k`. -/
theorem αSeq_succ_eq_of_mem_Ku (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ku xSeq) : αSeq (k + 1) = cfg.θα * αSeq k :=
  (hSeq.unsuccessful_of_mem_Ku hk).2.1

/-- On an unsuccessful iteration `k ∈ Ku`, the step-size strictly decreases. -/
theorem αSeq_succ_lt_of_mem_Ku (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ku xSeq) : αSeq (k + 1) < αSeq k := by
  rw [hSeq.αSeq_succ_eq_of_mem_Ku hk]
  exact mul_lt_of_lt_one_left (hSeq.αSeq_pos k) cfg.hθα_lt_one

/-- On every iteration `k`, `cfg.θα * αSeq k ≤ αSeq (k + 1)`. -/
theorem θα_mul_αSeq_le_succ (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    cfg.θα * αSeq k ≤ αSeq (k + 1) := by
  rcases hSeq.step k with hsucc | hunsucc
  · rw [hsucc.2.2.1]
    exact mul_le_mul_of_nonneg_right (cfg.hθα_lt_one.le.trans cfg.hφ) (hSeq.αSeq_pos k).le
  · rw [hunsucc.2.2.1]

/-- On `k ∈ Krho`,
`αSeq k ≤ min ((ρSeq k) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq k)) ^ 2) / cfg.θα`. -/
theorem αSeq_le_of_mem_Krho (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Krho ρSeq) :
    αSeq k ≤ min ((ρSeq k) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq k)) ^ 2) / cfg.θα := by
  obtain ⟨hku, hcrit⟩ := (hSeq.mem_Krho_iff k).1 hk
  rw [hSeq.αSeq_succ_eq_of_mem_Ku hku] at hcrit
  exact (le_div_iff₀' cfg.hθα_pos).2 hcrit

/-- On an unsuccessful iteration `k ∈ Ku`, every polyhedrally feasible poll trial point fails the
sufficient-decrease test. -/
theorem poll_reject_of_mem_Ku (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ku xSeq) {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ cfg.D k)
    (hpoly : xSeq k + αSeq k • d ∈ P.polyhedron) :
    P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k) - (cfg.ξ (αSeq k) : EReal) <
      P.meritFunction cfg.x₀ (ρSeq k) cfg.ν (xSeq k + αSeq k • d) :=
  (hSeq.unsuccessful_of_mem_Ku hk).2.2.1 d hd hpoly

/-- On a successful iteration `k ∈ Ks`, `αSeq (k + 1) = cfg.φ * αSeq k`. -/
theorem αSeq_succ_eq_of_mem_Ks (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ks xSeq) : αSeq (k + 1) = cfg.φ * αSeq k :=
  ((hSeq.successful_iff_mem_Ks k).2 hk).2.1

/-- On a successful iteration `k ∈ Ks`, `ρSeq (k + 1) = ρSeq k`. -/
theorem ρSeq_succ_eq_of_mem_Ks (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ks xSeq) : ρSeq (k + 1) = ρSeq k :=
  ((hSeq.successful_iff_mem_Ks k).2 hk).2.2

end Invariants

end IsLOGDSSeq

/-! ### 4. Penalty-Barrier Convergence Theorem -/

section ConvergenceEps

variable {n m p q : ℕ} {P : ProblemP n m p q} {cfg : LOGDSConfig P}
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}

/-- Under continuity of `obj` and `ineq` and `IsCompactAssumption`, if `(Krho ρSeq).Finite` then
`ρSeq` is eventually constant `ρBar > 0` and `αSeq → 0`, leading to a contradiction with barrier
coercivity. -/
private theorem infinite_Krho_of_continuous (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hObj : Continuous P.obj) (hIneq : ∀ l, Continuous (P.ineq l))
    (hComp : P.IsCompactAssumption cfg.x₀) : (Krho ρSeq).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, k ∉ Krho ρSeq := by
    by_cases hne : (Krho ρSeq).Nonempty
    · obtain ⟨M, hM⟩ := hfin.bddAbove
      exact ⟨M + 1, fun k hk hmem ↦ absurd (hM hmem) (not_le.2 (Nat.lt_of_succ_le hk))⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun k _ hk ↦ by simp [hne] at hk⟩
  let ρBar : ℝ := ρSeq K₀
  have hρBar_pos : 0 < ρBar := hSeq.ρSeq_pos K₀
  have hρ_const : ∀ k ≥ K₀, ρSeq k = ρBar := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have hk' : K₀ + d ≥ K₀ := Nat.le_add_right K₀ d
      rw [← add_assoc, hSeq.ρSeq_succ_eq_of_not_mem_Krho (hK₀ _ hk')]
      exact ih hk'
  let zSeq : ℕ → ℝ := fun k ↦ P.meritReal cfg.x₀ ρBar cfg.ν (xSeq k)
  have hz_Ks : ∀ k ≥ K₀, k ∈ Ks xSeq → zSeq (k + 1) ≤ zSeq k - cfg.ξ (αSeq k) := by
    intro k hk hks
    have hsucc := ((hSeq.successful_iff_mem_Ks k).2 hks).1
    rw [hρ_const k hk, hSeq.meritFunction_xSeq_eq (k + 1) ρBar,
      hSeq.meritFunction_xSeq_eq k ρBar] at hsucc
    have hsub : ((zSeq k : EReal) - (cfg.ξ (αSeq k) : EReal)) =
        ((zSeq k - cfg.ξ (αSeq k) : ℝ) : EReal) := (EReal.coe_sub _ _).symm
    rw [hsub, EReal.coe_le_coe_iff] at hsucc
    exact hsucc
  have hz_step : ∀ k ≥ K₀, zSeq (k + 1) ≤ zSeq k := by
    intro k hk
    by_cases hks : k ∈ Ks xSeq
    · exact (hz_Ks k hk hks).trans (sub_le_self _ (cfg.hξ.nonneg (hSeq.αSeq_pos k).le))
    · have hku : k ∈ Ku xSeq := (not_mem_Ks_iff_mem_Ku xSeq).1 hks
      have hx_eq : xSeq (k + 1) = xSeq k := (hSeq.unsuccessful_of_mem_Ku hku).1
      simp [zSeq, hx_eq]
  have hz_shift_anti : Antitone (fun d ↦ zSeq (K₀ + d)) := by
    refine antitone_nat_of_succ_le fun d ↦ ?_
    simpa [add_assoc] using hz_step (K₀ + d) (Nat.le_add_right K₀ d)
  obtain ⟨B, hB, -⟩ := P.bddBelow_meritReal_on_inter cfg.x₀ hObj hIneq hComp hρBar_pos
  have hz_bdd : BddBelow (Set.range (fun d ↦ zSeq (K₀ + d))) :=
    ⟨B, fun _ ⟨d, hd⟩ ↦ hd ▸ hB (xSeq (K₀ + d)) (hSeq.xSeq_mem_inter (K₀ + d))⟩
  let ZBar : ℝ := ⨅ d, zSeq (K₀ + d)
  have hz_lim : Filter.Tendsto (fun d ↦ zSeq (K₀ + d)) Filter.atTop (nhds ZBar) :=
    tendsto_atTop_ciInf hz_shift_anti hz_bdd
  have hz_tend : Filter.Tendsto zSeq Filter.atTop (nhds ZBar) := by
    rw [Metric.tendsto_atTop] at hz_lim ⊢
    intro ε hε
    obtain ⟨D, hD⟩ := hz_lim ε hε
    refine ⟨K₀ + D, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hD_le : D ≤ D + d := Nat.le_add_right D d
    simpa [add_assoc] using hD (D + d) hD_le
  have hα_Ks : ∀ ε > 0, ∃ N ≥ K₀, ∀ k ≥ N, k ∈ Ks xSeq → αSeq k < ε := by
    intro ε hε
    have hξε : 0 < cfg.ξ ε := cfg.hξ.pos_of_pos hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hz_tend) (cfg.ξ ε / 2) (half_pos hξε)
    refine ⟨max K₀ N₀, le_max_left _ _, fun k hk hks ↦ ?_⟩
    have hk_K₀ : K₀ ≤ k := (le_max_left K₀ N₀).trans hk
    have hk_N₀ : N₀ ≤ k := (le_max_right K₀ N₀).trans hk
    have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hN₀ k hk_N₀)
    have h2 := abs_lt.1 (by simpa [Real.dist_eq] using hN₀ (k + 1) (hk_N₀.trans (Nat.le_succ k)))
    have hξ_lt : cfg.ξ (αSeq k) < cfg.ξ ε := by
      have hsub := hz_Ks k hk_K₀ hks
      linarith
    by_contra hle
    push Not at hle
    have hmono := cfg.hξ.monotoneOn (Set.mem_Ici.2 hε.le)
      (Set.mem_Ici.2 (hSeq.αSeq_pos k).le) hle
    linarith
  have hKu_inf : (Ku xSeq).Infinite := by
    by_contra hKu_fin
    rw [Set.not_infinite] at hKu_fin
    obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ∀ k ≥ K₁, k ∈ Ks xSeq := by
      by_cases hne : (Ku xSeq).Nonempty
      · obtain ⟨M, hM⟩ := hKu_fin.bddAbove
        exact ⟨M + 1, fun k hk ↦ (not_mem_Ku_iff_mem_Ks xSeq).1 fun hmem ↦
          absurd (hM hmem) (not_le.2 (Nat.lt_of_succ_le hk))⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun k _ ↦ (not_mem_Ku_iff_mem_Ks xSeq).1 (by simp [hne])⟩
    have hα_mono : ∀ d : ℕ, αSeq K₁ ≤ αSeq (K₁ + d) := by
      intro d
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hks : K₁ + d ∈ Ks xSeq := hK₁ (K₁ + d) (Nat.le_add_right K₁ d)
        have hsucc := ((hSeq.successful_iff_mem_Ks (K₁ + d)).2 hks).2.1
        rw [← add_assoc, hsucc]
        exact ih.trans (le_mul_of_one_le_left (hSeq.αSeq_pos _).le cfg.hφ)
    obtain ⟨N, -, hN⟩ := hα_Ks (αSeq K₁) (hSeq.αSeq_pos K₁)
    let k := max K₁ N
    have hk_K₁ : K₁ ≤ k := le_max_left K₁ N
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_K₁
    have hge : αSeq K₁ ≤ αSeq k := hd ▸ hα_mono d
    have hlt : αSeq k < αSeq K₁ := hN k (le_max_right K₁ N) (hK₁ k hk_K₁)
    linarith
  have hα_tend : Filter.Tendsto αSeq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    obtain ⟨N₁, -, hN₁⟩ := hα_Ks (ε' / cfg.φ) (div_pos hε' cfg.hφ_pos)
    have hbound : ∀ d : ℕ, αSeq (N₁ + d) ≤ max (cfg.θα ^ d * αSeq N₁) ε' := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc]
        by_cases hks : N₁ + d ∈ Ks xSeq
        · have hsucc := ((hSeq.successful_iff_mem_Ks (N₁ + d)).2 hks).2.1
          have hlt := hN₁ (N₁ + d) (Nat.le_add_right N₁ d) hks
          have hmul : αSeq (N₁ + d + 1) ≤ ε' := by
            rw [hsucc]
            exact (mul_le_mul_of_nonneg_left hlt.le cfg.hφ_pos.le).trans_eq
              (mul_div_cancel₀ _ cfg.hφ_pos.ne')
          exact hmul.trans (le_max_right _ _)
        · have hku : N₁ + d ∈ Ku xSeq := (not_mem_Ks_iff_mem_Ku xSeq).1 hks
          rw [hSeq.αSeq_succ_eq_of_mem_Ku hku]
          have h1 : cfg.θα * αSeq (N₁ + d) ≤
              cfg.θα * max (cfg.θα ^ d * αSeq N₁) ε' :=
            mul_le_mul_of_nonneg_left ih cfg.hθα_pos.le
          have h2 : cfg.θα * max (cfg.θα ^ d * αSeq N₁) ε' =
              max (cfg.θα * (cfg.θα ^ d * αSeq N₁)) (cfg.θα * ε') :=
            mul_max_of_nonneg _ _ cfg.hθα_pos.le
          have h3 : cfg.θα * (cfg.θα ^ d * αSeq N₁) = cfg.θα ^ (d + 1) * αSeq N₁ := by
            rw [pow_succ', mul_assoc]
          have h4 : cfg.θα * ε' ≤ ε' := mul_le_of_le_one_left hε'.le cfg.hθα_lt_one.le
          exact (h1.trans_eq h2).trans (by rw [h3]; exact max_le_max le_rfl h4)
    have hpow : Filter.Tendsto (fun d : ℕ ↦ cfg.θα ^ d * αSeq N₁) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cfg.hθα_pos.le cfg.hθα_lt_one).mul_const
        (αSeq N₁)
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.1 hpow) ε' hε'
    refine ⟨N₁ + D, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hD_le : D ≤ D + d := Nat.le_add_right D d
    have hpow_lt : cfg.θα ^ (D + d) * αSeq N₁ < ε' := by
      have hd_lt := hD (D + d) hD_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (pow_nonneg cfg.hθα_pos.le _) (hSeq.αSeq_pos N₁).le)] at hd_lt
      exact hd_lt
    have hle : αSeq (N₁ + D + d) ≤ ε' := by
      rw [add_assoc]
      exact (hbound (D + d)).trans (max_le hpow_lt.le le_rfl)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hSeq.αSeq_pos _)]
    have : ε' < ε := half_lt_self hε
    linarith
  have hα_succ_tend : Filter.Tendsto (fun k ↦ αSeq (k + 1)) Filter.atTop (nhds 0) :=
    hα_tend.comp (Filter.tendsto_add_atTop_nat 1)
  have hρ_pow_pos : 0 < ρBar ^ cfg.β := Real.rpow_pos_of_pos hρBar_pos cfg.β
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hα_succ_tend) (ρBar ^ cfg.β) hρ_pow_pos
  let Kstart := max K₀ N₂
  have hfreq_Ku : ∃ᶠ k in Filter.atTop, k ∈ Ku xSeq ∧ Kstart ≤ k := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_mem, hk_gt⟩ := hKu_inf.exists_gt (max N Kstart)
    exact ⟨k, le_trans (le_max_left _ _) hk_gt.le, hk_mem,
      le_trans (le_max_right _ _) hk_gt.le⟩
  obtain ⟨σ, hσ_mono, hσ⟩ := Filter.extraction_of_frequently_atTop hfreq_Ku
  have hg_bound : ∀ j : ℕ, ∃ l ∈ P.Gint cfg.x₀,
      |P.ineq l (xSeq (σ j))| ≤ Real.sqrt (αSeq (σ j + 1)) := by
    intro j
    have hku : σ j ∈ Ku xSeq := (hσ j).1
    have hge_Kstart : Kstart ≤ σ j := (hσ j).2
    have hge_K₀ : K₀ ≤ σ j := (le_max_left K₀ N₂).trans hge_Kstart
    have hge_N₂ : N₂ ≤ σ j := (le_max_right K₀ N₂).trans hge_Kstart
    have hnot_Krho : σ j ∉ Krho ρSeq := hK₀ (σ j) hge_K₀
    have hnot_crit : ¬ αSeq (σ j + 1) ≤
        min ((ρSeq (σ j)) ^ cfg.β) ((P.gMin cfg.x₀ (xSeq (σ j))) ^ 2) := fun hcrit ↦
      hnot_Krho ((hSeq.mem_Krho_iff (σ j)).2 ⟨hku, hcrit⟩)
    rw [not_le, hρ_const (σ j) hge_K₀] at hnot_crit
    have hα_lt_pow : αSeq (σ j + 1) < ρBar ^ cfg.β := by
      have hd := hN₂ (σ j) hge_N₂
      rw [Real.dist_eq, sub_zero, abs_of_pos (hSeq.αSeq_pos _)] at hd
      exact hd
    have hg_sq_lt : (P.gMin cfg.x₀ (xSeq (σ j))) ^ 2 < αSeq (σ j + 1) := by
      rcases min_lt_iff.1 hnot_crit with hlt | hlt
      · linarith
      · exact hlt
    have hg_le_sqrt : P.gMin cfg.x₀ (xSeq (σ j)) ≤ Real.sqrt (αSeq (σ j + 1)) := by
      calc
        P.gMin cfg.x₀ (xSeq (σ j)) = Real.sqrt ((P.gMin cfg.x₀ (xSeq (σ j))) ^ 2) :=
          (Real.sqrt_sq (P.gMin_nonneg cfg.x₀ (xSeq (σ j)))).symm
        _ ≤ Real.sqrt (αSeq (σ j + 1)) := Real.sqrt_le_sqrt hg_sq_lt.le
    obtain ⟨l, hl, hEq⟩ := P.exists_eq_gMin cfg.hGint_ne (xSeq (σ j))
    exact ⟨l, hl, hEq.symm ▸ hg_le_sqrt⟩
  have hδ_tend : Filter.Tendsto (fun j ↦ Real.sqrt (αSeq (σ j + 1))) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun j ↦ αSeq (σ j + 1)) Filter.atTop (nhds 0) :=
      hα_succ_tend.comp hσ_mono.tendsto_atTop
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsub
  have hblow : Filter.Tendsto (fun j ↦ zSeq (σ j)) Filter.atTop Filter.atTop :=
    P.tendsto_meritReal_atTop_of_tendsto_zero_min_abs cfg.x₀ hObj hIneq hComp hρBar_pos
      (fun j ↦ hSeq.xSeq_mem_inter (σ j)) hg_bound hδ_tend
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop_atTop.1 hblow) (zSeq K₀ + 1)
  have hle_z₀ : zSeq (σ J) ≤ zSeq K₀ := by
    have hge_K₀ : K₀ ≤ σ J := (le_max_left K₀ N₂).trans (hσ J).2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge_K₀
    have hanti := hz_shift_anti (Nat.zero_le d)
    simpa [← hd] using hanti
  have hge_z₀ : zSeq K₀ + 1 ≤ zSeq (σ J) := hJ J le_rfl
  linarith

/-- Penalty-barrier convergence under continuity of `P.obj` and `P.ineq` and
`P.IsCompactAssumption cfg.x₀`: `Krho ρSeq` is infinite, `ρSeq → 0`, and `αSeq → 0` along
`Krho ρSeq`. -/
theorem convergence_eps_of_continuous (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hObj : Continuous P.obj) (hIneq : ∀ l, Continuous (P.ineq l))
    (hComp : P.IsCompactAssumption cfg.x₀) :
    (Krho ρSeq).Infinite ∧
      Filter.Tendsto ρSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto αSeq (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) := by
  have hKrho_inf : (Krho ρSeq).Infinite :=
    infinite_Krho_of_continuous hSeq hObj hIneq hComp
  have hρ_lim : Filter.Tendsto ρSeq Filter.atTop (nhds 0) := by
    have hfreq : ∃ᶠ k in Filter.atTop, k ∈ Krho ρSeq := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨k, hk_mem, hk_gt⟩ := hKrho_inf.exists_gt N
      exact ⟨k, hk_gt.le, hk_mem⟩
    obtain ⟨τ, hτ_mono, hτ⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hρ_pow : ∀ j : ℕ, ρSeq (τ j + 1) ≤ cfg.θρ ^ (j + 1) * cfg.ρ₀ := by
      intro j
      induction j with
      | zero =>
        rw [pow_one, hSeq.ρSeq_succ_eq_of_mem_Krho (hτ 0)]
        exact mul_le_mul_of_nonneg_left (hSeq.ρSeq_le_ρ₀ (τ 0)) cfg.hθρ_pos.le
      | succ j ih =>
        have hstep_le : τ j + 1 ≤ τ (j + 1) := hτ_mono (Nat.lt_succ_self j)
        have hle_prev : ρSeq (τ (j + 1)) ≤ cfg.θρ ^ (j + 1) * cfg.ρ₀ :=
          (hSeq.ρSeq_antitone hstep_le).trans ih
        rw [hSeq.ρSeq_succ_eq_of_mem_Krho (hτ (j + 1)), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hle_prev cfg.hθρ_pos.le
    have hpow_lim :
        Filter.Tendsto (fun j : ℕ ↦ cfg.θρ ^ (j + 1) * cfg.ρ₀) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun j : ℕ ↦ cfg.θρ ^ j) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one cfg.hθρ_pos.le cfg.hθρ_lt_one
      simpa using (h0.comp (Filter.tendsto_add_atTop_nat 1)).mul_const cfg.ρ₀
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hpow_lim) ε hε
    refine ⟨τ J + 1, fun k hk ↦ ?_⟩
    have hle1 : ρSeq k ≤ ρSeq (τ J + 1) := hSeq.ρSeq_antitone hk
    have hle2 : cfg.θρ ^ (J + 1) * cfg.ρ₀ < ε := by
      have hd := hJ J le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg cfg.hθρ_pos.le _) cfg.hρ₀.le)] at hd
      exact hd
    rw [Real.dist_eq, sub_zero, abs_of_pos (hSeq.ρSeq_pos k)]
    linarith [hρ_pow J]
  have hα_lim : Filter.Tendsto αSeq (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) := by
    have hupper : Filter.Tendsto (fun k ↦ (ρSeq k) ^ cfg.β / cfg.θα)
        (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun k ↦ (ρSeq k) ^ cfg.β / cfg.θα) Filter.atTop (nhds 0) := by
        have hrpow : Filter.Tendsto (fun k ↦ (ρSeq k) ^ cfg.β) Filter.atTop (nhds 0) := by
          have hc : Continuous (fun r : ℝ ↦ r ^ cfg.β) :=
            continuous_id.rpow_const fun _ ↦ Or.inr cfg.hβ_pos.le
          simpa [Function.comp_def, Real.zero_rpow cfg.hβ_pos.ne'] using
            (hc.tendsto 0).comp hρ_lim
        simpa using hrpow.div_const cfg.θα
      exact h0.mono_left inf_le_left
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun k ↦ (hSeq.αSeq_pos k).le
    · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (Krho ρSeq))] with k hk
      exact (hSeq.αSeq_le_of_mem_Krho hk).trans
        (div_le_div_of_nonneg_right (min_le_left _ _) cfg.hθα_pos.le)
  exact ⟨hKrho_inf, hρ_lim, hα_lim⟩

/-- Penalty-barrier convergence theorem for Algorithm LOG-DS: under `IsCompactAssumption` and
`IsRegularProblem`, `Krho ρSeq` is infinite, `ρSeq → 0`, and `αSeq → 0` along `Krho ρSeq`. -/
theorem theorem_convergence_eps (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem) :
    (Krho ρSeq).Infinite ∧
      Filter.Tendsto ρSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto αSeq (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) :=
  convergence_eps_of_continuous hSeq hReg.continuous_obj hReg.continuous_ineq hComp

/-- Along any strictly increasing subsequence `σ : ℕ → ℕ` contained in `Krho ρSeq`, both
`ρSeq ∘ σ → 0` and `αSeq ∘ σ → 0`. -/
theorem tendsto_subseq_of_subset_Krho (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_sub : ∀ k, σ k ∈ Krho ρSeq) :
    Filter.Tendsto (ρSeq ∘ σ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (αSeq ∘ σ) Filter.atTop (nhds 0) := by
  obtain ⟨-, hρ_lim, hα_lim⟩ := theorem_convergence_eps hSeq hComp hReg
  refine ⟨hρ_lim.comp hσ_mono.tendsto_atTop, hα_lim.comp ?_⟩
  exact Filter.tendsto_inf.2
    ⟨hσ_mono.tendsto_atTop, Filter.tendsto_principal.2 (Eventually.of_forall hσ_sub)⟩

end ConvergenceEps

end Papers.arxiv_2407_21634
