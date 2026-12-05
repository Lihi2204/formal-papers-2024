module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Brilli, Ana L. Custódio, Giampaolo
   Liuzzi, Everton J. Silva, "Nonlinear Derivative-free Constrained Optimization with a
   Penalty-Interior Point Method and Direct Search", arXiv:2407.21634,
   https://arxiv.org/abs/2407.21634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21634.Algorithm
public import Papers.arxiv_2407_21634.Optimality
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Implementation Details, Scaling, Profiles, Errata Counterexample, and Witness

Formalizes the Section 4.2 implementation constants and scaled LOG-DS variant, Section 5.2.1
constraint violation, convergence test, performance and data profiles, Section 5.3.1–5.3.2 linear
constraint normalization and Householder matrices, a concrete counterexample to the unsigned
gradient formula in `\eqref{eq:grad_Z}`, and a joint intended-domain non-vacuity witness for
`arXiv:2407.21634` under standard Lean axioms.

## Main declarations

- **Section 4.2 constants**: `alpha0Impl`, `rho0Impl`, `nuImpl`, `thetaRhoImpl`, `betaImpl`,
  `gammaImpl`, `thetaAlphaImpl`, `phiImpl`, `cRhoImpl`, `cGImpl`, `cExtImpl`,
  `searchExpandFactor`, `isForcingFunction_impl`, and parameter range lemmas.
- **Scaled LOG-DS**: `ScaledLOGDSConfig`, `LOGDSConfig.toScaled`, `implScaledConfig`,
  `IsScaledSuccessfulStep`, `IsScaledUnsuccessfulStep`, `IsScaledLOGDSSeq`,
  `exists_isScaledLOGDSSeq`, `IsLOGDSSeq.toScaled`, `scaled_convergence_eps_of_continuous`,
  `scaled_convergence_eps`.
- **Section 5.2.1 metrics**: `ProblemP.constraintViolation`, `passesConvergenceTest`,
  `performanceProfile`, `dataProfile`.
- **Section 5.3.1–5.3.2 scaling & Householder**: `ProblemP.normalizeLinearConstraints`,
  `householderMatrix`, `householderMatrixNormalized`, and orthogonality/isometry/counterexamples.
- **Erratum & witness**: `errata_eq_grad_Z_unsigned_false`, `intended_domain_witness`.

## Source correspondence

Anchored to `Brilli_Custodio_Liuzzi_Silva_2025.tex`: Section 4.2,
Section 5.2.1, Section 5.3.1 (`\eqref{scaling}`), Section 5.3.2 (`sec532`), and Section 3
(`\eqref{eq:grad_Z}`).

## Formalization Notes

In Section 3 (`\eqref{eq:grad_Z}`) and `\mu_j`, the compiled source omits `Real.sign (h_j x)`
when differentiating `|h_j x| ^ ν`. Theorem `errata_eq_grad_Z_unsigned_false` provides a `C¹`,
compact-domain `ProblemP` counterexample; `ProblemP.gradient_meritReal` in `Optimality.lean`
gives the repaired formula.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2407_21634

/-! ### 1. Section 4.2 Implementation Constants and Search Expansion Factor -/

section ImplConstants

/-- Default initial step-size `α₀ = 1` in Section 4.2. -/
def alpha0Impl : ℝ := 1
/-- Default initial penalty-barrier parameter `ρ₀ = 0.1` in Section 4.2. -/
def rho0Impl : ℝ := 1 / 10
/-- Default smoothing exponent `ν = 2` in Section 4.2. -/
def nuImpl : ℝ := 2
/-- Default penalty-barrier contraction parameter `θ_ρ = 10⁻²` in Section 4.2. -/
def thetaRhoImpl : ℝ := 1 / 100
/-- Default penalty-barrier update exponent `β = 1 + 10⁻⁹` in Section 4.2. -/
def betaImpl : ℝ := 1 + 1 / (10 : ℝ) ^ 9
/-- Default sufficient-decrease coefficient `γ = 10⁻³` in Section 4.2. -/
def gammaImpl : ℝ := 1 / 1000
/-- Default step-size contraction factor `θ_α = 0.5` in Section 4.2. -/
def thetaAlphaImpl : ℝ := 1 / 2
/-- Default poll step-size expansion factor `φ = 1` in Section 4.2. -/
def phiImpl : ℝ := 1
/-- Default penalty-test scaling constant `c_ρ = 10²` in Section 4.2. -/
def cRhoImpl : ℝ := 100
/-- Default barrier-proximity scaling constant `c_g = 10¹⁰` in Section 4.2. -/
def cGImpl : ℝ := (10 : ℝ) ^ 10

/-- Problem-dependent exterior penalty scaling `c_ext(f(x₀))` in Section 4.2. -/
def cExtImpl (f0 : ℝ) : ℝ :=
  if f0 = 0 then 1 else max 1 ((10 : ℝ) ^ Int.floor (Real.log |f0| / Real.log 10))

/-- Definitional unfolding of `cExtImpl`. -/
theorem cExtImpl_def (f0 : ℝ) :
    cExtImpl f0 =
      if f0 = 0 then 1 else max 1 ((10 : ℝ) ^ Int.floor (Real.log |f0| / Real.log 10)) := rfl

@[simp] theorem cExtImpl_zero : cExtImpl 0 = 1 := by simp [cExtImpl]

/-- Lower bound `1 ≤ cExtImpl f0`. -/
theorem one_le_cExtImpl (f0 : ℝ) : 1 ≤ cExtImpl f0 := by
  unfold cExtImpl; split_ifs <;> first | exact le_rfl | exact le_max_left _ _

/-- Strict positivity `0 < cExtImpl f0`. -/
theorem cExtImpl_pos (f0 : ℝ) : 0 < cExtImpl f0 := lt_of_lt_of_le zero_lt_one (one_le_cExtImpl f0)

/-- When `10 ≤ |f0|`, `cExtImpl f0 ≤ |f0|`. -/
theorem cExtImpl_le_abs_of_ten_le {f0 : ℝ} (hf0 : 10 ≤ |f0|) : cExtImpl f0 ≤ |f0| := by
  have hf0_ne : f0 ≠ 0 := fun h ↦ by rw [h, abs_zero] at hf0; linarith
  have hpow_le : (10 : ℝ) ^ Int.floor (Real.log |f0| / Real.log 10) ≤ |f0| :=
    calc (10 : ℝ) ^ Int.floor (Real.log |f0| / Real.log 10)
        = (10 : ℝ) ^ (Int.floor (Real.log |f0| / Real.log 10) : ℝ) := by rw [Real.rpow_intCast]
      _ ≤ (10 : ℝ) ^ (Real.log |f0| / Real.log 10) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = |f0| := Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 hf0_ne)
  unfold cExtImpl; rw [ite_eq_right hf0_ne]
  exact max_le (le_trans (by norm_num) hf0) hpow_le

/-- `0 < alpha0Impl`. -/ theorem alpha0Impl_pos : 0 < alpha0Impl := by norm_num [alpha0Impl]
/-- Positivity of `rho0Impl`. -/ theorem rho0Impl_pos : 0 < rho0Impl := by norm_num [rho0Impl]
/-- Positivity of `gammaImpl`. -/ theorem gammaImpl_pos : 0 < gammaImpl := by norm_num [gammaImpl]
/-- Positivity of `cRhoImpl`. -/ theorem cRhoImpl_pos : 0 < cRhoImpl := by norm_num [cRhoImpl]
/-- Positivity of `cGImpl`. -/ theorem cGImpl_pos : 0 < cGImpl := by norm_num [cGImpl]
/-- Smoothing exponent `nuImpl ∈ (1, 2]`. -/
theorem nuImpl_mem_Ioc : nuImpl ∈ Set.Ioc 1 2 := ⟨by norm_num [nuImpl], by norm_num [nuImpl]⟩
/-- Step-size contraction `thetaAlphaImpl ∈ (0, 1)`. -/
theorem thetaAlphaImpl_mem_Ioo : thetaAlphaImpl ∈ Set.Ioo 0 1 := by simp [thetaAlphaImpl]; norm_num
/-- Penalty contraction `thetaRhoImpl ∈ (0, 1)`. -/
theorem thetaRhoImpl_mem_Ioo : thetaRhoImpl ∈ Set.Ioo 0 1 := by simp [thetaRhoImpl]; norm_num
/-- Lower bound `1 ≤ phiImpl`. -/ theorem one_le_phiImpl : 1 ≤ phiImpl := by norm_num [phiImpl]
/-- Lower bound `1 < betaImpl`. -/ theorem one_lt_betaImpl : 1 < betaImpl := by norm_num [betaImpl]

/-- The default quadratic sufficient-decrease function `t ↦ gammaImpl * t ^ 2` is a forcing
function. -/
theorem isForcingFunction_impl : IsForcingFunction (fun t ↦ gammaImpl * t ^ 2) :=
  isForcingFunction_const_mul_sq gammaImpl_pos

/-- Search-step expansion factor `1 / θ_α^(1 / n)` in Section 4.2 (`1` when `n = 0`). -/
def searchExpandFactor (n : ℕ) : ℝ := 1 / (thetaAlphaImpl ^ (1 / (n : ℝ)))

/-- Definitional unfolding of `searchExpandFactor`. -/
theorem searchExpandFactor_def (n : ℕ) :
    searchExpandFactor n = 1 / (thetaAlphaImpl ^ (1 / (n : ℝ))) := rfl

/-- For every `n > 0`, `searchExpandFactor n > 1`. -/
theorem one_lt_searchExpandFactor {n : ℕ} (hn : 0 < n) : 1 < searchExpandFactor n :=
  one_lt_one_div (Real.rpow_pos_of_pos thetaAlphaImpl_mem_Ioo.1 _)
    (Real.rpow_lt_one thetaAlphaImpl_mem_Ioo.1.le thetaAlphaImpl_mem_Ioo.2
      (div_pos one_pos (Nat.cast_pos.2 hn)))

/-- For every `n : ℕ`, `1 ≤ searchExpandFactor n`. -/
theorem one_le_searchExpandFactor (n : ℕ) : 1 ≤ searchExpandFactor n :=
  (Nat.eq_zero_or_pos n).elim (fun h ↦ by simp [h, searchExpandFactor]) fun hn ↦
    (one_lt_searchExpandFactor hn).le

end ImplConstants

/-! ### 2. Scaled LOG-DS Variant and Convergence -/

section ScaledAlgorithm

variable {n m p q : ℕ}

/-- Scaled algorithmic configuration for the practical LOG-DS variant (Section 4.2), extending
`LOGDSConfig` with `cExt`, `cρ`, `cG`, and expansion upper bound `φMax ≥ 1`. -/
@[ext]
structure ScaledLOGDSConfig (P : ProblemP n m p q) where
  /-- Initial point `x₀`. -/ x₀ : EuclideanSpace ℝ (Fin n)
  /-- Poll-direction sequence `D_k`. -/ D : ℕ → Finset (EuclideanSpace ℝ (Fin n))
  /-- Sufficient-decrease forcing function `ξ`. -/ ξ : ℝ → ℝ
  /-- Initial step-size `α₀`. -/ α₀ : ℝ
  /-- Initial penalty-barrier parameter `ρ₀`. -/ ρ₀ : ℝ
  /-- Exterior penalty smoothing exponent `ν`. -/ ν : ℝ
  /-- Step-size contraction factor `θ_α`. -/ θα : ℝ
  /-- Penalty-barrier contraction factor `θ_ρ`. -/ θρ : ℝ
  /-- Step-size expansion upper bound `φMax`. -/ φMax : ℝ
  /-- Penalty-barrier update exponent `β`. -/ β : ℝ
  /-- Penalty-test scaling constant `c_ρ`. -/ cρ : ℝ
  /-- Barrier-proximity scaling constant `c_g`. -/ cG : ℝ
  /-- Exterior penalty scaling constant `c_ext`. -/ cExt : ℝ
  /-- Initial point lies in `P.polyhedron`. -/ hx₀_poly : x₀ ∈ P.polyhedron
  /-- Interior inequality index set is nonempty. -/ hGint_ne : (P.Gint x₀).Nonempty
  /-- `ξ` is a valid forcing function. -/ hξ : IsForcingFunction ξ
  /-- Initial step-size positivity. -/ hα₀ : 0 < α₀
  /-- Initial penalty-barrier parameter positivity. -/ hρ₀ : 0 < ρ₀
  /-- Exterior smoothing exponent range `ν ∈ (1, 2]`. -/ hν : ν ∈ Set.Ioc 1 2
  /-- Step-size contraction factor range `θα ∈ (0, 1)`. -/ hθα : θα ∈ Set.Ioo 0 1
  /-- Penalty contraction factor range `θρ ∈ (0, 1)`. -/ hθρ : θρ ∈ Set.Ioo 0 1
  /-- Step-size expansion upper bound `1 ≤ φMax`. -/ hφMax : 1 ≤ φMax
  /-- Penalty update exponent `1 < β`. -/ hβ : 1 < β
  /-- Positivity of penalty-test scaling `cρ`. -/ hcρ : 0 < cρ
  /-- Positivity of barrier-proximity scaling `cG`. -/ hcG : 0 < cG
  /-- Positivity of exterior penalty scaling `cExt`. -/ hcExt : 0 < cExt

/-- Embed any `LOGDSConfig P` as a `ScaledLOGDSConfig P` with unit scaling constants. -/
def LOGDSConfig.toScaled {P : ProblemP n m p q} (cfg : LOGDSConfig P) : ScaledLOGDSConfig P where
  x₀ := cfg.x₀; D := cfg.D; ξ := cfg.ξ; α₀ := cfg.α₀; ρ₀ := cfg.ρ₀; ν := cfg.ν
  θα := cfg.θα; θρ := cfg.θρ; φMax := cfg.φ; β := cfg.β; cρ := 1; cG := 1; cExt := 1
  hx₀_poly := cfg.hx₀_poly; hGint_ne := cfg.hGint_ne; hξ := cfg.hξ; hα₀ := cfg.hα₀
  hρ₀ := cfg.hρ₀; hν := cfg.hν; hθα := cfg.hθα; hθρ := cfg.hθρ; hφMax := cfg.hφ
  hβ := cfg.hβ; hcρ := one_pos; hcG := one_pos; hcExt := one_pos

/-- Concrete Section 4.2 scaled LOG-DS configuration for problem `P`, starting point `x₀`, and
poll-direction sequence `D`. -/
def implScaledConfig (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (D : ℕ → Finset (EuclideanSpace ℝ (Fin n))) (hx₀_poly : x₀ ∈ P.polyhedron)
    (hGint_ne : (P.Gint x₀).Nonempty) : ScaledLOGDSConfig P where
  x₀ := x₀; D := D; ξ := fun t ↦ gammaImpl * t ^ 2; α₀ := alpha0Impl; ρ₀ := rho0Impl
  ν := nuImpl; θα := thetaAlphaImpl; θρ := thetaRhoImpl; φMax := searchExpandFactor n
  β := betaImpl; cρ := cRhoImpl; cG := cGImpl; cExt := cExtImpl (P.obj x₀)
  hx₀_poly := hx₀_poly; hGint_ne := hGint_ne; hξ := isForcingFunction_impl
  hα₀ := alpha0Impl_pos; hρ₀ := rho0Impl_pos; hν := nuImpl_mem_Ioc
  hθα := thetaAlphaImpl_mem_Ioo; hθρ := thetaRhoImpl_mem_Ioo
  hφMax := one_le_searchExpandFactor n; hβ := one_lt_betaImpl
  hcρ := cRhoImpl_pos; hcG := cGImpl_pos; hcExt := cExtImpl_pos (P.obj x₀)

/-- Successful iteration step for the scaled LOG-DS variant (Section 4.2). -/
def IsScaledSuccessfulStep {P : ProblemP n m p q} (cfg : ScaledLOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) : Prop :=
  xSeq (k + 1) ∈ P.polyhedron ∧
    P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq (k + 1)) ≤
      P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k) - (cfg.ξ (αSeq k) : EReal) ∧
    (∃ φk ∈ Set.Icc (1 : ℝ) cfg.φMax, αSeq (k + 1) = φk * αSeq k) ∧ ρSeq (k + 1) = ρSeq k

/-- Definitional unfolding of `IsScaledSuccessfulStep`. -/
theorem isScaledSuccessfulStep_def {P : ProblemP n m p q} (cfg : ScaledLOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) :
    IsScaledSuccessfulStep cfg xSeq αSeq ρSeq k = (xSeq (k + 1) ∈ P.polyhedron ∧
      P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq (k + 1)) ≤
        P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k) -
          (cfg.ξ (αSeq k) : EReal) ∧
      (∃ φk ∈ Set.Icc (1 : ℝ) cfg.φMax, αSeq (k + 1) = φk * αSeq k) ∧
      ρSeq (k + 1) = ρSeq k) := rfl

/-- Unsuccessful iteration step for the scaled LOG-DS variant (Section 4.2). -/
def IsScaledUnsuccessfulStep {P : ProblemP n m p q} (cfg : ScaledLOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) : Prop :=
  xSeq (k + 1) = xSeq k ∧ (∀ d ∈ cfg.D k, xSeq k + αSeq k • d ∈ P.polyhedron →
    P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k) - (cfg.ξ (αSeq k) : EReal) <
      P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k + αSeq k • d)) ∧
    αSeq (k + 1) = cfg.θα * αSeq k ∧
    ρSeq (k + 1) = if αSeq (k + 1) ≤
        min (cfg.cρ * (ρSeq k) ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ (xSeq k)) ^ 2) then
      cfg.θρ * ρSeq k else ρSeq k

/-- Definitional unfolding of `IsScaledUnsuccessfulStep`. -/
theorem isScaledUnsuccessfulStep_def {P : ProblemP n m p q} (cfg : ScaledLOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) (k : ℕ) :
    IsScaledUnsuccessfulStep cfg xSeq αSeq ρSeq k = (xSeq (k + 1) = xSeq k ∧
      (∀ d ∈ cfg.D k, xSeq k + αSeq k • d ∈ P.polyhedron →
        P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k) -
            (cfg.ξ (αSeq k) : EReal) <
          P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k + αSeq k • d)) ∧
      αSeq (k + 1) = cfg.θα * αSeq k ∧ ρSeq (k + 1) = if αSeq (k + 1) ≤
          min (cfg.cρ * (ρSeq k) ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ (xSeq k)) ^ 2) then
        cfg.θρ * ρSeq k else ρSeq k) := rfl

/-- Predicate stating that `(xSeq, αSeq, ρSeq)` is a trajectory of the scaled LOG-DS variant. -/
def IsScaledLOGDSSeq (P : ProblemP n m p q) (cfg : ScaledLOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) : Prop :=
  (xSeq 0 = cfg.x₀ ∧ αSeq 0 = cfg.α₀ ∧ ρSeq 0 = cfg.ρ₀) ∧
    ∀ k : ℕ, IsScaledSuccessfulStep cfg xSeq αSeq ρSeq k ∨
      IsScaledUnsuccessfulStep cfg xSeq αSeq ρSeq k

/-- Definitional unfolding of `IsScaledLOGDSSeq`. -/
theorem isScaledLOGDSSeq_def (P : ProblemP n m p q) (cfg : ScaledLOGDSConfig P)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ) :
    IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq =
      ((xSeq 0 = cfg.x₀ ∧ αSeq 0 = cfg.α₀ ∧ ρSeq 0 = cfg.ρ₀) ∧
        ∀ k : ℕ, IsScaledSuccessfulStep cfg xSeq αSeq ρSeq k ∨
          IsScaledUnsuccessfulStep cfg xSeq αSeq ρSeq k) := rfl

/-- Every standard LOG-DS trajectory is a scaled LOG-DS trajectory for `cfg.toScaled`. -/
theorem IsLOGDSSeq.toScaled {P : ProblemP n m p q} {cfg : LOGDSConfig P}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}
    (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) :
    IsScaledLOGDSSeq P cfg.toScaled xSeq αSeq ρSeq := by
  refine ⟨hSeq.1, fun k ↦ ?_⟩
  rcases hSeq.step k with hsucc | hunsucc
  · left; refine ⟨hsucc.1, ?_, ⟨cfg.φ, ⟨cfg.hφ, le_rfl⟩, hsucc.2.2.1⟩, hsucc.2.2.2⟩
    simpa [LOGDSConfig.toScaled, ProblemP.scaledMeritFunction_one_eq] using hsucc.2.1
  · right; refine ⟨hunsucc.1, fun d hd hpoly ↦ ?_, hunsucc.2.2.1, ?_⟩
    · simpa [LOGDSConfig.toScaled, ProblemP.scaledMeritFunction_one_eq] using
        hunsucc.2.1 d hd hpoly
    · simpa [LOGDSConfig.toScaled] using hunsucc.2.2.2

/-- Non-vacuity witness: every `ScaledLOGDSConfig P` admits a trajectory `(xSeq, αSeq, ρSeq)`. -/
theorem exists_isScaledLOGDSSeq (P : ProblemP n m p q) (cfg : ScaledLOGDSConfig P) :
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq ρSeq : ℕ → ℝ),
      IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq := by
  classical
  let stepFn : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ :=
    fun k s ↦ if h : ∃ d ∈ cfg.D k, s.1 + s.2.1 • d ∈ P.polyhedron ∧
        P.scaledMeritFunction cfg.x₀ s.2.2 cfg.ν cfg.cExt (s.1 + s.2.1 • d) ≤
          P.scaledMeritFunction cfg.x₀ s.2.2 cfg.ν cfg.cExt s.1 - (cfg.ξ s.2.1 : EReal) then
      (s.1 + s.2.1 • h.choose, s.2.1, s.2.2) else let α' := cfg.θα * s.2.1
      (s.1, α', if α' ≤ min (cfg.cρ * s.2.2 ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ s.1) ^ 2) then
        cfg.θρ * s.2.2 else s.2.2)
  let stateSeq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ :=
    Nat.rec (cfg.x₀, cfg.α₀, cfg.ρ₀) fun k s ↦ stepFn k s
  refine ⟨fun k ↦ (stateSeq k).1, fun k ↦ (stateSeq k).2.1, fun k ↦ (stateSeq k).2.2,
    ⟨rfl, rfl, rfl⟩, fun k ↦ ?_⟩
  have hrec : stateSeq (k + 1) = stepFn k (stateSeq k) := rfl
  dsimp only [stepFn] at hrec
  by_cases h : ∃ d ∈ cfg.D k, (stateSeq k).1 + (stateSeq k).2.1 • d ∈ P.polyhedron ∧
      P.scaledMeritFunction cfg.x₀ (stateSeq k).2.2 cfg.ν cfg.cExt
          ((stateSeq k).1 + (stateSeq k).2.1 • d) ≤
        P.scaledMeritFunction cfg.x₀ (stateSeq k).2.2 cfg.ν cfg.cExt (stateSeq k).1 -
          (cfg.ξ (stateSeq k).2.1 : EReal)
  · rw [dite_eq_left h] at hrec; left
    obtain ⟨_, hpoly, hdec⟩ := h.choose_spec
    exact ⟨by dsimp; rw [hrec]; exact hpoly, by dsimp; rw [hrec]; exact hdec,
      ⟨1, ⟨le_rfl, cfg.hφMax⟩, by dsimp; rw [hrec, one_mul]⟩, by dsimp; rw [hrec]⟩
  · rw [dite_eq_right h] at hrec; right; push Not at h
    exact ⟨by dsimp; rw [hrec], fun d hd hpoly ↦ h d hd hpoly,
      by dsimp; simp [hrec], by dsimp; simp [hrec]⟩

namespace IsScaledLOGDSSeq

section Invariants

variable {P : ProblemP n m p q} {cfg : ScaledLOGDSConfig P}
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}

/-- Initial iterate equals `cfg.x₀`. -/
theorem xSeq_zero (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : xSeq 0 = cfg.x₀ := hSeq.1.1
/-- Initial step-size equals `cfg.α₀`. -/
theorem αSeq_zero (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : αSeq 0 = cfg.α₀ := hSeq.1.2.1
/-- Initial penalty-barrier parameter equals `cfg.ρ₀`. -/
theorem ρSeq_zero (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : ρSeq 0 = cfg.ρ₀ := hSeq.1.2.2
/-- Every iteration `k` is either a scaled successful or unsuccessful step. -/
theorem step (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    IsScaledSuccessfulStep cfg xSeq αSeq ρSeq k ∨
      IsScaledUnsuccessfulStep cfg xSeq αSeq ρSeq k := hSeq.2 k

/-- Every step-size `αSeq k` is strictly positive. -/
theorem αSeq_pos (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : ∀ k, 0 < αSeq k := fun k ↦ by
  induction k with
  | zero => rw [hSeq.αSeq_zero]; exact cfg.hα₀
  | succ k ih =>
    exact (hSeq.step k).elim
      (fun ⟨_, _, ⟨φk, hφk, hEq⟩, _⟩ ↦ hEq ▸ mul_pos (lt_of_lt_of_le zero_lt_one hφk.1) ih)
      fun ⟨_, _, hEq, _⟩ ↦ hEq ▸ mul_pos cfg.hθα.1 ih

/-- Every penalty-barrier parameter `ρSeq k` is strictly positive. -/
theorem ρSeq_pos (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : ∀ k, 0 < ρSeq k := fun k ↦ by
  induction k with
  | zero => rw [hSeq.ρSeq_zero]; exact cfg.hρ₀
  | succ k ih =>
    exact (hSeq.step k).elim (fun h ↦ h.2.2.2 ▸ ih) fun h ↦ by
      rw [h.2.2.2]; split_ifs <;> first | exact mul_pos cfg.hθρ.1 ih | exact ih

/-- The penalty-barrier sequence `ρSeq` is antitone. -/
theorem ρSeq_antitone (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : Antitone ρSeq :=
  antitone_nat_of_succ_le fun k ↦ (hSeq.step k).elim (fun h ↦ h.2.2.2.le) fun h ↦ by
    rw [h.2.2.2]; split_ifs <;>
      first | exact mul_le_of_le_one_left (hSeq.ρSeq_pos k).le cfg.hθρ.2.le | exact le_rfl

/-- Upper bound `ρSeq k ≤ cfg.ρ₀` for all `k`. -/
theorem ρSeq_le_ρ₀ (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) : ρSeq k ≤ cfg.ρ₀ :=
  hSeq.ρSeq_zero ▸ hSeq.ρSeq_antitone (Nat.zero_le k)

/-- Every iterate `xSeq k` lies in `P.polyhedron ∩ P.strictOmegaInt cfg.x₀`. -/
theorem xSeq_mem_inter (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) :
    ∀ k, xSeq k ∈ P.polyhedron ∧ xSeq k ∈ P.strictOmegaInt cfg.x₀ := fun k ↦ by
  induction k with
  | zero => rw [hSeq.xSeq_zero]; exact ⟨cfg.hx₀_poly, P.self_mem_strictOmegaInt cfg.x₀⟩
  | succ k ih =>
    exact (hSeq.step k).elim (fun hsucc ↦ (P.scaledMeritFunction_lt_top_iff _ _ _ _).1
      (lt_of_le_of_lt hsucc.2.1 (by
        rw [P.scaledMeritFunction_of_mem cfg.x₀ (ρSeq k) cfg.ν cfg.cExt ih.1 ih.2,
          ← EReal.coe_sub]
        exact EReal.coe_lt_top _))) fun hunsucc ↦ hunsucc.1 ▸ ih

/-- At any iterate `xSeq k`, `scaledMeritFunction` equals `(scaledMeritReal : EReal)`. -/
theorem scaledMeritFunction_xSeq_eq (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ)
    (ρ : ℝ) :
    P.scaledMeritFunction cfg.x₀ ρ cfg.ν cfg.cExt (xSeq k) =
      (P.scaledMeritReal cfg.x₀ ρ cfg.ν cfg.cExt (xSeq k) : EReal) :=
  P.scaledMeritFunction_of_mem cfg.x₀ ρ cfg.ν cfg.cExt (hSeq.xSeq_mem_inter k).1
    (hSeq.xSeq_mem_inter k).2

private theorem ne_of_sufficient_decrease (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hdec : P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq (k + 1)) ≤
      P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k) - (cfg.ξ (αSeq k) : EReal)) :
    xSeq (k + 1) ≠ xSeq k := fun heq ↦ by
  rw [heq, hSeq.scaledMeritFunction_xSeq_eq k (ρSeq k), ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hdec
  linarith [cfg.hξ.pos_of_pos (hSeq.αSeq_pos k)]

/-- Characterization of successful iterations by `k ∈ Ks xSeq`. -/
theorem successful_iff_mem_Ks (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    (P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq (k + 1)) ≤
        P.scaledMeritFunction cfg.x₀ (ρSeq k) cfg.ν cfg.cExt (xSeq k) - (cfg.ξ (αSeq k) : EReal) ∧
      (∃ φk ∈ Set.Icc (1 : ℝ) cfg.φMax, αSeq (k + 1) = φk * αSeq k) ∧
      ρSeq (k + 1) = ρSeq k) ↔ k ∈ Ks xSeq :=
  ⟨fun h ↦ hSeq.ne_of_sufficient_decrease h.1, fun hk ↦
    (hSeq.step k).elim (fun h ↦ h.2) fun h ↦ absurd h.1 hk⟩

/-- Unpacked update relations at an unsuccessful iteration `k ∈ Ku xSeq`. -/
theorem unsuccessful_of_mem_Ku (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ku xSeq) :
    xSeq (k + 1) = xSeq k ∧ αSeq (k + 1) = cfg.θα * αSeq k ∧
      ρSeq (k + 1) = if αSeq (k + 1) ≤
          min (cfg.cρ * (ρSeq k) ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ (xSeq k)) ^ 2) then
        cfg.θρ * ρSeq k else ρSeq k :=
  (hSeq.step k).elim (fun h ↦ absurd hk (hSeq.ne_of_sufficient_decrease h.2.1))
    fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Every penalty-barrier update index belongs to `Ku`: `Krho ⊆ Ku`. -/
theorem Krho_subset_Ku (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) : Krho ρSeq ⊆ Ku xSeq :=
  fun k hk ↦ by_contra fun hnot ↦ by
    have hρ_eq := ((hSeq.successful_iff_mem_Ks k).2 ((not_mem_Ku_iff_mem_Ks xSeq).1 hnot)).2.2
    rw [mem_Krho_def, hρ_eq] at hk; exact lt_irrefl _ hk

/-- Exact characterization of `Krho` for scaled trajectories. -/
theorem mem_Krho_iff (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (k : ℕ) :
    k ∈ Krho ρSeq ↔ k ∈ Ku xSeq ∧ αSeq (k + 1) ≤
      min (cfg.cρ * (ρSeq k) ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ (xSeq k)) ^ 2) :=
  ⟨fun hk ↦ let hku := hSeq.Krho_subset_Ku hk; ⟨hku, by_contra fun hnot ↦ by
    rw [mem_Krho_def, (hSeq.unsuccessful_of_mem_Ku hku).2.2, ite_eq_right hnot] at hk
    exact lt_irrefl _ hk⟩,
   fun ⟨hku, hcrit⟩ ↦ by
    rw [mem_Krho_def, (hSeq.unsuccessful_of_mem_Ku hku).2.2, ite_eq_left hcrit]
    exact mul_lt_of_lt_one_left (hSeq.ρSeq_pos k) cfg.hθρ.2⟩

/-- On `k ∈ Krho`, `ρSeq (k + 1) = cfg.θρ * ρSeq k`. -/
theorem ρSeq_succ_eq_of_mem_Krho (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Krho ρSeq) : ρSeq (k + 1) = cfg.θρ * ρSeq k :=
  let ⟨hku, hcrit⟩ := (hSeq.mem_Krho_iff k).1 hk
  by rw [(hSeq.unsuccessful_of_mem_Ku hku).2.2, ite_eq_left hcrit]

/-- Outside `Krho`, `ρSeq (k + 1) = ρSeq k`. -/
theorem ρSeq_succ_eq_of_not_mem_Krho (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∉ Krho ρSeq) : ρSeq (k + 1) = ρSeq k :=
  le_antisymm (hSeq.ρSeq_antitone (Nat.le_succ k)) (not_lt.1 hk)

/-- On `k ∈ Ku`, `αSeq (k + 1) = cfg.θα * αSeq k`. -/
theorem αSeq_succ_eq_of_mem_Ku (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Ku xSeq) : αSeq (k + 1) = cfg.θα * αSeq k :=
  (hSeq.unsuccessful_of_mem_Ku hk).2.1

/-- On `k ∈ Krho`, `αSeq k ≤ min (c_ρ * ρ_k^β) (c_g * g_min(x_k)^2) / θ_α`. -/
theorem αSeq_le_of_mem_Krho (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) {k : ℕ}
    (hk : k ∈ Krho ρSeq) :
    αSeq k ≤
      min (cfg.cρ * (ρSeq k) ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ (xSeq k)) ^ 2) / cfg.θα :=
  let ⟨hku, hcrit⟩ := (hSeq.mem_Krho_iff k).1 hk
  (le_div_iff₀' cfg.hθα.1).2 (by rwa [← hSeq.αSeq_succ_eq_of_mem_Ku hku])

end Invariants

end IsScaledLOGDSSeq

/-- Barrier blow-up for `scaledMeritReal`: under continuity and `IsCompactAssumption`, if
`u k ∈ P.polyhedron ∩ P.strictOmegaInt x₀` satisfies `∃ l ∈ P.Gint x₀, |P.ineq l (u k)| ≤ δ k`
with `δ k → 0`, then `P.scaledMeritReal x₀ ρ ν cExt (u k) → +∞`. -/
theorem ProblemP.tendsto_scaledMeritReal_atTop_of_tendsto_zero_min_abs (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hComp : P.IsCompactAssumption x₀)
    {ρ ν cExt : ℝ} (hρ : 0 < ρ) (hcExt : 0 ≤ cExt)
    {u : ℕ → EuclideanSpace ℝ (Fin n)} (hu : ∀ k, u k ∈ P.polyhedron ∩ P.strictOmegaInt x₀)
    {δ : ℕ → ℝ} (hδ_bound : ∀ k, ∃ l ∈ P.Gint x₀, |P.ineq l (u k)| ≤ δ k)
    (hδ_tend : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ P.scaledMeritReal x₀ ρ ν cExt (u k)) Filter.atTop Filter.atTop := by
  let K := P.polyhedron ∩ P.omegaInt x₀
  obtain ⟨Bf, hBf⟩ := (hComp.2.image hObj).bddBelow
  have hMg_ex : ∀ l : Fin m, ∃ Mg : ℝ, 1 ≤ Mg ∧ ∀ x ∈ K, -P.ineq l x ≤ Mg := fun l ↦ by
    obtain ⟨M0, hM0⟩ := (hComp.2.image (hIneq l).neg).bddAbove
    exact ⟨max M0 1, le_max_right _ _, fun x hx ↦ (hM0 ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  choose Mg hMg_ge hMg_le using hMg_ex
  let Mlog := ∑ l ∈ P.Gint x₀, Real.log (Mg l)
  rw [Filter.tendsto_atTop_atTop]; intro M
  let ε := Real.exp ((Bf - ρ * Mlog - M) / ρ)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hδ_tend) ε (Real.exp_pos _)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨l₀, hl₀, hle⟩ := hδ_bound k
  have hδ_lt : δ k < ε := by
    have hd := hN k hk; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self (δ k)).trans_lt hd
  have hxK : u k ∈ K := ⟨(hu k).1, P.strictOmegaInt_subset_omegaInt x₀ (hu k).2⟩
  have hpos_l₀ : 0 < -P.ineq l₀ (u k) := neg_pos.2 ((hu k).2 l₀ hl₀)
  have hlog_l₀ : Real.log (-P.ineq l₀ (u k)) ≤ (Bf - ρ * Mlog - M) / ρ :=
    (Real.log_le_iff_le_exp hpos_l₀).2 (by
      have h1 : |P.ineq l₀ (u k)| ≤ ε := (hle.trans_lt hδ_lt).le
      rwa [← abs_of_pos hpos_l₀, abs_neg])
  have hlog_erase : ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (-P.ineq l (u k)) ≤ Mlog :=
    (Finset.sum_le_sum fun l hl ↦ Real.log_le_log
      (neg_pos.2 ((hu k).2 l (Finset.mem_of_mem_erase hl))) (hMg_le l (u k) hxK)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun l _ _ ↦ Real.log_nonneg (hMg_ge l))
  have hmul : ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l (u k)) ≤ Bf - M := by
    rw [← Finset.add_sum_erase (P.Gint x₀) (fun l ↦ Real.log (-P.ineq l (u k))) hl₀]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hlog_l₀ hlog_erase) hρ.le
    have h2 : ρ * ((Bf - ρ * Mlog - M) / ρ + Mlog) = Bf - M := by field_simp [hρ.ne']; ring
    linarith
  have hBf_x : Bf ≤ P.obj (u k) := hBf ⟨u k, hxK, rfl⟩
  have hc_nn : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) :=
    mul_nonneg hcExt (div_nonneg zero_le_one (Real.rpow_nonneg hρ.le _))
  have hext1 : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l (u k)) 0) ^ ν :=
    mul_nonneg hc_nn (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
  have hext2 : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j (u k)| ^ ν :=
    mul_nonneg hc_nn (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [ProblemP.scaledMeritReal_def]; linarith

/-- Sublevel-set compactness specialized to a `ScaledLOGDSConfig`. -/
theorem isCompact_scaledSublevelSet_of_config {P : ProblemP n m p q} (cfg : ScaledLOGDSConfig P)
    (hReg : P.IsRegularProblem) (hComp : P.IsCompactAssumption cfg.x₀) {ρ : ℝ} (hρ : 0 < ρ)
    (α : ℝ) : IsCompact (P.scaledSublevelSet cfg.x₀ ρ cfg.ν cfg.cExt α) :=
  P.isCompact_scaledSublevelSet cfg.x₀ hReg.continuous_obj hReg.continuous_ineq
    hReg.continuous_eqCon hComp hρ cfg.hν cfg.hcExt.le α

private theorem scaled_infinite_Krho_of_continuous {P : ProblemP n m p q}
    {cfg : ScaledLOGDSConfig P} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}
    (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hComp : P.IsCompactAssumption cfg.x₀) :
    (Krho ρSeq).Infinite := by
  classical
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, k ∉ Krho ρSeq :=
    if hne : (Krho ρSeq).Nonempty then
      let ⟨M, hM⟩ := hfin.bddAbove
      ⟨M + 1, fun k hk hm ↦ absurd (hM hm) (not_le.2 (Nat.lt_of_succ_le hk))⟩
    else ⟨0, fun k _ hm ↦ hne ⟨k, hm⟩⟩
  let ρBar := ρSeq K₀; have hρBar_pos : 0 < ρBar := hSeq.ρSeq_pos K₀
  have hρ_const : ∀ k ≥ K₀, ρSeq k = ρBar := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hSeq.ρSeq_succ_eq_of_not_mem_Krho (hK₀ k hk), ih]
  let zSeq := fun k ↦ P.scaledMeritReal cfg.x₀ ρBar cfg.ν cfg.cExt (xSeq k)
  have hz_Ks : ∀ k ≥ K₀, k ∈ Ks xSeq → zSeq (k + 1) ≤ zSeq k - cfg.ξ (αSeq k) := fun k hk hks ↦ by
    have hsucc := ((hSeq.successful_iff_mem_Ks k).2 hks).1
    rwa [hρ_const k hk, hSeq.scaledMeritFunction_xSeq_eq (k + 1) ρBar,
      hSeq.scaledMeritFunction_xSeq_eq k ρBar, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsucc
  have hz_shift_anti : Antitone (fun d ↦ zSeq (K₀ + d)) :=
    antitone_nat_of_succ_le fun d ↦ by
      rw [← add_assoc]; by_cases hks : K₀ + d ∈ Ks xSeq
      · exact (hz_Ks _ (Nat.le_add_right K₀ d) hks).trans
          (sub_le_self _ (cfg.hξ.nonneg (hSeq.αSeq_pos _).le))
      · simp [zSeq, (hSeq.unsuccessful_of_mem_Ku ((not_mem_Ks_iff_mem_Ku xSeq).1 hks)).1]
  obtain ⟨B, hB⟩ :=
    P.bddBelow_scaledMeritReal_on_inter cfg.x₀ hObj hIneq hComp hρBar_pos cfg.hcExt.le
  have hz_tend : Filter.Tendsto zSeq Filter.atTop (nhds (⨅ d, zSeq (K₀ + d))) := by
    have hz_lim := tendsto_atTop_ciInf hz_shift_anti
      ⟨B, fun _ ⟨d, hd⟩ ↦ hd ▸ hB (xSeq (K₀ + d)) (hSeq.xSeq_mem_inter (K₀ + d))⟩
    rw [Metric.tendsto_atTop] at hz_lim ⊢; intro ε hε; obtain ⟨D, hD⟩ := hz_lim ε hε
    exact ⟨K₀ + D, fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      simpa [add_assoc] using hD (D + d) (by omega)⟩
  have hα_Ks : ∀ ε > 0, ∃ N ≥ K₀, ∀ k ≥ N, k ∈ Ks xSeq → αSeq k < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ :=
      (Metric.tendsto_atTop.1 hz_tend) (cfg.ξ ε / 2) (half_pos (cfg.hξ.pos_of_pos hε))
    refine ⟨max K₀ N₀, le_max_left _ _, fun k hk hks ↦ ?_⟩
    have hkN : N₀ ≤ k := (le_max_right K₀ N₀).trans hk
    have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hN₀ k hkN)
    have h2 := abs_lt.1 (by simpa [Real.dist_eq] using hN₀ (k + 1) (hkN.trans (Nat.le_succ k)))
    have hξ_lt : cfg.ξ (αSeq k) < cfg.ξ ε := by
      have hsub := hz_Ks k ((le_max_left K₀ N₀).trans hk) hks; linarith
    by_contra hle; push Not at hle
    linarith [cfg.hξ.monotoneOn (Set.mem_Ici.2 hε.le) (Set.mem_Ici.2 (hSeq.αSeq_pos k).le) hle]
  have hKu_inf : (Ku xSeq).Infinite := by
    by_contra hKu_fin; rw [Set.not_infinite] at hKu_fin
    obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ∀ k ≥ K₁, k ∈ Ks xSeq :=
      if hne : (Ku xSeq).Nonempty then
        let ⟨M, hM⟩ := hKu_fin.bddAbove
        ⟨M + 1, fun k hk ↦ (not_mem_Ku_iff_mem_Ks xSeq).1 fun hm ↦
          absurd (hM hm) (not_le.2 (Nat.lt_of_succ_le hk))⟩
      else ⟨0, fun k _ ↦ (not_mem_Ku_iff_mem_Ks xSeq).1 fun hm ↦ hne ⟨k, hm⟩⟩
    have hα_mono : ∀ d : ℕ, αSeq K₁ ≤ αSeq (K₁ + d) := fun d ↦ by
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        obtain ⟨φk, hφk, hEq⟩ :=
          ((hSeq.successful_iff_mem_Ks (K₁ + d)).2 (hK₁ _ (Nat.le_add_right K₁ d))).2.1
        rw [← add_assoc, hEq]; exact ih.trans (le_mul_of_one_le_left (hSeq.αSeq_pos _).le hφk.1)
    obtain ⟨N, -, hN⟩ := hα_Ks (αSeq K₁) (hSeq.αSeq_pos K₁)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left K₁ N)
    have hge : αSeq K₁ ≤ αSeq (max K₁ N) := hd ▸ hα_mono d
    linarith [hN (max K₁ N) (le_max_right K₁ N) (hK₁ _ (le_max_left K₁ N))]
  have hφ_pos : 0 < cfg.φMax := lt_of_lt_of_le zero_lt_one cfg.hφMax
  have hα_tend : Filter.Tendsto αSeq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; let ε' := ε / 2; have hε' : 0 < ε' := half_pos hε
    obtain ⟨N₁, -, hN₁⟩ := hα_Ks (ε' / cfg.φMax) (div_pos hε' hφ_pos)
    have hbound : ∀ d : ℕ, αSeq (N₁ + d) ≤ max (cfg.θα ^ d * αSeq N₁) ε' := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc]; by_cases hks : N₁ + d ∈ Ks xSeq
        · obtain ⟨φk, hφk, hEq⟩ := ((hSeq.successful_iff_mem_Ks (N₁ + d)).2 hks).2.1
          have hlt := hN₁ (N₁ + d) (Nat.le_add_right N₁ d) hks
          have hmul : αSeq (N₁ + d + 1) ≤ ε' := by
            rw [hEq]; calc φk * αSeq (N₁ + d) ≤ cfg.φMax * αSeq (N₁ + d) :=
                  mul_le_mul_of_nonneg_right hφk.2 (hSeq.αSeq_pos _).le
              _ ≤ cfg.φMax * (ε' / cfg.φMax) := mul_le_mul_of_nonneg_left hlt.le hφ_pos.le
              _ = ε' := mul_div_cancel₀ _ hφ_pos.ne'
          exact hmul.trans (le_max_right _ _)
        · rw [hSeq.αSeq_succ_eq_of_mem_Ku ((not_mem_Ks_iff_mem_Ku xSeq).1 hks)]
          have h1 := mul_le_mul_of_nonneg_left ih cfg.hθα.1.le
          rw [mul_max_of_nonneg _ _ cfg.hθα.1.le] at h1
          have h3 : cfg.θα * (cfg.θα ^ d * αSeq N₁) = cfg.θα ^ (d + 1) * αSeq N₁ := by ring
          exact h1.trans (by
            rw [h3]; exact max_le_max le_rfl (mul_le_of_le_one_left hε'.le cfg.hθα.2.le))
    have hpow : Filter.Tendsto (fun d : ℕ ↦ cfg.θα ^ d * αSeq N₁) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cfg.hθα.1.le cfg.hθα.2).mul_const (αSeq N₁)
    obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.1 hpow) ε' hε'; refine ⟨N₁ + D, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hd_lt := hD (D + d) (Nat.le_add_right D d)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg cfg.hθα.1.le _) (hSeq.αSeq_pos N₁).le)] at hd_lt
    have hle : αSeq (N₁ + D + d) ≤ ε' := by
      rw [add_assoc]; exact (hbound (D + d)).trans (max_le hd_lt.le le_rfl)
    have hhalf : ε' < ε := half_lt_self hε
    rw [Real.dist_eq, sub_zero, abs_of_pos (hSeq.αSeq_pos _)]; linarith
  have hα_succ_tend : Filter.Tendsto (fun k ↦ αSeq (k + 1)) Filter.atTop (nhds 0) :=
    hα_tend.comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hα_succ_tend) (cfg.cρ * ρBar ^ cfg.β)
    (mul_pos cfg.hcρ (Real.rpow_pos_of_pos hρBar_pos cfg.β))
  have hfreq_Ku : ∃ᶠ k in Filter.atTop, k ∈ Ku xSeq ∧ max K₀ N₂ ≤ k :=
    Filter.frequently_atTop.2 fun N ↦
      let ⟨k, hkm, hkgt⟩ := hKu_inf.exists_gt (max N (max K₀ N₂))
      ⟨k, le_trans (le_max_left _ _) hkgt.le, hkm, le_trans (le_max_right _ _) hkgt.le⟩
  obtain ⟨σ, hσ_mono, hσ⟩ := Filter.extraction_of_frequently_atTop hfreq_Ku
  have hg_bound : ∀ j : ℕ, ∃ l ∈ P.Gint cfg.x₀,
      |P.ineq l (xSeq (σ j))| ≤ Real.sqrt (αSeq (σ j + 1) / cfg.cG) := fun j ↦ by
    have hge_K₀ := (le_max_left K₀ N₂).trans (hσ j).2
    have hnot_crit : ¬ αSeq (σ j + 1) ≤
        min (cfg.cρ * (ρSeq (σ j)) ^ cfg.β) (cfg.cG * (P.gMin cfg.x₀ (xSeq (σ j))) ^ 2) :=
      fun hcrit ↦ hK₀ (σ j) hge_K₀ ((hSeq.mem_Krho_iff (σ j)).2 ⟨(hσ j).1, hcrit⟩)
    rw [not_le, hρ_const (σ j) hge_K₀] at hnot_crit
    have hα_lt_pow : αSeq (σ j + 1) < cfg.cρ * ρBar ^ cfg.β := by
      have hd := hN₂ (σ j) ((le_max_right K₀ N₂).trans (hσ j).2)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hSeq.αSeq_pos _)] at hd
    have hg_sq_lt : (P.gMin cfg.x₀ (xSeq (σ j))) ^ 2 < αSeq (σ j + 1) / cfg.cG :=
      (min_lt_iff.1 hnot_crit).elim (fun hlt ↦ by linarith) fun hlt ↦ (lt_div_iff₀' cfg.hcG).2 hlt
    obtain ⟨l, hl, hEq⟩ := P.exists_eq_gMin cfg.hGint_ne (xSeq (σ j))
    exact ⟨l, hl, hEq.symm ▸ (by
      rw [← Real.sqrt_sq (P.gMin_nonneg cfg.x₀ (xSeq (σ j)))]; exact Real.sqrt_le_sqrt hg_sq_lt.le)⟩
  have hδ_tend : Filter.Tendsto (fun j ↦ Real.sqrt (αSeq (σ j + 1) / cfg.cG))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun j ↦ αSeq (σ j + 1) / cfg.cG) Filter.atTop (nhds 0) := by
      simpa using (hα_succ_tend.comp hσ_mono.tendsto_atTop).div_const cfg.cG
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsub
  have hblow := P.tendsto_scaledMeritReal_atTop_of_tendsto_zero_min_abs cfg.x₀ hObj hIneq hComp
    (ν := cfg.ν) hρBar_pos cfg.hcExt.le (fun j ↦ hSeq.xSeq_mem_inter (σ j)) hg_bound hδ_tend
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop_atTop.1 hblow) (zSeq K₀ + 1)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((le_max_left K₀ N₂).trans (hσ J).2)
  have hle_z₀ : zSeq (σ J) ≤ zSeq K₀ := by simpa [← hd] using hz_shift_anti (Nat.zero_le d)
  linarith [hJ J le_rfl]

/-- Penalty-barrier convergence for the scaled LOG-DS variant (Section 4.2) under continuity of
`P.obj` and `P.ineq` and `P.IsCompactAssumption cfg.x₀`: `Krho ρSeq` is infinite, `ρSeq → 0`,
and `αSeq → 0` along `Krho ρSeq`. -/
theorem scaled_convergence_eps_of_continuous {P : ProblemP n m p q} {cfg : ScaledLOGDSConfig P}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}
    (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hComp : P.IsCompactAssumption cfg.x₀) :
    (Krho ρSeq).Infinite ∧ Filter.Tendsto ρSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto αSeq (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) := by
  have hKrho_inf := scaled_infinite_Krho_of_continuous hSeq hObj hIneq hComp
  have hρ_lim : Filter.Tendsto ρSeq Filter.atTop (nhds 0) := by
    obtain ⟨τ, hτ_mono, hτ⟩ := Filter.extraction_of_frequently_atTop
      (Filter.frequently_atTop.2 fun N ↦
        let ⟨k, hkm, hkgt⟩ := hKrho_inf.exists_gt N; ⟨k, hkgt.le, hkm⟩)
    have hρ_pow : ∀ j : ℕ, ρSeq (τ j + 1) ≤ cfg.θρ ^ (j + 1) * cfg.ρ₀ := fun j ↦ by
      induction j with
      | zero =>
        rw [pow_one, hSeq.ρSeq_succ_eq_of_mem_Krho (hτ 0)]
        exact mul_le_mul_of_nonneg_left (hSeq.ρSeq_le_ρ₀ (τ 0)) cfg.hθρ.1.le
      | succ j ih =>
        have hle := (hSeq.ρSeq_antitone (hτ_mono (Nat.lt_succ_self j))).trans ih
        rw [hSeq.ρSeq_succ_eq_of_mem_Krho (hτ (j + 1)), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hle cfg.hθρ.1.le
    have hpow_lim :
        Filter.Tendsto (fun j : ℕ ↦ cfg.θρ ^ (j + 1) * cfg.ρ₀) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one cfg.hθρ.1.le cfg.hθρ.2
      simpa using (h0.comp (Filter.tendsto_add_atTop_nat 1)).mul_const cfg.ρ₀
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hpow_lim) ε hε
    refine ⟨τ J + 1, fun k hk ↦ ?_⟩
    have hd := hJ J le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg cfg.hθρ.1.le _) cfg.hρ₀.le)] at hd
    rw [Real.dist_eq, sub_zero, abs_of_pos (hSeq.ρSeq_pos k)]
    linarith [hSeq.ρSeq_antitone hk, hρ_pow J]
  have hβ_pos : 0 < cfg.β := lt_trans zero_lt_one cfg.hβ
  have hα_lim : Filter.Tendsto αSeq (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) := by
    have hrpow : Filter.Tendsto (fun k ↦ (ρSeq k) ^ cfg.β) Filter.atTop (nhds 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ cfg.β) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hβ_pos.le
      simpa [Function.comp_def, Real.zero_rpow hβ_pos.ne'] using (hc.tendsto 0).comp hρ_lim
    have hlim : Filter.Tendsto (fun k ↦ cfg.cρ * (ρSeq k) ^ cfg.β / cfg.θα) Filter.atTop
        (nhds 0) := by simpa using (hrpow.const_mul cfg.cρ).div_const cfg.θα
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim.mono_left inf_le_left) (Eventually.of_forall fun k ↦ (hSeq.αSeq_pos k).le) ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (Krho ρSeq))] with k hk
    exact (hSeq.αSeq_le_of_mem_Krho hk).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) cfg.hθα.1.le)
  exact ⟨hKrho_inf, hρ_lim, hα_lim⟩

/-- Penalty-barrier convergence for the scaled LOG-DS variant (Section 4.2) under
`P.IsCompactAssumption cfg.x₀` and `P.IsRegularProblem`. -/
theorem scaled_convergence_eps {P : ProblemP n m p q} {cfg : ScaledLOGDSConfig P}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}
    (hSeq : IsScaledLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem) :
    (Krho ρSeq).Infinite ∧ Filter.Tendsto ρSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto αSeq (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) (nhds 0) :=
  scaled_convergence_eps_of_continuous hSeq hReg.continuous_obj hReg.continuous_ineq hComp

end ScaledAlgorithm

/-! ### 3. Section 5.2.1 Constraint Violation and Performance / Data Profiles -/

section Profiles

variable {n m p q : ℕ}

/-- Nonlinear constraint violation `c(x) = ∑ l, max (g_l x) 0 + ∑ j, |h_j x|` in Section 5.2.1. -/
def ProblemP.constraintViolation (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ l : Fin m, max (P.ineq l x) 0) + ∑ j : Fin p, |P.eqCon j x|

/-- Definitional unfolding of `ProblemP.constraintViolation`. -/
theorem ProblemP.constraintViolation_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.constraintViolation x =
      (∑ l : Fin m, max (P.ineq l x) 0) + ∑ j : Fin p, |P.eqCon j x| := rfl

/-- Nonnegativity of `ProblemP.constraintViolation`. -/
theorem ProblemP.constraintViolation_nonneg (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.constraintViolation x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Vanishing of `ProblemP.constraintViolation` is equivalent to nonlinear constraint
satisfaction. -/
theorem ProblemP.constraintViolation_eq_zero_iff (P : ProblemP n m p q)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.constraintViolation x = 0 ↔ (∀ l, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) := by
  unfold ProblemP.constraintViolation
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ le_max_right (P.ineq l x) 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (P.eqCon j x))]
  simp

/-- For `x ∈ P.polyhedron`, `P.constraintViolation x = 0 ↔ P.IsFeasible x`. -/
theorem ProblemP.constraintViolation_eq_zero_iff_feasible (P : ProblemP n m p q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.polyhedron) :
    P.constraintViolation x = 0 ↔ P.IsFeasible x := by
  rw [P.constraintViolation_eq_zero_iff, P.isFeasible_iff]
  exact ⟨fun ⟨hi, he⟩ ↦ ⟨hx, hi, he⟩, fun ⟨_, hi, he⟩ ↦ ⟨hi, he⟩⟩

/-- Moré–Wild convergence test `(1 - τ) * (fM - fL) ≤ fM - fx` from Section 5.2.1. -/
def passesConvergenceTest (fM fL τ fx : ℝ) : Prop := (1 - τ) * (fM - fL) ≤ fM - fx

/-- Definitional unfolding of `passesConvergenceTest`. -/
theorem passesConvergenceTest_def (fM fL τ fx : ℝ) :
    passesConvergenceTest fM fL τ fx = ((1 - τ) * (fM - fL) ≤ fM - fx) := rfl

/-- Logical equivalence unfolding `passesConvergenceTest`. -/
@[simp, grind =] theorem passesConvergenceTest_iff (fM fL τ fx : ℝ) :
    passesConvergenceTest fM fL τ fx ↔ (1 - τ) * (fM - fL) ≤ fM - fx := Iff.rfl

/-- Passing the convergence test is monotone with respect to decreasing objective value `fx`. -/
theorem passesConvergenceTest_of_le {fM fL τ fx₁ fx₂ : ℝ} (hfx : fx₁ ≤ fx₂)
    (hpass : passesConvergenceTest fM fL τ fx₂) : passesConvergenceTest fM fL τ fx₁ := by
  rw [passesConvergenceTest_iff] at hpass ⊢; linarith

/-- Passing the convergence test is monotone in the tolerance `τ` when `fL ≤ fM`. -/
theorem passesConvergenceTest_mono_tol {fM fL τ₁ τ₂ fx : ℝ} (hf : fL ≤ fM) (hτ : τ₁ ≤ τ₂)
    (hpass : passesConvergenceTest fM fL τ₁ fx) : passesConvergenceTest fM fL τ₂ fx := by
  rw [passesConvergenceTest_iff] at hpass ⊢
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hτ 1) (sub_nonneg.2 hf)).trans hpass

/-- The best value `fL` passes the convergence test whenever `0 ≤ τ` and `fL ≤ fM`. -/
theorem passesConvergenceTest_self_best {fM fL τ : ℝ} (hf : fL ≤ fM) (hτ : 0 ≤ τ) :
    passesConvergenceTest fM fL τ fL := by rw [passesConvergenceTest_iff]; nlinarith

/-- Dolan–Moré performance profile `ρ_s(α)` of solver `s`. -/
def performanceProfile {Problem Solver : Type*} (problems : Finset Problem)
    (solvers : Finset Solver) (t : Problem → Solver → WithTop ℝ) (s : Solver) (α : ℝ) : ℝ := by
  classical
  exact if h : problems.Nonempty ∧ solvers.Nonempty then
    ((problems.filter fun p ↦ match t p s, solvers.inf' h.2 (t p) with
      | (v : ℝ), (b : ℝ) => 0 < b ∧ v / b ≤ α | _, _ => False).card : ℝ) / (problems.card : ℝ)
  else 0

/-- Definitional unfolding of `performanceProfile`. -/
theorem performanceProfile_def {Problem Solver : Type*} (problems : Finset Problem)
    (solvers : Finset Solver) (t : Problem → Solver → WithTop ℝ) (s : Solver) (α : ℝ) :
    performanceProfile problems solvers t s α = (by
      classical
      exact if h : problems.Nonempty ∧ solvers.Nonempty then
        ((problems.filter fun p ↦ match t p s, solvers.inf' h.2 (t p) with
          | (v : ℝ), (b : ℝ) => 0 < b ∧ v / b ≤ α | _, _ => False).card : ℝ) /
          (problems.card : ℝ)
      else 0) := rfl

/-- `0 ≤ performanceProfile problems solvers t s α`. -/
theorem performanceProfile_nonneg {Problem Solver : Type*} (problems : Finset Problem)
    (solvers : Finset Solver) (t : Problem → Solver → WithTop ℝ) (s : Solver) (α : ℝ) :
    0 ≤ performanceProfile problems solvers t s α := by
  classical
  unfold performanceProfile
  split_ifs <;> first | exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) | exact le_rfl

/-- `performanceProfile problems solvers t s α ≤ 1`. -/
theorem performanceProfile_le_one {Problem Solver : Type*} (problems : Finset Problem)
    (solvers : Finset Solver) (t : Problem → Solver → WithTop ℝ) (s : Solver) (α : ℝ) :
    performanceProfile problems solvers t s α ≤ 1 := by
  classical
  unfold performanceProfile
  split_ifs
  · exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
  · exact zero_le_one

/-- `performanceProfile problems solvers t s` is monotone in the ratio `α`. -/
theorem monotone_performanceProfile {Problem Solver : Type*} (problems : Finset Problem)
    (solvers : Finset Solver) (t : Problem → Solver → WithTop ℝ) (s : Solver) :
    Monotone (performanceProfile problems solvers t s) := by
  classical
  intro α₁ α₂ hα; unfold performanceProfile; split_ifs with h
  · refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun p hp ↦ ?_))
      (Nat.cast_nonneg _)
    simp only [Finset.mem_filter] at hp ⊢; refine ⟨hp.1, ?_⟩
    cases hts : t p s <;> cases hinf : solvers.inf' h.2 (t p) <;> simp only [hts, hinf] at hp ⊢
    all_goals first | exact hp.2 | exact ⟨hp.2.1, hp.2.2.trans hα⟩
  · exact le_rfl

/-- When `s ∈ solvers`, `performanceProfile` vanishes for `α < 1`. -/
theorem performanceProfile_eq_zero_of_lt_one {Problem Solver : Type*}
    (problems : Finset Problem) (solvers : Finset Solver)
    (t : Problem → Solver → WithTop ℝ) {s : Solver} (hs : s ∈ solvers) {α : ℝ} (hα : α < 1) :
    performanceProfile problems solvers t s α = 0 := by
  classical
  unfold performanceProfile; split_ifs with h
  · rw [div_eq_zero_iff]; left; norm_cast
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; simp only [Finset.mem_filter] at hp
    have hle := Finset.inf'_le (t p) hs
    cases hts : t p s with
    | top => simp [hts] at hp
    | coe v =>
      cases hinf : solvers.inf' h.2 (t p) with
      | top => simp [hts, hinf] at hp
      | coe b =>
        simp only [hts, hinf] at hp hle
        have h1 : 1 ≤ v / b := (one_le_div hp.2.1).2 (WithTop.coe_le_coe.1 hle)
        linarith [hp.2.2]
  · rfl

/-- Moré–Wild data profile `d_s(κ)` of solver `s` over finite problem set `problems`. -/
def dataProfile {Problem Solver : Type*} (problems : Finset Problem)
    (t : Problem → Solver → WithTop ℝ) (dim : Problem → ℕ) (s : Solver) (κ : ℝ) : ℝ := by
  classical
  exact if problems.Nonempty then
    ((problems.filter fun p ↦ match t p s with
      | (v : ℝ) => v ≤ κ * ((dim p : ℝ) + 1) | ⊤ => False).card : ℝ) / (problems.card : ℝ)
  else 0

/-- Definitional unfolding of `dataProfile`. -/
theorem dataProfile_def {Problem Solver : Type*} (problems : Finset Problem)
    (t : Problem → Solver → WithTop ℝ) (dim : Problem → ℕ) (s : Solver) (κ : ℝ) :
    dataProfile problems t dim s κ = (by
      classical
      exact if problems.Nonempty then
        ((problems.filter fun p ↦ match t p s with
          | (v : ℝ) => v ≤ κ * ((dim p : ℝ) + 1) | ⊤ => False).card : ℝ) / (problems.card : ℝ)
      else 0) := rfl

/-- `0 ≤ dataProfile problems t dim s κ`. -/
theorem dataProfile_nonneg {Problem Solver : Type*} (problems : Finset Problem)
    (t : Problem → Solver → WithTop ℝ) (dim : Problem → ℕ) (s : Solver) (κ : ℝ) :
    0 ≤ dataProfile problems t dim s κ := by
  classical
  unfold dataProfile
  split_ifs <;> first | exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) | exact le_rfl

/-- `dataProfile problems t dim s κ ≤ 1`. -/
theorem dataProfile_le_one {Problem Solver : Type*} (problems : Finset Problem)
    (t : Problem → Solver → WithTop ℝ) (dim : Problem → ℕ) (s : Solver) (κ : ℝ) :
    dataProfile problems t dim s κ ≤ 1 := by
  classical
  unfold dataProfile
  split_ifs
  · exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
  · exact zero_le_one

/-- `dataProfile problems t dim s` is monotone in the simplex-gradient budget `κ`. -/
theorem monotone_dataProfile {Problem Solver : Type*} (problems : Finset Problem)
    (t : Problem → Solver → WithTop ℝ) (dim : Problem → ℕ) (s : Solver) :
    Monotone (dataProfile problems t dim s) := by
  classical
  intro κ₁ κ₂ hκ; unfold dataProfile; split_ifs
  · refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun p hp ↦ ?_))
      (Nat.cast_nonneg _)
    simp only [Finset.mem_filter] at hp ⊢; refine ⟨hp.1, ?_⟩
    cases hts : t p s <;> simp only [hts] at hp ⊢
    · exact hp.2
    · exact hp.2.trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  · exact le_rfl

end Profiles

/-! ### 4. Section 5.3.1–5.3.2 Linear Constraint Normalization and Householder Matrices -/

section LinearScalingAndHouseholder

variable {n m p q : ℕ}

/-- Normalize each linear constraint `⟪a_i, x⟫ ≤ b_i` by `‖a_i‖⁻¹` as in Section 5.3.1. -/
def ProblemP.normalizeLinearConstraints (P : ProblemP n m p q) : ProblemP n m p q :=
  { P with linA := fun i ↦ ‖P.linA i‖⁻¹ • P.linA i, linB := fun i ↦ ‖P.linA i‖⁻¹ * P.linB i }

/-- Definitional unfolding of `ProblemP.normalizeLinearConstraints`. -/
theorem ProblemP.normalizeLinearConstraints_def (P : ProblemP n m p q) :
    P.normalizeLinearConstraints =
      { P with linA := fun i ↦ ‖P.linA i‖⁻¹ • P.linA i, linB := fun i ↦ ‖P.linA i‖⁻¹ * P.linB i } :=
  rfl

/-- Every normalized linear constraint row has unit Euclidean norm when `P.linA i ≠ 0`. -/
theorem ProblemP.norm_normalizeLinearConstraints_linA (P : ProblemP n m p q)
    (hA : ∀ i, P.linA i ≠ 0) (i : Fin q) : ‖P.normalizeLinearConstraints.linA i‖ = 1 := by
  dsimp [ProblemP.normalizeLinearConstraints]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hA i))]

/-- Normalizing nonzero linear constraints preserves `P.polyhedron`. -/
theorem ProblemP.polyhedron_normalizeLinearConstraints (P : ProblemP n m p q)
    (hA : ∀ i, P.linA i ≠ 0) : P.normalizeLinearConstraints.polyhedron = P.polyhedron := by
  ext x; simp only [ProblemP.mem_polyhedron_iff, ProblemP.normalizeLinearConstraints]
  exact forall_congr' fun i ↦ by
    rw [real_inner_smul_left]; exact mul_le_mul_iff_right₀ (inv_pos.2 (norm_pos_iff.2 (hA i)))

/-- Normalizing nonzero linear constraints preserves `P.activeSet x`. -/
theorem ProblemP.activeSet_normalizeLinearConstraints (P : ProblemP n m p q)
    (hA : ∀ i, P.linA i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    P.normalizeLinearConstraints.activeSet x = P.activeSet x := by
  ext i; simp only [ProblemP.mem_activeSet_iff, ProblemP.normalizeLinearConstraints]
  rw [real_inner_smul_left]; exact mul_right_inj' (inv_ne_zero (norm_ne_zero_iff.2 (hA i)))

/-- Normalizing nonzero linear constraints preserves `P.tangentCone x`. -/
theorem ProblemP.tangentCone_normalizeLinearConstraints (P : ProblemP n m p q)
    (hA : ∀ i, P.linA i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    P.normalizeLinearConstraints.tangentCone x = P.tangentCone x := by
  ext d; rw [ProblemP.mem_tangentCone_iff, ProblemP.mem_tangentCone_iff,
    P.activeSet_normalizeLinearConstraints hA x]
  refine forall₂_congr fun i _ ↦ ?_; dsimp [ProblemP.normalizeLinearConstraints]
  have hpos : 0 < ‖P.linA i‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hA i)); rw [real_inner_smul_left]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hpos,
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩

/-- Normalizing nonzero linear constraints preserves feasibility. -/
theorem ProblemP.isFeasible_normalizeLinearConstraints (P : ProblemP n m p q)
    (hA : ∀ i, P.linA i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    P.normalizeLinearConstraints.IsFeasible x ↔ P.IsFeasible x := by
  simp only [ProblemP.isFeasible_iff, P.polyhedron_normalizeLinearConstraints hA]; rfl

/-- Householder matrix `I - 2 * v vᵀ` from Section 5.3.2. -/
def householderMatrix (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • Matrix.of (fun i j ↦ v i * v j)

/-- Definitional unfolding of `householderMatrix`. -/
theorem householderMatrix_def (v : EuclideanSpace ℝ (Fin n)) :
    householderMatrix v = 1 - (2 : ℝ) • Matrix.of (fun i j ↦ v i * v j) := rfl

/-- Normalized Householder matrix: `I` if `v = 0`, and `householderMatrix (‖v‖⁻¹ • v)` otherwise. -/
def householderMatrixNormalized (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  if v = 0 then 1 else householderMatrix (‖v‖⁻¹ • v)

/-- Definitional unfolding of `householderMatrixNormalized`. -/
theorem householderMatrixNormalized_def (v : EuclideanSpace ℝ (Fin n)) :
    householderMatrixNormalized v =
      if v = 0 then 1 else householderMatrix (‖v‖⁻¹ • v) := rfl

/-- Every Householder matrix `householderMatrix v` is symmetric (`Hᵀ = H`). -/
theorem householderMatrix_isSymm (v : EuclideanSpace ℝ (Fin n)) : (householderMatrix v).IsSymm := by
  ext i j; simp [householderMatrix, Matrix.one_apply, eq_comm, mul_comm]

/-- Every normalized Householder matrix is symmetric. -/
theorem householderMatrixNormalized_isSymm (v : EuclideanSpace ℝ (Fin n)) :
    (householderMatrixNormalized v).IsSymm := by
  unfold householderMatrixNormalized
  split_ifs <;> first | exact Matrix.isSymm_one | exact householderMatrix_isSymm _

private theorem sum_sq_eq_norm_sq (v : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin n, v k * v k) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]

/-- Explicit square formula `H * H = 1 + (4 * (‖v‖ ^ 2 - 1)) • v vᵀ`. -/
theorem householderMatrix_mul_self_eq (v : EuclideanSpace ℝ (Fin n)) :
    householderMatrix v * householderMatrix v =
      1 + (4 * (‖v‖ ^ 2 - 1)) • Matrix.of (fun i j ↦ v i * v j) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j ↦ v i * v j)
  have hMM : M * M = (‖v‖ ^ 2) • M := by
    ext i j; rw [Matrix.mul_apply]; simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ k : Fin n, (v i * v k) * (v k * v j) = (v i * v j) * ∑ k : Fin n, v k * v k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, sum_sq_eq_norm_sq]; ring
  change (1 - (2 : ℝ) • M) * (1 - (2 : ℝ) • M) = 1 + (4 * (‖v‖ ^ 2 - 1)) • M
  rw [sub_mul, mul_sub, mul_sub]
  simp only [one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, hMM]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- When `‖v‖ = 1`, `householderMatrix v * householderMatrix v = 1`. -/
theorem householderMatrix_mul_self {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    householderMatrix v * householderMatrix v = 1 := by rw [householderMatrix_mul_self_eq, hv]; simp

/-- When `‖v‖ = 1`, `(householderMatrix v)ᵀ * householderMatrix v = 1`. -/
theorem householderMatrix_transpose_mul_self {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (householderMatrix v)ᵀ * householderMatrix v = 1 := by
  rw [(householderMatrix_isSymm v).eq, householderMatrix_mul_self hv]

/-- For every `v`, `householderMatrixNormalized v` is an involution. -/
theorem householderMatrixNormalized_mul_self (v : EuclideanSpace ℝ (Fin n)) :
    householderMatrixNormalized v * householderMatrixNormalized v = 1 := by
  unfold householderMatrixNormalized; split_ifs with hv
  · exact one_mul 1
  · exact householderMatrix_mul_self (norm_smul_inv_norm hv)

/-- For every `v`, `householderMatrixNormalized v` is orthogonal. -/
theorem householderMatrixNormalized_transpose_mul_self (v : EuclideanSpace ℝ (Fin n)) :
    (householderMatrixNormalized v)ᵀ * householderMatrixNormalized v = 1 := by
  rw [(householderMatrixNormalized_isSymm v).eq, householderMatrixNormalized_mul_self]

/-- Unit-norm Householder matrices preserve Euclidean norms. -/
theorem householderMatrix_norm_mulVec {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (householderMatrix v *ᵥ x)‖ = ‖x‖ := by
  let y : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (householderMatrix v *ᵥ x)
  rw [← sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)]
  have hy_sq : ‖y‖ ^ 2 = dotProduct (householderMatrix v *ᵥ x) (householderMatrix v *ᵥ x) := by
    rw [← sum_sq_eq_norm_sq y]; rfl
  have hx_sq : ‖x‖ ^ 2 = dotProduct x x := by rw [← sum_sq_eq_norm_sq x]; rfl
  rw [hy_sq, hx_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, householderMatrix_transpose_mul_self hv, Matrix.one_mulVec]

/-- Normalized Householder matrices preserve Euclidean norms for every `v`. -/
theorem householderMatrixNormalized_norm_mulVec (v x : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (householderMatrixNormalized v *ᵥ x)‖ = ‖x‖ := by
  unfold householderMatrixNormalized; split_ifs with hv
  · simp [Matrix.one_mulVec]
  · exact householderMatrix_norm_mulVec (norm_smul_inv_norm hv) x

/-- Coordinate preservation: if `v i = 0`, then `householderMatrix v` fixes `Pi.single i 1`. -/
theorem householderMatrix_mulVec_single_of_eq_zero {v : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hvi : v i = 0) : householderMatrix v *ᵥ (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  ext k; rw [Matrix.mulVec, dotProduct]
  simp [householderMatrix, Matrix.one_apply, Pi.single_apply, hvi]

/-- Coordinate preservation on `EuclideanSpace`: if `v i = 0`, then `householderMatrix v` fixes
`EuclideanSpace.single i 1`. -/
theorem householderMatrix_mulVec_euclideanSingle_of_eq_zero {v : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hvi : v i = 0) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm
        (householderMatrix v *ᵥ (EuclideanSpace.single i (1 : ℝ))) =
      EuclideanSpace.single i (1 : ℝ) := by
  ext k
  have hfun : ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) =
      Pi.single i (1 : ℝ) := funext fun j ↦ by simp [PiLp.single_apply, Pi.single_apply]
  change (householderMatrix v *ᵥ ((EuclideanSpace.single i (1 : ℝ)) : Fin n → ℝ)) k =
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) k
  rw [hfun, householderMatrix_mulVec_single_of_eq_zero hvi]

/-- Normalized coordinate preservation: if `v i = 0`, then `householderMatrixNormalized v` fixes
`Pi.single i 1`. -/
theorem householderMatrixNormalized_mulVec_single_of_eq_zero {v : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hvi : v i = 0) :
    householderMatrixNormalized v *ᵥ (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  unfold householderMatrixNormalized
  split_ifs <;> first | exact Matrix.one_mulVec _ |
    exact householderMatrix_mulVec_single_of_eq_zero (by simp [hvi])

/-- Without unit normalization (`v ≠ 0` and `‖v‖ ≠ 1`), `householderMatrix v` is never
orthogonal (`Hᵀ * H ≠ 1`). -/
theorem householderMatrix_transpose_mul_self_ne_one {v : EuclideanSpace ℝ (Fin n)}
    (hv_ne : v ≠ 0) (hv_norm : ‖v‖ ≠ 1) :
    (householderMatrix v)ᵀ * householderMatrix v ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hv_ne (by ext i; exact hnot i)
  have hsq_ne : ‖v‖ ^ 2 - 1 ≠ 0 := fun hz ↦ hv_norm (by nlinarith [norm_nonneg v])
  intro heq; have hent := congr_fun (congr_fun heq i) i
  rw [(householderMatrix_isSymm v).eq, householderMatrix_mul_self_eq] at hent
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.one_apply, ↓reduceIte] at hent
  have hmul : 4 * (‖v‖ ^ 2 - 1) * (v i * v i) = 0 := by linarith
  rcases mul_eq_zero.1 hmul with h4 | hvv
  · exact hsq_ne (by linarith)
  · exact hi (mul_self_eq_zero.1 hvv)

/-- Explicit 2-dimensional counterexample `v = (1/2, 0)` showing unit normalization is needed for
orthogonality in Section 5.3.2. -/
theorem householderMatrix_two_half_not_orthogonal :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    (householderMatrix v)ᵀ * householderMatrix v ≠ 1 := by
  intro v
  refine householderMatrix_transpose_mul_self_ne_one (fun h ↦ by
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [v] at h0) (fun h ↦ by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← sum_sq_eq_norm_sq v, Fin.sum_univ_two] at hsq; norm_num [v] at hsq)

end LinearScalingAndHouseholder

/-! ### 5. Compiled-Source Erratum Counterexample for `\eqref{eq:grad_Z}` -/

section ErrataCounterexample

private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private theorem coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x i := by simp [coordCLM, PiLp.inner_apply, PiLp.single_apply]

private theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) = coordCLM i from
    funext fun x ↦ (coordCLM_apply i x).symm]
  exact (coordCLM i).contDiff.of_le le_top

private theorem hasGradientAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) = coordCLM i from
      funext fun z ↦ (coordCLM_apply i z).symm,
    show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single i (1 : ℝ)) = coordCLM i from by ext v; simp [coordCLM]]
  exact (coordCLM i).hasFDerivAt

/-- Standard coordinate box normal vectors `(e₀, -e₀, e₁, -e₁)` in `ℝ²`. -/
def box4LinA : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ) | 1 => -EuclideanSpace.single 0 (1 : ℝ)
  | 2 => EuclideanSpace.single 1 (1 : ℝ) | 3 => -EuclideanSpace.single 1 (1 : ℝ)

private theorem box4_inner_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪box4LinA 0, x⟫_ℝ = x 0 ∧ ⟪box4LinA 1, x⟫_ℝ = -x 0 ∧
    ⟪box4LinA 2, x⟫_ℝ = x 1 ∧ ⟪box4LinA 3, x⟫_ℝ = -x 1 := by
  have h0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ = x 0 := coordCLM_apply 0 x
  have h1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ = x 1 := coordCLM_apply 1 x
  exact ⟨by simpa [box4LinA] using h0, by simp [box4LinA, inner_neg_left, h0],
    by simpa [box4LinA] using h1, by simp [box4LinA, inner_neg_left, h1]⟩

/-- Concrete problem instance on `[-2, 2] × [-2, 2]` with `f(x) = 0`, `g₀(x) = x₁ - 1`, and
`h₀(x) = x₀` witnessing the sign erratum in the unsigned merit-gradient formula. -/
def errataProblem : ProblemP 2 1 1 4 where
  obj := fun _ ↦ 0; ineq := fun _ x ↦ x 1 - 1; eqCon := fun _ x ↦ x 0
  linA := box4LinA; linB := fun _ ↦ 2

/-- `errataProblem` is continuously differentiable (`IsRegularProblem`). -/
theorem errataProblem_isRegular : errataProblem.IsRegularProblem :=
  ⟨contDiff_const, fun _ ↦ (contDiff_coord 1).sub contDiff_const, fun _ ↦ contDiff_coord 0⟩

/-- `errataProblem` satisfies `IsCompactAssumption 0`. -/
theorem errataProblem_isCompact : errataProblem.IsCompactAssumption 0 := by
  refine ⟨⟨0, fun i ↦ by simp [errataProblem], fun l _ ↦ by simp [errataProblem]⟩, ?_⟩
  have hsub : errataProblem.polyhedron ∩ errataProblem.omegaInt 0 ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    rintro x ⟨hxP, -⟩; rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨e0, e1, e2, e3⟩ := box4_inner_eq x
    have h0 := hxP 0; have h1 := hxP 1; have h2 := hxP 2; have h3 := hxP 3
    simp only [errataProblem] at h0 h1 h2 h3
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by rw [← sum_sq_eq_norm_sq x, Fin.sum_univ_two]; nlinarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
    (errataProblem.isClosed_polyhedron.inter
      (errataProblem.isClosed_omegaInt 0 errataProblem_isRegular.continuous_ineq)) hsub

/-- Counterexample to the unsigned merit-gradient formula (`arXiv:2407.21634`): for `errataProblem`
at `y = (-1, 0)` along `d = (1, 0)`, all standing assumptions hold, yet the true merit directional
derivative is `-2` while the unsigned formula yields `2`. -/
theorem errata_eq_grad_Z_unsigned_false :
    let P := errataProblem
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let unsignedGrad : EuclideanSpace ℝ (Fin 2) :=
      gradient P.obj y +
        ∑ l ∈ P.Gint x₀, (1 / (-P.ineq l y)) • gradient (P.ineq l) y +
        ∑ l ∈ P.Gext x₀, (2 * ((max (P.ineq l y) 0) / 1) ^ (2 - 1)) • gradient (P.ineq l) y +
        ∑ j : Fin 1, (2 * (|P.eqCon j y| / 1) ^ (2 - 1)) • gradient (P.eqCon j) y
    P.IsRegularProblem ∧ P.IsCompactAssumption x₀ ∧ x₀ ∈ P.polyhedron ∧
      (P.Gint x₀).Nonempty ∧ y ∈ P.polyhedron ∧ y ∈ P.strictOmegaInt x₀ ∧
      ⟪gradient (P.meritReal x₀ 1 2) y, d⟫_ℝ = -2 ∧ ⟪unsignedGrad, d⟫_ℝ = 2 ∧
      ⟪gradient (P.meritReal x₀ 1 2) y, d⟫_ℝ ≠ ⟪unsignedGrad, d⟫_ℝ := by
  intro P x₀ y d unsignedGrad
  have hx₀P : x₀ ∈ P.polyhedron := fun i ↦ by simp [P, errataProblem, x₀]
  have hGint : P.Gint x₀ = Finset.univ := by
    ext l; rw [Subsingleton.elim l 0]; simp [P, errataProblem, x₀]
  have hGext : P.Gext x₀ = ∅ := by
    ext l; rw [Subsingleton.elim l 0]; simp [P, errataProblem, x₀]
  have hyP : y ∈ P.polyhedron := fun i ↦ by
    obtain ⟨e0, e1, e2, e3⟩ := box4_inner_eq y
    fin_cases i <;> dsimp [P, errataProblem] <;>
      first | (rw [e0]; norm_num [y]) | (rw [e1]; norm_num [y]) |
        (rw [e2]; norm_num [y]) | (rw [e3]; norm_num [y])
  have hyI : y ∈ P.strictOmegaInt x₀ := fun l _ ↦ by simp [P, errataProblem, y]
  have hobj_grad : gradient P.obj y = 0 := (hasGradientAt_const y (0 : ℝ)).gradient
  have hineq_grad : gradient (P.ineq 0) y = EuclideanSpace.single 1 (1 : ℝ) := by
    have h : HasGradientAt (P.ineq 0) (EuclideanSpace.single 1 (1 : ℝ)) y :=
      (hasGradientAt_coord (n := 2) 1 y).sub_const (1 : ℝ)
    exact h.gradient
  have heq_grad : gradient (P.eqCon 0) y = EuclideanSpace.single 0 (1 : ℝ) :=
    (hasGradientAt_coord (n := 2) 0 y).gradient
  have hd_inner1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), d⟫_ℝ = 0 := by
    simp [d, PiLp.inner_apply, PiLp.single_apply]
  have hd_inner0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), d⟫_ℝ = 1 := by simp [d]
  have hy0 : P.eqCon 0 y = -1 := by simp [P, errataProblem, y]
  have htrue : ⟪gradient (P.meritReal x₀ 1 2) y, d⟫_ℝ = -2 := by
    rw [P.gradient_meritReal x₀ errataProblem_isRegular one_pos one_lt_two hyI, hGint, hGext]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Finset.sum_empty, add_zero, inner_add_left, real_inner_smul_left, hobj_grad, zero_add,
      hineq_grad, hd_inner1, mul_zero, heq_grad, hd_inner0, mul_one, hy0,
      Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  have hfalse : ⟪unsignedGrad, d⟫_ℝ = 2 := by
    dsimp only [unsignedGrad]; rw [hGint, hGext]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Finset.sum_empty, add_zero, inner_add_left, real_inner_smul_left, hobj_grad, zero_add,
      hineq_grad, hd_inner1, mul_zero, heq_grad, hd_inner0, mul_one, hy0]
    norm_num
  exact ⟨errataProblem_isRegular, errataProblem_isCompact, hx₀P, ⟨0, by simp [hGint]⟩, hyP, hyI,
    htrue, hfalse, by rw [htrue, hfalse]; norm_num⟩

end ErrataCounterexample

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Box right-hand sides `[3, 1, 3, 1]` encoding `-1 ≤ x₀ ≤ 3` and `-1 ≤ x₁ ≤ 3`. -/
def box4WitnessB : Fin 4 → ℝ | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 1

/-- Non-degenerate 2D benchmark problem with quadratic objective, one strict interior inequality
`g₀(x) = x₀² + x₁² - 4`, one active exterior inequality `g₁(x) = -x₀`, one nonlinear equality
`h₀(x) = x₀ - x₁`, and box constraints `[-1, 3] × [-1, 3]`. -/
def witnessProblem : ProblemP 2 2 1 4 where
  obj := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
  ineq := fun l x ↦ if l = 0 then (x 0) ^ 2 + (x 1) ^ 2 - 4 else -x 0
  eqCon := fun _ x ↦ x 0 - x 1
  linA := box4LinA
  linB := box4WitnessB

/-- Coordinate poll directions `{±e₀, ±e₁}` for `witnessProblem`. -/
def witnessDirections : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {EuclideanSpace.single 0 (1 : ℝ), -EuclideanSpace.single 0 (1 : ℝ),
    EuclideanSpace.single 1 (1 : ℝ), -EuclideanSpace.single 1 (1 : ℝ)}

/-- Target feasible KKT stationary point `x^* = (1/2, 1/2)` of `witnessProblem`. -/
def witnessPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- `witnessProblem` is `C¹` (`IsRegularProblem`). -/
theorem witnessProblem_isRegular : witnessProblem.IsRegularProblem := by
  refine ⟨?_, fun l ↦ ?_, fun _ ↦ (contDiff_coord 0).sub (contDiff_coord 1)⟩
  · exact (((contDiff_coord 0).sub contDiff_const).pow 2).add ((contDiff_coord 1).pow 2)
  · fin_cases l
    · exact (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).sub contDiff_const
    · exact (contDiff_coord 0).neg

/-- At `x₀ = 0`, `witnessProblem.Gint 0 = {0}` and `witnessProblem.Gext 0 = {1}`. -/
theorem witnessProblem_Gint_Gext :
    witnessProblem.Gint 0 = {0} ∧ witnessProblem.Gext 0 = {1} := by
  constructor <;> ext l <;> fin_cases l <;> simp [witnessProblem]

/-- Origin lies in `witnessProblem.polyhedron`. -/
theorem zero_mem_witnessPolyhedron :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessProblem.polyhedron := fun i ↦ by
  fin_cases i <;> simp [witnessProblem, box4WitnessB]

/-- `witnessProblem` satisfies `IsCompactAssumption 0`. -/
theorem witnessProblem_isCompact : witnessProblem.IsCompactAssumption 0 := by
  refine ⟨⟨0, zero_mem_witnessPolyhedron, fun l hl ↦ ?_⟩, ?_⟩
  · rw [witnessProblem_Gint_Gext.1, Finset.mem_singleton] at hl; subst hl; simp [witnessProblem]
  · have hsub : witnessProblem.polyhedron ∩ witnessProblem.omegaInt 0 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 := by
      rintro x ⟨hxP, -⟩; rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨e0, e1, e2, e3⟩ := box4_inner_eq x
      have h0 := hxP 0; have h1 := hxP 1; have h2 := hxP 2; have h3 := hxP 3
      dsimp only [witnessProblem, box4WitnessB] at h0 h1 h2 h3
      rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
      have hsq : ‖x‖ ^ 2 ≤ 5 ^ 2 := by rw [← sum_sq_eq_norm_sq x, Fin.sum_univ_two]; nlinarith
      nlinarith [norm_nonneg x]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5).of_isClosed_subset
      (witnessProblem.isClosed_polyhedron.inter
        (witnessProblem.isClosed_omegaInt 0 witnessProblem_isRegular.continuous_ineq)) hsub

/-- Valid `LOGDSConfig` for `witnessProblem`. -/
def witnessConfig : LOGDSConfig witnessProblem where
  x₀ := 0; D := fun _ ↦ witnessDirections; ξ := fun t ↦ gammaImpl * t ^ 2; α₀ := 1 / 2
  ρ₀ := rho0Impl; ν := nuImpl; θα := thetaAlphaImpl; θρ := thetaRhoImpl; φ := phiImpl
  β := betaImpl; hx₀_poly := zero_mem_witnessPolyhedron
  hGint_ne := ⟨0, by rw [witnessProblem_Gint_Gext.1]; simp⟩
  hξ := isForcingFunction_impl; hα₀ := (by norm_num); hρ₀ := rho0Impl_pos
  hν := nuImpl_mem_Ioc; hθα := thetaAlphaImpl_mem_Ioo; hθρ := thetaRhoImpl_mem_Ioo
  hφ := one_le_phiImpl; hβ := one_lt_betaImpl

/-- Valid `ScaledLOGDSConfig` for `witnessProblem` using the Section 4.2 constants. -/
def witnessScaledConfig : ScaledLOGDSConfig witnessProblem :=
  implScaledConfig witnessProblem 0 (fun _ ↦ witnessDirections)
    witnessConfig.hx₀_poly witnessConfig.hGint_ne

private theorem witnessDirections_eq_image :
    witnessDirections = Finset.univ.image box4LinA := by
  ext v
  simp only [witnessDirections, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [box4LinA]⟩
  rintro (rfl | rfl | rfl | rfl) <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
    exact ⟨3, rfl⟩

private theorem box4LinA_injective : Function.Injective box4LinA := by
  intro i j hij
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hij
  fin_cases i <;> fin_cases j
  all_goals simp [box4LinA] at h0 h1
  all_goals first | rfl | linarith

private theorem box4LinA_inner_offdiag {i j : Fin 4} (hij : i ≠ j) :
    ⟪box4LinA i, box4LinA j⟫_ℝ ≤ 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := box4_inner_eq (box4LinA j)
  fin_cases i <;> fin_cases j <;> simp_all [box4LinA]

/-- The coordinate direction set `witnessDirections` satisfies `IsGeometryAssumption` for any
sequence `xSeq` on `witnessProblem`. -/
theorem witnessDirections_isGeometryAssumption (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) :
    witnessProblem.IsGeometryAssumption xSeq (fun _ ↦ witnessDirections) := by
  refine ⟨fun _ d hd ↦ ?_, 1, one_pos, fun ε _ k ↦ ?_, ⟨witnessDirections, fun _ ↦ Subset.rfl⟩,
    ⟨4, fun _ ↦ ?_⟩⟩
  · rw [witnessDirections_eq_image, Finset.mem_image] at hd
    rcases hd with ⟨i, -, rfl⟩; fin_cases i <;> simp [box4LinA, norm_neg]
  · refine Subset.antisymm (witnessProblem.pointedCone_hull_subset_epsTangentCone (xSeq k) ε _) ?_
    intro d hd; rw [ProblemP.mem_epsTangentCone_iff] at hd
    rw [SetLike.mem_coe, ProblemP.mem_pointedCone_hull_finset_inter_iff]
    let c : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v ↦ if v ∈ witnessDirections then max ⟪v, d⟫_ℝ 0 else 0
    refine ⟨c, fun v ↦ by dsimp [c]; split_ifs <;> first | exact le_max_right _ _ | exact le_rfl,
      fun v hv i hi ↦ ?_, ?_⟩
    · have hv_mem : v ∈ witnessDirections := by by_contra hnot; simp [c, hnot] at hv
      rw [witnessDirections_eq_image, Finset.mem_image] at hv_mem
      rcases hv_mem with ⟨j, -, rfl⟩
      have hmem_j : box4LinA j ∈ witnessDirections :=
        witnessDirections_eq_image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hcv : max ⟪box4LinA j, d⟫_ℝ 0 ≠ 0 := by simpa [c, hmem_j] using hv
      have hpos : 0 < ⟪box4LinA j, d⟫_ℝ := by
        rcases lt_or_ge 0 ⟪box4LinA j, d⟫_ℝ with h | h
        · exact h
        · simp [max_eq_right h] at hcv
      exact box4LinA_inner_offdiag (by rintro rfl; exact absurd (hd i hi) (not_le.2 hpos))
    · rw [witnessDirections_eq_image, Finset.sum_image (fun x _ y _ h ↦ box4LinA_injective h),
        Fin.sum_univ_four]
      have hc_eq : ∀ j : Fin 4, c (box4LinA j) = max ⟪box4LinA j, d⟫_ℝ 0 := fun j ↦ by
        dsimp [c]; exact ite_eq_left
          (witnessDirections_eq_image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp_rw [hc_eq]
      obtain ⟨b0, b1, b2, b3⟩ := box4_inner_eq d; rw [b0, b1, b2, b3]
      ext k; fin_cases k
      · simp [box4LinA]; cases le_total (d 0) 0 <;> simp [*]
      · simp [box4LinA]; cases le_total (d 1) 0 <;> simp [*]
  · rw [witnessDirections_eq_image]; exact Finset.card_image_le.trans (by simp)

/-- Feasibility of `witnessPoint = (1/2, 1/2)` for `witnessProblem`. -/
theorem witnessPoint_isFeasible : witnessProblem.IsFeasible witnessPoint := by
  refine ⟨fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := box4_inner_eq witnessPoint
    fin_cases i <;> dsimp [witnessProblem, box4WitnessB] <;>
      first | (rw [e0]; norm_num [witnessPoint]) | (rw [e1]; norm_num [witnessPoint]) |
        (rw [e2]; norm_num [witnessPoint]) | (rw [e3]; norm_num [witnessPoint])
  · fin_cases l <;> norm_num [witnessProblem, witnessPoint]
  · rw [Subsingleton.elim j 0]; norm_num [witnessProblem, witnessPoint]

private theorem witnessPoint_active_empty :
    witnessProblem.activeSet witnessPoint = ∅ ∧ witnessProblem.IPlus witnessPoint = ∅ := by
  constructor
  · ext i; obtain ⟨e0, e1, e2, e3⟩ := box4_inner_eq witnessPoint
    fin_cases i <;> simp only [ProblemP.mem_activeSet_iff, Finset.notMem_empty, iff_false] <;>
      dsimp [witnessProblem, box4WitnessB] <;>
      first | (rw [e0]; norm_num [witnessPoint]) | (rw [e1]; norm_num [witnessPoint]) |
        (rw [e2]; norm_num [witnessPoint]) | (rw [e3]; norm_num [witnessPoint])
  · ext l; fin_cases l
    · simp [witnessProblem, witnessPoint]; norm_num
    · simp [witnessProblem, witnessPoint]

private theorem hasGradientAt_sq' {f : EuclideanSpace ℝ (Fin 2) → ℝ} {f' x}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun z ↦ f z ^ 2) ((2 * f x) • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; simpa [pow_one, mul_smul] using hf.hasFDerivAt.pow 2

private theorem witnessPoint_eqCon_grad :
    gradient (witnessProblem.eqCon 0) witnessPoint =
      EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ) := by
  have h : HasGradientAt (witnessProblem.eqCon 0)
      (EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)) witnessPoint := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_coord 0 witnessPoint).hasFDerivAt.sub
      (hasGradientAt_coord 1 witnessPoint).hasFDerivAt
  exact h.gradient

private theorem witnessPoint_obj_grad :
    gradient witnessProblem.obj witnessPoint =
      -(EuclideanSpace.single 0 (1 : ℝ)) + EuclideanSpace.single 1 (1 : ℝ) := by
  have h1 := hasGradientAt_sq' ((hasGradientAt_coord (n := 2) 0 witnessPoint).sub_const 1)
  have h2 := hasGradientAt_sq' (hasGradientAt_coord (n := 2) 1 witnessPoint)
  have hw0 : witnessPoint 0 = 1 / 2 := by norm_num [witnessPoint]
  have hw1 : witnessPoint 1 = 1 / 2 := by norm_num [witnessPoint]
  have hsum : HasGradientAt (fun z ↦ (z 0 - 1) ^ 2 + (z 1) ^ 2)
      ((2 * (witnessPoint 0 - 1)) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * witnessPoint 1) • EuclideanSpace.single 1 (1 : ℝ)) witnessPoint := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h1.hasFDerivAt.add h2.hasFDerivAt
  rw [show witnessProblem.obj = fun z ↦ (z 0 - 1) ^ 2 + (z 1) ^ 2 from rfl, hsum.gradient,
    hw0, hw1]
  ext i; fin_cases i
  · simp; norm_num
  · simp

/-- `witnessPoint` satisfies MFCQ (`HasMFCQ`) for `witnessProblem`. -/
theorem witnessPoint_hasMFCQ : witnessProblem.HasMFCQ witnessPoint := by
  have hact := witnessPoint_active_empty.1; have hIplus := witnessPoint_active_empty.2
  have htcone : witnessProblem.tangentCone witnessPoint = Set.univ := by
    ext d; simp [ProblemP.mem_tangentCone_iff, hact]
  let w := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)
  have hw_grad : gradient (witnessProblem.eqCon 0) witnessPoint = w := witnessPoint_eqCon_grad
  constructor
  · intro α hα
    have hw_ne : ‖w‖ = Real.sqrt 2 := by
      have hsq : ‖w‖ ^ 2 = 2 := by rw [← sum_sq_eq_norm_sq w, Fin.sum_univ_two]; simp [w]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg w), hsq]
    have hge := hα (-(α 0 • w)) (by rw [htcone]; exact Set.mem_univ _)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hw_grad, inner_neg_right, real_inner_self_eq_norm_sq] at hge
    have hnorm0 : ‖α 0 • w‖ = 0 := by nlinarith [sq_nonneg ‖α 0 • w‖]
    rw [norm_smul, Real.norm_eq_abs, hw_ne, mul_eq_zero] at hnorm0
    have hα0 : α 0 = 0 := hnorm0.elim abs_eq_zero.1 fun h ↦ absurd h (Real.sqrt_pos.2 two_pos).ne'
    ext j; rw [Subsingleton.elim j 0]; exact hα0
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ),
      by rw [htcone]; exact Set.mem_univ _, fun l hl ↦ by simp [hIplus] at hl, fun j ↦ ?_⟩
    rw [Subsingleton.elim j 0, hw_grad]
    simp [w, inner_add_right, inner_sub_left, PiLp.inner_apply, PiLp.single_apply]

/-- `witnessPoint` is a KKT stationary point of `witnessProblem` with equality multiplier
`μ₀ = 1`. -/
theorem witnessPoint_isStationaryPoint : witnessProblem.IsStationaryPoint witnessPoint := by
  let lam : Fin 2 → ℝ := fun _ ↦ 0; let μ : Fin 1 → ℝ := fun _ ↦ 1
  refine witnessProblem.isStationaryPoint_of_tangentCone (μ := μ) witnessPoint_isFeasible
    (fun _ ↦ le_rfl) (fun _ ↦ zero_mul _) fun d _ ↦ ?_
  rw [witnessProblem.gradient_lagrangian lam μ (witnessProblem_isRegular.differentiable_obj _)
    (fun l ↦ witnessProblem_isRegular.differentiable_ineq l _)
    (fun j ↦ witnessProblem_isRegular.differentiable_eqCon j _),
    show ∑ l : Fin 2, lam l • gradient (witnessProblem.ineq l) witnessPoint = 0 by simp [lam],
    add_zero, show ∑ j : Fin 1, μ j • gradient (witnessProblem.eqCon j) witnessPoint =
      EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ) by
        simp [μ, witnessPoint_eqCon_grad],
    witnessPoint_obj_grad, show (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      EuclideanSpace.single 1 (1 : ℝ)) + (EuclideanSpace.single 0 (1 : ℝ) -
      EuclideanSpace.single 1 (1 : ℝ)) = 0 by abel, inner_zero_left]

/-- Joint intended-domain non-vacuity witness: exhibits a genuine `C¹`, compact-sublevel,
mixed interior-exterior inequality and nonlinear equality problem (`witnessProblem`), valid
`LOGDSConfig` and `ScaledLOGDSConfig` configurations, an actual LOG-DS trajectory satisfying
`IsGeometryAssumption`, and a feasible MFCQ KKT stationary point `witnessPoint` with nonzero
equality multiplier. -/
theorem intended_domain_witness :
    ∃ (P : ProblemP 2 2 1 4) (cfg : LOGDSConfig P) (scfg : ScaledLOGDSConfig P)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (αSeq ρSeq : ℕ → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      P.IsRegularProblem ∧ P.IsCompactAssumption cfg.x₀ ∧
        (P.Gint cfg.x₀).Nonempty ∧ (P.Gext cfg.x₀).Nonempty ∧
        IsLOGDSSeq P cfg xSeq αSeq ρSeq ∧
        IsScaledLOGDSSeq P cfg.toScaled xSeq αSeq ρSeq ∧
        P.IsGeometryAssumption xSeq cfg.D ∧
        P.IsFeasible xStar ∧ P.HasMFCQ xStar ∧ P.IsStationaryPoint xStar ∧
        (∃ (sxSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (sαSeq sρSeq : ℕ → ℝ),
          IsScaledLOGDSSeq P scfg sxSeq sαSeq sρSeq) := by
  obtain ⟨xSeq, αSeq, ρSeq, hSeq⟩ := exists_isLOGDSSeq witnessProblem witnessConfig
  obtain ⟨sxSeq, sαSeq, sρSeq, hsSeq⟩ :=
    exists_isScaledLOGDSSeq witnessProblem witnessScaledConfig
  refine ⟨witnessProblem, witnessConfig, witnessScaledConfig, xSeq, αSeq, ρSeq, witnessPoint,
    witnessProblem_isRegular, witnessProblem_isCompact, witnessConfig.hGint_ne,
    ⟨1, by change (1 : Fin 2) ∈ witnessProblem.Gext 0; rw [witnessProblem_Gint_Gext.2]; simp⟩,
    hSeq, hSeq.toScaled, witnessDirections_isGeometryAssumption xSeq, witnessPoint_isFeasible,
    witnessPoint_hasMFCQ, witnessPoint_isStationaryPoint, sxSeq, sαSeq, sρSeq, hsSeq⟩

end IntendedDomainWitness

end Papers.arxiv_2407_21634
