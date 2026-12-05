module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghdad Saeedian, Chengyi Tu, Fabio
   Menegazzo, Paolo D'Odorico, Sandro Azaele, Samir Suweis, "Modelling co-evolution of resource
   feedback and social network dynamics in human-environmental systems", arXiv:2403.10938 (v1),
   https://arxiv.org/abs/2403.10938v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Basic
public import TauCeti.Analysis.Convex.StdSimplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Co-Evolving Resource Feedback and Social Network Dynamics

This module defines the shared mathematical types, density functionals, polarization index,
initial condition families, resource dynamics equations, and macroscopic rate-equation vector
fields for the no-social (`NS`), quenched binary state (`QBS`), and evolving binary state (`EBS`)
human-environment system models, together with `@[simp]` and `_def` API lemmas.

## Main declarations

* `Papers.arxiv_2403_10938.Strategy`: binary consumer strategy (`cooperator`, `defector`).
* `Papers.arxiv_2403_10938.PairType`: the six pair-connection types `a`, `b`, `c`, `d`, `e`, `f`.
* `Papers.arxiv_2403_10938.PairType.classify`, `PairType.IsNegative`, `PairType.IsPositive`:
  signed pair-connection classification and sign-multiplication characterization.
* `Papers.arxiv_2403_10938.densitySimplex`, `cooperatorDensity`, `defectorDensity`,
  `polarizationIndex`, `polarizationFromAttrs`, `initialPairDensity`: pair-connection densities
  and initial conditions.
* `Papers.arxiv_2403_10938.ResourceParams`, `resourceRHS`, `effectiveGrowthRate`,
  `effectiveCarryingCapacity`, `normalizedResource`, `normalizedResourceRHS`,
  `coupledResourceSteady`: logistic resource dynamics and normalization.
* `Papers.arxiv_2403_10938.nsCoopRHS`, `qbsRateRHS`, `ebsRateRHS`: macroscopic rate equations.

## Source correspondence

Formalizes definitions and algebraic identities from `Draft.tex`
(`arXiv:2403.10938v1`): Section 2.1, Section 2.2, Section 2.3, Section 2.5, Section 3.1,
Section 3.5, Appendix A, Appendix C, Appendix D, and Appendix I.

## Formalization notes

Documents the sign-classification wording swap in Section 2.2 (`Draft.tex:263`) and Appendix A
(`Draft.tex:566`) relative to the sign-multiplication definition (`Draft.tex:256`) and Figures 1--2
(`PairType.IsNegative` classifies `{a, c, e}` as negative/unsatisfying and `{b, d, f}` as
positive/satisfying).
-/

namespace Papers.arxiv_2403_10938

@[expose] public section

/-- Binary consumer extraction strategy: cooperator (`+1`) or defector (`-1`). -/
inductive Strategy : Type
  | cooperator
  | defector
  deriving DecidableEq, Inhabited

/-- The six unordered signed pair-connection types `{a, b, c, d, e, f}` on an undirected edge
between two consumers with binary strategies and a binary link sign. -/
inductive PairType : Type
  | a
  | b
  | c
  | d
  | e
  | f
  deriving DecidableEq, Inhabited

/-- Parameters of the common-pool resource logistic dynamics: natural growth rate `T`, carrying
capacity `K`, and rescaled extraction capacities `eC` (cooperators) and `eD` (defectors). -/
@[ext]
structure ResourceParams where
  /-- Natural logistic growth rate `T > 0`. -/
  T : ℝ
  /-- Unharvested carrying capacity `K > 0`. -/
  K : ℝ
  /-- Total cooperator extraction capacity `\hat{e}_C`. -/
  eC : ℝ
  /-- Total defector extraction capacity `\hat{e}_D`. -/
  eD : ℝ

end

public section

/-! ### Strategy and Pair-Connection Sign Algebra -/

/-- `Strategy` is finite, consisting of `.cooperator` and `.defector`. -/
instance Strategy.instFintype : Fintype Strategy where
  elems := {.cooperator, .defector}
  complete s := by cases s <;> simp

/-- `PairType` is finite, consisting of `a, b, c, d, e, f`. -/
instance PairType.instFintype : Fintype PairType where
  elems := {.a, .b, .c, .d, .e, .f}
  complete p := by cases p <;> simp

/-- Integer sign (`+1` or `-1`) of a `Graph.Sign`. -/
def signToInt (s : Graph.Sign) : ℤ :=
  match s with
  | .pos => 1
  | .neg => -1

@[simp]
theorem signToInt_pos : signToInt .pos = 1 := by rfl

@[simp]
theorem signToInt_neg : signToInt .neg = -1 := by rfl

/-- Graph sign corresponding to a consumer strategy (cooperator = positive, defector = negative). -/
def Strategy.toSign (s : Strategy) : Graph.Sign :=
  match s with
  | .cooperator => .pos
  | .defector => .neg

@[simp]
theorem Strategy.toSign_cooperator : Strategy.cooperator.toSign = .pos := by rfl

@[simp]
theorem Strategy.toSign_defector : Strategy.defector.toSign = .neg := by rfl

/-- Integer sign (`+1` for cooperator, `-1` for defector) of a consumer strategy. -/
def Strategy.toInt (s : Strategy) : ℤ :=
  match s with
  | .cooperator => 1
  | .defector => -1

@[simp]
theorem Strategy.toInt_cooperator : Strategy.cooperator.toInt = 1 := by rfl

@[simp]
theorem Strategy.toInt_defector : Strategy.defector.toInt = -1 := by rfl

/-- Classify an undirected signed link `(s₁, l, s₂)` into one of `{a, b, c, d, e, f}`:
`a`: `(C, -, C)`, `b`: `(C, +, C)`, `c`: `(D, -, D)`, `d`: `(D, +, D)`,
`e`: `(C, +, D)`, `f`: `(C, -, D)`. -/
def PairType.classify (s₁ : Strategy) (l : Graph.Sign) (s₂ : Strategy) : PairType :=
  match s₁, l, s₂ with
  | .cooperator, .neg, .cooperator => .a
  | .cooperator, .pos, .cooperator => .b
  | .defector, .neg, .defector => .c
  | .defector, .pos, .defector => .d
  | .cooperator, .pos, .defector => .e
  | .defector, .pos, .cooperator => .e
  | .cooperator, .neg, .defector => .f
  | .defector, .neg, .cooperator => .f

@[simp]
theorem PairType.classify_coop_neg_coop :
    PairType.classify .cooperator .neg .cooperator = .a := by rfl

@[simp]
theorem PairType.classify_coop_pos_coop :
    PairType.classify .cooperator .pos .cooperator = .b := by rfl

@[simp]
theorem PairType.classify_def_neg_def :
    PairType.classify .defector .neg .defector = .c := by rfl

@[simp]
theorem PairType.classify_def_pos_def :
    PairType.classify .defector .pos .defector = .d := by rfl

@[simp]
theorem PairType.classify_coop_pos_def :
    PairType.classify .cooperator .pos .defector = .e := by rfl

@[simp]
theorem PairType.classify_def_pos_coop :
    PairType.classify .defector .pos .cooperator = .e := by rfl

@[simp]
theorem PairType.classify_coop_neg_def :
    PairType.classify .cooperator .neg .defector = .f := by rfl

@[simp]
theorem PairType.classify_def_neg_coop :
    PairType.classify .defector .neg .cooperator = .f := by rfl

/-- Pair-connection classification is symmetric in the two endpoint strategies. -/
theorem PairType.classify_comm (s₁ s₂ : Strategy) (l : Graph.Sign) :
    PairType.classify s₁ l s₂ = PairType.classify s₂ l s₁ := by
  cases s₁ <;> cases l <;> cases s₂ <;> rfl

/-- Interaction sign (`-1` for `{a, c, e}`, `+1` for `{b, d, f}`) of a pair-connection type. -/
def PairType.interactionSign (p : PairType) : ℤ :=
  match p with
  | .a | .c | .e => -1
  | .b | .d | .f => 1

@[simp] theorem PairType.interactionSign_a : PairType.interactionSign .a = -1 := by rfl
@[simp] theorem PairType.interactionSign_b : PairType.interactionSign .b = 1 := by rfl
@[simp] theorem PairType.interactionSign_c : PairType.interactionSign .c = -1 := by rfl
@[simp] theorem PairType.interactionSign_d : PairType.interactionSign .d = 1 := by rfl
@[simp] theorem PairType.interactionSign_e : PairType.interactionSign .e = -1 := by rfl
@[simp] theorem PairType.interactionSign_f : PairType.interactionSign .f = 1 := by rfl

/-- Negative (socially unsatisfying / transient) pair-connections `{a, c, e}`. -/
def PairType.IsNegative (p : PairType) : Prop :=
  p = .a ∨ p = .c ∨ p = .e

/-- Definitional unfolding of `PairType.IsNegative`. -/
theorem PairType.isNegative_def (p : PairType) :
    p.IsNegative ↔ p = .a ∨ p = .c ∨ p = .e := by rfl

/-- Decidability of `PairType.IsNegative`. -/
instance PairType.instDecidablePredIsNegative : DecidablePred PairType.IsNegative :=
  fun p ↦ decidable_of_iff (p = .a ∨ p = .c ∨ p = .e) (PairType.isNegative_def p).symm

@[simp] theorem PairType.isNegative_a : PairType.IsNegative .a := by
  rw [PairType.isNegative_def]; exact Or.inl rfl
@[simp] theorem PairType.isNegative_b : ¬ PairType.IsNegative .b := by
  simp [isNegative_def]
@[simp] theorem PairType.isNegative_c : PairType.IsNegative .c := by
  rw [PairType.isNegative_def]; exact Or.inr (Or.inl rfl)
@[simp] theorem PairType.isNegative_d : ¬ PairType.IsNegative .d := by
  simp [isNegative_def]
@[simp] theorem PairType.isNegative_e : PairType.IsNegative .e := by
  rw [PairType.isNegative_def]; exact Or.inr (Or.inr rfl)
@[simp] theorem PairType.isNegative_f : ¬ PairType.IsNegative .f := by
  simp [isNegative_def]

/-- Positive (socially satisfying / enduring) pair-connections `{b, d, f}`. -/
def PairType.IsPositive (p : PairType) : Prop :=
  p = .b ∨ p = .d ∨ p = .f

/-- Definitional unfolding of `PairType.IsPositive`. -/
theorem PairType.isPositive_def (p : PairType) :
    p.IsPositive ↔ p = .b ∨ p = .d ∨ p = .f := by rfl

/-- Decidability of `PairType.IsPositive`. -/
instance PairType.instDecidablePredIsPositive : DecidablePred PairType.IsPositive :=
  fun p ↦ decidable_of_iff (p = .b ∨ p = .d ∨ p = .f) (PairType.isPositive_def p).symm

@[simp] theorem PairType.isPositive_a : ¬ PairType.IsPositive .a := by
  simp [isPositive_def]
@[simp] theorem PairType.isPositive_b : PairType.IsPositive .b := by
  rw [PairType.isPositive_def]; exact Or.inl rfl
@[simp] theorem PairType.isPositive_c : ¬ PairType.IsPositive .c := by
  simp [isPositive_def]
@[simp] theorem PairType.isPositive_d : PairType.IsPositive .d := by
  rw [PairType.isPositive_def]; exact Or.inr (Or.inl rfl)
@[simp] theorem PairType.isPositive_e : ¬ PairType.IsPositive .e := by
  simp [isPositive_def]
@[simp] theorem PairType.isPositive_f : PairType.IsPositive .f := by
  rw [PairType.isPositive_def]; exact Or.inr (Or.inr rfl)

/-- A pair-connection is negative iff it is not positive. -/
theorem PairType.isNegative_iff_not_isPositive (p : PairType) :
    p.IsNegative ↔ ¬ p.IsPositive := by
  cases p <;> simp

/-- The interaction sign of a classified pair-connection equals the product of the signs of its
two endpoint strategies and connecting link. -/
theorem PairType.interactionSign_classify (s₁ : Strategy) (l : Graph.Sign) (s₂ : Strategy) :
    (PairType.classify s₁ l s₂).interactionSign = s₁.toInt * signToInt l * s₂.toInt := by
  cases s₁ <;> cases l <;> cases s₂ <;> rfl

/-- A pair-connection belongs to `{a, c, e}` iff its interaction sign is `-1`. -/
theorem PairType.isNegative_iff_interactionSign_eq_neg_one (p : PairType) :
    p.IsNegative ↔ p.interactionSign = -1 := by
  cases p <;> simp

/-- A pair-connection is negative iff the number of negative components among `(s₁, l, s₂)`
is odd. -/
theorem PairType.isNegative_classify_iff_odd (s₁ : Strategy) (l : Graph.Sign) (s₂ : Strategy) :
    (PairType.classify s₁ l s₂).IsNegative ↔
      Odd ((if s₁ = .defector then 1 else 0) +
        (if l = .neg then 1 else 0) + (if s₂ = .defector then 1 else 0)) := by
  cases s₁ <;> cases l <;> cases s₂ <;> decide

/-! ### Pair-Connection Densities, Polarization, and Initial Conditions -/

noncomputable section

/-- Canonical standard 5-simplex in `PairType → ℝ` defined as the range of TauCeti's
`Convexity.StdSimplex ℝ PairType`. -/
abbrev densitySimplex : Set (PairType → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ PairType ↦ ⇑t.weights)

/-- Membership in `densitySimplex` holds iff all components are nonnegative and sum to `1`. -/
theorem mem_densitySimplex_iff (ρ : PairType → ℝ) :
    ρ ∈ densitySimplex ↔ (∀ i, 0 ≤ ρ i) ∧ ∑ i : PairType, ρ i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Explicit six-term expansion of a sum over `PairType`. -/
@[simp]
theorem sum_pairType (f : PairType → ℝ) :
    ∑ i : PairType, f i = f .a + f .b + f .c + f .d + f .e + f .f := by
  have h : (Finset.univ : Finset PairType) = {.a, .b, .c, .d, .e, .f} := rfl
  rw [h]
  simp [Finset.sum_insert, add_assoc]

/-- Cooperator density `x = ρ_a + ρ_b + (ρ_e + ρ_f) / 2` derived from pair-connection densities. -/
def cooperatorDensity (ρ : PairType → ℝ) : ℝ :=
  ρ .a + ρ .b + (ρ .e + ρ .f) / 2

/-- Definitional unfolding of `cooperatorDensity`. -/
theorem cooperatorDensity_def (ρ : PairType → ℝ) :
    cooperatorDensity ρ = ρ .a + ρ .b + (ρ .e + ρ .f) / 2 := by rfl

/-- Defector density `ϕ = ρ_c + ρ_d + (ρ_e + ρ_f) / 2` derived from pair-connection densities. -/
def defectorDensity (ρ : PairType → ℝ) : ℝ :=
  ρ .c + ρ .d + (ρ .e + ρ .f) / 2

/-- Definitional unfolding of `defectorDensity`. -/
theorem defectorDensity_def (ρ : PairType → ℝ) :
    defectorDensity ρ = ρ .c + ρ .d + (ρ .e + ρ .f) / 2 := by rfl

/-- Sum of `cooperatorDensity` and `defectorDensity` equals the total pair-connection density. -/
theorem cooperatorDensity_add_defectorDensity (ρ : PairType → ℝ) :
    cooperatorDensity ρ + defectorDensity ρ = ∑ i : PairType, ρ i := by
  simp only [cooperatorDensity_def, defectorDensity_def, sum_pairType]
  ring

/-- On `densitySimplex`, `cooperatorDensity ρ + defectorDensity ρ = 1`. -/
theorem cooperatorDensity_add_defectorDensity_eq_one {ρ : PairType → ℝ}
    (hρ : ρ ∈ densitySimplex) :
    cooperatorDensity ρ + defectorDensity ρ = 1 := by
  rw [cooperatorDensity_add_defectorDensity, (mem_densitySimplex_iff ρ).mp hρ |>.2]

/-- On `densitySimplex`, `cooperatorDensity ρ ∈ [0, 1]`. -/
theorem cooperatorDensity_mem_Icc {ρ : PairType → ℝ} (hρ : ρ ∈ densitySimplex) :
    0 ≤ cooperatorDensity ρ ∧ cooperatorDensity ρ ≤ 1 := by
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have hsum := ((mem_densitySimplex_iff ρ).mp hρ).2
  simp only [sum_pairType] at hsum
  simp only [cooperatorDensity_def]
  constructor <;> linarith [hnn .a, hnn .b, hnn .c, hnn .d, hnn .e, hnn .f]

/-- Network polarization index `r = 2 * ρ_f`. -/
def polarizationIndex (ρ : PairType → ℝ) : ℝ :=
  2 * ρ .f

/-- Definitional unfolding of `polarizationIndex`. -/
theorem polarizationIndex_def (ρ : PairType → ℝ) :
    polarizationIndex ρ = 2 * ρ .f := by rfl

/-- Factored polarization index `2 * (ρ_f + ρ_e) * (ρ_f / (ρ_f + ρ_e))` combining node-attribute
and link-attribute polarization. -/
def polarizationFromAttrs (ρ : PairType → ℝ) : ℝ :=
  2 * (ρ .f + ρ .e) * (ρ .f / (ρ .f + ρ .e))

/-- Definitional unfolding of `polarizationFromAttrs`. -/
theorem polarizationFromAttrs_def (ρ : PairType → ℝ) :
    polarizationFromAttrs ρ = 2 * (ρ .f + ρ .e) * (ρ .f / (ρ .f + ρ .e)) := by rfl

/-- When `ρ_f + ρ_e ≠ 0`, `polarizationFromAttrs ρ = polarizationIndex ρ = 2 * ρ_f`. -/
theorem polarizationFromAttrs_eq {ρ : PairType → ℝ} (hne : ρ .f + ρ .e ≠ 0) :
    polarizationFromAttrs ρ = polarizationIndex ρ := by
  simp only [polarizationFromAttrs_def, polarizationIndex_def]
  field_simp

/-- On `densitySimplex` under the homogeneous-network interface law
`ρ_e + ρ_f = 2 * x * (1 - x)`, the polarization index lies in `[0, 1]`. -/
theorem polarizationIndex_mem_Icc_of_interface {ρ : PairType → ℝ} {x : ℝ}
    (hρ : ρ ∈ densitySimplex) (hint : ρ .e + ρ .f = 2 * x * (1 - x)) :
    0 ≤ polarizationIndex ρ ∧ polarizationIndex ρ ≤ 1 := by
  simp only [polarizationIndex_def]
  have hnn := ((mem_densitySimplex_iff ρ).mp hρ).1
  have hf := hnn .f
  have he := hnn .e
  have hbound : 4 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
  constructor <;> linarith

/-- Homogeneous initial pair-connection densities parameterized by initial cooperator fraction
`x₀` and initial friendly-link fraction `l₀`. -/
def initialPairDensity (x₀ l₀ : ℝ) : PairType → ℝ
  | .a => x₀ ^ 2 * (1 - l₀)
  | .b => x₀ ^ 2 * l₀
  | .c => (1 - x₀) ^ 2 * (1 - l₀)
  | .d => (1 - x₀) ^ 2 * l₀
  | .e => 2 * x₀ * (1 - x₀) * l₀
  | .f => 2 * x₀ * (1 - x₀) * (1 - l₀)

@[simp]
theorem initialPairDensity_a (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .a = x₀ ^ 2 * (1 - l₀) := by rfl

@[simp]
theorem initialPairDensity_b (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .b = x₀ ^ 2 * l₀ := by rfl

@[simp]
theorem initialPairDensity_c (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .c = (1 - x₀) ^ 2 * (1 - l₀) := by rfl

@[simp]
theorem initialPairDensity_d (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .d = (1 - x₀) ^ 2 * l₀ := by rfl

@[simp]
theorem initialPairDensity_e (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .e = 2 * x₀ * (1 - x₀) * l₀ := by rfl

@[simp]
theorem initialPairDensity_f (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .f = 2 * x₀ * (1 - x₀) * (1 - l₀) := by rfl

/-- The initial density vector `initialPairDensity x₀ l₀` lies in `densitySimplex` for
`x₀, l₀ ∈ [0, 1]`. -/
theorem initialPairDensity_mem_densitySimplex {x₀ l₀ : ℝ}
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) (hl0 : 0 ≤ l₀) (hl1 : l₀ ≤ 1) :
    initialPairDensity x₀ l₀ ∈ densitySimplex := by
  rw [mem_densitySimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases i
    · rw [initialPairDensity_a]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl1)
    · rw [initialPairDensity_b]; exact mul_nonneg (sq_nonneg _) hl0
    · rw [initialPairDensity_c]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl1)
    · rw [initialPairDensity_d]; exact mul_nonneg (sq_nonneg _) hl0
    · rw [initialPairDensity_e]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) (sub_nonneg.mpr hx1)) hl0
    · rw [initialPairDensity_f]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) (sub_nonneg.mpr hx1))
        (sub_nonneg.mpr hl1)
  · simp only [sum_pairType, initialPairDensity_a, initialPairDensity_b, initialPairDensity_c,
      initialPairDensity_d, initialPairDensity_e, initialPairDensity_f]
    ring

/-- The cooperator density of `initialPairDensity x₀ l₀` equals `x₀`. -/
theorem cooperatorDensity_initialPairDensity (x₀ l₀ : ℝ) :
    cooperatorDensity (initialPairDensity x₀ l₀) = x₀ := by
  simp only [cooperatorDensity_def, initialPairDensity_a, initialPairDensity_b,
    initialPairDensity_e, initialPairDensity_f]
  ring

/-- The fraction of positive links in `initialPairDensity x₀ l₀` equals `l₀`. -/
theorem posLinkFraction_initialPairDensity (x₀ l₀ : ℝ) :
    initialPairDensity x₀ l₀ .b + initialPairDensity x₀ l₀ .d +
      initialPairDensity x₀ l₀ .e = l₀ := by
  simp only [initialPairDensity_b, initialPairDensity_d, initialPairDensity_e]
  ring

/-! ### Resource Dynamics and Normalization -/

/-- Construct `ResourceParams` from population size `N` and per-agent extraction rates `eC, eD`
via `\hat{e}_C = N * e_C` and `\hat{e}_D = N * e_D` (`Draft.tex`, line 208). -/
def ResourceParams.ofIndividual (T K : ℝ) (N : ℕ) (eC eD : ℝ) : ResourceParams :=
  ⟨T, K, (N : ℝ) * eC, (N : ℝ) * eD⟩

/-- Definitional unfolding of `ResourceParams.ofIndividual`. -/
theorem ResourceParams.ofIndividual_def (T K : ℝ) (N : ℕ) (eC eD : ℝ) :
    ResourceParams.ofIndividual T K N eC eD = ⟨T, K, (N : ℝ) * eC, (N : ℝ) * eD⟩ := by rfl

/-- If per-agent cooperator extraction does not exceed defector extraction (`eC ≤ eD`),
then `\hat{e}_C ≤ \hat{e}_D`. -/
theorem ResourceParams.ofIndividual_eC_le_eD (T K : ℝ) (N : ℕ) {eC eD : ℝ} (h : eC ≤ eD) :
    (ResourceParams.ofIndividual T K N eC eD).eC ≤
      (ResourceParams.ofIndividual T K N eC eD).eD := by
  rw [ResourceParams.ofIndividual_def]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)

/-- Standing parameter validity for the logistic common-pool resource model:
`T > 0`, `K > 0`, and `0 ≤ eC < 1 ≤ eD`. -/
def ResourceParams.IsValid (p : ResourceParams) : Prop :=
  0 < p.T ∧ 0 < p.K ∧ 0 ≤ p.eC ∧ p.eC < 1 ∧ 1 ≤ p.eD

/-- Definitional unfolding of `ResourceParams.IsValid`. -/
theorem ResourceParams.isValid_def (p : ResourceParams) :
    p.IsValid ↔ 0 < p.T ∧ 0 < p.K ∧ 0 ≤ p.eC ∧ p.eC < 1 ∧ 1 ≤ p.eD := by rfl

/-- Scale-invariant parameter validity `0 < T`, `0 < K`, and `0 ≤ eC < T ≤ eD` for arbitrary
intrinsic growth rate `T > 0`. -/
def ResourceParams.IsValidScaled (p : ResourceParams) : Prop :=
  0 < p.T ∧ 0 < p.K ∧ 0 ≤ p.eC ∧ p.eC < p.T ∧ p.T ≤ p.eD

/-- Definitional unfolding of `ResourceParams.IsValidScaled`. -/
theorem ResourceParams.isValidScaled_def (p : ResourceParams) :
    p.IsValidScaled ↔ 0 < p.T ∧ 0 < p.K ∧ 0 ≤ p.eC ∧ p.eC < p.T ∧ p.T ≤ p.eD := by rfl

/-- When `p.T = 1`, `p.IsValidScaled` coincides with `p.IsValid`. -/
theorem ResourceParams.isValidScaled_iff_isValid {p : ResourceParams} (hT : p.T = 1) :
    p.IsValidScaled ↔ p.IsValid := by
  rw [ResourceParams.isValidScaled_def, ResourceParams.isValid_def, hT]

/-- Unnormalized resource ODE right-hand side
`T * R * (1 - R / K) - R * (x * eC + (1 - x) * eD)`. -/
def resourceRHS (p : ResourceParams) (x R : ℝ) : ℝ :=
  p.T * R * (1 - R / p.K) - R * (x * p.eC + (1 - x) * p.eD)

/-- Definitional unfolding of `resourceRHS`. -/
theorem resourceRHS_def (p : ResourceParams) (x R : ℝ) :
    resourceRHS p x R = p.T * R * (1 - R / p.K) - R * (x * p.eC + (1 - x) * p.eD) := by rfl

/-- Effective time-dependent growth rate `T' = (1 - (x * eC + (1 - x) * eD) / T) * T`. -/
def effectiveGrowthRate (p : ResourceParams) (x : ℝ) : ℝ :=
  (1 - (x * p.eC + (1 - x) * p.eD) / p.T) * p.T

/-- Definitional unfolding of `effectiveGrowthRate`. -/
theorem effectiveGrowthRate_def (p : ResourceParams) (x : ℝ) :
    effectiveGrowthRate p x = (1 - (x * p.eC + (1 - x) * p.eD) / p.T) * p.T := by rfl

/-- Effective time-dependent carrying capacity `K' = (1 - (x * eC + (1 - x) * eD) / T) * K`. -/
def effectiveCarryingCapacity (p : ResourceParams) (x : ℝ) : ℝ :=
  (1 - (x * p.eC + (1 - x) * p.eD) / p.T) * p.K

/-- Definitional unfolding of `effectiveCarryingCapacity`. -/
theorem effectiveCarryingCapacity_def (p : ResourceParams) (x : ℝ) :
    effectiveCarryingCapacity p x = (1 - (x * p.eC + (1 - x) * p.eD) / p.T) * p.K := by rfl

/-- Normalized resource level `R' = R / ((1 - eC / T) * K)`. -/
def normalizedResource (p : ResourceParams) (R : ℝ) : ℝ :=
  R / ((1 - p.eC / p.T) * p.K)

/-- Definitional unfolding of `normalizedResource`. -/
theorem normalizedResource_def (p : ResourceParams) (R : ℝ) :
    normalizedResource p R = R / ((1 - p.eC / p.T) * p.K) := by rfl

/-- Normalized resource ODE right-hand side (with `T = K = 1`):
`R' * (1 - (1 - eC) * R' - x * eC - (1 - x) * eD)`. -/
def normalizedResourceRHS (eC eD x R' : ℝ) : ℝ :=
  R' * (1 - (1 - eC) * R' - x * eC - (1 - x) * eD)

/-- Definitional unfolding of `normalizedResourceRHS`. -/
theorem normalizedResourceRHS_def (eC eD x R' : ℝ) :
    normalizedResourceRHS eC eD x R' =
      R' * (1 - (1 - eC) * R' - x * eC - (1 - x) * eD) := by rfl

/-- Coupled steady-state equation for positive normalized resource `R' > 0` (`T = K = 1`):
`1 - (1 - eC) * R' - x * (eC - eD) - eD = 0`. -/
def coupledResourceSteady (eC eD R' x : ℝ) : Prop :=
  1 - (1 - eC) * R' - x * (eC - eD) - eD = 0

/-- Definitional unfolding of `coupledResourceSteady`. -/
theorem coupledResourceSteady_def (eC eD R' x : ℝ) :
    coupledResourceSteady eC eD R' x ↔ 1 - (1 - eC) * R' - x * (eC - eD) - eD = 0 := by rfl

/-- Positive normalized resource steady state holds iff `normalizedResourceRHS` vanishes
for `R' ≠ 0`. -/
theorem normalizedResourceRHS_eq_zero_iff_coupledResourceSteady {eC eD x R' : ℝ}
    (hR : R' ≠ 0) :
    normalizedResourceRHS eC eD x R' = 0 ↔ coupledResourceSteady eC eD R' x := by
  simp only [normalizedResourceRHS_def, coupledResourceSteady_def, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by linarith)⟩
  rcases h with rfl | h
  · exact absurd rfl hR
  · linarith

/-! ### Macroscopic Rate Equations (`NS`, `QBS`, `EBS`) -/

/-- No-social (`NS`) cooperator-density ODE right-hand side `-R' * x + (1 - R') * (1 - x)`. -/
def nsCoopRHS (R' x : ℝ) : ℝ :=
  -R' * x + (1 - R') * (1 - x)

/-- Definitional unfolding of `nsCoopRHS`. -/
theorem nsCoopRHS_def (R' x : ℝ) :
    nsCoopRHS R' x = -R' * x + (1 - R') * (1 - x) := by rfl

/-- Simplified linear form `nsCoopRHS R' x = 1 - R' - x`. -/
theorem nsCoopRHS_eq (R' x : ℝ) : nsCoopRHS R' x = 1 - R' - x := by
  simp only [nsCoopRHS_def]
  ring

/-- Evolving binary state (`EBS`) macroscopic 6-component rate-equation vector field on
`PairType → ℝ` for mean degree `μ` and normalized resource `R'`. -/
def ebsRateRHS (μ R' : ℝ) (ρ : PairType → ℝ) : PairType → ℝ
  | .a =>
    -ρ .a + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .a +
      ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e / 2) * ρ .f)
  | .b =>
    (1 - R') * ρ .a + ((1 - R') / 2) * ρ .e +
      (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .b +
        ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e / 2) * ρ .e)
  | .c =>
    -ρ .c + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) * (ρ .a + ρ .e) * ρ .f -
      ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * ρ .c)
  | .d =>
    R' * ρ .c + R' * ρ .e +
      (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) * (ρ .a + ρ .e) * ρ .e -
        ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * ρ .d)
  | .e =>
    -ρ .e + (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .b - ρ .e / 2) +
      ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * (ρ .d - ρ .e / 2))
  | .f =>
    R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
      (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .a - ρ .f / 2) +
        ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * (ρ .c - ρ .f / 2))

@[simp]
theorem ebsRateRHS_a (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsRateRHS μ R' ρ .a = -ρ .a + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .a +
      ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e / 2) * ρ .f) := by rfl

@[simp]
theorem ebsRateRHS_b (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsRateRHS μ R' ρ .b = (1 - R') * ρ .a + ((1 - R') / 2) * ρ .e +
      (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .b +
        ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e / 2) * ρ .e) := by rfl

@[simp]
theorem ebsRateRHS_c (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsRateRHS μ R' ρ .c = -ρ .c + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) *
      (ρ .a + ρ .e) * ρ .f - ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * ρ .c) := by
  rfl

@[simp]
theorem ebsRateRHS_d (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsRateRHS μ R' ρ .d = R' * ρ .c + R' * ρ .e +
      (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) * (ρ .a + ρ .e) * ρ .e -
        ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * ρ .d) := by rfl

@[simp]
theorem ebsRateRHS_e (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsRateRHS μ R' ρ .e = -ρ .e + (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) *
      (ρ .b - ρ .e / 2) + ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) *
        (ρ .d - ρ .e / 2)) := by rfl

@[simp]
theorem ebsRateRHS_f (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsRateRHS μ R' ρ .f = R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
      (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .a - ρ .f / 2) +
        ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e / 2) * (ρ .c - ρ .f / 2)) := by rfl

/-- Quenched binary state (`QBS`) macroscopic 6-component rate-equation vector field on
`PairType → ℝ` for mean degree `μ` and normalized resource `R'`. -/
def qbsRateRHS (μ R' : ℝ) (ρ : PairType → ℝ) : PairType → ℝ
  | .a =>
    -R' * ρ .a + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .a +
      ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e) * ρ .f)
  | .b =>
    (1 - R') * ρ .e + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .b +
      ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e) * ρ .e)
  | .c =>
    -(1 - R') * ρ .c + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) * (ρ .a + ρ .e) * ρ .f -
      ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * ρ .c)
  | .d =>
    R' * ρ .e + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) * (ρ .a + ρ .e) * ρ .e -
      ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * ρ .d)
  | .e =>
    -ρ .e + (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .b - ρ .e / 2) +
      ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * (ρ .d - ρ .e / 2))
  | .f =>
    R' * ρ .a + (1 - R') * ρ .c +
      (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .a - ρ .f / 2) +
        ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * (ρ .c - ρ .f / 2))

@[simp]
theorem qbsRateRHS_a (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsRateRHS μ R' ρ .a = -R' * ρ .a + (μ - 1) * (-(R' / cooperatorDensity ρ) *
      (ρ .a + ρ .e) * ρ .a + ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e) * ρ .f) := by
  rfl

@[simp]
theorem qbsRateRHS_b (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsRateRHS μ R' ρ .b = (1 - R') * ρ .e + (μ - 1) * (-(R' / cooperatorDensity ρ) *
      (ρ .a + ρ .e) * ρ .b + ((1 - R') / (2 * defectorDensity ρ)) * (ρ .c + ρ .e) * ρ .e) := by
  rfl

@[simp]
theorem qbsRateRHS_c (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsRateRHS μ R' ρ .c = -(1 - R') * ρ .c + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) *
      (ρ .a + ρ .e) * ρ .f - ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * ρ .c) := by
  rfl

@[simp]
theorem qbsRateRHS_d (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsRateRHS μ R' ρ .d = R' * ρ .e + (μ - 1) * ((R' / (2 * cooperatorDensity ρ)) *
      (ρ .a + ρ .e) * ρ .e - ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * ρ .d) := by
  rfl

@[simp]
theorem qbsRateRHS_e (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsRateRHS μ R' ρ .e = -ρ .e + (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) *
      (ρ .b - ρ .e / 2) + ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) *
        (ρ .d - ρ .e / 2)) := by rfl

@[simp]
theorem qbsRateRHS_f (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsRateRHS μ R' ρ .f = R' * ρ .a + (1 - R') * ρ .c +
      (μ - 1) * ((R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * (ρ .a - ρ .f / 2) +
        ((1 - R') / defectorDensity ρ) * (ρ .c + ρ .e) * (ρ .c - ρ .f / 2)) := by rfl

end

end

end Papers.arxiv_2403_10938
