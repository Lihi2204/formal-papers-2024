module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UniformSpace.Dini

/-!
# Multi-Asset Market Setup and Superhedging Functional

This module formalizes the multi-asset financial market setup, consistent pricing measures,
semi-static superhedging strategies, superhedging cost functional, uniform strong arbitrage,
and analytical properties of the superhedging price functional under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.consistentMeasures`: the set of Borel probability measures on
  `Fin d → ℝ` matching prescribed marginal distributions and traded option prices.
* `Papers.arxiv_2404_02343.strategyPayoff`: the total payoff of a semi-static portfolio
  consisting of single-asset bounded continuous payoffs and positions in multi-asset derivatives.
* `Papers.arxiv_2404_02343.superhedgingStrategies`: the set of semi-static portfolios
  dominating a target payoff pointwise.
* `Papers.arxiv_2404_02343.strategyCost`: the initial cost of a semi-static portfolio.
* `Papers.arxiv_2404_02343.erealSuperhedgingPrice` and
  `Papers.arxiv_2404_02343.superhedgingPrice`: the extended-real and real superhedging
  price functionals.
* `Papers.arxiv_2404_02343.IsUniformStrongArbitrage` and
  `Papers.arxiv_2404_02343.ExistsUniformStrongArbitrage`: uniform strong arbitrage strategies
  and absence-of-arbitrage condition.
* `Papers.arxiv_2404_02343.superhedgingPrice_const`: constant calibration of the superhedging
  functional under absence of uniform strong arbitrage.
* `Papers.arxiv_2404_02343.superhedgingPrice_mono`,
  `Papers.arxiv_2404_02343.superhedgingPrice_smul_of_nonneg`,
  `Papers.arxiv_2404_02343.superhedgingPrice_add_le`,
  `Papers.arxiv_2404_02343.convexOn_superhedgingPrice`,
  `Papers.arxiv_2404_02343.abs_superhedgingPrice_le_norm`, and
  `Papers.arxiv_2404_02343.tendsto_superhedgingPrice_of_antitone`: monotonicity, positive
  homogeneity, subadditivity, convexity, norm bound, and order-continuity from above.

## Source correspondence

Formalizes the market setup, equations (2.1)–(2.4) (`\eqref{eq:set-theta}`, `\eqref{eq:cost}`,
`\eqref{eq:primal}`), the definition of uniform strong arbitrage, the structural properties of
`\Phi`, and the constant calibration lemma from Section 2 of
`main.tex` (`arXiv:2404.02343v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Consistent Pricing Measures -/

/-- The set of Borel probability measures on `Fin d → ℝ` consistent with marginal distributions
`ν` and traded multi-asset option prices `p` for payoffs `φ`. -/
@[expose]
def consistentMeasures {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) : Set (Measure (Fin d → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧ (∀ j, μ.map (Function.eval j) = ν j) ∧
    ∀ i, ∫ x, φ i x ∂μ = p i}

/-- Definitional equation for `consistentMeasures`. -/
theorem consistentMeasures_def {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) :
    consistentMeasures ν φ p =
      {μ | IsProbabilityMeasure μ ∧ (∀ j, μ.map (Function.eval j) = ν j) ∧
        ∀ i, ∫ x, φ i x ∂μ = p i} := by
  rfl

/-- Membership characterization for `consistentMeasures`. -/
@[simp, grind =]
theorem mem_consistentMeasures_iff {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (μ : Measure (Fin d → ℝ)) :
    μ ∈ consistentMeasures ν φ p ↔
      IsProbabilityMeasure μ ∧ (∀ j, μ.map (Function.eval j) = ν j) ∧
        ∀ i, ∫ x, φ i x ∂μ = p i := by
  rfl

/-- When `0 < d` and each `ν j` is a probability measure, a measure belongs to
`consistentMeasures ν φ p` if and only if it is a multi-marginal coupling of `ν` pricing each
`φ i` at `p i`. -/
theorem mem_consistentMeasures_iff_isMultiCoupling {d : ℕ} {ι : Type*} (hd : 0 < d)
    (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (μ : Measure (Fin d → ℝ)) :
    μ ∈ consistentMeasures ν φ p ↔
      TauCeti.Measure.IsMultiCoupling μ ν ∧ ∀ i, ∫ x, φ i x ∂μ = p i := by
  rw [mem_consistentMeasures_iff]
  refine ⟨fun ⟨_, hmarg, hint⟩ ↦ ⟨⟨hmarg⟩, hint⟩, fun ⟨hπ, hint⟩ ↦
    ⟨hπ.isProbabilityMeasure ⟨0, hd⟩, hπ.marginal_eq, hint⟩⟩

/-! ### Semi-Static Trading Strategies and Superhedging Functional -/

/-- The bounded continuous payoff of a semi-static trading strategy `(ψ, b)`, combining
single-asset bounded continuous payoffs `ψ j` with weights `b i` on multi-asset payoffs `φ i`. -/
def strategyPayoff {d : ℕ} {ι : Type*} [Fintype ι] (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) : (Fin d → ℝ) →ᵇ ℝ :=
  (∑ j : Fin d, (ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩) +
    ∑ i : ι, b i • φ i

/-- Definitional equation for `strategyPayoff`. -/
theorem strategyPayoff_def {d : ℕ} {ι : Type*} [Fintype ι] (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    strategyPayoff φ ψ b =
      (∑ j : Fin d, (ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩) +
        ∑ i : ι, b i • φ i := by
  rfl

/-- Pointwise evaluation of `strategyPayoff`. -/
@[simp, grind =]
theorem strategyPayoff_apply {d : ℕ} {ι : Type*} [Fintype ι] (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) (x : Fin d → ℝ) :
    strategyPayoff φ ψ b x = (∑ j : Fin d, ψ j (x j)) + ∑ i : ι, b i * φ i x := by
  simp [strategyPayoff]

private lemma strategyPayoff_add {d : ℕ} {ι : Type*} [Fintype ι] (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (ψ₁ ψ₂ : Fin d → (ℝ →ᵇ ℝ)) (b₁ b₂ : ι → ℝ) :
    strategyPayoff φ (ψ₁ + ψ₂) (b₁ + b₂) =
      strategyPayoff φ ψ₁ b₁ + strategyPayoff φ ψ₂ b₂ := by
  ext x
  simp only [strategyPayoff_apply, add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma strategyPayoff_smul {d : ℕ} {ι : Type*} [Fintype ι] (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (c : ℝ) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    strategyPayoff φ (c • ψ) (c • b) = c • strategyPayoff φ ψ b := by
  ext x
  simp only [strategyPayoff_apply, smul_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_assoc, mul_add]

/-- The set of semi-static trading strategies `(ψ, b)` whose payoff dominates `f` pointwise. -/
@[expose]
def superhedgingStrategies {d : ℕ} {ι : Type*} [Fintype ι] (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) : Set ((Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) :=
  {sb | ∀ x, f x ≤ strategyPayoff φ sb.1 sb.2 x}

/-- Definitional equation for `superhedgingStrategies`. -/
theorem superhedgingStrategies_def {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingStrategies φ f = {sb | ∀ x, f x ≤ strategyPayoff φ sb.1 sb.2 x} := by
  rfl

/-- Membership characterization for `superhedgingStrategies`. -/
@[simp, grind =]
theorem mem_superhedgingStrategies_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    (sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) :
    sb ∈ superhedgingStrategies φ f ↔ ∀ x, f x ≤ strategyPayoff φ sb.1 sb.2 x := by
  rfl

/-- Positive homogeneity of `superhedgingStrategies`: for `0 < c`, `Θ(c • f) = c • Θ(f)`. -/
theorem superhedgingStrategies_smul {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingStrategies φ (c • f) = (fun sb ↦ c • sb) '' superhedgingStrategies φ f := by
  ext ⟨ψ, b⟩
  simp only [Set.mem_image, Prod.exists, Prod.smul_mk, Prod.mk.injEq,
    mem_superhedgingStrategies_iff]
  refine ⟨fun h ↦ ⟨c⁻¹ • ψ, c⁻¹ • b, fun x ↦ ?_, smul_inv_smul₀ hc.ne' ψ,
    smul_inv_smul₀ hc.ne' b⟩, ?_⟩
  · have hx := mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr hc.le)
    simpa [strategyPayoff_smul, inv_mul_cancel_left₀ hc.ne'] using hx
  · rintro ⟨ψ', b', h', rfl, rfl⟩ x
    simpa [strategyPayoff_smul] using mul_le_mul_of_nonneg_left (h' x) hc.le

/-- Superadditivity of `superhedgingStrategies`: `Θ(f) + Θ(g) ⊆ Θ(f + g)`. -/
theorem add_mem_superhedgingStrategies {d : ℕ} {ι : Type*} [Fintype ι]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {f g : (Fin d → ℝ) →ᵇ ℝ}
    {sb₁ sb₂ : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)}
    (h₁ : sb₁ ∈ superhedgingStrategies φ f) (h₂ : sb₂ ∈ superhedgingStrategies φ g) :
    sb₁ + sb₂ ∈ superhedgingStrategies φ (f + g) := fun x ↦ by
  simpa [strategyPayoff_add] using add_le_add (h₁ x) (h₂ x)

/-- The initial cost of a semi-static trading strategy `(ψ, b)` under marginal distributions `ν`
and multi-asset option prices `p`. -/
def strategyCost {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ) (p : ι → ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) : ℝ :=
  (∑ j : Fin d, ∫ x, ψ j x ∂(ν j)) + ∑ i : ι, b i * p i

/-- Definitional equation for `strategyCost`. -/
theorem strategyCost_def {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ) (p : ι → ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    strategyCost ν p ψ b = (∑ j : Fin d, ∫ x, ψ j x ∂(ν j)) + ∑ i : ι, b i * p i := by
  rfl

/-- Additivity of `strategyCost` when each marginal `ν j` is a finite measure. -/
theorem strategyCost_add {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    [∀ j, IsFiniteMeasure (ν j)] (p : ι → ℝ) (ψ₁ ψ₂ : Fin d → (ℝ →ᵇ ℝ))
    (b₁ b₂ : ι → ℝ) :
    strategyCost ν p (ψ₁ + ψ₂) (b₁ + b₂) =
      strategyCost ν p ψ₁ b₁ + strategyCost ν p ψ₂ b₂ := by
  simp only [strategyCost_def, Pi.add_apply, add_apply]
  have hint : ∀ j : Fin d,
      ∫ x, ψ₁ j x + ψ₂ j x ∂(ν j) =
        (∫ x, ψ₁ j x ∂(ν j)) + ∫ x, ψ₂ j x ∂(ν j) :=
    fun j ↦ integral_add ((ψ₁ j).integrable (ν j)) ((ψ₂ j).integrable (ν j))
  simp_rw [hint, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
  ring

/-- Positive and scalar homogeneity of `strategyCost`. -/
theorem strategyCost_smul {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (p : ι → ℝ) (c : ℝ) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    strategyCost ν p (c • ψ) (c • b) = c * strategyCost ν p ψ b := by
  simp only [strategyCost_def, Pi.smul_apply, smul_apply, smul_eq_mul]
  have hint : ∀ j : Fin d, ∫ x, c * ψ j x ∂(ν j) = c * ∫ x, ψ j x ∂(ν j) :=
    fun j ↦ integral_const_mul c (ψ j)
  simp_rw [hint, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, mul_add]

/-- Negation of `strategyCost`. -/
theorem strategyCost_neg {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (p : ι → ℝ) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    strategyCost ν p (-ψ) (-b) = -strategyCost ν p ψ b := by
  simp only [strategyCost_def, Pi.neg_apply, neg_apply, integral_neg, neg_mul]
  simp_rw [Finset.sum_neg_distrib]
  ring

/-- The extended-real superhedging price functional `Φ(f)` as an infimum over `EReal`. -/
def erealSuperhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) : EReal :=
  sInf ((fun sb ↦ (strategyCost ν p sb.1 sb.2 : EReal)) '' superhedgingStrategies φ f)

/-- Definitional equation for `erealSuperhedgingPrice`. -/
theorem erealSuperhedgingPrice_def {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    erealSuperhedgingPrice ν φ p f =
      sInf ((fun sb ↦ (strategyCost ν p sb.1 sb.2 : EReal)) '' superhedgingStrategies φ f) := by
  rfl

/-- The real-valued superhedging price functional `Φ(f)`. -/
def superhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) : ℝ :=
  sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) '' superhedgingStrategies φ f)

/-- Definitional equation for `superhedgingPrice`. -/
theorem superhedgingPrice_def {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν φ p f =
      sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) '' superhedgingStrategies φ f) := by
  rfl

/-! ### Uniform Strong Arbitrage -/

/-- A trading strategy `(ψ, b)` is a uniform strong arbitrage if it dominates a strictly positive
constant payoff `ε > 0` everywhere while having nonpositive initial cost. -/
@[expose]
def IsUniformStrongArbitrage {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (ψ, b) ∈ superhedgingStrategies φ (BoundedContinuousFunction.const (Fin d → ℝ) ε) ∧
    strategyCost ν p ψ b ≤ 0

/-- Definitional equivalence for `IsUniformStrongArbitrage`. -/
theorem isUniformStrongArbitrage_def {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    IsUniformStrongArbitrage ν φ p ψ b ↔
      ∃ ε : ℝ, 0 < ε ∧
        (ψ, b) ∈ superhedgingStrategies φ (BoundedContinuousFunction.const (Fin d → ℝ) ε) ∧
        strategyCost ν p ψ b ≤ 0 := by
  rfl

/-- Expanded pointwise characterization of `IsUniformStrongArbitrage`. -/
theorem isUniformStrongArbitrage_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    IsUniformStrongArbitrage ν φ p ψ b ↔
      ∃ ε : ℝ, 0 < ε ∧ (∀ x, ε ≤ strategyPayoff φ ψ b x) ∧ strategyCost ν p ψ b ≤ 0 := by
  simp [IsUniformStrongArbitrage]

/-- Existence of a uniform strong arbitrage strategy in the market. -/
@[expose]
def ExistsUniformStrongArbitrage {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) : Prop :=
  ∃ ψ b, IsUniformStrongArbitrage ν φ p ψ b

/-- Definitional equivalence for `ExistsUniformStrongArbitrage`. -/
theorem existsUniformStrongArbitrage_def {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) :
    ExistsUniformStrongArbitrage ν φ p ↔ ∃ ψ b, IsUniformStrongArbitrage ν φ p ψ b := by
  rfl

/-- Expanded pointwise characterization of `ExistsUniformStrongArbitrage`. -/
theorem existsUniformStrongArbitrage_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) :
    ExistsUniformStrongArbitrage ν φ p ↔
      ∃ ψ b, ∃ ε : ℝ, 0 < ε ∧ (∀ x, ε ≤ strategyPayoff φ ψ b x) ∧
        strategyCost ν p ψ b ≤ 0 := by
  simp [ExistsUniformStrongArbitrage, isUniformStrongArbitrage_iff]

/-! ### Structural Properties and Constant Calibration -/

private def constStrategy {d : ℕ} {ι : Type*} (hd : 0 < d) (c : ℝ) :
    (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) :=
  (fun j ↦ if j = ⟨0, hd⟩ then BoundedContinuousFunction.const ℝ c else 0, 0)

private lemma strategyPayoff_constStrategy {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (c : ℝ) (x : Fin d → ℝ) :
    strategyPayoff φ (constStrategy (ι := ι) hd c).1 (constStrategy (ι := ι) hd c).2 x = c := by
  simp only [strategyPayoff_apply, constStrategy]
  have hterm : ∀ j : Fin d,
      (if j = ⟨0, hd⟩ then BoundedContinuousFunction.const ℝ c else 0) (x j) =
        if j = ⟨0, hd⟩ then c else 0 := by
    intro j
    split_ifs <;> simp
  simp [hterm]

private lemma strategyCost_constStrategy {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (p : ι → ℝ) (c : ℝ) :
    strategyCost ν p (constStrategy (ι := ι) hd c).1 (constStrategy (ι := ι) hd c).2 = c := by
  simp only [constStrategy, strategyCost_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero]
  have hterm : ∀ j : Fin d,
      (∫ x, (if j = ⟨0, hd⟩ then BoundedContinuousFunction.const ℝ c else 0) x ∂(ν j)) =
        if j = ⟨0, hd⟩ then c else 0 := by
    intro j
    split_ifs <;> simp
  simp [hterm]

/-- For `0 < d`, every bounded continuous payoff admits at least one superhedging strategy. -/
theorem superhedgingStrategies_nonempty {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    (superhedgingStrategies φ f).Nonempty := by
  refine ⟨constStrategy hd ‖f‖, fun x ↦ ?_⟩
  rw [strategyPayoff_constStrategy]
  exact f.apply_le_norm x

/-- Weak duality inequality: for any consistent measure `μ` and superhedging strategy `(ψ, b)`
for `f`, the expected payoff under `μ` is bounded above by the strategy cost. -/
theorem integral_le_strategyCost_of_mem_consistentMeasures {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {f : (Fin d → ℝ) →ᵇ ℝ} {μ : Measure (Fin d → ℝ)}
    {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ}
    (hμ : μ ∈ consistentMeasures ν φ p)
    (hsb : (ψ, b) ∈ superhedgingStrategies φ f) :
    ∫ x, f x ∂μ ≤ strategyCost ν p ψ b := by
  rw [mem_consistentMeasures_iff] at hμ
  rcases hμ with ⟨hprob, hmarg, hint⟩
  rw [mem_superhedgingStrategies_iff] at hsb
  have hle : ∫ x, f x ∂μ ≤ ∫ x, strategyPayoff φ ψ b x ∂μ :=
    integral_mono (f.integrable μ) ((strategyPayoff φ ψ b).integrable μ) hsb
  let f₁ : (Fin d → ℝ) →ᵇ ℝ :=
    ∑ j : Fin d, (ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩
  let f₂ : (Fin d → ℝ) →ᵇ ℝ := ∑ i : ι, b i • φ i
  have hpayoff : strategyPayoff φ ψ b = f₁ + f₂ := strategyPayoff_def φ ψ b
  have heval : ∫ x, strategyPayoff φ ψ b x ∂μ = strategyCost ν p ψ b := by
    rw [hpayoff]
    have hadd : ∫ x, (f₁ + f₂) x ∂μ = (∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ := by
      simpa only [add_apply] using integral_add (f₁.integrable μ) (f₂.integrable μ)
    rw [hadd]
    have hf₁ : ∫ x, f₁ x ∂μ = ∑ j : Fin d, ∫ y, ψ j y ∂(ν j) := by
      have hsum : ∀ x, f₁ x =
          ∑ j : Fin d, ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩) x :=
        fun x ↦ by simp [f₁]
      simp_rw [hsum]
      rw [integral_finsetSum Finset.univ fun j _ ↦
        ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩).integrable μ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hmarg j]
      exact (integral_map (measurable_pi_apply j).aemeasurable
        (ψ j).continuous.aestronglyMeasurable).symm
    have hf₂ : ∫ x, f₂ x ∂μ = ∑ i : ι, b i * p i := by
      have hsum : ∀ x, f₂ x = ∑ i : ι, (b i • φ i) x :=
        fun x ↦ by simp [f₂]
      simp_rw [hsum]
      rw [integral_finsetSum Finset.univ fun i _ ↦ (b i • φ i).integrable μ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]
      rw [integral_const_mul, hint i]
    rw [hf₁, hf₂, strategyCost_def]
  exact hle.trans_eq heval

private lemma const_le_strategyCost_of_mem {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) {m : ℝ}
    {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ}
    (hsb : (ψ, b) ∈ superhedgingStrategies φ (BoundedContinuousFunction.const (Fin d → ℝ) m)) :
    m ≤ strategyCost ν p ψ b := by
  by_contra! hlt
  set ε : ℝ := m - strategyCost ν p ψ b
  have hε : 0 < ε := sub_pos.mpr hlt
  let ψ' : Fin d → (ℝ →ᵇ ℝ) := fun j ↦
    if j = ⟨0, hd⟩ then ψ j - BoundedContinuousFunction.const ℝ (m - ε) else ψ j
  have hsuper' :
      (ψ', b) ∈ superhedgingStrategies φ (BoundedContinuousFunction.const (Fin d → ℝ) ε) := by
    intro x
    simp only [BoundedContinuousFunction.const_apply, strategyPayoff_apply, ψ']
    have hsplit : ∀ j : Fin d,
        (if j = ⟨0, hd⟩ then ψ j - BoundedContinuousFunction.const ℝ (m - ε) else ψ j) (x j) =
          ψ j (x j) - if j = ⟨0, hd⟩ then m - ε else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hx := hsb x
    simp only [BoundedContinuousFunction.const_apply, strategyPayoff_apply] at hx
    linarith
  have hcost' : strategyCost ν p ψ' b ≤ 0 := by
    simp only [strategyCost_def, ψ']
    have hint : ∀ j : Fin d,
        (∫ x, (if j = ⟨0, hd⟩ then ψ j - BoundedContinuousFunction.const ℝ (m - ε) else ψ j) x
          ∂(ν j)) = (∫ x, ψ j x ∂(ν j)) - if j = ⟨0, hd⟩ then m - ε else 0 := by
      intro j
      split_ifs with hj
      · simp only [sub_apply, BoundedContinuousFunction.const_apply]
        rw [integral_sub ((ψ j).integrable (ν j)) (integrable_const (m - ε)), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      · simp
    simp_rw [hint, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcost_def : strategyCost ν p ψ b = (∑ j : Fin d, ∫ x, ψ j x ∂(ν j)) + ∑ i : ι, b i * p i :=
      rfl
    linarith
  exact hNA ⟨ψ', b, ε, hε, hsuper', hcost'⟩

/-- Constant calibration lemma: in the absence of uniform strong arbitrage, the superhedging
price of a constant payoff `m` equals `m`. -/
theorem superhedgingPrice_const {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (m : ℝ) :
    superhedgingPrice ν φ p (BoundedContinuousFunction.const (Fin d → ℝ) m) = m := by
  rw [superhedgingPrice_def]
  have hlb : m ∈ lowerBounds ((fun sb ↦ strategyCost ν p sb.1 sb.2) ''
      superhedgingStrategies φ (BoundedContinuousFunction.const (Fin d → ℝ) m)) := by
    rintro _ ⟨⟨ψ, b⟩, hsb, rfl⟩
    exact const_le_strategyCost_of_mem hd hNA hsb
  have hmem : m ∈ (fun sb ↦ strategyCost ν p sb.1 sb.2) ''
      superhedgingStrategies φ (BoundedContinuousFunction.const (Fin d → ℝ) m) := by
    refine ⟨constStrategy hd m, ?_, strategyCost_constStrategy hd ν p m⟩
    rw [mem_superhedgingStrategies_iff]
    intro x
    rw [strategyPayoff_constStrategy]
    rfl
  exact le_antisymm (csInf_le ⟨m, hlb⟩ hmem) (le_csInf ⟨m, hmem⟩ hlb)

/-- Under absence of uniform strong arbitrage, the set of costs of superhedging strategies for
any bounded continuous payoff `f` is bounded below (by `-‖f‖`). -/
theorem bddBelow_strategyCost_image {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    BddBelow ((fun sb ↦ strategyCost ν p sb.1 sb.2) '' superhedgingStrategies φ f) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨⟨ψ, b⟩, hsb, rfl⟩
  refine const_le_strategyCost_of_mem hd hNA (fun x ↦ ?_)
  simp only [BoundedContinuousFunction.const_apply]
  exact (f.neg_norm_le_apply x).trans (hsb x)

/-- Under absence of uniform strong arbitrage, the extended-real superhedging price agrees with
the real-valued superhedging price coerced to `EReal`. -/
theorem erealSuperhedgingPrice_eq_coe {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    erealSuperhedgingPrice ν φ p f = (superhedgingPrice ν φ p f : EReal) := by
  rw [erealSuperhedgingPrice_def, superhedgingPrice_def]
  set S : Set ℝ := (fun sb ↦ strategyCost ν p sb.1 sb.2) '' superhedgingStrategies φ f
  have himg : (fun sb ↦ (strategyCost ν p sb.1 sb.2 : EReal)) '' superhedgingStrategies φ f =
      Real.toEReal '' S := by
    rw [← Set.image_image]
  rw [himg]
  have hS_ne : S.Nonempty := (superhedgingStrategies_nonempty hd φ f).image _
  have hS_bdd : BddBelow S := bddBelow_strategyCost_image hd hNA f
  refine le_antisymm ?_ (le_sInf ?_)
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    obtain ⟨b, hb⟩ := hS_bdd
    have hz_ge : (b : EReal) ≤ sInf (Real.toEReal '' S) :=
      le_sInf fun y ⟨x, hx, hy⟩ ↦ hy ▸ EReal.coe_le_coe (hb hx)
    have hz_le : sInf (Real.toEReal '' S) ≤ (x₀ : EReal) :=
      sInf_le (Set.mem_image_of_mem Real.toEReal hx₀)
    have hz_bot : sInf (Real.toEReal '' S) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot b) hz_ge
    have hz_top : sInf (Real.toEReal '' S) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top x₀) hz_le
    have hcoe : ((sInf (Real.toEReal '' S)).toReal : EReal) = sInf (Real.toEReal '' S) :=
      EReal.coe_toReal hz_top hz_bot
    rw [← hcoe]
    refine EReal.coe_le_coe (le_csInf ⟨x₀, hx₀⟩ fun x hx ↦ ?_)
    exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ sInf_le (Set.mem_image_of_mem Real.toEReal hx))
  · rintro y ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe (csInf_le hS_bdd hx)

/-- Monotonicity of `superhedgingPrice`: if `f ≤ g` pointwise, then `Φ(f) ≤ Φ(g)`. -/
theorem superhedgingPrice_mono {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) {f g : (Fin d → ℝ) →ᵇ ℝ} (hfg : f ≤ g) :
    superhedgingPrice ν φ p f ≤ superhedgingPrice ν φ p g := by
  rw [superhedgingPrice_def, superhedgingPrice_def]
  refine csInf_le_csInf (bddBelow_strategyCost_image hd hNA f)
    ((superhedgingStrategies_nonempty hd φ g).image _) ?_
  exact Set.image_mono fun sb hsb x ↦ (hfg x).trans (hsb x)

/-- Positive homogeneity of `superhedgingPrice`: for `c ≥ 0`, `Φ(c • f) = c * Φ(f)`. -/
theorem superhedgingPrice_smul_of_nonneg {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) {c : ℝ} (hc : 0 ≤ c)
    (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν φ p (c • f) = c * superhedgingPrice ν φ p f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hzero : (0 : ℝ) • f = BoundedContinuousFunction.const (Fin d → ℝ) 0 := by
      ext x
      simp
    rw [hzero, superhedgingPrice_const hd hNA 0, zero_mul]
  · rw [superhedgingPrice_def, superhedgingPrice_def]
    set S : Set ℝ := (fun sb ↦ strategyCost ν p sb.1 sb.2) '' superhedgingStrategies φ f
    have hS_ne : S.Nonempty := (superhedgingStrategies_nonempty hd φ f).image _
    have hS_bdd : BddBelow S := bddBelow_strategyCost_image hd hNA f
    have himg : (fun sb ↦ strategyCost ν p sb.1 sb.2) '' superhedgingStrategies φ (c • f) =
        (fun y ↦ c * y) '' S := by
      ext y
      simp only [Set.mem_image, Prod.exists, S]
      constructor
      · rintro ⟨ψ, b, hsb, rfl⟩
        refine ⟨strategyCost ν p (c⁻¹ • ψ) (c⁻¹ • b), ⟨c⁻¹ • ψ, c⁻¹ • b, fun x ↦ ?_, rfl⟩, ?_⟩
        · have hx := hsb x
          simp only [strategyPayoff_smul, smul_apply, smul_eq_mul] at hx ⊢
          calc
            f x = c⁻¹ * (c * f x) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
            _ ≤ c⁻¹ * strategyPayoff φ ψ b x :=
              mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc)
        · rw [strategyCost_smul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      · rintro ⟨z, ⟨ψ, b, hsb, rfl⟩, rfl⟩
        refine ⟨c • ψ, c • b, fun x ↦ ?_, strategyCost_smul ν p c ψ b⟩
        simp only [strategyPayoff_smul, smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hsb x) hc
    rw [himg]
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf hS_ne fun x hx ↦ ?_
      rw [div_le_iff₀' hc_pos]
      exact csInf_le (Monotone.map_bddBelow
        (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hc) hS_bdd) ⟨x, hx, rfl⟩
    · refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd hx) hc

/-- Subadditivity of `superhedgingPrice`: `Φ(f + g) ≤ Φ(f) + Φ(g)`. -/
theorem superhedgingPrice_add_le {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f g : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν φ p (f + g) ≤ superhedgingPrice ν φ p f + superhedgingPrice ν φ p g := by
  rw [superhedgingPrice_def, superhedgingPrice_def, superhedgingPrice_def]
  rw [← sub_le_iff_le_add]
  refine le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) ?_
  rintro _ ⟨⟨ψ₁, b₁⟩, hsb₁, rfl⟩
  rw [sub_le_comm]
  refine le_csInf ((superhedgingStrategies_nonempty hd φ g).image _) ?_
  rintro _ ⟨⟨ψ₂, b₂⟩, hsb₂, rfl⟩
  rw [sub_le_iff_le_add', ← strategyCost_add]
  refine csInf_le (bddBelow_strategyCost_image hd hNA (f + g)) ⟨(ψ₁ + ψ₂, b₁ + b₂), fun x ↦ ?_, rfl⟩
  rw [strategyPayoff_add, add_apply, add_apply]
  exact add_le_add (hsb₁ x) (hsb₂ x)

/-- Convexity of `superhedgingPrice` on `(Fin d → ℝ) →ᵇ ℝ`. -/
theorem convexOn_superhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) :
    ConvexOn ℝ Set.univ (superhedgingPrice ν φ p) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb _ ↦ ?_⟩
  exact (superhedgingPrice_add_le hd hNA (a • f) (b • g)).trans <|
    add_le_add (superhedgingPrice_smul_of_nonneg hd hNA ha f).le
      (superhedgingPrice_smul_of_nonneg hd hNA hb g).le

/-- Norm bound for `superhedgingPrice`: `|Φ(f)| ≤ ‖f‖`. -/
theorem abs_superhedgingPrice_le_norm {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    |superhedgingPrice ν φ p f| ≤ ‖f‖ := by
  have hlower : BoundedContinuousFunction.const (Fin d → ℝ) (-‖f‖) ≤ f :=
    fun x ↦ f.neg_norm_le_apply x
  have hupper : f ≤ BoundedContinuousFunction.const (Fin d → ℝ) ‖f‖ :=
    fun x ↦ f.apply_le_norm x
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      -‖f‖ = superhedgingPrice ν φ p (BoundedContinuousFunction.const (Fin d → ℝ) (-‖f‖)) :=
        (superhedgingPrice_const hd hNA (-‖f‖)).symm
      _ ≤ superhedgingPrice ν φ p f := superhedgingPrice_mono hd hNA hlower
  · calc
      superhedgingPrice ν φ p f
        ≤ superhedgingPrice ν φ p (BoundedContinuousFunction.const (Fin d → ℝ) ‖f‖) :=
        superhedgingPrice_mono hd hNA hupper
      _ = ‖f‖ := superhedgingPrice_const hd hNA ‖f‖

/-! ### Order-Continuity from Above -/

private def cutoffBCF (R : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t ↦ min 1 (max 0 (|t| - R)), by fun_prop⟩ 1
    (fun s t ↦ by
      rw [Real.dist_eq]
      change |min 1 (max 0 (|s| - R)) - min 1 (max 0 (|t| - R))| ≤ 1
      have hs0 : 0 ≤ min 1 (max 0 (|s| - R)) := le_min zero_le_one (le_max_left 0 _)
      have hs1 : min 1 (max 0 (|s| - R)) ≤ 1 := min_le_left 1 _
      have ht0 : 0 ≤ min 1 (max 0 (|t| - R)) := le_min zero_le_one (le_max_left 0 _)
      have ht1 : min 1 (max 0 (|t| - R)) ≤ 1 := min_le_left 1 _
      exact abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma cutoffBCF_nonneg (R t : ℝ) : 0 ≤ cutoffBCF R t :=
  le_min zero_le_one (le_max_left 0 _)

private lemma cutoffBCF_le_one (R t : ℝ) : cutoffBCF R t ≤ 1 :=
  min_le_left 1 _

private lemma cutoffBCF_eq_zero_of_mem_closedBall {R t : ℝ} (ht : t ∈ Metric.closedBall (0 : ℝ) R) :
    cutoffBCF R t = 0 := by
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
  change min 1 (max 0 (|t| - R)) = 0
  have hle : |t| - R ≤ 0 := sub_nonpos.mpr ht
  rw [max_eq_left hle]
  exact min_eq_right zero_le_one

private lemma cutoffBCF_eq_one_of_notMem_Icc {R t : ℝ} (ht : t ∉ Set.Icc (-R - 1) (R + 1)) :
    cutoffBCF R t = 1 := by
  change min 1 (max 0 (|t| - R)) = 1
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  have h1 : 1 ≤ |t| - R := by
    rcases ht with hlt | hgt
    · have : R + 1 < -t := by linarith
      have : R + 1 < |t| := this.trans_le (neg_le_abs t)
      linarith
    · have : R + 1 < |t| := hgt.trans_le (le_abs_self t)
      linarith
  exact min_eq_left (h1.trans (le_max_right 0 _))

private lemma integral_cutoffBCF_le {R : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ t, cutoffBCF R t ∂μ ≤ μ.real (Metric.closedBall (0 : ℝ) R)ᶜ := by
  let ind : ℝ → ℝ := (Metric.closedBall (0 : ℝ) R)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind μ :=
    (integrableOn_const (C := (1 : ℝ)) (s := (Metric.closedBall (0 : ℝ) R)ᶜ)).integrable_indicator
      measurableSet_closedBall.compl
  have hle : ∀ t, cutoffBCF R t ≤ ind t := by
    intro t
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) R
    · simp [ind, ht, cutoffBCF_eq_zero_of_mem_closedBall ht]
    · simp [ind, ht, cutoffBCF_le_one R t]
  have hint_ind : ∫ t, ind t ∂μ = μ.real (Metric.closedBall (0 : ℝ) R)ᶜ := by
    simp [ind, integral_indicator measurableSet_closedBall.compl]
  exact (integral_mono ((cutoffBCF R).integrable μ) hind_int hle).trans_eq hint_ind

/-- Order-continuity from above: under absence of uniform strong arbitrage, if `u` is an antitone
sequence in `(Fin d → ℝ) →ᵇ ℝ` converging pointwise to `0`, then `Φ(u n)` converges to `0`. -/
theorem tendsto_superhedgingPrice_of_antitone {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p)
    {u : ℕ → ((Fin d → ℝ) →ᵇ ℝ)} (hu_anti : Antitone u)
    (hu_lim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ superhedgingPrice ν φ p (u n)) atTop (𝓝 0) := by
  have hu_nonneg : ∀ n x, 0 ≤ u n x := fun n x ↦
    le_of_tendsto_of_tendsto (hu_lim x) tendsto_const_nhds
      (eventually_atTop.mpr ⟨n, fun m hm ↦ hu_anti hm x⟩)
  have hprice_nonneg : ∀ n, 0 ≤ superhedgingPrice ν φ p (u n) := by
    intro n
    rw [← superhedgingPrice_const hd hNA 0]
    exact superhedgingPrice_mono hd hNA (fun x ↦ hu_nonneg n x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ‖u 0‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hu_le_M : ∀ n x, u n x ≤ M := fun n x ↦
    (hu_anti (Nat.zero_le n) x).trans
      ((u 0).apply_le_norm x |>.trans (le_add_of_nonneg_right zero_le_one))
  have htight : ∀ j : Fin d,
      Tendsto (fun r : ℝ ↦ (ν j).real (Metric.closedBall (0 : ℝ) r)ᶜ) atTop (𝓝 0) := by
    intro j
    have h1 : Tendsto (fun r : ℝ ↦ (ν j) (Metric.closedBall (0 : ℝ) r)ᶜ) atTop (𝓝 0) := by
      simpa only [iSup_singleton] using tendsto_measure_compl_closedBall_of_isTightMeasureSet
        (isTightMeasureSet_singleton (μ := ν j)) 0
    have h2 : Tendsto (fun r : ℝ ↦ ((ν j) (Metric.closedBall (0 : ℝ) r)ᶜ).toReal) atTop
        (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    simpa [Measure.real_def] using h2
  have hRj : ∀ j : Fin d, ∃ Rj : ℝ, ∀ r ≥ Rj,
      (ν j).real (Metric.closedBall (0 : ℝ) r)ᶜ < ε / (2 * d * M) := by
    intro j
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hδ : 0 < ε / (2 * d * M) := by positivity
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using
      (Metric.tendsto_atTop.mp (htight j) (ε / (2 * d * M)) hδ)
  choose Rj hRj_spec using hRj
  set R : ℝ := ∑ j : Fin d, max (Rj j) 0
  have hR_ge : ∀ j : Fin d, Rj j ≤ R := fun j ↦
    (le_max_left (Rj j) 0).trans
      (Finset.single_le_sum (fun k _ ↦ le_max_right (Rj k) 0) (Finset.mem_univ j))
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R - 1) (R + 1)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdini : TendstoUniformlyOn (fun n x ↦ u n x) 0 atTop K :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto hK_compact
      (fun n ↦ (u n).continuous.continuousOn) (fun x _ m n hmn ↦ hu_anti hmn x)
      continuousOn_const (fun x _ ↦ hu_lim x)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ : 0 < ε / (2 * d) := by positivity
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hdini (ε / (2 * d)) hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hprice_nonneg n)]
  let ψ : Fin d → (ℝ →ᵇ ℝ) := fun _ ↦
    BoundedContinuousFunction.const ℝ (ε / (2 * d)) + M • cutoffBCF R
  have hsuper : (ψ, (0 : ι → ℝ)) ∈ superhedgingStrategies φ (u n) := by
    intro x
    simp only [strategyPayoff_apply, ψ, add_apply, BoundedContinuousFunction.const_apply,
      smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hconst_sum : (d : ℝ) * (ε / (2 * d)) = ε / 2 := by
      field_simp
    rw [hconst_sum]
    by_cases hx : x ∈ K
    · have hun : u n x < ε / (2 * d) := by
        have hdist := hN n hn x hx
        rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hu_nonneg n x)] at hdist
        exact hdist
      have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      have hdiv : ε / (2 * d) ≤ ε / 2 :=
        div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
      have hcut_nonneg : 0 ≤ M * ∑ j : Fin d, cutoffBCF R (x j) :=
        mul_nonneg hM_pos.le (Finset.sum_nonneg fun j _ ↦ cutoffBCF_nonneg R (x j))
      linarith
    · simp only [K, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      have hcut_ge_one : 1 ≤ ∑ j : Fin d, cutoffBCF R (x j) := by
        calc
          1 = cutoffBCF R (x j₀) := (cutoffBCF_eq_one_of_notMem_Icc hj₀).symm
          _ ≤ ∑ j : Fin d, cutoffBCF R (x j) :=
            Finset.single_le_sum (fun j _ ↦ cutoffBCF_nonneg R (x j)) (Finset.mem_univ j₀)
      have hM_le : u n x ≤ M * ∑ j : Fin d, cutoffBCF R (x j) := by
        calc
          u n x ≤ M := hu_le_M n x
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * ∑ j : Fin d, cutoffBCF R (x j) :=
            mul_le_mul_of_nonneg_left hcut_ge_one hM_pos.le
      linarith
  have hcost_lt : strategyCost ν p ψ (0 : ι → ℝ) < ε := by
    simp only [strategyCost_def, ψ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hterm_lt : ∀ j : Fin d,
        ∫ t, (BoundedContinuousFunction.const ℝ (ε / (2 * d)) + M • cutoffBCF R) t ∂(ν j) <
          ε / d := by
      intro j
      simp only [add_apply, BoundedContinuousFunction.const_apply, smul_apply, smul_eq_mul]
      rw [integral_add (integrable_const _) ((cutoffBCF R).integrable (ν j) |>.const_mul M),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      have hint_cut : ∫ t, cutoffBCF R t ∂(ν j) ≤ (ν j).real (Metric.closedBall (0 : ℝ) R)ᶜ :=
        integral_cutoffBCF_le (ν j)
      have hmeas_lt : (ν j).real (Metric.closedBall (0 : ℝ) R)ᶜ < ε / (2 * d * M) :=
        hRj_spec j R (hR_ge j)
      have hmul_lt : M * ∫ t, cutoffBCF R t ∂(ν j) < ε / (2 * d) := by
        calc
          M * ∫ t, cutoffBCF R t ∂(ν j)
            ≤ M * (ν j).real (Metric.closedBall (0 : ℝ) R)ᶜ :=
            mul_le_mul_of_nonneg_left hint_cut hM_pos.le
          _ < M * (ε / (2 * d * M)) := mul_lt_mul_of_pos_left hmeas_lt hM_pos
          _ = ε / (2 * d) := by field_simp
      have hhalf : ε / (2 * d) + ε / (2 * d) = ε / d := by ring
      linarith
    calc
      ∑ j : Fin d, ∫ t, (BoundedContinuousFunction.const ℝ (ε / (2 * d)) + M • cutoffBCF R) t
          ∂(ν j)
        < ∑ _j : Fin d, ε / d :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j _ ↦ hterm_lt j)
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have hprice_le : superhedgingPrice ν φ p (u n) ≤ strategyCost ν p ψ (0 : ι → ℝ) := by
    rw [superhedgingPrice_def]
    exact csInf_le (bddBelow_strategyCost_image hd hNA (u n)) ⟨(ψ, 0), hsuper, rfl⟩
  exact hprice_le.trans_lt hcost_lt

end Papers.arxiv_2404_02343

end
