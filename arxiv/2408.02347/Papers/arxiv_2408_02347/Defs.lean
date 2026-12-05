module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Sum
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Filter
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Core Definitions for High-Dimensional Equivalence and Product Testing

This module defines the probability distributions, statistical divergence measures, slice-wise
divergences, subcube/prefix/marginal/interval conditional oracle models, and property-testing
interfaces from Tomer Adar, Eldar Fischer, and Amit Levi, *Improved Bounds for High-Dimensional
Equivalence and Product Testing using Subcube Queries* (`arXiv:2408.02347`, Sections 4 and 6).

All finite distributions use Mathlib's `PMF` with `Cslib.Probability.PMF.instMetricSpace` (total
variation distance), `Cslib.Probability.PMF.pi` (product distributions), `PMF.filter` (conditional
distributions), `Cslib.Probability.PMF.coin` (Bernoulli distributions), and adaptive randomized
oracle algorithms modeled via `Cslib.ProbOracleComp` with worst-case query budgets
`Cslib.ProbOracleComp.IsQueryBounded`.

## Main definitions

- `bernoulliPMF`: Bernoulli distribution `Ber(p)` over `Bool` (`main.tex:275`).
- `tvDist`, `klDiv`, `klDivNat`: total-variation distance and base-2 / natural-log KL divergence
  (`main.tex:279`).
- `condDist`, `restrictDist`, `coordMarginal`: conditional and index-restricted distributions
  (`main.tex:283-289`).
- `productDist`, `IsProductDist`, `marginalsProduct`: product distributions (`main.tex:326`).
- `SingleBitDivergence`, `singleBitTV`, `singleBitKL`, `singleBitKLNat`, `singleBitChiSq`,
  `slicewiseDiv`: single-bit and slice-wise divergences (`main.tex:342-355`).
- Binary and general-alphabet oracle models: `binSubcubeOracle`, `binPrefixOracle`,
  `binMargSubcubeOracle`, `binMargPrefixOracle`, `intervalOracle`, `subcubeOracle`,
  `prefixOracle`, `margSubcubeOracle`, `margPrefixOracle`, `sampleOracle`
  (`main.tex:296-318, 801-818`).
- `evalOracle`, `acceptProb`, `IsEpsTester`, `IsEquivTester`: oracle execution semantics and
  `ε`-testers (`main.tex:322-336`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Bernoulli, conditional, restricted, and product distributions -/

/-- Bernoulli distribution `Ber(p)` over `{0, 1}` (represented as `Bool`, with `true` for `1`),
for `p ∈ [0, 1]` (`main.tex:275`). -/
noncomputable def bernoulliPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  Cslib.Probability.PMF.coin ⟨p, hp⟩

/-- The probability that `bernoulliPMF p hp` outputs `true` (`1`) is `p`. -/
@[simp] theorem bernoulliPMF_true_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p hp true).toReal = p := by
  simp [bernoulliPMF, Cslib.Probability.PMF.coin_apply_toReal]

/-- The probability that `bernoulliPMF p hp` outputs `false` (`0`) is `1 - p`. -/
@[simp] theorem bernoulliPMF_false_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p hp false).toReal = 1 - p := by
  simp [bernoulliPMF, Cslib.Probability.PMF.coin_apply_toReal]

/-- Total-variation distance `d_TV(μ, τ) = (1/2) ∑_x |μ(x) - τ(x)|` between two distributions
over a finite set (`main.tex:279`). -/
noncomputable def tvDist {α : Type*} [Fintype α] (μ τ : PMF α) : ℝ :=
  dist μ τ

/-- Explicit `L¹` formula for total-variation distance. -/
theorem tvDist_eq_sum {α : Type*} [Fintype α] (μ τ : PMF α) :
    tvDist μ τ = (∑ x : α, |(μ x).toReal - (τ x).toReal|) / 2 :=
  Cslib.Probability.PMF.dist_eq μ τ

/-- Total-variation distance is symmetric. -/
theorem tvDist_comm {α : Type*} [Fintype α] (μ τ : PMF α) :
    tvDist μ τ = tvDist τ μ :=
  dist_comm μ τ

/-- Total-variation distance is nonnegative. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (μ τ : PMF α) :
    0 ≤ tvDist μ τ :=
  dist_nonneg

/-- Total-variation distance is at most `1`. -/
theorem tvDist_le_one {α : Type*} [Fintype α] (μ τ : PMF α) :
    tvDist μ τ ≤ 1 :=
  Cslib.Probability.PMF.dist_le_one μ τ

/-- Total-variation distance vanishes iff the distributions are equal. -/
theorem tvDist_eq_zero_iff {α : Type*} [Fintype α] {μ τ : PMF α} :
    tvDist μ τ = 0 ↔ μ = τ :=
  dist_eq_zero

/-- Triangle inequality for total-variation distance. -/
theorem tvDist_triangle {α : Type*} [Fintype α] (μ ν τ : PMF α) :
    tvDist μ τ ≤ tvDist μ ν + tvDist ν τ :=
  dist_triangle μ ν τ

/-- Data-processing inequality for total-variation distance under deterministic maps. -/
theorem tvDist_map_le {α β : Type*} [Fintype α] [Fintype β]
    (μ τ : PMF α) (f : α → β) :
    tvDist (μ.map f) (τ.map f) ≤ tvDist μ τ :=
  Cslib.Probability.PMF.dist_map_le μ τ f

/-- Data-processing inequality for total-variation distance under Markov kernels. -/
theorem tvDist_bind_le {α β : Type*} [Fintype α] [Fintype β]
    (μ τ : PMF α) (k : α → PMF β) :
    tvDist (μ.bind k) (τ.bind k) ≤ tvDist μ τ :=
  Cslib.Probability.PMF.dist_bind_le μ τ k

/-- An injective map preserves total-variation distance. -/
theorem tvDist_map_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (μ τ : PMF α) {f : α → β} (hf : Function.Injective f) :
    tvDist (μ.map f) (τ.map f) = tvDist μ τ :=
  Cslib.Probability.PMF.dist_map_of_injective μ τ hf

/-- Event-difference upper bound for total-variation distance. -/
theorem abs_toOuterMeasure_sub_le_tvDist {α : Type*} [Fintype α]
    (μ τ : PMF α) (E : Set α) :
    |(μ.toOuterMeasure E).toReal - (τ.toOuterMeasure E).toReal| ≤ tvDist μ τ :=
  Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist μ τ E

/-- Total-variation distance equals the maximum event-probability difference (`main.tex:279`). -/
theorem tvDist_eq_sup_event {α : Type*} [Fintype α] (μ τ : PMF α) :
    ∃ E : Set α, |(μ.toOuterMeasure E).toReal - (τ.toOuterMeasure E).toReal| = tvDist μ τ := by
  classical
  refine ⟨{x | (τ x).toReal < (μ x).toReal}, ?_⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, tvDist,
    Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  have h1 : (∑ x : α, if x ∈ {x | (τ x).toReal < (μ x).toReal} then (μ x).toReal else 0) -
      (∑ x : α, if x ∈ {x | (τ x).toReal < (μ x).toReal} then (τ x).toReal else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => (τ x).toReal < (μ x).toReal),
        ((μ x).toReal - (τ x).toReal) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  rw [h1, abs_of_nonneg]
  exact Finset.sum_nonneg fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    linarith

/-- Natural-logarithm KL-divergence `∑_x μ(x) ln(μ(x) / τ(x))`. -/
noncomputable def klDivNat {α : Type*} [Fintype α] (μ τ : PMF α) : ℝ :=
  ∑ x : α, (μ x).toReal * Real.log ((μ x).toReal / (τ x).toReal)

/-- Base-2 KL-divergence `D_KL(μ, τ) = E_{x ~ μ}[log₂(μ(x) / τ(x))]` (`main.tex:279`). -/
noncomputable def klDiv {α : Type*} [Fintype α] (μ τ : PMF α) : ℝ :=
  ∑ x : α, (μ x).toReal * Real.logb 2 ((μ x).toReal / (τ x).toReal)

/-- Conversion between base-2 and natural-logarithm KL-divergence. -/
theorem klDiv_eq_klDivNat_div_log_two {α : Type*} [Fintype α] (μ τ : PMF α) :
    klDiv μ τ = klDivNat μ τ / Real.log 2 := by
  simp only [klDiv, klDivNat, Real.logb, Finset.sum_div, mul_div_assoc]

/-- Conditional distribution `μ|^B` given an event `B` of positive `μ`-probability
(`main.tex:283`). -/
noncomputable def condDist {α : Type*} (μ : PMF α) (B : Set α)
    (hB : ∃ x ∈ B, x ∈ μ.support) : PMF α :=
  μ.filter B hB

/-- Pointwise formula for the conditional distribution `μ|^B` on `x ∈ B` (`main.tex:284`). -/
theorem condDist_apply_toReal_of_mem {α : Type*} (μ : PMF α) (B : Set α)
    (hB : ∃ x ∈ B, x ∈ μ.support) {x : α} (hx : x ∈ B) :
    (condDist μ B hB x).toReal = (μ x).toReal / (μ.toOuterMeasure B).toReal := by
  classical
  rw [condDist, Cslib.Probability.PMF.filter_apply_toReal, ite_eq_left hx]

/-- Pointwise formula for the conditional distribution `μ|^B` outside `B` (`main.tex:284`). -/
theorem condDist_apply_toReal_of_notMem {α : Type*} (μ : PMF α) (B : Set α)
    (hB : ∃ x ∈ B, x ∈ μ.support) {x : α} (hx : x ∉ B) :
    (condDist μ B hB x).toReal = 0 := by
  classical
  rw [condDist, Cslib.Probability.PMF.filter_apply_toReal, ite_eq_right hx]

/-- Index-restricted distribution `μ|_I` over `∏_{i ∈ I} Ω_i` (`main.tex:287`). -/
noncomputable def restrictDist {n : ℕ} {Ω : Fin n → Type*}
    (μ : PMF (∀ i, Ω i)) (I : Finset (Fin n)) : PMF ((i : I) → Ω i.1) :=
  μ.map (fun x i => x i.1)

/-- Single-coordinate marginal distribution `μ|_i` over `Ω_i` (`main.tex:287`). -/
noncomputable def coordMarginal {n : ℕ} {Ω : Fin n → Type*}
    (μ : PMF (∀ i, Ω i)) (i : Fin n) : PMF (Ω i) :=
  μ.map (fun x => x i)

/-- Product distribution `∏_{i=1}^n μ_i` over `∏_{i=1}^n Ω_i` (`main.tex:326`). -/
noncomputable def productDist {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μs : ∀ i, PMF (Ω i)) : PMF (∀ i, Ω i) :=
  Cslib.Probability.PMF.pi μs

/-- Pointwise evaluation of a product distribution. -/
theorem productDist_apply {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μs : ∀ i, PMF (Ω i)) (x : ∀ i, Ω i) :
    productDist μs x = ∏ i : Fin n, μs i (x i) :=
  Cslib.Probability.PMF.pi_apply μs x

/-- Real-valued pointwise evaluation of a product distribution. -/
theorem productDist_apply_toReal {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μs : ∀ i, PMF (Ω i)) (x : ∀ i, Ω i) :
    (productDist μs x).toReal = ∏ i : Fin n, (μs i (x i)).toReal := by
  rw [productDist_apply, ENNReal.toReal_prod]

/-- The `PRODUCT` property: a distribution over `∏_{i=1}^n Ω_i` is a product distribution
(`main.tex:326`). -/
def IsProductDist {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μ : PMF (∀ i, Ω i)) : Prop :=
  ∃ μs : ∀ i, PMF (Ω i), μ = productDist μs

/-- The product of the single-coordinate marginals `∏_{i=1}^n μ|_i`. -/
noncomputable def marginalsProduct {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μ : PMF (∀ i, Ω i)) : PMF (∀ i, Ω i) :=
  productDist (fun i => coordMarginal μ i)

/-- The `i`-th coordinate marginal of `productDist μs` is `μs i`. -/
theorem coordMarginal_productDist {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μs : ∀ i, PMF (Ω i)) (i : Fin n) :
    coordMarginal (productDist μs) i = μs i := by
  simp [coordMarginal, productDist]

/-- A distribution is a product distribution iff it equals the product of its marginals. -/
theorem isProductDist_iff_eq_marginalsProduct {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μ : PMF (∀ i, Ω i)) :
    IsProductDist μ ↔ μ = marginalsProduct μ := by
  constructor
  · rintro ⟨μs, rfl⟩
    simp only [marginalsProduct, coordMarginal_productDist]
  · intro h
    exact ⟨fun i => coordMarginal μ i, h⟩

/-- The `EQUIVALENCE` property on pairs of distributions (`main.tex:322`). -/
def EquivalenceProperty (α : Type*) : Set (PMF α × PMF α) :=
  {p | p.1 = p.2}

/-- The `PRODUCT` property as a set of distributions (`main.tex:326`). -/
def ProductProperty (n : ℕ) (Ω : Fin n → Type*) [∀ i, Finite (Ω i)] :
    Set (PMF (∀ i, Ω i)) :=
  {μ | IsProductDist μ}

/-- The natural distance `inf_ν (d_TV(μ, ν) + d_TV(τ, ν))` from `EQUIVALENCE` equals `d_TV(μ, τ)`
(`main.tex:323`). -/
theorem tvDist_eq_sInf_add {α : Type*} [Fintype α] (μ τ : PMF α) :
    IsGreatest {r : ℝ | ∀ ν : PMF α, r ≤ tvDist μ ν + tvDist τ ν} (tvDist μ τ) := by
  refine ⟨fun ν => ?_, fun r hr => ?_⟩
  · rw [tvDist_comm τ ν]
    exact tvDist_triangle μ ν τ
  · have h := hr τ
    rw [tvDist_eq_zero_iff.mpr rfl, add_zero] at h
    exact h

/-! ### Single-bit and slice-wise divergences -/

/-- A single-bit divergence `d : [0, 1] × [0, 1] → [0, ∞)` satisfying positivity and
monotonicity (`main.tex:342`). -/
@[ext] structure SingleBitDivergence where
  /-- Underlying function on `[0, 1] × [0, 1]`. -/
  toFun : ℝ → ℝ → ℝ
  /-- Nonnegativity on `[0, 1] × [0, 1]`. -/
  nonneg : ∀ p q, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ toFun p q
  /-- Positivity: `d(p, q) = 0 ↔ p = q` on `[0, 1] × [0, 1]`. -/
  eq_zero_iff : ∀ p q, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
    (toFun p q = 0 ↔ p = q)
  /-- Monotonicity when `p' ≤ p ≤ q ≤ q'`: `d(p, q) ≤ d(p', q')`. -/
  mono_le : ∀ p' p q q', p' ∈ Set.Icc (0 : ℝ) 1 → q' ∈ Set.Icc (0 : ℝ) 1 →
    p' ≤ p → p ≤ q → q ≤ q' → toFun p q ≤ toFun p' q'
  /-- Monotonicity in reversed order when `p' ≤ p ≤ q ≤ q'`: `d(q, p) ≤ d(q', p')`. -/
  mono_ge : ∀ p' p q q', p' ∈ Set.Icc (0 : ℝ) 1 → q' ∈ Set.Icc (0 : ℝ) 1 →
    p' ≤ p → p ≤ q → q ≤ q' → toFun q p ≤ toFun q' p'

/-- Single-bit total-variation divergence `TV(p, q) = |p - q|` (`main.tex:349`). -/
def singleBitTV (p q : ℝ) : ℝ :=
  |p - q|

/-- Single-bit natural-logarithm KL-divergence `p ln(p/q) + (1-p) ln((1-p)/(1-q))`. -/
noncomputable def singleBitKLNat (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Single-bit base-2 KL-divergence `KL(p, q) = p log₂(p/q) + (1-p) log₂((1-p)/(1-q))`
(`main.tex:349`). -/
noncomputable def singleBitKL (p q : ℝ) : ℝ :=
  p * Real.logb 2 (p / q) + (1 - p) * Real.logb 2 ((1 - p) / (1 - q))

/-- Symmetric single-bit chi-square divergence `χ²(p, q) = (p - q)² / ((p + q)(2 - (p + q)))`
(`main.tex:349`). Note that at `p = q = 0` or `p = q = 1`, `(p - q)² = 0` so the division yields
`0` cleanly. -/
noncomputable def singleBitChiSq (p q : ℝ) : ℝ :=
  (p - q) ^ 2 / ((p + q) * (2 - (p + q)))

/-- The prefix event `{x ∈ {0, 1}^n : x_j = w_j for all j < k}`. -/
def prefixEvent {n : ℕ} (k : ℕ) (w : Fin n → Bool) : Set (Fin n → Bool) :=
  {x | ∀ j : Fin n, j.val < k → x j = w j}

/-- Membership in `prefixEvent` is reflexive. -/
theorem mem_prefixEvent_self {n : ℕ} (k : ℕ) (w : Fin n → Bool) :
    w ∈ prefixEvent k w :=
  fun _ _ => rfl

/-- The `i`-th conditional marginal distribution `μ|_i^{x_{[i-1]} = w_{[i-1]}}`, returning
`none` if the prefix has probability `0` under `μ`. -/
noncomputable def prefixCondBit {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n)
    (w : Fin n → Bool) : Option (PMF Bool) := by
  classical
  exact if h : ∃ x ∈ prefixEvent i.val w, x ∈ μ.support then
    some ((condDist μ (prefixEvent i.val w) h).map (· i))
  else
    none

/-- The conditional probability `Pr_{x ~ μ}[x_i = 1 | x_{[i-1]} = w_{[i-1]}]` (returning `0` if
the prefix has probability `0`). -/
noncomputable def prefixCondBitProb {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n)
    (w : Fin n → Bool) : ℝ :=
  match prefixCondBit μ i w with
  | some p => (p true).toReal
  | none => 0

/-- `prefixCondBitProb` always lies in `[0, 1]`. -/
theorem prefixCondBitProb_mem_Icc {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n)
    (w : Fin n → Bool) :
    prefixCondBitProb μ i w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold prefixCondBitProb
  cases h : prefixCondBit μ i w with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some p => exact ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one p true⟩

/-- Slice-wise divergence `Δ_d(τ, μ) = ∑_{i=1}^n E_{w ~ τ}[d(τ|_i^w(1), μ|_i^w(1))]`
(`main.tex:351`). -/
noncomputable def slicewiseDiv (d : ℝ → ℝ → ℝ) {n : ℕ} (τ μ : PMF (Fin n → Bool)) : ℝ :=
  ∑ i : Fin n, ∑ w : Fin n → Bool,
    (τ w).toReal * d (prefixCondBitProb τ i w) (prefixCondBitProb μ i w)

/-! ### Oracle execution semantics and `ε`-testers -/

/-- Execute a `Cslib.ProbOracleComp` program against a stateless randomized oracle `O`, answering
private sampling requests with fresh uniform draws `ProbComp.unifOracle`. -/
noncomputable def evalOracle {Q : Type} {spec : Q → Type} {α : Type}
    (O : (q : Q) → PMF (spec q)) (prog : ProbOracleComp spec α) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle O) prog

/-- The acceptance probability `Pr[prog^O = accept]` of a Boolean oracle program. -/
noncomputable def acceptProb {Q : Type} {spec : Q → Type}
    (O : (q : Q) → PMF (spec q)) (prog : ProbOracleComp spec Bool) : ℝ :=
  (evalOracle O prog true).toReal

/-- The rejection probability `Pr[prog^O = reject]` equals `1 - acceptProb O prog`. -/
theorem rejectProb_eq_one_sub {Q : Type} {spec : Q → Type}
    (O : (q : Q) → PMF (spec q)) (prog : ProbOracleComp spec Bool) :
    (evalOracle O prog false).toReal = 1 - acceptProb O prog :=
  Cslib.Probability.PMF.toReal_false_eq_one_sub (evalOracle O prog)

/-- `acceptProb` lies in `[0, 1]`. -/
theorem acceptProb_mem_Icc {Q : Type} {spec : Q → Type}
    (O : (q : Q) → PMF (spec q)) (prog : ProbOracleComp spec Bool) :
    acceptProb O prog ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ true⟩

/-- An `ε`-tester for a property `P` of distributions over a finite domain `α` under an oracle
access model `O` (`main.tex:330`). -/
structure IsEpsTester {α : Type*} [Fintype α] {Q : Type} {spec : Q → Type}
    (O : PMF α → (q : Q) → PMF (spec q))
    (P : Set (PMF α)) (ε : ℝ) (prog : ProbOracleComp spec Bool) : Prop where
  /-- Completeness: every `μ ∈ P` is accepted with probability at least `2/3`. -/
  complete : ∀ μ ∈ P, (2 / 3 : ℝ) ≤ acceptProb (O μ) prog
  /-- Soundness: every `μ` strictly `ε`-far from `P` is rejected with probability at least `2/3`. -/
  sound : ∀ μ, (∀ ν ∈ P, ε < tvDist μ ν) → acceptProb (O μ) prog ≤ 1 / 3

/-- An `ε`-tester for `EQUIVALENCE` of two distributions `(τ, μ)` over `α` under oracle models
`O₁` (for `τ`) and `O₂` (for `μ`) (`main.tex:322, 330`). -/
structure IsEquivTester {α : Type*} [Fintype α] {Q₁ Q₂ : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (O₁ : PMF α → (q : Q₁) → PMF (spec₁ q))
    (O₂ : PMF α → (q : Q₂) → PMF (spec₂ q))
    (ε : ℝ) (prog : ProbOracleComp (spec₁ ⊕ₒ spec₂) Bool) : Prop where
  /-- Completeness: equal distributions are accepted with probability at least `2/3`. -/
  complete : ∀ τ : PMF α,
    (2 / 3 : ℝ) ≤ acceptProb (OracleComp.sumHandler (O₁ τ) (O₂ τ)) prog
  /-- Soundness: distributions with `d_TV(τ, μ) > ε` are rejected with probability at least
  `2/3`. -/
  sound : ∀ τ μ : PMF α, ε < tvDist τ μ →
    acceptProb (OracleComp.sumHandler (O₁ τ) (O₂ μ)) prog ≤ 1 / 3

/-! ### Unconditional, binary subcube/prefix/marginal, interval, and general-alphabet oracles -/

/-- Unconditional sampling oracle specification for a domain `α`. -/
abbrev sampleSpec (α : Type) : OracleSpec Unit := fun _ => α

/-- Unconditional sampling oracle returning an independent draw from `μ`. -/
noncomputable def sampleOracle {α : Type} (μ : PMF α) : (q : Unit) → PMF (sampleSpec α q) :=
  fun _ => μ

/-- Binary subcube query on `{0, 1}^n`: `none` represents `*` (unrestricted) and `some b` fixes
coordinate `i` to `b` (`main.tex:296`). -/
abbrev BinSubcubeQuery (n : ℕ) : Type := Fin n → Option Bool

/-- The subcube event associated with a binary subcube query `q`. -/
def binSubcubeEvent {n : ℕ} (q : BinSubcubeQuery n) : Set (Fin n → Bool) :=
  {x | ∀ i b, q i = some b → x i = b}

/-- Oracle specification for binary subcube queries over `{0, 1}^n` (`none` signals zero-mass
error). -/
abbrev binSubcubeSpec (n : ℕ) : OracleSpec (BinSubcubeQuery n) :=
  fun _ => Option (Fin n → Bool)

/-- Binary subcube oracle for a distribution `μ` over `{0, 1}^n` (`main.tex:296`). -/
noncomputable def binSubcubeOracle {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : BinSubcubeQuery n) : PMF (Option (Fin n → Bool)) := by
  classical
  exact if h : ∃ x ∈ binSubcubeEvent q, x ∈ μ.support then
    (condDist μ (binSubcubeEvent q) h).map some
  else
    PMF.pure none

/-- Predicate identifying binary prefix queries among binary subcube queries: `I = [k]` for
some `0 ≤ k ≤ n - 1` (or `k = 0` when `n = 0`) (`main.tex:302`). -/
def IsBinPrefixQuery {n : ℕ} (q : BinSubcubeQuery n) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ (0 < n → k < n) ∧ ∀ i : Fin n, (q i).isSome ↔ i.val < k

/-- Dedicated binary prefix query fixing the first `len` coordinates (`0 ≤ len < n` when `n > 0`)
(`main.tex:302`). -/
@[ext] structure BinPrefixQuery (n : ℕ) : Type where
  /-- Prefix length `k`. -/
  len : ℕ
  /-- `len ≤ n`. -/
  hlen : len ≤ n
  /-- `len < n` whenever `0 < n` (`0 ≤ k ≤ n - 1`). -/
  hlen_lt : 0 < n → len < n
  /-- Fixed prefix bit values `w ∈ {0, 1}^k`. -/
  vals : Fin len → Bool

/-- Embed a binary prefix query as a binary subcube query. -/
def BinPrefixQuery.toSubcube {n : ℕ} (q : BinPrefixQuery n) : BinSubcubeQuery n :=
  fun i => if h : i.val < q.len then some (q.vals ⟨i.val, h⟩) else none

/-- Every embedded `BinPrefixQuery` satisfies `IsBinPrefixQuery`. -/
theorem BinPrefixQuery.isBinPrefixQuery_toSubcube {n : ℕ} (q : BinPrefixQuery n) :
    IsBinPrefixQuery q.toSubcube := by
  refine ⟨q.len, q.hlen, q.hlen_lt, fun i => ?_⟩
  simp only [BinPrefixQuery.toSubcube]
  split_ifs with h <;> simp [h]

/-- Oracle specification for binary prefix queries over `{0, 1}^n`. -/
abbrev binPrefixSpec (n : ℕ) : OracleSpec (BinPrefixQuery n) :=
  fun _ => Option (Fin n → Bool)

/-- Binary prefix oracle for `μ` over `{0, 1}^n` (`main.tex:302`). -/
noncomputable def binPrefixOracle {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : BinPrefixQuery n) : PMF (Option (Fin n → Bool)) :=
  binSubcubeOracle μ q.toSubcube

/-- Binary marginal subcube query: an index `i ∈ [n] \ I` and a subcube restriction on `I`
(`main.tex:306`). -/
@[ext] structure BinMargSubcubeQuery (n : ℕ) : Type where
  /-- Target bit index `i`. -/
  idx : Fin n
  /-- Subcube restriction. -/
  cond : BinSubcubeQuery n
  /-- Target index is unrestricted (`i ∉ I`). -/
  hfree : cond idx = none

/-- Oracle specification for binary marginal subcube queries over `{0, 1}^n`. -/
abbrev binMargSubcubeSpec (n : ℕ) : OracleSpec (BinMargSubcubeQuery n) :=
  fun _ => Option Bool

/-- Binary marginal subcube oracle for `μ` over `{0, 1}^n` (`main.tex:306`). -/
noncomputable def binMargSubcubeOracle {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : BinMargSubcubeQuery n) : PMF (Option Bool) :=
  (binSubcubeOracle μ q.cond).map (Option.map (· q.idx))

/-- Binary marginal prefix query: an index `i` and fixed prefix `w ∈ {0, 1}^{i-1}`
(`main.tex:310`). -/
@[ext] structure BinMargPrefixQuery (n : ℕ) : Type where
  /-- Target bit index `i`. -/
  idx : Fin n
  /-- Fixed prefix bits on `{0, ..., i - 1}`. -/
  vals : Fin idx.val → Bool

/-- Embed a binary marginal prefix query as a binary marginal subcube query. -/
def BinMargPrefixQuery.toMargSubcube {n : ℕ} (q : BinMargPrefixQuery n) :
    BinMargSubcubeQuery n where
  idx := q.idx
  cond := fun j => if h : j.val < q.idx.val then some (q.vals ⟨j.val, h⟩) else none
  hfree := by simp

/-- Oracle specification for binary marginal prefix queries over `{0, 1}^n`. -/
abbrev binMargPrefixSpec (n : ℕ) : OracleSpec (BinMargPrefixQuery n) :=
  fun _ => Option Bool

/-- Binary marginal prefix oracle for `μ` over `{0, 1}^n` (`main.tex:310`). -/
noncomputable def binMargPrefixOracle {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : BinMargPrefixQuery n) : PMF (Option Bool) :=
  binMargSubcubeOracle μ q.toMargSubcube

/-- Interval query `a ≤ b` over `{0, ..., N - 1}` (modeling `[N]`) (`main.tex:316`). -/
@[ext] structure IntervalQuery (N : ℕ) : Type where
  /-- Lower endpoint `a`. -/
  lo : Fin N
  /-- Upper endpoint `b`. -/
  hi : Fin N
  /-- Ordering constraint `a ≤ b`. -/
  hle : lo ≤ hi

/-- The interval event `{x : lo ≤ x ∧ x ≤ hi}`. -/
def intervalEvent {N : ℕ} (q : IntervalQuery N) : Set (Fin N) :=
  Set.Icc q.lo q.hi

/-- Oracle specification for interval queries over `Fin N`. -/
abbrev intervalSpec (N : ℕ) : OracleSpec (IntervalQuery N) :=
  fun _ => Option (Fin N)

/-- Interval conditional oracle for `μ` over `Fin N` (`main.tex:316`). -/
noncomputable def intervalOracle {N : ℕ} (μ : PMF (Fin N))
    (q : IntervalQuery N) : PMF (Option (Fin N)) := by
  classical
  exact if h : ∃ x ∈ intervalEvent q, x ∈ μ.support then
    (condDist μ (intervalEvent q) h).map some
  else
    PMF.pure none

/-- General-alphabet subcube query `(A_1, ..., A_n)` with `A_i ⊆ Ω_i` (`main.tex:801`). -/
@[ext] structure SubcubeQuery {n : ℕ} (Ω : Fin n → Type) : Type where
  /-- Per-coordinate conditioning subsets `A_i ⊆ Ω_i`. -/
  sets : ∀ i : Fin n, Finset (Ω i)

/-- The product event `∏_i A_i` of a general-alphabet subcube query. -/
def subcubeEvent {n : ℕ} {Ω : Fin n → Type} (q : SubcubeQuery Ω) : Set (∀ i, Ω i) :=
  {x | ∀ i : Fin n, x i ∈ q.sets i}

/-- Oracle specification for general-alphabet subcube queries. -/
abbrev subcubeSpec {n : ℕ} (Ω : Fin n → Type) : OracleSpec (SubcubeQuery Ω) :=
  fun _ => Option (∀ i, Ω i)

/-- General-alphabet subcube oracle for `μ` over `∏_i Ω_i` (`main.tex:801`). -/
noncomputable def subcubeOracle {n : ℕ} {Ω : Fin n → Type}
    (μ : PMF (∀ i, Ω i)) (q : SubcubeQuery Ω) : PMF (Option (∀ i, Ω i)) := by
  classical
  exact if h : ∃ x ∈ subcubeEvent q, x ∈ μ.support then
    (condDist μ (subcubeEvent q) h).map some
  else
    PMF.pure none

/-- General-alphabet prefix query: break-off index `idx`, fixed values `a_j ∈ Ω_j` for `j < idx`,
and subset `A ⊆ Ω_{idx}` (`main.tex:807`). -/
@[ext] structure PrefixQuery {n : ℕ} (Ω : Fin n → Type) : Type where
  /-- Break-off index `i`. -/
  idx : Fin n
  /-- Fixed prefix elements `a_j ∈ Ω_j` for `j < i`. -/
  prefixVals : ∀ j : Fin idx.val, Ω ⟨j.val, lt_trans j.isLt idx.isLt⟩
  /-- Conditioning subset `A ⊆ Ω_i`. -/
  condSet : Finset (Ω idx)

/-- Embed a general-alphabet prefix query as a general-alphabet subcube query. -/
def PrefixQuery.toSubcube {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (q : PrefixQuery Ω) : SubcubeQuery Ω where
  sets i :=
    if hlt : i.val < q.idx.val then
      {q.prefixVals ⟨i.val, hlt⟩}
    else if heq : i = q.idx then
      heq ▸ q.condSet
    else
      Finset.univ

/-- Predicate identifying general-alphabet prefix queries among subcube queries. -/
def IsPrefixSubcubeQuery {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (q : SubcubeQuery Ω) : Prop :=
  (∀ i, q.sets i = Finset.univ) ∨ ∃ p : PrefixQuery Ω, q = p.toSubcube

/-- Oracle specification for general-alphabet prefix queries. -/
abbrev prefixSpec {n : ℕ} (Ω : Fin n → Type) : OracleSpec (PrefixQuery Ω) :=
  fun _ => Option (∀ i, Ω i)

/-- General-alphabet prefix oracle for `μ` over `∏_i Ω_i` (`main.tex:807`). -/
noncomputable def prefixOracle {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i, Ω i)) (q : PrefixQuery Ω) : PMF (Option (∀ i, Ω i)) :=
  subcubeOracle μ q.toSubcube

/-- General-alphabet marginal subcube query (`main.tex:812`). -/
@[ext] structure MargSubcubeQuery {n : ℕ} (Ω : Fin n → Type) : Type where
  /-- Target coordinate `i`. -/
  idx : Fin n
  /-- Subcube restriction `(A_1, ..., A_n)`. -/
  cube : SubcubeQuery Ω

/-- Oracle specification for general-alphabet marginal subcube queries. -/
abbrev margSubcubeSpec {n : ℕ} (Ω : Fin n → Type) : OracleSpec (MargSubcubeQuery Ω) :=
  fun q => Option (Ω q.idx)

/-- General-alphabet marginal subcube oracle for `μ` over `∏_i Ω_i` (`main.tex:812`). -/
noncomputable def margSubcubeOracle {n : ℕ} {Ω : Fin n → Type}
    (μ : PMF (∀ i, Ω i)) (q : MargSubcubeQuery Ω) : PMF (Option (Ω q.idx)) :=
  (subcubeOracle μ q.cube).map (Option.map (· q.idx))

/-- General-alphabet marginal prefix query (`main.tex:816`). -/
abbrev MargPrefixQuery {n : ℕ} (Ω : Fin n → Type) : Type := PrefixQuery Ω

/-- Oracle specification for general-alphabet marginal prefix queries. -/
abbrev margPrefixSpec {n : ℕ} (Ω : Fin n → Type) : OracleSpec (MargPrefixQuery Ω) :=
  fun q => Option (Ω q.idx)

/-- General-alphabet marginal prefix oracle for `μ` over `∏_i Ω_i` (`main.tex:816`). -/
noncomputable def margPrefixOracle {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i, Ω i)) (q : MargPrefixQuery Ω) : PMF (Option (Ω q.idx)) :=
  (prefixOracle μ q).map (Option.map (· q.idx))

/-- Unconditional subcube query `(Ω_1, ..., Ω_n)` over general alphabets. -/
def SubcubeQuery.unconditional {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    SubcubeQuery Ω where
  sets _ := Finset.univ

/-- An unconditional subcube query is a prefix subcube query. -/
theorem isPrefixSubcubeQuery_unconditional {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    IsPrefixSubcubeQuery (SubcubeQuery.unconditional Ω) :=
  Or.inl fun _ => rfl

/-- Evaluating the subcube oracle on the unconditional query returns `μ.map some`. -/
theorem subcubeOracle_unconditional {n : ℕ} {Ω : Fin n → Type}
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i, Ω i)) :
    subcubeOracle μ (SubcubeQuery.unconditional Ω) = μ.map some := by
  classical
  obtain ⟨x, hx⟩ := μ.support_nonempty
  have h : ∃ x ∈ subcubeEvent (SubcubeQuery.unconditional Ω), x ∈ μ.support :=
    ⟨x, fun _ => Finset.mem_univ _, hx⟩
  simp only [subcubeOracle, condDist, h, ↓reduceDIte]
  have huniv : subcubeEvent (SubcubeQuery.unconditional Ω) = Set.univ := by
    ext y
    simp [subcubeEvent, SubcubeQuery.unconditional]
  congr 1
  exact Cslib.Probability.PMF.filter_eq_self_of_support_subset μ _ h (by simp [huniv])

/-! ### Semantic API equations for downstream modules -/

/-- `bernoulliPMF` equals `Cslib.Probability.PMF.coin`. -/
theorem bernoulliPMF_eq_coin (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliPMF p hp = Cslib.Probability.PMF.coin ⟨p, hp⟩ := by rfl

/-- Explicit sum formula for `klDivNat`. -/
theorem klDivNat_eq_sum {α : Type*} [Fintype α] (μ τ : PMF α) :
    klDivNat μ τ = ∑ x : α, (μ x).toReal * Real.log ((μ x).toReal / (τ x).toReal) := by rfl

/-- Explicit sum formula for `klDiv`. -/
theorem klDiv_eq_sum {α : Type*} [Fintype α] (μ τ : PMF α) :
    klDiv μ τ = ∑ x : α, (μ x).toReal * Real.logb 2 ((μ x).toReal / (τ x).toReal) := by rfl

/-- Support of `condDist μ B hB` is `B ∩ μ.support`. -/
theorem mem_support_condDist_iff {α : Type*} (μ : PMF α) (B : Set α)
    (hB : ∃ x ∈ B, x ∈ μ.support) {x : α} :
    x ∈ (condDist μ B hB).support ↔ x ∈ B ∧ x ∈ μ.support := by
  rw [condDist, _root_.PMF.mem_support_filter_iff, and_comm]

/-- `condDist μ B hB` equals `μ.filter B hB`. -/
theorem condDist_eq_filter {α : Type*} (μ : PMF α) (B : Set α)
    (hB : ∃ x ∈ B, x ∈ μ.support) :
    condDist μ B hB = μ.filter B hB := by rfl

/-- Explicit formula for `restrictDist`. -/
theorem restrictDist_eq_map {n : ℕ} {Ω : Fin n → Type*}
    (μ : PMF (∀ i, Ω i)) (I : Finset (Fin n)) :
    restrictDist μ I = μ.map (fun x (i : I) => x i.1) := by rfl

/-- Explicit formula for `coordMarginal`. -/
theorem coordMarginal_eq_map {n : ℕ} {Ω : Fin n → Type*}
    (μ : PMF (∀ i, Ω i)) (i : Fin n) :
    coordMarginal μ i = μ.map (fun x => x i) := by rfl

/-- Explicit formula for `productDist`. -/
theorem productDist_eq_pi {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μs : ∀ i, PMF (Ω i)) :
    productDist μs = Cslib.Probability.PMF.pi μs := by rfl

/-- Explicit formula for `marginalsProduct`. -/
theorem marginalsProduct_eq_productDist {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μ : PMF (∀ i, Ω i)) :
    marginalsProduct μ = productDist (fun i => coordMarginal μ i) := by rfl

/-- Explicit formula for `singleBitTV`. -/
theorem singleBitTV_eq_abs (p q : ℝ) : singleBitTV p q = |p - q| := by rfl

/-- Explicit formula for `singleBitKLNat`. -/
theorem singleBitKLNat_eq_add (p q : ℝ) :
    singleBitKLNat p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by rfl

/-- Explicit formula for `singleBitKL`. -/
theorem singleBitKL_eq_add (p q : ℝ) :
    singleBitKL p q = p * Real.logb 2 (p / q) + (1 - p) * Real.logb 2 ((1 - p) / (1 - q)) := by rfl

/-- Explicit formula for `singleBitChiSq`. -/
theorem singleBitChiSq_eq_div (p q : ℝ) :
    singleBitChiSq p q = (p - q) ^ 2 / ((p + q) * (2 - (p + q))) := by rfl

/-- Membership characterization for `prefixEvent`. -/
theorem mem_prefixEvent_iff {n : ℕ} (k : ℕ) (w x : Fin n → Bool) :
    x ∈ prefixEvent k w ↔ ∀ j : Fin n, j.val < k → x j = w j := by rfl

/-- `prefixCondBit` on a prefix of positive probability. -/
theorem prefixCondBit_of_exists {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) (w : Fin n → Bool)
    (h : ∃ x ∈ prefixEvent i.val w, x ∈ μ.support) :
    prefixCondBit μ i w = some ((condDist μ (prefixEvent i.val w) h).map (· i)) := by
  classical
  simp only [prefixCondBit, h, ↓reduceDIte]

/-- `prefixCondBit` on a prefix of zero probability. -/
theorem prefixCondBit_of_not_exists {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n)
    (w : Fin n → Bool) (h : ¬∃ x ∈ prefixEvent i.val w, x ∈ μ.support) :
    prefixCondBit μ i w = none := by
  classical
  simp only [prefixCondBit, h, ↓reduceDIte]

/-- `prefixCondBitProb` when `prefixCondBit` returns `some p`. -/
theorem prefixCondBitProb_of_some {n : ℕ} {μ : PMF (Fin n → Bool)} {i : Fin n}
    {w : Fin n → Bool} {p : PMF Bool} (h : prefixCondBit μ i w = some p) :
    prefixCondBitProb μ i w = (p true).toReal := by
  simp only [prefixCondBitProb, h]

/-- `prefixCondBitProb` when `prefixCondBit` returns `none`. -/
theorem prefixCondBitProb_of_none {n : ℕ} {μ : PMF (Fin n → Bool)} {i : Fin n}
    {w : Fin n → Bool} (h : prefixCondBit μ i w = none) :
    prefixCondBitProb μ i w = 0 := by
  simp only [prefixCondBitProb, h]

/-- Explicit sum formula for `slicewiseDiv`. -/
theorem slicewiseDiv_eq_sum (d : ℝ → ℝ → ℝ) {n : ℕ} (τ μ : PMF (Fin n → Bool)) :
    slicewiseDiv d τ μ =
      ∑ i : Fin n, ∑ w : Fin n → Bool,
        (τ w).toReal * d (prefixCondBitProb τ i w) (prefixCondBitProb μ i w) := by rfl

/-- `evalOracle` on `pure`. -/
@[simp] theorem evalOracle_pure {Q : Type} {spec : Q → Type} {α : Type}
    (O : (q : Q) → PMF (spec q)) (a : α) :
    evalOracle O (pure a) = PMF.pure a := by rfl

/-- `evalOracle` on `bind`. -/
@[simp] theorem evalOracle_bind {Q : Type} {spec : Q → Type} {α β : Type}
    (O : (q : Q) → PMF (spec q)) (p : ProbOracleComp spec α)
    (k : α → ProbOracleComp spec β) :
    evalOracle O (p >>= k) = (evalOracle O p).bind (fun a => evalOracle O (k a)) := by
  exact OracleComp.evalWith_bind _ p k

/-- `evalOracle` on `map`. -/
@[simp] theorem evalOracle_map {Q : Type} {spec : Q → Type} {α β : Type}
    (O : (q : Q) → PMF (spec q)) (f : α → β) (p : ProbOracleComp spec α) :
    evalOracle O (f <$> p) = (evalOracle O p).map f := by
  exact OracleComp.evalWith_map _ f p

/-- `evalOracle` on an external query. -/
@[simp] theorem evalOracle_query {Q : Type} {spec : Q → Type}
    (O : (q : Q) → PMF (spec q)) (q : Q) :
    evalOracle O (ProbOracleComp.query q) = O q := by
  exact ProbOracleComp.evalWith_sumHandler_query ProbComp.unifOracle O q

/-- `evalOracle` on a closed private sampler. -/
@[simp] theorem evalOracle_sample {Q : Type} {spec : Q → Type} {α : Type}
    (O : (q : Q) → PMF (spec q)) (p : ProbComp α) :
    evalOracle O (ProbOracleComp.sample p) = ProbComp.eval p := by
  exact ProbOracleComp.evalWith_sumHandler_unifOracle_sample O p

/-- `acceptProb` equals `(evalOracle O prog true).toReal`. -/
theorem acceptProb_eq_toReal {Q : Type} {spec : Q → Type}
    (O : (q : Q) → PMF (spec q)) (prog : ProbOracleComp spec Bool) :
    acceptProb O prog = (evalOracle O prog true).toReal := by rfl

/-- `sampleOracle` returns `μ`. -/
@[simp] theorem sampleOracle_apply {α : Type} (μ : PMF α) (q : Unit) :
    sampleOracle μ q = μ := by rfl

/-- Membership characterization for `binSubcubeEvent`. -/
theorem mem_binSubcubeEvent_iff {n : ℕ} (q : BinSubcubeQuery n) (x : Fin n → Bool) :
    x ∈ binSubcubeEvent q ↔ ∀ i b, q i = some b → x i = b := by rfl

/-- `binSubcubeOracle` on a supported query. -/
theorem binSubcubeOracle_of_exists {n : ℕ} (μ : PMF (Fin n → Bool)) (q : BinSubcubeQuery n)
    (h : ∃ x ∈ binSubcubeEvent q, x ∈ μ.support) :
    binSubcubeOracle μ q = (condDist μ (binSubcubeEvent q) h).map some := by
  classical
  simp only [binSubcubeOracle, h, ↓reduceDIte]

/-- `binSubcubeOracle` on an unsupported query. -/
theorem binSubcubeOracle_of_not_exists {n : ℕ} (μ : PMF (Fin n → Bool)) (q : BinSubcubeQuery n)
    (h : ¬∃ x ∈ binSubcubeEvent q, x ∈ μ.support) :
    binSubcubeOracle μ q = PMF.pure none := by
  classical
  simp only [binSubcubeOracle, h, ↓reduceDIte]

/-- `binPrefixOracle` equals `binSubcubeOracle` on `q.toSubcube`. -/
theorem binPrefixOracle_eq_subcube {n : ℕ} (μ : PMF (Fin n → Bool)) (q : BinPrefixQuery n) :
    binPrefixOracle μ q = binSubcubeOracle μ q.toSubcube := by rfl

/-- `binMargSubcubeOracle` maps coordinate projection over `binSubcubeOracle`. -/
theorem binMargSubcubeOracle_eq_map {n : ℕ} (μ : PMF (Fin n → Bool)) (q : BinMargSubcubeQuery n) :
    binMargSubcubeOracle μ q = (binSubcubeOracle μ q.cond).map (Option.map (· q.idx)) := by rfl

/-- `binMargPrefixOracle` equals `binMargSubcubeOracle` on `q.toMargSubcube`. -/
theorem binMargPrefixOracle_eq_margSubcube {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : BinMargPrefixQuery n) :
    binMargPrefixOracle μ q = binMargSubcubeOracle μ q.toMargSubcube := by rfl

/-- Membership characterization for `intervalEvent`. -/
theorem mem_intervalEvent_iff {N : ℕ} (q : IntervalQuery N) (x : Fin N) :
    x ∈ intervalEvent q ↔ q.lo ≤ x ∧ x ≤ q.hi := by rfl

/-- `intervalOracle` on a supported interval query. -/
theorem intervalOracle_of_exists {N : ℕ} (μ : PMF (Fin N)) (q : IntervalQuery N)
    (h : ∃ x ∈ intervalEvent q, x ∈ μ.support) :
    intervalOracle μ q = (condDist μ (intervalEvent q) h).map some := by
  classical
  simp only [intervalOracle, h, ↓reduceDIte]

/-- `intervalOracle` on an unsupported interval query. -/
theorem intervalOracle_of_not_exists {N : ℕ} (μ : PMF (Fin N)) (q : IntervalQuery N)
    (h : ¬∃ x ∈ intervalEvent q, x ∈ μ.support) :
    intervalOracle μ q = PMF.pure none := by
  classical
  simp only [intervalOracle, h, ↓reduceDIte]

/-- Membership characterization for `subcubeEvent`. -/
theorem mem_subcubeEvent_iff {n : ℕ} {Ω : Fin n → Type} (q : SubcubeQuery Ω)
    (x : ∀ i, Ω i) :
    x ∈ subcubeEvent q ↔ ∀ i : Fin n, x i ∈ q.sets i := by rfl

/-- `subcubeOracle` on a supported query. -/
theorem subcubeOracle_of_exists {n : ℕ} {Ω : Fin n → Type} (μ : PMF (∀ i, Ω i))
    (q : SubcubeQuery Ω) (h : ∃ x ∈ subcubeEvent q, x ∈ μ.support) :
    subcubeOracle μ q = (condDist μ (subcubeEvent q) h).map some := by
  classical
  simp only [subcubeOracle, h, ↓reduceDIte]

/-- `subcubeOracle` on an unsupported query. -/
theorem subcubeOracle_of_not_exists {n : ℕ} {Ω : Fin n → Type} (μ : PMF (∀ i, Ω i))
    (q : SubcubeQuery Ω) (h : ¬∃ x ∈ subcubeEvent q, x ∈ μ.support) :
    subcubeOracle μ q = PMF.pure none := by
  classical
  simp only [subcubeOracle, h, ↓reduceDIte]

/-- `prefixOracle` equals `subcubeOracle` on `q.toSubcube`. -/
theorem prefixOracle_eq_subcube {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i, Ω i)) (q : PrefixQuery Ω) :
    prefixOracle μ q = subcubeOracle μ q.toSubcube := by rfl

/-- `margSubcubeOracle` maps coordinate projection over `subcubeOracle`. -/
theorem margSubcubeOracle_eq_map {n : ℕ} {Ω : Fin n → Type}
    (μ : PMF (∀ i, Ω i)) (q : MargSubcubeQuery Ω) :
    margSubcubeOracle μ q = (subcubeOracle μ q.cube).map (Option.map (· q.idx)) := by rfl

/-- `margPrefixOracle` maps coordinate projection over `prefixOracle`. -/
theorem margPrefixOracle_eq_map {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i, Ω i)) (q : MargPrefixQuery Ω) :
    margPrefixOracle μ q = (prefixOracle μ q).map (Option.map (· q.idx)) := by rfl

/-- Coordinate projection of `BinPrefixQuery.toSubcube`. -/
theorem binPrefixQuery_toSubcube_apply {n : ℕ} (q : BinPrefixQuery n) (i : Fin n) :
    q.toSubcube i = if h : i.val < q.len then some (q.vals ⟨i.val, h⟩) else none := by rfl

/-- Coordinate subsets of `PrefixQuery.toSubcube` at a prefix index `i < idx`. -/
theorem prefixQuery_toSubcube_sets_lt {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (q : PrefixQuery Ω) {i : Fin n} (hlt : i.val < q.idx.val) :
    q.toSubcube.sets i = {q.prefixVals ⟨i.val, hlt⟩} := by
  simp only [PrefixQuery.toSubcube, hlt, ↓reduceDIte]

/-- Coordinate subset of `PrefixQuery.toSubcube` at the break-off index `i = idx`. -/
theorem prefixQuery_toSubcube_sets_eq {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (q : PrefixQuery Ω) :
    q.toSubcube.sets q.idx = q.condSet := by
  simp [PrefixQuery.toSubcube]

/-- Coordinate subsets of `PrefixQuery.toSubcube` after the break-off index `idx < i`. -/
theorem prefixQuery_toSubcube_sets_gt {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (q : PrefixQuery Ω) {i : Fin n} (hgt : q.idx.val < i.val) :
    q.toSubcube.sets i = Finset.univ := by
  have h1 : ¬i.val < q.idx.val := by omega
  have h2 : i ≠ q.idx := fun h => by subst h; omega
  simp only [PrefixQuery.toSubcube, h1, h2, ↓reduceDIte]

/-- Coordinate fields of `BinMargPrefixQuery.toMargSubcube`. -/
theorem binMargPrefixQuery_toMargSubcube_idx {n : ℕ} (q : BinMargPrefixQuery n) :
    q.toMargSubcube.idx = q.idx := by rfl

/-- Conditioning map of `BinMargPrefixQuery.toMargSubcube`. -/
theorem binMargPrefixQuery_toMargSubcube_cond {n : ℕ} (q : BinMargPrefixQuery n) (j : Fin n) :
    q.toMargSubcube.cond j = if h : j.val < q.idx.val then some (q.vals ⟨j.val, h⟩) else none := by
  rfl

/-- `SubcubeQuery.unconditional` sets every coordinate to `Finset.univ`. -/
theorem subcubeQuery_unconditional_sets {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (i : Fin n) :
    (SubcubeQuery.unconditional Ω).sets i = Finset.univ := by rfl

/-- Membership in `ProductProperty` characterizes product distributions. -/
theorem mem_productProperty_iff {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    {μ : PMF (∀ i, Ω i)} :
    μ ∈ ProductProperty n Ω ↔ ∃ μs : ∀ i, PMF (Ω i), μ = productDist μs := by rfl

/-- Every embedded `PrefixQuery` satisfies `IsPrefixSubcubeQuery`. -/
theorem isPrefixSubcubeQuery_of_prefixQuery {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (pq : PrefixQuery Ω) :
    IsPrefixSubcubeQuery pq.toSubcube :=
  Or.inr ⟨pq, rfl⟩

end Papers.arxiv_2408_02347
