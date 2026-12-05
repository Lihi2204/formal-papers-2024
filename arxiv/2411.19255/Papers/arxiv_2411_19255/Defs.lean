module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Definitions for Poisson Processes with Uniform Catastrophes and Deviation Regimes

This module formalizes Section 1 and Section 2 of Logachov, Logachova, and Yambartsev,
*Moderate, large and super large deviations principles for Poisson process with uniform
catastrophes* (`arXiv:2411.19255`, `cimart.tex:31-286`).

## Main definitions

- `catastropheTransitionProb`: transition probabilities of the discrete-time Markov chain `η(k)`
  with uniform catastrophes (`cimart.tex:50-57`).
- `catastropheStates`, `catastrophePreState`, `catastrophePostState`, `xiFrom`, `xi`, `xiScaled`:
  pathwise regular-and-catastrophe trajectory representation (`cimart.tex:62-70, 299-310, 813`).
- `UniformCatastropheModel`: probability-space realization of the Poisson process with uniform
  catastrophes (`cimart.tex:48-71, 299-310`).
- `SatisfiesLLDP`, `IsExpTight`, `rateInf`, `SatisfiesLDP`: Definition 2.1 (LLDP), Definition 2.2
  (exponential tightness), and Definition 2.3 (LDP on `ℝ`) (`cimart.tex:167-211`).
- `IsSublinearScaling`, `HasPowerGrowthScaling`, `ExistsPowerGrowthScaling`,
  `IsSuperlinearScaling`, `IsLinearScaling`: scaling regimes (\ref{1.2}), (\ref{1.3}), (\ref{1.4}),
  and (\ref{15.11.2024-1}) (`cimart.tex:219-235`).
- `linearRate` (`J_k`), `moderateRate` (`I_1`), `superRate` (`I_2`), `poissonIncrementRate`
  (`\tilde{I}`): rate functions across the three scaling regimes and Poisson increments
  (`cimart.tex:110-152, 251-285, 800-805`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Section 1: Embedded Markov Chain Transition Probabilities -/

/-- Transition probability `P(η(k+1) = j | η(k) = i)` of the discrete-time Markov chain `η`
on `ℕ` with positive growth parameter `lam` and catastrophe parameter `mu` (`cimart.tex:50-57`). -/
def catastropheTransitionProb (lam mu : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 1 then 1 else 0
  else if j = i + 1 then
    lam / (lam + mu)
  else if j < i then
    mu / ((i : ℝ) * (lam + mu))
  else
    0

/-- Unapplied definitional equality for `catastropheTransitionProb`. -/
theorem catastropheTransitionProb_def (lam mu : ℝ) (i j : ℕ) :
    catastropheTransitionProb lam mu i j =
      if i = 0 then
        if j = 1 then 1 else 0
      else if j = i + 1 then
        lam / (lam + mu)
      else if j < i then
        mu / ((i : ℝ) * (lam + mu))
      else
        0 := by
  rfl

/-- From state `0`, the Markov chain `η` transitions deterministically to `1` (`cimart.tex:55`). -/
@[simp]
theorem catastropheTransitionProb_zero_one (lam mu : ℝ) :
    catastropheTransitionProb lam mu 0 1 = 1 := by
  simp [catastropheTransitionProb]

/-- From state `0`, transitions to any state `j ≠ 1` have probability `0`. -/
@[simp]
theorem catastropheTransitionProb_zero_of_ne_one (lam mu : ℝ) {j : ℕ} (hj : j ≠ 1) :
    catastropheTransitionProb lam mu 0 j = 0 := by
  simp [catastropheTransitionProb, hj]

/-- From state `i ≠ 0`, the upward step `i → i + 1` has probability `lam / (lam + mu)`
(`cimart.tex:53`). -/
@[simp]
theorem catastropheTransitionProb_succ_of_ne_zero (lam mu : ℝ) {i : ℕ} (hi : i ≠ 0) :
    catastropheTransitionProb lam mu i (i + 1) = lam / (lam + mu) := by
  simp [catastropheTransitionProb, hi]

/-- From state `i ≠ 0`, a catastrophe transition to `j < i` has uniform probability
`mu / (i * (lam + mu))` (`cimart.tex:54`). -/
@[simp]
theorem catastropheTransitionProb_lt_of_ne_zero (lam mu : ℝ) {i j : ℕ}
    (hi : i ≠ 0) (hj : j < i) :
    catastropheTransitionProb lam mu i j = mu / ((i : ℝ) * (lam + mu)) := by
  have hne : j ≠ i + 1 := by omega
  simp [catastropheTransitionProb, hi, hne, hj]

/-- From state `i ≠ 0`, transitions to `j = i` or `j > i + 1` have probability `0`. -/
theorem catastropheTransitionProb_eq_zero_of_not_valid (lam mu : ℝ) {i j : ℕ}
    (hi : i ≠ 0) (hne : j ≠ i + 1) (hnlt : ¬ j < i) :
    catastropheTransitionProb lam mu i j = 0 := by
  simp [catastropheTransitionProb, hi, hne, hnlt]

/-- All transition probabilities of `η` are nonnegative when `lam > 0` and `mu > 0`. -/
theorem catastropheTransitionProb_nonneg {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (i j : ℕ) : 0 ≤ catastropheTransitionProb lam mu i j := by
  unfold catastropheTransitionProb
  split_ifs
  · exact zero_le_one
  · exact le_refl 0
  · positivity
  · positivity
  · exact le_refl 0

/-- For every current state `i : ℕ`, the transition probabilities `catastropheTransitionProb`
over `j ∈ {0, ..., i + 1}` sum to `1` (`cimart.tex:50-57`). -/
theorem sum_catastropheTransitionProb_eq_one {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (i : ℕ) :
    ∑ j ∈ Finset.range (i + 2), catastropheTransitionProb lam mu i j = 1 := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ, catastropheTransitionProb_succ_of_ne_zero lam mu hi]
    rw [Finset.sum_range_succ]
    have hself : catastropheTransitionProb lam mu i i = 0 := by
      apply catastropheTransitionProb_eq_zero_of_not_valid lam mu hi <;> omega
    rw [hself, add_zero]
    have hsum : ∑ x ∈ Finset.range i, catastropheTransitionProb lam mu i x =
        ∑ _x ∈ Finset.range i, (mu / ((i : ℝ) * (lam + mu))) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact catastropheTransitionProb_lt_of_ne_zero lam mu hi (Finset.mem_range.mp hx)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hiR : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    have hlm : lam + mu ≠ 0 := by linarith
    field_simp [hiR, hlm]
    ring

/-! ### Pathwise Regular-and-Catastrophe Trajectory Representation (\ref{4.1}) -/

variable {Ω : Type*}

/-- Paired pre-catastrophe and post-catastrophe states `(ξ_x(τ_k-), ξ_x(τ_k))` at the `k`-th
catastrophe time `τ_k`, starting from initial state `x : ℕ` (`cimart.tex:299-310, 839-846`). -/
def catastropheStates (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) : ℕ → Ω → ℕ × ℕ
  | 0, _ => (x, x)
  | k + 1, ω =>
      let prevPost := (catastropheStates ν₁ τ ζ x k ω).2
      let pre := prevPost + (ν₁ (τ (k + 1) ω) ω - ν₁ (τ k ω) ω)
      let post := Int.toNat ((pre : ℤ) - ζ (k + 1) pre ω)
      (pre, post)

/-- Pre-catastrophe state `ξ_x(τ_k-)` at the `k`-th catastrophe time (`cimart.tex:300`). -/
def catastrophePreState (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  (catastropheStates ν₁ τ ζ x k ω).1

/-- Post-catastrophe state `ξ_x(τ_k)` at the `k`-th catastrophe time (`cimart.tex:300`). -/
def catastrophePostState (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  (catastropheStates ν₁ τ ζ x k ω).2

@[simp]
theorem catastrophePreState_zero (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) (ω : Ω) :
    catastrophePreState ν₁ τ ζ x 0 ω = x := by
  rfl

@[simp]
theorem catastrophePostState_zero (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) (ω : Ω) :
    catastrophePostState ν₁ τ ζ x 0 ω = x := by
  rfl

@[simp]
theorem catastrophePreState_succ (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x k : ℕ) (ω : Ω) :
    catastrophePreState ν₁ τ ζ x (k + 1) ω =
      catastrophePostState ν₁ τ ζ x k ω + (ν₁ (τ (k + 1) ω) ω - ν₁ (τ k ω) ω) := by
  rfl

@[simp]
theorem catastrophePostState_succ (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x k : ℕ) (ω : Ω) :
    catastrophePostState ν₁ τ ζ x (k + 1) ω =
      Int.toNat ((catastrophePreState ν₁ τ ζ x (k + 1) ω : ℤ) -
        ζ (k + 1) (catastrophePreState ν₁ τ ζ x (k + 1) ω) ω) := by
  rfl

/-- The Poisson process with uniform catastrophes `ξ_x(t)` started at initial state `ξ_x(0) = x`
(`cimart.tex:299-310, 813`). -/
def xiFrom (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  catastrophePostState ν₁ τ ζ x (ν₂ t ω) ω + (ν₁ t ω - ν₁ (τ (ν₂ t ω) ω) ω)

/-- Unapplied definitional equality for `xiFrom`. -/
theorem xiFrom_def (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x : ℕ) (t : ℝ) (ω : Ω) :
    xiFrom ν₁ ν₂ τ ζ x t ω =
      catastrophePostState ν₁ τ ζ x (ν₂ t ω) ω + (ν₁ t ω - ν₁ (τ (ν₂ t ω) ω) ω) := by
  rfl

/-- The Poisson process with uniform catastrophes `ξ(t) = ξ_0(t)` started at `0`
(`cimart.tex:62-64, 299-301`). -/
def xi (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (t : ℝ) (ω : Ω) : ℕ :=
  xiFrom ν₁ ν₂ τ ζ 0 t ω

/-- Unapplied definitional equality for `xi`. -/
theorem xi_def (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (t : ℝ) (ω : Ω) :
    xi ν₁ ν₂ τ ζ t ω = xiFrom ν₁ ν₂ τ ζ 0 t ω := by
  rfl

/-- The scaled process `ξ_T(t) := ξ(T * t) / φ(T)` (`cimart.tex:68-71`). -/
def xiScaled (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (φ : ℝ → ℝ) (T t : ℝ) (ω : Ω) : ℝ :=
  (xi ν₁ ν₂ τ ζ (T * t) ω : ℝ) / φ T

/-- Unapplied definitional equality for `xiScaled`. -/
theorem xiScaled_def (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (φ : ℝ → ℝ) (T t : ℝ) (ω : Ω) :
    xiScaled ν₁ ν₂ τ ζ φ T t ω = (xi ν₁ ν₂ τ ζ (T * t) ω : ℝ) / φ T := by
  rfl

@[simp]
theorem xiScaled_apply (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (φ : ℝ → ℝ) (T t : ℝ) (ω : Ω) :
    xiScaled ν₁ ν₂ τ ζ φ T t ω = (xi ν₁ ν₂ τ ζ (T * t) ω : ℝ) / φ T := by
  rfl

theorem xiScaled_one (ν₁ ν₂ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (φ : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    xiScaled ν₁ ν₂ τ ζ φ T 1 ω = (xi ν₁ ν₂ τ ζ T ω : ℝ) / φ T := by
  simp [xiScaled]

/-! ### Canonical Probability-Space Model of the Process -/

/-- A probability-space realization of the Poisson process with uniform catastrophes with growth
parameter `lam > 0`, catastrophe parameter `mu > 0`, and total Poisson rate `alpha > 0`
(`cimart.tex:48-65, 299-310`). -/
structure UniformCatastropheModel (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (alpha lam mu : ℝ) where
  /-- Positivity of the total Poisson jump rate `alpha`. -/
  alpha_pos : 0 < alpha
  /-- Positivity of the regular growth rate parameter `lam`. -/
  lam_pos : 0 < lam
  /-- Positivity of the catastrophe rate parameter `mu`. -/
  mu_pos : 0 < mu
  /-- The underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Regular growth Poisson counting process `ν₁(t)` of rate `alpha * lam / (lam + mu)`. -/
  ν₁ : ℝ → Ω → ℕ
  /-- Catastrophe Poisson counting process `ν₂(t)` of rate `alpha * mu / (lam + mu)`. -/
  ν₂ : ℝ → Ω → ℕ
  /-- Jump times `τ_0 = 0 < τ_1 < τ_2 < ...` of the catastrophe process `ν₂`. -/
  τ : ℕ → Ω → ℝ
  /-- Catastrophe sizes `ζ_k(m)` for catastrophe index `k : ℕ` and population size `m : ℕ`. -/
  ζ : ℕ → ℕ → Ω → ℤ
  /-- `ν₁(t) = 0` for `t ≤ 0`. -/
  ν₁_of_nonpos : ∀ ω ⦃t : ℝ⦄, t ≤ 0 → ν₁ t ω = 0
  /-- Sample paths of `ν₁` are nondecreasing. -/
  ν₁_mono : ∀ ω, Monotone (fun t : ℝ ↦ ν₁ t ω)
  /-- Sample paths of `ν₁` are right-continuous (locally constant on the right). -/
  ν₁_rightContinuous : ∀ ω (t : ℝ), ∃ δ > 0, ∀ s ∈ Icc t (t + δ), ν₁ s ω = ν₁ t ω
  /-- `ν₂(t) = 0` for `t ≤ 0`. -/
  ν₂_of_nonpos : ∀ ω ⦃t : ℝ⦄, t ≤ 0 → ν₂ t ω = 0
  /-- Sample paths of `ν₂` are nondecreasing. -/
  ν₂_mono : ∀ ω, Monotone (fun t : ℝ ↦ ν₂ t ω)
  /-- Initial jump time `τ_0 = 0` (`cimart.tex:305`). -/
  τ_zero : ∀ ω, τ 0 ω = 0
  /-- Catastrophe jump times `τ_k` are strictly increasing. -/
  τ_strictMono : ∀ ω, StrictMono (fun k : ℕ ↦ τ k ω)
  /-- Catastrophe jump times tend to infinity almost surely (`cimart.tex:930`). -/
  τ_tendsto_atTop : ∀ ω, Tendsto (fun k : ℕ ↦ τ k ω) atTop atTop
  /-- Duality between catastrophe jump times `τ_k` and catastrophe counts `ν₂(t)`. -/
  τ_le_iff_le_ν₂ : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → ∀ k : ℕ, τ k ω ≤ t ↔ k ≤ ν₂ t ω
  /-- Convention `ζ_0(m) = 0` for all `m ∈ ℕ` (`cimart.tex:309`). -/
  ζ_zero : ∀ m ω, ζ 0 m ω = 0
  /-- Reflection at `0`: `ζ_k(0) = -1` for all `k ≥ 1` (`cimart.tex:309`). -/
  ζ_at_zero : ∀ ⦃k : ℕ⦄, 0 < k → ∀ ω, ζ k 0 ω = -1
  /-- Support of catastrophe sizes: `1 ≤ ζ_k(m) ≤ m` for `k ≥ 1, m ≥ 1` (`cimart.tex:307`). -/
  ζ_mem_Icc : ∀ ⦃k m : ℕ⦄, 0 < k → 0 < m → ∀ ω, 1 ≤ ζ k m ω ∧ ζ k m ω ≤ (m : ℤ)
  /-- Measurability of `ν₁(t)`. -/
  measurable_ν₁ : ∀ t : ℝ, Measurable (ν₁ t)
  /-- Measurability of `ν₂(t)`. -/
  measurable_ν₂ : ∀ t : ℝ, Measurable (ν₂ t)
  /-- Measurability of `τ_k`. -/
  measurable_τ : ∀ k : ℕ, Measurable (τ k)
  /-- Measurability of `ζ_k(m)`. -/
  measurable_ζ : ∀ k m : ℕ, Measurable (ζ k m)
  /-- Stationary Poisson increment law of `ν₁` (`cimart.tex:304`). -/
  hasLaw_ν₁_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    HasLaw (fun ω ↦ ν₁ t ω - ν₁ s ω)
      (poissonMeasure (Real.toNNReal (alpha * lam / (lam + mu) * (t - s)))) P
  /-- Stationary Poisson increment law of `ν₂` (`cimart.tex:304`). -/
  hasLaw_ν₂_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    HasLaw (fun ω ↦ ν₂ t ω - ν₂ s ω)
      (poissonMeasure (Real.toNNReal (alpha * mu / (lam + mu) * (t - s)))) P
  /-- Independence of the increments of `ν₁` and `ν₂` (`cimart.tex:304`). -/
  indepFun_ν₁_sub_ν₂_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    IndepFun (fun ω ↦ ν₁ t ω - ν₁ s ω) (fun ω ↦ ν₂ t ω - ν₂ s ω) P
  /-- Uniform distribution of `ζ_k(m)` on `{1, ..., m}` for `k ≥ 1, m ≥ 1` (`cimart.tex:307`). -/
  ζ_uniform : ∀ ⦃k m r : ℕ⦄, 0 < k → 1 ≤ r → r ≤ m →
    P {ω | ζ k m ω = (r : ℤ)} = ENNReal.ofReal (1 / (m : ℝ))
  /-- Mutual independence of the sequence `k ↦ ζ_{k+1}(m)` (`cimart.tex:306`). -/
  iIndepFun_ζ_row : ∀ m : ℕ, iIndepFun (fun k : ℕ ↦ fun ω ↦ ζ (k + 1) m ω) P
  /-- Independence of each catastrophe row `ζ_{k+1}` from `(ν₁, ν₂, τ)` and all earlier
  catastrophe rows `{ζ_j}_{j ≤ k}` (`cimart.tex:306, 493-507`). -/
  indepFun_ζ_history : ∀ (k m : ℕ),
    IndepFun (fun ω ↦ ζ (k + 1) m ω)
      (fun ω ↦
        ((fun t : ℝ ↦ (ν₁ t ω, ν₂ t ω)),
         (fun j : ℕ ↦ τ j ω, fun (j : Fin (k + 1)) (m' : ℕ) ↦ ζ j.1 m' ω))) P

namespace UniformCatastropheModel

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {alpha lam mu : ℝ}
variable (M : UniformCatastropheModel Ω P alpha lam mu)

/-- Pre-catastrophe state `ξ_x(τ_k-)` for model `M`. -/
def preState (x k : ℕ) (ω : Ω) : ℕ :=
  catastrophePreState M.ν₁ M.τ M.ζ x k ω

/-- Post-catastrophe state `ξ_x(τ_k)` for model `M`. -/
def postState (x k : ℕ) (ω : Ω) : ℕ :=
  catastrophePostState M.ν₁ M.τ M.ζ x k ω

/-- The process `ξ_x(t)` started at `x : ℕ` for model `M` (`cimart.tex:813`). -/
def xiFrom (x : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  Papers.arxiv_2411_19255.xiFrom M.ν₁ M.ν₂ M.τ M.ζ x t ω

/-- The process `ξ(t) = ξ_0(t)` started at `0` for model `M` (`cimart.tex:63, 300`). -/
def xi (t : ℝ) (ω : Ω) : ℕ :=
  Papers.arxiv_2411_19255.xi M.ν₁ M.ν₂ M.τ M.ζ t ω

/-- The scaled process `ξ_T(t) = ξ(T * t) / φ(T)` for model `M` (`cimart.tex:69`). -/
def xiScaled (φ : ℝ → ℝ) (T t : ℝ) (ω : Ω) : ℝ :=
  Papers.arxiv_2411_19255.xiScaled M.ν₁ M.ν₂ M.τ M.ζ φ T t ω

@[simp]
theorem preState_zero (x : ℕ) (ω : Ω) : M.preState x 0 ω = x := by
  rfl

@[simp]
theorem postState_zero (x : ℕ) (ω : Ω) : M.postState x 0 ω = x := by
  rfl

theorem preState_succ (x k : ℕ) (ω : Ω) :
    M.preState x (k + 1) ω =
      M.postState x k ω + (M.ν₁ (M.τ (k + 1) ω) ω - M.ν₁ (M.τ k ω) ω) := by
  rfl

theorem postState_succ (x k : ℕ) (ω : Ω) :
    M.postState x (k + 1) ω =
      Int.toNat ((M.preState x (k + 1) ω : ℤ) - M.ζ (k + 1) (M.preState x (k + 1) ω) ω) := by
  rfl

theorem xiFrom_apply (x : ℕ) (t : ℝ) (ω : Ω) :
    M.xiFrom x t ω =
      M.postState x (M.ν₂ t ω) ω + (M.ν₁ t ω - M.ν₁ (M.τ (M.ν₂ t ω) ω) ω) := by
  rfl

@[simp]
theorem xi_eq_xiFrom_zero (t : ℝ) (ω : Ω) : M.xi t ω = M.xiFrom 0 t ω := by
  rfl

@[simp]
theorem xiScaled_apply (φ : ℝ → ℝ) (T t : ℝ) (ω : Ω) :
    M.xiScaled φ T t ω = (M.xiFrom 0 (T * t) ω : ℝ) / φ T := by
  rfl

theorem xiScaled_one (φ : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    M.xiScaled φ T 1 ω = (M.xiFrom 0 T ω : ℝ) / φ T := by
  simp [xiScaled_apply]

theorem τ_mono (ω : Ω) : Monotone (fun k : ℕ ↦ M.τ k ω) :=
  (M.τ_strictMono ω).monotone

theorem τ_nonneg (ω : Ω) (k : ℕ) : 0 ≤ M.τ k ω := by
  rw [← M.τ_zero ω]
  exact M.τ_mono ω (Nat.zero_le k)

@[simp]
theorem ν₁_zero (ω : Ω) : M.ν₁ 0 ω = 0 :=
  M.ν₁_of_nonpos ω le_rfl

@[simp]
theorem ν₂_zero (ω : Ω) : M.ν₂ 0 ω = 0 :=
  M.ν₂_of_nonpos ω le_rfl

/-- At the `k`-th catastrophe time `τ_k`, the catastrophe count `ν₂(τ_k)` is exactly `k`. -/
@[simp]
theorem ν₂_τ (ω : Ω) (k : ℕ) : M.ν₂ (M.τ k ω) ω = k := by
  have hnonneg : 0 ≤ M.τ k ω := M.τ_nonneg ω k
  have hle : k ≤ M.ν₂ (M.τ k ω) ω :=
    (M.τ_le_iff_le_ν₂ ω hnonneg k).mp le_rfl
  have hlt : ¬ (k + 1 ≤ M.ν₂ (M.τ k ω) ω) := by
    rw [← M.τ_le_iff_le_ν₂ ω hnonneg (k + 1)]
    exact not_le_of_gt (M.τ_strictMono ω (Nat.lt_succ_self k))
  omega

/-- For any `t ≥ 0`, the last catastrophe time `τ_{ν₂(t)}` before `t` satisfies `τ_{ν₂(t)} ≤ t`. -/
theorem τ_ν₂_le (ω : Ω) {t : ℝ} (ht : 0 ≤ t) : M.τ (M.ν₂ t ω) ω ≤ t :=
  (M.τ_le_iff_le_ν₂ ω ht (M.ν₂ t ω)).mpr le_rfl

/-- For any `t ≥ 0`, `t < τ_{ν₂(t) + 1}`. -/
theorem lt_τ_ν₂_add_one (ω : Ω) {t : ℝ} (ht : 0 ≤ t) : t < M.τ (M.ν₂ t ω + 1) ω := by
  by_contra hle
  have hlt : ¬ (M.ν₂ t ω + 1 ≤ M.ν₂ t ω) := by omega
  exact hlt ((M.τ_le_iff_le_ν₂ ω ht (M.ν₂ t ω + 1)).mp (not_lt.mp hle))

/-- At `t = 0`, `ξ_x(0) = x`. -/
@[simp]
theorem xiFrom_zero (x : ℕ) (ω : Ω) : M.xiFrom x 0 ω = x := by
  simp [xiFrom_apply, M.τ_zero]

/-- At `t = 0`, `ξ(0) = 0`. -/
theorem xi_zero (ω : Ω) : M.xi 0 ω = 0 := by
  simp

/-- The scaled process `ξ_T(t)` is nonnegative whenever `φ(T) ≥ 0`. -/
theorem xiScaled_nonneg {φ : ℝ → ℝ} {T : ℝ} (hφ : 0 ≤ φ T) (t : ℝ) (ω : Ω) :
    0 ≤ M.xiScaled φ T t ω :=
  div_nonneg (Nat.cast_nonneg _) hφ

/-- At every catastrophe `k + 1`, the pre-jump state minus `ζ_{k+1}` is nonnegative. -/
theorem sub_ζ_nonneg (x k : ℕ) (ω : Ω) :
    0 ≤ (M.preState x (k + 1) ω : ℤ) - M.ζ (k + 1) (M.preState x (k + 1) ω) ω := by
  have hk : 0 < k + 1 := Nat.add_pos_right k zero_lt_one
  rcases eq_or_ne (M.preState x (k + 1) ω) 0 with h0 | hpos
  · rw [h0, M.ζ_at_zero hk ω]
    omega
  · have hbound := (M.ζ_mem_Icc hk (Nat.pos_of_ne_zero hpos) ω).2
    omega

/-- In `ℤ`, the post-catastrophe state at `k + 1` equals the pre-catastrophe state
minus `ζ_{k+1}`. -/
theorem postState_succ_intCast (x k : ℕ) (ω : Ω) :
    (M.postState x (k + 1) ω : ℤ) =
      (M.preState x (k + 1) ω : ℤ) - M.ζ (k + 1) (M.preState x (k + 1) ω) ω := by
  rw [M.postState_succ, Int.toNat_of_nonneg (M.sub_ζ_nonneg x k ω)]

/-- Telescopic decomposition of `postState x k` at the `k`-th catastrophe time. -/
theorem postState_intCast_eq (x k : ℕ) (ω : Ω) :
    (M.postState x k ω : ℤ) =
      (x : ℤ) + (M.ν₁ (M.τ k ω) ω : ℤ) -
        ∑ j ∈ Finset.range (k + 1), M.ζ j (M.preState x j ω) ω := by
  induction k with
  | zero =>
    simp [M.τ_zero, M.ζ_zero]
  | succ k ih =>
    rw [M.postState_succ_intCast x k ω]
    have hpre : (M.preState x (k + 1) ω : ℤ) =
        (M.postState x k ω : ℤ) +
          ((M.ν₁ (M.τ (k + 1) ω) ω : ℤ) - (M.ν₁ (M.τ k ω) ω : ℤ)) := by
      rw [M.preState_succ, Nat.cast_add,
        Nat.cast_sub (M.ν₁_mono ω (M.τ_mono ω (Nat.le_succ k)))]
    rw [hpre, ih, Finset.sum_range_succ (n := k + 1)]
    ring

/-- **Representation (\ref{4.1}) (`cimart.tex:300, 841, 844`)**: for every `t ≥ 0` and initial
state `x : ℕ`, `ξ_x(t) = x + ν₁(t) - ∑_{k=0}^{ν₂(t)} ζ_k(ξ_x(τ_k-))`. -/
theorem xiFrom_intCast_eq (x : ℕ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    (M.xiFrom x t ω : ℤ) =
      (x : ℤ) + (M.ν₁ t ω : ℤ) -
        ∑ k ∈ Finset.range (M.ν₂ t ω + 1), M.ζ k (M.preState x k ω) ω := by
  rw [M.xiFrom_apply]
  have hle : M.ν₁ (M.τ (M.ν₂ t ω) ω) ω ≤ M.ν₁ t ω :=
    M.ν₁_mono ω (M.τ_ν₂_le ω ht)
  rw [Nat.cast_add, Nat.cast_sub hle, M.postState_intCast_eq x (M.ν₂ t ω) ω]
  ring

/-- **Representation (\ref{4.1}) (`cimart.tex:300`)**: for every `t ≥ 0`,
`ξ(t) = ν₁(t) - ∑_{k=0}^{ν₂(t)} ζ_k(ξ(τ_k-))`. -/
theorem xi_intCast_eq {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    (M.xi t ω : ℤ) =
      (M.ν₁ t ω : ℤ) -
        ∑ k ∈ Finset.range (M.ν₂ t ω + 1), M.ζ k (M.preState 0 k ω) ω := by
  simpa using M.xiFrom_intCast_eq 0 ht ω

/-- Subtraction form of representation (\ref{4.1}) over any time interval `[s, t]` (`0 ≤ s ≤ t`). -/
theorem xiFrom_intCast_sub_eq (x : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    (M.xiFrom x t ω : ℤ) - (M.xiFrom x s ω : ℤ) =
      ((M.ν₁ t ω : ℤ) - (M.ν₁ s ω : ℤ)) -
        ∑ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω), M.ζ k (M.preState x k ω) ω := by
  have ht : 0 ≤ t := hs.trans hst
  rw [M.xiFrom_intCast_eq x ht ω, M.xiFrom_intCast_eq x hs ω]
  have hν₂ : M.ν₂ s ω + 1 ≤ M.ν₂ t ω + 1 := Nat.add_le_add_right (M.ν₂_mono ω hst) 1
  have hIco :
      Finset.Ico (M.ν₂ s ω + 1) (M.ν₂ t ω + 1) = Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hsum :
      ∑ k ∈ Finset.range (M.ν₂ t ω + 1), M.ζ k (M.preState x k ω) ω =
        (∑ k ∈ Finset.range (M.ν₂ s ω + 1), M.ζ k (M.preState x k ω) ω) +
          ∑ k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω), M.ζ k (M.preState x k ω) ω := by
    rw [← hIco, Finset.sum_range_add_sum_Ico _ hν₂]
  linarith

/-- When no catastrophes occur on `(s, t]` (`ν₂(t) = ν₂(s)`), `ξ_x(t) = ξ_x(s) + (ν₁(t) - ν₁(s))`
(`cimart.tex:666, 741`). -/
theorem xiFrom_eq_add_nu1_sub_of_nu2_eq (x : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ω : Ω) (hν₂ : M.ν₂ t ω = M.ν₂ s ω) :
    M.xiFrom x t ω = M.xiFrom x s ω + (M.ν₁ t ω - M.ν₁ s ω) := by
  have hsub := M.xiFrom_intCast_sub_eq x hs hst ω
  rw [hν₂, Finset.Ioc_self, Finset.sum_empty, sub_zero] at hsub
  have hle : M.ν₁ s ω ≤ M.ν₁ t ω := M.ν₁_mono ω hst
  omega

/-- Single-step post-catastrophe bound: `postState x (k + 1) ≤ max (preState x (k + 1)) 1`. -/
theorem postState_succ_le_max_preState (x k : ℕ) (ω : Ω) :
    M.postState x (k + 1) ω ≤ max (M.preState x (k + 1) ω) 1 := by
  have hk : 0 < k + 1 := Nat.add_pos_right k zero_lt_one
  have h := M.postState_succ_intCast x k ω
  rcases eq_or_ne (M.preState x (k + 1) ω) 0 with h0 | hpos
  · rw [h0, M.ζ_at_zero hk ω] at h
    have hp : M.postState x (k + 1) ω = 1 := by omega
    rw [hp, h0]
    exact le_refl 1
  · have hbound := (M.ζ_mem_Icc hk (Nat.pos_of_ne_zero hpos) ω).1
    have hp : M.postState x (k + 1) ω ≤ M.preState x (k + 1) ω := by omega
    exact hp.trans (le_max_left _ _)

/-- Induction bound across `d` catastrophes from index `k₁` to `k₁ + d`. -/
private theorem postState_add_le_max_add_nu1_sub (x k₁ d : ℕ) (ω : Ω) :
    M.postState x (k₁ + d) ω ≤
      max (M.postState x k₁ ω) 1 +
        (M.ν₁ (M.τ (k₁ + d) ω) ω - M.ν₁ (M.τ k₁ ω) ω) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep := M.postState_succ_le_max_preState x (k₁ + d) ω
    have hpre := M.preState_succ x (k₁ + d) ω
    have hle1 : M.ν₁ (M.τ k₁ ω) ω ≤ M.ν₁ (M.τ (k₁ + d) ω) ω :=
      M.ν₁_mono ω (M.τ_mono ω (Nat.le_add_right k₁ d))
    have hle2 : M.ν₁ (M.τ (k₁ + d) ω) ω ≤ M.ν₁ (M.τ (k₁ + d + 1) ω) ω :=
      M.ν₁_mono ω (M.τ_mono ω (Nat.le_succ (k₁ + d)))
    omega

/-- Pathwise growth bound on `[s, t]` (`0 ≤ s ≤ t`):
`ξ_x(t) ≤ max (ξ_x(s)) 1 + (ν₁(t) - ν₁(s))` (`cimart.tex:590-593, 717`). -/
theorem xiFrom_le_max_add_nu1_sub (x : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    M.xiFrom x t ω ≤ max (M.xiFrom x s ω) 1 + (M.ν₁ t ω - M.ν₁ s ω) := by
  have ht : 0 ≤ t := hs.trans hst
  have hk : M.ν₂ s ω ≤ M.ν₂ t ω := M.ν₂_mono ω hst
  rcases eq_or_lt_of_le hk with heq | hlt
  · have h := M.xiFrom_eq_add_nu1_sub_of_nu2_eq x hs hst ω heq.symm
    have hmax : M.xiFrom x s ω ≤ max (M.xiFrom x s ω) 1 := le_max_left _ _
    omega
  · have hτ1 : M.τ (M.ν₂ s ω) ω ≤ s := M.τ_ν₂_le ω hs
    have hτ2 : s ≤ M.τ (M.ν₂ s ω + 1) ω := (M.lt_τ_ν₂_add_one ω hs).le
    have hτ3 : M.τ (M.ν₂ s ω + 1) ω ≤ M.τ (M.ν₂ t ω) ω := M.τ_mono ω hlt
    have hτ4 : M.τ (M.ν₂ t ω) ω ≤ t := M.τ_ν₂_le ω ht
    have hν1 : M.ν₁ (M.τ (M.ν₂ s ω) ω) ω ≤ M.ν₁ s ω := M.ν₁_mono ω hτ1
    have hν2 : M.ν₁ s ω ≤ M.ν₁ (M.τ (M.ν₂ s ω + 1) ω) ω := M.ν₁_mono ω hτ2
    have hν3 : M.ν₁ (M.τ (M.ν₂ s ω + 1) ω) ω ≤ M.ν₁ (M.τ (M.ν₂ t ω) ω) ω := M.ν₁_mono ω hτ3
    have hν4 : M.ν₁ (M.τ (M.ν₂ t ω) ω) ω ≤ M.ν₁ t ω := M.ν₁_mono ω hτ4
    have hpre1 : M.preState x (M.ν₂ s ω + 1) ω =
        M.xiFrom x s ω + (M.ν₁ (M.τ (M.ν₂ s ω + 1) ω) ω - M.ν₁ s ω) := by
      rw [M.preState_succ, M.xiFrom_apply]
      omega
    have hpost1 : M.postState x (M.ν₂ s ω + 1) ω ≤
        max (M.xiFrom x s ω) 1 + (M.ν₁ (M.τ (M.ν₂ s ω + 1) ω) ω - M.ν₁ s ω) := by
      have h := M.postState_succ_le_max_preState x (M.ν₂ s ω) ω
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
    have hd_Bound := M.postState_add_le_max_add_nu1_sub x (M.ν₂ s ω + 1) d ω
    rw [← hd] at hd_Bound
    have hxit := M.xiFrom_apply x t ω
    omega

/-- Global upper bound `ξ(t) ≤ ν₁(t) + 1` for all `t ≥ 0` (`cimart.tex:717`). -/
theorem xi_le_nu1_add_one {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    M.xi t ω ≤ M.ν₁ t ω + 1 := by
  rw [M.xi_eq_xiFrom_zero]
  have h := M.xiFrom_le_max_add_nu1_sub 0 le_rfl ht ω
  rw [M.xiFrom_zero, M.ν₁_zero] at h
  omega

/-- For every catastrophe index `k ∈ (ν₂(s), ν₂(t)]`, the time `u = max s (τ_{k-1})` lies in
`[s, t]` and satisfies `ξ_x(u) ≤ preState x k` (`cimart.tex:463-475`). -/
theorem exists_mem_Icc_xiFrom_le_preState (x : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (ω : Ω) {k : ℕ} (hk : k ∈ Finset.Ioc (M.ν₂ s ω) (M.ν₂ t ω)) :
    ∃ u ∈ Icc s t, M.xiFrom x u ω ≤ M.preState x k ω := by
  rcases Finset.mem_Ioc.mp hk with ⟨hks, hkt⟩
  have hst : s ≤ t := by
    by_contra hlt
    have hle : M.ν₂ t ω ≤ M.ν₂ s ω := M.ν₂_mono ω (not_le.mp hlt).le
    omega
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hτj1 : M.τ (j + 1) ω ≤ t := (M.τ_le_iff_le_ν₂ ω ht (j + 1)).mpr hkt
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hks) with rfl | hj
  · refine ⟨s, ⟨le_rfl, hst⟩, ?_⟩
    have hτs : M.τ (M.ν₂ s ω) ω ≤ s := M.τ_ν₂_le ω hs
    have hτs1 : s ≤ M.τ (M.ν₂ s ω + 1) ω := (M.lt_τ_ν₂_add_one ω hs).le
    have hν : M.ν₁ s ω ≤ M.ν₁ (M.τ (M.ν₂ s ω + 1) ω) ω := M.ν₁_mono ω hτs1
    have hν0 : M.ν₁ (M.τ (M.ν₂ s ω) ω) ω ≤ M.ν₁ s ω := M.ν₁_mono ω hτs
    rw [M.xiFrom_apply, M.preState_succ]
    omega
  · refine ⟨M.τ j ω, ⟨?_, (M.τ_mono ω (Nat.le_succ j)).trans hτj1⟩, ?_⟩
    · by_contra hlt
      have hle := (M.τ_le_iff_le_ν₂ ω hs j).mp (not_le.mp hlt).le
      omega
    · rw [M.xiFrom_apply, M.preState_succ, M.ν₂_τ ω j, tsub_self, add_zero]
      exact Nat.le_add_right _ _

/-- Right-continuity characterization of `M.ν₁ t ω`: `n ≤ M.ν₁ t ω` iff `n ≤ M.ν₁ q ω` for every
rational `q > t`. -/
theorem le_ν₁_iff_forall_rat_gt (ω : Ω) (t : ℝ) (n : ℕ) :
    n ≤ M.ν₁ t ω ↔ ∀ q : ℚ, t < (q : ℝ) → n ≤ M.ν₁ (q : ℝ) ω := by
  constructor
  · intro h q hq
    exact h.trans (M.ν₁_mono ω hq.le)
  · intro h
    obtain ⟨δ, hδ, hconst⟩ := M.ν₁_rightContinuous ω t
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    have hEq := hconst (q : ℝ) ⟨hq1.le, hq2.le⟩
    rw [← hEq]
    exact h q hq1

/-- Evaluating the right-continuous monotone process `M.ν₁` at any measurable random time `X`
yields a measurable random variable `ω ↦ M.ν₁ (X ω) ω`. -/
theorem measurable_ν₁_comp {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (fun ω ↦ M.ν₁ (X ω) ω) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hge : ∀ k : ℕ, MeasurableSet {ω | k ≤ M.ν₁ (X ω) ω} := by
    intro k
    have heq : {ω | k ≤ M.ν₁ (X ω) ω} =
        ⋂ q : ℚ, ({ω | (q : ℝ) ≤ X ω} ∪ {ω | k ≤ M.ν₁ (q : ℝ) ω}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_union]
      rw [M.le_ν₁_iff_forall_rat_gt]
      constructor
      · intro h q
        rcases le_or_gt (q : ℝ) (X ω) with hle | hlt
        · exact Or.inl hle
        · exact Or.inr (h q hlt)
      · intro h q hq
        rcases h q with hle | hk
        · exact absurd hq (not_lt.mpr hle)
        · exact hk
    rw [heq]
    refine MeasurableSet.iInter fun q ↦ (hX measurableSet_Ici).union ?_
    exact (M.measurable_ν₁ (q : ℝ)) (MeasurableSet.of_discrete (s := Ici k))
  have hsing : (fun ω ↦ M.ν₁ (X ω) ω) ⁻¹' {n} =
      {ω | n ≤ M.ν₁ (X ω) ω} \ {ω | n + 1 ≤ M.ν₁ (X ω) ω} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
    omega
  rw [hsing]
  exact (hge n).diff (hge (n + 1))

/-- Measurability of `(preState x k, postState x k)` for every `x k : ℕ`. -/
theorem measurable_catastropheStates (x : ℕ) :
    ∀ k : ℕ, Measurable (catastropheStates M.ν₁ M.τ M.ζ x k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_catastropheStates x k
    have hpre : Measurable (fun ω ↦ M.preState x (k + 1) ω) :=
      (measurable_snd.comp ih).add
        ((M.measurable_ν₁_comp (M.measurable_τ (k + 1))).sub
          (M.measurable_ν₁_comp (M.measurable_τ k)))
    have hζ_pre : Measurable (fun ω ↦ M.ζ (k + 1) (M.preState x (k + 1) ω) ω) := by
      refine measurable_to_countable' fun z ↦ ?_
      have heq : (fun ω ↦ M.ζ (k + 1) (M.preState x (k + 1) ω) ω) ⁻¹' {z} =
          ⋃ m : ℕ, ({ω | M.preState x (k + 1) ω = m} ∩ {ω | M.ζ (k + 1) m ω = z}) := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨M.preState x (k + 1) ω, rfl, h⟩, fun ⟨m, hm, hz⟩ ↦ hm ▸ hz⟩
      rw [heq]
      exact MeasurableSet.iUnion fun m ↦
        (hpre (measurableSet_singleton m)).inter
          (M.measurable_ζ (k + 1) m (measurableSet_singleton z))
    have hpost : Measurable (fun ω ↦ M.postState x (k + 1) ω) :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp hpre).sub hζ_pre)
    exact hpre.prodMk hpost

theorem measurable_preState (x k : ℕ) : Measurable (M.preState x k) :=
  measurable_fst.comp (M.measurable_catastropheStates x k)

theorem measurable_postState (x k : ℕ) : Measurable (M.postState x k) :=
  measurable_snd.comp (M.measurable_catastropheStates x k)

theorem measurable_xiFrom (x : ℕ) (t : ℝ) : Measurable (M.xiFrom x t) := by
  have hpost_ν₂ : Measurable (fun ω ↦ M.postState x (M.ν₂ t ω) ω) := by
    refine measurable_to_countable' fun n ↦ ?_
    have heq : (fun ω ↦ M.postState x (M.ν₂ t ω) ω) ⁻¹' {n} =
        ⋃ k : ℕ, ({ω | M.ν₂ t ω = k} ∩ {ω | M.postState x k ω = n}) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨M.ν₂ t ω, rfl, h⟩, fun ⟨k, hk, hn⟩ ↦ hk ▸ hn⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (M.measurable_ν₂ t (measurableSet_singleton k)).inter
        (M.measurable_postState x k (measurableSet_singleton n))
  have hτ_ν₂ : Measurable (fun ω ↦ M.τ (M.ν₂ t ω) ω) := by
    intro s hs
    have heq : (fun ω ↦ M.τ (M.ν₂ t ω) ω) ⁻¹' s =
        ⋃ k : ℕ, ({ω | M.ν₂ t ω = k} ∩ M.τ k ⁻¹' s) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨M.ν₂ t ω, rfl, h⟩, fun ⟨k, hk, hs'⟩ ↦ hk ▸ hs'⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (M.measurable_ν₂ t (measurableSet_singleton k)).inter (M.measurable_τ k hs)
  exact hpost_ν₂.add ((M.measurable_ν₁ t).sub (M.measurable_ν₁_comp hτ_ν₂))

theorem measurable_xi (t : ℝ) : Measurable (M.xi t) :=
  M.measurable_xiFrom 0 t

theorem measurable_xiScaled (φ : ℝ → ℝ) (T t : ℝ) : Measurable (M.xiScaled φ T t) :=
  (measurable_from_nat.comp (M.measurable_xi (T * t))).div_const (φ T)

end UniformCatastropheModel

end Papers.arxiv_2411_19255
