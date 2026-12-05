module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Decompositions for Random Serial Dictatorship Estimation

Core definitions for the formalization of Caragiannis and Homrighausen,
*"Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship"*
(`arXiv:2405.14316`, Sections 2, 4, and 5).

## Main definitions

* `Papers.arxiv_2405_14316.ValueInstance`: assignment instance with nonnegative values and a
  consistent strict preference profile (`Cslib.GameTheory.RandomAssignment.Profile`).
* `Papers.arxiv_2405_14316.MetricCostInstance`: assignment instance with agent and item points
  in a metric space and a consistent strict preference profile.
* `Papers.arxiv_2405_14316.socialWelfare`, `optSW`, `rsdSW`: social welfare, optimal social
  welfare, and expected RSD social welfare.
* `Papers.arxiv_2405_14316.socialCost`, `optSC`, `rsdSC`: social cost, optimal social cost,
  and expected RSD social cost.
* `Papers.arxiv_2405_14316.IsEpsApprox`, `IsOverEpsApprox`, `IsUnderEpsApprox`,
  `IsWeakEpsApprox`: strict and non-strict multiplicative approximation predicates.
* `Papers.arxiv_2405_14316.alg1SW`, `alg1SC`, `alg2SC`: Algorithm 1 (sample mean) and
  Algorithm 2 (median of sample means, using `Cslib.median`).
* `Papers.arxiv_2405_14316.reduceProfile`, `reduceMetricCostInstance`: reduced `(n - 1)`-agent
  instance obtained after removing a first-acting agent and their top-ranked item.

## Main results

* `Papers.arxiv_2405_14316.serialDictatorship_first`: the first agent always receives their
  top-ranked item.
* `Papers.arxiv_2405_14316.serialDictatorship_succ_eq_reduce`: exact inductive decomposition of
  serial dictatorship after fixing the first agent.
* `Papers.arxiv_2405_14316.sum_perm_eq_sum_first`: bijection splitting sums over
  `Equiv.Perm (Fin (n + 1))` by the first agent `σ 0`.
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.GameTheory.RandomAssignment Cslib.Probability.PMF Finset MeasureTheory
open ProbabilityTheory

/-! ### Assignment Instances in the Value and Metric Cost Settings -/

/-- An assignment instance with `n` agents and `n` items in the value setting (`main.tex` §2).
Each agent `i` has nonnegative valuations `val i g` and a strict preference ranking `pref i`
consistent with `val i` (higher values appear at smaller rank indices). -/
@[ext]
structure ValueInstance (n : ℕ) where
  /-- Valuation `v_i(g)` of agent `i` for item `g`. -/
  val : Fin n → Fin n → ℝ
  /-- All valuations are nonnegative. -/
  val_nonneg : ∀ i g, 0 ≤ val i g
  /-- Strict preference profile over items (`pref i k` is agent `i`'s `k`-th preferred item). -/
  pref : Profile n
  /-- Items of higher value appear higher (at smaller rank) in each agent's preference order. -/
  consistent : ∀ i, Antitone (fun k : Fin n ↦ val i (pref i k))

/-- An assignment instance with `n` agents and `n` items in the metric cost setting (`main.tex` §2).
Agents and items are points in a metric space `X`, and each agent prefers items at smaller
distance. -/
@[ext]
structure MetricCostInstance (n : ℕ) (X : Type*) [MetricSpace X] where
  /-- Position of each agent in the metric space `X`. -/
  agentPos : Fin n → X
  /-- Position of each item in the metric space `X`. -/
  itemPos : Fin n → X
  /-- Strict preference profile over items (`pref i k` is agent `i`'s `k`-th preferred item). -/
  pref : Profile n
  /-- Items of smaller cost appear higher (at smaller rank) in each agent's preference order. -/
  consistent : ∀ i, Monotone (fun k : Fin n ↦ dist (agentPos i) (itemPos (pref i k)))

/-- Cost `c_i(g)` of agent `i` for item `g` in a metric cost instance. -/
@[expose] def MetricCostInstance.cost {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (i g : Fin n) : ℝ :=
  dist (I.agentPos i) (I.itemPos g)

lemma MetricCostInstance.cost_eq_dist {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (i g : Fin n) :
    I.cost i g = dist (I.agentPos i) (I.itemPos g) :=
  rfl

lemma MetricCostInstance.cost_nonneg {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (i g : Fin n) : 0 ≤ I.cost i g :=
  dist_nonneg

/-- Four-point triangle inequality for metric costs (`main.tex` §2):
`c_{i₁}(g₁) ≤ c_{i₁}(g₂) + c_{i₂}(g₂) + c_{i₂}(g₁)`. -/
lemma MetricCostInstance.cost_triangle {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (i₁ i₂ g₁ g₂ : Fin n) :
    I.cost i₁ g₁ ≤ I.cost i₁ g₂ + I.cost i₂ g₂ + I.cost i₂ g₁ := by
  unfold MetricCostInstance.cost
  calc dist (I.agentPos i₁) (I.itemPos g₁)
      ≤ dist (I.agentPos i₁) (I.itemPos g₂) + dist (I.itemPos g₂) (I.itemPos g₁) :=
        dist_triangle _ _ _
    _ ≤ dist (I.agentPos i₁) (I.itemPos g₂) +
          (dist (I.itemPos g₂) (I.agentPos i₂) + dist (I.agentPos i₂) (I.itemPos g₁)) := by
        gcongr
        exact dist_triangle _ _ _
    _ = dist (I.agentPos i₁) (I.itemPos g₂) + dist (I.agentPos i₂) (I.itemPos g₂) +
          dist (I.agentPos i₂) (I.itemPos g₁) := by
        rw [dist_comm (I.itemPos g₂) (I.agentPos i₂)]
        ring

lemma ValueInstance.val_le_top {n : ℕ} [NeZero n] (I : ValueInstance n) (i g : Fin n) :
    I.val i g ≤ I.val i (I.pref i 0) := by
  have h := I.consistent i (Fin.zero_le ((I.pref i).symm g))
  simpa only [Equiv.apply_symm_apply] using h

lemma MetricCostInstance.top_cost_le {n : ℕ} [NeZero n] {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (i g : Fin n) :
    I.cost i (I.pref i 0) ≤ I.cost i g := by
  have h := I.consistent i (Fin.zero_le ((I.pref i).symm g))
  simpa only [MetricCostInstance.cost, Equiv.apply_symm_apply] using h

/-! ### Social Welfare, Social Cost, Optimal Matchings, and RSD Expectations -/

/-- Social welfare `SW(M) = ∑ i, v_i(M_i)` of a matching `M`. -/
@[expose] def socialWelfare {n : ℕ} (I : ValueInstance n) (M : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, I.val i (M i)

lemma socialWelfare_eq_sum {n : ℕ} (I : ValueInstance n) (M : Equiv.Perm (Fin n)) :
    socialWelfare I M = ∑ i : Fin n, I.val i (M i) :=
  rfl

lemma socialWelfare_nonneg {n : ℕ} (I : ValueInstance n) (M : Equiv.Perm (Fin n)) :
    0 ≤ socialWelfare I M :=
  Finset.sum_nonneg fun i _ ↦ I.val_nonneg i (M i)

/-- Optimal (maximum) social welfare `OPT(I)` across all perfect matchings
`M : Equiv.Perm (Fin n)`. -/
noncomputable def optSW {n : ℕ} (I : ValueInstance n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (socialWelfare I)

lemma socialWelfare_le_optSW {n : ℕ} (I : ValueInstance n) (M : Equiv.Perm (Fin n)) :
    socialWelfare I M ≤ optSW I :=
  Finset.le_sup' (socialWelfare I) (Finset.mem_univ M)

lemma optSW_nonneg {n : ℕ} (I : ValueInstance n) : 0 ≤ optSW I :=
  (socialWelfare_nonneg I 1).trans (socialWelfare_le_optSW I 1)

lemma exists_optSW_matching {n : ℕ} (I : ValueInstance n) :
    ∃ M : Equiv.Perm (Fin n), socialWelfare I M = optSW I := by
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (socialWelfare I)
  exact ⟨M, hM.symm⟩

/-- Expected social welfare `RSD(I)` under a uniformly random agent ordering. -/
@[expose] noncomputable def rsdSW {n : ℕ} (I : ValueInstance n) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), socialWelfare I (serialDictatorship I.pref σ)

lemma rsdSW_eq_avg {n : ℕ} (I : ValueInstance n) :
    rsdSW I = (Nat.factorial n : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), socialWelfare I (serialDictatorship I.pref σ) :=
  rfl

lemma rsdSW_nonneg {n : ℕ} (I : ValueInstance n) : 0 ≤ rsdSW I := by
  unfold rsdSW
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun σ _ ↦ socialWelfare_nonneg I _)

lemma rsdSW_le_optSW {n : ℕ} (I : ValueInstance n) : rsdSW I ≤ optSW I := by
  unfold rsdSW
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), socialWelfare I (serialDictatorship I.pref σ)
      ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), optSW I := by
        gcongr with σ
        exact socialWelfare_le_optSW I _
    _ = optSW I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hfac.ne']

/-- Expected social welfare in terms of the RSD lottery matrix `rsd I.pref`. -/
lemma rsdSW_eq_sum_rsd {n : ℕ} (I : ValueInstance n) :
    rsdSW I = ∑ i : Fin n, ∑ g : Fin n, rsd I.pref i g * I.val i g := by
  unfold rsdSW socialWelfare
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), I.val i (serialDictatorship I.pref σ i)
      = (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n,
          (if serialDictatorship I.pref σ i = g then (1 : ℝ) else 0) * I.val i g := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp
    _ = ∑ g : Fin n, ((Nat.factorial n : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), if serialDictatorship I.pref σ i = g then (1 : ℝ) else 0) *
          I.val i g := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.sum_mul, mul_assoc]
    _ = ∑ g : Fin n, rsd I.pref i g * I.val i g := by
        refine Finset.sum_congr rfl fun g _ ↦ by rw [rsd_apply]

/-- Social cost `SC(M) = ∑ i, c_i(M_i)` of a matching `M`. -/
@[expose] def socialCost {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (M : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, I.cost i (M i)

lemma socialCost_eq_sum {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (M : Equiv.Perm (Fin n)) :
    socialCost I M = ∑ i : Fin n, I.cost i (M i) :=
  rfl

lemma socialCost_nonneg {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (M : Equiv.Perm (Fin n)) :
    0 ≤ socialCost I M :=
  Finset.sum_nonneg fun i _ ↦ I.cost_nonneg i (M i)

/-- Optimal (minimum) social cost `OPT(I)` across all perfect matchings `M : Equiv.Perm (Fin n)`. -/
noncomputable def optSC {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (socialCost I)

lemma optSC_le_socialCost {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (M : Equiv.Perm (Fin n)) :
    optSC I ≤ socialCost I M :=
  Finset.inf'_le (socialCost I) (Finset.mem_univ M)

lemma optSC_nonneg {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) : 0 ≤ optSC I := by
  unfold optSC
  exact Finset.le_inf' _ _ fun M _ ↦ socialCost_nonneg I M

lemma exists_optSC_matching {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) :
    ∃ M : Equiv.Perm (Fin n), socialCost I M = optSC I := by
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (socialCost I)
  exact ⟨M, hM.symm⟩

/-- Expected social cost `RSD(I)` under a uniformly random agent ordering. -/
@[expose] noncomputable def rsdSC {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ)

lemma rsdSC_eq_avg {n : ℕ} {X : Type*} [MetricSpace X] (I : MetricCostInstance n X) :
    rsdSC I = (Nat.factorial n : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) :=
  rfl

lemma rsdSC_nonneg {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) : 0 ≤ rsdSC I := by
  unfold rsdSC
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun σ _ ↦ socialCost_nonneg I _)

lemma optSC_le_rsdSC {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) : optSC I ≤ rsdSC I := by
  unfold rsdSC
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc optSC I
      = (Nat.factorial n : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), optSC I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hfac.ne']
    _ ≤ (Nat.factorial n : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), socialCost I (serialDictatorship I.pref σ) := by
        gcongr with σ
        exact optSC_le_socialCost I _

/-- Expected social cost in terms of the RSD lottery matrix `rsd I.pref`. -/
lemma rsdSC_eq_sum_rsd {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) :
    rsdSC I = ∑ i : Fin n, ∑ g : Fin n, rsd I.pref i g * I.cost i g := by
  unfold rsdSC socialCost
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), I.cost i (serialDictatorship I.pref σ i)
      = (Nat.factorial n : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n,
          (if serialDictatorship I.pref σ i = g then (1 : ℝ) else 0) * I.cost i g := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp
    _ = ∑ g : Fin n, ((Nat.factorial n : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), if serialDictatorship I.pref σ i = g then (1 : ℝ) else 0) *
          I.cost i g := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.sum_mul, mul_assoc]
    _ = ∑ g : Fin n, rsd I.pref i g * I.cost i g := by
        refine Finset.sum_congr rfl fun g _ ↦ by rw [rsd_apply]

/-! ### Approximation Predicates and Sampling Algorithms -/

/-- Strict `ε`-approximation (`main.tex` §2): `|Q - μ| < ε * μ`. -/
@[expose] def IsEpsApprox (ε μ Q : ℝ) : Prop :=
  |Q - μ| < ε * μ

lemma isEpsApprox_iff (ε μ Q : ℝ) : IsEpsApprox ε μ Q ↔ |Q - μ| < ε * μ :=
  Iff.rfl

/-- Strict over-`ε`-approximation (`main.tex` §2): `Q < (1 + ε) * μ`. -/
@[expose] def IsOverEpsApprox (ε μ Q : ℝ) : Prop :=
  Q < (1 + ε) * μ

lemma isOverEpsApprox_iff (ε μ Q : ℝ) : IsOverEpsApprox ε μ Q ↔ Q < (1 + ε) * μ :=
  Iff.rfl

/-- Strict under-`ε`-approximation (`main.tex` §2): `(1 - ε) * μ < Q`. -/
@[expose] def IsUnderEpsApprox (ε μ Q : ℝ) : Prop :=
  (1 - ε) * μ < Q

lemma isUnderEpsApprox_iff (ε μ Q : ℝ) : IsUnderEpsApprox ε μ Q ↔ (1 - ε) * μ < Q :=
  Iff.rfl

/-- Non-strict `ε`-approximation: `|Q - μ| ≤ ε * μ` (valid also when `μ = 0`). -/
@[expose] def IsWeakEpsApprox (ε μ Q : ℝ) : Prop :=
  |Q - μ| ≤ ε * μ

lemma isWeakEpsApprox_iff (ε μ Q : ℝ) : IsWeakEpsApprox ε μ Q ↔ |Q - μ| ≤ ε * μ :=
  Iff.rfl

lemma isEpsApprox_iff_over_and_under (ε μ Q : ℝ) :
    IsEpsApprox ε μ Q ↔ IsOverEpsApprox ε μ Q ∧ IsUnderEpsApprox ε μ Q := by
  unfold IsEpsApprox IsOverEpsApprox IsUnderEpsApprox
  rw [abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Algorithm 1 in the value setting (`main.tex`, Algorithm 1): average social welfare across `k`
sampled agent orderings. -/
@[expose] noncomputable def alg1SW {n : ℕ} (I : ValueInstance n) (k : ℕ)
    (ω : Fin k → Equiv.Perm (Fin n)) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))

lemma alg1SW_eq_avg {n : ℕ} (I : ValueInstance n) (k : ℕ) (ω : Fin k → Equiv.Perm (Fin n)) :
    alg1SW I k ω = (k : ℝ)⁻¹ * ∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j)) :=
  rfl

/-- Algorithm 1 in the metric cost setting (`main.tex`, §5): average social cost across `k`
sampled agent orderings. -/
@[expose] noncomputable def alg1SC {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (k : ℕ) (ω : Fin k → Equiv.Perm (Fin n)) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j))

lemma alg1SC_eq_avg {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (k : ℕ) (ω : Fin k → Equiv.Perm (Fin n)) :
    alg1SC I k ω = (k : ℝ)⁻¹ * ∑ j : Fin k, socialCost I (serialDictatorship I.pref (ω j)) :=
  rfl

/-- Algorithm 2 in the metric cost setting (`main.tex`, Algorithm 2): median of `lam` independent
executions of Algorithm 1, using `Cslib.median`. -/
@[expose] noncomputable def alg2SC {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (k lam : ℕ)
    (ω : Fin lam → Fin k → Equiv.Perm (Fin n)) : ℝ :=
  Cslib.median (fun j : Fin lam ↦ alg1SC I k (ω j))

lemma alg2SC_eq_median {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X) (k lam : ℕ)
    (ω : Fin lam → Fin k → Equiv.Perm (Fin n)) :
    alg2SC I k lam ω = Cslib.median (fun j : Fin lam ↦ alg1SC I k (ω j)) :=
  rfl

/-! ### Uniform Probability Measures for Sampling -/

/-- Probability of an event `E` under a single uniformly random ordering
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def uniformPermProb (n : ℕ) (E : Set (Equiv.Perm (Fin n))) : ℝ :=
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.real E

/-- Probability of an event `E` under `k` i.i.d. uniformly random orderings (Algorithm 1). -/
noncomputable def alg1Prob (n k : ℕ) (E : Set (Fin k → Equiv.Perm (Fin n))) : ℝ :=
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  (uniformOfFintype (Fin k → Equiv.Perm (Fin n))).toMeasure.real E

/-- Probability of an event `E` under `lam × k` i.i.d. uniformly random orderings (Algorithm 2). -/
noncomputable def alg2Prob (n k lam : ℕ)
    (E : Set (Fin lam → Fin k → Equiv.Perm (Fin n))) : ℝ :=
  let _ : MeasurableSpace (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⊤
  (uniformOfFintype (Fin lam → Fin k → Equiv.Perm (Fin n))).toMeasure.real E

/-- Expectation of any real-valued function under `Cslib.Probability.PMF.uniformOfFintype`. -/
lemma integral_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂(uniformOfFintype α).toMeasure =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
  rw [PMF.integral_eq_sum]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]

/-- Real measure of a finite set under `Cslib.Probability.PMF.uniformOfFintype`. -/
lemma measureReal_uniformOfFintype_finset {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) :
    ((uniformOfFintype α).toMeasure).real (s : Set α) =
      (s.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [measureReal_def, PMF.toMeasure_apply_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe, uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Real measure of any event under `Cslib.Probability.PMF.uniformOfFintype`. -/
lemma measureReal_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Set α) [DecidablePred (· ∈ s)] :
    ((uniformOfFintype α).toMeasure).real s =
      ((Finset.univ.filter fun a : α ↦ a ∈ s).card : ℝ) / (Fintype.card α : ℝ) := by
  have hs : s = ((Finset.univ.filter fun a : α ↦ a ∈ s) : Set α) := by
    ext a
    simp
  convert measureReal_uniformOfFintype_finset (Finset.univ.filter fun a : α ↦ a ∈ s) using 2

/-- `uniformOfFintype` on a finite Pi type equals the product measure `Measure.pi`. -/
lemma uniformOfFintype_pi_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (uniformOfFintype (ι → α)).toMeasure =
      Measure.pi (fun _ : ι ↦ (uniformOfFintype α).toMeasure) := by
  have : MeasurableSingletonClass (ι → α) := by
    refine ⟨fun f ↦ ?_⟩
    have : ({f} : Set (ι → α)) = Set.univ.pi (fun i ↦ {f i}) := by
      ext g
      simp [funext_iff]
    rw [this]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  refine Measure.ext_of_singleton fun f ↦ ?_
  have h1 : (uniformOfFintype (ι → α)).toMeasure {f} =
      ((Fintype.card α : ENNReal) ^ Fintype.card ι)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), uniformOfFintype_apply,
      Fintype.card_fun, Nat.cast_pow]
  have h2 : Measure.pi (fun _ : ι ↦ (uniformOfFintype α).toMeasure) {f} =
      ((Fintype.card α : ENNReal) ^ Fintype.card ι)⁻¹ := by
    have hset : ({f} : Set (ι → α)) = Set.univ.pi (fun i ↦ {f i}) := by
      ext g
      simp [funext_iff]
    rw [hset, Measure.pi_pi]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]
  rw [h1, h2]

lemma alg1Prob_eq_measurePi {n k : ℕ} (E : Set (Fin k → Equiv.Perm (Fin n)))
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    alg1Prob n k E =
      (Measure.pi (fun _ : Fin k ↦ (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure)).real E := by
  classical
  have : MeasurableSingletonClass (Fin k → Equiv.Perm (Fin n)) := by
    refine ⟨fun f ↦ ?_⟩
    have hset : ({f} : Set (Fin k → Equiv.Perm (Fin n))) = Set.univ.pi (fun i ↦ {f i}) := by
      ext g
      simp [funext_iff]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [← uniformOfFintype_pi_eq, measureReal_uniformOfFintype]
  unfold alg1Prob
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Fin k → Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact measureReal_uniformOfFintype E

/-- Transfer a property of `alg1Prob n k E` to the product uniform measure `Measure.pi` equipped
with the discrete measurable space on `Equiv.Perm (Fin n)`. -/
lemma alg1Prob_with_pi {n k : ℕ} {P : ℝ → Prop} {E : Set (Fin k → Equiv.Perm (Fin n))}
    (h : ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))],
      P ((Measure.pi fun _ : Fin k ↦ (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure).real E)) :
    P (alg1Prob n k E) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [alg1Prob_eq_measurePi]
  exact h

lemma alg2Prob_eq_measurePi {n k lam : ℕ}
    (E : Set (Fin lam → Fin k → Equiv.Perm (Fin n)))
    [MeasurableSpace (Fin k → Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Fin k → Equiv.Perm (Fin n))] :
    alg2Prob n k lam E =
      (Measure.pi (fun _ : Fin lam ↦
        (uniformOfFintype (Fin k → Equiv.Perm (Fin n))).toMeasure)).real E := by
  classical
  have : MeasurableSingletonClass (Fin lam → Fin k → Equiv.Perm (Fin n)) := by
    refine ⟨fun f ↦ ?_⟩
    have hset : ({f} : Set (Fin lam → Fin k → Equiv.Perm (Fin n))) =
        Set.univ.pi (fun i ↦ {f i}) := by
      ext g
      simp [funext_iff]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [← uniformOfFintype_pi_eq, measureReal_uniformOfFintype]
  unfold alg2Prob
  let _ : MeasurableSpace (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact measureReal_uniformOfFintype E

lemma alg1Prob_compl {n k : ℕ} (E : Set (Fin k → Equiv.Perm (Fin n))) :
    alg1Prob n k Eᶜ = 1 - alg1Prob n k E := by
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg1Prob
  exact probReal_compl_eq_one_sub trivial

lemma alg1Prob_univ {n k : ℕ} : alg1Prob n k Set.univ = 1 := by
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg1Prob
  exact probReal_univ

lemma alg1Prob_empty {n k : ℕ} : alg1Prob n k ∅ = 0 := by
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg1Prob
  exact measureReal_empty

lemma alg1Prob_mono {n k : ℕ} {E₁ E₂ : Set (Fin k → Equiv.Perm (Fin n))} (h : E₁ ⊆ E₂) :
    alg1Prob n k E₁ ≤ alg1Prob n k E₂ := by
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg1Prob
  exact measureReal_mono h

lemma alg1Prob_eq_measureReal_uniform {n k : ℕ} (E : Set (Fin k → Equiv.Perm (Fin n)))
    [MeasurableSpace (Fin k → Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Fin k → Equiv.Perm (Fin n))] :
    alg1Prob n k E = (uniformOfFintype (Fin k → Equiv.Perm (Fin n))).toMeasure.real E := by
  classical
  rw [measureReal_uniformOfFintype]
  unfold alg1Prob
  let _ : MeasurableSpace (Fin k → Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Fin k → Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact measureReal_uniformOfFintype E

lemma alg2Prob_compl {n k lam : ℕ} (E : Set (Fin lam → Fin k → Equiv.Perm (Fin n))) :
    alg2Prob n k lam Eᶜ = 1 - alg2Prob n k lam E := by
  let _ : MeasurableSpace (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg2Prob
  exact probReal_compl_eq_one_sub trivial

lemma alg2Prob_univ {n k lam : ℕ} : alg2Prob n k lam Set.univ = 1 := by
  let _ : MeasurableSpace (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg2Prob
  exact probReal_univ

lemma alg2Prob_empty {n k lam : ℕ} : alg2Prob n k lam ∅ = 0 := by
  let _ : MeasurableSpace (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg2Prob
  exact measureReal_empty

lemma alg2Prob_mono {n k lam : ℕ} {E₁ E₂ : Set (Fin lam → Fin k → Equiv.Perm (Fin n))}
    (h : E₁ ⊆ E₂) :
    alg2Prob n k lam E₁ ≤ alg2Prob n k lam E₂ := by
  let _ : MeasurableSpace (Fin lam → Fin k → Equiv.Perm (Fin n)) := ⊤
  unfold alg2Prob
  exact measureReal_mono h

lemma integral_socialWelfare_uniformPerm {n : ℕ} (I : ValueInstance n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ, socialWelfare I (serialDictatorship I.pref σ)
        ∂(uniformOfFintype (Equiv.Perm (Fin n))).toMeasure =
      rsdSW I := by
  rw [integral_uniformOfFintype, Fintype.card_perm, Fintype.card_fin, rsdSW]

lemma integral_socialCost_uniformPerm {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance n X)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ, socialCost I (serialDictatorship I.pref σ)
        ∂(uniformOfFintype (Equiv.Perm (Fin n))).toMeasure =
      rsdSC I := by
  rw [integral_uniformOfFintype, Fintype.card_perm, Fintype.card_fin, rsdSC]

/-! ### First-Step Decomposition of Serial Dictatorship -/

/-- The first agent `σ 0` in priority order always receives their top-ranked item `p (σ 0) 0`. -/
theorem serialDictatorship_first {n : ℕ} [NeZero n] (p : Profile n) (σ : Equiv.Perm (Fin n)) :
    serialDictatorship p σ (σ 0) = p (σ 0) 0 := by
  by_contra hne
  have hlt : (p (σ 0)).symm (p (σ 0) 0) < (p (σ 0)).symm (serialDictatorship p σ (σ 0)) := by
    rw [Equiv.symm_apply_apply]
    exact lt_of_le_of_ne (Fin.zero_le _) fun h ↦
      hne ((p (σ 0)).symm.injective (h.symm.trans (Equiv.symm_apply_apply (p (σ 0)) 0).symm))
  obtain ⟨j, hj, -⟩ := serialDictatorship_taken_before p σ hlt
  rw [Equiv.symm_apply_apply] at hj
  exact Nat.not_lt_zero _ hj

/-- Order-preserving index compression removing a single element `x : Fin (n + 1)`. -/
def finPredNe {n : ℕ} (x y : Fin (n + 1)) (h : y ≠ x) : Fin n :=
  if hlt : y < x then ⟨y.val, by omega⟩ else ⟨y.val - 1, by
    have hne : y.val ≠ x.val := fun hv ↦ h (Fin.ext hv)
    have hge : x.val < y.val := by omega
    omega⟩

lemma succAbove_finPredNe {n : ℕ} (x y : Fin (n + 1)) (h : y ≠ x) :
    x.succAbove (finPredNe x y h) = y := by
  unfold finPredNe
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt]
    · exact Fin.ext rfl
    · exact Fin.lt_def.mpr hlt
  · have hne : y.val ≠ x.val := fun hv ↦ h (Fin.ext hv)
    have hgt : x.val < y.val := by omega
    rw [Fin.succAbove_of_le_castSucc]
    · apply Fin.ext
      simp only [Fin.val_succ]
      omega
    · simp only [Fin.le_def, Fin.val_castSucc]
      omega

lemma finPredNe_succAbove {n : ℕ} (x : Fin (n + 1)) (g : Fin n) :
    finPredNe x (x.succAbove g) (Fin.succAbove_ne x g) = g := by
  exact Fin.succAbove_right_injective (succAbove_finPredNe x (x.succAbove g) (Fin.succAbove_ne x g))

lemma finPredNe_lt_finPredNe {n : ℕ} {x y₁ y₂ : Fin (n + 1)} (h₁ : y₁ ≠ x) (h₂ : y₂ ≠ x) :
    finPredNe x y₁ h₁ < finPredNe x y₂ h₂ ↔ y₁ < y₂ := by
  constructor
  · intro hlt
    have h := (Fin.strictMono_succAbove x) hlt
    rwa [succAbove_finPredNe, succAbove_finPredNe] at h
  · intro hlt
    by_contra hge
    have hle : finPredNe x y₂ h₂ ≤ finPredNe x y₁ h₁ := le_of_not_gt hge
    have h := (Fin.strictMono_succAbove x).monotone hle
    rw [succAbove_finPredNe, succAbove_finPredNe] at h
    exact hlt.not_ge h

/-- Restrict a strict item ranking `q : Equiv.Perm (Fin (n + 1))` by removing item `r`. -/
def reduceRank {n : ℕ} (q : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) : Equiv.Perm (Fin n) where
  toFun k := finPredNe r (q ((q.symm r).succAbove k)) fun h ↦
    Fin.succAbove_ne (q.symm r) k (q.injective (h.trans (q.apply_symm_apply r).symm))
  invFun g := finPredNe (q.symm r) (q.symm (r.succAbove g)) fun h ↦
    Fin.succAbove_ne r g (q.symm.injective (h.trans (q.symm_apply_apply (q.symm r)).symm |>.trans
      (by simp)))
  left_inv k := by
    simp only [succAbove_finPredNe, Equiv.symm_apply_apply, finPredNe_succAbove]
  right_inv g := by
    simp only [succAbove_finPredNe, Equiv.apply_symm_apply, finPredNe_succAbove]

lemma succAbove_reduceRank {n : ℕ} (q : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) (k : Fin n) :
    r.succAbove (reduceRank q r k) = q ((q.symm r).succAbove k) := by
  simp only [reduceRank, Equiv.coe_fn_mk, succAbove_finPredNe]

lemma reduceRank_symm_lt_iff {n : ℕ} (q : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1))
    (g₁ g₂ : Fin n) :
    (reduceRank q r).symm g₁ < (reduceRank q r).symm g₂ ↔
      q.symm (r.succAbove g₁) < q.symm (r.succAbove g₂) := by
  simp only [reduceRank, Equiv.coe_fn_symm_mk, finPredNe_lt_finPredNe]

/-- Reduced preference profile `p_{-i}` after removing agent `i` and item `p i 0`. -/
def reduceProfile {n : ℕ} (p : Profile (n + 1)) (i : Fin (n + 1)) : Profile n :=
  fun a ↦ reduceRank (p (i.succAbove a)) (p i 0)

/-- Reduced metric cost instance `I_{-i}` after removing agent `i` and item `I.pref i 0`
(`main.tex` §5.2). -/
def reduceMetricCostInstance {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance (n + 1) X) (i : Fin (n + 1)) : MetricCostInstance n X where
  agentPos a := I.agentPos (i.succAbove a)
  itemPos g := I.itemPos ((I.pref i 0).succAbove g)
  pref := reduceProfile I.pref i
  consistent a k₁ k₂ hk := by
    change dist (I.agentPos (i.succAbove a))
        (I.itemPos ((I.pref i 0).succAbove (reduceRank (I.pref (i.succAbove a)) (I.pref i 0) k₁))) ≤
      dist (I.agentPos (i.succAbove a))
        (I.itemPos ((I.pref i 0).succAbove (reduceRank (I.pref (i.succAbove a)) (I.pref i 0) k₂)))
    rw [succAbove_reduceRank, succAbove_reduceRank]
    exact I.consistent (i.succAbove a) ((Fin.strictMono_succAbove _).monotone hk)

lemma reduceMetricCostInstance_cost {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance (n + 1) X) (i : Fin (n + 1)) (a g : Fin n) :
    (reduceMetricCostInstance I i).cost a g =
      I.cost (i.succAbove a) ((I.pref i 0).succAbove g) := by
  unfold reduceMetricCostInstance MetricCostInstance.cost
  rfl

/-- Bijection `Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n)` extracting the first
agent `σ 0` and the induced permutation on the remaining `n` agents. -/
def permSplitFirst (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun σ :=
    (σ 0, {
      toFun := fun t ↦ finPredNe (σ 0) (σ t.succ) fun h ↦ Fin.succ_ne_zero t (σ.injective h)
      invFun := fun a ↦
        (σ.symm (Fin.succAbove (σ 0) a)).pred fun h ↦
          Fin.succAbove_ne (σ 0) a (by rw [← σ.apply_symm_apply (Fin.succAbove (σ 0) a), h])
      left_inv := fun t ↦ by
        simp only [succAbove_finPredNe, Equiv.symm_apply_apply, Fin.pred_succ]
      right_inv := fun a ↦ by
        have hne : σ.symm (Fin.succAbove (σ 0) a) ≠ 0 := fun h ↦
          Fin.succAbove_ne (σ 0) a (by rw [← σ.apply_symm_apply (Fin.succAbove (σ 0) a), h])
        simp only [Fin.succ_pred _ hne, Equiv.apply_symm_apply, finPredNe_succAbove]
    })
  invFun p :=
    {
      toFun := fun t ↦ Fin.cases p.1 (fun t' ↦ p.1.succAbove (p.2 t')) t
      invFun := fun j ↦
        if h : j = p.1 then 0 else (p.2.symm (finPredNe p.1 j h)).succ
      left_inv := fun t ↦ by
        refine Fin.cases ?_ (fun t' ↦ ?_) t
        · simp
        · simp only [Fin.cases_succ, Fin.succAbove_ne p.1, ↓reduceDIte, finPredNe_succAbove,
            Equiv.symm_apply_apply]
      right_inv := fun j ↦ by
        by_cases h : j = p.1
        · subst h
          simp
        · simp only [h, ↓reduceDIte, Fin.cases_succ, Equiv.apply_symm_apply, succAbove_finPredNe]
    }
  left_inv σ := by
    ext t
    refine Fin.cases ?_ (fun t' ↦ ?_) t
    · simp
    · simp only [Fin.cases_succ, Equiv.coe_fn_mk, succAbove_finPredNe]
  right_inv := by
    rintro ⟨i, τ⟩
    ext
    · simp
    · simp only [Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ, finPredNe_succAbove]

lemma permSplitFirst_symm_zero {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (permSplitFirst n).symm (i, τ) 0 = i := by
  unfold permSplitFirst
  rfl

lemma permSplitFirst_symm_succ {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (t : Fin n) :
    (permSplitFirst n).symm (i, τ) t.succ = i.succAbove (τ t) := by
  unfold permSplitFirst
  rfl

lemma permSplitFirst_symm_symm_succAbove {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (a : Fin n) :
    ((permSplitFirst n).symm (i, τ)).symm (i.succAbove a) = (τ.symm a).succ := by
  rw [Equiv.symm_apply_eq, permSplitFirst_symm_succ, Equiv.apply_symm_apply]

/-- First-step decomposition of serial dictatorship: when agent `i` acts first followed by `τ` on
the remaining agents, every remaining agent `i.succAbove a` receives the exact item assigned in the
reduced profile `reduceProfile p i` under `τ`. -/
theorem serialDictatorship_succ_eq_reduce {n : ℕ} (p : Profile (n + 1))
    (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    serialDictatorship p ((permSplitFirst n).symm (i, τ)) (i.succAbove a) =
      (p i 0).succAbove (serialDictatorship (reduceProfile p i) τ a) := by
  set σ := (permSplitFirst n).symm (i, τ)
  set r := p i 0
  have hσ0 : σ 0 = i := permSplitFirst_symm_zero i τ
  have hfirst : serialDictatorship p σ i = r := by
    rw [← hσ0]
    exact serialDictatorship_first p σ
  suffices h : ∀ t : ℕ, (ht : t < n) →
      serialDictatorship p σ (i.succAbove (τ ⟨t, ht⟩)) =
        r.succAbove (serialDictatorship (reduceProfile p i) τ (τ ⟨t, ht⟩)) by
    have ha := h (τ.symm a).val (τ.symm a).isLt
    have hfin : (⟨(τ.symm a).val, (τ.symm a).isLt⟩ : Fin n) = τ.symm a := Fin.eta _ _
    rw [hfin, Equiv.apply_symm_apply] at ha
    exact ha
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    set b := τ ⟨t, ht⟩
    set o₁ := serialDictatorship p σ (i.succAbove b)
    set o₂ := r.succAbove (serialDictatorship (reduceProfile p i) τ b)
    have ho₁_ne : o₁ ≠ r := by
      intro heq
      have hinj := (serialDictatorship p σ).injective (heq.trans hfirst.symm)
      exact Fin.succAbove_ne i b hinj
    have hrank_eq : (p (i.succAbove b)).symm o₁ = (p (i.succAbove b)).symm o₂ := by
      refine le_antisymm ?_ ?_
      · by_contra hnot
        have hlt : (p (i.succAbove b)).symm o₂ < (p (i.succAbove b)).symm o₁ := lt_of_not_ge hnot
        obtain ⟨j, hj_lt, hj_eq⟩ := serialDictatorship_taken_before p σ hlt
        rw [permSplitFirst_symm_symm_succAbove, Equiv.symm_apply_apply] at hj_lt
        have hj_ne : j ≠ i := by
          intro hji
          have ho₂_eq : o₂ = r := by
            rw [← hj_eq, hji, hfirst]
          exact Fin.succAbove_ne r _ ho₂_eq
        set s_fin := σ.symm j with hs_fin_def
        have hs_ne : s_fin ≠ 0 := by
          intro h0
          apply hj_ne
          calc j = σ s_fin := (σ.apply_symm_apply j).symm
            _ = σ 0 := by rw [h0]
            _ = i := hσ0
        have hs_pos : 0 < s_fin.val := Nat.pos_of_ne_zero (fun h0 ↦ hs_ne (Fin.ext h0))
        have hs_lt : s_fin.val - 1 < t := by
          simp only [Fin.val_succ] at hj_lt
          omega
        let s : Fin n := ⟨s_fin.val - 1, by omega⟩
        have hs_succ : s.succ = s_fin := by
          apply Fin.ext
          simp only [s, Fin.val_succ]
          omega
        have hj_repr : j = i.succAbove (τ s) := by
          rw [← permSplitFirst_symm_succ i τ s, hs_succ]
          exact (σ.apply_symm_apply j).symm
        have hprev := ih s.val hs_lt s.isLt
        have hs_eta : (⟨s.val, s.isLt⟩ : Fin n) = s := Fin.eta s s.isLt
        rw [hs_eta, ← hj_repr, hj_eq] at hprev
        have hτ_eq : τ s = b :=
          (serialDictatorship (reduceProfile p i) τ).injective
            (Fin.succAbove_right_injective hprev.symm)
        have : s = ⟨t, ht⟩ := τ.injective hτ_eq
        exact (ne_of_lt hs_lt) (congrArg Fin.val this)
      · by_contra hnot
        have hlt : (p (i.succAbove b)).symm o₁ < (p (i.succAbove b)).symm o₂ := lt_of_not_ge hnot
        let g₁ := finPredNe r o₁ ho₁_ne
        have hg₁ : r.succAbove g₁ = o₁ := succAbove_finPredNe r o₁ ho₁_ne
        have hlt' : (reduceProfile p i b).symm g₁ <
            (reduceProfile p i b).symm (serialDictatorship (reduceProfile p i) τ b) := by
          rw [reduceProfile, reduceRank_symm_lt_iff, hg₁]
          exact hlt
        obtain ⟨c, hc_lt, hc_eq⟩ := serialDictatorship_taken_before (reduceProfile p i) τ hlt'
        rw [Equiv.symm_apply_apply] at hc_lt
        have hprev := ih (τ.symm c).val hc_lt (τ.symm c).isLt
        have hc_eta : (⟨(τ.symm c).val, (τ.symm c).isLt⟩ : Fin n) = τ.symm c := Fin.eta _ _
        rw [hc_eta, Equiv.apply_symm_apply, hc_eq, hg₁] at hprev
        have hcb : c = b :=
          Fin.succAbove_right_injective ((serialDictatorship p σ).injective hprev)
        subst hcb
        rw [Equiv.symm_apply_apply] at hc_lt
        exact lt_irrefl _ hc_lt
    exact (p (i.succAbove b)).symm.injective hrank_eq

/-- Social cost decomposes into the first agent's cost plus the reduced instance's social cost. -/
lemma socialCost_sd_split {n : ℕ} {X : Type*} [MetricSpace X]
    (I : MetricCostInstance (n + 1) X) (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    socialCost I (serialDictatorship I.pref ((permSplitFirst n).symm (i, τ))) =
      I.cost i (I.pref i 0) +
        socialCost (reduceMetricCostInstance I i)
          (serialDictatorship (reduceMetricCostInstance I i).pref τ) := by
  unfold socialCost
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  · set σ := (permSplitFirst n).symm (i, τ)
    have hσ0 : σ 0 = i := permSplitFirst_symm_zero i τ
    have hfirst : serialDictatorship I.pref σ i = I.pref i 0 := by
      rw [← hσ0]
      exact serialDictatorship_first I.pref σ
    rw [hfirst]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [serialDictatorship_succ_eq_reduce, reduceMetricCostInstance_cost]
    rfl

/-- Splitting a sum over `Equiv.Perm (Fin (n + 1))` by the first agent `σ 0`. -/
lemma sum_perm_eq_sum_first {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm (Fin (n + 1)) → M) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), f σ =
      ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n), f ((permSplitFirst n).symm (i, τ)) := by
  rw [← Equiv.sum_comp (permSplitFirst n).symm f, Fintype.sum_prod_type]

/-- Average over `Equiv.Perm (Fin (n + 1))` splits as average over the first agent `i` of the
average over `Equiv.Perm (Fin n)`. -/
lemma avg_perm_eq_avg_first {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), f σ =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ((Nat.factorial n : ℝ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin n), f ((permSplitFirst n).symm (i, τ))) := by
  rw [sum_perm_eq_sum_first, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum]

end Papers.arxiv_2405_14316
