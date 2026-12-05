module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Matsushima, Yusuke Tajima,
   Xiao-Nan Lu, Masakazu Jimbo, "Efficient pooling designs and screening performance in group
   testing for two type defectives", arXiv:2405.09455 (v1), https://arxiv.org/abs/2405.09455v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Type Group Testing Model and Exact Marginal Posterior

This module formalizes Section II of Matsushima, Tajima, Lu, and Jimbo (`arXiv:2405.09455v1`),
modeling non-adaptive noisy group testing with two types of defectives `A` and `B`, three
collections of pools (`A`, `B`, and `AB`), binary symmetric/asymmetric channel sensitivity and
specificity, and the exact Bayes marginal posterior formula.

## Main declarations

- `Papers.arxiv_2405_09455.TwoTypePoolingSystem`: item set `ι` and three pool families indexed
  by `κA`, `κB`, and `κAB`.
- `Papers.arxiv_2405_09455.poolOutcomeA`, `Papers.arxiv_2405_09455.poolOutcomeB`,
  `Papers.arxiv_2405_09455.poolOutcomeAB`: noiseless Boolean OR test outcomes on pools for `A`,
  `B`, and `A ∨ B`.
- `Papers.arxiv_2405_09455.BinaryChannelParams`, `Papers.arxiv_2405_09455.channelLikelihood`,
  `Papers.arxiv_2405_09455.jointObservationLikelihood`: noisy channel model with constant
  sensitivity `p(1 | 1)` and specificity `p(0 | 0)` across all three pool types.
- `Papers.arxiv_2405_09455.exactMarginalPosterior`,
  `Papers.arxiv_2405_09455.marginalPosterior_eq_sum_bayes`: Bayes expansion for the marginal
  posterior `Pr(X_j^A = a, X_j^B = b | s^A, s^B, s^{AB})`.
- `Papers.arxiv_2405_09455.bernoulliPriorProb`, `Papers.arxiv_2405_09455.bernoulliPriorPMF`,
  `Papers.arxiv_2405_09455.bernoulliMarginalPosterior_eq`,
  `Papers.arxiv_2405_09455.card_marginalPosterior_configs_eq_four_pow`,
  `Papers.arxiv_2405_09455.counterexample_marginalPosterior_sum_count_two`: independent Bernoulli
  prior `PMF`, marginal posterior specialization, and exact configuration count `4 ^ (n - 1)`.

## Source correspondence

- `COMPSAC_eng_202407.tex` Section II (`lines 135-198`), including `\label{eq: 73}`.

## Formalization Notes

- In `COMPSAC_eng_202407.tex:197`, the number of summands in the marginal posterior expansion for
  a single item `c_j` among `n` items is stated as `2^{n-2}`. Summing over all configurations
  `(x_{-j}^A, x_{-j}^B) ∈ {0, 1}^{n-1} × {0, 1}^{n-1}` with `(X_j^A, X_j^B) = (a, b)` fixed
  actually involves `2^{n-1} · 2^{n-1} = 4^{n-1}` terms
  (`card_marginalPosterior_configs_eq_four_pow`; see
  `counterexample_marginalPosterior_sum_count_two` at `n = 2`).
-/

public section

namespace Papers.arxiv_2405_09455

open scoped BigOperators

/-- A two-type pooling system on an item type `ι` with pool index types `κA`, `κB`, and `κAB`
for tests targeting type `A`, type `B`, and combined `AB`, respectively. -/
@[ext]
structure TwoTypePoolingSystem (ι κA κB κAB : Type*) where
  /-- Pools testing exclusively for type `A` defectives. -/
  poolsA : κA → Finset ι
  /-- Pools testing exclusively for type `B` defectives. -/
  poolsB : κB → Finset ι
  /-- Pools reacting to either type `A` or type `B` defectives. -/
  poolsAB : κAB → Finset ι

/-- True noiseless test outcome `Z_i^A = ⋁_{j ∈ G_i} X_j^A` for a type-`A` pool `G_i`. -/
def poolOutcomeA {ι : Type*} (G : Finset ι) (xA : ι → Bool) : Bool :=
  ∃ j ∈ G, xA j = true

/-- True noiseless test outcome `Z_i^B = ⋁_{j ∈ G_i} X_j^B` for a type-`B` pool `G_i`. -/
def poolOutcomeB {ι : Type*} (G : Finset ι) (xB : ι → Bool) : Bool :=
  ∃ j ∈ G, xB j = true

/-- True noiseless test outcome `Z_i^{AB} = ⋁_{j ∈ G_i} (X_j^A ∨ X_j^B)` for a combined pool. -/
def poolOutcomeAB {ι : Type*} (G : Finset ι) (xA xB : ι → Bool) : Bool :=
  ∃ j ∈ G, (xA j || xB j) = true

@[simp]
lemma poolOutcomeA_eq_true_iff {ι : Type*} (G : Finset ι) (xA : ι → Bool) :
    poolOutcomeA G xA = true ↔ ∃ j ∈ G, xA j = true := by
  simp [poolOutcomeA]

@[simp]
lemma poolOutcomeB_eq_true_iff {ι : Type*} (G : Finset ι) (xB : ι → Bool) :
    poolOutcomeB G xB = true ↔ ∃ j ∈ G, xB j = true := by
  simp [poolOutcomeB]

@[simp]
lemma poolOutcomeAB_eq_true_iff {ι : Type*} (G : Finset ι) (xA xB : ι → Bool) :
    poolOutcomeAB G xA xB = true ↔ ∃ j ∈ G, (xA j || xB j) = true := by
  simp [poolOutcomeAB]

/-- Combined `AB` noiseless pool outcome equals the Boolean OR of `poolOutcomeA` and
`poolOutcomeB`. -/
lemma poolOutcomeAB_eq_or {ι : Type*} (G : Finset ι) (xA xB : ι → Bool) :
    poolOutcomeAB G xA xB = (poolOutcomeA G xA || poolOutcomeB G xB) := by
  apply Bool.eq_iff_iff.mpr
  simp only [poolOutcomeAB_eq_true_iff, poolOutcomeA_eq_true_iff, poolOutcomeB_eq_true_iff,
    Bool.or_eq_true]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, h⟩
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, hj, Or.inl h⟩
    · exact ⟨j, hj, Or.inr h⟩

/-- Noisy test channel parameters with sensitivity `p(1 | 1)` and specificity `p(0 | 0)` shared
across all `A`, `B`, and `AB` pools (`COMPSAC_eng_202407.tex:155-161`). -/
@[ext]
structure BinaryChannelParams where
  /-- Sensitivity `p(1 | 1) = Pr(S = 1 | Z = 1)`. -/
  sensitivity : ℝ
  /-- Specificity `p(0 | 0) = Pr(S = 0 | Z = 0)`. -/
  specificity : ℝ
  /-- Sensitivity is nonnegative. -/
  sensitivity_nonneg : 0 ≤ sensitivity
  /-- Sensitivity is at most `1`. -/
  sensitivity_le_one : sensitivity ≤ 1
  /-- Specificity is nonnegative. -/
  specificity_nonneg : 0 ≤ specificity
  /-- Specificity is at most `1`. -/
  specificity_le_one : specificity ≤ 1

/-- Single-pool likelihood `p(s | z)` for observed outcome `s` given true outcome `z`. -/
def channelLikelihood (ch : BinaryChannelParams) (s z : Bool) : ℝ :=
  match s, z with
  | true, true => ch.sensitivity
  | false, true => 1 - ch.sensitivity
  | false, false => ch.specificity
  | true, false => 1 - ch.specificity

@[simp]
lemma channelLikelihood_true_true (ch : BinaryChannelParams) :
    channelLikelihood ch true true = ch.sensitivity := by
  simp [channelLikelihood]

@[simp]
lemma channelLikelihood_false_true (ch : BinaryChannelParams) :
    channelLikelihood ch false true = 1 - ch.sensitivity := by
  simp [channelLikelihood]

@[simp]
lemma channelLikelihood_false_false (ch : BinaryChannelParams) :
    channelLikelihood ch false false = ch.specificity := by
  simp [channelLikelihood]

@[simp]
lemma channelLikelihood_true_false (ch : BinaryChannelParams) :
    channelLikelihood ch true false = 1 - ch.specificity := by
  simp [channelLikelihood]

/-- Single-pool channel likelihood `p(s | z)` is nonnegative for all `s, z : Bool`. -/
lemma channelLikelihood_nonneg (ch : BinaryChannelParams) (s z : Bool) :
    0 ≤ channelLikelihood ch s z := by
  cases s <;> cases z <;> simp [channelLikelihood]
  · linarith [ch.specificity_nonneg]
  · linarith [ch.sensitivity_le_one]
  · linarith [ch.specificity_le_one]
  · linarith [ch.sensitivity_nonneg]

/-- Single-pool channel likelihood sums to `1` over `s ∈ {false, true}` for every `z : Bool`. -/
lemma channelLikelihood_sum_bool (ch : BinaryChannelParams) (z : Bool) :
    channelLikelihood ch false z + channelLikelihood ch true z = 1 := by
  cases z <;> simp [channelLikelihood]

/-- Conditional likelihood `Pr(S^A = sA, S^B = sB, S^{AB} = sAB | X^A = xA, X^B = xB)` under
conditionally independent noisy pool measurements. -/
def jointObservationLikelihood {ι κA κB κAB : Type*} [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (xA xB : ι → Bool) : ℝ :=
  (∏ i : κA, channelLikelihood ch (sA i) (poolOutcomeA (sys.poolsA i) xA)) *
  (∏ i : κB, channelLikelihood ch (sB i) (poolOutcomeB (sys.poolsB i) xB)) *
  (∏ i : κAB, channelLikelihood ch (sAB i) (poolOutcomeAB (sys.poolsAB i) xA xB))

/-- Unfolded formula for `jointObservationLikelihood`. -/
lemma jointObservationLikelihood_def {ι κA κB κAB : Type*} [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (xA xB : ι → Bool) :
    jointObservationLikelihood sys ch sA sB sAB xA xB =
      (∏ i : κA, channelLikelihood ch (sA i) (poolOutcomeA (sys.poolsA i) xA)) *
      (∏ i : κB, channelLikelihood ch (sB i) (poolOutcomeB (sys.poolsB i) xB)) *
      (∏ i : κAB, channelLikelihood ch (sAB i) (poolOutcomeAB (sys.poolsAB i) xA xB)) := by
  rfl

/-- Joint observation likelihood is nonnegative for every state vector `(xA, xB)`. -/
lemma jointObservationLikelihood_nonneg {ι κA κB κAB : Type*} [Fintype κA] [Fintype κB]
    [Fintype κAB] (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool) (xA xB : ι → Bool) :
    0 ≤ jointObservationLikelihood sys ch sA sB sAB xA xB := by
  unfold jointObservationLikelihood
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Finset.prod_nonneg fun i _ ↦ channelLikelihood_nonneg ch _ _
  · exact Finset.prod_nonneg fun i _ ↦ channelLikelihood_nonneg ch _ _
  · exact Finset.prod_nonneg fun i _ ↦ channelLikelihood_nonneg ch _ _

/-- Total observation probability `Pr(S^A = sA, S^B = sB, S^{AB} = sAB)` obtained by marginalizing
over all defective state vectors `(xA, xB)`. -/
noncomputable def totalObservationProb {ι κA κB κAB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (prior : PMF ((ι → Bool) × (ι → Bool)))
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool) : ℝ :=
  ∑ x : (ι → Bool) × (ι → Bool),
    (prior x).toReal * jointObservationLikelihood sys ch sA sB sAB x.1 x.2

/-- Exact marginal posterior probability `Pr(X_j^A = a, X_j^B = b | s^A, s^B, s^{AB})` for item `j`
and defectiveness pair `(a, b)`. -/
noncomputable def exactMarginalPosterior {ι κA κB κAB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (prior : PMF ((ι → Bool) × (ι → Bool)))
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (j : ι) (a b : Bool) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 j = a ∧ x.2 j = b),
    (prior x).toReal * jointObservationLikelihood sys ch sA sB sAB x.1 x.2) /
  totalObservationProb sys ch prior sA sB sAB

/-- Bayes' theorem expansion for the marginal posterior probability:
`Pr(X_j^A = a, X_j^B = b | s) = K * ∑_{x : x_j^A = a, x_j^B = b} Pr(X = x) Pr(S = s | X = x)`
where `K = Pr(S = s)⁻¹`. -/
theorem marginalPosterior_eq_sum_bayes {ι κA κB κAB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (prior : PMF ((ι → Bool) × (ι → Bool)))
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (j : ι) (a b : Bool) :
    exactMarginalPosterior sys ch prior sA sB sAB j a b =
      (totalObservationProb sys ch prior sA sB sAB)⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 j = a ∧ x.2 j = b),
          (prior x).toReal * jointObservationLikelihood sys ch sA sB sAB x.1 x.2 := by
  unfold exactMarginalPosterior
  ring

/-- The four marginal posterior probabilities over `(a, b) ∈ Bool × Bool` sum to `1` whenever the
observation event has positive total probability. -/
theorem sum_exactMarginalPosterior_eq_one {ι κA κB κAB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (prior : PMF ((ι → Bool) × (ι → Bool)))
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (hpos : totalObservationProb sys ch prior sA sB sAB ≠ 0) (j : ι) :
    ∑ ab : Bool × Bool, exactMarginalPosterior sys ch prior sA sB sAB j ab.1 ab.2 = 1 := by
  unfold exactMarginalPosterior
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos]
  have huniv :
      (Finset.univ.biUnion fun ab : Bool × Bool ↦
        Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 j = ab.1 ∧ x.2 j = ab.2)) =
      Finset.univ := by
    ext x
    simp
  rw [← Finset.sum_biUnion, huniv]
  · rfl
  · intro ab₁ _ ab₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    apply hne
    ext
    · exact hx₁.1.symm.trans hx₂.1
    · exact hx₁.2.symm.trans hx₂.2

/-- Independent i.i.d. Bernoulli prior probability `Pr(X^A = xA, X^B = xB)` with item-wise defect
rates `pA` and `pB` (`COMPSAC_eng_202407.tex:174`). -/
def bernoulliPriorProb {ι : Type*} [Fintype ι] (pA pB : ℝ) (xA xB : ι → Bool) : ℝ :=
  (∏ j : ι, if xA j then pA else 1 - pA) * (∏ j : ι, if xB j then pB else 1 - pB)

/-- Unfolded formula for `bernoulliPriorProb`. -/
lemma bernoulliPriorProb_def {ι : Type*} [Fintype ι] (pA pB : ℝ) (xA xB : ι → Bool) :
    bernoulliPriorProb pA pB xA xB =
      (∏ j : ι, if xA j then pA else 1 - pA) * (∏ j : ι, if xB j then pB else 1 - pB) := by
  rfl

private lemma bernoulliPriorProb_nonneg {ι : Type*} [Fintype ι] {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (xA xB : ι → Bool) :
    0 ≤ bernoulliPriorProb pA pB xA xB := by
  unfold bernoulliPriorProb
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Finset.prod_nonneg fun j _ ↦ ?_)
  · split_ifs <;> linarith
  · split_ifs <;> linarith

private lemma sum_bernoulliPriorProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (pA pB : ℝ) :
    ∑ x : (ι → Bool) × (ι → Bool), bernoulliPriorProb pA pB x.1 x.2 = 1 := by
  have h1 : ∀ p : ℝ, (∑ f : ι → Bool, ∏ j : ι, if f j then p else 1 - p) = 1 := by
    intro p
    rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp
  rw [Fintype.sum_prod_type]
  dsimp only [bernoulliPriorProb]
  rw [← Finset.sum_mul_sum, h1 pA, h1 pB, one_mul]

/-- Canonical probability mass function `PMF ((ι → Bool) × (ι → Bool))` for independent i.i.d.
Bernoulli item defect rates `pA, pB ∈ [0, 1]`. -/
noncomputable def bernoulliPriorPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pA pB : ℝ) (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    PMF ((ι → Bool) × (ι → Bool)) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (bernoulliPriorProb pA pB x.1 x.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      bernoulliPriorProb_nonneg hpA0 hpA1 hpB0 hpB1 x.1 x.2),
      sum_bernoulliPriorProb_eq_one, ENNReal.ofReal_one])

@[simp]
lemma bernoulliPriorPMF_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pA pB : ℝ) (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (x : (ι → Bool) × (ι → Bool)) :
    (bernoulliPriorPMF pA pB hpA0 hpA1 hpB0 hpB1 x).toReal =
      bernoulliPriorProb pA pB x.1 x.2 := by
  rw [bernoulliPriorPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (bernoulliPriorProb_nonneg hpA0 hpA1 hpB0 hpB1 x.1 x.2)]

/-- Exact marginal posterior formula specialized to the independent Bernoulli
prior `bernoulliPriorPMF pA pB`. -/
theorem bernoulliMarginalPosterior_eq {ι κA κB κAB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (pA pB : ℝ) (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (j : ι) (a b : Bool) :
    exactMarginalPosterior sys ch (bernoulliPriorPMF pA pB hpA0 hpA1 hpB0 hpB1) sA sB sAB j a b =
      (∑ x : (ι → Bool) × (ι → Bool),
        bernoulliPriorProb pA pB x.1 x.2 *
          jointObservationLikelihood sys ch sA sB sAB x.1 x.2)⁻¹ *
      ∑ x ∈ Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 j = a ∧ x.2 j = b),
        bernoulliPriorProb pA pB x.1 x.2 *
          jointObservationLikelihood sys ch sA sB sAB x.1 x.2 := by
  rw [marginalPosterior_eq_sum_bayes]
  simp only [totalObservationProb, bernoulliPriorPMF_toReal]

/-- Exact cardinality of the configuration set `(x_{-j}^A, x_{-j}^B)` summed in `\label{eq: 73}`:
for `n = Fintype.card ι ≥ 1` items and fixed `(X_j^A, X_j^B) = (a, b)`, there are `4 ^ (n - 1)`
configurations. -/
theorem card_marginalPosterior_configs_eq_four_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (a b : Bool) :
    (Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 j = a ∧ x.2 j = b)).card =
      4 ^ (Fintype.card ι - 1) := by
  have hsingle : ∀ c : Bool,
      (Finset.univ.filter (fun f : ι → Bool ↦ f j = c)).card = 2 ^ (Fintype.card ι - 1) := by
    intro c
    let e : {f : ι → Bool // f j = c} ≃ ({k : ι // k ≠ j} → Bool) :=
      { toFun := fun f k ↦ f.1 k.1
        invFun := fun g ↦ ⟨fun k ↦ if hk : k = j then c else g ⟨k, hk⟩, by simp⟩
        left_inv := by
          intro ⟨f, hf⟩
          ext k
          by_cases hk : k = j
          · subst hk; simp [hf]
          · simp [hk]
        right_inv := by
          intro g
          ext ⟨k, hk⟩
          simp [hk] }
    have hcard_eq : Fintype.card {x : ι // x = j} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, hcard_eq]
  have hprod :
      Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 j = a ∧ x.2 j = b) =
        (Finset.univ.filter (fun f : ι → Bool ↦ f j = a)) ×ˢ
        (Finset.univ.filter (fun f : ι → Bool ↦ f j = b)) := by
    ext x
    simp
  rw [hprod, Finset.card_product, hsingle a, hsingle b, ← mul_pow]
  norm_num

/-- Counterexample showing that for `n = 2` items, the marginal posterior sum in `\label{eq: 73}`
has `4^{2-1} = 4` terms rather than `2^{2-2} = 1` as stated in `COMPSAC_eng_202407.tex:197`. -/
theorem counterexample_marginalPosterior_sum_count_two :
    (Finset.univ.filter
      (fun x : (Fin 2 → Bool) × (Fin 2 → Bool) ↦ x.1 0 = true ∧ x.2 0 = false)).card = 4 ∧
    4 ≠ 2 ^ (2 - 2) := by
  refine ⟨?_, by decide⟩
  simpa using card_marginalPosterior_configs_eq_four_pow (0 : Fin 2) true false

end Papers.arxiv_2405_09455

end
