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

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.CostCap
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PoissonBinomial
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Levin's Work-Balance Method

This file formalizes Lemma 4.6 (`lemma:levin`, `main.tex:385-387`) with worst-case resource cost
`O(ε⁻¹ log(1 / ε))`, as well as Appendix Algorithm 1 (`alg:levin`, `main.tex:902-935`) with
worst-case resource cost `O(ε⁻¹ log²(1 / ε))`.

## Main definitions

- `LevinQuery`, `levinSpec`, `levinCost`, `levinOracle`: oracle interface and cost model for
  Levin's work-balance search.
- `levinProg`, `levinBudget`: budget-capped sequential-doubling work-balance tester achieving
  worst-case cost `O(ε⁻¹ log(1 / ε))`.
- `levinAlg1`, `levinAlg1Budget`: explicit Appendix Algorithm 1 (`alg:levin`, `main.tex:902-935`)
  achieving worst-case cost `O(ε⁻¹ log²(1 / ε))`.

## Main results

- `levin_work_balance`: Lemma 4.6 (`lemma:levin`, `main.tex:385-387`), establishing worst-case
  cost `O((cY + cB) * ε⁻¹ * log₂(4 / ε))`, completeness `≥ 2/3`, and soundness `≤ 1/3`.
- `levinAlg1_correct`: completeness, soundness, and `O((cY + cB) * ε⁻¹ * log₂(4 / ε)²)` worst-case
  cost of Appendix Algorithm 1 (`alg:levin`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib
open scoped ENNReal

/-! ### Elementary dyadic layer-cake and binomial majority-vote bounds -/

private theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [mul_one, Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h1 k

private theorem exp_neg_le_half_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (2 : ℝ)⁻¹ ^ k := by
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) (two_pow_le_exp k)

private theorem geom_half_sum (a b : ℕ) (hab : a ≤ b) :
    (2 : ℝ)⁻¹ ^ b + ∑ t ∈ Finset.Icc (a + 1) b, (2 : ℝ)⁻¹ ^ t = (2 : ℝ)⁻¹ ^ a := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hsplit : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hpow : (2 : ℝ)⁻¹ ^ (b + 1) + (2 : ℝ)⁻¹ ^ (b + 1) = (2 : ℝ)⁻¹ ^ b := by
        rw [pow_succ]; ring
      linarith [ih (Nat.lt_succ_iff.mp hlt)]

/-- Dyadic layer-cake inequality: for `T ≥ 1` and `x ∈ [0, 1]`,
`x ≤ 2⁻ᵀ + ∑_{t=1}^T 2⁻ᵗ · 1_{x > 2⁻ᵗ}`. -/
private theorem dyadic_layer_cake {T : ℕ} (hT : 1 ≤ T) {x : ℝ} (hx : x ≤ 1) :
    x ≤ (2 : ℝ)⁻¹ ^ T +
      ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * if (2 : ℝ)⁻¹ ^ t < x then 1 else 0 := by
  by_cases hlow : x ≤ (2 : ℝ)⁻¹ ^ T
  · have hnn : 0 ≤ ∑ t ∈ Finset.Icc 1 T,
        (2 : ℝ)⁻¹ ^ t * if (2 : ℝ)⁻¹ ^ t < x then 1 else 0 :=
      Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
    linarith
  · push Not at hlow
    classical
    have hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ (2 : ℝ)⁻¹ ^ t < x := ⟨T, hT, le_rfl, hlow⟩
    let t₀ := Nat.find hex
    have ht₀ : 1 ≤ t₀ ∧ t₀ ≤ T ∧ (2 : ℝ)⁻¹ ^ t₀ < x := Nat.find_spec hex
    have hxle : x ≤ (2 : ℝ)⁻¹ ^ (t₀ - 1) := by
      rcases eq_or_lt_of_le ht₀.1 with h1 | hgt
      · rw [← h1]; simpa using hx
      · by_contra hcontra
        push Not at hcontra
        have hlt : t₀ - 1 < t₀ := by omega
        exact Nat.find_min hex hlt ⟨by omega, by omega, hcontra⟩
    have hsub : Finset.Icc t₀ T ⊆ Finset.Icc 1 T := by
      intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      omega
    have hsum_ge :
        ∑ t ∈ Finset.Icc t₀ T, (2 : ℝ)⁻¹ ^ t ≤
          ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * if (2 : ℝ)⁻¹ ^ t < x then 1 else 0 := by
      calc ∑ t ∈ Finset.Icc t₀ T, (2 : ℝ)⁻¹ ^ t
          = ∑ t ∈ Finset.Icc t₀ T,
              (2 : ℝ)⁻¹ ^ t * if (2 : ℝ)⁻¹ ^ t < x then 1 else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            have hpow : (2 : ℝ)⁻¹ ^ t ≤ (2 : ℝ)⁻¹ ^ t₀ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ht.1
            have hlt : (2 : ℝ)⁻¹ ^ t < x := lt_of_le_of_lt hpow ht₀.2.2
            rw [ite_eq_left hlt, mul_one]
        _ ≤ ∑ t ∈ Finset.Icc 1 T,
              (2 : ℝ)⁻¹ ^ t * if (2 : ℝ)⁻¹ ^ t < x then 1 else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => ?_
            split_ifs <;> positivity
    have hgeom := geom_half_sum (t₀ - 1) T (by omega)
    rw [show t₀ - 1 + 1 = t₀ by omega] at hgeom
    linarith

private noncomputable def levinBinom (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF ℕ :=
  Cslib.Probability.PMF.poissonBinomial (List.replicate N ⟨p, hp⟩)

private theorem levinBinom_apply_toReal (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (levinBinom N p hp k).toReal = (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) :=
  Cslib.Probability.PMF.poissonBinomial_replicate_apply_toReal N k ⟨p, hp⟩

private theorem levinBinom_toOuterMeasure_toReal (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (E : Set ℕ) [DecidablePred (· ∈ E)] :
    ((levinBinom N p hp).toOuterMeasure E).toReal =
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => k ∈ E),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
  classical
  have htsum : (levinBinom N p hp).toOuterMeasure E =
      ∑ k ∈ Finset.range (N + 1), if k ∈ E then levinBinom N p hp k else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun k _ => by simp [Set.indicator_apply]
    · intro k hk
      have hgt : N < k := by simp only [Finset.mem_range] at hk; omega
      rw [Set.indicator_apply]
      split_ifs
      · simpa [levinBinom] using Cslib.Probability.PMF.poissonBinomial_eq_zero_of_lt
          (ps := List.replicate N ⟨p, hp⟩) (by simpa using hgt)
      · rfl
  rw [htsum, ENNReal.toReal_sum (fun k _ => by split_ifs <;> simp [PMF.apply_ne_top]),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · exact levinBinom_apply_toReal N p hp k
  · simp

/-- Majority-vote lower tail: for `p ≥ 2/3` and `X ~ Bin(K, p)`,
`Pr[2 * X ≤ K] ≤ exp(-K / 18)`. -/
private theorem binom_majority_lower_tail (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp23 : (2 / 3 : ℝ) ≤ p) :
    ((levinBinom K p hp).toOuterMeasure {k : ℕ | 2 * k ≤ K}).toReal ≤
      Real.exp (-(K : ℝ) / 18) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  · classical
    rw [levinBinom_toOuterMeasure_toReal]
    have hsub :
        (Finset.range (K + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | 2 * k ≤ K} : Set ℕ)) ⊆
          (Finset.range (K + 1)).filter
            (fun k : ℕ => (K : ℝ) / 6 ≤ (K : ℕ) * p - (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hk2 : 2 * (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have hle1 :
        ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | 2 * k ≤ K} : Set ℕ)),
            (K.choose k : ℝ) * p ^ k * (1 - p) ^ (K - k) ≤
          ∑ k ∈ (Finset.range (K + 1)).filter
              (fun k : ℕ => (K : ℝ) / 6 ≤ (K : ℕ) * p - (k : ℝ)),
            (K.choose k : ℝ) * p ^ k * (1 - p) ^ (K - k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      have hp0 : 0 ≤ p := hp.1
      positivity
    have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le K hp.1 hp.2
      (t := (K : ℝ) / 6) (by positivity)
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    have hexp : -2 * ((K : ℝ) / 6) ^ 2 / (K : ℕ) = -(K : ℝ) / 18 := by
      field_simp [hKpos]; ring
    rw [hexp] at hhoeff
    exact le_trans hle1 hhoeff

/-- Majority-vote upper tail: for `p ≤ 1/3` and `X ~ Bin(K, p)`,
`Pr[K ≤ 2 * X] ≤ exp(-K / 18)`. -/
private theorem binom_majority_upper_tail (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp13 : p ≤ 1 / 3) :
    ((levinBinom K p hp).toOuterMeasure {k : ℕ | K ≤ 2 * k}).toReal ≤
      Real.exp (-(K : ℝ) / 18) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  · classical
    rw [levinBinom_toOuterMeasure_toReal]
    have hsub :
        (Finset.range (K + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | K ≤ 2 * k} : Set ℕ)) ⊆
          (Finset.range (K + 1)).filter
            (fun k : ℕ => (K : ℝ) / 6 ≤ (k : ℝ) - (K : ℕ) * p) := by
      intro k hk
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hk2 : (K : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk.2
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have hle1 :
        ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | K ≤ 2 * k} : Set ℕ)),
            (K.choose k : ℝ) * p ^ k * (1 - p) ^ (K - k) ≤
          ∑ k ∈ (Finset.range (K + 1)).filter
              (fun k : ℕ => (K : ℝ) / 6 ≤ (k : ℝ) - (K : ℕ) * p),
            (K.choose k : ℝ) * p ^ k * (1 - p) ^ (K - k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      have hp0 : 0 ≤ p := hp.1
      positivity
    have hhoeff := Cslib.sum_filter_le_sub_choose_mul_pow_le K hp.1 hp.2
      (t := (K : ℝ) / 6) (by positivity)
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    have hexp : -2 * ((K : ℝ) / 6) ^ 2 / (K : ℕ) = -(K : ℝ) / 18 := by
      field_simp [hKpos]; ring
    rw [hexp] at hhoeff
    exact le_trans hle1 hhoeff

/-! ### Levin's work-balance oracle spec, cost model, and sequential doubling -/

/-- Query type for Levin's work-balance search over sample space `Y`:
`Sum.inl ()` draws an unconditional sample `y ~ Y`, and `Sum.inr (y, t)` invokes the black-box
distinguisher on `(y, 2⁻ᵗ)`. -/
abbrev LevinQuery (Y : Type) : Type := Unit ⊕ (Y × ℕ)

/-- Oracle specification for Levin's work-balance search. -/
abbrev levinSpec (Y : Type) : OracleSpec (LevinQuery Y) :=
  Sum.elim (fun _ => Y) (fun _ => Bool)

/-- Resource cost of a Levin query: `cY` for sampling `Y`, and `cB * 2^t` for querying the
black box at threshold `2⁻ᵗ` (`O(1 / ε')`). -/
def levinCost (Y : Type) (cY cB : ℕ) : LevinQuery Y → ℕ
  | .inl () => cY
  | .inr (_, t) => cB * 2 ^ t

/-- Oracle semantics combining sampler `μY` and black-box distinguisher `box y t`. -/
def levinOracle {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool) :
    ∀ q : LevinQuery Y, PMF (levinSpec Y q)
  | .inl () => μY
  | .inr (y, t) => box y t

/-- Equation lemmas for `levinCost` and `levinOracle`. -/
theorem levinCost_inl (Y : Type) (cY cB : ℕ) : levinCost Y cY cB (.inl ()) = cY := by rfl
/-- Equation lemma for `levinCost` on `Sum.inr`. -/
theorem levinCost_inr (Y : Type) (cY cB : ℕ) (y : Y) (t : ℕ) :
    levinCost Y cY cB (.inr (y, t)) = cB * 2 ^ t := by rfl
/-- Equation lemma for `levinOracle` on `Sum.inl ()`. -/
theorem levinOracle_inl {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool) :
    levinOracle μY box (.inl ()) = μY := by rfl
/-- Equation lemma for `levinOracle` on `Sum.inr`. -/
theorem levinOracle_inr {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool) (y : Y) (t : ℕ) :
    levinOracle μY box (.inr (y, t)) = box y t := by rfl

/-- Query the `Y`-sampler component of `levinSpec Y`. -/
def queryLevinSample {Y : Type} : ProbOracleComp (levinSpec Y) Y :=
  ProbOracleComp.query (spec := levinSpec Y) (.inl ())

/-- Query the black-box component of `levinSpec Y` on `(y, t)`. -/
def queryLevinBox {Y : Type} (y : Y) (t : ℕ) : ProbOracleComp (levinSpec Y) Bool :=
  ProbOracleComp.query (spec := levinSpec Y) (.inr (y, t))

private theorem isCostBounded_queryLevinSample {Y : Type} (cY cB : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (queryLevinSample (Y := Y)) cY :=
  ProbOracleComp.isCostBounded_query (spec := levinSpec Y) (levinCost Y cY cB) (.inl ())

private theorem isCostBounded_queryLevinBox {Y : Type} (cY cB : ℕ) (y : Y) (t : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (queryLevinBox y t) (cB * 2 ^ t) :=
  ProbOracleComp.isCostBounded_query (spec := levinSpec Y) (levinCost Y cY cB) (.inr (y, t))

private theorem evalOracle_queryLevinSample {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool) :
    evalOracle (levinOracle μY box) queryLevinSample = μY :=
  evalOracle_query (levinOracle μY box) (.inl ())

private theorem evalOracle_queryLevinBox {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (y : Y) (t : ℕ) :
    evalOracle (levinOracle μY box) (queryLevinBox y t) = box y t :=
  evalOracle_query (levinOracle μY box) (.inr (y, t))

private theorem expectedCost_queryLevinSample {Y : Type} (cY cB : ℕ) (μY : PMF Y)
    (box : Y → ℕ → PMF Bool) :
    expectedCost (levinCost Y cY cB) (levinOracle μY box) queryLevinSample = (cY : ENNReal) :=
  expectedCost_query (levinCost Y cY cB) (levinOracle μY box) (.inl ())

private theorem expectedCost_queryLevinBox {Y : Type} (cY cB : ℕ) (μY : PMF Y)
    (box : Y → ℕ → PMF Bool) (y : Y) (t : ℕ) :
    expectedCost (levinCost Y cY cB) (levinOracle μY box) (queryLevinBox y t) =
      ((cB * 2 ^ t : ℕ) : ENNReal) :=
  expectedCost_query (levinCost Y cY cB) (levinOracle μY box) (.inr (y, t))

/-- Invoke the black box `k` times on `(y, t)` and return the number of `true` (accept) answers. -/
def repeatBlackBox {Y : Type} (y : Y) (t : ℕ) :
    ℕ → ProbOracleComp (levinSpec Y) ℕ
  | 0 => pure 0
  | k + 1 => do
    let b ← queryLevinBox y t
    let c ← repeatBlackBox y t k
    pure (if b then c + 1 else c)

private theorem isCostBounded_repeatBlackBox {Y : Type} (cY cB : ℕ) (y : Y) (t k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (repeatBlackBox y t k) (k * (cB * 2 ^ t)) := by
  induction k with
  | zero => exact (OracleComp.IsCostBounded.pure 0 0).mono (by omega)
  | succ k ih =>
    have hq := isCostBounded_queryLevinBox cY cB y t
    have h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
        (repeatBlackBox y t (k + 1)) (cB * 2 ^ t + (k * (cB * 2 ^ t) + 0)) :=
      hq.bind fun b => ih.bind fun c => .pure (if b then c + 1 else c) 0
    exact h.mono (by rw [Nat.succ_mul]; omega)

private theorem evalOracle_repeatBlackBox {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (y : Y) (t k : ℕ) :
    evalOracle (levinOracle μY box) (repeatBlackBox y t k) =
      levinBinom k (box y t true).toReal
        ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩ := by
  induction k with
  | zero =>
    simp [repeatBlackBox, levinBinom, Cslib.Probability.PMF.poissonBinomial_nil]
  | succ k ih =>
    simp only [repeatBlackBox, evalOracle_bind, evalOracle_queryLevinBox, evalOracle_pure]
    rw [levinBinom, List.replicate_succ, Cslib.Probability.PMF.poissonBinomial_cons]
    have hcoin : box y t = Cslib.Probability.PMF.coin
        ⟨(box y t true).toReal,
          ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩⟩ := by
      refine Cslib.Probability.PMF.ext_bool ?_
      simp [Cslib.Probability.PMF.coin_apply, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    conv_lhs => rw [hcoin]
    congr 1; funext b
    rw [ih, levinBinom]
    rfl

private theorem expectedCost_repeatBlackBox {Y : Type} (cY cB : ℕ) (μY : PMF Y)
    (box : Y → ℕ → PMF Bool) (y : Y) (t k : ℕ) :
    expectedCost (levinCost Y cY cB) (levinOracle μY box) (repeatBlackBox y t k) =
      ((k * (cB * 2 ^ t) : ℕ) : ENNReal) := by
  induction k with
  | zero =>
    simp [repeatBlackBox, expectedCost_pure]
  | succ k ih =>
    simp only [repeatBlackBox, expectedCost_bind, expectedCost_queryLevinBox, expectedCost_pure]
    simp only [mul_zero, tsum_zero, add_zero, ih]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    norm_cast
    rw [Nat.succ_mul]
    omega

/-- Sequential doubling filter for a single drawn `y` at dyadic level `t`:
starting at phase `s` with `remPhases` further phases, draws `72 * 2^s` black-box calls;
returns `true` (pass) as soon as strictly more than half accept, and `false` (reject) only if all
phases up through `s + remPhases` flag `y` (`2 * accepts ≤ 72 * 2^s`). -/
def seqDoubling {Y : Type} (y : Y) (t : ℕ) :
    ℕ → ℕ → ProbOracleComp (levinSpec Y) Bool
  | s, 0 => do
    let a ← repeatBlackBox y t (72 * 2 ^ s)
    pure (decide (72 * 2 ^ s < 2 * a))
  | s, remPhases + 1 => do
    let a ← repeatBlackBox y t (72 * 2 ^ s)
    if 2 * a ≤ 72 * 2 ^ s then
      seqDoubling y t (s + 1) remPhases
    else
      pure true

private theorem seqDoubling_false_le {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (y : Y) (t s remPhases : ℕ) (hacc : (2 / 3 : ℝ) ≤ (box y t true).toReal) :
    (evalOracle (levinOracle μY box) (seqDoubling y t s remPhases) false).toReal ≤
      (2 : ℝ)⁻¹ ^ (4 * 2 ^ (s + remPhases)) := by
  set p := (box y t true).toReal
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  induction remPhases generalizing s with
  | zero =>
    simp only [seqDoubling, evalOracle_bind, evalOracle_pure, evalOracle_repeatBlackBox, add_zero]
    have hfalse :
        ((levinBinom (72 * 2 ^ s) p hp).bind fun a =>
          PMF.pure (decide (72 * 2 ^ s < 2 * a))) false =
        (levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 2 * a ≤ 72 * 2 ^ s} := by
      change ((levinBinom (72 * 2 ^ s) p hp).map fun a => decide (72 * 2 ^ s < 2 * a)) false = _
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_lt,
        Set.mem_ofPred_eq]
    rw [hfalse]
    have htail := binom_majority_lower_tail (72 * 2 ^ s) hp hacc
    have hexp : -((72 * 2 ^ s : ℕ) : ℝ) / 18 = -((4 * 2 ^ s : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp] at htail
    exact le_trans htail (exp_neg_le_half_pow (4 * 2 ^ s))
  | succ r ih =>
    simp only [seqDoubling, evalOracle_bind, evalOracle_repeatBlackBox]
    have hle :
        ((levinBinom (72 * 2 ^ s) p hp).bind fun a =>
          evalOracle (levinOracle μY box)
            (if 2 * a ≤ 72 * 2 ^ s then seqDoubling y t (s + 1) r else pure true)) false ≤
        evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) false := by
      rw [PMF.bind_apply]
      calc ∑' a, levinBinom (72 * 2 ^ s) p hp a *
              evalOracle (levinOracle μY box)
                (if 2 * a ≤ 72 * 2 ^ s then seqDoubling y t (s + 1) r else pure true) false
          ≤ ∑' a, levinBinom (72 * 2 ^ s) p hp a *
              evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) false := by
            refine tsum_le_tsum fun a => ?_
            split_ifs
            · exact le_rfl
            · simp
        _ = evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) false := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hto := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
    have hnext := ih (s + 1)
    rw [show s + 1 + r = s + (r + 1) by omega] at hnext
    exact le_trans hto hnext

private theorem seqDoubling_expectedCost_le {Y : Type} (cY cB : ℕ) (μY : PMF Y)
    (box : Y → ℕ → PMF Bool) (y : Y) (t s remPhases : ℕ)
    (hacc : (2 / 3 : ℝ) ≤ (box y t true).toReal) :
    expectedCost (levinCost Y cY cB) (levinOracle μY box) (seqDoubling y t s remPhases) ≤
      ENNReal.ofReal ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ s + 72 * (2 : ℝ)⁻¹ ^ s)) := by
  set p := (box y t true).toReal
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  induction remPhases generalizing s with
  | zero =>
    simp only [seqDoubling, expectedCost_bind, expectedCost_repeatBlackBox, expectedCost_pure,
      mul_zero, tsum_zero, add_zero]
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have hnn : (0 : ℝ) ≤ (cB : ℝ) * 2 ^ t * (72 * (2 : ℝ)⁻¹ ^ s) := by positivity
    linarith
  | succ r ih =>
    simp only [seqDoubling, expectedCost_bind, expectedCost_repeatBlackBox,
      evalOracle_repeatBlackBox]
    have hflag :
        ∑' a, levinBinom (72 * 2 ^ s) p hp a *
            expectedCost (levinCost Y cY cB) (levinOracle μY box)
              (if 2 * a ≤ 72 * 2 ^ s then seqDoubling y t (s + 1) r else pure true) ≤
          (levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 2 * a ≤ 72 * 2 ^ s} *
            ENNReal.ofReal
              ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ (s + 1) + 72 * (2 : ℝ)⁻¹ ^ (s + 1))) := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun a => ?_
      by_cases ha : 2 * a ≤ 72 * 2 ^ s
      · simp only [ha, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq]
        exact mul_le_mul_of_nonneg_left (ih (s + 1)) zero_le
      · simp only [ha, ↓reduceIte, expectedCost_pure, mul_zero, zero_le]
    have htail :
        ((levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 2 * a ≤ 72 * 2 ^ s}) ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (4 * 2 ^ s)) := by
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht := binom_majority_lower_tail (72 * 2 ^ s) hp hacc
      have hexp : -((72 * 2 ^ s : ℕ) : ℝ) / 18 = -((4 * 2 ^ s : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp] at ht
      exact le_trans ht (exp_neg_le_half_pow (4 * 2 ^ s))
    have hstep :
        (levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 2 * a ≤ 72 * 2 ^ s} *
          ENNReal.ofReal
            ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ (s + 1) + 72 * (2 : ℝ)⁻¹ ^ (s + 1))) ≤
        ENNReal.ofReal ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ)⁻¹ ^ s)) := by
      calc _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (4 * 2 ^ s)) *
              ENNReal.ofReal
                ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ (s + 1) + 72 * (2 : ℝ)⁻¹ ^ (s + 1))) :=
            mul_le_mul_of_nonneg_right htail zero_le
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (4 * 2 ^ s)) *
              ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ (s + 1) + 72 * (2 : ℝ)⁻¹ ^ (s + 1)))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ)⁻¹ ^ s)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : ∀ k : ℕ, 2 * k + 2 ≤ 4 * 2 ^ k := fun k => by
              induction k with
              | zero => omega
              | succ m ihm =>
                have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                rw [pow_succ]; linarith
            have hpow : (2 : ℝ)⁻¹ ^ (4 * 2 ^ s) * (2 : ℝ) ^ (s + 2) ≤ (2 : ℝ)⁻¹ ^ s := by
              rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity),
                ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
              calc (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ s
                  = (2 : ℝ) ^ (2 * s + 2) := by rw [← pow_add]; congr 1; omega
                _ ≤ (2 : ℝ) ^ (4 * 2 ^ s) := pow_le_pow_right₀ one_le_two (h4 s)
            have hsum_le : (2 : ℝ) ^ (s + 1) + (2 : ℝ)⁻¹ ^ (s + 1) ≤ (2 : ℝ) ^ (s + 2) := by
              have hle1 : (2 : ℝ)⁻¹ ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) := by
                calc (2 : ℝ)⁻¹ ^ (s + 1) ≤ (1 : ℝ) ^ (s + 1) :=
                      pow_le_pow_left₀ (by norm_num) (by norm_num) _
                  _ ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_left₀ zero_le_one one_le_two _
              rw [pow_succ (2 : ℝ) (s + 1)]
              linarith
            have hcb : (0 : ℝ) ≤ (cB * 2 ^ t : ℝ) := by positivity
            have hinner : (2 : ℝ)⁻¹ ^ (4 * 2 ^ s) *
                (72 * (2 : ℝ) ^ (s + 1) + 72 * (2 : ℝ)⁻¹ ^ (s + 1)) ≤
                72 * (2 : ℝ)⁻¹ ^ s := by
              have : (2 : ℝ)⁻¹ ^ (4 * 2 ^ s) *
                  (72 * ((2 : ℝ) ^ (s + 1) + (2 : ℝ)⁻¹ ^ (s + 1))) ≤
                  72 * ((2 : ℝ)⁻¹ ^ (4 * 2 ^ s) * (2 : ℝ) ^ (s + 2)) := by
                have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (4 * 2 ^ s) := by positivity
                nlinarith
              nlinarith
            nlinarith
    calc ((72 * 2 ^ s * (cB * 2 ^ t) : ℕ) : ENNReal) +
            ∑' a, levinBinom (72 * 2 ^ s) p hp a *
              expectedCost (levinCost Y cY cB) (levinOracle μY box)
                (if 2 * a ≤ 72 * 2 ^ s then seqDoubling y t (s + 1) r else pure true)
        ≤ ENNReal.ofReal ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ s)) +
            ENNReal.ofReal ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ)⁻¹ ^ s)) := by
          refine add_le_add ?_ (le_trans hflag hstep)
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast; linarith
      _ = ENNReal.ofReal ((cB * 2 ^ t : ℝ) * (72 * (2 : ℝ) ^ s + 72 * (2 : ℝ)⁻¹ ^ s)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

private theorem seqDoubling_true_le {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (y : Y) (t s remPhases : ℕ) (hrej : (box y t true).toReal ≤ 1 / 3) :
    (evalOracle (levinOracle μY box) (seqDoubling y t s remPhases) true).toReal ≤
      (2 : ℝ)⁻¹ ^ (s + 3) := by
  set p := (box y t true).toReal
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  have h4s : ∀ k : ℕ, k + 4 ≤ 4 * 2 ^ k := by
    intro k
    induction k with
    | zero => omega
    | succ m ihm => rw [pow_succ]; omega
  induction remPhases generalizing s with
  | zero =>
    simp only [seqDoubling, evalOracle_bind, evalOracle_pure, evalOracle_repeatBlackBox]
    have htrue :
        ((levinBinom (72 * 2 ^ s) p hp).bind fun a =>
          PMF.pure (decide (72 * 2 ^ s < 2 * a))) true ≤
        (levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 72 * 2 ^ s ≤ 2 * a} := by
      change ((levinBinom (72 * 2 ^ s) p hp).map fun a => decide (72 * 2 ^ s < 2 * a)) true ≤ _
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine (levinBinom (72 * 2 ^ s) p hp).toOuterMeasure.mono fun a ha => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at ha
      exact le_of_lt ha
    have hto := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) htrue
    have htail := binom_majority_upper_tail (72 * 2 ^ s) hp hrej
    have hexp : -((72 * 2 ^ s : ℕ) : ℝ) / 18 = -((4 * 2 ^ s : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp] at htail
    have hpow : (2 : ℝ)⁻¹ ^ (4 * 2 ^ s) ≤ (2 : ℝ)⁻¹ ^ (s + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := h4s s; omega)
    exact le_trans hto (le_trans htail (le_trans (exp_neg_le_half_pow _) hpow))
  | succ r ih =>
    simp only [seqDoubling, evalOracle_bind, evalOracle_repeatBlackBox]
    have hsplit :
        ((levinBinom (72 * 2 ^ s) p hp).bind fun a =>
          evalOracle (levinOracle μY box)
            (if 2 * a ≤ 72 * 2 ^ s then seqDoubling y t (s + 1) r else pure true)) true ≤
        (levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 72 * 2 ^ s ≤ 2 * a} +
          evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) true := by
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      have htsum_eq :
          evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) true =
            ∑' a, levinBinom (72 * 2 ^ s) p hp a *
              evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) true := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [htsum_eq, ← tsum_add]
      refine tsum_le_tsum fun a => ?_
      by_cases ha : 2 * a ≤ 72 * 2 ^ s
      · simp only [ha, ↓reduceIte]
        exact le_add_self
      · simp only [ha, ↓reduceIte, evalOracle_pure, PMF.pure_apply_self, mul_one]
        have hge : 72 * 2 ^ s ≤ 2 * a := by omega
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hge, ↓reduceIte]
        exact le_self_add
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        PMF.apply_ne_top _ _⟩) hsplit
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.apply_ne_top _ _)] at hto
    have htail := binom_majority_upper_tail (72 * 2 ^ s) hp hrej
    have hexp : -((72 * 2 ^ s : ℕ) : ℝ) / 18 = -((4 * 2 ^ s : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp] at htail
    have hpow1 : (2 : ℝ)⁻¹ ^ (4 * 2 ^ s) ≤ (2 : ℝ)⁻¹ ^ (s + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (h4s s)
    have h1 : ((levinBinom (72 * 2 ^ s) p hp).toOuterMeasure {a : ℕ | 72 * 2 ^ s ≤ 2 * a}).toReal ≤
        (2 : ℝ)⁻¹ ^ (s + 4) :=
      le_trans htail (le_trans (exp_neg_le_half_pow _) hpow1)
    have h2 : (evalOracle (levinOracle μY box) (seqDoubling y t (s + 1) r) true).toReal ≤
        (2 : ℝ)⁻¹ ^ (s + 4) := by
      simpa [show s + 1 + 3 = s + 4 by omega] using ih (s + 1)
    have hhalf : (2 : ℝ)⁻¹ ^ (s + 4) + (2 : ℝ)⁻¹ ^ (s + 4) = (2 : ℝ)⁻¹ ^ (s + 3) := by
      rw [show s + 4 = (s + 3) + 1 by omega, pow_succ]; ring
    linarith

/-! ### Uncapped and budget-capped Levin work-balance algorithms -/

/-- Run `m` independent samples of `Y`, applying `test y` to each; reject immediately on the first
sample where `test y` returns `false`. -/
def repeatSampleTest {Y : Type} (test : Y → ProbOracleComp (levinSpec Y) Bool) :
    ℕ → ProbOracleComp (levinSpec Y) Bool
  | 0 => pure true
  | m + 1 => do
    let y ← queryLevinSample
    let ok ← test y
    if ok then repeatSampleTest test m else pure false

private theorem isCostBounded_repeatSampleTest {Y : Type} (cY cB : ℕ)
    (test : Y → ProbOracleComp (levinSpec Y) Bool) (B : ℕ)
    (htest : ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB)) (test y) B)
    (m : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (repeatSampleTest test m) (m * (cY + B)) := by
  induction m with
  | zero => exact (OracleComp.IsCostBounded.pure true 0).mono (by omega)
  | succ m ih =>
    have hq := isCostBounded_queryLevinSample (Y := Y) cY cB
    have h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
        (repeatSampleTest test (m + 1)) (cY + (B + m * (cY + B))) :=
      hq.bind fun y => (htest y).bind fun ok => by
        cases ok
        · exact .pure false (m * (cY + B))
        · exact ih
    exact h.mono (by rw [Nat.succ_mul]; omega)

private theorem repeatSampleTest_false_le {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (test : Y → ProbOracleComp (levinSpec Y) Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (htest : ∀ y ∈ μY.support, (evalOracle (levinOracle μY box) (test y) false).toReal ≤ δ)
    (m : ℕ) :
    (evalOracle (levinOracle μY box) (repeatSampleTest test m) false).toReal ≤ (m : ℝ) * δ := by
  induction m with
  | zero =>
    simp [repeatSampleTest]
  | succ m ih =>
    simp only [repeatSampleTest, evalOracle_bind, evalOracle_queryLevinSample]
    have hstep :
        (μY.bind fun y => (evalOracle (levinOracle μY box) (test y)).bind fun ok =>
          evalOracle (levinOracle μY box)
            (if ok = true then repeatSampleTest test m else pure false)) false ≤
        (μY.bind fun y => evalOracle (levinOracle μY box) (test y)) false +
          evalOracle (levinOracle μY box) (repeatSampleTest test m) false := by
      rw [PMF.bind_apply, PMF.bind_apply]
      have htsum_eq :
          evalOracle (levinOracle μY box) (repeatSampleTest test m) false =
            ∑' y, μY y * evalOracle (levinOracle μY box) (repeatSampleTest test m) false := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [htsum_eq, ← tsum_add]
      refine tsum_le_tsum fun y => ?_
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, evalOracle_pure, PMF.pure_apply_self, mul_one]
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hle1 : evalOracle (levinOracle μY box) (test y) true ≤ 1 := PMF.coe_le_one _ _
      calc evalOracle (levinOracle μY box) (test y) true *
              evalOracle (levinOracle μY box) (repeatSampleTest test m) false +
            evalOracle (levinOracle μY box) (test y) false
          ≤ 1 * evalOracle (levinOracle μY box) (repeatSampleTest test m) false +
              evalOracle (levinOracle μY box) (test y) false :=
            add_le_add (mul_le_mul_of_nonneg_right hle1 zero_le) le_rfl
        _ = evalOracle (levinOracle μY box) (test y) false +
              evalOracle (levinOracle μY box) (repeatSampleTest test m) false := by
            rw [one_mul, add_comm]
    have hone :
        ((μY.bind fun y => evalOracle (levinOracle μY box) (test y)) false).toReal ≤ δ := by
      have hle :
          (μY.bind fun y => evalOracle (levinOracle μY box) (test y)) false ≤ ENNReal.ofReal δ := by
        rw [PMF.bind_apply]
        calc ∑' y, μY y * evalOracle (levinOracle μY box) (test y) false
            ≤ ∑' y, μY y * ENNReal.ofReal δ := by
              refine tsum_le_tsum fun y => ?_
              by_cases hy : y ∈ μY.support
              · refine mul_le_mul_of_nonneg_left ?_ zero_le
                rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (htest y hy)
              · have h0 : μY y = 0 := by rwa [PMF.apply_eq_zero_iff]
                simp [h0]
          _ = ENNReal.ofReal δ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal hδ] at hto
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hstep
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
    push_cast
    linarith

private theorem repeatSampleTest_expectedCost_le {Y : Type} (cY cB : ℕ) (μY : PMF Y)
    (box : Y → ℕ → PMF Bool) (test : Y → ProbOracleComp (levinSpec Y) Bool) {E : ENNReal}
    (htest : ∀ y ∈ μY.support, expectedCost (levinCost Y cY cB) (levinOracle μY box) (test y) ≤ E)
    (m : ℕ) :
    expectedCost (levinCost Y cY cB) (levinOracle μY box) (repeatSampleTest test m) ≤
      (m : ENNReal) * ((cY : ENNReal) + E) := by
  induction m with
  | zero =>
    simp [repeatSampleTest, expectedCost_pure]
  | succ m ih =>
    simp only [repeatSampleTest, expectedCost_bind, expectedCost_queryLevinSample,
      evalOracle_queryLevinSample]
    have hbody :
        ∑' y, μY y *
            (expectedCost (levinCost Y cY cB) (levinOracle μY box) (test y) +
              ∑' ok, evalOracle (levinOracle μY box) (test y) ok *
                expectedCost (levinCost Y cY cB) (levinOracle μY box)
                  (if ok = true then repeatSampleTest test m else pure false)) ≤
          E + (m : ENNReal) * ((cY : ENNReal) + E) := by
      have htsum_eq : E + (m : ENNReal) * ((cY : ENNReal) + E) =
          ∑' y, μY y * (E + (m : ENNReal) * ((cY : ENNReal) + E)) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [htsum_eq]
      refine tsum_le_tsum fun y => ?_
      by_cases hy : y ∈ μY.support
      · refine mul_le_mul_of_nonneg_left (add_le_add (htest y hy) ?_) zero_le
        rw [tsum_fintype, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, expectedCost_pure, mul_zero, add_zero]
        calc evalOracle (levinOracle μY box) (test y) true *
                expectedCost (levinCost Y cY cB) (levinOracle μY box) (repeatSampleTest test m)
            ≤ 1 * ((m : ENNReal) * ((cY : ENNReal) + E)) :=
              mul_le_mul' (PMF.coe_le_one _ _) ih
          _ = (m : ENNReal) * ((cY : ENNReal) + E) := one_mul _
      · have h0 : μY y = 0 := by rwa [PMF.apply_eq_zero_iff]
        simp [h0]
    calc (cY : ENNReal) + _
        ≤ (cY : ENNReal) + (E + (m : ENNReal) * ((cY : ENNReal) + E)) :=
          add_le_add le_rfl hbody
      _ = ((m + 1 : ℕ) : ENNReal) * ((cY : ENNReal) + E) := by
          push_cast; ring

private theorem repeatSampleTest_true_eq_pow {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (test : Y → ProbOracleComp (levinSpec Y) Bool) (m : ℕ) :
    (evalOracle (levinOracle μY box) (repeatSampleTest test m) true).toReal =
      (((μY.bind fun y => evalOracle (levinOracle μY box) (test y)) true).toReal) ^ m := by
  induction m with
  | zero =>
    simp [repeatSampleTest]
  | succ m ih =>
    simp only [repeatSampleTest, evalOracle_bind, evalOracle_queryLevinSample]
    have hmul :
        (μY.bind fun y => (evalOracle (levinOracle μY box) (test y)).bind fun ok =>
          evalOracle (levinOracle μY box)
            (if ok = true then repeatSampleTest test m else pure false)) true =
        ((μY.bind fun y => evalOracle (levinOracle μY box) (test y)) true) *
          evalOracle (levinOracle μY box) (repeatSampleTest test m) true := by
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun y => ?_
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, evalOracle_pure, PMF.pure_apply]
      simp [mul_assoc]
    rw [hmul, ENNReal.toReal_mul, ih, pow_succ']

/-- Run `Bool`-valued programs `f 1, ..., f T` sequentially, rejecting on the first `false`. -/
def runLevels {Y : Type} (f : ℕ → ProbOracleComp (levinSpec Y) Bool) :
    ℕ → ProbOracleComp (levinSpec Y) Bool
  | 0 => pure true
  | T + 1 => do
    let ok ← runLevels f T
    if ok then f (T + 1) else pure false

private theorem isCostBounded_runLevels {Y : Type} (cY cB : ℕ)
    (f : ℕ → ProbOracleComp (levinSpec Y) Bool) (B : ℕ → ℕ)
    (hf : ∀ t, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB)) (f t) (B t))
    (T : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (runLevels f T) (∑ t ∈ Finset.Icc 1 T, B t) := by
  induction T with
  | zero =>
    simp only [runLevels, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty]
    exact .pure true 0
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hsplit, Finset.sum_insert hnot, add_comm (B (T + 1))]
    dsimp only [runLevels]
    exact ih.bind fun ok => by
      cases ok
      · exact .pure false (B (T + 1))
      · exact hf (T + 1)

private theorem runLevels_false_le {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (f : ℕ → ProbOracleComp (levinSpec Y) Bool) (δ : ℕ → ℝ)
    (hf : ∀ t, 1 ≤ t → (evalOracle (levinOracle μY box) (f t) false).toReal ≤ δ t)
    (T : ℕ) :
    (evalOracle (levinOracle μY box) (runLevels f T) false).toReal ≤
      ∑ t ∈ Finset.Icc 1 T, δ t := by
  induction T with
  | zero =>
    simp [runLevels]
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hsplit, Finset.sum_insert hnot]
    simp only [runLevels, evalOracle_bind]
    have hle :
        ((evalOracle (levinOracle μY box) (runLevels f T)).bind fun ok =>
          evalOracle (levinOracle μY box) (if ok = true then f (T + 1) else pure false)) false ≤
        evalOracle (levinOracle μY box) (runLevels f T) false +
          evalOracle (levinOracle μY box) (f (T + 1)) false := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, evalOracle_pure, PMF.pure_apply_self, mul_one]
      rw [add_comm]
      exact add_le_add le_rfl
        (le_trans (mul_le_mul_of_nonneg_right (PMF.coe_le_one _ _) zero_le) (one_mul _).le)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
    linarith [hf (T + 1) (by omega)]

private theorem runLevels_expectedCost_le {Y : Type} (cY cB : ℕ) (μY : PMF Y)
    (box : Y → ℕ → PMF Bool) (f : ℕ → ProbOracleComp (levinSpec Y) Bool) (E : ℕ → ENNReal)
    (hf : ∀ t, 1 ≤ t → expectedCost (levinCost Y cY cB) (levinOracle μY box) (f t) ≤ E t)
    (T : ℕ) :
    expectedCost (levinCost Y cY cB) (levinOracle μY box) (runLevels f T) ≤
      ∑ t ∈ Finset.Icc 1 T, E t := by
  induction T with
  | zero =>
    simp [runLevels, expectedCost_pure]
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hsplit, Finset.sum_insert hnot, add_comm (E (T + 1))]
    simp only [runLevels, expectedCost_bind]
    refine add_le_add ih ?_
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, expectedCost_pure, mul_zero, add_zero]
    exact le_trans (mul_le_mul' (PMF.coe_le_one _ _) (hf (T + 1) (by omega))) (one_mul _).le

private theorem runLevels_true_eq_prod {Y : Type} (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (f : ℕ → ProbOracleComp (levinSpec Y) Bool) (T : ℕ) :
    (evalOracle (levinOracle μY box) (runLevels f T) true).toReal =
      ∏ t ∈ Finset.Icc 1 T, (evalOracle (levinOracle μY box) (f t) true).toReal := by
  induction T with
  | zero =>
    simp [runLevels]
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hsplit, Finset.prod_insert hnot]
    simp only [runLevels, evalOracle_bind]
    have hmul :
        ((evalOracle (levinOracle μY box) (runLevels f T)).bind fun ok =>
          evalOracle (levinOracle μY box) (if ok = true then f (T + 1) else pure false)) true =
        evalOracle (levinOracle μY box) (runLevels f T) true *
          evalOracle (levinOracle μY box) (f (T + 1)) true := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, evalOracle_pure, PMF.pure_apply]
      simp
    rw [hmul, ENNReal.toReal_mul, ih, mul_comm]

/-! ### Lemma 4.6 (`lemma:levin`, `main.tex:385-387`) with `O(ε⁻¹ log(1/ε))` worst-case cost -/

/-- Number of dyadic levels `T = max 1 ⌈log₂(2 / ε)⌉`. -/
noncomputable def levinLevelsCount (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.logb 2 (2 / ε)))

/-- Number of samples drawn at dyadic level `t`: `m_t = ⌈8 / (2^t * ε)⌉`. -/
noncomputable def levinSamplesAt (ε : ℝ) (t : ℕ) : ℕ :=
  Nat.ceil (8 / ((2 : ℝ) ^ t * ε))

/-- Total number of outer samples `M = ∑_{t=1}^T m_t`. -/
noncomputable def levinTotalSamples (ε : ℝ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (levinLevelsCount ε), levinSamplesAt ε t

/-- Number of sequential-doubling phases `S` so that `2^(4 * 2^S) ≥ 12 * M + 1`. -/
noncomputable def levinPhaseDepth (ε : ℝ) : ℕ :=
  Nat.clog 2 (Nat.clog 2 (12 * levinTotalSamples ε + 1) + 1)

/-- Worst-case resource budget `B = O((cY + cB) * ε⁻¹ * log(1 / ε))` for `levinProg`. -/
noncomputable def levinBudget (cY cB : ℕ) (ε : ℝ) : ℕ :=
  12 * (∑ t ∈ Finset.Icc 1 (levinLevelsCount ε),
    levinSamplesAt ε t * (cY + 144 * cB * 2 ^ t)) + 1

/-- Uncapped sequential-doubling Levin program. -/
noncomputable def levinUncapped (Y : Type) (ε : ℝ) : ProbOracleComp (levinSpec Y) Bool :=
  runLevels
    (fun t => repeatSampleTest (fun y => seqDoubling y t 0 (levinPhaseDepth ε))
      (levinSamplesAt ε t))
    (levinLevelsCount ε)

/-- Explicit budget-capped Levin work-balance tester (`lemma:levin`, `main.tex:385-387`)
with worst-case cost `levinBudget cY cB ε = O((cY + cB) * ε⁻¹ * log(1 / ε))`. -/
noncomputable def levinProg (Y : Type) (cY cB : ℕ) (ε : ℝ) :
    ProbOracleComp (levinSpec Y) Bool :=
  capCost (levinCost Y cY cB) (levinUncapped Y ε) (levinBudget cY cB ε)

/-- Hard worst-case resource cost bound for `levinProg`. -/
theorem isCostBounded_levinProg (Y : Type) (cY cB : ℕ) (ε : ℝ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (levinProg Y cY cB ε) (levinBudget cY cB ε) :=
  isCostBounded_capCost (levinCost Y cY cB) (levinUncapped Y ε) (levinBudget cY cB ε)

/-- Shared dyadic sum bounds for `levinSamplesAt` when `0 < ε ≤ 1`. -/
private theorem levin_samples_sum_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (levinLevelsCount ε : ℝ) ≤ Real.logb 2 (4 / ε) ∧
      (levinLevelsCount ε : ℝ) ≤ 4 / ε ∧
      (∑ t ∈ Finset.Icc 1 (levinLevelsCount ε), (levinSamplesAt ε t : ℝ)) ≤
        8 / ε + (levinLevelsCount ε : ℝ) ∧
      (∑ t ∈ Finset.Icc 1 (levinLevelsCount ε), (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) ≤
        8 * (levinLevelsCount ε : ℝ) / ε + 8 / ε := by
  set T := levinLevelsCount ε
  have h2ε : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; simpa using h2ε
  have hT_eq : T = Nat.ceil (Real.logb 2 (2 / ε)) :=
    max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne')
  have h4log : Real.logb 2 (4 / ε) = Real.logb 2 (2 / ε) + 1 := by
    rw [show (4 : ℝ) / ε = 2 * (2 / ε) by ring,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
    ring
  have hT_lt : (T : ℝ) < Real.logb 2 (4 / ε) := by
    rw [hT_eq]
    have hceil : (Nat.ceil (Real.logb 2 (2 / ε)) : ℝ) < Real.logb 2 (2 / ε) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have h2T_lt : (2 : ℝ) ^ T < 4 / ε := by
    have hrpow := (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mp hT_lt
    simpa [Real.rpow_natCast] using hrpow
  have hT_le_inv : (T : ℝ) ≤ 4 / ε := by
    have hT2T : (T : ℝ) ≤ (2 : ℝ) ^ T := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := T))
    linarith
  have hsum_m :
      (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) ≤ 8 / ε + (T : ℝ) := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        (levinSamplesAt ε t : ℝ) ≤ 8 / ε * (2 : ℝ)⁻¹ ^ t + 1 := by
      intro t _
      have hceil : (levinSamplesAt ε t : ℝ) < 8 / ((2 : ℝ) ^ t * ε) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have heq : 8 / ((2 : ℝ) ^ t * ε) = 8 / ε * (2 : ℝ)⁻¹ ^ t := by
        rw [inv_pow]; field_simp [ne_of_gt hε0]
      linarith
    calc ∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 T, (8 / ε * (2 : ℝ)⁻¹ ^ t + 1) := Finset.sum_le_sum hterm
      _ = 8 / ε * (∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t) + (T : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [show T + 1 - 1 = T by omega]
      _ ≤ 8 / ε * 1 + (T : ℝ) := by
          have hgeom := geom_half_sum 0 T (Nat.zero_le T)
          have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ T := by positivity
          nlinarith [show (0 : ℝ) ≤ 8 / ε by positivity]
      _ = 8 / ε + (T : ℝ) := by ring
  have hsum_m2 :
      (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) ≤
        8 * (T : ℝ) / ε + 8 / ε := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t ≤ 8 / ε + (2 : ℝ) ^ t := by
      intro t _
      have hceil : (levinSamplesAt ε t : ℝ) < 8 / ((2 : ℝ) ^ t * ε) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul : (8 / ((2 : ℝ) ^ t * ε) + 1) * (2 : ℝ) ^ t = 8 / ε + (2 : ℝ) ^ t := by
        field_simp [ne_of_gt hε0]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
    have hgeom2 : ∑ t ∈ Finset.Icc 1 T, (2 : ℝ) ^ t ≤ 2 * (2 : ℝ) ^ T := by
      clear hterm hsum_m h2T_lt hT_lt hT_eq hT_le_inv
      induction T with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_succ]
        linarith
    calc ∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t
        ≤ ∑ t ∈ Finset.Icc 1 T, (8 / ε + (2 : ℝ) ^ t) := Finset.sum_le_sum hterm
      _ = (T : ℝ) * (8 / ε) + ∑ t ∈ Finset.Icc 1 T, (2 : ℝ) ^ t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
          simp [show T + 1 - 1 = T by omega]
      _ ≤ (T : ℝ) * (8 / ε) + 2 * (2 : ℝ) ^ T := by linarith
      _ ≤ 8 * (T : ℝ) / ε + 8 / ε := by
        have hmul_eq : 8 * (T : ℝ) / ε = (T : ℝ) * (8 / ε) := by ring
        have h24 : 2 * (4 / ε) = 8 / ε := by ring
        linarith
  exact ⟨le_of_lt hT_lt, hT_le_inv, hsum_m, hsum_m2⟩

/-- Shared soundness engine for any dyadic-level Levin tester whose inner per-sample test accepts
with probability at most `1 / 8` whenever `f y > 2⁻ᵗ`. -/
private theorem runLevels_sound_of_inner {Y : Type} [Fintype Y] {ε : ℝ} (hε : 0 < ε)
    (μY : PMF Y) (box : Y → ℕ → PMF Bool) (f : Y → ℝ)
    (inner : Y → ℕ → ProbOracleComp (levinSpec Y) Bool)
    (hf1 : ∀ y, f y ≤ 1)
    (hexp : ε < ∑ y : Y, (μY y).toReal * f y)
    (hinner : ∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 : ℝ)⁻¹ ^ t < f y →
      (evalOracle (levinOracle μY box) (inner y t) true).toReal ≤ 1 / 8) :
    acceptProb (levinOracle μY box)
      (runLevels (fun t => repeatSampleTest (fun y => inner y t) (levinSamplesAt ε t))
        (levinLevelsCount ε)) ≤ 1 / 3 := by
  set T := levinLevelsCount ε
  have hT1 : 1 ≤ T := le_max_left 1 _
  let p : ℕ → ℝ := fun t =>
    ∑ y : Y, (μY y).toReal * if (2 : ℝ)⁻¹ ^ t < f y then 1 else 0
  have hp_nn : ∀ t, 0 ≤ p t := fun t =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  have hμY_sum : ∑ y : Y, (μY y).toReal = 1 := by
    have h1 : ∑ y : Y, μY y = 1 := by
      have hts := PMF.tsum_coe μY
      rwa [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  have hlayer :
      ∑ y : Y, (μY y).toReal * f y ≤
        (2 : ℝ)⁻¹ ^ T + ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * p t := by
    calc ∑ y : Y, (μY y).toReal * f y
        ≤ ∑ y : Y, (μY y).toReal * ((2 : ℝ)⁻¹ ^ T +
            ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * if (2 : ℝ)⁻¹ ^ t < f y then 1 else 0) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (dyadic_layer_cake hT1 (hf1 y)) ENNReal.toReal_nonneg
      _ = (∑ y : Y, (μY y).toReal) * (2 : ℝ)⁻¹ ^ T +
            ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * p t := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [p, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = (2 : ℝ)⁻¹ ^ T + ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * p t := by
          rw [hμY_sum, one_mul]
  have h2T : (2 : ℝ)⁻¹ ^ T ≤ ε / 2 := by
    have hlog : Real.logb 2 (2 / ε) ≤ (T : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow : 2 / ε ≤ (2 : ℝ) ^ T := by
      have := (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mp hlog
      simpa [Real.rpow_natCast] using this
    rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    linarith [show (ε / 2)⁻¹ = 2 / ε by field_simp [ne_of_gt hε]]
  have hsum_mp : (4 : ℝ) < ∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * p t := by
    have hgt : ε / 2 < ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * p t := by linarith
    have hmul : (4 : ℝ) < ∑ t ∈ Finset.Icc 1 T, (8 / ((2 : ℝ) ^ t * ε)) * p t := by
      have hscale : (4 : ℝ) = (8 / ε) * (ε / 2) := by field_simp [ne_of_gt hε]; norm_num
      rw [hscale]
      calc (8 / ε) * (ε / 2)
          < (8 / ε) * ∑ t ∈ Finset.Icc 1 T, (2 : ℝ)⁻¹ ^ t * p t :=
            mul_lt_mul_of_pos_left hgt (by positivity)
        _ = ∑ t ∈ Finset.Icc 1 T, (8 / ((2 : ℝ) ^ t * ε)) * p t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [inv_pow]; field_simp [ne_of_gt hε]
    refine lt_of_lt_of_le hmul (Finset.sum_le_sum fun t _ => ?_)
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hp_nn t)
  have hpass_le : ∀ t ∈ Finset.Icc 1 T,
      (((μY.bind fun y => evalOracle (levinOracle μY box) (inner y t)) true).toReal) ≤
        Real.exp (-(7 / 8 : ℝ) * p t) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hbind_eq :
        ((μY.bind fun y => evalOracle (levinOracle μY box) (inner y t)) true).toReal =
          ∑ y : Y, (μY y).toReal * (evalOracle (levinOracle μY box) (inner y t) true).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun y _ => ENNReal.toReal_mul
    rw [hbind_eq]
    have hle1 :
        ∑ y : Y, (μY y).toReal * (evalOracle (levinOracle μY box) (inner y t) true).toReal ≤
          1 - (7 / 8 : ℝ) * p t := by
      have h1 : (1 : ℝ) - (7 / 8 : ℝ) * p t =
          ∑ y : Y, (μY y).toReal * (1 - (7 / 8 : ℝ) * if (2 : ℝ)⁻¹ ^ t < f y then 1 else 0) := by
        simp only [p, Finset.mul_sum]
        calc (1 : ℝ) - ∑ y : Y, (7 / 8 : ℝ) *
                ((μY y).toReal * if (2 : ℝ)⁻¹ ^ t < f y then 1 else 0)
            = (∑ y : Y, (μY y).toReal) - ∑ y : Y, (7 / 8 : ℝ) *
                ((μY y).toReal * if (2 : ℝ)⁻¹ ^ t < f y then 1 else 0) := by rw [hμY_sum]
          _ = ∑ y : Y, (μY y).toReal *
                (1 - (7 / 8 : ℝ) * if (2 : ℝ)⁻¹ ^ t < f y then 1 else 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ μY.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hgt
        · linarith [hinner y hy t ht1 hgt]
        · simp [Cslib.Probability.PMF.toReal_apply_le_one]
      · have h0 : μY y = 0 := by rwa [PMF.apply_eq_zero_iff]
        simp [h0]
    linarith [Real.add_one_le_exp (-(7 / 8 : ℝ) * p t)]
  rw [acceptProb_eq_toReal, runLevels_true_eq_prod]
  simp_rw [repeatSampleTest_true_eq_pow]
  have hprod_le :
      ∏ t ∈ Finset.Icc 1 T,
          (((μY.bind fun y => evalOracle (levinOracle μY box) (inner y t)) true).toReal) ^
            levinSamplesAt ε t ≤
        Real.exp (-(7 / 8 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * p t) := by
    calc ∏ t ∈ Finset.Icc 1 T,
            (((μY.bind fun y => evalOracle (levinOracle μY box) (inner y t)) true).toReal) ^
              levinSamplesAt ε t
        ≤ ∏ t ∈ Finset.Icc 1 T, (Real.exp (-(7 / 8 : ℝ) * p t)) ^ levinSamplesAt ε t := by
          have hstep : ∀ s : Finset ℕ, (∀ t ∈ s, t ∈ Finset.Icc 1 T) →
              ∏ t ∈ s, (((μY.bind fun y => evalOracle (levinOracle μY box)
                  (inner y t)) true).toReal) ^ levinSamplesAt ε t ≤
                ∏ t ∈ s, (Real.exp (-(7 / 8 : ℝ) * p t)) ^ levinSamplesAt ε t := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ihs =>
              intro hs
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              refine mul_le_mul
                (pow_le_pow_left₀ ENNReal.toReal_nonneg (hpass_le a (hs a (by simp))) _)
                (ihs fun t ht => hs t (Finset.mem_insert_of_mem ht))
                (Finset.prod_nonneg fun _ _ => pow_nonneg ENNReal.toReal_nonneg _)
                (by positivity)
          exact hstep _ fun _ h => h
      _ = ∏ t ∈ Finset.Icc 1 T,
            Real.exp ((levinSamplesAt ε t : ℝ) * (-(7 / 8 : ℝ) * p t)) := by
          refine Finset.prod_congr rfl fun t _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ t ∈ Finset.Icc 1 T,
            (levinSamplesAt ε t : ℝ) * (-(7 / 8 : ℝ) * p t)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(7 / 8 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * p t) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
  refine le_trans hprod_le ?_
  have hexp3 : Real.exp (-(7 / 8 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * p t) ≤
      Real.exp (-(3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-(3 : ℝ)) ≤ (2 : ℝ)⁻¹ ^ 3 := by simpa using exp_neg_le_half_pow 3
  norm_num at h3
  linarith

/-- Explicit `O((cY + cB) * ε⁻¹ * log₂(4 / ε))` upper bound on `levinBudget cY cB ε` for
`0 < ε ≤ 1`. -/
theorem levinBudget_le (cY cB : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (levinBudget cY cB ε : ℝ) ≤
      ((108 * cY + 27648 * cB + 1 : ℕ) : ℝ) * ((1 / ε) * Real.logb 2 (4 / ε)) := by
  set T := levinLevelsCount ε
  obtain ⟨hT_le, _, hsum_m, hsum_m2⟩ := levin_samples_sum_bounds hε0 hε1
  have hlog4_ge2 : (2 : ℝ) ≤ Real.logb 2 (4 / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
    norm_num at this ⊢; linarith
  have hinv_ge1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hprod_ge1 : (1 : ℝ) ≤ (1 / ε) * Real.logb 2 (4 / ε) := by nlinarith
  have hT_le_prod : (T : ℝ) ≤ (1 / ε) * Real.logb 2 (4 / ε) := by nlinarith
  have h1ε_le_prod : 1 / ε ≤ (1 / ε) * Real.logb 2 (4 / ε) := by nlinarith
  have hT1ε_le : (T : ℝ) / ε ≤ (1 / ε) * Real.logb 2 (4 / ε) := by
    rw [show (T : ℝ) / ε = (1 / ε) * (T : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hT_le (by positivity)
  unfold levinBudget
  push_cast
  have hsum_exp :
      (∑ t ∈ Finset.Icc 1 T,
          (levinSamplesAt ε t : ℝ) * ((cY : ℝ) + 144 * (cB : ℝ) * (2 : ℝ) ^ t)) =
        (cY : ℝ) * (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) +
          144 * (cB : ℝ) *
            (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsum_exp]
  have hcY0 : (0 : ℝ) ≤ (cY : ℝ) := Nat.cast_nonneg cY
  have hcB0 : (0 : ℝ) ≤ (cB : ℝ) := Nat.cast_nonneg cB
  have hpartY : (cY : ℝ) * (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) ≤
      (cY : ℝ) * (9 * ((1 / ε) * Real.logb 2 (4 / ε))) := by
    refine mul_le_mul_of_nonneg_left ?_ hcY0
    have : 8 / ε = 8 * (1 / ε) := by ring
    linarith
  have hpartB : 144 * (cB : ℝ) *
      (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) ≤
      144 * (cB : ℝ) * (16 * ((1 / ε) * Real.logb 2 (4 / ε))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 8 * (T : ℝ) / ε = 8 * ((T : ℝ) / ε) := by ring
    have : 8 / ε = 8 * (1 / ε) := by ring
    linarith
  linarith

/-- Completeness of `levinProg`: if the black box accepts with probability `≥ 2/3` on every
`y ∈ supp(Y)` and every dyadic level `t ≥ 1`, then `levinProg` accepts with probability `≥ 2/3`. -/
theorem levinProg_complete {Y : Type} (cY cB : ℕ) {ε : ℝ}
    (μY : PMF Y) (box : Y → ℕ → PMF Bool)
    (hcomp : ∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 / 3 : ℝ) ≤ (box y t true).toReal) :
    (2 / 3 : ℝ) ≤ acceptProb (levinOracle μY box) (levinProg Y cY cB ε) := by
  set T := levinLevelsCount ε
  set M := levinTotalSamples ε
  set S := levinPhaseDepth ε
  have hS_bound : (2 : ℝ)⁻¹ ^ (4 * 2 ^ S) ≤ 1 / (12 * (M : ℝ) + 1) := by
    have hL : Nat.clog 2 (12 * M + 1) + 1 ≤ 2 ^ S := Nat.le_pow_clog one_lt_two _
    have hM2 : 12 * M + 1 ≤ 2 ^ (Nat.clog 2 (12 * M + 1)) := Nat.le_pow_clog one_lt_two _
    have hpow : 12 * M + 1 ≤ 2 ^ (4 * 2 ^ S) := by
      calc 12 * M + 1 ≤ 2 ^ (Nat.clog 2 (12 * M + 1)) := hM2
        _ ≤ 2 ^ (4 * 2 ^ S) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [inv_pow, one_div]
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast hpow
  have huncap_false :
      (evalOracle (levinOracle μY box) (levinUncapped Y ε) false).toReal ≤ 1 / 12 := by
    have hle := runLevels_false_le μY box
      (fun t => repeatSampleTest (fun y => seqDoubling y t 0 S) (levinSamplesAt ε t))
      (fun t => (levinSamplesAt ε t : ℝ) * (1 / (12 * (M : ℝ) + 1)))
      (fun t ht => repeatSampleTest_false_le μY box _ (by positivity)
        (fun y hy => le_trans (by simpa using seqDoubling_false_le μY box y t 0 S (hcomp y hy t ht))
          hS_bound) _)
      T
    rw [← Finset.sum_mul] at hle
    have hMsum : (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) = (M : ℝ) := by
      simp [M, levinTotalSamples, T]
    rw [hMsum] at hle
    have hfrac : (M : ℝ) * (1 / (12 * (M : ℝ) + 1)) ≤ 1 / 12 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans hle hfrac
  have huncap_acc : (11 / 12 : ℝ) ≤ acceptProb (levinOracle μY box) (levinUncapped Y ε) := by
    have hsum := rejectProb_eq_one_sub (levinOracle μY box) (levinUncapped Y ε)
    linarith
  set B₀ : ℕ := ∑ t ∈ Finset.Icc 1 T, levinSamplesAt ε t * (cY + 144 * cB * 2 ^ t)
  have hexp_cost :
      expectedCost (levinCost Y cY cB) (levinOracle μY box) (levinUncapped Y ε) ≤
        ENNReal.ofReal (B₀ : ℝ) := by
    have hle := runLevels_expectedCost_le cY cB μY box
      (fun t => repeatSampleTest (fun y => seqDoubling y t 0 S) (levinSamplesAt ε t))
      (fun t => (levinSamplesAt ε t : ENNReal) *
        ((cY : ENNReal) + ENNReal.ofReal ((cB * 2 ^ t : ℝ) * 144)))
      (fun t ht => repeatSampleTest_expectedCost_le cY cB μY box _
        (fun y hy => by
          have hs := seqDoubling_expectedCost_le cY cB μY box y t 0 S (hcomp y hy t ht)
          rw [show (72 : ℝ) * (2 : ℝ) ^ 0 + 72 * (2 : ℝ)⁻¹ ^ 0 = 144 by norm_num] at hs
          exact hs) _)
      T
    refine le_trans hle ?_
    rw [ENNReal.ofReal_natCast]
    simp only [B₀, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.sum_le_sum fun t _ => ?_
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    have hcast : ((144 * cB * 2 ^ t : ℕ) : ENNReal) =
        ENNReal.ofReal ((cB * 2 ^ t : ℝ) * 144) := by
      rw [show (cB * 2 ^ t : ℝ) * 144 = ((144 * cB * 2 ^ t : ℕ) : ℝ) by push_cast; ring,
        ENNReal.ofReal_natCast]
    rw [← hcast]; push_cast; exact le_rfl
  have hmarkov := acceptProb_sub_capCost_le (levinCost Y cY cB) (levinOracle μY box)
    (levinUncapped Y ε) (rem := levinBudget cY cB ε) (by unfold levinBudget; omega)
    (Nat.cast_nonneg B₀) hexp_cost
  have hloss : (B₀ : ℝ) / (levinBudget cY cB ε : ℝ) ≤ 1 / 12 := by
    have hB_eq : (levinBudget cY cB ε : ℝ) = 12 * (B₀ : ℝ) + 1 := by
      simp only [levinBudget, B₀, T]; push_cast; rfl
    rw [hB_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold levinProg
  linarith

/-- Soundness of `levinProg`: if `f : Y → ℝ` satisfies `f y ≤ 1`, `E_{y ~ Y}[f y] > ε`, and
for every `y ∈ supp(Y)` and `t ≥ 1` with `f y > 2⁻ᵗ` the black box accepts with probability
`≤ 1 / 3`, then `levinProg` accepts with probability `≤ 1 / 3`. -/
theorem levinProg_sound {Y : Type} [Fintype Y] (cY cB : ℕ) {ε : ℝ} (hε : 0 < ε)
    (μY : PMF Y) (box : Y → ℕ → PMF Bool) (f : Y → ℝ)
    (hf1 : ∀ y, f y ≤ 1)
    (hexp : ε < ∑ y : Y, (μY y).toReal * f y)
    (hsound : ∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 : ℝ)⁻¹ ^ t < f y →
      (box y t true).toReal ≤ 1 / 3) :
    acceptProb (levinOracle μY box) (levinProg Y cY cB ε) ≤ 1 / 3 := by
  refine le_trans (capCost_acceptProb_le _ _ _ _) ?_
  refine runLevels_sound_of_inner hε μY box f
    (fun y t => seqDoubling y t 0 (levinPhaseDepth ε)) hf1 hexp fun y hy t ht hgt => ?_
  have hsd := seqDoubling_true_le μY box y t 0 (levinPhaseDepth ε) (hsound y hy t ht hgt)
  norm_num at hsd ⊢
  exact hsd

/-- **Lemma 4.6** (`lemma:levin`, `main.tex:385-387`):
Levin's work-balance method distinguishes `E[X] = 0` from `E[X] > ε` (for `0 ≤ X ≤ 1`) with
probability at least `2 / 3` at worst-case resource cost `O((cY + cB) * ε⁻¹ * log₂(4 / ε))`. -/
theorem levin_work_balance {Y : Type} [Fintype Y] (cY cB : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
        (levinProg Y cY cB ε) (levinBudget cY cB ε) ∧
      (levinBudget cY cB ε : ℝ) ≤
        ((108 * cY + 27648 * cB + 1 : ℕ) : ℝ) * ((1 / ε) * Real.logb 2 (4 / ε)) ∧
      (∀ (μY : PMF Y) (box : Y → ℕ → PMF Bool),
        (∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 / 3 : ℝ) ≤ (box y t true).toReal) →
        (2 / 3 : ℝ) ≤ acceptProb (levinOracle μY box) (levinProg Y cY cB ε)) ∧
      (∀ (μY : PMF Y) (box : Y → ℕ → PMF Bool) (f : Y → ℝ),
        (∀ y, f y ≤ 1) →
        ε < ∑ y : Y, (μY y).toReal * f y →
        (∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 : ℝ)⁻¹ ^ t < f y →
          (box y t true).toReal ≤ 1 / 3) →
        acceptProb (levinOracle μY box) (levinProg Y cY cB ε) ≤ 1 / 3) :=
  ⟨isCostBounded_levinProg Y cY cB ε, levinBudget_le cY cB hε0 hε1,
    fun μY box hc => levinProg_complete cY cB μY box hc,
    fun μY box f hf1 hexp hs => levinProg_sound cY cB hε0 μY box f hf1 hexp hs⟩

/-! ### Appendix Algorithm 1 (`alg:levin`, `main.tex:902-935`) -/

/-- Number of inner black-box repetitions in Appendix Algorithm 1 (`main.tex:920`):
`⌈64 * (log₂(1 / ε) + 2)⌉`. -/
noncomputable def levinAlg1Reps (ε : ℝ) : ℕ :=
  Nat.ceil (64 * (Real.logb 2 (1 / ε) + 2))

/-- Worst-case resource cost of Appendix Algorithm 1 (`alg:levin`, `main.tex:902-935`). -/
noncomputable def levinAlg1Budget (cY cB : ℕ) (ε : ℝ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (levinLevelsCount ε),
    levinSamplesAt ε t * (cY + levinAlg1Reps ε * (cB * 2 ^ t))

/-- Explicit Appendix Algorithm 1 (`alg:levin`, `main.tex:902-935`):
for each dyadic level `t = 1, ..., ⌈log₂(2 / ε)⌉` and `⌈2^(3 - t) / ε⌉` samples `y ~ Y`, runs the
black box `K = ⌈64 * (log₂(1 / ε) + 2)⌉` times and rejects iff strictly more calls reject than
accept (`2 * accepts < K`, i.e., `r < 0`). -/
noncomputable def levinAlg1 (Y : Type) (ε : ℝ) : ProbOracleComp (levinSpec Y) Bool :=
  runLevels
    (fun t => repeatSampleTest
      (fun y => do
        let a ← repeatBlackBox y t (levinAlg1Reps ε)
        pure (decide (levinAlg1Reps ε ≤ 2 * a)))
      (levinSamplesAt ε t))
    (levinLevelsCount ε)

/-- Worst-case cost bound of `levinAlg1`: `O((cY + cB) * ε⁻¹ * log₂(4 / ε)²)`. -/
theorem isCostBounded_levinAlg1 (Y : Type) (cY cB : ℕ) (ε : ℝ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
      (levinAlg1 Y ε) (levinAlg1Budget cY cB ε) := by
  refine isCostBounded_runLevels cY cB _ _ (fun t => ?_) _
  refine isCostBounded_repeatSampleTest cY cB _ _ (fun y => ?_) _
  have h := (isCostBounded_repeatBlackBox cY cB y t (levinAlg1Reps ε)).bind fun a =>
    .pure (decide (levinAlg1Reps ε ≤ 2 * a)) 0
  exact h.mono (by omega)

/-- Explicit `O((cY + cB) * ε⁻¹ * log₂(4 / ε)²)` bound on `levinAlg1Budget cY cB ε` for
`0 < ε ≤ 1`. -/
theorem levinAlg1Budget_le (cY cB : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (levinAlg1Budget cY cB ε : ℝ) ≤
      ((9 * cY + 1040 * cB : ℕ) : ℝ) * ((1 / ε) * Real.logb 2 (4 / ε) ^ 2) := by
  set T := levinLevelsCount ε
  obtain ⟨hT_le, _, hsum_m, hsum_m2⟩ := levin_samples_sum_bounds hε0 hε1
  have hlog4 : Real.logb 2 (4 / ε) = Real.logb 2 (1 / ε) + 2 := by
    rw [show (4 : ℝ) / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; ring
  have hlog4_ge2 : (2 : ℝ) ≤ Real.logb 2 (4 / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
    norm_num at this ⊢; linarith
  have hinv_ge1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hK_le : (levinAlg1Reps ε : ℝ) ≤ 65 * Real.logb 2 (4 / ε) := by
    unfold levinAlg1Reps; rw [← hlog4]
    have := Nat.ceil_lt_add_one (a := 64 * Real.logb 2 (4 / ε)) (by positivity)
    linarith
  have hsumY : (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) ≤
      9 * ((1 / ε) * Real.logb 2 (4 / ε)) := by
    have : 8 / ε = 8 * (1 / ε) := by ring
    nlinarith
  have hsumB : (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) ≤
      16 * ((1 / ε) * Real.logb 2 (4 / ε)) := by
    have h1 : (T : ℝ) / ε ≤ (1 / ε) * Real.logb 2 (4 / ε) := by
      rw [show (T : ℝ) / ε = (1 / ε) * (T : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hT_le (by positivity)
    have : 8 * (T : ℝ) / ε = 8 * ((T : ℝ) / ε) := by ring
    have : 8 / ε = 8 * (1 / ε) := by ring
    nlinarith
  unfold levinAlg1Budget
  push_cast
  have hsplit :
      (∑ t ∈ Finset.Icc 1 T,
          (levinSamplesAt ε t : ℝ) *
            ((cY : ℝ) + (levinAlg1Reps ε : ℝ) * ((cB : ℝ) * (2 : ℝ) ^ t))) =
        (cY : ℝ) * (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) +
          (cB : ℝ) * (levinAlg1Reps ε : ℝ) *
            (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsplit]
  have hcY0 : (0 : ℝ) ≤ (cY : ℝ) := Nat.cast_nonneg cY
  have hcB0 : (0 : ℝ) ≤ (cB : ℝ) := Nat.cast_nonneg cB
  have hinv0 : (0 : ℝ) ≤ 1 / ε := by positivity
  have hlogsq : Real.logb 2 (4 / ε) ≤ Real.logb 2 (4 / ε) ^ 2 := by nlinarith
  have hsq : (1 / ε) * Real.logb 2 (4 / ε) ≤ (1 / ε) * Real.logb 2 (4 / ε) ^ 2 :=
    mul_le_mul_of_nonneg_left hlogsq hinv0
  have h1 : (levinAlg1Reps ε : ℝ) *
      (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ) * (2 : ℝ) ^ t) ≤
      (65 * Real.logb 2 (4 / ε)) * (16 * ((1 / ε) * Real.logb 2 (4 / ε))) :=
    mul_le_mul hK_le hsumB (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  nlinarith

/-- Completeness and soundness of Appendix Algorithm 1 (`alg:levin`, `main.tex:902-935`). -/
theorem levinAlg1_correct {Y : Type} [Fintype Y] (cY cB : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (levinCost Y cY cB))
        (levinAlg1 Y ε) (levinAlg1Budget cY cB ε) ∧
      (levinAlg1Budget cY cB ε : ℝ) ≤
        ((9 * cY + 1040 * cB : ℕ) : ℝ) * ((1 / ε) * Real.logb 2 (4 / ε) ^ 2) ∧
      (∀ (μY : PMF Y) (box : Y → ℕ → PMF Bool),
        (∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 / 3 : ℝ) ≤ (box y t true).toReal) →
        (2 / 3 : ℝ) ≤ acceptProb (levinOracle μY box) (levinAlg1 Y ε)) ∧
      (∀ (μY : PMF Y) (box : Y → ℕ → PMF Bool) (f : Y → ℝ),
        (∀ y, f y ≤ 1) →
        ε < ∑ y : Y, (μY y).toReal * f y →
        (∀ y ∈ μY.support, ∀ t : ℕ, 1 ≤ t → (2 : ℝ)⁻¹ ^ t < f y →
          (box y t true).toReal ≤ 1 / 3) →
        acceptProb (levinOracle μY box) (levinAlg1 Y ε) ≤ 1 / 3) := by
  set T := levinLevelsCount ε
  set K := levinAlg1Reps ε
  have hlog4 : Real.logb 2 (4 / ε) = Real.logb 2 (1 / ε) + 2 := by
    rw [show (4 : ℝ) / ε = 2 ^ (2 : ℕ) * (1 / ε) by ring,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; ring
  have hK_ge : 64 * Real.logb 2 (4 / ε) ≤ (K : ℝ) := by
    rw [hlog4]; exact Nat.le_ceil _
  have hexpK : Real.exp (-(K : ℝ) / 18) ≤ ε / 64 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log (4 / ε) ≤ Real.logb 2 (4 / ε) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      have hpos : 0 ≤ Real.log (4 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
      nlinarith
    have h64 : (64 : ℝ) / ε ≤ (4 / ε) ^ (3 : ℕ) := by
      have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
      have h1sq : (1 : ℝ) ≤ (1 / ε) ^ (2 : ℕ) := by nlinarith
      have h2 : (4 / ε) ^ (3 : ℕ) = (64 / ε) * (1 / ε) ^ (2 : ℕ) := by ring
      rw [h2]; nlinarith [show (0 : ℝ) < 64 / ε by positivity]
    have hlog64 : Real.log (64 / ε) ≤ 3 * Real.log (4 / ε) := by
      calc Real.log (64 / ε) ≤ Real.log ((4 / ε) ^ (3 : ℕ)) :=
            Real.log_le_log (by positivity) h64
        _ = 3 * Real.log (4 / ε) := by rw [Real.log_pow]; norm_num
    calc Real.exp (-(K : ℝ) / 18)
        ≤ Real.exp (-Real.log (64 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (64 / ε)))⁻¹ := Real.exp_neg _
      _ = (64 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε / 64 := by field_simp [ne_of_gt hε0]
  refine ⟨isCostBounded_levinAlg1 Y cY cB ε, levinAlg1Budget_le cY cB hε0 hε1, ?_, ?_⟩
  · intro μY box hcomp
    obtain ⟨_, hT_inv, hsum_m, _⟩ := levin_samples_sum_bounds hε0 hε1
    have hsumM : (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) ≤ 18 / ε := by
      dsimp only [T]
      have h12 : (8 : ℝ) / ε + 4 / ε = 12 / ε := by ring
      have hle18 : (12 : ℝ) / ε ≤ 18 / ε :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hε0)
      linarith
    have hfalse : (evalOracle (levinOracle μY box) (levinAlg1 Y ε) false).toReal ≤ 1 / 3 := by
      have hle := runLevels_false_le μY box
        (fun t => repeatSampleTest
          (fun y => do let a ← repeatBlackBox y t K; pure (decide (K ≤ 2 * a)))
          (levinSamplesAt ε t))
        (fun t => (levinSamplesAt ε t : ℝ) * (ε / 64))
        (fun t ht => repeatSampleTest_false_le μY box
          (fun y => do let a ← repeatBlackBox y t K; pure (decide (K ≤ 2 * a))) (by positivity)
          (fun y hy => by
            simp only [evalOracle_bind, evalOracle_pure, evalOracle_repeatBlackBox]
            set p := (box y t true).toReal
            have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
            have hlt :
                ((levinBinom K p hp).bind fun a => PMF.pure (decide (K ≤ 2 * a))) false ≤
                  (levinBinom K p hp).toOuterMeasure {a : ℕ | 2 * a ≤ K} := by
              change ((levinBinom K p hp).map fun a => decide (K ≤ 2 * a)) false ≤ _
              rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
              refine (levinBinom K p hp).toOuterMeasure.mono fun a ha => ?_
              simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
                not_le] at ha
              exact le_of_lt ha
            have hto := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hlt
            exact le_trans hto (le_trans (binom_majority_lower_tail K hp (hcomp y hy t ht)) hexpK))
          _)
        T
      rw [← Finset.sum_mul] at hle
      have hbound : (∑ t ∈ Finset.Icc 1 T, (levinSamplesAt ε t : ℝ)) * (ε / 64) ≤
          (18 / ε) * (ε / 64) :=
        mul_le_mul_of_nonneg_right hsumM (by positivity)
      have heval : (18 / ε) * (ε / 64) = 18 / 64 := by field_simp [ne_of_gt hε0]
      unfold levinAlg1
      linarith
    have hacc := rejectProb_eq_one_sub (levinOracle μY box) (levinAlg1 Y ε)
    linarith
  · intro μY box f hf1 hexp hsound
    refine runLevels_sound_of_inner hε0 μY box f
      (fun y t => do let a ← repeatBlackBox y t K; pure (decide (K ≤ 2 * a)))
      hf1 hexp fun y hy t ht hgt => ?_
    simp only [evalOracle_bind, evalOracle_pure, evalOracle_repeatBlackBox]
    set q := (box y t true).toReal
    have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
    have htrue :
        ((levinBinom K q hq).bind fun a => PMF.pure (decide (K ≤ 2 * a))) true =
          (levinBinom K q hq).toOuterMeasure {a : ℕ | K ≤ 2 * a} := by
      change ((levinBinom K q hq).map fun a => decide (K ≤ 2 * a)) true = _
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
    rw [htrue]
    have htail := le_trans (binom_majority_upper_tail K hq (hsound y hy t ht hgt)) hexpK
    linarith

end Papers.arxiv_2408_02347
