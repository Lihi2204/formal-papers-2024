module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Rejuvenation States of the Mother-Cell Markov Chain

This module formalizes the one-step mother–daughter transition law, transition probabilities,
expected jump sizes, rejuvenation states, and `(m, α)`-case specialization of the Markov chain `ξ`
governing the biological age of a single mother cell.

## Main declarations

* `Papers.arxiv_2402_07111.binomWeight`: binomial probability weights `g_{kj}(p)`,
  together with nonnegativity, positivity, symmetry, normalization (`sum_binomWeight`), and first
  moment (`sum_mul_binomWeight`).
* `Papers.arxiv_2402_07111.stepJointPMF` and
  `Papers.arxiv_2402_07111.stepKernel`: the genuine joint transition `PMF` on
  `Fin (n + 1) × Fin (n + 2)` and Markov transition `Kernel` on `Fin (n + 1)` with path law
  `Papers.arxiv_2402_07111.motherChainLaw`.
* `Papers.arxiv_2402_07111.divisionInd`,
  `Papers.arxiv_2402_07111.noDivProb`, `Papers.arxiv_2402_07111.divProb`,
  and `Papers.arxiv_2402_07111.transProb`: division indicator `χ_t` and transition
  probabilities `Q_{ij}`, `R_{ij}(p)`, and `p_{ij}`, with decomposition `transProb_eq_add` and
  explicit formulas `prop_MC_le`, `prop_MC_lt`, `prop_MC_absorbing`, and `prop_MC`.
* `Papers.arxiv_2402_07111.expectedNextAge`,
  `Papers.arxiv_2402_07111.expectedJump`, and
  `Papers.arxiv_2402_07111.IsRejuvenationState`: expected next age `h_i`, expected jump
  `d_i`, and rejuvenation-state predicate `d_i < 0`, with `prop_coro_expectedNextAge` and
  `prop_coro_isRejuvenationState_iff`.
* `Papers.arxiv_2402_07111.divProbMA`,
  `Papers.arxiv_2402_07111.noDivProbMA`,
  `Papers.arxiv_2402_07111.divTransProbMA`,
  `Papers.arxiv_2402_07111.transProbMA`,
  `Papers.arxiv_2402_07111.expectedNextAgeMA`,
  `Papers.arxiv_2402_07111.expectedJumpMA`, and
  `Papers.arxiv_2402_07111.IsRejuvenationStateMA`: the `(m, α)`-case specialization and
  explicit transition/jump formulas, together with a concrete intended-domain witness at
  `(n, m, p, α) = (100, 15, 1/2, 2)`.

## Source correspondence

Formalizes `\label{trans}`, and `\label{nel}` of `arXiv:2402.07111`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2402_07111

/-! ### Binomial Probability Weights -/

/-- Binomial probability weights `g_{kj}(p) = (k.choose j) * p ^ j * (1 - p) ^ (k - j)` for
`j ≤ k`, and `0` otherwise. -/
def binomWeight (k j : ℕ) (p : ℝ) : ℝ :=
  if j ≤ k then (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) else 0

lemma binomWeight_def (k j : ℕ) (p : ℝ) :
    binomWeight k j p =
      if j ≤ k then (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) else 0 :=
  rfl

@[simp, grind =]
lemma binomWeight_of_le {k j : ℕ} (h : j ≤ k) (p : ℝ) :
    binomWeight k j p = (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) :=
  ite_eq_left h

@[simp, grind =]
lemma binomWeight_of_gt {k j : ℕ} (h : k < j) (p : ℝ) :
    binomWeight k j p = 0 :=
  ite_eq_right (not_le.mpr h)

/-- Binomial weights are nonnegative for `0 ≤ p ≤ 1`. -/
theorem binomWeight_nonneg {k j : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ binomWeight k j p := by
  by_cases h : j ≤ k
  · rw [binomWeight_of_le h]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    positivity
  · rw [binomWeight_of_gt (not_le.mp h)]

/-- Binomial weights are strictly positive for `j ≤ k` and `0 < p < 1`. -/
theorem binomWeight_pos {k j : ℕ} {p : ℝ} (h : j ≤ k) (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < binomWeight k j p := by
  rw [binomWeight_of_le h]
  have hchoose : (0 : ℝ) < (k.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  positivity

/-- At `p = 0`, `binomWeight k j 0` puts unit mass at `j = 0` and zero elsewhere. -/
@[simp]
theorem binomWeight_zero_prob (k j : ℕ) :
    binomWeight k j 0 = if j = 0 then 1 else 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · rw [ite_eq_right hj0]
    by_cases hle : j ≤ k
    · rw [binomWeight_of_le hle, zero_pow hj0, mul_zero, zero_mul]
    · exact binomWeight_of_gt (not_le.mp hle) 0

/-- At `p = 1`, `binomWeight k j 1` puts unit mass at `j = k` and zero elsewhere. -/
@[simp]
theorem binomWeight_one_prob (k j : ℕ) :
    binomWeight k j 1 = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [ite_eq_right hjk]
    by_cases hle : j ≤ k
    · have hsub : k - j ≠ 0 := by omega
      rw [binomWeight_of_le hle, sub_self, zero_pow hsub, mul_zero]
    · exact binomWeight_of_gt (not_le.mp hle) 1

/-- Complement symmetry of binomial weights: replacing `p` by `1 - p` reflects `j` to `k - j`. -/
theorem binomWeight_symm {k j : ℕ} (h : j ≤ k) (p : ℝ) :
    binomWeight k j (1 - p) = binomWeight k (k - j) p := by
  rw [binomWeight_of_le h, binomWeight_of_le (Nat.sub_le k j)]
  have hsub : k - (k - j) = j := Nat.sub_sub_self h
  rw [hsub, Nat.choose_symm h]
  ring

/-- The binomial weights `binomWeight k j p` sum to `1` over `j ∈ Finset.range (k + 1)`. -/
@[simp]
theorem sum_binomWeight (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomWeight k j p = 1 := by
  have hcongr :
      ∑ j ∈ Finset.range (k + 1), binomWeight k j p =
        ∑ j ∈ Finset.range (k + 1), p ^ j * (1 - p) ^ (k - j) * (k.choose j : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [binomWeight_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  rw [hcongr, ← add_pow p (1 - p) k, add_sub_cancel, one_pow]

/-- The mean of `binomWeight k · p` over `Finset.range (k + 1)` is `k * p`. -/
@[simp]
theorem sum_mul_binomWeight (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) * binomWeight k j p = (k : ℝ) * p := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hstep :
        ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) * binomWeight (k + 1) (j + 1) p =
          ((k + 1 : ℕ) : ℝ) * p * ∑ j ∈ Finset.range (k + 1), binomWeight k j p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [binomWeight_of_le (Nat.succ_le_succ hjk), binomWeight_of_le hjk, Nat.succ_sub_succ_eq_sub]
      have hchoose_nat : (j + 1) * (k + 1).choose (j + 1) = (k + 1) * k.choose j := by
        linarith [Nat.add_one_mul_choose_eq k j]
      have hchoose : ((j + 1 : ℕ) : ℝ) * ((k + 1).choose (j + 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
        exact_mod_cast hchoose_nat
      calc
        ((j + 1 : ℕ) : ℝ) * (((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - j))
            = (((j + 1 : ℕ) : ℝ) * ((k + 1).choose (j + 1) : ℝ)) *
                (p * p ^ j) * (1 - p) ^ (k - j) := by
              rw [pow_succ']
              ring
        _ = (((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ)) * (p * p ^ j) * (1 - p) ^ (k - j) := by
              rw [hchoose]
        _ = ((k + 1 : ℕ) : ℝ) * p * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by ring
    rw [hstep, sum_binomWeight, mul_one]

/-- Summing `binomWeight k j p` over `Finset.range (m + 1)` gives `1` whenever `k ≤ m`. -/
theorem sum_binomWeight_eq_one_of_le {k m : ℕ} (h : k ≤ m) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomWeight k j p = 1 := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))]
  · exact sum_binomWeight k p
  · intro j _ hj
    have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    exact binomWeight_of_gt hkj p

/-- Summing `j * binomWeight k j p` over `Finset.range (m + 1)` gives `k * p` whenever `k ≤ m`. -/
theorem sum_mul_binomWeight_of_le {k m : ℕ} (h : k ≤ m) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) * binomWeight k j p = (k : ℝ) * p := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))]
  · exact sum_mul_binomWeight k p
  · intro j _ hj
    have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    rw [binomWeight_of_gt hkj p, mul_zero]

/-! ### Joint One-Step Transition PMF and Markov Kernel -/

/-- Construct an inflow `PMF ℕ` from a nonnegative real sequence `q : ℕ → ℝ` summing to `1`. -/
noncomputable def inflowPMFOfSeq (q : ℕ → ℝ) (hq_nonneg : ∀ k, 0 ≤ q k)
    (hq_sum : HasSum q 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (q k), by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hq_nonneg hq_sum.summable, hq_sum.tsum_eq,
      ENNReal.ofReal_one]⟩

@[simp]
lemma inflowPMFOfSeq_apply (q : ℕ → ℝ) (hq_nonneg : ∀ k, 0 ≤ q k) (hq_sum : HasSum q 1) (k : ℕ) :
    inflowPMFOfSeq q hq_nonneg hq_sum k = ENNReal.ofReal (q k) :=
  rfl

lemma inflowPMFOfSeq_toReal (q : ℕ → ℝ) (hq_nonneg : ∀ k, 0 ≤ q k) (hq_sum : HasSum q 1) (k : ℕ) :
    (inflowPMFOfSeq q hq_nonneg hq_sum k).toReal = q k := by
  simp [ENNReal.toReal_ofReal (hq_nonneg k)]

private lemma pmf_toReal_nonneg (q : PMF ℕ) (k : ℕ) : 0 ≤ (q k).toReal :=
  ENNReal.toReal_nonneg

private lemma pmf_summable_toReal (q : PMF ℕ) : Summable (fun k ↦ (q k).toReal) :=
  ENNReal.summable_toReal q.tsum_coe_ne_top

@[simp]
private lemma pmf_tsum_toReal (q : PMF ℕ) : (∑' k, (q k).toReal) = 1 := by
  have hof : ENNReal.ofReal (∑' k, (q k).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (pmf_toReal_nonneg q) (pmf_summable_toReal q)]
    simp [ENNReal.ofReal_toReal (q.apply_ne_top _)]
  have hnn : 0 ≤ ∑' k, (q k).toReal := tsum_nonneg (pmf_toReal_nonneg q)
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal hof

private lemma pmf_hasSum_toReal_one (q : PMF ℕ) : HasSum (fun k ↦ (q k).toReal) 1 := by
  rw [← pmf_tsum_toReal q]
  exact ENNReal.hasSum_toReal q.tsum_coe_ne_top

/-- Truncate a natural number `m` at `n` into `Fin (n + 1)`. -/
def capFin (n m : ℕ) : Fin (n + 1) :=
  ⟨min m n, by omega⟩

@[simp]
lemma val_capFin (n m : ℕ) : (capFin n m).1 = min m n :=
  rfl

/-- Truncate a natural number `m` at `n` inside `Fin (n + 2)`. -/
def capDaughterFin (n m : ℕ) : Fin (n + 2) :=
  ⟨min m n, by omega⟩

@[simp]
lemma val_capDaughterFin (n m : ℕ) : (capDaughterFin n m).1 = min m n :=
  rfl

/-- Conditional joint law of `(ξ_{t+1}, η_{t+1})` given current age `i < n` and inflow `τ = k`:
with probability `1 - b (i + k)` emit `((i + k) ∧ n, n + 1)` via `bernoulliMeasure`, and with
probability `b (i + k)` sample `B ~ Bin(i + k, p)` and emit `(B ∧ n, (i + k - B) ∧ n)`. -/
noncomputable def stepGivenInflowPMF (n m : ℕ) (p : I) (b : ℕ → I) :
    PMF (Fin (n + 1) × Fin (n + 2)) :=
  (bernoulliMeasure true false (b m)).toPMF.bind fun div ↦
    if div then
      (binomial m p).toPMF.map fun B ↦ (capFin n B, capDaughterFin n (m - B))
    else
      PMF.pure (capFin n m, Fin.last (n + 1))

/-- Joint one-step transition PMF of `(ξ_{t+1}, η_{t+1})` on `Fin (n + 1) × Fin (n + 2)` given
`ξ_t = i`. State `n` absorbs to `(n, n + 1)`; for `i < n`, inflow `k` is sampled from `q` and
processed via `stepGivenInflowPMF`. -/
noncomputable def stepJointPMF (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    PMF (Fin (n + 1) × Fin (n + 2)) :=
  if i.1 = n then
    PMF.pure (Fin.last n, Fin.last (n + 1))
  else
    q.bind fun k ↦ stepGivenInflowPMF n (i.1 + k) p b

lemma stepJointPMF_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    stepJointPMF n q p b i =
      if i.1 = n then
        PMF.pure (Fin.last n, Fin.last (n + 1))
      else
        q.bind fun k ↦ stepGivenInflowPMF n (i.1 + k) p b :=
  rfl

@[simp]
lemma stepJointPMF_absorbing (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    stepJointPMF n q p b (Fin.last n) = PMF.pure (Fin.last n, Fin.last (n + 1)) := by
  simp [stepJointPMF]

lemma stepJointPMF_of_lt {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i : Fin (n + 1)}
    (hi : i.1 < n) :
    stepJointPMF n q p b i = q.bind fun k ↦ stepGivenInflowPMF n (i.1 + k) p b :=
  ite_eq_right (Nat.ne_of_lt hi)

/-- Genuine Markov transition kernel `ProbabilityTheory.Kernel (Fin (n + 1)) (Fin (n + 1))` of the
mother-cell biological age chain `ξ`, defined as the first marginal of `stepJointPMF`. -/
noncomputable def stepKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    Kernel (Fin (n + 1)) (Fin (n + 1)) :=
  Kernel.ofPMF fun i ↦ (stepJointPMF n q p b i).map Prod.fst

lemma stepKernel_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    stepKernel n q p b = Kernel.ofPMF fun i ↦ (stepJointPMF n q p b i).map Prod.fst :=
  rfl

/-- `stepKernel` is a genuine Markov kernel on `Fin (n + 1)`, so
`TauCeti.Probability.markovChainLaw (Measure.dirac i) (stepKernel n q p b)` is the path law of
`ξ` started at `i`. -/
instance instIsMarkovKernelStepKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    IsMarkovKernel (stepKernel n q p b) := by
  rw [stepKernel_def]
  infer_instance

/-- Path law of the mother-cell Markov chain `ξ` started at `i : Fin (n + 1)`, built via
`TauCeti.Probability.markovChainLaw`. -/
noncomputable def motherChainLaw (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    Measure (ℕ → Fin (n + 1)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac i) (stepKernel n q p b)

lemma motherChainLaw_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    motherChainLaw n q p b i =
      TauCeti.Probability.markovChainLaw (Measure.dirac i) (stepKernel n q p b) :=
  rfl

/-- `motherChainLaw` is a probability measure on path space `ℕ → Fin (n + 1)`. -/
instance instIsProbabilityMeasureMotherChainLaw (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) : IsProbabilityMeasure (motherChainLaw n q p b i) := by
  rw [motherChainLaw_def]
  infer_instance

/-- Cell-division outcome indicator `χ_t = 1_{η_t ≤ n}` for daughter tag `η : Fin (n + 2)`. -/
def divisionInd {n : ℕ} (η : Fin (n + 2)) : ℝ :=
  if η.1 ≤ n then 1 else 0

lemma divisionInd_def {n : ℕ} (η : Fin (n + 2)) :
    divisionInd η = if η.1 ≤ n then 1 else 0 :=
  rfl

@[simp]
lemma divisionInd_of_le {n : ℕ} {η : Fin (n + 2)} (h : η.1 ≤ n) :
    divisionInd η = 1 :=
  ite_eq_left h

@[simp]
lemma divisionInd_last (n : ℕ) : divisionInd (Fin.last (n + 1)) = 0 := by
  simp [divisionInd]

lemma divisionInd_eq_zero_iff {n : ℕ} {η : Fin (n + 2)} :
    divisionInd η = 0 ↔ η = Fin.last (n + 1) := by
  rw [divisionInd_def]
  split_ifs with h
  · simp only [one_ne_zero, false_iff]
    intro hlast
    rw [hlast, Fin.val_last] at h
    omega
  · simp only [true_iff]
    ext
    simp only [Fin.val_last]
    omega

lemma divisionInd_eq_one_iff {n : ℕ} {η : Fin (n + 2)} :
    divisionInd η = 1 ↔ η.1 ≤ n := by
  rw [divisionInd_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- No-division transition probability `Q_{ij} = P(ξ_{t+1} = j, χ_{t+1} = 0 | ξ_t = i)`. -/
noncomputable def noDivProb (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) : ℝ :=
  (stepJointPMF n q p b i).toMeasure.real {(j, Fin.last (n + 1))}

lemma noDivProb_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    noDivProb n q p b i j =
      (stepJointPMF n q p b i).toMeasure.real {(j, Fin.last (n + 1))} :=
  rfl

/-- Division transition probability `R_{ij}(p) = P(ξ_{t+1} = j, χ_{t+1} = 1 | ξ_t = i)`. -/
noncomputable def divProb (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) : ℝ :=
  (stepJointPMF n q p b i).toMeasure.real {x | x.1 = j ∧ x.2.1 ≤ n}

lemma divProb_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    divProb n q p b i j =
      (stepJointPMF n q p b i).toMeasure.real {x | x.1 = j ∧ x.2.1 ≤ n} :=
  rfl

/-- Total one-step transition probability `p_{ij} = P(ξ_{t+1} = j | ξ_t = i)`. -/
noncomputable def transProb (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) : ℝ :=
  (stepJointPMF n q p b i).toMeasure.real {x | x.1 = j}

lemma transProb_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    transProb n q p b i j = (stepJointPMF n q p b i).toMeasure.real {x | x.1 = j} :=
  rfl

/-- `noDivProb` matches the event `{x | x.1 = j ∧ divisionInd x.2 = 0}` under `stepJointPMF`. -/
theorem noDivProb_eq_measureReal_divisionInd_zero (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i j : Fin (n + 1)) :
    noDivProb n q p b i j =
      (stepJointPMF n q p b i).toMeasure.real {x | x.1 = j ∧ divisionInd x.2 = 0} := by
  rw [noDivProb_def]
  congr 2
  ext ⟨x₁, x₂⟩
  simp [divisionInd_eq_zero_iff]

/-- `divProb` matches the event `{x | x.1 = j ∧ divisionInd x.2 = 1}` under `stepJointPMF`. -/
theorem divProb_eq_measureReal_divisionInd_one (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i j : Fin (n + 1)) :
    divProb n q p b i j =
      (stepJointPMF n q p b i).toMeasure.real {x | x.1 = j ∧ divisionInd x.2 = 1} := by
  rw [divProb_def]
  congr 2
  ext ⟨x₁, x₂⟩
  simp [divisionInd_eq_one_iff]

/-- `transProb` equals the singleton transition weight of `stepKernel`. -/
theorem transProb_eq_stepKernel_real (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i j : Fin (n + 1)) :
    transProb n q p b i j = (stepKernel n q p b i).real {j} := by
  rw [transProb_def, stepKernel_def, Kernel.ofPMF_apply, ← PMF.toMeasure_map _ _ measurable_fst,
    map_measureReal_apply measurable_fst (measurableSet_singleton j)]
  rfl

/-- `noDivProb` equals the PMF evaluation
`(stepJointPMF n q p b i (j, Fin.last (n + 1))).toReal`. -/
theorem noDivProb_eq_pmf_toReal (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    noDivProb n q p b i j = (stepJointPMF n q p b i (j, Fin.last (n + 1))).toReal := by
  rw [noDivProb_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- `divProb` equals the sum of `(stepJointPMF n q p b i (j, η)).toReal` over `η : Fin (n + 1)`. -/
theorem divProb_eq_sum_pmf_toReal (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    divProb n q p b i j =
      ∑ η : Fin (n + 1), (stepJointPMF n q p b i (j, η.castSucc)).toReal := by
  rw [divProb_def, measureReal_def]
  have hset : ({x : Fin (n + 1) × Fin (n + 2) | x.1 = j ∧ x.2.1 ≤ n} : Set _) =
      ↑(Finset.univ.image fun η : Fin (n + 1) ↦ (j, η.castSucc)) := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hx₂⟩
      exact ⟨⟨x₂.1, Nat.lt_succ_of_le hx₂⟩, rfl, by ext; simp⟩
    · rintro ⟨η, rfl, rfl⟩
      exact ⟨rfl, by simp [Fin.val_castSucc]; omega⟩
  rw [hset, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun x _ ↦ (stepJointPMF n q p b i).apply_ne_top x, Finset.sum_image]
  intro η₁ _ η₂ _ h
  exact Fin.castSucc_injective (n + 1) (Prod.mk.inj h).2

/-- `transProb` equals the first-marginal PMF evaluation at `j`. -/
theorem transProb_eq_fst_pmf_toReal (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    transProb n q p b i j = ((stepJointPMF n q p b i).map Prod.fst j).toReal := by
  rw [transProb_eq_stepKernel_real, stepKernel_def, Kernel.ofPMF_apply, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]

/-- Decomposition `p_{ij} = Q_{ij} + R_{ij}(p)` of the total one-step transition probability into
its no-division and division components. -/
theorem transProb_eq_add (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    transProb n q p b i j = noDivProb n q p b i j + divProb n q p b i j := by
  rw [transProb_def, noDivProb_def, divProb_def]
  have hunion : ({x : Fin (n + 1) × Fin (n + 2) | x.1 = j} : Set _) =
      {(j, Fin.last (n + 1))} ∪ {x | x.1 = j ∧ x.2.1 ≤ n} := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro rfl
      by_cases h : x₂.1 ≤ n
      · exact Or.inr ⟨rfl, h⟩
      · left
        refine ⟨rfl, ?_⟩
        ext
        simp only [Fin.val_last]
        omega
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
  have hdisj : Disjoint ({(j, Fin.last (n + 1))} : Set (Fin (n + 1) × Fin (n + 2)))
      {x | x.1 = j ∧ x.2.1 ≤ n} := by
    rw [Set.disjoint_singleton_left]
    simp
  rw [hunion, measureReal_union hdisj (Set.toFinite _).measurableSet]

/-! ### Explicit Transition Probability Formulas and Row Sums -/

private lemma bernoulli_true_toPMF_true (c : I) :
    (bernoulliMeasure true false c).toPMF true = ENNReal.ofReal (c : ℝ) := by
  rw [Measure.toPMF_apply,
    bernoulliMeasure_apply_of_mem_of_notMem c (measurableSet_singleton true) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal c.2.1]
  rfl

private lemma bernoulli_true_toPMF_false (c : I) :
    (bernoulliMeasure true false c).toPMF false = ENNReal.ofReal (1 - (c : ℝ)) := by
  rw [Measure.toPMF_apply,
    bernoulliMeasure_apply_of_notMem_of_mem c (measurableSet_singleton false) (by decide) rfl]
  have h1 : 0 ≤ 1 - (c : ℝ) := sub_nonneg.mpr c.2.2
  rw [ENNReal.ofReal_eq_coe_nnreal h1]
  rfl

private lemma binomial_toPMF_apply (m B : ℕ) (p : I) :
    (binomial m p).toPMF B = ENNReal.ofReal (binomWeight m B (p : ℝ)) := by
  rw [Measure.toPMF_apply, binomial_singleton]
  by_cases h : B ≤ m
  · rw [binomWeight_of_le h]
  · rw [binomWeight_of_gt (not_le.mp h), Nat.choose_eq_zero_of_lt (not_le.mp h)]
    simp

private lemma stepGivenInflowPMF_last (n m : ℕ) (p : I) (b : ℕ → I) (j : Fin (n + 1)) :
    stepGivenInflowPMF n m p b (j, Fin.last (n + 1)) =
      if capFin n m = j then ENNReal.ofReal (1 - (b m : ℝ)) else 0 := by
  classical
  rw [stepGivenInflowPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have htrue :
      ((binomial m p).toPMF.map fun B ↦ (capFin n B, capDaughterFin n (m - B)))
        (j, Fin.last (n + 1)) = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun B ↦ ?_
    refine ite_eq_right ?_
    intro heq
    have hval := congrArg (fun x : Fin (n + 2) ↦ x.1) (Prod.mk.inj heq).2
    simp only [Fin.val_last, val_capDaughterFin] at hval
    omega
  rw [ite_eq_left rfl, htrue, mul_zero, zero_add, ite_eq_right Bool.false_ne_true,
    bernoulli_true_toPMF_false, PMF.pure_apply]
  by_cases hcap : capFin n m = j
  · subst hcap
    simp
  · have hne : (j, Fin.last (n + 1)) ≠ (capFin n m, Fin.last (n + 1)) := by
      intro h
      exact hcap (Prod.mk.inj h).1.symm
    rw [ite_eq_right hcap, ite_eq_right hne, mul_zero]

private lemma sum_stepGivenInflowPMF_castSucc (n m : ℕ) (p : I) (b : ℕ → I) (j : Fin (n + 1)) :
    (∑ η : Fin (n + 1), stepGivenInflowPMF n m p b (j, η.castSucc)) =
      ENNReal.ofReal ((b m : ℝ) * ∑ B ∈ Finset.range (m + 1),
        if capFin n B = j then binomWeight m B (p : ℝ) else 0) := by
  classical
  have reach_false (η : Fin (n + 1)) :
      PMF.pure (capFin n m, Fin.last (n + 1)) (j, η.castSucc) = 0 := by
    rw [PMF.pure_apply]
    refine ite_eq_right ?_
    intro heq
    have hval := congrArg (fun x : Fin (n + 2) ↦ x.1) (Prod.mk.inj heq).2
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    have := η.2
    omega
  have hterm (η : Fin (n + 1)) :
      stepGivenInflowPMF n m p b (j, η.castSucc) =
        ENNReal.ofReal (b m : ℝ) *
          ((binomial m p).toPMF.map fun B ↦ (capFin n B, capDaughterFin n (m - B)))
            (j, η.castSucc) := by
    rw [stepGivenInflowPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ite_eq_left rfl,
      ite_eq_right Bool.false_ne_true, reach_false, mul_zero, add_zero, bernoulli_true_toPMF_true]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_η :
      (∑ η : Fin (n + 1),
        ((binomial m p).toPMF.map fun B ↦ (capFin n B, capDaughterFin n (m - B)))
          (j, η.castSucc)) =
      ∑ B ∈ Finset.range (m + 1),
        if capFin n B = j then ENNReal.ofReal (binomWeight m B (p : ℝ)) else 0 := by
    have hmap (η : Fin (n + 1)) :
        ((binomial m p).toPMF.map fun B ↦ (capFin n B, capDaughterFin n (m - B)))
          (j, η.castSucc) =
        ∑ B ∈ Finset.range (m + 1),
          if (j, η.castSucc) = (capFin n B, capDaughterFin n (m - B)) then
            ENNReal.ofReal (binomWeight m B (p : ℝ))
          else 0 := by
      rw [PMF.map_apply]
      refine (tsum_eq_sum (s := Finset.range (m + 1)) ?_).trans ?_
      · intro B hB
        have hgt : m < B := by simp only [Finset.mem_range, not_lt] at hB; omega
        rw [binomial_toPMF_apply, binomWeight_of_gt hgt]
        simp
      · refine Finset.sum_congr rfl fun B _ ↦ ?_
        split_ifs
        · exact binomial_toPMF_apply m B p
        · rfl
    simp_rw [hmap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    let η₀ : Fin (n + 1) := capFin n (m - B)
    have hη₀ : η₀.castSucc = capDaughterFin n (m - B) := by
      ext
      simp [η₀, Fin.val_castSucc]
    rw [Finset.sum_eq_single η₀]
    · rw [hη₀]
      by_cases hcap : capFin n B = j
      · subst hcap
        simp
      · have hne : (j, capDaughterFin n (m - B)) ≠ (capFin n B, capDaughterFin n (m - B)) := by
          intro h
          exact hcap (Prod.mk.inj h).1.symm
        rw [ite_eq_right hne, ite_eq_right hcap]
    · intro η _ hηne
      refine ite_eq_right ?_
      intro heq
      apply hηne
      have hval := congrArg (fun x : Fin (n + 2) ↦ x.1) (Prod.mk.inj heq).2
      ext
      simpa [η₀, Fin.val_castSucc] using hval
    · intro hmem
      exact absurd (Finset.mem_univ η₀) hmem
  rw [hsum_η]
  have hnn (B : ℕ) : 0 ≤ if capFin n B = j then binomWeight m B (p : ℝ) else 0 := by
    split_ifs
    · exact binomWeight_nonneg p.2.1 p.2.2
    · exact le_rfl
  rw [ENNReal.ofReal_mul (b m).2.1, ENNReal.ofReal_sum_of_nonneg fun B _ ↦ hnn B]
  congr 1
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs <;> simp

private lemma summable_q_mul_bounded (q : PMF ℕ) {g : ℕ → ℝ} {C : ℝ}
    (hg_nn : ∀ k, 0 ≤ g k) (hg_le : ∀ k, g k ≤ C) :
    Summable (fun k ↦ (q k).toReal * g k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pmf_toReal_nonneg q k) (hg_nn k))
    (fun k ↦ mul_le_mul_of_nonneg_left (hg_le k) (pmf_toReal_nonneg q k)) ?_
  exact (pmf_summable_toReal q).mul_right C

private lemma summable_q_noDiv_term (n : ℕ) (q : PMF ℕ) (b : ℕ → I) (i j : Fin (n + 1)) :
    Summable fun k ↦ (q k).toReal *
      (if capFin n (i.1 + k) = j then 1 - (b (i.1 + k) : ℝ) else 0) := by
  refine summable_q_mul_bounded (C := 1) q (fun k ↦ ?_) (fun k ↦ ?_)
  · split_ifs
    · exact sub_nonneg.mpr (b (i.1 + k)).2.2
    · exact le_rfl
  · split_ifs
    · linarith [(b (i.1 + k)).2.1]
    · norm_num

private lemma summable_q_div_term (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    Summable fun k ↦ (q k).toReal * ((b (i.1 + k) : ℝ) *
      ∑ B ∈ Finset.range (i.1 + k + 1),
        if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0) := by
  refine summable_q_mul_bounded (C := 1) q (fun k ↦ ?_) (fun k ↦ ?_)
  · refine mul_nonneg (b (i.1 + k)).2.1 (Finset.sum_nonneg fun B _ ↦ ?_)
    split_ifs
    · exact binomWeight_nonneg p.2.1 p.2.2
    · exact le_rfl
  · have hs :
        (∑ B ∈ Finset.range (i.1 + k + 1),
          if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0) ≤ 1 := by
      calc
        _ ≤ ∑ B ∈ Finset.range (i.1 + k + 1), binomWeight (i.1 + k) B (p : ℝ) := by
          refine Finset.sum_le_sum fun B _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact binomWeight_nonneg p.2.1 p.2.2
        _ = 1 := sum_binomWeight (i.1 + k) (p : ℝ)
    have hnn :
        0 ≤ ∑ B ∈ Finset.range (i.1 + k + 1),
          if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0 := by
      refine Finset.sum_nonneg fun B _ ↦ ?_
      split_ifs
      · exact binomWeight_nonneg p.2.1 p.2.2
      · exact le_rfl
    calc
      _ ≤ 1 * 1 := mul_le_mul (b (i.1 + k)).2.2 hs hnn zero_le_one
      _ = 1 := one_mul 1

private lemma noDivProb_of_lt_eq_tsum {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I)
    {i j : Fin (n + 1)} (hi : i.1 < n) :
    noDivProb n q p b i j =
      ∑' k, (q k).toReal *
        (if capFin n (i.1 + k) = j then 1 - (b (i.1 + k) : ℝ) else 0) := by
  classical
  rw [noDivProb_eq_pmf_toReal, stepJointPMF_of_lt q p b hi, PMF.bind_apply]
  simp_rw [stepGivenInflowPMF_last]
  let f : ℕ → ℝ := fun k ↦
    (q k).toReal * (if capFin n (i.1 + k) = j then 1 - (b (i.1 + k) : ℝ) else 0)
  have hf_nn (k : ℕ) : 0 ≤ f k := by
    refine mul_nonneg (pmf_toReal_nonneg q k) ?_
    split_ifs
    · exact sub_nonneg.mpr (b (i.1 + k)).2.2
    · exact le_rfl
  have hf_sum : Summable f := summable_q_noDiv_term n q b i j
  have hterm (k : ℕ) :
      q k * (if capFin n (i.1 + k) = j then ENNReal.ofReal (1 - (b (i.1 + k) : ℝ)) else 0) =
        ENNReal.ofReal (f k) := by
    dsimp [f]
    rw [ENNReal.ofReal_mul (pmf_toReal_nonneg q k), ENNReal.ofReal_toReal (q.apply_ne_top k)]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]
  exact ENNReal.toReal_ofReal (tsum_nonneg hf_nn)

private lemma divProb_of_lt_eq_tsum {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I)
    {i j : Fin (n + 1)} (hi : i.1 < n) :
    divProb n q p b i j =
      ∑' k, (q k).toReal * ((b (i.1 + k) : ℝ) *
        ∑ B ∈ Finset.range (i.1 + k + 1),
          if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0) := by
  classical
  rw [divProb_eq_sum_pmf_toReal]
  have hsum_enn :
      ∑ η : Fin (n + 1), (stepJointPMF n q p b i (j, η.castSucc)).toReal =
        (∑ η : Fin (n + 1), stepJointPMF n q p b i (j, η.castSucc)).toReal :=
    (ENNReal.toReal_sum fun η _ ↦ (stepJointPMF n q p b i).apply_ne_top _).symm
  rw [hsum_enn]
  have hcomm :
      (∑ η : Fin (n + 1), stepJointPMF n q p b i (j, η.castSucc)) =
        ∑' k, q k * ∑ η : Fin (n + 1), stepGivenInflowPMF n (i.1 + k) p b (j, η.castSucc) := by
    simp_rw [stepJointPMF_of_lt q p b hi, PMF.bind_apply]
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    congr 1
    ext k
    rw [Finset.mul_sum]
  rw [hcomm]
  simp_rw [sum_stepGivenInflowPMF_castSucc]
  let g : ℕ → ℝ := fun k ↦ (b (i.1 + k) : ℝ) *
    ∑ B ∈ Finset.range (i.1 + k + 1),
      if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0
  have hg_nn (k : ℕ) : 0 ≤ g k := by
    refine mul_nonneg (b (i.1 + k)).2.1 (Finset.sum_nonneg fun B _ ↦ ?_)
    split_ifs
    · exact binomWeight_nonneg p.2.1 p.2.2
    · exact le_rfl
  have hf_nn (k : ℕ) : 0 ≤ (q k).toReal * g k :=
    mul_nonneg (pmf_toReal_nonneg q k) (hg_nn k)
  have hf_sum : Summable (fun k ↦ (q k).toReal * g k) := summable_q_div_term n q p b i j
  have hterm (k : ℕ) : q k * ENNReal.ofReal (g k) = ENNReal.ofReal ((q k).toReal * g k) := by
    rw [ENNReal.ofReal_mul (pmf_toReal_nonneg q k), ENNReal.ofReal_toReal (q.apply_ne_top k)]
  have htsum : (∑' k, q k * ENNReal.ofReal (g k)) =
      ∑' k, ENNReal.ofReal ((q k).toReal * g k) := tsum_congr hterm
  rw [htsum, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]
  exact ENNReal.toReal_ofReal (tsum_nonneg hf_nn)

private lemma tsum_shift_ge (f : ℕ → ℝ) (i m : ℕ) (him : i ≤ m) :
    (∑' k, if m ≤ k then f k else 0) = ∑' r, if m ≤ i + r then f (i + r) else 0 := by
  let g : ℕ → ℝ := fun k ↦ if m ≤ k then f k else 0
  change (∑' k, g k) = ∑' r, g (i + r)
  by_cases hg : Summable g
  · have hsplit := hg.sum_add_tsum_nat_add i
    have hzero : ∑ k ∈ Finset.range i, g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k < i := Finset.mem_range.mp hk
      exact ite_eq_right (by omega)
    rw [hzero, zero_add] at hsplit
    simpa [Nat.add_comm] using hsplit.symm
  · have hg' : ¬ Summable (fun r ↦ g (r + i)) := by
      rwa [summable_nat_add_iff i]
    have hg'' : ¬ Summable (fun r ↦ g (i + r)) := by
      simpa [Nat.add_comm] using hg'
    rw [tsum_eq_zero_of_not_summable hg, tsum_eq_zero_of_not_summable hg'']

/-- Transition probabilities for aging without hitting senescence (`i ≤ j < n`). -/
theorem prop_MC_le {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i j : Fin (n + 1)}
    (hij : i.1 ≤ j.1) (hjn : j.1 < n) :
    noDivProb n q p b i j = (q (j.1 - i.1)).toReal * (1 - (b j.1 : ℝ)) ∧
      divProb n q p b i j =
        ∑' k, if j.1 ≤ k then
          (q (k - i.1)).toReal * (b k : ℝ) * binomWeight k j.1 (p : ℝ)
        else 0 := by
  have hin : i.1 < n := lt_of_le_of_lt hij hjn
  refine ⟨?_, ?_⟩
  · rw [noDivProb_of_lt_eq_tsum q p b hin, tsum_eq_single (j.1 - i.1)]
    · have hcap : capFin n (i.1 + (j.1 - i.1)) = j := by ext; simp only [val_capFin]; omega
      rw [ite_eq_left hcap, Nat.add_sub_of_le hij]
    · intro k hk
      have hcap : capFin n (i.1 + k) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [val_capFin] at hv; omega
      rw [ite_eq_right hcap, mul_zero]
  · rw [divProb_of_lt_eq_tsum q p b hin, tsum_shift_ge _ i.1 j.1 hij]
    refine tsum_congr fun r ↦ ?_
    have hsum : (∑ B ∈ Finset.range (i.1 + r + 1),
        if capFin n B = j then binomWeight (i.1 + r) B (p : ℝ) else 0) =
        if j.1 ≤ i.1 + r then binomWeight (i.1 + r) j.1 (p : ℝ) else 0 := by
      by_cases hjr : j.1 ≤ i.1 + r
      · rw [ite_eq_left hjr, Finset.sum_eq_single j.1]
        · have hcap : capFin n j.1 = j := by ext; simp [Nat.min_eq_left (le_of_lt hjn)]
          rw [ite_eq_left hcap]
        · intro B _ hBne; refine ite_eq_right fun h ↦ ?_
          have hv := congrArg Fin.val h; simp only [val_capFin] at hv; omega
        · intro hmem; simp only [Finset.mem_range, not_lt] at hmem; omega
      · rw [ite_eq_right hjr]; refine Finset.sum_eq_zero fun B hB ↦ ite_eq_right fun h ↦ ?_
        have hBl := Finset.mem_range.mp hB
        have hv := congrArg Fin.val h; simp only [val_capFin] at hv; omega
    rw [hsum, Nat.add_sub_cancel_left]; split_ifs <;> ring

/-- Transition probabilities for rejuvenation steps (`0 ≤ j < i < n`). -/
theorem prop_MC_lt {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i j : Fin (n + 1)}
    (hji : j.1 < i.1) (hin : i.1 < n) :
    noDivProb n q p b i j = 0 ∧
      divProb n q p b i j =
        ∑' k, if i.1 ≤ k then
          (q (k - i.1)).toReal * (b k : ℝ) * binomWeight k j.1 (p : ℝ)
        else 0 := by
  have hjn : j.1 < n := lt_trans hji hin
  refine ⟨?_, ?_⟩
  · rw [noDivProb_of_lt_eq_tsum q p b hin]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    have hcap : capFin n (i.1 + k) ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [val_capFin] at hv; omega
    rw [ite_eq_right hcap, mul_zero]
  · rw [divProb_of_lt_eq_tsum q p b hin, tsum_shift_ge _ i.1 i.1 le_rfl]
    refine tsum_congr fun r ↦ ?_
    have hsum : (∑ B ∈ Finset.range (i.1 + r + 1),
        if capFin n B = j then binomWeight (i.1 + r) B (p : ℝ) else 0) =
        binomWeight (i.1 + r) j.1 (p : ℝ) := by
      rw [Finset.sum_eq_single j.1]
      · have hcap : capFin n j.1 = j := by ext; simp [Nat.min_eq_left (le_of_lt hjn)]
        rw [ite_eq_left hcap]
      · intro B _ hBne; refine ite_eq_right fun h ↦ ?_
        have hv := congrArg Fin.val h; simp only [val_capFin] at hv; omega
      · intro hmem; simp only [Finset.mem_range, not_lt] at hmem; omega
    rw [hsum, ite_eq_left (Nat.le_add_right i.1 r), Nat.add_sub_cancel_left]; ring

/-- Transition probabilities into the senescent state (`0 ≤ i < n` and `j = n`). -/
theorem prop_MC_absorbing {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i j : Fin (n + 1)}
    (hin : i.1 < n) (hjn : j.1 = n) :
    noDivProb n q p b i j =
      (∑' k, if n ≤ k then (q (k - i.1)).toReal * (1 - (b k : ℝ)) else 0) ∧
    divProb n q p b i j =
      ∑' k, if n ≤ k then
        (q (k - i.1)).toReal * (b k : ℝ) * ∑ m ∈ Finset.Icc n k, binomWeight k m (p : ℝ)
      else 0 := by
  refine ⟨?_, ?_⟩
  · rw [noDivProb_of_lt_eq_tsum q p b hin, tsum_shift_ge _ i.1 n (le_of_lt hin)]
    refine tsum_congr fun r ↦ ?_
    rw [Nat.add_sub_cancel_left]
    by_cases hnr : n ≤ i.1 + r
    · have hcap : capFin n (i.1 + r) = j := by ext; simp [hjn, Nat.min_eq_right hnr]
      rw [ite_eq_left hcap, ite_eq_left hnr]
    · have hcap : capFin n (i.1 + r) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [val_capFin, hjn] at hv; omega
      rw [ite_eq_right hcap, ite_eq_right hnr, mul_zero]
  · rw [divProb_of_lt_eq_tsum q p b hin, tsum_shift_ge _ i.1 n (le_of_lt hin)]
    refine tsum_congr fun r ↦ ?_
    rw [Nat.add_sub_cancel_left]
    by_cases hnr : n ≤ i.1 + r
    · rw [ite_eq_left hnr]
      have hsum : (∑ B ∈ Finset.range (i.1 + r + 1),
          if capFin n B = j then binomWeight (i.1 + r) B (p : ℝ) else 0) =
          ∑ m ∈ Finset.Icc n (i.1 + r), binomWeight (i.1 + r) m (p : ℝ) := by
        rw [← Finset.sum_filter]; congr 1; ext B
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        exact ⟨fun ⟨_, hc⟩ ↦ by have hv := congrArg Fin.val hc; simp [hjn] at hv; omega,
          fun ⟨hnB, hBr⟩ ↦ ⟨by omega, by ext; simp [hjn, Nat.min_eq_right hnB]⟩⟩
      rw [hsum]; ring
    · rw [ite_eq_right hnr]
      have hsum : (∑ B ∈ Finset.range (i.1 + r + 1),
          if capFin n B = j then binomWeight (i.1 + r) B (p : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun B hB ↦ ite_eq_right fun h ↦ by
          have hBr := Finset.mem_range.mp hB
          have hv := congrArg Fin.val h; simp only [val_capFin, hjn] at hv; omega
      rw [hsum, mul_zero, mul_zero]

/-- Complete characterization of `noDivProb` and `divProb` across all target states `j` from any
non-senescent state `i < n` (`i ≤ j < n`, `j < i < n`, and `j = n`). -/
theorem prop_MC {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i : Fin (n + 1)} (hin : i.1 < n) :
    (∀ j : Fin (n + 1), i.1 ≤ j.1 → j.1 < n →
      noDivProb n q p b i j = (q (j.1 - i.1)).toReal * (1 - (b j.1 : ℝ)) ∧
        divProb n q p b i j =
          ∑' k, if j.1 ≤ k then
            (q (k - i.1)).toReal * (b k : ℝ) * binomWeight k j.1 (p : ℝ)
          else 0) ∧
    (∀ j : Fin (n + 1), j.1 < i.1 →
      noDivProb n q p b i j = 0 ∧
        divProb n q p b i j =
          ∑' k, if i.1 ≤ k then
            (q (k - i.1)).toReal * (b k : ℝ) * binomWeight k j.1 (p : ℝ)
          else 0) ∧
    (noDivProb n q p b i (Fin.last n) =
        (∑' k, if n ≤ k then (q (k - i.1)).toReal * (1 - (b k : ℝ)) else 0) ∧
      divProb n q p b i (Fin.last n) =
        ∑' k, if n ≤ k then
          (q (k - i.1)).toReal * (b k : ℝ) * ∑ m ∈ Finset.Icc n k, binomWeight k m (p : ℝ)
        else 0) :=
  ⟨fun _ hij hjn ↦ prop_MC_le q p b hij hjn,
   fun _ hji ↦ prop_MC_lt q p b hji hin,
   prop_MC_absorbing q p b hin (Fin.val_last n)⟩

/-- At the absorbing state `Fin.last n`, `noDivProb` is `1` at `Fin.last n` and `0` elsewhere. -/
@[simp]
theorem noDivProb_absorbing_row (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (j : Fin (n + 1)) :
    noDivProb n q p b (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  rw [noDivProb_eq_pmf_toReal, stepJointPMF_absorbing, PMF.pure_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    simp
  · have hne : (j, Fin.last (n + 1)) ≠ (Fin.last n, Fin.last (n + 1)) := by
      intro h
      exact hj (Prod.mk.inj h).1
    rw [ite_eq_right hj, ite_eq_right hne, ENNReal.toReal_zero]

@[simp]
theorem divProb_absorbing_row (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (j : Fin (n + 1)) :
    divProb n q p b (Fin.last n) j = 0 := by
  rw [divProb_eq_sum_pmf_toReal, stepJointPMF_absorbing]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  rw [PMF.pure_apply]
  have hne : (j, η.castSucc) ≠ (Fin.last n, Fin.last (n + 1)) := by
    intro h
    have hval := congrArg (fun x : Fin (n + 2) ↦ x.1) (Prod.mk.inj h).2
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    have := η.2
    omega
  rw [ite_eq_right hne, ENNReal.toReal_zero]

@[simp]
theorem transProb_absorbing_row (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (j : Fin (n + 1)) :
    transProb n q p b (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  rw [transProb_eq_add, noDivProb_absorbing_row, divProb_absorbing_row, add_zero]

/-- Row sum of `noDivProb` for `i < n`: `∑ j, Q_{ij} = 1 - ∑' k, q_k b_{i+k}`. -/
theorem sum_noDivProb_of_lt {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i : Fin (n + 1)}
    (hin : i.1 < n) :
    (∑ j : Fin (n + 1), noDivProb n q p b i j) =
      1 - ∑' k, (q k).toReal * (b (i.1 + k) : ℝ) := by
  classical
  simp_rw [noDivProb_of_lt_eq_tsum q p b hin]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_q_noDiv_term n q b i j]
  have hinner (k : ℕ) :
      (∑ j : Fin (n + 1), (q k).toReal *
        (if capFin n (i.1 + k) = j then 1 - (b (i.1 + k) : ℝ) else 0)) =
      (q k).toReal - (q k).toReal * (b (i.1 + k) : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_eq_single (capFin n (i.1 + k))]
    · rw [ite_eq_left rfl]
      ring
    · intro j _ hjne
      exact ite_eq_right hjne.symm
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  have hqb : Summable (fun k ↦ (q k).toReal * (b (i.1 + k) : ℝ)) :=
    summable_q_mul_bounded q (fun k ↦ (b _).2.1) (fun k ↦ (b _).2.2)
  rw [(pmf_summable_toReal q).tsum_sub hqb, pmf_tsum_toReal]

/-- Row sum of `divProb` for `i < n`: `∑ j, R_{ij}(p) = ∑' k, q_k b_{i+k}`. -/
theorem sum_divProb_of_lt {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I) {i : Fin (n + 1)}
    (hin : i.1 < n) :
    (∑ j : Fin (n + 1), divProb n q p b i j) =
      ∑' k, (q k).toReal * (b (i.1 + k) : ℝ) := by
  classical
  simp_rw [divProb_of_lt_eq_tsum q p b hin]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_q_div_term n q p b i j]
  refine tsum_congr fun k ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hBsum :
      (∑ B ∈ Finset.range (i.1 + k + 1), ∑ j : Fin (n + 1),
        if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0) = 1 := by
    have hsingle (B : ℕ) :
        (∑ j : Fin (n + 1), if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0) =
          binomWeight (i.1 + k) B (p : ℝ) := by
      rw [Finset.sum_eq_single (capFin n B)]
      · exact ite_eq_left rfl
      · intro j _ hjne
        exact ite_eq_right hjne.symm
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsingle]
    exact sum_binomWeight (i.1 + k) (p : ℝ)
  rw [hBsum, mul_one]

/-- Row sum of `transProb` is `1` for every state `i : Fin (n + 1)`. -/
@[simp]
theorem sum_transProb (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), transProb n q p b i j) = 1 := by
  simp_rw [transProb_eq_fst_pmf_toReal]
  exact PMF.sum_toReal_eq_one ((stepJointPMF n q p b i).map Prod.fst)

/-! ### Expected Next Age, Expected Jump Size, and Rejuvenation States -/

/-- Expected biological age `h_i = ∑_{j=0}^n j p_{ij}` after one transition from state `i`. -/
noncomputable def expectedNextAge (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), (j.1 : ℝ) * transProb n q p b i j

lemma expectedNextAge_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    expectedNextAge n q p b i = ∑ j : Fin (n + 1), (j.1 : ℝ) * transProb n q p b i j :=
  rfl

/-- Expected jump size `d_i = h_i - i` from state `i`. -/
noncomputable def expectedJump (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) : ℝ :=
  expectedNextAge n q p b i - (i.1 : ℝ)

lemma expectedJump_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    expectedJump n q p b i = expectedNextAge n q p b i - (i.1 : ℝ) :=
  rfl

/-- State `i` is a rejuvenation state of `ξ` if its expected jump size `d_i` is strictly
negative (`d_i < 0`). -/
def IsRejuvenationState (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) : Prop :=
  expectedJump n q p b i < 0

lemma isRejuvenationState_iff (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    IsRejuvenationState n q p b i ↔ expectedJump n q p b i < 0 :=
  Iff.rfl

/-- `expectedNextAge` equals the integral of the age coordinate under `stepKernel n q p b i`. -/
theorem expectedNextAge_eq_integral_stepKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) :
    expectedNextAge n q p b i = ∫ j, (j.1 : ℝ) ∂(stepKernel n q p b i) := by
  rw [expectedNextAge_def, stepKernel_def, Kernel.ofPMF_apply, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transProb_eq_fst_pmf_toReal, smul_eq_mul, mul_comm]

/-- Transition probabilities are nonnegative. -/
theorem transProb_nonneg (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin (n + 1)) :
    0 ≤ transProb n q p b i j := by
  rw [transProb_def]
  exact measureReal_nonneg

/-- At the senescent absorbing state `Fin.last n`, `expectedNextAge` is `n`. -/
@[simp]
theorem expectedNextAge_absorbing (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    expectedNextAge n q p b (Fin.last n) = (n : ℝ) := by
  rw [expectedNextAge_def]
  simp_rw [transProb_absorbing_row]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- At the senescent absorbing state `Fin.last n`, the expected jump size `d_n` is `0`. -/
@[simp]
theorem expectedJump_absorbing (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    expectedJump n q p b (Fin.last n) = 0 := by
  simp [expectedJump_def]

/-- At state `0`, the expected jump size `d_0` is nonnegative (`0 ≤ d_0`). -/
theorem expectedJump_zero_nonneg (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    0 ≤ expectedJump n q p b 0 := by
  rw [expectedJump_def, Fin.val_zero, Nat.cast_zero, sub_zero, expectedNextAge_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j.1) (transProb_nonneg n q p b 0 j)

/-- State `0` is never a rejuvenation state. -/
theorem not_isRejuvenationState_zero (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    ¬ IsRejuvenationState n q p b 0 :=
  not_lt.mpr (expectedJump_zero_nonneg n q p b)

/-- The absorbing state `Fin.last n` is never a rejuvenation state. -/
theorem not_isRejuvenationState_absorbing (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    ¬ IsRejuvenationState n q p b (Fin.last n) := by
  rw [isRejuvenationState_iff, expectedJump_absorbing]
  exact lt_irrefl 0

private lemma summable_q_mul_inflow_b (n : ℕ) (q : PMF ℕ) (b : ℕ → I)
    (hb : ∀ k ≥ n, (b k : ℝ) = 0) (i : Fin (n + 1)) :
    Summable fun k ↦ (q k).toReal * (((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
  refine summable_q_mul_bounded (C := (n : ℝ)) q
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (b (i.1 + k)).2.1) (fun k ↦ ?_)
  by_cases hnk : n ≤ i.1 + k
  · rw [hb (i.1 + k) hnk, mul_zero]; exact Nat.cast_nonneg n
  · calc ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ) ≤ ((i.1 + k : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (b (i.1 + k)).2.2 (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) := by rw [mul_one]; exact_mod_cast le_of_lt (not_le.mp hnk)

/-- Assuming `b_k = 0` for all `k ≥ n`, the expected next age from `i < n` equals
`E[(i + τ) ∧ n - (1 - p)(i + τ) b_{i + τ}]`. -/
theorem prop_coro_expectedNextAge {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I)
    (hb : ∀ k ≥ n, (b k : ℝ) = 0) {i : Fin (n + 1)} (hin : i.1 < n) :
    expectedNextAge n q p b i =
      ∑' k, (q k).toReal *
        (((min (i.1 + k) n : ℕ) : ℝ) -
          (1 - (p : ℝ)) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
  classical
  rw [expectedNextAge_def]; simp_rw [transProb_eq_add, mul_add]; rw [Finset.sum_add_distrib]
  have hQ_sum : (∑ j : Fin (n + 1), (j.1 : ℝ) * noDivProb n q p b i j) =
      ∑' k, (q k).toReal *
        (((min (i.1 + k) n : ℕ) : ℝ) - ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
    simp_rw [noDivProb_of_lt_eq_tsum q p b hin, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ ↦ (summable_q_noDiv_term n q b i j).mul_left (j.1 : ℝ)]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.sum_eq_single (capFin n (i.1 + k))]
    · rw [ite_eq_left rfl, val_capFin]
      by_cases hnk : n ≤ i.1 + k
      · rw [hb (i.1 + k) hnk, sub_zero, mul_zero, sub_zero, mul_one]; ring
      · rw [Nat.min_eq_left (le_of_lt (not_le.mp hnk))]; ring
    · intro j _ hjne; rw [ite_eq_right hjne.symm, mul_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR_sum : (∑ j : Fin (n + 1), (j.1 : ℝ) * divProb n q p b i j) =
      ∑' k, (q k).toReal * ((p : ℝ) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
    simp_rw [divProb_of_lt_eq_tsum q p b hin, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ ↦ (summable_q_div_term n q p b i j).mul_left (j.1 : ℝ)]
    refine tsum_congr fun k ↦ ?_
    by_cases hnk : n ≤ i.1 + k
    · rw [hb (i.1 + k) hnk]; simp
    · have hlt : i.1 + k < n := not_le.mp hnk
      have hcomm : (∑ j : Fin (n + 1), (j.1 : ℝ) * ((q k).toReal * ((b (i.1 + k) : ℝ) *
          ∑ B ∈ Finset.range (i.1 + k + 1),
            if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0))) =
          (q k).toReal * (b (i.1 + k) : ℝ) * ∑ B ∈ Finset.range (i.1 + k + 1),
            ∑ j : Fin (n + 1),
              (j.1 : ℝ) * (if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]
      have hsingle : ∀ B ∈ Finset.range (i.1 + k + 1),
          (∑ j : Fin (n + 1),
            (j.1 : ℝ) * (if capFin n B = j then binomWeight (i.1 + k) B (p : ℝ) else 0)) =
          (B : ℝ) * binomWeight (i.1 + k) B (p : ℝ) := fun B hB ↦ by
        have hBn : B ≤ n := by have := Finset.mem_range.mp hB; omega
        rw [Finset.sum_eq_single (capFin n B)]
        · rw [ite_eq_left rfl, val_capFin, Nat.min_eq_left hBn]
        · intro j _ hjne; rw [ite_eq_right hjne.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [Finset.sum_congr rfl hsingle, sum_mul_binomWeight]; ring
  rw [hQ_sum, hR_sum]
  have hsQ : Summable fun k ↦ (q k).toReal *
      (((min (i.1 + k) n : ℕ) : ℝ) - ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
    have h1 : Summable fun k ↦ (q k).toReal * ((min (i.1 + k) n : ℕ) : ℝ) :=
      summable_q_mul_bounded (C := (n : ℝ)) q (fun _ ↦ Nat.cast_nonneg _)
        (fun k ↦ by exact_mod_cast Nat.min_le_right (i.1 + k) n)
    simpa [mul_sub] using h1.sub (summable_q_mul_inflow_b n q b hb i)
  have hsR : Summable fun k ↦
      (q k).toReal * ((p : ℝ) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) :=
    ((summable_q_mul_inflow_b n q b hb i).mul_left (p : ℝ)).congr fun _ ↦ by ring
  rw [← hsQ.tsum_add hsR]; exact tsum_congr fun _ ↦ by ring

/-- Assuming `b_k = 0` for all `k ≥ n`, a state `i < n` is a rejuvenation state if and only if
`E[τ ∧ (n - i)] < (1 - p) E[(i + τ) b_{i + τ}]`. -/
theorem prop_coro_isRejuvenationState_iff {n : ℕ} (q : PMF ℕ) (p : I) (b : ℕ → I)
    (hb : ∀ k ≥ n, (b k : ℝ) = 0) {i : Fin (n + 1)} (hin : i.1 < n) :
    IsRejuvenationState n q p b i ↔
      (∑' k, (q k).toReal * ((min k (n - i.1) : ℕ) : ℝ)) <
        (1 - (p : ℝ)) * ∑' k, (q k).toReal * (((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
  rw [isRejuvenationState_iff, expectedJump_def, prop_coro_expectedNextAge q p b hb hin]
  have hs_min_ik : Summable fun k ↦ (q k).toReal * ((min (i.1 + k) n : ℕ) : ℝ) :=
    summable_q_mul_bounded (C := (n : ℝ)) q (fun _ ↦ Nat.cast_nonneg _)
      (fun k ↦ by exact_mod_cast Nat.min_le_right (i.1 + k) n)
  have hs_rhs : Summable fun k ↦
      (q k).toReal * ((1 - (p : ℝ)) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) :=
    ((summable_q_mul_inflow_b n q b hb i).mul_left (1 - (p : ℝ))).congr fun _ ↦ by ring
  have hsplit : (∑' k, (q k).toReal * (((min (i.1 + k) n : ℕ) : ℝ) -
      (1 - (p : ℝ)) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ))) =
      (∑' k, (q k).toReal * ((min (i.1 + k) n : ℕ) : ℝ)) -
        (1 - (p : ℝ)) * ∑' k, (q k).toReal * (((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := by
    have hcongr : (∑' k, ((q k).toReal * ((min (i.1 + k) n : ℕ) : ℝ) -
        (q k).toReal * ((1 - (p : ℝ)) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)))) =
        ∑' k, (q k).toReal * (((min (i.1 + k) n : ℕ) : ℝ) -
          (1 - (p : ℝ)) * ((i.1 + k : ℕ) : ℝ) * (b (i.1 + k) : ℝ)) := tsum_congr fun _ ↦ by ring
    rw [← hcongr, hs_min_ik.tsum_sub hs_rhs, ← tsum_mul_left]
    exact congrArg _ (tsum_congr fun _ ↦ by ring)
  have hmin_id : (∑' k, (q k).toReal * ((min (i.1 + k) n : ℕ) : ℝ)) - (i.1 : ℝ) =
      ∑' k, (q k).toReal * ((min k (n - i.1) : ℕ) : ℝ) := by
    have hi_eq : (i.1 : ℝ) = ∑' k, (q k).toReal * (i.1 : ℝ) := by
      rw [tsum_mul_right, pmf_tsum_toReal, one_mul]
    rw [hi_eq, ← hs_min_ik.tsum_sub ((pmf_summable_toReal q).mul_right (i.1 : ℝ))]
    refine tsum_congr fun k ↦ ?_
    have hnat : min (i.1 + k) n = i.1 + min k (n - i.1) := by omega
    rw [hnat, Nat.cast_add]; ring
  rw [hsplit]; constructor <;> intro h <;> linarith [hmin_id]

/-! ### The `(m, α)`-Case Specialization -/

/-- Division probability sequence `b_i = (1 - (i / n)^α) 1_{0 ≤ i ≤ n}` in the `(m, α)`-case. -/
noncomputable def divProbMA (n : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  if i ≤ n then 1 - ((i : ℝ) / (n : ℝ)) ^ α else 0

lemma divProbMA_def (n : ℕ) (α : ℝ) (i : ℕ) :
    divProbMA n α i = if i ≤ n then 1 - ((i : ℝ) / (n : ℝ)) ^ α else 0 :=
  rfl

@[simp, grind =]
lemma divProbMA_of_le {n i : ℕ} (h : i ≤ n) (α : ℝ) :
    divProbMA n α i = 1 - ((i : ℝ) / (n : ℝ)) ^ α :=
  ite_eq_left h

@[simp, grind =]
lemma divProbMA_of_gt {n i : ℕ} (h : n < i) (α : ℝ) :
    divProbMA n α i = 0 :=
  ite_eq_right (not_le.mpr h)

/-- `divProbMA n α i` is nonnegative for `0 ≤ α`. -/
theorem divProbMA_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (i : ℕ) :
    0 ≤ divProbMA n α i := by
  by_cases hin : i ≤ n
  · rw [divProbMA_of_le hin, sub_nonneg]
    by_cases hn0 : n = 0
    · subst hn0
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hin
      subst hi0
      simp only [Nat.cast_zero, div_zero]
      by_cases hα0 : α = 0
      · subst hα0
        simp
      · rw [Real.zero_rpow hα0]
        norm_num
    · have hdiv_nn : 0 ≤ (i : ℝ) / (n : ℝ) := by positivity
      have hdiv_le : (i : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
        exact_mod_cast hin
      exact Real.rpow_le_one hdiv_nn hdiv_le hα
  · rw [divProbMA_of_gt (not_le.mp hin)]

/-- `divProbMA n α i` is bounded above by `1`. -/
theorem divProbMA_le_one (n : ℕ) (α : ℝ) (i : ℕ) :
    divProbMA n α i ≤ 1 := by
  by_cases hin : i ≤ n
  · rw [divProbMA_of_le hin]
    have hnn : 0 ≤ ((i : ℝ) / (n : ℝ)) ^ α := Real.rpow_nonneg (by positivity) α
    linarith
  · rw [divProbMA_of_gt (not_le.mp hin)]
    norm_num

/-- `divProbMA n α i = 0` for all `i ≥ n` whenever `n > 0` (and for all `i > n`
unconditionally). -/
theorem divProbMA_eq_zero_of_ge {n i : ℕ} (hn : 0 < n) (α : ℝ) (hi : n ≤ i) :
    divProbMA n α i = 0 := by
  by_cases heq : i = n
  · rw [heq, divProbMA_of_le le_rfl, div_self (Nat.cast_ne_zero.mpr hn.ne'), Real.one_rpow,
      sub_self]
  · exact divProbMA_of_gt (lt_of_le_of_ne hi (Ne.symm heq)) α

/-- `divProbMA n α i > 0` for `i < n` and `α > 0`. -/
theorem divProbMA_pos_of_lt {n i : ℕ} {α : ℝ} (hi : i < n) (hα : 0 < α) :
    0 < divProbMA n α i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  rw [divProbMA_of_le (le_of_lt hi), sub_pos]
  exact Real.rpow_lt_one (by positivity) ((div_lt_one hn_pos).mpr (by exact_mod_cast hi)) hα

/-- `divProbMA n α` is strictly decreasing on `{0, ..., n}` for `n > 0` and `α > 0`. -/
theorem divProbMA_strictAntiOn {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    StrictAntiOn (divProbMA n α) (Set.Iic n) := by
  intro i hi j hj hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [divProbMA_of_le (Set.mem_Iic.mp hi), divProbMA_of_le (Set.mem_Iic.mp hj), sub_lt_sub_iff_left]
  exact Real.rpow_lt_rpow (by positivity)
    (div_lt_div_of_pos_right (by exact_mod_cast hij) hn_pos) hα

/-- For any interior age `0 < i < n`, `divProbMA n α i` is strictly increasing in the division rate
`α`. -/
theorem divProbMA_strictMono_alpha {n i : ℕ} (hi₀ : 0 < i) (hin : i < n) :
    StrictMono (fun α : ℝ ↦ divProbMA n α i) := by
  intro α₁ α₂ hα
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hi₀ hin)
  rw [divProbMA_of_le (le_of_lt hin), divProbMA_of_le (le_of_lt hin), sub_lt_sub_iff_left]
  exact Real.rpow_lt_rpow_of_exponent_gt (div_pos (Nat.cast_pos.mpr hi₀) hn_pos)
    ((div_lt_one hn_pos).mpr (by exact_mod_cast hin)) hα

/-- Unit-interval wrapper of `divProbMA n α`, clamping `α` via `max α 0` so it lands in `I`
unconditionally and agrees with `divProbMA n α` whenever `0 ≤ α`. -/
noncomputable def divProbMAUnit (n : ℕ) (α : ℝ) (i : ℕ) : I :=
  ⟨divProbMA n (max α 0) i,
    ⟨divProbMA_nonneg (le_max_right α 0) i, divProbMA_le_one n (max α 0) i⟩⟩

@[simp]
lemma coe_divProbMAUnit_of_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (i : ℕ) :
    (divProbMAUnit n α i : ℝ) = divProbMA n α i := by
  simp [divProbMAUnit, max_eq_left hα]

/-- Joint one-step transition PMF in the `(m, α)`-case. -/
noncomputable def stepJointPMFMA (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) :
    PMF (Fin (n + 1) × Fin (n + 2)) :=
  stepJointPMF n (PMF.pure m) p (divProbMAUnit n α) i

/-- Markov transition kernel in the `(m, α)`-case. -/
noncomputable def stepKernelMA (n m : ℕ) (p : I) (α : ℝ) :
    Kernel (Fin (n + 1)) (Fin (n + 1)) :=
  stepKernel n (PMF.pure m) p (divProbMAUnit n α)

/-- `stepKernelMA` is a genuine Markov transition kernel on `Fin (n + 1)`. -/
instance instIsMarkovKernelStepKernelMA (n m : ℕ) (p : I) (α : ℝ) :
    IsMarkovKernel (stepKernelMA n m p α) := by
  rw [stepKernelMA]; infer_instance

/-- No-division transition probability `Q_{ij}` in the `(m, α)`-case, specialized from `noDivProb`
at `PMF.pure m` and `divProbMAUnit n α`. -/
noncomputable def noDivProbMA (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) : ℝ :=
  noDivProb n (PMF.pure m) p (divProbMAUnit n α) i j

lemma noDivProbMA_def (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) :
    noDivProbMA n m p α i j = noDivProb n (PMF.pure m) p (divProbMAUnit n α) i j := rfl

/-- Division transition probability `R_{ij}(p)` in the `(m, α)`-case, specialized from `divProb`
at `PMF.pure m` and `divProbMAUnit n α`. -/
noncomputable def divTransProbMA (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) : ℝ :=
  divProb n (PMF.pure m) p (divProbMAUnit n α) i j

lemma divTransProbMA_def (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) :
    divTransProbMA n m p α i j = divProb n (PMF.pure m) p (divProbMAUnit n α) i j := rfl

/-- Total one-step transition probability `p_{ij}` in the `(m, α)`-case, specialized from
`transProb` at `PMF.pure m` and `divProbMAUnit n α`. -/
noncomputable def transProbMA (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) : ℝ :=
  transProb n (PMF.pure m) p (divProbMAUnit n α) i j

lemma transProbMA_def (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) :
    transProbMA n m p α i j = transProb n (PMF.pure m) p (divProbMAUnit n α) i j := rfl

/-- Expected next age `h_i` in the `(m, α)`-case, specialized from `expectedNextAge`. -/
noncomputable def expectedNextAgeMA (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) : ℝ :=
  expectedNextAge n (PMF.pure m) p (divProbMAUnit n α) i

lemma expectedNextAgeMA_def (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) :
    expectedNextAgeMA n m p α i = expectedNextAge n (PMF.pure m) p (divProbMAUnit n α) i := rfl

/-- Expected jump size `d_i = h_i - i` in the `(m, α)`-case, specialized from `expectedJump`. -/
noncomputable def expectedJumpMA (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) : ℝ :=
  expectedJump n (PMF.pure m) p (divProbMAUnit n α) i

lemma expectedJumpMA_def (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) :
    expectedJumpMA n m p α i = expectedJump n (PMF.pure m) p (divProbMAUnit n α) i := rfl

/-- Rejuvenation-state predicate `d_i < 0` in the `(m, α)`-case, specialized from
`IsRejuvenationState`. -/
def IsRejuvenationStateMA (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) : Prop :=
  IsRejuvenationState n (PMF.pure m) p (divProbMAUnit n α) i

lemma isRejuvenationStateMA_iff (n m : ℕ) (p : I) (α : ℝ) (i : Fin (n + 1)) :
    IsRejuvenationStateMA n m p α i ↔
      IsRejuvenationState n (PMF.pure m) p (divProbMAUnit n α) i := Iff.rfl

/-- Decomposition `p_{ij} = Q_{ij} + R_{ij}(p)` in the `(m, α)`-case. -/
theorem transProbMA_eq_add (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n + 1)) :
    transProbMA n m p α i j = noDivProbMA n m p α i j + divTransProbMA n m p α i j :=
  transProb_eq_add n (PMF.pure m) p (divProbMAUnit n α) i j

/-- In the `(m, α)`-case with `0 < n` and `0 ≤ α`, for `n - m ≤ i`, transition to the senescent
state `Fin.last n` occurs with probability `1`. -/
theorem transProbMA_absorbing_of_ge {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : n - m ≤ i.1) :
    transProbMA n m p α i (Fin.last n) = 1 := by
  by_cases hin : i.1 = n
  · have hi_eq : i = Fin.last n := Fin.ext hin
    rw [hi_eq, transProbMA_def, transProb_absorbing_row, ite_eq_left rfl]
  · have hlt : i.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hin
    rw [transProbMA_eq_add, noDivProbMA_def, divTransProbMA_def]
    obtain ⟨hQ, hR⟩ := prop_MC_absorbing (PMF.pure m) p (divProbMAUnit n α) hlt (Fin.val_last n)
    rw [hQ, hR]
    have him : n ≤ i.1 + m := by omega
    have hb_zero (k : ℕ) (hk : n ≤ k) : (divProbMAUnit n α k : ℝ) = 0 := by
      rw [coe_divProbMAUnit_of_nonneg hα]; exact divProbMA_eq_zero_of_ge hn α hk
    have hR0 : (∑' k, if n ≤ k then (PMF.pure m (k - i.1)).toReal * (divProbMAUnit n α k : ℝ) *
        ∑ x ∈ Finset.Icc n k, binomWeight k x (p : ℝ) else 0) = 0 := by
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      by_cases hnk : n ≤ k
      · rw [ite_eq_left hnk, hb_zero k hnk, mul_zero, zero_mul]
      · exact ite_eq_right hnk
    have hQ1 : (∑' k, if n ≤ k then
        (PMF.pure m (k - i.1)).toReal * (1 - (divProbMAUnit n α k : ℝ)) else 0) = 1 := by
      rw [tsum_eq_single (i.1 + m)]
      · rw [ite_eq_left him, Nat.add_sub_cancel_left, PMF.pure_apply_self, ENNReal.toReal_one,
          hb_zero (i.1 + m) him, sub_zero, mul_one]
      · intro k hk; by_cases hnk : n ≤ k
        · rw [ite_eq_left hnk, PMF.pure_apply_of_ne _ _ (by omega), ENNReal.toReal_zero, zero_mul]
        · exact ite_eq_right hnk
    rw [hQ1, hR0, add_zero]

/-- In the `(m, α)`-case with `0 < n` and `0 ≤ α`, for `n - m ≤ i` and `j < n`, the transition
probability `p_{ij}` is `0`. -/
theorem transProbMA_eq_zero_of_ge_of_lt {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i j : Fin (n + 1)} (hi : n - m ≤ i.1) (hj : j.1 < n) :
    transProbMA n m p α i j = 0 := by
  have hsum := sum_transProb n (PMF.pure m) p (divProbMAUnit n α) i
  have hlast := transProbMA_absorbing_of_ge p hn hα hi
  rw [transProbMA_def] at hlast ⊢
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun x : Fin (n + 1) ↦ transProb n (PMF.pure m) p (divProbMAUnit n α) i x)
    (Finset.mem_univ (Fin.last n))
  rw [hsum, hlast] at hsplit
  have herase : (∑ x ∈ Finset.univ.erase (Fin.last n),
      transProb n (PMF.pure m) p (divProbMAUnit n α) i x) = 0 := by linarith
  have hj_ne : j ≠ Fin.last n := fun heq ↦ by simp [heq] at hj
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    transProb_nonneg n (PMF.pure m) p (divProbMAUnit n α) i x).mp herase j
      (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)

/-- In the `(m, α)`-case with `0 ≤ α` and `i < n - m`, the no-division transition probability is
`Q_{ij} = ((i + m) / n)^α 1_{j = i + m}`. -/
theorem noDivProbMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i j : Fin (n + 1)} (hi : i.1 < n - m) :
    noDivProbMA n m p α i j =
      if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0 := by
  have hin : i.1 < n := by omega
  have him_lt : i.1 + m < n := by omega
  rw [noDivProbMA_def, noDivProb_of_lt_eq_tsum (PMF.pure m) p (divProbMAUnit n α) hin,
    tsum_eq_single m]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      coe_divProbMAUnit_of_nonneg hα, divProbMA_of_le (le_of_lt him_lt)]
    by_cases hjeq : j.1 = i.1 + m
    · have hcap : capFin n (i.1 + m) = j := by ext; simp [hjeq, Nat.min_eq_left (le_of_lt him_lt)]
      rw [ite_eq_left hcap, ite_eq_left hjeq]; ring
    · have hcap : capFin n (i.1 + m) ≠ j := fun h ↦ hjeq <| by
        have hv := congrArg Fin.val h; simpa [Nat.min_eq_left (le_of_lt him_lt)] using hv.symm
      rw [ite_eq_right hcap, ite_eq_right hjeq]
  · intro k hk; rw [PMF.pure_apply_of_ne _ _ hk, ENNReal.toReal_zero, zero_mul]

/-- In the `(m, α)`-case with `0 ≤ α` and `i < n - m`, the division transition probability is
`R_{ij}(p) = (1 - ((i + m) / n)^α) g_{i + m, j}(p)`. -/
theorem divTransProbMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i j : Fin (n + 1)} (hi : i.1 < n - m) :
    divTransProbMA n m p α i j =
      (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) * binomWeight (i.1 + m) j.1 (p : ℝ) := by
  have hin : i.1 < n := by omega
  have him_lt : i.1 + m < n := by omega
  rw [divTransProbMA_def, divProb_of_lt_eq_tsum (PMF.pure m) p (divProbMAUnit n α) hin,
    tsum_eq_single m]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      coe_divProbMAUnit_of_nonneg hα, divProbMA_of_le (le_of_lt him_lt)]
    congr 1
    by_cases hjle : j.1 ≤ i.1 + m
    · rw [Finset.sum_eq_single j.1]
      · have hcap : capFin n j.1 = j := by
          ext; simp [Nat.min_eq_left (le_of_lt (lt_of_le_of_lt hjle him_lt))]
        exact ite_eq_left hcap
      · intro B hB hBne
        have hBn : B < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hB)) him_lt
        refine ite_eq_right fun h ↦ hBne ?_
        have hv := congrArg Fin.val h
        simpa [Nat.min_eq_left (le_of_lt hBn)] using hv
      · intro hmem; simp only [Finset.mem_range, not_lt] at hmem; omega
    · rw [binomWeight_of_gt (not_le.mp hjle)]
      refine Finset.sum_eq_zero fun B hB ↦ ite_eq_right fun h ↦ ?_
      have hBle : B ≤ i.1 + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hB)
      have hv := congrArg Fin.val h
      simp only [val_capFin, Nat.min_eq_left (le_of_lt (lt_of_le_of_lt hBle him_lt))] at hv; omega
  · intro k hk; rw [PMF.pure_apply_of_ne _ _ hk, ENNReal.toReal_zero, zero_mul]

/-- Explicit expected jump size `d_i = n - i` for `n - m ≤ i` in the `(m, α)`-case. -/
theorem expectedJumpMA_of_ge {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : n - m ≤ i.1) :
    expectedJumpMA n m p α i = (n : ℝ) - (i.1 : ℝ) := by
  rw [expectedJumpMA_def, expectedJump_def, expectedNextAge_def]
  have hsum : (∑ j : Fin (n + 1),
      (j.1 : ℝ) * transProb n (PMF.pure m) p (divProbMAUnit n α) i j) = (n : ℝ) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [Fin.val_last, ← transProbMA_def, transProbMA_absorbing_of_ge p hn hα hi, mul_one]
    · intro j _ hjne
      have hjlt : j.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hjne (Fin.ext h))
      rw [← transProbMA_def, transProbMA_eq_zero_of_ge_of_lt p hn hα hi hjlt, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]

/-- Explicit expected jump size `d_i = m - (1 - p)(i + m)(1 - ((i + m) / n)^α)` for `i < n - m`
in the `(m, α)`-case. -/
theorem expectedJumpMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedJumpMA n m p α i =
      (m : ℝ) - (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) *
        (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) := by
  have hin : i.1 < n := by omega
  have him_lt : i.1 + m < n := by omega
  have hb (k : ℕ) (hk : n ≤ k) : (divProbMAUnit n α k : ℝ) = 0 := by
    rw [coe_divProbMAUnit_of_nonneg hα]; exact divProbMA_eq_zero_of_ge hn α hk
  rw [expectedJumpMA_def, expectedJump_def,
    prop_coro_expectedNextAge (PMF.pure m) p (divProbMAUnit n α) hb hin, tsum_eq_single m]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      Nat.min_eq_left (le_of_lt him_lt), coe_divProbMAUnit_of_nonneg hα,
      divProbMA_of_le (le_of_lt him_lt)]; push_cast; ring
  · intro k hk; rw [PMF.pure_apply_of_ne _ _ hk, ENNReal.toReal_zero, zero_mul]

/-- Concrete intended-domain sanity witness for `(n, m, p, α) = (100, 15, 1/2, 2)`: states `19` and
`63` are genuine rejuvenation states (`IsRejuvenationStateMA`), whereas states `18` and `64` are
not. -/
theorem example_rejuvenationStateMA_witness :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    ¬ IsRejuvenationStateMA 100 15 pHalf 2 ⟨18, by decide⟩ ∧
    IsRejuvenationStateMA 100 15 pHalf 2 ⟨19, by decide⟩ ∧
    IsRejuvenationStateMA 100 15 pHalf 2 ⟨63, by decide⟩ ∧
    ¬ IsRejuvenationStateMA 100 15 pHalf 2 ⟨64, by decide⟩ := by
  intro pHalf
  have heval (i : Fin 101) (hi : i.1 < 85) :
      IsRejuvenationStateMA 100 15 pHalf 2 i ↔
        (15 : ℝ) - (1 - 1 / 2) * ((i.1 + 15 : ℕ) : ℝ) *
          (1 - (((i.1 + 15 : ℕ) : ℝ) / 100) ^ (2 : ℕ)) < 0 := by
    have hp : (pHalf : ℝ) = 1 / 2 := rfl
    have hrpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_natCast x 2
    rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def,
      expectedJumpMA_of_lt pHalf (by decide) (by norm_num) hi, hp, hrpow]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval _ (by decide)]; norm_num
  · rw [heval _ (by decide)]; norm_num
  · rw [heval _ (by decide)]; norm_num
  · rw [heval _ (by decide)]; norm_num

end Papers.arxiv_2402_07111

end
