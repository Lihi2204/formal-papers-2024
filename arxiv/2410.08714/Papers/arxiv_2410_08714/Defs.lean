module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Core Definitions for the σ-MultiQueue Markov Chain

This module introduces the discrete state space `State n = Fin (n - 1) → ℕ` of dot counts
between the `n` sorted top-elements of a `σ`-MultiQueue, the stability condition `(☆)`
(`SatisfiesStar`), the candidate product-geometric stationary distribution `stationaryMeasure`,
and the exact transitional Markov chain `transitionTrace` / `multiQueueKernel` defined in
Section 3 of Walzer and Williams (`arXiv:2410.08714`, `main.tex`, lines 169–217 and 311–365).

## Main definitions

* `Papers.arxiv_2410_08714.State`: gap-vector state space `Fin (n - 1) → ℕ`.
* `Papers.arxiv_2410_08714.unitVec` and `prevUnitVec`: unit vectors `e_i` (with `e_n = 0`)
  and `e_{i-1}` (with `e_0 = 0`).
* `Papers.arxiv_2410_08714.cdf` and `SatisfiesStar`: cumulative choice probabilities `σ_{≤ i}`
  and the stability condition `(☆)` (`∀ i ∈ [n - 1], i / n < σ_{≤ i}`).
* `Papers.arxiv_2410_08714.stationaryParam`, `stationaryMeasure`, `stationaryPMF`: the product
  geometric distribution `∏_{i=1}^{n-1} Geom(1 - i / (n · σ_{≤ i}))`.
* `Papers.arxiv_2410_08714.transitionTraceFrom`, `transitionTrace`, `multiQueueStep`,
  `multiQueueKernel`: exact transitional-state trace and Markov transition kernel `P`.
* `Papers.arxiv_2410_08714.visitProbFrom` and `transitionalProb`: transitional-state visit
  probabilities `ν(d, i)`.
* `Papers.arxiv_2410_08714.ranksOfState`, `stationaryRanksMeasure`,
  `stationaryRankErrorMeasure`: top-element ranks and stationary rank-error distribution.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_08714

/-! ### State space and unit vectors -/

/-- State space `ℕ₀^{n-1}` of dot counts between consecutive top-elements in an `n`-queue
MultiQueue. -/
abbrev State (n : ℕ) : Type := Fin (n - 1) → ℕ

/-- The `i`-th unit vector `e_i ∈ State n` for `i : Fin n`, with the convention `e_n = 0`
(at `i.1 = n - 1`) from Section 3 of `main.tex` (line 316). -/
def unitVec (n : ℕ) (i : Fin n) : State n :=
  fun j => if j.1 = i.1 then 1 else 0

/-- Evaluation of `unitVec` at a coordinate. -/
theorem unitVec_apply (n : ℕ) (i : Fin n) (j : Fin (n - 1)) :
    unitVec n i j = if j.1 = i.1 then 1 else 0 := by rfl

/-- The `i`-th coordinate of `unitVec n i` is `1` when `i.1 < n - 1`. -/
@[simp]
theorem unitVec_self (n : ℕ) (i : Fin n) (h : i.1 < n - 1) :
    unitVec n i ⟨i.1, h⟩ = 1 := by
  simp [unitVec]

/-- Off-diagonal coordinates of `unitVec n i` vanish. -/
theorem unitVec_ne (n : ℕ) (i : Fin n) (j : Fin (n - 1)) (h : j.1 ≠ i.1) :
    unitVec n i j = 0 := by
  simp [unitVec, h]

/-- The last unit vector `e_n` (at `i.1 + 1 = n`) is identically zero. -/
theorem unitVec_last (n : ℕ) (i : Fin n) (h : i.1 + 1 = n) :
    unitVec n i = 0 := by
  funext j
  simp [unitVec, show j.1 ≠ i.1 by omega]

/-- The shifted unit vector `e_{i-1} ∈ State n` for `i : Fin n`, equal to `0` when `i.1 = 0`. -/
def prevUnitVec (n : ℕ) (i : Fin n) : State n :=
  if h : 0 < i.1 then unitVec n ⟨i.1 - 1, by omega⟩ else 0

/-- `prevUnitVec` vanishes for the first ball (`i.1 = 0`). -/
theorem prevUnitVec_zero (n : ℕ) (i : Fin n) (h : i.1 = 0) :
    prevUnitVec n i = 0 := by
  simp [prevUnitVec, h]

/-- For `i.1 > 0`, `prevUnitVec n i` is the unit vector at index `i.1 - 1`. -/
theorem prevUnitVec_pos (n : ℕ) (i : Fin n) (h : 0 < i.1) :
    prevUnitVec n i = unitVec n ⟨i.1 - 1, by omega⟩ := by
  simp [prevUnitVec, h]

/-- Evaluation of `prevUnitVec` at coordinate `i.1 - 1` when `i.1 > 0`. -/
@[simp]
theorem prevUnitVec_apply_self (n : ℕ) (i : Fin n) (h : 0 < i.1) :
    prevUnitVec n i ⟨i.1 - 1, by omega⟩ = 1 := by
  simp [prevUnitVec, unitVec, h]

/-- Evaluation of `prevUnitVec` at any coordinate other than `i.1 - 1`. -/
theorem prevUnitVec_apply_ne (n : ℕ) (i : Fin n) (j : Fin (n - 1)) (h : j.1 + 1 ≠ i.1) :
    prevUnitVec n i j = 0 := by
  by_cases hi : 0 < i.1
  · simp [prevUnitVec, unitVec, hi, show j.1 ≠ i.1 - 1 by omega]
  · simp [prevUnitVec, hi]

/-- Coordinate `i.1` of `prevUnitVec n i` is always `0`. -/
@[simp]
theorem prevUnitVec_apply_eq (n : ℕ) (i : Fin n) (h : i.1 < n - 1) :
    prevUnitVec n i ⟨i.1, h⟩ = 0 :=
  prevUnitVec_apply_ne n i ⟨i.1, h⟩ (by dsimp only; omega)

/-! ### Choice distribution CDF and condition `(☆)` -/

/-- Any probability mass function on `Fin n` implies `0 < n`. -/
theorem pos_of_pmf_fin {n : ℕ} (σ : PMF (Fin n)) : 0 < n := by
  obtain ⟨i, _⟩ := σ.support_nonempty
  exact Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)

/-- The real probabilities of a `PMF` on `Fin n` sum to `1`. -/
theorem sum_pmf_toReal_eq_one {n : ℕ} (σ : PMF (Fin n)) :
    ∑ i : Fin n, (σ i).toReal = 1 := by
  have hsum : ∑ i : Fin n, σ i = 1 := by
    simpa only [tsum_fintype] using σ.tsum_coe
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)), σ i ≠ ⊤ := fun i _ => σ.apply_ne_top i
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Cumulative distribution function `σ_{≤ i} = Pr_{i* ~ σ}[i* ≤ i]` of a choice distribution `σ`
on `Fin n` (cf. `main.tex`, lines 184 and 379). -/
def cdf {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), (σ j).toReal

/-- `cdf σ i` is nonnegative. -/
theorem cdf_nonneg {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) : 0 ≤ cdf σ i :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- `cdf σ i` is at most `1`. -/
theorem cdf_le_one {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) : cdf σ i ≤ 1 := by
  calc cdf σ i ≤ ∑ j : Fin n, (σ j).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = 1 := sum_pmf_toReal_eq_one σ

/-- `cdf σ` is monotone. -/
theorem cdf_mono {n : ℕ} (σ : PMF (Fin n)) : Monotone (cdf σ) := by
  intro i j hij
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans hij

/-- `cdf σ` at index `0` equals `(σ 0).toReal`. -/
theorem cdf_zero {n : ℕ} (σ : PMF (Fin n)) (hn : 0 < n) :
    cdf σ ⟨0, hn⟩ = (σ ⟨0, hn⟩).toReal := by
  unfold cdf
  have hfilt : Finset.univ.filter (· ≤ (⟨0, hn⟩ : Fin n)) = {⟨0, hn⟩} := by
    ext j
    simp [Fin.le_iff_val_le_val, Fin.ext_iff]
  rw [hfilt, Finset.sum_singleton]

/-- Recurrence `σ_{≤ i+1} = σ_{≤ i} + σ_{i+1}` for the cumulative distribution function. -/
theorem cdf_succ {n : ℕ} (σ : PMF (Fin n)) (i : ℕ) (hi : i + 1 < n) :
    cdf σ ⟨i + 1, hi⟩ = cdf σ ⟨i, by omega⟩ + (σ ⟨i + 1, hi⟩).toReal := by
  unfold cdf
  have hdisj : (⟨i + 1, hi⟩ : Fin n) ∉ Finset.univ.filter (· ≤ (⟨i, by omega⟩ : Fin n)) := by
    simp [Fin.le_iff_val_le_val]
  have hfilt : Finset.univ.filter (· ≤ (⟨i + 1, hi⟩ : Fin n)) =
      insert ⟨i + 1, hi⟩ (Finset.univ.filter (· ≤ (⟨i, by omega⟩ : Fin n))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert hdisj, add_comm]

/-- `cdf σ` at the last index `n - 1` equals `1`. -/
theorem cdf_last {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) (hi : i.1 + 1 = n) :
    cdf σ i = 1 := by
  unfold cdf
  have hfilt : Finset.univ.filter (· ≤ i) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_iff_val_le_val]
    omega
  rw [hfilt]
  exact sum_pmf_toReal_eq_one σ

/-- Complementary cumulative distribution `1 - σ_{≤ i} = ∑_{j > i} σ_j`. -/
theorem one_sub_cdf {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) :
    1 - cdf σ i = ∑ j ∈ Finset.univ.filter (i < ·), (σ j).toReal := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := (· ≤ i)) (f := fun j => (σ j).toReal)
  rw [sum_pmf_toReal_eq_one σ] at hpart
  have hnot : Finset.univ.filter (fun j : Fin n => ¬ j ≤ i) =
      Finset.univ.filter (fun j : Fin n => i < j) := by
    ext j
    simp
  rw [hnot] at hpart
  unfold cdf
  linarith

/-- The stability condition `(☆)` from Section 2 (`main.tex`, line 186):
`∀ i ∈ [n - 1], σ_{≤ i} > i / n`. -/
def SatisfiesStar {n : ℕ} (σ : PMF (Fin n)) : Prop :=
  ∀ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) < cdf σ ⟨i.1, by omega⟩

/-- Under `(☆)`, every cumulative probability `σ_{≤ i}` (`i : Fin n`) is strictly positive. -/
theorem SatisfiesStar.cdf_pos {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ) (i : Fin n) :
    0 < cdf σ i := by
  by_cases hi : i.1 < n - 1
  · have h := hσ ⟨i.1, hi⟩
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_pmf_fin σ)
    have hpos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    exact hpos.trans h
  · rw [cdf_last σ i (by omega)]
    norm_num

/-- Under `(☆)`, the first queue has strictly positive selection probability `σ_1 > 0`. -/
theorem SatisfiesStar.sigma_zero_pos {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ) :
    0 < (σ ⟨0, pos_of_pmf_fin σ⟩).toReal := by
  rw [← cdf_zero σ (pos_of_pmf_fin σ)]
  exact hσ.cdf_pos ⟨0, pos_of_pmf_fin σ⟩

/-- Under `(☆)`, the first queue probability `σ_1` is nonzero in `ℝ≥0∞`. -/
theorem SatisfiesStar.sigma_zero_ne_zero {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ) :
    σ ⟨0, pos_of_pmf_fin σ⟩ ≠ 0 := by
  intro h0
  have := hσ.sigma_zero_pos
  simp [h0] at this

/-- Under `(☆)`, `i / (n · σ_{≤ i}) ∈ (0, 1)` for `i ∈ [n - 1]` (strictly positive). -/
theorem SatisfiesStar.ratio_pos {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    0 < ((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_pmf_fin σ)
  have hc : 0 < cdf σ ⟨i.1, by omega⟩ := hσ.cdf_pos ⟨i.1, by omega⟩
  positivity

/-- Under `(☆)`, `i / (n · σ_{≤ i}) < 1` for `i ∈ [n - 1]`. -/
theorem SatisfiesStar.ratio_lt_one {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    ((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩) < 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_pmf_fin σ)
  have hc : 0 < cdf σ ⟨i.1, by omega⟩ := hσ.cdf_pos ⟨i.1, by omega⟩
  rw [div_lt_one (mul_pos hn hc)]
  have h := hσ i
  rwa [div_lt_iff₀ hn, mul_comm] at h

/-- Under `(☆)`, the exponential rate `λ_i = n · σ_{≤ i} - i` is strictly positive for
`i ∈ [n - 1]`. -/
theorem SatisfiesStar.rate_pos {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    0 < (n : ℝ) * cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_pmf_fin σ)
  have h := hσ i
  rw [div_lt_iff₀ hn, mul_comm] at h
  linarith

/-! ### Candidate stationary geometric product distribution -/

/-- Success probability `p_i = 1 - i / (n · σ_{≤ i}) ∈ (0, 1)` of the `i`-th geometric coordinate
in `stationaryMeasure` (`main.tex`, Theorem `lem:stationary`, line 340). -/
def stationaryParam {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) : unitInterval :=
  ⟨1 - ((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩),
    ⟨by linarith [hσ.ratio_lt_one i], by linarith [hσ.ratio_pos i]⟩⟩

/-- Value of `stationaryParam` as a real number. -/
theorem stationaryParam_coe {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    (stationaryParam σ hσ i : ℝ) =
      1 - ((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩) := by rfl

/-- `1 - p_i = i / (n · σ_{≤ i})`. -/
theorem one_sub_stationaryParam_coe {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    1 - (stationaryParam σ hσ i : ℝ) =
      ((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩) := by
  simp [stationaryParam_coe]

/-- Each geometric parameter `p_i` is strictly positive. -/
theorem stationaryParam_pos {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    0 < (stationaryParam σ hσ i : ℝ) := by
  rw [stationaryParam_coe]
  linarith [hσ.ratio_lt_one i]

/-- Each geometric parameter `p_i` is nonzero in `unitInterval`. -/
theorem stationaryParam_ne_zero {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    stationaryParam σ hσ i ≠ 0 := by
  intro h
  have := stationaryParam_pos σ hσ i
  rw [h] at this
  exact lt_irrefl _ this

/-- Each geometric parameter `p_i` is strictly less than `1`. -/
theorem stationaryParam_lt_one {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (i : Fin (n - 1)) :
    (stationaryParam σ hσ i : ℝ) < 1 := by
  rw [stationaryParam_coe]
  linarith [hσ.ratio_pos i]

/-- Candidate stationary product measure
`π = ∏_{i=1}^{n-1} Geom(1 - i / (n · σ_{≤ i}))` on `State n` (`main.tex`, line 340). -/
def stationaryMeasure {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) : Measure (State n) :=
  Measure.pi fun i => geometricMeasure (stationaryParam σ hσ i)

/-- `stationaryMeasure` is a probability measure. -/
instance isProbabilityMeasure_stationaryMeasure {n : ℕ} (σ : PMF (Fin n))
    (hσ : SatisfiesStar σ) :
    IsProbabilityMeasure (stationaryMeasure σ hσ) := by
  unfold stationaryMeasure
  infer_instance

/-- The stationary distribution as a `PMF` on `State n`. -/
def stationaryPMF {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) : PMF (State n) :=
  (stationaryMeasure σ hσ).toPMF

/-- `stationaryPMF` converts back to `stationaryMeasure`. -/
@[simp]
theorem stationaryPMF_toMeasure {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    (stationaryPMF σ hσ).toMeasure = stationaryMeasure σ hσ :=
  Measure.toPMF_toMeasure _

/-- Exact singleton mass of `stationaryMeasure` in `ℝ≥0∞`. -/
theorem stationaryMeasure_singleton {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) :
    stationaryMeasure σ hσ {d} =
      ∏ i : Fin (n - 1),
        ENNReal.ofReal
          ((1 - (stationaryParam σ hσ i : ℝ)) ^ d i * (stationaryParam σ hσ i : ℝ)) := by
  have hset : ({d} : Set (State n)) = Set.univ.pi (fun i => ({d i} : Set ℕ)) := by
    ext x
    simp [funext_iff]
  rw [stationaryMeasure, hset, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact geometricMeasure_singleton (stationaryParam_ne_zero σ hσ i) (d i)

/-- Exact singleton probability of `stationaryMeasure` in `ℝ`. -/
theorem stationaryMeasure_real_singleton {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) :
    (stationaryMeasure σ hσ).real {d} =
      ∏ i : Fin (n - 1),
        (((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩)) ^ d i *
          (1 - ((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨i.1, by omega⟩)) := by
  rw [Measure.real, stationaryMeasure_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal (geometricMeasure_nonneg _ _), one_sub_stationaryParam_coe,
    stationaryParam_coe]

/-- Evaluation of `stationaryPMF` at a state `d`. -/
theorem stationaryPMF_apply {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) (d : State n) :
    stationaryPMF σ hσ d = stationaryMeasure σ hσ {d} :=
  Measure.toPMF_apply _ d

/-- Every state has strictly positive mass under `stationaryMeasure`. -/
theorem stationaryMeasure_real_singleton_pos {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) :
    0 < (stationaryMeasure σ hσ).real {d} := by
  rw [stationaryMeasure_real_singleton]
  refine Finset.prod_pos fun i _ => mul_pos (pow_pos (hσ.ratio_pos i) _) ?_
  linarith [hσ.ratio_lt_one i]

/-! ### Transitional process and Markov transition kernel `P` -/

/-- Stopping probability `1 / (i + 1) ∈ [0, 1]` at active ball `i : Fin n` in Rule 2.1. -/
def stopProbUnit (n : ℕ) (i : Fin n) : unitInterval :=
  ⟨1 / ((i.1 + 1 : ℕ) : ℝ),
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos i.1) (by positivity)⟩⟩

/-- Real value of `stopProbUnit n i`. -/
theorem stopProbUnit_coe (n : ℕ) (i : Fin n) :
    (stopProbUnit n i : ℝ) = 1 / ((i.1 + 1 : ℕ) : ℝ) := by rfl

/-- `1 - stopProbUnit n i = i / (i + 1)` in `ℝ`. -/
theorem one_sub_stopProbUnit_coe (n : ℕ) (i : Fin n) :
    1 - (stopProbUnit n i : ℝ) = (i.1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
  rw [stopProbUnit_coe]
  have hpos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
  push_cast
  field_simp [hpos.ne']
  ring

/-- Success probability `1 / n ∈ (0, 1]` for the geometric number of skips at the last ball `n`. -/
def lastBallParam (n : ℕ) (hn : 0 < n) : unitInterval :=
  ⟨1 / (n : ℝ), ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩⟩

/-- Real value of `lastBallParam n hn`. -/
theorem lastBallParam_coe (n : ℕ) (hn : 0 < n) :
    (lastBallParam n hn : ℝ) = 1 / (n : ℝ) := by rfl

/-- `lastBallParam n hn ≠ 0`. -/
theorem lastBallParam_ne_zero (n : ℕ) (hn : 0 < n) : lastBallParam n hn ≠ 0 := by
  intro h
  have hcoe : (lastBallParam n hn : ℝ) = 0 := congrArg Subtype.val h
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  exact hpos.ne' hcoe

/-- Transitional trace starting at the last ball `n` (`i.1 = n - 1`, where `d_n = ∞`).
Ball `n` skips `k ~ Geom(1/n)` dots, visiting `d + m • e_{n-1}` for `0 ≤ m ≤ k`, and stops
at `d + k • e_{n-1}` (`main.tex`, Rule 2.1, line 324). -/
def lastBallTrace (n : ℕ) (hn : 0 < n) (d : State n) :
    PMF (List (State n × Fin n) × State n) :=
  let iLast : Fin n := ⟨n - 1, by omega⟩
  (geometricMeasure (lastBallParam n hn)).toPMF.map fun k =>
    (List.ofFn fun m : Fin (k + 1) => (d + m.1 • prevUnitVec n iLast, iLast),
      d + k • prevUnitVec n iLast)

/-- Structural recursion for Rules 2.1 and 2.2 at an active ball `i` (`i.1 + 1 < n`) with
remaining dot count `m = d_i` to its right, delegating to `nextTrace` upon overtaking (`m = 0`). -/
def ballStepTrace (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n)
    (nextTrace : State n → PMF (List (State n × Fin n) × State n)) :
    ℕ → State n → PMF (List (State n × Fin n) × State n)
  | 0, d => (nextTrace d).map fun p => ((d, i) :: p.1, p.2)
  | m + 1, d =>
    (bernoulliMeasure true false (stopProbUnit n i)).toPMF.bind fun stop =>
      if stop then
        PMF.pure ([(d, i)], d - unitVec n i)
      else
        (ballStepTrace n i hi nextTrace m (d - unitVec n i + prevUnitVec n i)).map fun p =>
          ((d, i) :: p.1, p.2)

/-- Helper defining the transitional trace by structural recursion on `rem = n - 1 - i.1`. -/
def transitionTraceFromAux (n : ℕ) (hn : 0 < n) :
    (rem : ℕ) → rem < n → State n → PMF (List (State n × Fin n) × State n)
  | 0, _, d => lastBallTrace n hn d
  | rem + 1, hrem, d =>
    ballStepTrace n ⟨n - 1 - (rem + 1), by omega⟩ (by dsimp only; omega)
      (transitionTraceFromAux n hn rem (by omega))
      (d ⟨n - 1 - (rem + 1), by omega⟩) d

/-- The random pair `(visited transitional states, resulting state)` starting from transitional
state `(d, i)` under Rules 2.1 and 2.2 (`main.tex`, lines 322–331). -/
def transitionTraceFrom (n : ℕ) (d : State n) (i : Fin n) :
    PMF (List (State n × Fin n) × State n) :=
  transitionTraceFromAux n (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))
    (n - 1 - i.1) (by omega) d

/-- Full one-step transitional trace starting from state `d`: sample `i* ~ σ` (Rule 1) and run
Rules 2.1 and 2.2 from `(d, i*)` (`main.tex`, lines 319–331). -/
def transitionTrace {n : ℕ} (σ : PMF (Fin n)) (d : State n) :
    PMF (List (State n × Fin n) × State n) :=
  σ.bind fun i => transitionTraceFrom n d i

/-- One-step end-state PMF starting from transitional state `(d, i)`. -/
def multiQueueStepFrom (n : ℕ) (d : State n) (i : Fin n) : PMF (State n) :=
  (transitionTraceFrom n d i).map Prod.snd

/-- One-step Markov transition PMF `P(d, ·)` of the `σ`-MultiQueue (`main.tex`, line 314). -/
def multiQueueStep {n : ℕ} (σ : PMF (Fin n)) (d : State n) : PMF (State n) :=
  (transitionTrace σ d).map Prod.snd

/-- The Markov transition kernel `P` of the `σ`-MultiQueue on `State n`. -/
def multiQueueKernel {n : ℕ} (σ : PMF (Fin n)) : Kernel (State n) (State n) :=
  Kernel.ofPMF (multiQueueStep σ)

/-- `multiQueueKernel σ` equals `Kernel.ofPMF (multiQueueStep σ)`. -/
theorem multiQueueKernel_eq_ofPMF {n : ℕ} (σ : PMF (Fin n)) :
    multiQueueKernel σ = Kernel.ofPMF (multiQueueStep σ) := by rfl

/-- `multiQueueKernel σ` is a Markov kernel. -/
instance isMarkovKernel_multiQueueKernel {n : ℕ} (σ : PMF (Fin n)) :
    IsMarkovKernel (multiQueueKernel σ) := by
  unfold multiQueueKernel
  infer_instance

/-- `multiQueueStep σ d` equals `σ.bind (multiQueueStepFrom n d)`. -/
theorem multiQueueStep_eq_bind {n : ℕ} (σ : PMF (Fin n)) (d : State n) :
    multiQueueStep σ d = σ.bind (multiQueueStepFrom n d) := by
  simp only [multiQueueStep, transitionTrace, PMF.map_bind]
  rfl

/-- Explicit geometric representation of `transitionTraceFrom` at the last ball `i.1 + 1 = n`. -/
theorem transitionTraceFrom_last_eq_map (n : ℕ) (d : State n) (i : Fin n) (hi : i.1 + 1 = n) :
    transitionTraceFrom n d i =
      (geometricMeasure (lastBallParam n (by omega))).toPMF.map fun k =>
        (List.ofFn fun m : Fin (k + 1) => (d + m.1 • prevUnitVec n i, i),
          d + k • prevUnitVec n i) := by
  have hsub : n - 1 - i.1 = 0 := by omega
  have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  unfold transitionTraceFrom
  have haux :
      ∀ (rem : ℕ) (hrem : rem < n), rem = 0 →
        transitionTraceFromAux n (by omega) rem hrem d = lastBallTrace n (by omega) d := by
    rintro _ _ rfl
    rfl
  rw [haux (n - 1 - i.1) (by omega) hsub]
  unfold lastBallTrace
  simp only [hi_eq]

/-- Rule 2.2 (overtaking): when `i.1 + 1 < n` and `d_i = 0`, the active ball immediately
overtakes ball `i + 1`. -/
theorem transitionTraceFrom_zero (n : ℕ) (d : State n) (i : Fin n) (hi : i.1 + 1 < n)
    (hd : d ⟨i.1, by omega⟩ = 0) :
    transitionTraceFrom n d i =
      (transitionTraceFrom n d ⟨i.1 + 1, hi⟩).map fun p => ((d, i) :: p.1, p.2) := by
  unfold transitionTraceFrom
  set rem := n - 1 - (i.1 + 1)
  have hrem_eq : n - 1 - i.1 = rem + 1 := by omega
  have haux :
      ∀ (r : ℕ) (hr : r < n) (heq : r = rem + 1),
        transitionTraceFromAux n (by omega) r hr d =
          ballStepTrace n ⟨n - 1 - (rem + 1), by omega⟩ (by dsimp only; omega)
            (transitionTraceFromAux n (by omega) rem (by omega))
            (d ⟨n - 1 - (rem + 1), by omega⟩) d := by
    rintro _ _ rfl
    rfl
  rw [haux (n - 1 - i.1) (by omega) hrem_eq]
  have hi_eq : (⟨n - 1 - (rem + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  have hidx_eq : (⟨n - 1 - (rem + 1), by omega⟩ : Fin (n - 1)) = ⟨i.1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hd' : d ⟨n - 1 - (rem + 1), by omega⟩ = 0 := by rw [hidx_eq]; exact hd
  rw [hd']
  simp only [ballStepTrace, hi_eq, rem]

/-- Rule 2.1 (consuming or skipping a dot) when `i.1 + 1 < n` and `0 < d_i`. -/
theorem transitionTraceFrom_pos (n : ℕ) (d : State n) (i : Fin n) (hi : i.1 + 1 < n)
    (hd : 0 < d ⟨i.1, by omega⟩) :
    transitionTraceFrom n d i =
      (bernoulliMeasure true false (stopProbUnit n i)).toPMF.bind fun stop =>
        if stop then
          PMF.pure ([(d, i)], d - unitVec n i)
        else
          (transitionTraceFrom n (d - unitVec n i + prevUnitVec n i) i).map fun p =>
            ((d, i) :: p.1, p.2) := by
  unfold transitionTraceFrom
  set rem := n - 1 - (i.1 + 1)
  have hrem_eq : n - 1 - i.1 = rem + 1 := by omega
  have haux :
      ∀ (s : State n) (r : ℕ) (hr : r < n) (heq : r = rem + 1),
        transitionTraceFromAux n (by omega) r hr s =
          ballStepTrace n ⟨n - 1 - (rem + 1), by omega⟩ (by dsimp only; omega)
            (transitionTraceFromAux n (by omega) rem (by omega))
            (s ⟨n - 1 - (rem + 1), by omega⟩) s := by
    rintro s _ _ rfl
    rfl
  rw [haux d (n - 1 - i.1) (by omega) hrem_eq,
    haux (d - unitVec n i + prevUnitVec n i) (n - 1 - i.1) (by omega) hrem_eq]
  have hi_eq : (⟨n - 1 - (rem + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  have hidx_eq : (⟨n - 1 - (rem + 1), by omega⟩ : Fin (n - 1)) = ⟨i.1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hd1 : d ⟨n - 1 - (rem + 1), by omega⟩ = m + 1 := by rw [hidx_eq]; exact hm
  have hd2 : (d - unitVec n i + prevUnitVec n i) ⟨n - 1 - (rem + 1), by omega⟩ = m := by
    rw [hidx_eq]
    change d ⟨i.1, by omega⟩ - unitVec n i ⟨i.1, by omega⟩ + prevUnitVec n i ⟨i.1, by omega⟩ = m
    rw [hm, unitVec_self, prevUnitVec_apply_eq]
    omega
  rw [hd1, hd2]
  simp only [ballStepTrace, hi_eq]

/-- Probability of stopping (`true`) at active ball `i` is `((i.1 + 1 : ℕ) : ℝ≥0∞)⁻¹`. -/
theorem bernoulli_stopProb_true (n : ℕ) (i : Fin n) :
    (bernoulliMeasure true false (stopProbUnit n i)).toPMF true =
      (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [Measure.toPMF_apply,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  refine ((ENNReal.ofReal_eq_coe_nnreal (stopProbUnit n i).2.1).symm).trans ?_
  rw [stopProbUnit_coe, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]

/-- Probability of skipping (`false`) at active ball `i` is `i.1 / (i.1 + 1)` in `ℝ≥0∞`. -/
theorem bernoulli_stopProb_false (n : ℕ) (i : Fin n) :
    (bernoulliMeasure true false (stopProbUnit n i)).toPMF false =
      ((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞) := by
  rw [Measure.toPMF_apply,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  refine ((ENNReal.ofReal_eq_coe_nnreal
    (unitInterval.symm (stopProbUnit n i)).2.1).symm).trans ?_
  change ENNReal.ofReal (1 - (stopProbUnit n i : ℝ)) = _
  rw [one_sub_stopProbUnit_coe, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Memoryless one-step decomposition of the geometric PMF. -/
private theorem geometricMeasure_toPMF_eq_bernoulli (p : unitInterval) (hp : p ≠ 0) :
    (geometricMeasure p).toPMF =
      (bernoulliMeasure true false p).toPMF.bind fun stop =>
        if stop then PMF.pure 0 else (geometricMeasure p).toPMF.map (· + 1) := by
  have hbt : (bernoulliMeasure true false p).toPMF true = ENNReal.ofReal (p : ℝ) := by
    rw [Measure.toPMF_apply,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm
  have hbf : (bernoulliMeasure true false p).toPMF false = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [Measure.toPMF_apply,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
    exact (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm p).2.1).symm
  ext k
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hbt, hbf]
  simp only [↓reduceIte, Bool.false_eq_true, Measure.toPMF_apply,
    geometricMeasure_singleton hp]
  cases k with
  | zero =>
    have hmap0 : ((geometricMeasure p).toPMF.map (· + 1)) 0 = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun m => by simp
    simp [hmap0]
  | succ m =>
    have hmapS : ((geometricMeasure p).toPMF.map (· + 1)) (m + 1) =
        (geometricMeasure p).toPMF m := by
      rw [PMF.map_apply, tsum_eq_single m]
      · simp
      · intro j hj
        simp [hj.symm]
    rw [hmapS, Measure.toPMF_apply, geometricMeasure_singleton hp, PMF.pure_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, zero_add]
    rw [← ENNReal.ofReal_mul (by linarith [p.2.2])]
    congr 1
    ring

/-- Rule 2.1 at the last ball `i.1 + 1 = n` (using memorylessness of `Geom(1/n)`). -/
theorem transitionTraceFrom_last_step (n : ℕ) (d : State n) (i : Fin n) (hi : i.1 + 1 = n) :
    transitionTraceFrom n d i =
      (bernoulliMeasure true false (stopProbUnit n i)).toPMF.bind fun stop =>
        if stop then
          PMF.pure ([(d, i)], d)
        else
          (transitionTraceFrom n (d + prevUnitVec n i) i).map fun p =>
            ((d, i) :: p.1, p.2) := by
  have hn : 0 < n := by omega
  have hparam : stopProbUnit n i = lastBallParam n hn := by
    apply Subtype.ext
    change (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) = 1 / (n : ℝ)
    rw [hi]
  rw [transitionTraceFrom_last_eq_map n d i hi,
    transitionTraceFrom_last_eq_map n (d + prevUnitVec n i) i hi, hparam]
  conv_lhs => rw [geometricMeasure_toPMF_eq_bernoulli (lastBallParam n hn)
    (lastBallParam_ne_zero n hn)]
  rw [PMF.map_bind]
  congr 1
  funext stop
  cases stop with
  | true =>
    simp only [↓reduceIte, PMF.pure_map, List.ofFn_succ, Fin.val_zero, zero_smul, add_zero,
      List.ofFn_zero]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
    congr 1
    funext k
    simp only [Function.comp_apply]
    refine Prod.ext ?_ ?_
    · change List.ofFn (fun m : Fin (k + 2) => (d + m.1 • prevUnitVec n i, i)) = _
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, zero_smul, add_zero, Fin.val_succ, List.cons.injEq, true_and]
      congr 1
      funext m
      congr 1
      rw [add_smul, one_smul, add_assoc, add_comm (m.1 • prevUnitVec n i)]
    · dsimp only
      rw [add_smul, one_smul, add_comm (k • prevUnitVec n i), add_assoc]

/-- `multiQueueStepFrom n d i` equals `(transitionTraceFrom n d i).map Prod.snd`. -/
theorem multiQueueStepFrom_eq_map (n : ℕ) (d : State n) (i : Fin n) :
    multiQueueStepFrom n d i = (transitionTraceFrom n d i).map Prod.snd := by rfl

/-- Probability (in `ℝ≥0∞`) that the transitional state `(d, i)` is visited when running Rules
2.1 and 2.2 from initial transitional state `(d₀, i₀)`. -/
def visitProbFrom (n : ℕ) (d₀ : State n) (i₀ : Fin n) (d : State n) (i : Fin n) : ℝ≥0∞ :=
  (transitionTraceFrom n d₀ i₀).toOuterMeasure {p | (d, i) ∈ p.1}

/-- `visitProbFrom` unfolds to the outer measure of `{p | (d, i) ∈ p.1}`. -/
theorem visitProbFrom_eq_toOuterMeasure (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (d : State n) (i : Fin n) :
    visitProbFrom n d₀ i₀ d i =
      (transitionTraceFrom n d₀ i₀).toOuterMeasure {p | (d, i) ∈ p.1} := by rfl

/-- Probability `ν(d, i)` (in `ℝ≥0∞`) that transitional state `(d, i)` occurs when transitioning
from `d_start ~ stationaryPMF σ hσ` according to `P` (`main.tex`, Lemma `lem:geom-probability`,
line 360). -/
def transitionalProb {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) : ℝ≥0∞ :=
  ((stationaryPMF σ hσ).bind (transitionTrace σ)).toOuterMeasure {p | (d, i) ∈ p.1}

/-- Expansion of `transitionalProb` as a sum over starting states `d₀` and initial balls `i₀`. -/
theorem transitionalProb_eq_tsum {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) :
    transitionalProb σ hσ d i =
      ∑' d₀ : State n, stationaryPMF σ hσ d₀ *
        ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i := by
  unfold transitionalProb visitProbFrom transitionTrace
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun d₀ => ?_
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]

/-! ### Ranks and rank error from gap state -/

/-- Top-element ranks `r_i = 1 + ∑_{j < i} (d_j + 1)` reconstructed from a gap state `d : State n`
(`main.tex`, Theorem `thm:main`, line 200). -/
def ranksOfState {n : ℕ} (d : State n) (i : Fin n) : ℕ :=
  1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1), (d j + 1)

/-- The first top-element always has rank `1`. -/
@[simp]
theorem ranksOfState_zero {n : ℕ} (d : State n) (hn : 0 < n) :
    ranksOfState d ⟨0, hn⟩ = 1 := by
  simp [ranksOfState]

/-- Consecutive top-element ranks satisfy `r_{i+1} = r_i + d_i + 1`. -/
theorem ranksOfState_succ {n : ℕ} (d : State n) (i : Fin (n - 1)) :
    ranksOfState d ⟨i.1 + 1, by omega⟩ = ranksOfState d ⟨i.1, by omega⟩ + d i + 1 := by
  unfold ranksOfState
  have hmem : i ∉ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1) := by
    simp
  have hfilt : Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  dsimp only
  rw [hfilt, Finset.sum_insert hmem]
  omega

/-- Stationary distribution of the top-element rank vector `(r₁, …, rₙ)` (`main.tex`,
Theorem `thm:main`). -/
def stationaryRanksMeasure {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    Measure (Fin n → ℕ) :=
  (stationaryMeasure σ hσ).map ranksOfState

/-- `stationaryRanksMeasure` is a probability measure. -/
instance isProbabilityMeasure_stationaryRanksMeasure {n : ℕ} (σ : PMF (Fin n))
    (hσ : SatisfiesStar σ) :
    IsProbabilityMeasure (stationaryRanksMeasure σ hσ) := by
  unfold stationaryRanksMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Stationary distribution of the rank error `E = r_{i*} - 1` where `(r, i*)` has product law
`stationaryRanksMeasure × σ` (`main.tex`, Corollary `cor:expected-rank-error`, line 211). -/
def stationaryRankErrorMeasure {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) : Measure ℕ :=
  ((stationaryMeasure σ hσ).prod σ.toMeasure).map fun p => ranksOfState p.1 p.2 - 1

/-- `stationaryRankErrorMeasure` is a probability measure. -/
instance isProbabilityMeasure_stationaryRankErrorMeasure {n : ℕ} (σ : PMF (Fin n))
    (hσ : SatisfiesStar σ) :
    IsProbabilityMeasure (stationaryRankErrorMeasure σ hσ) := by
  unfold stationaryRankErrorMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Explicit sum characterization of `cdf`. -/
theorem cdf_eq_sum {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) :
    cdf σ i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1), (σ j).toReal := by rfl

/-- Explicit product-measure characterization of `stationaryMeasure`. -/
theorem stationaryMeasure_eq_pi {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    stationaryMeasure σ hσ = Measure.pi fun i => geometricMeasure (stationaryParam σ hσ i) := by rfl

/-- Explicit sum characterization of `ranksOfState`. -/
theorem ranksOfState_eq {n : ℕ} (d : State n) (i : Fin n) :
    ranksOfState d i =
      1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1), (d j + 1) := by rfl

/-- Explicit pushforward characterization of `stationaryRanksMeasure`. -/
theorem stationaryRanksMeasure_eq_map {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    stationaryRanksMeasure σ hσ = (stationaryMeasure σ hσ).map ranksOfState := by rfl

/-- Explicit pushforward characterization of `stationaryRankErrorMeasure`. -/
theorem stationaryRankErrorMeasure_eq_map {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    stationaryRankErrorMeasure σ hσ =
      ((stationaryMeasure σ hσ).prod σ.toMeasure).map fun p => ranksOfState p.1 p.2 - 1 := by rfl

/-- Characterization of the stability condition `SatisfiesStar`. -/
theorem satisfiesStar_iff {n : ℕ} (σ : PMF (Fin n)) :
    SatisfiesStar σ ↔
      ∀ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) < cdf σ ⟨i.1, by omega⟩ := Iff.rfl

end Papers.arxiv_2410_08714
