module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Root, Mark Kon, "Classifying the
   Concentration of the Boolean Cube for Dependent Distributions", arXiv:2408.02540,
   https://arxiv.org/abs/2408.02540. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02540.Preliminaries
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Inductive Concentration Error Bound and Positive Correlation Classification

This module formalizes Sections 2.2.1 and 2.2.2 of Jonathan Root and Mark Kon, *Classifying the
Concentration of the Boolean Cube for Dependent Distributions* (`arXiv:2408.02540`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02540.centeredExpHamming`: centered exponential Hamming distance
  `exp (t * (d_H(x', y') - E[d_H(z, y')]))`, with `_def`, zero-dimension and zero-parameter
  `@[simp]` identities, and positivity.
* `Papers.arxiv_2408_02540.inductiveErrorTerm` and
  `Papers.arxiv_2408_02540.weightedInductiveErrorSum`: level-`k` inductive error term and its
  weighted sum across coordinates, with prefix-marginal compatibility and step recurrence.
* `Papers.arxiv_2408_02540.integral_centeredExpHamming_succ_eq` and
  `Papers.arxiv_2408_02540.integral_centeredExpHamming_le`: inductive step decomposition and
  general upper bound on the centered exponential moment of Hamming distance.
* `Papers.arxiv_2408_02540.inductiveErrorTerm_nonpos_iff`,
  `Papers.arxiv_2408_02540.inductiveErrorTerm_neg_iff`, and
  `Papers.arxiv_2408_02540.inductiveErrorTerm_opposite_sign`: sign characterization and bit-flip
  sign reversal of the inductive error term for `t > 0`.
* `Papers.arxiv_2408_02540.HasPosCorr`, `Papers.arxiv_2408_02540.HasNegCorr`,
  `Papers.arxiv_2408_02540.HasPosCorr.negCorr_update_not`,
  `Papers.arxiv_2408_02540.integral_centeredExpHamming_le_of_hasPosCorr`, and
  `Papers.arxiv_2408_02540.exists_hasPosCorr_and_integral_centeredExpHamming_le`: positive and
  negative correlation conditions, sub-Gaussian concentration under positive correlation, and
  universal existence of a positively correlated center `y`.
* `Papers.arxiv_2408_02540.uniformCubeMeasure`,
  `Papers.arxiv_2408_02540.unnumbered_thm_sec2_2_2_counterexample`,
  `Papers.arxiv_2408_02540.exists_card_eq_two_mul_sum_choose_integral_centeredExpHamming_le`, and
  `Papers.arxiv_2408_02540.exists_card_ge_two_pow_sub_one_integral_centeredExpHamming_le`:
  product fair-Bernoulli measure on `Fin n → Bool`, counterexample to the Section 2.2.2
  unnumbered theorem at `n = 3`, and the repaired counting theorem with its `2^(n - 1)` corollary.

## Source correspondence

* Section 2.2.1, Eq. (6)–(8) and Theorem `errorbound`: `centeredExpHamming`,
  `inductiveErrorTerm`, `weightedInductiveErrorSum`, `integral_centeredExpHamming_succ_eq`,
  `integral_centeredExpHamming_le`.
* Section 2.2.2, Proposition `positiveprop`: `inductiveErrorTerm_nonpos_iff`,
  `inductiveErrorTerm_neg_iff`, `inductiveErrorTerm_opposite_sign`.
* Section 2.2.2, Definition `PA`, Lemma `NAcondition`, and Theorem `PAtheorem`: `HasPosCorr`,
  `HasNegCorr`, `HasPosCorr.negCorr_update_not`,
  `integral_centeredExpHamming_le_of_hasPosCorr`,
  `exists_hasPosCorr_and_integral_centeredExpHamming_le`.
* Section 2.2.2, unnumbered theorem: `unnumbered_thm_sec2_2_2_counterexample`,
  `exists_card_eq_two_mul_sum_choose_integral_centeredExpHamming_le`, and
  `exists_card_ge_two_pow_sub_one_integral_centeredExpHamming_le`.

## Formalization Notes

In Section 2.2.2 (unnumbered theorem), the paper states that if `μ^(i)(0) = 1/2` for all `i` and
`exp((n - k - 1) * t^2) * |E_k|` is constant in `k`, then there exist
`2^(n - ceil((n - 1) / 2)) * choose n (ceil((n - 1) / 2))` vectors `y` satisfying the Gaussian
concentration bound. For `n = 3`, this formula yields `12` vectors in `{0, 1}^3` (which has only
`8` elements), and the proportionality exponent in the sum is `(n - k - 1) * t^2 / 2` across the
`n - 1` error indices `k = 1, ..., n - 1`, giving the corrected count
`2 * ∑ j ∈ Icc (ceil((n - 1) / 2)) (n - 1), choose (n - 1) j ≥ 2^(n - 1)`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2408_02540

/-! ### Centered exponential Hamming distance and prefix compatibility -/

/-- Centered exponential Hamming distance `exp (t * (d_H(x', y') - E[d_H(z, y')]))`. -/
@[expose]
def centeredExpHamming {k : ℕ} (μk : Measure (Fin k → Bool))
    (x' y' : Fin k → Bool) (t : ℝ) : ℝ :=
  Real.exp (t * ((hammingDist x' y' : ℝ) - ∫ z, (hammingDist z y' : ℝ) ∂μk))

/-- Definitional unfolding of `centeredExpHamming`. -/
theorem centeredExpHamming_def {k : ℕ} (μk : Measure (Fin k → Bool))
    (x' y' : Fin k → Bool) (t : ℝ) :
    centeredExpHamming μk x' y' t =
      Real.exp (t * ((hammingDist x' y' : ℝ) - ∫ z, (hammingDist z y' : ℝ) ∂μk)) :=
  rfl

/-- In dimension `0`, `centeredExpHamming` equals `1`. -/
@[simp]
theorem centeredExpHamming_zero_dim (μ₀ : Measure (Fin 0 → Bool))
    (x' y' : Fin 0 → Bool) (t : ℝ) :
    centeredExpHamming μ₀ x' y' t = 1 := by
  rw [centeredExpHamming_def]
  have hxy : hammingDist x' y' = 0 := by
    rw [Subsingleton.elim x' y', hammingDist_self]
  have hzero : (fun z : Fin 0 → Bool ↦ (hammingDist z y' : ℝ)) = fun _ ↦ 0 := by
    ext z
    rw [Subsingleton.elim z y', hammingDist_self]
    simp
  rw [hxy, hzero, integral_zero]
  simp

/-- At parameter `t = 0`, `centeredExpHamming` equals `1`. -/
@[simp]
theorem centeredExpHamming_zero_right {k : ℕ} (μk : Measure (Fin k → Bool))
    (x' y' : Fin k → Bool) :
    centeredExpHamming μk x' y' 0 = 1 := by
  simp [centeredExpHamming_def]

/-- `centeredExpHamming` is strictly positive everywhere. -/
theorem centeredExpHamming_pos {k : ℕ} (μk : Measure (Fin k → Bool))
    (x' y' : Fin k → Bool) (t : ℝ) :
    0 < centeredExpHamming μk x' y' t :=
  Real.exp_pos _

/-- `centeredExpHamming` is nonnegative everywhere. -/
theorem centeredExpHamming_nonneg {k : ℕ} (μk : Measure (Fin k → Bool))
    (x' y' : Fin k → Bool) (t : ℝ) :
    0 ≤ centeredExpHamming μk x' y' t :=
  (centeredExpHamming_pos μk x' y' t).le

/-- Coordinate marginal of a prefix marginal equals the corresponding coordinate marginal of `μ`. -/
@[simp]
theorem coordMeasure_prefixMeasure {n k : ℕ} (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (i : Fin k) :
    coordMeasure (prefixMeasure hkn μ) i = coordMeasure μ (Fin.castLE hkn i) := by
  rw [coordMeasure_def, prefixMeasure_def, coordMeasure_def,
    Measure.map_map (measurable_pi_apply i) (measurable_prefixProj k n hkn)]
  rfl

/-- Conditional bit probability under a prefix marginal agrees with that under `μ`. -/
@[simp]
theorem condProbBit_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (x' : Fin m → Bool) (b : Bool) :
    condProbBit hm (prefixMeasure hkn μ) x' b = condProbBit (hm.trans hkn) μ x' b := by
  rw [condProbBit_def, condProbBit_def, prefixMeasure_prefixMeasure,
    prefixMeasure_prefixMeasure, coordMeasure_prefixMeasure]
  rfl

/-- Conditional deviation under a prefix marginal agrees with that under `μ`. -/
@[simp]
theorem condDev_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (x' : Fin m → Bool) (b : Bool) :
    condDev hm (prefixMeasure hkn μ) x' b = condDev (hm.trans hkn) μ x' b := by
  rw [condDev_def, condDev_def, condProbBit_prefixMeasure, coordMeasure_prefixMeasure]
  rfl

/-! ### Inductive error terms and weighted error sum -/

/-- Level-`k` inductive error term in the exponential Hamming concentration bound. -/
@[expose]
def inductiveErrorTerm {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) : ℝ :=
  Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) * (1 - Real.exp t) *
    ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
      (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
      ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)

/-- Definitional unfolding of `inductiveErrorTerm`. -/
theorem inductiveErrorTerm_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    inductiveErrorTerm hk μ y t =
      Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) * (1 - Real.exp t) *
        ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
          ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) :=
  rfl

/-- The level-`0` inductive error term vanishes identically. -/
@[simp]
theorem inductiveErrorTerm_zero_prefix {n : ℕ} (hk : 0 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    inductiveErrorTerm hk μ y t = 0 := by
  rw [inductiveErrorTerm_def]
  simp [condDev_zero_prefix]

/-- At parameter `t = 0`, `inductiveErrorTerm` vanishes. -/
@[simp]
theorem inductiveErrorTerm_zero_right {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) :
    inductiveErrorTerm hk μ y 0 = 0 := by
  rw [inductiveErrorTerm_def]
  simp

/-- Inductive error term under a prefix marginal agrees with that under `μ`. -/
@[simp]
theorem inductiveErrorTerm_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) :
    inductiveErrorTerm hm (prefixMeasure hkn μ) (prefixProj k n hkn y) t =
      inductiveErrorTerm (hm.trans hkn) μ y t := by
  rw [inductiveErrorTerm_def, inductiveErrorTerm_def, coordMeasure_prefixMeasure,
    prefixMeasure_prefixMeasure, prefixProj_prefixProj]
  simp only [prefixProj_apply, condDev_prefixMeasure]
  rfl

/-- Weighted sum of inductive error terms across levels `1 ≤ k < n`. -/
@[expose]
def weightedInductiveErrorSum (n : ℕ) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Ico 1 n).attach,
    Real.exp (((n : ℝ) - k.1 - 1) * t ^ 2 / 2) *
      inductiveErrorTerm (Finset.mem_Ico.mp k.2).2 μ y t

/-- Definitional unfolding of `weightedInductiveErrorSum`. -/
theorem weightedInductiveErrorSum_def (n : ℕ) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    weightedInductiveErrorSum n μ y t =
      ∑ k ∈ (Finset.Ico 1 n).attach,
        Real.exp (((n : ℝ) - k.1 - 1) * t ^ 2 / 2) *
          inductiveErrorTerm (Finset.mem_Ico.mp k.2).2 μ y t :=
  rfl

/-- In dimension `0`, `weightedInductiveErrorSum` vanishes. -/
@[simp]
theorem weightedInductiveErrorSum_zero (μ : Measure (Fin 0 → Bool))
    (y : Fin 0 → Bool) (t : ℝ) :
    weightedInductiveErrorSum 0 μ y t = 0 := by
  rw [weightedInductiveErrorSum_def]
  exact Finset.sum_eq_zero fun k _ ↦ False.elim (by have := k.2; simp at this)

/-- In dimension `1`, `weightedInductiveErrorSum` vanishes. -/
@[simp]
theorem weightedInductiveErrorSum_one (μ : Measure (Fin 1 → Bool))
    (y : Fin 1 → Bool) (t : ℝ) :
    weightedInductiveErrorSum 1 μ y t = 0 := by
  rw [weightedInductiveErrorSum_def]
  exact Finset.sum_eq_zero fun k _ ↦ False.elim (by have := k.2; simp at this)

private lemma weightedInductiveErrorSum_succ_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Fin (n + 1) → Bool)) (y : Fin (n + 1) → Bool) (t : ℝ) :
    weightedInductiveErrorSum (n + 1) μ y t =
      Real.exp (t ^ 2 / 2) *
        weightedInductiveErrorSum n (prefixMeasure (Nat.le_succ n) μ)
          (prefixProj n (n + 1) (Nat.le_succ n) y) t +
      inductiveErrorTerm (le_refl (n + 1)) μ y t := by
  rw [weightedInductiveErrorSum_def, weightedInductiveErrorSum_def]
  have hsum1 :
      ∑ k ∈ (Finset.Ico 1 (n + 1)).attach,
          Real.exp ((((n + 1 : ℕ) : ℝ) - k.1 - 1) * t ^ 2 / 2) *
            inductiveErrorTerm (Finset.mem_Ico.mp k.2).2 μ y t =
        ∑ k ∈ Finset.Ico 1 (n + 1),
          if hk : k + 1 ≤ n + 1 then
            Real.exp ((((n + 1 : ℕ) : ℝ) - k - 1) * t ^ 2 / 2) *
              inductiveErrorTerm hk μ y t
          else 0 := by
    rw [← Finset.sum_attach (Finset.Ico 1 (n + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact False.elim (h (Finset.mem_Ico.mp k.2).2)
  have hsum2 :
      ∑ k ∈ (Finset.Ico 1 n).attach,
          Real.exp (((n : ℝ) - k.1 - 1) * t ^ 2 / 2) *
            inductiveErrorTerm (Finset.mem_Ico.mp k.2).2
              (prefixMeasure (Nat.le_succ n) μ)
              (prefixProj n (n + 1) (Nat.le_succ n) y) t =
        ∑ k ∈ Finset.Ico 1 n,
          if hk : k + 1 ≤ n then
            Real.exp (((n : ℝ) - k - 1) * t ^ 2 / 2) *
              inductiveErrorTerm hk (prefixMeasure (Nat.le_succ n) μ)
                (prefixProj n (n + 1) (Nat.le_succ n) y) t
          else 0 := by
    rw [← Finset.sum_attach (Finset.Ico 1 n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact False.elim (h (Finset.mem_Ico.mp k.2).2)
  have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : n ∉ Finset.Ico 1 n := by simp
  rw [hsum1, hsum2, hIco, Finset.sum_insert hnot]
  have hdif_top :
      (if hk : n + 1 ≤ n + 1 then
        Real.exp ((((n + 1 : ℕ) : ℝ) - n - 1) * t ^ 2 / 2) *
          inductiveErrorTerm hk μ y t
      else 0) =
      inductiveErrorTerm (le_refl (n + 1)) μ y t := by
    split_ifs with h
    · have hexp : ((((n + 1 : ℕ) : ℝ) - n - 1) * t ^ 2 / 2) = 0 := by
        push_cast
        ring
      rw [hexp, Real.exp_zero, one_mul]
    · exact False.elim (h (le_refl (n + 1)))
  rw [hdif_top, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k + 1 ≤ n := (Finset.mem_Ico.mp hk).2
  have hk_lt' : k + 1 ≤ n + 1 := hk_lt.trans (Nat.le_succ n)
  split_ifs
  rw [inductiveErrorTerm_prefixMeasure, ← mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- Recurrence relating `weightedInductiveErrorSum` in dimension `n + 1` to dimension `n`. -/
theorem weightedInductiveErrorSum_succ {n : ℕ} (μ : Measure (Fin (n + 1) → Bool))
    [IsProbabilityMeasure μ] (y : Fin (n + 1) → Bool) (t : ℝ) :
    weightedInductiveErrorSum (n + 1) μ y t =
      Real.exp (t ^ 2 / 2) *
        weightedInductiveErrorSum n (prefixMeasure (Nat.le_succ n) μ)
          (prefixProj n (n + 1) (Nat.le_succ n) y) t +
      inductiveErrorTerm (le_refl (n + 1)) μ y t := by
  rcases n with _ | m
  · simp
  · exact weightedInductiveErrorSum_succ_of_one_le (Nat.succ_pos m) μ y t

/-! ### Step decomposition and general inductive error bound -/

private def snocBool {m : ℕ} (y' : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc y' b

@[simp]
private lemma snocBool_castSucc {m : ℕ} (y' : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocBool y' b i.castSucc = y' i := by
  simp [snocBool]

@[simp]
private lemma snocBool_last {m : ℕ} (y' : Fin m → Bool) (b : Bool) :
    snocBool y' b (Fin.last m) = b := by
  simp [snocBool]

private lemma hammingDist_snoc_cast {k : ℕ} (x' y' : Fin k → Bool) (b c : Bool) :
    (hammingDist (snocBool x' b) (snocBool y' c) : ℝ) =
      (hammingDist x' y' : ℝ) + (if b = c then 0 else 1) := by
  have h1 : (hammingDist (snocBool x' b) (snocBool y' c) : ℝ) =
      ∑ i : Fin (k + 1), if snocBool x' b i ≠ snocBool y' c i then (1 : ℝ) else 0 := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    simp
  have h2 : (hammingDist x' y' : ℝ) =
      ∑ i : Fin k, if x' i ≠ y' i then (1 : ℝ) else 0 := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    simp
  rw [h1, h2, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · by_cases hbc : b = c <;> simp [hbc]

/-- Factorization of `centeredExpHamming` on `Fin.snoc`. -/
theorem centeredExpHamming_snoc {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (x' y' : Fin k → Bool) (b c : Bool) (t : ℝ) :
    centeredExpHamming (prefixMeasure hk μ) (Fin.snoc x' b) (Fin.snoc y' c) t =
      centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x' y' t *
        Real.exp (t * ((if b = c then (0 : ℝ) else 1) -
          (coordMeasure μ ⟨k, hk⟩).real {(!c)})) := by
  rw [centeredExpHamming_def, centeredExpHamming_def, ← Real.exp_add]
  change Real.exp (t * ((hammingDist (snocBool x' b) (snocBool y' c) : ℝ) -
      ∫ z, (hammingDist z (snocBool y' c) : ℝ) ∂(prefixMeasure hk μ))) =
    Real.exp (t * ((hammingDist x' y' : ℝ) -
        ∫ z, (hammingDist z y' : ℝ) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) +
      t * ((if b = c then (0 : ℝ) else 1) - (coordMeasure μ ⟨k, hk⟩).real {(!c)}))
  rw [hammingDist_snoc_cast, integral_hammingDist_eq_sum_coordMeasure, Fin.sum_univ_castSucc]
  have hsum :
      ∑ i : Fin k, (coordMeasure (prefixMeasure hk μ) i.castSucc).real
          {(!(snocBool y' c i.castSucc))} =
        ∫ z', (hammingDist z' y' : ℝ) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) := by
    rw [integral_hammingDist_eq_sum_coordMeasure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordMeasure_prefixMeasure, coordMeasure_prefixMeasure, snocBool_castSucc]
    rfl
  have hlast :
      (coordMeasure (prefixMeasure hk μ) (Fin.last k)).real
          {(!(snocBool y' c (Fin.last k)))} =
        (coordMeasure μ ⟨k, hk⟩).real {(!c)} := by
    rw [coordMeasure_prefixMeasure, snocBool_last]
    rfl
  rw [hsum, hlast]
  congr 1
  ring

private lemma sum_bool_eq_target (g : Bool → ℝ) (y₀ : Bool) :
    ∑ b : Bool, g b = g y₀ + g (!y₀) := by
  cases y₀ <;> simp [add_comm]

private lemma snoc_prefixProj_last {n : ℕ} (y : Fin (n + 1) → Bool) :
    Fin.snoc (prefixProj n (n + 1) (Nat.le_succ n) y) (y (Fin.last n)) = y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [Fin.snoc_castSucc]
    rfl

/-- One-step decomposition of the centered exponential Hamming integral in dimension `n + 1`. -/
theorem integral_centeredExpHamming_succ_eq {n : ℕ}
    (μ : Measure (Fin (n + 1) → Bool)) [IsProbabilityMeasure μ]
    (y : Fin (n + 1) → Bool) (t : ℝ) :
    ∫ x, centeredExpHamming μ x y t ∂μ =
      Real.exp (-t * (coordMeasure μ (Fin.last n)).real {(!y (Fin.last n))}) *
        ((coordMeasure μ (Fin.last n)).real {y (Fin.last n)} +
          Real.exp t * (coordMeasure μ (Fin.last n)).real {(!y (Fin.last n))}) *
        ∫ x', centeredExpHamming (prefixMeasure (Nat.le_succ n) μ) x'
          (prefixProj n (n + 1) (Nat.le_succ n) y) t ∂(prefixMeasure (Nat.le_succ n) μ) +
      inductiveErrorTerm (le_refl (n + 1)) μ y t := by
  let μn : Measure (Fin n → Bool) := prefixMeasure (Nat.le_succ n) μ
  let yn : Fin n → Bool := prefixProj n (n + 1) (Nat.le_succ n) y
  let ynLast : Bool := y (Fin.last n)
  let p : ℝ := (coordMeasure μ (Fin.last n)).real {(!ynLast)}
  let q : ℝ := (coordMeasure μ (Fin.last n)).real {ynLast}
  have hy_snoc : y = Fin.snoc yn ynLast := (snoc_prefixProj_last y).symm
  have h1 :
      ∫ x, centeredExpHamming μ x y t ∂μ =
        ∑ x' : Fin n → Bool,
          (μ.real {Fin.snoc x' ynLast} * centeredExpHamming μ (Fin.snoc x' ynLast) y t +
            μ.real {Fin.snoc x' (!ynLast)} *
              centeredExpHamming μ (Fin.snoc x' (!ynLast)) y t) := by
    rw [integral_boolCube_succ_eq_sum_snoc]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    exact sum_bool_eq_target
      (fun b ↦ μ.real {Fin.snoc x' b} * centeredExpHamming μ (Fin.snoc x' b) y t) ynLast
  have hexp_same : ∀ x' : Fin n → Bool,
      centeredExpHamming μ (Fin.snoc x' ynLast) y t =
        centeredExpHamming μn x' yn t * Real.exp (-t * p) := by
    intro x'
    have hsnoc := centeredExpHamming_snoc (le_refl (n + 1)) μ x' yn ynLast ynLast t
    rw [prefixMeasure_le_refl, ← hy_snoc] at hsnoc
    rw [hsnoc, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    change centeredExpHamming μn x' yn t * Real.exp (t * (0 - p)) =
      centeredExpHamming μn x' yn t * Real.exp (-t * p)
    congr 2
    ring
  have hexp_flip : ∀ x' : Fin n → Bool,
      centeredExpHamming μ (Fin.snoc x' (!ynLast)) y t =
        centeredExpHamming μn x' yn t * Real.exp (-t * p) * Real.exp t := by
    intro x'
    have hsnoc := centeredExpHamming_snoc (le_refl (n + 1)) μ x' yn (!ynLast) ynLast t
    rw [prefixMeasure_le_refl, ← hy_snoc] at hsnoc
    have hne : (!ynLast) ≠ ynLast := by cases ynLast <;> simp
    rw [hsnoc, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    change centeredExpHamming μn x' yn t * Real.exp (t * (1 - p)) =
      centeredExpHamming μn x' yn t * Real.exp (-t * p) * Real.exp t
    have hpow : Real.exp (t * (1 - p)) = Real.exp (-t * p) * Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpow, mul_assoc]
  have hmass_same : ∀ x' : Fin n → Bool,
      μ.real {Fin.snoc x' ynLast} =
        (q + condDev (le_refl (n + 1)) μ x' ynLast) * μn.real {x'} := by
    intro x'
    have hchain := prefixMeasure_snoc_real_eq (le_refl (n + 1)) μ x' ynLast
    rw [prefixMeasure_le_refl] at hchain
    rw [hchain, condProbBit_eq_add_condDev]
    rfl
  have hmass_flip : ∀ x' : Fin n → Bool,
      μ.real {Fin.snoc x' (!ynLast)} =
        (p - condDev (le_refl (n + 1)) μ x' ynLast) * μn.real {x'} := by
    intro x'
    have hchain := prefixMeasure_snoc_real_eq (le_refl (n + 1)) μ x' (!ynLast)
    rw [prefixMeasure_le_refl] at hchain
    rw [hchain, condProbBit_eq_add_condDev, condDev_not]
    simp only [p, ynLast, Fin.last]
    ring
  rw [h1]
  have hterm :
      (∑ x' : Fin n → Bool,
        (μ.real {Fin.snoc x' ynLast} * centeredExpHamming μ (Fin.snoc x' ynLast) y t +
          μ.real {Fin.snoc x' (!ynLast)} *
            centeredExpHamming μ (Fin.snoc x' (!ynLast)) y t)) =
      (Real.exp (-t * p) * (q + Real.exp t * p)) *
          (∑ x' : Fin n → Bool, μn.real {x'} * centeredExpHamming μn x' yn t) +
        (Real.exp (-t * p) * (1 - Real.exp t)) *
          (∑ x' : Fin n → Bool, μn.real {x'} *
            (centeredExpHamming μn x' yn t * condDev (le_refl (n + 1)) μ x' ynLast)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [hexp_same x', hexp_flip x', hmass_same x', hmass_flip x']
    ring
  rw [hterm, ← integral_boolCube_eq_sum μn, ← integral_boolCube_eq_sum μn,
    inductiveErrorTerm_def]
  rfl

/-- General inductive upper bound on the centered exponential moment of Hamming distance. -/
theorem integral_centeredExpHamming_le {n : ℕ}
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    ∫ x, centeredExpHamming μ x y t ∂μ ≤
      Real.exp (n * t ^ 2 / 2) + weightedInductiveErrorSum n μ y t := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [integral_centeredExpHamming_succ_eq μ y t, weightedInductiveErrorSum_succ μ y t]
    let μn := prefixMeasure (Nat.le_succ n) μ
    let yn := prefixProj n (n + 1) (Nat.le_succ n) y
    have hc :
        Real.exp (-t * (coordMeasure μ (Fin.last n)).real {(!y (Fin.last n))}) *
          ((coordMeasure μ (Fin.last n)).real {y (Fin.last n)} +
            Real.exp t * (coordMeasure μ (Fin.last n)).real {(!y (Fin.last n))}) ≤
          Real.exp (t ^ 2 / 2) :=
      integral_centeredExp_single_coord_le (coordMeasure μ (Fin.last n)) (y (Fin.last n)) t
    have hI_nonneg : 0 ≤ ∫ x', centeredExpHamming μn x' yn t ∂μn :=
      integral_nonneg fun x' ↦ centeredExpHamming_nonneg μn x' yn t
    have hIH : ∫ x', centeredExpHamming μn x' yn t ∂μn ≤
        Real.exp (n * t ^ 2 / 2) + weightedInductiveErrorSum n μn yn t :=
      ih μn yn
    have hexp_nonneg : 0 ≤ Real.exp (t ^ 2 / 2) := (Real.exp_pos _).le
    have hstep :
        Real.exp (-t * (coordMeasure μ (Fin.last n)).real {(!y (Fin.last n))}) *
            ((coordMeasure μ (Fin.last n)).real {y (Fin.last n)} +
              Real.exp t * (coordMeasure μ (Fin.last n)).real {(!y (Fin.last n))}) *
            ∫ x', centeredExpHamming μn x' yn t ∂μn ≤
          Real.exp (t ^ 2 / 2) *
            (Real.exp (n * t ^ 2 / 2) + weightedInductiveErrorSum n μn yn t) :=
      (mul_le_mul_of_nonneg_right hc hI_nonneg).trans
        (mul_le_mul_of_nonneg_left hIH hexp_nonneg)
    have hexp_prod :
        Real.exp (t ^ 2 / 2) * Real.exp (n * t ^ 2 / 2) =
          Real.exp (((n + 1 : ℕ) : ℝ) * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    linarith [hstep, hexp_prod]

/-! ### Sign of the inductive error term and correlation conditions -/

private lemma inductiveErrorTerm_prefactor_neg {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) * (1 - Real.exp t) < 0 := by
  have hexp : 0 < Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) := Real.exp_pos _
  have hone : 1 - Real.exp t < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr ht)
  exact mul_neg_of_pos_of_neg hexp hone

/-- For `t > 0`, `inductiveErrorTerm ≤ 0` iff the covariance integral is nonnegative. -/
theorem inductiveErrorTerm_nonpos_iff {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    inductiveErrorTerm hk μ y t ≤ 0 ↔
      0 ≤ ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) := by
  rw [inductiveErrorTerm_def]
  have hc := inductiveErrorTerm_prefactor_neg hk μ y ht
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For `t > 0`, `inductiveErrorTerm < 0` iff the covariance integral is strictly positive. -/
theorem inductiveErrorTerm_neg_iff {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    inductiveErrorTerm hk μ y t < 0 ↔
      0 < ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) := by
  rw [inductiveErrorTerm_def]
  have hc := inductiveErrorTerm_prefactor_neg hk μ y ht
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For `t > 0`, `0 ≤ inductiveErrorTerm` iff the covariance integral is nonpositive. -/
theorem inductiveErrorTerm_nonneg_iff {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    0 ≤ inductiveErrorTerm hk μ y t ↔
      ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) ≤ 0 := by
  rw [inductiveErrorTerm_def]
  have hc := inductiveErrorTerm_prefactor_neg hk μ y ht
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Updating coordinate `k` of `y` preserves its length-`k` prefix projection. -/
@[simp]
theorem prefixProj_update_of_le {n k : ℕ} (hk : k + 1 ≤ n)
    (y : Fin n → Bool) (b : Bool) :
    prefixProj k n (Nat.le_of_succ_le hk) (Function.update y ⟨k, hk⟩ b) =
      prefixProj k n (Nat.le_of_succ_le hk) y := by
  ext i
  have hne : Fin.castLE (Nat.le_of_succ_le hk) i ≠ ⟨k, hk⟩ := by
    intro h
    have hlt : i.1 < k := i.2
    have heq : (Fin.castLE (Nat.le_of_succ_le hk) i).1 = (⟨k, hk⟩ : Fin n).1 :=
      congr_arg Fin.val h
    simp at heq
    omega
  simp [prefixProj_apply, Function.update_of_ne hne]

private lemma integral_centeredExpHamming_mul_condDev_update_not {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩))) t *
        condDev hk μ x' ((Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) =
      - ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) := by
  simp [condDev_not, mul_neg, integral_neg]

/-- Equivalence showing that flipping bit `k` of `y` reverses the sign of `inductiveErrorTerm`. -/
theorem inductiveErrorTerm_opposite_sign_iff {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    inductiveErrorTerm hk μ y t ≤ 0 ↔
      0 ≤ inductiveErrorTerm hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t := by
  rw [inductiveErrorTerm_nonpos_iff hk μ y t ht,
    inductiveErrorTerm_nonneg_iff hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t ht,
    integral_centeredExpHamming_mul_condDev_update_not, neg_nonpos]

/-- Product of `inductiveErrorTerm` at `y` and at `y` with bit `k` flipped is nonpositive. -/
theorem inductiveErrorTerm_mul_update_nonpos {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    inductiveErrorTerm hk μ y t *
      inductiveErrorTerm hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t ≤ 0 := by
  rw [inductiveErrorTerm_def, inductiveErrorTerm_def,
    integral_centeredExpHamming_mul_condDev_update_not]
  set c₁ := Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) * (1 - Real.exp t)
  set c₂ := Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real
    {(!(Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) ⟨k, hk⟩)}) * (1 - Real.exp t)
  set I := ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
    (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
    ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)
  have hc₁ : c₁ < 0 := inductiveErrorTerm_prefactor_neg hk μ y ht
  have hc₂ : c₂ < 0 :=
    inductiveErrorTerm_prefactor_neg hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) ht
  have hprod : (c₁ * I) * (c₂ * -I) = -((c₁ * c₂) * I ^ 2) := by ring
  rw [hprod, neg_nonpos]
  exact mul_nonneg (mul_pos_of_neg_of_neg hc₁ hc₂).le (sq_nonneg I)

/-- Sign-reversal equivalence and nonpositive product for `inductiveErrorTerm` under bit flip. -/
theorem inductiveErrorTerm_opposite_sign {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) (ht : 0 < t) :
    (inductiveErrorTerm hk μ y t ≤ 0 ↔
        0 ≤ inductiveErrorTerm hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t) ∧
      inductiveErrorTerm hk μ y t *
        inductiveErrorTerm hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t ≤ 0 :=
  ⟨inductiveErrorTerm_opposite_sign_iff hk μ y t ht,
    inductiveErrorTerm_mul_update_nonpos hk μ y t ht⟩

/-- When coordinate `k` has marginal `1 / 2`, flipping bit `k` negates `inductiveErrorTerm`. -/
theorem inductiveErrorTerm_update_not_of_coordMeasure_eq_half {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (hmarg : (coordMeasure μ ⟨k, hk⟩).real {false} = 1 / 2)
    (y : Fin n → Bool) (t : ℝ) :
    inductiveErrorTerm hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t =
      -inductiveErrorTerm hk μ y t := by
  have htrue : (coordMeasure μ ⟨k, hk⟩).real {true} = 1 / 2 := by
    have h := coordMeasure_real_not μ ⟨k, hk⟩ false
    rw [hmarg] at h
    norm_num at h
    exact h
  have hhalf : ∀ b : Bool, (coordMeasure μ ⟨k, hk⟩).real {b} = 1 / 2 := by
    intro b
    cases b <;> assumption
  rw [inductiveErrorTerm_def, inductiveErrorTerm_def,
    integral_centeredExpHamming_mul_condDev_update_not, hhalf, hhalf]
  ring

/-- Positive correlation condition for coordinate `k` of `y`. -/
@[expose]
def HasPosCorr {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) : Prop :=
  (∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
      (prefixProj k n (Nat.le_of_succ_le hk) y) t
      ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) *
    (∫ x', condProbBit hk μ x' (y ⟨k, hk⟩) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) ≤
  ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
      (prefixProj k n (Nat.le_of_succ_le hk) y) t * condProbBit hk μ x' (y ⟨k, hk⟩)
    ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)

/-- Definitional unfolding of `HasPosCorr`. -/
theorem hasPosCorr_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    HasPosCorr hk μ y t ↔
      (∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t
          ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) *
        (∫ x', condProbBit hk μ x' (y ⟨k, hk⟩) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) ≤
      ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t * condProbBit hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) :=
  Iff.rfl

/-- Negative correlation condition for coordinate `k` of `y`. -/
@[expose]
def HasNegCorr {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) : Prop :=
  ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
      (prefixProj k n (Nat.le_of_succ_le hk) y) t * condProbBit hk μ x' (y ⟨k, hk⟩)
    ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) ≤
  (∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
      (prefixProj k n (Nat.le_of_succ_le hk) y) t
      ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) *
    (∫ x', condProbBit hk μ x' (y ⟨k, hk⟩) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ))

/-- Definitional unfolding of `HasNegCorr`. -/
theorem hasNegCorr_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    HasNegCorr hk μ y t ↔
      ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t * condProbBit hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) ≤
      (∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t
          ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) *
        (∫ x', condProbBit hk μ x' (y ⟨k, hk⟩) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) :=
  Iff.rfl

private lemma integral_centeredExpHamming_mul_condProbBit_eq {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condProbBit hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) =
      (∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t
          ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) *
        (∫ x', condProbBit hk μ x' (y ⟨k, hk⟩) ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)) +
      ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
          (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) := by
  let μk := prefixMeasure (Nat.le_of_succ_le hk) μ
  let yk := prefixProj k n (Nat.le_of_succ_le hk) y
  let p := (coordMeasure μ ⟨k, hk⟩).real {y ⟨k, hk⟩}
  have hint_prob : ∫ x', condProbBit hk μ x' (y ⟨k, hk⟩) ∂μk = p :=
    integral_condProbBit_eq hk μ (y ⟨k, hk⟩)
  have hfun :
      (fun x' ↦ centeredExpHamming μk x' yk t * condProbBit hk μ x' (y ⟨k, hk⟩)) =
        fun x' ↦ centeredExpHamming μk x' yk t * p +
          centeredExpHamming μk x' yk t * condDev hk μ x' (y ⟨k, hk⟩) := by
    ext x'
    rw [condProbBit_eq_add_condDev hk μ x' (y ⟨k, hk⟩)]
    ring
  rw [hint_prob, hfun, integral_add Integrable.of_finite Integrable.of_finite, integral_mul_const]

/-- Positive correlation is equivalent to nonnegativity of the `condDev` covariance integral. -/
theorem hasPosCorr_iff_integral_condDev_nonneg {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    HasPosCorr hk μ y t ↔
      0 ≤ ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) := by
  rw [hasPosCorr_def, integral_centeredExpHamming_mul_condProbBit_eq]
  exact le_add_iff_nonneg_right _

/-- Negative correlation is equivalent to nonpositivity of the `condDev` covariance integral. -/
theorem hasNegCorr_iff_integral_condDev_nonpos {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    HasNegCorr hk μ y t ↔
      ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x'
        (prefixProj k n (Nat.le_of_succ_le hk) y) t * condDev hk μ x' (y ⟨k, hk⟩)
        ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) ≤ 0 := by
  rw [hasNegCorr_def, integral_centeredExpHamming_mul_condProbBit_eq]
  exact add_le_iff_nonpos_right _

/-- Positive correlation holds trivially at level `0`. -/
@[simp]
theorem hasPosCorr_zero_prefix {n : ℕ} (hk : 0 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    HasPosCorr hk μ y t := by
  rw [hasPosCorr_iff_integral_condDev_nonneg]
  simp [condDev_zero_prefix]

/-- Positive correlation holds trivially at parameter `t = 0`. -/
@[simp]
theorem hasPosCorr_zero_right {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) :
    HasPosCorr hk μ y 0 := by
  rw [hasPosCorr_iff_integral_condDev_nonneg]
  simp

/-- Positive correlation is preserved under restriction to a prefix marginal. -/
@[simp]
theorem hasPosCorr_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) :
    HasPosCorr hm (prefixMeasure hkn μ) (prefixProj k n hkn y) t ↔
      HasPosCorr (hm.trans hkn) μ y t := by
  rw [hasPosCorr_def, hasPosCorr_def, prefixMeasure_prefixMeasure, prefixProj_prefixProj]
  simp only [prefixProj_apply, condProbBit_prefixMeasure]
  rfl

/-- Negative correlation holds trivially at level `0`. -/
@[simp]
theorem hasNegCorr_zero_prefix {n : ℕ} (hk : 0 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    HasNegCorr hk μ y t := by
  rw [hasNegCorr_iff_integral_condDev_nonpos]
  simp [condDev_zero_prefix]

/-- Negative correlation holds trivially at parameter `t = 0`. -/
@[simp]
theorem hasNegCorr_zero_right {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) :
    HasNegCorr hk μ y 0 := by
  rw [hasNegCorr_iff_integral_condDev_nonpos]
  simp

/-- Negative correlation is preserved under restriction to a prefix marginal. -/
@[simp]
theorem hasNegCorr_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) :
    HasNegCorr hm (prefixMeasure hkn μ) (prefixProj k n hkn y) t ↔
      HasNegCorr (hm.trans hkn) μ y t := by
  rw [hasNegCorr_def, hasNegCorr_def, prefixMeasure_prefixMeasure, prefixProj_prefixProj]
  simp only [prefixProj_apply, condProbBit_prefixMeasure]
  rfl

/-- If coordinate `k` of `y` satisfies positive correlation, flipping bit `k` yields negative
correlation. -/
theorem HasPosCorr.negCorr_update_not {n k : ℕ} {hk : k + 1 ≤ n}
    {μ : Measure (Fin n → Bool)} [IsProbabilityMeasure μ]
    {y : Fin n → Bool} {t : ℝ} (h : HasPosCorr hk μ y t) :
    HasNegCorr hk μ (Function.update y ⟨k, hk⟩ (!y ⟨k, hk⟩)) t := by
  rw [hasPosCorr_iff_integral_condDev_nonneg] at h
  rw [hasNegCorr_iff_integral_condDev_nonpos,
    integral_centeredExpHamming_mul_condDev_update_not, neg_nonpos]
  exact h

/-- Sub-Gaussian concentration bound when every coordinate `1 ≤ k < n` satisfies positive
correlation. -/
theorem integral_centeredExpHamming_le_of_hasPosCorr {n : ℕ}
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) (ht : 0 ≤ t)
    (hy : ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → HasPosCorr hk μ y t) :
    ∫ x, centeredExpHamming μ x y t ∂μ ≤ Real.exp (n * t ^ 2 / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hsum_nonpos : weightedInductiveErrorSum n μ y t ≤ 0 := by
      rw [weightedInductiveErrorSum_def]
      refine Finset.sum_nonpos fun k _ ↦ ?_
      have hk1 : 1 ≤ k.1 := (Finset.mem_Ico.mp k.2).1
      have hk2 : k.1 + 1 ≤ n := (Finset.mem_Ico.mp k.2).2
      have hpos_corr := hy k.1 hk2 hk1
      rw [hasPosCorr_iff_integral_condDev_nonneg] at hpos_corr
      have herr_nonpos : inductiveErrorTerm hk2 μ y t ≤ 0 :=
        (inductiveErrorTerm_nonpos_iff hk2 μ y t ht_pos).mpr hpos_corr
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le herr_nonpos
    linarith [integral_centeredExpHamming_le μ y t]

private lemma hasPosCorr_extend_snoc {n m : ℕ} (hm : m + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] (t : ℝ)
    (y' : Fin m → Bool)
    (hy' : ∀ (k : ℕ) (hk : k + 1 ≤ m), 1 ≤ k →
      HasPosCorr (hk.trans (Nat.le_of_succ_le hm)) μ
        (fun i : Fin n ↦ if hi : i.1 < m then y' ⟨i.1, hi⟩ else false) t)
    (b : Bool)
    (hb : HasPosCorr hm μ
      (fun i : Fin n ↦ if hi : i.1 < m + 1 then snocBool y' b ⟨i.1, hi⟩ else false) t) :
    ∀ (k : ℕ) (hk : k + 1 ≤ m + 1), 1 ≤ k →
      HasPosCorr (hk.trans hm) μ
        (fun i : Fin n ↦ if hi : i.1 < m + 1 then snocBool y' b ⟨i.1, hi⟩ else false) t := by
  intro k hk hk1
  rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk) with rfl | hlt
  · convert hb
  · have hk' : k + 1 ≤ m := hlt
    have hprev := hy' k hk' hk1
    rw [hasPosCorr_iff_integral_condDev_nonneg] at hprev ⊢
    have hp1 : prefixProj k n (Nat.le_of_succ_le (hk.trans hm))
        (fun i : Fin n ↦ if hi : i.1 < m + 1 then snocBool y' b ⟨i.1, hi⟩ else false) =
        prefixProj k n (Nat.le_of_succ_le (hk'.trans (Nat.le_of_succ_le hm)))
        (fun i : Fin n ↦ if hi : i.1 < m then y' ⟨i.1, hi⟩ else false) := by
      ext i
      have hi1 : i.1 < m := lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk')
      rw [prefixProj_apply, prefixProj_apply]
      change (if hi : i.1 < m + 1 then snocBool y' b ⟨i.1, hi⟩ else false) =
        (if hi : i.1 < m then y' ⟨i.1, hi⟩ else false)
      split_ifs
      · exact snocBool_castSucc y' b ⟨i.1, hi1⟩
      · omega
    have hb1 :
        (if hi : k < m + 1 then snocBool y' b ⟨k, hi⟩ else false) =
        (if hi : k < m then y' ⟨k, hi⟩ else false) := by
      have hk_m : k < m := hk'
      split_ifs
      · exact snocBool_castSucc y' b ⟨k, hk_m⟩
      · omega
    rw [hp1, hb1]
    exact hprev

/-- For every distribution `μ` on `Fin n → Bool` and `0 ≤ t`, there exists `y` satisfying
positive correlation at all coordinates `1 ≤ k < n` and the sub-Gaussian concentration bound. -/
theorem exists_hasPosCorr_and_integral_centeredExpHamming_le (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ y : Fin n → Bool,
      (∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → HasPosCorr hk μ y t) ∧
      ∫ x, centeredExpHamming μ x y t ∂μ ≤ Real.exp (n * t ^ 2 / 2) := by
  have hex : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ y' : Fin m → Bool, ∀ (k : ℕ) (hk : k + 1 ≤ m), 1 ≤ k →
        HasPosCorr (hk.trans hm) μ
          (fun i : Fin n ↦ if hi : i.1 < m then y' ⟨i.1, hi⟩ else false) t := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨fun i ↦ Fin.elim0 i, fun k hk _ ↦ ?_⟩
      omega
    | succ m ih =>
      intro hm
      obtain ⟨y', hy'⟩ := ih (Nat.le_of_succ_le hm)
      let extVec : Bool → Fin n → Bool := fun b i ↦
        if hi : i.1 < m + 1 then snocBool y' b ⟨i.1, hi⟩ else false
      have hpref : ∀ b : Bool, prefixProj m n (Nat.le_of_succ_le hm) (extVec b) = y' := by
        intro b
        ext i
        rw [prefixProj_apply]
        change (if hi : i.1 < m + 1 then snocBool y' b ⟨i.1, hi⟩ else false) = y' i
        split_ifs
        · exact snocBool_castSucc y' b i
        · omega
      have hbit : ∀ b : Bool, extVec b ⟨m, hm⟩ = b := by
        intro b
        change (if hi : m < m + 1 then snocBool y' b ⟨m, hi⟩ else false) = b
        split_ifs
        · exact snocBool_last y' b
        · omega
      have hor : HasPosCorr hm μ (extVec false) t ∨ HasPosCorr hm μ (extVec true) t := by
        rw [hasPosCorr_iff_integral_condDev_nonneg, hasPosCorr_iff_integral_condDev_nonneg,
          hpref false, hpref true, hbit false, hbit true]
        have hneg : (true : Bool) = !false := rfl
        rw [hneg]
        simp only [condDev_not, mul_neg, integral_neg, Left.nonneg_neg_iff]
        exact le_total 0 _
      rcases hor with hpos | hpos
      · exact ⟨snocBool y' false, hasPosCorr_extend_snoc hm μ t y' hy' false hpos⟩
      · exact ⟨snocBool y' true, hasPosCorr_extend_snoc hm μ t y' hy' true hpos⟩
  obtain ⟨y', hy'⟩ := hex n (le_refl n)
  let y : Fin n → Bool := fun i ↦ if hi : i.1 < n then y' ⟨i.1, hi⟩ else false
  have hy_pos : ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → HasPosCorr hk μ y t :=
    fun k hk hk1 ↦ hy' k hk hk1
  exact ⟨y, hy_pos, integral_centeredExpHamming_le_of_hasPosCorr μ y t ht hy_pos⟩

/-! ### Uniform Boolean cube measure and Section 2.2.2 counting theorem -/

/-- Product of fair Bernoulli(`1 / 2`) probability measures on `Fin n → Bool`. -/
@[expose]
def uniformCubeMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦
    ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num⟩)

/-- Definitional unfolding of `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (n : ℕ) :
    uniformCubeMeasure n =
      Measure.pi (fun _ : Fin n ↦
        ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num⟩) :=
  rfl

/-- `uniformCubeMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUniformCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure n) := by
  rw [uniformCubeMeasure_def]
  infer_instance

/-- Every one-dimensional coordinate marginal of `uniformCubeMeasure n` is fair Bernoulli. -/
theorem coordMeasure_uniformCubeMeasure (n : ℕ) (i : Fin n) :
    coordMeasure (uniformCubeMeasure n) i =
      ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ := by
  rw [coordMeasure_def, uniformCubeMeasure_def, Measure.pi_map_eval]
  simp

/-- Every coordinate marginal of `uniformCubeMeasure n` assigns mass `1 / 2` to each bit. -/
@[simp]
theorem coordMeasure_uniformCubeMeasure_real (n : ℕ) (i : Fin n) (b : Bool) :
    (coordMeasure (uniformCubeMeasure n) i).real {b} = 1 / 2 := by
  rw [coordMeasure_uniformCubeMeasure]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton false) (Set.mem_singleton false) Bool.false_ne_true.symm]
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton true) Bool.false_ne_true (Set.mem_singleton true)]
    norm_num

private lemma fairBernoulli_singleton (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num⟩) {b} =
      (1 / 2 : ℝ≥0∞) := by
  have hhalf : (unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ℝ≥0∞) = 1 / 2 := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat, ← ENNReal.coe_div (by norm_num)]
    congr 1
  have hsymm : (unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) : ℝ≥0∞) = 1 / 2 := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat, ← ENNReal.coe_div (by norm_num)]
    congr 1
    apply NNReal.coe_injective
    simp
    norm_num
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton false) (Set.mem_singleton false) Bool.false_ne_true.symm, hhalf]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton true) Bool.false_ne_true (Set.mem_singleton true), hsymm]

/-- Each point of `Fin n → Bool` has measure `(1 / 2) ^ n` under `uniformCubeMeasure n`. -/
@[simp]
theorem uniformCubeMeasure_singleton (n : ℕ) (x : Fin n → Bool) :
    (uniformCubeMeasure n) {x} = (1 / 2 : ℝ≥0∞) ^ n := by
  have huniv : ({x} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ {x i}) := by
    ext y
    simp [funext_iff]
  rw [uniformCubeMeasure_def, huniv, Measure.pi_pi]
  simp_rw [fairBernoulli_singleton]
  simp

/-- Each point of `Fin n → Bool` has real measure `(1 / 2) ^ n` under `uniformCubeMeasure n`. -/
@[simp]
theorem uniformCubeMeasure_real_singleton (n : ℕ) (x : Fin n → Bool) :
    (uniformCubeMeasure n).real {x} = (1 / 2 : ℝ) ^ n := by
  rw [Measure.real_def, uniformCubeMeasure_singleton, ENNReal.toReal_pow]
  norm_num

/-- Prefix marginals of `uniformCubeMeasure n` are uniform Boolean cube measures. -/
@[simp]
theorem prefixMeasure_uniformCubeMeasure {n k : ℕ} (hkn : k ≤ n) :
    prefixMeasure hkn (uniformCubeMeasure n) = uniformCubeMeasure k := by
  ext s hs
  have hs_eq : s = ⋃ x' ∈ s.toFinite.toFinset, {x'} := by
    ext y
    simp
  have hdisj : (s.toFinite.toFinset : Set (Fin k → Bool)).PairwiseDisjoint
      (fun x' ↦ ({x'} : Set (Fin k → Bool))) := by
    intro x₁ _ x₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  rw [hs_eq, measure_biUnion_finset hdisj (fun x' _ ↦ measurableSet_singleton x'),
    measure_biUnion_finset hdisj (fun x' _ ↦ measurableSet_singleton x')]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [prefixMeasure_def, Measure.map_apply (measurable_prefixProj k n hkn)
    (measurableSet_singleton x'), uniformCubeMeasure_singleton, uniformCubeMeasure_def]
  let S : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn)
  have hpre : (prefixProj k n hkn) ⁻¹' {x'} =
      (S : Set (Fin n)).pi (fun j ↦ if hj : j.1 < k then {x' ⟨j.1, hj⟩} else Set.univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_map, Finset.mem_univ, Fin.coe_castLEEmb, true_and, S]
    constructor
    · rintro rfl j ⟨i, rfl⟩
      split_ifs with hj
      · rfl
      · exact False.elim (hj i.2)
    · intro hy
      ext i
      have hyi := hy (Fin.castLE hkn i) ⟨i, rfl⟩
      split_ifs at hyi with hj
      · exact hyi
      · exact False.elim (hj i.2)
  rw [hpre, Measure.pi_pi_finset, Finset.prod_map]
  trans (∏ _i : Fin k, (1 / 2 : ℝ≥0∞))
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hj
    · exact fairBernoulli_singleton _
    · exact False.elim (hj i.2)
  · rw [Finset.prod_const, Finset.card_fin]

/-- Conditional bit probabilities under `uniformCubeMeasure n` equal `1 / 2`. -/
@[simp]
theorem condProbBit_uniformCubeMeasure {n k : ℕ} (hk : k + 1 ≤ n)
    (x' : Fin k → Bool) (b : Bool) :
    condProbBit hk (uniformCubeMeasure n) x' b = 1 / 2 := by
  rw [condProbBit_def, prefixMeasure_uniformCubeMeasure, prefixMeasure_uniformCubeMeasure,
    uniformCubeMeasure_real_singleton, uniformCubeMeasure_real_singleton]
  have hne : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), pow_succ, mul_div_cancel_left₀ _ hne]

/-- Conditional deviations under `uniformCubeMeasure n` vanish identically. -/
@[simp]
theorem condDev_uniformCubeMeasure {n k : ℕ} (hk : k + 1 ≤ n)
    (x' : Fin k → Bool) (b : Bool) :
    condDev hk (uniformCubeMeasure n) x' b = 0 := by
  rw [condDev_def, condProbBit_uniformCubeMeasure, coordMeasure_uniformCubeMeasure_real, sub_self]

/-- Inductive error terms under `uniformCubeMeasure n` vanish identically. -/
@[simp]
theorem inductiveErrorTerm_uniformCubeMeasure {n k : ℕ} (hk : k + 1 ≤ n)
    (y : Fin n → Bool) (t : ℝ) :
    inductiveErrorTerm hk (uniformCubeMeasure n) y t = 0 := by
  rw [inductiveErrorTerm_def]
  simp

/-- Counterexample at `n = 3`, `t = 1` using `uniformCubeMeasure 3` showing that the unnumbered
theorem in Section 2.2.2 claims more vectors (`12`) than exist in `{0, 1}^3` (`8`). -/
theorem unnumbered_thm_sec2_2_2_counterexample :
    (∀ i : Fin 3, (coordMeasure (uniformCubeMeasure 3) i).real {false} = 1 / 2) ∧
    (∀ y : Fin 3 → Bool, ∃ C : ℝ, ∀ (k : ℕ) (hk : k + 1 ≤ 3), 1 ≤ k →
      Real.exp (((3 : ℝ) - k - 1) * (1 : ℝ) ^ 2) *
        |inductiveErrorTerm hk (uniformCubeMeasure 3) y 1| = C) ∧
    ¬ ∃ S : Finset (Fin 3 → Bool),
      S.card = 2 ^ (3 - Nat.ceil ((3 - 1 : ℚ) / 2)) *
        Nat.choose 3 (Nat.ceil ((3 - 1 : ℚ) / 2)) := by
  refine ⟨fun i ↦ coordMeasure_uniformCubeMeasure_real 3 i false, fun y ↦ ⟨0, fun k hk _ ↦ ?_⟩, ?_⟩
  · simp
  · rintro ⟨S, hS⟩
    have hceil : Nat.ceil ((3 - 1 : ℚ) / 2) = 1 := by norm_num
    rw [hceil] at hS
    have hval : 2 ^ (3 - 1) * Nat.choose 3 1 = 12 := by decide
    have hle : S.card ≤ Fintype.card (Fin 3 → Bool) := Finset.card_le_univ S
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    omega

private def prefixErrorIntegral {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y' : Fin k → Bool) (b : Bool) (t : ℝ) : ℝ :=
  ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hk) μ) x' y' t *
    condDev hk μ x' b ∂(prefixMeasure (Nat.le_of_succ_le hk) μ)

private def goodBit {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (t : ℝ) (y' : Fin k → Bool) : Bool :=
  if 0 ≤ prefixErrorIntegral hk μ y' false t then false else true

private lemma prefixErrorIntegral_goodBit_nonneg {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (t : ℝ) (y' : Fin k → Bool) :
    0 ≤ prefixErrorIntegral hk μ y' (goodBit hk μ t y') t := by
  rw [goodBit]
  split_ifs with h
  · exact h
  · have htf : (true : Bool) = !false := rfl
    have hneg : prefixErrorIntegral hk μ y' (!false) t =
        -prefixErrorIntegral hk μ y' false t := by
      rw [prefixErrorIntegral, prefixErrorIntegral]
      simp only [condDev_not, mul_neg, integral_neg]
    rw [htf, hneg]
    linarith

private lemma prefixErrorIntegral_not_goodBit_nonpos {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (t : ℝ) (y' : Fin k → Bool) :
    prefixErrorIntegral hk μ y' (!(goodBit hk μ t y')) t ≤ 0 := by
  have hflip : prefixErrorIntegral hk μ y' (!(goodBit hk μ t y')) t =
      -prefixErrorIntegral hk μ y' (goodBit hk μ t y') t := by
    rw [prefixErrorIntegral, prefixErrorIntegral]
    simp only [condDev_not, mul_neg, integral_neg]
  rw [hflip, neg_nonpos]
  exact prefixErrorIntegral_goodBit_nonneg hk μ t y'

private def buildPrefix {n : ℕ} (μ : Measure (Fin n → Bool)) (t : ℝ)
    (y₀ : Bool) (J : Finset ℕ) : (m : ℕ) → m ≤ n → (Fin m → Bool)
  | 0, _ => fun i ↦ Fin.elim0 i
  | k + 1, hk =>
    let y' := buildPrefix μ t y₀ J k (Nat.le_of_succ_le hk)
    if k = 0 then
      snocBool y' y₀
    else
      let b := if k ∈ J then goodBit hk μ t y' else !(goodBit hk μ t y')
      snocBool y' b

private lemma prefixProj_buildPrefix {n : ℕ} (μ : Measure (Fin n → Bool)) (t : ℝ)
    (y₀ : Bool) (J : Finset ℕ) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n),
      prefixProj k m hkm (buildPrefix μ t y₀ J m hm) =
        buildPrefix μ t y₀ J k (hkm.trans hm)
  | k, 0, hkm, hm => by
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    ext i
    exact Fin.elim0 i
  | k, m + 1, hkm, hm => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact prefixProj_le_refl hkm _
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hcomp : prefixProj k (m + 1) hkm (buildPrefix μ t y₀ J (m + 1) hm) =
          prefixProj k m hkm'
            (prefixProj m (m + 1) (Nat.le_succ m) (buildPrefix μ t y₀ J (m + 1) hm)) := by
        rw [prefixProj_prefixProj]
      rw [hcomp]
      have hsnoc : prefixProj m (m + 1) (Nat.le_succ m) (buildPrefix μ t y₀ J (m + 1) hm) =
          buildPrefix μ t y₀ J m (Nat.le_of_succ_le hm) := by
        dsimp [buildPrefix, snocBool]
        split_ifs <;> rw [prefixProj_snoc]
      rw [hsnoc]
      exact prefixProj_buildPrefix μ t y₀ J hkm' (Nat.le_of_succ_le hm)

private lemma buildPrefix_apply_zero {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (t : ℝ) (y₀ : Bool) (J : Finset ℕ) :
    buildPrefix μ t y₀ J n (le_refl n) ⟨0, hn⟩ = y₀ := by
  have hproj := congr_fun (prefixProj_buildPrefix μ t y₀ J hn (le_refl n)) ⟨0, Nat.lt_succ_self 0⟩
  have hcast : Fin.castLE hn (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = ⟨0, hn⟩ := rfl
  rw [prefixProj_apply, hcast] at hproj
  rw [hproj]
  dsimp [buildPrefix]
  exact snocBool_last _ y₀

private lemma buildPrefix_apply_of_one_le {n k : ℕ} (hk : k + 1 ≤ n) (hk1 : 1 ≤ k)
    (μ : Measure (Fin n → Bool)) (t : ℝ) (y₀ : Bool) (J : Finset ℕ) :
    buildPrefix μ t y₀ J n (le_refl n) ⟨k, hk⟩ =
      if k ∈ J then
        goodBit hk μ t (buildPrefix μ t y₀ J k (Nat.le_of_succ_le hk))
      else
        !(goodBit hk μ t (buildPrefix μ t y₀ J k (Nat.le_of_succ_le hk))) := by
  have hproj := congr_fun (prefixProj_buildPrefix μ t y₀ J hk (le_refl n)) (Fin.last k)
  have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := rfl
  rw [prefixProj_apply, hcast] at hproj
  rw [hproj]
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
  dsimp [buildPrefix]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h))]
  exact snocBool_last _ _

/-- Counting theorem for the inductive error bound: under equal `1 / 2` coordinate marginals and
level-wise proportional error magnitudes, at least
`2 * ∑ j ∈ Icc ⌈(n - 1) / 2⌉ (n - 1), Nat.choose (n - 1) j` vectors `y` satisfy the sub-Gaussian
concentration bound. -/
theorem exists_card_eq_two_mul_sum_choose_integral_centeredExpHamming_le {n : ℕ}
    (hn : 1 ≤ n) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : 0 < t)
    (hmarg : ∀ i : Fin n, (coordMeasure μ i).real {false} = 1 / 2)
    (hconst : ∀ y : Fin n → Bool, ∃ C : ℝ, ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k →
      Real.exp (((n : ℝ) - k - 1) * t ^ 2 / 2) * |inductiveErrorTerm hk μ y t| = C) :
    ∃ S : Finset (Fin n → Bool),
      S.card = 2 * ∑ j ∈ Finset.Icc (Nat.ceil ((n - 1 : ℚ) / 2)) (n - 1),
        Nat.choose (n - 1) j ∧
      ∀ y ∈ S, ∫ x, centeredExpHamming μ x y t ∂μ ≤ Real.exp (n * t ^ 2 / 2) := by
  let m : ℕ := Nat.ceil ((n - 1 : ℚ) / 2)
  let U : Finset ℕ := Finset.Ico 1 n
  let F : Finset (Finset ℕ) := U.powerset.filter (fun J ↦ m ≤ J.card)
  let T : Finset (Bool × Finset ℕ) := (Finset.univ : Finset Bool) ×ˢ F
  let f : Bool × Finset ℕ → Fin n → Bool :=
    fun p ↦ buildPrefix μ t p.1 p.2 n (le_refl n)
  have hinj : Set.InjOn f (T : Set (Bool × Finset ℕ)) := by
    rintro ⟨y₀₁, J₁⟩ hp₁ ⟨y₀₂, J₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_powerset, T, F, U] at hp₁ hp₂
    have hy₀ : y₀₁ = y₀₂ := by
      have h0 := congr_fun heq ⟨0, hn⟩
      change buildPrefix μ t y₀₁ J₁ n (le_refl n) ⟨0, hn⟩ =
        buildPrefix μ t y₀₂ J₂ n (le_refl n) ⟨0, hn⟩ at h0
      rwa [buildPrefix_apply_zero hn μ t y₀₁ J₁, buildPrefix_apply_zero hn μ t y₀₂ J₂] at h0
    have hJ : J₁ = J₂ := by
      ext k
      by_cases hk_mem : k ∈ Finset.Ico 1 n
      · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk_mem
        have hk_eq := congr_fun heq ⟨k, hk2⟩
        change buildPrefix μ t y₀₁ J₁ n (le_refl n) ⟨k, hk2⟩ =
          buildPrefix μ t y₀₂ J₂ n (le_refl n) ⟨k, hk2⟩ at hk_eq
        rw [buildPrefix_apply_of_one_le hk2 hk1 μ t y₀₁ J₁,
          buildPrefix_apply_of_one_le hk2 hk1 μ t y₀₂ J₂] at hk_eq
        have hpref1 : buildPrefix μ t y₀₁ J₁ k (Nat.le_of_succ_le hk2) =
            prefixProj k n (Nat.le_of_succ_le hk2) (f (y₀₁, J₁)) :=
          (prefixProj_buildPrefix μ t y₀₁ J₁ (Nat.le_of_succ_le hk2) (le_refl n)).symm
        have hpref2 : buildPrefix μ t y₀₂ J₂ k (Nat.le_of_succ_le hk2) =
            prefixProj k n (Nat.le_of_succ_le hk2) (f (y₀₂, J₂)) :=
          (prefixProj_buildPrefix μ t y₀₂ J₂ (Nat.le_of_succ_le hk2) (le_refl n)).symm
        have hpref : buildPrefix μ t y₀₁ J₁ k (Nat.le_of_succ_le hk2) =
            buildPrefix μ t y₀₂ J₂ k (Nat.le_of_succ_le hk2) := by
          rw [hpref1, hpref2, heq]
        rw [hpref] at hk_eq
        set gb := goodBit hk2 μ t (buildPrefix μ t y₀₂ J₂ k (Nat.le_of_succ_le hk2))
        cases hgb : gb <;> by_cases h1 : k ∈ J₁ <;> by_cases h2 : k ∈ J₂ <;>
          simp_all
      · constructor <;> intro hk
        · exact False.elim (hk_mem (hp₁.1 hk))
        · exact False.elim (hk_mem (hp₂.1 hk))
    exact Prod.ext hy₀ hJ
  have hUcard : U.card = n - 1 := Nat.card_Ico 1 n
  have hm_le : m ≤ n - 1 := by
    rw [Nat.ceil_le]
    have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hnonneg : (0 : ℚ) ≤ (n : ℚ) - 1 := by
      have hn' : (1 : ℚ) ≤ (n : ℚ) := Nat.one_le_cast.mpr hn
      linarith
    rw [hcast]
    linarith
  have hF_eq : F = (Finset.Icc m (n - 1)).biUnion (fun j ↦ U.powersetCard j) := by
    ext J
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hJU, hmJ⟩
      exact ⟨J.card, ⟨hmJ, (Finset.card_le_card hJU).trans_eq hUcard⟩, hJU, rfl⟩
    · rintro ⟨j, ⟨hmj, _⟩, hJU, rfl⟩
      exact ⟨hJU, hmj⟩
  have hF_disj : (Finset.Icc m (n - 1) : Set ℕ).PairwiseDisjoint (fun j ↦ U.powersetCard j) := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro J hJ1 hJ2
    rw [Finset.mem_powersetCard] at hJ1 hJ2
    exact hne (hJ1.2.symm.trans hJ2.2)
  have hF_card : F.card = ∑ j ∈ Finset.Icc m (n - 1), Nat.choose (n - 1) j := by
    rw [hF_eq, Finset.card_biUnion hF_disj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, hUcard]
  refine ⟨T.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      hF_card]
  · intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨⟨y₀, J⟩, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_powerset, T, F, U] at hp
    rcases hp with ⟨hJU, hmJ⟩
    obtain ⟨C, hC⟩ := hconst (f (y₀, J))
    have hsum_le : weightedInductiveErrorSum n μ (f (y₀, J)) t ≤ 0 := by
      have hterm_eq : ∀ (k : ℕ) (hk : k + 1 ≤ n) (hk1 : 1 ≤ k),
          Real.exp (((n : ℝ) - k - 1) * t ^ 2 / 2) * inductiveErrorTerm hk μ (f (y₀, J)) t =
            if k ∈ J then -C else C := by
        intro k hk hk1
        have hC_eq := hC k hk hk1
        have hpref : prefixProj k n (Nat.le_of_succ_le hk) (f (y₀, J)) =
            buildPrefix μ t y₀ J k (Nat.le_of_succ_le hk) :=
          prefixProj_buildPrefix μ t y₀ J (Nat.le_of_succ_le hk) (le_refl n)
        have hbit : f (y₀, J) ⟨k, hk⟩ =
            if k ∈ J then goodBit hk μ t (buildPrefix μ t y₀ J k (Nat.le_of_succ_le hk))
            else !(goodBit hk μ t (buildPrefix μ t y₀ J k (Nat.le_of_succ_le hk))) :=
          buildPrefix_apply_of_one_le hk hk1 μ t y₀ J
        by_cases hkJ : k ∈ J
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkJ))]
          have herr_nonpos : inductiveErrorTerm hk μ (f (y₀, J)) t ≤ 0 := by
            rw [inductiveErrorTerm_nonpos_iff hk μ (f (y₀, J)) t ht]
            change 0 ≤ prefixErrorIntegral hk μ
              (prefixProj k n (Nat.le_of_succ_le hk) (f (y₀, J)))
              (f (y₀, J) ⟨k, hk⟩) t
            rw [hpref, hbit, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkJ))]
            exact prefixErrorIntegral_goodBit_nonneg hk μ t _
          rw [abs_of_nonpos herr_nonpos] at hC_eq
          linarith
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkJ h))]
          have herr_nonneg : 0 ≤ inductiveErrorTerm hk μ (f (y₀, J)) t := by
            rw [inductiveErrorTerm_nonneg_iff hk μ (f (y₀, J)) t ht]
            change prefixErrorIntegral hk μ
              (prefixProj k n (Nat.le_of_succ_le hk) (f (y₀, J)))
              (f (y₀, J) ⟨k, hk⟩) t ≤ 0
            rw [hpref, hbit, ite_eq_right_iff.mpr (fun h ↦ False.elim (hkJ h))]
            exact prefixErrorIntegral_not_goodBit_nonpos hk μ t _
          rw [abs_of_nonneg herr_nonneg] at hC_eq
          exact hC_eq
      rw [weightedInductiveErrorSum_def]
      have hsum_eq :
          (∑ k ∈ (Finset.Ico 1 n).attach,
              Real.exp (((n : ℝ) - k.1 - 1) * t ^ 2 / 2) *
                inductiveErrorTerm (Finset.mem_Ico.mp k.2).2 μ (f (y₀, J)) t) =
            ∑ k ∈ Finset.Ico 1 n, if k ∈ J then -C else C := by
        rw [← Finset.sum_attach (Finset.Ico 1 n)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp k.2
        exact hterm_eq k.1 hk2 hk1
      rw [hsum_eq]
      have hfilt1 : (Finset.Ico 1 n).filter (· ∈ J) = J := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hJU h, h⟩⟩
      have hsplit : (∑ k ∈ Finset.Ico 1 n, if k ∈ J then -C else C) =
          (((n - 1 : ℕ) : ℝ) - 2 * (J.card : ℝ)) * C := by
        rw [Finset.sum_ite, hfilt1, Finset.filter_notMem_eq_sdiff, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hsdiff : ((Finset.Ico 1 n \ J).card : ℝ) = ((n - 1 : ℕ) : ℝ) - (J.card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hJU, hUcard,
            Nat.cast_sub ((Finset.card_le_card hJU).trans_eq hUcard)]
        rw [hsdiff]
        ring
      rw [hsplit]
      rcases eq_or_lt_of_le hn with rfl | hn_gt
      · have hJ0 : J = ∅ := Finset.subset_empty.mp hJU
        simp [hJ0]
      · have hk2 : 1 + 1 ≤ n := hn_gt
        have hC_nonneg : 0 ≤ C := by
          rw [← hC 1 hk2 le_rfl]
          exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        have hm_rat : ((n - 1 : ℕ) : ℚ) ≤ 2 * (J.card : ℚ) := by
          have hm1 : (n - 1 : ℚ) / 2 ≤ (m : ℚ) := Nat.le_ceil _
          have hm2 : (m : ℚ) ≤ (J.card : ℚ) := Nat.cast_le.mpr hmJ
          have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one]
          linarith
        have hm_real : ((n - 1 : ℕ) : ℝ) ≤ 2 * (J.card : ℝ) := by
          exact_mod_cast hm_rat
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm_real) hC_nonneg
    linarith [integral_centeredExpHamming_le μ (f (y₀, J)) t, hsum_le]

/-- Corollary of the repaired Section 2.2.2 counting theorem: at least `2 ^ (n - 1)` vectors
`y` satisfy the sub-Gaussian concentration bound. -/
theorem exists_card_ge_two_pow_sub_one_integral_centeredExpHamming_le {n : ℕ}
    (hn : 1 ≤ n) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : 0 < t)
    (hmarg : ∀ i : Fin n, (coordMeasure μ i).real {false} = 1 / 2)
    (hconst : ∀ y : Fin n → Bool, ∃ C : ℝ, ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k →
      Real.exp (((n : ℝ) - k - 1) * t ^ 2 / 2) * |inductiveErrorTerm hk μ y t| = C) :
    ∃ S : Finset (Fin n → Bool),
      2 ^ (n - 1) ≤ S.card ∧
      ∀ y ∈ S, ∫ x, centeredExpHamming μ x y t ∂μ ≤ Real.exp (n * t ^ 2 / 2) := by
  obtain ⟨S, hcard, hbound⟩ :=
    exists_card_eq_two_mul_sum_choose_integral_centeredExpHamming_le hn μ t ht hmarg hconst
  refine ⟨S, ?_, hbound⟩
  rw [hcard]
  set d : ℕ := n - 1
  set m : ℕ := Nat.ceil ((n - 1 : ℚ) / 2)
  have hcast : ((d : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hdiv : d ≤ 2 * ((d + 1) / 2) := by omega
  have hm_div : m ≤ (d + 1) / 2 := by
    rw [Nat.ceil_le, ← hcast]
    have hq : (d : ℚ) ≤ 2 * (((d + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hdiv
    linarith
  have h2m : 2 * m ≤ d + 1 := by omega
  let S₁ := (Finset.range (d + 1)).filter (fun j ↦ m ≤ j)
  let S₂ := (Finset.range (d + 1)).filter (fun j ↦ ¬ m ≤ j)
  have hS₁ : S₁ = Finset.Icc m d := by
    ext j
    simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have hS₂_le : ∑ j ∈ S₂, Nat.choose d j ≤ ∑ j ∈ Finset.Icc m d, Nat.choose d j := by
    refine Finset.sum_le_sum_of_injOn (fun j ↦ d - j) ?_ ?_ ?_ (fun _ _ _ ↦ Nat.zero_le _)
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · rw [Finset.image_subset_iff]
      intro j hj
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega : j ≤ d)).symm.le
  have hbin : ∑ j ∈ Finset.range (d + 1), Nat.choose d j = 2 ^ d := Nat.sum_range_choose d
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
    (fun j ↦ m ≤ j) (fun j ↦ Nat.choose d j)
  change ∑ j ∈ S₁, Nat.choose d j + ∑ j ∈ S₂, Nat.choose d j =
    ∑ j ∈ Finset.range (d + 1), Nat.choose d j at hsplit
  rw [hS₁, hbin] at hsplit
  omega

end Papers.arxiv_2408_02540

end
