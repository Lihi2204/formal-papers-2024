module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vorashil Farzaliyev, "Expansions of real
   numbers in non-integer bases and charaterisation of Lazy expansion of 1", arXiv:2412.10378
   (v1), https://arxiv.org/abs/2412.10378v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10378.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Word Swaps of Length 3 and 4 and Uncountability in the Golden Ratio Base

Formalization of Chapter 2 Section 2.2 ("Replacing words of length $n$") and Chapter 3
("Set of expansion of a given $x$ with the base of golden ratio") of Farzaliyev
(`arXiv:2412.10378v1`) under standard Lean axioms.

## Main declarations

* `swapBlock3`: block replacement swapping `(1, 0, 0)` and `(0, 1, 1)` at indices `k, k + 1, k + 2`.
* `lemma2_1`: invariance of `evalBeta Real.goldenRatio` under `swapBlock3`.
* `word3_100_eq_011_iff`, `word3_010_ne_101`, `word3_001_ne_110`,
  `word4_1000_eq_0111_iff`, `existsUnique_tribonacci_root`, `word4_0100_ne_1011`,
  `word4_0010_ne_1101`, `word4_0001_ne_1110`, `word4_1100_ne_0011`, `word4_1010_ne_0101`,
  `word4_1001_ne_0110`: polynomial root characterizations on `(1, 2)` for all complementary
  word swaps of lengths 3 and 4.
* `fairCoinDigitMeasure`, `fairCoinMeasure`: fair Bernoulli(`1/2`) coin-toss probability measures
  on `Fin 2` and `ℕ → Fin 2`.
* `blockSwapEvent`, `fairCoinMeasure_blockSwapEvent`, `iIndepSet_blockSwapEvent`, `lemma3_1`:
  independence and Borel–Cantelli almost-sure occurrence of infinitely many `100` or `011`
  blocks.
* `swappableBlockIdx`, `embedGoldenSwap`, `lemma3_2_of_infinitely_many`, `lemma3_2_ae`:
  injective embedding of `{0, 1}^ℕ` into
  `betaExpansionSet Real.goldenRatio (evalBeta Real.goldenRatio a)` and almost-sure
  uncountability of golden-ratio expansions.

## Source correspondence

* `main.tex` (`arXiv:2412.10378v1`):
  * Chapter 2, Section 2.2 (lines 426–448) — `swapBlock3`, `lemma2_1`.
  * Chapter 2, Section 2.2 (lines 450–530) — `word3_100_eq_011_iff`, `word3_010_ne_101`,
    `word3_001_ne_110`, `word4_1000_eq_0111_iff`, `existsUnique_tribonacci_root`,
    `word4_0100_ne_1011`, `word4_0010_ne_1101`, `word4_0001_ne_1110`, `word4_1100_ne_0011`,
    `word4_1010_ne_0101`, `word4_1001_ne_0110`.
  * Chapter 3 (lines 531–550) — `fairCoinDigitMeasure`, `fairCoinMeasure`, `blockSwapEvent`,
    `fairCoinMeasure_blockSwapEvent`, `iIndepSet_blockSwapEvent`, `lemma3_1`.
  * Chapter 3 (lines 552–574) — `swappableBlockIdx`, `embedGoldenSwap`,
    `lemma3_2_of_infinitely_many`, `lemma3_2_ae`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Chapter 6 notes.
-/

@[expose] public section

namespace Papers.arxiv_2412_10378

/-! ### Chapter 2, Section 2.2: Word swaps of length 3 and 4 -/

/-- Predicate asserting that the length-3 block `(a k, a (k + 1), a (k + 2))` is either
`(1, 0, 0)` or `(0, 1, 1)`. -/
def IsSwappableBlock3 (a : ℕ → Fin 2) (k : ℕ) : Prop :=
  (a k = 1 ∧ a (k + 1) = 0 ∧ a (k + 2) = 0) ∨
    (a k = 0 ∧ a (k + 1) = 1 ∧ a (k + 2) = 1)

/-- Decidability of `IsSwappableBlock3`. -/
local instance instDecidableIsSwappableBlock3 (a : ℕ → Fin 2) (k : ℕ) :
    Decidable (IsSwappableBlock3 a k) := by
  unfold IsSwappableBlock3
  infer_instance

/-- Replace `(a k, a (k + 1), a (k + 2)) = (1, 0, 0)` with `(0, 1, 1)` and `(0, 1, 1)` with
`(1, 0, 0)`, leaving `a` unchanged otherwise. -/
def swapBlock3 (a : ℕ → Fin 2) (k : ℕ) : ℕ → Fin 2 :=
  if IsSwappableBlock3 a k then
    fun n ↦ if n = k ∨ n = k + 1 ∨ n = k + 2 then 1 - a n else a n
  else
    a

/-- Unfolding lemma for `swapBlock3`. -/
theorem swapBlock3_def (a : ℕ → Fin 2) (k : ℕ) :
    swapBlock3 a k =
      if IsSwappableBlock3 a k then
        fun n ↦ if n = k ∨ n = k + 1 ∨ n = k + 2 then 1 - a n else a n
      else
        a :=
  rfl

/-- `swapBlock3` leaves digits outside `{k, k + 1, k + 2}` unchanged. -/
theorem swapBlock3_of_ne (a : ℕ → Fin 2) (k n : ℕ)
    (h0 : n ≠ k) (h1 : n ≠ k + 1) (h2 : n ≠ k + 2) :
    swapBlock3 a k n = a n := by
  rw [swapBlock3_def, ite_apply]
  split_ifs with _ hidx
  · omega
  · rfl
  · rfl

/-- `swapBlock3` leaves `a` unchanged when `(a k, a (k + 1), a (k + 2))` is not swappable. -/
theorem swapBlock3_of_not_swappable {a : ℕ → Fin 2} {k : ℕ} (h : ¬ IsSwappableBlock3 a k) :
    swapBlock3 a k = a := by
  rw [swapBlock3_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Reciprocal identity `φ⁻¹ = (φ ^ 2)⁻¹ + (φ ^ 3)⁻¹` for the golden ratio `φ`. -/
theorem goldenRatio_inv_eq :
    Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ + (Real.goldenRatio ^ 3)⁻¹ := by
  have hgen (x : ℝ) (hx0 : x ≠ 0) (hxsq : x ^ 2 = x + 1) :
      x⁻¹ = (x ^ 2)⁻¹ + (x ^ 3)⁻¹ := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
    field_simp
    linear_combination hxsq
  exact hgen Real.goldenRatio Real.goldenRatio_ne_zero Real.goldenRatio_sq

/-- Value of `evalBeta Real.goldenRatio` is preserved under swapping `(1, 0, 0)` and
`(0, 1, 1)` at any position `k` (Chapter 2, Section 2.2, Lemma 2.1). -/
theorem lemma2_1 (a : ℕ → Fin 2) (k : ℕ) :
    evalBeta Real.goldenRatio (swapBlock3 a k) = evalBeta Real.goldenRatio a := by
  by_cases hswap : IsSwappableBlock3 a k
  · set φ : ℝ := Real.goldenRatio
    have hφ : 1 < φ := Real.one_lt_goldenRatio
    have hinv : φ⁻¹ = (φ ^ 2)⁻¹ + (φ ^ 3)⁻¹ := goldenRatio_inv_eq
    have hdecomp (b : ℕ → Fin 2) :
        evalBeta φ b =
          (∑ i ∈ Finset.range k, (b i : ℝ) * (φ ^ (i + 1))⁻¹) +
            (φ ^ k)⁻¹ * (((b k : ℝ) * (φ ^ 1)⁻¹ + (b (k + 1) : ℝ) * (φ ^ 2)⁻¹ +
              (b (k + 2) : ℝ) * (φ ^ 3)⁻¹) +
              (φ ^ 3)⁻¹ * evalBeta φ (fun j ↦ b (k + (3 + j)))) := by
      rw [evalBeta_eq_add_tail hφ b k, evalBeta_eq_add_tail hφ (fun i ↦ b (k + i)) 3]
      congr 2
      have hsum3 : (∑ i ∈ Finset.range 3, (b (k + i) : ℝ) * (φ ^ (i + 1))⁻¹) =
          (b k : ℝ) * (φ ^ 1)⁻¹ + (b (k + 1) : ℝ) * (φ ^ 2)⁻¹ +
            (b (k + 2) : ℝ) * (φ ^ 3)⁻¹ := by
        simp [Finset.sum_range_succ, add_assoc]
      rw [hsum3]
    rw [hdecomp (swapBlock3 a k), hdecomp a]
    have hpref :
        (∑ i ∈ Finset.range k, (swapBlock3 a k i : ℝ) * (φ ^ (i + 1))⁻¹) =
          (∑ i ∈ Finset.range k, (a i : ℝ) * (φ ^ (i + 1))⁻¹) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [swapBlock3_of_ne a k i (by omega) (by omega) (by omega)]
    have htail :
        evalBeta φ (fun j ↦ swapBlock3 a k (k + (3 + j))) =
          evalBeta φ (fun j ↦ a (k + (3 + j))) := by
      congr 1 with j
      rw [swapBlock3_of_ne a k (k + (3 + j)) (by omega) (by omega) (by omega)]
    have hb0 : swapBlock3 a k k = 1 - a k := by
      simp [swapBlock3_def, hswap]
    have hb1 : swapBlock3 a k (k + 1) = 1 - a (k + 1) := by
      simp [swapBlock3_def, hswap]
    have hb2 : swapBlock3 a k (k + 2) = 1 - a (k + 2) := by
      simp [swapBlock3_def, hswap]
    have hmid :
        (swapBlock3 a k k : ℝ) * (φ ^ 1)⁻¹ +
          (swapBlock3 a k (k + 1) : ℝ) * (φ ^ 2)⁻¹ +
          (swapBlock3 a k (k + 2) : ℝ) * (φ ^ 3)⁻¹ =
        (a k : ℝ) * (φ ^ 1)⁻¹ +
          (a (k + 1) : ℝ) * (φ ^ 2)⁻¹ +
          (a (k + 2) : ℝ) * (φ ^ 3)⁻¹ := by
      rw [hb0, hb1, hb2]
      rcases hswap with ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩ <;>
        simp [ha0, ha1, ha2] <;> linarith [hinv]
    rw [hpref, htail, hmid]
  · rw [swapBlock3_of_not_swappable hswap]

/-! #### Complementary length-3 word swaps on `(1, 2)` -/

/-- Word swap `100_β = 011_β` holds on `(1, 2)` if and only if `β` is the golden ratio. -/
theorem word3_100_eq_011_iff {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 1)⁻¹ = (β ^ 2)⁻¹ + (β ^ 3)⁻¹ ↔ β = Real.goldenRatio := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  have hpoly : (β ^ 1)⁻¹ = (β ^ 2)⁻¹ + (β ^ 3)⁻¹ ↔ β ^ 2 - β - 1 = 0 := by
    constructor
    · intro h
      have hmul : β ^ 2 = β + 1 := by
        field_simp at h
        linarith
      linarith
    · intro h
      field_simp
      linarith
  rw [hpoly]
  constructor
  · intro h
    have hfac : (β - Real.goldenRatio) * (β - Real.goldenConj) = 0 := by
      have hsum : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
      have hprod : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
      nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hconj : Real.goldenConj < 0 := Real.goldenConj_neg
      linarith [hβ.1]
  · rintro rfl
    linarith [Real.goldenRatio_sq]

/-- Word swap `010_β = 101_β` has no nonzero real solution `β` since `β ^ 2 - β + 1 > 0`. -/
theorem word3_010_ne_101 {β : ℝ} (hβ : β ≠ 0) :
    (β ^ 2)⁻¹ ≠ (β ^ 1)⁻¹ + (β ^ 3)⁻¹ := by
  intro h
  have hmul : β = β ^ 2 + 1 := by
    field_simp at h
    linarith
  nlinarith [sq_nonneg (β - 1 / 2)]

/-- Word swap `001_β = 110_β` has no solution `β ∈ (1, 2)` since `β ^ 2 + β - 1 > 1`. -/
theorem word3_001_ne_110 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 3)⁻¹ ≠ (β ^ 1)⁻¹ + (β ^ 2)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  have hmul : 1 = β ^ 2 + β := by
    field_simp at h
    linarith
  nlinarith [hβ.1]

/-! #### Complementary length-4 word swaps on `(1, 2)` -/

/-- Word swap `1000_β = 0111_β` holds on `(1, 2)` if and only if `β ^ 3 - β ^ 2 - β - 1 = 0`. -/
theorem word4_1000_eq_0111_iff {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 1)⁻¹ = (β ^ 2)⁻¹ + (β ^ 3)⁻¹ + (β ^ 4)⁻¹ ↔ β ^ 3 - β ^ 2 - β - 1 = 0 := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  constructor
  · intro h
    have hmul : β ^ 3 = β ^ 2 + β + 1 := by
      field_simp at h
      linarith
    linarith
  · intro h
    field_simp
    linarith

/-- There exists a unique root `β ∈ (1, 2)` of the tribonacci polynomial `β ^ 3 - β ^ 2 - β - 1`. -/
theorem existsUnique_tribonacci_root :
    ∃! β ∈ Set.Ioo (1 : ℝ) 2, β ^ 3 - β ^ 2 - β - 1 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - x - 1
  have hf_cont : Continuous f := by fun_prop
  have hf1 : f 1 ≤ 0 := by norm_num [f]
  have hf2 : 0 ≤ f 2 := by norm_num [f]
  have hivt := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn
  rcases hivt ⟨hf1, hf2⟩ with ⟨β, hβ_mem, hβ_root⟩
  have hβ1 : β ≠ 1 := by
    rintro rfl
    norm_num [f] at hβ_root
  have hβ2 : β ≠ 2 := by
    rintro rfl
    norm_num [f] at hβ_root
  have hβ_ioo : β ∈ Set.Ioo (1 : ℝ) 2 :=
    ⟨lt_of_le_of_ne hβ_mem.1 (Ne.symm hβ1), lt_of_le_of_ne hβ_mem.2 hβ2⟩
  refine ⟨β, ⟨hβ_ioo, hβ_root⟩, ?_⟩
  rintro x ⟨hx_ioo, hx_root⟩
  have hx_root' : f x = 0 := hx_root
  have hdiff :
      (x - β) * (x ^ 2 + x * β + β ^ 2 - x - β - 1) = f x - f β := by
    dsimp [f]
    ring
  rw [hx_root', hβ_root, sub_self] at hdiff
  rcases mul_eq_zero.mp hdiff with hxb | hpos
  · exact sub_eq_zero.mp hxb
  · exfalso
    have hx1 : 1 < x := hx_ioo.1
    have hβ1' : 1 < β := hβ_ioo.1
    nlinarith

/-- Word swap `0100_β = 1011_β` has no solution `β ∈ (1, 2)` since `β ^ 3 - β ^ 2 + β + 1 > 0`. -/
theorem word4_0100_ne_1011 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 2)⁻¹ ≠ (β ^ 1)⁻¹ + (β ^ 3)⁻¹ + (β ^ 4)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  have hmul : β ^ 2 = β ^ 3 + β + 1 := by
    field_simp at h
    linarith
  nlinarith [hβ.1]

/-- Word swap `0010_β = 1101_β` has no solution `β ∈ (1, 2)` since `β ^ 3 + β ^ 2 - β + 1 > 0`. -/
theorem word4_0010_ne_1101 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 3)⁻¹ ≠ (β ^ 1)⁻¹ + (β ^ 2)⁻¹ + (β ^ 4)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  have hmul : β = β ^ 3 + β ^ 2 + 1 := by
    field_simp at h
    linarith
  nlinarith [hβ.1]

/-- Word swap `0001_β = 1110_β` has no solution `β ∈ (1, 2)` since `β ^ 3 + β ^ 2 + β - 1 > 0`. -/
theorem word4_0001_ne_1110 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 4)⁻¹ ≠ (β ^ 1)⁻¹ + (β ^ 2)⁻¹ + (β ^ 3)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  have hmul : 1 = β ^ 3 + β ^ 2 + β := by
    field_simp at h
    linarith
  nlinarith [hβ.1]

/-- Word swap `1100_β = 0011_β` has no solution `β ∈ (1, 2)` since `β ^ 3 + β ^ 2 - β - 1 > 0`. -/
theorem word4_1100_ne_0011 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 1)⁻¹ + (β ^ 2)⁻¹ ≠ (β ^ 3)⁻¹ + (β ^ 4)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  have hmul : β ^ 3 + β ^ 2 = β + 1 := by
    field_simp at h
    linarith
  nlinarith [hβ.1]

/-- Word swap `1010_β = 0101_β` has no solution `β ∈ (1, 2)` since `β ^ 3 - β ^ 2 + β - 1 > 0`. -/
theorem word4_1010_ne_0101 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 1)⁻¹ + (β ^ 3)⁻¹ ≠ (β ^ 2)⁻¹ + (β ^ 4)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  field_simp at h
  linarith [h, hβ.1]

/-- Word swap `1001_β = 0110_β` has no solution `β ∈ (1, 2)` since `β ^ 3 - β ^ 2 - β + 1 > 0`. -/
theorem word4_1001_ne_0110 {β : ℝ} (hβ : β ∈ Set.Ioo (1 : ℝ) 2) :
    (β ^ 1)⁻¹ + (β ^ 4)⁻¹ ≠ (β ^ 2)⁻¹ + (β ^ 3)⁻¹ := by
  have hβ0 : β ≠ 0 := by linarith [hβ.1]
  intro h
  have hmul : β ^ 3 + 1 = β ^ 2 + β := by
    field_simp at h
    linarith
  nlinarith [hβ.1, sq_nonneg (β - 1)]

/-! ### Chapter 3: Set of expansions in base golden ratio -/

/-- Fair coin-toss probability measure `(1/2) δ₀ + (1/2) δ₁` on `Fin 2`. -/
noncomputable def fairCoinDigitMeasure : MeasureTheory.Measure (Fin 2) :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac 0 +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac 1

/-- `fairCoinDigitMeasure` is a probability measure on `Fin 2`. -/
local instance instIsProbabilityMeasureFairCoinDigit :
    MeasureTheory.IsProbabilityMeasure fairCoinDigitMeasure where
  measure_univ := by
    rw [fairCoinDigitMeasure, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Measure of `{0}` under `fairCoinDigitMeasure` is `1 / 2`. -/
@[simp]
theorem fairCoinDigitMeasure_singleton_zero :
    fairCoinDigitMeasure ({0} : Set (Fin 2)) = 1 / 2 := by
  simp [fairCoinDigitMeasure]

/-- Measure of `{1}` under `fairCoinDigitMeasure` is `1 / 2`. -/
@[simp]
theorem fairCoinDigitMeasure_singleton_one :
    fairCoinDigitMeasure ({1} : Set (Fin 2)) = 1 / 2 := by
  simp [fairCoinDigitMeasure]

/-- Product fair coin-toss probability measure on `ℕ → Fin 2`. -/
noncomputable def fairCoinMeasure : MeasureTheory.Measure (ℕ → Fin 2) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ fairCoinDigitMeasure)

/-- `fairCoinMeasure` is a probability measure on `ℕ → Fin 2`. -/
local instance instIsProbabilityMeasureFairCoin :
    MeasureTheory.IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure]
  infer_instance

private lemma ennreal_half_cube :
    (1 / 2 : ENNReal) * ((1 / 2 : ENNReal) * (1 / 2 : ENNReal)) = 1 / 8 := by
  rw [one_div, one_div,
    ← ENNReal.mul_inv (a := 2) (b := 2) (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.mul_inv (a := 2) (b := 2 * 2) (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma ennreal_two_mul_eighth :
    (2 : ENNReal) * (1 / 8 : ENNReal) = 1 / 4 := by
  rw [one_div, one_div, show (8 : ENNReal) = 2 * 4 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- The event `E_m` that the `m`-th consecutive length-3 block `(a (3*m), a (3*m + 1), a (3*m + 2))`
is either `(1, 0, 0)` or `(0, 1, 1)`. -/
def blockSwapEvent (m : ℕ) : Set (ℕ → Fin 2) :=
  {a | (a (3 * m) = 1 ∧ a (3 * m + 1) = 0 ∧ a (3 * m + 2) = 0) ∨
       (a (3 * m) = 0 ∧ a (3 * m + 1) = 1 ∧ a (3 * m + 2) = 1)}

/-- Coordinate index triple `{3 * m, 3 * m + 1, 3 * m + 2}` of the `m`-th length-3 block. -/
private def blockIndices (m : ℕ) : Finset ℕ :=
  {3 * m, 3 * m + 1, 3 * m + 2}

private lemma disjoint_blockIndices {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (blockIndices m₁) (blockIndices m₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [blockIndices, Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
  omega

/-- Single-pattern cylinder event for block `m`: `(1, 0, 0)` when `b = 0`,
`(0, 1, 1)` when `b = 1`. -/
private def blockAtomEvent (m : ℕ) (b : Fin 2) : Set (ℕ → Fin 2) :=
  if b = 0 then
    {a | a (3 * m) = 1 ∧ a (3 * m + 1) = 0 ∧ a (3 * m + 2) = 0}
  else
    {a | a (3 * m) = 0 ∧ a (3 * m + 1) = 1 ∧ a (3 * m + 2) = 1}

private def blockAtomTarget (m : ℕ) (b : Fin 2) (i : ℕ) : Set (Fin 2) :=
  if b = 0 then
    if i = 3 * m then {1} else {0}
  else
    if i = 3 * m then {0} else {1}

private lemma blockAtomEvent_eq_pi (m : ℕ) (b : Fin 2) :
    blockAtomEvent m b = Set.pi (blockIndices m) (blockAtomTarget m b) := by
  ext a
  rw [Set.mem_pi]
  simp only [blockIndices, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  fin_cases b
  · simp [blockAtomEvent, blockAtomTarget]
  · simp [blockAtomEvent, blockAtomTarget]

private lemma measurableSet_blockAtomEvent (m : ℕ) (b : Fin 2) :
    MeasurableSet (blockAtomEvent m b) := by
  rw [blockAtomEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma measurableSet_blockSwapEvent (m : ℕ) :
    MeasurableSet (blockSwapEvent m) := by
  have heq : blockSwapEvent m = blockAtomEvent m 0 ∪ blockAtomEvent m 1 := by
    ext a
    simp [blockSwapEvent, blockAtomEvent]
  rw [heq]
  exact (measurableSet_blockAtomEvent m 0).union (measurableSet_blockAtomEvent m 1)

private lemma fairCoinMeasure_blockAtomEvent (m : ℕ) (b : Fin 2) :
    fairCoinMeasure (blockAtomEvent m b) = 1 / 8 := by
  rw [blockAtomEvent_eq_pi, fairCoinMeasure, MeasureTheory.Measure.infinitePi_pi]
  · have hnot0 : 3 * m ∉ ({3 * m + 1, 3 * m + 2} : Finset ℕ) := by simp
    have hnot1 : 3 * m + 1 ∉ ({3 * m + 2} : Finset ℕ) := by simp
    have h1 : 3 * m + 1 ≠ 3 * m := by omega
    have h2 : 3 * m + 2 ≠ 3 * m := by omega
    fin_cases b
    · simp only [blockIndices]
      rw [Finset.prod_insert hnot0, Finset.prod_insert hnot1, Finset.prod_singleton]
      simp only [blockAtomTarget, Fin.zero_eta, ↓reduceIte, h1, h2,
        fairCoinDigitMeasure_singleton_one, fairCoinDigitMeasure_singleton_zero]
      exact ennreal_half_cube
    · simp only [blockIndices]
      rw [Finset.prod_insert hnot0, Finset.prod_insert hnot1, Finset.prod_singleton]
      simp only [blockAtomTarget, Fin.mk_one, one_ne_zero, ↓reduceIte, h1, h2,
        fairCoinDigitMeasure_singleton_zero, fairCoinDigitMeasure_singleton_one]
      exact ennreal_half_cube
  · intro _ _
    exact MeasurableSet.of_discrete

/-- Each block event `blockSwapEvent m` has probability `1 / 4` under `fairCoinMeasure`. -/
theorem fairCoinMeasure_blockSwapEvent (m : ℕ) :
    fairCoinMeasure (blockSwapEvent m) = 1 / 4 := by
  have heq : blockSwapEvent m = blockAtomEvent m 0 ∪ blockAtomEvent m 1 := by
    ext a
    simp [blockSwapEvent, blockAtomEvent]
  have hdisj : Disjoint (blockAtomEvent m 0) (blockAtomEvent m 1) := by
    rw [Set.disjoint_left]
    intro a ha0 ha1
    change a (3 * m) = 1 ∧ a (3 * m + 1) = 0 ∧ a (3 * m + 2) = 0 at ha0
    change a (3 * m) = 0 ∧ a (3 * m + 1) = 1 ∧ a (3 * m + 2) = 1 at ha1
    rw [ha0.1] at ha1
    exact one_ne_zero ha1.1
  rw [heq, MeasureTheory.measure_union hdisj (measurableSet_blockAtomEvent m 1),
    fairCoinMeasure_blockAtomEvent m 0, fairCoinMeasure_blockAtomEvent m 1,
    ← two_mul, ennreal_two_mul_eighth]

private lemma fairCoinMeasure_biInter_blockAtomEvent (S : Finset ℕ) (f : ℕ → Fin 2) :
    fairCoinMeasure (⋂ m ∈ S, blockAtomEvent m (f m)) = (1 / 8 : ENNReal) ^ S.card := by
  have heq : (⋂ m ∈ S, blockAtomEvent m (f m)) =
      Set.pi (S.biUnion blockIndices) (fun i ↦ blockAtomTarget (i / 3) (f (i / 3)) i) := by
    ext a
    simp only [Set.mem_iInter, blockAtomEvent_eq_pi, Set.mem_pi, Finset.mem_coe,
      Finset.mem_biUnion]
    constructor
    · rintro ha i ⟨m, hmS, him⟩
      have hdiv : i / 3 = m := by
        simp only [blockIndices, Finset.mem_insert, Finset.mem_singleton] at him
        omega
      rw [hdiv]
      exact ha m hmS i him
    · intro ha m hmS i him
      have hdiv : i / 3 = m := by
        simp only [blockIndices, Finset.mem_insert, Finset.mem_singleton] at him
        omega
      have hi := ha i ⟨m, hmS, him⟩
      rwa [hdiv] at hi
  rw [heq, fairCoinMeasure, MeasureTheory.Measure.infinitePi_pi,
    Finset.prod_biUnion (fun m₁ _ m₂ _ hne ↦ disjoint_blockIndices hne)]
  · have hblock (m : ℕ) :
        (∏ i ∈ blockIndices m, fairCoinDigitMeasure (blockAtomTarget (i / 3) (f (i / 3)) i)) =
          1 / 8 := by
      have hcongr :
          (∏ i ∈ blockIndices m, fairCoinDigitMeasure (blockAtomTarget (i / 3) (f (i / 3)) i)) =
            ∏ i ∈ blockIndices m, fairCoinDigitMeasure (blockAtomTarget m (f m) i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hdiv : i / 3 = m := by
          simp only [blockIndices, Finset.mem_insert, Finset.mem_singleton] at hi
          omega
        rw [hdiv]
      have h1 : (∏ i ∈ blockIndices m, fairCoinDigitMeasure (blockAtomTarget m (f m) i)) =
          fairCoinMeasure (blockAtomEvent m (f m)) := by
        rw [blockAtomEvent_eq_pi, fairCoinMeasure, MeasureTheory.Measure.infinitePi_pi]
        intro _ _
        exact MeasurableSet.of_discrete
      rw [hcongr, h1, fairCoinMeasure_blockAtomEvent]
    simp [hblock]
  · intro _ _
    exact MeasurableSet.of_discrete

/-- The block events `blockSwapEvent m` (`m ∈ ℕ`) are mutually independent under
`fairCoinMeasure`. -/
theorem iIndepSet_blockSwapEvent :
    ProbabilityTheory.iIndepSet blockSwapEvent fairCoinMeasure := by
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter measurableSet_blockSwapEvent]
  intro S
  classical
  have hunion :
      (⋂ m ∈ S, blockSwapEvent m) =
        ⋃ g : S → Fin 2, ⋂ m : S, blockAtomEvent m.1 (g m) := by
    ext a
    simp only [Set.mem_iInter, Set.mem_iUnion, Subtype.forall]
    constructor
    · intro ha
      refine ⟨fun m ↦ if a (3 * m.1) = 1 then 0 else 1, fun m hm ↦ ?_⟩
      rcases ha m hm with h100 | h011
      · simp [blockAtomEvent, h100]
      · simp [blockAtomEvent, h011]
    · rintro ⟨g, hg⟩ m hm
      have hgm := hg m hm
      generalize hb : g ⟨m, hm⟩ = b at hgm
      fin_cases b
      · change a (3 * m) = 1 ∧ a (3 * m + 1) = 0 ∧ a (3 * m + 2) = 0 at hgm
        exact Or.inl hgm
      · change a (3 * m) = 0 ∧ a (3 * m + 1) = 1 ∧ a (3 * m + 2) = 1 at hgm
        exact Or.inr hgm
  have hdisj :
      Pairwise (Function.onFun Disjoint fun g : S → Fin 2 ↦ ⋂ m : S, blockAtomEvent m.1 (g m)) := by
    intro g₁ g₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro a ha₁ ha₂
    have hex : ∃ m : S, g₁ m ≠ g₂ m := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨m, hm⟩
    have h1 := Set.mem_iInter.mp ha₁ m
    have h2 := Set.mem_iInter.mp ha₂ m
    generalize hb₁ : g₁ m = b₁ at hm h1
    generalize hb₂ : g₂ m = b₂ at hm h2
    fin_cases b₁ <;> fin_cases b₂
    · exact hm rfl
    · change a (3 * m.1) = 1 ∧ a (3 * m.1 + 1) = 0 ∧ a (3 * m.1 + 2) = 0 at h1
      change a (3 * m.1) = 0 ∧ a (3 * m.1 + 1) = 1 ∧ a (3 * m.1 + 2) = 1 at h2
      rw [h1.1] at h2
      exact one_ne_zero h2.1
    · change a (3 * m.1) = 0 ∧ a (3 * m.1 + 1) = 1 ∧ a (3 * m.1 + 2) = 1 at h1
      change a (3 * m.1) = 1 ∧ a (3 * m.1 + 1) = 0 ∧ a (3 * m.1 + 2) = 0 at h2
      rw [h2.1] at h1
      exact one_ne_zero h1.1
    · exact hm rfl
  rw [hunion, MeasureTheory.measure_iUnion hdisj
    (fun g ↦ MeasurableSet.iInter fun m ↦ measurableSet_blockAtomEvent m.1 (g m))]
  have hterm (g : S → Fin 2) :
      fairCoinMeasure (⋂ m : S, blockAtomEvent m.1 (g m)) = (1 / 8 : ENNReal) ^ S.card := by
    let g' : ℕ → Fin 2 := fun m ↦ if hm : m ∈ S then g ⟨m, hm⟩ else 0
    have hinter : (⋂ m : S, blockAtomEvent m.1 (g m)) = ⋂ m ∈ S, blockAtomEvent m (g' m) := by
      ext a
      simp only [Set.mem_iInter, Subtype.forall]
      constructor <;> intro h m hm <;> simpa [g', hm] using h m hm
    rw [hinter, fairCoinMeasure_biInter_blockAtomEvent]
  simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    fairCoinMeasure_blockSwapEvent, Finset.prod_const]
  rw [← mul_pow, ennreal_two_mul_eighth]

/-- **Lemma 3.1**: Under `fairCoinMeasure`, almost every sequence `a : ℕ → Fin 2` contains
infinitely many swappable `100` or `011` blocks at positions `3*m`. -/
theorem lemma3_1 :
    fairCoinMeasure (Filter.limsup blockSwapEvent Filter.atTop) = 1 := by
  refine ProbabilityTheory.measure_limsup_eq_one measurableSet_blockSwapEvent
    iIndepSet_blockSwapEvent ?_
  simp only [fairCoinMeasure_blockSwapEvent]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

/-! #### Lemma 3.2: Uncountability of golden-ratio expansions -/

private lemma frequently_of_mem_limsup {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) :
    ∃ᶠ m in Filter.atTop, a ∈ blockSwapEvent m := by
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion] at ha
  exact Filter.frequently_atTop.mpr fun N ↦
    let ⟨i, hi, hmem⟩ := ha N
    ⟨i, hi, hmem⟩

/-- Auxiliary sequence of strictly increasing block indices `m` with `a ∈ blockSwapEvent m`,
defined when `a ∈ Filter.limsup blockSwapEvent Filter.atTop`. -/
noncomputable def swappableBlockIdx (a : ℕ → Fin 2) : ℕ → ℕ := by
  classical
  exact if h : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, a ∈ blockSwapEvent (φ j) then
    Classical.choose h
  else
    id

/-- `swappableBlockIdx a` is strictly increasing whenever
`a ∈ Filter.limsup blockSwapEvent Filter.atTop`. -/
theorem swappableBlockIdx_strictMono {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) :
    StrictMono (swappableBlockIdx a) := by
  have hex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, a ∈ blockSwapEvent (φ j) :=
    Filter.extraction_of_frequently_atTop (frequently_of_mem_limsup ha)
  classical
  have hdef : swappableBlockIdx a = Classical.choose hex := by
    rw [swappableBlockIdx]
    split_ifs
    rfl
  rw [hdef]
  exact (Classical.choose_spec hex).1

/-- Every `swappableBlockIdx a j` is a swappable block of `a` whenever
`a ∈ Filter.limsup blockSwapEvent Filter.atTop`. -/
theorem swappableBlockIdx_mem {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) (j : ℕ) :
    a ∈ blockSwapEvent (swappableBlockIdx a j) := by
  have hex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, a ∈ blockSwapEvent (φ j) :=
    Filter.extraction_of_frequently_atTop (frequently_of_mem_limsup ha)
  classical
  have hdef : swappableBlockIdx a = Classical.choose hex := by
    rw [swappableBlockIdx]
    split_ifs
    rfl
  rw [hdef]
  exact (Classical.choose_spec hex).2 j

/-- Explicit embedding of `{0, 1}^ℕ` into `ℕ → Fin 2` flipping the `j`-th swappable block
`swappableBlockIdx a j` of `a` if and only if `s j = 1`. -/
noncomputable def embedGoldenSwap (a s : ℕ → Fin 2) (n : ℕ) : Fin 2 := by
  classical
  exact if h : ∃ j : ℕ, swappableBlockIdx a j = n / 3 then
    if s (Classical.choose h) = 1 then 1 - a n else a n
  else
    a n

private lemma embedGoldenSwap_at_block {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) (s : ℕ → Fin 2) (j r : ℕ) (hr : r < 3) :
    embedGoldenSwap a s (3 * swappableBlockIdx a j + r) =
      if s j = 1 then 1 - a (3 * swappableBlockIdx a j + r)
      else a (3 * swappableBlockIdx a j + r) := by
  have hdiv : (3 * swappableBlockIdx a j + r) / 3 = swappableBlockIdx a j := by omega
  have hex : ∃ j' : ℕ, swappableBlockIdx a j' = (3 * swappableBlockIdx a j + r) / 3 :=
    ⟨j, hdiv.symm⟩
  classical
  have hdef : embedGoldenSwap a s (3 * swappableBlockIdx a j + r) =
      if s (Classical.choose hex) = 1 then 1 - a (3 * swappableBlockIdx a j + r)
      else a (3 * swappableBlockIdx a j + r) := by
    dsimp only [embedGoldenSwap]
    split_ifs
    · rfl
    · rfl
  have hchoose : Classical.choose hex = j :=
    (swappableBlockIdx_strictMono ha).injective ((Classical.choose_spec hex).trans hdiv)
  rw [hdef, hchoose]

/-- `embedGoldenSwap a` is injective whenever `a ∈ Filter.limsup blockSwapEvent Filter.atTop`. -/
theorem embedGoldenSwap_injective {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) :
    Function.Injective (embedGoldenSwap a) := by
  intro s₁ s₂ heq
  ext j
  have h0 := congr_fun heq (3 * swappableBlockIdx a j)
  have h1 := embedGoldenSwap_at_block ha s₁ j 0 (by omega)
  have h2 := embedGoldenSwap_at_block ha s₂ j 0 (by omega)
  simp only [add_zero] at h1 h2
  rw [h1, h2] at h0
  generalize hd : a (3 * swappableBlockIdx a j) = d at h0
  generalize hs₁ : s₁ j = b₁ at h0 ⊢
  generalize hs₂ : s₂ j = b₂ at h0 ⊢
  fin_cases d <;> fin_cases b₁ <;> fin_cases b₂ <;> simp at h0 ⊢

/-- Finite prefix of `embedGoldenSwap a s` obtained by swapping the first `M` swappable blocks
of `a` sequentially via `swapBlock3`. -/
private noncomputable def prefixGoldenSwap (a s : ℕ → Fin 2) : ℕ → ℕ → Fin 2
  | 0 => a
  | M + 1 =>
      if s M = 1 then
        swapBlock3 (prefixGoldenSwap a s M) (3 * swappableBlockIdx a M)
      else
        prefixGoldenSwap a s M

private lemma evalBeta_prefixGoldenSwap (a s : ℕ → Fin 2) (M : ℕ) :
    evalBeta Real.goldenRatio (prefixGoldenSwap a s M) = evalBeta Real.goldenRatio a := by
  induction M with
  | zero => rfl
  | succ M ih =>
      simp only [prefixGoldenSwap]
      split_ifs
      · rw [lemma2_1, ih]
      · exact ih

private lemma prefixGoldenSwap_eq_self_of_gt (a s : ℕ → Fin 2) (M n : ℕ)
    (hn : ∀ j < M, swappableBlockIdx a j < n / 3) :
    prefixGoldenSwap a s M n = a n := by
  induction M with
  | zero => rfl
  | succ K ih =>
      have hK : swappableBlockIdx a K < n / 3 := hn K (Nat.lt_succ_self K)
      have hne0 : n ≠ 3 * swappableBlockIdx a K := by omega
      have hne1 : n ≠ 3 * swappableBlockIdx a K + 1 := by omega
      have hne2 : n ≠ 3 * swappableBlockIdx a K + 2 := by omega
      simp only [prefixGoldenSwap]
      split_ifs
      · rw [swapBlock3_of_ne _ _ _ hne0 hne1 hne2,
          ih fun j hj ↦ hn j (Nat.lt_succ_of_lt hj)]
      · exact ih fun j hj ↦ hn j (Nat.lt_succ_of_lt hj)

private lemma prefixGoldenSwap_eq_of_not_lt {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) (s : ℕ → Fin 2) (M n : ℕ)
    (hn : n / 3 < swappableBlockIdx a M) :
    prefixGoldenSwap a s M n = embedGoldenSwap a s n := by
  classical
  induction M generalizing n with
  | zero =>
      have hnot : ¬ ∃ j : ℕ, swappableBlockIdx a j = n / 3 := by
        rintro ⟨j, hj⟩
        have hle : swappableBlockIdx a 0 ≤ swappableBlockIdx a j :=
          (swappableBlockIdx_strictMono ha).monotone (Nat.zero_le j)
        omega
      dsimp only [prefixGoldenSwap, embedGoldenSwap]
      split_ifs
      rfl
  | succ M ih =>
      rcases lt_trichotomy (n / 3) (swappableBlockIdx a M) with hlt | heq_div | hgt_M
      · simp only [prefixGoldenSwap]
        have hne0 : n ≠ 3 * swappableBlockIdx a M := by omega
        have hne1 : n ≠ 3 * swappableBlockIdx a M + 1 := by omega
        have hne2 : n ≠ 3 * swappableBlockIdx a M + 2 := by omega
        split_ifs
        · rw [swapBlock3_of_ne _ _ _ hne0 hne1 hne2, ih n hlt]
        · exact ih n hlt
      · simp only [prefixGoldenSwap]
        have hn_eq : n = 3 * swappableBlockIdx a M + n % 3 := by omega
        have hmod : n % 3 < 3 := Nat.mod_lt n (by omega)
        have hgt : ∀ j < M, swappableBlockIdx a j < n / 3 := by
          intro j hj
          rw [heq_div]
          exact swappableBlockIdx_strictMono ha hj
        have hprev : prefixGoldenSwap a s M n = a n :=
          prefixGoldenSwap_eq_self_of_gt a s M n hgt
        rw [hn_eq, embedGoldenSwap_at_block ha s M (n % 3) hmod, ← hn_eq]
        split_ifs with hsM
        · have hdiv0 (x : ℕ) : (3 * x) / 3 = x := by omega
          have hdiv1 (x : ℕ) : (3 * x + 1) / 3 = x := by omega
          have hdiv2 (x : ℕ) : (3 * x + 2) / 3 = x := by omega
          have hb0 : prefixGoldenSwap a s M (3 * swappableBlockIdx a M) =
              a (3 * swappableBlockIdx a M) :=
            prefixGoldenSwap_eq_self_of_gt a s M _ fun j hj ↦ by
              rw [hdiv0]
              exact swappableBlockIdx_strictMono ha hj
          have hb1 : prefixGoldenSwap a s M (3 * swappableBlockIdx a M + 1) =
              a (3 * swappableBlockIdx a M + 1) :=
            prefixGoldenSwap_eq_self_of_gt a s M _ fun j hj ↦ by
              rw [hdiv1]
              exact swappableBlockIdx_strictMono ha hj
          have hb2 : prefixGoldenSwap a s M (3 * swappableBlockIdx a M + 2) =
              a (3 * swappableBlockIdx a M + 2) :=
            prefixGoldenSwap_eq_self_of_gt a s M _ fun j hj ↦ by
              rw [hdiv2]
              exact swappableBlockIdx_strictMono ha hj
          have hswapM : IsSwappableBlock3 (prefixGoldenSwap a s M) (3 * swappableBlockIdx a M) := by
            rw [IsSwappableBlock3, hb0, hb1, hb2]
            exact swappableBlockIdx_mem ha M
          have hmem_of (x : ℕ) (hd : n / 3 = x) :
              n = 3 * x ∨ n = 3 * x + 1 ∨ n = 3 * x + 2 := by omega
          have hmem := hmem_of (swappableBlockIdx a M) heq_div
          simp [swapBlock3_def, hswapM, hmem, hprev]
        · exact hprev
      · have hgt_all : ∀ j < M + 1, swappableBlockIdx a j < n / 3 := by
          intro j hj
          have hle : swappableBlockIdx a j ≤ swappableBlockIdx a M :=
            (swappableBlockIdx_strictMono ha).monotone (Nat.lt_succ_iff.mp hj)
          omega
        have hlhs : prefixGoldenSwap a s (M + 1) n = a n :=
          prefixGoldenSwap_eq_self_of_gt a s (M + 1) n hgt_all
        have hnot : ¬ ∃ j : ℕ, swappableBlockIdx a j = n / 3 := by
          rintro ⟨j, hj⟩
          rcases le_or_gt j M with hle | hgtj
          · have h1 : swappableBlockIdx a j ≤ swappableBlockIdx a M :=
              (swappableBlockIdx_strictMono ha).monotone hle
            omega
          · have h2 : swappableBlockIdx a (M + 1) ≤ swappableBlockIdx a j :=
              (swappableBlockIdx_strictMono ha).monotone hgtj
            omega
        have hrhs : embedGoldenSwap a s n = a n := by
          dsimp only [embedGoldenSwap]
          split_ifs
          rfl
        rw [hlhs, hrhs]

/-- Every image `embedGoldenSwap a s` evaluates to `evalBeta Real.goldenRatio a` in base
golden ratio. -/
theorem evalBeta_embedGoldenSwap {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) (s : ℕ → Fin 2) :
    evalBeta Real.goldenRatio (embedGoldenSwap a s) = evalBeta Real.goldenRatio a := by
  set φ : ℝ := Real.goldenRatio
  have hφ : 1 < φ := Real.one_lt_goldenRatio
  have hbound (M : ℕ) :
      |evalBeta φ (embedGoldenSwap a s) - evalBeta φ a| ≤
        (φ⁻¹) ^ (3 * M) * (1 / (φ - 1)) := by
    rw [← evalBeta_prefixGoldenSwap a s M,
      evalBeta_eq_add_tail hφ (embedGoldenSwap a s) (3 * M),
      evalBeta_eq_add_tail hφ (prefixGoldenSwap a s M) (3 * M)]
    have hpref :
        (∑ i ∈ Finset.range (3 * M), (embedGoldenSwap a s i : ℝ) * (φ ^ (i + 1))⁻¹) =
          (∑ i ∈ Finset.range (3 * M), (prefixGoldenSwap a s M i : ℝ) * (φ ^ (i + 1))⁻¹) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < 3 * M := Finset.mem_range.mp hi
      have hidx_ge : M ≤ swappableBlockIdx a M := (swappableBlockIdx_strictMono ha).id_le M
      rw [prefixGoldenSwap_eq_of_not_lt ha s M i (by omega)]
    rw [hpref, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_inv, abs_pow,
      abs_of_pos (by linarith : 0 < φ), ← inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    have h0_1 := evalBeta_nonneg hφ (fun i ↦ embedGoldenSwap a s (3 * M + i))
    have h1_1 := evalBeta_le_inv_sub_one hφ (fun i ↦ embedGoldenSwap a s (3 * M + i))
    have h0_2 := evalBeta_nonneg hφ (fun i ↦ prefixGoldenSwap a s M (3 * M + i))
    have h1_2 := evalBeta_le_inv_sub_one hφ (fun i ↦ prefixGoldenSwap a s M (3 * M + i))
    rw [abs_le]
    constructor <;> linarith
  have htend :
      Filter.Tendsto (fun M : ℕ ↦ (φ⁻¹) ^ (3 * M) * (1 / (φ - 1)))
        Filter.atTop (nhds 0) := by
    have hinv0 : 0 ≤ φ⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
    have hlt3 : ((φ⁻¹) ^ 3) < 1 := pow_lt_one₀ hinv0 hinv1 (by omega)
    have hp : Filter.Tendsto (fun M : ℕ ↦ ((φ⁻¹) ^ 3) ^ M) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hinv0 3) hlt3
    have hp' : Filter.Tendsto (fun M : ℕ ↦ (φ⁻¹) ^ (3 * M) * (1 / (φ - 1)))
        Filter.atTop (nhds (0 * (1 / (φ - 1)))) := by
      simpa [pow_mul] using hp.mul_const (1 / (φ - 1))
    simpa using hp'
  have hle0 : |evalBeta φ (embedGoldenSwap a s) - evalBeta φ a| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

private instance instUncountableSeqFin2 : Uncountable (ℕ → Fin 2) := by
  rw [← not_countable_iff, ← Cardinal.mk_le_aleph0_iff]
  simp [Cardinal.mk_pi, Cardinal.aleph0_lt_continuum]

/-- Whenever `a` contains infinitely many `100` or `011` blocks at positions `3*m`, its set of
golden-ratio expansions `betaExpansionSet Real.goldenRatio (evalBeta Real.goldenRatio a)` is
uncountable. -/
theorem lemma3_2_of_infinitely_many {a : ℕ → Fin 2}
    (ha : a ∈ Filter.limsup blockSwapEvent Filter.atTop) :
    Uncountable (betaExpansionSet Real.goldenRatio (evalBeta Real.goldenRatio a)) := by
  let f : (ℕ → Fin 2) → betaExpansionSet Real.goldenRatio (evalBeta Real.goldenRatio a) :=
    fun s ↦ ⟨embedGoldenSwap a s, evalBeta_embedGoldenSwap ha s⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ h
    exact embedGoldenSwap_injective ha (congr_arg Subtype.val h)
  exact hf_inj.uncountable

/-- **Lemma 3.2**: For `fairCoinMeasure`-almost every sequence `a : ℕ → Fin 2`, the set of
golden-ratio expansions of `x = evalBeta Real.goldenRatio a` is uncountable. -/
theorem lemma3_2_ae :
    ∀ᵐ a ∂fairCoinMeasure,
      Uncountable (betaExpansionSet Real.goldenRatio (evalBeta Real.goldenRatio a)) := by
  have hmeas : MeasurableSet (Filter.limsup blockSwapEvent Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦
      MeasurableSet.iUnion fun i ↦
        MeasurableSet.iUnion fun _ ↦ measurableSet_blockSwapEvent i
  have hae : ∀ᵐ a ∂fairCoinMeasure, a ∈ Filter.limsup blockSwapEvent Filter.atTop := by
    rw [MeasureTheory.ae_iff]
    change fairCoinMeasure (Filter.limsup blockSwapEvent Filter.atTop)ᶜ = 0
    rw [MeasureTheory.prob_compl_eq_one_sub hmeas, lemma3_1, tsub_self]
  filter_upwards [hae] with a ha
  exact lemma3_2_of_infinitely_many ha

end Papers.arxiv_2412_10378
