/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_17814.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Distribution Learnability and Robustness: Lower Bound and Non-Robustness of `Q_g`

This module formalizes the family `Q_g` of distributions over `ℕ × ℕ`, its realizable
learnability (`claim:Q_grealizable`), the Lechner--Ben-David finite-sample lower bound
(`lemma:lowerbound`), the non-subtractive-robustness of `Q_g` (`claim:Q_grobust`), and the main
separation theorems (`thm:realizable-not-subtractive`, `thm:realizable-not-agnostic`, and their
informal counterparts) from Ben-David, Bie, Kamath, and Lechner (`arXiv:2406.17814v1`).

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2406_17814

/-! ### 1. Atomic point and uniform distributions on `ℕ × ℕ` -/

section DiscreteDistributions

private lemma sum_dirac_pair_apply (W : Finset ℕ) (y : ℕ) (s : Set (ℕ × ℕ)) :
    (∑ x ∈ W, Measure.dirac (x, y)) s = ∑ x ∈ W, Measure.dirac (x, y) s := by
  rw [← Measure.sum_coe_finset, Measure.sum_apply_of_countable, tsum_fintype]
  exact Finset.sum_coe_sort W fun x ↦ Measure.dirac (x, y) s

/-- Dirac point mass at `z : ℕ × ℕ` as a `ProbabilityMeasure (ℕ × ℕ)`. -/
def diracNatPair (z : ℕ × ℕ) : ProbabilityMeasure (ℕ × ℕ) :=
  ⟨Measure.dirac z, inferInstance⟩

/-- Unfolding formula for `diracNatPair`. -/
lemma diracNatPair_def (z : ℕ × ℕ) :
    diracNatPair z = ⟨Measure.dirac z, inferInstance⟩ := by
  unfold diracNatPair
  rfl

/-- Underlying measure of `diracNatPair z`. -/
@[simp]
lemma toMeasure_diracNatPair (z : ℕ × ℕ) :
    (diracNatPair z : Measure (ℕ × ℕ)) = Measure.dirac z := by
  rw [diracNatPair_def]
  rfl

/-- Singleton real mass of `diracNatPair z`. -/
lemma diracNatPair_real_singleton (z w : ℕ × ℕ) :
    (diracNatPair z : Measure (ℕ × ℕ)).real {w} = if w = z then 1 else 0 := by
  rw [toMeasure_diracNatPair, Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton w)]
  by_cases h : w = z <;> simp [h]

/-- Uniform distribution over `W × {y}` for a nonempty finite set `W : Finset ℕ`. -/
def uniformFinsetProb {W : Finset ℕ} (hW : W.Nonempty) (y : ℕ) :
    ProbabilityMeasure (ℕ × ℕ) :=
  ⟨(W.card : ℝ≥0∞)⁻¹ • ∑ x ∈ W, Measure.dirac (x, y), by
    refine ⟨?_⟩
    have hcard0 : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hW.card_pos.ne'
    have hcardTop : (W.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top W.card
    rw [smul_apply, smul_eq_mul, sum_dirac_pair_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hcard0 hcardTop⟩

/-- Unfolding formula for `uniformFinsetProb`. -/
lemma uniformFinsetProb_def {W : Finset ℕ} (hW : W.Nonempty) (y : ℕ) :
    (uniformFinsetProb hW y : Measure (ℕ × ℕ)) =
      (W.card : ℝ≥0∞)⁻¹ • ∑ x ∈ W, Measure.dirac (x, y) := by
  unfold uniformFinsetProb
  rfl

/-- Underlying measure of `uniformFinsetProb hW y`. -/
@[simp]
lemma toMeasure_uniformFinsetProb {W : Finset ℕ} (hW : W.Nonempty) (y : ℕ) :
    (uniformFinsetProb hW y : Measure (ℕ × ℕ)) =
      (W.card : ℝ≥0∞)⁻¹ • ∑ x ∈ W, Measure.dirac (x, y) :=
  uniformFinsetProb_def hW y

/-- Singleton real mass formula for `uniformFinsetProb hW y`. -/
lemma uniformFinsetProb_real_singleton {W : Finset ℕ} (hW : W.Nonempty) (y x y' : ℕ) :
    (uniformFinsetProb hW y : Measure (ℕ × ℕ)).real {(x, y')} =
      if x ∈ W ∧ y' = y then (W.card : ℝ)⁻¹ else 0 := by
  rw [toMeasure_uniformFinsetProb, Measure.real_def, smul_apply, smul_eq_mul, sum_dirac_pair_apply]
  have hsum : ∑ a ∈ W, Measure.dirac (a, y) {(x, y')} =
      if x ∈ W ∧ y' = y then (1 : ℝ≥0∞) else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single x]
      · simp [Measure.dirac_apply' _ (measurableSet_singleton _), h.2]
      · intro b _ hbx
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [show (x, y') ≠ (b, y) from fun heq ↦ hbx (Prod.mk.inj heq).1.symm]
      · exact fun hn ↦ absurd h.1 hn
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      have hne : (x, y') ≠ (b, y) := fun heq ↦ h ⟨(Prod.mk.inj heq).1 ▸ hb, (Prod.mk.inj heq).2⟩
      simp [hne]
  rw [hsum]
  split_ifs
  · rw [mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

private lemma uniformFinsetProb_eq_one_of_subset {W : Finset ℕ} (hW : W.Nonempty) (y : ℕ)
    {S : Set (ℕ × ℕ)} (hsub : ∀ x ∈ W, (x, y) ∈ S) :
    (uniformFinsetProb hW y : Measure (ℕ × ℕ)) S = 1 := by
  rw [toMeasure_uniformFinsetProb, smul_apply, smul_eq_mul, sum_dirac_pair_apply]
  have hsum : ∑ x ∈ W, Measure.dirac (x, y) S = (W.card : ℝ≥0∞) := by
    have h1 : ∀ x ∈ W, Measure.dirac (x, y) S = 1 := fun x hx ↦ by
      simp [Measure.dirac_apply' _ .of_discrete, hsub x hx]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hW.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Real measure of an arbitrary set under `mixProb η hη0 hη1 q p`. -/
lemma mixProb_real_apply {X : Type*} [MeasurableSpace X] (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (q p : ProbabilityMeasure X) (s : Set X) :
    (mixProb η hη0 hη1 q p : Measure X).real s =
      η * (q : Measure X).real s + (1 - η) * (p : Measure X).real s := by
  rw [toMeasure_mixProb, Measure.real_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hη1)]
  rfl

end DiscreteDistributions

/-! ### 2. Subset enumeration and the family `Q_g` (`Arxiv_version.tex:439-446`) -/

section SubsetEnumAndQg

/-- Binary encoding of a finite subset `A : Finset ℕ` as `∑ a ∈ A, 2 ^ a`. -/
def finSubsetCode (A : Finset ℕ) : ℕ :=
  ∑ a ∈ A, 2 ^ a

/-- Unfolding formula for `finSubsetCode`. -/
lemma finSubsetCode_def (A : Finset ℕ) : finSubsetCode A = ∑ a ∈ A, 2 ^ a := by
  unfold finSubsetCode
  rfl

/-- Enumeration of nonempty finite subsets of `ℕ` via binary digits, falling back to `{0}` on
`0`. -/
def finSubsetEnum (i : ℕ) : Finset ℕ :=
  let s := (Finset.range (i + 1)).filter fun b ↦ Nat.testBit i b = true
  if s.Nonempty then s else {0}

/-- Unfolding formula for `finSubsetEnum`. -/
lemma finSubsetEnum_def (i : ℕ) :
    finSubsetEnum i =
      let s := (Finset.range (i + 1)).filter fun b ↦ Nat.testBit i b = true
      if s.Nonempty then s else {0} := by
  unfold finSubsetEnum
  rfl

/-- Every set in the enumeration `finSubsetEnum` is nonempty. -/
lemma finSubsetEnum_nonempty (i : ℕ) : (finSubsetEnum i).Nonempty := by
  rw [finSubsetEnum_def]
  dsimp only
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty 0

private lemma sum_two_pow_decomp (A : Finset ℕ) :
    ∑ a ∈ A, 2 ^ a =
      (if 0 ∈ A then 1 else 0) + 2 * ∑ c ∈ (A.erase 0).image (· - 1), 2 ^ c := by
  have himg : ∑ c ∈ (A.erase 0).image (· - 1), 2 ^ c = ∑ a ∈ A.erase 0, 2 ^ (a - 1) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hx)
    have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hy)
    dsimp only at hxy
    omega
  rw [himg, Finset.mul_sum]
  have hterm : ∑ a ∈ A.erase 0, 2 * 2 ^ (a - 1) = ∑ a ∈ A.erase 0, 2 ^ a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase ha)
    conv_rhs => rw [← Nat.sub_add_cancel ha0, pow_succ']
  rw [hterm]
  by_cases h0 : 0 ∈ A
  · simp only [h0, ↓reduceIte]
    rw [← Finset.add_sum_erase A (fun a ↦ 2 ^ a) h0]
    simp
  · simp only [h0, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem h0]

private lemma testBit_finSubsetCode (b : ℕ) :
    ∀ A : Finset ℕ, Nat.testBit (finSubsetCode A) b = decide (b ∈ A) := by
  induction b with
  | zero =>
      intro A
      rw [finSubsetCode_def, sum_two_pow_decomp]
      by_cases h0 : 0 ∈ A <;> simp [h0, Nat.testBit_zero]
  | succ b ih =>
      intro A
      rw [finSubsetCode_def, sum_two_pow_decomp, Nat.testBit_succ]
      have hdiv : ((if 0 ∈ A then 1 else 0) +
          2 * ∑ c ∈ (A.erase 0).image (· - 1), 2 ^ c) / 2 =
          finSubsetCode ((A.erase 0).image (· - 1)) := by
        rw [finSubsetCode_def]
        split_ifs <;> omega
      rw [hdiv, ih ((A.erase 0).image (· - 1))]
      simp only [Finset.mem_image, Finset.mem_erase, ne_eq, decide_eq_decide]
      constructor
      · rintro ⟨a, ⟨_, haA⟩, hab⟩
        have : a = b + 1 := by omega
        exact this ▸ haA
      · intro hbA
        exact ⟨b + 1, ⟨Nat.succ_ne_zero b, hbA⟩, Nat.succ_sub_one b⟩

/-- `finSubsetEnum` is a left inverse to `finSubsetCode` on nonempty finite subsets of `ℕ`. -/
@[simp]
lemma finSubsetEnum_finSubsetCode {A : Finset ℕ} (hA : A.Nonempty) :
    finSubsetEnum (finSubsetCode A) = A := by
  have hsub : (Finset.range (finSubsetCode A + 1)).filter
      (fun b ↦ Nat.testBit (finSubsetCode A) b = true) = A := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, testBit_finSubsetCode, decide_eq_true_eq,
      and_iff_right_iff_imp]
    intro hb
    have hle : 2 ^ b ≤ finSubsetCode A :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le (2 ^ x)) hb
    have hlt : b < 2 ^ b := Nat.lt_two_pow_self
    omega
  rw [finSubsetEnum_def]
  dsimp only
  rw [hsub, ite_eq_left_iff.mpr fun hno ↦ absurd hA hno]

/-- The distribution `q_{i, j, k}` from `Arxiv_version.tex:443`:
`(1 - 1/j) δ_{(0,0)} + (1/j - 1/k) U_{A_i × {2j+1}} + (1/k) δ_{(i, 2j+2)}`. -/
def qDist (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : ProbabilityMeasure (ℕ × ℕ) :=
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hj.trans hjk)
  have hinv_le : (1 / (j : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hjpos.le
  have hjk_le : (j : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hjk) hkpos.le
  mixProb (1 / (j : ℝ)) (by positivity) hinv_le
    (mixProb ((j : ℝ) / (k : ℝ)) (by positivity) hjk_le
      (diracNatPair (i, 2 * j + 2))
      (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1)))
    (diracNatPair (0, 0))

/-- Unfolding formula for `qDist`. -/
lemma qDist_def (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    qDist i j k hj hjk =
      mixProb (1 / (j : ℝ)) (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_pos.mpr hj).le)
        (mixProb ((j : ℝ) / (k : ℝ)) (by positivity)
          (div_le_one_of_le₀ (by exact_mod_cast hjk) (Nat.cast_pos.mpr (hj.trans hjk)).le)
          (diracNatPair (i, 2 * j + 2))
          (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1)))
        (diracNatPair (0, 0)) := by
  unfold qDist
  rfl

/-- Explicit three-term measure decomposition of `qDist i j k hj hjk`. -/
lemma toMeasure_qDist (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ)) =
      ENNReal.ofReal (1 - 1 / (j : ℝ)) • Measure.dirac (0, 0) +
        ENNReal.ofReal (1 / (j : ℝ) - 1 / (k : ℝ)) •
          (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) : Measure (ℕ × ℕ)) +
        ENNReal.ofReal (1 / (k : ℝ)) • Measure.dirac (i, 2 * j + 2) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hj.trans hjk)
  have h1 : (1 / (j : ℝ)) * ((j : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by
    field_simp [hjpos.ne', hkpos.ne']
  have h2 : (1 / (j : ℝ)) * (1 - (j : ℝ) / (k : ℝ)) = 1 / (j : ℝ) - 1 / (k : ℝ) := by
    field_simp [hjpos.ne', hkpos.ne']
  rw [qDist_def, toMeasure_mixProb, toMeasure_mixProb, toMeasure_diracNatPair,
    toMeasure_diracNatPair, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h1, h2]
  abel

/-- Real measure of any set under `qDist i j k hj hjk`. -/
lemma qDist_real_apply (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (s : Set (ℕ × ℕ)) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ)).real s =
      (1 - 1 / (j : ℝ)) * (diracNatPair (0, 0) : Measure (ℕ × ℕ)).real s +
        (1 / (j : ℝ) - 1 / (k : ℝ)) *
          (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) : Measure (ℕ × ℕ)).real s +
        (1 / (k : ℝ)) * (diracNatPair (i, 2 * j + 2) : Measure (ℕ × ℕ)).real s := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hjk_le : (1 : ℝ) / (k : ℝ) ≤ 1 / (j : ℝ) :=
    one_div_le_one_div_of_le hjpos (by exact_mod_cast hjk)
  have hj_le : (1 : ℝ) / (j : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hjpos.le
  rw [toMeasure_qDist]
  simp only [Measure.real_def, add_apply, smul_apply, smul_eq_mul, toMeasure_diracNatPair]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hj_le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hjk_le), ENNReal.toReal_ofReal (by positivity)]

/-- Singleton real mass of `qDist i j k hj hjk` at `(0, 0)`. -/
lemma qDist_real_singleton_zero (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ)).real {(0, 0)} = 1 - 1 / (j : ℝ) := by
  rw [qDist_real_apply, diracNatPair_real_singleton, uniformFinsetProb_real_singleton,
    diracNatPair_real_singleton]
  have h2 : ((0, 0) : ℕ × ℕ) ≠ (i, 2 * j + 2) := fun h ↦ by
    have := (Prod.mk.inj h).2; omega
  simp [h2]

/-- Singleton real mass of `qDist i j k hj hjk` at `(i, 2 * j + 2)`. -/
lemma qDist_real_singleton_indicator (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ)).real {(i, 2 * j + 2)} = 1 / (k : ℝ) := by
  rw [qDist_real_apply, diracNatPair_real_singleton, uniformFinsetProb_real_singleton,
    diracNatPair_real_singleton]
  have h1 : ((i, 2 * j + 2) : ℕ × ℕ) ≠ (0, 0) := fun h ↦ by
    have := (Prod.mk.inj h).2; omega
  simp [h1]

/-- Singleton real mass of `qDist i j k hj hjk` at `(x, 2 * j + 1)`. -/
lemma qDist_real_singleton_odd (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (x : ℕ) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ)).real {(x, 2 * j + 1)} =
      if x ∈ finSubsetEnum i then (1 / (j : ℝ) - 1 / (k : ℝ)) * ((finSubsetEnum i).card : ℝ)⁻¹
      else 0 := by
  rw [qDist_real_apply, diracNatPair_real_singleton, uniformFinsetProb_real_singleton,
    diracNatPair_real_singleton]
  have h1 : ((x, 2 * j + 1) : ℕ × ℕ) ≠ (0, 0) := fun h ↦ by
    have := (Prod.mk.inj h).2; omega
  have h2 : ((x, 2 * j + 1) : ℕ × ℕ) ≠ (i, 2 * j + 2) := fun h ↦ by
    have := (Prod.mk.inj h).2; omega
  simp [h1, h2]

/-- Total variation distance between `δ_{(0,0)}` and `q_{i, j, k}` equals `1 / j`
(`Arxiv_version.tex:544`). -/
lemma probTvDist_diracNatPair_qDist (i j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    probTvDist (diracNatPair (0, 0) : Measure (ℕ × ℕ)) (qDist i j k hj hjk : Measure (ℕ × ℕ)) =
      1 / (j : ℝ) := by
  rw [toMeasure_diracNatPair, probTvDist_dirac_left, qDist_real_singleton_zero]
  ring

/-- The family `Q_g = {q_{i, j, g j} : i : ℕ, 1 ≤ j ≤ g j}` (`Arxiv_version.tex:446`). -/
def Q_g (g : ℕ → ℕ) : Set (ProbabilityMeasure (ℕ × ℕ)) :=
  {q | ∃ (i j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ g j), q = qDist i j (g j) hj hjk}

/-- Unfolding formula for `Q_g`. -/
lemma Q_g_def (g : ℕ → ℕ) :
    Q_g g = {q | ∃ (i j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ g j), q = qDist i j (g j) hj hjk} := by
  unfold Q_g
  rfl

/-- Membership characterization for `Q_g`. -/
lemma mem_Q_g_iff {g : ℕ → ℕ} {q : ProbabilityMeasure (ℕ × ℕ)} :
    q ∈ Q_g g ↔ ∃ (i j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ g j), q = qDist i j (g j) hj hjk :=
  Iff.rfl

/-- Every `qDist i j (g j) hj hjk` belongs to `Q_g g`. -/
lemma qDist_mem_Q_g {g : ℕ → ℕ} (i j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ g j) :
    qDist i j (g j) hj hjk ∈ Q_g g :=
  ⟨i, j, hj, hjk, rfl⟩

/-- Any superlinear `g : ℕ → ℕ` yields a nonempty class `Q_g g`. -/
lemma q_g_nonempty_of_superlinear {g : ℕ → ℕ}
    (hg : ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (g t : ℝ)) :
    (Q_g g).Nonempty := by
  obtain ⟨N, hN⟩ := hg 1
  let j := max N 1
  have hj : 1 ≤ j := le_max_right N 1
  have hle : (j : ℝ) ≤ (g j : ℝ) := by simpa using hN j (le_max_left N 1)
  exact ⟨qDist 0 j (g j) hj (by exact_mod_cast hle), qDist_mem_Q_g 0 j hj (by exact_mod_cast hle)⟩

end SubsetEnumAndQg

/-! ### 3. Realizable learnability of `Q_g` (`claim:Q_grealizable`, `Arxiv_version.tex:449-454`) -/

section RealizableQg

private lemma isIndicatorPt_indicator {g : ℕ → ℕ} {i j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ g j) :
    decide (4 ≤ (i, 2 * j + 2).2 ∧ (i, 2 * j + 2).2 % 2 = 0 ∧
      ((i, 2 * j + 2).2 - 2) / 2 ≤ g (((i, 2 * j + 2).2 - 2) / 2)) = true := by
  simp only [decide_eq_true_eq]
  refine ⟨by omega, by omega, ?_⟩
  have hj_eq : (2 * j + 2 - 2) / 2 = j := by omega
  rwa [hj_eq]

/-- Deterministic realizable learner for `Q_g g`: outputs `q_{i, j, g j}` if `(i, 2j+2)` appears
in the sample `S`, and `δ_{(0,0)}` otherwise (`Arxiv_version.tex:461-465`). -/
def qGRealizableLearner (g : ℕ → ℕ) {n : ℕ} (S : Fin n → ℕ × ℕ) :
    ProbabilityMeasure (ℕ × ℕ) :=
  let hits := Finset.univ.filter fun t : Fin n ↦
    decide (4 ≤ (S t).2 ∧ (S t).2 % 2 = 0 ∧
      ((S t).2 - 2) / 2 ≤ g (((S t).2 - 2) / 2)) = true
  if h : hits.Nonempty then
    let z := S (hits.min' h)
    have hz : decide (4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2)) = true :=
      (Finset.mem_filter.mp (Finset.min'_mem hits h)).2
    have h1 : 1 ≤ (z.2 - 2) / 2 := by simp only [decide_eq_true_eq] at hz; omega
    have h2 : (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2) := (decide_eq_true_eq.mp hz).2.2
    qDist z.1 ((z.2 - 2) / 2) (g ((z.2 - 2) / 2)) h1 h2
  else
    diracNatPair (0, 0)

/-- Unfolding formula for `qGRealizableLearner`. -/
lemma qGRealizableLearner_def (g : ℕ → ℕ) {n : ℕ} (S : Fin n → ℕ × ℕ) :
    qGRealizableLearner g S =
      let hits := Finset.univ.filter fun t : Fin n ↦
        decide (4 ≤ (S t).2 ∧ (S t).2 % 2 = 0 ∧
          ((S t).2 - 2) / 2 ≤ g (((S t).2 - 2) / 2)) = true
      if h : hits.Nonempty then
        let z := S (hits.min' h)
        have hz : decide (4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2)) = true :=
          (Finset.mem_filter.mp (Finset.min'_mem hits h)).2
        have h1 : 1 ≤ (z.2 - 2) / 2 := by simp only [decide_eq_true_eq] at hz; omega
        have h2 : (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2) := (decide_eq_true_eq.mp hz).2.2
        qDist z.1 ((z.2 - 2) / 2) (g ((z.2 - 2) / 2)) h1 h2
      else
        diracNatPair (0, 0) := by
  unfold qGRealizableLearner
  rfl

private lemma measurable_of_countable_discrete {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _
  have hset : f ⁻¹' s = ⋃ x ∈ f ⁻¹' s, ({x} : Set α) := by ext x; simp
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦ measurableSet_singleton x

/-- Measurability of `qGRealizableLearner g`. -/
lemma measurable_qGRealizableLearner (g : ℕ → ℕ) (n : ℕ) :
    Measurable (@qGRealizableLearner g n) :=
  measurable_of_countable_discrete _

/-- Markov kernel form of the realizable learner `qGRealizableLearner g`. -/
def qGRealizableKernel (g : ℕ → ℕ) (n : ℕ) :
    Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ)) :=
  Kernel.deterministic (qGRealizableLearner g) (measurable_qGRealizableLearner g n)

/-- Unfolding formula for `qGRealizableKernel`. -/
lemma qGRealizableKernel_def (g : ℕ → ℕ) (n : ℕ) :
    qGRealizableKernel g n =
      Kernel.deterministic (qGRealizableLearner g) (measurable_qGRealizableLearner g n) := by
  unfold qGRealizableKernel
  rfl

private lemma qDist_support_compl_eq_zero {i j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (qDist i j k hj hjk : Measure (ℕ × ℕ))
      {z : ℕ × ℕ | z = (0, 0) ∨ z.2 = 2 * j + 1 ∨ z = (i, 2 * j + 2)}ᶜ = 0 := by
  let B : Set (ℕ × ℕ) := {z : ℕ × ℕ | z = (0, 0) ∨ z.2 = 2 * j + 1 ∨ z = (i, 2 * j + 2)}
  have hB_meas : MeasurableSet B := .of_discrete
  have h_one : (qDist i j k hj hjk : Measure (ℕ × ℕ)) B = 1 := by
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hj1 : (1 : ℝ) / (j : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hjpos.le
    have hjk1 : (1 : ℝ) / (k : ℝ) ≤ 1 / (j : ℝ) :=
      one_div_le_one_div_of_le hjpos (by exact_mod_cast hjk)
    have hu : (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) :
        Measure (ℕ × ℕ)) B = 1 :=
      uniformFinsetProb_eq_one_of_subset _ _ fun _ _ ↦ Or.inr (Or.inl rfl)
    have h0 : Measure.dirac (0, 0) B = 1 := by
      simp [Measure.dirac_apply' _ hB_meas, B]
    have hi : Measure.dirac (i, 2 * j + 2) B = 1 := by
      simp [Measure.dirac_apply' _ hB_meas, B]
    rw [toMeasure_qDist, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h0, hu, hi, mul_one, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hj1) (sub_nonneg.mpr hjk1),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    norm_num
  exact (prob_compl_eq_zero_iff hB_meas).mpr h_one

private lemma qGRealizableLearner_eq_of_support {g : ℕ → ℕ} {i j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ g j) {n : ℕ} {S : Fin n → ℕ × ℕ}
    (hsupp : ∀ t, S t = (0, 0) ∨ (S t).2 = 2 * j + 1 ∨ S t = (i, 2 * j + 2)) :
    (qGRealizableLearner g S = qDist i j (g j) hj hjk) ∨
      ((∀ t, S t ≠ (i, 2 * j + 2)) ∧ qGRealizableLearner g S = diracNatPair (0, 0)) := by
  let hits := Finset.univ.filter fun t : Fin n ↦
    decide (4 ≤ (S t).2 ∧ (S t).2 % 2 = 0 ∧
      ((S t).2 - 2) / 2 ≤ g (((S t).2 - 2) / 2)) = true
  by_cases hhit : ∃ t : Fin n, S t = (i, 2 * j + 2)
  · left
    have hne : hits.Nonempty := by
      obtain ⟨t, ht⟩ := hhit
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht ▸ isIndicatorPt_indicator hj hjk⟩⟩
    rw [qGRealizableLearner_def]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hz := (Finset.mem_filter.mp (Finset.min'_mem hits hne)).2
    have ht₀_eq : S (hits.min' hne) = (i, 2 * j + 2) := by
      rcases hsupp (hits.min' hne) with h0 | hodd | hind
      · simp [h0] at hz
      · simp only [decide_eq_true_eq, hodd] at hz; omega
      · exact hind
    have h1 : (S (hits.min' hne)).1 = i := by rw [ht₀_eq]
    have h2 : ((S (hits.min' hne)).2 - 2) / 2 = j := by rw [ht₀_eq]; omega
    have h_eq : ∀ i' j' hj' hjk', i' = i → j' = j →
        qDist i' j' (g j') hj' hjk' = qDist i j (g j) hj hjk := by
      rintro _ _ _ _ rfl rfl; rfl
    exact h_eq _ _ _ _ h1 h2
  · right
    push Not at hhit
    refine ⟨hhit, ?_⟩
    have hemp : ¬ hits.Nonempty := by
      rintro ⟨t, ht⟩
      have hz := (Finset.mem_filter.mp ht).2
      rcases hsupp t with h0 | hodd | hind
      · simp [h0] at hz
      · simp only [decide_eq_true_eq, hodd] at hz; omega
      · exact hhit t hind
    rw [qGRealizableLearner_def]
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false hemp)]

/-- Repaired `claim:Q_grealizable` (`Arxiv_version.tex:449-454`): for monotone `g : ℕ → ℕ`,
`Q_g g` is realizably learnable with sample complexity `⌈log(1 / δ) * g ⌊1 / ε⌋₊⌉₊`. -/
theorem claim_Q_grealizable {g : ℕ → ℕ} (hg_mono : Monotone g) :
    IsRealizablyLearnableWith (Q_g g)
      (fun ε δ ↦ Nat.ceil (Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ))) := by
  rw [isRealizablyLearnableWith_iff]
  refine ⟨fun _ _ n ↦ qGRealizableKernel g n,
    fun _ _ n ↦ by dsimp only; rw [qGRealizableKernel_def]; infer_instance,
    fun q hq ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  rcases hq with ⟨i, j, hj, hjk, rfl⟩
  dsimp only
  rw [qGRealizableKernel_def, learnsDist_deterministic_iff]
  let μ : Measure (ℕ × ℕ) := (qDist i j (g j) hj hjk : Measure (ℕ × ℕ))
  let B₀ : Set (ℕ × ℕ) := {z : ℕ × ℕ | z = (0, 0) ∨ z.2 = 2 * j + 1 ∨ z = (i, 2 * j + 2)}
  have hB₀ : μ B₀ = 1 :=
    (prob_compl_eq_zero_iff (.of_discrete : MeasurableSet B₀)).mp
      (qDist_support_compl_eq_zero hj hjk)
  let S₀ : Set (Fin n → ℕ × ℕ) := Set.univ.pi fun _ ↦ B₀
  have hS₀ : (Measure.pi fun _ : Fin n ↦ μ) S₀ = 1 := by rw [Measure.pi_pi]; simp [hB₀]
  by_cases hjeps : 1 / (j : ℝ) ≤ ε
  · have hsub : S₀ ⊆ {S : Fin n → ℕ × ℕ |
        probTvDist (qGRealizableLearner g S : Measure (ℕ × ℕ)) μ ≤ ε} := by
      intro S hS
      dsimp only [Set.mem_ofPred_eq]
      rcases qGRealizableLearner_eq_of_support hj hjk (fun t ↦ hS t (Set.mem_univ t)) with
        heq | ⟨_, heq⟩
      · rw [heq, probTvDist_self]; exact hε0.le
      · rw [heq, probTvDist_diracNatPair_qDist]; exact hjeps
    have hle1 : (1 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μ).real
        {S : Fin n → ℕ × ℕ | probTvDist (qGRealizableLearner g S : Measure (ℕ × ℕ)) μ ≤ ε} := by
      calc (1 : ℝ) = (Measure.pi fun _ : Fin n ↦ μ).real S₀ := by rw [Measure.real_def, hS₀]; simp
        _ ≤ _ := measureReal_mono hsub
    linarith
  · push Not at hjeps
    have hj_lt : (j : ℝ) < 1 / ε := by
      rwa [lt_div_iff₀ hε0, mul_comm, ← lt_div_iff₀ (Nat.cast_pos.mpr hj : (0 : ℝ) < j)]
    have hj_floor : j ≤ Nat.floor (1 / ε) := Nat.le_floor hj_lt.le
    have hg_le : g j ≤ g (Nat.floor (1 / ε)) := hg_mono hj_floor
    have hg_floor_pos : 1 ≤ g (Nat.floor (1 / ε)) := hj.trans (hjk.trans hg_le)
    have hg_j_pos : 1 ≤ g j := hj.trans hjk
    let B₁ : Set (ℕ × ℕ) := ({(i, 2 * j + 2)} : Set (ℕ × ℕ))ᶜ
    let S₁ : Set (Fin n → ℕ × ℕ) := Set.univ.pi fun _ ↦ B₁
    have hB₁_val : μ B₁ = ENNReal.ofReal (1 - 1 / (g j : ℝ)) := by
      have hsing : μ {(i, 2 * j + 2)} = ENNReal.ofReal (1 / (g j : ℝ)) := by
        rw [← ofReal_measureReal (μ := μ) (s := {(i, 2 * j + 2)})]
        congr 1
        exact qDist_real_singleton_indicator i j (g j) hj hjk
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top μ _), measure_univ, hsing,
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    have hS₁_real : (Measure.pi fun _ : Fin n ↦ μ).real S₁ = (1 - 1 / (g j : ℝ)) ^ n := by
      rw [Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin, hB₁_val,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hg_j_pos) (by positivity))
    have h_good_sup : S₀ ∩ S₁ᶜ ⊆ {S : Fin n → ℕ × ℕ |
        probTvDist (qGRealizableLearner g S : Measure (ℕ × ℕ)) μ ≤ ε} := by
      intro S ⟨hS0, hS1⟩
      dsimp only [Set.mem_ofPred_eq]
      have hhit : ∃ t : Fin n, S t = (i, 2 * j + 2) := by
        by_contra hno
        push Not at hno
        exact hS1 fun t _ ↦ hno t
      rcases qGRealizableLearner_eq_of_support hj hjk (fun t ↦ hS0 t (Set.mem_univ t)) with
        heq | ⟨hno, _⟩
      · rw [heq, probTvDist_self]; exact hε0.le
      · obtain ⟨t, ht⟩ := hhit
        exact absurd ht (hno t)
    have h_pow_le_delta : (1 - 1 / (g j : ℝ)) ^ n ≤ δ := by
      have hbase_nonneg : 0 ≤ 1 - 1 / (g j : ℝ) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hg_j_pos) (by positivity))
      have hexp1 : 1 - 1 / (g j : ℝ) ≤ Real.exp (-(1 / (g j : ℝ))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (g j : ℝ)))
      have hexp_n : (1 - 1 / (g j : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) / (g j : ℝ)) := by
        calc (1 - 1 / (g j : ℝ)) ^ n
            ≤ (Real.exp (-(1 / (g j : ℝ)))) ^ n := pow_le_pow_left₀ hbase_nonneg hexp1 n
          _ = Real.exp ((n : ℝ) * (-(1 / (g j : ℝ)))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp (-(n : ℝ) / (g j : ℝ)) := by ring_nf
      have hg_pos_real : (0 : ℝ) < (g (Nat.floor (1 / ε)) : ℝ) := by positivity
      have hlog_le : Real.log (1 / δ) ≤ (n : ℝ) / (g (Nat.floor (1 / ε)) : ℝ) :=
        (le_div_iff₀ hg_pos_real).mpr ((Nat.ceil_le).mp hn)
      have hdiv_le : (n : ℝ) / (g (Nat.floor (1 / ε)) : ℝ) ≤ (n : ℝ) / (g j : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by exact_mod_cast hg_le)
      have hneg_le : -(n : ℝ) / (g j : ℝ) ≤ Real.log δ := by
        have hlogδ : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
        rw [neg_div]
        linarith
      calc (1 - 1 / (g j : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) / (g j : ℝ)) := hexp_n
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg_le
        _ = δ := Real.exp_log hδ0
    have hS₀c : (Measure.pi fun _ : Fin n ↦ μ).real S₀ᶜ = 0 := by
      rw [Measure.real_def, measure_compl .of_discrete (measure_ne_top _ _), measure_univ, hS₀,
        tsub_self, ENNReal.toReal_zero]
    have hS₁c :
        (Measure.pi fun _ : Fin n ↦ μ).real S₁ᶜ = 1 - (Measure.pi fun _ : Fin n ↦ μ).real S₁ := by
      rw [measureReal_compl .of_discrete, probReal_univ]
    have h_compl_real : 1 - (1 - 1 / (g j : ℝ)) ^ n ≤
        (Measure.pi fun _ : Fin n ↦ μ).real (S₀ ∩ S₁ᶜ) := by
      have hsub : S₁ᶜ ⊆ S₀ᶜ ∪ (S₀ ∩ S₁ᶜ) := fun S hS1 ↦ by
        by_cases h0 : S ∈ S₀ <;> [exact Or.inr ⟨h0, hS1⟩; exact Or.inl h0]
      have hle := (measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ μ) hsub).trans
        (measureReal_union_le S₀ᶜ (S₀ ∩ S₁ᶜ))
      linarith [hS₀c, hS₁c, hS₁_real]
    have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ μ) h_good_sup
    linarith

/-- Any monotone `g : ℕ → ℕ` makes `Q_g g` realizably learnable. -/
theorem Q_g_isRealizablyLearnable {g : ℕ → ℕ} (hg_mono : Monotone g) :
    IsRealizablyLearnable (Q_g g) := by
  rw [isRealizablyLearnable_iff]
  exact ⟨_, claim_Q_grealizable hg_mono⟩

end RealizableQg

/-! ### 4. Lechner--Ben-David finite-sample lower bound (`lemma:lowerbound`,
`Arxiv_version.tex:575-578`) -/

section LechnerLowerBound

/-- The Lechner--Ben-David hard distribution class
`P_{γ, 4k, j} = {(1 - γ) δ_{(0,0)} + γ U_{A × {2j+1}} : A ⊆ [4k], A.Nonempty}`
(`Arxiv_version.tex:576`). -/
def lechnerClass (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k j : ℕ) :
    Set (ProbabilityMeasure (ℕ × ℕ)) :=
  {p | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.range (4 * k)) (hAne : A.Nonempty),
    p = mixProb γ hγ0 hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))}

/-- Unfolding formula for `lechnerClass`. -/
lemma lechnerClass_def (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k j : ℕ) :
    lechnerClass γ hγ0 hγ1 k j =
      {p | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.range (4 * k)) (hAne : A.Nonempty),
        p = mixProb γ hγ0 hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))} := by
  unfold lechnerClass
  rfl

/-- Membership characterization for `lechnerClass`. -/
lemma mem_lechnerClass_iff {γ : ℝ} {hγ0 : 0 ≤ γ} {hγ1 : γ ≤ 1} {k j : ℕ}
    {p : ProbabilityMeasure (ℕ × ℕ)} :
    p ∈ lechnerClass γ hγ0 hγ1 k j ↔
      ∃ (A : Finset ℕ) (_ : A ⊆ Finset.range (4 * k)) (hAne : A.Nonempty),
        p = mixProb γ hγ0 hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0)) :=
  Iff.rfl

private def balSet (k : ℕ) (b : Fin (2 * k) → Bool) : Finset ℕ :=
  Finset.univ.image fun i : Fin (2 * k) ↦ 2 * i.1 + if b i then 1 else 0

private lemma balSet_subset (k : ℕ) (b : Fin (2 * k) → Bool) :
    balSet k b ⊆ Finset.range (4 * k) := by
  intro x hx
  simp only [balSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨i, rfl⟩
  rw [Finset.mem_range]
  have hi := i.isLt
  split_ifs <;> omega

private lemma balSet_nonempty {k : ℕ} (hk : 1 ≤ k) (b : Fin (2 * k) → Bool) :
    (balSet k b).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩

private lemma balSet_card (k : ℕ) (b : Fin (2 * k) → Bool) :
    (balSet k b).card = 2 * k := by
  rw [balSet, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    dsimp only at h
    have hi : i₁.1 = i₂.1 := by
      split_ifs at h <;> omega
    exact Fin.ext hi

private lemma mem_balSet_iff {k : ℕ} (b : Fin (2 * k) → Bool) (i : Fin (2 * k)) (c : Bool) :
    (2 * i.1 + if c then 1 else 0) ∈ balSet k b ↔ b i = c := by
  simp only [balSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', hi'⟩
    have hidx : i'.1 = i.1 := by
      split_ifs at hi' <;> omega
    have hi_eq : i' = i := Fin.ext hidx
    subst hi_eq
    cases h1 : b i' <;> cases h2 : c <;> simp [h1, h2] at hi' ⊢
  · intro hbc
    exact ⟨i, by rw [hbc]⟩

private def pairPt (j : ℕ) {m : ℕ} (i : Fin m) (c : Bool) : ℕ × ℕ :=
  (2 * i.1 + if c then 1 else 0, 2 * j + 1)

private lemma pairPt_ne_zero (j : ℕ) {m : ℕ} (i : Fin m) (c : Bool) :
    pairPt j i c ≠ (0, 0) := by
  intro h
  have := (Prod.mk.inj h).2
  omega

private lemma pairPt_inj {j m : ℕ} {i₁ i₂ : Fin m} {c₁ c₂ : Bool}
    (h : pairPt j i₁ c₁ = pairPt j i₂ c₂) : i₁ = i₂ ∧ c₁ = c₂ := by
  have h1 := (Prod.mk.inj h).1
  have hidx : i₁.1 = i₂.1 := by
    split_ifs at h1 <;> omega
  have hi : i₁ = i₂ := Fin.ext hidx
  subst hi
  have hc : c₁ = c₂ := by
    cases c₁ <;> cases c₂ <;> simp at h1 ⊢
  exact ⟨rfl, hc⟩

private noncomputable def balProb {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) (b : Fin (2 * k) → Bool) : ProbabilityMeasure (ℕ × ℕ) :=
  mixProb γ hγ0 hγ1 (uniformFinsetProb (balSet_nonempty hk b) (2 * j + 1)) (diracNatPair (0, 0))

private lemma balProb_mem_lechnerClass {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) (b : Fin (2 * k) → Bool) : balProb hγ0 hγ1 hk j b ∈ lechnerClass γ hγ0 hγ1 k j :=
  ⟨balSet k b, balSet_subset k b, balSet_nonempty hk b, rfl⟩

private lemma balProb_real_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) (b : Fin (2 * k) → Bool) :
    (balProb hγ0 hγ1 hk j b : Measure (ℕ × ℕ)).real {(0, 0)} = 1 - γ := by
  rw [balProb, mixProb_real_apply, uniformFinsetProb_real_singleton, diracNatPair_real_singleton]
  simp

private lemma balProb_real_pairPt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) (b : Fin (2 * k) → Bool) (i : Fin (2 * k)) (c : Bool) :
    (balProb hγ0 hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i c} =
      if b i = c then γ / (2 * k : ℝ) else 0 := by
  rw [balProb, mixProb_real_apply, pairPt, uniformFinsetProb_real_singleton,
    diracNatPair_real_singleton]
  simp only [mem_balSet_iff, balSet_card]
  have hne : (2 * i.1 + (if c then 1 else 0), 2 * j + 1) ≠ (0, 0) :=
    pairPt_ne_zero j i c
  simp only [hne, ↓reduceIte, mul_zero, add_zero, and_true]
  split_ifs <;> simp [div_eq_mul_inv]

private lemma balProb_support_compl_eq_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) (j : ℕ) (b : Fin (2 * k) → Bool) :
    (balProb hγ0 hγ1 hk j b : Measure (ℕ × ℕ))
      ((insert (0, 0) ((Finset.univ : Finset (Fin (2 * k) × Bool)).image
        fun ic ↦ pairPt j ic.1 ic.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))ᶜ = 0 := by
  let D₀ : Set (ℕ × ℕ) :=
    ((insert (0, 0) ((Finset.univ : Finset (Fin (2 * k) × Bool)).image
      fun ic ↦ pairPt j ic.1 ic.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
  have hD₀ : (balProb hγ0 hγ1 hk j b : Measure (ℕ × ℕ)) D₀ = 1 := by
    have hu : (uniformFinsetProb (balSet_nonempty hk b) (2 * j + 1) :
        Measure (ℕ × ℕ)) D₀ = 1 := by
      refine uniformFinsetProb_eq_one_of_subset _ _ fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(i, b i), Finset.mem_univ _, rfl⟩))
    have hd : Measure.dirac (0, 0) D₀ = 1 := by
      simp [Measure.dirac_apply' _ .of_discrete, D₀]
    rw [balProb, toMeasure_mixProb, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      toMeasure_diracNatPair, hu, hd, mul_one, mul_one,
      ← ENNReal.ofReal_add hγ0 (sub_nonneg.mpr hγ1), add_sub_cancel, ENNReal.ofReal_one]
  exact (prob_compl_eq_zero_iff .of_discrete).mpr hD₀

private lemma integral_pi_eq_sum_of_support {n : ℕ} (D₀ : Finset (ℕ × ℕ))
    (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] (hsupp : μ (D₀ : Set (ℕ × ℕ))ᶜ = 0)
    (f : (Fin n → ℕ × ℕ) → ℝ) (hf0 : ∀ S, 0 ≤ f S) (hf1 : ∀ S, f S ≤ 1) :
    ∫ S, f S ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∑ S ∈ Fintype.piFinset (fun _ : Fin n ↦ D₀), (∏ t : Fin n, μ.real {S t}) * f S := by
  let ν : Measure (Fin n → ℕ × ℕ) := Measure.pi fun _ : Fin n ↦ μ
  let T : Finset (Fin n → ℕ × ℕ) := Fintype.piFinset fun _ : Fin n ↦ D₀
  have hT_set : (T : Set (Fin n → ℕ × ℕ)) = Set.univ.pi fun _ ↦ (D₀ : Set (ℕ × ℕ)) := by
    ext S; simp [T]
  have hD₀_one : μ (D₀ : Set (ℕ × ℕ)) = 1 := (prob_compl_eq_zero_iff .of_discrete).mp hsupp
  have hT_one : ν (T : Set (Fin n → ℕ × ℕ)) = 1 := by rw [hT_set, Measure.pi_pi]; simp [hD₀_one]
  have hTc_zero : ν (T : Set (Fin n → ℕ × ℕ))ᶜ = 0 :=
    (prob_compl_eq_zero_iff .of_discrete).mpr hT_one
  have hf_int : Integrable f ν :=
    Integrable.of_bound (measurable_of_countable_discrete f).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun S ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 S)]; exact hf1 S)
  have hcompl_zero : ∫ S in (T : Set (Fin n → ℕ × ℕ))ᶜ, f S ∂ν = 0 := by
    rw [Measure.restrict_eq_zero.mpr hTc_zero, integral_zero_measure]
  have hunion : (T : Set (Fin n → ℕ × ℕ)) = ⋃ S ∈ T, ({S} : Set (Fin n → ℕ × ℕ)) := by
    ext x; simp
  calc ∫ S, f S ∂ν
      = ∫ S in (T : Set (Fin n → ℕ × ℕ)), f S ∂ν +
          ∫ S in (T : Set (Fin n → ℕ × ℕ))ᶜ, f S ∂ν :=
        (integral_add_compl .of_discrete hf_int).symm
    _ = ∫ S in ⋃ S ∈ T, ({S} : Set (Fin n → ℕ × ℕ)), f S ∂ν := by
        rw [hcompl_zero, add_zero, hunion]
    _ = ∑ S ∈ T, ∫ x in ({S} : Set (Fin n → ℕ × ℕ)), f x ∂ν :=
        integral_biUnion_finset T (fun _ _ ↦ measurableSet_singleton _)
          (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy) fun _ _ ↦ hf_int.integrableOn
    _ = ∑ S ∈ T, (∏ t : Fin n, μ.real {S t}) * f S := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [integral_singleton, smul_eq_mul]
        congr 1
        have hsing : ({S} : Set (Fin n → ℕ × ℕ)) = Set.univ.pi fun t ↦ ({S t} : Set (ℕ × ℕ)) := by
          ext x; simp [funext_iff]
        rw [Measure.real_def, hsing, Measure.pi_pi, ENNReal.toReal_prod]
        rfl

private lemma sum_pi_bool_eval {J : Type*} [Fintype J] [DecidableEq J] (i₀ : J) (f : Bool → ℝ) :
    ∑ x : J → Bool, f (x i₀) =
      ((Fintype.card (J → Bool) : ℝ) / 2) * (f false + f true) := by
  let flip : (J → Bool) → (J → Bool) := fun x ↦ Function.update x i₀ (!(x i₀))
  have hflip_invol : Function.Involutive flip := fun x ↦ by
    ext j; by_cases hj : j = i₀ <;> simp [flip, hj]
  have hsum_flip : ∑ x : J → Bool, f (x i₀) = ∑ x : J → Bool, f ((flip x) i₀) :=
    (Fintype.sum_bijective flip hflip_invol.bijective _ _ fun _ ↦ rfl).symm
  have hdouble : 2 * ∑ x : J → Bool, f (x i₀) =
      (Fintype.card (J → Bool) : ℝ) * (f false + f true) := by
    calc 2 * ∑ x : J → Bool, f (x i₀)
        = ∑ x : J → Bool, f (x i₀) + ∑ x : J → Bool, f ((flip x) i₀) := by
          rw [two_mul]; nth_rw 2 [hsum_flip]
      _ = ∑ x : J → Bool, (f (x i₀) + f (!(x i₀))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [flip]
      _ = ∑ _ : J → Bool, (f false + f true) :=
          Finset.sum_congr rfl fun x _ ↦ by cases x i₀ <;> simp [add_comm]
      _ = (Fintype.card (J → Bool) : ℝ) * (f false + f true) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

private lemma pairPt_finset_disjoint {j m : ℕ} (U₀ : Finset (Fin m)) :
    ∀ i ∈ U₀, ∀ i' ∈ U₀, i ≠ i' →
      Disjoint ({pairPt j i false, pairPt j i true} : Finset (ℕ × ℕ))
        ({pairPt j i' false, pairPt j i' true} : Finset (ℕ × ℕ)) := by
  intro i _ i' _ hii'
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with h | h <;> exact hii' (pairPt_inj h).1

private lemma measureReal_biUnion_pairPt {j m : ℕ} (U₀ : Finset (Fin m))
    (μ : ProbabilityMeasure (ℕ × ℕ)) :
    (μ : Measure (ℕ × ℕ)).real
      ((U₀.biUnion fun i ↦ {pairPt j i false, pairPt j i true} : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) =
      ∑ i ∈ U₀, ((μ : Measure (ℕ × ℕ)).real {pairPt j i false} +
        (μ : Measure (ℕ × ℕ)).real {pairPt j i true}) := by
  have hne : ∀ i : Fin m, pairPt j i false ≠ pairPt j i true := fun i h ↦
    Bool.false_ne_true (pairPt_inj h).2
  rw [Measure.real_def]
  have hdisj : (U₀ : Set (Fin m)).PairwiseDisjoint
      fun i ↦ ({pairPt j i false, pairPt j i true} : Set (ℕ × ℕ)) := fun i hi i' hi' hii' ↦ by
    have hd := pairPt_finset_disjoint (j := j) U₀ i hi i' hi' hii'
    simpa [Finset.disjoint_coe] using hd
  have hbi : ((U₀.biUnion fun i ↦ {pairPt j i false, pairPt j i true} : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) = ⋃ i ∈ U₀, ({pairPt j i false, pairPt j i true} : Set (ℕ × ℕ)) := by
    ext z; simp
  rw [hbi, measure_biUnion_finset hdisj (fun _ _ ↦ .of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpair : ({pairPt j i false, pairPt j i true} : Set (ℕ × ℕ)) =
      {pairPt j i false} ∪ {pairPt j i true} := Set.insert_eq _ _
  rw [hpair, measure_union (Set.disjoint_singleton.mpr (hne i)) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

private lemma lowerbound_inner_average {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {k j : ℕ}
    (hk : 1 ≤ k) (U₀ : Finset (Fin (2 * k))) (hU_half : 2 * U₀.card > 2 * k)
    (y : {i : Fin (2 * k) // i ∉ U₀} → Bool) (q : ProbabilityMeasure (ℕ × ℕ)) :
    (∑ x : {i : Fin (2 * k) // i ∈ U₀} → Bool,
      if probTvDist (q : Measure (ℕ × ℕ))
          (balProb hγ0.le hγ1 hk j (fun i ↦ if hi : i ∈ U₀ then x ⟨i, hi⟩ else y ⟨i, hi⟩) :
            Measure (ℕ × ℕ)) ≤ γ / 8
      then (1 : ℝ) else 0) ≤
        (3 / 4 : ℝ) * (Fintype.card ({i : Fin (2 * k) // i ∈ U₀} → Bool) : ℝ) := by
  let X := {i : Fin (2 * k) // i ∈ U₀} → Bool
  let bOf : X → Fin (2 * k) → Bool := fun x i ↦ if hi : i ∈ U₀ then x ⟨i, hi⟩ else y ⟨i, hi⟩
  let N : ℝ := (Fintype.card X : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  let u : ℝ := (U₀.card : ℝ) / (2 * k : ℝ)
  have hu_half : 1 / 2 < u := by
    rw [one_div, lt_div_iff₀ hk_pos]
    have hlt : (2 * k : ℝ) < 2 * (U₀.card : ℝ) := by exact_mod_cast hU_half
    linarith
  have hu_pos : 0 < u := lt_trans (by norm_num) hu_half
  let m_U : ℝ := ∑ i ∈ U₀,
    ((q : Measure (ℕ × ℕ)).real {pairPt j i false} +
      (q : Measure (ℕ × ℕ)).real {pairPt j i true})
  let E_U : Set (ℕ × ℕ) :=
    ((U₀.biUnion fun i ↦ {pairPt j i false, pairPt j i true} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
  have hE_U_q : (q : Measure (ℕ × ℕ)).real E_U = m_U := measureReal_biUnion_pairPt U₀ q
  have hE_U_p : ∀ b : Fin (2 * k) → Bool,
      (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real E_U = u * γ := by
    intro b
    rw [measureReal_biUnion_pairPt]
    have hterm : ∑ i ∈ U₀,
        ((balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false} +
          (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true}) =
        ∑ _ ∈ U₀, (γ / (2 * k : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [balProb_real_pairPt, balProb_real_pairPt]; cases b i <;> simp
    rw [hterm, Finset.sum_const, nsmul_eq_mul]; simp only [u]; ring
  by_cases hmU : (u + 1 / 4) * γ < m_U
  · have hzero : ∀ x : X, ¬ (probTvDist (q : Measure (ℕ × ℕ))
        (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)) ≤ γ / 8) := by
      intro x htv
      have hbd := abs_measureReal_sub_le_probTvDist (q : Measure (ℕ × ℕ))
        (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)) (.of_discrete : MeasurableSet E_U)
      rw [hE_U_q, hE_U_p (bOf x)] at hbd
      linarith [(le_abs_self _).trans hbd]
    have hsum0 : (∑ x : X, if probTvDist (q : Measure (ℕ × ℕ))
        (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)) ≤ γ / 8
        then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hzero x]
    rw [hsum0]; positivity
  · push Not at hmU
    let Y_U : (Fin (2 * k) → Bool) → ℝ := fun b ↦
      (1 / 2 : ℝ) * ∑ i ∈ U₀,
        (|(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
            (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false}| +
          |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
            (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true}|)
    have hY_le_tv : ∀ b : Fin (2 * k) → Bool,
        Y_U b ≤ probTvDist (q : Measure (ℕ × ℕ)) (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)) := by
      intro b
      rw [probTvDist_def, tvDist_eq_tsum_abs_singleton]
      let F₀ : Finset (ℕ × ℕ) := U₀.biUnion fun i ↦ {pairPt j i false, pairPt j i true}
      have hF_sum : ∑ z ∈ F₀, |(q : Measure (ℕ × ℕ)).real {z} -
          (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {z}| =
          ∑ i ∈ U₀,
            (|(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
                (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false}| +
              |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
                (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true}|) := by
        rw [Finset.sum_biUnion (pairPt_finset_disjoint U₀)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_pair fun h ↦
          Bool.false_ne_true (pairPt_inj h).2
      have hle_tsum := (summable_abs_measureReal_singleton_sub (μ := (q : Measure (ℕ × ℕ)))
        (ν := (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)))).sum_le_tsum F₀ fun _ _ ↦ abs_nonneg _
      have hY_eq : Y_U b = (1 / 2 : ℝ) * ∑ z ∈ F₀, |(q : Measure (ℕ × ℕ)).real {z} -
          (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {z}| := by simp only [Y_U, hF_sum]
      linarith
    have hY_ub : ∀ b : Fin (2 * k) → Bool, Y_U b ≤ (u + 1 / 8) * γ := by
      intro b
      have hsum_le : ∑ i ∈ U₀,
          (|(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false}| +
            |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true}|) ≤
          m_U + u * γ := by
        have hterm_le : ∀ i ∈ U₀,
            |(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false}| +
            |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true}| ≤
            ((q : Measure (ℕ × ℕ)).real {pairPt j i false} +
              (q : Measure (ℕ × ℕ)).real {pairPt j i true}) + (γ / (2 * k : ℝ)) := by
          intro i _
          have hq0 : 0 ≤ (q : Measure (ℕ × ℕ)).real {pairPt j i false} := measureReal_nonneg
          have hq1 : 0 ≤ (q : Measure (ℕ × ℕ)).real {pairPt j i true} := measureReal_nonneg
          have hp0 : 0 ≤ (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false} :=
            measureReal_nonneg
          have hp1 : 0 ≤ (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true} :=
            measureReal_nonneg
          have h1 : |(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false}| ≤
              (q : Measure (ℕ × ℕ)).real {pairPt j i false} +
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false} :=
            abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          have h2 : |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true}| ≤
              (q : Measure (ℕ × ℕ)).real {pairPt j i true} +
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true} :=
            abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          have hp_sum : (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i false} +
              (balProb hγ0.le hγ1 hk j b : Measure (ℕ × ℕ)).real {pairPt j i true} =
              γ / (2 * k : ℝ) := by
            rw [balProb_real_pairPt, balProb_real_pairPt]; cases b i <;> simp
          linarith
        calc ∑ i ∈ U₀, _ ≤ ∑ i ∈ U₀, (((q : Measure (ℕ × ℕ)).real {pairPt j i false} +
              (q : Measure (ℕ × ℕ)).real {pairPt j i true}) + (γ / (2 * k : ℝ))) :=
            Finset.sum_le_sum hterm_le
          _ = m_U + u * γ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; simp only [m_U, u]; ring
      change (1 / 2 : ℝ) * _ ≤ (u + 1 / 8) * γ
      linarith
    have hY_exp : N * (u * γ / 2) ≤ ∑ x : X, Y_U (bOf x) := by
      have hswap : ∑ x : X, Y_U (bOf x) =
          (1 / 2 : ℝ) * ∑ i ∈ U₀, ∑ x : X,
            (|(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
                (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i false}| +
              |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
                (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i true}|) := by
        simp only [Y_U, ← Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm_exp : ∀ i ∈ U₀, N * (γ / (2 * k : ℝ)) ≤
          ∑ x : X,
            (|(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
                (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i false}| +
              |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
                (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i true}|) := by
        intro i hi
        let q0 := (q : Measure (ℕ × ℕ)).real {pairPt j i false}
        let q1 := (q : Measure (ℕ × ℕ)).real {pairPt j i true}
        let w0 := γ / (2 * k : ℝ)
        let f : Bool → ℝ := fun c ↦
          |q0 - (if c = false then w0 else 0)| + |q1 - (if c = true then w0 else 0)|
        have hstep : ∑ x : X,
            (|q0 - (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i false}| +
              |q1 - (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i true}|) =
            ∑ x : X, f (x ⟨i, hi⟩) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [balProb_real_pairPt, balProb_real_pairPt]
            simp [bOf, hi, f, w0]
        rw [hstep, sum_pi_bool_eval (J := ↥U₀) ⟨i, hi⟩ f]
        have hf_sum : 2 * w0 ≤ f false + f true := by
          have hw0 : 0 ≤ w0 := by positivity
          have htri0 : w0 ≤ |q0 - w0| + |q0| := by
            have h := abs_sub_le w0 q0 0
            rw [sub_zero, sub_zero, abs_of_nonneg hw0, abs_sub_comm] at h
            exact h
          have htri1 : w0 ≤ |q1 - w0| + |q1| := by
            have h := abs_sub_le w0 q1 0
            rw [sub_zero, sub_zero, abs_of_nonneg hw0, abs_sub_comm] at h
            exact h
          simp only [f, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, sub_zero]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hf_sum (by positivity : 0 ≤ N / 2)
        linarith
      calc N * (u * γ / 2)
          = (1 / 2 : ℝ) * ∑ _ ∈ U₀, N * (γ / (2 * k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; simp only [u]; ring
        _ ≤ (1 / 2 : ℝ) * ∑ i ∈ U₀, ∑ x : X,
            (|(q : Measure (ℕ × ℕ)).real {pairPt j i false} -
                (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i false}| +
              |(q : Measure (ℕ × ℕ)).real {pairPt j i true} -
                (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)).real {pairPt j i true}|) := by
            gcongr with i hi; exact hterm_exp i hi
        _ = ∑ x : X, Y_U (bOf x) := hswap.symm
    let M : ℝ := (u + 1 / 8) * γ
    have hZ_sum : ∑ x : X, (M - Y_U (bOf x)) ≤ N * ((u / 2 + 1 / 8) * γ) := by
      have h1 : ∑ x : X, (M - Y_U (bOf x)) = N * M - ∑ x : X, Y_U (bOf x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc ∑ x : X, (M - Y_U (bOf x)) = N * M - ∑ x : X, Y_U (bOf x) := h1
        _ ≤ N * M - N * (u * γ / 2) := sub_le_sub_left hY_exp _
        _ = N * ((u / 2 + 1 / 8) * γ) := by simp only [M]; ring
    have h_markov : (∑ x : X,
        if probTvDist (q : Measure (ℕ × ℕ))
            (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)) ≤ γ / 8
        then (1 : ℝ) else 0) * (u * γ) ≤ N * ((u / 2 + 1 / 8) * γ) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun x _ ↦ ?_).trans hZ_sum
      split_ifs with htv
      · have hYx := (hY_le_tv (bOf x)).trans htv
        simp only [M, one_mul]; linarith
      · simp only [zero_mul, sub_nonneg]; exact hY_ub (bOf x)
    have h_ratio : (u / 2 + 1 / 8) * γ < (3 / 4 : ℝ) * (u * γ) := by
      have hlt : u / 2 + 1 / 8 < (3 / 4 : ℝ) * u := by linarith
      simpa [mul_assoc] using mul_lt_mul_of_pos_right hlt hγ0
    have h_lt : (∑ x : X,
        if probTvDist (q : Measure (ℕ × ℕ))
            (balProb hγ0.le hγ1 hk j (bOf x) : Measure (ℕ × ℕ)) ≤ γ / 8
        then (1 : ℝ) else 0) * (u * γ) < ((3 / 4 : ℝ) * N) * (u * γ) := by
      have hmul := mul_lt_mul_of_pos_left h_ratio hN_pos
      linarith
    exact (le_of_lt (lt_of_mul_lt_mul_right h_lt (mul_pos hu_pos hγ0).le))

/-- Lechner--Ben-David finite-sample lower bound (`lemma:lowerbound`, `Arxiv_version.tex:575-578`):
for `0 < γ ≤ 1`, `n < k`, and any Markov kernel learner `A` using `n` samples, there exists
`p ∈ lechnerClass γ hγ0 hγ1 k j` with `¬ LearnsDist A p p (γ / 8) (1 / 7)`. -/
theorem lemma_lowerbound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k j : ℕ) {n : ℕ} (hnk : n < k)
    (A : Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ))) [IsMarkovKernel A] :
    ∃ p ∈ lechnerClass γ hγ0.le hγ1 k j, ¬ LearnsDist A p p (γ / 8) (1 / 7) := by
  have hk : 1 ≤ k := Nat.one_le_of_lt hnk
  let B := Fin (2 * k) → Bool
  let p : B → ProbabilityMeasure (ℕ × ℕ) := fun b ↦ balProb hγ0.le hγ1 hk j b
  let D₀ : Finset (ℕ × ℕ) :=
    insert (0, 0) ((Finset.univ : Finset (Fin (2 * k) × Bool)).image fun ic ↦ pairPt j ic.1 ic.2)
  let T : Finset (Fin n → ℕ × ℕ) := Fintype.piFinset fun _ : Fin n ↦ D₀
  let w : B → (Fin n → ℕ × ℕ) → ℝ := fun b S ↦ ∏ t : Fin n, (p b : Measure (ℕ × ℕ)).real {S t}
  let score : B → ℝ := fun b ↦
    ∫ S, (A S).real {q : ProbabilityMeasure (ℕ × ℕ) |
      probTvDist (q : Measure (ℕ × ℕ)) (p b : Measure (ℕ × ℕ)) ≤ γ / 8}
      ∂(Measure.pi fun _ : Fin n ↦ (p b : Measure (ℕ × ℕ)))
  have hscore_eq : ∀ b : B, score b = ∑ S ∈ T, w b S * (A S).real
      {q : ProbabilityMeasure (ℕ × ℕ) |
        probTvDist (q : Measure (ℕ × ℕ)) (p b : Measure (ℕ × ℕ)) ≤ γ / 8} := fun b ↦
    integral_pi_eq_sum_of_support D₀ (p b : Measure (ℕ × ℕ))
      (balProb_support_compl_eq_zero hγ0.le hγ1 hk j b) _
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
  have hw_nonneg : ∀ b S, 0 ≤ w b S := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  have h_sum_w : ∀ b : B, ∑ S ∈ T, w b S = 1 := fun b ↦ by
    have h1 : ∫ _ : Fin n → ℕ × ℕ, (1 : ℝ)
        ∂(Measure.pi fun _ : Fin n ↦ (p b : Measure (ℕ × ℕ))) = 1 := by simp
    have h2 := integral_pi_eq_sum_of_support D₀ (p b : Measure (ℕ × ℕ))
      (balProb_support_compl_eq_zero hγ0.le hγ1 hk j b) (fun _ : Fin n → ℕ × ℕ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [mul_one] at h2
    exact h2.symm.trans h1
  have hS_bound : ∀ S ∈ T,
      ∑ b : B, w b S * (A S).real {q : ProbabilityMeasure (ℕ × ℕ) |
        probTvDist (q : Measure (ℕ × ℕ)) (p b : Measure (ℕ × ℕ)) ≤ γ / 8} ≤
      (3 / 4 : ℝ) * ∑ b : B, w b S := by
    intro S hS
    have hS_mem : ∀ t : Fin n, S t ∈ D₀ := fun t ↦ (Fintype.mem_piFinset.mp hS) t
    let E : B → Set (ProbabilityMeasure (ℕ × ℕ)) := fun b ↦
      {q : ProbabilityMeasure (ℕ × ℕ) |
        probTvDist (q : Measure (ℕ × ℕ)) (p b : Measure (ℕ × ℕ)) ≤ γ / 8}
    have hE_meas : ∀ b : B, MeasurableSet (E b) := fun b ↦
      measurableSet_ball_probTvDist (p b) (γ / 8)
    have hint_eq : ∑ b : B, w b S * (A S).real (E b) =
        ∫ q, (∑ b : B, w b S * (E b).indicator 1 q) ∂(A S) := by
      have hind : ∀ b : B, w b S * (A S).real (E b) =
          ∫ q, w b S * (E b).indicator 1 q ∂(A S) := fun b ↦ by
        rw [integral_const_mul, integral_indicator_one (hE_meas b)]
      simp_rw [hind]
      exact (integral_finsetSum Finset.univ fun b _ ↦
        ((integrable_const (1 : ℝ)).indicator (hE_meas b)).const_mul (w b S)).symm
    rw [hint_eq]
    have hpt_le : ∀ q : ProbabilityMeasure (ℕ × ℕ),
        ∑ b : B, w b S * (E b).indicator 1 q ≤ (3 / 4 : ℝ) * ∑ b : B, w b S := by
      intro q
      let seen : Finset (Fin (2 * k)) := Finset.univ.filter fun i : Fin (2 * k) ↦
        ∃ t : Fin n, S t = pairPt j i false ∨ S t = pairPt j i true
      let U₀ : Finset (Fin (2 * k)) := Finset.univ \ seen
      have hseen_le : seen.card ≤ n := by
        let g : Fin n → Finset (Fin (2 * k)) := fun t ↦
          Finset.univ.filter fun i : Fin (2 * k) ↦
            S t = pairPt j i false ∨ S t = pairPt j i true
        have hsub : seen ⊆ Finset.univ.biUnion g := fun i hi ↦ by
          rcases (Finset.mem_filter.mp hi).2 with ⟨t, ht⟩
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
        have hg_card : ∀ t : Fin n, (g t).card ≤ 1 := fun t ↦
          Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
            rcases (Finset.mem_filter.mp hi₁).2 with h1 | h1 <;>
              rcases (Finset.mem_filter.mp hi₂).2 with h2 | h2 <;>
              exact (pairPt_inj (h1.symm.trans h2)).1
        calc seen.card ≤ (Finset.univ.biUnion g).card := Finset.card_le_card hsub
          _ ≤ ∑ t : Fin n, (g t).card := Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun t _ ↦ hg_card t
          _ = n := by simp
      have hU_half : 2 * U₀.card > 2 * k := by
        have hcompl : U₀.card = 2 * k - seen.card := by simp [U₀, Finset.card_sdiff]
        omega
      let e := Equiv.piEquivPiSubtypeProd (fun i : Fin (2 * k) ↦ i ∈ U₀) (fun _ ↦ Bool)
      let X := {i : Fin (2 * k) // i ∈ U₀} → Bool
      let Y := {i : Fin (2 * k) // i ∉ U₀} → Bool
      let bJoin : X → Y → B := fun x y i ↦ if hi : i ∈ U₀ then x ⟨i, hi⟩ else y ⟨i, hi⟩
      have hw_indep : ∀ (x₁ x₂ : X) (y : Y), w (bJoin x₁ y) S = w (bJoin x₂ y) S := by
        intro x₁ x₂ y
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hSt := hS_mem t
        simp only [D₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hSt
        rcases hSt with h0 | ⟨⟨i, c⟩, hpt⟩
        · rw [h0, balProb_real_zero, balProb_real_zero]
        · rw [← hpt, balProb_real_pairPt, balProb_real_pairPt]
          have hi_seen : i ∈ seen := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, ⟨t, by cases c <;> simp [hpt]⟩⟩
          have hi_notU : i ∉ U₀ := by simp [U₀, hi_seen]
          simp [bJoin, hi_notU]
      let x₀ : X := fun _ ↦ false
      have he_lhs : ∑ b : B, w b S * (E b).indicator 1 q =
          ∑ y : Y, w (bJoin x₀ y) S * ∑ x : X,
            (if probTvDist (q : Measure (ℕ × ℕ)) (p (bJoin x y) : Measure (ℕ × ℕ)) ≤ γ / 8
              then (1 : ℝ) else 0) := by
        rw [← Fintype.sum_equiv e.symm
            (fun p' : X × Y ↦ w (bJoin p'.1 p'.2) S * (E (bJoin p'.1 p'.2)).indicator 1 q)
            (fun b : B ↦ w b S * (E b).indicator 1 q) (fun _ ↦ rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hw_indep x x₀ y, Set.indicator_apply]
        rfl
      have he_rhs : (3 / 4 : ℝ) * ∑ b : B, w b S =
          ∑ y : Y, w (bJoin x₀ y) S * ((3 / 4 : ℝ) * (Fintype.card X : ℝ)) := by
        rw [← Fintype.sum_equiv e.symm (fun p' : X × Y ↦ w (bJoin p'.1 p'.2) S)
            (fun b : B ↦ w b S) (fun _ ↦ rfl),
          Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsum_x : ∑ x : X, w (bJoin x y) S = (Fintype.card X : ℝ) * w (bJoin x₀ y) S := by
          rw [Finset.sum_congr rfl fun x _ ↦ hw_indep x x₀ y, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
        rw [hsum_x]; ring
      rw [he_lhs, he_rhs]
      refine Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (lowerbound_inner_average hγ0 hγ1 hk U₀ hU_half y q)
          (hw_nonneg _ _)
    have hconst_int : Integrable (fun _ : ProbabilityMeasure (ℕ × ℕ) ↦
        (3 / 4 : ℝ) * ∑ b : B, w b S) (A S) := integrable_const _
    have hsum_int : Integrable (fun q ↦ ∑ b : B, w b S * (E b).indicator 1 q) (A S) :=
      integrable_finsetSum _ fun b _ ↦
        ((integrable_const (1 : ℝ) :
          Integrable (fun _ ↦ (1 : ℝ)) (A S)).indicator (hE_meas b)).const_mul (w b S)
    calc ∫ q, (∑ b : B, w b S * (E b).indicator 1 q) ∂(A S)
        ≤ ∫ _ : ProbabilityMeasure (ℕ × ℕ), (3 / 4 : ℝ) * ∑ b : B, w b S ∂(A S) :=
          integral_mono hsum_int hconst_int hpt_le
      _ = (3 / 4 : ℝ) * ∑ b : B, w b S := by simp
  have htotal : ∑ b : B, score b ≤ (3 / 4 : ℝ) * (Fintype.card B : ℝ) := by
    calc ∑ b : B, score b
        = ∑ b : B, ∑ S ∈ T, w b S * (A S).real
            {q : ProbabilityMeasure (ℕ × ℕ) |
              probTvDist (q : Measure (ℕ × ℕ)) (p b : Measure (ℕ × ℕ)) ≤ γ / 8} :=
            Finset.sum_congr rfl fun b _ ↦ hscore_eq b
      _ = ∑ S ∈ T, ∑ b : B, w b S * (A S).real
            {q : ProbabilityMeasure (ℕ × ℕ) |
              probTvDist (q : Measure (ℕ × ℕ)) (p b : Measure (ℕ × ℕ)) ≤ γ / 8} := Finset.sum_comm
      _ ≤ ∑ S ∈ T, (3 / 4 : ℝ) * ∑ b : B, w b S := Finset.sum_le_sum hS_bound
      _ = (3 / 4 : ℝ) * ∑ b : B, ∑ S ∈ T, w b S := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (3 / 4 : ℝ) * (Fintype.card B : ℝ) := by simp [h_sum_w]
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  by_contra h_all
  push Not at h_all
  have h_ge : ∀ b : B, (6 / 7 : ℝ) ≤ score b := fun b ↦ by
    have hb := h_all (p b) (balProb_mem_lechnerClass hγ0.le hγ1 hk j b)
    rw [learnsDist_iff_integral] at hb
    change 1 - 1 / 7 ≤ score b at hb
    linarith
  have h_sum_ge : (6 / 7 : ℝ) * (Fintype.card B : ℝ) ≤ ∑ b : B, score b := by
    calc (6 / 7 : ℝ) * (Fintype.card B : ℝ)
        = ∑ _ : B, (6 / 7 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b : B, score b := Finset.sum_le_sum fun b _ ↦ h_ge b
  linarith

end LechnerLowerBound

/-! ### 5. Non-robustness of `Q_g` and main separation theorems (`claim:Q_grobust`,
`thm:realizable-not-subtractive`, `thm:realizable-not-agnostic`, and informal versions) -/

section NonRobustnessAndMainTheorems

/-- `claim:Q_grobust` (`Arxiv_version.tex:506-509`): for any superlinear `g : ℕ → ℕ` and any
`α > 0`, `Q_g g` is not subtractively `α`-robustly learnable. -/
theorem claim_Q_grobust {g : ℕ → ℕ}
    (hg : ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (g t : ℝ))
    {α : ℝ} (hα : 0 < α) : ¬ IsAlphaSubtractivelyRobustlyLearnable (Q_g g) α := by
  intro hlearn
  rw [isAlphaSubtractivelyRobustlyLearnable_iff] at hlearn
  rcases hlearn with ⟨A, hK, nC, hspec⟩
  obtain ⟨N, hN⟩ := hg (8 * (α + 2) + 1)
  let j : ℕ := max N 2
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) (le_max_right N 2)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hg_big : 8 * (α + 2) * (j : ℝ) < (g j : ℝ) := by
    have h1 := hN j (le_max_left N 2); linarith
  have h16j : (16 : ℝ) * (j : ℝ) < (g j : ℝ) := by
    have : (16 : ℝ) * (j : ℝ) < 8 * (α + 2) * (j : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hj_pos
    linarith
  have hjk : j ≤ g j := by
    have : (j : ℝ) ≤ (g j : ℝ) := by linarith
    exact_mod_cast this
  have hgj_gt1 : 1 < g j := by
    have : (1 : ℝ) < (g j : ℝ) := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right N 2
      linarith
    exact_mod_cast this
  have hgj_pos : (0 : ℝ) < (g j : ℝ) := by positivity
  let η : ℝ := 1 / (g j : ℝ)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := (div_lt_one hgj_pos).mpr (by exact_mod_cast hgj_gt1)
  let γ : ℝ := (1 / (j : ℝ) - 1 / (g j : ℝ)) / (1 - 1 / (g j : ℝ))
  have hnum_pos : 0 < 1 / (j : ℝ) - 1 / (g j : ℝ) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hj_pos
      (by exact_mod_cast (by linarith : (j : ℝ) < (g j : ℝ))))
  have hden_pos : 0 < 1 - 1 / (g j : ℝ) := sub_pos.mpr hη1
  have hγ0 : 0 < γ := div_pos hnum_pos hden_pos
  have hγ1 : γ ≤ 1 := by
    rw [div_le_one hden_pos]
    have hj_le1 : 1 / (j : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj1) hj_pos.le
    linarith
  let ε : ℝ := 1 / (g j : ℝ)
  let δ : ℝ := 1 / 7
  let k : ℕ := nC ε δ + 1
  have := hK ε δ (nC ε δ)
  obtain ⟨p, hp_mem, hp_fail⟩ :=
    lemma_lowerbound hγ0 hγ1 k j (Nat.lt_succ_self _) (A ε δ (nC ε δ))
  rcases (mem_lechnerClass_iff.mp hp_mem) with ⟨A₀, _, hAne, rfl⟩
  let i : ℕ := finSubsetCode A₀
  have hgj_sub1 : (g j : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgj_gt1.ne')
  have hq_mix : mixProb η hη0.le hη1.le (diracNatPair (i, 2 * j + 2))
      (mixProb γ hγ0.le hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))) ∈
      Q_g g := by
    have h_eq : mixProb η hη0.le hη1.le (diracNatPair (i, 2 * j + 2))
        (mixProb γ hγ0.le hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))) =
        qDist i j (g j) hj1 hjk := by
      apply ProbabilityMeasure.toMeasure_injective
      have hc1 : (1 - η) * γ = 1 / (j : ℝ) - 1 / (g j : ℝ) := by
        simp only [η, γ]; field_simp [hden_pos.ne', hj_pos.ne', hgj_pos.ne', hgj_sub1]
      have hc2 : (1 - η) * (1 - γ) = 1 - 1 / (j : ℝ) := by
        simp only [η, γ]; field_simp [hden_pos.ne', hj_pos.ne', hgj_pos.ne', hgj_sub1]; ring
      have hu_eq : (uniformFinsetProb hAne (2 * j + 1) : Measure (ℕ × ℕ)) =
          (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) : Measure (ℕ × ℕ)) := by
        rw [toMeasure_uniformFinsetProb, toMeasure_uniformFinsetProb,
          finSubsetEnum_finSubsetCode hAne]
      rw [toMeasure_mixProb, toMeasure_mixProb, toMeasure_qDist, toMeasure_diracNatPair,
        toMeasure_diracNatPair, hu_eq, smul_add, smul_smul, smul_smul,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hη1.le),
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hη1.le), hc1, hc2]
      abel
    rw [h_eq]
    exact qDist_mem_Q_g i j hj1 hjk
  have hlearn_p := @hspec η hη0 hη1
    (mixProb γ hγ0.le hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0)))
    ⟨diracNatPair (i, 2 * j + 2), hq_mix⟩ ε δ hη0 hη1 (by norm_num) (by norm_num)
    (nC ε δ) le_rfl
  have h_err_le : α * η + ε ≤ γ / 8 := by
    have hgj_sub1 : (0 : ℝ) < (g j : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hgj_gt1)
    have h_poly : 8 * (α + 1) * (j : ℝ) * ((g j : ℝ) - 1) ≤
        (g j : ℝ) * ((g j : ℝ) - (j : ℝ)) := by
      have hdiff : (g j : ℝ) - (8 * α + 9) * (j : ℝ) > 0 := by linarith
      nlinarith
    have h1 : α * η + ε = (α + 1) / (g j : ℝ) := by simp only [η, ε]; ring
    have h2 : γ / 8 = ((g j : ℝ) - (j : ℝ)) / (8 * (j : ℝ) * ((g j : ℝ) - 1)) := by
      simp only [γ]; field_simp [hj_pos.ne', hgj_pos.ne', hden_pos.ne', hgj_sub1.ne']
    rw [h1, h2, div_le_div_iff₀ hgj_pos (by positivity)]
    convert h_poly using 1 <;> ring
  exact hp_fail (hlearn_p.mono h_err_le le_rfl)

/-- Formal Theorem `thm:realizable-not-subtractive` (`Arxiv_version.tex:411-417`): for any
monotone superlinear `g : ℕ → ℕ`, `Q_g g` is realizably learnable with sample complexity
`⌈log(1 / δ) * g ⌊1 / ε⌋₊⌉₊`, yet for every `α : ℝ`, `Q_g g` is not subtractively
`α`-robustly learnable. -/
theorem thm_realizable_not_subtractive {g : ℕ → ℕ} (hg_mono : Monotone g)
    (hg_super : ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (g t : ℝ)) :
    IsRealizablyLearnableWith (Q_g g)
        (fun ε δ ↦ Nat.ceil (Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ))) ∧
      ∀ α : ℝ, ¬ IsAlphaSubtractivelyRobustlyLearnable (Q_g g) α := by
  refine ⟨claim_Q_grealizable hg_mono, fun α hα ↦ ?_⟩
  by_cases hpos : 0 < α
  · exact claim_Q_grobust hg_super hpos hα
  · push Not at hpos
    exact claim_Q_grobust hg_super zero_lt_one (hα.mono (hpos.trans zero_le_one))

/-- Formal Theorem `thm:realizable-not-agnostic` (`Arxiv_version.tex:419-425`): for any monotone
superlinear `g : ℕ → ℕ`, `Q_g g` is realizably learnable with sample complexity
`⌈log(1 / δ) * g ⌊1 / ε⌋₊⌉₊`, yet for every `α : ℝ`, `Q_g g` is not `α`-robustly
(agnostically) learnable. -/
theorem thm_realizable_not_agnostic {g : ℕ → ℕ} (hg_mono : Monotone g)
    (hg_super : ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (g t : ℝ)) :
    IsRealizablyLearnableWith (Q_g g)
        (fun ε δ ↦ Nat.ceil (Real.log (1 / δ) * (g (Nat.floor (1 / ε)) : ℝ))) ∧
      ∀ α : ℝ, ¬ IsAlphaRobustlyLearnable (Q_g g) α := by
  refine ⟨claim_Q_grealizable hg_mono, fun α hα ↦ ?_⟩
  have h1 : IsAlphaRobustlyLearnable (Q_g g) (max α 1) := hα.mono (le_max_left α 1)
  have hmax : 0 ≤ max α 1 := le_trans zero_le_one (le_max_right α 1)
  exact (thm_realizable_not_subtractive hg_mono hg_super).2 (max α 1) (h1.subtractive hmax)

private lemma sq_superlinear :
    ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (((fun n : ℕ ↦ n ^ 2) t : ℕ) : ℝ) := by
  intro c
  refine ⟨Nat.ceil c, fun t ht ↦ ?_⟩
  have hct : c ≤ (t : ℝ) := (Nat.ceil_le).mp ht
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  calc
    c * (t : ℝ) ≤ (t : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hct ht0
    _ = (((t ^ 2 : ℕ) : ℝ)) := by push_cast; ring

/-- Informal Theorem `thm:informal:realizable-not-subtractive` (`Arxiv_version.tex:221-223`):
there exists a distribution class over `ℕ × ℕ` that is realizably learnable but not subtractively
`α`-robustly learnable for any `α : ℝ`. -/
theorem thm_informal_realizable_not_subtractive :
    ∃ C : Set (ProbabilityMeasure (ℕ × ℕ)),
      IsRealizablyLearnable C ∧ ∀ α : ℝ, ¬ IsAlphaSubtractivelyRobustlyLearnable C α := by
  let g : ℕ → ℕ := fun t ↦ t ^ 2
  have hg_mono : Monotone g := fun a b hab ↦ Nat.pow_le_pow_left hab 2
  have h := thm_realizable_not_subtractive hg_mono sq_superlinear
  exact ⟨Q_g g, (isRealizablyLearnable_iff _).mpr ⟨_, h.1⟩, h.2⟩

/-- Informal Theorem `thm:informal:realizable-not-robust` (`Arxiv_version.tex:215-217`):
there exists a distribution class over `ℕ × ℕ` that is realizably learnable but not robustly
(agnostically) learnable. -/
theorem thm_informal_realizable_not_robust :
    ∃ C : Set (ProbabilityMeasure (ℕ × ℕ)),
      C.Nonempty ∧ IsRealizablyLearnable C ∧ ¬ IsRobustlyLearnable C := by
  let g : ℕ → ℕ := fun t ↦ t ^ 2
  have hg_mono : Monotone g := fun a b hab ↦ Nat.pow_le_pow_left hab 2
  have h := thm_realizable_not_agnostic hg_mono sq_superlinear
  have hC_ne : (Q_g g).Nonempty := q_g_nonempty_of_superlinear sq_superlinear
  refine ⟨Q_g g, hC_ne, (isRealizablyLearnable_iff _).mpr ⟨_, h.1⟩, ?_⟩
  rw [isRobustlyLearnable_iff]
  rintro ⟨α, _, hα⟩
  exact h.2 α hα

end NonRobustnessAndMainTheorems

end Papers.arxiv_2406_17814

end
