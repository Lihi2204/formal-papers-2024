module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Jin, Shreyas Singh, Zhuo Zhang, AJ
   Hildebrand, "On the Continued Fraction Expansion of Almost All Real Numbers",
   arXiv:2403.16761, https://arxiv.org/abs/2403.16761, DOI:
   https://doi.org/10.2140/involve.2025.18.583. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing
public import PaperLib.Dynamics.Circle.Ostrowski
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Circle.ConvergentError
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Gauss–Kuzmin Theorem, Generalized Gauss–Kuzmin Theorem, and Subset Frequencies

This module formalizes the metric continued-fraction foundations of Alex Jin, Shreyas Singh,
Zhuo Zhang, and AJ Hildebrand, *On the Continued Fraction Expansion of Almost All Real Numbers*
(`arXiv:2403.16761`), under standard Lean axioms.

## Main declarations

- `digitFreq`, `subsetFreq`, `stringFreq`: empirical continued-fraction digit, subset, and finite
  string frequencies on `ℝ` via `Dynamics.cfPartQuotNat`.
- `gaussKuzminProb`, `stringProb`, `subsetProb`: limiting Gauss–Kuzmin single-digit, finite-string,
  and subset probabilities.
- `ae_tendsto_digitFreq`, `ae_tendsto_stringFreq`, `ae_tendsto_subsetFreq`,
  `subsetProb_eq_neg_logb_tprod`: almost-everywhere convergence theorems proved from ergodicity of
  `GenContFract.gaussMap`, Birkhoff's pointwise ergodic theorem, and exact Gauss measures of
  fundamental cylinders.

## Source correspondence

- `cf-paper-arxiv.tex`:
  `gaussKuzminProb`, `ae_tendsto_digitFreq`.
- `cf-paper-arxiv.tex`: `stringProb`, `ae_tendsto_stringFreq`.
- `cf-paper-arxiv.tex`:
  `subsetProb`, `subsetProb_eq_neg_logb_tprod`, `ae_tendsto_subsetFreq`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2403_16761

/-! ### Frequency Definitions and Limit Formulas -/

/-- The Gauss–Kuzmin single-digit probability `P(a) = log₂(1 + 1 / (a (a + 2)))`. -/
noncomputable def gaussKuzminProb (a : ℕ) : ℝ :=
  Real.logb 2 (1 + 1 / ((a : ℝ) * ((a : ℝ) + 2)))

/-- Definitional unfolding of `gaussKuzminProb`. -/
lemma gaussKuzminProb_def (a : ℕ) :
    gaussKuzminProb a = Real.logb 2 (1 + 1 / ((a : ℝ) * ((a : ℝ) + 2))) := rfl

/-- Empirical frequency `(1 / n) #{1 ≤ i ≤ n : a_i(x) = a}` of a single continued-fraction digit
`a` in `x : ℝ`. -/
noncomputable def digitFreq (a : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter fun i ↦ Dynamics.cfPartQuotNat x i = a).card : ℝ) / (n : ℝ)

/-- Empirical frequency `(1 / n) #{1 ≤ i ≤ n : a_i(x) ∈ A}` of continued-fraction digits of `x`
falling in a subset `A ⊆ ℕ`. -/
noncomputable def subsetFreq (A : Set ℕ) (x : ℝ) (n : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 n).filter fun i ↦ Dynamics.cfPartQuotNat x i ∈ A).card : ℝ) / (n : ℝ)

/-- Empirical frequency `(1 / n) #{1 ≤ i ≤ n : a_{i+1}(x) = a_1, ..., a_{i+k}(x) = a_k}` of a
finite digit string `a : Fin k → ℕ` in `x : ℝ`. -/
noncomputable def stringFreq {k : ℕ} (a : Fin k → ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter fun i ↦
    ∀ j : Fin k, Dynamics.cfPartQuotNat x (i + j.1 + 1) = a j).card : ℝ) / (n : ℝ)

/-- `1`-indexed extension of a finite digit string `a : Fin k → ℕ` to `ℕ → ℕ` (taking value `1`
outside `1 ≤ i ≤ k`), used to evaluate the finite convergents `[0; a_1, ..., a_k]`. -/
def stringSeq {k : ℕ} (a : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ k then a ⟨i - 1, by omega⟩ else 1

/-- Value of `stringSeq a` on `1 ≤ i ≤ k`. -/
lemma stringSeq_apply_of_mem {k : ℕ} (a : Fin k → ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    stringSeq a i = a ⟨i - 1, by omega⟩ := by
  simp [stringSeq, hi1, hik]

/-- Value of `stringSeq a` at `j.1 + 1` for `j : Fin k`. -/
@[simp]
lemma stringSeq_succ_fin {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    stringSeq a (j.1 + 1) = a j := by
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k := ⟨by omega, j.2⟩
  simp [stringSeq, hj]

/-- If every entry of `a : Fin k → ℕ` is at least `1`, then `stringSeq a i ≥ 1` for all `i`. -/
lemma one_le_stringSeq {k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j) (i : ℕ) :
    1 ≤ stringSeq a i := by
  unfold stringSeq
  split_ifs
  · exact ha _
  · exact le_rfl

/-- Generalized Gauss–Kuzmin string probability
`P(a) = |log₂(1 + (-1)^k / ((p_k + q_k)(q_k + q_{k-1})))|`. -/
noncomputable def stringProb {k : ℕ} (a : Fin k → ℕ) : ℝ :=
  |Real.logb 2 (1 + (-1 : ℝ) ^ k /
    (((GenContFract.cfNumSeqInt 0 (stringSeq a) k : ℝ) +
      (GenContFract.cfDenSeq (stringSeq a) k : ℝ)) *
     ((GenContFract.cfDenSeq (stringSeq a) k : ℝ) +
      (GenContFract.cfDenPrev (stringSeq a) k : ℝ))))|

/-- Definitional unfolding of `stringProb`. -/
lemma stringProb_def {k : ℕ} (a : Fin k → ℕ) :
    stringProb a = |Real.logb 2 (1 + (-1 : ℝ) ^ k /
      (((GenContFract.cfNumSeqInt 0 (stringSeq a) k : ℝ) +
        (GenContFract.cfDenSeq (stringSeq a) k : ℝ)) *
       ((GenContFract.cfDenSeq (stringSeq a) k : ℝ) +
        (GenContFract.cfDenPrev (stringSeq a) k : ℝ))))| := rfl

/-- Subset frequency formula `P(A) = log₂ ∏_{a ∈ A} (1 - 1 / (a + 1)^2)⁻¹`. -/
noncomputable def subsetProb (A : Set ℕ) : ℝ :=
  Real.logb 2 (∏' a : A, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹)

/-- Definitional unfolding of `subsetProb`. -/
lemma subsetProb_def (A : Set ℕ) :
    subsetProb A = Real.logb 2 (∏' a : A, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹) := rfl

/-! ### Elementary Identities for `gaussKuzminProb` -/

/-- Positivity `0 < 1 - 1 / (a + 1)^2` for every positive integer `a ≥ 1`. -/
lemma one_sub_inv_add_one_sq_pos {a : ℕ} (ha : 1 ≤ a) :
    0 < 1 - 1 / ((a : ℝ) + 1) ^ 2 := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hden : (1 : ℝ) < ((a : ℝ) + 1) ^ 2 := by nlinarith
  rw [sub_pos, div_lt_one (by linarith)]
  exact hden

/-- Elementary identity `1 + 1 / (a (a + 2)) = (1 - 1 / (a + 1)^2)⁻¹` for `a ≥ 1`. -/
lemma one_add_inv_mul_add_two_eq {a : ℕ} (ha : 1 ≤ a) :
    1 + 1 / ((a : ℝ) * ((a : ℝ) + 2)) = (1 - 1 / ((a : ℝ) + 1) ^ 2)⁻¹ := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
  have hsub : ((a : ℝ) + 1) ^ 2 - 1 = (a : ℝ) * ((a : ℝ) + 2) := by ring
  have hsub_ne : ((a : ℝ) + 1) ^ 2 - 1 ≠ 0 := by rw [hsub]; positivity
  field_simp [ha0, ha1, ha2, hsub_ne]
  ring

/-- Algebraic rewrite `P(a) = log₂ ((1 - 1 / (a + 1)^2)⁻¹)` for `a ≥ 1`. -/
lemma gaussKuzminProb_eq_logb_inv {a : ℕ} (ha : 1 ≤ a) :
    gaussKuzminProb a = Real.logb 2 (1 - 1 / ((a : ℝ) + 1) ^ 2)⁻¹ := by
  rw [gaussKuzminProb_def, one_add_inv_mul_add_two_eq ha]

/-- Equivalent form `P(a) = -log₂ (1 - 1 / (a + 1)^2)`. -/
lemma gaussKuzminProb_eq_neg_logb {a : ℕ} (ha : 1 ≤ a) :
    gaussKuzminProb a = -Real.logb 2 (1 - 1 / ((a : ℝ) + 1) ^ 2) := by
  rw [gaussKuzminProb_eq_logb_inv ha, Real.logb_inv]

/-- Positivity `0 < P(a)` for every positive integer digit `a ≥ 1`. -/
lemma gaussKuzminProb_pos {a : ℕ} (ha : 1 ≤ a) : 0 < gaussKuzminProb a := by
  rw [gaussKuzminProb_def]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : 0 < 1 / ((a : ℝ) * ((a : ℝ) + 2)) :=
    div_pos one_pos (mul_pos ha_pos (by linarith))
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Nonnegativity `0 ≤ P(a)` for every `a : ℕ`. -/
lemma gaussKuzminProb_nonneg (a : ℕ) : 0 ≤ gaussKuzminProb a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [gaussKuzminProb_def]
  · exact (gaussKuzminProb_pos ha).le

/-- Length-1 specialization: `stringProb ![a] = gaussKuzminProb a` for `a ≥ 1`. -/
lemma stringProb_singleton {a : ℕ} (ha : 1 ≤ a) :
    stringProb ![a] = gaussKuzminProb a := by
  rw [stringProb_def, gaussKuzminProb_eq_neg_logb ha]
  have hs1 : stringSeq ![a] 1 = a := by simp [stringSeq]
  simp only [GenContFract.cfNumSeqInt_one, zero_mul, zero_add, Int.cast_one,
    GenContFract.cfDenSeq_one, GenContFract.cfDenPrev_one, Nat.cast_one, hs1, pow_one]
  have ha1 : ((1 : ℝ) + (a : ℝ)) * ((a : ℝ) + 1) = ((a : ℝ) + 1) ^ 2 := by ring
  rw [ha1, neg_div, ← sub_eq_add_neg]
  have hpos : 0 < 1 - 1 / ((a : ℝ) + 1) ^ 2 := one_sub_inv_add_one_sq_pos ha
  have hlt1 : 1 - 1 / ((a : ℝ) + 1) ^ 2 < 1 := by
    have : 0 < 1 / ((a : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hneg : Real.logb 2 (1 - 1 / ((a : ℝ) + 1) ^ 2) < 0 :=
    Real.logb_neg (by norm_num) hpos hlt1
  rw [abs_of_neg hneg]

/-! ### Measure-Theoretic Lifting and Ergodic Lemmas -/

/-- Lift a `volume.restrict (Icc 0 1)`-a.e. property depending only on `Int.fract x` to a
Lebesgue-a.e. property on all of `ℝ`. -/
private lemma ae_volume_of_ae_restrict_Icc {P : ℝ → Prop}
    (hfract : ∀ x : ℝ, P x ↔ P (Int.fract x))
    (hIcc : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  rw [ae_iff] at hIcc ⊢
  let S : Set ℝ := {x : ℝ | ¬ P x}
  have hS_Icc : volume (S ∩ Icc (0 : ℝ) 1) = 0 := by
    simpa [S, Measure.restrict_apply' measurableSet_Icc] using hIcc
  have hcover : S = ⋃ m : ℤ, S ∩ Ico (m : ℝ) ((m : ℝ) + 1) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [show {a : ℝ | ¬ P a} = S from rfl, hcover]
  refine measure_iUnion_null fun m ↦ ?_
  have htrans : volume (S ∩ Ico (m : ℝ) ((m : ℝ) + 1)) =
      volume ((fun y : ℝ ↦ y + (m : ℝ)) ⁻¹' (S ∩ Ico (m : ℝ) ((m : ℝ) + 1))) :=
    (measure_preimage_add_right volume (m : ℝ) _).symm
  rw [htrans]
  refine measure_mono_null (fun y hy ↦ ?_) hS_Icc
  rcases hy with ⟨hyS, hy_lo, hy_hi⟩
  have hy01 : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfy : Int.fract (y + (m : ℝ)) = y := by
    rw [Int.fract_add_intCast, Int.fract_eq_self.mpr hy01]
  have hynotP : ¬ P y := by
    intro hPy
    exact hyS ((hfract (y + (m : ℝ))).mpr (hfy.symm ▸ hPy))
  exact ⟨hynotP, Ico_subset_Icc_self hy01⟩

/-- Lift a `gaussMeasure`-a.e. property depending only on `Int.fract x` to `volume`-a.e. on `ℝ`. -/
private lemma ae_volume_of_ae_gaussMeasure {P : ℝ → Prop}
    (hfract : ∀ x : ℝ, P x ↔ P (Int.fract x))
    (hgauss : ∀ᵐ x ∂GenContFract.gaussMeasure, P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), P x :=
  ae_volume_of_ae_restrict_Icc hfract
    (GenContFract.volume_restrict_Icc_absolutelyContinuous_gaussMeasure.ae_le hgauss)

/-- Almost every real number under `gaussMeasure` is irrational and lies in `(0, 1)`. -/
private lemma ae_irrational_mem_Ico_gaussMeasure :
    ∀ᵐ x ∂GenContFract.gaussMeasure, Irrational x ∧ x ∈ Ico (0 : ℝ) 1 := by
  have hIcc : ∀ᵐ x ∂GenContFract.gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact GenContFract.gaussMeasure_compl_Icc
  have hne1 : ∀ᵐ x ∂GenContFract.gaussMeasure, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  have hirr : ∀ᵐ x ∂GenContFract.gaussMeasure, Irrational x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ Irrational x} ⊆ Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦ by
      simpa [Irrational] using hx
    refine measure_mono_null hsub ?_
    apply GenContFract.gaussMeasure_absolutelyContinuous_volume_restrict_Icc
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)
  filter_upwards [hirr, hIcc, hne1] with x hx_irr hx_Icc hx1
  exact ⟨hx_irr, hx_Icc.1, lt_of_le_of_ne hx_Icc.2 hx1⟩

/-- Every iterate `gaussMap^[i] x` of an irrational `x ∈ [0, 1)` is irrational and in `[0, 1)`. -/
private lemma irrational_iterate_gaussMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x)
    (i : ℕ) :
    Irrational (GenContFract.gaussMap^[i] x) ∧ GenContFract.gaussMap^[i] x ∈ Ico (0 : ℝ) 1 := by
  have hmem := GenContFract.iterate_gaussMap_mem_Ico hx i
  refine ⟨?_, hmem⟩
  rw [GenContFract.irrational_iff_forall_one_le_cfDigit hmem]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hshift : GenContFract.cfDigit (GenContFract.gaussMap^[i] x) (m + 1) =
      GenContFract.cfDigit x (i + m + 1) := by
    simp [GenContFract.cfDigit_succ, ← Function.iterate_add_apply, add_comm]
  rw [hshift]
  exact (GenContFract.irrational_iff_forall_one_le_cfDigit hx).mp hirr (i + m + 1) (by omega)

/-- For `x ∈ [0, 1)`, `Dynamics.cfPartQuotNat x (i + 1) = GenContFract.cfDigit x (i + 1)`. -/
private lemma cfPartQuotNat_succ_eq_cfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (i : ℕ) :
    Dynamics.cfPartQuotNat x (i + 1) = GenContFract.cfDigit x (i + 1) :=
  (GenContFract.cfDigit_eq_cfPartQuotNat hx i).symm

/-- For every `x : ℝ` and `i : ℕ`, `Dynamics.cfPartQuotNat x (i + 1)` depends only on
`Int.fract x`. -/
private lemma cfPartQuotNat_succ_fract (x : ℝ) (i : ℕ) :
    Dynamics.cfPartQuotNat (Int.fract x) (i + 1) = Dynamics.cfPartQuotNat x (i + 1) := by
  simp [Dynamics.cfPartQuotNat_succ]

/-- Bridge to Mathlib's `GenContFract.of` partial quotients (`Real.partialQuotient`): for
Lebesgue-a.e. `x : ℝ`, `Dynamics.cfPartQuotNat x (k + 1) = x.partialQuotient k` for all `k : ℕ`. -/
theorem ae_cfPartQuotNat_eq_partialQuotient :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ k : ℕ,
      Dynamics.cfPartQuotNat x (k + 1) = x.partialQuotient k := by
  have hirr : ∀ᵐ x ∂(volume : Measure ℝ), Irrational x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ Irrational x} ⊆ Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦ by
      simpa [Irrational] using hx
    exact measure_mono_null hsub ((countable_range _).measure_zero volume)
  filter_upwards [hirr] with x hx k
  exact PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hx k

/-- Helper expressing the Birkhoff average of an indicator as a filtered `Finset.range` count. -/
private lemma birkhoffAverage_indicator_eq_card_range (T : ℝ → ℝ) (E : Set ℝ) (n : ℕ) (x : ℝ) :
    birkhoffAverage ℝ T (E.indicator (1 : ℝ → ℝ)) n x = by
      classical
      exact (((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) / (n : ℝ) := by
  classical
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : T^[i] x ∈ E <;> simp [Set.indicator, hi]

/-- Reindex a count over `Finset.Icc 1 n` to `Finset.range n`. -/
private lemma card_filter_Icc_eq_range (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.Icc 1 n).filter P).card = ((Finset.range n).filter fun j ↦ P (j + 1)).card := by
  refine Finset.card_bij (fun i _ ↦ i - 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hi.1.1] using hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    exact ⟨j + 1, ⟨⟨by omega, by omega⟩, hj.2⟩, by omega⟩

/-- Shifting a Birkhoff average by one step does not change its limit as `n → ∞`. -/
private lemma tendsto_shifted_birkhoffAverage {T : ℝ → ℝ} {E : Set ℝ} {x L : ℝ}
    (h : Tendsto (fun n ↦ birkhoffAverage ℝ T (E.indicator (1 : ℝ → ℝ)) n x) atTop (𝓝 L)) :
    Tendsto (fun n ↦ by
      classical
      exact (((Finset.Icc 1 n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
  classical
  have hdiff : Tendsto (fun n : ℕ ↦
      ((((Finset.Icc 1 n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) / (n : ℝ)) -
        birkhoffAverage ℝ T (E.indicator (1 : ℝ → ℝ)) n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [birkhoffAverage_indicator_eq_card_range, ← sub_div, Real.norm_eq_abs, abs_div,
      show |(n : ℝ)| = (n : ℝ) from abs_of_pos (Nat.cast_pos.mpr hn)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hsplit1 : ((Finset.Icc 1 n).filter fun i ↦ T^[i] x ∈ E).card +
        (if T^[0] x ∈ E then 1 else 0) =
        ((Finset.range (n + 1)).filter fun i ↦ T^[i] x ∈ E).card := by
      rw [Finset.range_eq_Ico]
      have hunion : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hunion, Finset.filter_insert]
      have h0 : 0 ∉ (Finset.Icc 1 n).filter (fun i ↦ T^[i] x ∈ E) := by simp
      split_ifs with h0E
      · rw [Finset.card_insert_of_notMem h0]
      · simp
    have hsplit2 : ((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card +
        (if T^[n] x ∈ E then 1 else 0) =
        ((Finset.range (n + 1)).filter fun i ↦ T^[i] x ∈ E).card := by
      rw [Finset.range_add_one, Finset.filter_insert]
      have hn_not : n ∉ (Finset.range n).filter (fun i ↦ T^[i] x ∈ E) := by simp
      split_ifs with hnE
      · rw [Finset.card_insert_of_notMem hn_not]
      · simp
    have h1r : (((Finset.Icc 1 n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) -
        (((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) =
        ((if T^[n] x ∈ E then 1 else 0 : ℕ) : ℝ) - ((if T^[0] x ∈ E then 1 else 0 : ℕ) : ℝ) := by
      have : (((Finset.Icc 1 n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) +
          ((if T^[0] x ∈ E then 1 else 0 : ℕ) : ℝ) =
          (((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) +
          ((if T^[n] x ∈ E then 1 else 0 : ℕ) : ℝ) := by
        exact_mod_cast hsplit1.trans hsplit2.symm
      linarith
    rw [h1r]
    split_ifs <;> norm_num
  simpa using hdiff.add h

/-! ### Exact Gauss Measure of Cylinders and Digit Sets -/

/-- The single-digit interval `Ioc (1 / (a + 1)) (1 / a)` has Gauss measure `gaussKuzminProb a`. -/
lemma gaussMeasure_real_digitInterval {a : ℕ} (ha : 1 ≤ a) :
    GenContFract.gaussMeasure.real (Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ))) =
      gaussKuzminProb a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  rw [GenContFract.gaussMeasure_real_Ioc (by positivity)
      (one_div_le_one_div_of_le ha_pos (by linarith)) ((div_le_one ha_pos).mpr ha1),
    GenContFract.gaussCDF_eq, GenContFract.gaussCDF_eq,
    ← sub_div, ← Real.log_div (by positivity) (by positivity), Real.log_div_log,
    gaussKuzminProb_def]
  congr 1
  have ha0 : (a : ℝ) ≠ 0 := ha_pos.ne'
  have ha1ne : (a : ℝ) + 1 ≠ 0 := by positivity
  have ha2ne : (a : ℝ) + 2 ≠ 0 := by positivity
  field_simp [ha0, ha1ne, ha2ne]
  ring

/-- For `a ≥ 1`, `x ∈ [0, 1)` satisfies `cfDigit x 1 = a` iff `x ∈ Ioc (1 / (a + 1)) (1 / a)`. -/
private lemma cfDigit_one_eq_iff_mem_Ioc {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    GenContFract.cfDigit x 1 = a ↔ x ∈ Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ)) := by
  have hdigit : GenContFract.cfDigit x 1 = a ↔ GenContFract.gaussDigit x = (a : ℤ) := by
    have hcast := GenContFract.cfDigit_succ_cast_int hx 0
    simp only [Function.iterate_zero_apply] at hcast
    constructor
    · intro h; rw [← hcast, h]
    · intro h; exact_mod_cast hcast.trans h
  rw [hdigit]
  have h1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  simpa [GenContFract.gaussDigit_def] using
    GenContFract.genGaussDigit_eq_iff_mem_Ioc_of_pos zero_lt_one x h1

/-- Pairwise disjointness of the digit intervals `Ioc (1 / (a + 1)) (1 / a)` for distinct
positive integers `a, b ≥ 1`. -/
private lemma disjoint_digitInterval {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    Disjoint (Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ)))
      (Ioc (1 / ((b : ℝ) + 1)) (1 / (b : ℝ))) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    have h1 : 1 / (b : ℝ) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith [hxa.1, hxb.2]
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    have h1 : 1 / (a : ℝ) ≤ 1 / ((b : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith [hxb.1, hxa.2]

/-- Exact Gauss measure of a closed fundamental cylinder `closedCylinder (stringSeq a) k`:
`gaussMeasure.real (closedCylinder (stringSeq a) k) = stringProb a`. -/
theorem gaussMeasure_real_closedCylinder_stringSeq {k : ℕ} (a : Fin k → ℕ)
    (ha : ∀ j, 1 ≤ a j) :
    GenContFract.gaussMeasure.real (GenContFract.closedCylinder (stringSeq a) k) =
      stringProb a := by
  have hseq : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ stringSeq a j := fun j _ _ ↦ one_le_stringSeq ha j
  have hsub : GenContFract.closedCylinder (stringSeq a) k ⊆ Icc (0 : ℝ) 1 :=
    GenContFract.closedCylinder_subset_Icc_zero_one hseq
  rw [GenContFract.closedCylinder_def] at hsub
  have hlt : GenContFract.cylinderLeft (stringSeq a) k <
      GenContFract.cylinderRight (stringSeq a) k :=
    GenContFract.cylinderLeft_lt_cylinderRight hseq
  have hL0 : 0 ≤ GenContFract.cylinderLeft (stringSeq a) k :=
    (hsub (Set.left_mem_Icc.mpr hlt.le)).1
  have hR1 : GenContFract.cylinderRight (stringSeq a) k ≤ 1 :=
    (hsub (Set.right_mem_Icc.mpr hlt.le)).2
  rw [GenContFract.closedCylinder_def, GenContFract.gaussMeasure_real_Icc hL0 hlt.le hR1]
  set p : ℝ := (GenContFract.cfNumSeqInt 0 (stringSeq a) k : ℝ)
  set p' : ℝ := (GenContFract.cfNumZeroPrev (stringSeq a) k : ℝ)
  set q : ℝ := (GenContFract.cfDenSeq (stringSeq a) k : ℝ)
  set q' : ℝ := (GenContFract.cfDenPrev (stringSeq a) k : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos hseq)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hp : 0 ≤ p := by
    dsimp [p]; exact_mod_cast GenContFract.cfNumSeqInt_zero_nonneg (stringSeq a) k
  have hp' : 0 ≤ p' := by
    dsimp [p']; exact_mod_cast GenContFract.cfNumZeroPrev_nonneg (stringSeq a) k
  have hpq : 0 < p + q := by linarith
  have hqq' : 0 < q + q' := by linarith
  have hcas : p' * q - p * q' = (-1 : ℝ) ^ k := by
    dsimp [p, p', q, q']
    exact_mod_cast GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub (stringSeq a) k
  set z : ℝ := p / q
  set y : ℝ := (p + p') / (q + q')
  have hz0 : 0 ≤ z := div_nonneg hp hq.le
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hqq'.le
  have hratio : (1 + y) / (1 + z) = 1 + (-1 : ℝ) ^ k / ((p + q) * (q + q')) := by
    have h1y : 1 + y = (p + p' + q + q') / (q + q') := by
      dsimp [y]; field_simp [hqq'.ne']; ring
    have h1z : 1 + z = (p + q) / q := by
      dsimp [z]; field_simp [hq.ne']; ring
    rw [h1y, h1z]
    field_simp [hq.ne', hpq.ne', hqq'.ne']
    linear_combination hcas
  have hdiff_yz : GenContFract.gaussCDF y - GenContFract.gaussCDF z =
      Real.logb 2 (1 + (-1 : ℝ) ^ k / ((p + q) * (q + q'))) := by
    rw [GenContFract.gaussCDF_eq, GenContFract.gaussCDF_eq, ← sub_div,
      ← Real.log_div (by linarith) (by linarith), Real.log_div_log, hratio]
  rw [stringProb_def]
  rcases Nat.even_or_odd k with he | ho
  · have hL : GenContFract.cylinderLeft (stringSeq a) k = z :=
      GenContFract.cylinderLeft_of_even (stringSeq a) he
    have hR : GenContFract.cylinderRight (stringSeq a) k = y :=
      GenContFract.cylinderRight_of_even (stringSeq a) he
    have hnn : 0 ≤ GenContFract.gaussCDF y - GenContFract.gaussCDF z := by
      rw [← hL, ← hR, ← GenContFract.gaussMeasure_real_Icc hL0 hlt.le hR1]
      exact MeasureTheory.measureReal_nonneg
    rw [hdiff_yz] at hnn
    rw [hL, hR, hdiff_yz]
    exact (abs_of_nonneg hnn).symm
  · have hL : GenContFract.cylinderLeft (stringSeq a) k = y :=
      GenContFract.cylinderLeft_of_odd (stringSeq a) ho
    have hR : GenContFract.cylinderRight (stringSeq a) k = z :=
      GenContFract.cylinderRight_of_odd (stringSeq a) ho
    have hnn : 0 ≤ GenContFract.gaussCDF z - GenContFract.gaussCDF y := by
      rw [← hL, ← hR, ← GenContFract.gaussMeasure_real_Icc hL0 hlt.le hR1]
      exact MeasureTheory.measureReal_nonneg
    have hneg : GenContFract.gaussCDF y - GenContFract.gaussCDF z ≤ 0 := by linarith
    rw [hdiff_yz] at hneg
    rw [hL, hR, abs_of_nonpos hneg, ← hdiff_yz]
    ring

/-! ### Gauss–Kuzmin Theorem -/

/-- Gauss–Kuzmin theorem: for every positive integer digit `a ≥ 1`, Lebesgue-almost every real
number `x : ℝ` has asymptotic continued-fraction digit frequency
`lim_{n → ∞} (1 / n) #{1 ≤ i ≤ n : a_i(x) = a} = log₂(1 + 1 / (a (a + 2)))`. -/
theorem ae_tendsto_digitFreq {a : ℕ} (ha : 1 ≤ a) :
    ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (digitFreq a x) atTop (𝓝 (gaussKuzminProb a)) := by
  apply ae_volume_of_ae_gaussMeasure
  · intro x
    have hfun : digitFreq a x = digitFreq a (Int.fract x) := by
      ext n
      unfold digitFreq
      apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / (n : ℝ))
      refine Finset.filter_congr fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [cfPartQuotNat_succ_fract]
    rw [hfun]
  let E : Set ℝ := Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ))
  have hbirk := GenContFract.ergodic_gaussMap.ae_tendsto_birkhoffAverage_indicator_prob
    (A := E) measurableSet_Ioc
  filter_upwards [hbirk, ae_irrational_mem_Ico_gaussMeasure] with x hx_birk ⟨_, hx01⟩
  have hfreq_eq : digitFreq a x =
      fun n ↦ birkhoffAverage ℝ GenContFract.gaussMap (E.indicator (1 : ℝ → ℝ)) n x := by
    ext n
    classical
    rw [birkhoffAverage_indicator_eq_card_range, digitFreq, card_filter_Icc_eq_range]
    apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / (n : ℝ))
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    rw [cfPartQuotNat_succ_eq_cfDigit hx01 j]
    have hstep : GenContFract.cfDigit x (j + 1) =
        GenContFract.cfDigit (GenContFract.gaussMap^[j] x) 1 := by
      simp [GenContFract.cfDigit_succ]
    rw [hstep, cfDigit_one_eq_iff_mem_Ioc ha (GenContFract.iterate_gaussMap_mem_Ico hx01 j)]
  rw [hfreq_eq, ← gaussMeasure_real_digitInterval ha]
  exact hx_birk

/-! ### Generalized Gauss–Kuzmin Theorem -/

/-- Generalized Gauss–Kuzmin theorem: for every `k : ℕ` and finite string `a : Fin k → ℕ` of
positive integers, Lebesgue-almost every `x : ℝ` has asymptotic string frequency
`lim_{n → ∞} (1 / n) #{1 ≤ i ≤ n : a_{i+1}(x) = a_1, ..., a_{i+k}(x) = a_k} = stringProb a`. -/
theorem ae_tendsto_stringFreq {k : ℕ} (a : Fin k → ℕ) (ha : ∀ j, 1 ≤ a j) :
    ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (stringFreq a x) atTop (𝓝 (stringProb a)) := by
  apply ae_volume_of_ae_gaussMeasure
  · intro x
    have hfun : stringFreq a x = stringFreq a (Int.fract x) := by
      ext n
      unfold stringFreq
      apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / (n : ℝ))
      refine Finset.filter_congr fun i _ ↦ ?_
      refine forall_congr' fun j ↦ ?_
      rw [cfPartQuotNat_succ_fract]
    rw [hfun]
  let C : Set ℝ := GenContFract.closedCylinder (stringSeq a) k
  have hC_meas : MeasurableSet C := (GenContFract.isClosed_closedCylinder _ _).measurableSet
  have hbirk := GenContFract.ergodic_gaussMap.ae_tendsto_birkhoffAverage_indicator_prob hC_meas
  have hseq : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ stringSeq a j := fun j _ _ ↦ one_le_stringSeq ha j
  filter_upwards [hbirk, ae_irrational_mem_Ico_gaussMeasure] with x hx_birk ⟨hx_irr, hx01⟩
  have hshift := tendsto_shifted_birkhoffAverage hx_birk
  rw [gaussMeasure_real_closedCylinder_stringSeq a ha] at hshift
  refine hshift.congr fun n ↦ ?_
  classical
  unfold stringFreq
  apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / (n : ℝ))
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro _
  obtain ⟨hi_irr, hi01⟩ := irrational_iterate_gaussMap hx01 hx_irr i
  rw [GenContFract.mem_closedCylinder_iff_of_irrational hi01 hi_irr hseq]
  constructor
  · intro h j
    have h1 := h (j.1 + 1) (by omega) j.2
    rw [stringSeq_succ_fin] at h1
    rw [cfPartQuotNat_succ_eq_cfDigit hx01 (i + j.1)]
    have hcf : GenContFract.cfDigit (GenContFract.gaussMap^[i] x) (j.1 + 1) =
        GenContFract.cfDigit x (i + j.1 + 1) := by
      simp [GenContFract.cfDigit_succ, ← Function.iterate_add_apply, add_comm]
    exact hcf.symm.trans h1
  · intro h m hm1 hmk
    have hj := h ⟨m - 1, by omega⟩
    rw [stringSeq_apply_of_mem a hm1 hmk]
    have hm_eq : i + (m - 1) + 1 = (i + m - 1) + 1 := by omega
    rw [hm_eq, cfPartQuotNat_succ_eq_cfDigit hx01 (i + m - 1)] at hj
    have hcf : GenContFract.cfDigit (GenContFract.gaussMap^[i] x) m =
        GenContFract.cfDigit x (i + m) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [show i + (r + 1) = (i + r) + 1 by omega]
      simp [GenContFract.cfDigit_succ, ← Function.iterate_add_apply, add_comm]
    have hidx : i + m - 1 + 1 = i + m := by omega
    rw [hidx] at hj
    exact hcf.trans hj

/-! ### Explicit Infinite-Product Formula for Subset Frequencies -/

/-- The union of digit intervals for a subset `A ⊆ ℕ` has Gauss measure equal to
`∑' a : A, gaussKuzminProb a`. -/
lemma hasSum_gaussKuzminProb_eq_gaussMeasure {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    HasSum (fun a : A ↦ gaussKuzminProb a)
      (GenContFract.gaussMeasure.real
        (⋃ a : A, Ioc (1 / (((a : ℕ) : ℝ) + 1)) (1 / ((a : ℕ) : ℝ)))) := by
  let s : A → Set ℝ := fun a ↦ Ioc (1 / (((a : ℕ) : ℝ) + 1)) (1 / ((a : ℕ) : ℝ))
  have hdisj : Pairwise (Disjoint on s) := fun a b hab ↦
    disjoint_digitInterval (hA a.1 a.2) (hA b.1 b.2) (fun h ↦ hab (Subtype.ext h))
  have hmeas : ∀ a : A, MeasurableSet (s a) := fun _ ↦ measurableSet_Ioc
  have hU : GenContFract.gaussMeasure (⋃ a : A, s a) = ∑' a : A, GenContFract.gaussMeasure (s a) :=
    measure_iUnion hdisj hmeas
  have hfin : (∑' a : A, GenContFract.gaussMeasure (s a)) ≠ ⊤ :=
    hU ▸ measure_ne_top GenContFract.gaussMeasure _
  have hsum_nn : Summable (fun a : A ↦ (GenContFract.gaussMeasure (s a)).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hfin
  have hhs_nn : HasSum (fun a : A ↦ (GenContFract.gaussMeasure (s a)).toNNReal)
      (GenContFract.gaussMeasure (⋃ a : A, s a)).toNNReal := by
    have h1 := ENNReal.tsum_toNNReal_eq (f := fun a : A ↦ GenContFract.gaussMeasure (s a))
      (fun a ↦ measure_ne_top GenContFract.gaussMeasure _)
    rw [← hU] at h1
    exact h1 ▸ hsum_nn.hasSum
  have hhs_r : HasSum (fun a : A ↦ GenContFract.gaussMeasure.real (s a))
      (GenContFract.gaussMeasure.real (⋃ a : A, s a)) := by
    simpa [MeasureTheory.measureReal_def, ENNReal.coe_toNNReal_eq_toReal] using
      NNReal.hasSum_coe.mpr hhs_nn
  refine hhs_r.congr_fun fun a ↦ ?_
  exact (gaussMeasure_real_digitInterval (hA a.1 a.2)).symm

/-- Summability of `gaussKuzminProb` over any subset `A ⊆ ℕ` of positive integers. -/
lemma summable_gaussKuzminProb {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    Summable (fun a : A ↦ gaussKuzminProb a) :=
  (hasSum_gaussKuzminProb_eq_gaussMeasure hA).summable

/-- Summability of `Real.log ((1 - 1 / (a + 1)^2)⁻¹)` over any subset `A ⊆ ℕ` of positive
integers. -/
lemma summable_log_one_sub_inv_sq_inv {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    Summable (fun a : A ↦ Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
  have h := (summable_gaussKuzminProb hA).mul_left (Real.log 2)
  refine h.congr fun a ↦ ?_
  rw [gaussKuzminProb_eq_logb_inv (hA a.1 a.2), Real.logb,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- Multipliability of `(1 - 1 / (a + 1)^2)⁻¹` over any subset `A ⊆ ℕ` of positive integers. -/
lemma multipliable_one_sub_inv_sq_inv {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    Multipliable (fun a : A ↦ (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
  Real.multipliable_of_summable_log
    (fun a ↦ inv_pos.mpr (one_sub_inv_add_one_sq_pos (hA a.1 a.2)))
    (summable_log_one_sub_inv_sq_inv hA)

/-- Multipliability of `1 - 1 / (a + 1)^2` over any subset `A ⊆ ℕ` of positive integers. -/
lemma multipliable_one_sub_inv_sq {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    Multipliable (fun a : A ↦ 1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2) := by
  refine Real.multipliable_of_summable_log
    (fun a ↦ one_sub_inv_add_one_sq_pos (hA a.1 a.2)) ?_
  simpa [Real.log_inv] using (summable_log_one_sub_inv_sq_inv hA).neg

/-- The infinite product `∏' a : A, (1 - 1 / (a + 1)^2)⁻¹` is strictly positive for any
`A ⊆ ℕ₊`. -/
lemma tprod_one_sub_inv_sq_inv_pos {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    0 < ∏' a : A, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
  have hexp := Real.rexp_tsum_eq_tprod
    (fun a : A ↦ inv_pos.mpr (one_sub_inv_add_one_sq_pos (hA a.1 a.2)))
    (summable_log_one_sub_inv_sq_inv hA)
  rw [← hexp]
  exact Real.exp_pos _

/-- Bridge between the sum of Gauss–Kuzmin probabilities and the infinite-product formula:
`subsetProb A = ∑' a : A, gaussKuzminProb a`. -/
theorem subsetProb_eq_tsum {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    subsetProb A = ∑' a : A, gaussKuzminProb a := by
  have hexp := Real.rexp_tsum_eq_tprod
    (fun a : A ↦ inv_pos.mpr (one_sub_inv_add_one_sq_pos (hA a.1 a.2)))
    (summable_log_one_sub_inv_sq_inv hA)
  rw [subsetProb_def, ← hexp, Real.logb, Real.log_exp]
  have hdiv : (∑' a : A, Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹) / Real.log 2 =
      ∑' a : A, Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹ / Real.log 2 :=
    (tsum_div_const (f := fun a : A ↦ Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹)
      (a := Real.log 2)).symm
  rw [hdiv]
  refine tsum_congr fun a ↦ ?_
  rw [gaussKuzminProb_eq_logb_inv (hA a.1 a.2), Real.logb]

/-- Negated-product form of `subsetProb`:
`subsetProb A = -log₂ ∏_{a ∈ A} (1 - 1 / (a + 1)^2)`. -/
theorem subsetProb_eq_neg_logb_tprod {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    subsetProb A = -Real.logb 2 (∏' a : A, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)) := by
  rw [subsetProb_eq_tsum hA]
  have hlog : Summable (fun a : A ↦ Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)) := by
    simpa [Real.log_inv] using (summable_log_one_sub_inv_sq_inv hA).neg
  have hexp := Real.rexp_tsum_eq_tprod
    (fun a : A ↦ one_sub_inv_add_one_sq_pos (hA a.1 a.2)) hlog
  rw [← hexp, Real.logb, Real.log_exp, ← neg_div]
  have hneg : -(∑' a : A, Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)) =
      ∑' a : A, -Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2) :=
    (tsum_neg (f := fun a : A ↦ Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2))).symm
  rw [hneg]
  have hdiv : (∑' a : A, -Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)) / Real.log 2 =
      ∑' a : A, (-Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)) / Real.log 2 :=
    (tsum_div_const (f := fun a : A ↦ -Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2))
      (a := Real.log 2)).symm
  rw [hdiv]
  refine tsum_congr fun a ↦ ?_
  rw [gaussKuzminProb_eq_neg_logb (hA a.1 a.2), Real.logb, neg_div]

/-- Explicit infinite-product formula for subset digit frequencies: for any subset `A ⊆ ℕ` of
positive integers, Lebesgue-almost every real number `x : ℝ` has asymptotic subset digit frequency
`lim_{n → ∞} (1 / n) #{1 ≤ i ≤ n : a_i(x) ∈ A} = subsetProb A`. -/
theorem ae_tendsto_subsetFreq {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (subsetFreq A x) atTop (𝓝 (subsetProb A)) := by
  apply ae_volume_of_ae_gaussMeasure
  · intro x
    have hfun : subsetFreq A x = subsetFreq A (Int.fract x) := by
      ext n
      classical
      unfold subsetFreq
      apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / (n : ℝ))
      refine Finset.filter_congr fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [cfPartQuotNat_succ_fract]
    rw [hfun]
  let E : Set ℝ := ⋃ a : A, Ioc (1 / (((a : ℕ) : ℝ) + 1)) (1 / ((a : ℕ) : ℝ))
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
  have hbirk := GenContFract.ergodic_gaussMap.ae_tendsto_birkhoffAverage_indicator_prob hE_meas
  have hE_prob : GenContFract.gaussMeasure.real E = subsetProb A := by
    rw [subsetProb_eq_tsum hA]
    exact (hasSum_gaussKuzminProb_eq_gaussMeasure hA).tsum_eq.symm
  filter_upwards [hbirk, ae_irrational_mem_Ico_gaussMeasure] with x hx_birk ⟨_, hx01⟩
  have hfreq_eq : subsetFreq A x =
      fun n ↦ birkhoffAverage ℝ GenContFract.gaussMap (E.indicator (1 : ℝ → ℝ)) n x := by
    ext n
    classical
    rw [birkhoffAverage_indicator_eq_card_range, subsetFreq, card_filter_Icc_eq_range]
    apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / (n : ℝ))
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    rw [cfPartQuotNat_succ_eq_cfDigit hx01 j]
    have hstep : GenContFract.cfDigit x (j + 1) =
        GenContFract.cfDigit (GenContFract.gaussMap^[j] x) 1 := by
      simp [GenContFract.cfDigit_succ]
    rw [hstep]
    simp only [E, mem_iUnion]
    constructor
    · intro hmem
      refine ⟨⟨_, hmem⟩, ?_⟩
      exact (cfDigit_one_eq_iff_mem_Ioc (hA _ hmem)
        (GenContFract.iterate_gaussMap_mem_Ico hx01 j)).mp rfl
    · rintro ⟨⟨a, haA⟩, hxIoc⟩
      have hdig := (cfDigit_one_eq_iff_mem_Ioc (hA a haA)
        (GenContFract.iterate_gaussMap_mem_Ico hx01 j)).mpr hxIoc
      rwa [hdig]
  rw [hfreq_eq, ← hE_prob]
  exact hx_birk

end Papers.arxiv_2403_16761
