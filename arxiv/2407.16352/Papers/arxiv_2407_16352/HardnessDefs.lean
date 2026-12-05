module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, "Hardness and
   Approximability of Dimension Reduction on the Probability Simplex", arXiv:2407.16352 (v1),
   https://arxiv.org/abs/2407.16352v1, DOI: https://doi.org/10.3390/a17070296. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16352.Defs
public import PaperLib.Computability.Complexity.ThreePartition.Defs

import PaperLib.Computability.Complexity.ThreePartition.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

/-!
# Probability Simplex Dimension Reduction: Hardness Carriers, Encoding, and Sorting

Formalizes the decision problem carrier, witnesses, prefix-free unary bit-string encoding, and
descending counting sort used in Section 3 of Roberto Bruno, *"Hardness and Approximability of
Dimension Reduction on the Probability Simplex"* (`arXiv:2407.16352v1`), under standard Lean
axioms.

## Main declarations

- **Simplex aggregation carrier & language**: `SimplexAggInstance`,
  `SimplexAggInstance.IsWellFormed`, `SimplexAggInstance.dist`,
  `SimplexAggInstance.IsWellFormed.dist_mem_sortedPosSimplexSet`,
  `SimplexAggInstance.HasAggWithin`, `simplexAggLanguage`, `yesWitnessSimplexAgg`,
  `noWitnessSimplexAgg`, `exists_mem_and_not_mem_simplexAggLanguage`.
- **Unary encoding**: `encodeUnarySimplexAgg`, `encodeUnarySimplexAgg_injective`.
- **Descending counting sort**: `descCountSort`, `descCountSort_perm`,
  `descCountSort_pairwise`, `descCountSort_isWellFormed_iff`,
  `descCountSort_hasThreePartition_iff`.

## Source correspondence

In `arXiv:2407.16352v1` (`ArXiv.tex`, Section 3):
- Decision problem formulation: `SimplexAggInstance`, `SimplexAggInstance.IsWellFormed`,
  `SimplexAggInstance.dist`, `SimplexAggInstance.HasAggWithin`, `simplexAggLanguage`,
  `encodeUnarySimplexAgg`.
- Without-loss-of-generality non-increasing ordering assumption (`ArXiv.tex`, lines 337–338):
  `descCountSort`, `descCountSort_perm`, `descCountSort_pairwise`,
  `descCountSort_isWellFormed_iff`, `descCountSort_hasThreePartition_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_16352

open ProbabilityTheory InformationTheory Computability

/-! ### Section 1: Simplex Aggregation Carrier, Language, and Witnesses -/

/-- Rational decision instance for KL-divergence simplex aggregation: target reduced dimension
`targetDim` ($m$), positive non-increasing integer weights `weights` ($w_0, \dots, w_{n-1}$)
defining $p_i = w_i / \sum_j w_j$, and divergence bound ratio `boundNum / boundDen` for
$\log_2(\mathrm{boundNum} / \mathrm{boundDen})$. -/
@[ext] structure SimplexAggInstance where
  /-- Target reduced simplex dimension $m$. -/
  targetDim : ℕ
  /-- Integer probability numerators $w_0, \dots, w_{n-1}$. -/
  weights : List ℕ
  /-- Numerator of the divergence cap ratio. -/
  boundNum : ℕ
  /-- Denominator of the divergence cap ratio. -/
  boundDen : ℕ
  deriving DecidableEq, Repr

namespace SimplexAggInstance

/-- Well-formedness of a `SimplexAggInstance`: $0 < m < n$, weights are non-increasing and
strictly positive, and the divergence cap ratio satisfies $0 < D \le N$. -/
def IsWellFormed (I : SimplexAggInstance) : Prop :=
  0 < I.targetDim ∧ I.targetDim < I.weights.length ∧ I.weights.Pairwise (· ≥ ·) ∧
    (∀ w ∈ I.weights, 0 < w) ∧ 0 < I.boundDen ∧ I.boundDen ≤ I.boundNum

/-- Definitional unfolding of `SimplexAggInstance.IsWellFormed`. -/
lemma isWellFormed_def (I : SimplexAggInstance) :
    I.IsWellFormed = (0 < I.targetDim ∧ I.targetDim < I.weights.length ∧
      I.weights.Pairwise (· ≥ ·) ∧ (∀ w ∈ I.weights, 0 < w) ∧
      0 < I.boundDen ∧ I.boundDen ≤ I.boundNum) := by rfl

/-- Equivalence characterization of `SimplexAggInstance.IsWellFormed`. -/
@[simp, grind =]
lemma isWellFormed_iff {I : SimplexAggInstance} :
    I.IsWellFormed ↔ 0 < I.targetDim ∧ I.targetDim < I.weights.length ∧
      I.weights.Pairwise (· ≥ ·) ∧ (∀ w ∈ I.weights, 0 < w) ∧
      0 < I.boundDen ∧ I.boundDen ≤ I.boundNum := Iff.rfl

namespace IsWellFormed

lemma targetDim_pos {I : SimplexAggInstance} (h : I.IsWellFormed) : 0 < I.targetDim :=
  (isWellFormed_iff.mp h).1

lemma targetDim_lt {I : SimplexAggInstance} (h : I.IsWellFormed) :
    I.targetDim < I.weights.length :=
  (isWellFormed_iff.mp h).2.1

lemma targetDim_le {I : SimplexAggInstance} (h : I.IsWellFormed) :
    I.targetDim ≤ I.weights.length :=
  h.targetDim_lt.le

lemma pairwise {I : SimplexAggInstance} (h : I.IsWellFormed) :
    I.weights.Pairwise (· ≥ ·) :=
  (isWellFormed_iff.mp h).2.2.1

lemma weights_pos {I : SimplexAggInstance} (h : I.IsWellFormed) {w : ℕ} (hw : w ∈ I.weights) :
    0 < w :=
  (isWellFormed_iff.mp h).2.2.2.1 w hw

lemma boundDen_pos {I : SimplexAggInstance} (h : I.IsWellFormed) : 0 < I.boundDen :=
  (isWellFormed_iff.mp h).2.2.2.2.1

lemma boundDen_le {I : SimplexAggInstance} (h : I.IsWellFormed) : I.boundDen ≤ I.boundNum :=
  (isWellFormed_iff.mp h).2.2.2.2.2

end IsWellFormed

/-- Normalized probability distribution on `Fin I.weights.length` induced by `I.weights`. -/
noncomputable def dist (I : SimplexAggInstance) : Fin I.weights.length → ℝ :=
  fun i ↦ (I.weights[i.1]'i.2 : ℝ) / (I.weights.sum : ℝ)

/-- Definitional unfolding of `SimplexAggInstance.dist`. -/
lemma dist_def (I : SimplexAggInstance) :
    I.dist = fun i : Fin I.weights.length ↦ (I.weights[i.1]'i.2 : ℝ) / (I.weights.sum : ℝ) := by
  rfl

/-- Pointwise evaluation of `SimplexAggInstance.dist`. -/
@[simp, grind =]
lemma dist_apply (I : SimplexAggInstance) (i : Fin I.weights.length) :
    I.dist i = (I.weights[i.1]'i.2 : ℝ) / (I.weights.sum : ℝ) := by rfl

private lemma sum_fin_getElem (ws : List ℕ) :
    ∑ i : Fin ws.length, ws[i.1]'i.2 = ws.sum := by
  rw [← List.sum_ofFn (f := fun i : Fin ws.length ↦ ws[i.1]'i.2), List.ofFn_getElem]

/-- For a well-formed `SimplexAggInstance`, `I.dist` lies in `sortedPosSimplexSet`. -/
theorem IsWellFormed.dist_mem_sortedPosSimplexSet {I : SimplexAggInstance}
    (hwf : I.IsWellFormed) : I.dist ∈ sortedPosSimplexSet I.weights.length := by
  have hlen : 0 < I.weights.length := lt_trans hwf.targetDim_pos hwf.targetDim_lt
  have h0_pos : 0 < I.weights[0]'hlen := hwf.weights_pos (List.getElem_mem hlen)
  have hsum_nat : 0 < I.weights.sum := by
    have h0_le : I.weights[0]'hlen ≤ I.weights.sum := by
      rw [← sum_fin_getElem I.weights]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hlen⟩ : Fin I.weights.length))
    omega
  have hsum_pos : (0 : ℝ) < (I.weights.sum : ℝ) := Nat.cast_pos.mpr hsum_nat
  have hp_pairwise := List.pairwise_iff_getElem.mp hwf.pairwise
  rw [mem_sortedPosSimplexSet_iff, isSortedPosSimplex_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) hsum_pos.le
  · simp only [dist_apply, ← Finset.sum_div]
    have hsum_cast : (∑ i : Fin I.weights.length, (I.weights[i.1]'i.2 : ℝ)) =
        (I.weights.sum : ℝ) := by exact_mod_cast sum_fin_getElem I.weights
    rw [hsum_cast, div_self hsum_pos.ne']
  · simp only [dist_apply]
    refine div_le_div_of_nonneg_right ?_ hsum_pos.le
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact Nat.cast_le.mpr (hp_pairwise i.1 j.1 i.2 j.2 hlt)
  · exact div_pos (Nat.cast_pos.mpr (hwf.weights_pos (List.getElem_mem i.2))) hsum_pos

/-- Decision predicate for `SimplexAggInstance`: `I` is well-formed and admits an aggregation
`q ∈ aggregationSet I.dist I.targetDim` with base-2 KL divergence at most
$\log_2(\mathrm{boundNum} / \mathrm{boundDen})$. -/
def HasAggWithin (I : SimplexAggInstance) : Prop :=
  ∃ hwf : I.IsWellFormed, ∃ q ∈ aggregationSet I.dist I.targetDim,
    klDivBase2 hwf.targetDim_le q I.dist ≤ Real.logb 2 ((I.boundNum : ℝ) / I.boundDen)

/-- Definitional unfolding of `SimplexAggInstance.HasAggWithin`. -/
lemma hasAggWithin_def (I : SimplexAggInstance) :
    I.HasAggWithin = (∃ hwf : I.IsWellFormed, ∃ q ∈ aggregationSet I.dist I.targetDim,
      klDivBase2 hwf.targetDim_le q I.dist ≤
        Real.logb 2 ((I.boundNum : ℝ) / I.boundDen)) := by rfl

/-- Equivalence characterization of `SimplexAggInstance.HasAggWithin`. -/
@[simp, grind =]
lemma hasAggWithin_iff {I : SimplexAggInstance} :
    I.HasAggWithin ↔ ∃ hwf : I.IsWellFormed, ∃ q ∈ aggregationSet I.dist I.targetDim,
      klDivBase2 hwf.targetDim_le q I.dist ≤
        Real.logb 2 ((I.boundNum : ℝ) / I.boundDen) := Iff.rfl

end SimplexAggInstance

/-- The canonical KL-divergence simplex aggregation decision language. -/
def simplexAggLanguage : Set SimplexAggInstance := {I | I.HasAggWithin}

/-- Definitional unfolding of `simplexAggLanguage`. -/
lemma simplexAggLanguage_def : simplexAggLanguage = {I | I.HasAggWithin} := by rfl

/-- Membership characterization of `simplexAggLanguage`. -/
@[simp, grind =]
lemma mem_simplexAggLanguage_iff {I : SimplexAggInstance} :
    I ∈ simplexAggLanguage ↔ I.HasAggWithin := Iff.rfl

/-- Concrete YES-instance witness for `simplexAggLanguage`: `m = 2`, weights `[1, 1, 1, 1]`,
cap `logb 2 (2 / 1) = 1`, attained by `q = (1/2, 1/2)`. -/
def yesWitnessSimplexAgg : SimplexAggInstance := ⟨2, [1, 1, 1, 1], 2, 1⟩

/-- Definitional unfolding of `yesWitnessSimplexAgg`. -/
lemma yesWitnessSimplexAgg_def :
    yesWitnessSimplexAgg = ⟨2, [1, 1, 1, 1], 2, 1⟩ := by rfl

/-- Concrete NO-instance witness for `simplexAggLanguage`: `m = 2`, weights `[2, 1, 1]`,
cap `logb 2 (1 / 1) = 0`, where Lemma 1 forces `klDivBase2 ≥ -logb 2 (3/4) > 0`. -/
def noWitnessSimplexAgg : SimplexAggInstance := ⟨2, [2, 1, 1], 1, 1⟩

/-- Definitional unfolding of `noWitnessSimplexAgg`. -/
lemma noWitnessSimplexAgg_def :
    noWitnessSimplexAgg = ⟨2, [2, 1, 1], 1, 1⟩ := by rfl

/-- `yesWitnessSimplexAgg` is well-formed. -/
theorem yesWitnessSimplexAgg_isWellFormed : yesWitnessSimplexAgg.IsWellFormed := by
  rw [SimplexAggInstance.isWellFormed_iff, yesWitnessSimplexAgg_def]
  refine ⟨by decide, by decide, by simp, ?_, by decide, by decide⟩
  intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- `yesWitnessSimplexAgg` belongs to `simplexAggLanguage`. -/
theorem yesWitnessSimplexAgg_mem : yesWitnessSimplexAgg ∈ simplexAggLanguage := by
  have hwf := yesWitnessSimplexAgg_isWellFormed
  have hdist : ∀ i : Fin yesWitnessSimplexAgg.weights.length,
      yesWitnessSimplexAgg.dist i = 1 / 4 := fun i ↦ by
    rw [SimplexAggInstance.dist_apply]
    have hsum : yesWitnessSimplexAgg.weights.sum = 4 := by simp [yesWitnessSimplexAgg_def]
    have hwi : yesWitnessSimplexAgg.weights[i.1]'i.2 = 1 := by
      have hi : i.1 < 4 := by simpa [yesWitnessSimplexAgg_def] using i.2
      rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with h | h | h | h <;>
        simp [yesWitnessSimplexAgg_def, h]
    rw [hsum, hwi]; norm_num
  have hdim : yesWitnessSimplexAgg.targetDim = 2 := by rw [yesWitnessSimplexAgg_def]
  let q : Fin yesWitnessSimplexAgg.targetDim → ℝ := fun _ ↦ 1 / 2
  have hq_simp : IsSortedPosSimplex q := by
    rw [isSortedPosSimplex_iff]
    refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩, fun _ _ _ ↦ le_rfl,
      fun _ ↦ by norm_num⟩
    simp [q, hdim]
  have hq_agg : IsAggregationOf yesWitnessSimplexAgg.dist q := by
    rw [isAggregationOf_iff]
    let part : Fin yesWitnessSimplexAgg.targetDim →
        Finset (Fin yesWitnessSimplexAgg.weights.length) :=
      fun j ↦ Finset.univ.filter fun i ↦ i.1 / 2 = j.1
    refine ⟨part, isFinsetPartition_iff.mpr ⟨fun j₁ j₂ hjne ↦ ?_, ?_⟩, fun j ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hjne (Fin.ext (hi₁.symm.trans hi₂))
    · ext i
      simp only [part, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hi : i.1 < 4 := by simpa [yesWitnessSimplexAgg_def] using i.2
      exact ⟨⟨i.1 / 2, by rw [hdim]; omega⟩, rfl⟩
    · have hlen4 : yesWitnessSimplexAgg.weights.length = 4 := by simp [yesWitnessSimplexAgg_def]
      have hcard_part : (part j).card = 2 := by
        have hbij : (part j).card = (Finset.univ.filter fun i : Fin 4 ↦ i.1 / 2 = j.1).card :=
          Finset.card_bij (fun i _ ↦ Fin.cast hlen4 i) (fun i hi ↦ by
            simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi) (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨Fin.cast hlen4.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
                Fin.ext rfl⟩)
        rw [hbij]
        have hj2 : j.1 < 2 := by rw [← hdim]; exact j.2
        rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with h | h <;> rw [h] <;> decide
      have hsum_part : ∑ i ∈ part j, yesWitnessSimplexAgg.dist i =
          (part j).card • (1 / 4 : ℝ) := by
        rw [Finset.sum_congr rfl (fun i _ ↦ hdist i), Finset.sum_const]
      rw [hsum_part, hcard_part]
      norm_num [q]
  have hkl : klDivBase2 hwf.targetDim_le q yesWitnessSimplexAgg.dist ≤
      Real.logb 2 ((yesWitnessSimplexAgg.boundNum : ℝ) / yesWitnessSimplexAgg.boundDen) := by
    rw [klDivBase2_eq_sum]
    have hterm : ∀ i : Fin yesWitnessSimplexAgg.targetDim, q i * Real.logb 2
        (q i / yesWitnessSimplexAgg.dist (Fin.castLE hwf.targetDim_le i)) = 1 / 2 := fun i ↦ by
      rw [hdist]; norm_num [q]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hdim, Nat.cast_ofNat]
    norm_num [yesWitnessSimplexAgg_def]
  exact mem_simplexAggLanguage_iff.mpr
    (SimplexAggInstance.hasAggWithin_iff.mpr
      ⟨hwf, q, mem_aggregationSet_iff.mpr ⟨hq_simp, hq_agg⟩, hkl⟩)

/-- `noWitnessSimplexAgg` is well-formed. -/
theorem noWitnessSimplexAgg_isWellFormed : noWitnessSimplexAgg.IsWellFormed := by
  rw [SimplexAggInstance.isWellFormed_iff, noWitnessSimplexAgg_def]
  refine ⟨by decide, by decide, by simp, ?_, by decide, by decide⟩
  intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> decide

/-- `noWitnessSimplexAgg` does not belong to `simplexAggLanguage`. -/
theorem noWitnessSimplexAgg_not_mem : noWitnessSimplexAgg ∉ simplexAggLanguage := by
  rw [mem_simplexAggLanguage_iff, SimplexAggInstance.hasAggWithin_iff]
  rintro ⟨hwf, q, hq, hkl⟩
  have hq' := mem_aggregationSet_iff.mp hq
  have hp : noWitnessSimplexAgg.dist ∈ sortedPosSimplexSet noWitnessSimplexAgg.weights.length :=
    hwf.dist_mem_sortedPosSimplexSet
  have hlb := lemma1_lowerBound hwf.targetDim_lt hp hq'.1.isProbDist
  have hdist : ∀ i : Fin noWitnessSimplexAgg.weights.length,
      noWitnessSimplexAgg.dist i = if i.1 = 0 then 1 / 2 else 1 / 4 := fun i ↦ by
    rw [SimplexAggInstance.dist_apply]
    have hi : i.1 < 3 := by simpa [noWitnessSimplexAgg_def] using i.2
    rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h | h | h <;>
      simp [noWitnessSimplexAgg_def, h]; norm_num
  have hdim : noWitnessSimplexAgg.targetDim = 2 := by rw [noWitnessSimplexAgg_def]
  have hpref : ∑ i : Fin noWitnessSimplexAgg.targetDim,
      noWitnessSimplexAgg.dist (Fin.castLE hwf.targetDim_le i) = 3 / 4 := by
    let f2 : Fin 2 → ℝ := fun i ↦
      noWitnessSimplexAgg.dist
        (Fin.castLE hwf.targetDim_le ⟨i.1, by have := i.2; omega⟩)
    have hcast : ∑ i : Fin noWitnessSimplexAgg.targetDim,
          noWitnessSimplexAgg.dist (Fin.castLE hwf.targetDim_le i) =
        ∑ i : Fin 2, f2 i := by
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by have := i.2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by injection h with h'; exact Fin.ext h')
        (fun i _ ↦ ⟨⟨i.1, by have := i.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcast, Fin.sum_univ_two]
    simp only [f2, hdist]
    norm_num
  have hbound : Real.logb 2 ((noWitnessSimplexAgg.boundNum : ℝ) /
      noWitnessSimplexAgg.boundDen) = 0 := by
    simp [noWitnessSimplexAgg_def]
  have hneg : -Real.logb 2 (3 / 4) ≤ 0 := by
    have hle := hlb.1.trans hkl
    rw [hlb.2, hpref, hbound] at hle
    exact hle
  have hlog_neg : Real.logb 2 (3 / 4) < 0 := by
    rw [Real.logb]
    exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num))
      (Real.log_pos one_lt_two)
  linarith

/-- Non-vacuity: `simplexAggLanguage` contains both concrete YES- and NO-instances. -/
theorem exists_mem_and_not_mem_simplexAggLanguage :
    ∃ I₁ I₂ : SimplexAggInstance,
      I₁.IsWellFormed ∧ I₂.IsWellFormed ∧
        I₁ ∈ simplexAggLanguage ∧ I₂ ∉ simplexAggLanguage :=
  ⟨yesWitnessSimplexAgg, noWitnessSimplexAgg, yesWitnessSimplexAgg_isWellFormed,
    noWitnessSimplexAgg_isWellFormed, yesWitnessSimplexAgg_mem, noWitnessSimplexAgg_not_mem⟩

/-! ### Section 2: Unary Bit-String Encoding -/

/-- Canonical prefix-free unary bit-string encoding of `SimplexAggInstance`. -/
def encodeUnarySimplexAgg (I : SimplexAggInstance) : List Bool :=
  encodeUnaryNat I.targetDim ++ encodeUnaryNat I.boundNum ++
    encodeUnaryNat I.boundDen ++ I.weights.flatMap encodeUnaryNat

/-- Definitional unfolding of `encodeUnarySimplexAgg`. -/
lemma encodeUnarySimplexAgg_def (I : SimplexAggInstance) :
    encodeUnarySimplexAgg I = encodeUnaryNat I.targetDim ++ encodeUnaryNat I.boundNum ++
      encodeUnaryNat I.boundDen ++ I.weights.flatMap encodeUnaryNat := by rfl

/-- Token-list representation of `encodeUnarySimplexAgg`. -/
lemma encodeUnarySimplexAgg_eq_flatMap (I : SimplexAggInstance) :
    encodeUnarySimplexAgg I =
      ([I.targetDim, I.boundNum, I.boundDen] ++ I.weights).flatMap encodeUnaryNat := by
  simp [encodeUnarySimplexAgg_def, List.flatMap_cons, List.append_assoc]

private lemma filterMap_false_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).filterMap (fun b ↦ if b then none else some ()) = [()] := by
  rw [encodeUnaryNat_def, List.filterMap_append]
  have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  simp [hrep]

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    rw [List.flatMap_cons, List.filterMap_append, filterMap_false_encodeUnaryNat, ih,
      List.length_cons, unaryUnit_succ, List.singleton_append]

/-- `encodeUnarySimplexAgg` is injective on `SimplexAggInstance`. -/
theorem encodeUnarySimplexAgg_injective : Function.Injective encodeUnarySimplexAgg := by
  intro ⟨m₁, w₁, n₁, d₁⟩ ⟨m₂, w₂, n₂, d₂⟩ heq
  have hm : m₁ = m₂ := by
    have h0 := congrArg (fun s ↦ nthUnaryToken s 0) heq
    rw [encodeUnarySimplexAgg_eq_flatMap, encodeUnarySimplexAgg_eq_flatMap,
      nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at h0
    exact h0
  have hn : n₁ = n₂ := by
    have h1 := congrArg (fun s ↦ nthUnaryToken s 1) heq
    rw [encodeUnarySimplexAgg_eq_flatMap, encodeUnarySimplexAgg_eq_flatMap,
      nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at h1
    exact h1
  have hd : d₁ = d₂ := by
    have h2 := congrArg (fun s ↦ nthUnaryToken s 2) heq
    rw [encodeUnarySimplexAgg_eq_flatMap, encodeUnarySimplexAgg_eq_flatMap,
      nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at h2
    exact h2
  have hlen : w₁.length = w₂.length := by
    have hc := congrArg (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    simp only [encodeUnarySimplexAgg_eq_flatMap, filterMap_false_flatMap_encodeUnaryNat,
      length_unaryUnit, List.length_append, List.length_cons, List.length_nil] at hc
    omega
  have hw : w₁ = w₂ := by
    refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
    have hj := congrArg (fun s ↦ nthUnaryToken s (j + 3)) heq
    rw [encodeUnarySimplexAgg_eq_flatMap, encodeUnarySimplexAgg_eq_flatMap,
      nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at hj
    simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ] at hj
    rw [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] at hj
    simpa using hj
  subst hm hn hd hw; rfl

/-! ### Section 3: Descending Counting Sort -/

/-- Descending counting sort for lists of natural numbers, scanning values from `xs.sum` down to
`0` and repeating each value `xs.count v` times. -/
def descCountSort (xs : List ℕ) : List ℕ :=
  (List.range (xs.sum + 1)).flatMap fun d ↦
    List.replicate (xs.count (xs.sum - d)) (xs.sum - d)

/-- Definitional unfolding of `descCountSort`. -/
lemma descCountSort_def (xs : List ℕ) :
    descCountSort xs = (List.range (xs.sum + 1)).flatMap fun d ↦
      List.replicate (xs.count (xs.sum - d)) (xs.sum - d) := by rfl

private lemma le_sum_of_mem_nat {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp
    · exact (ih hmem).trans (by simp)

private lemma count_range_descCountSort (xs : List ℕ) (a N : ℕ) (hN : N ≤ xs.sum + 1) :
    ((List.range N).flatMap fun d ↦ List.replicate (xs.count (xs.sum - d)) (xs.sum - d)).count a =
      if xs.sum < N + a ∧ a ≤ xs.sum then xs.count a else 0 := by
  induction N with
  | zero =>
    rw [List.range_zero, List.flatMap_nil, List.count_nil]
    split_ifs <;> [omega; rfl]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append,
      ih (by omega), List.count_replicate]
    by_cases heq : xs.sum - N = a
    · simp [heq]
      split_ifs <;> omega
    · simp [heq]
      split_ifs <;> omega

/-- `descCountSort xs` is a permutation of `xs`. -/
theorem descCountSort_perm (xs : List ℕ) : (descCountSort xs).Perm xs := by
  rw [List.perm_iff_count]
  intro a
  rw [descCountSort_def, count_range_descCountSort xs a (xs.sum + 1) le_rfl]
  by_cases ha : a ≤ xs.sum
  · have hlt : xs.sum < xs.sum + 1 + a := by omega
    simp [ha, hlt]
  · have hnot : a ∉ xs := fun hmem ↦ ha (le_sum_of_mem_nat hmem)
    simp [ha, List.count_eq_zero.mpr hnot]

/-- `descCountSort xs` is non-increasing (`Pairwise (· ≥ ·)`). -/
theorem descCountSort_pairwise (xs : List ℕ) : (descCountSort xs).Pairwise (· ≥ ·) := by
  rw [descCountSort_def, List.pairwise_flatMap]
  refine ⟨fun d _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij x hx y hy
  simp only [List.getElem_range] at hx hy
  rw [List.mem_replicate] at hx hy
  rw [hx.2, hy.2]
  exact Nat.sub_le_sub_left hij.le xs.sum

/-- `descCountSort` preserves `ThreePartitionInstance.IsWellFormed`. -/
theorem descCountSort_isWellFormed_iff (I : ThreePartitionInstance) :
    (⟨I.numTriples, I.bound, descCountSort I.items⟩ : ThreePartitionInstance).IsWellFormed ↔
      I.IsWellFormed := by
  have hperm := descCountSort_perm I.items
  simp only [ThreePartitionInstance.isWellFormed_iff, hperm.length_eq, hperm.sum_eq, hperm.mem_iff]

/-- `descCountSort` preserves `ThreePartitionInstance.HasThreePartition`. -/
theorem descCountSort_hasThreePartition_iff (I : ThreePartitionInstance) :
    (⟨I.numTriples, I.bound, descCountSort I.items⟩ :
        ThreePartitionInstance).HasThreePartition ↔
      I.HasThreePartition :=
  ⟨fun h ↦ h.of_perm rfl rfl (descCountSort_perm I.items),
    fun h ↦ h.of_perm rfl rfl (descCountSort_perm I.items).symm⟩

end Papers.arxiv_2407_16352
