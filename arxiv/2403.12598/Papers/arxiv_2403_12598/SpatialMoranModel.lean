module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keller, Mert Ugurlu, "Fixation
   probability in Moran-like Processes on graphs", arXiv:2403.12598,
   https://arxiv.org/abs/2403.12598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The Classic and Spatial Moran Models on Directed Weighted Graphs

This module formalizes Sections 1.1 and 2 of Peter Keller and Mert Ugurlu,
*Fixation probability in Moran-like Processes on graphs* (`arXiv:2403.12598v2`), in Lean with
standard axioms:

1. **Classic one-dimensional Moran process and Moran fixation probabilities**:
   selection probabilities (`classicSelectMutant`, `classicSelectWildtype`), birth/death rates
   (`classicMoranUp`, `classicMoranDown`), tridiagonal transition matrix (`classicMoranMatrix`),
   Markov kernel (`classicMoranKernel`), path law (`classicMoranLaw`), stopping times
   (`classicMoranFixationTime`, `classicMoranAbsorptionTime`), fixation probability
   (`classicMoranFixationProb`), and Moran fixation formula (`moranFixationProb`).
2. **Graph configurations and canonical decomposition**:
   binary configurations `V → Bool` (`card_config`), monomorphic states (`allWildtype`,
   `allMutant`), `{0, 1}`-vector embedding (`configVec`), mutant count (`mutantCount`), and the
   disjoint slice decomposition (`configSlice`).
3. **Population structure, stationary selection policy, and isothermal weights**:
   irreducible row-stochastic weight matrices `W` (`mem_rowStochastic_iff_isStochasticMatrix`),
   their unique strictly positive stationary policy (`stationaryPolicy`), uniform selection
   (`uniformPolicy`), and the isothermal equivalence (`IsIsothermal`) with `doublyStochastic`.
4. **Microscopic and macroscopic spatial Moran processes**:
   mutant mass (`mutantMass`), fitness-tilted procreation distribution (`procreationProb`),
   transition matrix (`micSMPMatrix`), Markov kernel (`micSMPKernel`), path law (`micSMPLaw`),
   stopping times and fixation probabilities (`fixationTime`, `absorptionTime`, `fixationProb`,
   `fixationProbFrom`), and macroscopic mutant-count projection (`macSMP`, `macSMPReal`).
5. **Increase, decrease, and hold transition identities**:
   matrix bilinear-form expressions for `probIncrease`, `probDecrease`, and `probHold` via
   `weightedMatrix W μ = Matrix.diagonal μ * W`, under general and stationary policies.
6. **Consistency on the complete graph with loops**:
   `completeWeightMatrix V` is doubly stochastic and irreducible with uniform stationary policy,
   recovers `classicMoranUp` and `classicMoranDown` on slices, and maps `micSMPLaw` onto
   `classicMoranLaw` along `mutantCountFin` (`micSMPLaw_completeWeightMatrix_map_mutantCountFin`).

The Isothermal Theorem stated in Section 2.3 is proved in
`Papers/arxiv_2403_12598/StationarySelection.lean` as a corollary of the Stationary Selection
Theorem, following the proof structure of the paper.

## Main declarations

* Classic Moran model: `classicSelectMutant`, `classicSelectWildtype`, `classicMoranUp`,
  `classicMoranDown`, `classicMoranMatrix`, `classicMoranKernel`, `classicMoranLaw`,
  `classicMoranFixationTime`, `classicMoranAbsorptionTime`, `classicMoranFixationProb`,
  `moranFixationProb`.
* Configurations & population structure: `allWildtype`, `allMutant`, `configVec`, `mutantCount`,
  `card_config`, `configSlice`, `mem_rowStochastic_iff_isStochasticMatrix`, `stationaryPolicy`,
  `uniformPolicy`, `IsIsothermal`.
* Spatial Moran dynamics & transitions: `mutantMass`, `procreationProb`, `micSMPMatrix`,
  `micSMPKernel`, `micSMPLaw`, `fixationTime`, `absorptionTime`, `fixationProb`,
  `fixationProbFrom`, `macSMP`, `macSMPReal`, `weightedMatrix`, `probIncrease`, `probDecrease`,
  `probHold`, `completeWeightMatrix`, `mutantCountFin`,
  `micSMPLaw_completeWeightMatrix_map_mutantCountFin`.

## Source correspondence

* `article.tex`, Section 1.1: classic Moran process and Moran fixation probabilities.
* `article.tex`, Sections 2.1–2.4: spatial Moran process, isothermal matrices, transition
  formulas, and
  complete-graph projection onto the classic Moran process.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2403_12598

/-! ### Part 1: Classic One-Dimensional Moran Process and Moran Fixation Probabilities -/

section ClassicMoran

/-- Probability of selecting a mutant for procreation in size-$n$ population with $j$ mutants. -/
noncomputable def classicSelectMutant (n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (1 / (1 + (r - 1) * (j : ℝ) / n)) * (r * (j : ℝ) / n)
lemma classicSelectMutant_def (n : ℕ) (r : ℝ) (j : ℕ) :
    classicSelectMutant n r j = (1 / (1 + (r - 1) * (j : ℝ) / n)) * (r * (j : ℝ) / n) := rfl

/-- Probability of selecting a wildtype individual in size-$n$ population with $j$ mutants. -/
noncomputable def classicSelectWildtype (n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (1 / (1 + (r - 1) * (j : ℝ) / n)) * (((n - j : ℕ) : ℝ) / n)
lemma classicSelectWildtype_def (n : ℕ) (r : ℝ) (j : ℕ) :
    classicSelectWildtype n r j = (1 / (1 + (r - 1) * (j : ℝ) / n)) * (((n - j : ℕ) : ℝ) / n) := rfl

lemma one_add_sub_mul_div_pos {n j : ℕ} (hn : 0 < n) (hjn : j ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < 1 + (r - 1) * (j : ℝ) / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show 1 + (r - 1) * (j : ℝ) / n = (((n - j : ℕ) : ℝ) + r * (j : ℝ)) / n by
    rw [Nat.cast_sub hjn]; field_simp [hnR.ne']; ring]
  refine div_pos ?_ hnR
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
  · simp [hn]
  · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos hr (Nat.cast_pos.mpr hjpos))

/-- Ratio-of-weights form of `classicSelectMutant` for $0 < n$ and $j \le n$. -/
theorem classicSelectMutant_eq_div {n j : ℕ} (hn : 0 < n) (hjn : j ≤ n) (r : ℝ) :
    classicSelectMutant n r j =
      (r * ((j : ℝ) / n)) / (r * ((j : ℝ) / n) + ((n - j : ℕ) : ℝ) / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show r * ((j : ℝ) / n) + ((n - j : ℕ) : ℝ) / n = 1 + (r - 1) * (j : ℝ) / n by
    rw [Nat.cast_sub hjn]; field_simp [hnR.ne']; ring, classicSelectMutant_def]; ring

/-- Ratio-of-weights form of `classicSelectWildtype` for $0 < n$ and $j \le n$. -/
theorem classicSelectWildtype_eq_div {n j : ℕ} (hn : 0 < n) (hjn : j ≤ n) (r : ℝ) :
    classicSelectWildtype n r j =
      (((n - j : ℕ) : ℝ) / n) / (r * ((j : ℝ) / n) + ((n - j : ℕ) : ℝ) / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show r * ((j : ℝ) / n) + ((n - j : ℕ) : ℝ) / n = 1 + (r - 1) * (j : ℝ) / n by
    rw [Nat.cast_sub hjn]; field_simp [hnR.ne']; ring, classicSelectWildtype_def]; ring

lemma classicSelectMutant_nonneg (n : ℕ) {r : ℝ} (hr : 0 < r) {j : ℕ} (hjn : j ≤ n) :
    0 ≤ classicSelectMutant n r j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [classicSelectMutant_def]
  · have := one_add_sub_mul_div_pos hn hjn hr; rw [classicSelectMutant_def]; positivity
lemma classicSelectWildtype_nonneg (n : ℕ) {r : ℝ} (hr : 0 < r) {j : ℕ} (hjn : j ≤ n) :
    0 ≤ classicSelectWildtype n r j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [classicSelectWildtype_def]
  · have := one_add_sub_mul_div_pos hn hjn hr; rw [classicSelectWildtype_def]; positivity

/-- Mutant and wildtype selection probabilities sum to $1$ for $0 < n$, $j \le n$, and $0 < r$. -/
theorem classicSelectMutant_add_classicSelectWildtype {n j : ℕ} (hn : 0 < n) (hjn : j ≤ n)
    {r : ℝ} (hr : 0 < r) : classicSelectMutant n r j + classicSelectWildtype n r j = 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden := one_add_sub_mul_div_pos hn hjn hr
  rw [classicSelectMutant_def, classicSelectWildtype_def, ← mul_add,
    show (r * (j : ℝ) / n) + (((n - j : ℕ) : ℝ) / n) = 1 + (r - 1) * (j : ℝ) / n by
      rw [Nat.cast_sub hjn]; field_simp [hnR.ne']; ring, one_div_mul_cancel hden.ne']

/-- Probability $p^+(j)$ of increasing the mutant count from $j$ to $j + 1$ in one step. -/
noncomputable def classicMoranUp (n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  if 0 < j ∧ j < n then
    (r / (1 + (r - 1) * (j : ℝ) / n)) * ((j : ℝ) / n) * (((n - j : ℕ) : ℝ) / n) else 0
lemma classicMoranUp_def (n : ℕ) (r : ℝ) (j : ℕ) :
    classicMoranUp n r j = if 0 < j ∧ j < n then
      (r / (1 + (r - 1) * (j : ℝ) / n)) * ((j : ℝ) / n) * (((n - j : ℕ) : ℝ) / n) else 0 := rfl

/-- Probability $p^-(j)$ of decreasing the mutant count from $j$ to $j - 1$ in one step. -/
noncomputable def classicMoranDown (n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  if 0 < j ∧ j < n then
    (1 / (1 + (r - 1) * (j : ℝ) / n)) * (((n - j : ℕ) : ℝ) / n) * ((j : ℝ) / n) else 0
lemma classicMoranDown_def (n : ℕ) (r : ℝ) (j : ℕ) :
    classicMoranDown n r j = if 0 < j ∧ j < n then
      (1 / (1 + (r - 1) * (j : ℝ) / n)) * (((n - j : ℕ) : ℝ) / n) * ((j : ℝ) / n) else 0 := rfl

lemma classicMoranUp_of_lt {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) (r : ℝ) :
    classicMoranUp n r j =
      (r / (1 + (r - 1) * (j : ℝ) / n)) * ((j : ℝ) / n) * (((n - j : ℕ) : ℝ) / n) :=
  ite_eq_left ⟨hj0, hjn⟩
lemma classicMoranDown_of_lt {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) (r : ℝ) :
    classicMoranDown n r j =
      (1 / (1 + (r - 1) * (j : ℝ) / n)) * (((n - j : ℕ) : ℝ) / n) * ((j : ℝ) / n) :=
  ite_eq_left ⟨hj0, hjn⟩
@[simp, grind =] lemma classicMoranUp_zero (n : ℕ) (r : ℝ) : classicMoranUp n r 0 = 0 := by
  simp [classicMoranUp_def]
@[simp, grind =] lemma classicMoranUp_self (n : ℕ) (r : ℝ) : classicMoranUp n r n = 0 := by
  simp [classicMoranUp_def]
@[simp, grind =] lemma classicMoranDown_zero (n : ℕ) (r : ℝ) : classicMoranDown n r 0 = 0 := by
  simp [classicMoranDown_def]
@[simp, grind =] lemma classicMoranDown_self (n : ℕ) (r : ℝ) : classicMoranDown n r n = 0 := by
  simp [classicMoranDown_def]

lemma classicMoranUp_eq_mul_classicMoranDown (n : ℕ) (r : ℝ) (j : ℕ) :
    classicMoranUp n r j = r * classicMoranDown n r j := by
  by_cases hj : 0 < j ∧ j < n
  · rw [classicMoranUp_of_lt hj.1 hj.2, classicMoranDown_of_lt hj.1 hj.2]; ring
  · simp only [classicMoranUp_def, classicMoranDown_def, hj, ↓reduceIte, mul_zero]
lemma classicMoranDown_pos {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) {r : ℝ} (hr : 0 < r) :
    0 < classicMoranDown n r j := by
  have hn : 0 < n := hj0.trans hjn
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
  have : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjn)
  have := one_add_sub_mul_div_pos hn hjn.le hr
  rw [classicMoranDown_of_lt hj0 hjn]; positivity
lemma classicMoranUp_pos {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) {r : ℝ} (hr : 0 < r) :
    0 < classicMoranUp n r j := by
  rw [classicMoranUp_eq_mul_classicMoranDown]; exact mul_pos hr (classicMoranDown_pos hj0 hjn hr)
lemma classicMoranUp_nonneg (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 ≤ classicMoranUp n r j := by
  by_cases hj : 0 < j ∧ j < n
  · exact (classicMoranUp_pos hj.1 hj.2 hr).le
  · simp only [classicMoranUp_def, hj, ↓reduceIte, le_rfl]
lemma classicMoranDown_nonneg (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    0 ≤ classicMoranDown n r j := by
  by_cases hj : 0 < j ∧ j < n
  · exact (classicMoranDown_pos hj.1 hj.2 hr).le
  · simp only [classicMoranDown_def, hj, ↓reduceIte, le_rfl]

/-- In the classic Moran process with $0 < r$, $p^+(j) + p^-(j) \le 1$. -/
theorem classicMoranUp_add_classicMoranDown_le_one (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    classicMoranUp n r j + classicMoranDown n r j ≤ 1 := by
  by_cases hj : 0 < j ∧ j < n
  · rcases hj with ⟨hj0, hjn⟩
    have hn : 0 < n := hj0.trans hjn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden := one_add_sub_mul_div_pos hn hjn.le hr
    rw [classicMoranUp_of_lt hj0 hjn, classicMoranDown_of_lt hj0 hjn]
    set p : ℝ := (j : ℝ) / n
    have hp_sub : ((n - j : ℕ) : ℝ) / n = 1 - p := by
      simp only [p, Nat.cast_sub hjn.le]; field_simp [hnR.ne']
    have hden_eq : 1 + (r - 1) * (j : ℝ) / n = (1 - p) + r * p := by simp only [p]; ring
    have hden' : 0 < (1 - p) + r * p := hden_eq ▸ hden
    rw [hp_sub, hden_eq, show (r / ((1 - p) + r * p)) * p * (1 - p) +
        (1 / ((1 - p) + r * p)) * (1 - p) * p = ((r + 1) * p * (1 - p)) / ((1 - p) + r * p) by ring,
      div_le_one hden']
    have : 0 ≤ (1 - p) ^ 2 + r * p ^ 2 := by positivity
    linarith
  · simp only [classicMoranUp_def, classicMoranDown_def, hj, ↓reduceIte, add_zero, zero_le_one]

/-- Under neutral selection ($r = 1$), `classicMoranUp` equals $(j / n)((n - j) / n)$ on
$0 < j < n$. -/
theorem classicMoranUp_one_of_lt {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    classicMoranUp n 1 j = ((j : ℝ) / n) * (((n - j : ℕ) : ℝ) / n) := by
  rw [classicMoranUp_of_lt hj0 hjn]; ring
/-- Under neutral selection ($r = 1$), `classicMoranDown` equals $(j / n)((n - j) / n)$ on
$0 < j < n$. -/
theorem classicMoranDown_one_of_lt {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    classicMoranDown n 1 j = ((j : ℝ) / n) * (((n - j : ℕ) : ℝ) / n) := by
  rw [classicMoranDown_of_lt hj0 hjn]; ring
@[simp, grind =] lemma classicMoranUp_one_eq_classicMoranDown_one (n j : ℕ) :
    classicMoranUp n 1 j = classicMoranDown n 1 j := by
  by_cases hj : 0 < j ∧ j < n
  · rw [classicMoranUp_one_of_lt hj.1 hj.2, classicMoranDown_one_of_lt hj.1 hj.2]
  · simp only [classicMoranUp_def, classicMoranDown_def, hj, ↓reduceIte]

/-- On transient states $0 < j < n$ with $0 < r$, the ratio $p^-(j) / p^+(j)$ equals $1 / r$. -/
theorem classicMoranDown_div_classicMoranUp {n j : ℕ} (hj0 : 0 < j) (hjn : j < n)
    {r : ℝ} (hr : 0 < r) : classicMoranDown n r j / classicMoranUp n r j = 1 / r := by
  have hpos : classicMoranDown n r j ≠ 0 := (classicMoranDown_pos hj0 hjn hr).ne'
  rw [classicMoranUp_eq_mul_classicMoranDown]; field_simp [hpos, hr.ne']

/-- Tridiagonal transition matrix of the classic Moran process on `Fin (n + 1)`. -/
noncomputable def classicMoranMatrix (n : ℕ) (r : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if k = i then 1 - classicMoranUp n r i.val - classicMoranDown n r i.val
    else if k.val = i.val + 1 then classicMoranUp n r i.val
    else if k.val + 1 = i.val then classicMoranDown n r i.val else 0
lemma classicMoranMatrix_def (n : ℕ) (r : ℝ) :
    classicMoranMatrix n r = Matrix.of fun i k ↦
      if k = i then 1 - classicMoranUp n r i.val - classicMoranDown n r i.val
      else if k.val = i.val + 1 then classicMoranUp n r i.val
      else if k.val + 1 = i.val then classicMoranDown n r i.val else 0 := rfl
@[simp, grind =] lemma classicMoranMatrix_apply (n : ℕ) (r : ℝ) (i k : Fin (n + 1)) :
    classicMoranMatrix n r i k =
      if k = i then 1 - classicMoranUp n r i.val - classicMoranDown n r i.val
      else if k.val = i.val + 1 then classicMoranUp n r i.val
      else if k.val + 1 = i.val then classicMoranDown n r i.val else 0 := rfl
@[grind =] lemma classicMoranMatrix_zero_row (n : ℕ) (r : ℝ) (k : Fin (n + 1)) :
    classicMoranMatrix n r 0 k = if k = 0 then 1 else 0 := by
  rw [classicMoranMatrix_apply]; split_ifs <;> simp
@[grind =] lemma classicMoranMatrix_last_row (n : ℕ) (r : ℝ) (k : Fin (n + 1)) :
    classicMoranMatrix n r (Fin.last n) k = if k = Fin.last n then 1 else 0 := by
  rw [classicMoranMatrix_apply]; split_ifs <;> simp

/-- For $0 < r$, `classicMoranMatrix n r` is a row-stochastic matrix. -/
theorem classicMoranMatrix_mem_rowStochastic (n : ℕ) {r : ℝ} (hr : 0 < r) :
    classicMoranMatrix n r ∈ Matrix.rowStochastic ℝ (Fin (n + 1)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [classicMoranMatrix_apply]; split_ifs
    · linarith [classicMoranUp_add_classicMoranDown_le_one n hr i.val]
    · exact classicMoranUp_nonneg n hr i.val
    · exact classicMoranDown_nonneg n hr i.val
    · exact le_rfl
  · by_cases hi : 0 < i.val ∧ i.val < n
    · rcases hi with ⟨hi0, hin⟩
      let iUp : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      let iDown : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      have hne1 : i ≠ iUp := fun h ↦ by have := congrArg Fin.val h; dsimp [iUp] at this; omega
      have hne2 : i ≠ iDown := fun h ↦ by have := congrArg Fin.val h; dsimp [iDown] at this; omega
      have hne3 : iUp ≠ iDown := fun h ↦ by
        have := congrArg Fin.val h; dsimp [iUp, iDown] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({i, iUp, iDown} : Finset (Fin (n + 1))))]
      · rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
          Finset.sum_singleton]
        have hv1 : classicMoranMatrix n r i i =
            1 - classicMoranUp n r i.val - classicMoranDown n r i.val := by
          simp [classicMoranMatrix_apply]
        have hv2 : classicMoranMatrix n r i iUp = classicMoranUp n r i.val := by
          simp [classicMoranMatrix_apply, iUp, hne1.symm]
        have hv3 : classicMoranMatrix n r i iDown = classicMoranDown n r i.val := by
          have hd1 : iDown.val ≠ i.val + 1 := by dsimp [iDown]; omega
          have hd2 : iDown.val + 1 = i.val := Nat.sub_add_cancel hi0
          simp only [classicMoranMatrix_apply, hne2.symm, hd1, hd2, ↓reduceIte]
        rw [hv1, hv2, hv3]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk1 : k.val ≠ i.val + 1 := fun h ↦ hk.2.1 (Fin.ext h)
        have hk2 : k.val + 1 ≠ i.val := fun h ↦ hk.2.2 (Fin.ext (by dsimp [iDown]; omega))
        simp only [classicMoranMatrix_apply, hk.1, hk1, hk2, ↓reduceIte]
    · have hup0 : classicMoranUp n r i.val = 0 := by simp only [classicMoranUp_def, hi, ↓reduceIte]
      have hdown0 : classicMoranDown n r i.val = 0 := by
        simp only [classicMoranDown_def, hi, ↓reduceIte]
      rw [Fintype.sum_eq_single i]
      · simp [classicMoranMatrix_apply, hup0, hdown0]
      · intro k hki; simp only [classicMoranMatrix_apply, hki, hup0, hdown0, ite_self, ↓reduceIte]

/-- Markov transition kernel of the classic Moran process on `Fin (n + 1)`. -/
noncomputable def classicMoranKernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Kernel (Fin (n + 1)) (Fin (n + 1)) :=
  Matrix.rowStochastic.toKernel (((isStochasticMatrix_iff_mem_rowStochastic
    (classicMoranMatrix n r)).mpr (classicMoranMatrix_mem_rowStochastic n hr)).toRowStochastic)
lemma classicMoranKernel_def (n : ℕ) {r : ℝ} (hr : 0 < r) :
    classicMoranKernel n hr = Matrix.rowStochastic.toKernel
      (((isStochasticMatrix_iff_mem_rowStochastic (classicMoranMatrix n r)).mpr
        (classicMoranMatrix_mem_rowStochastic n hr)).toRowStochastic) := rfl
instance instIsMarkovKernelClassicMoranKernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsMarkovKernel (classicMoranKernel n hr) := by rw [classicMoranKernel_def]; infer_instance
@[simp, grind =] lemma classicMoranKernel_real_singleton (n : ℕ) {r : ℝ} (hr : 0 < r)
    (i k : Fin (n + 1)) : (classicMoranKernel n hr i).real {k} = classicMoranMatrix n r i k := by
  rw [classicMoranKernel_def, Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply]
@[simp, grind =] lemma integral_classicMoranKernel (n : ℕ) {r : ℝ} (hr : 0 < r) (i : Fin (n + 1))
    (f : Fin (n + 1) → ℝ) :
    ∫ k, f k ∂(classicMoranKernel n hr i) =
      ∑ k : Fin (n + 1), classicMoranMatrix n r i k * f k := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [classicMoranKernel_real_singleton, smul_eq_mul]

/-- Path law on `ℕ → Fin (n + 1)` of the classic Moran process with initial distribution `α`. -/
noncomputable def classicMoranLaw (n : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Measure (Fin (n + 1))) : Measure (ℕ → Fin (n + 1)) :=
  markovChainLaw α (classicMoranKernel n hr)
lemma classicMoranLaw_def (n : ℕ) {r : ℝ} (hr : 0 < r) (α : Measure (Fin (n + 1))) :
    classicMoranLaw n hr α = markovChainLaw α (classicMoranKernel n hr) := rfl
instance instIsProbabilityMeasureClassicMoranLaw (n : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Measure (Fin (n + 1))) [IsProbabilityMeasure α] :
    IsProbabilityMeasure (classicMoranLaw n hr α) := by rw [classicMoranLaw_def]; infer_instance
instance instIsFiniteMeasureClassicMoranLaw (n : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Measure (Fin (n + 1))) [IsFiniteMeasure α] :
    IsFiniteMeasure (classicMoranLaw n hr α) := by rw [classicMoranLaw_def]; infer_instance
/-- The coordinate process under `classicMoranLaw` is a Markov chain wrt `Filtration.piLE`. -/
theorem isMarkovChain_classicMoranLaw (n : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Measure (Fin (n + 1))) [IsFiniteMeasure α] :
    IsMarkovChain Filtration.piLE (fun k ω ↦ ω k) (classicMoranKernel n hr)
      (classicMoranLaw n hr α) := isMarkovChain_markovChainLaw α (classicMoranKernel n hr)

/-- Fixation stopping time $T_{\mathrm{fix}} = \inf\{k \ge 0 : M_k = n\}$. -/
noncomputable def classicMoranFixationTime (n : ℕ) : (ℕ → Fin (n + 1)) → WithTop ℕ :=
  hittingAfter (fun k ω ↦ ω k) {Fin.last n} 0
lemma classicMoranFixationTime_def (n : ℕ) :
    classicMoranFixationTime n = hittingAfter (fun k ω ↦ ω k) {Fin.last n} 0 := rfl
/-- Absorption stopping time $T = \inf\{k \ge 0 : M_k \in \{0, n\}\}$. -/
noncomputable def classicMoranAbsorptionTime (n : ℕ) : (ℕ → Fin (n + 1)) → WithTop ℕ :=
  hittingAfter (fun k ω ↦ ω k) {0, Fin.last n} 0
lemma classicMoranAbsorptionTime_def (n : ℕ) :
    classicMoranAbsorptionTime n = hittingAfter (fun k ω ↦ ω k) {0, Fin.last n} 0 := rfl
/-- Fixation probability $\mathbb{P}(T_{\mathrm{fix}} < \infty \mid M_0 = i)$ started at `i`. -/
noncomputable def classicMoranFixationProb (n : ℕ) {r : ℝ} (hr : 0 < r) (i : Fin (n + 1)) : ℝ :=
  (classicMoranLaw n hr (Measure.dirac i)).real {ω | classicMoranFixationTime n ω < ⊤}
lemma classicMoranFixationProb_def (n : ℕ) {r : ℝ} (hr : 0 < r) (i : Fin (n + 1)) :
    classicMoranFixationProb n hr i =
      (classicMoranLaw n hr (Measure.dirac i)).real {ω | classicMoranFixationTime n ω < ⊤} := rfl

/-- Closed-form Moran fixation probability $\varrho_i$. -/
noncomputable def moranFixationProb (n : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  if r = 1 then (i : ℝ) / (n : ℝ) else (1 - 1 / r ^ i) / (1 - 1 / r ^ n)
lemma moranFixationProb_def (n : ℕ) (r : ℝ) (i : ℕ) : moranFixationProb n r i =
    if r = 1 then (i : ℝ) / (n : ℝ) else (1 - 1 / r ^ i) / (1 - 1 / r ^ n) := rfl
@[simp, grind =] lemma moranFixationProb_one (n i : ℕ) :
    moranFixationProb n 1 i = (i : ℝ) / (n : ℝ) := by simp [moranFixationProb_def]
lemma moranFixationProb_of_ne_one (n : ℕ) {r : ℝ} (hr : r ≠ 1) (i : ℕ) :
    moranFixationProb n r i = (1 - 1 / r ^ i) / (1 - 1 / r ^ n) := by
  simp [moranFixationProb_def, hr]
@[simp, grind =] lemma moranFixationProb_zero (n : ℕ) (r : ℝ) : moranFixationProb n r 0 = 0 := by
  by_cases hr : r = 1 <;> simp [moranFixationProb_def, hr]

/-- With $n > 0$ initial mutants and $0 < r$, `moranFixationProb n r n = 1`. -/
theorem moranFixationProb_self {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    moranFixationProb n r n = 1 := by
  by_cases hr1 : r = 1
  · subst hr1; simp [moranFixationProb_def, div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
  · rw [moranFixationProb_of_ne_one n hr1 n]
    have hrn_pos : 0 < r ^ n := pow_pos hr n
    have hrn_ne_one : r ^ n ≠ 1 := by
      rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · exact (pow_lt_one₀ hr.le hlt hn.ne').ne
      · exact (one_lt_pow₀ hgt hn.ne').ne'
    exact div_self fun h0 ↦ hrn_ne_one ((div_eq_iff hrn_pos.ne').mp (by linarith) |>.trans
      (one_mul _)).symm

/-- For $n = 2$, $i = 1$, and $0 < r$, `moranFixationProb 2 r 1 = r / (r + 1)`. -/
theorem moranFixationProb_two_one {r : ℝ} (hr : 0 < r) : moranFixationProb 2 r 1 = r / (r + 1) := by
  by_cases hr1 : r = 1
  · subst hr1; norm_num [moranFixationProb_def]
  · have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have hadd : r + 1 ≠ 0 := by linarith
    rw [moranFixationProb_of_ne_one 2 hr1 1, show 1 - 1 / r ^ 1 = (r - 1) / r by
      field_simp [hr.ne'], show 1 - 1 / r ^ 2 = (r - 1) * (r + 1) / r ^ 2 by
      field_simp [hr.ne']; ring]
    field_simp [hr.ne', hsub, hadd]

end ClassicMoran

/-! ### Part 2: Graph Configurations and Canonical Decomposition -/

section GraphConfigurations

/-- The monomorphic all-wildtype configuration assigning `false` ($0$) to every vertex. -/
def allWildtype (V : Type*) : V → Bool := fun _ ↦ false
lemma allWildtype_def (V : Type*) : allWildtype V = fun _ ↦ false := rfl
@[simp, grind =] lemma allWildtype_apply {V : Type*} (v : V) : allWildtype V v = false := rfl

/-- The monomorphic all-mutant configuration assigning `true` ($1$) to every vertex. -/
def allMutant (V : Type*) : V → Bool := fun _ ↦ true
lemma allMutant_def (V : Type*) : allMutant V = fun _ ↦ true := rfl
@[simp, grind =] lemma allMutant_apply {V : Type*} (v : V) : allMutant V v = true := rfl

/-- Real $\{0, 1\}$-vector representation of a binary configuration $x : V \to \mathrm{Bool}$. -/
def configVec {V : Type*} (x : V → Bool) : V → ℝ := fun v ↦ if x v then 1 else 0
lemma configVec_def {V : Type*} (x : V → Bool) : configVec x = fun v ↦ if x v then 1 else 0 := rfl
@[simp, grind =] lemma configVec_apply {V : Type*} (x : V → Bool) (v : V) :
    configVec x v = if x v then 1 else 0 := rfl
@[simp, grind =] lemma configVec_allWildtype (V : Type*) : configVec (allWildtype V) = 0 := by
  ext v; simp [configVec_apply]
@[simp, grind =] lemma configVec_allMutant (V : Type*) : configVec (allMutant V) = 1 := by
  ext v; simp [configVec_apply]
lemma configVec_nonneg {V : Type*} (x : V → Bool) (v : V) : 0 ≤ configVec x v := by
  rw [configVec_apply]; split_ifs <;> norm_num
lemma configVec_le_one {V : Type*} (x : V → Bool) (v : V) : configVec x v ≤ 1 := by
  rw [configVec_apply]; split_ifs <;> norm_num
@[grind =] lemma configVec_mul_self {V : Type*} (x : V → Bool) (v : V) :
    configVec x v * configVec x v = configVec x v := by cases x v <;> simp [configVec_apply]
/-- Complementing a binary configuration sends `configVec x` to `1 - configVec x`. -/
theorem configVec_not {V : Type*} (x : V → Bool) : configVec (fun v ↦ !x v) = 1 - configVec x := by
  ext v; simp only [Pi.sub_apply, Pi.one_apply, configVec_apply]; cases x v <;> norm_num
lemma configVec_injective (V : Type*) : Function.Injective (configVec (V := V)) := by
  intro x y hxy; ext v; have hv := congrFun hxy v
  cases hx : x v <;> cases hy : y v <;> simp [configVec_apply, hx, hy] at hv ⊢

/-- Total number of mutants (`true` vertices) in a configuration $x : V \to \mathrm{Bool}$. -/
def mutantCount {V : Type*} [Fintype V] (x : V → Bool) : ℕ :=
  (Finset.univ.filter fun v ↦ x v = true).card
lemma mutantCount_def {V : Type*} [Fintype V] (x : V → Bool) :
    mutantCount x = (Finset.univ.filter fun v ↦ x v = true).card := rfl
/-- The configuration space `V → Bool` has cardinality $2^{|V|}$. -/
theorem card_config (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (V → Bool) = 2 ^ Fintype.card V := by simp
lemma mutantCount_le_card {V : Type*} [Fintype V] (x : V → Bool) :
    mutantCount x ≤ Fintype.card V := Finset.card_filter_le _ _
@[simp, grind =] lemma mutantCount_allWildtype (V : Type*) [Fintype V] :
    mutantCount (allWildtype V) = 0 := by simp [mutantCount_def]
@[simp, grind =] lemma mutantCount_allMutant (V : Type*) [Fintype V] :
    mutantCount (allMutant V) = Fintype.card V := by simp [mutantCount_def]

/-- The real cast of `mutantCount x` equals the dot product `configVec x ⬝ᵥ 1`. -/
theorem cast_mutantCount_eq_dotProduct_one {V : Type*} [Fintype V] (x : V → Bool) :
    ((mutantCount x : ℕ) : ℝ) = configVec x ⬝ᵥ 1 := by
  simp [mutantCount_def, dotProduct, configVec_apply, Finset.sum_boole]
lemma sum_configVec {V : Type*} [Fintype V] (x : V → Bool) :
    ∑ v : V, configVec x v = (mutantCount x : ℝ) := by
  simpa [dotProduct] using (cast_mutantCount_eq_dotProduct_one x).symm

/-- A configuration has `0` mutants if and only if it is `allWildtype V`. -/
@[simp, grind =] theorem mutantCount_eq_zero_iff {V : Type*} [Fintype V] {x : V → Bool} :
    mutantCount x = 0 ↔ x = allWildtype V := by
  rw [mutantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun v ↦ by simpa using h (Finset.mem_univ v), fun h _ _ ↦ by simp [h]⟩

/-- A configuration has `Fintype.card V` mutants if and only if it is `allMutant V`. -/
@[simp, grind =] theorem mutantCount_eq_card_iff {V : Type*} [Fintype V] {x : V → Bool} :
    mutantCount x = Fintype.card V ↔ x = allMutant V := by
  rw [mutantCount_def, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  exact ⟨fun h ↦ funext fun v ↦ (Finset.mem_filter.mp (h v)).2, fun h v ↦ by simp [h]⟩

lemma mutantCount_update_true_of_false {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → Bool} {v' : V} (hv' : x v' = false) :
    mutantCount (Function.update x v' true) = mutantCount x + 1 := by
  have hfilter : (Finset.univ.filter fun u ↦ Function.update x v' true u = true) =
      insert v' (Finset.univ.filter fun u ↦ x u = true) := by
    ext u; by_cases huv : u = v'
    · subst huv; simp
    · simp [huv]
  rw [mutantCount_def, mutantCount_def, hfilter, Finset.card_insert_of_notMem (by simp [hv'])]

lemma mutantCount_update_false_of_true {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → Bool} {v' : V} (hv' : x v' = true) :
    mutantCount (Function.update x v' false) + 1 = mutantCount x := by
  have hx : x = Function.update (Function.update x v' false) v' true := by
    ext u; by_cases huv : u = v'
    · subst huv; simp [hv']
    · simp [Function.update_of_ne huv]
  conv_rhs => rw [hx]
  exact (mutantCount_update_true_of_false (by simp)).symm

private lemma update_eq_self_of_eq {V : Type*} [DecidableEq V] {x : V → Bool} {v' : V} {b : Bool}
    (h : x v' = b) : Function.update x v' b = x := by
  ext u; by_cases hu : u = v' <;> simp [hu, h]

lemma mutantCount_update_eq_add_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → Bool) (v v' : V) :
    mutantCount (Function.update x v' (x v)) = mutantCount x + 1 ↔ x v = true ∧ x v' = false := by
  cases hxv : x v <;> cases hxv' : x v'
  · simp [update_eq_self_of_eq hxv']
  · have := mutantCount_update_false_of_true hxv'
    simp only [Bool.false_eq_true, false_and, iff_false]; omega
  · simp [mutantCount_update_true_of_false hxv']
  · simp [update_eq_self_of_eq hxv']
lemma mutantCount_update_add_one_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → Bool) (v v' : V) :
    mutantCount (Function.update x v' (x v)) + 1 = mutantCount x ↔ x v = false ∧ x v' = true := by
  cases hxv : x v <;> cases hxv' : x v'
  · simp [update_eq_self_of_eq hxv']
  · simp [mutantCount_update_false_of_true hxv']
  · simp [mutantCount_update_true_of_false hxv']; omega
  · simp [update_eq_self_of_eq hxv']
lemma mutantCount_update_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → Bool) (v v' : V) :
    mutantCount (Function.update x v' (x v)) = mutantCount x ↔ x v = x v' := by
  cases hxv : x v <;> cases hxv' : x v'
  · simp [update_eq_self_of_eq hxv']
  · have := mutantCount_update_false_of_true hxv'; simp only [Bool.false_eq_true, iff_false]; omega
  · simp [mutantCount_update_true_of_false hxv']
  · simp [update_eq_self_of_eq hxv']
lemma abs_mutantCount_update_sub_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → Bool) (v v' : V) :
    |((mutantCount (Function.update x v' (x v)) : ℤ) - (mutantCount x : ℤ))| ≤ 1 := by
  cases hxv : x v <;> cases hxv' : x v'
  · simp [update_eq_self_of_eq hxv']
  · have := mutantCount_update_false_of_true hxv'
    simp [show (mutantCount (Function.update x v' false) : ℤ) - (mutantCount x : ℤ) = -1 by omega]
  · rw [mutantCount_update_true_of_false hxv']; push_cast; norm_num
  · simp [update_eq_self_of_eq hxv']

/-- Canonical slice $\mathcal{X}_\ell$ consisting of all configurations with $\ell$ mutants. -/
def configSlice (V : Type*) [Fintype V] (ℓ : ℕ) : Set (V → Bool) := {x | mutantCount x = ℓ}
lemma configSlice_def (V : Type*) [Fintype V] (ℓ : ℕ) :
    configSlice V ℓ = {x | mutantCount x = ℓ} := rfl
@[simp, grind =] lemma mem_configSlice_iff {V : Type*} [Fintype V] {ℓ : ℕ} {x : V → Bool} :
    x ∈ configSlice V ℓ ↔ mutantCount x = ℓ := Iff.rfl
lemma disjoint_configSlice {V : Type*} [Fintype V] {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≠ ℓ₂) :
    Disjoint (configSlice V ℓ₁) (configSlice V ℓ₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ h (hx₁.symm.trans hx₂)
/-- The family `configSlice V` is pairwise disjoint over `ℕ`. -/
theorem pairwiseDisjoint_configSlice (V : Type*) [Fintype V] :
    Set.PairwiseDisjoint Set.univ (configSlice V) := fun _ _ _ _ h ↦ disjoint_configSlice h
/-- Canonical decomposition $\mathcal{X} = \bigcup_{\ell \le |V|} \mathcal{X}_\ell$. -/
theorem biUnion_configSlice (V : Type*) [Fintype V] :
    (⋃ ℓ ≤ Fintype.card V, configSlice V ℓ) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_configSlice_iff, Set.mem_univ, iff_true]
  exact ⟨mutantCount x, mutantCount_le_card x, rfl⟩

end GraphConfigurations

/-! ### Part 3: Population Structure, Stationary Selection Policy, and Isothermal Property -/

section PopulationStructure

/-- Uniform selection policy $v \mapsto 1 / |V|$ on a finite vertex set $V$. -/
noncomputable def uniformPolicy (V : Type*) [Fintype V] : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
lemma uniformPolicy_def (V : Type*) [Fintype V] :
    uniformPolicy V = fun _ ↦ 1 / (Fintype.card V : ℝ) := rfl
@[simp, grind =] lemma uniformPolicy_apply {V : Type*} [Fintype V] (v : V) :
    uniformPolicy V v = 1 / (Fintype.card V : ℝ) := rfl
/-- On a nonempty finite type $V$, `uniformPolicy V` is a probability distribution. -/
theorem isProbDist_uniformPolicy (V : Type*) [Fintype V] [Nonempty V] :
    IsProbDist (uniformPolicy V) :=
  isProbDist_iff.mpr
    ⟨fun _ ↦ by rw [uniformPolicy_apply]; positivity, by simp [uniformPolicy_apply]⟩
@[simp, grind =] lemma uniformPolicy_dotProduct_one (V : Type*) [Fintype V] [Nonempty V] :
    uniformPolicy V ⬝ᵥ 1 = 1 := by simp [dotProduct]

/-- A weight matrix $W$ is **isothermal** if $\sum_{v'} W(v, v') = \sum_{v'} W(v', v)$ for all $v$.
-/
def IsIsothermal {V : Type*} [Fintype V] (W : Matrix V V ℝ) : Prop :=
  ∀ v : V, ∑ v', W v v' = ∑ v', W v' v
lemma isIsothermal_def {V : Type*} [Fintype V] (W : Matrix V V ℝ) :
    IsIsothermal W = ∀ v : V, ∑ v', W v v' = ∑ v', W v' v := rfl
@[simp, grind =] lemma isIsothermal_iff {V : Type*} [Fintype V] (W : Matrix V V ℝ) :
    IsIsothermal W ↔ ∀ v : V, ∑ v', W v v' = ∑ v', W v' v := Iff.rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalence between `Matrix.rowStochastic ℝ V` and `ProbabilityTheory.IsStochasticMatrix`. -/
theorem mem_rowStochastic_iff_isStochasticMatrix (W : Matrix V V ℝ) :
    W ∈ Matrix.rowStochastic ℝ V ↔ IsStochasticMatrix W :=
  (isStochasticMatrix_iff_mem_rowStochastic W).symm

/-- Unique stationary selection policy $\pi$ of an irreducible row-stochastic weight matrix $W$. -/
noncomputable def stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) : V → ℝ :=
  (hW_irr.isUnichain ((isStochasticMatrix_iff_mem_rowStochastic W).mpr hW_stoch)).stationary
lemma stationaryPolicy_def [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) :
    stationaryPolicy hW_stoch hW_irr =
      (hW_irr.isUnichain ((isStochasticMatrix_iff_mem_rowStochastic W).mpr hW_stoch)).stationary :=
  rfl
/-- `stationaryPolicy hW_stoch hW_irr` is a probability distribution on $V$. -/
theorem isProbDist_stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) :
    IsProbDist (stationaryPolicy hW_stoch hW_irr) :=
  (hW_irr.isUnichain
    ((isStochasticMatrix_iff_mem_rowStochastic W).mpr hW_stoch)).isProbDist_stationary
/-- Left-invariance $\pi W = \pi$ of `stationaryPolicy`. -/
@[simp, grind =] theorem stationaryPolicy_vecMul [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) :
    stationaryPolicy hW_stoch hW_irr ᵥ* W = stationaryPolicy hW_stoch hW_irr :=
  (hW_irr.isUnichain
    ((isStochasticMatrix_iff_mem_rowStochastic W).mpr hW_stoch)).isStationaryMeasure_stationary
/-- Normalization $\pi \mathbf{1}^\top = 1$ of `stationaryPolicy`. -/
@[simp, grind =] theorem stationaryPolicy_dotProduct_one [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) :
    stationaryPolicy hW_stoch hW_irr ⬝ᵥ 1 = 1 := by
  simpa [dotProduct] using (isProbDist_stationaryPolicy hW_stoch hW_irr).sum_eq_one

/-- Every coordinate of `stationaryPolicy hW_stoch hW_irr` is strictly positive. -/
theorem stationaryPolicy_pos [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) (v : V) :
    0 < stationaryPolicy hW_stoch hW_irr v := by
  have hprob := isProbDist_stationaryPolicy hW_stoch hW_irr
  have hne : stationaryPolicy hW_stoch hW_irr ≠ 0 := fun h0 ↦ by
    have h1 := stationaryPolicy_dotProduct_one hW_stoch hW_irr; simp [h0] at h1
  have heig :
      Wᵀ *ᵥ stationaryPolicy hW_stoch hW_irr = (1 : ℝ) • stationaryPolicy hW_stoch hW_irr := by
    rw [Matrix.mulVec_transpose, stationaryPolicy_vecMul, one_smul]
  exact hW_irr.transpose.pos_of_mulVec_eq_smul (fun u ↦ hprob.nonneg u) hne heig v

/-- Any real vector $\mu$ satisfying $\mu W = \mu$ and $\mu \mathbf{1}^\top = 1$ equals
`stationaryPolicy hW_stoch hW_irr`. -/
theorem eq_stationaryPolicy_of_vecMul [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible)
    {μ : V → ℝ} (hμW : μ ᵥ* W = μ) (hμ1 : μ ⬝ᵥ 1 = 1) :
    μ = stationaryPolicy hW_stoch hW_irr := by
  have heigπ :
      Wᵀ *ᵥ stationaryPolicy hW_stoch hW_irr = (1 : ℝ) • stationaryPolicy hW_stoch hW_irr := by
    rw [Matrix.mulVec_transpose, stationaryPolicy_vecMul, one_smul]
  have heigμ : Wᵀ *ᵥ μ = (1 : ℝ) • μ := by rw [Matrix.mulVec_transpose, hμW, one_smul]
  obtain ⟨c, rfl⟩ := hW_irr.transpose.exists_eq_smul_of_mulVec_eq_smul
    (stationaryPolicy_pos hW_stoch hW_irr) heigπ heigμ
  rw [smul_dotProduct, stationaryPolicy_dotProduct_one, smul_eq_mul, mul_one] at hμ1
  rw [hμ1, one_smul]

/-- A row-stochastic matrix $W$ is isothermal if and only if $\mathbf{1} W = \mathbf{1}$. -/
theorem isIsothermal_iff_one_vecMul_eq_one {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) : IsIsothermal W ↔ (1 : V → ℝ) ᵥ* W = 1 := by
  rw [isIsothermal_iff, funext_iff]; refine forall_congr' fun v ↦ ?_
  rw [Matrix.sum_row_of_mem_rowStochastic hW_stoch v]; simp [Matrix.vecMul, dotProduct, eq_comm]

/-- A row-stochastic matrix $W$ is isothermal if and only if $W$ is doubly stochastic. -/
theorem isIsothermal_iff_mem_doublyStochastic {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) : IsIsothermal W ↔ W ∈ doublyStochastic ℝ V := by
  rw [isIsothermal_iff_one_vecMul_eq_one hW_stoch, mem_doublyStochastic]
  exact ⟨fun h ↦ ⟨hW_stoch.1, hW_stoch.2, h⟩, fun h ↦ h.2.2⟩
lemma isIsothermal_of_mem_doublyStochastic {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V) :
    IsIsothermal W :=
  (isIsothermal_iff_mem_doublyStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW).1).mpr hW

/-- For an isothermal irreducible row-stochastic matrix $W$, `stationaryPolicy` is uniform. -/
theorem stationaryPolicy_eq_uniformPolicy_of_isIsothermal [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) (hiso : IsIsothermal W) :
    stationaryPolicy hW_stoch hW_irr = uniformPolicy V := by
  symm; refine eq_stationaryPolicy_of_vecMul hW_stoch hW_irr ?_ (uniformPolicy_dotProduct_one V)
  have hone : (1 : V → ℝ) ᵥ* W = 1 := (isIsothermal_iff_one_vecMul_eq_one hW_stoch).mp hiso
  rw [show uniformPolicy V = (1 / (Fintype.card V : ℝ)) • (1 : V → ℝ) by ext v; simp,
    Matrix.smul_vecMul, hone]

/-- For a doubly stochastic irreducible matrix $W$, `stationaryPolicy` is uniform. -/
theorem stationaryPolicy_eq_uniformPolicy_of_mem_doublyStochastic [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible)
    (hW_doub : W ∈ doublyStochastic ℝ V) :
    stationaryPolicy hW_stoch hW_irr = uniformPolicy V :=
  stationaryPolicy_eq_uniformPolicy_of_isIsothermal hW_stoch hW_irr
    (isIsothermal_of_mem_doublyStochastic hW_doub)

end PopulationStructure

/-! ### Part 4: Microscopic and Macroscopic Spatial Moran Processes -/

section SpatialMoranProcess

/-- Mutant selection mass $\zeta = x \mu^\top$ of configuration $x$ under selection policy $\mu$. -/
def mutantMass {V : Type*} [Fintype V] (μ : V → ℝ) (x : V → Bool) : ℝ := configVec x ⬝ᵥ μ
lemma mutantMass_def {V : Type*} [Fintype V] (μ : V → ℝ) (x : V → Bool) :
    mutantMass μ x = configVec x ⬝ᵥ μ := rfl
lemma mutantMass_eq_sum {V : Type*} [Fintype V] (μ : V → ℝ) (x : V → Bool) :
    mutantMass μ x = ∑ v : V, if x v then μ v else 0 := by
  simp [mutantMass_def, dotProduct, configVec_apply]
@[simp, grind =] lemma mutantMass_allWildtype {V : Type*} [Fintype V] (μ : V → ℝ) :
    mutantMass μ (allWildtype V) = 0 := by simp [mutantMass_def]
@[simp, grind =] lemma mutantMass_allMutant {V : Type*} [Fintype V] (μ : V → ℝ) :
    mutantMass μ (allMutant V) = ∑ v : V, μ v := by simp [mutantMass_def, dotProduct]
lemma mutantMass_nonneg {V : Type*} [Fintype V] {μ : V → ℝ} (hμ : IsProbDist μ)
    (x : V → Bool) : 0 ≤ mutantMass μ x :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (configVec_nonneg x v) (hμ.nonneg v)
lemma mutantMass_le_one {V : Type*} [Fintype V] {μ : V → ℝ} (hμ : IsProbDist μ)
    (x : V → Bool) : mutantMass μ x ≤ 1 := by
  rw [mutantMass_def, dotProduct, ← hμ.sum_eq_one]
  exact Finset.sum_le_sum fun v _ ↦
    (mul_le_mul_of_nonneg_right (configVec_le_one x v) (hμ.nonneg v)).trans_eq (one_mul _)

/-- Strict positivity of $1 + (r - 1)\,\mathrm{mutantMass}(\mu, x)$ for `IsProbDist μ` and
$0 < r$. -/
theorem one_add_sub_mul_mutantMass_pos {V : Type*} [Fintype V] {μ : V → ℝ} (hμ : IsProbDist μ)
    {r : ℝ} (hr : 0 < r) (x : V → Bool) : 0 < 1 + (r - 1) * mutantMass μ x := by
  set ζ := mutantMass μ x
  have hζ0 : 0 ≤ ζ := mutantMass_nonneg hμ x
  have hζ1 : ζ ≤ 1 := mutantMass_le_one hμ x
  rw [show 1 + (r - 1) * ζ = (1 - ζ) + r * ζ by ring]
  rcases eq_or_lt_of_le hζ0 with h0 | hpos
  · rw [← h0]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hζ1) (mul_pos hr hpos)

/-- Probability of selecting vertex $v$ for procreation in configuration $x$. -/
noncomputable def procreationProb {V : Type*} [Fintype V] (μ : V → ℝ) (r : ℝ) (x : V → Bool)
    (v : V) : ℝ := (if x v then r * μ v else μ v) / (1 + (r - 1) * mutantMass μ x)
lemma procreationProb_def {V : Type*} [Fintype V] (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    procreationProb μ r x =
      fun v ↦ (if x v then r * μ v else μ v) / (1 + (r - 1) * mutantMass μ x) := rfl
@[simp, grind =] lemma procreationProb_apply {V : Type*} [Fintype V] (μ : V → ℝ) (r : ℝ)
    (x : V → Bool) (v : V) : procreationProb μ r x v =
      (if x v then r * μ v else μ v) / (1 + (r - 1) * mutantMass μ x) := rfl

/-- For `IsProbDist μ` and $0 < r$, `procreationProb μ r x` is a probability distribution on $V$. -/
theorem isProbDist_procreationProb {V : Type*} [Fintype V] {μ : V → ℝ} (hμ : IsProbDist μ)
    {r : ℝ} (hr : 0 < r) (x : V → Bool) : IsProbDist (procreationProb μ r x) := by
  have hden := one_add_sub_mul_mutantMass_pos hμ hr x
  rw [isProbDist_iff]
  refine ⟨fun v ↦ div_nonneg (Bool.casesOn (x v) (hμ.nonneg v) (mul_nonneg hr.le (hμ.nonneg v)))
    hden.le, ?_⟩
  simp only [procreationProb_apply, ← Finset.sum_div]
  have hterm : ∀ v : V,
      (if x v then r * μ v else μ v) = μ v + (r - 1) * (configVec x v * μ v) := fun v ↦ by
    cases hxv : x v
    · simp [configVec_apply, hxv]
    · simp [configVec_apply, hxv]; ring
  have hnum : (∑ v : V, if x v then r * μ v else μ v) = 1 + (r - 1) * mutantMass μ x := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.sum_eq_one]; rfl
  rw [hnum, div_self hden.ne']

/-- Fixation stopping time $T_{\mathrm{fix}} = \inf\{k \ge 0 : X_k = \mathbf{1}\}$. -/
noncomputable def fixationTime {V Ω : Type*} (X : ℕ → Ω → (V → Bool)) : Ω → WithTop ℕ :=
  hittingAfter X {allMutant V} 0
lemma fixationTime_def {V Ω : Type*} (X : ℕ → Ω → (V → Bool)) :
    fixationTime X = hittingAfter X {allMutant V} 0 := rfl
/-- Absorption stopping time $T = \inf\{k \ge 0 : X_k \in \{\mathbf{0}, \mathbf{1}\}\}$. -/
noncomputable def absorptionTime {V Ω : Type*} (X : ℕ → Ω → (V → Bool)) : Ω → WithTop ℕ :=
  hittingAfter X {allWildtype V, allMutant V} 0
lemma absorptionTime_def {V Ω : Type*} (X : ℕ → Ω → (V → Bool)) :
    absorptionTime X = hittingAfter X {allWildtype V, allMutant V} 0 := rfl

/-- Macroscopic spatial Moran process $M_k(\omega) = \mathrm{mutantCount}(X_k(\omega))$. -/
def macSMP {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) (k : ℕ) (ω : Ω) : ℕ :=
  mutantCount (X k ω)
lemma macSMP_def {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) :
    macSMP X = fun k ω ↦ mutantCount (X k ω) := rfl
@[simp, grind =] lemma macSMP_apply {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) (k : ℕ)
    (ω : Ω) : macSMP X k ω = mutantCount (X k ω) := rfl
/-- Real-valued macroscopic spatial Moran process $(M_k(\omega) : \mathbb{R})$. -/
def macSMPReal {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) (k : ℕ) (ω : Ω) : ℝ :=
  (macSMP X k ω : ℝ)
lemma macSMPReal_def {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) :
    macSMPReal X = fun k ω ↦ (macSMP X k ω : ℝ) := rfl
@[simp, grind =] lemma macSMPReal_apply {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) (k : ℕ)
    (ω : Ω) : macSMPReal X k ω = (mutantCount (X k ω) : ℝ) := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transition matrix on `V → Bool` of the microscopic spatial Moran process. -/
noncomputable def micSMPMatrix (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun x y ↦ ∑ v : V, ∑ v' : V,
    if Function.update x v' (x v) = y then procreationProb μ r x v * W v v' else 0
lemma micSMPMatrix_def (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) :
    micSMPMatrix W μ r = Matrix.of fun x y ↦ ∑ v : V, ∑ v' : V,
      if Function.update x v' (x v) = y then procreationProb μ r x v * W v v' else 0 := rfl
@[simp, grind =] lemma micSMPMatrix_apply (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ)
    (x y : V → Bool) : micSMPMatrix W μ r x y = ∑ v : V, ∑ v' : V,
      if Function.update x v' (x v) = y then procreationProb μ r x v * W v v' else 0 := rfl

lemma sum_micSMPMatrix_mul (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool)
    (g : (V → Bool) → ℝ) : ∑ y : V → Bool, micSMPMatrix W μ r x y * g y =
      ∑ v : V, ∑ v' : V, procreationProb μ r x v * W v v' * g (Function.update x v' (x v)) := by
  simp_rw [micSMPMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v' _ ↦ by simp

/-- `micSMPMatrix` assigns zero probability whenever the mutant count changes by more than $1$. -/
theorem micSMPMatrix_eq_zero_of_dist_gt_one (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ)
    {x y : V → Bool} (h : 1 < |((mutantCount y : ℤ) - (mutantCount x : ℤ))|) :
    micSMPMatrix W μ r x y = 0 := by
  rw [micSMPMatrix_apply]; refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
  split_ifs with hup
  · subst hup; exact absurd (h.trans_le (abs_mutantCount_update_sub_le_one x v v')) (lt_irrefl _)
  · rfl

variable {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ}

/-- Any nonzero entry of `micSMPMatrix` changes `mutantCount` by at most $1$. -/
theorem abs_mutantCount_sub_le_one_of_micSMPMatrix_ne_zero {x y : V → Bool}
    (h : micSMPMatrix W μ r x y ≠ 0) : |((mutantCount y : ℤ) - (mutantCount x : ℤ))| ≤ 1 := by
  by_contra! hgt; exact h (micSMPMatrix_eq_zero_of_dist_gt_one W μ r hgt)

/-- For row-stochastic $W$, `IsProbDist μ`, and $0 < r$, `micSMPMatrix` is row-stochastic. -/
theorem micSMPMatrix_mem_rowStochastic (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) : micSMPMatrix W μ r ∈ Matrix.rowStochastic ℝ (V → Bool) := by
  have hp : ∀ x, IsProbDist (procreationProb μ r x) := fun x ↦ isProbDist_procreationProb hμ hr x
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [micSMPMatrix_apply]; refine Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun v' _ ↦ ?_
    split_ifs
    · exact mul_nonneg ((hp x).nonneg v) (Matrix.nonneg_of_mem_rowStochastic hW)
    · exact le_rfl
  · have hsum := sum_micSMPMatrix_mul W μ r x 1
    simp only [Pi.one_apply, mul_one] at hsum
    rw [hsum]; simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hW, mul_one]
    exact (hp x).sum_eq_one

/-- `allWildtype V` is an absorbing state of `micSMPMatrix`. -/
@[grind =] theorem micSMPMatrix_allWildtype (hW : W ∈ Matrix.rowStochastic ℝ V)
    (hμ : IsProbDist μ) (r : ℝ) (y : V → Bool) :
    micSMPMatrix W μ r (allWildtype V) y = if y = allWildtype V then 1 else 0 := by
  have hne : ∀ z, z ≠ allWildtype V → micSMPMatrix W μ 1 (allWildtype V) z = 0 := fun z hz ↦ by
    rw [micSMPMatrix_apply]
    exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun v' _ ↦ by
      simp [update_eq_self_of_eq (allWildtype_apply v'), hz.symm]
  have h1 : micSMPMatrix W μ r (allWildtype V) y = micSMPMatrix W μ 1 (allWildtype V) y := by
    simp [micSMPMatrix_apply]
  rw [h1]; split_ifs with hy
  · subst hy
    have hsum := Matrix.sum_row_of_mem_rowStochastic
      (micSMPMatrix_mem_rowStochastic hW hμ zero_lt_one) (allWildtype V)
    rwa [Fintype.sum_eq_single (allWildtype V) hne] at hsum
  · exact hne y hy

/-- `allMutant V` is an absorbing state of `micSMPMatrix`. -/
@[grind =] theorem micSMPMatrix_allMutant (hW : W ∈ Matrix.rowStochastic ℝ V)
    (hμ : IsProbDist μ) (hr : 0 < r) (y : V → Bool) :
    micSMPMatrix W μ r (allMutant V) y = if y = allMutant V then 1 else 0 := by
  have hne : ∀ z, z ≠ allMutant V → micSMPMatrix W μ r (allMutant V) z = 0 := fun z hz ↦ by
    rw [micSMPMatrix_apply]
    exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun v' _ ↦ by
      simp [update_eq_self_of_eq (allMutant_apply v'), hz.symm]
  split_ifs with hy
  · subst hy
    have hsum := Matrix.sum_row_of_mem_rowStochastic
      (micSMPMatrix_mem_rowStochastic hW hμ hr) (allMutant V)
    rwa [Fintype.sum_eq_single (allMutant V) hne] at hsum
  · exact hne y hy

/-- Markov transition kernel on `V → Bool` of the microscopic spatial Moran process. -/
noncomputable def micSMPKernel (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) : Kernel (V → Bool) (V → Bool) :=
  Matrix.rowStochastic.toKernel (((isStochasticMatrix_iff_mem_rowStochastic
    (micSMPMatrix W μ r)).mpr (micSMPMatrix_mem_rowStochastic hW hμ hr)).toRowStochastic)
lemma micSMPKernel_def (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r) :
    micSMPKernel hW hμ hr = Matrix.rowStochastic.toKernel
      (((isStochasticMatrix_iff_mem_rowStochastic (micSMPMatrix W μ r)).mpr
        (micSMPMatrix_mem_rowStochastic hW hμ hr)).toRowStochastic) := rfl
instance instIsMarkovKernelMicSMPKernel (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) : IsMarkovKernel (micSMPKernel hW hμ hr) := by
  rw [micSMPKernel_def]; infer_instance
@[simp, grind =] lemma micSMPKernel_real_singleton (hW : W ∈ Matrix.rowStochastic ℝ V)
    (hμ : IsProbDist μ) (hr : 0 < r) (x y : V → Bool) :
    (micSMPKernel hW hμ hr x).real {y} = micSMPMatrix W μ r x y := by
  rw [micSMPKernel_def, Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply]
/-- Integrating any real function against `micSMPKernel` equals finite summation against
`micSMPMatrix`. -/
@[simp, grind =] theorem integral_micSMPKernel (hW : W ∈ Matrix.rowStochastic ℝ V)
    (hμ : IsProbDist μ) (hr : 0 < r) (x : V → Bool) (f : (V → Bool) → ℝ) :
    ∫ y, f y ∂(micSMPKernel hW hμ hr x) = ∑ y : V → Bool, micSMPMatrix W μ r x y * f y := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [micSMPKernel_real_singleton, smul_eq_mul]

/-- Path law on `ℕ → V → Bool` of the microscopic spatial Moran process with initial law `α`. -/
noncomputable def micSMPLaw (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (V → Bool)) : Measure (ℕ → V → Bool) := markovChainLaw α (micSMPKernel hW hμ hr)
lemma micSMPLaw_def (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (V → Bool)) : micSMPLaw hW hμ hr α = markovChainLaw α (micSMPKernel hW hμ hr) :=
  rfl
instance instIsProbabilityMeasureMicSMPLaw (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (α : Measure (V → Bool)) [IsProbabilityMeasure α] :
    IsProbabilityMeasure (micSMPLaw hW hμ hr α) := by rw [micSMPLaw_def]; infer_instance
instance instIsFiniteMeasureMicSMPLaw (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (α : Measure (V → Bool)) [IsFiniteMeasure α] :
    IsFiniteMeasure (micSMPLaw hW hμ hr α) := by rw [micSMPLaw_def]; infer_instance
/-- The coordinate process under `micSMPLaw` is a Markov chain wrt `Filtration.piLE`. -/
theorem isMarkovChain_micSMPLaw (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (α : Measure (V → Bool)) [IsFiniteMeasure α] :
    IsMarkovChain Filtration.piLE (fun k ω ↦ ω k) (micSMPKernel hW hμ hr)
      (micSMPLaw hW hμ hr α) := isMarkovChain_markovChainLaw α (micSMPKernel hW hμ hr)

/-- Fixation probability $\mathbb{P}(T_{\mathrm{fix}} < \infty \mid X_0 \sim \alpha)$. -/
noncomputable def fixationProb (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (V → Bool)) : ℝ :=
  (micSMPLaw hW hμ hr α).real {ω | fixationTime (fun k w ↦ w k) ω < ⊤}
lemma fixationProb_def (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r)
    (α : Measure (V → Bool)) :
    fixationProb hW hμ hr α =
      (micSMPLaw hW hμ hr α).real {ω | fixationTime (fun k w ↦ w k) ω < ⊤} := rfl
/-- Fixation probability $\rho_x = \mathbb{P}(T_{\mathrm{fix}} < \infty \mid X_0 = x)$. -/
noncomputable def fixationProbFrom (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (x : V → Bool) : ℝ := fixationProb hW hμ hr (Measure.dirac x)
lemma fixationProbFrom_def (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r)
    (x : V → Bool) : fixationProbFrom hW hμ hr x = fixationProb hW hμ hr (Measure.dirac x) := rfl

/-- One-step Markov conditional expectation identity wrt `Filtration.piLE`. -/
theorem condExp_next_micSMPLaw (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (α : Measure (V → Bool)) [IsFiniteMeasure α] (k : ℕ) (g : (V → Bool) → ℝ) :
    (micSMPLaw hW hμ hr α)[fun ω ↦ g (ω (k + 1)) | Filtration.piLE k]
      =ᵐ[micSMPLaw hW hμ hr α] fun ω ↦ ∫ y, g y ∂(micSMPKernel hW hμ hr (ω k)) :=
  (isMarkovChain_micSMPLaw hW hμ hr α).condExp_eq k g Measurable.of_discrete
    ⟨∑ z : V → Bool, ‖g z‖,
      fun x ↦ Finset.single_le_sum (fun z _ ↦ norm_nonneg (g z)) (Finset.mem_univ x)⟩

/-- Markov conditional expectation $\mathbb{E}[M_{k+1} \mid \mathcal{F}_k] =
\mathbb{E}[M_{k+1} \mid X_k]$ for `macSMPReal` wrt `Filtration.piLE`. -/
theorem condExp_macSMPReal_succ (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ)
    (hr : 0 < r) (α : Measure (V → Bool)) [IsFiniteMeasure α] (k : ℕ) :
    (micSMPLaw hW hμ hr α)[macSMPReal (fun j ω ↦ ω j) (k + 1) | Filtration.piLE k]
      =ᵐ[micSMPLaw hW hμ hr α]
        fun ω ↦ ∫ y, (mutantCount y : ℝ) ∂(micSMPKernel hW hμ hr (ω k)) :=
  condExp_next_micSMPLaw hW hμ hr α k (fun y ↦ (mutantCount y : ℝ))

end SpatialMoranProcess

/-! ### Part 5: Increase, Decrease, and Hold Probabilities & Matrix Identities -/

section TransitionProbabilities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Selection-weighted edge matrix $W_\mu = \mathrm{diag}(\mu) W$. -/
def weightedMatrix (W : Matrix V V ℝ) (μ : V → ℝ) : Matrix V V ℝ := Matrix.diagonal μ * W
lemma weightedMatrix_def (W : Matrix V V ℝ) (μ : V → ℝ) :
    weightedMatrix W μ = Matrix.diagonal μ * W := rfl
@[simp, grind =] lemma weightedMatrix_apply (W : Matrix V V ℝ) (μ : V → ℝ) (v v' : V) :
    weightedMatrix W μ v v' = μ v * W v v' := by simp [weightedMatrix_def]

/-- Total probability $p^+(x)$ of increasing the mutant count by $1$ in one step from $x$. -/
noncomputable def probIncrease (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) : ℝ :=
  ∑ y : V → Bool, if mutantCount y = mutantCount x + 1 then micSMPMatrix W μ r x y else 0
lemma probIncrease_def (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probIncrease W μ r x =
      ∑ y : V → Bool, if mutantCount y = mutantCount x + 1 then micSMPMatrix W μ r x y else 0 := rfl
/-- Total probability $p^-(x)$ of decreasing the mutant count by $1$ in one step from $x$. -/
noncomputable def probDecrease (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) : ℝ :=
  ∑ y : V → Bool, if mutantCount y + 1 = mutantCount x then micSMPMatrix W μ r x y else 0
lemma probDecrease_def (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probDecrease W μ r x =
      ∑ y : V → Bool, if mutantCount y + 1 = mutantCount x then micSMPMatrix W μ r x y else 0 := rfl
/-- Total probability $p_0(x)$ that the mutant count remains unchanged in one step from $x$. -/
noncomputable def probHold (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) : ℝ :=
  ∑ y : V → Bool, if mutantCount y = mutantCount x then micSMPMatrix W μ r x y else 0
lemma probHold_def (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probHold W μ r x =
      ∑ y : V → Bool, if mutantCount y = mutantCount x then micSMPMatrix W μ r x y else 0 := rfl

private lemma micSMPMatrix_step_cases (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x y : V → Bool) :
    micSMPMatrix W μ r x y = 0 ∨ mutantCount y = mutantCount x + 1 ∨
      mutantCount y + 1 = mutantCount x ∨ mutantCount y = mutantCount x := by
  by_cases h0 : micSMPMatrix W μ r x y = 0
  · exact Or.inl h0
  · have habs := abs_mutantCount_sub_le_one_of_micSMPMatrix_ne_zero h0
    rw [abs_le] at habs; right; omega

/-- For row-stochastic $W$, `IsProbDist μ`, and $0 < r$, `p^+ + p^- + p_0 = 1`. -/
theorem probIncrease_add_probDecrease_add_probHold_eq_one {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r) (x : V → Bool) :
    probIncrease W μ r x + probDecrease W μ r x + probHold W μ r x = 1 := by
  have hstoch := micSMPMatrix_mem_rowStochastic hW hμ hr
  rw [probIncrease_def, probDecrease_def, probHold_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Matrix.sum_row_of_mem_rowStochastic hstoch x]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcases := micSMPMatrix_step_cases W μ r x y
  set m := micSMPMatrix W μ r x y
  rcases hcases with h0 | h1 | h2 | h3
  · simp only [h0, ite_self, add_zero]
  · simp only [h1, ↓reduceIte, show ¬ (mutantCount x + 1 + 1 = mutantCount x) by omega,
      show ¬ (mutantCount x + 1 = mutantCount x) by omega, add_zero]
  · simp only [← h2, ↓reduceIte, show ¬ (mutantCount y = mutantCount y + 1 + 1) by omega,
      show ¬ (mutantCount y = mutantCount y + 1) by omega, zero_add, add_zero]
  · simp only [h3, ↓reduceIte, show ¬ (mutantCount x = mutantCount x + 1) by omega,
      show ¬ (mutantCount x + 1 = mutantCount x) by omega, zero_add]

/-- Expected one-step mutant count from $x$ equals $\mathrm{mutantCount}(x) + p^+(x) - p^-(x)$. -/
theorem sum_micSMPMatrix_mul_mutantCount {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r) (x : V → Bool) :
    ∑ y : V → Bool, micSMPMatrix W μ r x y * (mutantCount y : ℝ) =
      (mutantCount x : ℝ) + probIncrease W μ r x - probDecrease W μ r x := by
  have h1 := probIncrease_add_probDecrease_add_probHold_eq_one hW hμ hr x
  have hexp : ∑ y : V → Bool, micSMPMatrix W μ r x y * (mutantCount y : ℝ) =
      ((mutantCount x : ℝ) + 1) * probIncrease W μ r x +
        ((mutantCount x : ℝ) - 1) * probDecrease W μ r x +
        (mutantCount x : ℝ) * probHold W μ r x := by
    rw [probIncrease_def, probDecrease_def, probHold_def, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcases := micSMPMatrix_step_cases W μ r x y
    set m := micSMPMatrix W μ r x y
    rcases hcases with h0 | hinc | hdec | hhold
    · simp only [h0, ite_self, mul_zero, zero_mul, add_zero]
    · simp only [hinc, ↓reduceIte, show ¬ (mutantCount x + 1 + 1 = mutantCount x) by omega,
        show ¬ (mutantCount x + 1 = mutantCount x) by omega, mul_zero, add_zero, Nat.cast_add,
        Nat.cast_one]; ring
    · simp only [← hdec, ↓reduceIte, show ¬ (mutantCount y = mutantCount y + 1 + 1) by omega,
        show ¬ (mutantCount y = mutantCount y + 1) by omega, mul_zero, zero_add, add_zero,
        Nat.cast_add, Nat.cast_one]; ring
    · simp only [hhold, ↓reduceIte, show ¬ (mutantCount x = mutantCount x + 1) by omega,
        show ¬ (mutantCount x + 1 = mutantCount x) by omega, mul_zero, zero_add]; ring
  rw [hexp]; linear_combination (mutantCount x : ℝ) * h1

lemma weightedMatrix_mulVec_one {W : Matrix V V ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V)
    (μ : V → ℝ) : weightedMatrix W μ *ᵥ 1 = μ := by
  rw [weightedMatrix_def, ← Matrix.mulVec_mulVec, hW.2]; ext v
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
lemma transpose_weightedMatrix_mulVec_one (W : Matrix V V ℝ) (μ : V → ℝ) :
    (weightedMatrix W μ)ᵀ *ᵥ 1 = μ ᵥ* W := by
  ext v'; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, weightedMatrix_apply]
/-- For row-stochastic $W$, `configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ 1) = mutantMass μ x`. -/
theorem configVec_dotProduct_weightedMatrix_mulVec_one {W : Matrix V V ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (μ : V → ℝ) (x : V → Bool) :
    configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ 1) = mutantMass μ x := by
  rw [weightedMatrix_mulVec_one hW, mutantMass_def]

/-- Matrix bilinear-form expression for `probIncrease`:
$p^+(x) = \frac{r}{1 + (r - 1)\zeta}\, x W_\mu (\mathbf{1} - x)^\top$. -/
theorem probIncrease_eq_dotProduct_one_sub (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probIncrease W μ r x = (r / (1 + (r - 1) * mutantMass μ x)) *
      (configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x))) := by
  have hsum := sum_micSMPMatrix_mul W μ r x
    (fun y ↦ if mutantCount y = mutantCount x + 1 then (1 : ℝ) else 0)
  have hlhs : probIncrease W μ r x = ∑ y : V → Bool,
      micSMPMatrix W μ r x y * (if mutantCount y = mutantCount x + 1 then (1 : ℝ) else 0) := by
    rw [probIncrease_def]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  rw [hlhs, hsum]; simp only [mutantCount_update_eq_add_one_iff, dotProduct, Matrix.mulVec,
    weightedMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
  cases hxv : x v <;> cases hxv' : x v' <;>
    simp [procreationProb_apply, configVec_apply, hxv, hxv']; ring

/-- Expanded matrix formula for `probIncrease` under arbitrary selection policy $\mu$. -/
theorem probIncrease_eq_sub_dotProduct (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probIncrease W μ r x = (r / (1 + (r - 1) * mutantMass μ x)) *
      (configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ 1) -
        configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
  rw [probIncrease_eq_dotProduct_one_sub, Matrix.mulVec_sub, dotProduct_sub]

/-- Matrix bilinear-form expression for `probDecrease`:
$p^-(x) = \frac{1}{1 + (r - 1)\zeta}\, (\mathbf{1} - x) W_\mu x^\top$. -/
theorem probDecrease_eq_one_sub_dotProduct (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probDecrease W μ r x = (1 / (1 + (r - 1) * mutantMass μ x)) *
      ((1 - configVec x) ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
  have hsum := sum_micSMPMatrix_mul W μ r x
    (fun y ↦ if mutantCount y + 1 = mutantCount x then (1 : ℝ) else 0)
  have hlhs : probDecrease W μ r x = ∑ y : V → Bool,
      micSMPMatrix W μ r x y * (if mutantCount y + 1 = mutantCount x then (1 : ℝ) else 0) := by
    rw [probDecrease_def]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  rw [hlhs, hsum]; simp only [mutantCount_update_add_one_eq_iff, dotProduct, Matrix.mulVec,
    weightedMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
  cases hxv : x v <;> cases hxv' : x v' <;>
    simp [procreationProb_apply, configVec_apply, hxv, hxv']; ring

/-- Expanded matrix formula for `probDecrease` under arbitrary selection policy $\mu$. -/
theorem probDecrease_eq_sub_dotProduct (W : Matrix V V ℝ) (μ : V → ℝ) (r : ℝ) (x : V → Bool) :
    probDecrease W μ r x = (1 / (1 + (r - 1) * mutantMass μ x)) *
      (configVec x ⬝ᵥ ((weightedMatrix W μ)ᵀ *ᵥ 1) -
        configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
  rw [probDecrease_eq_one_sub_dotProduct, sub_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm ((weightedMatrix W μ)ᵀ *ᵥ 1)]

/-- For row-stochastic $W$, `probIncrease` simplifies to
$\frac{r}{1 + (r - 1)\zeta}\,(\zeta - x W_\mu x^\top)$. -/
theorem probIncrease_eq_mutantMass_sub {W : Matrix V V ℝ} (hW : W ∈ Matrix.rowStochastic ℝ V)
    (μ : V → ℝ) (r : ℝ) (x : V → Bool) : probIncrease W μ r x =
      (r / (1 + (r - 1) * mutantMass μ x)) *
        (mutantMass μ x - configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
  rw [probIncrease_eq_sub_dotProduct, configVec_dotProduct_weightedMatrix_mulVec_one hW]

/-- Under stationary selection $\mu W = \mu$, `probDecrease` simplifies to
$\frac{1}{1 + (r - 1)\zeta}\,(\zeta - x W_\mu x^\top)$. -/
theorem probDecrease_eq_mutantMass_sub_of_stationary {W : Matrix V V ℝ} {μ : V → ℝ}
    (hstat : μ ᵥ* W = μ) (r : ℝ) (x : V → Bool) : probDecrease W μ r x =
      (1 / (1 + (r - 1) * mutantMass μ x)) *
        (mutantMass μ x - configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
  rw [probDecrease_eq_sub_dotProduct, transpose_weightedMatrix_mulVec_one, hstat, mutantMass_def]

/-- Under row-stochastic $W$, `IsProbDist μ`, $0 < r$, and $\mu W = \mu$, `probHold` equals
$1 - \frac{r + 1}{1 + (r - 1)\zeta}\,(\zeta - x W_\mu x^\top)$. -/
theorem probHold_eq_of_stationary {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (hμ : IsProbDist μ) (hr : 0 < r) (hstat : μ ᵥ* W = μ)
    (x : V → Bool) : probHold W μ r x = 1 - ((r + 1) / (1 + (r - 1) * mutantMass μ x)) *
      (mutantMass μ x - configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
  have hsum := probIncrease_add_probDecrease_add_probHold_eq_one hW hμ hr x
  have hcomb : probIncrease W μ r x + probDecrease W μ r x =
      ((r + 1) / (1 + (r - 1) * mutantMass μ x)) *
        (mutantMass μ x - configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)) := by
    rw [probIncrease_eq_mutantMass_sub hW, probDecrease_eq_mutantMass_sub_of_stationary hstat]; ring
  linarith

/-- Under row-stochastic $W$ and $\mu W = \mu$, `probIncrease = r * probDecrease`. -/
theorem probIncrease_eq_mul_probDecrease_of_stationary {W : Matrix V V ℝ} {μ : V → ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ V) (hstat : μ ᵥ* W = μ) (r : ℝ) (x : V → Bool) :
    probIncrease W μ r x = r * probDecrease W μ r x := by
  rw [probIncrease_eq_mutantMass_sub hW, probDecrease_eq_mutantMass_sub_of_stationary hstat]; ring

end TransitionProbabilities

/-! ### Part 6: Complete Graph with Loops Recovers the Classic Moran Process -/

section CompleteGraph

/-- Uniform all-pairs weight matrix $W = |V|^{-1} \mathbf{1}^\top \mathbf{1}$ on $V$. -/
noncomputable def completeWeightMatrix (V : Type*) [Fintype V] : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ 1 / (Fintype.card V : ℝ)
lemma completeWeightMatrix_def (V : Type*) [Fintype V] :
    completeWeightMatrix V = Matrix.of fun _ _ ↦ 1 / (Fintype.card V : ℝ) := rfl
@[simp, grind =] lemma completeWeightMatrix_apply {V : Type*} [Fintype V] (v v' : V) :
    completeWeightMatrix V v v' = 1 / (Fintype.card V : ℝ) := rfl

/-- On a nonempty finite vertex set $V$, `completeWeightMatrix V` is doubly stochastic. -/
theorem completeWeightMatrix_mem_doublyStochastic (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] : completeWeightMatrix V ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by rw [completeWeightMatrix_apply]; positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [completeWeightMatrix_apply]

/-- On a nonempty finite vertex set $V$, `completeWeightMatrix V` is row-stochastic. -/
theorem completeWeightMatrix_mem_rowStochastic (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] : completeWeightMatrix V ∈ Matrix.rowStochastic ℝ V :=
  (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
    (completeWeightMatrix_mem_doublyStochastic V)).1

/-- On a nonempty finite vertex set $V$, `completeWeightMatrix V` is irreducible. -/
theorem isIrreducible_completeWeightMatrix (V : Type*) [Fintype V] [Nonempty V] :
    (completeWeightMatrix V).IsIrreducible := by
  have hpos : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos; positivity
  refine ⟨fun _ _ ↦ by rw [completeWeightMatrix_apply]; exact hpos.le, fun i j ↦ ?_⟩
  let : Quiver V := Matrix.toQuiver (completeWeightMatrix V)
  have he : 0 < completeWeightMatrix V i j := by simpa using hpos
  exact ⟨Quiver.Path.nil.cons (PLift.up he), Nat.zero_lt_one⟩

/-- The unique stationary selection policy of `completeWeightMatrix V` is `uniformPolicy V`. -/
@[simp, grind =] theorem stationaryPolicy_completeWeightMatrix (V : Type*) [Fintype V]
    [DecidableEq V] [Nonempty V] :
    stationaryPolicy (completeWeightMatrix_mem_rowStochastic V)
      (isIrreducible_completeWeightMatrix V) = uniformPolicy V :=
  stationaryPolicy_eq_uniformPolicy_of_mem_doublyStochastic
    (completeWeightMatrix_mem_rowStochastic V) (isIrreducible_completeWeightMatrix V)
    (completeWeightMatrix_mem_doublyStochastic V)

/-- On `configSlice V j`, `mutantMass` under `uniformPolicy V` equals $j / |V|$. -/
theorem mutantMass_uniformPolicy_of_mem_configSlice {V : Type*} [Fintype V] {j : ℕ}
    {x : V → Bool} (hx : x ∈ configSlice V j) :
    mutantMass (uniformPolicy V) x = (j : ℝ) / (Fintype.card V : ℝ) := by
  rw [mutantMass_def, dotProduct]
  simp only [uniformPolicy_apply, ← Finset.sum_mul, sum_configVec, mem_configSlice_iff.mp hx]; ring

/-- On `configSlice V j`, $x\,\mathrm{diag}(\pi) W x^\top = (j / |V|)^2$ on the complete graph. -/
theorem dotProduct_weightedMatrix_completeWeightMatrix_of_mem_configSlice {V : Type*} [Fintype V]
    [DecidableEq V] {j : ℕ} {x : V → Bool} (hx : x ∈ configSlice V j) :
    configVec x ⬝ᵥ (weightedMatrix (completeWeightMatrix V) (uniformPolicy V) *ᵥ configVec x) =
      ((j : ℝ) / (Fintype.card V : ℝ)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, weightedMatrix_apply, uniformPolicy_apply,
    completeWeightMatrix_apply]
  have hinner : (∑ v' : V, 1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) * configVec x v') =
      (1 / (Fintype.card V : ℝ)) ^ 2 * (j : ℝ) := by
    have hmul : ∀ v' : V,
        1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) * configVec x v' =
          (1 / (Fintype.card V : ℝ)) ^ 2 * configVec x v' := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, sum_configVec, mem_configSlice_iff.mp hx]
  rw [hinner, ← Finset.sum_mul, sum_configVec, mem_configSlice_iff.mp hx]; ring

/-- On `configSlice V j`, `probDecrease` on the complete graph equals `classicMoranDown`. -/
theorem probDecrease_completeWeightMatrix_eq_classicMoranDown {V : Type*} [Fintype V]
    [DecidableEq V] (r : ℝ) {j : ℕ} {x : V → Bool} (hx : x ∈ configSlice V j) :
    probDecrease (completeWeightMatrix V) (uniformPolicy V) r x =
      classicMoranDown (Fintype.card V) r j := by
  have hxj : mutantCount x = j := mem_configSlice_iff.mp hx
  have hjle : j ≤ Fintype.card V := hxj ▸ mutantCount_le_card x
  by_cases hj : 0 < j ∧ j < Fintype.card V
  · rcases hj with ⟨hj0, hjn⟩
    have hn : 0 < Fintype.card V := hj0.trans hjn
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
    have hstat : uniformPolicy V ᵥ* completeWeightMatrix V = uniformPolicy V := by
      rw [← stationaryPolicy_completeWeightMatrix V]
      exact stationaryPolicy_vecMul (completeWeightMatrix_mem_rowStochastic V)
        (isIrreducible_completeWeightMatrix V)
    rw [probDecrease_eq_mutantMass_sub_of_stationary hstat,
      mutantMass_uniformPolicy_of_mem_configSlice hx,
      dotProduct_weightedMatrix_completeWeightMatrix_of_mem_configSlice hx,
      classicMoranDown_of_lt hj0 hjn, Nat.cast_sub hjle,
      show 1 + (r - 1) * ((j : ℝ) / (Fintype.card V : ℝ)) =
        1 + (r - 1) * (j : ℝ) / (Fintype.card V : ℝ) by ring,
      show (j : ℝ) / (Fintype.card V : ℝ) - ((j : ℝ) / (Fintype.card V : ℝ)) ^ 2 =
        (((Fintype.card V : ℝ) - (j : ℝ)) / (Fintype.card V : ℝ)) *
          ((j : ℝ) / (Fintype.card V : ℝ)) by field_simp [hnR.ne'], mul_assoc]
  · simp only [classicMoranDown_def, hj, ↓reduceIte, probDecrease_eq_one_sub_dotProduct]
    have hbd : j = 0 ∨ j = Fintype.card V := by omega
    rcases hbd with rfl | rfl
    · rw [mutantCount_eq_zero_iff.mp hxj]; simp
    · rw [mutantCount_eq_card_iff.mp hxj]; simp

/-- On `configSlice V j`, `probIncrease` on the complete graph equals `classicMoranUp`. -/
theorem probIncrease_completeWeightMatrix_eq_classicMoranUp {V : Type*} [Fintype V]
    [DecidableEq V] (r : ℝ) {j : ℕ} {x : V → Bool} (hx : x ∈ configSlice V j) :
    probIncrease (completeWeightMatrix V) (uniformPolicy V) r x =
      classicMoranUp (Fintype.card V) r j := by
  rcases isEmpty_or_nonempty V with _ | _
  · have hle : j ≤ Fintype.card V := hx ▸ mutantCount_le_card x
    rw [Fintype.card_eq_zero] at hle
    rcases Nat.eq_zero_of_le_zero hle with rfl
    rw [mutantCount_eq_zero_iff.mp hx]; simp [probIncrease_eq_dotProduct_one_sub]
  · have hstat : uniformPolicy V ᵥ* completeWeightMatrix V = uniformPolicy V := by
      rw [← stationaryPolicy_completeWeightMatrix V]
      exact stationaryPolicy_vecMul (completeWeightMatrix_mem_rowStochastic V)
        (isIrreducible_completeWeightMatrix V)
    rw [probIncrease_eq_mul_probDecrease_of_stationary (completeWeightMatrix_mem_rowStochastic V)
      hstat, probDecrease_completeWeightMatrix_eq_classicMoranDown r hx,
      classicMoranUp_eq_mul_classicMoranDown]

/-- Bounded mutant-count projection `mutantCountFin : (V → Bool) → Fin (Fintype.card V + 1)`. -/
def mutantCountFin {V : Type*} [Fintype V] (x : V → Bool) : Fin (Fintype.card V + 1) :=
  ⟨mutantCount x, Nat.lt_succ_of_le (mutantCount_le_card x)⟩
lemma mutantCountFin_def {V : Type*} [Fintype V] (x : V → Bool) :
    mutantCountFin x = ⟨mutantCount x, Nat.lt_succ_of_le (mutantCount_le_card x)⟩ := rfl
@[simp, grind =] lemma val_mutantCountFin {V : Type*} [Fintype V] (x : V → Bool) :
    (mutantCountFin x).val = mutantCount x := rfl
@[simp, grind =] lemma mutantCountFin_allWildtype (V : Type*) [Fintype V] :
    mutantCountFin (allWildtype V) = 0 := by ext; simp
@[simp, grind =] lemma mutantCountFin_allMutant (V : Type*) [Fintype V] :
    mutantCountFin (allMutant V) = Fin.last (Fintype.card V) := by ext; simp
@[simp, grind =] lemma mutantCountFin_eq_last_iff {V : Type*} [Fintype V] {x : V → Bool} :
    mutantCountFin x = Fin.last (Fintype.card V) ↔ x = allMutant V := by
  rw [Fin.ext_iff, val_mutantCountFin, Fin.val_last, mutantCount_eq_card_iff]

/-- One-step lumpability of the complete-graph spatial Moran kernel along `mutantCountFin`. -/
theorem micSMPKernel_completeWeightMatrix_map_mutantCountFin {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {r : ℝ} (hr : 0 < r) (x : V → Bool) :
    (micSMPKernel (completeWeightMatrix_mem_rowStochastic V)
      (isProbDist_uniformPolicy V) hr x).map mutantCountFin =
      classicMoranKernel (Fintype.card V) hr (mutantCountFin x) := by
  let κMic := micSMPKernel (completeWeightMatrix_mem_rowStochastic V)
    (isProbDist_uniformPolicy V) hr
  refine Measure.ext_iff_singleton.mpr fun k ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  change ((κMic x).map mutantCountFin).real {k} =
    (classicMoranKernel (Fintype.card V) hr (mutantCountFin x)).real {k}
  rw [classicMoranKernel_real_singleton,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton k)]
  have hpre : (κMic x).real (mutantCountFin ⁻¹' {k}) = ∑ y : V → Bool,
      if mutantCount y = k.val then
        micSMPMatrix (completeWeightMatrix V) (uniformPolicy V) r x y else 0 := by
    rw [← integral_indicator_one MeasurableSet.of_discrete, integral_micSMPKernel]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : mutantCountFin y = k
    · have hmem : y ∈ mutantCountFin ⁻¹' ({k} : Set _) := by simpa using hy
      have hyval : mutantCount y = k.val := congrArg Fin.val hy
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hyval, ↓reduceIte]
    · have hmem : y ∉ mutantCountFin ⁻¹' ({k} : Set _) := by simpa using hy
      simp only [Set.indicator_of_notMem hmem, mul_zero,
        show mutantCount y ≠ k.val from fun h ↦ hy (Fin.ext h), ↓reduceIte]
  rw [hpre, classicMoranMatrix_apply]
  have hx_mem : x ∈ configSlice V (mutantCount x) := rfl
  have hp_inc := probIncrease_completeWeightMatrix_eq_classicMoranUp r hx_mem
  have hp_dec := probDecrease_completeWeightMatrix_eq_classicMoranDown r hx_mem
  have hsum1 := probIncrease_add_probDecrease_add_probHold_eq_one
    (completeWeightMatrix_mem_rowStochastic V) (isProbDist_uniformPolicy V) hr x
  split_ifs with hdiag hup hdown
  · subst hdiag; change probHold (completeWeightMatrix V) (uniformPolicy V) r x = _
    simp only [val_mutantCountFin]; linarith
  · simp only [val_mutantCountFin] at hup ⊢; rw [hup]; exact hp_inc
  · simp only [val_mutantCountFin] at hdown ⊢
    simp_rw [show ∀ y : V → Bool, (mutantCount y = k.val) ↔ (mutantCount y + 1 = mutantCount x)
      from fun _ ↦ by omega]; exact hp_dec
  · simp only [Fin.ext_iff, val_mutantCountFin] at hdiag hup hdown
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hy
    · refine micSMPMatrix_eq_zero_of_dist_gt_one _ _ _ ?_; rw [hy, lt_abs]; omega
    · rfl

/-- Coordinatewise projection by `mutantCountFin` sends `micSMPLaw` on the complete graph with
uniform selection and initial distribution `α` to `classicMoranLaw` with initial distribution
`α.map mutantCountFin`. -/
theorem micSMPLaw_completeWeightMatrix_map_mutantCountFin {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {r : ℝ} (hr : 0 < r)
    (α : Measure (V → Bool)) [IsFiniteMeasure α] :
    (micSMPLaw (completeWeightMatrix_mem_rowStochastic V) (isProbDist_uniformPolicy V) hr α).map
      (fun ω n ↦ mutantCountFin (ω n)) =
      classicMoranLaw (Fintype.card V) hr (α.map mutantCountFin) :=
  Measure.markovChainLaw_map_comp α
    (micSMPKernel (completeWeightMatrix_mem_rowStochastic V) (isProbDist_uniformPolicy V) hr)
    (classicMoranKernel (Fintype.card V) hr) Measurable.of_discrete
    (micSMPKernel_completeWeightMatrix_map_mutantCountFin hr)

/-- On the complete graph with loops and uniform selection, `fixationProbFrom` at any configuration
$x$ equals `classicMoranFixationProb` at `mutantCountFin x`. -/
theorem fixationProbFrom_completeWeightMatrix_eq_classicMoranFixationProb {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {r : ℝ} (hr : 0 < r) (x : V → Bool) :
    fixationProbFrom (completeWeightMatrix_mem_rowStochastic V)
      (isProbDist_uniformPolicy V) hr x =
      classicMoranFixationProb (Fintype.card V) hr (mutantCountFin x) := by
  rw [fixationProbFrom_def, fixationProb_def, classicMoranFixationProb_def]
  have hlaw := micSMPLaw_completeWeightMatrix_map_mutantCountFin (V := V) hr (Measure.dirac x)
  rw [Measure.map_dirac' Measurable.of_discrete x] at hlaw; rw [← hlaw]
  have hmeas_proj : Measurable (fun (ω : ℕ → V → Bool) (n : ℕ) ↦ mutantCountFin (ω n)) :=
    measurable_pi_iff.mpr fun n ↦
      (Measurable.of_discrete (f := mutantCountFin)).comp (measurable_pi_apply n)
  have hset :
      {ω : ℕ → Fin (Fintype.card V + 1) | classicMoranFixationTime (Fintype.card V) ω < ⊤} =
        ⋃ n : ℕ, (fun ω : ℕ → Fin (Fintype.card V + 1) ↦ ω n) ⁻¹' {Fin.last (Fintype.card V)} := by
    ext ω; simp only [Set.mem_ofPred_eq, classicMoranFixationTime_def, lt_top_iff_ne_top, Ne,
      hittingAfter_eq_top_iff, zero_le, true_implies, Set.mem_singleton_iff, not_forall, not_not,
      Set.mem_iUnion, Set.mem_preimage]
  have hmeas_set : MeasurableSet {ω : ℕ → Fin (Fintype.card V + 1) |
      classicMoranFixationTime (Fintype.card V) ω < ⊤} := by
    rw [hset]
    exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton _).preimage (measurable_pi_apply n)
  rw [map_measureReal_apply hmeas_proj hmeas_set, hset]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, fixationTime_def, lt_top_iff_ne_top, Ne, hittingAfter_eq_top_iff,
    zero_le, true_implies, Set.mem_singleton_iff, not_forall, not_not, Set.mem_preimage,
    Set.mem_iUnion, mutantCountFin_eq_last_iff]

end CompleteGraph

end Papers.arxiv_2403_12598
