module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Ashkan Safari, Tjark
   Vredeveld, "Smoothed Analysis of the k-Swap Neighborhood for Makespan Scheduling",
   arXiv:2411.17245, https://arxiv.org/abs/2411.17245. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17245/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2411_17245.Potential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothed Analysis of the `k`-Swap Neighborhood

Formalization of Lemma 3.10 (`lem:deltaMinProb2`) and Theorem 3.11 (`thm:expected2Swap`) of
Lars Rohwedder, Ashkan Safari, and Tjark Vredeveld, *"Smoothed Analysis of the k-Swap Neighborhood
for Makespan Scheduling"* (`arXiv:2411.17245`, Section 3).

## Main results

* `measurable_deltaMin`, `measurable_maxKSwapSteps`: Borel measurability of `δ_min` and of the
  worst-case improving `k`-swap iteration count `maxKSwapSteps`.
* `prob_deltaMin_le_ennreal`, `prob_deltaMin_le` (`lem:deltaMinProb2`): for independent job
  processing times with densities bounded by `φ ≥ 0` and any `α ≥ 0` (generalizing `α ∈ (0, k]`),
  `ℙ(δ_min ≤ α) ≤ 2 ^ (k + 1) * n ^ k * α * φ`.
* `expected_maxKSwapSteps_le`, `expected_iterations_le` (`thm:expected2Swap`): for independent job
  processing times with densities on `[0, 1]` bounded by `φ ≥ 0` (in particular `φ ≥ 1`), the
  expected number of `k`-swap iterations is at most
  `3 * 4 ^ (k + 1) * m ^ 2 * n ^ (2 * k + 2) * Real.log m * φ`.
* `smoothed_hypotheses_nonvacuous`: concrete non-degenerate intended-domain witness
  (`n = 3, m = 2, k = 2, φ = 2`) jointly inhabiting all hypotheses of Theorem 3.11 with a
  strictly positive improving `k`-swap trajectory on the support.
-/

public section

namespace Papers.arxiv_2411_17245

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open Cslib.Algorithms.Lean.Scheduling

variable {n m : ℕ}

section Measurability

/-- `subsetLoad p S` is a measurable function of the processing-time vector `p`. -/
theorem measurable_subsetLoad (S : Finset (Fin n)) :
    Measurable fun p : Fin n → ℝ ↦ subsetLoad p S := by
  have hEq : (fun p : Fin n → ℝ ↦ subsetLoad p S) = fun p ↦ ∑ j ∈ S, p j := by
    funext p
    exact subsetLoad_eq_sum p S
  rw [hEq]
  refine Finset.induction_on S ?_ ?_
  · simp [measurable_const]
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    exact (measurable_pi_apply a).add ih

/-- `load p σ i` is a measurable function of `p`. -/
theorem measurable_load (σ : Fin n → Fin m) (i : Fin m) :
    Measurable fun p : Fin n → ℝ ↦ load p σ i := by
  have hEq : (fun p : Fin n → ℝ ↦ load p σ i) = fun p ↦ subsetLoad p (jobSet σ i) := by
    funext p
    exact (subsetLoad_jobSet p σ i).symm
  rw [hEq]
  exact measurable_subsetLoad (jobSet σ i)

/-- `makespan p σ` is a measurable function of `p`. -/
theorem measurable_makespan [NeZero m] (σ : Fin n → Fin m) :
    Measurable fun p : Fin n → ℝ ↦ makespan p σ := by
  refine measurable_of_Iic fun a ↦ ?_
  have hset : (fun p : Fin n → ℝ ↦ makespan p σ) ⁻¹' Set.Iic a =
      ⋂ i : Fin m, {p : Fin n → ℝ | load p σ i ≤ a} := by
    ext p
    simp [Set.mem_preimage, Set.mem_Iic, makespan_le_iff]
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_load σ i) measurable_const

/-- `deltaMin k p` is a measurable function of `p`. -/
theorem measurable_deltaMin (k : ℕ) :
    Measurable fun p : Fin n → ℝ ↦ deltaMin k p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEq : (fun p : Fin 0 → ℝ ↦ deltaMin k p) = fun _ ↦ 0 := by
      funext p
      exact deltaMin_eq_zero_of_zero p (Or.inl rfl)
    rw [hEq]
    exact measurable_const
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hEq : (fun p : Fin n → ℝ ↦ deltaMin 0 p) = fun _ ↦ 0 := by
        funext p
        exact deltaMin_eq_zero_of_zero p (Or.inr rfl)
      rw [hEq]
      exact measurable_const
    · refine measurable_of_Iic fun a ↦ ?_
      have hset : (fun p : Fin n → ℝ ↦ deltaMin k p) ⁻¹' Set.Iic a =
          ⋃ ab ∈ validJobPairs n k,
            {p : Fin n → ℝ | |subsetLoad p ab.1 - subsetLoad p ab.2| ≤ a} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq,
          deltaMin_le_iff p a hn hk, exists_prop]
      rw [hset]
      refine Finset.measurableSet_biUnion (validJobPairs n k) fun ab _ ↦ ?_
      exact measurableSet_le
        (continuous_abs.measurable.comp
          ((measurable_subsetLoad ab.1).sub (measurable_subsetLoad ab.2)))
        measurable_const

/-- The set of processing-time vectors `p` for which `σ → σ'` is an improving `k`-swap step is
Borel measurable. -/
theorem measurableSet_isImprovingKSwapStep [NeZero m] (k : ℕ) (σ σ' : Fin n → Fin m) :
    MeasurableSet {p : Fin n → ℝ | IsImprovingKSwapStep k p σ σ'} := by
  have hset :
      {p : Fin n → ℝ | IsImprovingKSwapStep k p σ σ'} =
        ⋃ i : Fin m, ⋃ i' : Fin m, ⋃ A : Finset (Fin n), ⋃ B : Finset (Fin n),
          ({p : Fin n → ℝ | IsKSwap k σ i i' A B ∧ σ' = swapSchedule σ i i' A B} ∩
            {p : Fin n → ℝ | load p σ i = makespan p σ} ∩
            {p : Fin n → ℝ | 0 < subsetLoad p A - subsetLoad p B} ∩
            {p : Fin n → ℝ | subsetLoad p A - subsetLoad p B < load p σ i - load p σ i'}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, isImprovingKSwapStep_iff]
    constructor
    · rintro ⟨i, i', A, B, himp, hEq⟩
      exact ⟨i, i', A, B, ⟨⟨⟨himp.isKSwap, hEq⟩, himp.isCritical.load_eq⟩,
        himp.sub_pos⟩, himp.sub_lt_load_sub⟩
    · rintro ⟨i, i', A, B, ⟨⟨⟨hk, hEq⟩, hcr⟩, hpos⟩, hlt⟩
      exact ⟨i, i', A, B, ⟨hk, isCritical_iff.mpr hcr, hpos, hlt⟩, hEq⟩
  rw [hset]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun i' ↦
    MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun B ↦ ?_
  refine (((MeasurableSet.const _).inter ?_).inter ?_).inter ?_
  · exact measurableSet_eq_fun (measurable_load σ i) (measurable_makespan σ)
  · exact measurableSet_lt measurable_const
      ((measurable_subsetLoad A).sub (measurable_subsetLoad B))
  · exact measurableSet_lt
      ((measurable_subsetLoad A).sub (measurable_subsetLoad B))
      ((measurable_load σ i).sub (measurable_load σ i'))

/-- The set of processing-time vectors `p` admitting `σ` as an improving `k`-swap sequence is
Borel measurable. -/
theorem measurableSet_isImprovingKSwapSeq [NeZero m] (k T : ℕ)
    (σ : Fin (T + 1) → Fin n → Fin m) :
    MeasurableSet {p : Fin n → ℝ | IsImprovingKSwapSeq k p σ} := by
  have hset :
      {p : Fin n → ℝ | IsImprovingKSwapSeq k p σ} =
        ⋂ t : Fin T, {p : Fin n → ℝ | IsImprovingKSwapStep k p (σ t.castSucc) (σ t.succ)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isImprovingKSwapSeq_iff]
  rw [hset]
  exact MeasurableSet.iInter fun t ↦
    measurableSet_isImprovingKSwapStep k (σ t.castSucc) (σ t.succ)

/-- `maxKSwapSteps k p` is a Borel measurable function of `p`. -/
theorem measurable_maxKSwapSteps [NeZero m] (k : ℕ) :
    Measurable fun p : Fin n → ℝ ↦ maxKSwapSteps (m := m) k p := by
  have hge : ∀ t : ℕ, MeasurableSet {p : Fin n → ℝ | t ≤ maxKSwapSteps (m := m) k p} := by
    intro t
    have hset : {p : Fin n → ℝ | t ≤ maxKSwapSteps (m := m) k p} =
        ⋃ σ : Fin (t + 1) → Fin n → Fin m, {p : Fin n → ℝ | IsImprovingKSwapSeq k p σ} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, le_maxKSwapSteps_iff]
    rw [hset]
    exact MeasurableSet.iUnion fun σ ↦ measurableSet_isImprovingKSwapSeq k t σ
  intro s _
  have hpre :
      (fun p : Fin n → ℝ ↦ maxKSwapSteps (m := m) k p) ⁻¹' s =
        ⋃ t ∈ s, ({p : Fin n → ℝ | t ≤ maxKSwapSteps (m := m) k p} \
          {p : Fin n → ℝ | t + 1 ≤ maxKSwapSteps (m := m) k p}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨maxKSwapSteps (m := m) k p, hp, le_rfl, Nat.not_succ_le_self _⟩
    · rintro ⟨t, ht, h1, h2⟩
      have hEq : maxKSwapSteps (m := m) k p = t := by omega
      rwa [hEq]
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun t _ ↦ (hge t).diff (hge (t + 1))

end Measurability

section AntiConcentration

/-- A measure with density bounded above by `φ ≥ 0` assigns measure at most `2 * α * φ` to any
closed interval `[c - α, c + α]`. -/
private theorem withDensity_Icc_le {g : ℝ → ℝ} {φ c α : ℝ} (hφ : 0 ≤ φ)
    (hg_le : ∀ x, g x ≤ φ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (Set.Icc (c - α) (c + α)) ≤
      ENNReal.ofReal (2 * α * φ) := by
  rw [withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ x in Set.Icc (c - α) (c + α), ENNReal.ofReal (g x) ∂volume
      ≤ ∫⁻ _ in Set.Icc (c - α) (c + α), ENNReal.ofReal φ ∂volume :=
        setLIntegral_mono' measurableSet_Icc fun x _ ↦ ENNReal.ofReal_le_ofReal (hg_le x)
    _ = ENNReal.ofReal φ * volume (Set.Icc (c - α) (c + α)) := setLIntegral_const _ _
    _ = ENNReal.ofReal φ * ENNReal.ofReal (2 * α) := by
        rw [Real.volume_Icc]
        congr 2
        ring
    _ = ENNReal.ofReal (2 * α * φ) := by
        rw [← ENNReal.ofReal_mul hφ, mul_comm]

/-- Deferred-decision bound on a product probability space: for independent coordinates with
densities bounded by `φ ≥ 0`, any nonempty disjoint pair `(A, B)` satisfies
`ℙ(|p(A) - p(B)| ≤ α) ≤ 2 * α * φ`. -/
private theorem pi_abs_subsetLoad_sub_le {f : Fin n → ℝ → ℝ} {φ α : ℝ}
    (hφ : 0 ≤ φ) (hf_le : ∀ j x, f j x ≤ φ)
    [hprob : ∀ j, IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f j x))]
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) (hcard : 1 ≤ A.card + B.card) :
    Measure.pi (fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f j x))
      {q : Fin n → ℝ | |subsetLoad q A - subsetLoad q B| ≤ α} ≤ ENNReal.ofReal (2 * α * φ) := by
  cases n with
  | zero =>
    have hA : A = ∅ := Subsingleton.elim A ∅
    have hB : B = ∅ := Subsingleton.elim B ∅
    subst hA hB
    simp at hcard
  | succ n' =>
    let μ : Fin (n' + 1) → Measure ℝ :=
      fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f j x)
    have hAB_pos : 0 < (A ∪ B).card := by
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    obtain ⟨j₀, hj₀_mem⟩ := Finset.card_pos.mp hAB_pos
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) j₀
    let ν : Measure (Fin n' → ℝ) := Measure.pi fun u ↦ μ (j₀.succAbove u)
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ j₀).prod ν) :=
      measurePreserving_piFinSuccAbove μ j₀
    let S : Set (Fin (n' + 1) → ℝ) :=
      {q : Fin (n' + 1) → ℝ | |subsetLoad q A - subsetLoad q B| ≤ α}
    have hS_meas : MeasurableSet S :=
      measurableSet_le
        (continuous_abs.measurable.comp
          ((measurable_subsetLoad A).sub (measurable_subsetLoad B)))
        measurable_const
    have hS'_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
    have hEq_meas : Measure.pi μ S = ((μ j₀).prod ν) (e.symm ⁻¹' S) := by
      rw [← hmp.map_eq, Measure.map_apply e.measurable hS'_meas]
      congr 1
      ext q
      simp
    rw [hEq_meas, Measure.prod_apply_symm hS'_meas]
    have hfiber : ∀ y : Fin n' → ℝ,
        μ j₀ ((fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S)) ≤ ENNReal.ofReal (2 * α * φ) := by
      intro y
      let p₀ : Fin (n' + 1) → ℝ := e.symm (0, y)
      have hcoord : ∀ (x : ℝ) (j : Fin (n' + 1)),
          e.symm (x, y) j = if j = j₀ then x else p₀ j := by
        intro x j
        have hx : e.symm (x, y) j₀ = x := congrArg Prod.fst (e.apply_symm_apply (x, y))
        have hy := congrArg Prod.snd (e.apply_symm_apply (x, y))
        have hy0 := congrArg Prod.snd (e.apply_symm_apply (0, y))
        by_cases hj : j = j₀
        · subst hj
          simp [hx]
        · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hj
          have h1 : e.symm (x, y) (j₀.succAbove u) = y u := congrFun hy u
          have h2 : p₀ (j₀.succAbove u) = y u := congrFun hy0 u
          simp [hj, h1, h2]
      have hsum_split : ∀ (T : Finset (Fin (n' + 1))) (x : ℝ),
          subsetLoad (e.symm (x, y)) T =
            (if j₀ ∈ T then x else 0) + subsetLoad p₀ (T.erase j₀) := by
        intro T x
        rw [subsetLoad_eq_sum, subsetLoad_eq_sum]
        by_cases hjT : j₀ ∈ T
        · rw [← Finset.add_sum_erase T _ hjT]
          simp only [hjT, ↓reduceIte]
          congr 1
          · simp [hcoord x j₀]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjne : j ≠ j₀ := (mem_erase.mp hj).1
            simp [hcoord x j, hjne]
        · simp only [hjT, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hjT]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ j₀ := fun hEq ↦ hjT (hEq ▸ hj)
          simp [hcoord x j, hjne]
      let R : ℝ := subsetLoad p₀ (A.erase j₀) - subsetLoad p₀ (B.erase j₀)
      by_cases hjA : j₀ ∈ A
      · have hjB : j₀ ∉ B := Finset.disjoint_left.mp hdisj hjA
        have hfib_eq :
            (fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S) = Set.Icc (-R - α) (-R + α) := by
          ext x
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc,
            hsum_split A x, hsum_split B x, hjA, hjB, ↓reduceIte, zero_add]
          rw [abs_le]
          constructor <;> intro hx <;> constructor <;> linarith
        rw [hfib_eq]
        exact withDensity_Icc_le hφ (hf_le j₀)
      · have hjB : j₀ ∈ B := by
          rcases mem_union.mp hj₀_mem with h1 | h2
          · exact absurd h1 hjA
          · exact h2
        have hfib_eq :
            (fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S) = Set.Icc (R - α) (R + α) := by
          ext x
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc,
            hsum_split A x, hsum_split B x, hjA, hjB, ↓reduceIte, zero_add]
          rw [abs_le]
          constructor <;> intro hx <;> constructor <;> linarith
        rw [hfib_eq]
        exact withDensity_Icc_le hφ (hf_le j₀)
    calc ∫⁻ y, μ j₀ ((fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' S)) ∂ν
        ≤ ∫⁻ _y, ENNReal.ofReal (2 * α * φ) ∂ν := lintegral_mono hfiber
      _ = ENNReal.ofReal (2 * α * φ) * ν Set.univ := lintegral_const _
      _ = ENNReal.ofReal (2 * α * φ) := by simp [measure_univ]

/-- **Lemma 3.10 (`lem:deltaMinProb2`, `main.tex:1274–1277`, `ℝ≥0∞` form)**: For independent
processing times `p_1, …, p_n` drawn from densities `f_1, …, f_n` upper-bounded by `φ ≥ 0`,
and any `α : ℝ` (generalizing `α ∈ (0, k]`), we have
`ℙ(δ_min ≤ α) ≤ ENNReal.ofReal (2 ^ (k + 1) * n ^ k * α * φ)`. -/
theorem prob_deltaMin_le_ennreal {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {k : ℕ} {φ : ℝ} (α : ℝ) {f : Fin n → ℝ → ℝ} {p : Fin n → Ω → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hφ : 0 ≤ φ)
    (hf_le : ∀ j x, f j x ≤ φ)
    (hp_meas : ∀ j, Measurable (p j))
    (hp_indep : iIndepFun p ℙ)
    (hp_law : ∀ j, ℙ.map (p j) = volume.withDensity fun x ↦ ENNReal.ofReal (f j x)) :
    ℙ {ω | deltaMin k (fun j ↦ p j ω) ≤ α} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * α * φ) := by
  let P : Ω → Fin n → ℝ := fun ω j ↦ p j ω
  have hP_meas : Measurable P := Measurable.of_eval hp_meas
  have hmap : ℙ.map P = Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f j x) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hp_meas j).aemeasurable)).mp hp_indep
    simpa [P, hp_law] using h1
  have hprob_fac :
      ∀ j, IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f j x)) := by
    intro j
    refine ⟨?_⟩
    rw [← hp_law j, Measure.map_apply (hp_meas j) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hset_eq :
      {ω | deltaMin k (fun j ↦ p j ω) ≤ α} =
        P ⁻¹' {q : Fin n → ℝ | deltaMin k q ≤ α} := rfl
  have hdelta_meas : MeasurableSet {q : Fin n → ℝ | deltaMin k q ≤ α} :=
    measurableSet_le (measurable_deltaMin k) measurable_const
  rw [hset_eq, ← Measure.map_apply hP_meas hdelta_meas, hmap]
  have hunion :
      {q : Fin n → ℝ | deltaMin k q ≤ α} =
        ⋃ ab ∈ validJobPairs n k,
          {q : Fin n → ℝ | |subsetLoad q ab.1 - subsetLoad q ab.2| ≤ α} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, deltaMin_le_iff q α hn hk, exists_prop]
  rw [hunion]
  let μpi := Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f j x)
  calc μpi (⋃ ab ∈ validJobPairs n k,
          {q : Fin n → ℝ | |subsetLoad q ab.1 - subsetLoad q ab.2| ≤ α})
      ≤ ∑ ab ∈ validJobPairs n k,
          μpi {q : Fin n → ℝ | |subsetLoad q ab.1 - subsetLoad q ab.2| ≤ α} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ validJobPairs n k, ENNReal.ofReal (2 * α * φ) := by
        refine Finset.sum_le_sum fun ab hab ↦ ?_
        have hmem := mem_validJobPairs.mp hab
        exact pi_abs_subsetLoad_sub_le hφ hf_le hmem.1 hmem.2.1
    _ = ((validJobPairs n k).card : ℝ≥0∞) * ENNReal.ofReal (2 * α * φ) := by simp
    _ ≤ (((2 * n) ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * α * φ) := by
        gcongr
        exact_mod_cast card_validJobPairs_le n k
    _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * α * φ) := by
        have hcast : (((2 * n) ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((2 * n) ^ k : ℕ) : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
        rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [mul_pow, pow_succ]
        ring

/-- **Lemma 3.10 (`lem:deltaMinProb2`, `main.tex:1274–1277`, real-valued form)**: For independent
processing times `p_1, …, p_n` drawn from densities `f_1, …, f_n` upper-bounded by `φ ≥ 0`,
and any `α ≥ 0` (generalizing `α ∈ (0, k]`), we have
`ℙ.real {ω | δ_min ≤ α} ≤ 2 ^ (k + 1) * n ^ k * α * φ`. -/
theorem prob_deltaMin_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {k : ℕ} {φ α : ℝ} {f : Fin n → ℝ → ℝ} {p : Fin n → Ω → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hφ : 0 ≤ φ) (hα : 0 ≤ α)
    (hf_le : ∀ j x, f j x ≤ φ)
    (hp_meas : ∀ j, Measurable (p j))
    (hp_indep : iIndepFun p ℙ)
    (hp_law : ∀ j, ℙ.map (p j) = volume.withDensity fun x ↦ ENNReal.ofReal (f j x)) :
    ℙ.real {ω | deltaMin k (fun j ↦ p j ω) ≤ α} ≤
      (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * α * φ := by
  have hle := prob_deltaMin_le_ennreal α hn hk hφ hf_le hp_meas hp_indep hp_law
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * α * φ) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

end AntiConcentration

section ExpectedIterations

/-- Finite linearity of Bochner integral over a finset of integrable real-valued functions. -/
private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) ℙ) :
    ∫ ω, ∑ i ∈ s, g i ω ∂ℙ = ∑ i ∈ s, ∫ ω, g i ω ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : Integrable (g a) ℙ := hg a (mem_insert_self a s)
    have hgs : ∀ i ∈ s, Integrable (g i) ℙ := fun i hi ↦ hg i (mem_insert_of_mem hi)
    have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (g i) ℙ) →
        Integrable (fun ω ↦ ∑ i ∈ t, g i ω) ℙ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert b t' hb ih' =>
        intro ht'
        simp only [Finset.sum_insert hb]
        exact (ht' b (mem_insert_self b t')).add (ih' fun i hi ↦ ht' i (mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [integral_add hga (hsum_int s hgs), ih hgs]

/-- Tail-sum identity for a bounded measurable `ℕ`-valued random variable: if `T ω ≤ N`
pointwise, then `∫ ω, (T ω : ℝ) ∂ℙ = ∑ t ∈ Icc 1 N, ℙ.real {ω | t ≤ T ω}`. -/
theorem integral_natCast_eq_sum_measure_ge {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {T : Ω → ℕ} {N : ℕ} (hT_meas : Measurable T) (hT_le : ∀ ω, T ω ≤ N) :
    ∫ ω, (T ω : ℝ) ∂ℙ = ∑ t ∈ Finset.Icc 1 N, ℙ.real {ω | t ≤ T ω} := by
  have hpt : ∀ ω : Ω,
      (T ω : ℝ) = ∑ t ∈ Finset.Icc 1 N, Set.indicator {ω' | t ≤ T ω'} (1 : Ω → ℝ) ω := by
    intro ω
    have hfilter : (Finset.Icc 1 N).filter (fun t ↦ t ≤ T ω) = Finset.Icc 1 (T ω) := by
      ext t
      simp only [mem_filter, mem_Icc]
      have := hT_le ω
      omega
    have hsum :
        ∑ t ∈ Finset.Icc 1 N, Set.indicator {ω' | t ≤ T ω'} (1 : Ω → ℝ) ω =
          ∑ t ∈ (Finset.Icc 1 N).filter (fun t ↦ t ≤ T ω), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t ≤ T ω <;> simp [Set.indicator, ht]
    rw [hsum, hfilter, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  have hint : ∀ t ∈ Finset.Icc 1 N,
      Integrable (Set.indicator {ω' | t ≤ T ω'} (1 : Ω → ℝ)) ℙ := by
    intro t _
    have hm : MeasurableSet {ω' | t ≤ T ω'} := measurableSet_le measurable_const hT_meas
    exact (integrable_const (1 : ℝ)).indicator hm
  calc ∫ ω, (T ω : ℝ) ∂ℙ
      = ∫ ω, ∑ t ∈ Finset.Icc 1 N, Set.indicator {ω' | t ≤ T ω'} (1 : Ω → ℝ) ω ∂ℙ := by
        congr 1; funext ω; exact hpt ω
    _ = ∑ t ∈ Finset.Icc 1 N, ∫ ω, Set.indicator {ω' | t ≤ T ω'} (1 : Ω → ℝ) ω ∂ℙ :=
        integral_finset_sum_real _ _ hint
    _ = ∑ t ∈ Finset.Icc 1 N, ℙ.real {ω | t ≤ T ω} := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hm : MeasurableSet {ω' | t ≤ T ω'} := measurableSet_le measurable_const hT_meas
        exact integral_indicator_one hm

/-- Harmonic sum bound: for `2 ≤ m` and `1 ≤ n`, `∑ t ∈ Icc 1 (m ^ n), t⁻¹ ≤ 3 * n * log m`. -/
private theorem sum_inv_Icc_pow_le {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∑ t ∈ Finset.Icc 1 (m ^ n), ((t : ℝ))⁻¹ ≤ 3 * (n : ℝ) * Real.log (m : ℝ) := by
  have hharm_eq : ∑ t ∈ Finset.Icc 1 (m ^ n), ((t : ℝ))⁻¹ = (harmonic (m ^ n) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm_eq]
  have h1 : (harmonic (m ^ n) : ℝ) ≤ 1 + Real.log ((m ^ n : ℕ) : ℝ) :=
    harmonic_le_one_add_log (m ^ n)
  have hlog_pow : Real.log ((m ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (m : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) := by
    refine Real.log_le_log (by norm_num) ?_
    exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogm_half : (1 : ℝ) / 2 ≤ Real.log (m : ℝ) := hlog2.trans hlogm
  have hone_le : (1 : ℝ) ≤ 2 * (n : ℝ) * Real.log (m : ℝ) := by nlinarith
  linarith [h1, hlog_pow]

/-- When `n = 0`, `k = 0`, or `m = 1`, no improving `k`-swap exists and `maxKSwapSteps = 0`. -/
private theorem maxKSwapSteps_eq_zero_of_degenerate [NeZero m] {k : ℕ} (p : Fin n → ℝ)
    (hdeg : n = 0 ∨ k = 0 ∨ m = 1) : maxKSwapSteps (m := m) k p = 0 := by
  by_contra hne
  have hpos : 1 ≤ maxKSwapSteps (m := m) k p := Nat.pos_of_ne_zero hne
  obtain ⟨σ, hseq⟩ := (le_maxKSwapSteps_iff k p 1).mp hpos
  obtain ⟨i, i', A, B, himp, _⟩ := isImprovingKSwapStep_iff.mp (hseq.step ⟨0, by omega⟩)
  rcases hdeg with rfl | rfl | rfl
  · have hA : A = ∅ := Subsingleton.elim A ∅
    have h1 := himp.isKSwap.one_le_card_fst
    rw [hA] at h1
    simp at h1
  · have h1 := himp.isKSwap.one_le_card_fst
    have h2 := himp.isKSwap.card_add_le
    omega
  · exact himp.isKSwap.ne (Subsingleton.elim i i')

/-- **Theorem 3.11 (`thm:expected2Swap`, `main.tex:1307–1313`)**: Let `f_1, …, f_n` be density
functions supported on `[0, 1]` and bounded above by `φ ≥ 0` (in particular `φ ≥ 1`), and let
`p_1, …, p_n` be independent job processing times distributed according to `f_1, …, f_n`.
Then the expected worst-case number of `k`-swap iterations satisfies
`𝔼[maxKSwapSteps k p] ≤ 3 * 4 ^ (k + 1) * m ^ 2 * n ^ (2 * k + 2) * log m * φ`,
establishing the paper's `O(m ^ 2 * n ^ (2 * k + 2) * log m * φ)` bound for constant `k`. -/
theorem expected_maxKSwapSteps_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [NeZero m] {k : ℕ} {φ : ℝ} {f : Fin n → ℝ → ℝ} {p : Fin n → Ω → ℝ}
    (hφ : 0 ≤ φ)
    (hf_le : ∀ j x, f j x ≤ φ)
    (hf_supp : ∀ j x, x ∉ Set.Icc (0 : ℝ) 1 → f j x = 0)
    (hp_meas : ∀ j, Measurable (p j))
    (hp_indep : iIndepFun p ℙ)
    (hp_law : ∀ j, ℙ.map (p j) = volume.withDensity fun x ↦ ENNReal.ofReal (f j x)) :
    ∫ ω, (maxKSwapSteps (m := m) k (fun j ↦ p j ω) : ℝ) ∂ℙ ≤
      3 * (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 2) * Real.log (m : ℝ) * φ := by
  have hm_pos : 1 ≤ m := NeZero.pos m
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_pos)
  by_cases hdeg : n = 0 ∨ k = 0 ∨ m = 1
  · have hzero : ∀ ω, (maxKSwapSteps (m := m) k (fun j ↦ p j ω) : ℝ) = 0 := by
      intro ω
      rw [maxKSwapSteps_eq_zero_of_degenerate _ hdeg]
      simp
    simp only [hzero, integral_zero]
    positivity
  · push Not at hdeg
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hdeg.1
    have hk : 1 ≤ k := Nat.pos_of_ne_zero hdeg.2.1
    have hm2 : 2 ≤ m := by omega
    let T : Ω → ℕ := fun ω ↦ maxKSwapSteps (m := m) k (fun j ↦ p j ω)
    have hP_meas : Measurable (fun ω (j : Fin n) ↦ p j ω) := Measurable.of_eval hp_meas
    have hT_meas : Measurable T := (measurable_maxKSwapSteps (m := m) k).comp hP_meas
    have hT_le : ∀ ω, T ω ≤ m ^ n := fun ω ↦ le_of_lt (maxKSwapSteps_lt_pow k _)
    have hae_Icc_each : ∀ j : Fin n, ∀ᵐ ω ∂ℙ, p j ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      rw [ae_iff]
      have hmeas_compl : MeasurableSet (Set.Icc (0 : ℝ) 1)ᶜ := measurableSet_Icc.compl
      have hpre : {ω | p j ω ∉ Set.Icc (0 : ℝ) 1} = p j ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
      rw [hpre, ← Measure.map_apply (hp_meas j) hmeas_compl, hp_law j,
        withDensity_apply _ hmeas_compl]
      have hzero_on : ∀ x ∈ (Set.Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal (f j x) = 0 := by
        intro x hx
        rw [hf_supp j x hx, ENNReal.ofReal_zero]
      exact setLIntegral_eq_zero hmeas_compl hzero_on
    have hae_Icc : ∀ᵐ ω ∂ℙ, ∀ j : Fin n, p j ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr hae_Icc_each
    have htail_bound : ∀ t ∈ Finset.Icc 1 (m ^ n),
        ℙ.real {ω | t ≤ T ω} ≤
          (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 1) * φ * ((t : ℝ))⁻¹ := by
      intro t ht
      have ht_pos_nat : 1 ≤ t := (mem_Icc.mp ht).1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos_nat
      let α : ℝ := (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) / (t : ℝ)
      have hα_nonneg : 0 ≤ α := by positivity
      have hsub_ae : {ω | t ≤ T ω} ≤ᵐ[ℙ] {ω | deltaMin k (fun j ↦ p j ω) ≤ α} := by
        filter_upwards [hae_Icc] with ω hω htT
        rcases eq_or_lt_of_le (deltaMin_nonneg k (fun j ↦ p j ω)) with hδ0 | hδpos
        · rw [← hδ0]
          exact hα_nonneg
        · have hmax := maxKSwapSteps_le_div_deltaMin (m := m) hn hk
            (fun j ↦ (hω j).1) (fun j ↦ (hω j).2) hδpos
          have ht_le_real : (t : ℝ) ≤ (T ω : ℝ) := by exact_mod_cast htT
          have h1 : (t : ℝ) ≤
              (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) /
                deltaMin k (fun j ↦ p j ω) :=
            ht_le_real.trans hmax
          have h2 : (t : ℝ) * deltaMin k (fun j ↦ p j ω) ≤
              (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) :=
            (le_div_iff₀ hδpos).mp h1
          exact (le_div_iff₀ ht_pos).mpr (by linarith)
      have hmeas_le :
          ℙ.real {ω | t ≤ T ω} ≤ ℙ.real {ω | deltaMin k (fun j ↦ p j ω) ≤ α} :=
        ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono_ae hsub_ae)
      have hprob_le :=
        prob_deltaMin_le hn hk hφ hα_nonneg hf_le hp_meas hp_indep hp_law
      calc ℙ.real {ω | t ≤ T ω}
          ≤ ℙ.real {ω | deltaMin k (fun j ↦ p j ω) ≤ α} := hmeas_le
        _ ≤ (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * α * φ := hprob_le
        _ = (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 1) * φ * ((t : ℝ))⁻¹ := by
            dsimp only [α]
            have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
              rw [← mul_pow]; norm_num
            have hnpow : (n : ℝ) ^ (2 * k + 1) = (n : ℝ) ^ k * (n : ℝ) ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [h4, hnpow, div_eq_mul_inv]
            ring
    calc ∫ ω, (T ω : ℝ) ∂ℙ
        = ∑ t ∈ Finset.Icc 1 (m ^ n), ℙ.real {ω | t ≤ T ω} :=
          integral_natCast_eq_sum_measure_ge hT_meas hT_le
      _ ≤ ∑ t ∈ Finset.Icc 1 (m ^ n),
            (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 1) * φ * ((t : ℝ))⁻¹ :=
          Finset.sum_le_sum htail_bound
      _ = (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 1) * φ *
            ∑ t ∈ Finset.Icc 1 (m ^ n), ((t : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 1) * φ *
            (3 * (n : ℝ) * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_pow_le hm2 hn) (by positivity)
      _ = 3 * (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 2) * Real.log (m : ℝ) * φ := by
          have hnpow : (n : ℝ) ^ (2 * k + 2) = (n : ℝ) ^ (2 * k + 1) * (n : ℝ) := by
            rw [← pow_succ]
          rw [hnpow]
          ring

/-- **Theorem 3.11 (`thm:expected2Swap`, arbitrary improving pivot rule)**: Any measurable
iteration-count random variable `T : Ω → ℕ` witnessed a.s. by an improving `k`-swap sequence
satisfies the same smoothed expectation upper bound. -/
theorem expected_iterations_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [NeZero m] {k : ℕ} {φ : ℝ} {f : Fin n → ℝ → ℝ} {p : Fin n → Ω → ℝ}
    {T : Ω → ℕ}
    (hφ : 0 ≤ φ)
    (hf_le : ∀ j x, f j x ≤ φ)
    (hf_supp : ∀ j x, x ∉ Set.Icc (0 : ℝ) 1 → f j x = 0)
    (hp_meas : ∀ j, Measurable (p j))
    (hp_indep : iIndepFun p ℙ)
    (hp_law : ∀ j, ℙ.map (p j) = volume.withDensity fun x ↦ ENNReal.ofReal (f j x))
    (hT_meas : Measurable T)
    (hT_seq : ∀ᵐ ω ∂ℙ, ∃ σ : Fin (T ω + 1) → Fin n → Fin m,
      IsImprovingKSwapSeq k (fun j ↦ p j ω) σ) :
    ∫ ω, (T ω : ℝ) ∂ℙ ≤
      3 * (4 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * k + 2) * Real.log (m : ℝ) * φ := by
  have hP_meas : Measurable (fun ω (j : Fin n) ↦ p j ω) := Measurable.of_eval hp_meas
  have hmax_meas : Measurable (fun ω ↦ maxKSwapSteps (m := m) k (fun j ↦ p j ω)) :=
    (measurable_maxKSwapSteps (m := m) k).comp hP_meas
  have hT_le_max : (fun ω ↦ (T ω : ℝ)) ≤ᵐ[ℙ]
      fun ω ↦ (maxKSwapSteps (m := m) k (fun j ↦ p j ω) : ℝ) := by
    filter_upwards [hT_seq] with ω ⟨σ, hseq⟩
    exact_mod_cast le_maxKSwapSteps hseq
  have hnat_meas : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_from_top
  have hmax_int : Integrable (fun ω ↦ (maxKSwapSteps (m := m) k (fun j ↦ p j ω) : ℝ)) ℙ := by
    refine Integrable.of_bound (hnat_meas.comp hmax_meas).aestronglyMeasurable
      ((m ^ n : ℕ) : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast le_of_lt (maxKSwapSteps_lt_pow (m := m) k _)
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ)) ℙ := by
    refine Integrable.mono' hmax_int (hnat_meas.comp hT_meas).aestronglyMeasurable ?_
    filter_upwards [hT_le_max] with ω hω
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (integral_mono_ae hT_int hmax_int hT_le_max).trans
    (expected_maxKSwapSteps_le hφ hf_le hf_supp hp_meas hp_indep hp_law)

/-- Joint non-vacuity witness for Theorem 3.11 (`thm:expected2Swap`) and Lemma 3.10:
for `n = 3` jobs, `m = 2` machines, `k = 2`, and `φ = 2`, the independent non-uniform densities
`f_j = 2 · 1_{[0, 1/2]}` on `Ω = Fin 3 → ℝ` jointly satisfy all probability-space, independence,
density-bound, and `[0, 1]`-support hypotheses, and admit a concrete point `q ∈ [0, 1/2]^3` with
at least one genuine improving `2`-swap step (`1 ≤ maxKSwapSteps 2 q`). -/
theorem smoothed_hypotheses_nonvacuous :
    ∃ (ℙ : Measure (Fin 3 → ℝ)) (f : Fin 3 → ℝ → ℝ) (p : Fin 3 → (Fin 3 → ℝ) → ℝ),
      IsProbabilityMeasure ℙ ∧
      (∀ j x, f j x ≤ (2 : ℝ)) ∧
      (∀ j x, x ∉ Set.Icc (0 : ℝ) 1 → f j x = 0) ∧
      (∀ j, Measurable (p j)) ∧
      iIndepFun p ℙ ∧
      (∀ j, ℙ.map (p j) = volume.withDensity fun x ↦ ENNReal.ofReal (f j x)) ∧
      ∃ q : Fin 3 → ℝ, (∀ j, q j ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
        1 ≤ maxKSwapSteps (m := 2) 2 q := by
  classical
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) (1 / 2) then 2 else 0
  let f : Fin 3 → ℝ → ℝ := fun _ ↦ g
  let μ₀ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hEq : (fun x ↦ ENNReal.ofReal (g x)) =
        Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ ENNReal.ofReal 2) := by
      funext x
      rw [Set.indicator_apply]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
      · simp only [g, hx, ↓reduceIte]
      · simp only [g, hx, ↓reduceIte, ENNReal.ofReal_zero]
    rw [hEq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  let ℙ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ₀
  let p : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω j
  have hp_meas : ∀ j, Measurable (p j) := fun j ↦ measurable_pi_apply j
  have hℙ_prob : IsProbabilityMeasure ℙ := inferInstance
  have hp_indep : iIndepFun p ℙ := by
    simpa [p, ℙ] using iIndepFun_pi (μ := fun _ : Fin 3 ↦ μ₀) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)
  have hp_law : ∀ j, ℙ.map (p j) = μ₀ :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ μ₀) j).map_eq
  refine ⟨ℙ, f, p, hℙ_prob, ?_, ?_, hp_meas, hp_indep, hp_law, ?_⟩
  · intro _ x
    dsimp [f, g]
    split_ifs <;> norm_num
  · intro _ x hx
    dsimp [f, g]
    have hx' : x ∉ Set.Icc (0 : ℝ) (1 / 2) := fun hx2 ↦ hx ⟨hx2.1, hx2.2.trans (by norm_num)⟩
    simp only [hx', ↓reduceIte]
  · let q : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 4]
    refine ⟨q, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [q] <;> norm_num
    · rw [le_maxKSwapSteps_iff]
      let σ₀ : Fin 3 → Fin 2 := fun _ ↦ 0
      let σ₁ : Fin 3 → Fin 2 := swapSchedule σ₀ 0 1 {0} ∅
      refine ⟨![σ₀, σ₁], ?_⟩
      rw [isImprovingKSwapSeq_iff]
      intro t
      have ht0 : t = 0 := Subsingleton.elim t 0
      subst ht0
      change IsImprovingKSwapStep 2 q σ₀ σ₁
      rw [isImprovingKSwapStep_iff]
      refine ⟨0, 1, {0}, ∅, ?_, rfl⟩
      have hload0 : load q σ₀ 0 = 3 / 4 := by
        rw [load_def, Finset.sum_filter, Fin.sum_univ_three]
        simp [q, σ₀]
        norm_num
      have hload1 : load q σ₀ 1 = 0 := by
        rw [load_def, Finset.sum_filter, Fin.sum_univ_three]
        simp [q, σ₀]
      have hms : makespan q σ₀ = 3 / 4 := by
        apply le_antisymm
        · rw [makespan_le_iff]
          intro r
          fin_cases r
          · change load q σ₀ 0 ≤ 3 / 4; linarith
          · change load q σ₀ 1 ≤ 3 / 4; linarith
        · exact hload0 ▸ load_le_makespan q σ₀ 0
      refine ⟨⟨by decide, ?_, Finset.empty_subset _, by simp, by simp⟩, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := Finset.mem_singleton.mp hj
        subst hj0
        simp [mem_jobSet, σ₀]
      · rw [isCritical_iff, hload0, hms]
      · simp only [subsetLoad_singleton, subsetLoad_empty, sub_zero]
        norm_num [q]
      · simp only [subsetLoad_singleton, subsetLoad_empty, sub_zero]
        have hq0 : q 0 = 1 / 4 := by norm_num [q]
        linarith

end ExpectedIterations

end Papers.arxiv_2411_17245
