module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_02493.IndicatorProcess
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Variable-Structure Event Partitions and Inhomogeneous Poisson Realizations

Formalizes Subsection 4.5 and the concluding independent-indicator realization theorem of Valery
Doobko and Elena Karachanskaya, *Indicator Random Processes and its Application for Modeling Open
Stochastic Systems* (`arXiv:2402.02493v1`).

## Main declarations

- **Incompatible event partitions from independent events**:
  `Papers.arxiv_2402_02493.incompatibleEvents`,
  `Papers.arxiv_2402_02493.pairwise_disjoint_incompatibleEvents`,
  `Papers.arxiv_2402_02493.iUnion_incompatibleEvents`,
  `Papers.arxiv_2402_02493.indicator_incompatibleEvents_eq_incompatibleGroup`,
  `Papers.arxiv_2402_02493.measureReal_incompatibleEvents_last`,
  `Papers.arxiv_2402_02493.forwardPartitionProbs`, `Papers.arxiv_2402_02493.inverseIndepProbs`,
  `Papers.arxiv_2402_02493.measureReal_incompatibleEvents_castSucc_of_iIndepSet`,
  `Papers.arxiv_2402_02493.one_sub_sum_Iio_measureReal_incompatibleEvents_of_iIndepSet`,
  `Papers.arxiv_2402_02493.erratum4_lemma2_not_injective_at_prob_one`,
  `Papers.arxiv_2402_02493.indepToPartitionProbsEquiv`,
  `Papers.arxiv_2402_02493.openIndepToPartitionProbsEquiv`,
  `Papers.arxiv_2402_02493.exists_iIndepSet_incompatibleEvents_prob_eq`,
  `Papers.arxiv_2402_02493.exists_iIndepSet_incompatibleEvents_of_completeGroup`.
- **Inhomogeneous Poisson odd-parity realization and cumulative intensity inversion**:
  `Papers.arxiv_2402_02493.cumulativeIntensity`,
  `Papers.arxiv_2402_02493.inhomogeneousPoissonIntensity`,
  `Papers.arxiv_2402_02493.isLocallyFiniteMeasure_inhomogeneousPoissonIntensity`,
  `Papers.arxiv_2402_02493.IsInhomogeneousPoissonProcess`, `Papers.arxiv_2402_02493.oddParityEvent`,
  `Papers.arxiv_2402_02493.prob_compl_oddParityEvent_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.prob_oddParityEvent_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.poissonCumulativeIntensity`,
  `Papers.arxiv_2402_02493.one_sub_sum_Iio_eq_sum_Ici`,
  `Papers.arxiv_2402_02493.one_sub_sum_Iic_sub_eq_sum_Ioi_sub`,
  `Papers.arxiv_2402_02493.poissonCumulativeIntensity_nonneg`,
  `Papers.arxiv_2402_02493.erratum5_non_strict_denominator_no_poisson_intensity`,
  `Papers.arxiv_2402_02493.exists_poissonCumulativeIntensity_iff`,
  `Papers.arxiv_2402_02493.existsUnique_poissonCumulativeIntensity`,
  `Papers.arxiv_2402_02493.lt_sum_Ioi_of_monotone_of_lt_last`,
  `Papers.arxiv_2402_02493.existsUnique_poissonCumulativeIntensity_of_monotone`,
  `Papers.arxiv_2402_02493.exists_inhomogeneousPoissonProcess_family`,
  `Papers.arxiv_2402_02493.concreteVariableStructureProbs`,
  `Papers.arxiv_2402_02493.concreteVariableStructureRates`,
  `Papers.arxiv_2402_02493.concrete_variable_structure_poisson_realization`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`):
  - Subsection 4.5, lines 781–829 (unlabelled Lemma 2):
    `Papers.arxiv_2402_02493.incompatibleEvents`, `Papers.arxiv_2402_02493.forwardPartitionProbs`,
    `Papers.arxiv_2402_02493.inverseIndepProbs`,
    `Papers.arxiv_2402_02493.measureReal_incompatibleEvents_castSucc_of_iIndepSet`,
    `Papers.arxiv_2402_02493.indepToPartitionProbsEquiv`,
    `Papers.arxiv_2402_02493.openIndepToPartitionProbsEquiv`.
  - Eq. (30), lines 831–856:
    `Papers.arxiv_2402_02493.cumulativeIntensity`,
    `IsInhomogeneousPoissonProcess`, `oddParityEvent`,
    `Papers.arxiv_2402_02493.prob_compl_oddParityEvent_of_hasLaw_poissonMeasure`,
    `Papers.arxiv_2402_02493.prob_oddParityEvent_of_hasLaw_poissonMeasure`.
  - Eqs. (31)–(32), lines 859–907:
    `Papers.arxiv_2402_02493.poissonCumulativeIntensity`,
    `Papers.arxiv_2402_02493.one_sub_sum_Iio_eq_sum_Ici`,
    `Papers.arxiv_2402_02493.one_sub_sum_Iic_sub_eq_sum_Ioi_sub`,
    `Papers.arxiv_2402_02493.poissonCumulativeIntensity_nonneg`,
    `Papers.arxiv_2402_02493.exists_poissonCumulativeIntensity_iff`,
    `Papers.arxiv_2402_02493.lt_sum_Ioi_of_monotone_of_lt_last`.
  - Conclusion, lines 914–915:
    `Papers.arxiv_2402_02493.exists_iIndepSet_incompatibleEvents_prob_eq`,
    `Papers.arxiv_2402_02493.exists_iIndepSet_incompatibleEvents_of_completeGroup`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Nat

namespace Papers.arxiv_2402_02493

/-! ### Incompatible event partitions from independent events -/

section IncompatibleEvents

variable {m : ℕ} {Ω : Type*}

/-- Canonical complete group of `m + 1` pairwise disjoint events constructed from `m` events
`A₀, …, A_{m-1}`: for `k < m`, the `k`-th event is `A k ∩ ⋂_{j < k} (A j)ᶜ`, and the final fallback
event at `Fin.last m` is `⋂_{j < m} (A j)ᶜ`. -/
def incompatibleEvents (A : Fin m → Set Ω) (i : Fin (m + 1)) : Set Ω :=
  Fin.lastCases (⋂ j : Fin m, (A j)ᶜ) (fun k ↦ A k ∩ ⋂ j ∈ Finset.Iio k, (A j)ᶜ) i

/-- Unfolding equation for `incompatibleEvents`. -/
theorem incompatibleEvents_def (A : Fin m → Set Ω) : incompatibleEvents A = fun i ↦
    Fin.lastCases (⋂ j : Fin m, (A j)ᶜ) (fun k ↦ A k ∩ ⋂ j ∈ Finset.Iio k, (A j)ᶜ) i := rfl

@[simp, grind =] theorem incompatibleEvents_castSucc (A : Fin m → Set Ω) (k : Fin m) :
    incompatibleEvents A k.castSucc = A k ∩ ⋂ j ∈ Finset.Iio k, (A j)ᶜ := by
  simp [incompatibleEvents]

@[simp, grind =] theorem incompatibleEvents_last (A : Fin m → Set Ω) :
    incompatibleEvents A (Fin.last m) = ⋂ j : Fin m, (A j)ᶜ := by simp [incompatibleEvents]

/-- The initial event `incompatibleEvents A 0` coincides with `A 0`. -/
theorem incompatibleEvents_zero {r : ℕ} (A : Fin (r + 1) → Set Ω) :
    incompatibleEvents A 0 = A 0 := by
  rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc from rfl, incompatibleEvents_castSucc,
    show Finset.Iio (0 : Fin (r + 1)) = ∅ by ext x; simp]; simp

/-- Each event in `incompatibleEvents A` is measurable whenever every `A j` is measurable. -/
theorem measurableSet_incompatibleEvents [MeasurableSpace Ω] {A : Fin m → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) (i : Fin (m + 1)) : MeasurableSet (incompatibleEvents A i) :=
  Fin.lastCases (by rw [incompatibleEvents_last]; exact MeasurableSet.iInter fun j ↦ (hA j).compl)
    (fun k ↦ by rw [incompatibleEvents_castSucc]
                exact (hA k).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hA j).compl)) i

private lemma indicator_compl_one (S : Set Ω) (ω : Ω) :
    Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω = 1 - S.indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hω : ω ∈ S <;> simp [hω]

private lemma indicator_inter_one (S T : Set Ω) (ω : Ω) :
    (S ∩ T).indicator (fun _ ↦ (1 : ℝ)) ω =
      S.indicator (fun _ ↦ (1 : ℝ)) ω * T.indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hS : ω ∈ S <;> by_cases hT : ω ∈ T <;> simp [hS, hT]

private lemma indicator_biInter_compl_one (A : Fin m → Set Ω) (s : Finset (Fin m)) (ω : Ω) :
    (⋂ j ∈ s, (A j)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω =
      ∏ j ∈ s, (1 - (A j).indicator (fun _ ↦ (1 : ℝ)) ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, indicator_inter_one, Finset.prod_insert ha,
      indicator_compl_one, ih]

/-- Pointwise bridge identifying the `{0, 1}`-indicator of `incompatibleEvents A i` with
`incompatibleGroup` applied to the event indicators `(A j).indicator 1`. -/
theorem indicator_incompatibleEvents_eq_incompatibleGroup (A : Fin m → Set Ω)
    (i : Fin (m + 1)) (ω : Ω) :
    (incompatibleEvents A i).indicator (fun _ ↦ (1 : ℝ)) ω =
      incompatibleGroup (fun j (_ : Unit) ω' ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω') i () ω := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [incompatibleEvents_last, incompatibleGroup_last,
      show (⋂ j : Fin m, (A j)ᶜ) = ⋂ j ∈ (Finset.univ : Finset (Fin m)), (A j)ᶜ by simp,
      indicator_biInter_compl_one]
  · rw [incompatibleEvents_castSucc, incompatibleGroup_castSucc, indicator_inter_one,
      indicator_biInter_compl_one]

/-- Distinct members of `incompatibleEvents A` are pairwise disjoint. -/
theorem pairwise_disjoint_incompatibleEvents (A : Fin m → Set Ω) :
    Pairwise (Disjoint on incompatibleEvents A) := by
  intro i l hil; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω hωi hωl
  have hχ : ∀ j : Fin m,
      IsIndicatorProcess (fun (_ : Unit) ω' ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω') :=
    fun j _ ω' ↦ by by_cases h : ω' ∈ A j <;> simp [h]
  have hmul := incompatibleGroup_mul_eq_zero hχ () ω hil
  rw [← indicator_incompatibleEvents_eq_incompatibleGroup,
    ← indicator_incompatibleEvents_eq_incompatibleGroup,
    Set.indicator_of_mem hωi, Set.indicator_of_mem hωl, mul_one] at hmul
  exact one_ne_zero hmul

/-- The events `incompatibleEvents A` cover the entire sample space `Set.univ`. -/
theorem iUnion_incompatibleEvents (A : Fin m → Set Ω) :
    ⋃ i : Fin (m + 1), incompatibleEvents A i = Set.univ := by
  ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_contra hnone; push Not at hnone
  have hsum := sum_incompatibleGroup_eq_one
    (fun j (_ : Unit) ω' ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω') () ω
  simp_rw [← indicator_incompatibleEvents_eq_incompatibleGroup] at hsum
  have hzero : ∑ i : Fin (m + 1), (incompatibleEvents A i).indicator (fun _ ↦ (1 : ℝ)) ω = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hnone i) _
  linarith

/-- On a probability space, the probabilities of the partition `incompatibleEvents A` sum to `1`. -/
theorem sum_measureReal_incompatibleEvents [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Fin m → Set Ω} (hA : ∀ j, MeasurableSet (A j)) :
    ∑ i : Fin (m + 1), P.real (incompatibleEvents A i) = 1 := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), incompatibleEvents A i) = Set.univ := by
    simpa using iUnion_incompatibleEvents A
  rw [← measureReal_biUnion_finset ((pairwise_disjoint_incompatibleEvents A).set_pairwise _)
    (fun i _ ↦ measurableSet_incompatibleEvents hA i), huniv, probReal_univ]

/-- On a probability space, the residual event probability `P(B_n)` equals
`1 - ∑_{k < m} P(B_k)`. -/
theorem measureReal_incompatibleEvents_last [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Fin m → Set Ω} (hA : ∀ j, MeasurableSet (A j)) :
    P.real (incompatibleEvents A (Fin.last m)) =
      1 - ∑ k : Fin m, P.real (incompatibleEvents A k.castSucc) := by
  have hsum := sum_measureReal_incompatibleEvents (P := P) hA
  rw [Fin.sum_univ_castSucc] at hsum; linarith

end IncompatibleEvents

/-! ### Forward and inverse probability maps and Lemma 2 correspondence -/

section ProbabilityMaps

variable {m : ℕ}

private lemma finset_Iic_eq_insert_Iio {n : ℕ} (k : Fin n) :
    Finset.Iic k = insert k (Finset.Iio k) := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]

/-- Forward map sending individual independent event probabilities `q_k = P(A_k)` (`0 ≤ k < m`) to
the first `m` partition probabilities `p_k = q_k ∏_{j < k} (1 - q_j)`. -/
def forwardPartitionProbs (q : Fin m → ℝ) (k : Fin m) : ℝ := q k * ∏ j ∈ Finset.Iio k, (1 - q j)

/-- Unfolding equation for `forwardPartitionProbs`. -/
theorem forwardPartitionProbs_def (q : Fin m → ℝ) :
    forwardPartitionProbs q = fun k ↦ q k * ∏ j ∈ Finset.Iio k, (1 - q j) := rfl

@[simp, grind =] theorem forwardPartitionProbs_apply (q : Fin m → ℝ) (k : Fin m) :
    forwardPartitionProbs q k = q k * ∏ j ∈ Finset.Iio k, (1 - q j) := rfl

/-- At index `0`, `forwardPartitionProbs q 0 = q 0`. -/
theorem forwardPartitionProbs_zero {r : ℕ} (q : Fin (r + 1) → ℝ) :
    forwardPartitionProbs q 0 = q 0 := by
  rw [forwardPartitionProbs_apply, show Finset.Iio (0 : Fin (r + 1)) = ∅ by ext x; simp,
    Finset.prod_empty, mul_one]

/-- Algebraic telescoping identity `1 - ∑_{j < m} q_j ∏_{i < j} (1 - q_i) = ∏_{j < m} (1 - q_j)`. -/
theorem one_sub_sum_univ_forwardPartitionProbs (q : Fin m → ℝ) :
    1 - ∑ j : Fin m, forwardPartitionProbs q j = ∏ j : Fin m, (1 - q j) := by
  have h := sum_incompatibleGroup_eq_one (fun j (_ : Unit) (_ : Unit) ↦ q j) () ()
  rw [Fin.sum_univ_castSucc, incompatibleGroup_last] at h
  simp only [incompatibleGroup_castSucc] at h; simp only [forwardPartitionProbs_apply]; linarith

/-- Prefix telescoping identity `1 - ∑_{j < k} forwardPartitionProbs q j = ∏_{j < k} (1 - q_j)`
for every `k : Fin m`. -/
theorem one_sub_sum_Iio_forwardPartitionProbs (q : Fin m → ℝ) (k : Fin m) :
    1 - ∑ j ∈ Finset.Iio k, forwardPartitionProbs q j = ∏ j ∈ Finset.Iio k, (1 - q j) := by
  let emb : Fin k.1 ↪ Fin m :=
    ⟨fun j ↦ ⟨j.1, j.2.trans k.2⟩, fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hmap_univ : (Finset.univ : Finset (Fin k.1)).map emb = Finset.Iio k := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iio, emb]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
  have hmap_Iio (j : Fin k.1) : (Finset.Iio j).map emb = Finset.Iio (emb j) := by
    ext x; simp only [Finset.mem_map, Finset.mem_Iio, emb]
    exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ⟨⟨x.1, hx.trans j.2⟩, hx, rfl⟩⟩
  have huniv := one_sub_sum_univ_forwardPartitionProbs (fun j : Fin k.1 ↦ q (emb j))
  rw [← hmap_univ, Finset.sum_map, Finset.prod_map]
  convert huniv using 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [forwardPartitionProbs_apply, ← hmap_Iio j, Finset.prod_map]

/-- When `A₀, …, A_{m-1}` are mutually independent measurable events on a probability space,
`P(B_k) = forwardPartitionProbs (fun j ↦ P(A_j)) k` for every `k : Fin m`. -/
theorem measureReal_incompatibleEvents_castSucc_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Fin m → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) (hind : iIndepSet A P) (k : Fin m) :
    P.real (incompatibleEvents A k.castSucc) =
      forwardPartitionProbs (fun j ↦ P.real (A j)) k := by
  let χ : Fin m → Unit → Ω → ℝ := fun j _ ω ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω
  have hχ : ∀ j, IsIndicatorProcess (χ j) := by
    intro j _ ω; by_cases h : ω ∈ A j <;> simp [χ, h]
  have hmχ : ∀ j, Measurable (χ j ()) := fun j ↦ measurable_const.indicator (hA j)
  have hint := integral_incompatibleGroup_castSucc_of_iIndepFun hχ () hmχ
    hind.iIndepFun_indicator k
  have hpt (ω : Ω) : incompatibleGroup χ k.castSucc () ω =
      (incompatibleEvents A k.castSucc).indicator (fun _ ↦ (1 : ℝ)) ω :=
    (indicator_incompatibleEvents_eq_incompatibleGroup A k.castSucc ω).symm
  have hlhs : ∫ ω, incompatibleGroup χ k.castSucc () ω ∂P =
      P.real (incompatibleEvents A k.castSucc) := by
    simp_rw [hpt]
    rw [integral_indicator_const 1 (measurableSet_incompatibleEvents hA k.castSucc),
      smul_eq_mul, mul_one]
  have hset (j : Fin m) : {ω | χ j () ω = 1} = A j := by
    ext ω; by_cases h : ω ∈ A j <;> simp [χ, h]
  simp_rw [hset] at hint
  rw [← hlhs, hint, forwardPartitionProbs_apply]

/-- When `A₀, …, A_{m-1}` are mutually independent measurable events on a probability space,
`P(B_n) = ∏_{j < m} (1 - P(A_j))`. -/
theorem measureReal_incompatibleEvents_last_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Fin m → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) (hind : iIndepSet A P) :
    P.real (incompatibleEvents A (Fin.last m)) = ∏ j : Fin m, (1 - P.real (A j)) := by
  rw [measureReal_incompatibleEvents_last hA]
  simp_rw [measureReal_incompatibleEvents_castSucc_of_iIndepSet hA hind]
  exact one_sub_sum_univ_forwardPartitionProbs (fun j ↦ P.real (A j))

/-- Under mutual independence, `1 - ∑_{j < k} P(B_j) = ∏_{j < k} (1 - P(A_j))` for all `k < m`. -/
theorem one_sub_sum_Iio_measureReal_incompatibleEvents_of_iIndepSet {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Fin m → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) (hind : iIndepSet A P) (k : Fin m) :
    1 - ∑ j ∈ Finset.Iio k, P.real (incompatibleEvents A j.castSucc) =
      ∏ j ∈ Finset.Iio k, (1 - P.real (A j)) := by
  simp_rw [measureReal_incompatibleEvents_castSucc_of_iIndepSet hA hind]
  exact one_sub_sum_Iio_forwardPartitionProbs (fun j ↦ P.real (A j)) k

/-- Inverse map recovering individual independent event probabilities `q_k = P(A_k)` from the first
`m` partition probabilities `p_k = P(B_k)` via `p_k / (1 - ∑_{j < k} p_j)`. -/
def inverseIndepProbs (p : Fin m → ℝ) (k : Fin m) : ℝ := p k / (1 - ∑ j ∈ Finset.Iio k, p j)

/-- Unfolding equation for `inverseIndepProbs`. -/
theorem inverseIndepProbs_def (p : Fin m → ℝ) :
    inverseIndepProbs p = fun k ↦ p k / (1 - ∑ j ∈ Finset.Iio k, p j) := rfl

@[simp, grind =] theorem inverseIndepProbs_apply (p : Fin m → ℝ) (k : Fin m) :
    inverseIndepProbs p k = p k / (1 - ∑ j ∈ Finset.Iio k, p j) := rfl

/-- At index `0`, `inverseIndepProbs p 0 = p 0`. -/
theorem inverseIndepProbs_zero {r : ℕ} (p : Fin (r + 1) → ℝ) : inverseIndepProbs p 0 = p 0 := by
  rw [inverseIndepProbs_apply, show Finset.Iio (0 : Fin (r + 1)) = ∅ by ext x; simp,
    Finset.sum_empty, sub_zero, div_one]

/-- Left-inverse identity `inverseIndepProbs (forwardPartitionProbs q) k = q k` whenever
`q j ≠ 1` for every strict predecessor `j < k`. -/
theorem inverseIndepProbs_forwardPartitionProbs {q : Fin m → ℝ} {k : Fin m}
    (hq : ∀ j ∈ Finset.Iio k, q j ≠ 1) :
    inverseIndepProbs (forwardPartitionProbs q) k = q k := by
  rw [inverseIndepProbs_apply, one_sub_sum_Iio_forwardPartitionProbs, forwardPartitionProbs_apply]
  exact mul_div_cancel_right₀ (q k)
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hq j hj).symm)

private lemma prod_filter_lt_one_sub_inverseIndepProbs {p : Fin m → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin m, p k ≤ 1) :
    ∀ r : ℕ, r ≤ m →
      ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r), (1 - inverseIndepProbs p j) =
        1 - ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r), p j := by
  intro r hr; induction r with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < m := Nat.lt_of_succ_le hr
    let j₀ : Fin m := ⟨r, hr_lt⟩
    have hfilt_eq : Finset.univ.filter (fun j : Fin m ↦ j.1 < r) = Finset.Iio j₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, j₀, Fin.lt_def]
    have hmem : j₀ ∉ Finset.Iio j₀ := by simp
    have hfilt_succ : Finset.univ.filter (fun j : Fin m ↦ j.1 < r + 1) =
        insert j₀ (Finset.Iio j₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio]
      exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).symm.imp (fun heq ↦ Fin.ext heq) id,
        fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self r) Nat.lt_succ_of_lt⟩
    rw [hfilt_succ, Finset.prod_insert hmem, Finset.sum_insert hmem,
      ← hfilt_eq, ih (Nat.le_of_lt hr_lt), hfilt_eq]
    let d : ℝ := 1 - ∑ j ∈ Finset.Iio j₀, p j
    have hsum_le : p j₀ + ∑ j ∈ Finset.Iio j₀, p j ≤ 1 := by
      rw [← Finset.sum_insert hmem]
      exact le_trans (Finset.sum_le_univ_sum_of_nonneg hp_nonneg) hp_sum
    have hd_nonneg : 0 ≤ d := by dsimp [d]; linarith [hp_nonneg j₀]
    change (1 - inverseIndepProbs p j₀) * d = 1 - (p j₀ + ∑ j ∈ Finset.Iio j₀, p j)
    rw [inverseIndepProbs_apply]; change (1 - p j₀ / d) * d = _
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have hp0 : p j₀ = 0 := by have : d = 0 := hd0.symm; dsimp [d] at this; linarith [hp_nonneg j₀]
      have hsum1 : ∑ j ∈ Finset.Iio j₀, p j = 1 := by
        have : d = 0 := hd0.symm; dsimp [d] at this; linarith
      rw [← hd0, hp0, hsum1]; norm_num
    · rw [sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']; dsimp [d]; ring

/-- Prefix product identity `∏_{j < k} (1 - inverseIndepProbs p j) = 1 - ∑_{j < k} p_j` on the
simplex `0 ≤ p_k`, `∑ p_k ≤ 1` (holding even at boundary points where `1 - ∑_{j < k} p_j = 0`). -/
theorem prod_Iio_one_sub_inverseIndepProbs {p : Fin m → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin m, p k ≤ 1) (k : Fin m) :
    ∏ j ∈ Finset.Iio k, (1 - inverseIndepProbs p j) = 1 - ∑ j ∈ Finset.Iio k, p j := by
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1) = Finset.Iio k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
  simpa only [hfilt] using
    prod_filter_lt_one_sub_inverseIndepProbs hp_nonneg hp_sum k.1 (Nat.le_of_lt k.2)

/-- Right-inverse identity `forwardPartitionProbs (inverseIndepProbs p) = p` on the entire
sub-probability simplex `0 ≤ p_k`, `∑ p_k ≤ 1`. -/
theorem forwardPartitionProbs_inverseIndepProbs {p : Fin m → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin m, p k ≤ 1) (k : Fin m) :
    forwardPartitionProbs (inverseIndepProbs p) k = p k := by
  rw [forwardPartitionProbs_apply, prod_Iio_one_sub_inverseIndepProbs hp_nonneg hp_sum k,
    inverseIndepProbs_apply]
  let d : ℝ := 1 - ∑ j ∈ Finset.Iio k, p j
  have hsum_le : p k + ∑ j ∈ Finset.Iio k, p j ≤ 1 := by
    rw [← Finset.sum_insert (by simp : k ∉ Finset.Iio k)]
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg hp_nonneg) hp_sum
  have hd_nonneg : 0 ≤ d := by dsimp [d]; linarith [hp_nonneg k]
  change (p k / d) * d = p k
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hp0 : p k = 0 := by have : d = 0 := hd0.symm; dsimp [d] at this; linarith [hp_nonneg k]
    rw [← hd0, hp0, mul_zero]
  · exact div_mul_cancel₀ (p k) hd_pos.ne'

/-- Non-injectivity witness at the boundary `P(A₀) = 1`: on `Fin 2 → ℝ` equipped with Lebesgue
measure restricted to `[0, 1]²` (`m = 2`, `n = 3`), the proper non-empty mutually independent
events `A = ![{ω | ω 0 ≠ 0}, {ω | ω 1 ∈ [0, 1/4]}]` and
`A' = ![{ω | ω 0 ≠ 0}, {ω | ω 1 ∈ [0, 3/4]}]` satisfy `P(A₀) = P(A'₀) = 1` and
`P(A₁) = 1/4 ≠ 3/4 = P(A'₁)`, yet yield identical partition probabilities
`P(incompatibleEvents A r) = P(incompatibleEvents A' r)` for every `r : Fin 3`. -/
theorem erratum4_lemma2_not_injective_at_prob_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (A A' : Fin 2 → Set Ω),
      Nontrivial Ω ∧
      (∀ j, MeasurableSet (A j)) ∧ (∀ j, MeasurableSet (A' j)) ∧
      (∀ j, A j ≠ ∅ ∧ A j ≠ Set.univ) ∧ (∀ j, A' j ≠ ∅ ∧ A' j ≠ Set.univ) ∧
      iIndepSet A P ∧ iIndepSet A' P ∧
      P.real (A 0) = 1 ∧ P.real (A 1) = 1 / 4 ∧
      P.real (A' 0) = 1 ∧ P.real (A' 1) = 3 / 4 ∧
      (fun j : Fin 2 ↦ P.real (A j)) ≠ (fun j : Fin 2 ↦ P.real (A' j)) ∧
      ∀ r : Fin 3, P.real (incompatibleEvents A r) = P.real (incompatibleEvents A' r) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ ↦ μ₀)
  let S : Fin 2 → Set ℝ := ![({0} : Set ℝ)ᶜ, Set.Icc 0 (1 / 4)]
  let S' : Fin 2 → Set ℝ := ![({0} : Set ℝ)ᶜ, Set.Icc 0 (3 / 4)]
  let A : Fin 2 → Set (Fin 2 → ℝ) := fun j ↦ {ω | ω j ∈ S j}
  let A' : Fin 2 → Set (Fin 2 → ℝ) := fun j ↦ {ω | ω j ∈ S' j}
  have hind_id := iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ₀) (X := fun _ (x : ℝ) ↦ x)
    (fun _ ↦ aemeasurable_id)
  have hcyl (C : Fin 2 → Set ℝ) (hC : ∀ j, MeasurableSet (C j)) :
      (∀ j, MeasurableSet {ω : Fin 2 → ℝ | ω j ∈ C j}) ∧
      iIndepSet (fun j ↦ {ω : Fin 2 → ℝ | ω j ∈ C j}) P ∧
      ∀ j, P.real {ω | ω j ∈ C j} = μ₀.real (C j) := by
    have hm : ∀ j, MeasurableSet {ω : Fin 2 → ℝ | ω j ∈ C j} :=
      fun j ↦ (hC j).preimage (measurable_pi_apply j)
    refine ⟨hm, (iIndepSet_iff_meas_biInter hm).mpr fun s ↦
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_id s (sets := C) (fun j _ ↦ hC j),
      fun j ↦ ?_⟩
    have hpre : {ω : Fin 2 → ℝ | ω j ∈ C j} = (Function.eval j) ⁻¹' (C j) := rfl
    rw [hpre, measureReal_def, (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) j).measure_preimage
      (hC j).nullMeasurableSet, ← measureReal_def]
  obtain ⟨hA_m, hindA, hevalA⟩ :=
    hcyl S (Fin.forall_fin_two.mpr ⟨(measurableSet_singleton 0).compl, measurableSet_Icc⟩)
  obtain ⟨hA'_m, hindA', hevalA'⟩ :=
    hcyl S' (Fin.forall_fin_two.mpr ⟨(measurableSet_singleton 0).compl, measurableSet_Icc⟩)
  have hμ₀_compl : μ₀.real ({0} : Set ℝ)ᶜ = 1 := by
    have h0 : μ₀ ({0} : Set ℝ) = 0 := le_antisymm
      ((Measure.restrict_apply_le (Set.Icc (0 : ℝ) 1) {0}).trans_eq Real.volume_singleton) (by simp)
    rw [measureReal_def, measure_compl (measurableSet_singleton (0 : ℝ)) (measure_ne_top μ₀ _),
      measure_univ, h0, tsub_zero, ENNReal.toReal_one]
  have hμ₀_Icc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : μ₀.real (Set.Icc 0 c) = c := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hc1), Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hc0]
  have hPA0 : P.real (A 0) = 1 := (hevalA 0).trans hμ₀_compl
  have hPA1 : P.real (A 1) = 1 / 4 := (hevalA 1).trans (hμ₀_Icc (by norm_num) (by norm_num))
  have hPA'0 : P.real (A' 0) = 1 := (hevalA' 0).trans hμ₀_compl
  have hPA'1 : P.real (A' 1) = 3 / 4 := (hevalA' 1).trans (hμ₀_Icc (by norm_num) (by norm_num))
  have hprop (E : Fin 2 → Set (Fin 2 → ℝ)) (h0_out : (0 : Fin 2 → ℝ) ∉ E 0)
      (hE0 : P.real (E 0) = 1) (hE1_pos : 0 < P.real (E 1)) (hE1_lt : P.real (E 1) < 1) :
      ∀ j, E j ≠ ∅ ∧ E j ≠ Set.univ := Fin.forall_fin_two.mpr
    ⟨⟨fun h ↦ by simp [h] at hE0, fun h ↦ h0_out (h ▸ Set.mem_univ _)⟩,
      ⟨fun h ↦ by simp [h] at hE1_pos, fun h ↦ by simp [h, probReal_univ] at hE1_lt⟩⟩
  have hpart (E : Fin 2 → Set (Fin 2 → ℝ)) (hEm : ∀ j, MeasurableSet (E j))
      (hEi : iIndepSet E P) (hE0 : P.real (E 0) = 1) (r : Fin 3) :
      P.real (incompatibleEvents E r) = ![1, 0, 0] r := by
    fin_cases r <;> dsimp only
    · exact (measureReal_incompatibleEvents_castSucc_of_iIndepSet hEm hEi 0).trans
        ((forwardPartitionProbs_zero _).trans hE0)
    · change P.real (incompatibleEvents E (1 : Fin 2).castSucc) = 0
      rw [measureReal_incompatibleEvents_castSucc_of_iIndepSet hEm hEi 1,
        forwardPartitionProbs_apply, show Finset.Iio (1 : Fin 2) = {0} by decide,
        Finset.prod_singleton, hE0, sub_self, mul_zero]
    · change P.real (incompatibleEvents E (Fin.last 2)) = 0
      rw [measureReal_incompatibleEvents_last_of_iIndepSet hEm hEi, Fin.prod_univ_two, hE0,
        sub_self, zero_mul]
  refine ⟨Fin 2 → ℝ, inferInstance, P, inferInstance, A, A',
    ⟨0, 1, fun h ↦ zero_ne_one (congrFun h 0)⟩, hA_m, hA'_m,
    hprop A (by simp [A, S]) hPA0 (by linarith) (by linarith),
    hprop A' (by simp [A', S']) hPA'0 (by linarith) (by linarith),
    hindA, hindA', hPA0, hPA1, hPA'0, hPA'1, fun h ↦ by have := congrFun h 1; linarith,
    fun r ↦ (hpart A hA_m hindA hPA0 r).trans (hpart A' hA'_m hindA' hPA'0 r).symm⟩

/-- Sharp bijection between independent event probability vectors `q : Fin m → ℝ` satisfying
`0 ≤ q_k ≤ 1` with `q_k < 1` for `k + 1 < m`, and partition prefix probability vectors
`p : Fin m → ℝ` satisfying `0 ≤ p_k`, `∑ p_k ≤ 1`, and `∑_{j < k} p_j < 1` for `0 < k`. -/
def indepToPartitionProbsEquiv (m : ℕ) :
    {q : Fin m → ℝ // (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧ ∀ k : Fin m, k.1 + 1 < m → q k < 1} ≃
      {p : Fin m → ℝ // (∀ k, 0 ≤ p k) ∧ ∑ k : Fin m, p k ≤ 1 ∧
        ∀ k : Fin m, 0 < k.1 → ∑ j ∈ Finset.Iio k, p j < 1} where
  toFun q := ⟨forwardPartitionProbs q.1,
    ⟨fun k ↦ mul_nonneg (q.2.1 k).1 (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (q.2.1 j).2),
      by linarith [one_sub_sum_univ_forwardPartitionProbs q.1,
        Finset.prod_nonneg (s := Finset.univ) (fun j _ ↦ sub_nonneg.mpr (q.2.1 j).2)],
      fun k _ ↦ by linarith [one_sub_sum_Iio_forwardPartitionProbs q.1 k,
        Finset.prod_pos (s := Finset.Iio k) fun j hj ↦
          sub_pos.mpr (q.2.2 j (Nat.lt_of_le_of_lt (Finset.mem_Iio.mp hj) k.2))]⟩⟩
  invFun p := ⟨inverseIndepProbs p.1, ⟨fun k ↦ by
      have hd_pos : 0 < 1 - ∑ j ∈ Finset.Iio k, p.1 j := by
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · rw [show Finset.Iio k = ∅ by
            ext j; simp only [Finset.mem_Iio, Fin.lt_def, hk0, Finset.notMem_empty, iff_false]
            omega]; simp
        · linarith [p.2.2.2 k hkpos]
      refine ⟨div_nonneg (p.2.1 k) hd_pos.le, (div_le_one hd_pos).mpr ?_⟩
      have hsum_le : p.1 k + ∑ j ∈ Finset.Iio k, p.1 j ≤ 1 := by
        rw [← Finset.sum_insert (by simp : k ∉ Finset.Iio k)]
        exact le_trans (Finset.sum_le_univ_sum_of_nonneg p.2.1) p.2.2.1
      linarith,
    fun k hk ↦ by
      let k' : Fin m := ⟨k.1 + 1, hk⟩
      have hk'_lt : ∑ j ∈ Finset.Iio k', p.1 j < 1 := p.2.2.2 k' (Nat.succ_pos k.1)
      have hIio_eq : Finset.Iio k' = insert k (Finset.Iio k) := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, k']
        exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).symm.imp (fun heq ↦ Fin.ext heq) id,
          fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self k.1) Nat.lt_succ_of_lt⟩
      rw [hIio_eq, Finset.sum_insert (by simp)] at hk'_lt
      rw [inverseIndepProbs_apply]
      exact (div_lt_one (by linarith [p.2.1 k])).mpr (by linarith)⟩⟩
  left_inv q := by ext k; exact inverseIndepProbs_forwardPartitionProbs fun j hj ↦
    (q.2.2 j (Nat.lt_of_le_of_lt (Finset.mem_Iio.mp hj) k.2)).ne
  right_inv p := by ext k; exact forwardPartitionProbs_inverseIndepProbs p.2.1 p.2.2.1 k

@[simp, grind =] theorem indepToPartitionProbsEquiv_apply (q :
    {q : Fin m → ℝ // (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧ ∀ k : Fin m, k.1 + 1 < m → q k < 1}) :
    (indepToPartitionProbsEquiv m q).1 = forwardPartitionProbs q.1 := rfl

@[simp, grind =] theorem indepToPartitionProbsEquiv_symm_apply (p :
    {p : Fin m → ℝ // (∀ k, 0 ≤ p k) ∧ ∑ k : Fin m, p k ≤ 1 ∧
      ∀ k : Fin m, 0 < k.1 → ∑ j ∈ Finset.Iio k, p j < 1}) :
    ((indepToPartitionProbsEquiv m).symm p).1 = inverseIndepProbs p.1 := rfl

/-- Interior bijection between open-cube independent probabilities `0 < q_k < 1` and strictly
positive partition prefix probabilities `0 < p_k` with `∑_{k < m} p_k < 1`. -/
def openIndepToPartitionProbsEquiv (m : ℕ) :
    {q : Fin m → ℝ // ∀ k, 0 < q k ∧ q k < 1} ≃
      {p : Fin m → ℝ // (∀ k, 0 < p k) ∧ ∑ k : Fin m, p k < 1} where
  toFun q := ⟨forwardPartitionProbs q.1,
    ⟨fun k ↦ mul_pos (q.2 k).1 (Finset.prod_pos fun j _ ↦ sub_pos.mpr (q.2 j).2),
      by linarith [one_sub_sum_univ_forwardPartitionProbs q.1,
        Finset.prod_pos (s := Finset.univ) fun j _ ↦ sub_pos.mpr (q.2 j).2]⟩⟩
  invFun p := ⟨inverseIndepProbs p.1, fun k ↦ by
    have hsum_lt : p.1 k + ∑ j ∈ Finset.Iio k, p.1 j < 1 := by
      rw [← Finset.sum_insert (by simp : k ∉ Finset.Iio k)]
      exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (p.2.1 j).le) p.2.2
    have hd_pos : 0 < 1 - ∑ j ∈ Finset.Iio k, p.1 j := by linarith [p.2.1 k]
    rw [inverseIndepProbs_apply]
    exact ⟨div_pos (p.2.1 k) hd_pos, (div_lt_one hd_pos).mpr (by linarith)⟩⟩
  left_inv q := by ext k; exact inverseIndepProbs_forwardPartitionProbs fun j _ ↦ (q.2 j).2.ne
  right_inv p := by
    ext k; exact forwardPartitionProbs_inverseIndepProbs (fun j ↦ (p.2.1 j).le) p.2.2.le k

@[simp, grind =] theorem openIndepToPartitionProbsEquiv_apply
    (q : {q : Fin m → ℝ // ∀ k, 0 < q k ∧ q k < 1}) :
    (openIndepToPartitionProbsEquiv m q).1 = forwardPartitionProbs q.1 := rfl

@[simp, grind =] theorem openIndepToPartitionProbsEquiv_symm_apply
    (p : {p : Fin m → ℝ // (∀ k, 0 < p k) ∧ ∑ k : Fin m, p k < 1}) :
    ((openIndepToPartitionProbsEquiv m).symm p).1 = inverseIndepProbs p.1 := rfl

/-! ### Conclusion realization theorem on the full probability simplex -/

private def bernoulliMeasure (r : ℝ) : Measure Bool :=
  ENNReal.ofReal r • Measure.dirac true + ENNReal.ofReal (1 - r) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure r) := by
  refine ⟨?_⟩
  simp only [bernoulliMeasure, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1), add_sub_cancel, ENNReal.ofReal_one]

private lemma bernoulliMeasure_real_true {r : ℝ} (hr0 : 0 ≤ r) :
    (bernoulliMeasure r).real {true} = r := by
  simp [bernoulliMeasure, measureReal_def, ENNReal.toReal_ofReal hr0]

/-- For every probability vector `p : Fin (m + 1) → ℝ` (`∀ i, 0 ≤ p i` and `∑ i, p i = 1`),
there exist a nontrivial probability space `(Ω, P)` and mutually independent measurable events
`A : Fin m → Set Ω` with `P.real (incompatibleEvents A i) = p i` for all `i : Fin (m + 1)`. -/
theorem exists_iIndepSet_incompatibleEvents_prob_eq {p : Fin (m + 1) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (m + 1), p i = 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (A : Fin m → Set Ω),
      Nontrivial Ω ∧ (∀ j, MeasurableSet (A j)) ∧ iIndepSet A P ∧
      ∀ i : Fin (m + 1), P.real (incompatibleEvents A i) = p i := by
  let pPre : Fin m → ℝ := fun k ↦ p k.castSucc
  have hpPre_nonneg : ∀ k, 0 ≤ pPre k := fun k ↦ hp_nonneg k.castSucc
  have hpPre_sum : ∑ k : Fin m, pPre k ≤ 1 := by
    have h := hp_sum; rw [Fin.sum_univ_castSucc] at h; linarith [hp_nonneg (Fin.last m)]
  let q : Fin m → ℝ := inverseIndepProbs pPre
  have hq_bounds (k : Fin m) : 0 ≤ q k ∧ q k ≤ 1 := by
    dsimp [q]
    let d : ℝ := 1 - ∑ j ∈ Finset.Iio k, pPre j
    have hsum_le : pPre k + ∑ j ∈ Finset.Iio k, pPre j ≤ 1 := by
      rw [← Finset.sum_insert (by simp : k ∉ Finset.Iio k)]
      exact le_trans (Finset.sum_le_univ_sum_of_nonneg hpPre_nonneg) hpPre_sum
    have hd_nonneg : 0 ≤ d := by dsimp [d]; linarith [hpPre_nonneg k]
    change 0 ≤ pPre k / d ∧ pPre k / d ≤ 1
    refine ⟨div_nonneg (hpPre_nonneg k) hd_nonneg, ?_⟩
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · rw [← hd0, div_zero]; norm_num
    · exact (div_le_one hd_pos).mpr (by dsimp [d]; linarith)
  let μ : Fin (m + 1) → Measure Bool :=
    Fin.lastCases (bernoulliMeasure (1 / 2)) (fun j ↦ bernoulliMeasure (q j))
  have hμ_prob : ∀ i : Fin (m + 1), IsProbabilityMeasure (μ i) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show μ (Fin.last m) = bernoulliMeasure (1 / 2) by simp [μ]]
      exact isProbabilityMeasure_bernoulliMeasure (by norm_num) (by norm_num)
    · rw [show μ j.castSucc = bernoulliMeasure (q j) by simp [μ]]
      exact isProbabilityMeasure_bernoulliMeasure (hq_bounds j).1 (hq_bounds j).2
  let P : Measure (Fin (m + 1) → Bool) := Measure.pi μ
  let A : Fin m → Set (Fin (m + 1) → Bool) := fun j ↦ {ω | ω j.castSucc = true}
  have hnt : Nontrivial (Fin (m + 1) → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  have hA_meas : ∀ j, MeasurableSet (A j) :=
    fun j ↦ measurableSet_eq_fun (measurable_pi_apply j.castSucc) measurable_const
  have hind_sub : iIndepFun (fun (j : Fin m) (ω : Fin (m + 1) → Bool) ↦ ω j.castSucc) P :=
    (iIndepFun_pi (μ := μ) (X := fun _ (b : Bool) ↦ b)
      (fun _ ↦ aemeasurable_id)).precomp (Fin.castSucc_injective m)
  have hindA : iIndepSet A P :=
    (iIndepSet_iff_meas_biInter hA_meas).mpr fun s ↦
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_sub s
        (sets := fun _ ↦ {true}) (fun _ _ ↦ measurableSet_singleton true)
  have hP_A (j : Fin m) : P.real (A j) = q j := by
    have hmp := measurePreserving_eval μ j.castSucc
    have hpre : A j = (Function.eval j.castSucc) ⁻¹' ({true} : Set Bool) := rfl
    rw [hpre, measureReal_def,
      hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
      ← measureReal_def, show μ j.castSucc = bernoulliMeasure (q j) by simp [μ],
      bernoulliMeasure_real_true (hq_bounds j).1]
  refine ⟨Fin (m + 1) → Bool, inferInstance, P, inferInstance, A, hnt, hA_meas, hindA,
    Fin.lastCases ?_ (fun k ↦ ?_)⟩
  · rw [measureReal_incompatibleEvents_last hA_meas]
    simp_rw [measureReal_incompatibleEvents_castSucc_of_iIndepSet hA_meas hindA, hP_A]
    have hfwd_eq : ∀ j : Fin m, forwardPartitionProbs q j = pPre j :=
      forwardPartitionProbs_inverseIndepProbs hpPre_nonneg hpPre_sum
    simp_rw [hfwd_eq]; have h := hp_sum; rw [Fin.sum_univ_castSucc] at h; dsimp [pPre]; linarith
  · rw [measureReal_incompatibleEvents_castSucc_of_iIndepSet hA_meas hindA]
    simp_rw [hP_A]; exact forwardPartitionProbs_inverseIndepProbs hpPre_nonneg hpPre_sum k

private lemma integral_finset_sum_real {κ Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    (s : Finset κ) {f : κ → Ω₀ → ℝ} (hf : ∀ i, Integrable (f i) P₀) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P₀ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P₀ = ∑ i ∈ s, ∫ ω, f i ω ∂P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ⟨(hf a).add ih.1, by rw [integral_add (hf a) ih.1, ih.2]⟩

/-- Given any measurable complete group of incompatible indicator random processes `z` on a
probability space `(Ω₀, P₀)` at time `t`, there exist a nontrivial probability space `(Ω, P)` and
mutually independent measurable events `A : Fin m → Set Ω` whose incompatible event group
`incompatibleEvents A` has the exact same marginal distribution as `z` at time `t`. -/
theorem exists_iIndepSet_incompatibleEvents_of_completeGroup {ι Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {z : Fin (m + 1) → ι → Ω₀ → ℝ}
    (hz : IsCompleteIncompatibleGroup z) (t : ι) (hmz : ∀ i, Measurable (z i t)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (A : Fin m → Set Ω),
      Nontrivial Ω ∧ (∀ j, MeasurableSet (A j)) ∧ iIndepSet A P ∧
      ∀ i : Fin (m + 1), P.real (incompatibleEvents A i) = P₀.real {ω₀ | z i t ω₀ = 1} := by
  let p : Fin (m + 1) → ℝ := fun i ↦ P₀.real {ω₀ | z i t ω₀ = 1}
  have hp_nonneg : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : ∑ i : Fin (m + 1), p i = 1 := by
    have hint_eq (i : Fin (m + 1)) : p i = ∫ ω₀, z i t ω₀ ∂P₀ :=
      ((hz.1 i).integral_eq_prob_eq_one (hmz i)).symm
    simp_rw [hint_eq]
    rw [← (integral_finset_sum_real Finset.univ
      (fun i ↦ (hz.1 i).integrable (hmz i).aemeasurable)).2]
    simp_rw [hz.2.2 t]
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact exists_iIndepSet_incompatibleEvents_prob_eq hp_nonneg hp_sum

end ProbabilityMaps

/-! ### Inhomogeneous Poisson processes and odd-parity events -/

section InhomogeneousPoisson

/-- Cumulative intensity `a(t) = ∫_0^t rate(τ) dτ` on `[0, t]` associated to a time-varying
intensity function `rate : ℝ≥0 → ℝ`. -/
def cumulativeIntensity (rate : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := ∫ τ in (0 : ℝ)..(t : ℝ), rate τ.toNNReal

/-- Unfolding equation for `cumulativeIntensity`. -/
theorem cumulativeIntensity_def (rate : ℝ≥0 → ℝ) :
    cumulativeIntensity rate = fun (t : ℝ≥0) ↦ ∫ τ in (0 : ℝ)..(t : ℝ), rate τ.toNNReal := rfl

@[simp, grind =]
theorem cumulativeIntensity_apply (rate : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cumulativeIntensity rate t = ∫ τ in (0 : ℝ)..(t : ℝ), rate τ.toNNReal := rfl

/-- At `t = 0`, the cumulative intensity vanishes (`a(0) = 0`). -/
@[grind =]
theorem cumulativeIntensity_zero (rate : ℝ≥0 → ℝ) : cumulativeIntensity rate 0 = 0 := by
  simp [cumulativeIntensity]

/-- Cumulative intensity of a nonnegative rate function is nonnegative at every time `t : ℝ≥0`. -/
theorem cumulativeIntensity_nonneg {rate : ℝ≥0 → ℝ} (hrate : ∀ s, 0 ≤ rate s) (t : ℝ≥0) :
    0 ≤ cumulativeIntensity rate t :=
  intervalIntegral.integral_nonneg t.2 fun τ _ ↦ hrate τ.toNNReal

/-- Intensity measure `TauCeti.nnvolume.withDensity (fun s ↦ ENNReal.ofReal (rate s))` on `ℝ≥0`
associated to a variable rate function `rate : ℝ≥0 → ℝ`. -/
def inhomogeneousPoissonIntensity (rate : ℝ≥0 → ℝ) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity (fun s ↦ ENNReal.ofReal (rate s))

/-- Unfolding equation for `inhomogeneousPoissonIntensity`. -/
theorem inhomogeneousPoissonIntensity_def (rate : ℝ≥0 → ℝ) :
    inhomogeneousPoissonIntensity rate =
      TauCeti.nnvolume.withDensity (fun s ↦ ENNReal.ofReal (rate s)) := rfl

private lemma inhomogeneousPoissonIntensity_Ioc {rate : ℝ≥0 → ℝ}
    (hrate_meas : Measurable rate) (hrate_nonneg : ∀ s, 0 ≤ rate s)
    (hrate_int : ∀ t : ℝ≥0, IntervalIntegrable (fun τ : ℝ ↦ rate τ.toNNReal) volume 0 (t : ℝ))
    {s u : ℝ≥0} (hsu : s ≤ u) :
    inhomogeneousPoissonIntensity rate (Set.Ioc s u) =
      ENNReal.ofReal (∫ τ in (s : ℝ)..(u : ℝ), rate τ.toNNReal) := by
  rw [inhomogeneousPoissonIntensity_def, withDensity_apply _ measurableSet_Ioc]
  let g : ℝ → ℝ≥0∞ :=
    (Set.Ioc (s : ℝ) (u : ℝ)).indicator (fun τ ↦ ENNReal.ofReal (rate τ.toNNReal))
  have hg_meas : Measurable g :=
    ((hrate_meas.comp measurable_real_toNNReal).ennreal_ofReal).indicator measurableSet_Ioc
  have hmap := lintegral_map hg_meas NNReal.continuous_coe.measurable (μ := TauCeti.nnvolume)
  rw [TauCeti.map_coe_nnvolume] at hmap
  have hrhs : ∫⁻ x : ℝ≥0, g (x : ℝ) ∂TauCeti.nnvolume =
      ∫⁻ x in Set.Ioc s u, ENNReal.ofReal (rate x) ∂TauCeti.nnvolume := by
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1 with x
    by_cases hx : x ∈ Set.Ioc s u
    · have hxR : (x : ℝ) ∈ Set.Ioc (s : ℝ) (u : ℝ) := hx; simp [g, hx, hxR]
    · have hxR : (x : ℝ) ∉ Set.Ioc (s : ℝ) (u : ℝ) := hx; simp [g, hx, hxR]
  have hsub : Set.Ioc (s : ℝ) (u : ℝ) ⊆ Set.Ici (0 : ℝ) := fun _ hτ ↦ le_trans s.2 hτ.1.le
  have hlhs : ∫⁻ τ, g τ ∂(volume.restrict (Set.Ici (0 : ℝ))) =
      ∫⁻ τ in Set.Ioc (s : ℝ) (u : ℝ), ENNReal.ofReal (rate τ.toNNReal) ∂volume := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have hintOn : IntegrableOn (fun τ : ℝ ↦ rate τ.toNNReal) (Set.Ioc (s : ℝ) (u : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hsu)).mp
      ((hrate_int s).symm.trans (hrate_int u))
  rw [← hrhs, ← hmap, hlhs, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hsu),
    ofReal_integral_eq_lintegral_ofReal hintOn (.of_forall fun τ ↦ hrate_nonneg τ.toNNReal)]

/-- `inhomogeneousPoissonIntensity rate` is locally finite whenever `rate` is measurable,
nonnegative, and interval-integrable on `[0, t]` for every `t : ℝ≥0`. -/
theorem isLocallyFiniteMeasure_inhomogeneousPoissonIntensity {rate : ℝ≥0 → ℝ}
    (hrate_meas : Measurable rate) (hrate_nonneg : ∀ s, 0 ≤ rate s)
    (hrate_int : ∀ t : ℝ≥0, IntervalIntegrable (fun τ : ℝ ↦ rate τ.toNNReal) volume 0 (t : ℝ)) :
    IsLocallyFiniteMeasure (inhomogeneousPoissonIntensity rate) := by
  refine ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_of_pos_right x zero_lt_one), ?_⟩⟩
  have hsplit : Set.Iic (x + 1) = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 (x + 1) := by
    ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun hy ↦ (eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y)).imp Eq.symm (⟨·, hy⟩),
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ (zero_le : (0 : ℝ≥0) ≤ x + 1)) And.right⟩
  have hzero : inhomogeneousPoissonIntensity rate {0} = 0 := by
    rw [inhomogeneousPoissonIntensity_def, withDensity_apply _ (measurableSet_singleton 0)]
    simp [Measure.restrict_eq_zero.mpr (measure_singleton 0 : TauCeti.nnvolume {0} = 0)]
  rw [hsplit]; refine lt_of_le_of_lt (measure_union_le _ _) ?_
  rw [hzero, zero_add, inhomogeneousPoissonIntensity_Ioc hrate_meas hrate_nonneg hrate_int
    (zero_le : (0 : ℝ≥0) ≤ x + 1)]
  exact ENNReal.ofReal_lt_top

/-- Canonical structure for an **inhomogeneous Poisson counting process** `N : ℝ≥0 → Ω → ℕ` with
nonnegative locally integrable intensity `rate : ℝ≥0 → ℝ` on `(Ω, P)`, starting at `0` almost surely
with almost surely monotone sample paths and independent Poisson increments of parameter
`∫_s^u rate(τ) dτ`. -/
structure IsInhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ≥0 → Ω → ℕ) (rate : ℝ≥0 → ℝ) (P : Measure Ω) : Prop where
  /-- The intensity function `rate` is everywhere nonnegative on `ℝ≥0`. -/
  rate_nonneg : ∀ s, 0 ≤ rate s
  /-- The intensity function `rate` is interval-integrable on `[0, t]` for every `t : ℝ≥0`. -/
  rate_intervalIntegrable : ∀ t : ℝ≥0,
    IntervalIntegrable (fun τ : ℝ ↦ rate τ.toNNReal) volume 0 (t : ℝ)
  /-- `N` has independent increments under `P`. -/
  hasIndepIncrements : HasIndepIncrements N P
  /-- Each marginal `N t` is measurable. -/
  measurable : ∀ t, Measurable (N t)
  /-- `N 0 = 0` almost surely. -/
  ae_zero : ∀ᵐ ω ∂P, N 0 ω = 0
  /-- Sample paths `t ↦ N t ω` are almost surely monotone nondecreasing. -/
  ae_monotone : ∀ᵐ ω ∂P, Monotone (fun t ↦ N t ω)
  /-- Every increment `N u - N s` (`s ≤ u`) has Poisson law with parameter
  `Real.toNNReal (∫ τ in s..u, rate(τ))`. -/
  hasLaw_sub : ∀ ⦃s u : ℝ≥0⦄, s ≤ u →
    HasLaw (fun ω ↦ N u ω - N s ω)
      (poissonMeasure (Real.toNNReal (∫ τ in (s : ℝ)..(u : ℝ), rate τ.toNNReal))) P

/-- The ambient measure `P` of an inhomogeneous Poisson counting process is a
probability measure. -/
theorem IsInhomogeneousPoissonProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0 → ℝ} {P : Measure Ω}
    (hN : IsInhomogeneousPoissonProcess N rate P) : IsProbabilityMeasure P :=
  (hN.hasLaw_sub (le_refl (0 : ℝ≥0))).isProbabilityMeasure

/-- Marginal law `N t ~ Po(cumulativeIntensity rate t)` at every time `t : ℝ≥0`. -/
theorem IsInhomogeneousPoissonProcess.hasLaw_eval {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0 → ℝ} {P : Measure Ω}
    (hN : IsInhomogeneousPoissonProcess N rate P) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (Real.toNNReal (cumulativeIntensity rate t))) P := by
  have hlaw := hN.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ t)
  rw [NNReal.coe_zero, ← cumulativeIntensity_apply] at hlaw
  exact hlaw.congr (by filter_upwards [hN.ae_zero] with ω h0; simp [h0])

/-- Point mass formula `P(N(t) = n) = exp(-a(t)) * a(t)^n / n!` for an inhomogeneous Poisson
process with cumulative intensity `a(t) = cumulativeIntensity rate t`. -/
theorem IsInhomogeneousPoissonProcess.prob_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0 → ℝ} {P : Measure Ω}
    (hN : IsInhomogeneousPoissonProcess N rate P) (t : ℝ≥0) (n : ℕ) :
    P.real {ω | N t ω = n} =
      Real.exp (-cumulativeIntensity rate t) * (cumulativeIntensity rate t) ^ n / (n ! : ℝ) := by
  have hlaw := hN.hasLaw_eval t
  have ha_nn : 0 ≤ cumulativeIntensity rate t := cumulativeIntensity_nonneg hN.rate_nonneg t
  have hpre : {ω | N t ω = n} = N t ⁻¹' {n} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton n), hlaw.map_eq, ← measureReal_def, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ ha_nn]

/-- Event `{ω | oddParityIndicator (X ω) = 1}` on which a count variable `X : Ω → ℕ` takes an odd
value (`0.5 * (1 - cos(π X)) = 1`). -/
def oddParityEvent {Ω : Type*} (X : Ω → ℕ) : Set Ω := {ω | oddParityIndicator (X ω) = 1}

/-- Unfolding equation for `oddParityEvent`. -/
theorem oddParityEvent_def {Ω : Type*} (X : Ω → ℕ) :
    oddParityEvent X = {ω | oddParityIndicator (X ω) = 1} := rfl

@[simp, grind =]
theorem mem_oddParityEvent_iff {Ω : Type*} (X : Ω → ℕ) (ω : Ω) :
    ω ∈ oddParityEvent X ↔ Odd (X ω) := by
  rw [oddParityEvent_def, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd' (X ω) with ⟨k, hk | hk⟩ <;> rw [hk]
  · simp [Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩]
  · simp

/-- Characterization of the complement `(oddParityEvent X)ᶜ` as `{ω | Even (X ω)}`. -/
@[grind =]
theorem mem_compl_oddParityEvent_iff {Ω : Type*} (X : Ω → ℕ) (ω : Ω) :
    ω ∈ (oddParityEvent X)ᶜ ↔ Even (X ω) := by
  rw [Set.mem_compl_iff, mem_oddParityEvent_iff, Nat.not_odd_iff_even]

/-- The `{0, 1}`-indicator of `oddParityEvent X` equals `oddParityIndicator (X ω)` pointwise. -/
theorem indicator_oddParityEvent_eq {Ω : Type*} (X : Ω → ℕ) (ω : Ω) :
    (oddParityEvent X).indicator (fun _ ↦ (1 : ℝ)) ω = oddParityIndicator (X ω) := by
  rcases Nat.even_or_odd' (X ω) with ⟨k, hk | hk⟩
  · rw [Set.indicator_of_notMem (by simp [hk, Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩]),
      hk, oddParityIndicator_two_mul]
  · rw [Set.indicator_of_mem (by simp [hk]), hk, oddParityIndicator_two_mul_add_one]

/-- Complement probability series for the odd-parity event of a Poisson random variable
`X ~ Po(a)` (`a ≥ 0`):
`P((oddParityEvent X)ᶜ) = ∑'_{k=0}^∞ P(X = 2k) = exp(-a) cosh(a) = (1/2)(1 + exp(-2a))`. -/
theorem prob_compl_oddParityEvent_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hX : HasLaw X (poissonMeasure (Real.toNNReal a)) P) :
    P.real (oddParityEvent X)ᶜ = (∑' k : ℕ, P.real {ω | X ω = 2 * k}) ∧
      (∑' k : ℕ, P.real {ω | X ω = 2 * k}) = Real.exp (-a) * Real.cosh a ∧
      Real.exp (-a) * Real.cosh a = (1 / 2 : ℝ) * (1 + Real.exp (-2 * a)) := by
  have heven := tsum_prob_even_of_hasLaw_poissonMeasure hX
  rw [Real.coe_toNNReal a ha] at heven
  refine ⟨?_, heven.1, heven.2⟩
  let S : Set ℕ := {n : ℕ | Even n}
  have hpre : (oddParityEvent X)ᶜ = X ⁻¹' S := by ext ω; simp [S]
  have hS_ind : S.indicator (fun _ ↦ (1 : ℝ)) = evenParityIndicator := by
    ext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [Set.indicator_of_mem (⟨k, two_mul k⟩ : 2 * k ∈ S), evenParityIndicator_two_mul]
    · have hm : 2 * k + 1 ∉ S := by simp [S, ← Nat.not_odd_iff_even]
      rw [Set.indicator_of_notMem hm, evenParityIndicator_two_mul_add_one]
  have hint := integral_evenParityIndicator_of_hasLaw_poissonMeasure
    (HasLaw.id (μ := poissonMeasure (Real.toNNReal a)))
  dsimp only [id_eq] at hint
  rw [← hS_ind, integral_indicator_const 1 .of_discrete, smul_eq_mul, mul_one,
    Real.coe_toNNReal a ha] at hint
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable .of_discrete,
    hX.map_eq, ← measureReal_def, hint, heven.1, heven.2]

/-- Odd-parity event probability for a Poisson random variable `X ~ Po(a)` (`a ≥ 0`):
`P(oddParityEvent X) = (1/2)(1 - exp(-2a))`. -/
theorem prob_oddParityEvent_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hX : HasLaw X (poissonMeasure (Real.toNNReal a)) P) :
    P.real (oddParityEvent X) = (1 / 2 : ℝ) * (1 - Real.exp (-2 * a)) := by
  have hpre : oddParityEvent X = X ⁻¹' oddParityEvent id := rfl
  have hS_ind : (oddParityEvent (id : ℕ → ℕ)).indicator (fun _ ↦ (1 : ℝ)) = oddParityIndicator :=
    funext (indicator_oddParityEvent_eq id)
  have hint := integral_oddParityIndicator_of_hasLaw_poissonMeasure
    (HasLaw.id (μ := poissonMeasure (Real.toNNReal a)))
  dsimp only [id_eq] at hint
  rw [← hS_ind, integral_indicator_const 1 .of_discrete, smul_eq_mul, mul_one,
    Real.coe_toNNReal a ha] at hint
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable .of_discrete,
    hX.map_eq, ← measureReal_def, hint]

private lemma iIndepSet_oddParityEvent {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Ω → ℕ} (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P) :
    (∀ j, MeasurableSet (oddParityEvent (X j))) ∧
      iIndepSet (fun j ↦ oddParityEvent (X j)) P := by
  have hA : ∀ j, MeasurableSet (oddParityEvent (X j)) :=
    fun j ↦ hX_meas j (.of_discrete : MeasurableSet {n : ℕ | oddParityIndicator n = 1})
  refine ⟨hA, (iIndepSet_iff_meas_biInter hA).mpr fun s ↦ ?_⟩
  exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_indep s
    (sets := fun _ ↦ {n : ℕ | oddParityIndicator n = 1}) (fun _ _ ↦ .of_discrete)

/-- For `m` independent measurable Poisson counts `N j ~ Po(a j)` (`a j ≥ 0`), the `k`-th
incompatible odd-parity event probability equals
`forwardPartitionProbs (fun j ↦ (1/2)(1 - exp(-2 a_j))) k`. -/
theorem prob_incompatibleEvents_oddParityEvent_castSucc {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℕ} {a : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (poissonMeasure (Real.toNNReal (a j))) P) (k : Fin m) :
    P.real (incompatibleEvents (fun j ↦ oddParityEvent (X j)) k.castSucc) =
      forwardPartitionProbs (fun j ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a j))) k := by
  obtain ⟨hA, hindA⟩ := iIndepSet_oddParityEvent hX_meas hX_indep
  rw [measureReal_incompatibleEvents_castSucc_of_iIndepSet hA hindA]
  congr 1; ext j
  exact prob_oddParityEvent_of_hasLaw_poissonMeasure (ha j) (hX_law j)

/-- For `m` independent measurable Poisson counts `N j ~ Po(a j)` (`a j ≥ 0`), the final
incompatible odd-parity event probability equals `∏_{j < m} (1/2)(1 + exp(-2 a_j))`. -/
theorem prob_incompatibleEvents_oddParityEvent_last {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℕ} {a : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (poissonMeasure (Real.toNNReal (a j))) P) :
    P.real (incompatibleEvents (fun j ↦ oddParityEvent (X j)) (Fin.last m)) =
      ∏ j : Fin m, ((1 / 2 : ℝ) * (1 + Real.exp (-2 * a j))) := by
  obtain ⟨hA, hindA⟩ := iIndepSet_oddParityEvent hX_meas hX_indep
  rw [measureReal_incompatibleEvents_last_of_iIndepSet hA hindA]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [prob_oddParityEvent_of_hasLaw_poissonMeasure (ha j) (hX_law j)]
  ring

end InhomogeneousPoisson

/-! ### Cumulative intensity inversion formula, Erratum 5, and strict-inequality characterization -/

section PoissonInversion

variable {m : ℕ}

/-- Cumulative Poisson intensity `a_j` recovered from a partition probability vector
`p : Fin (m + 1) → ℝ` via
`(1/2) * log ((1 - ∑_{k < j} p_k) / (1 - ∑_{k ≤ j} p_k - p_j))`. -/
def poissonCumulativeIntensity (p : Fin (m + 1) → ℝ) (j : Fin m) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((1 - ∑ k ∈ Finset.Iio j, p k.castSucc) /
      (1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc))

/-- Unfolding equation for `poissonCumulativeIntensity`. -/
theorem poissonCumulativeIntensity_def (p : Fin (m + 1) → ℝ) :
    poissonCumulativeIntensity p = fun j ↦ (1 / 2 : ℝ) * Real.log
      ((1 - ∑ k ∈ Finset.Iio j, p k.castSucc) /
        (1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc)) := rfl

@[simp, grind =]
theorem poissonCumulativeIntensity_apply (p : Fin (m + 1) → ℝ) (j : Fin m) :
    poissonCumulativeIntensity p j = (1 / 2 : ℝ) * Real.log
      ((1 - ∑ k ∈ Finset.Iio j, p k.castSucc) /
        (1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc)) := rfl

/-- Algebraic identity `1 - 2 * inverseIndepProbs (fun k ↦ p k.castSucc) j =
(1 - ∑_{k ≤ j} p_k - p_j) / (1 - ∑_{k < j} p_k)` whenever `1 - ∑_{k < j} p_k ≠ 0`. -/
theorem one_sub_two_mul_inverseIndepProbs {p : Fin (m + 1) → ℝ} {j : Fin m}
    (hnum : 1 - ∑ k ∈ Finset.Iio j, p k.castSucc ≠ 0) :
    1 - 2 * inverseIndepProbs (fun k ↦ p k.castSucc) j =
      (1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc) /
        (1 - ∑ k ∈ Finset.Iio j, p k.castSucc) := by
  rw [inverseIndepProbs_apply, finset_Iic_eq_insert_Iio j, Finset.sum_insert (by simp)]
  field_simp [hnum]; ring

/-- Tail-sum rewrite for the logarithm numerator: when `∑_{i=0}^m p_i = 1`,
`1 - ∑_{k < j} p_k = ∑_{i ≥ j} p_i`. -/
theorem one_sub_sum_Iio_eq_sum_Ici {p : Fin (m + 1) → ℝ}
    (hp_sum : ∑ i : Fin (m + 1), p i = 1) (j : Fin m) :
    1 - ∑ k ∈ Finset.Iio j, p k.castSucc = ∑ i ∈ Finset.Ici j.castSucc, p i := by
  have hmap : (Finset.Iio j).map Fin.castSuccEmb = Finset.Iio j.castSucc := by
    ext x; simp only [Finset.mem_map, Finset.mem_Iio, Fin.castSuccEmb_apply]
    refine ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ Fin.castSucc_lt_castSucc_iff.mpr hk, fun hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hx.trans (Fin.castSucc_lt_last j)))
    exact ⟨k, Fin.castSucc_lt_castSucc_iff.mp hx, rfl⟩
  have hpart : Disjoint (Finset.Iio j.castSucc) (Finset.Ici j.castSucc) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      not_lt_of_ge (Finset.mem_Ici.mp hx2) (Finset.mem_Iio.mp hx1)
  have hunion : Finset.Iio j.castSucc ∪ Finset.Ici j.castSucc = Finset.univ := by
    ext x; simp [lt_or_ge]
  have htot : (∑ i ∈ Finset.Iio j.castSucc, p i) + ∑ i ∈ Finset.Ici j.castSucc, p i = 1 := by
    rw [← Finset.sum_union hpart, hunion, hp_sum]
  have hsum_eq : ∑ k ∈ Finset.Iio j, p k.castSucc = ∑ i ∈ Finset.Iio j.castSucc, p i := by
    rw [← hmap, Finset.sum_map]; rfl
  linarith

/-- Tail-sum rewrite for the logarithm denominator: when `∑_{i=0}^m p_i = 1`,
`1 - (∑_{k ≤ j} p_k) - p_j = (∑_{i > j} p_i) - p_j`. -/
theorem one_sub_sum_Iic_sub_eq_sum_Ioi_sub {p : Fin (m + 1) → ℝ}
    (hp_sum : ∑ i : Fin (m + 1), p i = 1) (j : Fin m) :
    1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc =
      (∑ i ∈ Finset.Ioi j.castSucc, p i) - p j.castSucc := by
  have hIci : Finset.Ici j.castSucc = insert j.castSucc (Finset.Ioi j.castSucc) := by
    ext x; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi, le_iff_eq_or_lt, eq_comm]
  have h1 := one_sub_sum_Iio_eq_sum_Ici hp_sum j
  rw [hIci, Finset.sum_insert (by simp)] at h1
  rw [finset_Iic_eq_insert_Iio j, Finset.sum_insert (by simp)]; linarith

/-- Whenever `0 ≤ p_j` and the denominator `1 - (∑_{k ≤ j} p_k) - p_j` is strictly positive, the
ratio inside `poissonCumulativeIntensity p j` is at least `1`. -/
theorem one_le_poissonCumulativeIntensity_ratio {p : Fin (m + 1) → ℝ} {j : Fin m}
    (hpj : 0 ≤ p j.castSucc)
    (hden : 0 < 1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc) :
    1 ≤ (1 - ∑ k ∈ Finset.Iio j, p k.castSucc) /
      (1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc) := by
  refine (one_le_div hden).mpr ?_
  rw [finset_Iic_eq_insert_Iio j, Finset.sum_insert (by simp)]; linarith

/-- Nonnegativity `0 ≤ poissonCumulativeIntensity p j` whenever `0 ≤ p_j` and the denominator
`1 - (∑_{k ≤ j} p_k) - p_j` is strictly positive. -/
theorem poissonCumulativeIntensity_nonneg {p : Fin (m + 1) → ℝ} {j : Fin m}
    (hpj : 0 ≤ p j.castSucc)
    (hden : 0 < 1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc) :
    0 ≤ poissonCumulativeIntensity p j := by
  rw [poissonCumulativeIntensity_apply]
  exact mul_nonneg (by norm_num)
    (Real.log_nonneg (one_le_poissonCumulativeIntensity_ratio hpj hden))

/-- Sharpness witness for strictness of the denominator condition: for `m = 1` (`n = 2`), the
uniform probability vector `p = ![1 / 2, 1 / 2]` has strictly positive entries summing to `1`, is
monotone (`p 0 ≤ p 1`), and satisfies the non-strict inequality
`p j.castSucc ≤ ∑_{i > j} p_i`, yet no real parameter `a : Fin 1 → ℝ` and no Poisson random
variable `N ~ Po(r)` on any probability space can realize `p 0 = 1 / 2` via odd-parity indicator
events. -/
theorem erratum5_non_strict_denominator_no_poisson_intensity :
    let p : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    (∀ i, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧ Monotone p ∧
    (∀ j : Fin 1, p j.castSucc ≤ ∑ i ∈ Finset.Ioi j.castSucc, p i) ∧
    (¬ ∃ a : Fin 1 → ℝ,
      forwardPartitionProbs (fun j ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a j))) 0 = p 0) ∧
    (¬ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (N : Ω → ℕ) (r : ℝ≥0),
      HasLaw N (poissonMeasure r) P ∧ P.real (oddParityEvent N) = p 0) := by
  dsimp only
  refine ⟨by rw [Fin.forall_fin_two]; norm_num, by rw [Fin.sum_univ_two]; norm_num,
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by decide
    change (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) 0 ≤
      ∑ i ∈ Finset.Ioi (0 : Fin 2), ![(1 / 2 : ℝ), 1 / 2] i
    rw [hIoi, Finset.sum_singleton]; norm_num
  · rintro ⟨a, ha⟩; rw [forwardPartitionProbs_zero] at ha
    have hp0 : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) 0 = 1 / 2 := rfl
    rw [hp0] at ha; exact (Real.exp_pos (-2 * a 0)).ne' (by linear_combination -2 * ha)
  · rintro ⟨Ω, mΩ, P, N, r, hlaw, hprob⟩
    let x : ℝ := (r : ℝ)
    have hlaw' : HasLaw N (poissonMeasure (Real.toNNReal x)) P := by
      simpa only [x, Real.toNNReal_coe] using hlaw
    have hp := prob_oddParityEvent_of_hasLaw_poissonMeasure (a := x) r.2 hlaw'
    have hp0 : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) 0 = 1 / 2 := rfl
    rw [hp0, hp] at hprob; exact (Real.exp_pos (-2 * x)).ne' (by linear_combination -2 * hprob)

private lemma oddParityProb_poissonCumulativeIntensity {p : Fin (m + 1) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (m + 1), p i = 1)
    (hstrict : ∀ j : Fin m, p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i) (j : Fin m) :
    (1 / 2 : ℝ) * (1 - Real.exp (-2 * poissonCumulativeIntensity p j)) =
      inverseIndepProbs (fun k ↦ p k.castSucc) j := by
  let num : ℝ := 1 - ∑ k ∈ Finset.Iio j, p k.castSucc
  let den : ℝ := 1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc
  have hden_pos : 0 < den := by
    dsimp [den]; rw [one_sub_sum_Iic_sub_eq_sum_Ioi_sub hp_sum j]; linarith [hstrict j]
  have hnum_sub_den : num - den = 2 * p j.castSucc := by
    dsimp [num, den]; rw [finset_Iic_eq_insert_Iio j, Finset.sum_insert (by simp)]; ring
  have hnum_pos : 0 < num := by linarith [hp_nonneg j.castSucc]
  have hexp : Real.exp (-2 * poissonCumulativeIntensity p j) = den / num := by
    rw [poissonCumulativeIntensity_apply]
    change Real.exp (-2 * ((1 / 2 : ℝ) * Real.log (num / den))) = den / num
    rw [show -2 * ((1 / 2 : ℝ) * Real.log (num / den)) = -Real.log (num / den) by ring,
      ← Real.log_inv, inv_div, Real.exp_log (div_pos hden_pos hnum_pos)]
  rw [hexp, inverseIndepProbs_apply]
  change (1 / 2 : ℝ) * (1 - den / num) = p j.castSucc / num
  rw [show 1 - den / num = (num - den) / num by field_simp [hnum_pos.ne'], hnum_sub_den]; ring

private lemma poissonCumulativeIntensity_eq_of_forwardPartitionProbs {p : Fin (m + 1) → ℝ}
    (hp_sum : ∑ i : Fin (m + 1), p i = 1) {a : Fin m → ℝ}
    (hfwd : ∀ j : Fin m,
      forwardPartitionProbs (fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a k))) j = p j.castSucc) :
    (∀ j : Fin m, p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i) ∧
      a = poissonCumulativeIntensity p := by
  let q : Fin m → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a k))
  have hq_lt_half (k : Fin m) : q k < 1 / 2 := by dsimp [q]; linarith [Real.exp_pos (-2 * a k)]
  have hfwd_fun : forwardPartitionProbs q = fun j ↦ p j.castSucc := funext hfwd
  have hinv (j : Fin m) : q j = inverseIndepProbs (fun k ↦ p k.castSucc) j := by
    rw [← hfwd_fun, inverseIndepProbs_forwardPartitionProbs fun i _ ↦ by linarith [hq_lt_half i]]
  have hnum_pos (j : Fin m) : 0 < 1 - ∑ k ∈ Finset.Iio j, p k.castSucc := by
    rw [← hfwd_fun, one_sub_sum_Iio_forwardPartitionProbs]
    exact Finset.prod_pos fun k _ ↦ by linarith [hq_lt_half k]
  have hstrict : ∀ j : Fin m, p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i := fun j ↦ by
    have hlt := hq_lt_half j; rw [hinv j, inverseIndepProbs_apply] at hlt
    have hmul : 2 * p j.castSucc < 1 - ∑ k ∈ Finset.Iio j, p k.castSucc := by
      have := (div_lt_iff₀ (hnum_pos j)).mp hlt; linarith
    have hden_pos : 0 < 1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc := by
      rw [finset_Iic_eq_insert_Iio j, Finset.sum_insert (by simp)]; linarith
    rw [one_sub_sum_Iic_sub_eq_sum_Ioi_sub hp_sum j] at hden_pos; linarith
  refine ⟨hstrict, funext fun j ↦ ?_⟩
  let num : ℝ := 1 - ∑ k ∈ Finset.Iio j, p k.castSucc
  let den : ℝ := 1 - (∑ k ∈ Finset.Iic j, p k.castSucc) - p j.castSucc
  have hexp_neg : Real.exp (-2 * a j) = den / num := by
    rw [← show 1 - 2 * q j = Real.exp (-2 * a j) by dsimp [q]; ring, hinv j,
      one_sub_two_mul_inverseIndepProbs (hnum_pos j).ne']
  have hexp_pos : Real.exp (2 * a j) = num / den := by
    rw [← show (Real.exp (-2 * a j))⁻¹ = Real.exp (2 * a j) by rw [← Real.exp_neg]; ring_nf,
      hexp_neg, inv_div]
  have hlog := congrArg Real.log hexp_pos; rw [Real.log_exp] at hlog
  rw [poissonCumulativeIntensity_apply]; change a j = (1 / 2 : ℝ) * Real.log (num / den); linarith

private lemma poissonCumulativeIntensity_spec {p : Fin (m + 1) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (m + 1), p i = 1)
    (hstrict : ∀ j : Fin m, p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i) :
    (∀ j, 0 ≤ poissonCumulativeIntensity p j) ∧
      ∀ j : Fin m,
        forwardPartitionProbs
          (fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * poissonCumulativeIntensity p k))) j =
          p j.castSucc := by
  refine ⟨fun j ↦ poissonCumulativeIntensity_nonneg (hp_nonneg j.castSucc)
    (by rw [one_sub_sum_Iic_sub_eq_sum_Ioi_sub hp_sum j]; linarith [hstrict j]), fun j ↦ ?_⟩
  have hq : (fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * poissonCumulativeIntensity p k))) =
      inverseIndepProbs (fun k ↦ p k.castSucc) :=
    funext (oddParityProb_poissonCumulativeIntensity hp_nonneg hp_sum hstrict)
  have hpPre_sum : ∑ k : Fin m, p k.castSucc ≤ 1 := by
    have h := hp_sum; rw [Fin.sum_univ_castSucc] at h; linarith [hp_nonneg (Fin.last m)]
  rw [hq]
  exact forwardPartitionProbs_inverseIndepProbs (fun k ↦ hp_nonneg k.castSucc) hpPre_sum j

/-- **Necessary and sufficient condition for Poisson odd-parity cumulative intensity realization**:
for any probability vector `p : Fin (m + 1) → ℝ` (`∀ i, 0 ≤ p i` and `∑ i, p i = 1`), there exists
a nonnegative cumulative intensity vector `a : Fin m → ℝ` realizing `p` via
`forwardPartitionProbs (fun k ↦ (1/2)(1 - exp(-2 a_k)))` if and only if the strict tail-sum
inequality `p j.castSucc < ∑_{i > j} p_i` holds for every `j : Fin m`. -/
theorem exists_poissonCumulativeIntensity_iff {p : Fin (m + 1) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (m + 1), p i = 1) :
    (∃ a : Fin m → ℝ, (∀ j, 0 ≤ a j) ∧
      ∀ j : Fin m,
        forwardPartitionProbs (fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a k))) j = p j.castSucc) ↔
      ∀ j : Fin m, p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i :=
  ⟨fun ⟨_, _, hfwd⟩ ↦ (poissonCumulativeIntensity_eq_of_forwardPartitionProbs hp_sum hfwd).1,
    fun hstrict ↦ ⟨poissonCumulativeIntensity p,
      poissonCumulativeIntensity_spec hp_nonneg hp_sum hstrict⟩⟩

/-- When the strict tail-sum inequality holds, `poissonCumulativeIntensity p` is the **unique**
nonnegative cumulative intensity vector realizing `p`. -/
theorem existsUnique_poissonCumulativeIntensity {p : Fin (m + 1) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (m + 1), p i = 1)
    (hstrict : ∀ j : Fin m, p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i) :
    ∃! a : Fin m → ℝ, (∀ j, 0 ≤ a j) ∧
      ∀ j : Fin m,
        forwardPartitionProbs (fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a k))) j = p j.castSucc :=
  ⟨poissonCumulativeIntensity p, poissonCumulativeIntensity_spec hp_nonneg hp_sum hstrict,
    fun _ ha ↦ (poissonCumulativeIntensity_eq_of_forwardPartitionProbs hp_sum ha.2).2⟩

/-- Repaired monotone-ranking sufficiency: if `p : Fin (r + 2) → ℝ` has nonnegative entries, is
monotone nondecreasing (`p_0 ≤ p_1 ≤ ⋯ ≤ p_{r+1}`), and satisfies strict inequality at the final
step `p_r < p_{r+1}`, then `p j.castSucc < ∑_{i > j} p_i` holds for every `j : Fin (r + 1)`. -/
theorem lt_sum_Ioi_of_monotone_of_lt_last {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_mono : Monotone p)
    (hp_top : p (Fin.last r).castSucc < p (Fin.last (r + 1))) (j : Fin (r + 1)) :
    p j.castSucc < ∑ i ∈ Finset.Ioi j.castSucc, p i := by
  have hp_last_pos : 0 < p (Fin.last (r + 1)) := lt_of_le_of_lt (hp_nonneg _) hp_top
  by_cases hj : j = Fin.last r
  · subst hj
    exact lt_of_lt_of_le hp_top (Finset.single_le_sum (fun i _ ↦ hp_nonneg i)
      (Finset.mem_Ioi.mpr (Fin.castSucc_lt_last (Fin.last r))))
  · have hsucc_mem : j.succ ∈ Finset.Ioi j.castSucc := Finset.mem_Ioi.mpr j.castSucc_lt_succ
    have hlast_mem : Fin.last (r + 1) ∈ Finset.Ioi j.castSucc :=
      Finset.mem_Ioi.mpr (Fin.castSucc_lt_last j)
    have hne : j.succ ≠ Fin.last (r + 1) := fun heq ↦ by
      have hval := congrArg Fin.val heq
      have hj_lt := j.2
      simp only [Fin.val_succ, Fin.val_last] at hval
      exact hj (Fin.ext (by simp only [Fin.val_last]; omega))
    have hpair_sub : ({j.succ, Fin.last (r + 1)} : Finset (Fin (r + 2))) ⊆
        Finset.Ioi j.castSucc := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hsucc_mem
      · rw [Finset.mem_singleton.mp hx']; exact hlast_mem
    have hsum_ge : p j.succ + p (Fin.last (r + 1)) ≤ ∑ i ∈ Finset.Ioi j.castSucc, p i := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun i _ _ ↦ hp_nonneg i
    linarith [hp_mono j.castSucc_le_succ]

/-- Any monotone probability vector `p : Fin (r + 2) → ℝ` with strict final step
`p_r < p_{r+1}` admits a unique nonnegative cumulative Poisson intensity vector realizing `p`. -/
theorem existsUnique_poissonCumulativeIntensity_of_monotone {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin (r + 2), p i = 1)
    (hp_mono : Monotone p) (hp_top : p (Fin.last r).castSucc < p (Fin.last (r + 1))) :
    ∃! a : Fin (r + 1) → ℝ, (∀ j, 0 ≤ a j) ∧
      ∀ j : Fin (r + 1),
        forwardPartitionProbs (fun k ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * a k))) j = p j.castSucc :=
  existsUnique_poissonCumulativeIntensity hp_nonneg hp_sum
    (lt_sum_Ioi_of_monotone_of_lt_last hp_nonneg hp_mono hp_top)

end PoissonInversion

/-! ### Multi-process inhomogeneous Poisson realization and concrete `m = 2` (`n = 3`) witness -/

section RealizationAndWitness

private lemma toNNReal_ofReal_eq (x : ℝ) : (ENNReal.ofReal x).toNNReal = x.toNNReal := by
  rw [ENNReal.ofReal, ENNReal.toNNReal_coe]

/-- Canonical construction of `m` mutually independent inhomogeneous Poisson counting processes on
the product random-measure space `Fin m → Measure ℝ≥0` under
`Measure.pi (fun j ↦ (inhomogeneousPoissonIntensity (rate j)).poissonLaw)`. -/
theorem exists_inhomogeneousPoissonProcess_family {m : ℕ} {rate : Fin m → ℝ≥0 → ℝ}
    (hrate_meas : ∀ j, Measurable (rate j))
    (hrate_nonneg : ∀ j s, 0 ≤ rate j s)
    (hrate_int : ∀ j (t : ℝ≥0),
      IntervalIntegrable (fun τ : ℝ ↦ rate j τ.toNNReal) volume 0 (t : ℝ)) :
    have _ : ∀ j, IsLocallyFiniteMeasure (inhomogeneousPoissonIntensity (rate j)) :=
      fun j ↦ isLocallyFiniteMeasure_inhomogeneousPoissonIntensity
        (hrate_meas j) (hrate_nonneg j) (hrate_int j)
    let P : Measure (Fin m → Measure ℝ≥0) :=
      Measure.pi (fun j ↦ (inhomogeneousPoissonIntensity (rate j)).poissonLaw)
    let N : Fin m → ℝ≥0 → (Fin m → Measure ℝ≥0) → ℕ :=
      fun j t ω ↦ ⌊(ω j (Set.Ioc 0 t)).toNNReal⌋₊
    IsProbabilityMeasure P ∧
    (∀ j, IsInhomogeneousPoissonProcess (N j) (rate j) P) ∧
    (∀ j ω, N j 0 ω = 0) ∧
    (∀ t, iIndepFun (fun j ω ↦ N j t ω) P) ∧
    (∀ t (k : Fin m),
      P.real (incompatibleEvents (fun j ↦ oddParityEvent (N j t)) k.castSucc) =
        forwardPartitionProbs
          (fun j ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * cumulativeIntensity (rate j) t))) k) := by
  intro _ P N
  have hPi_coord (j : Fin m) :
      TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ ω j)
        (inhomogeneousPoissonIntensity (rate j)) :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _).of_identDistrib
      (measurable_pi_apply j)
      { aemeasurable_fst := aemeasurable_id
        aemeasurable_snd := (measurable_pi_apply j).aemeasurable
        map_eq := by rw [Measure.map_id, (measurePreserving_eval _ j).map_eq] }
  have hN_proc (j : Fin m) : IsInhomogeneousPoissonProcess (N j) (rate j) P :=
    { rate_nonneg := hrate_nonneg j
      rate_intervalIntegrable := hrate_int j
      hasIndepIncrements := (hPi_coord j).hasIndepIncrements_nat_count
      measurable := (hPi_coord j).measurable_nat_count
      ae_zero := .of_forall fun _ ↦ by simp [N]
      ae_monotone := (hPi_coord j).ae_monotone_nat_count
      hasLaw_sub := fun {s u} hsu ↦ by
        have hlaw := (hPi_coord j).hasLaw_nat_count_sub hsu
        rw [inhomogeneousPoissonIntensity_Ioc (hrate_meas j) (hrate_nonneg j) (hrate_int j) hsu,
          toNNReal_ofReal_eq] at hlaw
        exact hlaw }
  have hind_N (t : ℝ≥0) : iIndepFun (fun j ω ↦ N j t ω) P :=
    (iIndepFun_pi (X := fun _ (μ : Measure ℝ≥0) ↦ μ) (fun _ ↦ aemeasurable_id)).comp
      (fun _ (μ : Measure ℝ≥0) ↦ ⌊(μ (Set.Ioc 0 t)).toNNReal⌋₊)
      (fun _ ↦ (Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
  refine ⟨inferInstance, hN_proc, fun _ _ ↦ by simp [N], hind_N, fun t k ↦ ?_⟩
  exact prob_incompatibleEvents_oddParityEvent_castSucc
    (fun j ↦ cumulativeIntensity_nonneg (hrate_nonneg j) t)
    (fun j ↦ (hN_proc j).measurable t) (hind_N t) (fun j ↦ (hN_proc j).hasLaw_eval t) k

/-- Concrete time-dependent target probability vector `p(t) : Fin 3 → ℝ` for `m = 2` (`n = 3`),
given by `![t / (6(1 + t)), t / (3(1 + t)), (2 + t) / (2(1 + t))]`. -/
def concreteVariableStructureProbs (t : ℝ≥0) : Fin 3 → ℝ :=
  ![(t : ℝ) / (6 * (1 + (t : ℝ))), (t : ℝ) / (3 * (1 + (t : ℝ))),
    (2 + (t : ℝ)) / (2 * (1 + (t : ℝ)))]

/-- Unfolding equation for `concreteVariableStructureProbs`. -/
theorem concreteVariableStructureProbs_def (t : ℝ≥0) :
    concreteVariableStructureProbs t = ![(t : ℝ) / (6 * (1 + (t : ℝ))),
      (t : ℝ) / (3 * (1 + (t : ℝ))), (2 + (t : ℝ)) / (2 * (1 + (t : ℝ)))] := rfl

@[simp, grind =] theorem concreteVariableStructureProbs_zero (t : ℝ≥0) :
    concreteVariableStructureProbs t 0 = (t : ℝ) / (6 * (1 + (t : ℝ))) := rfl

@[simp, grind =] theorem concreteVariableStructureProbs_one (t : ℝ≥0) :
    concreteVariableStructureProbs t 1 = (t : ℝ) / (3 * (1 + (t : ℝ))) := rfl

@[simp, grind =] theorem concreteVariableStructureProbs_two (t : ℝ≥0) :
    concreteVariableStructureProbs t 2 = (2 + (t : ℝ)) / (2 * (1 + (t : ℝ))) := rfl

/-- Concrete genuinely time-varying (inhomogeneous) Poisson intensities `rate : Fin 2 → ℝ≥0 → ℝ`
realizing `concreteVariableStructureProbs` via odd-parity incompatible events. -/
def concreteVariableStructureRates : Fin 2 → ℝ≥0 → ℝ :=
  ![fun τ ↦ 1 / (2 * (1 + (τ : ℝ)) * (3 + 2 * (τ : ℝ))),
    fun τ ↦ 12 / ((6 + 5 * (τ : ℝ)) * (6 + (τ : ℝ)))]

/-- Unfolding equation for `concreteVariableStructureRates`. -/
theorem concreteVariableStructureRates_def :
    concreteVariableStructureRates =
      ![fun (τ : ℝ≥0) ↦ 1 / (2 * (1 + (τ : ℝ)) * (3 + 2 * (τ : ℝ))),
        fun (τ : ℝ≥0) ↦ 12 / ((6 + 5 * (τ : ℝ)) * (6 + (τ : ℝ)))] := rfl

@[simp, grind =] theorem concreteVariableStructureRates_zero (τ : ℝ≥0) :
    concreteVariableStructureRates 0 τ = 1 / (2 * (1 + (τ : ℝ)) * (3 + 2 * (τ : ℝ))) := rfl

@[simp, grind =] theorem concreteVariableStructureRates_one (τ : ℝ≥0) :
    concreteVariableStructureRates 1 τ = 12 / ((6 + 5 * (τ : ℝ)) * (6 + (τ : ℝ))) := rfl

private lemma integral_half_log_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (t : ℝ≥0) :
    ∫ τ in (0 : ℝ)..(t : ℝ), ((1 / 2 : ℝ) * (a * (b - c)) / ((a + b * τ) * (a + c * τ))) =
      (1 / 2 : ℝ) * Real.log ((a + b * (t : ℝ)) / (a + c * (t : ℝ))) := by
  have ht0 : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
  let F : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Real.log (a + b * x) - Real.log (a + c * x))
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (a * (b - c)) / ((a + b * x) * (a + c * x))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ), HasDerivAt F (f x) x := fun x hx ↦ by
    have hx0 : 0 ≤ x := (Set.uIcc_of_le ht0 ▸ hx).1
    have h1 : 0 < a + b * x := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hx0)
    have h2 : 0 < a + c * x := add_pos_of_pos_of_nonneg ha (mul_nonneg hc hx0)
    have hd1 : HasDerivAt (fun y : ℝ ↦ a + b * y) b x := by
      simpa using (hasDerivAt_id x).const_mul b |>.const_add a
    have hd2 : HasDerivAt (fun y : ℝ ↦ a + c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c |>.const_add a
    convert ((hd1.log h1.ne').sub (hd2.log h2.ne')).const_mul (1 / 2 : ℝ) using 1
    dsimp [f]; field_simp [h1.ne', h2.ne']; ring
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) (t : ℝ)) := fun x hx ↦ by
    have hx0 : 0 ≤ x := (Set.uIcc_of_le ht0 ▸ hx).1
    have h1 : 0 < a + b * x := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hx0)
    have h2 : 0 < a + c * x := add_pos_of_pos_of_nonneg ha (mul_nonneg hc hx0)
    have hden : ContinuousAt (fun y : ℝ ↦ (a + b * y) * (a + c * y)) x := by fun_prop
    exact (continuousAt_const.div hden (mul_pos h1 h2).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    show F 0 = 0 by simp [F], sub_zero]; dsimp [F]
  rw [← Real.log_div (add_pos_of_pos_of_nonneg ha (mul_nonneg hb ht0)).ne'
    (add_pos_of_pos_of_nonneg ha (mul_nonneg hc ht0)).ne']

private lemma cumulativeIntensity_concrete_zero (t : ℝ≥0) :
    cumulativeIntensity (concreteVariableStructureRates 0) t =
      poissonCumulativeIntensity (concreteVariableStructureProbs t) 0 := by
  have ht0 : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hint_eq : ∫ τ in (0 : ℝ)..(t : ℝ), concreteVariableStructureRates 0 τ.toNNReal =
      ∫ τ in (0 : ℝ)..(t : ℝ), ((1 / 2 : ℝ) * (3 * (3 - 2)) / ((3 + 3 * τ) * (3 + 2 * τ))) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [concreteVariableStructureRates_zero, Real.coe_toNNReal τ (Set.uIcc_of_le ht0 ▸ hτ).1]
      field_simp; ring
  rw [cumulativeIntensity_apply, hint_eq,
    integral_half_log_ratio (by norm_num) (by norm_num) (by norm_num) t,
    poissonCumulativeIntensity_apply, show Finset.Iio (0 : Fin 2) = ∅ by ext x; simp,
    show Finset.Iic (0 : Fin 2) = {0} by decide, Finset.sum_empty, sub_zero, Finset.sum_singleton]
  have hden : 1 - concreteVariableStructureProbs t 0 - concreteVariableStructureProbs t 0 =
      (3 + 2 * (t : ℝ)) / (3 * (1 + (t : ℝ))) := by
    simp only [concreteVariableStructureProbs_zero]; field_simp; ring
  change (1 / 2 : ℝ) * Real.log ((3 + 3 * (t : ℝ)) / (3 + 2 * (t : ℝ))) =
    (1 / 2 : ℝ) * Real.log
      (1 / (1 - concreteVariableStructureProbs t 0 - concreteVariableStructureProbs t 0))
  rw [hden]; congr 2; field_simp

private lemma cumulativeIntensity_concrete_one (t : ℝ≥0) :
    cumulativeIntensity (concreteVariableStructureRates 1) t =
      poissonCumulativeIntensity (concreteVariableStructureProbs t) 1 := by
  have ht0 : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hint_eq : ∫ τ in (0 : ℝ)..(t : ℝ), concreteVariableStructureRates 1 τ.toNNReal =
      ∫ τ in (0 : ℝ)..(t : ℝ), ((1 / 2 : ℝ) * (6 * (5 - 1)) / ((6 + 5 * τ) * (6 + 1 * τ))) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [concreteVariableStructureRates_one, Real.coe_toNNReal τ (Set.uIcc_of_le ht0 ▸ hτ).1,
        one_mul]
      field_simp; ring
  rw [cumulativeIntensity_apply, hint_eq,
    integral_half_log_ratio (by norm_num) (by norm_num) (by norm_num) t,
    poissonCumulativeIntensity_apply, show Finset.Iio (1 : Fin 2) = {0} by decide,
    show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hnum : 1 - concreteVariableStructureProbs t 0 =
      (6 + 5 * (t : ℝ)) / (6 * (1 + (t : ℝ))) := by
    simp only [concreteVariableStructureProbs_zero]; field_simp; ring
  have hden : 1 - (concreteVariableStructureProbs t 0 + concreteVariableStructureProbs t 1) -
      concreteVariableStructureProbs t 1 = (6 + (t : ℝ)) / (6 * (1 + (t : ℝ))) := by
    simp only [concreteVariableStructureProbs_zero, concreteVariableStructureProbs_one]
    field_simp; ring
  change (1 / 2 : ℝ) * Real.log ((6 + 5 * (t : ℝ)) / (6 + 1 * (t : ℝ))) =
    (1 / 2 : ℝ) * Real.log ((1 - concreteVariableStructureProbs t 0) /
      (1 - (concreteVariableStructureProbs t 0 + concreteVariableStructureProbs t 1) -
        concreteVariableStructureProbs t 1))
  rw [one_mul, hnum, hden]; congr 2; field_simp

/-- Concrete end-to-end non-vacuity realization on `Fin 2 → Measure ℝ≥0`:
the time-dependent distribution `concreteVariableStructureProbs t` (`m = 2`, `n = 3`) is monotone
with strict top step `p_1(t) < p_2(t)` at every `t : ℝ≥0`, and is realized at every time `t` and
every state `i : Fin 3` by the incompatible odd-parity events of two independent inhomogeneous
Poisson processes with strictly positive non-constant intensities
`concreteVariableStructureRates`. -/
theorem concrete_variable_structure_poisson_realization :
    ∃ (P : Measure (Fin 2 → Measure ℝ≥0)) (_ : IsProbabilityMeasure P)
      (N : Fin 2 → ℝ≥0 → (Fin 2 → Measure ℝ≥0) → ℕ),
      (∀ t : ℝ≥0, (∀ i, 0 ≤ concreteVariableStructureProbs t i) ∧
        ∑ i : Fin 3, concreteVariableStructureProbs t i = 1 ∧
        Monotone (concreteVariableStructureProbs t) ∧
        concreteVariableStructureProbs t 1 < concreteVariableStructureProbs t 2) ∧
      (∀ j : Fin 2, (∀ τ, 0 < concreteVariableStructureRates j τ) ∧
        concreteVariableStructureRates j 0 ≠ concreteVariableStructureRates j 1 ∧
        IsInhomogeneousPoissonProcess (N j) (concreteVariableStructureRates j) P) ∧
      (∀ t : ℝ≥0, iIndepFun (fun j ω ↦ N j t ω) P) ∧
      ∀ (t : ℝ≥0) (i : Fin 3),
        P.real (incompatibleEvents (fun j ↦ oddParityEvent (N j t)) i) =
          concreteVariableStructureProbs t i := by
  have hrate_pos (j : Fin 2) (τ : ℝ≥0) : 0 < concreteVariableStructureRates j τ := by
    have : 0 ≤ (τ : ℝ) := τ.2; fin_cases j <;> dsimp [concreteVariableStructureRates] <;> positivity
  have hrate_nonconst (j : Fin 2) :
      concreteVariableStructureRates j 0 ≠ concreteVariableStructureRates j 1 := by
    fin_cases j <;> dsimp [concreteVariableStructureRates] <;> norm_num
  have hrate_cont (j : Fin 2) : Continuous (concreteVariableStructureRates j) := by
    fin_cases j <;> dsimp [concreteVariableStructureRates] <;>
      exact Continuous.div continuous_const (by fun_prop) fun τ ↦ by
        have : 0 ≤ (τ : ℝ) := τ.2; positivity
  have hrate_meas : ∀ j : Fin 2, Measurable (concreteVariableStructureRates j) :=
    fun j ↦ (hrate_cont j).measurable
  have hrate_nonneg : ∀ (j : Fin 2) (s : ℝ≥0), 0 ≤ concreteVariableStructureRates j s :=
    fun j s ↦ (hrate_pos j s).le
  have hrate_int : ∀ (j : Fin 2) (t : ℝ≥0), IntervalIntegrable
      (fun τ : ℝ ↦ concreteVariableStructureRates j τ.toNNReal) volume 0 (t : ℝ) :=
    fun j t ↦ ((hrate_cont j).comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)
  have hp_props (t : ℝ≥0) : (∀ i, 0 ≤ concreteVariableStructureProbs t i) ∧
      ∑ i : Fin 3, concreteVariableStructureProbs t i = 1 ∧
      Monotone (concreteVariableStructureProbs t) ∧
      concreteVariableStructureProbs t 1 < concreteVariableStructureProbs t 2 := by
    have ht0 : 0 ≤ (t : ℝ) := t.2
    have h01 : concreteVariableStructureProbs t 0 ≤ concreteVariableStructureProbs t 1 := by
      simp only [concreteVariableStructureProbs_zero, concreteVariableStructureProbs_one]
      have : (t : ℝ) / (3 * (1 + (t : ℝ))) - (t : ℝ) / (6 * (1 + (t : ℝ))) =
          (t : ℝ) / (6 * (1 + (t : ℝ))) := by field_simp; ring
      linarith [show 0 ≤ (t : ℝ) / (6 * (1 + (t : ℝ))) by positivity]
    have h12 : concreteVariableStructureProbs t 1 < concreteVariableStructureProbs t 2 := by
      simp only [concreteVariableStructureProbs_one, concreteVariableStructureProbs_two]
      have : (2 + (t : ℝ)) / (2 * (1 + (t : ℝ))) - (t : ℝ) / (3 * (1 + (t : ℝ))) =
          (6 + (t : ℝ)) / (6 * (1 + (t : ℝ))) := by field_simp; ring
      linarith [show 0 < (6 + (t : ℝ)) / (6 * (1 + (t : ℝ))) by positivity]
    refine ⟨fun i ↦ by fin_cases i <;> dsimp [concreteVariableStructureProbs] <;> positivity,
      by rw [Fin.sum_univ_three]; dsimp [concreteVariableStructureProbs]; field_simp; ring,
      fun i k hik ↦ ?_, h12⟩
    fin_cases i <;> fin_cases k <;>
      first | exact le_rfl | exact h01 | exact h12.le | exact h01.trans h12.le |
        exact absurd hik (by decide)
  rcases exists_inhomogeneousPoissonProcess_family hrate_meas hrate_nonneg hrate_int with
    ⟨hP_prob, hN_proc, _, hind_N, hprob_cast⟩
  have _ : ∀ j : Fin 2,
      IsLocallyFiniteMeasure (inhomogeneousPoissonIntensity (concreteVariableStructureRates j)) :=
    fun j ↦ isLocallyFiniteMeasure_inhomogeneousPoissonIntensity
      (hrate_meas j) (hrate_nonneg j) (hrate_int j)
  refine ⟨_, hP_prob, _, hp_props, fun j ↦ ⟨hrate_pos j, hrate_nonconst j, hN_proc j⟩,
    hind_N, fun t ↦ ?_⟩
  have ha_eq (j : Fin 2) : cumulativeIntensity (concreteVariableStructureRates j) t =
      poissonCumulativeIntensity (concreteVariableStructureProbs t) j := by
    fin_cases j; · exact cumulativeIntensity_concrete_zero t
    · exact cumulativeIntensity_concrete_one t
  have hstrict := lt_sum_Ioi_of_monotone_of_lt_last (hp_props t).1 (hp_props t).2.2.1
    (hp_props t).2.2.2
  have hfwd_cast (k : Fin 2) :
      (Measure.pi fun j ↦
        (inhomogeneousPoissonIntensity (concreteVariableStructureRates j)).poissonLaw).real
        (incompatibleEvents (fun j ↦
          oddParityEvent (fun ω : Fin 2 → Measure ℝ≥0 ↦ ⌊(ω j (Set.Ioc 0 t)).toNNReal⌋₊))
          k.castSucc) = concreteVariableStructureProbs t k.castSucc := by
    rw [hprob_cast t k, show (fun j ↦ (1 / 2 : ℝ) *
        (1 - Real.exp (-2 * cumulativeIntensity (concreteVariableStructureRates j) t))) =
      inverseIndepProbs (fun j ↦ concreteVariableStructureProbs t j.castSucc) from funext fun j ↦ by
        rw [ha_eq j]
        exact oddParityProb_poissonCumulativeIntensity (hp_props t).1 (hp_props t).2.1 hstrict j]
    have hpPre_sum : ∑ j : Fin 2, concreteVariableStructureProbs t j.castSucc ≤ 1 := by
      have h := (hp_props t).2.1; rw [Fin.sum_univ_castSucc] at h
      linarith [(hp_props t).1 (Fin.last 2)]
    exact forwardPartitionProbs_inverseIndepProbs (fun j ↦ (hp_props t).1 j.castSucc) hpPre_sum k
  refine Fin.lastCases ?_ (fun k ↦ hfwd_cast k)
  have hA_meas : ∀ j : Fin 2, MeasurableSet
      (oddParityEvent (fun ω : Fin 2 → Measure ℝ≥0 ↦ ⌊(ω j (Set.Ioc 0 t)).toNNReal⌋₊)) := fun j ↦
    ((hN_proc j).measurable t) (.of_discrete : MeasurableSet {n : ℕ | oddParityIndicator n = 1})
  rw [measureReal_incompatibleEvents_last hA_meas]; simp_rw [hfwd_cast]
  have hsum := (hp_props t).2.1; rw [Fin.sum_univ_castSucc] at hsum; linarith

end RealizationAndWitness

end Papers.arxiv_2402_02493

end
end
