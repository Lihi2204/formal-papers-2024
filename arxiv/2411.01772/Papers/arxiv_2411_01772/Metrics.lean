module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilan Shen, Boyang Li, Xi Zhang, "Joint
   optimization for production operations considering reworking", arXiv:2411.01772,
   https://arxiv.org/abs/2411.01772v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Papers.arxiv_2411_01772.Model

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Performance Metrics (IGD, Hypervolume, RPD) and Random-Key Encoding/Decoding

Formalizes Appendices J (`D3`) and K (`F`) of *Joint optimization for production operations
considering reworking* (`arXiv:2411.01772v1`):

1. **Multiobjective normalization and evaluation metrics (`Appendix J`, equation prefix `D3`)**:
   - `normalizedObj`: min–max objective normalization `(Obj_i - Obj_{i,min}) / (Obj_{i,max} -
     Obj_{i,min})` reusing `Multiobjective.minMaxScale`.
   - `igdMetric`: Inverted Generational Distance `(1 / |P^*|) ∑_{p ∈ P^*} dist(p, P)` over any
     `[PseudoMetricSpace E]`, with nonnegativity, zero-characterization `igdMetric_eq_zero_iff`,
     and monotonicity `igdMetric_mono_left`.
   - `hvMetric`: normalized hypervolume `HV` with reference point `(1, …, 1)` reusing
     `Multiobjective.hypervolume`, with nonnegativity, Pareto-front invariance, `[0, 1]` unit-box
     bound, and dominance monotonicity.
   - `rpdMetric`: Relative Percentage Deviation `100 * (Obj_method - Obj_best) / Obj_best`.
2. **Random-key individual encoding and decoding (`Appendix K`, equation prefix `F`)**:
   - `RandomKeyIndividual`: 5-part chromosome `(jobKeys, ζ, ψ, Thr^r, n^u)`.
   - `assignedMachine`, `orderKey`, `decodeMachineJobs`: extracts machine assignment from the
     integer part and sorts per-machine job sequences in ascending order of fractional keys.
   - Partition, deduplication, and sortedness theorems (`mem_decodeMachineJobs_iff`,
     `nodup_decodeMachineJobs`, `pairwise_decodeMachineJobs`, `sum_length_decodeMachineJobs`),
     plus a concrete 6-job, 4-machine witness matching `benchmarkSchedule6x4`.

## Main declarations

- `Papers.arxiv_2411_01772.normalizedObj`, `Papers.arxiv_2411_01772.igdMetric`,
  `Papers.arxiv_2411_01772.hvMetric`, `Papers.arxiv_2411_01772.rpdMetric`.
- `Papers.arxiv_2411_01772.RandomKeyIndividual`,
  `Papers.arxiv_2411_01772.RandomKeyIndividual.assignedMachine`,
  `Papers.arxiv_2411_01772.RandomKeyIndividual.orderKey`,
  `Papers.arxiv_2411_01772.RandomKeyIndividual.decodeMachineJobs`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_01772

open scoped BigOperators

/-! ### Multiobjective Normalization and Performance Metrics (`Appendix J` / `D3`) -/

/-- Min–max objective normalization `(Obj_i - Obj_{i,min}) / (Obj_{i,max} - Obj_{i,min})`,
delegating directly to `Multiobjective.minMaxScale`. -/
def normalizedObj {ι : Type*} (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (z : ι → ℝ) (i : ι) : ℝ :=
  Multiobjective.minMaxScale Y hY z i

lemma normalizedObj_def {ι : Type*} (Y : Finset (ι → ℝ)) (hY : Y.Nonempty) (z : ι → ℝ)
    (i : ι) :
    normalizedObj Y hY z i = Multiobjective.minMaxScale Y hY z i := rfl

lemma normalizedObj_mem_Icc {ι : Type*} {Y : Finset (ι → ℝ)} (hY : Y.Nonempty) {y : ι → ℝ}
    (hy : y ∈ Y) (i : ι) : normalizedObj Y hY y i ∈ Set.Icc 0 1 :=
  ⟨Multiobjective.minMaxScale_nonneg hY hy i, Multiobjective.minMaxScale_le_one hY hy i⟩

lemma isEfficient_normalizedObj_iff {U ι : Type*} {Y : Finset (ι → ℝ)} (hY : Y.Nonempty)
    {S : Set U} {J : U → ι → ℝ} (hSY : ∀ u ∈ S, J u ∈ Y) {uStar : U} :
    Multiobjective.IsEfficient S (fun u ↦ normalizedObj Y hY (J u)) uStar ↔
      Multiobjective.IsEfficient S J uStar :=
  Multiobjective.isEfficient_minMaxScale_iff hY hSY

/-- Inverted Generational Distance `IGD(P, P*) = (1 / |P*|) ∑_{p ∈ P*} dist(p, P)`. -/
def igdMetric {E : Type*} [PseudoMetricSpace E] (P PStar : Finset E) : ℝ :=
  (∑ p ∈ PStar, Metric.infDist p (P : Set E)) / (PStar.card : ℝ)

lemma igdMetric_def {E : Type*} [PseudoMetricSpace E] (P PStar : Finset E) :
    igdMetric P PStar = (∑ p ∈ PStar, Metric.infDist p (P : Set E)) / (PStar.card : ℝ) := rfl

lemma igdMetric_nonneg {E : Type*} [PseudoMetricSpace E] (P PStar : Finset E) :
    0 ≤ igdMetric P PStar := by
  rw [igdMetric_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg) (Nat.cast_nonneg _)

lemma igdMetric_mono_left {E : Type*} [PseudoMetricSpace E] {P₁ P₂ : Finset E}
    (hP₁ : P₁.Nonempty) (hsub : P₁ ⊆ P₂) (PStar : Finset E) :
    igdMetric P₂ PStar ≤ igdMetric P₁ PStar := by
  rw [igdMetric_def, igdMetric_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact Metric.infDist_le_infDist_of_subset (Finset.coe_subset.mpr hsub)
    (Finset.coe_nonempty.mpr hP₁)

lemma igdMetric_eq_zero_iff {E : Type*} [MetricSpace E] {P PStar : Finset E}
    (hP : P.Nonempty) (hStar : PStar.Nonempty) :
    igdMetric P PStar = 0 ↔ (PStar : Set E) ⊆ (P : Set E) := by
  rw [igdMetric_def, div_eq_zero_iff]
  have hcard : (PStar.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hStar.card_pos.ne'
  simp only [hcard, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Metric.infDist_nonneg)]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hzero := h p (Finset.mem_coe.mp hp)
    exact (P.finite_toSet.isClosed.mem_iff_infDist_zero
      (Finset.coe_nonempty.mpr hP)).mpr hzero
  · exact (P.finite_toSet.isClosed.mem_iff_infDist_zero
      (Finset.coe_nonempty.mpr hP)).mp (h hp)

/-- Hypervolume metric `HV` on `[0, 1]^ι` with reference point `(1, …, 1)`, delegating to
`Multiobjective.hypervolume`. -/
def hvMetric {ι : Type*} [Fintype ι] (S : Finset (ι → ℝ)) : ℝ :=
  Multiobjective.hypervolume S (fun _ ↦ 1)

lemma hvMetric_def {ι : Type*} [Fintype ι] (S : Finset (ι → ℝ)) :
    hvMetric S = Multiobjective.hypervolume S (fun _ ↦ 1) := rfl

lemma hvMetric_nonneg {ι : Type*} [Fintype ι] (S : Finset (ι → ℝ)) :
    0 ≤ hvMetric S :=
  Multiobjective.hypervolume_nonneg S (fun _ ↦ 1)

lemma hvMetric_paretoFront_eq {U ι : Type*} [Fintype ι] (S : Finset U) (J : U → ι → ℝ) :
    hvMetric (Multiobjective.paretoFrontFinset S J) =
      hvMetric (Multiobjective.objImageFinset S J) := by
  rw [hvMetric_def, hvMetric_def, Multiobjective.hypervolume_paretoFrontFinset]

lemma hvMetric_le_of_forall_exists_le {ι : Type*} [Fintype ι] {S₁ S₂ : Finset (ι → ℝ)}
    (h : ∀ y₁ ∈ S₁, ∃ y₂ ∈ S₂, y₂ ≤ y₁) :
    hvMetric S₁ ≤ hvMetric S₂ :=
  Multiobjective.hypervolume_le_of_forall_exists_le h (fun _ ↦ 1)

lemma hvMetric_le_one_of_nonneg {ι : Type*} [Fintype ι] {S : Finset (ι → ℝ)}
    (h0 : ∀ y ∈ S, ∀ i, 0 ≤ y i) :
    hvMetric S ≤ 1 := by
  rw [hvMetric_def]
  have hle : Multiobjective.hypervolume S (fun _ ↦ 1) ≤
      ∏ _i : ι, max 0 ((1 : ℝ) - 0) :=
    Multiobjective.hypervolume_le_box_of_forall_le
      (ref := fun _ ↦ 1) (lb := 0) (fun y hy i ↦ h0 y hy i)
  simpa using hle

/-- Relative Percentage Deviation `RPD = 100 * (objMethod - objBest) / objBest`. -/
def rpdMetric (objMethod objBest : ℝ) : ℝ :=
  100 * (objMethod - objBest) / objBest

lemma rpdMetric_def (objMethod objBest : ℝ) :
    rpdMetric objMethod objBest = 100 * (objMethod - objBest) / objBest := rfl

@[simp]
lemma rpdMetric_self (objBest : ℝ) : rpdMetric objBest objBest = 0 := by
  simp [rpdMetric]

lemma rpdMetric_nonneg {objMethod objBest : ℝ} (hpos : 0 < objBest) (hle : objBest ≤ objMethod) :
    0 ≤ rpdMetric objMethod objBest := by
  rw [rpdMetric_def]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hpos.le

lemma rpdMetric_mono {obj₁ obj₂ objBest : ℝ} (hpos : 0 < objBest) (h : obj₁ ≤ obj₂) :
    rpdMetric obj₁ objBest ≤ rpdMetric obj₂ objBest := by
  rw [rpdMetric_def, rpdMetric_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by norm_num))
    hpos.le

/-- Concrete non-degenerate benchmark witness comparing two normalized 2D fronts on `[0, 1]^2`:
`P_good = {(0.2, 0.4), (0.5, 0.1)}` strictly dominates `P_bad = {(0.6, 0.7)}` in genuine
Euclidean `L²` `IGD` (over `EuclideanSpace ℝ (Fin 2)`), `HV`, and `RPD`. -/
theorem exists_metric_dominance_witness :
    ∃ (PGoodE PBadE : Finset (EuclideanSpace ℝ (Fin 2))) (PGood PBad : Finset (Fin 2 → ℝ)),
      igdMetric PGoodE PGoodE < igdMetric PBadE PGoodE ∧
      hvMetric PBad < hvMetric PGood ∧
      rpdMetric (0.2 : ℝ) 0.2 < rpdMetric (0.6 : ℝ) 0.2 := by
  classical
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.2, 0.4]
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 0.1]
  let eb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.6, 0.7]
  let PGoodE : Finset (EuclideanSpace ℝ (Fin 2)) := {e1, e2}
  let PBadE : Finset (EuclideanSpace ℝ (Fin 2)) := {eb}
  let PGood : Finset (Fin 2 → ℝ) := {![0.2, 0.4], ![0.5, 0.1]}
  let PBad : Finset (Fin 2 → ℝ) := {![0.6, 0.7]}
  refine ⟨PGoodE, PBadE, PGood, PBad, ?_, ?_, ?_⟩
  · have h0 : igdMetric PGoodE PGoodE = 0 :=
      (igdMetric_eq_zero_iff (by simp [PGoodE]) (by simp [PGoodE])).mpr Set.Subset.rfl
    rw [h0, igdMetric_def]
    refine div_pos ?_ (by simp [PGoodE])
    have hmem : e1 ∈ PGoodE := by simp [PGoodE]
    have hpos : 0 < Metric.infDist e1 (PBadE : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hne : (PBadE : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨eb, by simp [PBadE]⟩
      have hnot : e1 ∉ (PBadE : Set (EuclideanSpace ℝ (Fin 2))) := by
        simp only [PBadE, Finset.coe_singleton, Set.mem_singleton_iff]
        intro heq
        have h00 : e1 0 = eb 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        dsimp [e1, eb] at h00
        norm_num at h00
      by_contra hle
      have hzero : Metric.infDist e1 (PBadE : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
        le_antisymm (not_lt.mp hle) Metric.infDist_nonneg
      rw [← PBadE.finite_toSet.isClosed.mem_iff_infDist_zero hne] at hzero
      exact hnot hzero
    have hsum : Metric.infDist e1 (PBadE : Set (EuclideanSpace ℝ (Fin 2))) ≤
        ∑ p ∈ PGoodE, Metric.infDist p (PBadE : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.single_le_sum (f := fun p ↦ Metric.infDist p (PBadE : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ _ ↦ Metric.infDist_nonneg) hmem
    linarith
  · have hbad : hvMetric PBad = 0.12 := by
      rw [hvMetric_def, show PBad = {![0.6, 0.7]} from rfl,
        Multiobjective.hypervolume_singleton_of_le (fun i ↦ by fin_cases i <;> norm_num),
        Fin.prod_univ_two]
      norm_num
    have hgood_ge : (0.48 : ℝ) ≤ hvMetric PGood := by
      have hsub : ({![0.2, 0.4]} : Finset (Fin 2 → ℝ)) ⊆ PGood := by simp [PGood]
      have hmono := Multiobjective.hypervolume_mono_subset hsub (fun _ : Fin 2 ↦ (1 : ℝ))
      have hsing : Multiobjective.hypervolume ({![0.2, 0.4]} : Finset (Fin 2 → ℝ))
          (fun _ : Fin 2 ↦ 1) = 0.48 := by
        rw [Multiobjective.hypervolume_singleton_of_le (fun i ↦ by fin_cases i <;> norm_num),
          Fin.prod_univ_two]
        norm_num
      rw [hvMetric_def]
      linarith
    linarith
  · simp [rpdMetric]
    norm_num

/-! ### Random-Key Individual Encoding and Decoding (`Appendix K` / `F`) -/

/-- Five-component EMODE random-key individual (`Appendix K`, equation prefix `F`) for `n` jobs:
- `jobKeys`: real-valued keys whose integer part encodes the machine and fractional part the order;
- `pmThreshold`: PM trigger threshold coefficient `ζ`;
- `pmGroupProp`: PM group proportion coefficient `ψ`;
- `reschedThr`: rescheduling trigger threshold `Thr^r`;
- `maxPMCount`: maximum PM count `n^u`. -/
structure RandomKeyIndividual (n : ℕ) where
  /-- Real-valued job keys (`⌊key⌋` encodes machine index, fractional part encodes job order). -/
  jobKeys : Fin n → ℝ
  /-- Preventive maintenance trigger threshold coefficient `ζ`. -/
  pmThreshold : ℝ
  /-- Preventive maintenance group proportion coefficient `ψ`. -/
  pmGroupProp : ℝ
  /-- Non-conforming rate rescheduling threshold `Thr^r`. -/
  reschedThr : ℝ
  /-- Maximum number of preventive maintenance actions `n^u`. -/
  maxPMCount : ℕ

namespace RandomKeyIndividual

/-- Assigned machine index for job `i`, derived from `⌊jobKeys i⌋₊ % m`. -/
def assignedMachine {n m : ℕ} (hm : 0 < m) (ind : RandomKeyIndividual n) (i : Fin n) : Fin m :=
  ⟨Int.toNat (Int.floor (ind.jobKeys i)) % m, Nat.mod_lt _ hm⟩

/-- Ordering key `Int.fract (jobKeys i) ∈ [0, 1)` used to sequence jobs on each machine. -/
def orderKey {n : ℕ} (ind : RandomKeyIndividual n) (i : Fin n) : ℝ :=
  Int.fract (ind.jobKeys i)

lemma orderKey_mem_Ico {n : ℕ} (ind : RandomKeyIndividual n) (i : Fin n) :
    ind.orderKey i ∈ Set.Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Decoded ordered list of jobs assigned to machine `k`, sorted by ascending `orderKey`. -/
def decodeMachineJobs {n m : ℕ} (hm : 0 < m) (ind : RandomKeyIndividual n) (k : Fin m) :
    List (Fin n) :=
  ((List.finRange n).filter (fun i ↦ ind.assignedMachine hm i == k)).mergeSort
    (fun i j ↦ decide (ind.orderKey i ≤ ind.orderKey j))

lemma mem_decodeMachineJobs_iff {n m : ℕ} (hm : 0 < m) (ind : RandomKeyIndividual n)
    (k : Fin m) (i : Fin n) :
    i ∈ ind.decodeMachineJobs hm k ↔ ind.assignedMachine hm i = k := by
  unfold decodeMachineJobs
  rw [List.mem_mergeSort, List.mem_filter]
  simp [List.mem_finRange]

lemma nodup_decodeMachineJobs {n m : ℕ} (hm : 0 < m) (ind : RandomKeyIndividual n)
    (k : Fin m) : (ind.decodeMachineJobs hm k).Nodup := by
  unfold decodeMachineJobs
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr
    ((List.nodup_finRange n).filter _)

lemma pairwise_decodeMachineJobs {n m : ℕ} (hm : 0 < m) (ind : RandomKeyIndividual n)
    (k : Fin m) :
    (ind.decodeMachineJobs hm k).Pairwise (fun i j ↦ ind.orderKey i ≤ ind.orderKey j) := by
  unfold decodeMachineJobs
  have hsort : ((List.finRange n).filter (fun i ↦ ind.assignedMachine hm i == k)).mergeSort
      (fun i j ↦ decide (ind.orderKey i ≤ ind.orderKey j)) |>.Pairwise
      (fun i j ↦ decide (ind.orderKey i ≤ ind.orderKey j) = true) :=
    List.pairwise_mergeSort (le := fun i j ↦ decide (ind.orderKey i ≤ ind.orderKey j))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) _
  exact hsort.imp fun {a b} h ↦ by simpa using h

lemma sum_length_decodeMachineJobs {n m : ℕ} (hm : 0 < m) (ind : RandomKeyIndividual n) :
    ∑ k : Fin m, (ind.decodeMachineJobs hm k).length = n := by
  have hperm : ∀ k : Fin m, (ind.decodeMachineJobs hm k).length =
      ((List.finRange n).filter (fun i ↦ ind.assignedMachine hm i == k)).length := fun k ↦
    (List.mergeSort_perm _ _).length_eq
  simp_rw [hperm]
  have hcard : ∀ k : Fin m,
      ((List.finRange n).filter (fun i ↦ ind.assignedMachine hm i == k)).length =
        (Finset.univ.filter (fun i : Fin n ↦ ind.assignedMachine hm i = k)).card := by
    intro k
    have hnd : ((List.finRange n).filter (fun i ↦ ind.assignedMachine hm i == k)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  calc
    ∑ k : Fin m, ((List.finRange n).filter (fun i ↦ ind.assignedMachine hm i == k)).length
      = ∑ k : Fin m, (Finset.univ.filter (fun i : Fin n ↦ ind.assignedMachine hm i = k)).card :=
        Finset.sum_congr rfl fun k _ ↦ hcard k
    _ = (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ by
          rw [Function.onFun, Finset.disjoint_filter]
          intro i _ h1 h2
          exact hne (h1.symm.trans h2))]
        congr 1
        ext i
        simp
    _ = n := Finset.card_fin n

/-- Concrete 6-job, 4-machine random-key witness decoding to the exact machine assignments of
`benchmarkSchedule6x4`: `(0, 4)` on machine `0`, `(1, 5)` on machine `1`, `2` on machine `2`, and
`3` on machine `3`. -/
def benchmarkRandomKey : RandomKeyIndividual 6 where
  jobKeys := ![0.2, 1.4, 2.1, 3.8, 0.7, 1.9]
  pmThreshold := 0.8
  pmGroupProp := 0.5
  reschedThr := 0.2
  maxPMCount := 3

lemma benchmarkRandomKey_decode_machine0 :
    benchmarkRandomKey.decodeMachineJobs (by norm_num : 0 < 4) 0 = [0, 4] := by
  have hm0 : benchmarkRandomKey.assignedMachine (by norm_num : 0 < 4) 0 = 0 := by
    unfold assignedMachine benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hm1 : benchmarkRandomKey.assignedMachine (by norm_num : 0 < 4) 1 = 1 := by
    unfold assignedMachine benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hm2 : benchmarkRandomKey.assignedMachine (by norm_num : 0 < 4) 2 = 2 := by
    unfold assignedMachine benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hm3 : benchmarkRandomKey.assignedMachine (by norm_num : 0 < 4) 3 = 3 := by
    unfold assignedMachine benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hm4 : benchmarkRandomKey.assignedMachine (by norm_num : 0 < 4) 4 = 0 := by
    unfold assignedMachine benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hm5 : benchmarkRandomKey.assignedMachine (by norm_num : 0 < 4) 5 = 1 := by
    unfold assignedMachine benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hok0 : benchmarkRandomKey.orderKey 0 = 0.2 := by
    unfold orderKey Int.fract benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  have hok4 : benchmarkRandomKey.orderKey 4 = 0.7 := by
    unfold orderKey Int.fract benchmarkRandomKey
    norm_num [Int.floor_eq_iff]
  unfold decodeMachineJobs
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by rfl]
  simp only [List.filter_cons, List.filter_nil, hm0, hm1, hm2, hm3, hm4, hm5,
    beq_self_eq_true]
  simp [hok0, hok4]
  norm_num

end RandomKeyIndividual

end Papers.arxiv_2411_01772
