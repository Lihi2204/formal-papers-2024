module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Stopping

/-!
# Filtration Measurability of Alternating Stopping and Resume Times (`arxiv-2404.14758`)

Proves adaptedness, `MeasureTheory.IsStoppingTime` certificates, and Remark 2(a)
(`\eqref{first_stop_time}`) with respect to `epochFiltration` for the alternating stopping times
`stoppingTime` ($T_i$) and resume times `resumeTime` ($L_i$) defined in `\eqref{random_times}` of
`arXiv:2404.14758`:

1. `measurableSet_stopPred` and `measurableSet_resumePred`: measurability of the stopping and
   resume predicates at step `t` with respect to `epochFiltration n b tMax t`.
2. `measurableSet_resumeTime_and_stoppingTime`: joint inductive measurability of `{L_i ≤ k}` and
   `{T_i ≤ k}` in `epochFiltration n b tMax k`.
3. `isStoppingTime_resumeTime` and `isStoppingTime_stoppingTime`: `IsStoppingTime` certificates
   on `epochFiltration n b tMax`.
4. `remark2a_first_stop_time`: exact conditional probability `= 1` identity for
   `\eqref{first_stop_time}` (`Remark 2(a)`) whenever `{L_0 ≤ t < T_0}` has nonzero measure.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section StoppingTimeMeasurability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- The stopping predicate at step `t` is measurable with respect to `epochFiltration n b tMax t`.
-/
lemma measurableSet_stopPred (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (t : ℕ) :
    MeasurableSet[epochFiltration n b tMax t]
      {ω : EpochSample n b tMax | stopPred P xStar Hhat eta xtilde alpha gamma ω t} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar) ^ 2) :=
    continuous_localNorm_sub_sq P xStar
  have hmeas : Measurable[epochFiltration n b tMax t]
      (fun ω : EpochSample n b tMax ↦
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2) :=
    (hcont.comp_stronglyMeasurable
      (stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax t)).measurable
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax t
  have h1 : MeasurableSet
      {ω : EpochSample n b tMax |
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 <
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2} :=
    hmeas measurableSet_Ioi
  have h2 : MeasurableSet
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} :=
    hmeas measurableSet_Iio
  exact h1.union h2

/-- The resume predicate at step `t` is measurable with respect to `epochFiltration n b tMax t`.
-/
lemma measurableSet_resumePred (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (t : ℕ) :
    MeasurableSet[epochFiltration n b tMax t]
      {ω : EpochSample n b tMax | resumePred P xStar Hhat eta xtilde alpha gamma ω t} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ P.localNorm xStar (x - xStar) ^ 2) :=
    continuous_localNorm_sub_sq P xStar
  have hmeas : Measurable[epochFiltration n b tMax t]
      (fun ω : EpochSample n b tMax ↦
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2) :=
    (hcont.comp_stronglyMeasurable
      (stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax t)).measurable
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax t
  have h1 : MeasurableSet
      {ω : EpochSample n b tMax |
        (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2} :=
    hmeas measurableSet_Ici
  have h2 : MeasurableSet
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2} :=
    hmeas measurableSet_Iic
  exact h1.inter h2

omit [NeZero n] in
private lemma measurableSet_firstAfter_le {b tMax : ℕ} (p : EpochSample n b tMax → ℕ → Prop)
    (T : EpochSample n b tMax → ℕ)
    (hT_meas : ∀ k, MeasurableSet[epochFiltration n b tMax k] {ω | T ω ≤ k})
    (hp_meas : ∀ t, MeasurableSet[epochFiltration n b tMax t] {ω | p ω t}) :
    ∀ k, MeasurableSet[epochFiltration n b tMax k]
      {ω : EpochSample n b tMax | firstAfter (p ω) (T ω) tMax ≤ k} := fun k ↦ by
  by_cases hk : tMax ≤ k
  · have huniv : {ω : EpochSample n b tMax | firstAfter (p ω) (T ω) tMax ≤ k} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (firstAfter_le _ _ _).trans hk
    rw [huniv]
    exact @MeasurableSet.univ _ (epochFiltration n b tMax k)
  · have hk_lt : k < tMax := not_le.mp hk
    have heq : {ω : EpochSample n b tMax | firstAfter (p ω) (T ω) tMax ≤ k} =
        ⋃ t ∈ Finset.Ioc 0 k, ({ω | T ω ≤ t - 1} ∩ {ω | p ω t}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Ioc]
      constructor
      · intro hle
        have hlt : firstAfter (p ω) (T ω) tMax < tMax := hle.trans_lt hk_lt
        have hTlt : T ω < tMax := by
          by_contra hge
          have heq_max := firstAfter_of_ge (p ω) (not_lt.mp hge)
          omega
        have hlt_T : T ω < firstAfter (p ω) (T ω) tMax := lt_firstAfter (p ω) hTlt
        refine ⟨firstAfter (p ω) (T ω) tMax, ⟨by omega, hle⟩, by omega,
          pred_firstAfter_of_lt hlt⟩
      · rintro ⟨t, ⟨ht0, htk⟩, hT_le1, hp⟩
        have hTt : T ω < t := by omega
        have ht_max : t ≤ tMax := htk.trans hk_lt.le
        have hnot : ¬ (t < firstAfter (p ω) (T ω) tMax) := fun hlt ↦
          not_pred_of_lt_firstAfter hTt hlt hp
        omega
    rw [heq]
    let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
    refine Finset.measurableSet_biUnion (Finset.Ioc 0 k) fun t ht ↦ ?_
    have htk : t ≤ k := (Finset.mem_Ioc.mp ht).2
    refine MeasurableSet.inter ?_ ?_
    · exact (epochFiltration n b tMax).mono (by omega : t - 1 ≤ k) _ (hT_meas (t - 1))
    · exact (epochFiltration n b tMax).mono htk _ (hp_meas t)

/-- Joint inductive measurability of sublevel sets `{resumeTime ≤ k}` and `{stoppingTime ≤ k}`
in `epochFiltration n b tMax k`. -/
lemma measurableSet_resumeTime_and_stoppingTime (P : FiniteSumProblem ι n)
    (xStar : EuclideanSpace ℝ ι) (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (i : ℕ) :
    (∀ k, MeasurableSet[epochFiltration n b tMax k]
      {ω : EpochSample n b tMax | resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k}) ∧
    (∀ k, MeasurableSet[epochFiltration n b tMax k]
      {ω : EpochSample n b tMax | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k}) := by
  induction i with
  | zero =>
    have hL0 : ∀ k, MeasurableSet[epochFiltration n b tMax k]
        {ω : EpochSample n b tMax | resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 ≤ k} :=
      fun k ↦ by
        simp only [resumeTime_zero, Nat.zero_le, Set.ofPred_true]
        exact @MeasurableSet.univ _ (epochFiltration n b tMax k)
    have hT0 : ∀ k, MeasurableSet[epochFiltration n b tMax k]
        {ω : EpochSample n b tMax |
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 ≤ k} := by
      intro k
      simp_rw [stoppingTime_zero]
      exact measurableSet_firstAfter_le
        (stopPred P xStar Hhat eta xtilde alpha gamma)
        (fun _ ↦ 0)
        (fun j ↦ by
          simp only [Nat.zero_le, Set.ofPred_true]
          exact @MeasurableSet.univ _ (epochFiltration n b tMax j))
        (measurableSet_stopPred P xStar Hhat eta xtilde alpha gamma) k
    exact ⟨hL0, hT0⟩
  | succ i ih =>
    have hL : ∀ k, MeasurableSet[epochFiltration n b tMax k]
        {ω : EpochSample n b tMax |
          resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) ≤ k} := by
      intro k
      simp_rw [resumeTime_succ]
      exact measurableSet_firstAfter_le
        (resumePred P xStar Hhat eta xtilde alpha gamma)
        (fun ω ↦ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i)
        ih.2
        (measurableSet_resumePred P xStar Hhat eta xtilde alpha gamma) k
    have hT : ∀ k, MeasurableSet[epochFiltration n b tMax k]
        {ω : EpochSample n b tMax |
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) ≤ k} := by
      intro k
      simp_rw [stoppingTime_succ]
      exact measurableSet_firstAfter_le
        (stopPred P xStar Hhat eta xtilde alpha gamma)
        (fun ω ↦ resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1))
        hL
        (measurableSet_stopPred P xStar Hhat eta xtilde alpha gamma) k
    exact ⟨hL, hT⟩

/-- Each resume time $L_i$ is a stopping time with respect to `epochFiltration n b tMax`. -/
theorem isStoppingTime_resumeTime (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (i : ℕ) :
    IsStoppingTime (epochFiltration n b tMax)
      (fun ω : EpochSample n b tMax ↦
        (resumeTime P xStar Hhat eta xtilde alpha gamma ω i : WithTop ℕ)) := by
  intro k
  have heq : {ω : EpochSample n b tMax | resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k} =
      {ω : EpochSample n b tMax |
        (fun ω ↦ (resumeTime P xStar Hhat eta xtilde alpha gamma ω i : WithTop ℕ)) ω ≤
          WithTop.some k} := by
    ext ω
    dsimp only [Set.mem_ofPred_eq]
    exact (@WithTop.coe_le_coe ℕ _ _ _).symm
  rw [← heq]
  exact (measurableSet_resumeTime_and_stoppingTime P xStar Hhat eta xtilde alpha gamma i).1 k

/-- Each stopping time $T_i$ is a stopping time with respect to `epochFiltration n b tMax`. -/
theorem isStoppingTime_stoppingTime (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (i : ℕ) :
    IsStoppingTime (epochFiltration n b tMax)
      (fun ω : EpochSample n b tMax ↦
        (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i : WithTop ℕ)) := by
  intro k
  have heq : {ω : EpochSample n b tMax | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k} =
      {ω : EpochSample n b tMax |
        (fun ω ↦ (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i : WithTop ℕ)) ω ≤
          WithTop.some k} := by
    ext ω
    dsimp only [Set.mem_ofPred_eq]
    exact (@WithTop.coe_le_coe ℕ _ _ _).symm
  rw [← heq]
  exact (measurableSet_resumeTime_and_stoppingTime P xStar Hhat eta xtilde alpha gamma i).2 k

/-- Conditional probability `= 1` form of `‖Δ_t‖_H² ≤ e² ‖Δ̃‖_H²` conditioned on
`{L_0 ≤ t < T_0}` whenever that event has nonzero measure. -/
theorem remark2a_first_stop_time (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (t : ℕ)
    (hne : epochMeasure n b tMax
      {ω : EpochSample n b tMax |
        resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 ≤ t ∧
          t < stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0} ≠ 0) :
    ((epochMeasure n b tMax)[|{ω : EpochSample n b tMax |
        resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 ≤ t ∧
          t < stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0}]).real
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 ≤
          Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2} = 1 := by
  set A : Set (EpochSample n b tMax) :=
    {ω | resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 ≤ t ∧
      t < stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0}
  set B : Set (EpochSample n b tMax) :=
    {ω | P.localNorm xStar (innerIterate P Hhat eta xtilde ω t - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2}
  have : IsProbabilityMeasure ((epochMeasure n b tMax)[|A]) := cond_isProbabilityMeasure hne
  have hsub : A ⊆ B := fun ω hω ↦
    remark2a_first_stop_time_pathwise P xStar Hhat eta xtilde alpha gamma ω t hω.2
  have hinter : A ∩ B = A := Set.inter_eq_left.mpr hsub
  have hmeasA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hA_pos : 0 < (epochMeasure n b tMax).real A :=
    ENNReal.toReal_pos hne (measure_ne_top _ A)
  rw [Measure.real_def, ProbabilityTheory.cond_apply hmeasA, hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real_def, inv_mul_cancel₀ hA_pos.ne']

end StoppingTimeMeasurability

end Papers.arxiv_2404_14758
