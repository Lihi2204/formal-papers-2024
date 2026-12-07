module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10455.PeriodicMDP

/-!
# Periodic MDPs with State-Dependent Admissible Action Sets

Extends `Papers.arxiv_2409_10455.PeriodicMDP` to periodic MDPs whose admissible actions depend on
the current state (`A : S → K → Prop`, Section 4 lines 411–436 and Section 6 lines 790–793 of
`arXiv:2409.10455v1`), under standard Lean axioms.

## Main declarations

- `IsAdmissiblePeriodicMDPTransition`, `IsAdmissiblePeriodicPolicy`, `IsAdmissibleMDPLPFeasible`,
  `IsAdmissibleMDPLPOptimal`.
- `exists_isCycleStationary_admissiblePolicyTransition`, `admissibleRecoveredPolicy`,
  `isAdmissiblePeriodicPolicy_admissibleRecoveredPolicy`,
  `policyOccupation_admissibleRecoveredPolicy`, `exists_isAdmissibleMDPLPOptimal`,
  `isAdmissibleMDPLPOptimal_iff_forall_policy`.
- `AdmissiblePair`, `admissibleMdpTrajectoryLaw`, `isCyclostationary_admissibleMdpTrajectoryLaw`,
  `mdpCycleCost_le_liftSubperiodPolicy_admissible`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2409_10455

/-- A `T`-periodic MDP transition kernel restricted to a state-dependent admissible action set
`A : S → K → Prop`: transition probabilities are nonnegative and row-stochastic on every
admissible state-action pair `(i, k)` satisfying `A i k`. -/
@[expose] def IsAdmissiblePeriodicMDPTransition {S K : Type*} [Fintype S]
    (A : S → K → Prop) (T : ℕ) (P : S → S → ZMod T → K → ℝ) : Prop :=
  (∀ i j t k, A i k → 0 ≤ P i j t k) ∧ ∀ i t k, A i k → ∑ j : S, P i j t k = 1

/-- Every unrestricted `IsPeriodicMDPTransition` satisfies `IsAdmissiblePeriodicMDPTransition` for
any admissible action predicate `A`. -/
theorem isAdmissiblePeriodicMDPTransition_of_isPeriodicMDPTransition {S K : Type*} [Fintype S]
    {A : S → K → Prop} {T : ℕ} {P : S → S → ZMod T → K → ℝ}
    (hP : IsPeriodicMDPTransition T P) : IsAdmissiblePeriodicMDPTransition A T P :=
  ⟨fun i j t k _ ↦ hP.1 i j t k, fun i t k _ ↦ hP.2 i t k⟩

/-- A randomized `T`-periodic policy supported on the admissible actions `A : S → K → Prop`:
`d i k t = 0` whenever `¬ A i k`. -/
@[expose] def IsAdmissiblePeriodicPolicy {S K : Type*} [Fintype K] (A : S → K → Prop) (T : ℕ)
    (d : S → K → ZMod T → ℝ) : Prop :=
  IsPeriodicPolicy T d ∧ ∀ i k t, ¬ A i k → d i k t = 0

/-- Feasibility in Eq. (9) restricted to admissible actions `A`: `y i k t = 0` whenever
`¬ A i k`. -/
@[expose] def IsAdmissibleMDPLPFeasible {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    (A : S → K → Prop) (P : S → S → ZMod T → K → ℝ) (y : S → K → ZMod T → ℝ) : Prop :=
  IsMDPLPFeasible P y ∧ ∀ i k t, ¬ A i k → y i k t = 0

/-- LP optimality in Eq. (9) among admissible occupation measures. -/
@[expose] def IsAdmissibleMDPLPOptimal {S K : Type*} [Fintype S] [Fintype K] {T : ℕ} [NeZero T]
    (A : S → K → Prop) (P : S → S → ZMod T → K → ℝ) (c : S → K → ZMod T → ℝ)
    (y : S → K → ZMod T → ℝ) : Prop :=
  IsAdmissibleMDPLPFeasible A P y ∧
    ∀ y', IsAdmissibleMDPLPFeasible A P y' → mdpCycleCost c y ≤ mdpCycleCost c y'

private lemma admissible_policyTransition_nonneg {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsAdmissiblePeriodicMDPTransition A T P) (hd : IsAdmissiblePeriodicPolicy A T d)
    (t : ZMod T) (i j : S) : 0 ≤ policyTransition P d t i j := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hik : A i k
  · exact mul_nonneg (hd.1.nonneg i k t) (hP.1 i j t k hik)
  · rw [hd.2 i k t hik, zero_mul]

private lemma sum_admissible_policyTransition_eq_one {S K : Type*} [Fintype S] [Fintype K]
    {T : ℕ} {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsAdmissiblePeriodicMDPTransition A T P) (hd : IsAdmissiblePeriodicPolicy A T d)
    (t : ZMod T) (i : S) : ∑ j : S, policyTransition P d t i j = 1 := by
  simp_rw [policyTransition_apply]; rw [Finset.sum_comm]
  have hterm : ∀ k : K, ∑ j : S, d i k t * P i j t k = d i k t := fun k ↦ by
    rw [← Finset.mul_sum]
    by_cases hik : A i k
    · rw [hP.2 i t k hik, mul_one]
    · rw [hd.2 i k t hik, zero_mul]
  simp_rw [hterm]; exact hd.1.sum_eq_one i t

/-- Existence of a cycle-stationary state distribution for any admissible periodic policy under an
admissible periodic MDP transition kernel. -/
theorem exists_isCycleStationary_admissiblePolicyTransition {S K : Type*} [Fintype S] [Nonempty S]
    [Fintype K] {T : ℕ} [NeZero T] {A : S → K → Prop}
    {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsAdmissiblePeriodicMDPTransition A T P) (hd : IsAdmissiblePeriodicPolicy A T d) :
    ∃ μ : ZMod T → S → ℝ, IsCycleStationary (policyTransition P d) μ :=
  exists_isCycleStationary (admissible_policyTransition_nonneg hP hd)
    (sum_admissible_policyTransition_eq_one hP hd)

/-- Guarded LP-to-policy recovery using state-dependent admissible fallback actions `k₀ : S → K`. -/
noncomputable def admissibleRecoveredPolicy {S K : Type*} [Fintype K] {T : ℕ}
    (k₀ : S → K) (y : S → K → ZMod T → ℝ) (i : S) (k : K) (t : ZMod T) : ℝ :=
  recoveredPolicy (k₀ i) y i k t

/-- For any admissible LP-feasible `y` and admissible selector `k₀`, `admissibleRecoveredPolicy`
is a valid `IsAdmissiblePeriodicPolicy`. -/
theorem isAdmissiblePeriodicPolicy_admissibleRecoveredPolicy {S K : Type*} [Fintype S] [Fintype K]
    {T : ℕ} {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsAdmissibleMDPLPFeasible A P y) {k₀ : S → K} (hk₀ : ∀ i, A i (k₀ i)) :
    IsAdmissiblePeriodicPolicy A T (admissibleRecoveredPolicy k₀ y) := by
  refine ⟨⟨fun i k t ↦ (isPeriodicPolicy_recoveredPolicy hy.1 (k₀ i)).1 i k t,
    fun i t ↦ (isPeriodicPolicy_recoveredPolicy hy.1 (k₀ i)).2 i t⟩, fun i k t hik ↦ ?_⟩
  by_cases h0 : ∑ k' : K, y i k' t = 0
  · rw [admissibleRecoveredPolicy, recoveredPolicy_def]
    simp only [h0, ↓reduceIte]
    split_ifs with hk
    · exact absurd hk (fun h ↦ hik (h ▸ hk₀ i))
    · rfl
  · rw [admissibleRecoveredPolicy, recoveredPolicy_eq_div _ _ h0, hy.2 i k t hik, zero_div]

/-- Exact round-trip occupation identity for `admissibleRecoveredPolicy`. -/
theorem policyOccupation_admissibleRecoveredPolicy {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsAdmissibleMDPLPFeasible A P y) (k₀ : S → K) :
    policyOccupation (stateMarginal y) (admissibleRecoveredPolicy k₀ y) = y := by
  ext i k t; exact congrFun₃ (policyOccupation_recoveredPolicy hy.1 (k₀ i)) i k t

/-- `stateMarginal y` is cycle-stationary under `admissibleRecoveredPolicy`. -/
theorem isCycleStationary_stateMarginal_admissibleRecoveredPolicy {S K : Type*} [Fintype S]
    [Fintype K] {T : ℕ} {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ}
    {y : S → K → ZMod T → ℝ} (hy : IsAdmissibleMDPLPFeasible A P y) (k₀ : S → K) :
    IsCycleStationary (policyTransition P (admissibleRecoveredPolicy k₀ y)) (stateMarginal y) := by
  refine ⟨fun t i ↦ Finset.sum_nonneg fun k _ ↦ hy.1.1 i k t, fun t ↦ hy.1.2.1 t, fun t j ↦ ?_⟩
  rw [stateMarginal_apply, hy.1.flow_eq t j]
  have hocc := congrFun₃ (policyOccupation_admissibleRecoveredPolicy hy k₀)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [policyTransition_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← policyOccupation_apply, hocc i k t]

/-- Compactness of the admissible LP feasible polytope. -/
theorem isCompact_isAdmissibleMDPLPFeasible {S K : Type*} [Fintype S] [Fintype K] {T : ℕ}
    (A : S → K → Prop) (P : S → S → ZMod T → K → ℝ) :
    IsCompact {y : S → K → ZMod T → ℝ | IsAdmissibleMDPLPFeasible A P y} := by
  have heq : {y : S → K → ZMod T → ℝ | IsAdmissibleMDPLPFeasible A P y} =
      {y | IsMDPLPFeasible P y} ∩ ⋂ i : S, ⋂ k : K, ⋂ t : ZMod T,
        {y | ¬ A i k → y i k t = 0} := by
    ext y; simp [IsAdmissibleMDPLPFeasible]
  rw [heq]
  refine (isCompact_isMDPLPFeasible P).inter_right (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun t ↦ ?_)
  by_cases hik : A i k
  · simp [hik]
  · simpa [hik] using isClosed_eq (by fun_prop) continuous_const

/-- Unconditional existence of an optimal admissible occupation measure when every state has at
least one admissible action (`hk₀ : ∀ i, A i (k₀ i)`). -/
theorem exists_isAdmissibleMDPLPOptimal {S K : Type*} [Fintype S] [Nonempty S] [Fintype K]
    {T : ℕ} [NeZero T] {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ}
    (hP : IsAdmissiblePeriodicMDPTransition A T P) {k₀ : S → K} (hk₀ : ∀ i, A i (k₀ i))
    (c : S → K → ZMod T → ℝ) :
    ∃ y : S → K → ZMod T → ℝ, IsAdmissibleMDPLPOptimal A P c y := by
  classical
  let d₀ : S → K → ZMod T → ℝ := deterministicPolicy (fun i _ ↦ k₀ i)
  have hd₀ : IsAdmissiblePeriodicPolicy A T d₀ := ⟨isPeriodicPolicy_deterministicPolicy _,
    fun i k t hik ↦ by
      simp [d₀, deterministicPolicy_apply, show k ≠ k₀ i from fun h ↦ hik (h ▸ hk₀ i)]⟩
  obtain ⟨μ, hμ⟩ := exists_isCycleStationary_admissiblePolicyTransition hP hd₀
  have hne : {y : S → K → ZMod T → ℝ | IsAdmissibleMDPLPFeasible A P y}.Nonempty :=
    ⟨policyOccupation μ d₀, isMDPLPFeasible_policyOccupation hd₀.1 hμ,
      fun i k t hik ↦ by simp [policyOccupation_apply, hd₀.2 i k t hik]⟩
  have hcont : Continuous (mdpCycleCost c) := by
    rw [show mdpCycleCost c = fun y ↦ ∑ t : ZMod T, ∑ i : S, ∑ k : K, c i k t * y i k t from
      funext (mdpCycleCost_def c)]
    fun_prop
  obtain ⟨y, hy_mem, hy_min⟩ :=
    (isCompact_isAdmissibleMDPLPFeasible A P).exists_isMinOn hne hcont.continuousOn
  exact ⟨y, hy_mem, fun y' hy' ↦ hy_min hy'⟩

/-- Equivalence between admissible LP optimality and minimizing cycle cost over all admissible
periodic policies. -/
theorem isAdmissibleMDPLPOptimal_iff_forall_policy {S K : Type*} [Fintype S] [Fintype K]
    {T : ℕ} [NeZero T] {A : S → K → Prop} {P : S → S → ZMod T → K → ℝ}
    {c : S → K → ZMod T → ℝ} {y : S → K → ZMod T → ℝ} {k₀ : S → K} (hk₀ : ∀ i, A i (k₀ i)) :
    IsAdmissibleMDPLPOptimal A P c y ↔
      IsAdmissibleMDPLPFeasible A P y ∧
        ∀ (d : S → K → ZMod T → ℝ) (μ : ZMod T → S → ℝ),
          IsAdmissiblePeriodicPolicy A T d → IsCycleStationary (policyTransition P d) μ →
            mdpCycleCost c y ≤ ∑ t : ZMod T, ∑ i : S, μ t i * policyStepCost c d t i := by
  refine ⟨fun ⟨hy, hopt⟩ ↦ ⟨hy, fun d μ hd hμ ↦ ?_⟩, fun ⟨hy, hpol⟩ ↦ ⟨hy, fun y' hy' ↦ ?_⟩⟩
  · rw [← mdpCycleCost_policyOccupation]
    exact hopt _ ⟨isMDPLPFeasible_policyOccupation hd.1 hμ,
      fun i k t hik ↦ by simp [policyOccupation_apply, hd.2 i k t hik]⟩
  · calc mdpCycleCost c y
        ≤ ∑ t : ZMod T, ∑ i : S,
            stateMarginal y' t i * policyStepCost c (admissibleRecoveredPolicy k₀ y') t i :=
          hpol _ _ (isAdmissiblePeriodicPolicy_admissibleRecoveredPolicy hy' hk₀)
            (isCycleStationary_stateMarginal_admissibleRecoveredPolicy hy' k₀)
      _ = mdpCycleCost c (policyOccupation (stateMarginal y') (admissibleRecoveredPolicy k₀ y')) :=
          (mdpCycleCost_policyOccupation c _ _).symm
      _ = mdpCycleCost c y' := by rw [policyOccupation_admissibleRecoveredPolicy hy' k₀]

/-- Subtype of state-action pairs `(i, k)` satisfying the admissible action constraint `A i k`. -/
abbrev AdmissiblePair (S K : Type*) (A : S → K → Prop) : Type _ :=
  {p : S × K // A p.1 p.2}

private lemma sum_dirac_apply_adm {α : Type*} [MeasurableSpace α]
    (s : Finset α) (w : α → ℝ) (B : Set α) (hB : MeasurableSet B) :
    (∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) B =
      ∑ q ∈ s, ENNReal.ofReal (w q) * B.indicator 1 q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, smul_apply, Measure.dirac_apply' a hB,
      smul_eq_mul, ih, Finset.sum_insert ha]

private lemma lintegral_sum_dirac_adm {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (s : Finset α) (w : α → ℝ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) =
      ∑ q ∈ s, ENNReal.ofReal (w q) * f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' a Measurable.of_discrete, smul_eq_mul, ih, Finset.sum_insert ha]

private lemma sum_admissiblePair {S K : Type*} [Fintype S] [Fintype K]
    (A : S → K → Prop) [DecidablePred (fun p : S × K ↦ A p.1 p.2)] (f : S × K → ℝ)
    (hf : ∀ p : S × K, ¬ A p.1 p.2 → f p = 0) :
    (∑ q : AdmissiblePair S K A, f q.1) = ∑ q : S × K, f q := by
  calc ∑ q : AdmissiblePair S K A, f q.1
      = ∑ q : S × K, if A q.1 q.2 then f q else 0 :=
        (Finset.sum_subtype (Finset.univ.filter fun q : S × K ↦ A q.1 q.2)
          (fun q ↦ by simp) f).symm.trans (by rw [← Finset.sum_filter])
    _ = ∑ q : S × K, f q := Finset.sum_congr rfl fun q _ ↦ by
        split_ifs with h <;> [rfl; exact (hf q h).symm]

private noncomputable def admissibleSliceMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] (A : S → K → Prop) {T : ℕ} (y : S → K → ZMod T → ℝ)
    (t : ZMod T) : Measure (AdmissiblePair S K A) :=
  let : DecidablePred (fun p : S × K ↦ A p.1 p.2) := Classical.decPred _
  ∑ q : AdmissiblePair S K A, ENNReal.ofReal (y q.1.1 q.1.2 t) • Measure.dirac q

private noncomputable def admissibleInitMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] (A : S → K → Prop) {T : ℕ} (y : S → K → ZMod T → ℝ) :
    Measure (AdmissiblePair S K A) :=
  admissibleSliceMeasure A y 0

private noncomputable def admissibleStepKernel {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] (A : S → K → Prop) {T : ℕ}
    (P : S → S → ZMod T → K → ℝ) (d : S → K → ZMod T → ℝ) (n : ℕ) :
    Kernel (AdmissiblePair S K A) (AdmissiblePair S K A) where
  toFun p :=
    let : DecidablePred (fun q : S × K ↦ A q.1 q.2) := Classical.decPred _
    ∑ q : AdmissiblePair S K A,
      ENNReal.ofReal (P p.1.1 q.1.1 (n : ZMod T) p.1.2 * d q.1.1 q.1.2 ((n + 1 : ℕ) : ZMod T)) •
        Measure.dirac q
  measurable' := Measurable.of_discrete

private lemma isProbabilityMeasure_admissibleInitMeasure {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] {A : S → K → Prop} {T : ℕ} {P : S → S → ZMod T → K → ℝ}
    {y : S → K → ZMod T → ℝ} (hy : IsAdmissibleMDPLPFeasible A P y) :
    IsProbabilityMeasure (admissibleInitMeasure A y) := by
  classical
  refine ⟨?_⟩
  rw [admissibleInitMeasure, admissibleSliceMeasure, sum_dirac_apply_adm _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hy.1.1 q.1.1 q.1.2 0,
    sum_admissiblePair A (fun q : S × K ↦ y q.1 q.2 0) (fun q h ↦ hy.2 q.1 q.2 0 h),
    Fintype.sum_prod_type, hy.1.2.1 0, ENNReal.ofReal_one]

private lemma isMarkovKernel_admissibleStepKernel {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {A : S → K → Prop} {T : ℕ}
    {P : S → S → ZMod T → K → ℝ} {d : S → K → ZMod T → ℝ}
    (hP : IsAdmissiblePeriodicMDPTransition A T P) (hd : IsAdmissiblePeriodicPolicy A T d)
    (n : ℕ) : IsMarkovKernel (admissibleStepKernel A P d n) := by
  classical
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [admissibleStepKernel, Kernel.coe_mk, sum_dirac_apply_adm _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦
    mul_nonneg (hP.1 p.1.1 q.1.1 _ p.1.2 p.2) (hd.1.1 q.1.1 q.1.2 _)]
  have hsum : (∑ q : AdmissiblePair S K A,
      P p.1.1 q.1.1 (n : ZMod T) p.1.2 * d q.1.1 q.1.2 ((n + 1 : ℕ) : ZMod T)) = 1 := by
    rw [sum_admissiblePair A
      (fun q : S × K ↦ P p.1.1 q.1 (n : ZMod T) p.1.2 * d q.1 q.2 ((n + 1 : ℕ) : ZMod T))
      (fun q h ↦ by rw [hd.2 q.1 q.2 _ h, mul_zero]),
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hd.1.sum_eq_one, mul_one, hP.2 p.1.1 _ p.1.2 p.2]
  rw [hsum, ENNReal.ofReal_one]

/-- Canonical Ionescu–Tulcea trajectory measure on `ℕ → S × K` pushed forward from admissible
state-action paths `ℕ → AdmissiblePair S K A`. -/
noncomputable def admissibleMdpTrajectoryLaw {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] (A : S → K → Prop)
    (k₀ : S → K) (hk₀ : ∀ i, A i (k₀ i)) {T : ℕ} (P : S → S → ZMod T → K → ℝ)
    (y : S → K → ZMod T → ℝ) (hP : IsAdmissiblePeriodicMDPTransition A T P)
    (hy : IsAdmissibleMDPLPFeasible A P y) : Measure (ℕ → S × K) :=
  have := isMarkovKernel_admissibleStepKernel hP
    (isAdmissiblePeriodicPolicy_admissibleRecoveredPolicy hy hk₀)
  (inhomogMarkovLaw (admissibleInitMeasure A y)
    (admissibleStepKernel A P (admissibleRecoveredPolicy k₀ y))).map (fun ω n ↦ (ω n).1)

/-- Cyclostationarity, probability-measure property, and pathwise action admissibility of
`admissibleMdpTrajectoryLaw`. -/
theorem isCyclostationary_admissibleMdpTrajectoryLaw {S K : Type*} [Fintype S] [Fintype K]
    [MeasurableSpace (S × K)] [DiscreteMeasurableSpace (S × K)] {A : S → K → Prop}
    (k₀ : S → K) (hk₀ : ∀ i, A i (k₀ i)) {T : ℕ} {P : S → S → ZMod T → K → ℝ}
    {y : S → K → ZMod T → ℝ} (hP : IsAdmissiblePeriodicMDPTransition A T P)
    (hy : IsAdmissibleMDPLPFeasible A P y) :
    let Q := admissibleMdpTrajectoryLaw A k₀ hk₀ P y hP hy
    IsProbabilityMeasure Q ∧
      IsCyclostationary (fun t (ω : ℕ → S × K) ↦ ω t) Q T ∧
      Q {ω | ∀ n, A (ω n).1 (ω n).2} = 1 := by
  classical
  let d := admissibleRecoveredPolicy k₀ y
  have hd := isAdmissiblePeriodicPolicy_admissibleRecoveredPolicy hy hk₀
  have := isProbabilityMeasure_admissibleInitMeasure hy
  have := isMarkovKernel_admissibleStepKernel hP hd
  let μ₀ := inhomogMarkovLaw (admissibleInitMeasure A y) (admissibleStepKernel A P d)
  let proj : (ℕ → AdmissiblePair S K A) → (ℕ → S × K) := fun ω n ↦ (ω n).1
  have hproj : Measurable proj :=
    measurable_pi_iff.2 fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
  have hper : ∀ n, admissibleStepKernel A P d (n + T) = admissibleStepKernel A P d n := fun n ↦ by
    ext p s _; simp [admissibleStepKernel, Nat.cast_add]
  have hmarg : ∀ n : ℕ,
      inhomogMarginal (admissibleInitMeasure A y) (admissibleStepKernel A P d) n =
        admissibleSliceMeasure A y (n : ZMod T) := fun n ↦ by
    induction n with
    | zero => rw [inhomogMarginal_zero, Nat.cast_zero]; rfl
    | succ n ih =>
      rw [inhomogMarginal_succ, ih]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      dsimp only [admissibleSliceMeasure]
      rw [lintegral_sum_dirac_adm Finset.univ, sum_dirac_apply_adm Finset.univ _ s hs]
      have hev : ∀ p : AdmissiblePair S K A, admissibleStepKernel A P d n p s =
          ∑ q : AdmissiblePair S K A, ENNReal.ofReal (P p.1.1 q.1.1 (n : ZMod T) p.1.2 *
            d q.1.1 q.1.2 ((n + 1 : ℕ) : ZMod T)) * s.indicator 1 q :=
        fun p ↦ by
          dsimp only [admissibleStepKernel]
          exact sum_dirac_apply_adm Finset.univ _ s hs
      simp_rw [hev, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_mul]; congr 1
      have hcoeff : (∑ p : AdmissiblePair S K A, y p.1.1 p.1.2 (n : ZMod T) *
          (P p.1.1 q.1.1 (n : ZMod T) p.1.2 * d q.1.1 q.1.2 ((n + 1 : ℕ) : ZMod T))) =
          y q.1.1 q.1.2 ((n + 1 : ℕ) : ZMod T) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [sum_admissiblePair A (fun p : S × K ↦ y p.1 p.2 (n : ZMod T) *
          P p.1 q.1.1 (n : ZMod T) p.2) (fun p hp ↦ by rw [hy.2 p.1 p.2 _ hp, zero_mul]),
          Fintype.sum_prod_type, ← hy.1.flow_eq (n : ZMod T) q.1.1, ← Nat.cast_one, ← Nat.cast_add,
          ← stateMarginal_apply, ← policyOccupation_apply,
          congrFun₃ (policyOccupation_admissibleRecoveredPolicy hy k₀) q.1.1 q.1.2
            ((n + 1 : ℕ) : ZMod T)]
      rw [← hcoeff, ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun p _ ↦ (ENNReal.ofReal_mul (hy.1.1 p.1.1 p.1.2 _)).symm
      · exact fun p _ ↦ mul_nonneg (hy.1.1 p.1.1 p.1.2 _)
          (mul_nonneg (hP.1 p.1.1 q.1.1 _ p.1.2 p.2) (hd.1.1 q.1.1 q.1.2 _))
  have hcyc₀ : IsCyclostationary (fun t (ω : ℕ → AdmissiblePair S K A) ↦ ω t) μ₀ T :=
    isCyclostationary_inhomogMarkovLaw hper (by rw [hmarg T, ZMod.natCast_self]; rfl)
  have hcyc₁ : IsCyclostationary (fun t (ω : ℕ → AdmissiblePair S K A) ↦ (ω t).1) μ₀ T :=
    hcyc₀.comp_periodic (fun _ ↦ measurable_subtype_coe) (fun _ _ ↦ rfl)
  refine ⟨⟨by
      change (μ₀.map proj) Set.univ = 1
      rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    hcyc₁.map_coord measurable_subtype_coe, ?_⟩
  have hadm : MeasurableSet {ω : ℕ → S × K | ∀ n, A (ω n).1 (ω n).2} := by
    have heq : {ω : ℕ → S × K | ∀ n, A (ω n).1 (ω n).2} =
        ⋂ n : ℕ, (fun ω : ℕ → S × K ↦ ω n) ⁻¹' {p : S × K | A p.1 p.2} := by ext ω; simp
    rw [heq]; exact MeasurableSet.iInter fun n ↦ (measurable_pi_apply n) MeasurableSet.of_discrete
  change (μ₀.map proj) {ω : ℕ → S × K | ∀ n, A (ω n).1 (ω n).2} = 1
  rw [Measure.map_apply hproj hadm,
    show proj ⁻¹' {ω : ℕ → S × K | ∀ n, A (ω n).1 (ω n).2} = Set.univ from by
      ext ω; simp [proj, (ω _).2],
    measure_univ]

/-- Lifting an admissible `H`-periodic policy preserves `IsAdmissiblePeriodicPolicy A T`. -/
theorem isAdmissiblePeriodicPolicy_liftSubperiodPolicy {S K : Type*} [Fintype K]
    {A : S → K → Prop} {H T : ℕ} {d₀ : S → K → ZMod H → ℝ}
    (hd₀ : IsAdmissiblePeriodicPolicy A H d₀) :
    IsAdmissiblePeriodicPolicy A T (liftSubperiodPolicy d₀) :=
  ⟨isPeriodicPolicy_liftSubperiodPolicy hd₀.1, fun i k t hik ↦ hd₀.2 i k (t.val : ZMod H) hik⟩

/-- Universal domination of admissible subperiod policies by an admissible optimal `T`-periodic LP
solution `y*`. -/
theorem mdpCycleCost_le_liftSubperiodPolicy_admissible {S K : Type*} [Fintype S] [Fintype K]
    {A : S → K → Prop} {H T : ℕ} [NeZero T] (hHT : H ∣ T)
    {P : S → S → ZMod T → K → ℝ} {c : S → K → ZMod T → ℝ} {y : S → K → ZMod T → ℝ}
    (hy : IsAdmissibleMDPLPOptimal A P c y) {d₀ : S → K → ZMod H → ℝ}
    (hd₀ : IsAdmissiblePeriodicPolicy A H d₀) {μ : ZMod T → S → ℝ}
    (hμ : IsCycleStationary (policyTransition P (liftSubperiodPolicy (T := T) d₀)) μ) :
    (∀ i k (n : ℕ), liftSubperiodPolicy (T := T) d₀ i k (n : ZMod T) = d₀ i k (n : ZMod H)) ∧
      mdpCycleCost c y ≤
        ∑ t : ZMod T, ∑ i : S, μ t i * policyStepCost c (liftSubperiodPolicy (T := T) d₀) t i := by
  refine ⟨liftSubperiodPolicy_natCast hHT d₀, ?_⟩
  rw [← mdpCycleCost_policyOccupation]
  have hd := isAdmissiblePeriodicPolicy_liftSubperiodPolicy (T := T) hd₀
  exact hy.2 _ ⟨isMDPLPFeasible_policyOccupation hd.1 hμ,
    fun i k t hik ↦ by rw [policyOccupation_apply, hd.2 i k t hik, mul_zero]⟩

end Papers.arxiv_2409_10455
