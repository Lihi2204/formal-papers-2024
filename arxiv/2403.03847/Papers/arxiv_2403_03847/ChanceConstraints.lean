module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrea Simonetto, "Flexible Optimization for Cyber-Physical and Human Systems",
   arXiv:2403.03847 (v1), https://arxiv.org/abs/2403.03847. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_03847.Formulation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Stochastic Chance Constraints and Chernoff Minimax Reformulation

Formalizes the decision-dependent stochastic chance-constrained flexible optimization problems
(`P_{2,s}`, `P_{3,s}`, and `P_{4,s}`), the Markov–Chernoff conservative bound and
Bonferroni–Chernoff joint repair, non-convexity under decision-dependent distributions, exact
Lagrangian minimax duality, and dual quadratic regularization from Section 2.2 and Section 3.2 of
Andrea Simonetto, *Flexible Optimization for Cyber-Physical and Human Systems*
(`main-arXiv.tex`, `arXiv:2403.03847v1`).

## Main declarations

- **Individual & joint chance feasibility (`P_{2,s}`)**: `indivChanceFeasibleSet`,
  `jointChanceFeasibleSet`, `mem_jointChanceFeasibleSet_iff_isMeasureJCCFeasible`,
  `jointChanceFeasibleSet_subset_indivChanceFeasibleSet`,
  `jointChanceFeasibleSet_eq_indivChanceFeasibleSet_fin_one`,
  `robustIneqSet_subset_jointChanceFeasibleSet`, `robustIneqSet_subset_indivChanceFeasibleSet`.
- **Chernoff surrogate (`P_{3,s}`), Bonferroni repair, & decision-dependent non-convexity**:
  `chernoffConstraint`, `chernoffFeasibleSet`,
  `integrable_exp_constraint_of_support_unitHyperbox`, `prob_violation_le_integral_exp`,
  `chernoffFeasibleSet_subset_indivChanceFeasibleSet`,
  `chernoffFeasibleSet_subset_jointChanceFeasibleSet_fin_one`,
  `jointChanceFeasibleSet_of_sum_integral_exp_le`,
  `chernoffFeasibleSet_div_subset_jointChanceFeasibleSet`,
  `errata_eq7_joint_chernoff_counterexample`, `convexOn_exp_constraint_fixed_z`,
  `convex_chernoffFeasibleSet_const`, `exists_nonconvex_chernoffFeasibleSet_decisionDependent`.
- **Minimax Lagrangian (`P_{4,s}`) & dual quadratic regularization**: `chernoffSamplePayoff`,
  `chernoffMinimaxPayoff`, `chernoffMinimaxPayoff_eq_integral`,
  `sSup_chernoffMinimaxPayoff_eq_of_mem`, `not_bddAbove_chernoffMinimaxPayoff_of_not_mem`,
  `regChernoffSamplePayoff`, `integral_regChernoffSamplePayoff_eq`,
  `strongConvexOn_regChernoffSamplePayoff_y`, `strongConcaveOn_regChernoffSamplePayoff_lam`.

## Source correspondence

Anchored to `main-arXiv.tex` (`arXiv:2403.03847v1`):
- Section 2.2 (`\label{eq.s2}`, `P_{2,s}`, L162–168): `indivChanceFeasibleSet`,
  `jointChanceFeasibleSet`, `mem_jointChanceFeasibleSet_iff_isMeasureJCCFeasible`,
  `jointChanceFeasibleSet_subset_indivChanceFeasibleSet`,
  `jointChanceFeasibleSet_eq_indivChanceFeasibleSet_fin_one`,
  `robustIneqSet_subset_jointChanceFeasibleSet`.
- Section 2.2 (Eq. (7) & `\label{eq.s3}`, `P_{3,s}`, L173–180): `chernoffConstraint`,
  `chernoffFeasibleSet`, `integrable_exp_constraint_of_support_unitHyperbox`,
  `prob_violation_le_integral_exp`, `chernoffFeasibleSet_subset_indivChanceFeasibleSet`,
  `chernoffFeasibleSet_subset_jointChanceFeasibleSet_fin_one`,
  `jointChanceFeasibleSet_of_sum_integral_exp_le`,
  `chernoffFeasibleSet_div_subset_jointChanceFeasibleSet`, `convexOn_exp_constraint_fixed_z`,
  `convex_chernoffFeasibleSet_const`, `exists_nonconvex_chernoffFeasibleSet_decisionDependent`.
- Section 2.2 (`\label{minmax}`, `P_{4,s}`, L182–186) & Section 3.2 (`\label{st.sp}`, L208–211,
  L233): `chernoffSamplePayoff`, `chernoffMinimaxPayoff`, `chernoffMinimaxPayoff_eq_integral`,
  `sSup_chernoffMinimaxPayoff_eq_of_mem`, `not_bddAbove_chernoffMinimaxPayoff_of_not_mem`,
  `regChernoffSamplePayoff`, `integral_regChernoffSamplePayoff_eq`,
  `strongConvexOn_regChernoffSamplePayoff_y`, `strongConcaveOn_regChernoffSamplePayoff_lam`.

## Formalization Notes

- Section 2.2, Eq. (7) (`main-arXiv.tex` L173–175, `arXiv:2403.03847v1`): For `m ≥ 2` component
  inequalities, the componentwise Chernoff bounds `E[exp(h_j(A(y)z + b(y)) / u)] - δ ≤ 0` for
  `j = 1, ..., m` guarantee the individual chance constraints `P[h_j(...) > 0] ≤ δ`
  (`chernoffFeasibleSet_subset_indivChanceFeasibleSet`), and for `m = 1` coincide with the joint
  chance constraint (`chernoffFeasibleSet_subset_jointChanceFeasibleSet_fin_one`), whereas the
  joint event `P[∃ j, h_j(...) > 0] ≤ δ` can exceed `δ` when violation events overlap minimally
  (`errata_eq7_joint_chernoff_counterexample`). Dividing the risk budget as `δ / m` (or bounding
  the sum of exponential expectations by `δ`) restores joint feasibility via Bonferroni union bound
  (`jointChanceFeasibleSet_of_sum_integral_exp_le`,
  `chernoffFeasibleSet_div_subset_jointChanceFeasibleSet`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_03847

/-! ### Individual and joint chance-constrained feasible sets -/

section ChanceFeasibility

/-- Continuity of the realization-to-decision map `z ↦ y.fst + diagMul z y.snd` for fixed `y`. -/
theorem continuous_add_diagMul_z {n : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ y.fst + diagMul z y.snd) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ y.fst + diagMul z y.snd) =
      fun z ↦ Performative.matrixToEuclideanCLM (diagMatrix y.snd) z + y.fst := by
    ext z i; rw [matrixToEuclideanCLM_diagMatrix_snd_add_fst]
  rw [heq]
  exact (Performative.matrixToEuclideanCLM (diagMatrix y.snd)).continuous.add continuous_const

section Explicit
variable {n m : ℕ}
variable (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  Measure (EuclideanSpace ℝ (Fin n)))
variable (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (δ : ℝ)

/-- Individual chance-constrained feasible set requiring every component violation probability
`(D y).real {z | 0 < h (y.fst + diagMul z y.snd) j}` to be at most `δ` on `flexDomain n`. -/
def indivChanceFeasibleSet :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y | y ∈ flexDomain n ∧ ∀ j : Fin m, (D y).real {z | 0 < h (y.fst + diagMul z y.snd) j} ≤ δ}

/-- Definitional unfolding of `indivChanceFeasibleSet`. -/
theorem indivChanceFeasibleSet_def : indivChanceFeasibleSet D h δ =
    {y | y ∈ flexDomain n ∧ ∀ j : Fin m, (D y).real {z | 0 < h (y.fst + diagMul z y.snd) j} ≤ δ} :=
  by rfl

/-- Joint chance-constrained feasible set requiring the joint violation probability
`(D y).real {z | ∃ j, 0 < h (y.fst + diagMul z y.snd) j}` to be at most `δ` on `flexDomain n`. -/
def jointChanceFeasibleSet :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y | y ∈ flexDomain n ∧ (D y).real {z | ∃ j : Fin m, 0 < h (y.fst + diagMul z y.snd) j} ≤ δ}

/-- Definitional unfolding of `jointChanceFeasibleSet`. -/
theorem jointChanceFeasibleSet_def : jointChanceFeasibleSet D h δ =
    {y | y ∈ flexDomain n ∧ (D y).real {z | ∃ j : Fin m, 0 < h (y.fst + diagMul z y.snd) j} ≤ δ} :=
  by rfl
end Explicit

section Implicit
variable {n m : ℕ}
variable {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  Measure (EuclideanSpace ℝ (Fin n))}
variable {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {δ δ₁ δ₂ : ℝ}
variable {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}

/-- Membership characterization for `indivChanceFeasibleSet`. -/
@[simp, grind =]
theorem mem_indivChanceFeasibleSet_iff : y ∈ indivChanceFeasibleSet D h δ ↔
    y ∈ flexDomain n ∧ ∀ j : Fin m, (D y).real {z | 0 < h (y.fst + diagMul z y.snd) j} ≤ δ := by
  rfl

/-- Membership characterization for `jointChanceFeasibleSet`. -/
@[simp, grind =]
theorem mem_jointChanceFeasibleSet_iff : y ∈ jointChanceFeasibleSet D h δ ↔
    y ∈ flexDomain n ∧ (D y).real {z | ∃ j : Fin m, 0 < h (y.fst + diagMul z y.snd) j} ≤ δ := by
  rfl

/-- Monotonicity of `indivChanceFeasibleSet` in the violation tolerance `δ`. -/
theorem indivChanceFeasibleSet_mono_delta (hδ : δ₁ ≤ δ₂) :
    indivChanceFeasibleSet D h δ₁ ⊆ indivChanceFeasibleSet D h δ₂ :=
  fun _ hy ↦ ⟨hy.1, fun j ↦ (hy.2 j).trans hδ⟩

/-- Monotonicity of `jointChanceFeasibleSet` in the violation tolerance `δ`. -/
theorem jointChanceFeasibleSet_mono_delta (hδ : δ₁ ≤ δ₂) :
    jointChanceFeasibleSet D h δ₁ ⊆ jointChanceFeasibleSet D h δ₂ :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans hδ⟩

/-- Equivalence between `jointChanceFeasibleSet` and `ChanceConstrained.IsMeasureJCCFeasible`
under a probability measure `D y` and measurable component constraints. -/
theorem mem_jointChanceFeasibleSet_iff_isMeasureJCCFeasible [IsProbabilityMeasure (D y)]
    (hm : ∀ j : Fin m, Measurable (fun z ↦ h (y.fst + diagMul z y.snd) j)) :
    y ∈ jointChanceFeasibleSet D h δ ↔
      y ∈ flexDomain n ∧ ChanceConstrained.IsMeasureJCCFeasible (D y)
        (fun j y' z ↦ h (y'.fst + diagMul z y'.snd) j) δ y := by
  let g : Fin m → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → ℝ := fun j y' z ↦ h (y'.fst + diagMul z y'.snd) j
  have hcompl : {z : EuclideanSpace ℝ (Fin n) | ∃ j : Fin m, 0 < h (y.fst + diagMul z y.snd) j} =
      (ChanceConstrained.jointSatisfiedEvent g y)ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff,
      ChanceConstrained.mem_jointSatisfiedEvent_iff, ChanceConstrained.jointSatisfied_iff, g]
    push Not; rfl
  have hmeas := ChanceConstrained.measurableSet_jointSatisfiedEvent g y hm
  rw [mem_jointChanceFeasibleSet_iff, ChanceConstrained.isMeasureJCCFeasible_iff, hcompl,
    measureReal_compl hmeas, probReal_univ]
  exact and_congr_right fun _ ↦ ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Continuous-constraint specialization of `mem_jointChanceFeasibleSet_iff_isMeasureJCCFeasible`.
-/
theorem mem_jointChanceFeasibleSet_iff_isMeasureJCCFeasible_of_continuous
    [IsProbabilityMeasure (D y)] (hh : ∀ j : Fin m, Continuous (fun v ↦ h v j)) :
    y ∈ jointChanceFeasibleSet D h δ ↔
      y ∈ flexDomain n ∧ ChanceConstrained.IsMeasureJCCFeasible (D y)
        (fun j y' z ↦ h (y'.fst + diagMul z y'.snd) j) δ y :=
  mem_jointChanceFeasibleSet_iff_isMeasureJCCFeasible fun j ↦
    ((hh j).comp (continuous_add_diagMul_z y)).measurable

/-- Joint chance feasibility implies individual chance feasibility under finite measures. -/
theorem jointChanceFeasibleSet_subset_indivChanceFeasibleSet [∀ y, IsFiniteMeasure (D y)] :
    jointChanceFeasibleSet D h δ ⊆ indivChanceFeasibleSet D h δ := by
  intro y hy
  refine ⟨hy.1, fun j ↦ ?_⟩
  have hsub : {z : EuclideanSpace ℝ (Fin n) | 0 < h (y.fst + diagMul z y.snd) j} ⊆
      {z : EuclideanSpace ℝ (Fin n) | ∃ k : Fin m, 0 < h (y.fst + diagMul z y.snd) k} :=
    fun _ hz ↦ ⟨j, hz⟩
  exact (measureReal_mono hsub).trans hy.2

/-- When `0 ≤ δ` and `D y` is supported on `unitHyperbox n` for every `y ∈ flexDomain n`,
every robust-feasible point in `robustIneqSet h` is joint-chance-feasible. -/
theorem robustIneqSet_subset_jointChanceFeasibleSet (hδ : 0 ≤ δ)
    (hsupp : ∀ y ∈ flexDomain n, D y (unitHyperbox n)ᶜ = 0) :
    robustIneqSet h ⊆ jointChanceFeasibleSet D h δ := by
  intro y hy
  rw [mem_robustIneqSet_iff] at hy
  refine ⟨hy.1, ?_⟩
  have hsub : {z : EuclideanSpace ℝ (Fin n) | ∃ j : Fin m, 0 < h (y.fst + diagMul z y.snd) j} ⊆
      (unitHyperbox n)ᶜ := fun z ⟨j, hj⟩ hz ↦ by linarith [hy.2 z hz j]
  have hzero := measure_mono_null hsub (hsupp y hy.1)
  simpa [Measure.real, hzero] using hδ

/-- Under nonnegative tolerance `0 ≤ δ` and `unitHyperbox n` support, `robustIneqSet h` is also
contained in `indivChanceFeasibleSet D h δ`. -/
theorem robustIneqSet_subset_indivChanceFeasibleSet (hδ : 0 ≤ δ)
    (hsupp : ∀ y ∈ flexDomain n, D y (unitHyperbox n)ᶜ = 0) :
    robustIneqSet h ⊆ indivChanceFeasibleSet D h δ := by
  intro y hy
  rw [mem_robustIneqSet_iff] at hy
  refine ⟨hy.1, fun j ↦ ?_⟩
  have hsub : {z : EuclideanSpace ℝ (Fin n) | 0 < h (y.fst + diagMul z y.snd) j} ⊆
      (unitHyperbox n)ᶜ := by
    intro z hz hbox; rw [Set.mem_ofPred_eq] at hz; linarith [hy.2 z hbox j]
  have hzero := measure_mono_null hsub (hsupp y hy.1)
  simpa [Measure.real, hzero] using hδ
end Implicit

/-- For a single scalar constraint (`Fin 1`), joint and individual chance feasibility coincide. -/
theorem jointChanceFeasibleSet_eq_indivChanceFeasibleSet_fin_one {n : ℕ}
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Fin 1 → ℝ) (δ : ℝ) :
    jointChanceFeasibleSet D h δ = indivChanceFeasibleSet D h δ := by
  ext y
  have hev : {z : EuclideanSpace ℝ (Fin n) | ∃ j : Fin 1, 0 < h (y.fst + diagMul z y.snd) j} =
      {z : EuclideanSpace ℝ (Fin n) | 0 < h (y.fst + diagMul z y.snd) 0} := by
    ext z; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ Fin.fin_one_eq_zero j ▸ hj, fun h0 ↦ ⟨0, h0⟩⟩
  simp only [mem_jointChanceFeasibleSet_iff, mem_indivChanceFeasibleSet_iff, hev]
  exact and_congr_right fun _ ↦ ⟨fun h0 j ↦ Fin.fin_one_eq_zero j ▸ h0, fun hall ↦ hall 0⟩

end ChanceFeasibility

/-! ### Chernoff surrogate constraints, Bonferroni repair, and decision-dependent non-convexity -/

section ChernoffSurrogate

section Explicit
variable {n m : ℕ}
variable (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  Measure (EuclideanSpace ℝ (Fin n)))
variable (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (u δ : ℝ)
variable (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (j : Fin m)

/-- Componentwise Chernoff constraint function
`(∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y)) - δ`. -/
noncomputable def chernoffConstraint : ℝ :=
  (∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y)) - δ
/-- Definitional unfolding of `chernoffConstraint`. -/
theorem chernoffConstraint_def : chernoffConstraint D h u δ =
    fun y' j' ↦ (∫ z, Real.exp (h (y'.fst + diagMul z y'.snd) j' / u) ∂(D y')) - δ := by rfl
/-- Pointwise evaluation of `chernoffConstraint`. -/
@[simp, grind =]
theorem chernoffConstraint_apply : chernoffConstraint D h u δ y j =
    (∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y)) - δ := by rfl

/-- Feasible set for the Chernoff-approximated problem on `flexDomain n`. -/
def chernoffFeasibleSet :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y' | y' ∈ flexDomain n ∧ ∀ j' : Fin m, chernoffConstraint D h u δ y' j' ≤ 0}
/-- Definitional unfolding of `chernoffFeasibleSet`. -/
theorem chernoffFeasibleSet_def : chernoffFeasibleSet D h u δ =
    {y' | y' ∈ flexDomain n ∧ ∀ j' : Fin m, chernoffConstraint D h u δ y' j' ≤ 0} := by rfl
end Explicit

section Properties
variable {n m : ℕ}
variable {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  Measure (EuclideanSpace ℝ (Fin n))}
variable {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {u δ : ℝ}
variable {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} {j : Fin m}

/-- Membership characterization for `chernoffFeasibleSet`. -/
@[simp, grind =]
theorem mem_chernoffFeasibleSet_iff : y ∈ chernoffFeasibleSet D h u δ ↔
    y ∈ flexDomain n ∧ ∀ j : Fin m, chernoffConstraint D h u δ y j ≤ 0 := by rfl

/-- Automatic integrability of `z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)` under any finite
measure `D y` supported on `unitHyperbox n` when `v ↦ h v j` is continuous. -/
theorem integrable_exp_constraint_of_support_unitHyperbox [IsFiniteMeasure (D y)]
    (hsupp : D y (unitHyperbox n)ᶜ = 0) (hcont : Continuous (fun v ↦ h v j)) :
    Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)
  have hF_cont : Continuous F :=
    Real.continuous_exp.comp ((hcont.comp (continuous_add_diagMul_z y)).div_const u)
  obtain ⟨C, hC⟩ := (isCompact_unitHyperbox n).exists_bound_of_continuousOn hF_cont.continuousOn
  have hae : ∀ᵐ z ∂(D y), z ∈ unitHyperbox n := by rwa [ae_iff]
  refine Integrable.of_mem_Icc (-C) C hF_cont.measurable.aemeasurable ?_
  filter_upwards [hae] with z hz
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC z hz)

/-- Markov–Chernoff upper bound on a single component violation probability for `0 < u`. -/
theorem prob_violation_le_integral_exp (hu : 0 < u) [IsFiniteMeasure (D y)]
    (hint : Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y)) :
    (D y).real {z | 0 < h (y.fst + diagMul z y.snd) j} ≤
      ∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)
  have hsub : {z : EuclideanSpace ℝ (Fin n) | 0 < h (y.fst + diagMul z y.snd) j} ⊆
      {z : EuclideanSpace ℝ (Fin n) | 1 ≤ g z} :=
    fun _ hz ↦ Real.one_le_exp (div_pos hz hu).le
  have hmono : (D y).real {z | 0 < h (y.fst + diagMul z y.snd) j} ≤ (D y).real {z | 1 ≤ g z} :=
    measureReal_mono hsub
  have hmarkov : 1 * (D y).real {z | 1 ≤ g z} ≤ ∫ z, g z ∂(D y) :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      hint 1
  linarith

/-- Every Chernoff-feasible decision satisfies all individual chance constraints when `0 < u`. -/
theorem chernoffFeasibleSet_subset_indivChanceFeasibleSet (hu : 0 < u)
    [∀ y, IsFiniteMeasure (D y)]
    (hint : ∀ y ∈ flexDomain n, ∀ j : Fin m,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y)) :
    chernoffFeasibleSet D h u δ ⊆ indivChanceFeasibleSet D h δ := by
  intro y hy
  refine ⟨hy.1, fun j ↦ ?_⟩
  have hbound := prob_violation_le_integral_exp hu (hint y hy.1 j)
  have hcher := hy.2 j
  rw [chernoffConstraint_apply] at hcher
  linarith

/-- Bonferroni–Chernoff sufficient condition for joint chance feasibility: bounding the sum of
exponential expectations across `j : Fin m` by `δ` guarantees `y ∈ jointChanceFeasibleSet D h δ`.
-/
theorem jointChanceFeasibleSet_of_sum_integral_exp_le (hy : y ∈ flexDomain n) (hu : 0 < u)
    [IsFiniteMeasure (D y)]
    (hint : ∀ j : Fin m,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y))
    (hsum : (∑ j : Fin m, ∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y)) ≤ δ) :
    y ∈ jointChanceFeasibleSet D h δ := by
  refine ⟨hy, ?_⟩
  rw [Set.ofPred_exists]
  calc
    (D y).real (⋃ j : Fin m, {z | 0 < h (y.fst + diagMul z y.snd) j}) ≤
        ∑ j : Fin m, (D y).real {z | 0 < h (y.fst + diagMul z y.snd) j} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin m, ∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y) :=
      Finset.sum_le_sum fun j _ ↦ prob_violation_le_integral_exp hu (hint j)
    _ ≤ δ := hsum

/-- Bonferroni–Chernoff risk-splitting inclusion: for `0 < m` and `0 < u`, tightening the
per-constraint Chernoff budget to `δ / m` ensures joint chance feasibility at level `δ`. -/
theorem chernoffFeasibleSet_div_subset_jointChanceFeasibleSet (hm : 0 < m) (hu : 0 < u)
    [∀ y, IsFiniteMeasure (D y)]
    (hint : ∀ y ∈ flexDomain n, ∀ j : Fin m,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y)) :
    chernoffFeasibleSet D h u (δ / m) ⊆ jointChanceFeasibleSet D h δ := by
  intro y hy
  refine jointChanceFeasibleSet_of_sum_integral_exp_le hy.1 hu (hint y hy.1) ?_
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    (∑ j : Fin m, ∫ z, Real.exp (h (y.fst + diagMul z y.snd) j / u) ∂(D y)) ≤
        ∑ _j : Fin m, (δ / m) := Finset.sum_le_sum fun j _ ↦ by
      have hj := hy.2 j; rw [chernoffConstraint_apply] at hj; linarith
    _ = (m : ℝ) * (δ / m) := by simp
    _ = δ := mul_div_cancel₀ δ hm_ne

/-- For fixed realization `z` and `0 < u`, convexity of `v ↦ h v j` implies convexity of
`y ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)` on `flexDomain n`. -/
theorem convexOn_exp_constraint_fixed_z (z : EuclideanSpace ℝ (Fin n)) (hu : 0 < u)
    (hh : ConvexOn ℝ Set.univ (fun v ↦ h v j)) :
    ConvexOn ℝ (flexDomain n) (fun y ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) := by
  refine ⟨convex_flexDomain n, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • y₁ + b • y₂).fst + diagMul z (a • y₁ + b • y₂).snd =
      a • (y₁.fst + diagMul z y₁.snd) + b • (y₂.fst + diagMul z y₂.snd) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd,
      WithLp.smul_snd, diagMul_apply, smul_eq_mul]
    ring
  have hh_ineq := hh.2 (mem_univ (y₁.fst + diagMul z y₁.snd))
    (mem_univ (y₂.fst + diagMul z y₂.snd)) ha hb hab
  simp only [smul_eq_mul] at hh_ineq ⊢
  rw [hcomb]
  have hdiv : h (a • (y₁.fst + diagMul z y₁.snd) + b • (y₂.fst + diagMul z y₂.snd)) j / u ≤
      a * (h (y₁.fst + diagMul z y₁.snd) j / u) +
        b * (h (y₂.fst + diagMul z y₂.snd) j / u) :=
    (div_le_div_of_nonneg_right hh_ineq hu.le).trans_eq (by ring)
  exact (Real.exp_le_exp.mpr hdiv).trans
    (by simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)

/-- Under a decision-independent measure `fun _ ↦ μ` and `0 < u`, `chernoffFeasibleSet` is convex
whenever each `v ↦ h v j` is convex and the exponential terms are integrable on `flexDomain n`. -/
theorem convex_chernoffFeasibleSet_const {μ : Measure (EuclideanSpace ℝ (Fin n))} (hu : 0 < u)
    (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun v ↦ h v j))
    (hint : ∀ y ∈ flexDomain n, ∀ j : Fin m,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) μ) :
    Convex ℝ (chernoffFeasibleSet (fun _ ↦ μ) h u δ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hy_dom := convex_flexDomain n hy₁.1 hy₂.1 ha hb hab
  refine ⟨hy_dom, fun j ↦ ?_⟩
  rw [chernoffConstraint_apply]
  have hint₁ := hint y₁ hy₁.1 j
  have hint₂ := hint y₂ hy₂.1 j
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
      Real.exp (h ((a • y₁ + b • y₂).fst + diagMul z (a • y₁ + b • y₂).snd) j / u) ≤
        a * Real.exp (h (y₁.fst + diagMul z y₁.snd) j / u) +
          b * Real.exp (h (y₂.fst + diagMul z y₂.snd) j / u) := fun z ↦ by
    simpa only [smul_eq_mul] using
      (convexOn_exp_constraint_fixed_z z hu (hh j)).2 hy₁.1 hy₂.1 ha hb hab
  have hint_rhs : Integrable
      (fun z ↦ a * Real.exp (h (y₁.fst + diagMul z y₁.snd) j / u) +
        b * Real.exp (h (y₂.fst + diagMul z y₂.snd) j / u)) μ :=
    (hint₁.const_mul a).add (hint₂.const_mul b)
  have hint_le : ∫ z,
      Real.exp (h ((a • y₁ + b • y₂).fst + diagMul z (a • y₁ + b • y₂).snd) j / u) ∂μ ≤
      a * ∫ z, Real.exp (h (y₁.fst + diagMul z y₁.snd) j / u) ∂μ +
        b * ∫ z, Real.exp (h (y₂.fst + diagMul z y₂.snd) j / u) ∂μ :=
    (integral_mono (hint _ hy_dom j) hint_rhs hpt).trans_eq
      (by rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b), integral_const_mul,
            integral_const_mul])
  have h₁ := hy₁.2 j; have h₂ := hy₂.2 j
  rw [chernoffConstraint_apply] at h₁ h₂
  have ha₁ : a * ∫ z, Real.exp (h (y₁.fst + diagMul z y₁.snd) j / u) ∂μ ≤ a * δ :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hb₂ : b * ∫ z, Real.exp (h (y₂.fst + diagMul z y₂.snd) j / u) ∂μ ≤ b * δ :=
    mul_le_mul_of_nonneg_left (by linarith) hb
  obtain rfl := eq_sub_of_add_eq hab
  linarith
end Properties

/-- For a single scalar constraint (`Fin 1`), Chernoff feasibility implies joint chance
feasibility when `0 < u`. -/
theorem chernoffFeasibleSet_subset_jointChanceFeasibleSet_fin_one {n : ℕ}
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Fin 1 → ℝ} {u δ : ℝ} (hu : 0 < u)
    [∀ y, IsFiniteMeasure (D y)]
    (hint : ∀ y ∈ flexDomain n, ∀ j : Fin 1,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y)) :
    chernoffFeasibleSet D h u δ ⊆ jointChanceFeasibleSet D h δ := by
  rw [jointChanceFeasibleSet_eq_indivChanceFeasibleSet_fin_one]
  exact chernoffFeasibleSet_subset_indivChanceFeasibleSet hu hint

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ (1 - t)⁻¹ := by
  have h1 : 1 - t ≤ (Real.exp t)⁻¹ :=
    Real.exp_neg t ▸ (by linarith [Real.add_one_le_exp (-t)])
  exact (le_inv_comm₀ (by linarith) (Real.exp_pos t)).mp h1

/-- Concrete two-constraint (`n = 2`, `m = 2`) counterexample showing that componentwise Chernoff
feasibility at tolerance `δ` does not imply joint chance feasibility at tolerance `δ`, even under
all standing assumptions (probability measure supported on `unitHyperbox 2`, `0 < u`,
`δ ∈ [0, 1]`, and continuous convex affine constraint components). -/
theorem errata_eq7_joint_chernoff_counterexample :
    ∃ (D : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        Measure (EuclideanSpace ℝ (Fin 2)))
      (h : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (u δ : ℝ)
      (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      0 < u ∧ δ ∈ Set.Icc 0 1 ∧ IsProbabilityMeasure (D y) ∧ D y (unitHyperbox 2)ᶜ = 0 ∧
        (∀ j : Fin 2, ConvexOn ℝ Set.univ (fun v ↦ h v j)) ∧
        (∀ j : Fin 2, Continuous (fun v ↦ h v j)) ∧
        y ∈ chernoffFeasibleSet D h u δ ∧ y ∉ jointChanceFeasibleSet D h δ := by
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let w₁ : ℝ≥0 := 7 / 20
  let w₀ : ℝ≥0 := 6 / 20
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (w₁ : ℝ≥0∞) • Measure.dirac z₁ + (w₁ : ℝ≥0∞) • Measure.dirac z₂ +
      (w₀ : ℝ≥0∞) • Measure.dirac z₀
  let D : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
      Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ μ₀
  let h : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun v j ↦ 4 * v j - 39 / 10
  let y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (0, WithLp.toLp 2 ![1, 1])
  have hz₁_box : z₁ ∈ unitHyperbox 2 :=
    mem_unitHyperbox_iff.mpr fun i ↦ by fin_cases i <;> norm_num [z₁]
  have hz₂_box : z₂ ∈ unitHyperbox 2 :=
    mem_unitHyperbox_iff.mpr fun i ↦ by fin_cases i <;> norm_num [z₂]
  have hz₀_box : z₀ ∈ unitHyperbox 2 :=
    mem_unitHyperbox_iff.mpr fun i ↦ by fin_cases i <;> norm_num [z₀]
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      mul_one, ← ENNReal.coe_add]
    have hwsum : w₁ + w₁ + w₀ = 1 := by norm_num [w₁, w₀]
    simp [hwsum]⟩
  have hsupp : μ₀ (unitHyperbox 2)ᶜ = 0 := by
    simp only [μ₀, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' z₁ (measurableSet_unitHyperbox 2).compl,
      Measure.dirac_apply' z₂ (measurableSet_unitHyperbox 2).compl,
      Measure.dirac_apply' z₀ (measurableSet_unitHyperbox 2).compl]
    simp [hz₁_box, hz₂_box, hz₀_box]
  have hy_dom : y ∈ flexDomain 2 :=
    mem_flexDomain_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y]
  have hy_eval : ∀ z : EuclideanSpace ℝ (Fin 2), y.fst + diagMul z y.snd = z := fun z ↦ by
    ext i; fin_cases i <;> simp [y]
  refine ⟨D, h, 1, 3 / 5, y, by norm_num, ⟨by norm_num, by norm_num⟩, hprob, hsupp, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b _ _ hab ↦ ?_⟩
    simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain rfl := eq_sub_of_add_eq hab; linarith
  · exact fun j ↦ (continuous_const.mul (PiLp.continuous_apply 2 _ j)).sub continuous_const
  · refine ⟨hy_dom, fun j ↦ ?_⟩
    rw [chernoffConstraint_apply]
    have hint_f : ∀ z : EuclideanSpace ℝ (Fin 2),
        Integrable (fun z' ↦ Real.exp (h (y.fst + diagMul z' y.snd) j / 1)) (Measure.dirac z) :=
      fun _ ↦ integrable_dirac (by simp)
    have hint₁ := (hint_f z₁).smul_measure (c := (w₁ : ℝ≥0∞)) ENNReal.coe_ne_top
    have hint₂ := (hint_f z₂).smul_measure (c := (w₁ : ℝ≥0∞)) ENNReal.coe_ne_top
    have hint₀ := (hint_f z₀).smul_measure (c := (w₀ : ℝ≥0∞)) ENNReal.coe_ne_top
    change (∫ z', Real.exp (h (y.fst + diagMul z' y.snd) j / 1) ∂μ₀) - 3 / 5 ≤ 0
    rw [integral_add_measure (hint₁.add_measure hint₂) hint₀, integral_add_measure hint₁ hint₂]
    simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul, hy_eval,
      div_one]
    have hw₁r : (w₁ : ℝ) = 7 / 20 := by norm_num [w₁]
    have hw₀r : (w₀ : ℝ) = 6 / 20 := by norm_num [w₀]
    rw [hw₁r, hw₀r]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · have hb₁ := (exp_le_inv_one_sub (t := h z₁ 0) (by norm_num [h, z₁])).trans_eq
        (by norm_num [h, z₁] : (1 - h z₁ 0)⁻¹ = 10 / 9)
      have hb₂ := (exp_le_inv_one_sub (t := h z₂ 0) (by norm_num [h, z₂])).trans_eq
        (by norm_num [h, z₂] : (1 - h z₂ 0)⁻¹ = 10 / 49)
      have hb₀ := (exp_le_inv_one_sub (t := h z₀ 0) (by norm_num [h, z₀])).trans_eq
        (by norm_num [h, z₀] : (1 - h z₀ 0)⁻¹ = 10 / 89)
      linarith
    · have hb₁ := (exp_le_inv_one_sub (t := h z₁ 1) (by norm_num [h, z₁])).trans_eq
        (by norm_num [h, z₁] : (1 - h z₁ 1)⁻¹ = 10 / 49)
      have hb₂ := (exp_le_inv_one_sub (t := h z₂ 1) (by norm_num [h, z₂])).trans_eq
        (by norm_num [h, z₂] : (1 - h z₂ 1)⁻¹ = 10 / 9)
      have hb₀ := (exp_le_inv_one_sub (t := h z₀ 1) (by norm_num [h, z₀])).trans_eq
        (by norm_num [h, z₀] : (1 - h z₀ 1)⁻¹ = 10 / 89)
      linarith
  · rw [mem_jointChanceFeasibleSet_iff]
    rintro ⟨_, hle⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {z₁, z₂}
    have hS_meas : MeasurableSet S :=
      (Set.finite_insert.mpr (Set.finite_singleton z₂)).measurableSet
    have hS_sub : S ⊆ {z | ∃ j : Fin 2, 0 < h (y.fst + diagMul z y.snd) j} := by
      rintro z (rfl | rfl)
      · exact ⟨0, by simp [hy_eval]; norm_num [h, z₁]⟩
      · exact ⟨1, by simp [hy_eval]; norm_num [h, z₂]⟩
    have hz_ne : z₀ ∉ S := by
      rintro (h01 | h02)
      · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01; norm_num [z₀, z₁] at hc
      · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h02; norm_num [z₀, z₂] at hc
    have hμS : μ₀ S = ((w₁ + w₁ : ℝ≥0) : ℝ≥0∞) := by
      simp only [μ₀, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' z₁ hS_meas, Measure.dirac_apply' z₂ hS_meas,
        Measure.dirac_apply' z₀ hS_meas]
      have hz₁S : z₁ ∈ S := Set.mem_insert z₁ {z₂}
      have hz₂S : z₂ ∈ S := Set.mem_insert_of_mem z₁ rfl
      simp [hz₁S, hz₂S, hz_ne, ENNReal.coe_add]
    have hS_real : μ₀.real S = 7 / 10 := by
      rw [Measure.real, hμS, ENNReal.coe_toReal]; norm_num [w₁]
    have hmono := measureReal_mono (μ := μ₀) hS_sub
    change μ₀.real {z | ∃ j : Fin 2, 0 < h (y.fst + diagMul z y.snd) j} ≤ 3 / 5 at hle
    linarith

/-- Under decision-dependent distributions `D y` supported on `unitHyperbox 1`,
`chernoffFeasibleSet D h u δ` need not be convex even for linear continuous `h`, `0 < u`, and
`δ ∈ [0, 1]`. -/
theorem exists_nonconvex_chernoffFeasibleSet_decisionDependent :
    ∃ (D : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        Measure (EuclideanSpace ℝ (Fin 1)))
      (h : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) (u δ : ℝ),
      0 < u ∧ δ ∈ Set.Icc 0 1 ∧ (∀ y, IsProbabilityMeasure (D y)) ∧
        (∀ y, D y (unitHyperbox 1)ᶜ = 0) ∧
        (∀ j : Fin 1, ConvexOn ℝ Set.univ (fun v ↦ h v j)) ∧
        (∀ j : Fin 1, Continuous (fun v ↦ h v j)) ∧
        ¬ Convex ℝ (chernoffFeasibleSet D h u δ) := by
  let zMap : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 (fun _ ↦ max (-1 : ℝ) (min 1 (3 - 4 * y.fst 0)))
  let D : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      Measure (EuclideanSpace ℝ (Fin 1)) := fun y ↦ Measure.dirac (zMap y)
  let h : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun v _ ↦ v 0
  have hz_box : ∀ y, zMap y ∈ unitHyperbox 1 := fun y ↦
    mem_unitHyperbox_iff.mpr fun i ↦ by
      fin_cases i
      simp only [zMap, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff]
      exact ⟨Or.inl le_rfl, ⟨by norm_num, Or.inl le_rfl⟩⟩
  refine ⟨D, h, 1, 1, by norm_num, ⟨by norm_num, le_rfl⟩,
    fun y ↦ Measure.dirac.isProbabilityMeasure,
    fun y ↦ by rw [Measure.dirac_apply' _ (measurableSet_unitHyperbox 1).compl]; simp [hz_box y],
    fun _ ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [h]⟩,
    fun _ ↦ PiLp.continuous_apply 2 _ 0, ?_⟩
  intro hconv
  let y₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![0], WithLp.toLp 2 ![0])
  let y₂ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![1], WithLp.toLp 2 ![2])
  have hy₁ : y₁ ∈ chernoffFeasibleSet D h 1 1 :=
    ⟨mem_flexDomain_iff.mpr fun i ↦ by fin_cases i; norm_num [y₁],
      fun j ↦ by fin_cases j; simp [chernoffConstraint_apply, D, h, y₁]⟩
  have hy₂ : y₂ ∈ chernoffFeasibleSet D h 1 1 := by
    refine ⟨mem_flexDomain_iff.mpr fun i ↦ by fin_cases i; norm_num [y₂], fun j ↦ ?_⟩
    fin_cases j
    have hz₂ : zMap y₂ 0 = -1 := by norm_num [zMap, y₂]
    simp only [chernoffConstraint_apply, D, integral_dirac, h, PiLp.add_apply, diagMul_apply,
      hz₂, y₂, WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_zero, div_one, sub_nonpos,
      Real.exp_le_one_iff]
    norm_num
  have hmid0 := (hconv hy₁ hy₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).2 0
  have hz_mid : zMap ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) 0 = 1 := by
    simp only [zMap, WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, y₁, y₂, WithLp.toLp_fst, Matrix.cons_val_zero]
    norm_num
  simp only [chernoffConstraint_apply, D, integral_dirac, h, PiLp.add_apply, PiLp.smul_apply,
    WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, diagMul_apply,
    smul_eq_mul, hz_mid, y₁, y₂, WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_zero,
    div_one, sub_nonpos, Real.exp_le_one_iff] at hmid0
  linarith

end ChernoffSurrogate

/-! ### Minimax Lagrangian formulation and dual quadratic regularization -/

section MinimaxAndRegularization

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_real t ht), ih ht]

section Explicit
variable {n m : ℕ}
variable (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  Measure (EuclideanSpace ℝ (Fin n)))
variable (g : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (u δ ν : ℝ)
variable (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
variable (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n))

/-- Sample-level Chernoff Lagrangian payoff
`g y + ∑ j, lam j * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ)`. -/
noncomputable def chernoffSamplePayoff : ℝ :=
  g y + ∑ j : Fin m, lam j * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ)
/-- Definitional unfolding of `chernoffSamplePayoff`. -/
theorem chernoffSamplePayoff_def : chernoffSamplePayoff g h u δ = fun y' lam' z' ↦
    g y' + ∑ j : Fin m, lam' j * (Real.exp (h (y'.fst + diagMul z' y'.snd) j / u) - δ) := by rfl
/-- Pointwise evaluation of `chernoffSamplePayoff`. -/
@[simp, grind =]
theorem chernoffSamplePayoff_apply : chernoffSamplePayoff g h u δ y lam z =
    g y + ∑ j : Fin m, lam j * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ) := by rfl

/-- Expected Chernoff minimax Lagrangian payoff
`g y + ∑ j, lam j * chernoffConstraint D h u δ y j`. -/
noncomputable def chernoffMinimaxPayoff : ℝ :=
  g y + ∑ j : Fin m, lam j * chernoffConstraint D h u δ y j
/-- Definitional unfolding of `chernoffMinimaxPayoff`. -/
theorem chernoffMinimaxPayoff_def : chernoffMinimaxPayoff D g h u δ =
    fun y' lam' ↦ g y' + ∑ j : Fin m, lam' j * chernoffConstraint D h u δ y' j := by rfl
/-- Pointwise evaluation of `chernoffMinimaxPayoff`. -/
@[simp, grind =]
theorem chernoffMinimaxPayoff_apply : chernoffMinimaxPayoff D g h u δ y lam =
    g y + ∑ j : Fin m, lam j * chernoffConstraint D h u δ y j := by rfl

/-- Dual-regularized sample Chernoff payoff subtracting `(ν / 2) * ‖lam‖ ^ 2`. -/
noncomputable def regChernoffSamplePayoff : ℝ :=
  chernoffSamplePayoff g h u δ y lam z - (ν / 2) * ‖lam‖ ^ 2
/-- Definitional unfolding of `regChernoffSamplePayoff`. -/
theorem regChernoffSamplePayoff_def : regChernoffSamplePayoff g h u δ ν =
    fun y' lam' z' ↦ chernoffSamplePayoff g h u δ y' lam' z' - (ν / 2) * ‖lam'‖ ^ 2 := by rfl
/-- Pointwise evaluation of `regChernoffSamplePayoff`. -/
@[simp, grind =]
theorem regChernoffSamplePayoff_apply : regChernoffSamplePayoff g h u δ ν y lam z =
    chernoffSamplePayoff g h u δ y lam z - (ν / 2) * ‖lam‖ ^ 2 := by rfl
end Explicit

section Properties
variable {n m : ℕ}
variable {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  Measure (EuclideanSpace ℝ (Fin n))}
variable {g : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
variable {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {u δ ν μ : ℝ}
variable {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}

/-- Under a probability measure `D y` and integrable exponential constraint terms,
`chernoffMinimaxPayoff` equals the expectation of `chernoffSamplePayoff`. -/
theorem chernoffMinimaxPayoff_eq_integral (lam : EuclideanSpace ℝ (Fin m))
    [IsProbabilityMeasure (D y)]
    (hint : ∀ j : Fin m,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y)) :
    chernoffMinimaxPayoff D g h u δ y lam =
      ∫ z, chernoffSamplePayoff g h u δ y lam z ∂(D y) := by
  have hint_term : ∀ j : Fin m,
      Integrable (fun z ↦ lam j * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ)) (D y) :=
    fun j ↦ ((hint j).sub (integrable_const δ)).const_mul (lam j)
  have hint_sum := integrable_finset_sum_real Finset.univ fun j _ ↦ hint_term j
  simp only [chernoffSamplePayoff_apply]
  rw [integral_add (integrable_const (g y)) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finset_sum_real Finset.univ fun j _ ↦ hint_term j, chernoffMinimaxPayoff_apply]
  refine congrArg (g y + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [integral_const_mul, integral_sub (hint j) (integrable_const δ), integral_const,
    probReal_univ, one_smul, chernoffConstraint_apply]

/-- For a Chernoff-feasible decision `y`, maximizing `chernoffMinimaxPayoff D g h u δ y` over the
nonnegative orthant `Performative.nonnegOrthant m` attains the objective value `g y` (at `0`). -/
theorem sSup_chernoffMinimaxPayoff_eq_of_mem (hy : y ∈ chernoffFeasibleSet D h u δ) :
    sSup ((chernoffMinimaxPayoff D g h u δ y) '' Performative.nonnegOrthant m) = g y := by
  refine IsGreatest.csSup_eq ⟨⟨0, Performative.zero_mem_nonnegOrthant m, by simp⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  rw [chernoffMinimaxPayoff_apply]
  have hsum : ∑ j : Fin m, lam j * chernoffConstraint D h u δ y j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (Performative.mem_nonnegOrthant_iff.mp hlam j) (hy.2 j)
  linarith

/-- For a decision `y ∈ flexDomain n` violating the Chernoff constraints, the dual image
`(chernoffMinimaxPayoff D g h u δ y) '' Performative.nonnegOrthant m` is unbounded above. -/
theorem not_bddAbove_chernoffMinimaxPayoff_of_not_mem (hy_dom : y ∈ flexDomain n)
    (hy_not : y ∉ chernoffFeasibleSet D h u δ) :
    ¬ BddAbove ((chernoffMinimaxPayoff D g h u δ y) '' Performative.nonnegOrthant m) := by
  rw [mem_chernoffFeasibleSet_iff, not_and] at hy_not
  have hnot := hy_not hy_dom
  push Not at hnot
  rcases hnot with ⟨j₀, hc⟩
  rintro ⟨B, hB⟩
  classical
  let c : ℝ := chernoffConstraint D h u δ y j₀
  let t : ℝ := max 0 ((B - g y + 1) / c)
  let lam : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ if j = j₀ then t else 0)
  have hlam : lam ∈ Performative.nonnegOrthant m :=
    Performative.mem_nonnegOrthant_iff.mpr fun j ↦ by by_cases hj : j = j₀ <;> simp [lam, hj, t]
  have hub := hB ⟨lam, hlam, rfl⟩
  have heval : chernoffMinimaxPayoff D g h u δ y lam = g y + t * c := by
    simp [chernoffMinimaxPayoff_apply, lam, c]
  have htc : B - g y + 1 ≤ t * c := (div_le_iff₀ hc).mp (le_max_right 0 ((B - g y + 1) / c))
  linarith

/-- Expectation of `regChernoffSamplePayoff` under a probability measure `D y`. -/
theorem integral_regChernoffSamplePayoff_eq (lam : EuclideanSpace ℝ (Fin m))
    [IsProbabilityMeasure (D y)]
    (hint : ∀ j : Fin m,
      Integrable (fun z ↦ Real.exp (h (y.fst + diagMul z y.snd) j / u)) (D y)) :
    ∫ z, regChernoffSamplePayoff g h u δ ν y lam z ∂(D y) =
      chernoffMinimaxPayoff D g h u δ y lam - (ν / 2) * ‖lam‖ ^ 2 := by
  have hint_pay : Integrable (fun z ↦ chernoffSamplePayoff g h u δ y lam z) (D y) := by
    simp only [chernoffSamplePayoff_apply]
    exact (integrable_const (g y)).add (integrable_finset_sum_real Finset.univ fun j _ ↦
      (((hint j).sub (integrable_const δ)).const_mul (lam j)))
  simp only [regChernoffSamplePayoff_apply]
  rw [integral_sub hint_pay (integrable_const _), ← chernoffMinimaxPayoff_eq_integral lam hint,
    integral_const, probReal_univ, one_smul]

/-- Strong convexity of `y ↦ regChernoffSamplePayoff g h u δ ν y lam z` with modulus `μ` on
`flexDomain n` whenever `0 < u`, `g` is `μ`-strongly convex on `flexDomain n`, each `v ↦ h v j` is
convex, and `lam ∈ Performative.nonnegOrthant m`. -/
theorem strongConvexOn_regChernoffSamplePayoff_y {lam : EuclideanSpace ℝ (Fin m)}
    (z : EuclideanSpace ℝ (Fin n)) (hu : 0 < u) (hg : StrongConvexOn (flexDomain n) μ g)
    (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun v ↦ h v j))
    (hlam : lam ∈ Performative.nonnegOrthant m) :
    StrongConvexOn (flexDomain n) μ
      (fun y ↦ regChernoffSamplePayoff g h u δ ν y lam z) := by
  refine ⟨convex_flexDomain n, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hg_sc := hg.2 hy₁ hy₂ ha hb hab
  simp only [smul_eq_mul] at hg_sc ⊢
  have hsum_ineq :
      ∑ j : Fin m, lam j *
          (Real.exp (h ((a • y₁ + b • y₂).fst + diagMul z (a • y₁ + b • y₂).snd) j / u) - δ) ≤
        a * (∑ j : Fin m, lam j * (Real.exp (h (y₁.fst + diagMul z y₁.snd) j / u) - δ)) +
          b * (∑ j : Fin m, lam j * (Real.exp (h (y₂.fst + diagMul z y₂.snd) j / u) - δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hexp := (convexOn_exp_constraint_fixed_z z hu (hh j)).2 hy₁ hy₂ ha hb hab
    simp only [smul_eq_mul] at hexp
    have hsub :
        Real.exp (h ((a • y₁ + b • y₂).fst + diagMul z (a • y₁ + b • y₂).snd) j / u) - δ ≤
          a * (Real.exp (h (y₁.fst + diagMul z y₁.snd) j / u) - δ) +
            b * (Real.exp (h (y₂.fst + diagMul z y₂.snd) j / u) - δ) := by
      have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
      rw [ha_eq] at hexp ⊢; linarith
    linarith [mul_le_mul_of_nonneg_left hsub (Performative.mem_nonnegOrthant_iff.mp hlam j)]
  simp only [regChernoffSamplePayoff_apply, chernoffSamplePayoff_apply]
  obtain rfl := eq_sub_of_add_eq hab
  linarith

/-- Strong concavity of `lam ↦ regChernoffSamplePayoff g h u δ ν y lam z` with modulus `μ` on
`Performative.nonnegOrthant m` whenever `μ ≤ ν`. -/
theorem strongConcaveOn_regChernoffSamplePayoff_lam (z : EuclideanSpace ℝ (Fin n))
    (hμν : μ ≤ ν) :
    StrongConcaveOn (Performative.nonnegOrthant m) μ
      (fun lam ↦ regChernoffSamplePayoff g h u δ ν y lam z) := by
  refine StrongConcaveOn.mono hμν ?_
  rw [strongConcaveOn_iff_convex]
  refine ⟨Performative.convex_nonnegOrthant m, fun lam₁ _ lam₂ _ a b _ _ hab ↦ ?_⟩
  simp only [regChernoffSamplePayoff_apply, chernoffSamplePayoff_apply, sub_add_cancel,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin :
      a * (∑ j : Fin m, lam₁ j * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ)) +
          b * (∑ j : Fin m, lam₂ j * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ)) =
        ∑ j : Fin m,
          (a * lam₁ j + b * lam₂ j) * (Real.exp (h (y.fst + diagMul z y.snd) j / u) - δ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain rfl := eq_sub_of_add_eq hab
  linarith
end Properties

end MinimaxAndRegularization

end Papers.arxiv_2403_03847
