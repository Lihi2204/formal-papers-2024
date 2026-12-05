module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Penn, Lee M. Gunderson, Gecia
   Bravo-Hermsdorff, Ricardo Silva, David S. Watson, "BudgetIV: Optimal Partial Identification
   of Causal Effects with Mostly Invalid Instruments", arXiv:2411.06913 (v1),
   https://arxiv.org/abs/2411.06913. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06913.ProblemSetup
public import Papers.arxiv_2411_06913.BudgetConstraints
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unidentifiability Test, Algorithm Structure, and $L_0$ Cardinality Bounds

This module formalizes the unidentifiability characterization, algorithm structure theorems,
$L_0$-norm solution-set cardinality bounds, and structural equation model counterexamples for
`BudgetIV` from `arXiv:2411.06913v1`:

- **Unidentifiability characterization and decision procedure**: defines `irrelevantIndexSet`,
  `unidentifiableProbe`, and `decideUnidentifiable`; proves exact equivalence with
  `solutionMap (budgetSet spec) βΦ βy = Set.univ` (`solutionMap_budgetSet_eq_univ_iff`,
  `decideUnidentifiable_eq_true_iff`) and impossibility of unidentifiability under strong
  instrument association when `0 < K` (`solutionMap_budgetSet_ne_univ_of_strongAssoc`).
- **Algorithm structural theorems**: defines `cuboidSolutionSet` and `alg1MaxGroupIndex`; proves
  convexity of each cuboid solution set (`convex_cuboidSolutionSet`), the finite cuboid union
  decomposition of `solutionMap (budgetSet spec)` and its ATE images
  (`solutionMap_budgetSet_eq_iUnion_SigmaBMax`, `ate_image_solutionMap_eq_iUnion`), the group-index
  upper bound (`groupIndex_le_alg1MaxGroupIndex`), and soundness and completeness of the scalar
  critical-knot solver (`budgetIVScalar_sound_and_complete`).
- **$L_0$-norm cardinality bounds and tightness**: defines `l0SolutionSet` and
  `InGeneralPosition`; proves repaired scalar bounds (`finite_l0SolutionSet_scalar`,
  `ncard_l0SolutionSet_scalar_le`, `ncard_l0SolutionSet_scalar_le_dZ`,
  `ncard_l0SolutionSet_scalar_le_one_of_two_mul_gt`, `exists_ncard_l0SolutionSet_scalar_eq`),
  Vandermonde general position (`vandermonde_inGeneralPosition`), strong association from general
  position (`strongAssoc_of_inGeneralPosition`), general multidimensional $L_0$ finiteness,
  combinatorial and line-counting upper bounds, and tightness
  (`finite_l0SolutionSet_of_inGeneralPosition`, `ncard_l0SolutionSet_le_choose`,
  `ncard_l0SolutionSet_le_line_bound`, `exists_ncard_l0SolutionSet_eq_choose`), and
  multidimensional point-identification / non-uniqueness dichotomies
  (`ncard_l0SolutionSet_le_one_of_two_mul_gt`, `ncard_l0SolutionSet_full_le_one`,
  `exists_two_mem_l0SolutionSet_of_two_mul_le`).
- **Structural equation model counterexamples**: constructs explicit product-Rademacher SEMs
  witnessing the Section 3.2 statement discrepancies (`exists_thm3_counterexample_sem`,
  `exists_cor32_counterexample_sem`, `exists_cor31_counterexample_sem`).

## Source correspondence

- `IndividualSections/2Problem_setup.tex` & `8Appendix.tex`
  (Section 3.1, Theorem 6, Appendix B.2): unidentifiability characterization and decision procedure.
- `IndividualSections/3The_BudgetIV_algorithm.tex` & `8Appendix.tex`
  (Section 3.1, Algorithms 1 & 2, Appendix D): cuboid solution decomposition, maximal group
  indices, and scalar solver equivalence.
- `IndividualSections/3The_BudgetIV_algorithm.tex` & `8Appendix.tex`
  (Section 3.2, Theorem 3, Corollaries 3.1 & 3.2, Appendix A.3): $L_0$ cardinality bounds,
  tightness witnesses, and structural equation model counterexamples.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix BigOperators

namespace Papers.arxiv_2411_06913

/-! ### Unidentifiability Characterization and Decision Procedure -/

section Unidentifiability

/-- Candidate instrument indices whose column in `βΦ` vanishes identically. -/
noncomputable def irrelevantIndexSet {dZ dΦ : ℕ}
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) : Finset (Fin dZ) :=
  Finset.univ.filter fun i : Fin dZ ↦ ∀ j : Fin dΦ, βΦ j i = 0

/-- Definitional unfolding of `irrelevantIndexSet`. -/
theorem irrelevantIndexSet_def {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) :
    irrelevantIndexSet βΦ = Finset.univ.filter fun i : Fin dZ ↦ ∀ j : Fin dΦ, βΦ j i = 0 :=
  rfl

/-- Membership characterization of `irrelevantIndexSet`. -/
@[simp, grind =]
theorem mem_irrelevantIndexSet_iff {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (i : Fin dZ) :
    i ∈ irrelevantIndexSet βΦ ↔ ∀ j : Fin dΦ, βΦ j i = 0 := by
  simp [irrelevantIndexSet]

/-- Probe vector preserving `βy i` on covariance-irrelevant coordinates `i ∈ irrelevantIndexSet βΦ`
and exceeding all budget thresholds `spec.τ l` on all other coordinates. -/
noncomputable def unidentifiableProbe {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    EuclideanSpace ℝ (Fin dZ) :=
  WithLp.toLp 2 fun i ↦
    if i ∈ irrelevantIndexSet βΦ then βy i
    else (if h : 0 < K then spec.τ ⟨K - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 1)

/-- Definitional unfolding of `unidentifiableProbe`. -/
theorem unidentifiableProbe_def {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    unidentifiableProbe spec βΦ βy = WithLp.toLp 2 fun i ↦
      if i ∈ irrelevantIndexSet βΦ then βy i
      else (if h : 0 < K then spec.τ ⟨K - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 1) :=
  rfl

/-- Coordinatewise evaluation of `unidentifiableProbe`. -/
@[simp]
theorem unidentifiableProbe_apply {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) (i : Fin dZ) :
    unidentifiableProbe spec βΦ βy i =
      if i ∈ irrelevantIndexSet βΦ then βy i
      else (if h : 0 < K then spec.τ ⟨K - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 1) :=
  rfl

private lemma exists_large_moment_sum {dΦ : ℕ} (c : Fin dΦ → ℝ) (hc : c ≠ 0) (M : ℝ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → M < |∑ j : Fin dΦ, t ^ (j.val + 1) * c j| := by
  have hex : ∃ j : Fin dΦ, c j ≠ 0 := by
    by_contra! hzero; exact hc (funext hzero)
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j : Fin dΦ ↦ c j ≠ 0) Fin.val
    ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
  have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hc₀_pos : 0 < |c j₀| := abs_pos.mpr hj₀_ne
  let S : ℝ := ∑ j : Fin dΦ, |c j|
  let M' : ℝ := max M 0
  refine ⟨max 1 ((M' + 1 + S) / |c j₀|), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have htM : M' + 1 + S ≤ |c j₀| * t := by
    have hdiv := (div_le_iff₀' hc₀_pos).mp ((le_max_right _ _).trans ht)
    linarith
  have hsplit : (∑ j : Fin dΦ, t ^ (j.val + 1) * c j) =
      t ^ (j₀.val + 1) * c j₀ +
        ∑ j ∈ Finset.univ.erase j₀, t ^ (j.val + 1) * c j :=
    (Finset.add_sum_erase Finset.univ (fun j : Fin dΦ ↦ t ^ (j.val + 1) * c j)
      (Finset.mem_univ j₀)).symm
  have hrest_le : |∑ j ∈ Finset.univ.erase j₀, t ^ (j.val + 1) * c j| ≤ t ^ j₀.val * S := by
    calc
      |∑ j ∈ Finset.univ.erase j₀, t ^ (j.val + 1) * c j|
        ≤ ∑ j ∈ Finset.univ.erase j₀, |t ^ (j.val + 1) * c j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase j₀, t ^ j₀.val * |c j| := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_erase] at hj
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
          by_cases hcj : c j = 0
          · simp [hcj]
          · have hj_le := hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ ht1 (lt_of_le_of_ne hj_le (Fin.val_ne_of_ne hj.1)))
              (abs_nonneg _)
      _ = t ^ j₀.val * ∑ j ∈ Finset.univ.erase j₀, |c j| := (Finset.mul_sum _ _ _).symm
      _ ≤ t ^ j₀.val * S := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _)
          (pow_nonneg ht0 _)
  have hmain : |t ^ (j₀.val + 1) * c j₀| = t ^ j₀.val * (|c j₀| * t) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _), pow_succ]; ring
  have htri : |t ^ (j₀.val + 1) * c j₀| -
      |∑ j ∈ Finset.univ.erase j₀, t ^ (j.val + 1) * c j| ≤
      |∑ j : Fin dΦ, t ^ (j.val + 1) * c j| := by
    have h := abs_sub (∑ j : Fin dΦ, t ^ (j.val + 1) * c j)
      (∑ j ∈ Finset.univ.erase j₀, t ^ (j.val + 1) * c j)
    have heq : (∑ j : Fin dΦ, t ^ (j.val + 1) * c j) -
        ∑ j ∈ Finset.univ.erase j₀, t ^ (j.val + 1) * c j = t ^ (j₀.val + 1) * c j₀ := by
      linarith
    rw [heq] at h
    linarith
  have hprod : t ^ j₀.val * (M' + 1) ≤ t ^ j₀.val * (|c j₀| * t - S) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ht0 _)
  have hstep1 : M' + 1 ≤ t ^ j₀.val * (M' + 1) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht1)
  linarith [le_max_left M 0]

private lemma tau_lt_probe_of_notMem {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    {i : Fin dZ} (hi : i ∉ irrelevantIndexSet βΦ) (l : Fin K) :
    spec.τ l < |unidentifiableProbe spec βΦ βy i| := by
  have hk : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
  have hk1 : K - 1 < K := Nat.sub_lt hk Nat.one_pos
  rw [unidentifiableProbe_apply, ite_eq_right hi, dite_eq_left hk]
  have hle : spec.τ l ≤ spec.τ ⟨K - 1, hk1⟩ :=
    spec.τ_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt l.isLt))
  rw [abs_of_nonneg (by linarith [spec.τ_nonneg ⟨K - 1, hk1⟩])]
  linarith

/-- Necessary and sufficient characterization of unidentifiability under budget constraints:
`solutionMap (budgetSet spec) βΦ βy = Set.univ` if and only if
`unidentifiableProbe spec βΦ βy ∈ budgetSet spec`. -/
theorem solutionMap_budgetSet_eq_univ_iff {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    solutionMap (budgetSet spec) βΦ βy = Set.univ ↔
      unidentifiableProbe spec βΦ βy ∈ budgetSet spec := by
  rw [Set.eq_univ_iff_forall]
  simp_rw [mem_solutionMap_iff, mem_budgetSet_iff]
  constructor
  · intro huniv l
    have hk : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
    have hk1 : K - 1 < K := Nat.sub_lt hk Nat.one_pos
    have hT : ∀ i : Fin dZ, ∃ T : ℝ, i ∉ irrelevantIndexSet βΦ →
        ∀ t : ℝ, T ≤ t →
          spec.τ ⟨K - 1, hk1⟩ + |βy i| < |∑ j : Fin dΦ, t ^ (j.val + 1) * βΦ j i| := by
      intro i
      by_cases hi : i ∈ irrelevantIndexSet βΦ
      · exact ⟨0, fun hni ↦ absurd hi hni⟩
      · have hne : (fun j : Fin dΦ ↦ βΦ j i) ≠ 0 :=
          fun hzero ↦ hi ((mem_irrelevantIndexSet_iff βΦ i).mpr (congrFun hzero))
        obtain ⟨T, hT⟩ := exists_large_moment_sum (fun j : Fin dΦ ↦ βΦ j i) hne
          (spec.τ ⟨K - 1, hk1⟩ + |βy i|)
        exact ⟨T, fun _ ↦ hT⟩
    choose T hT using hT
    let t : ℝ := ∑ i : Fin dZ, max (T i) 0
    let θ : EuclideanSpace ℝ (Fin dΦ) := WithLp.toLp 2 fun j : Fin dΦ ↦ t ^ (j.val + 1)
    refine (huniv θ l).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    by_cases hirr : i ∈ irrelevantIndexSet βΦ
    · have hzero := (mem_irrelevantIndexSet_iff βΦ i).mp hirr
      have ha1 : affineResidual βΦ βy θ i = βy i := by simp [affineResidual_apply, hzero]
      have ha2 : unidentifiableProbe spec βΦ βy i = βy i := by simp [hirr]
      rw [ha2, ← ha1]
      exact hi.2
    · exfalso
      have hti : T i ≤ t := (le_max_left (T i) 0).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_right (T k) 0) (Finset.mem_univ i))
      have hlarge := hT i hirr t hti
      have htri : |∑ j : Fin dΦ, t ^ (j.val + 1) * βΦ j i| - |βy i| ≤
          |affineResidual βΦ βy θ i| := by
        rw [affineResidual_apply]
        simpa [θ, abs_sub_comm] using
          abs_sub_abs_le_abs_sub (∑ j : Fin dΦ, t ^ (j.val + 1) * βΦ j i) (βy i)
      have hle : spec.τ l ≤ spec.τ ⟨K - 1, hk1⟩ :=
        spec.τ_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt l.isLt))
      linarith [hi.2]
  · intro hprobe θ l
    refine (hprobe l).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    have hirr : i ∈ irrelevantIndexSet βΦ := by
      by_contra hni
      exact absurd hi.2 (not_le_of_gt (tau_lt_probe_of_notMem spec βΦ βy hni l))
    have hzero := (mem_irrelevantIndexSet_iff βΦ i).mp hirr
    have ha1 : affineResidual βΦ βy θ i = βy i := by simp [affineResidual_apply, hzero]
    have ha2 : unidentifiableProbe spec βΦ βy i = βy i := by simp [hirr]
    rw [ha1, ← ha2]
    exact hi.2

/-- Under `0 < K` and strong instrument association, the feasible set
`solutionMap (budgetSet spec) (βΦOfLaw Φ (obsLaw m)) (βyOfLaw (obsLaw m))` is never `Set.univ`. -/
theorem solutionMap_budgetSet_ne_univ_of_strongAssoc {dZ dX dΦ K : ℕ}
    {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (spec : BudgetSpec dZ K) (hk : 0 < K) (hΦ : Measurable Φ)
    (m : StructuralEqModel dZ dX dΦ Φ) (hAssoc : StrongAssoc m) :
    solutionMap (budgetSet spec) (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m)) ≠
      Set.univ := by
  intro huniv
  have hprobe := (solutionMap_budgetSet_eq_univ_iff spec _ _).mp huniv
  rw [mem_budgetSet_iff] at hprobe
  have hβΦ_obs := βΦOfLaw_obsLaw hΦ m
  have hcols := (strongAssoc_iff m).mp hAssoc |>.2
  have hempty :
      (Finset.univ.filter fun i : Fin dZ ↦
        |unidentifiableProbe spec (βΦOfLaw (dZ := dZ) Φ (obsLaw m))
          (βyOfLaw (obsLaw m)) i| ≤ spec.τ ⟨0, hk⟩) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hni : i ∉ irrelevantIndexSet (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) := by
      rw [mem_irrelevantIndexSet_iff]
      intro hzero
      apply hcols i
      ext j
      have hj := hzero j
      rw [hβΦ_obs, Matrix.of_apply] at hj ⊢
      exact hj
    exact not_le_of_gt (tau_lt_probe_of_notMem spec _ _ hni ⟨0, hk⟩)
  have hle := hprobe ⟨0, hk⟩
  rw [hempty, Finset.card_empty] at hle
  exact (not_le_of_gt (spec.b_pos ⟨0, hk⟩)) hle

/-- Boolean decision procedure for unidentifiability under budget constraints. -/
noncomputable def decideUnidentifiable {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) : Bool := by
  classical
  exact decide (unidentifiableProbe spec βΦ βy ∈ budgetSet spec)

/-- Definitional unfolding of `decideUnidentifiable`. -/
theorem decideUnidentifiable_def {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    decideUnidentifiable spec βΦ βy = by
      classical
      exact decide (unidentifiableProbe spec βΦ βy ∈ budgetSet spec) :=
  rfl

/-- Soundness and completeness of `decideUnidentifiable` for unidentifiability. -/
@[simp, grind =]
theorem decideUnidentifiable_eq_true_iff {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    decideUnidentifiable spec βΦ βy = true ↔ solutionMap (budgetSet spec) βΦ βy = Set.univ := by
  classical
  rw [decideUnidentifiable_def, decide_eq_true_iff, solutionMap_budgetSet_eq_univ_iff]

end Unidentifiability

/-! ### Algorithm 1 and Algorithm 2 Structural Theorems -/

section AlgorithmStructure

/-- Feasible parameter region corresponding to a single threshold-group assignment `U`. -/
def cuboidSolutionSet {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    Set (EuclideanSpace ℝ (Fin dΦ)) :=
  solutionMap (cuboid spec U) βΦ βy

/-- Definitional unfolding of `cuboidSolutionSet`. -/
theorem cuboidSolutionSet_def {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    cuboidSolutionSet spec U βΦ βy = solutionMap (cuboid spec U) βΦ βy :=
  rfl

/-- Membership characterization of `cuboidSolutionSet`. -/
@[simp, grind =]
theorem mem_cuboidSolutionSet_iff {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (U : Fin dZ → Fin (K + 1)) (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ : EuclideanSpace ℝ (Fin dΦ)) :
    θ ∈ cuboidSolutionSet spec U βΦ βy ↔ affineResidual βΦ βy θ ∈ cuboid spec U :=
  Iff.rfl

private lemma affineResidual_combo {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin dΦ))
    {a b : ℝ} (hab : a + b = 1) :
    affineResidual βΦ βy (a • θ₁ + b • θ₂) =
      a • affineResidual βΦ βy θ₁ + b • affineResidual βΦ βy θ₂ := by
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    affineResidual_apply, affineResidual_apply, affineResidual_apply]
  have hsum : (∑ j : Fin dΦ, (a * θ₁ j + b * θ₂ j) * βΦ j i) =
      a * (∑ j : Fin dΦ, θ₁ j * βΦ j i) + b * (∑ j : Fin dΦ, θ₂ j * βΦ j i) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hsum]
  calc
    βy i - (a * (∑ j : Fin dΦ, θ₁ j * βΦ j i) + b * (∑ j : Fin dΦ, θ₂ j * βΦ j i))
      = (a + b) * βy i -
          (a * (∑ j : Fin dΦ, θ₁ j * βΦ j i) + b * (∑ j : Fin dΦ, θ₂ j * βΦ j i)) := by
        rw [hab, one_mul]
    _ = a * (βy i - ∑ j : Fin dΦ, θ₁ j * βΦ j i) +
          b * (βy i - ∑ j : Fin dΦ, θ₂ j * βΦ j i) := by ring

/-- Each cuboid solution set `cuboidSolutionSet spec U βΦ βy` is convex. -/
theorem convex_cuboidSolutionSet {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (U : Fin dZ → Fin (K + 1)) (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    Convex ℝ (cuboidSolutionSet spec U βΦ βy) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [mem_cuboidSolutionSet_iff] at hθ₁ hθ₂ ⊢
  rw [affineResidual_combo βΦ βy θ₁ θ₂ hab]
  exact convex_cuboid spec U hθ₁ hθ₂ ha hb hab

/-- The budget solution set decomposes as the finite union of `cuboidSolutionSet spec U βΦ βy`
over maximal assignments `U ∈ SigmaBMax spec`. -/
theorem solutionMap_budgetSet_eq_iUnion_SigmaBMax {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    solutionMap (budgetSet spec) βΦ βy =
      ⋃ U ∈ SigmaBMax spec, cuboidSolutionSet spec U βΦ βy := by
  ext θ
  rw [mem_solutionMap_iff, budgetSet_eq_iUnion_SigmaBMax]
  simp only [Set.mem_iUnion, exists_prop, mem_cuboidSolutionSet_iff]

/-- The image of the budget solution set under the average treatment effect functional decomposes as
the finite union of its images over `cuboidSolutionSet spec U βΦ βy` for `U ∈ SigmaBMax spec`. -/
theorem ate_image_solutionMap_eq_iUnion {dZ dX dΦ K : ℕ}
    (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (spec : BudgetSpec dZ K) (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (x x₀ : EuclideanSpace ℝ (Fin dX)) :
    (fun θ ↦ ate Φ θ x x₀) '' solutionMap (budgetSet spec) βΦ βy =
      ⋃ U ∈ SigmaBMax spec, (fun θ ↦ ate Φ θ x x₀) '' cuboidSolutionSet spec U βΦ βy := by
  rw [solutionMap_budgetSet_eq_iUnion_SigmaBMax]
  ext r
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨θ, ⟨U, hU, hθ⟩, hr⟩ ↦ ⟨U, hU, θ, hθ, hr⟩,
    fun ⟨U, hU, θ, hθ, hr⟩ ↦ ⟨θ, ⟨U, hU, hθ⟩, hr⟩⟩

/-- Componentwise supremum of group indices `U_i(h(θ^±(x)))` across a treatment evaluation grid
`S` and extremizing solutions `θPlus`, `θMinus`. -/
noncomputable def alg1MaxGroupIndex {dZ dX dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θPlus θMinus : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (S : Finset (EuclideanSpace ℝ (Fin dX))) (i : Fin dZ) : Fin (K + 1) :=
  S.sup fun x ↦
    max (groupIndex spec (affineResidual βΦ βy (θPlus x)) i)
      (groupIndex spec (affineResidual βΦ βy (θMinus x)) i)

/-- Definitional unfolding of `alg1MaxGroupIndex`. -/
theorem alg1MaxGroupIndex_def {dZ dX dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θPlus θMinus : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (S : Finset (EuclideanSpace ℝ (Fin dX))) (i : Fin dZ) :
    alg1MaxGroupIndex spec βΦ βy θPlus θMinus S i =
      S.sup fun x ↦
        max (groupIndex spec (affineResidual βΦ βy (θPlus x)) i)
          (groupIndex spec (affineResidual βΦ βy (θMinus x)) i) :=
  rfl

/-- Both extremizing solutions `θPlus x` and `θMinus x` at every grid point `x ∈ S` have group
index bounded above by `alg1MaxGroupIndex`. -/
theorem groupIndex_le_alg1MaxGroupIndex {dZ dX dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θPlus θMinus : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (S : Finset (EuclideanSpace ℝ (Fin dX))) {x : EuclideanSpace ℝ (Fin dX)} (hx : x ∈ S)
    (i : Fin dZ) :
    groupIndex spec (affineResidual βΦ βy (θPlus x)) i ≤
        alg1MaxGroupIndex spec βΦ βy θPlus θMinus S i ∧
      groupIndex spec (affineResidual βΦ βy (θMinus x)) i ≤
        alg1MaxGroupIndex spec βΦ βy θPlus θMinus S i := by
  have hsup := Finset.le_sup (f := fun y ↦
    max (groupIndex spec (affineResidual βΦ βy (θPlus y)) i)
      (groupIndex spec (affineResidual βΦ βy (θMinus y)) i)) hx
  exact ⟨(le_max_left _ _).trans hsup, (le_max_right _ _).trans hsup⟩

/-- Exact equivalence between `solutionMap (budgetSet spec)` when `dΦ = 1` and the scalar solver
`budgetIVScalar`. -/
theorem budgetIVScalar_sound_and_complete {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin 1) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ solutionMap (budgetSet spec) βΦ βy ↔
      θ 0 ∈ budgetIVScalar spec (fun i ↦ βΦ 0 i) (fun i ↦ βy i) := by
  rw [mem_solutionMap_iff, mem_budgetIVScalar_iff]
  have hvec : affineResidual βΦ βy θ = WithLp.toLp 2 fun i ↦ βy i - θ 0 * βΦ 0 i := by
    ext i
    rw [affineResidual_apply, WithLp.ofLp_toLp, Fin.sum_univ_one]
  rw [hvec]

end AlgorithmStructure

/-! ### $L_0$-Norm Solution Set, General Position, and Cardinality Bounds -/

section L0Cardinality

/-- Feasible parameter set under the single-tier `L₀`-norm budget constraint requiring at least
`b` candidate instruments to have zero residual covariance. -/
def l0SolutionSet (dZ dΦ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    Set (EuclideanSpace ℝ (Fin dΦ)) :=
  solutionMap (budgetSet (l0BudgetSpec dZ b hb_pos hb_le)) βΦ βy

/-- Definitional unfolding of `l0SolutionSet`. -/
theorem l0SolutionSet_def (dZ dΦ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy =
      solutionMap (budgetSet (l0BudgetSpec dZ b hb_pos hb_le)) βΦ βy :=
  rfl

/-- Membership characterization of `l0SolutionSet`. -/
@[simp, grind =]
theorem mem_l0SolutionSet_iff (dZ dΦ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) :
    θ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy ↔
      b ≤ (Finset.univ.filter fun i : Fin dZ ↦
        βy i - ∑ j : Fin dΦ, θ j * βΦ j i = 0).card := by
  rw [l0SolutionSet_def, mem_solutionMap_iff, mem_budgetSet_l0BudgetSpec_iff]
  simp only [affineResidual_apply]

private noncomputable def zeroResidualSet {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ : EuclideanSpace ℝ (Fin dΦ)) : Finset (Fin dZ) :=
  Finset.univ.filter fun i : Fin dZ ↦ βy i - ∑ j : Fin dΦ, θ j * βΦ j i = 0

private lemma mem_zeroResidualSet_iff {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ : EuclideanSpace ℝ (Fin dΦ)) (i : Fin dZ) :
    i ∈ zeroResidualSet βΦ βy θ ↔ βy i - ∑ j : Fin dΦ, θ j * βΦ j i = 0 := by
  simp [zeroResidualSet]

private lemma mem_l0SolutionSet_iff_zeroResidualSet (dZ dΦ b : ℕ) (hb_pos : 0 < b)
    (hb_le : b ≤ dZ) (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) :
    θ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy ↔ b ≤ (zeroResidualSet βΦ βy θ).card := by
  rw [mem_l0SolutionSet_iff]; rfl

private lemma scalar_eq_of_mem_inter {dZ : ℕ} {βΦ : Matrix (Fin 1) (Fin dZ) ℝ}
    (hβ : ∀ i : Fin dZ, βΦ 0 i ≠ 0) {βy : EuclideanSpace ℝ (Fin dZ)}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)} {i : Fin dZ}
    (hi : i ∈ zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂) :
    θ₁ = θ₂ := by
  rw [Finset.mem_inter, mem_zeroResidualSet_iff, mem_zeroResidualSet_iff] at hi
  simp only [Fin.sum_univ_one] at hi
  have hmul : (θ₁ 0 - θ₂ 0) * βΦ 0 i = 0 := by linarith
  have h0 : θ₁ 0 = θ₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hβ i))
  ext j; fin_cases j; exact h0

/-- Finiteness of the scalar `L₀` solution set when every candidate instrument has nonzero
first-stage slope. -/
theorem finite_l0SolutionSet_scalar {dZ b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    {βΦ : Matrix (Fin 1) (Fin dZ) ℝ} (hβ : ∀ i : Fin dZ, βΦ 0 i ≠ 0)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).Finite := by
  refine Set.Finite.of_finite_image (f := zeroResidualSet βΦ βy) (Set.Finite.subset
    (Finset.univ : Finset (Fin dZ)).powerset.finite_toSet (fun _ _ ↦ Finset.mem_coe.mpr
      (Finset.mem_powerset.mpr (Finset.subset_univ _)))) ?_
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  rw [mem_l0SolutionSet_iff_zeroResidualSet] at hθ₁
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le hb_pos hθ₁)
  exact scalar_eq_of_mem_inter hβ (Finset.mem_inter.mpr ⟨hi, heq ▸ hi⟩)

/-- Repaired scalar `L₀` cardinality bound: at most `⌊d_Z / b⌋` solutions exist when all slopes
`βΦ 0 i` are nonzero. -/
theorem ncard_l0SolutionSet_scalar_le {dZ b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    {βΦ : Matrix (Fin 1) (Fin dZ) ℝ} (hβ : ∀ i : Fin dZ, βΦ 0 i ≠ 0)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard ≤ dZ / b := by
  have hfin := finite_l0SolutionSet_scalar hb_pos hb_le hβ βy
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set T := hfin.toFinset
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin 1))).PairwiseDisjoint
      (zeroResidualSet βΦ βy) := by
    intro θ₁ _ θ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne (scalar_eq_of_mem_inter hβ (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩))
  have hmul : T.card * b ≤ dZ := by
    calc
      T.card * b = ∑ _θ ∈ T, b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ θ ∈ T, (zeroResidualSet βΦ βy θ).card := Finset.sum_le_sum fun θ hθ ↦ by
          rw [Set.Finite.mem_toFinset, mem_l0SolutionSet_iff_zeroResidualSet] at hθ; exact hθ
      _ = (T.biUnion (zeroResidualSet βΦ βy)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin dZ)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = dZ := Fintype.card_fin dZ
  exact (Nat.le_div_iff_mul_le hb_pos).mpr hmul

/-- Linear upper bound `≤ d_Z` on the scalar `L₀` solution set cardinality. -/
theorem ncard_l0SolutionSet_scalar_le_dZ {dZ b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    {βΦ : Matrix (Fin 1) (Fin dZ) ℝ} (hβ : ∀ i : Fin dZ, βΦ 0 i ≠ 0)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard ≤ dZ :=
  (ncard_l0SolutionSet_scalar_le hb_pos hb_le hβ βy).trans (Nat.div_le_self dZ b)

/-- Scalar point identification when strictly more than half of the candidate instruments are valid
(`d_Z < 2 * b`). -/
theorem ncard_l0SolutionSet_scalar_le_one_of_two_mul_gt {dZ b : ℕ} (hb_pos : 0 < b)
    (hb_le : b ≤ dZ) {βΦ : Matrix (Fin 1) (Fin dZ) ℝ} (hβ : ∀ i : Fin dZ, βΦ 0 i ≠ 0)
    (h2b : dZ < 2 * b) (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard ≤ 1 :=
  (ncard_l0SolutionSet_scalar_le hb_pos hb_le hβ βy).trans
    ((Nat.div_le_iff_le_mul_add_pred hb_pos).mpr (by omega))

private lemma ncard_l0SolutionSet_scalar_tight (dZ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ) :
    let βΦ : Matrix (Fin 1) (Fin dZ) ℝ := Matrix.of fun _ _ ↦ 1
    let βy : EuclideanSpace ℝ (Fin dZ) := WithLp.toLp 2 fun i : Fin dZ ↦
      if i.val < (dZ / b) * b then ((i.val / b : ℕ) : ℝ) else ((dZ / b : ℕ) : ℝ)
    (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard = dZ / b := by
  intro βΦ βy
  set q := dZ / b
  have hqb : q * b ≤ dZ := Nat.div_mul_le_self dZ b
  have hupper := ncard_l0SolutionSet_scalar_le hb_pos hb_le (βΦ := βΦ)
    (fun _ ↦ one_ne_zero) βy
  let f : Fin q → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 fun _ ↦ (k.val : ℝ)
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [f, Nat.cast_inj] at h0
    exact Fin.ext h0
  have hf_mem : ∀ k : Fin q, f k ∈ l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy := by
    intro k
    rw [mem_l0SolutionSet_iff_zeroResidualSet]
    have hlt_of : ∀ r : Fin b, k.val * b + r.val < q * b := fun r ↦ by
      have h1 : k.val * b + r.val < (k.val + 1) * b := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left r.isLt _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right b k.isLt)
    let g : Fin b → Fin dZ := fun r ↦ ⟨k.val * b + r.val, lt_of_lt_of_le (hlt_of r) hqb⟩
    have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦
      Fin.ext (by have hval := congrArg Fin.val heq; dsimp only [g] at hval; omega)
    have hg_sub : Finset.univ.image g ⊆ zeroResidualSet βΦ βy (f k) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      rw [mem_zeroResidualSet_iff]
      have hlt : k.val * b + r.val < q * b := hlt_of r
      have hdiv_eq : (k.val * b + r.val) / b = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt r.isLt, zero_add]
      simp only [βy, βΦ, f, g, Matrix.of_apply, Fin.sum_univ_one, mul_one]
      rw [ite_eq_left hlt, hdiv_eq, sub_self]
    calc
      b = (Finset.univ : Finset (Fin b)).card := (Fintype.card_fin b).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ (zeroResidualSet βΦ βy (f k)).card := Finset.card_le_card hg_sub
  have hlower : q ≤ (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard := by
    calc
      q = (Finset.univ : Finset (Fin q)).card := (Fintype.card_fin q).symm
      _ = ((Finset.univ : Finset (Fin q)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ = (((Finset.univ : Finset (Fin q)).image f : Finset (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1))).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard :=
          Set.ncard_le_ncard (fun θ hθ ↦ by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hθ) with ⟨k, _, rfl⟩; exact hf_mem k)
            (finite_l0SolutionSet_scalar hb_pos hb_le (fun _ ↦ one_ne_zero) βy)
  exact le_antisymm hupper hlower

/-- Tightness of the repaired scalar `L₀` cardinality bound: for every `0 < b ≤ d_Z`, equality
`(l0SolutionSet dZ 1 b ...).ncard = dZ / b` is achieved with all slopes nonzero. -/
theorem exists_ncard_l0SolutionSet_scalar_eq (dZ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ) :
    ∃ (βΦ : Matrix (Fin 1) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)),
      (∀ i : Fin dZ, βΦ 0 i ≠ 0) ∧
      (l0SolutionSet dZ 1 b hb_pos hb_le βΦ βy).ncard = dZ / b :=
  ⟨Matrix.of fun _ _ ↦ 1, _, fun _ ↦ one_ne_zero,
    ncard_l0SolutionSet_scalar_tight dZ b hb_pos hb_le⟩

/-- General position of the `d_Φ × d_Z` first-stage covariance matrix `βΦ`: every `d_Φ`-tuple
of distinct columns is linearly independent over `ℝ`. -/
def InGeneralPosition {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) : Prop :=
  ∀ ι : Fin dΦ → Fin dZ, Function.Injective ι →
    LinearIndependent ℝ (fun k : Fin dΦ ↦ (fun j : Fin dΦ ↦ βΦ j (ι k)))

/-- Definitional unfolding of `InGeneralPosition`. -/
theorem inGeneralPosition_def {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) :
    InGeneralPosition βΦ =
      (∀ ι : Fin dΦ → Fin dZ, Function.Injective ι →
        LinearIndependent ℝ (fun k : Fin dΦ ↦ (fun j : Fin dΦ ↦ βΦ j (ι k)))) :=
  rfl

/-- Equivalence characterization of `InGeneralPosition`. -/
@[simp, grind =]
theorem inGeneralPosition_iff {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) :
    InGeneralPosition βΦ ↔
      ∀ ι : Fin dΦ → Fin dZ, Function.Injective ι →
        LinearIndependent ℝ (fun k : Fin dΦ ↦ (fun j : Fin dΦ ↦ βΦ j (ι k))) :=
  Iff.rfl

private lemma linearIndependent_rows_of_isUnit_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit A.det) : LinearIndependent ℝ (fun k : Fin n ↦ A k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hmul : Aᵀ *ᵥ g = 0 := by
    ext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simpa [Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrFun hg j
  have hdetT : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hdet
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT.ne_zero hmul) k

private lemma mulVec_bijective_of_linearIndependent_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ (fun k : Fin n ↦ A k)) : Function.Bijective A.mulVec := by
  have hsurj : A.mulVec.Surjective := LinearIndependent.mulVec_surjective hli
  exact ⟨(LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr hsurj, hsurj⟩

/-- The `d_Φ × d_Z` Vandermonde matrix `(i : ℝ) ^ (j : ℕ)` is in general position whenever
`d_Φ ≤ d_Z`. -/
theorem vandermonde_inGeneralPosition {dZ dΦ : ℕ} (_hd : dΦ ≤ dZ) :
    InGeneralPosition (Matrix.of (fun (j : Fin dΦ) (i : Fin dZ) ↦ (i : ℝ) ^ (j : ℕ))) := by
  intro ι hι
  let v : Fin dΦ → ℝ := fun k ↦ (ι k : ℝ)
  have hv_inj : Function.Injective v := fun k₁ k₂ heq ↦
    hι (Fin.ext (Nat.cast_injective heq))
  let V : Matrix (Fin dΦ) (Fin dΦ) ℝ := Matrix.vandermonde v
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hv_inj.ne (Fin.ne_of_gt (Finset.mem_Ioi.mp hj)))
  have hrows := linearIndependent_rows_of_isUnit_det V hdet
  convert hrows using 3
  simp [V, v]

/-- General position implies strong instrument association whenever `1 ≤ d_Φ ≤ d_Z`. -/
theorem strongAssoc_of_inGeneralPosition {dZ dX dΦ : ℕ}
    {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (hdΦ : 1 ≤ dΦ) (hdZ : dΦ ≤ dZ) (m : StructuralEqModel dZ dX dΦ Φ)
    (hGP : InGeneralPosition (βΦOfLaw (dZ := dZ) Φ (obsLaw m))) :
    StrongAssoc m := by
  rw [strongAssoc_iff]
  set βΦ := βΦOfLaw (dZ := dZ) Φ (obsLaw m)
  refine ⟨?_, ?_⟩
  · let ι : Fin dΦ → Fin dZ := Fin.castLE hdZ
    let B : Matrix (Fin dΦ) (Fin dΦ) ℝ := fun k j ↦ βΦ j (ι k)
    have hB_rank : B.rank = dΦ :=
      (LinearIndependent.rank_matrix (hGP ι (Fin.castLE_injective hdZ))).trans
        (Fintype.card_fin dΦ)
    have hB_sub : B = βΦᵀ.submatrix ι id := by ext k j; rfl
    have hle_rank : dΦ ≤ βΦ.rank := by
      calc
        dΦ = B.rank := hB_rank.symm
        _ = (βΦᵀ.submatrix ι id).rank := by rw [hB_sub]
        _ ≤ βΦᵀ.rank := Matrix.rank_submatrix_le βΦᵀ ι id
        _ = βΦ.rank := Matrix.rank_transpose βΦ
    exact le_antisymm (Matrix.rank_le_height βΦ) hle_rank
  · intro i
    let k₀ : Fin dΦ := ⟨0, hdΦ⟩
    let i₀ : Fin dZ := ⟨0, Nat.lt_of_lt_of_le hdΦ hdZ⟩
    let ι : Fin dΦ → Fin dZ := fun k ↦ Equiv.swap i₀ i (Fin.castLE hdZ k)
    have hne := (hGP ι ((Equiv.swap i₀ i).injective.comp (Fin.castLE_injective hdZ))).ne_zero k₀
    have hιk₀ : ι k₀ = i := by simp [ι, k₀, i₀]
    simpa [hιk₀] using hne

private lemma eq_of_dΦ_le_card_inter {dZ dΦ : ℕ} {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ}
    (hGP : InGeneralPosition βΦ) (βy : EuclideanSpace ℝ (Fin dZ))
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin dΦ)}
    (hcard : dΦ ≤ (zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂).card) :
    θ₁ = θ₂ := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let ι : Fin dΦ → Fin dZ := S.orderEmbOfFin hS_card
  let A : Matrix (Fin dΦ) (Fin dΦ) ℝ := Matrix.of fun k j ↦ βΦ j (ι k)
  have hinj := (mulVec_bijective_of_linearIndependent_rows A
    (hGP ι (S.orderEmbOfFin hS_card).injective)).1
  have hmul : A *ᵥ (θ₁.ofLp - θ₂.ofLp) = 0 := by
    ext k
    have hk_mem := hS_sub (Finset.orderEmbOfFin_mem S hS_card k)
    rw [Finset.mem_inter, mem_zeroResidualSet_iff, mem_zeroResidualSet_iff] at hk_mem
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [A, Matrix.of_apply]
    have hsum : (∑ j : Fin dΦ, βΦ j (ι k) * (θ₁.ofLp - θ₂.ofLp) j) =
        (∑ j : Fin dΦ, θ₁ j * βΦ j (ι k)) - (∑ j : Fin dΦ, θ₂ j * βΦ j (ι k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.sub_apply]; ring
    linarith
  have hsub : θ₁.ofLp - θ₂.ofLp = 0 := hinj (by simpa using hmul)
  exact PiLp.ext fun j ↦ sub_eq_zero.mp (congrFun hsub j)

/-- Finiteness of the multidimensional `L₀` solution set when `βΦ` is in general position and
`1 ≤ d_Φ ≤ b`. -/
theorem finite_l0SolutionSet_of_inGeneralPosition {dZ dΦ b : ℕ} (hb_pos : 0 < b)
    (hb_le : b ≤ dZ) (_hdΦ : 1 ≤ dΦ) (_hdZ : dΦ ≤ dZ) (hb : dΦ ≤ b)
    {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} (hGP : InGeneralPosition βΦ)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy).Finite := by
  classical
  have hex : ∀ θ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy,
      ∃ S : Finset (Fin dZ), S ⊆ zeroResidualSet βΦ βy θ ∧ S.card = dΦ := fun θ hθ ↦ by
    rw [mem_l0SolutionSet_iff_zeroResidualSet] at hθ
    exact Finset.exists_subset_card_eq (hb.trans hθ)
  choose P hP_sub hP_card using fun θ (hθ : θ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy) ↦
    hex θ hθ
  let f : EuclideanSpace ℝ (Fin dΦ) → Finset (Fin dZ) := fun θ ↦
    if hθ : θ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy then P θ hθ else ∅
  refine Set.Finite.of_finite_image (f := f) (Set.Finite.subset
    (Finset.univ : Finset (Fin dZ)).powerset.finite_toSet (fun _ _ ↦ Finset.mem_coe.mpr
      (Finset.mem_powerset.mpr (Finset.subset_univ _)))) ?_
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hPeq : P θ₁ hθ₁ = P θ₂ hθ₂ := (dite_eq_left hθ₁).symm.trans (heq.trans (dite_eq_left hθ₂))
  have hinter : P θ₁ hθ₁ ⊆ zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂ :=
    Finset.subset_inter (hP_sub θ₁ hθ₁) (hPeq ▸ hP_sub θ₂ hθ₂)
  exact eq_of_dΦ_le_card_inter hGP βy ((hP_card θ₁ hθ₁).symm.trans_le (Finset.card_le_card hinter))

/-- Combinatorial upper bound `≤ Nat.choose d_Z d_Φ` on the multidimensional `L₀` solution set
when `βΦ` is in general position and `1 ≤ d_Φ ≤ b`. -/
theorem ncard_l0SolutionSet_le_choose {dZ dΦ b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    (hdΦ : 1 ≤ dΦ) (hdZ : dΦ ≤ dZ) (hb : dΦ ≤ b)
    {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} (hGP : InGeneralPosition βΦ)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy).ncard ≤ Nat.choose dZ dΦ := by
  have hfin := finite_l0SolutionSet_of_inGeneralPosition hb_pos hb_le hdΦ hdZ hb hGP βy
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set T := hfin.toFinset
  have hex : ∀ θ : EuclideanSpace ℝ (Fin dΦ),
      ∃ S : Finset (Fin dZ), (θ ∈ T → S ⊆ zeroResidualSet βΦ βy θ ∧ S.card = dΦ) := by
    intro θ
    by_cases hθ : θ ∈ T
    · rw [Set.Finite.mem_toFinset, mem_l0SolutionSet_iff_zeroResidualSet] at hθ
      obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq (hb.trans hθ)
      exact ⟨S, fun _ ↦ ⟨hsub, hcard⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hθ⟩
  choose P hP using hex
  have hinj : Set.InjOn P T := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    obtain ⟨hsub₁, hcard₁⟩ := hP θ₁ hθ₁
    obtain ⟨hsub₂, _⟩ := hP θ₂ hθ₂
    exact eq_of_dΦ_le_card_inter hGP βy
      (hcard₁.symm.trans_le (Finset.card_le_card (Finset.subset_inter hsub₁ (heq ▸ hsub₂))))
  have himg_sub : T.image P ⊆ (Finset.univ : Finset (Fin dZ)).powersetCard dΦ := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨θ, hθ, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hP θ hθ).2⟩
  calc
    T.card = (T.image P).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin dZ)).powersetCard dΦ).card := Finset.card_le_card himg_sub
    _ = Nat.choose dZ dΦ := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Repaired line-counting upper bound on the multidimensional `L₀` solution set when `βΦ` is in
general position and `1 ≤ d_Φ ≤ b ≤ d_Z`:
`|(l0SolutionSet ...)| ≤ Nat.choose dZ (dΦ - 1) * ((dZ - dΦ + 1) / (b - dΦ + 1))`. -/
theorem ncard_l0SolutionSet_le_line_bound {dZ dΦ b : ℕ} (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    (hdΦ : 1 ≤ dΦ) (hdZ : dΦ ≤ dZ) (hb : dΦ ≤ b)
    {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} (hGP : InGeneralPosition βΦ)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy).ncard ≤
      Nat.choose dZ (dΦ - 1) * ((dZ - dΦ + 1) / (b - dΦ + 1)) := by
  have hfin := finite_l0SolutionSet_of_inGeneralPosition hb_pos hb_le hdΦ hdZ hb hGP βy
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set T := hfin.toFinset
  set P : Finset (Finset (Fin dZ)) := (Finset.univ : Finset (Fin dZ)).powersetCard (dΦ - 1)
  have hcov : T ⊆ P.biUnion fun A ↦ T.filter fun θ ↦ A ⊆ zeroResidualSet βΦ βy θ := by
    intro θ hθ
    have hθ' := hθ
    rw [Set.Finite.mem_toFinset, mem_l0SolutionSet_iff_zeroResidualSet] at hθ'
    obtain ⟨A, hsub, hcard⟩ := Finset.exists_subset_card_eq
      (by omega : dΦ - 1 ≤ (zeroResidualSet βΦ βy θ).card)
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      Finset.mem_filter.mpr ⟨hθ, hsub⟩⟩
  have hfiber : ∀ A ∈ P,
      (T.filter fun θ ↦ A ⊆ zeroResidualSet βΦ βy θ).card ≤
        (dZ - dΦ + 1) / (b - dΦ + 1) := by
    intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨_, hA_card⟩
    set TA := T.filter fun θ ↦ A ⊆ zeroResidualSet βΦ βy θ
    have hdisj : (TA : Set (EuclideanSpace ℝ (Fin dΦ))).PairwiseDisjoint
        fun θ ↦ zeroResidualSet βΦ βy θ \ A := by
      intro θ₁ hθ₁ θ₂ hθ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [Finset.mem_sdiff] at hi₁ hi₂
      have hsub₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hθ₁)).2
      have hsub₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hθ₂)).2
      have hins : insert i A ⊆ zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂ :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hi₁.1, hi₂.1⟩,
          Finset.subset_inter hsub₁ hsub₂⟩
      have hcard_ins : dΦ ≤ (zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂).card := by
        calc
          dΦ = A.card + 1 := by omega
          _ = (insert i A).card := (Finset.card_insert_of_notMem hi₁.2).symm
          _ ≤ (zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂).card :=
              Finset.card_le_card hins
      exact hne (eq_of_dΦ_le_card_inter hGP βy hcard_ins)
    have hpos_step : 0 < b - dΦ + 1 := by omega
    have hmul : TA.card * (b - dΦ + 1) ≤ dZ - dΦ + 1 := by
      calc
        TA.card * (b - dΦ + 1) = ∑ _θ ∈ TA, (b - dΦ + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ θ ∈ TA, (zeroResidualSet βΦ βy θ \ A).card := by
            refine Finset.sum_le_sum fun θ hθ ↦ ?_
            rw [Finset.mem_filter, Set.Finite.mem_toFinset,
              mem_l0SolutionSet_iff_zeroResidualSet] at hθ
            have hsdiff := Finset.card_sdiff_add_card_eq_card hθ.2
            omega
        _ = (TA.biUnion fun θ ↦ zeroResidualSet βΦ βy θ \ A).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ \ A : Finset (Fin dZ)).card := by
            refine Finset.card_le_card fun i hi ↦ ?_
            rcases Finset.mem_biUnion.mp hi with ⟨θ, _, hiθ⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hiθ).2⟩
        _ = dZ - dΦ + 1 := by
            have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
            rw [Finset.card_univ, Fintype.card_fin] at hsdiff
            omega
    exact (Nat.le_div_iff_mul_le hpos_step).mpr hmul
  calc
    T.card ≤ (P.biUnion fun A ↦ T.filter fun θ ↦ A ⊆ zeroResidualSet βΦ βy θ).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ A ∈ P, (T.filter fun θ ↦ A ⊆ zeroResidualSet βΦ βy θ).card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ P, (dZ - dΦ + 1) / (b - dΦ + 1) := Finset.sum_le_sum hfiber
    _ = P.card * ((dZ - dΦ + 1) / (b - dΦ + 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose dZ (dΦ - 1) * ((dZ - dΦ + 1) / (b - dΦ + 1)) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma ncard_l0SolutionSet_vandermonde (dZ dΦ : ℕ) (hdΦ : 1 ≤ dΦ) (hdZ : dΦ ≤ dZ) :
    let βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ := Matrix.of fun j i ↦ (i : ℝ) ^ (j : ℕ)
    let βy : EuclideanSpace ℝ (Fin dZ) := WithLp.toLp 2 fun i : Fin dZ ↦ (i : ℝ) ^ dΦ
    (l0SolutionSet dZ dΦ dΦ hdΦ hdZ βΦ βy).ncard = Nat.choose dZ dΦ := by
  intro βΦ βy
  have hGP := vandermonde_inGeneralPosition hdZ
  have hupper := ncard_l0SolutionSet_le_choose hdΦ hdZ hdΦ hdZ le_rfl hGP βy
  have hpoly_bound : ∀ θ : EuclideanSpace ℝ (Fin dΦ), (zeroResidualSet βΦ βy θ).card ≤ dΦ := by
    intro θ
    let Q : Polynomial ℝ := Polynomial.X ^ dΦ -
      ∑ j : Fin dΦ, Polynomial.C (θ j) * Polynomial.X ^ (j : ℕ)
    have hcoeff : Q.coeff dΦ = 1 := by
      have hsum_coeff :
          (∑ j : Fin dΦ, Polynomial.C (θ j) * Polynomial.X ^ (j : ℕ)).coeff dΦ = 0 := by
        change (Polynomial.lcoeff ℝ dΦ)
          (∑ j : Fin dΦ, Polynomial.C (θ j) * Polynomial.X ^ (j : ℕ)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · exact absurd h (Ne.symm (Nat.ne_of_lt x.isLt))
        · exact mul_zero _
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, hsum_coeff, sub_zero]
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff
    have hdeg_le : Q.natDegree ≤ dΦ :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le dΦ)
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le (θ j) (j : ℕ)).trans (Nat.le_of_lt j.isLt)))
    have heval : ∀ i : Fin dZ, Q.eval (i : ℝ) = βy i - ∑ j : Fin dΦ, θ j * βΦ j i := fun i ↦ by
      change (Polynomial.evalRingHom (i : ℝ)) Q = _
      simp only [Q, map_sub, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C, βy, βΦ, Matrix.of_apply]
    have himg_sub : (zeroResidualSet βΦ βy θ).image (fun i : Fin dZ ↦ (i : ℝ)) ⊆
        Q.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [mem_zeroResidualSet_iff, ← heval i] at hi
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hi)
    have hinj : Function.Injective (fun i : Fin dZ ↦ (i : ℝ)) := fun i₁ i₂ h ↦
      Fin.ext (Nat.cast_injective h)
    calc
      (zeroResidualSet βΦ βy θ).card
        = ((zeroResidualSet βΦ βy θ).image (fun i : Fin dZ ↦ (i : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ dΦ := hdeg_le
  let P : Finset (Finset (Fin dZ)) := (Finset.univ : Finset (Fin dZ)).powersetCard dΦ
  have hsol : ∀ S ∈ P, ∃ θ : EuclideanSpace ℝ (Fin dΦ), zeroResidualSet βΦ βy θ = S := by
    intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
    let ι : Fin dΦ → Fin dZ := S.orderEmbOfFin hScard
    let A : Matrix (Fin dΦ) (Fin dΦ) ℝ := Matrix.of fun k j ↦ βΦ j (ι k)
    obtain ⟨θraw, hθraw⟩ :=
      (mulVec_bijective_of_linearIndependent_rows A (hGP ι (S.orderEmbOfFin hScard).injective)).2
        (fun k ↦ βy (ι k))
    let θ : EuclideanSpace ℝ (Fin dΦ) := WithLp.toLp 2 θraw
    have hsub : S ⊆ zeroResidualSet βΦ βy θ := by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k : Fin dΦ, ι k = i := by
        have hmem : i ∈ Set.range (S.orderEmbOfFin hScard) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        exact hmem
      rw [mem_zeroResidualSet_iff]
      have hk := congrFun hθraw k
      rw [Matrix.mulVec, dotProduct] at hk
      have hsum : (∑ j : Fin dΦ, θ j * βΦ j (ι k)) = βy (ι k) := by
        simpa [A, θ, mul_comm] using hk
      linarith
    exact ⟨θ, (Finset.eq_of_subset_of_card_le hsub ((hpoly_bound θ).trans_eq hScard.symm)).symm⟩
  choose θOf hθOf using fun S (hS : S ∈ P) ↦ hsol S hS
  let f : Finset (Fin dZ) → EuclideanSpace ℝ (Fin dΦ) := fun S ↦
    if hS : S ∈ P then θOf S hS else 0
  have hinj : Set.InjOn f P := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hS₁' : S₁ ∈ P := Finset.mem_coe.mp hS₁
    have hS₂' : S₂ ∈ P := Finset.mem_coe.mp hS₂
    have h1 : f S₁ = θOf S₁ hS₁' := by dsimp only [f]; split_ifs; rfl
    have h2 : f S₂ = θOf S₂ hS₂' := by dsimp only [f]; split_ifs; rfl
    have heqθ : θOf S₁ hS₁' = θOf S₂ hS₂' := h1.symm.trans (heq.trans h2)
    rw [← hθOf S₁ hS₁', ← hθOf S₂ hS₂', heqθ]
  have himg_sub : (P.image f : Set (EuclideanSpace ℝ (Fin dΦ))) ⊆
      l0SolutionSet dZ dΦ dΦ hdΦ hdZ βΦ βy := by
    intro θ hθ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hθ) with ⟨S, hS, rfl⟩
    have hfS : f S = θOf S hS := by dsimp only [f]; split_ifs; rfl
    rw [hfS, mem_l0SolutionSet_iff_zeroResidualSet, hθOf S hS]
    exact (Finset.mem_powersetCard.mp hS).2.ge
  have hlower : Nat.choose dZ dΦ ≤ (l0SolutionSet dZ dΦ dΦ hdΦ hdZ βΦ βy).ncard := by
    calc
      Nat.choose dZ dΦ = P.card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = (P.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ = ((P.image f : Finset (EuclideanSpace ℝ (Fin dΦ))) :
          Set (EuclideanSpace ℝ (Fin dΦ))).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (l0SolutionSet dZ dΦ dΦ hdΦ hdZ βΦ βy).ncard :=
          Set.ncard_le_ncard himg_sub
            (finite_l0SolutionSet_of_inGeneralPosition hdΦ hdZ hdΦ hdZ le_rfl hGP βy)
  exact le_antisymm hupper hlower

/-- Tightness of the combinatorial `Nat.choose d_Z d_Φ` bound when `b = d_Φ` and `1 ≤ d_Φ ≤ d_Z`. -/
theorem exists_ncard_l0SolutionSet_eq_choose (dZ dΦ : ℕ) (hdΦ : 1 ≤ dΦ) (hdZ : dΦ ≤ dZ) :
    ∃ (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)),
      InGeneralPosition βΦ ∧
      (l0SolutionSet dZ dΦ dΦ (by omega) hdZ βΦ βy).ncard = Nat.choose dZ dΦ :=
  ⟨Matrix.of fun j i ↦ (i : ℝ) ^ (j : ℕ), WithLp.toLp 2 fun i : Fin dZ ↦ (i : ℝ) ^ dΦ,
    vandermonde_inGeneralPosition hdZ, ncard_l0SolutionSet_vandermonde dZ dΦ (by omega) hdZ⟩

/-- Point identification in general position for arbitrary `d_Φ ≥ 1` whenever
`d_Z + d_Φ - 1 < 2 * b` and `d_Φ ≤ b ≤ d_Z`. -/
theorem ncard_l0SolutionSet_le_one_of_two_mul_gt {dZ dΦ b : ℕ} (hb_pos : 0 < b)
    (hb_le : b ≤ dZ) (hdΦ : 1 ≤ dΦ) (_hb : dΦ ≤ b) (h2b : dZ + dΦ - 1 < 2 * b)
    {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} (hGP : InGeneralPosition βΦ)
    (βy : EuclideanSpace ℝ (Fin dZ)) :
    (l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy).ncard ≤ 1 := by
  have hsub : (l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy).Subsingleton := by
    intro θ₁ hθ₁ θ₂ hθ₂
    rw [mem_l0SolutionSet_iff_zeroResidualSet] at hθ₁ hθ₂
    have hunion_inter := Finset.card_union_add_card_inter
      (zeroResidualSet βΦ βy θ₁) (zeroResidualSet βΦ βy θ₂)
    have hunion_le : (zeroResidualSet βΦ βy θ₁ ∪ zeroResidualSet βΦ βy θ₂).card ≤ dZ :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin dZ)
    have hinter : dΦ ≤ (zeroResidualSet βΦ βy θ₁ ∩ zeroResidualSet βΦ βy θ₂).card := by omega
    exact eq_of_dΦ_le_card_inter hGP βy hinter
  exact (Set.ncard_le_one hsub.finite).mpr fun a ha b' hb' ↦ hsub ha hb'

/-- Point identification under full instrument validity `b = d_Z` whenever `1 ≤ d_Φ`, `0 < d_Z`,
and `(βΦOfLaw Φ (obsLaw m)).rank = d_Φ`. -/
theorem ncard_l0SolutionSet_full_le_one {dZ dX dΦ : ℕ}
    {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (_hdΦ : 1 ≤ dΦ) (hdZ : 0 < dZ) (m : StructuralEqModel dZ dX dΦ Φ)
    (hrank : (βΦOfLaw (dZ := dZ) Φ (obsLaw m)).rank = dΦ) :
    (l0SolutionSet dZ dΦ dZ (by omega) le_rfl
      (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m))).ncard ≤ 1 := by
  set βΦ := βΦOfLaw (dZ := dZ) Φ (obsLaw m)
  set βy := βyOfLaw (obsLaw m)
  have hsub : (l0SolutionSet dZ dΦ dZ (by omega) le_rfl βΦ βy).Subsingleton := by
    intro θ₁ hθ₁ θ₂ hθ₂
    rw [mem_l0SolutionSet_iff_zeroResidualSet] at hθ₁ hθ₂
    have hfull : ∀ θ : EuclideanSpace ℝ (Fin dΦ),
        dZ ≤ (zeroResidualSet βΦ βy θ).card → βΦᵀ *ᵥ θ.ofLp = βy.ofLp := by
      intro θ hcard
      have huniv : zeroResidualSet βΦ βy θ = Finset.univ := Finset.eq_univ_of_card _
        (le_antisymm (Finset.card_le_univ _) (by simpa [Fintype.card_fin] using hcard))
      ext i
      have hi : i ∈ zeroResidualSet βΦ βy θ := huniv ▸ Finset.mem_univ i
      rw [mem_zeroResidualSet_iff] at hi
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply]
      have hsum : (∑ j : Fin dΦ, βΦ j i * θ j) = ∑ j : Fin dΦ, θ j * βΦ j i :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    have htr : βΦᵀ.rank = dΦ := by rw [Matrix.rank_transpose, hrank]
    have hker := βΦᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, htr, Module.finrank_pi, Fintype.card_fin] at hker
    have hinj : Function.Injective βΦᵀ.mulVec :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel hker))
    exact PiLp.ext (congrFun (hinj ((hfull θ₁ hθ₁).trans (hfull θ₂ hθ₂).symm)))
  exact (Set.ncard_le_one hsub.finite).mpr fun a ha b' hb' ↦ hsub ha hb'

private lemma card_filter_lt_fin (dZ k : ℕ) (hk : k ≤ dZ) :
    (Finset.univ.filter fun i : Fin dZ ↦ i.val < k).card = k := by
  let f : Fin k → Fin dZ := fun r ↦ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩
  have hinj : Function.Injective f := fun r₁ r₂ heq ↦ Fin.ext (Fin.mk.inj heq)
  have himg : Finset.univ.image f = Finset.univ.filter fun i : Fin dZ ↦ i.val < k := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Sharpness of the point-identification threshold `d_Z + d_Φ - 1 < 2 * b`: whenever
`2 ≤ d_Φ`, `d_Φ ≤ b ≤ d_Z`, and `2 * b ≤ d_Z + d_Φ - 1`, there exist `βΦ` in general position and
`βy` admitting at least two distinct solutions in `l0SolutionSet`. -/
theorem exists_two_mem_l0SolutionSet_of_two_mul_le {dZ dΦ b : ℕ} (hb_pos : 0 < b)
    (hb_le : b ≤ dZ) (hdΦ : 2 ≤ dΦ) (hb : dΦ ≤ b) (h2b : 2 * b ≤ dZ + dΦ - 1) :
    ∃ (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)),
      InGeneralPosition βΦ ∧
      2 ≤ (l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy).ncard := by
  have hdZ : dΦ ≤ dZ := hb.trans hb_le
  have hblt : b < dZ := by omega
  let βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ := Matrix.of fun j i ↦ (i : ℝ) ^ (j : ℕ)
  let P₂ : Polynomial ℝ := ∏ c ∈ Finset.range (dΦ - 1), (Polynomial.X - Polynomial.C (c : ℝ))
  have hP₂_deg : P₂.natDegree < dΦ := by
    calc
      P₂.natDegree ≤ ∑ c ∈ Finset.range (dΦ - 1),
          (Polynomial.X - Polynomial.C (c : ℝ)).natDegree := Polynomial.natDegree_prod_le _ _
      _ = ∑ _c ∈ Finset.range (dΦ - 1), 1 :=
          Finset.sum_congr rfl fun c _ ↦ Polynomial.natDegree_X_sub_C (c : ℝ)
      _ = dΦ - 1 := by simp
      _ < dΦ := by omega
  let θ₁ : EuclideanSpace ℝ (Fin dΦ) := 0
  let θ₂ : EuclideanSpace ℝ (Fin dΦ) := WithLp.toLp 2 fun j : Fin dΦ ↦ P₂.coeff j.val
  let βy : EuclideanSpace ℝ (Fin dZ) := WithLp.toLp 2 fun i : Fin dZ ↦
    if i.val < b then 0 else P₂.eval (i : ℝ)
  have hθ₂_eval : ∀ i : Fin dZ, (∑ j : Fin dΦ, θ₂ j * βΦ j i) = P₂.eval (i : ℝ) := fun i ↦ by
    have hsum : (∑ j : Fin dΦ, θ₂ j * βΦ j i) =
        ∑ j ∈ Finset.range dΦ, P₂.coeff j * (i : ℝ) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ P₂.coeff j * (i : ℝ) ^ j)]; rfl
    rw [hsum, ← Polynomial.eval_eq_sum_range' hP₂_deg]
  have hθ₁_mem : θ₁ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy := by
    rw [mem_l0SolutionSet_iff_zeroResidualSet]
    let S₁ : Finset (Fin dZ) := Finset.univ.filter fun i : Fin dZ ↦ i.val < b
    have hS₁_sub : S₁ ⊆ zeroResidualSet βΦ βy θ₁ := fun i hi ↦ by
      rw [mem_zeroResidualSet_iff]
      simp [θ₁, βy, (Finset.mem_filter.mp hi).2]
    exact (card_filter_lt_fin dZ b hb_le).symm.trans_le (Finset.card_le_card hS₁_sub)
  have hθ₂_mem : θ₂ ∈ l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy := by
    rw [mem_l0SolutionSet_iff_zeroResidualSet]
    let A : Finset (Fin dZ) := Finset.univ.filter fun i : Fin dZ ↦ i.val < dΦ - 1
    let B : Finset (Fin dZ) := Finset.univ.filter fun i : Fin dZ ↦ b ≤ i.val
    let S₁ : Finset (Fin dZ) := Finset.univ.filter fun i : Fin dZ ↦ i.val < b
    have hdisj : Disjoint A B := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hdisj_S₁ : Disjoint S₁ B := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion_S₁ : S₁ ∪ B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
      simp only [S₁, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hB_card : B.card = dZ - b := by
      have hsum := Finset.card_union_of_disjoint hdisj_S₁
      rw [hunion_S₁, Finset.card_univ, Fintype.card_fin, card_filter_lt_fin dZ b hb_le] at hsum
      exact Nat.eq_sub_of_add_eq' hsum.symm
    have hAB_sub : A ∪ B ⊆ zeroResidualSet βΦ βy θ₂ := by
      intro i hi
      rw [mem_zeroResidualSet_iff, hθ₂_eval i]
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
      rcases hi with ⟨_, hiA⟩ | ⟨_, hiB⟩
      · have hib : i.val < b := by omega
        have hβyi : βy i = 0 := by simp [βy, hib]
        have hev : P₂.eval (i : ℝ) = 0 := by
          simp only [P₂, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr hiA) (sub_self _)
        rw [hβyi, hev, sub_self]
      · have hnot : ¬ (i.val < b) := by omega
        have hβyi : βy i = P₂.eval (i : ℝ) := by simp [βy, hnot]
        rw [hβyi, sub_self]
    have hcard_le : b ≤ (A ∪ B).card := by
      rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_fin dZ (dΦ - 1) (by omega), hB_card]
      omega
    exact hcard_le.trans (Finset.card_le_card hAB_sub)
  have hne : θ₁ ≠ θ₂ := by
    intro heq
    let i₀ : Fin dZ := ⟨b, hblt⟩
    have h1 : (∑ j : Fin dΦ, θ₁ j * βΦ j i₀) = 0 := by simp [θ₁]
    have h2 : (∑ j : Fin dΦ, θ₂ j * βΦ j i₀) = P₂.eval (i₀ : ℝ) := hθ₂_eval i₀
    have hprod_ne : P₂.eval (i₀ : ℝ) ≠ 0 := by
      simp only [P₂, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro c hc
      rw [Finset.mem_range] at hc
      exact sub_ne_zero.mpr (Nat.cast_injective.ne (by dsimp [i₀]; omega))
    rw [heq, h2] at h1
    exact hprod_ne h1
  refine ⟨βΦ, βy, vandermonde_inGeneralPosition hdZ, ?_⟩
  have hpair : ({θ₁, θ₂} : Set (EuclideanSpace ℝ (Fin dΦ))) ⊆
      l0SolutionSet dZ dΦ b hb_pos hb_le βΦ βy := fun θ hθ ↦ by
    rcases hθ with rfl | rfl <;> assumption
  have hfin := finite_l0SolutionSet_of_inGeneralPosition hb_pos hb_le (by omega) hdZ hb
    (vandermonde_inGeneralPosition hdZ) βy
  exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hpair hfin)

end L0Cardinality

/-! ### Compiling Structural Equation Model Counterexamples for Section 3.2 Bounds -/

section CounterexampleSEMs

private lemma memLp_id_rademacherMeasure :
    MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    Measure.map_id] with x hx
  rcases hx with h | h <;> rw [id_eq] at h <;> simp [h]

private lemma rademacherPi_measurePreserving_eval (dZ : ℕ) (i : Fin dZ) :
    MeasurePreserving (fun ω : Fin dZ → ℝ ↦ ω i)
      (Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure)
      TauCeti.Probability.rademacherMeasure := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, dZ = n + 1 := ⟨dZ - 1, (Nat.sub_add_cancel i.pos).symm⟩
  exact measurePreserving_fst.comp (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) i)

private lemma memLp_eval_rademacherPi (dZ : ℕ) (i : Fin dZ) :
    MemLp (fun ω : Fin dZ → ℝ ↦ ω i) 2
      (Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure) :=
  memLp_id_rademacherMeasure.comp_measurePreserving (rademacherPi_measurePreserving_eval dZ i)

private lemma integral_eval_rademacherPi (dZ : ℕ) (i : Fin dZ) :
    ∫ ω : Fin dZ → ℝ, ω i ∂(Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure) =
      0 := by
  have h1 := integral_map
    (μ := Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure)
    (φ := fun ω : Fin dZ → ℝ ↦ ω i) (f := id)
    (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
  dsimp only [id_eq] at h1
  rw [(rademacherPi_measurePreserving_eval dZ i).map_eq,
    TauCeti.Probability.integral_id_rademacherMeasure] at h1
  exact h1.symm

private lemma covariance_eval_rademacherPi (dZ : ℕ) (i k : Fin dZ) :
    cov[fun ω : Fin dZ → ℝ ↦ ω i, fun ω : Fin dZ → ℝ ↦ ω k;
        Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure] =
      if i = k then 1 else 0 := by
  let P : Measure (Fin dZ → ℝ) :=
    Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure
  rw [covariance_eq_sub (memLp_eval_rademacherPi dZ i) (memLp_eval_rademacherPi dZ k),
    integral_eval_rademacherPi dZ i, integral_eval_rademacherPi dZ k, mul_zero, sub_zero]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    have h1 := integral_map (μ := P) (φ := fun ω : Fin dZ → ℝ ↦ ω i) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [(rademacherPi_measurePreserving_eval dZ i).map_eq,
      TauCeti.Probability.integral_pow_rademacherMeasure 2] at h1
    have heq : ((fun ω : Fin dZ → ℝ ↦ ω i) * fun ω ↦ ω i) = fun ω ↦ (ω i) ^ 2 := by
      ext ω; rw [Pi.mul_apply, sq]
    rw [heq]
    exact h1.symm
  · rw [ite_eq_right hik]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, dZ = n + 1 := ⟨dZ - 1, (Nat.sub_add_cancel i.pos).symm⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, i.succAbove j₀ = k :=
      Fin.exists_succAbove_eq (Ne.symm hik)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have h1 := integral_map (μ := P) (φ := e) (f := fun z : ℝ × (Fin n → ℝ) ↦ z.1 * z.2 j₀)
      e.measurable.aemeasurable (by fun_prop)
    rw [(measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) i).map_eq] at h1
    have hprod : (∫ z : ℝ × (Fin n → ℝ), z.1 * z.2 j₀
        ∂(TauCeti.Probability.rademacherMeasure.prod
          (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))) = 0 := by
      rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : Fin n → ℝ ↦ y j₀),
        TauCeti.Probability.integral_id_rademacherMeasure, zero_mul]
    have heq : ((fun ω : Fin (n + 1) → ℝ ↦ ω i) * fun ω ↦ ω k) =
        fun ω ↦ (e ω).1 * (e ω).2 j₀ := by
      ext ω
      rw [Pi.mul_apply, ← hj₀]
      rfl
    rw [heq]
    exact h1.symm.trans hprod

private lemma covariance_linear_rademacherPi (dZ : ℕ) (c : Fin dZ → ℝ) (i : Fin dZ) :
    cov[fun ω : Fin dZ → ℝ ↦ ∑ k : Fin dZ, c k * ω k, fun ω : Fin dZ → ℝ ↦ ω i;
        Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure] = c i := by
  let P : Measure (Fin dZ → ℝ) :=
    Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure
  have hmem : ∀ k : Fin dZ, MemLp (fun ω : Fin dZ → ℝ ↦ c k * ω k) 2 P :=
    fun k ↦ (memLp_eval_rademacherPi dZ k).const_mul (c k)
  rw [covariance_fun_sum_left hmem (memLp_eval_rademacherPi dZ i)]
  have hterm : ∀ k : Fin dZ,
      cov[fun ω : Fin dZ → ℝ ↦ c k * ω k, fun ω : Fin dZ → ℝ ↦ ω i; P] =
        if k = i then c i else 0 := fun k ↦ by
    rw [covariance_const_mul_left, covariance_eval_rademacherPi dZ k i]
    split_ifs with hki
    · subst hki; simp
    · simp
  simp_rw [hterm]
  simp

@[reducible] private noncomputable def rademacherLinearSEM (dZ dΦ : ℕ)
    (A : Matrix (Fin dΦ) (Fin dZ) ℝ) (γ₀ : EuclideanSpace ℝ (Fin dZ))
    (θ₀ : EuclideanSpace ℝ (Fin dΦ)) :
    StructuralEqModel dZ dΦ dΦ id where
  Ω := Fin dZ → ℝ
  P := Measure.pi fun _ : Fin dZ ↦ TauCeti.Probability.rademacherMeasure
  EZ := Fin dZ → ℝ
  EX := EuclideanSpace ℝ (Fin dΦ)
  EY := ℝ
  εZ := id
  εX := fun _ ↦ 0
  εY := fun _ ↦ 0
  fZ := WithLp.toLp 2
  fX := fun z _ ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)
  gY := fun z _ ↦ inner ℝ γ₀ z
  θStar := θ₀
  measurable_εZ := measurable_id
  measurable_εX := measurable_const
  measurable_εY := measurable_const
  measurable_fZ := (PiLp.continuous_toLp 2 (fun _ : Fin dZ ↦ ℝ)).measurable
  measurable_fX := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin dΦ ↦ ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
    exact (EuclideanSpace.proj k).continuous.measurable.comp continuous_fst.measurable
  measurable_gY :=
    (continuous_const.inner continuous_id).measurable.comp continuous_fst.measurable
  memLp_Z := fun i ↦ memLp_eval_rademacherPi dZ i
  memLp_ΦX := fun j ↦ by
    convert memLp_finsetSum' Finset.univ fun k _ ↦
      (memLp_eval_rademacherPi dZ k).const_mul (A j k) using 1
    ext ω
    simp [Matrix.mulVec, dotProduct]
  memLp_gY := by
    convert memLp_finsetSum' Finset.univ fun k _ ↦
      (memLp_eval_rademacherPi dZ k).const_mul (γ₀ k) using 1
    ext ω
    simp only [Finset.sum_apply]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl

private lemma rademacherLinearSEM_βΦ (dZ dΦ : ℕ) (A : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (γ₀ : EuclideanSpace ℝ (Fin dZ)) (θ₀ : EuclideanSpace ℝ (Fin dΦ)) :
    βΦOfLaw (dZ := dZ) id (obsLaw (rademacherLinearSEM dZ dΦ A γ₀ θ₀)) = A := by
  rw [βΦOfLaw_obsLaw measurable_id]
  ext j i
  rw [Matrix.of_apply]
  have h1 : (fun ω : Fin dZ → ℝ ↦
      id ((rademacherLinearSEM dZ dΦ A γ₀ θ₀).X ω) j) =
      fun ω ↦ ∑ k : Fin dZ, A j k * ω k := by
    ext ω; simp [rademacherLinearSEM, Matrix.mulVec, dotProduct]
  have h2 : (fun ω : Fin dZ → ℝ ↦ (rademacherLinearSEM dZ dΦ A γ₀ θ₀).Z ω i) =
      fun ω ↦ ω i := rfl
  rw [h1, h2]
  exact covariance_linear_rademacherPi dZ (fun k ↦ A j k) i

private lemma rademacherLinearSEM_γg (dZ dΦ : ℕ) (A : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (γ₀ : EuclideanSpace ℝ (Fin dZ)) (θ₀ : EuclideanSpace ℝ (Fin dΦ)) :
    (rademacherLinearSEM dZ dΦ A γ₀ θ₀).γg = γ₀ := by
  ext i
  rw [StructuralEqModel.γg_apply]
  have h1 : (fun ω : Fin dZ → ℝ ↦
      (rademacherLinearSEM dZ dΦ A γ₀ θ₀).gY ((rademacherLinearSEM dZ dΦ A γ₀ θ₀).Z ω)
        ((rademacherLinearSEM dZ dΦ A γ₀ θ₀).εY ω)) =
      fun ω ↦ ∑ k : Fin dZ, γ₀ k * ω k := by
    ext ω
    simp only [rademacherLinearSEM, StructuralEqModel.Z_apply]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  have h2 : (fun ω : Fin dZ → ℝ ↦ (rademacherLinearSEM dZ dΦ A γ₀ θ₀).Z ω i) =
      fun ω ↦ ω i := rfl
  rw [h1, h2]
  exact covariance_linear_rademacherPi dZ (fun k ↦ γ₀ k) i

private lemma rademacherLinearSEM_βy (dZ dΦ : ℕ) (A : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (γ₀ : EuclideanSpace ℝ (Fin dZ)) (θ₀ : EuclideanSpace ℝ (Fin dΦ)) :
    βyOfLaw (obsLaw (rademacherLinearSEM dZ dΦ A γ₀ θ₀)) =
      (WithLp.toLp 2 fun i : Fin dZ ↦ ∑ j : Fin dΦ, θ₀ j * A j i) + γ₀ := by
  have heq := βyOfLaw_eq_add_γg measurable_id (rademacherLinearSEM dZ dΦ A γ₀ θ₀)
  rwa [rademacherLinearSEM_βΦ, rademacherLinearSEM_γg] at heq

/-- Compiling `StructuralEqModel` counterexample for the multidimensional $L_0$ cardinality bound:
for `d_Z = 6, d_Φ = 2, b = 2` (with `2 < 6 - 2 + 1`), constructs a product-Rademacher SEM
satisfying `StrongAssoc` and `RelaxedExog` whose $L_0$ solution set has cardinality `15` whereas
the literal formula evaluates to `6`. -/
theorem exists_thm3_counterexample_sem :
    let spec := l0BudgetSpec 6 2 (by norm_num) (by norm_num)
    ∃ m : StructuralEqModel 6 2 2 id,
      m.Ω = (Fin 6 → ℝ) ∧
      HEq m.P (Measure.pi fun _ : Fin 6 ↦ TauCeti.Probability.rademacherMeasure) ∧
      StrongAssoc m ∧
      RelaxedExog (budgetSet spec) m ∧
      2 < 6 - 2 + 1 ∧
      (l0SolutionSet 6 2 2 (by norm_num) (by norm_num)
        (βΦOfLaw (dZ := 6) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard = 15 ∧
      (Nat.factorial 6 / (Nat.factorial 1 * Nat.factorial 5)) *
        ((6 - 2 + 1) / (6 - 2 - 2 + 1)) = 6 ∧
      ¬ ((l0SolutionSet 6 2 2 (by norm_num) (by norm_num)
        (βΦOfLaw (dZ := 6) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard ≤
        (Nat.factorial 6 / (Nat.factorial 1 * Nat.factorial 5)) *
          ((6 - 2 + 1) / (6 - 2 - 2 + 1))) := by
  intro spec
  let A : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of fun j i ↦ (i : ℝ) ^ (j : ℕ)
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
  let γ₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun i : Fin 6 ↦ (i : ℝ) ^ 2 - (i : ℝ)
  let m := rademacherLinearSEM 6 2 A γ₀ θ₀
  have hβΦ : βΦOfLaw (dZ := 6) id (obsLaw m) = A := rademacherLinearSEM_βΦ 6 2 A γ₀ θ₀
  have hγg : m.γg = γ₀ := rademacherLinearSEM_γg 6 2 A γ₀ θ₀
  have hβy : βyOfLaw (obsLaw m) = WithLp.toLp 2 fun i : Fin 6 ↦ (i : ℝ) ^ 2 := by
    rw [rademacherLinearSEM_βy 6 2 A γ₀ θ₀]; ext i; simp [A, θ₀, γ₀, Fin.sum_univ_two]
  have hGP : InGeneralPosition (βΦOfLaw (dZ := 6) id (obsLaw m)) :=
    hβΦ ▸ vandermonde_inGeneralPosition (by norm_num)
  have hAssoc : StrongAssoc m :=
    strongAssoc_of_inGeneralPosition (by norm_num) (by norm_num) m hGP
  have hExog : RelaxedExog (budgetSet spec) m := by
    rw [relaxedExog_iff, mem_budgetSet_l0BudgetSpec_iff, hγg]
    have hsub : ({0, 1} : Finset (Fin 6)) ⊆ Finset.univ.filter fun i : Fin 6 ↦ γ₀ i = 0 := by
      intro i hi; fin_cases i <;> simp_all [γ₀]
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 6)).card).trans (Finset.card_le_card hsub)
  have hchoose : Nat.choose 6 2 = 15 := by decide
  have hncard : (l0SolutionSet 6 2 2 (by norm_num) (by norm_num)
      (βΦOfLaw (dZ := 6) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard = 15 := by
    rw [hβΦ, hβy, ncard_l0SolutionSet_vandermonde 6 2 (by norm_num) (by norm_num), hchoose]
  have hlit : (Nat.factorial 6 / (Nat.factorial 1 * Nat.factorial 5)) *
      ((6 - 2 + 1) / (6 - 2 - 2 + 1)) = 6 := by decide
  refine ⟨m, rfl, HEq.rfl, hAssoc, hExog, by norm_num, hncard, hlit, ?_⟩
  rw [hncard, hlit]
  norm_num

/-- Compiling `StructuralEqModel` counterexample for the scalar $L_0$ cardinality bound and
point-identification threshold: for `d_Z = 4, d_Φ = 1, b = 1` (with `1 < 4 / 2`), constructs a
product-Rademacher SEM satisfying `StrongAssoc` and `RelaxedExog` whose $L_0$ solution set has
cardinality `4`. -/
theorem exists_cor32_counterexample_sem :
    let spec := l0BudgetSpec 4 1 (by norm_num) (by norm_num)
    ∃ m : StructuralEqModel 4 1 1 id,
      m.Ω = (Fin 4 → ℝ) ∧
      HEq m.P (Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure) ∧
      StrongAssoc m ∧
      RelaxedExog (budgetSet spec) m ∧
      1 < 4 / 2 ∧
      (l0SolutionSet 4 1 1 (by norm_num) (by norm_num)
        (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard = 4 ∧
      4 / (4 - 1) = 1 ∧
      ¬ ((l0SolutionSet 4 1 1 (by norm_num) (by norm_num)
        (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard ≤ 4 / (4 - 1)) := by
  intro spec
  let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
  let γ₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦ (i : ℝ)
  let m := rademacherLinearSEM 4 1 A γ₀ 0
  have hβΦ : βΦOfLaw (dZ := 4) id (obsLaw m) = A := rademacherLinearSEM_βΦ 4 1 A γ₀ 0
  have hγg : m.γg = γ₀ := rademacherLinearSEM_γg 4 1 A γ₀ 0
  have hβy : βyOfLaw (obsLaw m) = γ₀ := by
    rw [rademacherLinearSEM_βy 4 1 A γ₀ 0]; ext i; simp [γ₀]
  have hAssoc : StrongAssoc m := by
    rw [strongAssoc_iff, hβΦ]
    refine ⟨?_, fun i heq ↦ ?_⟩
    · have h1 : (A.submatrix (Equiv.refl (Fin 1)) (fun _ : Fin 1 ↦ (0 : Fin 4))) = 1 := by
        ext j k; fin_cases j; fin_cases k; simp [A]
      have hle : 1 ≤ A.rank := by
        calc
          1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
          _ = (A.submatrix (Equiv.refl (Fin 1)) (fun _ : Fin 1 ↦ (0 : Fin 4))).rank := by rw [h1]
          _ ≤ A.rank := Matrix.rank_submatrix_le A _ _
      exact le_antisymm (Matrix.rank_le_height A) hle
    · have h0 := congrFun heq 0; simp [A] at h0
  have hExog : RelaxedExog (budgetSet spec) m := by
    rw [relaxedExog_iff, mem_budgetSet_l0BudgetSpec_iff, hγg]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [γ₀]⟩⟩
  have hncard : (l0SolutionSet 4 1 1 (by norm_num) (by norm_num)
      (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard = 4 := by
    have htight := ncard_l0SolutionSet_scalar_tight 4 1 (by norm_num) (by norm_num)
    have hβy_eq : (WithLp.toLp 2 fun i : Fin 4 ↦
        if i.val < (4 / 1) * 1 then ((i.val / 1 : ℕ) : ℝ) else ((4 / 1 : ℕ) : ℝ)) = γ₀ := by
      ext i
      have hi : i.val < (4 / 1) * 1 := by omega
      simp [γ₀, hi]
    rw [hβy_eq] at htight
    rw [hβΦ, hβy]
    exact htight
  have hlit : 4 / (4 - 1) = 1 := by decide
  refine ⟨m, rfl, HEq.rfl, hAssoc, hExog, by norm_num, hncard, hlit, ?_⟩
  rw [hncard, hlit]
  norm_num

/-- Compiling `StructuralEqModel` counterexample for multidimensional point identification:
for `d_Z = 4, d_Φ = 2, b = 3` (with `4 + 2 - 1 < 2 * 3`), constructs a product-Rademacher SEM
satisfying `StrongAssoc` and `InGeneralPosition` whose $L_0$ solution set has cardinality `1`. -/
theorem exists_cor31_counterexample_sem :
    let spec := l0BudgetSpec 4 3 (by norm_num) (by norm_num)
    ∃ m : StructuralEqModel 4 2 2 id,
      m.Ω = (Fin 4 → ℝ) ∧
      HEq m.P (Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure) ∧
      StrongAssoc m ∧
      InGeneralPosition (βΦOfLaw (dZ := 4) id (obsLaw m)) ∧
      RelaxedExog (budgetSet spec) m ∧
      (l0SolutionSet 4 2 3 (by norm_num) (by norm_num)
        (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard = 1 := by
  intro spec
  let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun j i ↦ (i : ℝ) ^ (j : ℕ)
  let γ₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (![0, 0, 0, 1] : Fin 4 → ℝ)
  let m := rademacherLinearSEM 4 2 A γ₀ 0
  have hβΦ : βΦOfLaw (dZ := 4) id (obsLaw m) = A := rademacherLinearSEM_βΦ 4 2 A γ₀ 0
  have hγg : m.γg = γ₀ := rademacherLinearSEM_γg 4 2 A γ₀ 0
  have hβy : βyOfLaw (obsLaw m) = γ₀ := by
    rw [rademacherLinearSEM_βy 4 2 A γ₀ 0]; ext i; simp [γ₀]
  have hGP : InGeneralPosition (βΦOfLaw (dZ := 4) id (obsLaw m)) :=
    hβΦ ▸ vandermonde_inGeneralPosition (by norm_num)
  have hAssoc : StrongAssoc m :=
    strongAssoc_of_inGeneralPosition (by norm_num) (by norm_num) m hGP
  have h0_card : 3 ≤ (zeroResidualSet A γ₀ 0).card := by
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ zeroResidualSet A γ₀ 0 := by
      intro i hi
      rw [mem_zeroResidualSet_iff]
      fin_cases i <;> simp_all [γ₀]
    exact (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  have hExog : RelaxedExog (budgetSet spec) m := by
    rw [relaxedExog_iff, mem_budgetSet_l0BudgetSpec_iff, hγg]
    simpa [zeroResidualSet] using h0_card
  have hupper : (l0SolutionSet 4 2 3 (by norm_num) (by norm_num)
      (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard ≤ 1 :=
    ncard_l0SolutionSet_le_one_of_two_mul_gt (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hGP _
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ l0SolutionSet 4 2 3 (by norm_num) (by norm_num)
      (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m)) := by
    rw [mem_l0SolutionSet_iff_zeroResidualSet, hβΦ, hβy]
    exact h0_card
  have hlower : 1 ≤ (l0SolutionSet 4 2 3 (by norm_num) (by norm_num)
      (βΦOfLaw (dZ := 4) id (obsLaw m)) (βyOfLaw (obsLaw m))).ncard :=
    Set.ncard_pos (finite_l0SolutionSet_of_inGeneralPosition (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hGP _) |>.mpr ⟨0, h0_mem⟩
  exact ⟨m, rfl, HEq.rfl, hAssoc, hGP, hExog, le_antisymm hupper hlower⟩

end CounterexampleSEMs

end Papers.arxiv_2411_06913
