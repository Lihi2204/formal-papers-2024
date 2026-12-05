module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Indicator Random Processes, Incompatible Families, Mixture Characteristic Functions, and Parity

Formalizes Sections 2 and 3 together with the conditionally periodic Poisson parity indicator
foundations of Valery Doobko and Elena Karachanskaya, *Indicator Random Processes and its
Application for Modeling Open Stochastic Systems* (`arXiv:2402.02493v1`).

## Main declarations

- **Indicator random processes and basic algebra**:
  `Papers.arxiv_2402_02493.IsIndicatorProcess`, `Papers.arxiv_2402_02493.isIndicatorProcess_iff`,
  `Papers.arxiv_2402_02493.IsIndicatorProcess.rpow_eq_self`,
  `Papers.arxiv_2402_02493.IsIndicatorProcess.one_sub_rpow_eq_self`,
  `Papers.arxiv_2402_02493.IsIndicatorProcess.integral_eq_prob_eq_one`,
  `Papers.arxiv_2402_02493.IsIndicatorProcess.prob_eq_zero_eq_one_sub_integral`.
- **Incompatible processes and complete incompatible groups**:
  `Papers.arxiv_2402_02493.AreIncompatible`,
  `Papers.arxiv_2402_02493.IsCompleteIncompatibleGroup`,
  `Papers.arxiv_2402_02493.incompatibleGroup`,
  `Papers.arxiv_2402_02493.incompatibleGroup_mul_eq_zero`,
  `Papers.arxiv_2402_02493.sum_incompatibleGroup_eq_one`,
  `Papers.arxiv_2402_02493.isCompleteIncompatibleGroup_incompatibleGroup`,
  `Papers.arxiv_2402_02493.integral_incompatibleGroup_castSucc_of_iIndepFun`,
  `Papers.arxiv_2402_02493.integral_incompatibleGroup_last_of_iIndepFun`.
- **Mixture process and its characteristic function**:
  `Papers.arxiv_2402_02493.mixtureProcess`,
  `Papers.arxiv_2402_02493.cexp_mixtureProcess_eq_sum`,
  `Papers.arxiv_2402_02493.charFun_mixtureProcess`,
  `Papers.arxiv_2402_02493.charFun_mixtureProcess_succ`,
  `Papers.arxiv_2402_02493.exists_dependent_charFun_mixtureProcess_ne`.
- **Conditionally periodic parity indicators and homogeneous Poisson processes**:
  `Papers.arxiv_2402_02493.IsConditionallyPeriodicIndicator`,
  `Papers.arxiv_2402_02493.evenParityIndicator`,
  `Papers.arxiv_2402_02493.oddParityIndicator`,
  `Papers.arxiv_2402_02493.integral_cos_pi_mul_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.integral_evenParityIndicator_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.tsum_prob_even_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.tsum_prob_odd_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2402_02493.IsHomogeneousPoissonProcess`,
  `Papers.arxiv_2402_02493.exists_homogeneousPoissonProcess_model`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`):
  - Definition 1: `Papers.arxiv_2402_02493.IsIndicatorProcess`.
  - Property 1, Eq. (1): `Papers.arxiv_2402_02493.IsIndicatorProcess.rpow_eq_self`,
    `Papers.arxiv_2402_02493.IsIndicatorProcess.one_sub_rpow_eq_self`.
  - Property 2, Eq. (2):
    `Papers.arxiv_2402_02493.IsIndicatorProcess.integral_eq_prob_eq_one`,
    `Papers.arxiv_2402_02493.IsIndicatorProcess.prob_eq_zero_eq_one_sub_integral`.
  - Definition 2, Eq. (3): `Papers.arxiv_2402_02493.AreIncompatible`,
    `Papers.arxiv_2402_02493.IsCompleteIncompatibleGroup`,
    `Papers.arxiv_2402_02493.isCompleteIncompatibleGroup_iff_existsUnique_eq_one`.
  - Lemma 1, Eqs. (4)–(6):
    `Papers.arxiv_2402_02493.incompatibleGroup`,
    `Papers.arxiv_2402_02493.incompatibleGroup_mul_eq_zero`,
    `Papers.arxiv_2402_02493.sum_incompatibleGroup_eq_one`,
    `Papers.arxiv_2402_02493.isCompleteIncompatibleGroup_incompatibleGroup`.
  - Eq. (7), Theorem 1: `Papers.arxiv_2402_02493.mixtureProcess`,
    `Papers.arxiv_2402_02493.charFun_mixtureProcess`,
    `Papers.arxiv_2402_02493.charFun_mixtureProcess_succ`.
  - Definition 3, Eqs. (9)–(10), lines 318–326, 378, 401–415:
    `Papers.arxiv_2402_02493.IsConditionallyPeriodicIndicator`,
    `Papers.arxiv_2402_02493.evenParityIndicator`,
    `Papers.arxiv_2402_02493.oddParityIndicator`,
    `Papers.arxiv_2402_02493.integral_evenParityIndicator_of_hasLaw_poissonMeasure`,
    `Papers.arxiv_2402_02493.tsum_prob_even_of_hasLaw_poissonMeasure`,
    `Papers.arxiv_2402_02493.tsum_prob_odd_of_hasLaw_poissonMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Nat

namespace Papers.arxiv_2402_02493

/-! ### Section 2: Indicator random processes and incompatible families -/

section IndicatorDefs

variable {ι Ω : Type*}

/-- An indicator random process takes only the two values `0` or `1` at every time and sample
point. -/
def IsIndicatorProcess (χ : ι → Ω → ℝ) : Prop :=
  ∀ t ω, χ t ω = 0 ∨ χ t ω = 1

/-- Definitional `↔` characterization of `IsIndicatorProcess`. -/
@[simp, grind =]
theorem isIndicatorProcess_iff {χ : ι → Ω → ℝ} :
    IsIndicatorProcess χ ↔ ∀ t ω, χ t ω = 0 ∨ χ t ω = 1 :=
  Iff.rfl

/-- An indicator random process is everywhere nonnegative. -/
theorem IsIndicatorProcess.nonneg {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ) (t : ι) (ω : Ω) :
    0 ≤ χ t ω := by
  rcases hχ t ω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- An indicator random process is everywhere bounded above by `1`. -/
theorem IsIndicatorProcess.le_one {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ) (t : ι) (ω : Ω) :
    χ t ω ≤ 1 := by
  rcases hχ t ω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Absolute value of an indicator random process equals itself. -/
theorem IsIndicatorProcess.abs_eq_self {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) : |χ t ω| = χ t ω :=
  abs_of_nonneg (hχ.nonneg t ω)

/-- Norm of an indicator random process is bounded by `1`. -/
theorem IsIndicatorProcess.norm_le_one {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) : ‖χ t ω‖ ≤ 1 := by
  rw [Real.norm_eq_abs, hχ.abs_eq_self t ω]
  exact hχ.le_one t ω

/-- Subtracting an indicator random process from `1` yields an indicator random process. -/
theorem IsIndicatorProcess.one_sub {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ) :
    IsIndicatorProcess (fun t ω ↦ 1 - χ t ω) := fun t ω ↦ by
  rcases hχ t ω with h0 | h1
  · exact Or.inr (by simp [h0])
  · exact Or.inl (by simp [h1])

/-- Pointwise product of two indicator random processes is an indicator random process. -/
theorem IsIndicatorProcess.mul {χ₁ χ₂ : ι → Ω → ℝ} (h₁ : IsIndicatorProcess χ₁)
    (h₂ : IsIndicatorProcess χ₂) :
    IsIndicatorProcess (fun t ω ↦ χ₁ t ω * χ₂ t ω) := fun t ω ↦ by
  rcases h₁ t ω with h0 | h1
  · exact Or.inl (by simp [h0])
  · rcases h₂ t ω with k0 | k1
    · exact Or.inl (by simp [h1, k0])
    · exact Or.inr (by simp [h1, k1])

/-- Finite pointwise product of indicator random processes is an indicator random process. -/
theorem isIndicatorProcess_finsetProd {κ : Type*} (s : Finset κ) (χ : κ → ι → Ω → ℝ)
    (hχ : ∀ j ∈ s, IsIndicatorProcess (χ j)) :
    IsIndicatorProcess (fun t ω ↦ ∏ j ∈ s, χ j t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t ω; exact Or.inr (by simp)
  | @insert a s ha ih =>
    have hmul := (hχ a (mem_insert_self a s)).mul
      (ih fun j hj ↦ hχ j (mem_insert_of_mem hj))
    intro t ω
    simpa only [prod_insert ha] using hmul t ω

/-- Pointwise orthogonality `χ(t) (1 - χ(t)) = 0` for any indicator random process. -/
theorem IsIndicatorProcess.mul_one_sub_self {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) : χ t ω * (1 - χ t ω) = 0 := by
  rcases hχ t ω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Squaring an indicator random process leaves it invariant. -/
theorem IsIndicatorProcess.sq_eq_self {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) : (χ t ω) ^ 2 = χ t ω := by
  rcases hχ t ω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Raising an indicator random process to any positive natural power leaves it invariant. -/
theorem IsIndicatorProcess.pow_eq_self {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) {k : ℕ} (hk : 1 ≤ k) : (χ t ω) ^ k = χ t ω := by
  rcases hχ t ω with h0 | h1
  · rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hk)]
  · rw [h1, one_pow]

/-- Raising an indicator random process to any positive real power `α > 0` leaves it invariant. -/
theorem IsIndicatorProcess.rpow_eq_self {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) {α : ℝ} (hα : 0 < α) : (χ t ω) ^ α = χ t ω := by
  rcases hχ t ω with h0 | h1
  · rw [h0, Real.zero_rpow hα.ne']
  · rw [h1, Real.one_rpow]

/-- Raising `1 - χ(t)` to any positive real power `α > 0` leaves it invariant. -/
theorem IsIndicatorProcess.one_sub_rpow_eq_self {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ)
    (t : ι) (ω : Ω) {α : ℝ} (hα : 0 < α) : (1 - χ t ω) ^ α = 1 - χ t ω :=
  hχ.one_sub.rpow_eq_self t ω hα

/-- Sharpness of `0 < α`: at `α = 0`, the zero indicator process fails `(χ t ω) ^ α = χ t ω`. -/
theorem exists_isIndicatorProcess_rpow_zero_ne_self :
    ∃ χ : ℝ≥0 → Unit → ℝ, IsIndicatorProcess χ ∧ (χ 0 ()) ^ (0 : ℝ) ≠ χ 0 () :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ Or.inl rfl, by simp⟩

end IndicatorDefs

section IndicatorMeasure

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An indicator random process is integrable at time `t` on any finite measure space whenever
`χ t` is a.e. measurable. -/
theorem IsIndicatorProcess.integrable [IsFiniteMeasure P] {χ : ι → Ω → ℝ}
    (hχ : IsIndicatorProcess χ) {t : ι} (hm : AEMeasurable (χ t) P) :
    Integrable (χ t) P :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ hχ.norm_le_one t ω)

/-- Expectation of an indicator random process equals the probability that it takes value `1`. -/
theorem IsIndicatorProcess.integral_eq_prob_eq_one {χ : ι → Ω → ℝ}
    (hχ : IsIndicatorProcess χ) {t : ι} (hm : Measurable (χ t)) :
    ∫ ω, χ t ω ∂P = P.real {ω | χ t ω = 1} := by
  have h1 : MeasurableSet {ω | χ t ω = 1} := hm (measurableSet_singleton 1)
  have heq : χ t = {ω | χ t ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rcases hχ t ω with h0 | h1'
    · simp [Set.indicator_of_notMem, h0]
    · simp [Set.indicator_of_mem, h1']
  calc ∫ ω, χ t ω ∂P
      = ∫ ω, ({ω' | χ t ω' = 1}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P := by rw [← heq]
    _ = P.real {ω | χ t ω = 1} := by rw [integral_indicator_const 1 h1, smul_eq_mul, mul_one]

/-- On a probability space, the probability that an indicator random process takes value `0`
equals `1 - E[χ(t)]`. -/
theorem IsIndicatorProcess.prob_eq_zero_eq_one_sub_integral [IsProbabilityMeasure P]
    {χ : ι → Ω → ℝ} (hχ : IsIndicatorProcess χ) {t : ι} (hm : Measurable (χ t)) :
    P.real {ω | χ t ω = 0} = 1 - ∫ ω, χ t ω ∂P := by
  have h0 : MeasurableSet {ω | χ t ω = 0} := hm (measurableSet_singleton 0)
  have hdisj : Disjoint {ω | χ t ω = 1} {ω | χ t ω = 0} :=
    Set.disjoint_left.mpr fun ω ha hb ↦ one_ne_zero (ha.symm.trans hb)
  have hunion : {ω | χ t ω = 1} ∪ {ω | χ t ω = 0} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (hχ t ω).symm
  have hsum : P.real {ω | χ t ω = 1} + P.real {ω | χ t ω = 0} = 1 := by
    rw [← measureReal_union hdisj h0, hunion, probReal_univ]
  rw [hχ.integral_eq_prob_eq_one hm]
  linarith

end IndicatorMeasure

section IncompatibleProcesses

variable {κ ι Ω : Type*}

/-- A family of random processes `ξ` is **incompatible** if distinct members have zero pointwise
product at every time and sample point (at most one member is nonzero at each `(t, ω)`). -/
def AreIncompatible (ξ : κ → ι → Ω → ℝ) : Prop :=
  ∀ t ω i j, i ≠ j → ξ i t ω * ξ j t ω = 0

/-- Definitional `↔` characterization of `AreIncompatible`. -/
@[simp, grind =]
theorem areIncompatible_iff {ξ : κ → ι → Ω → ℝ} :
    AreIncompatible ξ ↔ ∀ t ω i j, i ≠ j → ξ i t ω * ξ j t ω = 0 :=
  Iff.rfl

/-- `AreIncompatible` is equivalent to saying that at each `(t, ω)`, at most one index `i` can
have `ξ i t ω ≠ 0`. -/
theorem areIncompatible_iff_eq_zero_or_eq_zero {ξ : κ → ι → Ω → ℝ} :
    AreIncompatible ξ ↔ ∀ t ω i j, i ≠ j → ξ i t ω = 0 ∨ ξ j t ω = 0 := by
  simp_rw [AreIncompatible, mul_eq_zero]

/-- A finite family of processes `z` forms a **complete group of incompatible processes** if each
`z i` is an indicator random process, distinct processes are incompatible, and their pointwise sum
is identically `1`. -/
def IsCompleteIncompatibleGroup [Fintype κ] (z : κ → ι → Ω → ℝ) : Prop :=
  (∀ i, IsIndicatorProcess (z i)) ∧ AreIncompatible z ∧ ∀ t ω, ∑ i, z i t ω = 1

/-- Definitional `↔` characterization of `IsCompleteIncompatibleGroup`. -/
@[simp, grind =]
theorem isCompleteIncompatibleGroup_iff [Fintype κ] {z : κ → ι → Ω → ℝ} :
    IsCompleteIncompatibleGroup z ↔
      (∀ i, IsIndicatorProcess (z i)) ∧ AreIncompatible z ∧ ∀ t ω, ∑ i, z i t ω = 1 :=
  Iff.rfl

/-- A finite family of indicator processes forms a complete incompatible group if and only if at
every `(t, ω)` there exists a unique index `i` with `z i t ω = 1` (and `z j t ω = 0` for
`j ≠ i`). -/
theorem isCompleteIncompatibleGroup_iff_existsUnique_eq_one [Fintype κ] {z : κ → ι → Ω → ℝ} :
    IsCompleteIncompatibleGroup z ↔
      (∀ i, IsIndicatorProcess (z i)) ∧ ∀ t ω, ∃! i, z i t ω = 1 := by
  classical
  constructor
  · rintro ⟨hind, hinc, hsum⟩
    refine ⟨hind, fun t ω ↦ ?_⟩
    have hex : ∃ i, z i t ω = 1 := by
      by_contra hall
      push Not at hall
      have hz0 : ∀ i, z i t ω = 0 := fun i ↦ (hind i t ω).resolve_right (hall i)
      have h0 : ∑ i, z i t ω = 0 := Finset.sum_eq_zero fun i _ ↦ hz0 i
      linarith [hsum t ω]
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hji
    have hm := hinc t ω j i hji
    rw [hj, hi, mul_one] at hm
    exact one_ne_zero hm
  · rintro ⟨hind, hexu⟩
    refine ⟨hind, fun t ω i j hij ↦ ?_, fun t ω ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := hexu t ω
      by_cases hik : i = k
      · subst hik
        have hj0 : z j t ω = 0 :=
          (hind j t ω).resolve_right fun hj1 ↦ hij.symm (hk j hj1)
        simp [hj0]
      · have hi0 : z i t ω = 0 :=
          (hind i t ω).resolve_right fun hi1 ↦ hik (hk i hi1)
        simp [hi0]
    · obtain ⟨k, hk1, hkuniq⟩ := hexu t ω
      rw [Finset.sum_eq_single k]
      · exact hk1
      · intro j _ hjk
        exact (hind j t ω).resolve_right fun hj1 ↦ hjk (hkuniq j hj1)
      · intro hk
        exact absurd (Finset.mem_univ k) hk

/-- Canonical construction of a complete group of `m + 1` incompatible indicator processes from
`m` indicator processes `χ₀, …, χ_{m-1}`:
`z_k(t) = χ_k(t) ∏_{j < k} (1 - χ_j(t))` for `k < m`, and `z_m(t) = ∏_{j < m} (1 - χ_j(t))`. -/
def incompatibleGroup {m : ℕ} (χ : Fin m → ι → Ω → ℝ) (i : Fin (m + 1)) (t : ι) (ω : Ω) : ℝ :=
  Fin.lastCases (∏ j : Fin m, (1 - χ j t ω))
    (fun k ↦ χ k t ω * ∏ j ∈ Finset.Iio k, (1 - χ j t ω)) i

/-- Unfolding equation for `incompatibleGroup`. -/
theorem incompatibleGroup_def {m : ℕ} (χ : Fin m → ι → Ω → ℝ) :
    incompatibleGroup χ = fun i t ω ↦
      Fin.lastCases (∏ j : Fin m, (1 - χ j t ω))
        (fun k ↦ χ k t ω * ∏ j ∈ Finset.Iio k, (1 - χ j t ω)) i :=
  rfl

/-- Evaluation of `incompatibleGroup` on `k.castSucc` (`1 ≤ k ≤ n - 1` in 1-indexed source
notation). -/
@[simp, grind =]
theorem incompatibleGroup_castSucc {m : ℕ} (χ : Fin m → ι → Ω → ℝ) (k : Fin m)
    (t : ι) (ω : Ω) :
    incompatibleGroup χ k.castSucc t ω =
      χ k t ω * ∏ j ∈ Finset.Iio k, (1 - χ j t ω) := by
  simp [incompatibleGroup]

/-- Evaluation of `incompatibleGroup` at the final index `Fin.last m` (`z_n(t)` in source
notation). -/
@[simp, grind =]
theorem incompatibleGroup_last {m : ℕ} (χ : Fin m → ι → Ω → ℝ) (t : ι) (ω : Ω) :
    incompatibleGroup χ (Fin.last m) t ω = ∏ j : Fin m, (1 - χ j t ω) := by
  simp [incompatibleGroup]

/-- At the initial index `0 : Fin (m + 2)`, `z₁(t) = χ₁(t)`. -/
theorem incompatibleGroup_zero {m : ℕ} (χ : Fin (m + 1) → ι → Ω → ℝ) (t : ι) (ω : Ω) :
    incompatibleGroup χ 0 t ω = χ 0 t ω := by
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  have hIio : Finset.Iio (0 : Fin (m + 1)) = ∅ := by ext x; simp
  rw [h0, incompatibleGroup_castSucc, hIio, Finset.prod_empty, mul_one]

/-- Every member of `incompatibleGroup χ` is an indicator random process whenever each `χ j` is. -/
theorem isIndicatorProcess_incompatibleGroup {m : ℕ} {χ : Fin m → ι → Ω → ℝ}
    (hχ : ∀ j, IsIndicatorProcess (χ j)) (i : Fin (m + 1)) :
    IsIndicatorProcess (incompatibleGroup χ i) := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · intro t ω
    simpa only [incompatibleGroup_last] using
      isIndicatorProcess_finsetProd Finset.univ (fun j t' ω' ↦ 1 - χ j t' ω')
        (fun j _ ↦ (hχ j).one_sub) t ω
  · intro t ω
    simpa only [incompatibleGroup_castSucc] using
      ((hχ k).mul (isIndicatorProcess_finsetProd (Finset.Iio k)
        (fun j t' ω' ↦ 1 - χ j t' ω') (fun j _ ↦ (hχ j).one_sub))) t ω

/-- Distinct processes in `incompatibleGroup χ` have zero pointwise product. -/
theorem incompatibleGroup_mul_eq_zero {m : ℕ} {χ : Fin m → ι → Ω → ℝ}
    (hχ : ∀ j, IsIndicatorProcess (χ j)) (t : ι) (ω : Ω)
    {i l : Fin (m + 1)} (hil : i ≠ l) :
    incompatibleGroup χ i t ω * incompatibleGroup χ l t ω = 0 := by
  wlog hlt : i < l generalizing i l
  · rw [mul_comm]
    exact this hil.symm (lt_of_le_of_ne (not_lt.mp hlt) hil.symm)
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hlt.trans_le (Fin.le_last l)))
  refine Fin.lastCases ?_ (fun r hkr ↦ ?_) l hlt
  · intro _
    simp only [incompatibleGroup_castSucc, incompatibleGroup_last]
    have hsplit : (∏ j : Fin m, (1 - χ j t ω)) =
        (1 - χ k t ω) * ∏ j ∈ Finset.univ.erase k, (1 - χ j t ω) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - χ j t ω) (Finset.mem_univ k)).symm
    rw [hsplit]
    calc (χ k t ω * ∏ j ∈ Finset.Iio k, (1 - χ j t ω)) *
          ((1 - χ k t ω) * ∏ j ∈ Finset.univ.erase k, (1 - χ j t ω))
        = (χ k t ω * (1 - χ k t ω)) *
            ((∏ j ∈ Finset.Iio k, (1 - χ j t ω)) *
              ∏ j ∈ Finset.univ.erase k, (1 - χ j t ω)) := by ring
      _ = 0 := by rw [(hχ k).mul_one_sub_self t ω, zero_mul]
  · simp only [Fin.castSucc_lt_castSucc_iff, incompatibleGroup_castSucc] at hkr ⊢
    have hmem : k ∈ Finset.Iio r := Finset.mem_Iio.mpr hkr
    have hsplit : (∏ j ∈ Finset.Iio r, (1 - χ j t ω)) =
        (1 - χ k t ω) * ∏ j ∈ (Finset.Iio r).erase k, (1 - χ j t ω) :=
      (Finset.mul_prod_erase (Finset.Iio r) (fun j ↦ 1 - χ j t ω) hmem).symm
    rw [hsplit]
    calc (χ k t ω * ∏ j ∈ Finset.Iio k, (1 - χ j t ω)) *
          (χ r t ω * ((1 - χ k t ω) * ∏ j ∈ (Finset.Iio r).erase k, (1 - χ j t ω)))
        = (χ k t ω * (1 - χ k t ω)) *
            ((∏ j ∈ Finset.Iio k, (1 - χ j t ω)) * χ r t ω *
              ∏ j ∈ (Finset.Iio r).erase k, (1 - χ j t ω)) := by ring
      _ = 0 := by rw [(hχ k).mul_one_sub_self t ω, zero_mul]

/-- The processes `incompatibleGroup χ` are mutually incompatible. -/
theorem areIncompatible_incompatibleGroup {m : ℕ} {χ : Fin m → ι → Ω → ℝ}
    (hχ : ∀ j, IsIndicatorProcess (χ j)) :
    AreIncompatible (incompatibleGroup χ) :=
  fun t ω _ _ hij ↦ incompatibleGroup_mul_eq_zero hχ t ω hij

/-- Pointwise partition-of-unity identity `∑_{i=0}^m z_i(t) = 1` (algebraic telescoping, holding
even without binary-value assumptions on `χ`). -/
theorem sum_incompatibleGroup_eq_one {m : ℕ} (χ : Fin m → ι → Ω → ℝ) (t : ι) (ω : Ω) :
    ∑ i : Fin (m + 1), incompatibleGroup χ i t ω = 1 := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    exact incompatibleGroup_last χ t ω
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, incompatibleGroup_last, Fin.prod_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hstep (k : Fin m) :
        incompatibleGroup χ k.castSucc.castSucc t ω =
          incompatibleGroup (fun j : Fin m ↦ χ j.castSucc) k.castSucc t ω := by
      simp only [incompatibleGroup_castSucc]
      congr 1
      have hset : Finset.Iio k.castSucc = (Finset.Iio k).map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_Iio, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hx
          obtain ⟨y, rfl⟩ := Fin.eq_castSucc_of_ne_last
            (ne_of_lt (hx.trans (Fin.castSucc_lt_last k)))
          exact ⟨y, Fin.castSucc_lt_castSucc_iff.mp hx, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact Fin.castSucc_lt_castSucc_iff.mpr hy
      rw [hset, Finset.prod_map]
      rfl
    have hlast_mid :
        incompatibleGroup χ (Fin.last m).castSucc t ω =
          χ (Fin.last m) t ω * ∏ j : Fin m, (1 - χ j.castSucc t ω) := by
      simp only [incompatibleGroup_castSucc]
      congr 1
      have hset : Finset.Iio (Fin.last m) = Finset.univ.map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply]
        exact ⟨fun hx ↦ Fin.eq_castSucc_of_ne_last (ne_of_lt hx),
          fun ⟨y, hy⟩ ↦ hy ▸ Fin.castSucc_lt_last y⟩
      rw [hset, Finset.prod_map]
      rfl
    simp_rw [hstep, hlast_mid]
    have hcomb :
        (∑ x : Fin m, incompatibleGroup (fun j : Fin m ↦ χ j.castSucc) x.castSucc t ω +
          χ (Fin.last m) t ω * ∏ j : Fin m, (1 - χ j.castSucc t ω)) +
          (∏ i : Fin m, (1 - χ i.castSucc t ω)) * (1 - χ (Fin.last m) t ω) =
        ∑ i : Fin (m + 1), incompatibleGroup (fun j : Fin m ↦ χ j.castSucc) i t ω := by
      rw [Fin.sum_univ_castSucc, incompatibleGroup_last]
      ring
    rw [hcomb, ih (fun j : Fin m ↦ χ j.castSucc)]

/-- Given indicator random processes `χ₀, …, χ_{m-1}`, the processes `incompatibleGroup χ` form a
complete group of incompatible indicator random processes at every time `t`. -/
theorem isCompleteIncompatibleGroup_incompatibleGroup {m : ℕ} {χ : Fin m → ι → Ω → ℝ}
    (hχ : ∀ j, IsIndicatorProcess (χ j)) :
    IsCompleteIncompatibleGroup (incompatibleGroup χ) :=
  ⟨isIndicatorProcess_incompatibleGroup hχ, areIncompatible_incompatibleGroup hχ,
    sum_incompatibleGroup_eq_one χ⟩

end IncompatibleProcesses

/-! ### Expectations of `incompatibleGroup` and Section 3: Mixture characteristic function -/

section MixtureCharFun

variable {m : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integral_finset_prod_of_iIndepFun {κ : Type*} [IsProbabilityMeasure P]
    (s : Finset κ) {f : κ → Ω → ℝ} (hf_indep : iIndepFun f P)
    (hf_meas : ∀ j, Measurable (f j)) :
    ∫ ω, (∏ j ∈ s, f j ω) ∂P = ∏ j ∈ s, ∫ ω, f j ω ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    have hpair : IndepFun (f a) (∏ j ∈ s, f j) P :=
      (hf_indep.indepFun_finsetProd_of_notMem hf_meas ha).symm
    have hmul_eq : (fun ω ↦ f a ω * ∏ j ∈ s, f j ω) = f a * ∏ j ∈ s, f j := by
      ext ω; simp [Finset.prod_apply]
    have hs_meas : Measurable (∏ j ∈ s, f j) := by
      rw [show (∏ j ∈ s, f j) = fun ω ↦ ∏ j ∈ s, f j ω by ext ω; simp [Finset.prod_apply]]
      exact Finset.measurable_prod s fun j _ ↦ hf_meas j
    rw [hmul_eq, hpair.integral_mul_eq_mul_integral (hf_meas a).aestronglyMeasurable
      hs_meas.aestronglyMeasurable]
    simp_rw [Finset.prod_apply]
    rw [ih]

/-- Expectation of the `k`-th incompatible indicator process `z_k(t)` for mutually independent
indicator processes `χ j`: `E[z_k(t)] = P(χ_k(t) = 1) ∏_{j < k} (1 - P(χ_j(t) = 1))`. -/
theorem integral_incompatibleGroup_castSucc_of_iIndepFun [IsProbabilityMeasure P]
    {χ : Fin m → ι → Ω → ℝ} (hχ : ∀ j, IsIndicatorProcess (χ j)) (t : ι)
    (hmχ : ∀ j, Measurable (χ j t)) (hind : iIndepFun (fun j : Fin m ↦ χ j t) P)
    (k : Fin m) :
    ∫ ω, incompatibleGroup χ k.castSucc t ω ∂P =
      P.real {ω | χ k t ω = 1} * ∏ j ∈ Finset.Iio k, (1 - P.real {ω | χ j t ω = 1}) := by
  let gfn : Fin m → ℝ → ℝ := fun j x ↦ if j = k then x else 1 - x
  have hg_meas (j : Fin m) : Measurable (gfn j) := by
    by_cases hjk : j = k
    · rw [show gfn j = id by ext x; simp [gfn, hjk]]
      exact measurable_id
    · rw [show gfn j = fun x : ℝ ↦ 1 - x by ext x; simp [gfn, hjk]]
      exact measurable_const.sub measurable_id
  let f : Fin m → Ω → ℝ := fun j ↦ gfn j ∘ χ j t
  have hf_indep : iIndepFun f P := hind.comp gfn hg_meas
  have hf_meas (j : Fin m) : Measurable (f j) := (hg_meas j).comp (hmχ j)
  have hk_not_mem : k ∉ Finset.Iio k := by simp
  have heq : (fun ω ↦ incompatibleGroup χ k.castSucc t ω) =
      fun ω ↦ ∏ j ∈ insert k (Finset.Iio k), f j ω := by
    ext ω
    rw [Finset.prod_insert hk_not_mem, incompatibleGroup_castSucc]
    congr 1
    · simp [f, gfn]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := ne_of_lt (Finset.mem_Iio.mp hj)
      simp [f, gfn, hjk]
  rw [heq, integral_finset_prod_of_iIndepFun (insert k (Finset.Iio k)) hf_indep hf_meas,
    Finset.prod_insert hk_not_mem]
  congr 1
  · have hfk : f k = χ k t := by ext ω; simp [f, gfn]
    rw [hfk, (hχ k).integral_eq_prob_eq_one (hmχ k)]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := ne_of_lt (Finset.mem_Iio.mp hj)
    have hfj : f j = fun ω ↦ 1 - χ j t ω := by ext ω; simp [f, gfn, hjk]
    rw [hfj, integral_sub (integrable_const 1) ((hχ j).integrable (hmχ j).aemeasurable),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      (hχ j).integral_eq_prob_eq_one (hmχ j)]

/-- Expectation of the final incompatible indicator process `z_n(t) = ∏_{j < m} (1 - χ_j(t))`
for mutually independent indicator processes `χ j`. -/
theorem integral_incompatibleGroup_last_of_iIndepFun [IsProbabilityMeasure P]
    {χ : Fin m → ι → Ω → ℝ} (hχ : ∀ j, IsIndicatorProcess (χ j)) (t : ι)
    (hmχ : ∀ j, Measurable (χ j t)) (hind : iIndepFun (fun j : Fin m ↦ χ j t) P) :
    ∫ ω, incompatibleGroup χ (Fin.last m) t ω ∂P =
      ∏ j : Fin m, (1 - P.real {ω | χ j t ω = 1}) := by
  let f : Fin m → Ω → ℝ := fun j ↦ (fun x : ℝ ↦ 1 - x) ∘ χ j t
  have hf_indep : iIndepFun f P := hind.comp (fun _ x ↦ 1 - x) fun _ ↦ by fun_prop
  have hf_meas (j : Fin m) : Measurable (f j) :=
    (measurable_const.sub measurable_id).comp (hmχ j)
  have heq : (fun ω ↦ incompatibleGroup χ (Fin.last m) t ω) =
      fun ω ↦ ∏ j ∈ Finset.univ, f j ω := by
    ext ω; simp [f]
  rw [heq, integral_finset_prod_of_iIndepFun Finset.univ hf_indep hf_meas]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hfj : f j = fun ω ↦ 1 - χ j t ω := rfl
  rw [hfj, integral_sub (integrable_const 1) ((hχ j).integrable (hmχ j).aemeasurable),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    (hχ j).integral_eq_prob_eq_one (hmχ j)]

/-- Mixture random process `Y(t) = ∑_{i=0}^m z_i(t) g_i(t)` built from the complete incompatible
group `z = incompatibleGroup χ` and component processes `g`. -/
def mixtureProcess {m : ℕ} {ι Ω : Type*} (χ : Fin m → ι → Ω → ℝ)
    (g : Fin (m + 1) → ι → Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  ∑ i : Fin (m + 1), incompatibleGroup χ i t ω * g i t ω

/-- Function-level unfolding lemma for `mixtureProcess`. -/
theorem mixtureProcess_def {m : ℕ} {ι Ω : Type*} (χ : Fin m → ι → Ω → ℝ)
    (g : Fin (m + 1) → ι → Ω → ℝ) :
    mixtureProcess χ g = fun t ω ↦ ∑ i : Fin (m + 1), incompatibleGroup χ i t ω * g i t ω :=
  rfl

/-- Pointwise evaluation formula for `mixtureProcess`. -/
@[simp, grind =]
theorem mixtureProcess_apply {m : ℕ} {ι Ω : Type*} (χ : Fin m → ι → Ω → ℝ)
    (g : Fin (m + 1) → ι → Ω → ℝ) (t : ι) (ω : Ω) :
    mixtureProcess χ g t ω = ∑ i : Fin (m + 1), incompatibleGroup χ i t ω * g i t ω :=
  rfl

/-- Explicit expansion of `mixtureProcess` separating intermediate regimes `k < m` and the final
fallback regime `Fin.last m`. -/
theorem mixtureProcess_eq_sum_castSucc_add_last {m : ℕ} {ι Ω : Type*}
    (χ : Fin m → ι → Ω → ℝ) (g : Fin (m + 1) → ι → Ω → ℝ) (t : ι) (ω : Ω) :
    mixtureProcess χ g t ω =
      (∑ k : Fin m, χ k t ω * (∏ j ∈ Finset.Iio k, (1 - χ j t ω)) * g k.castSucc t ω) +
        (∏ j : Fin m, (1 - χ j t ω)) * g (Fin.last m) t ω := by
  rw [mixtureProcess_apply, Fin.sum_univ_castSucc, incompatibleGroup_last]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [incompatibleGroup_castSucc, mul_assoc]

/-- Pointwise complex exponential identity for a mixture over any complete incompatible indicator
group: because exactly one `z_i(t, ω) = 1` and all others vanish,
`exp(i β Y(t, ω)) = ∑_k z_k(t, ω) exp(i β g_k(t, ω))`. -/
theorem cexp_mixtureProcess_eq_sum {m : ℕ} {ι Ω : Type*} {χ : Fin m → ι → Ω → ℝ}
    (hχ : ∀ j, IsIndicatorProcess (χ j)) (g : Fin (m + 1) → ι → Ω → ℝ)
    (β : ℝ) (t : ι) (ω : Ω) :
    Complex.exp (Complex.I * (β : ℂ) * (mixtureProcess χ g t ω : ℂ)) =
      ∑ i : Fin (m + 1),
        (incompatibleGroup χ i t ω : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ)) := by
  have hcomp := (isCompleteIncompatibleGroup_iff_existsUnique_eq_one.mp
    (isCompleteIncompatibleGroup_incompatibleGroup hχ)).2 t ω
  obtain ⟨r, hr1, hruniq⟩ := hcomp
  have hr0 : ∀ i : Fin (m + 1), i ≠ r → incompatibleGroup χ i t ω = 0 := fun i hir ↦
    (isIndicatorProcess_incompatibleGroup hχ i t ω).resolve_right fun hi1 ↦ hir (hruniq i hi1)
  have hY : mixtureProcess χ g t ω = g r t ω := by
    rw [mixtureProcess_apply, Finset.sum_eq_single r]
    · rw [hr1, one_mul]
    · intro i _ hir; rw [hr0 i hir, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hY, Finset.sum_eq_single r]
  · rw [hr1, Complex.ofReal_one, one_mul]
  · intro i _ hir; rw [hr0 i hir, Complex.ofReal_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **Characteristic function of a mixture of incompatible indicator processes** (Theorem 1):
when `χ₀(t), …, χ_{m-1}(t)` are mutually independent indicator variables and the tuple
`(χ₀(t), …, χ_{m-1}(t))` is independent of each component `g_i(t)`, the characteristic function
`E[exp(i β Y(t))]` decomposes as the weighted sum of component characteristic functions with
weights `p_k(t) ∏_{j < k} (1 - p_j(t))` and `∏_{j < m} (1 - p_j(t))`. -/
theorem charFun_mixtureProcess [IsProbabilityMeasure P]
    {χ : Fin m → ι → Ω → ℝ} (hχ : ∀ j, IsIndicatorProcess (χ j))
    {g : Fin (m + 1) → ι → Ω → ℝ} (t : ι)
    (hmχ : ∀ j, Measurable (χ j t)) (hmg : ∀ i, AEMeasurable (g i t) P)
    (hindχ : iIndepFun (fun j : Fin m ↦ χ j t) P)
    (hindg : ∀ i : Fin (m + 1), IndepFun (fun ω (j : Fin m) ↦ χ j t ω) (g i t) P)
    (β : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (β : ℂ) * (mixtureProcess χ g t ω : ℂ)) ∂P =
      (∑ k : Fin m,
        (∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g k.castSucc t ω : ℂ)) ∂P) *
          (P.real {ω | χ k t ω = 1} : ℂ) *
          ∏ j ∈ Finset.Iio k, (1 - (P.real {ω | χ j t ω = 1} : ℂ))) +
      (∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g (Fin.last m) t ω : ℂ)) ∂P) *
        ∏ j : Fin m, (1 - (P.real {ω | χ j t ω = 1} : ℂ)) := by
  have hz_meas (i : Fin (m + 1)) : Measurable (incompatibleGroup χ i t) := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rw [show incompatibleGroup χ (Fin.last m) t = fun ω ↦ ∏ j : Fin m, (1 - χ j t ω) by
        ext ω; simp]
      exact Finset.measurable_prod Finset.univ fun j _ ↦ measurable_const.sub (hmχ j)
    · rw [show incompatibleGroup χ k.castSucc t =
        fun ω ↦ χ k t ω * ∏ j ∈ Finset.Iio k, (1 - χ j t ω) by ext ω; simp]
      exact (hmχ k).mul (Finset.measurable_prod (Finset.Iio k)
        fun j _ ↦ measurable_const.sub (hmχ j))
  have hexp_aem (i : Fin (m + 1)) :
      AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))) P := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (x : ℂ))) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hmg i).aestronglyMeasurable
  have hterm_int (i : Fin (m + 1)) :
      Integrable (fun ω ↦ (incompatibleGroup χ i t ω : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))) P := by
    refine Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.comp (hz_meas i)).aestronglyMeasurable.mul
        (hexp_aem i)) 1 (.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real]
    have h1 : ‖incompatibleGroup χ i t ω‖ ≤ 1 :=
      (isIndicatorProcess_incompatibleGroup hχ i).norm_le_one t ω
    have h2 : ‖Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))‖ = 1 := by
      rw [show Complex.I * (β : ℂ) * (g i t ω : ℂ) = ((β * g i t ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (β * g i t ω)
    rw [h2, mul_one]
    exact h1
  have hz_factor (i : Fin (m + 1)) :
      ∃ ψ : (Fin m → ℝ) → ℂ, Measurable ψ ∧
        (fun ω ↦ (incompatibleGroup χ i t ω : ℂ)) = ψ ∘ (fun ω (j : Fin m) ↦ χ j t ω) := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · refine ⟨fun v ↦ ((∏ j : Fin m, (1 - v j) : ℝ) : ℂ), ?_, ?_⟩
      · exact Complex.continuous_ofReal.measurable.comp
          (Finset.measurable_prod Finset.univ fun j _ ↦
            measurable_const.sub (measurable_pi_apply j))
      · ext ω; simp
    · refine ⟨fun v ↦ ((v k * ∏ j ∈ Finset.Iio k, (1 - v j) : ℝ) : ℂ), ?_, ?_⟩
      · exact Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply k).mul (Finset.measurable_prod (Finset.Iio k)
            fun j _ ↦ measurable_const.sub (measurable_pi_apply j)))
      · ext ω; simp
  have hterm_eq (i : Fin (m + 1)) :
      ∫ ω, (incompatibleGroup χ i t ω : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ)) ∂P =
      (∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ)) ∂P) *
        ((∫ ω, incompatibleGroup χ i t ω ∂P : ℝ) : ℂ) := by
    obtain ⟨ψ, hψ, hcomp⟩ := hz_factor i
    have hc : Measurable (fun x : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (x : ℂ))) := by fun_prop
    let F₁ : Ω → ℂ := fun ω ↦ (incompatibleGroup χ i t ω : ℂ)
    let F₂ : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))
    have hind_pair : IndepFun F₁ F₂ P := by
      dsimp [F₁, F₂]
      rw [hcomp]
      exact (hindg i).comp hψ hc
    have hmul_fn : (fun ω ↦ (incompatibleGroup χ i t ω : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))) = F₁ * F₂ := rfl
    rw [hmul_fn, hind_pair.integral_mul_eq_mul_integral
      (Complex.continuous_ofReal.measurable.comp (hz_meas i)).aestronglyMeasurable (hexp_aem i)]
    dsimp [F₁, F₂]
    rw [integral_complex_ofReal, mul_comm]
  have hsum_int : ∀ s : Finset (Fin (m + 1)),
      Integrable (fun ω ↦ ∑ i ∈ s, (incompatibleGroup χ i t ω : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))) P ∧
      ∫ ω, (∑ i ∈ s, (incompatibleGroup χ i t ω : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ))) ∂P =
      ∑ i ∈ s, ∫ ω, (incompatibleGroup χ i t ω : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (g i t ω : ℂ)) ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hterm_int a).add ih.1, by rw [integral_add (hterm_int a) ih.1, ih.2]⟩
  simp_rw [cexp_mixtureProcess_eq_sum hχ g β t]
  rw [(hsum_int Finset.univ).2, Fin.sum_univ_castSucc,
    hterm_eq (Fin.last m), integral_incompatibleGroup_last_of_iIndepFun hχ t hmχ hindχ]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hterm_eq k.castSucc, integral_incompatibleGroup_castSucc_of_iIndepFun hχ t hmχ hindχ k]
    push_cast
    ring
  · push_cast
    rfl

/-- Explicit `m + 1` form of Theorem 1 separating the leading `p₁(t) E[e^{i β g₁(t)}]` term,
the intermediate `2 ≤ k ≤ n - 1` sum, and the trailing `E[e^{i β g_n(t)}] ∏ (1 - p_j(t))` term. -/
theorem charFun_mixtureProcess_succ {r : ℕ} [IsProbabilityMeasure P]
    {χ : Fin (r + 1) → ι → Ω → ℝ} (hχ : ∀ j, IsIndicatorProcess (χ j))
    {g : Fin (r + 2) → ι → Ω → ℝ} (t : ι)
    (hmχ : ∀ j, Measurable (χ j t)) (hmg : ∀ i, AEMeasurable (g i t) P)
    (hindχ : iIndepFun (fun j : Fin (r + 1) ↦ χ j t) P)
    (hindg : ∀ i : Fin (r + 2), IndepFun (fun ω (j : Fin (r + 1)) ↦ χ j t ω) (g i t) P)
    (β : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (β : ℂ) * (mixtureProcess χ g t ω : ℂ)) ∂P =
      (P.real {ω | χ 0 t ω = 1} : ℂ) *
        (∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g 0 t ω : ℂ)) ∂P) +
      (∑ k : Fin r,
        (∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g k.succ.castSucc t ω : ℂ)) ∂P) *
          (P.real {ω | χ k.succ t ω = 1} : ℂ) *
          ∏ j ∈ Finset.Iio k.succ, (1 - (P.real {ω | χ j t ω = 1} : ℂ))) +
      (∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g (Fin.last (r + 1)) t ω : ℂ)) ∂P) *
        ∏ j : Fin (r + 1), (1 - (P.real {ω | χ j t ω = 1} : ℂ)) := by
  rw [charFun_mixtureProcess hχ t hmχ hmg hindχ hindg β, Fin.sum_univ_succ]
  have hIio0 : Finset.Iio (0 : Fin (r + 1)) = ∅ := by ext x; simp
  rw [hIio0, Finset.prod_empty, mul_one]
  change ((∫ ω, Complex.exp (Complex.I * (β : ℂ) * (g 0 t ω : ℂ)) ∂P) *
      (P.real {ω | χ 0 t ω = 1} : ℂ) + _) + _ = _
  ring

end MixtureCharFun

/-! ### Conditionally periodic parity indicators and homogeneous Poisson laws -/

section ParityAndPoisson

/-- An integer-indexed binary profile `χbar : ℕ → ℝ` is **conditionally periodic** (with period `2`)
if it takes values in `{0, 1}` and satisfies `χbar (n + 2 * k) = χbar n` for all `n, k : ℕ`
(so `t ↦ χbar (N t)` satisfies Definition 3 for every count process `N`). -/
def IsConditionallyPeriodicIndicator (χbar : ℕ → ℝ) : Prop :=
  (∀ n, χbar n = 0 ∨ χbar n = 1) ∧ ∀ n k, χbar (n + 2 * k) = χbar n

/-- Definitional `↔` characterization of `IsConditionallyPeriodicIndicator`. -/
@[simp, grind =]
theorem isConditionallyPeriodicIndicator_iff {χbar : ℕ → ℝ} :
    IsConditionallyPeriodicIndicator χbar ↔
      (∀ n, χbar n = 0 ∨ χbar n = 1) ∧ ∀ n k, χbar (n + 2 * k) = χbar n :=
  Iff.rfl

/-- Composing any count process `N : ι → Ω → ℕ` with a conditionally periodic indicator yields an
indicator random process satisfying `χ(N(t) + 2k) = χ(N(t))`. -/
theorem IsConditionallyPeriodicIndicator.isIndicatorProcess_comp {ι Ω : Type*}
    {χbar : ℕ → ℝ} (h : IsConditionallyPeriodicIndicator χbar) (N : ι → Ω → ℕ) :
    IsIndicatorProcess (fun t ω ↦ χbar (N t ω)) :=
  fun t ω ↦ h.1 (N t ω)

/-- Cosine parity identity `cos (π * n) = (-1) ^ n` for natural numbers `n`. -/
@[simp]
theorem cos_pi_mul_nat (n : ℕ) : Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := by
  rw [mul_comm, Real.cos_nat_mul_pi]

private lemma cos_pi_mul_nat_succ (n : ℕ) :
    Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) = -Real.cos (Real.pi * (n : ℝ)) := by
  rw [cos_pi_mul_nat, cos_pi_mul_nat, pow_succ, mul_neg_one]

/-- Even-parity indicator function `χbar(n) = (1/2) (1 + cos(π n))`, equal to `1` on even `n` and
`0` on odd `n` (Eq. (13)). -/
def evenParityIndicator (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.cos (Real.pi * (n : ℝ)))

/-- Odd-parity indicator function `(1/2) (1 - cos(π n)) = evenParityIndicator (n + 1)`, equal to
`0` on even `n` and `1` on odd `n` (Subsection 4.2, p. 7 and Eq. (20)). -/
def oddParityIndicator (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos (Real.pi * (n : ℝ)))

/-- Unfolding lemma for `evenParityIndicator`. -/
theorem evenParityIndicator_def (n : ℕ) :
    evenParityIndicator n = (1 / 2 : ℝ) * (1 + Real.cos (Real.pi * (n : ℝ))) :=
  rfl

/-- Unfolding lemma for `oddParityIndicator`. -/
theorem oddParityIndicator_def (n : ℕ) :
    oddParityIndicator n = (1 / 2 : ℝ) * (1 - Real.cos (Real.pi * (n : ℝ))) :=
  rfl

/-- `evenParityIndicator` evaluates to `1` on even integers `2 * s`. -/
@[simp, grind =]
theorem evenParityIndicator_two_mul (s : ℕ) : evenParityIndicator (2 * s) = 1 := by
  rw [evenParityIndicator_def, cos_pi_mul_nat, pow_mul, neg_one_sq, one_pow]
  norm_num

/-- `evenParityIndicator` evaluates to `0` on odd integers `2 * s + 1`. -/
@[simp, grind =]
theorem evenParityIndicator_two_mul_add_one (s : ℕ) : evenParityIndicator (2 * s + 1) = 0 := by
  rw [evenParityIndicator_def, cos_pi_mul_nat, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
  norm_num

/-- `oddParityIndicator` evaluates to `0` on even integers `2 * s`. -/
@[simp, grind =]
theorem oddParityIndicator_two_mul (s : ℕ) : oddParityIndicator (2 * s) = 0 := by
  rw [oddParityIndicator_def, cos_pi_mul_nat, pow_mul, neg_one_sq, one_pow]
  norm_num

/-- `oddParityIndicator` evaluates to `1` on odd integers `2 * s + 1`. -/
@[simp, grind =]
theorem oddParityIndicator_two_mul_add_one (s : ℕ) : oddParityIndicator (2 * s + 1) = 1 := by
  rw [oddParityIndicator_def, cos_pi_mul_nat, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
  norm_num

/-- Shifting `evenParityIndicator` by `1` yields `oddParityIndicator`. -/
@[simp]
theorem evenParityIndicator_add_one (n : ℕ) :
    evenParityIndicator (n + 1) = oddParityIndicator n := by
  rw [evenParityIndicator_def, oddParityIndicator_def, cos_pi_mul_nat_succ]
  ring

/-- Complementary relation `oddParityIndicator n = 1 - evenParityIndicator n`. -/
theorem oddParityIndicator_eq_one_sub_evenParityIndicator (n : ℕ) :
    oddParityIndicator n = 1 - evenParityIndicator n := by
  rw [evenParityIndicator_def, oddParityIndicator_def]
  ring

/-- Velocity-sign relation `2 * evenParityIndicator n - 1 = cos (π * n)` used in the Kac model. -/
@[simp]
theorem two_mul_evenParityIndicator_sub_one (n : ℕ) :
    2 * evenParityIndicator n - 1 = Real.cos (Real.pi * (n : ℝ)) := by
  rw [evenParityIndicator_def]
  ring

/-- `evenParityIndicator` is a conditionally periodic indicator (Definition 3). -/
theorem isConditionallyPeriodicIndicator_evenParityIndicator :
    IsConditionallyPeriodicIndicator evenParityIndicator := by
  refine ⟨fun n ↦ ?_, fun n k ↦ ?_⟩
  · rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
    · exact Or.inr (evenParityIndicator_two_mul s)
    · exact Or.inl (evenParityIndicator_two_mul_add_one s)
  · rw [evenParityIndicator_def, evenParityIndicator_def, cos_pi_mul_nat, cos_pi_mul_nat,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- `oddParityIndicator` is also a conditionally periodic indicator. -/
theorem isConditionallyPeriodicIndicator_oddParityIndicator :
    IsConditionallyPeriodicIndicator oddParityIndicator := by
  refine ⟨fun n ↦ ?_, fun n k ↦ ?_⟩
  · rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
    · exact Or.inl (oddParityIndicator_two_mul s)
    · exact Or.inr (oddParityIndicator_two_mul_add_one s)
  · rw [oddParityIndicator_eq_one_sub_evenParityIndicator,
      oddParityIndicator_eq_one_sub_evenParityIndicator,
      isConditionallyPeriodicIndicator_evenParityIndicator.2 n k]

/-- Expectation of `cos (π * n)` under `poissonMeasure r` equals `exp (-2 * r)`. -/
theorem integral_cos_pi_mul_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, Real.cos (Real.pi * (n : ℝ)) ∂(poissonMeasure r) = Real.exp (-2 * (r : ℝ)) := by
  rw [integral_poissonMeasure r]
  have hsum : HasSum (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * ((-(r : ℝ)) ^ n / (n ! : ℝ)))
      (Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ))) := by
    simpa only [← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))).mul_left (Real.exp (-(r : ℝ)))
  have hcongr : (fun n : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) •
      Real.cos (Real.pi * (n : ℝ))) =
      fun n : ℕ ↦ Real.exp (-(r : ℝ)) * ((-(r : ℝ)) ^ n / (n ! : ℝ)) := by
    ext n
    rw [smul_eq_mul, cos_pi_mul_nat, neg_eq_neg_one_mul (r : ℝ), mul_pow]
    ring
  rw [hcongr, hsum.tsum_eq, ← Real.exp_add]
  congr 1
  ring

/-- For any random variable `X : Ω → ℕ` with law `poissonMeasure r`, `E[cos(π X)] = exp(-2 r)`. -/
theorem integral_cos_pi_mul_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) :
    ∫ ω, Real.cos (Real.pi * (X ω : ℝ)) ∂P = Real.exp (-2 * (r : ℝ)) := by
  have hmap := integral_map hX.aemeasurable (measurable_of_countable (fun n : ℕ ↦
    Real.cos (Real.pi * (n : ℝ)))).aestronglyMeasurable
  rw [hX.map_eq] at hmap
  exact hmap.symm.trans (integral_cos_pi_mul_poissonMeasure r)

/-- For any `X : Ω → ℕ` with law `poissonMeasure r`,
`E[evenParityIndicator(X)] = (1/2) (1 + exp(-2 r))` (p. 6, line 326). -/
theorem integral_evenParityIndicator_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) :
    ∫ ω, evenParityIndicator (X ω) ∂P = (1 / 2 : ℝ) * (1 + Real.exp (-2 * (r : ℝ))) := by
  have := hX.isProbabilityMeasure
  have hint_cos : Integrable (fun ω ↦ Real.cos (Real.pi * (X ω : ℝ))) P :=
    Integrable.of_bound
      ((measurable_of_countable (fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ)))).comp_aemeasurable
        hX.aemeasurable).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simp_rw [evenParityIndicator_def]
  rw [integral_const_mul, integral_add (integrable_const 1) hint_cos,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_cos_pi_mul_of_hasLaw_poissonMeasure hX]

/-- For any `X : Ω → ℕ` with law `poissonMeasure r`,
`E[oddParityIndicator(X)] = (1/2) (1 - exp(-2 r))`. -/
theorem integral_oddParityIndicator_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) :
    ∫ ω, oddParityIndicator (X ω) ∂P = (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r : ℝ))) := by
  have := hX.isProbabilityMeasure
  have hint_cos : Integrable (fun ω ↦ Real.cos (Real.pi * (X ω : ℝ))) P :=
    Integrable.of_bound
      ((measurable_of_countable (fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ)))).comp_aemeasurable
        hX.aemeasurable).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simp_rw [oddParityIndicator_def]
  rw [integral_const_mul, integral_sub (integrable_const 1) hint_cos,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_cos_pi_mul_of_hasLaw_poissonMeasure hX]

/-- Even-value probability series for a Poisson random variable `X ~ Po(r)`:
`∑_{s=0}^∞ P(X = 2s) = exp(-r) cosh(r) = (1/2)(1 + exp(-2r))`
(p. 7, line 403 and p. 13, line 853). -/
theorem tsum_prob_even_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) :
    (∑' s : ℕ, P.real {ω | X ω = 2 * s}) = Real.exp (-(r : ℝ)) * Real.cosh (r : ℝ) ∧
      Real.exp (-(r : ℝ)) * Real.cosh (r : ℝ) = (1 / 2 : ℝ) * (1 + Real.exp (-2 * (r : ℝ))) := by
  have := hX.isProbabilityMeasure
  have htwo : -(r : ℝ) + -(r : ℝ) = -2 * (r : ℝ) := by ring
  have hcosh : Real.exp (-(r : ℝ)) * Real.cosh (r : ℝ) =
      (1 / 2 : ℝ) * (1 + Real.exp (-2 * (r : ℝ))) := by
    rw [Real.cosh_eq]
    calc Real.exp (-(r : ℝ)) * ((Real.exp (r : ℝ) + Real.exp (-(r : ℝ))) / 2)
        = (1 / 2 : ℝ) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) +
            Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-(r : ℝ) + (r : ℝ)) +
            Real.exp (-(r : ℝ) + -(r : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = (1 / 2 : ℝ) * (1 + Real.exp (-2 * (r : ℝ))) := by
          rw [neg_add_cancel, Real.exp_zero, htwo]
  refine ⟨?_, hcosh⟩
  have hsingle (k : ℕ) : P.real {ω | X ω = k} = (poissonMeasure r).real {k} := by
    have hpre : {ω | X ω = k} = X ⁻¹' {k} := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable
      (measurableSet_singleton k), hX.map_eq, measureReal_def]
  simp_rw [hsingle]
  have hsum_all : Summable (fun n : ℕ ↦ (poissonMeasure r).real {n}) := by
    simp_rw [poissonMeasure_real_singleton]
    exact (hasSum_one_poissonMeasure r).summable
  have hsum_even : Summable (fun s : ℕ ↦ (poissonMeasure r).real {2 * s}) :=
    hsum_all.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  let f : ℕ → ℝ := fun n ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) • evenParityIndicator n
  have hf_even : HasSum (fun s : ℕ ↦ f (2 * s)) (∑' s : ℕ, (poissonMeasure r).real {2 * s}) := by
    convert hsum_even.hasSum using 1
    ext s
    simp [f, poissonMeasure_real_singleton]
  have hf_odd : HasSum (fun s : ℕ ↦ f (2 * s + 1)) 0 := by
    convert hasSum_zero (α := ℝ) (β := ℕ) using 1
    ext s
    simp [f]
  have hf_tot : ∑' n : ℕ, f n = ∑' s : ℕ, (poissonMeasure r).real {2 * s} := by
    simpa only [add_zero] using (hf_even.even_add_odd hf_odd).tsum_eq
  have hint_eq : ∫ n : ℕ, evenParityIndicator n ∂(poissonMeasure r) =
      (1 / 2 : ℝ) * (1 + Real.exp (-2 * (r : ℝ))) :=
    integral_evenParityIndicator_of_hasLaw_poissonMeasure (HasLaw.id (μ := poissonMeasure r))
  rw [integral_poissonMeasure r] at hint_eq
  linarith [hf_tot, hint_eq, hcosh]

/-- Odd-value probability series for a Poisson random variable `X ~ Po(r)`:
`∑_{s=0}^∞ P(X = 2s + 1) = exp(-r) sinh(r) = (1/2)(1 - exp(-2r))` (p. 7, lines 404–405). -/
theorem tsum_prob_odd_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) :
    (∑' s : ℕ, P.real {ω | X ω = 2 * s + 1}) = Real.exp (-(r : ℝ)) * Real.sinh (r : ℝ) ∧
      Real.exp (-(r : ℝ)) * Real.sinh (r : ℝ) = (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r : ℝ))) ∧
      (∑' s : ℕ, P.real {ω | X ω = 2 * s + 1}) = 1 - ∑' s : ℕ, P.real {ω | X ω = 2 * s} := by
  have := hX.isProbabilityMeasure
  have htwo : -(r : ℝ) + -(r : ℝ) = -2 * (r : ℝ) := by ring
  have hsinh : Real.exp (-(r : ℝ)) * Real.sinh (r : ℝ) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r : ℝ))) := by
    rw [Real.sinh_eq]
    calc Real.exp (-(r : ℝ)) * ((Real.exp (r : ℝ) - Real.exp (-(r : ℝ))) / 2)
        = (1 / 2 : ℝ) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) -
            Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-(r : ℝ) + (r : ℝ)) -
            Real.exp (-(r : ℝ) + -(r : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r : ℝ))) := by
          rw [neg_add_cancel, Real.exp_zero, htwo]
  have hsingle (k : ℕ) : P.real {ω | X ω = k} = (poissonMeasure r).real {k} := by
    have hpre : {ω | X ω = k} = X ⁻¹' {k} := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable
      (measurableSet_singleton k), hX.map_eq, measureReal_def]
  have hsum_all : Summable (fun n : ℕ ↦ (poissonMeasure r).real {n}) := by
    simp_rw [poissonMeasure_real_singleton]
    exact (hasSum_one_poissonMeasure r).summable
  have hinj_odd : Function.Injective (fun s : ℕ ↦ 2 * s + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have hsum_odd : Summable (fun s : ℕ ↦ (poissonMeasure r).real {2 * s + 1}) :=
    hsum_all.comp_injective hinj_odd
  let f : ℕ → ℝ := fun n ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) • oddParityIndicator n
  have hf_even : HasSum (fun s : ℕ ↦ f (2 * s)) 0 := by
    convert hasSum_zero (α := ℝ) (β := ℕ) using 1
    ext s
    simp [f]
  have hf_odd : HasSum (fun s : ℕ ↦ f (2 * s + 1))
      (∑' s : ℕ, (poissonMeasure r).real {2 * s + 1}) := by
    convert hsum_odd.hasSum using 1
    ext s
    simp [f, poissonMeasure_real_singleton]
  have hf_tot : ∑' n : ℕ, f n = ∑' s : ℕ, (poissonMeasure r).real {2 * s + 1} := by
    simpa only [zero_add] using (hf_even.even_add_odd hf_odd).tsum_eq
  have hint_eq : ∫ n : ℕ, oddParityIndicator n ∂(poissonMeasure r) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r : ℝ))) :=
    integral_oddParityIndicator_of_hasLaw_poissonMeasure (HasLaw.id (μ := poissonMeasure r))
  rw [integral_poissonMeasure r] at hint_eq
  have hodd_val : (∑' s : ℕ, P.real {ω | X ω = 2 * s + 1}) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r : ℝ))) := by
    simp_rw [hsingle]
    linarith [hf_tot, hint_eq]
  have heven := tsum_prob_even_of_hasLaw_poissonMeasure hX
  refine ⟨hodd_val.trans hsinh.symm, hsinh, ?_⟩
  linarith [hodd_val, heven.1, heven.2]

/-- Sharpness witness for `hindg` in `charFun_mixtureProcess`: on `(ℕ, poissonMeasure 1)` with
`χ₀(n) = evenParityIndicator n` and dependent `g₀ = χ₀`, `g₁ = 0`, the product formula of Theorem 1
fails at `β = π`. -/
theorem exists_dependent_charFun_mixtureProcess_ne :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P)
      (χ : Fin 1 → ℝ≥0 → Ω → ℝ) (g : Fin 2 → ℝ≥0 → Ω → ℝ),
      (∀ j, IsIndicatorProcess (χ j)) ∧ (∀ j, Measurable (χ j 0)) ∧
      (∀ i, Measurable (g i 0)) ∧ iIndepFun (fun j : Fin 1 ↦ χ j 0) P ∧
      ∫ ω, Complex.exp (Complex.I * (Real.pi : ℂ) * (mixtureProcess χ g 0 ω : ℂ)) ∂P ≠
        (∑ k : Fin 1,
          (∫ ω, Complex.exp (Complex.I * (Real.pi : ℂ) * (g k.castSucc 0 ω : ℂ)) ∂P) *
            (P.real {ω | χ k 0 ω = 1} : ℂ) *
            ∏ j ∈ Finset.Iio k, (1 - (P.real {ω | χ j 0 ω = 1} : ℂ))) +
        (∫ ω, Complex.exp (Complex.I * (Real.pi : ℂ) * (g (Fin.last 1) 0 ω : ℂ)) ∂P) *
          ∏ j : Fin 1, (1 - (P.real {ω | χ j 0 ω = 1} : ℂ)) := by
  let P : Measure ℕ := poissonMeasure 1
  let χ : Fin 1 → ℝ≥0 → ℕ → ℝ := fun _ _ n ↦ evenParityIndicator n
  let g : Fin 2 → ℝ≥0 → ℕ → ℝ := fun i _ n ↦ if i = 0 then evenParityIndicator n else 0
  have hχ : ∀ j, IsIndicatorProcess (χ j) := fun _ _ n ↦
    isConditionallyPeriodicIndicator_evenParityIndicator.1 n
  have hmχ : ∀ j, Measurable (χ j 0) := fun _ ↦ measurable_of_countable _
  have hind1 : iIndepFun (fun j : Fin 1 ↦ χ j 0) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
    · simp
    · have hS : S = {i} := by ext j; simp [Subsingleton.elim j i, hi]
      subst hS
      simp
  refine ⟨ℕ, inferInstance, P, inferInstance, χ, g, hχ, hmχ,
    fun _ ↦ measurable_of_countable _, hind1, ?_⟩
  let p : ℝ := P.real {n | χ 0 0 n = 1}
  have hp_eq : p = (1 / 2 : ℝ) * (1 + Real.exp (-2)) := by
    change P.real {n | χ 0 (0 : ℝ≥0) n = 1} = _
    rw [← (hχ 0).integral_eq_prob_eq_one (t := (0 : ℝ≥0)) (hmχ 0)]
    simpa [P, χ] using integral_evenParityIndicator_of_hasLaw_poissonMeasure
      (HasLaw.id (μ := poissonMeasure 1))
  have hmix (n : ℕ) : mixtureProcess χ g 0 n = evenParityIndicator n := by
    rw [mixtureProcess_apply, Fin.sum_univ_two]
    have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    have hIio : Finset.Iio (0 : Fin 1) = ∅ := by ext x; simp
    rw [h0, h1, incompatibleGroup_castSucc, incompatibleGroup_last, hIio, Finset.prod_empty,
      mul_one]
    have hg0 : g (0 : Fin 1).castSucc 0 n = evenParityIndicator n := rfl
    have hg1 : g (Fin.last 1) 0 n = 0 := rfl
    rw [hg0, hg1, mul_zero, add_zero]
    simpa only [sq] using (hχ 0).sq_eq_self (0 : ℝ≥0) n
  have hexp_ind (n : ℕ) :
      Complex.exp (Complex.I * (Real.pi : ℂ) * (evenParityIndicator n : ℂ)) =
        ((1 - 2 * evenParityIndicator n : ℝ) : ℂ) := by
    rcases isConditionallyPeriodicIndicator_evenParityIndicator.1 n with h0 | h1
    · rw [h0]; simp
    · rw [h1, Complex.ofReal_one, mul_one, mul_comm Complex.I, Complex.exp_pi_mul_I]
      norm_num
  have hint_exp : ∫ n, Complex.exp (Complex.I * (Real.pi : ℂ) * (evenParityIndicator n : ℂ)) ∂P =
      ((1 - 2 * p : ℝ) : ℂ) := by
    simp_rw [hexp_ind]
    rw [integral_complex_ofReal,
      integral_sub (integrable_const 1)
        (((hχ 0).integrable (t := (0 : ℝ≥0)) (hmχ 0).aemeasurable).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      (hχ 0).integral_eq_prob_eq_one (t := (0 : ℝ≥0)) (hmχ 0)]
  have hlhs : ∫ n, Complex.exp (Complex.I * (Real.pi : ℂ) * (mixtureProcess χ g 0 n : ℂ)) ∂P =
      ((1 - 2 * p : ℝ) : ℂ) := by
    simp_rw [hmix]
    exact hint_exp
  rw [hlhs, Fin.sum_univ_one, Fin.prod_univ_one]
  have hIio : Finset.Iio (0 : Fin 1) = ∅ := by ext x; simp
  rw [hIio, Finset.prod_empty, mul_one]
  have hg0 : (fun n ↦ g (0 : Fin 1).castSucc 0 n) = evenParityIndicator := rfl
  have hg1 : (fun n ↦ g (Fin.last 1) 0 n) = fun _ ↦ 0 := rfl
  simp_rw [hg0, hg1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const,
    probReal_univ, Complex.real_smul, Complex.ofReal_one, one_mul, hint_exp]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.one_re, Complex.add_re, mul_zero, sub_zero] at hre
  have hp_def : P.real {ω | χ 0 0 ω = 1} = p := rfl
  rw [hp_def] at hre
  have hquad : 2 * p * (1 - p) = 0 := by linear_combination -hre
  have hp_pos : 0 < 2 * p := by rw [hp_eq]; positivity
  have hp_lt_one : 0 < 1 - p := by
    rw [hp_eq]
    have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  linarith [mul_pos hp_pos hp_lt_one]

/-- Canonical structure for a **homogeneous (stationary-increment) Poisson counting process**
`N : ℝ≥0 → Ω → ℕ` of rate `r : ℝ≥0` on `(Ω, P)`, starting at `0` almost surely with almost
surely monotone paths and independent `Po(r * (u - s))` increments. -/
structure IsHomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) (P : Measure Ω) : Prop where
  /-- `N` has independent increments under `P`. -/
  hasIndepIncrements : HasIndepIncrements N P
  /-- Each marginal `N t` is measurable. -/
  measurable : ∀ t, Measurable (N t)
  /-- `N 0 = 0` almost surely. -/
  ae_zero : ∀ᵐ ω ∂P, N 0 ω = 0
  /-- Sample paths `t ↦ N t ω` are almost surely monotone nondecreasing. -/
  ae_monotone : ∀ᵐ ω ∂P, Monotone (fun t ↦ N t ω)
  /-- Every increment `N u - N s` (`s ≤ u`) has law `poissonMeasure (r * (u - s))`. -/
  hasLaw_sub : ∀ ⦃s u : ℝ≥0⦄, s ≤ u →
    HasLaw (fun ω ↦ N u ω - N s ω) (poissonMeasure (r * (u - s))) P

/-- The ambient measure `P` of a homogeneous Poisson process is a probability measure. -/
theorem IsHomogeneousPoissonProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω}
    (hN : IsHomogeneousPoissonProcess N r P) : IsProbabilityMeasure P :=
  (hN.hasLaw_sub (le_refl (0 : ℝ≥0))).isProbabilityMeasure

/-- Marginal law `N t ~ Po(r * t)` at any time `t : ℝ≥0`. -/
theorem IsHomogeneousPoissonProcess.hasLaw_eval {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω}
    (hN : IsHomogeneousPoissonProcess N r P) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (r * t)) P := by
  have hlaw := hN.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ t)
  rw [tsub_zero] at hlaw
  refine hlaw.congr ?_
  filter_upwards [hN.ae_zero] with ω h0
  simp [h0]

/-- Expectation `E[cos(π N(t))] = exp(-2 r t)` for a homogeneous Poisson process. -/
theorem IsHomogeneousPoissonProcess.integral_cos_pi_mul {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω}
    (hN : IsHomogeneousPoissonProcess N r P) (t : ℝ≥0) :
    ∫ ω, Real.cos (Real.pi * (N t ω : ℝ)) ∂P = Real.exp (-2 * (r : ℝ) * (t : ℝ)) := by
  rw [integral_cos_pi_mul_of_hasLaw_poissonMeasure (hN.hasLaw_eval t)]
  push_cast
  ring_nf

/-- Concrete existence of a homogeneous Poisson counting process of arbitrary rate `r : ℝ≥0` on
the nontrivial random-measure probability space
`(Measure ℝ≥0, ((r : ℝ≥0∞) • nnvolume).poissonLaw)`, with `N 0 ω = 0` everywhere. -/
theorem exists_homogeneousPoissonProcess_model (r : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (N : ℝ≥0 → Ω → ℕ),
      Nontrivial Ω ∧ IsHomogeneousPoissonProcess N r P ∧ (∀ ω, N 0 ω = 0) := by
  let Λ : Measure ℝ≥0 := (r : ℝ≥0∞) • TauCeti.nnvolume
  have : IsLocallyFiniteMeasure Λ :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hPi : TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have : IsProbabilityMeasure Λ.poissonLaw := hPi.isProbabilityMeasure
  let N : ℝ≥0 → Measure ℝ≥0 → ℕ := fun t μ ↦ ⌊(μ (Set.Ioc 0 t)).toNNReal⌋₊
  have hnt : Nontrivial (Measure ℝ≥0) :=
    ⟨0, Measure.dirac 0, fun h ↦ by
      have := congrArg (fun μ : Measure ℝ≥0 ↦ μ Set.univ) h
      simp at this⟩
  refine ⟨Measure ℝ≥0, inferInstance, Λ.poissonLaw, inferInstance, N, hnt,
    ⟨hPi.hasIndepIncrements_nat_count, hPi.measurable_nat_count,
      .of_forall fun μ ↦ by simp [N], hPi.ae_monotone_nat_count,
      fun s u hsu ↦ hPi.hasLaw_nat_count_sub_smul_nnvolume hsu⟩,
    fun μ ↦ by simp [N]⟩

end ParityAndPoisson

end Papers.arxiv_2402_02493

end
end
