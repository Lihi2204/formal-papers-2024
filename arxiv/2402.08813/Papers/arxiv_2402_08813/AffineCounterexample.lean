module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.AffineTransform

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Section 3.5 Counterexamples (`AssmOpenloop` Does Not Imply `AssmN1Alt` or `AssmN2Alt`)

Counterexample formalization for `main.tex:585-586` and `691`,
which asserted that `AssmOpenloop` implies `AssmN1Alt` and `AssmN2Alt` for every affine cost
transformation `(α₁, α₂)` with `α₁ > 0`.

We construct an explicit `Bool`-state, `ℕ`-action MDP pair `(erratum2OrigMDP, erratum2HatMDP)`
with `γ = 1 / 2`, `w ≡ 1`, `κ = 1` that satisfies `AssmDPSolvable`, `AssmStability`, and
`AssmOpenloop`, yet has `greedySet (affineMDP M (1/2) 0 _) hatOptVal = ∅` and
`greedySet Mhat (fun s ↦ 2 * origOptVal s + 0) = ∅`.

## Main declarations

* `Papers.arxiv_2402_08813.erratum2OrigMDP`,
  `Papers.arxiv_2402_08813.erratum2HatMDP`: `Bool × ℕ` MDP counterexample pair.
* `Papers.arxiv_2402_08813.erratum2_assmDPSolvable`,
  `Papers.arxiv_2402_08813.erratum2_assmStability`,
  `Papers.arxiv_2402_08813.erratum2_assmOpenloop`: verification of `AssmDPSolvable`,
  `AssmStability`, and `AssmOpenloop` for `erratum2OrigMDP` and `erratum2HatMDP`.
* `Papers.arxiv_2402_08813.not_assmN1Alt_erratum2`,
  `Papers.arxiv_2402_08813.not_assmOpenloop_implies_assmN1Alt`: refutation of
  `AssmOpenloop → AssmN1Alt` at `(α₁, α₂) = (1 / 2, 0)`.
* `Papers.arxiv_2402_08813.not_assmN2Alt_erratum2`,
  `Papers.arxiv_2402_08813.not_assmOpenloop_implies_assmN2Alt`: refutation of
  `AssmOpenloop → AssmN2Alt` at `(α₁, α₂) = (2, 0)`.

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`, Section 3.5):
* `main.tex:585-586, 691`: counterexamples refuting `AssmOpenloop → AssmN1Alt / AssmN2Alt`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08813

section Erratum2Counterexample

private def erratum2Prob (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private lemma erratum2Prob_pos (n : ℕ) : 0 < erratum2Prob n := by
  rw [erratum2Prob]
  positivity

private lemma erratum2Prob_le_one (n : ℕ) : erratum2Prob n ≤ 1 := by
  rw [erratum2Prob, div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def erratum2Measure : Bool × ℕ → Measure Bool
  | (false, _) => Measure.dirac false
  | (true, n) =>
      ENNReal.ofReal (1 - erratum2Prob n) • Measure.dirac false +
        ENNReal.ofReal (erratum2Prob n) • Measure.dirac true

private def erratum2Kernel : Kernel (Bool × ℕ) Bool :=
  ⟨erratum2Measure, measurable_of_countable _⟩

private lemma isMarkovKernel_erratum2Kernel : IsMarkovKernel erratum2Kernel := by
  refine ⟨fun ⟨s, n⟩ ↦ ⟨?_⟩⟩
  change erratum2Measure (s, n) Set.univ = 1
  cases s
  · simp [erratum2Measure]
  · simp only [erratum2Measure, add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (erratum2Prob_le_one n)) (erratum2Prob_pos n).le]
    simp

private def erratum2Cost : Bool × ℕ → ℝ
  | (false, _) => 0
  | (true, n) => 7 / 4 - erratum2Prob n

private lemma erratum2Cost_nonneg (sa : Bool × ℕ) : 0 ≤ erratum2Cost sa := by
  rcases sa with ⟨s, n⟩
  cases s
  · exact le_rfl
  · simp only [erratum2Cost]
    linarith [erratum2Prob_le_one n]

private lemma erratum2Cost_le (sa : Bool × ℕ) : erratum2Cost sa ≤ 7 / 4 := by
  rcases sa with ⟨s, n⟩
  cases s
  · norm_num [erratum2Cost]
  · simp only [erratum2Cost]
    linarith [erratum2Prob_pos n]

/-- Original `Bool × ℕ` MDP witnessing the Section 3.5 counterexample (`main.tex:585-586, 691`):
`c(false, n) = 0`, `c(true, n) = 7/4 - 1/(n+1)`, `P(· | false, n) = δ_{false}`,
`P(· | true, n) = (1 - 1/(n+1)) δ_{false} + (1/(n+1)) δ_{true}`, `γ = 1/2`. -/
def erratum2OrigMDP : MDP Bool ℕ where
  kernel := erratum2Kernel
  isMarkovKernel_kernel := isMarkovKernel_erratum2Kernel
  cost := erratum2Cost
  measurable_cost := measurable_of_countable _
  cMin := 0
  cMin_le := erratum2Cost_nonneg
  γ := 1 / 2
  γ_pos := by norm_num
  γ_lt_one := by norm_num

/-- Approximate `Bool × ℕ` MDP witnessing the Section 3.5 counterexample (identical to
`erratum2OrigMDP`). -/
def erratum2HatMDP : MDP Bool ℕ := erratum2OrigMDP

@[simp]
private lemma erratum2OrigMDP_cost : erratum2OrigMDP.cost = erratum2Cost := (rfl)

@[simp]
private lemma erratum2OrigMDP_kernel : erratum2OrigMDP.kernel = erratum2Kernel := (rfl)

@[simp]
theorem erratum2OrigMDP_cMin : erratum2OrigMDP.cMin = 0 := (rfl)

@[simp]
theorem erratum2OrigMDP_cMinDiv : erratum2OrigMDP.cMinDiv = 0 := by
  rw [MDP.cMinDiv_def]; norm_num [erratum2OrigMDP]

@[simp]
theorem erratum2OrigMDP_γ : erratum2OrigMDP.γ = 1 / 2 := (rfl)

private lemma bool_abs_le_max (f : Bool → ℝ) (s : Bool) : |f s| ≤ max |f false| |f true| := by
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma erratum2_integrable_bool (f : Bool → ℝ) (μ : Measure Bool) [IsFiniteMeasure μ] :
    Integrable f μ :=
  (integrable_const (max |f false| |f true|)).mono'
    (measurable_of_countable f).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by simpa only [Real.norm_eq_abs] using bool_abs_le_max f s)

private lemma erratum2_integral_bool (f : Bool → ℝ) (n : ℕ) :
    (∫ s', f s' ∂(erratum2OrigMDP.kernel (false, n)) = f false) ∧
    (∫ s', f s' ∂(erratum2OrigMDP.kernel (true, n)) =
      (1 - erratum2Prob n) * f false + erratum2Prob n * f true) := by
  have hm : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  constructor
  · change ∫ s', f s' ∂(erratum2Measure (false, n)) = f false
    simp [erratum2Measure, integral_dirac' f false hm]
  · change ∫ s', f s' ∂(erratum2Measure (true, n)) = _
    simp only [erratum2Measure]
    have hfin1 : IsFiniteMeasure
        (ENNReal.ofReal (1 - erratum2Prob n) • Measure.dirac false) := by
      rw [isFiniteMeasure_iff, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hfin2 : IsFiniteMeasure
        (ENNReal.ofReal (erratum2Prob n) • Measure.dirac true) := by
      rw [isFiniteMeasure_iff, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hint1 : Integrable f
        (ENNReal.ofReal (1 - erratum2Prob n) • Measure.dirac false) :=
      erratum2_integrable_bool f _
    have hint2 : Integrable f
        (ENNReal.ofReal (erratum2Prob n) • Measure.dirac true) :=
      erratum2_integrable_bool f _
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac' f false hm, integral_dirac' f true hm,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (erratum2Prob_le_one n)),
      ENNReal.toReal_ofReal (erratum2Prob_pos n).le, smul_eq_mul, smul_eq_mul]

private lemma erratum2_integrable_cost (π : Kernel Bool ℕ) [IsMarkovKernel π] (s : Bool) :
    Integrable (fun a ↦ erratum2OrigMDP.cost (s, a)) (π s) :=
  (integrable_const (7 / 4 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs, erratum2OrigMDP_cost, abs_of_nonneg (erratum2Cost_nonneg (s, a))]
      exact erratum2Cost_le (s, a))

private lemma erratum2_isPolicyStable (π : Kernel Bool ℕ) [IsMarkovKernel π] :
    IsPolicyStable erratum2OrigMDP 1 (fun _ ↦ 1) π := by
  refine (isPolicyStable_const_one_iff erratum2OrigMDP π).mpr
    ⟨erratum2_integrable_cost π, 7 / 4, by norm_num, fun s ↦ ?_⟩
  rw [policyCost_def]
  calc |∫ a, erratum2OrigMDP.cost (s, a) ∂(π s)|
      ≤ ∫ a, |erratum2OrigMDP.cost (s, a)| ∂(π s) := abs_integral_le_integral_abs
    _ ≤ ∫ _, (7 / 4 : ℝ) ∂(π s) := integral_mono (erratum2_integrable_cost π s).abs
        (integrable_const _) fun a ↦ by
          rw [erratum2OrigMDP_cost, abs_of_nonneg (erratum2Cost_nonneg (s, a))]
          exact erratum2Cost_le (s, a)
    _ = 7 / 4 := by rw [integral_const, probReal_univ, one_smul]

private lemma erratum2_bellmanAction (v : Bool → ℝ) (s : Bool) (n : ℕ) :
    bellmanActionEReal erratum2OrigMDP v s n =
      ((match s with
        | false => (1 / 2 : ℝ) * v false
        | true => (7 / 4 - erratum2Prob n) +
            (1 / 2) * ((1 - erratum2Prob n) * v false + erratum2Prob n * v true) : ℝ) :
        EReal) := by
  have hint := erratum2_integrable_bool v (erratum2OrigMDP.kernel (s, n))
  rw [bellmanActionEReal_def, extIntegral_eq_coe_integral hint, erratum2OrigMDP_γ,
    ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  cases s
  · rw [(erratum2_integral_bool v n).1, erratum2OrigMDP_cost]
    change 0 + 1 / 2 * v false = _; ring
  · rw [(erratum2_integral_bool v n).2]; rfl

private noncomputable def erratum2OptFun : WeightedSupFun Bool (fun _ ↦ 1) :=
  weightedSupFunOf (fun b ↦ if b then (3 / 2 : ℝ) else 0) (C := 3 / 2) (by norm_num) fun s ↦ by
    cases s <;> norm_num

@[simp]
private lemma erratum2OptFun_false : erratum2OptFun false = 0 := by
  rw [erratum2OptFun, weightedSupFunOf_apply]; rfl

@[simp]
private lemma erratum2OptFun_true : erratum2OptFun true = 3 / 2 := by
  rw [erratum2OptFun, weightedSupFunOf_apply]; rfl

private lemma erratum2_bellmanOptOpEReal_optFun (s : Bool) :
    bellmanOptOpEReal erratum2OrigMDP erratum2OptFun s = (erratum2OptFun s : EReal) := by
  rw [bellmanOptOpEReal_def]
  cases s
  · simp [erratum2_bellmanAction]
  · refine le_antisymm ?_ ?_
    · refine (iInf_le _ 0).trans_eq ?_
      rw [erratum2_bellmanAction, EReal.coe_eq_coe_iff]
      simp [erratum2Prob]
      norm_num
    · refine le_iInf fun n ↦ ?_
      rw [erratum2_bellmanAction]
      simp only [erratum2OptFun_false, erratum2OptFun_true, mul_zero, zero_add,
        EReal.coe_le_coe_iff]
      linarith [erratum2Prob_le_one n]

private lemma erratum2_bellmanOpReal_policy_sub_optFun_le (π : Kernel Bool ℕ) [IsMarkovKernel π]
    (Vpi : WeightedSupFun Bool (fun _ ↦ 1))
    (hfix : ∀ s, bellmanOpReal erratum2OrigMDP π Vpi s = Vpi s) (s : Bool) :
    erratum2OptFun s ≤ Vpi s := by
  set m : ℝ := max (erratum2OptFun false - Vpi false) (erratum2OptFun true - Vpi true)
  have hm_pt : ∀ s', erratum2OptFun s' - Vpi s' ≤ m := fun s' ↦ by
    cases s'
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hstep : ∀ s', erratum2OptFun s' - Vpi s' ≤ 1 / 2 * m := fun s' ↦ by
    have : IsMarkovKernel (policyNextKernel erratum2OrigMDP π) :=
      isMarkovKernel_policyNextKernel erratum2OrigMDP π
    have hint_Vpi := erratum2_integrable_bool Vpi (policyNextKernel erratum2OrigMDP π s')
    have hint_opt :=
      erratum2_integrable_bool erratum2OptFun (policyNextKernel erratum2OrigMDP π s')
    have hbell_opt : (erratum2OptFun s' : EReal) ≤
        (bellmanOpReal erratum2OrigMDP π erratum2OptFun s' : EReal) := by
      rw [← erratum2_bellmanOptOpEReal_optFun s']
      exact bellmanOptOpEReal_le_bellmanOpEReal erratum2OrigMDP π
        (measurable_of_countable _) (b := 0) (fun b ↦ by cases b <;> norm_num)
        (erratum2_integrable_cost π s') hint_opt
    rw [EReal.coe_le_coe_iff] at hbell_opt
    have hdiff : bellmanOpReal erratum2OrigMDP π erratum2OptFun s' -
        bellmanOpReal erratum2OrigMDP π Vpi s' =
        (1 / 2 : ℝ) *
          ∫ b, (erratum2OptFun b - Vpi b) ∂(policyNextKernel erratum2OrigMDP π s') := by
      rw [bellmanOpReal_def, bellmanOpReal_def, erratum2OrigMDP_γ,
        integral_sub hint_opt hint_Vpi]
      ring
    have hint_mono :
        ∫ b, (erratum2OptFun b - Vpi b) ∂(policyNextKernel erratum2OrigMDP π s') ≤ m := by
      calc ∫ b, (erratum2OptFun b - Vpi b) ∂(policyNextKernel erratum2OrigMDP π s')
          ≤ ∫ _, m ∂(policyNextKernel erratum2OrigMDP π s') :=
            integral_mono (hint_opt.sub hint_Vpi) (integrable_const _) hm_pt
        _ = m := by rw [integral_const, probReal_univ, one_smul]
    linarith [hfix s']
  have hm_le : m ≤ 1 / 2 * m := by
    rcases le_max_iff.mp (le_rfl (a := m)) with hm0 | hm0
    · exact hm0.trans (hstep false)
    · exact hm0.trans (hstep true)
  have hm_nonpos : m ≤ 0 := by linarith
  linarith [hm_pt s]

private lemma erratum2_openLoop0_bellman_fix (s : Bool) :
    bellmanOpReal erratum2OrigMDP (openLoopPolicy 0) erratum2OptFun s = erratum2OptFun s := by
  rw [bellmanOpReal_def, policyCost_openLoopPolicy, policyNextKernel_openLoopPolicy,
    erratum2OrigMDP_γ, erratum2OrigMDP_cost]
  cases s
  · rw [(erratum2_integral_bool erratum2OptFun 0).1]
    simp [erratum2Cost]
  · rw [(erratum2_integral_bool erratum2OptFun 0).2]
    simp [erratum2Cost, erratum2Prob]
    norm_num

/-- `erratum2OrigMDP` is DP-solvable with respect to `w ≡ 1`. -/
theorem isDPSolvable_erratum2OrigMDP :
    IsDPSolvable erratum2OrigMDP (fun _ ↦ 1) := by
  have hw : ∀ s : Bool, (1 : ℝ) ≤ 1 := fun _ ↦ le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v _ s
    rw [bellmanOptOpEReal_def]
    have hle : (⨅ a, bellmanActionEReal erratum2OrigMDP v s a) ≤
        bellmanActionEReal erratum2OrigMDP v s 0 := iInf_le _ 0
    rw [erratum2_bellmanAction] at hle
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  · intro v hv
    obtain ⟨_, hv_lb⟩ := mem_valueSet_iff.mp hv
    rw [erratum2OrigMDP_cMinDiv] at hv_lb
    obtain ⟨C, hC, hCv⟩ := v.bdd
    have hCv' : ∀ s' : Bool, |v s'| ≤ C := fun s' ↦ by simpa using hCv s'
    have htop : ∀ s, bellmanOptOpEReal erratum2OrigMDP v s ≠ ⊤ := fun s ↦ by
      rw [bellmanOptOpEReal_def]
      have hle : (⨅ a, bellmanActionEReal erratum2OrigMDP v s a) ≤
          bellmanActionEReal erratum2OrigMDP v s 0 := iInf_le _ 0
      rw [erratum2_bellmanAction] at hle
      exact (hle.trans_lt (EReal.coe_lt_top _)).ne
    have hlb : ∀ s, 0 ≤ bellmanOptOpReal erratum2OrigMDP v s := fun s ↦ by
      have hle := coe_le_bellmanOptOpEReal erratum2OrigMDP hv_lb s
      rw [← coe_bellmanOptOpReal_eq_of_ne_top erratum2OrigMDP hv_lb (htop s),
        erratum2OrigMDP_cMin, erratum2OrigMDP_γ, EReal.coe_le_coe_iff] at hle
      linarith
    have hub : ∀ s, bellmanOptOpReal erratum2OrigMDP v s ≤ 7 / 4 + C := fun s ↦ by
      have hle : bellmanOptOpEReal erratum2OrigMDP v s ≤
          bellmanActionEReal erratum2OrigMDP v s 0 := by
        rw [bellmanOptOpEReal_def]; exact iInf_le _ 0
      rw [← coe_bellmanOptOpReal_eq_of_ne_top erratum2OrigMDP hv_lb (htop s),
        erratum2_bellmanAction, EReal.coe_le_coe_iff] at hle
      rcases abs_le.mp (hCv' false) with ⟨_, h1r⟩
      rcases abs_le.mp (hCv' true) with ⟨_, h2r⟩
      cases s
      · linarith
      · simp only [erratum2Prob, Nat.cast_zero, zero_add, div_one, sub_self,
          zero_mul, one_mul] at hle
        linarith
    refine ⟨weightedSupFunOf (bellmanOptOpReal erratum2OrigMDP v) (C := 7 / 4 + C)
        (by linarith) fun s ↦ by
          rw [abs_of_nonneg (hlb s), mul_one]; exact hub s,
      mem_valueSet_iff.mpr ⟨measurable_of_countable _, fun s ↦ by
        rw [erratum2OrigMDP_cMinDiv, weightedSupFunOf_apply]; exact hlb s⟩,
      fun s ↦ weightedSupFunOf_apply _ _ _ s⟩
  · refine ⟨erratum2OptFun, mem_valueSet_iff.mpr ⟨measurable_of_countable _, fun s ↦ by
        rw [erratum2OrigMDP_cMinDiv]; cases s <;> norm_num⟩,
      ?_, ?_, erratum2_bellmanOptOpEReal_optFun⟩
    · intro π _ s
      have hst := erratum2_isPolicyStable π
      rw [valueFn_eq_coe_policyValueFun erratum2OrigMDP hw hst s, EReal.coe_le_coe_iff]
      exact erratum2_bellmanOpReal_policy_sub_optFun_le π (policyValueFun erratum2OrigMDP hw hst)
        (bellmanOpReal_policyValueFun erratum2OrigMDP hw hst) s
    · refine ⟨openLoopPolicy 0, inferInstance, fun s ↦ ?_⟩
      have hst0 := erratum2_isPolicyStable (openLoopPolicy 0)
      have heq : policyValueFun erratum2OrigMDP hw hst0 = erratum2OptFun :=
        (eq_policyValueFun_of_bellmanOpReal erratum2OrigMDP hw hst0 (measurable_of_countable _)
          erratum2_openLoop0_bellman_fix).symm
      rw [valueFn_eq_coe_policyValueFun erratum2OrigMDP hw hst0 s, heq]

/-- `AssmDPSolvable` holds for `erratum2OrigMDP` and `erratum2HatMDP` with `w ≡ 1`. -/
theorem erratum2_assmDPSolvable :
    AssmDPSolvable erratum2OrigMDP erratum2HatMDP (fun _ ↦ 1) :=
  ⟨rfl, isDPSolvable_erratum2OrigMDP, isDPSolvable_erratum2OrigMDP⟩

private lemma erratum2_origOptVal_eq :
    erratum2_assmDPSolvable.origOptVal = erratum2OptFun := by
  symm
  rw [AssmDPSolvable.origOptVal_def]
  refine eq_optValueFun isDPSolvable_erratum2OrigMDP ?_ ?_
  · intro π _ s
    have hw : ∀ s : Bool, (1 : ℝ) ≤ 1 := fun _ ↦ le_rfl
    have hst := erratum2_isPolicyStable π
    rw [valueFn_eq_coe_policyValueFun erratum2OrigMDP hw hst s, EReal.coe_le_coe_iff]
    exact erratum2_bellmanOpReal_policy_sub_optFun_le π (policyValueFun erratum2OrigMDP hw hst)
      (bellmanOpReal_policyValueFun erratum2OrigMDP hw hst) s
  · refine ⟨openLoopPolicy 0, inferInstance, fun s ↦ ?_⟩
    have hw : ∀ s : Bool, (1 : ℝ) ≤ 1 := fun _ ↦ le_rfl
    have hst0 := erratum2_isPolicyStable (openLoopPolicy 0)
    have heq : policyValueFun erratum2OrigMDP hw hst0 = erratum2OptFun :=
      (eq_policyValueFun_of_bellmanOpReal erratum2OrigMDP hw hst0 (measurable_of_countable _)
        erratum2_openLoop0_bellman_fix).symm
    rw [valueFn_eq_coe_policyValueFun erratum2OrigMDP hw hst0 s, heq]

private lemma erratum2_hatOptVal_eq :
    erratum2_assmDPSolvable.hatOptVal = erratum2OptFun := by
  have heq : erratum2_assmDPSolvable.hatOptVal = erratum2_assmDPSolvable.origOptVal := by
    rw [AssmDPSolvable.hatOptVal_def, AssmDPSolvable.origOptVal_def]; rfl
  rw [heq, erratum2_origOptVal_eq]

private lemma erratum2_openLoop0_mem_greedy :
    openLoopPolicy (0 : ℕ) ∈ greedySet erratum2OrigMDP erratum2OptFun := by
  rw [mem_greedySet_iff]
  have : IsMarkovKernel (policyNextKernel erratum2OrigMDP (openLoopPolicy 0)) :=
    isMarkovKernel_policyNextKernel erratum2OrigMDP (openLoopPolicy 0)
  refine ⟨inferInstance, fun s ↦ ?_⟩
  rw [erratum2_bellmanOptOpEReal_optFun s,
    bellmanOpEReal_eq_coe_real erratum2OrigMDP (openLoopPolicy 0)
      (erratum2_integrable_cost (openLoopPolicy 0) s)
      (erratum2_integrable_bool erratum2OptFun _),
    erratum2_openLoop0_bellman_fix s]

/-- `AssmStability` holds for `erratum2OrigMDP` and `erratum2HatMDP` with `(κ, w) = (1, 1)`. -/
theorem erratum2_assmStability :
    AssmStability erratum2OrigMDP erratum2HatMDP 1 (fun _ ↦ 1) erratum2_assmDPSolvable := by
  refine ⟨?_, ?_⟩
  · refine ⟨openLoopPolicy 0, ?_, mem_policyStableSet_iff.mpr
        ⟨inferInstance, erratum2_isPolicyStable (openLoopPolicy 0)⟩⟩
    rw [erratum2_origOptVal_eq]
    exact erratum2_openLoop0_mem_greedy
  · refine ⟨openLoopPolicy 0, ⟨?_, mem_policyStableSet_iff.mpr
        ⟨inferInstance, erratum2_isPolicyStable (openLoopPolicy 0)⟩⟩,
      mem_policyStableSet_iff.mpr ⟨inferInstance, erratum2_isPolicyStable (openLoopPolicy 0)⟩⟩
    change openLoopPolicy 0 ∈ greedySet erratum2OrigMDP erratum2_assmDPSolvable.hatOptVal
    rw [erratum2_hatOptVal_eq]
    exact erratum2_openLoop0_mem_greedy

/-- `AssmOpenloop` holds for `erratum2OrigMDP` and `erratum2HatMDP` with `(κ, w) = (1, 1)`. -/
theorem erratum2_assmOpenloop :
    AssmOpenloop erratum2OrigMDP erratum2HatMDP 1 (fun _ ↦ 1) erratum2_assmDPSolvable := by
  refine ⟨zero_lt_one, by norm_num, fun a ↦ erratum2_isPolicyStable (openLoopPolicy a),
    fun a ↦ erratum2_isPolicyStable (openLoopPolicy a), ?_, ?_⟩
  · refine ⟨openLoopPolicy 0, ?_⟩
    rw [erratum2_hatOptVal_eq]
    exact erratum2_openLoop0_mem_greedy
  · refine ⟨openLoopPolicy 0, ?_⟩
    change openLoopPolicy 0 ∈ greedySet erratum2OrigMDP erratum2_assmDPSolvable.origOptVal
    rw [erratum2_origOptVal_eq]
    exact erratum2_openLoop0_mem_greedy

private lemma strict_lt_integral_nat {f : ℕ → ℝ} {r B : ℝ}
    (hf_gt : ∀ n : ℕ, r < f n) (hf_le : ∀ n : ℕ, |f n| ≤ B)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    r < ∫ n, f n ∂μ := by
  have hex : ∃ n₀ : ℕ, μ {n₀} ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 : μ Set.univ = 0 := by
      have hu : (Set.univ : Set ℕ) = ⋃ n : ℕ, {n} := by ext n; simp
      rw [hu, measure_iUnion_null_iff]
      exact hno
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨n₀, hn₀⟩ := hex
  have hn₀_pos : 0 < (μ {n₀}).toReal :=
    ENNReal.toReal_pos hn₀ (measure_ne_top μ {n₀})
  have hf_int : Integrable f μ :=
    (integrable_const B).mono' (measurable_of_countable f).aestronglyMeasurable
      (ae_of_all _ fun n ↦ by simpa only [Real.norm_eq_abs] using hf_le n)
  let δ : ℕ → ℝ := ({n₀} : Set ℕ).indicator fun _ ↦ f n₀ - r
  have hδ_int : Integrable δ μ :=
    (integrableOn_const (hs := (measure_lt_top μ {n₀}).ne)).integrable_indicator
      (measurableSet_singleton n₀)
  have hle_pt : ∀ n : ℕ, r + δ n ≤ f n := fun n ↦ by
    dsimp [δ]
    by_cases hn : n = n₀
    · subst hn; simp
    · simp [hn, (hf_gt n).le]
  have hint_mono : ∫ n, (r + δ n) ∂μ ≤ ∫ n, f n ∂μ :=
    integral_mono ((integrable_const r).add hδ_int) hf_int hle_pt
  have hlhs : ∫ n, (r + δ n) ∂μ = r + (μ {n₀}).toReal * (f n₀ - r) := by
    rw [integral_add (integrable_const r) hδ_int, integral_const, probReal_univ, one_smul]
    congr 1
    dsimp [δ]
    rw [integral_indicator (measurableSet_singleton n₀), setIntegral_const, smul_eq_mul]
    simp [Measure.real_def]
  rw [hlhs] at hint_mono
  have hgap : 0 < (μ {n₀}).toReal * (f n₀ - r) := mul_pos hn₀_pos (sub_pos.mpr (hf_gt n₀))
  linarith

private lemma bellmanOptOpEReal_eq_of_strict_tendsto {M : MDP Bool ℕ} {v : Bool → ℝ}
    {r c : ℝ} (hc : 0 < c)
    (hact : ∀ n : ℕ, bellmanActionEReal M v true n = ((r + c * erratum2Prob n : ℝ) : EReal)) :
    bellmanOptOpEReal M v true = (r : EReal) := by
  rw [bellmanOptOpEReal_def]
  refine le_antisymm ?_ (le_iInf fun n ↦ ?_)
  · by_contra hnot
    have hgt : (r : EReal) < ⨅ n : ℕ, bellmanActionEReal M v true n := lt_of_not_ge hnot
    cases hval : ⨅ n : ℕ, bellmanActionEReal M v true n with
    | bot =>
      rw [hval] at hgt
      exact not_lt_of_gt hgt (EReal.bot_lt_coe r)
    | top =>
      have h0 : ⨅ n : ℕ, bellmanActionEReal M v true n ≤ bellmanActionEReal M v true 0 :=
        iInf_le _ 0
      rw [hval, hact 0] at h0
      exact not_le_of_gt (EReal.coe_lt_top _) h0
    | coe y =>
      rw [hval, EReal.coe_lt_coe_iff] at hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (c / (y - r))
      have hyr : 0 < y - r := sub_pos.mpr hgt
      have hprob : c * erratum2Prob n < y - r := by
        rw [erratum2Prob]
        have hn1 : c / (y - r) < (n : ℝ) + 1 := hn.trans (by linarith)
        have hmul := (div_lt_iff₀ hyr).mp hn1
        calc c * (1 / ((n : ℝ) + 1)) = c / ((n : ℝ) + 1) := by ring
          _ < y - r := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
              (by linarith [mul_comm (y - r) ((n : ℝ) + 1)])
      have hle : ((y : ℝ) : EReal) ≤ bellmanActionEReal M v true n := by
        rw [← hval]; exact iInf_le _ n
      rw [hact n, EReal.coe_le_coe_iff] at hle
      linarith
  · rw [hact n, EReal.coe_le_coe_iff]
    linarith [mul_pos hc (erratum2Prob_pos n)]

private lemma greedySet_empty_erratum2_aux (M : MDP Bool ℕ)
    {v : Bool → ℝ} {r c B : ℝ} (hc : 0 < c)
    (hact : ∀ n : ℕ, M.cost (true, n) + M.γ * ∫ s', v s' ∂(M.kernel (true, n)) =
      r + c * erratum2Prob n)
    (hcost_bd : ∀ a : ℕ, |M.cost (true, a)| ≤ B) :
    greedySet M v = ∅ := by
  ext π
  simp only [mem_empty_iff_false, iff_false, mem_greedySet_iff, not_and, not_forall]
  intro hmk
  refine ⟨true, ?_⟩
  have hbell_opt : bellmanOptOpEReal M v true = (r : EReal) := by
    refine bellmanOptOpEReal_eq_of_strict_tendsto hc fun n ↦ ?_
    rw [bellmanActionEReal_def, extIntegral_eq_coe_integral
        (erratum2_integrable_bool v (M.kernel (true, n))), ← EReal.coe_mul, ← EReal.coe_add, hact n]
  have hcost_int : Integrable (fun a ↦ M.cost (true, a)) (π true) :=
    (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by simpa only [Real.norm_eq_abs] using hcost_bd a)
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  have hv_int : Integrable v (policyNextKernel M π true) :=
    erratum2_integrable_bool v (policyNextKernel M π true)
  rw [bellmanOpEReal_eq_coe_real M π hcost_int hv_int, hbell_opt, EReal.coe_eq_coe_iff]
  have hkern_int : ∫ s', v s' ∂(policyNextKernel M π true) =
      ∫ a, ∫ s', v s' ∂(M.kernel (true, a)) ∂(π true) := by
    have hm_p : Measurable fun p : Bool × ℕ ↦ ∫ s', v s' ∂(M.kernel p) :=
      measurable_of_countable _
    have hprod : (Kernel.id ×ₖ π) true = (π true).map (Prod.mk true) := by
      rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    calc ∫ s', v s' ∂(policyNextKernel M π true)
        = ∫ p : Bool × ℕ, (∫ s', v s' ∂(M.kernel p)) ∂((Kernel.id ×ₖ π) true) := by
          rw [policyNextKernel_def]
          exact ProbabilityTheory.Kernel.integral_comp
            (by simpa only [policyNextKernel_def] using hv_int)
      _ = ∫ p : Bool × ℕ, (∫ s', v s' ∂(M.kernel p)) ∂((π true).map (Prod.mk true)) := by
          rw [hprod]
      _ = ∫ a, ∫ s', v s' ∂(M.kernel (true, a)) ∂(π true) :=
          integral_map measurable_prodMk_left.aemeasurable hm_p.aestronglyMeasurable
  let Bv : ℝ := max |v false| |v true|
  have hint_v_act : Integrable (fun a ↦ ∫ s', v s' ∂(M.kernel (true, a))) (π true) :=
    (integrable_const Bv).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs]
        calc |∫ s', v s' ∂(M.kernel (true, a))|
            ≤ ∫ s', |v s'| ∂(M.kernel (true, a)) := abs_integral_le_integral_abs
          _ ≤ ∫ _, Bv ∂(M.kernel (true, a)) :=
              integral_mono (erratum2_integrable_bool _ _).abs (integrable_const Bv)
                (bool_abs_le_max v)
          _ = Bv := by
              have : IsMarkovKernel M.kernel := M.isMarkovKernel_kernel
              rw [integral_const, probReal_univ, one_smul])
  have hreal_eq : bellmanOpReal M π v true =
      ∫ a, (r + c * erratum2Prob a) ∂(π true) := by
    rw [bellmanOpReal_def, policyCost_def, hkern_int,
      ← integral_const_mul M.γ (fun a ↦ ∫ s', v s' ∂(M.kernel (true, a))),
      ← integral_add hcost_int (hint_v_act.const_mul M.γ)]
    exact integral_congr_ae (ae_of_all _ hact)
  rw [hreal_eq]
  refine ne_of_gt (strict_lt_integral_nat (B := |r| + c) (fun n ↦ by
      linarith [mul_pos hc (erratum2Prob_pos n)]) (fun n ↦ ?_) (π true))
  calc |r + c * erratum2Prob n| ≤ |r| + |c * erratum2Prob n| := abs_add_le _ _
    _ = |r| + c * erratum2Prob n := by
        rw [abs_mul, abs_of_pos hc, abs_of_pos (erratum2Prob_pos n)]
    _ ≤ |r| + c * 1 := by linarith [mul_le_mul_of_nonneg_left (erratum2Prob_le_one n) hc.le]
    _ = |r| + c := by ring

/-- Concrete refutation of `AssmN1Alt` at `(α₁, α₂) = (1 / 2, 0)` despite `AssmOpenloop` holding.
-/
theorem not_assmN1Alt_erratum2 :
    ¬ AssmN1Alt erratum2OrigMDP erratum2HatMDP (1 / 2) 0 1 (by norm_num) (fun _ ↦ 1)
      erratum2_assmDPSolvable := by
  rw [assmN1Alt_iff]
  have hgr : greedySet (affineMDP erratum2OrigMDP (1 / 2) 0 (by norm_num))
      erratum2_assmDPSolvable.hatOptVal = ∅ := by
    rw [erratum2_hatOptVal_eq]
    refine greedySet_empty_erratum2_aux (affineMDP erratum2OrigMDP (1 / 2) 0 (by norm_num))
      (r := 7 / 8) (c := 1 / 4) (B := 7 / 8) (by norm_num) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [affineMDP_cost, affineMDP_γ, affineMDP_kernel, (erratum2_integral_bool _ n).2]
      simp only [erratum2OrigMDP_γ, erratum2OrigMDP_cost, erratum2Cost, erratum2OptFun_false,
        erratum2OptFun_true]
      ring
    · rw [affineMDP_cost, erratum2OrigMDP_cost]
      rw [add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (erratum2Cost_nonneg (true, n))]
      linarith [erratum2Cost_le (true, n)]
  rw [hgr, empty_inter]
  exact Set.not_nonempty_empty

/-- Universal refutation of `main.tex:585-586, 691`: `AssmOpenloop` does NOT imply `AssmN1Alt`. -/
theorem not_assmOpenloop_implies_assmN1Alt :
    ¬ (∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A]
        (M Mhat : MDP S A) (α₁ α₂ κ : ℝ) (hα₁ : 0 < α₁) (w : S → ℝ)
        (_ : ∀ s, 1 ≤ w s) (_ : Measurable w) (hDP : AssmDPSolvable M Mhat w),
        AssmStability M Mhat κ w hDP → AssmOpenloop M Mhat κ w hDP →
          AssmN1Alt M Mhat α₁ α₂ κ hα₁ w hDP) := by
  intro h
  let _ := erratum2_assmDPSolvable.origDP
  exact not_assmN1Alt_erratum2 (h Bool ℕ erratum2OrigMDP erratum2HatMDP (1 / 2) 0 1
    (by norm_num) (fun _ ↦ 1) (fun _ ↦ le_rfl) measurable_const erratum2_assmDPSolvable
    erratum2_assmStability erratum2_assmOpenloop)

/-- Concrete refutation of `AssmN2Alt` at `(α₁, α₂) = (2, 0)` despite `AssmOpenloop` holding. -/
theorem not_assmN2Alt_erratum2 :
    ¬ AssmN2Alt erratum2OrigMDP erratum2HatMDP 2 0 1 (fun _ ↦ 1) erratum2_assmDPSolvable := by
  rw [assmN2Alt_iff]
  have hgr : greedySet erratum2HatMDP
      (fun s ↦ 2 * erratum2_assmDPSolvable.origOptVal s + 0 / (1 - erratum2OrigMDP.γ)) = ∅ := by
    rw [erratum2_origOptVal_eq]
    refine greedySet_empty_erratum2_aux erratum2HatMDP (r := 7 / 4) (c := 1 / 2) (B := 7 / 4)
      (by norm_num) (fun n ↦ ?_) (fun n ↦ ?_)
    · change erratum2OrigMDP.cost (true, n) + erratum2OrigMDP.γ *
          ∫ s', (2 * erratum2OptFun s' + 0 / (1 - erratum2OrigMDP.γ))
            ∂(erratum2OrigMDP.kernel (true, n)) = _
      rw [(erratum2_integral_bool _ n).2, erratum2OrigMDP_cost, erratum2OrigMDP_γ]
      simp only [erratum2Cost, erratum2OptFun_false, erratum2OptFun_true]
      ring
    · change |erratum2OrigMDP.cost (true, n)| ≤ 7 / 4
      rw [erratum2OrigMDP_cost, abs_of_nonneg (erratum2Cost_nonneg (true, n))]
      exact erratum2Cost_le (true, n)
  rw [hgr, empty_inter]
  exact Set.not_nonempty_empty

/-- Universal refutation of `main.tex:585-586, 691`: `AssmOpenloop` does NOT imply `AssmN2Alt`. -/
theorem not_assmOpenloop_implies_assmN2Alt :
    ¬ (∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A]
        (M Mhat : MDP S A) (α₁ α₂ κ : ℝ) (_ : 0 < α₁) (w : S → ℝ)
        (_ : ∀ s, 1 ≤ w s) (_ : Measurable w) (hDP : AssmDPSolvable M Mhat w),
        AssmStability M Mhat κ w hDP → AssmOpenloop M Mhat κ w hDP →
          AssmN2Alt M Mhat α₁ α₂ κ w hDP) := by
  intro h
  let _ := erratum2_assmDPSolvable.origDP
  exact not_assmN2Alt_erratum2 (h Bool ℕ erratum2OrigMDP erratum2HatMDP 2 0 1
    (by norm_num) (fun _ ↦ 1) (fun _ ↦ le_rfl) measurable_const erratum2_assmDPSolvable
    erratum2_assmStability erratum2_assmOpenloop)

end Erratum2Counterexample

end Papers.arxiv_2402_08813

end
