module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyan Zhai, Qianli Hu, and Jiangning Chen,
"Hybrid Reinforcement Learning Framework for Mixed-Variable Problems", arXiv:2405.20500 (v1),
https://arxiv.org/abs/2405.20500. Original paper copyright (c) 2024 Haoyan Zhai, Qianli Hu, and
Jiangning Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman

import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mixed-Variable Bilevel Decomposition and Softmax Gradient Bandit Theory

This module formalizes the mixed-variable optimization formulation and the discrete Reinforcement
Learning component (Softmax policy and Gradient Bandit preference-update dynamics with an inclusive
running-average reward baseline) of Haoyan Zhai, Qianli Hu, and Jiangning Chen, *Hybrid
Reinforcement Learning Framework for Mixed-Variable Problems* (`arXiv:2405.20500v1`, Sections 3.1
and 3.2.1, Algorithm 1):

1. **Mixed-variable optimization and bilevel fiber decomposition**: global maximization predicate
   `IsMixedGlobalMaxOn` over $s_A \times s_X$, continuous-fiber supremum `fiberSup`, exact bilevel
   supremum decomposition, pointwise and `fiberSup` characterizations of mixed global maximizers,
   and existence on finite-compact product domains.
2. **Softmax bandit policy and preference ordering**: action-selection probabilities `softmaxProb`
   and policy `softmaxPolicy`, strict bounds on `(0, 1)`, uniform initialization at $H = 0$, shift
   invariance, preference-probability order equivalences, and non-existence of PMF solutions to the
   literal product reading of the Section 3.2.1 Softmax equation.
3. **Gradient Bandit preference updates and stochastic gradient ascent**: inclusive running reward
   average `runningRewardAvg` and pre-step scaling, one-step update `gradientBanditUpdate` and
   trajectory `gradientBanditTrajectory`, exact conservation of $\sum_a H_t(a)$, strict probability
   reinforcement and relative odds monotonicity (with a `Fin 3` unchosen-action non-monotonicity
   witness), and the Sutton–Barto stochastic policy gradient identity for arbitrary and inclusive
   running-average baselines.
4. **Non-degenerate three-action witness**: simultaneous verification on `Fin 3` at
   $H = (0, 1, -1)$, $q = (1, 4, 2)$, and $\alpha = 1 / 2$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_20500.Optimization`:

- `IsMixedGlobalMaxOn`, `isMixedGlobalMaxOn_def`, `isMixedGlobalMaxOn_iff`, `fiberSup`,
  `fiberSup_def`, `le_fiberSup`, `fiberSup_le`, `fiberSup_eq_of_isMaxOn`,
  `sSup_uncurry_prod_eq_sSup_fiberSup`, `isMixedGlobalMaxOn_iff_fiber`,
  `isMixedGlobalMaxOn_iff_fiberSup`, `exists_isMixedGlobalMaxOn_of_finite_isCompact`.
- `softmaxProb`, `softmaxPolicy`, `softmaxProb_def`, `softmaxPolicy_def`,
  `toReal_softmaxPolicy_apply`, `softmaxProb_eq_gibbsWeight_one`, `softmaxProb_pos`,
  `softmaxProb_lt_one`, `sum_softmaxProb`, `softmaxProb_zero_apply`, `softmaxProb_add_const`,
  `softmaxPolicy_add_const`, `softmaxProb_le_softmaxProb_iff`, `softmaxProb_lt_softmaxProb_iff`,
  `not_exists_pmf_mul_softmaxProb_eq_self`, `not_exists_pmf_mul_softmaxProb_eq_self_fin2`.
- `runningRewardAvg`, `runningRewardAvg_def`, `runningRewardAvg_zero`,
  `sub_runningRewardAvg_zero`, `mul_runningRewardAvg_succ`, `runningRewardAvg_succ`,
  `sub_runningRewardAvg_succ`, `gradientBanditUpdate`, `gradientBanditUpdate_def`,
  `gradientBanditUpdate_self`, `gradientBanditUpdate_of_ne`,
  `gradientBanditUpdate_eq_add_indicator`, `sum_gradientBanditUpdate`,
  `gradientBanditTrajectory`, `gradientBanditTrajectory_zero`, `gradientBanditTrajectory_succ`,
  `gradientBanditTrajectory_one_eq_zero`, `sum_gradientBanditTrajectory_eq_zero`.
- `softmaxProb_lt_gradientBanditUpdate_self_iff`,
  `softmaxProb_gradientBanditUpdate_self_lt_iff`,
  `div_softmaxProb_gradientBanditUpdate_lt_of_ne`,
  `softmaxProb_gradientBanditUpdate_lt_of_ne`, `softmaxProb_lt_gradientBanditUpdate_of_ne`,
  `softmaxProb_gradientBanditUpdate_lt_of_ne_of_card_le_two`,
  `softmaxProb_gradientBanditUpdate_const_lt_of_ne`,
  `exists_softmaxProb_lt_gradientBanditUpdate_of_ne_fin3`.
- `expectedBanditReward`, `expectedBanditReward_def`,
  `hasDerivAt_expectedBanditReward_update`, `expected_gradientBanditUpdate_sub_eq_policyGrad`,
  `expected_gradientBanditUpdate_sub_eq_mul_deriv`,
  `expected_gradientBanditUpdate_inclusiveAvg_eq`, `gradientBandit_fin3_nondegenerate_witness`.

## Source correspondence

- Section 3.1 (*Problem Definition*) and Section 3.2.2 (inner subproblem
  $\max_{x \in \mathcal{X}} f(A_t, x)$): `IsMixedGlobalMaxOn`, `fiberSup`,
  `sSup_uncurry_prod_eq_sSup_fiberSup`, `isMixedGlobalMaxOn_iff_fiber`,
  `isMixedGlobalMaxOn_iff_fiberSup`, `exists_isMixedGlobalMaxOn_of_finite_isCompact`.
- Section 3.2.1 (Softmax policy equation) and Algorithm 1 (*Hybrid RL Optimizer*, initialization
  $H_0(a) = 0$): `softmaxProb`, `softmaxPolicy`, `softmaxProb_zero_apply`,
  `softmaxProb_add_const`, `softmaxPolicy_add_const`, `softmaxProb_le_softmaxProb_iff`,
  `softmaxProb_lt_softmaxProb_iff`, `not_exists_pmf_mul_softmaxProb_eq_self`,
  `not_exists_pmf_mul_softmaxProb_eq_self_fin2` (see `README.md#formalization-notes`).
- Section 3.2.1 (Gradient Bandit preference updates) and Algorithm 1: `runningRewardAvg`,
  `sub_runningRewardAvg_succ`, `gradientBanditUpdate`, `sum_gradientBanditUpdate`,
  `gradientBanditTrajectory`, `sum_gradientBanditTrajectory_eq_zero`,
  `softmaxProb_lt_gradientBanditUpdate_self_iff`, `softmaxProb_gradientBanditUpdate_lt_of_ne`,
  `hasDerivAt_expectedBanditReward_update`, `expected_gradientBanditUpdate_sub_eq_policyGrad`,
  `expected_gradientBanditUpdate_inclusiveAvg_eq`, `gradientBandit_fin3_nondegenerate_witness`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_20500.Optimization

/-! ### 1. Mixed-Variable Optimization Problem and Bilevel Fiber Decomposition -/

section MixedVariable

variable {A X : Type*}

/-- `IsMixedGlobalMaxOn f sA sX p` states that `p ∈ sA ×ˢ sX` globally maximizes
`Function.uncurry f` over `sA ×ˢ sX`. -/
def IsMixedGlobalMaxOn (f : A → X → ℝ) (sA : Set A) (sX : Set X) (p : A × X) : Prop :=
  p ∈ sA ×ˢ sX ∧ IsMaxOn (Function.uncurry f) (sA ×ˢ sX) p

/-- Definitional expansion of `IsMixedGlobalMaxOn`. -/
lemma isMixedGlobalMaxOn_def (f : A → X → ℝ) (sA : Set A) (sX : Set X) (p : A × X) :
    IsMixedGlobalMaxOn f sA sX p =
      (p ∈ sA ×ˢ sX ∧ IsMaxOn (Function.uncurry f) (sA ×ˢ sX) p) := (rfl)

/-- Unfolding equivalence characterizing `IsMixedGlobalMaxOn`. -/
@[simp, grind =]
lemma isMixedGlobalMaxOn_iff {f : A → X → ℝ} {sA : Set A} {sX : Set X} {p : A × X} :
    IsMixedGlobalMaxOn f sA sX p ↔
      p ∈ sA ×ˢ sX ∧ IsMaxOn (Function.uncurry f) (sA ×ˢ sX) p := Iff.rfl

/-- Continuous-fiber supremum $\sup_{x \in s_X} f(a, x)$ of `f : A → X → ℝ` at `a : A` over
`sX : Set X`, guarded in order bounds via `sX.Nonempty` and `BddAbove (f a '' sX)`. -/
def fiberSup (f : A → X → ℝ) (sX : Set X) (a : A) : ℝ := sSup (f a '' sX)

/-- Definitional expansion of `fiberSup`. -/
lemma fiberSup_def (f : A → X → ℝ) (sX : Set X) (a : A) :
    fiberSup f sX a = sSup (f a '' sX) := (rfl)

/-- When `f a '' sX` is bounded above, `f a x ≤ fiberSup f sX a` for every `x ∈ sX`. -/
theorem le_fiberSup {f : A → X → ℝ} {sX : Set X} {a : A} {x : X}
    (hbdd : BddAbove (f a '' sX)) (hx : x ∈ sX) : f a x ≤ fiberSup f sX a :=
  le_csSup hbdd (Set.mem_image_of_mem (f a) hx)

/-- On a nonempty domain `sX`, `fiberSup f sX a ≤ c` whenever `f a x ≤ c` for all `x ∈ sX`. -/
theorem fiberSup_le {f : A → X → ℝ} {sX : Set X} {a : A} {c : ℝ}
    (hsX : sX.Nonempty) (hc : ∀ x ∈ sX, f a x ≤ c) : fiberSup f sX a ≤ c :=
  csSup_le (hsX.image (f a)) (Set.forall_mem_image.mpr hc)

/-- If `x ∈ sX` maximizes `f a` over `sX`, then `fiberSup f sX a = f a x`. -/
theorem fiberSup_eq_of_isMaxOn {f : A → X → ℝ} {sX : Set X} {a : A} {x : X}
    (hx : x ∈ sX) (hmax : IsMaxOn (f a) sX x) : fiberSup f sX a = f a x := by
  have hbdd : BddAbove (f a '' sX) :=
    ⟨f a x, Set.forall_mem_image.mpr fun y hy ↦ isMaxOn_iff.mp hmax y hy⟩
  exact le_antisymm (fiberSup_le ⟨x, hx⟩ fun y hy ↦ isMaxOn_iff.mp hmax y hy) (le_fiberSup hbdd hx)

/-- Pointwise dominance at any mixed global maximizer `p` of `f` on `sA ×ˢ sX`. -/
theorem IsMixedGlobalMaxOn.le {f : A → X → ℝ} {sA : Set A} {sX : Set X} {p : A × X}
    (hp : IsMixedGlobalMaxOn f sA sX p) {b : A} (hb : b ∈ sA) {y : X} (hy : y ∈ sX) :
    f b y ≤ f p.1 p.2 :=
  isMaxOn_iff.mp hp.2 (b, y) ⟨hb, hy⟩

/-- At any mixed global maximizer `p` on `sA ×ˢ sX`, `sSup (Function.uncurry f '' (sA ×ˢ sX))`
equals `Function.uncurry f p`. -/
theorem IsMixedGlobalMaxOn.sSup_eq {f : A → X → ℝ} {sA : Set A} {sX : Set X} {p : A × X}
    (hp : IsMixedGlobalMaxOn f sA sX p) :
    sSup (Function.uncurry f '' (sA ×ˢ sX)) = Function.uncurry f p := by
  have hle : ∀ q ∈ sA ×ˢ sX, Function.uncurry f q ≤ Function.uncurry f p := isMaxOn_iff.mp hp.2
  exact le_antisymm
    (csSup_le ⟨Function.uncurry f p, Set.mem_image_of_mem _ hp.1⟩ (Set.forall_mem_image.mpr hle))
    (le_csSup ⟨Function.uncurry f p, Set.forall_mem_image.mpr hle⟩ (Set.mem_image_of_mem _ hp.1))

/-- Bilevel supremum decomposition: on nonempty sets `sA` and `sX` where `Function.uncurry f` is
bounded above on `sA ×ˢ sX`, the joint supremum over `sA ×ˢ sX` equals the discrete supremum of
the inner continuous-fiber suprema `fiberSup f sX`. -/
theorem sSup_uncurry_prod_eq_sSup_fiberSup {f : A → X → ℝ} {sA : Set A} {sX : Set X}
    (hsA : sA.Nonempty) (hsX : sX.Nonempty)
    (hbdd : BddAbove (Function.uncurry f '' (sA ×ˢ sX))) :
    sSup (Function.uncurry f '' (sA ×ˢ sX)) = sSup (fiberSup f sX '' sA) := by
  obtain ⟨U, hU⟩ := hbdd
  have hbdd_fiber : ∀ a ∈ sA, BddAbove (f a '' sX) := fun a ha ↦
    ⟨U, Set.forall_mem_image.mpr fun x hx ↦ hU ⟨(a, x), ⟨ha, hx⟩, rfl⟩⟩
  have hfiber_le : ∀ a ∈ sA, fiberSup f sX a ≤ sSup (Function.uncurry f '' (sA ×ˢ sX)) :=
    fun a ha ↦ fiberSup_le hsX fun x hx ↦ le_csSup ⟨U, hU⟩ ⟨(a, x), ⟨ha, hx⟩, rfl⟩
  have hbdd_outer : BddAbove (fiberSup f sX '' sA) :=
    ⟨sSup (Function.uncurry f '' (sA ×ˢ sX)), Set.forall_mem_image.mpr hfiber_le⟩
  refine le_antisymm ?_ (csSup_le (hsA.image (fiberSup f sX)) (Set.forall_mem_image.mpr hfiber_le))
  refine csSup_le ((hsA.prod hsX).image (Function.uncurry f)) (Set.forall_mem_image.mpr ?_)
  rintro ⟨a, x⟩ ⟨ha, hx⟩
  exact (le_fiberSup (hbdd_fiber a ha) hx).trans
    (le_csSup hbdd_outer (Set.mem_image_of_mem (fiberSup f sX) ha))

/-- Pointwise fiber characterization of `IsMixedGlobalMaxOn`: `(a, x)` is a mixed global maximizer
on `sA ×ˢ sX` if and only if `a ∈ sA`, `x ∈ sX`, `x` maximizes `f a` on `sX`, and `f a x`
dominates `f b y` for all `b ∈ sA` and `y ∈ sX`. -/
theorem isMixedGlobalMaxOn_iff_fiber {f : A → X → ℝ} {sA : Set A} {sX : Set X} {a : A} {x : X} :
    IsMixedGlobalMaxOn f sA sX (a, x) ↔
      a ∈ sA ∧ x ∈ sX ∧ IsMaxOn (f a) sX x ∧ ∀ b ∈ sA, ∀ y ∈ sX, f b y ≤ f a x := by
  simp only [isMixedGlobalMaxOn_iff, isMaxOn_iff, Prod.forall, Function.uncurry_apply_pair]
  exact ⟨fun ⟨⟨ha, hx⟩, hmax⟩ ↦ ⟨ha, hx, fun y hy ↦ hmax a y ⟨ha, hy⟩,
      fun b hb y hy ↦ hmax b y ⟨hb, hy⟩⟩,
    fun ⟨ha, hx, _, hdom⟩ ↦ ⟨⟨ha, hx⟩, fun b y ⟨hb, hy⟩ ↦ hdom b hb y hy⟩⟩

/-- Bilevel `fiberSup` characterization of `IsMixedGlobalMaxOn` when `sX` is nonempty and every
fiber `f b '' sX` (`b ∈ sA`) is bounded above. -/
theorem isMixedGlobalMaxOn_iff_fiberSup {f : A → X → ℝ} {sA : Set A} {sX : Set X} {a : A} {x : X}
    (hsX : sX.Nonempty) (hbdd : ∀ b ∈ sA, BddAbove (f b '' sX)) :
    IsMixedGlobalMaxOn f sA sX (a, x) ↔
      a ∈ sA ∧ x ∈ sX ∧ f a x = fiberSup f sX a ∧ IsMaxOn (fiberSup f sX) sA a := by
  rw [isMixedGlobalMaxOn_iff_fiber]
  refine ⟨fun ⟨ha, hx, hmax_x, hdom⟩ ↦ ?_, fun ⟨ha, hx, hax, hmax_a⟩ ↦ ?_⟩
  · have hax : f a x = fiberSup f sX a := (fiberSup_eq_of_isMaxOn hx hmax_x).symm
    refine ⟨ha, hx, hax, isMaxOn_iff.mpr fun b hb ↦ ?_⟩
    rw [← hax]
    exact fiberSup_le hsX (hdom b hb)
  · have hdom : ∀ b ∈ sA, ∀ y ∈ sX, f b y ≤ f a x := fun b hb y hy ↦
      (le_fiberSup (hbdd b hb) hy).trans ((isMaxOn_iff.mp hmax_a b hb).trans_eq hax.symm)
    exact ⟨ha, hx, isMaxOn_iff.mpr (hdom a ha), hdom⟩

/-- Existence of a mixed global maximizer when `sA` is finite and nonempty, `sX` is compact and
nonempty, and `f a` is continuous on `sX` for every `a ∈ sA`. -/
theorem exists_isMixedGlobalMaxOn_of_finite_isCompact [TopologicalSpace X] {f : A → X → ℝ}
    {sA : Set A} {sX : Set X} (hsA_fin : sA.Finite) (hsA : sA.Nonempty) (hsX_comp : IsCompact sX)
    (hsX : sX.Nonempty) (hcont : ∀ a ∈ sA, ContinuousOn (f a) sX) :
    ∃ p : A × X, IsMixedGlobalMaxOn f sA sX p := by
  have hbdd : ∀ b ∈ sA, BddAbove (f b '' sX) :=
    fun b hb ↦ (hsX_comp.image_of_continuousOn (hcont b hb)).bddAbove
  obtain ⟨a, ha_fin, ha_max⟩ :=
    hsA_fin.toFinset.exists_max_image (fiberSup f sX) (hsA_fin.toFinset_nonempty.mpr hsA)
  have ha : a ∈ sA := hsA_fin.mem_toFinset.mp ha_fin
  obtain ⟨x, hx, hmax_x⟩ := hsX_comp.exists_isMaxOn hsX (hcont a ha)
  refine ⟨(a, x), (isMixedGlobalMaxOn_iff_fiberSup hsX hbdd).mpr
    ⟨ha, hx, (fiberSup_eq_of_isMaxOn hx hmax_x).symm,
      isMaxOn_iff.mpr fun b hb ↦ ha_max b (hsA_fin.mem_toFinset.mpr hb)⟩⟩

end MixedVariable

/-! ### 2. Softmax Bandit Policy and Preference Ordering -/

section SoftmaxPolicy

/-- Softmax action-selection probability $\pi(a) = \exp(H(a)) / \sum_{b \in A} \exp(H(b))$
determined by preferences `H : A → ℝ` on a finite action space `A`. -/
def softmaxProb {A : Type*} [Fintype A] (H : A → ℝ) (a : A) : ℝ :=
  (Finset.univ : Finset A).softmax H a

/-- Softmax bandit policy on a finite nonempty action space `A`, defined as the unit-temperature
Boltzmann–Gibbs probability mass function `ProbabilityTheory.gibbsPMF 1 H : PMF A`. -/
def softmaxPolicy {A : Type*} [Fintype A] [Nonempty A] (H : A → ℝ) : PMF A :=
  ProbabilityTheory.gibbsPMF 1 H

/-- Definitional expansion of `softmaxProb` via `Finset.softmax`. -/
lemma softmaxProb_def {A : Type*} [Fintype A] (H : A → ℝ) (a : A) :
    softmaxProb H a = (Finset.univ : Finset A).softmax H a := (rfl)

/-- Explicit exponential-ratio formula $\exp(H(a)) / \sum_b \exp(H(b))$ for `softmaxProb`. -/
lemma softmaxProb_eq_exp_div_sum_exp {A : Type*} [Fintype A] (H : A → ℝ) (a : A) :
    softmaxProb H a = Real.exp (H a) / ∑ b : A, Real.exp (H b) := by
  rw [softmaxProb_def, Finset.softmax_apply]

/-- Definitional expansion of `softmaxPolicy` as `ProbabilityTheory.gibbsPMF 1 H`. -/
lemma softmaxPolicy_def {A : Type*} [Fintype A] [Nonempty A] (H : A → ℝ) :
    softmaxPolicy H = ProbabilityTheory.gibbsPMF 1 H := (rfl)

/-- `softmaxProb H a` coincides with `ProbabilityTheory.gibbsWeight 1 H a`. -/
theorem softmaxProb_eq_gibbsWeight_one {A : Type*} [Fintype A] (H : A → ℝ) (a : A) :
    softmaxProb H a = ProbabilityTheory.gibbsWeight 1 H a := by
  rw [softmaxProb_eq_exp_div_sum_exp, ProbabilityTheory.gibbsWeight_def]
  simp only [div_one]

/-- Pointwise evaluation of `softmaxPolicy H` in `ℝ≥0∞`. -/
lemma softmaxPolicy_apply {A : Type*} [Fintype A] [Nonempty A] (H : A → ℝ) (a : A) :
    softmaxPolicy H a = ENNReal.ofReal (softmaxProb H a) := by
  rw [softmaxPolicy_def, ProbabilityTheory.gibbsPMF_apply, softmaxProb_eq_gibbsWeight_one]

/-- Converting `softmaxPolicy H a` to `ℝ` recovers `softmaxProb H a`. -/
@[simp, grind =]
theorem toReal_softmaxPolicy_apply {A : Type*} [Fintype A] [Nonempty A] (H : A → ℝ) (a : A) :
    (softmaxPolicy H a).toReal = softmaxProb H a := by
  rw [softmaxPolicy_def, ProbabilityTheory.toReal_gibbsPMF_apply, softmaxProb_eq_gibbsWeight_one]

/-- Every softmax action probability is nonnegative. -/
theorem softmaxProb_nonneg {A : Type*} [Fintype A] (H : A → ℝ) (a : A) : 0 ≤ softmaxProb H a :=
  (Finset.univ : Finset A).softmax_nonneg H a

/-- Every action in a finite action space has strictly positive softmax probability. -/
theorem softmaxProb_pos {A : Type*} [Fintype A] (H : A → ℝ) (a : A) : 0 < softmaxProb H a :=
  (Finset.univ : Finset A).softmax_pos ⟨a, Finset.mem_univ a⟩ H a

/-- Every softmax action probability is bounded above by `1`. -/
theorem softmaxProb_le_one {A : Type*} [Fintype A] (H : A → ℝ) (a : A) : softmaxProb H a ≤ 1 :=
  (Finset.univ : Finset A).softmax_le_one H (Finset.mem_univ a)

/-- Softmax action probabilities sum to `1` on any nonempty finite action space `A`. -/
@[simp, grind =]
theorem sum_softmaxProb {A : Type*} [Fintype A] [Nonempty A] (H : A → ℝ) :
    ∑ a : A, softmaxProb H a = 1 :=
  (Finset.univ : Finset A).sum_softmax Finset.univ_nonempty H

/-- On any nontrivial finite action space, every action has softmax probability `< 1`. -/
theorem softmaxProb_lt_one {A : Type*} [Fintype A] [Nontrivial A] (H : A → ℝ) (a : A) :
    softmaxProb H a < 1 := by
  classical
  obtain ⟨b, hba⟩ := exists_ne a
  have hpair : softmaxProb H a + softmaxProb H b ≤ ∑ c : A, softmaxProb H c := by
    rw [← Finset.sum_pair hba.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun c _ _ ↦ softmaxProb_nonneg H c
  linarith [sum_softmaxProb H, softmaxProb_pos H b]

/-- Under a constant preference function `fun _ ↦ c`, `softmaxProb` is `(Fintype.card A : ℝ)⁻¹`. -/
theorem softmaxProb_const {A : Type*} [Fintype A] (c : ℝ) (a : A) :
    softmaxProb (fun _ : A ↦ c) a = (Fintype.card A : ℝ)⁻¹ := by
  simpa only [softmaxProb_def, Finset.card_univ] using
    (Finset.univ : Finset A).softmax_const ⟨a, Finset.mem_univ a⟩ c a

/-- At zero initial preferences `H = 0`, `softmaxProb` equals `(Fintype.card A : ℝ)⁻¹`. -/
@[simp, grind =]
theorem softmaxProb_zero_apply {A : Type*} [Fintype A] (a : A) :
    softmaxProb (0 : A → ℝ) a = (Fintype.card A : ℝ)⁻¹ :=
  softmaxProb_const 0 a

/-- `softmaxProb` is invariant under adding a constant offset `c` to all action preferences. -/
@[simp]
theorem softmaxProb_add_const {A : Type*} [Fintype A] (H : A → ℝ) (c : ℝ) (a : A) :
    softmaxProb (fun b ↦ H b + c) a = softmaxProb H a :=
  congr_fun ((Finset.univ : Finset A).softmax_add_const H c) a

/-- `softmaxPolicy` is invariant under adding a constant offset `c` to all action preferences. -/
@[simp]
theorem softmaxPolicy_add_const {A : Type*} [Fintype A] [Nonempty A] (H : A → ℝ) (c : ℝ) :
    softmaxPolicy (fun b ↦ H b + c) = softmaxPolicy H := by
  ext a
  simp only [softmaxPolicy_apply, softmaxProb_add_const]

/-- Weak monotonicity equivalence: `softmaxProb H a ≤ softmaxProb H b` iff `H a ≤ H b`. -/
@[simp]
theorem softmaxProb_le_softmaxProb_iff {A : Type*} [Fintype A] {H : A → ℝ} {a b : A} :
    softmaxProb H a ≤ softmaxProb H b ↔ H a ≤ H b := by
  have hZ : 0 < ∑ c : A, Real.exp (H c) :=
    (Finset.univ : Finset A).sum_exp_pos ⟨a, Finset.mem_univ a⟩ H
  rw [softmaxProb_eq_exp_div_sum_exp, softmaxProb_eq_exp_div_sum_exp,
    div_le_div_iff_of_pos_right hZ, Real.exp_le_exp]

/-- Strict monotonicity equivalence: `softmaxProb H a < softmaxProb H b` iff `H a < H b`. -/
@[simp]
theorem softmaxProb_lt_softmaxProb_iff {A : Type*} [Fintype A] {H : A → ℝ} {a b : A} :
    softmaxProb H a < softmaxProb H b ↔ H a < H b := by
  have hZ : 0 < ∑ c : A, Real.exp (H c) :=
    (Finset.univ : Finset A).sum_exp_pos ⟨a, Finset.mem_univ a⟩ H
  rw [softmaxProb_eq_exp_div_sum_exp, softmaxProb_eq_exp_div_sum_exp,
    div_lt_div_iff_of_pos_right hZ, Real.exp_lt_exp]

/-- Injectivity equivalence: `softmaxProb H a = softmaxProb H b` iff `H a = H b`. -/
theorem softmaxProb_eq_softmaxProb_iff {A : Type*} [Fintype A] {H : A → ℝ} {a b : A} :
    softmaxProb H a = softmaxProb H b ↔ H a = H b := by
  rw [le_antisymm_iff, softmaxProb_le_softmaxProb_iff, softmaxProb_le_softmaxProb_iff,
    le_antisymm_iff]

/-- On any nontrivial finite action space `A`, no `p : PMF A` satisfies
`(p a).toReal * softmaxProb H a = (p a).toReal` for all `a : A`, refuting the literal product
reading when `=` is omitted before the softmax fraction. -/
theorem not_exists_pmf_mul_softmaxProb_eq_self {A : Type*} [Fintype A] [Nontrivial A]
    (H : A → ℝ) : ¬ ∃ p : PMF A, ∀ a : A, (p a).toReal * softmaxProb H a = (p a).toReal := by
  rintro ⟨p, hp⟩
  have hzero : ∀ a : A, (p a).toReal = 0 := fun a ↦ by
    have hmul : (p a).toReal * (1 - softmaxProb H a) = 0 := by linarith [hp a]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr (softmaxProb_lt_one H a)).ne'
  have hsum : ∑ a : A, (p a).toReal = 1 := PMF.sum_toReal_eq_one p
  simp only [hzero, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

/-- Two-action specialization on `Fin 2` showing that no `p : PMF (Fin 2)` satisfies
`(p a).toReal * softmaxProb H a = (p a).toReal` for all `a : Fin 2`. -/
theorem not_exists_pmf_mul_softmaxProb_eq_self_fin2 (H : Fin 2 → ℝ) :
    ¬ ∃ p : PMF (Fin 2), ∀ a : Fin 2, (p a).toReal * softmaxProb H a = (p a).toReal :=
  not_exists_pmf_mul_softmaxProb_eq_self H

end SoftmaxPolicy

/-! ### 3. Inclusive Running-Average Baseline and Gradient Bandit Preference Updates -/

section RunningRewardAvg

/-- Inclusive running average $\bar{R}_t = \frac{1}{t + 1} \sum_{k = 0}^t R_k$ of `R : ℕ → ℝ`. -/
def runningRewardAvg (R : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (t + 1), R k) / ((t : ℝ) + 1)

/-- Definitional expansion of `runningRewardAvg`. -/
lemma runningRewardAvg_def (R : ℕ → ℝ) (t : ℕ) :
    runningRewardAvg R t = (∑ k ∈ Finset.range (t + 1), R k) / ((t : ℝ) + 1) := (rfl)

/-- At `t = 0`, the inclusive running reward average equals `R 0`. -/
@[simp, grind =]
theorem runningRewardAvg_zero (R : ℕ → ℝ) : runningRewardAvg R 0 = R 0 := by
  simp [runningRewardAvg_def]

/-- At `t = 0`, the centered reward `R 0 - runningRewardAvg R 0` vanishes identically. -/
theorem sub_runningRewardAvg_zero (R : ℕ → ℝ) : R 0 - runningRewardAvg R 0 = 0 := by simp

/-- Unnormalized one-step recurrence for `runningRewardAvg`:
`((t : ℝ) + 2) * runningRewardAvg R (t + 1) = ((t : ℝ) + 1) * runningRewardAvg R t + R (t + 1)`. -/
theorem mul_runningRewardAvg_succ (R : ℕ → ℝ) (t : ℕ) :
    ((t : ℝ) + 2) * runningRewardAvg R (t + 1) =
      ((t : ℝ) + 1) * runningRewardAvg R t + R (t + 1) := by
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  rw [runningRewardAvg_def, runningRewardAvg_def, Finset.sum_range_succ]
  push_cast
  have hcast : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
  rw [hcast, mul_div_cancel₀ _ ht2, mul_div_cancel₀ _ ht1]

/-- Incremental update formula expressing `runningRewardAvg R (t + 1)` from `runningRewardAvg R t`
and `R (t + 1)`. -/
theorem runningRewardAvg_succ (R : ℕ → ℝ) (t : ℕ) :
    runningRewardAvg R (t + 1) =
      (((t : ℝ) + 1) * runningRewardAvg R t + R (t + 1)) / ((t : ℝ) + 2) := by
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  rw [eq_div_iff ht2, mul_comm, mul_runningRewardAvg_succ]

/-- Exact pre-step baseline scaling: centering `R (t + 1)` against `runningRewardAvg R (t + 1)`
equals `((t : ℝ) + 1) / ((t : ℝ) + 2)` times `R (t + 1) - runningRewardAvg R t`. -/
theorem sub_runningRewardAvg_succ (R : ℕ → ℝ) (t : ℕ) :
    R (t + 1) - runningRewardAvg R (t + 1) =
      ((t : ℝ) + 1) / ((t : ℝ) + 2) * (R (t + 1) - runningRewardAvg R t) := by
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  rw [runningRewardAvg_succ]
  field_simp [ht2]
  ring

end RunningRewardAvg

section GradientBandit

/-- One-step Gradient Bandit preference update with step size `α`, preferences `H`, selected action
`aChosen`, observed reward `r`, and baseline `rBar`: adds `α * (r - rBar) * (1 - π(aChosen))` at
`aChosen` and subtracts `α * (r - rBar) * π(a)` at every `a ≠ aChosen`. -/
def gradientBanditUpdate {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ) (aChosen : A)
    (r rBar : ℝ) (a : A) : ℝ :=
  @ite ℝ (a = aChosen) (Classical.propDecidable _)
    (H a + α * (r - rBar) * (1 - softmaxProb H aChosen))
    (H a - α * (r - rBar) * softmaxProb H a)

/-- Definitional expansion of `gradientBanditUpdate`. -/
lemma gradientBanditUpdate_def {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ) (aChosen : A)
    (r rBar : ℝ) (a : A) :
    gradientBanditUpdate α H aChosen r rBar a =
      @ite ℝ (a = aChosen) (Classical.propDecidable _)
        (H a + α * (r - rBar) * (1 - softmaxProb H aChosen))
        (H a - α * (r - rBar) * softmaxProb H a) := (rfl)

/-- Preference update at the selected action `aChosen`. -/
@[simp, grind =]
theorem gradientBanditUpdate_self {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ) (aChosen : A)
    (r rBar : ℝ) :
    gradientBanditUpdate α H aChosen r rBar aChosen =
      H aChosen + α * (r - rBar) * (1 - softmaxProb H aChosen) := by
  simp [gradientBanditUpdate_def]

/-- Preference update at any non-selected action `a ≠ aChosen`. -/
theorem gradientBanditUpdate_of_ne {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ) {aChosen a : A}
    (r rBar : ℝ) (ha : a ≠ aChosen) :
    gradientBanditUpdate α H aChosen r rBar a =
      H a - α * (r - rBar) * softmaxProb H a := by
  simp [gradientBanditUpdate_def, ha]

/-- Unified indicator formula for `gradientBanditUpdate`: the increment at `a` equals
`α * (r - rBar) * (({aChosen} : Set A).indicator 1 a - softmaxProb H a)`. -/
theorem gradientBanditUpdate_eq_add_indicator {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ)
    (aChosen : A) (r rBar : ℝ) (a : A) :
    gradientBanditUpdate α H aChosen r rBar a =
      H a + α * (r - rBar) * (({aChosen} : Set A).indicator 1 a - softmaxProb H a) := by
  by_cases ha : a = aChosen
  · subst ha; simp
  · rw [gradientBanditUpdate_of_ne α H r rBar ha,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ha)]
    ring

/-- When `r = rBar`, `gradientBanditUpdate` leaves `H` unchanged. -/
theorem gradientBanditUpdate_eq_self_of_eq {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ)
    (aChosen : A) {r rBar : ℝ} (hr : r = rBar) :
    gradientBanditUpdate α H aChosen r rBar = H := by
  ext a; simp [gradientBanditUpdate_eq_add_indicator, hr]

/-- Exact sum conservation of action preferences under `gradientBanditUpdate`. -/
theorem sum_gradientBanditUpdate {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ) (aChosen : A)
    (r rBar : ℝ) :
    ∑ a : A, gradientBanditUpdate α H aChosen r rBar a = ∑ a : A, H a := by
  classical
  have hne : Nonempty A := ⟨aChosen⟩
  have hind : ∑ a : A, ({aChosen} : Set A).indicator (1 : A → ℝ) a = 1 := by
    have hfun : (fun a : A ↦ ({aChosen} : Set A).indicator (1 : A → ℝ) a) =
        fun a : A ↦ if a = aChosen then (1 : ℝ) else 0 := by
      ext a; by_cases ha : a = aChosen <;> simp [ha]
    simp [hfun]
  simp_rw [gradientBanditUpdate_eq_add_indicator]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hind, sum_softmaxProb H,
    sub_self, mul_zero, add_zero]

/-- Multi-step Gradient Bandit preference trajectory $H_t : A \to \mathbb{R}$ starting at $H_0 = 0$
and updating at step $t$ with `actions t`, `rewards t`, and `runningRewardAvg rewards t`. -/
def gradientBanditTrajectory {A : Type*} [Fintype A] (α : ℝ) (actions : ℕ → A)
    (rewards : ℕ → ℝ) : ℕ → A → ℝ
  | 0 => 0
  | t + 1 =>
      gradientBanditUpdate α (gradientBanditTrajectory α actions rewards t)
        (actions t) (rewards t) (runningRewardAvg rewards t)

/-- Initial condition `H_0 = 0` of `gradientBanditTrajectory`. -/
@[simp, grind =]
theorem gradientBanditTrajectory_zero {A : Type*} [Fintype A] (α : ℝ) (actions : ℕ → A)
    (rewards : ℕ → ℝ) : gradientBanditTrajectory α actions rewards 0 = 0 := (rfl)

/-- One-step recursion for `gradientBanditTrajectory`. -/
theorem gradientBanditTrajectory_succ {A : Type*} [Fintype A] (α : ℝ) (actions : ℕ → A)
    (rewards : ℕ → ℝ) (t : ℕ) :
    gradientBanditTrajectory α actions rewards (t + 1) =
      gradientBanditUpdate α (gradientBanditTrajectory α actions rewards t)
        (actions t) (rewards t) (runningRewardAvg rewards t) := (rfl)

/-- Because `rewards 0 - runningRewardAvg rewards 0 = 0`, `H_1 = 0`. -/
theorem gradientBanditTrajectory_one_eq_zero {A : Type*} [Fintype A] (α : ℝ) (actions : ℕ → A)
    (rewards : ℕ → ℝ) : gradientBanditTrajectory α actions rewards 1 = 0 :=
  gradientBanditUpdate_eq_self_of_eq α 0 (actions 0) (runningRewardAvg_zero rewards).symm

/-- Preference sum conservation along the entire multi-step trajectory (`∑ a, H_t(a) = 0`). -/
@[simp, grind =]
theorem sum_gradientBanditTrajectory_eq_zero {A : Type*} [Fintype A] (α : ℝ) (actions : ℕ → A)
    (rewards : ℕ → ℝ) (t : ℕ) :
    ∑ a : A, gradientBanditTrajectory α actions rewards t a = 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [gradientBanditTrajectory_succ, sum_gradientBanditUpdate, ih]

/-! ### 4. Strict Action-Probability Reinforcement and Relative Odds Monotonicity -/

private lemma softmaxProb_lt_softmaxProb_of_erase_diff {A : Type*} [Fintype A] (F G : A → ℝ)
    (a : A) (hle : ∀ b : A, b ≠ a → G b - G a ≤ F b - F a)
    (hlt : ∃ b : A, b ≠ a ∧ G b - G a < F b - F a) :
    softmaxProb F a < softmaxProb G a := by
  classical
  have hinv : ∀ K : A → ℝ,
      (softmaxProb K a)⁻¹ = 1 + ∑ b ∈ Finset.univ.erase a, Real.exp (K b - K a) := fun K ↦ by
    rw [softmaxProb_eq_exp_div_sum_exp, inv_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      add_div, div_self (Real.exp_ne_zero (K a)), Finset.sum_div]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun b _ ↦ (Real.exp_sub (K b) (K a)).symm)
  rw [← inv_lt_inv₀ (softmaxProb_pos G a) (softmaxProb_pos F a), hinv G, hinv F,
    add_lt_add_iff_left]
  obtain ⟨b₀, hb₀_ne, hb₀_lt⟩ := hlt
  exact Finset.sum_lt_sum (fun b hb ↦ Real.exp_le_exp.mpr (hle b (Finset.mem_erase.mp hb).1))
    ⟨b₀, Finset.mem_erase.mpr ⟨hb₀_ne, Finset.mem_univ b₀⟩, Real.exp_lt_exp.mpr hb₀_lt⟩

private lemma gradientBanditUpdate_sub_self_of_ne {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ)
    {aChosen b : A} (r rBar : ℝ) (hb : b ≠ aChosen) :
    gradientBanditUpdate α H aChosen r rBar b -
        gradientBanditUpdate α H aChosen r rBar aChosen =
      H b - H aChosen - α * (r - rBar) * (1 - softmaxProb H aChosen + softmaxProb H b) := by
  rw [gradientBanditUpdate_of_ne α H r rBar hb, gradientBanditUpdate_self]; ring

private lemma gradientBanditUpdate_sub_of_ne_of_ne {A : Type*} [Fintype A] (α : ℝ) (H : A → ℝ)
    {aChosen b a : A} (r rBar : ℝ) (hb : b ≠ aChosen) (ha : a ≠ aChosen) :
    gradientBanditUpdate α H aChosen r rBar b - gradientBanditUpdate α H aChosen r rBar a =
      H b - H a + α * (r - rBar) * (softmaxProb H a - softmaxProb H b) := by
  rw [gradientBanditUpdate_of_ne α H r rBar hb, gradientBanditUpdate_of_ne α H r rBar ha]; ring

/-- Strict action-probability reinforcement on `aChosen`: on any nontrivial finite action space
with `0 < α`, updating `H` at `aChosen` strictly increases `softmaxProb` at `aChosen` iff
`rBar < r`. -/
theorem softmaxProb_lt_gradientBanditUpdate_self_iff {A : Type*} [Fintype A] [Nontrivial A]
    {α : ℝ} (hα : 0 < α) (H : A → ℝ) (aChosen : A) (r rBar : ℝ) :
    softmaxProb H aChosen <
        softmaxProb (gradientBanditUpdate α H aChosen r rBar) aChosen ↔
      rBar < r := by
  obtain ⟨b₀, hb₀_ne⟩ := exists_ne aChosen
  have hfac : ∀ b : A, 0 < 1 - softmaxProb H aChosen + softmaxProb H b := fun b ↦ by
    linarith [softmaxProb_lt_one H aChosen, softmaxProb_pos H b]
  refine ⟨fun hlt ↦ ?_, fun hr ↦ softmaxProb_lt_softmaxProb_of_erase_diff H _ aChosen
    (fun b hb ↦ by
      rw [gradientBanditUpdate_sub_self_of_ne α H r rBar hb]
      linarith [mul_pos (mul_pos hα (sub_pos.mpr hr)) (hfac b)])
    ⟨b₀, hb₀_ne, by
      rw [gradientBanditUpdate_sub_self_of_ne α H r rBar hb₀_ne]
      linarith [mul_pos (mul_pos hα (sub_pos.mpr hr)) (hfac b₀)]⟩⟩
  rcases lt_trichotomy rBar r with hr | rfl | hr
  · exact hr
  · rw [gradientBanditUpdate_eq_self_of_eq α H aChosen rfl] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hdec : softmaxProb (gradientBanditUpdate α H aChosen r rBar) aChosen <
        softmaxProb H aChosen :=
      softmaxProb_lt_softmaxProb_of_erase_diff _ H aChosen
        (fun b hb ↦ by
          rw [gradientBanditUpdate_sub_self_of_ne α H r rBar hb]
          linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (sub_neg.mpr hr)) (hfac b)])
        ⟨b₀, hb₀_ne, by
          rw [gradientBanditUpdate_sub_self_of_ne α H r rBar hb₀_ne]
          linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (sub_neg.mpr hr)) (hfac b₀)]⟩
    exact (lt_asymm hlt hdec).elim

/-- Dual characterization for `aChosen`: on any nontrivial finite action space with `0 < α`,
`softmaxProb (gradientBanditUpdate α H aChosen r rBar) aChosen < softmaxProb H aChosen` holds iff
`r < rBar`. -/
theorem softmaxProb_gradientBanditUpdate_self_lt_iff {A : Type*} [Fintype A] [Nontrivial A]
    {α : ℝ} (hα : 0 < α) (H : A → ℝ) (aChosen : A) (r rBar : ℝ) :
    softmaxProb (gradientBanditUpdate α H aChosen r rBar) aChosen <
        softmaxProb H aChosen ↔
      r < rBar := by
  obtain ⟨b₀, hb₀_ne⟩ := exists_ne aChosen
  have hfac : ∀ b : A, 0 < 1 - softmaxProb H aChosen + softmaxProb H b := fun b ↦ by
    linarith [softmaxProb_lt_one H aChosen, softmaxProb_pos H b]
  rcases lt_trichotomy r rBar with hlt | rfl | hgt
  · refine ⟨fun _ ↦ hlt, fun _ ↦ softmaxProb_lt_softmaxProb_of_erase_diff _ H aChosen
      (fun b hb ↦ by
        rw [gradientBanditUpdate_sub_self_of_ne α H r rBar hb]
        linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (sub_neg.mpr hlt)) (hfac b)])
      ⟨b₀, hb₀_ne, by
        rw [gradientBanditUpdate_sub_self_of_ne α H r rBar hb₀_ne]
        linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (sub_neg.mpr hlt)) (hfac b₀)]⟩⟩
  · rw [gradientBanditUpdate_eq_self_of_eq α H aChosen rfl]
    exact ⟨fun h ↦ (lt_irrefl _ h).elim, fun h ↦ (lt_irrefl _ h).elim⟩
  · have hinc := (softmaxProb_lt_gradientBanditUpdate_self_iff hα H aChosen r rBar).mpr hgt
    exact ⟨fun hdec ↦ (lt_asymm hinc hdec).elim, fun hr ↦ (lt_asymm hgt hr).elim⟩

/-- Unconditional strict decrease of the relative selection odds $\pi(a) / \pi(a_{\mathrm{chosen}})$
at every non-selected action `a ≠ aChosen` whenever `0 < α` and `rBar < r`. -/
theorem div_softmaxProb_gradientBanditUpdate_lt_of_ne {A : Type*} [Fintype A] {α : ℝ}
    (hα : 0 < α) (H : A → ℝ) {aChosen a : A} {r rBar : ℝ} (hr : rBar < r) (ha : a ≠ aChosen) :
    softmaxProb (gradientBanditUpdate α H aChosen r rBar) a /
        softmaxProb (gradientBanditUpdate α H aChosen r rBar) aChosen <
      softmaxProb H a / softmaxProb H aChosen := by
  have hratio : ∀ G : A → ℝ,
      softmaxProb G a / softmaxProb G aChosen = Real.exp (G a - G aChosen) := fun G ↦ by
    have hZ : ∑ c : A, Real.exp (G c) ≠ 0 :=
      ((Finset.univ : Finset A).sum_exp_pos ⟨a, Finset.mem_univ a⟩ G).ne'
    rw [softmaxProb_eq_exp_div_sum_exp, softmaxProb_eq_exp_div_sum_exp,
      div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  rw [hratio, hratio, Real.exp_lt_exp, gradientBanditUpdate_sub_self_of_ne α H r rBar ha]
  have hA : Nontrivial A := ⟨⟨a, aChosen, ha⟩⟩
  have hfac : 0 < 1 - softmaxProb H aChosen + softmaxProb H a := by
    linarith [softmaxProb_lt_one H aChosen, softmaxProb_pos H a]
  linarith [mul_pos (mul_pos hα (sub_pos.mpr hr)) hfac]

/-- Strict probability decrease for a non-selected action `a ≠ aChosen` dominating all other
non-selected preferences (`∀ b ≠ aChosen, H b ≤ H a`) when `0 < α` and `rBar < r`. -/
theorem softmaxProb_gradientBanditUpdate_lt_of_ne {A : Type*} [Fintype A] {α : ℝ} (hα : 0 < α)
    (H : A → ℝ) {aChosen a : A} {r rBar : ℝ} (hr : rBar < r) (ha : a ≠ aChosen)
    (hdom : ∀ b : A, b ≠ aChosen → H b ≤ H a) :
    softmaxProb (gradientBanditUpdate α H aChosen r rBar) a < softmaxProb H a := by
  have hA : Nontrivial A := ⟨⟨a, aChosen, ha⟩⟩
  have hfac : 0 < 1 - softmaxProb H aChosen + softmaxProb H a := by
    linarith [softmaxProb_lt_one H aChosen, softmaxProb_pos H a]
  refine softmaxProb_lt_softmaxProb_of_erase_diff _ H a (fun b _ ↦ ?_) ⟨aChosen, ha.symm, ?_⟩
  · by_cases hba₀ : b = aChosen
    · subst hba₀
      linarith [gradientBanditUpdate_sub_self_of_ne α H r rBar ha,
        mul_pos (mul_pos hα (sub_pos.mpr hr)) hfac]
    · rw [gradientBanditUpdate_sub_of_ne_of_ne α H r rBar hba₀ ha]
      have hprob_le : softmaxProb H b ≤ softmaxProb H a :=
        softmaxProb_le_softmaxProb_iff.mpr (hdom b hba₀)
      linarith [mul_nonneg (mul_pos hα (sub_pos.mpr hr)).le (sub_nonneg.mpr hprob_le)]
  · linarith [gradientBanditUpdate_sub_self_of_ne α H r rBar ha,
      mul_pos (mul_pos hα (sub_pos.mpr hr)) hfac]

/-- Reverse strict probability increase for a non-selected action `a ≠ aChosen` dominating all
other non-selected preferences (`∀ b ≠ aChosen, H b ≤ H a`) when `0 < α` and `r < rBar`. -/
theorem softmaxProb_lt_gradientBanditUpdate_of_ne {A : Type*} [Fintype A] {α : ℝ} (hα : 0 < α)
    (H : A → ℝ) {aChosen a : A} {r rBar : ℝ} (hr : r < rBar) (ha : a ≠ aChosen)
    (hdom : ∀ b : A, b ≠ aChosen → H b ≤ H a) :
    softmaxProb H a < softmaxProb (gradientBanditUpdate α H aChosen r rBar) a := by
  have hA : Nontrivial A := ⟨⟨a, aChosen, ha⟩⟩
  have hfac : 0 < 1 - softmaxProb H aChosen + softmaxProb H a := by
    linarith [softmaxProb_lt_one H aChosen, softmaxProb_pos H a]
  refine softmaxProb_lt_softmaxProb_of_erase_diff H _ a (fun b _ ↦ ?_) ⟨aChosen, ha.symm, ?_⟩
  · by_cases hba₀ : b = aChosen
    · subst hba₀
      linarith [gradientBanditUpdate_sub_self_of_ne α H r rBar ha,
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (sub_neg.mpr hr)) hfac]
    · rw [gradientBanditUpdate_sub_of_ne_of_ne α H r rBar hba₀ ha]
      have hprob_le : softmaxProb H b ≤ softmaxProb H a :=
        softmaxProb_le_softmaxProb_iff.mpr (hdom b hba₀)
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hα (sub_neg.mpr hr)).le
        (sub_nonneg.mpr hprob_le)]
  · linarith [gradientBanditUpdate_sub_self_of_ne α H r rBar ha,
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (sub_neg.mpr hr)) hfac]

/-- On any action space of cardinality at most `2`, `0 < α` and `rBar < r` unconditionally force
`softmaxProb (gradientBanditUpdate α H aChosen r rBar) a < softmaxProb H a` for `a ≠ aChosen`. -/
theorem softmaxProb_gradientBanditUpdate_lt_of_ne_of_card_le_two {A : Type*} [Fintype A]
    (hcard : Fintype.card A ≤ 2) {α : ℝ} (hα : 0 < α) (H : A → ℝ) {aChosen a : A}
    {r rBar : ℝ} (hr : rBar < r) (ha : a ≠ aChosen) :
    softmaxProb (gradientBanditUpdate α H aChosen r rBar) a < softmaxProb H a := by
  refine softmaxProb_gradientBanditUpdate_lt_of_ne hα H hr ha fun b hb ↦ ?_
  classical
  by_contra hba_le
  have hba : b ≠ a := fun h ↦ hba_le (h ▸ le_rfl)
  have h3 : 3 ≤ ({aChosen, a, b} : Finset A).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hba.symm]
    simp [ha.symm, hb.symm]
  have hle : ({aChosen, a, b} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
  omega

/-- Starting from any constant preference function `fun _ ↦ c` (in particular `H = 0`), `0 < α`
and `rBar < r` unconditionally decrease `softmaxProb` at every non-selected action `a ≠ aChosen`. -/
theorem softmaxProb_gradientBanditUpdate_const_lt_of_ne {A : Type*} [Fintype A] {α : ℝ}
    (hα : 0 < α) (c : ℝ) {aChosen a : A} {r rBar : ℝ} (hr : rBar < r) (ha : a ≠ aChosen) :
    softmaxProb (gradientBanditUpdate α (fun _ ↦ c) aChosen r rBar) a <
      softmaxProb (fun _ ↦ c) a :=
  softmaxProb_gradientBanditUpdate_lt_of_ne hα (fun _ ↦ c) hr ha fun _ _ ↦ le_rfl

/-- Three-action sharpness witness: on `Fin 3`, preferences `H = ![0, 4, 0]`, `α = 1 > 0`, and
`rBar = 0 < 2 = r` at `aChosen = 0` strictly increase `softmaxProb` at the unchosen action `2 ≠ 0`
because the dominant unchosen action `1` loses a much larger preference share. -/
theorem exists_softmaxProb_lt_gradientBanditUpdate_of_ne_fin3 :
    ∃ (H : Fin 3 → ℝ) (α r rBar : ℝ) (aChosen a : Fin 3),
      0 < α ∧ rBar < r ∧ a ≠ aChosen ∧
        softmaxProb H a < softmaxProb (gradientBanditUpdate α H aChosen r rBar) a := by
  let H : Fin 3 → ℝ := ![0, 4, 0]
  refine ⟨H, 1, 2, 0, 0, 2, zero_lt_one, zero_lt_two, by decide, ?_⟩
  have hinv : ∀ K : Fin 3 → ℝ,
      (softmaxProb K 2)⁻¹ = 1 + Real.exp (K 0 - K 2) + Real.exp (K 1 - K 2) := fun K ↦ by
    rw [softmaxProb_eq_exp_div_sum_exp, inv_div, Fin.sum_univ_three, add_div, add_div,
      div_self (Real.exp_ne_zero (K 2)), ← Real.exp_sub, ← Real.exp_sub]; ring
  rw [← inv_lt_inv₀ (softmaxProb_pos (gradientBanditUpdate 1 H 0 2 0) 2) (softmaxProb_pos H 2),
    hinv (gradientBanditUpdate 1 H 0 2 0), hinv H]
  have hH0 : H 0 = 0 := rfl
  have hH1 : H 1 = 4 := rfl
  have hH2 : H 2 = 0 := rfl
  have hpi02 : softmaxProb H 0 = softmaxProb H 2 :=
    softmaxProb_eq_softmaxProb_iff.mpr (by rw [hH0, hH2])
  have hdiff02 : gradientBanditUpdate 1 H 0 2 0 0 - gradientBanditUpdate 1 H 0 2 0 2 = 2 := by
    linarith [gradientBanditUpdate_sub_self_of_ne 1 H 2 0 (by decide : (2 : Fin 3) ≠ 0),
      hH0, hH2, hpi02]
  set u := Real.exp 1
  have hu : (2 : ℝ) < u := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he2 : Real.exp 2 = u ^ 2 := by simp [u, ← Real.exp_nat_mul]
  have he3 : Real.exp 3 = u ^ 3 := by simp [u, ← Real.exp_nat_mul]
  have he4 : Real.exp 4 = u ^ 4 := by simp [u, ← Real.exp_nat_mul]
  have he4_gt : (16 : ℝ) < Real.exp 4 := by
    rw [he4]
    exact (by norm_num : (16 : ℝ) = 2 ^ 4).trans_lt (pow_lt_pow_left₀ hu zero_le_two (by decide))
  have hsum_exp : ∑ c : Fin 3, Real.exp (H c) = 2 + Real.exp 4 := by
    rw [Fin.sum_univ_three, hH0, hH1, hH2, Real.exp_zero]; ring
  have hdiff12 : gradientBanditUpdate 1 H 0 2 0 1 - gradientBanditUpdate 1 H 0 2 0 2 < 3 := by
    rw [gradientBanditUpdate_sub_of_ne_of_ne 1 H 2 0 (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (2 : Fin 3) ≠ 0),
      softmaxProb_eq_exp_div_sum_exp, softmaxProb_eq_exp_div_sum_exp, hsum_exp, hH1, hH2,
      Real.exp_zero]
    have hden : (0 : ℝ) < 2 + Real.exp 4 := by linarith
    have hfrac : 1 < 2 * (Real.exp 4 / (2 + Real.exp 4) - 1 / (2 + Real.exp 4)) := by
      rw [← sub_div, ← mul_div_assoc, one_lt_div hden]; linarith
    linarith
  have hexp12 : Real.exp (gradientBanditUpdate 1 H 0 2 0 1 - gradientBanditUpdate 1 H 0 2 0 2) <
      Real.exp 3 := Real.exp_lt_exp.mpr hdiff12
  have hpoly : 1 + u ^ 2 + u ^ 3 < 2 + u ^ 4 := by
    have hid : (2 + u ^ 4) - (1 + u ^ 2 + u ^ 3) = 1 + u ^ 2 + u ^ 2 * (u - 2) * (u + 1) := by ring
    have hterm : 0 < u ^ 2 * (u - 2) * (u + 1) :=
      mul_pos (mul_pos (pow_pos (by linarith) 2) (by linarith)) (by linarith)
    linarith [pow_pos (by linarith : 0 < u) 2]
  rw [hdiff02, hH0, hH1, hH2, sub_zero, sub_zero, Real.exp_zero, he2, he4]
  linarith [hexp12, he3]

/-! ### 5. Sutton–Barto Stochastic Policy Gradient Theorem -/

/-- Expected single-step reward $\mathbb{E}_{A \sim \pi_H}[q(A)] = \sum_{a \in A} \pi_H(a)\,q(a)$
under `softmaxProb H`. -/
def expectedBanditReward {A : Type*} [Fintype A] (q : A → ℝ) (H : A → ℝ) : ℝ :=
  ∑ a : A, softmaxProb H a * q a

/-- Definitional expansion of `expectedBanditReward`. -/
lemma expectedBanditReward_def {A : Type*} [Fintype A] (q : A → ℝ) (H : A → ℝ) :
    expectedBanditReward q H = ∑ a : A, softmaxProb H a * q a := (rfl)

/-- Under a constant action-value function `fun _ ↦ c` on a nonempty finite action space,
`expectedBanditReward` equals `c`. -/
@[simp]
theorem expectedBanditReward_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) (H : A → ℝ) :
    expectedBanditReward (fun _ ↦ c) H = c := by
  rw [expectedBanditReward_def, ← Finset.sum_mul, sum_softmaxProb H, one_mul]

/-- Exact coordinate partial derivative of `expectedBanditReward q` along preference `H b`:
$\partial_{H(b)} \mathbb{E}_{A \sim \pi_H}[q(A)] =
\pi_H(b)\bigl(q(b) - \mathbb{E}_{A \sim \pi_H}[q(A)]\bigr)$. -/
theorem hasDerivAt_expectedBanditReward_update {A : Type*} [Fintype A] [DecidableEq A]
    (q H : A → ℝ) (b : A) :
    HasDerivAt (fun u ↦ expectedBanditReward q (Function.update H b u))
      (softmaxProb H b * (q b - expectedBanditReward q H)) (H b) := by
  have hterm : ∀ a ∈ (Finset.univ : Finset A),
      HasDerivAt (fun u ↦ softmaxProb (Function.update H b u) a * q a)
        ((softmaxProb H a * ((if a = b then 1 else 0) - softmaxProb H b)) * q a) (H b) :=
    fun a ha ↦
      (ProbabilityTheory.hasDerivAt_softmax_update H ha (Finset.mem_univ b)).mul_const (q a)
  have hsum := HasDerivAt.fun_sum hterm
  have hval : ∑ a : A, (softmaxProb H a * ((if a = b then 1 else 0) - softmaxProb H b)) * q a =
      softmaxProb H b * (q b - expectedBanditReward q H) := by
    have hsplit : ∀ a : A,
        (softmaxProb H a * ((if a = b then 1 else 0) - softmaxProb H b)) * q a =
          (if a = b then softmaxProb H a * q a else 0) -
            softmaxProb H b * (softmaxProb H a * q a) := fun a ↦ by split_ifs <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b, Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum, ← expectedBanditReward_def]
    ring
  simpa only [expectedBanditReward_def, hval] using hsum

/-- Exact Sutton–Barto stochastic gradient ascent identity: for **every** scalar baseline
`rBar : ℝ`, the expected preference increment under `softmaxProb H` at coordinate `b` equals
`α * (softmaxProb H b * (q b - expectedBanditReward q H))`. -/
theorem expected_gradientBanditUpdate_sub_eq_policyGrad {A : Type*} [Fintype A] (α : ℝ)
    (q H : A → ℝ) (rBar : ℝ) (b : A) :
    ∑ a : A, softmaxProb H a * (gradientBanditUpdate α H a (q a) rBar b - H b) =
      α * (softmaxProb H b * (q b - expectedBanditReward q H)) := by
  classical
  have hne : Nonempty A := ⟨b⟩
  have hpt : ∀ a : A,
      softmaxProb H a * (gradientBanditUpdate α H a (q a) rBar b - H b) =
        (if a = b then α * (softmaxProb H a * (q a - rBar)) else 0) -
          α * softmaxProb H b * (softmaxProb H a * q a) +
          α * softmaxProb H b * rBar * softmaxProb H a := fun a ↦ by
    rw [gradientBanditUpdate_eq_add_indicator]
    by_cases hab : b = a
    · subst hab
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, ↓reduceIte]; ring
    · have hba : a ≠ b := Ne.symm hab
      simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hab), hba, ↓reduceIte]; ring
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, sum_softmaxProb H, ← expectedBanditReward_def]
  ring

/-- Policy-gradient derivative form of the expected Gradient Bandit preference increment at `b`. -/
theorem expected_gradientBanditUpdate_sub_eq_mul_deriv {A : Type*} [Fintype A] [DecidableEq A]
    (α : ℝ) (q H : A → ℝ) (rBar : ℝ) (b : A) :
    ∑ a : A, softmaxProb H a * (gradientBanditUpdate α H a (q a) rBar b - H b) =
      α * deriv (fun u ↦ expectedBanditReward q (Function.update H b u)) (H b) := by
  rw [expected_gradientBanditUpdate_sub_eq_policyGrad,
    (hasDerivAt_expectedBanditReward_update q H b).deriv]

/-- Expected Gradient Bandit preference update under the inclusive running-average reward baseline
at step `t + 1`: incorporating `q a` via `(((t : ℝ) + 1) * rBarPrev + q a) / ((t : ℝ) + 2)` yields
the exact policy gradient scaled by `((t : ℝ) + 1) / ((t : ℝ) + 2)`. -/
theorem expected_gradientBanditUpdate_inclusiveAvg_eq {A : Type*} [Fintype A] (α : ℝ)
    (q H : A → ℝ) (rBarPrev : ℝ) (t : ℕ) (b : A) :
    ∑ a : A, softmaxProb H a *
        (gradientBanditUpdate α H a (q a)
          ((((t : ℝ) + 1) * rBarPrev + q a) / ((t : ℝ) + 2)) b - H b) =
      α * (((t : ℝ) + 1) / ((t : ℝ) + 2)) *
        (softmaxProb H b * (q b - expectedBanditReward q H)) := by
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  have hscale : ∀ a : A,
      gradientBanditUpdate α H a (q a)
          ((((t : ℝ) + 1) * rBarPrev + q a) / ((t : ℝ) + 2)) b =
        gradientBanditUpdate (α * (((t : ℝ) + 1) / ((t : ℝ) + 2))) H a (q a) rBarPrev b :=
    fun a ↦ by
      simp only [gradientBanditUpdate_eq_add_indicator]; congr 1; field_simp [ht2]; ring
  simp_rw [hscale]
  exact expected_gradientBanditUpdate_sub_eq_policyGrad
    (α * (((t : ℝ) + 1) / ((t : ℝ) + 2))) q H rBarPrev b

/-! ### 6. Non-Degenerate Three-Action Benchmark Witness -/

/-- Non-degenerate three-action witness on `Fin 3` with non-constant preferences `H = ![0, 1, -1]`,
non-constant action values `q = ![1, 4, 2]`, and step size `α = 1 / 2`, simultaneously verifying
sum conservation, strict probability increase on `aChosen = 1` (and decrease on `0`), and exact
stochastic policy gradient equality with strictly positive ascent at action `1`. -/
theorem gradientBandit_fin3_nondegenerate_witness :
    let H : Fin 3 → ℝ := ![0, 1, -1]
    let q : Fin 3 → ℝ := ![1, 4, 2]
    let α : ℝ := 1 / 2
    H 0 ≠ H 1 ∧ q 0 ≠ q 1 ∧
      (∀ (aChosen : Fin 3) (r rBar : ℝ),
        ∑ a : Fin 3, gradientBanditUpdate α H aChosen r rBar a = 0) ∧
      softmaxProb H 1 < softmaxProb (gradientBanditUpdate α H 1 (q 1) 2) 1 ∧
      softmaxProb (gradientBanditUpdate α H 1 (q 1) 2) 0 < softmaxProb H 0 ∧
      (∀ (rBar : ℝ) (b : Fin 3),
        ∑ a : Fin 3, softmaxProb H a * (gradientBanditUpdate α H a (q a) rBar b - H b) =
          α * (softmaxProb H b * (q b - expectedBanditReward q H))) ∧
      0 < α * (softmaxProb H 1 * (q 1 - expectedBanditReward q H)) := by
  dsimp only
  set H : Fin 3 → ℝ := ![0, 1, -1]
  set q : Fin 3 → ℝ := ![1, 4, 2]
  have hH_sum : ∑ a : Fin 3, H a = 0 := by rw [Fin.sum_univ_three]; norm_num [H]
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1_gt : (2 : ℝ) < q 1 := by norm_num [q]
  have hdom0 : ∀ b : Fin 3, b ≠ 1 → H b ≤ H 0 := by
    intro b hb
    fin_cases b
    · exact le_rfl
    · exact (hb rfl).elim
    · norm_num [H]
  have hexp_lt : expectedBanditReward q H < q 1 := by
    have hsum1 : softmaxProb H 0 + softmaxProb H 1 + softmaxProb H 2 = 1 := by
      simpa only [Fin.sum_univ_three, add_assoc] using sum_softmaxProb H
    have hq0 : q 0 = 1 := rfl
    have hq1 : q 1 = 4 := rfl
    have hq2 : q 2 = 2 := rfl
    rw [expectedBanditReward_def, Fin.sum_univ_three, hq0, hq1, hq2]
    linarith [softmaxProb_pos H 0, softmaxProb_pos H 2]
  refine ⟨by norm_num [H], by norm_num [q], fun aChosen r rBar ↦ ?_,
    (softmaxProb_lt_gradientBanditUpdate_self_iff hα H 1 (q 1) 2).mpr hq1_gt,
    softmaxProb_gradientBanditUpdate_lt_of_ne hα H hq1_gt (by decide) hdom0,
    fun rBar b ↦ expected_gradientBanditUpdate_sub_eq_policyGrad (1 / 2) q H rBar b,
    mul_pos hα (mul_pos (softmaxProb_pos H 1) (sub_pos.mpr hexp_lt))⟩
  rw [sum_gradientBanditUpdate, hH_sum]

end GradientBandit

end Papers.arxiv_2405_20500.Optimization

end
end
