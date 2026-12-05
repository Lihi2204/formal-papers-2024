module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v1), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Geometry of Action Space, Reward Transformations, and Affine Equivalence

Geometric representation of finite discounted MDPs in $\mathbb{R}^{\mathrm{Option}\ \mathcal{S}}$,
hyperplane characterizations of policy evaluation and optimal policies, reward transformations
$\mathcal{L}_s^\delta$ and $\mathcal{L}^\Delta$, normal MDPs, affine equivalence, and the
two-state geometric example from *MDP Geometry, Normalization and Reward Balancing Solvers*
(`arXiv:2407.06712v1`), proved under standard Lean axioms.

## Main declarations

* `actionVec`, `policyVec`, `selfLoopVec`, `InDesignatedZone`: action and policy vectors in
  $\mathbb{R}^{\mathrm{Option}\ S}$, self-loop boundary lines $L_s$, and state-wise designated
  polytope zones (`actionVec_dotProduct_policyVec_apply_self`, `actionVec_mem_designatedZone`).
* `linearIndependent_actionVec_policy`, `forall_dotProduct_actionVec_eq_zero_iff`,
  `div_none_eq_policyVal_of_orthogonal_actionVec`, `policyVal_eq_div_of_selfLoopVec_mem_span`:
  policy hyperplane $\mathcal{H}^\pi$ characterization and self-loop value recovery.
* `exists_optimal_policy_iff_exists_supporting_normal`: supporting-hyperplane characterization
  of stationary optimal policies.
* `transformRewardSingle`, `transformReward`, `actionSpaceShear`, `actionSpaceTransform`,
  `advantage_transformReward`, `IsNormalMDP`, `normalizeRewards`: reward transformations
  $\mathcal{L}_s^\delta$ and $\mathcal{L}^\Delta$, advantage preservation, and MDP normalization.
* `AffineEquivalent`, `iterate_optBellmanOp_transformReward`,
  `norm_optBellmanOp_le_mul_norm_of_isNormalMDP`: affine equivalence of MDPs, invariance of
  Value Iteration dynamics, and contraction properties of normal MDPs.
* `ExampleAction`, `exampleSt`, `exampleReward`, `examplePMF`, `exampleGamma`,
  `example_actionVec_eq`: concrete 2-state, 6-action geometric example.

## Source correspondence

* Section 3 (`main.tex`, lines 202–267): `actionVec`, `policyVec`,
  Proposition 3.1 (`pro:orthogonal_action_policy`, `actionVec_dotProduct_policyVec_apply_self`),
  designated zones (`equ:designated_zone`, `InDesignatedZone`, `actionVec_mem_designatedZone`),
  Proposition 3.2 (`pro:policy_eval`, `linearIndependent_actionVec_policy`,
  `forall_dotProduct_actionVec_eq_zero_iff`, `div_none_eq_policyVal_of_orthogonal_actionVec`),
  and Theorem 3.3 (`thm:selfloop_values`, `policyVal_eq_div_of_selfLoopVec_mem_span`).
* Section 3.1 (lines 269–292): Theorem 3.4 (`thm:opt_policy_hplane`,
  `exists_optimal_policy_iff_exists_supporting_normal`).
* Section 3.2 and Appendix B.1 (lines 296–354, 654–666): $\mathcal{L}_s^\delta$
  (`transformRewardSingle`), $\mathcal{L}^\Delta$ (`transformReward`), Theorem 3.5
  (`thm:adv_preservation`, `advantageVal_transformReward`, `advantage_transformReward`,
  `advantage_transformRewardSingle`), and Definition 3.6 (`IsNormalMDP`, `normalizeRewards`,
  `isNormalMDP_normalizeRewards`).
* Appendix A.1 (`ssec:geom_example`, lines 564–599): 2-state, 6-action geometric example
  (`ExampleAction`, `example_actionVec_eq`, `example_actionVec_sum_eq`,
  `example_actionVec_mem_designatedZone`).
* Appendix A.2 (Definition A.1, lines 600–619) and Appendix A.4 (`ssec:vi_dynamics`,
  lines 632–651): `AffineEquivalent` (`equivalence_affineEquivalent`,
  `iterate_optBellmanOp_transformReward`, `viError_iterate_transformReward`,
  `viStepDiff_iterate_transformReward`) and normal-MDP Value Iteration dynamics
  (`optBellmanOp_nonneg_of_isNormalMDP`, `optBellmanOp_pos_of_isNormalMDP`,
  `norm_optBellmanOp_lt_norm_of_isNormalMDP`, `advantageVal_le_neg_one_sub_mul_of_isNormalMDP`).
-/

@[expose] public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Action Vectors, Policy Vectors, and Designated Zones -/

section ActionSpaceDefs

private lemma option_dotProduct {S : Type*} [Fintype S] (u v : Option S → ℝ) :
    u ⬝ᵥ v = u none * v none + ∑ s : S, u (some s) * v (some s) := by simp [dotProduct]

variable {S A : Type*}

/-- Action vector $a^+ \in \mathbb{R}^{\mathrm{Option}\ S}$ with `none` coordinate $r(a)$ and
`some s` coordinate $\gamma P(s \mid a) - \mathbf{1}_{\mathrm{st}(a) = s}$. -/
noncomputable def actionVec (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ : ℝ) (a : A) :
    Option S → ℝ := by
  classical exact fun x ↦ match x with
    | none => r a | some s => γ * (P a s).toReal - if st a = s then 1 else 0

@[simp, grind =] lemma actionVec_none (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ : ℝ)
    (a : A) : actionVec st P r γ a none = r a := by classical exact rfl
@[simp, grind =] lemma actionVec_some_self (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ : ℝ)
    {a : A} {s : S} (h : st a = s) :
    actionVec st P r γ a (some s) = γ * (P a s).toReal - 1 := by classical simp [actionVec, h]
@[simp, grind =] lemma actionVec_some_ne (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ : ℝ)
    {a : A} {s : S} (h : st a ≠ s) :
    actionVec st P r γ a (some s) = γ * (P a s).toReal := by classical simp [actionVec, h]
lemma actionVec_some_eq_ite [DecidableEq S] (st : A → S) (P : A → PMF S) (r : A → ℝ) (γ : ℝ)
    (a : A) (s : S) :
    actionVec st P r γ a (some s) = γ * (P a s).toReal - if st a = s then 1 else 0 := by
  by_cases h : st a = s <;> simp [h]

private lemma sum_actionVec_some_mul [Fintype S] (st : A → S) (P : A → PMF S) (r : A → ℝ)
    (γ : ℝ) (a : A) (w : S → ℝ) :
    ∑ s : S, actionVec st P r γ a (some s) * w s =
      γ * ∑ s : S, (P a s).toReal * w s - w (st a) := by
  classical
  simp [actionVec_some_eq_ite, sub_mul, ite_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_assoc]

/-- Policy (or pseudo-policy) vector $v_+ \in \mathbb{R}^{\mathrm{Option}\ S}$. -/
def policyVec (v : S → ℝ) : Option S → ℝ | none => 1 | some s => v s

@[simp, grind =] lemma policyVec_none (v : S → ℝ) : policyVec v none = 1 := rfl
@[simp, grind =] lemma policyVec_some (v : S → ℝ) (s : S) : policyVec v (some s) = v s := rfl

/-- Point on the self-loop line $L_s$ with reward $r_0$ and $s$-coordinate $\gamma - 1$. -/
noncomputable def selfLoopVec (γ : ℝ) (s : S) (r₀ : ℝ) : Option S → ℝ := by
  classical exact fun x ↦ match x with | none => r₀ | some s' => if s' = s then γ - 1 else 0

@[simp, grind =] lemma selfLoopVec_none (γ : ℝ) (s : S) (r₀ : ℝ) :
    selfLoopVec γ s r₀ none = r₀ := by classical exact rfl
@[simp, grind =] lemma selfLoopVec_some_self (γ : ℝ) (s : S) (r₀ : ℝ) :
    selfLoopVec γ s r₀ (some s) = γ - 1 := by classical simp [selfLoopVec]
@[simp, grind =] lemma selfLoopVec_some_ne (γ : ℝ) {s s' : S} (h : s' ≠ s) (r₀ : ℝ) :
    selfLoopVec γ s r₀ (some s') = 0 := by classical simp [selfLoopVec, h]

/-- An action at state $s$ with deterministic self-loop transition `PMF.pure s` has action
vector equal to `selfLoopVec γ s (r a)`. -/
theorem actionVec_eq_selfLoopVec (st : A → S) (P : A → PMF S) (r : A → ℝ) {a : A} {s : S}
    (γ : ℝ) (hst : st a = s) (hP : P a = PMF.pure s) :
    actionVec st P r γ a = selfLoopVec γ s (r a) := by
  ext x; cases x with
  | none => simp
  | some s' =>
    by_cases h : s' = s
    · subst h; simp [hst, hP]
    · simp [hst, hP, h, Ne.symm h]

end ActionSpaceDefs

section ActionPolicyAndZones

variable {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- The dot product of `actionVec` and `policyVec v` equals the action advantage
`advantageVal P r st γ a v`. -/
theorem actionVec_dotProduct_policyVec (γ : ℝ) (a : A) (v : S → ℝ) :
    actionVec st P r γ a ⬝ᵥ policyVec v = advantageVal P r st γ a v := by
  rw [option_dotProduct, actionVec_none, policyVec_none, mul_one, advantageVal_def]
  simp only [policyVec_some, sum_actionVec_some_mul]; ring

/-- For every state $s$, the action vector of $\pi(s)$ is orthogonal to the policy vector
of $V^\pi$. -/
theorem actionVec_dotProduct_policyVec_apply_self {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) (s : S) :
    actionVec st P r γ (π s) ⬝ᵥ policyVec (policyVal P r hγ₀ hγ₁ π) = 0 := by
  rw [actionVec_dotProduct_policyVec, ← advantage_def, advantage_apply_self]

/-- Designated polytope zone of vectors in $\mathbb{R}^{\mathrm{Option}\ S}$ whose state
coordinates sum to $\gamma - 1$, are negative at $s$, and are nonnegative elsewhere. -/
def InDesignatedZone (γ : ℝ) (s : S) (c : Option S → ℝ) : Prop :=
  (∑ s' : S, c (some s') = γ - 1) ∧ (∀ s' : S, s' ≠ s → 0 ≤ c (some s')) ∧ c (some s) < 0

@[simp, grind =] lemma inDesignatedZone_iff (γ : ℝ) (s : S) (c : Option S → ℝ) :
    InDesignatedZone γ s c ↔ (∑ s' : S, c (some s') = γ - 1) ∧
      (∀ s' : S, s' ≠ s → 0 ≤ c (some s')) ∧ c (some s) < 0 := Iff.rfl

/-- The state coordinates `some s'` of any action vector sum to $\gamma - 1$. -/
theorem sum_actionVec_some_eq (γ : ℝ) (a : A) :
    ∑ s' : S, actionVec st P r γ a (some s') = γ - 1 := by
  simpa [PMF.sum_toReal_eq_one] using sum_actionVec_some_mul st P r γ a (fun _ ↦ 1)

/-- When $0 \le \gamma < 1$, the action vector of $a$ belongs to the designated zone of its
state `st a`. -/
theorem actionVec_mem_designatedZone {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : A) :
    InDesignatedZone γ (st a) (actionVec st P r γ a) := by
  refine ⟨sum_actionVec_some_eq P r γ a, fun s' hs' ↦ ?_, ?_⟩
  · rw [actionVec_some_ne st P r γ hs'.symm]; exact mul_nonneg hγ₀ ENNReal.toReal_nonneg
  · rw [actionVec_some_self st P r γ rfl, sub_neg]
    have hp1 : (P a (st a)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P a) (st a))
    exact (mul_le_mul_of_nonneg_left hp1 hγ₀).trans_lt (by simpa using hγ₁)

/-- Designated zones for distinct states are disjoint: a vector belonging to the designated
zones of $s_1$ and $s_2$ satisfies $s_1 = s_2$. -/
theorem eq_of_inDesignatedZone {γ : ℝ} {s₁ s₂ : S} {c : Option S → ℝ}
    (h₁ : InDesignatedZone γ s₁ c) (h₂ : InDesignatedZone γ s₂ c) : s₁ = s₂ := by
  by_contra hne; exact (h₁.2.1 s₂ (Ne.symm hne)).not_gt h₂.2.2

end ActionPolicyAndZones

/-! ### 2. Policy Hyperplane Evaluation and Self-Loop Recovery -/

section PolicyEvaluationGeometry

variable {S A : Type*} {st : A → S} (P : A → PMF S) (r : A → ℝ)

private lemma actionVec_policy_some_eq_neg_matrix [DecidableEq S] (γ : ℝ) (π : Policy st)
    (s s' : S) :
    actionVec st P r γ (π s) (some s') = -(1 - γ • policyTransitionMatrix P π) s s' := by
  rw [actionVec_some_eq_ite, π.apply_st s]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    policyTransitionMatrix_apply]; split_ifs <;> ring

private lemma sum_smul_actionVec_some [Fintype S] [DecidableEq S] (γ : ℝ) (π : Policy st)
    (l : S → ℝ) (s' : S) :
    (∑ s : S, l s • actionVec st P r γ (π s)) (some s') =
      -((1 - γ • policyTransitionMatrix P π)ᵀ *ᵥ l) s' := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [actionVec_policy_some_eq_neg_matrix]; ring

private lemma isUnit_transpose_one_sub_smul [Fintype S] [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy st) : IsUnit (1 - γ • policyTransitionMatrix P π)ᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <|
    Matrix.det_transpose (1 - γ • policyTransitionMatrix P π) ▸
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_policyTransitionMatrix P hγ₀ hγ₁ π)

private lemma linearComb_eq_of_dotProduct_eq_zero [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) (c : Option S → ℝ) (hc : ∀ s : S, actionVec st P r γ (π s) ⬝ᵥ c = 0) :
    c = c none • policyVec (policyVal P r hγ₀ hγ₁ π) := by
  classical
  let M : Matrix S S ℝ := 1 - γ • policyTransitionMatrix P π
  have hMc : M *ᵥ (fun s' ↦ c (some s')) = c none • policyReward r π := by
    ext s; have hs := hc s; rw [option_dotProduct, actionVec_none] at hs
    have hmul : (M *ᵥ (fun s' ↦ c (some s'))) s =
        -∑ s' : S, actionVec st P r γ (π s) (some s') * c (some s') := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ by
        rw [actionVec_policy_some_eq_neg_matrix]; change M s s' * _ = -(-(M s s') * _); ring
    rw [hmul, Pi.smul_apply, smul_eq_mul, policyReward_apply]; linarith
  have hMv : M *ᵥ (c none • policyVal P r hγ₀ hγ₁ π) = c none • policyReward r π := by
    rw [Matrix.mulVec_smul, one_sub_smul_policyTransitionMatrix_mulVec_policyVal]
  have htail := (Matrix.mulVec_injective_iff_isUnit.mpr
    (isUnit_one_sub_smul_policyTransitionMatrix P hγ₀ hγ₁ π)) (hMc.trans hMv.symm)
  ext x; cases x with | none => simp | some s => simpa using congr_fun htail s

/-- The action vectors $\{(\pi(s))^+ \mid s \in S\}$ of any policy $\pi$ are linearly
independent. -/
theorem linearIndependent_actionVec_policy [Finite S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) : LinearIndependent ℝ (fun s : S ↦ actionVec st P r γ (π s)) := by
  cases nonempty_fintype S
  classical
  rw [Fintype.linearIndependent_iff]; intro l hl s
  have hMt : (1 - γ • policyTransitionMatrix P π)ᵀ *ᵥ l = 0 := by
    ext s'; have hpt := congr_fun hl (some s')
    rw [sum_smul_actionVec_some, Pi.zero_apply] at hpt; rw [Pi.zero_apply]; linarith
  have hl0 : l = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr
    (isUnit_transpose_one_sub_smul P hγ₀ hγ₁ π)) (by rw [hMt, Matrix.mulVec_zero])
  rw [hl0, Pi.zero_apply]

/-- The linear span of the policy action vectors $\{(\pi(s))^+ \mid s \in S\}$ has dimension
$|S|$. -/
theorem finrank_span_actionVec_policy [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun s : S ↦ actionVec st P r γ (π s))) =
      Fintype.card S :=
  finrank_span_eq_card (linearIndependent_actionVec_policy P r hγ₀ hγ₁ π)

/-- The ambient action space `Option S → ℝ` has dimension $|S| + 1$. -/
theorem finrank_actionSpace [Fintype S] :
    Module.finrank ℝ (Option S → ℝ) = Fintype.card S + 1 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option]

/-- A vector lies in the linear span of $\{(\pi(s))^+ \mid s \in S\}$ if and only if it is
orthogonal to `policyVec (policyVal P r hγ₀ hγ₁ π)`. -/
theorem mem_span_actionVec_policy_iff_dotProduct_eq_zero [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy st) (x : Option S → ℝ) :
    x ∈ Submodule.span ℝ (Set.range fun s : S ↦ actionVec st P r γ (π s)) ↔
      x ⬝ᵥ policyVec (policyVal P r hγ₀ hγ₁ π) = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨s, rfl⟩ := h; exact actionVec_dotProduct_policyVec_apply_self P r hγ₀ hγ₁ π s
    | zero => simp | add _ _ _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [smul_dotProduct, h, smul_eq_mul, mul_zero]
  · classical
    obtain ⟨l, hMt⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      (isUnit_transpose_one_sub_smul P hγ₀ hγ₁ π)) (-fun s' ↦ x (some s'))
    let y : Option S → ℝ := ∑ s : S, l s • actionVec st P r γ (π s)
    have hy_mem : y ∈ Submodule.span ℝ (Set.range fun s : S ↦ actionVec st P r γ (π s)) :=
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    have hy_dot : y ⬝ᵥ policyVec (policyVal P r hγ₀ hγ₁ π) = 0 := by
      simp [y, sum_dotProduct, smul_dotProduct, actionVec_dotProduct_policyVec_apply_self]
    have hy_tail : ∀ s' : S, y (some s') = x (some s') := fun s' ↦ by
      have hsum := sum_smul_actionVec_some P r γ π l s'
      change y (some s') = -((1 - γ • policyTransitionMatrix P π)ᵀ *ᵥ l) s' at hsum
      rw [hsum, congr_fun hMt s', Pi.neg_apply, neg_neg]
    have hy_none : y none = x none := by
      rw [option_dotProduct, policyVec_none, mul_one] at hx hy_dot
      simp only [hy_tail] at hy_dot; linarith
    rwa [show y = x from by ext z; cases z <;> [exact hy_none; exact hy_tail _]] at hy_mem

/-- A vector in $\mathbb{R}^{\mathrm{Option}\ S}$ is orthogonal to every policy action vector
$(\pi(s))^+$ if and only if it is a scalar multiple of the policy vector $V^\pi_+$. -/
theorem forall_dotProduct_actionVec_eq_zero_iff [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) (c : Option S → ℝ) :
    (∀ s : S, actionVec st P r γ (π s) ⬝ᵥ c = 0) ↔
      ∃ k : ℝ, c = k • policyVec (policyVal P r hγ₀ hγ₁ π) :=
  ⟨fun hc ↦ ⟨c none, linearComb_eq_of_dotProduct_eq_zero P r hγ₀ hγ₁ π c hc⟩,
    fun ⟨k, hk⟩ s ↦ by rw [hk, dotProduct_smul, actionVec_dotProduct_policyVec_apply_self,
      smul_eq_mul, mul_zero]⟩

/-- Any nonzero vector $c$ orthogonal to all policy action vectors $(\pi(s))^+$ has nonzero
`none` coordinate and recovers $V^\pi(s) = c(\mathrm{some}\ s) / c(\mathrm{none})$. -/
theorem div_none_eq_policyVal_of_orthogonal_actionVec [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy st) {c : Option S → ℝ} (hc₀ : c ≠ 0)
    (hc : ∀ s : S, actionVec st P r γ (π s) ⬝ᵥ c = 0) :
    c none ≠ 0 ∧ (fun s : S ↦ c (some s) / c none) = policyVal P r hγ₀ hγ₁ π := by
  have hcol := linearComb_eq_of_dotProduct_eq_zero P r hγ₀ hγ₁ π c hc
  have hnone : c none ≠ 0 := fun h ↦ hc₀ (by rwa [h, zero_smul] at hcol)
  refine ⟨hnone, funext fun s ↦ ?_⟩
  have hs := congr_fun hcol (some s)
  simp only [Pi.smul_apply, smul_eq_mul, policyVec_some] at hs
  rw [hs, mul_div_cancel_left₀ _ hnone]

/-- Dot product of `selfLoopVec γ s r₀` with `policyVec v` equals $r_0 + (\gamma - 1) v(s)$. -/
theorem selfLoopVec_dotProduct_policyVec [Fintype S] (γ : ℝ) (s : S) (r₀ : ℝ) (v : S → ℝ) :
    selfLoopVec γ s r₀ ⬝ᵥ policyVec v = r₀ + (γ - 1) * v s := by
  classical
  rw [option_dotProduct, selfLoopVec_none, policyVec_none, mul_one, Finset.sum_eq_single s
    (fun s' _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- The self-loop vector `selfLoopVec γ s r₀` lies in the policy hyperplane of $\pi$ if and only
if $r_0 = (1 - \gamma) V^\pi(s)$. -/
theorem selfLoopVec_mem_span_iff [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st)
    (s : S) (r₀ : ℝ) :
    selfLoopVec γ s r₀ ∈ Submodule.span ℝ (Set.range fun s' : S ↦ actionVec st P r γ (π s')) ↔
      r₀ = (1 - γ) * policyVal P r hγ₀ hγ₁ π s := by
  rw [mem_span_actionVec_policy_iff_dotProduct_eq_zero P r hγ₀ hγ₁ π _,
    selfLoopVec_dotProduct_policyVec]; constructor <;> intro h <;> linarith

/-- Each self-loop line $L_s$ intersects the policy hyperplane of $\pi$ at a unique reward
coordinate $r_0$. -/
theorem existsUnique_selfLoopVec_mem_span [Finite S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) (s : S) :
    ∃! r₀ : ℝ, selfLoopVec γ s r₀ ∈
      Submodule.span ℝ (Set.range fun s' : S ↦ actionVec st P r γ (π s')) := by
  cases nonempty_fintype S
  exact ⟨_, (selfLoopVec_mem_span_iff P r hγ₀ hγ₁ π s _).mpr rfl,
    fun _ hr₀ ↦ (selfLoopVec_mem_span_iff P r hγ₀ hγ₁ π s _).mp hr₀⟩

/-- If `selfLoopVec γ s r₀` lies in the span of $\{(\pi(s'))^+ \mid s' \in S\}$, then
$V^\pi(s) = r_0 / (1 - \gamma)$. -/
theorem policyVal_eq_div_of_selfLoopVec_mem_span [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) {s : S} {r₀ : ℝ}
    (hr : selfLoopVec γ s r₀ ∈
      Submodule.span ℝ (Set.range fun s' : S ↦ actionVec st P r γ (π s'))) :
    policyVal P r hγ₀ hγ₁ π s = r₀ / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hr₀ := (selfLoopVec_mem_span_iff P r hγ₀ hγ₁ π s r₀).mp hr; field_simp [h1γ]; linarith

end PolicyEvaluationGeometry

/-! ### 3. Optimal Policy Hyperplane Characterization -/

section OptimalPolicyHyperplane

variable {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- A policy $\pi$ is optimal if and only if every action vector has nonpositive dot product
with `policyVec (policyVal P r hγ₀ hγ₁ π)`. -/
theorem isOptimalPolicy_iff_actionVec_dotProduct_nonpos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔
      ∀ a : A, actionVec st P r γ a ⬝ᵥ policyVec (policyVal P r hγ₀ hγ₁ π) ≤ 0 := by
  simp only [isOptimalPolicy_iff_forall_advantage_nonpos, actionVec_dotProduct_policyVec,
    advantage_def]

/-- A vector $c$ with $c(\mathrm{none}) > 0$ that is nonpositive on all action vectors and
orthogonal to $(\pi(s))^+$ for all $s$ certifies optimality of $\pi$ and scales $V^\pi_+$. -/
theorem isOptimalPolicy_and_normal_of_supporting_hyperplane {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : Option S → ℝ} (hc₀ : 0 < c none) (hle : ∀ a : A, actionVec st P r γ a ⬝ᵥ c ≤ 0)
    {π : Policy st} (hinc : ∀ s : S, actionVec st P r γ (π s) ⬝ᵥ c = 0) :
    IsOptimalPolicy P r hγ₀ hγ₁ π ∧ c = c none • policyVec (policyVal P r hγ₀ hγ₁ π) := by
  let v : S → ℝ := fun s ↦ c (some s) / c none
  have hc_eq : c = c none • policyVec v := by
    ext x; cases x with | none => simp | some s => simp [v, mul_div_cancel₀ _ hc₀.ne']
  have hbell : policyBellman P r γ π v = v := by
    ext s; have hs := hinc s
    rw [hc_eq, dotProduct_smul, actionVec_dotProduct_policyVec, smul_eq_mul] at hs
    have hadv : advantageVal P r st γ (π s) v = 0 := (mul_eq_zero.mp hs).resolve_left hc₀.ne'
    rw [advantageVal_def, π.apply_st s] at hadv; rw [policyBellman_apply]; linarith
  have hcol : c = c none • policyVec (policyVal P r hγ₀ hγ₁ π) := by
    rwa [← policyVal_unique P r hγ₀ hγ₁ π hbell]
  refine ⟨?_, hcol⟩; rw [isOptimalPolicy_iff_actionVec_dotProduct_nonpos]
  intro a; have ha := hle a; rw [hcol, dotProduct_smul, smul_eq_mul] at ha
  exact nonpos_of_mul_nonpos_right ha hc₀

/-- Existence of an optimal policy is equivalent to existence of a vector $c$ with `c none = 1`
nonpositive on all action vectors and orthogonal to at least one action per state. -/
theorem exists_optimal_policy_iff_exists_supporting_normal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∃ π : Policy st, IsOptimalPolicy P r hγ₀ hγ₁ π) ↔
      ∃ c : Option S → ℝ, c none = 1 ∧
        (∀ s : S, ∃ a : A, st a = s ∧ actionVec st P r γ a ⬝ᵥ c = 0) ∧
        (∀ a : A, actionVec st P r γ a ⬝ᵥ c ≤ 0) := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨policyVec (policyVal P r hγ₀ hγ₁ π), rfl,
      fun s ↦ ⟨π s, π.apply_st s, actionVec_dotProduct_policyVec_apply_self P r hγ₀ hγ₁ π s⟩,
      (isOptimalPolicy_iff_actionVec_dotProduct_nonpos P r hγ₀ hγ₁ π).mp hπ⟩
  · rintro ⟨c, hc1, hinc, hle⟩; classical
    let π : Policy st := ⟨fun s ↦ (hinc s).choose, fun s ↦ (hinc s).choose_spec.1⟩
    exact ⟨π, (isOptimalPolicy_and_normal_of_supporting_hyperplane P r hγ₀ hγ₁
      (hc1 ▸ zero_lt_one) hle (fun s ↦ (hinc s).choose_spec.2)).1⟩

/-- In a finite MDP with surjective state assignment and $0 \le \gamma < 1$, a normalized
supporting normal vector $c$ with `c none = 1` exists. -/
theorem exists_supporting_normal_of_surjective [Finite A] (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ c : Option S → ℝ, c none = 1 ∧
      (∀ s : S, ∃ a : A, st a = s ∧ actionVec st P r γ a ⬝ᵥ c = 0) ∧
      (∀ a : A, actionVec st P r γ a ⬝ᵥ c ≤ 0) := by
  cases nonempty_fintype A; rw [← exists_optimal_policy_iff_exists_supporting_normal P r hγ₀ hγ₁]
  obtain ⟨π, hπ, -⟩ := exists_optimal_policy P r hst hγ₀ hγ₁; exact ⟨π, hπ⟩

end OptimalPolicyHyperplane

/-! ### 4. Reward Transformations, Advantage Preservation, and Normal MDPs -/

section RewardTransformations

variable {S A : Type*}

/-- Single-state reward transformation $\mathcal{L}_{s_0}^\delta$. -/
noncomputable def transformRewardSingle (st : A → S) (P : A → PMF S) (γ : ℝ) (s₀ : S) (δ : ℝ)
    (r : A → ℝ) (a : A) : ℝ := by
  classical exact r a - δ * (γ * (P a s₀).toReal - if st a = s₀ then 1 else 0)

@[simp, grind =] lemma transformRewardSingle_apply_self (st : A → S) (P : A → PMF S) (γ : ℝ)
    {s₀ : S} (δ : ℝ) (r : A → ℝ) {a : A} (h : st a = s₀) :
    transformRewardSingle st P γ s₀ δ r a = r a - δ * (γ * (P a s₀).toReal - 1) := by
  classical simp [transformRewardSingle, h]
@[simp, grind =] lemma transformRewardSingle_apply_ne (st : A → S) (P : A → PMF S) (γ : ℝ)
    {s₀ : S} (δ : ℝ) (r : A → ℝ) {a : A} (h : st a ≠ s₀) :
    transformRewardSingle st P γ s₀ δ r a = r a - δ * (γ * (P a s₀).toReal) := by
  classical simp [transformRewardSingle, h]
lemma transformRewardSingle_eq_sub_mul_actionVec (st : A → S) (P : A → PMF S) (γ : ℝ) (s₀ : S)
    (δ : ℝ) (r : A → ℝ) (a : A) :
    transformRewardSingle st P γ s₀ δ r a = r a - δ * actionVec st P r γ a (some s₀) := by
  by_cases h : st a = s₀ <;> simp [h]
@[simp] lemma transformRewardSingle_zero (st : A → S) (P : A → PMF S) (γ : ℝ) (s₀ : S)
    (r : A → ℝ) : transformRewardSingle st P γ s₀ 0 r = r := by
  ext a; by_cases h : st a = s₀ <;> simp [h]
/-- Composing single-state reward transformations at the same state $s_0$ adds their shifts
$\delta_1$ and $\delta_2$. -/
theorem transformRewardSingle_add (st : A → S) (P : A → PMF S) (γ : ℝ) (s₀ : S) (δ₁ δ₂ : ℝ)
    (r : A → ℝ) :
    transformRewardSingle st P γ s₀ δ₁ (transformRewardSingle st P γ s₀ δ₂ r) =
      transformRewardSingle st P γ s₀ (δ₁ + δ₂) r := by
  ext a; by_cases h : st a = s₀ <;> simp [h] <;> ring

/-- Single-state reward transformations at arbitrary states $s_1$ and $s_2$ commute. -/
theorem transformRewardSingle_comm (st : A → S) (P : A → PMF S) (γ : ℝ) (s₁ s₂ : S)
    (δ₁ δ₂ : ℝ) (r : A → ℝ) :
    transformRewardSingle st P γ s₁ δ₁ (transformRewardSingle st P γ s₂ δ₂ r) =
      transformRewardSingle st P γ s₂ δ₂ (transformRewardSingle st P γ s₁ δ₁ r) := by
  ext a; classical simp only [transformRewardSingle]; ring

/-- Multi-state reward transformation $\mathcal{L}^\Delta$. -/
noncomputable def transformReward [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ) (Δ : S → ℝ)
    (r : A → ℝ) (a : A) : ℝ :=
  r a - (γ * ∑ s' : S, (P a s').toReal * Δ s' - Δ (st a))

lemma transformReward_def [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ) (Δ : S → ℝ)
    (r : A → ℝ) : transformReward st P γ Δ r =
      fun a ↦ r a - (γ * ∑ s' : S, (P a s').toReal * Δ s' - Δ (st a)) := rfl
@[simp, grind =] lemma transformReward_apply [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ)
    (Δ : S → ℝ) (r : A → ℝ) (a : A) :
    transformReward st P γ Δ r a = r a - (γ * ∑ s' : S, (P a s').toReal * Δ s' - Δ (st a)) := rfl
lemma transformRewardSingle_eq_transformReward [Fintype S] [DecidableEq S] (st : A → S)
    (P : A → PMF S) (γ : ℝ) (s₀ : S) (δ : ℝ) (r : A → ℝ) :
    transformRewardSingle st P γ s₀ δ r =
      transformReward st P γ (fun s ↦ if s = s₀ then δ else 0) r := by
  ext a
  have hsum : ∑ s' : S, (P a s').toReal * (if s' = s₀ then δ else 0) = (P a s₀).toReal * δ := by
    rw [Finset.sum_eq_single s₀ (fun _ _ h ↦ by simp [h])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rw [transformReward_apply, hsum]; by_cases h : st a = s₀ <;> simp [h] <;> ring
@[simp] lemma transformReward_zero [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ)
    (r : A → ℝ) : transformReward st P γ 0 r = r := by ext a; simp

/-- Composing multi-state reward transformations $\mathcal{L}^{\Delta_1}$ and
$\mathcal{L}^{\Delta_2}$ equals $\mathcal{L}^{\Delta_1 + \Delta_2}$. -/
theorem transformReward_add [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ) (Δ₁ Δ₂ : S → ℝ)
    (r : A → ℝ) :
    transformReward st P γ Δ₁ (transformReward st P γ Δ₂ r) =
      transformReward st P γ (Δ₁ + Δ₂) r := by
  ext a; simp only [transformReward_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Multi-state reward transformations $\mathcal{L}^{\Delta_1}$ and $\mathcal{L}^{\Delta_2}$
commute. -/
theorem transformReward_comm [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ) (Δ₁ Δ₂ : S → ℝ)
    (r : A → ℝ) :
    transformReward st P γ Δ₁ (transformReward st P γ Δ₂ r) =
      transformReward st P γ Δ₂ (transformReward st P γ Δ₁ r) := by
  rw [transformReward_add, transformReward_add, add_comm]

/-- Applying $\mathcal{L}^{-\Delta}$ inverts the multi-state reward transformation
$\mathcal{L}^\Delta$. -/
theorem transformReward_neg_add [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ) (Δ : S → ℝ)
    (r : A → ℝ) : transformReward st P γ (-Δ) (transformReward st P γ Δ r) = r := by
  rw [transformReward_add, neg_add_cancel, transformReward_zero]

private lemma sum_mul_actionVec_some [Fintype S] (st : A → S) (P : A → PMF S) (r : A → ℝ)
    (γ : ℝ) (Δ : S → ℝ) (a : A) :
    ∑ s : S, Δ s * actionVec st P r γ a (some s) =
      γ * ∑ s' : S, (P a s').toReal * Δ s' - Δ (st a) := by
  rw [← sum_actionVec_some_mul st P r γ a Δ]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Folding single-state transformations $\mathcal{L}_s^{\Delta(s)}$ over a duplicate-free list
covering $S$ equals $\mathcal{L}^\Delta$. -/
theorem foldr_transformRewardSingle_eq_transformReward [Fintype S] (st : A → S) (P : A → PMF S)
    (γ : ℝ) (Δ : S → ℝ) (r : A → ℝ) (l : List S) (hl : l.Nodup) (hcov : ∀ s : S, s ∈ l) :
    l.foldr (fun s r' ↦ transformRewardSingle st P γ s (Δ s) r') r =
      transformReward st P γ Δ r := by
  classical
  have hfold : ∀ (a : A) (l' : List S),
      l'.foldr (fun s r' ↦ transformRewardSingle st P γ s (Δ s) r') r a =
        r a - (l'.map fun s ↦ Δ s * actionVec st P r γ a (some s)).sum := by
    intro a l'; induction l' with
    | nil => simp
    | cons s t ih =>
      rw [List.foldr_cons, transformRewardSingle_eq_sub_mul_actionVec, ih, List.map_cons,
        List.sum_cons]
      have hv : actionVec st P (t.foldr (fun s r' ↦ transformRewardSingle st P γ s (Δ s) r') r)
          γ a (some s) = actionVec st P r γ a (some s) := by by_cases h : st a = s <;> simp [h]
      rw [hv]; ring
  ext a; rw [hfold a l, transformReward_apply, ← sum_mul_actionVec_some st P r γ Δ a]
  congr 1; have hfin : l.toFinset = Finset.univ := by ext s; simp [hcov s]
  rw [← hfin, ← List.sum_toFinset _ hl]

/-- Single-state shear $x \mapsto (x_0 - \delta x_{s_0}, x_1, \dots)$ on
$\mathbb{R}^{\mathrm{Option}\ S}$. -/
def actionSpaceShear (s₀ : S) (δ : ℝ) (x : Option S → ℝ) : Option S → ℝ
  | none => x none - δ * x (some s₀) | some s => x (some s)

/-- Multi-state linear action-space transform
$x \mapsto (x_0 - \sum_s \Delta_s x_s, x_1, \dots)$. -/
def actionSpaceTransform [Fintype S] (Δ : S → ℝ) (x : Option S → ℝ) : Option S → ℝ
  | none => x none - ∑ s' : S, Δ s' * x (some s') | some s => x (some s)

/-- Transforming rewards by $\mathcal{L}_{s_0}^\delta$ acts on action vectors via the linear
shear `actionSpaceShear s₀ δ`. -/
theorem actionVec_transformRewardSingle (st : A → S) (P : A → PMF S) (γ : ℝ) (s₀ : S) (δ : ℝ)
    (r : A → ℝ) (a : A) :
    actionVec st P (transformRewardSingle st P γ s₀ δ r) γ a =
      actionSpaceShear s₀ δ (actionVec st P r γ a) := by
  ext x; cases x with
  | none => simp [actionSpaceShear, transformRewardSingle_eq_sub_mul_actionVec]
  | some s => by_cases h : st a = s <;> simp [actionSpaceShear, h]

/-- Transforming rewards by $\mathcal{L}^\Delta$ acts on action vectors via
`actionSpaceTransform Δ`. -/
theorem actionVec_transformReward [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ) (Δ : S → ℝ)
    (r : A → ℝ) (a : A) :
    actionVec st P (transformReward st P γ Δ r) γ a =
      actionSpaceTransform Δ (actionVec st P r γ a) := by
  ext x; cases x with
  | none => simp [actionSpaceTransform, sum_mul_actionVec_some]
  | some s => by_cases h : st a = s <;> simp [actionSpaceTransform, h]

/-- The shear `actionSpaceShear s₀ δ` shifts the reward coordinate on the self-loop line
$L_{s_0}$ by $\delta (1 - \gamma)$. -/
theorem actionSpaceShear_selfLoopVec_self (γ : ℝ) (s₀ : S) (δ r₀ : ℝ) :
    actionSpaceShear s₀ δ (selfLoopVec γ s₀ r₀) = selfLoopVec γ s₀ (r₀ + δ * (1 - γ)) := by
  ext x; cases x with
  | none => simp [actionSpaceShear]; ring
  | some s => by_cases h : s = s₀ <;> simp [actionSpaceShear, h]

/-- The shear `actionSpaceShear s₀ δ` fixes every point on a self-loop line $L_s$ with
$s \neq s_0$. -/
theorem actionSpaceShear_selfLoopVec_ne (γ : ℝ) {s s₀ : S} (h : s ≠ s₀) (δ r₀ : ℝ) :
    actionSpaceShear s₀ δ (selfLoopVec γ s r₀) = selfLoopVec γ s r₀ := by
  ext x; cases x with
  | none => simp [actionSpaceShear, h.symm]
  | some s' => by_cases h' : s' = s <;> simp [actionSpaceShear, h']

/-- The linear shear `actionSpaceShear s₀ δ` preserves membership in every designated zone. -/
theorem inDesignatedZone_actionSpaceShear_iff [Fintype S] (γ : ℝ) (s s₀ : S) (δ : ℝ)
    (x : Option S → ℝ) :
    InDesignatedZone γ s (actionSpaceShear s₀ δ x) ↔ InDesignatedZone γ s x := by
  simp [InDesignatedZone, actionSpaceShear]

/-- The linear map `actionSpaceTransform Δ` preserves membership in every designated zone. -/
theorem inDesignatedZone_actionSpaceTransform_iff [Fintype S] (γ : ℝ) (s : S) (Δ : S → ℝ)
    (x : Option S → ℝ) :
    InDesignatedZone γ s (actionSpaceTransform Δ x) ↔ InDesignatedZone γ s x := by
  simp [InDesignatedZone, actionSpaceTransform]

end RewardTransformations

section ValueAndAdvantagePreservation

variable {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- Under $\mathcal{L}^\Delta$, the Bellman action value at $v + \Delta$ equals the original
Bellman action value at $v$ plus $\Delta(\mathrm{st}(a))$. -/
theorem bellmanActionVal_transformReward (γ : ℝ) (Δ : S → ℝ) (v : S → ℝ) (a : A) :
    bellmanActionVal P (transformReward st P γ Δ r) γ (v + Δ) a =
      bellmanActionVal P r γ v a + Δ (st a) := by
  simp only [bellmanActionVal_def, transformReward_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]; ring

/-- Under $\mathcal{L}^\Delta$, the policy Bellman operator evaluated at $v + \Delta$ shifts
by $\Delta$. -/
theorem policyBellman_transformReward (γ : ℝ) (Δ : S → ℝ) (π : Policy st) (v : S → ℝ) :
    policyBellman P (transformReward st P γ Δ r) γ π (v + Δ) = policyBellman P r γ π v + Δ := by
  ext s; simp only [policyBellman_apply, Pi.add_apply, transformReward_apply, π.apply_st s,
    mul_add, Finset.sum_add_distrib]; ring

/-- Transforming rewards by $\mathcal{L}^\Delta$ shifts the value function $V^\pi$ of every
policy $\pi$ by $\Delta$. -/
theorem policyVal_transformReward {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Δ : S → ℝ)
    (π : Policy st) :
    policyVal P (transformReward st P γ Δ r) hγ₀ hγ₁ π = policyVal P r hγ₀ hγ₁ π + Δ := by
  symm; apply policyVal_unique; rw [policyBellman_transformReward, policyBellman_policyVal]

/-- Transforming rewards by $\mathcal{L}_{s_0}^\delta$ increments $V^\pi(s_0)$ by $\delta$ and
leaves $V^\pi(s)$ unchanged for $s \neq s_0$. -/
theorem policyVal_transformRewardSingle [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s₀ : S) (δ : ℝ) (π : Policy st) (s : S) :
    policyVal P (transformRewardSingle st P γ s₀ δ r) hγ₀ hγ₁ π s =
      policyVal P r hγ₀ hγ₁ π s + if s = s₀ then δ else 0 := by
  rw [transformRewardSingle_eq_transformReward, policyVal_transformReward, Pi.add_apply]

/-- Under $\mathcal{L}^\Delta$, the optimal Bellman operator evaluated at $v + \Delta$ shifts
by $\Delta$. -/
theorem optBellmanOp_transformReward [Fintype A] (hst : Function.Surjective st) (γ : ℝ)
    (Δ : S → ℝ) (v : S → ℝ) :
    optBellmanOp st P (transformReward st P γ Δ r) hst γ (v + Δ) =
      optBellmanOp st P r hst γ v + Δ := by
  ext s; apply le_antisymm
  · classical
    rw [Pi.add_apply, optBellmanOp_eq_sup']
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    obtain ⟨-, hsa⟩ := Finset.mem_filter.mp ha
    have hle := bellmanActionVal_le_optBellmanOp st P r hst γ v a
    rw [bellmanActionVal_transformReward, hsa]; rw [hsa] at hle; linarith
  · rw [Pi.add_apply]; obtain ⟨a, hsa, ha_eq⟩ := exists_action_optBellmanOp_eq st P r hst γ v s
    have hle := bellmanActionVal_le_optBellmanOp st P (transformReward st P γ Δ r) hst γ (v + Δ) a
    rwa [bellmanActionVal_transformReward, hsa, ha_eq] at hle

/-- Transforming rewards by $\mathcal{L}^\Delta$ shifts the optimal value function $V^*$ by
$\Delta$. -/
theorem optVal_transformReward [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Δ : S → ℝ) :
    optVal st P (transformReward st P γ Δ r) hst hγ₀ hγ₁ = optVal st P r hst hγ₀ hγ₁ + Δ := by
  symm; apply optVal_unique; rw [optBellmanOp_transformReward, optBellmanOp_optVal]

/-- Transforming rewards by $\mathcal{L}_{s_0}^\delta$ increments $V^*(s_0)$ by $\delta$ and
leaves $V^*(s)$ unchanged for $s \neq s_0$. -/
theorem optVal_transformRewardSingle [Fintype A] [DecidableEq S] (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) (δ : ℝ) (s : S) :
    optVal st P (transformRewardSingle st P γ s₀ δ r) hst hγ₀ hγ₁ s =
      optVal st P r hst hγ₀ hγ₁ s + if s = s₀ then δ else 0 := by
  rw [transformRewardSingle_eq_transformReward, optVal_transformReward, Pi.add_apply]

/-- Transforming rewards by $\mathcal{L}^\Delta$ while shifting state values by $\Delta$
preserves action advantages `advantageVal`. -/
theorem advantageVal_transformReward (γ : ℝ) (Δ : S → ℝ) (a : A) (v : S → ℝ) :
    advantageVal P (transformReward st P γ Δ r) st γ a (v + Δ) = advantageVal P r st γ a v := by
  simp only [advantageVal_def, transformReward_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]; ring

/-- The multi-state reward transformation $\mathcal{L}^\Delta$ preserves the advantage of every
action with respect to every policy. -/
theorem advantage_transformReward {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Δ : S → ℝ) (a : A)
    (π : Policy st) :
    advantage P (transformReward st P γ Δ r) st hγ₀ hγ₁ a π = advantage P r st hγ₀ hγ₁ a π := by
  rw [advantage_def, policyVal_transformReward, advantageVal_transformReward, ← advantage_def]

/-- The single-state reward transformation $\mathcal{L}_{s_0}^\delta$ preserves the advantage of
every action with respect to every policy. -/
theorem advantage_transformRewardSingle {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) (δ : ℝ)
    (a : A) (π : Policy st) :
    advantage P (transformRewardSingle st P γ s₀ δ r) st hγ₀ hγ₁ a π =
      advantage P r st hγ₀ hγ₁ a π := by
  classical
  rw [transformRewardSingle_eq_transformReward]
  exact advantage_transformReward P r hγ₀ hγ₁ (fun s ↦ if s = s₀ then δ else 0) a π

end ValueAndAdvantagePreservation

section NormalMDPs

variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S) (r : A → ℝ)
  (hst : Function.Surjective st)

/-- An MDP is normal if $V^* = 0$. -/
def IsNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Prop := optVal st P r hst hγ₀ hγ₁ = 0
@[simp, grind =] lemma isNormalMDP_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsNormalMDP st P r hst hγ₀ hγ₁ ↔ optVal st P r hst hγ₀ hγ₁ = 0 := Iff.rfl

private lemma optBellmanOp_zero_of_isNormalMDP {st : A → S} {P : A → PMF S} {r : A → ℝ}
    {hst : Function.Surjective st} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) : optBellmanOp st P r hst γ 0 = 0 := by
  have h := optBellmanOp_optVal st P r hst hγ₀ hγ₁
  rw [isNormalMDP_iff] at hnorm; rwa [hnorm] at h

/-- Normalization $\mathcal{M}^* = \mathcal{L}^{-V^*} \mathcal{M}$. -/
noncomputable def normalizeRewards {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : A → ℝ :=
  transformReward st P γ (-optVal st P r hst hγ₀ hγ₁) r
lemma normalizeRewards_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    normalizeRewards st P r hst hγ₀ hγ₁ =
      transformReward st P γ (-optVal st P r hst hγ₀ hγ₁) r := rfl

/-- Normalizing an MDP via $\mathcal{L}^{-V^*}$ yields a normal MDP with zero optimal value. -/
theorem isNormalMDP_normalizeRewards {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsNormalMDP st P (normalizeRewards st P r hst hγ₀ hγ₁) hst hγ₀ hγ₁ := by
  rw [isNormalMDP_iff, normalizeRewards_def, optVal_transformReward, add_neg_cancel]

/-- An MDP is normal if and only if every optimal policy has value function identically zero. -/
theorem isNormalMDP_iff_forall_isOptimalPolicy_policyVal_eq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    IsNormalMDP st P r hst hγ₀ hγ₁ ↔
      ∀ π : Policy st, IsOptimalPolicy P r hγ₀ hγ₁ π → policyVal P r hγ₀ hγ₁ π = 0 := by
  constructor
  · intro hnorm π hπ; rw [isNormalMDP_iff] at hnorm
    rwa [← policyVal_eq_optVal_iff_isOptimalPolicy P r hst hγ₀ hγ₁ π, hnorm] at hπ
  · intro h; obtain ⟨π, hπ, hval⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
    rw [isNormalMDP_iff, ← hval]; exact h π hπ

/-- An MDP is normal if and only if all action rewards are nonpositive and every state admits
an action with zero reward. -/
theorem isNormalMDP_iff_forall_nonpos_and_exists_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsNormalMDP st P r hst hγ₀ hγ₁ ↔
      (∀ a : A, r a ≤ 0) ∧ (∀ s : S, ∃ a : A, st a = s ∧ r a = 0) := by
  constructor
  · intro hnorm; have hfix := optBellmanOp_zero_of_isNormalMDP hnorm
    refine ⟨fun a ↦ ?_, fun s ↦ ?_⟩
    · have hle := bellmanActionVal_le_optBellmanOp st P r hst γ 0 a
      rw [hfix, Pi.zero_apply] at hle; simpa [bellmanActionVal_def] using hle
    · obtain ⟨a, hsa, ha_eq⟩ := exists_action_optBellmanOp_eq st P r hst γ 0 s
      rw [hfix, Pi.zero_apply] at ha_eq
      exact ⟨a, hsa, by simpa [bellmanActionVal_def] using ha_eq⟩
  · rintro ⟨hr, hz⟩; rw [isNormalMDP_iff]; symm; apply optVal_unique; ext s; rw [Pi.zero_apply]
    apply le_antisymm
    · classical rw [optBellmanOp_eq_sup']
      exact Finset.sup'_le _ _ fun a _ ↦ by simpa [bellmanActionVal_def] using hr a
    · obtain ⟨a, hsa, ha0⟩ := hz s; have hle := bellmanActionVal_le_optBellmanOp st P r hst γ 0 a
      rw [hsa] at hle; simpa [bellmanActionVal_def, ha0] using hle

/-- In a normal MDP, the reward of each action equals its advantage with respect to any optimal
policy. -/
theorem reward_eq_advantage_of_isNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) {π : Policy st}
    (hπ : IsOptimalPolicy P r hγ₀ hγ₁ π) (a : A) : r a = advantage P r st hγ₀ hγ₁ a π := by
  have hval := (isNormalMDP_iff_forall_isOptimalPolicy_policyVal_eq_zero st P r hst hγ₀ hγ₁).mp
    hnorm π hπ
  simp [advantage_def, hval, advantageVal_def]

/-- In a normal MDP, any policy selecting a zero-reward action at every state is optimal. -/
theorem isOptimalPolicy_of_isNormalMDP_of_reward_eq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) (π : Policy st) (hπ : ∀ s : S, r (π s) = 0) :
    IsOptimalPolicy P r hγ₀ hγ₁ π := by
  rw [← policyVal_eq_optVal_iff_isOptimalPolicy P r hst hγ₀ hγ₁ π]
  rw [isNormalMDP_iff] at hnorm; rw [hnorm]; symm; apply policyVal_unique
  ext s; simp [policyBellman_apply, hπ s]

end NormalMDPs

/-! ### 5. Affine Equivalence, Operator Invariance, and Normal-Form VI Dynamics -/

section AffineEquivalence

variable {S A : Type*} [Fintype S] (st : A → S) (P : A → PMF S) (γ : ℝ)

/-- Two reward functions are affine equivalent if one is obtained via $\mathcal{L}^\Delta$. -/
def AffineEquivalent (r₁ r₂ : A → ℝ) : Prop := ∃ Δ : S → ℝ, r₂ = transformReward st P γ Δ r₁
lemma affineEquivalent_iff (r₁ r₂ : A → ℝ) :
    AffineEquivalent st P γ r₁ r₂ ↔ ∃ Δ : S → ℝ, r₂ = transformReward st P γ Δ r₁ := Iff.rfl

/-- Affine equivalence of rewards via $\mathcal{L}^\Delta$ is an equivalence relation. -/
theorem equivalence_affineEquivalent : Equivalence (AffineEquivalent st P γ) where
  refl r := ⟨0, by simp⟩
  symm := by rintro r₁ r₂ ⟨Δ, rfl⟩; exact ⟨-Δ, (transformReward_neg_add st P γ Δ r₁).symm⟩
  trans := by rintro r₁ r₂ r₃ ⟨Δ₁, rfl⟩ ⟨Δ₂, rfl⟩; exact ⟨Δ₂ + Δ₁, by rw [transformReward_add]⟩

/-- Applying a single-state reward transformation $\mathcal{L}_{s_0}^\delta$ yields an
affine-equivalent reward function. -/
theorem affineEquivalent_transformRewardSingle (s₀ : S) (δ : ℝ) (r : A → ℝ) :
    AffineEquivalent st P γ r (transformRewardSingle st P γ s₀ δ r) := by
  classical exact ⟨_, transformRewardSingle_eq_transformReward st P γ s₀ δ r⟩

/-- Every reward function is affine equivalent to its normalization `normalizeRewards`. -/
theorem affineEquivalent_normalizeRewards [Fintype A] (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : A → ℝ) :
    AffineEquivalent st P γ r (normalizeRewards st P r hst hγ₀ hγ₁) :=
  ⟨-optVal st P r hst hγ₀ hγ₁, rfl⟩

variable {st P γ}

/-- Affine-equivalent reward functions assign identical action advantages to every policy. -/
theorem advantage_congr_affineEquivalent {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {r₁ r₂ : A → ℝ}
    (heq : AffineEquivalent st P γ r₁ r₂) (a : A) (π : Policy st) :
    advantage P r₂ st hγ₀ hγ₁ a π = advantage P r₁ st hγ₀ hγ₁ a π := by
  obtain ⟨Δ, rfl⟩ := heq; exact advantage_transformReward P r₁ hγ₀ hγ₁ Δ a π

/-- Policy optimality is invariant under affine equivalence of reward functions. -/
theorem isOptimalPolicy_congr_affineEquivalent {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {r₁ r₂ : A → ℝ}
    (heq : AffineEquivalent st P γ r₁ r₂) (π : Policy st) :
    IsOptimalPolicy P r₂ hγ₀ hγ₁ π ↔ IsOptimalPolicy P r₁ hγ₀ hγ₁ π := by
  obtain ⟨Δ, rfl⟩ := heq
  simp only [isOptimalPolicy_iff_forall_advantage_nonpos, advantage_transformReward]

/-- $\varepsilon$-optimality of policies is invariant under the reward transformation
$\mathcal{L}^\Delta$. -/
theorem isEpsOptimalPolicy_transformReward_iff [Fintype A] (hst : Function.Surjective st)
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (Δ : S → ℝ) (r : A → ℝ) (ε : ℝ) (π : Policy st) :
    IsEpsOptimalPolicy P (transformReward st P γ Δ r) hst hγ₀ hγ₁ ε π ↔
      IsEpsOptimalPolicy P r hst hγ₀ hγ₁ ε π := by
  simp only [isEpsOptimalPolicy_iff, optVal_transformReward, policyVal_transformReward,
    Pi.add_apply, add_sub_add_right_eq_sub]

/-- Greedy action attainment for the optimal Bellman operator at $v + \Delta$ under
$\mathcal{L}^\Delta$ is equivalent to greedy attainment at $v$ under $r$. -/
theorem isGreedyAction_transformReward_iff [Fintype A] (hst : Function.Surjective st)
    (Δ : S → ℝ) (r : A → ℝ) (v : S → ℝ) (a : A) :
    bellmanActionVal P (transformReward st P γ Δ r) γ (v + Δ) a =
        optBellmanOp st P (transformReward st P γ Δ r) hst γ (v + Δ) (st a) ↔
      bellmanActionVal P r γ v a = optBellmanOp st P r hst γ v (st a) := by
  rw [bellmanActionVal_transformReward, optBellmanOp_transformReward, Pi.add_apply]
  exact add_right_cancel_iff

/-- Iterates of the optimal Bellman operator under $\mathcal{L}^\Delta$ from $v_0 + \Delta$
equal the iterates under $r$ from $v_0$ shifted by $\Delta$. -/
theorem iterate_optBellmanOp_transformReward [Fintype A] (hst : Function.Surjective st)
    (Δ : S → ℝ) (r : A → ℝ) (v₀ : S → ℝ) (t : ℕ) :
    (optBellmanOp st P (transformReward st P γ Δ r) hst γ)^[t] (v₀ + Δ) =
      (optBellmanOp st P r hst γ)^[t] v₀ + Δ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      optBellmanOp_transformReward]

/-- Value Iteration error vectors $(T^*)^t(v_0) - V^*$ are preserved under $\mathcal{L}^\Delta$
when the initial values are shifted to $v_0 + \Delta$. -/
theorem viError_iterate_transformReward [Fintype A] (hst : Function.Surjective st)
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (Δ : S → ℝ) (r : A → ℝ) (v₀ : S → ℝ) (t : ℕ) :
    (optBellmanOp st P (transformReward st P γ Δ r) hst γ)^[t] (v₀ + Δ) -
        optVal st P (transformReward st P γ Δ r) hst hγ₀ hγ₁ =
      (optBellmanOp st P r hst γ)^[t] v₀ - optVal st P r hst hγ₀ hγ₁ := by
  rw [iterate_optBellmanOp_transformReward, optVal_transformReward, add_sub_add_right_eq_sub]

/-- Consecutive Value Iteration differences $(T^*)^{t+1}(v_0) - (T^*)^t(v_0)$ are preserved
under $\mathcal{L}^\Delta$ from $v_0 + \Delta$. -/
theorem viStepDiff_iterate_transformReward [Fintype A] (hst : Function.Surjective st)
    (Δ : S → ℝ) (r : A → ℝ) (v₀ : S → ℝ) (t : ℕ) :
    (optBellmanOp st P (transformReward st P γ Δ r) hst γ)^[t + 1] (v₀ + Δ) -
        (optBellmanOp st P (transformReward st P γ Δ r) hst γ)^[t] (v₀ + Δ) =
      (optBellmanOp st P r hst γ)^[t + 1] v₀ - (optBellmanOp st P r hst γ)^[t] v₀ := by
  rw [iterate_optBellmanOp_transformReward, iterate_optBellmanOp_transformReward,
    add_sub_add_right_eq_sub]

end AffineEquivalence

section NormalValueIterationDynamics

variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S) (r : A → ℝ)
  (hst : Function.Surjective st)

/-- In a normal MDP, the optimal Bellman operator preserves nonnegativity of state values. -/
theorem optBellmanOp_nonneg_of_isNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) {v : S → ℝ} (hv : ∀ s : S, 0 ≤ v s) (s : S) :
    0 ≤ optBellmanOp st P r hst γ v s := by
  have hle := optBellmanOp_mono st P r hst hγ₀ (a := (0 : S → ℝ)) hv s
  rwa [optBellmanOp_zero_of_isNormalMDP hnorm, Pi.zero_apply] at hle

/-- In a normal MDP with $0 < \gamma < 1$, the optimal Bellman operator preserves strict
positivity of state values. -/
theorem optBellmanOp_pos_of_isNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγpos : 0 < γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) {v : S → ℝ} (hv : ∀ s : S, 0 < v s) (s : S) :
    0 < optBellmanOp st P r hst γ v s := by
  obtain ⟨-, hz⟩ := (isNormalMDP_iff_forall_nonpos_and_exists_zero st P r hst hγ₀ hγ₁).mp hnorm
  obtain ⟨a, hsa, ha0⟩ := hz s
  have hle := bellmanActionVal_le_optBellmanOp st P r hst γ v a
  rw [hsa, bellmanActionVal_def, ha0, zero_add] at hle
  have : Nonempty S := ⟨s⟩
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have hsum_ge : v s₀ ≤ ∑ s' : S, (P a s').toReal * v s' := by
    calc v s₀ = ∑ s' : S, (P a s').toReal * v s₀ := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ s' : S, (P a s').toReal * v s' := Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ s')) ENNReal.toReal_nonneg
  exact (mul_pos hγpos ((hv s₀).trans_le hsum_ge)).trans_le hle

/-- In a normal MDP, the supremum norm of `optBellmanOp` at $v$ is at most $\gamma \|v\|$. -/
theorem norm_optBellmanOp_le_mul_norm_of_isNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) (v : S → ℝ) :
    ‖optBellmanOp st P r hst γ v‖ ≤ γ * ‖v‖ := by
  simpa [optBellmanOp_zero_of_isNormalMDP hnorm] using norm_optBellmanOp_sub_le st P r hst hγ₀ v 0

/-- In a normal MDP with $0 \le \gamma < 1$, applying `optBellmanOp` strictly decreases the
supremum norm of any nonzero value vector. -/
theorem norm_optBellmanOp_lt_norm_of_isNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) {v : S → ℝ} (hv : v ≠ 0) :
    ‖optBellmanOp st P r hst γ v‖ < ‖v‖ :=
  (norm_optBellmanOp_le_mul_norm_of_isNormalMDP st P r hst hγ₀ hγ₁ hnorm v).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) hγ₁)

/-- In a normal MDP, if $v$ attains its maximum over $S$ at $s_0$, every action at $s_0$ has
advantage at most $-(1 - \gamma) v(s_0)$. -/
theorem advantageVal_le_neg_one_sub_mul_of_isNormalMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : IsNormalMDP st P r hst hγ₀ hγ₁) {v : S → ℝ} {s₀ : S}
    (hmax : ∀ s : S, v s ≤ v s₀) {a : A} (hsa : st a = s₀) :
    advantageVal P r st γ a v ≤ -(1 - γ) * v s₀ := by
  obtain ⟨hr, -⟩ := (isNormalMDP_iff_forall_nonpos_and_exists_zero st P r hst hγ₀ hγ₁).mp hnorm
  rw [advantageVal_def, hsa]
  have hsum : ∑ s' : S, (P a s').toReal * v s' ≤ v s₀ := by
    calc ∑ s' : S, (P a s').toReal * v s' ≤ ∑ s' : S, (P a s').toReal * v s₀ :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hmax s') ENNReal.toReal_nonneg
      _ = v s₀ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hr_le := hr a; nlinarith

end NormalValueIterationDynamics

/-! ### 6. Concrete Two-State, Six-Action Geometric Example -/

section GeometricExample

/-- Actions of the concrete two-state, six-action MDP with three actions per state. -/
inductive ExampleAction : Type
  /-- First action available at state `0`. -/
  | a₁
  /-- Second action available at state `0`. -/
  | a₂
  /-- Third action available at state `0`. -/
  | a₃
  /-- First action available at state `1`. -/
  | b₁
  /-- Second action available at state `1`. -/
  | b₂
  /-- Third action available at state `1`. -/
  | b₃
  deriving DecidableEq

/-- Equivalence between the six example actions and `Fin 6`. -/
def exampleActionEquivFin6 : ExampleAction ≃ Fin 6 where
  toFun | .a₁ => 0 | .a₂ => 1 | .a₃ => 2 | .b₁ => 3 | .b₂ => 4 | .b₃ => 5
  invFun | 0 => .a₁ | 1 => .a₂ | 2 => .a₃ | 3 => .b₁ | 4 => .b₂ | 5 => .b₃
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of `ExampleAction` induced by `exampleActionEquivFin6`. -/
instance instFintypeExampleAction : Fintype ExampleAction :=
  Fintype.ofEquiv (Fin 6) exampleActionEquivFin6.symm

/-- State assignment mapping `a₁, a₂, a₃` to `0` and `b₁, b₂, b₃` to `1`. -/
def exampleSt : ExampleAction → Fin 2
  | .a₁ | .a₂ | .a₃ => 0 | .b₁ | .b₂ | .b₃ => 1
lemma exampleSt_surjective : Function.Surjective exampleSt | 0 => ⟨.a₁, rfl⟩ | 1 => ⟨.b₁, rfl⟩

/-- Immediate rewards assigned to each action of `ExampleAction`. -/
def exampleReward : ExampleAction → ℝ
  | .a₁ => 0.3 | .a₂ => 0.7 | .a₃ => 0.1 | .b₁ => 0.4 | .b₂ => 0.8 | .b₃ => 0.4

/-- Construct a two-state probability mass function on `Fin 2`. -/
noncomputable def twoStatePMF (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1) :
    PMF (Fin 2) :=
  PMF.ofFintype (fun s : Fin 2 ↦ ENNReal.ofReal (if s = 0 then p₀ else p₁)) (by
    rw [Fin.sum_univ_two]
    have h0 : (if (0 : Fin 2) = 0 then p₀ else p₁) = p₀ := rfl
    have h1 : (if (1 : Fin 2) = 0 then p₀ else p₁) = p₁ := by simp
    rw [h0, h1, ← ENNReal.ofReal_add hp₀ hp₁, hsum, ENNReal.ofReal_one])

/-- Transition probability distributions on `Fin 2` for each action of `ExampleAction`. -/
noncomputable def examplePMF : ExampleAction → PMF (Fin 2)
  | .a₁ => twoStatePMF 0.9 0.1 (by norm_num) (by norm_num) (by norm_num)
  | .a₂ => twoStatePMF 0.4 0.6 (by norm_num) (by norm_num) (by norm_num)
  | .a₃ => twoStatePMF 0.2 0.8 (by norm_num) (by norm_num) (by norm_num)
  | .b₁ => twoStatePMF 0.1 0.9 (by norm_num) (by norm_num) (by norm_num)
  | .b₂ => twoStatePMF 0.4 0.6 (by norm_num) (by norm_num) (by norm_num)
  | .b₃ => twoStatePMF 0.8 0.2 (by norm_num) (by norm_num) (by norm_num)

/-- Discount factor $\gamma = 0.75$ for the two-state geometric example MDP. -/
def exampleGamma : ℝ := 0.75
lemma exampleGamma_nonneg : 0 ≤ exampleGamma := by norm_num [exampleGamma]
lemma exampleGamma_lt_one : exampleGamma < 1 := by norm_num [exampleGamma]

private lemma twoStatePMF_toReal (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1)
    (s : Fin 2) : (twoStatePMF p₀ p₁ hp₀ hp₁ hsum s).toReal = if s = 0 then p₀ else p₁ := by
  dsimp only [twoStatePMF]; rw [PMF.ofFintype_apply]
  split_ifs with hs <;> [exact ENNReal.toReal_ofReal hp₀; exact ENNReal.toReal_ofReal hp₁]

/-- Explicit coordinates of the six action vectors in `Option (Fin 2) → ℝ` for the concrete
two-state example MDP. -/
theorem example_actionVec_eq (a : ExampleAction) :
    actionVec exampleSt examplePMF exampleReward exampleGamma a = match a with
      | .a₁ => fun | none => 0.3 | some 0 => -0.325 | some 1 => 0.075
      | .a₂ => fun | none => 0.7 | some 0 => -0.7 | some 1 => 0.45
      | .a₃ => fun | none => 0.1 | some 0 => -0.85 | some 1 => 0.6
      | .b₁ => fun | none => 0.4 | some 0 => 0.075 | some 1 => -0.325
      | .b₂ => fun | none => 0.8 | some 0 => 0.3 | some 1 => -0.55
      | .b₃ => fun | none => 0.4 | some 0 => 0.6 | some 1 => -0.85 := by
  cases a <;>
    · ext x; cases x with
      | none => simp [exampleReward]
      | some s =>
        fin_cases s <;>
        · dsimp; rw [actionVec_some_eq_ite]; dsimp [examplePMF]
          rw [twoStatePMF_toReal]; simp [exampleSt, exampleGamma]; norm_num

/-- For every action in `ExampleAction`, the two state coordinates of its action vector sum to
$-0.25$. -/
theorem example_actionVec_sum_eq (a : ExampleAction) :
    actionVec exampleSt examplePMF exampleReward exampleGamma a (some 0) +
        actionVec exampleSt examplePMF exampleReward exampleGamma a (some 1) = -0.25 := by
  have h := sum_actionVec_some_eq (st := exampleSt) examplePMF exampleReward exampleGamma a
  rw [Fin.sum_univ_two] at h; rw [h]; norm_num [exampleGamma]

/-- Every action vector of the two-state example MDP lies in the designated zone of its assigned
state. -/
theorem example_actionVec_mem_designatedZone (a : ExampleAction) :
    InDesignatedZone exampleGamma (exampleSt a)
      (actionVec exampleSt examplePMF exampleReward exampleGamma a) :=
  actionVec_mem_designatedZone examplePMF exampleReward exampleGamma_nonneg exampleGamma_lt_one a

end GeometricExample

end Papers.arxiv_2407_06712
