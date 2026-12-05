module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Bakirtzis, Michail Savvas, Ruihan
   Zhao, Sandeep Chinchali, Ufuk Topcu, "Reduce, Reuse, Recycle: Categories for Compositional
   Reinforcement Learning", arXiv:2408.13376 (v1), https://arxiv.org/abs/2408.13376, DOI:
   https://doi.org/10.3233/faia240797. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.13376/README.md.
-/

public import Papers.arxiv_2408_13376.Category
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Finite State-Dependent Discounted Bellman Optimality and Full Subprocesses

Formalizes action fibers $\psi^{-1}(s)$, stationary policies, finite-state discounted Bellman
operators and value functions on `MDP` ($0 \le \gamma < 1$), greedy policies, maximizing
actions, and full-subprocess invariance (Section 4.1 of `arXiv:2408.13376v1`), under standard
Lean axioms.

## Main declarations

- `ActionAt`, `Policy`: action fibers $\psi^{-1}(s)$ and stationary deterministic policies.
- `bellmanActionVal`, `policyBellmanOp`, `optBellmanOp`: state-action Bellman sum, policy
  operator, and optimal Bellman operator on $S \to \mathbb{R}$.
- `policyValue`, `optValue`, `IsGreedyPolicy`, `greedyPolicy`, `IsMaximizingAction`: value
  fixed points, verification principles, greedy optimality, and action maximization.
- `bellmanActionVal_map`, `bellmanActionVal_map_of_injective`,
  `optBellmanOp_comp_eq_of_isFullSubprocessMor`, `optValue_comp_eq_of_isFullSubprocessMor`,
  `policyValue_comp_eq_of_isFullSubprocessMor`: morphism and full-subprocess invariance
  (`manuscript.tex`, Section 4.1, L355-358).
-/

public section

namespace Papers.arxiv_2408_13376

open CategoryTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

attribute [local instance] MDP.measS

universe u v

/-! ### Action Fibers and Stationary Policies -/

section ActionFibersAndPolicies
/-- The fiber $\psi^{-1}(s) \subseteq A$ of actions available at state $s \in S$. -/
@[expose] def ActionAt (M : MDP.{u, v}) (s : M.S) : Type v := { a : M.A // M.ψ a = s }

/-- Definitional unfolding of `ActionAt`. -/
lemma actionAt_def (M : MDP.{u, v}) (s : M.S) : ActionAt M s = { a : M.A // M.ψ a = s } := rfl

/-- Surjectivity of $\psi \colon A \to S$ ensures every fiber `ActionAt M s` is nonempty. -/
lemma actionAt_nonempty {M : MDP.{u, v}} (hψ : Function.Surjective M.ψ) (s : M.S) :
    Nonempty (ActionAt M s) := let ⟨a, ha⟩ := hψ s; ⟨⟨a, ha⟩⟩

/-- Finite type instance on `ActionAt M s` for finite `M.A` and decidable `M.S` equality. -/
instance instFintypeActionAt (M : MDP.{u, v}) [Fintype M.A] [DecidableEq M.S] (s : M.S) :
    Fintype (ActionAt M s) := Subtype.fintype fun a ↦ M.ψ a = s

/-- A stationary policy $\pi$ selects an action $\pi(s) \in \psi^{-1}(s)$ at each $s \in S$. -/
@[ext]
structure Policy (M : MDP.{u, v}) : Type (max u v) where
  /-- Action selected at each state $s \in S$. -/
  act : M.S → M.A
  /-- Fiber compatibility $\psi(\pi(s)) = s$ for every state $s \in S$. -/
  ψ_eq : ∀ s : M.S, M.ψ (act s) = s

/-- Projection compatibility $\psi(\pi(s)) = s$ as a `simp` lemma. -/
@[simp] lemma Policy.ψ_act {M : MDP.{u, v}} (π : Policy M) (s : M.S) : M.ψ (π.act s) = s :=
  π.ψ_eq s

/-- View the action $\pi(s)$ as an element of the fiber `ActionAt M s`. -/
def Policy.actionAt {M : MDP.{u, v}} (π : Policy M) (s : M.S) : ActionAt M s :=
  ⟨π.act s, π.ψ_eq s⟩

/-- Definitional unfolding of `Policy.actionAt`. -/
lemma Policy.actionAt_def {M : MDP.{u, v}} (π : Policy M) (s : M.S) :
    π.actionAt s = ⟨π.act s, π.ψ_eq s⟩ := by unfold Policy.actionAt; rfl

/-- Coercion of `π.actionAt s` to `M.A` equals `π.act s`. -/
@[simp] lemma Policy.actionAt_coe {M : MDP.{u, v}} (π : Policy M) (s : M.S) :
    (π.actionAt s).1 = π.act s := by unfold Policy.actionAt; rfl
end ActionFibersAndPolicies

/-! ### Finite Probability Transition Identities and Bellman Action Evaluation -/

section ProbabilityAndActionVal
/-- On a finite measurable space with measurable singletons, singleton masses sum to `1`. -/
lemma sum_probabilityMeasure_singleton_toReal {S : Type*} [MeasurableSpace S] [Fintype S]
    [MeasurableSingletonClass S] (μ : ProbabilityMeasure S) :
    ∑ s : S, ((μ : Measure S) {s}).toReal = 1 := by
  have hsum : ∑ s : S, (μ : Measure S) {s} = 1 := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i _ ↦ measurableSet_singleton i)]
    have huniv : (⋃ s ∈ (Finset.univ : Finset S), ({s} : Set S)) = Set.univ := by ext x; simp
    rw [huniv, measure_univ]
  rw [← ENNReal.toReal_sum (fun s _ ↦ measure_ne_top (μ : Measure S) {s}), hsum,
    ENNReal.toReal_one]

variable (M : MDP.{u, v}) [Fintype M.S]

/-- State-action Bellman evaluation $\sum_{s' \in S} T(a)(s')\,(R(a) + \gamma v(s'))$. -/
noncomputable def bellmanActionVal (γ : ℝ) (v : M.S → ℝ) (a : M.A) : ℝ :=
  ∑ s' : M.S, ((M.T a : Measure M.S) {s'}).toReal * (M.R a + γ * v s')

/-- Definitional unfolding of `bellmanActionVal`. -/
lemma bellmanActionVal_def (γ : ℝ) (v : M.S → ℝ) (a : M.A) : bellmanActionVal M γ v a =
    ∑ s' : M.S, ((M.T a : Measure M.S) {s'}).toReal * (M.R a + γ * v s') := by
  unfold bellmanActionVal; rfl

/-- Rewrites $\sum_{s'} T(a)(s')\,(R(a) + \gamma v(s'))$ as
$R(a) + \gamma \sum_{s'} T(a)(s')\,v(s')$. -/
@[simp] theorem bellmanActionVal_eq_add [MeasurableSingletonClass M.S]
    (γ : ℝ) (v : M.S → ℝ) (a : M.A) : bellmanActionVal M γ v a =
      M.R a + γ * ∑ s' : M.S, ((M.T a : Measure M.S) {s'}).toReal * v s' := by
  rw [bellmanActionVal_def]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_probabilityMeasure_singleton_toReal, one_mul]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Shifting the value vector by a constant $c$ shifts `bellmanActionVal` by $\gamma c$. -/
lemma bellmanActionVal_add_const [MeasurableSingletonClass M.S]
    (γ : ℝ) (v : M.S → ℝ) (c : ℝ) (a : M.A) :
    bellmanActionVal M γ (v + Function.const M.S c) a = bellmanActionVal M γ v a + γ * c := by
  simp only [bellmanActionVal_eq_add, Pi.add_apply, Function.const_apply, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_probabilityMeasure_singleton_toReal]
  ring
end ProbabilityAndActionVal

/-- For $\gamma \ge 0$, `bellmanActionVal` is monotone in the continuation value vector. -/
lemma bellmanActionVal_mono {M : MDP.{u, v}} [Fintype M.S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v w : M.S → ℝ} (hvw : v ≤ w) (a : M.A) :
    bellmanActionVal M γ v a ≤ bellmanActionVal M γ w a := by
  rw [bellmanActionVal_def, bellmanActionVal_def]
  exact Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (by gcongr; exact hvw s') ENNReal.toReal_nonneg

/-! ### Monotone Constant-Shift Contraction Helpers -/

section MonotoneShiftHelpers

private lemma norm_op_sub_le_of_mono_add_const {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (v w : S → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hle : ∀ x y : S → ℝ, x ≤ y + Function.const S ‖x - y‖ := fun x y s' ↦ by
    have hn : ‖(x - y) s'‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn; rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (x s' - y s')]
  have hup := hmono (hle v w) s; have hlo := hmono (hle w v) s
  rw [hshift, Pi.add_apply, Function.const_apply, norm_sub_rev] at hlo
  rw [hshift, Pi.add_apply, Function.const_apply] at hup
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractingWith_of_norm_sub_le {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hnorm : ∀ v w : S → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (T v) (T w) ≤ γ * dist v w; simpa only [dist_eq_norm] using hnorm v w

private lemma fixedPoint_le_of_op_le {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0} (hmono : Monotone T) (hf : ContractingWith K T)
    {v : S → ℝ} (hv : T v ≤ v) : hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun s ↦ le_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s

private lemma le_fixedPoint_of_le_op {S : Type*} [Fintype S]
    {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0} (hmono : Monotone T) (hf : ContractingWith K T)
    {v : S → ℝ} (hv : v ≤ T v) : v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun s ↦ ge_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s

end MonotoneShiftHelpers

/-! ### Policy Bellman Operator and Policy Value Function -/

section PolicyBellman
variable (M : MDP.{u, v}) [Fintype M.S]

/-- Deterministic policy Bellman operator evaluating `bellmanActionVal` at $\pi(s)$. -/
noncomputable def policyBellmanOp (γ : ℝ) (π : Policy M) (v : M.S → ℝ) : M.S → ℝ :=
  fun s ↦ bellmanActionVal M γ v (π.act s)

/-- Definitional unfolding of `policyBellmanOp`. -/
lemma policyBellmanOp_def (γ : ℝ) (π : Policy M) (v : M.S → ℝ) :
    policyBellmanOp M γ π v = fun s ↦ bellmanActionVal M γ v (π.act s) := by
  unfold policyBellmanOp; rfl

/-- Pointwise evaluation formula for `policyBellmanOp`. -/
@[simp] lemma policyBellmanOp_apply (γ : ℝ) (π : Policy M) (v : M.S → ℝ) (s : M.S) :
    policyBellmanOp M γ π v s = bellmanActionVal M γ v (π.act s) := by
  unfold policyBellmanOp; rfl

/-- For $\gamma \ge 0$, `policyBellmanOp` is monotone in the continuation value vector. -/
theorem policyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : Policy M) :
    Monotone (policyBellmanOp M γ π) := fun _ _ hvw s ↦ bellmanActionVal_mono hγ₀ hvw (π.act s)

section PolicyValue
variable [MeasurableSingletonClass M.S]

/-- Constant-shift equivariance $T^\pi(v + c\mathbf{1}_S) = T^\pi v + \gamma c\mathbf{1}_S$. -/
theorem policyBellmanOp_add_const (γ : ℝ) (π : Policy M) (v : M.S → ℝ) (c : ℝ) :
    policyBellmanOp M γ π (v + Function.const M.S c) =
      policyBellmanOp M γ π v + Function.const M.S (γ * c) :=
  funext fun s ↦ bellmanActionVal_add_const M γ v c (π.act s)

/-- Supremum-norm Lipschitz bound $\|T^\pi v - T^\pi w\|_\infty \le \gamma \|v - w\|_\infty$. -/
theorem norm_policyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : Policy M) (v w : M.S → ℝ) :
    ‖policyBellmanOp M γ π v - policyBellmanOp M γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (policyBellmanOp_mono M hγ₀ π)
    (policyBellmanOp_add_const M γ π) v w

/-- For $\gamma \in [0, 1)$, `policyBellmanOp M γ π` is a $\gamma$-contraction on `M.S → ℝ`. -/
theorem contractingWith_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyBellmanOp M γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_policyBellmanOp_sub_le M hγ₀ π)

/-- Unique fixed-point value function $v^\pi \in \mathbb{R}^S$ of stationary policy $\pi$. -/
noncomputable def policyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M) : M.S → ℝ :=
  (contractingWith_policyBellmanOp M hγ₀ hγ₁ π).fixedPoint (policyBellmanOp M γ π)

/-- Definitional unfolding of `policyValue`. -/
lemma policyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M) :
    policyValue M hγ₀ hγ₁ π = (contractingWith_policyBellmanOp M hγ₀ hγ₁ π).fixedPoint
      (policyBellmanOp M γ π) := by unfold policyValue; rfl

/-- Fixed-point equation $T^\pi v^\pi = v^\pi$ for `policyValue`. -/
@[simp] theorem policyBellmanOp_policyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M) :
    policyBellmanOp M γ π (policyValue M hγ₀ hγ₁ π) = policyValue M hγ₀ hγ₁ π :=
  (contractingWith_policyBellmanOp M hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Uniqueness of `policyValue`: any fixed point of `policyBellmanOp` equals `policyValue`. -/
theorem policyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M) {v : M.S → ℝ}
    (hv : policyBellmanOp M γ π v = v) : v = policyValue M hγ₀ hγ₁ π :=
  (contractingWith_policyBellmanOp M hγ₀ hγ₁ π).fixedPoint_unique hv

/-- Superharmonic verification for $T^\pi$: if $T^\pi v \le v$, then $v^\pi \le v$. -/
theorem policyValue_le_of_policyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M)
    {v : M.S → ℝ} (hv : policyBellmanOp M γ π v ≤ v) : policyValue M hγ₀ hγ₁ π ≤ v :=
  fixedPoint_le_of_op_le (policyBellmanOp_mono M hγ₀ π)
    (contractingWith_policyBellmanOp M hγ₀ hγ₁ π) hv

/-- Subharmonic verification for $T^\pi$: if $v \le T^\pi v$, then $v \le v^\pi$. -/
theorem le_policyValue_of_le_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M)
    {v : M.S → ℝ} (hv : v ≤ policyBellmanOp M γ π v) : v ≤ policyValue M hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (policyBellmanOp_mono M hγ₀ π)
    (contractingWith_policyBellmanOp M hγ₀ hγ₁ π) hv
end PolicyValue
end PolicyBellman

/-! ### Optimal Bellman Operator, Optimal Value Function, and Greedy Policies -/

section OptBellman
variable (M : MDP.{u, v}) [Fintype M.S] [Fintype M.A] (hψ : Function.Surjective M.ψ)

/-- Optimal Bellman operator taking the supremum of `bellmanActionVal` over `ActionAt M s`. -/
noncomputable def optBellmanOp (γ : ℝ) (v : M.S → ℝ) : M.S → ℝ := fun s ↦
  let _ : DecidableEq M.S := Classical.decEq M.S
  have : Nonempty (ActionAt M s) := actionAt_nonempty hψ s
  Finset.univ.sup' Finset.univ_nonempty (fun a : ActionAt M s ↦ bellmanActionVal M γ v a.1)

/-- Definitional unfolding of `optBellmanOp`. -/
lemma optBellmanOp_def (γ : ℝ) (v : M.S → ℝ) : optBellmanOp M hψ γ v = fun s ↦
    let _ : DecidableEq M.S := Classical.decEq M.S
    have : Nonempty (ActionAt M s) := actionAt_nonempty hψ s
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : ActionAt M s ↦ bellmanActionVal M γ v a.1) := by
  unfold optBellmanOp; rfl

/-- Pointwise evaluation formula for `optBellmanOp` for any `Fintype (ActionAt M s)`. -/
@[simp] lemma optBellmanOp_apply (γ : ℝ) (v : M.S → ℝ) (s : M.S) [inst : Fintype (ActionAt M s)] :
    optBellmanOp M hψ γ v s = Finset.univ.sup'
      (have := actionAt_nonempty hψ s; Finset.univ_nonempty)
      (fun a : ActionAt M s ↦ bellmanActionVal M γ v a.1) := by
  unfold optBellmanOp; dsimp only
  have hinst : inst = @instFintypeActionAt M _ (Classical.decEq M.S) s := Subsingleton.elim _ _
  subst hinst; rfl

/-- Every fiber action $a \in \psi^{-1}(s)$ has `bellmanActionVal` bounded by `optBellmanOp`. -/
lemma bellmanActionVal_le_optBellmanOp (γ : ℝ) (v : M.S → ℝ) (s : M.S) (a : ActionAt M s) :
    bellmanActionVal M γ v a.1 ≤ optBellmanOp M hψ γ v s := by
  classical
  rw [optBellmanOp_apply]
  exact Finset.le_sup' (fun b : ActionAt M s ↦ bellmanActionVal M γ v b.1) (Finset.mem_univ a)

/-- Pointwise upper-bound characterization of `optBellmanOp`. -/
lemma optBellmanOp_le_iff (γ : ℝ) (v w : M.S → ℝ) : optBellmanOp M hψ γ v ≤ w ↔
    ∀ (s : M.S) (a : ActionAt M s), bellmanActionVal M γ v a.1 ≤ w s := by
  classical
  refine ⟨fun h s a ↦ (bellmanActionVal_le_optBellmanOp M hψ γ v s a).trans (h s), fun h s ↦ ?_⟩
  rw [optBellmanOp_apply]
  exact Finset.sup'_le (have := actionAt_nonempty hψ s; Finset.univ_nonempty) _ fun a _ ↦ h s a

/-- At each state $s \in S$, some action $a \in \psi^{-1}(s)$ attains `optBellmanOp`. -/
lemma exists_actionAt_bellmanActionVal_eq_optBellmanOp (γ : ℝ) (v : M.S → ℝ) (s : M.S) :
    ∃ a : ActionAt M s, bellmanActionVal M γ v a.1 = optBellmanOp M hψ γ v s := by
  classical
  have : Nonempty (ActionAt M s) := actionAt_nonempty hψ s
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b : ActionAt M s ↦ bellmanActionVal M γ v b.1)
  exact ⟨a, by rw [optBellmanOp_apply, ha]⟩

/-- Every policy Bellman operator is bounded above by `optBellmanOp`. -/
lemma policyBellmanOp_le_optBellmanOp (γ : ℝ) (π : Policy M) (v : M.S → ℝ) :
    policyBellmanOp M γ π v ≤ optBellmanOp M hψ γ v :=
  fun s ↦ bellmanActionVal_le_optBellmanOp M hψ γ v s (π.actionAt s)

/-- For $\gamma \ge 0$, `optBellmanOp` is monotone in the continuation value vector. -/
theorem optBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (optBellmanOp M hψ γ) :=
  fun _ _ hvw ↦ (optBellmanOp_le_iff M hψ γ _ _).mpr fun s a ↦
    (bellmanActionVal_mono hγ₀ hvw a.1).trans (bellmanActionVal_le_optBellmanOp M hψ γ _ s a)

section OptValueAndPolicy
variable [MeasurableSingletonClass M.S]

/-- Constant-shift equivariance $T^*(v + c\,\mathbf{1}_S) = T^* v + \gamma c\,\mathbf{1}_S$. -/
theorem optBellmanOp_add_const (γ : ℝ) (v : M.S → ℝ) (c : ℝ) :
    optBellmanOp M hψ γ (v + Function.const M.S c) =
      optBellmanOp M hψ γ v + Function.const M.S (γ * c) := by
  ext s; apply le_antisymm
  · exact ((optBellmanOp_le_iff M hψ γ _ _).mpr fun s' a ↦ by
      rw [bellmanActionVal_add_const, Pi.add_apply, Function.const_apply]
      linarith [bellmanActionVal_le_optBellmanOp M hψ γ v s' a]) s
  · obtain ⟨a, ha⟩ := exists_actionAt_bellmanActionVal_eq_optBellmanOp M hψ γ v s
    rw [Pi.add_apply, Function.const_apply, ← ha, ← bellmanActionVal_add_const]
    exact bellmanActionVal_le_optBellmanOp M hψ γ (v + Function.const M.S c) s a

/-- Supremum-norm Lipschitz bound $\|T^* v - T^* w\|_\infty \le \gamma \|v - w\|_\infty$. -/
theorem norm_optBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (v w : M.S → ℝ) :
    ‖optBellmanOp M hψ γ v - optBellmanOp M hψ γ w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (optBellmanOp_mono M hψ hγ₀)
    (optBellmanOp_add_const M hψ γ) v w

/-- For $\gamma \in [0, 1)$, `optBellmanOp M hψ γ` is a $\gamma$-contraction on `M.S → ℝ`. -/
theorem contractingWith_optBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optBellmanOp M hψ γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_optBellmanOp_sub_le M hψ hγ₀)

/-- Unique optimal Bellman value function $v^* \in \mathbb{R}^S$ for $\gamma \in [0, 1)$. -/
noncomputable def optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : M.S → ℝ :=
  (contractingWith_optBellmanOp M hψ hγ₀ hγ₁).fixedPoint (optBellmanOp M hψ γ)

/-- Definitional unfolding of `optValue`. -/
lemma optValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : optValue M hψ hγ₀ hγ₁ =
    (contractingWith_optBellmanOp M hψ hγ₀ hγ₁).fixedPoint
      (optBellmanOp M hψ γ) := by unfold optValue; rfl

/-- Bellman optimality equation $T^* v^* = v^*$ for `optValue`. -/
@[simp] theorem optBellmanOp_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optBellmanOp M hψ γ (optValue M hψ hγ₀ hγ₁) = optValue M hψ hγ₀ hγ₁ :=
  (contractingWith_optBellmanOp M hψ hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optValue`: any fixed point of `optBellmanOp` equals `optValue`. -/
theorem optValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : M.S → ℝ}
    (hv : optBellmanOp M hψ γ v = v) : v = optValue M hψ hγ₀ hγ₁ :=
  (contractingWith_optBellmanOp M hψ hγ₀ hγ₁).fixedPoint_unique hv

/-- Superharmonic verification for $T^*$: if $T^* v \le v$, then $v^* \le v$. -/
theorem optValue_le_of_optBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : M.S → ℝ}
    (hv : optBellmanOp M hψ γ v ≤ v) : optValue M hψ hγ₀ hγ₁ ≤ v :=
  fixedPoint_le_of_op_le (optBellmanOp_mono M hψ hγ₀)
    (contractingWith_optBellmanOp M hψ hγ₀ hγ₁) hv

/-- Subharmonic verification for $T^*$: if $v \le T^* v$, then $v \le v^*$. -/
theorem le_optValue_of_le_optBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : M.S → ℝ}
    (hv : v ≤ optBellmanOp M hψ γ v) : v ≤ optValue M hψ hγ₀ hγ₁ :=
  le_fixedPoint_of_le_op (optBellmanOp_mono M hψ hγ₀)
    (contractingWith_optBellmanOp M hψ hγ₀ hγ₁) hv
end OptValueAndPolicy
end OptBellman

section GreedyAndMaxAction
/-- Action-maximization predicate at state $s \in S$: $a \in \psi^{-1}(s)$ maximizes
`bellmanActionVal M γ v` over `ActionAt M s`. -/
def IsMaximizingAction (M : MDP.{u, v}) [Fintype M.S] (γ : ℝ) (v : M.S → ℝ) (s : M.S)
    (a : ActionAt M s) : Prop :=
  ∀ b : ActionAt M s, bellmanActionVal M γ v b.1 ≤ bellmanActionVal M γ v a.1

/-- Definitional unfolding of `IsMaximizingAction`. -/
lemma isMaximizingAction_def (M : MDP.{u, v}) [Fintype M.S] (γ : ℝ) (v : M.S → ℝ) (s : M.S)
    (a : ActionAt M s) : IsMaximizingAction M γ v s a = (∀ b : ActionAt M s,
      bellmanActionVal M γ v b.1 ≤ bellmanActionVal M γ v a.1) := by
  unfold IsMaximizingAction; rfl

/-- Characterization of `IsMaximizingAction`. -/
@[simp] lemma isMaximizingAction_iff {M : MDP.{u, v}} [Fintype M.S] {γ : ℝ} {v : M.S → ℝ}
    {s : M.S} {a : ActionAt M s} : IsMaximizingAction M γ v s a ↔ (∀ b : ActionAt M s,
      bellmanActionVal M γ v b.1 ≤ bellmanActionVal M γ v a.1) := by
  unfold IsMaximizingAction; rfl

/-- On finite action spaces with surjective $\psi$, `a` is maximizing at $s$ iff it attains
`optBellmanOp`. -/
lemma isMaximizingAction_iff_bellmanActionVal_eq_optBellmanOp {M : MDP.{u, v}} [Fintype M.S]
    [Fintype M.A] (hψ : Function.Surjective M.ψ) {γ : ℝ} {v : M.S → ℝ} {s : M.S}
    {a : ActionAt M s} :
    IsMaximizingAction M γ v s a ↔ bellmanActionVal M γ v a.1 = optBellmanOp M hψ γ v s := by
  refine ⟨fun h ↦ le_antisymm (bellmanActionVal_le_optBellmanOp M hψ γ v s a) ?_,
    fun h b ↦ h ▸ bellmanActionVal_le_optBellmanOp M hψ γ v s b⟩
  classical
  rw [optBellmanOp_apply]
  exact Finset.sup'_le (have := actionAt_nonempty hψ s; Finset.univ_nonempty) _ fun b _ ↦ h b

/-- A policy $\pi$ is greedy with respect to $v : S \to \mathbb{R}$ if $T^\pi v = T^* v$. -/
def IsGreedyPolicy (M : MDP.{u, v}) [Fintype M.S] [Fintype M.A]
    (hψ : Function.Surjective M.ψ) (γ : ℝ) (v : M.S → ℝ) (π : Policy M) : Prop :=
  policyBellmanOp M γ π v = optBellmanOp M hψ γ v

/-- Definitional unfolding of `IsGreedyPolicy`. -/
lemma isGreedyPolicy_def (M : MDP.{u, v}) [Fintype M.S] [Fintype M.A]
    (hψ : Function.Surjective M.ψ) (γ : ℝ) (v : M.S → ℝ) (π : Policy M) :
    IsGreedyPolicy M hψ γ v π =
      (policyBellmanOp M γ π v = optBellmanOp M hψ γ v) := by unfold IsGreedyPolicy; rfl

/-- Characterization of `IsGreedyPolicy`. -/
@[simp] lemma isGreedyPolicy_iff {M : MDP.{u, v}} [Fintype M.S] [Fintype M.A]
    {hψ : Function.Surjective M.ψ} {γ : ℝ} {v : M.S → ℝ} {π : Policy M} :
    IsGreedyPolicy M hψ γ v π ↔
      policyBellmanOp M γ π v = optBellmanOp M hψ γ v := by unfold IsGreedyPolicy; rfl

/-- Pointwise maximization characterization of `IsGreedyPolicy`. -/
lemma isGreedyPolicy_iff_forall {M : MDP.{u, v}} [Fintype M.S] [Fintype M.A]
    {hψ : Function.Surjective M.ψ} {γ : ℝ} {v : M.S → ℝ} {π : Policy M} :
    IsGreedyPolicy M hψ γ v π ↔ ∀ (s : M.S) (a : ActionAt M s),
        bellmanActionVal M γ v a.1 ≤ bellmanActionVal M γ v (π.act s) := by
  rw [isGreedyPolicy_iff, funext_iff]
  refine ⟨fun h s a ↦ ?_, fun h s ↦
    le_antisymm (policyBellmanOp_le_optBellmanOp M hψ γ π v s) ?_⟩
  · rw [← policyBellmanOp_apply M γ π v s, h s]
    exact bellmanActionVal_le_optBellmanOp M hψ γ v s a
  · classical
    rw [optBellmanOp_apply, policyBellmanOp_apply]
    exact Finset.sup'_le (have := actionAt_nonempty hψ s; Finset.univ_nonempty) _ fun a _ ↦ h s a

/-- `IsGreedyPolicy` holds iff `π.actionAt s` is a maximizing action at every state $s$. -/
lemma isGreedyPolicy_iff_isMaximizingAction {M : MDP.{u, v}} [Fintype M.S] [Fintype M.A]
    {hψ : Function.Surjective M.ψ} {γ : ℝ} {v : M.S → ℝ} {π : Policy M} :
    IsGreedyPolicy M hψ γ v π ↔ ∀ s : M.S, IsMaximizingAction M γ v s (π.actionAt s) :=
  isGreedyPolicy_iff_forall

section GreedyPolicies
variable (M : MDP.{u, v}) [Fintype M.S] [Fintype M.A] (hψ : Function.Surjective M.ψ)

/-- Canonical deterministic greedy policy maximizing `bellmanActionVal M γ v` on each fiber. -/
noncomputable def greedyPolicy (γ : ℝ) (v : M.S → ℝ) : Policy M where
  act s := (exists_actionAt_bellmanActionVal_eq_optBellmanOp M hψ γ v s).choose.1
  ψ_eq s := (exists_actionAt_bellmanActionVal_eq_optBellmanOp M hψ γ v s).choose.2

/-- Evaluating `bellmanActionVal` at `greedyPolicy` attains `optBellmanOp`. -/
lemma bellmanActionVal_greedyPolicy (γ : ℝ) (v : M.S → ℝ) (s : M.S) :
    bellmanActionVal M γ v ((greedyPolicy M hψ γ v).act s) = optBellmanOp M hψ γ v s :=
  (exists_actionAt_bellmanActionVal_eq_optBellmanOp M hψ γ v s).choose_spec

/-- `greedyPolicy M hψ γ v` is greedy with respect to $v$. -/
theorem isGreedyPolicy_greedyPolicy (γ : ℝ) (v : M.S → ℝ) :
    IsGreedyPolicy M hψ γ v (greedyPolicy M hψ γ v) := by
  rw [isGreedyPolicy_iff]; ext s; exact bellmanActionVal_greedyPolicy M hψ γ v s

variable [MeasurableSingletonClass M.S]

/-- Every policy greedy with respect to `optValue` attains `optValue`. -/
theorem policyValue_eq_optValue_of_isGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Policy M} (hπ : IsGreedyPolicy M hψ γ (optValue M hψ hγ₀ hγ₁) π) :
    policyValue M hγ₀ hγ₁ π = optValue M hψ hγ₀ hγ₁ := by
  symm; apply policyValue_unique; rw [isGreedyPolicy_iff] at hπ; rw [hπ, optBellmanOp_optValue]

/-- Every stationary policy satisfies $v^\pi \le v^*$. -/
theorem policyValue_le_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy M) :
    policyValue M hγ₀ hγ₁ π ≤ optValue M hψ hγ₀ hγ₁ :=
  policyValue_le_of_policyBellmanOp_le M hγ₀ hγ₁ π
    ((policyBellmanOp_le_optBellmanOp M hψ γ π _).trans_eq (optBellmanOp_optValue M hψ hγ₀ hγ₁))

/-- Existence of an optimal stationary deterministic policy attaining `optValue`. -/
theorem exists_policyValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ π : Policy M, policyValue M hγ₀ hγ₁ π = optValue M hψ hγ₀ hγ₁ :=
  ⟨greedyPolicy M hψ γ (optValue M hψ hγ₀ hγ₁),
    policyValue_eq_optValue_of_isGreedyPolicy M hψ hγ₀ hγ₁ (isGreedyPolicy_greedyPolicy M hψ γ _)⟩

/-- A policy $\pi$ attains $v^*$ if and only if $\pi$ is greedy with respect to $v^*$. -/
theorem isGreedyPolicy_optValue_iff_policyValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy M) : IsGreedyPolicy M hψ γ (optValue M hψ hγ₀ hγ₁) π ↔
      policyValue M hγ₀ hγ₁ π = optValue M hψ hγ₀ hγ₁ := by
  refine ⟨fun hπ ↦ policyValue_eq_optValue_of_isGreedyPolicy M hψ hγ₀ hγ₁ hπ, fun h ↦ ?_⟩
  have hfix := policyBellmanOp_policyValue M hγ₀ hγ₁ π
  rw [h] at hfix
  exact isGreedyPolicy_iff.mpr (hfix.trans (optBellmanOp_optValue M hψ hγ₀ hγ₁).symm)

end GreedyPolicies
end GreedyAndMaxAction

/-! ### Full-Subprocess Invariance of Bellman Operators and Values -/

section SubprocessInvariance
/-- Along any MDP morphism $m = (f, g) \colon \mathcal{M}_1 \to \mathcal{M}_2$ between finite
state spaces with measurable singletons, Bellman evaluation of $g(a_1)$ against $v_2$ equals
that of $a_1$ against $v_2 \circ f$. -/
theorem bellmanActionVal_map {M₁ M₂ : MDP.{u, v}} [Fintype M₁.S] [Fintype M₂.S]
    [MeasurableSingletonClass M₁.S] [MeasurableSingletonClass M₂.S]
    (m : M₁ ⟶ M₂) (γ : ℝ) (v₂ : M₂.S → ℝ) (a₁ : M₁.A) :
    bellmanActionVal M₂ γ v₂ (m.g a₁) = bellmanActionVal M₁ γ (v₂ ∘ m.f) a₁ := by
  classical
  rw [bellmanActionVal_eq_add, bellmanActionVal_eq_add, MDP.compat_R_apply]
  congr 2
  have hfiber : ∀ s₂' : M₂.S,
      ((M₂.T (m.g a₁) : Measure M₂.S) {s₂'}).toReal * v₂ s₂' =
        ∑ s₁' ∈ Finset.univ.filter (fun x : M₁.S ↦ m.f x = s₂'),
          ((M₁.T a₁ : Measure M₁.S) {s₁'}).toReal * v₂ (m.f s₁') := by
    intro s₂'
    have hpre : m.f ⁻¹' ({s₂'} : Set M₂.S) =
        ⋃ s₁' ∈ Finset.univ.filter (fun x : M₁.S ↦ m.f x = s₂'), ({s₁'} : Set M₁.S) := by
      ext s₁'; simp [eq_comm]
    have hmeas :
        (M₁.T a₁ : Measure M₁.S) (m.f ⁻¹' ({s₂'} : Set M₂.S)) =
          ∑ s₁' ∈ Finset.univ.filter (fun x : M₁.S ↦ m.f x = s₂'),
            (M₁.T a₁ : Measure M₁.S) {s₁'} := by
      rw [hpre]
      exact measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i _ ↦ measurableSet_singleton i)
    rw [m.compat_T a₁, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply m.measurable_f (measurableSet_singleton s₂'), hmeas,
      ENNReal.toReal_sum (fun s₁' _ ↦ measure_ne_top _ {s₁'}), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s₁' hs₁' ↦ by
      rw [(Finset.mem_filter.mp hs₁').2]
  simp_rw [hfiber]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁' ↦ ((M₁.T a₁ : Measure M₁.S) {s₁'}).toReal * v₂ (m.f s₁'))

/-- Along a morphism $m = (f, g) \colon \mathcal{M}_1 \to \mathcal{M}_2$ with injective $f$,
Bellman evaluation of $g(a_1)$ against $v_2$ equals that of $a_1$ against $v_2 \circ f$. -/
theorem bellmanActionVal_map_of_injective {M₁ M₂ : MDP.{u, v}} [Fintype M₁.S] [Fintype M₂.S]
    [MeasurableSingletonClass M₂.S] {m : M₁ ⟶ M₂} (hf : Function.Injective m.f)
    (γ : ℝ) (v₂ : M₂.S → ℝ) (a₁ : M₁.A) :
    bellmanActionVal M₂ γ v₂ (m.g a₁) = bellmanActionVal M₁ γ (v₂ ∘ m.f) a₁ := by
  classical
  rw [bellmanActionVal_def, bellmanActionVal_def]
  have hzero : ∀ s₂' ∈ (Finset.univ : Finset M₂.S), s₂' ∉ (Finset.univ : Finset M₁.S).image m.f →
      ((M₂.T (m.g a₁) : Measure M₂.S) {s₂'}).toReal * (M₂.R (m.g a₁) + γ * v₂ s₂') = 0 := by
    intro s₂' _ hs₂'
    have hpre : m.f ⁻¹' ({s₂'} : Set M₂.S) = ∅ := by
      ext s₁'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun hEq ↦ hs₂' (Finset.mem_image.mpr ⟨s₁', Finset.mem_univ s₁', hEq⟩)
    rw [m.compat_T a₁, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply m.measurable_f (measurableSet_singleton s₂'), hpre, measure_empty,
      ENNReal.toReal_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset M₁.S).image m.f)) hzero,
    Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  refine Finset.sum_congr rfl fun s₁' _ ↦ ?_
  have hpre : m.f ⁻¹' ({m.f s₁'} : Set M₂.S) = {s₁'} := by ext x; simp [hf.eq_iff]
  rw [m.compat_T a₁, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply m.measurable_f (measurableSet_singleton (m.f s₁')), hpre,
    MDP.compat_R_apply m a₁, Function.comp_apply]

/-- Along a full subprocess morphism $m \colon \mathcal{M}_1 \to \mathcal{M}_2$, the optimal
Bellman operator restricts along $f$:
$(T^*_{\mathcal{M}_2} v_2) \circ f = T^*_{\mathcal{M}_1} (v_2 \circ f)$. -/
theorem optBellmanOp_comp_eq_of_isFullSubprocessMor {M₁ M₂ : MDP.{u, v}}
    [Fintype M₁.S] [Fintype M₂.S] [MeasurableSingletonClass M₂.S] [Fintype M₁.A] [Fintype M₂.A]
    (hψ₁ : Function.Surjective M₁.ψ) (hψ₂ : Function.Surjective M₂.ψ)
    {m : M₁ ⟶ M₂} (hm : IsFullSubprocessMor m) (γ : ℝ) (v₂ : M₂.S → ℝ) :
    optBellmanOp M₂ hψ₂ γ v₂ ∘ m.f = optBellmanOp M₁ hψ₁ γ (v₂ ∘ m.f) := by
  have hf : Function.Injective m.f := (isFullSubprocessMor_iff.mp hm).1.1
  ext s₁; apply le_antisymm
  · obtain ⟨a₂, ha₂⟩ := exists_actionAt_bellmanActionVal_eq_optBellmanOp M₂ hψ₂ γ v₂ (m.f s₁)
    obtain ⟨a₁, ha₁⟩ := (isFullSubprocessMor_iff.mp hm).2 a₂.1 s₁ a₂.2
    have hψa₁ : M₁.ψ a₁ = s₁ := hf (by rw [← MDP.compat_ψ_apply m a₁, ha₁, a₂.2])
    rw [Function.comp_apply, ← ha₂, ← ha₁, bellmanActionVal_map_of_injective hf]
    exact bellmanActionVal_le_optBellmanOp M₁ hψ₁ γ (v₂ ∘ m.f) s₁ ⟨a₁, hψa₁⟩
  · obtain ⟨a₁, ha₁⟩ := exists_actionAt_bellmanActionVal_eq_optBellmanOp M₁ hψ₁ γ (v₂ ∘ m.f) s₁
    rw [← ha₁, ← bellmanActionVal_map_of_injective hf]
    exact bellmanActionVal_le_optBellmanOp M₂ hψ₂ γ v₂ (m.f s₁)
      ⟨m.g a₁.1, by rw [MDP.compat_ψ_apply, a₁.2]⟩

/-- Along a full subprocess morphism $m \colon \mathcal{M}_1 \to \mathcal{M}_2$, the optimal
value function restricts along $f$: $v^*_{\mathcal{M}_2} \circ f = v^*_{\mathcal{M}_1}$. -/
theorem optValue_comp_eq_of_isFullSubprocessMor {M₁ M₂ : MDP.{u, v}}
    [Fintype M₁.S] [MeasurableSingletonClass M₁.S] [Fintype M₂.S] [MeasurableSingletonClass M₂.S]
    [Fintype M₁.A] [Fintype M₂.A] (hψ₁ : Function.Surjective M₁.ψ)
    (hψ₂ : Function.Surjective M₂.ψ) {m : M₁ ⟶ M₂} (hm : IsFullSubprocessMor m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optValue M₂ hψ₂ hγ₀ hγ₁ ∘ m.f = optValue M₁ hψ₁ hγ₀ hγ₁ := by
  apply optValue_unique
  rw [← optBellmanOp_comp_eq_of_isFullSubprocessMor hψ₁ hψ₂ hm γ, optBellmanOp_optValue]

/-- Along a full subprocess morphism $m \colon \mathcal{M}_1 \to \mathcal{M}_2$ with compatible
policies $g \circ \pi_1 = \pi_2 \circ f$, policy values restrict along $f$:
$v^{\pi_2}_{\mathcal{M}_2} \circ f = v^{\pi_1}_{\mathcal{M}_1}$. -/
theorem policyValue_comp_eq_of_isFullSubprocessMor {M₁ M₂ : MDP.{u, v}}
    [Fintype M₁.S] [MeasurableSingletonClass M₁.S] [Fintype M₂.S] [MeasurableSingletonClass M₂.S]
    {m : M₁ ⟶ M₂} (hm : IsFullSubprocessMor m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₁ : Policy M₁} {π₂ : Policy M₂}
    (hπ : ∀ s₁ : M₁.S, m.g (π₁.act s₁) = π₂.act (m.f s₁)) :
    policyValue M₂ hγ₀ hγ₁ π₂ ∘ m.f = policyValue M₁ hγ₀ hγ₁ π₁ := by
  have hf : Function.Injective m.f := (isFullSubprocessMor_iff.mp hm).1.1
  apply policyValue_unique
  have hop : policyBellmanOp M₁ γ π₁ (policyValue M₂ hγ₀ hγ₁ π₂ ∘ m.f) =
      policyBellmanOp M₂ γ π₂ (policyValue M₂ hγ₀ hγ₁ π₂) ∘ m.f := by
    ext s₁; simp only [Function.comp_apply, policyBellmanOp_apply, ← hπ s₁]
    exact (bellmanActionVal_map_of_injective hf γ _ (π₁.act s₁)).symm
  rw [hop, policyBellmanOp_policyValue]

/-- Along a full subprocess morphism $m \colon \mathcal{M}_1 \to \mathcal{M}_2$, an action
$a_1 \in \psi_1^{-1}(s_1)$ is maximizing for $v_2 \circ f$ iff $g(a_1)$ is maximizing for $v_2$
at $f(s_1)$. -/
theorem isMaximizingAction_map_iff_of_isFullSubprocessMor {M₁ M₂ : MDP.{u, v}}
    [Fintype M₁.S] [Fintype M₂.S] [MeasurableSingletonClass M₂.S]
    {m : M₁ ⟶ M₂} (hm : IsFullSubprocessMor m) (γ : ℝ) (v₂ : M₂.S → ℝ)
    {s₁ : M₁.S} (a₁ : ActionAt M₁ s₁) :
    IsMaximizingAction M₂ γ v₂ (m.f s₁) ⟨m.g a₁.1, by simp [a₁.2]⟩ ↔
      IsMaximizingAction M₁ γ (v₂ ∘ m.f) s₁ a₁ := by
  have hf : Function.Injective m.f := (isFullSubprocessMor_iff.mp hm).1.1
  refine ⟨fun h b₁ ↦ ?_, fun h b₂ ↦ ?_⟩
  · have hle := h ⟨m.g b₁.1, by simp [b₁.2]⟩; dsimp only at hle
    rwa [bellmanActionVal_map_of_injective hf, bellmanActionVal_map_of_injective hf] at hle
  · obtain ⟨b₁, hb₁⟩ := (isFullSubprocessMor_iff.mp hm).2 b₂.1 s₁ b₂.2
    have hψb₁ : M₁.ψ b₁ = s₁ := hf (by rw [← MDP.compat_ψ_apply m b₁, hb₁, b₂.2])
    have hle := h ⟨b₁, hψb₁⟩; dsimp only at hle
    rwa [← hb₁, bellmanActionVal_map_of_injective hf, bellmanActionVal_map_of_injective hf]
end SubprocessInvariance

end Papers.arxiv_2408_13376
