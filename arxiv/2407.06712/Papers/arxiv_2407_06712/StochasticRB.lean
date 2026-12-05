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
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.MarkovGame.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Reward Balancing: Action Operators, Generative Model, and Iterates

Action-space Bellman resolvents, generative-model product sample spaces, empirical transition
matrices, and Stochastic Reward Balancing (RB-S) reward and policy iterates for finite discounted
Markov Decision Processes with unknown transition dynamics in *MDP Geometry, Normalization and
Reward Balancing Solvers* (`arXiv:2407.06712v1`), proved under standard Lean axioms.

## Main declarations

* Action-based operators: `actionStateMax`, `actionPolicyMatrix`, `qVal`, `qVal_eq_inv_mulVec`,
  `actionPolicyMatrix_mulVec_const_fiber`, `policyVal_sub_le_of_qVal_sub_le`,
  `isEpsOptimalPolicy_of_qVal_sub_lt`.
* Generative-model space & empirical matrices: `SampleSpace`, `sampleMeasure`,
  `sampleStateMatrix`, `sampleAvgStateMatrix`, `sampleStepMatrix`, `sampleAvgMatrix`.
* Stochastic RB-S iterates & invariants: `stochRbsReward`, `stochRbsReward_nonpos`,
  `stateMinMaxReward`, `rMin_stochRbsReward_succ_ge`, `rMin_stochRbsReward_ge`,
  `greedyRewardPolicy`, `stochRbsGreedyPolicy`.

## Source correspondence

* Section 4.1 (`main.tex`, lines 439–463) and Appendix B.4
  (lines 794–860, Algorithm 2 `alg:stoch_rbs`): generative-model transition sampling and
  Stochastic RB-S iterate definition.
* Appendix B.4, Proposition B.2 (`prop:r_gamma_contract`, lines 830–840):
  `rMin_stochRbsReward_succ_ge` and `rMin_stochRbsReward_ge`.
* Appendix B.4, Proposition B.3 (`prop:nonp`, lines 844–852): `stochRbsReward_nonpos`.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-- Any surjection from `A` onto a nonempty state space `S` witnesses nonemptiness of `A`. -/
lemma nonempty_of_surjective {S A : Type*} [Nonempty S] {st : A → S}
    (hst : Function.Surjective st) : Nonempty A :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨a, _⟩ := hst s; ⟨a⟩

/-! ### 1. Action-Based Operators and Q-Value Resolvent -/

section ActionOperators

variable {S A : Type*}

/-- Action-based statewise maximum reward $R(a) = \max_{b : \mathrm{st}(b) = \mathrm{st}(a)} r^b$.
-/
noncomputable def actionStateMax [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) (a : A) : ℝ :=
  stateMaxReward st hst r (st a)

lemma actionStateMax_def [Fintype A] (st : A → S) (hst : Function.Surjective st) (r : A → ℝ) :
    actionStateMax st hst r = fun a ↦ stateMaxReward st hst r (st a) := by rfl

@[simp, grind =]
lemma actionStateMax_apply [Fintype A] (st : A → S) (hst : Function.Surjective st) (r : A → ℝ)
    (a : A) : actionStateMax st hst r a = stateMaxReward st hst r (st a) := by rfl

lemma le_actionStateMax [Fintype A] {st : A → S} (hst : Function.Surjective st) (r : A → ℝ)
    (a : A) : r a ≤ actionStateMax st hst r a := by
  rw [actionStateMax_apply]; exact le_stateMaxReward hst r a

lemma actionStateMax_nonpos_of_nonpos [Fintype A] {st : A → S} (hst : Function.Surjective st)
    {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) (a : A) : actionStateMax st hst r a ≤ 0 := by
  rw [actionStateMax_apply]
  obtain ⟨b, -, hb⟩ := exists_action_stateMaxReward_eq hst r (st a)
  exact hb ▸ hr b

lemma neg_rMax_le_actionStateMax [Fintype S] [Nonempty S] [Fintype A] {st : A → S}
    (hst : Function.Surjective st) (r : A → ℝ) (a : A) :
    -rMax st hst r ≤ actionStateMax st hst r a := by
  rw [actionStateMax_apply]; exact neg_rMax_le_stateMaxReward hst r (st a)

/-- Action-to-action transition matrix $P_\pi \in \mathbb{R}^{A \times A}$ with entry
$P(s' \mid a)$ when $b = \pi(s')$ for $s' = \mathrm{st}(b)$, and $0$ otherwise. -/
noncomputable def actionPolicyMatrix {st : A → S} (P : A → PMF S) (π : Policy st) :
    Matrix A A ℝ := by
  classical exact Matrix.of fun a b ↦ if π (st b) = b then (P a (st b)).toReal else 0

lemma actionPolicyMatrix_def [DecidableEq A] {st : A → S} (P : A → PMF S) (π : Policy st) :
    actionPolicyMatrix P π =
      Matrix.of fun a b ↦ if π (st b) = b then (P a (st b)).toReal else 0 := by
  classical ext a b; simp [actionPolicyMatrix]

@[simp, grind =]
lemma actionPolicyMatrix_apply [DecidableEq A] {st : A → S} (P : A → PMF S) (π : Policy st)
    (a b : A) :
    actionPolicyMatrix P π a b = if π (st b) = b then (P a (st b)).toReal else 0 := by
  rw [actionPolicyMatrix_def, Matrix.of_apply]

lemma actionPolicyMatrix_apply_self {st : A → S} (P : A → PMF S) (π : Policy st) (a : A)
    (s : S) : actionPolicyMatrix P π a (π s) = (P a s).toReal := by
  classical simp [actionPolicyMatrix_apply, π.apply_st s]

lemma actionPolicyMatrix_apply_ne {st : A → S} (P : A → PMF S) (π : Policy st) (a b : A)
    (h : π (st b) ≠ b) : actionPolicyMatrix P π a b = 0 := by
  classical simp [actionPolicyMatrix_apply, h]

/-- Evaluating `(actionPolicyMatrix P π *ᵥ f) a` collapses to a state sum along `π`. -/
theorem actionPolicyMatrix_mulVec [Fintype S] [Fintype A] {st : A → S} (P : A → PMF S)
    (π : Policy st) (f : A → ℝ) (a : A) :
    (actionPolicyMatrix P π *ᵥ f) a = ∑ s' : S, (P a s').toReal * f (π s') := by
  classical
  simp only [Matrix.mulVec, dotProduct, actionPolicyMatrix_apply, ite_mul, zero_mul,
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun b _ ↦ st b) (fun _ _ ↦ Finset.mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ h ↦ by
      rw [← (Finset.mem_filter.mp hb₁).2, ← (Finset.mem_filter.mp hb₂).2, h])
    (fun s' _ ↦ ⟨π s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π.apply_st s']⟩,
      π.apply_st s'⟩)
    fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]

/-- Fiber-constant vectors yield policy-independent products `P_π R = ∑ s', P(s' | a) f(s')`. -/
theorem actionPolicyMatrix_mulVec_const_fiber [Fintype S] [Fintype A] {st : A → S}
    (P : A → PMF S) (π : Policy st) {R : A → ℝ} {f : S → ℝ} (hR : ∀ b : A, R b = f (st b))
    (a : A) : (actionPolicyMatrix P π *ᵥ R) a = ∑ s' : S, (P a s').toReal * f s' := by
  rw [actionPolicyMatrix_mulVec]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [hR (π s'), π.apply_st s']

/-- Every action-to-action policy matrix $P_\pi$ is row-stochastic. -/
theorem isStochasticMatrix_actionPolicyMatrix [Finite S] [Fintype A] {st : A → S}
    (P : A → PMF S) (π : Policy st) : IsStochasticMatrix (actionPolicyMatrix P π) := by
  let := Fintype.ofFinite S
  classical
  rw [isStochasticMatrix_iff]
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [actionPolicyMatrix_apply]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · simpa [Matrix.mulVec, dotProduct] using actionPolicyMatrix_mulVec P π (fun _ ↦ 1) a

/-- Action $Q$-value vector $Q^\pi(a) = r(a) + \gamma \sum_{s'} P(s' \mid a)\,V^\pi(s')$. -/
noncomputable def qVal [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) (a : A) : ℝ :=
  r a + γ * ∑ s' : S, (P a s').toReal * policyVal P r hγ₀ hγ₁ π s'

lemma qVal_def [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy st) :
    qVal P r hγ₀ hγ₁ π =
      fun a ↦ r a + γ * ∑ s' : S, (P a s').toReal * policyVal P r hγ₀ hγ₁ π s' := by rfl

@[simp, grind =]
lemma qVal_apply [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy st) (a : A) :
    qVal P r hγ₀ hγ₁ π a =
      r a + γ * ∑ s' : S, (P a s').toReal * policyVal P r hγ₀ hγ₁ π s' := by rfl

lemma qVal_apply_policy [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) (s : S) :
    qVal P r hγ₀ hγ₁ π (π s) = policyVal P r hγ₀ hγ₁ π s := by
  rw [qVal_apply, ← policyVal_eq_bellman]

/-- Action-space Bellman linear system `(1 - γ • actionPolicyMatrix P π) *ᵥ qVal = r`. -/
theorem one_sub_smul_actionPolicyMatrix_mulVec_qVal [Fintype S] [Fintype A] [DecidableEq A]
    {st : A → S} (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) : (1 - γ • actionPolicyMatrix P π) *ᵥ qVal P r hγ₀ hγ₁ π = r := by
  ext a
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, actionPolicyMatrix_mulVec]
  simp_rw [qVal_apply_policy]; rw [qVal_apply]; ring

/-- Resolvent formula $Q^\pi = (I - \gamma P_\pi)^{-1} r$. -/
theorem qVal_eq_inv_mulVec [Fintype S] [Fintype A] [DecidableEq A] {st : A → S}
    (P : A → PMF S) (r : A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    qVal P r hγ₀ hγ₁ π = (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ r := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_actionPolicyMatrix P π) hγ₀ hγ₁)
  calc qVal P r hγ₀ hγ₁ π
      = ((1 - γ • actionPolicyMatrix P π)⁻¹ * (1 - γ • actionPolicyMatrix P π)) *ᵥ
          qVal P r hγ₀ hγ₁ π := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ r := by
        rw [← Matrix.mulVec_mulVec, one_sub_smul_actionPolicyMatrix_mulVec_qVal]

/-- Reducing non-strict $\varepsilon$-optimality of $\pi$ to pairwise $Q$-value bounds at
policy actions $\pi' s$ and $\pi s$. -/
theorem policyVal_sub_le_of_qVal_sub_le [Fintype S] [Fintype A] {st : A → S} (P : A → PMF S)
    (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ε : ℝ} {π : Policy st}
    (h : ∀ (π' : Policy st) (s : S),
      qVal P r hγ₀ hγ₁ π' (π' s) - qVal P r hγ₀ hγ₁ π (π s) ≤ ε) :
    IsEpsOptimalLe P r hst hγ₀ hγ₁ ε π := by
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
  intro s; simpa only [qVal_apply_policy, hopt] using h πopt s

/-- Reducing strict $\varepsilon$-optimality of $\pi$ to pairwise $Q$-value bounds at policy
actions $\pi' s$ and $\pi s$. -/
theorem isEpsOptimalPolicy_of_qVal_sub_lt [Fintype S] [Fintype A] {st : A → S} (P : A → PMF S)
    (r : A → ℝ) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ε : ℝ} {π : Policy st}
    (h : ∀ (π' : Policy st) (s : S),
      qVal P r hγ₀ hγ₁ π' (π' s) - qVal P r hγ₀ hγ₁ π (π s) < ε) :
    IsEpsOptimalPolicy P r hst hγ₀ hγ₁ ε π := by
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
  intro s; simpa only [qVal_apply_policy, hopt] using h πopt s

end ActionOperators

/-! ### 2. Generative-Model Product Space and Stochastic RB-S Iterates -/

section StochasticRBDefs

variable {S A : Type*}

/-- Canonical sample space $\Omega = (\mathrm{Fin}\ T \times \mathrm{Fin}\ k \times A) \to S$
for $T$ steps of $k$-batch generative-model transition sampling across all actions. -/
abbrev SampleSpace (S A : Type*) (k T : ℕ) := Fin T × Fin k × A → S

/-- Product probability measure on `SampleSpace S A k T` whose `(l, i, a)` coordinate is
distributed as `P a`. -/
noncomputable def sampleMeasure [Fintype A] [MeasurableSpace S] (P : A → PMF S) (k T : ℕ) :
    Measure (SampleSpace S A k T) :=
  Measure.pi (fun p : Fin T × Fin k × A ↦ (P p.2.2).toMeasure)

lemma sampleMeasure_def [Fintype A] [MeasurableSpace S] (P : A → PMF S) (k T : ℕ) :
    sampleMeasure P k T = Measure.pi (fun p : Fin T × Fin k × A ↦ (P p.2.2).toMeasure) := by rfl

/-- `sampleMeasure P k T` is a probability measure on `SampleSpace S A k T`. -/
instance instIsProbabilityMeasureSampleMeasure [Fintype A] [MeasurableSpace S] (P : A → PMF S)
    (k T : ℕ) : IsProbabilityMeasure (sampleMeasure P k T) := by
  rw [sampleMeasure_def]; infer_instance

/-- Explicit theorem witness that `sampleMeasure P k T` is a probability measure. -/
theorem isProbabilityMeasure_sampleMeasure [Fintype A] [MeasurableSpace S] (P : A → PMF S)
    (k T : ℕ) : IsProbabilityMeasure (sampleMeasure P k T) := inferInstance

/-- Single-coordinate marginal probability under `sampleMeasure`. -/
theorem sampleMeasure_eval_singleton [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : A → PMF S) (k T : ℕ) (p : Fin T × Fin k × A) (s' : S) :
    sampleMeasure P k T {ω | ω p = s'} = P p.2.2 s' := by
  have hmp := measurePreserving_eval (fun q : Fin T × Fin k × A ↦ (P q.2.2).toMeasure) p
  rw [sampleMeasure_def, show {ω : SampleSpace S A k T | ω p = s'} = (fun ω ↦ ω p) ⁻¹' {s'} from
    rfl, hmp.measure_preimage (measurableSet_singleton s').nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ s' (measurableSet_singleton s')]

/-- One-hot action-to-state transition matrix $P_l^i \in \mathbb{R}^{A \times S}$ for batch
sample `i` at step `l`. -/
noncomputable def sampleStateMatrix {k T : ℕ} (l : Fin T) (i : Fin k)
    (ω : SampleSpace S A k T) : Matrix A S ℝ := by
  classical exact Matrix.of fun a s' ↦ if ω (l, i, a) = s' then 1 else 0

lemma sampleStateMatrix_def [DecidableEq S] {k T : ℕ} (l : Fin T) (i : Fin k)
    (ω : SampleSpace S A k T) :
    sampleStateMatrix l i ω = Matrix.of fun a s' ↦ if ω (l, i, a) = s' then 1 else 0 := by
  classical ext a s'; simp [sampleStateMatrix]

@[simp, grind =]
lemma sampleStateMatrix_apply [DecidableEq S] {k T : ℕ} (l : Fin T) (i : Fin k)
    (ω : SampleSpace S A k T) (a : A) (s' : S) :
    sampleStateMatrix l i ω a s' = if ω (l, i, a) = s' then 1 else 0 := by
  rw [sampleStateMatrix_def, Matrix.of_apply]

/-- Every single-sample empirical matrix `sampleStateMatrix l i ω` is row-stochastic. -/
theorem isStochasticMatrix_sampleStateMatrix [Fintype S] {k T : ℕ} (l : Fin T) (i : Fin k)
    (ω : SampleSpace S A k T) : IsStochasticMatrix (sampleStateMatrix l i ω) := by
  classical
  exact ⟨fun a s' ↦ by rw [sampleStateMatrix_apply]; split_ifs <;> norm_num,
    fun a ↦ by simp [sampleStateMatrix_apply]⟩

/-- Batch-averaged action-to-state transition matrix $P_l = \frac{1}{k}\sum_{i=1}^k P_l^i$. -/
noncomputable def sampleAvgStateMatrix {k T : ℕ} (l : Fin T) (ω : SampleSpace S A k T) :
    Matrix A S ℝ :=
  ((k : ℝ)⁻¹) • ∑ i : Fin k, sampleStateMatrix l i ω

lemma sampleAvgStateMatrix_def {k T : ℕ} (l : Fin T) (ω : SampleSpace S A k T) :
    sampleAvgStateMatrix l ω = ((k : ℝ)⁻¹) • ∑ i : Fin k, sampleStateMatrix l i ω := by rfl

@[simp, grind =]
lemma sampleAvgStateMatrix_apply [DecidableEq S] {k T : ℕ} (l : Fin T)
    (ω : SampleSpace S A k T) (a : A) (s' : S) :
    sampleAvgStateMatrix l ω a s' =
      (∑ i : Fin k, if ω (l, i, a) = s' then (1 : ℝ) else 0) / k := by
  simp [sampleAvgStateMatrix_def, Matrix.sum_apply, sampleStateMatrix_apply, div_eq_inv_mul]

/-- For `0 < k`, the batch-averaged matrix `sampleAvgStateMatrix l ω` is row-stochastic. -/
theorem isStochasticMatrix_sampleAvgStateMatrix [Fintype S] {k T : ℕ} (hk : 0 < k) (l : Fin T)
    (ω : SampleSpace S A k T) : IsStochasticMatrix (sampleAvgStateMatrix l ω) := by
  classical
  refine ⟨fun a s' ↦ ?_, fun a ↦ ?_⟩
  · rw [sampleAvgStateMatrix_apply]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg k)
  · simp only [sampleAvgStateMatrix_apply, ← Finset.sum_div]
    rw [Finset.sum_comm]; simp [hk.ne']

/-- One-hot action-to-action sampled transition matrix $P_l^i \in \mathbb{R}^{A \times A}$
mediated by policy $\pi$. -/
noncomputable def sampleStepMatrix {st : A → S} (π : Policy st) {k T : ℕ} (l : Fin T) (i : Fin k)
    (ω : SampleSpace S A k T) : Matrix A A ℝ := by
  classical exact Matrix.of fun a b ↦ if π (ω (l, i, a)) = b then 1 else 0

lemma sampleStepMatrix_def [DecidableEq A] {st : A → S} (π : Policy st) {k T : ℕ} (l : Fin T)
    (i : Fin k) (ω : SampleSpace S A k T) :
    sampleStepMatrix π l i ω = Matrix.of fun a b ↦ if π (ω (l, i, a)) = b then 1 else 0 := by
  classical ext a b; simp [sampleStepMatrix]

@[simp, grind =]
lemma sampleStepMatrix_apply [DecidableEq A] {st : A → S} (π : Policy st) {k T : ℕ} (l : Fin T)
    (i : Fin k) (ω : SampleSpace S A k T) (a b : A) :
    sampleStepMatrix π l i ω a b = if π (ω (l, i, a)) = b then 1 else 0 := by
  rw [sampleStepMatrix_def, Matrix.of_apply]

/-- Every single-sample action-to-action matrix `sampleStepMatrix π l i ω` is row-stochastic. -/
theorem isStochasticMatrix_sampleStepMatrix [Fintype A] {st : A → S} (π : Policy st) {k T : ℕ}
    (l : Fin T) (i : Fin k) (ω : SampleSpace S A k T) :
    IsStochasticMatrix (sampleStepMatrix π l i ω) := by
  classical
  exact ⟨fun a b ↦ by rw [sampleStepMatrix_apply]; split_ifs <;> norm_num,
    fun a ↦ by simp [sampleStepMatrix_apply]⟩

/-- Batch-averaged action-to-action sampled matrix $P_l = \frac{1}{k}\sum_{i=1}^k P_l^i$. -/
noncomputable def sampleAvgMatrix {st : A → S} (π : Policy st) {k T : ℕ} (l : Fin T)
    (ω : SampleSpace S A k T) : Matrix A A ℝ :=
  ((k : ℝ)⁻¹) • ∑ i : Fin k, sampleStepMatrix π l i ω

lemma sampleAvgMatrix_def {st : A → S} (π : Policy st) {k T : ℕ} (l : Fin T)
    (ω : SampleSpace S A k T) :
    sampleAvgMatrix π l ω = ((k : ℝ)⁻¹) • ∑ i : Fin k, sampleStepMatrix π l i ω := by rfl

@[simp, grind =]
lemma sampleAvgMatrix_apply [DecidableEq A] {st : A → S} (π : Policy st) {k T : ℕ} (l : Fin T)
    (ω : SampleSpace S A k T) (a b : A) :
    sampleAvgMatrix π l ω a b =
      (∑ i : Fin k, if π (ω (l, i, a)) = b then (1 : ℝ) else 0) / k := by
  simp [sampleAvgMatrix_def, Matrix.sum_apply, sampleStepMatrix_apply, div_eq_inv_mul]

/-- For `0 < k`, the batch-averaged matrix `sampleAvgMatrix π l ω` is row-stochastic. -/
theorem isStochasticMatrix_sampleAvgMatrix [Fintype A] {st : A → S} (π : Policy st) {k T : ℕ}
    (hk : 0 < k) (l : Fin T) (ω : SampleSpace S A k T) :
    IsStochasticMatrix (sampleAvgMatrix π l ω) := by
  classical
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [sampleAvgMatrix_apply]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg k)
  · simp only [sampleAvgMatrix_apply, ← Finset.sum_div]
    rw [Finset.sum_comm]; simp [hk.ne']

/-- Multiplying `sampleAvgMatrix` by a fiber-constant vector gives the empirical sample mean. -/
theorem sampleAvgMatrix_mulVec_const_fiber [Fintype A] {st : A → S} (π : Policy st) {k T : ℕ}
    (l : Fin T) (ω : SampleSpace S A k T) {R : A → ℝ} {f : S → ℝ}
    (hR : ∀ b : A, R b = f (st b)) (a : A) :
    (sampleAvgMatrix π l ω *ᵥ R) a = (∑ i : Fin k, f (ω (l, i, a))) / k := by
  classical
  simp only [Matrix.mulVec, dotProduct, sampleAvgMatrix_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hR (π (ω (l, i, a))), π.apply_st]

/-- Stochastic RB-S reward iterate $r_t(\omega) \in \mathbb{R}^A$ for $t \le T$:
$r_{l+1}(a) = r_l(a) - R_l(a) + \gamma \left(\frac{1}{k}\sum_{i=1}^k R_l(\omega(l, i, a))\right)$.
-/
noncomputable def stochRbsReward [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (k T : ℕ) : ℕ → SampleSpace S A k T → A → ℝ
  | 0, _, a => r₀ a
  | l + 1, ω, a =>
    if hl : l < T then
      let r := stochRbsReward st hst γ r₀ k T l ω
      r a - actionStateMax st hst r a +
        γ * (∑ i : Fin k, stateMaxReward st hst r (ω (⟨l, hl⟩, i, a))) / k
    else stochRbsReward st hst γ r₀ k T l ω a

@[simp, grind =]
lemma stochRbsReward_zero [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (k T : ℕ) (ω : SampleSpace S A k T) (a : A) :
    stochRbsReward st hst γ r₀ k T 0 ω a = r₀ a := by rfl

lemma stochRbsReward_zero_fun [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (k T : ℕ) (ω : SampleSpace S A k T) :
    stochRbsReward st hst γ r₀ k T 0 ω = r₀ := by ext a; exact stochRbsReward_zero ..

lemma stochRbsReward_succ_lt [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (k T : ℕ) {l : ℕ} (hl : l < T) (ω : SampleSpace S A k T) (a : A) :
    stochRbsReward st hst γ r₀ k T (l + 1) ω a =
      stochRbsReward st hst γ r₀ k T l ω a -
        actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω) a +
        γ * (∑ i : Fin k,
          stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) (ω (⟨l, hl⟩, i, a))) / k := by
  change (if hl' : l < T then _ else _) = _; simp [hl]

lemma stochRbsReward_succ_ge [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (k T : ℕ) {l : ℕ} (hl : T ≤ l) (ω : SampleSpace S A k T) (a : A) :
    stochRbsReward st hst γ r₀ k T (l + 1) ω a = stochRbsReward st hst γ r₀ k T l ω a := by
  change (if hl' : l < T then _ else _) = _; simp [Nat.not_lt.mpr hl]

/-- Nonpositivity invariant $r_t^a(\omega) \le 0$ for all steps $t$ and actions $a$. -/
theorem stochRbsReward_nonpos [Fintype A] (st : A → S) (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) (k T t : ℕ)
    (ω : SampleSpace S A k T) (a : A) : stochRbsReward st hst γ r₀ k T t ω a ≤ 0 := by
  induction t generalizing a with
  | zero => rw [stochRbsReward_zero]; exact hr₀ a
  | succ t ih =>
    by_cases ht : t < T
    · rw [stochRbsReward_succ_lt st hst γ r₀ k T ht]
      have h1 : stochRbsReward st hst γ r₀ k T t ω a -
          actionStateMax st hst (stochRbsReward st hst γ r₀ k T t ω) a ≤ 0 :=
        sub_nonpos.mpr (le_actionStateMax hst _ a)
      have h2 : ∑ i : Fin k, stateMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω)
          (ω (⟨t, ht⟩, i, a)) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
        obtain ⟨b, -, hb⟩ := exists_action_stateMaxReward_eq hst
          (stochRbsReward st hst γ r₀ k T t ω) (ω (⟨t, ht⟩, i, a))
        exact hb ▸ ih b
      linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ₀ h2)
        (Nat.cast_nonneg k)]
    · rw [stochRbsReward_succ_ge st hst γ r₀ k T (Nat.not_lt.mp ht)]; exact ih a

/-- Minimum over states of the statewise maximum reward $R^{\min} = \min_{s \in S} R(s)$. -/
noncomputable def stateMinMaxReward [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) (r : A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (stateMaxReward st hst r)

lemma stateMinMaxReward_def [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) (r : A → ℝ) :
    stateMinMaxReward st hst r =
      Finset.univ.inf' Finset.univ_nonempty (stateMaxReward st hst r) := by rfl

lemma stateMinMaxReward_eq_neg_rMax [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) (r : A → ℝ) :
    stateMinMaxReward st hst r = -rMax st hst r := by
  rw [stateMinMaxReward_def, rMax_def, neg_neg]

lemma stateMinMaxReward_le [Fintype S] [Nonempty S] [Fintype A] {st : A → S}
    (hst : Function.Surjective st) (r : A → ℝ) (s : S) :
    stateMinMaxReward st hst r ≤ stateMaxReward st hst r s := by
  rw [stateMinMaxReward_def]; exact Finset.inf'_le (stateMaxReward st hst r) (Finset.mem_univ s)

/-- One-step contraction lower bound $R^{\min}_{l+1} \ge \gamma R^{\min}_l$ for $l < T$. -/
theorem rMin_stochRbsReward_succ_ge [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T l : ℕ} (hl : l < T) (ω : SampleSpace S A k T) :
    γ * stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) ≤
      stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T (l + 1) ω) := by
  have hle_min : stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) ≤ 0 := by
    rw [stateMinMaxReward_eq_neg_rMax]
    linarith [rMax_nonneg_of_nonpos hst (stochRbsReward_nonpos st hst hγ₀ hr₀ k T l ω)]
  rw [stateMinMaxReward_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
  obtain ⟨a, hsa, ha_eq⟩ :=
    exists_action_stateMaxReward_eq hst (stochRbsReward st hst γ r₀ k T l ω) s
  refine le_trans ?_ (hsa ▸ le_stateMaxReward hst (stochRbsReward st hst γ r₀ k T (l + 1) ω) a)
  rw [stochRbsReward_succ_lt st hst γ r₀ k T hl, actionStateMax_apply, hsa, ha_eq, sub_self,
    zero_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, div_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hγ₀ hle_min
  · have hsum' : (k : ℝ) * stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) ≤
        ∑ i : Fin k,
          stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) (ω (⟨l, hl⟩, i, a)) :=
      (by simp : (k : ℝ) * _ = ∑ _ : Fin k, _).trans_le
        (Finset.sum_le_sum fun i _ ↦ stateMinMaxReward_le hst _ _)
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    calc γ * stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)
        = γ * ((k : ℝ) * stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω)) / k := by
            field_simp [hk_r.ne']
      _ ≤ γ * (∑ i : Fin k,
            stateMaxReward st hst (stochRbsReward st hst γ r₀ k T l ω) (ω (⟨l, hl⟩, i, a))) / k :=
          by gcongr

/-- Iterated contraction lower bound $R^{\min}_t \ge -\gamma^t r_{\max}$ for $t \le T$. -/
theorem rMin_stochRbsReward_ge [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (htT : t ≤ T) (ω : SampleSpace S A k T) :
    -(γ ^ t * rMax st hst r₀) ≤
      stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω) := by
  induction t with
  | zero => simp [stochRbsReward_zero_fun, stateMinMaxReward_eq_neg_rMax]
  | succ t ih =>
    have ht : t < T := htT
    calc -(γ ^ (t + 1) * rMax st hst r₀)
        = γ * -(γ ^ t * rMax st hst r₀) := by rw [pow_succ']; ring
      _ ≤ γ * stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω) :=
          mul_le_mul_of_nonneg_left (ih ht.le) hγ₀
      _ ≤ stateMinMaxReward st hst (stochRbsReward st hst γ r₀ k T (t + 1) ω) :=
          rMin_stochRbsReward_succ_ge st hst hγ₀ hr₀ ht ω

/-- Pointwise bound `-(γ ^ t * rMax) ≤ stateMaxReward` along `stochRbsReward` for `t ≤ T`. -/
theorem neg_pow_mul_rMax_le_stateMaxReward [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) {r₀ : A → ℝ}
    (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (htT : t ≤ T) (ω : SampleSpace S A k T) (s : S) :
    -(γ ^ t * rMax st hst r₀) ≤
      stateMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω) s :=
  (rMin_stochRbsReward_ge st hst hγ₀ hr₀ htT ω).trans (stateMinMaxReward_le hst _ s)

/-- Policy selecting an action maximizing `r` at each state. -/
noncomputable def greedyRewardPolicy [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) : Policy st :=
  ⟨fun s ↦ (exists_action_stateMaxReward_eq hst r s).choose,
    fun s ↦ (exists_action_stateMaxReward_eq hst r s).choose_spec.1⟩

lemma greedyRewardPolicy_apply_eq [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) (s : S) : r (greedyRewardPolicy st hst r s) = stateMaxReward st hst r s :=
  (exists_action_stateMaxReward_eq hst r s).choose_spec.2

/-- Greedy policy output by Stochastic RB-S at step `t`. -/
noncomputable def stochRbsGreedyPolicy [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ) (ω : SampleSpace S A k T) : Policy st :=
  greedyRewardPolicy st hst (stochRbsReward st hst γ r₀ k T t ω)

lemma stochRbsGreedyPolicy_def [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (k T t : ℕ) (ω : SampleSpace S A k T) :
    stochRbsGreedyPolicy st hst γ r₀ k T t ω =
      greedyRewardPolicy st hst (stochRbsReward st hst γ r₀ k T t ω) := by rfl

lemma stochRbsGreedyPolicy_apply_eq [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (k T t : ℕ) (ω : SampleSpace S A k T) (s : S) :
    stochRbsReward st hst γ r₀ k T t ω (stochRbsGreedyPolicy st hst γ r₀ k T t ω s) =
      stateMaxReward st hst (stochRbsReward st hst γ r₀ k T t ω) s := by
  rw [stochRbsGreedyPolicy_def]; exact greedyRewardPolicy_apply_eq st hst _ s

end StochasticRBDefs

end Papers.arxiv_2407_06712
