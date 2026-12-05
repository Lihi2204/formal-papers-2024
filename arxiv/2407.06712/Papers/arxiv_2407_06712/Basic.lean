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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovGame.Basic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State-Partitioned Finite Discounted MDPs, Bellman Operators, and Advantage Functions

Foundational definitions and properties for finite discounted Markov Decision Processes (MDPs)
$\mathcal{M} = \langle \mathcal{S}, \mathcal{A}, \mathrm{st}, \mathcal{P}, \mathcal{R}, \gamma
\rangle$ where each action $a \in \mathcal{A}$ is assigned to a unique state $\mathrm{st}(a) \in
\mathcal{S}$, following Section 2 of *MDP Geometry, Normalization and Reward Balancing Solvers*
(`arXiv:2407.06712v1`).

## Main declarations

* `Papers.«arxiv-2407.06712».Policy`: deterministic stationary policies $\pi : \mathcal{S} \to
  \mathcal{A}$ with $\mathrm{st}(\pi(s)) = s$.
* `Papers.«arxiv-2407.06712».policyTransitionMatrix`,
  `Papers.«arxiv-2407.06712».policyReward`, `Papers.«arxiv-2407.06712».policyVal`: policy transition
  matrix $P_\pi$, reward vector $r^\pi$, and value vector $V^\pi$ bridged directly to
  `ProbabilityTheory.policyValue` and $(I - \gamma P_\pi)^{-1} r^\pi$.
* `Papers.«arxiv-2407.06712».bellmanActionVal`, `Papers.«arxiv-2407.06712».optBellmanOp`,
  `Papers.«arxiv-2407.06712».optVal`, `Papers.«arxiv-2407.06712».exists_optimal_policy`:
  state-partitioned optimal Bellman operator, contraction fixed point $V^*$, and optimal policy
  existence, bridged to `ProbabilityTheory.optValue` on product actions.
* `Papers.«arxiv-2407.06712».IsOptimalPolicy`, `Papers.«arxiv-2407.06712».IsEpsOptimalPolicy`,
  `Papers.«arxiv-2407.06712».IsEpsOptimalLe`, `Papers.«arxiv-2407.06712».advantageVal`,
  `Papers.«arxiv-2407.06712».advantage`: optimality predicates and action advantage $\mathrm{adv}$.
* `Papers.«arxiv-2407.06712».optBellmanOp_eq_add_max_advantageVal`,
  `Papers.«arxiv-2407.06712».stateMaxReward`, `Papers.«arxiv-2407.06712».rMax`: Value Iteration
  advantage decomposition and statewise maximum reward quantities.

## Source correspondence

* Section 2 (`main.tex`, lines 182–201): MDP tuple, policies,
  Bellman operator $T^\pi$, $V^\pi$, $V^*$, and $\epsilon$-optimality.
* Section 3.1 (lines 270–292) & Appendix A.4 (lines 642–651): advantage $\mathrm{adv}(b, \pi)$
  and $V_{t+1}(s) = V_t(s) + \max_a \mathrm{adv}(a, V_t)$.
* Section 4 & Appendix B.3 (lines 418–421, 686–695): $r_{\max}$ and statewise maxima.
-/

@[expose] public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Deterministic Stationary Policies and Policy Value Functions -/

section PolicyDefs

variable {S A : Type*}

/-- A deterministic stationary policy $\pi : S \to A$ choosing an available action $\pi(s)$ with
$\mathrm{st}(\pi(s)) = s$ at every state $s \in S$. -/
@[ext]
structure Policy (st : A → S) where
  /-- Action selected at each state. -/
  toFun : S → A
  /-- Every selected action belongs to the corresponding state. -/
  st_eq : ∀ s : S, st (toFun s) = s

/-- Coercion of a deterministic stationary policy `Policy st` to a state-to-action map `S → A`. -/
instance instCoeFunPolicy (st : A → S) : CoeFun (Policy st) (fun _ ↦ S → A) where
  coe := Policy.toFun

lemma Policy.apply_st {st : A → S} (π : Policy st) (s : S) : st (π s) = s := π.st_eq s

/-- Any surjection `st : A → S` admits a deterministic stationary policy. -/
lemma nonempty_policy_of_surjective {st : A → S} (hst : Function.Surjective st) :
    Nonempty (Policy st) :=
  ⟨⟨fun s ↦ (hst s).choose, fun s ↦ (hst s).choose_spec⟩⟩

/-- Policy transition matrix $P_\pi(s, s') = P(s' \mid \pi(s))$. -/
noncomputable def policyTransitionMatrix {st : A → S} (P : A → PMF S) (π : Policy st) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (P (π s) s').toReal

lemma policyTransitionMatrix_def {st : A → S} (P : A → PMF S) (π : Policy st) :
    policyTransitionMatrix P π = Matrix.of fun s s' ↦ (P (π s) s').toReal := rfl

@[simp, grind =]
lemma policyTransitionMatrix_apply {st : A → S} (P : A → PMF S) (π : Policy st) (s s' : S) :
    policyTransitionMatrix P π s s' = (P (π s) s').toReal := rfl

/-- Policy immediate reward vector $r^\pi(s) = r(\pi(s))$. -/
def policyReward {st : A → S} (r : A → ℝ) (π : Policy st) : S → ℝ :=
  fun s ↦ r (π s)

lemma policyReward_def {st : A → S} (r : A → ℝ) (π : Policy st) :
    policyReward r π = fun s ↦ r (π s) := rfl

@[simp, grind =]
lemma policyReward_apply {st : A → S} (r : A → ℝ) (π : Policy st) (s : S) :
    policyReward r π s = r (π s) := rfl

end PolicyDefs

section PolicyValueTheory

variable {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- Every policy transition matrix $P_\pi$ is row-stochastic. -/
theorem isStochasticMatrix_policyTransitionMatrix (π : Policy st) :
    IsStochasticMatrix (policyTransitionMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  simp only [policyTransitionMatrix_apply, PMF.sum_toReal_eq_one]

/-- State-action Bellman evaluation $r(a) + \gamma \sum_{s'} P(s' \mid a)\,v(s')$. -/
noncomputable def bellmanActionVal (γ : ℝ) (v : S → ℝ) (a : A) : ℝ :=
  r a + γ * ∑ s' : S, (P a s').toReal * v s'

lemma bellmanActionVal_def (γ : ℝ) (v : S → ℝ) (a : A) :
    bellmanActionVal P r γ v a = r a + γ * ∑ s' : S, (P a s').toReal * v s' := rfl

lemma bellmanActionVal_eq_prob (γ : ℝ) (v : S → ℝ) (a : A) :
    bellmanActionVal P r γ v a =
      ProbabilityTheory.bellmanActionVal (fun _ x ↦ P x) (fun _ x ↦ r x) γ v (st a) a := by
  rw [bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def]

/-- Fixed-policy Bellman operator $(T^\pi v)(s) = r(\pi(s)) + \gamma \sum_{s'} P(s' \mid \pi(s))\,
v(s')$, bridged directly to `ProbabilityTheory.policyBellmanOp`. -/
noncomputable def policyBellman (γ : ℝ) (π : Policy st) (v : S → ℝ) : S → ℝ :=
  ProbabilityTheory.policyBellmanOp (fun _ a ↦ P a) (fun _ a ↦ r a) γ π.toFun v

lemma policyBellman_def (γ : ℝ) (π : Policy st) (v : S → ℝ) :
    policyBellman P r γ π v =
      ProbabilityTheory.policyBellmanOp (fun _ a ↦ P a) (fun _ a ↦ r a) γ π.toFun v := rfl

@[simp, grind =]
lemma policyBellman_apply (γ : ℝ) (π : Policy st) (v : S → ℝ) (s : S) :
    policyBellman P r γ π v s = r (π s) + γ * ∑ s' : S, (P (π s) s').toReal * v s' := by
  rw [policyBellman_def, ProbabilityTheory.policyBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def]

lemma policyBellman_eq_add_smul_mulVec (γ : ℝ) (π : Policy st) (v : S → ℝ) :
    policyBellman P r γ π v = policyReward r π + γ • (policyTransitionMatrix P π *ᵥ v) := by
  ext s
  simp only [policyBellman_apply, Pi.add_apply, policyReward_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, policyTransitionMatrix_apply]

/-- Policy value vector $V^\pi \in \mathbb{R}^S$, defined as the unique fixed point of $T^\pi$ via
`ProbabilityTheory.policyValue`. -/
noncomputable def policyVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : S → ℝ :=
  ProbabilityTheory.policyValue (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ π.toFun

lemma policyVal_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    policyVal P r hγ₀ hγ₁ π =
      ProbabilityTheory.policyValue (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ π.toFun := rfl

/-- Fixed-point identity `policyBellman P r γ π V^π = V^π` for `policyVal`. -/
@[simp, grind =]
theorem policyBellman_policyVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    policyBellman P r γ π (policyVal P r hγ₀ hγ₁ π) = policyVal P r hγ₀ hγ₁ π :=
  ProbabilityTheory.policyBellmanOp_policyValue (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ π.toFun

/-- Pointwise Bellman fixed-point equation for `policyVal` at state `s`. -/
theorem policyVal_eq_bellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) (s : S) :
    policyVal P r hγ₀ hγ₁ π s =
      r (π s) + γ * ∑ s' : S, (P (π s) s').toReal * policyVal P r hγ₀ hγ₁ π s' := by
  conv_lhs => rw [← policyBellman_policyVal P r hγ₀ hγ₁ π]
  rw [policyBellman_apply]

/-- Uniqueness of `policyVal` as a fixed point of `policyBellman`. -/
theorem policyVal_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) {v : S → ℝ}
    (hv : policyBellman P r γ π v = v) : v = policyVal P r hγ₀ hγ₁ π :=
  ProbabilityTheory.policyValue_unique (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ π.toFun hv

/-- Any post-fixed point `v` with `policyBellman P r γ π v ≤ v` upper-bounds `policyVal`. -/
theorem policyVal_le_of_policyBellman_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st)
    {v : S → ℝ} (hv : policyBellman P r γ π v ≤ v) : policyVal P r hγ₀ hγ₁ π ≤ v :=
  ProbabilityTheory.policyValue_le_of_policyBellmanOp_le
    (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ π.toFun hv

/-- Any pre-fixed point `v` with `v ≤ policyBellman P r γ π v` lower-bounds `policyVal`. -/
theorem le_policyVal_of_le_policyBellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st)
    {v : S → ℝ} (hv : v ≤ policyBellman P r γ π v) : v ≤ policyVal P r hγ₀ hγ₁ π :=
  ProbabilityTheory.le_policyValue_of_le_policyBellmanOp
    (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ π.toFun hv

/-- Policy-improvement monotonicity when `policyVal` for `π` is a pre-fixed point for `π'`. -/
theorem policyVal_le_of_le_policyBellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π π' : Policy st}
    (himp : policyVal P r hγ₀ hγ₁ π ≤ policyBellman P r γ π' (policyVal P r hγ₀ hγ₁ π)) :
    policyVal P r hγ₀ hγ₁ π ≤ policyVal P r hγ₀ hγ₁ π' :=
  ProbabilityTheory.policyValue_le_of_le_policyBellmanOp
    (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ himp

/-- Strict policy improvement at `s₀` when `π'` strictly improves `policyVal` for `π`. -/
theorem policyVal_lt_of_le_of_lt_policyBellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π π' : Policy st}
    (himp : policyVal P r hγ₀ hγ₁ π ≤ policyBellman P r γ π' (policyVal P r hγ₀ hγ₁ π))
    {s₀ : S}
    (hs₀ : policyVal P r hγ₀ hγ₁ π s₀ <
      policyBellman P r γ π' (policyVal P r hγ₀ hγ₁ π) s₀) :
    policyVal P r hγ₀ hγ₁ π s₀ < policyVal P r hγ₀ hγ₁ π' s₀ :=
  ProbabilityTheory.policyValue_lt_of_le_of_lt_policyBellmanOp
    (fun _ a ↦ P a) (fun _ a ↦ r a) hγ₀ hγ₁ himp hs₀

/-- Policy values are bounded above by `0` when all action rewards are nonpositive. -/
theorem policyVal_nonpos_of_nonpos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st)
    (hr : ∀ a : A, r a ≤ 0) (s : S) : policyVal P r hγ₀ hγ₁ π s ≤ 0 := by
  refine policyVal_le_of_policyBellman_le P r hγ₀ hγ₁ π (v := 0) ?_ s
  intro s'
  simp only [policyBellman_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact hr (π s')

/-- Lower bound on `policyVal` when every action selected by `π` has reward at least `rMin`. -/
theorem div_one_sub_le_policyVal_of_ge {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st)
    {rMin : ℝ} (hr : ∀ s : S, rMin ≤ r (π s)) (s : S) :
    rMin / (1 - γ) ≤ policyVal P r hγ₀ hγ₁ π s := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  refine le_policyVal_of_le_policyBellman P r hγ₀ hγ₁ π
    (v := Function.const S (rMin / (1 - γ))) ?_ s
  intro s'
  simp only [policyBellman_apply, Function.const_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul]
  have heq : rMin + γ * (rMin / (1 - γ)) = rMin / (1 - γ) := by field_simp [h1γ]; ring
  linarith [hr s']

/-- Strict lower bound on `policyVal` when every action selected by `π` has reward `> rMin`. -/
theorem div_one_sub_lt_policyVal_of_gt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st)
    {rMin : ℝ} (hr : ∀ s : S, rMin < r (π s)) (s : S) :
    rMin / (1 - γ) < policyVal P r hγ₀ hγ₁ π s := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmin : ∃ s₀ : S, ∀ s' : S, r (π s₀) ≤ r (π s') := by
    have : Nonempty S := ⟨s⟩
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ (fun s' : S ↦ r (π s'))
      Finset.univ_nonempty
    exact ⟨s₀, fun s' ↦ hs₀ s' (Finset.mem_univ s')⟩
  obtain ⟨s₀, hs₀⟩ := hmin
  have hle := div_one_sub_le_policyVal_of_ge P r hγ₀ hγ₁ π hs₀ s
  have hlt : rMin / (1 - γ) < r (π s₀) / (1 - γ) := div_lt_div_of_pos_right (hr s₀) h1γ
  exact hlt.trans_le hle

end PolicyValueTheory

section PolicyMatrixInvertibility

variable {S A : Type*} [Fintype S] [DecidableEq S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- For $0 \le \gamma < 1$, $(1 - \gamma P_\pi)$ is invertible. -/
theorem isUnit_one_sub_smul_policyTransitionMatrix {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) : IsUnit (1 - γ • policyTransitionMatrix P π) :=
  ProbabilityTheory.isUnit_one_sub_smul_of_isStochasticMatrix
    (isStochasticMatrix_policyTransitionMatrix P π) hγ₀ hγ₁

/-- Linear system equation $(1 - \gamma P_\pi) *_{\mathrm{v}} V^\pi = r^\pi$. -/
theorem one_sub_smul_policyTransitionMatrix_mulVec_policyVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) :
    (1 - γ • policyTransitionMatrix P π) *ᵥ policyVal P r hγ₀ hγ₁ π = policyReward r π := by
  have hfix := policyBellman_policyVal P r hγ₀ hγ₁ π
  rw [policyBellman_eq_add_smul_mulVec] at hfix
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext s
  have hs := congr_fun hfix s
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, policyReward_apply] at hs ⊢
  linarith

/-- Explicit matrix inverse formula $V^\pi = (I - \gamma P_\pi)^{-1} r^\pi$. -/
theorem policyVal_eq_inv_mulVec {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    policyVal P r hγ₀ hγ₁ π =
      (1 - γ • policyTransitionMatrix P π)⁻¹ *ᵥ policyReward r π := by
  have hunit := isUnit_one_sub_smul_policyTransitionMatrix P hγ₀ hγ₁ π
  have hdet : IsUnit (1 - γ • policyTransitionMatrix P π).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc
    policyVal P r hγ₀ hγ₁ π
        = ((1 - γ • policyTransitionMatrix P π)⁻¹ *
            (1 - γ • policyTransitionMatrix P π)) *ᵥ policyVal P r hγ₀ hγ₁ π := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 - γ • policyTransitionMatrix P π)⁻¹ *ᵥ
          ((1 - γ • policyTransitionMatrix P π) *ᵥ policyVal P r hγ₀ hγ₁ π) := by
          rw [Matrix.mulVec_mulVec]
    _ = (1 - γ • policyTransitionMatrix P π)⁻¹ *ᵥ policyReward r π := by
          rw [one_sub_smul_policyTransitionMatrix_mulVec_policyVal]

end PolicyMatrixInvertibility

/-! ### 2. Optimal Bellman Operator, Optimal Policy Existence, and Advantage -/

section OptimalBellman

lemma state_fiber_nonempty {S A : Type*} [Fintype A] [DecidableEq S] (st : A → S)
    (hst : Function.Surjective st) (s : S) :
    (Finset.univ.filter (fun a : A ↦ st a = s)).Nonempty := by
  obtain ⟨a, ha⟩ := hst s
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

section OptBellmanOps

variable {S A : Type*} [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S) (r : A → ℝ)

/-- Optimal Bellman operator $(T^* v)(s) = \max_{a : \mathrm{st}(a) = s} (r(a) + \gamma
\sum_{s'} P(s' \mid a)\,v(s'))$. -/
noncomputable def optBellmanOp (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  by
    classical
    exact (Finset.univ.filter (fun a : A ↦ st a = s)).sup'
      (state_fiber_nonempty st hst s) (fun a ↦ bellmanActionVal P r γ v a)

lemma optBellmanOp_eq_sup' [DecidableEq S] (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ)
    (s : S) :
    optBellmanOp st P r hst γ v s =
      (Finset.univ.filter (fun a : A ↦ st a = s)).sup'
        (state_fiber_nonempty st hst s)
        (fun a ↦ bellmanActionVal P r γ v a) := by
  classical
  rw [optBellmanOp]
  refine Finset.sup'_congr _ ?_ fun _ _ ↦ rfl
  ext a; simp

lemma bellmanActionVal_le_optBellmanOp (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ)
    (a : A) :
    bellmanActionVal P r γ v a ≤ optBellmanOp st P r hst γ v (st a) := by
  classical
  have ha : a ∈ Finset.univ.filter (fun b : A ↦ st b = st a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
  exact Finset.le_sup' (fun b ↦ bellmanActionVal P r γ v b) ha

lemma optBellmanOp_le_iff (hst : Function.Surjective st) (γ : ℝ) (v w : S → ℝ) :
    optBellmanOp st P r hst γ v ≤ w ↔ ∀ a : A, bellmanActionVal P r γ v a ≤ w (st a) := by
  classical
  refine ⟨fun h a ↦ (bellmanActionVal_le_optBellmanOp st P r hst γ v a).trans (h (st a)),
    fun h s ↦ Finset.sup'_le _ _ fun a ha ↦ ?_⟩
  obtain ⟨-, hsa⟩ := Finset.mem_filter.mp ha
  exact hsa ▸ h a

lemma exists_action_optBellmanOp_eq (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) (s : S) :
    ∃ a : A, st a = s ∧ bellmanActionVal P r γ v a = optBellmanOp st P r hst γ v s := by
  classical
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' (state_fiber_nonempty st hst s)
    (fun a ↦ bellmanActionVal P r γ v a)
  exact ⟨a, (Finset.mem_filter.mp ha_mem).2, ha_eq.symm⟩

/-- Monotonicity of the optimal Bellman operator `optBellmanOp` for `0 ≤ γ`. -/
theorem optBellmanOp_mono (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (optBellmanOp st P r hst γ) := by
  intro v w hvw
  rw [optBellmanOp_le_iff]
  intro a
  have hpt : bellmanActionVal P r γ v a ≤ bellmanActionVal P r γ w a := by
    rw [bellmanActionVal_def, bellmanActionVal_def]
    gcongr with s'
    exact hvw s'
  exact hpt.trans (bellmanActionVal_le_optBellmanOp st P r hst γ w a)

/-- Constant-shift equivariance of `optBellmanOp` scaling additive constants by `γ`. -/
theorem optBellmanOp_add_const (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) (c : ℝ) :
    optBellmanOp st P r hst γ (v + Function.const S c) =
      optBellmanOp st P r hst γ v + Function.const S (γ * c) := by
  ext s
  apply le_antisymm
  · rw [Pi.add_apply, Function.const_apply]
    classical
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    obtain ⟨-, hsa⟩ := Finset.mem_filter.mp ha
    have hshift : bellmanActionVal P r γ (v + Function.const S c) a =
        bellmanActionVal P r γ v a + γ * c := by
      simp only [bellmanActionVal_def, Pi.add_apply, Function.const_apply, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      ring
    rw [hshift, ← hsa]
    linarith [bellmanActionVal_le_optBellmanOp st P r hst γ v a]
  · obtain ⟨a, hsa, ha_eq⟩ := exists_action_optBellmanOp_eq st P r hst γ v s
    have hshift : bellmanActionVal P r γ (v + Function.const S c) a =
        bellmanActionVal P r γ v a + γ * c := by
      simp only [bellmanActionVal_def, Pi.add_apply, Function.const_apply, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      ring
    rw [Pi.add_apply, Function.const_apply, ← ha_eq, ← hshift, ← hsa]
    exact bellmanActionVal_le_optBellmanOp st P r hst γ (v + Function.const S c) a

/-- Supremum-norm Lipschitz bound `‖T* v - T* w‖ ≤ γ * ‖v - w‖` for `optBellmanOp`. -/
theorem norm_optBellmanOp_sub_le (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v w : S → ℝ) :
    ‖optBellmanOp st P r hst γ v - optBellmanOp st P r hst γ w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hvw : v ≤ w + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (v s' - w s')]
  have hwv : w ≤ v + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (w s' - v s')]
  have hup := optBellmanOp_mono st P r hst hγ₀ hvw s
  have hlo := optBellmanOp_mono st P r hst hγ₀ hwv s
  rw [optBellmanOp_add_const, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Contraction property of `optBellmanOp` with factor `γ` when `0 ≤ γ < 1`. -/
theorem contractingWith_optBellmanOp (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optBellmanOp st P r hst γ) :=
  ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ by
    change dist (optBellmanOp st P r hst γ v) (optBellmanOp st P r hst γ w) ≤ γ * dist v w
    simpa only [dist_eq_norm] using norm_optBellmanOp_sub_le st P r hst hγ₀ v w⟩

/-- Optimal value vector $V^* \in \mathbb{R}^S$ as the unique Banach fixed point of
`optBellmanOp`. -/
noncomputable def optVal (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    S → ℝ :=
  (contractingWith_optBellmanOp st P r hst hγ₀ hγ₁).fixedPoint (optBellmanOp st P r hst γ)

lemma optVal_def (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optVal st P r hst hγ₀ hγ₁ =
      (contractingWith_optBellmanOp st P r hst hγ₀ hγ₁).fixedPoint
        (optBellmanOp st P r hst γ) := rfl

/-- Fixed-point identity `optBellmanOp st P r hst γ V* = V*` for `optVal`. -/
@[simp, grind =]
theorem optBellmanOp_optVal (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optBellmanOp st P r hst γ (optVal st P r hst hγ₀ hγ₁) = optVal st P r hst hγ₀ hγ₁ :=
  (contractingWith_optBellmanOp st P r hst hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optVal` as a fixed point of `optBellmanOp`. -/
theorem optVal_unique (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : optBellmanOp st P r hst γ v = v) :
    v = optVal st P r hst hγ₀ hγ₁ :=
  (contractingWith_optBellmanOp st P r hst hγ₀ hγ₁).fixedPoint_unique hv

/-- Greedy deterministic policy with respect to a continuation value vector
$v : S \to \mathbb{R}$. -/
noncomputable def greedyPolicy (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) : Policy st :=
  ⟨fun s ↦ (exists_action_optBellmanOp_eq st P r hst γ v s).choose,
    fun s ↦ (exists_action_optBellmanOp_eq st P r hst γ v s).choose_spec.1⟩

lemma bellmanActionVal_greedyPolicy (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) (s : S) :
    bellmanActionVal P r γ v (greedyPolicy st P r hst γ v s) =
      optBellmanOp st P r hst γ v s :=
  (exists_action_optBellmanOp_eq st P r hst γ v s).choose_spec.2

/-- Evaluating `policyBellman` along `greedyPolicy` recovers `optBellmanOp`. -/
theorem policyBellman_greedyPolicy (hst : Function.Surjective st) (γ : ℝ) (v : S → ℝ) :
    policyBellman P r γ (greedyPolicy st P r hst γ v) v = optBellmanOp st P r hst γ v := by
  ext s
  rw [policyBellman_apply, ← bellmanActionVal_def]
  exact bellmanActionVal_greedyPolicy st P r hst γ v s

end OptBellmanOps

/-- For a universal-action MDP ($A = S \times A_0$, $\mathrm{st} = \mathrm{Prod.fst}$), `optVal`
agrees identically with `ProbabilityTheory.optValue`. -/
theorem optVal_prod_eq_probOptValue {S A₀ : Type*} [Fintype S] [Fintype A₀] [Nonempty A₀]
    (P₀ : S → A₀ → PMF S) (r₀ : S → A₀ → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optVal Prod.fst (fun sa : S × A₀ ↦ P₀ sa.1 sa.2) (fun sa : S × A₀ ↦ r₀ sa.1 sa.2)
      Prod.fst_surjective hγ₀ hγ₁ = ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁ := by
  symm
  apply optVal_unique
  ext s
  have hopt := congr_fun (ProbabilityTheory.optBellmanOp_optValue P₀ r₀ hγ₀ hγ₁) s
  rw [ProbabilityTheory.optBellmanOp_apply] at hopt
  refine le_antisymm ?_ ?_
  · rw [← hopt]
    classical
    refine Finset.sup'_le _ _ fun sa hsa ↦ ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hsa
    have hact : bellmanActionVal (fun sa : S × A₀ ↦ P₀ sa.1 sa.2)
        (fun sa : S × A₀ ↦ r₀ sa.1 sa.2) γ (ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁) sa =
        ProbabilityTheory.bellmanActionVal P₀ r₀ γ
          (ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁) sa.1 sa.2 := by
      rw [bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def]
    rw [hact]
    exact Finset.le_sup'
      (fun a₀ ↦ ProbabilityTheory.bellmanActionVal P₀ r₀ γ
        (ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁) sa.1 a₀)
      (Finset.mem_univ sa.2)
  · rw [← hopt]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a₀ _ ↦ ?_
    have hact : ProbabilityTheory.bellmanActionVal P₀ r₀ γ
        (ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁) s a₀ =
        bellmanActionVal (fun sa : S × A₀ ↦ P₀ sa.1 sa.2)
          (fun sa : S × A₀ ↦ r₀ sa.1 sa.2) γ
          (ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁) (s, a₀) := by
      rw [bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def]
    rw [hact]
    exact bellmanActionVal_le_optBellmanOp Prod.fst
      (fun sa : S × A₀ ↦ P₀ sa.1 sa.2) (fun sa : S × A₀ ↦ r₀ sa.1 sa.2)
      Prod.fst_surjective γ (ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁) (s, a₀)

section PolicyOptimality

variable {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- A policy $\pi$ is optimal if $V^{\pi'}(s) \le V^\pi(s)$ for all policies $\pi'$ and states
$s \in \mathcal{S}$. -/
def IsOptimalPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) : Prop :=
  ∀ (π' : Policy st) (s : S), policyVal P r hγ₀ hγ₁ π' s ≤ policyVal P r hγ₀ hγ₁ π s

@[simp, grind =]
lemma isOptimalPolicy_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔
      ∀ (π' : Policy st) (s : S), policyVal P r hγ₀ hγ₁ π' s ≤ policyVal P r hγ₀ hγ₁ π s :=
  Iff.rfl

/-- Strict $\epsilon$-optimality: $V^*(s) - V^\pi(s) < \epsilon$ for all $s$. -/
def IsEpsOptimalPolicy [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ε : ℝ) (π : Policy st) : Prop :=
  ∀ s : S, optVal st P r hst hγ₀ hγ₁ s - policyVal P r hγ₀ hγ₁ π s < ε

@[simp, grind =]
lemma isEpsOptimalPolicy_iff [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ε : ℝ) (π : Policy st) :
    IsEpsOptimalPolicy P r hst hγ₀ hγ₁ ε π ↔
      ∀ s : S, optVal st P r hst hγ₀ hγ₁ s - policyVal P r hγ₀ hγ₁ π s < ε := Iff.rfl

/-- Non-strict $\epsilon$-optimality: $V^*(s) - V^\pi(s) \le \epsilon$ for all $s$. -/
def IsEpsOptimalLe [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ε : ℝ) (π : Policy st) : Prop :=
  ∀ s : S, optVal st P r hst hγ₀ hγ₁ s - policyVal P r hγ₀ hγ₁ π s ≤ ε

@[simp, grind =]
lemma isEpsOptimalLe_iff [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ε : ℝ) (π : Policy st) :
    IsEpsOptimalLe P r hst hγ₀ hγ₁ ε π ↔
      ∀ s : S, optVal st P r hst hγ₀ hγ₁ s - policyVal P r hγ₀ hγ₁ π s ≤ ε := Iff.rfl

/-- Every stationary policy value vector `policyVal` is bounded above by `optVal`. -/
theorem policyVal_le_optVal [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : Policy st) : policyVal P r hγ₀ hγ₁ π ≤ optVal st P r hst hγ₀ hγ₁ := by
  have hfix := policyBellman_policyVal P r hγ₀ hγ₁ π
  have hle : policyVal P r hγ₀ hγ₁ π ≤ optBellmanOp st P r hst γ (policyVal P r hγ₀ hγ₁ π) := by
    intro s
    calc
      policyVal P r hγ₀ hγ₁ π s
          = policyBellman P r γ π (policyVal P r hγ₀ hγ₁ π) s := by rw [hfix]
      _ = bellmanActionVal P r γ (policyVal P r hγ₀ hγ₁ π) (π s) := by
          rw [policyBellman_apply, bellmanActionVal_def]
      _ ≤ optBellmanOp st P r hst γ (policyVal P r hγ₀ hγ₁ π) (st (π s)) :=
          bellmanActionVal_le_optBellmanOp st P r hst γ (policyVal P r hγ₀ hγ₁ π) (π s)
      _ = optBellmanOp st P r hst γ (policyVal P r hγ₀ hγ₁ π) s := by rw [π.apply_st s]
  have hiter : ∀ n : ℕ, policyVal P r hγ₀ hγ₁ π ≤
      (optBellmanOp st P r hst γ)^[n] (policyVal P r hγ₀ hγ₁ π) := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hle.trans (optBellmanOp_mono st P r hst hγ₀ ih)
  intro s
  exact ge_of_tendsto'
    (((continuous_apply s).tendsto _).comp
      ((contractingWith_optBellmanOp st P r hst hγ₀ hγ₁).tendsto_iterate_fixedPoint _))
    fun n ↦ hiter n s

/-- The greedy policy with respect to `optVal` achieves `optVal`. -/
theorem policyVal_greedyOpt_eq_optVal [Fintype A] (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyVal P r hγ₀ hγ₁ (greedyPolicy st P r hst γ (optVal st P r hst hγ₀ hγ₁)) =
      optVal st P r hst hγ₀ hγ₁ := by
  symm
  apply policyVal_unique
  rw [policyBellman_greedyPolicy, optBellmanOp_optVal]

/-- Every finite discounted state-partitioned MDP admits an optimal stationary policy. -/
theorem exists_optimal_policy [Fintype A] (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    ∃ π : Policy st, IsOptimalPolicy P r hγ₀ hγ₁ π ∧
      policyVal P r hγ₀ hγ₁ π = optVal st P r hst hγ₀ hγ₁ := by
  let π := greedyPolicy st P r hst γ (optVal st P r hst hγ₀ hγ₁)
  have hval := policyVal_greedyOpt_eq_optVal P r hst hγ₀ hγ₁
  refine ⟨π, fun π' s ↦ ?_, hval⟩
  rw [hval]
  exact policyVal_le_optVal P r hst hγ₀ hγ₁ π' s

/-- A stationary policy achieves `optVal` if and only if it satisfies `IsOptimalPolicy`. -/
theorem policyVal_eq_optVal_iff_isOptimalPolicy [Fintype A] (hst : Function.Surjective st) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) :
    policyVal P r hγ₀ hγ₁ π = optVal st P r hst hγ₀ hγ₁ ↔ IsOptimalPolicy P r hγ₀ hγ₁ π := by
  refine ⟨fun h π' s ↦ h ▸ policyVal_le_optVal P r hst hγ₀ hγ₁ π' s, fun h ↦ ?_⟩
  obtain ⟨πopt, -, hopt⟩ := exists_optimal_policy P r hst hγ₀ hγ₁
  exact le_antisymm (policyVal_le_optVal P r hst hγ₀ hγ₁ π) (fun s ↦ hopt ▸ h πopt s)

end PolicyOptimality

end OptimalBellman

/-! ### 3. Advantage Function and Statewise Reward Maxima -/

section AdvantageAndMaxima

variable {S A : Type*} [Fintype S] {st : A → S} (P : A → PMF S) (r : A → ℝ)

/-- Advantage of action $a$ with respect to a continuation value vector $v : S \to \mathbb{R}$:
$\mathrm{adv}(a, v) = r^a + \gamma \sum_{s'} P(s' \mid a)\,v(s') - v(\mathrm{st}(a))$. -/
noncomputable def advantageVal (st : A → S) (γ : ℝ) (a : A) (v : S → ℝ) : ℝ :=
  r a + γ * ∑ s' : S, (P a s').toReal * v s' - v (st a)

lemma advantageVal_def (γ : ℝ) (a : A) (v : S → ℝ) :
    advantageVal P r st γ a v =
      r a + γ * ∑ s' : S, (P a s').toReal * v s' - v (st a) := rfl

/-- Advantage of action $a$ with respect to policy $\pi$: $\mathrm{adv}(a, \pi) = \mathrm{adv}(a,
V^\pi)$. -/
noncomputable def advantage (st : A → S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : A)
    (π : Policy st) : ℝ :=
  advantageVal P r st γ a (policyVal P r hγ₀ hγ₁ π)

lemma advantage_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : A) (π : Policy st) :
    advantage P r st hγ₀ hγ₁ a π = advantageVal P r st γ a (policyVal P r hγ₀ hγ₁ π) := rfl

/-- Every action participating in policy $\pi$ has zero advantage with respect to $\pi$. -/
@[simp, grind =]
theorem advantage_apply_self {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy st) (s : S) :
    advantage P r st hγ₀ hγ₁ (π s) π = 0 := by
  rw [advantage_def, advantageVal_def, π.apply_st s,
    ← policyBellman_apply P r γ π (policyVal P r hγ₀ hγ₁ π) s,
    policyBellman_policyVal P r hγ₀ hγ₁ π, sub_self]

/-- Any action `a` selected by `π` at `st a` has zero advantage with respect to `π`. -/
theorem advantage_eq_zero_of_mem {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Policy st} {a : A}
    (ha : π (st a) = a) : advantage P r st hγ₀ hγ₁ a π = 0 := by
  simpa [ha] using advantage_apply_self P r hγ₀ hγ₁ π (st a)

/-- Optimality characterization via nonpositive advantages: $\pi$ is optimal iff every action
$a \in A$ satisfies $\mathrm{adv}(a, \pi) \le 0$. -/
theorem isOptimalPolicy_iff_forall_advantage_nonpos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Policy st) :
    IsOptimalPolicy P r hγ₀ hγ₁ π ↔ ∀ a : A, advantage P r st hγ₀ hγ₁ a π ≤ 0 := by
  refine ⟨fun hopt a ↦ ?_, fun hle π' s ↦ ?_⟩
  · by_contra! hpos
    classical
    let s₀ := st a
    let π' : Policy st :=
      ⟨fun s ↦ if s = s₀ then a else π s,
        fun s ↦ by split_ifs with h <;> [exact h ▸ rfl; exact π.apply_st s]⟩
    have himp : policyVal P r hγ₀ hγ₁ π ≤ policyBellman P r γ π' (policyVal P r hγ₀ hγ₁ π) := by
      intro s
      rw [policyBellman_apply]
      by_cases hs : s = s₀
      · subst hs
        have hpi' : π' (st a) = a := by simp [π', s₀]
        rw [hpi']
        rw [advantage_def, advantageVal_def] at hpos
        linarith
      · have hpi' : π' s = π s := by simp [π', hs]
        rw [hpi']
        exact le_of_eq (policyVal_eq_bellman P r hγ₀ hγ₁ π s)
    have hs₀ : policyVal P r hγ₀ hγ₁ π s₀ <
        policyBellman P r γ π' (policyVal P r hγ₀ hγ₁ π) s₀ := by
      rw [policyBellman_apply]
      have hpi' : π' s₀ = a := by simp [π', s₀]
      rw [hpi']
      rw [advantage_def, advantageVal_def] at hpos
      linarith
    have hlt := policyVal_lt_of_le_of_lt_policyBellman P r hγ₀ hγ₁ himp hs₀
    exact (hopt π' s₀).not_gt hlt
  · refine policyVal_le_of_policyBellman_le P r hγ₀ hγ₁ π' (v := policyVal P r hγ₀ hγ₁ π)
      (fun s' ↦ ?_) s
    have ha := hle (π' s')
    rw [advantage_def, advantageVal_def, π'.apply_st s'] at ha
    rw [policyBellman_apply]
    linarith

/-- Value Iteration update decomposed via advantage:
$(T^* v)(s) = v(s) + \max_{a : \mathrm{st}(a) = s} \mathrm{adv}(a, v)$. -/
theorem optBellmanOp_eq_add_max_advantageVal [Fintype A] (hst : Function.Surjective st) (γ : ℝ)
    (v : S → ℝ) (s : S) :
    optBellmanOp st P r hst γ v s =
      v s + by
        classical
        exact (Finset.univ.filter (fun a : A ↦ st a = s)).sup'
          (state_fiber_nonempty st hst s) (fun a ↦ advantageVal P r st γ a v) := by
  classical
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp ha
    have ha' : a ∈ Finset.univ.filter (fun b : A ↦ st b = st a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    have hle : advantageVal P r st γ a v ≤ (Finset.univ.filter (fun b : A ↦ st b = st a)).sup'
        (state_fiber_nonempty st hst (st a)) (fun b ↦ advantageVal P r st γ b v) := by
      convert Finset.le_sup' (fun b ↦ advantageVal P r st γ b v) ha'
    rw [bellmanActionVal_def]
    rw [advantageVal_def] at hle
    linarith
  · refine add_le_of_le_sub_left (Finset.sup'_le _ _ fun a ha ↦ ?_)
    obtain ⟨-, hsa⟩ := Finset.mem_filter.mp ha
    have hle := bellmanActionVal_le_optBellmanOp st P r hst γ v a
    rw [hsa] at hle
    rw [advantageVal_def, hsa]
    rw [bellmanActionVal_def] at hle
    linarith

end AdvantageAndMaxima

section StateMaxima

variable {S A : Type*} [Fintype A]

/-- Statewise maximum reward $R(s) = \max_{a : \mathrm{st}(a) = s} r^a$. -/
noncomputable def stateMaxReward (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) (s : S) : ℝ := by
  classical
  exact (Finset.univ.filter (fun a : A ↦ st a = s)).sup'
    (state_fiber_nonempty st hst s) r

lemma stateMaxReward_eq_sup' [DecidableEq S] (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) (s : S) :
    stateMaxReward st hst r s =
      (Finset.univ.filter (fun a : A ↦ st a = s)).sup'
        (state_fiber_nonempty st hst s) r := by
  classical
  rw [stateMaxReward]
  refine Finset.sup'_congr _ ?_ fun _ _ ↦ rfl
  ext a; simp

lemma le_stateMaxReward {st : A → S} (hst : Function.Surjective st) (r : A → ℝ) (a : A) :
    r a ≤ stateMaxReward st hst r (st a) := by
  classical
  have ha : a ∈ Finset.univ.filter (fun b : A ↦ st b = st a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
  rw [stateMaxReward]
  convert Finset.le_sup' r ha

lemma stateMaxReward_le_iff {st : A → S} (hst : Function.Surjective st) (r : A → ℝ) (s : S)
    (c : ℝ) :
    stateMaxReward st hst r s ≤ c ↔ ∀ a : A, st a = s → r a ≤ c := by
  classical
  refine ⟨fun h a hsa ↦ (hsa ▸ le_stateMaxReward hst r a).trans h, fun h ↦ ?_⟩
  rw [stateMaxReward]
  exact Finset.sup'_le _ _ fun a ha ↦ h a (Finset.mem_filter.mp ha).2

lemma exists_action_stateMaxReward_eq {st : A → S} (hst : Function.Surjective st) (r : A → ℝ)
    (s : S) :
    ∃ a : A, st a = s ∧ r a = stateMaxReward st hst r s := by
  classical
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' (state_fiber_nonempty st hst s) r
  refine ⟨a, (Finset.mem_filter.mp ha_mem).2, ?_⟩
  rw [stateMaxReward, ← ha_eq]

/-- Negative minimum over states of the statewise maximum reward:
$r_{\max} = -\min_{s \in S} \max_{a : \mathrm{st}(a) = s} r^a$. -/
noncomputable def rMax [Fintype S] [Nonempty S] (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) : ℝ :=
  -(Finset.univ.inf' Finset.univ_nonempty (stateMaxReward st hst r))

lemma rMax_def [Fintype S] [Nonempty S] (st : A → S) (hst : Function.Surjective st)
    (r : A → ℝ) :
    rMax st hst r = -(Finset.univ.inf' Finset.univ_nonempty (stateMaxReward st hst r)) := rfl

lemma neg_rMax_le_stateMaxReward [Fintype S] [Nonempty S] {st : A → S}
    (hst : Function.Surjective st) (r : A → ℝ) (s : S) :
    -rMax st hst r ≤ stateMaxReward st hst r s := by
  rw [rMax, neg_neg]
  exact Finset.inf'_le (stateMaxReward st hst r) (Finset.mem_univ s)

lemma rMax_nonneg_of_nonpos [Fintype S] [Nonempty S] {st : A → S}
    (hst : Function.Surjective st) {r : A → ℝ} (hr : ∀ a : A, r a ≤ 0) :
    0 ≤ rMax st hst r := by
  rw [rMax, neg_nonneg]
  refine (Finset.inf'_le (stateMaxReward st hst r) (Finset.mem_univ (Classical.arbitrary S))).trans
    ?_
  exact (stateMaxReward_le_iff hst r _ 0).mpr fun a _ ↦ hr a

end StateMaxima

end Papers.arxiv_2407_06712
