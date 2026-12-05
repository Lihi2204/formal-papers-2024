module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Observation-Action-Reward Histories, History Policies, and Discounted Returns

Formalizes the trajectory probability spaces, history-dependent policies $\Pi_\Gamma$, and
infinite-horizon discounted return $V^\pi(b_0) = \lim_{n \to \infty} V_n^\pi(b_0)$ over canonical
`Mathlib` probability mass functions (`PMF`) for `arXiv:2407.07310v3`:

1. **Histories and history-dependent policies**: `InitObs`, `ObsHistory`, `prependObsHistory`,
   `HistoryPolicy`, `RandHistoryPolicy`, `HistoryPolicy.toRand`, `tailPolicy`, and `liftPolicy`.
2. **Trajectory distributions**: `stateHistoryPMF`, `stateActionPMF`, and `stateDist`.
3. **Infinite-horizon discounted return and value iteration**: `stepExpectedReward`,
   `truncatedReturn`, `policyReturn`, `optPolicyReturn`, absolute summability
   (`summable_stepExpectedReward`), value-iteration convergence
   (`truncatedReturn_tendsto_policyReturn`), and one-step Bellman recursion
   (`truncatedReturn_succ`).

## Main declarations

* `Papers.arxiv_2407_07310.ObsHistory`
* `Papers.arxiv_2407_07310.HistoryPolicy`
* `Papers.arxiv_2407_07310.RandHistoryPolicy`
* `Papers.arxiv_2407_07310.stateHistoryPMF`
* `Papers.arxiv_2407_07310.stateActionPMF`
* `Papers.arxiv_2407_07310.stateDist`
* `Papers.arxiv_2407_07310.truncatedReturn`
* `Papers.arxiv_2407_07310.policyReturn`
* `Papers.arxiv_2407_07310.optPolicyReturn`
* `Papers.arxiv_2407_07310.truncatedReturn_tendsto_policyReturn`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 2):
  history sets $\mathcal{H}_t = \{Y_t^\Gamma, A_t, R_t\}$, history-dependent policies $\Pi_\Gamma$
  and $\Pi_\Upsilon$, infinite-horizon discounted return $V^\pi(b_0)$, and finite-horizon value
  iteration limit $V^\pi(b) = \lim_{n \to \infty} V_n^\pi(b)$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter

universe u v

private lemma pmf_map_eq_bind {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext b
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma tendsto_finset_sum_hp {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section HistoriesAndPolicies

/-- Initial observation wrapper at `t = 0` carrying both action universe `u` and observation
universe `v` so `ObsHistory A O 0` preserves both universe parameters explicitly. -/
@[ext]
structure InitObs (A : Type u) (O : Type v) : Type (max u v) where
  /-- Initial observation `o₀ : O`. -/
  obs : O

/-- Observation–action–reward history up to decision epoch `t`:
at `t = 0`, the initial observation `⟨o₀⟩ : InitObs A O`; at `t + 1`, the prior history together
with `(a_t, r_t, o_{t+1})`. -/
def ObsHistory (A : Type u) (O : Type v) : ℕ → Type (max u v)
  | 0 => InitObs A O
  | t + 1 => ObsHistory A O t × A × ℝ × O

/-- Wraps an initial observation `o : O` into `ObsHistory A O 0`. -/
def initObs {A : Type u} {O : Type v} (o : O) : ObsHistory A O 0 := ⟨o⟩

/-- Wraps a one-step transition `(h, a, r, o)` into `ObsHistory A O (t + 1)`. -/
def stepObsHistory {A : Type u} {O : Type v} {t : ℕ} (h : ObsHistory A O t)
    (a : A) (r : ℝ) (o : O) : ObsHistory A O (t + 1) :=
  (h, a, r, o)

/-- Recursion principle for `ObsHistory A O t`. -/
def ObsHistory.recOn {A : Type u} {O : Type v}
    {motive : ∀ t : ℕ, ObsHistory A O t → Sort*}
    (zero : ∀ o : O, motive 0 (initObs o))
    (succ : ∀ t (h : ObsHistory A O t) (a : A) (r : ℝ) (o : O),
      motive t h → motive (t + 1) (stepObsHistory h a r o)) :
    ∀ {t : ℕ} (h : ObsHistory A O t), motive t h
  | 0, ⟨o⟩ => zero o
  | t + 1, (h, a, r, o) => succ t h a r o (ObsHistory.recOn zero succ h)

/-- Latest observation recorded in an `ObsHistory`. -/
def ObsHistory.latestObs {A O : Type*} : ∀ {t : ℕ}, ObsHistory A O t → O
  | 0, o => o.obs
  | _ + 1, (_, _, _, o) => o

@[simp, grind =]
lemma ObsHistory.latestObs_initObs {A : Type u} {O : Type v} (o : O) :
    ObsHistory.latestObs (initObs (A := A) o) = o := rfl

@[simp, grind =]
lemma ObsHistory.latestObs_stepObsHistory {A : Type u} {O : Type v} {t : ℕ}
    (h : ObsHistory A O t) (a : A) (r : ℝ) (o : O) :
    ObsHistory.latestObs (stepObsHistory h a r o) = o := rfl

/-- Prepends an initial `(o₀, a₀, r₀)` transition tuple to the front of an `ObsHistory`. -/
def prependObsHistory {A O : Type*} (o₀ : O) (a₀ : A) (r₀ : ℝ) :
    ∀ {t : ℕ}, ObsHistory A O t → ObsHistory A O (t + 1)
  | 0, o => (⟨o₀⟩, a₀, r₀, o.obs)
  | _ + 1, (h, a, r, o) => (prependObsHistory o₀ a₀ r₀ h, a, r, o)

@[simp, grind =]
lemma prependObsHistory_initObs {A : Type u} {O : Type v} (o₀ : O) (a₀ : A) (r₀ : ℝ)
    (o : O) :
    prependObsHistory o₀ a₀ r₀ (initObs o) = stepObsHistory (initObs o₀) a₀ r₀ o := rfl

@[simp, grind =]
lemma prependObsHistory_stepObsHistory {A : Type u} {O : Type v} (o₀ : O) (a₀ : A) (r₀ : ℝ)
    {t : ℕ} (h : ObsHistory A O t) (a : A) (r : ℝ) (o : O) :
    prependObsHistory o₀ a₀ r₀ (stepObsHistory h a r o) =
      stepObsHistory (prependObsHistory o₀ a₀ r₀ h) a r o := rfl

@[simp, grind =]
lemma latestObs_prependObsHistory {A O : Type*} (o₀ : O) (a₀ : A) (r₀ : ℝ) :
    ∀ {t : ℕ} (h : ObsHistory A O t),
      (prependObsHistory o₀ a₀ r₀ h).latestObs = h.latestObs
  | 0, _ => rfl
  | _ + 1, (_, _, _, _) => rfl

/-- Deterministic history-dependent policy mapping epoch `t` and history `h : ObsHistory A O t`
to an action in `A`. -/
abbrev HistoryPolicy (A O : Type*) : Type _ :=
  ∀ t : ℕ, ObsHistory A O t → A

/-- Randomized history-dependent policy mapping epoch `t` and history `h : ObsHistory A O t`
to a probability distribution over `A`. -/
abbrev RandHistoryPolicy (A O : Type*) : Type _ :=
  ∀ t : ℕ, ObsHistory A O t → PMF A

/-- Embeds a deterministic history-dependent policy as a pure randomized history policy. -/
noncomputable def HistoryPolicy.toRand {A O : Type*} (π : HistoryPolicy A O) :
    RandHistoryPolicy A O :=
  fun t h ↦ PMF.pure (π t h)

lemma HistoryPolicy.toRand_def {A O : Type*} (π : HistoryPolicy A O) :
    π.toRand = fun t h ↦ PMF.pure (π t h) := rfl

@[simp, grind =]
lemma HistoryPolicy.toRand_apply {A O : Type*} (π : HistoryPolicy A O)
    (t : ℕ) (h : ObsHistory A O t) :
    π.toRand t h = PMF.pure (π t h) := rfl

/-- One-step tail continuation of a randomized history policy after observing `o₀`, taking `a₀`,
and receiving reward `r₀`. -/
noncomputable def tailPolicy {A O : Type*} (o₀ : O) (a₀ : A) (r₀ : ℝ)
    (π : RandHistoryPolicy A O) : RandHistoryPolicy A O :=
  fun t h ↦ π (t + 1) (prependObsHistory o₀ a₀ r₀ h)

lemma tailPolicy_def {A O : Type*} (o₀ : O) (a₀ : A) (r₀ : ℝ)
    (π : RandHistoryPolicy A O) :
    tailPolicy o₀ a₀ r₀ π = fun t h ↦ π (t + 1) (prependObsHistory o₀ a₀ r₀ h) := rfl

@[simp, grind =]
lemma tailPolicy_apply {A O : Type*} (o₀ : O) (a₀ : A) (r₀ : ℝ)
    (π : RandHistoryPolicy A O) (t : ℕ) (h : ObsHistory A O t) :
    tailPolicy o₀ a₀ r₀ π t h = π (t + 1) (prependObsHistory o₀ a₀ r₀ h) := rfl

/-- Lifts a stationary deterministic state policy `d : S → A` through a state decoder
`dec : O → S` to a randomized history policy. -/
noncomputable def liftPolicy {S A O : Type*} (dec : O → S) (d : S → A) :
    RandHistoryPolicy A O :=
  fun _ h ↦ PMF.pure (d (dec h.latestObs))

lemma liftPolicy_def {S A O : Type*} (dec : O → S) (d : S → A) :
    liftPolicy dec d = fun _ h ↦ PMF.pure (d (dec h.latestObs)) := rfl

@[simp, grind =]
lemma liftPolicy_apply {S A O : Type*} (dec : O → S) (d : S → A)
    (t : ℕ) (h : ObsHistory A O t) :
    liftPolicy dec d t h = PMF.pure (d (dec h.latestObs)) := rfl

@[simp, grind =]
lemma tailPolicy_liftPolicy {S A O : Type*} (o₀ : O) (a₀ : A) (r₀ : ℝ)
    (dec : O → S) (d : S → A) :
    tailPolicy o₀ a₀ r₀ (liftPolicy dec d) = liftPolicy dec d := by
  ext t h a
  simp [tailPolicy, liftPolicy]

end HistoriesAndPolicies

section TrajectoryDistributions

variable {S A O : Type*}

/-- Joint distribution of `(s_t, h_t)` at epoch `t` under initial state distribution `b₀`,
transition kernel `P`, reward function `r`, observation kernel `Z`, and history policy `π`. -/
noncomputable def stateHistoryPMF (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    ∀ t : ℕ, PMF (S × ObsHistory A O t)
  | 0 => b₀.bind fun s ↦ (Z s).map fun o ↦ (s, initObs o)
  | t + 1 =>
    (stateHistoryPMF b₀ P r Z π t).bind fun ⟨s, h⟩ ↦
      (π t h).bind fun a ↦
        (P s a).bind fun s' ↦
          (Z s').map fun o' ↦ (s', stepObsHistory h a (r s a) o')

@[simp]
lemma stateHistoryPMF_zero (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    stateHistoryPMF b₀ P r Z π 0 = b₀.bind fun s ↦ (Z s).map fun o ↦ (s, initObs o) := rfl

lemma stateHistoryPMF_succ (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateHistoryPMF b₀ P r Z π (t + 1) =
      (stateHistoryPMF b₀ P r Z π t).bind fun ⟨s, h⟩ ↦
        (π t h).bind fun a ↦
          (P s a).bind fun s' ↦
            (Z s').map fun o' ↦ (s', stepObsHistory h a (r s a) o') := rfl

/-- One-step forward decomposition of `stateHistoryPMF` at epoch `t + 1` in terms of the initial
step `(s₀, o₀, a₀)` and the tail policy. -/
lemma stateHistoryPMF_succ_eq_bind (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    ∀ t : ℕ,
      stateHistoryPMF b₀ P r Z π (t + 1) =
        b₀.bind fun s₀ ↦ (Z s₀).bind fun o₀ ↦ (π 0 (initObs o₀)).bind fun a₀ ↦
          (stateHistoryPMF (P s₀ a₀) P r Z (tailPolicy o₀ a₀ (r s₀ a₀) π) t).map
            fun ⟨s', h'⟩ ↦ (s', prependObsHistory o₀ a₀ (r s₀ a₀) h')
  | 0 => by
    simp only [stateHistoryPMF_succ, stateHistoryPMF_zero, pmf_map_eq_bind, PMF.bind_bind,
      PMF.pure_bind, prependObsHistory_initObs]
  | t + 1 => by
    rw [stateHistoryPMF_succ, stateHistoryPMF_succ_eq_bind b₀ P r Z π t]
    simp only [stateHistoryPMF_succ, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind,
      prependObsHistory_stepObsHistory]
    rfl

/-- Joint distribution of `(s_t, a_t)` at epoch `t`. -/
noncomputable def stateActionPMF (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) : PMF (S × A) :=
  (stateHistoryPMF b₀ P r Z π t).bind fun ⟨s, h⟩ ↦ (π t h).map fun a ↦ (s, a)

lemma stateActionPMF_def (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateActionPMF b₀ P r Z π t =
      (stateHistoryPMF b₀ P r Z π t).bind fun ⟨s, h⟩ ↦ (π t h).map fun a ↦ (s, a) := rfl

lemma stateActionPMF_zero (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    stateActionPMF b₀ P r Z π 0 =
      b₀.bind fun s₀ ↦ (Z s₀).bind fun o₀ ↦ (π 0 (initObs o₀)).map fun a₀ ↦ (s₀, a₀) := by
  rw [stateActionPMF_def, stateHistoryPMF_zero]
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]

lemma stateActionPMF_succ (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateActionPMF b₀ P r Z π (t + 1) =
      b₀.bind fun s₀ ↦ (Z s₀).bind fun o₀ ↦ (π 0 (initObs o₀)).bind fun a₀ ↦
        stateActionPMF (P s₀ a₀) P r Z (tailPolicy o₀ a₀ (r s₀ a₀) π) t := by
  rw [stateActionPMF_def, stateHistoryPMF_succ_eq_bind]
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind, stateActionPMF_def]
  rfl

/-- Marginal state distribution at epoch `t` under initial distribution `b₀`, transition kernel `P`,
reward `r`, observation kernel `Z`, and history policy `π`. -/
noncomputable def stateDist (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) : PMF S :=
  (stateActionPMF b₀ P r Z π t).map Prod.fst

lemma stateDist_def (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateDist b₀ P r Z π t = (stateActionPMF b₀ P r Z π t).map Prod.fst := rfl

@[simp]
lemma stateDist_zero (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    stateDist b₀ P r Z π 0 = b₀ := by
  rw [stateDist_def, stateActionPMF_zero]
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind, pmf_bind_const, PMF.bind_pure]

lemma stateDist_succ (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateDist b₀ P r Z π (t + 1) =
      (stateActionPMF b₀ P r Z π t).bind fun ⟨s, a⟩ ↦ P s a := by
  rw [stateDist_def, stateActionPMF_def, stateHistoryPMF_succ, stateActionPMF_def]
  simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind, pmf_bind_const, PMF.bind_pure]

/-- `stateHistoryPMF` distributes over `PMF.bind` in the initial state distribution. -/
lemma stateHistoryPMF_bind {ι : Type*} (p : PMF ι) (f : ι → PMF S)
    (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    ∀ t : ℕ,
      stateHistoryPMF (p.bind f) P r Z π t =
        p.bind fun x ↦ stateHistoryPMF (f x) P r Z π t
  | 0 => by simp only [stateHistoryPMF_zero, PMF.bind_bind]
  | t + 1 => by
    rw [stateHistoryPMF_succ, stateHistoryPMF_bind p f P r Z π t]
    simp only [stateHistoryPMF_succ, PMF.bind_bind]

/-- `stateActionPMF` distributes over `PMF.bind` in the initial state distribution. -/
lemma stateActionPMF_bind {ι : Type*} (p : PMF ι) (f : ι → PMF S)
    (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateActionPMF (p.bind f) P r Z π t =
      p.bind fun x ↦ stateActionPMF (f x) P r Z π t := by
  rw [stateActionPMF_def, stateHistoryPMF_bind, PMF.bind_bind]
  rfl

/-- `stateDist` distributes over `PMF.bind` in the initial state distribution. -/
lemma stateDist_bind {ι : Type*} (p : PMF ι) (f : ι → PMF S)
    (P : S → A → PMF S) (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stateDist (p.bind f) P r Z π t =
      p.bind fun x ↦ stateDist (f x) P r Z π t := by
  rw [stateDist_def, stateActionPMF_bind, pmf_map_eq_bind, PMF.bind_bind]
  rfl

end TrajectoryDistributions

section ReturnEvaluation

variable {S A O : Type*} [Fintype S] [Fintype A]

private lemma toReal_bind_fintype_hp {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

/-- Expected one-step reward $\mathbb{E}[r(s_t, a_t) \mid b_0, \pi]$ at epoch `t`. -/
noncomputable def stepExpectedReward (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) : ℝ :=
  ∑ sa : S × A, (stateActionPMF b₀ P r Z π t sa).toReal * r sa.1 sa.2

lemma stepExpectedReward_def (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stepExpectedReward b₀ P r Z π t =
      ∑ sa : S × A, (stateActionPMF b₀ P r Z π t sa).toReal * r sa.1 sa.2 := rfl

/-- Finite-horizon $n$-step discounted expected return $V^\pi_n(b_0)$. -/
noncomputable def truncatedReturn (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, γ ^ t * stepExpectedReward b₀ P r Z π t

lemma truncatedReturn_def (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) :
    truncatedReturn b₀ P r Z γ π n =
      ∑ t ∈ Finset.range n, γ ^ t * stepExpectedReward b₀ P r Z π t := rfl

@[simp, grind =]
lemma truncatedReturn_zero (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) :
    truncatedReturn b₀ P r Z γ π 0 = 0 := by
  simp [truncatedReturn]

/-- Infinite-horizon discounted expected return $V^\pi(b_0) = \sum_{t=0}^\infty \gamma^t
\mathbb{E}[r(s_t, a_t) \mid b_0, \pi]$. -/
noncomputable def policyReturn (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) : ℝ :=
  ∑' t : ℕ, γ ^ t * stepExpectedReward b₀ P r Z π t

lemma policyReturn_def (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) :
    policyReturn b₀ P r Z γ π = ∑' t : ℕ, γ ^ t * stepExpectedReward b₀ P r Z π t := rfl

/-- Optimal infinite-horizon discounted expected return $V^*(b_0)$ over all history-dependent
policies. -/
noncomputable def optPolicyReturn (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) : ℝ :=
  sSup (Set.range fun π : RandHistoryPolicy A O ↦ policyReturn b₀ P r Z γ π)

lemma optPolicyReturn_def (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) :
    optPolicyReturn b₀ P r Z γ =
      sSup (Set.range fun π : RandHistoryPolicy A O ↦ policyReturn b₀ P r Z γ π) := rfl

private lemma abs_stepExpectedReward_le (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    |stepExpectedReward b₀ P r Z π t| ≤ ∑ sa : S × A, |r sa.1 sa.2| := by
  rw [stepExpectedReward_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun sa _ ↦ ?_
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle : (stateActionPMF b₀ P r Z π t sa).toReal ≤ 1 := by
    have h1 : stateActionPMF b₀ P r Z π t sa ≤ 1 := PMF.coe_le_one _ sa
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h1
  exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- For `0 ≤ γ < 1`, the discounted per-step expected rewards are absolutely summable. -/
theorem summable_stepExpectedReward (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) :
    Summable fun t : ℕ ↦ γ ^ t * stepExpectedReward b₀ P r Z π t := by
  set M : ℝ := ∑ sa : S × A, |r sa.1 sa.2|
  have hgeom : Summable fun t : ℕ ↦ M * γ ^ t :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_stepExpectedReward_le b₀ P r Z π t) (pow_nonneg hγ₀ t)

/-- Value iteration limit: finite-horizon $n$-step discounted returns $V^\pi_n(b_0)$ converge to
$V^\pi(b_0)$ as $n \to \infty$. -/
theorem truncatedReturn_tendsto_policyReturn (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RandHistoryPolicy A O) :
    Tendsto (truncatedReturn b₀ P r Z γ π) atTop (𝓝 (policyReturn b₀ P r Z γ π)) :=
  (summable_stepExpectedReward b₀ P r Z hγ₀ hγ₁ π).hasSum.tendsto_sum_nat

private lemma stepExpectedReward_zero [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) :
    stepExpectedReward b₀ P r Z π 0 =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal * r s₀ a₀ := by
  classical
  rw [stepExpectedReward_def]
  simp only [stateActionPMF_zero, pmf_map_eq_bind, toReal_bind_fintype_hp]
  have hinner : ∀ (s₀ : S) (a₀ : A),
      (∑ sa : S × A, (PMF.pure (s₀, a₀) sa).toReal * r sa.1 sa.2) = r s₀ a₀ :=
    fun s₀ a₀ ↦ by
      rw [Finset.sum_eq_single (s₀, a₀)]
      · simp
      · intro sa _ hsa
        simp [PMF.pure_apply, hsa]
      · intro hsa
        exact absurd (Finset.mem_univ (s₀, a₀)) hsa
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hinner s₀ a₀]

private lemma stepExpectedReward_succ [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (π : RandHistoryPolicy A O) (t : ℕ) :
    stepExpectedReward b₀ P r Z π (t + 1) =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
          stepExpectedReward (P s₀ a₀) P r Z (tailPolicy o₀ a₀ (r s₀ a₀) π) t := by
  classical
  rw [stepExpectedReward_def]
  simp only [stateActionPMF_succ, toReal_bind_fintype_hp, stepExpectedReward_def]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
  exact Finset.sum_comm

/-- One-step Bellman decomposition of finite-horizon `n + 1` discounted return. -/
theorem truncatedReturn_succ [Fintype O] (b₀ : PMF S) (P : S → A → PMF S)
    (r : S → A → ℝ) (Z : S → PMF O) (γ : ℝ) (π : RandHistoryPolicy A O) (n : ℕ) :
    truncatedReturn b₀ P r Z γ π (n + 1) =
      ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
        ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
          (r s₀ a₀ + γ * truncatedReturn (P s₀ a₀) P r Z γ (tailPolicy o₀ a₀ (r s₀ a₀) π) n) := by
  have hsum :
      (∑ t ∈ Finset.range n, γ ^ (t + 1) * stepExpectedReward b₀ P r Z π (t + 1)) =
        ∑ s₀ : S, (b₀ s₀).toReal * ∑ o₀ : O, (Z s₀ o₀).toReal *
          ∑ a₀ : A, (π 0 (initObs o₀) a₀).toReal *
            (γ * truncatedReturn (P s₀ a₀) P r Z γ (tailPolicy o₀ a₀ (r s₀ a₀) π) n) := by
    simp only [stepExpectedReward_succ, Finset.mul_sum, truncatedReturn_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    simp only [pow_succ']
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [truncatedReturn_def, Finset.sum_range_succ', pow_zero, one_mul, stepExpectedReward_zero,
    hsum, add_comm]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

end ReturnEvaluation

end Papers.arxiv_2407_07310
