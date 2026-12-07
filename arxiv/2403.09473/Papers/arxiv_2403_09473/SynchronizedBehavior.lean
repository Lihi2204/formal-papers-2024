module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics" (compiled title:
   "Analysis of a continuous opinion and discrete action dynamics model coupled with an external
   observation dynamics"), arXiv:2403.09473v3, https://arxiv.org/abs/2403.09473, DOI:
   https://doi.org/10.23919/ECC64448.2024.10591291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09473.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Synchronized Behavior of Coupled CODA and Pollution Dynamics

Formalization of Section 4 and the Section 5.2 complete-graph
fully synchronized witness of `arXiv:2403.09473v3`
(`main_arxiv.tex`), under standard Lean axioms. Time-`k` FS
repairs/counterexamples and Proposition 6 Lyapunov stability / boundary instability counterexamples
live in `Papers.arxiv_2403_09473.StabilityAndTimeKFS`.

## Main declarations

- **Fully synchronized opinions and synchronized actions (Definition 3)**:
  `Dynamics.IsFullySynchronized`, `Dynamics.isFullySynchronized_const`,
  `Dynamics.IsSynchronizedAction`, `Dynamics.isSynchronizedAction_const`.
- **Forward invariance and scalar 2D trajectory reduction (Proposition 4 & Remark 1)**:
  `Dynamics.isFullySynchronized_opinionStep`, `Dynamics.isFullySynchronized_decoupledOpinion`,
  `Dynamics.isSynchronizedAction_decoupledAction`, `Dynamics.isFullySynchronized_coupledOpinion`,
  `Dynamics.isSynchronizedAction_coupledAction`, `Dynamics.syncCoupledState`,
  `Dynamics.syncOpinion`, `Dynamics.syncAction`, `Dynamics.syncPollution`,
  `Dynamics.syncEnvAction`, `Dynamics.coupledState_eq_sync_of_isFullySynchronized`,
  `Dynamics.coupledEffectiveField_eq_of_isFullySynchronized`.
- **Non-equilibrium of mixed action pairs for `1 / 2 < β < 1` (Proposition 5)**:
  `Dynamics.not_eventually_action_pair_one_neg_one`,
  `Dynamics.not_eventually_action_pair_neg_one_one`,
  `Dynamics.not_eventually_action_pair_one_neg_one_beta_one_counterexample`.
- **Equilibrium thresholds `pMax` and `pMin` and convergence (Proposition 6)**:
  `Dynamics.pMax`, `Dynamics.pMin`, `Dynamics.action_pair_one_one_invariant_iff_pMax_le`,
  `Dynamics.tendsto_equilibrium_one_one_of_pMax_le`,
  `Dynamics.action_pair_neg_one_neg_one_invariant_iff_pMin_ge`,
  `Dynamics.tendsto_equilibrium_neg_one_neg_one_of_pMin_ge`.
- **Infinitely many switches and Section 5.2 complete-graph witness**:
  `Dynamics.infinitely_many_action_switches_of_pMin_lt_pbar_lt_pMax`,
  `Dynamics.completeDigraph20`, `Dynamics.exists_complete20_fs_oscillatory_witness`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v3`):
  - Section 4, Definition 3: `Dynamics.IsFullySynchronized`, `Dynamics.IsSynchronizedAction`.
  - Section 4, Proposition 4: `Dynamics.isFullySynchronized_opinionStep`,
    `Dynamics.isFullySynchronized_decoupledOpinion`, `Dynamics.isFullySynchronized_coupledOpinion`,
    `Dynamics.coupledState_eq_sync_of_isFullySynchronized`.
  - Section 4, Remark 1: `Dynamics.coupledEffectiveField_eq_of_isFullySynchronized`.
  - Section 4, Proposition 5:
    `Dynamics.not_eventually_action_pair_one_neg_one`,
    `Dynamics.not_eventually_action_pair_neg_one_one`,
    `Dynamics.not_eventually_action_pair_one_neg_one_beta_one_counterexample`.
  - Section 4, Proposition 6: `Dynamics.pMax`, `Dynamics.pMin`,
    `Dynamics.action_pair_one_one_invariant_iff_pMax_le`,
    `Dynamics.tendsto_equilibrium_one_one_of_pMax_le`,
    `Dynamics.action_pair_neg_one_neg_one_invariant_iff_pMin_ge`,
    `Dynamics.tendsto_equilibrium_neg_one_neg_one_of_pMin_ge` (see also
    `Papers.arxiv_2403_09473.StabilityAndTimeKFS` for fixed-point invariance, Lyapunov stability,
    and boundary instability).
  - Section 4, oscillatory regime (`p_min < pbar < p_max`):
    `Dynamics.infinitely_many_action_switches_of_pMin_lt_pbar_lt_pMax`.
  - Section 5.2, complete graph on `20` vertices:
    `Dynamics.completeDigraph20`, `Dynamics.exists_complete20_fs_oscillatory_witness`.

## Formalization Notes

- Proposition 4 and Remark 1 at arbitrary time `k` fail without `θ(k) ≠ 0`; see
  `Dynamics.fs_time_k_prop4_remark1_counterexample` in `StabilityAndTimeKFS.lean`.
- Proposition 5 in `main_arxiv.tex` writes `\{(1,-1), (1,-1)\}`,
  a typographical duplication of `(1,-1)` for `\{(1,-1), (-1,1)\}` as confirmed by the subsequent
  proof referring to "each of the two points" and the four-element set `\mathcal{S}` above it.
  At the upper coupling endpoint `β = 1` (permitted by `0 ≤ β ≤ 1` in Section 2), an off-border
  fully synchronized trajectory can pass through `θ = 0` to `θ = 1` and subsequently persist in
  `(1, -1)`, formalized in
  `Dynamics.not_eventually_action_pair_one_neg_one_beta_one_counterexample`.
- Proposition 6 Lyapunov stability on `[-1, 1]^V × ℝ` requires strict `p_max < pbar` (resp.
  `pbar < p_min`) when `1 / 2 < β < 1`; see `StabilityAndTimeKFS.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

open Finset Filter

section SynchronizationDefs

/-- An opinion profile `θ : V → ℝ` is Fully Synchronized (FS) if all agents share the same
opinion value. -/
@[expose] def IsFullySynchronized {V : Type*} (θ : V → ℝ) : Prop :=
  ∀ i j : V, θ i = θ j

/-- Definitional unfolding of `Dynamics.IsFullySynchronized`. -/
lemma isFullySynchronized_def {V : Type*} (θ : V → ℝ) :
    IsFullySynchronized θ = (∀ i j : V, θ i = θ j) := rfl

/-- Characterization of `Dynamics.IsFullySynchronized`. -/
@[simp, grind =]
theorem isFullySynchronized_iff {V : Type*} {θ : V → ℝ} :
    IsFullySynchronized θ ↔ ∀ i j : V, θ i = θ j := .rfl

/-- Every constant opinion profile is fully synchronized. -/
theorem isFullySynchronized_const {V : Type*} (c : ℝ) :
    IsFullySynchronized (fun _ : V ↦ c) :=
  fun _ _ ↦ rfl

/-- An action profile `q : V → ℝ` is synchronized if all agents play the same action. -/
@[expose] def IsSynchronizedAction {V : Type*} (q : V → ℝ) : Prop :=
  ∀ i j : V, q i = q j

/-- Definitional unfolding of `Dynamics.IsSynchronizedAction`. -/
lemma isSynchronizedAction_def {V : Type*} (q : V → ℝ) :
    IsSynchronizedAction q = (∀ i j : V, q i = q j) := rfl

/-- Characterization of `Dynamics.IsSynchronizedAction`. -/
@[simp, grind =]
theorem isSynchronizedAction_iff {V : Type*} {q : V → ℝ} :
    IsSynchronizedAction q ↔ ∀ i j : V, q i = q j := .rfl

/-- Every constant action profile is synchronized. -/
theorem isSynchronizedAction_const {V : Type*} (c : ℝ) :
    IsSynchronizedAction (fun _ : V ↦ c) :=
  fun _ _ ↦ rfl

private lemma isSynchronizedAction_initOpinionAction {V : Type*} {θ : V → ℝ}
    (hθ : IsFullySynchronized θ) :
    IsSynchronizedAction (fun i ↦ initOpinionAction (θ i)) :=
  fun i j ↦ congrArg initOpinionAction (hθ i j)

end SynchronizationDefs

section ForwardInvarianceAndReduction

variable {V : Type*} [Fintype V]

private lemma opinionStep_eq_of_isSynchronizedAction (G : Digraph V) (β : ℝ) (θ : V → ℝ)
    {q : V → ℝ} (hq : IsSynchronizedAction q) (qp : ℝ) {i : V} (hdeg : 0 < G.inDegree i) :
    opinionStep G β θ q qp i =
      cubicOpinionMap ((1 - β) * q i + β * qp) (θ i) := by
  have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hsum : ∑ u ∈ inNeighborFinset G i, (q u - θ i) =
      (G.inDegree i : ℝ) * (q i - θ i) := by
    calc ∑ u ∈ inNeighborFinset G i, (q u - θ i)
        = ∑ _u ∈ inNeighborFinset G i, (q i - θ i) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hq u i]
      _ = (G.inDegree i : ℝ) * (q i - θ i) := by
          rw [Finset.sum_const, card_inNeighborFinset, nsmul_eq_mul]
  rw [opinionStep_def, hsum, cubicOpinionMap_def]
  congr 1
  congr 1
  field_simp [hdeg_ne]
  ring

/-- Forward invariance of full synchronization under one CODA opinion step when every agent has
positive in-degree and actions are synchronized. -/
theorem isFullySynchronized_opinionStep (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    (β : ℝ) {θ q : V → ℝ} (hθ : IsFullySynchronized θ) (hq : IsSynchronizedAction q)
    (qp : ℝ) :
    IsFullySynchronized (opinionStep G β θ q qp) := by
  intro i j
  rw [opinionStep_eq_of_isSynchronizedAction G β θ hq qp (hdeg i),
    opinionStep_eq_of_isSynchronizedAction G β θ hq qp (hdeg j), hθ i j, hq i j]

private lemma decoupled_sync_aux (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    (β : ℝ) (qp : ℕ → ℝ) {θ₀ : V → ℝ} (hθ₀ : IsFullySynchronized θ₀) (k : ℕ) :
    IsFullySynchronized (decoupledOpinion G β qp θ₀ k) ∧
      IsSynchronizedAction (decoupledAction G β qp θ₀ k) := by
  induction k with
  | zero =>
    exact ⟨by simpa using hθ₀, isSynchronizedAction_initOpinionAction hθ₀⟩
  | succ k ih =>
    have hθ_succ : IsFullySynchronized (decoupledOpinion G β qp θ₀ (k + 1)) := by
      rw [decoupledOpinion_succ]
      exact isFullySynchronized_opinionStep G hdeg β ih.1 ih.2 (qp k)
    refine ⟨hθ_succ, ?_⟩
    intro i j
    rw [decoupledAction_succ, decoupledAction_succ, ih.2 i j, hθ_succ i j]

/-- Forward invariance of full synchronization along decoupled opinion trajectories. -/
theorem isFullySynchronized_decoupledOpinion (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    (β : ℝ) (qp : ℕ → ℝ) {θ₀ : V → ℝ} (hθ₀ : IsFullySynchronized θ₀) (k : ℕ) :
    IsFullySynchronized (decoupledOpinion G β qp θ₀ k) :=
  (decoupled_sync_aux G hdeg β qp hθ₀ k).1

/-- Forward invariance of synchronized actions along decoupled action trajectories. -/
theorem isSynchronizedAction_decoupledAction (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    (β : ℝ) (qp : ℕ → ℝ) {θ₀ : V → ℝ} (hθ₀ : IsFullySynchronized θ₀) (k : ℕ) :
    IsSynchronizedAction (decoupledAction G β qp θ₀ k) :=
  (decoupled_sync_aux G hdeg β qp hθ₀ k).2

/-- Forward invariance of full synchronization along coupled opinion trajectories. -/
theorem isFullySynchronized_coupledOpinion (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (hθ₀ : IsFullySynchronized θ₀) (p₀ : ℝ) (k : ℕ) :
    IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ k) := by
  rw [coupledOpinion_eq_decoupledOpinion]
  exact isFullySynchronized_decoupledOpinion G hdeg β _ hθ₀ k

/-- Forward invariance of synchronized actions along coupled action trajectories. -/
theorem isSynchronizedAction_coupledAction (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (hθ₀ : IsFullySynchronized θ₀) (p₀ : ℝ) (k : ℕ) :
    IsSynchronizedAction (coupledAction G β γ emin emax pbar θ₀ p₀ k) := by
  rw [coupledAction_eq_decoupledAction]
  exact isSynchronizedAction_decoupledAction G hdeg β _ hθ₀ k

/-- Reduced scalar 2D synchronized state `(θ(k), q(k), p(k), q_p(k))` on a network of size `N`.
-/
@[expose] noncomputable def syncCoupledState (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) :
    ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (θInit, initOpinionAction θInit, p₀, initEnvAction pbar p₀)
  | k + 1 =>
    let st := syncCoupledState N β γ emin emax pbar θInit p₀ k
    let θ' := cubicOpinionMap ((1 - β) * st.2.1 + β * st.2.2.2) st.1
    let q' := opinionActionStep st.2.1 θ'
    let p' := γ * st.2.2.1 + (N : ℝ) * agentEmission emin emax st.2.1
    let qp' := envActionStep pbar st.2.2.2 p'
    (θ', q', p', qp')

@[simp]
theorem syncCoupledState_zero (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) :
    syncCoupledState N β γ emin emax pbar θInit p₀ 0 =
      (θInit, initOpinionAction θInit, p₀, initEnvAction pbar p₀) := rfl

@[simp]
theorem syncCoupledState_succ (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncCoupledState N β γ emin emax pbar θInit p₀ (k + 1) =
      let st := syncCoupledState N β γ emin emax pbar θInit p₀ k
      let θ' := cubicOpinionMap ((1 - β) * st.2.1 + β * st.2.2.2) st.1
      let q' := opinionActionStep st.2.1 θ'
      let p' := γ * st.2.2.1 + (N : ℝ) * agentEmission emin emax st.2.1
      let qp' := envActionStep pbar st.2.2.2 p'
      (θ', q', p', qp') := rfl

/-- Definitional unfolding of `Dynamics.syncCoupledState`. -/
lemma syncCoupledState_def (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncCoupledState N β γ emin emax pbar θInit p₀ k =
      match k with
      | 0 => (θInit, initOpinionAction θInit, p₀, initEnvAction pbar p₀)
      | k + 1 =>
        let st := syncCoupledState N β γ emin emax pbar θInit p₀ k
        let θ' := cubicOpinionMap ((1 - β) * st.2.1 + β * st.2.2.2) st.1
        let q' := opinionActionStep st.2.1 θ'
        let p' := γ * st.2.2.1 + (N : ℝ) * agentEmission emin emax st.2.1
        let qp' := envActionStep pbar st.2.2.2 p'
        (θ', q', p', qp') := by
  cases k <;> rfl

/-- Reduced scalar opinion `θ(k)` at time `k`. -/
@[expose] noncomputable def syncOpinion (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) : ℝ :=
  (syncCoupledState N β γ emin emax pbar θInit p₀ k).1

/-- Definitional unfolding of `Dynamics.syncOpinion`. -/
lemma syncOpinion_def (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncOpinion N β γ emin emax pbar θInit p₀ k =
      (syncCoupledState N β γ emin emax pbar θInit p₀ k).1 := rfl

/-- Reduced scalar action `q(k)` at time `k`. -/
@[expose] noncomputable def syncAction (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) : ℝ :=
  (syncCoupledState N β γ emin emax pbar θInit p₀ k).2.1

/-- Definitional unfolding of `Dynamics.syncAction`. -/
lemma syncAction_def (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncAction N β γ emin emax pbar θInit p₀ k =
      (syncCoupledState N β γ emin emax pbar θInit p₀ k).2.1 := rfl

/-- Reduced scalar pollution `p(k)` at time `k`. -/
@[expose] noncomputable def syncPollution (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) : ℝ :=
  (syncCoupledState N β γ emin emax pbar θInit p₀ k).2.2.1

/-- Definitional unfolding of `Dynamics.syncPollution`. -/
lemma syncPollution_def (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncPollution N β γ emin emax pbar θInit p₀ k =
      (syncCoupledState N β γ emin emax pbar θInit p₀ k).2.2.1 := rfl

/-- Reduced scalar environment observation action `q_p(k)` at time `k`. -/
@[expose] noncomputable def syncEnvAction (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) : ℝ :=
  (syncCoupledState N β γ emin emax pbar θInit p₀ k).2.2.2

/-- Definitional unfolding of `Dynamics.syncEnvAction`. -/
lemma syncEnvAction_def (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncEnvAction N β γ emin emax pbar θInit p₀ k =
      (syncCoupledState N β γ emin emax pbar θInit p₀ k).2.2.2 := rfl

@[simp]
theorem syncOpinion_zero (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) :
    syncOpinion N β γ emin emax pbar θInit p₀ 0 = θInit := rfl

@[simp]
theorem syncOpinion_succ (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncOpinion N β γ emin emax pbar θInit p₀ (k + 1) =
      cubicOpinionMap ((1 - β) * syncAction N β γ emin emax pbar θInit p₀ k +
        β * syncEnvAction N β γ emin emax pbar θInit p₀ k)
        (syncOpinion N β γ emin emax pbar θInit p₀ k) := rfl

@[simp]
theorem syncAction_zero (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) :
    syncAction N β γ emin emax pbar θInit p₀ 0 = initOpinionAction θInit := rfl

@[simp]
theorem syncAction_succ (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncAction N β γ emin emax pbar θInit p₀ (k + 1) =
      opinionActionStep (syncAction N β γ emin emax pbar θInit p₀ k)
        (syncOpinion N β γ emin emax pbar θInit p₀ (k + 1)) := rfl

@[simp]
theorem syncPollution_zero (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) :
    syncPollution N β γ emin emax pbar θInit p₀ 0 = p₀ := rfl

@[simp]
theorem syncPollution_succ (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncPollution N β γ emin emax pbar θInit p₀ (k + 1) =
      γ * syncPollution N β γ emin emax pbar θInit p₀ k +
        (N : ℝ) * agentEmission emin emax (syncAction N β γ emin emax pbar θInit p₀ k) := rfl

@[simp]
theorem syncEnvAction_zero (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) :
    syncEnvAction N β γ emin emax pbar θInit p₀ 0 = initEnvAction pbar p₀ := rfl

@[simp]
theorem syncEnvAction_succ (N : ℕ) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    syncEnvAction N β γ emin emax pbar θInit p₀ (k + 1) =
      envActionStep pbar (syncEnvAction N β γ emin emax pbar θInit p₀ k)
        (syncPollution N β γ emin emax pbar θInit p₀ (k + 1)) := rfl

/-- Reduction of the `N`-agent coupled trajectory with uniform initial opinion `θ₀ = fun _ ↦ θInit`
to the 2D scalar synchronized dynamics when every vertex has positive in-degree. -/
theorem coupledState_eq_sync_of_isFullySynchronized (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (β γ emin emax pbar θInit p₀ : ℝ) (k : ℕ) :
    (∀ i : V, coupledOpinion G β γ emin emax pbar (fun _ ↦ θInit) p₀ k i =
      syncOpinion (Fintype.card V) β γ emin emax pbar θInit p₀ k) ∧
    (∀ i : V, coupledAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ k i =
      syncAction (Fintype.card V) β γ emin emax pbar θInit p₀ k) ∧
    coupledPollution G β γ emin emax pbar (fun _ ↦ θInit) p₀ k =
      syncPollution (Fintype.card V) β γ emin emax pbar θInit p₀ k ∧
    coupledEnvAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ k =
      syncEnvAction (Fintype.card V) β γ emin emax pbar θInit p₀ k := by
  induction k with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ihθ, ihq, ihp, ihqp⟩ := ih
    have hq_sync : IsSynchronizedAction
        (coupledAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ k) :=
      fun i j ↦ by rw [ihq i, ihq j]
    have hθ_succ : ∀ i : V,
        coupledOpinion G β γ emin emax pbar (fun _ ↦ θInit) p₀ (k + 1) i =
          syncOpinion (Fintype.card V) β γ emin emax pbar θInit p₀ (k + 1) := by
      intro i
      rw [coupledOpinion_succ, opinionStep_eq_of_isSynchronizedAction G β _ hq_sync _ (hdeg i),
        ihθ i, ihq i, ihqp, syncOpinion_succ]
    have hq_succ : ∀ i : V,
        coupledAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ (k + 1) i =
          syncAction (Fintype.card V) β γ emin emax pbar θInit p₀ (k + 1) := by
      intro i
      rw [coupledAction_succ, ihq i, hθ_succ i, syncAction_succ]
    have hp_succ : coupledPollution G β γ emin emax pbar (fun _ ↦ θInit) p₀ (k + 1) =
        syncPollution (Fintype.card V) β γ emin emax pbar θInit p₀ (k + 1) := by
      rw [coupledPollution_succ, pollutionStep_def, syncPollution_succ, ihp]
      have hsum : ∑ i : V, agentEmission emin emax
          (coupledAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ k i) =
          (Fintype.card V : ℝ) *
            agentEmission emin emax
              (syncAction (Fintype.card V) β γ emin emax pbar θInit p₀ k) := by
        calc ∑ i : V, agentEmission emin emax
              (coupledAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ k i)
            = ∑ _i : V, agentEmission emin emax
                (syncAction (Fintype.card V) β γ emin emax pbar θInit p₀ k) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [ihq i]
          _ = (Fintype.card V : ℝ) * agentEmission emin emax
                (syncAction (Fintype.card V) β γ emin emax pbar θInit p₀ k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum]
    have hqp_succ : coupledEnvAction G β γ emin emax pbar (fun _ ↦ θInit) p₀ (k + 1) =
        syncEnvAction (Fintype.card V) β γ emin emax pbar θInit p₀ (k + 1) := by
      rw [coupledEnvAction_succ, ihqp, hp_succ, syncEnvAction_succ]
    exact ⟨hθ_succ, hq_succ, hp_succ, hqp_succ⟩

private lemma effectiveField_eq_of_isSynchronizedAction (G : Digraph V) (β : ℝ) {q : V → ℝ}
    (hq : IsSynchronizedAction q) (hqb : ∀ j : V, IsBinaryAction (q j)) (qp : ℝ) {i : V}
    (hdeg : 0 < G.inDegree i) :
    effectiveField G β q qp i = (1 - β) * q i + β * qp := by
  have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hsum : ∑ j ∈ inNeighborFinset G i, q j = (G.inDegree i : ℝ) * q i := by
    calc ∑ j ∈ inNeighborFinset G i, q j
        = ∑ _j ∈ inNeighborFinset G i, q i :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hq j i]
      _ = (G.inDegree i : ℝ) * q i := by
          rw [Finset.sum_const, card_inNeighborFinset, nsmul_eq_mul]
  rw [effectiveField_def, ← sum_inNeighborFinset_action_eq G i (fun j _ ↦ hqb j), hsum]
  congr 1
  field_simp [hdeg_ne]

/-- Remark 1: along a fully synchronized coupled trajectory, the effective target field simplifies
to `(1 - β) * q_i(k) + β * q_p(k)`. -/
theorem coupledEffectiveField_eq_of_isFullySynchronized (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ}
    (hθ₀ : IsFullySynchronized θ₀) (p₀ : ℝ) (k : ℕ) (i : V) :
    coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i =
      (1 - β) * coupledAction G β γ emin emax pbar θ₀ p₀ k i +
        β * coupledEnvAction G β γ emin emax pbar θ₀ p₀ k := by
  rw [coupledEffectiveField_eq]
  exact effectiveField_eq_of_isSynchronizedAction G β
    (isSynchronizedAction_coupledAction G hdeg β γ emin emax pbar hθ₀ p₀ k)
    (isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k) _ (hdeg i)

end ForwardInvarianceAndReduction

section SignSymmetry

private lemma initOpinionAction_neg {x : ℝ} (hx : x ≠ 0) :
    initOpinionAction (-x) = -initOpinionAction x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [initOpinionAction_of_neg hlt, initOpinionAction_of_pos (neg_pos.mpr hlt), neg_neg]
  · rw [initOpinionAction_of_pos hgt, initOpinionAction_of_neg (neg_lt_zero.mpr hgt)]

private lemma opinionActionStep_neg (q θ : ℝ) :
    opinionActionStep (-q) (-θ) = -opinionActionStep q θ := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [opinionActionStep_of_neg _ hlt, opinionActionStep_of_pos _ (neg_pos.mpr hlt), neg_neg]
  · simp
  · rw [opinionActionStep_of_pos _ hgt, opinionActionStep_of_neg _ (neg_lt_zero.mpr hgt)]

private lemma initEnvAction_neg {pbar p : ℝ} (hp : p ≠ pbar) :
    initEnvAction (-pbar) (-p) = -initEnvAction pbar p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [initEnvAction_of_lt hlt, initEnvAction_of_gt (neg_lt_neg hlt)]
  · rw [initEnvAction_of_gt hgt, initEnvAction_of_lt (neg_lt_neg hgt), neg_neg]

private lemma envActionStep_neg (pbar qp p : ℝ) :
    envActionStep (-pbar) (-qp) (-p) = -envActionStep pbar qp p := by
  rcases lt_trichotomy p pbar with hlt | rfl | hgt
  · rw [envActionStep_of_lt _ _ hlt, envActionStep_of_gt _ _ (neg_lt_neg hlt)]
  · simp
  · rw [envActionStep_of_gt _ _ hgt, envActionStep_of_lt _ _ (neg_lt_neg hgt), neg_neg]

private lemma agentEmission_neg {emin emax q : ℝ} (hq : IsBinaryAction q) :
    agentEmission (-emax) (-emin) (-q) = -agentEmission emin emax q := by
  rcases hq with rfl | rfl <;> simp

private lemma isOffBorderInitial_neg_iff {V : Type*} {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ} :
    IsOffBorderInitial (-pbar) (fun i ↦ -θ₀ i) (-p₀) ↔ IsOffBorderInitial pbar θ₀ p₀ := by
  simp only [isOffBorderInitial_iff, Set.mem_Ioo, neg_ne_zero, ne_eq, neg_inj]
  constructor
  · rintro ⟨hθ, hp⟩
    exact ⟨fun i ↦ ⟨⟨by linarith [(hθ i).1.2], by linarith [(hθ i).1.1]⟩, (hθ i).2⟩, hp⟩
  · rintro ⟨hθ, hp⟩
    exact ⟨fun i ↦ ⟨⟨by linarith [(hθ i).1.2], by linarith [(hθ i).1.1]⟩, (hθ i).2⟩, hp⟩

private lemma isFullySynchronized_neg_iff {V : Type*} {θ₀ : V → ℝ} :
    IsFullySynchronized (fun i ↦ -θ₀ i) ↔ IsFullySynchronized θ₀ := by
  simp only [isFullySynchronized_iff, neg_inj]

private lemma coupledState_neg_eq {V : Type*} [Fintype V] (G : Digraph V)
    (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (k : ℕ) :
    (∀ i : V, coupledOpinion G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i =
      -coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) ∧
    (∀ i : V, coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i =
      -coupledAction G β γ emin emax pbar θ₀ p₀ k i) ∧
    coupledPollution G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k =
      -coupledPollution G β γ emin emax pbar θ₀ p₀ k ∧
    coupledEnvAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k =
      -coupledEnvAction G β γ emin emax pbar θ₀ p₀ k := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun i ↦ ?_, rfl, ?_⟩
    · rw [coupledAction_zero, coupledAction_zero, initOpinionAction_neg (hoff.opinion_ne_zero i)]
    · rw [coupledEnvAction_zero, coupledEnvAction_zero, initEnvAction_neg hoff.pollution_ne]
  | succ k ih =>
    obtain ⟨ihθ, ihq, ihp, ihqp⟩ := ih
    have hθ_succ : ∀ i : V,
        coupledOpinion G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) i =
          -coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i := by
      intro i
      rw [coupledOpinion_succ, coupledOpinion_succ, opinionStep_def, opinionStep_def]
      have hsum : ∑ j ∈ inNeighborFinset G i,
          (coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k j -
            coupledOpinion G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i) =
          -(∑ j ∈ inNeighborFinset G i,
            (coupledAction G β γ emin emax pbar θ₀ p₀ k j -
              coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ihq j, ihθ i]
        ring
      rw [hsum, ihθ i, ihqp]
      ring
    have hq_succ : ∀ i : V,
        coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) i =
          -coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i := by
      intro i
      rw [coupledAction_succ, coupledAction_succ, ihq i, hθ_succ i, opinionActionStep_neg]
    have hp_succ :
        coupledPollution G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) =
          -coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) := by
      rw [coupledPollution_succ, coupledPollution_succ, pollutionStep_def, pollutionStep_def, ihp]
      have hsum : ∑ i : V, agentEmission (-emax) (-emin)
          (coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i) =
          -(∑ i : V, agentEmission emin emax
            (coupledAction G β γ emin emax pbar θ₀ p₀ k i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ihq i, agentEmission_neg (isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k i)]
      rw [hsum]
      ring
    have hqp_succ :
        coupledEnvAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) =
          -coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1) := by
      rw [coupledEnvAction_succ, coupledEnvAction_succ, ihqp, hp_succ, envActionStep_neg]
    exact ⟨hθ_succ, hq_succ, hp_succ, hqp_succ⟩

end SignSymmetry

section MixedActionNonEquilibrium

variable {V : Type*} [Fintype V]

private lemma coupledOpinion_lt_one_of_eventually_one_neg_one (G : Digraph V)
    {β γ emin emax pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hγ0 : 0 < γ)
    (hβ0 : 0 ≤ β) (hβgt : 1 / 2 < β) (hβlt1 : β < 1) {i : V} {kStar : ℕ}
    (h : ∀ k ≥ kStar, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1 ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ kStar i < 1 := by
  have hIcc : ∀ m : ℕ, coupledOpinion G β γ emin emax pbar θ₀ p₀ m i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun m ↦ coupledOpinion_mem_Icc G hβ0 hβlt1.le γ emin emax pbar p₀ (hdeg i)
      (hoff.mem_Icc i) m
  by_contra hnot
  have heq1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ kStar i = 1 :=
    le_antisymm (hIcc kStar).2 (not_lt.mp hnot)
  have hex : ∃ m ≤ kStar, coupledOpinion G β γ emin emax pbar θ₀ p₀ m i = 1 :=
    ⟨kStar, le_rfl, heq1⟩
  classical
  have hm_le : Nat.find hex ≤ kStar := (Nat.find_spec hex).1
  have hm_eq : coupledOpinion G β γ emin emax pbar θ₀ p₀ (Nat.find hex) i = 1 :=
    (Nat.find_spec hex).2
  cases hm_cases : Nat.find hex with
  | zero =>
    rw [hm_cases, coupledOpinion_zero] at hm_eq
    linarith [(hoff.mem_Ioo i).2]
  | succ k =>
    rw [hm_cases] at hm_le hm_eq
    have hk_lt : k < kStar := Nat.lt_of_succ_le hm_le
    have hk_lt1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i < 1 := by
      by_contra hk1
      exact Nat.find_min hex (hm_cases ▸ Nat.lt_succ_self k)
        ⟨hk_lt.le, le_antisymm (hIcc k).2 (not_lt.mp hk1)⟩
    have hk_gt_neg1 : -1 < coupledOpinion G β γ emin emax pbar θ₀ p₀ k i := by
      by_contra hle
      have hkeq : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i = -1 :=
        le_antisymm (not_lt.mp hle) (hIcc k).1
      rw [coupledOpinion_succ, opinionStep_of_eq_neg_one G β _ _ hkeq] at hm_eq
      norm_num at hm_eq
    have hk_zero : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i = 0 := by
      by_contra hkne
      have hf_Icc : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i ∈
          Set.Icc (-1 : ℝ) 1 := by
        rw [coupledEffectiveField_eq]
        exact effectiveField_mem_Icc G hβ0 hβlt1.le i
          (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k j)
          (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ k)
      have hsucc_Ioo := cubicOpinionMap_mem_Ioo_of_ne_zero hf_Icc ⟨hk_gt_neg1, hk_lt1⟩ hkne
      rw [← coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k (hdeg i)]
        at hsucc_Ioo
      linarith [hsucc_Ioo.2]
    have hf_k : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i = 1 := by
      have hstep := coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k (hdeg i)
      rw [hm_eq, hk_zero, cubicOpinionMap_zero_right] at hstep
      exact hstep.symm
    rw [coupledEffectiveField_eq_of_isFullySynchronized G hdeg β γ emin emax pbar hfs p₀ k i]
      at hf_k
    have hq_k : coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1 := by
      rcases isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k i with hq1 | hqneg
      · exact hq1
      · rcases isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ k with hqp1 | hqpneg
        · rw [hqneg, hqp1] at hf_k; linarith
        · rw [hqneg, hqpneg] at hf_k; linarith
    have hqp_k : coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := by
      rcases isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ k with hqp1 | hqpneg
      · exact hqp1
      · rw [hq_k, hqpneg] at hf_k; linarith
    have hθ_ge_k : ∀ n : ℕ, ∀ j : V,
        coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + (n + 1)) j = 1 := by
      intro n
      induction n with
      | zero =>
        intro j
        rw [isFullySynchronized_coupledOpinion G hdeg β γ emin emax pbar hfs p₀
          (k + 1) j i, hm_eq]
      | succ r ihr =>
        intro j
        have hst : k + (r + 1 + 1) = (k + (r + 1)) + 1 := by omega
        rw [hst, coupledOpinion_succ, opinionStep_of_eq_one G β _ _ (ihr j)]
    have hq_ge_k : ∀ n : ℕ, ∀ j : V,
        coupledAction G β γ emin emax pbar θ₀ p₀ (k + n) j = 1 := by
      intro n j
      cases n with
      | zero =>
        rw [Nat.add_zero, isSynchronizedAction_coupledAction G hdeg β γ emin emax pbar hfs p₀ k j i,
          hq_k]
      | succ n =>
        have hst : k + (n + 1) = (k + n) + 1 := by omega
        have hθ1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ ((k + n) + 1) j = 1 := by
          rw [← hst]; exact hθ_ge_k n j
        rw [hst, coupledAction_succ, hθ1, opinionActionStep_of_pos _ zero_lt_one]
    have hp_k : coupledPollution G β γ emin emax pbar θ₀ p₀ k ≤ pbar :=
      coupledEnvAction_eq_one_imp_le hqp_k
    have hp_k_lt : coupledPollution G β γ emin emax pbar θ₀ p₀ k <
        coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) := by
      by_contra hle
      have hp_step0 : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) ≤
          coupledPollution G β γ emin emax pbar θ₀ p₀ k := not_lt.mp hle
      have h_mono_down : ∀ n : ℕ,
          coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + n) ≤
            coupledPollution G β γ emin emax pbar θ₀ p₀ (k + n) ∧
          coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + n) ≤ pbar ∧
          coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1 + n) = 1 := by
        intro n
        induction n with
        | zero =>
          have hp_le1 : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) ≤ pbar :=
            hp_step0.trans hp_k
          have hqp1 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1) = 1 := by
            rcases lt_or_eq_of_le hp_le1 with hlt | heq
            · exact coupledEnvAction_eq_one_of_lt hlt
            · rw [coupledEnvAction_succ, heq, envActionStep_self, hqp_k]
          exact ⟨by simpa using hp_step0, by simpa using hp_le1, by simpa using hqp1⟩
        | succ n ihn =>
          have h1 : k + 1 + (n + 1) = (k + 1 + n) + 1 := by omega
          have h0 : k + (n + 1) = k + 1 + n := by omega
          have h0' : k + 1 + n = (k + n) + 1 := by omega
          have hq_step1 : ∀ j : V,
              coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1 + n) j = 1 := fun j ↦ by
            rw [← h0]; exact hq_ge_k (n + 1) j
          have hp_s1 : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + (n + 1)) =
              γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + n) +
                (Fintype.card V : ℝ) * emax := by
            rw [h1, coupledPollution_succ, pollutionStep_const_one γ emin emax hq_step1]
          have hp_s0 : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + n) =
              γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (k + n) +
                (Fintype.card V : ℝ) * emax := by
            rw [h0', coupledPollution_succ, pollutionStep_const_one γ emin emax (hq_ge_k n)]
          have hp_dec : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + (n + 1)) ≤
              coupledPollution G β γ emin emax pbar θ₀ p₀ (k + (n + 1)) := by
            rw [h0, hp_s1, hp_s0]
            nlinarith [ihn.1]
          have hp_le : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1 + (n + 1)) ≤ pbar :=
            hp_dec.trans (h0 ▸ ihn.2.1)
          have hqp_s : coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1 + (n + 1)) = 1 := by
            rcases lt_or_eq_of_le hp_le with hlt | heq
            · exact coupledEnvAction_eq_one_of_lt hlt
            · rw [h1, coupledEnvAction_succ, ← h1, heq, envActionStep_self]
              exact ihn.2.2
          exact ⟨hp_dec, hp_le, hqp_s⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
      have hqp_kStar : coupledEnvAction G β γ emin emax pbar θ₀ p₀ kStar = 1 := by
        rw [hd]; exact (h_mono_down d).2.2
      linarith [(h kStar le_rfl).2]
    have hex_ne : ∃ d ≤ k, coupledOpinion G β γ emin emax pbar θ₀ p₀ (k - d) i ≠ 0 :=
      ⟨k, le_rfl, by rw [Nat.sub_self, coupledOpinion_zero]; exact hoff.opinion_ne_zero i⟩
    let d := Nat.find hex_ne
    have hd_le : d ≤ k := (Nat.find_spec hex_ne).1
    have hd_ne : coupledOpinion G β γ emin emax pbar θ₀ p₀ (k - d) i ≠ 0 :=
      (Nat.find_spec hex_ne).2
    have hd_pos : 0 < d := by
      by_contra hd0
      have hdz : d = 0 := Nat.eq_zero_of_not_pos hd0
      rw [hdz, Nat.sub_zero] at hd_ne
      exact hd_ne hk_zero
    let u := k - d
    have hu_lt : u < k := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) hd_pos
    have h_zero_between : ∀ w : ℕ, u < w → w ≤ k →
        coupledOpinion G β γ emin emax pbar θ₀ p₀ w i = 0 := by
      intro w huw hwk
      by_contra hwne
      exact Nat.find_min hex_ne (by omega : k - w < d)
        ⟨Nat.sub_le k w, by rwa [Nat.sub_sub_self hwk]⟩
    have hq_between : ∀ w : ℕ, u ≤ w → w ≤ k →
        coupledAction G β γ emin emax pbar θ₀ p₀ w i = 1 := by
      intro w huw hwk
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hwk
      induction r generalizing w with
      | zero =>
        have hwk_eq : w = k := by omega
        rwa [hwk_eq]
      | succ r ihr =>
        have hw1_le : w + 1 ≤ k := by omega
        have hq_w1 : coupledAction G β γ emin emax pbar θ₀ p₀ (w + 1) i = 1 :=
          ihr (w + 1) (by omega) hw1_le (by omega)
        have hθ_w1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ (w + 1) i = 0 :=
          h_zero_between (w + 1) (by omega) hw1_le
        rw [coupledAction_succ, hθ_w1, opinionActionStep_zero] at hq_w1
        exact hq_w1
    have hp_between : ∀ w : ℕ, u ≤ w → w ≤ k →
        coupledPollution G β γ emin emax pbar θ₀ p₀ w <
          coupledPollution G β γ emin emax pbar θ₀ p₀ (w + 1) := by
      intro w huw hwk
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hwk
      induction r generalizing w with
      | zero =>
        have hwk_eq : w = k := by omega
        rwa [hwk_eq]
      | succ r ihr =>
        have hw1_le : w + 1 ≤ k := by omega
        have hp_w1 : coupledPollution G β γ emin emax pbar θ₀ p₀ (w + 1) <
            coupledPollution G β γ emin emax pbar θ₀ p₀ (w + 1 + 1) :=
          ihr (w + 1) (by omega) hw1_le (by omega)
        have hq_w : ∀ j : V, coupledAction G β γ emin emax pbar θ₀ p₀ w j = 1 := fun j ↦ by
          rw [isSynchronizedAction_coupledAction G hdeg β γ emin emax pbar hfs p₀ w j i,
            hq_between w huw hwk]
        have hq_w1 : ∀ j : V, coupledAction G β γ emin emax pbar θ₀ p₀ (w + 1) j = 1 := fun j ↦ by
          rw [isSynchronizedAction_coupledAction G hdeg β γ emin emax pbar hfs p₀ (w + 1) j i,
            hq_between (w + 1) (by omega) hw1_le]
        have hp_s0 : coupledPollution G β γ emin emax pbar θ₀ p₀ (w + 1) =
            γ * coupledPollution G β γ emin emax pbar θ₀ p₀ w +
              (Fintype.card V : ℝ) * emax := by
          rw [coupledPollution_succ, pollutionStep_const_one γ emin emax hq_w]
        have hp_s1 : coupledPollution G β γ emin emax pbar θ₀ p₀ (w + 1 + 1) =
            γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (w + 1) +
              (Fintype.card V : ℝ) * emax := by
          rw [coupledPollution_succ, pollutionStep_const_one γ emin emax hq_w1]
        rw [hp_s0, hp_s1] at hp_w1
        nlinarith
    have hp_u_lt_pbar : coupledPollution G β γ emin emax pbar θ₀ p₀ u < pbar := by
      have hstep1 : coupledPollution G β γ emin emax pbar θ₀ p₀ u <
          coupledPollution G β γ emin emax pbar θ₀ p₀ (u + 1) :=
        hp_between u le_rfl hu_lt.le
      have hmono_uk : ∀ w : ℕ, u ≤ w → w ≤ k →
          coupledPollution G β γ emin emax pbar θ₀ p₀ w ≤
            coupledPollution G β γ emin emax pbar θ₀ p₀ k := by
        intro w huw hwk
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hwk
        induction r generalizing w with
        | zero =>
          have hwk_eq : w = k := by omega
          rw [hwk_eq]
        | succ r ihr =>
          have hw1_le : w + 1 ≤ k := by omega
          exact (hp_between w huw hwk).le.trans (ihr (w + 1) (by omega) hw1_le (by omega))
      exact (hstep1.trans_le (hmono_uk (u + 1) (Nat.le_succ u) (Nat.succ_le_of_lt hu_lt))).trans_le
        hp_k
    have hqp_u : coupledEnvAction G β γ emin emax pbar θ₀ p₀ u = 1 :=
      coupledEnvAction_eq_one_of_lt hp_u_lt_pbar
    have hq_u : coupledAction G β γ emin emax pbar θ₀ p₀ u i = 1 :=
      hq_between u le_rfl hu_lt.le
    have hθ_u_pos : 0 < coupledOpinion G β γ emin emax pbar θ₀ p₀ u i :=
      lt_of_le_of_ne (coupledAction_eq_one_imp_nonneg hq_u) hd_ne.symm
    have hθ_u_lt1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ u i < 1 := by
      by_contra hu1
      exact Nat.find_min hex (hm_cases ▸ Nat.lt_trans hu_lt (Nat.lt_succ_self k))
        ⟨(hu_lt.trans hm_le).le, le_antisymm (hIcc u).2 (not_lt.mp hu1)⟩
    have hθ_u1_eq : coupledOpinion G β γ emin emax pbar θ₀ p₀ (u + 1) i = 0 :=
      h_zero_between (u + 1) (Nat.lt_succ_self u) (Nat.succ_le_of_lt hu_lt)
    have hf_u : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ u i = 1 := by
      rw [coupledEffectiveField_eq_of_isFullySynchronized G hdeg β γ emin emax pbar hfs p₀ u i,
        hq_u, hqp_u]
      ring
    have hstep_u := coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ u (hdeg i)
    rw [hθ_u1_eq, hf_u, cubicOpinionMap_def] at hstep_u
    nlinarith [sq_nonneg (coupledOpinion G β γ emin emax pbar θ₀ p₀ u i)]

/-- Proposition 5 (first mixed pair): for `1 / 2 < β < 1`, `(q_i(k), q_p(k))` cannot stay equal
to `(1, -1)` for all `k ≥ kStar` along an off-border fully synchronized trajectory. -/
theorem not_eventually_action_pair_one_neg_one (G : Digraph V)
    (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hγ0 : 0 < γ)
    (hβ0 : 0 ≤ β) (hβgt : 1 / 2 < β) (hβlt1 : β < 1) (i : V) (kStar : ℕ) :
    ¬ ∀ k ≥ kStar, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1 ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1 := by
  intro h
  set θ := coupledOpinion G β γ emin emax pbar θ₀ p₀
  have hlt1_init : θ kStar i < 1 :=
    coupledOpinion_lt_one_of_eventually_one_neg_one G hoff hfs hdeg hγ0 hβ0 hβgt hβlt1 h
  have hIcc : ∀ m : ℕ, θ m i ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦
    coupledOpinion_mem_Icc G hβ0 hβlt1.le γ emin emax pbar p₀ (hdeg i) (hoff.mem_Icc i) m
  have hf_ge : ∀ k ≥ kStar,
      coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i = 1 - 2 * β := by
    intro k hk
    rw [coupledEffectiveField_eq_of_isFullySynchronized G hdeg β γ emin emax pbar hfs p₀ k i,
      (h k hk).1, (h k hk).2]
    ring
  have h_bounds : ∀ n : ℕ, 0 ≤ θ (kStar + n) i ∧ θ (kStar + n) i < 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨coupledAction_eq_one_imp_nonneg (h kStar le_rfl).1, by simpa using hlt1_init⟩
    | succ n ihn =>
      have hk_ge : kStar + n ≥ kStar := Nat.le_add_right kStar n
      have hk1_ge : kStar + (n + 1) ≥ kStar := Nat.le_add_right kStar (n + 1)
      refine ⟨coupledAction_eq_one_imp_nonneg (h (kStar + (n + 1)) hk1_ge).1, ?_⟩
      by_cases hzero : θ (kStar + n) i = 0
      · have hstep := coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀
          (kStar + n) (hdeg i)
        change coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n) i = 0 at hzero
        change coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n + 1) i < 1
        rw [hstep, hf_ge _ hk_ge, hzero, cubicOpinionMap_zero_right]
        linarith
      · have hIoo : θ (kStar + n) i ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ihn.1], ihn.2⟩
        have hf_Icc : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (kStar + n) i ∈
            Set.Icc (-1 : ℝ) 1 := by
          rw [hf_ge _ hk_ge]
          exact ⟨by linarith, by linarith⟩
        have hstep := coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀
          (kStar + n) (hdeg i)
        change coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n + 1) i < 1
        rw [hstep]
        exact (cubicOpinionMap_mem_Ioo_of_ne_zero hf_Icc hIoo hzero).2
  have h_le_init : ∀ n : ℕ, θ (kStar + n) i ≤ θ kStar i := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hk_ge : kStar + n ≥ kStar := Nat.le_add_right kStar n
      have hstep := coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀
        (kStar + n) (hdeg i)
      have hdiff : θ (kStar + (n + 1)) i - θ (kStar + n) i ≤ 0 := by
        change coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n + 1) i -
          coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n) i ≤ 0
        rw [hstep, hf_ge _ hk_ge, cubicOpinionMap_sub_self]
        change (1 - (θ (kStar + n) i) ^ 2) * (1 - 2 * β - θ (kStar + n) i) ≤ 0
        have h0 : 0 ≤ θ (kStar + n) i := (h_bounds n).1
        have h1 : θ (kStar + n) i ≤ 1 := (h_bounds n).2.le
        have hsq : 0 ≤ 1 - (θ (kStar + n) i) ^ 2 := by nlinarith
        have hneg : 1 - 2 * β - θ (kStar + n) i ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hsq hneg
      linarith
  let δ : ℝ := (1 - (θ kStar i) ^ 2) * (2 * β - 1)
  have hθ0_nonneg : 0 ≤ θ kStar i := (h_bounds 0).1
  have hδ_pos : 0 < δ := by
    have hsq_pos : 0 < 1 - (θ kStar i) ^ 2 := by nlinarith [hlt1_init, hθ0_nonneg]
    exact mul_pos hsq_pos (by linarith)
  have h_step_le : ∀ n : ℕ,
      θ (kStar + (n + 1)) i - θ (kStar + n) i ≤ -δ := by
    intro n
    have hk_ge : kStar + n ≥ kStar := Nat.le_add_right kStar n
    have hstep := coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀
      (kStar + n) (hdeg i)
    change coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n + 1) i -
      coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n) i ≤ -δ
    rw [hstep, hf_ge _ hk_ge, cubicOpinionMap_sub_self]
    change (1 - (θ (kStar + n) i) ^ 2) * (1 - 2 * β - θ (kStar + n) i) ≤
      -((1 - (θ kStar i) ^ 2) * (2 * β - 1))
    have h0 : 0 ≤ θ (kStar + n) i := (h_bounds n).1
    have hle_init : θ (kStar + n) i ≤ θ kStar i := h_le_init n
    have hsq_ge : 1 - (θ kStar i) ^ 2 ≤ 1 - (θ (kStar + n) i) ^ 2 := by nlinarith
    have hsq_pos : 0 ≤ 1 - (θ kStar i) ^ 2 := by nlinarith [hlt1_init, hθ0_nonneg]
    have hdrift : 2 * β - 1 ≤ θ (kStar + n) i + (2 * β - 1) := by linarith
    have hmul : (1 - (θ kStar i) ^ 2) * (2 * β - 1) ≤
        (1 - (θ (kStar + n) i) ^ 2) * (θ (kStar + n) i + (2 * β - 1)) :=
      mul_le_mul hsq_ge hdrift (by linarith) (by nlinarith)
    linarith
  have h_iter : ∀ n : ℕ, θ (kStar + n) i ≤ 1 - (n : ℝ) * δ := by
    intro n
    induction n with
    | zero => simp [(hIcc kStar).2]
    | succ n ihn =>
      have hs := h_step_le n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_mul : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
  have hθ_neg : θ (kStar + n) i < 0 := by linarith [h_iter n]
  have hq_neg : coupledAction G β γ emin emax pbar θ₀ p₀ (kStar + n) i = -1 :=
    coupledAction_eq_neg_one_of_neg hθ_neg
  have hq_pos : coupledAction G β γ emin emax pbar θ₀ p₀ (kStar + n) i = 1 :=
    (h (kStar + n) (Nat.le_add_right kStar n)).1
  linarith

/-- Proposition 5 (second mixed pair): for `1 / 2 < β < 1`, `(q_i(k), q_p(k))` cannot stay equal
to `(-1, 1)` for all `k ≥ kStar` along an off-border fully synchronized trajectory. -/
theorem not_eventually_action_pair_neg_one_one (G : Digraph V)
    (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hγ0 : 0 < γ)
    (hβ0 : 0 ≤ β) (hβgt : 1 / 2 < β) (hβlt1 : β < 1) (i : V) (kStar : ℕ) :
    ¬ ∀ k ≥ kStar, coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1 ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := by
  intro h
  refine not_eventually_action_pair_one_neg_one G β γ (-emax) (-emin) (-pbar)
    (isOffBorderInitial_neg_iff.mpr hoff) (isFullySynchronized_neg_iff.mpr hfs)
    hdeg hγ0 hβ0 hβgt hβlt1 i kStar fun k hk ↦ ?_
  have hsym := coupledState_neg_eq G β γ emin emax pbar hoff k
  rw [hsym.2.1 i, hsym.2.2.2, (h k hk).1, (h k hk).2]
  exact ⟨by norm_num, rfl⟩

/-- Counterexample showing that at the boundary `β = 1` (allowed by `0 ≤ β ≤ 1`), an off-border
fully synchronized trajectory on a complete 2-vertex digraph can pass through `θ = 0` at `k = 1`
to `θ = 1` at `k = 2` and subsequently remain at `(q_i(k), q_p(k)) = (1, -1)` for all
`k ≥ 4`. -/
theorem not_eventually_action_pair_one_neg_one_beta_one_counterexample :
    ∃ (G : Digraph (Fin 2)) (θ₀ : Fin 2 → ℝ),
      G.IsLoopless ∧ G.IsSymmetric ∧ (∀ i : Fin 2, 0 < G.inDegree i) ∧
      IsOffBorderInitial (3 : ℝ) θ₀ 2 ∧ IsFullySynchronized θ₀ ∧
      ∀ k ≥ 4, ∀ i : Fin 2,
        coupledAction G 1 (1 / 2) 0 1 3 θ₀ 2 k i = 1 ∧
        coupledEnvAction G 1 (1 / 2) 0 1 3 θ₀ 2 k = -1 := by
  classical
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  have hdec : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  have hl : G.IsLoopless := fun _ h ↦ h rfl
  have hs : G.IsSymmetric := fun _ _ h ↦ h.symm
  have hd : ∀ i : Fin 2, G.inDegree i = 1 := fun i ↦ by
    rw [← card_inNeighborFinset, Finset.card_eq_one]
    fin_cases i
    · refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inNeighborFinset.mpr (by simp [G]),
        fun u hu ↦ by rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
    · refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inNeighborFinset.mpr (by simp [G]),
        fun u hu ↦ by rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
  have hdeg : ∀ i : Fin 2, 0 < G.inDegree i := fun i ↦ by rw [hd i]; omega
  have hcont : Continuous (fun x : ℝ ↦ cubicOpinionMap 1 x) := by
    rw [show (fun x : ℝ ↦ cubicOpinionMap 1 x) = fun x ↦ x + (1 - x ^ 2) * (1 - x) from
      funext fun x ↦ cubicOpinionMap_def 1 x]; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (cubicOpinionMap 1 (-1)) (cubicOpinionMap 1 0) := by
    rw [cubicOpinionMap_neg_one_right, cubicOpinionMap_zero_right]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨xStar, hx_mem, hx_root⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    hcont.continuousOn hmem
  dsimp only at hx_root
  have hx_lt0 : xStar < 0 := lt_of_le_of_ne hx_mem.2 (by
    rintro rfl; rw [cubicOpinionMap_zero_right] at hx_root; norm_num at hx_root)
  have hx_gt_neg1 : -1 < xStar := lt_of_le_of_ne hx_mem.1 (by
    rintro h; rw [← h, cubicOpinionMap_neg_one_right] at hx_root; norm_num at hx_root)
  let θ₀ : Fin 2 → ℝ := fun _ ↦ xStar
  have hoff : IsOffBorderInitial (3 : ℝ) θ₀ 2 :=
    ⟨fun _ ↦ ⟨⟨hx_gt_neg1, by linarith⟩, hx_lt0.ne⟩, by norm_num⟩
  have hfs : IsFullySynchronized θ₀ := isFullySynchronized_const xStar
  have hsync := fun k ↦ coupledState_eq_sync_of_isFullySynchronized G hdeg 1 (1 / 2) 0 1 3 xStar 2 k
  have hq0 : syncAction 2 1 (1 / 2) 0 1 3 xStar 2 0 = -1 := by
    rw [syncAction_zero]; exact initOpinionAction_of_neg hx_lt0
  have hqp0 : syncEnvAction 2 1 (1 / 2) 0 1 3 xStar 2 0 = 1 := by
    rw [syncEnvAction_zero]; exact initEnvAction_of_lt (by norm_num)
  have hθ1 : syncOpinion 2 1 (1 / 2) 0 1 3 xStar 2 1 = 0 := by
    rw [syncOpinion_succ, hq0, hqp0]; simpa [cubicOpinionMap_def] using hx_root
  have hq1 : syncAction 2 1 (1 / 2) 0 1 3 xStar 2 1 = -1 := by
    rw [syncAction_succ, hθ1, opinionActionStep_zero, hq0]
  have hp1 : syncPollution 2 1 (1 / 2) 0 1 3 xStar 2 1 = 1 := by
    rw [syncPollution_succ, syncPollution_zero, hq0, agentEmission_neg_one]; norm_num
  have hqp1 : syncEnvAction 2 1 (1 / 2) 0 1 3 xStar 2 1 = 1 := by
    rw [syncEnvAction_succ, hp1]; exact envActionStep_of_lt _ _ (by norm_num)
  have hθ2 : syncOpinion 2 1 (1 / 2) 0 1 3 xStar 2 2 = 1 := by
    rw [syncOpinion_succ, hθ1, hq1, hqp1]; simp [cubicOpinionMap_def]
  have hq2 : syncAction 2 1 (1 / 2) 0 1 3 xStar 2 2 = 1 := by
    rw [syncAction_succ, hθ2]; exact opinionActionStep_of_pos _ zero_lt_one
  have hp2 : syncPollution 2 1 (1 / 2) 0 1 3 xStar 2 2 = 1 / 2 := by
    rw [syncPollution_succ, hp1, hq1, agentEmission_neg_one]; norm_num
  have hθ3 : syncOpinion 2 1 (1 / 2) 0 1 3 xStar 2 3 = 1 := by
    rw [syncOpinion_succ, hθ2, cubicOpinionMap_one_right]
  have hq3 : syncAction 2 1 (1 / 2) 0 1 3 xStar 2 3 = 1 := by
    rw [syncAction_succ, hθ3]; exact opinionActionStep_of_pos _ zero_lt_one
  have hp3 : syncPollution 2 1 (1 / 2) 0 1 3 xStar 2 3 = 9 / 4 := by
    rw [syncPollution_succ, hp2, hq2, agentEmission_one]; norm_num
  have hθ4 : syncOpinion 2 1 (1 / 2) 0 1 3 xStar 2 4 = 1 := by
    rw [syncOpinion_succ, hθ3, cubicOpinionMap_one_right]
  have hq4 : syncAction 2 1 (1 / 2) 0 1 3 xStar 2 4 = 1 := by
    rw [syncAction_succ, hθ4]; exact opinionActionStep_of_pos _ zero_lt_one
  have hp4 : syncPollution 2 1 (1 / 2) 0 1 3 xStar 2 4 = 25 / 8 := by
    rw [syncPollution_succ, hp3, hq3, agentEmission_one]; norm_num
  have htail : ∀ n : ℕ,
      syncOpinion 2 1 (1 / 2) 0 1 3 xStar 2 (4 + n) = 1 ∧
      syncAction 2 1 (1 / 2) 0 1 3 xStar 2 (4 + n) = 1 ∧
      (3 : ℝ) < syncPollution 2 1 (1 / 2) 0 1 3 xStar 2 (4 + n) ∧
      syncEnvAction 2 1 (1 / 2) 0 1 3 xStar 2 (4 + n) = -1 := by
    intro n; induction n with
    | zero =>
      refine ⟨hθ4, hq4, by rw [hp4]; norm_num, ?_⟩
      rw [syncEnvAction_succ, hp4]; exact envActionStep_of_gt _ _ (by norm_num)
    | succ n ih =>
      obtain ⟨ihθ, ihq, ihp, _⟩ := ih
      have hst : 4 + (n + 1) = (4 + n) + 1 := by omega
      have hθs : syncOpinion 2 1 (1 / 2) 0 1 3 xStar 2 (4 + (n + 1)) = 1 := by
        rw [hst, syncOpinion_succ, ihθ, cubicOpinionMap_one_right]
      have hqs : syncAction 2 1 (1 / 2) 0 1 3 xStar 2 (4 + (n + 1)) = 1 := by
        rw [hst, syncAction_succ, ← hst, hθs]; exact opinionActionStep_of_pos _ zero_lt_one
      have hps : (3 : ℝ) < syncPollution 2 1 (1 / 2) 0 1 3 xStar 2 (4 + (n + 1)) := by
        rw [hst, syncPollution_succ, ihq, agentEmission_one]; norm_num; linarith
      refine ⟨hθs, hqs, hps, ?_⟩
      rw [hst, syncEnvAction_succ, ← hst]; exact envActionStep_of_gt _ _ hps
  refine ⟨G, θ₀, hl, hs, hdeg, hoff, hfs, fun k hk i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hs4 := hsync (4 + n); have ht := htail n
  exact ⟨(hs4.2.1 i).trans ht.2.1, hs4.2.2.2.trans ht.2.2.2⟩

end MixedActionNonEquilibrium

section PureActionEquilibria

/-- Maximum equilibrium pollution level `p_max = N * emax / (1 - γ)` attained when all `N`
agents play action `1`. -/
@[expose] noncomputable def pMax (N : ℕ) (emax γ : ℝ) : ℝ :=
  (N : ℝ) * emax / (1 - γ)

/-- Definitional unfolding of `Dynamics.pMax`. -/
lemma pMax_def (N : ℕ) (emax γ : ℝ) :
    pMax N emax γ = (N : ℝ) * emax / (1 - γ) := rfl

/-- Minimum equilibrium pollution level `p_min = N * emin / (1 - γ)` attained when all `N`
agents play action `-1`. -/
@[expose] noncomputable def pMin (N : ℕ) (emin γ : ℝ) : ℝ :=
  (N : ℝ) * emin / (1 - γ)

/-- Definitional unfolding of `Dynamics.pMin`. -/
lemma pMin_def (N : ℕ) (emin γ : ℝ) :
    pMin N emin γ = (N : ℝ) * emin / (1 - γ) := rfl

private lemma pMin_neg_eq_neg_pMax (N : ℕ) (emax γ : ℝ) :
    pMin N (-emax) γ = -pMax N emax γ := by
  rw [pMin_def, pMax_def]
  ring

private lemma pMax_neg_eq_neg_pMin (N : ℕ) (emin γ : ℝ) :
    pMax N (-emin) γ = -pMin N emin γ := by
  rw [pMax_def, pMin_def]
  ring

private lemma affine_iter_sub_eq {u : ℕ → ℝ} {γ C : ℝ} (hγ : γ ≠ 1)
    (hstep : ∀ n : ℕ, u (n + 1) = γ * u n + C) (n : ℕ) :
    u n - C / (1 - γ) = γ ^ n * (u 0 - C / (1 - γ)) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep n, pow_succ', mul_assoc, ← ih]
    field_simp [h1γ]
    ring

private lemma tendsto_affine_iter {u : ℕ → ℝ} {γ C : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hstep : ∀ n : ℕ, u (n + 1) = γ * u n + C) :
    Tendsto u atTop (nhds (C / (1 - γ))) := by
  have hgeom : Tendsto (fun n : ℕ ↦ γ ^ n * (u 0 - C / (1 - γ)) + C / (1 - γ))
      atTop (nhds (0 * (u 0 - C / (1 - γ)) + C / (1 - γ))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const _).add_const _
  rw [zero_mul, zero_add] at hgeom
  refine hgeom.congr fun n ↦ ?_
  linarith [affine_iter_sub_eq hγ1.ne hstep n]

variable {V : Type*} [Fintype V]

private lemma action_pair_one_one_forward_of_pMax_le (G : Digraph V)
    {β γ emin emax pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpMax : pMax (Fintype.card V) emax γ ≤ pbar) {kStar : ℕ}
    (hq_kStar : ∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ kStar i = 1)
    (hqp_kStar : coupledEnvAction G β γ emin emax pbar θ₀ p₀ kStar = 1) :
    ∀ k ≥ kStar, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := by
  have hNemax : (Fintype.card V : ℝ) * emax ≤ (1 - γ) * pbar := by
    have hmul := (div_le_iff₀ (sub_pos.mpr hγ1)).mp hpMax
    linarith [mul_comm pbar (1 - γ)]
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction n with
  | zero => exact ⟨by simpa using hq_kStar, by simpa using hqp_kStar⟩
  | succ n ih =>
    obtain ⟨ihq, ihqp⟩ := ih
    have hidx : kStar + (n + 1) = (kStar + n) + 1 := by omega
    have hq_succ : ∀ i : V,
        coupledAction G β γ emin emax pbar θ₀ p₀ (kStar + (n + 1)) i = 1 := by
      intro i
      have hθ_nonneg : 0 ≤ coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n) i :=
        coupledAction_eq_one_imp_nonneg (ihq i)
      have hθ_le1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + n) i ≤ 1 :=
        (coupledOpinion_mem_Icc G hβ0 hβ1 γ emin emax pbar p₀ (hdeg i) (hoff.mem_Icc i)
          (kStar + n)).2
      have hf1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (kStar + n) i = 1 := by
        rw [coupledEffectiveField_eq_of_isFullySynchronized G hdeg β γ emin emax pbar hfs p₀
          (kStar + n) i, ihq i, ihqp]
        ring
      have hθ_succ_ge : 0 ≤ coupledOpinion G β γ emin emax pbar θ₀ p₀ (kStar + (n + 1)) i := by
        rw [hidx, coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀
          (kStar + n) (hdeg i), hf1, cubicOpinionMap_def]
        nlinarith
      rcases lt_or_eq_of_le hθ_succ_ge with hpos | hzero
      · exact coupledAction_eq_one_of_pos hpos
      · rw [hidx, coupledAction_succ, ← hidx, ← hzero, opinionActionStep_zero, ihq i]
    have hp_le : coupledPollution G β γ emin emax pbar θ₀ p₀ (kStar + n) ≤ pbar :=
      coupledEnvAction_eq_one_imp_le ihqp
    have hp_succ_le : coupledPollution G β γ emin emax pbar θ₀ p₀ (kStar + (n + 1)) ≤ pbar := by
      rw [hidx, coupledPollution_succ, pollutionStep_const_one γ emin emax ihq]
      nlinarith
    have hqp_succ : coupledEnvAction G β γ emin emax pbar θ₀ p₀ (kStar + (n + 1)) = 1 := by
      rcases lt_or_eq_of_le hp_succ_le with hlt | heq
      · exact coupledEnvAction_eq_one_of_lt hlt
      · rw [hidx, coupledEnvAction_succ, ← hidx, heq, envActionStep_self, ihqp]
    exact ⟨hq_succ, hqp_succ⟩

/-- Proposition 6 (first equilibrium characterization): for `0 ≤ β ≤ 1`, `(1, 1)` is forward
invariant in the action space on off-border fully synchronized trajectories if and only if
`p_max ≤ pbar`. -/
theorem action_pair_one_one_invariant_iff_pMax_le (G : Digraph V)
    {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ (θ₀ : V → ℝ) (p₀ : ℝ) (kStar : ℕ),
      IsOffBorderInitial pbar θ₀ p₀ → IsFullySynchronized θ₀ →
      (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ kStar i = 1) →
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ kStar = 1 →
      ∀ k ≥ kStar, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
        coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1) ↔
      pMax (Fintype.card V) emax γ ≤ pbar := by
  refine ⟨fun hinv ↦ ?_, fun hpMax θ₀ p₀ kStar hoff hfs hq hqp ↦
    action_pair_one_one_forward_of_pMax_le G hoff hfs hdeg hγ0 hγ1 hβ0 hβ1 hpMax hq hqp⟩
  let θ₀ : V → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let p₀ : ℝ := min (pbar - 1) (pMax (Fintype.card V) emax γ - 1)
  have hoff : IsOffBorderInitial pbar θ₀ p₀ := by
    refine ⟨fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    have hp0_lt : p₀ < pbar := by
      linarith [min_le_left (pbar - 1) (pMax (Fintype.card V) emax γ - 1)]
    exact hp0_lt.ne
  have hfs : IsFullySynchronized θ₀ := isFullySynchronized_const (1 / 2)
  have hq0 : ∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ 0 i = 1 := fun _ ↦ by
    rw [coupledAction_zero]; exact initOpinionAction_of_pos (by norm_num)
  have hqp0 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ 0 = 1 := by
    rw [coupledEnvAction_zero]
    exact initEnvAction_of_lt
      (by linarith [min_le_left (pbar - 1) (pMax (Fintype.card V) emax γ - 1)])
  have hall := hinv θ₀ p₀ 0 hoff hfs hq0 hqp0
  have hp_le : ∀ k : ℕ, coupledPollution G β γ emin emax pbar θ₀ p₀ k ≤ pbar := fun k ↦
    coupledEnvAction_eq_one_imp_le (hall k (Nat.zero_le k)).2
  have hp_step : ∀ k : ℕ, coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) =
      γ * coupledPollution G β γ emin emax pbar θ₀ p₀ k + (Fintype.card V : ℝ) * emax := by
    intro k
    rw [coupledPollution_succ, pollutionStep_const_one γ emin emax (hall k (Nat.zero_le k)).1]
  have hp_lim : Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
      atTop (nhds (pMax (Fintype.card V) emax γ)) :=
    tendsto_affine_iter hγ0 hγ1 hp_step
  exact le_of_tendsto' hp_lim hp_le

/-- Proposition 6 (convergence to `(1_n, p_max)`): when `p_max ≤ pbar` and an off-border fully
synchronized initial state satisfies `θ₀ i > 0` and `p₀ < pbar`, actions stay at `(1, 1)`,
opinions converge to `1`, and pollution converges to `p_max`. -/
theorem tendsto_equilibrium_one_one_of_pMax_le (G : Digraph V)
    {β γ emin emax pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpMax : pMax (Fintype.card V) emax γ ≤ pbar)
    (hθ₀_pos : ∀ i : V, 0 < θ₀ i) (hp₀_lt : p₀ < pbar) :
    (∀ k : ℕ, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1) ∧
    (∀ i : V, Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
      atTop (nhds 1)) ∧
    Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
      atTop (nhds (pMax (Fintype.card V) emax γ)) := by
  have hq0 : ∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ 0 i = 1 := fun i ↦ by
    rw [coupledAction_zero]; exact initOpinionAction_of_pos (hθ₀_pos i)
  have hqp0 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ 0 = 1 := by
    rw [coupledEnvAction_zero]; exact initEnvAction_of_lt hp₀_lt
  have hall : ∀ k : ℕ, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := fun k ↦
    action_pair_one_one_forward_of_pMax_le G hoff hfs hdeg hγ0 hγ1 hβ0 hβ1 hpMax
      hq0 hqp0 k (Nat.zero_le k)
  refine ⟨hall, fun i ↦ ?_, ?_⟩
  · set u : ℕ → ℝ := fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i
    have hu_step : ∀ k : ℕ, u (k + 1) = u k + (1 - (u k) ^ 2) * (1 - u k) := by
      intro k
      have hf1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i = 1 := by
        rw [coupledEffectiveField_eq_of_isFullySynchronized G hdeg β γ emin emax pbar hfs p₀ k i,
          (hall k).1 i, (hall k).2]
        ring
      change coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i = _
      rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k (hdeg i),
        hf1, cubicOpinionMap_def]
    have hu_Ioo : ∀ k : ℕ, u k ∈ Set.Ioo (0 : ℝ) 1 := by
      intro k
      induction k with
      | zero => exact ⟨hθ₀_pos i, (hoff.mem_Ioo i).2⟩
      | succ k ih =>
        have hstep := hu_step k
        have hpos1 : 0 < 1 - u k := sub_pos.mpr ih.2
        have hpos2 : 0 < 1 - (u k) ^ 2 := by nlinarith [ih.1, ih.2]
        have hinc : 0 < (1 - (u k) ^ 2) * (1 - u k) := mul_pos hpos2 hpos1
        have hrem : 0 < (u k) ^ 2 * (1 - u k) := mul_pos (sq_pos_of_pos ih.1) hpos1
        have h1 : 1 - u (k + 1) = (u k) ^ 2 * (1 - u k) := by rw [hstep]; ring
        refine ⟨by linarith [ih.1, hstep, hinc], by linarith [h1, hrem]⟩
    have hu_mono : Monotone u := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      rw [hu_step k]
      have hpos1 : 0 < 1 - u k := sub_pos.mpr (hu_Ioo k).2
      have hpos2 : 0 < 1 - (u k) ^ 2 := by nlinarith [(hu_Ioo k).1, (hu_Ioo k).2]
      linarith [mul_pos hpos2 hpos1]
    have hu_bdd : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hu_Ioo k).2.le⟩
    have hlim := tendsto_atTop_ciSup hu_mono hu_bdd
    set L := ⨆ k, u k
    have hL_gt0 : 0 < L := lt_of_lt_of_le (hu_Ioo 0).1 (le_ciSup hu_bdd 0)
    have hlim_succ : Tendsto (fun k ↦ u (k + 1)) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hlim_rhs : Tendsto (fun k ↦ u k + (1 - (u k) ^ 2) * (1 - u k))
        atTop (nhds (L + (1 - L ^ 2) * (1 - L))) :=
      hlim.add ((tendsto_const_nhds.sub (hlim.pow 2)).mul (tendsto_const_nhds.sub hlim))
    have hlim_rhs' : Tendsto (fun k ↦ u (k + 1)) atTop (nhds (L + (1 - L ^ 2) * (1 - L))) :=
      hlim_rhs.congr fun k ↦ (hu_step k).symm
    have hfix : L + (1 - L ^ 2) * (1 - L) = L := tendsto_nhds_unique hlim_rhs' hlim_succ
    have hfac : (1 + L) * (1 - L) ^ 2 = 0 := by linarith
    have h1L : 1 - L = 0 := by
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · exact sq_eq_zero_iff.mp h0
    have hL1 : L = 1 := by linarith
    rwa [hL1] at hlim
  · refine tendsto_affine_iter hγ0 hγ1 fun k ↦ ?_
    rw [coupledPollution_succ, pollutionStep_const_one γ emin emax (hall k).1]

/-- Proposition 6 (second equilibrium characterization): for `0 ≤ β ≤ 1`, `(-1, -1)` is forward
invariant in the action space on off-border fully synchronized trajectories if and only if
`pbar ≤ p_min`. -/
theorem action_pair_neg_one_neg_one_invariant_iff_pMin_ge (G : Digraph V)
    {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ (θ₀ : V → ℝ) (p₀ : ℝ) (kStar : ℕ),
      IsOffBorderInitial pbar θ₀ p₀ → IsFullySynchronized θ₀ →
      (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ kStar i = -1) →
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ kStar = -1 →
      ∀ k ≥ kStar, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1) ∧
        coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1) ↔
      pbar ≤ pMin (Fintype.card V) emin γ := by
  have hiff := action_pair_one_one_invariant_iff_pMax_le G (β := β) (γ := γ)
    (emin := -emax) (emax := -emin) (pbar := -pbar) hγ0 hγ1 hdeg
    hβ0 hβ1
  rw [pMax_neg_eq_neg_pMin, neg_le_neg_iff] at hiff
  refine ⟨fun hinv ↦ hiff.mp fun θ₀ p₀ kStar hoff hfs hq hqp k hk ↦ ?_,
    fun hpMin θ₀ p₀ kStar hoff hfs hq hqp k hk ↦ ?_⟩
  · have hoff' : IsOffBorderInitial pbar (fun i ↦ -θ₀ i) (-p₀) := by
      simpa using isOffBorderInitial_neg_iff.mpr hoff
    have hfs' : IsFullySynchronized (fun i ↦ -θ₀ i) := isFullySynchronized_neg_iff.mpr hfs
    have hsym0 := coupledState_neg_eq G β γ (-emax) (-emin) (-pbar) hoff kStar
    have hsymk := coupledState_neg_eq G β γ (-emax) (-emin) (-pbar) hoff k
    have hq' : ∀ i : V, coupledAction G β γ emin emax pbar (fun j ↦ -θ₀ j) (-p₀) kStar i = -1 := by
      intro i; simpa [hq i] using hsym0.2.1 i
    have hqp' : coupledEnvAction G β γ emin emax pbar (fun j ↦ -θ₀ j) (-p₀) kStar = -1 := by
      simpa [hqp] using hsym0.2.2.2
    obtain ⟨hqk', hqpk'⟩ := hinv (fun j ↦ -θ₀ j) (-p₀) kStar hoff' hfs' hq' hqp' k hk
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h1 := hsymk.2.1 i
      simp only [neg_neg] at h1
      linarith [hqk' i]
    · have h2 := hsymk.2.2.2
      simp only [neg_neg] at h2
      linarith
  · have hsymk := coupledState_neg_eq G β γ emin emax pbar hoff k
    obtain ⟨hqk', hqpk'⟩ := hiff.mpr hpMin (fun j ↦ -θ₀ j) (-p₀) kStar
      (isOffBorderInitial_neg_iff.mpr hoff) (isFullySynchronized_neg_iff.mpr hfs)
      (fun i ↦ by rw [(coupledState_neg_eq G β γ emin emax pbar hoff kStar).2.1 i, hq i]; norm_num)
      (by rw [(coupledState_neg_eq G β γ emin emax pbar hoff kStar).2.2.2, hqp]; norm_num)
      k hk
    exact ⟨fun i ↦ by linarith [hsymk.2.1 i, hqk' i], by linarith [hsymk.2.2.2, hqpk']⟩

/-- Proposition 6 (convergence to `(-1_n, p_min)`): when `pbar ≤ p_min` and an off-border fully
synchronized initial state satisfies `θ₀ i < 0` and `pbar < p₀`, actions stay at `(-1, -1)`,
opinions converge to `-1`, and pollution converges to `p_min`. -/
theorem tendsto_equilibrium_neg_one_neg_one_of_pMin_ge (G : Digraph V)
    {β γ emin emax pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpMin : pbar ≤ pMin (Fintype.card V) emin γ)
    (hθ₀_neg : ∀ i : V, θ₀ i < 0) (hp₀_gt : pbar < p₀) :
    (∀ k : ℕ, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1) ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1) ∧
    (∀ i : V, Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
      atTop (nhds (-1))) ∧
    Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
      atTop (nhds (pMin (Fintype.card V) emin γ)) := by
  have hpMax' : pMax (Fintype.card V) (-emin) γ ≤ -pbar := by
    rw [pMax_neg_eq_neg_pMin]
    exact neg_le_neg hpMin
  obtain ⟨hall', hθ', hp'⟩ := tendsto_equilibrium_one_one_of_pMax_le G
    (isOffBorderInitial_neg_iff.mpr hoff) (isFullySynchronized_neg_iff.mpr hfs)
    hdeg hγ0 hγ1 hβ0 hβ1 hpMax'
    (fun i ↦ neg_pos.mpr (hθ₀_neg i)) (neg_lt_neg hp₀_gt)
  refine ⟨fun k ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hsym := coupledState_neg_eq G β γ emin emax pbar hoff k
    exact ⟨fun i ↦ by linarith [hsym.2.1 i, (hall' k).1 i], by linarith [hsym.2.2.2, (hall' k).2]⟩
  · have hneg := (hθ' i).neg
    rw [show -(1 : ℝ) = -1 from rfl] at hneg
    refine hneg.congr fun k ↦ ?_
    linarith [(coupledState_neg_eq G β γ emin emax pbar hoff k).1 i]
  · have hneg := hp'.neg
    rw [pMax_neg_eq_neg_pMin, neg_neg] at hneg
    refine hneg.congr fun k ↦ ?_
    linarith [(coupledState_neg_eq G β γ emin emax pbar hoff k).2.2.1]

end PureActionEquilibria

section OscillationsAndCompleteGraphWitness

variable {V : Type*} [Fintype V]

/-- Section 4 oscillatory regime: when `p_min < pbar < p_max` and `1 / 2 < β < 1`, no point in
the reduced action space `{-1, 1} × {-1, 1}` is an equilibrium, so `(q_i(k), q_p(k))` switches
infinitely many times along any off-border fully synchronized trajectory. -/
theorem infinitely_many_action_switches_of_pMin_lt_pbar_lt_pMax (G : Digraph V)
    {β γ emin emax pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (hoff : IsOffBorderInitial pbar θ₀ p₀) (hfs : IsFullySynchronized θ₀)
    (hdeg : ∀ i : V, 0 < G.inDegree i)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 ≤ β) (hβgt : 1 / 2 < β) (hβlt1 : β < 1)
    (hpMin : pMin (Fintype.card V) emin γ < pbar)
    (hpMax : pbar < pMax (Fintype.card V) emax γ) (i : V) (K : ℕ) :
    ∃ k ≥ K,
      (coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i,
        coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1)) ≠
      (coupledAction G β γ emin emax pbar θ₀ p₀ k i,
        coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) := by
  by_contra hno
  push Not at hno
  have hconst : ∀ n : ℕ,
      coupledAction G β γ emin emax pbar θ₀ p₀ (K + n) i =
        coupledAction G β γ emin emax pbar θ₀ p₀ K i ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ (K + n) =
        coupledEnvAction G β γ emin emax pbar θ₀ p₀ K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hst : K + (n + 1) = (K + n) + 1 := by omega
      have hpair := hno (K + n) (Nat.le_add_right K n)
      rw [hst]
      exact ⟨(congrArg Prod.fst hpair).trans ih.1, (congrArg Prod.snd hpair).trans ih.2⟩
  have hfor_all : ∀ k ≥ K,
      coupledAction G β γ emin emax pbar θ₀ p₀ k i =
        coupledAction G β γ emin emax pbar θ₀ p₀ K i ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k =
        coupledEnvAction G β γ emin emax pbar θ₀ p₀ K := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hconst n
  rcases isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ K i with hq1 | hqneg
  · rcases isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ K with hqp1 | hqpneg
    · have hp_le : ∀ n : ℕ, coupledPollution G β γ emin emax pbar θ₀ p₀ (K + n) ≤ pbar := fun n ↦
        coupledEnvAction_eq_one_imp_le ((hconst n).2.trans hqp1)
      have hp_step : ∀ n : ℕ,
          coupledPollution G β γ emin emax pbar θ₀ p₀ (K + (n + 1)) =
            γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (K + n) +
              (Fintype.card V : ℝ) * emax := by
        intro n
        have hq_all : ∀ j : V, coupledAction G β γ emin emax pbar θ₀ p₀ (K + n) j = 1 :=
          fun j ↦ by
            rw [isSynchronizedAction_coupledAction G hdeg β γ emin emax pbar hfs p₀ (K + n) j i,
              (hconst n).1, hq1]
        have hst : K + (n + 1) = (K + n) + 1 := by omega
        rw [hst, coupledPollution_succ, pollutionStep_const_one γ emin emax hq_all]
      have hp_lim : Tendsto (fun n : ℕ ↦ coupledPollution G β γ emin emax pbar θ₀ p₀ (K + n))
          atTop (nhds (pMax (Fintype.card V) emax γ)) :=
        tendsto_affine_iter hγ0 hγ1 hp_step
      have hle_pbar : pMax (Fintype.card V) emax γ ≤ pbar := le_of_tendsto' hp_lim hp_le
      linarith
    · refine not_eventually_action_pair_one_neg_one G β γ emin emax pbar hoff hfs hdeg
        hγ0 hβ0 hβgt hβlt1 i K ?_
      intro k hk
      exact ⟨(hfor_all k hk).1.trans hq1, (hfor_all k hk).2.trans hqpneg⟩
  · rcases isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ K with hqp1 | hqpneg
    · refine not_eventually_action_pair_neg_one_one G β γ emin emax pbar hoff hfs hdeg
        hγ0 hβ0 hβgt hβlt1 i K ?_
      intro k hk
      exact ⟨(hfor_all k hk).1.trans hqneg, (hfor_all k hk).2.trans hqp1⟩
    · have hp_ge : ∀ n : ℕ, pbar ≤ coupledPollution G β γ emin emax pbar θ₀ p₀ (K + n) := fun n ↦
        coupledEnvAction_eq_neg_one_imp_ge ((hconst n).2.trans hqpneg)
      have hp_step : ∀ n : ℕ,
          coupledPollution G β γ emin emax pbar θ₀ p₀ (K + (n + 1)) =
            γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (K + n) +
              (Fintype.card V : ℝ) * emin := by
        intro n
        have hq_all : ∀ j : V, coupledAction G β γ emin emax pbar θ₀ p₀ (K + n) j = -1 :=
          fun j ↦ by
            rw [isSynchronizedAction_coupledAction G hdeg β γ emin emax pbar hfs p₀ (K + n) j i,
              (hconst n).1, hqneg]
        have hst : K + (n + 1) = (K + n) + 1 := by omega
        rw [hst, coupledPollution_succ, pollutionStep_const_neg_one γ emin emax hq_all]
      have hp_lim : Tendsto (fun n : ℕ ↦ coupledPollution G β γ emin emax pbar θ₀ p₀ (K + n))
          atTop (nhds (pMin (Fintype.card V) emin γ)) :=
        tendsto_affine_iter hγ0 hγ1 hp_step
      have hge_pbar : pbar ≤ pMin (Fintype.card V) emin γ := ge_of_tendsto' hp_lim hp_ge
      linarith

/-- Complete loopless symmetric digraph on `20` vertices (`Fin 20`), used in the Section 5.2
fully synchronized numerical simulations. -/
@[expose] def completeDigraph20 : Digraph (Fin 20) where
  Adj u v := u ≠ v

/-- Definitional unfolding of `Dynamics.completeDigraph20`. -/
lemma completeDigraph20_def :
    completeDigraph20 = { Adj := fun u v : Fin 20 ↦ u ≠ v } := rfl

/-- Adjacency in `completeDigraph20` is inequality of vertices. -/
@[simp, grind =]
theorem completeDigraph20_adj {u v : Fin 20} :
    completeDigraph20.Adj u v ↔ u ≠ v := .rfl

/-- `completeDigraph20` is loopless. -/
theorem completeDigraph20_isLoopless : completeDigraph20.IsLoopless :=
  fun _ h ↦ h rfl

/-- `completeDigraph20` is symmetric. -/
theorem completeDigraph20_isSymmetric : completeDigraph20.IsSymmetric :=
  fun _ _ h ↦ h.symm

/-- Every vertex in `completeDigraph20` has positive in-degree. -/
theorem completeDigraph20_inDegree_pos (i : Fin 20) :
    0 < completeDigraph20.inDegree i := by
  rw [← inNeighborFinset_nonempty_iff]
  by_cases hi : i = 0
  · refine ⟨1, mem_inNeighborFinset.mpr ?_⟩
    rw [hi, completeDigraph20_adj]
    decide
  · refine ⟨0, mem_inNeighborFinset.mpr ?_⟩
    rw [completeDigraph20_adj]
    exact Ne.symm hi

/-- Section 5.2 concrete witness: on `completeDigraph20` with `θ₀ = 0.4 = 2 / 5`, `p₀ = 100`,
`pbar = 15`, `emin = 0`, `emax = 1`, `γ = 1 / 2`, and `β = 3 / 4 > 1 / 2`, all standing hypotheses
and `p_min = 0 < 15 < 40 = p_max` hold, so the coupled trajectory exhibits infinitely many
action-observation switches. -/
theorem exists_complete20_fs_oscillatory_witness :
    let θ₀ : Fin 20 → ℝ := fun _ ↦ (2 / 5 : ℝ)
    let p₀ : ℝ := 100
    let pbar : ℝ := 15
    let emin : ℝ := 0
    let emax : ℝ := 1
    let γ : ℝ := 1 / 2
    let β : ℝ := 3 / 4
    completeDigraph20.IsLoopless ∧
      completeDigraph20.IsSymmetric ∧
      (∀ i : Fin 20, 0 < completeDigraph20.inDegree i) ∧
      IsOffBorderInitial pbar θ₀ p₀ ∧
      IsFullySynchronized θ₀ ∧
      pMin (Fintype.card (Fin 20)) emin γ = 0 ∧
      pMax (Fintype.card (Fin 20)) emax γ = 40 ∧
      ∀ (i : Fin 20) (K : ℕ), ∃ k ≥ K,
        (coupledAction completeDigraph20 β γ emin emax pbar θ₀ p₀ (k + 1) i,
          coupledEnvAction completeDigraph20 β γ emin emax pbar θ₀ p₀ (k + 1)) ≠
        (coupledAction completeDigraph20 β γ emin emax pbar θ₀ p₀ k i,
          coupledEnvAction completeDigraph20 β γ emin emax pbar θ₀ p₀ k) := by
  dsimp only
  have hoff : IsOffBorderInitial (15 : ℝ) (fun _ : Fin 20 ↦ (2 / 5 : ℝ)) 100 :=
    ⟨fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  have hfs : IsFullySynchronized (fun _ : Fin 20 ↦ (2 / 5 : ℝ)) :=
    isFullySynchronized_const (2 / 5)
  have hpMin : pMin (Fintype.card (Fin 20)) 0 (1 / 2) = 0 := by
    rw [pMin_def, Fintype.card_fin]
    norm_num
  have hpMax : pMax (Fintype.card (Fin 20)) 1 (1 / 2) = 40 := by
    rw [pMax_def, Fintype.card_fin]
    norm_num
  refine ⟨completeDigraph20_isLoopless, completeDigraph20_isSymmetric,
    completeDigraph20_inDegree_pos, hoff, hfs, hpMin, hpMax, fun i K ↦ ?_⟩
  exact infinitely_many_action_switches_of_pMin_lt_pbar_lt_pMax completeDigraph20
    hoff hfs completeDigraph20_inDegree_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) i K

end OscillationsAndCompleteGraphWitness

end Dynamics

end Papers.arxiv_2403_09473
