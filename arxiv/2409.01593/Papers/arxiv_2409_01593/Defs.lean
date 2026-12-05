module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Definitions and Basic API

Core definitions and foundational properties for the high-dimensional heterogeneous
Deffuant-Weisbuch (DW) bounded-confidence opinion dynamics model and its deterministic
DW-control counterpart.

## Main declarations

* `Papers.arxiv_2409_01593.AgentPair`: unordered pairs $\{i, j\} \subseteq \{0, \dots, n-1\}$
  represented canonically by ordered pairs $(i, j)$ with $i < j$.
* `Papers.arxiv_2409_01593.OpinionState`: agent opinion configurations
  `Fin n → EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2409_01593.ValidConfidence`, `Papers.arxiv_2409_01593.ValidWeights`:
  positivity of confidence bounds $r_i > 0$ and open-interval constraint $\mu_i \in (0, 1)$.
* `Papers.arxiv_2409_01593.dwStep`, `Papers.arxiv_2409_01593.dwControlTraj`,
  `Papers.arxiv_2409_01593.dwTraj`: single-step DW update, deterministic DW-control trajectory,
  and random-pair DW trajectory.
* `Papers.arxiv_2409_01593.commEdges`, `Papers.arxiv_2409_01593.IsCompleteSubset`,
  `Papers.arxiv_2409_01593.HasEdgeBetween`, `Papers.arxiv_2409_01593.clusterDiam`,
  `Papers.arxiv_2409_01593.IsEpsCluster`, `Papers.arxiv_2409_01593.AsymptoticConsensus`:
  directed influence graph, complete subsets, cluster diameter, $\varepsilon$-clusters, and
  asymptotic consensus.
* `Papers.arxiv_2409_01593.switchCount`, `Papers.arxiv_2409_01593.convTime`:
  total topology switching count $\xi_{X(t)} \in [0, \infty]$ and $\varepsilon$-convergence time
  $\tau_{X(0)}(\varepsilon) \in \mathbb{N}\cup\{\infty\}$.
* `Papers.arxiv_2409_01593.SampleSpace`, `Papers.arxiv_2409_01593.uniformPairMeasure`,
  `Papers.arxiv_2409_01593.dwMeasure`: product probability space
  $(\Omega, \mathcal{F}, \mathbb{P})$ of i.i.d. uniformly chosen interaction pairs.

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Section II `\label{Mod_sec}` and
Section III.A `\label{pomr}`):
* Equations `(\ref{m1})`–`(\ref{m2})`: `dwStep`, `dwControlTraj`, `dwTraj`.
* Sample space $\Omega = \mathcal{A}^{\infty}$ and product probability $\mathbb{P}$:
  `AgentPair`, `SampleSpace`, `uniformPairMeasure`, `dwMeasure`, `dwMeasure_pi_cylinder`.
* Convergence time $\tau_{X(0)}(\varepsilon)$: `convTime`.
* Influence graph $\mathcal{E}_{X(t)}$, complete subset, edge between subsets, cluster diameter,
  $\varepsilon$-cluster, and switching count $\xi_{X(t)}$: `commEdges`, `IsCompleteSubset`,
  `HasEdgeBetween`, `clusterDiam`, `IsEpsCluster`, `AsymptoticConsensus`, `switchCount`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01593

/-! ### 1. Agent pairs and opinion state space -/

/-- Canonical representation of an unordered agent pair $\{i, j\} \subseteq \mathrm{Fin}\,n$
via ordered indices $i < j$. -/
abbrev AgentPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Construct the canonical `AgentPair n` from two distinct agents `i ≠ j`. -/
def unorderedPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) : AgentPair n :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

lemma unorderedPair_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    unorderedPair i j hij = if h : i < j then ⟨(i, j), h⟩
      else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩ := rfl

/-- Membership of an agent `k` in an unordered pair `e`. -/
def memPair {n : ℕ} (k : Fin n) (e : AgentPair n) : Prop :=
  k = e.1.1 ∨ k = e.1.2

lemma memPair_def {n : ℕ} (k : Fin n) (e : AgentPair n) :
    memPair k e = (k = e.1.1 ∨ k = e.1.2) := rfl

@[simp]
lemma memPair_iff {n : ℕ} (k : Fin n) (e : AgentPair n) :
    memPair k e ↔ k = e.1.1 ∨ k = e.1.2 := Iff.rfl

lemma unorderedPair_comm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    unorderedPair i j hij = unorderedPair j i hij.symm := by
  simp only [unorderedPair_def]
  split_ifs with h1 h2 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl i)
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) hij

lemma memPair_unorderedPair {n : ℕ} (k i j : Fin n) (hij : i ≠ j) :
    memPair k (unorderedPair i j hij) ↔ k = i ∨ k = j := by
  simp only [memPair_iff, unorderedPair_def]
  split_ifs <;> tauto

/-- Equivalence between `AgentPair n` and two-element subsets of `Fin n`. -/
def agentPairEquivPowersetCardTwo (n : ℕ) :
    AgentPair n ≃ { s : Finset (Fin n) // s.card = 2 } where
  toFun e := ⟨{e.1.1, e.1.2}, Finset.card_pair e.2.ne⟩
  invFun s :=
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    ⟨(s.1.min' hne, s.1.max' hne), by
      dsimp only
      refine lt_of_le_of_ne (Finset.min'_le s.1 _ (Finset.max'_mem s.1 hne)) fun heq ↦ ?_
      have hsub : s.1 ⊆ {s.1.min' hne} := by
        intro x hx
        rw [Finset.mem_singleton]
        exact le_antisymm ((Finset.le_max' s.1 x hx).trans heq.symm.le) (Finset.min'_le s.1 x hx)
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      omega⟩
  left_inv e := by
    obtain ⟨⟨i, j⟩, hij⟩ := e
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      exact le_antisymm (Finset.min'_le _ _ (by simp))
        (Finset.le_min' _ _ _ fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact le_rfl
          · exact hij.le)
    · dsimp only
      exact le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hij.le
          · exact le_rfl)
        (Finset.le_max' _ _ (by simp))
  right_inv s := by
    obtain ⟨t, ht⟩ := s
    rcases Finset.card_eq_two.mp ht with ⟨a, b, hab, rfl⟩
    apply Subtype.ext
    dsimp only
    ext x
    have hmin : ({a, b} : Finset (Fin n)).min' (by simp) = min a b := by
      apply le_antisymm
      · exact le_min (Finset.min'_le _ _ (by simp)) (Finset.min'_le _ _ (by simp))
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
    have hmax : ({a, b} : Finset (Fin n)).max' (by simp) = max a b := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (Finset.le_max' _ _ (by simp)) (Finset.le_max' _ _ (by simp))
    rw [hmin, hmax]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, Finset.pair_comm]

/-- Number of unordered pairs of `n` agents is `n.choose 2`. -/
theorem card_agentPair (n : ℕ) : Fintype.card (AgentPair n) = n.choose 2 := by
  rw [Fintype.card_congr (agentPairEquivPowersetCardTwo n), Fintype.card_subtype]
  have h : (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card = 2) =
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext s; simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `n ≥ 2`, there is at least one agent pair. -/
theorem nonempty_agentPair {n : ℕ} (hn : 2 ≤ n) : Nonempty (AgentPair n) := by
  rw [← Fintype.card_pos_iff, card_agentPair]
  exact Nat.choose_pos hn

/-- Opinion configuration of `n` agents in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
abbrev OpinionState (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

/-! ### 2. Model parameters: confidence bounds and weighting factors -/

/-- Positivity of confidence bounds $r_i > 0$ for every agent $i \in \mathrm{Fin}\,n$. -/
def ValidConfidence {n : ℕ} (r : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < r i

lemma validConfidence_def {n : ℕ} (r : Fin n → ℝ) :
    ValidConfidence r = ∀ i : Fin n, 0 < r i := rfl

@[simp]
lemma validConfidence_iff {n : ℕ} (r : Fin n → ℝ) :
    ValidConfidence r ↔ ∀ i : Fin n, 0 < r i := Iff.rfl

/-- Weighting factors lie in the open interval $(0, 1)$ for every agent $i \in \mathrm{Fin}\,n$. -/
def ValidWeights {n : ℕ} (μ : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < μ i ∧ μ i < 1

lemma validWeights_def {n : ℕ} (μ : Fin n → ℝ) :
    ValidWeights μ = ∀ i : Fin n, 0 < μ i ∧ μ i < 1 := rfl

@[simp]
lemma validWeights_iff {n : ℕ} (μ : Fin n → ℝ) :
    ValidWeights μ ↔ ∀ i : Fin n, 0 < μ i ∧ μ i < 1 := Iff.rfl

/-- Minimal confidence bound $r_{\min} = \min_{i} r_i$ (defined for $n \ge 1$). -/
noncomputable def rMin {n : ℕ} [NeZero n] (r : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty r

/-- Maximal confidence bound $r_{\max} = \max_{i} r_i$ (defined for $n \ge 1$). -/
noncomputable def rMax {n : ℕ} [NeZero n] (r : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

/-- Minimal weighting factor $\mu_{\min} = \min_{i} \mu_i$ (defined for $n \ge 1$). -/
noncomputable def muMin {n : ℕ} [NeZero n] (μ : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty μ

/-- Maximal weighting factor $\mu_{\max} = \max_{i} \mu_i$ (defined for $n \ge 1$). -/
noncomputable def muMax {n : ℕ} [NeZero n] (μ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty μ

lemma rMin_le {n : ℕ} [NeZero n] (r : Fin n → ℝ) (i : Fin n) : rMin r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)

lemma le_rMax {n : ℕ} [NeZero n] (r : Fin n → ℝ) (i : Fin n) : r i ≤ rMax r :=
  Finset.le_sup' r (Finset.mem_univ i)

lemma rMin_pos {n : ℕ} [NeZero n] {r : Fin n → ℝ} (hr : ValidConfidence r) : 0 < rMin r :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i

lemma muMin_le {n : ℕ} [NeZero n] (μ : Fin n → ℝ) (i : Fin n) : muMin μ ≤ μ i :=
  Finset.inf'_le μ (Finset.mem_univ i)

lemma le_muMax {n : ℕ} [NeZero n] (μ : Fin n → ℝ) (i : Fin n) : μ i ≤ muMax μ :=
  Finset.le_sup' μ (Finset.mem_univ i)

lemma muMin_pos {n : ℕ} [NeZero n] {μ : Fin n → ℝ} (hμ : ValidWeights μ) : 0 < muMin μ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hμ i).1

lemma muMax_lt_one {n : ℕ} [NeZero n] {μ : Fin n → ℝ} (hμ : ValidWeights μ) : muMax μ < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hμ i).2

/-! ### 3. Deffuant-Weisbuch update rule and trajectories -/

/-- Single-step heterogeneous Deffuant-Weisbuch update when pair `e = {i, j}` interacts.
Agents outside `e` remain unchanged; an endpoint `a ∈ e` moves toward the other endpoint `b ∈ e`
by fraction `μ a` iff `‖X b - X a‖ ≤ r a`. -/
noncomputable def dwStep {n d : ℕ} (r μ : Fin n → ℝ) (e : AgentPair n)
    (X : OpinionState n d) : OpinionState n d :=
  fun k ↦
    if k = e.1.1 then
      if ‖X e.1.2 - X e.1.1‖ ≤ r e.1.1 then
        X e.1.1 + μ e.1.1 • (X e.1.2 - X e.1.1)
      else X e.1.1
    else if k = e.1.2 then
      if ‖X e.1.1 - X e.1.2‖ ≤ r e.1.2 then
        X e.1.2 + μ e.1.2 • (X e.1.1 - X e.1.2)
      else X e.1.2
    else X k

lemma dwStep_def {n d : ℕ} (r μ : Fin n → ℝ) (e : AgentPair n) (X : OpinionState n d) :
    dwStep r μ e X = fun k ↦
      if k = e.1.1 then
        if ‖X e.1.2 - X e.1.1‖ ≤ r e.1.1 then
          X e.1.1 + μ e.1.1 • (X e.1.2 - X e.1.1)
        else X e.1.1
      else if k = e.1.2 then
        if ‖X e.1.1 - X e.1.2‖ ≤ r e.1.2 then
          X e.1.2 + μ e.1.2 • (X e.1.1 - X e.1.2)
        else X e.1.2
      else X k := rfl

@[simp]
lemma dwStep_apply_fst {n d : ℕ} (r μ : Fin n → ℝ) (e : AgentPair n) (X : OpinionState n d) :
    dwStep r μ e X e.1.1 =
      if ‖X e.1.2 - X e.1.1‖ ≤ r e.1.1 then
        X e.1.1 + μ e.1.1 • (X e.1.2 - X e.1.1)
      else X e.1.1 := by
  simp [dwStep_def]

@[simp]
lemma dwStep_apply_snd {n d : ℕ} (r μ : Fin n → ℝ) (e : AgentPair n) (X : OpinionState n d) :
    dwStep r μ e X e.1.2 =
      if ‖X e.1.1 - X e.1.2‖ ≤ r e.1.2 then
        X e.1.2 + μ e.1.2 • (X e.1.1 - X e.1.2)
      else X e.1.2 := by
  simp [dwStep_def, e.2.ne']

/-- An agent outside pair `e` does not change its opinion under `dwStep`. -/
lemma dwStep_apply_other {n d : ℕ} (r μ : Fin n → ℝ) (e : AgentPair n) (X : OpinionState n d)
    {k : Fin n} (hk : ¬ memPair k e) :
    dwStep r μ e X k = X k := by
  simp only [memPair_iff, not_or] at hk
  simp [dwStep_def, hk.1, hk.2]

/-- Symmetric evaluation of `dwStep` at either endpoint of `unorderedPair i j hij`. -/
lemma dwStep_unorderedPair_left {n d : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (X : OpinionState n d) :
    dwStep r μ (unorderedPair i j hij) X i =
      if ‖X j - X i‖ ≤ r i then X i + μ i • (X j - X i) else X i := by
  by_cases h : i < j
  · simp only [unorderedPair_def, h, ↓reduceDIte]
    exact dwStep_apply_fst r μ ⟨(i, j), h⟩ X
  · simp only [unorderedPair_def, h, ↓reduceDIte]
    exact dwStep_apply_snd r μ ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩ X

lemma dwStep_unorderedPair_right {n d : ℕ} (r μ : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (X : OpinionState n d) :
    dwStep r μ (unorderedPair i j hij) X j =
      if ‖X i - X j‖ ≤ r j then X j + μ j • (X i - X j) else X j := by
  rw [unorderedPair_comm i j hij]
  exact dwStep_unorderedPair_left r μ j i hij.symm X

/-- Deterministic DW-control trajectory driven by control sequence `u : ℕ → AgentPair n`. -/
noncomputable def dwControlTraj {n d : ℕ} (r μ : Fin n → ℝ) (u : ℕ → AgentPair n)
    (X₀ : OpinionState n d) : ℕ → OpinionState n d
  | 0 => X₀
  | t + 1 => dwStep r μ (u t) (dwControlTraj r μ u X₀ t)

@[simp]
lemma dwControlTraj_zero {n d : ℕ} (r μ : Fin n → ℝ) (u : ℕ → AgentPair n)
    (X₀ : OpinionState n d) :
    dwControlTraj r μ u X₀ 0 = X₀ := rfl

@[simp]
lemma dwControlTraj_succ {n d : ℕ} (r μ : Fin n → ℝ) (u : ℕ → AgentPair n)
    (X₀ : OpinionState n d) (t : ℕ) :
    dwControlTraj r μ u X₀ (t + 1) = dwStep r μ (u t) (dwControlTraj r μ u X₀ t) := rfl

/-- Time-shift property of `dwControlTraj`. -/
lemma dwControlTraj_add {n d : ℕ} (r μ : Fin n → ℝ) (u : ℕ → AgentPair n)
    (X₀ : OpinionState n d) (t s : ℕ) :
    dwControlTraj r μ u X₀ (t + s) =
      dwControlTraj r μ (fun m ↦ u (t + m)) (dwControlTraj r μ u X₀ t) s := by
  induction s with
  | zero => simp
  | succ s ih => rw [← Nat.add_assoc, dwControlTraj_succ, ih, dwControlTraj_succ]

/-- Sample space $\Omega = \mathcal{A}^{\mathbb{N}}$ of infinite interaction pair sequences. -/
abbrev SampleSpace (n : ℕ) := ℕ → AgentPair n

/-- Stochastic heterogeneous DW trajectory for sample path $\omega \in \Omega$. -/
noncomputable def dwTraj {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d)
    (ω : SampleSpace n) (t : ℕ) : OpinionState n d :=
  dwControlTraj r μ ω X₀ t

lemma dwTraj_def {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d) (ω : SampleSpace n) :
    dwTraj r μ X₀ ω = dwControlTraj r μ ω X₀ := rfl

@[simp]
lemma dwTraj_zero {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d) (ω : SampleSpace n) :
    dwTraj r μ X₀ ω 0 = X₀ := rfl

@[simp]
lemma dwTraj_succ {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d) (ω : SampleSpace n)
    (t : ℕ) :
    dwTraj r μ X₀ ω (t + 1) = dwStep r μ (ω t) (dwTraj r μ X₀ ω t) := rfl

lemma dwTraj_add {n d : ℕ} (r μ : Fin n → ℝ) (X₀ : OpinionState n d) (ω : SampleSpace n)
    (t s : ℕ) :
    dwTraj r μ X₀ ω (t + s) = dwTraj r μ (dwTraj r μ X₀ ω t) (fun m ↦ ω (t + m)) s :=
  dwControlTraj_add r μ ω X₀ t s

/-! ### 4. Influence graph, complete subsets, clusters, and switching count -/

/-- Directed influence edge set $\mathcal{E}_X = \{(i, j) : \|x_i - x_j\| \le r_j\}$. -/
def commEdges {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d) : Set (Fin n × Fin n) :=
  { p : Fin n × Fin n | ‖X p.1 - X p.2‖ ≤ r p.2 }

lemma commEdges_def {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d) :
    commEdges r X = { p : Fin n × Fin n | ‖X p.1 - X p.2‖ ≤ r p.2 } := rfl

@[simp]
lemma mem_commEdges_iff {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d) (i j : Fin n) :
    (i, j) ∈ commEdges r X ↔ ‖X i - X j‖ ≤ r j := Iff.rfl

/-- A nonempty subset $N^1 \subseteq \mathrm{Fin}\,n$ is a *complete subset* at state $X$ if every
distinct pair $i \neq j$ in $N^1$ has bidirectional edges $(i, j), (j, i) \in \mathcal{E}_X$. -/
def IsCompleteSubset {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d) (S : Finset (Fin n)) :
    Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i, j) ∈ commEdges r X ∧ (j, i) ∈ commEdges r X

lemma isCompleteSubset_def {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d) (S : Finset (Fin n)) :
    IsCompleteSubset r X S =
      (S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i, j) ∈ commEdges r X ∧ (j, i) ∈ commEdges r X) :=
  rfl

@[simp]
lemma isCompleteSubset_iff {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d) (S : Finset (Fin n)) :
    IsCompleteSubset r X S ↔
      S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i, j) ∈ commEdges r X ∧ (j, i) ∈ commEdges r X :=
  Iff.rfl

/-- Existence of at least one directed edge between disjoint subsets $S_1, S_2$. -/
def HasEdgeBetween {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d)
    (S₁ S₂ : Finset (Fin n)) : Prop :=
  ∃ i ∈ S₁, ∃ j ∈ S₂, (i, j) ∈ commEdges r X ∨ (j, i) ∈ commEdges r X

lemma hasEdgeBetween_def {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d)
    (S₁ S₂ : Finset (Fin n)) :
    HasEdgeBetween r X S₁ S₂ =
      ∃ i ∈ S₁, ∃ j ∈ S₂, (i, j) ∈ commEdges r X ∨ (j, i) ∈ commEdges r X := rfl

@[simp]
lemma hasEdgeBetween_iff {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d)
    (S₁ S₂ : Finset (Fin n)) :
    HasEdgeBetween r X S₁ S₂ ↔
      ∃ i ∈ S₁, ∃ j ∈ S₂, (i, j) ∈ commEdges r X ∨ (j, i) ∈ commEdges r X := Iff.rfl

lemma hasEdgeBetween_symm {n d : ℕ} (r : Fin n → ℝ) (X : OpinionState n d)
    (S₁ S₂ : Finset (Fin n)) :
    HasEdgeBetween r X S₁ S₂ ↔ HasEdgeBetween r X S₂ S₁ := by
  simp only [hasEdgeBetween_iff]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩; exact ⟨j, hj, i, hi, h.symm⟩
  · rintro ⟨j, hj, i, hi, h⟩; exact ⟨i, hi, j, hj, h.symm⟩

/-- Opinion diameter $\mathrm{diam}(S, X) = \max_{i, j \in S} \|x_i - x_j\|$ (totalized to $0$
when $S = \emptyset$). -/
noncomputable def clusterDiam {n d : ℕ} (X : OpinionState n d) (S : Finset (Fin n)) : ℝ :=
  if h : S.Nonempty then
    (S ×ˢ S).sup' (Finset.Nonempty.product h h) fun p ↦ ‖X p.1 - X p.2‖
  else 0

lemma clusterDiam_def {n d : ℕ} (X : OpinionState n d) (S : Finset (Fin n)) :
    clusterDiam X S = if h : S.Nonempty then
      (S ×ˢ S).sup' (Finset.Nonempty.product h h) fun p ↦ ‖X p.1 - X p.2‖ else 0 := rfl

lemma clusterDiam_nonneg {n d : ℕ} (X : OpinionState n d) (S : Finset (Fin n)) :
    0 ≤ clusterDiam X S := by
  simp only [clusterDiam_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖X p.1 - X p.2‖) (Finset.mk_mem_product hi hi))
  · exact le_rfl

lemma dist_le_clusterDiam {n d : ℕ} (X : OpinionState n d) {S : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    ‖X i - X j‖ ≤ clusterDiam X S := by
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [clusterDiam_def, hS, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖X p.1 - X p.2‖) (Finset.mk_mem_product hi hj)

lemma clusterDiam_le_iff {n d : ℕ} (X : OpinionState n d) {S : Finset (Fin n)}
    {c : ℝ} (hc : 0 ≤ c) :
    clusterDiam X S ≤ c ↔ ∀ i ∈ S, ∀ j ∈ S, ‖X i - X j‖ ≤ c := by
  simp only [clusterDiam_def]
  split_ifs with hS
  · rw [Finset.sup'_le_iff]
    constructor
    · intro h i hi j hj; exact h (i, j) (Finset.mk_mem_product hi hj)
    · intro h p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; exact h p.1 hp1 p.2 hp2
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS; simp [hc]

@[simp]
lemma clusterDiam_singleton {n d : ℕ} (X : OpinionState n d) (i : Fin n) :
    clusterDiam X {i} = 0 := by
  apply le_antisymm _ (clusterDiam_nonneg X {i})
  rw [clusterDiam_le_iff X le_rfl]
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst ha hb; simp

/-- A nonempty subset $S$ is an *$\varepsilon$-cluster* at state $X$ if
$\mathrm{diam}(S, X) \le \varepsilon$. -/
def IsEpsCluster {n d : ℕ} (X : OpinionState n d) (S : Finset (Fin n)) (ε : ℝ) : Prop :=
  S.Nonempty ∧ clusterDiam X S ≤ ε

lemma isEpsCluster_def {n d : ℕ} (X : OpinionState n d) (S : Finset (Fin n)) (ε : ℝ) :
    IsEpsCluster X S ε = (S.Nonempty ∧ clusterDiam X S ≤ ε) := rfl

@[simp]
lemma isEpsCluster_iff {n d : ℕ} (X : OpinionState n d) (S : Finset (Fin n)) (ε : ℝ) :
    IsEpsCluster X S ε ↔ S.Nonempty ∧ clusterDiam X S ≤ ε := Iff.rfl

/-- Asymptotic consensus among agents in $S$: $\lim_{t \to \infty} \mathrm{diam}(S, X(t)) = 0$. -/
def AsymptoticConsensus {n d : ℕ} (traj : ℕ → OpinionState n d) (S : Finset (Fin n)) : Prop :=
  Tendsto (fun t ↦ clusterDiam (traj t) S) atTop (𝓝 0)

lemma asymptoticConsensus_def {n d : ℕ} (traj : ℕ → OpinionState n d) (S : Finset (Fin n)) :
    AsymptoticConsensus traj S = Tendsto (fun t ↦ clusterDiam (traj t) S) atTop (𝓝 0) := rfl

@[simp]
lemma asymptoticConsensus_iff {n d : ℕ} (traj : ℕ → OpinionState n d) (S : Finset (Fin n)) :
    AsymptoticConsensus traj S ↔ Tendsto (fun t ↦ clusterDiam (traj t) S) atTop (𝓝 0) := Iff.rfl

/-- Total number of topology changes
$\xi_{X(t)} = \sum_{s=t}^{\infty} \mathbf{1}_{\{\mathcal{E}_{X(s+1)} \neq \mathcal{E}_{X(s)}\}}$
valued in `ℝ≥0∞`. -/
noncomputable def switchCount {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d)
    (t : ℕ) : ℝ≥0∞ :=
  ∑' s : ℕ, if commEdges r (traj (t + s + 1)) ≠ commEdges r (traj (t + s)) then (1 : ℝ≥0∞) else 0

lemma switchCount_def {n d : ℕ} (r : Fin n → ℝ) (traj : ℕ → OpinionState n d) (t : ℕ) :
    switchCount r traj t =
      ∑' s : ℕ,
        if commEdges r (traj (t + s + 1)) ≠ commEdges r (traj (t + s)) then (1 : ℝ≥0∞) else 0 :=
  rfl

/-- $\varepsilon$-convergence time
$\tau_{X(0)}(\varepsilon) = \min \{t \in \mathbb{Z}^+ : \max_i \|x_i(t) - x_i^*\| \le \varepsilon\}$
valued in `ℕ∞`. -/
noncomputable def convTime {n d : ℕ} (traj : ℕ → OpinionState n d) (XStar : OpinionState n d)
    (ε : ℝ) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧ 1 ≤ m ∧ ∀ i : Fin n, ‖traj m i - XStar i‖ ≤ ε }

lemma convTime_def {n d : ℕ} (traj : ℕ → OpinionState n d) (XStar : OpinionState n d) (ε : ℝ) :
    convTime traj XStar ε =
      sInf { t : ℕ∞ | ∃ m : ℕ, t = (m : ℕ∞) ∧ 1 ≤ m ∧ ∀ i : Fin n, ‖traj m i - XStar i‖ ≤ ε } :=
  rfl

/-! ### 5. Probability space $(\Omega, \mathcal{F}, \mathbb{P})$ -/

/-- Uniform probability measure on `AgentPair n` (for `n ≥ 2`). -/
noncomputable def uniformPairMeasure (n : ℕ) (_hn : 2 ≤ n) : Measure (AgentPair n) :=
  ((Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹) • Measure.count

instance isProbabilityMeasure_uniformPairMeasure (n : ℕ) (hn : 2 ≤ n) :
    IsProbabilityMeasure (uniformPairMeasure n hn) where
  measure_univ := by
    have hpos : 0 < Fintype.card (AgentPair n) :=
      Fintype.card_pos_iff.mpr (nonempty_agentPair hn)
    simp [uniformPairMeasure, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne')
      (ENNReal.natCast_ne_top _)]

lemma uniformPairMeasure_singleton {n : ℕ} (hn : 2 ≤ n) (e : AgentPair n) :
    uniformPairMeasure n hn {e} = (Fintype.card (AgentPair n) : ℝ≥0∞)⁻¹ := by
  simp [uniformPairMeasure]

lemma uniformPairMeasure_apply_finset {n : ℕ} (hn : 2 ≤ n) (S : Finset (AgentPair n)) :
    uniformPairMeasure n hn (S : Set (AgentPair n)) =
      (S.card : ℝ≥0∞) / (Fintype.card (AgentPair n) : ℝ≥0∞) := by
  simp [uniformPairMeasure, div_eq_mul_inv, mul_comm]

/-- Product probability measure $\mathbb{P}$ on $\Omega = \mathcal{A}^{\mathbb{N}}$ with
independent uniform steps. -/
noncomputable def dwMeasure (n : ℕ) (hn : 2 ≤ n) : Measure (SampleSpace n) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformPairMeasure n hn)

lemma dwMeasure_def (n : ℕ) (hn : 2 ≤ n) :
    dwMeasure n hn = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformPairMeasure n hn) :=
  rfl

instance isProbabilityMeasure_dwMeasure (n : ℕ) (hn : 2 ≤ n) :
    IsProbabilityMeasure (dwMeasure n hn) := by
  unfold dwMeasure
  infer_instance

/-- Cylinder probability formula matching Section II of `main.tex`:
$\mathbb{P}(\bigcap_{t \in T} \{\omega(t) \in A_t\}) = \prod_{t \in T} |A_t| / |\mathcal{A}|$. -/
theorem dwMeasure_pi_cylinder {n : ℕ} (hn : 2 ≤ n) (T : Finset ℕ)
    (A : ℕ → Finset (AgentPair n)) :
    dwMeasure n hn (Set.pi (T : Set ℕ) (fun t ↦ (A t : Set (AgentPair n)))) =
      ∏ t ∈ T, ((A t).card : ℝ≥0∞) / (Fintype.card (AgentPair n) : ℝ≥0∞) := by
  unfold dwMeasure
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ uniformPairMeasure n hn)
    (fun t _ ↦ (A t).measurableSet)]
  exact Finset.prod_congr rfl fun t _ ↦ uniformPairMeasure_apply_finset hn (A t)

end Papers.arxiv_2409_01593
