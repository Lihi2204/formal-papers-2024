module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Real.ExtremaDeriv
public import Papers.arxiv_2405_08599.ParentLayers

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# State Error Envelopes, Clarke Derivative Bounds, and Trajectory Antitonicity

This module formalizes the state error vector, extremal overestimate/underestimate envelopes
$V^+$ and $V^-$, active extremal sets $\mathcal{K}^+$ and $\mathcal{K}^-$, current parent sets
$\mathcal{P}_i(x)$, Clarke generalized derivative sign bounds, and trajectory antitonicity and
overestimate-invariance results from Section III of Yuanqiu Mo and He
Wang, *"The distributed biased min-consensus protocol revisited: pre-specified finite time control
strategies and small-gain based analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.errorVec`: state error $e_i = x_i - x_i^*$ relative to
  `sourceDist G w S` (Eq. (9)).
- `Papers.arxiv_2405_08599.vPlus`, `Papers.arxiv_2405_08599.vMinus`: largest overestimate
  envelope $V^+(e) = \max\{0, \max_{i \in V} e_i\}$ and least underestimate envelope
  $V^-(e) = \max\{0, -\min_{i \in V} e_i\}$ (Eqs. (10)–(11)).
- `Papers.arxiv_2405_08599.kPlus`, `Papers.arxiv_2405_08599.kMinus`: active extremal index
  sets $\mathcal{K}^+(e)$ and $\mathcal{K}^-(e)$ (Eqs. (12)–(13)).
- `Papers.arxiv_2405_08599.curParents`: current parent node set $\mathcal{P}_i(x)$
  (Eq. (17)).
- `Papers.arxiv_2405_08599.eMax`, `Papers.arxiv_2405_08599.IsOverestimateInit`: maximum error
  component $e_{\max}$ (Eq. (21)) and overestimate initial-state condition
  (Assumption 2).
- `Papers.arxiv_2405_08599.vPlusClarkeSubdiff`,
  `Papers.arxiv_2405_08599.vMinusClarkeSubdiff`,
  `Papers.arxiv_2405_08599.dbmcVecField_le_zero_of_mem_kPlus`,
  `Papers.arxiv_2405_08599.neg_dbmcVecField_le_zero_of_mem_kMinus`,
  `Papers.arxiv_2405_08599.le_zero_of_mem_vPlusClarkeSubdiff`,
  `Papers.arxiv_2405_08599.le_zero_of_mem_vMinusClarkeSubdiff`: nonpositivity of active DBMC
  error derivatives and Clarke generalized derivatives (Lemmas 2 and 3).
- `Papers.arxiv_2405_08599.hasDerivWithinAt_vPlus_Ioi_nonpos`,
  `Papers.arxiv_2405_08599.hasDerivWithinAt_vMinus_Ioi_nonpos`,
  `Papers.arxiv_2405_08599.antitoneOn_vPlus_Ico`,
  `Papers.arxiv_2405_08599.antitoneOn_vMinus_Ico`,
  `Papers.arxiv_2405_08599.antitoneOn_vPlus_Ici`,
  `Papers.arxiv_2405_08599.antitoneOn_vMinus_Ici`,
  `Papers.arxiv_2405_08599.sourceDist_le_of_isOverestimateInit_Ico`,
  `Papers.arxiv_2405_08599.sourceDist_le_of_isOverestimateInit_Ici`,
  `Papers.arxiv_2405_08599.le_vPlus_zero_of_Ico`,
  `Papers.arxiv_2405_08599.le_vPlus_zero_of_Ici`: one-sided Danskin right-derivative bounds,
  antitonicity on `Set.Ico` and `Set.Ici`, and persistent overestimate invariance (Lemmas 2, 3, 4,
  and 7).

## Source correspondence

Corresponds to Section III of
`manuscript.tex`:
- Assumption 2: lines 441–443.
- State error Eq. (9): lines 491–494.
- Extremal envelopes $V^+, V^-$ Eqs. (10)–(11):
  lines 495–504.
- Active extremal sets $\mathcal{K}^+, \mathcal{K}^-$ Eqs. (12)–(13): lines 505–512.
- Lemma 2 and Clarke subdifferential of $V^+$: lines 514–541.
- Current parent set $\mathcal{P}_i(x)$ Eq. (17): lines 542–548.
- Lemma 3 and Clarke subdifferential of $V^-$: lines 549–568.
- Lemma 4 and Lemma 7: lines 571–576 and
  644–650.
- Maximum initial error $e_{\max}(0)$ Eq. (21): lines 578–580.
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section ErrorVectorAndEnvelopes

variable {V : Type*}

/-- State error vector $e_i = x_i - x_i^*$ between the state vector `x` and the stationary
shortest path distance `sourceDist G w S` (Eq. (9)). -/
noncomputable def errorVec (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (x : V → ℝ) (i : V) : ℝ :=
  x i - sourceDist G w S i

lemma errorVec_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (x : V → ℝ) (i : V) :
    errorVec G w S x i = x i - sourceDist G w S i := by rfl

@[grind =]
lemma errorVec_apply (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (x : V → ℝ) (i : V) :
    errorVec G w S x i = x i - sourceDist G w S i := by rfl

@[simp, grind =]
lemma errorVec_sourceDist (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) :
    errorVec G w S (sourceDist G w S) = 0 := by
  ext i
  simp [errorVec_apply]

lemma errorVec_of_mem_sources {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) (x : V → ℝ) {i : V} (hi : i ∈ S) :
    errorVec G w S x i = x i := by
  simp [errorVec_apply, sourceDist_eq_zero_of_mem hG hi]

/-- Largest overestimate envelope $V^+(e) = \max\{0, \max_{i \in V} e_i\}$
(Eq. (10)), evaluated via `Finset.univ.sup'` over `Option V` so it is
well-defined for every `[Fintype V]` without requiring `[Nonempty V]`. -/
def vPlus [Fintype V] (e : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun u : Option V ↦ match u with | none => 0 | some i => e i)

lemma vPlus_def [Fintype V] (e : V → ℝ) :
    vPlus e = Finset.univ.sup' Finset.univ_nonempty
      (fun u : Option V ↦ match u with | none => 0 | some i => e i) := by rfl

/-- The largest overestimate envelope `vPlus e` is always nonnegative. -/
theorem vPlus_nonneg [Fintype V] (e : V → ℝ) : 0 ≤ vPlus e :=
  Finset.le_sup' (f := fun u : Option V ↦ match u with | none => 0 | some i => e i)
    (Finset.mem_univ none)

/-- Every error component `e i` is bounded above by `vPlus e`. -/
theorem le_vPlus [Fintype V] (e : V → ℝ) (i : V) : e i ≤ vPlus e :=
  Finset.le_sup' (f := fun u : Option V ↦ match u with | none => 0 | some i => e i)
    (Finset.mem_univ (some i))

lemma vPlus_le_iff [Fintype V] (e : V → ℝ) (c : ℝ) :
    vPlus e ≤ c ↔ 0 ≤ c ∧ ∀ i : V, e i ≤ c := by
  simp only [vPlus, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ ⟨h none, fun i ↦ h (some i)⟩, fun ⟨h0, hi⟩ u ↦ u.rec h0 hi⟩

/-- `vPlus e = 0` holds if and only if every error component satisfies `e i ≤ 0`. -/
theorem vPlus_eq_zero_iff [Fintype V] (e : V → ℝ) :
    vPlus e = 0 ↔ ∀ i : V, e i ≤ 0 :=
  ⟨fun h0 i ↦ (le_vPlus e i).trans_eq h0,
    fun hi ↦ le_antisymm ((vPlus_le_iff e 0).mpr ⟨le_rfl, hi⟩) (vPlus_nonneg e)⟩

/-- On any nonempty finite vertex set, `vPlus e` equals `max 0 (Finset.univ.sup' _ e)`. -/
theorem vPlus_eq_max_sup' [Fintype V] [Nonempty V] (e : V → ℝ) :
    vPlus e = max 0 (Finset.univ.sup' Finset.univ_nonempty e) := by
  refine le_antisymm ((vPlus_le_iff _ _).mpr ⟨le_max_left _ _, fun i ↦
    (Finset.le_sup' e (Finset.mem_univ i)).trans (le_max_right _ _)⟩) ?_
  exact max_le (vPlus_nonneg e) (Finset.sup'_le _ _ fun i _ ↦ le_vPlus e i)

/-- Least underestimate magnitude envelope $V^-(e) = \max\{0, -\min_{i \in V} e_i\}$
(Eq. (11)), evaluated via `Finset.univ.sup'` over `Option V`. -/
def vMinus [Fintype V] (e : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun u : Option V ↦ match u with | none => 0 | some i => -e i)

lemma vMinus_def [Fintype V] (e : V → ℝ) :
    vMinus e = Finset.univ.sup' Finset.univ_nonempty
      (fun u : Option V ↦ match u with | none => 0 | some i => -e i) := by rfl

/-- The least underestimate envelope `vMinus e` is always nonnegative. -/
theorem vMinus_nonneg [Fintype V] (e : V → ℝ) : 0 ≤ vMinus e :=
  Finset.le_sup' (f := fun u : Option V ↦ match u with | none => 0 | some i => -e i)
    (Finset.mem_univ none)

/-- Every negated error component `-e i` is bounded above by `vMinus e`. -/
theorem neg_le_vMinus [Fintype V] (e : V → ℝ) (i : V) : -e i ≤ vMinus e :=
  Finset.le_sup' (f := fun u : Option V ↦ match u with | none => 0 | some i => -e i)
    (Finset.mem_univ (some i))

/-- Every error component `e i` is bounded below by `-vMinus e`. -/
theorem neg_vMinus_le [Fintype V] (e : V → ℝ) (i : V) : -vMinus e ≤ e i :=
  neg_le.mp (neg_le_vMinus e i)

lemma vMinus_le_iff [Fintype V] (e : V → ℝ) (c : ℝ) :
    vMinus e ≤ c ↔ 0 ≤ c ∧ ∀ i : V, -e i ≤ c := by
  simp only [vMinus, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ ⟨h none, fun i ↦ h (some i)⟩, fun ⟨h0, hi⟩ u ↦ u.rec h0 hi⟩

/-- `vMinus e = 0` holds if and only if every error component satisfies `0 ≤ e i`. -/
theorem vMinus_eq_zero_iff [Fintype V] (e : V → ℝ) :
    vMinus e = 0 ↔ ∀ i : V, 0 ≤ e i := by
  refine ⟨fun h0 i ↦ by have h := neg_vMinus_le e i; linarith, fun hi ↦ ?_⟩
  exact le_antisymm ((vMinus_le_iff e 0).mpr ⟨le_rfl, fun i ↦ neg_nonpos.mpr (hi i)⟩)
    (vMinus_nonneg e)

/-- If both `vPlus e = 0` and `vMinus e = 0`, then every error component `e i` vanishes. -/
theorem eq_zero_of_vPlus_zero_vMinus_zero [Fintype V] {e : V → ℝ}
    (hplus : vPlus e = 0) (hminus : vMinus e = 0) (i : V) :
    e i = 0 :=
  le_antisymm ((vPlus_eq_zero_iff e).mp hplus i) ((vMinus_eq_zero_iff e).mp hminus i)

/-- Active overestimate extremal node set $\mathcal{K}^+(e) = \{i \in V \mid e_i = V^+(e)\}$
(Eq. (12)). -/
def kPlus [Fintype V] (e : V → ℝ) : Set V :=
  {i : V | e i = vPlus e}

lemma kPlus_def [Fintype V] (e : V → ℝ) :
    kPlus e = {i : V | e i = vPlus e} := by rfl

@[simp, grind =]
lemma mem_kPlus_iff [Fintype V] (e : V → ℝ) (i : V) :
    i ∈ kPlus e ↔ e i = vPlus e := by exact Iff.rfl

lemma le_of_mem_kPlus [Fintype V] {e : V → ℝ} {i : V} (hi : i ∈ kPlus e) (j : V) :
    e j ≤ e i :=
  (le_vPlus e j).trans_eq hi.symm

lemma kPlus_nonempty_of_vPlus_pos [Fintype V] {e : V → ℝ} (hpos : 0 < vPlus e) :
    (kPlus e).Nonempty := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : Option V ↦ match u with | none => 0 | some i => e i)
  cases u with
  | none =>
    change vPlus e = 0 at hu
    linarith
  | some i =>
    exact ⟨i, hu.symm⟩

/-- Active underestimate extremal node set $\mathcal{K}^-(e) = \{i \in V \mid e_i = -V^-(e)\}$
(Eq. (13)). -/
def kMinus [Fintype V] (e : V → ℝ) : Set V :=
  {i : V | e i = -vMinus e}

lemma kMinus_def [Fintype V] (e : V → ℝ) :
    kMinus e = {i : V | e i = -vMinus e} := by rfl

@[simp, grind =]
lemma mem_kMinus_iff [Fintype V] (e : V → ℝ) (i : V) :
    i ∈ kMinus e ↔ e i = -vMinus e := by exact Iff.rfl

lemma le_of_mem_kMinus [Fintype V] {e : V → ℝ} {i : V} (hi : i ∈ kMinus e) (j : V) :
    e i ≤ e j :=
  hi.symm ▸ neg_vMinus_le e j

lemma kMinus_nonempty_of_vMinus_pos [Fintype V] {e : V → ℝ} (hpos : 0 < vMinus e) :
    (kMinus e).Nonempty := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : Option V ↦ match u with | none => 0 | some i => -e i)
  cases u with
  | none =>
    change vMinus e = 0 at hu
    linarith
  | some i =>
    refine ⟨i, ?_⟩
    rw [mem_kMinus_iff]
    change vMinus e = -e i at hu
    linarith

/-- The set $\mathcal{P}_i(x)$ of current parent nodes of vertex `i` at state `x`
(Eq. (17)): empty if `i ∈ S`, and the set of neighbors `j` attaining
$\min_{k \in \mathcal{N}(i)} (x_k + w_{ik})$ if `i ∉ S`. -/
def curParents [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) (x : V → ℝ) (i : V) : Set V :=
  {j : V | i ∉ S ∧ G.Adj i j ∧ dbmcNeighborMin G w x i = x j + w i j}

lemma curParents_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) (x : V → ℝ) (i : V) :
    curParents G w S x i =
      {j : V | i ∉ S ∧ G.Adj i j ∧ dbmcNeighborMin G w x i = x j + w i j} := by rfl

@[grind =]
lemma mem_curParents_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) (x : V → ℝ) (i j : V) :
    j ∈ curParents G w S x i ↔
      i ∉ S ∧ G.Adj i j ∧ dbmcNeighborMin G w x i = x j + w i j := by exact Iff.rfl

/-- A source node `i ∈ S` has no current parent nodes (Eq. (17)). -/
@[simp, grind =]
theorem curParents_eq_empty_of_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) (x : V → ℝ) {i : V} (hi : i ∈ S) :
    curParents G w S x i = ∅ := by
  ext j
  simp [curParents, hi]

/-- Under `IsDBMCGraph`, every non-source node `i ∉ S` has at least one current parent node at any
state `x`. -/
theorem curParents_nonempty_of_notMem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (x : V → ℝ) {i : V} (hi : i ∉ S) :
    (curParents G w S x i).Nonempty := by
  obtain ⟨j, hadj, heq⟩ := exists_adj_dbmcNeighborMin_eq hG x i
  exact ⟨j, hi, hadj, heq⟩

/-- Maximum error component $e_{\max}(e) = \max_{i \in V} e_i$ across all vertices
(Eq. (21)), defaulting to `0` if `V` is empty. -/
def eMax [Fintype V] (e : V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.sup' h e else 0

lemma eMax_def [Fintype V] (e : V → ℝ) :
    eMax e = if h : (Finset.univ : Finset V).Nonempty then Finset.univ.sup' h e else 0 := by rfl

lemma le_eMax [Fintype V] (e : V → ℝ) (i : V) : e i ≤ eMax e := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [eMax, dite_eq_left hne]
  exact Finset.le_sup' e (Finset.mem_univ i)

lemma eMax_le_vPlus [Fintype V] (e : V → ℝ) : eMax e ≤ vPlus e := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · simp only [eMax, dite_eq_left hne, Finset.sup'_le_iff]
    intro i _
    exact le_vPlus e i
  · simp only [eMax, dite_eq_right hne]
    exact vPlus_nonneg e

/-- Whenever at least one node `s` has zero error `e s = 0` (in particular, when `x s = 0` at a
source node `s ∈ S`), `vPlus e = eMax e`. -/
theorem vPlus_eq_eMax_of_exists_eq_zero [Fintype V] {e : V → ℝ} (h0 : ∃ s : V, e s = 0) :
    vPlus e = eMax e := by
  refine le_antisymm ?_ (eMax_le_vPlus e)
  obtain ⟨s, hs⟩ := h0
  rw [vPlus_le_iff]
  exact ⟨hs ▸ le_eMax e s, fun i ↦ le_eMax e i⟩

/-- Whenever `x s = 0` at a source node `s ∈ S` under `IsDBMCGraph`,
`vPlus (errorVec G w S x) = eMax (errorVec G w S x)`. -/
theorem vPlus_eq_eMax_of_mem_sources [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {x : V → ℝ} {s : V} (hs : s ∈ S) (hxs : x s = 0) :
    vPlus (errorVec G w S x) = eMax (errorVec G w S x) :=
  vPlus_eq_eMax_of_exists_eq_zero
    ⟨s, by simp [errorVec_apply, sourceDist_eq_zero_of_mem hG hs, hxs]⟩

/-- Overestimate initial-state condition (Assumption 2):
every non-source vertex `i ∉ S` satisfies $x_i(0) \ge x_i^*$. -/
def IsOverestimateInit (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (x₀ : V → ℝ) : Prop :=
  ∀ i : V, i ∉ S → sourceDist G w S i ≤ x₀ i

lemma isOverestimateInit_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (x₀ : V → ℝ) :
    IsOverestimateInit G w S x₀ = (∀ i : V, i ∉ S → sourceDist G w S i ≤ x₀ i) := by rfl

@[grind =]
lemma isOverestimateInit_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (x₀ : V → ℝ) :
    IsOverestimateInit G w S x₀ ↔ ∀ i : V, i ∉ S → sourceDist G w S i ≤ x₀ i := by
  exact Iff.rfl

/-- When `x₀` satisfies `IsOverestimateInit` and `0 ≤ x₀ i` on `S`, `sourceDist G w S i ≤ x₀ i`
holds for every vertex `i : V`. -/
theorem IsOverestimateInit.le_all {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {x₀ : V → ℝ} (hS : ∀ i ∈ S, 0 ≤ x₀ i)
    (hx₀ : IsOverestimateInit G w S x₀) (i : V) :
    sourceDist G w S i ≤ x₀ i := by
  by_cases hi : i ∈ S
  · rw [sourceDist_eq_zero_of_mem hG hi]
    exact hS i hi
  · exact hx₀ i hi

/-- When `x₀` satisfies `IsOverestimateInit` and `0 ≤ x₀ i` on `S`, the underestimate envelope
`vMinus (errorVec G w S x₀)` vanishes. -/
theorem IsOverestimateInit.vMinus_errorVec_eq_zero [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {x₀ : V → ℝ}
    (hS : ∀ i ∈ S, 0 ≤ x₀ i) (hx₀ : IsOverestimateInit G w S x₀) :
    vMinus (errorVec G w S x₀) = 0 := by
  rw [vMinus_eq_zero_iff]
  intro i
  simp only [errorVec_apply, sub_nonneg]
  exact hx₀.le_all hG hS i

end ErrorVectorAndEnvelopes

section ClarkeDerivativeSignBounds

variable {V : Type*}

/-- For any active overestimate maximizer `i ∈ kPlus (errorVec G w S x)` and any `η ≥ 0`, the
nominal DBMC vector field satisfies `dbmcVecField G w S η x i ≤ 0`. -/
theorem dbmcVecField_le_zero_of_mem_kPlus [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ} (hη : 0 ≤ η) (x : V → ℝ) {i : V} (hi : i ∈ kPlus (errorVec G w S x)) :
    dbmcVecField G w S η x i ≤ 0 := by
  by_cases hiS : i ∈ S
  · simp [dbmcVecField_of_mem G w S η x hiS]
  · obtain ⟨j, hj⟩ := trueParents_nonempty_of_notMem hG hiS
    rw [mem_trueParents_iff] at hj
    have hmin := dbmcNeighborMin_le_add_weight G w x hj.2.1
    have he_le : errorVec G w S x j ≤ errorVec G w S x i := le_of_mem_kPlus hi j
    have hnonneg : 0 ≤ x i - dbmcNeighborMin G w x i := by
      simp only [errorVec_apply] at he_le
      linarith [hj.2.2]
    rw [dbmcVecField_of_notMem G w S η x hiS]
    nlinarith

/-- For any active underestimate extremizer `i ∈ kMinus (errorVec G w S x)` and any `η ≥ 0`, the
negated nominal DBMC vector field satisfies `-dbmcVecField G w S η x i ≤ 0`. -/
theorem neg_dbmcVecField_le_zero_of_mem_kMinus [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {η : ℝ} (hη : 0 ≤ η) (x : V → ℝ) {i : V}
    (hi : i ∈ kMinus (errorVec G w S x)) :
    -dbmcVecField G w S η x i ≤ 0 := by
  by_cases hiS : i ∈ S
  · simp [dbmcVecField_of_mem G w S η x hiS]
  · obtain ⟨k, hk⟩ := curParents_nonempty_of_notMem hG x hiS
    have hmin : dbmcNeighborMin G w x i = x k + w i k := hk.2.2
    have hdist := sourceDist_le_add_weight hG hk.2.1
    have he_le : errorVec G w S x i ≤ errorVec G w S x k := le_of_mem_kMinus hi k
    have hnonpos : x i - dbmcNeighborMin G w x i ≤ 0 := by
      simp only [errorVec_apply] at he_le
      linarith
    rw [dbmcVecField_of_notMem G w S η x hiS]
    nlinarith

/-- Clarke generalized derivative set $\partial_C V^+(x)$ of the largest overestimate envelope
(line 518): the convex hull `convexHull ℝ` of
`{dbmcVecField G w S η x i | i ∈ kPlus (errorVec G w S x)}` when `0 < vPlus (errorVec G w S x)`,
and of `insert 0 {dbmcVecField G w S η x i | i ∈ kPlus (errorVec G w S x)}` when
`vPlus (errorVec G w S x) = 0`. -/
noncomputable def vPlusClarkeSubdiff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) : Set ℝ :=
  let active : Set ℝ := {dbmcVecField G w S η x i | i ∈ kPlus (errorVec G w S x)}
  convexHull ℝ (if 0 < vPlus (errorVec G w S x) then active else insert 0 active)

lemma vPlusClarkeSubdiff_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) :
    vPlusClarkeSubdiff G w S η x =
      let active : Set ℝ := {dbmcVecField G w S η x i | i ∈ kPlus (errorVec G w S x)}
      convexHull ℝ (if 0 < vPlus (errorVec G w S x) then active else insert 0 active) := by
  rfl

/-- Every element `ξ` of the Clarke generalized derivative `vPlusClarkeSubdiff G w S η x` satisfies
`ξ ≤ 0` whenever `η ≥ 0`. -/
theorem le_zero_of_mem_vPlusClarkeSubdiff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ} (hη : 0 ≤ η) (x : V → ℝ) {ξ : ℝ} (hξ : ξ ∈ vPlusClarkeSubdiff G w S η x) :
    ξ ≤ 0 := by
  refine convexHull_min (fun y hy ↦ ?_) (convex_Iic (0 : ℝ)) hξ
  split_ifs at hy with hpos
  · rcases hy with ⟨i, hi, rfl⟩
    exact dbmcVecField_le_zero_of_mem_kPlus hG hη x hi
  · rcases hy with rfl | ⟨i, hi, rfl⟩
    · exact le_rfl
    · exact dbmcVecField_le_zero_of_mem_kPlus hG hη x hi

/-- Clarke generalized derivative set $\partial_C V^-(x)$ of the least underestimate envelope
(line 553): the convex hull `convexHull ℝ` of
`{-dbmcVecField G w S η x i | i ∈ kMinus (errorVec G w S x)}` when `0 < vMinus (errorVec G w S x)`,
and of `insert 0 {-dbmcVecField G w S η x i | i ∈ kMinus (errorVec G w S x)}` when
`vMinus (errorVec G w S x) = 0`. -/
noncomputable def vMinusClarkeSubdiff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) : Set ℝ :=
  let active : Set ℝ := {-dbmcVecField G w S η x i | i ∈ kMinus (errorVec G w S x)}
  convexHull ℝ (if 0 < vMinus (errorVec G w S x) then active else insert 0 active)

lemma vMinusClarkeSubdiff_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) :
    vMinusClarkeSubdiff G w S η x =
      let active : Set ℝ := {-dbmcVecField G w S η x i | i ∈ kMinus (errorVec G w S x)}
      convexHull ℝ (if 0 < vMinus (errorVec G w S x) then active else insert 0 active) := by
  rfl

/-- Every element `ξ` of the Clarke generalized derivative `vMinusClarkeSubdiff G w S η x` satisfies
`ξ ≤ 0` whenever `η ≥ 0`. -/
theorem le_zero_of_mem_vMinusClarkeSubdiff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ} (hη : 0 ≤ η) (x : V → ℝ) {ξ : ℝ} (hξ : ξ ∈ vMinusClarkeSubdiff G w S η x) :
    ξ ≤ 0 := by
  refine convexHull_min (fun y hy ↦ ?_) (convex_Iic (0 : ℝ)) hξ
  split_ifs at hy with hpos
  · rcases hy with ⟨i, hi, rfl⟩
    exact neg_dbmcVecField_le_zero_of_mem_kMinus hG hη x hi
  · rcases hy with rfl | ⟨i, hi, rfl⟩
    · exact le_rfl
    · exact neg_dbmcVecField_le_zero_of_mem_kMinus hG hη x hi

end ClarkeDerivativeSignBounds

section RightDerivativeAndAntitonicity

variable {V : Type*}

private lemma continuous_finset_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → (V → ℝ) → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun e ↦ s.sup' hs (fun a ↦ f a e)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_vPlus [Fintype V] : Continuous (vPlus : (V → ℝ) → ℝ) := by
  change Continuous (fun e : V → ℝ ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun u : Option V ↦ match u with | none => (0 : ℝ) | some i => e i))
  refine continuous_finset_sup' Finset.univ_nonempty fun u _ ↦ ?_
  cases u with
  | none => exact continuous_const
  | some i => exact continuous_apply i

private lemma continuous_vMinus [Fintype V] : Continuous (vMinus : (V → ℝ) → ℝ) := by
  change Continuous (fun e : V → ℝ ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun u : Option V ↦ match u with | none => (0 : ℝ) | some i => -e i))
  refine continuous_finset_sup' Finset.univ_nonempty fun u _ ↦ ?_
  cases u with
  | none => exact continuous_const
  | some i => exact (continuous_apply i).neg

private lemma continuousOn_vPlus_errorVec [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {x : ℝ → V → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ vPlus (errorVec G w S (x t))) s := by
  have herr : Continuous (fun y : V → ℝ ↦ errorVec G w S y) :=
    continuous_pi fun i ↦ (continuous_apply i).sub continuous_const
  exact (continuous_vPlus.comp herr).comp_continuousOn hx

private lemma continuousOn_vMinus_errorVec [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {x : ℝ → V → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ vMinus (errorVec G w S (x t))) s := by
  have herr : Continuous (fun y : V → ℝ ↦ errorVec G w S y) :=
    continuous_pi fun i ↦ (continuous_apply i).sub continuous_const
  exact (continuous_vMinus.comp herr).comp_continuousOn hx

/-- Right-hand Danskin derivative bound for `vPlus (errorVec G w S (x t))`: if each coordinate
`x · i` has right-hand derivative `dbmcVecField G w S η (x t₀) i` at `t₀` and `0 ≤ η`, then
`t ↦ vPlus (errorVec G w S (x t))` admits a right-hand derivative `dR ≤ 0` within `Set.Ioi t₀` at
`t₀`. -/
theorem hasDerivWithinAt_vPlus_Ioi_nonpos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ} (hη : 0 ≤ η) {x : ℝ → V → ℝ} {t₀ : ℝ}
    (hx : ∀ i : V, HasDerivWithinAt (fun t ↦ x t i)
      (dbmcVecField G w S η (x t₀) i) (Set.Ioi t₀) t₀) :
    ∃ dR ≤ 0, HasDerivWithinAt (fun t ↦ vPlus (errorVec G w S (x t))) dR (Set.Ioi t₀) t₀ := by
  let f : Option V → ℝ → ℝ := fun u t ↦
    match u with
    | none => 0
    | some i => errorVec G w S (x t) i
  let f' : Option V → ℝ := fun u ↦
    match u with
    | none => 0
    | some i => dbmcVecField G w S η (x t₀) i
  have hf : ∀ u : Option V, HasDerivWithinAt (f u) (f' u) (Set.Ioi t₀) t₀ := by
    intro u
    cases u with
    | none => exact hasDerivWithinAt_const t₀ (Set.Ioi t₀) (0 : ℝ)
    | some i => exact (hx i).sub_const (sourceDist G w S i)
  obtain ⟨u₀, hu₀, heq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ f u t₀)
  have hargmax :
      (Finset.univ.filter fun u ↦
        f u t₀ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y t₀)).Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, heq₀.symm⟩⟩
  refine ⟨(Finset.univ.filter fun u ↦
      f u t₀ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y t₀)).sup' hargmax f',
    ?_, Real.hasDerivWithinAt_sup'_Ioi hf hargmax⟩
  rw [Finset.sup'_le_iff]
  intro u hu
  have hu_eq : f u t₀ = vPlus (errorVec G w S (x t₀)) := (Finset.mem_filter.mp hu).2
  cases u with
  | none => exact le_rfl
  | some i => exact dbmcVecField_le_zero_of_mem_kPlus hG hη (x t₀) hu_eq

/-- Right-hand Danskin derivative bound for `vMinus (errorVec G w S (x t))`: if each coordinate
`x · i` has right-hand derivative `dbmcVecField G w S η (x t₀) i` at `t₀` and `0 ≤ η`, then
`t ↦ vMinus (errorVec G w S (x t))` admits a right-hand derivative `dR ≤ 0` within `Set.Ioi t₀` at
`t₀`. -/
theorem hasDerivWithinAt_vMinus_Ioi_nonpos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ} (hη : 0 ≤ η) {x : ℝ → V → ℝ} {t₀ : ℝ}
    (hx : ∀ i : V, HasDerivWithinAt (fun t ↦ x t i)
      (dbmcVecField G w S η (x t₀) i) (Set.Ioi t₀) t₀) :
    ∃ dR ≤ 0, HasDerivWithinAt (fun t ↦ vMinus (errorVec G w S (x t))) dR (Set.Ioi t₀) t₀ := by
  let f : Option V → ℝ → ℝ := fun u t ↦
    match u with
    | none => 0
    | some i => -errorVec G w S (x t) i
  let f' : Option V → ℝ := fun u ↦
    match u with
    | none => 0
    | some i => -dbmcVecField G w S η (x t₀) i
  have hf : ∀ u : Option V, HasDerivWithinAt (f u) (f' u) (Set.Ioi t₀) t₀ := by
    intro u
    cases u with
    | none => exact hasDerivWithinAt_const t₀ (Set.Ioi t₀) (0 : ℝ)
    | some i => exact ((hx i).sub_const (sourceDist G w S i)).neg
  obtain ⟨u₀, hu₀, heq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ f u t₀)
  have hargmax :
      (Finset.univ.filter fun u ↦
        f u t₀ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y t₀)).Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, heq₀.symm⟩⟩
  refine ⟨(Finset.univ.filter fun u ↦
      f u t₀ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y t₀)).sup' hargmax f',
    ?_, Real.hasDerivWithinAt_sup'_Ioi hf hargmax⟩
  rw [Finset.sup'_le_iff]
  intro u hu
  have hu_eq : f u t₀ = vMinus (errorVec G w S (x t₀)) := (Finset.mem_filter.mp hu).2
  cases u with
  | none => exact le_rfl
  | some i =>
    have hi : i ∈ kMinus (errorVec G w S (x t₀)) := by
      rw [mem_kMinus_iff]
      change -errorVec G w S (x t₀) i = vMinus (errorVec G w S (x t₀)) at hu_eq
      linarith
    exact neg_dbmcVecField_le_zero_of_mem_kMinus hG hη (x t₀) hi

/-- Along any continuous trajectory `x` satisfying the DBMC right-hand derivative equation on
`Set.Ico a b` with nonnegative gain `η t ≥ 0`, `t ↦ vPlus (errorVec G w S (x t))` is antitone on
`Set.Ico a b`. -/
theorem antitoneOn_vPlus_Ico [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {a b : ℝ}
    (hx_cont : ContinuousOn x (Set.Ico a b))
    (hη : ∀ t ∈ Set.Ico a b, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ico a b, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vPlus (errorVec G w S (x t))) (Set.Ico a b) :=
  Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos
    (continuousOn_vPlus_errorVec G w S hx_cont)
    fun t ht ↦ hasDerivWithinAt_vPlus_Ioi_nonpos hG (hη t ht) (hx_deriv t ht)

/-- Along any continuous trajectory `x` satisfying the DBMC right-hand derivative equation on
`Set.Ico a b` with nonnegative gain `η t ≥ 0`, `t ↦ vMinus (errorVec G w S (x t))` is antitone on
`Set.Ico a b`. -/
theorem antitoneOn_vMinus_Ico [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {a b : ℝ}
    (hx_cont : ContinuousOn x (Set.Ico a b))
    (hη : ∀ t ∈ Set.Ico a b, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ico a b, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vMinus (errorVec G w S (x t))) (Set.Ico a b) :=
  Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos
    (continuousOn_vMinus_errorVec G w S hx_cont)
    fun t ht ↦ hasDerivWithinAt_vMinus_Ioi_nonpos hG (hη t ht) (hx_deriv t ht)

private lemma antitoneOn_Ici_of_forall_Ico {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ b : ℝ, a < b → AntitoneOn f (Set.Ico a b)) :
    AntitoneOn f (Set.Ici a) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hb : a < t₂ + 1 := by linarith [Set.mem_Ici.mp ht₂]
  exact h (t₂ + 1) hb ⟨ht₁, by linarith⟩ ⟨ht₂, by linarith⟩ hle

/-- Along any continuous trajectory `x` satisfying the DBMC right-hand derivative equation on
`Set.Ici a` with nonnegative gain `η t ≥ 0`, `t ↦ vPlus (errorVec G w S (x t))` is antitone on
`Set.Ici a`. -/
theorem antitoneOn_vPlus_Ici [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {a : ℝ}
    (hx_cont : ContinuousOn x (Set.Ici a))
    (hη : ∀ t ∈ Set.Ici a, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ici a, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vPlus (errorVec G w S (x t))) (Set.Ici a) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦
    antitoneOn_vPlus_Ico hG (hx_cont.mono Set.Ico_subset_Ici_self)
      (fun t ht ↦ hη t ht.1) (fun t ht ↦ hx_deriv t ht.1)

/-- Along any continuous trajectory `x` satisfying the DBMC right-hand derivative equation on
`Set.Ici a` with nonnegative gain `η t ≥ 0`, `t ↦ vMinus (errorVec G w S (x t))` is antitone on
`Set.Ici a`. -/
theorem antitoneOn_vMinus_Ici [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {a : ℝ}
    (hx_cont : ContinuousOn x (Set.Ici a))
    (hη : ∀ t ∈ Set.Ici a, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ici a, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vMinus (errorVec G w S (x t))) (Set.Ici a) :=
  antitoneOn_Ici_of_forall_Ico fun _ _ ↦
    antitoneOn_vMinus_Ico hG (hx_cont.mono Set.Ico_subset_Ici_self)
      (fun t ht ↦ hη t ht.1) (fun t ht ↦ hx_deriv t ht.1)

/-- Along any continuous DBMC trajectory on `Set.Ico 0 b`, every source node `i ∈ S` with
`x 0 i = 0` remains identically `x t i = 0` for all `t ∈ Set.Ico 0 b`. -/
theorem eq_zero_of_mem_sources_of_Ico [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {b : ℝ}
    (hx_cont : ContinuousOn x (Set.Ico 0 b))
    (hx_deriv : ∀ t ∈ Set.Ico 0 b, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    {i : V} (hi : i ∈ S) (hx0 : x 0 i = 0) {t : ℝ} (ht : t ∈ Set.Ico 0 b) :
    x t i = 0 := by
  have hcont_i : ContinuousOn (fun s ↦ x s i) (Set.Ico 0 b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hanti1 : AntitoneOn (fun s ↦ x s i) (Set.Ico 0 b) :=
    Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos hcont_i fun s hs ↦
      ⟨0, le_rfl, by simpa [dbmcVecField_of_mem G w S (η s) (x s) hi] using hx_deriv s hs i⟩
  have hanti2 : AntitoneOn (fun s ↦ -x s i) (Set.Ico 0 b) :=
    Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos hcont_i.neg fun s hs ↦ by
      refine ⟨0, le_rfl, ?_⟩
      have hd : HasDerivWithinAt (fun u ↦ -x u i) (-dbmcVecField G w S (η s) (x s) i)
          (Set.Ioi s) s := (hx_deriv s hs i).neg
      rwa [dbmcVecField_of_mem G w S (η s) (x s) hi, neg_zero] at hd
  have h0 : (0 : ℝ) ∈ Set.Ico 0 b := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
  have hle1 : x t i ≤ 0 := hx0 ▸ hanti1 h0 ht ht.1
  have hle2 : -x t i ≤ 0 := by simpa [hx0] using hanti2 h0 ht ht.1
  linarith

/-- Along any continuous DBMC trajectory on `Set.Ici 0`, every source node `i ∈ S` with
`x 0 i = 0` remains identically `x t i = 0` for all `t ∈ Set.Ici 0`. -/
theorem eq_zero_of_mem_sources_of_Ici [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    {η : ℝ → ℝ} {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    {i : V} (hi : i ∈ S) (hx0 : x 0 i = 0) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    x t i = 0 :=
  eq_zero_of_mem_sources_of_Ico G w S (hx_cont.mono Set.Ico_subset_Ici_self)
    (fun s hs ↦ hx_deriv s hs.1) hi hx0 ⟨ht, lt_add_one t⟩

/-- Under `IsOverestimateInit` and `∀ i ∈ S, 0 ≤ x 0 i`, the least underestimate envelope
`vMinus (errorVec G w S (x t))` vanishes identically on `Set.Ico 0 b`. -/
theorem vMinus_errorVec_eq_zero_of_isOverestimateInit_Ico [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {η : ℝ → ℝ} {x : ℝ → V → ℝ} {b : ℝ}
    (hx_cont : ContinuousOn x (Set.Ico 0 b))
    (hη : ∀ t ∈ Set.Ico 0 b, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ico 0 b, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    (hS : ∀ i ∈ S, 0 ≤ x 0 i) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : t ∈ Set.Ico 0 b) :
    vMinus (errorVec G w S (x t)) = 0 := by
  have hanti := antitoneOn_vMinus_Ico hG hx_cont hη hx_deriv
  have h0 : (0 : ℝ) ∈ Set.Ico 0 b := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
  have hle : vMinus (errorVec G w S (x t)) ≤ 0 :=
    (hanti h0 ht ht.1).trans_eq (hx₀.vMinus_errorVec_eq_zero hG hS)
  exact le_antisymm hle (vMinus_nonneg _)

/-- Under `IsOverestimateInit` and `∀ i ∈ S, 0 ≤ x 0 i`, the least underestimate envelope
`vMinus (errorVec G w S (x t))` vanishes identically on `Set.Ici 0`. -/
theorem vMinus_errorVec_eq_zero_of_isOverestimateInit_Ici [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {η : ℝ → ℝ} {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hη : ∀ t ∈ Set.Ici 0, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    (hS : ∀ i ∈ S, 0 ≤ x 0 i) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    vMinus (errorVec G w S (x t)) = 0 :=
  vMinus_errorVec_eq_zero_of_isOverestimateInit_Ico hG (hx_cont.mono Set.Ico_subset_Ici_self)
    (fun s hs ↦ hη s hs.1) (fun s hs ↦ hx_deriv s hs.1) hS hx₀ ⟨ht, lt_add_one t⟩

/-- Persistent overestimate invariance on `Set.Ico 0 b` (generalizing Lemmas 4 and 7): if
`x 0` satisfies `IsOverestimateInit` and `0 ≤ x 0 i` on `S`, then `sourceDist G w S i ≤ x t i` for
every vertex `i : V` and every `t ∈ Set.Ico 0 b`. -/
theorem sourceDist_le_of_isOverestimateInit_Ico [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {η : ℝ → ℝ} {x : ℝ → V → ℝ} {b : ℝ}
    (hx_cont : ContinuousOn x (Set.Ico 0 b))
    (hη : ∀ t ∈ Set.Ico 0 b, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ico 0 b, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    (hS : ∀ i ∈ S, 0 ≤ x 0 i) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : t ∈ Set.Ico 0 b) (i : V) :
    sourceDist G w S i ≤ x t i := by
  have hv0 := vMinus_errorVec_eq_zero_of_isOverestimateInit_Ico hG hx_cont hη hx_deriv hS hx₀ ht
  have he := (vMinus_eq_zero_iff _).mp hv0 i
  simp only [errorVec_apply, sub_nonneg] at he
  exact he

/-- Persistent overestimate invariance on `Set.Ici 0` (Lemma 4): if `x 0`
satisfies `IsOverestimateInit` and `0 ≤ x 0 i` on `S`, then `sourceDist G w S i ≤ x t i` for every
vertex `i : V` and every `t ∈ Set.Ici 0`. -/
theorem sourceDist_le_of_isOverestimateInit_Ici [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {η : ℝ → ℝ} {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hη : ∀ t ∈ Set.Ici 0, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    (hS : ∀ i ∈ S, 0 ≤ x 0 i) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : t ∈ Set.Ici 0) (i : V) :
    sourceDist G w S i ≤ x t i :=
  sourceDist_le_of_isOverestimateInit_Ico hG (hx_cont.mono Set.Ico_subset_Ici_self)
    (fun s hs ↦ hη s hs.1) (fun s hs ↦ hx_deriv s hs.1) hS hx₀ ⟨ht, lt_add_one t⟩ i

/-- Uniform upper error envelope bound on `Set.Ico 0 b`: for every `t ∈ Set.Ico 0 b` and every
`i : V`, `errorVec G w S (x t) i ≤ vPlus (errorVec G w S (x 0))`. -/
theorem le_vPlus_zero_of_Ico [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {b : ℝ}
    (hx_cont : ContinuousOn x (Set.Ico 0 b))
    (hη : ∀ t ∈ Set.Ico 0 b, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ico 0 b, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 b) (i : V) :
    errorVec G w S (x t) i ≤ vPlus (errorVec G w S (x 0)) := by
  have hanti := antitoneOn_vPlus_Ico hG hx_cont hη hx_deriv
  have h0 : (0 : ℝ) ∈ Set.Ico 0 b := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
  exact (le_vPlus _ i).trans (hanti h0 ht ht.1)

/-- Uniform upper error envelope bound on `Set.Ici 0`: for every `t ∈ Set.Ici 0` and every
`i : V`, `errorVec G w S (x t) i ≤ vPlus (errorVec G w S (x 0))`. -/
theorem le_vPlus_zero_of_Ici [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ → ℝ} {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hη : ∀ t ∈ Set.Ici 0, 0 ≤ η t)
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) (i : V) :
    errorVec G w S (x t) i ≤ vPlus (errorVec G w S (x 0)) :=
  le_vPlus_zero_of_Ico hG (hx_cont.mono Set.Ico_subset_Ici_self)
    (fun s hs ↦ hη s hs.1) (fun s hs ↦ hx_deriv s hs.1) ⟨ht, lt_add_one t⟩ i

end RightDerivativeAndAntitonicity

end Papers.arxiv_2405_08599
