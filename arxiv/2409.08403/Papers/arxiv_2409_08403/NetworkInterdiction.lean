module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08403.Formulation
public import TauCeti.Combinatorics.Network.Nonnegative
public import TauCeti.Combinatorics.Network.ReturnArrow


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stochastic Network Interdiction and McCormick Exactness

This module formalizes the stochastic maximum-flow network interdiction test problem, cut-dual
and penalized recourse relaxations, interdiction feasible set, state probability law, and McCormick
binary product linearization benchmark from Hugh Medal and Samuel Affar, *A Successive Refinement
for Solving Stochastic Programs with Decision-Dependent Random Capacities* (`arXiv:2409.08403`),
proved under standard Lean axioms (grid benchmarks are formalized in `GridBenchmarks`):

1. **Interdiction network & flow orientation (`InterdictionNetwork`, `InterdictionNetwork.tauCap`,
   `InterdictionNetwork.maxFlowVal`)**: post-interdiction capacities `u_k (1 - \xi_k)` bridged to
   `TauCeti.NonnegFlow` and closed via `TauCeti.ReturnHom.extend` into circulations carrying
   `f.val` on `(t, s)`.
2. **Cut dual, LP duality, concavity & penalized recourse (`InterdictionNetwork.IsCutDualFeasible`,
   `InterdictionNetwork.cutDualObj`, `InterdictionNetwork.cutDualInfVal`,
   `InterdictionNetwork.penalizedMaxFlowVal`)**: weak and strong max-flow/min-cut LP duality and
   attainment, concavity of `cutDualInfVal`/`maxFlowVal`, convexity of the corrected penalized
   objective `y_{ts} - \sum_k \xi_k y_k`, unit-cube domination, and binary exactness.
3. **Interdiction feasible set, state law & McCormick envelopes (`interdictFeasible`,
   `interdictionStateProb`, `IsMcCormickMem`)**: one-hot budget constraints, failure probability
   weights `f_k(\kappa; \ell)` (extended quietly to `\ell = 0, a_k > 0` per line 533), and binary
   exactness of sequential McCormick envelopes.

## Main declarations

- `InterdictionNetwork`, `InterdictionNetwork.Arrow`, `InterdictionNetwork.mkArrow`, `arrowVal`,
  `InterdictionNetwork.tauCap`, `InterdictionNetwork.maxFlowVal`, `isCirculation_extend_flow`,
  `outflow_sub_inflow_eq`, `nonnegFlow_iff_outflow_sub_inflow`.
- `InterdictionNetwork.IsCutDualFeasible`, `InterdictionNetwork.cutDualObj`,
  `InterdictionNetwork.cutDualInfVal`, `cut_potential_dualFeasible`,
  `InterdictionNetwork.weak_duality_flow_cutDual`,
  `InterdictionNetwork.maxFlowVal_eq_cutDualInfVal`,
  `InterdictionNetwork.exists_optimal_flow_and_cutDual`,
  `InterdictionNetwork.concaveOn_cutDualInfVal`, `InterdictionNetwork.concaveOn_maxFlowVal`,
  `InterdictionNetwork.penalizedMaxFlowVal`, `bddAbove_penalizedSet`, `nonempty_penalizedSet`,
  `InterdictionNetwork.convexOn_penalizedMaxFlowVal`,
  `InterdictionNetwork.penalizedMaxFlowVal_le_maxFlowVal`,
  `InterdictionNetwork.penalizedMaxFlowVal_eq_maxFlowVal`.
- `interdictFeasible`, `interdictFeasible_iff_isOneHotBinary`, `finite_interdictFeasible`,
  `interdictFeasible_zero`, `interdictionStateProb`, `isProbWeights_interdictionStateProb`,
  `IsMcCormickMem`, `mcCormick_eq_mul_of_binary`, `mcCormick_continuous_product_exact`,
  `mcCormick_product_exact`, `existsUnique_mcCormick_product`,
  `exists_mcCormick_fractional_not_exact`.

## Source correspondence

Corresponds to `ArXiV.tex`:
- Section 6.1 (`\label{snip}`, lines 474–534): `\eqref{mod:innterdiction first-stage}`,
  `\eqref{mod:max-flow-recourse}`–`\eqref{mod:max-flow-penalty-recourse}`, `\eqref{state-prob-fn}`.
- Section 6.2 (`\label{benchmark}`, lines 555–557): sequential bilinear McCormick envelopes.

## Formalization Notes

In `ArXiV.tex` (Section 6.1):
1. Flow conservation `\eqref{flow-conserve}` (lines 486, 490) defines `A_i^+` and `A_i^-` as the
   forward and reverse stars of node `i` (making `\sum_{k \in A_i^+} y_k - \sum_{k \in A_i^-} y_k`
   outflow minus inflow) while setting `\delta(s) = -y_{ts}` and `\delta(t) = y_{ts}` (the
   inflow-minus-outflow sign). On networks with no incoming arcs at `s` and no outgoing arcs at `t`
   (such as the grid networks in `GridBenchmarks`), this forces `y_{ts} = 0`, whereas the dual
   `\eqref{mod:max-flow-recourse-dual}` uses the standard outflow-minus-inflow sign (`+y_{ts}` at
   `s`, `-y_{ts}` at `t`), matching `TauCeti.Flow` and `TauCeti.ReturnHom.isCirculation_extend_iff`.
2. The penalized max-flow objective `\eqref{mod:max-flow-penalty-recourse}` (line 517) writes
   `y_{ts} - \sum_{k \in A} (1 - \xi_k) y_k` rather than `y_{ts} - \sum_{k \in A} \xi_k y_k`,
   leaving failed arcs (`\xi_k = 1`) unpenalized and penalizing active arcs instead; the corrected
   formulation is convex on `ℝ^A`, lower-bounds `maxFlowVal` on `[0, 1]^A`, and agrees on
   `{0, 1}^A`.
3. Note also that max-flow recourse `\Theta(\xi)` is concave in `\xi` (giving an upper bound under
   Jensen's inequality), while corrected `\tilde{\Theta}(\xi)` is convex in `\xi` (giving a lower
   bound under Jensen's inequality), reversing the bound labels in `\eqref{mod:interdict-epi}` and
   lines 502–514.
-/

@[expose] public section

namespace Papers.arxiv_2409_08403

/-! ### 1. Interdiction network, TauCeti flow bridge, and return-arc circulation -/

section NetworkAndFlowBridge

/-- Directed network `(V, A)` with source `s`, sink `t` (`s ≠ t`), and capacities `cap ≥ 0`. -/
@[ext] structure InterdictionNetwork (V A : Type*) where
  /-- Source vertex of each arc. -/
  src : A → V
  /-- Target vertex of each arc. -/
  dst : A → V
  /-- Global source vertex. -/
  s : V
  /-- Global sink vertex. -/
  t : V
  hst : s ≠ t
  /-- Nominal nonnegative arc capacity. -/
  cap : A → ℝ
  cap_nonneg : ∀ k : A, 0 ≤ cap k

/-- Arrow family `G.Arrow u v` of arcs `k : A` directed from `u` to `v`. -/
def InterdictionNetwork.Arrow {V A : Type*} (G : InterdictionNetwork V A) (u v : V) : Type _ :=
  {k : A // G.src k = u ∧ G.dst k = v}

/-- Finite type instance on `G.Arrow u v` inherited from `[Fintype A]`. -/
noncomputable instance InterdictionNetwork.instFintypeArrow {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (u v : V) : Fintype (G.Arrow u v) := by
  classical
  exact inferInstanceAs (Fintype {k : A // G.src k = u ∧ G.dst k = v})

/-- Canonical arrow element associated with an arc `k : A`. -/
def InterdictionNetwork.mkArrow {V A : Type*} (G : InterdictionNetwork V A) (k : A) :
    G.Arrow (G.src k) (G.dst k) := ⟨k, rfl, rfl⟩

lemma InterdictionNetwork.mkArrow_coe {V A : Type*} (G : InterdictionNetwork V A) (k : A) :
    (G.mkArrow k).1 = k := rfl

/-- Bijection identifying `(Σ u v : V, G.Arrow u v)` with `A`. -/
def InterdictionNetwork.sigmaArrowEquiv {V A : Type*} (G : InterdictionNetwork V A) :
    (Σ u v : V, G.Arrow u v) ≃ A where
  toFun e := e.2.2.1
  invFun k := ⟨G.src k, G.dst k, G.mkArrow k⟩
  left_inv e := by rcases e with ⟨u, v, ⟨k, hk1, hk2⟩⟩; subst hk1 hk2; rfl
  right_inv _ := rfl

/-- Bijection between incoming arrows to `v` and `{k : A // G.dst k = v}`. -/
def InterdictionNetwork.inArrowEquiv {V A : Type*} (G : InterdictionNetwork V A) (v : V) :
    (Σ u : V, G.Arrow u v) ≃ {k : A // G.dst k = v} where
  toFun e := ⟨e.2.1, e.2.2.2⟩
  invFun k := ⟨G.src k.1, ⟨k.1, rfl, k.2⟩⟩
  left_inv e := by rcases e with ⟨u, ⟨k, hk1, hk2⟩⟩; subst hk1; rfl
  right_inv _ := rfl

/-- Bijection between outgoing arrows from `v` and `{k : A // G.src k = v}`. -/
def InterdictionNetwork.outArrowEquiv {V A : Type*} (G : InterdictionNetwork V A) (v : V) :
    (Σ w : V, G.Arrow v w) ≃ {k : A // G.src k = v} where
  toFun e := ⟨e.2.1, e.2.2.1⟩
  invFun k := ⟨G.dst k.1, ⟨k.1, k.2, rfl⟩⟩
  left_inv e := by rcases e with ⟨w, ⟨k, hk1, hk2⟩⟩; subst hk2; rfl
  right_inv _ := rfl

/-- Flow value carried on arc `k : A` by a `TauCeti.Flow` on `G.Arrow`. -/
def arrowVal {V A : Type*} [Fintype V] [Fintype A] {G : InterdictionNetwork V A}
    {cap : TauCeti.Assignment G.Arrow ℝ} (f : TauCeti.Flow cap G.s G.t) (k : A) : ℝ :=
  f.toFun (G.mkArrow k)

lemma arrowVal_def {V A : Type*} [Fintype V] [Fintype A] {G : InterdictionNetwork V A}
    {cap : TauCeti.Assignment G.Arrow ℝ} (f : TauCeti.Flow cap G.s G.t) (k : A) :
    arrowVal f k = f.toFun (G.mkArrow k) := rfl

theorem arrowVal_nonneg {V A : Type*} [Fintype V] [Fintype A] {G : InterdictionNetwork V A}
    {cap : TauCeti.Assignment G.Arrow ℝ} (f : TauCeti.Flow cap G.s G.t) (k : A) :
    0 ≤ arrowVal f k := f.nonneg (G.mkArrow k)

theorem arrowVal_le_cap {V A : Type*} [Fintype V] [Fintype A] {G : InterdictionNetwork V A}
    {cap : TauCeti.Assignment G.Arrow ℝ} (f : TauCeti.Flow cap G.s G.t) (k : A) :
    arrowVal f k ≤ cap (G.mkArrow k) := f.le_upper (G.mkArrow k)

/-- Summing a `TauCeti.Assignment` over all `(u, v)` and arrows `G.Arrow u v` equals summing over
`k : A`. -/
theorem InterdictionNetwork.sum_sigmaArrow_eq_sum {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (g : TauCeti.Assignment G.Arrow ℝ) :
    (∑ u : V, ∑ v : V, ∑ e : G.Arrow u v, g e) = ∑ k : A, g (G.mkArrow k) := by
  have h1 : (∑ u : V, ∑ v : V, ∑ e : G.Arrow u v, g e) =
      ∑ e : (Σ u v : V, G.Arrow u v), g e.2.2 := by simp only [Fintype.sum_sigma]
  rw [h1]
  exact Fintype.sum_equiv G.sigmaArrowEquiv _ _ fun ⟨u, v, ⟨k, hk1, hk2⟩⟩ ↦ by
    subst hk1 hk2; rfl

/-- Total flow entering vertex `v` expressed as a filtered sum over `k : A`. -/
theorem InterdictionNetwork.sum_inArrows_eq_filter {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (G : InterdictionNetwork V A) (g : TauCeti.Assignment G.Arrow ℝ) (v : V) :
    (∑ u : V, ∑ e : G.Arrow u v, g e) = ∑ k : A, if G.dst k = v then g (G.mkArrow k) else 0 := by
  rw [← Fintype.sum_sigma (f := fun e : Σ u : V, G.Arrow u v ↦ g e.2)]
  have h1 : (∑ e : (Σ u : V, G.Arrow u v), g e.2) =
      ∑ k : {k : A // G.dst k = v}, g (G.mkArrow k.1) :=
    Fintype.sum_equiv (G.inArrowEquiv v) _ _ fun ⟨u, ⟨k, hk1, hk2⟩⟩ ↦ by subst hk1 hk2; rfl
  rw [h1, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun k : A ↦ G.dst k = v) (by simp)
    fun k ↦ g (G.mkArrow k)).symm

/-- Total flow leaving vertex `v` expressed as a filtered sum over `k : A`. -/
theorem InterdictionNetwork.sum_outArrows_eq_filter {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (G : InterdictionNetwork V A) (g : TauCeti.Assignment G.Arrow ℝ) (v : V) :
    (∑ w : V, ∑ e : G.Arrow v w, g e) = ∑ k : A, if G.src k = v then g (G.mkArrow k) else 0 := by
  rw [← Fintype.sum_sigma (f := fun e : Σ w : V, G.Arrow v w ↦ g e.2)]
  have h1 : (∑ e : (Σ w : V, G.Arrow v w), g e.2) =
      ∑ k : {k : A // G.src k = v}, g (G.mkArrow k.1) :=
    Fintype.sum_equiv (G.outArrowEquiv v) _ _ fun ⟨w, ⟨k, hk1, hk2⟩⟩ ↦ by subst hk1 hk2; rfl
  rw [h1, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun k : A ↦ G.src k = v) (by simp)
    fun k ↦ g (G.mkArrow k)).symm

/-- Post-interdiction nonnegative capacity assignment `e ↦ u_{e.1} (1 - \xi_{e.1})` on `G.Arrow`. -/
def InterdictionNetwork.tauCap {V A : Type*} (G : InterdictionNetwork V A) (ξ : A → ℝ)
    (hξ : ∀ k : A, ξ k ≤ 1) : TauCeti.Assignment G.Arrow (Nonneg ℝ) :=
  fun _ _ e ↦ ⟨G.cap e.1 * (1 - ξ e.1), mul_nonneg (G.cap_nonneg e.1) (sub_nonneg.mpr (hξ e.1))⟩

lemma InterdictionNetwork.tauCap_def {V A : Type*} (G : InterdictionNetwork V A) (ξ : A → ℝ)
    (hξ : ∀ k : A, ξ k ≤ 1) {u v : V} (e : G.Arrow u v) :
    (G.tauCap ξ hξ e : ℝ) = G.cap e.1 * (1 - ξ e.1) := rfl

@[simp, grind =] lemma InterdictionNetwork.tauCap_apply {V A : Type*} (G : InterdictionNetwork V A)
    (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) {u v : V} (e : G.Arrow u v) :
    (G.tauCap ξ hξ e : ℝ) = G.cap e.1 * (1 - ξ e.1) := rfl

/-- Adjoining the return arc `(t, s)` carrying flow value `f.val` turns any `TauCeti.NonnegFlow`
on `G.Arrow` into a `TauCeti.IsCirculation`. -/
theorem isCirculation_extend_flow {V A : Type*} [Fintype V] [Fintype A]
    {G : InterdictionNetwork V A} {ξ : A → ℝ} {hξ : ∀ k : A, ξ k ≤ 1}
    (f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t) :
    TauCeti.IsCirculation (TauCeti.ReturnHom.extend (s := G.s) (t := G.t) f.toFun f.val) :=
  (TauCeti.ReturnHom.isCirculation_extend_iff G.hst f.toFun f.val).mpr
    ⟨f.conserve, f.val_def.symm⟩

/-- Standard outflow-minus-inflow balance on `G`: net outflow equals `f.val` at `G.s`, `-f.val` at
`G.t`, and `0` at all intermediate vertices. -/
theorem outflow_sub_inflow_eq {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    {G : InterdictionNetwork V A} {cap : TauCeti.Assignment G.Arrow ℝ}
    (f : TauCeti.Flow cap G.s G.t) (i : V) :
    (∑ k : A, if G.src k = i then arrowVal f k else 0) -
        (∑ k : A, if G.dst k = i then arrowVal f k else 0) =
      (if i = G.s then f.val else 0) - (if i = G.t then f.val else 0) := by
  have hEx : TauCeti.excessAt f.toFun i =
      (∑ k : A, if G.dst k = i then arrowVal f k else 0) -
        (∑ k : A, if G.src k = i then arrowVal f k else 0) := by
    rw [TauCeti.excessAt_def, G.sum_inArrows_eq_filter f.toFun i,
      G.sum_outArrows_eq_filter f.toFun i]; rfl
  have hExVal : TauCeti.excessAt f.toFun i =
      (if i = G.t then f.val else 0) - (if i = G.s then f.val else 0) := by
    simpa [Pi.sub_apply, Pi.single_apply] using congrFun f.excessAt_eq_single_sub_single i
  linarith

/-- Equivalence between single-index arc flows `(y, y_ts)` satisfying standard outflow-minus-inflow
conservation and `0 ≤ y_k ≤ u_k (1 - \xi_k)` and `TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t`. -/
theorem nonnegFlow_iff_outflow_sub_inflow {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1)
    (y : A → ℝ) (yts : ℝ) :
    (0 ≤ yts ∧ (∀ k : A, 0 ≤ y k ∧ y k ≤ G.cap k * (1 - ξ k)) ∧
      ∀ i : V,
        (∑ k : A, if G.src k = i then y k else 0) -
          (∑ k : A, if G.dst k = i then y k else 0) =
          (if i = G.s then yts else 0) - (if i = G.t then yts else 0)) ↔
    ∃ f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t,
      f.val = yts ∧ ∀ k : A, arrowVal f k = y k := by
  constructor
  · rintro ⟨hyts, hyCap, hBal⟩
    let toFun : TauCeti.Assignment G.Arrow ℝ := fun _ _ e ↦ y e.1
    have hEx : ∀ i : V, TauCeti.excessAt toFun i =
        (if i = G.t then yts else 0) - (if i = G.s then yts else 0) := by
      intro i
      rw [TauCeti.excessAt_def, G.sum_inArrows_eq_filter toFun i,
        G.sum_outArrows_eq_filter toFun i]
      have hi := hBal i
      simpa only [toFun, InterdictionNetwork.mkArrow_coe] using by linarith
    refine ⟨{
      toFun := toFun
      mem_Icc := ⟨fun _ _ e ↦ (hyCap e.1).1, fun _ _ e ↦ (hyCap e.1).2⟩
      conserve := fun i his hit ↦ by simp [hEx i, his, hit]
      excessAt_sink_nonneg := by simp [hEx G.t, G.hst.symm, hyts] }, ?_, fun _ ↦ rfl⟩
    simp [TauCeti.BoundedFlow.val_def, hEx G.t, G.hst.symm]
  · rintro ⟨f, rfl, hf⟩
    refine ⟨f.val_nonneg, fun k ↦ ?_, fun i ↦ ?_⟩
    · rw [← hf k]; exact ⟨arrowVal_nonneg f k, arrowVal_le_cap f k⟩
    · simpa only [hf] using outflow_sub_inflow_eq f i

/-- Maximum `s`-to-`t` flow value `\Theta(\xi)` of `G` under interdiction vector `\xi ≤ 1`. -/
noncomputable def InterdictionNetwork.maxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) : ℝ :=
  sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t, f.val = v}

lemma InterdictionNetwork.maxFlowVal_def {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) :
    G.maxFlowVal ξ hξ =
      sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t, f.val = v} := rfl

@[simp, grind =] lemma InterdictionNetwork.maxFlowVal_apply {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) :
    G.maxFlowVal ξ hξ =
      sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t, f.val = v} := rfl

end NetworkAndFlowBridge

/-! ### 2. Cut dual, weak and strong LP duality, concavity, and penalized recourse -/

section CutDualAndPenalized

/-- Dual feasibility predicate for the minimum-cut LP dual of network interdiction. -/
def InterdictionNetwork.IsCutDualFeasible {V A : Type*} (G : InterdictionNetwork V A)
    (α : V → ℝ) (β : A → ℝ) : Prop :=
  (∀ k : A, α (G.src k) - α (G.dst k) + β k ≥ 0) ∧
    (∀ k : A, 0 ≤ β k ∧ β k ≤ 1) ∧ α G.s = 0 ∧ α G.t = 1

lemma InterdictionNetwork.isCutDualFeasible_def {V A : Type*} (G : InterdictionNetwork V A)
    (α : V → ℝ) (β : A → ℝ) :
    G.IsCutDualFeasible α β = ((∀ k : A, α (G.src k) - α (G.dst k) + β k ≥ 0) ∧
      (∀ k : A, 0 ≤ β k ∧ β k ≤ 1) ∧ α G.s = 0 ∧ α G.t = 1) := rfl

@[simp, grind =] lemma InterdictionNetwork.isCutDualFeasible_iff {V A : Type*}
    {G : InterdictionNetwork V A} {α : V → ℝ} {β : A → ℝ} :
    G.IsCutDualFeasible α β ↔ ((∀ k : A, α (G.src k) - α (G.dst k) + β k ≥ 0) ∧
      (∀ k : A, 0 ≤ β k ∧ β k ≤ 1) ∧ α G.s = 0 ∧ α G.t = 1) := .rfl

theorem InterdictionNetwork.IsCutDualFeasible.reducedCost {V A : Type*}
    {G : InterdictionNetwork V A} {α : V → ℝ} {β : A → ℝ}
    (h : G.IsCutDualFeasible α β) (k : A) : α (G.src k) - α (G.dst k) + β k ≥ 0 := h.1 k

theorem InterdictionNetwork.IsCutDualFeasible.nonneg {V A : Type*} {G : InterdictionNetwork V A}
    {α : V → ℝ} {β : A → ℝ} (h : G.IsCutDualFeasible α β) (k : A) : 0 ≤ β k := (h.2.1 k).1

theorem InterdictionNetwork.IsCutDualFeasible.le_one {V A : Type*} {G : InterdictionNetwork V A}
    {α : V → ℝ} {β : A → ℝ} (h : G.IsCutDualFeasible α β) (k : A) : β k ≤ 1 := (h.2.1 k).2

theorem InterdictionNetwork.IsCutDualFeasible.alpha_s {V A : Type*} {G : InterdictionNetwork V A}
    {α : V → ℝ} {β : A → ℝ} (h : G.IsCutDualFeasible α β) : α G.s = 0 := h.2.2.1

theorem InterdictionNetwork.IsCutDualFeasible.alpha_t {V A : Type*} {G : InterdictionNetwork V A}
    {α : V → ℝ} {β : A → ℝ} (h : G.IsCutDualFeasible α β) : α G.t = 1 := h.2.2.2

/-- Every interdiction network admits a canonical dual-feasible pair (`\beta_k = 1`). -/
theorem InterdictionNetwork.exists_isCutDualFeasible {V A : Type*}
    (G : InterdictionNetwork V A) : ∃ α β, G.IsCutDualFeasible α β := by
  classical
  refine ⟨fun v ↦ if v = G.s then 0 else 1, fun _ ↦ 1, fun k ↦ ?_,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp, by simp [G.hst.symm]⟩
  dsimp only; split_ifs <;> norm_num

/-- Objective `\sum_{k \in A} u_k (1 - \xi_k) \beta_k` of the cut dual LP. -/
def InterdictionNetwork.cutDualObj {V A : Type*} [Fintype A] (G : InterdictionNetwork V A)
    (ξ : A → ℝ) (β : A → ℝ) : ℝ := ∑ k : A, G.cap k * (1 - ξ k) * β k

lemma InterdictionNetwork.cutDualObj_def {V A : Type*} [Fintype A] (G : InterdictionNetwork V A)
    (ξ : A → ℝ) (β : A → ℝ) : G.cutDualObj ξ β = ∑ k : A, G.cap k * (1 - ξ k) * β k := rfl

@[simp, grind =] lemma InterdictionNetwork.cutDualObj_apply {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (β : A → ℝ) :
    G.cutDualObj ξ β = ∑ k : A, G.cap k * (1 - ξ k) * β k := rfl

private theorem flow_val_mul_potential_diff {V A : Type*} [Fintype V] [Fintype A]
    {G : InterdictionNetwork V A} {cap : TauCeti.Assignment G.Arrow ℝ}
    (f : TauCeti.Flow cap G.s G.t) (α : V → ℝ) :
    f.val * (α G.t - α G.s) = ∑ k : A, (α (G.dst k) - α (G.src k)) * arrowVal f k := by
  classical
  have h1 : f.val * (α G.t - α G.s) = ∑ v : V, α v * TauCeti.excessAt f.toFun v := by
    have hEx : ∀ v : V, α v * TauCeti.excessAt f.toFun v =
        (if v = G.t then α G.t * f.val else 0) - (if v = G.s then α G.s * f.val else 0) := by
      intro v
      have hv := congrFun f.excessAt_eq_single_sub_single v
      simp only [Pi.sub_apply, Pi.single_apply] at hv; rw [hv]
      by_cases hvt : v = G.t <;> by_cases hvs : v = G.s <;> simp [hvt, hvs, G.hst, G.hst.symm]
    simp only [hEx, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have h2 : ∑ v : V, α v * TauCeti.excessAt f.toFun v =
      ∑ k : A, (α (G.dst k) - α (G.src k)) * arrowVal f k := by
    simp only [TauCeti.excessAt_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hIn : (∑ v : V, ∑ w : V, ∑ e : G.Arrow w v, α v * f.toFun e) =
        ∑ k : A, α (G.dst k) * arrowVal f k := by
      rw [Finset.sum_comm]
      exact (G.sum_sigmaArrow_eq_sum (fun u v (e : G.Arrow u v) ↦ α v * f.toFun e)).trans
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
    have hOut : (∑ v : V, ∑ w : V, ∑ e : G.Arrow v w, α v * f.toFun e) =
        ∑ k : A, α (G.src k) * arrowVal f k :=
      (G.sum_sigmaArrow_eq_sum (fun u _ (e : G.Arrow u _) ↦ α u * f.toFun e)).trans
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hIn, hOut, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact h1.trans h2

/-- **Weak LP Duality**: any `TauCeti.NonnegFlow` value is at most any cut-dual objective. -/
theorem InterdictionNetwork.weak_duality_flow_cutDual {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) {ξ : A → ℝ} (hξ : ∀ k : A, ξ k ≤ 1)
    (f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t)
    {α : V → ℝ} {β : A → ℝ} (hdual : G.IsCutDualFeasible α β) :
    f.val ≤ G.cutDualObj ξ β := by
  have hVal : f.val = ∑ k : A, (α (G.dst k) - α (G.src k)) * arrowVal f k := by
    have h := flow_val_mul_potential_diff f α
    rwa [hdual.alpha_t, hdual.alpha_s, sub_zero, mul_one] at h
  rw [hVal, G.cutDualObj_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hrc : α (G.dst k) - α (G.src k) ≤ β k := by linarith [hdual.reducedCost k]
  calc (α (G.dst k) - α (G.src k)) * arrowVal f k
      ≤ β k * arrowVal f k := mul_le_mul_of_nonneg_right hrc (arrowVal_nonneg f k)
    _ ≤ β k * (G.cap k * (1 - ξ k)) :=
        mul_le_mul_of_nonneg_left (arrowVal_le_cap f k) (hdual.nonneg k)
    _ = G.cap k * (1 - ξ k) * β k := by ring

/-- Boundedness above of feasible flow values for `G.tauCap ξ hξ`. -/
theorem InterdictionNetwork.bddAbove_flowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) :
    BddAbove {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t, f.val = v} := by
  obtain ⟨α, β, hdual⟩ := G.exists_isCutDualFeasible
  exact ⟨G.cutDualObj ξ β, by rintro _ ⟨f, rfl⟩; exact G.weak_duality_flow_cutDual hξ f hdual⟩

/-- Any feasible flow value lower-bounds `G.maxFlowVal ξ hξ`. -/
theorem InterdictionNetwork.flow_val_le_maxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) {ξ : A → ℝ} (hξ : ∀ k : A, ξ k ≤ 1)
    (f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t) : f.val ≤ G.maxFlowVal ξ hξ :=
  le_csSup (G.bddAbove_flowVal ξ hξ) ⟨f, rfl⟩

/-- Nonnegativity of `G.maxFlowVal ξ hξ`. -/
theorem InterdictionNetwork.maxFlowVal_nonneg {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) :
    0 ≤ G.maxFlowVal ξ hξ := by
  let f0 : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t :=
    TauCeti.Flow.zero (fun _ _ e ↦ (G.tauCap ξ hξ e).2)
  exact (TauCeti.Flow.val_zero _ : f0.val = 0) ▸ G.flow_val_le_maxFlowVal hξ f0

/-- Optimal value of the cut dual LP `\inf \{ G.\mathrm{cutDualObj}\;\xi\;\beta \mid \exists \alpha,
G.\mathrm{IsCutDualFeasible}\;\alpha\;\beta \}`. -/
noncomputable def InterdictionNetwork.cutDualInfVal {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) : ℝ :=
  sInf ((G.cutDualObj ξ ·) '' {β : A → ℝ | ∃ α : V → ℝ, G.IsCutDualFeasible α β})

lemma InterdictionNetwork.cutDualInfVal_def {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    G.cutDualInfVal ξ =
      sInf ((G.cutDualObj ξ ·) '' {β : A → ℝ | ∃ α : V → ℝ, G.IsCutDualFeasible α β}) := rfl

@[simp, grind =] lemma InterdictionNetwork.cutDualInfVal_apply {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    G.cutDualInfVal ξ =
      sInf ((G.cutDualObj ξ ·) '' {β : A → ℝ | ∃ α : V → ℝ, G.IsCutDualFeasible α β}) := rfl

/-- Boundedness below of the cut dual objective over all dual-feasible `(α, β)`. -/
theorem InterdictionNetwork.bddBelow_cutDualObj {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    BddBelow ((G.cutDualObj ξ ·) '' {β : A → ℝ | ∃ α : V → ℝ, G.IsCutDualFeasible α β}) := by
  refine ⟨-∑ k : A, |G.cap k * (1 - ξ k)|, ?_⟩
  rintro _ ⟨β, ⟨α, hdual⟩, rfl⟩; dsimp only; rw [G.cutDualObj_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : |G.cap k * (1 - ξ k) * β k| ≤ |G.cap k * (1 - ξ k)| := by
    rw [abs_mul, abs_of_nonneg (hdual.nonneg k)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hdual.le_one k)
  exact (neg_le_neg h1).trans (neg_abs_le _)

/-- Any cut-dual feasible `(α, β)` upper-bounds `G.cutDualInfVal ξ`. -/
theorem InterdictionNetwork.cutDualInfVal_le {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) {α : V → ℝ} {β : A → ℝ}
    (hdual : G.IsCutDualFeasible α β) : G.cutDualInfVal ξ ≤ G.cutDualObj ξ β :=
  csInf_le (G.bddBelow_cutDualObj ξ) ⟨β, ⟨α, hdual⟩, rfl⟩

/-- Any uniform lower bound on `G.cutDualObj ξ` across dual-feasible pairs lower-bounds
`G.cutDualInfVal ξ`. -/
theorem InterdictionNetwork.le_cutDualInfVal {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) {δ : ℝ}
    (h : ∀ α β, G.IsCutDualFeasible α β → δ ≤ G.cutDualObj ξ β) : δ ≤ G.cutDualInfVal ξ := by
  obtain ⟨α₀, β₀, hdual₀⟩ := G.exists_isCutDualFeasible
  exact le_csInf ⟨G.cutDualObj ξ β₀, β₀, ⟨α₀, hdual₀⟩, rfl⟩ (by
    rintro _ ⟨β, ⟨α, hdual⟩, rfl⟩; exact h α β hdual)

/-- Every `s`-`t` vertex cut `S` (`G.s ∈ S`, `G.t ∉ S`) induces a cut-dual feasible pair
`(α, β)` via indicator potentials and forward cut-arc indicators. -/
lemma cut_potential_dualFeasible {V A : Type*} [DecidableEq V]
    (G : InterdictionNetwork V A) {S : Finset V} (hs : G.s ∈ S) (ht : G.t ∉ S) :
    G.IsCutDualFeasible (fun v ↦ if v ∈ S then 0 else 1)
      (fun k ↦ if G.src k ∈ S ∧ G.dst k ∉ S then 1 else 0) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, by simp [hs], by simp [ht]⟩
  · dsimp only; by_cases hs' : G.src k ∈ S <;> by_cases hd' : G.dst k ∈ S <;> simp [hs', hd']
  · dsimp only; split_ifs <;> norm_num

private lemma coe_arrowSum_tauCap_eq_cutDualObj {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1)
    (S : Finset V) :
    (↑(TauCeti.arrowSum (G.tauCap ξ hξ) S Sᶜ) : ℝ) =
      G.cutDualObj ξ (fun k ↦ if G.src k ∈ S ∧ G.dst k ∉ S then 1 else 0) := by
  rw [TauCeti.coe_arrowSum_nonneg, TauCeti.arrowSum_eq_sum_ite]
  have hSum := G.sum_sigmaArrow_eq_sum (fun u v (e : G.Arrow u v) ↦
    if u ∈ S ∧ v ∈ Sᶜ then G.cap e.1 * (1 - ξ e.1) else 0)
  refine hSum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [InterdictionNetwork.mkArrow_coe, Finset.mem_compl]; split_ifs <;> ring

/-- **Strong Max-Flow / Min-Cut / LP Duality**: `G.maxFlowVal ξ hξ` equals `G.cutDualInfVal ξ`
for every `ξ ≤ 1`. -/
theorem InterdictionNetwork.maxFlowVal_eq_cutDualInfVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) :
    G.maxFlowVal ξ hξ = G.cutDualInfVal ξ := by
  classical
  obtain ⟨f, S, hs, ht, hEq⟩ := TauCeti.NonnegFlow.exists_val_eq_coe_arrowSum (G.tauCap ξ hξ) G.hst
  have hdual : G.IsCutDualFeasible _ _ := cut_potential_dualFeasible G hs ht
  have hfObj : f.val = G.cutDualObj ξ _ := hEq.trans (coe_arrowSum_tauCap_eq_cutDualObj G ξ hξ S)
  refine le_antisymm ?_ ((G.cutDualInfVal_le ξ hdual).trans (hfObj ▸ G.flow_val_le_maxFlowVal hξ f))
  refine csSup_le ⟨f.val, f, rfl⟩ fun v ⟨f', hv⟩ ↦ ?_
  exact hv ▸ G.le_cutDualInfVal ξ fun α' β' h' ↦ G.weak_duality_flow_cutDual hξ f' h'

/-- **Primal and Dual Attainment**: for every `ξ ≤ 1`, there exist a maximum flow `f` and a
cut-dual feasible pair `(α, β)` attaining `G.maxFlowVal ξ hξ = G.cutDualObj ξ β`. -/
theorem InterdictionNetwork.exists_optimal_flow_and_cutDual {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ : ∀ k : A, ξ k ≤ 1) :
    ∃ (f : TauCeti.NonnegFlow (G.tauCap ξ hξ) G.s G.t) (α : V → ℝ) (β : A → ℝ),
      G.IsCutDualFeasible α β ∧ f.val = G.maxFlowVal ξ hξ ∧
      G.cutDualObj ξ β = G.cutDualInfVal ξ ∧ f.val = G.cutDualObj ξ β := by
  classical
  obtain ⟨f, S, hs, ht, hEq⟩ := TauCeti.NonnegFlow.exists_val_eq_coe_arrowSum (G.tauCap ξ hξ) G.hst
  let α : V → ℝ := fun v ↦ if v ∈ S then 0 else 1
  let β : A → ℝ := fun k ↦ if G.src k ∈ S ∧ G.dst k ∉ S then 1 else 0
  have hdual : G.IsCutDualFeasible α β := cut_potential_dualFeasible G hs ht
  have hfObj : f.val = G.cutDualObj ξ β := hEq.trans (coe_arrowSum_tauCap_eq_cutDualObj G ξ hξ S)
  have hfMax : f.val = G.maxFlowVal ξ hξ :=
    le_antisymm (G.flow_val_le_maxFlowVal hξ f)
      (((G.maxFlowVal_eq_cutDualInfVal ξ hξ).symm ▸ G.cutDualInfVal_le ξ hdual).trans_eq hfObj.symm)
  exact ⟨f, α, β, hdual, hfMax, by rw [← hfObj, hfMax, G.maxFlowVal_eq_cutDualInfVal], hfObj⟩

/-- **Concavity of the Cut Dual Value**: `G.cutDualInfVal` is concave on `ℝ^A`. -/
theorem InterdictionNetwork.concaveOn_cutDualInfVal {V A : Type*} [Fintype A]
    (G : InterdictionNetwork V A) : ConcaveOn ℝ Set.univ G.cutDualInfVal := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  refine G.le_cutDualInfVal (a • ξ₁ + b • ξ₂) fun α β hdual ↦ ?_
  have hAff : G.cutDualObj (a • ξ₁ + b • ξ₂) β =
      a * G.cutDualObj ξ₁ β + b * G.cutDualObj ξ₂ β := by
    simp only [InterdictionNetwork.cutDualObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : 1 - (a * ξ₁ k + b * ξ₂ k) = a * (1 - ξ₁ k) + b * (1 - ξ₂ k) := by
      calc 1 - (a * ξ₁ k + b * ξ₂ k) = (a + b) - (a * ξ₁ k + b * ξ₂ k) := by rw [hab]
        _ = a * (1 - ξ₁ k) + b * (1 - ξ₂ k) := by ring
    rw [h1]; ring
  rw [smul_eq_mul, smul_eq_mul, hAff]
  exact add_le_add (mul_le_mul_of_nonneg_left (G.cutDualInfVal_le ξ₁ hdual) ha)
    (mul_le_mul_of_nonneg_left (G.cutDualInfVal_le ξ₂ hdual) hb)

/-- **Concavity of Maximum Flow Recourse**: `G.maxFlowVal` is concave on `{\xi : A → ℝ | ∀ k,
\xi k ≤ 1}`. -/
theorem InterdictionNetwork.concaveOn_maxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) :
    ConcaveOn ℝ {ξ : A → ℝ | ∀ k : A, ξ k ≤ 1}
      (fun ξ ↦ if h : ∀ k : A, ξ k ≤ 1 then G.maxFlowVal ξ h else 0) := by
  have hConv : Convex ℝ {ξ : A → ℝ | ∀ k : A, ξ k ≤ 1} := by
    intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * ξ₁ k + b * ξ₂ k ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁ k) ha) (mul_le_mul_of_nonneg_left (h₂ k) hb)
      _ = 1 := by linarith
  refine ⟨hConv, fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hComb : ∀ k : A, (a • ξ₁ + b • ξ₂) k ≤ 1 := hConv h₁ h₂ ha hb hab
  have h₁' : ∀ k : A, ξ₁ k ≤ 1 := h₁
  have h₂' : ∀ k : A, ξ₂ k ≤ 1 := h₂
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h₁'), dite_eq_left_of_eq_true (eq_true h₂'),
    dite_eq_left_of_eq_true (eq_true hComb)]
  rw [G.maxFlowVal_eq_cutDualInfVal, G.maxFlowVal_eq_cutDualInfVal,
    G.maxFlowVal_eq_cutDualInfVal]
  exact G.concaveOn_cutDualInfVal.2 (Set.mem_univ ξ₁) (Set.mem_univ ξ₂) ha hb hab

/-- Corrected penalized maximum-flow recourse `\tilde{\Theta}(\xi) = \sup \{ y_{ts} - \sum_{k \in A}
\xi_k y_k : 0 \le y_k \le u_k \}`. -/
noncomputable def InterdictionNetwork.penalizedMaxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
    v = f.val - ∑ k : A, ξ k * arrowVal f k}

lemma InterdictionNetwork.penalizedMaxFlowVal_def {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    G.penalizedMaxFlowVal ξ =
      sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
        v = f.val - ∑ k : A, ξ k * arrowVal f k} := rfl

@[simp, grind =] lemma InterdictionNetwork.penalizedMaxFlowVal_apply {V A : Type*} [Fintype V]
    [Fintype A] (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    G.penalizedMaxFlowVal ξ =
      sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
        v = f.val - ∑ k : A, ξ k * arrowVal f k} := rfl

/-- The penalized max-flow objective set is bounded above for every penalty vector `ξ`. -/
theorem bddAbove_penalizedSet {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    BddAbove {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
      v = f.val - ∑ k : A, ξ k * arrowVal f k} := by
  obtain ⟨α, β, hdual⟩ := G.exists_isCutDualFeasible
  refine ⟨G.cutDualObj 0 β + ∑ k : A, |ξ k| * G.cap k, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hFlow : f.val ≤ G.cutDualObj 0 β :=
    G.weak_duality_flow_cutDual (fun _ ↦ zero_le_one) f hdual
  have hPen : -∑ k : A, ξ k * arrowVal f k ≤ ∑ k : A, |ξ k| * G.cap k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hf0 : 0 ≤ arrowVal f k := arrowVal_nonneg f k
    have hfcap : arrowVal f k ≤ G.cap k := by
      simpa [InterdictionNetwork.mkArrow_coe] using arrowVal_le_cap f k
    have h1 : -(ξ k * arrowVal f k) ≤ |ξ k| * arrowVal f k := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs (ξ k)) hf0
    exact h1.trans (mul_le_mul_of_nonneg_left hfcap (abs_nonneg (ξ k)))
  linarith

/-- The penalized max-flow objective set is nonempty for every penalty vector `ξ`, witnessed by
the zero flow. -/
theorem nonempty_penalizedSet {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
      v = f.val - ∑ k : A, ξ k * arrowVal f k}.Nonempty := by
  let f0 : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t :=
    TauCeti.Flow.zero (fun _ _ e ↦ (G.tauCap 0 (fun _ ↦ zero_le_one) e).2)
  exact ⟨f0.val - ∑ k : A, ξ k * arrowVal f0 k, f0, rfl⟩

/-- Any nominal-capacity flow lower-bounds `G.penalizedMaxFlowVal ξ`. -/
theorem InterdictionNetwork.le_penalizedMaxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ)
    (f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t) :
    f.val - ∑ k : A, ξ k * arrowVal f k ≤ G.penalizedMaxFlowVal ξ :=
  le_csSup (bddAbove_penalizedSet G ξ) ⟨f, rfl⟩

/-- **Convexity of Corrected Penalized Max-Flow**: `G.penalizedMaxFlowVal` is convex on `ℝ^A`. -/
theorem InterdictionNetwork.convexOn_penalizedMaxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) : ConvexOn ℝ Set.univ G.penalizedMaxFlowVal := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  refine csSup_le (nonempty_penalizedSet G (a • ξ₁ + b • ξ₂)) ?_
  rintro _ ⟨f, rfl⟩
  have hAff : f.val - ∑ k : A, (a • ξ₁ + b • ξ₂) k * arrowVal f k =
      a * (f.val - ∑ k : A, ξ₁ k * arrowVal f k) +
        b * (f.val - ∑ k : A, ξ₂ k * arrowVal f k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    have hVal : f.val = a * f.val + b * f.val := by
      calc f.val = (a + b) * f.val := by rw [hab, one_mul]
        _ = a * f.val + b * f.val := by ring
    conv_lhs => rw [hVal]
    have hSum : (∑ k : A, (a * ξ₁ k + b * ξ₂ k) * arrowVal f k) =
        ∑ k : A, (a * (ξ₁ k * arrowVal f k) + b * (ξ₂ k * arrowVal f k)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hSum, Finset.sum_add_distrib]; ring
  rw [smul_eq_mul, smul_eq_mul, hAff]
  exact add_le_add (mul_le_mul_of_nonneg_left (G.le_penalizedMaxFlowVal ξ₁ f) ha)
    (mul_le_mul_of_nonneg_left (G.le_penalizedMaxFlowVal ξ₂ f) hb)

/-- On the unit cube `[0, 1]^A`, the corrected penalized max-flow lower-bounds `G.maxFlowVal`. -/
theorem InterdictionNetwork.penalizedMaxFlowVal_le_maxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) (hξ0 : ∀ k : A, 0 ≤ ξ k)
    (hξ1 : ∀ k : A, ξ k ≤ 1) : G.penalizedMaxFlowVal ξ ≤ G.maxFlowVal ξ hξ1 := by
  classical
  obtain ⟨f₀, S, hs, ht, hS⟩ := TauCeti.NonnegFlow.exists_val_eq_coe_arrowSum (G.tauCap ξ hξ1) G.hst
  let αS : V → ℝ := fun v ↦ if v ∈ S then 0 else 1
  let βS : A → ℝ := fun k ↦ if G.src k ∈ S ∧ G.dst k ∉ S then 1 else 0
  have hdualS : G.IsCutDualFeasible αS βS := cut_potential_dualFeasible G hs ht
  have hfS : f₀.val = G.cutDualObj ξ βS := hS.trans (coe_arrowSum_tauCap_eq_cutDualObj G ξ hξ1 S)
  have hMaxS : G.maxFlowVal ξ hξ1 = G.cutDualObj ξ βS := by
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact le_antisymm (G.cutDualInfVal_le ξ hdualS)
      (hfS ▸ (G.maxFlowVal_eq_cutDualInfVal ξ hξ1) ▸ G.flow_val_le_maxFlowVal hξ1 f₀)
  rw [hMaxS]
  refine csSup_le (nonempty_penalizedSet G ξ) ?_
  rintro _ ⟨f, rfl⟩
  have hVal : f.val = ∑ k : A, (αS (G.dst k) - αS (G.src k)) * arrowVal f k := by
    have h := flow_val_mul_potential_diff f αS
    rwa [hdualS.alpha_t, hdualS.alpha_s, sub_zero, mul_one] at h
  rw [hVal, ← Finset.sum_sub_distrib, G.cutDualObj_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hf0 : 0 ≤ arrowVal f k := arrowVal_nonneg f k
  have hfcap : arrowVal f k ≤ G.cap k := by
    simpa [InterdictionNetwork.mkArrow_coe] using arrowVal_le_cap f k
  by_cases hSrc : G.src k ∈ S <;> by_cases hDst : G.dst k ∈ S
  · simp only [αS, βS, hSrc, hDst, ↓reduceIte, not_true_eq_false, and_false, sub_self,
      zero_mul, zero_sub, mul_zero]
    exact neg_nonpos.mpr (mul_nonneg (hξ0 k) hf0)
  · simp only [αS, βS, hSrc, hDst, ↓reduceIte, not_false_eq_true, and_self, sub_zero, one_mul,
      mul_one]
    have h1 : 0 ≤ 1 - ξ k := sub_nonneg.mpr (hξ1 k)
    calc arrowVal f k - ξ k * arrowVal f k = (1 - ξ k) * arrowVal f k := by ring
      _ ≤ (1 - ξ k) * G.cap k := mul_le_mul_of_nonneg_left hfcap h1
      _ = G.cap k * (1 - ξ k) := by ring
  · simp only [αS, βS, hSrc, hDst, ↓reduceIte, false_and, zero_sub, mul_zero]
    have h2 : 0 ≤ ξ k * arrowVal f k := mul_nonneg (hξ0 k) hf0
    linarith
  · simp only [αS, βS, hSrc, hDst, ↓reduceIte, false_and, sub_self, zero_mul, zero_sub, mul_zero]
    exact neg_nonpos.mpr (mul_nonneg (hξ0 k) hf0)

/-- **Exactness of Corrected Penalized Max-Flow**: for every binary interdiction vector
`\xi : A → \mathrm{Fin}\,2`, `G.penalizedMaxFlowVal` agrees with `G.maxFlowVal`. -/
theorem InterdictionNetwork.penalizedMaxFlowVal_eq_maxFlowVal {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → Fin 2) :
    G.penalizedMaxFlowVal (fun k ↦ (ξ k : ℝ)) =
      G.maxFlowVal (fun k ↦ (ξ k : ℝ)) (fun k ↦ by
        exact_mod_cast Nat.le_of_lt_succ (ξ k).isLt) := by
  let ξR : A → ℝ := fun k ↦ (ξ k : ℝ)
  have hξ0 : ∀ k : A, 0 ≤ ξR k := fun k ↦ Nat.cast_nonneg _
  have hξ1 : ∀ k : A, ξR k ≤ 1 := fun k ↦ by
    dsimp only [ξR]; exact_mod_cast Nat.le_of_lt_succ (ξ k).isLt
  refine le_antisymm (G.penalizedMaxFlowVal_le_maxFlowVal ξR hξ0 hξ1) ?_
  rw [G.maxFlowVal_apply]
  refine csSup_le ?_ ?_
  · let f0 : TauCeti.NonnegFlow (G.tauCap ξR hξ1) G.s G.t :=
      TauCeti.Flow.zero (fun _ _ e ↦ (G.tauCap ξR hξ1 e).2)
    exact ⟨f0.val, f0, rfl⟩
  · rintro _ ⟨f, rfl⟩
    let f' : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t :=
      { toFun := f.toFun
        mem_Icc := ⟨fun _ _ e ↦ f.nonneg e, fun _ _ e ↦ by
          have hle := f.le_upper e
          simp only [InterdictionNetwork.tauCap_apply, TauCeti.Assignment.map_apply] at hle ⊢
          have hSub : 1 - ξR e.1 ≤ 1 - (0 : A → ℝ) e.1 := by
            simp only [Pi.zero_apply, sub_zero, sub_le_self_iff]; exact hξ0 e.1
          exact hle.trans (mul_le_mul_of_nonneg_left hSub (G.cap_nonneg e.1))⟩
        conserve := f.conserve
        excessAt_sink_nonneg := f.excessAt_sink_nonneg }
    have hPen0 : ∑ k : A, ξR k * arrowVal f' k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hlt : (ξ k).1 < 2 := (ξ k).isLt
      rcases (by omega : (ξ k).1 = 0 ∨ (ξ k).1 = 1) with hk | hk
      · simp [ξR, hk]
      · have hle : arrowVal f k ≤ G.cap k * (1 - ξR k) := arrowVal_le_cap f k
        have hk1 : ξR k = 1 := by simp [ξR, hk]
        rw [hk1, sub_self, mul_zero] at hle
        have hf0 : arrowVal f' k = 0 := le_antisymm hle (arrowVal_nonneg f' k)
        simp [hf0]
    have hVal : f'.val = f.val := by rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
    have hLe := G.le_penalizedMaxFlowVal ξR f'
    rw [hVal, hPen0, sub_zero] at hLe
    exact hLe

end CutDualAndPenalized

/-! ### 3. Interdiction feasible set, state probability law, and McCormick exactness -/

section FeasibleStateProbAndMcCormick

/-- Attacker first-stage feasible set `\mathcal{X}`: one-hot binary allocation across levels
`0, \dots, L` with total budget `\sum_{k \in A} \sum_{\ell = 0}^L \ell x_{k \ell} \le b^A L`. -/
def interdictFeasible {A : Type*} [Fintype A] (bA : ℝ) (L : ℕ)
    (x : A → Fin (L + 1) → ℝ) : Prop :=
  (∀ k : A, ∀ l : Fin (L + 1), x k l = 0 ∨ x k l = 1) ∧
    (∀ k : A, ∑ l : Fin (L + 1), x k l = 1) ∧
    ∑ k : A, ∑ l : Fin (L + 1), (l : ℝ) * x k l ≤ bA * (L : ℝ)

lemma interdictFeasible_def {A : Type*} [Fintype A] (bA : ℝ) (L : ℕ) (x : A → Fin (L + 1) → ℝ) :
    interdictFeasible bA L x =
      ((∀ k : A, ∀ l : Fin (L + 1), x k l = 0 ∨ x k l = 1) ∧
        (∀ k : A, ∑ l : Fin (L + 1), x k l = 1) ∧
        ∑ k : A, ∑ l : Fin (L + 1), (l : ℝ) * x k l ≤ bA * (L : ℝ)) := rfl

@[simp, grind =] lemma interdictFeasible_iff {A : Type*} [Fintype A] {bA : ℝ} {L : ℕ}
    {x : A → Fin (L + 1) → ℝ} :
    interdictFeasible bA L x ↔
      (∀ k : A, ∀ l : Fin (L + 1), x k l = 0 ∨ x k l = 1) ∧
        (∀ k : A, ∑ l : Fin (L + 1), x k l = 1) ∧
        ∑ k : A, ∑ l : Fin (L + 1), (l : ℝ) * x k l ≤ bA * (L : ℝ) := .rfl

/-- Equivalence between `interdictFeasible` on `A` and `IsOneHotBinary` transported along
`e : A ≃ Fin n`, together with the budget constraint. -/
theorem interdictFeasible_iff_isOneHotBinary {A : Type*} [Fintype A] {n L : ℕ}
    (e : A ≃ Fin n) (bA : ℝ) (x : A → Fin (L + 1) → ℝ) :
    interdictFeasible bA L x ↔
      IsOneHotBinary (fun i l ↦ x (e.symm i) l) ∧
        ∑ k : A, ∑ l : Fin (L + 1), (l : ℝ) * x k l ≤ bA * (L : ℝ) := by
  simp only [interdictFeasible_iff, isOneHotBinary_iff]
  refine ⟨fun ⟨h01, hsum, hbud⟩ ↦ ⟨⟨fun i l ↦ h01 _ l, fun i ↦ hsum _⟩, hbud⟩,
    fun ⟨⟨h01, hsum⟩, hbud⟩ ↦ ⟨fun k l ↦ by simpa using h01 (e k) l,
      fun k ↦ by simpa using hsum (e k), hbud⟩⟩

/-- Finiteness of the attacker feasible set `{x // interdictFeasible bA L x}`. -/
theorem finite_interdictFeasible {A : Type*} [Fintype A] (bA : ℝ) (L : ℕ) :
    Finite {x : A → Fin (L + 1) → ℝ // interdictFeasible bA L x} := by
  classical
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  have _ := finite_isOneHotBinary (Fintype.card A) L
  refine Finite.of_injective (fun x : {x // interdictFeasible bA L x} ↦
    (⟨fun i l ↦ x.1 (e.symm i) l, ((interdictFeasible_iff_isOneHotBinary e bA x.1).mp x.2).1⟩ :
      {y : Fin (Fintype.card A) → Fin (L + 1) → ℝ // IsOneHotBinary y})) ?_
  intro x₁ x₂ hEq; ext k l; simpa using congrArg (fun z ↦ z.1 (e k) l) hEq

/-- Allocating zero attack resources (`\ell = 0`) to every arc is feasible whenever `0 \le b^A`. -/
theorem interdictFeasible_zero {A : Type*} [Fintype A] {bA : ℝ} (hb : 0 ≤ bA) (L : ℕ) :
    interdictFeasible bA L (fun (_ : A) (l : Fin (L + 1)) ↦ if l = 0 then 1 else 0) := by
  refine ⟨fun _ l ↦ by dsimp only; split_ifs <;> simp, fun _ ↦ ?_, ?_⟩
  · rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (L + 1)) (fun _ ↦ (1 : ℝ))]; simp
  · have hsum : (∑ _ : A, ∑ l : Fin (L + 1),
        (l : ℝ) * (if l = 0 then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with h <;> simp [h]
    rw [hsum]; positivity

/-- Arc state probability function `f_k(\kappa; \ell)` (extended consistently to `\ell = 0, a > 0`):
at `\ell = 0`, failure (`\kappa = 1`) has probability `0`; at `\ell > 0`, failure has probability
`\ell / (\ell + a)`. -/
noncomputable def interdictionStateProb (a : ℝ) (κ : Fin 2) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then (if κ = 1 then 0 else 1)
  else (if κ = 1 then (ℓ : ℝ) / ((ℓ : ℝ) + a) else 1 - (ℓ : ℝ) / ((ℓ : ℝ) + a))

lemma interdictionStateProb_def (a : ℝ) (κ : Fin 2) (ℓ : ℕ) :
    interdictionStateProb a κ ℓ =
      if ℓ = 0 then (if κ = 1 then 0 else 1)
      else (if κ = 1 then (ℓ : ℝ) / ((ℓ : ℝ) + a) else 1 - (ℓ : ℝ) / ((ℓ : ℝ) + a)) := rfl

@[simp, grind =] lemma interdictionStateProb_apply (a : ℝ) (κ : Fin 2) (ℓ : ℕ) :
    interdictionStateProb a κ ℓ =
      if ℓ = 0 then (if κ = 1 then 0 else 1)
      else (if κ = 1 then (ℓ : ℝ) / ((ℓ : ℝ) + a) else 1 - (ℓ : ℝ) / ((ℓ : ℝ) + a)) := rfl

/-- For every `0 ≤ a` and `ℓ : ℕ`, `interdictionStateProb a \cdot \ell` defines valid probability
weights on `Fin 2`. -/
theorem isProbWeights_interdictionStateProb {a : ℝ} (ha : 0 ≤ a) (ℓ : ℕ) :
    Optimization.IsProbWeights (fun κ : Fin 2 ↦ interdictionStateProb a κ ℓ) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; exact ⟨fun κ ↦ by fin_cases κ <;> simp, by simp [Fin.sum_univ_two]⟩
  · have hpos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
    have hden : 0 < (ℓ : ℝ) + a := by linarith
    have hle : (ℓ : ℝ) / ((ℓ : ℝ) + a) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hnn : 0 ≤ (ℓ : ℝ) / ((ℓ : ℝ) + a) := div_nonneg hpos.le hden.le
    exact ⟨fun κ ↦ by fin_cases κ <;> simp [hℓ, hnn, sub_nonneg.mpr hle],
      by simp [Fin.sum_univ_two, hℓ]⟩

theorem interdictionStateProb_one_of_pos (a : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    interdictionStateProb a 1 ℓ = (ℓ : ℝ) / ((ℓ : ℝ) + a) := by simp [hℓ.ne']

theorem interdictionStateProb_zero_of_pos (a : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    interdictionStateProb a 0 ℓ = 1 - (ℓ : ℝ) / ((ℓ : ℝ) + a) := by simp [hℓ.ne']

theorem interdictionStateProb_one_zero (a : ℝ) : interdictionStateProb a 1 0 = 0 := by simp

theorem interdictionStateProb_zero_zero (a : ℝ) : interdictionStateProb a 0 0 = 1 := by simp

theorem interdictionStateProb_zero_pos_one {ℓ : ℕ} (hℓ : 0 < ℓ) :
    interdictionStateProb 0 1 ℓ = 1 := by
  have hne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'; simp [hℓ.ne', hne]

/-- McCormick envelope membership for `w \approx x \cdot y` on `[0, 1]^2`:
`0 ≤ x ≤ 1`, `0 ≤ y ≤ 1`, `0 ≤ w`, `w ≤ x`, `w ≤ y`, and `x + y - 1 ≤ w`. -/
def IsMcCormickMem (x y w : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ w ∧ w ≤ x ∧ w ≤ y ∧ x + y - 1 ≤ w

lemma isMcCormickMem_def (x y w : ℝ) :
    IsMcCormickMem x y w =
      (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ w ∧ w ≤ x ∧ w ≤ y ∧ x + y - 1 ≤ w) := rfl

@[simp, grind =] lemma isMcCormickMem_iff {x y w : ℝ} :
    IsMcCormickMem x y w ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ w ∧ w ≤ x ∧ w ≤ y ∧ x + y - 1 ≤ w := .rfl

/-- Symmetry of `IsMcCormickMem` in the two factors `x` and `y`. -/
theorem isMcCormickMem_symm {x y w : ℝ} (h : IsMcCormickMem x y w) :
    IsMcCormickMem y x w := by
  rcases h with ⟨hx0, hx1, hy0, hy1, hw0, hwx, hwy, hxy⟩
  exact ⟨hy0, hy1, hx0, hx1, hw0, hwy, hwx, by linarith⟩

/-- Any product `x * y` with `x, y ∈ [0, 1]` lies in the McCormick envelope. -/
theorem isMcCormickMem_mul {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    IsMcCormickMem x y (x * y) := by
  refine ⟨hx0, hx1, hy0, hy1, mul_nonneg hx0 hy0, mul_le_of_le_one_right hx0 hy1,
    mul_le_of_le_one_left hy0 hx1, ?_⟩
  have h1 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
  linarith

/-- **McCormick Envelope Binary Exactness**: whenever `x ∈ {0, 1}` and `0 ≤ y ≤ 1`, `w` lies in
the McCormick envelope of `(x, y)` if and only if `w = x * y`. -/
theorem mcCormick_eq_mul_of_binary {x y w : ℝ} (hx : x = 0 ∨ x = 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    IsMcCormickMem x y w ↔ w = x * y := by
  constructor
  · rintro ⟨_, _, _, _, hw0, hwx, hwy, hxy⟩
    rcases hx with rfl | rfl <;> linarith
  · rintro rfl
    rcases hx with rfl | rfl
    · exact isMcCormickMem_mul le_rfl zero_le_one hy0 hy1
    · exact isMcCormickMem_mul zero_le_one le_rfl hy0 hy1

/-- **Sequential Multilinear McCormick Exactness (Continuous Seed)**: starting from `w 0 = y₀`,
sequentially applying McCormick envelopes to binary variables `x : Fin k → ℝ` forces
`w (Fin.last k) = y₀ * ∏ i : Fin k, x i`. -/
theorem mcCormick_continuous_product_exact {k : ℕ} {x : Fin k → ℝ}
    (hx : ∀ i : Fin k, x i = 0 ∨ x i = 1) {y₀ : ℝ}
    {w : Fin (k + 1) → ℝ} (hw0 : w 0 = y₀)
    (hw : ∀ i : Fin k, IsMcCormickMem (w i.castSucc) (x i) (w i.succ)) :
    w (Fin.last k) = y₀ * ∏ i : Fin k, x i := by
  induction k with
  | zero => simpa [Fin.last_zero] using hw0
  | succ k ih =>
    have ihVal : w (Fin.last k).castSucc = y₀ * ∏ i : Fin k, x i.castSucc :=
      ih (w := fun j ↦ w j.castSucc) (fun i ↦ hx i.castSucc) hw0 (fun i ↦ hw i.castSucc)
    have hLast : IsMcCormickMem (w (Fin.last k).castSucc) (x (Fin.last k))
        (w (Fin.last (k + 1))) := by simpa using hw (Fin.last k)
    have hExact : w (Fin.last (k + 1)) = w (Fin.last k).castSucc * x (Fin.last k) := by
      rw [mul_comm, ← mcCormick_eq_mul_of_binary (hx (Fin.last k)) hLast.1 hLast.2.1]
      exact isMcCormickMem_symm hLast
    rw [hExact, ihVal, Fin.prod_univ_castSucc]; ring

/-- **Sequential Multilinear McCormick Exactness**: for binary variables `x : Fin k → ℝ`, any
sequential McCormick chain starting at `w 0 = 1` uniquely computes `w (Fin.last k) = ∏ i, x i`. -/
theorem mcCormick_product_exact {k : ℕ} {x : Fin k → ℝ} (hx : ∀ i : Fin k, x i = 0 ∨ x i = 1)
    {w : Fin (k + 1) → ℝ} (hw0 : w 0 = 1)
    (hw : ∀ i : Fin k, IsMcCormickMem (w i.castSucc) (x i) (w i.succ)) :
    w (Fin.last k) = ∏ i : Fin k, x i := by
  simpa using mcCormick_continuous_product_exact hx hw0 hw

/-- Existence and uniqueness of the sequential McCormick auxiliary vector `w` for any binary
vector `x : Fin k → ℝ`. -/
theorem existsUnique_mcCormick_product {k : ℕ} {x : Fin k → ℝ}
    (hx : ∀ i : Fin k, x i = 0 ∨ x i = 1) :
    ∃! w : Fin (k + 1) → ℝ,
      w 0 = 1 ∧ ∀ i : Fin k, IsMcCormickMem (w i.castSucc) (x i) (w i.succ) := by
  let w : Fin (k + 1) → ℝ := fun j ↦
    ∏ i : Fin j.1, x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩
  have hw0 : w 0 = 1 := by simp only [w, Fin.val_zero]; exact Fin.prod_univ_zero _
  have h01 : ∀ n (hn : n ≤ k),
      0 ≤ (∏ t : Fin n, x ⟨t.1, Nat.lt_of_lt_of_le t.isLt hn⟩) ∧
        (∏ t : Fin n, x ⟨t.1, Nat.lt_of_lt_of_le t.isLt hn⟩) ≤ 1 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ihn =>
      obtain ⟨ha, hb⟩ := ihn (Nat.le_of_lt hn)
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rcases hx ⟨n, hn⟩ with h | h <;> rw [h] <;> constructor <;> linarith
  have hwStep : ∀ i : Fin k, IsMcCormickMem (w i.castSucc) (x i) (w i.succ) := by
    intro i
    obtain ⟨h0, h1⟩ := h01 i.1 (Nat.le_of_lt i.isLt)
    have hSucc : w i.succ = w i.castSucc * x i := by simp [w, Fin.prod_univ_castSucc]
    rw [hSucc]
    rcases hx i with hx0 | hx1
    · exact isMcCormickMem_mul h0 h1 (by linarith) (by linarith)
    · exact isMcCormickMem_mul h0 h1 (by linarith) (by linarith)
  refine ⟨w, ⟨hw0, hwStep⟩, ?_⟩
  rintro w' ⟨hw'0, hw'Step⟩
  ext ⟨j, hj⟩
  induction j with
  | zero => exact hw'0.trans hw0.symm
  | succ j ih =>
    have hjlt : j < k := Nat.lt_of_succ_lt_succ hj
    have ihEq := ih (Nat.lt_succ_of_lt hjlt)
    have hMem := hw'Step ⟨j, hjlt⟩
    have hMul : w' (Fin.succ ⟨j, hjlt⟩) = w' (Fin.castSucc ⟨j, hjlt⟩) * x ⟨j, hjlt⟩ := by
      rw [mul_comm, ← mcCormick_eq_mul_of_binary (hx ⟨j, hjlt⟩) hMem.1 hMem.2.1]
      exact isMcCormickMem_symm hMem
    have hwSucc : w ⟨j + 1, hj⟩ = w ⟨j, Nat.lt_succ_of_lt hjlt⟩ * x ⟨j, hjlt⟩ := by
      simp [w, Fin.prod_univ_castSucc]
    exact hMul.trans ((congrArg (· * x ⟨j, hjlt⟩) ihEq).trans hwSucc.symm)

/-- Fractional-relaxation witness: McCormick envelopes are not exact at `x = y = 1 / 2`. -/
theorem exists_mcCormick_fractional_not_exact :
    ∃ x y w : ℝ, IsMcCormickMem x y w ∧ w ≠ x * y :=
  ⟨1 / 2, 1 / 2, 0, by norm_num [IsMcCormickMem], by norm_num⟩

end FeasibleStateProbAndMcCormick

end Papers.arxiv_2409_08403
