module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The `Sparse_Set` Procedure and `2β²`-Approximation Trade-Off (Section 3)

This module formalizes Section 3 (`section:sparse-set`) of Yuval Gil's paper *"Improved
Deterministic Distributed Maximum Weight Independent Set Approximation in Sparse Graphs"*
(`arXiv:2402.09011`), including Algorithm 1 (`alg:sparsify`), Algorithm 2 (`alg:trade-off-beta`),
Remark `remark:knowledge-of-beta`, and every observation, corollary, and lemma leading to
Lemmas `lemma:sparsify`, `lemma:beta-approximation`, and `lemma:trade-off`.

## Main definitions

* `SparseSetMsg`, `SparseSetState`, `sparseSetProtocol`, `sparseSetRounds`: deterministic
  synchronous `CONGEST` `BroadcastProtocol` implementing `Sparse_Set(c, f)` (Algorithm 1) in
  `2 * k + 1` rounds with `≤ 3` integer words (`< max 4 k`) and `≤ 1` real value per message.
* `sparseSetLam`, `sparseSetYOut`, `sparseSetSet`: dual variables `λ(v)`, `y_{u,v}`, and selected
  set `X` computed by `sparseSetProtocol`.
* `virtualGraph`, `virtualWeight`, `virtualDual`: virtual-node analysis graph `G'` and extended
  dual solution `y'` (`main.tex:332`).
* `betaApproxNoKnowledgeProtocol`: knowledge-free `β`-approximation variant replacing `f` by
  `|L(v)|` (`remark:knowledge-of-beta`).
* `tradeOffBetaProtocol`, `tradeOffBetaRounds`: Algorithm 2 (`alg:trade-off-beta`), splitting a
  `k`-coloring into two `⌈√k⌉`-colorings to achieve a `2β²`-approximation in `O(√k)` rounds.

## Main results

* `optMWIS_virtualGraph_eq`: Observation `observation:optg'` (`OPT(G) = OPT(G')`).
* `isFeasibleDual_virtualDual`: Observation `observation:dualg'` (`y'` is feasible for `G'`).
* `virtualDual_eq_zero_of_mem_R1`: Observation `observation:r1`.
* `dualObj_virtual_eq_sum_selected_union_R2`: Corollary `corollary:r1isneg`.
* `card_selected_inter_larger_ge_of_mem_R2`: Observation `observation:r2`.
* `dualObj_virtual_le_mul_weightSum_selected`: Lemma `lemma:dual-bound` (`∑_{e∈E'} y'_e ≤ f w(X)`).
* `weightSum_univ_le_two_mul_f_mul_selected`: Lemma `lemma:property3` (`w(V) ≤ 2 f w(X)`).
* `sparseSet_spec`: Lemma `lemma:sparsify` / Lemma `lemma:sparse-set-contributions`.
* `arboricity_sparseSet_lt`: Observation `observation:sparse-set-arb` (`arb(G(X)) < β / f`).
* `betaApprox_spec`: Lemma `lemma:beta-approximation`.
* `betaApproxNoKnowledge_spec`: Remark `remark:knowledge-of-beta`.
* `tradeOffBeta_spec`: Lemma `lemma:trade-off` (`2β²`-approximation in `O(√k)` CONGEST rounds).
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

/-! ### 1. Synchronous CONGEST Protocol for `Sparse_Set(c, f)` (Algorithm 1) -/

section SparseSetProtocol

/-- Message alphabet for the synchronous CONGEST implementation of `Sparse_Set(c, f)`. -/
inductive SparseSetMsg (k : ℕ) where
  /-- Round 0 color broadcast. -/
  | color (c : Fin k)
  /-- Stage 1 dual variable broadcast `y_{u,v} = λ(v) · f / |L(v)|`. -/
  | dual (c : Fin k) (y : ℝ)
  /-- Stage 2 status broadcast (`true` = selected, `false` = eliminated). -/
  | decision (c : Fin k) (sel : Bool)
  /-- Idle round marker. -/
  | idle

/-- `SparseSetMsg k` fits in at most `3` integer words (`< max 4 k`) and `1` real weight/dual
value (`CONGEST` bandwidth). -/
theorem hasCongestBandwidth_sparseSetMsg (k : ℕ) :
    HasCongestBandwidth (SparseSetMsg k) 3 (max 4 k) 1 := by
  let encI : SparseSetMsg k → List ℕ
    | .color c => [0, c.1]
    | .dual c _ => [1, c.1]
    | .decision c sel => [2, c.1, if sel then 1 else 0]
    | .idle => [3]
  let encR : SparseSetMsg k → List ℝ
    | .dual _ y => [y]
    | _ => []
  refine ⟨encI, encR, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ hEq
    cases m₁ <;> cases m₂ <;> simp only [encI, encR, Prod.mk.injEq, List.cons.injEq] at hEq
    · exact congrArg SparseSetMsg.color (Fin.ext hEq.1.2.1)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact congrArg₂ SparseSetMsg.dual (Fin.ext hEq.1.2.1) hEq.2.1
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · rename_i c₁ s₁ c₂ s₂
      have hc : c₁ = c₂ := Fin.ext hEq.1.2.1
      have hs : s₁ = s₂ := by
        have h := hEq.1.2.2.1
        cases s₁ <;> cases s₂ <;> simp at h ⊢
      exact congrArg₂ SparseSetMsg.decision hc hs
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · exact absurd hEq.1.1 (by decide)
    · rfl
  · intro m; cases m <;> simp [encI]
  · intro m x hx
    cases m with
    | color c =>
      simp only [encI, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    | dual c y =>
      simp only [encI, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    | decision c sel =>
      simp only [encI, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · omega
      · omega
      · cases sel <;> simp
    | idle =>
      simp only [encI, List.mem_singleton] at hx
      omega
  · intro m; cases m <;> simp [encR]

/-- Local node state during `sparseSetProtocol`. -/
structure SparseSetState (k : ℕ) where
  /-- Node's own color `c(v) ∈ Fin k`. -/
  color : Fin k
  /-- Node's own weight `w(v) ≥ 0`. -/
  weight : ℝ
  /-- Number of larger-colored neighbors `|L(v)|`, learned in Round 0. -/
  degL : ℕ
  /-- Running sum of dual variables received from smaller-colored neighbors `S(v)`. -/
  sumS : ℝ
  /-- Residual weight `λ(v) = max(0, w(v) - ∑_{u ∈ S(v)} y_{u,v})`. -/
  lam : ℝ
  /-- Outgoing dual variable `y_{v,u} = λ(v) · f / |L(v)|` sent to every `u ∈ L(v)`. -/
  yOut : ℝ
  /-- Count of selected larger-colored neighbors `|IN(v)|` accumulated in Stage 2. -/
  inCount : ℕ
  /-- Whether this node has decided (eliminated in Stage 1 or decided in Stage 2). -/
  decided : Bool
  /-- Whether this node was selected (`v ∈ X`). -/
  selected : Bool

/-- Total number of synchronous CONGEST rounds used by `sparseSetProtocol`: `2 * k + 1 = O(k)`. -/
@[expose] def sparseSetRounds (k : ℕ) : ℕ :=
  2 * k + 1

theorem sparseSetRounds_eq (k : ℕ) : sparseSetRounds k = 2 * k + 1 := rfl

/-- Synchronous CONGEST `BroadcastProtocol` implementing `Sparse_Set(c, f)` (Algorithm 1,
`main.tex:270-316`) for a `k`-coloring `c : V → Fin k`, node weights `w : V → ℝ`, and integer
parameter `f`. When `localF = true`, each node replaces `f` with `|L(v)|`
(`remark:knowledge-of-beta`, `main.tex:420-422`). -/
@[expose] noncomputable def sparseSetProtocolCore (k f : ℕ) (localF : Bool) :
    BroadcastProtocol (Fin k × ℝ) (SparseSetState k) (SparseSetMsg k) Bool where
  init inp :=
    { color := inp.1
      weight := inp.2
      degL := 0
      sumS := 0
      lam := 0
      yOut := 0
      inCount := 0
      decided := false
      selected := false }
  send r s :=
    if r = 0 then .color s.color
    else if r ≤ k then
      let i := r - 1
      if 0 < i ∧ s.color.1 = i - 1 then .dual s.color s.yOut else .idle
    else if r ≤ 2 * k then
      let j := r - (k + 1)
      if 0 < j ∧ s.color.1 = k - j then .decision s.color s.selected else .idle
    else .idle
  recv r s msgs :=
    if r = 0 then
      let degL' := (msgs.filter fun m =>
        (match m with
        | .color cu => decide (s.color < cu)
        | _ => false) = true).card
      { s with degL := degL' }
    else if r ≤ k then
      let i := r - 1
      let deltaSum := (msgs.filterMap fun m =>
        match m with
        | .dual cu y => if cu < s.color then some y else none
        | _ => none).sum
      let newSumS := s.sumS + deltaSum
      if s.color.1 = i then
        let lam' := max 0 (s.weight - newSumS)
        let yOut' :=
          if s.degL = 0 then 0
          else if localF then lam'
          else lam' * (f : ℝ) / (s.degL : ℝ)
        let elim := decide (lam' = 0)
        { s with sumS := newSumS, lam := lam', yOut := yOut', decided := elim }
      else
        { s with sumS := newSumS }
    else if r ≤ 2 * k then
      let j := r - (k + 1)
      let deltaIn := (msgs.filter fun m =>
        (match m with
        | .decision cu sel => sel && decide (s.color < cu)
        | _ => false) = true).card
      let newIn := s.inCount + deltaIn
      if s.color.1 = k - 1 - j then
        let sel' :=
          if s.decided then false
          else if localF then decide (s.degL = 0 ∨ newIn = 0)
          else decide (s.degL = 0 ∨ f * newIn < s.degL)
        { s with inCount := newIn, decided := true, selected := sel' }
      else
        { s with inCount := newIn }
    else s
  output s := s.selected

/-- Standard `Sparse_Set(c, f)` CONGEST protocol (Algorithm 1, `main.tex:270-316`). -/
@[expose] noncomputable def sparseSetProtocol (k f : ℕ) :
    BroadcastProtocol (Fin k × ℝ) (SparseSetState k) (SparseSetMsg k) Bool :=
  sparseSetProtocolCore k f false

/-- Knowledge-free `β`-approximation protocol replacing `f` with `|L(v)|` at every node
(`remark:knowledge-of-beta`, `main.tex:420-422`). -/
@[expose] noncomputable def betaApproxNoKnowledgeProtocol (k : ℕ) :
    BroadcastProtocol (Fin k × ℝ) (SparseSetState k) (SparseSetMsg k) Bool :=
  sparseSetProtocolCore k 1 true

theorem protocolHasCongestBandwidth_sparseSetProtocol (k f : ℕ) :
    ProtocolHasCongestBandwidth (sparseSetProtocol k f) 3 (max 4 k) 1 :=
  hasCongestBandwidth_sparseSetMsg k

theorem protocolHasCongestBandwidth_betaApproxNoKnowledge (k : ℕ) :
    ProtocolHasCongestBandwidth (betaApproxNoKnowledgeProtocol k) 3 (max 4 k) 1 :=
  hasCongestBandwidth_sparseSetMsg k

/-! ### 2. Exact Round-by-Round Simulation Characterization -/

section Simulation

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} (w : V → ℝ) (c : V → Fin k) (f : ℕ) (localF : Bool)

/-- The `λ(v)` value computed by `sparseSetProtocolCore` at the end of Stage 1. -/
noncomputable def sparseSetCoreLam (v : V) : ℝ :=
  ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1) v).lam

/-- The outgoing dual variable `y_{v,u}` computed by `sparseSetProtocolCore` at the end of
Stage 1. -/
noncomputable def sparseSetCoreYOut (v : V) : ℝ :=
  ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1) v).yOut

/-- The selected vertex set `X` returned by `sparseSetProtocolCore` after `2 * k + 1` rounds. -/
noncomputable def sparseSetCoreSet : Finset V :=
  Finset.univ.filter fun v =>
    (sparseSetProtocolCore k f localF).run G (fun u => (c u, w u)) (sparseSetRounds k) v = true

theorem mem_sparseSetCoreSet_run_iff (v : V) :
    v ∈ sparseSetCoreSet G w c f localF ↔
      (sparseSetProtocolCore k f localF).run G (fun u => (c u, w u))
        (sparseSetRounds k) v = true := by
  simp [sparseSetCoreSet]

/-- The `λ(v)` value computed by `Sparse_Set(c, f)`. -/
noncomputable abbrev sparseSetLam (v : V) : ℝ :=
  sparseSetCoreLam G w c f false v

/-- The outgoing dual value `y_{v,u}` computed by `Sparse_Set(c, f)`. -/
noncomputable abbrev sparseSetYOut (v : V) : ℝ :=
  sparseSetCoreYOut G w c f false v

/-- The selected subset `X ⊆ V` returned by `Sparse_Set(c, f)` after `2 * k + 1` rounds. -/
noncomputable abbrev sparseSetSet : Finset V :=
  sparseSetCoreSet G w c f false

private theorem multiset_sum_filterMap_ite {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (g : α → ℝ) :
    (s.val.filterMap fun u => if p u then some (g u) else none).sum =
      ∑ u ∈ s.filter p, g u := by
  rw [Finset.sum_eq_multiset_sum, Finset.filter_val]
  have haux : ∀ m : Multiset α,
      (m.filterMap fun u => if p u then some (g u) else none).sum =
        ((m.filter p).map g).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      by_cases ha : p a
      · simp [ha, ih]
      · simp [ha, ih]
  exact haux s.val

private theorem multiset_card_filter_map {α β : Type*} (s : Finset α) (g : α → β)
    (p : β → Bool) :
    ((s.val.map g).filter fun b => p b = true).card =
      (s.filter fun a => p (g a) = true).card := by
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_def]
  rfl

private theorem recv_color_weight (r : ℕ) (s : SparseSetState k)
    (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv r s msgs).color = s.color ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).weight = s.weight := by
  dsimp only [sparseSetProtocolCore]
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem recv_degL_zero (s : SparseSetState k)
    (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv 0 s msgs).degL =
      (msgs.filter fun m =>
        (match m with
        | .color cu => decide (s.color < cu)
        | _ => false) = true).card := by
  dsimp only [sparseSetProtocolCore]
  simp only [↓reduceIte]
  rfl

private theorem send_zero (s : SparseSetState k) :
    (sparseSetProtocolCore k f localF).send 0 s = .color s.color := by
  dsimp only [sparseSetProtocolCore]
  simp only [↓reduceIte]

private theorem recv_degL_pos {r : ℕ} (hr : r ≠ 0) (s : SparseSetState k)
    (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv r s msgs).degL = s.degL := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr, ↓reduceIte]
  split_ifs <;> rfl

private theorem send_stage1 {r : ℕ} (hr0 : r ≠ 0) (hrk : r ≤ k) (s : SparseSetState k) :
    (sparseSetProtocolCore k f localF).send r s =
      if 0 < r - 1 ∧ s.color.1 = r - 1 - 1 then .dual s.color s.yOut else .idle := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk]

private theorem recv_stage1_basic {r : ℕ} (hr0 : r ≠ 0) (hrk : r ≤ k) (s : SparseSetState k)
    (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv r s msgs).inCount = s.inCount ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).selected = s.selected ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).sumS =
      s.sumS + (msgs.filterMap fun m =>
        match m with
        | .dual cu y => if cu < s.color then some y else none
        | _ => none).sum := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem recv_stage1_ne {r : ℕ} (hr0 : r ≠ 0) (hrk : r ≤ k) (s : SparseSetState k)
    (hne : s.color.1 ≠ r - 1) (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv r s msgs).lam = s.lam ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).yOut = s.yOut ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).decided = s.decided := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk, hne, and_self]

private theorem recv_stage1_eq {r : ℕ} (hr0 : r ≠ 0) (hrk : r ≤ k) (s : SparseSetState k)
    (heq : s.color.1 = r - 1) (msgs : Multiset (SparseSetMsg k)) :
    let newSum := s.sumS + (msgs.filterMap fun m =>
      match m with
      | .dual cu y => if cu < s.color then some y else none
      | _ => none).sum
    let lam' := max 0 (s.weight - newSum)
    ((sparseSetProtocolCore k f localF).recv r s msgs).lam = lam' ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).yOut =
      (if s.degL = 0 then 0
       else if localF then lam'
       else lam' * (f : ℝ) / (s.degL : ℝ)) ∧
    (((sparseSetProtocolCore k f localF).recv r s msgs).decided = true ↔ lam' = 0) := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk, heq, decide_eq_true_eq]
  exact ⟨rfl, rfl, Iff.rfl⟩

private theorem send_stage2 {r : ℕ} (hr0 : r ≠ 0) (hrk : ¬ r ≤ k) (hr2k : r ≤ 2 * k)
    (s : SparseSetState k) :
    (sparseSetProtocolCore k f localF).send r s =
      if 0 < r - (k + 1) ∧ s.color.1 = k - (r - (k + 1)) then
        .decision s.color s.selected
      else .idle := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk, hr2k]

private theorem recv_stage2_inCount {r : ℕ} (hr0 : r ≠ 0) (hrk : ¬ r ≤ k) (hr2k : r ≤ 2 * k)
    (s : SparseSetState k) (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv r s msgs).inCount =
      s.inCount + (msgs.filter fun m =>
        (match m with
        | .decision cu sel => sel && decide (s.color < cu)
        | _ => false) = true).card := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk, hr2k]
  split_ifs <;> rfl

private theorem recv_stage2_ne {r : ℕ} (hr0 : r ≠ 0) (hrk : ¬ r ≤ k) (hr2k : r ≤ 2 * k)
    (s : SparseSetState k) (hne : s.color.1 ≠ k - 1 - (r - (k + 1)))
    (msgs : Multiset (SparseSetMsg k)) :
    ((sparseSetProtocolCore k f localF).recv r s msgs).decided = s.decided ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).selected = s.selected := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk, hr2k, hne, and_self]

private theorem recv_stage2_eq {r : ℕ} (hr0 : r ≠ 0) (hrk : ¬ r ≤ k) (hr2k : r ≤ 2 * k)
    (s : SparseSetState k) (heq : s.color.1 = k - 1 - (r - (k + 1)))
    (msgs : Multiset (SparseSetMsg k)) :
    let newIn := s.inCount + (msgs.filter fun m =>
      (match m with
      | .decision cu sel => sel && decide (s.color < cu)
      | _ => false) = true).card
    ((sparseSetProtocolCore k f localF).recv r s msgs).decided = true ∧
    ((sparseSetProtocolCore k f localF).recv r s msgs).selected =
      (if s.decided then false
       else if localF then decide (s.degL = 0 ∨ newIn = 0)
       else decide (s.degL = 0 ∨ f * newIn < s.degL)) := by
  dsimp only [sparseSetProtocolCore]
  simp only [hr0, ↓reduceIte, hrk, hr2k, heq]
  exact ⟨trivial, rfl⟩

private theorem state_color_weight (r : ℕ) (v : V) :
    ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) r v).color = c v ∧
    ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) r v).weight = w v := by
  induction r generalizing v with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    have h := recv_color_weight f localF r
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) r v)
      (((G.neighborFinset v).val.map fun u =>
        (sparseSetProtocolCore k f localF).send r
          ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z)) r u)))
    exact ⟨h.1.trans (ih v).1, h.2.trans (ih v).2⟩

private theorem state_degL_of_pos {r : ℕ} (hr : 1 ≤ r) (v : V) :
    ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) r v).degL =
      (largerNeighbors G c v).card := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction t generalizing v with
  | zero =>
    rw [show 1 + 0 = 0 + 1 by omega, BroadcastProtocol.state_succ, recv_degL_zero]
    have hsend : (fun x => (sparseSetProtocolCore k f localF).send 0
        ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) 0 x)) =
        fun u => SparseSetMsg.color (c u) := by
      funext u
      rw [send_zero]
      rfl
    have hcol0 : ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) 0 v).color =
        c v := rfl
    rw [hsend, hcol0]
    have hcard := multiset_card_filter_map (G.neighborFinset v)
      (fun u => SparseSetMsg.color (c u))
      (fun m => match m with | .color cu => decide (c v < cu) | _ => false)
    have h2 : ((G.neighborFinset v).filter fun u => decide (c v < c u) = true) =
        largerNeighbors G c v := by
      ext u
      simp [mem_largerNeighbors, decide_eq_true_eq]
    rw [hcard, h2]
  | succ t ih =>
    have hpos : 1 + t ≠ 0 := by omega
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ, recv_degL_pos f localF hpos]
    exact ih v

/-- Stage 1 invariant at round `1 + m` (`0 ≤ m ≤ k`): every node with `c(v) < m` has finalized
its `lam`, `yOut`, and Stage-1 `decided` bit, and every node has accumulated `sumS` from all
smaller-colored neighbors of color `< m - 1`. -/
private theorem stage1_invariant : ∀ m ≤ k,
    (∀ v : V,
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).inCount = 0 ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).selected =
        false) ∧
    (∀ v : V,
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).sumS =
        ∑ u ∈ (smallerNeighbors G c v).filter (fun u => (c u).1 + 1 < m),
          ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
            (1 + ((c u).1 + 1)) u).yOut) ∧
    (∀ v : V, (c v).1 < m →
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).lam =
        ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u))
          (1 + ((c v).1 + 1)) v).lam ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).yOut =
        ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u))
          (1 + ((c v).1 + 1)) v).yOut ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).decided =
        ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u))
          (1 + ((c v).1 + 1)) v).decided ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).lam =
        max 0 (w v - ∑ u ∈ smallerNeighbors G c v,
          ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
            (1 + ((c u).1 + 1)) u).yOut) ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).yOut =
        (if (largerNeighbors G c v).card = 0 then 0
         else if localF then
           ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).lam
         else
           ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (1 + m) v).lam *
             (f : ℝ) / ((largerNeighbors G c v).card : ℝ)) ∧
      (((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u))
          (1 + m) v).decided = true ↔
        ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u))
          (1 + m) v).lam = 0)) := by
  classical
  let inp : V → Fin k × ℝ := fun u => (c u, w u)
  let P := sparseSetProtocolCore k f localF
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun v => ⟨rfl, rfl⟩, fun v => ?_, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    have hfilt : (smallerNeighbors G c v).filter (fun u => (c u).1 + 1 < 0) = ∅ := by
      ext u; simp
    rw [hfilt, Finset.sum_empty]
    rfl
  | succ m ih =>
    obtain ⟨ih_in, ih_sum, ih_fin⟩ := ih (by omega)
    have hr0 : 1 + m ≠ 0 := by omega
    have hrk : 1 + m ≤ k := by omega
    have hsub : 1 + m - 1 = m := by omega
    -- Characterize `deltaSum` received in round `1 + m`.
    have hdelta : ∀ v : V,
        ((((G.neighborFinset v).val.map fun u => P.send (1 + m) (P.state G inp (1 + m) u)).filterMap
          fun msg =>
            match msg with
            | .dual cu y => if cu < (P.state G inp (1 + m) v).color then some y else none
            | _ => none).sum) =
          ∑ u ∈ (smallerNeighbors G c v).filter (fun u => (c u).1 + 1 = m),
            (P.state G inp (1 + ((c u).1 + 1)) u).yOut := by
      intro v
      rw [Multiset.filterMap_map]
      have hcolv : (P.state G inp (1 + m) v).color = c v :=
        (state_color_weight G w c f localF _ v).1
      have hfn :
          ((fun msg : SparseSetMsg k =>
            match msg with
            | .dual cu y => if cu < (P.state G inp (1 + m) v).color then some y else none
            | _ => none) ∘
            fun u => P.send (1 + m) (P.state G inp (1 + m) u)) =
          fun u =>
            if (c u < c v ∧ (c u).1 + 1 = m) then
              some (P.state G inp (1 + ((c u).1 + 1)) u).yOut
            else none := by
        funext u
        have hsu : P.send (1 + m) (P.state G inp (1 + m) u) =
            if 0 < m ∧ (P.state G inp (1 + m) u).color.1 = m - 1 then
              .dual (P.state G inp (1 + m) u).color (P.state G inp (1 + m) u).yOut
            else .idle := by
          simpa [P, hsub] using send_stage1 f localF hr0 hrk (P.state G inp (1 + m) u)
        dsimp only [Function.comp_apply]
        rw [hsu, (state_color_weight G w c f localF _ u).1, hcolv]
        by_cases hcond : 0 < m ∧ (c u).1 = m - 1
        · have heq : (c u).1 + 1 = m := by omega
          have hltm : (c u).1 < m := by omega
          have hif : (if 0 < m ∧ (c u).1 = m - 1 then
              SparseSetMsg.dual (c u) (P.state G inp (1 + m) u).yOut else .idle) =
              .dual (c u) (P.state G inp (1 + m) u).yOut :=
            ite_eq_left_iff.2 fun h => absurd hcond h
          rw [hif]
          simp only [heq, and_true]
        · have hne : (c u).1 + 1 ≠ m := by omega
          have hif : (if 0 < m ∧ (c u).1 = m - 1 then
              SparseSetMsg.dual (c u) (P.state G inp (1 + m) u).yOut else .idle) =
              .idle :=
            ite_eq_right_iff.2 fun h => absurd h hcond
          rw [hif]
          simp [hne]
      rw [hfn, multiset_sum_filterMap_ite]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, mem_smallerNeighbors, SimpleGraph.mem_neighborFinset]
      tauto
    have hsum_step : ∀ v : V,
        (P.state G inp (1 + (m + 1)) v).sumS =
          ∑ u ∈ (smallerNeighbors G c v).filter (fun u => (c u).1 + 1 < m + 1),
            (P.state G inp (1 + ((c u).1 + 1)) u).yOut := by
      intro v
      have hst : (P.state G inp (1 + (m + 1)) v).sumS =
          (P.state G inp (1 + m) v).sumS +
            (((G.neighborFinset v).val.map fun u =>
              P.send (1 + m) (P.state G inp (1 + m) u)).filterMap fun msg =>
                match msg with
                | .dual cu y => if cu < (P.state G inp (1 + m) v).color then some y else none
                | _ => none).sum := by
        rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
        exact (recv_stage1_basic f localF hr0 hrk _ _).2.2
      rw [hst, ih_sum v, hdelta v]
      have hdisj : Disjoint
          ((smallerNeighbors G c v).filter fun u => (c u).1 + 1 < m)
          ((smallerNeighbors G c v).filter fun u => (c u).1 + 1 = m) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have := (Finset.mem_filter.1 h1).2
        have := (Finset.mem_filter.1 h2).2
        omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      by_cases hu : u ∈ smallerNeighbors G c v
      · simp only [Finset.mem_union, Finset.mem_filter, hu, true_and]
        omega
      · simp [hu]
    refine ⟨fun v => ?_, hsum_step, fun v hv => ?_⟩
    · rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
      have hb := recv_stage1_basic f localF hr0 hrk (P.state G inp (1 + m) v)
        ((G.neighborFinset v).val.map fun u => P.send (1 + m) (P.state G inp (1 + m) u))
      exact ⟨hb.1.trans (ih_in v).1, hb.2.1.trans (ih_in v).2⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hv) with hlt | heq
      · have hne : (P.state G inp (1 + m) v).color.1 ≠ (1 + m) - 1 := by
          rw [(state_color_weight G w c f localF _ v).1]; omega
        have hkeep :
            (P.state G inp (1 + (m + 1)) v).lam = (P.state G inp (1 + m) v).lam ∧
            (P.state G inp (1 + (m + 1)) v).yOut = (P.state G inp (1 + m) v).yOut ∧
            (P.state G inp (1 + (m + 1)) v).decided = (P.state G inp (1 + m) v).decided := by
          rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
          exact recv_stage1_ne f localF hr0 hrk _ hne _
        rw [hkeep.1, hkeep.2.1, hkeep.2.2]
        exact ih_fin v hlt
      · have hcol : (P.state G inp (1 + m) v).color.1 = (1 + m) - 1 := by
          rw [(state_color_weight G w c f localF _ v).1]; omega
        have hdeg : (P.state G inp (1 + m) v).degL = (largerNeighbors G c v).card :=
          state_degL_of_pos G w c f localF (by omega) v
        have hwt : (P.state G inp (1 + m) v).weight = w v :=
          (state_color_weight G w c f localF _ v).2
        have hfilt_eq :
            (smallerNeighbors G c v).filter (fun u => (c u).1 + 1 < m + 1) =
              smallerNeighbors G c v := by
          ext u
          simp only [Finset.mem_filter, mem_smallerNeighbors, and_iff_left_iff_imp]
          intro hu
          have : (c u).1 < (c v).1 := hu.2
          omega
        have hnewSum : (P.state G inp (1 + (m + 1)) v).sumS =
            ∑ u ∈ smallerNeighbors G c v, (P.state G inp (1 + ((c u).1 + 1)) u).yOut := by
          rw [hsum_step v, hfilt_eq]
        have hstep : P.state G inp (1 + (m + 1)) v =
            P.recv (1 + m) (P.state G inp (1 + m) v)
              ((G.neighborFinset v).val.map fun u => P.send (1 + m) (P.state G inp (1 + m) u)) :=
          by rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
        have hrec := recv_stage1_eq f localF hr0 hrk (P.state G inp (1 + m) v) hcol
          ((G.neighborFinset v).val.map fun u => P.send (1 + m) (P.state G inp (1 + m) u))
        have hsum_raw :
            (P.state G inp (1 + (m + 1)) v).sumS =
              (P.state G inp (1 + m) v).sumS +
                (((G.neighborFinset v).val.map fun u =>
                  P.send (1 + m) (P.state G inp (1 + m) u)).filterMap fun msg =>
                    match msg with
                    | .dual cu y =>
                      if cu < (P.state G inp (1 + m) v).color then some y else none
                    | _ => none).sum := by
          rw [hstep]
          exact (recv_stage1_basic f localF hr0 hrk _ _).2.2
        have hlam_eq : (P.state G inp (1 + (m + 1)) v).lam =
            max 0 (w v - (P.state G inp (1 + (m + 1)) v).sumS) := by
          conv_lhs => rw [hstep]
          rw [hrec.1, hwt, ← hsum_raw]
        have hyout_eq : (P.state G inp (1 + (m + 1)) v).yOut =
            (if (largerNeighbors G c v).card = 0 then 0
             else if localF then (P.state G inp (1 + (m + 1)) v).lam
             else (P.state G inp (1 + (m + 1)) v).lam * (f : ℝ) /
               ((largerNeighbors G c v).card : ℝ)) := by
          conv_lhs => rw [hstep]
          rw [hrec.2.1, hdeg, hwt, ← hsum_raw, ← hlam_eq]
        have hdec_iff : ((P.state G inp (1 + (m + 1)) v).decided = true) ↔
            (P.state G inp (1 + (m + 1)) v).lam = 0 := by
          conv_lhs => rw [hstep]
          rw [hrec.2.2, hwt, ← hsum_raw, ← hlam_eq]
        refine ⟨by rw [heq], by rw [heq], by rw [heq], ?_, hyout_eq, hdec_iff⟩
        rw [hlam_eq, hnewSum]

/-- Exact characterization of Stage 1 residual weights `λ(v)`. -/
theorem sparseSetCoreLam_eq (v : V) :
    sparseSetCoreLam G w c f localF v =
      max 0 (w v - ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u) := by
  obtain ⟨_, _, hfin⟩ := stage1_invariant G w c f localF k le_rfl
  have h1 := (hfin v (c v).2).2.2.2.1
  have hsum :
      (∑ u ∈ smallerNeighbors G c v,
        ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
          (1 + ((c u).1 + 1)) u).yOut) =
      ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu := (hfin u (c u).2).2.1
    simpa [sparseSetCoreYOut, Nat.add_comm] using hu.symm
  rw [← hsum]
  simpa [sparseSetCoreLam, Nat.add_comm] using h1

/-- Exact characterization of Stage 1 outgoing dual variables `y_{v,u}`. -/
theorem sparseSetCoreYOut_eq (v : V) :
    sparseSetCoreYOut G w c f localF v =
      if (largerNeighbors G c v).card = 0 then 0
      else if localF then sparseSetCoreLam G w c f localF v
      else sparseSetCoreLam G w c f localF v * (f : ℝ) / ((largerNeighbors G c v).card : ℝ) := by
  obtain ⟨_, _, hfin⟩ := stage1_invariant G w c f localF k le_rfl
  simpa [sparseSetCoreYOut, sparseSetCoreLam, Nat.add_comm] using (hfin v (c v).2).2.2.2.2.1

theorem sparseSetCoreLam_nonneg (v : V) : 0 ≤ sparseSetCoreLam G w c f localF v := by
  rw [sparseSetCoreLam_eq]
  exact le_max_left _ _

theorem sparseSetCoreYOut_nonneg (v : V) : 0 ≤ sparseSetCoreYOut G w c f localF v := by
  rw [sparseSetCoreYOut_eq]
  have hlam := sparseSetCoreLam_nonneg G w c f localF v
  split_ifs <;> positivity

/-- Stage 2 invariant at round `k + 1 + m` (`0 ≤ m ≤ k`): every node with `k - m ≤ c(v)` has
finalized `selected`, and every node has accumulated `inCount` from selected larger-colored
neighbors with `k + 1 - m ≤ c(u)`. -/
private theorem stage2_invariant : ∀ m ≤ k,
    (∀ v : V,
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1 + m) v).inCount =
        ((largerNeighbors G c v).filter fun u =>
          k < (c u).1 + m ∧
            ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
              (k + 1 + (k - (c u).1)) u).selected = true).card) ∧
    (∀ v : V, (c v).1 + m < k →
      (((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1 + m) v).decided =
          true ↔ sparseSetCoreLam G w c f localF v = 0) ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1 + m) v).selected =
        false) ∧
    (∀ v : V, k ≤ (c v).1 + m →
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1 + m) v).decided =
        true ∧
      ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1 + m) v).selected =
        ((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u))
          (k + 1 + (k - (c v).1)) v).selected ∧
      (((sparseSetProtocolCore k f localF).state G (fun u => (c u, w u)) (k + 1 + m) v).selected =
          true ↔
        0 < sparseSetCoreLam G w c f localF v ∧
        if localF then
          (largerNeighbors G c v).card = 0 ∨
            ((largerNeighbors G c v).filter fun u =>
              ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
                (k + 1 + (k - (c u).1)) u).selected = true).card = 0
        else
          (largerNeighbors G c v).card = 0 ∨
            f * ((largerNeighbors G c v).filter fun u =>
              ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
                (k + 1 + (k - (c u).1)) u).selected = true).card <
              (largerNeighbors G c v).card)) := by
  classical
  let inp : V → Fin k × ℝ := fun u => (c u, w u)
  let P := sparseSetProtocolCore k f localF
  obtain ⟨h1_in, _, h1_fin⟩ := stage1_invariant G w c f localF k le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun v => ?_, fun v _ => ?_, fun v hv => by have := (c v).2; omega⟩
    · have hfilt : (largerNeighbors G c v).filter (fun u =>
          k < (c u).1 + 0 ∧ (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlt; have := (c u).2; omega
      rw [hfilt, Finset.card_empty]
      simpa [Nat.add_comm] using (h1_in v).1
    · refine ⟨?_, ?_⟩
      · simpa [sparseSetCoreLam, Nat.add_comm] using (h1_fin v (c v).2).2.2.2.2.2
      · simpa [Nat.add_comm] using (h1_in v).2
  | succ m ih =>
    obtain ⟨ih_cnt, ih_wait, ih_done⟩ := ih (by omega)
    have hr0 : k + 1 + m ≠ 0 := by omega
    have hrk : ¬ k + 1 + m ≤ k := by omega
    have hr2k : k + 1 + m ≤ 2 * k := by omega
    have hsub : k + 1 + m - (k + 1) = m := by omega
    have hdelta : ∀ v : V,
        ((((G.neighborFinset v).val.map fun u =>
            P.send (k + 1 + m) (P.state G inp (k + 1 + m) u)).filter fun msg =>
              (match msg with
              | .decision cu sel => sel && decide ((P.state G inp (k + 1 + m) v).color < cu)
              | _ => false) = true).card) =
          ((largerNeighbors G c v).filter fun u =>
            (c u).1 + m = k ∧
              (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true).card := by
      intro v
      have hcolv : (P.state G inp (k + 1 + m) v).color = c v :=
        (state_color_weight G w c f localF _ v).1
      rw [multiset_card_filter_map]
      refine congrArg Finset.card ?_
      ext u
      simp only [Finset.mem_filter, mem_largerNeighbors, SimpleGraph.mem_neighborFinset]
      have hsu : ∀ u : V, P.send (k + 1 + m) (P.state G inp (k + 1 + m) u) =
          if 0 < m ∧ (P.state G inp (k + 1 + m) u).color.1 = k - m then
            .decision (P.state G inp (k + 1 + m) u).color (P.state G inp (k + 1 + m) u).selected
          else .idle := fun u => by
        simpa [P, hsub] using send_stage2 f localF hr0 hrk hr2k (P.state G inp (k + 1 + m) u)
      constructor
      · rintro ⟨huv, hmsg⟩
        rw [hsu u, (state_color_weight G w c f localF _ u).1, hcolv] at hmsg
        by_cases hcond : 0 < m ∧ (c u).1 = k - m
        · simp only [hcond, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hmsg
          have hcm : (c u).1 + m = k := by have := (c u).2; omega
          have hsel : (P.state G inp (k + 1 + m) u).selected =
              (P.state G inp (k + 1 + (k - (c u).1)) u).selected := (ih_done u (by omega)).2.1
          exact ⟨⟨huv, hmsg.2⟩, hcm, hsel ▸ hmsg.1⟩
        · simp only [hcond, ↓reduceIte] at hmsg
          simp at hmsg
      · rintro ⟨⟨huv, hlt⟩, hcm, hsel⟩
        refine ⟨huv, ?_⟩
        rw [hsu u, (state_color_weight G w c f localF _ u).1, hcolv]
        have hcond : 0 < m ∧ (c u).1 = k - m := by have := (c u).2; omega
        have hsel' : (P.state G inp (k + 1 + m) u).selected = true := by
          rw [(ih_done u (by omega)).2.1]; exact hsel
        simp [hcond, hsel', hlt]
    have hcnt_step : ∀ v : V,
        (P.state G inp (k + 1 + (m + 1)) v).inCount =
          ((largerNeighbors G c v).filter fun u =>
            k < (c u).1 + (m + 1) ∧
              (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true).card := by
      intro v
      have hst : (P.state G inp (k + 1 + (m + 1)) v).inCount =
          (P.state G inp (k + 1 + m) v).inCount +
            (((G.neighborFinset v).val.map fun u =>
              P.send (k + 1 + m) (P.state G inp (k + 1 + m) u)).filter fun msg =>
                (match msg with
                | .decision cu sel => sel && decide ((P.state G inp (k + 1 + m) v).color < cu)
                | _ => false) = true).card := by
        rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
        exact recv_stage2_inCount f localF hr0 hrk hr2k _ _
      rw [hst, ih_cnt v, hdelta v]
      have hdisj : Disjoint
          ((largerNeighbors G c v).filter fun u =>
            k < (c u).1 + m ∧ (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true)
          ((largerNeighbors G c v).filter fun u =>
            (c u).1 + m = k ∧ (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have := (Finset.mem_filter.1 h1).2.1
        have := (Finset.mem_filter.1 h2).2.1
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      refine congrArg Finset.card ?_
      ext u
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hL, h1, hs⟩ | ⟨hL, h2, hs⟩) <;> exact ⟨hL, by omega, hs⟩
      · rintro ⟨hL, hlt, hs⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with h1 | h2
        · exact Or.inl ⟨hL, h1, hs⟩
        · exact Or.inr ⟨hL, h2.symm, hs⟩
    refine ⟨hcnt_step, fun v hv => ?_, fun v hv => ?_⟩
    · have hne : (P.state G inp (k + 1 + m) v).color.1 ≠ k - 1 - (k + 1 + m - (k + 1)) := by
        rw [(state_color_weight G w c f localF _ v).1]; omega
      have hkeep :
          (P.state G inp (k + 1 + (m + 1)) v).decided =
            (P.state G inp (k + 1 + m) v).decided ∧
          (P.state G inp (k + 1 + (m + 1)) v).selected =
            (P.state G inp (k + 1 + m) v).selected := by
        rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
        exact recv_stage2_ne f localF hr0 hrk hr2k _ hne _
      rw [hkeep.1, hkeep.2]
      exact ih_wait v (by omega)
    · rcases Nat.lt_or_eq_of_le hv with hlt | heq
      · have hne : (P.state G inp (k + 1 + m) v).color.1 ≠ k - 1 - (k + 1 + m - (k + 1)) := by
          rw [(state_color_weight G w c f localF _ v).1]; omega
        have hkeep :
            (P.state G inp (k + 1 + (m + 1)) v).decided =
              (P.state G inp (k + 1 + m) v).decided ∧
            (P.state G inp (k + 1 + (m + 1)) v).selected =
              (P.state G inp (k + 1 + m) v).selected := by
          rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
          exact recv_stage2_ne f localF hr0 hrk hr2k _ hne _
        rw [hkeep.1, hkeep.2]
        exact ih_done v (by omega)
      · have hcol : (P.state G inp (k + 1 + m) v).color.1 = k - 1 - (k + 1 + m - (k + 1)) := by
          rw [(state_color_weight G w c f localF _ v).1]; omega
        have hdeg : (P.state G inp (k + 1 + m) v).degL = (largerNeighbors G c v).card :=
          state_degL_of_pos G w c f localF (by omega) v
        have hdec : (P.state G inp (k + 1 + m) v).decided = true ↔
            sparseSetCoreLam G w c f localF v = 0 := (ih_wait v (by omega)).1
        have hm_eq : m + 1 = k - (c v).1 := by omega
        have hfilt_eq :
            ((largerNeighbors G c v).filter fun u =>
              k < (c u).1 + (m + 1) ∧
                (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true) =
            ((largerNeighbors G c v).filter fun u =>
              (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true) := by
          ext u
          simp only [Finset.mem_filter, mem_largerNeighbors]
          constructor
          · rintro ⟨hL, _, hs⟩; exact ⟨hL, hs⟩
          · rintro ⟨hL, hs⟩
            have : (c v).1 < (c u).1 := hL.2
            exact ⟨hL, by omega, hs⟩
        have hcntv : (P.state G inp (k + 1 + (m + 1)) v).inCount =
            ((largerNeighbors G c v).filter fun u =>
              (P.state G inp (k + 1 + (k - (c u).1)) u).selected = true).card := by
          rw [hcnt_step v, hfilt_eq]
        have hstep : P.state G inp (k + 1 + (m + 1)) v =
            P.recv (k + 1 + m) (P.state G inp (k + 1 + m) v)
              ((G.neighborFinset v).val.map fun u =>
                P.send (k + 1 + m) (P.state G inp (k + 1 + m) u)) :=
          by rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
        have hstep_raw := recv_stage2_eq f localF hr0 hrk hr2k (P.state G inp (k + 1 + m) v) hcol
          ((G.neighborFinset v).val.map fun u => P.send (k + 1 + m) (P.state G inp (k + 1 + m) u))
        have hcnt_raw :
            (P.state G inp (k + 1 + (m + 1)) v).inCount =
              (P.state G inp (k + 1 + m) v).inCount +
                (((G.neighborFinset v).val.map fun u =>
                  P.send (k + 1 + m) (P.state G inp (k + 1 + m) u)).filter fun msg =>
                    (match msg with
                    | .decision cu sel => sel && decide ((P.state G inp (k + 1 + m) v).color < cu)
                    | _ => false) = true).card := by
          rw [hstep]
          exact recv_stage2_inCount f localF hr0 hrk hr2k _ _
        have hstep_dec : (P.state G inp (k + 1 + (m + 1)) v).decided = true ∧
            (P.state G inp (k + 1 + (m + 1)) v).selected =
              (if (P.state G inp (k + 1 + m) v).decided then false
               else if localF then
                 decide ((largerNeighbors G c v).card = 0 ∨
                   (P.state G inp (k + 1 + (m + 1)) v).inCount = 0)
               else
                 decide ((largerNeighbors G c v).card = 0 ∨
                   f * (P.state G inp (k + 1 + (m + 1)) v).inCount <
                     (largerNeighbors G c v).card)) := by
          refine ⟨?_, ?_⟩
          · rw [hstep, hstep_raw.1]
          · conv_lhs => rw [hstep]
            rw [hstep_raw.2, hdeg, ← hcnt_raw]
        refine ⟨hstep_dec.1, by rw [hm_eq], ?_⟩
        rw [hstep_dec.2, hcntv]
        have hlam_nn := sparseSetCoreLam_nonneg G w c f localF v
        by_cases hlam0 : sparseSetCoreLam G w c f localF v = 0
        · have hdt : (P.state G inp (k + 1 + m) v).decided = true := hdec.2 hlam0
          simp [hlam0, hdt]
        · have hdf : (P.state G inp (k + 1 + m) v).decided = false :=
            Bool.eq_false_iff.2 (mt hdec.1 hlam0)
          have hlam_pos : 0 < sparseSetCoreLam G w c f localF v :=
            lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
          cases localF <;> simp [hdf, hlam_pos, P, inp]

/-- Exact characterization of membership in the selected set `X` returned by
`sparseSetProtocolCore`. -/
theorem mem_sparseSetCoreSet_iff [DecidableEq V] (v : V) :
    v ∈ sparseSetCoreSet G w c f localF ↔
      0 < sparseSetCoreLam G w c f localF v ∧
      if localF then
        (largerNeighbors G c v).card = 0 ∨
          (sparseSetCoreSet G w c f localF ∩ largerNeighbors G c v).card = 0
      else
        (largerNeighbors G c v).card = 0 ∨
          f * (sparseSetCoreSet G w c f localF ∩ largerNeighbors G c v).card <
            (largerNeighbors G c v).card := by
  obtain ⟨_, _, hdone⟩ := stage2_invariant G w c f localF k le_rfl
  have hrun : ∀ u : V,
      (sparseSetProtocolCore k f localF).run G (fun z => (c z, w z)) (sparseSetRounds k) u =
        ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z)) (k + 1 + k) u).selected :=
    fun u => by
      rw [BroadcastProtocol.run, sparseSetRounds, show 2 * k + 1 = k + 1 + k by omega]
      rfl
  have hset : ∀ v : V,
      ((largerNeighbors G c v).filter fun u =>
        ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z))
          (k + 1 + (k - (c u).1)) u).selected = true) =
        sparseSetCoreSet G w c f localF ∩ largerNeighbors G c v := by
    intro v
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, sparseSetCoreSet, Finset.mem_univ, true_and,
      hrun u]
    have hsel_eq := (hdone u (by omega)).2.1
    rw [hsel_eq]
    exact and_comm
  have hmem : v ∈ sparseSetCoreSet G w c f localF ↔
      ((sparseSetProtocolCore k f localF).state G (fun z => (c z, w z)) (k + 1 + k) v).selected =
        true := by
    simp [sparseSetCoreSet, hrun v]
  rw [hmem, (hdone v (by omega)).2.2, hset v]

theorem sparseSetCoreState_weight (inp : V → Fin k × ℝ) (r : ℕ) (v : V) :
    ((sparseSetProtocolCore k f localF).state G inp r v).weight = (inp v).2 := by
  have hrecv : ∀ (t : ℕ) (s : SparseSetState k) (ms : Multiset (SparseSetMsg k)),
      ((sparseSetProtocolCore k f localF).recv t s ms).weight = s.weight := by
    intro t s ms
    unfold sparseSetProtocolCore
    dsimp only
    split_ifs <;> rfl
  induction r with
  | zero => rfl
  | succ r ihr => rw [BroadcastProtocol.state_succ, hrecv, ihr]

theorem mem_sparseSetSet_iff [DecidableEq V] (v : V) :
    v ∈ sparseSetSet G w c f ↔
      0 < sparseSetLam G w c f v ∧
      ((largerNeighbors G c v).card = 0 ∨
        f * (sparseSetSet G w c f ∩ largerNeighbors G c v).card <
          (largerNeighbors G c v).card) := by
  simpa using mem_sparseSetCoreSet_iff G w c f false v

end Simulation

end SparseSetProtocol

end Papers.arxiv_2402_09011
