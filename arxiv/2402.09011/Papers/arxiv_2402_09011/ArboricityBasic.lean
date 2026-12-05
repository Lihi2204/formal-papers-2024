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

public import Papers.arxiv_2402_09011.ArbdefectiveColoring
public import Papers.arxiv_2402_09011.BEPartition
public import Papers.arxiv_2402_09011.SparseSetAnalysis

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Bounded-Arboricity MWIS Approximations (Section 4.1 & Section 4.3)

This module formalizes Section 4.1 (`Algorithm 3`, `Theorem 4.1 / 1.2`, `Theorem 4.2 / 1.3`) and
the Section 4.3 unknown-arboricity lifting (`main.tex:449-496, 587-597`):

1. **Zero-bandwidth context threading (`withContext`) and reusable `BE_Partition` + per-layer
   coloring composition (`beLayerColoringProtocol`)**: runs `BE_Partition` followed by any
   per-layer `BroadcastProtocol` `COL` in parallel across all layers (`onFilteredSubgraph`).
2. **Algorithm 3 (`alg:bounded-coloring`) & Theorem 4.1 / 1.2 (`theorem:simple-arboricity`)**:
   `simpleArboricityProtocol` computes a `δ = ⌊(2 + ε) * a⌋`-approximation `X` with
   `2 * δ * w(X) ≥ w(V)` in `O_ε(a * log n + log* N)` synchronous `CONGEST` rounds whenever
   `arboricity G ≤ a` (`a ≥ 1`, `ε > 0`).
3. **Theorem 4.2 / 1.3 (`theorem:trade-off-alpha`)**: `tradeOffAlphaProtocol` parameterized by any
   black-box `(δ + 1)`-coloring `CONGEST` protocol `COL` running in `T_col` rounds computes a
   `2 * δ ^ 2 = O(α²)`-approximation in `O_ε(log n + T_col + √(α * log n))` synchronous `CONGEST`
   rounds (together with a concrete instantiation using `linearDeltaPlusOneProtocol`).
4. **Section 4.3 unknown-`α` lifting (`main.tex:587-597`)**: combining
   `bePartitionUnknownAlphaProtocol` with `unknownAlphaColorOffset` yields a `⌊(2 + ε) * α⌋`-bounded
   coloring using at most `O_ε(α * (log α + 1) * (log n + 1))` colors without knowing `α`, giving
   the unknown-`α` versions of Theorems 4.1 and 4.2 via `betaApproxNoKnowledge_spec` and
   `tradeOffBeta_spec`.

## Main definitions

* `withContext`, `beLayerColoringProtocol`, `beLayerColoringRounds`: protocol combinators.
* `simpleArboricityProtocol`, `simpleArboricityRounds`: Algorithm 3 (`alg:bounded-coloring`).
* `tradeOffAlphaProtocol`, `tradeOffAlphaRounds`: Theorem 4.2 (`theorem:trade-off-alpha`).
* `unknownAlphaColorOffset`: Section 4.3 unknown-`α` global color indexing.

## Main results

* `simpleArboricity_spec`, `theorem_simple_arboricity`: Theorem 4.1 / 1.2
  (`theorem:simple-arboricity`).
* `tradeOffAlpha_spec`, `tradeOffAlpha_linearColoring`: Theorem 4.2 / 1.3
  (`theorem:trade-off-alpha`).
* `unknownAlpha_simple_arboricity_spec`, `unknownAlpha_tradeOff_spec`: Section 4.3 unknown-`α`
  lifting of Theorems 4.1 and 4.2.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

section ProtocolCombinators

/-- Carry an immutable local context `C` alongside any `BroadcastProtocol` with zero extra
communication bandwidth. -/
@[expose] def withContext {C I S M O : Type*} (P : BroadcastProtocol I S M O) :
    BroadcastProtocol (C × I) (C × S) M (C × O) where
  init p := (p.1, P.init p.2)
  send r s := P.send r s.2
  recv r s msgs := (s.1, P.recv r s.2 msgs)
  output s := (s.1, P.output s.2)

theorem protocolHasCongestBandwidth_withContext {C I S M O : Type*}
    {P : BroadcastProtocol I S M O} {w b r : ℕ}
    (hP : ProtocolHasCongestBandwidth P w b r) :
    ProtocolHasCongestBandwidth (withContext (C := C) P) w b r :=
  hP

theorem withContext_state {V C I S M O : Type*} [Fintype V]
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ctx : V → C) (x : V → I) (r : ℕ) (v : V) :
    (withContext P).state G (fun u => (ctx u, x u)) r v = (ctx v, P.state G x r v) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (((withContext P).state G (fun u => (ctx u, x u)) r v).1,
      P.recv r ((withContext P).state G (fun u => (ctx u, x u)) r v).2
        ((G.neighborFinset v).val.map fun w =>
          P.send r ((withContext P).state G (fun u => (ctx u, x u)) r w).2)) = _
    rw [ih v]
    congr 1
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih w]

theorem withContext_run {V C I S M O : Type*} [Fintype V]
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ctx : V → C) (x : V → I) (r : ℕ) (v : V) :
    (withContext P).run G (fun u => (ctx u, x u)) r v = (ctx v, P.run G x r v) := by
  change (((withContext P).state G (fun u => (ctx u, x u)) r v).1,
    P.output ((withContext P).state G (fun u => (ctx u, x u)) r v).2) = _
  rw [withContext_state]
  rfl

/-- Decode an `Option ℕ` layer output into `Fin ℓ` (defaulting to `0` if out of range). -/
@[expose] def layerFromOption (ℓ : ℕ) (hℓ : 0 < ℓ) : Option ℕ → Fin ℓ
  | some i => if h : i < ℓ then ⟨i, h⟩ else ⟨0, hℓ⟩
  | none => ⟨0, hℓ⟩

/-- Generalization of `bePartition_spec` to any known upper bound `n ≥ Fintype.card V` on the
vertex count (used in Algorithm 4 when running `BE_Partition` on induced subgraphs `G(X_t)`). -/
theorem bePartition_spec_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : Fintype.card V ≤ n) {a ε : ℝ}
    (ha_pos : 0 < a) (ha : (arboricity G : ℝ) ≤ a) (hε : 0 < ε) :
    let ℓ := bePartitionRounds n ε
    let thresh := beThreshold a ε
    ∃ layer : V → Fin ℓ,
      (∀ v : V, (bePartitionProtocol thresh).run G (fun _ => ()) ℓ v = some (layer v).1) ∧
      ∀ v : V, ((G.neighborFinset v).filter fun u => layer v ≤ layer u).card ≤ thresh := by
  classical
  intro ℓ thresh
  obtain ⟨_, layer₀, hrun₀, hdeg₀⟩ := bePartition_spec G ha_pos ha hε
  let ℓ₀ := bePartitionRounds (Fintype.card V) ε
  have hle : ℓ₀ ≤ ℓ := bePartitionRounds_mono hn hε
  let layer : V → Fin ℓ := fun v => ⟨(layer₀ v).1, lt_of_lt_of_le (layer₀ v).2 hle⟩
  refine ⟨layer, fun v => ?_, fun v => ?_⟩
  · have hjoin : ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ₀ v).joined = true := by
      have hr := hrun₀ v
      change (if ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ₀ v).joined then
          some ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ₀ v).layer else none) =
        some (layer₀ v).1 at hr
      cases hj : ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ₀ v).joined
      · simp [hj] at hr
      · rfl
    have hst := (bePartition_joined_spec G thresh ℓ₀ v hjoin).2.2.2 ℓ hle
    change (bePartitionProtocol thresh).output
      ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ v) = some (layer₀ v).1
    rw [hst]
    exact hrun₀ v
  · exact hdeg₀ v

/-- Reusable Stage 1 + Stage 2 `CONGEST` protocol: runs `BE_Partition` for
`ℓ = bePartitionRounds n ε` rounds with threshold `thresh`, then runs a per-layer coloring
protocol `COL` in parallel across all layers (`onFilteredSubgraph sameLayerKeep COL`) for `T_col`
rounds, outputting the combined lexicographic color `Fin (ℓ * C)` paired with `w : ℝ`. -/
@[expose] noncomputable def beLayerColoringProtocol (n N thresh C : ℕ) (ε : ℝ)
    {S_col M_col : Type*} (COL : BroadcastProtocol (Fin N) S_col M_col (Fin C)) :
    BroadcastProtocol (Fin N × ℝ)
      (((Fin N × ℝ) × BEPartitionState) ×
        ((ℝ × Fin (bePartitionRounds n ε)) × (Fin (bePartitionRounds n ε) × S_col)))
      (Bool ⊕ (Fin (bePartitionRounds n ε) × M_col))
      (Fin (bePartitionRounds n ε * C) × ℝ) :=
  let ℓ := bePartitionRounds n ε
  let stage1 : BroadcastProtocol (Fin N × ℝ) ((Fin N × ℝ) × BEPartitionState) Bool
      ((ℝ × Fin ℓ) × (Fin ℓ × Fin N)) :=
    ((withContext (C := Fin N × ℝ) (bePartitionProtocol thresh)).comapInput
      (fun p : Fin N × ℝ => (p, ()))).mapOutput fun q =>
        let l := layerFromOption ℓ (bePartitionRounds_pos n ε) q.2
        ((q.1.2, l), (l, q.1.1))
  let stage2 : BroadcastProtocol ((ℝ × Fin ℓ) × (Fin ℓ × Fin N))
      ((ℝ × Fin ℓ) × (Fin ℓ × S_col)) (Fin ℓ × M_col) (Fin (ℓ * C) × ℝ) :=
    (withContext (C := ℝ × Fin ℓ) (onFilteredSubgraph sameLayerKeep COL)).mapOutput fun q =>
      (⟨q.1.2.1 * C + q.2.1, by
        have h1 : q.1.2.1 + 1 ≤ ℓ := q.1.2.2
        have h2 : q.2.1 < C := q.2.2
        nlinarith⟩, q.1.1)
  stage1.seq ℓ stage2

/-- Total synchronous `CONGEST` round count of `beLayerColoringProtocol`. -/
@[expose] noncomputable def beLayerColoringRounds (n : ℕ) (ε : ℝ) (T_col : ℕ) : ℕ :=
  bePartitionRounds n ε + T_col

theorem beLayerColoringRounds_eq (n : ℕ) (ε : ℝ) (T_col : ℕ) :
    beLayerColoringRounds n ε T_col = bePartitionRounds n ε + T_col :=
  rfl

theorem protocolHasCongestBandwidth_beLayerColoring (n N thresh C : ℕ) (ε : ℝ)
    {S_col M_col : Type*} {COL : BroadcastProtocol (Fin N) S_col M_col (Fin C)}
    {w_col b_col r_col : ℕ} (hCOL : ProtocolHasCongestBandwidth COL w_col b_col r_col) :
    ProtocolHasCongestBandwidth (beLayerColoringProtocol n N thresh C ε COL)
      (w_col + 4) (max (max 4 (bePartitionRounds n ε)) b_col) r_col := by
  let ℓ := bePartitionRounds n ε
  have h1 : HasCongestBandwidth Bool 1 2 0 := protocolHasCongestBandwidth_bePartition thresh
  have h2 : HasCongestBandwidth (Fin ℓ × M_col) (1 + w_col + 2)
      (max (max 2 1) (max ℓ b_col)) (0 + r_col) :=
    protocolHasCongestBandwidth_onFilteredSubgraph (keep := sameLayerKeep)
      (hasCongestBandwidth_fin ℓ) hCOL
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  omega

theorem beLayerColoring_run {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n N thresh C : ℕ} {ε : ℝ} {S_col M_col : Type*}
    (COL : BroadcastProtocol (Fin N) S_col M_col (Fin C)) (T_col : ℕ)
    (uid : V → Fin N) (w : V → ℝ)
    {layer : V → Fin (bePartitionRounds n ε)}
    (hlayer : ∀ v : V,
      (bePartitionProtocol thresh).run G (fun _ => ()) (bePartitionRounds n ε) v =
        some (layer v).1) :
    ∀ v : V,
      (beLayerColoringProtocol n N thresh C ε COL).run G (fun u => (uid u, w u))
        (beLayerColoringRounds n ε T_col) v =
      (combineLayerAndColoring layer
          (COL.run (layerSubgraph G layer) uid T_col) v, w v) := by
  intro v
  let ℓ := bePartitionRounds n ε
  let stage1 := ((withContext (C := Fin N × ℝ) (bePartitionProtocol thresh)).comapInput
    (fun p : Fin N × ℝ => (p, ()))).mapOutput fun q =>
      let l := layerFromOption ℓ (bePartitionRounds_pos n ε) q.2
      ((q.1.2, l), (l, q.1.1))
  have hstage1 : ∀ u : V,
      stage1.run G (fun z => (uid z, w z)) ℓ u = ((w u, layer u), (layer u, uid u)) := by
    intro u
    dsimp only [stage1]
    rw [BroadcastProtocol.mapOutput_run, BroadcastProtocol.comapInput_run]
    have hctx := withContext_run (bePartitionProtocol thresh) G (fun z => (uid z, w z))
      (fun _ => ()) ℓ u
    have hcomp : (fun p : Fin N × ℝ => (p, ())) ∘ (fun z : V => (uid z, w z)) =
        fun z => ((uid z, w z), ()) := rfl
    rw [hcomp, hctx, hlayer u]
    have hlt : (layer u).1 < ℓ := (layer u).2
    simp only [layerFromOption, hlt, ↓reduceDIte]
    rfl
  rw [beLayerColoringProtocol, beLayerColoringRounds, BroadcastProtocol.seq_run]
  have hinp : stage1.run G (fun z => (uid z, w z)) ℓ =
      fun u => ((w u, layer u), (layer u, uid u)) := funext hstage1
  change ((withContext (C := ℝ × Fin ℓ) (onFilteredSubgraph sameLayerKeep COL)).mapOutput _).run G
    (stage1.run G (fun z => (uid z, w z)) ℓ) T_col v = _
  rw [hinp, BroadcastProtocol.mapOutput_run, withContext_run,
    onFilteredSubgraph_run COL G layer sameLayerKeep sameLayerKeep_symm uid T_col v]
  rfl

end ProtocolCombinators

/-! ### 1. Algorithm 3 (`alg:bounded-coloring`) & Theorem 4.1 / 1.2 (`theorem:simple-arboricity`) -/

section SimpleArboricity

/-- **Algorithm 3 (`alg:bounded-coloring`, `main.tex:465-475`)**: runs `BE_Partition(a, ε)` to
partition `V` into `ℓ = O_ε(log n)` layers of internal degree `≤ δ = ⌊(2 + ε) * a⌋`, colors all
layers in parallel with `linearDeltaPlusOneProtocol δ N`, and invokes `Sparse_Set(c, δ)`. -/
@[expose] noncomputable def simpleArboricityProtocol (n N : ℕ) (a ε : ℝ) :=
  let δ := beThreshold a ε
  let ℓ := bePartitionRounds n ε
  (beLayerColoringProtocol n N δ (δ + 1) ε (linearDeltaPlusOneProtocol δ N)).seq
    (beLayerColoringRounds n ε (linearDeltaPlusOneRounds δ N))
    (sparseSetProtocol (ℓ * (δ + 1)) δ)

/-- Total synchronous `CONGEST` rounds of `simpleArboricityProtocol n N a ε`. -/
@[expose] noncomputable def simpleArboricityRounds (n N : ℕ) (a ε : ℝ) : ℕ :=
  let δ := beThreshold a ε
  let ℓ := bePartitionRounds n ε
  beLayerColoringRounds n ε (linearDeltaPlusOneRounds δ N) + sparseSetRounds (ℓ * (δ + 1))

theorem simpleArboricityRounds_le (n N : ℕ) (a ε : ℝ) :
    let δ := beThreshold a ε
    let ℓ := bePartitionRounds n ε
    simpleArboricityRounds n N a ε ≤
      ℓ + (2 * Nat.logStar N + 512 * δ + 519) + (2 * (ℓ * (δ + 1)) + 2) := by
  intro δ ℓ
  dsimp only [simpleArboricityRounds, beLayerColoringRounds, δ, ℓ]
  rw [sparseSetRounds_eq]
  have h1 := linearDeltaPlusOneRounds_le (beThreshold a ε) N
  omega

theorem protocolHasCongestBandwidth_simpleArboricity (n N : ℕ) (a ε : ℝ) :
    let δ := beThreshold a ε
    let ℓ := bePartitionRounds n ε
    ProtocolHasCongestBandwidth (simpleArboricityProtocol n N a ε)
      8 (max (max 4 (ℓ * (δ + 1))) (max (max 2 N) (begPrime (δ + 1)))) 1 := by
  intro δ ℓ
  have h1 := protocolHasCongestBandwidth_beLayerColoring n N δ (δ + 1) ε
    (protocolHasCongestBandwidth_linearDeltaPlusOne δ N)
  have h2 := protocolHasCongestBandwidth_sparseSetProtocol (ℓ * (δ + 1)) δ
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  have hℓ_le : ℓ ≤ ℓ * (δ + 1) := Nat.le_mul_of_pos_right ℓ (Nat.succ_pos δ)
  omega

/-- **Algorithm 3 General Real-Arboricity-Bound Specification** (used both for Theorem 4.1 and as
the base step `t = k - 1` of Algorithm 4 on `G(X_{k-1})` with `a = α ^ (1 / k)`): for any graph
`G` with `Fintype.card V ≤ n`, `(arboricity G : ℝ) ≤ a` (`1 ≤ a`), `ε > 0`, injective UIDs
`uid : V → Fin N`, and weights `w : V → ℝ`, `simpleArboricityProtocol n N a ε` runs in
`O_ε(a * log n + log* N)` `CONGEST` rounds and outputs an independent set `X` satisfying
`IsApproxMWIS G w δ X` and `2 * δ * w(X) ≥ w(V)` where `δ = ⌊(2 + ε) * a⌋`. -/
theorem simpleArboricity_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n N : ℕ} (hn : Fintype.card V ≤ n) {a ε : ℝ} (ha1 : 1 ≤ a) (ha : (arboricity G : ℝ) ≤ a)
    (hε : 0 < ε) (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) :
    let δ := beThreshold a ε
    let ℓ := bePartitionRounds n ε
    let X := Finset.univ.filter fun v =>
      (simpleArboricityProtocol n N a ε).run G (fun u => (uid u, w u))
        (simpleArboricityRounds n N a ε) v = true
    ProtocolHasCongestBandwidth (simpleArboricityProtocol n N a ε)
      8 (max (max 4 (ℓ * (δ + 1))) (max (max 2 N) (begPrime (δ + 1)))) 1 ∧
    simpleArboricityRounds n N a ε ≤
      ℓ + (2 * Nat.logStar N + 512 * δ + 519) + (2 * (ℓ * (δ + 1)) + 2) ∧
    IsApproxMWIS G w (δ : ℝ) X ∧
    weightSum w Finset.univ ≤ 2 * (δ : ℝ) * weightSum w X := by
  intro δ ℓ X
  refine ⟨protocolHasCongestBandwidth_simpleArboricity n N a ε,
    simpleArboricityRounds_le n N a ε, ?_⟩
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hδ_pos : 0 < δ := by
    have h2 : (2 : ℝ) ≤ (2 + ε) * a := by nlinarith
    have hle : 2 ≤ δ := Nat.le_floor h2
    omega
  obtain ⟨layer, hrun_layer, hdeg_layer⟩ := bePartition_spec_of_card_le G hn ha_pos ha hε
  have hmax : (layerSubgraph G layer).maxDegree ≤ δ :=
    layerSubgraph_maxDegree_le G layer hdeg_layer
  obtain ⟨_, hprop_layer⟩ := linearDeltaPlusOne_spec (layerSubgraph G layer) hmax uid huid
  let col : V → Fin (δ + 1) :=
    (linearDeltaPlusOneProtocol δ N).run (layerSubgraph G layer) uid (linearDeltaPlusOneRounds δ N)
  let c : V → Fin (ℓ * (δ + 1)) := combineLayerAndColoring layer col
  have hc_bounded : IsBetaBoundedColoring G δ c :=
    isBetaBoundedColoring_combineLayerAndColoring hdeg_layer fun u v huv hlu =>
      hprop_layer u v ⟨huv, decide_eq_true hlu⟩
  have hbeta := betaApprox_spec G w c hδ_pos hc_bounded
  have hX_eq : X = sparseSetSet G w c δ := by
    ext v
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [simpleArboricityProtocol, simpleArboricityRounds, BroadcastProtocol.seq_run]
    have hpre :
        (beLayerColoringProtocol n N δ (δ + 1) ε (linearDeltaPlusOneProtocol δ N)).run G
          (fun u => (uid u, w u)) (beLayerColoringRounds n ε (linearDeltaPlusOneRounds δ N)) =
        fun u => (c u, w u) :=
      funext (beLayerColoring_run G (linearDeltaPlusOneProtocol δ N)
        (linearDeltaPlusOneRounds δ N) uid w hrun_layer)
    rw [hpre]
    exact (mem_sparseSetCoreSet_run_iff G w c δ false v).symm
  rw [hX_eq]
  exact ⟨hbeta.2.1, hbeta.2.2⟩

/-- **Theorem 4.1 / Theorem 1.2 (`theorem:simple-arboricity`, `main.tex:186-188, 459-461`)**:
for any constant `ε > 0` and any graph `G` of arboricity at most `α` (`1 ≤ α`), Algorithm 3
(`simpleArboricityProtocol`) computes a `⌊(2 + ε) * α⌋`-approximation `X` for MWIS satisfying
`2 * ⌊(2 + ε) * α⌋ * w(X) ≥ w(V)` in `O_ε(α * log n + log* N)` synchronous `CONGEST` rounds. -/
theorem theorem_simple_arboricity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) {ε : ℝ} (hε : 0 < ε)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) :
    let n := Fintype.card V
    let δ := Nat.floor ((2 + ε) * (α : ℝ))
    let ℓ := bePartitionRounds n ε
    let X := Finset.univ.filter fun v =>
      (simpleArboricityProtocol n N (α : ℝ) ε).run G (fun u => (uid u, w u))
        (simpleArboricityRounds n N (α : ℝ) ε) v = true
    ProtocolHasCongestBandwidth (simpleArboricityProtocol n N (α : ℝ) ε)
      8 (max (max 4 (ℓ * (δ + 1))) (max (max 2 N) (begPrime (δ + 1)))) 1 ∧
    simpleArboricityRounds n N (α : ℝ) ε ≤
      ℓ + (2 * Nat.logStar N + 512 * δ + 519) + (2 * (ℓ * (δ + 1)) + 2) ∧
    IsApproxMWIS G w (δ : ℝ) X ∧
    weightSum w Finset.univ ≤ 2 * (δ : ℝ) * weightSum w X :=
  simpleArboricity_spec G le_rfl (Nat.one_le_cast.2 hα) (Nat.cast_le.2 harb) hε uid huid w

end SimpleArboricity

/-! ### 2. Theorem 4.2 / 1.3 (`theorem:trade-off-alpha`, `main.tex:190-194, 491-495`) -/

section TradeOffAlpha

/-- **Theorem 4.2 / 1.3 protocol**: runs `BE_Partition(α, ε)`, colors all layers in parallel with
any black-box `(δ + 1)`-coloring `CONGEST` protocol `COL` (`T_col` rounds), and invokes Algorithm 2
(`tradeOffBetaProtocol`). -/
@[expose] noncomputable def tradeOffAlphaProtocol (n N : ℕ) (a ε : ℝ)
    {S_col M_col : Type*} (COL : BroadcastProtocol (Fin N) S_col M_col (Fin (beThreshold a ε + 1)))
    (T_col : ℕ) :=
  let δ := beThreshold a ε
  let ℓ := bePartitionRounds n ε
  (beLayerColoringProtocol n N δ (δ + 1) ε COL).seq
    (beLayerColoringRounds n ε T_col)
    (tradeOffBetaProtocol (ℓ * (δ + 1)) δ)

/-- Total synchronous `CONGEST` round count of `tradeOffAlphaProtocol` (Theorem 4.2 / 1.3). -/
@[expose] noncomputable def tradeOffAlphaRounds (n : ℕ) (a ε : ℝ) (T_col : ℕ) : ℕ :=
  let δ := beThreshold a ε
  let ℓ := bePartitionRounds n ε
  beLayerColoringRounds n ε T_col + tradeOffBetaRounds (ℓ * (δ + 1))

theorem tradeOffAlphaRounds_le (n : ℕ) (a ε : ℝ) (T_col : ℕ) :
    let δ := beThreshold a ε
    let ℓ := bePartitionRounds n ε
    tradeOffAlphaRounds n a ε T_col ≤ ℓ + T_col + (4 * Nat.sqrt (ℓ * (δ + 1)) + 6) := by
  intro δ ℓ
  dsimp only [tradeOffAlphaRounds, beLayerColoringRounds, δ, ℓ]
  have h1 := tradeOffBetaRounds_le (bePartitionRounds n ε * (beThreshold a ε + 1))
  omega

theorem protocolHasCongestBandwidth_tradeOffAlpha (n N : ℕ) (a ε : ℝ)
    {S_col M_col : Type*} {COL : BroadcastProtocol (Fin N) S_col M_col (Fin (beThreshold a ε + 1))}
    (T_col : ℕ) {w_col b_col r_col : ℕ}
    (hCOL : ProtocolHasCongestBandwidth COL w_col b_col r_col) :
    let δ := beThreshold a ε
    let ℓ := bePartitionRounds n ε
    ProtocolHasCongestBandwidth (tradeOffAlphaProtocol n N a ε COL T_col)
      (max (w_col + 4) 7 + 1)
      (max (max 4 (max ℓ (ceilSqrt (ℓ * (δ + 1))))) b_col)
      (max r_col 1) := by
  intro δ ℓ
  have h1 := protocolHasCongestBandwidth_beLayerColoring n N δ (δ + 1) ε hCOL
  have h2 := protocolHasCongestBandwidth_tradeOffBeta (ℓ * (δ + 1)) δ
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  omega

/-- **Theorem 4.2 / Theorem 1.3 (`theorem:trade-off-alpha`, `main.tex:190-194, 491-495`)**: given
any deterministic `(δ + 1)`-coloring `CONGEST` protocol `COL` running in `T_col` rounds on graphs
of maximum degree `≤ δ = ⌊(2 + ε) * α⌋`, `tradeOffAlphaProtocol` computes a
`2 * δ ^ 2 = O(α²)`-approximation for MWIS in
`O_ε(log n + T_col + √(α * log n))` synchronous `CONGEST` rounds. -/
theorem tradeOffAlpha_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) {ε : ℝ} (hε : 0 < ε)
    {S_col M_col : Type*}
    (COL : BroadcastProtocol (Fin N) S_col M_col (Fin (beThreshold (α : ℝ) ε + 1)))
    (T_col : ℕ) {w_col b_col r_col : ℕ}
    (hCOL_bw : ProtocolHasCongestBandwidth COL w_col b_col r_col)
    (uid : V → Fin N)
    (hCOL_corr : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
      H.maxDegree ≤ beThreshold (α : ℝ) ε →
      IsProperNodeColoring H (COL.run H uid T_col))
    (w : V → ℝ) :
    let n := Fintype.card V
    let δ := beThreshold (α : ℝ) ε
    let ℓ := bePartitionRounds n ε
    let X' := Finset.univ.filter fun v =>
      (tradeOffAlphaProtocol n N (α : ℝ) ε COL T_col).run G (fun u => (uid u, w u))
        (tradeOffAlphaRounds n (α : ℝ) ε T_col) v = true
    ProtocolHasCongestBandwidth (tradeOffAlphaProtocol n N (α : ℝ) ε COL T_col)
      (max (w_col + 4) 7 + 1)
      (max (max 4 (max ℓ (ceilSqrt (ℓ * (δ + 1))))) b_col)
      (max r_col 1) ∧
    tradeOffAlphaRounds n (α : ℝ) ε T_col ≤ ℓ + T_col + (4 * Nat.sqrt (ℓ * (δ + 1)) + 6) ∧
    IsApproxMWIS G w (2 * (δ : ℝ) ^ 2) X' := by
  intro n δ ℓ X'
  refine ⟨protocolHasCongestBandwidth_tradeOffAlpha n N (α : ℝ) ε T_col hCOL_bw,
    tradeOffAlphaRounds_le n (α : ℝ) ε T_col, ?_⟩
  have ha1 : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.2 hα
  have hδ_pos : 0 < δ := by
    have h2 : (2 : ℝ) ≤ (2 + ε) * (α : ℝ) := by nlinarith
    have hle : 2 ≤ δ := Nat.le_floor h2
    omega
  obtain ⟨layer, hrun_layer, hdeg_layer⟩ :=
    bePartition_spec_of_card_le G le_rfl (lt_of_lt_of_le zero_lt_one ha1) (Nat.cast_le.2 harb) hε
  have hmax : (layerSubgraph G layer).maxDegree ≤ δ :=
    layerSubgraph_maxDegree_le G layer hdeg_layer
  have hprop_layer := hCOL_corr (layerSubgraph G layer) hmax
  let col : V → Fin (δ + 1) := COL.run (layerSubgraph G layer) uid T_col
  let c : V → Fin (ℓ * (δ + 1)) := combineLayerAndColoring layer col
  have hc_bounded : IsBetaBoundedColoring G δ c :=
    isBetaBoundedColoring_combineLayerAndColoring hdeg_layer fun u v huv hlu =>
      hprop_layer u v ⟨huv, decide_eq_true hlu⟩
  have htr := tradeOffBeta_spec G hδ_pos w c hc_bounded
  have hX'_eq : X' = Finset.univ.filter fun v =>
      (tradeOffBetaProtocol (ℓ * (δ + 1)) δ).run G (fun u => (c u, w u))
        (tradeOffBetaRounds (ℓ * (δ + 1))) v = true := by
    ext v
    simp only [X', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tradeOffAlphaProtocol, tradeOffAlphaRounds, BroadcastProtocol.seq_run]
    have hpre :
        (beLayerColoringProtocol n N δ (δ + 1) ε COL).run G (fun u => (uid u, w u))
          (beLayerColoringRounds n ε T_col) = fun u => (c u, w u) :=
      funext (beLayerColoring_run G COL T_col uid w hrun_layer)
    rw [hpre]
  rw [hX'_eq]
  exact htr.2.2

/-- Concrete unconditional instantiation of Theorem 4.2 using `linearDeltaPlusOneProtocol`. -/
theorem tradeOffAlpha_linearColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) {ε : ℝ} (hε : 0 < ε)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) :
    let n := Fintype.card V
    let δ := beThreshold (α : ℝ) ε
    let ℓ := bePartitionRounds n ε
    let T_col := linearDeltaPlusOneRounds δ N
    let P := tradeOffAlphaProtocol n N (α : ℝ) ε (linearDeltaPlusOneProtocol δ N) T_col
    let X' := Finset.univ.filter fun v =>
      P.run G (fun u => (uid u, w u)) (tradeOffAlphaRounds n (α : ℝ) ε T_col) v = true
    tradeOffAlphaRounds n (α : ℝ) ε T_col ≤
      ℓ + (2 * Nat.logStar N + 512 * δ + 519) + (4 * Nat.sqrt (ℓ * (δ + 1)) + 6) ∧
    IsApproxMWIS G w (2 * (δ : ℝ) ^ 2) X' := by
  intro n δ ℓ T_col P X'
  have h := tradeOffAlpha_spec G hα harb hε (linearDeltaPlusOneProtocol δ N) T_col
    (protocolHasCongestBandwidth_linearDeltaPlusOne δ N) uid
    (fun H _ hH => (linearDeltaPlusOne_spec H hH uid huid).2) w
  refine ⟨?_, h.2.2⟩
  have h1 : tradeOffAlphaRounds n (α : ℝ) ε T_col ≤
      ℓ + T_col + (4 * Nat.sqrt (ℓ * (δ + 1)) + 6) := h.2.1
  have h2 : T_col ≤ 2 * Nat.logStar N + 512 * δ + 519 := linearDeltaPlusOneRounds_le δ N
  omega

end TradeOffAlpha

/-! ### 3. Lifting the Knowledge of Arboricity Assumption (Section 4.3, `main.tex:587-597`) -/

section UnknownAlphaLifting

/-- Cumulative color offset for guess index `i` in Section 4.3 (`main.tex:594-596`): depends ONLY
on `(n, ε, i)` (zero dependence on `α`) and strictly orders colors across guesses `0, 1, ..., i`. -/
@[expose] noncomputable def unknownAlphaColorOffset (n : ℕ) (ε : ℝ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, bePartitionRounds n (ε / 2) * (unknownAlphaThresh ε j + 1)

theorem unknownAlphaColorOffset_mono (n : ℕ) (ε : ℝ) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    unknownAlphaColorOffset n ε i₁ ≤ unknownAlphaColorOffset n ε i₂ := by
  unfold unknownAlphaColorOffset
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem unknownAlphaColorOffset_succ (n : ℕ) (ε : ℝ) (i : ℕ) :
    unknownAlphaColorOffset n ε (i + 1) =
      unknownAlphaColorOffset n ε i +
        bePartitionRounds n (ε / 2) * (unknownAlphaThresh ε i + 1) := by
  unfold unknownAlphaColorOffset
  rw [Finset.sum_range_succ]

private theorem unknownAlphaThresh_le_of_le_iStar {α j : ℕ} (hα : 1 ≤ α) {ε : ℝ} (hε : 0 < ε)
    (hj : j ≤ Nat.ceil (Real.log (α : ℝ) / Real.log (1 + unknownAlphaGamma ε))) :
    unknownAlphaThresh ε j ≤ beThreshold (α : ℝ) ε := by
  let γ := unknownAlphaGamma ε
  let iStar := Nat.ceil (Real.log (α : ℝ) / Real.log (1 + γ))
  have hγ_pos : 0 < γ := unknownAlphaGamma_pos hε
  have hlogγ_pos : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.2 (by omega)
  have hpow_le_mul : (1 + γ) ^ iStar ≤ (1 + γ) * (α : ℝ) := by
    rcases Nat.eq_zero_or_pos iStar with h0 | hpos
    · rw [h0, pow_zero]
      have hα1 : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.2 hα
      nlinarith
    · have hlt_ceil : ((iStar - 1 : ℕ) : ℝ) < Real.log (α : ℝ) / Real.log (1 + γ) := by
        by_contra hge
        push Not at hge
        have hle_c : iStar ≤ iStar - 1 := Nat.ceil_le.2 hge
        omega
      have hmul : ((iStar - 1 : ℕ) : ℝ) * Real.log (1 + γ) < Real.log (α : ℝ) :=
        (lt_div_iff₀ hlogγ_pos).1 hlt_ceil
      rw [← Real.log_pow] at hmul
      have hlt_α : (1 + γ) ^ (iStar - 1) < (α : ℝ) :=
        (Real.log_lt_log_iff (by positivity) hα_pos).1 hmul
      have hsplit : (1 + γ) ^ iStar = (1 + γ) * (1 + γ) ^ (iStar - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hsplit]
      exact (mul_lt_mul_of_pos_left hlt_α (by linarith)).le
  rw [unknownAlphaThresh_eq_floor, beThreshold_eq_floor]
  refine Nat.floor_mono ?_
  have h1 : (1 + γ) ^ j ≤ (1 + γ) ^ iStar := pow_le_pow_right₀ (by linarith) hj
  have h2 : (1 + γ) ^ j ≤ (1 + γ) * (α : ℝ) := h1.trans hpow_le_mul
  calc
    (2 + ε / 2) * (1 + γ) ^ j ≤ (2 + ε / 2) * ((1 + γ) * (α : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = ((2 + ε / 2) * (1 + γ)) * (α : ℝ) := by ring
    _ = (2 + ε) * (α : ℝ) := by rw [unknownAlpha_param_eq hε]

/-- **Section 4.3 unknown-`α` coloring & MWIS lifting (`main.tex:590-596`)**: using
`bePartitionUnknownAlphaProtocol n ε` (whose protocol definition takes zero knowledge of `α`),
every vertex `v` learns its guess index `i(v) ≤ iStar = O_ε(log α + 1)`, layer `r(v) < ℓ'`, and
local degree cap `Δ_i(v) = unknownAlphaThresh ε i(v) ≤ δ = ⌊(2 + ε) * α⌋`. Given any per-layer
proper `(Δ_i + 1)`-coloring `φ`, the `α`-independent coloring
`c(v) = unknownAlphaColorOffset n ε i(v) + r(v) * (Δ_i(v) + 1) + φ(v)` is a `δ`-bounded coloring
whose values are bounded by `K = (iStar + 1) * ℓ' * (δ + 1) = O_ε(α * (log α + 1) * (log n + 1))`.
Running `betaApproxNoKnowledgeProtocol` (Remark 3.11) or `tradeOffBetaProtocol` then gives the
unknown-`α` versions of Theorems 4.1 and 4.2 without knowing `α`. -/
theorem unknownAlpha_coloring_and_mwis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) (w : V → ℝ) :
    let n := Fintype.card V
    let ℓ' := bePartitionRounds n (ε / 2)
    let γ := unknownAlphaGamma ε
    let α := max 1 (arboricity G)
    let δ := beThreshold (α : ℝ) ε
    let iStar := Nat.ceil (Real.log (α : ℝ) / Real.log (1 + γ))
    let totalLayers := (iStar + 1) * ℓ'
    let K := (iStar + 1) * ℓ' * (δ + 1)
    ProtocolHasCongestBandwidth (bePartitionUnknownAlphaProtocol n ε)
      (unknownAlphaCongestWords n ε) (max 2 n) 0 ∧
    ∃ (guess : V → ℕ) (layer : V → Fin totalLayers),
      (∀ v : V,
        (bePartitionUnknownAlphaProtocol n ε).run G (fun _ => ()) ℓ' v =
          some (guess v, (layer v).1 % ℓ') ∧
        (layer v).1 = guess v * ℓ' + (layer v).1 % ℓ' ∧
        guess v ≤ iStar ∧
        unknownAlphaThresh ε (guess v) ≤ δ) ∧
      ∀ (φ : V → ℕ),
        (∀ v : V, φ v < unknownAlphaThresh ε (guess v) + 1) →
        (∀ u v : V, G.Adj u v → layer u = layer v → φ u ≠ φ v) →
        ∃ c : V → Fin K,
          (∀ v : V,
            (c v).1 = unknownAlphaColorOffset n ε (guess v) +
              ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) + φ v) ∧
          IsBetaBoundedColoring G δ c ∧
          (let X := Finset.univ.filter fun v =>
              (betaApproxNoKnowledgeProtocol K).run G (fun u => (c u, w u))
                (sparseSetRounds K) v = true;
            IsApproxMWIS G w (δ : ℝ) X ∧
            weightSum w Finset.univ ≤ 2 * (δ : ℝ) * weightSum w X) ∧
          (let X' := Finset.univ.filter fun v =>
              (tradeOffBetaProtocol K δ).run G (fun u => (c u, w u))
                (tradeOffBetaRounds K) v = true;
            tradeOffBetaRounds K ≤ 4 * Nat.sqrt K + 6 ∧
            IsApproxMWIS G w (2 * (δ : ℝ) ^ 2) X') := by
  intro n ℓ' γ α δ iStar totalLayers K
  obtain ⟨hbw, guess, layer, hspec, hdeg⟩ := bePartitionUnknownAlpha_spec G hε
  have hα1 : 1 ≤ α := le_max_left 1 _
  have hℓ'_pos : 0 < ℓ' := bePartitionRounds_pos n (ε / 2)
  have hδ_pos : 0 < δ := by
    have hαR : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.2 hα1
    have h2 : (2 : ℝ) ≤ (2 + ε) * (α : ℝ) := by nlinarith
    have hle : 2 ≤ δ := Nat.le_floor h2
    omega
  refine ⟨hbw, guess, layer, fun v => ?_, fun φ hφ_lt hφ_prop => ?_⟩
  · obtain ⟨hrun, hlay, hgle, _⟩ := hspec v
    exact ⟨hrun, hlay, hgle, unknownAlphaThresh_le_of_le_iStar hα1 hε hgle⟩
  · have hlt_next : ∀ v : V,
        unknownAlphaColorOffset n ε (guess v) +
          ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) + φ v <
          unknownAlphaColorOffset n ε (guess v + 1) := by
      intro v
      rw [unknownAlphaColorOffset_succ]
      have hmod : (layer v).1 % ℓ' + 1 ≤ ℓ' := Nat.mod_lt (layer v).1 hℓ'_pos
      have hφ := hφ_lt v
      have hmul : ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) +
          (unknownAlphaThresh ε (guess v) + 1) ≤
          bePartitionRounds n (ε / 2) * (unknownAlphaThresh ε (guess v) + 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hmod
      omega
    have hoff_le : unknownAlphaColorOffset n ε (iStar + 1) ≤ K := by
      unfold unknownAlphaColorOffset
      calc
        ∑ j ∈ Finset.range (iStar + 1), ℓ' * (unknownAlphaThresh ε j + 1)
          ≤ ∑ _j ∈ Finset.range (iStar + 1), ℓ' * (δ + 1) := by
              refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left ℓ' (Nat.succ_le_succ ?_)
              exact unknownAlphaThresh_le_of_le_iStar hα1 hε (by
                have h := Finset.mem_range.1 hj
                dsimp only [iStar, γ] at h
                omega)
        _ = (iStar + 1) * (ℓ' * (δ + 1)) := by simp
        _ = K := by dsimp only [K]; ring
    let c : V → Fin K := fun v =>
      ⟨unknownAlphaColorOffset n ε (guess v) +
          ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) + φ v,
        lt_of_lt_of_le (hlt_next v)
          ((unknownAlphaColorOffset_mono n ε (Nat.succ_le_succ (hspec v).2.2.1)).trans hoff_le)⟩
    have hc_bounded : IsBetaBoundedColoring G δ c := by
      refine ⟨fun u v huv hEq => ?_, fun v => ?_⟩
      · have hval := congrArg Fin.val hEq
        change unknownAlphaColorOffset n ε (guess u) +
            ((layer u).1 % ℓ') * (unknownAlphaThresh ε (guess u) + 1) + φ u =
          unknownAlphaColorOffset n ε (guess v) +
            ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) + φ v at hval
        have hg_eq : guess u = guess v := by
          rcases lt_trichotomy (guess u) (guess v) with hlt | heq | hgt
          · have h1 := hlt_next u
            have h2 := unknownAlphaColorOffset_mono n ε (by omega : guess u + 1 ≤ guess v)
            omega
          · exact heq
          · have h1 := hlt_next v
            have h2 := unknownAlphaColorOffset_mono n ε (by omega : guess v + 1 ≤ guess u)
            omega
        rw [hg_eq] at hval
        have hrem_eq : (layer u).1 % ℓ' = (layer v).1 % ℓ' := by
          have hφu : φ u < unknownAlphaThresh ε (guess v) + 1 := hg_eq ▸ hφ_lt u
          have hφv : φ v < unknownAlphaThresh ε (guess v) + 1 := hφ_lt v
          rcases lt_trichotomy ((layer u).1 % ℓ') ((layer v).1 % ℓ') with hlt | heq | hgt
          · have hmul : ((layer u).1 % ℓ' + 1) * (unknownAlphaThresh ε (guess v) + 1) ≤
                ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          · exact heq
          · have hmul : ((layer v).1 % ℓ' + 1) * (unknownAlphaThresh ε (guess v) + 1) ≤
                ((layer u).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) :=
              Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
        have hlay_eq : layer u = layer v := by
          apply Fin.ext
          rw [(hspec u).2.1, (hspec v).2.1, hg_eq, hrem_eq]
        rw [hrem_eq] at hval
        exact hφ_prop u v huv hlay_eq (by omega)
      · have hsub : largerNeighbors G c v ⊆ (G.neighborFinset v).filter fun u =>
            layer v ≤ layer u := by
          intro u hu
          obtain ⟨huv, hlt⟩ := mem_largerNeighbors.1 hu
          refine Finset.mem_filter.2 ⟨(G.mem_neighborFinset v u).2 huv, ?_⟩
          change unknownAlphaColorOffset n ε (guess v) +
              ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess v) + 1) + φ v <
            unknownAlphaColorOffset n ε (guess u) +
              ((layer u).1 % ℓ') * (unknownAlphaThresh ε (guess u) + 1) + φ u at hlt
          have hg_le : guess v ≤ guess u := by
            by_contra hgt
            have hlt_g : guess u < guess v := Nat.lt_of_not_ge hgt
            have h1 := hlt_next u
            have h2 := unknownAlphaColorOffset_mono n ε (by omega : guess u + 1 ≤ guess v)
            omega
          have hlayv : (layer v).1 = guess v * ℓ' + (layer v).1 % ℓ' := (hspec v).2.1
          have hlayu : (layer u).1 = guess u * ℓ' + (layer u).1 % ℓ' := (hspec u).2.1
          change (layer v).1 ≤ (layer u).1
          rw [hlayv, hlayu]
          rcases lt_or_eq_of_le hg_le with hlt_g | heq_g
          · have hmodv : (layer v).1 % ℓ' < ℓ' := Nat.mod_lt _ hℓ'_pos
            have hmul : (guess v + 1) * ℓ' ≤ guess u * ℓ' := Nat.mul_le_mul_right ℓ' hlt_g
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          · rw [heq_g] at hlt ⊢
            have hrem_le : (layer v).1 % ℓ' ≤ (layer u).1 % ℓ' := by
              by_contra hgt_r
              have hlt_r : (layer u).1 % ℓ' < (layer v).1 % ℓ' := Nat.lt_of_not_ge hgt_r
              have hφu : φ u < unknownAlphaThresh ε (guess u) + 1 := hφ_lt u
              have hmul : ((layer u).1 % ℓ' + 1) * (unknownAlphaThresh ε (guess u) + 1) ≤
                  ((layer v).1 % ℓ') * (unknownAlphaThresh ε (guess u) + 1) :=
                Nat.mul_le_mul_right _ hlt_r
              rw [Nat.add_mul, Nat.one_mul] at hmul
              omega
            omega
        exact (Finset.card_le_card hsub).trans (hdeg v)
    have hnk := betaApproxNoKnowledge_spec G w c hδ_pos hc_bounded
    have htr := tradeOffBeta_spec G hδ_pos w c hc_bounded
    refine ⟨c, fun _ => rfl, hc_bounded, ?_, htr.2.1, htr.2.2⟩
    have hX_eq :
        (Finset.univ.filter fun v =>
          (betaApproxNoKnowledgeProtocol K).run G (fun u => (c u, w u))
            (sparseSetRounds K) v = true) =
        sparseSetCoreSet G w c 1 true := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_sparseSetCoreSet_run_iff G w c 1 true v).symm
    rw [hX_eq]
    exact ⟨hnk.2.1, hnk.2.2⟩

end UnknownAlphaLifting

end Papers.arxiv_2402_09011
