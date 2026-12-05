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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_09011.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barenboim–Elkin Partition (`BE_Partition`) and Unknown-Arboricity Lifting (Sections 2 & 4.3)

This module formalizes the deterministic `CONGEST` forest-decomposition / layer-partition
procedure `BE_Partition(a, ε)` of Barenboim and Elkin (`[BarenboimE10]`, recalled in
`main.tex:250-252` and used throughout Section 4), together with the unknown-arboricity lifting
construction from Section 4.3 (`section:knowledge`, `main.tex:587-596`).

## Main definitions

* `BEPartitionState`, `bePartitionProtocol`, `bePartitionRounds`, `beThreshold`: 1-bit `CONGEST`
  peeling protocol partitioning a graph of arboricity `≤ a` into `O_ε(log n)` layers where every
  vertex has at most `⌊(2 + ε) a⌋` neighbors in its own or higher layers.
* `combineLayerAndColoring`: lexicographic combination of a layer partition with per-layer proper
  colorings into a `β`-bounded coloring.
* `unknownAlphaGamma`, `unknownAlphaNumGuesses`, `unknownAlphaThresh`,
  `bePartitionUnknownAlphaProtocol`: Section 4.3 parallel-guess lifting of `BE_Partition` without
  knowledge of `α`, using `O_ε(1)` `O(log n)`-bit words per round and producing
  `O_ε((log α + 1) * (log n + 1))` layers with forward-degree bound `⌊(2 + ε) * max 1 α⌋`.

## Main results

* `bePartition_spec`: correctness, round complexity `O_ε(log n)`, and 1-bit `CONGEST` bandwidth
  of `bePartitionProtocol`.
* `isBetaBoundedColoring_combineLayerAndColoring`: combining a `β`-forward-bounded `ℓ`-layer
  partition with a per-layer `C`-coloring yields a `β`-bounded `(ℓ * C)`-coloring.
* `bePartitionUnknownAlpha_spec`: Section 4.3 unknown-`α` layer bound, `⌊(2 + ε) * max 1 α⌋`
  forward-neighbor bound, `α(v) ≤ max 1 α` local estimate bound, and `CONGEST` bandwidth bound.
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

/-! ### 1. Standard `BE_Partition` Protocol (1-Bit CONGEST) -/

section BEPartition

/-- Local node state during `bePartitionProtocol`. -/
@[ext] structure BEPartitionState where
  /-- Whether the node has already joined a layer. -/
  joined : Bool
  /-- Layer index assigned when the node joins. -/
  layer : ℕ

/-- Degree threshold `⌊(2 + ε) * a⌋` used by `BE_Partition(a, ε)`. -/
@[expose] noncomputable def beThreshold (a ε : ℝ) : ℕ :=
  Nat.floor ((2 + ε) * a)

theorem beThreshold_eq_floor (a ε : ℝ) : beThreshold a ε = Nat.floor ((2 + ε) * a) := rfl

/-- Number of peeling rounds `⌈log(max n 1) / log(1 + ε/2)⌉ + 1 = O_ε(log n)` for
`BE_Partition(a, ε)`. -/
@[expose] noncomputable def bePartitionRounds (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (max (n : ℝ) 1) / Real.log (1 + ε / 2)) + 1

theorem bePartitionRounds_pos (n : ℕ) (ε : ℝ) : 0 < bePartitionRounds n ε := by
  unfold bePartitionRounds
  omega

/-- `bePartitionRounds` is monotone in the vertex-count upper bound `n`. -/
theorem bePartitionRounds_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {ε : ℝ} (hε : 0 < ε) :
    bePartitionRounds n₁ ε ≤ bePartitionRounds n₂ ε := by
  unfold bePartitionRounds
  have hlog : 0 < Real.log (1 + ε / 2) := Real.log_pos (by linarith)
  have hmax_pos : (0 : ℝ) < max (n₁ : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmax_le : max (n₁ : ℝ) 1 ≤ max (n₂ : ℝ) 1 :=
    max_le_max (Nat.cast_le.2 h) le_rfl
  have hceil : Nat.ceil (Real.log (max (n₁ : ℝ) 1) / Real.log (1 + ε / 2)) ≤
      Nat.ceil (Real.log (max (n₂ : ℝ) 1) / Real.log (1 + ε / 2)) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log hmax_pos hmax_le) hlog.le)
  omega

/-- Deterministic 1-bit `CONGEST` `BroadcastProtocol` for `BE_Partition` with degree threshold
`thresh`: in round `r`, each active node broadcasts `true`, counts its active neighbors, and joins
layer `r` if that count is at most `thresh`. -/
@[expose] def bePartitionProtocol (thresh : ℕ) :
    BroadcastProtocol Unit BEPartitionState Bool (Option ℕ) where
  init _ := { joined := false, layer := 0 }
  send _ s := !s.joined
  recv r s msgs :=
    if s.joined then s
    else
      let deg := (msgs.filter fun b => b = true).card
      if deg ≤ thresh then { joined := true, layer := r } else s
  output s := if s.joined then some s.layer else none

theorem protocolHasCongestBandwidth_bePartition (thresh : ℕ) :
    ProtocolHasCongestBandwidth (bePartitionProtocol thresh) 1 2 0 :=
  hasCongestBandwidth_bool le_rfl

private theorem bePartition_send (thresh r : ℕ) (s : BEPartitionState) :
    (bePartitionProtocol thresh).send r s = !s.joined := rfl

private theorem bePartition_recv_joined (thresh r : ℕ) (s : BEPartitionState)
    (hs : s.joined = true) (msgs : Multiset Bool) :
    (bePartitionProtocol thresh).recv r s msgs = s := by
  dsimp only [bePartitionProtocol]
  simp only [hs, ↓reduceIte]

private theorem bePartition_recv_active (thresh r : ℕ) (s : BEPartitionState)
    (hs : s.joined = false) (msgs : Multiset Bool) :
    (bePartitionProtocol thresh).recv r s msgs =
      if (msgs.filter fun b => b = true).card ≤ thresh then { joined := true, layer := r }
      else s := by
  dsimp only [bePartitionProtocol]
  simp only [hs, Bool.false_eq_true, ↓reduceIte]

/-- Active (unjoined) vertices at the beginning of round `r` of `bePartitionProtocol thresh`. -/
def beActive {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thresh r : ℕ) : Finset V :=
  Finset.univ.filter fun v =>
    ((bePartitionProtocol thresh).state G (fun _ => ()) r v).joined = false

theorem mem_beActive_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {thresh r : ℕ} {v : V} :
    v ∈ beActive G thresh r ↔
      ((bePartitionProtocol thresh).state G (fun _ => ()) r v).joined = false := by
  simp [beActive]

theorem beActive_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thresh : ℕ) :
    beActive G thresh 0 = Finset.univ := by
  ext v
  simp [mem_beActive_iff, BroadcastProtocol.state, bePartitionProtocol]

private theorem bePartition_activeDeg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh r : ℕ) (v : V) :
    (((G.neighborFinset v).val.map fun u =>
      (bePartitionProtocol thresh).send r
        ((bePartitionProtocol thresh).state G (fun _ => ()) r u)).filter
          fun b => b = true).card =
      (G.neighborFinset v ∩ beActive G thresh r).card := by
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_def]
  change ((G.neighborFinset v).filter fun u =>
      !((bePartitionProtocol thresh).state G (fun _ => ()) r u).joined = true).card = _
  refine congrArg Finset.card ?_
  ext u
  simp only [Finset.mem_filter, Finset.mem_inter, mem_beActive_iff]
  cases ((bePartitionProtocol thresh).state G (fun _ => ()) r u).joined <;> simp

/-- Exact step recurrence for active sets and joined layers in `bePartitionProtocol`. -/
theorem beActive_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (thresh r : ℕ) :
    beActive G thresh (r + 1) =
      (beActive G thresh r).filter fun v =>
        thresh < (G.neighborFinset v ∩ beActive G thresh r).card := by
  ext v
  simp only [mem_beActive_iff, Finset.mem_filter]
  rw [BroadcastProtocol.state_succ]
  cases hj : ((bePartitionProtocol thresh).state G (fun _ => ()) r v).joined with
  | true =>
    rw [bePartition_recv_joined thresh r _ hj]
    simp [hj]
  | false =>
    rw [bePartition_recv_active thresh r _ hj, bePartition_activeDeg_eq]
    by_cases hle : (G.neighborFinset v ∩ beActive G thresh r).card ≤ thresh
    · simp [hle, Nat.not_lt.2 hle]
    · simp [hle, hj, Nat.lt_of_not_ge hle]

theorem beActive_anti {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thresh : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    beActive G thresh r₂ ⊆ beActive G thresh r₁ := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    intro v hv
    rw [← Nat.add_assoc, beActive_succ] at hv
    exact ih (Finset.mem_filter.1 hv).1

/-- Once a vertex joins in `bePartitionProtocol`, its state is frozen with `layer < r` and
at most `thresh` neighbors active at the round it joined. -/
theorem bePartition_joined_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (thresh : ℕ) :
    ∀ r (v : V),
      ((bePartitionProtocol thresh).state G (fun _ => ()) r v).joined = true →
        ((bePartitionProtocol thresh).state G (fun _ => ()) r v).layer < r ∧
        v ∈ beActive G thresh ((bePartitionProtocol thresh).state G (fun _ => ()) r v).layer ∧
        (G.neighborFinset v ∩
          beActive G thresh ((bePartitionProtocol thresh).state G (fun _ => ()) r v).layer).card ≤
          thresh ∧
        ∀ r', r ≤ r' →
          (bePartitionProtocol thresh).state G (fun _ => ()) r' v =
            (bePartitionProtocol thresh).state G (fun _ => ()) r v := by
  intro r
  induction r with
  | zero =>
    intro v h
    exact Bool.noConfusion h
  | succ r ih =>
    intro v h
    have hstep := BroadcastProtocol.state_succ (bePartitionProtocol thresh) G (fun _ => ()) r v
    have hfreeze : ∀ s : BEPartitionState, s.joined = true →
        (bePartitionProtocol thresh).state G (fun _ => ()) (r + 1) v = s →
        ∀ r', r + 1 ≤ r' →
          (bePartitionProtocol thresh).state G (fun _ => ()) r' v = s := by
      intro s hs heq r' hr'
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr'
      clear hr'
      induction d with
      | zero => exact heq
      | succ d ihd =>
        rw [← Nat.add_assoc, BroadcastProtocol.state_succ, ihd,
          bePartition_recv_joined thresh _ s hs]
    cases hj : ((bePartitionProtocol thresh).state G (fun _ => ()) r v).joined with
    | true =>
      have heq : (bePartitionProtocol thresh).state G (fun _ => ()) (r + 1) v =
          (bePartitionProtocol thresh).state G (fun _ => ()) r v := by
        rw [hstep, bePartition_recv_joined thresh r _ hj]
      obtain ⟨hlt, hact, hdeg, hst⟩ := ih v hj
      rw [heq]
      exact ⟨Nat.lt_succ_of_lt hlt, hact, hdeg, fun r' hr' => hst r' (Nat.le_of_succ_le hr')⟩
    | false =>
      have heq : (bePartitionProtocol thresh).state G (fun _ => ()) (r + 1) v =
          { joined := true, layer := r } := by
        rw [hstep, bePartition_recv_active thresh r _ hj] at h ⊢
        by_cases hle :
            (((G.neighborFinset v).val.map fun u =>
              (bePartitionProtocol thresh).send r
                ((bePartitionProtocol thresh).state G (fun _ => ()) r u)).filter
                  fun b => b = true).card ≤ thresh
        · simp [hle]
        · simp [hle, hj] at h
      have hdeg : (G.neighborFinset v ∩ beActive G thresh r).card ≤ thresh := by
        rw [hstep, bePartition_recv_active thresh r _ hj, bePartition_activeDeg_eq] at h
        by_contra hgt
        simp [hgt, hj] at h
      rw [heq]
      exact ⟨Nat.lt_succ_self r, mem_beActive_iff.2 hj, hdeg,
        hfreeze _ rfl heq⟩

/-- Exponential decay of the active set size in `BE_Partition` when `thresh ≥ ⌊(2 + ε) * a⌋`
for a real arboricity upper bound `a ≥ arboricity G`, `a > 0`, `ε > 0`. -/
theorem card_beActive_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a ε : ℝ} (ha_pos : 0 < a) (ha : (arboricity G : ℝ) ≤ a) (hε : 0 < ε)
    {thresh : ℕ} (hthresh : beThreshold a ε ≤ thresh) (r : ℕ) :
    ((beActive G thresh r).card : ℝ) ≤ (2 / (2 + ε)) ^ r * (Fintype.card V : ℝ) := by
  classical
  induction r with
  | zero =>
    rw [beActive_zero, Finset.card_univ, pow_zero, one_mul]
  | succ r ih =>
    have h2ε : 0 < 2 + ε := by linarith
    by_cases hne : (beActive G thresh (r + 1)).Nonempty
    · have hsub : beActive G thresh (r + 1) ⊆ beActive G thresh r :=
        beActive_anti G thresh (Nat.le_succ r)
      have hne_r : (beActive G thresh r).Nonempty := hne.mono hsub
      let U : Finset V := beActive G thresh r
      let GU : SimpleGraph ↥(U : Set V) := G.induce (U : Set V)
      have : Nonempty ↥(U : Set V) :=
        let ⟨v, hv⟩ := hne_r; ⟨⟨v, hv⟩⟩
      have harbU : (arboricity GU : ℝ) ≤ a :=
        le_trans (Nat.cast_le.2 (arboricity_induce_le G (U : Set V))) ha
      have hdeg_lt := sum_degrees_lt_two_mul_real_of_arboricity_le GU ha_pos harbU
      have hcard_U : Fintype.card ↥(U : Set V) = U.card := Fintype.card_coe U
      have hdeg_eq : ∀ v : ↥(U : Set V),
          GU.degree v = (G.neighborFinset v.1 ∩ U).card := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let emb : ↥(U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hmap : (GU.neighborFinset v).map emb = G.neighborFinset v.1 ∩ U := by
          ext u
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk,
            SimpleGraph.mem_neighborFinset, Finset.mem_inter, GU, SimpleGraph.induce_adj]
          exact ⟨fun ⟨⟨w, hw⟩, hadj, hEq⟩ => ⟨hEq ▸ hadj, hEq ▸ hw⟩,
            fun ⟨hadj, huU⟩ => ⟨⟨u, huU⟩, hadj, rfl⟩⟩
        rw [← hmap, Finset.card_map]
      have hsum_U :
          (∑ v ∈ U, ((G.neighborFinset v ∩ U).card : ℝ)) < 2 * a * (U.card : ℝ) := by
        have hcoe : (∑ v : ↥(U : Set V), (GU.degree v : ℝ)) =
            ∑ v ∈ U, ((G.neighborFinset v ∩ U).card : ℝ) := by
          rw [← Finset.sum_coe_sort U fun v => ((G.neighborFinset v ∩ U).card : ℝ)]
          exact Finset.sum_congr rfl fun v _ => congrArg Nat.cast (hdeg_eq v)
        rw [← hcoe, ← hcard_U]
        exact hdeg_lt
      have hsum_next :
          ((beActive G thresh (r + 1)).card : ℝ) * ((2 + ε) * a) ≤
            ∑ v ∈ beActive G thresh (r + 1), ((G.neighborFinset v ∩ U).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun v hv => ?_
        rw [beActive_succ] at hv
        have hgt : thresh < (G.neighborFinset v ∩ U).card := (Finset.mem_filter.1 hv).2
        have hfloor : (2 + ε) * a < ((beThreshold a ε : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hle1 : ((beThreshold a ε : ℕ) : ℝ) + 1 ≤ ((thresh + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hthresh
        have hle2 : ((thresh + 1 : ℕ) : ℝ) ≤ ((G.neighborFinset v ∩ U).card : ℝ) := by
          exact_mod_cast hgt
        linarith
      have hsum_le :
          (∑ v ∈ beActive G thresh (r + 1), ((G.neighborFinset v ∩ U).card : ℝ)) ≤
            ∑ v ∈ U, ((G.neighborFinset v ∩ U).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      have hstep :
          ((beActive G thresh (r + 1)).card : ℝ) ≤ (2 / (2 + ε)) * (U.card : ℝ) := by
        have hmul : ((beActive G thresh (r + 1)).card : ℝ) * ((2 + ε) * a) ≤
            2 * a * (U.card : ℝ) := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ h2ε]
        nlinarith
      calc
        ((beActive G thresh (r + 1)).card : ℝ) ≤ (2 / (2 + ε)) * (U.card : ℝ) := hstep
        _ ≤ (2 / (2 + ε)) * ((2 / (2 + ε)) ^ r * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 / (2 + ε)) ^ (r + 1) * (Fintype.card V : ℝ) := by rw [pow_succ']; ring
    · have hempty : beActive G thresh (r + 1) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity

/-- After `bePartitionRounds (Fintype.card V) ε` rounds, every vertex has joined a layer. -/
theorem beActive_eq_empty_of_bePartitionRounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a ε : ℝ} (ha_pos : 0 < a)
    (ha : (arboricity G : ℝ) ≤ a) (hε : 0 < ε) {thresh : ℕ}
    (hthresh : beThreshold a ε ≤ thresh) :
    beActive G thresh (bePartitionRounds (Fintype.card V) ε) = ∅ := by
  let n := Fintype.card V
  let ℓ := bePartitionRounds n ε
  have h1 : 1 < 1 + ε / 2 := by linarith
  have hlog_pos : 0 < Real.log (1 + ε / 2) := Real.log_pos h1
  have hmax_pos : 0 < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hceil_lt : Real.log (max (n : ℝ) 1) / Real.log (1 + ε / 2) < (ℓ : ℝ) := by
    have hle : Real.log (max (n : ℝ) 1) / Real.log (1 + ε / 2) ≤
        (Nat.ceil (Real.log (max (n : ℝ) 1) / Real.log (1 + ε / 2)) : ℝ) :=
      Nat.le_ceil _
    have hℓ : (ℓ : ℝ) =
        (Nat.ceil (Real.log (max (n : ℝ) 1) / Real.log (1 + ε / 2)) : ℝ) + 1 := by
      simp [ℓ, bePartitionRounds]
    linarith
  have hlog_lt : Real.log (max (n : ℝ) 1) < (ℓ : ℝ) * Real.log (1 + ε / 2) :=
    (div_lt_iff₀ hlog_pos).1 hceil_lt
  have hpow_gt : max (n : ℝ) 1 < (1 + ε / 2) ^ ℓ := by
    have h1' : Real.log (max (n : ℝ) 1) < Real.log ((1 + ε / 2) ^ ℓ) := by
      rw [Real.log_pow]; exact hlog_lt
    exact (Real.log_lt_log_iff hmax_pos (by positivity)).1 h1'
  have hcard_lt : ((beActive G thresh ℓ).card : ℝ) < 1 := by
    have hbd := card_beActive_le G ha_pos ha hε hthresh ℓ
    have hratio : (2 / (2 + ε)) ^ ℓ = ((1 + ε / 2) ^ ℓ)⁻¹ := by
      rw [← inv_pow]
      congr 1
      have h2ε : (2 + ε : ℝ) ≠ 0 := by linarith
      field_simp [h2ε]
    rw [hratio] at hbd
    have hn_lt : (n : ℝ) < (1 + ε / 2) ^ ℓ := lt_of_le_of_lt (le_max_left _ _) hpow_gt
    have hinv : ((1 + ε / 2) ^ ℓ)⁻¹ * (n : ℝ) < 1 := by
      rw [inv_mul_lt_iff₀ (by positivity), mul_one]
      exact hn_lt
    exact lt_of_le_of_lt hbd hinv
  have hcard0 : (beActive G thresh ℓ).card = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ ((beActive G thresh ℓ).card : ℝ) :=
      Nat.one_le_cast.2 (Nat.pos_of_ne_zero hne)
    linarith
  exact Finset.card_eq_zero.1 hcard0

/-- **Specification of `BE_Partition`** (`[BarenboimE10]`, `main.tex:250-252`): for any graph `G`
with `(arboricity G : ℝ) ≤ a` (`a > 0`) and `ε > 0`, `bePartitionProtocol (beThreshold a ε)` runs
in `ℓ = bePartitionRounds (Fintype.card V) ε = O_ε(log n)` 1-bit `CONGEST` rounds and assigns
every vertex `v` a layer `layer v < ℓ` such that `v` has at most `⌊(2 + ε) * a⌋` neighbors `u`
with `layer v ≤ layer u` (in particular, each layer induces a subgraph of maximum degree at most
`⌊(2 + ε) * a⌋`). -/
theorem bePartition_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a ε : ℝ} (ha_pos : 0 < a) (ha : (arboricity G : ℝ) ≤ a) (hε : 0 < ε) :
    let ℓ := bePartitionRounds (Fintype.card V) ε
    let thresh := beThreshold a ε
    ProtocolHasCongestBandwidth (bePartitionProtocol thresh) 1 2 0 ∧
    ∃ layer : V → Fin ℓ,
      (∀ v : V, (bePartitionProtocol thresh).run G (fun _ => ()) ℓ v = some (layer v).1) ∧
      ∀ v : V, ((G.neighborFinset v).filter fun u => layer v ≤ layer u).card ≤ thresh := by
  classical
  intro ℓ thresh
  refine ⟨protocolHasCongestBandwidth_bePartition thresh, ?_⟩
  have hempty := beActive_eq_empty_of_bePartitionRounds G ha_pos ha hε le_rfl
  have hall : ∀ v : V,
      ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ v).joined = true := by
    intro v
    have hnot : v ∉ beActive G thresh ℓ := by rw [hempty]; exact Finset.notMem_empty v
    rw [mem_beActive_iff] at hnot
    cases hj : ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ v).joined
    · exact absurd hj hnot
    · rfl
  have hspec := fun v => bePartition_joined_spec G thresh ℓ v (hall v)
  let layer : V → Fin ℓ := fun v =>
    ⟨((bePartitionProtocol thresh).state G (fun _ => ()) ℓ v).layer, (hspec v).1⟩
  refine ⟨layer, fun v => ?_, fun v => ?_⟩
  · change (if ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ v).joined then
      some ((bePartitionProtocol thresh).state G (fun _ => ()) ℓ v).layer else none) =
        some (layer v).1
    rw [hall v]
    rfl
  · have hsub : ((G.neighborFinset v).filter fun u => layer v ≤ layer u) ⊆
        G.neighborFinset v ∩ beActive G thresh (layer v).1 := by
      intro u hu
      obtain ⟨huv, hle⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_inter.2 ⟨huv, ?_⟩
      exact beActive_anti G thresh hle (hspec u).2.1
    exact (Finset.card_le_card hsub).trans (hspec v).2.2.1

/-- Combine a layer partition `layer : V → Fin ℓ` with per-layer proper colorings `col : V → Fin C`
into a single coloring into `Fin (ℓ * C)` ordered lexicographically by `(layer v, col v)`. -/
@[expose] def combineLayerAndColoring {V : Type*} {ℓ C : ℕ}
    (layer : V → Fin ℓ) (col : V → Fin C) (v : V) : Fin (ℓ * C) :=
  ⟨(layer v).1 * C + (col v).1, by
    have h1 : (layer v).1 + 1 ≤ ℓ := (layer v).2
    have h2 : (col v).1 < C := (col v).2
    nlinarith⟩

/-- Combining a `β`-forward-bounded `ℓ`-layer partition with a per-layer proper `C`-coloring yields
a `β`-bounded `(ℓ * C)`-coloring (`main.tex:472`). -/
theorem isBetaBoundedColoring_combineLayerAndColoring {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ C β : ℕ}
    {layer : V → Fin ℓ} {col : V → Fin C}
    (hLayer : ∀ v : V, ((G.neighborFinset v).filter fun u => layer v ≤ layer u).card ≤ β)
    (hCol : ∀ u v : V, G.Adj u v → layer u = layer v → col u ≠ col v) :
    IsBetaBoundedColoring G β (combineLayerAndColoring layer col) := by
  refine ⟨fun u v huv hEq => ?_, fun v => ?_⟩
  · have hval : (layer u).1 * C + (col u).1 = (layer v).1 * C + (col v).1 :=
      congrArg Fin.val hEq
    have hCpos : 0 < C := Nat.pos_of_ne_zero fun h0 => by have := (col u).2; omega
    have hlu : (layer u).1 = (layer v).1 := by
      have h1 : ((layer u).1 * C + (col u).1) / C = (layer u).1 := by
        rw [Nat.mul_comm _ C, Nat.mul_add_div hCpos, Nat.div_eq_of_lt (col u).2, Nat.add_zero]
      have h2 : ((layer v).1 * C + (col v).1) / C = (layer v).1 := by
        rw [Nat.mul_comm _ C, Nat.mul_add_div hCpos, Nat.div_eq_of_lt (col v).2, Nat.add_zero]
      rw [← h1, ← h2, hval]
    have hcu : (col u).1 = (col v).1 := by
      rw [hlu] at hval
      omega
    exact hCol u v huv (Fin.ext hlu) (Fin.ext hcu)
  · have hsub : largerNeighbors G (combineLayerAndColoring layer col) v ⊆
        (G.neighborFinset v).filter fun u => layer v ≤ layer u := by
      intro u hu
      obtain ⟨huv, hlt⟩ := mem_largerNeighbors.1 hu
      refine Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G v u).2 huv, ?_⟩
      change (layer v).1 * C + (col v).1 < (layer u).1 * C + (col u).1 at hlt
      change (layer v).1 ≤ (layer u).1
      by_contra hgt
      have h1 : (layer u).1 + 1 ≤ (layer v).1 := Nat.lt_of_not_ge hgt
      have h2 : (col u).1 < C := (col u).2
      nlinarith
    exact (Finset.card_le_card hsub).trans (hLayer v)

end BEPartition

/-! ### 2. Lifting the Knowledge of Arboricity Assumption (Section 4.3, `main.tex:587-596`) -/

section UnknownAlpha

/-- Bit-vector to natural-number encoding `< 2 ^ M`. -/
private def bitsToNat {M : ℕ} (f : Fin M → Bool) : ℕ :=
  ∑ i : Fin M, if f i then 2 ^ i.1 else 0

private theorem bitsToNat_lt {M : ℕ} (f : Fin M → Bool) : bitsToNat f < 2 ^ M := by
  induction M with
  | zero => simp [bitsToNat]
  | succ M ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev : (∑ i : Fin M, if f i.castSucc then 2 ^ i.1 else 0) < 2 ^ M :=
      ih (fun i => f i.castSucc)
    have hlast : (if f (Fin.last M) then 2 ^ M else 0) ≤ 2 ^ M := by
      split_ifs <;> omega
    have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by ring
    omega

private theorem bitsToNat_injective (M : ℕ) : Function.Injective (@bitsToNat M) := by
  induction M with
  | zero =>
    intro f g _
    funext i
    exact Fin.elim0 i
  | succ M ih =>
    intro f g hEq
    have h1 : bitsToNat f = bitsToNat (fun i : Fin M => f i.castSucc) +
        (if f (Fin.last M) then 2 ^ M else 0) := by
      simp [bitsToNat, Fin.sum_univ_castSucc]
    have h2 : bitsToNat g = bitsToNat (fun i : Fin M => g i.castSucc) +
        (if g (Fin.last M) then 2 ^ M else 0) := by
      simp [bitsToNat, Fin.sum_univ_castSucc]
    have hltf := bitsToNat_lt (fun i : Fin M => f i.castSucc)
    have hltg := bitsToNat_lt (fun i : Fin M => g i.castSucc)
    rw [h1, h2] at hEq
    have hlast : f (Fin.last M) = g (Fin.last M) := by
      cases hf : f (Fin.last M) <;> cases hg : g (Fin.last M) <;>
        simp only [hf, hg, Bool.false_eq_true, ↓reduceIte, add_zero] at hEq ⊢ <;> omega
    have hrest : bitsToNat (fun i : Fin M => f i.castSucc) =
        bitsToNat (fun i : Fin M => g i.castSucc) := by
      rw [hlast] at hEq
      omega
    have hinit := ih hrest
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hinit j) i

/-- Base-`b` fixed-width digit list of length `W`. -/
private def baseDigits (b W x : ℕ) : List ℕ :=
  List.ofFn fun j : Fin W => (x / b ^ j.1) % b

private theorem baseDigits_injective {b W : ℕ} (hb : 2 ≤ b) {x y : ℕ}
    (hx : x < b ^ W) (hy : y < b ^ W) (hEq : baseDigits b W x = baseDigits b W y) :
    x = y := by
  induction W generalizing x y with
  | zero =>
    simp at hx hy
    omega
  | succ W ih =>
    have h0 : x % b = y % b := by
      have hget := congrArg (fun l => l[0]?) hEq
      simpa [baseDigits] using hget
    have hdiv_eq : baseDigits b W (x / b) = baseDigits b W (y / b) := by
      apply List.ext_getElem
      · simp [baseDigits]
      · intro i hi1 hi2
        have hget := congrArg (fun l => l[i + 1]?) hEq
        have hiW : i < W := by simpa [baseDigits] using hi1
        simp only [baseDigits, List.getElem?_ofFn, Nat.add_lt_add_iff_right, hiW, ↓reduceDIte,
          Option.some.injEq] at hget
        simp only [baseDigits, List.getElem_ofFn, Nat.div_div_eq_div_mul]
        rw [← pow_succ']
        exact hget
    have hxb : x / b < b ^ W := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 (by
      rw [mul_comm, ← pow_succ']; exact hx)
    have hyb : y / b < b ^ W := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 (by
      rw [mul_comm, ← pow_succ']; exact hy)
    have hq := ih hxb hyb hdiv_eq
    have hrx := Nat.div_add_mod x b
    have hry := Nat.div_add_mod y b
    rw [hq] at hrx
    omega

/-- Any `M`-bit message packs into `W` `O(log b)`-bit `CONGEST` words whenever `2 ^ M ≤ b ^ W`. -/
theorem hasCongestBandwidth_fin_bool {M b W : ℕ} (hb : 2 ≤ b) (h : 2 ^ M ≤ b ^ W) :
    HasCongestBandwidth (Fin M → Bool) W b 0 := by
  refine ⟨fun f => baseDigits b W (bitsToNat f), fun _ => [], ?_, ?_, ?_, ?_⟩
  · intro f g hEq
    have h1 : baseDigits b W (bitsToNat f) = baseDigits b W (bitsToNat g) :=
      congrArg Prod.fst hEq
    exact bitsToNat_injective M (baseDigits_injective hb
      (lt_of_lt_of_le (bitsToNat_lt f) h) (lt_of_lt_of_le (bitsToNat_lt g) h) h1)
  · intro f; simp [baseDigits]
  · intro f x hx
    simp only [baseDigits, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact Nat.mod_lt _ (by omega)
  · intro _; simp

/-- Geometric step parameter `γ = ε / (4 + ε)` satisfying `(2 + ε / 2) * (1 + γ) = 2 + ε`
(`main.tex:594`). -/
@[expose] noncomputable def unknownAlphaGamma (ε : ℝ) : ℝ :=
  ε / (4 + ε)

theorem unknownAlphaGamma_pos {ε : ℝ} (hε : 0 < ε) : 0 < unknownAlphaGamma ε := by
  unfold unknownAlphaGamma
  positivity

theorem unknownAlpha_param_eq {ε : ℝ} (hε : 0 < ε) :
    (2 + ε / 2) * (1 + unknownAlphaGamma ε) = 2 + ε := by
  unfold unknownAlphaGamma
  have h4 : (4 + ε : ℝ) ≠ 0 := by linarith
  field_simp [h4]
  ring

/-- Number of parallel arboricity guesses `M = ⌈log(max n 1) / log(1 + γ)⌉ + 2` in Section 4.3
(`main.tex:594`). -/
@[expose] noncomputable def unknownAlphaNumGuesses (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (max (n : ℝ) 1) / Real.log (1 + unknownAlphaGamma ε)) + 2

/-- Degree threshold for parallel execution `i` of unknown-`α` `BE_Partition` (`main.tex:594`). -/
@[expose] noncomputable def unknownAlphaThresh (ε : ℝ) (i : ℕ) : ℕ :=
  beThreshold ((1 + unknownAlphaGamma ε) ^ i) (ε / 2)

theorem unknownAlphaThresh_eq_floor (ε : ℝ) (i : ℕ) :
    unknownAlphaThresh ε i = Nat.floor ((2 + ε / 2) * (1 + unknownAlphaGamma ε) ^ i) :=
  rfl

/-- First index `i : Fin M` where `(s i).joined = true`, if any. -/
@[expose] def firstJoined {M : ℕ} (s : Fin M → BEPartitionState) : Option (ℕ × ℕ) :=
  (List.finRange M).findSome? fun i =>
    if (s i).joined then some (i.1, (s i).layer) else none

/-- Section 4.3 (`main.tex:592-596`) unknown-`α` `BE_Partition`: runs `M = O_ε(log n)` parallel
1-bit instances of `BE_Partition((1 + γ)^i, ε / 2)` for `i = 0, ..., M - 1` and outputs
`(i(v), layer_i(v))` for the smallest `i` in which `v` joined a layer. -/
@[expose] noncomputable def bePartitionUnknownAlphaProtocol (n : ℕ) (ε : ℝ) :
    BroadcastProtocol Unit
      (Fin (unknownAlphaNumGuesses n ε) → BEPartitionState)
      (Fin (unknownAlphaNumGuesses n ε) → Bool)
      (Option (ℕ × ℕ)) where
  init _ := fun i => (bePartitionProtocol (unknownAlphaThresh ε i.1)).init ()
  send r s := fun i => (bePartitionProtocol (unknownAlphaThresh ε i.1)).send r (s i)
  recv r s msgs := fun i =>
    (bePartitionProtocol (unknownAlphaThresh ε i.1)).recv r (s i) (msgs.map fun m => m i)
  output s := firstJoined s

/-- CONGEST word count for `bePartitionUnknownAlphaProtocol`: packing `M = O_ε(log n)` bits into
`O(log n)`-bit words `< max 2 n` requires `W = M / Nat.log 2 (max 2 n) + 1 = O_ε(1)` words. -/
@[expose] noncomputable def unknownAlphaCongestWords (n : ℕ) (ε : ℝ) : ℕ :=
  unknownAlphaNumGuesses n ε / Nat.log 2 (max 2 n) + 1

theorem protocolHasCongestBandwidth_bePartitionUnknownAlpha (n : ℕ) (ε : ℝ) :
    ProtocolHasCongestBandwidth (bePartitionUnknownAlphaProtocol n ε)
      (unknownAlphaCongestWords n ε) (max 2 n) 0 := by
  let b := max 2 n
  have hb : 2 ≤ b := le_max_left 2 n
  have hlog_pos : 0 < Nat.log 2 b :=
    lt_of_lt_of_le (by decide : 0 < Nat.log 2 2) (Nat.log_mono_right hb)
  have hpow2 : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
  have hMle : unknownAlphaNumGuesses n ε ≤ unknownAlphaCongestWords n ε * Nat.log 2 b := by
    unfold unknownAlphaCongestWords
    dsimp only [b] at hlog_pos ⊢
    have hlt := Nat.lt_div_mul_add hlog_pos (a := unknownAlphaNumGuesses n ε)
    have hmul : (unknownAlphaNumGuesses n ε / Nat.log 2 (max 2 n) + 1) * Nat.log 2 (max 2 n) =
        unknownAlphaNumGuesses n ε / Nat.log 2 (max 2 n) * Nat.log 2 (max 2 n) +
          Nat.log 2 (max 2 n) := by
      ring
    omega
  have h2pow : 2 ^ unknownAlphaNumGuesses n ε ≤ b ^ unknownAlphaCongestWords n ε := by
    calc
      2 ^ unknownAlphaNumGuesses n ε
        ≤ 2 ^ (unknownAlphaCongestWords n ε * Nat.log 2 b) :=
          Nat.pow_le_pow_right (by omega) hMle
      _ = (2 ^ Nat.log 2 b) ^ unknownAlphaCongestWords n ε := by
          rw [mul_comm, pow_mul]
      _ ≤ b ^ unknownAlphaCongestWords n ε := Nat.pow_le_pow_left hpow2 _
  exact hasCongestBandwidth_fin_bool hb h2pow

private theorem bePartitionUnknownAlpha_state_coord {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε : ℝ) (r : ℕ) (v : V)
    (i : Fin (unknownAlphaNumGuesses n ε)) :
    ((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) r v) i =
      (bePartitionProtocol (unknownAlphaThresh ε i.1)).state G (fun _ => ()) r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (bePartitionProtocol (unknownAlphaThresh ε i.1)).recv r
      (((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) r v) i)
      (((G.neighborFinset v).val.map fun u =>
        (bePartitionUnknownAlphaProtocol n ε).send r
          ((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) r u)).map fun m => m i) = _
    rw [ih v, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun u _ => by
      change (bePartitionProtocol (unknownAlphaThresh ε i.1)).send r
        (((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) r u) i) = _
      rw [ih u]

private theorem firstJoined_eq_some {M : ℕ} (s : Fin M → BEPartitionState)
    (hEx : ∃ i : Fin M, (s i).joined = true) :
    ∃ i : Fin M,
      firstJoined s = some (i.1, (s i).layer) ∧
      (s i).joined = true ∧
      ∀ j : Fin M, j < i → (s j).joined = false := by
  let S : Finset (Fin M) := Finset.univ.filter fun i => (s i).joined = true
  have hne : S.Nonempty := let ⟨i, hi⟩ := hEx; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin M := S.min' hne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hne
  have hi₀_joined : (s i₀).joined = true := (Finset.mem_filter.1 hi₀_mem).2
  have hi₀_min : ∀ j : Fin M, j < i₀ → (s j).joined = false := by
    intro j hj
    cases h : (s j).joined with
    | false => rfl
    | true =>
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩
      exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
  refine ⟨i₀, ?_, hi₀_joined, hi₀_min⟩
  rw [firstJoined, List.findSome?_eq_some_iff]
  let l₁ : List (Fin M) := (List.finRange M).take i₀.1
  let l₂ : List (Fin M) := (List.finRange M).drop (i₀.1 + 1)
  refine ⟨l₁, i₀, l₂, ?_, ?_, ?_⟩
  · have hlen : i₀.1 < (List.finRange M).length := by simp
    have hget : (List.finRange M)[i₀.1]'hlen = i₀ := by simp
    have hsplit := List.take_append_drop i₀.1 (List.finRange M)
    have hdrop : (List.finRange M).drop i₀.1 = i₀ :: l₂ := by
      rw [List.drop_eq_getElem_cons hlen, hget]
    rw [← hdrop, hsplit]
  · simp [hi₀_joined]
  · intro j hj
    have hlt : j < i₀ := by
      have hmem := List.mem_iff_getElem.1 hj
      obtain ⟨idx, hidx, rfl⟩ := hmem
      have hidx_lt : idx < i₀.1 := by
        dsimp only [l₁] at hidx
        have := List.length_take_le i₀.1 (List.finRange M)
        omega
      simp only [l₁, List.getElem_take, List.getElem_finRange]
      exact hidx_lt
    simp [hi₀_min j hlt]

/-- **Section 4.3 Unknown-`α` `BE_Partition` Specification** (`main.tex:592-596`):
Without vertices knowing `α`, running `bePartitionUnknownAlphaProtocol n ε` for
`ℓ = bePartitionRounds n (ε / 2) = O_ε(log n)` CONGEST rounds assigns every vertex `v` a pair
`(i(v), r(v))` with:
1. `i(v) ≤ i* := ⌈log(max 1 (arboricity G)) / log(1 + γ)⌉` (`= O_ε(log α + 1)`) and `r(v) < ℓ`,
   flattening to `L(v) = i(v) * ℓ + r(v) < (i* + 1) * ℓ = O_ε((log α + 1) * (log n + 1))` layers;
2. every vertex `v` has at most `⌊(2 + ε) * max 1 (arboricity G)⌋` neighbors `u` with
   `L(v) ≤ L(u)`;
3. every vertex obtains a local upper-bounded estimate `α(v) := (1 + γ)^(i(v) - 1)` (or `1` when
   `i(v) = 0`) satisfying `α(v) ≤ max 1 (arboricity G)`. -/
theorem bePartitionUnknownAlpha_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) :
    let n := Fintype.card V
    let ℓ := bePartitionRounds n (ε / 2)
    let γ := unknownAlphaGamma ε
    let α := max 1 (arboricity G)
    let iStar := Nat.ceil (Real.log (α : ℝ) / Real.log (1 + γ))
    let totalLayers := (iStar + 1) * ℓ
    ProtocolHasCongestBandwidth (bePartitionUnknownAlphaProtocol n ε)
      (unknownAlphaCongestWords n ε) (max 2 n) 0 ∧
    ∃ (guess : V → ℕ) (layer : V → Fin totalLayers),
      (∀ v : V,
        (bePartitionUnknownAlphaProtocol n ε).run G (fun _ => ()) ℓ v =
          some (guess v, (layer v).1 % ℓ) ∧
        (layer v).1 = guess v * ℓ + (layer v).1 % ℓ ∧
        guess v ≤ iStar ∧
        (if guess v = 0 then (1 : ℝ) else (1 + γ) ^ (guess v - 1)) ≤ (α : ℝ)) ∧
      ∀ v : V,
        ((G.neighborFinset v).filter fun u => layer v ≤ layer u).card ≤
          beThreshold (α : ℝ) ε := by
  classical
  intro n ℓ γ α iStar totalLayers
  refine ⟨protocolHasCongestBandwidth_bePartitionUnknownAlpha n ε, ?_⟩
  have hγ_pos : 0 < γ := unknownAlphaGamma_pos hε
  have h1γ_gt : 1 < 1 + γ := by linarith
  have hlogγ_pos : 0 < Real.log (1 + γ) := Real.log_pos h1γ_gt
  have hα_pos : (0 : ℝ) < (α : ℝ) := by
    have : 1 ≤ α := le_max_left 1 (arboricity G)
    exact_mod_cast (by omega : 0 < α)
  -- `iStar < unknownAlphaNumGuesses n ε` because `α ≤ max n 1`.
  have hα_le_max : (α : ℝ) ≤ max (n : ℝ) 1 := by
    have hmax_le : G.maxDegree ≤ n := by
      rcases isEmpty_or_nonempty V with hE | hNE
      · simp [SimpleGraph.maxDegree]
      · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
        rw [hv, ← G.card_neighborFinset_eq_degree v]
        exact Finset.card_le_univ (G.neighborFinset v)
    have harb_le : arboricity G ≤ n := (arboricity_le_maxDegree G).trans hmax_le
    have h1 : α ≤ max n 1 := by omega
    have h2 : (α : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := Nat.cast_le.2 h1
    simpa [Nat.cast_max] using h2
  have hiStar_lt_M : iStar < unknownAlphaNumGuesses n ε := by
    have hlog_le : Real.log (α : ℝ) ≤ Real.log (max (n : ℝ) 1) :=
      Real.log_le_log hα_pos hα_le_max
    have hdiv_le : Real.log (α : ℝ) / Real.log (1 + γ) ≤
        Real.log (max (n : ℝ) 1) / Real.log (1 + γ) :=
      div_le_div_of_nonneg_right hlog_le hlogγ_pos.le
    have hceil_le : iStar ≤
        Nat.ceil (Real.log (max (n : ℝ) 1) / Real.log (1 + γ)) :=
      Nat.ceil_mono hdiv_le
    dsimp only [γ] at hceil_le
    unfold unknownAlphaNumGuesses
    omega
  -- `(1 + γ) ^ iStar ≥ α`, so execution `iStar` terminates on all vertices.
  have hpow_ge_α : (α : ℝ) ≤ (1 + γ) ^ iStar := by
    have hle : Real.log (α : ℝ) / Real.log (1 + γ) ≤ (iStar : ℝ) := Nat.le_ceil _
    have hmul : Real.log (α : ℝ) ≤ (iStar : ℝ) * Real.log (1 + γ) :=
      (div_le_iff₀ hlogγ_pos).1 hle
    rw [← Real.log_pow] at hmul
    exact (Real.log_le_log_iff hα_pos (by positivity)).1 hmul
  have harb_le_pow : (arboricity G : ℝ) ≤ (1 + γ) ^ iStar := by
    have h1 : (arboricity G : ℝ) ≤ (α : ℝ) := Nat.cast_le.2 (le_max_right 1 (arboricity G))
    exact h1.trans hpow_ge_α
  have hpow_pos : (0 : ℝ) < (1 + γ) ^ iStar := by positivity
  have hempty_star := beActive_eq_empty_of_bePartitionRounds G hpow_pos harb_le_pow
    (half_pos hε) (thresh := unknownAlphaThresh ε iStar) le_rfl
  -- Also `(1 + γ) ^ iStar ≤ (1 + γ) * α`.
  have hpow_le_mul : (1 + γ) ^ iStar ≤ (1 + γ) * (α : ℝ) := by
    rcases Nat.eq_zero_or_pos iStar with h0 | hpos
    · rw [h0, pow_zero]
      have hα1 : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.2 (le_max_left 1 _)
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
  -- Every vertex joined in execution `iStar`.
  have hjoined_star : ∀ v : V,
      (((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) ℓ v)
        ⟨iStar, hiStar_lt_M⟩).joined = true := by
    intro v
    rw [bePartitionUnknownAlpha_state_coord]
    have hnot : v ∉ beActive G (unknownAlphaThresh ε iStar) ℓ := by
      rw [hempty_star]; exact Finset.notMem_empty v
    rw [mem_beActive_iff] at hnot
    cases hj : ((bePartitionProtocol (unknownAlphaThresh ε iStar)).state G (fun _ => ()) ℓ v).joined
    · exact absurd hj hnot
    · rfl
  -- Extract the first joined execution `i(v)` and layer `r(v)` for every vertex `v`.
  have hfirst : ∀ v : V, ∃ i : Fin (unknownAlphaNumGuesses n ε),
      (bePartitionUnknownAlphaProtocol n ε).run G (fun _ => ()) ℓ v =
        some (i.1, ((bePartitionProtocol (unknownAlphaThresh ε i.1)).state G
          (fun _ => ()) ℓ v).layer) ∧
      ((bePartitionProtocol (unknownAlphaThresh ε i.1)).state G
        (fun _ => ()) ℓ v).joined = true ∧
      ∀ j : Fin (unknownAlphaNumGuesses n ε), j < i →
        ((bePartitionProtocol (unknownAlphaThresh ε j.1)).state G
          (fun _ => ()) ℓ v).joined = false := by
    intro v
    obtain ⟨i, hrun, hj, hmin⟩ := firstJoined_eq_some
      ((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) ℓ v)
      ⟨⟨iStar, hiStar_lt_M⟩, hjoined_star v⟩
    refine ⟨i, ?_, ?_, fun j hlt => ?_⟩
    · change firstJoined ((bePartitionUnknownAlphaProtocol n ε).state G (fun _ => ()) ℓ v) = _
      rw [hrun, bePartitionUnknownAlpha_state_coord]
    · rwa [← bePartitionUnknownAlpha_state_coord G n ε ℓ v i]
    · have := hmin j hlt
      rwa [← bePartitionUnknownAlpha_state_coord G n ε ℓ v j]
  choose iv hiv_run hiv_join hiv_min using hfirst
  have hiv_le : ∀ v : V, (iv v).1 ≤ iStar := by
    intro v
    by_contra hgt
    have hlt : ⟨iStar, hiStar_lt_M⟩ < iv v := Nat.lt_of_not_ge hgt
    have hfalse := hiv_min v ⟨iStar, hiStar_lt_M⟩ hlt
    have htrue : ((bePartitionProtocol (unknownAlphaThresh ε iStar)).state G
        (fun _ => ()) ℓ v).joined = true := by
      simpa [bePartitionUnknownAlpha_state_coord] using hjoined_star v
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hspec_v : ∀ v : V,
      ((bePartitionProtocol (unknownAlphaThresh ε (iv v).1)).state G
        (fun _ => ()) ℓ v).layer < ℓ ∧
      v ∈ beActive G (unknownAlphaThresh ε (iv v).1)
        ((bePartitionProtocol (unknownAlphaThresh ε (iv v).1)).state G
          (fun _ => ()) ℓ v).layer ∧
      (G.neighborFinset v ∩ beActive G (unknownAlphaThresh ε (iv v).1)
        ((bePartitionProtocol (unknownAlphaThresh ε (iv v).1)).state G
          (fun _ => ()) ℓ v).layer).card ≤ unknownAlphaThresh ε (iv v).1 := fun v => by
    have h := bePartition_joined_spec G (unknownAlphaThresh ε (iv v).1) ℓ v (hiv_join v)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  let rv : V → ℕ := fun v =>
    ((bePartitionProtocol (unknownAlphaThresh ε (iv v).1)).state G (fun _ => ()) ℓ v).layer
  let layer : V → Fin totalLayers := fun v =>
    ⟨(iv v).1 * ℓ + rv v, by
      have h1 : (iv v).1 ≤ iStar := hiv_le v
      have h2 : rv v < ℓ := (hspec_v v).1
      have h3 : (iv v).1 * ℓ + ℓ ≤ (iStar + 1) * ℓ := by
        rw [add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right ℓ h1) ℓ
      omega⟩
  refine ⟨fun v => (iv v).1, layer, fun v => ?_, fun v => ?_⟩
  · have hℓ_pos : 0 < ℓ := bePartitionRounds_pos n (ε / 2)
    have hmod : (layer v).1 % ℓ = rv v := by
      change ((iv v).1 * ℓ + rv v) % ℓ = rv v
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hspec_v v).1]
    refine ⟨by rw [hmod]; exact hiv_run v, by rw [hmod], hiv_le v, ?_⟩
    split_ifs with h0
    · exact Nat.one_le_cast.2 (le_max_left 1 _)
    · have hle_sub : (iv v).1 - 1 ≤ iStar - 1 := Nat.sub_le_sub_right (hiv_le v) 1
      have hpos_star : 0 < iStar := by
        dsimp only at h0
        have := hiv_le v
        omega
      have hpow_le : (1 + γ) ^ ((iv v).1 - 1) ≤ (1 + γ) ^ (iStar - 1) :=
        pow_le_pow_right₀ (by linarith) hle_sub
      have hlt_α : (1 + γ) ^ (iStar - 1) ≤ (α : ℝ) := by
        have hsplit : (1 + γ) ^ iStar = (1 + γ) * (1 + γ) ^ (iStar - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos_star, pow_succ']
        have : (1 + γ) * (1 + γ) ^ (iStar - 1) ≤ (1 + γ) * (α : ℝ) := hsplit ▸ hpow_le_mul
        exact le_of_mul_le_mul_left this (by linarith)
      exact hpow_le.trans hlt_α
  · -- Forward neighbors `u` with `layer v ≤ layer u` were active in execution `iv v`
    -- at round `rv v`.
    have hsub : ((G.neighborFinset v).filter fun u => layer v ≤ layer u) ⊆
        G.neighborFinset v ∩ beActive G (unknownAlphaThresh ε (iv v).1) (rv v) := by
      intro u hu
      obtain ⟨huv, hle⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_inter.2 ⟨huv, ?_⟩
      change (iv v).1 * ℓ + rv v ≤ (iv u).1 * ℓ + rv u at hle
      have hrv_lt : rv v < ℓ := (hspec_v v).1
      have hru_lt : rv u < ℓ := (hspec_v u).1
      have hiv_le_u : (iv v).1 ≤ (iv u).1 := by
        by_contra hgt
        have h1 : (iv u).1 + 1 ≤ (iv v).1 := Nat.lt_of_not_ge hgt
        nlinarith
      rcases Nat.lt_or_eq_of_le hiv_le_u with hlt_i | heq_i
      · -- `u` did not join in execution `iv v` at all, hence was active at round `rv v < ℓ`.
        have hu_active_ℓ : u ∈ beActive G (unknownAlphaThresh ε (iv v).1) ℓ :=
          mem_beActive_iff.2 (hiv_min u (iv v) hlt_i)
        exact beActive_anti G _ (le_of_lt hrv_lt) hu_active_ℓ
      · -- Same execution `iv u = iv v`, so `rv v ≤ rv u`, hence `u` was active at round `rv v`.
        have hrv_le_u : rv v ≤ rv u := by rw [heq_i] at hle; omega
        have hu_act : u ∈ beActive G (unknownAlphaThresh ε (iv v).1) (rv u) := by
          have := (hspec_v u).2.1
          simpa [rv, heq_i] using this
        exact beActive_anti G _ hrv_le_u hu_act
    have hthresh_le : unknownAlphaThresh ε (iv v).1 ≤ beThreshold (α : ℝ) ε := by
      unfold unknownAlphaThresh beThreshold
      refine Nat.floor_mono ?_
      have h1 : (1 + γ) ^ (iv v).1 ≤ (1 + γ) ^ iStar :=
        pow_le_pow_right₀ (by linarith) (hiv_le v)
      have h2 : (1 + γ) ^ (iv v).1 ≤ (1 + γ) * (α : ℝ) := h1.trans hpow_le_mul
      have h3 : (2 + ε / 2) * (1 + γ) ^ (iv v).1 ≤ (2 + ε / 2) * ((1 + γ) * (α : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      calc
        (2 + ε / 2) * (1 + γ) ^ (iv v).1 ≤ (2 + ε / 2) * ((1 + γ) * (α : ℝ)) := h3
        _ = ((2 + ε / 2) * (1 + γ)) * (α : ℝ) := by ring
        _ = (2 + ε) * (α : ℝ) := by rw [unknownAlpha_param_eq hε]
    exact ((Finset.card_le_card hsub).trans (hspec_v v).2.2).trans hthresh_le

end UnknownAlpha

end Papers.arxiv_2402_09011
