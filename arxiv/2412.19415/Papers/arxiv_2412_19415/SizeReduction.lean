module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.SizeReductionMath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Size-Reduction State and $O(1)$ Updates (Lemma 3, Part 1)

This module defines the chunk-level PPS interface `ChunkMethod` and the dynamic bucket-and-chunk
data structure `SizeReductionState` of Section 3.1 (`main.tex:340-443`) of Jinchao Huang and Sibo
Wang, *DIPS: Optimal Dynamic Index for Poisson $\pi$ps Sampling* (`arXiv:2412.19415`).

It establishes:
- Linear per-instance space usage (`localSpace_le`), sharing a single global `M.sharedSpace`
  table across all active chunks;
- Strict $O(1)$ worst-case `insert`, `delete`, and `changeWeight` updates preserving exact bucket
  partitioning and normalized chunk weights.

The exact repaired PPS `query`, `WindowedPPSCore`/`ChunkMethod` adapters, and Lemma 3 (`wss_sr`)
are proved in `Papers.arxiv_2412_19415.SizeReductionQuery`.

## Main definitions

* `Papers.arxiv_2412_19415.ChunkMethod`: dynamic chunk-level PPS index on `Fin L` with
  normalized weights in `(1, maxWeight]`.
* `Papers.arxiv_2412_19415.SizeReductionState`: dynamic bucket-and-chunk state over an
  arbitrary key type `α`.
* `Papers.arxiv_2412_19415.SizeReductionState.empty`, `insert`, `delete`, `changeWeight`.

## Main results

* `Papers.arxiv_2412_19415.SizeReductionState.localSpace_le`
* `Papers.arxiv_2412_19415.SizeReductionState.valid_empty`, `valid_insert`, `valid_delete`,
  `valid_changeWeight`
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal

/-! ### Section 1: Chunk-Level PPS Method Interface -/

/-- Dynamic PPS data structure interface for a single chunk $C_t$ storing up to $L$ active buckets
indexed by `Fin L` with normalized weights in $(1, \mathrm{maxWeight}]$ and scaling $c = 1$
(`main.tex:353, 364-366`). `localSpace` counts per-chunk memory while `sharedSpace` counts a single
global auxiliary table shared across all chunks (e.g., the lookup table of Lemma 4). -/
structure ChunkMethod (b L : ℕ) (maxWeight : ℝ) where
  /-- Concrete per-chunk state. -/
  State : Type*
  /-- Representation invariant. -/
  Valid : State → Prop
  /-- Active local bucket slots stored in the chunk. -/
  elems : State → Finset (Fin L)
  /-- Normalized bucket weights stored in the chunk. -/
  weight : State → Fin L → ℝ
  /-- Per-chunk space usage (in words), excluding `sharedSpace`. -/
  localSpace : State → ℕ
  /-- Global shared auxiliary table size (in words), allocated once across all chunks. -/
  sharedSpace : ℕ
  /-- Linear per-element space coefficient. -/
  spaceConst : ℕ
  /-- Constant per-chunk space overhead. -/
  spaceConst0 : ℕ
  /-- Constant upper bound on expected query time. -/
  queryConst : ℕ
  /-- Constant upper bound on single-operation update step count. -/
  updConst : ℕ
  /-- Allocate an empty chunk state. -/
  empty : State
  /-- Answer a PPS query for $\Phi_C = \langle \mathrm{elems}\, s, \mathrm{weight}\, s, 1 \rangle$.
  -/
  query : State → CostedPMF (Finset (Fin L))
  /-- Update the normalized weight of an active slot `k ∈ elems s`. -/
  changeWeight : State → Fin L → ℝ → State × ℕ
  /-- Insert a fresh slot `k ∉ elems s` with normalized weight in `(1, maxWeight]`. -/
  insert : State → Fin L → ℝ → State × ℕ
  /-- Delete an active slot `k ∈ elems s`. -/
  delete : State → Fin L → State × ℕ
  /-- Every active slot has normalized weight in `(1, maxWeight]`. -/
  valid_base : ∀ {s}, Valid s → ∀ k ∈ elems s, 1 < weight s k ∧ weight s k ≤ maxWeight
  /-- Per-chunk space is linear in the number of active slots in the chunk. -/
  localSpace_le : ∀ {s}, Valid s → localSpace s ≤ spaceConst * (elems s).card + spaceConst0
  /-- Correctness of `empty`. -/
  valid_empty : Valid empty ∧ elems empty = ∅
  /-- Exact PPS query semantics and $O(1)$ expected query time. -/
  query_spec : ∀ {s} (hs : Valid s),
    let Φ : PPSInstance (Fin L) :=
      ⟨elems s, weight s, 1, zero_lt_one, le_rfl, fun k hk => by linarith [(valid_base hs k hk).1]⟩
    (query s).output = ppsPMF Φ ∧ (query s).expectedTime ≤ queryConst
  /-- Correctness and $O(1)$ step count of `changeWeight`. -/
  valid_changeWeight : ∀ {s k wNew}, Valid s → k ∈ elems s → 1 < wNew → wNew ≤ maxWeight →
    let r := changeWeight s k wNew
    Valid r.1 ∧ elems r.1 = elems s ∧ weight r.1 = Function.update (weight s) k wNew ∧
      r.2 ≤ updConst
  /-- Correctness and $O(1)$ step count of `insert`. -/
  valid_insert : ∀ {s k wNew}, Valid s → k ∉ elems s → 1 < wNew → wNew ≤ maxWeight →
    let r := insert s k wNew
    Valid r.1 ∧ elems r.1 = Insert.insert k (elems s) ∧
      weight r.1 = Function.update (weight s) k wNew ∧ r.2 ≤ updConst
  /-- Correctness and $O(1)$ step count of `delete`. -/
  valid_delete : ∀ {s k}, Valid s → k ∈ elems s →
    let r := delete s k
    Valid r.1 ∧ elems r.1 = (elems s).erase k ∧ weight r.1 = weight s ∧ r.2 ≤ updConst

namespace ChunkMethod

/-- Total normalized weight $w'(C) = \sum_{k \in \mathcal{S}_C} w_C(k)$ of a chunk state. -/
noncomputable def totalWeight {b L : ℕ} {maxWeight : ℝ} (M : ChunkMethod b L maxWeight)
    (s : M.State) : ℝ :=
  ∑ k ∈ M.elems s, M.weight s k

/-- Sum expansion of `ChunkMethod.totalWeight`. -/
theorem totalWeight_eq_sum {b L : ℕ} {maxWeight : ℝ} (M : ChunkMethod b L maxWeight)
    (s : M.State) : M.totalWeight s = ∑ k ∈ M.elems s, M.weight s k := by
  rfl

end ChunkMethod

/-! ### Section 2: Size-Reduction State and Invariant -/

/-- Dynamic bucket-and-chunk structure of Section 3.1 (`main.tex:340-443`), parameterized by a
chunk-level PPS method `M : ChunkMethod b L maxWeight`. Stores zero-weight elements separately in
`zeroArr`, all positive-weight elements in `allPos`, nonempty buckets in `buckets`, and nonempty
chunks in `chunks`. -/
structure SizeReductionState (α : Type*) [DecidableEq α] {b L : ℕ} {maxWeight : ℝ}
    (M : ChunkMethod b L maxWeight) where
  /-- Scaling parameter $c \in (0, 1]$. -/
  paramC : ℝ
  /-- Dynamic array storing all zero-weight elements $\mathcal{S}_0$. -/
  zeroArr : DynamicWeightArray α
  /-- Dynamic array storing all positive-weight elements $\mathcal{S}_+$. -/
  allPos : DynamicWeightArray α
  /-- Hash table mapping each active bucket index $j$ to its `DynamicWeightArray`. -/
  buckets : ℤ → Option (DynamicWeightArray α)
  /-- Finite support of `buckets` (set of nonempty bucket indices). -/
  activeBuckets : Finset ℤ
  /-- Hash table mapping each active chunk index $t$ to its `M.State`. -/
  chunks : ℤ → Option M.State
  /-- Finite support of `chunks` (set of nonempty chunk indices). -/
  activeChunks : Finset ℤ

namespace SizeReductionState

variable {α : Type*} [DecidableEq α] {b L : ℕ} {maxWeight : ℝ} {M : ChunkMethod b L maxWeight}

/-- Abstract element set $\mathcal{S} = \mathcal{S}_0 \cup \mathcal{S}_+$. -/
def elems (st : SizeReductionState α M) : Finset α :=
  st.zeroArr.elems ∪ st.allPos.elems

/-- Abstract weight function $w : \mathcal{S} \to \mathbb{R}_{\ge 0}$. -/
def weight (st : SizeReductionState α M) (v : α) : ℝ :=
  if v ∈ st.allPos.elems then st.allPos.weights v else 0

/-- Per-instance space usage (excluding `M.sharedSpace`). -/
def localSpace (st : SizeReductionState α M) : ℕ :=
  st.zeroArr.space + st.allPos.space +
    (∑ j ∈ st.activeBuckets, match st.buckets j with | none => 0 | some d => d.space) +
    (∑ t ∈ st.activeChunks, match st.chunks t with | none => 0 | some cst => M.localSpace cst) + 8

/-- Total space usage including one shared global table `M.sharedSpace`. -/
def space (st : SizeReductionState α M) : ℕ :=
  st.localSpace + M.sharedSpace

/-- Every positive-weight element belongs to `st.elems`. -/
theorem allPos_subset_elems (st : SizeReductionState α M) : st.allPos.elems ⊆ st.elems := by
  exact Finset.subset_union_right

/-- On positive-weight elements, `st.weight` agrees with `st.allPos.weights`. -/
theorem weight_of_mem_allPos {st : SizeReductionState α M} {v : α} (hv : v ∈ st.allPos.elems) :
    st.weight v = st.allPos.weights v := by
  unfold weight; exact ite_eq_left hv

/-- Total space decomposes into local space plus shared table space. -/
theorem space_eq_add (st : SizeReductionState α M) :
    st.space = st.localSpace + M.sharedSpace := by
  rfl

/-- Full structural invariant of `SizeReductionState` for capacity `maxCard ≤ 4 * b ^ L`. -/
structure Valid (maxCard : ℕ) (st : SizeReductionState α M) : Prop where
  /-- Base $b \ge 2$. -/
  hb : 2 ≤ b
  /-- Chunk width $L \ge 1$. -/
  hL : 0 < L
  /-- Capacity fits inside the size-reduction window `4 * b ^ L`. -/
  hmax_le : maxCard ≤ 4 * b ^ L
  /-- Chunk method's weight ceiling covers `maxCard * b ^ L`. -/
  hmaxW : (maxCard : ℝ) * (b : ℝ) ^ L ≤ maxWeight
  /-- Scaling parameter bounds $0 < c \le 1$. -/
  hc0 : 0 < st.paramC
  hc1 : st.paramC ≤ 1
  /-- Zero-weight array is valid and every entry has weight `0`. -/
  zero_valid : st.zeroArr.Valid
  zero_weights : ∀ v ∈ st.zeroArr.elems, st.zeroArr.weights v = 0
  /-- Positive-weight array is valid and every entry has strictly positive weight. -/
  pos_valid : st.allPos.Valid
  pos_weights : ∀ v ∈ st.allPos.elems, 0 < st.allPos.weights v
  /-- Zero-weight and positive-weight sets are disjoint. -/
  disj_zero_pos : Disjoint st.zeroArr.elems st.allPos.elems
  /-- Total cardinality is within `maxCard`. -/
  card_le : st.elems.card ≤ maxCard
  /-- `activeBuckets` is the exact support of `buckets`. -/
  activeBuckets_iff : ∀ j, j ∈ st.activeBuckets ↔ (st.buckets j).isSome
  /-- Every positive-weight element's bucket is active. -/
  pos_in_bucket : ∀ v ∈ st.allPos.elems, bucketIndex b (st.allPos.weights v) ∈ st.activeBuckets
  /-- Every active bucket holds the exact nonempty set of elements with that bucket index. -/
  bucket_valid : ∀ j d, st.buckets j = some d →
    d.Valid ∧ d.elems.Nonempty ∧
      (∀ v, v ∈ d.elems ↔ v ∈ st.allPos.elems ∧ bucketIndex b (st.allPos.weights v) = j) ∧
      (∀ v ∈ d.elems, d.weights v = st.allPos.weights v)
  /-- `activeChunks` is the exact support of `chunks`. -/
  activeChunks_iff : ∀ t, t ∈ st.activeChunks ↔ (st.chunks t).isSome
  /-- Every active bucket's chunk is active. -/
  bucket_in_chunk : ∀ j ∈ st.activeBuckets, chunkIndex L j ∈ st.activeChunks
  /-- Every active chunk holds the exact nonempty set of active local buckets with normalized
  weights $w'(B_j)$. -/
  chunk_valid : ∀ t cst, st.chunks t = some cst →
    M.Valid cst ∧ (M.elems cst).Nonempty ∧
      (∀ k : Fin L, k ∈ M.elems cst ↔ t * (L : ℤ) + (k.val : ℤ) ∈ st.activeBuckets) ∧
      (∀ k ∈ M.elems cst, ∀ d, st.buckets (t * (L : ℤ) + (k.val : ℤ)) = some d →
        M.weight cst k = normWeight b L t d.totalWeight)

/-! ### Section 3: Cardinality Partitioning and Linear Space Bound -/

/-- Every element in `st.elems` has nonnegative weight. -/
theorem Valid.weight_nonneg {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    {v : α} : 0 ≤ st.weight v := by
  unfold weight
  by_cases hv : v ∈ st.allPos.elems
  · rw [ite_eq_left hv]; exact (hst.pos_weights v hv).le
  · rw [ite_eq_right hv]

/-- Exact positive-weight set filter characterization. -/
theorem Valid.allPos_eq_filter {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) :
    st.allPos.elems = st.elems.filter (fun v => 0 < st.weight v) := by
  ext v
  rw [Finset.mem_filter, elems, Finset.mem_union]
  unfold weight
  constructor
  · intro hv
    refine ⟨Or.inr hv, ?_⟩
    rw [ite_eq_left hv]
    exact hst.pos_weights v hv
  · rintro ⟨_, hpos⟩
    by_cases hv : v ∈ st.allPos.elems
    · exact hv
    · rw [ite_eq_right hv] at hpos
      exact absurd hpos (lt_irrefl 0)

/-- Total weight of the PPS instance equals `st.allPos.totalWeight`. -/
theorem Valid.totalWeight_eq_allPos {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) :
    ∑ v ∈ st.elems, st.weight v = st.allPos.totalWeight := by
  rw [elems, Finset.sum_union hst.disj_zero_pos]
  have hzero : ∑ v ∈ st.zeroArr.elems, st.weight v = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    unfold weight
    rw [ite_eq_right (Finset.disjoint_left.mp hst.disj_zero_pos hv)]
  have hpos : ∑ v ∈ st.allPos.elems, st.weight v = ∑ v ∈ st.allPos.elems, st.allPos.weights v :=
    Finset.sum_congr rfl fun v hv => by unfold weight; rw [ite_eq_left hv]
  rw [hzero, zero_add, hpos, hst.pos_valid.totalWeight_eq]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; exact DynamicWeightArray.mem_elems_iff_mem_arr.trans List.mem_toFinset.symm

/-- Sum of bucket cardinalities equals `st.allPos.elems.card`. -/
theorem Valid.sum_bucket_cards {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) :
    (∑ j ∈ st.activeBuckets, match st.buckets j with | none => 0 | some d => d.elems.card) =
      st.allPos.elems.card := by
  have hpart : st.allPos.elems =
      st.activeBuckets.biUnion
        (fun j => match st.buckets j with | none => ∅ | some d => d.elems) := by
    ext v
    simp only [Finset.mem_biUnion]
    constructor
    · intro hv
      set j := bucketIndex b (st.allPos.weights v)
      have hj : j ∈ st.activeBuckets := hst.pos_in_bucket v hv
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hj)
      refine ⟨j, hj, ?_⟩
      rw [hd]
      exact ((hst.bucket_valid j d hd).2.2.1 v).mpr ⟨hv, rfl⟩
    · rintro ⟨j, _, hv⟩
      cases hd : st.buckets j with
      | none => rw [hd] at hv; exact absurd hv (Finset.notMem_empty v)
      | some d =>
        rw [hd] at hv
        exact (((hst.bucket_valid j d hd).2.2.1 v).mp hv).1
  have hdisj : Set.PairwiseDisjoint (st.activeBuckets : Set ℤ)
      (fun j => match st.buckets j with | none => ∅ | some d => d.elems) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    cases hd1 : st.buckets j₁ with
    | none => rw [hd1] at hv1; exact absurd hv1 (Finset.notMem_empty v)
    | some d1 =>
      cases hd2 : st.buckets j₂ with
      | none => rw [hd2] at hv2; exact absurd hv2 (Finset.notMem_empty v)
      | some d2 =>
        rw [hd1] at hv1; rw [hd2] at hv2
        have e1 := (((hst.bucket_valid j₁ d1 hd1).2.2.1 v).mp hv1).2
        have e2 := (((hst.bucket_valid j₂ d2 hd2).2.2.1 v).mp hv2).2
        exact hne (e1.symm.trans e2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases st.buckets j <;> simp

/-- Sum of chunk cardinalities equals `st.activeBuckets.card`. -/
theorem Valid.sum_chunk_cards {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) :
    (∑ t ∈ st.activeChunks, match st.chunks t with | none => 0 | some cst => (M.elems cst).card) =
      st.activeBuckets.card := by
  let lift : ℤ → Finset ℤ := fun t =>
    match st.chunks t with
    | none => ∅
    | some cst => (M.elems cst).image fun k : Fin L => t * (L : ℤ) + (k.val : ℤ)
  have hpart : st.activeBuckets = st.activeChunks.biUnion lift := by
    ext j
    simp only [Finset.mem_biUnion, lift]
    constructor
    · intro hj
      set t := chunkIndex L j
      have ht : t ∈ st.activeChunks := hst.bucket_in_chunk j hj
      obtain ⟨cst, hst_c⟩ := Option.isSome_iff_exists.mp ((hst.activeChunks_iff t).mp ht)
      refine ⟨t, ht, ?_⟩
      rw [hst_c, Finset.mem_image]
      refine ⟨localBucketIndex L hst.hL j, ?_, chunkIndex_mul_add_local hst.hL j⟩
      rw [(hst.chunk_valid t cst hst_c).2.2.1, chunkIndex_mul_add_local hst.hL j]
      exact hj
    · rintro ⟨t, _, hj⟩
      cases hst_c : st.chunks t with
      | none => rw [hst_c] at hj; exact absurd hj (Finset.notMem_empty j)
      | some cst =>
        rw [hst_c, Finset.mem_image] at hj
        rcases hj with ⟨k, hk, rfl⟩
        exact ((hst.chunk_valid t cst hst_c).2.2.1 k).mp hk
  have hdisj : Set.PairwiseDisjoint (st.activeChunks : Set ℤ) lift := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    dsimp only [lift] at hj1 hj2
    cases hc1 : st.chunks t₁ with
    | none => rw [hc1] at hj1; exact absurd hj1 (Finset.notMem_empty j)
    | some c1 =>
      cases hc2 : st.chunks t₂ with
      | none => rw [hc2] at hj2; exact absurd hj2 (Finset.notMem_empty j)
      | some c2 =>
        rw [hc1, Finset.mem_image] at hj1; rw [hc2, Finset.mem_image] at hj2
        rcases hj1 with ⟨k₁, _, rfl⟩
        rcases hj2 with ⟨k₂, _, heq⟩
        have e1 := (chunkIndex_of_mul_add hst.hL t₁ k₁).1
        have e2 := (chunkIndex_of_mul_add hst.hL t₂ k₂).1
        rw [heq] at e2
        exact hne (e1.symm.trans e2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [lift]
  cases st.chunks t with
  | none => simp
  | some cst =>
    rw [Finset.card_image_of_injective]
    intro k₁ k₂ h
    have : (k₁.val : ℤ) = (k₂.val : ℤ) := by linarith
    exact Fin.ext (by exact_mod_cast this)

/-- Linear per-instance space bound:
`localSpace st ≤ (M.spaceConst + M.spaceConst0 + 8) * st.elems.card + 12`. -/
theorem Valid.localSpace_le {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard) :
    st.localSpace ≤ (M.spaceConst + M.spaceConst0 + 8) * st.elems.card + 12 := by
  have hcard_eq : st.elems.card = st.zeroArr.elems.card + st.allPos.elems.card :=
    Finset.card_union_of_disjoint hst.disj_zero_pos
  have hzero_sp : st.zeroArr.space = 3 * st.zeroArr.elems.card + 2 := hst.zero_valid.space_eq_card
  have hpos_sp : st.allPos.space = 3 * st.allPos.elems.card + 2 := hst.pos_valid.space_eq_card
  have hab_le : st.activeBuckets.card ≤ st.allPos.elems.card := by
    rw [← hst.sum_bucket_cards]
    calc st.activeBuckets.card = ∑ _j ∈ st.activeBuckets, 1 := by simp
      _ ≤ ∑ j ∈ st.activeBuckets, match st.buckets j with | none => 0 | some d => d.elems.card := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hj)
          rw [hd]
          exact Finset.Nonempty.card_pos (hst.bucket_valid j d hd).2.1
  have hac_le : st.activeChunks.card ≤ st.activeBuckets.card := by
    rw [← hst.sum_chunk_cards]
    calc st.activeChunks.card = ∑ _t ∈ st.activeChunks, 1 := by simp
      _ ≤ ∑ t ∈ st.activeChunks,
            match st.chunks t with | none => 0 | some cst => (M.elems cst).card := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨cst, hst_c⟩ := Option.isSome_iff_exists.mp ((hst.activeChunks_iff t).mp ht)
          rw [hst_c]
          exact Finset.Nonempty.card_pos (hst.chunk_valid t cst hst_c).2.1
  have hbuck_sp :
      (∑ j ∈ st.activeBuckets, match st.buckets j with | none => 0 | some d => d.space) ≤
        5 * st.allPos.elems.card := by
    have hterm : ∀ j ∈ st.activeBuckets,
        (match st.buckets j with | none => 0 | some d => d.space) =
          3 * (match st.buckets j with | none => 0 | some d => d.elems.card) + 2 := by
      intro j hj
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hj)
      rw [hd]
      exact (hst.bucket_valid j d hd).1.space_eq_card
    have hsumB : (∑ i ∈ st.activeBuckets,
          match st.buckets i with | none => 0 | some d => d.elems.card) = st.allPos.elems.card := by
      rw [← hst.sum_bucket_cards]
      refine Finset.sum_congr rfl fun j _ => by cases st.buckets j <;> rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsumB, Finset.sum_const, smul_eq_mul]
    omega
  have hchunk_sp :
      (∑ t ∈ st.activeChunks, match st.chunks t with | none => 0 | some cst => M.localSpace cst) ≤
        (M.spaceConst + M.spaceConst0) * st.allPos.elems.card := by
    have hterm : ∀ t ∈ st.activeChunks,
        (match st.chunks t with | none => 0 | some cst => M.localSpace cst) ≤
          M.spaceConst * (match st.chunks t with | none => 0 | some cst => (M.elems cst).card) +
            M.spaceConst0 := by
      intro t ht
      obtain ⟨cst, hst_c⟩ := Option.isSome_iff_exists.mp ((hst.activeChunks_iff t).mp ht)
      rw [hst_c]
      exact M.localSpace_le (hst.chunk_valid t cst hst_c).1
    have hsumC : (∑ i ∈ st.activeChunks,
          match st.chunks i with | none => 0 | some cst => (M.elems cst).card) =
        st.activeBuckets.card := by
      rw [← hst.sum_chunk_cards]
      refine Finset.sum_congr rfl fun t _ => by cases st.chunks t <;> rfl
    calc (∑ t ∈ st.activeChunks,
            match st.chunks t with | none => 0 | some cst => M.localSpace cst)
        ≤ ∑ t ∈ st.activeChunks,
            (M.spaceConst *
              (match st.chunks t with | none => 0 | some cst => (M.elems cst).card) +
              M.spaceConst0) := Finset.sum_le_sum hterm
      _ = M.spaceConst * st.activeBuckets.card + st.activeChunks.card * M.spaceConst0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumC,
              Finset.sum_const, smul_eq_mul]
      _ ≤ M.spaceConst * st.allPos.elems.card + M.spaceConst0 * st.allPos.elems.card := by
            have h1 : M.spaceConst * st.activeBuckets.card ≤ M.spaceConst * st.allPos.elems.card :=
              Nat.mul_le_mul_left _ hab_le
            have h2 : st.activeChunks.card * M.spaceConst0 ≤
                M.spaceConst0 * st.allPos.elems.card := by
              rw [mul_comm]; exact Nat.mul_le_mul_left _ (hac_le.trans hab_le)
            omega
      _ = (M.spaceConst + M.spaceConst0) * st.allPos.elems.card := by ring
  unfold localSpace
  have hmul : (M.spaceConst + M.spaceConst0 + 8) * (st.zeroArr.elems.card + st.allPos.elems.card) =
      (M.spaceConst + M.spaceConst0) * st.zeroArr.elems.card +
        (M.spaceConst + M.spaceConst0) * st.allPos.elems.card +
        8 * st.zeroArr.elems.card + 8 * st.allPos.elems.card := by ring
  rw [hcard_eq, hmul]
  omega

/-! ### Section 4: Empty State and $O(1)$ Primitive Positive Insert/Delete -/

/-- Allocate an empty `SizeReductionState` with scaling constant `c`. -/
def empty (c : ℝ) : SizeReductionState α M where
  paramC := c
  zeroArr := DynamicWeightArray.empty
  allPos := DynamicWeightArray.empty
  buckets := fun _ => none
  activeBuckets := ∅
  chunks := fun _ => none
  activeChunks := ∅

theorem valid_empty {maxCard : ℕ} (hb : 2 ≤ b) (hL : 0 < L)
    (hmax_le : maxCard ≤ 4 * b ^ L) (hmaxW : (maxCard : ℝ) * (b : ℝ) ^ L ≤ maxWeight)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (empty (α := α) (M := M) c).Valid maxCard ∧ (empty (α := α) (M := M) c).elems = ∅ ∧
      (empty (α := α) (M := M) c).paramC = c := by
  have hempE : (empty (α := α) (M := M) c).elems = ∅ := by
    unfold elems empty
    simp [DynamicWeightArray.elems_empty]
  refine ⟨?_, hempE, rfl⟩
  refine ⟨hb, hL, hmax_le, hmaxW, hc0, hc1, DynamicWeightArray.valid_empty,
    fun v hv => by
      simp only [empty, DynamicWeightArray.elems_empty] at hv
      exact absurd hv (Finset.notMem_empty v),
    DynamicWeightArray.valid_empty,
    fun v hv => by
      simp only [empty, DynamicWeightArray.elems_empty] at hv
      exact absurd hv (Finset.notMem_empty v),
    by simp [empty, DynamicWeightArray.elems_empty], by simp [hempE],
    fun _ => by simp [empty],
    fun v hv => by
      simp only [empty, DynamicWeightArray.elems_empty] at hv
      exact absurd hv (Finset.notMem_empty v),
    fun _ _ h => by simp [empty] at h,
    fun _ => by simp [empty],
    fun _ h => by simp [empty] at h,
    fun _ _ h => by simp [empty] at h⟩

/-- Insert a fresh strictly-positive-weight element `v` into `st` in `≤ M.updConst + 16` steps. -/
noncomputable def insertPos (hL : 0 < L) (st : SizeReductionState α M) (v : α) (w : ℝ) :
    SizeReductionState α M × ℕ :=
  let rPos := st.allPos.insert v w
  let j := bucketIndex b w
  let t := chunkIndex L j
  let k := localBucketIndex L hL j
  let (dNew, tBuck, isNewBuck) :=
    match st.buckets j with
    | none =>
      let rB := (DynamicWeightArray.empty (α := α)).insert v w
      (rB.1, rB.2, true)
    | some d =>
      let rB := d.insert v w
      (rB.1, rB.2, false)
  let wNorm := normWeight b L t dNew.totalWeight
  let (cNew, tChunk) :=
    match st.chunks t with
    | none =>
      let rC := M.insert M.empty k wNorm
      (rC.1, rC.2 + 1)
    | some cst =>
      if isNewBuck then
        let rC := M.insert cst k wNorm
        (rC.1, rC.2)
      else
        let rC := M.changeWeight cst k wNorm
        (rC.1, rC.2)
  ({ paramC := st.paramC
     zeroArr := st.zeroArr
     allPos := rPos.1
     buckets := Function.update st.buckets j (some dNew)
     activeBuckets := Insert.insert j st.activeBuckets
     chunks := Function.update st.chunks t (some cNew)
     activeChunks := Insert.insert t st.activeChunks }, rPos.2 + tBuck + tChunk + 2)

private theorem bucket_normWeight_bounds {maxCard : ℕ} {d : DynamicWeightArray α} (hd : d.Valid)
    (hb : 2 ≤ b) (hL : 0 < L) (hmaxW : (maxCard : ℝ) * (b : ℝ) ^ L ≤ maxWeight)
    {t : ℤ} (hne : d.elems.Nonempty) (hcard : d.elems.card ≤ maxCard)
    (hB : ∀ u ∈ d.elems, 0 < d.weights u ∧ chunkIndex L (bucketIndex b (d.weights u)) = t) :
    1 < normWeight b L t d.totalWeight ∧ normWeight b L t d.totalWeight ≤ maxWeight := by
  have htot : d.totalWeight = ∑ u ∈ d.elems, d.weights u := by
    rw [hd.totalWeight_eq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; exact (DynamicWeightArray.mem_elems_iff_mem_arr.trans List.mem_toFinset.symm).symm
  rw [htot]
  exact ⟨normWeight_gt_one hb hL hne hB, (normWeight_le hb hL hcard hB).trans hmaxW⟩

/-- Correctness and $O(1)$ step bound of `insertPos`. -/
theorem valid_insertPos {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    {v : α} (hv : v ∉ st.elems) {w : ℝ} (hw : 0 < w) (hcap : st.elems.card + 1 ≤ maxCard) :
    let r := st.insertPos hst.hL v w
    r.1.Valid maxCard ∧ r.1.elems = Insert.insert v st.elems ∧
      r.1.weight = Function.update st.weight v w ∧ r.1.paramC = st.paramC ∧
      r.2 ≤ M.updConst + 16 := by
  dsimp only [insertPos]
  have hvZ : v ∉ st.zeroArr.elems := fun h => hv (Finset.mem_union_left _ h)
  have hvP : v ∉ st.allPos.elems := fun h => hv (Finset.mem_union_right _ h)
  set j := bucketIndex b w
  set t := chunkIndex L j
  set k := localBucketIndex L hst.hL j
  have htk : t * (L : ℤ) + (k.val : ℤ) = j := chunkIndex_mul_add_local hst.hL j
  set rPos := st.allPos.insert v w
  have hrPos := st.allPos.valid_insert hst.pos_valid hvP hw.le
  have hdNew :
      let p := match st.buckets j with
        | none => let rB := (DynamicWeightArray.empty (α := α)).insert v w; (rB.1, rB.2, true)
        | some d => let rB := d.insert v w; (rB.1, rB.2, false)
      p.1.Valid ∧ p.1.elems.Nonempty ∧
        (∀ u, u ∈ p.1.elems ↔ u ∈ rPos.1.elems ∧ bucketIndex b (rPos.1.weights u) = j) ∧
        (∀ u ∈ p.1.elems, p.1.weights u = rPos.1.weights u) ∧
        p.2.1 = 6 ∧ (p.2.2 = true ↔ j ∉ st.activeBuckets) := by
    cases hbj : st.buckets j with
    | none =>
      dsimp only
      have hjnot : j ∉ st.activeBuckets := by rw [hst.activeBuckets_iff, hbj]; simp
      have hrB := DynamicWeightArray.valid_insert (DynamicWeightArray.valid_empty (α := α))
        (by rw [DynamicWeightArray.elems_empty]; exact Finset.notMem_empty v) hw.le
      refine ⟨hrB.1, ⟨v, by rw [hrB.2.1]; exact Finset.mem_insert_self v _⟩, ?_, ?_, hrB.2.2.2.2,
        by simp [hjnot]⟩
      · intro u
        rw [hrB.2.1, DynamicWeightArray.elems_empty, Finset.mem_insert, hrPos.2.1,
          Finset.mem_insert, hrPos.2.2.1]
        simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro rfl; simp [j]
        · rintro ⟨rfl | huP, hbu⟩
          · rfl
          · have hne : u ≠ v := fun h => hvP (h ▸ huP)
            rw [Function.update_of_ne hne] at hbu
            exact absurd (hbu ▸ hst.pos_in_bucket u huP) hjnot
      · intro u hu
        rw [hrB.2.1, DynamicWeightArray.elems_empty, Finset.mem_insert] at hu
        have huv : u = v := hu.resolve_right (Finset.notMem_empty u)
        subst huv
        rw [hrB.2.2.1, hrPos.2.2.1, Function.update_self, Function.update_self]
    | some d =>
      dsimp only
      have hjmem : j ∈ st.activeBuckets := (hst.activeBuckets_iff j).mpr (by rw [hbj]; rfl)
      have hbd := hst.bucket_valid j d hbj
      have hvD : v ∉ d.elems := fun h => hvP ((hbd.2.2.1 v).mp h).1
      have hrB := d.valid_insert hbd.1 hvD hw.le
      refine ⟨hrB.1, ⟨v, by rw [hrB.2.1]; exact Finset.mem_insert_self v _⟩, ?_, ?_, hrB.2.2.2.2,
        by simp [hjmem]⟩
      · intro u
        rw [hrB.2.1, Finset.mem_insert, hrPos.2.1, Finset.mem_insert, hrPos.2.2.1, hbd.2.2.1]
        by_cases huv : u = v
        · subst huv; simp [j]
        · rw [Function.update_of_ne huv]; simp [huv]
      · intro u hu
        rw [hrB.2.2.1, hrPos.2.2.1]
        by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv, Function.update_of_ne huv]
          rw [hrB.2.1, Finset.mem_insert] at hu
          exact hbd.2.2.2 u (hu.resolve_left huv)
  set p := match st.buckets j with
    | none => let rB := (DynamicWeightArray.empty (α := α)).insert v w; (rB.1, rB.2, true)
    | some d => let rB := d.insert v w; (rB.1, rB.2, false)
  set dNew := p.1
  set isNewBuck := p.2.2
  have hdNew_card : dNew.elems.card ≤ maxCard := by
    have hsub : dNew.elems ⊆ rPos.1.elems := fun u hu => (hdNew.2.2.1 u).mp hu |>.1
    have hpos_le : rPos.1.elems.card ≤ st.elems.card + 1 := by
      rw [hrPos.2.1, Finset.card_insert_of_notMem hvP, elems,
        Finset.card_union_of_disjoint hst.disj_zero_pos]
      omega
    exact (Finset.card_le_card hsub).trans (hpos_le.trans hcap)
  have hdNew_B : ∀ u ∈ dNew.elems, 0 < dNew.weights u ∧
      chunkIndex L (bucketIndex b (dNew.weights u)) = t := by
    intro u hu
    have h1 := (hdNew.2.2.1 u).mp hu
    rw [hdNew.2.2.2.1 u hu]
    refine ⟨?_, by rw [h1.2]⟩
    rw [hrPos.2.2.1]
    by_cases huv : u = v
    · subst huv; simpa using hw
    · rw [Function.update_of_ne huv]
      rw [hrPos.2.1, Finset.mem_insert] at h1
      exact hst.pos_weights u (h1.1.resolve_left huv)
  have hwNorm_bd := bucket_normWeight_bounds hdNew.1 hst.hb hst.hL hst.hmaxW
    hdNew.2.1 hdNew_card hdNew_B
  set wNorm := normWeight b L t dNew.totalWeight
  have hcNew :
      let q := match st.chunks t with
        | none => let rC := M.insert M.empty k wNorm; (rC.1, rC.2 + 1)
        | some cst =>
          if isNewBuck then let rC := M.insert cst k wNorm; (rC.1, rC.2)
          else let rC := M.changeWeight cst k wNorm; (rC.1, rC.2)
      M.Valid q.1 ∧ (M.elems q.1).Nonempty ∧
        (∀ k' : Fin L,
          k' ∈ M.elems q.1 ↔ t * (L : ℤ) + (k'.val : ℤ) ∈ Insert.insert j st.activeBuckets) ∧
        (∀ k' ∈ M.elems q.1, ∀ d', Function.update st.buckets j (some dNew)
          (t * (L : ℤ) + (k'.val : ℤ)) = some d' →
            M.weight q.1 k' = normWeight b L t d'.totalWeight) ∧
        q.2 ≤ M.updConst + 1 := by
    cases hct : st.chunks t with
    | none =>
      dsimp only
      have htnot : t ∉ st.activeChunks := by rw [hst.activeChunks_iff, hct]; simp
      have hrC := M.valid_insert M.valid_empty.1
        (by rw [M.valid_empty.2]; exact Finset.notMem_empty k) hwNorm_bd.1 hwNorm_bd.2
      refine ⟨hrC.1, ⟨k, by rw [hrC.2.1]; exact Finset.mem_insert_self k _⟩, ?_, ?_, by omega⟩
      · intro k'
        rw [hrC.2.1, M.valid_empty.2, Finset.mem_insert, Finset.mem_insert]
        simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro rfl; left; exact htk
        · rintro (heq | hmem)
          · have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
            exact Fin.ext (by exact_mod_cast this)
          · have htmem := hst.bucket_in_chunk _ hmem
            rw [(chunkIndex_of_mul_add hst.hL t k').1] at htmem
            exact absurd htmem htnot
      · intro k' hk' d' hd'
        rw [hrC.2.1, M.valid_empty.2, Finset.mem_insert] at hk'
        have hkk : k' = k := hk'.resolve_right (Finset.notMem_empty k')
        subst hkk
        rw [htk, Function.update_self] at hd'
        injection hd' with hEq; subst hEq
        rw [hrC.2.2.1, Function.update_self]
    | some cst =>
      dsimp only
      have hcv := hst.chunk_valid t cst hct
      by_cases hnew : isNewBuck = true
      · rw [ite_eq_left hnew]
        have hjnot : j ∉ st.activeBuckets := hdNew.2.2.2.2.2.mp hnew
        have hknotin : k ∉ M.elems cst := by rw [hcv.2.2.1, htk]; exact hjnot
        have hrC := M.valid_insert hcv.1 hknotin hwNorm_bd.1 hwNorm_bd.2
        refine ⟨hrC.1, ⟨k, by rw [hrC.2.1]; exact Finset.mem_insert_self k _⟩, ?_, ?_, by omega⟩
        · intro k'
          rw [hrC.2.1, Finset.mem_insert, hcv.2.2.1, Finset.mem_insert]
          constructor
          · rintro (rfl | h)
            · exact Or.inl htk
            · exact Or.inr h
          · rintro (heq | h)
            · left; have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
              exact Fin.ext (by exact_mod_cast this)
            · exact Or.inr h
        · intro k' hk' d' hd'
          rw [hrC.2.2.1]
          by_cases hkk : k' = k
          · subst hkk
            rw [htk, Function.update_self] at hd'
            injection hd' with hEq; subst hEq
            rw [Function.update_self]
          · have hne : t * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; apply hkk; have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
              exact Fin.ext (by exact_mod_cast this)
            rw [Function.update_of_ne hne] at hd'
            rw [Function.update_of_ne hkk]
            rw [hrC.2.1, Finset.mem_insert] at hk'
            exact hcv.2.2.2 k' (hk'.resolve_left hkk) d' hd'
      · rw [ite_eq_right hnew]
        have hjmem : j ∈ st.activeBuckets := by
          by_contra hnot; exact hnew (hdNew.2.2.2.2.2.mpr hnot)
        have hkin : k ∈ M.elems cst := (hcv.2.2.1 k).mpr (htk ▸ hjmem)
        have hrC := M.valid_changeWeight hcv.1 hkin hwNorm_bd.1 hwNorm_bd.2
        refine ⟨hrC.1, ⟨k, by rw [hrC.2.1]; exact hkin⟩, ?_, ?_, by omega⟩
        · intro k'
          rw [hrC.2.1, hcv.2.2.1, Finset.mem_insert]
          constructor
          · exact Or.inr
          · rintro (heq | h)
            · rw [heq]; exact hjmem
            · exact h
        · intro k' hk' d' hd'
          rw [hrC.2.2.1]
          by_cases hkk : k' = k
          · subst hkk
            rw [htk, Function.update_self] at hd'
            injection hd' with hEq; subst hEq
            rw [Function.update_self]
          · have hne : t * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; apply hkk; have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
              exact Fin.ext (by exact_mod_cast this)
            rw [Function.update_of_ne hne] at hd'
            rw [Function.update_of_ne hkk]
            exact hcv.2.2.2 k' (hrC.2.1 ▸ hk') d' hd'
  set q := match st.chunks t with
    | none => let rC := M.insert M.empty k wNorm; (rC.1, rC.2 + 1)
    | some cst =>
      if isNewBuck then let rC := M.insert cst k wNorm; (rC.1, rC.2)
      else let rC := M.changeWeight cst k wNorm; (rC.1, rC.2)
  have helems : (st.zeroArr.elems ∪ rPos.1.elems) = Insert.insert v st.elems := by
    rw [hrPos.2.1, elems, Finset.union_insert]
  have hweight : (fun u => if u ∈ rPos.1.elems then rPos.1.weights u else 0) =
      Function.update st.weight v w := by
    funext u
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self, ite_eq_left (by rw [hrPos.2.1]; exact Finset.mem_insert_self u _),
        hrPos.2.2.1, Function.update_self]
    · rw [Function.update_of_ne huv]
      have he : rPos.1.elems = Insert.insert v st.allPos.elems := hrPos.2.1
      have hw' : rPos.1.weights = Function.update st.allPos.weights v w := hrPos.2.2.1
      simp only [he, Finset.mem_insert, hw', Function.update_of_ne huv]
      unfold weight
      by_cases hu : u ∈ st.allPos.elems <;> simp [huv, hu]
  refine ⟨?_, helems, hweight, rfl, by
    have h1 : rPos.2 = 6 := hrPos.2.2.2.2
    have h2 : p.2.1 = 6 := hdNew.2.2.2.2.1
    have h3 : q.2 ≤ M.updConst + 1 := hcNew.2.2.2.2
    change rPos.2 + p.2.1 + q.2 + 2 ≤ M.updConst + 16
    omega⟩
  refine ⟨hst.hb, hst.hL, hst.hmax_le, hst.hmaxW, hst.hc0, hst.hc1,
    hst.zero_valid, hst.zero_weights, hrPos.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    dsimp only at hu ⊢
    rw [hrPos.2.1, Finset.mem_insert] at hu
    rw [hrPos.2.2.1]
    rcases hu with rfl | huP
    · simpa using hw
    · have hne : u ≠ v := fun h => hvP (h ▸ huP)
      rw [Function.update_of_ne hne]
      exact hst.pos_weights u huP
  · dsimp only
    rw [hrPos.2.1, Finset.disjoint_insert_right]
    exact ⟨hvZ, hst.disj_zero_pos⟩
  · rw [elems]; dsimp only; rw [helems, Finset.card_insert_of_notMem hv]; exact hcap
  · intro j'
    dsimp only
    by_cases hjj : j' = j
    · subst hjj; simp
    · simp [hjj, hst.activeBuckets_iff]
  · intro u hu
    dsimp only at hu ⊢
    rw [hrPos.2.1, Finset.mem_insert] at hu
    rw [hrPos.2.2.1, Finset.mem_insert]
    rcases hu with rfl | huP
    · left; rw [Function.update_self]
    · right
      have hne : u ≠ v := fun h => hvP (h ▸ huP)
      rw [Function.update_of_ne hne]
      exact hst.pos_in_bucket u huP
  · intro j' d' hd'
    dsimp only at hd' ⊢
    by_cases hjj : j' = j
    · subst hjj
      rw [Function.update_self] at hd'
      injection hd' with hEq; subst hEq
      exact ⟨hdNew.1, hdNew.2.1, hdNew.2.2.1, hdNew.2.2.2.1⟩
    · rw [Function.update_of_ne hjj] at hd'
      have hbd := hst.bucket_valid j' d' hd'
      refine ⟨hbd.1, hbd.2.1, ?_, ?_⟩
      · intro u
        rw [hbd.2.2.1, hrPos.2.1, Finset.mem_insert, hrPos.2.2.1]
        by_cases huv : u = v
        · subst huv
          simp only [hvP, false_and, true_or, Function.update_self, true_and, false_iff]
          exact fun h => hjj h.symm
        · rw [Function.update_of_ne huv]; simp [huv]
      · intro u hu
        have huP := ((hbd.2.2.1 u).mp hu).1
        have huv : u ≠ v := fun h => hvP (h ▸ huP)
        rw [hrPos.2.2.1, Function.update_of_ne huv]
        exact hbd.2.2.2 u hu
  · intro t'
    dsimp only
    by_cases htt : t' = t
    · subst htt; simp
    · simp [htt, hst.activeChunks_iff]
  · intro j' hj'
    dsimp only at hj' ⊢
    rw [Finset.mem_insert] at hj'
    rw [Finset.mem_insert]
    rcases hj' with rfl | hjold
    · exact Or.inl rfl
    · exact Or.inr (hst.bucket_in_chunk j' hjold)
  · intro t' c' hc'
    dsimp only at hc' ⊢
    by_cases htt : t' = t
    · subst htt
      rw [Function.update_self] at hc'
      injection hc' with hEq; subst hEq
      exact ⟨hcNew.1, hcNew.2.1, hcNew.2.2.1, hcNew.2.2.2.1⟩
    · rw [Function.update_of_ne htt] at hc'
      have hcv := hst.chunk_valid t' c' hc'
      refine ⟨hcv.1, hcv.2.1, ?_, ?_⟩
      · intro k'
        have hne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
          intro h
          have := (chunkIndex_of_mul_add hst.hL t' k').1
          rw [h] at this
          exact htt this.symm
        rw [hcv.2.2.1, Finset.mem_insert]
        exact ⟨Or.inr, fun h => h.resolve_left hne⟩
      · intro k' hk' d' hd'
        have hne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
          intro h
          have := (chunkIndex_of_mul_add hst.hL t' k').1
          rw [h] at this
          exact htt this.symm
        rw [Function.update_of_ne hne] at hd'
        exact hcv.2.2.2 k' hk' d' hd'

/-- Delete an existing strictly-positive-weight element `v` from `st` in `≤ M.updConst + 20` steps.
-/
noncomputable def deletePos (hL : 0 < L) (st : SizeReductionState α M) (v : α) :
    SizeReductionState α M × ℕ :=
  let w := st.allPos.weights v
  let j := bucketIndex b w
  let t := chunkIndex L j
  let k := localBucketIndex L hL j
  let rPos := st.allPos.delete v
  match st.buckets j with
  | none => (st, 1)
  | some d =>
    let rB := d.delete v
    if rB.1.arr.length = 0 then
      let buckets' := Function.update st.buckets j none
      let activeB' := st.activeBuckets.erase j
      match st.chunks t with
      | none =>
        ({ paramC := st.paramC, zeroArr := st.zeroArr, allPos := rPos.1,
           buckets := buckets', activeBuckets := activeB',
           chunks := st.chunks, activeChunks := st.activeChunks }, rPos.2 + rB.2 + 2)
      | some cst =>
        let rC := M.delete cst k
        if (M.elems rC.1).card = 0 then
          ({ paramC := st.paramC, zeroArr := st.zeroArr, allPos := rPos.1,
             buckets := buckets', activeBuckets := activeB',
             chunks := Function.update st.chunks t none,
             activeChunks := st.activeChunks.erase t }, rPos.2 + rB.2 + rC.2 + 4)
        else
          ({ paramC := st.paramC, zeroArr := st.zeroArr, allPos := rPos.1,
             buckets := buckets', activeBuckets := activeB',
             chunks := Function.update st.chunks t (some rC.1),
             activeChunks := st.activeChunks }, rPos.2 + rB.2 + rC.2 + 4)
    else
      let wNorm := normWeight b L t rB.1.totalWeight
      let buckets' := Function.update st.buckets j (some rB.1)
      match st.chunks t with
      | none =>
        ({ paramC := st.paramC, zeroArr := st.zeroArr, allPos := rPos.1,
           buckets := buckets', activeBuckets := st.activeBuckets,
           chunks := st.chunks, activeChunks := st.activeChunks }, rPos.2 + rB.2 + 2)
      | some cst =>
        let rC := M.changeWeight cst k wNorm
        ({ paramC := st.paramC, zeroArr := st.zeroArr, allPos := rPos.1,
           buckets := buckets', activeBuckets := st.activeBuckets,
           chunks := Function.update st.chunks t (some rC.1),
           activeChunks := st.activeChunks }, rPos.2 + rB.2 + rC.2 + 4)

/-- Correctness and $O(1)$ step bound of `deletePos`. -/
theorem valid_deletePos {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    {v : α} (hvP : v ∈ st.allPos.elems) :
    let r := st.deletePos hst.hL v
    r.1.Valid maxCard ∧ r.1.elems = st.elems.erase v ∧
      (∀ u ∈ st.elems.erase v, r.1.weight u = st.weight u) ∧ r.1.paramC = st.paramC ∧
      r.2 ≤ M.updConst + 20 := by
  dsimp only [deletePos]
  set w := st.allPos.weights v
  set j := bucketIndex b w
  set t := chunkIndex L j
  set k := localBucketIndex L hst.hL j
  have htk : t * (L : ℤ) + (k.val : ℤ) = j := chunkIndex_mul_add_local hst.hL j
  have hjmem : j ∈ st.activeBuckets := hst.pos_in_bucket v hvP
  obtain ⟨d, hbj⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hjmem)
  have hbd := hst.bucket_valid j d hbj
  have hvD : v ∈ d.elems := (hbd.2.2.1 v).mpr ⟨hvP, rfl⟩
  have htmem : t ∈ st.activeChunks := hst.bucket_in_chunk j hjmem
  obtain ⟨cst, hct⟩ := Option.isSome_iff_exists.mp ((hst.activeChunks_iff t).mp htmem)
  have hcv := hst.chunk_valid t cst hct
  have hkin : k ∈ M.elems cst := (hcv.2.2.1 k).mpr (htk ▸ hjmem)
  set rPos := st.allPos.delete v
  have hrPos := st.allPos.valid_delete hst.pos_valid hvP
  rw [hbj]
  dsimp only
  set rB := d.delete v
  have hrB := d.valid_delete hbd.1 hvD
  have hvZ : v ∉ st.zeroArr.elems := Finset.disjoint_right.mp hst.disj_zero_pos hvP
  have helems : st.zeroArr.elems ∪ rPos.1.elems = st.elems.erase v := by
    rw [hrPos.2.1, elems, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvZ]
  have hweight : ∀ u ∈ st.elems.erase v,
      (if u ∈ rPos.1.elems then rPos.1.weights u else 0) = st.weight u := by
    intro u hu
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    have he : rPos.1.elems = st.allPos.elems.erase v := hrPos.2.1
    have hw' : rPos.1.weights = st.allPos.weights := hrPos.2.2.1
    simp only [he, Finset.mem_erase, hw']
    unfold weight
    by_cases huP : u ∈ st.allPos.elems <;> simp [huv, huP]
  have hcard' : (st.zeroArr.elems ∪ rPos.1.elems).card ≤ maxCard := by
    rw [helems]; exact Finset.card_erase_le.trans hst.card_le
  have hposW' : ∀ u ∈ rPos.1.elems, 0 < rPos.1.weights u := by
    intro u hu
    rw [hrPos.2.2.1]
    exact hst.pos_weights u (Finset.mem_of_mem_erase (hrPos.2.1 ▸ hu))
  have hdisj' : Disjoint st.zeroArr.elems rPos.1.elems := by
    rw [hrPos.2.1]
    exact Disjoint.mono_right (Finset.erase_subset v _) hst.disj_zero_pos
  have hrB_elems : ∀ u,
      u ∈ rB.1.elems ↔ u ∈ rPos.1.elems ∧ bucketIndex b (rPos.1.weights u) = j := by
    intro u
    rw [hrB.2.1, Finset.mem_erase, hbd.2.2.1, hrPos.2.1, Finset.mem_erase, hrPos.2.2.1]
    tauto
  have hrB_weights : ∀ u ∈ rB.1.elems, rB.1.weights u = rPos.1.weights u := by
    intro u hu
    rw [hrB.2.2.1, hrPos.2.2.1]
    exact hbd.2.2.2 u (Finset.mem_of_mem_erase (hrB.2.1 ▸ hu))
  by_cases hempB : rB.1.arr.length = 0
  · rw [ite_eq_left hempB, hct]
    dsimp only
    have hrB_empty : rB.1.elems = ∅ := by
      have h0 : rB.1.elems.card = 0 := by rw [← hrB.1.length_eq_card, hempB]
      exact Finset.card_eq_zero.mp h0
    set rC := M.delete cst k
    have hrC := M.valid_delete hcv.1 hkin
    have hpos_in_B : ∀ u ∈ rPos.1.elems,
        bucketIndex b (rPos.1.weights u) ∈ st.activeBuckets.erase j := by
      intro u hu
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hbj'
        have huB : u ∈ rB.1.elems := (hrB_elems u).mpr ⟨hu, hbj'⟩
        rw [hrB_empty] at huB
        exact Finset.notMem_empty u huB
      · rw [hrPos.2.2.1]
        exact hst.pos_in_bucket u (Finset.mem_of_mem_erase (hrPos.2.1 ▸ hu))
    have hactB_iff : ∀ j', j' ∈ st.activeBuckets.erase j ↔
        (Function.update st.buckets j none j').isSome := by
      intro j'
      by_cases hjj : j' = j
      · subst hjj; simp
      · simp [hjj, hst.activeBuckets_iff]
    have hbuck_v : ∀ j' d', Function.update st.buckets j none j' = some d' →
        d'.Valid ∧ d'.elems.Nonempty ∧
          (∀ u, u ∈ d'.elems ↔ u ∈ rPos.1.elems ∧ bucketIndex b (rPos.1.weights u) = j') ∧
          (∀ u ∈ d'.elems, d'.weights u = rPos.1.weights u) := by
      intro j' d' hd'
      by_cases hjj : j' = j
      · subst hjj; rw [Function.update_self] at hd'; cases hd'
      · rw [Function.update_of_ne hjj] at hd'
        have hbd' := hst.bucket_valid j' d' hd'
        refine ⟨hbd'.1, hbd'.2.1, ?_, ?_⟩
        · intro u
          rw [hbd'.2.2.1, hrPos.2.1, Finset.mem_erase, hrPos.2.2.1]
          constructor
          · rintro ⟨huP, hbu⟩
            refine ⟨⟨fun huv => hjj (by subst huv; exact hbu.symm), huP⟩, hbu⟩
          · rintro ⟨⟨_, huP⟩, hbu⟩; exact ⟨huP, hbu⟩
        · intro u hu
          rw [hrPos.2.2.1]; exact hbd'.2.2.2 u hu
    by_cases hempC : (M.elems rC.1).card = 0
    · rw [ite_eq_left hempC]
      have hrC_empty : M.elems rC.1 = ∅ := Finset.card_eq_zero.mp hempC
      refine ⟨?_, helems, hweight, rfl, by
        have h1 : rPos.2 = 8 := hrPos.2.2.2.2
        have h2 : rB.2 = 8 := hrB.2.2.2.2
        have h3 : rC.2 ≤ M.updConst := hrC.2.2.2
        omega⟩
      refine ⟨hst.hb, hst.hL, hst.hmax_le, hst.hmaxW, hst.hc0, hst.hc1,
        hst.zero_valid, hst.zero_weights, hrPos.1, hposW', hdisj', hcard',
        hactB_iff, hpos_in_B, hbuck_v, ?_, ?_, ?_⟩
      · intro t'
        dsimp only
        by_cases htt : t' = t
        · subst htt; simp
        · simp [htt, hst.activeChunks_iff]
      · intro j' hj'
        dsimp only at hj' ⊢
        rw [Finset.mem_erase] at hj' ⊢
        refine ⟨?_, hst.bucket_in_chunk j' hj'.2⟩
        intro hct'
        set k' := localBucketIndex L hst.hL j'
        have hk'in : k' ∈ M.elems cst := by
          rw [hcv.2.2.1, ← hct', chunkIndex_mul_add_local hst.hL j']; exact hj'.2
        have hk'ne : k' ≠ k := by
          intro hEq
          have : j' = j := by
            rw [← chunkIndex_mul_add_local hst.hL j', hct']
            change t * (L : ℤ) + (k'.val : ℤ) = j
            rw [hEq, htk]
          exact hj'.1 this
        have : k' ∈ M.elems rC.1 := by rw [hrC.2.1, Finset.mem_erase]; exact ⟨hk'ne, hk'in⟩
        rw [hrC_empty] at this
        exact Finset.notMem_empty k' this
      · intro t' c' hc'
        dsimp only at hc' ⊢
        by_cases htt : t' = t
        · subst htt; rw [Function.update_self] at hc'; cases hc'
        · rw [Function.update_of_ne htt] at hc'
          have hcv' := hst.chunk_valid t' c' hc'
          refine ⟨hcv'.1, hcv'.2.1, ?_, ?_⟩
          · intro k'
            have hne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; have := (chunkIndex_of_mul_add hst.hL t' k').1
              rw [h] at this; exact htt this.symm
            rw [hcv'.2.2.1, Finset.mem_erase]; simp [hne]
          · intro k' hk' d' hd'
            have hne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; have := (chunkIndex_of_mul_add hst.hL t' k').1
              rw [h] at this; exact htt this.symm
            rw [Function.update_of_ne hne] at hd'
            exact hcv'.2.2.2 k' hk' d' hd'
    · rw [ite_eq_right hempC]
      have hrC_ne : (M.elems rC.1).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hempC)
      refine ⟨?_, helems, hweight, rfl, by
        have h1 : rPos.2 = 8 := hrPos.2.2.2.2
        have h2 : rB.2 = 8 := hrB.2.2.2.2
        have h3 : rC.2 ≤ M.updConst := hrC.2.2.2
        omega⟩
      refine ⟨hst.hb, hst.hL, hst.hmax_le, hst.hmaxW, hst.hc0, hst.hc1,
        hst.zero_valid, hst.zero_weights, hrPos.1, hposW', hdisj', hcard',
        hactB_iff, hpos_in_B, hbuck_v, ?_, ?_, ?_⟩
      · intro t'
        dsimp only
        by_cases htt : t' = t
        · subst htt; simp [htmem]
        · simp [htt, hst.activeChunks_iff]
      · intro j' hj'; exact hst.bucket_in_chunk j' (Finset.mem_of_mem_erase hj')
      · intro t' c' hc'
        dsimp only at hc' ⊢
        by_cases htt : t' = t
        · subst htt
          rw [Function.update_self] at hc'
          injection hc' with hEq; subst hEq
          refine ⟨hrC.1, hrC_ne, ?_, ?_⟩
          · intro k'
            rw [hrC.2.1, Finset.mem_erase, hcv.2.2.1, Finset.mem_erase]
            constructor
            · rintro ⟨hkne, hmem⟩
              refine ⟨?_, hmem⟩
              intro h; apply hkne; have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
              exact Fin.ext (by exact_mod_cast this)
            · rintro ⟨hjne, hmem⟩
              exact ⟨fun h => hjne (by rw [h, htk]), hmem⟩
          · intro k' hk' d' hd'
            have hkne : k' ≠ k := Finset.ne_of_mem_erase (hrC.2.1 ▸ hk')
            have hjne : t * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; apply hkne; have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
              exact Fin.ext (by exact_mod_cast this)
            rw [Function.update_of_ne hjne] at hd'
            rw [hrC.2.2.1]
            exact hcv.2.2.2 k' (Finset.mem_of_mem_erase (hrC.2.1 ▸ hk')) d' hd'
        · rw [Function.update_of_ne htt] at hc'
          have hcv' := hst.chunk_valid t' c' hc'
          refine ⟨hcv'.1, hcv'.2.1, ?_, ?_⟩
          · intro k'
            have hne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; have := (chunkIndex_of_mul_add hst.hL t' k').1
              rw [h] at this; exact htt this.symm
            rw [hcv'.2.2.1, Finset.mem_erase]; simp [hne]
          · intro k' hk' d' hd'
            have hne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
              intro h; have := (chunkIndex_of_mul_add hst.hL t' k').1
              rw [h] at this; exact htt this.symm
            rw [Function.update_of_ne hne] at hd'
            exact hcv'.2.2.2 k' hk' d' hd'
  · rw [ite_eq_right hempB, hct]
    dsimp only
    have hrB_ne : rB.1.elems.Nonempty :=
      Finset.card_pos.mp (by rw [← hrB.1.length_eq_card]; exact Nat.pos_of_ne_zero hempB)
    have hrB_card : rB.1.elems.card ≤ maxCard := by
      have hsub : rB.1.elems ⊆ st.zeroArr.elems ∪ rPos.1.elems :=
        fun u hu => Finset.mem_union_right _ ((hrB_elems u).mp hu).1
      exact (Finset.card_le_card hsub).trans hcard'
    have hrB_B : ∀ u ∈ rB.1.elems, 0 < rB.1.weights u ∧
        chunkIndex L (bucketIndex b (rB.1.weights u)) = t := by
      intro u hu
      have h1 := (hrB_elems u).mp hu
      rw [hrB_weights u hu]
      exact ⟨hposW' u h1.1, by rw [h1.2]⟩
    have hwNorm_bd := bucket_normWeight_bounds hrB.1 hst.hb hst.hL hst.hmaxW
      hrB_ne hrB_card hrB_B
    set rC := M.changeWeight cst k (normWeight b L t rB.1.totalWeight)
    have hrC := M.valid_changeWeight hcv.1 hkin hwNorm_bd.1 hwNorm_bd.2
    refine ⟨?_, helems, hweight, rfl, by
      have h1 : rPos.2 = 8 := hrPos.2.2.2.2
      have h2 : rB.2 = 8 := hrB.2.2.2.2
      have h3 : rC.2 ≤ M.updConst := hrC.2.2.2
      omega⟩
    refine ⟨hst.hb, hst.hL, hst.hmax_le, hst.hmaxW, hst.hc0, hst.hc1,
      hst.zero_valid, hst.zero_weights, hrPos.1, hposW', hdisj', hcard', ?_, ?_, ?_, ?_,
      hst.bucket_in_chunk, ?_⟩
    · intro j'
      dsimp only
      by_cases hjj : j' = j
      · subst hjj; simp [hjmem]
      · simp [hjj, hst.activeBuckets_iff]
    · intro u hu
      dsimp only at hu ⊢
      rw [hrPos.2.2.1]; exact hst.pos_in_bucket u (Finset.mem_of_mem_erase (hrPos.2.1 ▸ hu))
    · intro j' d' hd'
      dsimp only at hd' ⊢
      by_cases hjj : j' = j
      · subst hjj
        rw [Function.update_self] at hd'
        injection hd' with hEq; subst hEq
        exact ⟨hrB.1, hrB_ne, hrB_elems, hrB_weights⟩
      · rw [Function.update_of_ne hjj] at hd'
        have hbd' := hst.bucket_valid j' d' hd'
        refine ⟨hbd'.1, hbd'.2.1, ?_, ?_⟩
        · intro u
          rw [hbd'.2.2.1, hrPos.2.1, Finset.mem_erase, hrPos.2.2.1]
          constructor
          · rintro ⟨huP, hbu⟩
            exact ⟨⟨fun huv => hjj (by subst huv; exact hbu.symm), huP⟩, hbu⟩
          · rintro ⟨⟨_, huP⟩, hbu⟩; exact ⟨huP, hbu⟩
        · intro u hu; rw [hrPos.2.2.1]; exact hbd'.2.2.2 u hu
    · intro t'
      dsimp only
      by_cases htt : t' = t
      · subst htt; simp [htmem]
      · simp [htt, hst.activeChunks_iff]
    · intro t' c' hc'
      dsimp only at hc' ⊢
      by_cases htt : t' = t
      · subst htt
        rw [Function.update_self] at hc'
        injection hc' with hEq; subst hEq
        refine ⟨hrC.1, by rw [hrC.2.1]; exact hcv.2.1,
          fun k' => by rw [hrC.2.1]; exact hcv.2.2.1 k', ?_⟩
        intro k' hk' d' hd'
        rw [hrC.2.2.1]
        by_cases hkk : k' = k
        · subst hkk
          rw [htk, Function.update_self] at hd'
          injection hd' with hEq; subst hEq
          rw [Function.update_self]
        · have hjne : t * (L : ℤ) + (k'.val : ℤ) ≠ j := by
            intro h; apply hkk; have : (k'.val : ℤ) = (k.val : ℤ) := by linarith
            exact Fin.ext (by exact_mod_cast this)
          rw [Function.update_of_ne hjne] at hd'
          rw [Function.update_of_ne hkk]
          exact hcv.2.2.2 k' (hrC.2.1 ▸ hk') d' hd'
      · rw [Function.update_of_ne htt] at hc'
        have hcv' := hst.chunk_valid t' c' hc'
        refine ⟨hcv'.1, hcv'.2.1, hcv'.2.2.1, ?_⟩
        intro k' hk' d' hd'
        have hjne : t' * (L : ℤ) + (k'.val : ℤ) ≠ j := by
          intro h; have := (chunkIndex_of_mul_add hst.hL t' k').1
          rw [h] at this; exact htt this.symm
        rw [Function.update_of_ne hjne] at hd'
        exact hcv'.2.2.2 k' hk' d' hd'

/-! ### Section 5: General $O(1)$ `insert`, `delete`, and `changeWeight` -/

/-- Insert a fresh element `v ∉ st.elems` with weight `wNew ≥ 0` in `≤ M.updConst + 18` steps. -/
noncomputable def insert (hL : 0 < L) (st : SizeReductionState α M) (v : α) (wNew : ℝ) :
    SizeReductionState α M × ℕ :=
  if 0 < wNew then
    let r := st.insertPos hL v wNew
    (r.1, r.2 + 2)
  else
    let rZ := st.zeroArr.insert v 0
    ({ st with zeroArr := rZ.1 }, rZ.2 + 2)

/-- Delete an existing element `v ∈ st.elems` in `≤ M.updConst + 22` steps. -/
noncomputable def delete (hL : 0 < L) (st : SizeReductionState α M) (v : α) :
    SizeReductionState α M × ℕ :=
  if v ∈ st.allPos.elems then
    let r := st.deletePos hL v
    (r.1, r.2 + 2)
  else
    let rZ := st.zeroArr.delete v
    ({ st with zeroArr := rZ.1 }, rZ.2 + 2)

/-- Update the weight of an existing element `v ∈ st.elems` to `wNew ≥ 0` by deleting and
re-inserting in `≤ 2 * M.updConst + 40` worst-case steps. -/
noncomputable def changeWeight (hL : 0 < L) (st : SizeReductionState α M) (v : α) (wNew : ℝ) :
    SizeReductionState α M × ℕ :=
  let rDel := st.delete hL v
  let rIns := rDel.1.insert hL v wNew
  (rIns.1, rDel.2 + rIns.2)

theorem valid_insert {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    {v : α} (hv : v ∉ st.elems) {wNew : ℝ} (hwNew : 0 ≤ wNew)
    (hcap : st.elems.card + 1 ≤ maxCard) :
    let r := st.insert hst.hL v wNew
    r.1.Valid maxCard ∧ r.1.elems = Insert.insert v st.elems ∧
      r.1.weight = Function.update st.weight v wNew ∧ r.1.paramC = st.paramC ∧
      r.2 ≤ M.updConst + 18 := by
  dsimp only [insert]
  by_cases hpos : 0 < wNew
  · rw [ite_eq_left hpos]
    have h := st.valid_insertPos hst hv hpos hcap
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩
  · rw [ite_eq_right hpos]
    have hw0 : wNew = 0 := le_antisymm (le_of_not_gt hpos) hwNew
    have hvZ : v ∉ st.zeroArr.elems := fun h => hv (Finset.mem_union_left _ h)
    have hvP : v ∉ st.allPos.elems := fun h => hv (Finset.mem_union_right _ h)
    have hrZ := st.zeroArr.valid_insert hst.zero_valid hvZ le_rfl
    have helems : (st.zeroArr.insert v 0).1.elems ∪ st.allPos.elems = Insert.insert v st.elems := by
      rw [hrZ.2.1, elems, Finset.insert_union]
    have hweight : (fun u => if u ∈ st.allPos.elems then st.allPos.weights u else 0) =
        Function.update st.weight v wNew := by
      funext u
      by_cases huv : u = v
      · subst huv; rw [Function.update_self, hw0, ite_eq_right hvP]
      · rw [Function.update_of_ne huv]; rfl
    refine ⟨?_, helems, hweight, rfl, by have := hrZ.2.2.2.2; omega⟩
    refine ⟨hst.hb, hst.hL, hst.hmax_le, hst.hmaxW, hst.hc0, hst.hc1,
      hrZ.1, ?_, hst.pos_valid, hst.pos_weights, ?_, ?_,
      hst.activeBuckets_iff, hst.pos_in_bucket, hst.bucket_valid,
      hst.activeChunks_iff, hst.bucket_in_chunk, hst.chunk_valid⟩
    · intro u hu
      rw [hrZ.2.2.1]
      by_cases huv : u = v
      · subst huv; simp
      · rw [Function.update_of_ne huv]
        exact hst.zero_weights u ((Finset.mem_insert.mp (hrZ.2.1 ▸ hu)).resolve_left huv)
    · rw [hrZ.2.1, Finset.disjoint_insert_left]; exact ⟨hvP, hst.disj_zero_pos⟩
    · rw [elems, helems, Finset.card_insert_of_notMem hv]; exact hcap

theorem valid_delete {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    {v : α} (hv : v ∈ st.elems) :
    let r := st.delete hst.hL v
    r.1.Valid maxCard ∧ r.1.elems = st.elems.erase v ∧
      (∀ u ∈ st.elems.erase v, r.1.weight u = st.weight u) ∧ r.1.paramC = st.paramC ∧
      r.2 ≤ M.updConst + 22 := by
  dsimp only [delete]
  by_cases hvP : v ∈ st.allPos.elems
  · rw [ite_eq_left hvP]
    have h := st.valid_deletePos hst hvP
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩
  · rw [ite_eq_right hvP]
    have hvZ : v ∈ st.zeroArr.elems := (Finset.mem_union.mp hv).resolve_right hvP
    have hrZ := st.zeroArr.valid_delete hst.zero_valid hvZ
    have helems : (st.zeroArr.delete v).1.elems ∪ st.allPos.elems = st.elems.erase v := by
      rw [hrZ.2.1, elems, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvP]
    refine ⟨?_, helems, fun _ _ => rfl, rfl, by have := hrZ.2.2.2.2; omega⟩
    refine ⟨hst.hb, hst.hL, hst.hmax_le, hst.hmaxW, hst.hc0, hst.hc1,
      hrZ.1, ?_, hst.pos_valid, hst.pos_weights, ?_, ?_,
      hst.activeBuckets_iff, hst.pos_in_bucket, hst.bucket_valid,
      hst.activeChunks_iff, hst.bucket_in_chunk, hst.chunk_valid⟩
    · intro u hu
      rw [hrZ.2.2.1]
      exact hst.zero_weights u (Finset.mem_of_mem_erase (hrZ.2.1 ▸ hu))
    · rw [hrZ.2.1]; exact Disjoint.mono_left (Finset.erase_subset v _) hst.disj_zero_pos
    · rw [elems, helems]; exact Finset.card_erase_le.trans hst.card_le

theorem valid_changeWeight {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    {v : α} (hv : v ∈ st.elems) {wNew : ℝ} (hwNew : 0 ≤ wNew) :
    let r := st.changeWeight hst.hL v wNew
    r.1.Valid maxCard ∧ r.1.elems = st.elems ∧
      (∀ u ∈ st.elems, r.1.weight u = Function.update st.weight v wNew u) ∧
      r.1.paramC = st.paramC ∧ r.2 ≤ 2 * M.updConst + 40 := by
  dsimp only [changeWeight]
  have hdel := st.valid_delete hst hv
  set rDel := st.delete hst.hL v
  have hvNot : v ∉ rDel.1.elems := by rw [hdel.2.1]; exact Finset.notMem_erase v _
  have hcap : rDel.1.elems.card + 1 ≤ maxCard := by
    rw [hdel.2.1, Finset.card_erase_of_mem hv]
    have hpos : 0 < st.elems.card := Finset.card_pos.mpr ⟨v, hv⟩
    have := hst.card_le
    omega
  have hins := rDel.1.valid_insert hdel.1 hvNot hwNew hcap
  refine ⟨hins.1, ?_, ?_, hins.2.2.2.1.trans hdel.2.2.2.1,
    by have := hdel.2.2.2.2; have := hins.2.2.2.2; omega⟩
  · rw [hins.2.1, hdel.2.1, Finset.insert_erase hv]
  · intro u hu
    rw [hins.2.2.1]
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv, Function.update_of_ne huv]
      exact hdel.2.2.1 u (Finset.mem_erase.mpr ⟨huv, hu⟩)

end SizeReductionState

end Papers.arxiv_2412_19415
