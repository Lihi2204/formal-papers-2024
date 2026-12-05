module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scala, "Techniques for
   Authenticating Quantile Digests", arXiv:2401.10118, https://arxiv.org/abs/2401.10118.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10118.Authentication

import Mathlib.Tactic.NormNum

/-!
# KVC-Authenticated Quantile Queries and Security Analysis (`arXiv:2401.10118`, Sections 5.2, 7.2)

This module formalizes Section 5.2 (`sec:kvc-qa`), **Example 2** (`ex:authenticatedQQ`), the
omit-left attack analysis (`subsubs:aqqOmitLeft`), and Section 7.2 (homomorphic KVC sums and
left-subtree verification speedup) of Alessandro Scala, *Techniques for Authenticating Quantile
Digests* (`arXiv:2401.10118`).

## Main definitions

- `Papers.arxiv_2401_10118.AQQResponse`, `aqq`, `qqv`, `qqvNaive`
  (`alg:authenticatedQuantileQueryComplexity`, `alg:verifyQuantileQueryComplexity`)
- `Papers.arxiv_2401_10118.commitBuckets`, `commitFullTree`, `aqqFull`, `qqvFull`
- `Papers.arxiv_2401_10118.example2Q` (`ex:authenticatedQQ`, `fig:sampleqtree`)

## Main results

- `Papers.arxiv_2401_10118.aqq_insertions_le_size`, `qqv_insertions_le` (Section 5.2.2)
- `Papers.arxiv_2401_10118.aqq_qqv_complete_additive` (completeness under `KVC-Inc`)
- `Papers.arxiv_2401_10118.aqqFull_qqvFull_complete`, `aqqFull_qqvFull_sound` (full
  completeness and soundness under explicit-key binding KVC)
- `Papers.arxiv_2401_10118.example2_authenticated_query_spec` (`ex:authenticatedQQ`)
- `Papers.arxiv_2401_10118.omit_left_attack_breaks_naive_qqv` (`subsubs:aqqOmitLeft`)
- `Papers.arxiv_2401_10118.omit_left_attack_breaks_additive_qqv`, `qqv_rejects_q_zero`
- `Papers.arxiv_2401_10118.additiveKVC_commit_add`, `leftSubtree_verification_insertions_le`
-/

public section

namespace Papers.arxiv_2401_10118

/-! ### Section 5.2: Algorithms 4 (`AQQ`) and 5 (`QQV`) -/

/-- Post-order list of non-empty buckets `(index, count)` of `q`. -/
@[expose] def postOrderBuckets {σ : ℕ} (q : QTree σ) : List (ℕ × ℕ) :=
  (postOrder σ).filterMap (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)

/-- Looks up the count reported for node `i` in bucket list `cb`, returning `0` if absent. -/
@[expose] def lookupCount (cb : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  match cb.find? (fun p ↦ p.1 == i) with
  | some p => p.2
  | none => 0

/-- Output triple of **Algorithm 4** (`alg:authenticatedQuantileQueryComplexity`, L759–788):
`(m, cb, P)` consisting of the quantile answer `m`, counted buckets `cb`, and proof `P`. -/
@[ext]
structure AQQResponse (Comm : Type*) where
  /-- Reported quantile query answer `b.max`. -/
  answer : ℕ
  /-- Buckets counted during the post-order scan (up to and including stopping bucket `b`). -/
  countedBuckets : List (ℕ × ℕ)
  /-- KVC commitment of the remaining unvisited buckets after `b`. -/
  proof : Comm

/-- **Algorithm 4** (`alg:authenticatedQuantileQueryComplexity`, L759–788):
authenticated quantile query returning `(b.max, cb, P)` where `P` commits all remaining
non-empty buckets after `b` in post-order. Returns `none` if no stopping bucket exists. -/
@[expose] def aqq {Comm : Type*} (kvc : KVC ℕ ℕ Comm) (h : ℕ) (q : QTree (2 ^ h))
    (ratio : ℚ) : Option (AQQResponse Comm) :=
  match findQuantileNode q.count (ratio * (q.totalCount : ℚ)) (postOrder (2 ^ h)) 0 with
  | none => none
  | some b =>
    let cb := (prefixThrough b (postOrder (2 ^ h))).filterMap
      (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
    let rem := (suffixAfter b (postOrder (2 ^ h))).filterMap
      (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
    some ⟨nodeMax h b, cb, kvc.commit rem⟩

/-- Number of KVC insertions performed by the responder in `AQQ` when stopping at node `b`. -/
@[expose] def aqqInsertionCount {σ : ℕ} (q : QTree σ) (b : ℕ) : ℕ :=
  ((suffixAfter b (postOrder σ)).filterMap
    (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)).length

/-- **Algorithm 5** (`alg:verifyQuantileQueryComplexity`, L806–832):
quantile query verification inserting all tree nodes up to `cb.last` in post-order (including
empty nodes with count `0`) into `P`, accumulating `count`, and checking
`(count ≥ q·n) ∧ (count - last.cnt < q·n) ∧ P' = C` (plus `m = nodeMax h last.index`). -/
@[expose] def qqv {Comm : Type*} [DecidableEq Comm] (kvc : KVC ℕ ℕ Comm) (h : ℕ)
    (ratio : ℚ) (n : ℕ) (resp : AQQResponse Comm) (C : Comm) : Bool :=
  match resp.countedBuckets.getLast? with
  | none => false
  | some last =>
    let nodes := prefixThrough last.1 (postOrder (2 ^ h))
    let pairs := nodes.map (fun i ↦ (i, lookupCount resp.countedBuckets i))
    let P' := kvc.insertAll resp.proof pairs
    let count := (pairs.map Prod.snd).sum
    decide (ratio * (n : ℚ) ≤ (count : ℚ) ∧
      ((count - last.2 : ℕ) : ℚ) < ratio * (n : ℚ) ∧
      P' = C ∧
      resp.answer = nodeMax h last.1)

/-- Number of KVC insertions performed by `QQV` when `cb` ends at node `lastIdx`. -/
@[expose] def qqvInsertionCount (σ lastIdx : ℕ) : ℕ :=
  (prefixThrough lastIdx (postOrder σ)).length

/-- Naive verification variant discussed in Section 5.2.3 (`subsubs:aqqOmitLeft`, L904–909),
which inserts only the buckets in `cb` (omitting empty nodes). -/
@[expose] def qqvNaive {Comm : Type*} [DecidableEq Comm] (kvc : KVC ℕ ℕ Comm) (h : ℕ)
    (ratio : ℚ) (n : ℕ) (resp : AQQResponse Comm) (C : Comm) : Bool :=
  match resp.countedBuckets.getLast? with
  | none => false
  | some last =>
    let P' := kvc.insertAll resp.proof resp.countedBuckets
    let count := (resp.countedBuckets.map Prod.snd).sum
    decide (ratio * (n : ℚ) ≤ (count : ℚ) ∧
      ((count - last.2 : ℕ) : ℚ) < ratio * (n : ℚ) ∧
      P' = C ∧
      resp.answer = nodeMax h last.1)

/-- **Responder Complexity Bound** (Section 5.2.2, L897):
for any stopping node `b`, `AQQ` performs at most `|Q|` KVC insertions (hence at most `4k + 1`
for a valid q-digest with `k ≥ 1`). -/
theorem aqq_insertions_le_size {σ : ℕ} (q : QTree σ) (b : ℕ) :
    aqqInsertionCount q b ≤ q.size := by
  rw [QTree.size_eq_card_buckets]
  unfold aqqInsertionCount
  let l := (suffixAfter b (postOrder σ)).filterMap
    (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
  have hnd : (l.map Prod.fst).Nodup := by
    have hsub : l.map Prod.fst = (suffixAfter b (postOrder σ)).filter (fun i ↦ 0 < q.count i) := by
      dsimp only [l]
      induction suffixAfter b (postOrder σ) with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : 0 < q.count x <;> simp [h, ih]
    rw [hsub]
    exact (nodup_suffixAfter (postOrder_nodup σ)).filter _
  have hcard : (l.map Prod.fst).toFinset.card = l.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro x hx
  rw [List.mem_toFinset, List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩
  simp only [l, List.mem_filterMap] at hp
  rcases hp with ⟨i, _, hi⟩
  split_ifs at hi with hpos
  cases hi
  exact (q.mem_buckets_iff).mpr hpos

/-- **Verifier Complexity Bound** (Section 5.2.2, L899):
for any stopping node `lastIdx`, `QQV` performs at most `2σ - 1 = O(σ)` KVC insertions. -/
theorem qqv_insertions_le {σ : ℕ} (hσ : 1 ≤ σ) (lastIdx : ℕ) :
    qqvInsertionCount σ lastIdx ≤ 2 * σ - 1 := by
  unfold qqvInsertionCount
  rw [← length_postOrder hσ]
  exact length_prefixThrough_le lastIdx (postOrder σ)

/-! ### Full-Tree Explicit-Key KVC Protocol (Sound & Complete) -/

/-- Full-tree commitment of a q-digest `q`: commits all `2σ - 1` node pairs `(i, q.count i)`
in post-order. -/
@[expose] def commitFullTree {σ : ℕ} {Comm : Type*} (kvc : KVC ℕ ℕ Comm) (q : QTree σ) : Comm :=
  kvc.commit ((postOrder σ).map (fun i ↦ (i, q.count i)))

/-- Bucket-only commitment of a q-digest `q`: commits only non-empty buckets `(i, q.count i)`
in post-order. -/
@[expose] def commitBuckets {σ : ℕ} {Comm : Type*} (kvc : KVC ℕ ℕ Comm) (q : QTree σ) : Comm :=
  kvc.commit (postOrderBuckets q)

/-- Full-tree authenticated quantile query: responder commits *all* remaining tree nodes
(including empty nodes with value `0`) strictly after stopping bucket `b`. -/
@[expose] def aqqFull {Comm : Type*} (kvc : KVC ℕ ℕ Comm) (h : ℕ) (q : QTree (2 ^ h))
    (ratio : ℚ) : Option (AQQResponse Comm) :=
  match findQuantileNode q.count (ratio * (q.totalCount : ℚ)) (postOrder (2 ^ h)) 0 with
  | none => none
  | some b =>
    let cb := (prefixThrough b (postOrder (2 ^ h))).filterMap
      (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
    let rem := (suffixAfter b (postOrder (2 ^ h))).map (fun i ↦ (i, q.count i))
    some ⟨nodeMax h b, cb, kvc.commit rem⟩

/-- Full-tree verification with clean `q = 0` boundary handling: checks
`last.1 ∈ postOrder (2^h)`, `0 < last.2`, `count ≥ target`,
`(prev < target ∨ (target ≤ 0 ∧ prev = 0))`, `P' = C`, and `m = nodeMax h last.1`. -/
@[expose] def qqvFull {Comm : Type*} [DecidableEq Comm] (kvc : KVC ℕ ℕ Comm) (h : ℕ)
    (ratio : ℚ) (n : ℕ) (resp : AQQResponse Comm) (C : Comm) : Bool :=
  match resp.countedBuckets.getLast? with
  | none => false
  | some last =>
    let nodes := prefixThrough last.1 (postOrder (2 ^ h))
    let pairs := nodes.map (fun i ↦ (i, lookupCount resp.countedBuckets i))
    let P' := kvc.insertAll resp.proof pairs
    let count := (pairs.map Prod.snd).sum
    let target := ratio * (n : ℚ)
    let prev := count - last.2
    decide (last.1 ∈ postOrder (2 ^ h) ∧
      0 < last.2 ∧
      lookupCount resp.countedBuckets last.1 = last.2 ∧
      target ≤ (count : ℚ) ∧
      ((prev : ℚ) < target ∨ (target ≤ 0 ∧ prev = 0)) ∧
      P' = C ∧
      resp.answer = nodeMax h last.1)

/-! ### Completeness and Soundness Theorems for `AQQ`/`QQV` and `aqqFull`/`qqvFull` -/

/-- Helper: `lookupCount` on a `filterMap` of positive entries over a duplicate-free list `l`
recovers `f i` for every `i ∈ l`. -/
private theorem lookupCount_filterMap_pos (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (i : ℕ), l.Nodup → i ∈ l →
      lookupCount (l.filterMap (fun j ↦ if 0 < f j then some (j, f j) else none)) i = f i
  | [], _, _, hi => absurd hi List.not_mem_nil
  | x :: xs, i, hnd, hi => by
    simp only [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    by_cases hEq : x = i
    · subst hEq
      by_cases hfx : 0 < f x
      · simp only [hfx, ↓reduceIte, lookupCount, List.find?_cons, beq_self_eq_true]
      · have hfx0 : f x = 0 := by omega
        simp only [hfx, ↓reduceIte]
        have hnot : (xs.filterMap (fun j ↦ if 0 < f j then some (j, f j) else none)).find?
            (fun p ↦ p.1 == x) = none := by
          rw [List.find?_eq_none]
          intro p hp
          rw [List.mem_filterMap] at hp
          rcases hp with ⟨j, hj, hjp⟩
          split_ifs at hjp with hfj
          cases hjp
          simp only [beq_iff_eq]
          exact fun hji ↦ hnd.1 (hji ▸ hj)
        simp only [lookupCount, hnot, hfx0]
    · have hixs : i ∈ xs := (List.mem_cons.mp hi).resolve_left (Ne.symm hEq)
      by_cases hfx : 0 < f x
      · simp only [hfx, ↓reduceIte, lookupCount, List.find?_cons,
          beq_eq_false_iff_ne.mpr hEq]
        exact lookupCount_filterMap_pos f xs i hnd.2 hixs
      · simp only [hfx, ↓reduceIte]
        exact lookupCount_filterMap_pos f xs i hnd.2 hixs

/-- Helper: the last element of `(prefixBefore b l ++ [b]).filterMap (...)` when `0 < f b`
is `some (b, f b)`. -/
private theorem getLast?_filterMap_append_pos (f : ℕ → ℕ) (pre : List ℕ) {b : ℕ}
    (hfb : 0 < f b) :
    ((pre ++ [b]).filterMap (fun j ↦ if 0 < f j then some (j, f j) else none)).getLast? =
      some (b, f b) := by
  simp only [List.filterMap_append, List.filterMap_cons, hfb, ↓reduceIte, List.filterMap_nil,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]

/-- Helper: mapping `lookupCount cb` over `nodes` equals mapping `f` when `cb` comes from
filtering positive counts of `f` on `nodes`. -/
private theorem map_lookupCount_eq_map (f : ℕ → ℕ) {nodes : List ℕ} (hnd : nodes.Nodup) :
    let cb := nodes.filterMap (fun j ↦ if 0 < f j then some (j, f j) else none)
    nodes.map (fun i ↦ (i, lookupCount cb i)) = nodes.map (fun i ↦ (i, f i)) := by
  intro cb
  refine List.map_congr_left fun i hi ↦ ?_
  rw [lookupCount_filterMap_pos f nodes i hnd hi]

/-- Helper: in an additive KVC, inserting `(i, f i)` over a list produces the same sum per key
as inserting only positive entries from `filterMap`. -/
private theorem sum_filterMap_pos_eq (f : ℕ → ℕ) (x : ℕ) :
    ∀ l : List ℕ,
      ((l.filterMap (fun j ↦ if 0 < f j then some (j, f j) else none)).map
        (fun p ↦ if x = p.1 then p.2 else 0)).sum =
      ((l.map (fun j ↦ (j, f j))).map (fun p ↦ if x = p.1 then p.2 else 0)).sum
  | [] => rfl
  | j :: js => by
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases hfj : 0 < f j
    · simp only [hfj, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [sum_filterMap_pos_eq f x js]
    · have h0 : f j = 0 := by omega
      simp only [h0, ite_self, zero_add]
      exact sum_filterMap_pos_eq f x js

/-- **Completeness of Algorithms 4 & 5 under `KVC-Inc`** (`IsAdditiveKVC`, L800):
for any `q : QTree (2 ^ h)` with `0 < q.totalCount` and any quantile `0 < ratio ≤ 1`,
`aqq` returns a response `resp` that passes `qqv` against `commitBuckets kvc q`, with
`resp.answer` matching `quantileQuery h q ratio`. -/
theorem aqq_qqv_complete_additive {Comm : Type*} [DecidableEq Comm]
    {kvc : KVC ℕ ℕ Comm} {eval : Comm → ℕ → ℕ} (hadd : IsAdditiveKVC kvc eval)
    {h : ℕ} {q : QTree (2 ^ h)} {ratio : ℚ}
    (hn : 0 < q.totalCount) (hlo : 0 < ratio) (hhi : ratio ≤ 1) :
    ∃ resp, aqq kvc h q ratio = some resp ∧
      quantileQuery h q ratio = some resp.answer ∧
      qqv kvc h ratio q.totalCount resp (commitBuckets kvc q) = true := by
  have hσ : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hsum : ((postOrder (2 ^ h)).map q.count).sum = q.totalCount :=
    sum_map_count_postOrder hσ q
  have htarget_pos : 0 < ratio * (q.totalCount : ℚ) :=
    mul_pos hlo (by exact_mod_cast hn)
  have htarget_le : ratio * (q.totalCount : ℚ) ≤
      ((0 + ((postOrder (2 ^ h)).map q.count).sum : ℕ) : ℚ) := by
    rw [zero_add, hsum]
    calc ratio * (q.totalCount : ℚ) ≤ 1 * (q.totalCount : ℚ) :=
          mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
      _ = (q.totalCount : ℚ) := one_mul _
  obtain ⟨b, hb⟩ := findQuantileNode_eq_some_of_le_sum q.count (ratio * (q.totalCount : ℚ))
    (postOrder (2 ^ h)) 0 (hsum.symm ▸ hn) htarget_le
  have hspec := findQuantileNode_spec q.count (ratio * (q.totalCount : ℚ))
    (postOrder (2 ^ h)) 0 b (postOrder_nodup (2 ^ h)) (fun _ ↦ by simpa using htarget_pos) hb
  rcases hspec with ⟨hbmem, hfb, hge, hlt, _⟩
  let cb := (prefixThrough b (postOrder (2 ^ h))).filterMap
    (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
  let rem := (suffixAfter b (postOrder (2 ^ h))).filterMap
    (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
  let resp : AQQResponse Comm := ⟨nodeMax h b, cb, kvc.commit rem⟩
  refine ⟨resp, ?_, ?_, ?_⟩
  · simp only [aqq, hb]; rfl
  · simp only [quantileQuery_eq_map, hb, Option.map_some]; rfl
  · have hpre_eq := prefixThrough_eq_prefixBefore_append b (postOrder (2 ^ h)) hbmem
    have hlast : cb.getLast? = some (b, q.count b) := by
      dsimp only [cb]
      rw [hpre_eq]
      exact getLast?_filterMap_append_pos q.count (prefixBefore b (postOrder (2 ^ h))) hfb
    have hnd_pre : (prefixThrough b (postOrder (2 ^ h))).Nodup :=
      nodup_prefixThrough (postOrder_nodup (2 ^ h))
    have hpairs : (prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, lookupCount cb i)) =
        (prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, q.count i)) :=
      map_lookupCount_eq_map q.count hnd_pre
    have hcnt : (((prefixThrough b (postOrder (2 ^ h))).map
        (fun i ↦ (i, lookupCount cb i))).map Prod.snd).sum =
        ((prefixThrough b (postOrder (2 ^ h))).map q.count).sum := by
      rw [hpairs, List.map_map]; rfl
    have hcnt_split : ((prefixThrough b (postOrder (2 ^ h))).map q.count).sum =
        ((prefixBefore b (postOrder (2 ^ h))).map q.count).sum + q.count b := by
      rw [hpre_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hPeq : kvc.insertAll (kvc.commit rem)
        ((prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, lookupCount cb i))) =
        commitBuckets kvc q := by
      rw [hpairs]
      apply hadd.eval_injective
      funext x
      simp only [commitBuckets, postOrderBuckets, KVC.commit_eq_insertAll]
      rw [hadd.eval_insertAll, hadd.eval_insertAll, hadd.eval_insertAll, hadd.eval_init,
        zero_add, zero_add]
      rw [sum_filterMap_pos_eq q.count x (suffixAfter b (postOrder (2 ^ h))),
        sum_filterMap_pos_eq q.count x (postOrder (2 ^ h))]
      have hpart := prefixThrough_append_suffixAfter b (postOrder (2 ^ h))
      conv_rhs => rw [← hpart]
      simp only [List.map_append, List.sum_append]
      omega
    simp only [qqv, resp, hlast, decide_eq_true_eq]
    refine ⟨?_, ?_, hPeq, trivial⟩
    · rw [hcnt]
      simpa using hge
    · rw [hcnt, hcnt_split, Nat.add_sub_cancel]
      simpa using hlt htarget_pos

/-- **Completeness of Full-Tree Explicit-Key KVC Protocol (`aqqFull`/`qqvFull`)**:
for any `q : QTree (2 ^ h)` with `0 < q.totalCount` and any `0 ≤ ratio ≤ 1` (including `q = 0`),
`aqqFull` returns a response `resp` that passes `qqvFull` against `commitFullTree kvc q`. -/
theorem aqqFull_qqvFull_complete {Comm : Type*} [DecidableEq Comm]
    {kvc : KVC ℕ ℕ Comm} {eval : Comm → Option (ℕ → Option ℕ)}
    (hexp : IsExplicitKeyKVC kvc eval)
    {h : ℕ} {q : QTree (2 ^ h)} {ratio : ℚ}
    (hn : 0 < q.totalCount) (hhi : ratio ≤ 1) :
    ∃ resp, aqqFull kvc h q ratio = some resp ∧
      quantileQuery h q ratio = some resp.answer ∧
      qqvFull kvc h ratio q.totalCount resp (commitFullTree kvc q) = true := by
  have hσ : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hsum : ((postOrder (2 ^ h)).map q.count).sum = q.totalCount :=
    sum_map_count_postOrder hσ q
  have htarget_le : ratio * (q.totalCount : ℚ) ≤
      ((0 + ((postOrder (2 ^ h)).map q.count).sum : ℕ) : ℚ) := by
    rw [zero_add, hsum]
    calc ratio * (q.totalCount : ℚ) ≤ 1 * (q.totalCount : ℚ) :=
          mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
      _ = (q.totalCount : ℚ) := one_mul _
  obtain ⟨b, hb⟩ := findQuantileNode_eq_some_of_le_sum q.count (ratio * (q.totalCount : ℚ))
    (postOrder (2 ^ h)) 0 (hsum.symm ▸ hn) htarget_le
  have hspec := findQuantileNode_spec q.count (ratio * (q.totalCount : ℚ))
    (postOrder (2 ^ h)) 0 b (postOrder_nodup (2 ^ h)) (fun hpos ↦ by simpa using hpos) hb
  rcases hspec with ⟨hbmem, hfb, hge, hlt, hzero⟩
  let cb := (prefixThrough b (postOrder (2 ^ h))).filterMap
    (fun i ↦ if 0 < q.count i then some (i, q.count i) else none)
  let rem := (suffixAfter b (postOrder (2 ^ h))).map (fun i ↦ (i, q.count i))
  let resp : AQQResponse Comm := ⟨nodeMax h b, cb, kvc.commit rem⟩
  refine ⟨resp, ?_, ?_, ?_⟩
  · simp only [aqqFull, hb]; rfl
  · simp only [quantileQuery_eq_map, hb, Option.map_some]; rfl
  · have hpre_eq := prefixThrough_eq_prefixBefore_append b (postOrder (2 ^ h)) hbmem
    have hlast : cb.getLast? = some (b, q.count b) := by
      dsimp only [cb]
      rw [hpre_eq]
      exact getLast?_filterMap_append_pos q.count (prefixBefore b (postOrder (2 ^ h))) hfb
    have hnd_pre : (prefixThrough b (postOrder (2 ^ h))).Nodup :=
      nodup_prefixThrough (postOrder_nodup (2 ^ h))
    have hnd_suf : (suffixAfter b (postOrder (2 ^ h))).Nodup :=
      nodup_suffixAfter (postOrder_nodup (2 ^ h))
    have hdisj := disjoint_prefixThrough_suffixAfter (target := b) (postOrder_nodup (2 ^ h))
    have hpairs : (prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, lookupCount cb i)) =
        (prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, q.count i)) :=
      map_lookupCount_eq_map q.count hnd_pre
    have hcnt : (((prefixThrough b (postOrder (2 ^ h))).map
        (fun i ↦ (i, lookupCount cb i))).map Prod.snd).sum =
        ((prefixThrough b (postOrder (2 ^ h))).map q.count).sum := by
      rw [hpairs, List.map_map]; rfl
    have hcnt_split : ((prefixThrough b (postOrder (2 ^ h))).map q.count).sum =
        ((prefixBefore b (postOrder (2 ^ h))).map q.count).sum + q.count b := by
      rw [hpre_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hlookup_b : lookupCount cb b = q.count b :=
      lookupCount_filterMap_pos q.count (prefixThrough b (postOrder (2 ^ h))) b hnd_pre
        (by rw [hpre_eq]; simp)
    have hPeq : kvc.insertAll (kvc.commit rem)
        ((prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, lookupCount cb i))) =
        commitFullTree kvc q := by
      rw [hpairs]
      have hnd_all : (((postOrder (2 ^ h)).map (fun i ↦ (i, q.count i))).map Prod.fst).Nodup := by
        rw [List.map_map]; simpa [Function.comp_def] using postOrder_nodup (2 ^ h)
      have hnd_rem : (rem.map Prod.fst).Nodup := by
        dsimp only [rem]; rw [List.map_map]; simpa [Function.comp_def] using hnd_suf
      have hnd_pre_pairs : (((prefixThrough b (postOrder (2 ^ h))).map
          (fun i ↦ (i, q.count i))).map Prod.fst).Nodup := by
        rw [List.map_map]; simpa [Function.comp_def] using hnd_pre
      obtain ⟨m_full, hm_full, hfull_keep, hfull_set⟩ :=
        hexp.eval_insertAll_of_disjoint kvc.init (fun _ ↦ none)
          ((postOrder (2 ^ h)).map (fun i ↦ (i, q.count i)))
          hexp.eval_init hnd_all (fun _ _ ↦ rfl)
      obtain ⟨m_rem, hm_rem, hrem_keep, hrem_set⟩ :=
        hexp.eval_insertAll_of_disjoint kvc.init (fun _ ↦ none) rem
          hexp.eval_init hnd_rem (fun _ _ ↦ rfl)
      have hrem_disj : ∀ p ∈ (prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, q.count i)),
          m_rem p.1 = none := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        apply hrem_keep i
        intro q' hq' hEq
        rcases List.mem_map.mp hq' with ⟨j, hj, rfl⟩
        exact hdisj hi (hEq ▸ hj)
      obtain ⟨m_ver, hm_ver, hver_keep, hver_set⟩ :=
        hexp.eval_insertAll_of_disjoint (kvc.commit rem) m_rem
          ((prefixThrough b (postOrder (2 ^ h))).map (fun i ↦ (i, q.count i)))
          hm_rem hnd_pre_pairs hrem_disj
      apply hexp.eval_injective
      rw [hm_ver, commitFullTree, KVC.commit_eq_insertAll, hm_full]
      congr 1
      funext i
      by_cases hi : i ∈ postOrder (2 ^ h)
      · have hpart := prefixThrough_append_suffixAfter b (postOrder (2 ^ h))
        have hmem_full := hfull_set (i, q.count i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
        rw [hmem_full]
        rw [← hpart, List.mem_append] at hi
        rcases hi with hi_pre | hi_suf
        · exact hver_set (i, q.count i) (List.mem_map.mpr ⟨i, hi_pre, rfl⟩)
        · rw [hver_keep i (fun p hp hEq ↦ by
            rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
            dsimp only at hEq
            exact hdisj hj (hEq ▸ hi_suf))]
          exact hrem_set (i, q.count i) (List.mem_map.mpr ⟨i, hi_suf, rfl⟩)
      · rw [hfull_keep i (fun p hp hEq ↦ by
            rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
            dsimp only at hEq
            exact hi (hEq ▸ hj))]
        have hnot_pre : i ∉ prefixThrough b (postOrder (2 ^ h)) := fun hmem ↦
          hi (mem_of_mem_prefixThrough hmem)
        have hnot_suf : i ∉ suffixAfter b (postOrder (2 ^ h)) := fun hmem ↦ by
          rw [← prefixThrough_append_suffixAfter b (postOrder (2 ^ h))] at hi
          exact hi (List.mem_append_right _ hmem)
        rw [hver_keep i (fun p hp hEq ↦ by
            rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
            dsimp only at hEq
            exact hnot_pre (hEq ▸ hj)),
          hrem_keep i (fun p hp hEq ↦ by
            rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
            dsimp only at hEq
            exact hnot_suf (hEq ▸ hj))]
    simp only [qqvFull, resp, hlast, decide_eq_true_eq]
    refine ⟨hbmem, hfb, hlookup_b, ?_, ?_, hPeq, trivial⟩
    · rw [hcnt]; simpa using hge
    · rw [hcnt, hcnt_split, Nat.add_sub_cancel]
      by_cases hpos : 0 < ratio * (q.totalCount : ℚ)
      · left; simpa using hlt hpos
      · right; exact ⟨le_of_not_gt hpos, hzero (le_of_not_gt hpos)⟩

/-- **Soundness of Full-Tree Explicit-Key KVC Protocol (`aqqFull`/`qqvFull`)**:
under an explicit-key binding KVC (`IsExplicitKeyKVC`), ANY response `(m, cb, P)` — even from
a malicious responder — that passes `qqvFull` against `commitFullTree kvc q` MUST return the
exact true quantile answer `quantileQuery h q ratio = some resp.answer` (ruling out all
omit-left and forgery attacks). -/
theorem aqqFull_qqvFull_sound {Comm : Type*} [DecidableEq Comm]
    {kvc : KVC ℕ ℕ Comm} {eval : Comm → Option (ℕ → Option ℕ)}
    (hexp : IsExplicitKeyKVC kvc eval)
    {h : ℕ} {q : QTree (2 ^ h)} {ratio : ℚ} {resp : AQQResponse Comm}
    (hver : qqvFull kvc h ratio q.totalCount resp (commitFullTree kvc q) = true) :
    quantileQuery h q ratio = some resp.answer := by
  cases hlast : resp.countedBuckets.getLast? with
  | none => simp [qqvFull, hlast] at hver
  | some last =>
    simp only [qqvFull, hlast, decide_eq_true_eq] at hver
    rcases hver with ⟨hmem, hlast_pos, hlookup_last, hge, hprev, hPeq, hans⟩
    have hnd_all : (((postOrder (2 ^ h)).map (fun i ↦ (i, q.count i))).map Prod.fst).Nodup := by
      rw [List.map_map]; simpa [Function.comp_def] using postOrder_nodup (2 ^ h)
    obtain ⟨m_full, hm_full, _, hfull_set⟩ :=
      hexp.eval_insertAll_of_disjoint kvc.init (fun _ ↦ none)
        ((postOrder (2 ^ h)).map (fun i ↦ (i, q.count i)))
        hexp.eval_init hnd_all (fun _ _ ↦ rfl)
    have hevalP' : eval (kvc.insertAll resp.proof
        ((prefixThrough last.1 (postOrder (2 ^ h))).map
          (fun i ↦ (i, lookupCount resp.countedBuckets i)))) = some m_full := by
      rw [hPeq, commitFullTree, KVC.commit_eq_insertAll, hm_full]
    have hmatch : ∀ i ∈ prefixThrough last.1 (postOrder (2 ^ h)),
        lookupCount resp.countedBuckets i = q.count i := by
      intro i hi
      have h1 := hexp.eval_insertAll_some_mem resp.proof
        ((prefixThrough last.1 (postOrder (2 ^ h))).map
          (fun j ↦ (j, lookupCount resp.countedBuckets j)))
        m_full hevalP' (i, lookupCount resp.countedBuckets i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      have h2 := hfull_set (i, q.count i)
        (List.mem_map.mpr ⟨i, mem_of_mem_prefixThrough hi, rfl⟩)
      rw [h1] at h2
      exact Option.some.inj h2
    have hpre_eq := prefixThrough_eq_prefixBefore_append last.1 (postOrder (2 ^ h)) hmem
    have hlast_cnt : last.2 = q.count last.1 := by
      rw [← hlookup_last]
      exact hmatch last.1 (by rw [hpre_eq]; simp)
    have hcnt_eq :
        (((prefixThrough last.1 (postOrder (2 ^ h))).map
          (fun i ↦ (i, lookupCount resp.countedBuckets i))).map Prod.snd).sum =
        ((prefixThrough last.1 (postOrder (2 ^ h))).map q.count).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      exact hmatch i hi
    have hcnt_split : ((prefixThrough last.1 (postOrder (2 ^ h))).map q.count).sum =
        ((prefixBefore last.1 (postOrder (2 ^ h))).map q.count).sum + q.count last.1 := by
      rw [hpre_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfind : findQuantileNode q.count (ratio * (q.totalCount : ℚ))
        (postOrder (2 ^ h)) 0 = some last.1 := by
      refine findQuantileNode_unique q.count (ratio * (q.totalCount : ℚ))
        (postOrder (2 ^ h)) 0 last.1 (postOrder_nodup (2 ^ h)) hmem (hlast_cnt ▸ hlast_pos) ?_ ?_
      · rw [zero_add, ← hcnt_eq]; exact hge
      · rw [hcnt_eq, hcnt_split, hlast_cnt, Nat.add_sub_cancel] at hprev
        simpa using hprev
    simp only [quantileQuery_eq_map, hfind, Option.map_some, hans]

/-! ### Example 2 (`ex:authenticatedQQ`, L835–892) and Omit-Left Attacks (L903–914) -/

/-- Sample q-digest of **Example 2** (`ex:authenticatedQQ`, `fig:sampleqtree`, L848):
`σ = 8, k = 5, n = 15`, buckets `{(1,1), (6,2), (7,2), (10,4), (11,6)}`. -/
@[expose] def example2Q : QTree 8 :=
  QTree.ofList 8 [(1, 1), (6, 2), (7, 2), (10, 4), (11, 6)]

/-- Concrete finite-map commitment over `Fin 16` (decidable equality for `example2Q` tests). -/
abbrev Fin16AddComm : Type := Fin 16 → ℕ

/-- Concrete additive KVC on `ℕ` keys backed by `Fin 16 → ℕ` (for `σ = 8`, all keys are `< 16`). -/
@[expose] def fin16AdditiveKVC : KVC ℕ ℕ Fin16AddComm where
  init _ := 0
  insert f k v i := f i + if i.val = k then v else 0

/-- Concrete explicit-key KVC on `ℕ` keys backed by `Option (Fin 16 → Option ℕ)`. -/
@[expose] def fin16ExplicitKVC : KVC ℕ ℕ (Option (Fin 16 → Option ℕ)) where
  init := some (fun _ ↦ none)
  insert c k v :=
    match c with
    | some m =>
      if h : k < 16 then
        if m ⟨k, h⟩ = none then some (Function.update m ⟨k, h⟩ (some v)) else none
      else none
    | none => none

private theorem example2Q_totalCount : example2Q.totalCount = 15 := by decide

private theorem findQuantile_example2_half :
    findQuantileNode example2Q.count (1 / 2 * (example2Q.totalCount : ℚ))
      (postOrder (2 ^ 3)) 0 = some 11 := by
  have hpo : postOrder (2 ^ 3) = [8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1] :=
    postOrder_eight
  rw [hpo, example2Q_totalCount]
  norm_num [findQuantileNode_cons, example2Q, QTree.count_ofList]

private theorem findQuantile_example2_zero :
    findQuantileNode example2Q.count (0 * (example2Q.totalCount : ℚ))
      (postOrder (2 ^ 3)) 0 = some 10 := by
  have hpo : postOrder (2 ^ 3) = [8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1] :=
    postOrder_eight
  rw [hpo, example2Q_totalCount]
  norm_num [findQuantileNode_cons, example2Q, QTree.count_ofList]

/-- **Example 2 Verification** (`ex:authenticatedQQ`, L835–892):
verifies validity (`k = 5`, `n = 15`), post-order bucket list `[(10,4),(11,6),(6,2),(7,2),(1,1)]`,
prefix nodes `[8,9,4,10,11]`, exact quantile answer `m = 4` for `q = 1/2`, and passing `QQV`
under both `fin16AdditiveKVC` and `fin16ExplicitKVC`. -/
theorem example2_authenticated_query_spec :
    example2Q.IsQDigest 5 ∧
    example2Q.totalCount = 15 ∧
    postOrderBuckets example2Q = [(10, 4), (11, 6), (6, 2), (7, 2), (1, 1)] ∧
    prefixThrough 11 (postOrder 8) = [8, 9, 4, 10, 11] ∧
    quantileQuery 3 example2Q (1 / 2) = some 4 ∧
    (∃ resp, aqq fin16AdditiveKVC 3 example2Q (1 / 2) = some resp ∧
      resp.answer = 4 ∧
      resp.countedBuckets = [(10, 4), (11, 6)] ∧
      qqv fin16AdditiveKVC 3 (1 / 2) 15 resp (commitBuckets fin16AdditiveKVC example2Q) = true) ∧
    (∃ resp, aqqFull fin16ExplicitKVC 3 example2Q (1 / 2) = some resp ∧
      resp.answer = 4 ∧
      qqvFull fin16ExplicitKVC 3 (1 / 2) 15 resp
        (commitFullTree fin16ExplicitKVC example2Q) = true) := by
  have hpo : postOrder (2 ^ 3) = [8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1] :=
    postOrder_eight
  refine ⟨by decide, example2Q_totalCount, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [postOrderBuckets, postOrder_eight]; decide
  · simp only [postOrder_eight]; decide
  · simp only [quantileQuery_eq_map, findQuantile_example2_half, Option.map_some]; decide
  · refine ⟨⟨4, [(10, 4), (11, 6)], fin16AdditiveKVC.commit [(6, 2), (7, 2), (1, 1)]⟩,
      ?_, rfl, rfl, ?_⟩
    · rw [aqq, findQuantile_example2_half]
      simp only [hpo]
      rfl
    · rw [qqv, commitBuckets, postOrderBuckets, hpo, postOrder_eight]
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, decide_eq_true_eq]
      refine ⟨by norm_num [prefixThrough_cons, lookupCount],
        by norm_num [prefixThrough_cons, lookupCount], by decide, by decide⟩
  · refine ⟨⟨4, [(10, 4), (11, 6)],
      fin16ExplicitKVC.commit
        ((suffixAfter 11 (postOrder 8)).map (fun i ↦ (i, example2Q.count i)))⟩,
      ?_, rfl, ?_⟩
    · rw [aqqFull, findQuantile_example2_half]
      simp only [hpo, postOrder_eight]
      rfl
    · rw [qqvFull, commitFullTree, hpo, postOrder_eight]
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, decide_eq_true_eq]
      refine ⟨by decide, by decide, by decide,
        by norm_num [prefixThrough_cons, lookupCount],
        Or.inl (by norm_num [prefixThrough_cons, lookupCount]), by decide, by decide⟩

/-- **Omit-Left Attack Against Naive `QQV`** (`subsubs:aqqOmitLeft`, L903–909):
if verification omits empty nodes (`qqvNaive`), a malicious responder on `example2Q` can omit
bucket `(10, 4)` from `cb`, place `(10, 4)` into proof `P`, and forge the wrong quantile
answer `m = 6 ≠ 4`, which passes `qqvNaive` even under a strict explicit-key KVC. -/
theorem omit_left_attack_breaks_naive_qqv :
    let forgedResp : AQQResponse (Option (Fin 16 → Option ℕ)) :=
      ⟨6, [(11, 6), (6, 2)], fin16ExplicitKVC.commit [(10, 4), (7, 2), (1, 1)]⟩
    quantileQuery 3 example2Q (1 / 2) = some 4 ∧
    forgedResp.answer ≠ 4 ∧
    qqvNaive fin16ExplicitKVC 3 (1 / 2) 15 forgedResp
      (commitBuckets fin16ExplicitKVC example2Q) = true := by
  refine ⟨?_, by decide, ?_⟩
  · simp only [quantileQuery_eq_map, findQuantile_example2_half, Option.map_some]; decide
  · rw [qqvNaive, commitBuckets, postOrderBuckets, postOrder_eight]
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, decide_eq_true_eq]
    refine ⟨by norm_num, by norm_num, by decide, by decide⟩

/-- **Omit-Left Attack Still Succeeds Under Additive `KVC-Inc`** (`## Formalization Notes`):
under an additive increment-only KVC (where `insert c k 0 = c`, as in `KVC-Inc`, L800),
even full `QQV` (`alg:verifyQuantileQueryComplexity`, inserting `(i, 0)` for all empty nodes
before `b`) still accepts the exact same omit-left forgery `(m = 6, cb = [(11,6),(6,2)])` on
`example2Q` (`6 ≠ 4`). -/
theorem omit_left_attack_breaks_additive_qqv :
    let forgedResp : AQQResponse Fin16AddComm :=
      ⟨6, [(11, 6), (6, 2)], fin16AdditiveKVC.commit [(10, 4), (7, 2), (1, 1)]⟩
    quantileQuery 3 example2Q (1 / 2) = some 4 ∧
    forgedResp.answer ≠ 4 ∧
    qqv fin16AdditiveKVC 3 (1 / 2) 15 forgedResp
      (commitBuckets fin16AdditiveKVC example2Q) = true := by
  have hpo : postOrder (2 ^ 3) = [8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1] :=
    postOrder_eight
  refine ⟨?_, by decide, ?_⟩
  · simp only [quantileQuery_eq_map, findQuantile_example2_half, Option.map_some]; decide
  · rw [qqv, commitBuckets, postOrderBuckets, hpo, postOrder_eight]
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, decide_eq_true_eq]
    refine ⟨by norm_num [prefixThrough_cons, lookupCount],
      by norm_num [prefixThrough_cons, lookupCount], by decide, by decide⟩

/-- **Boundary Case `q = 0` in Literal `QQV`** (`## Formalization Notes`, L821 vs L901):
at `q = 0`, the literal inequality `count - last.cnt < q · n` evaluates `0 < 0` (false), so
`qqv` rejects even the honest `aqq` response on `example2Q` (whereas `qqvFull` accepts it). -/
theorem qqv_rejects_q_zero :
    (∀ resp, aqq fin16AdditiveKVC 3 example2Q 0 = some resp →
      qqv fin16AdditiveKVC 3 0 15 resp (commitBuckets fin16AdditiveKVC example2Q) = false) ∧
    (∃ resp, aqqFull fin16ExplicitKVC 3 example2Q 0 = some resp ∧
      qqvFull fin16ExplicitKVC 3 0 15 resp
        (commitFullTree fin16ExplicitKVC example2Q) = true) := by
  have hpo : postOrder (2 ^ 3) = [8, 9, 4, 10, 11, 5, 2, 12, 13, 6, 14, 15, 7, 3, 1] :=
    postOrder_eight
  constructor
  · intro resp hresp
    have h1 : aqq fin16AdditiveKVC 3 example2Q 0 =
        some ⟨3, [(10, 4)], fin16AdditiveKVC.commit [(11, 6), (6, 2), (7, 2), (1, 1)]⟩ := by
      rw [aqq, findQuantile_example2_zero]
      simp only [hpo]
      rfl
    rw [h1] at hresp
    have hEq := Option.some.inj hresp.symm
    subst hEq
    rw [qqv, commitBuckets, postOrderBuckets, hpo, postOrder_eight]
    simp only [List.getLast?_singleton, decide_eq_false_iff_not]
    intro hcond
    have hlt := hcond.2.1
    norm_num [prefixThrough_cons, lookupCount] at hlt
  · refine ⟨⟨3, [(10, 4)],
      fin16ExplicitKVC.commit
        ((suffixAfter 10 (postOrder 8)).map (fun i ↦ (i, example2Q.count i)))⟩,
      ?_, ?_⟩
    · rw [aqqFull, findQuantile_example2_zero]
      simp only [hpo, postOrder_eight]
      rfl
    · rw [qqvFull, commitFullTree, hpo, postOrder_eight]
      simp only [List.getLast?_singleton, decide_eq_true_eq]
      refine ⟨by decide, by decide, by decide,
        by norm_num [prefixThrough_cons, lookupCount],
        Or.inr ⟨by norm_num, by decide⟩, by decide, by decide⟩

/-! ### Section 7.2: Homomorphic KVC Sum and Left-Subtree Verification Speedup -/

/-- **Homomorphic KVC Sum Property** (Section 7.2, L996):
for any additive KVC equipped with commitment addition `cAdd` satisfying
`eval (cAdd c₁ c₂) x = eval c₁ x + eval c₂ x`, committing the q-digest sum `Q₁ + Q₂` equals
the homomorphic sum `cAdd (KVC(Q₁)) (KVC(Q₂))`. -/
theorem additiveKVC_commit_add {σ : ℕ} {Comm : Type*}
    {kvc : KVC ℕ ℕ Comm} {eval : Comm → ℕ → ℕ}
    (hadd : IsAdditiveKVC kvc eval)
    (cAdd : Comm → Comm → Comm)
    (hcAdd : ∀ c₁ c₂ x, eval (cAdd c₁ c₂) x = eval c₁ x + eval c₂ x)
    (q₁ q₂ : QTree σ) :
    commitBuckets kvc (q₁.add q₂) = cAdd (commitBuckets kvc q₁) (commitBuckets kvc q₂) := by
  apply hadd.eval_injective
  funext x
  rw [hcAdd]
  simp only [commitBuckets, postOrderBuckets, KVC.commit_eq_insertAll]
  rw [hadd.eval_insertAll, hadd.eval_insertAll, hadd.eval_insertAll, hadd.eval_init,
    zero_add, zero_add, zero_add,
    sum_filterMap_pos_eq (q₁.add q₂).count x (postOrder σ),
    sum_filterMap_pos_eq q₁.count x (postOrder σ),
    sum_filterMap_pos_eq q₂.count x (postOrder σ)]
  induction postOrder σ with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, QTree.count_add]
    split_ifs <;> omega

/-- **Left-Subtree Precomputation Halves Verifier Insertions** (Section 7.2.1, L1004–1010):
on a q-digest tree over `[1, 2^(h + 1)]` (`σ = 2^(h + 1)`), storing the commitment of the left
subtree (rooted at `2`, size `σ - 1`) guarantees that for every stopping node `b`:
- if `b` lies in the left subtree, `prefixThrough b (postOrder σ)` has length `≤ σ - 1 < σ`;
- if `b` lies in the right subtree or is the root, `prefixThrough b (postOrder σ)` starts with
  the full left subtree followed by a remaining prefix of length `≤ σ`.
In both cases, the verifier executes at most `σ` KVC insertions instead of `2σ - 1`. -/
theorem leftSubtree_verification_insertions_le (h b : ℕ) :
    let L := postOrderSubtree (2 ^ (h + 1)) 2
    let R := postOrderSubtree (2 ^ (h + 1)) 3 ++ [1]
    postOrder (2 ^ (h + 1)) = L ++ R ∧
    L.length = 2 ^ (h + 1) - 1 ∧
    R.length = 2 ^ (h + 1) ∧
    ((b ∈ L ∧ (prefixThrough b (postOrder (2 ^ (h + 1)))).length ≤ 2 ^ (h + 1)) ∨
     (b ∉ L ∧ prefixThrough b (postOrder (2 ^ (h + 1))) = L ++ prefixThrough b R ∧
       (prefixThrough b R).length ≤ 2 ^ (h + 1))) := by
  have hpow : 2 ≤ 2 ^ (h + 1) := by
    have : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    rw [pow_succ']; omega
  have h1Int : IsInternal (2 ^ (h + 1)) 1 := isInternal_iff.mpr ⟨le_refl 1, by omega⟩
  have hsplit : postOrder (2 ^ (h + 1)) =
      postOrderSubtree (2 ^ (h + 1)) 2 ++ (postOrderSubtree (2 ^ (h + 1)) 3 ++ [1]) := by
    rw [postOrder_eq_subtree, postOrderSubtree_of_isInternal h1Int]
    simp only [leftChild_eq, rightChild_eq, mul_one, List.append_assoc]
  have hLlen : (postOrderSubtree (2 ^ (h + 1)) 2).length = 2 ^ (h + 1) - 1 := by
    have := length_postOrderSubtree_pow (h := h + 1) h 2 (by omega)
      (by simp) (by simp)
    simpa using this
  have hRlen_sub : (postOrderSubtree (2 ^ (h + 1)) 3).length = 2 ^ (h + 1) - 1 := by
    have := length_postOrderSubtree_pow (h := h + 1) h 3 (by omega)
      (by simp) (by simp)
    simpa using this
  have hRlen : (postOrderSubtree (2 ^ (h + 1)) 3 ++ [1]).length = 2 ^ (h + 1) := by
    rw [List.length_append, List.length_singleton, hRlen_sub]
    omega
  refine ⟨hsplit, hLlen, hRlen, ?_⟩
  by_cases hbL : b ∈ postOrderSubtree (2 ^ (h + 1)) 2
  · left
    refine ⟨hbL, ?_⟩
    rw [hsplit, prefixThrough_append_of_mem_left hbL]
    have := length_prefixThrough_le b (postOrderSubtree (2 ^ (h + 1)) 2)
    omega
  · right
    refine ⟨hbL, ?_, ?_⟩
    · rw [hsplit, prefixThrough_append_of_not_mem_left hbL]
    · exact le_trans (length_prefixThrough_le b _) hRlen.le

end Papers.arxiv_2401_10118
