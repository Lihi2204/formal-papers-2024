module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi
   Rathi, "Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity",
   arXiv:2407.04474, https://arxiv.org/abs/2407.04474. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Optimal Sequence for Matchings (OSM)

This module formalizes the preliminaries (Section 2) of Caragiannis, Mehlhorn, and Rathi,
*Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity* (`arXiv:2407.04474`).

We reuse the canonical strict preference profile `Cslib.GameTheory.RandomAssignment.Profile`,
Pareto-optimal matching predicate `Cslib.GameTheory.RandomAssignment.IsParetoEfficientPerm`,
and deterministic serial dictatorship `Cslib.GameTheory.RandomAssignment.serialDictatorship`
from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2407_04474.RankConsistent`: consistency between edge weights and strict rankings.
* `Papers.arxiv_2407_04474.OSMInstance`: an `n`-agent Optimal Sequence for Matchings instance.
* `Papers.arxiv_2407_04474.matchingWeight`, `IsMaxWeightMatching`, `IsMaxWeightMatchingIn`:
  matching weights and maximum-weight (constrained) matchings.
* `Papers.arxiv_2407_04474.socialWelfare`, `IsWelfareOptimal`: social welfare and welfare
  optimality of action sequences under serial dictatorship.
* `Papers.arxiv_2407_04474.ActionQuery`, `QueryOracle`, `queryItem`, `queryValue`:
  action subsequence queries `Query(i, S)` and their semantics.

## Main results

* `Papers.arxiv_2407_04474.queryItem_prefixSeq_eq_serialDictatorship`: executing the query
  oracle sequentially along an action sequence `π` yields `serialDictatorship G.profile π`.
* `Papers.arxiv_2407_04474.sum_queryValue_prefixSeq_eq_socialWelfare`: summing query values
  along `π` computes `socialWelfare G π`.
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-- A strict preference profile `p` is consistent with edge weights `w` when strictly higher
weights receive strictly better (smaller) ranks: `w i j₂ < w i j₁ → (p i).symm j₁ < (p i).symm j₂`.
-/
@[expose] def RankConsistent {n : ℕ} (w : Fin n → Fin n → ℝ) (p : Profile n) : Prop :=
  ∀ i j₁ j₂ : Fin n, w i j₂ < w i j₁ → (p i).symm j₁ < (p i).symm j₂

lemma RankConsistent.weight_le_of_rank_le {n : ℕ} {w : Fin n → Fin n → ℝ} {p : Profile n}
    (hc : RankConsistent w p) {i j₁ j₂ : Fin n} (hr : (p i).symm j₁ ≤ (p i).symm j₂) :
    w i j₂ ≤ w i j₁ := by
  by_contra hlt
  push Not at hlt
  exact (hc i j₂ j₁ hlt).not_ge hr

lemma RankConsistent.weight_le_of_rank_lt {n : ℕ} {w : Fin n → Fin n → ℝ} {p : Profile n}
    (hc : RankConsistent w p) {i j₁ j₂ : Fin n} (hr : (p i).symm j₁ < (p i).symm j₂) :
    w i j₂ ≤ w i j₁ :=
  hc.weight_le_of_rank_le hr.le

lemma RankConsistent.weight_le_top {n : ℕ} {w : Fin n → Fin n → ℝ} {p : Profile n}
    (hc : RankConsistent w p) (i j : Fin n) (h0 : 0 < n) :
    w i j ≤ w i (p i ⟨0, h0⟩) := by
  apply hc.weight_le_of_rank_le
  rw [Equiv.symm_apply_apply]
  exact Fin.le_def.mpr (Nat.zero_le _)

/-- An `n`-agent Optimal Sequence for Matchings (OSM) instance: a complete bipartite graph
`K_{n,n}` with nonnegative edge weights `weight` and consistent strict agent rankings `profile`. -/
@[ext]
structure OSMInstance (n : ℕ) where
  /-- Agent `i`'s nonnegative valuation for item `j`. -/
  weight : Fin n → Fin n → ℝ
  /-- All edge weights are nonnegative (`w(i, j) ≥ 0`). -/
  weight_nonneg : ∀ i j : Fin n, 0 ≤ weight i j
  /-- Strict preference profile: `(profile i).symm j` is the 0-indexed rank of item `j`
  for agent `i` (`0` is most preferred, `n - 1` is least preferred). -/
  profile : Profile n
  /-- Strict rankings break ties consistently with `weight`. -/
  rank_consistent : RankConsistent weight profile

/-- Each agent's incident edge weights are pairwise distinct (Section 3 assumption). -/
@[expose] def IsDistinctWeights {n : ℕ} (w : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j₁ j₂ : Fin n, w i j₁ = w i j₂ → j₁ = j₂

/-- Total weight `w(M) = ∑ i, w i (M i)` of a perfect matching `M : Equiv.Perm (Fin n)`. -/
@[expose] def matchingWeight {n : ℕ} (w : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, w i (M i)

@[gcongr]
lemma matchingWeight_le_of_le {n : ℕ} {w₁ w₂ : Fin n → Fin n → ℝ} (M : Equiv.Perm (Fin n))
    (hle : ∀ i j : Fin n, w₁ i j ≤ w₂ i j) :
    matchingWeight w₁ M ≤ matchingWeight w₂ M :=
  Finset.sum_le_sum fun i _ => hle i (M i)

lemma matchingWeight_eq_of_eq_on {n : ℕ} {w₁ w₂ : Fin n → Fin n → ℝ} {M : Equiv.Perm (Fin n)}
    (heq : ∀ i : Fin n, w₁ i (M i) = w₂ i (M i)) :
    matchingWeight w₁ M = matchingWeight w₂ M :=
  Finset.sum_congr rfl fun i _ => heq i

/-- Evaluation of `matchingWeight` for `n = 2`. -/
lemma matchingWeight_fin_two (w : Fin 2 → Fin 2 → ℝ) (M : Equiv.Perm (Fin 2)) :
    matchingWeight w M = w 0 (M 0) + w 1 (M 1) :=
  Fin.sum_univ_two fun i => w i (M i)

/-- Evaluation of `matchingWeight` for `n = 3`. -/
lemma matchingWeight_fin_three (w : Fin 3 → Fin 3 → ℝ) (M : Equiv.Perm (Fin 3)) :
    matchingWeight w M = w 0 (M 0) + w 1 (M 1) + w 2 (M 2) :=
  Fin.sum_univ_three fun i => w i (M i)

/-- Upper bound on `matchingWeight` when every matched edge has weight at most `c`. -/
lemma matchingWeight_le_mul_of_le {n : ℕ} {w : Fin n → Fin n → ℝ} {M : Equiv.Perm (Fin n)} {c : ℝ}
    (hle : ∀ i : Fin n, w i (M i) ≤ c) :
    matchingWeight w M ≤ n * c := by
  calc
    ∑ i : Fin n, w i (M i) ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => hle i
    _ = n * c := by simp

/-- Reindexing `matchingWeight` along a permutation of agents. -/
lemma matchingWeight_eq_sum_comp {n : ℕ} (w : Fin n → Fin n → ℝ) (M π : Equiv.Perm (Fin n)) :
    matchingWeight w M = ∑ k : Fin n, w (π k) (M (π k)) :=
  (Equiv.sum_comp π fun i => w i (M i)).symm

/-- A perfect matching `M` is maximum-weight with respect to `w`. -/
@[expose] def IsMaxWeightMatching {n : ℕ} (w : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n)) : Prop :=
  ∀ M' : Equiv.Perm (Fin n), matchingWeight w M' ≤ matchingWeight w M

/-- All edges of the perfect matching `M` lie in the edge set `E`. -/
@[expose] def MatchingIn {n : ℕ} (E : Finset (Fin n × Fin n)) (M : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (i, M i) ∈ E

/-- The edge set `E` contains at least one perfect matching. -/
@[expose] def HasPerfectMatchingIn {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ M : Equiv.Perm (Fin n), MatchingIn E M

/-- `M` is a maximum-weight perfect matching among matchings using only edges in `E`. -/
@[expose] def IsMaxWeightMatchingIn {n : ℕ} (w : Fin n → Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (M : Equiv.Perm (Fin n)) : Prop :=
  MatchingIn E M ∧ ∀ M' : Equiv.Perm (Fin n), MatchingIn E M' →
    matchingWeight w M' ≤ matchingWeight w M

lemma IsMaxWeightMatchingIn.matchingIn {n : ℕ} {w : Fin n → Fin n → ℝ}
    {E : Finset (Fin n × Fin n)} {M : Equiv.Perm (Fin n)} (h : IsMaxWeightMatchingIn w E M) :
    MatchingIn E M := h.1

lemma IsMaxWeightMatchingIn.le_of_matchingIn {n : ℕ} {w : Fin n → Fin n → ℝ}
    {E : Finset (Fin n × Fin n)} {M M' : Equiv.Perm (Fin n)} (h : IsMaxWeightMatchingIn w E M)
    (hM' : MatchingIn E M') : matchingWeight w M' ≤ matchingWeight w M :=
  h.2 M' hM'

lemma IsMaxWeightMatching.le_of_matching {n : ℕ} {w : Fin n → Fin n → ℝ}
    {M : Equiv.Perm (Fin n)} (h : IsMaxWeightMatching w M) (M' : Equiv.Perm (Fin n)) :
    matchingWeight w M' ≤ matchingWeight w M :=
  h M'

/-- Social welfare `SW(π; G) = w(M(π; G))` of an action sequence `π` in instance `G`, where
`M(π; G) = serialDictatorship G.profile π`. -/
@[expose] noncomputable def socialWelfare {n : ℕ} (G : OSMInstance n)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  matchingWeight G.weight (serialDictatorship G.profile π)

/-- If action sequence `π` induces matching `M` under `G.profile`, then `SW(π; G) = w(M)`. -/
lemma socialWelfare_eq_matchingWeight_of_sd {n : ℕ} {G : OSMInstance n} {π M : Equiv.Perm (Fin n)}
    (hsd : serialDictatorship G.profile π = M) :
    socialWelfare G π = matchingWeight G.weight M := by
  unfold socialWelfare
  rw [hsd]

/-- Evaluation of `socialWelfare` for `n = 2`. -/
lemma socialWelfare_fin_two (G : OSMInstance 2) (π : Equiv.Perm (Fin 2)) :
    socialWelfare G π =
      G.weight 0 (serialDictatorship G.profile π 0) +
        G.weight 1 (serialDictatorship G.profile π 1) :=
  matchingWeight_fin_two G.weight (serialDictatorship G.profile π)

/-- Evaluation of `socialWelfare` for `n = 3`. -/
lemma socialWelfare_fin_three (G : OSMInstance 3) (π : Equiv.Perm (Fin 3)) :
    socialWelfare G π =
      G.weight 0 (serialDictatorship G.profile π 0) +
        G.weight 1 (serialDictatorship G.profile π 1) +
        G.weight 2 (serialDictatorship G.profile π 2) :=
  matchingWeight_fin_three G.weight (serialDictatorship G.profile π)

/-- Reindexing `socialWelfare G π` in the order agents act under `π` for `n = 3`. -/
lemma socialWelfare_fin_three_comp (G : OSMInstance 3) (π : Equiv.Perm (Fin 3)) :
    socialWelfare G π =
      G.weight (π 0) (serialDictatorship G.profile π (π 0)) +
        G.weight (π 1) (serialDictatorship G.profile π (π 1)) +
        G.weight (π 2) (serialDictatorship G.profile π (π 2)) := by
  change matchingWeight G.weight (serialDictatorship G.profile π) = _
  rw [matchingWeight_eq_sum_comp _ _ π, Fin.sum_univ_three]

/-- An action sequence `π` is welfare-optimal in `G` if it maximizes `socialWelfare G` over all
action sequences. -/
@[expose] def IsWelfareOptimal {n : ℕ} (G : OSMInstance n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), socialWelfare G σ ≤ socialWelfare G π

/-- Any action sequence inducing a maximum-weight matching in `G` is welfare-optimal in `G`. -/
lemma isWelfareOptimal_of_isMaxWeightMatching_sd {n : ℕ} {G : OSMInstance n}
    {π : Equiv.Perm (Fin n)}
    (hmax : IsMaxWeightMatching G.weight (serialDictatorship G.profile π)) :
    IsWelfareOptimal G π :=
  fun σ => hmax (serialDictatorship G.profile σ)

/-- A valid action sequence query `(i, S)` with `i ∈ [n]` and `S ∈ S_{-i}` (a duplicate-free
sequence of agents not containing `i`). -/
@[ext]
structure ActionQuery (n : ℕ) where
  /-- The queried agent `i`. -/
  agent : Fin n
  /-- The sequence of agents acting immediately before `agent`. -/
  subseq : List (Fin n)
  /-- Agents appear at most once in `subseq`. -/
  nodup : subseq.Nodup
  /-- The queried agent does not appear in `subseq`. -/
  not_mem : agent ∉ subseq

instance instDecidableEqActionQuery (n : ℕ) : DecidableEq (ActionQuery n) := fun a b =>
  if h1 : a.agent = b.agent then
    if h2 : a.subseq = b.subseq then
      isTrue (ActionQuery.ext h1 h2)
    else
      isFalse fun h => h2 (congrArg ActionQuery.subseq h)
  else
    isFalse fun h => h1 (congrArg ActionQuery.agent h)

/-- An oracle answering `Query(i, S)` with `(v, t)` where `t` is the item picked by `i` after `S`
and `v` is `i`'s value for `t`. -/
abbrev QueryOracle (n : ℕ) : Type := ActionQuery n → ℝ × Fin n

private lemma exists_avail_rank {n : ℕ} (π : Equiv.Perm (Fin n)) (taken : Finset (Fin n))
    (hcard : taken.card < n) :
    (Finset.univ.filter fun r : Fin n => π r ∉ taken).Nonempty := by
  have hsub : (Finset.univ \ taken).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hinter : taken ∩ Finset.univ = taken := Finset.inter_univ taken
    rw [hinter, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨o, ho⟩ := hsub
  rw [Finset.mem_sdiff] at ho
  exact ⟨π.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ho.2⟩⟩

/-- Agent `i`'s most preferred available item outside `taken` under strict profile `p`. -/
def bestAvailItem {n : ℕ} (p : Profile n) (i : Fin n) (taken : Finset (Fin n))
    (hcard : taken.card < n) : Fin n :=
  p i ((Finset.univ.filter fun r : Fin n => p i r ∉ taken).min'
    (exists_avail_rank (p i) taken hcard))

lemma bestAvailItem_not_mem {n : ℕ} (p : Profile n) (i : Fin n) (taken : Finset (Fin n))
    (hcard : taken.card < n) : bestAvailItem p i taken hcard ∉ taken := by
  unfold bestAvailItem
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun r : Fin n => p i r ∉ taken)
      (exists_avail_rank (p i) taken hcard))).2

lemma bestAvailItem_rank_le {n : ℕ} (p : Profile n) (i : Fin n) (taken : Finset (Fin n))
    (hcard : taken.card < n) {o : Fin n} (ho : o ∉ taken) :
    (p i).symm (bestAvailItem p i taken hcard) ≤ (p i).symm o := by
  unfold bestAvailItem
  rw [Equiv.symm_apply_apply]
  refine Finset.min'_le _ ((p i).symm o) ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by simpa using ho⟩

lemma bestAvailItem_eq_of_rank_le {n : ℕ} (p : Profile n) (i : Fin n) (taken : Finset (Fin n))
    (hcard : taken.card < n) {x : Fin n} (hx : x ∉ taken)
    (hmin : ∀ o : Fin n, o ∉ taken → (p i).symm x ≤ (p i).symm o) :
    bestAvailItem p i taken hcard = x := by
  apply (p i).symm.injective
  exact le_antisymm (bestAvailItem_rank_le p i taken hcard hx)
    (hmin _ (bestAvailItem_not_mem p i taken hcard))

lemma bestAvailItem_empty {n : ℕ} (p : Profile n) (i : Fin n) (h0 : 0 < n) :
    bestAvailItem p i ∅ (by simpa using h0) = p i ⟨0, h0⟩ := by
  apply bestAvailItem_eq_of_rank_le
  · simp
  · intro o _
    rw [Equiv.symm_apply_apply]
    exact Fin.le_def.mpr (Nat.zero_le _)

/-- Items picked when agents in `S` act sequentially starting with `taken` already claimed. -/
private def pickedFrom {n : ℕ} (p : Profile n) :
    (taken : Finset (Fin n)) → (S : List (Fin n)) → S.Nodup →
      taken.card + S.length ≤ n → Finset (Fin n)
  | taken, [], _, _ => taken
  | taken, a :: rest, hnd, hcard =>
    let o := bestAvailItem p a taken (by simp only [List.length_cons] at hcard; omega)
    have hcard' : (insert o taken).card + rest.length ≤ n := by
      rw [Finset.card_insert_of_notMem (bestAvailItem_not_mem p a taken _)]
      simp only [List.length_cons] at hcard
      omega
    pickedFrom p (insert o taken) rest hnd.of_cons hcard'

private lemma pickedFrom_card {n : ℕ} (p : Profile n) (taken : Finset (Fin n))
    (S : List (Fin n)) (hnd : S.Nodup) (hcard : taken.card + S.length ≤ n) :
    (pickedFrom p taken S hnd hcard).card = taken.card + S.length := by
  induction S generalizing taken with
  | nil => simp [pickedFrom]
  | cons a rest ih =>
    simp only [pickedFrom]
    rw [ih (insert _ taken) hnd.of_cons _]
    rw [Finset.card_insert_of_notMem (bestAvailItem_not_mem p a taken _)]
    simp only [List.length_cons]
    omega

private lemma pickedFrom_append_singleton {n : ℕ} (p : Profile n) (taken : Finset (Fin n))
    (S : List (Fin n)) (a : Fin n) (hnd : (S ++ [a]).Nodup)
    (hcard : taken.card + (S ++ [a]).length ≤ n) :
    pickedFrom p taken (S ++ [a]) hnd hcard =
      insert
        (bestAvailItem p a
          (pickedFrom p taken S (List.nodup_append.mp hnd).1 (by simp at hcard; omega))
          (by rw [pickedFrom_card]; simp at hcard; omega))
        (pickedFrom p taken S (List.nodup_append.mp hnd).1 (by simp at hcard; omega)) := by
  induction S generalizing taken with
  | nil =>
    simp [pickedFrom]
  | cons b rest ih =>
    simp only [List.cons_append, pickedFrom]
    exact ih (insert _ taken) hnd.of_cons _

private lemma nodup_length_le {n : ℕ} {S : List (Fin n)} (hnd : S.Nodup) : S.length ≤ n := by
  simpa using hnd.length_le_card

private lemma nodup_length_lt_of_not_mem {n : ℕ} {S : List (Fin n)} {i : Fin n}
    (hnd : S.Nodup) (hni : i ∉ S) : S.length < n := by
  have hcons : (i :: S).Nodup := List.nodup_cons.mpr ⟨hni, hnd⟩
  have hle := nodup_length_le hcons
  simp only [List.length_cons] at hle
  omega

/-- Set `μ(S)` of items picked when the agents in action subsequence `S` act sequentially. -/
def subseqPicked {n : ℕ} (p : Profile n) (S : List (Fin n)) (hnd : S.Nodup) : Finset (Fin n) :=
  pickedFrom p ∅ S hnd (by simpa using nodup_length_le hnd)

lemma subseqPicked_nil {n : ℕ} (p : Profile n) :
    subseqPicked p [] List.nodup_nil = ∅ := by rfl

lemma subseqPicked_card {n : ℕ} (p : Profile n) (S : List (Fin n)) (hnd : S.Nodup) :
    (subseqPicked p S hnd).card = S.length := by
  unfold subseqPicked
  rw [pickedFrom_card]
  simp

lemma subseqPicked_append_singleton {n : ℕ} (p : Profile n) (S : List (Fin n)) (a : Fin n)
    (hnd : (S ++ [a]).Nodup) :
    subseqPicked p (S ++ [a]) hnd =
      insert
        (bestAvailItem p a (subseqPicked p S (List.nodup_append.mp hnd).1)
          (by
            rw [subseqPicked_card]
            have hle := nodup_length_le hnd
            simp at hle
            omega))
        (subseqPicked p S (List.nodup_append.mp hnd).1) :=
  pickedFrom_append_singleton p ∅ S a hnd _

/-- The item `μ_i(S)` picked by agent `i` when acting immediately after `S`. -/
def queryItem {n : ℕ} (p : Profile n) (q : ActionQuery n) : Fin n :=
  bestAvailItem p q.agent (subseqPicked p q.subseq q.nodup)
    (by rw [subseqPicked_card]; exact nodup_length_lt_of_not_mem q.nodup q.not_mem)

lemma queryItem_not_mem_subseqPicked {n : ℕ} (p : Profile n) (q : ActionQuery n) :
    queryItem p q ∉ subseqPicked p q.subseq q.nodup :=
  bestAvailItem_not_mem _ _ _ _

lemma queryItem_rank_le {n : ℕ} (p : Profile n) (q : ActionQuery n) {o : Fin n}
    (ho : o ∉ subseqPicked p q.subseq q.nodup) :
    (p q.agent).symm (queryItem p q) ≤ (p q.agent).symm o :=
  bestAvailItem_rank_le _ _ _ _ ho

lemma queryItem_eq_of_rank_le {n : ℕ} (p : Profile n) (q : ActionQuery n) {x : Fin n}
    (hx : x ∉ subseqPicked p q.subseq q.nodup)
    (hmin : ∀ o : Fin n, o ∉ subseqPicked p q.subseq q.nodup →
      (p q.agent).symm x ≤ (p q.agent).symm o) :
    queryItem p q = x :=
  bestAvailItem_eq_of_rank_le _ _ _ _ hx hmin

/-- The empty-subsequence query `(i, ∅)` asking agent `i` for her top item. -/
@[expose] def emptyQuery {n : ℕ} (i : Fin n) : ActionQuery n where
  agent := i
  subseq := []
  nodup := List.nodup_nil
  not_mem := List.not_mem_nil

@[simp]
lemma emptyQuery_agent {n : ℕ} (i : Fin n) : (emptyQuery i).agent = i := rfl

@[simp]
lemma emptyQuery_subseq {n : ℕ} (i : Fin n) : (emptyQuery i).subseq = [] := rfl

lemma queryItem_emptyQuery {n : ℕ} (p : Profile n) (i : Fin n) :
    queryItem p (emptyQuery i) = p i ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩ :=
  bestAvailItem_empty p i (Fin.pos i)

/-- The value `v_i(S) = w(i, μ_i(S))` obtained by agent `i` after subsequence `S`. -/
def queryValue {n : ℕ} (G : OSMInstance n) (q : ActionQuery n) : ℝ :=
  G.weight q.agent (queryItem G.profile q)

lemma queryValue_eq {n : ℕ} (G : OSMInstance n) (q : ActionQuery n) :
    queryValue G q = G.weight q.agent (queryItem G.profile q) := by rfl

lemma queryValue_emptyQuery_ge {n : ℕ} (G : OSMInstance n) (i j : Fin n) :
    G.weight i j ≤ queryValue G (emptyQuery i) := by
  unfold queryValue
  rw [emptyQuery_agent, queryItem_emptyQuery]
  exact G.rank_consistent.weight_le_top i j (Fin.pos i)

/-- The true query oracle `Query(i, S) = (v_i(S), μ_i(S))` of an OSM instance `G`. -/
def OSMInstance.queryOracle {n : ℕ} (G : OSMInstance n) : QueryOracle n :=
  fun q => (queryValue G q, queryItem G.profile q)

lemma OSMInstance.queryOracle_apply {n : ℕ} (G : OSMInstance n) (q : ActionQuery n) :
    G.queryOracle q = (queryValue G q, queryItem G.profile q) := by rfl

lemma OSMInstance.queryOracle_fst {n : ℕ} (G : OSMInstance n) (q : ActionQuery n) :
    (G.queryOracle q).1 = queryValue G q := by rfl

lemma OSMInstance.queryOracle_snd {n : ℕ} (G : OSMInstance n) (q : ActionQuery n) :
    (G.queryOracle q).2 = queryItem G.profile q := by rfl

/-- The prefix action subsequence `π|_k = (π(0), …, π(k - 1))` of length `k ≤ n`. -/
def prefixList {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : List (Fin n) :=
  ((List.finRange n).take k).map π

lemma prefixList_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (prefixList π k).Nodup := by
  unfold prefixList
  exact List.Nodup.map π.injective ((List.nodup_finRange n).take)

lemma prefixList_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    prefixList π 0 = [] := by
  simp [prefixList]

lemma prefixList_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    prefixList π (k + 1) = prefixList π k ++ [π ⟨k, hk⟩] := by
  unfold prefixList
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]
    simp
  rw [htake, List.map_append]
  rfl

lemma not_mem_prefixList {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    π k ∉ prefixList π k.val := by
  unfold prefixList
  rw [List.mem_map]
  rintro ⟨x, hx, hpx⟩
  have hlt : x.val < k.val := by
    rw [List.mem_iff_getElem] at hx
    obtain ⟨m, hm, hget⟩ := hx
    rw [List.getElem_take, List.getElem_finRange] at hget
    rw [List.length_take, List.length_finRange] at hm
    have hv : m = x.val := congrArg Fin.val hget
    omega
  have hxk : x = k := π.injective hpx
  subst hxk
  exact lt_irrefl _ hlt

/-- The query `(π(k), π|_k)` for the `k`-th agent in action sequence `π`. -/
@[expose] def prefixQuery {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) : ActionQuery n where
  agent := π k
  subseq := prefixList π k.val
  nodup := prefixList_nodup π k.val
  not_mem := not_mem_prefixList π k

@[simp]
lemma prefixQuery_agent {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (prefixQuery π k).agent = π k := rfl

@[simp]
lemma prefixQuery_subseq {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (prefixQuery π k).subseq = prefixList π k.val := rfl

/-- The Phase-2 query `(i, O_{i-1})` where agents `0, …, i - 1` act before agent `i`. -/
@[expose] def orderedQuery {n : ℕ} (i : Fin n) : ActionQuery n :=
  prefixQuery (Equiv.refl (Fin n)) i

@[simp]
lemma orderedQuery_agent {n : ℕ} (i : Fin n) : (orderedQuery i).agent = i := rfl

lemma subseqPicked_prefixList_eq_image {n : ℕ} (p : Profile n) (π : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) :
    subseqPicked p (prefixList π k) (prefixList_nodup π k) =
      (Finset.univ.filter fun s : Fin n => s.val < k).image
        (fun s => serialDictatorship p π (π s)) := by
  induction k with
  | zero =>
    simp [prefixList_zero, subseqPicked_nil]
  | succ k ih =>
    have hlt : k < n := by omega
    have hprev := ih (by omega)
    have hnext_eq :
        bestAvailItem p (π ⟨k, hlt⟩)
          (subseqPicked p (prefixList π k) (prefixList_nodup π k))
          (by rw [subseqPicked_card]; simp [prefixList, hlt.le]; omega) =
        serialDictatorship p π (π ⟨k, hlt⟩) := by
      apply bestAvailItem_eq_of_rank_le
      · rw [hprev, Finset.mem_image]
        rintro ⟨s, hs, heq⟩
        rw [Finset.mem_filter] at hs
        have hsk : s = ⟨k, hlt⟩ := π.injective ((serialDictatorship p π).injective heq)
        have : s.val = k := congrArg Fin.val hsk
        omega
      · intro o ho
        by_contra hlt_rank
        push Not at hlt_rank
        obtain ⟨j, hjlt, hjo⟩ := serialDictatorship_taken_before p π hlt_rank
        rw [Equiv.symm_apply_apply] at hjlt
        apply ho
        rw [hprev, Finset.mem_image]
        refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, ?_⟩
        simpa using hjo
    have happend :
        subseqPicked p (prefixList π (k + 1)) (prefixList_nodup π (k + 1)) =
          insert (serialDictatorship p π (π ⟨k, hlt⟩))
            (subseqPicked p (prefixList π k) (prefixList_nodup π k)) := by
      have hsub : subseqPicked p (prefixList π (k + 1)) (prefixList_nodup π (k + 1)) =
          subseqPicked p (prefixList π k ++ [π ⟨k, hlt⟩])
            (by rw [← prefixList_succ π k hlt]; exact prefixList_nodup π (k + 1)) := by
        congr 1
        exact prefixList_succ π k hlt
      rw [hsub, subseqPicked_append_singleton]
      simp only [hnext_eq]
    rw [happend, hprev]
    ext o
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨⟨k, hlt⟩, Nat.lt_succ_self k, rfl⟩
      · exact ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hsk | hsk
      · exact Or.inr ⟨s, hsk, rfl⟩
      · left; congr 2; exact Fin.ext hsk

lemma prefixQuery_zero {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    prefixQuery π 0 = emptyQuery (π 0) :=
  ActionQuery.ext rfl (prefixList_zero π)

/-- The initial ordered query `orderedQuery 0` is the empty query for agent `0`. -/
lemma orderedQuery_zero {n : ℕ} :
    orderedQuery (0 : Fin (n + 1)) = emptyQuery 0 :=
  prefixQuery_zero (Equiv.refl (Fin (n + 1)))

lemma subseqPicked_prefixQuery_eq_image {n : ℕ} (p : Profile n) (π : Equiv.Perm (Fin n))
    (k : Fin n) :
    subseqPicked p (prefixQuery π k).subseq (prefixQuery π k).nodup =
      (Finset.univ.filter fun s : Fin n => s.val < k.val).image
        (fun s => serialDictatorship p π (π s)) :=
  subseqPicked_prefixList_eq_image p π k.val k.isLt.le

/-- Executing the query oracle sequentially along an action sequence `π` yields the exact same
assignment as `Cslib.GameTheory.RandomAssignment.serialDictatorship`. -/
theorem queryItem_prefixQuery_eq_serialDictatorship {n : ℕ} (p : Profile n)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    queryItem p (prefixQuery π k) = serialDictatorship p π (π k) := by
  apply queryItem_eq_of_rank_le
  · change serialDictatorship p π (π k) ∉ subseqPicked p (prefixList π k.val) _
    rw [subseqPicked_prefixList_eq_image p π k.val k.isLt.le, Finset.mem_image]
    rintro ⟨s, hs, heq⟩
    rw [Finset.mem_filter] at hs
    have hsk : s = k := π.injective ((serialDictatorship p π).injective heq)
    have : s.val = k.val := congrArg Fin.val hsk
    omega
  · intro o ho
    rw [prefixQuery_agent]
    by_contra hlt_rank
    push Not at hlt_rank
    obtain ⟨j, hjlt, hjo⟩ := serialDictatorship_taken_before p π hlt_rank
    rw [Equiv.symm_apply_apply] at hjlt
    apply ho
    change o ∈ subseqPicked p (prefixList π k.val) _
    rw [subseqPicked_prefixList_eq_image p π k.val k.isLt.le, Finset.mem_image]
    refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, ?_⟩
    simpa using hjo

/-- The ordered query `orderedQuery i` returns agent `i`'s item under the identity serial
dictatorship. -/
lemma queryItem_orderedQuery_eq_serialDictatorship {n : ℕ} (p : Profile n) (i : Fin n) :
    queryItem p (orderedQuery i) = serialDictatorship p (Equiv.refl (Fin n)) i :=
  queryItem_prefixQuery_eq_serialDictatorship p (Equiv.refl (Fin n)) i

/-- Summing the query values along action sequence `π` yields `socialWelfare G π`. -/
theorem sum_queryValue_prefixQuery_eq_socialWelfare {n : ℕ} (G : OSMInstance n)
    (π : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, queryValue G (prefixQuery π k) = socialWelfare G π := by
  unfold socialWelfare matchingWeight queryValue
  have hcongr :
      ∑ k : Fin n, G.weight (prefixQuery π k).agent (queryItem G.profile (prefixQuery π k)) =
        ∑ k : Fin n, G.weight (π k) (serialDictatorship G.profile π (π k)) :=
    Finset.sum_congr rfl fun k _ => by
      rw [prefixQuery_agent, queryItem_prefixQuery_eq_serialDictatorship]
  rw [hcongr]
  exact Equiv.sum_comp π (fun i => G.weight i (serialDictatorship G.profile π i))

end Papers.arxiv_2407_04474
