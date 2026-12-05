module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2407_08392.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered Bad-Chain Partitions and Optimal Tour Decomposition (`arXiv:2407.08392`)

Formalizes the ordered `t`-partition enumeration of Step 2 of Algorithm 1, Equation (1)
splitting the cost of the bad cycle `C`, and the alternating decomposition of an optimal TSP
tour into bad chains `q_1^{opt}, ..., q_{t^{opt}}^{opt}` and good-internal paths
`p_1^{opt}, ..., p_{t^{opt}}^{opt}` (`arXiv:2407.08392`, Section 3).

## Main definitions

* `Papers.arxiv_2407_08392.orderedPartitions`: all ordered partitions of a list into nonempty
  contiguous chains.
* `Papers.arxiv_2407_08392.chainRoots`, `Papers.arxiv_2407_08392.badCycleEdges`,
  `Papers.arxiv_2407_08392.chainClosingEdges`, `Papers.arxiv_2407_08392.chainCost`.
* `Papers.arxiv_2407_08392.TourDecomp`: alternating bad-chain / good-path decomposition of
  a TSP tour.

## Main results

* `length_orderedPartitions`, `mem_orderedPartitions_iff`: exact count `2^(m - 1)` and
  completeness of `orderedPartitions`.
* `edgeListCost_badCycleEdges_eq`: Equation (1), `c(C) = ∑ c(q_i) + ∑ c(b_e(q_i), b_s(q_{i+1}))`.
* `TourDecomp.tourCost_eq_sum`: `c(OPT) = ∑ c(q_i^{opt}) + ∑ c(p_i^{opt})`.
* `exists_tourDecomp`: every TSP tour on a graph with nonempty `V^b` and `V^g` admits a
  `TourDecomp`.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean.Euler

/-! ### Ordered `t`-partitions of bad-vertex permutations (Step 2) -/

/-- All ordered partitions of a list into nonempty contiguous chains (bad chains `Q`). -/
@[expose] def orderedPartitions {α : Type*} : List α → List (List (List α))
  | [] => [[]]
  | [x] => [[[x]]]
  | x :: y :: rest =>
    let ps := orderedPartitions (y :: rest)
    ps.map (fun p => [x] :: p) ++
      ps.map (fun p => match p with | [] => [[x]] | c :: cs => (x :: c) :: cs)

/-- Exact count of ordered partitions of a nonempty list: `2 ^ (L.length - 1)`. -/
theorem length_orderedPartitions {α : Type*} {L : List α} (hL : L ≠ []) :
    (orderedPartitions L).length = 2 ^ (L.length - 1) := by
  induction L with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil => simp [orderedPartitions]
    | cons y rest' =>
      have ih' := ih (List.cons_ne_nil y rest')
      simp only [orderedPartitions, List.length_append, List.length_map, ih',
        List.length_cons, Nat.add_sub_cancel]
      rw [Nat.pow_succ]
      omega

/-- Soundness and completeness of `orderedPartitions` for nonempty lists. -/
theorem mem_orderedPartitions_iff {α : Type*} {L : List α} (hL : L ≠ [])
    {Q : List (List α)} :
    Q ∈ orderedPartitions L ↔ Q ≠ [] ∧ (∀ q ∈ Q, q ≠ []) ∧ Q.flatten = L := by
  induction L generalizing Q with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [orderedPartitions, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hQne, hqne, hflat⟩
        cases Q with
        | nil => contradiction
        | cons c cs =>
          have hcne := hqne c List.mem_cons_self
          cases c with
          | nil => contradiction
          | cons a c' =>
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            rcases hflat with ⟨rfl, hflat'⟩
            rcases List.append_eq_nil_iff.mp hflat' with ⟨rfl, hcs⟩
            cases cs with
            | nil => rfl
            | cons d ds =>
              have hdne := hqne d (List.mem_cons_of_mem _ List.mem_cons_self)
              simp only [List.flatten_cons, List.append_eq_nil_iff] at hcs
              exact absurd hcs.1 hdne
    | cons y rest' =>
      have ih' := fun Q' => ih (List.cons_ne_nil y rest') (Q := Q')
      simp only [orderedPartitions, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · obtain ⟨hpne, hqne, hflat⟩ := (ih' p).mp hp
          refine ⟨List.cons_ne_nil _ _, ?_, by simp [hflat]⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.cons_ne_nil _ _
          · exact hqne q hq'
        · obtain ⟨hpne, hqne, hflat⟩ := (ih' p).mp hp
          cases p with
          | nil => contradiction
          | cons c cs =>
            refine ⟨List.cons_ne_nil _ _, ?_, by simpa using hflat⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact List.cons_ne_nil _ _
            · exact hqne q (List.mem_cons_of_mem c hq')
      · rintro ⟨hQne, hqne, hflat⟩
        cases Q with
        | nil => contradiction
        | cons c cs =>
          have hcne := hqne c List.mem_cons_self
          cases c with
          | nil => contradiction
          | cons a c' =>
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            rcases hflat with ⟨rfl, hflat'⟩
            cases c' with
            | nil =>
              left
              refine ⟨cs, (ih' cs).mpr ⟨?_, ?_, by simpa using hflat'⟩, rfl⟩
              · intro hcs; rw [hcs] at hflat'; simp at hflat'
              · exact fun q hq => hqne q (List.mem_cons_of_mem _ hq)
            | cons b c'' =>
              right
              refine ⟨(b :: c'') :: cs,
                (ih' ((b :: c'') :: cs)).mpr ⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl⟩
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact List.cons_ne_nil _ _
                · exact hqne q (List.mem_cons_of_mem _ hq')
              · simpa using hflat'

/-- The ending vertices `{b_e(q_i) | i ∈ [t]}` of a list of nonempty bad chains `Q`. -/
@[expose] def chainRoots {α : Type*} (Q : List (List α)) : List α :=
  Q.filterMap List.getLast?

/-- The bad cycle `C` formed in Step 2(a) of Algorithm 1 from an ordered partition `Q`. -/
@[expose] def badCycleEdges {α : Type*} (Q : List (List α)) : List (α × α) :=
  cycleEdges Q.flatten

/-- The closing edges `(b_e(q_i), b_s(q_{i+1}))` connecting consecutive bad chains cyclically. -/
@[expose] def chainClosingEdges {α : Type*} (Q : List (List α)) : List (α × α) :=
  List.zipWith (fun q₁ q₂ =>
    match q₁.getLast?, q₂.head? with
    | some u, some v => some (u, v)
    | _, _ => none) Q (Q.rotate 1) |>.filterMap id

/-- Internal edge cost of a bad chain `q`: `c(q) = ∑ c(b_j, b_{j+1})`. -/
@[expose] def chainCost {α : Type*} (c : α → α → ℝ) (q : List α) : ℝ :=
  edgeListCost c q.consecutivePairs

@[simp] theorem chainRoots_nil {α : Type*} : chainRoots ([] : List (List α)) = [] := rfl

theorem chainRoots_cons_of_getLast?_eq_some {α : Type*} {q : List α} {Q : List (List α)} {u : α}
    (h : q.getLast? = some u) : chainRoots (q :: Q) = u :: chainRoots Q := by
  simp [chainRoots, h]

theorem length_badCycleEdges {α : Type*} (Q : List (List α)) :
    (badCycleEdges Q).length = Q.flatten.length :=
  length_cycleEdges Q.flatten

theorem degree_badCycleEdges_of_nodup {α : Type*} [DecidableEq α] {Q : List (List α)}
    (hnd : Q.flatten.Nodup) (x : α) :
    degree (badCycleEdges Q) x = if x ∈ Q.flatten then 2 else 0 :=
  degree_cycleEdges_of_nodup hnd x

theorem chainRoots_eq_map_getLast {α : Type*} {Q : List (List α)} (hQ : ∀ q ∈ Q, q ≠ []) :
    (chainRoots Q).length = Q.length ∧
      ∀ x, x ∈ chainRoots Q ↔ ∃ q ∈ Q, q.getLast? = some x := by
  constructor
  · induction Q with
    | nil => simp [chainRoots]
    | cons q Q ih =>
      have hqne := hQ q List.mem_cons_self
      have hu : q.getLast? = some (q.getLast hqne) := List.getLast?_eq_some_getLast hqne
      simp only [chainRoots, List.filterMap_cons, hu, List.length_cons]
      exact congrArg (· + 1) (ih fun q' hq' => hQ q' (List.mem_cons_of_mem q hq'))
  · intro x
    simp [chainRoots]

theorem nodup_chainRoots {α : Type*} {Q : List (List α)} (hflat : Q.flatten.Nodup) :
    (chainRoots Q).Nodup := by
  induction Q with
  | nil => simp [chainRoots]
  | cons q Q ih =>
    rw [List.flatten_cons, List.nodup_append] at hflat
    simp only [chainRoots, List.filterMap_cons]
    cases hq : q.getLast? with
    | none => exact ih hflat.2.1
    | some u =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hflat.2.1⟩
      intro hu
      simp only [List.mem_filterMap] at hu
      rcases hu with ⟨q', hq'Q, hq'u⟩
      have hu1 : u ∈ q := List.mem_of_mem_getLast? hq
      have hu2 : u ∈ Q.flatten := List.mem_flatten.mpr ⟨q', hq'Q, List.mem_of_mem_getLast? hq'u⟩
      exact hflat.2.2 u hu1 u hu2 rfl

theorem mem_flatten_of_mem_chainRoots {α : Type*} {Q : List (List α)} {x : α}
    (hx : x ∈ chainRoots Q) : x ∈ Q.flatten := by
  simp only [chainRoots, List.mem_filterMap] at hx
  rcases hx with ⟨q, hq, hqx⟩
  exact List.mem_flatten.mpr ⟨q, hq, List.mem_of_mem_getLast? hqx⟩

private theorem walkCostR_chain_eq {α : Type*} (c : α → α → ℝ) (a b : α) (qa : List α) :
    walkCostR c a qa b =
      chainCost c (a :: qa) + c ((a :: qa).getLast (List.cons_ne_nil a qa)) b := by
  induction qa generalizing a with
  | nil => simp [chainCost]
  | cons d qa' ih =>
    simp only [walkCostR_cons, chainCost, List.consecutivePairs_cons_cons, edgeListCost_cons,
      List.getLast_cons_cons] at ih ⊢
    linarith [ih d]

private def closingPair {α : Type*} (q₁ q₂ : List α) : Option (α × α) :=
  match q₁.getLast?, q₂.head? with
  | some u, some v => some (u, v)
  | _, _ => none

/-- Equation (1) of `arXiv:2407.08392`: the cost of the bad cycle `C` splits into the sum of
internal chain costs `c(q_i)` plus the sum of closing-edge costs `c(b_e(q_i), b_s(q_{i+1}))`. -/
theorem edgeListCost_badCycleEdges_eq {α : Type*} (c : α → α → ℝ) {Q : List (List α)}
    (hQne : Q ≠ []) (hqne : ∀ q ∈ Q, q ≠ []) :
    edgeListCost c (badCycleEdges Q) =
      (Q.map (chainCost c)).sum + edgeListCost c (chainClosingEdges Q) := by
  have haux : ∀ (L : List (List α)) (hd : α) (hLne : L ≠ []) (hne : ∀ q ∈ L, q ≠ []),
      walkCostR c ((L.head hLne).head (hne _ (List.head_mem hLne)))
        L.flatten.tail hd =
      (L.map (chainCost c)).sum +
        edgeListCost c ((List.zipWith closingPair L (L.tail ++ [[hd]])).filterMap id) := by
    intro L hd hLne hne
    induction L with
    | nil => contradiction
    | cons q rest ih =>
      have hq : q ≠ [] := hne q List.mem_cons_self
      obtain ⟨a, qa, rfl⟩ := List.exists_cons_of_ne_nil hq
      cases rest with
      | nil =>
        have hlast : (a :: qa).getLast? = some ((a :: qa).getLast (List.cons_ne_nil a qa)) :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil a qa)
        simp only [List.head_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.tail_cons, List.map_singleton, List.sum_singleton, List.nil_append,
          List.zipWith_cons_cons, List.zipWith_nil_left, closingPair, hlast, List.head?_cons,
          List.filterMap_cons, List.filterMap_nil, id_eq, edgeListCost_cons, edgeListCost_nil,
          add_zero]
        exact walkCostR_chain_eq c a hd qa
      | cons q₂ rest' =>
        have hq₂ : q₂ ≠ [] := hne q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨b, qb, rfl⟩ := List.exists_cons_of_ne_nil hq₂
        have ih' := ih (List.cons_ne_nil _ _)
          (fun q' hq' => hne q' (List.mem_cons_of_mem _ hq'))
        have hlast : (a :: qa).getLast? = some ((a :: qa).getLast (List.cons_ne_nil a qa)) :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil a qa)
        simp only [List.head_cons, List.flatten_cons, List.tail_cons, List.cons_append,
          List.map_cons, List.sum_cons, List.zipWith_cons_cons, closingPair, hlast,
          List.head?_cons, List.filterMap_cons, id_eq, edgeListCost_cons] at ih' ⊢
        rw [walkCostR_append_cons c a qa b (qb ++ rest'.flatten) hd, walkCostR_chain_eq c a b qa,
          ih']
        ring
  cases Q with
  | nil => contradiction
  | cons q₁ rest =>
    have hq₁ : q₁ ≠ [] := hqne q₁ List.mem_cons_self
    obtain ⟨a, qa, rfl⟩ := List.exists_cons_of_ne_nil hq₁
    rw [badCycleEdges, edgeListCost_cycleEdges, List.flatten_cons, List.cons_append,
      tourCost_cons_eq_walkCostR]
    have h := haux ((a :: qa) :: rest) a (List.cons_ne_nil _ _) hqne
    simp only [List.head_cons, List.flatten_cons, List.tail_cons, List.cons_append] at h
    rw [h]
    congr 1
    unfold chainClosingEdges
    have hrot : ((a :: qa) :: rest).rotate 1 = rest ++ [a :: qa] := by
      simp [List.rotate_cons_succ]
    rw [hrot]
    have hgen : ∀ (L₁ L₂ : List (List α)) (x y : List α),
        L₁.length = L₂.length + 1 → x.head? = y.head? →
        List.zipWith closingPair L₁ (L₂ ++ [x]) = List.zipWith closingPair L₁ (L₂ ++ [y]) := by
      intro L₁
      induction L₁ with
      | nil => intro _ _ _ hlen; simp at hlen
      | cons u L₁ ih =>
        intro L₂ x y hlen hhd
        cases L₂ with
        | nil =>
          cases L₁ with
          | nil => simp [closingPair, hhd]
          | cons _ _ => simp at hlen
        | cons v L₂ =>
          simp only [List.cons_append, List.zipWith_cons_cons]
          congr 1
          exact ih L₂ x y (by simpa using hlen) hhd
    have hzip := hgen ((a :: qa) :: rest) rest (a :: qa) [a] (by simp) rfl
    change edgeListCost c
        ((List.zipWith closingPair ((a :: qa) :: rest) (rest ++ [[a]])).filterMap id) =
      edgeListCost c
        ((List.zipWith closingPair ((a :: qa) :: rest) (rest ++ [a :: qa])).filterMap id)
    rw [hzip]

/-! ### Alternating bad-chain / good-path decomposition of an optimal TSP tour -/

/-- Alternating decomposition of a TSP tour `opt` into `t^{opt}` blocks `(q_i^{opt}, gs_i^{opt})`
where each `q_i^{opt}` is a nonempty bad chain, each `gs_i^{opt}` is a nonempty list of good
vertices, and the concatenation `q_1 ++ gs_1 ++ ... ++ q_t ++ gs_t` is a rotation of `opt`
(`arXiv:2407.08392`, Section 3). -/
structure TourDecomp {n : ℕ} (c : Fin n → Fin n → ℝ) (opt : List (Fin n)) where
  /-- Alternating list of `(badChain, goodVertices)` blocks. -/
  blocks : List (List (Fin n) × List (Fin n))
  /-- There is at least one block (`t^{opt} ≥ 1`). -/
  blocks_nonempty : blocks ≠ []
  /-- Every bad chain is nonempty. -/
  bad_nonempty : ∀ p ∈ blocks, p.1 ≠ []
  /-- Every bad chain vertex belongs to `V^b`. -/
  bad_mem : ∀ p ∈ blocks, ∀ v ∈ p.1, v ∈ badVertices c
  /-- Every good-vertex block is nonempty. -/
  good_nonempty : ∀ p ∈ blocks, p.2 ≠ []
  /-- Every good-block vertex belongs to `V^g`. -/
  good_mem : ∀ p ∈ blocks, ∀ v ∈ p.2, v ∈ goodVertices c
  /-- The flattened blocks form a rotation of `opt`. -/
  exists_rotate : ∃ r : ℕ, blocks.flatMap (fun p => p.1 ++ p.2) = opt.rotate r

namespace TourDecomp

variable {n : ℕ} {c : Fin n → Fin n → ℝ} {opt : List (Fin n)}

/-- The ordered `t^{opt}`-partition of bad chains `Q^{opt} = (q_1^{opt}, ..., q_t^{opt})`. -/
@[expose] def badChains (D : TourDecomp c opt) : List (List (Fin n)) :=
  D.blocks.map Prod.fst

/-- The good-internal path `p_i^{opt} = (b_e(q_i^{opt}), gs_i^{opt}, b_s(q_{i+1}^{opt}))` cost
for block `i` (cyclically). -/
@[expose] def goodPathCost (c : Fin n → Fin n → ℝ) (D : TourDecomp c opt)
    (i : Fin D.blocks.length) : ℝ :=
  let b1 := D.blocks[i]
  let hmod : (i.val + 1) % D.blocks.length < D.blocks.length :=
    Nat.mod_lt _ (List.length_pos_of_ne_nil D.blocks_nonempty)
  let b2 := D.blocks[(i.val + 1) % D.blocks.length]'hmod
  walkCostR c (b1.1.getLast (D.bad_nonempty _ (List.getElem_mem _))) b1.2
    (b2.1.head (D.bad_nonempty _ (List.getElem_mem _)))

theorem flatMap_nodup (D : TourDecomp c opt) (hopt : IsTour n opt) :
    (D.blocks.flatMap fun p => p.1 ++ p.2).Nodup := by
  obtain ⟨r, hr⟩ := D.exists_rotate
  rw [hr]
  exact ((List.rotate_perm opt r).trans hopt).nodup_iff.mpr (List.nodup_finRange n)

theorem badChains_flatten_perm (D : TourDecomp c opt) (hopt : IsTour n opt) :
    D.badChains.flatten.Perm (badVertices c).toList := by
  have hflat_perm : (D.blocks.flatMap fun p => p.1 ++ p.2).Perm (List.finRange n) := by
    obtain ⟨r, hr⟩ := D.exists_rotate
    exact hr ▸ (List.rotate_perm opt r).trans hopt
  have hsub : D.badChains.flatten.Sublist (D.blocks.flatMap fun p => p.1 ++ p.2) := by
    unfold badChains
    induction D.blocks with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons]
      exact (List.sublist_append_left p.1 p.2).append ih
  have hnodup : D.badChains.flatten.Nodup :=
    hsub.nodup (hflat_perm.nodup_iff.mpr (List.nodup_finRange n))
  refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr fun v => ?_
  rw [Finset.mem_toList]
  constructor
  · intro hv
    simp only [badChains, List.mem_flatten, List.mem_map] at hv
    rcases hv with ⟨q, ⟨p, hp, rfl⟩, hvq⟩
    exact D.bad_mem p hp v hvq
  · intro hv
    have hv_in : v ∈ D.blocks.flatMap fun p => p.1 ++ p.2 :=
      hflat_perm.symm.subset (List.mem_finRange v)
    simp only [List.mem_flatMap, List.mem_append] at hv_in
    rcases hv_in with ⟨p, hp, hv1 | hv2⟩
    · exact List.mem_flatten.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hv1⟩
    · exact absurd hv ((mem_goodVertices_iff c v).mp (D.good_mem p hp v hv2))

theorem badChains_mem_orderedPartitions (D : TourDecomp c opt) :
    D.badChains ∈ orderedPartitions D.badChains.flatten := by
  have hne : D.badChains.flatten ≠ [] := by
    cases h : D.blocks with
    | nil => exact absurd h D.blocks_nonempty
    | cons p rest =>
      have hp := D.bad_nonempty p (h ▸ List.mem_cons_self)
      simp only [badChains, h, List.map_cons, List.flatten_cons]
      exact List.append_ne_nil_of_left_ne_nil hp _
  rw [mem_orderedPartitions_iff hne]
  refine ⟨by simp [badChains, D.blocks_nonempty], ?_, rfl⟩
  intro q hq
  simp only [badChains, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  exact D.bad_nonempty p hp

theorem card_blocks_le (D : TourDecomp c opt) (hopt : IsTour n opt) :
    D.blocks.length ≤ (badVertices c).card := by
  have h1 : D.blocks.length ≤ D.badChains.flatten.length := by
    have haux : ∀ L : List (List (Fin n) × List (Fin n)),
        (∀ p ∈ L, p.1 ≠ []) → L.length ≤ (L.map Prod.fst).flatten.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons p rest ih =>
        have hp : 1 ≤ p.1.length := List.length_pos_of_ne_nil (hL p List.mem_cons_self)
        have hih := ih fun q hq => hL q (List.mem_cons_of_mem p hq)
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
        omega
    exact haux D.blocks D.bad_nonempty
  have h2 := (D.badChains_flatten_perm hopt).length_eq
  rw [Finset.length_toList] at h2
  omega

theorem badChains_nonempty (D : TourDecomp c opt) : D.badChains ≠ [] := by
  simp [badChains, D.blocks_nonempty]

theorem badChains_ne_nil_of_mem (D : TourDecomp c opt) {q : List (Fin n)}
    (hq : q ∈ D.badChains) : q ≠ [] := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact D.bad_nonempty p hp

theorem le_goodPathCost_of_walkCostR_le (D : TourDecomp c opt) (i : Fin D.blocks.length)
    (h : ∀ a b, c a b ≤ walkCostR c a D.blocks[i].2 b) :
    let hmod : (i.val + 1) % D.blocks.length < D.blocks.length :=
      Nat.mod_lt _ (List.length_pos_of_ne_nil D.blocks_nonempty)
    c (D.blocks[i].1.getLast (D.bad_nonempty _ (List.getElem_mem _)))
      (D.blocks[(i.val + 1) % D.blocks.length].1.head (D.bad_nonempty _ (List.getElem_mem _))) ≤
      D.goodPathCost c i :=
  h _ _

theorem edgeListCost_chainClosingEdges_eq_sum (c : Fin n → Fin n → ℝ) (D : TourDecomp c opt) :
    edgeListCost c (chainClosingEdges D.badChains) =
      ∑ i : Fin D.blocks.length,
        let hmod : (i.val + 1) % D.blocks.length < D.blocks.length :=
          Nat.mod_lt _ (List.length_pos_of_ne_nil D.blocks_nonempty)
        c (D.blocks[i].1.getLast (D.bad_nonempty _ (List.getElem_mem _)))
          (D.blocks[(i.val + 1) % D.blocks.length].1.head
            (D.bad_nonempty _ (List.getElem_mem _))) := by
  have hQlen : D.badChains.length = D.blocks.length := List.length_map _
  have haux : ∀ (L₁ L₂ : List (List (Fin n))) (hlen : L₁.length = L₂.length)
      (h1 : ∀ q ∈ L₁, q ≠ []) (h2 : ∀ q ∈ L₂, q ≠ []),
      edgeListCost c
        ((List.zipWith (fun q₁ q₂ =>
          match q₁.getLast?, q₂.head? with
          | some u, some v => some (u, v)
          | _, _ => none) L₁ L₂).filterMap id) =
      ∑ i : Fin L₁.length,
        c (L₁[i].getLast (h1 _ (List.getElem_mem _)))
          (L₂[i.val]'(hlen ▸ i.isLt) |>.head (h2 _ (List.getElem_mem _))) := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ hlen _ _
      cases L₂ with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons a L₁ ih =>
      intro L₂ hlen h1 h2
      cases L₂ with
      | nil => simp at hlen
      | cons b L₂ =>
        have ha : a ≠ [] := h1 a List.mem_cons_self
        have hb : b ≠ [] := h2 b List.mem_cons_self
        rw [List.zipWith_cons_cons, List.getLast?_eq_some_getLast ha, List.head?_eq_some_head hb,
          List.filterMap_cons, id_eq, edgeListCost_cons]
        symm
        refine (Fin.sum_univ_succ (n := L₁.length) (f := fun i : Fin (L₁.length + 1) =>
          c ((a :: L₁)[i].getLast (h1 _ (List.getElem_mem _)))
            ((b :: L₂)[i.val]'(hlen ▸ i.isLt) |>.head (h2 _ (List.getElem_mem _))))).trans ?_
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        congr 1
        exact (ih L₂ (by simpa using hlen)
          (fun q hq => h1 q (List.mem_cons_of_mem a hq))
          (fun q hq => h2 q (List.mem_cons_of_mem b hq))).symm
  have hbad1 : ∀ q ∈ D.badChains, q ≠ [] := fun q hq => D.badChains_ne_nil_of_mem hq
  have hbad2 : ∀ q ∈ D.badChains.rotate 1, q ≠ [] := fun q hq =>
    hbad1 q ((List.rotate_perm _ 1).subset hq)
  have haux_app :=
    haux D.badChains (D.badChains.rotate 1) (List.length_rotate _ 1).symm hbad1 hbad2
  trans (∑ i : Fin D.badChains.length,
    c (D.badChains[i].getLast (hbad1 _ (List.getElem_mem _)))
      ((D.badChains.rotate 1)[i.val]'((List.length_rotate _ 1).symm ▸ i.isLt) |>.head
        (hbad2 _ (List.getElem_mem _))))
  · unfold chainClosingEdges
    convert haux_app using 3
    congr 1
    funext q₁ q₂
    cases q₁.getLast? <;> cases q₂.head? <;> rfl
  · refine Finset.sum_equiv (finCongr hQlen) (by simp) fun i _ => ?_
    have hpos : 0 < D.blocks.length := List.length_pos_of_ne_nil D.blocks_nonempty
    have hget1 : D.badChains[i.val] = (D.blocks[(finCongr hQlen) i]).1 := by
      simp [badChains]; rfl
    have hget2 : (D.badChains.rotate 1)[i.val]'(by rw [List.length_rotate]; exact i.isLt) =
        (D.blocks[(i.val + 1) % D.blocks.length]'(Nat.mod_lt _ hpos)).1 := by
      rw [List.getElem_rotate]; simp [badChains]
    have h1 : D.badChains[i.val].getLast (hbad1 _ (List.getElem_mem _)) =
        (D.blocks[(finCongr hQlen) i]).1.getLast (D.bad_nonempty _ (List.getElem_mem _)) := by
      have ha : D.badChains[i.val].getLast? = (D.blocks[(finCongr hQlen) i]).1.getLast? :=
        congrArg List.getLast? hget1
      rw [List.getLast?_eq_some_getLast (hbad1 _ (List.getElem_mem _)),
        List.getLast?_eq_some_getLast
          (D.bad_nonempty (D.blocks[(finCongr hQlen) i]) (List.getElem_mem _))] at ha
      exact Option.some.inj ha
    set j := (((finCongr hQlen) i).val + 1) % D.blocks.length
    have hj : j < D.blocks.length := Nat.mod_lt _ hpos
    have h2 :
        ((D.badChains.rotate 1)[i.val]'(by rw [List.length_rotate]; exact i.isLt)).head
          (hbad2 _ (List.getElem_mem _)) =
        (D.blocks[j]'hj).1.head (D.bad_nonempty _ (List.getElem_mem _)) := by
      have ha :
          ((D.badChains.rotate 1)[i.val]'(by rw [List.length_rotate]; exact i.isLt)).head? =
          (D.blocks[j]'hj).1.head? :=
        congrArg List.head? (by simpa [j] using hget2)
      rw [List.head?_eq_some_head (hbad2 _ (List.getElem_mem _)),
        List.head?_eq_some_head (D.bad_nonempty _ (List.getElem_mem _))] at ha
      exact Option.some.inj ha
    exact congrArg₂ c h1 h2

private theorem walkCostR_chain_append {α : Type*} (c : α → α → ℝ) (a b : α)
    (qa gs : List α) :
    walkCostR c a (qa ++ gs) b =
      chainCost c (a :: qa) +
        walkCostR c ((a :: qa).getLast (List.cons_ne_nil a qa)) gs b := by
  induction qa generalizing a with
  | nil => simp [chainCost]
  | cons d qa' ih =>
    simp only [List.cons_append, walkCostR_cons, chainCost, List.consecutivePairs_cons_cons,
      edgeListCost_cons, List.getLast_cons_cons] at ih ⊢
    linarith [ih d]

/-- Exact cost decomposition of `opt`: `c(OPT) = ∑ c(q_i^{opt}) + ∑ c(p_i^{opt})`
(`arXiv:2407.08392`, Section 3.2). -/
theorem tourCost_eq_sum (D : TourDecomp c opt) :
    tourCost c opt =
      (D.badChains.map (chainCost c)).sum +
        ∑ i : Fin D.blocks.length, D.goodPathCost c i := by
  obtain ⟨r, hr⟩ := D.exists_rotate
  rw [← tourCost_rotate c opt r, ← hr]
  have haux : ∀ (L : List (List (Fin n) × List (Fin n))) (hd : Fin n)
      (hLne : L ≠ []) (hbad : ∀ p ∈ L, p.1 ≠ []),
      walkCostR c ((L.head hLne).1.head (hbad _ (List.head_mem hLne)))
        ((L.flatMap fun p => p.1 ++ p.2).tail) hd =
      ((L.map Prod.fst).map (chainCost c)).sum +
        ∑ i : Fin L.length,
          walkCostR c (L[i].1.getLast (hbad _ (List.getElem_mem _))) L[i].2
            (if h : i.val + 1 < L.length then
              L[i.val + 1].1.head (hbad _ (List.getElem_mem _))
            else hd) := by
    intro L hd hLne hbad
    induction L with
    | nil => contradiction
    | cons p rest ih =>
      rcases p with ⟨p1, p2⟩
      have hp : p1 ≠ [] := hbad (p1, p2) List.mem_cons_self
      obtain ⟨a, qa, rfl⟩ := List.exists_cons_of_ne_nil hp
      cases rest with
      | nil =>
        simp only [List.length_singleton, Fin.sum_univ_one, Fin.val_zero, zero_add,
          lt_self_iff_false, ↓reduceDIte, List.head_cons, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_singleton, List.sum_singleton, List.cons_append,
          List.tail_cons]
        exact walkCostR_chain_append c a hd qa p2
      | cons p₂ rest' =>
        rcases p₂ with ⟨p21, p22⟩
        have hp₂ : p21 ≠ [] := hbad (p21, p22) (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨b, qb, rfl⟩ := List.exists_cons_of_ne_nil hp₂
        have ih' := ih (List.cons_ne_nil _ _)
          (fun q hq => hbad q (List.mem_cons_of_mem _ hq))
        simp only [List.head_cons, List.flatMap_cons, List.map_cons, List.sum_cons,
          List.length_cons, List.cons_append, List.tail_cons] at ih' ⊢
        rw [Fin.sum_univ_succ]
        have h1lt : 1 < rest'.length + 1 + 1 := by omega
        have hflat_eq : qa ++ p2 ++ (b :: (qb ++ p22 ++ rest'.flatMap fun x => x.1 ++ x.2)) =
            (qa ++ p2) ++ b :: (qb ++ p22 ++ rest'.flatMap fun x => x.1 ++ x.2) := by
          simp [List.append_assoc]
        rw [hflat_eq, walkCostR_append_cons, walkCostR_chain_append c a b qa p2, ih']
        have hterm0 :
            walkCostR c
              (((a :: qa, p2) :: (b :: qb, p22) :: rest')[(0 : Fin (rest'.length + 1 + 1))].1
                |>.getLast (hbad _ (List.getElem_mem _)))
              (((a :: qa, p2) :: (b :: qb, p22) :: rest')[(0 : Fin (rest'.length + 1 + 1))].2)
              (if h : (0 : Fin (rest'.length + 1 + 1)).val + 1 < rest'.length + 1 + 1 then
                ((a :: qa, p2) :: (b :: qb, p22) :: rest')[(0 : Fin (rest'.length + 1 + 1)).val + 1]
                  |>.1.head (hbad _ (List.getElem_mem _))
              else hd) =
            walkCostR c ((a :: qa).getLast (List.cons_ne_nil a qa)) p2 b := by
          simp [h1lt]
        have hsum_eq :
            ∑ x : Fin (rest'.length + 1),
              walkCostR c
                (((a :: qa, p2) :: (b :: qb, p22) :: rest')[x.succ].1.getLast
                  (hbad _ (List.getElem_mem _)))
                (((a :: qa, p2) :: (b :: qb, p22) :: rest')[x.succ].2)
                (if h : x.succ.val + 1 < rest'.length + 1 + 1 then
                  ((a :: qa, p2) :: (b :: qb, p22) :: rest')[x.succ.val + 1].1.head
                    (hbad _ (List.getElem_mem _))
                else hd) =
            ∑ x : Fin (rest'.length + 1),
              walkCostR c
                (((b :: qb, p22) :: rest')[x].1.getLast
                  (hbad _ (List.mem_cons_of_mem _ (List.getElem_mem _))))
                (((b :: qb, p22) :: rest')[x].2)
                (if h : x.val + 1 < rest'.length + 1 then
                  ((b :: qb, p22) :: rest')[x.val + 1].1.head
                    (hbad _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
                else hd) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x.val + 1 < rest'.length + 1
          · simp [hx]
          · simp [hx]
        rw [hterm0, hsum_eq]
        ring
  obtain ⟨p₀, rest, hbl⟩ := List.exists_cons_of_ne_nil D.blocks_nonempty
  have hp₀ : p₀.1 ≠ [] := D.bad_nonempty p₀ (hbl ▸ List.mem_cons_self)
  obtain ⟨a, qa, hpa⟩ := List.exists_cons_of_ne_nil hp₀
  have hflat_eq : (D.blocks.flatMap fun p => p.1 ++ p.2) =
      a :: (qa ++ p₀.2 ++ rest.flatMap fun p => p.1 ++ p.2) := by
    simp [hbl, hpa, List.append_assoc]
  rw [hflat_eq, tourCost_cons_eq_walkCostR]
  have h := haux D.blocks a D.blocks_nonempty D.bad_nonempty
  have hhd : (D.blocks.head D.blocks_nonempty).1.head (D.bad_nonempty _ (List.head_mem _)) = a := by
    simp [hbl, hpa]
  have htl : (D.blocks.flatMap fun p => p.1 ++ p.2).tail =
      qa ++ p₀.2 ++ rest.flatMap fun p => p.1 ++ p.2 := by
    rw [hflat_eq]; rfl
  rw [hhd, htl] at h
  rw [h]
  unfold badChains
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold goodPathCost
  by_cases hi : i.val + 1 < D.blocks.length
  · have hmod : (i.val + 1) % D.blocks.length = i.val + 1 := Nat.mod_eq_of_lt hi
    simp [hi, hmod]
  · have heq : i.val + 1 = D.blocks.length := by omega
    have hmod : (i.val + 1) % D.blocks.length = 0 := by rw [heq, Nat.mod_self]
    simp only [hi, ↓reduceDIte, hmod]
    congr 1
    simp [hbl, hpa]

end TourDecomp

private theorem length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.dropWhile_cons]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

/-- Split a nonempty list starting with a bad vertex and ending with a good vertex into alternating
nonempty `(badChain, goodList)` blocks. -/
private noncomputable def splitBlocks {n : ℕ} (c : Fin n → Fin n → ℝ) :
    List (Fin n) → List (List (Fin n) × List (Fin n))
  | [] => []
  | x :: xs => by
    classical
    let badPrefix := (x :: xs).takeWhile (fun v => decide (v ∈ badVertices c))
    let afterBad := (x :: xs).dropWhile (fun v => decide (v ∈ badVertices c))
    let goodPrefix := afterBad.takeWhile (fun v => decide (v ∉ badVertices c))
    let rest := afterBad.dropWhile (fun v => decide (v ∉ badVertices c))
    exact (badPrefix, goodPrefix) :: splitBlocks c rest
  termination_by l => l.length
  decreasing_by
    classical
    have h2 : (List.dropWhile (fun v => decide (v ∉ badVertices c))
        (List.dropWhile (fun v => decide (v ∈ badVertices c)) (x :: xs))).length ≤
        (List.dropWhile (fun v => decide (v ∈ badVertices c)) (x :: xs)).length :=
      length_dropWhile_le _ _
    by_cases hx : x ∈ badVertices c
    · have hlt : (List.dropWhile (fun v => decide (v ∈ badVertices c)) (x :: xs)).length <
          (x :: xs).length := by
        simp only [List.dropWhile_cons, decide_eq_true_eq, hx, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_le (length_dropWhile_le _ _)
      omega
    · have hdw : List.dropWhile (fun v => decide (v ∈ badVertices c)) (x :: xs) = x :: xs := by
        simp [hx]
      rw [hdw]
      simp only [List.dropWhile_cons, decide_eq_true_eq, hx, not_false_eq_true, ↓reduceIte,
        List.length_cons]
      exact Nat.lt_succ_of_le (length_dropWhile_le _ _)

private theorem mem_takeWhile_pred {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact ih hx'
    · simp at hx

private theorem splitBlocks_spec {n : ℕ} (c : Fin n → Fin n → ℝ) (l : List (Fin n))
    (hl : l ≠ []) (hhead : l.head hl ∈ badVertices c)
    (hlast : l.getLast hl ∈ goodVertices c) :
    let B := splitBlocks c l
    B ≠ [] ∧
      (∀ p ∈ B, p.1 ≠ [] ∧ (∀ v ∈ p.1, v ∈ badVertices c) ∧
        p.2 ≠ [] ∧ (∀ v ∈ p.2, v ∈ goodVertices c)) ∧
      B.flatMap (fun p => p.1 ++ p.2) = l := by
  classical
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    cases l with
    | nil => contradiction
    | cons x xs =>
      have hx : x ∈ badVertices c := hhead
      set badP := (x :: xs).takeWhile (fun v => decide (v ∈ badVertices c))
      set afterB := (x :: xs).dropWhile (fun v => decide (v ∈ badVertices c))
      set goodP := afterB.takeWhile (fun v => decide (v ∉ badVertices c))
      set rest := afterB.dropWhile (fun v => decide (v ∉ badVertices c))
      have hsplit1 : badP ++ afterB = x :: xs := List.takeWhile_append_dropWhile
      have hsplit2 : goodP ++ rest = afterB := List.takeWhile_append_dropWhile
      have hbad_ne : badP ≠ [] := by
        simp [badP, hx]
      have hbad_mem : ∀ v ∈ badP, v ∈ badVertices c := fun v hv =>
        decide_eq_true_eq.mp (mem_takeWhile_pred (p := fun z => decide (z ∈ badVertices c)) hv)
      have hafter_ne : afterB ≠ [] := by
        intro hemp
        rw [hemp, List.append_nil] at hsplit1
        have hlast_in : (x :: xs).getLast (List.cons_ne_nil x xs) ∈ badP := by
          rw [hsplit1]; exact List.getLast_mem _
        exact (mem_goodVertices_iff c _).mp hlast (hbad_mem _ hlast_in)
      have hafter_head : afterB.head hafter_ne ∉ badVertices c := by
        have h := List.head_dropWhile_not (p := fun v => decide (v ∈ badVertices c))
          (l := x :: xs) hafter_ne
        simpa using h
      have hgood_ne : goodP ≠ [] := by
        obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hafter_ne
        have hg : g ∉ badVertices c := by simpa [hgs] using hafter_head
        simp [goodP, hgs, hg]
      have hgood_mem : ∀ v ∈ goodP, v ∈ goodVertices c := fun v hv =>
        (mem_goodVertices_iff c v).mpr
          (decide_eq_true_eq.mp (mem_takeWhile_pred (p := fun z => decide (z ∉ badVertices c)) hv))
      have hfun : splitBlocks c (x :: xs) = (badP, goodP) :: splitBlocks c rest := by
        conv_lhs => unfold splitBlocks
      rw [hfun]
      cases hrest : rest with
      | nil =>
        have hnil : splitBlocks c [] = [] := by unfold splitBlocks; rfl
        rw [hnil]
        refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
        · intro p hp
          rw [List.mem_singleton.mp hp]
          exact ⟨hbad_ne, hbad_mem, hgood_ne, hgood_mem⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [hrest, List.append_nil] at hsplit2
          rw [hsplit2, hsplit1]
      | cons r rs =>
        have hrest_ne : r :: rs ≠ [] := List.cons_ne_nil r rs
        have hrest_head : (r :: rs).head hrest_ne ∈ badVertices c := by
          have hne_dw : afterB.dropWhile (fun v => decide (v ∉ badVertices c)) ≠ [] := by
            change rest ≠ []; rw [hrest]; exact hrest_ne
          have h := List.head_dropWhile_not (p := fun v => decide (v ∉ badVertices c))
            (l := afterB) hne_dw
          have hhd : (afterB.dropWhile (fun v => decide (v ∉ badVertices c))).head hne_dw = r := by
            have h1 : (afterB.dropWhile (fun v => decide (v ∉ badVertices c))).head? = some r := by
              change rest.head? = some r; simp [hrest]
            exact Option.some.inj ((List.head?_eq_some_head hne_dw).symm.trans h1)
          rw [hhd] at h
          simpa using h
        have hrest_last : (r :: rs).getLast hrest_ne ∈ goodVertices c := by
          have hcat : (badP ++ goodP) ++ (r :: rs) = x :: xs := by
            rw [List.append_assoc, ← hrest, hsplit2, hsplit1]
          have hgl : (x :: xs).getLast (List.cons_ne_nil x xs) = (r :: rs).getLast hrest_ne := by
            have h1 : (x :: xs).getLast? = (r :: rs).getLast? := by
              rw [← hcat, List.getLast?_append_of_ne_nil _ hrest_ne]
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs),
              List.getLast?_eq_some_getLast hrest_ne] at h1
            exact Option.some.inj h1
          exact hgl ▸ hlast
        have hlt : (r :: rs).length < m := by
          have hcat : (badP ++ goodP) ++ (r :: rs) = x :: xs := by
            rw [List.append_assoc, ← hrest, hsplit2, hsplit1]
          have hle := congrArg List.length hcat
          simp only [List.length_append] at hle
          have hbpos : 0 < badP.length := List.length_pos_of_ne_nil hbad_ne
          omega
        obtain ⟨-, hBprop, hBflat⟩ := ih (r :: rs).length hlt (r :: rs) hrest_ne
          hrest_head hrest_last rfl
        refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hbad_ne, hbad_mem, hgood_ne, hgood_mem⟩
          · exact hBprop p hp'
        · simp only [List.flatMap_cons, hBflat]
          rw [← hrest, List.append_assoc, hsplit2, hsplit1]

/-- Every TSP tour on a graph with at least one bad vertex and at least one good vertex admits an
alternating bad-chain / good-path decomposition `TourDecomp` (`arXiv:2407.08392`, Section 3). -/
theorem exists_tourDecomp {n : ℕ} (c : Fin n → Fin n → ℝ) {opt : List (Fin n)} (hopt : IsTour n opt)
    (hbad : (badVertices c).Nonempty) (hgood : (goodVertices c).Nonempty) :
    Nonempty (TourDecomp c opt) := by
  classical
  have hmem : ∀ v : Fin n, v ∈ opt := fun v => hopt.symm.subset (List.mem_finRange v)
  obtain ⟨b₀, hb₀⟩ := hbad
  obtain ⟨g₀, hg₀⟩ := hgood
  have hne : opt ≠ [] := List.ne_nil_of_mem (hmem b₀)
  have hpos : 0 < opt.length := List.length_pos_of_ne_nil hne
  have hex : ∃ i : Fin opt.length,
      opt[i] ∈ badVertices c ∧
        opt[(i.val + opt.length - 1) % opt.length]'(Nat.mod_lt _ hpos) ∈ goodVertices c := by
    by_contra hno
    push Not at hno
    have hall : ∀ k : ℕ, ∀ i : Fin opt.length, opt[i] ∈ badVertices c →
        opt[(i.val + k * (opt.length - 1)) % opt.length]'(Nat.mod_lt _ hpos) ∈ badVertices c := by
      intro k
      induction k with
      | zero => intro i hi; simpa [Nat.mod_eq_of_lt i.isLt] using hi
      | succ k ih =>
        intro i hi
        set j : Fin opt.length :=
          ⟨(i.val + k * (opt.length - 1)) % opt.length, Nat.mod_lt _ hpos⟩
        have hj : opt[j] ∈ badVertices c := ih i hi
        have hprev := hno j hj
        have hbad_prev : opt[(j.val + opt.length - 1) % opt.length]'(Nat.mod_lt _ hpos) ∈
            badVertices c := by
          rw [mem_goodVertices_iff] at hprev; exact of_not_not hprev
        have hmod : (j.val + opt.length - 1) % opt.length =
            (i.val + (k + 1) * (opt.length - 1)) % opt.length := by
          have h1 : j.val + opt.length - 1 = j.val + (opt.length - 1) := by omega
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; ring
        have heq_elem : opt[(i.val + (k + 1) * (opt.length - 1)) % opt.length]'(Nat.mod_lt _ hpos) =
            opt[(j.val + opt.length - 1) % opt.length]'(Nat.mod_lt _ hpos) := by
          congr 1; exact hmod.symm
        rw [heq_elem]
        exact hbad_prev
    obtain ⟨ib, hib_lt, hib⟩ := List.getElem_of_mem (hmem b₀)
    obtain ⟨ig, hig_lt, hig⟩ := List.getElem_of_mem (hmem g₀)
    set k := (opt.length + ib - ig) % opt.length
    have hk_eq : (ib + k * (opt.length - 1)) % opt.length = ig := by
      have h1 : k * (opt.length - 1) + k = k * opt.length := by
        cases hlen : opt.length with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      have h2 : (ib + k * (opt.length - 1) + k) % opt.length = ib % opt.length := by
        rw [Nat.add_assoc, h1, Nat.add_mul_mod_self_right]
      have h3 : (ig + k) % opt.length = ib % opt.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : ig + (opt.length + ib - ig) = ib + opt.length := by omega
        rw [this, Nat.add_mod_right]
      have hmod_add : ((ib + k * (opt.length - 1)) % opt.length + k) % opt.length =
          (ig + k) % opt.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h2, h3]
      have hlt1 : (ib + k * (opt.length - 1)) % opt.length < opt.length := Nat.mod_lt _ hpos
      have hcancel : ∀ a b m : ℕ, a < m → b < m → (a + k) % m = (b + k) % m → a = b := by
        intro a b m ha hb hab
        have hq : ((a + k) : ℤ) ≡ ((b + k) : ℤ) [ZMOD (m : ℤ)] := by
          rw [Int.ModEq]; exact_mod_cast hab
        have hq' : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] := Int.ModEq.add_right_cancel' (k : ℤ) hq
        rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg a) (by exact_mod_cast ha),
          Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb)] at hq'
        exact_mod_cast hq'
      exact hcancel _ ig opt.length hlt1 hig_lt hmod_add
    have hbad_ig := hall k ⟨ib, hib_lt⟩ (hib ▸ hb₀)
    have hbad_g0 : g₀ ∈ badVertices c := by
      have : opt[ig] = opt[(ib + k * (opt.length - 1)) % opt.length]'(Nat.mod_lt _ hpos) := by
        congr 1; exact hk_eq.symm
      rw [← hig, this]
      exact hbad_ig
    exact (mem_goodVertices_iff c g₀).mp hg₀ hbad_g0
  obtain ⟨i, hi_bad, hi_prev_good⟩ := hex
  set rot := opt.rotate i.val
  have hrot_ne : rot ≠ [] := by simp [rot, hne]
  have hrot_len : rot.length = opt.length := List.length_rotate opt i.val
  have hrot_head : rot.head hrot_ne ∈ badVertices c := by
    have h0 : rot[0]'(List.length_pos_of_ne_nil hrot_ne) = opt[i.val] := by
      simp [rot, List.getElem_rotate, Nat.mod_eq_of_lt i.isLt]
    rw [List.head_eq_getElem_zero, h0]
    exact hi_bad
  have hrot_last : rot.getLast hrot_ne ∈ goodVertices c := by
    rw [List.getLast_eq_getElem]
    have hmod : (rot.length - 1 + i.val) % opt.length = (i.val + opt.length - 1) % opt.length := by
      rw [hrot_len]; congr 1; omega
    have hlast_eq : rot[rot.length - 1]'(by omega) =
        opt[(i.val + opt.length - 1) % opt.length]'(Nat.mod_lt _ hpos) := by
      simp only [rot, List.getElem_rotate, hmod]
    rw [hlast_eq]
    exact hi_prev_good
  obtain ⟨hBne, hBprop, hBflat⟩ := splitBlocks_spec c rot hrot_ne hrot_head hrot_last
  exact ⟨{
    blocks := splitBlocks c rot
    blocks_nonempty := hBne
    bad_nonempty := fun p hp => (hBprop p hp).1
    bad_mem := fun p hp => (hBprop p hp).2.1
    good_nonempty := fun p hp => (hBprop p hp).2.2.1
    good_mem := fun p hp => (hBprop p hp).2.2.2
    exists_rotate := ⟨i.val, hBflat⟩
  }⟩

end Papers.arxiv_2407_08392
