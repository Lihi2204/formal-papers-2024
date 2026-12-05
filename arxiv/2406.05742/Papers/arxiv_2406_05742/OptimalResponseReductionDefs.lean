module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.MultiColoredClique
public import Papers.arxiv_2406_05742.OptimalResponseDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Reduction Construction and Polynomial-Time Certificate for Optimal Response

This module constructs the reduction `mccToOR` from `MultiColoredClique` to
`ConnectedEqualBudgetBipartiteOptimalResponse` (following Theorem `thm:or` and the Section 3
Remark of *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`), proves its basic
combinatorial properties, verifies the fixed trivial instances, and certifies that `mccToOR` is
computable in polynomial time.

## Main definitions

* `Papers.arxiv_2406_05742.mccToOR`: polynomial-time reduction from `MultiColoredClique` to
  connected equal-budget bipartite `OptimalResponse`.

## Main results

* `Papers.arxiv_2406_05742.computableInPolyTime_mccToOR`: `mccToOR` is polynomial-time
  computable.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Ordered pairs of distinct color indices `(c1, c2)` with `c1 < c2 < k`. -/
@[expose]
def colorPairsLt (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun c1 =>
    ((List.range k).filter fun c2 => decide (c1 < c2)).map fun c2 => (c1, c2)

/-- All pairs `(j1, j2)` with `j1, j2 < n`. -/
@[expose]
def indexPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j1 =>
    (List.range n).map fun j2 => (j1, j2)

/-- Padded class size `max n (k + 3)` ensuring `N > k + 2` in the reduction. -/
@[expose]
def padSize (k n : ℕ) : ℕ :=
  if decide (n < k + 3) then k + 3 else n

/-- Deduplicated canonical cross-color edge list of `x`, embedded into padded class width `N`. -/
@[expose]
def cleanEdges (x : MultiColoredCliqueInstance) : List (ℕ × ℕ) :=
  let k := x.numColors
  let n := x.classSize
  let N := padSize k n
  (colorPairsLt k).flatMap fun cp =>
    ((indexPairs n).filter fun jp =>
      let u := cp.1 * n + jp.1
      let v := cp.2 * n + jp.2
      decide ((u, v) ∈ x.edges) || decide ((v, u) ∈ x.edges)).map fun jp =>
        (cp.1 * N + jp.1, cp.2 * N + jp.2)

/-- Check that every color `1 ≤ c < k` has at least one cross-color edge to color `0`. -/
@[expose]
def allColorsHitZero (x : MultiColoredCliqueInstance) : Bool :=
  let k := x.numColors
  let N := padSize k x.classSize
  let es := cleanEdges x
  ((List.range k).drop 1).all fun c =>
    es.any fun e =>
      decide (e.1 < N) && decide (c * N ≤ e.2) && decide (e.2 < (c + 1) * N)

theorem allColorsHitZero_eq (x : MultiColoredCliqueInstance) :
    allColorsHitZero x =
      ((List.range x.numColors).drop 1).all fun c =>
        (cleanEdges x).any fun e =>
          decide (e.1 < padSize x.numColors x.classSize) &&
            decide (c * padSize x.numColors x.classSize ≤ e.2) &&
            decide (e.2 < (c + 1) * padSize x.numColors x.classSize) := rfl

/-- Fixed connected equal-budget bipartite YES-instance of `OptimalResponse` (`P_4`, budget `3`). -/
@[expose]
def yesInstance : OptimalResponseInstance :=
  { graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩
    budgetLata := 3
    budgetRaj := 3
    lataTroops := [(0, 2), (2, 1)]
    rajTroops := [(1, 2), (3, 1)]
    rajPlan := [] }

/-- Fixed connected equal-budget bipartite NO-instance of `OptimalResponse` (`K_2`, budget `1`). -/
@[expose]
def noInstance : OptimalResponseInstance :=
  { graph := ⟨[0, 1], [(0, 1)]⟩
    budgetLata := 1
    budgetRaj := 1
    lataTroops := [(0, 1)]
    rajTroops := [(1, 1)]
    rajPlan := [] }

/-- Main guard/edge-gadget/padding reduction instance for `k ≥ 3`, `m ≥ C(k, 2)`, and all colors
adjacent to color `0`. -/
@[expose]
def mainORInstance (x : MultiColoredCliqueInstance) : OptimalResponseInstance :=
  let k := x.numColors
  let n := x.classSize
  let N := padSize k n
  let es := cleanEdges x
  let m := es.length
  let ck2 := (colorPairsLt k).length
  let zCount := (N - 1) * k - ck2 + 1
  let totalV := k * N + k + m + zCount
  let guardEdges : List (ℕ × ℕ) :=
    (List.range k).flatMap fun c =>
      (List.range N).map fun j => (k * N + c, c * N + j)
  let gadgetEdges : List (ℕ × ℕ) :=
    (List.range m).flatMap fun idx =>
      let e := es.getD idx (0, 0)
      [(k * N + k + idx, e.1), (k * N + k + idx, e.2)]
  let connEdges : List (ℕ × ℕ) :=
    (List.range zCount).map fun t => (k * N + k + m + t, k * N)
  let budget := 2 * m * k * N
  let baseLata := k * (2 * m + 1) + m + zCount
  let extra := budget - baseLata
  let guardTroops : List (ℕ × ℕ) :=
    (List.range k).map fun c => (k * N + c, 2 * m + 1)
  let edgeTroops : List (ℕ × ℕ) :=
    (List.range m).map fun idx => (k * N + k + idx, 1)
  let zTroops : List (ℕ × ℕ) :=
    (List.range zCount).map fun t =>
      (k * N + k + m + t, if decide (t = 0) then 1 + extra else 1)
  let rTroops : List (ℕ × ℕ) :=
    (List.range (k * N)).map fun u => (u, 2 * m)
  let plan : List ℕ :=
    (List.range (k + m)).map fun i => k * N + i
  { graph := ⟨List.range totalV, guardEdges ++ gadgetEdges ++ connEdges⟩
    budgetLata := budget
    budgetRaj := budget
    lataTroops := guardTroops ++ edgeTroops ++ zTroops
    rajTroops := rTroops
    rajPlan := plan }

theorem mainORInstance_graph_vertices (x : MultiColoredCliqueInstance) :
    (mainORInstance x).graph.vertices =
      List.range (x.numColors * padSize x.numColors x.classSize + x.numColors +
        (cleanEdges x).length +
        ((padSize x.numColors x.classSize - 1) * x.numColors -
          (colorPairsLt x.numColors).length + 1)) := rfl

theorem mainORInstance_graph_edges (x : MultiColoredCliqueInstance) :
    (mainORInstance x).graph.edges =
      let k := x.numColors
      let N := padSize k x.classSize
      let es := cleanEdges x
      let m := es.length
      let ck2 := (colorPairsLt k).length
      let zCount := (N - 1) * k - ck2 + 1
      ((List.range k).flatMap fun c =>
        (List.range N).map fun j => (k * N + c, c * N + j)) ++
      ((List.range m).flatMap fun idx =>
        let e := es.getD idx (0, 0)
        [(k * N + k + idx, e.1), (k * N + k + idx, e.2)]) ++
      ((List.range zCount).map fun t => (k * N + k + m + t, k * N)) := rfl

theorem mainORInstance_budgetLata (x : MultiColoredCliqueInstance) :
    (mainORInstance x).budgetLata =
      2 * (cleanEdges x).length * x.numColors * padSize x.numColors x.classSize := rfl

theorem mainORInstance_budgetRaj (x : MultiColoredCliqueInstance) :
    (mainORInstance x).budgetRaj =
      2 * (cleanEdges x).length * x.numColors * padSize x.numColors x.classSize := rfl

theorem mainORInstance_lataTroops (x : MultiColoredCliqueInstance) :
    (mainORInstance x).lataTroops =
      let k := x.numColors
      let N := padSize k x.classSize
      let m := (cleanEdges x).length
      let ck2 := (colorPairsLt k).length
      let zCount := (N - 1) * k - ck2 + 1
      let budget := 2 * m * k * N
      let baseLata := k * (2 * m + 1) + m + zCount
      let extra := budget - baseLata
      ((List.range k).map fun c => (k * N + c, 2 * m + 1)) ++
      ((List.range m).map fun idx => (k * N + k + idx, 1)) ++
      ((List.range zCount).map fun t =>
        (k * N + k + m + t, if decide (t = 0) then 1 + extra else 1)) := rfl

theorem mainORInstance_rajTroops (x : MultiColoredCliqueInstance) :
    (mainORInstance x).rajTroops =
      (List.range (x.numColors * padSize x.numColors x.classSize)).map
        fun u => (u, 2 * (cleanEdges x).length) := rfl

theorem mainORInstance_rajPlan (x : MultiColoredCliqueInstance) :
    (mainORInstance x).rajPlan =
      (List.range (x.numColors + (cleanEdges x).length)).map
        fun i => x.numColors * padSize x.numColors x.classSize + i := rfl

/-- Polynomial-time reduction from `MultiColoredClique` to
`ConnectedEqualBudgetBipartiteOptimalResponse` (hence also to `BipartiteOptimalResponse` and
`OptimalResponse`). -/
@[expose]
def mccToOR (x : MultiColoredCliqueInstance) : OptimalResponseInstance :=
  let k := x.numColors
  let n := x.classSize
  let m := (cleanEdges x).length
  let ck2 := (colorPairsLt k).length
  if decide (k = 0) || (decide (k = 1) && decide (0 < n)) ||
      (decide (k = 2) && decide (0 < m)) then
    yesInstance
  else if decide (3 ≤ k) && decide (ck2 ≤ m) && allColorsHitZero x then
    mainORInstance x
  else
    noInstance

theorem mccToOR_eq (x : MultiColoredCliqueInstance) :
    mccToOR x =
      let k := x.numColors
      let n := x.classSize
      let m := (cleanEdges x).length
      let ck2 := (colorPairsLt k).length
      if decide (k = 0) || (decide (k = 1) && decide (0 < n)) ||
          (decide (k = 2) && decide (0 < m)) then
        yesInstance
      else if decide (3 ≤ k) && decide (ck2 ≤ m) && allColorsHitZero x then
        mainORInstance x
      else
        noInstance := rfl

/-! ### Combinatorial lemmas -/

theorem padSize_ge_left (k n : ℕ) : n ≤ padSize k n := by
  unfold padSize
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · exact le_rfl

theorem padSize_ge_right (k n : ℕ) : k + 3 ≤ padSize k n := by
  unfold padSize
  split_ifs with h
  · exact le_rfl
  · simp only [decide_eq_true_eq] at h; omega

theorem mem_colorPairsLt_iff {k c1 c2 : ℕ} :
    (c1, c2) ∈ colorPairsLt k ↔ c1 < c2 ∧ c2 < k := by
  simp only [colorPairsLt, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c1, lt_trans h1 h2, c2, ⟨h2, h1⟩, rfl, rfl⟩

theorem nodup_colorPairsLt (k : ℕ) : (colorPairsLt k).Nodup := by
  unfold colorPairsLt
  rw [List.nodup_flatMap]
  refine ⟨fun c1 _ => (List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
  intro p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  obtain ⟨_, _, rfl⟩ := hp1
  obtain ⟨_, _, hEq⟩ := hp2
  exact hab (Prod.mk.inj hEq).1.symm

theorem card_lt_pairs (A : Finset ℕ) :
    ((A ×ˢ A).filter fun p : ℕ × ℕ => p.1 < p.2).card = A.card * (A.card - 1) / 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hset : ((insert a s ×ˢ insert a s).filter fun p : ℕ × ℕ => p.1 < p.2) =
          ((s ×ˢ s).filter fun p : ℕ × ℕ => p.1 < p.2) ∪
            ((s.filter (a < ·)).image (fun b => (a, b)) ∪
              (s.filter (· < a)).image (fun b => (b, a))) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | hu, rfl | hv⟩, huv⟩
          · omega
          · exact Or.inr (Or.inl ⟨v, ⟨hv, huv⟩, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨u, ⟨hu, huv⟩, rfl, rfl⟩)
          · exact Or.inl ⟨⟨hu, hv⟩, huv⟩
        · rintro (⟨⟨hu, hv⟩, huv⟩ | ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩)
          · exact ⟨⟨Or.inr hu, Or.inr hv⟩, huv⟩
          · exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hlt⟩
          · exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hlt⟩
      have hdisj1 : Disjoint
          ((s ×ˢ s).filter fun p : ℕ × ℕ => p.1 < p.2)
          ((s.filter (a < ·)).image (fun b => (a, b)) ∪
            (s.filter (· < a)).image (fun b => (b, a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product] at h1
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h2
        rcases h2 with ⟨b, _, rfl, rfl⟩ | ⟨b, _, rfl, rfl⟩
        · exact ha h1.1.1
        · exact ha h1.1.2
      have hdisj2 : Disjoint
          ((s.filter (a < ·)).image (fun b => (a, b)))
          ((s.filter (· < a)).image (fun b => (b, a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h1 h2
        obtain ⟨b1, ⟨_, hlt1⟩, rfl, rfl⟩ := h1
        obtain ⟨b2, ⟨_, hlt2⟩, he1, he2⟩ := h2
        omega
      have hpart : (s.filter (a < ·)).card + (s.filter (· < a)).card = s.card := by
        have hunion : s.filter (a < ·) ∪ s.filter (· < a) = s := by
          ext b
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
          · intro hb
            have hne : b ≠ a := fun h => ha (h ▸ hb)
            rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inr ⟨hb, h⟩
            · exact Or.inl ⟨hb, h⟩
        have hdisj_s : Disjoint (s.filter (a < ·)) (s.filter (· < a)) := by
          rw [Finset.disjoint_filter]
          intro b _ h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj_s, hunion]
      rw [hset, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, ih,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hpart,
        Finset.card_insert_of_notMem ha]
      set k := s.card
      have hstep : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => rfl
        | succ m =>
            change (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1)
            ring
      rw [Nat.add_sub_cancel, hstep, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem length_colorPairsLt (k : ℕ) :
    (colorPairsLt k).length = k * (k - 1) / 2 := by
  have h1 : (colorPairsLt k).length =
      ((Finset.range k ×ˢ Finset.range k).filter fun p : ℕ × ℕ => p.1 < p.2).card := by
    rw [← List.toFinset_card_of_nodup (nodup_colorPairsLt k)]
    congr 1
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, mem_colorPairsLt_iff, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨lt_trans h1 h2, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  rw [h1, card_lt_pairs, Finset.card_range]

theorem mem_indexPairs_iff {n j1 j2 : ℕ} :
    (j1, j2) ∈ indexPairs n ↔ j1 < n ∧ j2 < n := by
  simp only [indexPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨j1, h1, j2, h2, rfl, rfl⟩

theorem nodup_indexPairs (n : ℕ) : (indexPairs n).Nodup := by
  unfold indexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun j1 _ => List.nodup_range.map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
  intro p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  obtain ⟨_, _, rfl⟩ := hp1
  obtain ⟨_, _, hEq⟩ := hp2
  exact hab (Prod.mk.inj hEq).1.symm

theorem div_mod_unique {N c j : ℕ} (hj : j < N) :
    (c * N + j) / N = c ∧ (c * N + j) % N = j := by
  constructor
  · rw [Nat.mul_comm c N, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj,
      Nat.add_zero]
  · rw [Nat.mul_comm c N, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem mem_cleanEdges_iff {x : MultiColoredCliqueInstance} {u v : ℕ} :
    (u, v) ∈ cleanEdges x ↔
      ∃ c1 c2 j1 j2, c1 < c2 ∧ c2 < x.numColors ∧ j1 < x.classSize ∧ j2 < x.classSize ∧
        u = c1 * padSize x.numColors x.classSize + j1 ∧
        v = c2 * padSize x.numColors x.classSize + j2 ∧
        ((c1 * x.classSize + j1, c2 * x.classSize + j2) ∈ x.edges ∨
          (c2 * x.classSize + j2, c1 * x.classSize + j1) ∈ x.edges) := by
  simp only [cleanEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c1, c2⟩, hcp, ⟨j1, j2⟩, ⟨hjp, hedge⟩, rfl, rfl⟩
    rw [mem_colorPairsLt_iff] at hcp
    rw [mem_indexPairs_iff] at hjp
    exact ⟨c1, c2, j1, j2, hcp.1, hcp.2, hjp.1, hjp.2, rfl, rfl, hedge⟩
  · rintro ⟨c1, c2, j1, j2, h12, hc2, hj1, hj2, rfl, rfl, hedge⟩
    exact ⟨(c1, c2), mem_colorPairsLt_iff.mpr ⟨h12, hc2⟩,
      (j1, j2), ⟨mem_indexPairs_iff.mpr ⟨hj1, hj2⟩, hedge⟩, rfl, rfl⟩

theorem nodup_cleanEdges (x : MultiColoredCliqueInstance) :
    (cleanEdges x).Nodup := by
  set N := padSize x.numColors x.classSize
  have hnN : x.classSize ≤ N := padSize_ge_left _ _
  unfold cleanEdges
  rw [List.nodup_flatMap]
  refine ⟨fun cp _ => ?_, ?_⟩
  · refine ((nodup_indexPairs x.classSize).filter _).map_on fun p1 hp1 p2 hp2 heq => ?_
    have h1 := mem_indexPairs_iff.mp (List.mem_filter.mp hp1).1
    have h2 := mem_indexPairs_iff.mp (List.mem_filter.mp hp2).1
    rcases Prod.mk.inj heq with ⟨he1, he2⟩
    have hm1 := congrArg (· % N) he1
    have hm2 := congrArg (· % N) he2
    rw [(div_mod_unique (lt_of_lt_of_le h1.1 hnN)).2,
      (div_mod_unique (lt_of_lt_of_le h2.1 hnN)).2] at hm1
    rw [(div_mod_unique (lt_of_lt_of_le h1.2 hnN)).2,
      (div_mod_unique (lt_of_lt_of_le h2.2 hnN)).2] at hm2
    exact Prod.ext hm1 hm2
  · refine (nodup_colorPairsLt x.numColors).pairwise_of_forall_ne fun cp1 _ cp2 _ hne => ?_
    intro p hp1 hp2
    simp only [List.mem_map, List.mem_filter] at hp1 hp2
    obtain ⟨⟨j1a, j1b⟩, ⟨hjp1, _⟩, rfl⟩ := hp1
    obtain ⟨⟨j2a, j2b⟩, ⟨hjp2, _⟩, heq⟩ := hp2
    have h1 := mem_indexPairs_iff.mp hjp1
    have h2 := mem_indexPairs_iff.mp hjp2
    rcases Prod.mk.inj heq with ⟨he1, he2⟩
    have hd1 := congrArg (· / N) he1
    have hd2 := congrArg (· / N) he2
    rw [(div_mod_unique (lt_of_lt_of_le h1.1 hnN)).1,
      (div_mod_unique (lt_of_lt_of_le h2.1 hnN)).1] at hd1
    rw [(div_mod_unique (lt_of_lt_of_le h1.2 hnN)).1,
      (div_mod_unique (lt_of_lt_of_le h2.2 hnN)).1] at hd2
    exact hne (Prod.ext hd1.symm hd2.symm)

theorem cleanEdges_bounds {x : MultiColoredCliqueInstance} {u v : ℕ}
    (h : (u, v) ∈ cleanEdges x) :
    u < v ∧ v < x.numColors * padSize x.numColors x.classSize ∧
      u / padSize x.numColors x.classSize < v / padSize x.numColors x.classSize ∧
      v / padSize x.numColors x.classSize < x.numColors ∧
      u % padSize x.numColors x.classSize < x.classSize ∧
      v % padSize x.numColors x.classSize < x.classSize ∧
      x.adj ((u / padSize x.numColors x.classSize) * x.classSize +
          u % padSize x.numColors x.classSize)
        ((v / padSize x.numColors x.classSize) * x.classSize +
          v % padSize x.numColors x.classSize) := by
  set N := padSize x.numColors x.classSize
  have hnN : x.classSize ≤ N := padSize_ge_left _ _
  obtain ⟨c1, c2, j1, j2, h12, hc2, hj1, hj2, rfl, rfl, hedge⟩ := mem_cleanEdges_iff.mp h
  have hdm1 := div_mod_unique (c := c1) (lt_of_lt_of_le hj1 hnN)
  have hdm2 := div_mod_unique (c := c2) (lt_of_lt_of_le hj2 hnN)
  have huv : c1 * N + j1 < c2 * N + j2 := by
    have hmul : (c1 + 1) * N ≤ c2 * N := Nat.mul_le_mul_right N h12
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hvlt : c2 * N + j2 < x.numColors * N := by
    have hmul : (c2 + 1) * N ≤ x.numColors * N := Nat.mul_le_mul_right N hc2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hc1_lt : c1 < x.numColors := lt_trans h12 hc2
  have hu_n : c1 * x.classSize + j1 < x.numColors * x.classSize := by
    have hmul : (c1 + 1) * x.classSize ≤ x.numColors * x.classSize :=
      Nat.mul_le_mul_right _ hc1_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hv_n : c2 * x.classSize + j2 < x.numColors * x.classSize := by
    have hmul : (c2 + 1) * x.classSize ≤ x.numColors * x.classSize :=
      Nat.mul_le_mul_right _ hc2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  refine ⟨huv, hvlt, by rw [hdm1.1, hdm2.1]; exact h12, by rw [hdm2.1]; exact hc2,
    by rw [hdm1.2]; exact hj1, by rw [hdm2.2]; exact hj2, ?_⟩
  rw [hdm1.1, hdm1.2, hdm2.1, hdm2.2]
  refine ⟨hu_n, hv_n, ?_, hedge⟩
  rw [(div_mod_unique hj1).1, (div_mod_unique hj2).1]
  omega

theorem lookupTroops_append (l₁ l₂ : List (ℕ × ℕ)) (v : ℕ) :
    lookupTroops (l₁ ++ l₂) v = lookupTroops l₁ v + lookupTroops l₂ v := by
  simp [lookupTroops_eq_sum_filter, List.filter_append, List.map_append, List.sum_append]

theorem lookupTroops_map_range (off M : ℕ) (g : ℕ → ℕ) (v : ℕ) :
    lookupTroops ((List.range M).map fun i => (off + i, g i)) v =
      if off ≤ v ∧ v < off + M then g (v - off) else 0 := by
  rw [lookupTroops_eq_sum_filter, List.filter_map, List.map_map]
  have hfilt : (List.range M).filter (fun i => off + i == v) =
      if off ≤ v ∧ v < off + M then [v - off] else [] := by
    have hnd : ((List.range M).filter fun i => off + i == v).Nodup :=
      List.nodup_range.filter _
    split_ifs with h
    · have hmem : v - off ∈ (List.range M).filter fun i => off + i == v := by
        simp only [List.mem_filter, List.mem_range, beq_iff_eq]
        omega
      cases hl : (List.range M).filter fun i => off + i == v with
      | nil => rw [hl] at hmem; simp at hmem
      | cons a t =>
          have ha : a = v - off := by
            have := (List.mem_filter.mp (hl ▸ List.mem_cons_self)).2
            simp only [beq_iff_eq] at this; omega
          subst ha
          cases t with
          | nil => rfl
          | cons b t' =>
              have hb : b = v - off := by
                have := (List.mem_filter.mp
                  (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
                simp only [beq_iff_eq] at this; omega
              rw [hl, hb] at hnd
              simp at hnd
    · rw [List.filter_eq_nil_iff]
      intro i hi
      simp only [List.mem_range] at hi
      simp only [beq_iff_eq]
      omega
  have hcomp : (Prod.snd ∘ fun i => (off + i, g i)) = g := rfl
  have hpred : ((fun p : ℕ × ℕ => p.1 == v) ∘ fun i => (off + i, g i)) =
      fun i => off + i == v := rfl
  rw [hcomp, hpred, hfilt]
  split_ifs <;> simp

theorem budget_gt_baseLata {k N m ck2 : ℕ}
    (hk : 3 ≤ k) (hN : k + 3 ≤ N) (hm : 3 ≤ m) :
    k * (2 * m + 1) + m + ((N - 1) * k - ck2 + 1) < 2 * m * k * N := by
  have hN1 : N = (N - 1) + 1 := by omega
  have hNm1 : 5 ≤ N - 1 := by omega
  have hmul_id : 2 * m * k * N = 2 * m * k * (N - 1) + 2 * m * k := by
    calc 2 * m * k * N = 2 * m * k * ((N - 1) + 1) := by conv_lhs => rw [hN1]
      _ = 2 * m * k * (N - 1) + 2 * m * k := by ring
  have hmk1 : 15 * m ≤ m * k * (N - 1) := by
    have : 15 ≤ k * (N - 1) := by nlinarith
    nlinarith
  have hmk2 : 3 * k * (N - 1) ≤ m * k * (N - 1) := by nlinarith
  have hck2_nonneg : (N - 1) * k - ck2 ≤ (N - 1) * k := Nat.sub_le _ _
  have hk_le : k + 1 ≤ k * (N - 1) := by nlinarith
  nlinarith

/-! ### Fixed YES and NO instances -/

theorem yesInstance_mem :
    yesInstance ∈ ConnectedEqualBudgetBipartiteOptimalResponse := by
  have hbip : yesInstance.graph.induced.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if v.1 % 2 = 0 then (0 : Fin 2) else 1) ?_⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
      yesInstance, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
    rcases hadj with ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp
  have hconn : yesInstance.graph.induced.Connected := by
    have hv0 : (0 : ℕ) ∈ yesInstance.graph.vertices := by simp [yesInstance]
    have hv1 : (1 : ℕ) ∈ yesInstance.graph.vertices := by simp [yesInstance]
    have hv2 : (2 : ℕ) ∈ yesInstance.graph.vertices := by simp [yesInstance]
    have hv3 : (3 : ℕ) ∈ yesInstance.graph.vertices := by simp [yesInstance]
    have h01 : yesInstance.graph.induced.Adj ⟨0, hv0⟩ ⟨1, hv1⟩ := by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      simp [yesInstance]
    have h12 : yesInstance.graph.induced.Adj ⟨1, hv1⟩ ⟨2, hv2⟩ := by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      simp [yesInstance]
    have h23 : yesInstance.graph.induced.Adj ⟨2, hv2⟩ ⟨3, hv3⟩ := by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      simp [yesInstance]
    have hreach0 : ∀ v : {v // v ∈ yesInstance.graph.vertices},
        yesInstance.graph.induced.Reachable ⟨0, hv0⟩ v := by
      rintro ⟨v, hv⟩
      simp only [yesInstance, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact .refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact { preconnected := fun u v => (hreach0 u).symm.trans (hreach0 v), nonempty := ⟨⟨0, hv0⟩⟩ }
  have hor : yesInstance ∈ OptimalResponse :=
    orCheck_sound yesInstance [1] (by decide)
  exact ⟨hconn, rfl, hbip, hor⟩

theorem noInstance_props :
    noInstance.graph.induced.Connected ∧ noInstance.budgetLata = noInstance.budgetRaj ∧
      noInstance.graph.induced.IsBipartite ∧ noInstance ∉ OptimalResponse := by
  have hv0 : (0 : ℕ) ∈ noInstance.graph.vertices := by simp [noInstance]
  have hv1 : (1 : ℕ) ∈ noInstance.graph.vertices := by simp [noInstance]
  have h01 : noInstance.graph.induced.Adj ⟨0, hv0⟩ ⟨1, hv1⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp [noInstance]
  have hbip : noInstance.graph.induced.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 = 0 then (0 : Fin 2) else 1) ?_⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
      noInstance, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
    rcases hadj with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  have hconn : noInstance.graph.induced.Connected := by
    have hreach0 : ∀ v : {v // v ∈ noInstance.graph.vertices},
        noInstance.graph.induced.Reachable ⟨0, hv0⟩ v := by
      rintro ⟨v, hv⟩
      simp only [noInstance, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact .refl _
      · exact h01.reachable
    exact { preconnected := fun u v => (hreach0 u).symm.trans (hreach0 v), nonempty := ⟨⟨0, hv0⟩⟩ }
  refine ⟨hconn, rfl, hbip, ?_⟩
  intro hmem
  obtain ⟨w, hok, hlen, hlt⟩ := orCheck_complete_witness noInstance hmem
  have hdv : noInstance.graph.distinctVertices.length = 2 := by decide
  rw [hdv] at hlen hlt
  match w with
  | [] =>
      have hfalse : orCheck (noInstance, []) = false := by decide
      rw [hfalse] at hok; exact Bool.false_ne_true hok
  | [a] =>
      have ha : a < 2 := hlt a List.mem_cons_self
      interval_cases a
      · have hfalse : orCheck (noInstance, [0]) = false := by decide
        rw [hfalse] at hok; exact Bool.false_ne_true hok
      · have hfalse : orCheck (noInstance, [1]) = false := by decide
        rw [hfalse] at hok; exact Bool.false_ne_true hok
  | [a, b] =>
      have ha : a < 2 := hlt a List.mem_cons_self
      have hb : b < 2 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
      interval_cases a <;> interval_cases b
      · have hf : orCheck (noInstance, [0, 0]) = false := by decide
        rw [hf] at hok; exact Bool.false_ne_true hok
      · have hf : orCheck (noInstance, [0, 1]) = false := by decide
        rw [hf] at hok; exact Bool.false_ne_true hok
      · have hf : orCheck (noInstance, [1, 0]) = false := by decide
        rw [hf] at hok; exact Bool.false_ne_true hok
      · have hf : orCheck (noInstance, [1, 1]) = false := by decide
        rw [hf] at hok; exact Bool.false_ne_true hok
  | _ :: _ :: _ :: _ => simp at hlen

/-! ### Polynomial-time computability of `mccToOR` -/

private theorem unary_le' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool := by
  have heq : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases h : f x ≤ g x <;> simp [h, Nat.lt_of_not_ge]
  rw [heq]
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_lt' hg hf)

private theorem unary_eq_pt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool := by
  have heq : (fun x => decide (f x = g x)) = fun x => f x == g x := by
    funext x; by_cases h : f x = g x <;> simp [h]
  rw [heq]
  exact ComputableInPolyTime.unary_beq hf hg

private theorem computableInPolyTime_colorPairsLt :
    ComputableInPolyTime colorPairsLt encUnary (encList (encPair encUnary encUnary)) := by
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (p.1.2 < p.2))
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((List.range p.1).filter fun c2 => decide (p.2 < c2)).map fun c2 =>
        (p.2, c2))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
    have h1 : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).filter fun c2 => decide (p.2 < c2))
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWith hfilt ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.mapWith
      (ComputableInPolyTime.id' (encIn := encPair encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary) h1
  unfold colorPairsLt
  exact ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id'
    ComputableInPolyTime.range

private theorem computableInPolyTime_indexPairs :
    ComputableInPolyTime indexPairs encUnary (encList (encPair encUnary encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j2 => (p.2, j2))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.id' (encIn := encPair encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
  unfold indexPairs
  exact ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id'
    ComputableInPolyTime.range

private theorem computableInPolyTime_padSize' {α : Type} {enc : α ↪ List Bool} {fk fn : α → ℕ}
    (hk : ComputableInPolyTime fk enc encUnary) (hn : ComputableInPolyTime fn enc encUnary) :
    ComputableInPolyTime (fun a => padSize (fk a) (fn a)) enc encUnary := by
  have hk3 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hn hk3) hk3 hn

private theorem computableInPolyTime_cleanEdges :
    ComputableInPolyTime cleanEdges encMultiColoredCliqueInstance
      (encList (encPair encUnary encUnary)) := by
  let encX := encMultiColoredCliqueInstance
  let encQ1 := encPair encX (encPair encUnary encUnary)
  let encQ2 := encPair encQ1 (encPair encUnary encUnary)
  have hfilt : ComputableInPolyTime
      (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        let u := q.1.2.1 * q.1.1.classSize + q.2.1
        let v := q.1.2.2 * q.1.1.classSize + q.2.2
        decide ((u, v) ∈ q.1.1.edges) || decide ((v, u) ∈ q.1.1.edges))
      encQ2 encBool := by
    have hx : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) encQ2 encX :=
      (ComputableInPolyTime.fst _ _).fst'
    have hn := encMultiColoredCliqueInstance_classSize_polyTime hx
    have hedges := encMultiColoredCliqueInstance_edges_polyTime hx
    have hc1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1) encQ2 encUnary := by
      fun_prop
    have hc2 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2) encQ2 encUnary := by
      fun_prop
    have hj1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1) encQ2 encUnary := by
      fun_prop
    have hj2 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) encQ2 encUnary := by
      fun_prop
    have hu := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hc1 hn) hj1)
    have hv := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hc2 hn) hj2)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_mem hedges (hu.prod hv))
      (ComputableInPolyTime.decide_mem hedges (hv.prod hu))
  have hmapBody : ComputableInPolyTime
      (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        let N := padSize q.1.1.numColors q.1.1.classSize
        (q.1.2.1 * N + q.2.1, q.1.2.2 * N + q.2.2))
      encQ2 (encPair encUnary encUnary) := by
    have hx : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) encQ2 encX :=
      (ComputableInPolyTime.fst _ _).fst'
    have hN := computableInPolyTime_padSize'
      (encMultiColoredCliqueInstance_numColors_polyTime hx)
      (encMultiColoredCliqueInstance_classSize_polyTime hx)
    have hc1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1) encQ2 encUnary := by
      fun_prop
    have hc2 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2) encQ2 encUnary := by
      fun_prop
    have hj1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1) encQ2 encUnary := by
      fun_prop
    have hj2 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) encQ2 encUnary := by
      fun_prop
    exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hc1 hN) hj1).prod
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hc2 hN) hj2)
  have hinner : ComputableInPolyTime
      (fun q : MultiColoredCliqueInstance × (ℕ × ℕ) =>
        let N := padSize q.1.numColors q.1.classSize
        ((indexPairs q.1.classSize).filter fun jp =>
          let u := q.2.1 * q.1.classSize + jp.1
          let v := q.2.2 * q.1.classSize + jp.2
          decide ((u, v) ∈ q.1.edges) || decide ((v, u) ∈ q.1.edges)).map fun jp =>
            (q.2.1 * N + jp.1, q.2.2 * N + jp.2))
      encQ1 (encList (encPair encUnary encUnary)) := by
    have hidx := computableInPolyTime_indexPairs.comp
      (encMultiColoredCliqueInstance_classSize_polyTime
        (ComputableInPolyTime.fst encX (encPair encUnary encUnary)))
    have hfiltered := ComputableInPolyTime.filterWith hfilt ComputableInPolyTime.id' hidx
    exact ComputableInPolyTime.mapWith hmapBody ComputableInPolyTime.id' hfiltered
  have hcps := computableInPolyTime_colorPairsLt.comp
    (encMultiColoredCliqueInstance_numColors_polyTime ComputableInPolyTime.id')
  unfold cleanEdges
  exact ComputableInPolyTime.flatMapWith hinner ComputableInPolyTime.id' hcps

private theorem computableInPolyTime_allColorsHitZero :
    ComputableInPolyTime allColorsHitZero encMultiColoredCliqueInstance encBool := by
  let encX := encMultiColoredCliqueInstance
  let encQ1 := encPair encX encUnary
  let encQ2 := encPair encQ1 (encPair encUnary encUnary)
  have hpred : ComputableInPolyTime
      (fun q : (MultiColoredCliqueInstance × ℕ) × (ℕ × ℕ) =>
        let N := padSize q.1.1.numColors q.1.1.classSize
        decide (q.2.1 < N) && decide (q.1.2 * N ≤ q.2.2) && decide (q.2.2 < (q.1.2 + 1) * N))
      encQ2 encBool := by
    have hx : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × ℕ) × (ℕ × ℕ) => q.1.1) encQ2 encX :=
      (ComputableInPolyTime.fst _ _).fst'
    have hN := computableInPolyTime_padSize'
      (encMultiColoredCliqueInstance_numColors_polyTime hx)
      (encMultiColoredCliqueInstance_classSize_polyTime hx)
    have hc : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × ℕ) × (ℕ × ℕ) => q.1.2) encQ2 encUnary := by fun_prop
    have he1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × ℕ) × (ℕ × ℕ) => q.2.1) encQ2 encUnary := by fun_prop
    have he2 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × ℕ) × (ℕ × ℕ) => q.2.2) encQ2 encUnary := by fun_prop
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_lt' he1 hN)
        (unary_le' (ComputableInPolyTime.unary_mul' hc hN) he2))
      (ComputableInPolyTime.unary_lt' he2
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' hc (ComputableInPolyTime.const 1)) hN))
  have hany : ComputableInPolyTime
      (fun q : MultiColoredCliqueInstance × ℕ =>
        let N := padSize q.1.numColors q.1.classSize
        (cleanEdges q.1).any fun e =>
          decide (e.1 < N) && decide (q.2 * N ≤ e.2) && decide (e.2 < (q.2 + 1) * N))
      encQ1 encBool :=
    ComputableInPolyTime.anyWith hpred ComputableInPolyTime.id'
      (computableInPolyTime_cleanEdges.comp (ComputableInPolyTime.fst _ _))
  have hdrop := ComputableInPolyTime.listDropWithInput
    (ComputableInPolyTime.range.comp
      (encMultiColoredCliqueInstance_numColors_polyTime ComputableInPolyTime.id'))
    (ComputableInPolyTime.const 1)
  unfold allColorsHitZero
  exact ComputableInPolyTime.allWith hany ComputableInPolyTime.id' hdrop

private theorem computableInPolyTime_mainORInstance :
    ComputableInPolyTime mainORInstance encMultiColoredCliqueInstance
      encOptimalResponseInstance := by
  let encX := encMultiColoredCliqueInstance
  have hk := encMultiColoredCliqueInstance_numColors_polyTime
    (ComputableInPolyTime.id' (encIn := encX))
  have hn := encMultiColoredCliqueInstance_classSize_polyTime
    (ComputableInPolyTime.id' (encIn := encX))
  have hN := computableInPolyTime_padSize' hk hn
  have hes := computableInPolyTime_cleanEdges
  have hm := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hes
  have hck2 := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp
    (computableInPolyTime_colorPairsLt.comp hk)
  have hN1 := ComputableInPolyTime.unary_sub' hN (ComputableInPolyTime.const 1)
  have hzCount := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_mul' hN1 hk) hck2)
    (ComputableInPolyTime.const 1)
  have hkN := ComputableInPolyTime.unary_mul' hk hN
  have htotalV := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hkN hk) hm) hzCount
  have hverts : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        List.range (x.numColors * padSize x.numColors x.classSize + x.numColors +
          (cleanEdges x).length +
          ((padSize x.numColors x.classSize - 1) * x.numColors -
            (colorPairsLt x.numColors).length + 1)))
      encX (encList encNat) := by
    have hr := ComputableInPolyTime.range.comp htotalV
    have hmap := (ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
      ComputableInPolyTime.unary_to_binary).comp hr
    simpa only [Function.comp_def, List.map_id'] using hmap
  have hguardEdges : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        (List.range k).flatMap fun c =>
          (List.range N).map fun j => (k * N + c, c * N + j))
      encX (encList (encPair encNat encNat)) := by
    let encQ1 := encPair encX encUnary
    let encQ2 := encPair encQ1 encUnary
    have hpair : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × ℕ) × ℕ =>
          let k := q.1.1.numColors
          let N := padSize k q.1.1.classSize
          (k * N + q.1.2, q.1.2 * N + q.2))
        encQ2 (encPair encNat encNat) := by
      have hx : ComputableInPolyTime
          (fun q : (MultiColoredCliqueInstance × ℕ) × ℕ => q.1.1) encQ2 encX :=
        (ComputableInPolyTime.fst _ _).fst'
      have hk2 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN2 := computableInPolyTime_padSize' hk2
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      have hc : ComputableInPolyTime
          (fun q : (MultiColoredCliqueInstance × ℕ) × ℕ => q.1.2) encQ2 encUnary := by fun_prop
      have hj : ComputableInPolyTime
          (fun q : (MultiColoredCliqueInstance × ℕ) × ℕ => q.2) encQ2 encUnary := by fun_prop
      exact (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk2 hN2) hc)).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hc hN2) hj))
    have hinner : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          let k := q.1.numColors
          let N := padSize k q.1.classSize
          (List.range N).map fun j => (k * N + q.2, q.2 * N + j))
        encQ1 (encList (encPair encNat encNat)) := by
      have hx1 : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ1 encX :=
        ComputableInPolyTime.fst _ _
      have hN1' := computableInPolyTime_padSize'
        (encMultiColoredCliqueInstance_numColors_polyTime hx1)
        (encMultiColoredCliqueInstance_classSize_polyTime hx1)
      exact ComputableInPolyTime.mapWith hpair ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hN1')
    exact ComputableInPolyTime.flatMapWith hinner ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hk)
  have hgadgetEdges : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let es := cleanEdges x
        (List.range es.length).flatMap fun idx =>
          let e := es.getD idx (0, 0)
          [(k * N + k + idx, e.1), (k * N + k + idx, e.2)])
      encX (encList (encPair encNat encNat)) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          let k := q.1.numColors
          let N := padSize k q.1.classSize
          let e := (cleanEdges q.1).getD q.2 (0, 0)
          [(k * N + k + q.2, e.1), (k * N + k + q.2, e.2)])
        encQ (encList (encPair encNat encNat)) := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have hidx : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hk1 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN1' := computableInPolyTime_padSize' hk1
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      have hw := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk1 hN1') hk1) hidx)
      have he := ComputableInPolyTime.listGetDWithInput (hes.comp hx) hidx (0, 0)
      have he1 := ComputableInPolyTime.unary_to_binary.comp he.fst'
      have he2 := ComputableInPolyTime.unary_to_binary.comp he.snd'
      exact ComputableInPolyTime.cons' (hw.prod he1)
        (ComputableInPolyTime.cons' (hw.prod he2) (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hm)
  have hconnEdges : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let m := (cleanEdges x).length
        let zCount := (N - 1) * k - (colorPairsLt k).length + 1
        (List.range zCount).map fun t => (k * N + k + m + t, k * N))
      encX (encList (encPair encNat encNat)) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          let k := q.1.numColors
          let N := padSize k q.1.classSize
          let m := (cleanEdges q.1).length
          (k * N + k + m + q.2, k * N))
        encQ (encPair encNat encNat) := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have ht : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hk1 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN1' := computableInPolyTime_padSize' hk1
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      have hm1 := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp (hes.comp hx)
      have hkN1 := ComputableInPolyTime.unary_mul' hk1 hN1'
      have hz := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hkN1 hk1) hm1) ht)
      exact hz.prod (ComputableInPolyTime.unary_to_binary.comp hkN1)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hzCount)
  have hgraph := encGraph_mk_polyTime hverts
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hguardEdges hgadgetEdges) hconnEdges)
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have hNb := ComputableInPolyTime.unary_to_binary.comp hN
  have hmb := ComputableInPolyTime.unary_to_binary.comp hm
  have h2mb := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hmb
  have hbudget := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' h2mb hkb) hNb
  have hguardTroops : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let m := (cleanEdges x).length
        (List.range k).map fun c => (k * N + c, 2 * m + 1))
      encX (encList (encPair encNat encNat)) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          let k := q.1.numColors
          let N := padSize k q.1.classSize
          let m := (cleanEdges q.1).length
          (k * N + q.2, 2 * m + 1))
        encQ (encPair encNat encNat) := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have hc : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hk1 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN1' := computableInPolyTime_padSize' hk1
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      have hm1 := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (encPair encUnary encUnary)).comp (hes.comp hx))
      have hv := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk1 hN1') hc)
      have hcnt := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm1)
        (ComputableInPolyTime.const 1)
      exact hv.prod hcnt
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hk)
  have hedgeTroops : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let m := (cleanEdges x).length
        (List.range m).map fun idx => (k * N + k + idx, 1))
      encX (encList (encPair encNat encNat)) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          let k := q.1.numColors
          let N := padSize k q.1.classSize
          (k * N + k + q.2, 1))
        encQ (encPair encNat encNat) := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have hidx : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hk1 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN1' := computableInPolyTime_padSize' hk1
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      have hv := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk1 hN1') hk1) hidx)
      exact hv.prod (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hm)
  have hzTroops : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let m := (cleanEdges x).length
        let zCount := (N - 1) * k - (colorPairsLt k).length + 1
        let extra := 2 * m * k * N - (k * (2 * m + 1) + m + zCount)
        (List.range zCount).map fun t =>
          (k * N + k + m + t, if decide (t = 0) then 1 + extra else 1))
      encX (encList (encPair encNat encNat)) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          let k := q.1.numColors
          let N := padSize k q.1.classSize
          let m := (cleanEdges q.1).length
          let zCount := (N - 1) * k - (colorPairsLt k).length + 1
          let extra := 2 * m * k * N - (k * (2 * m + 1) + m + zCount)
          (k * N + k + m + q.2, if decide (q.2 = 0) then 1 + extra else 1))
        encQ (encPair encNat encNat) := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have ht : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hk1 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN1' := computableInPolyTime_padSize' hk1
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      have hm1 := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp (hes.comp hx)
      have hck21 := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp
        (computableInPolyTime_colorPairsLt.comp hk1)
      have hz1 := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_sub' hN1' (ComputableInPolyTime.const 1)) hk1) hck21)
        (ComputableInPolyTime.const 1)
      have hkN1 := ComputableInPolyTime.unary_mul' hk1 hN1'
      have hv := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hkN1 hk1) hm1) ht)
      have hkb1 := ComputableInPolyTime.unary_to_binary.comp hk1
      have hNb1 := ComputableInPolyTime.unary_to_binary.comp hN1'
      have hmb1 := ComputableInPolyTime.unary_to_binary.comp hm1
      have hzb1 := ComputableInPolyTime.unary_to_binary.comp hz1
      have h2m1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hmb1
      have hbud1 := ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' h2m1 hkb1) hNb1
      have hbase1 := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' hkb1
            (ComputableInPolyTime.binary_add' h2m1 (ComputableInPolyTime.const 1))) hmb1) hzb1
      have hextra1 := ComputableInPolyTime.binary_sub' hbud1 hbase1
      have hcnt := ComputableInPolyTime.ite'
        (unary_eq_pt ht (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hextra1)
        (ComputableInPolyTime.const 1)
      exact hv.prod hcnt
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hzCount)
  have hlataTroops := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hguardTroops hedgeTroops) hzTroops
  have hrajTroops : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let m := (cleanEdges x).length
        (List.range (k * N)).map fun u => (u, 2 * m))
      encX (encList (encPair encNat encNat)) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ => (q.2, 2 * (cleanEdges q.1).length))
        encQ (encPair encNat encNat) := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have hu : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hm1 := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (encPair encUnary encUnary)).comp (hes.comp hx))
      exact (ComputableInPolyTime.unary_to_binary.comp hu).prod
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm1)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hkN)
  have hplan : ComputableInPolyTime
      (fun x : MultiColoredCliqueInstance =>
        let k := x.numColors
        let N := padSize k x.classSize
        let m := (cleanEdges x).length
        (List.range (k + m)).map fun i => k * N + i)
      encX (encList encNat) := by
    let encQ := encPair encX encUnary
    have hstep : ComputableInPolyTime
        (fun q : MultiColoredCliqueInstance × ℕ =>
          q.1.numColors * padSize q.1.numColors q.1.classSize + q.2)
        encQ encNat := by
      have hx : ComputableInPolyTime (fun q : MultiColoredCliqueInstance × ℕ => q.1) encQ encX :=
        ComputableInPolyTime.fst _ _
      have hi : ComputableInPolyTime
          (fun q : MultiColoredCliqueInstance × ℕ => q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      have hk1 := encMultiColoredCliqueInstance_numColors_polyTime hx
      have hN1' := computableInPolyTime_padSize' hk1
        (encMultiColoredCliqueInstance_classSize_polyTime hx)
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk1 hN1') hi)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hk hm))
  exact encOptimalResponseInstance_mk_polyTime hgraph hbudget hbudget hlataTroops hrajTroops hplan

/-- The reduction `mccToOR` is computable in polynomial time. -/
theorem computableInPolyTime_mccToOR :
    ComputableInPolyTime mccToOR encMultiColoredCliqueInstance encOptimalResponseInstance := by
  let encX := encMultiColoredCliqueInstance
  have hk := encMultiColoredCliqueInstance_numColors_polyTime
    (ComputableInPolyTime.id' (encIn := encX))
  have hn := encMultiColoredCliqueInstance_classSize_polyTime
    (ComputableInPolyTime.id' (encIn := encX))
  have hm := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp
    computableInPolyTime_cleanEdges
  have hck2 := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp
    (computableInPolyTime_colorPairsLt.comp hk)
  have hc1 := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or'
      (unary_eq_pt hk (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.bool_and'
        (unary_eq_pt hk (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hn)))
    (ComputableInPolyTime.bool_and'
      (unary_eq_pt hk (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hm))
  have hc2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (unary_le' (ComputableInPolyTime.const 3) hk) (unary_le' hck2 hm))
    computableInPolyTime_allColorsHitZero
  have hyes : ComputableInPolyTime (fun _ : MultiColoredCliqueInstance => yesInstance)
      encX encOptimalResponseInstance :=
    encOptimalResponseInstance_mk_polyTime
      (encGraph_mk_polyTime (ComputableInPolyTime.const _) (ComputableInPolyTime.const _))
      (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  have hno : ComputableInPolyTime (fun _ : MultiColoredCliqueInstance => noInstance)
      encX encOptimalResponseInstance :=
    encOptimalResponseInstance_mk_polyTime
      (encGraph_mk_polyTime (ComputableInPolyTime.const _) (ComputableInPolyTime.const _))
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.ite' hc1 hyes
    (ComputableInPolyTime.ite' hc2 computableInPolyTime_mainORInstance hno)

end Papers.arxiv_2406_05742
