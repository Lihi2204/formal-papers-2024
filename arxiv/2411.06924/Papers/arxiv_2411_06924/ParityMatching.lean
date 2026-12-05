module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Count

/-!
# Polynomial-Time Bipartite Parity Matching via Tutte's Clique Gadget

This module implements and verifies a strongly polynomial-time solver for the bipartite parity
matching subproblem used in Section 3 (`main.tex:993–1013`) of Kurt Mehlhorn, *"Maximizing Nash
Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`):

Given `n` agents with upper-bound and parity targets `bounds : List ℕ` and `m` goods with
bipartite adjacency table `adj : List (List Bool)`, decide whether every good `g < m` can be
assigned to an adjacent agent `a < n` so that each agent `a` receives `d ≤ bounds[a]` goods with
`d % 2 = bounds[a] % 2`, and construct such an assignment whenever one exists.

We reduce the problem in polynomial time to unweighted perfect matching
(`Cslib.Complexity.Graph.perfectMatching`) using Tutte's clique gadget: each agent `a` is replaced
by a clique of size `capBound m bounds[a] ≤ m + 1` (preserving parity and coinciding with the
degree constraint for all `d ≤ m`), and each good `g` is joined to every clique vertex of every
adjacent agent `a`.

## Main definitions

* `Papers.arxiv_2411_06924.ParityMatchingInstance`: bipartite parity matching input.
* `Papers.arxiv_2411_06924.encParityMatchingInstance`: framed binary encoding.
* `Papers.arxiv_2411_06924.ParityMatchingInstance.IsValidAssignment`: semantic validity of a
  good-to-agent assignment.
* `Papers.arxiv_2411_06924.parityMatchingToGraph`: Tutte clique-gadget reduction to `Graph`.
* `Papers.arxiv_2411_06924.solveParityMatching`: executable polynomial-time solver.

## Main results

* `Papers.arxiv_2411_06924.solveParityMatching_spec`: soundness of returned assignments.
* `Papers.arxiv_2411_06924.solveParityMatching_eq_none_iff`: completeness characterization.
* `Papers.arxiv_2411_06924.computableInPolyTime_solveParityMatching`: native multitape Turing
  machine polynomial-time certificate.
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.Complexity Turing.MultiTapeTM

/-- Bipartite parity matching instance: `n := bounds.length` agents each with degree upper bound
and parity target `bounds[a]`, and `m := adj.length` goods where `(adj[g])[a]` indicates whether
good `g` can be assigned to agent `a` (every good must receive degree `1`). -/
@[ext]
structure ParityMatchingInstance where
  /-- Degree upper bound and parity target for each agent `a < bounds.length`. -/
  bounds : List ℕ
  /-- Adjacency table indexed by good `g < adj.length` then agent `a < bounds.length`. -/
  adj : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of a `ParityMatchingInstance`. -/
@[expose] def encParityMatchingInstance : ParityMatchingInstance ↪ List Bool where
  toFun inst := encPair (encList encNat) (encList (encList encBool)) (inst.bounds, inst.adj)
  inj' x y h := by
    have hp := (encPair (encList encNat) (encList (encList encBool))).injective h
    exact ParityMatchingInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Semantic validity of an assignment `assign : List ℕ` (length `m = inst.adj.length`) for a
bipartite parity matching instance: every good `g < m` is assigned to an adjacent agent `a < n`,
and every agent `a < n` receives `d ≤ bounds[a]` goods with `d % 2 = bounds[a] % 2`. -/
@[expose] def ParityMatchingInstance.IsValidAssignment (inst : ParityMatchingInstance)
    (assign : List ℕ) : Prop :=
  assign.length = inst.adj.length ∧
  (∀ g < inst.adj.length,
    let a := assign.getD g 0
    a < inst.bounds.length ∧ (inst.adj.getD g []).getD a false = true) ∧
  (∀ a < inst.bounds.length,
    assign.count a ≤ inst.bounds.getD a 0 ∧
    assign.count a % 2 = (inst.bounds.getD a 0) % 2)

/-- Capped parity-preserving degree bound: `capBound m r ≤ m + 1`, `capBound m r % 2 = r % 2`,
and for every `d ≤ m`, `(d ≤ r ∧ d % 2 = r % 2) ↔ (d ≤ capBound m r ∧ d % 2 = capBound m r % 2)`. -/
@[expose] def capBound (m r : ℕ) : ℕ :=
  let r' := min (m + 1) r
  if (r' % 2 == 1) == r.testBit 0 then r' else m

/-- Vertex identifier for slot `s` of agent `a`'s clique in the Tutte gadget (`≥ m`). -/
@[expose] def slotVert (m a s : ℕ) : ℕ := m + a * (m + 1) + s

/-- Declared vertex list of the Tutte clique-gadget graph: goods `0, ..., m - 1` followed by
`capBound m bounds[a]` clique vertices for each agent `a < n`. -/
@[expose] def parityMatchingVertices (inst : ParityMatchingInstance) : List ℕ :=
  let m := inst.adj.length
  let n := inst.bounds.length
  List.range m ++
    (List.range n).flatMap fun a =>
      (List.range (capBound m (inst.bounds.getD a 0))).map fun s => slotVert m a s

/-- Edge list of the Tutte clique-gadget graph: bipartite good-to-slot edges plus intra-clique
edges inside each agent's clique. -/
@[expose] def parityMatchingEdges (inst : ParityMatchingInstance) : List (ℕ × ℕ) :=
  let m := inst.adj.length
  let n := inst.bounds.length
  let bipEdges :=
    (List.range m).flatMap fun g =>
      (List.range n).flatMap fun a =>
        if (inst.adj.getD g []).getD a false then
          (List.range (capBound m (inst.bounds.getD a 0))).map fun s => (g, slotVert m a s)
        else []
  let cliqueEdges :=
    (List.range n).flatMap fun a =>
      let r' := capBound m (inst.bounds.getD a 0)
      (List.range r').flatMap fun s₁ =>
        (List.range r').flatMap fun s₂ =>
          if s₁ < s₂ then [(slotVert m a s₁, slotVert m a s₂)] else []
  bipEdges ++ cliqueEdges

/-- Tutte clique-gadget graph reduction from `ParityMatchingInstance` to
`Cslib.Complexity.Graph`. -/
@[expose] def parityMatchingToGraph (inst : ParityMatchingInstance) : Graph :=
  { vertices := parityMatchingVertices inst
    edges := parityMatchingEdges inst }

/-- Decode the agent assigned to good `g` from a list of matching edges in the Tutte gadget. -/
@[expose] def extractGoodAgent (m : ℕ) (edges : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  match edges.find? (fun e => e.1 == g || e.2 == g) with
  | none => 0
  | some e =>
    let other := if e.1 == g then e.2 else e.1
    (other - m) / (m + 1)

/-- Executable polynomial-time bipartite parity matching solver built on
`Cslib.Complexity.Graph.perfectMatching`. -/
@[expose] def solveParityMatching (inst : ParityMatchingInstance) : Option (List ℕ) :=
  let G := parityMatchingToGraph inst
  let m := inst.adj.length
  match G.perfectMatching with
  | none => none
  | some edges => some ((List.range m).map (extractGoodAgent m edges))

/-! ### Arithmetic properties of `capBound` and `slotVert` -/

theorem capBound_le (m r : ℕ) : capBound m r ≤ m + 1 := by
  unfold capBound; dsimp only
  split_ifs <;> omega

theorem capBound_mod_two (m r : ℕ) : capBound m r % 2 = r % 2 := by
  unfold capBound; dsimp only
  have htb : r.testBit 0 = (r % 2 == 1) := by
    rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
  rw [htb]
  split_ifs with h
  · have heq : (min (m + 1) r % 2 == 1) = (r % 2 == 1) := by simpa using h
    rcases Nat.mod_two_eq_zero_or_one (min (m + 1) r) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one r with h2 | h2 <;> simp [h1, h2] at heq ⊢
  · have hne : (min (m + 1) r % 2 == 1) ≠ (r % 2 == 1) := by simpa using h
    have hgt : m + 1 < r := by
      by_contra hle
      have hmin : min (m + 1) r = r := Nat.min_eq_right (by omega)
      rw [hmin] at hne; exact hne rfl
    have hmin : min (m + 1) r = m + 1 := Nat.min_eq_left (by omega)
    rw [hmin] at hne
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one r with h2 | h2 <;> simp [h1, h2] at hne <;> omega

theorem capBound_iff_of_le {m r d : ℕ} (hd : d ≤ m) :
    (d ≤ r ∧ d % 2 = r % 2) ↔ (d ≤ capBound m r ∧ d % 2 = capBound m r % 2) := by
  have hmod := capBound_mod_two m r
  rw [hmod]
  constructor
  · rintro ⟨hdr, hpar⟩
    refine ⟨?_, hpar⟩
    unfold capBound; dsimp only
    split_ifs <;> omega
  · rintro ⟨hdc, hpar⟩
    refine ⟨?_, hpar⟩
    by_cases hle : r ≤ m + 1
    · have hmin : min (m + 1) r = r := Nat.min_eq_right hle
      have heq : capBound m r = r := by
        unfold capBound; dsimp only; rw [hmin]
        have htb : r.testBit 0 = (r % 2 == 1) := by
          rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
        rw [htb]; simp
      omega
    · omega

theorem slotVert_ge (m a s : ℕ) : m ≤ slotVert m a s := by
  unfold slotVert; omega

theorem slotVert_div (m a s : ℕ) (hs : s < m + 1) :
    (slotVert m a s - m) / (m + 1) = a := by
  unfold slotVert
  have h1 : m + a * (m + 1) + s - m = s + (m + 1) * a := by
    rw [mul_comm a (m + 1)]; omega
  rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hs, zero_add]

theorem slotVert_mod (m a s : ℕ) (hs : s < m + 1) :
    (slotVert m a s - m) % (m + 1) = s := by
  unfold slotVert
  have h1 : m + a * (m + 1) + s - m = s + (m + 1) * a := by
    rw [mul_comm a (m + 1)]; omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem slotVert_injective {m a₁ a₂ s₁ s₂ : ℕ} (hs₁ : s₁ < m + 1) (hs₂ : s₂ < m + 1)
    (heq : slotVert m a₁ s₁ = slotVert m a₂ s₂) : a₁ = a₂ ∧ s₁ = s₂ := by
  have ha : a₁ = a₂ := by
    rw [← slotVert_div m a₁ s₁ hs₁, ← slotVert_div m a₂ s₂ hs₂, heq]
  have hs : s₁ = s₂ := by
    rw [← slotVert_mod m a₁ s₁ hs₁, ← slotVert_mod m a₂ s₂ hs₂, heq]
  exact ⟨ha, hs⟩

/-! ### Graph structure of `parityMatchingToGraph` -/

private theorem mem_parityMatchingVertices_iff (inst : ParityMatchingInstance) (v : ℕ) :
    v ∈ (parityMatchingToGraph inst).vertices ↔
      v < inst.adj.length ∨
      ∃ a < inst.bounds.length, ∃ s < capBound inst.adj.length (inst.bounds.getD a 0),
        v = slotVert inst.adj.length a s := by
  simp only [parityMatchingToGraph, parityMatchingVertices, List.mem_append, List.mem_range,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro (hv | ⟨a, ha, s, hs, rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨a, ha, s, hs, rfl⟩
  · rintro (hv | ⟨a, ha, s, hs, rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨a, ha, s, hs, rfl⟩

private theorem mem_parityMatchingEdges_iff (inst : ParityMatchingInstance) (e : ℕ × ℕ) :
    e ∈ (parityMatchingToGraph inst).edges ↔
      (∃ g < inst.adj.length, ∃ a < inst.bounds.length,
        (inst.adj.getD g []).getD a false = true ∧
        ∃ s < capBound inst.adj.length (inst.bounds.getD a 0),
          e = (g, slotVert inst.adj.length a s)) ∨
      (∃ a < inst.bounds.length,
        ∃ s₁ < capBound inst.adj.length (inst.bounds.getD a 0),
        ∃ s₂ < capBound inst.adj.length (inst.bounds.getD a 0),
          s₁ < s₂ ∧ e = (slotVert inst.adj.length a s₁, slotVert inst.adj.length a s₂)) := by
  simp only [parityMatchingToGraph, parityMatchingEdges, List.mem_append, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro (⟨g, hg, a, ha, he⟩ | ⟨a, ha, s₁, hs₁, s₂, hs₂, he⟩)
    · split_ifs at he with hadj
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
        exact Or.inl ⟨g, hg, a, ha, hadj, s, List.mem_range.1 hs, rfl⟩
      · simp at he
    · split_ifs at he with hlt
      · simp only [List.mem_singleton] at he
        exact Or.inr ⟨a, ha, s₁, hs₁, s₂, hs₂, hlt, he⟩
      · simp at he
  · rintro (⟨g, hg, a, ha, hadj, s, hs, rfl⟩ | ⟨a, ha, s₁, hs₁, s₂, hs₂, hlt, rfl⟩)
    · refine Or.inl ⟨g, hg, a, ha, ?_⟩
      simp only [hadj, ↓reduceIte]
      exact List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩
    · refine Or.inr ⟨a, ha, s₁, hs₁, s₂, hs₂, ?_⟩
      simp only [hlt, ↓reduceIte]; exact List.mem_singleton.2 rfl

private theorem card_mod_two_eq_zero_of_fpf_involution {α : Type*}
    (S : Finset α) (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x) (hfpf : ∀ x ∈ S, f x ≠ x) :
    S.card % 2 = 0 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at hn; omega
    · let S' := (S.erase x).erase (f x)
      have hfx : f x ∈ S := hmem x hx
      have hfx_ne : f x ≠ x := hfpf x hx
      have hfx_in : f x ∈ S.erase x := Finset.mem_erase.2 ⟨hfx_ne, hfx⟩
      have hcard' : S'.card = k - 2 := by
        have h1 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
        have h2 : S'.card = (S.erase x).card - 1 := Finset.card_erase_of_mem hfx_in
        have hge2 : 2 ≤ S.card := by
          have : ({x, f x} : Finset α) ⊆ S := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have hc := Finset.card_le_card this
          rw [Finset.card_pair hfx_ne.symm] at hc; exact hc
        omega
      have hge2 : 2 ≤ k := by
        have : ({x, f x} : Finset α) ⊆ S := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have hc := Finset.card_le_card this
        rw [Finset.card_pair hfx_ne.symm] at hc; omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.1 hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
        have hyS : y ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hmem y hyS⟩⟩
        · intro heq; apply hy2; calc y = f (f y) := (hinv y hyS).symm
            _ = f (f x) := congrArg f heq
            _ = x := hinv x hx
        · intro heq; apply hy1; calc y = f (f y) := (hinv y hyS).symm
            _ = f x := congrArg f heq
      have hsub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hmod' := ih S'.card (by omega) S' hmem'
        (fun y hy => hinv y (hsub hy)) (fun y hy => hfpf y (hsub hy)) rfl
      omega

private theorem list_count_eq_card_filter_range {l : List ℕ} (a : ℕ) :
    l.count a = ((Finset.range l.length).filter fun g => l.getD g 0 = a).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih, List.length_cons]
    have hsplit : (Finset.range (xs.length + 1)).filter (fun g => (x :: xs).getD g 0 = a) =
        (if x = a then {0} else ∅) ∪
        ((Finset.range xs.length).filter fun g => xs.getD g 0 = a).image Nat.succ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases g with
      | zero =>
        simp only [List.getD_cons_zero, Nat.succ_ne_zero, and_false, exists_false, or_false]
        split_ifs with hxa
        · simp [hxa]
        · simp [hxa]
      | succ g' =>
        simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff, Nat.succ_inj, exists_eq_right]
        split_ifs with hxa <;> simp
    have hdisj : Disjoint (if x = a then ({0} : Finset ℕ) else ∅)
        (((Finset.range xs.length).filter fun g => xs.getD g 0 = a).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hg2
      split_ifs at hg1 <;> simp at hg1
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Nat.succ_injective]
    by_cases hxa : x = a <;> simp [hxa, add_comm]

/-! ### Soundness and Completeness of `solveParityMatching` -/

/-- **Soundness of `solveParityMatching`**: every returned assignment is a valid bipartite parity
matching for `inst`. -/
theorem solveParityMatching_spec {inst : ParityMatchingInstance} {assign : List ℕ}
    (h : solveParityMatching inst = some assign) :
    inst.IsValidAssignment assign := by
  classical
  set G := parityMatchingToGraph inst
  set m := inst.adj.length
  set n := inst.bounds.length
  unfold solveParityMatching at h
  dsimp only at h
  cases hpm : G.perfectMatching with
  | none => rw [hpm] at h; simp at h
  | some edges =>
    rw [hpm] at h
    have hassign : assign = (List.range m).map (extractGoodAgent m edges) :=
      (Option.some.inj h).symm
    obtain ⟨hedges_eq, hM⟩ := Graph.perfectMatching_spec hpm
    set M := G.maximumMatchingSubgraph
    have hadj_iff := Graph.maximumMatchingSubgraph_adj_iff G
    have hlen : assign.length = m := by rw [hassign, List.length_map, List.length_range]
    -- For every good `g < m`, `M` matches `g` to a unique slot `slotVert m a s` with `(g, a)`
    -- adjacent, and `extractGoodAgent m edges g = a`.
    have hgood_match : ∀ g (hg : g < m),
        let vg : {v // v ∈ G.vertices} := ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩
        ∃ a, ∃ ha : a < n, ∃ s, ∃ hs : s < capBound m (inst.bounds.getD a 0),
          (inst.adj.getD g []).getD a false = true ∧
          M.Adj vg ⟨slotVert m a s,
            (mem_parityMatchingVertices_iff inst _).2 (Or.inr ⟨a, ha, s, hs, rfl⟩)⟩ ∧
          assign.getD g 0 = a := by
      intro g hg
      set vg : {v // v ∈ G.vertices} := ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩
      obtain ⟨w, hMw, hMuniq⟩ := hM.1 (hM.2 vg)
      have hGadj : G.induced.Adj vg w := M.adj_sub hMw
      obtain ⟨hne, hor⟩ := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).1 hGadj
      -- Since `vg.1 = g < m`, the edge joining `g` and `w.1` must be a bipartite edge `(g, slot)`.
      have hw_slot : ∃ a < n, ∃ s < capBound m (inst.bounds.getD a 0),
          (inst.adj.getD g []).getD a false = true ∧ w.1 = slotVert m a s := by
        have hvg_val : vg.1 = g := rfl
        rw [hvg_val] at hor
        rcases hor with h1 | h1
        · rcases (mem_parityMatchingEdges_iff inst (g, w.1)).1 h1 with
            ⟨g', _, a, ha, hadj, s, hs, heq⟩ | ⟨a, _, s₁, _, s₂, _, _, heq⟩
          · injection heq with hgg hww
            subst hgg; exact ⟨a, ha, s, hs, hadj, hww⟩
          · injection heq with hgs _
            have := slotVert_ge inst.adj.length a s₁; change g < inst.adj.length at hg; omega
        · rcases (mem_parityMatchingEdges_iff inst (w.1, g)).1 h1 with
            ⟨g', _, a, ha, hadj, s, hs, heq⟩ | ⟨a, _, s₁, _, s₂, _, _, heq⟩
          · injection heq with _ hgs
            have := slotVert_ge inst.adj.length a s; change g < inst.adj.length at hg; omega
          · injection heq with _ hgs
            have := slotVert_ge inst.adj.length a s₂; change g < inst.adj.length at hg; omega
      obtain ⟨a, ha, s, hs, hadj, hw_eq⟩ := hw_slot
      have hs_lt : s < m + 1 := lt_of_lt_of_le hs (capBound_le m _)
      have hM_slot : M.Adj vg ⟨slotVert m a s,
          (mem_parityMatchingVertices_iff inst _).2 (Or.inr ⟨a, ha, s, hs, rfl⟩)⟩ := by
        convert hMw using 1; exact Subtype.ext hw_eq.symm
      -- Show `extractGoodAgent m edges g = a`.
      have hextract : extractGoodAgent m edges g = a := by
        unfold extractGoodAgent
        have hmem_pair : (g, w.1) ∈ edges ∨ (w.1, g) ∈ edges := by
          rw [hedges_eq]; exact (hadj_iff vg w).1 hMw
        have hex_e : ∃ e ∈ edges, (e.1 == g || e.2 == g) = true := by
          rcases hmem_pair with hm | hm
          · exact ⟨(g, w.1), hm, by simp⟩
          · exact ⟨(w.1, g), hm, by simp⟩
        cases hfind : edges.find? (fun e => e.1 == g || e.2 == g) with
        | none =>
          obtain ⟨e, he, hpred⟩ := hex_e
          exact absurd (List.find?_eq_none.1 hfind e he) (by simp [hpred])
        | some e =>
          have he_mem : e ∈ edges := List.mem_of_find?_eq_some hfind
          have he_pred := List.find?_some hfind
          rw [hedges_eq] at he_mem
          obtain ⟨_, he_ne, he1_v, he2_v⟩ := Graph.of_mem_maximumMatching he_mem
          have hother : (if (e.1 == g) = true then e.2 else e.1) = w.1 := by
            by_cases h1 : e.1 = g
            · simp only [h1, beq_self_eq_true, ↓reduceIte]
              have he_eq : (g, e.2) = e := Prod.ext h1.symm rfl
              have hMadj : M.Adj vg ⟨e.2, he2_v⟩ :=
                (hadj_iff vg ⟨e.2, he2_v⟩).2 (Or.inl (by dsimp only [vg]; rw [he_eq]; exact he_mem))
              exact congrArg Subtype.val (hMuniq ⟨e.2, he2_v⟩ hMadj)
            · have h2 : e.2 = g := by simpa [h1] using he_pred
              simp only [beq_iff_eq, h1, ↓reduceIte]
              have he_eq : (e.1, g) = e := Prod.ext rfl h2.symm
              have hMadj : M.Adj vg ⟨e.1, he1_v⟩ :=
                (hadj_iff vg ⟨e.1, he1_v⟩).2 (Or.inr (by dsimp only [vg]; rw [he_eq]; exact he_mem))
              exact congrArg Subtype.val (hMuniq ⟨e.1, he1_v⟩ hMadj)
          dsimp only
          rw [hother, hw_eq]
          exact slotVert_div m a s hs_lt
      have hgetD : assign.getD g 0 = a := by
        rw [hassign, List.getD_eq_getElem _ _ (by simp [hg]), List.getElem_map,
          List.getElem_range]
        exact hextract
      exact ⟨a, ha, s, hs, hadj, hM_slot, hgetD⟩
    refine ⟨hlen, ?_, ?_⟩
    · intro g hg
      obtain ⟨a, ha, _, _, hadj, _, hgetD⟩ := hgood_match g hg
      dsimp only; rw [hgetD]; exact ⟨ha, hadj⟩
    · intro a ha
      set r' := capBound m (inst.bounds.getD a 0)
      have hr'_le : r' ≤ m + 1 := capBound_le m _
      let slotV : (s : ℕ) → s < r' → {v // v ∈ G.vertices} := fun s hs =>
        ⟨slotVert m a s, (mem_parityMatchingVertices_iff inst _).2 (Or.inr ⟨a, ha, s, hs, rfl⟩)⟩
      let S_good := (Finset.range r').filter fun s =>
        ∃ hs : s < r', ∃ g : ℕ, ∃ hg : g < m,
          M.Adj ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩ (slotV s hs)
      let S_int := (Finset.range r').filter fun s =>
        ¬ ∃ hs : s < r', ∃ g : ℕ, ∃ hg : g < m,
          M.Adj ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩ (slotV s hs)
      -- Step 1: `S_good.card = assign.count a`.
      have hcard_good : S_good.card = assign.count a := by
        rw [list_count_eq_card_filter_range, hlen]
        let G_a := (Finset.range m).filter fun g => assign.getD g 0 = a
        -- Biject `G_a` with `S_good`.
        have hbij : ∃ f : (g : ℕ) → g ∈ G_a → ℕ,
            (∀ g hg, f g hg ∈ S_good) ∧
            (∀ g₁ hg₁ g₂ hg₂, f g₁ hg₁ = f g₂ hg₂ → g₁ = g₂) ∧
            (∀ s ∈ S_good, ∃ g, ∃ hg : g ∈ G_a, f g hg = s) := by
          have hex_s (g : ℕ) (hg : g ∈ G_a) :
              ∃ s, ∃ hs : s < r', M.Adj ⟨g, (mem_parityMatchingVertices_iff inst g).2
                (Or.inl (Finset.mem_range.1 (Finset.mem_filter.1 hg).1))⟩ (slotV s hs) := by
            have hg_lt := Finset.mem_range.1 (Finset.mem_filter.1 hg).1
            have hga := (Finset.mem_filter.1 hg).2
            obtain ⟨a', ha', s, hs, _, hMadj, hget⟩ := hgood_match g hg_lt
            have haa' : a' = a := hget.symm.trans hga
            subst haa'
            exact ⟨s, hs, hMadj⟩
          refine ⟨fun g hg => Classical.choose (hex_s g hg), ?_, ?_, ?_⟩
          · intro g hg
            obtain ⟨hs_lt, hMadj⟩ := Classical.choose_spec (hex_s g hg)
            exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_lt,
              ⟨hs_lt, g, Finset.mem_range.1 (Finset.mem_filter.1 hg).1, hMadj⟩⟩
          · intro g₁ hg₁ g₂ hg₂ heq
            set s₁ := Classical.choose (hex_s g₁ hg₁)
            set s₂ := Classical.choose (hex_s g₂ hg₂)
            obtain ⟨hs₁_lt, hs₁_adj⟩ := Classical.choose_spec (hex_s g₁ hg₁)
            obtain ⟨hs₂_lt, hs₂_adj⟩ := Classical.choose_spec (hex_s g₂ hg₂)
            have hs12 : s₁ = s₂ := heq
            have hslot_eq : slotV s₁ hs₁_lt = slotV s₂ hs₂_lt :=
              Subtype.ext (by simp only [slotV, hs12])
            have hm1 : M.Adj (slotV s₁ hs₁_lt) ⟨g₁, _⟩ := M.adj_symm hs₁_adj
            have hm2 : M.Adj (slotV s₁ hs₁_lt) ⟨g₂, _⟩ := hslot_eq ▸ M.adj_symm hs₂_adj
            have hu := hM.1 (M.edge_vert hm1)
            have h1 := hu.unique hm1 hm2
            exact congrArg Subtype.val h1
          · intro s hs
            obtain ⟨hs_lt, g, hg_lt, hMadj⟩ := (Finset.mem_filter.1 hs).2
            obtain ⟨a', ha', s', hs', _, hMadj', hget'⟩ := hgood_match g hg_lt
            have hu := hM.1 (M.edge_vert hMadj)
            have hveq : slotV s hs_lt = ⟨slotVert m a' s', _⟩ := hu.unique hMadj hMadj'
            have hval := congrArg Subtype.val hveq
            have ⟨haa', hss'⟩ := slotVert_injective (lt_of_lt_of_le hs_lt hr'_le)
              (lt_of_lt_of_le hs' (capBound_le m _)) hval
            have hgGa : g ∈ G_a :=
              Finset.mem_filter.2 ⟨Finset.mem_range.2 hg_lt, hget'.trans haa'.symm⟩
            refine ⟨g, hgGa, ?_⟩
            obtain ⟨hspec_lt, hspec_adj⟩ := Classical.choose_spec (hex_s g hgGa)
            have hveq2 := hu.unique hspec_adj hMadj
            have ⟨_, hseq⟩ := slotVert_injective (lt_of_lt_of_le hspec_lt hr'_le)
              (lt_of_lt_of_le hs_lt hr'_le) (congrArg Subtype.val hveq2)
            exact hseq
        obtain ⟨f, hf_mem, hf_inj, hf_surj⟩ := hbij
        exact (Finset.card_bij f hf_mem hf_inj hf_surj).symm
      -- Step 2: `S_int.card % 2 = 0` via fixed-point-free involution from intra-clique `M`-edges.
      have hcard_int : S_int.card % 2 = 0 := by
        have hpartner : ∀ s ∈ S_int, ∃ s' ∈ S_int, s' ≠ s ∧
            ∃ hs : s < r', ∃ hs' : s' < r', M.Adj (slotV s hs) (slotV s' hs') := by
          intro s hs_int
          have hs_lt : s < r' := Finset.mem_range.1 (Finset.mem_filter.1 hs_int).1
          have hs_not := (Finset.mem_filter.1 hs_int).2
          obtain ⟨w, hMw, _⟩ := hM.1 (hM.2 (slotV s hs_lt))
          have hGadj : G.induced.Adj (slotV s hs_lt) w := M.adj_sub hMw
          obtain ⟨hne, hor⟩ := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).1 hGadj
          have hw_slot : ∃ s' < r', s' ≠ s ∧ w.1 = slotVert m a s' := by
            rcases hor with h1 | h1
            · rcases (mem_parityMatchingEdges_iff inst (slotVert m a s, w.1)).1 h1 with
                ⟨g, hg, _, _, _, _, _, heq⟩ | ⟨a', ha', s₁, hs₁, s₂, hs₂, hlt, heq⟩
              · injection heq with hgs _
                have := slotVert_ge m a s; change g < m at hg; omega
              · injection heq with h1' h2'
                have ⟨haa', hs1eq⟩ := slotVert_injective (lt_of_lt_of_le hs_lt hr'_le)
                  (lt_of_lt_of_le hs₁ (capBound_le m _)) h1'
                subst haa'; subst hs1eq
                exact ⟨s₂, hs₂, by omega, h2'⟩
            · rcases (mem_parityMatchingEdges_iff inst (w.1, slotVert m a s)).1 h1 with
                ⟨g, hg, a', ha', _, s', hs', heq⟩ | ⟨a', ha', s₁, hs₁, s₂, hs₂, hlt, heq⟩
              · injection heq with hgw h2'
                exfalso; apply hs_not
                have hMg : M.Adj ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩
                    (slotV s hs_lt) := by
                  have hw_eq : w = ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩ :=
                    Subtype.ext hgw
                  exact M.adj_symm (hw_eq ▸ hMw)
                exact ⟨hs_lt, g, hg, hMg⟩
              · injection heq with h1' h2'
                have ⟨haa', hs2eq⟩ := slotVert_injective (lt_of_lt_of_le hs_lt hr'_le)
                  (lt_of_lt_of_le hs₂ (capBound_le m _)) h2'
                subst haa'; subst hs2eq
                exact ⟨s₁, hs₁, by omega, h1'⟩
          obtain ⟨s', hs'_lt, hs'_ne, hw_eq⟩ := hw_slot
          have hMss' : M.Adj (slotV s hs_lt) (slotV s' hs'_lt) := by
            convert hMw using 1; exact Subtype.ext hw_eq.symm
          have hs'_int : s' ∈ S_int := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hs'_lt, ?_⟩
            rintro ⟨hs'_lt2, g, hg, hMg⟩
            have hu := hM.1 (M.edge_vert (M.adj_symm hMss'))
            have heqv := hu.unique (M.adj_symm hMss') (M.adj_symm hMg)
            have hval : slotVert m a s = g := congrArg Subtype.val heqv
            have := slotVert_ge m a s; omega
          exact ⟨s', hs'_int, hs'_ne, hs_lt, hs'_lt, hMss'⟩
        let f : ℕ → ℕ := fun s =>
          if hs : s ∈ S_int then Classical.choose (hpartner s hs) else s
        refine card_mod_two_eq_zero_of_fpf_involution S_int f ?_ ?_ ?_
        · intro s hs; simp only [f, dite_eq_left hs]
          exact (Classical.choose_spec (hpartner s hs)).1
        · intro s hs
          have hspec := Classical.choose_spec (hpartner s hs)
          set s' := Classical.choose (hpartner s hs)
          have hf1 : f s = s' := by simp [f, hs, s']
          rw [hf1]
          have hs' : s' ∈ S_int := hspec.1
          have hspec' := Classical.choose_spec (hpartner s' hs')
          have hf2 : f s' = Classical.choose (hpartner s' hs') := by simp [f, hs']
          rw [hf2]
          obtain ⟨hs_lt, hs'_lt, hM1⟩ := hspec.2.2
          obtain ⟨hs'_lt2, hs''_lt, hM2⟩ := hspec'.2.2
          have hu := hM.1 (M.edge_vert (M.adj_symm hM1))
          have heqv := hu.unique hM2 (M.adj_symm hM1)
          exact (slotVert_injective (lt_of_lt_of_le hs''_lt hr'_le)
            (lt_of_lt_of_le hs_lt hr'_le) (congrArg Subtype.val heqv)).2
        · intro s hs; simp only [f, dite_eq_left hs]
          exact (Classical.choose_spec (hpartner s hs)).2.1
      -- Step 3: `S_good.card + S_int.card = r'` and apply `capBound_iff_of_le`.
      have hpart : S_good.card + S_int.card = r' := by
        have h := Finset.card_filter_add_card_filter_not
          (s := Finset.range r')
          (p := fun s => ∃ hs : s < r', ∃ g : ℕ, ∃ hg : g < m,
            M.Adj ⟨g, (mem_parityMatchingVertices_iff inst g).2 (Or.inl hg)⟩ (slotV s hs))
        simpa [S_good, S_int] using h
      have hd_le_m : assign.count a ≤ m := by
        calc assign.count a ≤ assign.length := List.count_le_length
          _ = m := hlen
      exact (capBound_iff_of_le hd_le_m).2 ⟨by omega, by omega⟩

/-- **Completeness of `solveParityMatching`**: returns `none` iff no valid bipartite parity
matching exists. -/
theorem solveParityMatching_eq_none_iff (inst : ParityMatchingInstance) :
    solveParityMatching inst = none ↔ ¬ ∃ assign, inst.IsValidAssignment assign := by
  classical
  set G := parityMatchingToGraph inst
  set m := inst.adj.length
  set n := inst.bounds.length
  constructor
  · rintro hnone ⟨assign, hlen, hgood, hdeg⟩
    have hGnone : G.perfectMatching = none := by
      unfold solveParityMatching at hnone
      dsimp only at hnone
      cases hpm : G.perfectMatching with
      | none => rfl
      | some edges => rw [hpm] at hnone; simp at hnone
    apply (Graph.perfectMatching_eq_none_iff G).1 hGnone
    -- Construct a perfect matching of `G.induced` via an explicit fixed-point-free involution!
    let goodsOf (a : ℕ) : List ℕ := (List.range m).filter fun g => decide (assign.getD g 0 = a)
    have hgoods_nodup (a : ℕ) : (goodsOf a).Nodup := List.nodup_range.filter _
    have hgoods_len (a : ℕ) : (goodsOf a).length = assign.count a := by
      rw [list_count_eq_card_filter_range, hlen]
      have h1 : (goodsOf a).toFinset = (Finset.range m).filter fun g => assign.getD g 0 = a := by
        ext g; simp [goodsOf]
      rw [← h1, List.toFinset_card_of_nodup (hgoods_nodup a)]
    have hmem_goodsOf (a g : ℕ) : g ∈ goodsOf a ↔ g < m ∧ assign.getD g 0 = a := by
      simp [goodsOf]
    have hdeg_cap (a : ℕ) (ha : a < n) :
        assign.count a ≤ capBound m (inst.bounds.getD a 0) ∧
        assign.count a % 2 = capBound m (inst.bounds.getD a 0) % 2 := by
      have hd_le_m : assign.count a ≤ m := le_trans List.count_le_length (le_of_eq hlen)
      exact (capBound_iff_of_le hd_le_m).1 (hdeg a ha)
    let partnerVal (v : ℕ) : ℕ :=
      if v < m then
        let a := assign.getD v 0
        slotVert m a ((goodsOf a).idxOf v)
      else
        let a := (v - m) / (m + 1)
        let s := (v - m) % (m + 1)
        let d := assign.count a
        if s < d then
          (goodsOf a).getD s 0
        else if (s - d) % 2 = 0 then
          slotVert m a (s + 1)
        else
          slotVert m a (s - 1)
    have hpartner_mem : ∀ v ∈ G.vertices, partnerVal v ∈ G.vertices := by
      intro v hv
      rcases (mem_parityMatchingVertices_iff inst v).1 hv with hv_lt | ⟨a, ha, s, hs, rfl⟩
      · have hv_lt' : v < m := hv_lt
        have h1 : partnerVal v =
            slotVert m (assign.getD v 0) ((goodsOf (assign.getD v 0)).idxOf v) := by
          simp only [partnerVal, hv_lt', ↓reduceIte]
        rw [h1]
        have ha := (hgood v hv_lt).1
        have hidx_lt : (goodsOf (assign.getD v 0)).idxOf v < assign.count (assign.getD v 0) := by
          rw [← hgoods_len]
          exact List.idxOf_lt_length_of_mem ((hmem_goodsOf _ _).2 ⟨hv_lt', rfl⟩)
        have hcap := (hdeg_cap (assign.getD v 0) ha).1
        exact (mem_parityMatchingVertices_iff inst _).2
          (Or.inr ⟨assign.getD v 0, ha, _, lt_of_lt_of_le hidx_lt hcap, rfl⟩)
      · have hs' : s < capBound m (inst.bounds.getD a 0) := hs
        have hs_lt : s < m + 1 := lt_of_lt_of_le hs' (capBound_le m _)
        have hge : ¬ slotVert m a s < m := by have := slotVert_ge m a s; omega
        have hdiv : (slotVert m a s - m) / (m + 1) = a := slotVert_div m a s hs_lt
        have hmod : (slotVert m a s - m) % (m + 1) = s := slotVert_mod m a s hs_lt
        obtain ⟨hcap1, hcap2⟩ := hdeg_cap a ha
        change partnerVal (slotVert m a s) ∈ G.vertices
        simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod]
        split_ifs with hsd hpar
        · have hmem : (goodsOf a).getD s 0 ∈ goodsOf a := by
            rw [List.getD_eq_getElem _ _ (by rw [hgoods_len]; exact hsd)]
            exact List.getElem_mem _
          exact (mem_parityMatchingVertices_iff inst _).2 (Or.inl ((hmem_goodsOf a _).1 hmem).1)
        · exact (mem_parityMatchingVertices_iff inst _).2
            (Or.inr ⟨a, ha, s + 1, by change s + 1 < capBound m (inst.bounds.getD a 0); omega, rfl⟩)
        · exact (mem_parityMatchingVertices_iff inst _).2
            (Or.inr ⟨a, ha, s - 1, by change s - 1 < capBound m (inst.bounds.getD a 0); omega, rfl⟩)
    have hpartner_inv : ∀ v ∈ G.vertices, partnerVal (partnerVal v) = v := by
      intro v hv
      rcases (mem_parityMatchingVertices_iff inst v).1 hv with hv_lt | ⟨a, ha, s, hs, rfl⟩
      · have hv_lt' : v < m := hv_lt
        set a := assign.getD v 0
        set s := (goodsOf a).idxOf v
        have ha : a < n := (hgood v hv_lt).1
        have hmem_v : v ∈ goodsOf a := (hmem_goodsOf a v).2 ⟨hv_lt', rfl⟩
        have hs_lt_d : s < assign.count a := by
          rw [← hgoods_len]; exact List.idxOf_lt_length_of_mem hmem_v
        have hs_lt_cap : s < capBound m (inst.bounds.getD a 0) :=
          lt_of_lt_of_le hs_lt_d (hdeg_cap a ha).1
        have hs_lt : s < m + 1 := lt_of_lt_of_le hs_lt_cap (capBound_le m _)
        have hp1 : partnerVal v = slotVert m a s := by
          simp only [partnerVal, hv_lt', ↓reduceIte, a, s]
        rw [hp1]
        have hge : ¬ slotVert m a s < m := by have := slotVert_ge m a s; omega
        simp only [partnerVal, hge, ↓reduceIte, slotVert_div m a s hs_lt,
          slotVert_mod m a s hs_lt, hs_lt_d]
        rw [List.getD_eq_getElem _ _ (by rw [hgoods_len]; exact hs_lt_d)]
        exact List.getElem_idxOf (by rw [hgoods_len]; exact hs_lt_d)
      · have hs' : s < capBound m (inst.bounds.getD a 0) := hs
        have hs_lt : s < m + 1 := lt_of_lt_of_le hs' (capBound_le m _)
        have hge : ¬ slotVert m a s < m := by have := slotVert_ge m a s; omega
        have hdiv : (slotVert m a s - m) / (m + 1) = a := slotVert_div m a s hs_lt
        have hmod : (slotVert m a s - m) % (m + 1) = s := slotVert_mod m a s hs_lt
        obtain ⟨hcap1, hcap2⟩ := hdeg_cap a ha
        change partnerVal (partnerVal (slotVert m a s)) = slotVert m a s
        by_cases hsd : s < assign.count a
        · have hp1 : partnerVal (slotVert m a s) = (goodsOf a).getD s 0 := by
            simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod, hsd]
          rw [hp1]
          have hsd' : s < (goodsOf a).length := by rw [hgoods_len]; exact hsd
          rw [List.getD_eq_getElem _ _ hsd']
          set g := (goodsOf a)[s]'hsd'
          have hg_mem : g ∈ goodsOf a := List.getElem_mem hsd'
          have ⟨hg_lt, hg_a⟩ := (hmem_goodsOf a g).1 hg_mem
          simp only [partnerVal, hg_lt, ↓reduceIte, hg_a]
          have hidx : (goodsOf a).idxOf g = s :=
            List.Nodup.idxOf_getElem (hgoods_nodup a) s hsd'
          rw [hidx]
        · by_cases hpar : (s - assign.count a) % 2 = 0
          · have hp1 : partnerVal (slotVert m a s) = slotVert m a (s + 1) := by
              simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod, hsd, hpar]
            rw [hp1]
            have hs1_lt_cap : s + 1 < capBound m (inst.bounds.getD a 0) := by omega
            have hs1_lt : s + 1 < m + 1 := lt_of_lt_of_le hs1_lt_cap (capBound_le m _)
            have hge1 : ¬ slotVert m a (s + 1) < m := by have := slotVert_ge m a (s + 1); omega
            have hnsd1 : ¬ s + 1 < assign.count a := by omega
            have hnpar1 : ¬ (s + 1 - assign.count a) % 2 = 0 := by omega
            simp only [partnerVal, hge1, ↓reduceIte, slotVert_div m a (s + 1) hs1_lt,
              slotVert_mod m a (s + 1) hs1_lt, hnsd1, hnpar1]
            have : s + 1 - 1 = s := by omega
            rw [this]
          · have hp1 : partnerVal (slotVert m a s) = slotVert m a (s - 1) := by
              simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod, hsd, hpar]
            rw [hp1]
            have hs1_lt : s - 1 < m + 1 := by omega
            have hge1 : ¬ slotVert m a (s - 1) < m := by have := slotVert_ge m a (s - 1); omega
            have hnsd1 : ¬ s - 1 < assign.count a := by omega
            have hpar1 : (s - 1 - assign.count a) % 2 = 0 := by omega
            simp only [partnerVal, hge1, ↓reduceIte, slotVert_div m a (s - 1) hs1_lt,
              slotVert_mod m a (s - 1) hs1_lt, hnsd1, hpar1]
            have : s - 1 + 1 = s := by omega
            rw [this]
    have hpartner_adj : ∀ v ∈ G.vertices,
        v ≠ partnerVal v ∧
        ((v, partnerVal v) ∈ G.edges ∨ (partnerVal v, v) ∈ G.edges) := by
      intro v hv
      rcases (mem_parityMatchingVertices_iff inst v).1 hv with hv_lt | ⟨a, ha, s, hs, rfl⟩
      · have hv_lt' : v < m := hv_lt
        set a := assign.getD v 0
        set s := (goodsOf a).idxOf v
        have ⟨ha, hadj⟩ := hgood v hv_lt
        have hs_lt_d : s < assign.count a := by
          rw [← hgoods_len]
          exact List.idxOf_lt_length_of_mem ((hmem_goodsOf a v).2 ⟨hv_lt', rfl⟩)
        have hs_lt_cap : s < capBound m (inst.bounds.getD a 0) :=
          lt_of_lt_of_le hs_lt_d (hdeg_cap a ha).1
        have hp1 : partnerVal v = slotVert m a s := by
          simp only [partnerVal, hv_lt', ↓reduceIte, a, s]
        rw [hp1]
        refine ⟨by have := slotVert_ge m a s; omega, Or.inl ?_⟩
        exact (mem_parityMatchingEdges_iff inst _).2
          (Or.inl ⟨v, hv_lt, a, ha, hadj, s, hs_lt_cap, rfl⟩)
      · have hs' : s < capBound m (inst.bounds.getD a 0) := hs
        have hs_lt : s < m + 1 := lt_of_lt_of_le hs' (capBound_le m _)
        have hge : ¬ slotVert m a s < m := by have := slotVert_ge m a s; omega
        have hdiv : (slotVert m a s - m) / (m + 1) = a := slotVert_div m a s hs_lt
        have hmod : (slotVert m a s - m) % (m + 1) = s := slotVert_mod m a s hs_lt
        obtain ⟨hcap1, hcap2⟩ := hdeg_cap a ha
        change slotVert m a s ≠ partnerVal (slotVert m a s) ∧
          ((slotVert m a s, partnerVal (slotVert m a s)) ∈ G.edges ∨
           (partnerVal (slotVert m a s), slotVert m a s) ∈ G.edges)
        by_cases hsd : s < assign.count a
        · have hp1 : partnerVal (slotVert m a s) = (goodsOf a).getD s 0 := by
            simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod, hsd]
          rw [hp1]
          have hsd' : s < (goodsOf a).length := by rw [hgoods_len]; exact hsd
          rw [List.getD_eq_getElem _ _ hsd']
          set g := (goodsOf a)[s]'hsd'
          have ⟨hg_lt, hg_a⟩ := (hmem_goodsOf a g).1 (List.getElem_mem hsd')
          have hadj : (inst.adj.getD g []).getD a false = true := hg_a ▸ (hgood g hg_lt).2
          refine ⟨by have := slotVert_ge m a s; omega, Or.inr ?_⟩
          exact (mem_parityMatchingEdges_iff inst _).2
            (Or.inl ⟨g, hg_lt, a, ha, hadj, s, hs, rfl⟩)
        · by_cases hpar : (s - assign.count a) % 2 = 0
          · have hp1 : partnerVal (slotVert m a s) = slotVert m a (s + 1) := by
              simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod, hsd, hpar]
            rw [hp1]
            refine ⟨by unfold slotVert; omega, Or.inl ?_⟩
            exact (mem_parityMatchingEdges_iff inst _).2
              (Or.inr ⟨a, ha, s, hs, s + 1,
                by change s + 1 < capBound m (inst.bounds.getD a 0); omega, by omega, rfl⟩)
          · have hp1 : partnerVal (slotVert m a s) = slotVert m a (s - 1) := by
              simp only [partnerVal, hge, ↓reduceIte, hdiv, hmod, hsd, hpar]
            rw [hp1]
            refine ⟨by unfold slotVert; omega, Or.inr ?_⟩
            exact (mem_parityMatchingEdges_iff inst _).2
              (Or.inr ⟨a, ha, s - 1, by omega, s, hs, by omega, rfl⟩)
    let partner : {v // v ∈ G.vertices} → {v // v ∈ G.vertices} :=
      fun u => ⟨partnerVal u.1, hpartner_mem u.1 u.2⟩
    let M : G.induced.Subgraph :=
      { verts := Set.univ
        Adj := fun u w => w = partner u
        adj_sub := fun {u w} h => by
          subst h
          exact (Graph.induced_adj.trans Graph.toSimpleGraph_adj).2 (hpartner_adj u.1 u.2)
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun {u w} h => by
          subst h; exact Subtype.ext (hpartner_inv u.1 u.2).symm⟩ }
    refine ⟨M, ?_, fun _ => Set.mem_univ _⟩
    intro u _
    exact ⟨partner u, rfl, fun w hw => hw⟩
  · intro hno
    cases h : solveParityMatching inst with
    | none => rfl
    | some assign => exact absurd ⟨assign, solveParityMatching_spec h⟩ hno

/-! ### Native Multitape Turing Machine Polynomial-Time Certificates -/

/-- The capped parity-preserving degree bound `capBound m r` is polynomial-time in unary from
`(m : encUnary, r : encNat)`. -/
theorem computableInPolyTime_capBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => capBound p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
      (encPair encUnary encNat) encUnary := ComputableInPolyTime.fst _ _
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
      (encPair encUnary encNat) encNat := ComputableInPolyTime.snd _ _
  have hm1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1)
      (encPair encUnary encNat) encUnary :=
    ComputableInPolyTime.unary_add.comp (hm.prod (ComputableInPolyTime.const 1))
  have hr' : ComputableInPolyTime (fun p : ℕ × ℕ => min (p.1 + 1) p.2)
      (encPair encUnary encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' hm1 hr
  have hbit1 : ComputableInPolyTime (fun p : ℕ × ℕ => min (p.1 + 1) p.2 % 2 == 1)
      (encPair encUnary encNat) encBool := by
    have hmod : ComputableInPolyTime (fun p : ℕ × ℕ => min (p.1 + 1) p.2 % 2)
        (encPair encUnary encNat) encUnary :=
      ComputableInPolyTime.unary_mod.comp (hr'.prod (ComputableInPolyTime.const 2))
    exact ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 1)
  have hbit2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2.testBit 0)
      (encPair encUnary encNat) encBool :=
    ComputableInPolyTime.binary_testBit hr (ComputableInPolyTime.const 0)
  have hcond : ComputableInPolyTime
      (fun p : ℕ × ℕ => (min (p.1 + 1) p.2 % 2 == 1) == p.2.testBit 0)
      (encPair encUnary encNat) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun b : Bool × Bool => b.1 == b.2).comp (hbit1.prod hbit2)
  simpa only [capBound] using hcond.ite hr' hm

private theorem computableInPolyTime_instBounds :
    ComputableInPolyTime ParityMatchingInstance.bounds encParityMatchingInstance (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) (encList (encList encBool))).comp
    (ComputableInPolyTime.of_eq (encIn := encParityMatchingInstance)
      (encOut := encPair (encList encNat) (encList (encList encBool)))
      (f := fun inst : ParityMatchingInstance => (inst.bounds, inst.adj)) fun _ => rfl)

private theorem computableInPolyTime_instAdj :
    ComputableInPolyTime ParityMatchingInstance.adj encParityMatchingInstance
      (encList (encList encBool)) :=
  (ComputableInPolyTime.snd (encList encNat) (encList (encList encBool))).comp
    (ComputableInPolyTime.of_eq (encIn := encParityMatchingInstance)
      (encOut := encPair (encList encNat) (encList (encList encBool)))
      (f := fun inst : ParityMatchingInstance => (inst.bounds, inst.adj)) fun _ => rfl)

/-- Constructing the Tutte clique-gadget graph `parityMatchingToGraph` is native polynomial-time. -/
theorem computableInPolyTime_parityMatchingToGraph :
    ComputableInPolyTime parityMatchingToGraph encParityMatchingInstance encGraph := by
  have hB := computableInPolyTime_instBounds
  have hA := computableInPolyTime_instAdj
  have hm : ComputableInPolyTime (fun inst : ParityMatchingInstance => inst.adj.length)
      encParityMatchingInstance encUnary :=
    (ComputableInPolyTime.length (encList encBool)).comp hA
  have hn : ComputableInPolyTime (fun inst : ParityMatchingInstance => inst.bounds.length)
      encParityMatchingInstance encUnary :=
    (ComputableInPolyTime.length encNat).comp hB
  have hcap_at : ComputableInPolyTime
      (fun p : ParityMatchingInstance × ℕ => capBound p.1.adj.length (p.1.bounds.getD p.2 0))
      (encPair encParityMatchingInstance encUnary) encUnary := by
    have hm' := hm.comp (ComputableInPolyTime.fst encParityMatchingInstance encUnary)
    have hget : ComputableInPolyTime
        (fun p : ParityMatchingInstance × ℕ => p.1.bounds.getD p.2 0)
        (encPair encParityMatchingInstance encUnary) encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) 0).comp
        ((hB.comp (ComputableInPolyTime.fst encParityMatchingInstance encUnary)).prod
          (ComputableInPolyTime.snd encParityMatchingInstance encUnary))
    exact computableInPolyTime_capBound.comp (hm'.prod hget)
  have hslot_nat : ComputableInPolyTime
      (fun p : (ParityMatchingInstance × ℕ) × ℕ => slotVert p.1.1.adj.length p.1.2 p.2)
      (encPair (encPair encParityMatchingInstance encUnary) encUnary) encNat := by
    let encS := encPair (encPair encParityMatchingInstance encUnary) encUnary
    have hm' : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.1.1.adj.length) encS encUnary :=
      hm.comp ((ComputableInPolyTime.fst encParityMatchingInstance encUnary).comp
        (ComputableInPolyTime.fst (encPair encParityMatchingInstance encUnary) encUnary))
    have ha' : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.1.2) encS encUnary :=
      (ComputableInPolyTime.snd encParityMatchingInstance encUnary).comp
        (ComputableInPolyTime.fst (encPair encParityMatchingInstance encUnary) encUnary)
    have hs' : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.2) encS encUnary :=
      ComputableInPolyTime.snd (encPair encParityMatchingInstance encUnary) encUnary
    have hu : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => slotVert p.1.1.adj.length p.1.2 p.2) encS
        encUnary := by
      unfold slotVert
      have hm1 := ComputableInPolyTime.unary_add.comp (hm'.prod (ComputableInPolyTime.const 1))
      have hmul := ComputableInPolyTime.unary_mul.comp (ha'.prod hm1)
      have hadd1 := ComputableInPolyTime.unary_add.comp (hm'.prod hmul)
      exact ComputableInPolyTime.unary_add.comp (hadd1.prod hs')
    exact ComputableInPolyTime.unary_to_binary.comp hu
  -- 1. Vertices list.
  have hverts : ComputableInPolyTime parityMatchingVertices encParityMatchingInstance
      (encList encNat) := by
    have hrange_m : ComputableInPolyTime
        (fun inst : ParityMatchingInstance => List.range inst.adj.length)
        encParityMatchingInstance (encList encNat) := by
      have hr1 := ComputableInPolyTime.range.comp hm
      have hconv : ComputableInPolyTime (fun l : List ℕ => l.map fun x => x)
          (encList encUnary) (encList encNat) :=
        ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
          ComputableInPolyTime.unary_to_binary
      simpa only [Function.comp_def, List.map_id'] using hconv.comp hr1
    have hslots : ComputableInPolyTime
        (fun inst : ParityMatchingInstance =>
          (List.range inst.bounds.length).flatMap fun a =>
            (List.range (capBound inst.adj.length (inst.bounds.getD a 0))).map
              fun s => slotVert inst.adj.length a s)
        encParityMatchingInstance (encList encNat) := by
      apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
      apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hcap_at)
      exact hslot_nat
    exact ComputableInPolyTime.listAppend' hrange_m hslots
  -- 2. Edges list (`bipEdges ++ cliqueEdges`).
  have hbip : ComputableInPolyTime
      (fun inst : ParityMatchingInstance =>
        (List.range inst.adj.length).flatMap fun g =>
          (List.range inst.bounds.length).flatMap fun a =>
            if (inst.adj.getD g []).getD a false then
              (List.range (capBound inst.adj.length (inst.bounds.getD a 0))).map
                fun s => (g, slotVert inst.adj.length a s)
            else [])
      encParityMatchingInstance (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm)
    apply ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.range.comp hn).comp (ComputableInPolyTime.fst _ _))
    -- Condition `(inst.adj.getD g []).getD a false`
    have hinst : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.1.1)
        (encPair (encPair encParityMatchingInstance encUnary) encUnary) encParityMatchingInstance :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hg_u : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.1.2)
        (encPair (encPair encParityMatchingInstance encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have ha_u : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.2)
        (encPair (encPair encParityMatchingInstance encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hrow : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => p.1.1.adj.getD p.1.2 [])
        (encPair (encPair encParityMatchingInstance encUnary) encUnary) (encList encBool) :=
      (ComputableInPolyTime.listGetD (encA := encList encBool) []).comp ((hA.comp hinst).prod hg_u)
    have hcond : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ => (p.1.1.adj.getD p.1.2 []).getD p.2 false)
        (encPair (encPair encParityMatchingInstance encUnary) encUnary) encBool :=
      (ComputableInPolyTime.listGetD (encA := encBool) false).comp (hrow.prod ha_u)
    have hthen : ComputableInPolyTime
        (fun p : (ParityMatchingInstance × ℕ) × ℕ =>
          (List.range (capBound p.1.1.adj.length (p.1.1.bounds.getD p.2 0))).map
            fun s => (p.1.2, slotVert p.1.1.adj.length p.2 s))
        (encPair (encPair encParityMatchingInstance encUnary) encUnary)
        (encList (encPair encNat encNat)) := by
      have hcap' := hcap_at.comp (hinst.prod ha_u)
      apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hcap')
      let encP := encPair (encPair encParityMatchingInstance encUnary) encUnary
      let encQ := encPair encP encUnary
      have hg_b : ComputableInPolyTime
          (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ => q.1.1.2) encQ encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (hg_u.comp (ComputableInPolyTime.fst encP encUnary))
      have hsv_b : ComputableInPolyTime
          (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ =>
            slotVert q.1.1.1.adj.length q.1.2 q.2) encQ encNat :=
        hslot_nat.comp
          (((hinst.comp (ComputableInPolyTime.fst encP encUnary)).prod
            (ha_u.comp (ComputableInPolyTime.fst encP encUnary))).prod
            (ComputableInPolyTime.snd encP encUnary))
      exact hg_b.prod hsv_b
    exact hcond.ite hthen (ComputableInPolyTime.const [])
  have hclique : ComputableInPolyTime
      (fun inst : ParityMatchingInstance =>
        (List.range inst.bounds.length).flatMap fun a =>
          let r' := capBound inst.adj.length (inst.bounds.getD a 0)
          (List.range r').flatMap fun s₁ =>
            (List.range r').flatMap fun s₂ =>
              if s₁ < s₂ then [(slotVert inst.adj.length a s₁, slotVert inst.adj.length a s₂)]
              else [])
      encParityMatchingInstance (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hcap_at)
    apply ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.range.comp hcap_at).comp
        (ComputableInPolyTime.fst (encPair encParityMatchingInstance encUnary) encUnary))
    let encP := encPair (encPair encParityMatchingInstance encUnary) encUnary
    let encQ := encPair encP encUnary
    have hs1 : ComputableInPolyTime
        (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd (encPair encParityMatchingInstance encUnary) encUnary).comp
        (ComputableInPolyTime.fst encP encUnary)
    have hs2 : ComputableInPolyTime
        (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have hlt : ComputableInPolyTime
        (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ => decide (q.1.2 < q.2)) encQ encBool :=
      ComputableInPolyTime.unary_lt' hs1 hs2
    have hpair_sv : ComputableInPolyTime
        (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ =>
          [(slotVert q.1.1.1.adj.length q.1.1.2 q.1.2,
            slotVert q.1.1.1.adj.length q.1.1.2 q.2)]) encQ
        (encList (encPair encNat encNat)) := by
      have h1 : ComputableInPolyTime
          (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ =>
            slotVert q.1.1.1.adj.length q.1.1.2 q.1.2) encQ encNat :=
        hslot_nat.comp (ComputableInPolyTime.fst encP encUnary)
      have h2 : ComputableInPolyTime
          (fun q : ((ParityMatchingInstance × ℕ) × ℕ) × ℕ =>
            slotVert q.1.1.1.adj.length q.1.1.2 q.2) encQ encNat :=
        hslot_nat.comp
          (((ComputableInPolyTime.fst (encPair encParityMatchingInstance encUnary) encUnary).comp
            (ComputableInPolyTime.fst encP encUnary)).prod
            (ComputableInPolyTime.snd encP encUnary))
      exact ComputableInPolyTime.cons' (h1.prod h2) (ComputableInPolyTime.const [])
    simpa only [decide_eq_true_eq] using hlt.ite hpair_sv (ComputableInPolyTime.const [])
  have hedges : ComputableInPolyTime parityMatchingEdges encParityMatchingInstance
      (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend' hbip hclique
  exact encGraph_mk_polyTime hverts hedges

/-- Decoding `extractGoodAgent` from `(m : encUnary, edges : encMatching)` and `g : encUnary` is
native polynomial-time. -/
theorem computableInPolyTime_extractGoodAgent :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => extractGoodAgent p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary Graph.encMatching) encUnary) encNat := by
  have hm_u : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1)
      (encPair (encPair encUnary Graph.encMatching) encUnary) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
      (encPair (encPair encUnary Graph.encMatching) encUnary) Graph.encMatching :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hg_b : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.2)
      (encPair (encPair encUnary Graph.encMatching) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.find? fun e => e.1 == p.2 || e.2 == p.2)
      (encPair (encPair encUnary Graph.encMatching) encUnary)
      (encOption (encPair encNat encNat)) := by
    apply ComputableInPolyTime.findWithInput hedges
    let encQ :=
      encPair (encPair (encPair encUnary Graph.encMatching) encUnary) (encPair encNat encNat)
    have he1 : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have he2 : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hg' : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat :=
      hg_b.comp (ComputableInPolyTime.fst _ _)
    have hb1 : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.2) encQ encBool :=
      he1.beq hg'
    have hb2 : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.2 == q.1.2) encQ encBool :=
      he2.beq hg'
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun b : Bool × Bool => b.1 || b.2).comp (hb1.prod hb2)
  have hdec : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        ((if q.2.1 == q.1.2 then q.2.2 else q.2.1) - q.1.1.1) / (q.1.1.1 + 1))
      (encPair (encPair (encPair encUnary Graph.encMatching) encUnary) (encPair encNat encNat))
      encNat := by
    let encQ :=
      encPair (encPair (encPair encUnary Graph.encMatching) encUnary) (encPair encNat encNat)
    have he1 : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have he2 : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hg' : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat :=
      hg_b.comp (ComputableInPolyTime.fst _ _)
    have hm_b : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1.1) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hm_u.comp (ComputableInPolyTime.fst _ _))
    have hm1_b := ComputableInPolyTime.binary_add' hm_b (ComputableInPolyTime.const 1)
    have hother := (he1.beq hg').ite he2 he1
    have hsub := ComputableInPolyTime.binary_sub' hother hm_b
    exact ComputableInPolyTime.binary_divMod.fst'.comp (hsub.prod hm1_b)
  have hopt := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (ℕ × List (ℕ × ℕ)) × ℕ) (e : ℕ × ℕ) =>
      ((if e.1 == p.2 then e.2 else e.1) - p.1.1) / (p.1.1 + 1))
    hfind (ComputableInPolyTime.const 0) hdec
  convert hopt using 1
  funext p
  unfold extractGoodAgent
  cases p.1.2.find? fun e => e.1 == p.2 || e.2 == p.2 <;> rfl

/-- **Native multitape Turing machine polynomial-time certificate** for `solveParityMatching`. -/
theorem computableInPolyTime_solveParityMatching :
    ComputableInPolyTime solveParityMatching encParityMatchingInstance
      (encOption (encList encNat)) := by
  have hpm : ComputableInPolyTime
      (fun inst : ParityMatchingInstance => (parityMatchingToGraph inst).perfectMatching)
      encParityMatchingInstance (encOption Graph.encMatching) :=
    Graph.computableInPolyTime_perfectMatching.comp computableInPolyTime_parityMatchingToGraph
  have hm : ComputableInPolyTime (fun inst : ParityMatchingInstance => inst.adj.length)
      encParityMatchingInstance encUnary :=
    (ComputableInPolyTime.length (encList encBool)).comp computableInPolyTime_instAdj
  have hsome : ComputableInPolyTime
      (fun p : ParityMatchingInstance × List (ℕ × ℕ) =>
        some ((List.range p.1.adj.length).map (extractGoodAgent p.1.adj.length p.2)))
      (encPair encParityMatchingInstance Graph.encMatching) (encOption (encList encNat)) := by
    apply (ComputableInPolyTime.optionSome (encList encNat)).comp
    have hm' := hm.comp (ComputableInPolyTime.fst encParityMatchingInstance Graph.encMatching)
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm')
    have harg : ComputableInPolyTime
        (fun q : (ParityMatchingInstance × List (ℕ × ℕ)) × ℕ =>
          ((q.1.1.adj.length, q.1.2), q.2)) _
        (encPair (encPair encUnary Graph.encMatching) encUnary) :=
      ((hm'.comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.snd _ _)
    exact computableInPolyTime_extractGoodAgent.comp harg
  have hopt := ComputableInPolyTime.optionElimWithInput
    (body := fun (inst : ParityMatchingInstance) (edges : List (ℕ × ℕ)) =>
      some ((List.range inst.adj.length).map (extractGoodAgent inst.adj.length edges)))
    hpm (ComputableInPolyTime.const none) hsome
  convert hopt using 1
  funext inst
  unfold solveParityMatching
  dsimp only
  cases (parityMatchingToGraph inst).perfectMatching <;> rfl

end

end Papers.arxiv_2411_06924
