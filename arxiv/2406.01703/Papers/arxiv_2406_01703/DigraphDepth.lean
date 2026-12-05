module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat

/-!
# Directed Graph Reachability, Depth, and Root Ensembles

This module formalizes the directed graph infrastructure for the time-delayed Kuramoto model with
non-universal interactions (Carty, Choi, Cicolani, and Pignotti, `arXiv:2406.01703v1`, Sections 1,
2, 3, 4, and 5.2) on top of `PaperLib.Combinatorics.Digraph.Metric`
(`Digraph.IsStronglyConnected`, `Digraph.dist`, `Digraph.diam`, `Digraph.outDegree`,
`Digraph.outNeighborSet`, `Digraph.reverse`, and `Digraph.mapEquiv`).

## Main declarations

* `Papers.«arxiv-2406.01703».influenceNeighbors`, `adjIndicator`: finite influence neighborhoods
  `{j | G.Adj i j}` (bridged to `G.outNeighborSet` and `G.outDegree`) and `(0, 1)`-adjacency
  indicators for a finite digraph `G : Digraph (Fin N)`.
* `Papers.«arxiv-2406.01703».IsRoot`, `IsGeneralRoot`: root oscillators and general root ensembles.
* `Papers.«arxiv-2406.01703».dist_le_pred`, `diam_le_pred`, `diam_pos`,
  `exists_adj_dist_eq_add_one`: upper bound `G.diam ≤ N - 1`, positivity `0 < G.diam` for `N ≥ 2`,
  and shortest-path predecessor decomposition `G.dist i j = G.dist i k + 1` on strongly connected
  digraphs.
* `Papers.«arxiv-2406.01703».not_isGeneralRoot_Ici_of_isStronglyConnected`,
  `not_isGeneralRoot_Iic_of_isStronglyConnected`,
  `influenceNeighbors_nonempty_of_isStronglyConnected`,
  `exists_inEdge_of_isStronglyConnected`: cut-exit and non-isolation properties of strongly
  connected digraphs used in the ensemble construction and frequency-synchronization path induction.
* `Papers.«arxiv-2406.01703».IsAllToAll`, `directedCycleDigraph`: all-to-all digraphs (`G.diam = 1`
  for `N ≥ 2`) and the loopless directed cycle on `Fin N`.

## Source correspondence

* Section 1: influence neighborhoods `𝒩_i` (`influenceNeighbors`, `Digraph.outNeighborSet`),
  cardinalities `N_i = |𝒩_i|` (`Digraph.outDegree`), adjacency matrix `(χ_{ij})` (`adjIndicator`),
  shortest-path distance `d(i, j)` (`Digraph.dist`), strong connectivity
  (`Digraph.IsStronglyConnected`), and digraph depth `γ = max_{i, j} d(i, j) ≤ N - 1`
  (`Digraph.diam`, `diam_le_pred`).
* Section 2, Definition 2.1 (`\label{Root and General Root}`): `IsRoot` and `IsGeneralRoot`.
* Section 2, Steps II–III: non-existence of proper suffix/prefix general roots in strongly connected
  digraphs.
* Section 3: existence of incoming and outgoing arcs on strongly connected digraphs with `N ≥ 2`,
  and shortest-path predecessor step `d(i, j) = d(i, k) + 1` (`exists_adj_dist_eq_add_one`).
* Sections 4 and 5.2: `IsAllToAll` (`IsAllToAll.diam_eq_one` for `N ≥ 2`) and `directedCycleDigraph`
  (Fig. 3, `\label{fig:digraph}`).
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Finset Relation TauCeti

/-! ### Influence Neighborhoods and Adjacency Indicator -/

/-- The finite set of vertices `j` that directly influence vertex `i` in `G` (`G.Adj i j`). -/
noncomputable def influenceNeighbors {N : ℕ} (G : Digraph (Fin N)) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (G.Adj i)

theorem influenceNeighbors_def {N : ℕ} (G : Digraph (Fin N)) (i : Fin N) :
    influenceNeighbors G i = by classical exact Finset.univ.filter (G.Adj i) :=
  rfl

@[simp, grind =]
theorem mem_influenceNeighbors {N : ℕ} (G : Digraph (Fin N)) (i j : Fin N) :
    j ∈ influenceNeighbors G i ↔ G.Adj i j := by
  classical
  simp [influenceNeighbors]

/-- The carrier set of `influenceNeighbors G i` agrees with `G.outNeighborSet i`. -/
@[simp]
theorem coe_influenceNeighbors {N : ℕ} (G : Digraph (Fin N)) (i : Fin N) :
    (influenceNeighbors G i : Set (Fin N)) = G.outNeighborSet i := by
  ext j
  simp

/-- The cardinality of `influenceNeighbors G i` equals `G.outDegree i`. -/
@[simp]
theorem card_influenceNeighbors {N : ℕ} (G : Digraph (Fin N)) (i : Fin N) :
    (influenceNeighbors G i).card = G.outDegree i := by
  rw [Digraph.outDegree_def, ← coe_influenceNeighbors, Set.ncard_coe_finset]

/-- For an irreflexive digraph on `Fin N`, every vertex has at most `N - 1` influencing
neighbors (`G.outDegree i ≤ N - 1`). -/
theorem outDegree_le_pred {N : ℕ} (G : Digraph (Fin N)) [Std.Irrefl G.Adj] (i : Fin N) :
    G.outDegree i ≤ N - 1 := by
  have hsub : influenceNeighbors G i ⊆ Finset.univ.erase i := by
    intro j hj
    rw [mem_influenceNeighbors] at hj
    exact Finset.mem_erase.mpr ⟨fun hij ↦ Std.Irrefl.irrefl i (hij ▸ hj), Finset.mem_univ j⟩
  calc
    G.outDegree i = (influenceNeighbors G i).card := (card_influenceNeighbors G i).symm
    _ ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    _ = N - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- If `G.Adj i j`, then vertex `i` has positive `G.outDegree i`. -/
private lemma outDegree_pos_of_adj {N : ℕ} {G : Digraph (Fin N)} {i j : Fin N} (h : G.Adj i j) :
    0 < G.outDegree i :=
  G.outDegree_pos_iff.mpr ⟨j, h⟩

/-- The `(0, 1)`-adjacency indicator `χ_{ij}` of `G`: `1` if `G.Adj i j`, and `0` otherwise. -/
noncomputable def adjIndicator {N : ℕ} (G : Digraph (Fin N)) (i j : Fin N) : ℝ := by
  classical
  exact if G.Adj i j then 1 else 0

theorem adjIndicator_def {N : ℕ} (G : Digraph (Fin N)) (i j : Fin N) :
    adjIndicator G i j = by classical exact if G.Adj i j then 1 else 0 :=
  rfl

@[simp]
theorem adjIndicator_self {N : ℕ} (G : Digraph (Fin N)) [Std.Irrefl G.Adj] (i : Fin N) :
    adjIndicator G i i = 0 := by
  classical
  simp [adjIndicator, Std.Irrefl.irrefl i]

theorem adjIndicator_nonneg {N : ℕ} (G : Digraph (Fin N)) (i j : Fin N) :
  0 ≤ adjIndicator G i j := by
  classical
  rw [adjIndicator_def]
  split_ifs <;> norm_num

theorem adjIndicator_le_one {N : ℕ} (G : Digraph (Fin N)) (i j : Fin N) :
    adjIndicator G i j ≤ 1 := by
  classical
  rw [adjIndicator_def]
  split_ifs <;> norm_num

/-- The sum of the adjacency indicators `χ_{ij}` over `j : Fin N` equals `G.outDegree i`. -/
theorem sum_adjIndicator_eq_outDegree {N : ℕ} (G : Digraph (Fin N)) (i : Fin N) :
    ∑ j : Fin N, adjIndicator G i j = G.outDegree i := by
  classical
  rw [← card_influenceNeighbors]
  simp only [adjIndicator, influenceNeighbors]
  rw [Finset.sum_boole]

/-! ### Root and General Root -/

/-- Vertex `k` is a root of `G` if no vertex `j ≠ k` directly influences `k`. -/
def IsRoot {N : ℕ} (G : Digraph (Fin N)) (k : Fin N) : Prop :=
  ∀ j : Fin N, j ≠ k → ¬ G.Adj k j

theorem isRoot_def {N : ℕ} (G : Digraph (Fin N)) (k : Fin N) :
    IsRoot G k ↔ ∀ j : Fin N, j ≠ k → ¬ G.Adj k j :=
  Iff.rfl

/-- Under irreflexivity, `k` is a root if and only if `influenceNeighbors G k` is empty. -/
theorem isRoot_iff_influenceNeighbors_eq_empty {N : ℕ} (G : Digraph (Fin N)) [Std.Irrefl G.Adj]
    (k : Fin N) : IsRoot G k ↔ influenceNeighbors G k = ∅ := by
  rw [isRoot_def, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h j hj ↦ ?_, fun h j _ hadj ↦ h j ((mem_influenceNeighbors G k j).mpr hadj)⟩
  rw [mem_influenceNeighbors] at hj
  exact h j (fun hjk ↦ Std.Irrefl.irrefl k (hjk ▸ hj)) hj

/-- The index interval `[l, k]` is a general root of `G` if no vertex outside `[l, k]` directly
influences any vertex inside `[l, k]`. -/
def IsGeneralRoot {N : ℕ} (G : Digraph (Fin N)) (l k : Fin N) : Prop :=
  ∀ i : Fin N, l ≤ i → i ≤ k → ∀ j : Fin N, ¬ (l ≤ j ∧ j ≤ k) → ¬ G.Adj i j

theorem isGeneralRoot_def {N : ℕ} (G : Digraph (Fin N)) (l k : Fin N) :
    IsGeneralRoot G l k ↔
      ∀ i : Fin N, l ≤ i → i ≤ k → ∀ j : Fin N, ¬ (l ≤ j ∧ j ≤ k) → ¬ G.Adj i j :=
  Iff.rfl

/-- For `0 < N`, the full ensemble `[0, N - 1]` is always a general root. -/
theorem isGeneralRoot_zero_last {N : ℕ} (G : Digraph (Fin N)) (hN : 0 < N) :
    IsGeneralRoot G ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  intro i _ _ j hj
  exfalso
  exact hj ⟨Nat.zero_le j.val, Nat.le_sub_one_of_lt j.isLt⟩

/-! ### Shortest-Path Distance and Diameter Bounds on `Fin N` -/

/-- In a strongly connected digraph on `Fin N`, every pairwise directed distance `G.dist i j` is at
most `N - 1`. -/
theorem dist_le_pred {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (i j : Fin N) : G.dist i j ≤ N - 1 := by
  obtain ⟨p, hp, hlen⟩ := hG.exists_isPath_length_eq_dist i j
  have hcard : p.vertices.length ≤ Fintype.card (Fin N) :=
    ((TauCeti.ArrowWalk.isPath_def p).mp hp).length_le_card
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length (Fin N) ⟨G.AdjHom⟩ _ _ p
  rw [Fintype.card_fin] at hcard
  omega

/-- The diameter (depth) `G.diam` of a strongly connected digraph on `Fin N` is at most `N - 1`. -/
theorem diam_le_pred {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) :
    G.diam ≤ N - 1 :=
  hG.diam_le_iff.mpr fun i j ↦ dist_le_pred hG i j

/-- A strongly connected digraph on `Fin N` with `2 ≤ N` has positive diameter `0 < G.diam`. -/
theorem diam_pos {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) : 0 < G.diam := by
  let v₀ : Fin N := ⟨0, by omega⟩
  let v₁ : Fin N := ⟨1, by omega⟩
  have hne : v₀ ≠ v₁ := by simp [v₀, v₁]
  exact (hG.dist_pos_of_ne hne).trans_le (hG.dist_le_diam v₀ v₁)

/-- In a strongly connected digraph on `Fin N`, if `i ≠ j`, there is a predecessor `k` adjacent to
`j` (`G.Adj k j`) with `G.dist i j = G.dist i k + 1`. -/
theorem exists_adj_dist_eq_add_one {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) {i j : Fin N} (hne : i ≠ j) :
    ∃ k : Fin N, G.Adj k j ∧ G.dist i j = G.dist i k + 1 := by
  obtain ⟨p, -, hlen⟩ := hG.exists_isPath_length_eq_dist i j
  refine @Quiver.Path.casesOn (Fin N) ⟨G.AdjHom⟩ i
    (fun x p ↦ TauCeti.ArrowWalk.length (Q := G.AdjHom) p = G.dist i x → i ≠ x →
      ∃ k : Fin N, G.Adj k x ∧ G.dist i x = G.dist i k + 1)
    j p (fun _ hix ↦ absurd rfl hix) (fun {k y} q e hlen _ ↦ ?_) hlen hne
  refine ⟨k, e.down, ?_⟩
  have hle : G.dist i y ≤ G.dist i k + 1 :=
    (hG.dist_triangle i k y).trans (Nat.add_le_add_left (hG.dist_le_of_adj e.down) _)
  have hge : G.dist i k + 1 ≤ G.dist i y := by
    have hk_le : G.dist i k ≤ TauCeti.ArrowWalk.length (Q := G.AdjHom) q := hG.dist_le_length q
    have hlen' : TauCeti.ArrowWalk.length (Q := G.AdjHom) q + 1 = G.dist i y := hlen
    omega
  exact le_antisymm hle hge

/-! ### Cut-Exit and Non-Isolation Properties of Strongly Connected Digraphs -/

/-- In a strongly connected digraph, no proper suffix `[k, N - 1]` with `0 < k.val` is a general
root. -/
theorem not_isGeneralRoot_Ici_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) {k : Fin N} (hk : 0 < k.val) :
    ¬ IsGeneralRoot G k
      ⟨N - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) k.isLt) Nat.one_pos⟩ := by
  intro hroot
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hreach : ∀ v : Fin N, Relation.ReflTransGen G.Adj k v → k ≤ v := by
    intro v hv
    induction hv with
    | refl => exact le_rfl
    | @tail u v _ huv ih =>
      by_contra hlt
      have hvk : v < k := not_le.mp hlt
      refine hroot u ih (Nat.le_sub_one_of_lt u.isLt) v ?_ huv
      rintro ⟨hkv, -⟩
      exact not_lt.mpr hkv hvk
  have hk0 : k ≤ ⟨0, hN⟩ := hreach ⟨0, hN⟩ (hG k ⟨0, hN⟩)
  exact absurd hk0 (not_le.mpr hk)

/-- Characterization of `¬ IsGeneralRoot G k ⟨N - 1, ...⟩` as an arc exiting `[k, N - 1]`
downward. -/
theorem not_isGeneralRoot_Ici_iff {N : ℕ} (G : Digraph (Fin N)) (k : Fin N) :
    ¬ IsGeneralRoot G k
        ⟨N - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) k.isLt) Nat.one_pos⟩ ↔
      ∃ i : Fin N, k ≤ i ∧ ∃ j : Fin N, j < k ∧ G.Adj i j := by
  simp only [isGeneralRoot_def, not_forall, not_not]
  refine ⟨fun ⟨i, hki, _, j, hj, hadj⟩ ↦ ⟨i, hki, j, ?_, hadj⟩,
    fun ⟨i, hki, j, hjk, hadj⟩ ↦ ⟨i, hki, Nat.le_sub_one_of_lt i.isLt, j,
      fun ⟨hkj, _⟩ ↦ not_lt.mpr hkj hjk, hadj⟩⟩
  exact lt_of_not_ge fun hkj ↦ hj ⟨hkj, Nat.le_sub_one_of_lt j.isLt⟩

/-- Existential cut-exit form for `[k, N - 1]` in a strongly connected digraph when `0 < k.val`. -/
theorem exists_adj_lt_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) {k : Fin N} (hk : 0 < k.val) :
    ∃ i : Fin N, k ≤ i ∧ ∃ j : Fin N, j < k ∧ G.Adj i j :=
  (not_isGeneralRoot_Ici_iff G k).mp (not_isGeneralRoot_Ici_of_isStronglyConnected hG hk)

/-- In a strongly connected digraph, no proper prefix `[0, l]` with `l.val + 1 < N` is a general
root, i.e., some arc exits `[0, l]` upward. -/
theorem not_isGeneralRoot_Iic_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) {l : Fin N} (hl : l.val + 1 < N) :
    ∃ i : Fin N, i ≤ l ∧ ∃ j : Fin N, l < j ∧ G.Adj i j := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hl
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  by_contra hno
  push Not at hno
  have hreach : ∀ v : Fin N, Relation.ReflTransGen G.Adj l v → v ≤ l := by
    intro v hv
    induction hv with
    | refl => exact le_rfl
    | @tail u v _ huv ih =>
      by_contra hlt
      exact hno u ih v (not_le.mp hlt) huv
  have hlast : last ≤ l := hreach last (hG l last)
  have hlt : l.val < last.val := by
    change l.val < N - 1
    omega
  exact not_lt.mpr hlast hlt

/-- Characterization of `¬ IsGeneralRoot G ⟨0, ...⟩ l` as an arc exiting `[0, l]` upward. -/
theorem not_isGeneralRoot_Iic_iff {N : ℕ} (G : Digraph (Fin N)) (l : Fin N) :
    ¬ IsGeneralRoot G ⟨0, lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩ l ↔
      ∃ i : Fin N, i ≤ l ∧ ∃ j : Fin N, l < j ∧ G.Adj i j := by
  simp only [isGeneralRoot_def, not_forall, not_not]
  refine ⟨fun ⟨i, _, hil, j, hj, hadj⟩ ↦ ⟨i, hil, j, ?_, hadj⟩,
    fun ⟨i, hil, j, hlj, hadj⟩ ↦ ⟨i, Nat.zero_le i.val, hil, j,
      fun ⟨_, hjl⟩ ↦ not_lt.mpr hjl hlj, hadj⟩⟩
  exact lt_of_not_ge fun hjl ↦ hj ⟨Nat.zero_le j.val, hjl⟩

private theorem exists_adj_ne_of_reflTransGen {V : Type*} {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) (hab : a ≠ b) : ∃ c, c ≠ b ∧ r c b := by
  induction h with
  | refl => exact absurd rfl hab
  | @tail u v _ huv ih =>
    rcases eq_or_ne u v with rfl | huv_ne
    · exact ih hab
    · exact ⟨u, huv_ne, huv⟩

private theorem exists_ne_adj_of_reflTransGen {V : Type*} {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) (hab : a ≠ b) : ∃ c, c ≠ a ∧ r a c := by
  induction h with
  | refl => exact absurd rfl hab
  | @tail u v _ huv ih =>
    rcases eq_or_ne u a with rfl | hua
    · exact ⟨v, hab.symm, huv⟩
    · exact ih hua.symm

private theorem exists_ne_fin {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : ∃ j : Fin N, j ≠ i := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hv : (1 : ℕ) = i.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have hv : (0 : ℕ) = i.val := congrArg Fin.val h
    omega

/-- In a strongly connected digraph with `2 ≤ N`, every vertex has a nonempty influence
neighborhood. -/
theorem influenceNeighbors_nonempty_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (hN : 2 ≤ N) (i : Fin N) :
    (influenceNeighbors G i).Nonempty := by
  obtain ⟨k, hki⟩ := exists_ne_fin hN i
  obtain ⟨j, -, hij⟩ := exists_ne_adj_of_reflTransGen (hG i k) hki.symm
  exact ⟨j, (mem_influenceNeighbors G i j).mpr hij⟩

/-- In a strongly connected digraph with `2 ≤ N`, every vertex satisfies `1 ≤ G.outDegree i`. -/
theorem one_le_outDegree_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (hN : 2 ≤ N) (i : Fin N) : 1 ≤ G.outDegree i := by
  rw [← card_influenceNeighbors]
  exact (influenceNeighbors_nonempty_of_isStronglyConnected hG hN i).card_pos

/-- In a strongly connected digraph with `2 ≤ N`, every vertex `i` influences at least one
distinct vertex `j ≠ i` (`G.Adj j i`). -/
theorem exists_inEdge_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (hN : 2 ≤ N) (i : Fin N) :
    ∃ j : Fin N, j ≠ i ∧ G.Adj j i := by
  obtain ⟨k, hki⟩ := exists_ne_fin hN i
  exact exists_adj_ne_of_reflTransGen (hG k i) hki

/-! ### All-to-All Digraphs and Directed Cycle Witness -/

/-- A digraph `G` is all-to-all connected if every pair of distinct vertices is adjacent. -/
def IsAllToAll {N : ℕ} (G : Digraph (Fin N)) : Prop :=
  ∀ i j : Fin N, i ≠ j → G.Adj i j

theorem isAllToAll_def {N : ℕ} (G : Digraph (Fin N)) :
    IsAllToAll G ↔ ∀ i j : Fin N, i ≠ j → G.Adj i j :=
  Iff.rfl

/-- Every all-to-all digraph is strongly connected. -/
theorem IsAllToAll.isStronglyConnected {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G) :
    G.IsStronglyConnected := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (hG i j hij)

/-- In an irreflexive all-to-all digraph on `Fin N`, every vertex satisfies
`G.outDegree i = N - 1`. -/
theorem IsAllToAll.outDegree_eq {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    [Std.Irrefl G.Adj] (i : Fin N) : G.outDegree i = N - 1 := by
  have hsub : influenceNeighbors G i = Finset.univ.erase i := by
    ext j
    rw [mem_influenceNeighbors, Finset.mem_erase, and_comm]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun hadj hij ↦ Std.Irrefl.irrefl i (hij ▸ hadj), fun hij ↦ hG i j hij.symm⟩
  rw [← card_influenceNeighbors, hsub, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

/-- An all-to-all digraph on `Fin N` with `2 ≤ N` has diameter `1`. -/
theorem IsAllToAll.diam_eq_one {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    (hN : 2 ≤ N) : G.diam = 1 := by
  have hsc : G.IsStronglyConnected := hG.isStronglyConnected
  have hle : G.diam ≤ 1 := by
    rw [hsc.diam_le_iff]
    intro u v
    rcases eq_or_ne u v with rfl | hne
    · simp
    · exact hsc.dist_le_of_adj (hG u v hne)
  exact le_antisymm hle (diam_pos hsc hN)

/-- The loopless directed cycle digraph on `Fin N`, where `Adj i j` holds when
`(i.val + 1) % N = j.val` and `i ≠ j`. -/
def directedCycleDigraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := (i.val + 1) % N = j.val ∧ i ≠ j

@[simp]
theorem directedCycleDigraph_adj (N : ℕ) (i j : Fin N) :
    (directedCycleDigraph N).Adj i j ↔ (i.val + 1) % N = j.val ∧ i ≠ j :=
  Iff.rfl

instance instIrreflDirectedCycleDigraph (N : ℕ) :
    Std.Irrefl (directedCycleDigraph N).Adj :=
  ⟨fun _ h ↦ h.2 rfl⟩

theorem irreflexive_directedCycleDigraph (N : ℕ) :
    Std.Irrefl (directedCycleDigraph N).Adj :=
  inferInstance

/-- For `2 ≤ N`, the directed cycle digraph on `Fin N` is strongly connected. -/
theorem isStronglyConnected_directedCycleDigraph {N : ℕ} (hN : 2 ≤ N) :
    (directedCycleDigraph N).IsStronglyConnected := by
  intro i j
  let step : Fin N → Fin N := fun x ↦ ⟨(x.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hadj : ∀ x : Fin N, (directedCycleDigraph N).Adj x (step x) := by
    intro x
    refine ⟨rfl, fun h ↦ ?_⟩
    have hv : x.val = (x.val + 1) % N := congrArg Fin.val h
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt x.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · rw [Nat.succ_eq_add_one] at heq
      rw [heq, Nat.mod_self] at hv
      omega
  have hwalk : ∀ k : ℕ, Relation.ReflTransGen (directedCycleDigraph N).Adj i (step^[k] i) := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail (hadj (step^[k] i))
  have hval : ∀ k : ℕ, (step^[k] i).val = (i.val + k) % N := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((step^[k] i).val + 1) % N = (i.val + (k + 1)) % N
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  let k : ℕ := (N - i.val) + j.val
  have heq : step^[k] i = j := by
    ext
    rw [hval k]
    have hik : i.val + k = N + j.val := by
      have hi : i.val < N := i.isLt
      omega
    rw [hik, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  exact heq ▸ hwalk k

end Papers.arxiv_2406_01703
