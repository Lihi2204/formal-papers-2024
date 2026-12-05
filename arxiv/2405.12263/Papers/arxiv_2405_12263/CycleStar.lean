module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Umme Salma, H. M. Nagesh, and Narahari N,
"On edge irregularity strength of cycle-star graphs", arXiv:2405.12263 (v1),
https://arxiv.org/abs/2405.12263v1 (Proyecciones Journal of Mathematics, Vol. 43, No. 3,
pp. 725-741, June 2024). Original paper copyright (c) 2024 Umme Salma, H. M. Nagesh, and
Narahari N, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Cycle-Star Graphs: Structure, Isomorphism, Degrees, and Metric Invariants

This module develops the combinatorial and metric theory of cycle-star graphs $CS_{k, m}$ as
introduced by Sedlar and studied in Umme Salma, H. M. Nagesh, and Narahari N,
*"On edge irregularity strength of cycle-star graphs"* (`arXiv:2405.12263v1`,
`Manuscript_File.tex`, Section 1 and Section 3), formalized in
standard Lean axioms.

The cycle-star graph $CS_{k, m}$ consists of a cycle of length $k$ together with $m$ pendant
leaves all attached to a single hub vertex of the cycle. We formalize both:
1. the canonical disjoint-sum presentation `SimpleGraph.cycleStarGraph k m` on `Fin k ⊕ Fin m`,
   combining `SimpleGraph.cycleGraph k` on `.inl i` with `m` leaves `.inr l` adjacent to `.inl 0`,
   and
2. the paper's indexed vertex presentation $V(CS_{k, n-k}) = \{v, v_1, \dots, v_{n-1}\}$ on
   `Fin n` (`SimpleGraph.cycleStarIndexedGraph k n`), together with the explicit graph isomorphism
   `SimpleGraph.cycleStarIndexedIso` identifying the two presentations whenever $3 \le k \le n$.

## Main declarations

- **Canonical cycle-star carrier and cycle embedding**:
  - `SimpleGraph.cycleStarGraph`: the cycle-star graph $CS_{k, m}$ on `Fin k ⊕ Fin m`.
  - `SimpleGraph.instDecidableRelCycleStarGraphAdj`: computable decidability of adjacency.
  - `SimpleGraph.cycleStarHub`: the hub vertex `.inl 0` of `cycleStarGraph k m` (`[NeZero k]`).
  - `SimpleGraph.cycleStarCycleEmbedding`: the canonical induced graph embedding
    `cycleGraph k ↪g cycleStarGraph k m` on the cycle vertices.
- **Explicit edge enumeration, edge count, degrees, and maximum degree**:
  - `SimpleGraph.cycleStarEdgeEquiv`: explicit equivalence
    `Fin k ⊕ Fin m ≃ (cycleStarGraph k m).edgeSet` for `3 ≤ k`.
  - `SimpleGraph.card_edgeFinset_cycleStarGraph`, `SimpleGraph.card_edgeFinset_cycleStarGraph_sub`:
    $|E(CS_{k, m})| = k + m$ and $|E(CS_{k, n - k})| = n$.
  - `SimpleGraph.degree_cycleStarGraph_hub`, `SimpleGraph.degree_cycleStarGraph_cycle_of_ne_zero`,
    `SimpleGraph.degree_cycleStarGraph_leaf`: vertex degrees $m + 2$, $2$, and $1$.
  - `SimpleGraph.maxDegree_cycleStarGraph`, `SimpleGraph.maxDegree_cycleStarGraph_sub`:
    $\Delta(CS_{k, m}) = m + 2$ and $\Delta(CS_{k, n - k}) = n - k + 2$ for `3 ≤ k`.
- **Indexed presentation on `Fin n` and graph isomorphism**:
  - `SimpleGraph.cycleStarIndexedGraph`: the presentation of $CS_{k, n - k}$ on `Fin n`.
  - `SimpleGraph.cycleStarIndexedEquiv`, `SimpleGraph.cycleStarIndexedIso`: explicit vertex
    equivalence and graph isomorphism `cycleStarIndexedGraph k n ≃g cycleStarGraph k (n - k)`.
- **Connectedness, cycle containment, and metric invariants**:
  - `SimpleGraph.connected_cycleStarGraph`: connectedness of $CS_{k, m}$ for `1 ≤ k`.
  - `SimpleGraph.cycleGraph_isContained_cycleStarGraph`: cycle containment `cycleGraph k ⊑ CS_{k,m}`
    for `3 ≤ k`.
  - `SimpleGraph.edist_cycleStarGraph_inl_inl`, `SimpleGraph.edist_cycleStarGraph_inl_inr`,
    `SimpleGraph.edist_cycleStarGraph_inr_inl`, `SimpleGraph.edist_cycleStarGraph_inr_inr`:
    closed-form extended graph distances between all pairs of vertices.
  - `SimpleGraph.eccent_hub_cycleStarGraph`, `SimpleGraph.radius_cycleStarGraph`,
    `SimpleGraph.hub_mem_center_cycleStarGraph`, `SimpleGraph.diam_cycleStarGraph`:
    hub eccentricity $\lfloor k / 2 \rfloor$, radius $\lfloor k / 2 \rfloor$, central hub
    membership, and diameter $\lfloor k / 2 \rfloor + 1$ (for `3 ≤ k` and `1 ≤ m`).
- **Concrete witnesses ($CS_{3, 4}$ and $CS_{4, 3}$)**:
  - Exact size, maximum degree, radius, diameter, and non-isomorphism
    `SimpleGraph.not_nonempty_iso_cycleStarGraph_3_4_4_3`.

## Source correspondence

- Section 1 (`sec:Intr`, lines 72–91 of `Manuscript_File.tex`): definition of $CS_{k, n-k}$,
  Figure 1 examples $CS_{3, 4}$ and $CS_{4, 3}$, and explicit vertex/edge presentation on
  $\{v, v_1, \dots, v_{n-1}\}$ (`cycleStarGraph`, `cycleStarIndexedGraph`, `cycleStarIndexedIso`,
  `not_nonempty_iso_cycleStarGraph_3_4_4_3`).
- Section 3 (lines 105–121 and 159 of `Manuscript_File.tex`): graph distance, eccentricity, radius,
  diameter, central hub vertex $v$, edge count $n$, and maximum degree $n - k + 2$
  (`eccent_hub_cycleStarGraph`, `radius_cycleStarGraph`, `hub_mem_center_cycleStarGraph`,
  `diam_cycleStarGraph`, `card_edgeFinset_cycleStarGraph_sub`, `maxDegree_cycleStarGraph_sub`).

-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2405_12263

/-! ### 1. Canonical Cycle-Star Graph Carrier -/

/-- The cycle-star graph $CS_{k, m}$ on `Fin k ⊕ Fin m`, consisting of `SimpleGraph.cycleGraph k`
on the cycle vertices `Sum.inl i` (`i : Fin k`) together with `m` pendant leaves `Sum.inr l`
(`l : Fin m`) all appended to the hub vertex `i.val = 0`. -/
def cycleStarGraph (k m : ℕ) : SimpleGraph (Fin k ⊕ Fin m) where
  Adj x y := match x, y with
    | .inl i, .inl j => (cycleGraph k).Adj i j
    | .inl i, .inr _ => i.val = 0
    | .inr _, .inl j => j.val = 0
    | .inr _, .inr _ => False
  symm := ⟨by rintro (i | l) (j | r) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (i | l) h; exacts [(cycleGraph k).loopless.irrefl i h, h]⟩

/-- Computable decidability of adjacency in `SimpleGraph.cycleStarGraph k m`. -/
instance instDecidableRelCycleStarGraphAdj (k m : ℕ) : DecidableRel (cycleStarGraph k m).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph k).Adj i j))
  | .inl i, .inr _ => inferInstanceAs (Decidable (i.val = 0))
  | .inr _, .inl j => inferInstanceAs (Decidable (j.val = 0))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The hub vertex `.inl 0` of `SimpleGraph.cycleStarGraph k m` when `k ≠ 0`, to which all `m`
pendant leaves are attached. -/
def cycleStarHub (k m : ℕ) [NeZero k] : Fin k ⊕ Fin m := .inl 0

/-- Definitional unfolding of `SimpleGraph.cycleStarHub`. -/
theorem cycleStarHub_def (k m : ℕ) [NeZero k] : cycleStarHub k m = .inl 0 := rfl

@[simp, grind =]
theorem cycleStarGraph_adj_inl_inl {k m : ℕ} {i j : Fin k} :
    (cycleStarGraph k m).Adj (.inl i) (.inl j) ↔ (cycleGraph k).Adj i j := Iff.rfl

@[simp, grind =]
theorem cycleStarGraph_adj_inl_inr {k m : ℕ} {i : Fin k} {l : Fin m} :
    (cycleStarGraph k m).Adj (.inl i) (.inr l) ↔ i.val = 0 := Iff.rfl

@[simp, grind =]
theorem cycleStarGraph_adj_inr_inl {k m : ℕ} {l : Fin m} {j : Fin k} :
    (cycleStarGraph k m).Adj (.inr l) (.inl j) ↔ j.val = 0 := Iff.rfl

@[simp, grind =]
theorem cycleStarGraph_adj_inr_inr {k m : ℕ} {l r : Fin m} :
    (cycleStarGraph k m).Adj (.inr l) (.inr r) ↔ False := Iff.rfl

/-- Characterization of adjacency in `SimpleGraph.cycleStarGraph k m` by vertex summands. -/
theorem cycleStarGraph_adj {k m : ℕ} {x y : Fin k ⊕ Fin m} :
    (cycleStarGraph k m).Adj x y ↔
      match x, y with
      | .inl i, .inl j => (cycleGraph k).Adj i j
      | .inl i, .inr _ => i.val = 0
      | .inr _, .inl j => j.val = 0
      | .inr _, .inr _ => False := Iff.rfl

/-- Every pendant leaf `.inr l` is adjacent to `SimpleGraph.cycleStarHub k m`. -/
theorem cycleStarGraph_adj_hub_inr (k m : ℕ) [NeZero k] (l : Fin m) :
    (cycleStarGraph k m).Adj (cycleStarHub k m) (.inr l) := by simp [cycleStarHub_def]

/-- Every pendant leaf `.inr l` has `SimpleGraph.cycleStarHub k m` as an adjacent neighbor. -/
theorem cycleStarGraph_adj_inr_hub (k m : ℕ) [NeZero k] (l : Fin m) :
    (cycleStarGraph k m).Adj (.inr l) (cycleStarHub k m) := by simp [cycleStarHub_def]

/-- The canonical induced graph embedding of `SimpleGraph.cycleGraph k` into
`SimpleGraph.cycleStarGraph k m` via `Sum.inl`. -/
def cycleStarCycleEmbedding (k m : ℕ) : cycleGraph k ↪g cycleStarGraph k m where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem cycleStarCycleEmbedding_apply {k m : ℕ} (i : Fin k) :
    cycleStarCycleEmbedding k m i = .inl i := rfl

/-! ### 2. Explicit Edge Bijection, Size, Degrees, and Maximum Degree -/

/-- Every cycle vertex `i : Fin k` is adjacent in `SimpleGraph.cycleStarGraph k m` (`2 ≤ k`) to its
cyclic successor `(i.val + 1) % k`. -/
theorem cycleStarGraph_adj_inl_mod_succ {k m : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (cycleStarGraph k m).Adj (.inl i) (.inl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  rw [cycleStarGraph_adj_inl_inl, cycleGraph_adj']
  right
  by_cases hi : i.val + 1 < k
  · have hle : i ≤ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      simp only [Fin.le_def, Nat.mod_eq_of_lt hi]
      omega
    rw [Fin.sub_val_of_le hle]
    simp only [Nat.mod_eq_of_lt hi]
    omega
  · have hik : i.val + 1 = k := by omega
    have hlt : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) < i := by
      simp only [Fin.lt_def, hik, Nat.mod_self]
      omega
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    simp only [hik, Nat.mod_self]
    omega

private theorem fin_succ_mod_eq {k : ℕ} (a : Fin k) :
    (a.val + 1) % k = if a.val + 1 < k then a.val + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = k by omega, Nat.mod_self]

private theorem fin_val_sub_eq {k : ℕ} (u w : Fin k) :
    (u - w).val = if u.val < w.val then k + u.val - w.val else u.val - w.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr h)
  · exact Fin.sub_val_of_le (Fin.le_def.mpr (by omega))

/-- In `SimpleGraph.cycleStarGraph k m` with `3 ≤ k`, two cycle vertices are adjacent if and only if
one is the cyclic successor modulo `k` of the other. -/
theorem cycleStarGraph_adj_inl_inl_iff_mod_succ {k m : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleStarGraph k m).Adj (.inl i) (.inl j) ↔
      j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k := by
  rw [cycleStarGraph_adj_inl_inl, cycleGraph_adj', fin_val_sub_eq i j, fin_val_sub_eq j i,
    fin_succ_mod_eq i, fin_succ_mod_eq j]
  split_ifs <;> omega

/-- Explicit equivalence `Fin k ⊕ Fin m ≃ (cycleStarGraph k m).edgeSet` for `3 ≤ k`, sending
`.inl i` to the cycle edge `{.inl i, .inl ((i + 1) mod k)}` and `.inr l` to the pendant leaf edge
`{.inl 0, .inr l}`. -/
def cycleStarEdgeEquiv {k m : ℕ} (hk : 3 ≤ k) :
    Fin k ⊕ Fin m ≃ (cycleStarGraph k m).edgeSet where
  toFun
    | .inl i =>
      ⟨s(.inl i, .inl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩),
        (cycleStarGraph k m).mem_edgeSet.mpr (cycleStarGraph_adj_inl_mod_succ (by omega) i)⟩
    | .inr l =>
      ⟨s(.inl ⟨0, by omega⟩, .inr l), (cycleStarGraph k m).mem_edgeSet.mpr rfl⟩
  invFun e :=
    Sym2.lift
      ⟨fun x y ↦ match x, y with
        | .inl i, .inl j =>
          if j.val = (i.val + 1) % k then .inl i
          else if i.val = (j.val + 1) % k then .inl j
          else .inl ⟨0, by omega⟩
        | .inl _, .inr l => .inr l
        | .inr l, .inl _ => .inr l
        | .inr _, .inr _ => .inl ⟨0, by omega⟩,
      by
        rintro (i | l) (j | r)
        · dsimp only
          split_ifs with h1 h2
          · exfalso
            rcases lt_or_ge (i.val + 1) k with hi | hi <;>
              rcases lt_or_ge (j.val + 1) k with hj | hj
            · rw [Nat.mod_eq_of_lt hi] at h1; rw [Nat.mod_eq_of_lt hj] at h2; omega
            · rw [Nat.mod_eq_of_lt hi] at h1
              rw [show j.val + 1 = k by omega, Nat.mod_self] at h2; omega
            · rw [show i.val + 1 = k by omega, Nat.mod_self] at h1
              rw [Nat.mod_eq_of_lt hj] at h2; omega
            · rw [show i.val + 1 = k by omega, Nat.mod_self] at h1
              rw [show j.val + 1 = k by omega, Nat.mod_self] at h2; omega
          all_goals rfl
        all_goals rfl⟩
      e.1
  left_inv x := by rcases x with i | l; exacts [by simp, rfl]
  right_inv := by
    rintro ⟨e, he⟩
    refine Subtype.ext ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      rcases x with i | l <;> rcases y with j | r
      · rw [cycleStarGraph_adj_inl_inl_iff_mod_succ hk] at he
        simp only [Sym2.lift_mk]
        rcases he with hij | hji
        · simp only [hij, ↓reduceIte]
          congr 1
          exact congrArg Sum.inl (Fin.ext hij.symm)
        · have hnot : ¬ j.val = (i.val + 1) % k := by
            intro hij
            rcases lt_or_ge (i.val + 1) k with hi | hi <;>
              rcases lt_or_ge (j.val + 1) k with hj | hj
            · rw [Nat.mod_eq_of_lt hi] at hij; rw [Nat.mod_eq_of_lt hj] at hji; omega
            · rw [Nat.mod_eq_of_lt hi] at hij
              rw [show j.val + 1 = k by omega, Nat.mod_self] at hji; omega
            · rw [show i.val + 1 = k by omega, Nat.mod_self] at hij
              rw [Nat.mod_eq_of_lt hj] at hji; omega
            · rw [show i.val + 1 = k by omega, Nat.mod_self] at hij
              rw [show j.val + 1 = k by omega, Nat.mod_self] at hji; omega
          split_ifs
          dsimp only
          rw [Sym2.eq_swap]
          congr 1
          exact congrArg Sum.inl (Fin.ext hji.symm)
      · rw [cycleStarGraph_adj_inl_inr] at he
        simp only [Sym2.lift_mk, (Fin.ext he.symm : (⟨0, by omega⟩ : Fin k) = i)]
      · rw [cycleStarGraph_adj_inr_inl] at he
        simp only [Sym2.lift_mk, Sym2.eq_swap, (Fin.ext he.symm : (⟨0, by omega⟩ : Fin k) = j)]
      · exact False.elim he

@[simp, grind =]
theorem cycleStarEdgeEquiv_inl_val {k m : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleStarEdgeEquiv (m := m) hk (.inl i) : Sym2 (Fin k ⊕ Fin m)) =
      s(.inl i, .inl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :=
  rfl

@[simp, grind =]
theorem cycleStarEdgeEquiv_inr_val {k m : ℕ} (hk : 3 ≤ k) (l : Fin m) :
    (cycleStarEdgeEquiv (k := k) hk (.inr l) : Sym2 (Fin k ⊕ Fin m)) =
      s(.inl ⟨0, by omega⟩, .inr l) :=
  rfl

@[simp]
theorem cycleStarEdgeEquiv_symm_cycle {k m : ℕ} (hk : 3 ≤ k) (i : Fin k)
    (he : s(.inl i, .inl ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∈
      (cycleStarGraph k m).edgeSet) :
    (cycleStarEdgeEquiv hk).symm ⟨_, he⟩ = .inl i :=
  (cycleStarEdgeEquiv hk).symm_apply_apply (.inl i)

@[simp]
theorem cycleStarEdgeEquiv_symm_leaf {k m : ℕ} (hk : 3 ≤ k) (l : Fin m)
    (he : s(.inl ⟨0, by omega⟩, .inr l) ∈ (cycleStarGraph k m).edgeSet) :
    (cycleStarEdgeEquiv hk).symm ⟨_, he⟩ = .inr l :=
  (cycleStarEdgeEquiv hk).symm_apply_apply (.inr l)

/-- The cycle-star graph $CS_{k, m}$ (`3 ≤ k`) has `k + m` edges. -/
@[simp]
theorem card_edgeFinset_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    #(cycleStarGraph k m).edgeFinset = k + m := by
  rw [edgeFinset_card, Fintype.card_congr (cycleStarEdgeEquiv hk).symm]
  simp

/-- For `3 ≤ k` and `k ≤ n`, the cycle-star graph $CS_{k, n - k}$ on `n` vertices has exactly `n`
edges. -/
theorem card_edgeFinset_cycleStarGraph_sub {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    #(cycleStarGraph k (n - k)).edgeFinset = n := by
  rw [card_edgeFinset_cycleStarGraph hk]
  omega

/-- The neighbor finset of any pendant leaf `.inr l` in `SimpleGraph.cycleStarGraph k m` (`1 ≤ k`)
is the singleton `{.inl 0}`. -/
theorem neighborFinset_cycleStarGraph_leaf {k m : ℕ} (hk : 1 ≤ k) (l : Fin m) :
    (cycleStarGraph k m).neighborFinset (.inr l) = {.inl ⟨0, by omega⟩} := by
  ext (j | r)
  · simp [Fin.ext_iff]
  · simp

/-- The neighbor finset of a non-hub cycle vertex `.inl i` (`i.val ≠ 0`) in
`SimpleGraph.cycleStarGraph k m` consists solely of its neighbors in `SimpleGraph.cycleGraph k`. -/
theorem neighborFinset_cycleStarGraph_cycle_of_ne_zero {k m : ℕ} {i : Fin k} (hi : i.val ≠ 0) :
    (cycleStarGraph k m).neighborFinset (.inl i) =
      ((cycleGraph k).neighborFinset i).map Function.Embedding.inl := by
  ext (j | r)
  · simp
  · simp [hi]

/-- The neighbor finset of the hub vertex `.inl 0` in `SimpleGraph.cycleStarGraph k m` (`1 ≤ k`)
is the union of its cycle neighbors and all `m` pendant leaves. -/
theorem neighborFinset_cycleStarGraph_hub {k m : ℕ} (hk : 1 ≤ k) :
    (cycleStarGraph k m).neighborFinset (.inl ⟨0, by omega⟩) =
      ((cycleGraph k).neighborFinset ⟨0, by omega⟩).map Function.Embedding.inl ∪
        Finset.univ.map Function.Embedding.inr := by
  ext (j | r) <;> simp

/-- For `3 ≤ k`, the hub vertex `.inl 0` of `SimpleGraph.cycleStarGraph k m` has degree `m + 2`. -/
theorem degree_cycleStarGraph_hub {k m : ℕ} (hk : 3 ≤ k) :
    (cycleStarGraph k m).degree (.inl ⟨0, by omega⟩) = m + 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cycleStarGraph_hub (by omega)]
  rw [Finset.card_union_of_disjoint]
  · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    rw [cycleGraph_degree_three_le]
    omega
  · rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hx
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.inr_apply, true_and] at hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact Sum.inr_ne_inl hl

/-- For `3 ≤ k`, every non-hub cycle vertex `.inl i` (`i.val ≠ 0`) of
`SimpleGraph.cycleStarGraph k m` has degree `2`. -/
theorem degree_cycleStarGraph_cycle_of_ne_zero {k m : ℕ} (hk : 3 ≤ k) {i : Fin k} (hi : i.val ≠ 0) :
    (cycleStarGraph k m).degree (.inl i) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cycleStarGraph_cycle_of_ne_zero hi,
    Finset.card_map, card_neighborFinset_eq_degree]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- For `1 ≤ k`, every pendant leaf `.inr l` of `SimpleGraph.cycleStarGraph k m` has degree `1`. -/
theorem degree_cycleStarGraph_leaf {k m : ℕ} (hk : 1 ≤ k) (l : Fin m) :
    (cycleStarGraph k m).degree (.inr l) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cycleStarGraph_leaf hk, Finset.card_singleton]

/-- For `3 ≤ k`, the maximum degree of `SimpleGraph.cycleStarGraph k m` is `m + 2`. -/
@[simp]
theorem maxDegree_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    (cycleStarGraph k m).maxDegree = m + 2 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ (m + 2) ?_
    rintro (i | l)
    · by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0, degree_cycleStarGraph_hub hk]
      · rw [degree_cycleStarGraph_cycle_of_ne_zero hk hi]; omega
    · rw [degree_cycleStarGraph_leaf (by omega)]; omega
  · rw [← degree_cycleStarGraph_hub hk]; exact degree_le_maxDegree _ _

/-! ### 3. Indexed Presentation on `Fin n` and Graph Isomorphism -/

/-- The indexed presentation of the cycle-star graph $CS_{k, n-k}$ on `Fin n` matching
$V(CS_{k, n-k}) = \{v, v_1, \dots, v_{n-1}\}$ (`0` represents $v$, and `1 ≤ i ≤ n - 1` represents
$v_i$) and edge set
$\{v v_i : 1 \le i \le n - k\} \cup \{v v_{n-k+1}, v v_{n-1}\} \cup
\{v_i v_{i+1} : n - k + 1 \le i \le n - 2\}$. -/
def cycleStarIndexedGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj u w :=
    ((u.val = 0 ∧ 1 ≤ w.val ∧ (w.val ≤ n - k ∨ w.val = n - k + 1 ∨ w.val = n - 1)) ∨
      (n - k + 1 ≤ u.val ∧ u.val ≤ n - 2 ∧ w.val = u.val + 1)) ∨
    ((w.val = 0 ∧ 1 ≤ u.val ∧ (u.val ≤ n - k ∨ u.val = n - k + 1 ∨ u.val = n - 1)) ∨
      (n - k + 1 ≤ w.val ∧ w.val ≤ n - 2 ∧ u.val = w.val + 1))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Computable decidability of adjacency in `SimpleGraph.cycleStarIndexedGraph k n`. -/
instance instDecidableRelCycleStarIndexedGraphAdj (k n : ℕ) :
    DecidableRel (cycleStarIndexedGraph k n).Adj :=
  fun u w ↦ by unfold cycleStarIndexedGraph; infer_instance

/-- Explicit characterization of adjacency in `SimpleGraph.cycleStarIndexedGraph k n`. -/
theorem cycleStarIndexedGraph_adj {k n : ℕ} {u w : Fin n} :
    (cycleStarIndexedGraph k n).Adj u w ↔
      ((u.val = 0 ∧ 1 ≤ w.val ∧ (w.val ≤ n - k ∨ w.val = n - k + 1 ∨ w.val = n - 1)) ∨
        (n - k + 1 ≤ u.val ∧ u.val ≤ n - 2 ∧ w.val = u.val + 1)) ∨
      ((w.val = 0 ∧ 1 ≤ u.val ∧ (u.val ≤ n - k ∨ u.val = n - k + 1 ∨ u.val = n - 1)) ∨
        (n - k + 1 ≤ w.val ∧ w.val ≤ n - 2 ∧ u.val = w.val + 1)) :=
  Iff.rfl

/-- Explicit vertex bijection `Fin n ≃ Fin k ⊕ Fin (n - k)` for `1 ≤ k` and `k ≤ n`, sending
`0` ($v$) to `.inl 0`, `1 ≤ i ≤ n - k` ($v_i$ leaves) to `.inr (i - 1)`, and
`n - k + 1 ≤ i ≤ n - 1` (remaining cycle vertices) to `.inl (i - (n - k))`. -/
def cycleStarIndexedEquiv {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    Fin n ≃ Fin k ⊕ Fin (n - k) where
  toFun u :=
    if hu0 : u.val = 0 then .inl ⟨0, by omega⟩
    else if hul : u.val ≤ n - k then .inr ⟨u.val - 1, by omega⟩
    else .inl ⟨u.val - (n - k), by omega⟩
  invFun
    | .inl i => if i.val = 0 then ⟨0, by omega⟩ else ⟨n - k + i.val, by omega⟩
    | .inr l => ⟨l.val + 1, by omega⟩
  left_inv u := by
    dsimp only
    split_ifs with hu0 hul
    · simp [Fin.ext_iff, hu0]
    · simp only [Fin.ext_iff]; omega
    · have hne : u.val - (n - k) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Fin.ext_iff]; omega
  right_inv := by
    rintro (i | l)
    · dsimp only
      by_cases hi0 : i.val = 0
      · simp [hi0, Fin.ext_iff]
      · have h1 : n - k + i.val ≠ 0 := by omega
        have h2 : ¬ n - k + i.val ≤ n - k := by omega
        simp only [hi0, h1, h2, ↓reduceIte, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
        omega
    · dsimp only
      have h2 : l.val + 1 ≤ n - k := by omega
      simp [h2]

@[simp, grind =]
theorem cycleStarIndexedEquiv_symm_inl {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (i : Fin k) :
    ((cycleStarIndexedEquiv hk hn).symm (.inl i)).val =
      if i.val = 0 then 0 else n - k + i.val := by
  dsimp [cycleStarIndexedEquiv]
  split_ifs <;> rfl

@[simp, grind =]
theorem cycleStarIndexedEquiv_symm_inr {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (l : Fin (n - k)) :
    ((cycleStarIndexedEquiv hk hn).symm (.inr l)).val = l.val + 1 :=
  rfl

private theorem indexed_adj_of_mod_succ {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {i j : Fin k}
    (hij : j.val = (i.val + 1) % k) :
    (cycleStarIndexedGraph k n).Adj
      ((cycleStarIndexedEquiv (by omega) hn).symm (.inl i))
      ((cycleStarIndexedEquiv (by omega) hn).symm (.inl j)) := by
  rw [cycleStarIndexedGraph_adj]
  simp only [cycleStarIndexedEquiv_symm_inl]
  rw [fin_succ_mod_eq i] at hij
  by_cases hi0 : i.val = 0
  · have hi1 : i.val + 1 < k := by omega
    have hj1 : j.val = 1 := by simp only [hi1, ↓reduceIte] at hij; omega
    have hj0 : ¬ j.val = 0 := by omega
    simp only [hi0, hj0, ↓reduceIte]
    exact Or.inl (Or.inl ⟨trivial, by omega, Or.inr (Or.inl (by omega))⟩)
  · by_cases hi1 : i.val + 1 < k
    · have hji1 : j.val = i.val + 1 := by simp only [hi1, ↓reduceIte] at hij; exact hij
      have hj0 : ¬ j.val = 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      exact Or.inl (Or.inr ⟨by omega, by omega, by omega⟩)
    · have hj0 : j.val = 0 := by simp only [hi1, ↓reduceIte] at hij; exact hij
      simp only [hi0, hj0, ↓reduceIte]
      exact Or.inr (Or.inl ⟨trivial, by omega, Or.inr (Or.inr (by omega))⟩)

/-- For `3 ≤ k` and `k ≤ n`, `SimpleGraph.cycleStarIndexedEquiv` intertwines adjacency in
`SimpleGraph.cycleStarIndexedGraph k n` and `SimpleGraph.cycleStarGraph k (n - k)`. -/
theorem cycleStarIndexedEquiv_adj_iff {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {u w : Fin n} :
    (cycleStarGraph k (n - k)).Adj (cycleStarIndexedEquiv (by omega) hn u)
      (cycleStarIndexedEquiv (by omega) hn w) ↔
      (cycleStarIndexedGraph k n).Adj u w := by
  obtain ⟨x, rfl⟩ := (cycleStarIndexedEquiv (by omega) hn).symm.surjective u
  obtain ⟨y, rfl⟩ := (cycleStarIndexedEquiv (by omega) hn).symm.surjective w
  simp only [Equiv.apply_symm_apply]
  rcases x with i | l <;> rcases y with j | r
  · rw [cycleStarGraph_adj_inl_inl_iff_mod_succ hk]
    refine ⟨?_, ?_⟩
    · rintro (hij | hji)
      · exact indexed_adj_of_mod_succ hk hn hij
      · exact (indexed_adj_of_mod_succ hk hn hji).symm
    · rw [cycleStarIndexedGraph_adj, fin_succ_mod_eq i, fin_succ_mod_eq j]
      simp only [cycleStarIndexedEquiv_symm_inl]
      rintro ((⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3⟩) |
        (⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3⟩))
      all_goals
        split_ifs at h1 h2 h3 ⊢ <;> omega
  · rw [cycleStarIndexedGraph_adj, cycleStarGraph_adj_inl_inr]
    simp only [cycleStarIndexedEquiv_symm_inl, cycleStarIndexedEquiv_symm_inr]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, true_iff]
      exact Or.inl (Or.inl ⟨trivial, by omega, Or.inl (by omega)⟩)
    · simp only [hi0, ↓reduceIte, false_iff]
      rintro ((⟨h1, _⟩ | ⟨h1, h2, h3⟩) | (⟨h1, _⟩ | ⟨h1, h2, h3⟩)) <;> omega
  · rw [cycleStarIndexedGraph_adj, cycleStarGraph_adj_inr_inl]
    simp only [cycleStarIndexedEquiv_symm_inl, cycleStarIndexedEquiv_symm_inr]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, true_iff]
      exact Or.inr (Or.inl ⟨trivial, by omega, Or.inl (by omega)⟩)
    · simp only [hj0, ↓reduceIte, false_iff]
      rintro ((⟨h1, _⟩ | ⟨h1, h2, h3⟩) | (⟨h1, _⟩ | ⟨h1, h2, h3⟩)) <;> omega
  · rw [cycleStarIndexedGraph_adj]
    simp only [cycleStarGraph_adj_inr_inr, cycleStarIndexedEquiv_symm_inr, false_iff]
    rintro ((⟨h1, _⟩ | ⟨h1, h2, h3⟩) | (⟨h1, _⟩ | ⟨h1, h2, h3⟩)) <;> omega

/-- Explicit graph isomorphism `cycleStarIndexedGraph k n ≃g cycleStarGraph k (n - k)` for
`3 ≤ k` and `k ≤ n`, identifying the paper's indexed vertex presentation on `Fin n` with the
canonical cycle-star graph on `Fin k ⊕ Fin (n - k)`. -/
def cycleStarIndexedIso {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    cycleStarIndexedGraph k n ≃g cycleStarGraph k (n - k) :=
  { cycleStarIndexedEquiv (by omega) hn with
    map_rel_iff' := cycleStarIndexedEquiv_adj_iff hk hn }

@[simp]
theorem cycleStarIndexedIso_apply {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) (u : Fin n) :
    cycleStarIndexedIso hk hn u = cycleStarIndexedEquiv (by omega) hn u :=
  rfl

@[simp]
theorem cycleStarIndexedIso_symm_apply {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (x : Fin k ⊕ Fin (n - k)) :
    (cycleStarIndexedIso hk hn).symm x = (cycleStarIndexedEquiv (by omega) hn).symm x :=
  rfl

/-- For `3 ≤ k` and `k ≤ n`, `SimpleGraph.cycleStarIndexedGraph k n` has `n` edges. -/
theorem card_edgeFinset_cycleStarIndexedGraph {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    #(cycleStarIndexedGraph k n).edgeFinset = n :=
  (cycleStarIndexedIso hk hn).card_edgeFinset_eq.trans (card_edgeFinset_cycleStarGraph_sub hk hn)

/-- For `3 ≤ k` and `k ≤ n`, `SimpleGraph.cycleStarIndexedGraph k n` has maximum degree
`n - k + 2`. -/
theorem maxDegree_cycleStarIndexedGraph {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    (cycleStarIndexedGraph k n).maxDegree = n - k + 2 :=
  (cycleStarIndexedIso hk hn).maxDegree_eq.trans (maxDegree_cycleStarGraph hk)

/-- For `3 ≤ k` and `k ≤ n`, the cycle-star graph $CS_{k, n - k}$ has maximum degree
`n - k + 2`. -/
theorem maxDegree_cycleStarGraph_sub {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    (cycleStarGraph k (n - k)).maxDegree = n - k + 2 :=
  (cycleStarIndexedIso hk hn).symm.maxDegree_eq.trans (maxDegree_cycleStarIndexedGraph hk hn)

/-! ### 4. Connectedness, Cycle Containment, Metric, Eccentricity, Radius, Center, and Diameter -/

/-- For `1 ≤ k`, `SimpleGraph.cycleStarGraph k m` is connected. -/
theorem connected_cycleStarGraph {k m : ℕ} (hk : 1 ≤ k) : (cycleStarGraph k m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl ⟨0, by omega⟩, ?_⟩
  rintro (i | l)
  · exact ((preconnected_cycleGraph ⟨0, by omega⟩ i).map (cycleStarCycleEmbedding k m).toHom)
  · exact Adj.reachable (by simp)

/-- For `3 ≤ k`, `SimpleGraph.cycleStarGraph k m` admits an explicit simple cycle of length `k`
supported on its cycle vertices. -/
theorem exists_isCycle_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    ∃ (v : Fin k ⊕ Fin m) (p : (cycleStarGraph k m).Walk v v), p.IsCycle ∧ p.length = k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  refine ⟨(cycleStarCycleEmbedding (k' + 3) m).toHom 0,
    (cycleGraph.cycle k').map (cycleStarCycleEmbedding (k' + 3) m).toHom, ?_, ?_⟩
  · exact cycleGraph.isCycle_cycle.map (cycleStarCycleEmbedding (k' + 3) m).injective
  · rw [Walk.length_map, cycleGraph.length_cycle]

/-- For `3 ≤ k`, `SimpleGraph.cycleStarGraph k m` contains a copy of `SimpleGraph.cycleGraph k`. -/
theorem cycleGraph_isContained_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    cycleGraph k ⊑ cycleStarGraph k m :=
  (cycleGraph_isContained_iff hk).mpr (exists_isCycle_cycleStarGraph hk)

section MetricHelpers

private theorem edist_ge_of_step_bound {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (u v : V) (hu : f u = 0) (hstep : ∀ x y, G.Adj x y → f y ≤ f x + 1) :
    (f v : ℕ∞) ≤ G.edist u v := by
  refine le_iInf fun p ↦ ?_
  suffices hwalk : ∀ {x y : V} (q : G.Walk x y), f y ≤ f x + q.length by
    exact Nat.cast_le.mpr (by simpa [hu] using hwalk p)
  intro x y q
  induction q with
  | nil => simp
  | @cons a b c hab q ih =>
    have h1 := hstep a b hab
    simp only [Walk.length_cons]
    omega

private theorem cycDist_step_le {k : ℕ} (hk : 3 ≤ k) (a x y : Fin k)
    (hxy : (cycleGraph k).Adj x y) :
    min (y - a).val (a - y).val ≤ min (x - a).val (a - x).val + 1 := by
  rw [cycleGraph_adj', fin_val_sub_eq x y, fin_val_sub_eq y x] at hxy
  rw [fin_val_sub_eq y a, fin_val_sub_eq a y, fin_val_sub_eq x a, fin_val_sub_eq a x]
  split_ifs at hxy ⊢ <;> omega

private theorem cycDist_le_half {k : ℕ} (a b : Fin k) :
    min (b - a).val (a - b).val ≤ k / 2 := by
  rw [fin_val_sub_eq b a, fin_val_sub_eq a b]
  split_ifs <;> omega

private theorem cycDist_zero_eq {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    min (i - ⟨0, by omega⟩).val ((⟨0, by omega⟩ : Fin k) - i).val = min i.val (k - i.val) := by
  rw [fin_val_sub_eq i ⟨0, by omega⟩, fin_val_sub_eq ⟨0, by omega⟩ i]
  split_ifs <;> simp_all

private theorem cycDist_far_eq_half {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    let b : Fin k := ⟨(a.val + k / 2) % k, Nat.mod_lt _ (by omega)⟩
    min (b - a).val (a - b).val = k / 2 := by
  intro b
  have hbval : b.val = if a.val + k / 2 < k then a.val + k / 2 else a.val + k / 2 - k := by
    dsimp [b]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc
        (a.val + k / 2) % k = (k + (a.val + k / 2 - k)) % k := by congr 1; omega
        _ = a.val + k / 2 - k := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [fin_val_sub_eq b a, fin_val_sub_eq a b, hbval]
  split_ifs <;> omega

private theorem edist_cycleStarGraph_inl_mod_add_le {k m : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    ∀ d : ℕ,
      (cycleStarGraph k m).edist (.inl a)
        (.inl ⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩) ≤ d
  | 0 => by
    have ha : (⟨(a.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a := by
      ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
    rw [ha, edist_self]; exact zero_le
  | d + 1 => by
    let cur : Fin k := ⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩
    let nxt : Fin k := ⟨(a.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩
    have hnxt : nxt = ⟨(cur.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [cur, nxt]; rw [Nat.mod_add_mod, Nat.add_assoc]
    have hadj : (cycleStarGraph k m).Adj (.inl cur) (.inl nxt) :=
      hnxt ▸ cycleStarGraph_adj_inl_mod_succ hk cur
    calc
      (cycleStarGraph k m).edist (.inl a) (.inl nxt)
        ≤ (cycleStarGraph k m).edist (.inl a) (.inl cur) +
            (cycleStarGraph k m).edist (.inl cur) (.inl nxt) := SimpleGraph.edist_triangle
      _ ≤ (d : ℕ∞) + 1 :=
          add_le_add (edist_cycleStarGraph_inl_mod_add_le hk a d) (edist_eq_one_iff_adj.mpr hadj).le
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private theorem cycleStar_potential_edist_ge {k m : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    let f : Fin k ⊕ Fin m → ℕ := fun
      | .inl w => min (w - i).val (i - w).val
      | .inr _ => min i.val (k - i.val) + 1
    ∀ v : Fin k ⊕ Fin m, (f v : ℕ∞) ≤ (cycleStarGraph k m).edist (.inl i) v := by
  intro f v
  have hfi : f (.inl i) = 0 := by dsimp [f]; rw [fin_val_sub_eq i i]; simp
  refine edist_ge_of_step_bound f (.inl i) v hfi ?_
  rintro (x | l') (y | r') hxy
  · exact cycDist_step_le hk i x y hxy
  · rw [cycleStarGraph_adj_inl_inr] at hxy; dsimp only [f]
    rw [fin_val_sub_eq x i, fin_val_sub_eq i x]; split_ifs <;> omega
  · rw [cycleStarGraph_adj_inr_inl] at hxy; dsimp only [f]
    rw [fin_val_sub_eq y i, fin_val_sub_eq i y]; split_ifs <;> omega
  · exact False.elim hxy

private theorem fin_add_sub_mod_eq {k : ℕ} (hk : 1 ≤ k) (a b : Fin k) :
    (⟨(a.val + (b - a).val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b := by
  ext; dsimp only; rw [fin_val_sub_eq b a]
  split_ifs with hlt
  · calc (a.val + (k + b.val - a.val)) % k = (k + b.val) % k := by congr 1; omega
      _ = b.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
  · calc (a.val + (b.val - a.val)) % k = b.val % k := by congr 1; omega
      _ = b.val := Nat.mod_eq_of_lt b.isLt

end MetricHelpers

/-- Exact extended distance between any two cycle vertices `.inl i` and `.inl j` in
`SimpleGraph.cycleStarGraph k m` (`3 ≤ k`). -/
theorem edist_cycleStarGraph_inl_inl {k m : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleStarGraph k m).edist (.inl i) (.inl j) = (min (j - i).val (i - j).val : ℕ) := by
  apply le_antisymm
  · rcases le_total (j - i).val (i - j).val with hle | hle
    · rw [Nat.min_eq_left hle]
      simpa [fin_add_sub_mod_eq (by omega) i j] using
        edist_cycleStarGraph_inl_mod_add_le (m := m) (by omega) i (j - i).val
    · rw [Nat.min_eq_right hle, edist_comm]
      simpa [fin_add_sub_mod_eq (by omega) j i] using
        edist_cycleStarGraph_inl_mod_add_le (m := m) (by omega) j (i - j).val
  · exact cycleStar_potential_edist_ge hk i (.inl j)

/-- Exact extended distance between a cycle vertex `.inl i` and a pendant leaf `.inr l` in
`SimpleGraph.cycleStarGraph k m` (`3 ≤ k`). -/
theorem edist_cycleStarGraph_inl_inr {k m : ℕ} (hk : 3 ≤ k) (i : Fin k) (l : Fin m) :
    (cycleStarGraph k m).edist (.inl i) (.inr l) = (min i.val (k - i.val) + 1 : ℕ) := by
  let h0 : Fin k := ⟨0, by omega⟩
  apply le_antisymm
  · have h0l : (cycleStarGraph k m).edist (.inl h0) (.inr l) = 1 :=
      edist_eq_one_iff_adj.mpr rfl
    calc
      (cycleStarGraph k m).edist (.inl i) (.inr l)
        ≤ (cycleStarGraph k m).edist (.inl i) (.inl h0) +
            (cycleStarGraph k m).edist (.inl h0) (.inr l) :=
          SimpleGraph.edist_triangle
      _ = ((min (h0 - i).val (i - h0).val : ℕ) : ℕ∞) + 1 := by
          rw [h0l, edist_cycleStarGraph_inl_inl hk i h0]
      _ = (min i.val (k - i.val) + 1 : ℕ) := by
          rw [Nat.min_comm, cycDist_zero_eq (by omega) i]
          push_cast
          rfl
  · exact cycleStar_potential_edist_ge hk i (.inr l)

/-- Exact extended distance between a pendant leaf `.inr l` and a cycle vertex `.inl j` in
`SimpleGraph.cycleStarGraph k m` (`3 ≤ k`). -/
theorem edist_cycleStarGraph_inr_inl {k m : ℕ} (hk : 3 ≤ k) (l : Fin m) (j : Fin k) :
    (cycleStarGraph k m).edist (.inr l) (.inl j) = (min j.val (k - j.val) + 1 : ℕ) := by
  rw [edist_comm, edist_cycleStarGraph_inl_inr hk j l]

/-- Exact extended distance between two pendant leaves `.inr l` and `.inr r` in
`SimpleGraph.cycleStarGraph k m` (`1 ≤ k`). -/
theorem edist_cycleStarGraph_inr_inr {k m : ℕ} (hk : 1 ≤ k) (l r : Fin m) :
    (cycleStarGraph k m).edist (.inr l) (.inr r) = if l = r then 0 else 2 := by
  split_ifs with hlr
  · subst hlr
    simp
  · rw [edist_eq_two_iff]
    refine ⟨by simp [hlr], by simp, ⟨.inl ⟨0, by omega⟩, ?_⟩⟩
    rw [mem_commonNeighbors]
    exact ⟨rfl, rfl⟩

/-- For `3 ≤ k`, the hub vertex `.inl 0` of `SimpleGraph.cycleStarGraph k m` has eccentricity
`k / 2`. -/
theorem eccent_hub_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    (cycleStarGraph k m).eccent (.inl ⟨0, by omega⟩) = (k / 2 : ℕ) := by
  let h0 : Fin k := ⟨0, by omega⟩
  apply le_antisymm
  · rw [eccent_le_iff]
    rintro (j | r)
    · rw [edist_cycleStarGraph_inl_inl hk, Nat.cast_le]
      exact cycDist_le_half h0 j
    · rw [edist_cycleStarGraph_inl_inr hk, Nat.cast_le]
      dsimp [h0]
      omega
  · let far : Fin k := ⟨(h0.val + k / 2) % k, Nat.mod_lt _ (by omega)⟩
    refine le_trans ?_ (edist_le_eccent (v := .inl far))
    rw [edist_cycleStarGraph_inl_inl hk, Nat.cast_le]
    exact (cycDist_far_eq_half hk h0).ge

/-- For `3 ≤ k`, every pendant leaf `.inr l` of `SimpleGraph.cycleStarGraph k m` has eccentricity
`k / 2 + 1`. -/
theorem eccent_leaf_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) (l : Fin m) :
    (cycleStarGraph k m).eccent (.inr l) = (k / 2 + 1 : ℕ) := by
  apply le_antisymm
  · rw [eccent_le_iff]
    rintro (j | r)
    · rw [edist_cycleStarGraph_inr_inl hk, Nat.cast_le]; omega
    · rw [edist_cycleStarGraph_inr_inr (by omega)]
      split_ifs
      · simp
      · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]; omega
  · refine le_trans ?_ (edist_le_eccent (v := .inl ⟨k / 2, by omega⟩))
    rw [edist_cycleStarGraph_inr_inl hk, Nat.cast_le]; dsimp only; omega

/-- For `3 ≤ k`, the radius of `SimpleGraph.cycleStarGraph k m` is `k / 2`. -/
theorem radius_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    (cycleStarGraph k m).radius = (k / 2 : ℕ) := by
  apply le_antisymm
  · rw [← eccent_hub_cycleStarGraph hk]; exact radius_le_eccent
  · refine le_iInf ?_
    rintro (i | l)
    · let far : Fin k := ⟨(i.val + k / 2) % k, Nat.mod_lt _ (by omega)⟩
      refine le_trans ?_ (edist_le_eccent (v := .inl far))
      rw [edist_cycleStarGraph_inl_inl hk, Nat.cast_le]
      exact (cycDist_far_eq_half hk i).ge
    · rw [eccent_leaf_cycleStarGraph hk l, Nat.cast_le]; omega

/-- For `3 ≤ k`, the hub vertex `.inl 0` belongs to the center of
`SimpleGraph.cycleStarGraph k m`. -/
theorem hub_mem_center_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    (.inl ⟨0, by omega⟩ : Fin k ⊕ Fin m) ∈ (cycleStarGraph k m).center := by
  rw [mem_center_iff, eccent_hub_cycleStarGraph hk, radius_cycleStarGraph hk]

/-- For `3 ≤ k` and `1 ≤ m`, the extended diameter of `SimpleGraph.cycleStarGraph k m` is
`k / 2 + 1`. -/
theorem ediam_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (cycleStarGraph k m).ediam = (k / 2 + 1 : ℕ) := by
  apply le_antisymm
  · refine ediam_le_of_edist_le ?_
    rintro (i | l) (j | r)
    · rw [edist_cycleStarGraph_inl_inl hk, Nat.cast_le]; have := cycDist_le_half i j; omega
    · rw [edist_cycleStarGraph_inl_inr hk, Nat.cast_le]; omega
    · rw [edist_cycleStarGraph_inr_inl hk, Nat.cast_le]; omega
    · exact edist_le_eccent.trans (eccent_leaf_cycleStarGraph hk l).le
  · let l0 : Fin m := ⟨0, by omega⟩
    rw [← eccent_leaf_cycleStarGraph hk l0]; exact eccent_le_ediam

/-- For `3 ≤ k` and `1 ≤ m`, the diameter of `SimpleGraph.cycleStarGraph k m` is `k / 2 + 1`. -/
theorem diam_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (cycleStarGraph k m).diam = k / 2 + 1 := by
  rw [diam, ediam_cycleStarGraph hk hm, ENat.toNat_natCast]

/-! ### 5. Concrete Witnesses: $CS_{3, 4}$ and $CS_{4, 3}$ -/

/-- The cycle-star graph $CS_{3, 4}$ has `7` edges. -/
theorem card_edgeFinset_cycleStarGraph_3_4 : #(cycleStarGraph 3 4).edgeFinset = 7 := by simp

/-- The cycle-star graph $CS_{4, 3}$ has `7` edges. -/
theorem card_edgeFinset_cycleStarGraph_4_3 : #(cycleStarGraph 4 3).edgeFinset = 7 := by simp

/-- The cycle-star graph $CS_{3, 4}$ has maximum degree `6`. -/
theorem maxDegree_cycleStarGraph_3_4 : (cycleStarGraph 3 4).maxDegree = 6 := by simp

/-- The cycle-star graph $CS_{4, 3}$ has maximum degree `5`. -/
theorem maxDegree_cycleStarGraph_4_3 : (cycleStarGraph 4 3).maxDegree = 5 := by simp

/-- The cycle-star graph $CS_{3, 4}$ has radius `1`. -/
theorem radius_cycleStarGraph_3_4 : (cycleStarGraph 3 4).radius = 1 := by
  rw [radius_cycleStarGraph (by decide)]; rfl

/-- The cycle-star graph $CS_{4, 3}$ has radius `2`. -/
theorem radius_cycleStarGraph_4_3 : (cycleStarGraph 4 3).radius = 2 := by
  rw [radius_cycleStarGraph (by decide)]; rfl

/-- The cycle-star graph $CS_{3, 4}$ has diameter `2`. -/
theorem diam_cycleStarGraph_3_4 : (cycleStarGraph 3 4).diam = 2 := by
  rw [diam_cycleStarGraph (by decide) (by decide)]

/-- The cycle-star graph $CS_{4, 3}$ has diameter `3`. -/
theorem diam_cycleStarGraph_4_3 : (cycleStarGraph 4 3).diam = 3 := by
  rw [diam_cycleStarGraph (by decide) (by decide)]

/-- Although $CS_{3, 4}$ and $CS_{4, 3}$ both have `7` vertices and `7` edges, they are not
isomorphic as simple graphs. -/
theorem not_nonempty_iso_cycleStarGraph_3_4_4_3 :
    ¬ Nonempty (cycleStarGraph 3 4 ≃g cycleStarGraph 4 3) := by
  rintro ⟨f⟩
  have hdeg := f.maxDegree_eq
  rw [maxDegree_cycleStarGraph_3_4, maxDegree_cycleStarGraph_4_3] at hdeg
  omega

end Papers.arxiv_2405_12263
