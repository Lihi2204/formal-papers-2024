module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic

/-!
# Generic Walk Snaking, Folding, and Cycle Splicing for Simple Graphs

This module provides reusable `SimpleGraph.Walk` infrastructure supporting the inductive
Hamiltonian path and cycle constructions in Section 8 of Luka Podrug, *"Horadam cubes"*
(`arXiv:2410.03193v1`), under standard Lean axioms:

* disjoint-path concatenation and embedding bridge lemmas (`isPath_append_cons_of_disjoint`,
  `isHamiltonian_append_cons_of_disjoint`, `isHamiltonian_append_of_embeddings`);
* canonical walks on `pathGraph n` (`pathGraphUpWalk`, `pathGraphHamWalk`, `pathGraphDownWalk`)
  and the reversal automorphism `pathGraphRevIso` / `boxProdPathRevIso`;
* snaking a walk across `pathGraph m □ G` (`boxProdPathSnake`, `boxProdPathSnakeDown`) together
  with exact vertex support, Hamiltonicity, contiguous slice decomposition, and edge-membership
  lemmas;
* the closed spine-and-snake Hamiltonian cycle `boxProdEvenCycle` on `pathGraph m □ G` for even
  `2 ≤ m`, exposing intact boundary subpaths in rows `0` and `m - 1`;
* disjoint cycle splicing (`spliceDisjointCycles`), contiguous subpath replacement in cycles
  (`replaceSubpathInCycle`), and `boxProdPathFold` for folding `pathGraph (b + 1) □ G` along
  even-order paths.

## Main declarations

* `Papers.arxiv_2410_03193.isHamiltonian_append_of_embeddings`
* `Papers.arxiv_2410_03193.pathGraphHamWalk`, `Papers.arxiv_2410_03193.pathGraphDownWalk`
* `Papers.arxiv_2410_03193.boxProdPathSnake`, `Papers.arxiv_2410_03193.boxProdPathSnakeDown`
* `Papers.arxiv_2410_03193.boxProdEvenCycle`
* `Papers.arxiv_2410_03193.spliceDisjointCycles`,
  `Papers.arxiv_2410_03193.replaceSubpathInCycle`,
  `Papers.arxiv_2410_03193.boxProdPathFold`

## Source correspondence

Supports the inductive path, grid-folding, and cycle-merging arguments of Section 8
(`main.tex`, `arXiv:2410.03193v1`, lines 1009–1365).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Disjoint-path concatenation, box-product walk maps, and edge helpers -/

/-- Mapping a walk along an injective graph homomorphism preserves `Walk.IsPath`. -/
theorem isPath_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath :=
  hp.map hf

/-- Mapping a walk preserves edge membership via `Sym2.map`. -/
theorem mem_edges_map_of_mem {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) :
    Sym2.map f e ∈ (p.map f).edges := by
  rw [Walk.edges_map]
  exact List.mem_map_of_mem he

/-- Mapping a walk preserves `s(x, y)` edge membership as `s(f x, f y)`. -/
theorem mem_edges_map_pair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v x y : V} {p : G.Walk u v} (he : s(x, y) ∈ p.edges) :
    s(f x, f y) ∈ (p.map f).edges :=
  mem_edges_map_of_mem f he

/-- Joining two support-disjoint paths `p : G.Walk u v` and `q : G.Walk v' w` across an edge
`hadj : G.Adj v v'` yields a path. -/
theorem isPath_append_cons_of_disjoint {V : Type*} {G : SimpleGraph V} {u v v' w : V}
    {p : G.Walk u v} {q : G.Walk v' w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.Disjoint q.support) (hadj : G.Adj v v') :
    (p.append (Walk.cons hadj q)).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
  exact ⟨hp.support_nodup, hq.support_nodup, hdisj⟩

/-- Vertex membership in the bridged concatenation `p.append (Walk.cons hadj q)`. -/
@[scoped grind =]
theorem mem_support_append_cons_iff {V : Type*} {G : SimpleGraph V} {u v v' w x : V}
    {p : G.Walk u v} {q : G.Walk v' w} (hadj : G.Adj v v') :
    x ∈ (p.append (Walk.cons hadj q)).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
  constructor
  · rintro (h | rfl | h)
    · exact Or.inl h
    · exact Or.inl p.end_mem_support
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Joining two support-disjoint paths that together cover every vertex across a bridging edge
produces a Hamiltonian walk. -/
theorem isHamiltonian_append_cons_of_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v v' w : V} {p : G.Walk u v} {q : G.Walk v' w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.Disjoint q.support) (hadj : G.Adj v v')
    (hcover : ∀ x : V, x ∈ p.support ∨ x ∈ q.support) :
    (p.append (Walk.cons hadj q)).IsHamiltonian :=
  (isPath_append_cons_of_disjoint hp hq hdisj hadj).isHamiltonian_of_mem
    fun x ↦ (mem_support_append_cons_iff hadj).mpr (hcover x)

/-- Left-walk edges are preserved by bridged concatenation. -/
theorem mem_edges_append_cons_left {V : Type*} {G : SimpleGraph V} {u v v' w : V}
    {p : G.Walk u v} {q : G.Walk v' w} (hadj : G.Adj v v') {e : Sym2 V} (he : e ∈ p.edges) :
    e ∈ (p.append (Walk.cons hadj q)).edges := by
  rw [Walk.edges_append]
  exact List.mem_append_left _ he

/-- Right-walk edges are preserved by bridged concatenation. -/
theorem mem_edges_append_cons_right {V : Type*} {G : SimpleGraph V} {u v v' w : V}
    {p : G.Walk u v} {q : G.Walk v' w} (hadj : G.Adj v v') {e : Sym2 V} (he : e ∈ q.edges) :
    e ∈ (p.append (Walk.cons hadj q)).edges := by
  rw [Walk.edges_append, Walk.edges_cons]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ he)

/-- The bridging edge belongs to `p.append (Walk.cons hadj q)`. -/
theorem mem_edges_append_cons_bridge {V : Type*} {G : SimpleGraph V} {u v v' w : V}
    {p : G.Walk u v} {q : G.Walk v' w} (hadj : G.Adj v v') :
    s(v, v') ∈ (p.append (Walk.cons hadj q)).edges := by
  rw [Walk.edges_append, Walk.edges_cons]
  exact List.mem_append_right _ List.mem_cons_self

/-- Two Hamiltonian walks on complementary induced embeddings `f₁ : G₁ ↪g H` and `f₂ : G₂ ↪g H`
joined by a cross edge `hadj : H.Adj (f₁ v₁) (f₂ u₂)` concatenate to a Hamiltonian walk on `H`. -/
theorem isHamiltonian_append_of_embeddings {V₁ V₂ W : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W}
    (f₁ : G₁ ↪g H) (f₂ : G₂ ↪g H)
    (hdisj : ∀ x y, f₁ x ≠ f₂ y)
    (hcover : ∀ z : W, (∃ x, f₁ x = z) ∨ (∃ y, f₂ y = z))
    {u₁ v₁ : V₁} {u₂ v₂ : V₂}
    {p₁ : G₁.Walk u₁ v₁} {p₂ : G₂.Walk u₂ v₂}
    (hp₁ : p₁.IsHamiltonian) (hp₂ : p₂.IsHamiltonian)
    (hadj : H.Adj (f₁ v₁) (f₂ u₂)) :
    ((p₁.map f₁.toHom).append (Walk.cons hadj (p₂.map f₂.toHom))).IsHamiltonian := by
  refine isHamiltonian_append_cons_of_disjoint
    (hp₁.isPath.map f₁.injective) (hp₂.isPath.map f₂.injective) ?_ hadj ?_
  · intro z hz₁ hz₂
    rw [Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨x, _, rfl⟩ := hz₁
    obtain ⟨y, _, hxy⟩ := hz₂
    exact hdisj x y hxy.symm
  · intro z
    rcases hcover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl (by rw [Walk.support_map]; exact List.mem_map_of_mem (hp₁.mem_support x))
    · exact Or.inr (by rw [Walk.support_map]; exact List.mem_map_of_mem (hp₂.mem_support y))

/-- Vertex membership in `p.boxProdRight G a`. -/
@[scoped simp]
theorem mem_support_walk_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) (z : V × W) :
    z ∈ (p.boxProdRight G a).support ↔ z.1 = a ∧ z.2 ∈ p.support := by
  have h := Walk.support_map (G.boxProdRight H a).toHom p
  change (p.boxProdRight G a).support = p.support.map (Prod.mk a) at h
  rw [h, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨ha, hz⟩
    exact ⟨z.2, hz, Prod.ext ha.symm rfl⟩

/-- Vertex membership in `p.boxProdLeft H b`. -/
@[scoped simp]
theorem mem_support_walk_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (p : G.Walk a₁ a₂) (z : V × W) :
    z ∈ (p.boxProdLeft H b).support ↔ z.2 = b ∧ z.1 ∈ p.support := by
  have h := Walk.support_map (G.boxProdLeft H b).toHom p
  change (p.boxProdLeft H b).support = p.support.map (fun x ↦ (x, b)) at h
  rw [h, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨hb, hz⟩
    exact ⟨z.1, hz, Prod.ext rfl hb.symm⟩

/-- `Walk.IsPath` preservation under `Walk.boxProdRight`. -/
theorem isPath_walk_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} {p : H.Walk b₁ b₂} (hp : p.IsPath) :
    (p.boxProdRight G a).IsPath :=
  hp.map (G.boxProdRight H a).injective

/-- `Walk.IsPath` preservation under `Walk.boxProdLeft`. -/
theorem isPath_walk_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} {p : G.Walk a₁ a₂} (hp : p.IsPath) :
    (p.boxProdLeft H b).IsPath :=
  hp.map (G.boxProdLeft H b).injective

/-- Edge membership in `p.boxProdRight G a`. -/
theorem mem_edges_walk_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} {p : H.Walk b₁ b₂} {e : Sym2 W} (he : e ∈ p.edges) :
    Sym2.map (G.boxProdRight H a) e ∈ (p.boxProdRight G a).edges :=
  mem_edges_map_of_mem (G.boxProdRight H a).toHom he

/-- Every edge of `p.boxProdLeft H b` lies entirely inside the `b`-column `V × {b}`. -/
theorem eq_of_mem_edges_walk_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} {p : G.Walk a₁ a₂} {x y : V × W}
    (he : s(x, y) ∈ (p.boxProdLeft H b).edges) : x.2 = b ∧ y.2 = b := by
  have hx := Walk.fst_mem_support_of_mem_edges _ he
  have hy := Walk.snd_mem_support_of_mem_edges _ he
  exact ⟨((mem_support_walk_boxProdLeft b p x).mp hx).1,
    ((mem_support_walk_boxProdLeft b p y).mp hy).1⟩

private lemma length_walk_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (p : G.Walk a₁ a₂) :
    (p.boxProdLeft H b).length = p.length :=
  Walk.length_map _ p

/-! ### 2. Canonical walks and reversal automorphism on `pathGraph n` -/

/-- Canonical walk in `pathGraph n` from `0` to `k` (`k < n`). -/
def pathGraphUpWalk (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), (pathGraph n).Walk ⟨0, by omega⟩ ⟨k, hk⟩
  | 0, _ => Walk.nil
  | k + 1, hk =>
    (pathGraphUpWalk n k (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))

/-- Support characterization for `pathGraphUpWalk`: a vertex `x` lies on the prefix walk up to `k`
iff `x.val ≤ k`. -/
theorem mem_support_pathGraphUpWalk {n k : ℕ} (hk : k < n) (x : Fin n) :
    x ∈ (pathGraphUpWalk n k hk).support ↔ x.val ≤ k := by
  induction k with
  | zero =>
    change x ∈ (Walk.nil : (pathGraph n).Walk ⟨0, hk⟩ ⟨0, hk⟩).support ↔ x.val ≤ 0
    rw [Walk.support_nil, List.mem_singleton, Fin.ext_iff]
    dsimp only
    omega
  | succ k ih =>
    change x ∈ ((pathGraphUpWalk n k (by omega)).concat _).support ↔ x.val ≤ k + 1
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, ih (by omega), Fin.ext_iff]
    dsimp only
    omega

/-- Every prefix walk `pathGraphUpWalk n k hk` is a simple path. -/
theorem isPath_pathGraphUpWalk {n k : ℕ} (hk : k < n) :
    (pathGraphUpWalk n k hk).IsPath := by
  induction k with
  | zero => exact Walk.IsPath.nil
  | succ k ih =>
    change ((pathGraphUpWalk n k (by omega)).concat _).IsPath
    rw [Walk.isPath_concat, mem_support_pathGraphUpWalk (by omega)]
    exact ⟨ih (by omega), by dsimp only; omega⟩

/-- Every consecutive edge `s(i, i + 1)` with `i < k` belongs to `pathGraphUpWalk n k hk`. -/
theorem mem_edges_pathGraphUpWalk {n k : ℕ} (hk : k < n) {i : ℕ} (hi : i < k) :
    s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) ∈ (pathGraphUpWalk n k hk).edges := by
  induction k with
  | zero => omega
  | succ k ih =>
    change s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) ∈
      ((pathGraphUpWalk n k (by omega)).concat _).edges
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact Or.inl (ih (by omega) hik)
    · exact Or.inr rfl

/-- Canonical Hamiltonian walk in `pathGraph n` from `0` to `n - 1` when `1 ≤ n`. -/
def pathGraphHamWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraph n).Walk ⟨0, hn⟩ ⟨n - 1, by omega⟩ :=
  pathGraphUpWalk n (n - 1) (by omega)

/-- Definitional unfolding of `pathGraphHamWalk`. -/
theorem pathGraphHamWalk_def (n : ℕ) (hn : 1 ≤ n) :
    pathGraphHamWalk n hn = pathGraphUpWalk n (n - 1) (by omega) := by
  rfl

/-- `pathGraphHamWalk n hn` is a Hamiltonian path in `pathGraph n`. -/
theorem isHamiltonian_pathGraphHamWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraphHamWalk n hn).IsHamiltonian := by
  rw [pathGraphHamWalk_def]
  refine (isPath_pathGraphUpWalk (by omega)).isHamiltonian_of_mem fun x ↦ ?_
  rw [mem_support_pathGraphUpWalk]
  omega

/-- Every edge `s(i, i + 1)` (`i + 1 < n`) belongs to `pathGraphHamWalk n hn`. -/
theorem mem_edges_pathGraphHamWalk {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    s(⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ (pathGraphHamWalk n hn).edges := by
  rw [pathGraphHamWalk_def]
  exact mem_edges_pathGraphUpWalk (by omega) (by omega)

/-- Reverse canonical Hamiltonian walk in `pathGraph n` from `n - 1` down to `0`. -/
def pathGraphDownWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraph n).Walk ⟨n - 1, by omega⟩ ⟨0, hn⟩ :=
  (pathGraphHamWalk n hn).reverse

/-- Definitional unfolding of `pathGraphDownWalk`. -/
theorem pathGraphDownWalk_def (n : ℕ) (hn : 1 ≤ n) :
    pathGraphDownWalk n hn = (pathGraphHamWalk n hn).reverse := by
  rfl

/-- `pathGraphDownWalk n hn` is a Hamiltonian path in `pathGraph n`. -/
theorem isHamiltonian_pathGraphDownWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraphDownWalk n hn).IsHamiltonian := by
  rw [pathGraphDownWalk_def]
  exact (isHamiltonian_pathGraphHamWalk n hn).reverse

/-- Every edge `s(i, i + 1)` (`i + 1 < n`) belongs to `pathGraphDownWalk n hn`. -/
theorem mem_edges_pathGraphDownWalk {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    s(⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ (pathGraphDownWalk n hn).edges := by
  rw [pathGraphDownWalk_def, Walk.edges_reverse, List.mem_reverse]
  exact mem_edges_pathGraphHamWalk hn hi

/-- Reversal automorphism `i ↦ n - 1 - i` on `pathGraph n`. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by change n - 1 - (n - 1 - i.val) = i.val; omega)
  right_inv i := Fin.ext (by change n - 1 - (n - 1 - i.val) = i.val; omega)
  map_rel_iff' {i j} := by
    simp only [pathGraph_adj]
    change (n - 1 - i.val) + 1 = n - 1 - j.val ∨ (n - 1 - j.val) + 1 = n - 1 - i.val ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
    omega

/-- Definitional unfolding of `pathGraphRevIso`. -/
theorem pathGraphRevIso_def (n : ℕ) (i : Fin n) :
    pathGraphRevIso n i = ⟨n - 1 - i.val, by omega⟩ := by
  rfl

/-- Coordinate evaluation of `pathGraphRevIso`. -/
@[simp, grind =]
theorem pathGraphRevIso_apply (n : ℕ) (i : Fin n) :
    (pathGraphRevIso n i : ℕ) = n - 1 - i.val := by
  rfl

/-- Coordinate evaluation of `(pathGraphRevIso n).symm`. -/
@[simp, grind =]
theorem pathGraphRevIso_symm_apply (n : ℕ) (i : Fin n) :
    ((pathGraphRevIso n).symm i : ℕ) = n - 1 - i.val := by
  rfl

/-- Reversal automorphism `(i, x) ↦ (m - 1 - i, x)` on `pathGraph m □ G`. -/
def boxProdPathRevIso (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    (pathGraph m □ G) ≃g (pathGraph m □ G) where
  toFun p := (pathGraphRevIso m p.1, p.2)
  invFun p := ((pathGraphRevIso m).symm p.1, p.2)
  left_inv p := Prod.ext ((pathGraphRevIso m).left_inv p.1) rfl
  right_inv p := Prod.ext ((pathGraphRevIso m).right_inv p.1) rfl
  map_rel_iff' {p q} := by
    simp only [boxProd_adj, Equiv.coe_fn_mk, (pathGraphRevIso m).map_rel_iff,
      (pathGraphRevIso m).injective.eq_iff]

/-- Definitional unfolding of `boxProdPathRevIso`. -/
theorem boxProdPathRevIso_def (m : ℕ) {V : Type*} (G : SimpleGraph V) (p : Fin m × V) :
    boxProdPathRevIso m G p = (pathGraphRevIso m p.1, p.2) := by
  rfl

/-- Forward application of `boxProdPathRevIso`. -/
@[simp, grind =]
theorem boxProdPathRevIso_apply (m : ℕ) {V : Type*} (G : SimpleGraph V) (i : Fin m) (x : V) :
    boxProdPathRevIso m G (i, x) = (pathGraphRevIso m i, x) := by
  rfl

/-- Inverse application of `boxProdPathRevIso`. -/
@[simp, grind =]
theorem boxProdPathRevIso_symm_apply (m : ℕ) {V : Type*} (G : SimpleGraph V) (i : Fin m) (x : V) :
    (boxProdPathRevIso m G).symm (i, x) = (pathGraphRevIso m i, x) := by
  rfl

/-! ### 3. Snaking a walk across `pathGraph m □ G` -/

/-- Starting endpoint of slice `k` in a snake walk over `p : G.Walk u v`. -/
def snakeStart {V : Type*} (u v : V) (k : ℕ) : V :=
  if k % 2 = 0 then u else v

/-- Definitional unfolding of `snakeStart`. -/
theorem snakeStart_def {V : Type*} (u v : V) (k : ℕ) :
    snakeStart u v k = if k % 2 = 0 then u else v := by
  rfl

/-- Evaluation of `snakeStart` on even indices. -/
@[simp, grind =]
theorem snakeStart_even {V : Type*} (u v : V) {k : ℕ} (hk : k % 2 = 0) :
    snakeStart u v k = u := by
  rw [snakeStart_def]
  split_ifs
  rfl

/-- Evaluation of `snakeStart` on odd indices. -/
@[simp, grind =]
theorem snakeStart_odd {V : Type*} (u v : V) {k : ℕ} (hk : k % 2 = 1) :
    snakeStart u v k = v := by
  rw [snakeStart_def]
  split_ifs with h
  · omega
  · rfl

/-- Ending endpoint of slice `k` in a snake walk over `p : G.Walk u v`. -/
def snakeEnd {V : Type*} (u v : V) (k : ℕ) : V :=
  if k % 2 = 0 then v else u

/-- Definitional unfolding of `snakeEnd`. -/
theorem snakeEnd_def {V : Type*} (u v : V) (k : ℕ) :
    snakeEnd u v k = if k % 2 = 0 then v else u := by
  rfl

/-- Evaluation of `snakeEnd` on even indices. -/
@[simp, grind =]
theorem snakeEnd_even {V : Type*} (u v : V) {k : ℕ} (hk : k % 2 = 0) :
    snakeEnd u v k = v := by
  rw [snakeEnd_def]
  split_ifs
  rfl

/-- Evaluation of `snakeEnd` on odd indices. -/
@[simp, grind =]
theorem snakeEnd_odd {V : Type*} (u v : V) {k : ℕ} (hk : k % 2 = 1) :
    snakeEnd u v k = u := by
  rw [snakeEnd_def]
  split_ifs with h
  · omega
  · rfl

/-- Slice transition identity: `snakeStart u v (k + 1) = snakeEnd u v k`. -/
theorem snakeStart_succ {V : Type*} (u v : V) (k : ℕ) :
    snakeStart u v (k + 1) = snakeEnd u v k := by
  rw [snakeStart_def, snakeEnd_def]
  split_ifs <;> first | rfl | omega

/-- The `k`-th alternating copy of `p : G.Walk u v` (`p` for even `k`, `p.reverse` for odd `k`). -/
def snakeSlice {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (k : ℕ) :
    G.Walk (snakeStart u v k) (snakeEnd u v k) :=
  if hk : k % 2 = 0 then
    p.copy (snakeStart_even u v hk).symm (snakeEnd_even u v hk).symm
  else
    p.reverse.copy
      (snakeStart_odd u v (Nat.mod_two_ne_zero.mp hk)).symm
      (snakeEnd_odd u v (Nat.mod_two_ne_zero.mp hk)).symm

/-- Definitional unfolding of `snakeSlice`. -/
theorem snakeSlice_def {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (k : ℕ) :
    snakeSlice p k =
      if hk : k % 2 = 0 then
        p.copy (snakeStart_even u v hk).symm (snakeEnd_even u v hk).symm
      else
        p.reverse.copy
          (snakeStart_odd u v (Nat.mod_two_ne_zero.mp hk)).symm
          (snakeEnd_odd u v (Nat.mod_two_ne_zero.mp hk)).symm := by
  rfl

/-- Evaluation of `snakeSlice` on even indices. -/
theorem snakeSlice_even {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {k : ℕ}
    (hk : k % 2 = 0) :
    snakeSlice p k = p.copy (snakeStart_even u v hk).symm (snakeEnd_even u v hk).symm := by
  rw [snakeSlice_def]
  split_ifs
  rfl

/-- Evaluation of `snakeSlice` on odd indices. -/
theorem snakeSlice_odd {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {k : ℕ}
    (hk : k % 2 = 1) :
    snakeSlice p k = p.reverse.copy (snakeStart_odd u v hk).symm (snakeEnd_odd u v hk).symm := by
  rw [snakeSlice_def]
  split_ifs with h
  · omega
  · rfl

/-- `snakeSlice p k` preserves `Walk.IsPath`. -/
theorem isPath_snakeSlice {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (k : ℕ) : (snakeSlice p k).IsPath := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [snakeSlice_even p hk, Walk.isPath_copy]; exact hp
  · rw [snakeSlice_odd p hk, Walk.isPath_copy]; exact hp.reverse

/-- `snakeSlice p k` has the same vertex support as `p`. -/
@[simp, grind =]
theorem mem_support_snakeSlice {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (k : ℕ) (x : V) : x ∈ (snakeSlice p k).support ↔ x ∈ p.support := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [snakeSlice_even p hk, Walk.support_copy]
  · rw [snakeSlice_odd p hk, Walk.support_copy, Walk.support_reverse, List.mem_reverse]

/-- `snakeSlice p k` has the same undirected edges as `p`. -/
@[simp, grind =]
theorem mem_edges_snakeSlice {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (k : ℕ) (e : Sym2 V) : e ∈ (snakeSlice p k).edges ↔ e ∈ p.edges := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [snakeSlice_even p hk, Walk.edges_copy]
  · rw [snakeSlice_odd p hk, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]

private lemma snakeStepAdj {V : Type*} {G : SimpleGraph V} {m : ℕ} (u v : V)
    (k : ℕ) (hk : k + 1 < m) :
    (pathGraph m □ G).Adj (⟨k, by omega⟩, snakeEnd u v k) (⟨k + 1, hk⟩, snakeEnd u v k) :=
  boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inl rfl))

/-- Snake walk prefix in `pathGraph m □ G` traversing slices `0, 1, ..., k` (`k < m`). -/
def boxProdPathSnakePrefix {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V} (p : G.Walk u v) :
    ∀ (k : ℕ) (hk : k < m),
      (pathGraph m □ G).Walk (⟨0, by omega⟩, u) (⟨k, hk⟩, snakeEnd u v k)
  | 0, hk =>
    (p.boxProdRight (pathGraph m) ⟨0, hk⟩).copy rfl
      (congrArg (Prod.mk (⟨0, hk⟩ : Fin m)) (snakeEnd_even u v (by decide : 0 % 2 = 0)).symm)
  | k + 1, hk =>
    (boxProdPathSnakePrefix p k (by omega)).append
      (Walk.cons (snakeStepAdj u v k hk)
        (((snakeSlice p (k + 1)).boxProdRight (pathGraph m) ⟨k + 1, hk⟩).copy
          (by rw [snakeStart_succ]) rfl))

/-- Support characterization of `boxProdPathSnakePrefix p k hk`. -/
theorem mem_support_boxProdPathSnakePrefix {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    {u v : V} (p : G.Walk u v) (hk : k < m) (z : Fin m × V) :
    z ∈ (boxProdPathSnakePrefix p k hk).support ↔ z.1.val ≤ k ∧ z.2 ∈ p.support := by
  induction k with
  | zero =>
    change z ∈ ((p.boxProdRight (pathGraph m) ⟨0, hk⟩).copy _ _).support ↔ z.1.val ≤ 0 ∧ _
    rw [Walk.support_copy, mem_support_walk_boxProdRight, Fin.ext_iff, Fin.val_mk]
    by_cases hmem : z.2 ∈ p.support <;> simp [hmem]
  | succ k ih =>
    change z ∈ ((boxProdPathSnakePrefix p k (by omega)).append _).support ↔ z.1.val ≤ k + 1 ∧ _
    rw [mem_support_append_cons_iff, ih (by omega), Walk.support_copy,
      mem_support_walk_boxProdRight, mem_support_snakeSlice, Fin.ext_iff, Fin.val_mk]
    by_cases hmem : z.2 ∈ p.support
    · simp [hmem]; omega
    · simp [hmem]

/-- `boxProdPathSnakePrefix p k hk` is a simple path whenever `p.IsPath`. -/
theorem isPath_boxProdPathSnakePrefix {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hk : k < m) :
    (boxProdPathSnakePrefix p k hk).IsPath := by
  induction k with
  | zero =>
    change ((p.boxProdRight (pathGraph m) ⟨0, hk⟩).copy _ _).IsPath
    rw [Walk.isPath_copy]
    exact isPath_walk_boxProdRight (⟨0, hk⟩ : Fin m) hp
  | succ k ih =>
    change ((boxProdPathSnakePrefix p k (by omega)).append _).IsPath
    refine isPath_append_cons_of_disjoint (ih (by omega)) ?_ ?_ (snakeStepAdj u v k hk)
    · rw [Walk.isPath_copy]
      exact isPath_walk_boxProdRight (⟨k + 1, hk⟩ : Fin m) (isPath_snakeSlice hp (k + 1))
    · intro z hz₁ hz₂
      rw [mem_support_boxProdPathSnakePrefix p (by omega)] at hz₁
      rw [Walk.support_copy, mem_support_walk_boxProdRight] at hz₂
      have h1 : z.1.val = k + 1 := congrArg Fin.val hz₂.1
      omega

private lemma append_copy_eq_copy_append_copy {V : Type*} {G : SimpleGraph V}
    {a b c b' : V} (p : G.Walk a b) (q : G.Walk b' c) (hb : b' = b) :
    p.append (q.copy hb rfl) = (p.copy rfl hb.symm).append q := by
  subst hb
  rfl

/-- Contiguous slice decomposition of `boxProdPathSnakePrefix p k hk` at any row `i.val ≤ k`. -/
theorem exists_append_slice_boxProdPathSnakePrefix {V : Type*} {G : SimpleGraph V}
    {m k : ℕ} {u v : V} (p : G.Walk u v) (hk : k < m) {i : Fin m} (hi : i.val ≤ k) :
    ∃ (w₁ : (pathGraph m □ G).Walk (⟨0, by omega⟩, u) (i, snakeStart u v i.val))
      (w₂ : (pathGraph m □ G).Walk (i, snakeEnd u v i.val) (⟨k, hk⟩, snakeEnd u v k)),
      boxProdPathSnakePrefix p k hk =
        w₁.append (((snakeSlice p i.val).boxProdRight (pathGraph m) i).append w₂) := by
  induction k with
  | zero =>
    have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
    subst hi0
    refine ⟨Walk.nil, Walk.nil, ?_⟩
    simp only [Walk.append_nil]
    change (p.boxProdRight (pathGraph m) ⟨0, hk⟩).copy _ _ =
      (snakeSlice p 0).boxProdRight (pathGraph m) ⟨0, hk⟩
    rw [snakeSlice_even p (by decide), Walk.boxProdRight, Walk.boxProdRight, Walk.map_copy]
    rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hi with hik | hieq
    · obtain ⟨w₁, w₂, hw⟩ := ih (by omega) (Nat.lt_succ_iff.mp hik)
      let tailW : (pathGraph m □ G).Walk (⟨k, by omega⟩, snakeEnd u v k)
          (⟨k + 1, hk⟩, snakeEnd u v (k + 1)) :=
        Walk.cons (snakeStepAdj u v k hk)
          (((snakeSlice p (k + 1)).boxProdRight (pathGraph m) ⟨k + 1, hk⟩).copy
            (by rw [snakeStart_succ]) rfl)
      refine ⟨w₁, w₂.append tailW, ?_⟩
      change (boxProdPathSnakePrefix p k (by omega)).append tailW = _
      rw [hw, ← Walk.append_assoc, ← Walk.append_assoc]
    · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext hieq
      subst hi_eq
      have hss : ((⟨k + 1, hk⟩ : Fin m), snakeStart u v (⟨k + 1, hk⟩ : Fin m).val) =
          (⟨k + 1, hk⟩, snakeEnd u v k) := by
        simp only [snakeStart_succ]
      refine ⟨((boxProdPathSnakePrefix p k (by omega)).concat (snakeStepAdj u v k hk)).copy
        rfl hss.symm, Walk.nil, ?_⟩
      change (boxProdPathSnakePrefix p k (by omega)).append
          (Walk.cons (snakeStepAdj u v k hk) _) = _
      simp only [Walk.append_nil]
      rw [← Walk.concat_append]
      exact append_copy_eq_copy_append_copy _ _ _

/-- Snaking a walk `p : G.Walk u v` across `pathGraph m □ G` from `(0, u)` to
`(m - 1, snakeEnd u v (m - 1))`. -/
def boxProdPathSnake {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V} (p : G.Walk u v)
    (hm : 1 ≤ m) :
    (pathGraph m □ G).Walk (⟨0, hm⟩, u) (⟨m - 1, by omega⟩, snakeEnd u v (m - 1)) :=
  boxProdPathSnakePrefix p (m - 1) (by omega)

/-- Definitional unfolding of `boxProdPathSnake`. -/
theorem boxProdPathSnake_def {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V}
    (p : G.Walk u v) (hm : 1 ≤ m) :
    boxProdPathSnake p hm = boxProdPathSnakePrefix p (m - 1) (by omega) := by
  rfl

/-- `boxProdPathSnake p hm` is a simple path whenever `p.IsPath`. -/
theorem isPath_boxProdPathSnake {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hm : 1 ≤ m) :
    (boxProdPathSnake p hm).IsPath := by
  rw [boxProdPathSnake_def]
  exact isPath_boxProdPathSnakePrefix hp (by omega)

/-- `boxProdPathSnake p hm` is Hamiltonian in `pathGraph m □ G` whenever `p.IsHamiltonian`. -/
theorem isHamiltonian_boxProdPathSnake {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hm : 1 ≤ m) :
    (boxProdPathSnake p hm).IsHamiltonian := by
  refine (isPath_boxProdPathSnake hp.isPath hm).isHamiltonian_of_mem fun z ↦ ?_
  rw [boxProdPathSnake_def, mem_support_boxProdPathSnakePrefix]
  exact ⟨Nat.le_pred_of_lt z.1.isLt, hp.mem_support z.2⟩

/-- Contiguous slice decomposition of `boxProdPathSnake p hm` at any row `i : Fin m`. -/
theorem exists_append_slice_boxProdPathSnake {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : V} (p : G.Walk u v) (hm : 1 ≤ m) (i : Fin m) :
    ∃ (w₁ : (pathGraph m □ G).Walk (⟨0, hm⟩, u) (i, snakeStart u v i.val))
      (w₂ : (pathGraph m □ G).Walk (i, snakeEnd u v i.val)
        (⟨m - 1, by omega⟩, snakeEnd u v (m - 1))),
      boxProdPathSnake p hm =
        w₁.append (((snakeSlice p i.val).boxProdRight (pathGraph m) i).append w₂) := by
  rw [boxProdPathSnake_def]
  exact exists_append_slice_boxProdPathSnakePrefix p (by omega) (Nat.le_pred_of_lt i.isLt)

/-- Every edge of `p` embedded into any row `i : Fin m` appears in `boxProdPathSnake p hm`. -/
theorem mem_edges_boxProdPathSnake {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V}
    (p : G.Walk u v) (hm : 1 ≤ m) (i : Fin m) {e : Sym2 V} (he : e ∈ p.edges) :
    Sym2.map ((pathGraph m).boxProdRight G i) e ∈ (boxProdPathSnake p hm).edges := by
  obtain ⟨w₁, w₂, hw⟩ := exists_append_slice_boxProdPathSnake p hm i
  rw [hw, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
  right; left
  exact mem_edges_walk_boxProdRight i ((mem_edges_snakeSlice p i.val e).mpr he)

/-- Downward snake walk in `pathGraph m □ G` from `(m - 1, u)` down to
`(0, snakeEnd u v (m - 1))`. -/
def boxProdPathSnakeDown {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V} (p : G.Walk u v)
    (hm : 1 ≤ m) :
    (pathGraph m □ G).Walk (⟨m - 1, by omega⟩, u) (⟨0, hm⟩, snakeEnd u v (m - 1)) :=
  ((boxProdPathSnake p hm).map (boxProdPathRevIso m G).toHom).copy
    (by
      change (boxProdPathRevIso m G (⟨0, hm⟩, u)) = _
      rw [boxProdPathRevIso_apply]
      exact Prod.ext (Fin.ext (by simp)) rfl)
    (by
      change (boxProdPathRevIso m G (⟨m - 1, by omega⟩, snakeEnd u v (m - 1))) = _
      rw [boxProdPathRevIso_apply]
      exact Prod.ext (Fin.ext (by simp)) rfl)

/-- Definitional unfolding of `boxProdPathSnakeDown`. -/
theorem boxProdPathSnakeDown_def {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V}
    (p : G.Walk u v) (hm : 1 ≤ m) :
    boxProdPathSnakeDown p hm =
      ((boxProdPathSnake p hm).map (boxProdPathRevIso m G).toHom).copy
        (by
          change (boxProdPathRevIso m G (⟨0, hm⟩, u)) = _
          rw [boxProdPathRevIso_apply]
          exact Prod.ext (Fin.ext (by simp)) rfl)
        (by
          change (boxProdPathRevIso m G (⟨m - 1, by omega⟩, snakeEnd u v (m - 1))) = _
          rw [boxProdPathRevIso_apply]
          exact Prod.ext (Fin.ext (by simp)) rfl) := by
  rfl

/-- `boxProdPathSnakeDown p hm` is a simple path whenever `p.IsPath`. -/
theorem isPath_boxProdPathSnakeDown {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hm : 1 ≤ m) :
    (boxProdPathSnakeDown p hm).IsPath := by
  rw [boxProdPathSnakeDown_def, Walk.isPath_copy]
  exact (isPath_boxProdPathSnake hp hm).map (boxProdPathRevIso m G).injective

/-- `boxProdPathSnakeDown p hm` is Hamiltonian whenever `p.IsHamiltonian`. -/
theorem isHamiltonian_boxProdPathSnakeDown {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hm : 1 ≤ m) :
    (boxProdPathSnakeDown p hm).IsHamiltonian := by
  rw [boxProdPathSnakeDown_def, Walk.isHamiltonian_copy]
  exact (isHamiltonian_boxProdPathSnake hp hm).map (boxProdPathRevIso m G).bijective

/-- Support membership in `boxProdPathSnakeDown p hm`. -/
theorem mem_support_boxProdPathSnakeDown {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : V} (p : G.Walk u v) (hm : 1 ≤ m) (z : Fin m × V) :
    z ∈ (boxProdPathSnakeDown p hm).support ↔ z.2 ∈ p.support := by
  rw [boxProdPathSnakeDown_def, Walk.support_copy, Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [boxProdPathSnake_def, mem_support_boxProdPathSnakePrefix] at hw
    exact hw.2
  · intro hz
    refine ⟨(pathGraphRevIso m z.1, z.2), ?_, ?_⟩
    · rw [boxProdPathSnake_def, mem_support_boxProdPathSnakePrefix]
      exact ⟨Nat.le_pred_of_lt (pathGraphRevIso m z.1).isLt, hz⟩
    · change boxProdPathRevIso m G (pathGraphRevIso m z.1, z.2) = z
      rw [boxProdPathRevIso_apply, Prod.ext_iff]
      refine ⟨Fin.ext ?_, rfl⟩
      simp only [pathGraphRevIso_apply]
      omega

/-- Contiguous slice decomposition of `boxProdPathSnakeDown p hm` at any row `i : Fin m`. -/
theorem exists_append_slice_boxProdPathSnakeDown {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : V} (p : G.Walk u v) (hm : 1 ≤ m) (i : Fin m) :
    ∃ (w₁ : (pathGraph m □ G).Walk (⟨m - 1, by omega⟩, u)
        (i, snakeStart u v (m - 1 - i.val)))
      (w₂ : (pathGraph m □ G).Walk (i, snakeEnd u v (m - 1 - i.val))
        (⟨0, hm⟩, snakeEnd u v (m - 1))),
      boxProdPathSnakeDown p hm =
        w₁.append (((snakeSlice p (m - 1 - i.val)).boxProdRight (pathGraph m) i).append w₂) := by
  let j : Fin m := pathGraphRevIso m i
  have hj_rev : pathGraphRevIso m j = i := (pathGraphRevIso m).left_inv i
  have hj_val : j.val = m - 1 - i.val := pathGraphRevIso_apply m i
  obtain ⟨u₁, u₂, hu⟩ := exists_append_slice_boxProdPathSnake p hm j
  have hs_eq : (boxProdPathRevIso m G).toHom (⟨0, hm⟩, u) = (⟨m - 1, by omega⟩, u) := by
    change boxProdPathRevIso m G (⟨0, hm⟩, u) = _
    rw [boxProdPathRevIso_apply]
    exact Prod.ext (Fin.ext (by simp)) rfl
  have hm_eq : (boxProdPathRevIso m G).toHom (j, snakeStart u v j.val) =
      (i, snakeStart u v (m - 1 - i.val)) := by
    change boxProdPathRevIso m G (j, snakeStart u v j.val) = _
    rw [boxProdPathRevIso_apply, hj_rev, hj_val]
  have hm_end : (boxProdPathRevIso m G).toHom (j, snakeEnd u v j.val) =
      (i, snakeEnd u v (m - 1 - i.val)) := by
    change boxProdPathRevIso m G (j, snakeEnd u v j.val) = _
    rw [boxProdPathRevIso_apply, hj_rev, hj_val]
  have ht_eq : (boxProdPathRevIso m G).toHom (⟨m - 1, by omega⟩, snakeEnd u v (m - 1)) =
      (⟨0, hm⟩, snakeEnd u v (m - 1)) := by
    change boxProdPathRevIso m G (⟨m - 1, by omega⟩, snakeEnd u v (m - 1)) = _
    rw [boxProdPathRevIso_apply]
    exact Prod.ext (Fin.ext (by simp)) rfl
  let w₁ : (pathGraph m □ G).Walk (⟨m - 1, by omega⟩, u) (i, snakeStart u v (m - 1 - i.val)) :=
    (u₁.map (boxProdPathRevIso m G).toHom).copy hs_eq hm_eq
  let w₂ : (pathGraph m □ G).Walk (i, snakeEnd u v (m - 1 - i.val))
      (⟨0, hm⟩, snakeEnd u v (m - 1)) :=
    (u₂.map (boxProdPathRevIso m G).toHom).copy hm_end ht_eq
  refine ⟨w₁, w₂, ?_⟩
  apply Walk.ext_support
  rw [boxProdPathSnakeDown_def, Walk.support_copy, Walk.support_map, hu]
  rw [Walk.support_append, Walk.support_append, Walk.support_append, Walk.support_append]
  dsimp only [w₁, w₂]
  rw [Walk.support_copy, Walk.support_copy, Walk.support_map, Walk.support_map]
  rw [List.map_append, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
    List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.map_append,
    ← List.map_tail, List.map_tail]
  have h1 : ((snakeSlice p j.val).boxProdRight (pathGraph m) j).support =
      (snakeSlice p j.val).support.map (Prod.mk j) := Walk.support_map _ _
  have h2 : ((snakeSlice p (m - 1 - i.val)).boxProdRight (pathGraph m) i).support =
      (snakeSlice p (m - 1 - i.val)).support.map (Prod.mk i) := Walk.support_map _ _
  have hslice_supp :
      (((snakeSlice p j.val).boxProdRight (pathGraph m) j).support.map
          (boxProdPathRevIso m G).toHom) =
        ((snakeSlice p (m - 1 - i.val)).boxProdRight (pathGraph m) i).support := by
    rw [h1, h2, List.map_map]
    have hfun : (boxProdPathRevIso m G).toHom ∘ Prod.mk j = Prod.mk i := by
      funext x
      change boxProdPathRevIso m G (j, x) = (i, x)
      rw [boxProdPathRevIso_apply, hj_rev]
    rw [hfun, hj_val]
  rw [hslice_supp]

/-- First-slice decomposition of `boxProdPathSnakeDown` at row `m - 1`. -/
theorem exists_prefix_boxProdPathSnakeDown_last_row {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hm : 1 ≤ m) :
    ∃ w₂ : (pathGraph m □ G).Walk (⟨m - 1, by omega⟩, v) (⟨0, hm⟩, snakeEnd u v (m - 1)),
      boxProdPathSnakeDown p hm =
        (p.boxProdRight (pathGraph m) ⟨m - 1, by omega⟩).append w₂ := by
  let ilast : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨u₁, u₂, hu⟩ := exists_append_slice_boxProdPathSnakeDown p hm ilast
  have h0 : (m - 1 - ilast.val) % 2 = 0 := by simp [ilast]
  have hs : (ilast, snakeStart u v (m - 1 - ilast.val)) = (ilast, u) := by
    rw [snakeStart_even u v h0]
  have he : (ilast, snakeEnd u v (m - 1 - ilast.val)) = (ilast, v) := by
    rw [snakeEnd_even u v h0]
  have hpath := isPath_boxProdPathSnakeDown hp hm
  rw [hu] at hpath
  have hnil : u₁.Nil := hpath.of_append_left.nil_iff_eq.mpr hs.symm
  refine ⟨u₂.copy he rfl, ?_⟩
  apply Walk.ext_support
  rw [hu, Walk.support_append, Walk.support_append, Walk.nil_iff_support_eq.mp hnil,
    List.singleton_append, Walk.support_append, Walk.support_copy]
  have hs1 : ((snakeSlice p (m - 1 - ilast.val)).boxProdRight (pathGraph m) ilast).support =
      (snakeSlice p (m - 1 - ilast.val)).support.map (Prod.mk ilast) := Walk.support_map _ _
  have hs2 : (p.boxProdRight (pathGraph m) ilast).support = p.support.map (Prod.mk ilast) :=
    Walk.support_map _ _
  rw [hs1, snakeSlice_even p h0, Walk.support_copy, ← hs2,
    List.tail_append_of_ne_nil (Walk.support_ne_nil _)]
  dsimp only [ilast]
  rw [← (p.boxProdRight (pathGraph m) ⟨m - 1, by omega⟩).cons_tail_support, List.tail_cons,
    List.cons_append]

/-- Every edge of `p` embedded into any row `i : Fin m` appears in `boxProdPathSnakeDown p hm`. -/
theorem mem_edges_boxProdPathSnakeDown {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V}
    (p : G.Walk u v) (hm : 1 ≤ m) (i : Fin m) {e : Sym2 V} (he : e ∈ p.edges) :
    Sym2.map ((pathGraph m).boxProdRight G i) e ∈ (boxProdPathSnakeDown p hm).edges := by
  obtain ⟨w₁, w₂, hw⟩ := exists_append_slice_boxProdPathSnakeDown p hm i
  rw [hw, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
  right; left
  exact mem_edges_walk_boxProdRight i ((mem_edges_snakeSlice p (m - 1 - i.val) e).mpr he)

/-! ### 4. Grid-comb Hamiltonian cycle on `pathGraph m □ G` (`m` even) -/

private def boxProdEvenCyclePath {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    (pathGraph m □ G).Walk (⟨0, by omega⟩, u) (⟨0, by omega⟩, p.snd) :=
  let hnil : ¬p.Nil := fun h ↦ hne h.eq
  let spine := (pathGraphHamWalk m (by omega)).boxProdLeft G u
  let topStep : (pathGraph m □ G).Adj (⟨m - 1, by omega⟩, u) (⟨m - 1, by omega⟩, p.snd) :=
    boxProd_adj_right.mpr (p.adj_snd hnil)
  let snake := (boxProdPathSnakeDown p.tail (by omega : 1 ≤ m)).copy rfl
    (by rw [snakeEnd_odd p.snd v (by omega)])
  spine.append (Walk.cons topStep snake)

private lemma isPath_boxProdEvenCyclePath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    (boxProdEvenCyclePath p hne m hm2 hmeven).IsPath := by
  have hnil : ¬p.Nil := fun h ↦ hne h.eq
  refine isPath_append_cons_of_disjoint ?_ ?_ ?_ (boxProd_adj_right.mpr (p.adj_snd hnil))
  · exact isPath_walk_boxProdLeft u (isHamiltonian_pathGraphHamWalk m (by omega)).isPath
  · rw [Walk.isPath_copy]
    exact isPath_boxProdPathSnakeDown hp.tail (by omega)
  · intro z hz₁ hz₂
    rw [mem_support_walk_boxProdLeft] at hz₁
    rw [Walk.support_copy, mem_support_boxProdPathSnakeDown] at hz₂
    have hu_mem : u ∈ p.tail.support := hz₁.1 ▸ hz₂
    have hnodup := hp.support_nodup
    rw [← p.cons_support_tail hnil, List.nodup_cons] at hnodup
    exact hnodup.1 hu_mem

private lemma bot_edge_notMem_boxProdEvenCyclePath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    s((⟨0, by omega⟩, u), (⟨0, by omega⟩, p.snd)) ∉
      (boxProdEvenCyclePath p hne m hm2 hmeven).edges := by
  have hnil : ¬p.Nil := fun h ↦ hne h.eq
  have hadj_ne : u ≠ p.snd := (p.adj_snd hnil).ne
  have hnodup := hp.support_nodup
  rw [← p.cons_support_tail hnil, List.nodup_cons] at hnodup
  dsimp only [boxProdEvenCyclePath]
  rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
  rintro (hsp | htop | hsn)
  · have hcol := (eq_of_mem_edges_walk_boxProdLeft u hsp).2
    exact hadj_ne hcol.symm
  · simp only [Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff] at htop
    rcases htop with ⟨⟨h0, _⟩, _⟩ | ⟨⟨h0, _⟩, _⟩ <;> exact absurd h0 (by omega)
  · have hmem_u : (⟨0, by omega⟩, u) ∈ ((boxProdPathSnakeDown p.tail (by omega : 1 ≤ m)).copy rfl
        (by rw [snakeEnd_odd p.snd v (by omega)])).support :=
      Walk.fst_mem_support_of_mem_edges _ hsn
    rw [Walk.support_copy, mem_support_boxProdPathSnakeDown] at hmem_u
    exact hnodup.1 hmem_u

/-- Closed spine-and-snake Hamiltonian cycle in `pathGraph m □ G` for even `2 ≤ m`, starting at
`(0, u)` and ending at `(0, u)`. -/
def boxProdEvenCycle {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    (pathGraph m □ G).Walk (⟨0, by omega⟩, u) (⟨0, by omega⟩, u) :=
  (boxProdEvenCyclePath p hne m hm2 hmeven).concat
    (boxProd_adj_right.mpr (p.adj_snd (fun h ↦ hne h.eq)).symm)

/-- `boxProdEvenCycle` is a simple cycle. -/
theorem isCycle_boxProdEvenCycle {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    (boxProdEvenCycle p hne m hm2 hmeven).IsCycle := by
  rw [boxProdEvenCycle, ← Walk.isCycle_reverse, Walk.reverse_concat, Walk.cons_isCycle_iff]
  refine ⟨(isPath_boxProdEvenCyclePath hp hne m hm2 hmeven).reverse, ?_⟩
  rw [Walk.edges_reverse, List.mem_reverse]
  simpa only [Sym2.eq_swap] using bot_edge_notMem_boxProdEvenCyclePath hp hne m hm2 hmeven

/-- `boxProdEvenCycle` is a Hamiltonian cycle whenever `p.IsHamiltonian`. -/
theorem isHamiltonianCycle_boxProdEvenCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hne : u ≠ v)
    (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    (boxProdEvenCycle p hne m hm2 hmeven).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨isCycle_boxProdEvenCycle hp.isPath hne m hm2 hmeven, fun z ↦ ?_⟩
  rw [boxProdEvenCycle, Walk.support_concat, List.mem_append]
  left
  dsimp only [boxProdEvenCyclePath]
  rw [mem_support_append_cons_iff]
  by_cases hzu : z.2 = u
  · left
    rw [mem_support_walk_boxProdLeft]
    exact ⟨hzu, (isHamiltonian_pathGraphHamWalk m (by omega)).mem_support z.1⟩
  · right
    have hnil : ¬p.Nil := fun h ↦ hne h.eq
    have hz_tail : z.2 ∈ p.tail.support := by
      have hz_p := hp.mem_support z.2
      rw [← p.cons_support_tail hnil, List.mem_cons] at hz_p
      exact hz_p.resolve_left hzu
    rw [Walk.support_copy, mem_support_boxProdPathSnakeDown]
    exact hz_tail

/-- Row `0` of `boxProdEvenCycle` contains `p.reverse` as an intact contiguous suffix subpath. -/
theorem exists_prefix_boxProdEvenCycle_row_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    ∃ w₁ : (pathGraph m □ G).Walk (⟨0, by omega⟩, u) (⟨0, by omega⟩, v),
      boxProdEvenCycle p hne m hm2 hmeven =
        w₁.append (p.reverse.boxProdRight (pathGraph m) ⟨0, by omega⟩) := by
  have hnil : ¬p.Nil := fun h ↦ hne h.eq
  let hadj : G.Adj u p.snd := p.adj_snd hnil
  have hp_eq : Walk.cons hadj p.tail = p := p.cons_tail_eq hnil
  let i0 : Fin m := ⟨0, by omega⟩
  obtain ⟨u₁, u₂, hu⟩ :=
    exists_append_slice_boxProdPathSnakeDown p.tail (by omega : 1 ≤ m) i0
  have h_odd : (m - 1 - i0.val) % 2 = 1 := by simp [i0]; omega
  have hs0 : (i0, snakeStart p.snd v (m - 1 - i0.val)) = (i0, v) := by
    rw [snakeStart_odd p.snd v h_odd]
  have he0 : (i0, snakeEnd p.snd v (m - 1 - i0.val)) = (i0, p.snd) := by
    rw [snakeEnd_odd p.snd v h_odd]
  have hm0 : (i0, snakeEnd p.snd v (m - 1)) = (i0, p.snd) := by
    rw [snakeEnd_odd p.snd v (by omega)]
  have hnil_u₂ : u₂.Nil := by
    have hpath_sd : (boxProdPathSnakeDown p.tail (by omega : 1 ≤ m)).IsPath :=
      isPath_boxProdPathSnakeDown hp.tail (by omega)
    rw [hu] at hpath_sd
    exact hpath_sd.of_append_right.of_append_right.nil_iff_eq.mpr (he0.trans hm0.symm)
  have hu₂_supp : u₂.support = [(i0, snakeEnd p.snd v (m - 1 - i0.val))] :=
    Walk.nil_iff_support_eq.mp hnil_u₂
  let spine := (pathGraphHamWalk m (by omega)).boxProdLeft G u
  let topStep : (pathGraph m □ G).Adj (⟨m - 1, by omega⟩, u) (⟨m - 1, by omega⟩, p.snd) :=
    boxProd_adj_right.mpr hadj
  refine ⟨spine.append (Walk.cons topStep (u₁.copy rfl hs0)), ?_⟩
  apply Walk.ext_support
  have htail_one : ([(i0, snakeEnd p.snd v (m - 1 - i0.val))]).tail = [] := rfl
  rw [boxProdEvenCycle, boxProdEvenCyclePath, Walk.support_concat, Walk.support_append,
    Walk.support_cons, List.tail_cons, Walk.support_copy, hu, Walk.support_append,
    Walk.support_append, hu₂_supp, htail_one, List.append_nil]
  rw [Walk.support_append, Walk.support_append, Walk.support_cons, List.tail_cons,
    Walk.support_copy]
  have hmid :
      ((snakeSlice p.tail (m - 1 - i0.val)).boxProdRight (pathGraph m) i0).support =
        p.tail.reverse.support.map (Prod.mk i0) := by
    have hs1 : ((snakeSlice p.tail (m - 1 - i0.val)).boxProdRight (pathGraph m) i0).support =
        (snakeSlice p.tail (m - 1 - i0.val)).support.map (Prod.mk i0) := Walk.support_map _ _
    rw [hs1, snakeSlice_odd p.tail h_odd, Walk.support_copy]
  have hrev_supp : (p.reverse.boxProdRight (pathGraph m) i0).support =
      p.tail.reverse.support.map (Prod.mk i0) ++ [(i0, u)] := by
    have hs1 : (p.reverse.boxProdRight (pathGraph m) i0).support =
        p.reverse.support.map (Prod.mk i0) := Walk.support_map _ _
    have hprev : p.reverse = p.tail.reverse.concat hadj.symm := by
      conv_lhs => rw [← hp_eq]
      rw [Walk.reverse_cons, ← Walk.concat_eq_append]
    rw [hs1, hprev, Walk.support_concat, List.map_append, List.map_singleton]
  have hmid_ne : (p.tail.reverse.support.map (Prod.mk i0)) ≠ [] := by
    simp [Walk.support_ne_nil]
  rw [hmid, hrev_supp, List.tail_append_of_ne_nil hmid_ne]
  dsimp only [spine, i0]
  simp only [List.append_assoc]

/-- Row `m - 1` of `boxProdEvenCycle` contains `p` as an intact contiguous subpath. -/
theorem exists_subpath_boxProdEvenCycle_row_last {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0) :
    ∃ (w₁ : (pathGraph m □ G).Walk (⟨0, by omega⟩, u) (⟨m - 1, by omega⟩, u))
      (w₂ : (pathGraph m □ G).Walk (⟨m - 1, by omega⟩, v) (⟨0, by omega⟩, u)),
      boxProdEvenCycle p hne m hm2 hmeven =
        w₁.append ((p.boxProdRight (pathGraph m) ⟨m - 1, by omega⟩).append w₂) := by
  have hnil : ¬p.Nil := fun h ↦ hne h.eq
  let hadj : G.Adj u p.snd := p.adj_snd hnil
  have hp_eq : Walk.cons hadj p.tail = p := p.cons_tail_eq hnil
  let ilast : Fin m := ⟨m - 1, by omega⟩
  let i0 : Fin m := ⟨0, by omega⟩
  obtain ⟨u₁, u₂, hu⟩ := exists_append_slice_boxProdPathSnakeDown p.tail (by omega : 1 ≤ m) ilast
  have h0_even : (m - 1 - ilast.val) % 2 = 0 := by simp [ilast]
  have hs_last : (ilast, snakeStart p.snd v (m - 1 - ilast.val)) = (ilast, p.snd) := by
    rw [snakeStart_even p.snd v h0_even]
  have he_last : (ilast, snakeEnd p.snd v (m - 1 - ilast.val)) = (ilast, v) := by
    rw [snakeEnd_even p.snd v h0_even]
  have hm0 : (i0, snakeEnd p.snd v (m - 1)) = (i0, p.snd) := by
    rw [snakeEnd_odd p.snd v (by omega)]
  have hnil_u₁ : u₁.Nil := by
    have hpath_sd : (boxProdPathSnakeDown p.tail (by omega : 1 ≤ m)).IsPath :=
      isPath_boxProdPathSnakeDown hp.tail (by omega)
    rw [hu] at hpath_sd
    exact hpath_sd.of_append_left.nil_iff_eq.mpr hs_last.symm
  have hu₁_supp : u₁.support = [(ilast, p.snd)] := Walk.nil_iff_support_eq.mp hnil_u₁
  let spine := (pathGraphHamWalk m (by omega)).boxProdLeft G u
  let topStep : (pathGraph m □ G).Adj (ilast, u) (ilast, p.snd) := boxProd_adj_right.mpr hadj
  let botStep : (pathGraph m □ G).Adj (i0, p.snd) (i0, u) := boxProd_adj_right.mpr hadj.symm
  refine ⟨spine, (u₂.copy he_last hm0).concat botStep, ?_⟩
  apply Walk.ext_support
  rw [boxProdEvenCycle, boxProdEvenCyclePath, Walk.support_concat, Walk.support_append,
    Walk.support_cons, List.tail_cons, Walk.support_copy, hu, Walk.support_append,
    Walk.support_append, hu₁_supp, List.singleton_append]
  rw [Walk.support_append, Walk.support_append, Walk.support_concat, Walk.support_copy]
  have hmid :
      ((snakeSlice p.tail (m - 1 - ilast.val)).boxProdRight (pathGraph m) ilast).support =
        p.tail.support.map (Prod.mk ilast) := by
    have hs1 : ((snakeSlice p.tail (m - 1 - ilast.val)).boxProdRight (pathGraph m) ilast).support =
        (snakeSlice p.tail (m - 1 - ilast.val)).support.map (Prod.mk ilast) :=
      Walk.support_map _ _
    rw [hs1, snakeSlice_even p.tail h0_even, Walk.support_copy]
  have hp_supp : (p.boxProdRight (pathGraph m) ilast).support =
      (ilast, u) :: p.tail.support.map (Prod.mk ilast) := by
    have hs1 : (p.boxProdRight (pathGraph m) ilast).support =
        p.support.map (Prod.mk ilast) := Walk.support_map _ _
    rw [hs1]
    conv_lhs => rw [← hp_eq]
    rw [Walk.support_cons, List.map_cons]
  have hu₂_tail : (u₂.support ++ [(i0, u)]).tail = u₂.support.tail ++ [(i0, u)] :=
    List.tail_append_of_ne_nil (Walk.support_ne_nil _)
  have hmid_ne : (p.tail.support.map (Prod.mk ilast)) ≠ [] := by
    simp [Walk.support_ne_nil]
  have hmid_tail : ((ilast, p.snd) :: ((p.tail.support.map (Prod.mk ilast)).tail ++
      u₂.support.tail)) =
      p.tail.support.map (Prod.mk ilast) ++ u₂.support.tail := by
    have hhd : (p.tail.support.map (Prod.mk ilast)) =
        (ilast, p.snd) :: (p.tail.support.map (Prod.mk ilast)).tail := by
      have hcons : p.tail.support = p.snd :: p.tail.support.tail :=
        (p.tail.cons_tail_support).symm
      rw [hcons, List.map_cons, List.tail_cons]
    conv_rhs => rw [hhd, List.cons_append]
  rw [hmid, hp_supp, List.cons_append, List.tail_cons, hu₂_tail,
    List.tail_append_of_ne_nil hmid_ne, hmid_tail]
  dsimp only [spine, i0]
  simp only [List.append_assoc]

/-- Every edge of `p` embedded into row `0` belongs to `boxProdEvenCycle`. -/
theorem mem_edges_boxProdEvenCycle_row_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0)
    {e : Sym2 V} (he : e ∈ p.edges) :
    Sym2.map ((pathGraph m).boxProdRight G ⟨0, by omega⟩) e ∈
      (boxProdEvenCycle p hne m hm2 hmeven).edges := by
  obtain ⟨w₁, hw⟩ := exists_prefix_boxProdEvenCycle_row_zero hp hne m hm2 hmeven
  rw [hw, Walk.edges_append, List.mem_append]
  right
  exact mem_edges_walk_boxProdRight (⟨0, by omega⟩ : Fin m)
    (by rw [Walk.edges_reverse, List.mem_reverse]; exact he)

/-- Every edge of `p` embedded into row `m - 1` belongs to `boxProdEvenCycle`. -/
theorem mem_edges_boxProdEvenCycle_row_last {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0)
    {e : Sym2 V} (he : e ∈ p.edges) :
    Sym2.map ((pathGraph m).boxProdRight G ⟨m - 1, by omega⟩) e ∈
      (boxProdEvenCycle p hne m hm2 hmeven).edges := by
  obtain ⟨w₁, w₂, hw⟩ := exists_subpath_boxProdEvenCycle_row_last hp hne m hm2 hmeven
  rw [hw, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
  right; left
  exact mem_edges_walk_boxProdRight (⟨m - 1, by omega⟩ : Fin m) he

/-- Every edge of `p.tail` embedded into any row `i : Fin m` belongs to `boxProdEvenCycle`. -/
theorem mem_edges_boxProdEvenCycle_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) (m : ℕ) (hm2 : 2 ≤ m) (hmeven : m % 2 = 0)
    (i : Fin m) {e : Sym2 V} (he : e ∈ p.tail.edges) :
    Sym2.map ((pathGraph m).boxProdRight G i) e ∈
      (boxProdEvenCycle p hne m hm2 hmeven).edges := by
  rw [boxProdEvenCycle, Walk.edges_concat, List.concat_eq_append, List.mem_append]
  left
  dsimp only [boxProdEvenCyclePath]
  refine mem_edges_append_cons_right _ ?_
  rw [Walk.edges_copy]
  exact mem_edges_boxProdPathSnakeDown p.tail (by omega) i he

/-! ### 5. Disjoint cycle splicing and subpath replacement -/

private def cycleOpenAtEdge {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a : V}
    (c : H.Walk a a) (hc : c.IsCycle) {x y : V} (he : s(x, y) ∈ c.edges) :
    H.Walk x y :=
  let hx : x ∈ c.support := c.fst_mem_support_of_mem_edges he
  let c' := c.rotate x hx
  let hc' : c'.IsCycle := hc.rotate hx
  let he' : s(x, y) ∈ c'.edges := (c.rotate_edges x hx).mem_iff.mpr he
  if h : y = c'.snd then
    c'.tail.reverse.copy rfl h.symm
  else
    c'.dropLast.copy rfl
      ((hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he').resolve_left h).symm

private lemma isPath_cycleOpenAtEdge {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a : V}
    (c : H.Walk a a) (hc : c.IsCycle) {x y : V} (he : s(x, y) ∈ c.edges) :
    (cycleOpenAtEdge c hc he).IsPath := by
  dsimp only [cycleOpenAtEdge]
  split_ifs with h
  · rw [Walk.isPath_copy]
    exact (hc.rotate _).isPath_tail.reverse
  · rw [Walk.isPath_copy]
    exact (hc.rotate _).isPath_dropLast

private lemma mem_support_cycleOpenAtEdge_iff {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a : V} (c : H.Walk a a) (hc : c.IsCycle) {x y z : V} (he : s(x, y) ∈ c.edges) :
    z ∈ (cycleOpenAtEdge c hc he).support ↔ z ∈ c.support := by
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges he
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  dsimp only [cycleOpenAtEdge]
  split_ifs with h
  · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
      Walk.support_tail_of_not_nil _ hc'.not_nil, ← c.mem_support_rotate_iff x hx]
    constructor
    · exact List.mem_of_mem_tail
    · intro hz
      have hc'_supp := c'.cons_tail_support
      rw [← hc'_supp, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact c'.end_mem_tail_support hc'.not_nil
      · exact hz
  · rw [Walk.support_copy, Walk.support_dropLast hc'.not_nil, ← c.mem_support_rotate_iff x hx]
    have hcat := c'.support_dropLast_concat hc'.not_nil
    rw [Walk.support_dropLast hc'.not_nil] at hcat
    constructor
    · intro hz
      rw [← hcat, List.mem_append]
      exact Or.inl hz
    · intro hz
      rw [← hcat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hz
      · have hne : z ∈ c'.support.dropLast := by
          rw [← Walk.support_dropLast hc'.not_nil]
          exact c'.dropLast.start_mem_support
        exact hne

private lemma mem_edges_cycleOpenAtEdge_of_ne {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a : V} (c : H.Walk a a) (hc : c.IsCycle) {x y : V} (he : s(x, y) ∈ c.edges)
    {e : Sym2 V} (hec : e ∈ c.edges) (hne : e ≠ s(x, y)) :
    e ∈ (cycleOpenAtEdge c hc he).edges := by
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges he
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hec' : e ∈ c'.edges := (c.rotate_edges x hx).mem_iff.mpr hec
  dsimp only [cycleOpenAtEdge]
  split_ifs with h
  · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
    have hcons : c'.edges = s(x, c'.snd) :: c'.tail.edges := by
      conv_lhs => rw [← c'.cons_tail_eq hc'.not_nil]
      rfl
    rw [hcons, List.mem_cons] at hec'
    exact hec'.resolve_left (by rw [← h]; exact hne)
  · rw [Walk.edges_copy]
    have he' : s(x, y) ∈ c'.edges := (c.rotate_edges x hx).mem_iff.mpr he
    have hpen : y = c'.penultimate :=
      (hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he').resolve_left h
    have hcat : c'.edges = c'.dropLast.edges ++ [s(c'.penultimate, x)] := by
      conv_lhs => rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil)]
      rw [Walk.edges_concat, List.concat_eq_append]
    rw [hcat, List.mem_append, List.mem_singleton] at hec'
    exact hec'.resolve_right (by rw [← hpen, Sym2.eq_swap]; exact hne)

/-- Splice two vertex-disjoint cycles `c₁` and `c₂` along matching edges `s(x₁, y₁) ∈ c₁.edges`
and `s(x₂, y₂) ∈ c₂.edges` using bridging edges `hx : H.Adj x₁ x₂` and `hy : H.Adj y₁ y₂`. -/
def spliceDisjointCycles {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a₁ a₂ : V}
    (c₁ : H.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : H.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    {x₁ y₁ x₂ y₂ : V} (he₁ : s(x₁, y₁) ∈ c₁.edges) (he₂ : s(x₂, y₂) ∈ c₂.edges)
    (hx : H.Adj x₁ x₂) (hy : H.Adj y₁ y₂) : H.Walk x₁ x₁ :=
  Walk.cons hx ((cycleOpenAtEdge c₂ hc₂ he₂).append
    (Walk.cons hy.symm (cycleOpenAtEdge c₁ hc₁ he₁).reverse))

/-- `spliceDisjointCycles` produces a simple cycle whenever `c₁` and `c₂` are vertex-disjoint. -/
theorem isCycle_spliceDisjointCycles {V : Type*} [DecidableEq V] {H : SimpleGraph V} {a₁ a₂ : V}
    (c₁ : H.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : H.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : c₁.support.Disjoint c₂.support)
    {x₁ y₁ x₂ y₂ : V} (he₁ : s(x₁, y₁) ∈ c₁.edges) (he₂ : s(x₂, y₂) ∈ c₂.edges)
    (hx : H.Adj x₁ x₂) (hy : H.Adj y₁ y₂) :
    (spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ hx hy).IsCycle := by
  rw [spliceDisjointCycles, Walk.cons_isCycle_iff]
  refine ⟨isPath_append_cons_of_disjoint (isPath_cycleOpenAtEdge c₂ hc₂ he₂)
    (isPath_cycleOpenAtEdge c₁ hc₁ he₁).reverse ?_ hy.symm, ?_⟩
  · intro z hz₂ hz₁
    rw [mem_support_cycleOpenAtEdge_iff] at hz₂
    rw [Walk.support_reverse, List.mem_reverse, mem_support_cycleOpenAtEdge_iff] at hz₁
    exact hdisj hz₁ hz₂
  · rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append,
      List.mem_cons, List.mem_reverse]
    rintro (h | h | h)
    · have hx₁ : x₁ ∈ (cycleOpenAtEdge c₂ hc₂ he₂).support :=
        Walk.fst_mem_support_of_mem_edges _ h
      rw [mem_support_cycleOpenAtEdge_iff] at hx₁
      exact hdisj (c₁.fst_mem_support_of_mem_edges he₁) hx₁
    · rcases Sym2.eq_iff.mp h with ⟨h12, _⟩ | ⟨h12, _⟩
      · have hx₁ := c₁.fst_mem_support_of_mem_edges he₁
        have hy₂ := c₂.snd_mem_support_of_mem_edges he₂
        exact hdisj hx₁ (h12 ▸ hy₂)
      · exact (c₁.adj_of_mem_edges he₁).ne h12
    · have hx₂ : x₂ ∈ (cycleOpenAtEdge c₁ hc₁ he₁).support :=
        Walk.snd_mem_support_of_mem_edges _ h
      rw [mem_support_cycleOpenAtEdge_iff] at hx₂
      exact hdisj hx₂ (c₂.fst_mem_support_of_mem_edges he₂)

/-- Support membership in `spliceDisjointCycles`. -/
theorem mem_support_spliceDisjointCycles_iff {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : H.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : H.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    {x₁ y₁ x₂ y₂ : V} (he₁ : s(x₁, y₁) ∈ c₁.edges) (he₂ : s(x₂, y₂) ∈ c₂.edges)
    (hx : H.Adj x₁ x₂) (hy : H.Adj y₁ y₂) (z : V) :
    z ∈ (spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ hx hy).support ↔
      z ∈ c₁.support ∨ z ∈ c₂.support := by
  rw [spliceDisjointCycles, Walk.support_cons, List.mem_cons, mem_support_append_cons_iff,
    Walk.support_reverse, List.mem_reverse, mem_support_cycleOpenAtEdge_iff,
    mem_support_cycleOpenAtEdge_iff]
  constructor
  · rintro (rfl | h2 | h1)
    · exact Or.inl (c₁.fst_mem_support_of_mem_edges he₁)
    · exact Or.inr h2
    · exact Or.inl h1
  · rintro (h1 | h2)
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)

/-- `spliceDisjointCycles` yields a Hamiltonian cycle when the two cycles partition `V`. -/
theorem isHamiltonianCycle_spliceDisjointCycles {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : H.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : H.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : c₁.support.Disjoint c₂.support)
    (hcover : ∀ z : V, z ∈ c₁.support ∨ z ∈ c₂.support)
    {x₁ y₁ x₂ y₂ : V} (he₁ : s(x₁, y₁) ∈ c₁.edges) (he₂ : s(x₂, y₂) ∈ c₂.edges)
    (hx : H.Adj x₁ x₂) (hy : H.Adj y₁ y₂) :
    (spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ hx hy).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨isCycle_spliceDisjointCycles c₁ hc₁ c₂ hc₂ hdisj he₁ he₂ hx hy, fun z ↦ ?_⟩
  rw [mem_support_spliceDisjointCycles_iff]
  exact hcover z

/-- Edges of `c₁` other than `s(x₁, y₁)` remain in `spliceDisjointCycles`. -/
theorem mem_edges_spliceDisjointCycles_left {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : H.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : H.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    {x₁ y₁ x₂ y₂ : V} (he₁ : s(x₁, y₁) ∈ c₁.edges) (he₂ : s(x₂, y₂) ∈ c₂.edges)
    (hx : H.Adj x₁ x₂) (hy : H.Adj y₁ y₂) {e : Sym2 V} (he : e ∈ c₁.edges)
    (hne : e ≠ s(x₁, y₁)) :
    e ∈ (spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ hx hy).edges := by
  rw [spliceDisjointCycles, Walk.edges_cons, List.mem_cons]
  right
  refine mem_edges_append_cons_right hy.symm ?_
  rw [Walk.edges_reverse, List.mem_reverse]
  exact mem_edges_cycleOpenAtEdge_of_ne c₁ hc₁ he₁ he hne

/-- Edges of `c₂` other than `s(x₂, y₂)` remain in `spliceDisjointCycles`. -/
theorem mem_edges_spliceDisjointCycles_right {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : H.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : H.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    {x₁ y₁ x₂ y₂ : V} (he₁ : s(x₁, y₁) ∈ c₁.edges) (he₂ : s(x₂, y₂) ∈ c₂.edges)
    (hx : H.Adj x₁ x₂) (hy : H.Adj y₁ y₂) {e : Sym2 V} (he : e ∈ c₂.edges)
    (hne : e ≠ s(x₂, y₂)) :
    e ∈ (spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ hx hy).edges := by
  rw [spliceDisjointCycles, Walk.edges_cons, List.mem_cons]
  right
  exact mem_edges_append_cons_left hy.symm (mem_edges_cycleOpenAtEdge_of_ne c₂ hc₂ he₂ he hne)

/-- Replace a subpath `q : H.Walk x y` inside a cycle `w₁.append (q.append w₂)` with a new path
`q' : H.Walk x y`. -/
def replaceSubpathInCycle {V : Type*} {H : SimpleGraph V} {a x y : V}
    (w₁ : H.Walk a x) (w₂ : H.Walk y a) (q' : H.Walk x y) : H.Walk x x :=
  q'.append (w₂.append w₁)

private lemma isPath_append_of_isCycle_append_append {V : Type*} {H : SimpleGraph V} {a x y : V}
    {w₁ : H.Walk a x} {q : H.Walk x y} {w₂ : H.Walk y a}
    (hc : (w₁.append (q.append w₂)).IsCycle) (hq_nil : ¬q.Nil) :
    (w₂.append w₁).IsPath := by
  have hnd := hc.support_nodup
  rw [Walk.tail_support_append, Walk.tail_support_append] at hnd
  have hyq : y ∈ q.support.tail := Walk.end_mem_tail_support hq_nil
  rw [Walk.isPath_def, Walk.support_append, ← Walk.cons_tail_support w₂]
  simp only [List.nodup_append', List.nodup_cons] at hnd ⊢
  refine ⟨⟨fun hyw₂ ↦ hnd.2.1.2.2 hyq hyw₂, hnd.2.1.2.1⟩, hnd.1, ?_⟩
  intro z hz₂ hz₁
  rw [List.mem_cons] at hz₂
  rcases hz₂ with rfl | hz₂'
  · exact hnd.2.2 hz₁ (List.mem_append_left _ hyq)
  · exact hnd.2.2 hz₁ (List.mem_append_right _ hz₂')

/-- An internal vertex of the replaced subpath `q` cannot appear in `w₂.append w₁`. -/
theorem mem_endpoints_of_isCycle_append_append {V : Type*} {H : SimpleGraph V} {a x y : V}
    {w₁ : H.Walk a x} {q : H.Walk x y} {w₂ : H.Walk y a}
    (hc : (w₁.append (q.append w₂)).IsCycle)
    {z : V} (hzq : z ∈ q.support) (hzr : z ∈ (w₂.append w₁).support) :
    z = x ∨ z = y := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hzx, hzy⟩
  have hnd := hc.support_nodup
  rw [Walk.tail_support_append, Walk.tail_support_append] at hnd
  simp only [List.nodup_append'] at hnd
  have hzq' : z ∈ q.support.tail := by
    have hs : q.support = x :: q.support.tail := q.cons_tail_support.symm
    rw [hs, List.mem_cons] at hzq
    exact hzq.resolve_left hzx
  rw [Walk.mem_support_append_iff] at hzr
  rcases hzr with hzw₂ | hzw₁
  · have hs : w₂.support = y :: w₂.support.tail := w₂.cons_tail_support.symm
    rw [hs, List.mem_cons] at hzw₂
    exact hnd.2.1.2.2 hzq' (hzw₂.resolve_left hzy)
  · by_cases hza : z = a
    · subst hza
      have hzw₂ : z ∈ w₂.support := w₂.end_mem_support
      have hs : w₂.support = y :: w₂.support.tail := w₂.cons_tail_support.symm
      rw [hs, List.mem_cons] at hzw₂
      exact hnd.2.1.2.2 hzq' (hzw₂.resolve_left hzy)
    · have hs : w₁.support = a :: w₁.support.tail := w₁.cons_tail_support.symm
      rw [hs, List.mem_cons] at hzw₁
      exact hnd.2.2 (hzw₁.resolve_left hza) (List.mem_append_left _ hzq')

private lemma start_notMem_tail_support_of_isPath {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have hnd := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hnd
  exact hnd.1

/-- `replaceSubpathInCycle` produces a simple cycle when `q'` is a path meeting `w₂.append w₁`
only at `{x, y}` and total cycle length is at least `3`. -/
theorem isCycle_replaceSubpathInCycle {V : Type*} {H : SimpleGraph V} {a x y : V}
    {w₁ : H.Walk a x} {q : H.Walk x y} {w₂ : H.Walk y a} {q' : H.Walk x y}
    (hc : (w₁.append (q.append w₂)).IsCycle) (hq_nil : ¬q.Nil) (hq' : q'.IsPath)
    (hdisj : ∀ z ∈ q'.support, z ∈ (w₂.append w₁).support → z = x ∨ z = y)
    (hlen : 1 < q'.length ∨ 1 < (w₂.append w₁).length) :
    (replaceSubpathInCycle w₁ w₂ q').IsCycle := by
  have hr : (w₂.append w₁).IsPath := isPath_append_of_isCycle_append_append hc hq_nil
  refine hq'.isCycle_append hr (fun z hzq' hzr ↦ ?_) hlen
  have hmem := hdisj z (List.mem_of_mem_tail hzq') (List.mem_of_mem_tail hzr)
  rcases hmem with rfl | rfl
  · exact start_notMem_tail_support_of_isPath hq' hzq'
  · exact start_notMem_tail_support_of_isPath hr hzr

/-- Support preservation under `replaceSubpathInCycle`. -/
theorem mem_support_replaceSubpathInCycle {V : Type*} {H : SimpleGraph V} {a x y : V}
    {w₁ : H.Walk a x} {q : H.Walk x y} {w₂ : H.Walk y a} {q' : H.Walk x y}
    (hsub : ∀ z ∈ q.support, z ∈ q'.support) (z : V)
    (hz : z ∈ (w₁.append (q.append w₂)).support) :
    z ∈ (replaceSubpathInCycle w₁ w₂ q').support := by
  rw [replaceSubpathInCycle, Walk.mem_support_append_iff]
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hz
  rcases hz with h1 | hq | h2
  · exact Or.inr (Walk.mem_support_append_iff _ _ |>.mpr (Or.inr h1))
  · exact Or.inl (hsub z hq)
  · exact Or.inr (Walk.mem_support_append_iff _ _ |>.mpr (Or.inl h2))

/-- Edges of `w₁` and `w₂` are preserved in `replaceSubpathInCycle`. -/
theorem mem_edges_replaceSubpathInCycle_left {V : Type*} {H : SimpleGraph V} {a x y : V}
    (w₁ : H.Walk a x) (w₂ : H.Walk y a) (q' : H.Walk x y) {e : Sym2 V} (he : e ∈ w₁.edges) :
    e ∈ (replaceSubpathInCycle w₁ w₂ q').edges := by
  rw [replaceSubpathInCycle, Walk.edges_append, Walk.edges_append]
  exact List.mem_append_right _ (List.mem_append_right _ he)

/-- Edges of `w₂` are preserved in `replaceSubpathInCycle`. -/
theorem mem_edges_replaceSubpathInCycle_right {V : Type*} {H : SimpleGraph V} {a x y : V}
    (w₁ : H.Walk a x) (w₂ : H.Walk y a) (q' : H.Walk x y) {e : Sym2 V} (he : e ∈ w₂.edges) :
    e ∈ (replaceSubpathInCycle w₁ w₂ q').edges := by
  rw [replaceSubpathInCycle, Walk.edges_append, Walk.edges_append]
  exact List.mem_append_right _ (List.mem_append_left _ he)

/-- Edges of `q'` belong to `replaceSubpathInCycle`. -/
theorem mem_edges_replaceSubpathInCycle_mid {V : Type*} {H : SimpleGraph V} {a x y : V}
    (w₁ : H.Walk a x) (w₂ : H.Walk y a) (q' : H.Walk x y) {e : Sym2 V} (he : e ∈ q'.edges) :
    e ∈ (replaceSubpathInCycle w₁ w₂ q').edges := by
  rw [replaceSubpathInCycle, Walk.edges_append]
  exact List.mem_append_left _ he

/-! ### 6. Folding `pathGraph (b + 1) □ G` along an even-order path -/

private def uTurn {V : Type*} {G : SimpleGraph V} (b : ℕ) {u v : V} (hadj : G.Adj u v) :
    (pathGraph (b + 1) □ G).Walk (⟨0, Nat.succ_pos b⟩, u) (⟨0, Nat.succ_pos b⟩, v) :=
  ((pathGraphHamWalk (b + 1) (Nat.succ_pos b)).boxProdLeft G u).append
    (Walk.cons (boxProd_adj_right.mpr hadj)
      ((pathGraphDownWalk (b + 1) (Nat.succ_pos b)).boxProdLeft G v))

private lemma mem_support_uTurn {V : Type*} {G : SimpleGraph V} (b : ℕ) {u v : V}
    (hadj : G.Adj u v) (z : Fin (b + 1) × V) :
    z ∈ (uTurn b hadj).support ↔ z.2 = u ∨ z.2 = v := by
  rw [uTurn, mem_support_append_cons_iff, mem_support_walk_boxProdLeft,
    mem_support_walk_boxProdLeft]
  have hz1 : z.1 ∈ (pathGraphHamWalk (b + 1) (Nat.succ_pos b)).support :=
    (isHamiltonian_pathGraphHamWalk (b + 1) (Nat.succ_pos b)).mem_support z.1
  have hz2 : z.1 ∈ (pathGraphDownWalk (b + 1) (Nat.succ_pos b)).support :=
    (isHamiltonian_pathGraphDownWalk (b + 1) (Nat.succ_pos b)).mem_support z.1
  exact ⟨fun h ↦ h.elim (fun a ↦ Or.inl a.1) (fun a ↦ Or.inr a.1),
    fun h ↦ h.elim (fun a ↦ Or.inl ⟨a, hz1⟩) (fun a ↦ Or.inr ⟨a, hz2⟩)⟩

private lemma isPath_uTurn {V : Type*} {G : SimpleGraph V} (b : ℕ) {u v : V}
    (hadj : G.Adj u v) : (uTurn b hadj).IsPath := by
  refine isPath_append_cons_of_disjoint
    (isPath_walk_boxProdLeft u (isHamiltonian_pathGraphHamWalk (b + 1) (Nat.succ_pos b)).isPath)
    (isPath_walk_boxProdLeft v (isHamiltonian_pathGraphDownWalk (b + 1) (Nat.succ_pos b)).isPath)
    ?_ (boxProd_adj_right.mpr hadj)
  intro z hz₁ hz₂
  rw [mem_support_walk_boxProdLeft] at hz₁ hz₂
  exact hadj.ne (hz₁.1.symm.trans hz₂.1)

/-- Fold a walk `p : G.Walk u v` of odd length (even vertex count) into `pathGraph (b + 1) □ G`,
beginning at `(0, u)` and returning to `(0, v)`. -/
def boxProdPathFold {V : Type*} {G : SimpleGraph V} (b : ℕ) :
    ∀ {u v : V}, G.Walk u v →
      (pathGraph (b + 1) □ G).Walk (⟨0, Nat.succ_pos b⟩, u) (⟨0, Nat.succ_pos b⟩, v)
  | _, _, .nil => .nil
  | _, _, .cons h .nil => uTurn b h
  | _, _, .cons h₁ (.cons h₂ q) =>
    (uTurn b h₁).append (Walk.cons (boxProd_adj_right.mpr h₂) (boxProdPathFold b q))

/-- Support characterization for `boxProdPathFold b p` when `p` has odd length. -/
theorem mem_support_boxProdPathFold {V : Type*} {G : SimpleGraph V} (b : ℕ) :
    ∀ {u v : V} (p : G.Walk u v), p.length % 2 = 1 →
      ∀ z : Fin (b + 1) × V, z ∈ (boxProdPathFold b p).support ↔ z.2 ∈ p.support
  | _, _, .nil, hlen, _ => by simp at hlen
  | _, _, .cons h .nil, _, z => by
    change z ∈ (uTurn b h).support ↔ z.2 ∈ _
    rw [mem_support_uTurn b h, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.mem_singleton]
  | u, v, .cons h₁ (.cons h₂ q), hlen, z => by
    have hq_len : q.length % 2 = 1 := by
      simp only [Walk.length_cons] at hlen
      omega
    change z ∈ ((uTurn b h₁).append
        (Walk.cons (boxProd_adj_right.mpr h₂) (boxProdPathFold b q))).support ↔ _
    rw [mem_support_append_cons_iff, mem_support_uTurn b h₁,
      mem_support_boxProdPathFold b q hq_len z, Walk.support_cons, Walk.support_cons,
      List.mem_cons, List.mem_cons, or_assoc]

/-- `boxProdPathFold b p` is a simple path whenever `p.IsPath` and `p.length % 2 = 1`. -/
theorem isPath_boxProdPathFold {V : Type*} {G : SimpleGraph V} (b : ℕ) :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → p.length % 2 = 1 → (boxProdPathFold b p).IsPath
  | _, _, .nil, _, hlen => by simp at hlen
  | _, _, .cons h .nil, _, _ => isPath_uTurn b h
  | u, v, .cons h₁ (.cons h₂ q), hp, hlen => by
    have hq_len : q.length % 2 = 1 := by
      simp only [Walk.length_cons] at hlen
      omega
    have hq_path : q.IsPath := hp.of_cons.of_cons
    refine isPath_append_cons_of_disjoint (isPath_uTurn b h₁)
      (isPath_boxProdPathFold b hq_path hq_len) ?_ (boxProd_adj_right.mpr h₂)
    intro z hz₁ hz₂
    rw [mem_support_uTurn b h₁] at hz₁
    rw [mem_support_boxProdPathFold b q hq_len z] at hz₂
    have hnd := hp.support_nodup
    rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
    rcases hz₁ with hzu | hzu₁
    · exact hnd.1 (List.mem_cons_of_mem _ (hzu ▸ hz₂))
    · exact hnd.2.1 (hzu₁ ▸ hz₂)

/-- Lower bound on the length of `boxProdPathFold b p` when `1 ≤ b` and `p.length % 2 = 1`. -/
theorem length_boxProdPathFold_ge {V : Type*} {G : SimpleGraph V} {b : ℕ} (hb : 1 ≤ b) :
    ∀ {u v : V} (p : G.Walk u v), p.length % 2 = 1 → 3 ≤ (boxProdPathFold b p).length
  | _, _, .nil, hlen => by simp at hlen
  | _, _, .cons h .nil, _ => by
    change 3 ≤ (uTurn b h).length
    rw [uTurn, Walk.length_append, Walk.length_cons, length_walk_boxProdLeft,
      length_walk_boxProdLeft]
    have h1 : (pathGraphHamWalk (b + 1) (Nat.succ_pos b)).length = b := by
      rw [(isHamiltonian_pathGraphHamWalk (b + 1) (Nat.succ_pos b)).length_eq, Fintype.card_fin]
      omega
    have h2 : (pathGraphDownWalk (b + 1) (Nat.succ_pos b)).length = b := by
      rw [(isHamiltonian_pathGraphDownWalk (b + 1) (Nat.succ_pos b)).length_eq, Fintype.card_fin]
      omega
    omega
  | _, _, .cons h₁ (.cons h₂ q), hlen => by
    have hq_len : q.length % 2 = 1 := by
      simp only [Walk.length_cons] at hlen
      omega
    have ih := length_boxProdPathFold_ge hb q hq_len
    change 3 ≤ ((uTurn b h₁).append
      (Walk.cons (boxProd_adj_right.mpr h₂) (boxProdPathFold b q))).length
    rw [Walk.length_append, Walk.length_cons]
    omega

/-- `boxProdPathFold b p` is Hamiltonian in `pathGraph (b + 1) □ G` when `p.IsHamiltonian` and
`Fintype.card V` is even. -/
theorem isHamiltonian_boxProdPathFold {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (b : ℕ) {u v : V} {p : G.Walk u v}
    (hp : p.IsHamiltonian) (heven : Fintype.card V % 2 = 0) :
    (boxProdPathFold b p).IsHamiltonian := by
  have hcard : 2 ≤ Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have hlen : p.length % 2 = 1 := by
    rw [hp.length_eq]
    omega
  refine (isPath_boxProdPathFold b hp.isPath hlen).isHamiltonian_of_mem fun z ↦ ?_
  rw [mem_support_boxProdPathFold b p hlen]
  exact hp.mem_support z.2

end Papers.arxiv_2410_03193
