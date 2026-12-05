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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Euler.Circuit
public import CslibFrontier.Algorithms.Lean.TSP.Walk
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Non-Metric FPT TSP (`arXiv:2407.08392`)

Core mathematical definitions for the `2.5`-approximation FPT algorithm for non-metric symmetric
TSP parameterized by the number `k` of violating triangles (Bampis, Escoffier, and Xefteris,
`arXiv:2407.08392`, Sections 2–3).

## Main definitions

* `Papers.arxiv_2407_08392.walkCostR`, `Papers.arxiv_2407_08392.tourCost`,
  `Papers.arxiv_2407_08392.edgeListCost`: real-valued walk, closed-tour, and edge-list costs.
* `Papers.arxiv_2407_08392.cycleEdges`: cyclic edge list of a vertex sequence.
* `Papers.arxiv_2407_08392.IsTour`, `Papers.arxiv_2407_08392.optTourCost`,
  `Papers.arxiv_2407_08392.allPerms`: Hamiltonian cycles on `Fin n` and optimal TSP tour cost.
* `Papers.arxiv_2407_08392.IsViolatingTriangle`, `Papers.arxiv_2407_08392.violatingTriangles`,
  `Papers.arxiv_2407_08392.numViolatingTriangles`, `Papers.arxiv_2407_08392.badVertices`,
  `Papers.arxiv_2407_08392.goodVertices`: violating triangles (`k`), bad vertices (`V^b`),
  and good vertices (`V^g`).
* `Papers.arxiv_2407_08392.computeBadVertices`: `O(n³)` time-tracked computation of `V^b`.

## Main results

* `card_badVertices_le_three_mul`: `|V^b| ≤ 3 * k`.
* `three_le_card_badVertices_of_nonempty`: nonempty `V^b` has at least `3` vertices.
* `triangle_ineq_of_good`: every triangle containing a good vertex satisfies all triangle
  inequalities.
* `computeBadVertices_spec`, `computeBadVertices_time`: Step 1 computes `V^b` in `n³` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.TSP

/-! ### Walk, tour, and edge-list costs over `ℝ` -/

/-- Cost of a walk from `a` through the intermediate vertices `L` to `b` under cost `c`. -/
@[expose] def walkCostR {α : Type*} (c : α → α → ℝ) : α → List α → α → ℝ
  | a, [], b => c a b
  | a, x :: L, b => c a x + walkCostR c x L b

/-- Cost of a closed tour visiting the vertices of `t` in cyclic order. -/
@[expose] def tourCost {α : Type*} (c : α → α → ℝ) (t : List α) : ℝ :=
  (List.zipWith c t (t.rotate 1)).sum

/-- Total cost of an undirected edge list `E` under edge cost function `c`. -/
@[expose] def edgeListCost {α : Type*} (c : α → α → ℝ) (E : List (α × α)) : ℝ :=
  (E.map fun e => c e.1 e.2).sum

/-- A valid TSP tour (Hamiltonian cycle) on `Fin n` is a permutation of `List.finRange n`. -/
@[expose] def IsTour (n : ℕ) (t : List (Fin n)) : Prop :=
  t.Perm (List.finRange n)

@[simp] theorem walkCostR_nil {α : Type*} (c : α → α → ℝ) (a b : α) :
    walkCostR c a [] b = c a b := rfl

@[simp] theorem walkCostR_cons {α : Type*} (c : α → α → ℝ) (a x : α) (L : List α) (b : α) :
    walkCostR c a (x :: L) b = c a x + walkCostR c x L b := rfl

theorem isTour_zero_nil : IsTour 0 [] := List.Perm.refl _

theorem isTour_of_perm {n : ℕ} {t : List (Fin n)} (h : t.Perm (List.finRange n)) :
    IsTour n t := h

@[simp] theorem tourCost_nil {α : Type*} (c : α → α → ℝ) : tourCost c [] = 0 := rfl

@[simp] theorem tourCost_singleton {α : Type*} (c : α → α → ℝ) (a : α) :
    tourCost c [a] = c a a := by
  simp [tourCost]

@[simp] theorem edgeListCost_nil {α : Type*} (c : α → α → ℝ) : edgeListCost c [] = 0 := rfl

@[simp] theorem edgeListCost_cons {α : Type*} (c : α → α → ℝ) (e : α × α) (E : List (α × α)) :
    edgeListCost c (e :: E) = c e.1 e.2 + edgeListCost c E := rfl

theorem edgeListCost_singleton {α : Type*} (c : α → α → ℝ) (e : α × α) :
    edgeListCost c [e] = c e.1 e.2 := by
  simp

theorem edgeListCost_append {α : Type*} (c : α → α → ℝ) (E₁ E₂ : List (α × α)) :
    edgeListCost c (E₁ ++ E₂) = edgeListCost c E₁ + edgeListCost c E₂ := by
  simp [edgeListCost]

theorem edgeListCost_perm {α : Type*} (c : α → α → ℝ) {E₁ E₂ : List (α × α)}
    (h : E₁.Perm E₂) : edgeListCost c E₁ = edgeListCost c E₂ := by
  simpa only [edgeListCost] using (h.map fun e => c e.1 e.2).sum_eq

theorem edgeListCost_mono {α : Type*} {c₁ c₂ : α → α → ℝ} {E : List (α × α)}
    (h : ∀ e ∈ E, c₁ e.1 e.2 ≤ c₂ e.1 e.2) : edgeListCost c₁ E ≤ edgeListCost c₂ E := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [edgeListCost_cons, edgeListCost_cons]
    exact add_le_add (h e List.mem_cons_self) (ih fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem edgeListCost_congr {α : Type*} {c₁ c₂ : α → α → ℝ} {E : List (α × α)}
    (h : ∀ e ∈ E, c₁ e.1 e.2 = c₂ e.1 e.2) : edgeListCost c₁ E = edgeListCost c₂ E := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [edgeListCost_cons, edgeListCost_cons, h e List.mem_cons_self,
      ih fun e' he' => h e' (List.mem_cons_of_mem e he')]

theorem edgeListCost_map_prod {α β : Type*} (c : β → β → ℝ) (f : α → β) (E : List (α × α)) :
    edgeListCost c (E.map fun e => (f e.1, f e.2)) =
      edgeListCost (fun u v => c (f u) (f v)) E := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [ih]

theorem edgeListCost_nonneg {α : Type*} {c : α → α → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (E : List (α × α)) : 0 ≤ edgeListCost c E := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [edgeListCost_cons]
    exact add_nonneg (hc e.1 e.2) ih

theorem edgeListCost_eq_of_perm_undirected {α : Type*} {c : α → α → ℝ}
    (hsymm : ∀ u v, c u v = c v u) {E₁ E₂ : List (α × α)}
    (hperm : (E₁.map undirected).Perm (E₂.map undirected)) :
    edgeListCost c E₁ = edgeListCost c E₂ := by
  simpa only [edgeListCost, List.map_map, Function.comp_def, undirected, Sym2.lift_mk] using
    (hperm.map (Sym2.lift ⟨c, hsymm⟩)).sum_eq

theorem walkCostR_nonneg {α : Type*} {c : α → α → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (a : α) (L : List α) (b : α) : 0 ≤ walkCostR c a L b := by
  induction L generalizing a with
  | nil => exact hc a b
  | cons x L ih => exact add_nonneg (hc a x) (ih x)

theorem walkCostR_append_singleton {α : Type*} (c : α → α → ℝ) (a : α) (L : List α) (x b : α) :
    walkCostR c a (L ++ [x]) b = walkCostR c a L x + c x b := by
  induction L generalizing a with
  | nil => rfl
  | cons y L ih => simp only [List.cons_append, walkCostR, ih, add_assoc]

theorem walkCostR_append_cons {α : Type*} (c : α → α → ℝ) (a : α) (L₁ : List α) (x : α)
    (L₂ : List α) (b : α) :
    walkCostR c a (L₁ ++ x :: L₂) b = walkCostR c a L₁ x + walkCostR c x L₂ b := by
  induction L₁ generalizing a with
  | nil => rfl
  | cons y L₁ ih => simp only [List.cons_append, walkCostR, ih, add_assoc]

theorem walkCostR_eq_edgeListCost_consecutivePairs {α : Type*} (c : α → α → ℝ) (a : α)
    (L : List α) (b : α) :
    walkCostR c a L b = edgeListCost c (a :: L ++ [b]).consecutivePairs := by
  induction L generalizing a with
  | nil => simp [walkCostR, edgeListCost]
  | cons x L ih =>
    simp only [walkCostR, List.cons_append, List.consecutivePairs_cons_cons, edgeListCost_cons, ih]

/-- Rotation invariance of `tourCost`. -/
theorem tourCost_rotate {α : Type*} (c : α → α → ℝ) (t : List α) (r : ℕ) :
    tourCost c (t.rotate r) = tourCost c t := by
  unfold tourCost
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
    ← List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate t 1).symm]
  exact (List.rotate_perm _ _).sum_eq

/-- Cyclic commutativity of `tourCost`. -/
theorem tourCost_append_comm {α : Type*} (c : α → α → ℝ) (A B : List α) :
    tourCost c (A ++ B) = tourCost c (B ++ A) := by
  rw [← tourCost_rotate c (A ++ B) A.length, List.rotate_append_length_eq]

private theorem sum_zipWith_append_singleton_real {α : Type*} (c : α → α → ℝ) (a x : α)
    (L : List α) : (List.zipWith c (x :: L) (L ++ [a])).sum = walkCostR c x L a := by
  induction L generalizing x with
  | nil => simp [walkCostR]
  | cons y L ih => simp [walkCostR, ih]

/-- A nonempty tour starting at `a` has cost equal to the closed walk from `a` back to `a`. -/
theorem tourCost_cons_eq_walkCostR {α : Type*} (c : α → α → ℝ) (a : α) (L : List α) :
    tourCost c (a :: L) = walkCostR c a L a := by
  rw [tourCost, (List.rotate_cons_succ L a 0).trans (List.rotate_zero _),
    sum_zipWith_append_singleton_real]

/-- A nonempty tour has cost equal to the edge-list cost of its consecutive pairs closed back. -/
theorem tourCost_cons_eq_edgeListCost {α : Type*} (c : α → α → ℝ) (a : α) (L : List α) :
    tourCost c (a :: L) = edgeListCost c (a :: L ++ [a]).consecutivePairs := by
  rw [tourCost_cons_eq_walkCostR, walkCostR_eq_edgeListCost_consecutivePairs]

theorem tourCost_nonneg {α : Type*} {c : α → α → ℝ} (hc : ∀ u v, 0 ≤ c u v) (t : List α) :
    0 ≤ tourCost c t := by
  cases t with
  | nil => simp
  | cons a L => rw [tourCost_cons_eq_walkCostR]; exact walkCostR_nonneg hc a L a

/-- Bridge lemma: for `ℕ`-valued costs cast to `ℝ`, `tourCost` agrees with `Cslib`'s `cycleCost`. -/
theorem tourCost_natCast_eq_cycleCost {α : Type*} (δ : α → α → ℕ) (t : List α) :
    tourCost (fun u v => (δ u v : ℝ)) t = (cycleCost δ t : ℝ) := by
  unfold tourCost cycleCost
  generalize t.rotate 1 = s
  induction t generalizing s with
  | nil => simp
  | cons a t ih =>
    cases s with
    | nil => simp
    | cons b s => simp [ih]

/-! ### Cycle edge list of a vertex list -/

/-- The cyclic edge list `[(v₀, v₁), (v₁, v₂), ..., (v_{m-1}, v₀)]` of a vertex list. -/
@[expose] def cycleEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: L => (a :: L ++ [a]).consecutivePairs

@[simp] theorem cycleEdges_nil {α : Type*} : cycleEdges ([] : List α) = [] := rfl

@[simp] theorem cycleEdges_singleton {α : Type*} (a : α) : cycleEdges [a] = [(a, a)] := rfl

theorem cycleEdges_cons {α : Type*} (a : α) (L : List α) :
    cycleEdges (a :: L) = (a :: L ++ [a]).consecutivePairs := rfl

theorem cycleEdges_cons_cons {α : Type*} (a b : α) (tl : List α) :
    cycleEdges (a :: b :: tl) = (a, b) :: (b :: (tl ++ [a])).consecutivePairs := rfl

theorem edgeListCost_cycleEdges {α : Type*} (c : α → α → ℝ) (t : List α) :
    edgeListCost c (cycleEdges t) = tourCost c t := by
  cases t with
  | nil => simp
  | cons a L => rw [cycleEdges_cons, ← tourCost_cons_eq_edgeListCost]

private theorem length_consecutivePairs_eq {α : Type*} (l : List α) :
    l.consecutivePairs.length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.consecutivePairs_cons_cons, List.length_cons, ih]
      simp

theorem length_cycleEdges {α : Type*} (t : List α) : (cycleEdges t).length = t.length := by
  cases t with
  | nil => simp
  | cons a L =>
    rw [cycleEdges_cons, length_consecutivePairs_eq]
    simp

/-- Degree of every vertex in `cycleEdges t` is `2 * t.count x`. -/
theorem degree_cycleEdges {α : Type*} [DecidableEq α] (t : List α) (x : α) :
    degree (cycleEdges t) x = 2 * t.count x := by
  cases t with
  | nil => simp
  | cons a L =>
    rw [cycleEdges_cons]
    have h := degree_consecutivePairs_cons a (L ++ [a]) x
    have hlast : (a :: (L ++ [a])).getLast (List.cons_ne_nil a _) = a :=
      List.getLast_append_singleton (l := a :: L) (a := a)
    rw [hlast] at h
    have hcnt : (a :: (L ++ [a])).count x = (a :: L).count x + (if x = a then 1 else 0) := by
      change ((a :: L) ++ [a]).count x = _
      rw [List.count_append, List.count_singleton]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa, Ne.symm hxa]
    rw [hcnt] at h
    have heq : (a :: L ++ [a]) = a :: (L ++ [a]) := rfl
    rw [heq]
    omega

/-- In `cycleEdges t` with `t.Nodup`, every vertex in `t` has degree `2` and others `0`. -/
theorem degree_cycleEdges_of_nodup {α : Type*} [DecidableEq α] {t : List α} (ht : t.Nodup)
    (x : α) : degree (cycleEdges t) x = if x ∈ t then 2 else 0 := by
  rw [degree_cycleEdges, ht.count]
  split_ifs <;> omega

/-- Every edge of `cycleEdges t` has both endpoints in `t`. -/
theorem mem_of_mem_cycleEdges {α : Type*} {t : List α} {e : α × α} (he : e ∈ cycleEdges t) :
    e.1 ∈ t ∧ e.2 ∈ t := by
  cases t with
  | nil => simp at he
  | cons a L =>
    have h := mem_of_mem_consecutivePairs he
    simp only [List.cons_append, List.mem_cons, List.mem_append] at h ⊢
    constructor
    · rcases h.1 with rfl | h1 | h1
      · exact Or.inl rfl
      · exact Or.inr h1
      · rcases h1 with rfl | h1
        · exact Or.inl rfl
        · simp at h1
    · rcases h.2 with rfl | h2 | h2
      · exact Or.inl rfl
      · exact Or.inr h2
      · rcases h2 with rfl | h2
        · exact Or.inl rfl
        · simp at h2

private theorem consecutivePairs_append_singleton_eq {α : Type*} (l : List α) (hl : l ≠ [])
    (z : α) :
    (l ++ [z]).consecutivePairs = l.consecutivePairs ++ [(l.getLast hl, z)] := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.cons_append, List.cons_append, List.consecutivePairs_cons_cons,
        List.consecutivePairs_cons_cons, List.getLast_cons_cons, List.cons_append]
      congr 1
      exact ih (List.cons_ne_nil b l)

/-- If `t.Nodup` and `2 ≤ t.length`, then `cycleEdges t` has no self-loops. -/
theorem ne_of_mem_cycleEdges {α : Type*} {t : List α} (ht : t.Nodup) (hlen : 2 ≤ t.length)
    {e : α × α} (he : e ∈ cycleEdges t) : e.1 ≠ e.2 := by
  cases t with
  | nil => simp at hlen
  | cons a L =>
    cases L with
    | nil => simp at hlen
    | cons b L' =>
      have hsub : ∀ {l : List α}, l.Nodup → ∀ p ∈ l.consecutivePairs, p.1 ≠ p.2 := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          cases xs with
          | nil => simp
          | cons y ys =>
            intro p hp
            rw [List.nodup_cons] at hl
            rcases List.mem_cons.mp hp with rfl | hp'
            · intro hxy; dsimp at hxy; subst hxy; exact hl.1 List.mem_cons_self
            · exact ih hl.2 p hp'
      rw [cycleEdges_cons, consecutivePairs_append_singleton_eq (a :: b :: L')
        (List.cons_ne_nil _ _) a, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hsub ht e he
      · rw [List.getLast_cons_cons, List.nodup_cons] at *
        intro hlast
        dsimp at hlast
        exact ht.1 (hlast ▸ List.getLast_mem (List.cons_ne_nil b L'))

/-- In `cycleEdges t`, every two vertices of `t` are connected by `EqvGen`. -/
theorem eqvGen_cycleEdges {α : Type*} {t : List α} {x y : α} (hx : x ∈ t) (hy : y ∈ t) :
    Relation.EqvGen (fun a b => (a, b) ∈ cycleEdges t) x y := by
  cases t with
  | nil => simp at hx
  | cons a L =>
    have hstep : ∀ e ∈ (a :: (L ++ [a])).consecutivePairs,
        Relation.EqvGen (fun u v => (u, v) ∈ cycleEdges (a :: L)) e.1 e.2 :=
      fun e he => .rel e.1 e.2 he
    have hax : Relation.EqvGen (fun u v => (u, v) ∈ cycleEdges (a :: L)) a x :=
      eqvGen_of_mem_cons hstep x (by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_left _ hx'))
    have hay : Relation.EqvGen (fun u v => (u, v) ∈ cycleEdges (a :: L)) a y :=
      eqvGen_of_mem_cons hstep y (by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_left _ hy'))
    exact .trans x a y (.symm a x hax) hay

/-- For `t.Nodup` with `3 ≤ t.length`, `cycleEdges t` has no duplicate undirected edges. -/
theorem nodup_map_undirected_cycleEdges {α : Type*} {t : List α} (ht : t.Nodup)
    (hlen : 3 ≤ t.length) : ((cycleEdges t).map undirected).Nodup := by
  have haux : ∀ (l : List α), l.Nodup → ((l.consecutivePairs).map undirected).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        rw [List.nodup_cons] at hl
        rw [List.consecutivePairs_cons_cons, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        intro hmem
        obtain ⟨e, he, hsym⟩ := List.mem_map.mp hmem
        have hends := mem_of_mem_consecutivePairs he
        have hsym' : e = (x, y) ∨ e = (y, x) := by
          simpa [undirected, Sym2.eq_iff] using hsym
        rcases hsym' with rfl | rfl
        · exact hl.1 hends.1
        · exact hl.1 hends.2
  cases t with
  | nil => simp at hlen
  | cons a L =>
    cases L with
    | nil => simp at hlen
    | cons b L' =>
      cases L' with
      | nil => simp at hlen
      | cons d L'' =>
        have hlast_ne : (d :: L'').getLast (List.cons_ne_nil d L'') ≠ b := by
          rw [List.nodup_cons, List.nodup_cons] at ht
          intro heq
          exact ht.2.1 (heq ▸ List.getLast_mem (List.cons_ne_nil d L''))
        rw [cycleEdges_cons, consecutivePairs_append_singleton_eq (a :: b :: d :: L'')
          (List.cons_ne_nil _ _) a, List.getLast_cons_cons, List.getLast_cons_cons,
          List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨haux _ ht, List.nodup_singleton _, ?_⟩
        intro s hs s' hs'
        rw [List.mem_singleton.mp hs']
        intro heq
        obtain ⟨e, he, hse⟩ := List.mem_map.mp hs
        rw [heq] at hse
        have hse' : e = ((d :: L'').getLast (List.cons_ne_nil d L''), a) ∨
            e = (a, (d :: L'').getLast (List.cons_ne_nil d L'')) := by
          simpa [undirected, Sym2.eq_iff] using hse
        rw [List.consecutivePairs_cons_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · rcases hse' with h1 | h1
          · rw [Prod.mk.injEq] at h1
            rw [List.nodup_cons] at ht
            exact ht.1 (h1.2.symm ▸ List.mem_cons_self)
          · rw [Prod.mk.injEq] at h1
            exact hlast_ne h1.2.symm
        · have hends := mem_of_mem_consecutivePairs he'
          rw [List.nodup_cons] at ht
          rcases hse' with rfl | rfl
          · exact ht.1 hends.2
          · exact ht.1 hends.1

/-! ### Permutations and optimal tour cost -/

/-- Insert `x` at every possible position in `L`. -/
@[expose] def insertEverywhere {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- Explicit enumeration of all permutations of a list. -/
@[expose] def allPerms {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allPerms xs).flatMap (insertEverywhere x)

theorem length_insertEverywhere {α : Type*} (x : α) (L : List α) :
    (insertEverywhere x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih => simp [insertEverywhere, ih]

theorem mem_insertEverywhere_iff {α : Type*} {x : α} {L p : List α} :
    p ∈ insertEverywhere x L ↔ ∃ A B, L = A ++ B ∧ p = A ++ x :: B := by
  induction L generalizing p with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨A, B, hAB, rfl⟩
      rcases List.append_eq_nil_iff.mp hAB.symm with ⟨rfl, rfl⟩; rfl
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map, ih]
    constructor
    · rintro (rfl | ⟨q, ⟨A, B, rfl, rfl⟩, rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · exact ⟨y :: A, B, rfl, rfl⟩
    · rintro ⟨A, B, hAB, rfl⟩
      cases A with
      | nil =>
        simp only [List.nil_append] at hAB ⊢
        exact Or.inl (by rw [hAB])
      | cons a A' =>
        simp only [List.cons_append, List.cons.injEq] at hAB
        rcases hAB with ⟨rfl, rfl⟩
        exact Or.inr ⟨A' ++ x :: B, ⟨A', B, rfl, rfl⟩, rfl⟩

/-- Completeness and soundness of `allPerms`. -/
theorem mem_allPerms_iff {α : Type*} {L p : List α} : p ∈ allPerms L ↔ p.Perm L := by
  induction L generalizing p with
  | nil => simp [allPerms]
  | cons x xs ih =>
    simp only [allPerms, List.mem_flatMap, ih, mem_insertEverywhere_iff]
    constructor
    · rintro ⟨q, hq, A, B, rfl, rfl⟩
      exact (List.perm_middle.trans (hq.cons x))
    · intro hp
      have hx : x ∈ p := hp.symm.subset List.mem_cons_self
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
      refine ⟨A ++ B, ?_, A, B, rfl, rfl⟩
      exact (List.perm_middle.symm.trans hp).cons_inv

private theorem sum_map_const_nat {β : Type*} {l : List β} {f : β → ℕ} {c : ℕ}
    (h : ∀ x ∈ l, f x = c) : (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    ring

/-- Exact cardinality of `allPerms L` is `L.length!`. -/
theorem length_allPerms {α : Type*} (L : List α) :
    (allPerms L).length = L.length.factorial := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [allPerms, List.length_flatMap, List.length_cons, Nat.factorial_succ]
    have hlen : ∀ p ∈ allPerms xs, (insertEverywhere x p).length = xs.length + 1 := by
      intro p hp
      rw [length_insertEverywhere, (mem_allPerms_iff.mp hp).length_eq]
    rw [sum_map_const_nat hlen, ih, Nat.mul_comm]

/-- Minimum real value of `f` on a nonempty list. -/
noncomputable def listMinR {α : Type*} (f : α → ℝ) : List α → ℝ
  | [] => 0
  | [x] => f x
  | x :: y :: rest => min (f x) (listMinR f (y :: rest))

theorem listMinR_le {α : Type*} (f : α → ℝ) {L : List α} {x : α} (hx : x ∈ L) :
    listMinR f L ≤ f x := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [List.mem_singleton.mp hx]; rfl
    | cons b rest' =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hx')

theorem exists_eq_listMinR {α : Type*} (f : α → ℝ) {L : List α} (hL : L ≠ []) :
    ∃ x ∈ L, f x = listMinR f L := by
  induction L with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.mem_singleton_self a, rfl⟩
    | cons b rest' =>
      obtain ⟨y, hy, hfy⟩ := ih (List.cons_ne_nil b rest')
      simp only [listMinR]
      rcases le_total (f a) (listMinR f (b :: rest')) with h | h
      · exact ⟨a, List.mem_cons_self, by rw [min_eq_left h]⟩
      · exact ⟨y, List.mem_cons_of_mem a hy, by rw [min_eq_right h, hfy]⟩

/-- Optimal TSP tour cost on `Fin n` under edge cost function `c`. -/
noncomputable def optTourCost {n : ℕ} (c : Fin n → Fin n → ℝ) : ℝ :=
  listMinR (tourCost c) (allPerms (List.finRange n))

theorem optTourCost_le {n : ℕ} (c : Fin n → Fin n → ℝ) {t : List (Fin n)} (ht : IsTour n t) :
    optTourCost c ≤ tourCost c t :=
  listMinR_le (tourCost c) (mem_allPerms_iff.mpr ht)

theorem exists_optTour {n : ℕ} (c : Fin n → Fin n → ℝ) :
    ∃ t : List (Fin n), IsTour n t ∧ tourCost c t = optTourCost c := by
  have hne : allPerms (List.finRange n) ≠ [] := by
    intro h
    have hmem : List.finRange n ∈ allPerms (List.finRange n) :=
      mem_allPerms_iff.mpr (List.Perm.refl _)
    rw [h] at hmem
    simp at hmem
  obtain ⟨t, ht, hcost⟩ := exists_eq_listMinR (tourCost c) hne
  exact ⟨t, mem_allPerms_iff.mp ht, hcost⟩

/-! ### Violating triangles, bad vertices (`V^b`), and good vertices (`V^g`) -/

/-- A 3-element vertex subset `t` is a violating triangle if at least one triangle inequality
between its three vertices fails (`arXiv:2407.08392`, Section 2). -/
@[expose] def IsViolatingTriangle {n : ℕ} (c : Fin n → Fin n → ℝ) (t : Finset (Fin n)) : Prop :=
  t.card = 3 ∧ ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c u w + c w v < c u v

/-- The finset of all violating triangles in the complete graph on `Fin n`. -/
noncomputable def violatingTriangles {n : ℕ} (c : Fin n → Fin n → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (IsViolatingTriangle c)

/-- The parameter `k`: the number of violating triangles (`arXiv:2407.08392`, Section 2). -/
noncomputable def numViolatingTriangles {n : ℕ} (c : Fin n → Fin n → ℝ) : ℕ :=
  (violatingTriangles c).card

theorem numViolatingTriangles_eq_card {n : ℕ} (c : Fin n → Fin n → ℝ) :
    numViolatingTriangles c = (violatingTriangles c).card := by rfl

/-- The set `V^b` of bad vertices appearing in at least one violating triangle. -/
noncomputable def badVertices {n : ℕ} (c : Fin n → Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ t ∈ violatingTriangles c, v ∈ t

/-- The set `V^g = V \ V^b` of good vertices. -/
noncomputable def goodVertices {n : ℕ} (c : Fin n → Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ \ badVertices c

theorem mem_violatingTriangles_iff {n : ℕ} (c : Fin n → Fin n → ℝ) (t : Finset (Fin n)) :
    t ∈ violatingTriangles c ↔ IsViolatingTriangle c t := by
  classical
  simp only [violatingTriangles, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_badVertices_iff {n : ℕ} (c : Fin n → Fin n → ℝ) (v : Fin n) :
    v ∈ badVertices c ↔ ∃ t ∈ violatingTriangles c, v ∈ t := by
  classical
  simp [badVertices]

theorem mem_goodVertices_iff {n : ℕ} (c : Fin n → Fin n → ℝ) (v : Fin n) :
    v ∈ goodVertices c ↔ v ∉ badVertices c := by
  simp [goodVertices]

theorem disjoint_badVertices_goodVertices {n : ℕ} (c : Fin n → Fin n → ℝ) :
    Disjoint (badVertices c) (goodVertices c) :=
  Finset.disjoint_sdiff

theorem badVertices_union_goodVertices {n : ℕ} (c : Fin n → Fin n → ℝ) :
    badVertices c ∪ goodVertices c = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_goodVertices_iff, Finset.mem_univ, iff_true]
  exact em _

/-- Explicit characterization of bad vertices via triples `(u, v, w)`. -/
theorem mem_badVertices_iff_exists_triple {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (x : Fin n) :
    x ∈ badVertices c ↔
      ∃ u v : Fin n, x ≠ u ∧ x ≠ v ∧ u ≠ v ∧
        (c x v + c v u < c x u ∨ c x u + c u v < c x v ∨ c u x + c x v < c u v) := by
  rw [mem_badVertices_iff]
  constructor
  · rintro ⟨t, ht, hxt⟩
    rw [mem_violatingTriangles_iff] at ht
    rcases ht with ⟨hcard, u, hu, v, hv, w, hw, huv, huw, hvw, hlt⟩
    have ht_eq : t = {u, v, w} := by
      have hsub : ({u, v, w} : Finset (Fin n)) ⊆ t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvw]
        · simp [huv, huw]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [ht_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with hxu | hxv | hxw
    · subst hxu
      exact ⟨v, w, huv, huw, hvw, Or.inl hlt⟩
    · subst hxv
      refine ⟨u, w, huv.symm, hvw, huw, Or.inl ?_⟩
      rw [hsymm x w, hsymm w u, hsymm x u, add_comm]
      exact hlt
    · subst hxw
      exact ⟨u, v, huw.symm, hvw.symm, huv, Or.inr (Or.inr hlt)⟩
  · rintro ⟨u, v, hxu, hxv, huv, hlt⟩
    have hcard : ({x, u, v} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [huv]
      · simp [hxu, hxv]
    refine ⟨{x, u, v}, ?_, by simp⟩
    rw [mem_violatingTriangles_iff]
    refine ⟨hcard, ?_⟩
    rcases hlt with h | h | h
    · exact ⟨x, by simp, u, by simp, v, by simp, hxu, hxv, huv, h⟩
    · exact ⟨x, by simp, v, by simp, u, by simp, hxv, hxu, huv.symm, h⟩
    · exact ⟨u, by simp, v, by simp, x, by simp, huv, hxu.symm, hxv.symm, h⟩

/-- Every violating triangle has 3 vertices, so `|V^b| ≤ 3k` (`arXiv:2407.08392`, Section 2). -/
theorem card_badVertices_le_three_mul {n : ℕ} (c : Fin n → Fin n → ℝ) :
    (badVertices c).card ≤ 3 * numViolatingTriangles c := by
  classical
  have hsub : badVertices c ⊆ (violatingTriangles c).biUnion id := by
    intro v hv
    rw [mem_badVertices_iff] at hv
    rcases hv with ⟨t, ht, hvt⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, hvt⟩
  have h1 : (badVertices c).card ≤ ((violatingTriangles c).biUnion id).card :=
    Finset.card_le_card hsub
  have h2 : ((violatingTriangles c).biUnion id).card ≤ ∑ t ∈ violatingTriangles c, t.card :=
    Finset.card_biUnion_le
  have h3 : (∑ t ∈ violatingTriangles c, t.card) = ∑ _t ∈ violatingTriangles c, 3 :=
    Finset.sum_congr rfl fun t ht => ((mem_violatingTriangles_iff c t).mp ht).1
  have h4 : (∑ _t ∈ violatingTriangles c, 3) = 3 * numViolatingTriangles c := by
    simp [numViolatingTriangles, Nat.mul_comm]
  omega

/-- `V^b` is empty iff there are no violating triangles (`k = 0`). -/
theorem badVertices_eq_empty_iff {n : ℕ} (c : Fin n → Fin n → ℝ) :
    badVertices c = ∅ ↔ numViolatingTriangles c = 0 := by
  constructor
  · intro h
    by_contra hne
    have hnonempty : (violatingTriangles c).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨t, ht⟩ := hnonempty
    have hcard := ((mem_violatingTriangles_iff c t).mp ht).1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    have hvb : v ∈ badVertices c := (mem_badVertices_iff c v).mpr ⟨t, ht, hv⟩
    rw [h] at hvb
    exact Finset.notMem_empty v hvb
  · intro h
    have hle := card_badVertices_le_three_mul c
    rw [h] at hle
    exact Finset.card_eq_zero.mp (by omega)

/-- Any nonempty set of bad vertices contains at least `3` vertices. -/
theorem three_le_card_badVertices_of_nonempty {n : ℕ} (c : Fin n → Fin n → ℝ)
    (hne : (badVertices c).Nonempty) : 3 ≤ (badVertices c).card := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨t, ht, -⟩ := (mem_badVertices_iff c v).mp hv
  have hsub : t ⊆ badVertices c := fun x hx => (mem_badVertices_iff c x).mpr ⟨t, ht, hx⟩
  have hcard := ((mem_violatingTriangles_iff c t).mp ht).1
  exact hcard ▸ Finset.card_le_card hsub

/-- Any triangle containing a good vertex satisfies all three triangle inequalities
(`arXiv:2407.08392`, Section 2). -/
theorem triangle_ineq_of_good {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {u v w : Fin n}
    (hgood : u ∈ goodVertices c ∨ v ∈ goodVertices c ∨ w ∈ goodVertices c) :
    c u v ≤ c u w + c w v := by
  by_cases huv : u = v
  · subst huv; rw [hdiag]; exact add_nonneg (hnonneg u w) (hnonneg w u)
  by_cases huw : u = w
  · subst huw; rw [hdiag, zero_add]
  by_cases hvw : v = w
  · subst hvw; rw [hdiag, add_zero]
  by_contra hlt
  push Not at hlt
  have hcard : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw]
    · simp [huv, huw]
  have ht : ({u, v, w} : Finset (Fin n)) ∈ violatingTriangles c := by
    rw [mem_violatingTriangles_iff]
    exact ⟨hcard, u, by simp, v, by simp, w, by simp, huv, huw, hvw, hlt⟩
  rcases hgood with hu | hv | hw
  · exact (mem_goodVertices_iff c u).mp hu ((mem_badVertices_iff c u).mpr ⟨_, ht, by simp⟩)
  · exact (mem_goodVertices_iff c v).mp hv ((mem_badVertices_iff c v).mpr ⟨_, ht, by simp⟩)
  · exact (mem_goodVertices_iff c w).mp hw ((mem_badVertices_iff c w).mpr ⟨_, ht, by simp⟩)

/-- `k = 0` iff the instance is metric. -/
theorem numViolatingTriangles_eq_zero_iff_metric {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    numViolatingTriangles c = 0 ↔ ∀ u v w : Fin n, c u v ≤ c u w + c w v := by
  constructor
  · intro hk u v w
    have hemp : badVertices c = ∅ := (badVertices_eq_empty_iff c).mpr hk
    have hu : u ∈ goodVertices c := by rw [mem_goodVertices_iff, hemp]; simp
    exact triangle_ineq_of_good hnonneg hdiag (Or.inl hu)
  · intro hmet
    by_contra hk
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
    obtain ⟨-, u, -, v, -, w, -, -, -, -, hlt⟩ := (mem_violatingTriangles_iff c t).mp ht
    exact not_lt_of_ge (hmet u v w) hlt

/-! ### Step 1: Computing `V^b` in `O(n³)` time -/

private noncomputable def checkTripleStep {n : ℕ} (c : Fin n → Fin n → ℝ) (u v : Fin n)
    (acc : TimeM ℕ (Fin n → Bool)) (w : Fin n) : TimeM ℕ (Fin n → Bool) := by
  classical
  exact do
    let cur ← acc
    TimeM.tick 1
    if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c u w + c w v < c u v then
      pure (fun x => cur x || decide (x = u ∨ x = v ∨ x = w))
    else
      pure cur

/-- Step 1 of Algorithm 1: test all triples `(u, v, w)` in `Fin n` to determine the indicator
function of `V^b`, charging `1` tick per triple examined. -/
noncomputable def computeBadVertices {n : ℕ} (c : Fin n → Fin n → ℝ) :
    TimeM ℕ (Fin n → Bool) :=
  (List.finRange n).foldl
    (fun acc u =>
      (List.finRange n).foldl
        (fun acc2 v => (List.finRange n).foldl (checkTripleStep c u v) acc2)
        acc)
    (pure (fun _ => false))

private theorem foldl_time_add {α β : Type*} (L : List α) (init : TimeM ℕ β)
    (step : TimeM ℕ β → α → TimeM ℕ β) (d : ℕ)
    (hstep : ∀ (acc : TimeM ℕ β) (a : α), (step acc a).time = acc.time + d) :
    (L.foldl step init).time = init.time + L.length * d := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.length_cons, ih, hstep]
    ring

private theorem checkTripleStep_time {n : ℕ} (c : Fin n → Fin n → ℝ) (u v w : Fin n)
    (acc : TimeM ℕ (Fin n → Bool)) :
    (checkTripleStep c u v acc w).time = acc.time + 1 := by
  classical
  unfold checkTripleStep
  simp only [TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp

private theorem checkTripleStep_ret {n : ℕ} (c : Fin n → Fin n → ℝ) (u v w x : Fin n)
    (acc : TimeM ℕ (Fin n → Bool)) :
    (checkTripleStep c u v acc w).ret x = true ↔
      acc.ret x = true ∨
        (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c u w + c w v < c u v ∧ (x = u ∨ x = v ∨ x = w)) := by
  classical
  unfold checkTripleStep
  simp only [TimeM.ret_bind]
  split_ifs with hcond
  · simp [hcond]
  · simp only [TimeM.ret_pure]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, h3, h4, _⟩)
      · exact h
      · exact absurd ⟨h1, h2, h3, h4⟩ hcond

/-- Exact tick count of Step 1 (`computeBadVertices`): `n³` ticks (`O(n³)` time). -/
theorem computeBadVertices_time {n : ℕ} (c : Fin n → Fin n → ℝ) :
    (computeBadVertices c).time = n ^ 3 := by
  unfold computeBadVertices
  have h1 : ∀ (acc2 : TimeM ℕ (Fin n → Bool)) (u v : Fin n),
      ((List.finRange n).foldl (checkTripleStep c u v) acc2).time = acc2.time + n := by
    intro acc2 u v
    have h := foldl_time_add (List.finRange n) acc2 (checkTripleStep c u v) 1
      (fun a w => checkTripleStep_time c u v w a)
    simpa [List.length_finRange] using h
  have h2 : ∀ (acc : TimeM ℕ (Fin n → Bool)) (u : Fin n),
      ((List.finRange n).foldl
        (fun acc2 v => (List.finRange n).foldl (checkTripleStep c u v) acc2) acc).time =
        acc.time + n * n := by
    intro acc u
    have h := foldl_time_add (List.finRange n) acc
      (fun acc2 v => (List.finRange n).foldl (checkTripleStep c u v) acc2) n
      (fun acc2 v => h1 acc2 u v)
    simpa [List.length_finRange] using h
  have h3 := foldl_time_add (List.finRange n) (pure (fun _ : Fin n => false))
    (fun acc u => (List.finRange n).foldl
      (fun acc2 v => (List.finRange n).foldl (checkTripleStep c u v) acc2) acc)
    (n * n) (fun acc u => h2 acc u)
  simp only [TimeM.time_pure, List.length_finRange, zero_add] at h3
  rw [h3]
  ring

/-- Functional correctness of Step 1 (`computeBadVertices`): marks `x` iff `x ∈ V^b`. -/
theorem computeBadVertices_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (x : Fin n) :
    (computeBadVertices c).ret x = true ↔ x ∈ badVertices c := by
  have hinner : ∀ (L : List (Fin n)) (init : TimeM ℕ (Fin n → Bool)) (u v : Fin n),
      (L.foldl (checkTripleStep c u v) init).ret x = true ↔
      init.ret x = true ∨ ∃ w ∈ L, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c u w + c w v < c u v ∧
        (x = u ∨ x = v ∨ x = w) := by
    intro L init u v
    induction L generalizing init with
    | nil => simp
    | cons w L ih =>
      simp only [List.foldl_cons, ih, checkTripleStep_ret, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨w', hw', h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨w, Or.inl rfl, h⟩
        · exact Or.inr ⟨w', Or.inr hw', h'⟩
      · rintro (h | ⟨w', rfl | hw', h'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h')
        · exact Or.inr ⟨w', hw', h'⟩
  have hmid : ∀ (L : List (Fin n)) (init : TimeM ℕ (Fin n → Bool)) (u : Fin n),
      (L.foldl (fun acc2 v => (List.finRange n).foldl (checkTripleStep c u v) acc2) init).ret x =
        true ↔
      init.ret x = true ∨ ∃ v ∈ L, ∃ w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        c u w + c w v < c u v ∧ (x = u ∨ x = v ∨ x = w) := by
    intro L init u
    induction L generalizing init with
    | nil => simp
    | cons v L ih =>
      simp only [List.foldl_cons, ih, hinner, List.mem_finRange, true_and, List.mem_cons]
      constructor
      · rintro ((h | ⟨w, hw⟩) | ⟨v', hv', w, hw⟩)
        · exact Or.inl h
        · exact Or.inr ⟨v, Or.inl rfl, w, hw⟩
        · exact Or.inr ⟨v', Or.inr hv', w, hw⟩
      · rintro (h | ⟨v', rfl | hv', w, hw⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨w, hw⟩)
        · exact Or.inr ⟨v', hv', w, hw⟩
  have houter : ∀ (L : List (Fin n)) (init : TimeM ℕ (Fin n → Bool)),
      (L.foldl (fun acc u => (List.finRange n).foldl
        (fun acc2 v => (List.finRange n).foldl (checkTripleStep c u v) acc2) acc) init).ret x =
        true ↔
      init.ret x = true ∨ ∃ u ∈ L, ∃ v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        c u w + c w v < c u v ∧ (x = u ∨ x = v ∨ x = w) := by
    intro L init
    induction L generalizing init with
    | nil => simp
    | cons u L ih =>
      simp only [List.foldl_cons, ih, hmid, List.mem_finRange, true_and, List.mem_cons]
      constructor
      · rintro ((h | ⟨v, w, hw⟩) | ⟨u', hu', v, w, hw⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, Or.inl rfl, v, w, hw⟩
        · exact Or.inr ⟨u', Or.inr hu', v, w, hw⟩
      · rintro (h | ⟨u', rfl | hu', v, w, hw⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨v, w, hw⟩)
        · exact Or.inr ⟨u', hu', v, w, hw⟩
  unfold computeBadVertices
  rw [houter]
  simp only [TimeM.ret_pure, Bool.false_eq_true, false_or, List.mem_finRange, true_and]
  rw [mem_badVertices_iff_exists_triple hsymm]
  constructor
  · rintro ⟨u, v, w, huv, huw, hvw, hlt, rfl | rfl | rfl⟩
    · exact ⟨v, w, huv, huw, hvw, Or.inl hlt⟩
    · exact ⟨u, w, huv.symm, hvw, huw, Or.inl (by
        rw [hsymm x w, hsymm w u, hsymm x u, add_comm]; exact hlt)⟩
    · exact ⟨u, v, huw.symm, hvw.symm, huv, Or.inr (Or.inr hlt)⟩
  · rintro ⟨u, v, hxu, hxv, huv, h | h | h⟩
    · exact ⟨x, u, v, hxu, hxv, huv, h, Or.inl rfl⟩
    · exact ⟨x, v, u, hxv, hxu, huv.symm, h, Or.inl rfl⟩
    · exact ⟨u, v, x, huv, hxu.symm, hxv.symm, h, Or.inr (Or.inr rfl)⟩

end Papers.arxiv_2407_08392
