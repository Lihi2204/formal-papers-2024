module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Micha Christoph, Charlotte Knierim, Anders Martinsson, and Raphael Steiner, "Improved bounds for
zero-sum cycles in Z_p^d", arXiv:2407.07644, https://arxiv.org/abs/2407.07644v1 (published in
Journal of Combinatorial Theory, Series B, 2025, https://doi.org/10.1016/j.jctb.2025.03.001).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Hypergraph.Cut
public import Mathlib.Combinatorics.Matroid.Closure

import PaperLib.Combinatorics.Matroid.Rank
import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Zero-Sum Directed Cycles, Multi-Hypergraph Deletion, and Independent Matchings

This module sets up the foundational definitions and basic lemmas for Christoph, Knierim,
Martinsson, and Steiner's work on zero-sum cycles in complete digraphs and matroidal hypergraph
matchings (`arXiv:2407.07644`, Sections 1–2). All declarations live in
`namespace Papers.arxiv_2407_07644`:

1. **Zero-sum cycles and `n(Γ)`**:
   directed cycles in the loopless complete digraph `(⊤ : Digraph V).loopless`, directed cycle arc
   lists (`cycleArcs`), arc-weight sums (`cycleArcSum`), the telescoping triangle-difference
   identity (`cycleArcSum_eq_sum_triangle_diff`), zero-sum cycles (`IsZeroSumCycle`,
   `HasZeroSumCycle`), base-cycle and triangle-shortcut constructions (`baseCycle`,
   `shortcutCycle`), and the zero-sum cycle Ramsey parameter `zeroSumCycleNum Γ` (including its
   finiteness and positivity for every finite abelian group `Γ`).
2. **Multi-hypergraph deletion, connectivity bounds, and independent matchings**:
   nonempty-edge and maximum-edge-size predicates (`HasNonemptyEdges`, `MaxEdgeSize`), vertex
   deletion (`deleteVerts`), covered vertex sets (`coveredVerts`), edge-generated subhypergraphs
   (`edgeSubhypergraph`), the partition characterization of `MultiHypergraph.IsConnected` and its
   connected vertex-count upper bound, and matroid-labeled independent matchings (`IsIndepMatching`,
   `IsInclMaxIndepMatching`, `IsMaximalIndepMatching`) together with universal existence of maximal
   independent matchings.

## Main declarations

- `isDirectedCycle_loopless_top_iff`, `cycleArcs`, `cycleArcSum`,
  `cycleArcSum_eq_sum_triangle_diff`, `IsZeroSumCycle`, `HasZeroSumCycle`
- `baseCycle`, `shortcutCycle`, `isDirectedCycle_shortcutCycle`, `cycleArcSum_shortcutCycle`
- `zeroSumCycleNum`, `two_le_zeroSumCycleNum`, `zeroSumCycleNum_pos`,
  `hasZeroSumCycle_of_zeroSumCycleNum_le`, `zeroSumCycleNum_le`,
  `zeroSumCycleNum_le_of_forall_fintype`, `hasZeroSumCycle_of_card_ge`
- `HasNonemptyEdges`, `MaxEdgeSize`, `deleteVerts`, `coveredVerts`, `edgeSubhypergraph`
- `isConnected_iff_forall_partition`, `isConnected_edgeSubhypergraph_of_all_inter`,
  `card_coveredVerts_add_card_sub_one_le`, `card_coveredVerts_le_of_isConnected`
- `IsIndepMatching`, `IsInclMaxIndepMatching`, `IsMaximalIndepMatching`,
  `exists_isMaximalIndepMatching`

## Source correspondence

- `arXiv:2407.07644`, Section 1 (Introduction): `cycleArcs`, `cycleArcSum`, `IsZeroSumCycle`,
  `HasZeroSumCycle`, `zeroSumCycleNum`.
- `arXiv:2407.07644`, Section 2 (Notation and Definition 2.1): `HasNonemptyEdges`, `MaxEdgeSize`,
  `deleteVerts`, `coveredVerts`, `edgeSubhypergraph`, `isConnected_iff_forall_partition`,
  `IsIndepMatching`, `IsInclMaxIndepMatching`, `IsMaximalIndepMatching`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2407_07644

open Digraph MultiHypergraph

/-! ### Part A: Zero-Sum Cycles, Shortcut Cycles, and `n(Γ)` -/

section CycleArcs

variable {V W : Type*}

/-- A vertex list is a directed cycle in the loopless complete digraph `(⊤ : Digraph V).loopless`
if and only if it has length at least `2` and no duplicate vertices. -/
theorem isDirectedCycle_loopless_top_iff {C : List V} :
    (⊤ : Digraph V).loopless.IsDirectedCycle C ↔ 2 ≤ C.length ∧ C.Nodup := by
  constructor
  · intro hC
    exact ⟨hC.two_le_length_of_isLoopless (isLoopless_loopless ⊤), hC.nodup⟩
  · rintro ⟨hlen, hnd⟩
    have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨hne, hnd, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      refine ⟨trivial, fun heq ↦ ?_⟩
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hidx : (⟨i, by omega⟩ : Fin C.length) = ⟨i + 1, hi⟩ := hinj heq
      exact Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val hidx)
    · refine ⟨trivial, fun heq ↦ ?_⟩
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at heq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hidx : (⟨C.length - 1, by omega⟩ : Fin C.length) = ⟨0, by omega⟩ := hinj heq
      have hval : C.length - 1 = 0 := congrArg Fin.val hidx
      omega

/-- The ordered list of directed arcs traversed around a cyclic vertex list `C`, closing from the
last vertex back to the head. -/
def cycleArcs : List V → List (V × V)
  | [] => []
  | v :: vs => (v :: vs).zip (vs ++ [v])

/-- Definitional unfolding of `cycleArcs`. -/
lemma cycleArcs_def (C : List V) :
    cycleArcs C = match C with | [] => [] | v :: vs => (v :: vs).zip (vs ++ [v]) := by
  cases C <;> rfl

/-- The empty list has no cycle arcs. -/
@[simp, grind =] lemma cycleArcs_nil : cycleArcs ([] : List V) = [] := rfl

/-- Cycle arcs of a nonempty vertex list `v :: vs`. -/
@[simp, grind =] lemma cycleArcs_cons (v : V) (vs : List V) :
    cycleArcs (v :: vs) = (v :: vs).zip (vs ++ [v]) := rfl

/-- The number of arcs in `cycleArcs C` equals `C.length`. -/
@[simp, grind =] theorem cycleArcs_length (C : List V) : (cycleArcs C).length = C.length := by
  cases C with
  | nil => rfl
  | cons v vs => simp

/-- Every arc `(u, v) ∈ cycleArcs C` has both endpoints in `C`. -/
theorem mem_cycleArcs_mem {C : List V} {p : V × V} (hp : p ∈ cycleArcs C) :
    p.1 ∈ C ∧ p.2 ∈ C := by
  cases C with
  | nil => cases hp
  | cons v vs =>
    simp only [cycleArcs_cons] at hp
    have h1 := List.of_mem_zip hp
    refine ⟨h1.1, ?_⟩
    rcases List.mem_append.mp h1.2 with hvs | hv
    · exact List.mem_cons_of_mem v hvs
    · rw [List.mem_singleton.mp hv]; exact List.mem_cons_self ..

/-- Mapping a vertex list along `f : V → W` maps `cycleArcs` pairwise by `Prod.map f f`. -/
theorem cycleArcs_map (f : V → W) (C : List V) :
    cycleArcs (C.map f) = (cycleArcs C).map (Prod.map f f) := by
  cases C with
  | nil => rfl
  | cons v vs =>
    simp only [cycleArcs_cons, ← List.zip_map, List.map_cons, List.map_append, List.map_nil]

/-- Every arc in `cycleArcs C` of a directed cycle `C` in `D` is an arc of `D`. -/
theorem isDirectedCycle_adj_of_mem_cycleArcs {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {p : V × V} (hp : p ∈ cycleArcs C) : D.Adj p.1 p.2 := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons v vs =>
    simp only [cycleArcs_cons] at hp
    obtain ⟨i, hi, hp_eq⟩ := List.getElem_of_mem hp
    rw [List.length_zip, List.length_cons, List.length_append, List.length_singleton,
      min_self] at hi
    rw [List.getElem_zip] at hp_eq
    subst hp_eq
    dsimp only
    by_cases hlt : i + 1 < (v :: vs).length
    · have hget : (vs ++ [v])[i]'(by simp; omega) = (v :: vs)[i + 1]'hlt := by
        rw [List.getElem_append_left (by simp at hlt; omega), List.getElem_cons_succ]
      rw [hget]
      exact List.isChain_iff_getElem.mp hC.isChain i hlt
    · have hi_eq : i = vs.length := by simp at hi hlt; omega
      have h1 : (v :: vs)[i]'(by simp; omega) = (v :: vs).getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1
      have h2 : (vs ++ [v])[i]'(by simp; omega) = (v :: vs).head hC.ne_nil := by
        rw [List.getElem_append_right (by omega)]
        simp [hi_eq]
      rw [h1, h2]
      exact hC.adj_getLast_head

/-- Every arc `(u, v) ∈ cycleArcs C` of a directed cycle in a loopless digraph has `u ≠ v`. -/
theorem isDirectedCycle_ne_of_mem_cycleArcs {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {p : V × V} (hp : p ∈ cycleArcs C) : p.1 ≠ p.2 :=
  hloop.ne_of_adj (isDirectedCycle_adj_of_mem_cycleArcs hC hp)

end CycleArcs

section ZeroSumCycles

variable {V W Γ : Type*}

/-- The total weight of the directed arcs along a vertex list `C` under an arc-labeling
`w : V → V → Γ`. -/
def cycleArcSum [AddCommMonoid Γ] (w : V → V → Γ) (C : List V) : Γ :=
  ((cycleArcs C).map fun p ↦ w p.1 p.2).sum

/-- Definitional unfolding of `cycleArcSum`. -/
lemma cycleArcSum_def [AddCommMonoid Γ] (w : V → V → Γ) (C : List V) :
    cycleArcSum w C = ((cycleArcs C).map fun p ↦ w p.1 p.2).sum := rfl

/-- The arc sum of the empty list is `0`. -/
@[simp, grind =] lemma cycleArcSum_nil [AddCommMonoid Γ] (w : V → V → Γ) :
    cycleArcSum w [] = 0 := rfl

/-- Explicit arc-sum formula on a nonempty vertex list `v :: vs`. -/
lemma cycleArcSum_cons [AddCommMonoid Γ] (w : V → V → Γ) (v : V) (vs : List V) :
    cycleArcSum w (v :: vs) = (((v :: vs).zip (vs ++ [v])).map fun p ↦ w p.1 p.2).sum := rfl

/-- The arc sum of a 2-vertex list `[u, v]` is `w u v + w v u`. -/
@[simp, grind =] theorem cycleArcSum_pair [AddCommMonoid Γ] (w : V → V → Γ) (u v : V) :
    cycleArcSum w [u, v] = w u v + w v u := by
  simp [cycleArcSum_def]

/-- Pulling back an arc-labeling along `f : V → W` preserves `cycleArcSum`. -/
theorem cycleArcSum_map [AddCommMonoid Γ] (w : W → W → Γ) (f : V → W) (C : List V) :
    cycleArcSum w (C.map f) = cycleArcSum (fun x y ↦ w (f x) (f y)) C := by
  rw [cycleArcSum_def, cycleArcs_map, List.map_map, cycleArcSum_def]
  rfl

private lemma sum_map_add_sub [AddCommGroup Γ] {α : Type*} (L : List α) (f g h : α → Γ) :
    (L.map fun x ↦ f x + g x - h x).sum =
      (L.map g).sum + (L.map f).sum - (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

/-- **Telescoping triangle-difference identity.** For any vertex `u : V` and any vertex list `C`
with arc-labeling `w : V → V → Γ` in an abelian group, the arc sum along `C` equals the sum of
`w u v₁ + w v₁ v₂ - w u v₂` over all arcs `(v₁, v₂) ∈ cycleArcs C`. -/
theorem cycleArcSum_eq_sum_triangle_diff [AddCommGroup Γ] (w : V → V → Γ) (u : V) (C : List V) :
    cycleArcSum w C = ((cycleArcs C).map fun p ↦ w u p.1 + w p.1 p.2 - w u p.2).sum := by
  cases C with
  | nil => simp
  | cons v vs =>
    rw [cycleArcSum_cons, cycleArcs_cons,
      sum_map_add_sub ((v :: vs).zip (vs ++ [v]))
        (fun p ↦ w u p.1) (fun p ↦ w p.1 p.2) (fun p ↦ w u p.2)]
    have hlen : (v :: vs).length = (vs ++ [v]).length := by simp
    have h1 : (((v :: vs).zip (vs ++ [v])).map fun p ↦ w u p.1) = (v :: vs).map (w u) := by
      have := congrArg (List.map (w u)) (List.map_fst_zip (l₁ := v :: vs) (l₂ := vs ++ [v]) hlen.le)
      simpa [List.map_map, Function.comp_def] using this
    have h2 : (((v :: vs).zip (vs ++ [v])).map fun p ↦ w u p.2) = (vs ++ [v]).map (w u) := by
      have := congrArg (List.map (w u)) (List.map_snd_zip (l₁ := v :: vs) (l₂ := vs ++ [v]) hlen.ge)
      simpa [List.map_map, Function.comp_def] using this
    rw [h1, h2]
    have hsum : ((v :: vs).map (w u)).sum = ((vs ++ [v]).map (w u)).sum := by
      simp [add_comm]
    rw [hsum, add_sub_cancel_right]

/-- A vertex list `C` is a *zero-sum cycle* in `(D, w)` if it is a directed cycle in `D` whose
arc-label sum equals `0`. -/
def IsZeroSumCycle [AddCommMonoid Γ] (D : Digraph V) (w : V → V → Γ) (C : List V) : Prop :=
  D.IsDirectedCycle C ∧ cycleArcSum w C = 0

/-- Definitional unfolding of `IsZeroSumCycle`. -/
lemma isZeroSumCycle_def [AddCommMonoid Γ] (D : Digraph V) (w : V → V → Γ) (C : List V) :
    IsZeroSumCycle D w C = (D.IsDirectedCycle C ∧ cycleArcSum w C = 0) := rfl

/-- Characterization of `IsZeroSumCycle`. -/
@[simp, grind =] theorem isZeroSumCycle_iff [AddCommMonoid Γ] {D : Digraph V} {w : V → V → Γ}
    {C : List V} : IsZeroSumCycle D w C ↔ D.IsDirectedCycle C ∧ cycleArcSum w C = 0 := .rfl

/-- A distinct vertex pair `[u, v]` forms a zero-sum 2-cycle in `(⊤ : Digraph V).loopless` if and
only if `w u v + w v u = 0`. -/
theorem isZeroSumCycle_loopless_top_pair [AddCommMonoid Γ] {w : V → V → Γ} {u v : V}
    (huv : u ≠ v) :
    IsZeroSumCycle (⊤ : Digraph V).loopless w [u, v] ↔ w u v + w v u = 0 := by
  rw [isZeroSumCycle_iff, isDirectedCycle_loopless_top_iff, cycleArcSum_pair]
  simp [huv]

/-- A digraph `D` with arc-labeling `w` *has a zero-sum cycle* if there exists a zero-sum cycle
`C` in `(D, w)`. -/
def HasZeroSumCycle [AddCommMonoid Γ] (D : Digraph V) (w : V → V → Γ) : Prop :=
  ∃ C : List V, IsZeroSumCycle D w C

/-- Definitional unfolding of `HasZeroSumCycle`. -/
lemma hasZeroSumCycle_def [AddCommMonoid Γ] (D : Digraph V) (w : V → V → Γ) :
    HasZeroSumCycle D w = ∃ C : List V, IsZeroSumCycle D w C := rfl

/-- Characterization of `HasZeroSumCycle`. -/
@[simp, grind =] theorem hasZeroSumCycle_iff [AddCommMonoid Γ] {D : Digraph V} {w : V → V → Γ} :
    HasZeroSumCycle D w ↔ ∃ C : List V, IsZeroSumCycle D w C := .rfl

/-- Pushing a zero-sum cycle forward along an injection `f : V → W` in loopless complete
digraphs. -/
theorem hasZeroSumCycle_loopless_top_of_injective [AddCommMonoid Γ] {f : V → W}
    (hf : Function.Injective f) {w : W → W → Γ}
    (h : HasZeroSumCycle (⊤ : Digraph V).loopless fun x y ↦ w (f x) (f y)) :
    HasZeroSumCycle (⊤ : Digraph W).loopless w := by
  obtain ⟨C, hC, hsum⟩ := h
  rw [isDirectedCycle_loopless_top_iff] at hC
  refine ⟨C.map f, isDirectedCycle_loopless_top_iff.mpr ⟨by simpa using hC.1, hC.2.map hf⟩, ?_⟩
  rwa [cycleArcSum_map]

/-- Equivalence invariance of `HasZeroSumCycle` on loopless complete digraphs. -/
theorem hasZeroSumCycle_of_equiv [AddCommMonoid Γ] (e : V ≃ W) (w : W → W → Γ) :
    HasZeroSumCycle (⊤ : Digraph W).loopless w ↔
      HasZeroSumCycle (⊤ : Digraph V).loopless fun x y ↦ w (e x) (e y) := by
  refine ⟨fun h ↦ ?_, hasZeroSumCycle_loopless_top_of_injective e.injective⟩
  have h' :=
    hasZeroSumCycle_loopless_top_of_injective e.symm.injective (w := fun x y ↦ w (e x) (e y))
  have hfn : (fun x y : W ↦ w (e (e.symm x)) (e (e.symm y))) = w := by
    funext x y; simp
  exact h' (hfn.symm ▸ h)

/-- Monotonicity of `HasZeroSumCycle` in the order of the loopless complete digraph on `Fin n`. -/
theorem hasZeroSumCycle_of_le [AddCommMonoid Γ] {n m : ℕ} (hnm : n ≤ m) {w : Fin m → Fin m → Γ}
    (h : HasZeroSumCycle (⊤ : Digraph (Fin n)).loopless
      fun x y ↦ w (Fin.castLE hnm x) (Fin.castLE hnm y)) :
    HasZeroSumCycle (⊤ : Digraph (Fin m)).loopless w :=
  hasZeroSumCycle_loopless_top_of_injective (Fin.castLE_injective hnm) h

end ZeroSumCycles

section ShortcutCycles

variable {V Γ : Type*}

private def pathArcSum [AddCommMonoid Γ] (w : V → V → Γ) (P : List V) : Γ :=
  ((P.zip P.tail).map fun p ↦ w p.1 p.2).sum

private lemma pathArcSum_pair [AddCommMonoid Γ] (w : V → V → Γ) (x z : V) :
    pathArcSum w [x, z] = w x z := by
  simp [pathArcSum]

private lemma pathArcSum_triple [AddCommMonoid Γ] (w : V → V → Γ) (x y z : V) :
    pathArcSum w [x, y, z] = w x y + w y z := by
  simp [pathArcSum]

private lemma pathArcSum_cons_cons [AddCommMonoid Γ] (w : V → V → Γ) (a b : V) (t : List V) :
    pathArcSum w (a :: b :: t) = w a b + pathArcSum w (b :: t) := by
  simp [pathArcSum]

private lemma pathArcSum_append [AddCommMonoid Γ] (w : V → V → Γ) {P Q : List V}
    (hP : P ≠ []) (hQ : Q ≠ []) :
    pathArcSum w (P ++ Q) = pathArcSum w P + w (P.getLast hP) (Q.head hQ) + pathArcSum w Q := by
  induction P with
  | nil => exact absurd rfl hP
  | cons a t ih =>
    cases t with
    | nil =>
      cases Q with
      | nil => exact absurd rfl hQ
      | cons q qs =>
        simp [pathArcSum]
    | cons b t' =>
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, pathArcSum_cons_cons, List.getLast_cons hne]
      rw [← List.cons_append, ih hne, add_assoc, add_assoc, add_assoc]

private def closedPathSum [AddCommMonoid Γ] (w : V → V → Γ) (P : List V) (v₀ : V) : Γ :=
  if h : P = [] then 0 else pathArcSum w P + w (P.getLast h) v₀

private lemma headD_eq_head {l : List V} (h : l ≠ []) (d : V) : l.headD d = l.head h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

private lemma cycleArcSum_eq_closedPathSum [AddCommMonoid Γ] (w : V → V → Γ) {C : List V}
    (hC : C ≠ []) : cycleArcSum w C = closedPathSum w C (C.head hC) := by
  cases C with
  | nil => exact absurd rfl hC
  | cons v vs =>
    simp only [cycleArcSum_cons, closedPathSum, List.cons_ne_nil, ↓reduceDIte, List.head_cons,
      pathArcSum, List.tail_cons]
    have hsplit : ∀ (v v₀ : V), (v :: vs).zip (vs ++ [v₀]) =
        (v :: vs).zip vs ++ [((v :: vs).getLast (List.cons_ne_nil v vs), v₀)] := by
      clear hC
      induction vs with
      | nil => intro _ _; simp
      | cons b bs ih =>
        intro v v₀
        simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons (List.cons_ne_nil b bs)]
        rw [ih b v₀]
    rw [hsplit v v, List.map_append, List.sum_append]
    simp

private lemma closedPathSum_append [AddCommMonoid Γ] (w : V → V → Γ) {P : List V} (hP : P ≠ [])
    (Q : List V) (v₀ : V) :
    closedPathSum w (P ++ Q) v₀ =
      pathArcSum w P + w (P.getLast hP) (Q.headD v₀) + closedPathSum w Q v₀ := by
  cases Q with
  | nil =>
    simp [closedPathSum, hP]
  | cons q qs =>
    have hPQ : P ++ q :: qs ≠ [] := List.append_ne_nil_of_left_ne_nil hP _
    have hQ : q :: qs ≠ [] := List.cons_ne_nil _ _
    simp only [closedPathSum, hPQ, hQ, ↓reduceDIte, List.headD_cons]
    rw [pathArcSum_append w hP hQ, List.head_cons, List.getLast_append_of_ne_nil _ hQ]
    abel_nf

/-- The base cycle `[x₁, z₁, ..., xₖ, zₖ]` built from a list of vertex triples `(xᵢ, yᵢ, zᵢ)`. -/
def baseCycle (L : List (V × V × V)) : List V :=
  L.flatMap fun t ↦ [t.1, t.2.2]

/-- Definitional unfolding of `baseCycle`. -/
lemma baseCycle_def (L : List (V × V × V)) : baseCycle L = L.flatMap fun t ↦ [t.1, t.2.2] := rfl

/-- The base cycle of the empty list of triples is empty. -/
@[simp, grind =] lemma baseCycle_nil : baseCycle ([] : List (V × V × V)) = [] := rfl

/-- The base cycle of `(x, y, z) :: L` prepends `[x, z]` to `baseCycle L`. -/
@[simp, grind =] lemma baseCycle_cons (t : V × V × V) (L : List (V × V × V)) :
    baseCycle (t :: L) = t.1 :: t.2.2 :: baseCycle L := rfl

/-- Membership characterization of `baseCycle`. -/
theorem mem_baseCycle_iff {L : List (V × V × V)} {v : V} :
    v ∈ baseCycle L ↔ ∃ t ∈ L, v = t.1 ∨ v = t.2.2 := by
  simp [baseCycle_def]

/-- The shortcut cycle obtained from `baseCycle L` by replacing the arc `(xᵢ, zᵢ)` with the
length-2 segment `(xᵢ, yᵢ, zᵢ)` whenever `b i = true`. -/
def shortcutCycle (L : List (V × V × V)) (b : Fin L.length → Bool) : List V :=
  (List.finRange L.length).flatMap fun i ↦
    if b i then [(L[i]).1, (L[i]).2.1, (L[i]).2.2] else [(L[i]).1, (L[i]).2.2]

/-- Definitional unfolding of `shortcutCycle`. -/
lemma shortcutCycle_def (L : List (V × V × V)) (b : Fin L.length → Bool) :
    shortcutCycle L b =
      (List.finRange L.length).flatMap fun i ↦
        if b i then [(L[i]).1, (L[i]).2.1, (L[i]).2.2] else [(L[i]).1, (L[i]).2.2] := rfl

/-- Choosing `false` at every triple recovers `baseCycle L`. -/
@[simp] theorem shortcutCycle_false (L : List (V × V × V)) :
    shortcutCycle L (fun _ ↦ false) = baseCycle L := by
  simp only [shortcutCycle_def, Bool.false_eq_true, ↓reduceIte, baseCycle_def]
  conv_rhs => rw [← List.map_getElem_finRange (l := L)]
  rw [List.flatMap_map]
  rfl

private def shortcutCycleAux (L : List ((V × V × V) × Bool)) : List V :=
  L.flatMap fun p ↦ if p.2 then [p.1.1, p.1.2.1, p.1.2.2] else [p.1.1, p.1.2.2]

private lemma shortcutCycle_eq_aux (L : List (V × V × V)) (b : Fin L.length → Bool) :
    shortcutCycle L b = shortcutCycleAux ((List.finRange L.length).map fun i ↦ (L[i], b i)) := by
  simp [shortcutCycle_def, shortcutCycleAux, List.flatMap_map]

private lemma shortcutCycleAux_headD (L : List ((V × V × V) × Bool)) (v₀ : V) :
    (shortcutCycleAux L).headD v₀ = match L with | [] => v₀ | p :: _ => p.1.1 := by
  cases L with
  | nil => rfl
  | cons p ps =>
    cases p with
    | mk t b => cases b <;> rfl

private lemma shortcutCycleAux_sublist (L : List ((V × V × V) × Bool)) :
    List.Sublist (shortcutCycleAux L) (L.flatMap fun p ↦ [p.1.1, p.1.2.1, p.1.2.2]) := by
  induction L with
  | nil => exact .slnil
  | cons p ps ih =>
    simp only [shortcutCycleAux, List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    cases p.2
    · exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ .slnil))
    · exact List.Sublist.refl _

private lemma closedPathSum_shortcutCycleAux [AddCommGroup Γ] (w : V → V → Γ)
    (L : List ((V × V × V) × Bool)) (v₀ : V) :
    closedPathSum w (shortcutCycleAux L) v₀ =
      closedPathSum w (baseCycle (L.map Prod.fst)) v₀ +
        (L.map fun p ↦ if p.2 then w p.1.1 p.1.2.1 + w p.1.2.1 p.1.2.2 - w p.1.1 p.1.2.2 else 0).sum
      := by
  induction L with
  | nil => simp [shortcutCycleAux, closedPathSum]
  | cons p ps ih =>
    rcases p with ⟨⟨x, y, z⟩, b⟩
    have hbase_eq : baseCycle (ps.map Prod.fst) =
        shortcutCycleAux (ps.map fun q ↦ (q.1, false)) := by
      simp [baseCycle_def, shortcutCycleAux, List.flatMap_map]
    have hhead : (shortcutCycleAux ps).headD v₀ = (baseCycle (ps.map Prod.fst)).headD v₀ := by
      rw [hbase_eq, shortcutCycleAux_headD, shortcutCycleAux_headD]
      cases ps <;> rfl
    have hP_ne : (if b then [x, y, z] else [x, z]) ≠ [] := by cases b <;> simp
    have hB_ne : ([x, z] : List V) ≠ [] := by simp
    have hL_eq : shortcutCycleAux (((x, y, z), b) :: ps) =
        (if b then [x, y, z] else [x, z]) ++ shortcutCycleAux ps := rfl
    have hR_eq : baseCycle ((((x, y, z), b) :: ps).map Prod.fst) =
        [x, z] ++ baseCycle (ps.map Prod.fst) := rfl
    rw [hL_eq, hR_eq, closedPathSum_append w hP_ne, closedPathSum_append w hB_ne, ih, hhead]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, zero_add]
      abel
    · simp only [↓reduceIte, List.map_cons, List.sum_cons, pathArcSum_triple, pathArcSum_pair,
        List.getLast_cons_cons, List.getLast_singleton]
      abel

/-- Every vertex appearing in `shortcutCycle L b` belongs to the flattened triple list of `L`. -/
theorem mem_shortcutCycle_subset (L : List (V × V × V)) (b : Fin L.length → Bool) :
    shortcutCycle L b ⊆ L.flatMap fun t ↦ [t.1, t.2.1, t.2.2] := by
  have hsub := shortcutCycleAux_sublist ((List.finRange L.length).map fun i ↦ (L[i], b i))
  rw [← shortcutCycle_eq_aux, List.flatMap_map] at hsub
  have hflat : ((List.finRange L.length).flatMap fun i ↦ [(L[i]).1, (L[i]).2.1, (L[i]).2.2]) =
      L.flatMap fun t ↦ [t.1, t.2.1, t.2.2] := by
    conv_rhs => rw [← List.map_getElem_finRange (l := L)]
    rw [List.flatMap_map]
    rfl
  rw [hflat] at hsub
  exact hsub.subset

/-- If `L` is a nonempty list of triples whose vertices are pairwise distinct, then
`shortcutCycle L b` is a directed cycle in `(⊤ : Digraph V).loopless` for every choice `b`. -/
theorem isDirectedCycle_shortcutCycle {L : List (V × V × V)} (hL : L ≠ [])
    (hnd : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup) (b : Fin L.length → Bool) :
    (⊤ : Digraph V).loopless.IsDirectedCycle (shortcutCycle L b) := by
  rw [isDirectedCycle_loopless_top_iff]
  constructor
  · have hpos : 0 < L.length := List.length_pos_iff.mpr hL
    let i₀ : Fin L.length := ⟨0, hpos⟩
    have hmem : i₀ ∈ List.finRange L.length := List.mem_finRange i₀
    rw [shortcutCycle_def, List.length_flatMap]
    have hle : (if b i₀ then [(L[i₀]).1, (L[i₀]).2.1, (L[i₀]).2.2]
        else [(L[i₀]).1, (L[i₀]).2.2]).length ≤
        ((List.finRange L.length).map fun i ↦
          (if b i then [(L[i]).1, (L[i]).2.1, (L[i]).2.2] else [(L[i]).1, (L[i]).2.2]).length).sum
        := List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have h2 : 2 ≤ (if b i₀ then [(L[i₀]).1, (L[i₀]).2.1, (L[i₀]).2.2]
        else [(L[i₀]).1, (L[i₀]).2.2]).length := by cases b i₀ <;> simp
    exact h2.trans hle
  · have hsub := shortcutCycleAux_sublist ((List.finRange L.length).map fun i ↦ (L[i], b i))
    rw [← shortcutCycle_eq_aux, List.flatMap_map] at hsub
    have hflat : ((List.finRange L.length).flatMap fun i ↦ [(L[i]).1, (L[i]).2.1, (L[i]).2.2]) =
        L.flatMap fun t ↦ [t.1, t.2.1, t.2.2] := by
      conv_rhs => rw [← List.map_getElem_finRange (l := L)]
      rw [List.flatMap_map]
      rfl
    exact hnd.sublist (hflat ▸ hsub)

/-- Arc-sum shift formula for `shortcutCycle`: toggling triple `i` adds
`w xᵢ yᵢ + w yᵢ zᵢ - w xᵢ zᵢ` to `cycleArcSum w (baseCycle L)`. -/
theorem cycleArcSum_shortcutCycle [AddCommGroup Γ] (w : V → V → Γ) {L : List (V × V × V)}
    (hL : L ≠ []) (b : Fin L.length → Bool) :
    cycleArcSum w (shortcutCycle L b) =
      cycleArcSum w (baseCycle L) +
        ∑ i : Fin L.length,
          if b i then w (L[i]).1 (L[i]).2.1 + w (L[i]).2.1 (L[i]).2.2 - w (L[i]).1 (L[i]).2.2
          else 0 := by
  let L' : List ((V × V × V) × Bool) := (List.finRange L.length).map fun i ↦ (L[i], b i)
  have hfst : L'.map Prod.fst = L := by
    simp only [L', List.map_map, Function.comp_def]
    exact List.map_getElem_finRange L
  have hsc_ne : shortcutCycle L b ≠ [] := by
    intro hnil
    have hpos : 0 < L.length := List.length_pos_iff.mpr hL
    have hlen := congrArg List.length hnil
    rw [shortcutCycle_def, List.length_flatMap, List.length_nil] at hlen
    have hle := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun i : Fin L.length ↦
        (if b i then [(L[i]).1, (L[i]).2.1, (L[i]).2.2] else [(L[i]).1, (L[i]).2.2]).length)
      (List.mem_finRange ⟨0, hpos⟩))
    rw [hlen] at hle
    cases hb : b ⟨0, hpos⟩ <;> simp [hb] at hle
  have hbase_ne : baseCycle L ≠ [] := by
    cases L with
    | nil => exact absurd rfl hL
    | cons t ts => simp
  have hhead_eq : (shortcutCycle L b).head hsc_ne = (baseCycle L).head hbase_ne := by
    have h0 : 0 < L.length := List.length_pos_iff.mpr hL
    have h1 := shortcutCycleAux_headD L' ((baseCycle L).head hbase_ne)
    rw [← shortcutCycle_eq_aux, headD_eq_head hsc_ne] at h1
    cases hL' : L' with
    | nil =>
      have : L = [] := by rw [← hfst, hL']; rfl
      exact absurd this hL
    | cons p ps =>
      rw [hL'] at h1
      dsimp only at h1
      have hp1 : p.1 = L[0]'h0 := by
        have := congrArg (fun l ↦ l[0]?) hfst
        rw [hL'] at this
        simpa [List.getElem?_eq_getElem h0] using this
      have hbase_hd : (baseCycle L).head hbase_ne = (L[0]'h0).1 := by
        cases L with
        | nil => exact absurd rfl hL
        | cons t ts => rfl
      rw [h1, hp1, hbase_hd]
  rw [cycleArcSum_eq_closedPathSum w hsc_ne, cycleArcSum_eq_closedPathSum w hbase_ne, hhead_eq,
    shortcutCycle_eq_aux, closedPathSum_shortcutCycleAux, hfst]
  congr 1
  simp only [List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def]

end ShortcutCycles

section ZeroSumCycleNum

variable {Γ : Type*}

/-- The zero-sum cycle Ramsey number `n(Γ)` of an additive abelian group `Γ`: the smallest positive
integer `n` such that every `Γ`-arc-labeling of the loopless complete digraph on `Fin n` contains
a directed cycle whose arc-labels sum to `0`. -/
noncomputable def zeroSumCycleNum (Γ : Type*) [AddCommGroup Γ] : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ w : Fin n → Fin n → Γ, HasZeroSumCycle (⊤ : Digraph (Fin n)).loopless w}

/-- Definitional unfolding of `zeroSumCycleNum`. -/
lemma zeroSumCycleNum_def (Γ : Type*) [AddCommGroup Γ] :
    zeroSumCycleNum Γ =
      sInf {n : ℕ | 0 < n ∧
        ∀ w : Fin n → Fin n → Γ, HasZeroSumCycle (⊤ : Digraph (Fin n)).loopless w} := rfl

private lemma closedPathSum_altPairs [AddCommGroup Γ] {N : ℕ} (w : Fin N → Fin N → Γ)
    (a b : Γ) (L : List (Fin N × Fin N)) (v₀ : Fin N)
    (h1 : ∀ p ∈ L, w p.1 p.2 = a)
    (h2 : L.IsChain (fun p q ↦ w p.2 q.1 = b))
    (hlast : ∀ h : L ≠ [], w (L.getLast h).2 v₀ = b) :
    closedPathSum w (L.flatMap fun p ↦ [p.1, p.2]) v₀ = L.length • (a + b) := by
  induction L with
  | nil => simp [closedPathSum]
  | cons p ps ih =>
    have hP_ne : ([p.1, p.2] : List (Fin N)) ≠ [] := by simp
    have hstep : closedPathSum w ([p.1, p.2] ++ ps.flatMap fun q ↦ [q.1, q.2]) v₀ =
        pathArcSum w [p.1, p.2] + w p.2 ((ps.flatMap fun q ↦ [q.1, q.2]).headD v₀) +
          closedPathSum w (ps.flatMap fun q ↦ [q.1, q.2]) v₀ :=
      closedPathSum_append w hP_ne (ps.flatMap fun q ↦ [q.1, q.2]) v₀
    change closedPathSum w ([p.1, p.2] ++ ps.flatMap fun q ↦ [q.1, q.2]) v₀ = _
    rw [hstep, pathArcSum_pair, h1 p (List.mem_cons_self ..)]
    cases ps with
    | nil =>
      simp only [List.flatMap_nil, List.headD_nil, closedPathSum, ↓reduceDIte, add_zero,
        List.length_singleton, one_smul]
      have hl := hlast (List.cons_ne_nil p [])
      simp only [List.getLast_singleton] at hl
      rw [hl]
    | cons q qs =>
      have hchain_pq : w p.2 q.1 = b ∧ (q :: qs).IsChain (fun r s ↦ w r.2 s.1 = b) := by
        simpa [List.isChain_cons_cons] using h2
      have htail := ih (fun r hr ↦ h1 r (List.mem_cons_of_mem p hr)) hchain_pq.2
        (fun hne ↦ by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil p (q :: qs)))
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.headD_cons] at htail ⊢
      rw [hchain_pq.1, htail]
      change a + b + (q :: qs).length • (a + b) = ((q :: qs).length + 1) • (a + b)
      rw [add_smul, one_smul, add_comm]

/-- Every finite additive abelian group `Γ` has a finite threshold `n > 0` forcing a zero-sum
directed cycle in every `Γ`-arc-labeled loopless complete digraph on `Fin n`. -/
theorem exists_hasZeroSumCycle_of_finite (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    ∃ n : ℕ, 0 < n ∧
      ∀ w : Fin n → Fin n → Γ, HasZeroSumCycle (⊤ : Digraph (Fin n)).loopless w := by
  classical
  cases nonempty_fintype Γ
  set k : ℕ := Fintype.card Γ
  have hk : 1 ≤ k := Fintype.card_pos
  set N : ℕ := SimpleGraph.multicolorCliqueRamsey (fun _ : Γ × Γ ↦ 2 * k)
  have hramsey := SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Γ × Γ ↦ 2 * k)
  have hNpos : 0 < N := by
    obtain ⟨_, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hramsey
      (fun _ ↦ ((0 : Γ), (0 : Γ)))
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega
  refine ⟨N, hNpos, fun w ↦ ?_⟩
  let col : SimpleGraph.TopEdgeLabeling (Fin N) (Γ × Γ) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ if x < y then (w x y, w y x) else (w y x, w x y))
      (fun x y hxy ↦ by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hgt, not_lt.mpr hgt.le])
  obtain ⟨⟨a, b⟩, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hramsey col
  let S : Finset (Fin N) := Finset.univ.image f.toHom
  have hScard : #S = 2 * k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  let u : Fin (2 * k) ↪o Fin N := S.orderEmbOfFin hScard
  have hu_mem : ∀ i : Fin (2 * k), u i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hScard i
  have hu_col : ∀ i j : Fin (2 * k), i < j → w (u i) (u j) = a ∧ w (u j) (u i) = b := by
    intro i j hij
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hu_mem i)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (hu_mem j)
    have hxy : x ≠ y := fun heq ↦ ne_of_lt hij (u.injective (hx.symm.trans (heq ▸ hy)))
    have hadj := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin (2 * k))).Adj x y from hxy)
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
    have hget := hadj.2
    simp only [col, SimpleGraph.EdgeLabeling.get_mk] at hget
    rw [hx, hy] at hget
    have hult : u i < u j := u.strictMono hij
    simp only [hult, ↓reduceIte, Prod.mk.injEq] at hget
    exact hget
  let L : List (Fin N × Fin N) :=
    (List.finRange k).map fun i ↦ (u ⟨i.1, by omega⟩, u ⟨i.1 + k, by omega⟩)
  let C : List (Fin N) := L.flatMap fun p ↦ [p.1, p.2]
  have hLlen : L.length = k := by simp [L]
  have hflat_len :
      ∀ M : List (Fin N × Fin N), (M.flatMap fun p ↦ [p.1, p.2]).length = 2 * M.length := by
    intro M
    induction M with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  have hClen : C.length = 2 * k := by rw [hflat_len L, hLlen]
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  let g : Fin (2 * k) → Fin (2 * k) := fun i ↦
    if _ : i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩ else ⟨i.1 / 2 + k, by omega⟩
  have hCeq : C = (List.finRange (2 * k)).map (u ∘ g) := by
    apply List.ext_getElem (by simp [hClen])
    intro m hm1 hm2
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
    have hm_div : m / 2 < k := by rw [List.length_map, List.length_finRange] at hm2; omega
    have hflat_get : ∀ (M : List (Fin N × Fin N)) (t : ℕ)
        (ht : t < (M.flatMap fun p ↦ [p.1, p.2]).length),
        (M.flatMap fun p ↦ [p.1, p.2])[t]'ht =
          if t % 2 = 0 then (M[t / 2]'(by rw [hflat_len] at ht; omega)).1
          else (M[t / 2]'(by rw [hflat_len] at ht; omega)).2 := by
      intro M
      induction M with
      | nil => intro t ht; simp at ht
      | cons p ps ih =>
        intro t ht
        rcases t with _ | _ | t'
        · simp
        · simp
        · have ht' : t' < (ps.flatMap fun q ↦ [q.1, q.2]).length := by
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.length_cons] at ht
            omega
          have hmod : (t' + 2) % 2 = t' % 2 := by omega
          have hdiv : (t' + 2) / 2 = t' / 2 + 1 := by omega
          simpa [hmod, hdiv] using ih t' ht'
    rw [hflat_get L m hm1]
    simp only [L, List.getElem_map, List.getElem_finRange, g, Fin.val_cast]
    split_ifs <;> rfl
  have hCnd : C.Nodup := by
    rw [hCeq]
    refine List.Nodup.map (u.injective.comp ?_) (List.nodup_finRange (2 * k))
    intro x y hxy
    dsimp only [g] at hxy
    split_ifs at hxy with hx hy hy <;>
      (have hv := congrArg Fin.val hxy; dsimp only at hv; exact Fin.ext (by omega))
  have hCcyc : (⊤ : Digraph (Fin N)).loopless.IsDirectedCycle C :=
    isDirectedCycle_loopless_top_iff.mpr ⟨by omega, hCnd⟩
  refine ⟨C, hCcyc, ?_⟩
  rw [cycleArcSum_eq_closedPathSum w hCne]
  have hChd : C.head hCne = u ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    simp [hCeq, g]
  rw [hChd]
  have hsum : closedPathSum w C (u ⟨0, by omega⟩) = L.length • (a + b) := by
    apply closedPathSum_altPairs w a b L (u ⟨0, by omega⟩)
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact (hu_col ⟨i.1, by omega⟩ ⟨i.1 + k, by omega⟩ (by simp [Fin.lt_def]; omega)).1
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [L, List.getElem_map, List.getElem_finRange]
      have hi' : i + 1 < k := by simpa [hLlen] using hi
      exact (hu_col ⟨i + 1, by omega⟩ ⟨i + k, by omega⟩ (by simp [Fin.lt_def]; omega)).2
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [L, List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
      exact (hu_col ⟨0, by omega⟩ ⟨k - 1 + k, by omega⟩ (by simp [Fin.lt_def]; omega)).2
  rw [hsum, hLlen]
  exact card_nsmul_eq_zero

/-- Every finite abelian group `Γ` satisfies `2 ≤ zeroSumCycleNum Γ` (since the loopless complete
digraph on `1` vertex contains no directed cycles). -/
theorem two_le_zeroSumCycleNum (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    2 ≤ zeroSumCycleNum Γ := by
  rw [zeroSumCycleNum_def]
  refine le_csInf (exists_hasZeroSumCycle_of_finite Γ) ?_
  rintro n ⟨hnpos, hall⟩
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  obtain ⟨C, hC, -⟩ := hall (fun _ _ ↦ 0)
  rw [isDirectedCycle_loopless_top_iff] at hC
  have hcard : C.length ≤ Fintype.card (Fin 1) := hC.2.length_le_card
  simp only [Fintype.card_fin] at hcard
  omega

/-- For every finite abelian group `Γ`, `0 < zeroSumCycleNum Γ`. -/
theorem zeroSumCycleNum_pos (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    0 < zeroSumCycleNum Γ :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_zeroSumCycleNum Γ)

/-- Any `Γ`-arc-labeling of the loopless complete digraph on `Fin n` with `zeroSumCycleNum Γ ≤ n`
contains a zero-sum cycle. -/
theorem hasZeroSumCycle_of_zeroSumCycleNum_le [AddCommGroup Γ] [Finite Γ] {n : ℕ}
    (hn : zeroSumCycleNum Γ ≤ n) (w : Fin n → Fin n → Γ) :
    HasZeroSumCycle (⊤ : Digraph (Fin n)).loopless w := by
  have hne : {m : ℕ | 0 < m ∧
      ∀ w : Fin m → Fin m → Γ, HasZeroSumCycle (⊤ : Digraph (Fin m)).loopless w}.Nonempty :=
    exists_hasZeroSumCycle_of_finite Γ
  have hmem := Nat.sInf_mem hne
  exact hasZeroSumCycle_of_le hn (hmem.2 fun x y ↦ w (Fin.castLE hn x) (Fin.castLE hn y))

/-- Upper-bound characterization of `zeroSumCycleNum Γ`. -/
theorem zeroSumCycleNum_le [AddCommGroup Γ] {n : ℕ} (hn : 0 < n)
    (h : ∀ w : Fin n → Fin n → Γ, HasZeroSumCycle (⊤ : Digraph (Fin n)).loopless w) :
    zeroSumCycleNum Γ ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

/-- Upper-bound characterization of `zeroSumCycleNum Γ` stated over any finite vertex type `V`. -/
theorem zeroSumCycleNum_le_of_forall_fintype [AddCommGroup Γ] {V : Type*} [Fintype V]
    (hV : 0 < Fintype.card V)
    (h : ∀ w : V → V → Γ, HasZeroSumCycle (⊤ : Digraph V).loopless w) :
    zeroSumCycleNum Γ ≤ Fintype.card V := by
  refine zeroSumCycleNum_le hV fun w ↦ ?_
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  exact (hasZeroSumCycle_of_equiv e (fun x y ↦ w (e.symm x) (e.symm y))).mp
    (h fun x y ↦ w (e.symm x) (e.symm y)) |> fun hcyc ↦ by
      simpa using hcyc

/-- Every `Γ`-arc-labeled loopless complete digraph on a finite vertex type `V` with
`zeroSumCycleNum Γ ≤ Fintype.card V` contains a zero-sum cycle. -/
theorem hasZeroSumCycle_of_card_ge [AddCommGroup Γ] [Finite Γ] {V : Type*} [Fintype V]
    (hV : zeroSumCycleNum Γ ≤ Fintype.card V) (w : V → V → Γ) :
    HasZeroSumCycle (⊤ : Digraph V).loopless w := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  exact (hasZeroSumCycle_of_equiv e w).mpr
    (hasZeroSumCycle_of_zeroSumCycleNum_le hV fun x y ↦ w (e x) (e y))

end ZeroSumCycleNum

/-! ### Part B: Multi-Hypergraph Deletion, Connectivity Bounds, and Independent Matchings -/

section VertexDeletionAndSubhypergraphs

variable {V E : Type*}

/-- A multi-hypergraph `H` has *nonempty edges* if every active hyperedge `e ∈ H.edges` is
incident to at least one vertex. -/
def HasNonemptyEdges (H : MultiHypergraph V E) : Prop :=
  ∀ e ∈ H.edges, (H.inc e).Nonempty

/-- Definitional unfolding of `HasNonemptyEdges`. -/
lemma hasNonemptyEdges_def (H : MultiHypergraph V E) :
    HasNonemptyEdges H = ∀ e ∈ H.edges, (H.inc e).Nonempty := rfl

/-- Characterization of `HasNonemptyEdges`. -/
@[simp, grind =] lemma hasNonemptyEdges_iff {H : MultiHypergraph V E} :
    HasNonemptyEdges H ↔ ∀ e ∈ H.edges, (H.inc e).Nonempty := Iff.rfl

/-- A multi-hypergraph `H` has *maximum edge size at most `r`* if `#(H.inc e) ≤ r` for every
active hyperedge `e ∈ H.edges`. -/
def MaxEdgeSize (H : MultiHypergraph V E) (r : ℕ) : Prop :=
  ∀ e ∈ H.edges, #(H.inc e) ≤ r

/-- Definitional unfolding of `MaxEdgeSize`. -/
lemma maxEdgeSize_def (H : MultiHypergraph V E) (r : ℕ) :
    MaxEdgeSize H r = ∀ e ∈ H.edges, #(H.inc e) ≤ r := rfl

/-- Characterization of `MaxEdgeSize`. -/
@[simp, grind =] lemma maxEdgeSize_iff {H : MultiHypergraph V E} {r : ℕ} :
    MaxEdgeSize H r ↔ ∀ e ∈ H.edges, #(H.inc e) ≤ r := Iff.rfl

/-- `MaxEdgeSize` is monotone in the size bound `r`. -/
theorem MaxEdgeSize.mono {H : MultiHypergraph V E} {r₁ r₂ : ℕ} (h : MaxEdgeSize H r₁)
    (hr : r₁ ≤ r₂) : MaxEdgeSize H r₂ := fun e he ↦ (h e he).trans hr

/-- Vertex deletion `H.deleteVerts U` (`H - U`), keeping the vertices in `H.verts \ U` and all
hyperedges of `H` disjoint from `U`. -/
noncomputable def deleteVerts (H : MultiHypergraph V E) (U : Finset V) : MultiHypergraph V E :=
  H.induce (@Finset.filter V (fun v ↦ v ∉ U) (Classical.decPred _) H.verts)

/-- Definitional unfolding of `deleteVerts`. -/
lemma deleteVerts_def (H : MultiHypergraph V E) (U : Finset V) :
    deleteVerts H U = H.induce (@Finset.filter V (fun v ↦ v ∉ U) (Classical.decPred _) H.verts) :=
  rfl

/-- Membership characterization of `(H.deleteVerts U).verts`. -/
@[simp, grind =] theorem mem_deleteVerts_verts_iff {H : MultiHypergraph V E} {U : Finset V}
    {v : V} : v ∈ (deleteVerts H U).verts ↔ v ∈ H.verts ∧ v ∉ U := by
  rw [deleteVerts_def, mem_induce_verts_iff, @Finset.mem_filter V _ (Classical.decPred _)]
  tauto

/-- Under `[DecidableEq V]`, `(H.deleteVerts U).verts` equals `H.verts \ U`. -/
theorem deleteVerts_verts_eq_sdiff [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    (deleteVerts H U).verts = H.verts \ U := by
  ext v; simp [Finset.mem_sdiff]

/-- Membership characterization of `(H.deleteVerts U).edges`: an edge survives `H - U` iff it is an
edge of `H` disjoint from `U`. -/
@[simp, grind =] theorem mem_deleteVerts_edges_iff {H : MultiHypergraph V E} {U : Finset V}
    {e : E} : e ∈ (deleteVerts H U).edges ↔ e ∈ H.edges ∧ Disjoint (H.inc e) U := by
  rw [deleteVerts_def, mem_induce_edges_iff, Finset.disjoint_left]
  refine and_congr_right fun he ↦ ⟨fun hsub v hv ↦ ?_, fun hdisj v hv ↦ ?_⟩
  · exact ((@Finset.mem_filter V _ (Classical.decPred _) H.verts v).mp (hsub hv)).2
  · exact (@Finset.mem_filter V _ (Classical.decPred _) H.verts v).mpr
      ⟨H.inc_subset_verts he hv, hdisj hv⟩

/-- On surviving hyperedges `e ∈ (H.deleteVerts U).edges`, incidence agrees with `H.inc`. -/
theorem deleteVerts_inc_of_mem {H : MultiHypergraph V E} {U : Finset V} {e : E}
    (he : e ∈ (deleteVerts H U).edges) : (deleteVerts H U).inc e = H.inc e :=
  H.induce_inc_of_mem he

/-- `H.deleteVerts U` is always a subhypergraph of `H`. -/
theorem isSubhypergraph_deleteVerts (H : MultiHypergraph V E) (U : Finset V) :
    (deleteVerts H U).IsSubhypergraph H :=
  H.isSubhypergraph_induce _

/-- Deleting no vertices leaves `H` unchanged. -/
@[simp, grind =] theorem deleteVerts_empty (H : MultiHypergraph V E) : deleteVerts H ∅ = H :=
  IsSubhypergraph.antisymm (isSubhypergraph_deleteVerts H ∅)
    ⟨fun _ hv ↦ mem_deleteVerts_verts_iff.mpr ⟨hv, Finset.notMem_empty _⟩,
     fun _ he ↦ mem_deleteVerts_edges_iff.mpr ⟨he, Finset.disjoint_empty_right _⟩,
     fun _ he ↦ (deleteVerts_inc_of_mem (mem_deleteVerts_edges_iff.mpr
       ⟨he, Finset.disjoint_empty_right _⟩)).symm⟩

/-- Sequential vertex deletions combine via set union. -/
theorem deleteVerts_deleteVerts [DecidableEq V] (H : MultiHypergraph V E) (U₁ U₂ : Finset V) :
    deleteVerts (deleteVerts H U₁) U₂ = deleteVerts H (U₁ ∪ U₂) := by
  apply IsSubhypergraph.antisymm
  · refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp only [mem_deleteVerts_verts_iff, Finset.mem_union, not_or] at hv ⊢
      exact ⟨hv.1.1, hv.1.2, hv.2⟩
    · have he1 : e ∈ (deleteVerts H U₁).edges := (mem_deleteVerts_edges_iff.mp he).1
      simp only [mem_deleteVerts_edges_iff, Finset.disjoint_union_right] at he ⊢
      rw [deleteVerts_inc_of_mem he1] at he
      exact ⟨he.1.1, he.1.2, he.2⟩
    · have he1 : e ∈ (deleteVerts H U₁).edges := (mem_deleteVerts_edges_iff.mp he).1
      have he2 : e ∈ (deleteVerts H (U₁ ∪ U₂)).edges := by
        simp only [mem_deleteVerts_edges_iff, Finset.disjoint_union_right] at he ⊢
        rw [deleteVerts_inc_of_mem he1] at he
        exact ⟨he.1.1, he.1.2, he.2⟩
      rw [deleteVerts_inc_of_mem he, deleteVerts_inc_of_mem he1, deleteVerts_inc_of_mem he2]
  · refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp only [mem_deleteVerts_verts_iff, Finset.mem_union, not_or] at hv ⊢
      exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
    · simp only [mem_deleteVerts_edges_iff, Finset.disjoint_union_right] at he ⊢
      have he1 : e ∈ (deleteVerts H U₁).edges := mem_deleteVerts_edges_iff.mpr ⟨he.1, he.2.1⟩
      rw [deleteVerts_inc_of_mem he1]
      exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩
    · have he' : e ∈ (deleteVerts (deleteVerts H U₁) U₂).edges := by
        simp only [mem_deleteVerts_edges_iff, Finset.disjoint_union_right] at he ⊢
        have he1 : e ∈ (deleteVerts H U₁).edges := mem_deleteVerts_edges_iff.mpr ⟨he.1, he.2.1⟩
        rw [deleteVerts_inc_of_mem he1]
        exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩
      have he1 : e ∈ (deleteVerts H U₁).edges := (mem_deleteVerts_edges_iff.mp he').1
      rw [deleteVerts_inc_of_mem he, deleteVerts_inc_of_mem he', deleteVerts_inc_of_mem he1]

/-- Vertex deletion preserves `HasNonemptyEdges`. -/
theorem HasNonemptyEdges.deleteVerts {H : MultiHypergraph V E} (h : HasNonemptyEdges H)
    (U : Finset V) : HasNonemptyEdges (deleteVerts H U) := fun e he ↦ by
  rw [deleteVerts_inc_of_mem he]
  exact h e (mem_deleteVerts_edges_iff.mp he).1

/-- Vertex deletion preserves `MaxEdgeSize r`. -/
theorem MaxEdgeSize.deleteVerts {H : MultiHypergraph V E} {r : ℕ} (h : MaxEdgeSize H r)
    (U : Finset V) : MaxEdgeSize (deleteVerts H U) r := fun e he ↦ by
  rw [deleteVerts_inc_of_mem he]
  exact h e (mem_deleteVerts_edges_iff.mp he).1

/-- The set `V(X) = ⋃_{e ∈ X} H.inc e` of vertices covered by a finite set of hyperedges `X`. -/
noncomputable def coveredVerts (H : MultiHypergraph V E) (X : Finset E) : Finset V :=
  @Finset.biUnion E V (Classical.decEq V) X H.inc

/-- Definitional unfolding of `coveredVerts`. -/
lemma coveredVerts_def (H : MultiHypergraph V E) (X : Finset E) :
    coveredVerts H X = @Finset.biUnion E V (Classical.decEq V) X H.inc := rfl

/-- Membership characterization of `H.coveredVerts X`. -/
@[simp, grind =] theorem mem_coveredVerts_iff {H : MultiHypergraph V E} {X : Finset E} {v : V} :
    v ∈ coveredVerts H X ↔ ∃ e ∈ X, v ∈ H.inc e := by
  classical
  rw [coveredVerts_def, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion]

/-- Every vertex covered by `X` belongs to `H.verts`. -/
theorem coveredVerts_subset_verts (H : MultiHypergraph V E) (X : Finset E) :
    coveredVerts H X ⊆ H.verts := fun _ hv ↦ by
  obtain ⟨_, _, hve⟩ := mem_coveredVerts_iff.mp hv
  exact H.mem_verts_of_mem_inc hve

/-- The empty edge set covers no vertices. -/
@[simp, grind =] theorem coveredVerts_empty (H : MultiHypergraph V E) :
    coveredVerts H ∅ = ∅ := by
  ext v; simp

/-- A singleton edge set `{e}` covers `H.inc e`. -/
@[simp, grind =] theorem coveredVerts_singleton (H : MultiHypergraph V E) (e : E) :
    coveredVerts H {e} = H.inc e := by
  ext v; simp

/-- Inserting an edge `e` into `X` takes the union of `H.inc e` with `H.coveredVerts X`. -/
theorem coveredVerts_insert [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E) (e : E)
    (X : Finset E) : coveredVerts H (insert e X) = H.inc e ∪ coveredVerts H X := by
  ext v; simp

/-- Union of edge sets maps to union of covered vertex sets. -/
theorem coveredVerts_union [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (X Y : Finset E) : coveredVerts H (X ∪ Y) = coveredVerts H X ∪ coveredVerts H Y := by
  ext v; simp only [mem_coveredVerts_iff, Finset.mem_union]; aesop

/-- `coveredVerts` is monotone under edge-set inclusion. -/
theorem coveredVerts_mono {H : MultiHypergraph V E} {X Y : Finset E} (hXY : X ⊆ Y) :
    coveredVerts H X ⊆ coveredVerts H Y := fun _ hv ↦ by
  obtain ⟨e, he, hve⟩ := mem_coveredVerts_iff.mp hv
  exact mem_coveredVerts_iff.mpr ⟨e, hXY he, hve⟩

/-- For edge subsets surviving `H.deleteVerts U`, covered vertex sets agree with `H`. -/
theorem coveredVerts_deleteVerts_eq {H : MultiHypergraph V E} {U : Finset V} {X : Finset E}
    (hX : X ⊆ (deleteVerts H U).edges) : coveredVerts (deleteVerts H U) X = coveredVerts H X := by
  ext v
  simp only [mem_coveredVerts_iff]
  exact exists_congr fun e ↦ and_congr_right fun he ↦ by rw [deleteVerts_inc_of_mem (hX he)]

/-- The subhypergraph of `H` formed by the hyperedges in `X ∩ H.edges` and their covered vertices
`H.coveredVerts X`. -/
noncomputable def edgeSubhypergraph (H : MultiHypergraph V E) (X : Finset E) :
    MultiHypergraph V E where
  verts := coveredVerts H X
  edges := @Finset.filter E (· ∈ X) (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ X) (Classical.dec _) (H.inc e) ∅
  inc_subset_verts e he := by
    classical
    have he' : e ∈ H.edges ∧ e ∈ X :=
      (@Finset.mem_filter E (· ∈ X) (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ X)) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h he'.2)]
    exact fun v hv ↦ mem_coveredVerts_iff.mpr ⟨e, he'.2, hv⟩
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ X)) inferInstance]
    by_cases heX : e ∈ X
    · have heH : e ∉ H.edges := fun h ↦
        he ((@Finset.mem_filter E (· ∈ X) (Classical.decPred _) H.edges e).mpr ⟨h, heX⟩)
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h heX), H.inc_eq_empty_of_notMem heH]
    · exact ite_eq_right_iff.mpr fun h ↦ False.elim (heX h)

/-- Definitional unfolding of `edgeSubhypergraph`. -/
lemma edgeSubhypergraph_def (H : MultiHypergraph V E) (X : Finset E) :
    (edgeSubhypergraph H X).verts = coveredVerts H X ∧
      (edgeSubhypergraph H X).edges = @Finset.filter E (· ∈ X) (Classical.decPred _) H.edges ∧
      ∀ e : E, (edgeSubhypergraph H X).inc e = @ite _ (e ∈ X) (Classical.dec _) (H.inc e) ∅ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `H.edgeSubhypergraph X` is `H.coveredVerts X`. -/
@[simp, grind =] lemma edgeSubhypergraph_verts (H : MultiHypergraph V E) (X : Finset E) :
    (edgeSubhypergraph H X).verts = coveredVerts H X := rfl

/-- Membership characterization of `(H.edgeSubhypergraph X).edges`. -/
@[simp, grind =] theorem mem_edgeSubhypergraph_edges_iff {H : MultiHypergraph V E} {X : Finset E}
    {e : E} : e ∈ (edgeSubhypergraph H X).edges ↔ e ∈ H.edges ∧ e ∈ X :=
  @Finset.mem_filter E (· ∈ X) (Classical.decPred _) H.edges e

/-- When `X ⊆ H.edges`, the edge set of `H.edgeSubhypergraph X` is `X`. -/
theorem edgeSubhypergraph_edges_eq_of_subset {H : MultiHypergraph V E} {X : Finset E}
    (hX : X ⊆ H.edges) : (edgeSubhypergraph H X).edges = X := by
  ext e; simp only [mem_edgeSubhypergraph_edges_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hX h, h⟩⟩

/-- Incidence in `H.edgeSubhypergraph X` on an edge `e ∈ X` agrees with `H.inc e`. -/
@[simp, grind =] theorem edgeSubhypergraph_inc_of_mem {H : MultiHypergraph V E} {X : Finset E}
    {e : E} (he : e ∈ X) : (edgeSubhypergraph H X).inc e = H.inc e := by
  classical
  change @ite _ (e ∈ X) (Classical.dec _) (H.inc e) ∅ = H.inc e
  rw [Subsingleton.elim (Classical.dec (e ∈ X)) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h he)

/-- Incidence in `H.edgeSubhypergraph X` on an edge `e ∉ X` is empty. -/
@[simp, grind =] theorem edgeSubhypergraph_inc_of_notMem {H : MultiHypergraph V E} {X : Finset E}
    {e : E} (he : e ∉ X) : (edgeSubhypergraph H X).inc e = ∅ := by
  classical
  change @ite _ (e ∈ X) (Classical.dec _) (H.inc e) ∅ = ∅
  rw [Subsingleton.elim (Classical.dec (e ∈ X)) inferInstance]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (he h)

/-- `H.edgeSubhypergraph X` is a subhypergraph of `H`. -/
theorem isSubhypergraph_edgeSubhypergraph (H : MultiHypergraph V E) (X : Finset E) :
    (edgeSubhypergraph H X).IsSubhypergraph H :=
  ⟨coveredVerts_subset_verts H X,
   fun _ he ↦ (mem_edgeSubhypergraph_edges_iff.mp he).1,
   fun _ he ↦ edgeSubhypergraph_inc_of_mem (mem_edgeSubhypergraph_edges_iff.mp he).2⟩

end VertexDeletionAndSubhypergraphs

section ConnectivityBounds

variable {V E : Type*}

/-- Cut-partition characterization of `MultiHypergraph.IsConnected`: `H` is connected if and only
if `H.verts` is nonempty and every partition of `H.verts` into two nonempty disjoint parts `A, B`
is crossed by a hyperedge of `H`. -/
theorem isConnected_iff_forall_partition (H : MultiHypergraph V E) :
    H.IsConnected ↔
      H.verts.Nonempty ∧
        ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
          (∀ v, v ∈ H.verts ↔ v ∈ A ∨ v ∈ B) →
          ∃ e ∈ H.edges, (∃ u ∈ H.inc e, u ∈ A) ∧ ∃ w ∈ H.inc e, w ∈ B := by
  classical
  rw [isConnected_def]
  refine and_congr_right fun hne ↦ ⟨fun hreach A B ⟨u, huA⟩ ⟨v, hvB⟩ hdisj hpart ↦ ?_,
      fun hcut u hu v hv ↦ ?_⟩
  · have huV : u ∈ H.verts := (hpart u).mpr (Or.inl huA)
    have hvV : v ∈ H.verts := (hpart v).mpr (Or.inr hvB)
    have hrel : Relation.ReflTransGen H.Adj u v := (hreach huV hvV).2.2
    have hstep : ∀ x, Relation.ReflTransGen H.Adj u x → x ∈ B →
        ∃ e ∈ H.edges, (∃ a ∈ H.inc e, a ∈ A) ∧ ∃ b ∈ H.inc e, b ∈ B := by
      intro x hx
      induction hx with
      | refl =>
        intro huB
        exact False.elim (Finset.disjoint_left.mp hdisj huA huB)
      | @tail y z _ hyz ih =>
        intro hzB
        by_cases hyA : y ∈ A
        · obtain ⟨e, he, hy_inc, hz_inc⟩ := hyz
          exact ⟨e, he, ⟨y, hy_inc, hyA⟩, ⟨z, hz_inc, hzB⟩⟩
        · have hyB : y ∈ B := ((hpart y).mp hyz.mem_verts_left).resolve_left hyA
          exact ih hyB
    exact hstep v hrel hvB
  · by_contra hnot
    let A : Finset V := H.componentOf u
    let B : Finset V := H.verts \ A
    have huA : u ∈ A := H.mem_componentOf_self hu
    have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hv, fun h ↦ hnot (mem_componentOf_iff.mp h)⟩
    obtain ⟨e, he, ⟨a, ha_inc, haA⟩, ⟨b, hb_inc, hbB⟩⟩ :=
      hcut A B ⟨u, huA⟩ ⟨v, hvB⟩ disjoint_sdiff_self_right (fun x ↦ by
        simp only [B, Finset.mem_sdiff]
        exact ⟨fun hx ↦ by by_cases hxA : x ∈ A <;> simp [hx, hxA],
          fun hx ↦ hx.elim (fun h ↦ H.componentOf_subset_verts u h) (fun h ↦ h.1)⟩)
    have hbA : b ∈ A := mem_componentOf_iff.mpr
      ((mem_componentOf_iff.mp haA).trans (VertReachable.of_mem_inc he ha_inc hb_inc))
    exact (Finset.mem_sdiff.mp hbB).2 hbA

/-- Union-form cut-partition characterization of `MultiHypergraph.IsConnected` under
`[DecidableEq V]`. -/
theorem isConnected_iff_forall_union_partition [DecidableEq V] (H : MultiHypergraph V E) :
    H.IsConnected ↔
      H.verts.Nonempty ∧
        ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = H.verts →
          ∃ e ∈ H.edges, (H.inc e ∩ A).Nonempty ∧ (H.inc e ∩ B).Nonempty := by
  rw [isConnected_iff_forall_partition]
  refine and_congr_right fun _ ↦ forall₂_congr fun A B ↦ ?_
  constructor
  · intro h hA hB hdisj hunion
    obtain ⟨e, he, ⟨u, hu1, hu2⟩, ⟨w, hw1, hw2⟩⟩ :=
      h hA hB hdisj (fun v ↦ by rw [← hunion, Finset.mem_union])
    exact ⟨e, he, ⟨u, Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩, ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩⟩
  · intro h hA hB hdisj hpart
    have hunion : A ∪ B = H.verts := by ext v; rw [Finset.mem_union, hpart]
    obtain ⟨e, he, ⟨u, hu⟩, ⟨w, hw⟩⟩ := h hA hB hdisj hunion
    exact ⟨e, he, ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩,
      ⟨w, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩⟩

/-- If `e₀ ∈ X ⊆ H.edges` has nonempty incidence and meets every hyperedge in `X`, then
`H.edgeSubhypergraph X` is connected. -/
theorem isConnected_edgeSubhypergraph_of_all_inter {H : MultiHypergraph V E} {X : Finset E}
    {e₀ : E} (hX : X ⊆ H.edges) (he₀ : e₀ ∈ X) (hne₀ : (H.inc e₀).Nonempty)
    (hinter : ∀ e ∈ X, ∃ v, v ∈ H.inc e₀ ∧ v ∈ H.inc e) :
    (edgeSubhypergraph H X).IsConnected := by
  obtain ⟨v₀, hv₀⟩ := hne₀
  rw [isConnected_def]
  have hv₀_mem : v₀ ∈ (edgeSubhypergraph H X).verts := by
    rw [edgeSubhypergraph_verts]
    exact mem_coveredVerts_iff.mpr ⟨e₀, he₀, hv₀⟩
  refine ⟨⟨v₀, hv₀_mem⟩, fun u hu w hw ↦ ?_⟩
  have hreach_v₀ : ∀ z ∈ (edgeSubhypergraph H X).verts,
      (edgeSubhypergraph H X).VertReachable v₀ z := by
    intro z hz
    rw [edgeSubhypergraph_verts, mem_coveredVerts_iff] at hz
    obtain ⟨e, heX, hze⟩ := hz
    obtain ⟨y, hye₀, hye⟩ := hinter e heX
    have he₀' : e₀ ∈ (edgeSubhypergraph H X).edges :=
      mem_edgeSubhypergraph_edges_iff.mpr ⟨hX he₀, he₀⟩
    have he' : e ∈ (edgeSubhypergraph H X).edges :=
      mem_edgeSubhypergraph_edges_iff.mpr ⟨hX heX, heX⟩
    have h1 : (edgeSubhypergraph H X).VertReachable v₀ y :=
      VertReachable.of_mem_inc he₀'
        ((edgeSubhypergraph_inc_of_mem he₀).symm ▸ hv₀)
        ((edgeSubhypergraph_inc_of_mem he₀).symm ▸ hye₀)
    have h2 : (edgeSubhypergraph H X).VertReachable y z :=
      VertReachable.of_mem_inc he'
        ((edgeSubhypergraph_inc_of_mem heX).symm ▸ hye)
        ((edgeSubhypergraph_inc_of_mem heX).symm ▸ hze)
    exact h1.trans h2
  exact (hreach_v₀ u hu).symm.trans (hreach_v₀ w hw)

/-- Connected vertex-count inequality (subtraction-free addition form): if `H` has nonempty edges
of size at most `r`, and `X ⊆ H.edges` is nonempty with connected `H.edgeSubhypergraph X`, then
`#(H.coveredVerts X) + (#X - 1) ≤ r * #X`. -/
theorem card_coveredVerts_add_card_sub_one_le {H : MultiHypergraph V E} {r : ℕ}
    (hH_ne : HasNonemptyEdges H) (hH_r : MaxEdgeSize H r) {X : Finset E} (hXsub : X ⊆ H.edges)
    (hXne : X.Nonempty) (hconn : (edgeSubhypergraph H X).IsConnected) :
    #(coveredVerts H X) + (#X - 1) ≤ r * #X := by
  classical
  have hgrow : ∀ m : ℕ, 1 ≤ m → m ≤ #X →
      ∃ S : Finset E, S ⊆ X ∧ #S = m ∧ #(coveredVerts H S) + (m - 1) ≤ r * m := by
    intro m hm1 hmX
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m'
      · obtain ⟨e₀, he₀⟩ := hXne
        refine ⟨{e₀}, Finset.singleton_subset_iff.mpr he₀, Finset.card_singleton e₀, ?_⟩
        simpa using hH_r e₀ (hXsub he₀)
      · obtain ⟨S, hSX, hScard, hSbound⟩ := ih (by omega) (by omega)
        have hSlt : #S < #X := by omega
        have hSdiff_ne : (X \ S).Nonempty :=
          Finset.sdiff_nonempty.mpr fun hsub ↦ by have := Finset.card_le_card hsub; omega
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e_s, he_s⟩ := hSne
        have hVS_ne : (coveredVerts H S).Nonempty := by
          obtain ⟨v, hv⟩ := hH_ne e_s (hXsub (hSX he_s))
          exact ⟨v, mem_coveredVerts_iff.mpr ⟨e_s, he_s, hv⟩⟩
        have hex : ∃ e ∈ X \ S, (H.inc e ∩ coveredVerts H S).Nonempty := by
          by_contra hno
          push Not at hno
          obtain ⟨e₁, he₁⟩ := hSdiff_ne
          obtain ⟨w, hw⟩ := hH_ne e₁ (hXsub (Finset.mem_sdiff.mp he₁).1)
          have hw_notS : w ∉ coveredVerts H S := fun hwS ↦
            Finset.notMem_empty w (hno e₁ he₁ ▸ Finset.mem_inter.mpr ⟨hw, hwS⟩)
          have hA_sub : coveredVerts H S ⊆ coveredVerts H X := coveredVerts_mono hSX
          have hB_ne : (coveredVerts H X \ coveredVerts H S).Nonempty :=
            ⟨w, Finset.mem_sdiff.mpr ⟨mem_coveredVerts_iff.mpr
              ⟨e₁, (Finset.mem_sdiff.mp he₁).1, hw⟩, hw_notS⟩⟩
          have hpart :=
            ((isConnected_iff_forall_union_partition (edgeSubhypergraph H X)).mp hconn).2
          obtain ⟨e', he', he'A, he'B⟩ := hpart (coveredVerts H S)
            (coveredVerts H X \ coveredVerts H S) hVS_ne hB_ne disjoint_sdiff_self_right
            (by rw [edgeSubhypergraph_verts, Finset.union_sdiff_of_subset hA_sub])
          have he'X : e' ∈ X := (mem_edgeSubhypergraph_edges_iff.mp he').2
          rw [edgeSubhypergraph_inc_of_mem he'X] at he'A he'B
          by_cases he'S : e' ∈ S
          · obtain ⟨z, hz⟩ := he'B
            have hz1 : z ∈ H.inc e' := (Finset.mem_inter.mp hz).1
            have hz2 : z ∉ coveredVerts H S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).2
            exact hz2 (mem_coveredVerts_iff.mpr ⟨e', he'S, hz1⟩)
          · have he'_diff : e' ∈ X \ S := Finset.mem_sdiff.mpr ⟨he'X, he'S⟩
            obtain ⟨z, hz⟩ := he'A
            exact Finset.notMem_empty z (hno e' he'_diff ▸ hz)
        obtain ⟨e, he_diff, hinter⟩ := hex
        have heX : e ∈ X := (Finset.mem_sdiff.mp he_diff).1
        have he_notS : e ∉ S := (Finset.mem_sdiff.mp he_diff).2
        refine ⟨insert e S, Finset.insert_subset heX hSX,
          by rw [Finset.card_insert_of_notMem he_notS, hScard], ?_⟩
        rw [coveredVerts_insert]
        have hcup := Finset.card_union_add_card_inter (H.inc e) (coveredVerts H S)
        have hinter_pos : 1 ≤ #(H.inc e ∩ coveredVerts H S) := Finset.card_pos.mpr hinter
        have her : #(H.inc e) ≤ r := hH_r e (hXsub heX)
        have hmul : r * (m' + 1 + 1) = r * (m' + 1) + r := by ring
        omega
  obtain ⟨S, hSX, hScard, hSbound⟩ := hgrow #X (Finset.card_pos.mpr hXne) le_rfl
  have hSX_eq : S = X := Finset.eq_of_subset_of_card_le hSX hScard.ge
  rwa [hSX_eq] at hSbound

/-- Explicit connected vertex-count bound `#(H.coveredVerts X) ≤ (r - 1) * (#X - 1) + r` when
`1 ≤ r`. -/
theorem card_coveredVerts_le_of_isConnected {H : MultiHypergraph V E} {r : ℕ}
    (hH_ne : HasNonemptyEdges H) (hH_r : MaxEdgeSize H r) (hr : 1 ≤ r) {X : Finset E}
    (hXsub : X ⊆ H.edges) (hXne : X.Nonempty) (hconn : (edgeSubhypergraph H X).IsConnected) :
    #(coveredVerts H X) ≤ (r - 1) * (#X - 1) + r := by
  have hbound := card_coveredVerts_add_card_sub_one_le hH_ne hH_r hXsub hXne hconn
  have hXpos : 1 ≤ #X := Finset.card_pos.mpr hXne
  have halg : (r - 1) * (#X - 1) + r + (#X - 1) = r * #X := calc
    (r - 1) * (#X - 1) + r + (#X - 1) = (r - 1 + 1) * (#X - 1) + r := by ring
    _ = r * (#X - 1) + r := by rw [Nat.sub_add_cancel hr]
    _ = r * (#X - 1 + 1) := by ring
    _ = r * #X := by rw [Nat.sub_add_cancel hXpos]
  omega

end ConnectivityBounds

section IndependentMatching

variable {V E α : Type*}

/-- An *independent matching* in `(H, ℳ, γ)` is a finite set `M ⊆ H.edges` of pairwise
vertex-disjoint hyperedges with distinct `γ`-labels whose label set `γ '' M` is independent in the
matroid `ℳ`. -/
def IsIndepMatching (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α) (M : Finset E) : Prop :=
  M ⊆ H.edges ∧ (M : Set E).PairwiseDisjoint H.inc ∧ (M : Set E).InjOn γ ∧
    ℳ.Indep (γ '' (M : Set E))

/-- Definitional unfolding of `IsIndepMatching`. -/
lemma isIndepMatching_def (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α) (M : Finset E) :
    IsIndepMatching H ℳ γ M =
      (M ⊆ H.edges ∧ (M : Set E).PairwiseDisjoint H.inc ∧ (M : Set E).InjOn γ ∧
        ℳ.Indep (γ '' (M : Set E))) := rfl

/-- Characterization of `IsIndepMatching`. -/
@[simp, grind =] lemma isIndepMatching_iff {H : MultiHypergraph V E} {ℳ : Matroid α} {γ : E → α}
    {M : Finset E} :
    IsIndepMatching H ℳ γ M ↔
      M ⊆ H.edges ∧ (M : Set E).PairwiseDisjoint H.inc ∧ (M : Set E).InjOn γ ∧
        ℳ.Indep (γ '' (M : Set E)) := Iff.rfl

/-- The empty set of hyperedges is always an independent matching. -/
theorem isIndepMatching_empty (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α) :
    IsIndepMatching H ℳ γ ∅ := by
  simp

/-- Any subset of an independent matching is an independent matching. -/
theorem IsIndepMatching.subset {H : MultiHypergraph V E} {ℳ : Matroid α} {γ : E → α}
    {M M' : Finset E} (hM : IsIndepMatching H ℳ γ M) (hsub : M' ⊆ M) :
    IsIndepMatching H ℳ γ M' :=
  ⟨hsub.trans hM.1, hM.2.1.subset (Finset.coe_subset.mpr hsub),
    hM.2.2.1.mono (Finset.coe_subset.mpr hsub),
    hM.2.2.2.subset (Set.image_mono (Finset.coe_subset.mpr hsub))⟩

/-- Independent matchings in `H.deleteVerts U` are precisely the independent matchings in `H` whose
covered vertices are disjoint from `U`. -/
theorem isIndepMatching_deleteVerts_iff {H : MultiHypergraph V E} {U : Finset V} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} :
    IsIndepMatching (deleteVerts H U) ℳ γ M ↔
      IsIndepMatching H ℳ γ M ∧ Disjoint (coveredVerts H M) U := by
  constructor
  · intro hM
    have hsubH : M ⊆ H.edges := fun e he ↦ (mem_deleteVerts_edges_iff.mp (hM.1 he)).1
    have hdisjU : Disjoint (coveredVerts H M) U := by
      rw [Finset.disjoint_left]
      intro v hv
      obtain ⟨e, heM, hve⟩ := mem_coveredVerts_iff.mp hv
      exact Finset.disjoint_left.mp (mem_deleteVerts_edges_iff.mp (hM.1 heM)).2 hve
    have hpw : (M : Set E).PairwiseDisjoint H.inc := by
      intro e₁ he₁ e₂ he₂ hne
      have h := hM.2.1 he₁ he₂ hne
      simpa [Function.onFun, deleteVerts_inc_of_mem (hM.1 he₁),
        deleteVerts_inc_of_mem (hM.1 he₂)] using h
    exact ⟨⟨hsubH, hpw, hM.2.2.1, hM.2.2.2⟩, hdisjU⟩
  · rintro ⟨hM, hdisjU⟩
    have hsubD : M ⊆ (deleteVerts H U).edges := fun e he ↦ by
      refine mem_deleteVerts_edges_iff.mpr ⟨hM.1 he, Finset.disjoint_left.mpr fun v hv ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisjU (mem_coveredVerts_iff.mpr ⟨e, he, hv⟩)
    have hpw : (M : Set E).PairwiseDisjoint (deleteVerts H U).inc := by
      intro e₁ he₁ e₂ he₂ hne
      have h := hM.2.1 he₁ he₂ hne
      simpa [Function.onFun, deleteVerts_inc_of_mem (hsubD he₁),
        deleteVerts_inc_of_mem (hsubD he₂)] using h
    exact ⟨hsubD, hpw, hM.2.2.1, hM.2.2.2⟩

/-- Every independent matching in `H.deleteVerts U` is an independent matching in `H`. -/
theorem IsIndepMatching.of_deleteVerts {H : MultiHypergraph V E} {U : Finset V} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} (hM : IsIndepMatching (deleteVerts H U) ℳ γ M) :
    IsIndepMatching H ℳ γ M :=
  (isIndepMatching_deleteVerts_iff.mp hM).1

/-- For an independent matching `M`, the `Set.ncard` of `γ '' M` equals `#M`. -/
theorem IsIndepMatching.ncard_image_eq {H : MultiHypergraph V E} {ℳ : Matroid α} {γ : E → α}
    {M : Finset E} (hM : IsIndepMatching H ℳ γ M) : (γ '' (M : Set E)).ncard = #M := by
  classical
  rw [← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hM.2.2.1]

/-- Two independent matchings with the same matroid closure have the same cardinality. -/
theorem IsIndepMatching.card_eq_of_closure_eq {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M₁ M₂ : Finset E} (hM₁ : IsIndepMatching H ℳ γ M₁)
    (hM₂ : IsIndepMatching H ℳ γ M₂)
    (hcl : ℳ.closure (γ '' (M₁ : Set E)) = ℳ.closure (γ '' (M₂ : Set E))) : #M₁ = #M₂ := by
  rw [← hM₁.ncard_image_eq, ← hM₂.ncard_image_eq, ← hM₁.2.2.2.rk_eq_ncard, ← hM₂.2.2.2.rk_eq_ncard,
    ← ℳ.rk_closure_eq, hcl, ℳ.rk_closure_eq]

/-- An independent matching `M` in `(H, ℳ, γ)` is *inclusion-wise maximal* if no independent
matching strictly contains `M`. -/
def IsInclMaxIndepMatching (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α)
    (M : Finset E) : Prop :=
  IsIndepMatching H ℳ γ M ∧ ∀ M' : Finset E, IsIndepMatching H ℳ γ M' → ¬ M ⊂ M'

/-- Definitional unfolding of `IsInclMaxIndepMatching`. -/
lemma isInclMaxIndepMatching_def (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α)
    (M : Finset E) :
    IsInclMaxIndepMatching H ℳ γ M =
      (IsIndepMatching H ℳ γ M ∧ ∀ M' : Finset E, IsIndepMatching H ℳ γ M' → ¬ M ⊂ M') := rfl

/-- Characterization of `IsInclMaxIndepMatching`. -/
@[simp, grind =] lemma isInclMaxIndepMatching_iff {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} :
    IsInclMaxIndepMatching H ℳ γ M ↔
      IsIndepMatching H ℳ γ M ∧ ∀ M' : Finset E, IsIndepMatching H ℳ γ M' → ¬ M ⊂ M' := Iff.rfl

/-- An inclusion-wise maximal independent matching is an independent matching. -/
theorem IsInclMaxIndepMatching.isIndepMatching {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} (hM : IsInclMaxIndepMatching H ℳ γ M) :
    IsIndepMatching H ℳ γ M := hM.1

/-- An independent matching `M` in `(H, ℳ, γ)` is *maximal* if every independent matching `M'`
whose label set has the same matroid closure as `γ '' M` is inclusion-wise maximal. -/
def IsMaximalIndepMatching (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α)
    (M : Finset E) : Prop :=
  IsIndepMatching H ℳ γ M ∧
    ∀ M' : Finset E, IsIndepMatching H ℳ γ M' →
      ℳ.closure (γ '' (M' : Set E)) = ℳ.closure (γ '' (M : Set E)) →
      IsInclMaxIndepMatching H ℳ γ M'

/-- Definitional unfolding of `IsMaximalIndepMatching`. -/
lemma isMaximalIndepMatching_def (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α)
    (M : Finset E) :
    IsMaximalIndepMatching H ℳ γ M =
      (IsIndepMatching H ℳ γ M ∧
        ∀ M' : Finset E, IsIndepMatching H ℳ γ M' →
          ℳ.closure (γ '' (M' : Set E)) = ℳ.closure (γ '' (M : Set E)) →
          IsInclMaxIndepMatching H ℳ γ M') := rfl

/-- Characterization of `IsMaximalIndepMatching`. -/
@[simp, grind =] lemma isMaximalIndepMatching_iff {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} :
    IsMaximalIndepMatching H ℳ γ M ↔
      IsIndepMatching H ℳ γ M ∧
        ∀ M' : Finset E, IsIndepMatching H ℳ γ M' →
          ℳ.closure (γ '' (M' : Set E)) = ℳ.closure (γ '' (M : Set E)) →
          IsInclMaxIndepMatching H ℳ γ M' := Iff.rfl

/-- A maximal independent matching is an independent matching. -/
theorem IsMaximalIndepMatching.isIndepMatching {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} (hM : IsMaximalIndepMatching H ℳ γ M) :
    IsIndepMatching H ℳ γ M := hM.1

/-- Every maximal independent matching is inclusion-wise maximal. -/
theorem IsMaximalIndepMatching.isInclMaxIndepMatching {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M : Finset E} (hM : IsMaximalIndepMatching H ℳ γ M) :
    IsInclMaxIndepMatching H ℳ γ M := hM.2 M hM.1 rfl

/-- Maximality of an independent matching depends only on the matroid closure of its labels. -/
theorem IsMaximalIndepMatching.of_closure_eq {H : MultiHypergraph V E} {ℳ : Matroid α}
    {γ : E → α} {M M' : Finset E} (hM : IsMaximalIndepMatching H ℳ γ M)
    (hM' : IsIndepMatching H ℳ γ M')
    (hcl : ℳ.closure (γ '' (M' : Set E)) = ℳ.closure (γ '' (M : Set E))) :
    IsMaximalIndepMatching H ℳ γ M' :=
  ⟨hM', fun M'' hM'' hcl'' ↦ hM.2 M'' hM'' (hcl''.trans hcl)⟩

/-- Every finite multi-hypergraph equipped with a matroid labeling admits a maximal independent
matching (realized by any independent matching of maximum cardinality). -/
theorem exists_isMaximalIndepMatching (H : MultiHypergraph V E) (ℳ : Matroid α) (γ : E → α) :
    ∃ M : Finset E, IsMaximalIndepMatching H ℳ γ M := by
  classical
  let ℱ : Finset (Finset E) := H.edges.powerset.filter fun M ↦ IsIndepMatching H ℳ γ M
  have hℱne : ℱ.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isIndepMatching_empty H ℳ γ⟩⟩
  obtain ⟨M, hMℱ, hMmax⟩ := Finset.exists_max_image ℱ Finset.card hℱne
  have hM : IsIndepMatching H ℳ γ M := (Finset.mem_filter.mp hMℱ).2
  refine ⟨M, hM, fun M' hM' hcl ↦ ⟨hM', fun M'' hM'' hss ↦ ?_⟩⟩
  have hcard_eq : #M' = #M := hM'.card_eq_of_closure_eq hM hcl
  have hM''ℱ : M'' ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM''.1, hM''⟩
  have hle : #M'' ≤ #M := hMmax M'' hM''ℱ
  have hlt : #M' < #M'' := Finset.card_lt_card hss
  omega

end IndependentMatching

end Papers.arxiv_2407_07644
