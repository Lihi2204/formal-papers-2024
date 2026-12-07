module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2409_19773.Defs
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Word-RAM Graph Representation, Subroutine Interface, and Pruning Primitives

This module establishes the concrete, computable standard-basis Word-RAM (`Cslib.WordRAM`) data
representation, subroutine calling convention, and core memory/pruning primitives used to formalize
the $O(m^2)$ and $O(n(n+m))$ running-time bounds of Theorems 2.4 and 4.2 and Lemma 3.1 in
`arXiv:2409.19773`.

## Main definitions

* `Papers.arxiv_2409_19773.flattenPairs`, `unflattenPairs`, `encodeEdgeList`, `decodeEdgeList`,
  `encodeInstance`: computable list encodings for directed graphs on `Fin n` and target subsets
  `T : Fin n → Bool`.
* `Papers.arxiv_2409_19773.ValidEdges`, `edgesToDigraph`, `digraphToEdges`: correspondence between
  duplicate-free edge lists and `Digraph (Fin n)`.
* `Papers.arxiv_2409_19773.M2TCWordRAMSubroutines`, `SubroutineSpecFor`, `SubroutineSpec`,
  `WorkspaceMono`: concrete `Cslib.WordRAM.Code .standard 16` subroutine interface and literature
  time/correctness contracts.
* `Papers.arxiv_2409_19773.fillRangeConstCode`, `insertEdgeUniqueCode`, `appendEdgeListCode`,
  `appendSkipEdgeListCode`, `copyEdgeListToResCode`, `copyResToOutCode`: computable Word-RAM
  primitives for buffer initialization, deduplicated edge insertion, endpoint lifting, and output
  encoding, with every instruction charged.
-/

open Cslib.WordRAM Relation Set TauCeti
open scoped Finset

namespace Papers.arxiv_2409_19773

public section

/-! ### Concrete edge-list encoding, decoding, and `Digraph (Fin n)` correspondence -/

/-- Flatten a list of vertex pairs into `[u₀, v₀, u₁, v₁, …]`. -/
@[expose] def flattenPairs : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (u, v) :: es => u :: v :: flattenPairs es

/-- Decode a flat list `[u₀, v₀, u₁, v₁, …]` into pairs. -/
@[expose] def unflattenPairs : List ℕ → List (ℕ × ℕ)
  | u :: v :: xs => (u, v) :: unflattenPairs xs
  | _ => []

/-- Length-prefixed Word-RAM edge-list encoding `m :: u₀ :: v₀ :: …`. -/
@[expose] def encodeEdgeList (es : List (ℕ × ℕ)) : List ℕ :=
  es.length :: flattenPairs es

/-- Decode a length-prefixed Word-RAM edge list back to pairs. -/
@[expose] def decodeEdgeList : List ℕ → List (ℕ × ℕ)
  | _ :: xs => unflattenPairs xs
  | [] => []

/-- Encode a problem instance `(n, T, es)` as
`n :: es.length :: T(0) :: … :: T(n - 1) :: flattenPairs es`. -/
@[expose] def encodeInstance (n : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ)) : List ℕ :=
  n :: es.length :: ((List.finRange n).map fun v ↦ (T v).toNat) ++ flattenPairs es

theorem encodeInstance_def (n : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ)) :
    encodeInstance n T es =
      n :: es.length :: ((List.finRange n).map fun v ↦ (T v).toNat) ++ flattenPairs es := rfl

/-- Predicate that every pair in `es` has endpoints `< n` and `es` has no duplicates. -/
@[expose] def ValidEdges (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ es.Nodup

/-- `Digraph (Fin n)` induced by an edge list `es : List (ℕ × ℕ)`. -/
@[expose] def edgesToDigraph (n : ℕ) (es : List (ℕ × ℕ)) : Digraph (Fin n) where
  Adj u v := (u.val, v.val) ∈ es

instance instDecidableRelEdgesToDigraph (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (edgesToDigraph n es).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∈ es))

/-- Canonical computable edge list of a decidable digraph on `Fin n`. -/
def digraphToEdges (n : ℕ) (G : Digraph (Fin n)) [DecidableRel G.Adj] : List (ℕ × ℕ) :=
  (List.finRange n).flatMap fun u ↦
    (List.finRange n).filterMap fun v ↦
      if G.Adj u v then some (u.val, v.val) else none

/-- Target vertex subset `Set (Fin n)` represented by a Boolean indicator `T : Fin n → Bool`. -/
@[expose] def targetSet {n : ℕ} (T : Fin n → Bool) : Set (Fin n) :=
  {v : Fin n | T v = true}

theorem mem_targetSet_iff {n : ℕ} (T : Fin n → Bool) (v : Fin n) :
    v ∈ targetSet T ↔ T v = true := Iff.rfl

/-- `flattenPairs` doubles the list length. -/
@[simp] theorem length_flattenPairs (es : List (ℕ × ℕ)) :
    (flattenPairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [flattenPairs, ih]; omega

/-- `unflattenPairs` is a left inverse to `flattenPairs`. -/
@[simp] theorem unflattenPairs_flattenPairs (es : List (ℕ × ℕ)) :
    unflattenPairs (flattenPairs es) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [flattenPairs, unflattenPairs, ih]

/-- `decodeEdgeList` is a left inverse to `encodeEdgeList`. -/
@[simp] theorem decodeEdgeList_encodeEdgeList (es : List (ℕ × ℕ)) :
    decodeEdgeList (encodeEdgeList es) = es := by
  simp [encodeEdgeList, decodeEdgeList]

/-- Length of `encodeEdgeList es`. -/
@[simp] theorem length_encodeEdgeList (es : List (ℕ × ℕ)) :
    (encodeEdgeList es).length = 1 + 2 * es.length := by
  simp [encodeEdgeList]; omega

/-- Length of `encodeInstance n T es`. -/
@[simp] theorem length_encodeInstance (n : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ)) :
    (encodeInstance n T es).length = 2 + n + 2 * es.length := by
  simp [encodeInstance]; omega

theorem flattenPairs_getElem_even (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    (flattenPairs es)[2 * i]'(by rw [length_flattenPairs]; omega) = es[i].1 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [flattenPairs]
    | succ k =>
      have hk : k < es.length := by simpa using hi
      simpa [flattenPairs, Nat.mul_succ, Nat.add_assoc] using ih hk

theorem flattenPairs_getElem_odd (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    (flattenPairs es)[2 * i + 1]'(by rw [length_flattenPairs]; omega) = es[i].2 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [flattenPairs]
    | succ k =>
      have hk : k < es.length := by simpa using hi
      simpa [flattenPairs, Nat.mul_succ, Nat.add_assoc] using ih hk

theorem mem_flattenPairs_lt {n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {x : ℕ} (hx : x ∈ flattenPairs es) : x < n := by
  induction es with
  | nil => simp [flattenPairs] at hx
  | cons e es ih =>
    simp only [flattenPairs, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact (hes e (by simp)).1
    · exact (hes e (by simp)).2
    · exact ih (fun e' he' ↦ hes e' (by simp [he'])) hx'

theorem encodeInstance_lt {n : ℕ} {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) {x : ℕ} (hx : x ∈ encodeInstance n T es) :
    x ≤ max n es.length + 1 := by
  rcases List.mem_append.mp hx with hx1 | hx'
  · simp only [List.mem_cons, List.mem_map, List.mem_finRange] at hx1
    rcases hx1 with rfl | rfl | ⟨v, _, rfl⟩
    · omega
    · omega
    · cases T v <;> simp
  · have hlt := mem_flattenPairs_lt hes.1 hx'
    omega

theorem edgesToDigraph_adj {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    (edgesToDigraph n es).Adj u v ↔ (u.val, v.val) ∈ es :=
  Iff.rfl

theorem edgesToDigraph_reverse {n : ℕ} (es : List (ℕ × ℕ)) :
    (edgesToDigraph n es).reverse = edgesToDigraph n (es.map fun e ↦ (e.2, e.1)) := by
  ext u v
  simp only [Digraph.reverse_adj, edgesToDigraph_adj, List.mem_map, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨(v.val, u.val), h, rfl, rfl⟩
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩; exact h

/-- For a valid (duplicate-free, in-bounds) edge list `es`, `arcCount (edgesToDigraph n es)` equals
`es.length`. -/
theorem arcCount_edgesToDigraph {n : ℕ} {es : List (ℕ × ℕ)} (h : ValidEdges n es) :
    arcCount (edgesToDigraph n es) = es.length := by
  classical
  rw [arcCount_eq_card_filter]
  let f : (Fin n × Fin n) → (ℕ × ℕ) := fun p ↦ (p.1.val, p.2.val)
  have hcard : #{p : Fin n × Fin n | (edgesToDigraph n es).Adj p.1 p.2} =
      #(es.toFinset) := by
    refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgesToDigraph_adj] at hp
      exact List.mem_toFinset.mpr hp
    · intro p₁ _ p₂ _ heq
      ext <;> [exact congrArg Prod.fst heq; exact congrArg Prod.snd heq]
    · intro e he
      have he' : e ∈ es := List.mem_toFinset.mp he
      have hb := h.1 e he'
      refine ⟨(⟨e.1, hb.1⟩, ⟨e.2, hb.2⟩), ?_, rfl⟩
      simp [edgesToDigraph_adj, he']
  rw [hcard, List.toFinset_card_of_nodup h.2]

theorem mem_digraphToEdges_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {e : ℕ × ℕ} :
    e ∈ digraphToEdges n G ↔ ∃ (hu : e.1 < n) (hv : e.2 < n), G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
  simp only [digraphToEdges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, hv⟩
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      exact ⟨u.isLt, v.isLt, h⟩
    · simp [h] at hv
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨⟨e.1, hu⟩, ⟨e.2, hv⟩, ?_⟩
    simp [hadj]

theorem validEdges_digraphToEdges {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    ValidEdges n (digraphToEdges n G) := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · obtain ⟨hu, hv, _⟩ := (mem_digraphToEdges_iff G).mp he
    exact ⟨hu, hv⟩
  · unfold digraphToEdges
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro u _
      refine List.Nodup.filterMap ?_ hnd
      intro v₁ v₂ b h1 h2
      by_cases hv1 : G.Adj u v₁ <;> by_cases hv2 : G.Adj u v₂
      · simp only [hv1, hv2, ↓reduceIte] at h1 h2
        exact Fin.ext (Prod.mk.inj (Option.some.inj (h1.trans h2.symm))).2
      · simp [hv2] at h2
      · simp [hv1] at h1
      · simp [hv1] at h1
    · refine hnd.imp fun {u₁ u₂} hne ↦ List.disjoint_left.mpr fun e h1 h2 ↦ ?_
      simp only [List.mem_filterMap, List.mem_finRange, true_and] at h1 h2
      rcases h1 with ⟨v₁, hv₁⟩
      rcases h2 with ⟨v₂, hv₂⟩
      by_cases hA1 : G.Adj u₁ v₁ <;> by_cases hA2 : G.Adj u₂ v₂
      · simp only [hA1, hA2, ↓reduceIte] at hv₁ hv₂
        exact hne (Fin.ext (Prod.mk.inj (Option.some.inj (hv₁.trans hv₂.symm))).1)
      · simp [hA2] at hv₂
      · simp [hA1] at hv₁
      · simp [hA1] at hv₁

@[simp] theorem edgesToDigraph_digraphToEdges {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    edgesToDigraph n (digraphToEdges n G) = G := by
  ext u v
  simp only [edgesToDigraph_adj, mem_digraphToEdges_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.isLt, v.isLt, h⟩⟩

theorem length_digraphToEdges {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (digraphToEdges n G).length = arcCount G := by
  have h := arcCount_edgesToDigraph (validEdges_digraphToEdges G)
  rw [edgesToDigraph_digraphToEdges] at h
  exact h.symm

/-- `ValidEdges` is preserved by sublist filtering and edge-pair reversal. -/
theorem validEdges_reverse {n : ℕ} {es : List (ℕ × ℕ)} (h : ValidEdges n es) :
    ValidEdges n (es.map fun e ↦ (e.2, e.1)) := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    have hb := h.1 e' he'
    exact ⟨hb.2, hb.1⟩
  · exact h.2.map fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1

/-! ### Vertex-deletion index bijection for Case 3(a) (`G \ {y}`) -/

/-- Map an index `a < n - 1` into `{0, …, n - 1} \ {y}` by skipping `y`. -/
@[expose] def skipIdx (y a : ℕ) : ℕ :=
  if a < y then a else a + 1

/-- Inverse of `skipIdx y` on indices `u ≠ y`. -/
@[expose] def unskipIdx (y u : ℕ) : ℕ :=
  if u < y then u else u - 1

theorem unskipIdx_eq (y u : ℕ) : unskipIdx y u = if u < y then u else u - 1 := rfl

theorem skipIdx_lt {n y a : ℕ} (ha : a < n - 1) : skipIdx y a < n := by
  unfold skipIdx; split_ifs <;> omega

theorem skipIdx_ne {y a : ℕ} : skipIdx y a ≠ y := by
  unfold skipIdx; split_ifs <;> omega

theorem unskipIdx_lt {n y u : ℕ} (hy : y < n) (hu : u < n) (hne : u ≠ y) :
    unskipIdx y u < n - 1 := by
  unfold unskipIdx; split_ifs <;> omega

theorem unskipIdx_skipIdx {y a : ℕ} : unskipIdx y (skipIdx y a) = a := by
  unfold skipIdx unskipIdx; split_ifs <;> omega

theorem skipIdx_unskipIdx {y u : ℕ} (hne : u ≠ y) : skipIdx y (unskipIdx y u) = u := by
  unfold skipIdx unskipIdx; split_ifs <;> omega

theorem skipIdx_injective (y : ℕ) : Function.Injective (skipIdx y) := by
  intro a b h
  have := congrArg (unskipIdx y) h
  simpa [unskipIdx_skipIdx] using this

/-- Equivalence between `Fin (n - 1)` and `({y}ᶜ : Set (Fin n))` induced by `skipIdx`. -/
def complFinEquiv {n : ℕ} (y : Fin n) : Fin (n - 1) ≃ ↑({y}ᶜ : Set (Fin n)) where
  toFun a := ⟨⟨skipIdx y.val a.val, skipIdx_lt a.isLt⟩, by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff]
    exact skipIdx_ne⟩
  invFun u := ⟨unskipIdx y.val u.1.val, unskipIdx_lt y.isLt u.1.isLt (by
    intro heq
    apply u.2
    exact Fin.ext heq)⟩
  left_inv a := Fin.ext unskipIdx_skipIdx
  right_inv u := Subtype.ext (Fin.ext (skipIdx_unskipIdx (by
    intro heq; apply u.2; exact Fin.ext heq)))

theorem complFinEquiv_apply {n : ℕ} (y : Fin n) (a : Fin (n - 1)) :
    (complFinEquiv y a).1.val = skipIdx y.val a.val := by rfl

theorem complFinEquiv_symm_apply {n : ℕ} (y : Fin n) (u : ↑({y}ᶜ : Set (Fin n))) :
    ((complFinEquiv y).symm u).val = unskipIdx y.val u.1.val := by rfl

/-- Edges of `es` with both endpoints `≠ y`, remapped into `Fin (n - 1)` via `unskipIdx y`. -/
@[expose] def filterUnskipEdges (y : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.filterMap fun e ↦
    if e.1 ≠ y ∧ e.2 ≠ y then some (unskipIdx y e.1, unskipIdx y e.2) else none

theorem filterUnskipEdges_def (y : ℕ) (es : List (ℕ × ℕ)) :
    filterUnskipEdges y es =
      es.filterMap fun e ↦
        if e.1 ≠ y ∧ e.2 ≠ y then some (unskipIdx y e.1, unskipIdx y e.2) else none := rfl

theorem filterUnskipEdges_nil (y : ℕ) : filterUnskipEdges y [] = [] := rfl

theorem filterUnskipEdges_cons_fst {y : ℕ} {e : ℕ × ℕ} (es : List (ℕ × ℕ)) (h : e.1 = y) :
    filterUnskipEdges y (e :: es) = filterUnskipEdges y es := by
  simp [filterUnskipEdges, h]

theorem filterUnskipEdges_cons_snd {y : ℕ} {e : ℕ × ℕ} (es : List (ℕ × ℕ)) (h : e.2 = y) :
    filterUnskipEdges y (e :: es) = filterUnskipEdges y es := by
  simp [filterUnskipEdges, h]

theorem filterUnskipEdges_cons_ne {y : ℕ} {e : ℕ × ℕ} (es : List (ℕ × ℕ))
    (h1 : e.1 ≠ y) (h2 : e.2 ≠ y) :
    filterUnskipEdges y (e :: es) =
      (unskipIdx y e.1, unskipIdx y e.2) :: filterUnskipEdges y es := by
  simp [filterUnskipEdges, h1, h2]

theorem filterUnskipEdges_append (y : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    filterUnskipEdges y (l₁ ++ l₂) = filterUnskipEdges y l₁ ++ filterUnskipEdges y l₂ :=
  List.filterMap_append

theorem filterUnskipEdges_length_le (y : ℕ) (l : List (ℕ × ℕ)) :
    (filterUnskipEdges y l).length ≤ l.length := by
  unfold filterUnskipEdges
  exact List.length_filterMap_le _ _

theorem validEdges_filterUnskipEdges {n y : ℕ} (hy : y < n) {es : List (ℕ × ℕ)}
    (h : ValidEdges n es) :
    ValidEdges (n - 1) (filterUnskipEdges y es) := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · simp only [filterUnskipEdges, List.mem_filterMap] at he
    rcases he with ⟨e', he', hsome⟩
    by_cases hne : e'.1 ≠ y ∧ e'.2 ≠ y
    · have he_eq : (unskipIdx y e'.1, unskipIdx y e'.2) = e := by simpa [hne] using hsome
      subst he_eq
      have hb := h.1 e' he'
      exact ⟨unskipIdx_lt hy hb.1 hne.1, unskipIdx_lt hy hb.2 hne.2⟩
    · simp [hne] at hsome
  · unfold filterUnskipEdges
    refine h.2.filterMap ?_
    intro e₁ e₂ b h1 h2
    by_cases hne1 : e₁.1 ≠ y ∧ e₁.2 ≠ y <;> by_cases hne2 : e₂.1 ≠ y ∧ e₂.2 ≠ y
    · have h1' : (unskipIdx y e₁.1, unskipIdx y e₁.2) = b := by simpa [hne1] using h1
      have h2' : (unskipIdx y e₂.1, unskipIdx y e₂.2) = b := by simpa [hne2] using h2
      have hu1 : skipIdx y b.1 = e₁.1 := by
        rw [← congrArg Prod.fst h1', skipIdx_unskipIdx hne1.1]
      have hv1 : skipIdx y b.2 = e₁.2 := by
        rw [← congrArg Prod.snd h1', skipIdx_unskipIdx hne1.2]
      have hu2 : skipIdx y b.1 = e₂.1 := by
        rw [← congrArg Prod.fst h2', skipIdx_unskipIdx hne2.1]
      have hv2 : skipIdx y b.2 = e₂.2 := by
        rw [← congrArg Prod.snd h2', skipIdx_unskipIdx hne2.2]
      exact Prod.ext (hu1.symm.trans hu2) (hv1.symm.trans hv2)
    · simp [hne2] at h2
    · simp [hne1] at h1
    · simp [hne1] at h1

theorem edgesToDigraph_filterUnskip_adj {n : ℕ} (y : Fin n) (es : List (ℕ × ℕ))
    (a b : Fin (n - 1)) :
    (edgesToDigraph (n - 1) (filterUnskipEdges y.val es)).Adj a b ↔
      ((edgesToDigraph n es).induce ({y}ᶜ : Set (Fin n))).Adj
        (complFinEquiv y a) (complFinEquiv y b) := by
  simp only [edgesToDigraph_adj, filterUnskipEdges, List.mem_filterMap,
    Digraph.induce_adj, complFinEquiv, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨⟨u, v⟩, huv, hsome⟩
    dsimp only at hsome
    by_cases hne : u ≠ y.val ∧ v ≠ y.val
    · have hsome' : unskipIdx y.val u = a.val ∧ unskipIdx y.val v = b.val := by
        simpa [hne] using hsome
      have hua : u = skipIdx y.val a.val := by
        rw [← hsome'.1, skipIdx_unskipIdx hne.1]
      have hvb : v = skipIdx y.val b.val := by
        rw [← hsome'.2, skipIdx_unskipIdx hne.2]
      simpa [hua, hvb] using huv
    · simp [hne] at hsome
  · intro hadj
    refine ⟨(skipIdx y.val a.val, skipIdx y.val b.val), hadj, ?_⟩
    simp [skipIdx_ne, unskipIdx_skipIdx]

theorem lift_skip_le_of_le_filterUnskip {n : ℕ} {y : Fin n} {es es_arb : List (ℕ × ℕ)}
    (hsub : edgesToDigraph (n - 1) es_arb ≤
      edgesToDigraph (n - 1) (filterUnskipEdges y.val es))
    (hb : ∀ e ∈ es_arb, e.1 < n - 1 ∧ e.2 < n - 1) :
    edgesToDigraph n (es_arb.map fun e ↦ (skipIdx y.val e.1, skipIdx y.val e.2)) ≤
      edgesToDigraph n es := by
  intro u v huv
  simp only [edgesToDigraph_adj, List.mem_map, Prod.mk.injEq] at huv
  rcases huv with ⟨⟨a, b⟩, hab, hua, hvb⟩
  have ha := (hb (a, b) hab).1
  have hb' := (hb (a, b) hab).2
  have hadj : (edgesToDigraph (n - 1) (filterUnskipEdges y.val es)).Adj ⟨a, ha⟩ ⟨b, hb'⟩ :=
    hsub (show (edgesToDigraph (n - 1) es_arb).Adj ⟨a, ha⟩ ⟨b, hb'⟩ from hab)
  rw [edgesToDigraph_filterUnskip_adj y es ⟨a, ha⟩ ⟨b, hb'⟩] at hadj
  simpa [edgesToDigraph_adj, complFinEquiv, hua, hvb] using hadj

theorem lift_skip_isOutArborescence_transport {n : ℕ} {y : Fin n} {q' : Fin (n - 1)}
    {es_arb : List (ℕ × ℕ)} (_hb : ∀ e ∈ es_arb, e.1 < n - 1 ∧ e.2 < n - 1)
    (harb : (edgesToDigraph (n - 1) es_arb).IsOutArborescence q') :
    let T_compl : Digraph ({y}ᶜ : Set (Fin n)) :=
      (edgesToDigraph n (es_arb.map fun e ↦ (skipIdx y.val e.1, skipIdx y.val e.2))).induce
        ({y}ᶜ : Set (Fin n))
    T_compl.IsOutArborescence (complFinEquiv y q') ∧
      ∀ u v : ↑({y}ᶜ : Set (Fin n)),
        (edgesToDigraph n (es_arb.map fun e ↦ (skipIdx y.val e.1, skipIdx y.val e.2))).Adj
          u.1 v.1 ↔
          (edgesToDigraph (n - 1) es_arb).Adj
            ((complFinEquiv y).symm u) ((complFinEquiv y).symm v) := by
  have hiff : ∀ u v : ↑({y}ᶜ : Set (Fin n)),
      (edgesToDigraph n (es_arb.map fun e ↦ (skipIdx y.val e.1, skipIdx y.val e.2))).Adj
        u.1 v.1 ↔
        (edgesToDigraph (n - 1) es_arb).Adj
          ((complFinEquiv y).symm u) ((complFinEquiv y).symm v) := by
    intro u v
    simp only [edgesToDigraph_adj, List.mem_map, Prod.mk.injEq, complFinEquiv,
      Equiv.coe_fn_symm_mk]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hua, hvb⟩
      have hau : unskipIdx y.val u.1.val = a := by rw [← hua, unskipIdx_skipIdx]
      have hbv : unskipIdx y.val v.1.val = b := by rw [← hvb, unskipIdx_skipIdx]
      simpa [hau, hbv] using hab
    · intro hab
      refine ⟨(unskipIdx y.val u.1.val, unskipIdx y.val v.1.val), hab, ?_, ?_⟩
      · exact skipIdx_unskipIdx fun heq ↦ u.2 (Fin.ext heq)
      · exact skipIdx_unskipIdx fun heq ↦ v.2 (Fin.ext heq)
  let G_compl : Digraph ({y}ᶜ : Set (Fin n)) :=
    (edgesToDigraph n (es_arb.map fun e ↦ (skipIdx y.val e.1, skipIdx y.val e.2))).induce
      ({y}ᶜ : Set (Fin n))
  change G_compl.IsOutArborescence (complFinEquiv y q') ∧ _
  refine ⟨?_, hiff⟩
  obtain ⟨harb_root, harb_in, harb_reach⟩ := Digraph.isOutArborescence_iff.mp harb
  refine Digraph.isOutArborescence_iff.mpr ⟨?_, ?_, ?_⟩
  · intro u hu
    dsimp only [G_compl] at hu
    rw [Digraph.induce_adj] at hu
    rw [hiff u (complFinEquiv y q'), (complFinEquiv y).symm_apply_apply q'] at hu
    exact harb_root _ hu
  · intro v hv
    have hv' : (complFinEquiv y).symm v ≠ q' := by
      intro heq
      apply hv
      simpa using congrArg (complFinEquiv y) heq
    obtain ⟨u₀, hu₀, huniq⟩ := harb_in _ hv'
    refine ⟨complFinEquiv y u₀, ?_, ?_⟩
    · dsimp only [G_compl]
      rw [Digraph.induce_adj]
      rwa [hiff, (complFinEquiv y).symm_apply_apply]
    · intro u hu
      dsimp only [G_compl] at hu
      rw [Digraph.induce_adj] at hu
      rw [hiff] at hu
      have hsym : (complFinEquiv y).symm u = u₀ := huniq _ hu
      rw [← hsym, (complFinEquiv y).apply_symm_apply]
  · intro v
    have hreach : ∀ a, Relation.ReflTransGen (edgesToDigraph (n - 1) es_arb).Adj q' a →
        Relation.ReflTransGen G_compl.Adj (complFinEquiv y q') (complFinEquiv y a) := by
      intro a ha
      induction ha with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        refine Relation.ReflTransGen.tail ih ?_
        dsimp only [G_compl]
        rw [Digraph.induce_adj]
        rw [hiff, (complFinEquiv y).symm_apply_apply, (complFinEquiv y).symm_apply_apply]
        exact hbc
    simpa using hreach ((complFinEquiv y).symm v) (harb_reach ((complFinEquiv y).symm v))

/-! ### Memory block predicates for edge lists and Boolean arrays -/

/-- Memory at `base` holds `es.length` pairs `(uᵢ, vᵢ)` at `base + 2 * i`, `base + 2 * i + 1`. -/
@[expose] def HoldsEdges (base : ℕ) (es : List (ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < es.length), mem (base + 2 * i) = es[i].1 ∧ mem (base + 2 * i + 1) = es[i].2

/-- Memory at `base` holds `T : Fin n → Bool` as `0/1` words at `base + v.val`. -/
@[expose] def HoldsBoolVec {n : ℕ} (base : ℕ) (T : Fin n → Bool) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, mem (base + v.val) = (T v).toNat

theorem HoldsEdges.frame {base : ℕ} {es : List (ℕ × ℕ)} {mem mem' : ℕ → ℕ}
    (h : HoldsEdges base es mem)
    (heq : ∀ a, base ≤ a → a < base + 2 * es.length → mem' a = mem a) :
    HoldsEdges base es mem' := fun i hi ↦ by
  have h0 := heq (base + 2 * i) (by omega) (by omega)
  have h1 := heq (base + 2 * i + 1) (by omega) (by omega)
  rw [h0, h1]
  exact h i hi

theorem HoldsBoolVec.frame {n base : ℕ} {T : Fin n → Bool} {mem mem' : ℕ → ℕ}
    (h : HoldsBoolVec base T mem)
    (heq : ∀ a, base ≤ a → a < base + n → mem' a = mem a) :
    HoldsBoolVec base T mem' := fun v ↦ by
  rw [heq (base + v.val) (by omega) (by omega)]
  exact h v

theorem holdsEdges_init (n : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ)) :
    HoldsEdges (3 + n) es (Data.init (encodeInstance n T es) : Data 40).mem := by
  intro i hi
  have hb := Block.holdsList_init (r := 40) (encodeInstance n T es)
  have hlen : (encodeInstance n T es).length = 2 + n + 2 * es.length := length_encodeInstance n T es
  have hget1 := hb.get (2 + n + 2 * i) (by omega)
  have hget2 := hb.get (2 + n + 2 * i + 1) (by omega)
  rw [show 3 + n + 2 * i = 1 + (2 + n + 2 * i) by omega,
    show 1 + (2 + n + 2 * i) + 1 = 1 + (2 + n + 2 * i + 1) by omega, hget1, hget2]
  have hev : (n :: es.length :: (List.finRange n).map fun v ↦ (T v).toNat).length = 2 + n := by
    simp; omega
  have h1 : (encodeInstance n T es)[2 + n + 2 * i]'(by omega) =
      (flattenPairs es)[2 * i]'(by rw [length_flattenPairs]; omega) := by
    unfold encodeInstance
    rw [List.getElem_append_right (by omega)]
    simp [hev]
  have h2 : (encodeInstance n T es)[2 + n + 2 * i + 1]'(by omega) =
      (flattenPairs es)[2 * i + 1]'(by rw [length_flattenPairs]; omega) := by
    unfold encodeInstance
    rw [List.getElem_append_right (by omega)]
    simp only [hev]
    congr 1
    omega
  rw [h1, h2, flattenPairs_getElem_even es hi, flattenPairs_getElem_odd es hi]
  exact ⟨rfl, rfl⟩

theorem holdsBoolVec_init (n : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ)) :
    HoldsBoolVec 3 T (Data.init (encodeInstance n T es) : Data 40).mem := by
  intro v
  have hb := Block.holdsList_init (r := 40) (encodeInstance n T es)
  have hlen : (encodeInstance n T es).length = 2 + n + 2 * es.length := length_encodeInstance n T es
  have hget := hb.get (2 + v.val) (by omega)
  have hadd : 1 + (2 + v.val) = 3 + v.val := by omega
  have hget' : (encodeInstance n T es)[2 + v.val]'(by omega) = (T v).toNat := by
    unfold encodeInstance
    rw [List.getElem_append_left (by simp; omega)]
    simp only [show (2 + v.val : ℕ) = (v.val + 1) + 1 by omega,
      List.getElem_cons_succ, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [← hadd, hget, hget']

theorem holdsEdges_iff_holdsList {base : ℕ} {es : List (ℕ × ℕ)} {mem : ℕ → ℕ} :
    HoldsEdges base es mem → Block.HoldsList base (flattenPairs es) mem := by
  intro h ⟨k, hk⟩
  have hk' : k < 2 * es.length := by simpa [length_flattenPairs] using hk
  have hi : k / 2 < es.length := by omega
  obtain ⟨h0, h1⟩ := h (k / 2) hi
  change mem (base + k) = (flattenPairs es)[k]
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · have hk_eq : k = 2 * (k / 2) := by omega
    rw [show (flattenPairs es)[k]'hk =
        (flattenPairs es)[2 * (k / 2)]'(by rw [length_flattenPairs]; omega) from by congr 1]
    rw [show base + k = base + 2 * (k / 2) by omega, h0, flattenPairs_getElem_even es hi]
  · have hk_eq : k = 2 * (k / 2) + 1 := by omega
    rw [show (flattenPairs es)[k]'hk =
        (flattenPairs es)[2 * (k / 2) + 1]'(by rw [length_flattenPairs]; omega) from by congr 1]
    rw [show base + k = base + 2 * (k / 2) + 1 by omega, h1, flattenPairs_getElem_odd es hi]

theorem outputList_encodeEdgeList {addr : ℕ} {es : List (ℕ × ℕ)} {mem : ℕ → ℕ}
    (h0 : mem addr = 1 + 2 * es.length)
    (h1 : mem (addr + 1) = es.length)
    (hed : HoldsEdges (addr + 2) es mem) :
    outputList mem addr = encodeEdgeList es := by
  rw [outputList_eq_iff]
  refine ⟨by rw [h0, length_encodeEdgeList], ?_⟩
  rw [encodeEdgeList, Block.holdsList_cons_iff]
  exact ⟨h1, by simpa [Nat.add_assoc] using holdsEdges_iff_holdsList hed⟩

/-! ### Register bank and workspace layout -/

/- Subroutine register bank (`0..15 : Fin 16`). -/
namespace SubReg
/-- Subroutine input/workspace base pointer register (`r0`). -/
abbrev wb : Fin 16 := ⟨0, by decide⟩
/-- Subroutine primary return register (`r1`). -/
abbrev ret : Fin 16 := ⟨1, by decide⟩
/-- Subroutine secondary return register (`r2`). -/
abbrev ret2 : Fin 16 := ⟨2, by decide⟩
end SubReg

/-- Injective embedding of the 16-register subroutine bank into the 40-register caller file. -/
@[expose] def subEmbed : Fin 16 → Fin 40 := Fin.castAdd 24

theorem subEmbed_injective : Function.Injective subEmbed :=
  Fin.castAdd_injective 16 24

/- Caller registers (`16..39 : Fin 40`), strictly disjoint from `subEmbed`. -/
namespace MainReg
/-- Embedded subroutine workspace pointer register (`subEmbed SubReg.wb`). -/
abbrev sWb : Fin 40 := subEmbed SubReg.wb
/-- Embedded subroutine primary return register (`subEmbed SubReg.ret`). -/
abbrev sRet : Fin 40 := subEmbed SubReg.ret
/-- Embedded subroutine secondary return register (`subEmbed SubReg.ret2`). -/
abbrev sRet2 : Fin 40 := subEmbed SubReg.ret2

/-- Constant `0` register. -/
abbrev cZero : Fin 40 := ⟨16, by decide⟩
/-- Constant `1` register. -/
abbrev cOne : Fin 40 := ⟨17, by decide⟩
/-- Constant `2` register. -/
abbrev cTwo : Fin 40 := ⟨18, by decide⟩
/-- Constant `3` register. -/
abbrev cThree : Fin 40 := ⟨19, by decide⟩
/-- Vertex count `n` register. -/
abbrev rN : Fin 40 := ⟨20, by decide⟩
/-- Edge count `m` register. -/
abbrev rM : Fin 40 := ⟨21, by decide⟩
/-- Primary active-edge-mask base address register. -/
abbrev rActBase : Fin 40 := ⟨22, by decide⟩
/-- Result-edge-list buffer base address register. -/
abbrev rResBase : Fin 40 := ⟨23, by decide⟩
/-- Secondary active-edge-mask base address register. -/
abbrev rAct2Base : Fin 40 := ⟨24, by decide⟩
/-- Final output-list base address register. -/
abbrev rOutBase : Fin 40 := ⟨25, by decide⟩
/-- Scratch workspace base address register. -/
abbrev rWb : Fin 40 := ⟨26, by decide⟩
/-- Target-vertex count `|T|` register. -/
abbrev rCntT : Fin 40 := ⟨27, by decide⟩
/-- Cached non-target root vertex `w₀` register. -/
abbrev rW0 : Fin 40 := ⟨28, by decide⟩
/-- Skipped vertex `y₀` register (Case 3(a)). -/
abbrev rY0 : Fin 40 := ⟨29, by decide⟩
/-- Temporary buffer address / vertex `y₁` register. -/
abbrev rY1 : Fin 40 := ⟨30, by decide⟩
/-- Outer loop index register `i`. -/
abbrev rI : Fin 40 := ⟨31, by decide⟩
/-- Inner loop index register `j`. -/
abbrev rJ : Fin 40 := ⟨32, by decide⟩
/-- Auxiliary loop bound / counter register `k`. -/
abbrev rK : Fin 40 := ⟨33, by decide⟩
/-- Memory cursor / address pointer register. -/
abbrev rPtr : Fin 40 := ⟨34, by decide⟩
/-- Scratch register 1. -/
abbrev rTmp1 : Fin 40 := ⟨35, by decide⟩
/-- Scratch register 2. -/
abbrev rTmp2 : Fin 40 := ⟨36, by decide⟩
/-- Scratch register 3. -/
abbrev rTmp3 : Fin 40 := ⟨37, by decide⟩
/-- Scratch register 4. -/
abbrev rTmp4 : Fin 40 := ⟨38, by decide⟩
/-- Scratch register 5. -/
abbrev rTmp5 : Fin 40 := ⟨39, by decide⟩
theorem sWb_eq : sWb = subEmbed SubReg.wb := rfl
end MainReg

/-- Any caller register `r` with `16 ≤ r.val` is outside the range of `subEmbed`. -/
theorem subEmbed_ne_of_le {j : Fin 16} {r : Fin 40} (hr : 16 ≤ r.val) : subEmbed j ≠ r := by
  intro heq
  have hj := j.isLt
  have : (subEmbed j).val = r.val := congrArg Fin.val heq
  simp [subEmbed] at this
  omega

/-- Primary active-edge-mask base address for `(n, m)`. -/
@[expose] def actBaseAddr (n m : ℕ) : ℕ := 3 + n + 2 * m
/-- Result-edge-list buffer base address for `(n, m)`. -/
@[expose] def resBaseAddr (n m : ℕ) : ℕ := 3 + n + 3 * m
/-- Secondary active-edge-mask base address for `(n, m)`. -/
@[expose] def act2BaseAddr (n m : ℕ) : ℕ := 4 + 17 * n + 3 * m
/-- Final output-list base address for `(n, m)`. -/
@[expose] def outBaseAddr (n m : ℕ) : ℕ := 4 + 25 * n + 3 * m
/-- Scratch workspace base address for `(n, m)`. -/
@[expose] def workBaseAddr (n m : ℕ) : ℕ := 6 + 41 * n + 3 * m

theorem actBaseAddr_eq (n m : ℕ) : actBaseAddr n m = 3 + n + 2 * m := rfl
theorem resBaseAddr_eq (n m : ℕ) : resBaseAddr n m = 3 + n + 3 * m := rfl
theorem act2BaseAddr_eq (n m : ℕ) : act2BaseAddr n m = 4 + 17 * n + 3 * m := rfl
theorem outBaseAddr_eq (n m : ℕ) : outBaseAddr n m = 4 + 25 * n + 3 * m := rfl
theorem workBaseAddr_eq (n m : ℕ) : workBaseAddr n m = 6 + 41 * n + 3 * m := rfl

/-! ### Concrete Word-RAM subroutine bundle and literature contracts -/

/-- Bundle of the five concrete `Cslib.WordRAM` subroutines invoked by Algorithms 2.1 and 4.1
and Lemma 3.1 (`arXiv:2409.19773`, Sections 2–4). -/
structure M2TCWordRAMSubroutines where
  /-- Test $2$-edge-connectivity ($O(n + m')$). -/
  testTwoEdge : Code .standard 16
  /-- Test $2$-$T$-connectivity ($O(n + m')$). -/
  testTwoT : Code .standard 16
  /-- Compute minimal $2$-vertex-connected spanning subgraph ($O(n^2)$). -/
  minTwoVertex : Code .standard 16
  /-- Compute spanning out-arborescence rooted at `q'` ($O(n' + m')$). -/
  spanningTreeCompl : Code .standard 16
  /-- Compute two independent spanning out-arborescences rooted at `w₀` ($O(n + m)$). -/
  independentTrees : Code .standard 16

/-- Word-RAM specification for `testTwoEdge` on graphs of `n` vertices (`O(n + m')`). -/
@[expose] def TestTwoEdgeSpec (code : Code .standard 16) (n C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (w wb m' : ℕ) (es : List (ℕ × ℕ)) (x : Data 16),
    ValidEdges n es → es.length = m' →
    x.regs SubReg.wb = wb → x.mem wb = n → x.mem (wb + 1) = m' →
    HoldsEdges (wb + 2) es x.mem → Fits w (wb + W n m') →
    ∃ y, ExecWithin w code x y (C * (n + m' + 1)) ∧
      (y.regs SubReg.ret = 1 ↔ IsTwoEdgeConnected (edgesToDigraph n es)) ∧
      y.regs SubReg.ret ≤ 1 ∧ (∀ a < wb, y.mem a = x.mem a)

/-- Word-RAM specification for `testTwoT` on graphs of `n` vertices (`O(n + m')`). -/
@[expose] def TestTwoTSpec (code : Code .standard 16) (n C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (w wb m' : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ)) (x : Data 16),
    ValidEdges n es → es.length = m' →
    x.regs SubReg.wb = wb → x.mem wb = n → x.mem (wb + 1) = m' →
    HoldsBoolVec (wb + 2) T x.mem → HoldsEdges (wb + 2 + n) es x.mem →
    Fits w (wb + W n m') →
    ∃ y, ExecWithin w code x y (C * (n + m' + 1)) ∧
      (y.regs SubReg.ret = 1 ↔ IsTwoTConnected (edgesToDigraph n es) (targetSet T)) ∧
      y.regs SubReg.ret ≤ 1 ∧ (∀ a < wb, y.mem a = x.mem a)

/-- Word-RAM specification for `minTwoVertex` on graphs of `n` vertices (`O(n^2)`). -/
@[expose] def MinTwoVertexSpec (code : Code .standard 16) (n C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (w wb : ℕ) (es : List (ℕ × ℕ)) (x : Data 16),
    ValidEdges n es → IsTwoVertexConnected (edgesToDigraph n es) →
    x.regs SubReg.wb = wb → x.mem wb = n → x.mem (wb + 1) = es.length →
    HoldsEdges (wb + 2) es x.mem → Fits w (wb + W n es.length) →
    ∃ y es_out, ExecWithin w code x y (C * (n ^ 2 + 1)) ∧
      wb ≤ y.regs SubReg.ret ∧ ValidEdges n es_out ∧
      y.mem (y.regs SubReg.ret) = es_out.length ∧
      HoldsEdges (y.regs SubReg.ret + 1) es_out y.mem ∧
      y.regs SubReg.ret + 1 + 2 * es_out.length ≤ wb + W n es.length ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoVertexConnected (edgesToDigraph n es_out) ∧
      (∀ a < wb, y.mem a = x.mem a)

/-- Word-RAM specification for `spanningTreeCompl` on graphs of `n'` vertices (`O(n' + m')`). -/
@[expose] def SpanningTreeSpec (code : Code .standard 16) (n' C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (w wb : ℕ) (q' : Fin n') (es' : List (ℕ × ℕ)) (x : Data 16),
    ValidEdges n' es' →
    (∀ v : Fin n', ReflTransGen (edgesToDigraph n' es').Adj q' v) →
    x.regs SubReg.wb = wb → x.mem wb = n' → x.mem (wb + 1) = es'.length →
    x.mem (wb + 2) = q'.val → HoldsEdges (wb + 3) es' x.mem →
    Fits w (wb + W n' es'.length) →
    ∃ y es_out, ExecWithin w code x y (C * (n' + es'.length + 1)) ∧
      wb ≤ y.regs SubReg.ret ∧ ValidEdges n' es_out ∧
      y.mem (y.regs SubReg.ret) = es_out.length ∧
      HoldsEdges (y.regs SubReg.ret + 1) es_out y.mem ∧
      y.regs SubReg.ret + 1 + 2 * es_out.length ≤ wb + W n' es'.length ∧
      edgesToDigraph n' es_out ≤ edgesToDigraph n' es' ∧
      (edgesToDigraph n' es_out).IsOutArborescence q' ∧
      (∀ a < wb, y.mem a = x.mem a)

/-- Word-RAM specification for `independentTrees` on graphs of `n` vertices (`O(n + m)`). -/
@[expose] def IndependentTreesSpec (code : Code .standard 16) (n C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (w wb : ℕ) (w₀ : Fin n) (es : List (ℕ × ℕ)) (x : Data 16),
    ValidEdges n es →
    (∀ v : Fin n, ReflTransGen (edgesToDigraph n es).Adj w₀ v) →
    x.regs SubReg.wb = wb → x.mem wb = n → x.mem (wb + 1) = es.length →
    x.mem (wb + 2) = w₀.val → HoldsEdges (wb + 3) es x.mem →
    Fits w (wb + W n es.length) →
    ∃ y es₁ es₂, ExecWithin w code x y (C * (n + es.length + 1)) ∧
      wb ≤ y.regs SubReg.ret ∧ wb ≤ y.regs SubReg.ret2 ∧
      ValidEdges n es₁ ∧ ValidEdges n es₂ ∧
      y.mem (y.regs SubReg.ret) = es₁.length ∧
      HoldsEdges (y.regs SubReg.ret + 1) es₁ y.mem ∧
      y.mem (y.regs SubReg.ret2) = es₂.length ∧
      HoldsEdges (y.regs SubReg.ret2 + 1) es₂ y.mem ∧
      y.regs SubReg.ret + 1 + 2 * es₁.length ≤ wb + W n es.length ∧
      y.regs SubReg.ret2 + 1 + 2 * es₂.length ≤ wb + W n es.length ∧
      AreIndependentSpanningTrees (edgesToDigraph n es) w₀
        (edgesToDigraph n es₁) (edgesToDigraph n es₂) ∧
      (∀ a < wb, y.mem a = x.mem a)

/-- Combined correctness and time contract for `sub` at vertex count `n`, constant `C`, and
workspace bound `W`. -/
@[expose] def SubroutineSpecFor (sub : M2TCWordRAMSubroutines) (n C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  TestTwoEdgeSpec sub.testTwoEdge n C W ∧
  TestTwoTSpec sub.testTwoT n C W ∧
  MinTwoVertexSpec sub.minTwoVertex n C W ∧
  SpanningTreeSpec sub.spanningTreeCompl (n - 1) C W ∧
  IndependentTreesSpec sub.independentTrees n C W

/-- Uniform correctness and literature time contract across all graph sizes `n`. -/
@[expose] def SubroutineSpec (sub : M2TCWordRAMSubroutines) (C : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ n : ℕ, SubroutineSpecFor sub n C W

/-- Monotonicity of a subroutine workspace bound `W n m` in both `n` and `m`. -/
@[expose] def WorkspaceMono (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n₁ n₂ m₁ m₂ : ℕ⦄, n₁ ≤ n₂ → m₁ ≤ m₂ → W n₁ m₁ ≤ W n₂ m₂

/-! ### Edge-list insertion helpers -/

/-- Append `e` to `es` only if `e` is not already present. -/
@[expose] def insertEdge (e : ℕ × ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if e ∈ es then es else es ++ [e]

theorem insertEdge_def (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    insertEdge e es = if e ∈ es then es else es ++ [e] := rfl

theorem mem_insertEdge_iff (e p : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    p ∈ insertEdge e es ↔ p ∈ es ∨ p = e := by
  unfold insertEdge
  by_cases h : e ∈ es
  · simp only [h, ↓reduceIte]
    exact ⟨Or.inl, fun hp ↦ hp.elim id (fun hpe ↦ hpe ▸ h)⟩
  · simp [h]

theorem validEdges_insertEdge {n : ℕ} {e : ℕ × ℕ} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (he1 : e.1 < n) (he2 : e.2 < n) :
    ValidEdges n (insertEdge e es) := by
  unfold insertEdge
  split_ifs with h
  · exact hes
  · refine ⟨fun e' he' ↦ ?_, hes.2.append (List.nodup_singleton e) (by simpa using h)⟩
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact hes.1 e' he'
    · exact ⟨he1, he2⟩

theorem length_insertEdge_le (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    (insertEdge e es).length ≤ es.length + 1 := by
  unfold insertEdge
  split_ifs <;> simp

theorem edgesToDigraph_insertEdge {n : ℕ} {u v : Fin n} {es : List (ℕ × ℕ)} :
    edgesToDigraph n (insertEdge (u.val, v.val) es) =
      edgesToDigraph n es ⊔ edgeDigraph u v := by
  ext a b
  unfold insertEdge
  split_ifs with h
  · simp only [edgesToDigraph_adj, Digraph.sup_adj, edgeDigraph_adj]
    constructor
    · intro hab; exact Or.inl hab
    · rintro (hab | ⟨rfl, rfl⟩)
      · exact hab
      · simpa using h
  · simp only [edgesToDigraph_adj, List.mem_append, List.mem_singleton, Prod.mk.injEq,
      Fin.ext_iff, Digraph.sup_adj, edgeDigraph_adj]

/-! ### Shared Word-RAM caller primitives (all instructions charged) -/

section CodePrimitives

open MainReg

/-- Fill `rLen` words starting at `rBase` with `rVal`. Uses `rI, rPtr`. -/
def fillRangeConstCode (rBase rLen rVal : Fin 40) : Code .standard 40 :=
  ram[
    rI ← cZero;
    while rI < rLen do [
      rPtr ← rBase + rI;
      *rPtr ← rVal;
      rI ← rI + cOne
    ]
  ]

/-- Duplicate-checked insertion of `(rTmp1, rTmp2)` into the edge buffer at `rResBase`,
incrementing `mem[rResBase]` when `(rTmp1, rTmp2)` is not already present. Uses `rJ, rK, rPtr,
rTmp3, rTmp4, rTmp5`. -/
def insertEdgeUniqueCode : Code .standard 40 :=
  ram[
    rK ← *rResBase;
    rJ ← cZero;
    rTmp5 ← cZero;
    while rJ < rK do [
      rPtr ← rJ + rJ;
      rPtr ← rPtr + cOne;
      rPtr ← rResBase + rPtr;
      rTmp3 ← *rPtr;
      rPtr ← rPtr + cOne;
      rTmp4 ← *rPtr;
      if rTmp3 = rTmp1 then [
        if rTmp4 = rTmp2 then [ rTmp5 ← cOne ] else [ rTmp3 ← cZero ]
      ] else [
        rTmp3 ← cZero
      ];
      rJ ← rJ + cOne
    ];
    if rTmp5 = cZero then [
      rPtr ← rK + rK;
      rPtr ← rPtr + cOne;
      rPtr ← rResBase + rPtr;
      *rPtr ← rTmp1;
      rPtr ← rPtr + cOne;
      *rPtr ← rTmp2;
      rK ← rK + cOne;
      *rResBase ← rK
    ] else [
      rTmp3 ← cZero
    ]
  ]

/-- Copy all edges from an edge buffer at `rY1` (`mem[rY1] = k`, pairs at `rY1 + 1..`)
into `rResBase`, deduplicating via `insertEdgeUniqueCode` and swapping endpoints when `rev`. -/
@[expose] def appendEdgeListCode (rev : Bool) : Code .standard 40 :=
  let readPair :=
    if rev then
      ram[
        rTmp2 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp1 ← *rPtr
      ]
    else
      ram[
        rTmp1 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp2 ← *rPtr
      ]
  ram[
    rI ← cZero;
    rCntT ← *rY1;
    while rI < rCntT do [
      rPtr ← rI + rI;
      rPtr ← rPtr + cOne;
      rPtr ← rY1 + rPtr;
      ⟪readPair⟫;
      ⟪insertEdgeUniqueCode⟫;
      rI ← rI + cOne
    ]
  ]

/-- Copy all edges from an edge buffer at `rY1` (over `Fin (n - 1)`), lifting each endpoint by
`skipIdx rY0`, swapping endpoints when `rev`, and deduplicating into `rResBase`. -/
@[expose] def appendSkipEdgeListCode (rev : Bool) : Code .standard 40 :=
  let readPair :=
    if rev then
      ram[
        rTmp2 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp1 ← *rPtr
      ]
    else
      ram[
        rTmp1 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp2 ← *rPtr
      ]
  ram[
    rI ← cZero;
    rCntT ← *rY1;
    while rI < rCntT do [
      rPtr ← rI + rI;
      rPtr ← rPtr + cOne;
      rPtr ← rY1 + rPtr;
      ⟪readPair⟫;
      if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 + cOne ];
      if rTmp2 < rY0 then [ rTmp3 ← cZero ] else [ rTmp2 ← rTmp2 + cOne ];
      ⟪insertEdgeUniqueCode⟫;
      rI ← rI + cOne
    ]
  ]

/-- Copy an edge buffer from `rY1` (`mem[rY1] = k`, pairs at `rY1 + 1..`) into `rResBase`. -/
@[expose] def copyEdgeListToResCode : Code .standard 40 :=
  ram[
    rCntT ← *rY1;
    *rResBase ← rCntT;
    rI ← cZero;
    while rI < rCntT do [
      rPtr ← rI + rI;
      rPtr ← rPtr + cOne;
      rTmp3 ← rY1 + rPtr;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rResBase + rPtr;
      *rTmp4 ← rTmp1;
      rTmp4 ← rTmp4 + cOne;
      *rTmp4 ← rTmp2;
      rI ← rI + cOne
    ]
  ]

/-- Copy the edge buffer at `rResBase` (`mem[rResBase] = k`, pairs at `rResBase + 1..`) into
`rOutBase` as `encodeEdgeList`. -/
@[expose] def copyResToOutCode : Code .standard 40 :=
  ram[
    rCntT ← *rResBase;
    rPtr ← rCntT + rCntT;
    rPtr ← rPtr + cOne;
    *rOutBase ← rPtr;
    rPtr ← rOutBase + cOne;
    *rPtr ← rCntT;
    rI ← cZero;
    while rI < rCntT do [
      rPtr ← rI + rI;
      rTmp3 ← rPtr + cOne;
      rTmp3 ← rResBase + rTmp3;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rPtr + cTwo;
      rTmp4 ← rOutBase + rTmp4;
      *rTmp4 ← rTmp1;
      rTmp4 ← rTmp4 + cOne;
      *rTmp4 ← rTmp2;
      rI ← rI + cOne
    ]
  ]

theorem appendEdgeListCode_def (rev : Bool) :
    appendEdgeListCode rev =
      let readPair :=
        if rev then
          ram[ rTmp2 ← *rPtr; rPtr ← rPtr + cOne; rTmp1 ← *rPtr ]
        else
          ram[ rTmp1 ← *rPtr; rPtr ← rPtr + cOne; rTmp2 ← *rPtr ]
      ram[
        rI ← cZero;
        rCntT ← *rY1;
        while rI < rCntT do [
          rPtr ← rI + rI;
          rPtr ← rPtr + cOne;
          rPtr ← rY1 + rPtr;
          ⟪readPair⟫;
          ⟪insertEdgeUniqueCode⟫;
          rI ← rI + cOne
        ]
      ] := rfl

theorem appendSkipEdgeListCode_def (rev : Bool) :
    appendSkipEdgeListCode rev =
      let readPair :=
        if rev then
          ram[ rTmp2 ← *rPtr; rPtr ← rPtr + cOne; rTmp1 ← *rPtr ]
        else
          ram[ rTmp1 ← *rPtr; rPtr ← rPtr + cOne; rTmp2 ← *rPtr ]
      ram[
        rI ← cZero;
        rCntT ← *rY1;
        while rI < rCntT do [
          rPtr ← rI + rI;
          rPtr ← rPtr + cOne;
          rPtr ← rY1 + rPtr;
          ⟪readPair⟫;
          if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 + cOne ];
          if rTmp2 < rY0 then [ rTmp3 ← cZero ] else [ rTmp2 ← rTmp2 + cOne ];
          ⟪insertEdgeUniqueCode⟫;
          rI ← rI + cOne
        ]
      ] := rfl

theorem copyEdgeListToResCode_def :
    copyEdgeListToResCode =
      ram[
        rCntT ← *rY1;
        *rResBase ← rCntT;
        rI ← cZero;
        while rI < rCntT do [
          rPtr ← rI + rI;
          rPtr ← rPtr + cOne;
          rTmp3 ← rY1 + rPtr;
          rTmp1 ← *rTmp3;
          rTmp3 ← rTmp3 + cOne;
          rTmp2 ← *rTmp3;
          rTmp4 ← rResBase + rPtr;
          *rTmp4 ← rTmp1;
          rTmp4 ← rTmp4 + cOne;
          *rTmp4 ← rTmp2;
          rI ← rI + cOne
        ]
      ] := rfl

theorem copyResToOutCode_def :
    copyResToOutCode =
      ram[
        rCntT ← *rResBase;
        rPtr ← rCntT + rCntT;
        rPtr ← rPtr + cOne;
        *rOutBase ← rPtr;
        rPtr ← rOutBase + cOne;
        *rPtr ← rCntT;
        rI ← cZero;
        while rI < rCntT do [
          rPtr ← rI + rI;
          rTmp3 ← rPtr + cOne;
          rTmp3 ← rResBase + rTmp3;
          rTmp1 ← *rTmp3;
          rTmp3 ← rTmp3 + cOne;
          rTmp2 ← *rTmp3;
          rTmp4 ← rPtr + cTwo;
          rTmp4 ← rOutBase + rTmp4;
          *rTmp4 ← rTmp1;
          rTmp4 ← rTmp4 + cOne;
          *rTmp4 ← rTmp2;
          rI ← rI + cOne
        ]
      ] := rfl

theorem fillRangeConstCode_spec {w base len val : ℕ} {rBase rLen rVal : Fin 40} {x : Data 40}
    (hrBaseI : rBase ≠ rI) (hrBaseP : rBase ≠ rPtr)
    (hrLenI : rLen ≠ rI) (hrLenP : rLen ≠ rPtr)
    (hrValI : rVal ≠ rI) (hrValP : rVal ≠ rPtr)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hb : x.regs rBase = base) (hl : x.regs rLen = len) (hv : x.regs rVal = val)
    (hfit : Fits w (base + len)) :
    ∃ y, ExecWithin w (fillRangeConstCode rBase rLen rVal) x y (5 * len + 3) ∧
      (∀ i < len, y.mem (base + i) = val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + len) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rI → r ≠ rPtr → y.regs r = x.regs r) := by
  have hc0I : cZero ≠ rI := by decide
  have hc0P : cZero ≠ rPtr := by decide
  have hc1I : cOne ≠ rI := by decide
  have hc1P : cOne ≠ rPtr := by decide
  refine WP.exists_execWithin (w := w) (c := fillRangeConstCode rBase rLen rVal) ?_
  unfold fillRangeConstCode
  wram_exec [h0]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧
    z.regs rBase = base ∧ z.regs rLen = len ∧ z.regs rVal = val ∧
    (∀ i < j, z.mem (base + i) = val) ∧
    (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rPtr → z.regs r = x.regs r)
  let body : Code .standard 40 :=
    ram[
      rPtr ← rBase + rI;
      *rPtr ← rVal;
      rI ← rI + cOne
    ]
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := len) (T := 3)
    (index := rI) (limit := rLen) (body := body) P
    (fun z hz ↦ hz.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hzb, hzl, hzv, hmem, hframe, hregs⟩
      set j := z.regs rI
      have hfit1 : Fits w (base + j) := hfit.of_le (by omega)
      have hfit2 : Fits w (j + 1) := hfit.of_le (by omega)
      have hji : z.regs rI = j := rfl
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      wram_exec [hzb, hz1, hzv, hji]
      have hstep := prefix_write_step hmem hframe rfl
      refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hzb], by wram_simp [hzl],
        by wram_simp [hzv], hstep.1, hstep.2, ?_⟩, by wram_simp⟩
      intro r hrI hrP
      wram_simp [hregs r hrI hrP])
    (x := x.set rI 0) (by simp)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hb], by wram_simp [hl],
      by wram_simp [hv], fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ _ ↦ rfl, fun r hrI _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, hmem, hframe, hregs⟩, _⟩
  refine ⟨by omega, hmem, hframe, fun r hrI hrP ↦ ?_⟩
  rw [hregs r hrI hrP]

theorem insertEdgeUniqueCode_spec {w resBase u v : ℕ} {es : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hrb : x.regs rResBase = resBase) (hu : x.regs rTmp1 = u) (hv : x.regs rTmp2 = v)
    (hlen : x.mem resBase = es.length) (hed : HoldsEdges (resBase + 1) es x.mem)
    (hfit : Fits w (resBase + 2 + 2 * es.length)) :
    ∃ y, ExecWithin w insertEdgeUniqueCode x y (13 * es.length + 14) ∧
      y.mem resBase = (insertEdge (u, v) es).length ∧
      HoldsEdges (resBase + 1) (insertEdge (u, v) es) y.mem ∧
      (∀ a, a ≠ resBase → a ≠ resBase + 1 + 2 * es.length →
        a ≠ resBase + 2 + 2 * es.length → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rK → r ≠ rJ → r ≠ rPtr → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
        y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := insertEdgeUniqueCode) ?_
  unfold insertEdgeUniqueCode
  wram_exec [hrb, hlen, h0]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.mem = x.mem ∧
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs rResBase = resBase ∧
    z.regs rK = es.length ∧ z.regs rTmp1 = u ∧ z.regs rTmp2 = v ∧
    z.regs rTmp5 = (if (u, v) ∈ es.take j then 1 else 0) ∧
    (∀ r, r ≠ rK → r ≠ rJ → r ≠ rPtr → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
      z.regs r = x.regs r)
  let body : Code .standard 40 :=
    ram[
      rPtr ← rJ + rJ;
      rPtr ← rPtr + cOne;
      rPtr ← rResBase + rPtr;
      rTmp3 ← *rPtr;
      rPtr ← rPtr + cOne;
      rTmp4 ← *rPtr;
      if rTmp3 = rTmp1 then [
        if rTmp4 = rTmp2 then [ rTmp5 ← cOne ] else [ rTmp3 ← cZero ]
      ] else [
        rTmp3 ← cZero
      ];
      rJ ← rJ + cOne
    ]
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 11)
    (index := rJ) (limit := rK) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hzm, hz0, hz1, hzrb, hzk, hzu, hzv, hzt5, hregs⟩
      set j := z.regs rJ
      have hji : z.regs rJ = j := rfl
      obtain ⟨he1, he2⟩ := hed j hlt
      have hm1 : z.mem (resBase + (j + j + 1)) = es[j].1 := by
        rw [hzm, show resBase + (j + j + 1) = resBase + 1 + 2 * j by omega]
        exact he1
      have hm2 : z.mem (resBase + (j + j + 1) + 1) = es[j].2 := by
        rw [hzm, show resBase + (j + j + 1) + 1 = resBase + 1 + 2 * j + 1 by omega]
        exact he2
      have hfitjj : Fits w (j + j) := hfit.of_le (by omega)
      have hfit2j1 : Fits w (j + j + 1) := hfit.of_le (by omega)
      have hfitaddr1 : Fits w (resBase + (j + j + 1)) := hfit.of_le (by omega)
      have hfitaddr2 : Fits w (resBase + (j + j + 1) + 1) := hfit.of_le (by omega)
      have hfitj1 : Fits w (j + 1) := hfit.of_le (by omega)
      have htake : es.take (j + 1) = es.take j ++ [es[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      by_cases h1eq : es[j].1 = u
      · by_cases h2eq : es[j].2 = v
        · have heq : es[j] = (u, v) := Prod.ext h1eq h2eq
          have hmem_take : (u, v) ∈ es.take (j + 1) := by simp [htake, heq]
          wram_exec [hzrb, hz1, hzu, hzv, hji, hm1, hm2, h1eq, h2eq]
          refine ⟨⟨by wram_simp [hzm], by wram_simp [hz0], by wram_simp [hz1],
            by wram_simp [hzrb], by wram_simp [hzk], by wram_simp [hzu], by wram_simp [hzv],
            by wram_simp [hmem_take], ?_⟩, by wram_simp⟩
          intro r hrK hrJ hrP hr3 hr4 hr5
          wram_simp [hregs r hrK hrJ hrP hr3 hr4 hr5]
        · have hne_pair : (u, v) ≠ es[j] := fun h ↦ h2eq (congrArg Prod.snd h).symm
          have hmem_take : ((u, v) ∈ es.take (j + 1)) ↔ ((u, v) ∈ es.take j) := by
            rw [htake, List.mem_append, List.mem_singleton]
            exact or_iff_left hne_pair
          wram_exec [hzrb, hz1, hz0, hzu, hzv, hji, hm1, hm2, h1eq, h2eq]
          refine ⟨⟨by wram_simp [hzm], by wram_simp [hz0], by wram_simp [hz1],
            by wram_simp [hzrb], by wram_simp [hzk], by wram_simp [hzu], by wram_simp [hzv],
            by wram_simp; simp only [hmem_take]; exact hzt5, ?_⟩, by wram_simp⟩
          intro r hrK hrJ hrP hr3 hr4 hr5
          wram_simp [hregs r hrK hrJ hrP hr3 hr4 hr5]
      · have hne_pair : (u, v) ≠ es[j] := fun h ↦ h1eq (congrArg Prod.fst h).symm
        have hmem_take : ((u, v) ∈ es.take (j + 1)) ↔ ((u, v) ∈ es.take j) := by
          rw [htake, List.mem_append, List.mem_singleton]
          exact or_iff_left hne_pair
        wram_exec [hzrb, hz1, hz0, hzu, hzv, hji, hm1, hm2, h1eq]
        refine ⟨⟨by wram_simp [hzm], by wram_simp [hz0], by wram_simp [hz1],
          by wram_simp [hzrb], by wram_simp [hzk], by wram_simp [hzu], by wram_simp [hzv],
          by wram_simp; simp only [hmem_take]; exact hzt5, ?_⟩, by wram_simp⟩
        intro r hrK hrJ hrP hr3 hr4 hr5
        wram_simp [hregs r hrK hrJ hrP hr3 hr4 hr5])
    (x := (((x.set rK es.length).set rJ 0).set rTmp5 0)) (by wram_simp; simp)
    ⟨rfl, by wram_simp [h0], by wram_simp [h1], by wram_simp [hrb], by wram_simp,
      by wram_simp [hu], by wram_simp [hv], by wram_simp; simp,
      fun r hrK hrJ _ _ _ hr5 ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro z ⟨⟨hzm, hz0, hz1, hzrb, hzk, hzu, hzv, hzt5, hregs⟩, hzj⟩
  rw [List.take_length] at hzt5
  by_cases hmem : (u, v) ∈ es
  · have ht5 : z.regs rTmp5 = 1 := by simp [hzt5, hmem]
    wram_exec [hz0, ht5]
    have hins : insertEdge (u, v) es = es := by simp [insertEdge, hmem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hins, hzm, hlen]
    · simp [hins, hzm, hed]
    · intro a _ _ _; simp [hzm]
    · intro r hrK hrJ hrP hr3 hr4 hr5
      wram_simp [hregs r hrK hrJ hrP hr3 hr4 hr5]
  · have ht5 : z.regs rTmp5 = 0 := by simp [hzt5, hmem]
    have hfitkk : Fits w (es.length + es.length) := hfit.of_le (by omega)
    have hfit2k1 : Fits w (es.length + es.length + 1) := hfit.of_le (by omega)
    have hfitaddr1 : Fits w (resBase + (es.length + es.length + 1)) := hfit.of_le (by omega)
    have hfitaddr2 : Fits w (resBase + (es.length + es.length + 1) + 1) := hfit.of_le (by omega)
    have hfitk1 : Fits w (es.length + 1) := hfit.of_le (by omega)
    wram_exec [hz0, hz1, hzrb, hzk, hzu, hzv, ht5]
    have hins : insertEdge (u, v) es = es ++ [(u, v)] := by simp [insertEdge, hmem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hins, List.length_append, List.length_singleton]
      wram_simp
    · rw [hins]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · have hne0 : resBase + 1 + 2 * i ≠ resBase := by omega
        have hne1 : resBase + 1 + 2 * i ≠ resBase + (es.length + es.length + 1) := by omega
        have hne2 : resBase + 1 + 2 * i ≠ resBase + (es.length + es.length + 1) + 1 := by omega
        have hne0' : resBase + 1 + 2 * i + 1 ≠ resBase := by omega
        have hne1' : resBase + 1 + 2 * i + 1 ≠ resBase + (es.length + es.length + 1) := by omega
        have hne2' : resBase + 1 + 2 * i + 1 ≠ resBase + (es.length + es.length + 1) + 1 := by
          omega
        obtain ⟨h0i, h1i⟩ := hed i hi'
        rw [List.getElem_append_left hi']
        wram_simp [hne0, hne1, hne2, hne0', hne1', hne2']
        rw [hzm]
        exact ⟨h0i, h1i⟩
      · have hne0 : resBase + 1 + 2 * es.length ≠ resBase := by omega
        have hne1 : resBase + 1 + 2 * es.length + 1 ≠ resBase := by omega
        have hne2 : resBase + 1 + 2 * es.length ≠ resBase + (es.length + es.length + 1) + 1 := by
          omega
        rw [List.getElem_append_right (le_rfl)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        wram_simp [hne0, hne1, hne2]
    · intro a ha0 ha1 ha2
      wram_simp
      have ha1' : a ≠ resBase + (es.length + es.length + 1) := by omega
      have ha2' : a ≠ resBase + (es.length + es.length + 1) + 1 := by omega
      simp [hzm]
    · intro r hrK hrJ hrP hr3 hr4 hr5
      wram_simp [hregs r hrK hrJ hrP hr3 hr4 hr5]

end CodePrimitives

end

end Papers.arxiv_2409_19773
