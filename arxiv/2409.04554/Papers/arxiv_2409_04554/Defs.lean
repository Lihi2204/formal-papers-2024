module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.Ring

/-!
# Networks, Periodic EV Traversability, Cut Families, and Covering Polytopes

Foundational graph, digraph, periodic EV traversability, Capar–Kuby–Gündüz–Çapar node-cut
families, and set-covering polytope definitions for `arXiv:2409.04554v2` (*The Strength of Flow
Refueling Location Problem Formulations and an Extension to Cyclic Routing*) under standard Lean
axioms. All declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `Network`, `DigraphNetwork`, `Network.toDigraphNetwork`, `Network.walkToArrowWalk`,
  `Network.roundTripWalk`, `Network.roundTripArrowWalk`: weighted undirected and directed
  transportation networks with nonnegative edge/arc lengths and symmetric round-trip embedding.
- `cyclicVert`, `cyclicStepLen`, `cyclicSegLen`, `DigraphNetwork.IsCycleTraversable`,
  `Network.IsWalkTraversable`, `halfBatteryLevel`, `Network.IsWalkHalfBatteryTraversable`:
  exact periodic repeated battery traversability for directed cycles and symmetric round-trip
  paths, plus the 50%-battery one-way model.
- `cycleCut`, `DigraphNetwork.cycleCutFamily`, `Network.walkCutFamily`, `aggCutFamilyOf`:
  disaggregated and aggregated node-cut families.
- `unitBox`, `binaryCube`, `stationSupport`, `minimalCutFamily`, `barP`, `unitCutPolytope`:
  covering polytopes $\bar{P}(C)$ and $U(C)$ and minimal cut subfamilies.

## Source correspondence

Foundational definitions for `main.tex`:

- Section 2: `Network`, `Network.walkCutFamily`,
  `aggCutFamilyOf`, `unitBox`, `binaryCube`, `minimalCutFamily`, `barP`, `unitCutPolytope`.
- Section 4: `DigraphNetwork`, `cyclicVert`, `cyclicStepLen`,
  `cyclicSegLen`, `DigraphNetwork.IsCycleTraversable`, `Network.IsWalkTraversable`,
  `halfBatteryLevel`, `Network.IsWalkHalfBatteryTraversable`, `cycleCut`,
  `DigraphNetwork.cycleCutFamily`.

## Formalization Notes

See `README.md#formalization-notes` for source claims whose formalizations require sharpened
hypotheses in downstream modules.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Undirected and directed weighted transportation networks -/

section Networks

/-- An undirected transportation network with symmetric nonnegative edge lengths. -/
@[ext]
structure Network (V : Type*) where
  /-- Underlying simple graph `(N, A)`. -/
  graph : SimpleGraph V
  /-- Length function on pairs of vertices. -/
  edgeLen : V → V → ℝ
  /-- Edge lengths are symmetric. -/
  edgeLen_symm : ∀ {u v : V}, edgeLen u v = edgeLen v u
  /-- Edge lengths are nonnegative. -/
  edgeLen_nonneg : ∀ {u v : V}, 0 ≤ edgeLen u v

/-- A directed transportation network with nonnegative arc lengths. -/
@[ext]
structure DigraphNetwork (V : Type*) where
  /-- Underlying directed graph `(N, A)`. -/
  digraph : Digraph V
  /-- Length function on ordered pairs of vertices. -/
  arcLen : V → V → ℝ
  /-- Arc lengths are nonnegative. -/
  arcLen_nonneg : ∀ {u v : V}, 0 ≤ arcLen u v

/-- Embed an undirected `Network V` as a symmetric `DigraphNetwork V`. -/
def Network.toDigraphNetwork {V : Type*} (net : Network V) : DigraphNetwork V where
  digraph := ⟨net.graph.Adj⟩
  arcLen := net.edgeLen
  arcLen_nonneg := net.edgeLen_nonneg

@[simp, grind =]
lemma Network.toDigraphNetwork_adj {V : Type*} (net : Network V) {u v : V} :
    net.toDigraphNetwork.digraph.Adj u v ↔ net.graph.Adj u v :=
  Iff.rfl

@[simp, grind =]
lemma Network.toDigraphNetwork_arcLen {V : Type*} (net : Network V) {u v : V} :
    net.toDigraphNetwork.arcLen u v = net.edgeLen u v :=
  rfl

/-- Convert an undirected graph walk to a directed `ArrowWalk` preserving vertex sequence. -/
def Network.walkToArrowWalk {V : Type*} (net : Network V) :
    ∀ {u v : V}, net.graph.Walk u v →
      ArrowWalk net.toDigraphNetwork.digraph.AdjHom u v
  | u, _, .nil => ArrowWalk.nil u
  | u, _, .cons h p => ((ArrowWalk.nil u).cons ⟨h⟩).comp (net.walkToArrowWalk p)

@[simp]
lemma Network.walkToArrowWalk_nil {V : Type*} (net : Network V) (u : V) :
    net.walkToArrowWalk (SimpleGraph.Walk.nil : net.graph.Walk u u) = ArrowWalk.nil u :=
  rfl

@[simp]
lemma Network.walkToArrowWalk_cons {V : Type*} (net : Network V) {u v w : V}
    (h : net.graph.Adj u v) (p : net.graph.Walk v w) :
    net.walkToArrowWalk (.cons h p) =
      ((ArrowWalk.nil u).cons ⟨h⟩).comp (net.walkToArrowWalk p) :=
  rfl

@[simp, grind =]
theorem Network.walkToArrowWalk_vertices {V : Type*} (net : Network V) :
    ∀ {u v : V} (w : net.graph.Walk u v), (net.walkToArrowWalk w).vertices = w.support
  | _, _, .nil => rfl
  | u, _, .cons h p => by
    rw [Network.walkToArrowWalk_cons, ArrowWalk.vertices_nil_cons_comp,
      Network.walkToArrowWalk_vertices net p, SimpleGraph.Walk.support_cons]

@[simp, grind =]
theorem Network.walkToArrowWalk_length {V : Type*} (net : Network V) {u v : V}
    (w : net.graph.Walk u v) : (net.walkToArrowWalk w).length = w.length := by
  have hv := congrArg List.length (net.walkToArrowWalk_vertices w)
  have h1 : (net.walkToArrowWalk w).vertices.length = (net.walkToArrowWalk w).length + 1 :=
    @Quiver.Path.vertices_length V ⟨net.toDigraphNetwork.digraph.AdjHom⟩ _ _ _
  have h2 : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  rw [hv, h2] at h1
  exact (Nat.succ_inj.mp h1).symm

/-- Injectivity of `walkToArrowWalk` on walks with the same endpoints. -/
theorem Network.walkToArrowWalk_injective {V : Type*} (net : Network V) {u v : V} :
    Function.Injective (net.walkToArrowWalk (u := u) (v := v)) := by
  intro w₁ w₂ h
  apply SimpleGraph.Walk.support_injective
  rw [← Network.walkToArrowWalk_vertices net w₁, ← Network.walkToArrowWalk_vertices net w₂, h]

/-- Symmetric round-trip walk `w ++ w.reverse` starting and ending at `o`. -/
def Network.roundTripWalk {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) : net.graph.Walk o o :=
  w.append w.reverse

lemma Network.roundTripWalk_def {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) : net.roundTripWalk w = w.append w.reverse :=
  rfl

@[simp, grind =]
lemma Network.roundTripWalk_length {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) : (net.roundTripWalk w).length = 2 * w.length := by
  rw [roundTripWalk_def, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  ring

/-- Injectivity of `roundTripWalk` on walks with fixed origin and destination. -/
theorem Network.roundTripWalk_injective {V : Type*} (net : Network V) {o dest : V} :
    Function.Injective (net.roundTripWalk (o := o) (dest := dest)) := by
  intro w₁ w₂ h
  have hlen : 2 * w₁.length = 2 * w₂.length := by
    rw [← net.roundTripWalk_length w₁, ← net.roundTripWalk_length w₂, h]
  have hlen' : w₁.length = w₂.length := by omega
  have hsup : (w₁.append w₁.reverse).support = (w₂.append w₂.reverse).support :=
    congrArg SimpleGraph.Walk.support h
  rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append] at hsup
  have htake := congrArg (List.take (w₁.length + 1)) hsup
  have hl1 : w₁.support.length = w₁.length + 1 := SimpleGraph.Walk.length_support w₁
  have hl2 : w₂.support.length = w₁.length + 1 := by
    rw [SimpleGraph.Walk.length_support, hlen']
  rw [List.take_left' hl1, List.take_left' hl2] at htake
  exact SimpleGraph.Walk.support_injective htake

/-- Symmetric round-trip walk viewed as a closed directed `ArrowWalk` from `o` to `o`. -/
def Network.roundTripArrowWalk {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) : ArrowWalk net.toDigraphNetwork.digraph.AdjHom o o :=
  net.walkToArrowWalk (net.roundTripWalk w)

lemma Network.roundTripArrowWalk_def {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) :
    net.roundTripArrowWalk w = net.walkToArrowWalk (net.roundTripWalk w) :=
  rfl

@[simp, grind =]
theorem Network.roundTripArrowWalk_length {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) : (net.roundTripArrowWalk w).length = 2 * w.length := by
  rw [roundTripArrowWalk_def, walkToArrowWalk_length, roundTripWalk_length]

@[simp, grind =]
theorem Network.roundTripArrowWalk_vertices {V : Type*} (net : Network V) {o dest : V}
    (w : net.graph.Walk o dest) :
    (net.roundTripArrowWalk w).vertices = (w.append w.reverse).support := by
  rw [roundTripArrowWalk_def, walkToArrowWalk_vertices, roundTripWalk_def]

/-- Injectivity of `roundTripArrowWalk` on walks with fixed origin and destination. -/
theorem Network.roundTripArrowWalk_injective {V : Type*} (net : Network V) {o dest : V} :
    Function.Injective (net.roundTripArrowWalk (o := o) (dest := dest)) :=
  fun _ _ h ↦ net.roundTripWalk_injective (net.walkToArrowWalk_injective h)

/-- Total edge length of a walk in an undirected network `net`. -/
def Network.walkLength {V : Type*} (net : Network V) :
    ∀ {u v : V}, net.graph.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => net.edgeLen u v + net.walkLength p

@[simp]
lemma Network.walkLength_nil {V : Type*} (net : Network V) (u : V) :
    net.walkLength (.nil : net.graph.Walk u u) = 0 :=
  rfl

@[simp]
lemma Network.walkLength_cons {V : Type*} (net : Network V) {u v w : V}
    (h : net.graph.Adj u v) (p : net.graph.Walk v w) :
    net.walkLength (.cons h p) = net.edgeLen u v + net.walkLength p :=
  rfl

/-- Walk lengths in `Network` are nonnegative. -/
theorem Network.walkLength_nonneg {V : Type*} (net : Network V) :
    ∀ {u v : V} (w : net.graph.Walk u v), 0 ≤ net.walkLength w
  | _, _, .nil => le_rfl
  | _, _, .cons _ p => add_nonneg net.edgeLen_nonneg (net.walkLength_nonneg p)

@[simp]
theorem Network.walkLength_append {V : Type*} (net : Network V) :
    ∀ {u v w : V} (p : net.graph.Walk u v) (q : net.graph.Walk v w),
      net.walkLength (p.append q) = net.walkLength p + net.walkLength q
  | _, _, _, .nil, q => by simp
  | _, _, _, .cons _ p, q => by simp [Network.walkLength_append, add_assoc]

@[simp]
theorem Network.walkLength_reverse {V : Type*} (net : Network V) :
    ∀ {u v : V} (p : net.graph.Walk u v), net.walkLength p.reverse = net.walkLength p
  | _, _, .nil => by simp
  | u, _, .cons (v := v) _ p => by
    simp only [SimpleGraph.Walk.reverse_cons, Network.walkLength_append,
      Network.walkLength_reverse net p, Network.walkLength_cons, Network.walkLength_nil,
      add_zero]
    rw [net.edgeLen_symm (u := u) (v := v), add_comm]

/-- Total arc length of a directed `ArrowWalk` in a directed network `dnet`. -/
def DigraphNetwork.walkLength {V : Type*} (dnet : DigraphNetwork V) {u : V} :
    ∀ {v : V}, ArrowWalk dnet.digraph.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t x p _ => dnet.walkLength p + dnet.arcLen t x

@[simp]
lemma DigraphNetwork.walkLength_nil {V : Type*} (dnet : DigraphNetwork V) (u : V) :
    dnet.walkLength (ArrowWalk.nil u) = 0 :=
  rfl

@[simp]
lemma DigraphNetwork.walkLength_cons {V : Type*} (dnet : DigraphNetwork V) {u v w : V}
    (p : ArrowWalk dnet.digraph.AdjHom u v) (e : dnet.digraph.AdjHom v w) :
    dnet.walkLength (p.cons e) = dnet.walkLength p + dnet.arcLen v w :=
  rfl

/-- Directed walk lengths in `DigraphNetwork` are nonnegative. -/
theorem DigraphNetwork.walkLength_nonneg {V : Type*} (dnet : DigraphNetwork V) {u v : V}
    (p : ArrowWalk dnet.digraph.AdjHom u v) : 0 ≤ dnet.walkLength p := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => exact add_nonneg ih dnet.arcLen_nonneg

@[simp]
theorem DigraphNetwork.walkLength_comp {V : Type*} (dnet : DigraphNetwork V) {u v w : V}
    (p : ArrowWalk dnet.digraph.AdjHom u v) (q : ArrowWalk dnet.digraph.AdjHom v w) :
    dnet.walkLength (p.comp q) = dnet.walkLength p + dnet.walkLength q := by
  induction q with
  | nil => simp [ArrowWalk.comp]
  | cons q e ih =>
    change dnet.walkLength ((p.comp q).cons e) = _
    rw [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_cons, ih, add_assoc]

@[simp]
theorem Network.walkLength_walkToArrowWalk {V : Type*} (net : Network V) :
    ∀ {u v : V} (w : net.graph.Walk u v),
      net.toDigraphNetwork.walkLength (net.walkToArrowWalk w) = net.walkLength w
  | _, _, .nil => rfl
  | u, _, .cons h p => by
    rw [Network.walkToArrowWalk_cons, DigraphNetwork.walkLength_comp,
      DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_nil, zero_add,
      Network.toDigraphNetwork_arcLen, Network.walkLength_walkToArrowWalk net p,
      Network.walkLength_cons]

end Networks

/-! ### Periodic indexing and EV traversability -/

section Traversability

/-- Vertex visited at periodic step `n : ℕ` along a closed directed walk `c`. -/
def cyclicVert {V : Type*} {Q : V → V → Type*} {o : V} (c : ArrowWalk Q o o) (n : ℕ) : V :=
  if h : 0 < c.length then
    c.vertices[n % c.length]'(by
      rw [ArrowWalk.vertices, @Quiver.Path.vertices_length V ⟨Q⟩]
      exact lt_trans (Nat.mod_lt n h) (Nat.lt_succ_self _))
  else o

lemma cyclicVert_def {V : Type*} {Q : V → V → Type*} {o : V} (c : ArrowWalk Q o o) (n : ℕ) :
    cyclicVert c n =
      if h : 0 < c.length then
        c.vertices[n % c.length]'(by
          rw [ArrowWalk.vertices, @Quiver.Path.vertices_length V ⟨Q⟩]
          exact lt_trans (Nat.mod_lt n h) (Nat.lt_succ_self _))
      else o :=
  rfl

@[simp]
lemma cyclicVert_zero {V : Type*} {Q : V → V → Type*} {o : V} (c : ArrowWalk Q o o) :
    cyclicVert c 0 = o := by
  rw [cyclicVert_def]
  split_ifs with h
  · simp [ArrowWalk.vertices]
  · rfl

@[simp]
theorem cyclicVert_mod_length {V : Type*} {Q : V → V → Type*} {o : V}
    (c : ArrowWalk Q o o) (n : ℕ) :
    cyclicVert c (n % c.length) = cyclicVert c n := by
  rw [cyclicVert_def, cyclicVert_def]
  split_ifs with h
  · simp
  · rfl

@[simp]
theorem cyclicVert_add_length {V : Type*} {Q : V → V → Type*} {o : V}
    (c : ArrowWalk Q o o) (n : ℕ) :
    cyclicVert c (n + c.length) = cyclicVert c n := by
  rw [← cyclicVert_mod_length c (n + c.length), Nat.add_mod_right, cyclicVert_mod_length]

theorem cyclicVert_eq_getElem_of_lt {V : Type*} {Q : V → V → Type*} {o : V}
    (c : ArrowWalk Q o o) {n : ℕ} (hn : n < c.length) (hbound : n < c.vertices.length) :
    cyclicVert c n = c.vertices[n]'hbound := by
  have hpos : 0 < c.length := lt_of_le_of_lt (Nat.zero_le n) hn
  rw [cyclicVert_def]
  split_ifs
  congr 1
  exact Nat.mod_eq_of_lt hn

theorem cyclicVert_eq_getElem_of_le {V : Type*} {Q : V → V → Type*} {o : V}
    (c : ArrowWalk Q o o) {n : ℕ} (hn : n ≤ c.length) (hbound : n < c.vertices.length) :
    cyclicVert c n = c.vertices[n]'hbound := by
  rcases Nat.lt_or_eq_of_le hn with hlt | rfl
  · exact cyclicVert_eq_getElem_of_lt c hlt hbound
  · have hlast : c.vertices.getLast? = some o := c.vertices_getLast?
    have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q⟩ o o c
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    have hlen : c.vertices.length - 1 = c.length := by
      rw [ArrowWalk.vertices, @Quiver.Path.vertices_length V ⟨Q⟩]
      simp
    have hlast_eq :
        c.vertices[c.vertices.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
          o := by
      rw [← List.getLast_eq_getElem hne]
      exact hlast
    have hv : c.vertices[c.length]'hbound = o := by
      calc c.vertices[c.length]'hbound
          = c.vertices[c.vertices.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
              Nat.one_pos) := by
            congr 1
            exact hlen.symm
        _ = o := hlast_eq
    rw [hv, show cyclicVert c c.length = cyclicVert c (0 + c.length) by simp,
      cyclicVert_add_length, cyclicVert_zero]

theorem cyclicVert_succ_adj {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (hc : 0 < c.length) (n : ℕ) :
    dnet.digraph.Adj (cyclicVert c n) (cyclicVert c (n + 1)) := by
  let r := n % c.length
  have hr : r < c.length := Nat.mod_lt n hc
  have hlenv : c.vertices.length = c.length + 1 := by
    rw [ArrowWalk.vertices, @Quiver.Path.vertices_length V ⟨dnet.digraph.AdjHom⟩]
  have hb0 : r < c.vertices.length := by omega
  have hb1 : r + 1 < c.vertices.length := by omega
  have h0 : cyclicVert c n = c.vertices[r]'hb0 := by
    rw [← cyclicVert_mod_length]
    exact cyclicVert_eq_getElem_of_lt c hr hb0
  have hmod : (n + 1) % c.length = (r + 1) % c.length := by simp [r, Nat.add_mod]
  have h1 : cyclicVert c (n + 1) = c.vertices[r + 1]'hb1 := by
    rw [← cyclicVert_mod_length c (n + 1), hmod, cyclicVert_mod_length]
    exact cyclicVert_eq_getElem_of_le c (Nat.succ_le_of_lt hr) hb1
  rw [h0, h1]
  exact List.isChain_iff_getElem.mp (Digraph.isChain_vertices c) r hb1

@[simp]
lemma cyclicVert_mem_vertices {V : Type*} {Q : V → V → Type*} {o : V}
    (c : ArrowWalk Q o o) (n : ℕ) :
    cyclicVert c n ∈ c.vertices := by
  rw [cyclicVert_def]
  split_ifs with h
  · exact List.getElem_mem _
  · exact @Quiver.Path.start_mem_vertices V ⟨Q⟩ o o c

/-- Arc length traversed on step `n → n + 1` along the periodic repetition of `c`. -/
def cyclicStepLen {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (n : ℕ) : ℝ :=
  if 0 < c.length then dnet.arcLen (cyclicVert c n) (cyclicVert c (n + 1)) else 0

lemma cyclicStepLen_def {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (n : ℕ) :
    cyclicStepLen dnet c n =
      if 0 < c.length then dnet.arcLen (cyclicVert c n) (cyclicVert c (n + 1)) else 0 :=
  rfl

lemma cyclicStepLen_nonneg {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (n : ℕ) :
    0 ≤ cyclicStepLen dnet c n := by
  rw [cyclicStepLen_def]
  split_ifs
  · exact dnet.arcLen_nonneg
  · exact le_rfl

@[simp]
lemma cyclicStepLen_mod_length {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (n : ℕ) :
    cyclicStepLen dnet c (n % c.length) = cyclicStepLen dnet c n := by
  rw [cyclicStepLen_def, cyclicStepLen_def]
  split_ifs with h
  · have hmod1 : (n % c.length + 1) % c.length = (n + 1) % c.length := by simp [Nat.add_mod]
    rw [cyclicVert_mod_length, ← cyclicVert_mod_length c (n % c.length + 1), hmod1,
      cyclicVert_mod_length]
  · rfl

@[simp]
theorem cyclicStepLen_add_length {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (n : ℕ) :
    cyclicStepLen dnet c (n + c.length) = cyclicStepLen dnet c n := by
  rw [← cyclicStepLen_mod_length dnet c (n + c.length), Nat.add_mod_right,
    cyclicStepLen_mod_length]

/-- Total arc length traversed between steps `a` and `b` (`Ico a b`) along the periodic walk `c`. -/
def cyclicSegLen {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (a b : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico a b, cyclicStepLen dnet c r

lemma cyclicSegLen_def {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (a b : ℕ) :
    cyclicSegLen dnet c a b = ∑ r ∈ Finset.Ico a b, cyclicStepLen dnet c r :=
  rfl

@[simp]
lemma cyclicSegLen_self {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (a : ℕ) :
    cyclicSegLen dnet c a a = 0 := by
  simp [cyclicSegLen_def]

lemma cyclicSegLen_nonneg {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (a b : ℕ) :
    0 ≤ cyclicSegLen dnet c a b := by
  rw [cyclicSegLen_def]
  exact Finset.sum_nonneg fun r _ ↦ cyclicStepLen_nonneg dnet c r

lemma cyclicSegLen_eq_add_succ {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {a b : ℕ} (hab : a ≤ b) :
    cyclicSegLen dnet c a (b + 1) = cyclicSegLen dnet c a b + cyclicStepLen dnet c b := by
  rw [cyclicSegLen_def, cyclicSegLen_def, Finset.sum_Ico_succ_top hab]

lemma cyclicSegLen_mono_left {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {a₁ a₂ b : ℕ} (h : a₁ ≤ a₂) :
    cyclicSegLen dnet c a₂ b ≤ cyclicSegLen dnet c a₁ b := by
  rw [cyclicSegLen_def, cyclicSegLen_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left h)
    fun r _ _ ↦ cyclicStepLen_nonneg dnet c r

lemma cyclicSegLen_add_right_shift {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (a k m : ℕ) :
    cyclicSegLen dnet c (a + k) (a + k + m) =
      ∑ r ∈ Finset.range m, cyclicStepLen dnet c (a + k + r) := by
  rw [cyclicSegLen_def]
  simpa using Finset.sum_Ico_eq_sum_range (f := fun r ↦ cyclicStepLen dnet c r) (a + k) (a + k + m)

theorem cyclicSegLen_congr_mod {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {a b : ℕ} (hab : a % c.length = b % c.length)
    (m : ℕ) :
    cyclicSegLen dnet c a (a + m) = cyclicSegLen dnet c b (b + m) := by
  rw [cyclicSegLen_def, cyclicSegLen_def, Finset.sum_Ico_eq_sum_range,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← cyclicStepLen_mod_length dnet c (a + r), ← cyclicStepLen_mod_length dnet c (b + r),
    Nat.add_mod a r, Nat.add_mod b r, hab]

/-- A closed directed walk `c` is *repeatedly traversable* with travel range `d` and charging
stations at `S` if at least one vertex on `c` hosts a station and there is an infinite periodic
battery trace `b : ℕ → ℝ` remaining in `[0, d]` under full recharging at `S`. -/
def DigraphNetwork.IsCycleTraversable {V : Type*} (dnet : DigraphNetwork V) (d : ℝ) (S : Set V)
    {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) : Prop :=
  (∃ v ∈ c.vertices, v ∈ S) ∧
    ∃ b : ℕ → ℝ,
      (∀ n, 0 ≤ b n ∧ b n ≤ d) ∧
      (∀ n,
        (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
        (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n))

lemma DigraphNetwork.isCycleTraversable_def {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    (S : Set V) {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) :
    dnet.IsCycleTraversable d S c =
      ((∃ v ∈ c.vertices, v ∈ S) ∧
        ∃ b : ℕ → ℝ,
          (∀ n, 0 ≤ b n ∧ b n ≤ d) ∧
          (∀ n,
            (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
            (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n))) :=
  rfl

@[simp, grind =]
lemma DigraphNetwork.isCycleTraversable_iff {V : Type*} {dnet : DigraphNetwork V} {d : ℝ}
    {S : Set V} {o : V} {c : ArrowWalk dnet.digraph.AdjHom o o} :
    dnet.IsCycleTraversable d S c ↔
      (∃ v ∈ c.vertices, v ∈ S) ∧
        ∃ b : ℕ → ℝ,
          (∀ n, 0 ≤ b n ∧ b n ≤ d) ∧
          (∀ n,
            (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
            (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n)) :=
  Iff.rfl

theorem DigraphNetwork.isCycleTraversable_iff_ite {V : Type*} {dnet : DigraphNetwork V} {d : ℝ}
    {S : Set V} [DecidablePred (· ∈ S)] {o : V} {c : ArrowWalk dnet.digraph.AdjHom o o} :
    dnet.IsCycleTraversable d S c ↔
      (∃ v ∈ c.vertices, v ∈ S) ∧
        ∃ b : ℕ → ℝ,
          (∀ n, 0 ≤ b n ∧ b n ≤ d) ∧
          (∀ n, b (n + 1) = (if cyclicVert c n ∈ S then d else b n) - cyclicStepLen dnet c n) := by
  rw [DigraphNetwork.isCycleTraversable_iff]
  refine and_congr_right fun _ ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ ?_
  by_cases hn : cyclicVert c n ∈ S <;> simp [hn]

/-- An undirected `o`-to-`dest` walk `w` is *repeatedly traversable* under symmetric routing when
its round-trip closed walk `w ++ w.reverse` is repeatedly traversable. -/
def Network.IsWalkTraversable {V : Type*} (net : Network V) (d : ℝ) (S : Set V) {o dest : V}
    (w : net.graph.Walk o dest) : Prop :=
  net.toDigraphNetwork.IsCycleTraversable d S (net.roundTripArrowWalk w)

lemma Network.isWalkTraversable_def {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) :
    net.IsWalkTraversable d S w =
      net.toDigraphNetwork.IsCycleTraversable d S (net.roundTripArrowWalk w) :=
  rfl

@[simp, grind =]
lemma Network.isWalkTraversable_iff {V : Type*} {net : Network V} {d : ℝ} {S : Set V}
    {o dest : V} {w : net.graph.Walk o dest} :
    net.IsWalkTraversable d S w ↔
      net.toDigraphNetwork.IsCycleTraversable d S (net.roundTripArrowWalk w) :=
  Iff.rfl

/-- One-way half-battery level before optional recharging upon arriving at step `n` of walk `w`,
starting from `d / 2` at the origin. -/
noncomputable def halfBatteryLevel {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) : ℕ → ℝ
  | 0 => d / 2
  | n + 1 => by
    classical
    exact (if w.getVert n ∈ S then d else halfBatteryLevel net d S w n) -
      net.edgeLen (w.getVert n) (w.getVert (n + 1))

@[simp]
lemma halfBatteryLevel_zero {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) :
    halfBatteryLevel net d S w 0 = d / 2 :=
  rfl

@[simp]
lemma halfBatteryLevel_succ_of_mem {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) {n : ℕ} (hn : w.getVert n ∈ S) :
    halfBatteryLevel net d S w (n + 1) = d - net.edgeLen (w.getVert n) (w.getVert (n + 1)) := by
  classical
  simp [halfBatteryLevel, hn]

@[simp]
lemma halfBatteryLevel_succ_of_notMem {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) {n : ℕ} (hn : w.getVert n ∉ S) :
    halfBatteryLevel net d S w (n + 1) =
      halfBatteryLevel net d S w n - net.edgeLen (w.getVert n) (w.getVert (n + 1)) := by
  classical
  simp [halfBatteryLevel, hn]

lemma halfBatteryLevel_succ {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) (n : ℕ) [Decidable (w.getVert n ∈ S)] :
    halfBatteryLevel net d S w (n + 1) =
      (if w.getVert n ∈ S then d else halfBatteryLevel net d S w n) -
        net.edgeLen (w.getVert n) (w.getVert (n + 1)) := by
  by_cases hn : w.getVert n ∈ S <;> simp [hn]

/-- One-way half-battery traversability criterion (Arslan et al. 2014): starting at `o` with
50% charge `d / 2`, visiting at least one charging station along `w`, keeping battery `≥ 0` at every
node, and finishing at `dest` (after optional recharge at `dest`) with at least `d / 2`. -/
def Network.IsWalkHalfBatteryTraversable {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) : Prop :=
  (∃ v ∈ w.support, v ∈ S) ∧
    (∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n) ∧
    ((dest ∈ S ∧ d / 2 ≤ d) ∨ (dest ∉ S ∧ d / 2 ≤ halfBatteryLevel net d S w w.length))

lemma Network.isWalkHalfBatteryTraversable_def {V : Type*} (net : Network V) (d : ℝ) (S : Set V)
    {o dest : V} (w : net.graph.Walk o dest) :
    net.IsWalkHalfBatteryTraversable d S w =
      ((∃ v ∈ w.support, v ∈ S) ∧
        (∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n) ∧
        ((dest ∈ S ∧ d / 2 ≤ d) ∨ (dest ∉ S ∧ d / 2 ≤ halfBatteryLevel net d S w w.length))) :=
  rfl

@[simp, grind =]
lemma Network.isWalkHalfBatteryTraversable_iff {V : Type*} {net : Network V} {d : ℝ} {S : Set V}
    {o dest : V} {w : net.graph.Walk o dest} :
    net.IsWalkHalfBatteryTraversable d S w ↔
      (∃ v ∈ w.support, v ∈ S) ∧
        (∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n) ∧
        ((dest ∈ S ∧ d / 2 ≤ d) ∨ (dest ∉ S ∧ d / 2 ≤ halfBatteryLevel net d S w w.length)) :=
  Iff.rfl

theorem Network.isWalkHalfBatteryTraversable_iff_ite {V : Type*} {net : Network V} {d : ℝ}
    {S : Set V} {o dest : V} [Decidable (dest ∈ S)] {w : net.graph.Walk o dest} :
    net.IsWalkHalfBatteryTraversable d S w ↔
      (∃ v ∈ w.support, v ∈ S) ∧
        (∀ n ≤ w.length, 0 ≤ halfBatteryLevel net d S w n) ∧
        d / 2 ≤ if dest ∈ S then d else halfBatteryLevel net d S w w.length := by
  rw [Network.isWalkHalfBatteryTraversable_iff]
  by_cases h : dest ∈ S <;> simp [h]

end Traversability

/-! ### Capar–Kuby–Gündüz–Çapar cut families -/

section Cuts

/-- Node cut corresponding to arc `i` of a closed directed walk `c`: all vertices reached within
distance `≤ d` backwards along the periodic walk `c` ending at step `i.1 + 1`. -/
noncomputable def cycleCut {V : Type*} (dnet : DigraphNetwork V) (d : ℝ) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) (i : Fin c.length) : Finset V := by
  classical
  exact ((Finset.range c.length).filter fun m ↦
      cyclicSegLen dnet c (c.length + i.1 - m) (c.length + i.1 + 1) ≤ d).image
    fun m ↦ cyclicVert c (c.length + i.1 - m)

@[simp, grind =]
theorem mem_cycleCut_iff {V : Type*} {dnet : DigraphNetwork V} {d : ℝ} {o : V}
    {c : ArrowWalk dnet.digraph.AdjHom o o} {i : Fin c.length} {v : V} :
    v ∈ cycleCut dnet d c i ↔
      ∃ m < c.length,
        cyclicSegLen dnet c (c.length + i.1 - m) (c.length + i.1 + 1) ≤ d ∧
        cyclicVert c (c.length + i.1 - m) = v := by
  classical
  simp [cycleCut, and_assoc]

/-- Family $C^{\mathrm{disagg}}_c$ of node cuts characterizing repeated traversability of a
closed walk `c` (degenerating to `{ {o} }` for the zero-length walk). -/
noncomputable def DigraphNetwork.cycleCutFamily {V : Type*} (dnet : DigraphNetwork V) (d : ℝ)
    {o : V} (c : ArrowWalk dnet.digraph.AdjHom o o) : Finset (Finset V) := by
  classical
  exact if c.length = 0 then {{o}}
    else (Finset.univ : Finset (Fin c.length)).image (cycleCut dnet d c)

@[simp]
theorem mem_cycleCutFamily_iff {V : Type*} {dnet : DigraphNetwork V} {d : ℝ} {o : V}
    {c : ArrowWalk dnet.digraph.AdjHom o o} {S : Finset V} :
    S ∈ dnet.cycleCutFamily d c ↔
      (c.length = 0 ∧ S = {o}) ∨ (0 < c.length ∧ ∃ i : Fin c.length, cycleCut dnet d c i = S) := by
  classical
  rw [DigraphNetwork.cycleCutFamily]
  by_cases h0 : c.length = 0
  · simp [h0]
  · have hpos : 0 < c.length := Nat.pos_of_ne_zero h0
    simp only [h0, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and, false_and,
      hpos, false_or]

lemma DigraphNetwork.cycleCutFamily_def {V : Type*} (dnet : DigraphNetwork V) (d : ℝ) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) [DecidableEq V] :
    dnet.cycleCutFamily d c =
      if c.length = 0 then {{o}}
      else (Finset.univ : Finset (Fin c.length)).image (cycleCut dnet d c) := by
  ext S
  by_cases h0 : c.length = 0
  · simp [mem_cycleCutFamily_iff, h0, eq_comm]
  · simp [mem_cycleCutFamily_iff, h0, Nat.pos_of_ne_zero h0]

/-- Family $C^{\mathrm{disagg}}_w$ of node cuts characterizing symmetric repeated traversability
of an undirected `o`-to-`dest` walk `w`. -/
noncomputable def Network.walkCutFamily {V : Type*} (net : Network V) (d : ℝ) {o dest : V}
    (w : net.graph.Walk o dest) : Finset (Finset V) :=
  net.toDigraphNetwork.cycleCutFamily d (net.roundTripArrowWalk w)

lemma Network.walkCutFamily_def {V : Type*} (net : Network V) (d : ℝ) {o dest : V}
    (w : net.graph.Walk o dest) :
    net.walkCutFamily d w =
      net.toDigraphNetwork.cycleCutFamily d (net.roundTripArrowWalk w) :=
  rfl

@[simp, grind =]
lemma Network.mem_walkCutFamily_iff {V : Type*} {net : Network V} {d : ℝ} {o dest : V}
    {w : net.graph.Walk o dest} {S : Finset V} :
    S ∈ net.walkCutFamily d w ↔
      S ∈ net.toDigraphNetwork.cycleCutFamily d (net.roundTripArrowWalk w) :=
  Iff.rfl

/-- Aggregated node-cut family
$C^{\mathrm{agg}}_q = \{ \bigcup_{r \in R_q} S_r : S_r \in C^{\mathrm{disagg}}_r \}$. -/
noncomputable def aggCutFamilyOf {V α : Type*} (R : Finset α) (C : α → Finset (Finset V)) :
    Finset (Finset V) := by
  classical
  exact (R.pi C).image fun f ↦ R.attach.biUnion fun r ↦ f r.1 r.2

@[simp, grind =]
theorem mem_aggCutFamilyOf_iff {V α : Type*} {R : Finset α} {C : α → Finset (Finset V)}
    {S : Finset V} :
    S ∈ aggCutFamilyOf R C ↔
      ∃ f : ∀ r ∈ R, Finset V,
        (∀ r (hr : r ∈ R), f r hr ∈ C r) ∧
        ∀ v, v ∈ S ↔ ∃ (r : α) (hr : r ∈ R), v ∈ f r hr := by
  classical
  rw [aggCutFamilyOf, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, Finset.mem_pi.mp hf, fun v ↦ ?_⟩
    simp [Finset.mem_biUnion]
  · rintro ⟨f, hf, hS⟩
    refine ⟨f, Finset.mem_pi.mpr hf, ?_⟩
    ext v
    simp [Finset.mem_biUnion, hS v]

theorem mem_aggCutFamilyOf_iff_biUnion {V α : Type*} [DecidableEq V] {R : Finset α}
    {C : α → Finset (Finset V)} {S : Finset V} :
    S ∈ aggCutFamilyOf R C ↔
      ∃ f : ∀ r ∈ R, Finset V,
        (∀ r (hr : r ∈ R), f r hr ∈ C r) ∧
        S = R.attach.biUnion (fun r ↦ f r.1 r.2) := by
  rw [mem_aggCutFamilyOf_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.ext_iff]
  simp [Finset.mem_biUnion]

end Cuts

/-! ### Polytopes and minimal cut subfamilies -/

section Polytopes

/-- The `[0, 1]^V` unit hypercube in `V → ℝ`. -/
def unitBox (V : Type*) : Set (V → ℝ) := {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1}

lemma unitBox_def (V : Type*) : unitBox V = {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := rfl

@[simp, grind =]
lemma mem_unitBox_iff {V : Type*} {x : V → ℝ} :
    x ∈ unitBox V ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 :=
  Iff.rfl

/-- The `{0, 1}^V` binary cube in `V → ℝ`. -/
def binaryCube (V : Type*) : Set (V → ℝ) := {x | ∀ j, x j = 0 ∨ x j = 1}

lemma binaryCube_def (V : Type*) : binaryCube V = {x | ∀ j, x j = 0 ∨ x j = 1} := rfl

@[simp, grind =]
lemma mem_binaryCube_iff {V : Type*} {x : V → ℝ} :
    x ∈ binaryCube V ↔ ∀ j, x j = 0 ∨ x j = 1 :=
  Iff.rfl

lemma binaryCube_subset_unitBox (V : Type*) : binaryCube V ⊆ unitBox V := by
  intro x hx j
  rcases hx j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Support `{j | x j = 1}` of charging stations opened by a placement vector `x : V → ℝ`. -/
def stationSupport {V : Type*} (x : V → ℝ) : Set V := {j | x j = 1}

lemma stationSupport_def {V : Type*} (x : V → ℝ) : stationSupport x = {j | x j = 1} := rfl

@[simp, grind =]
lemma mem_stationSupport_iff {V : Type*} {x : V → ℝ} {j : V} :
    j ∈ stationSupport x ↔ x j = 1 :=
  Iff.rfl

/-- Subfamily `C'` of inclusion-minimal node sets in `C`. -/
def minimalCutFamily {V : Type*} (C : Set (Finset V)) : Set (Finset V) :=
  {S ∈ C | ∀ T ∈ C, T ⊆ S → T = S}

lemma minimalCutFamily_def {V : Type*} (C : Set (Finset V)) :
    minimalCutFamily C = {S ∈ C | ∀ T ∈ C, T ⊆ S → T = S} :=
  rfl

@[simp, grind =]
lemma mem_minimalCutFamily_iff {V : Type*} {C : Set (Finset V)} {S : Finset V} :
    S ∈ minimalCutFamily C ↔ S ∈ C ∧ ∀ T ∈ C, T ⊆ S → T = S :=
  Iff.rfl

/-- Demand-covering polytope
$\bar{P}(C) = \{ (x, y) \in [0, 1]^{|N| + 1} : \sum_{j \in S} x_j \ge y \ \forall S \in C \}$. -/
def barP {V : Type*} (C : Set (Finset V)) : Set ((V → ℝ) × ℝ) :=
  {p | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∀ S ∈ C, p.2 ≤ ∑ j ∈ S, p.1 j}

lemma barP_def {V : Type*} (C : Set (Finset V)) :
    barP C = {p | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∀ S ∈ C, p.2 ≤ ∑ j ∈ S, p.1 j} :=
  rfl

@[simp, grind =]
lemma mem_barP_iff {V : Type*} {C : Set (Finset V)} {p : (V → ℝ) × ℝ} :
    p ∈ barP C ↔ p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∀ S ∈ C, p.2 ≤ ∑ j ∈ S, p.1 j :=
  Iff.rfl

/-- Fiber set-covering polytope
$U(C) = \{ x \in [0, 1]^{|N|} : \sum_{j \in S} x_j \ge 1 \ \forall S \in C \}$. -/
def unitCutPolytope {V : Type*} (C : Set (Finset V)) : Set (V → ℝ) :=
  {x | x ∈ unitBox V ∧ ∀ S ∈ C, 1 ≤ ∑ j ∈ S, x j}

lemma unitCutPolytope_def {V : Type*} (C : Set (Finset V)) :
    unitCutPolytope C = {x | x ∈ unitBox V ∧ ∀ S ∈ C, 1 ≤ ∑ j ∈ S, x j} :=
  rfl

@[simp, grind =]
lemma mem_unitCutPolytope_iff {V : Type*} {C : Set (Finset V)} {x : V → ℝ} :
    x ∈ unitCutPolytope C ↔ x ∈ unitBox V ∧ ∀ S ∈ C, 1 ≤ ∑ j ∈ S, x j :=
  Iff.rfl

end Polytopes

end Papers.arxiv_2409_04554
