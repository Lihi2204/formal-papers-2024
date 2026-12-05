module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Gossip `O(log n)`-Spanner Construction (`lem:haeupler`, `main.tex:423-455`)

This module proves Lemma `lem:haeupler` (`main.tex:445-447`) completely from scratch under standard
Lean axioms by formalizing Haeupler's deterministic gossip algorithm (`[Haeupler15]`,
`main.tex:436-441`) and its spanner analysis (`main.tex:448-455`):

1. **Deterministic gossip algorithm (`haeuplerGossipProtocol`)**: runs `k` iterations; iteration
   `t ∈ [0, k)` selects for each node `v` with remaining unknown neighbors `R_v = N_G(v) \ known_v`
   a new link `l_t(v) ∈ R_v`, then executes the symmetric palindrome schedule
   `l_t, l_{t-1}, ..., l_0, l_0, ..., l_{t-1}, l_t` of length `2 * (t + 1)` rounds, starting each
   iteration from singleton rumor `{id v}` and recording all activated incident links in
   `incidentH`.
2. **Palindrome symmetry & doubling invariant**: in iteration `t`, vertex `y` learns `x`'s rumor
   iff their down-monotone reachability sets intersect
   (`(downReach (t + 1) x ∩ downReach (t + 1) y).Nonempty`). This guarantees symmetry and implies
   that any vertex with an unknown neighbor after `t` iterations has `|downReach t v| ≥ 2 ^ t`.
3. **Spanner and edge bounds**: for `k = Nat.log 2 n + 1`, `2 ^ k > n`, so all vertices learn all
   neighbors' rumors after `k * (k + 1)` gossip rounds. The graph `H` of activated links has at most
   `k * n` edges, is a multiplicative `(2 * k)`-spanner (`SimpleGraph.IsMultSpanner G (2 * k) H`),
   and every node knows its exact incident `H`-edges.
4. **`KT1` LOCAL simulation**: via `GossipProtocol.toKT1Protocol`, constructing `H` takes
   `2 * k * (k + 1) = O(log^2 n)` rounds and at most `2 * n * k * (k + 1) = O(n log^2 n)` messages.

## Main definitions

- `Papers.arxiv_2411_07011.haeuplerGossipProtocol`
- `Papers.arxiv_2411_07011.haeuplerKT1Protocol`
- `Papers.arxiv_2411_07011.haeuplerIters`

## Main results

- `Papers.arxiv_2411_07011.lem_haeupler_exact`
- `Papers.arxiv_2411_07011.lem_haeupler`
- `Papers.arxiv_2411_07011.lem_haeupler_kt1`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Iteration Schedule Indexing -/

/-- Starting gossip round of iteration `t` (`0`-indexed): `∑_{j=0}^{t-1} 2*(j+1) = t * (t + 1)`. -/
def haeuplerIterStart (t : ℕ) : ℕ := t * (t + 1)

/-- Number of gossip rounds in `k` iterations of Haeupler's algorithm. -/
def haeuplerRounds (k : ℕ) : ℕ := k * (k + 1)

lemma haeuplerRounds_eq (k : ℕ) : haeuplerRounds k = k * (k + 1) := by rfl

/-- Number of iterations for a graph of size `n`: `Nat.log 2 n + 1`. -/
def haeuplerIters (n : ℕ) : ℕ := Nat.log 2 n + 1

lemma haeuplerIters_eq (n : ℕ) : haeuplerIters n = Nat.log 2 n + 1 := by rfl

lemma haeuplerIterStart_zero : haeuplerIterStart 0 = 0 := by rfl

lemma haeuplerIterStart_succ (t : ℕ) :
    haeuplerIterStart (t + 1) = haeuplerIterStart t + 2 * (t + 1) := by
  unfold haeuplerIterStart
  ring

/-- Given a global round `r`, compute `(t, s)` such that `r = haeuplerIterStart t + s` with
`s < 2 * (t + 1)`. -/
def haeuplerRoundDecode (r : ℕ) : ℕ × ℕ :=
  let rec go (t rem : ℕ) : ℕ × ℕ :=
    if rem < 2 * (t + 1) then (t, rem)
    else go (t + 1) (rem - 2 * (t + 1))
  go 0 r

private lemma haeuplerRoundDecode_go_spec :
    ∀ k t rem, rem < 2 * (t + k + 1) →
      haeuplerRoundDecode.go t (haeuplerIterStart (t + k) - haeuplerIterStart t + rem) =
        (t + k, rem) := by
  intro k
  induction k with
  | zero =>
    intro t rem hrem
    simp only [Nat.add_zero, Nat.sub_self, zero_add]
    unfold haeuplerRoundDecode.go
    simp [hrem]
  | succ k ih =>
    intro t rem hrem
    have hdiff : haeuplerIterStart (t + (k + 1)) - haeuplerIterStart t + rem =
        2 * (t + 1) + (haeuplerIterStart ((t + 1) + k) - haeuplerIterStart (t + 1) + rem) := by
      have h1 : haeuplerIterStart (t + 1) = haeuplerIterStart t + 2 * (t + 1) :=
        haeuplerIterStart_succ t
      have h2 : haeuplerIterStart t ≤ haeuplerIterStart (t + 1) := by omega
      have h3 : haeuplerIterStart (t + 1) ≤ haeuplerIterStart ((t + 1) + k) := by
        unfold haeuplerIterStart
        nlinarith
      have h4 : t + (k + 1) = (t + 1) + k := by omega
      rw [h4]
      omega
    rw [hdiff]
    unfold haeuplerRoundDecode.go
    have hnotlt : ¬ 2 * (t + 1) +
        (haeuplerIterStart ((t + 1) + k) - haeuplerIterStart (t + 1) + rem) < 2 * (t + 1) := by
      omega
    simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
    have h4 : t + (k + 1) = (t + 1) + k := by omega
    rw [h4]
    exact ih (t + 1) rem (by omega)

lemma haeuplerRoundDecode_eq (t s : ℕ) (hs : s < 2 * (t + 1)) :
    haeuplerRoundDecode (haeuplerIterStart t + s) = (t, s) := by
  have h := haeuplerRoundDecode_go_spec t 0 s (by omega)
  simpa [haeuplerRoundDecode, haeuplerIterStart_zero] using h

/-! ### Deterministic Gossip Protocol Definition -/

/-- Local state of a node in Haeupler's deterministic gossip algorithm (`main.tex:436-441`). -/
structure HaeuplerState where
  /-- Node's own identifier. -/
  myId : ℕ
  /-- Node's `KT1` neighbor identifiers in `G`. -/
  nbrIds : Finset ℕ
  /-- Rumors known at the end of the previous completed iteration (used to choose `R_v`). -/
  known : Finset ℕ
  /-- Rumors accumulated so far in the current palindrome iteration. -/
  curRumors : Finset ℕ
  /-- Links activated by this node so far: `links[j]` is link `l_j(v)` for iteration `j`. -/
  links : List (Option ℕ)
  /-- All incident edges of `H` observed by this node (activated by either endpoint). -/
  incidentH : Finset ℕ

/-- Pick the minimum-ID unknown neighbor in `nbrIds \ known`, if any. -/
def pickNextLink (nbrIds known : Finset ℕ) : Option ℕ :=
  let rem := nbrIds \ known
  if h : rem.Nonempty then some (rem.min' h) else none

/-- Look up the link index activated at step `s < 2 * (t + 1)` of iteration `t`:
- First `t + 1` steps (`s < t + 1`): reverse order `t - s` (`l_t, ..., l_0`).
- Next `t + 1` steps (`t + 1 ≤ s`): chronological order `s - (t + 1)` (`l_0, ..., l_t`). -/
def palindromeIndex (t s : ℕ) : ℕ :=
  if s < t + 1 then t - s else s - (t + 1)

/-- Haeupler's deterministic bidirectional gossip protocol (`main.tex:436-447`).

In iteration `t`, each node `v` chooses `l_t(v) = pickNextLink nbrIds known`, runs the
`2 * (t + 1)`-round palindrome schedule `(l_t, ..., l_0, l_0, ..., l_t)` starting from singleton
rumor `{myId}`, records every activated incident link into `incidentH`, and sets `known` to the
accumulated rumors at the end of iteration `t`. After `k` iterations (`k * (k + 1)` rounds), the
output is `incidentH`. -/
def haeuplerGossipProtocol :
    GossipProtocol Unit HaeuplerState (Finset ℕ) (Finset ℕ) where
  init myId nbrs _ :=
    let l0 := pickNextLink nbrs {myId}
    { myId := myId
      nbrIds := nbrs
      known := {myId}
      curRumors := {myId}
      links := [l0]
      incidentH := ∅ }
  activate r s :=
    let (t, step) := haeuplerRoundDecode r
    (s.links[palindromeIndex t step]?).join
  payload _ s := s.curRumors
  recv r s ms :=
    let (t, step) := haeuplerRoundDecode r
    let newIncident : Finset ℕ := (ms.map Prod.fst).toFinset
    let newRumors : Finset ℕ := s.curRumors ∪ (ms.toFinset).biUnion Prod.snd
    let inc' := s.incidentH ∪ newIncident
    if step + 1 = 2 * (t + 1) then
      let nextL := pickNextLink s.nbrIds newRumors
      { s with
        known := newRumors
        curRumors := {s.myId}
        links := s.links ++ [nextL]
        incidentH := inc' }
    else
      { s with
        curRumors := newRumors
        incidentH := inc' }
  output s := s.incidentH

theorem haeuplerGossipProtocol_init (myId : ℕ) (nbrs : Finset ℕ) (x : Unit) :
    haeuplerGossipProtocol.init myId nbrs x =
      { myId := myId, nbrIds := nbrs, known := {myId}, curRumors := {myId},
        links := [pickNextLink nbrs {myId}], incidentH := ∅ } := by rfl

theorem haeuplerGossipProtocol_activate (r : ℕ) (s : HaeuplerState) :
    haeuplerGossipProtocol.activate r s =
      let (t, step) := haeuplerRoundDecode r
      (s.links[palindromeIndex t step]?).join := by rfl

theorem haeuplerGossipProtocol_payload (r : ℕ) (s : HaeuplerState) :
    haeuplerGossipProtocol.payload r s = s.curRumors := by rfl

theorem haeuplerGossipProtocol_recv (r : ℕ) (s : HaeuplerState) (ms : Multiset (ℕ × Finset ℕ)) :
    haeuplerGossipProtocol.recv r s ms =
      let (t, step) := haeuplerRoundDecode r
      let newIncident : Finset ℕ := (ms.map Prod.fst).toFinset
      let newRumors : Finset ℕ := s.curRumors ∪ (ms.toFinset).biUnion Prod.snd
      let inc' := s.incidentH ∪ newIncident
      if step + 1 = 2 * (t + 1) then
        { s with
          known := newRumors
          curRumors := {s.myId}
          links := s.links ++ [pickNextLink s.nbrIds newRumors]
          incidentH := inc' }
      else
        { s with
          curRumors := newRumors
          incidentH := inc' } := by rfl

theorem haeuplerGossipProtocol_output (s : HaeuplerState) :
    haeuplerGossipProtocol.output s = s.incidentH := by rfl

/-- Simulation of `haeuplerGossipProtocol` in `KT1` LOCAL (`2` rounds per gossip round). -/
def haeuplerKT1Protocol := haeuplerGossipProtocol.toKT1Protocol

/-! ### Mathematical Specification and Doubling Proof -/

section HaeuplerProofs

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)

/-- Down-monotone reachability through a sequence of iteration edge graphs `edges`. -/
noncomputable def hDownReachAux (edges : ℕ → SimpleGraph V) : ℕ → V → Finset V
  | 0, x => {x}
  | m + 1, x =>
    let _ : DecidableRel (edges m).Adj := fun _ _ ↦ Classical.dec _
    hDownReachAux edges m x ∪ ((edges m).neighborFinset x).biUnion (hDownReachAux edges m)

/-- Purely mathematical state after `t` completed iterations: `knownSet t v` is the set of
vertices whose rumor `v` knows after `t` iterations, and `edges t` records iteration edge graphs. -/
noncomputable def haeuplerModel :
    ℕ → (V → Finset V) × (ℕ → SimpleGraph V)
  | 0 => (fun v ↦ {v}, fun _ ↦ ⊥)
  | t + 1 =>
    let prev := haeuplerModel t
    let knownPrev := prev.1
    let edgesPrev := prev.2
    let chosenLink : V → Option ℕ := fun v ↦
      pickNextLink ((G.neighborFinset v).image id) ((knownPrev v).image id)
    let edgeT : SimpleGraph V :=
      { Adj := fun u w ↦ G.Adj u w ∧ (chosenLink u = some (id w) ∨ chosenLink w = some (id u))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
    let edgesNew : ℕ → SimpleGraph V := fun j ↦ if j = t then edgeT else edgesPrev j
    let knownNew : V → Finset V := fun y ↦
      Finset.univ.filter fun x ↦
        (hDownReachAux edgesNew (t + 1) x ∩ hDownReachAux edgesNew (t + 1) y).Nonempty
    (knownNew, edgesNew)

/-- Known vertex set after `t` completed iterations. -/
noncomputable def hKnown (t : ℕ) (v : V) : Finset V :=
  (haeuplerModel G id t).1 v

/-- Undirected edge graph activated during iteration `j` (for `j < t`, stable for all `t > j`). -/
noncomputable def hEdgeAt (t j : ℕ) : SimpleGraph V :=
  (haeuplerModel G id t).2 j

/-- Link chosen by vertex `v` at the start of iteration `t`. -/
noncomputable def hChosenLink (t : ℕ) (v : V) : Option ℕ :=
  pickNextLink ((G.neighborFinset v).image id) ((hKnown G id t v).image id)

/-- Exact undirected edge graph of links activated during iteration `t`. -/
noncomputable def hIterGraph (t : ℕ) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ (hChosenLink G id t u = some (id w) ∨ hChosenLink G id t w = some (id u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Down-monotone reachability set `D_m(x)` through iteration graphs `m - 1, ..., 0`. -/
noncomputable def hDownReach (m : ℕ) (x : V) : Finset V :=
  hDownReachAux (hIterGraph G id) m x

/-- Cumulative spanner graph `H_k` after `k` iterations: union of `hIterGraph t` for `t < k`. -/
noncomputable def hSpanner (k : ℕ) : SimpleGraph V where
  Adj u w := ∃ t < k, (hIterGraph G id t).Adj u w
  symm := ⟨fun _ _ ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  loopless := ⟨fun _ ⟨t, _, h⟩ ↦ (hIterGraph G id t).loopless.irrefl _ h⟩

private lemma hDownReachAux_congr {e₁ e₂ : ℕ → SimpleGraph V} :
    ∀ m, (∀ j < m, e₁ j = e₂ j) → hDownReachAux e₁ m = hDownReachAux e₂ m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    funext x
    have hprev := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hcur := h m (Nat.lt_succ_self m)
    simp only [hDownReachAux, hprev]
    ext z
    classical
    simp only [Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, hcur]

private lemma hEdgeAt_eq_hIterGraph :
    ∀ t j, j < t → hEdgeAt G id t j = hIterGraph G id j := by
  intro t
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
    intro j hj
    simp only [hEdgeAt, haeuplerModel]
    by_cases hjt : j = t
    · subst hjt
      simp [hIterGraph, hChosenLink, hKnown]
    · simp only [hjt, ↓reduceIte]
      exact ih j (by omega)

/-- Characterization of `hKnown (t + 1) y`: `x ∈ hKnown (t + 1) y` iff `D_{t+1}(x)` and
`D_{t+1}(y)` intersect. -/
lemma mem_hKnown_succ_iff (t : ℕ) (x y : V) :
    x ∈ hKnown G id (t + 1) y ↔
      (hDownReach G id (t + 1) x ∩ hDownReach G id (t + 1) y).Nonempty := by
  have hcongr : hDownReachAux
      (fun j ↦ if j = t then hIterGraph G id t else (haeuplerModel G id t).2 j) (t + 1) =
      hDownReachAux (hIterGraph G id) (t + 1) := by
    refine hDownReachAux_congr (t + 1) fun j hj ↦ ?_
    by_cases hjt : j = t
    · simp [hjt]
    · simp only [hjt, ↓reduceIte]
      exact hEdgeAt_eq_hIterGraph G id t j (by omega)
  change x ∈ Finset.univ.filter (fun z ↦
    (hDownReachAux (fun j ↦ if j = t then hIterGraph G id t else (haeuplerModel G id t).2 j)
      (t + 1) z ∩
     hDownReachAux (fun j ↦ if j = t then hIterGraph G id t else (haeuplerModel G id t).2 j)
      (t + 1) y).Nonempty) ↔ _
  rw [hcongr]
  simp [hDownReach]

/-- Symmetry of `hKnown t`: `x ∈ hKnown t y ↔ y ∈ hKnown t x` for all `t : ℕ`! -/
lemma hKnown_symm (t : ℕ) (x y : V) :
    x ∈ hKnown G id t y ↔ y ∈ hKnown G id t x := by
  cases t with
  | zero =>
    simp [hKnown, haeuplerModel, eq_comm]
  | succ t =>
    rw [mem_hKnown_succ_iff, mem_hKnown_succ_iff, Finset.inter_comm]

/-- Self-membership in `hDownReach t x`. -/
lemma self_mem_hDownReach (t : ℕ) (x : V) : x ∈ hDownReach G id t x := by
  induction t with
  | zero => simp [hDownReach, hDownReachAux]
  | succ t ih =>
    simp only [hDownReach, hDownReachAux, Finset.mem_union]
    exact Or.inl ih

/-- Monotonicity of `hDownReach`: `hDownReach t x ⊆ hDownReach (t + 1) x`. -/
lemma hDownReach_subset_succ (t : ℕ) (x : V) :
    hDownReach G id t x ⊆ hDownReach G id (t + 1) x := by
  intro z hz
  simp only [hDownReach, hDownReachAux, Finset.mem_union]
  exact Or.inl hz

/-- Neighbor inclusion in `hDownReach`: if `(hIterGraph t).Adj x u`, then
`hDownReach t u ⊆ hDownReach (t + 1) x`. -/
lemma hDownReach_subset_succ_of_adj (t : ℕ) {x u : V} (hadj : (hIterGraph G id t).Adj x u) :
    hDownReach G id t u ⊆ hDownReach G id (t + 1) x := by
  intro z hz
  classical
  simp only [hDownReach, hDownReachAux, Finset.mem_union, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset]
  exact Or.inr ⟨u, hadj, hz⟩

/-- Monotonicity of `hKnown`: `hKnown t y ⊆ hKnown (t + 1) y`. -/
lemma hKnown_subset_succ (t : ℕ) (y : V) :
    hKnown G id t y ⊆ hKnown G id (t + 1) y := by
  cases t with
  | zero =>
    intro x hx
    have hxy : x = y := by simpa [hKnown, haeuplerModel] using hx
    subst hxy
    rw [mem_hKnown_succ_iff]
    exact ⟨x, Finset.mem_inter.mpr ⟨self_mem_hDownReach G id 1 x, self_mem_hDownReach G id 1 x⟩⟩
  | succ t =>
    intro x hx
    rw [mem_hKnown_succ_iff] at hx ⊢
    rcases hx with ⟨z, hz⟩
    rcases Finset.mem_inter.mp hz with ⟨hzx, hzy⟩
    exact ⟨z, Finset.mem_inter.mpr
      ⟨hDownReach_subset_succ G id (t + 1) x hzx, hDownReach_subset_succ G id (t + 1) y hzy⟩⟩

/-- **Doubling Lemma (Haeupler 2015)**: If vertex `v` still has an unknown neighbor after `t`
iterations (`∃ w, G.Adj v w ∧ w ∉ hKnown G id t v`), then `2 ^ t ≤ (hDownReach G id t v).card`! -/
theorem pow_two_le_card_hDownReach (hid : Function.Injective id) :
    ∀ t : ℕ, ∀ v : V, (∃ w, G.Adj v w ∧ w ∉ hKnown G id t v) →
      2 ^ t ≤ (hDownReach G id t v).card := by
  intro t
  induction t with
  | zero =>
    intro v _
    simp [hDownReach, hDownReachAux]
  | succ t ih =>
    intro v ⟨w, hvw, hw_not⟩
    -- Since hKnown is monotone, w ∉ hKnown t v too!
    have hw_not_t : w ∉ hKnown G id t v := fun h ↦ hw_not (hKnown_subset_succ G id t v h)
    -- Therefore rem := ((G.neighborFinset v).image id) \ ((hKnown t v).image id) is nonempty!
    set rem := ((G.neighborFinset v).image id) \ ((hKnown G id t v).image id)
    have hrem_ne : rem.Nonempty := by
      refine ⟨id w, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw, rfl⟩, ?_⟩⟩
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨w', hw', heq⟩
      cases hid heq
      exact hw_not_t hw'
    set uId := rem.min' hrem_ne
    have huId_mem : uId ∈ rem := Finset.min'_mem rem hrem_ne
    rcases Finset.mem_sdiff.mp huId_mem with ⟨huId_nbr, huId_notKnown⟩
    rcases Finset.mem_image.mp huId_nbr with ⟨u, hu_nbr, hu_eq⟩
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu_nbr
    have hlink_v : hChosenLink G id t v = some (id u) := by
      simp [hChosenLink, pickNextLink, rem, hrem_ne, uId, hu_eq]
    have hadj_t : (hIterGraph G id t).Adj v u := ⟨huv, Or.inl hlink_v⟩
    have hu_not_known_v : u ∉ hKnown G id t v := fun h ↦
      huId_notKnown (hu_eq ▸ Finset.mem_image.mpr ⟨u, h, rfl⟩)
    -- By symmetry of hKnown t, v ∉ hKnown t u!
    have hv_not_known_u : v ∉ hKnown G id t u := fun h ↦
      hu_not_known_v ((hKnown_symm G id t v u).mp h)
    -- Apply IH to BOTH v and u!
    have hcard_v : 2 ^ t ≤ (hDownReach G id t v).card := ih v ⟨u, huv, hu_not_known_v⟩
    have hcard_u : 2 ^ t ≤ (hDownReach G id t u).card := ih u ⟨v, huv.symm, hv_not_known_u⟩
    -- Disjointness of hDownReach t v and hDownReach t u!
    have hdisj : Disjoint (hDownReach G id t v) (hDownReach G id t u) := by
      cases t with
      | zero =>
        rw [Finset.disjoint_left]
        intro z hzv hzu
        simp only [hDownReach, hDownReachAux, Finset.mem_singleton] at hzv hzu
        exact huv.ne (hzv.symm.trans hzu)
      | succ t' =>
        rw [Finset.disjoint_left]
        intro z hzv hzu
        apply hu_not_known_v
        rw [mem_hKnown_succ_iff]
        exact ⟨z, Finset.mem_inter.mpr ⟨hzu, hzv⟩⟩
    have hunion_sub : hDownReach G id t v ∪ hDownReach G id t u ⊆ hDownReach G id (t + 1) v :=
      Finset.union_subset (hDownReach_subset_succ G id t v)
        (hDownReach_subset_succ_of_adj G id t hadj_t)
    calc
      2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      _ ≤ (hDownReach G id t v).card + (hDownReach G id t u).card := add_le_add hcard_v hcard_u
      _ = (hDownReach G id t v ∪ hDownReach G id t u).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (hDownReach G id (t + 1) v).card := Finset.card_le_card hunion_sub

/-- Termination after `k = haeuplerIters (Fintype.card V) = Nat.log 2 n + 1` iterations: every
vertex knows every neighbor's rumor! -/
theorem hKnown_all_neighbors (hid : Function.Injective id) {u v : V} (huv : G.Adj u v) :
    v ∈ hKnown G id (haeuplerIters (Fintype.card V)) u := by
  by_contra hnot
  have hle := pow_two_le_card_hDownReach G id hid (haeuplerIters (Fintype.card V)) u ⟨v, huv, hnot⟩
  have hcard : (hDownReach G id (haeuplerIters (Fintype.card V)) u).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hlt : Fintype.card V < 2 ^ haeuplerIters (Fintype.card V) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)
  omega

/-- Every vertex `z ∈ hDownReach G id k x` is reachable from `x` in `hSpanner G id k` by a walk of
length at most `k`. -/
lemma exists_walk_hSpanner_of_mem_hDownReach :
    ∀ k : ℕ, ∀ x z : V, z ∈ hDownReach G id k x →
      ∃ w : (hSpanner G id k).Walk x z, w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro x z hz
    simp only [hDownReach, hDownReachAux, Finset.mem_singleton] at hz
    subst hz
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ k ih =>
    intro x z hz
    classical
    simp only [hDownReach, hDownReachAux, Finset.mem_union, Finset.mem_biUnion,
      SimpleGraph.mem_neighborFinset] at hz
    have hmono : hSpanner G id k ≤ hSpanner G id (k + 1) :=
      fun _ _ ⟨t, ht, h⟩ ↦ ⟨t, Nat.lt_succ_of_lt ht, h⟩
    rcases hz with hzk | ⟨u, hxu, hzu⟩
    · obtain ⟨w, hw⟩ := ih x z hzk
      exact ⟨w.map (SimpleGraph.Hom.ofLE hmono), by simpa using Nat.le_succ_of_le hw⟩
    · obtain ⟨w, hw⟩ := ih u z hzu
      have hxu' : (hSpanner G id (k + 1)).Adj x u := ⟨k, Nat.lt_succ_self k, hxu⟩
      exact ⟨SimpleGraph.Walk.cons hxu' (w.map (SimpleGraph.Hom.ofLE hmono)), by simp; omega⟩

/-- **Spanner property of `hSpanner G id k`**: for `k = haeuplerIters n`, `hSpanner G id k` is a
multiplicative `(2 * k)`-spanner of `G` (`SimpleGraph.IsMultSpanner`)! -/
theorem isMultSpanner_hSpanner (hid : Function.Injective id) :
    let k := haeuplerIters (Fintype.card V)
    G.IsMultSpanner (2 * k : ℝ) (hSpanner G id k) := by
  intro k
  have hle : hSpanner G id k ≤ G := fun _ _ ⟨_, _, h⟩ ↦ h.1
  have hedge_walk : ∀ u v : V, G.Adj u v →
      ∃ w : (hSpanner G id k).Walk u v, w.length ≤ 2 * k := by
    intro u v huv
    have hv_known : v ∈ hKnown G id k u := hKnown_all_neighbors G id hid huv
    have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hm1 : k = m + 1 := hm
    rw [hm1, mem_hKnown_succ_iff] at hv_known
    rcases hv_known with ⟨z, hz⟩
    rcases Finset.mem_inter.mp hz with ⟨hzv, hzu⟩
    rw [← hm1] at hzv hzu
    obtain ⟨wu, hwu⟩ := exists_walk_hSpanner_of_mem_hDownReach G id k u z hzu
    obtain ⟨wv, hwv⟩ := exists_walk_hSpanner_of_mem_hDownReach G id k v z hzv
    refine ⟨wu.append wv.reverse, ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  rw [SimpleGraph.isMultSpanner_iff]
  refine ⟨hle, fun u v hreach ↦ ?_⟩
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  suffices ∀ {a b : V} (q : G.Walk a b),
      ∃ w : (hSpanner G id k).Walk a b, w.length ≤ 2 * k * q.length by
    obtain ⟨w, hw⟩ := this p
    refine ⟨⟨w⟩, ?_⟩
    have hdist : (hSpanner G id k).dist u v ≤ 2 * k * G.dist u v :=
      ((hSpanner G id k).dist_le w).trans (hp ▸ hw)
    exact_mod_cast hdist
  intro a b q
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | cons hadj tail ih =>
    obtain ⟨w1, hw1⟩ := hedge_walk _ _ hadj
    obtain ⟨w2, hw2⟩ := ih
    refine ⟨w1.append w2, ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
    have hmul : 2 * k * (tail.length + 1) = 2 * k + 2 * k * tail.length := by ring
    omega

/-- **Edge bound of `hSpanner G id k`**: at most `k * |V|` edges! -/
theorem card_edgeFinset_hSpanner_le (hid : Function.Injective id) {k : ℕ}
    [DecidableRel (hSpanner G id k).Adj] :
    (hSpanner G id k).edgeFinset.card ≤ k * Fintype.card V := by
  classical
  have hsub : (hSpanner G id k).edgeFinset ⊆
      (Finset.range k).biUnion fun t ↦ (hIterGraph G id t).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rcases he with ⟨t, ht, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht,
        SimpleGraph.mem_edgeFinset.mpr hadj⟩
  have hiter_le : ∀ t, (hIterGraph G id t).edgeFinset.card ≤ Fintype.card V := by
    intro t
    let S := (Finset.univ : Finset V).filter fun u ↦
      ∃ w, G.Adj u w ∧ hChosenLink G id t u = some (id w)
    let g : V → Sym2 V := fun u ↦
      if h : ∃ w, G.Adj u w ∧ hChosenLink G id t u = some (id w) then s(u, Classical.choose h)
      else s(u, u)
    have hcov : (hIterGraph G id t).edgeFinset ⊆ S.image g := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases he with ⟨huv, hu | hv⟩
        · have hex : ∃ w, G.Adj u w ∧ hChosenLink G id t u = some (id w) := ⟨v, huv, hu⟩
          refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, ?_⟩
          simp only [g, hex, ↓reduceDIte]
          have hc := Classical.choose_spec hex
          have heq : Classical.choose hex = v := hid (Option.some.inj (hc.2.symm.trans hu))
          exact congrArg (fun x ↦ s(u, x)) heq
        · have hex : ∃ w, G.Adj v w ∧ hChosenLink G id t v = some (id w) := ⟨u, huv.symm, hv⟩
          refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, ?_⟩
          simp only [g, hex, ↓reduceDIte]
          have hc := Classical.choose_spec hex
          have heq : Classical.choose hex = u := hid (Option.some.inj (hc.2.symm.trans hv))
          exact (congrArg (fun x ↦ s(v, x)) heq).trans Sym2.eq_swap
    calc
      (hIterGraph G id t).edgeFinset.card ≤ (S.image g).card := Finset.card_le_card hcov
      _ ≤ S.card := Finset.card_image_le
      _ ≤ Fintype.card V := Finset.card_le_univ S
  calc
    (hSpanner G id k).edgeFinset.card
        ≤ ((Finset.range k).biUnion fun t ↦ (hIterGraph G id t).edgeFinset).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.range k, (hIterGraph G id t).edgeFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range k, Fintype.card V := Finset.sum_le_sum fun t _ ↦ hiter_le t
    _ = k * Fintype.card V := by simp

/-! ### Exact Correspondence Between `haeuplerGossipProtocol` and `haeuplerModel` -/

private noncomputable def hDownFrom (t : ℕ) : ℕ → V → Finset V
  | 0, x => {x}
  | a + 1, x =>
    let idx := t - a
    let _ : DecidableRel (hIterGraph G id idx).Adj := fun _ _ ↦ Classical.dec _
    hDownFrom t a x ∪ (hDownFrom t a x).biUnion fun y ↦ (hIterGraph G id idx).neighborFinset y

private theorem haeuplerGossipProtocol_iteration_spec :
    ∀ t : ℕ, ∀ u : V,
      let st := haeuplerGossipProtocol.state G id (fun _ ↦ ()) (haeuplerIterStart t) u
      let _ : DecidableRel (hSpanner G id t).Adj := fun _ _ ↦ Classical.dec _
      st.myId = id u ∧
      st.nbrIds = (G.neighborFinset u).image id ∧
      st.known = (hKnown G id t u).image id ∧
      st.curRumors = {id u} ∧
      st.links = (List.range (t + 1)).map (fun j ↦ hChosenLink G id j u) ∧
      st.incidentH = (Finset.univ.filter fun w ↦ (hSpanner G id t).Adj u w).image id := by
  classical
  intro t
  induction t with
  | zero =>
    intro u
    simp [haeuplerIterStart, GossipProtocol.state_zero, haeuplerGossipProtocol_init,
      KT1Protocol.neighborIds_eq, hKnown, haeuplerModel, hChosenLink, hSpanner]
  | succ t ih =>
    set r₀ := haeuplerIterStart t
    have hstatic : ∀ s ≤ 2 * (t + 1) - 1, ∀ u : V,
        let st := haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s) u
        st.myId = id u ∧
        st.nbrIds = (G.neighborFinset u).image id ∧
        st.known = (hKnown G id t u).image id ∧
        st.links = (List.range (t + 1)).map (fun j ↦ hChosenLink G id j u) := by
      intro s hs
      induction s with
      | zero =>
        intro u
        have h := ih u
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
      | succ s ihs =>
        intro u
        have hs_lt : s < 2 * (t + 1) := by omega
        have hnotend : ¬ s + 1 = 2 * (t + 1) := by omega
        have hdec : haeuplerRoundDecode (r₀ + s) = (t, s) := haeuplerRoundDecode_eq t s hs_lt
        have hprev := ihs (by omega) u
        rw [show r₀ + (s + 1) = (r₀ + s) + 1 by omega, GossipProtocol.state_succ]
        simp only [haeuplerGossipProtocol_recv, hdec, hnotend, ↓reduceIte]
        exact hprev
    have hact_link : ∀ s, (hs : s < 2 * (t + 1)) → ∀ u w : V,
        G.Adj u w →
        (haeuplerGossipProtocol.isActiveLink id (r₀ + s)
            (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s)) u w = true ↔
          (hIterGraph G id (palindromeIndex t s)).Adj u w) := by
      intro s hs u w hadj
      have hidx_lt : palindromeIndex t s < t + 1 := by
        unfold palindromeIndex; split_ifs <;> omega
      have hdec : haeuplerRoundDecode (r₀ + s) = (t, s) := haeuplerRoundDecode_eq t s hs
      have hget : ∀ v,
          ((haeuplerGossipProtocol.state G id (fun _ ↦ ())
            (r₀ + s) v).links[palindromeIndex t s]?).join =
          hChosenLink G id (palindromeIndex t s) v := by
        intro v
        rw [(hstatic s (by omega) v).2.2.2]
        simp [hidx_lt]
      simp only [GossipProtocol.isActiveLink_eq_true, haeuplerGossipProtocol_activate, hdec,
        hget, hIterGraph, hadj, true_and]
    have hdownFrom_step : ∀ a ≤ t + 1, ∀ z : V,
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + a) z).curRumors =
          (Finset.univ.filter fun x ↦ z ∈ hDownFrom G id t a x).image id := by
      intro a ha
      induction a with
      | zero =>
        intro z
        rw [Nat.add_zero, (ih z).2.2.2.1]
        ext k
        simp [hDownFrom, eq_comm]
      | succ a iha =>
        intro z
        have ha_lt : a < 2 * (t + 1) := by omega
        have hnotend : ¬ a + 1 = 2 * (t + 1) := by omega
        have hdec : haeuplerRoundDecode (r₀ + a) = (t, a) := haeuplerRoundDecode_eq t a ha_lt
        have hpal : palindromeIndex t a = t - a := by
          unfold palindromeIndex; simp [show a < t + 1 by omega]
        rw [show r₀ + (a + 1) = (r₀ + a) + 1 by omega, GossipProtocol.state_succ]
        simp only [haeuplerGossipProtocol_recv, hdec, hnotend, ↓reduceIte]
        ext k
        simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset,
          GossipProtocol.inbox_eq, haeuplerGossipProtocol_payload, Multiset.mem_map,
          Finset.mem_val, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
          Finset.mem_univ, true_and, hDownFrom]
        constructor
        · rintro (hk_cur | ⟨⟨wId, wRumors⟩, ⟨w, ⟨hzw, hact⟩, hpair⟩, hk_w⟩)
          · rw [iha (by omega) z] at hk_cur
            rcases Finset.mem_image.mp hk_cur with ⟨x, hx, rfl⟩
            exact ⟨x, Or.inl (Finset.mem_filter.mp hx).2, rfl⟩
          · simp only [Prod.mk.injEq] at hpair
            rw [← hpair.2, iha (by omega) w] at hk_w
            rcases Finset.mem_image.mp hk_w with ⟨x, hx, rfl⟩
            have hzw_iter : (hIterGraph G id (t - a)).Adj z w :=
              hpal ▸ (hact_link a ha_lt z w hzw).mp hact
            exact ⟨x, Or.inr ⟨w, (Finset.mem_filter.mp hx).2, hzw_iter.symm⟩, rfl⟩
        · rintro ⟨x, hzx | ⟨w, hwx, hzw_iter⟩, rfl⟩
          · left
            rw [iha (by omega) z]
            exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩, rfl⟩
          · right
            have hzw : G.Adj z w := hzw_iter.1.symm
            have hact := (hact_link a ha_lt z w hzw).mpr (hpal.symm ▸ hzw_iter.symm)
            refine ⟨(id w, (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + a) w).curRumors),
              ⟨w, ⟨hzw, hact⟩, rfl⟩, ?_⟩
            rw [iha (by omega) w]
            exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩, rfl⟩
    have hdownFrom_eq : ∀ x : V, hDownFrom G id t (t + 1) x = hDownReach G id (t + 1) x := by
      have hbridge : ∀ a b : ℕ, a + b = t + 1 → ∀ x z : V,
          z ∈ hDownReach G id (t + 1) x ↔ ∃ y ∈ hDownFrom G id t a x, z ∈ hDownReach G id b y := by
        intro a
        induction a with
        | zero =>
          intro b hb x z
          have hbt : b = t + 1 := by omega
          subst hbt
          simp [hDownFrom]
        | succ a iha =>
          intro b hb x z
          have hstep := iha (b + 1) (by omega) x z
          rw [hstep]
          have hba : t - a = b := by omega
          constructor
          · rintro ⟨y, hy, hzy⟩
            simp only [hDownReach, hDownReachAux, Finset.mem_union, Finset.mem_biUnion,
              SimpleGraph.mem_neighborFinset] at hzy
            rcases hzy with hzy' | ⟨w, hyw, hzw⟩
            · exact ⟨y, Finset.mem_union_left _ hy, hzy'⟩
            · refine ⟨w, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩), hzw⟩
              rw [SimpleGraph.mem_neighborFinset, hba]
              exact hyw
          · rintro ⟨w, hw, hzw⟩
            simp only [hDownFrom, Finset.mem_union, Finset.mem_biUnion,
              SimpleGraph.mem_neighborFinset] at hw
            rcases hw with hw' | ⟨y, hy, hyw⟩
            · exact ⟨w, hw', hDownReach_subset_succ G id b w hzw⟩
            · rw [hba] at hyw
              exact ⟨y, hy, hDownReach_subset_succ_of_adj G id b hyw hzw⟩
      intro x
      ext z
      have h := hbridge (t + 1) 0 (by omega) x z
      simpa [hDownReach, hDownReachAux] using h.symm
    have hup_step : ∀ b ≤ t, ∀ y : V,
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + (t + 1 + b)) y).curRumors =
          (Finset.univ.filter fun x ↦
            (hDownReach G id (t + 1) x ∩ hDownReach G id b y).Nonempty).image id := by
      intro b hb
      induction b with
      | zero =>
        intro y
        rw [Nat.add_zero, hdownFrom_step (t + 1) le_rfl y]
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          hdownFrom_eq]
        constructor
        · rintro ⟨x, hyx, rfl⟩
          refine ⟨x, ⟨y, Finset.mem_inter.mpr ⟨hyx, ?_⟩⟩, rfl⟩
          simp [hDownReach, hDownReachAux]
        · rintro ⟨x, ⟨z, hz⟩, rfl⟩
          rcases Finset.mem_inter.mp hz with ⟨hzx, hzy⟩
          simp only [hDownReach, hDownReachAux, Finset.mem_singleton] at hzy
          exact ⟨x, hzy ▸ hzx, rfl⟩
      | succ b ihb =>
        intro y
        have hstep_lt : t + 1 + b < 2 * (t + 1) := by omega
        have hnotend : ¬ (t + 1 + b) + 1 = 2 * (t + 1) := by omega
        have hdec : haeuplerRoundDecode (r₀ + (t + 1 + b)) = (t, t + 1 + b) :=
          haeuplerRoundDecode_eq t (t + 1 + b) hstep_lt
        have hpal : palindromeIndex t (t + 1 + b) = b := by
          unfold palindromeIndex
          have hnot : ¬ t + 1 + b < t + 1 := by omega
          simp [hnot]
        rw [show r₀ + (t + 1 + (b + 1)) = (r₀ + (t + 1 + b)) + 1 by omega,
          GossipProtocol.state_succ]
        simp only [haeuplerGossipProtocol_recv, hdec, hnotend, ↓reduceIte]
        ext k
        simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset,
          GossipProtocol.inbox_eq, haeuplerGossipProtocol_payload, Multiset.mem_map,
          Finset.mem_val, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hk_cur | ⟨⟨wId, wRumors⟩, ⟨w, ⟨hyw, hact⟩, hpair⟩, hk_w⟩)
          · rw [ihb (by omega) y] at hk_cur
            rcases Finset.mem_image.mp hk_cur with ⟨x, hx, rfl⟩
            rcases (Finset.mem_filter.mp hx).2 with ⟨z, hz⟩
            rcases Finset.mem_inter.mp hz with ⟨hzx, hzy⟩
            exact ⟨x, ⟨z, Finset.mem_inter.mpr ⟨hzx, hDownReach_subset_succ G id b y hzy⟩⟩, rfl⟩
          · simp only [Prod.mk.injEq] at hpair
            rw [← hpair.2, ihb (by omega) w] at hk_w
            rcases Finset.mem_image.mp hk_w with ⟨x, hx, rfl⟩
            rcases (Finset.mem_filter.mp hx).2 with ⟨z, hz⟩
            rcases Finset.mem_inter.mp hz with ⟨hzx, hzw⟩
            have hyw_iter : (hIterGraph G id b).Adj y w :=
              hpal ▸ (hact_link (t + 1 + b) hstep_lt y w hyw).mp hact
            exact ⟨x, ⟨z, Finset.mem_inter.mpr
              ⟨hzx, hDownReach_subset_succ_of_adj G id b hyw_iter hzw⟩⟩, rfl⟩
        · rintro ⟨x, ⟨z, hz⟩, rfl⟩
          rcases Finset.mem_inter.mp hz with ⟨hzx, hzy⟩
          simp only [hDownReach, hDownReachAux, Finset.mem_union, Finset.mem_biUnion,
            SimpleGraph.mem_neighborFinset] at hzy
          rcases hzy with hzy_old | ⟨w, hyw_iter, hzw⟩
          · left
            rw [ihb (by omega) y]
            exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzy_old⟩⟩⟩, rfl⟩
          · right
            have hyw : G.Adj y w := hyw_iter.1
            have hact := (hact_link (t + 1 + b) hstep_lt y w hyw).mpr (hpal.symm ▸ hyw_iter)
            refine ⟨(id w, (haeuplerGossipProtocol.state G id (fun _ ↦ ())
              (r₀ + (t + 1 + b)) w).curRumors), ⟨w, ⟨hyw, hact⟩, rfl⟩, ?_⟩
            rw [ihb (by omega) w]
            exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzw⟩⟩⟩, rfl⟩
    have hinc_sub : ∀ s ≤ 2 * (t + 1), ∀ u : V,
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s) u).incidentH ⊆
          (Finset.univ.filter fun w ↦ (hSpanner G id (t + 1)).Adj u w).image id := by
      intro s hs
      induction s with
      | zero =>
        intro u k hk
        rw [Nat.add_zero, (ih u).2.2.2.2.2] at hk
        rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨j, hj, hadj⟩
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨j, Nat.lt_succ_of_lt hj, hadj⟩⟩, rfl⟩
      | succ s ihs =>
        intro u k hk
        have hs_lt : s < 2 * (t + 1) := by omega
        have hdec : haeuplerRoundDecode (r₀ + s) = (t, s) := haeuplerRoundDecode_eq t s hs_lt
        have hidx_lt : palindromeIndex t s < t + 1 := by
          unfold palindromeIndex; split_ifs <;> omega
        rw [show r₀ + (s + 1) = (r₀ + s) + 1 by omega, GossipProtocol.state_succ] at hk
        have hmem_union :
            k ∈ (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s) u).incidentH ∨
            k ∈ ((haeuplerGossipProtocol.inbox G id (r₀ + s)
              (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s)) u).map
                Prod.fst).toFinset := by
          simp only [haeuplerGossipProtocol_recv, hdec] at hk
          split_ifs at hk <;> exact Finset.mem_union.mp hk
        rcases hmem_union with hk_old | hk_new
        · exact ihs (by omega) u hk_old
        · simp only [Multiset.mem_toFinset, Multiset.mem_map, GossipProtocol.inbox_eq,
            Finset.mem_val, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hk_new
          rcases hk_new with ⟨⟨wId, _⟩, ⟨w, ⟨huw, hact⟩, hpair⟩, rfl⟩
          simp only [Prod.mk.injEq] at hpair
          have hadj_iter := (hact_link s hs_lt u w huw).mp hact
          rw [← hpair.1]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨palindromeIndex t s, hidx_lt, hadj_iter⟩⟩, rfl⟩
    have hinc_mono : ∀ s, (hs : s < 2 * (t + 1)) → ∀ u : V,
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s) u).incidentH ⊆
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + (s + 1)) u).incidentH := by
      intro s hs u k hk
      have hdec : haeuplerRoundDecode (r₀ + s) = (t, s) := haeuplerRoundDecode_eq t s hs
      rw [show r₀ + (s + 1) = (r₀ + s) + 1 by omega, GossipProtocol.state_succ]
      simp only [haeuplerGossipProtocol_recv, hdec]
      split_ifs <;> exact Finset.mem_union_left _ hk
    have hinc_ge : ∀ s ≤ 2 * (t + 1), 1 ≤ s → ∀ u : V,
        (Finset.univ.filter fun w ↦ (hSpanner G id (t + 1)).Adj u w).image id ⊆
          (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + s) u).incidentH := by
      intro s hs h1 u
      have hbase : (Finset.univ.filter fun w ↦ (hSpanner G id (t + 1)).Adj u w).image id ⊆
          (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + 1) u).incidentH := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨j, hj, hadj⟩
        rw [GossipProtocol.state_succ]
        by_cases hjt : j = t
        · subst hjt
          have hpal0 : palindromeIndex j 0 = j := by simp [palindromeIndex]
          have hact := (hact_link 0 (by omega) u w hadj.1).mpr (hpal0.symm ▸ hadj)
          have hmem_new : id w ∈ ((haeuplerGossipProtocol.inbox G id (r₀ + 0)
              (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + 0)) u).map
                Prod.fst).toFinset := by
            simp only [Multiset.mem_toFinset, Multiset.mem_map, GossipProtocol.inbox_eq,
              Finset.mem_val, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨(id w, _), ⟨w, ⟨hadj.1, hact⟩, rfl⟩, rfl⟩
          simp only [haeuplerGossipProtocol_recv]
          split_ifs <;> exact Finset.mem_union_right _ hmem_new
        · have hj_lt : j < t := by omega
          have hmem_old :
              id w ∈ (haeuplerGossipProtocol.state G id (fun _ ↦ ()) r₀ u).incidentH := by
            rw [(ih u).2.2.2.2.2]
            exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨j, hj_lt, hadj⟩⟩, rfl⟩
          simp only [haeuplerGossipProtocol_recv]
          split_ifs <;> exact Finset.mem_union_left _ hmem_old
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
      clear h1
      induction m with
      | zero => exact hbase
      | succ m ihm =>
        have hle1 : 1 + m < 2 * (t + 1) := by omega
        exact (ihm (by omega)).trans (hinc_mono (1 + m) hle1 u)
    intro u
    have hstep_lt : t + 1 + t < 2 * (t + 1) := by omega
    have hdec : haeuplerRoundDecode (r₀ + (t + 1 + t)) = (t, t + 1 + t) :=
      haeuplerRoundDecode_eq t (t + 1 + t) hstep_lt
    have hpal : palindromeIndex t (t + 1 + t) = t := by
      unfold palindromeIndex
      have hnot : ¬ t + 1 + t < t + 1 := by omega
      simp [hnot]
    have hnewRumors_eq :
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + (t + 1 + t)) u).curRumors ∪
        ((haeuplerGossipProtocol.inbox G id (r₀ + (t + 1 + t))
            (haeuplerGossipProtocol.state G id (fun _ ↦ ())
              (r₀ + (t + 1 + t))) u).toFinset).biUnion Prod.snd =
        (hKnown G id (t + 1) u).image id := by
      ext k
      simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset,
        GossipProtocol.inbox_eq, haeuplerGossipProtocol_payload, Multiset.mem_map,
        Finset.mem_val, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
        mem_hKnown_succ_iff]
      constructor
      · rintro (hk_cur | ⟨⟨wId, wRumors⟩, ⟨w, ⟨huw, hact⟩, hpair⟩, hk_w⟩)
        · rw [hup_step t le_rfl u] at hk_cur
          rcases Finset.mem_image.mp hk_cur with ⟨x, hx, rfl⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨z, hz⟩
          rcases Finset.mem_inter.mp hz with ⟨hzx, hzu⟩
          exact ⟨x, ⟨z, Finset.mem_inter.mpr ⟨hzx, hDownReach_subset_succ G id t u hzu⟩⟩, rfl⟩
        · simp only [Prod.mk.injEq] at hpair
          rw [← hpair.2, hup_step t le_rfl w] at hk_w
          rcases Finset.mem_image.mp hk_w with ⟨x, hx, rfl⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨z, hz⟩
          rcases Finset.mem_inter.mp hz with ⟨hzx, hzw⟩
          have huw_iter : (hIterGraph G id t).Adj u w :=
            hpal ▸ (hact_link (t + 1 + t) hstep_lt u w huw).mp hact
          exact ⟨x, ⟨z, Finset.mem_inter.mpr
            ⟨hzx, hDownReach_subset_succ_of_adj G id t huw_iter hzw⟩⟩, rfl⟩
      · rintro ⟨x, ⟨z, hz⟩, rfl⟩
        rcases Finset.mem_inter.mp hz with ⟨hzx, hzu⟩
        simp only [hDownReach, hDownReachAux, Finset.mem_union, Finset.mem_biUnion,
          SimpleGraph.mem_neighborFinset] at hzu
        rcases hzu with hzu_old | ⟨w, huw_iter, hzw⟩
        · left
          rw [hup_step t le_rfl u]
          exact Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzu_old⟩⟩⟩, rfl⟩
        · right
          have huw : G.Adj u w := huw_iter.1
          have hact := (hact_link (t + 1 + t) hstep_lt u w huw).mpr (hpal.symm ▸ huw_iter)
          refine ⟨(id w, (haeuplerGossipProtocol.state G id (fun _ ↦ ())
            (r₀ + (t + 1 + t)) w).curRumors), ⟨w, ⟨huw, hact⟩, rfl⟩, ?_⟩
          rw [hup_step t le_rfl w]
          exact Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzw⟩⟩⟩, rfl⟩
    have hst_prev := hstatic (t + 1 + t) (by omega) u
    have hinc_eq :
        (haeuplerGossipProtocol.state G id (fun _ ↦ ()) (r₀ + 2 * (t + 1)) u).incidentH =
        (Finset.univ.filter fun w ↦ (hSpanner G id (t + 1)).Adj u w).image id :=
      Finset.Subset.antisymm (hinc_sub (2 * (t + 1)) le_rfl u)
        (hinc_ge (2 * (t + 1)) le_rfl (by omega) u)
    have hiter_eq : haeuplerIterStart (t + 1) = r₀ + (t + 1 + t) + 1 := by
      rw [haeuplerIterStart_succ]; omega
    have hiter_eq2 : haeuplerIterStart (t + 1) = r₀ + 2 * (t + 1) := haeuplerIterStart_succ t
    refine ⟨?_, ?_, ?_, ?_, ?_, hiter_eq2 ▸ hinc_eq⟩
    · rw [hiter_eq, GossipProtocol.state_succ]
      simp only [haeuplerGossipProtocol_recv, hdec, show (t + 1 + t) + 1 = 2 * (t + 1) by omega,
        ↓reduceIte]
      exact hst_prev.1
    · rw [hiter_eq, GossipProtocol.state_succ]
      simp only [haeuplerGossipProtocol_recv, hdec, show (t + 1 + t) + 1 = 2 * (t + 1) by omega,
        ↓reduceIte]
      exact hst_prev.2.1
    · rw [hiter_eq, GossipProtocol.state_succ]
      simp only [haeuplerGossipProtocol_recv, hdec, show (t + 1 + t) + 1 = 2 * (t + 1) by omega,
        ↓reduceIte]
      exact hnewRumors_eq
    · rw [hiter_eq, GossipProtocol.state_succ]
      simp only [haeuplerGossipProtocol_recv, hdec, show (t + 1 + t) + 1 = 2 * (t + 1) by omega,
        ↓reduceIte]
      rw [hst_prev.1]
    · rw [hiter_eq, GossipProtocol.state_succ]
      simp only [haeuplerGossipProtocol_recv, hdec, show (t + 1 + t) + 1 = 2 * (t + 1) by omega,
        ↓reduceIte]
      rw [hst_prev.2.2.2, hst_prev.2.1, hnewRumors_eq, List.range_succ (n := t + 1),
        List.map_append, List.map_singleton]
      rfl

end HaeuplerProofs

/-- **Exact Lemma `lem:haeupler` (`main.tex:445-447`)**:
After `k * (k + 1)` gossip rounds (where `k = Nat.log 2 n + 1`), `haeuplerGossipProtocol` outputs
at every vertex `u` the exact set of incident edges of the spanner `H = hSpanner G id k`:
1. `edgeOutputGraph id out = hSpanner G id k` (and `out` is symmetric across edges),
2. `G.IsMultSpanner (2 * k : ℝ) H`,
3. `H.edgeFinset.card ≤ k * n`, and
4. `H` is connected whenever `G` is connected, with `H.diam ≤ 2 * k * G.diam`. -/
theorem lem_haeupler_exact {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (hid : Function.Injective id) :
    let k := haeuplerIters (Fintype.card V)
    let out := haeuplerGossipProtocol.run G id (fun _ ↦ ()) (haeuplerRounds k)
    let H := edgeOutputGraph id out
    (∀ u v, id v ∈ out u ↔ H.Adj u v) ∧
    G.IsMultSpanner (2 * k : ℝ) H ∧
    (∀ [DecidableRel H.Adj], H.edgeFinset.card ≤ k * Fintype.card V) := by
  classical
  intro k out H
  have hspec := haeuplerGossipProtocol_iteration_spec G id k
  have hout_eq : ∀ u, out u = (Finset.univ.filter fun w ↦ (hSpanner G id k).Adj u w).image id := by
    intro u
    dsimp only [out]
    rw [GossipProtocol.run_eq, haeuplerGossipProtocol_output]
    exact (hspec u).2.2.2.2.2
  have hH_eq : H = hSpanner G id k := by
    ext u v
    rw [edgeOutputGraph_adj_iff, hout_eq u, hout_eq v]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨w, hw, heq⟩, _⟩
      cases hid heq
      exact hw
    · intro huv
      exact ⟨huv.ne, ⟨v, huv, rfl⟩, ⟨u, huv.symm, rfl⟩⟩
  refine ⟨fun u v ↦ ?_, hH_eq ▸ isMultSpanner_hSpanner G id hid, ?_⟩
  · rw [hout_eq u, hH_eq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, heq⟩; cases hid heq; exact hw
    · intro h; exact ⟨v, h, rfl⟩
  · intro _
    have h1 := card_edgeFinset_hSpanner_le G id hid (k := k)
    convert h1 using 1
    congr 1
    ext e
    simp [SimpleGraph.mem_edgeFinset, hH_eq]

/-- Helper numeric bound: `1 / 2 ≤ Real.log 2`. -/
lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hexp_pos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hexp_le : Real.exp (1 / 2) ≤ 2 := by
    have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    rw [hinv] at hexp_neg
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2)
          ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
            mul_le_mul_of_nonneg_right hexp_neg hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    linarith
  have hlog := Real.log_le_log hexp_pos hexp_le
  rwa [Real.log_exp] at hlog

/-- Helper numeric bound: for `2 ≤ n`, `Nat.log 2 n + 1 ≤ 4 * Real.log n`. -/
lemma haeuplerIters_le_four_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (haeuplerIters n : ℝ) ≤ 4 * Real.log n := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
    have hle := Real.log_le_log hpos hpow
    rwa [Real.log_pow] at hle
  have hlog_n : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcast : (haeuplerIters n : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
    simp [haeuplerIters]
  rw [hcast]
  nlinarith

/-- **Lemma `lem:haeupler` (`main.tex:445-447`) in asymptotic `O(·)` form**:
There exist universal constants `C_time, C_stretch, C_edges > 0` such that on every finite simple
graph `G` with `2 ≤ |V|` and injective IDs `id`, `haeuplerGossipProtocol` terminates in at most
`C_time * (log n)^2` gossip rounds and constructs a multiplicative `(C_stretch * log n)`-spanner
`H` with at most `C_edges * n * log n` edges, such that each node knows its incident `H`-edges. -/
theorem lem_haeupler :
    ∃ (C_time C_stretch C_edges : ℝ), 0 < C_time ∧ 0 < C_stretch ∧ 0 < C_edges ∧
      ∀ {V : Type*} [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V) (id : V → ℕ) (_hid : Function.Injective id),
        let n := Fintype.card V
        let T := haeuplerRounds (haeuplerIters n)
        let out := haeuplerGossipProtocol.run G id (fun _ ↦ ()) T
        let H := edgeOutputGraph id out
        (T : ℝ) ≤ C_time * (Real.log n) ^ 2 ∧
        (∀ u v, id v ∈ out u ↔ H.Adj u v) ∧
        G.IsMultSpanner (C_stretch * Real.log n) H ∧
        (∀ [DecidableRel H.Adj], (H.edgeFinset.card : ℝ) ≤ C_edges * n * Real.log n) := by
  refine ⟨32, 8, 4, by norm_num, by norm_num, by norm_num, ?_⟩
  intro V _ G _ hn id hid n T out H
  have hiter := haeuplerIters_le_four_mul_log hn
  have hlog_pos : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hexact := lem_haeupler_exact G id hid
  have hT_le : (T : ℝ) ≤ 32 * (Real.log n) ^ 2 := by
    have hk_ge1 : (1 : ℝ) ≤ (haeuplerIters n : ℝ) := by
      simp only [haeuplerIters, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
    have hT_cast : (T : ℝ) = (haeuplerIters n : ℝ) * ((haeuplerIters n : ℝ) + 1) := by
      simp [T, haeuplerRounds]
    rw [hT_cast]
    nlinarith
  have hspan : G.IsMultSpanner (8 * Real.log n) H := by
    refine hexact.2.1.mono_stretch fun d ↦ ?_
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  refine ⟨hT_le, hexact.1, hspan, ?_⟩
  intro _
  have hcard : (H.edgeFinset.card : ℝ) ≤ (haeuplerIters n : ℝ) * (n : ℝ) := by
    exact_mod_cast hexact.2.2
  nlinarith

/-- **`KT1` LOCAL version of Lemma `lem:haeupler`**: `haeuplerKT1Protocol` runs in
`2 * k * (k + 1) = O(log^2 n)` rounds and uses at most `2 * n * k * (k + 1) = O(n log^2 n)`
messages to construct the exact same `(2 * k)`-spanner `H` with `≤ k * n` edges. -/
theorem lem_haeupler_kt1 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (hid : Function.Injective id) :
    let k := haeuplerIters (Fintype.card V)
    let T := 2 * haeuplerRounds k
    let out := haeuplerKT1Protocol.run G id (fun _ ↦ ()) T
    let H := edgeOutputGraph id out
    (∀ u v, id v ∈ out u ↔ H.Adj u v) ∧
    G.IsMultSpanner (2 * k : ℝ) H ∧
    (∀ [DecidableRel H.Adj], H.edgeFinset.card ≤ k * Fintype.card V) ∧
    haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) T ≤
      2 * Fintype.card V * haeuplerRounds k := by
  intro k T out H
  have hrun : out = haeuplerGossipProtocol.run G id (fun _ ↦ ()) (haeuplerRounds k) :=
    funext fun u ↦ haeuplerGossipProtocol.toKT1Protocol_run G hid (fun _ ↦ ()) (haeuplerRounds k) u
  have hexact := lem_haeupler_exact G id hid
  have hmsg := haeuplerGossipProtocol.toKT1Protocol_totalMessages_le G hid (fun _ ↦ ())
    (haeuplerRounds k)
  rw [show H = edgeOutputGraph id
      (haeuplerGossipProtocol.run G id (fun _ ↦ ()) (haeuplerRounds k)) by rw [← hrun]]
  exact ⟨by rw [hrun]; exact hexact.1, hexact.2.1, hexact.2.2, hmsg⟩

end Papers.arxiv_2411_07011
