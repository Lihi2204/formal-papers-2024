module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Vernitski, "Gauss diagrams as cubic
   graphs: The choice of the Hamiltonian cycle matters", arXiv:2407.09144,
   https://arxiv.org/abs/2407.09144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
public import TauCeti.KnotTheory.GaussCode.PDCode.Traversal
public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.RotateCrossing
import Mathlib.Tactic.FinCases

/-!
# Gauss Diagrams as Cubic Bipartite Hamiltonian Graphs

This module formalizes the graph-theoretic notion of a Gauss diagram introduced in Section 1 of
*Gauss diagrams as cubic graphs: The choice of the Hamiltonian cycle matters* (`arXiv:2407.09144`).

A Gauss diagram `(G, H)` consists of a finite simple graph `G` that is cubic (`3`-regular) and
bipartite, together with a Hamiltonian cycle `H` in `G`. Enumerating the `2 * n` vertices of `G`
cyclically along `H` identifies `H` with the perimeter of a circle and pairs each vertex with its
unique third neighbor outside `H` (a chord of the Gauss diagram). Because `G` is bipartite, every
chord connects vertices at odd cyclic distance along `H`. Planar realizability (`IsRealizable`)
is defined via single-component planar `TauCeti.OrientedPDCode` curves whose cyclic traversal reads
off the chord pairing of `(G, H)` up to dihedral symmetry of the cycle, and is proved equivalent to
the existence of local crossing orientations yielding a planar `TauCeti.PDCode`.

## Main declarations

* `cyclicVertexEquiv`: cyclic enumeration `Fin (Fintype.card V) ≃ V` along a Hamiltonian cycle.
* `six_le_card_of_cubic_bipartite_hamiltonian`: every cubic bipartite Hamiltonian graph has an
  even vertex count of at least `6`.
* `chordPartner` and `chordMatching`: the canonical chord perfect matching induced by `(G, H)`.
* `chordMatching_bipartite_parity`: bipartite parity of chords along the Hamiltonian cycle.
* `toBasedOrientedGaussCode`: conversion from a chord matching and crossing signs to
  `TauCeti.BasedOrientedGaussCode`.
* `IsDihedralEquiv`: dihedral equivalence of chord matchings on `Fin m`.
* `IsRealizableMatching` and `IsRealizable`: planar curve realizability via
  `TauCeti.OrientedPDCode`.
* `isRealizableMatching_iff_exists_sign_isPlanar`: equivalence between planar curve realizability
  and existence of crossing orientations with `TauCeti.PDCode.IsPlanar`.

## Source correspondence

* Section 1 (`sec:intro`): definition of Gauss diagrams as pairs `(G, H)` of a cubic bipartite
  Hamiltonian graph `G` and a Hamiltonian cycle `H`, chord representation, and planar
  realizability.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section GraphChords

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cyclic vertex enumeration `Fin (Fintype.card V) ≃ V` along a Hamiltonian cycle `H`. -/
def cyclicVertexEquiv {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) : Fin (Fintype.card V) ≃ V :=
  (finCongr hH.isHamiltonian_dropLast.length_support.symm).trans
    hH.isHamiltonian_dropLast.getVertEquiv

/-- The `i`-th vertex of `cyclicVertexEquiv H hH` is the `i`-th vertex along `H`. -/
@[simp]
theorem cyclicVertexEquiv_apply {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    cyclicVertexEquiv H hH i = H.getVert i.val := by
  simp only [cyclicVertexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    SimpleGraph.Walk.IsHamiltonian.getVertEquiv_apply, Function.comp_apply]
  exact H.getVert_dropLast (i.isLt.trans_eq hH.length_eq.symm)

/-- The zeroth vertex of `cyclicVertexEquiv H hH` is the basepoint `v₀` of `H`. -/
theorem cyclicVertexEquiv_zero {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) [NeZero (Fintype.card V)] :
    cyclicVertexEquiv H hH 0 = v₀ := by
  simp

/-- Consecutive vertices along `cyclicVertexEquiv H hH` are adjacent in `G`. -/
theorem adj_cyclicVertexEquiv_finRotate {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    G.Adj (cyclicVertexEquiv H hH i) (cyclicVertexEquiv H hH (finRotate _ i)) := by
  rw [cyclicVertexEquiv_apply, cyclicVertexEquiv_apply]
  have hlen : H.length = Fintype.card V := hH.length_eq
  by_cases hi : i.val + 1 < Fintype.card V
  · have hrot : (finRotate (Fintype.card V) i).val = i.val + 1 := by
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hi]
    rw [hrot]
    exact H.adj_getVert_succ (i.isLt.trans_eq hlen.symm)
  · have hlast : i.val + 1 = Fintype.card V := by omega
    have hrot : (finRotate (Fintype.card V) i).val = 0 := by
      simp [finRotate_apply, Fin.add_def, hlast]
    rw [hrot, H.getVert_zero]
    have hadj := H.adj_getVert_succ (i.isLt.trans_eq hlen.symm)
    have hgv : H.getVert (Fintype.card V) = v₀ := by
      rw [← hlen, H.getVert_length]
    rwa [hlast, hgv] at hadj

/-- Predecessor-successor pairs along `cyclicVertexEquiv H hH` are adjacent in `G`. -/
theorem adj_cyclicVertexEquiv_symm_finRotate {G : SimpleGraph V} {v₀ : V}
    (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    G.Adj (cyclicVertexEquiv H hH i) (cyclicVertexEquiv H hH ((finRotate _).symm i)) := by
  have h := adj_cyclicVertexEquiv_finRotate H hH ((finRotate _).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Every cubic bipartite Hamiltonian graph has an even number of vertices, at least `6`. -/
theorem six_le_card_of_cubic_bipartite_hamiltonian {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hbip : G.IsBipartite)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) :
    6 ≤ Fintype.card V ∧ Even (Fintype.card V) := by
  have hthree : 3 ≤ Fintype.card V := hH.length_eq ▸ hH.isCycle.three_le_length
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  rw [hsum] at hhand
  have heven : Even (Fintype.card V) := by
    rw [even_iff_two_dvd]
    have hdvd : 2 ∣ 3 * Fintype.card V := ⟨G.edgeFinset.card, hhand⟩
    omega
  refine ⟨?_, heven⟩
  by_contra hlt
  have hfour : Fintype.card V = 4 := by omega
  obtain ⟨c⟩ := hbip
  let s₀ := Finset.univ.filter fun v : V ↦ c v = 0
  let s₁ := Finset.univ.filter fun v : V ↦ c v = 1
  have huniv : Finset.univ = s₀ ∪ s₁ := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, s₀, s₁]
    have hcv : (c v).val < 2 := (c v).isLt
    rcases eq_or_ne (c v).val 0 with h0 | h0
    · left
      exact Fin.ext h0
    · right
      exact Fin.ext (by omega)
  have hdisj : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_filter]
    intro v _ h0 h1
    omega
  have hcard : s₀.card + s₁.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← huniv, Finset.card_univ, hfour]
  have hsub (v : V) (hv : c v = 0) : G.neighborFinset v ⊆ s₁ := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hne : c v ≠ c w := c.valid hadj
    have hcw : (c w).val < 2 := (c w).isLt
    exact Fin.ext (by have : (c w).val ≠ 0 := fun h ↦ hne (hv.trans (Fin.ext h).symm); omega)
  have hsub' (v : V) (hv : c v = 1) : G.neighborFinset v ⊆ s₀ := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hne : c v ≠ c w := c.valid hadj
    have hcw : (c w).val < 2 := (c w).isLt
    exact Fin.ext (by have : (c w).val ≠ 1 := fun h ↦ hne (hv.trans (Fin.ext h).symm); omega)
  have hdeg0 : ∀ v ∈ s₀, 3 ≤ s₁.card := fun v hv ↦ by
    have hv0 : c v = 0 := (Finset.mem_filter.mp hv).2
    have := Finset.card_le_card (hsub v hv0)
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v] at this
    exact this
  have hdeg1 : ∀ v ∈ s₁, 3 ≤ s₀.card := fun v hv ↦ by
    have hv1 : c v = 1 := (Finset.mem_filter.mp hv).2
    have := Finset.card_le_card (hsub' v hv1)
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v] at this
    exact this
  have hs0_pos : 0 < s₀.card := by
    by_contra h0
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < s₁.card)
    have := hdeg1 v₁ hv₁
    omega
  have hs1_pos : 0 < s₁.card := by
    by_contra h1
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hs0_pos
    have := hdeg0 v₀ hv₀
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hs0_pos
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hs1_pos
  have h30 := hdeg1 v₁ hv₁
  have h31 := hdeg0 v₀ hv₀
  omega

private theorem mod_add_eq_of_lt {x y m : ℕ} (hx : x < m) (hy : y < m) :
    (x + y) % m = if x + y < m then x + y else x + y - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : x + y - m < m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1]

private theorem finRotate_ne_symm {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m i ≠ (finRotate m).symm i := by
  intro h
  have h2 : (finRotate m ^ 2) i = i := by
    rw [sq, Equiv.Perm.mul_apply, h, Equiv.apply_symm_apply]
  have hcard : (finRotate m ^ 2) i = ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩ := by
    ext
    simp [sq, finRotate_apply, Fin.add_def, Nat.add_assoc]
  have h2val := Fin.ext_iff.mp h2
  simp only [hcard, Fin.val_mk] at h2val
  rw [mod_add_eq_of_lt i.isLt (by omega)] at h2val
  split_ifs at h2val <;> omega

private theorem card_sdiff_cycleNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {v₀ : V} (H : G.Walk v₀ v₀)
    (hH : H.IsHamiltonianCycle) (v : V) :
    ((G.neighborFinset v) \
      {cyclicVertexEquiv H hH (finRotate _ ((cyclicVertexEquiv H hH).symm v)),
       cyclicVertexEquiv H hH
         ((finRotate _).symm ((cyclicVertexEquiv H hH).symm v))}).card = 1 := by
  set e := cyclicVertexEquiv H hH
  set i := e.symm v
  have hv : v = e i := (e.apply_symm_apply v).symm
  have hthree : 3 ≤ Fintype.card V := hH.length_eq ▸ hH.isCycle.three_le_length
  have hne : e (finRotate _ i) ≠ e ((finRotate _).symm i) :=
    e.injective.ne (finRotate_ne_symm hthree i)
  have hmem1 : e (finRotate _ i) ∈ G.neighborFinset v := by
    rw [G.mem_neighborFinset, hv]
    exact adj_cyclicVertexEquiv_finRotate H hH i
  have hmem2 : e ((finRotate _).symm i) ∈ G.neighborFinset v := by
    rw [G.mem_neighborFinset, hv]
    exact adj_cyclicVertexEquiv_symm_finRotate H hH i
  have hsub : {e (finRotate _ i), e ((finRotate _).symm i)} ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hreg.degree_eq v,
    Finset.card_pair hne]

/-- The unique non-cycle neighbor of `v` in a cubic graph `G` with Hamiltonian cycle `H`. -/
noncomputable def chordPartnerFn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (v : V) : V :=
  Classical.choose (Finset.card_eq_one.mp (card_sdiff_cycleNeighbors hreg H hH v))

private theorem chordPartnerFn_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (v : V) :
    (G.neighborFinset v) \
      {cyclicVertexEquiv H hH (finRotate _ ((cyclicVertexEquiv H hH).symm v)),
       cyclicVertexEquiv H hH ((finRotate _).symm ((cyclicVertexEquiv H hH).symm v))} =
      {chordPartnerFn G hreg H hH v} :=
  Classical.choose_spec (Finset.card_eq_one.mp (card_sdiff_cycleNeighbors hreg H hH v))

/-- Characterization of `chordPartnerFn`: `w` is the chord partner of `v` iff `G.Adj v w` and `w`
is neither the next nor the previous vertex of `v` along `H`. -/
theorem eq_chordPartnerFn_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (v w : V) :
    w = chordPartnerFn G hreg H hH v ↔
      G.Adj v w ∧
      w ≠ cyclicVertexEquiv H hH (finRotate _ ((cyclicVertexEquiv H hH).symm v)) ∧
      w ≠ cyclicVertexEquiv H hH ((finRotate _).symm ((cyclicVertexEquiv H hH).symm v)) := by
  have hspec := chordPartnerFn_spec G hreg H hH v
  have hmem : w ∈ ({chordPartnerFn G hreg H hH v} : Finset V) ↔
      w ∈ (G.neighborFinset v) \
        {cyclicVertexEquiv H hH (finRotate _ ((cyclicVertexEquiv H hH).symm v)),
         cyclicVertexEquiv H hH ((finRotate _).symm ((cyclicVertexEquiv H hH).symm v))} := by
    rw [hspec]
  simpa [Finset.mem_singleton, Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert,
    not_or, and_assoc] using hmem

/-- Every vertex is adjacent in `G` to its chord partner. -/
theorem adj_chordPartnerFn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (v : V) :
    G.Adj v (chordPartnerFn G hreg H hH v) :=
  ((eq_chordPartnerFn_iff G hreg H hH v _).mp rfl).1

private theorem chordPartnerFn_involutive (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) :
    Function.Involutive (chordPartnerFn G hreg H hH) := by
  intro v
  set w := chordPartnerFn G hreg H hH v
  obtain ⟨hadj, hne1, hne2⟩ := (eq_chordPartnerFn_iff G hreg H hH v w).mp rfl
  symm
  rw [eq_chordPartnerFn_iff]
  refine ⟨hadj.symm, ?_, ?_⟩
  · intro h
    apply hne2
    have h' := congrArg (cyclicVertexEquiv H hH)
      (congrArg (finRotate _).symm (congrArg (cyclicVertexEquiv H hH).symm h))
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h'
    exact h'.symm
  · intro h
    apply hne1
    have h' := congrArg (cyclicVertexEquiv H hH)
      (congrArg (finRotate _) (congrArg (cyclicVertexEquiv H hH).symm h))
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h'
    exact h'.symm

/-- The canonical chord perfect matching on the vertex set `V` of a cubic Hamiltonian graph. -/
noncomputable def chordPartner (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) : PerfectMatching V :=
  PerfectMatching.ofInvolutive (chordPartnerFn_involutive G hreg H hH) fun v h ↦
    (adj_chordPartnerFn G hreg H hH v).ne h.symm

/-- Characterization of `chordPartner`: `w` is matched to `v` iff `G.Adj v w` and `w` is not
consecutive with `v` along `H`. -/
theorem chordPartner_val_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (v w : V) :
    (chordPartner G hreg H hH).val v = w ↔
      G.Adj v w ∧
      w ≠ cyclicVertexEquiv H hH (finRotate _ ((cyclicVertexEquiv H hH).symm v)) ∧
      w ≠ cyclicVertexEquiv H hH ((finRotate _).symm ((cyclicVertexEquiv H hH).symm v)) := by
  rw [chordPartner, PerfectMatching.ofInvolutive_apply, eq_comm,
    eq_chordPartnerFn_iff G hreg H hH v w]

/-- Every vertex is adjacent in `G` to its `chordPartner`. -/
theorem adj_chordPartner (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle) (v : V) :
    G.Adj v ((chordPartner G hreg H hH).val v) :=
  ((chordPartner_val_eq_iff G hreg H hH v _).mp rfl).1

/-- The canonical chord perfect matching on `Fin (2 * n)` along `H`. -/
noncomputable def chordMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) : PerfectMatching (Fin (2 * n)) :=
  PerfectMatching.congr ((cyclicVertexEquiv H hH).symm.trans (finCongr hn))
    (chordPartner G hreg H hH)

private theorem finCongr_finRotate {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h (finRotate a i) = finRotate b (finCongr h i) := by
  subst h
  rfl

private theorem finCongr_finRotate_symm {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h ((finRotate a).symm i) = (finRotate b).symm (finCongr h i) := by
  subst h
  rfl

/-- Characterization of `chordMatching` on `Fin (2 * n)`: `j` is the chord partner of `i` iff
their vertices along `H` are adjacent in `G` and `j` is neither `finRotate _ i` nor
`(finRotate _).symm i`. -/
theorem chordMatching_val_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) (i j : Fin (2 * n)) :
    (chordMatching G hreg H hH n hn).val i = j ↔
      G.Adj (cyclicVertexEquiv H hH (finCongr hn.symm i))
            (cyclicVertexEquiv H hH (finCongr hn.symm j)) ∧
      j ≠ finRotate (2 * n) i ∧ j ≠ (finRotate (2 * n)).symm i := by
  let e : V ≃ Fin (2 * n) := (cyclicVertexEquiv H hH).symm.trans (finCongr hn)
  have he_symm (x : Fin (2 * n)) :
      e.symm x = cyclicVertexEquiv H hH (finCongr hn.symm x) := rfl
  have hrot1 : e.symm (finRotate (2 * n) i) =
      cyclicVertexEquiv H hH (finRotate _ ((cyclicVertexEquiv H hH).symm (e.symm i))) := by
    rw [he_symm, he_symm, Equiv.symm_apply_apply, finCongr_finRotate]
  have hrot2 : e.symm ((finRotate (2 * n)).symm i) =
      cyclicVertexEquiv H hH ((finRotate _).symm ((cyclicVertexEquiv H hH).symm (e.symm i))) := by
    rw [he_symm, he_symm, Equiv.symm_apply_apply, finCongr_finRotate_symm]
  have hval : (chordMatching G hreg H hH n hn).val i =
      e ((chordPartner G hreg H hH).val (e.symm i)) :=
    PerfectMatching.congr_val_apply e (chordPartner G hreg H hH) i
  rw [hval, ← e.eq_symm_apply,
    chordPartner_val_eq_iff G hreg H hH (e.symm i) (e.symm j),
    ← he_symm i, ← he_symm j, ← hrot1, ← hrot2,
    e.symm.injective.ne_iff, e.symm.injective.ne_iff]

/-- In a cubic bipartite Hamiltonian graph, every chord joins positions of opposite parity along
the Hamiltonian cycle. -/
theorem chordMatching_bipartite_parity (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) (i : Fin (2 * n)) :
    ((chordMatching G hreg H hH n hn).val i).val % 2 ≠ i.val % 2 := by
  obtain ⟨c⟩ := hbip
  set u := cyclicVertexEquiv H hH
  have hadj_step : ∀ k : ℕ, (hk : k + 1 < Fintype.card V) →
      c (u ⟨k + 1, hk⟩) ≠ c (u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    intro k hk
    have h := adj_cyclicVertexEquiv_finRotate H hH ⟨k, Nat.lt_of_succ_lt hk⟩
    have hrot : finRotate (Fintype.card V) ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩ := by
      ext
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hk]
    rw [hrot] at h
    exact (c.valid h).symm
  have hcolor : ∀ (k : ℕ) (hk : k < Fintype.card V),
      (c (u ⟨k, hk⟩)).val % 2 = ((c (u ⟨0, by omega⟩)).val + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hk0 : k < Fintype.card V := Nat.lt_of_succ_lt hk
      have hne := hadj_step k hk
      have h1 : (c (u ⟨k + 1, hk⟩)).val < 2 := (c _).isLt
      have h2 : (c (u ⟨k, hk0⟩)).val < 2 := (c _).isLt
      have hne' : (c (u ⟨k + 1, hk⟩)).val ≠ (c (u ⟨k, hk0⟩)).val :=
        fun h ↦ hne (Fin.ext h)
      have ihk := ih hk0
      omega
  set j := (chordMatching G hreg H hH n hn).val i
  have hadj := ((chordMatching_val_eq_iff G hreg H hH n hn i j).mp rfl).1
  have hne_c : c (u (finCongr hn.symm i)) ≠ c (u (finCongr hn.symm j)) := c.valid hadj
  have hi_lt : i.val < Fintype.card V := by omega
  have hj_lt : j.val < Fintype.card V := by omega
  have hci := hcolor i.val hi_lt
  have hcj := hcolor j.val hj_lt
  have hcongr_i : u (finCongr hn.symm i) = u ⟨i.val, hi_lt⟩ := congrArg u (Fin.ext rfl)
  have hcongr_j : u (finCongr hn.symm j) = u ⟨j.val, hj_lt⟩ := congrArg u (Fin.ext rfl)
  rw [hcongr_i, hcongr_j] at hne_c
  have hne_val : (c (u ⟨i.val, hi_lt⟩)).val ≠ (c (u ⟨j.val, hj_lt⟩)).val :=
    fun h ↦ hne_c (Fin.ext h)
  have h1 : (c (u ⟨i.val, hi_lt⟩)).val < 2 := (c _).isLt
  have h2 : (c (u ⟨j.val, hj_lt⟩)).val < 2 := (c _).isLt
  omega

end GraphChords

section DihedralAndGaussCode

/-- Dihedral equivalence of two chord matchings on `Fin m`: one is obtained from the other by a
cyclic shift `finRotate m ^ k`, optionally composed with orientation reversal `Fin.revPerm`. -/
@[expose]
def IsDihedralEquiv {m : ℕ} (M₁ M₂ : PerfectMatching (Fin m)) : Prop :=
  ∃ (rev : Bool) (k : ℕ),
    M₂ = PerfectMatching.congr
      ((finRotate m ^ k).trans (if rev then Fin.revPerm else Equiv.refl _)) M₁

/-- Definitional characterization of `IsDihedralEquiv`. -/
theorem isDihedralEquiv_def {m : ℕ} (M₁ M₂ : PerfectMatching (Fin m)) :
    IsDihedralEquiv M₁ M₂ ↔
      ∃ (rev : Bool) (k : ℕ),
        M₂ = PerfectMatching.congr
          ((finRotate m ^ k).trans (if rev then Fin.revPerm else Equiv.refl _)) M₁ :=
  Iff.rfl

/-- Dihedral equivalence is reflexive. -/
@[refl]
theorem IsDihedralEquiv.refl {m : ℕ} (M : PerfectMatching (Fin m)) : IsDihedralEquiv M M :=
  ⟨false, 0, by simp [Equiv.Perm.one_def]⟩

/-- Dihedral equivalence is preserved by cyclic shift. -/
theorem isDihedralEquiv_congr_finRotate {m : ℕ} (M : PerfectMatching (Fin m)) :
    IsDihedralEquiv M (PerfectMatching.congr (finRotate m) M) :=
  ⟨false, 1, by simp⟩

/-- Dihedral equivalence is preserved by reversal. -/
theorem isDihedralEquiv_congr_rev {m : ℕ} (M : PerfectMatching (Fin m)) :
    IsDihedralEquiv M (PerfectMatching.congr Fin.revPerm M) :=
  ⟨true, 0, by simp [Equiv.Perm.one_def]⟩

/-- Applying `finRotate m ^ r` shifts indices by `r` modulo `m`. -/
theorem finRotate_pow_apply (m r : ℕ) [NeZero m] (x : Fin m) :
    (finRotate m ^ r) x = ⟨(x.val + r) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  induction r with
  | zero =>
    ext
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Fin.add_def]
    ext
    simp [Nat.add_assoc]

private theorem finRotate_pow_mod (m k : ℕ) :
    finRotate m ^ k = finRotate m ^ (k % m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext x
    exact Fin.elim0 x
  · have hm' : NeZero m := ⟨hm.ne'⟩
    ext i
    simp [finRotate_pow_apply, Nat.add_mod]

private theorem finRotate_pow_trans_revPerm (m k : ℕ) :
    (finRotate m ^ k).trans Fin.revPerm =
      Fin.revPerm.trans ((finRotate m) ^ (m - k % m)) := by
  rw [finRotate_pow_mod m k]
  ext i
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 i
  · have hm' : NeZero m := ⟨hm.ne'⟩
    have hmod : k % m < m := Nat.mod_lt k hm
    simp only [Equiv.trans_apply, Fin.revPerm_apply, finRotate_pow_apply, Fin.rev]
    rcases eq_or_ne (k % m) 0 with hk0 | hk0
    · have hsub : m - (i.val + 1) < m := by omega
      rw [hk0, add_zero, Nat.sub_zero, Nat.mod_eq_of_lt i.isLt, Nat.add_mod_right,
        Nat.mod_eq_of_lt hsub]
    · have hmb : m - k % m < m := by omega
      have hrev : m - (i.val + 1) < m := by omega
      rw [mod_add_eq_of_lt i.isLt hmod, mod_add_eq_of_lt hrev hmb]
      split_ifs <;> omega

private theorem finRotate_pow_trans (m a b : ℕ) :
    (finRotate m ^ a).trans (finRotate m ^ b) = finRotate m ^ (a + b) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext x
    exact Fin.elim0 x
  · have hm' : NeZero m := ⟨hm.ne'⟩
    ext x
    simp [finRotate_pow_apply, Nat.add_assoc]

private theorem add_mod_sub_mod_cancel {x k m : ℕ} (hx : x < m) :
    ((x + k) % m + (m - k % m)) % m = x := by
  have hm : 0 < m := by omega
  have hk : k % m < m := Nat.mod_lt k hm
  rw [Nat.add_mod x k m, Nat.mod_eq_of_lt hx, Nat.mod_add_mod, add_assoc,
    ← Nat.add_sub_assoc hk.le, Nat.add_sub_cancel_left, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem rev_add_mod (x k m : ℕ) (hx : x < m) :
    m - ((x + k) % m + 1) = (m - (x + 1) + (m - k % m)) % m := by
  have hm : 0 < m := by omega
  have hk : k % m < m := Nat.mod_lt k hm
  have hrev : m - (x + 1) < m := by omega
  rcases eq_or_ne (k % m) 0 with hk0 | hk0
  · have hmod : (x + k) % m = x := by
      rw [Nat.add_mod x k m, hk0, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    rw [hmod, hk0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hrev]
  · have hmb : m - k % m < m := by omega
    have hmod : (x + k) % m = (x + k % m) % m := by
      rw [Nat.add_mod x k m, Nat.mod_eq_of_lt hx]
    rw [hmod, mod_add_eq_of_lt hx hk, mod_add_eq_of_lt hrev hmb]
    split_ifs <;> omega

private theorem revPerm_trans_finRotate_pow (m k : ℕ) :
    Fin.revPerm.trans (finRotate m ^ k) =
      (finRotate m ^ (m - k % m)).trans Fin.revPerm := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext x
    exact Fin.elim0 x
  · have hm' : NeZero m := ⟨hm.ne'⟩
    ext x
    simp only [Equiv.trans_apply, Fin.revPerm_apply, finRotate_pow_apply, Fin.rev]
    rw [rev_add_mod x.val (m - k % m) m x.isLt]
    rcases eq_or_ne (k % m) 0 with hk0 | hk0
    · have hmod : (m - k % m) % m = 0 := by simp [hk0]
      rw [hmod, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod _ k m, hk0, add_zero, Nat.mod_mod]
    · have hk : k % m < m := Nat.mod_lt k hm
      have hmod : (m - k % m) % m = m - k % m := Nat.mod_eq_of_lt (by omega)
      have hsub : m - (m - k % m) = k % m := by omega
      have hrev : m - (x.val + 1) < m := by omega
      rw [hmod, hsub, Nat.add_mod _ k m, Nat.mod_eq_of_lt hrev]

private theorem revPerm_trans_revPerm (m : ℕ) :
    Fin.revPerm.trans Fin.revPerm = Equiv.refl (Fin m) := by
  ext x
  simp [Fin.rev_rev]

private theorem congr_eq_of_equiv_eq {α : Type*} {e₁ e₂ : α ≃ α}
    (h : e₁ = e₂) (M : PerfectMatching α) :
    PerfectMatching.congr e₁ M = PerfectMatching.congr e₂ M :=
  h ▸ rfl

/-- Dihedral equivalence is transitive. -/
@[trans]
theorem IsDihedralEquiv.trans {m : ℕ} {M₁ M₂ M₃ : PerfectMatching (Fin m)}
    (h₁₂ : IsDihedralEquiv M₁ M₂) (h₂₃ : IsDihedralEquiv M₂ M₃) :
    IsDihedralEquiv M₁ M₃ := by
  rcases h₁₂ with ⟨r₁, k₁, rfl⟩
  rcases h₂₃ with ⟨r₂, k₂, rfl⟩
  rw [PerfectMatching.congr_trans]
  cases r₁ <;> cases r₂
  · refine ⟨false, k₁ + k₂, congr_eq_of_equiv_eq ?_ M₁⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl, finRotate_pow_trans]
  · refine ⟨true, k₁ + k₂, congr_eq_of_equiv_eq ?_ M₁⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl, ← Equiv.trans_assoc,
      finRotate_pow_trans]
  · refine ⟨true, k₁ + (m - k₂ % m), congr_eq_of_equiv_eq ?_ M₁⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl]
    rw [Equiv.trans_assoc (finRotate m ^ k₁), revPerm_trans_finRotate_pow,
      ← Equiv.trans_assoc, finRotate_pow_trans]
  · refine ⟨false, k₁ + (m - k₂ % m), congr_eq_of_equiv_eq ?_ M₁⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl]
    rw [← Equiv.trans_assoc, Equiv.trans_assoc (finRotate m ^ k₁), revPerm_trans_finRotate_pow,
      ← Equiv.trans_assoc (finRotate m ^ k₁), finRotate_pow_trans, Equiv.trans_assoc,
      revPerm_trans_revPerm, Equiv.trans_refl]

/-- Dihedral equivalence is symmetric. -/
@[symm]
theorem IsDihedralEquiv.symm {m : ℕ} {M₁ M₂ : PerfectMatching (Fin m)}
    (h : IsDihedralEquiv M₁ M₂) : IsDihedralEquiv M₂ M₁ := by
  rcases h with ⟨rev, k, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨false, 0, Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
  · have hm' : NeZero m := ⟨hm.ne'⟩
    cases rev
    · refine ⟨false, m - k % m, ?_⟩
      rw [PerfectMatching.congr_trans]
      have hid : ((finRotate m ^ k).trans
          (if false = true then Fin.revPerm else Equiv.refl _)).trans
          ((finRotate m ^ (m - k % m)).trans
            (if false = true then Fin.revPerm else Equiv.refl _)) =
          Equiv.refl (Fin m) := by
        ext i
        simp only [Equiv.refl_apply, Equiv.trans_apply, Bool.false_eq_true, ↓reduceIte,
          finRotate_pow_apply]
        exact add_mod_sub_mod_cancel i.isLt
      rw [hid, PerfectMatching.congr_refl]
    · refine ⟨true, k, ?_⟩
      rw [PerfectMatching.congr_trans]
      have hid : ((finRotate m ^ k).trans (if true = true then Fin.revPerm else Equiv.refl _)).trans
          ((finRotate m ^ k).trans (if true = true then Fin.revPerm else Equiv.refl _)) =
          Equiv.refl (Fin m) := by
        simp only [↓reduceIte]
        rw [← Equiv.trans_assoc, Equiv.trans_assoc (finRotate m ^ k), revPerm_trans_finRotate_pow,
          ← Equiv.trans_assoc (finRotate m ^ k), finRotate_pow_trans, Equiv.trans_assoc,
          revPerm_trans_revPerm, Equiv.trans_refl]
        ext i
        simp only [Equiv.refl_apply, finRotate_pow_apply]
        rw [← add_assoc, ← Nat.mod_add_mod]
        exact add_mod_sub_mod_cancel i.isLt
      rw [hid, PerfectMatching.congr_refl]

/-- Canonical over/under orientation of a chord matching on `Fin (2 * n)`: the earlier visit of
each chord is marked over (`true`) and the later visit is marked under (`false`). -/
@[expose]
def canonicalOver {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) : Bool :=
  decide (i < M.val i)

/-- Definitional evaluation of `canonicalOver`. -/
theorem canonicalOver_apply {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    canonicalOver M i = decide (i < M.val i) :=
  rfl

/-- The two visits of every chord have opposite `canonicalOver` values. -/
theorem canonicalOver_partner {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    canonicalOver M (M.val i) = !(canonicalOver M i) := by
  simp only [canonicalOver, M.apply_apply]
  rcases lt_trichotomy i (M.val i) with h | h | h
  · simp [h, not_lt.mpr h.le]
  · exact (M.apply_ne i h.symm).elim
  · simp [h, not_lt.mpr h.le]

/-- The finset of first-visit positions of a chord matching `M` on `Fin (2 * n)`. -/
@[expose]
def leadingVisitsFinset {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    Finset (Fin (2 * n)) :=
  {i | i < M.val i}

/-- A chord matching on `Fin (2 * n)` has `n` leading-visit positions. -/
theorem card_leadingVisitsFinset {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    (leadingVisitsFinset M).card = n := by
  have hcompl : (leadingVisitsFinset M)ᶜ = (leadingVisitsFinset M).map M.val.toEmbedding := by
    ext i
    have hsymm : M.val.symm i = M.val i := (Equiv.symm_apply_eq _).2 (M.apply_apply i).symm
    simp only [Finset.mem_compl, leadingVisitsFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt, Finset.mem_map_equiv, hsymm, M.apply_apply]
    exact le_iff_lt_or_eq.trans (or_iff_left (M.apply_ne i))
  have h := Finset.card_add_card_compl (leadingVisitsFinset M)
  simp [hcompl] at h
  omega

/-- The `c`-th chord endpoints `(firstVisit M c, secondVisit M c)` ordered by first visit. -/
@[expose]
def firstVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (c : Fin n) : Fin (2 * n) :=
  ((leadingVisitsFinset M).orderIsoOfFin (card_leadingVisitsFinset M) c).val

/-- The second visit of the `c`-th chord of `M`. -/
@[expose]
def secondVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (c : Fin n) : Fin (2 * n) :=
  M.val (firstVisit M c)

/-- Definitional evaluation of `secondVisit`. -/
theorem secondVisit_apply {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (c : Fin n) :
    secondVisit M c = M.val (firstVisit M c) :=
  rfl

/-- The first visit of chord `c` strictly precedes its second visit. -/
theorem firstVisit_lt_secondVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (c : Fin n) :
    firstVisit M c < secondVisit M c :=
  (Finset.mem_filter.mp
    ((leadingVisitsFinset M).orderIsoOfFin (card_leadingVisitsFinset M) c).prop).2

/-- `firstVisit M` is strictly monotone in the crossing index `c : Fin n`. -/
theorem strictMono_firstVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    StrictMono (firstVisit M) := by
  intro c₁ c₂ h
  exact ((leadingVisitsFinset M).orderIsoOfFin (card_leadingVisitsFinset M)).strictMono h

/-- The crossing index `c : Fin n` of the chord incident to visit `i : Fin (2 * n)`, ordered by
first visit. -/
@[expose]
def chordRank {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) : Fin n :=
  ((leadingVisitsFinset M).orderIsoOfFin (card_leadingVisitsFinset M)).symm
    ⟨min i (M.val i), by
      simp only [leadingVisitsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne (M.apply_ne i).symm with h | h
      · rwa [min_eq_left h.le]
      · rwa [min_eq_right h.le, M.apply_apply]⟩

@[simp]
theorem chordRank_firstVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (c : Fin n) :
    chordRank M (firstVisit M c) = c := by
  have hle : firstVisit M c ≤ M.val (firstVisit M c) := (firstVisit_lt_secondVisit M c).le
  rw [chordRank]
  have hsub : (⟨min (firstVisit M c) (M.val (firstVisit M c)), by
      simp only [leadingVisitsFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        min_eq_left hle]
      exact firstVisit_lt_secondVisit M c⟩ : leadingVisitsFinset M) =
      (leadingVisitsFinset M).orderIsoOfFin (card_leadingVisitsFinset M) c :=
    Subtype.ext (min_eq_left hle)
  rw [hsub, OrderIso.symm_apply_apply]

theorem chordRank_partner {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (a : Fin (2 * n)) :
    chordRank M (M.val a) = chordRank M a := by
  simp [chordRank, M.apply_apply, min_comm]

/-- The first visit of `chordRank M i` is `min i (M.val i)`. -/
theorem firstVisit_chordRank {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    firstVisit M (chordRank M i) = min i (M.val i) := by
  simp only [firstVisit, chordRank, OrderIso.apply_symm_apply]

private theorem orderIsoFinOfCardEq_fin_apply {m : ℕ} (h : Fintype.card (Fin m) = m)
    (x : Fin m) : Fintype.orderIsoFinOfCardEq (Fin m) h x = x := by
  have hid : (Fintype.orderIsoFinOfCardEq (Fin m) h : Fin m → Fin m) = id :=
    (Fintype.orderIsoFinOfCardEq (Fin m) h).strictMono.range_inj_of_wellFoundedLT strictMono_id |>.1
      (by simp)
  exact congrFun hid x

/-- Construct a `TauCeti.BasedOrientedGaussCode n` from a chord matching `M` and crossing signs
`sign : Fin n → ℤˣ`. -/
@[expose]
noncomputable def toBasedOrientedGaussCode {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) : BasedOrientedGaussCode n :=
  BasedOrientedGaussCode.ofPerfectMatching (Fintype.card_fin (2 * n)) M
    (canonicalOver M) (canonicalOver_partner M) (fun i ↦ sign (chordRank M i))

/-- The partner matching of `toBasedOrientedGaussCode M sign` is `M`. -/
@[simp]
theorem toBasedOrientedGaussCode_partner {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) :
    (toBasedOrientedGaussCode M sign).partner = M := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have h := BasedOrientedGaussCode.orderIsoFinOfCardEq_ofPerfectMatching_partner
    (Fintype.card_fin (2 * n)) M (canonicalOver M) (canonicalOver_partner M)
    (fun i ↦ sign (chordRank M i)) i
  simpa [toBasedOrientedGaussCode, orderIsoFinOfCardEq_fin_apply] using h

/-- The over/under decoration of `toBasedOrientedGaussCode M sign` is `canonicalOver M`. -/
@[simp]
theorem toBasedOrientedGaussCode_over {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) :
    (toBasedOrientedGaussCode M sign).over = canonicalOver M := by
  funext i
  simp [toBasedOrientedGaussCode, orderIsoFinOfCardEq_fin_apply]

/-- Visiting `firstVisit M c` in `toBasedOrientedGaussCode M sign` yields crossing `c`. -/
theorem toBasedOrientedGaussCode_visit_firstVisit {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) (c : Fin n) :
    (toBasedOrientedGaussCode M sign).visit (firstVisit M c) = c := by
  have hmono : StrictMono
      (fun x : Fin n ↦ (toBasedOrientedGaussCode M sign).visit (firstVisit M x)) := by
    intro c₁ c₂ h
    rw [toBasedOrientedGaussCode, BasedOrientedGaussCode.ofPerfectMatching_visit_lt_visit_iff,
      orderIsoFinOfCardEq_fin_apply, orderIsoFinOfCardEq_fin_apply]
    have h1 : firstVisit M c₁ ≤ M.val (firstVisit M c₁) := (firstVisit_lt_secondVisit M c₁).le
    have h2 : firstVisit M c₂ ≤ M.val (firstVisit M c₂) := (firstVisit_lt_secondVisit M c₂).le
    change min (firstVisit M c₁) (M.val (firstVisit M c₁)) <
      min (firstVisit M c₂) (M.val (firstVisit M c₂))
    rw [min_eq_left h1, min_eq_left h2]
    exact strictMono_firstVisit M h
  have hrange :
      Set.range (fun x : Fin n ↦ (toBasedOrientedGaussCode M sign).visit (firstVisit M x)) =
        Set.univ :=
    (Finite.injective_iff_surjective.1 hmono.injective).range_eq
  have hid :
      (fun x : Fin n ↦ (toBasedOrientedGaussCode M sign).visit (firstVisit M x)) = id :=
    (hmono.range_inj_of_wellFoundedLT strictMono_id).1 (hrange.trans Set.range_id.symm)
  exact congrFun hid c

/-- Visiting `i` in `toBasedOrientedGaussCode M sign` yields `chordRank M i`. -/
@[simp]
theorem toBasedOrientedGaussCode_visit {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) (i : Fin (2 * n)) :
    (toBasedOrientedGaussCode M sign).visit i = chordRank M i := by
  have h : (toBasedOrientedGaussCode M sign).visit i =
      (toBasedOrientedGaussCode M sign).visit (min i (M.val i)) := by
    rw [(toBasedOrientedGaussCode M sign).visit_eq_iff, toBasedOrientedGaussCode_partner]
    rcases min_choice i (M.val i) with h | h <;> simp [h]
  rw [h, ← firstVisit_chordRank M i, toBasedOrientedGaussCode_visit_firstVisit]

/-- The crossing signs of `toBasedOrientedGaussCode M sign` are `sign`. -/
@[simp]
theorem toBasedOrientedGaussCode_sign {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (sign : Fin n → ℤˣ) :
    (toBasedOrientedGaussCode M sign).sign = sign := by
  funext c
  have h1 := BasedOrientedGaussCode.ofPerfectMatching_sign_visit (Fintype.card_fin (2 * n)) M
    (canonicalOver M) (canonicalOver_partner M) (fun i ↦ sign (chordRank M i))
    (fun a ↦ congrArg sign (chordRank_partner M a)) (firstVisit M c)
  change (toBasedOrientedGaussCode M sign).sign
      ((toBasedOrientedGaussCode M sign).visit (firstVisit M c)) =
    sign (chordRank M
      (Fintype.orderIsoFinOfCardEq (Fin (2 * n)) (Fintype.card_fin (2 * n)) (firstVisit M c)))
    at h1
  have h2 : (toBasedOrientedGaussCode M sign).visit (firstVisit M c) = c :=
    toBasedOrientedGaussCode_visit_firstVisit M sign c
  rw [orderIsoFinOfCardEq_fin_apply, chordRank_firstVisit, h2] at h1
  exact h1

end DihedralAndGaussCode

section Realizability

/-- A chord matching `M : PerfectMatching (Fin (2 * n))` is **planar realizable** if there exists
a single-component planar closed curve diagram `P : TauCeti.OrientedPDCode n` whose cyclic
traversal reads off `M`. -/
@[expose]
def IsRealizableMatching {n : ℕ} (M : PerfectMatching (Fin (2 * n))) : Prop :=
  ∃ (P : OrientedPDCode n) (e : Fin (2 * n) ≃ {h : Fin (4 * n) // P.orientation h = true}),
    P.toPDCode.IsPlanar ∧ P.crossinglessComponentCount = 0 ∧
      P.toPDCode.crossingComponentCount = 1 ∧
      (∀ i, e (finRotate _ i) = P.componentPermOutgoing (e i)) ∧
      (P.gaussCodeOfEquiv e).partner = M

/-- Definitional characterization of `IsRealizableMatching`. -/
theorem isRealizableMatching_def {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    IsRealizableMatching M ↔
      ∃ (P : OrientedPDCode n) (e : Fin (2 * n) ≃ {h : Fin (4 * n) // P.orientation h = true}),
        P.toPDCode.IsPlanar ∧ P.crossinglessComponentCount = 0 ∧
          P.toPDCode.crossingComponentCount = 1 ∧
          (∀ i, e (finRotate _ i) = P.componentPermOutgoing (e i)) ∧
          (P.gaussCodeOfEquiv e).partner = M :=
  Iff.rfl

/-- A Gauss diagram `(G, H)` is **realizable** if its induced chord matching is planar
realizable. -/
@[expose]
def IsRealizable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) : Prop :=
  IsRealizableMatching (chordMatching G hreg H hH n hn)

/-- Definitional characterization of `IsRealizable`. -/
theorem isRealizable_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) :
    IsRealizable G hreg H hH n hn ↔
      IsRealizableMatching (chordMatching G hreg H hH n hn) :=
  Iff.rfl

private theorem gaussCodeOfEquiv_partner_eq_iff {n : ℕ} (P : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // P.orientation h = true}) (i j : Fin (2 * n)) :
    (P.gaussCodeOfEquiv e).partner.val i = j ↔
      i ≠ j ∧ (P.outgoingHalfEdgeDataEquiv (e i)).1 = (P.outgoingHalfEdgeDataEquiv (e j)).1 := by
  have hv := (P.gaussCodeOfEquiv e).visit_eq_iff i j
  simp only [OrientedPDCode.gaussCodeOfEquiv_visit] at hv
  constructor
  · intro hij
    refine ⟨?_, hv.mpr (Or.inr hij.symm)⟩
    intro heq
    exact (P.gaussCodeOfEquiv e).partner.apply_ne i (hij.trans heq.symm)
  · rintro ⟨hne, hvisit⟩
    exact ((hv.mp hvisit).resolve_left hne.symm).symm

/-- Reindexing an outgoing traversal permutes the partner matching by `σ.symm`. -/
theorem gaussCodeOfEquiv_partner_trans {n : ℕ} (P : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // P.orientation h = true})
    (σ : Equiv.Perm (Fin (2 * n))) :
    (P.gaussCodeOfEquiv (σ.trans e)).partner =
      PerfectMatching.congr σ.symm (P.gaussCodeOfEquiv e).partner := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [gaussCodeOfEquiv_partner_eq_iff]
  simp only [Equiv.trans_apply, PerfectMatching.congr_val_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  set j := (P.gaussCodeOfEquiv e).partner.val (σ i)
  have hj : (P.gaussCodeOfEquiv e).partner.val (σ i) = j := rfl
  rw [gaussCodeOfEquiv_partner_eq_iff] at hj
  exact ⟨fun hij ↦ hj.1 (by simp [hij]), hj.2⟩

/-- Rotating the basepoint of a chord matching preserves `IsRealizableMatching`. -/
theorem isRealizableMatching_congr_finRotate {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    IsRealizableMatching M →
      IsRealizableMatching (PerfectMatching.congr (finRotate (2 * n)) M) := by
  rintro ⟨P, e, hplan, hcl, hcc, he, hpart⟩
  refine ⟨P, (finRotate (2 * n)).symm.trans e, hplan, hcl, hcc, fun i ↦ ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    have h1 : (finRotate (2 * n)).symm (finRotate (2 * n) i) = i :=
      Equiv.symm_apply_apply (finRotate (2 * n)) i
    have h2 : finRotate (2 * n) ((finRotate (2 * n)).symm i) = i :=
      Equiv.apply_symm_apply (finRotate (2 * n)) i
    rw [h1]
    have hhe := he ((finRotate (2 * n)).symm i)
    rwa [h2] at hhe
  · rw [gaussCodeOfEquiv_partner_trans, Equiv.symm_symm, hpart]

private theorem finRotate_rev_finRotate {m : ℕ} (i : Fin m) :
    finRotate m (Fin.rev (finRotate m i)) = Fin.rev i := by
  rcases m with _ | m
  · exact Fin.elim0 i
  · have h := Fin.rev_finRotate_symm (finRotate (m + 1) i)
    have hsub : finRotate (m + 1) i - 1 = i := by
      rw [← finRotate_symm_apply, Equiv.symm_apply_apply]
    rw [hsub] at h
    exact h.symm

private theorem rev_finRotate_finRotate {m : ℕ} (i : Fin m) :
    Fin.rev (finRotate m (finRotate m i)) = (finRotate m).symm (Fin.rev (finRotate m i)) := by
  symm
  rw [Equiv.symm_apply_eq]
  exact (finRotate_rev_finRotate (finRotate m i)).symm

private theorem halfEdgeDataEquiv_reverse_fst {n : ℕ} (P : OrientedPDCode n) (h : Fin (4 * n)) :
    (P.reverse.halfEdgeDataEquiv h).1 = (P.halfEdgeDataEquiv h).1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := ((PDCode.crossingSlotEquiv n).trans P.halfEdge).surjective h
  have hrev : P.reverse.halfEdge (PDCode.crossingSlotEquiv n (c, s)) =
      P.halfEdge (PDCode.crossingSlotEquiv n (c, s)) := by
    simpa only [PDCode.crossing_apply] using
      congrArg (fun C : PDCode n ↦ C.crossing c s) P.reverse_toPDCode
  have h1 :
      (P.reverse.halfEdgeDataEquiv (P.reverse.halfEdge (PDCode.crossingSlotEquiv n (c, s)))).1 =
        c := by
    simp only [OrientedPDCode.halfEdgeDataEquiv_crossing]
  have h2 :
      (P.halfEdgeDataEquiv (P.halfEdge (PDCode.crossingSlotEquiv n (c, s)))).1 = c := by
    simp only [OrientedPDCode.halfEdgeDataEquiv_crossing]
  rw [Equiv.trans_apply, h2, ← hrev, h1]

/-- Reversing the orientation of a chord matching preserves `IsRealizableMatching`. -/
theorem isRealizableMatching_congr_rev {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    IsRealizableMatching M → IsRealizableMatching (PerfectMatching.congr Fin.revPerm M) := by
  rintro ⟨P, e, hplan, hcl, hcc, he, hpart⟩
  let f : Fin (2 * n) ≃ Fin (2 * n) := (finRotate (2 * n)).trans Fin.revPerm
  let e' : Fin (2 * n) ≃ {h : Fin (4 * n) // P.reverse.orientation h = true} :=
    f.trans (e.trans P.reverseOutgoingEquiv)
  have hf_rot : ∀ i, finRotate (2 * n) (f i) = Fin.rev i := fun i ↦ finRotate_rev_finRotate i
  have hturn : ∀ j, P.edgePair.val (e j).val =
      P.toPDCode.crossingTurn (e (finRotate (2 * n) j)).val := by
    intro j
    have hcomp := congrArg Subtype.val (he j)
    simp only [OrientedPDCode.componentPermOutgoing_apply, PDCode.componentPerm_apply] at hcomp
    exact (P.toPDCode.crossingTurn_apply_apply _).symm.trans
      (congrArg P.toPDCode.crossingTurn hcomp.symm)
  refine ⟨P.reverse, e', ?_, ?_, ?_, fun i ↦ ?_, ?_⟩
  · simpa only [OrientedPDCode.reverse_toPDCode] using hplan
  · simpa only [OrientedPDCode.reverse_toPDCode] using hcl
  · simpa only [OrientedPDCode.reverse_toPDCode] using hcc
  · apply Subtype.ext
    simp only [e', Equiv.trans_apply, OrientedPDCode.reverseOutgoingEquiv_apply,
      OrientedPDCode.componentPermOutgoing_apply, OrientedPDCode.reverse_toPDCode,
      PDCode.componentPerm_apply, P.edgePair.apply_apply]
    rw [hturn (f (finRotate (2 * n) i))]
    congr 2
    simp only [f, Equiv.trans_apply, Fin.revPerm_apply]
    rw [rev_finRotate_finRotate, Equiv.apply_symm_apply]
  · apply Subtype.ext
    apply Equiv.ext
    intro i
    rw [gaussCodeOfEquiv_partner_eq_iff]
    simp only [e', Equiv.trans_apply, OrientedPDCode.outgoingHalfEdgeDataEquiv_apply,
      OrientedPDCode.reverseOutgoingEquiv_apply, halfEdgeDataEquiv_reverse_fst]
    have hdata : ∀ k, (P.halfEdgeDataEquiv (P.edgePair.val (e (f k)).val)).1 =
        (P.outgoingHalfEdgeDataEquiv (e (Fin.rev k))).1 := by
      intro k
      rw [hturn (f k), OrientedPDCode.halfEdgeDataEquiv_crossingTurn, hf_rot k]
      simp
    set j := (PerfectMatching.congr Fin.revPerm M).val i
    have hj : Fin.rev j = M.val (Fin.rev i) := by
      simp [j, PerfectMatching.congr_val_apply]
    rw [hdata i, hdata j, hj, ← hpart]
    have hpair := (gaussCodeOfEquiv_partner_eq_iff P e (Fin.rev i)
      ((P.gaussCodeOfEquiv e).partner.val (Fin.rev i))).mp rfl
    refine ⟨fun hij ↦ hpair.1 ?_, hpair.2⟩
    calc
      Fin.rev i = Fin.rev j := congrArg Fin.rev hij
      _ = (P.gaussCodeOfEquiv e).partner.val (Fin.rev i) := by
        rw [hj, ← hpart]

/-- Dihedral-equivalent chord matchings have the same planar realizability. -/
theorem isRealizableMatching_of_dihedralEquiv {n : ℕ} {M₁ M₂ : PerfectMatching (Fin (2 * n))}
    (h : IsDihedralEquiv M₁ M₂) (h₁ : IsRealizableMatching M₁) :
    IsRealizableMatching M₂ := by
  rcases h with ⟨rev, k, rfl⟩
  have hrot : ∀ r,
      IsRealizableMatching (PerfectMatching.congr (finRotate (2 * n) ^ r) M₁) := by
    intro r
    induction r with
    | zero =>
      convert h₁
      simp [Equiv.Perm.one_def]
    | succ r ih =>
      have hmul :
          finRotate (2 * n) ^ (r + 1) = (finRotate (2 * n) ^ r).trans (finRotate (2 * n)) := by
        ext x
        simp [pow_succ']
      rw [hmul, ← PerfectMatching.congr_trans]
      exact isRealizableMatching_congr_finRotate _ ih
  cases rev
  · simpa using hrot k
  · rw [← PerfectMatching.congr_trans]
    exact isRealizableMatching_congr_rev _ (hrot k)

/-- Symmetric iff version of `isRealizableMatching_of_dihedralEquiv`. -/
theorem isRealizableMatching_iff_of_dihedralEquiv {n : ℕ} {M₁ M₂ : PerfectMatching (Fin (2 * n))}
    (h : IsDihedralEquiv M₁ M₂) :
    IsRealizableMatching M₁ ↔ IsRealizableMatching M₂ :=
  ⟨isRealizableMatching_of_dihedralEquiv h, isRealizableMatching_of_dihedralEquiv h.symm⟩

private theorem crossingVisit_flip_eq {n : ℕ} (D₁ D₂ : BasedOrientedGaussCode n)
    (hvisit : D₁.visit = D₂.visit) (c : Fin n)
    (hov : ∀ i, D₁.visit i = c → D₁.over i = !D₂.over i) (s : Fin 4) :
    D₂.crossingVisit c (if s = 0 ∨ s = 2 then 1 else 0) = D₁.crossingVisit c s := by
  apply D₂.visitDataEquiv.injective
  apply Prod.ext
  · simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
      BasedOrientedGaussCode.visit_crossingVisit, ← hvisit, D₁.visit_crossingVisit]
  · simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
      BasedOrientedGaussCode.over_crossingVisit]
    have h1 := hov (D₁.crossingVisit c s) (D₁.visit_crossingVisit c s)
    rw [D₁.over_crossingVisit] at h1
    split_ifs with hs <;> cases h2 : D₂.over (D₁.crossingVisit c s) <;> simp_all

private theorem crossingRotation_toOrientedPDCode_eq {n : ℕ}
    (D₁ D₂ : BasedOrientedGaussCode n)
    (hvisit : D₁.visit = D₂.visit)
    (hflip : ∀ c : Fin n,
      ((∀ i, D₁.visit i = c → D₁.over i = D₂.over i) ∧ D₁.sign c = D₂.sign c) ∨
      ((∀ i, D₁.visit i = c → D₁.over i = !D₂.over i) ∧ D₁.sign c = -D₂.sign c)) :
    D₁.toOrientedPDCode.toPDCode.crossingRotation =
      D₂.toOrientedPDCode.toPDCode.crossingRotation := by
  have hslot : ∀ (c : Fin n), ∃ shift : Fin 4, ∀ s : Fin 4,
      D₂.toOrientedPDCode.crossing c (s + shift) = D₁.toOrientedPDCode.crossing c s := by
    intro c
    rcases hflip c with ⟨hov, hsg⟩ | ⟨hov, hsg⟩
    · refine ⟨0, fun s ↦ ?_⟩
      rw [add_zero, PDCode.crossing_apply, PDCode.crossing_apply,
        D₁.toOrientedPDCode_crossing, D₂.toOrientedPDCode_crossing]
      congr 1
      apply Prod.ext
      · apply D₂.visitDataEquiv.injective
        simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
          BasedOrientedGaussCode.visit_crossingVisit, BasedOrientedGaussCode.over_crossingVisit]
        apply Prod.ext
        · rw [← hvisit, D₁.visit_crossingVisit]
        · exact (D₁.over_crossingVisit c s).symm.trans (hov _ (D₁.visit_crossingVisit c s))
      · simp [BasedOrientedGaussCode.crossingOutgoing_def, hsg]
    · have h0_eq : D₂.crossingVisit c 1 = D₁.crossingVisit c 0 := by
        simpa using crossingVisit_flip_eq D₁ D₂ hvisit c hov 0
      have h1_eq : D₂.crossingVisit c 0 = D₁.crossingVisit c 1 := by
        simpa using crossingVisit_flip_eq D₁ D₂ hvisit c hov 1
      have h2_eq : D₂.crossingVisit c 3 = D₁.crossingVisit c 0 := by
        have h := D₂.crossingVisit_oppositeCrossingSlot c 1
        rw [PDCode.oppositeCrossingSlot_apply] at h
        simpa [h0_eq] using h
      have h3_eq : D₂.crossingVisit c 2 = D₁.crossingVisit c 1 := by
        have h := D₂.crossingVisit_oppositeCrossingSlot c 0
        rw [PDCode.oppositeCrossingSlot_apply] at h
        simpa [h1_eq] using h
      have h02 : D₁.crossingVisit c 0 = D₁.crossingVisit c 2 := by
        have h := D₁.crossingVisit_oppositeCrossingSlot c 0
        rw [PDCode.oppositeCrossingSlot_apply] at h
        exact h.symm
      have h13 : D₁.crossingVisit c 1 = D₁.crossingVisit c 3 := by
        have h := D₁.crossingVisit_oppositeCrossingSlot c 1
        rw [PDCode.oppositeCrossingSlot_apply] at h
        exact h.symm
      rcases Int.units_eq_one_or (D₁.sign c) with hs1 | hs1
      · have hs2 : D₂.sign c = -1 := by
          have := congrArg Neg.neg hsg
          simpa [hs1] using this.symm
        have hs2_ne : D₂.sign c ≠ 1 := by rw [hs2]; decide
        refine ⟨3, fun s ↦ ?_⟩
        rw [PDCode.crossing_apply, PDCode.crossing_apply,
          D₁.toOrientedPDCode_crossing, D₂.toOrientedPDCode_crossing]
        fin_cases s <;>
          simp [BasedOrientedGaussCode.crossingOutgoing_def, hs1, hs2_ne,
            h0_eq, h1_eq, h2_eq, h3_eq, h02, h13]
      · have hs1_ne : D₁.sign c ≠ 1 := by rw [hs1]; decide
        have hs2 : D₂.sign c = 1 := by
          have := congrArg Neg.neg hsg
          simpa [hs1] using this.symm
        refine ⟨1, fun s ↦ ?_⟩
        rw [PDCode.crossing_apply, PDCode.crossing_apply,
          D₁.toOrientedPDCode_crossing, D₂.toOrientedPDCode_crossing]
        fin_cases s <;>
          simp [BasedOrientedGaussCode.crossingOutgoing_def, hs1_ne, hs2,
            h0_eq, h1_eq, h2_eq, h3_eq, h02, h13]
  ext h
  obtain ⟨x, rfl⟩ := D₁.toOrientedPDCode.toPDCode.halfEdge.surjective h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
  obtain ⟨shift, hc⟩ := hslot c
  have hlhs : D₁.toOrientedPDCode.crossing c (s + 1) =
      D₂.toOrientedPDCode.crossing c (s + 1 + shift) := (hc (s + 1)).symm
  have hrhs : D₁.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s)) =
      D₂.toOrientedPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s + shift)) := by
    rw [← PDCode.crossing_apply, ← hc s, PDCode.crossing_apply]
  rw [PDCode.crossingRotation_crossing, hlhs, hrhs, PDCode.crossingRotation_crossing]
  congr 2
  abel_nf

private theorem over_eq_of_visit_eq {n : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (G₁ D : BasedOrientedGaussCode n) (hpart1 : G₁.partner = M) (hvisitD : D.visit = G₁.visit)
    (hoverD : D.over = canonicalOver M) (hc_first : ∀ c, D.visit (firstVisit M c) = c)
    (c : Fin n) (i : Fin (2 * n)) (hi : D.visit i = c) :
    D.over i =
      if G₁.over (firstVisit M c) = true then G₁.over i else !G₁.over i := by
  have hi' : G₁.visit i = G₁.visit (firstVisit M c) := by
    rw [← hvisitD, hi, hc_first c]
  rw [hoverD]
  rcases (G₁.visit_eq_iff (firstVisit M c) i).mp hi'.symm with rfl | hj
  · have hlt : canonicalOver M (firstVisit M c) = true :=
      decide_eq_true (firstVisit_lt_secondVisit M c)
    rw [hlt]
    cases G₁.over (firstVisit M c) <;> rfl
  · rw [hpart1] at hj
    subst hj
    have hlt : canonicalOver M (M.val (firstVisit M c)) = false := by
      have hlt_lt : firstVisit M c < M.val (firstVisit M c) := firstVisit_lt_secondVisit M c
      rw [canonicalOver_partner, canonicalOver, decide_eq_true hlt_lt, Bool.not_true]
    have hg : G₁.over (M.val (firstVisit M c)) = !G₁.over (firstVisit M c) := by
      simpa [hpart1] using G₁.over_partner (firstVisit M c)
    rw [hlt, hg]
    cases G₁.over (firstVisit M c) <;> rfl

/-- A chord matching `M` is planar realizable iff there exists a crossing-sign assignment `sign`
for which the converted `TauCeti.PDCode` is planar (assuming `n ≠ 0`). -/
theorem isRealizableMatching_iff_exists_sign_isPlanar {n : ℕ} (hn : n ≠ 0)
    (M : PerfectMatching (Fin (2 * n))) :
    IsRealizableMatching M ↔
      ∃ sign : Fin n → ℤˣ,
        (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.IsPlanar := by
  constructor
  · rintro ⟨P, e, hplan, _, _, he, hpart⟩
    let G₀ := P.gaussCodeOfEquiv e
    have hplan0 : G₀.toOrientedPDCode.toPDCode.IsPlanar :=
      (P.gaussCodeOfEquiv_isPlanar_iff e he).mpr hplan
    let D₀ := toBasedOrientedGaussCode M (fun _ ↦ 1)
    have hvisit_iff : ∀ i j, G₀.visit i = G₀.visit j ↔ D₀.visit i = D₀.visit j := by
      intro i j
      rw [G₀.visit_eq_iff, D₀.visit_eq_iff, hpart, toBasedOrientedGaussCode_partner]
    let σFun : Fin n → Fin n := fun c ↦ D₀.visit (Function.surjInv G₀.visit_surjective c)
    have hσ_visit : ∀ i, σFun (G₀.visit i) = D₀.visit i := by
      intro i
      exact (hvisit_iff _ _).mp (Function.surjInv_eq G₀.visit_surjective (G₀.visit i))
    have hσ_surj : Function.Surjective σFun := by
      intro c
      obtain ⟨i, rfl⟩ := D₀.visit_surjective c
      exact ⟨G₀.visit i, hσ_visit i⟩
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective σFun ⟨Finite.injective_iff_surjective.2 hσ_surj, hσ_surj⟩
    let G₁ := G₀.relabel σ
    have hplan1 : G₁.toOrientedPDCode.toPDCode.IsPlanar := by
      rw [G₀.toOrientedPDCode_relabel σ, OrientedPDCode.relabel_toPDCode, PDCode.isPlanar_relabel]
      exact hplan0
    have hvisit1 : G₁.visit = D₀.visit := by
      funext i
      rw [BasedOrientedGaussCode.visit_relabel]
      exact hσ_visit i
    have hpart1 : G₁.partner = M := by
      rw [G₀.partner_relabel, hpart]
    let sign : Fin n → ℤˣ := fun c ↦
      if G₁.over (firstVisit M c) = true then G₁.sign c else -G₁.sign c
    refine ⟨sign, ?_⟩
    let D := toBasedOrientedGaussCode M sign
    have hvisitD : D.visit = G₁.visit := by
      rw [hvisit1]
      funext i
      simp [D, D₀]
    have hflip : ∀ c : Fin n,
        ((∀ i, D.visit i = c → D.over i = G₁.over i) ∧ D.sign c = G₁.sign c) ∨
        ((∀ i, D.visit i = c → D.over i = !G₁.over i) ∧ D.sign c = -G₁.sign c) := by
      intro c
      have hov_eq := over_eq_of_visit_eq M G₁ D hpart1 hvisitD
        (toBasedOrientedGaussCode_over M sign) (toBasedOrientedGaussCode_visit_firstVisit M sign) c
      have hsign_eq : D.sign c = sign c := congrFun (toBasedOrientedGaussCode_sign M sign) c
      by_cases hov : G₁.over (firstVisit M c) = true
      · left
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · simpa [hov] using hov_eq i hi
        · simp [hsign_eq, sign, hov]
      · right
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · simpa [hov] using hov_eq i hi
        · simp [hsign_eq, sign, hov]
    have hrot := crossingRotation_toOrientedPDCode_eq D G₁ hvisitD hflip
    have hedge : D.toOrientedPDCode.toPDCode.edgePair = G₁.toOrientedPDCode.toPDCode.edgePair := by
      apply Subtype.ext
      apply Equiv.ext
      intro h
      obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
      simp
    have htriple : D.toOrientedPDCode.toPDCode.toPermutationTriple =
        G₁.toOrientedPDCode.toPDCode.toPermutationTriple := by
      refine PermutationTriple.ext_of_two ?_ ?_
      · simpa only [PDCode.toPermutationTriple_σ0] using hrot
      · simpa only [PDCode.toPermutationTriple_σ1] using congrArg Subtype.val hedge
    have hplanD : D.toOrientedPDCode.toPDCode.IsPlanar := by
      rw [PDCode.isPlanar_def, htriple, ← PDCode.isPlanar_def]
      exact hplan1
    exact hplanD
  · rintro ⟨sign, hplan⟩
    let D := toBasedOrientedGaussCode M sign
    refine ⟨D.toOrientedPDCode, D.outgoingHalfEdgeEquiv, hplan, ?_, ?_, fun i ↦ ?_, ?_⟩
    · simp [D, hn]
    · simp [D, hn]
    · simp [D]
    · simp [D]

end Realizability

end Papers.arxiv_2407_09144

