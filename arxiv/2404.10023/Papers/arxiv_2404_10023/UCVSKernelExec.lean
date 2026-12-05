module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVSKernelCase2
import Mathlib.Tactic.Linarith

/-!
# Executable Kernelizers and Soundness for `UCEVS` and `UCIVS` (`arXiv:2404.10023`, §3.1–§3.2)

This module constructs the concrete list-graph kernelizers `ucevsKernelRaw` (at most `3k ≤ 4k`
vertices for `k ≥ 1`, proving Theorem `\ref{UCEVSkernel}`) and `ucivsKernelRaw` (at most
`2k^2 + k` vertices for `k ≥ 1`, repairing the refuted Case 2 peeling rule), and proves:
1. Graph-isomorphism invariance of `UCEVS` and `UCIVS`.
2. Exact bijection between `forcedReps G d` and `forcedCliques G.induced d`.
3. Graph isomorphism for `disjointUnionCliquesGraph H t s` (`H ⊔ t K_s`).
4. Full soundness, parameter non-increase, and vertex-count bounds for both kernelizers.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Finset

/-! ### Section 1: Graph-Isomorphism Invariance of `UCIVS` and `UCEVS` -/

theorem hasInclusiveSplitSeq_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (iso : G ≃g H) :
    HasInclusiveSplitSeqTo G k IsUniformClusterGraph →
      HasInclusiveSplitSeqTo H k IsUniformClusterGraph := by
  intro h
  induction k generalizing V W G H with
  | zero => exact isUniformClusterGraph_of_iso iso h
  | succ k ih =>
    rcases h with hU | ⟨v, G', hsp, hrest⟩
    · exact Or.inl (isUniformClusterGraph_of_iso iso hU)
    · let e : Option V ≃ Option W := Equiv.optionCongr iso.toEquiv
      let H' : SimpleGraph (Option W) :=
        { Adj := fun a b => G'.Adj (e.symm a) (e.symm b)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun a h => G'.loopless.irrefl _ h⟩ }
      have iso' : G' ≃g H' :=
        { toEquiv := e
          map_rel_iff' := by intro a b; simp [H'] }
      have he_some : ∀ w, e.symm (some w) = some (iso.symm w) := fun _ => rfl
      have he_none : e.symm none = none := rfl
      have hspH : IsInclusiveSplitAt H (iso v) H' := by
        refine ⟨?_, ?_, ?_⟩
        · intro h
          change G'.Adj (e.symm (some (iso v))) (e.symm none) at h
          rw [he_some, he_none, iso.symm_apply_apply] at h
          exact hsp.not_adj_copies h
        · intro x y hx hy
          have hx' : iso.symm x ≠ v := fun h => hx (by rw [← h]; simp)
          have hy' : iso.symm y ≠ v := fun h => hy (by rw [← h]; simp)
          change G'.Adj (e.symm (some x)) (e.symm (some y)) ↔ H.Adj x y
          rw [he_some, he_some]
          exact (hsp.adj_other (iso.symm x) (iso.symm y) hx' hy').trans iso.symm.map_rel_iff
        · intro a
          change (G'.Adj (e.symm (some (iso v))) (e.symm (some a)) ∨
            G'.Adj (e.symm none) (e.symm (some a))) ↔ H.Adj (iso v) a
          rw [he_some, he_some, he_none, iso.symm_apply_apply]
          exact (hsp.adj_copies_iff (iso.symm a)).trans (by
            have h1 := iso.symm.map_rel_iff (a := iso v) (b := a)
            simpa using h1)
      exact Or.inr ⟨iso v, H', hspH, ih iso' hrest⟩

theorem hasExclusiveSplitSeq_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (iso : G ≃g H) :
    HasExclusiveSplitSeqTo G k IsUniformClusterGraph →
      HasExclusiveSplitSeqTo H k IsUniformClusterGraph := by
  intro h
  induction k generalizing V W G H with
  | zero => exact isUniformClusterGraph_of_iso iso h
  | succ k ih =>
    rcases h with hU | ⟨v, G', hsp, hrest⟩
    · exact Or.inl (isUniformClusterGraph_of_iso iso hU)
    · let e : Option V ≃ Option W := Equiv.optionCongr iso.toEquiv
      let H' : SimpleGraph (Option W) :=
        { Adj := fun a b => G'.Adj (e.symm a) (e.symm b)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun a h => G'.loopless.irrefl _ h⟩ }
      have iso' : G' ≃g H' :=
        { toEquiv := e
          map_rel_iff' := by intro a b; simp [H'] }
      have he_some : ∀ w, e.symm (some w) = some (iso.symm w) := fun _ => rfl
      have he_none : e.symm none = none := rfl
      have hspInc : IsInclusiveSplitAt H (iso v) H' := by
        refine ⟨?_, ?_, ?_⟩
        · intro h
          change G'.Adj (e.symm (some (iso v))) (e.symm none) at h
          rw [he_some, he_none, iso.symm_apply_apply] at h
          exact hsp.not_adj_copies h
        · intro x y hx hy
          have hx' : iso.symm x ≠ v := fun h => hx (by rw [← h]; simp)
          have hy' : iso.symm y ≠ v := fun h => hy (by rw [← h]; simp)
          change G'.Adj (e.symm (some x)) (e.symm (some y)) ↔ H.Adj x y
          rw [he_some, he_some]
          exact (hsp.adj_other (iso.symm x) (iso.symm y) hx' hy').trans iso.symm.map_rel_iff
        · intro a
          change (G'.Adj (e.symm (some (iso v))) (e.symm (some a)) ∨
            G'.Adj (e.symm none) (e.symm (some a))) ↔ H.Adj (iso v) a
          rw [he_some, he_some, he_none, iso.symm_apply_apply]
          exact (hsp.adj_copies_iff (iso.symm a)).trans (by
            have h1 := iso.symm.map_rel_iff (a := iso v) (b := a)
            simpa using h1)
      have hspH : IsExclusiveSplitAt H (iso v) H' :=
        ⟨hspInc, fun u ⟨h1, h2⟩ => by
          change G'.Adj (e.symm (some (iso v))) (e.symm (some u)) at h1
          change G'.Adj (e.symm none) (e.symm (some u)) at h2
          rw [he_some, he_some, iso.symm_apply_apply] at h1
          rw [he_none, he_some] at h2
          exact hsp.disjoint_nbhd (iso.symm u) ⟨h1, h2⟩⟩
      exact Or.inr ⟨iso v, H', hspH, ih iso' hrest⟩

theorem UCIVS_iso_invariant (G₁ G₂ : Graph) (k : ℕ)
    (h : Nonempty (G₁.induced ≃g G₂.induced)) :
    (G₁, k) ∈ UCIVS ↔ (G₂, k) ∈ UCIVS := by
  obtain ⟨iso⟩ := h
  exact ⟨hasInclusiveSplitSeq_of_iso iso, hasInclusiveSplitSeq_of_iso iso.symm⟩

theorem UCEVS_iso_invariant (G₁ G₂ : Graph) (k : ℕ)
    (h : Nonempty (G₁.induced ≃g G₂.induced)) :
    (G₁, k) ∈ UCEVS ↔ (G₂, k) ∈ UCEVS := by
  obtain ⟨iso⟩ := h
  exact ⟨hasExclusiveSplitSeq_of_iso iso, hasExclusiveSplitSeq_of_iso iso.symm⟩

/-! ### Section 2: Concrete List-Graph Helpers & `forcedReps` Bijection -/

/-- Boolean test whether `G` has an isolated vertex (degree `0`). -/
@[expose] def hasIsolatedBool (G : Graph) : Bool :=
  G.vertices.any fun v => decide (degreeNat G v = 0)

/-- Boolean test whether `G` is edgeless (every vertex has degree `0`). -/
@[expose] def isEdgelessBool (G : Graph) : Bool :=
  G.vertices.all fun v => decide (degreeNat G v = 0)

/-- Minimum vertex degree of `G` (or `0` when `G` is empty). -/
@[expose] def minDegNat (G : Graph) : ℕ :=
  ((List.range G.vertices.length).find? fun d =>
    G.vertices.any fun v => decide (degreeNat G v = d)).getD 0

/-- Closed neighborhood `N_G[v]` listed in vertex-list order. -/
@[expose] def closedNbhdList (G : Graph) (v : ℕ) : List ℕ :=
  G.vertices.filter fun u => decide (u = v) || G.adjBool v u

/-- Boolean test whether the closed neighborhood `N_G[v]` induces a clique in `G`. -/
@[expose] def isClosedNbhdCliqueBool (G : Graph) (v : ℕ) : Bool :=
  isCliqueList G (closedNbhdList G v)

/-- Canonical minimum-label representative of a degree-`d` closed neighborhood. -/
@[expose] def isForcedRep (G : Graph) (d v : ℕ) : Bool :=
  decide (degreeNat G v = d) &&
  (closedNbhdList G v).all fun w => decide (degreeNat G w ≠ d) || decide (v ≤ w)

/-- List of canonical representatives of distinct forced degree-`d` closed-neighborhood cliques. -/
@[expose] def forcedReps (G : Graph) (d : ℕ) : List ℕ :=
  G.vertices.filter (isForcedRep G d)

/-- Number of forced degree-`d` cliques containing vertex `u`. -/
@[expose] def forcedFreq (G : Graph) (d u : ℕ) : ℕ :=
  ((forcedReps G d).filter fun r => decide (u = r) || G.adjBool r u).length

/-- Total vertex-splitting cost induced by the forced degree-`d` cliques alone. -/
@[expose] def forcedCost (G : Graph) (d : ℕ) : ℕ :=
  (G.vertices.map fun u => forcedFreq G d u - 1).sum

/-- Boolean test whether all distinct forced degree-`d` cliques are pairwise edge-disjoint. -/
@[expose] def forcedEdgeDisjBool (G : Graph) (d : ℕ) : Bool :=
  (forcedReps G d).all fun r₁ =>
    (forcedReps G d).all fun r₂ =>
      decide (r₁ = r₂) ||
      decide (((closedNbhdList G r₁).filter fun u => (closedNbhdList G r₂).contains u).length ≤ 1)

/-- Boolean test whether every edge of `G` is covered by at least one forced degree-`d` clique. -/
@[expose] def forcedCoversAllEdgesBool (G : Graph) (d : ℕ) : Bool :=
  G.vertices.all fun u =>
    G.vertices.all fun v =>
      !G.adjBool u v ||
      (forcedReps G d).any fun r =>
        (decide (u = r) || G.adjBool r u) && (decide (v = r) || G.adjBool r v)

/-- Adjacency predicate for the residual graph after removing all edges in forced cliques. -/
@[expose] def remAdjBool (G : Graph) (d u w : ℕ) : Bool :=
  G.adjBool u w &&
  !(forcedReps G d).any fun r =>
    (decide (u = r) || G.adjBool r u) && (decide (w = r) || G.adjBool r w)

/-- High-degree vertices incident to at least one edge not covered by any forced clique. -/
@[expose] def activeHighVerts (G : Graph) (d : ℕ) : List ℕ :=
  G.vertices.filter fun u => G.vertices.any fun w => remAdjBool G d u w

/-- Base exclusive-splitting cost paid by the forced cliques before splitting residual edges. -/
@[expose] def ucevsForcedBaseCost (G : Graph) (d : ℕ) : ℕ :=
  let Uact := activeHighVerts G d
  let part1 := (G.vertices.filter fun u => !Uact.contains u && decide (d < degreeNat G u)).map
    fun u => forcedFreq G d u - 1
  let part2 := Uact.map fun u => forcedFreq G d u
  part1.sum + part2.sum

/-- Residual graph on `activeHighVerts G d` consisting of edges outside all forced cliques. -/
@[expose] def ucevsRemGraph (G : Graph) (d : ℕ) : Graph :=
  let Uact := activeHighVerts G d
  let es := Uact.flatMap fun u =>
    (Uact.filter fun w => decide (u < w) && remAdjBool G d u w).map fun w => (u, w)
  ⟨Uact, es⟩

/-- Core vertices for UCIVS: vertices of degree `> d` together with their closed neighborhoods. -/
@[expose] def ucivsCoreVerts (G : Graph) (d : ℕ) : List ℕ :=
  G.vertices.filter fun v =>
    decide (d < degreeNat G v) ||
    (closedNbhdList G v).any fun u => decide (d < degreeNat G u)

/-- Disjoint union `H ⊔ t K_s` with `normalizeGraph H` vertices `0 .. n - 1` and `t` cliques
of size `s` on `n .. n + t * s - 1`. -/
@[expose] def disjointUnionCliquesGraph (H : Graph) (t s : ℕ) : Graph :=
  let H₀ := normalizeGraph H
  let n := H₀.vertices.length
  let vs := List.range (n + t * s)
  let gEdges := (List.range t).flatMap fun i =>
    (List.range s).flatMap fun a =>
      ((List.range s).filter fun b => decide (a < b)).map fun b =>
        (n + i * s + a, n + i * s + b)
  ⟨vs, H₀.edges ++ gEdges⟩

/-! ### Section 3: Exact Correspondence Between List Helpers and `SimpleGraph` -/

theorem hasIsolatedBool_eq_true_iff (G : Graph) :
    hasIsolatedBool G = true ↔ ∃ v : {x // x ∈ G.vertices}, ∀ w, ¬ G.induced.Adj v w := by
  unfold hasIsolatedBool
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, hdeg⟩
    refine ⟨⟨v, hv⟩, fun w hadj => ?_⟩
    have hd : G.induced.degree ⟨v, hv⟩ = 0 := by rw [← degreeNat_eq_degree G ⟨v, hv⟩]; exact hdeg
    have hpos : 0 < G.induced.degree ⟨v, hv⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G.induced _ _).mpr hadj⟩
    omega
  · rintro ⟨⟨v, hv⟩, hiso⟩
    refine ⟨v, hv, ?_⟩
    rw [degreeNat_eq_degree G ⟨v, hv⟩, ← SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hiso w ((SimpleGraph.mem_neighborFinset G.induced _ _).mp hw)

theorem isEdgelessBool_eq_true_iff (G : Graph) :
    isEdgelessBool G = true ↔ ∀ x y : {v // v ∈ G.vertices}, ¬ G.induced.Adj x y := by
  unfold isEdgelessBool
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall x y hxy
    have hd : G.induced.degree x = 0 := by rw [← degreeNat_eq_degree G x]; exact hall x.1 x.2
    have hpos : 0 < G.induced.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G.induced _ _).mpr hxy⟩
    omega
  · intro hno v hv
    rw [degreeNat_eq_degree G ⟨v, hv⟩, ← SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hno ⟨v, hv⟩ w ((SimpleGraph.mem_neighborFinset G.induced _ _).mp hw)

theorem minDegNat_spec (G : Graph) (hnd : G.vertices.Nodup) (hne : G.vertices ≠ []) :
    (∀ v : {x // x ∈ G.vertices}, minDegNat G ≤ G.induced.degree v) ∧
    (∃ v : {x // x ∈ G.vertices}, G.induced.degree v = minDegNat G) := by
  have hlt_len : ∀ v : {x // x ∈ G.vertices}, G.induced.degree v < G.vertices.length := by
    intro v
    have hcard : Fintype.card {x // x ∈ G.vertices} = G.vertices.length := by
      rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin, Graph.length_distinctVertices,
        List.toFinset_card_of_nodup hnd]
    have hsub : G.induced.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G.induced _ _).mp hw).ne',
        Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard] at hle
    have hpos : 0 < G.vertices.length := List.length_pos_iff.mpr hne
    omega
  obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil G.vertices hne
  have hex : ∃ d ∈ List.range G.vertices.length,
      (G.vertices.any fun v => decide (degreeNat G v = d)) = true := by
    refine ⟨G.induced.degree ⟨v₀, hv₀⟩, List.mem_range.mpr (hlt_len ⟨v₀, hv₀⟩), ?_⟩
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨v₀, hv₀, degreeNat_eq_degree G ⟨v₀, hv₀⟩⟩
  have hfind : ∃ d, (List.range G.vertices.length).find?
      (fun d => G.vertices.any fun v => decide (degreeNat G v = d)) = some d := by
    cases h : (List.range G.vertices.length).find?
        (fun d => G.vertices.any fun v => decide (degreeNat G v = d)) with
    | some d => exact ⟨d, rfl⟩
    | none =>
      obtain ⟨d, hd, htrue⟩ := hex
      exact absurd htrue (by simpa using List.find?_eq_none.mp h d hd)
  obtain ⟨d, hd⟩ := hfind
  have hmin_eq : minDegNat G = d := by unfold minDegNat; rw [hd]; rfl
  rw [hmin_eq]
  have hd_true := List.find?_some hd
  simp only [List.any_eq_true, decide_eq_true_eq] at hd_true
  obtain ⟨v₁, hv₁, hdv₁⟩ := hd_true
  refine ⟨fun v => ?_, ⟨v₁, hv₁⟩, by rw [← degreeNat_eq_degree G ⟨v₁, hv₁⟩]; exact hdv₁⟩
  by_contra hlt
  push Not at hlt
  have hlt_range : G.induced.degree v < G.vertices.length := hlt_len v
  have hidx_eq : (List.range G.vertices.length)[G.induced.degree v]'
      (by simp [hlt_range]) = G.induced.degree v := List.getElem_range _
  have hlt_d : G.induced.degree v < d := hlt
  have hmem_d := List.mem_of_find?_eq_some hd
  have hd_lt : d < G.vertices.length := List.mem_range.mp hmem_d
  have hbefore := List.find?_eq_some_iff_getElem.mp hd
  obtain ⟨_, i, hi, hget, hmin_i⟩ := hbefore
  rw [List.getElem_range] at hget
  subst hget
  have hfalse := hmin_i (G.induced.degree v) hlt_d
  rw [List.getElem_range] at hfalse
  have htrue : (G.vertices.any fun u => decide (degreeNat G u = G.induced.degree v)) = true := by
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨v.1, v.2, degreeNat_eq_degree G v⟩
  rw [htrue] at hfalse
  cases hfalse

theorem mem_closedNbhdList_iff (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) (u : ℕ) :
    u ∈ closedNbhdList G v ↔ ∃ hu : u ∈ G.vertices, ⟨u, hu⟩ ∈ closedNbhd G.induced ⟨v, hv⟩ := by
  unfold closedNbhdList; simp_rw [closedNbhd_def]
  simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
  constructor
  · rintro ⟨hu, rfl | hadj⟩
    · exact ⟨hu, Or.inl rfl⟩
    · exact ⟨hu, Or.inr ((Graph.adjBool_eq_true_iff G v u).mp hadj)⟩
  · rintro ⟨hu, rfl | hadj⟩
    · exact ⟨hu, Or.inl rfl⟩
    · exact ⟨hu, Or.inr ((Graph.adjBool_eq_true_iff G v u).mpr hadj)⟩

theorem isClosedNbhdCliqueBool_iff (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    isClosedNbhdCliqueBool G v = true ↔
      G.induced.IsNClique (G.induced.degree ⟨v, hv⟩ + 1) (closedNbhd G.induced ⟨v, hv⟩) := by
  unfold isClosedNbhdCliqueBool
  rw [isCliqueList_eq_true_iff]
  constructor
  · intro hcl
    refine ⟨?_, card_closedNbhd G.induced ⟨v, hv⟩⟩
    intro a ha b hb hab
    have haL : a.1 ∈ closedNbhdList G v := (mem_closedNbhdList_iff G hv a.1).mpr ⟨a.2, ha⟩
    have hbL : b.1 ∈ closedNbhdList G v := (mem_closedNbhdList_iff G hv b.1).mpr ⟨b.2, hb⟩
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    exact hcl a.1 haL b.1 hbL hne
  · intro hcl a ha b hb hab
    obtain ⟨haV, haN⟩ := (mem_closedNbhdList_iff G hv a).mp ha
    obtain ⟨hbV, hbN⟩ := (mem_closedNbhdList_iff G hv b).mp hb
    have hne : (⟨a, haV⟩ : {x // x ∈ G.vertices}) ≠ ⟨b, hbV⟩ :=
      fun h => hab (congrArg Subtype.val h)
    exact hcl.1 haN hbN hne

/-- Under the degree-`d` closed-neighborhood clique condition, `forcedReps G d` is in exact
bijection with `forcedCliques G.induced d` via `r ↦ closedNbhd G.induced ⟨r, _⟩`. -/
theorem forcedReps_bij (G : Graph) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) :
    (∀ r ∈ forcedReps G d, ∃ hr : r ∈ G.vertices, G.induced.degree ⟨r, hr⟩ = d) ∧
    (∀ r₁ ∈ forcedReps G d, ∀ r₂ ∈ forcedReps G d,
      ∀ (hr₁ : r₁ ∈ G.vertices) (hr₂ : r₂ ∈ G.vertices),
      closedNbhd G.induced ⟨r₁, hr₁⟩ = closedNbhd G.induced ⟨r₂, hr₂⟩ → r₁ = r₂) ∧
    (∀ Q ∈ forcedCliques G.induced d,
      ∃ r, ∃ hr : r ∈ G.vertices, r ∈ forcedReps G d ∧ Q = closedNbhd G.induced ⟨r, hr⟩) := by
  have hrep_spec : ∀ r, r ∈ forcedReps G d ↔
      ∃ hr : r ∈ G.vertices, G.induced.degree ⟨r, hr⟩ = d ∧
        ∀ w : {x // x ∈ G.vertices}, w ∈ closedNbhd G.induced ⟨r, hr⟩ →
          G.induced.degree w = d → r ≤ w.1 := by
    intro r
    unfold forcedReps isForcedRep
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, ne_eq]
    constructor
    · rintro ⟨hr, hdeg, hall⟩
      refine ⟨hr, by rw [← degreeNat_eq_degree G ⟨r, hr⟩]; exact hdeg, fun w hw hdw => ?_⟩
      have hwL : w.1 ∈ closedNbhdList G r := (mem_closedNbhdList_iff G hr w.1).mpr ⟨w.2, hw⟩
      rcases hall w.1 hwL with hne | hle
      · rw [degreeNat_eq_degree G w] at hne; exact absurd hdw hne
      · exact hle
    · rintro ⟨hr, hdeg, hall⟩
      refine ⟨hr, by rw [degreeNat_eq_degree G ⟨r, hr⟩]; exact hdeg, fun w hw => ?_⟩
      obtain ⟨hwV, hwN⟩ := (mem_closedNbhdList_iff G hr w).mp hw
      by_cases hdw : G.induced.degree ⟨w, hwV⟩ = d
      · exact Or.inr (hall ⟨w, hwV⟩ hwN hdw)
      · exact Or.inl (by rw [degreeNat_eq_degree G ⟨w, hwV⟩]; exact hdw)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hrV, hdeg, _⟩ := (hrep_spec r).mp hr
    exact ⟨hrV, hdeg⟩
  · intro r₁ hr₁ r₂ hr₂ hr₁V hr₂V heq
    obtain ⟨_, hd₁, hle₁⟩ := (hrep_spec r₁).mp hr₁
    obtain ⟨_, hd₂, hle₂⟩ := (hrep_spec r₂).mp hr₂
    have h12 : r₁ ≤ r₂ := hle₁ ⟨r₂, hr₂V⟩ (heq ▸ Finset.mem_insert_self _ _) hd₂
    have h21 : r₂ ≤ r₁ := hle₂ ⟨r₁, hr₁V⟩ (heq.symm ▸ Finset.mem_insert_self _ _) hd₁
    omega
  · intro Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    have hdv : G.induced.degree v = d := (Finset.mem_filter.mp hv).2
    let S := (closedNbhd G.induced v).filter fun w => G.induced.degree w = d
    have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hdv⟩⟩
    obtain ⟨r, hrS, hrmin⟩ := Finset.exists_min_image S (fun w => w.1) hSne
    have hrNb : r ∈ closedNbhd G.induced v := (Finset.mem_filter.mp hrS).1
    have hrd : G.induced.degree r = d := (Finset.mem_filter.mp hrS).2
    have heq : closedNbhd G.induced v = closedNbhd G.induced r :=
      clique_eq_closedNbhd_of_degree (hLcl v hdv) hrNb hrd
    refine ⟨r.1, r.2, (hrep_spec r.1).mpr ⟨r.2, hrd, fun w hw hdw => ?_⟩, heq⟩
    exact hrmin w (Finset.mem_filter.mpr ⟨heq ▸ hw, hdw⟩)

theorem forcedFreq_eq_cliqueFreq (G : Graph) (hnd : G.vertices.Nodup) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v))
    (u : {x // x ∈ G.vertices}) :
    forcedFreq G d u.1 = cliqueFreq (forcedCliques G.induced d) u := by
  obtain ⟨hdeg, hinj, hsurj⟩ := forcedReps_bij G hLcl
  unfold forcedFreq; simp_rw [cliqueFreq_def]
  have hndF : ((forcedReps G d).filter fun r => decide (u.1 = r) || G.adjBool r u.1).Nodup :=
    (hnd.filter _).filter _
  rw [← List.toFinset_card_of_nodup hndF]
  refine Finset.card_bij
    (fun r hr =>
      let hrL := (List.mem_filter.mp (List.mem_toFinset.mp hr)).1
      closedNbhd G.induced ⟨r, (hdeg r hrL).1⟩) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrL, huAdj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    obtain ⟨hrV, hrd⟩ := hdeg r hrL
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨r, hrV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrd⟩, rfl⟩, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at huAdj
    rcases huAdj with rfl | hadj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        ((SimpleGraph.mem_neighborFinset G.induced _ _).mpr
          ((Graph.adjBool_eq_true_iff G r u.1).mp hadj))
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hr₁)).1
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hr₂)).1
    exact hinj r₁ h1 r₂ h2 (hdeg r₁ h1).1 (hdeg r₂ h2).1 heq
  · intro Q hQ
    obtain ⟨hQCL, huQ⟩ := Finset.mem_filter.mp hQ
    obtain ⟨r, hrV, hrRep, rfl⟩ := hsurj Q hQCL
    have huL : (decide (u.1 = r) || G.adjBool r u.1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases Finset.mem_insert.mp huQ with hEq | hNb
      · exact Or.inl (congrArg Subtype.val hEq)
      · exact Or.inr ((Graph.adjBool_eq_true_iff G r u.1).mpr
          ((SimpleGraph.mem_neighborFinset G.induced _ _).mp hNb))
    exact ⟨r, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hrRep, huL⟩), rfl⟩

theorem list_sum_map_eq_finset_sum {G : Graph} (hnd : G.vertices.Nodup)
    (P : ℕ → Bool) (f : ℕ → ℕ) :
    ((G.vertices.filter P).map f).sum =
      ∑ v ∈ Finset.univ.filter (fun v : {x // x ∈ G.vertices} => P v.1 = true), f v.1 := by
  have hndF : (G.vertices.filter P).Nodup := hnd.filter _
  rw [← List.sum_toFinset _ hndF]
  refine Finset.sum_bij (fun x hx => ⟨x, (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (List.mem_filter.mp (List.mem_toFinset.mp hx)).2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_ (fun _ _ => rfl)
  intro ⟨x, hxV⟩ hxF
  exact ⟨x, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxV, (Finset.mem_filter.mp hxF).2⟩), rfl⟩

theorem forcedCost_eq_cliqueFamilyCost (G : Graph) (hnd : G.vertices.Nodup) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) :
    forcedCost G d = cliqueFamilyCost (forcedCliques G.induced d) := by
  unfold forcedCost; simp_rw [cliqueFamilyCost_def]
  have h1 := list_sum_map_eq_finset_sum hnd (fun _ => true) (fun u => forcedFreq G d u - 1)
  simp only [List.filter_true, Finset.filter_true] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => by rw [forcedFreq_eq_cliqueFreq G hnd hLcl u]

theorem forcedEdgeDisjBool_iff (G : Graph) (hnd : G.vertices.Nodup) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) :
    forcedEdgeDisjBool G d = true ↔
      ∀ Q₁ ∈ forcedCliques G.induced d, ∀ Q₂ ∈ forcedCliques G.induced d,
        Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1 := by
  obtain ⟨hdeg, hinj, hsurj⟩ := forcedReps_bij G hLcl
  have hcard_inter : ∀ r₁ r₂, ∀ (hr₁ : r₁ ∈ G.vertices) (hr₂ : r₂ ∈ G.vertices),
      ((closedNbhdList G r₁).filter fun u => (closedNbhdList G r₂).contains u).length =
      (closedNbhd G.induced ⟨r₁, hr₁⟩ ∩ closedNbhd G.induced ⟨r₂, hr₂⟩).card := by
    intro r₁ r₂ hr₁ hr₂
    have hnd1 : ((closedNbhdList G r₁).filter fun u => (closedNbhdList G r₂).contains u).Nodup :=
      (hnd.filter _).filter _
    rw [← List.toFinset_card_of_nodup hnd1]
    refine Finset.card_bij
      (fun x hx => ⟨x, (mem_closedNbhdList_iff G hr₁ x).mp
        (List.mem_filter.mp (List.mem_toFinset.mp hx)).1 |>.1⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      rw [List.contains_eq_mem, decide_eq_true_eq] at hx2
      obtain ⟨hxV, hxN1⟩ := (mem_closedNbhdList_iff G hr₁ x).mp hx1
      obtain ⟨_, hxN2⟩ := (mem_closedNbhdList_iff G hr₂ x).mp hx2
      exact Finset.mem_inter.mpr ⟨hxN1, hxN2⟩
    · intro ⟨x, hxV⟩ hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      refine ⟨x, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_closedNbhdList_iff G hr₁ x).mpr ⟨hxV, hx1⟩, ?_⟩), rfl⟩
      rw [List.contains_eq_mem, decide_eq_true_eq]
      exact (mem_closedNbhdList_iff G hr₂ x).mpr ⟨hxV, hx2⟩
  unfold forcedEdgeDisjBool
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hall Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨r₁, hr₁V, hr₁, rfl⟩ := hsurj Q₁ hQ₁
    obtain ⟨r₂, hr₂V, hr₂, rfl⟩ := hsurj Q₂ hQ₂
    rcases hall r₁ hr₁ r₂ hr₂ with rfl | hle
    · exact absurd rfl hne
    · rwa [← hcard_inter r₁ r₂ hr₁V hr₂V]
  · intro hall r₁ hr₁ r₂ hr₂
    by_cases heq : r₁ = r₂
    · exact Or.inl heq
    · right
      obtain ⟨hr₁V, hd₁⟩ := hdeg r₁ hr₁
      obtain ⟨hr₂V, hd₂⟩ := hdeg r₂ hr₂
      rw [hcard_inter r₁ r₂ hr₁V hr₂V]
      refine hall _ (Finset.mem_image.mpr ⟨⟨r₁, hr₁V⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hd₁⟩, rfl⟩) _ (Finset.mem_image.mpr ⟨⟨r₂, hr₂V⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hd₂⟩, rfl⟩) ?_
      intro hQeq; exact heq (hinj r₁ hr₁ r₂ hr₂ hr₁V hr₂V hQeq)

theorem remAdjBool_iff (G : Graph) (_hnd : G.vertices.Nodup) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v))
    {u w : ℕ} (hu : u ∈ G.vertices) (hw : w ∈ G.vertices) :
    remAdjBool G d u w = true ↔
      G.induced.Adj ⟨u, hu⟩ ⟨w, hw⟩ ∧
        ∀ Q ∈ forcedCliques G.induced d, ¬ (⟨u, hu⟩ ∈ Q ∧ ⟨w, hw⟩ ∈ Q) := by
  obtain ⟨hdeg, _, hsurj⟩ := forcedReps_bij G hLcl
  unfold remAdjBool
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  rw [Graph.adjBool_eq_true_iff G u w]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨hadj, fun Q hQ ⟨huQ, hwQ⟩ => ?_⟩
    obtain ⟨r, hrV, hrRep, rfl⟩ := hsurj Q hQ
    have h1 : u = r ∨ G.adjBool r u = true := by
      rcases Finset.mem_insert.mp huQ with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ((Graph.adjBool_eq_true_iff G r u).mpr
          ((SimpleGraph.mem_neighborFinset G.induced _ _).mp h))
    have h2 : w = r ∨ G.adjBool r w = true := by
      rcases Finset.mem_insert.mp hwQ with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ((Graph.adjBool_eq_true_iff G r w).mpr
          ((SimpleGraph.mem_neighborFinset G.induced _ _).mp h))
    have htrue : ((forcedReps G d).any fun r =>
        (decide (u = r) || G.adjBool r u) && (decide (w = r) || G.adjBool r w)) = true := by
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨r, hrRep, h1, h2⟩
    rw [htrue] at hnot; cases hnot
  · rintro ⟨hadj, hnot⟩
    refine ⟨hadj, ?_⟩
    cases h : (forcedReps G d).any fun r =>
        (decide (u = r) || G.adjBool r u) && (decide (w = r) || G.adjBool r w) with
    | false => rfl
    | true =>
      exfalso
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨r, hrRep, h1, h2⟩ := h
      obtain ⟨hrV, hrd⟩ := hdeg r hrRep
      have hQ : closedNbhd G.induced ⟨r, hrV⟩ ∈ forcedCliques G.induced d :=
        Finset.mem_image.mpr ⟨⟨r, hrV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrd⟩, rfl⟩
      have huQ : ⟨u, hu⟩ ∈ closedNbhd G.induced ⟨r, hrV⟩ := by
        rcases h1 with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G.induced _ _).mpr
            ((Graph.adjBool_eq_true_iff G r u).mp ha))
      have hwQ : ⟨w, hw⟩ ∈ closedNbhd G.induced ⟨r, hrV⟩ := by
        rcases h2 with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G.induced _ _).mpr
            ((Graph.adjBool_eq_true_iff G r w).mp ha))
      exact hnot _ hQ ⟨huQ, hwQ⟩

theorem forcedCoversAllEdgesBool_iff (G : Graph) (hnd : G.vertices.Nodup) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) :
    forcedCoversAllEdgesBool G d = true ↔
      ∀ u v : {x // x ∈ G.vertices}, G.induced.Adj u v →
        ∃ Q ∈ forcedCliques G.induced d, u ∈ Q ∧ v ∈ Q := by
  unfold forcedCoversAllEdgesBool
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hall u v huv
    have hr := remAdjBool_iff G hnd hLcl u.2 v.2
    rcases hall u.1 u.2 v.1 v.2 with hno | hany
    · have htr := (Graph.adjBool_eq_true_iff G u.1 v.1).mpr huv
      rw [htr] at hno; cases hno
    · by_contra hnone
      push Not at hnone
      have hrem : remAdjBool G d u.1 v.1 = true :=
        hr.mpr ⟨huv, fun Q hQ ⟨h1, h2⟩ => hnone Q hQ h1 h2⟩
      unfold remAdjBool at hrem
      simp [hany] at hrem
  · intro hall u hu v hv
    by_cases hadj : G.adjBool u v = true
    · right
      have huv := (Graph.adjBool_eq_true_iff G u v).mp hadj
      obtain ⟨Q, hQ, huQ, hvQ⟩ := hall ⟨u, hu⟩ ⟨v, hv⟩ huv
      have hfalse : remAdjBool G d u v ≠ true := fun h =>
        ((remAdjBool_iff G hnd hLcl hu hv).mp h).2 Q hQ ⟨huQ, hvQ⟩
      unfold remAdjBool at hfalse
      simp only [hadj, Bool.true_and] at hfalse
      cases ha : (forcedReps G d).any fun r =>
          (decide (u = r) || G.adjBool r u) && (decide (v = r) || G.adjBool r v) with
      | true => rfl
      | false => rw [ha] at hfalse; exact absurd rfl hfalse
    · left; cases h : G.adjBool u v with
      | false => rfl
      | true => exact absurd h hadj

/-! ### Section 4: Isomorphism for `disjointUnionCliquesGraph` -/

/-- `disjointUnionCliquesGraph H t s` has vertex list `List.range (n + t * s)` and induced graph
isomorphic to `H.induced ⊔ t K_s`. -/
theorem disjointUnionCliquesGraph_iso (H : Graph) (t s : ℕ) :
    let K : SimpleGraph (Fin t × Fin s) :=
      { Adj := fun a b => a.1 = b.1 ∧ a.2 ≠ b.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩ }
    let Gsum : SimpleGraph ({v // v ∈ H.vertices} ⊕ (Fin t × Fin s)) :=
      { Adj := fun a b =>
          match a, b with
          | Sum.inl x, Sum.inl y => H.induced.Adj x y
          | Sum.inr x, Sum.inr y => K.Adj x y
          | _, _ => False
        symm := ⟨fun a b h => by
          rcases a with x | x <;> rcases b with y | y
          · exact h.symm
          · exact False.elim h
          · exact False.elim h
          · exact h.symm⟩
        loopless := ⟨fun a => by rcases a with x | x <;> simp⟩ }
    Nonempty ((disjointUnionCliquesGraph H t s).induced ≃g Gsum) := by
  intro K Gsum
  let H₀ := normalizeGraph H
  let n := H₀.vertices.length
  let G' := disjointUnionCliquesGraph H t s
  have hH₀_V : H₀.vertices = List.range n := by
    dsimp only [H₀, n]; rw [normalizeGraph_vertices, List.length_range]
  have hG'_V : G'.vertices = List.range (n + t * s) := rfl
  have hmem_G' : ∀ x, x ∈ G'.vertices ↔ x < n + t * s := fun x => by
    rw [hG'_V, List.mem_range]
  have hmem_H₀ : ∀ x, x ∈ H₀.vertices ↔ x < n := fun x => by
    rw [hH₀_V, List.mem_range]
  -- First show `G'.induced ≃g H₀.induced ⊔ K`, then compose with `normalizeGraphIso H`
  let Gsum₀ : SimpleGraph ({v // v ∈ H₀.vertices} ⊕ (Fin t × Fin s)) :=
    { Adj := fun a b =>
        match a, b with
        | Sum.inl x, Sum.inl y => H₀.induced.Adj x y
        | Sum.inr x, Sum.inr y => K.Adj x y
        | _, _ => False
      symm := ⟨fun a b h => by
        rcases a with x | x <;> rcases b with y | y
        · exact h.symm
        · exact False.elim h
        · exact False.elim h
        · exact h.symm⟩
      loopless := ⟨fun a => by rcases a with x | x <;> simp⟩ }
  have hs_pos_of_lt : ∀ x, n ≤ x → x < n + t * s → 0 < s := by
    intro x hge hlt
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0; simp at hlt; omega
  let toFun : {v // v ∈ G'.vertices} → {v // v ∈ H₀.vertices} ⊕ (Fin t × Fin s) := fun ⟨x, hx⟩ =>
    if h : x < n then Sum.inl ⟨x, (hmem_H₀ x).mpr h⟩
    else
      have hlt : x < n + t * s := (hmem_G' x).mp hx
      have hs0 : 0 < s := hs_pos_of_lt x (by omega) hlt
      have hq : (x - n) / s < t := (Nat.div_lt_iff_lt_mul hs0).mpr (by omega)
      Sum.inr (⟨(x - n) / s, hq⟩, ⟨(x - n) % s, Nat.mod_lt _ hs0⟩)
  let invFun : {v // v ∈ H₀.vertices} ⊕ (Fin t × Fin s) → {v // v ∈ G'.vertices}
    | Sum.inl ⟨x, hx⟩ => ⟨x, (hmem_G' x).mpr (by have := (hmem_H₀ x).mp hx; omega)⟩
    | Sum.inr ⟨i, a⟩ =>
      ⟨n + i.1 * s + a.1, (hmem_G' _).mpr (by
        have hi : i.1 + 1 ≤ t := i.2
        have hmul : (i.1 + 1) * s ≤ t * s := Nat.mul_le_mul_right s hi
        have ha : a.1 < s := a.2
        nlinarith)⟩
  let e₀ : {v // v ∈ G'.vertices} ≃ {v // v ∈ H₀.vertices} ⊕ (Fin t × Fin s) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only [toFun]
        split_ifs with h
        · rfl
        · dsimp only [invFun]
          apply Subtype.ext
          dsimp only
          have hlt : x < n + t * s := (hmem_G' x).mp hx
          have hdiv := Nat.div_add_mod (x - n) s
          rw [mul_comm] at hdiv
          omega
      right_inv := fun z => by
        rcases z with ⟨x, hx⟩ | ⟨i, a⟩
        · have hx' : x < n := (hmem_H₀ x).mp hx
          dsimp only [invFun, toFun]
          simp [hx']
        · dsimp only [invFun, toFun]
          have hnot : ¬ (n + i.1 * s + a.1 < n) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          have hsub : n + i.1 * s + a.1 - n = a.1 + s * i.1 := by ring_nf; omega
          have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) a.2
          ext
          · dsimp only; rw [hsub, Nat.add_mul_div_left _ _ hs0, Nat.div_eq_of_lt a.2, Nat.zero_add]
          · dsimp only; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2] }
  -- Characterize edges of `G'`
  have hH₀_edges_lt : ∀ p ∈ H₀.edges, p.1 < n ∧ p.2 < n := by
    intro ⟨a, b⟩ hab
    dsimp only [H₀, normalizeGraph_def] at hab
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hab
    obtain ⟨i, hi, j, ⟨hj, _⟩, heq⟩ := hab
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨by simpa [n, H₀, normalizeGraph_def] using hi,
      by simpa [n, H₀, normalizeGraph_def] using hj⟩
  have hG'_adj : ∀ a b : {v // v ∈ G'.vertices}, G'.induced.Adj a b ↔ Gsum₀.Adj (e₀ a) (e₀ b) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    change (x ≠ y ∧ ((x, y) ∈ G'.edges ∨ (y, x) ∈ G'.edges)) ↔ _
    have hmem_gE : ∀ u v, (u, v) ∈ (List.range t).flatMap (fun i =>
        (List.range s).flatMap fun a =>
          ((List.range s).filter fun b => decide (a < b)).map fun b =>
            (n + i * s + a, n + i * s + b)) ↔
        ∃ i < t, ∃ a < s, ∃ b < s, a < b ∧ u = n + i * s + a ∧ v = n + i * s + b := by
      intro u v
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨i, hi, a, ha, b, ⟨hb, hab⟩, h1, h2⟩
        exact ⟨i, hi, a, ha, b, hb, hab, h1.symm, h2.symm⟩
      · rintro ⟨i, hi, a, ha, b, hb, hab, rfl, rfl⟩
        exact ⟨i, hi, a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    change (x ≠ y ∧ ((x, y) ∈ H₀.edges ++ ((List.range t).flatMap fun i =>
        (List.range s).flatMap fun a =>
          ((List.range s).filter fun b => decide (a < b)).map fun b =>
            (n + i * s + a, n + i * s + b)) ∨
      (y, x) ∈ H₀.edges ++ ((List.range t).flatMap fun i =>
        (List.range s).flatMap fun a =>
          ((List.range s).filter fun b => decide (a < b)).map fun b =>
            (n + i * s + a, n + i * s + b)))) ↔ _
    simp only [List.mem_append, hmem_gE]
    dsimp only [e₀, Equiv.coe_fn_mk, toFun]
    by_cases hxn : x < n <;> by_cases hyn : y < n
    · simp only [hxn, hyn, ↓reduceDIte, Gsum₀]
      change (x ≠ y ∧ _) ↔ (x ≠ y ∧ ((x, y) ∈ H₀.edges ∨ (y, x) ∈ H₀.edges))
      constructor
      · rintro ⟨hne, (h | ⟨i, _, a, _, b, _, _, hxE, _⟩) | (h | ⟨i, _, a, _, b, _, _, hyE, _⟩)⟩
        · exact ⟨hne, Or.inl h⟩
        · omega
        · exact ⟨hne, Or.inr h⟩
        · omega
      · rintro ⟨hne, h | h⟩
        · exact ⟨hne, Or.inl (Or.inl h)⟩
        · exact ⟨hne, Or.inr (Or.inl h)⟩
    · simp only [hxn, hyn, ↓reduceDIte, Gsum₀, iff_false]
      rintro ⟨_, (h | ⟨i, _, a, _, b, _, _, hxE, _⟩) | (h | ⟨i, _, a, _, b, _, _, _, hxE⟩)⟩
      · have := (hH₀_edges_lt _ h).2; omega
      · omega
      · have := (hH₀_edges_lt _ h).1; omega
      · omega
    · simp only [hxn, hyn, ↓reduceDIte, Gsum₀, iff_false]
      rintro ⟨_, (h | ⟨i, _, a, _, b, _, _, _, hyE⟩) | (h | ⟨i, _, a, _, b, _, _, hyE, _⟩)⟩
      · have := (hH₀_edges_lt _ h).1; omega
      · omega
      · have := (hH₀_edges_lt _ h).2; omega
      · omega
    · simp only [hxn, hyn, ↓reduceDIte, Gsum₀, K, Fin.ext_iff]
      have hxlt : x < n + t * s := (hmem_G' x).mp hx
      have hylt : y < n + t * s := (hmem_G' y).mp hy
      have hs0 : 0 < s := hs_pos_of_lt x (by omega) hxlt
      constructor
      · rintro ⟨hne, (h | ⟨i, _, a, ha, b, hb, hab, hxE, hyE⟩) |
            (h | ⟨i, _, a, ha, b, hb, hab, hyE, hxE⟩)⟩
        · have := (hH₀_edges_lt _ h).1; omega
        · have hxs : x - n = a + s * i := by rw [mul_comm s i]; omega
          have hys : y - n = b + s * i := by rw [mul_comm s i]; omega
          refine ⟨?_, ?_⟩
          · rw [hxs, hys, Nat.add_mul_div_left _ _ hs0, Nat.add_mul_div_left _ _ hs0,
              Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
          · intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            rw [hxs, hys, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
            omega
        · have := (hH₀_edges_lt _ h).1; omega
        · have hxs : x - n = b + s * i := by rw [mul_comm s i]; omega
          have hys : y - n = a + s * i := by rw [mul_comm s i]; omega
          refine ⟨?_, ?_⟩
          · rw [hxs, hys, Nat.add_mul_div_left _ _ hs0, Nat.add_mul_div_left _ _ hs0,
              Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
          · intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            rw [hxs, hys, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
            omega
      · rintro ⟨hdiv, hmod⟩
        have hxEq : x = n + ((x - n) / s) * s + (x - n) % s := by
          have := Nat.div_add_mod (x - n) s; rw [mul_comm] at this; omega
        have hyEq : y = n + ((y - n) / s) * s + (y - n) % s := by
          have := Nat.div_add_mod (y - n) s; rw [mul_comm] at this; omega
        have hne : x ≠ y := fun h => hmod (by subst h; rfl)
        have hi : (x - n) / s < t := (Nat.div_lt_iff_lt_mul hs0).mpr (by omega)
        have ha : (x - n) % s < s := Nat.mod_lt _ hs0
        have hb : (y - n) % s < s := Nat.mod_lt _ hs0
        refine ⟨hne, ?_⟩
        rcases lt_or_gt_of_ne hmod with hlt | hgt
        · exact Or.inl (Or.inr ⟨(x - n) / s, hi, (x - n) % s, ha, (y - n) % s, hb, hlt,
            hxEq, by rw [hdiv]; exact hyEq⟩)
        · exact Or.inr (Or.inr ⟨(x - n) / s, hi, (y - n) % s, hb, (x - n) % s, ha, hgt,
            by rw [hdiv]; exact hyEq, hxEq⟩)
  have iso₀ : G'.induced ≃g Gsum₀ :=
    { toEquiv := e₀
      map_rel_iff' := by intro a b; exact (hG'_adj a b).symm }
  have isoH : H₀.induced ≃g H.induced := normalizeGraphIso H
  have isoSum : Gsum₀ ≃g Gsum :=
    { toEquiv := Equiv.sumCongr isoH.toEquiv (Equiv.refl _)
      map_rel_iff' := by
        intro a b
        rcases a with x | x <;> rcases b with y | y
        · exact isoH.map_rel_iff
        · simp [Gsum₀, Gsum]
        · simp [Gsum₀, Gsum]
        · simp [Gsum₀, Gsum] }
  exact ⟨iso₀.trans isoSum⟩

/-! ### Section 5: Executable Kernelizers `ucevsKernelRaw` and `ucivsKernelRaw` -/

/-- **Executable linear vertex kernelizer for `UCEVS`** (Theorem `\ref{UCEVSkernel}`, `≤ 3k ≤ 4k`
vertices for `k ≥ 1`, `≤ 4k + 3` for all `k`). -/
@[expose] def ucevsKernelRaw (x : Graph × ℕ) : Graph × ℕ :=
  let G := normalizeGraph x.1
  let k := x.2
  if hasIsolatedBool G then
    if isEdgelessBool G then (graphK2, 0) else (graphP3, 0)
  else if G.vertices.length ≤ 2 * k then
    (G, k)
  else if k = 0 then
    if isUniformClusterBool G then (graphK2, 0) else (graphP3, 0)
  else
    let d := minDegNat G
    let highDeg := G.vertices.filter fun v => decide (d < degreeNat G v)
    let allLCliques := G.vertices.all fun v =>
      decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v
    if decide (k < highDeg.length) || !allLCliques then
      (graphP3, 0)
    else if k ≤ d then
      if forcedEdgeDisjBool G d && forcedCoversAllEdgesBool G d &&
          decide (forcedCost G d ≤ k) then
        (graphK2, 0)
      else (graphP3, 0)
    else
      let Uact := activeHighVerts G d
      let c₀ := ucevsForcedBaseCost G d
      let nonActOk := G.vertices.all fun u =>
        decide (degreeNat G u ≤ d) || Uact.contains u || decide (1 ≤ forcedFreq G d u)
      if !forcedEdgeDisjBool G d || !nonActOk || decide (k < c₀) then
        (graphP3, 0)
      else if Uact.isEmpty then
        (graphK2, 0)
      else
        let k_rem := k - c₀
        let t := k_rem / (d + 1) + 1
        (disjointUnionCliquesGraph (ucevsRemGraph G d) t (d + 1), k_rem)

/-- **Executable quadratic vertex kernelizer for `UCIVS`** (repaired Case 2: `≤ 2k^2 + k`
vertices for `k ≥ 1`, `≤ 2k^2 + k + 3` for all `k`). -/
@[expose] def ucivsKernelRaw (x : Graph × ℕ) : Graph × ℕ :=
  let G := normalizeGraph x.1
  let k := x.2
  if hasIsolatedBool G then
    if isEdgelessBool G then (graphK2, 0) else (graphP3, 0)
  else if G.vertices.length ≤ 2 * k then
    (G, k)
  else if k = 0 then
    if isUniformClusterBool G then (graphK2, 0) else (graphP3, 0)
  else
    let d := minDegNat G
    let highDeg := G.vertices.filter fun v => decide (d < degreeNat G v)
    let allLCliques := G.vertices.all fun v =>
      decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v
    if decide (k < highDeg.length) || !allLCliques then
      (graphP3, 0)
    else if k ≤ d then
      if forcedCoversAllEdgesBool G d && decide (forcedCost G d ≤ k) then
        (graphK2, 0)
      else (graphP3, 0)
    else
      if decide (k < forcedCost G d) then
        (graphP3, 0)
      else
        let Vcore := ucivsCoreVerts G d
        if Vcore.isEmpty then
          (graphK2, 0)
        else
          let t := k / (d + 1) + 1
          (disjointUnionCliquesGraph (inducedSubgraphList G Vcore) t (d + 1), k)

theorem activeHighVerts_def (G : Graph) (d : ℕ) :
    activeHighVerts G d =
      (G.vertices.filter fun u => G.vertices.any fun w => remAdjBool G d u w) := rfl

theorem ucevsForcedBaseCost_def (G : Graph) (d : ℕ) :
    ucevsForcedBaseCost G d =
      (let Uact := activeHighVerts G d
       let part1 := (G.vertices.filter fun u => !Uact.contains u && decide (d < degreeNat G u)).map
         fun u => forcedFreq G d u - 1
       let part2 := Uact.map fun u => forcedFreq G d u
       part1.sum + part2.sum) := rfl

theorem ucevsRemGraph_def (G : Graph) (d : ℕ) :
    ucevsRemGraph G d =
      (let Uact := activeHighVerts G d
       let es := Uact.flatMap fun u =>
         (Uact.filter fun w => decide (u < w) && remAdjBool G d u w).map fun w => (u, w)
       ⟨Uact, es⟩) := rfl

theorem disjointUnionCliquesGraph_def (H : Graph) (t s : ℕ) :
    disjointUnionCliquesGraph H t s =
      (let H₀ := normalizeGraph H
       let n := H₀.vertices.length
       let vs := List.range (n + t * s)
       let gEdges := (List.range t).flatMap fun i =>
         (List.range s).flatMap fun a =>
           ((List.range s).filter fun b => decide (a < b)).map fun b =>
             (n + i * s + a, n + i * s + b)
       ⟨vs, H₀.edges ++ gEdges⟩) := rfl

theorem ucevsKernelRaw_def (x : Graph × ℕ) :
    ucevsKernelRaw x =
      (let G := normalizeGraph x.1
       let k := x.2
       if hasIsolatedBool G then
         if isEdgelessBool G then (graphK2, 0) else (graphP3, 0)
       else if G.vertices.length ≤ 2 * k then
         (G, k)
       else if k = 0 then
         if isUniformClusterBool G then (graphK2, 0) else (graphP3, 0)
       else
         let d := minDegNat G
         let highDeg := G.vertices.filter fun v => decide (d < degreeNat G v)
         let allLCliques := G.vertices.all fun v =>
           decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v
         if decide (k < highDeg.length) || !allLCliques then
           (graphP3, 0)
         else if k ≤ d then
           if forcedEdgeDisjBool G d && forcedCoversAllEdgesBool G d &&
               decide (forcedCost G d ≤ k) then
             (graphK2, 0)
           else (graphP3, 0)
         else
           let Uact := activeHighVerts G d
           let c₀ := ucevsForcedBaseCost G d
           let nonActOk := G.vertices.all fun u =>
             decide (degreeNat G u ≤ d) || Uact.contains u || decide (1 ≤ forcedFreq G d u)
           if !forcedEdgeDisjBool G d || !nonActOk || decide (k < c₀) then
             (graphP3, 0)
           else if Uact.isEmpty then
             (graphK2, 0)
           else
             let k_rem := k - c₀
             let t := k_rem / (d + 1) + 1
             (disjointUnionCliquesGraph (ucevsRemGraph G d) t (d + 1), k_rem)) := rfl

theorem ucivsKernelRaw_def (x : Graph × ℕ) :
    ucivsKernelRaw x =
      (let G := normalizeGraph x.1
       let k := x.2
       if hasIsolatedBool G then
         if isEdgelessBool G then (graphK2, 0) else (graphP3, 0)
       else if G.vertices.length ≤ 2 * k then
         (G, k)
       else if k = 0 then
         if isUniformClusterBool G then (graphK2, 0) else (graphP3, 0)
       else
         let d := minDegNat G
         let highDeg := G.vertices.filter fun v => decide (d < degreeNat G v)
         let allLCliques := G.vertices.all fun v =>
           decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v
         if decide (k < highDeg.length) || !allLCliques then
           (graphP3, 0)
         else if k ≤ d then
           if forcedCoversAllEdgesBool G d && decide (forcedCost G d ≤ k) then
             (graphK2, 0)
           else (graphP3, 0)
         else
           if decide (k < forcedCost G d) then
             (graphP3, 0)
           else
             let Vcore := ucivsCoreVerts G d
             if Vcore.isEmpty then
               (graphK2, 0)
             else
               let t := k / (d + 1) + 1
               (disjointUnionCliquesGraph (inducedSubgraphList G Vcore) t (d + 1), k)) := rfl

/-! ### Section 6: Soundness, Parameter Non-Increase, and Vertex Bounds -/

theorem graphK2_mem_UCEVS : (graphK2, 0) ∈ UCEVS := graphK2_isUniformClusterGraph
theorem graphK2_mem_UCIVS : (graphK2, 0) ∈ UCIVS := graphK2_isUniformClusterGraph
theorem graphP3_notMem_UCEVS : (graphP3, 0) ∉ UCEVS := graphP3_not_isUniformClusterGraph
theorem graphP3_notMem_UCIVS : (graphP3, 0) ∉ UCIVS := graphP3_not_isUniformClusterGraph

theorem ucevsRemGraph_iso (G : Graph) (hnd : G.vertices.Nodup) {d : ℕ}
    (hLcl : ∀ v : {x // x ∈ G.vertices},
      G.induced.degree v = d → G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) :
    let CL := forcedCliques G.induced d
    let remAdj : {x // x ∈ G.vertices} → {x // x ∈ G.vertices} → Prop :=
      fun u w => G.induced.Adj u w ∧ ∀ Q ∈ CL, ¬ (u ∈ Q ∧ w ∈ Q)
    let Uact : Finset {x // x ∈ G.vertices} := Finset.univ.filter fun u => ∃ w, remAdj u w
    let Grem : SimpleGraph {u : {x // x ∈ G.vertices} // u ∈ Uact} :=
      { Adj := fun a b => remAdj a.1 b.1
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun Q hQ ⟨hb, ha⟩ => h2 Q hQ ⟨ha, hb⟩⟩⟩
        loopless := ⟨fun a ⟨h1, _⟩ => G.induced.loopless.irrefl a.1 h1⟩ }
    Nonempty ((ucevsRemGraph G d).induced ≃g Grem) := by
  intro CL remAdj Uact Grem
  have hmem : ∀ u, u ∈ activeHighVerts G d ↔
      ∃ hu : u ∈ G.vertices, (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∈ Uact := by
    intro u
    unfold activeHighVerts
    simp only [List.mem_filter, List.any_eq_true, Uact, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hu, w, hw, hrem⟩
      exact ⟨hu, ⟨w, hw⟩, (remAdjBool_iff G hnd hLcl hu hw).mp hrem⟩
    · rintro ⟨hu, ⟨w, hw⟩, hrem⟩
      exact ⟨hu, w, hw, (remAdjBool_iff G hnd hLcl hu hw).mpr hrem⟩
  refine ⟨{
    toFun := fun ⟨u, hu⟩ =>
      have h := (hmem u).mp hu
      ⟨⟨u, h.1⟩, h.2⟩
    invFun := fun ⟨⟨u, hu⟩, hact⟩ => ⟨u, (hmem u).mpr ⟨hu, hact⟩⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
    map_rel_iff' := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      have haV := ((hmem a).mp ha).1
      have hbV := ((hmem b).mp hb).1
      change remAdj ⟨a, haV⟩ ⟨b, hbV⟩ ↔ (a ≠ b ∧
        ((a, b) ∈ (ucevsRemGraph G d).edges ∨ (b, a) ∈ (ucevsRemGraph G d).edges))
      unfold ucevsRemGraph
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq, Prod.mk.injEq]
      dsimp only [remAdj, CL]
      rw [← remAdjBool_iff G hnd hLcl haV hbV]
      constructor
      · intro hrem
        have hne : a ≠ b := fun h => by
          subst h; exact G.induced.loopless.irrefl _ ((remAdjBool_iff G hnd hLcl haV haV).mp hrem).1
        refine ⟨hne, ?_⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨a, ha, b, ⟨hb, hlt, hrem⟩, rfl, rfl⟩
        · have hrem' : remAdjBool G d b a = true := by
            have := (remAdjBool_iff G hnd hLcl haV hbV).mp hrem
            exact (remAdjBool_iff G hnd hLcl hbV haV).mpr
              ⟨this.1.symm, fun Q hQ ⟨h1, h2⟩ => this.2 Q hQ ⟨h2, h1⟩⟩
          exact Or.inr ⟨b, hb, a, ⟨ha, hgt, hrem'⟩, rfl, rfl⟩
      · rintro ⟨_, ⟨u, _, w, ⟨_, _, hrem⟩, rfl, rfl⟩ | ⟨u, _, w, ⟨_, _, hrem⟩, rfl, rfl⟩⟩
        · exact hrem
        · have := (remAdjBool_iff G hnd hLcl hbV haV).mp hrem
          exact (remAdjBool_iff G hnd hLcl haV hbV).mpr
            ⟨this.1.symm, fun Q hQ ⟨h1, h2⟩ => this.2 Q hQ ⟨h2, h1⟩⟩ }⟩

theorem inducedSubgraphList_core_iso (G : Graph) (d : ℕ) :
    let Vcore : Finset {x // x ∈ G.vertices} := Finset.univ.filter fun v =>
      d < G.induced.degree v ∨ ∃ u ∈ closedNbhd G.induced v, d < G.induced.degree u
    Nonempty ((inducedSubgraphList G (ucivsCoreVerts G d)).induced ≃g
      G.induced.induce (Vcore : Set {x // x ∈ G.vertices})) := by
  intro Vcore
  have hmem : ∀ v, v ∈ ucivsCoreVerts G d ↔
      ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ Vcore := by
    intro v
    unfold ucivsCoreVerts
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Vcore, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hgt | ⟨u, huN, huGt⟩⟩
      · exact ⟨hv, Or.inl (by rwa [← degreeNat_eq_degree G ⟨v, hv⟩])⟩
      · obtain ⟨huV, huNb⟩ := (mem_closedNbhdList_iff G hv u).mp huN
        exact ⟨hv, Or.inr ⟨⟨u, huV⟩, huNb, by rwa [← degreeNat_eq_degree G ⟨u, huV⟩]⟩⟩
    · rintro ⟨hv, hgt | ⟨u, huNb, huGt⟩⟩
      · exact ⟨hv, Or.inl (by rwa [degreeNat_eq_degree G ⟨v, hv⟩])⟩
      · exact ⟨hv, Or.inr ⟨u.1, (mem_closedNbhdList_iff G hv u.1).mpr ⟨u.2, huNb⟩,
          by rwa [degreeNat_eq_degree G u]⟩⟩
  have hsub : ∀ v ∈ ucivsCoreVerts G d, v ∈ G.vertices := fun v hv => ((hmem v).mp hv).1
  refine ⟨{
    toFun := fun ⟨v, hv⟩ =>
      have h := (hmem v).mp hv
      ⟨⟨v, h.1⟩, h.2⟩
    invFun := fun ⟨⟨v, hv⟩, hc⟩ => ⟨v, (hmem v).mpr ⟨hv, hc⟩⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
    map_rel_iff' := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      have haV := hsub a ha
      have hbV := hsub b hb
      exact (inducedSubgraphList_adj_iff G (ucivsCoreVerts G d) ha hb).symm }⟩

end Papers.arxiv_2404_10023
