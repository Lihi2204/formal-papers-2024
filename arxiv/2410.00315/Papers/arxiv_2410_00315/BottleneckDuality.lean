module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.RingOfSets
public import Papers.arxiv_2410_00315.Defs

/-!
# Lattice-Valued Bottleneck Duality

Formalization of Section 2.1 of *Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by Robert
Ghrist, Julian Gould, and Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.maxPathBottleneck`,
  `Papers.arxiv_2410_00315.minCutBottleneckCap`: the maximum path bottleneck throughput
  `⋁_{P ∈ 𝒫} ⋀_{e ∈ P} c(e)` and minimum cut bottleneck capacity `⋀_{C ∈ 𝒞} ⋁_{e ∈ C} c(e)`.
* `Papers.arxiv_2410_00315.lattice_bottleneck_weak_duality`: weak duality
  `maxPathBottleneck N hP c ≤ minCutBottleneckCap N hP c` in an arbitrary lattice `L`.
* `Papers.arxiv_2410_00315.lattice_bottleneck_duality`,
  `Papers.arxiv_2410_00315.lattice_bottleneck_duality_of_isDistribLattice`:
  strong bottleneck duality `maxPathBottleneck N hP c = minCutBottleneckCap N hP c` for every
  distributive lattice `L`.
* `Papers.arxiv_2410_00315.cutPathJoin`,
  `Papers.arxiv_2410_00315.lattice_bottleneck_strong_duality_chain`,
  `Papers.arxiv_2410_00315.counterexample_unindexed_inf_sup_bool`:
  the four-term sandwich chain and the Boolean counterexample to naive unindexed inf-sup
  interchange.
* `Papers.arxiv_2410_00315.bottleneck_duality_with_dead_ends`,
  `Papers.arxiv_2410_00315.bottleneck_duality_eq_bot_of_paths_empty`:
  extension of bottleneck duality to arbitrary finite digraphs with dead ends over lower-bounded
  distributive lattices, including the `⊥ = ⊥` empty-path case.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 2.1: `maxPathBottleneck`, `minCutBottleneckCap`,
  `lattice_bottleneck_weak_duality`, `lattice_bottleneck_strong_duality`,
  `lattice_bottleneck_duality`, `lattice_bottleneck_duality_of_isDistribLattice`.
* Section 2.1: `cutPathJoin`,
  `lattice_bottleneck_strong_duality_chain`, `counterexample_unindexed_inf_sup_bool`.
* Section 2.1: `bottleneck_duality_with_dead_ends`,
  `bottleneck_duality_eq_bot_of_paths_empty`.

## Formalization Notes

* `\label{eq:findist}` (`main.tex:203-207`) asserts that arbitrary finite arrays `{a_{i,j}}` in a
  distributive lattice satisfy `⋀_{i ∈ I} ⋁_{j ∈ J} a_{i,j} = ⋁_{j ∈ J} ⋀_{i ∈ I} a_{i,j}` without
  choice functions. `counterexample_unindexed_inf_sup_bool` refutes this over `Bool`, while
  `Finset.inf'_sup'` (in `PaperLib.Order.Lattice.RingOfSets`),
  `lattice_bottleneck_strong_duality`, and `lattice_bottleneck_strong_duality_chain` provide the
  valid choice-function proof of both `\label{thm:LVBD}` and `\label{eq:LVBNSD}`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib Relation TauCeti

/-! ### 1. Lattice Bottleneck Duality -/

section BottleneckDuality

/-- The maximum path bottleneck throughput `⋁_{P ∈ 𝒫} ⋀_{e ∈ P} c(e)` of a flow network `N`. -/
noncomputable def maxPathBottleneck {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) : L :=
  N.paths.sup' hP (pathBottleneck c N.source_ne_sink)

lemma maxPathBottleneck_def {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    maxPathBottleneck N hP c = N.paths.sup' hP (pathBottleneck c N.source_ne_sink) := by
  rfl

@[simp]
theorem maxPathBottleneck_le_iff {V L : Type*} [Finite V] [Lattice L]
    {N : FlowNetwork V} {hP : N.paths.Nonempty} {c : Arc N.digraph → L} {x : L} :
    maxPathBottleneck N hP c ≤ x ↔
      ∀ P : STPath N.digraph N.source N.sink, pathBottleneck c N.source_ne_sink P ≤ x := by
  rw [maxPathBottleneck_def, Finset.sup'_le_iff]
  exact ⟨fun h P ↦ h P (N.mem_paths P), fun h P _ ↦ h P⟩

/-- Every simple $s$-$t$ path has bottleneck throughput at most `maxPathBottleneck N hP c`. -/
theorem pathBottleneck_le_maxPathBottleneck {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (P : STPath N.digraph N.source N.sink) :
    pathBottleneck c N.source_ne_sink P ≤ maxPathBottleneck N hP c :=
  Finset.le_sup' (pathBottleneck c N.source_ne_sink) (N.mem_paths P)

/-- The minimum cut bottleneck capacity `⋀_{C ∈ 𝒞} ⋁_{e ∈ C} c(e)` of a flow network `N` with at
least one $s$-$t$ path. -/
noncomputable def minCutBottleneckCap {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) : L :=
  N.cuts.attach.inf' N.cuts_nonempty.attach fun C ↦
    cutBottleneckCap c C.1 (N.cut_arcs_nonempty hP C.1)

lemma minCutBottleneckCap_def {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    minCutBottleneckCap N hP c = N.cuts.attach.inf' N.cuts_nonempty.attach fun C ↦
      cutBottleneckCap c C.1 (N.cut_arcs_nonempty hP C.1) := by
  rfl

@[simp]
theorem le_minCutBottleneckCap_iff {V L : Type*} [Finite V] [Lattice L]
    {N : FlowNetwork V} {hP : N.paths.Nonempty} {c : Arc N.digraph → L} {x : L} :
    x ≤ minCutBottleneckCap N hP c ↔
      ∀ C : STCut N.digraph N.source N.sink,
        x ≤ cutBottleneckCap c C (N.cut_arcs_nonempty hP C) := by
  rw [minCutBottleneckCap_def, Finset.le_inf'_iff]
  exact ⟨fun h C ↦ h ⟨C, N.mem_cuts C⟩ (Finset.mem_attach _ _), fun h C _ ↦ h C.1⟩

/-- Every $s$-$t$ cut has bottleneck capacity at least `minCutBottleneckCap N hP c`. -/
theorem minCutBottleneckCap_le_cutBottleneckCap {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L)
    (C : STCut N.digraph N.source N.sink) :
    minCutBottleneckCap N hP c ≤ cutBottleneckCap c C (N.cut_arcs_nonempty hP C) :=
  Finset.inf'_le (f := fun C' : {C' // C' ∈ N.cuts} ↦
      cutBottleneckCap c C'.1 (N.cut_arcs_nonempty hP C'.1))
    (Finset.mem_attach N.cuts ⟨C, N.mem_cuts C⟩)

/-- **Weak Lattice Bottleneck Duality**: in any lattice `L`, the maximum path bottleneck is
bounded above by the minimum cut bottleneck capacity. -/
theorem lattice_bottleneck_weak_duality {V L : Type*} [Finite V] [Lattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    maxPathBottleneck N hP c ≤ minCutBottleneckCap N hP c := by
  rw [maxPathBottleneck_le_iff]
  intro P
  rw [le_minCutBottleneckCap_iff]
  intro C
  obtain ⟨e, heP, heC⟩ := P.inter_cut_nonempty C
  exact (pathBottleneck_le c N.source_ne_sink P heP).trans
    (le_cutBottleneckCap c C (N.cut_arcs_nonempty hP C) heC)

/-- In any digraph `(D, s, t)`, if an arc set `F` meets every $s$-$t$ cut `C`, then `F` contains
all arcs of some simple $s$-$t$ path `P`. -/
private lemma exists_stPath_arcSet_subset_of_forall_cut {V : Type*} (D : Digraph V) {s t : V}
    (F : Set (Arc D)) (hF : ∀ C : STCut D s t, (C.arcSet ∩ F).Nonempty) :
    ∃ P : STPath D s t, P.arcSet ⊆ F := by
  let S : Set V :=
    {v : V | ∃ p : ArrowWalk D.AdjHom s v,
      ∀ a ∈ p.arrows, (⟨(a.1, a.2.1), a.2.2.1⟩ : Arc D) ∈ F}
  have hs : s ∈ S := ⟨ArrowWalk.nil s, fun _ ha ↦ by simp at ha⟩
  have ht : t ∈ S := by
    by_contra ht
    let C := STCut.ofLeft D S hs ht
    obtain ⟨e, heC, heF⟩ := hF C
    rw [STCut.mem_arcSet_iff, STCut.mem_right_iff_notMem_left] at heC
    simp only [C, STCut.ofLeft_left] at heC
    obtain ⟨p, hp⟩ := heC.1
    have hp' : ∀ a ∈ (p.cons ⟨e.2⟩).arrows, (⟨(a.1, a.2.1), a.2.2.1⟩ : Arc D) ∈ F := by
      intro a ha
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hp a ha
      · exact heF
    exact heC.2 ⟨p.cons ⟨e.2⟩, hp'⟩
  obtain ⟨p, hp⟩ := ht
  obtain ⟨p', hp'path, hp'sub⟩ := ArrowWalk.exists_isPath_arrows_subset p
  refine ⟨⟨p', hp'path⟩, fun e he ↦ ?_⟩
  exact hp ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ (hp'sub (STPath.mem_arcSet_iff.mp he))

/-- **Strong Lattice Bottleneck Duality**: in any distributive lattice `L`, the minimum cut
bottleneck capacity is bounded above by the maximum path bottleneck. -/
theorem lattice_bottleneck_strong_duality {V L : Type*} [Finite V] [DistribLattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    minCutBottleneckCap N hP c ≤ maxPathBottleneck N hP c := by
  classical
  rw [minCutBottleneckCap_def]
  have hrew :
      (N.cuts.attach.inf' N.cuts_nonempty.attach fun C ↦
        cutBottleneckCap c C.1 (N.cut_arcs_nonempty hP C.1)) =
      N.cuts.attach.inf' N.cuts_nonempty.attach fun C ↦
        C.1.arcs.sup' (N.cut_arcs_nonempty hP C.1) c :=
    Finset.inf'_congr N.cuts_nonempty.attach rfl fun C _ ↦
      cutBottleneckCap_def c C.1 (N.cut_arcs_nonempty hP C.1)
  rw [hrew, Finset.inf'_sup' N.cuts_nonempty (fun C _ ↦ N.cut_arcs_nonempty hP C) (fun _ e ↦ c e),
    Finset.sup'_le_iff]
  intro g hg
  let F : Set (Arc N.digraph) :=
    {e | ∃ (C : STCut N.digraph N.source N.sink) (hC : C ∈ N.cuts), g C hC = e}
  have hF : ∀ C : STCut N.digraph N.source N.sink, (C.arcSet ∩ F).Nonempty := by
    intro C
    have hC := N.mem_cuts C
    refine ⟨g C hC, C.mem_arcs_iff.mp (Finset.mem_pi.mp hg C hC), C, hC, rfl⟩
  obtain ⟨P, hPF⟩ := exists_stPath_arcSet_subset_of_forall_cut N.digraph F hF
  refine le_trans ?_ (pathBottleneck_le_maxPathBottleneck N hP c P)
  rw [le_pathBottleneck_iff]
  intro e heP
  obtain ⟨C, hC, rfl⟩ := hPF heP
  exact Finset.inf'_le (f := fun C' : {C' // C' ∈ N.cuts} ↦ c (g C'.1 C'.2))
    (Finset.mem_attach N.cuts ⟨C, hC⟩)

/-- **Lattice Bottleneck Duality**: for every finite flow network `N` with at least one $s$-$t$ path
and every capacity function `c : Arc N.digraph → L` valued in a distributive lattice `L`,
`⋁_{P ∈ 𝒫} ⋀_{e ∈ P} c(e) = ⋀_{C ∈ 𝒞} ⋁_{e ∈ C} c(e)`. -/
theorem lattice_bottleneck_duality {V L : Type*} [Finite V] [DistribLattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    maxPathBottleneck N hP c = minCutBottleneckCap N hP c :=
  le_antisymm (lattice_bottleneck_weak_duality N hP c) (lattice_bottleneck_strong_duality N hP c)

/-- Variant of `lattice_bottleneck_duality` stated for `[Lattice L] [IsDistribLattice L]`. -/
theorem lattice_bottleneck_duality_of_isDistribLattice {V L : Type*} [Finite V] [Lattice L]
    [IsDistribLattice L] (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    maxPathBottleneck N hP c = minCutBottleneckCap N hP c := by
  let _ : DistribLattice L := IsDistribLattice.toDistribLattice
  exact lattice_bottleneck_duality N hP c

/-! ### 2. Four-Term Sandwich Chain and Counterexample to Unindexed Inf-Sup Interchange -/

/-- The finite intersection of an $s$-$t$ cut and an $s$-$t$ path is nonempty. -/
lemma cut_inter_path_toFinset_nonempty {V : Type*} [Finite V] {D : Digraph V}
    {s t : V} (C : STCut D s t) (P : STPath D s t) :
    (Set.toFinite (C.arcSet ∩ P.arcSet)).toFinset.Nonempty := by
  obtain ⟨e, heP, heC⟩ := P.inter_cut_nonempty C
  exact ⟨e, (Set.Finite.mem_toFinset _).mpr ⟨heC, heP⟩⟩

/-- The cut-path intersection join `a_{C, P} = ⋁_{e ∈ C ∩ P} c(e)`. -/
noncomputable def cutPathJoin {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} (c : Arc D → L) {s t : V}
    (C : STCut D s t) (P : STPath D s t) : L :=
  (Set.toFinite (C.arcSet ∩ P.arcSet)).toFinset.sup'
    (cut_inter_path_toFinset_nonempty C P) c

lemma cutPathJoin_def {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) (P : STPath D s t) :
    cutPathJoin c C P =
      (Set.toFinite (C.arcSet ∩ P.arcSet)).toFinset.sup'
        (cut_inter_path_toFinset_nonempty C P) c := by
  rfl

@[simp]
theorem cutPathJoin_le_iff {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} {c : Arc D → L} {s t : V}
    {C : STCut D s t} {P : STPath D s t} {x : L} :
    cutPathJoin c C P ≤ x ↔ ∀ e ∈ C.arcSet ∩ P.arcSet, c e ≤ x := by
  rw [cutPathJoin_def, Finset.sup'_le_iff]
  simp

/-- Every arc in `C ∩ P` has capacity at most `cutPathJoin c C P`. -/
theorem le_cutPathJoin {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} (c : Arc D → L) {s t : V}
    (C : STCut D s t) (P : STPath D s t) {e : Arc D} (he : e ∈ C.arcSet ∩ P.arcSet) :
    c e ≤ cutPathJoin c C P :=
  Finset.le_sup' c ((Set.Finite.mem_toFinset _).mpr he)

/-- **Four-Term Sandwich Chain**: in any distributive lattice `L`, all four expressions
`minCutBottleneckCap`, `⋀_C ⋁_P a_{C,P}`, `⋁_P ⋀_C a_{C,P}`, and `maxPathBottleneck` coincide. -/
theorem lattice_bottleneck_strong_duality_chain {V L : Type*} [Finite V] [DistribLattice L]
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → L) :
    let midCutPath := N.cuts.inf' N.cuts_nonempty fun C ↦ N.paths.sup' hP fun P ↦ cutPathJoin c C P
    let midPathCut := N.paths.sup' hP fun P ↦ N.cuts.inf' N.cuts_nonempty fun C ↦ cutPathJoin c C P
    minCutBottleneckCap N hP c = midCutPath ∧
      midCutPath = midPathCut ∧
      midPathCut = maxPathBottleneck N hP c := by
  intro midCutPath midPathCut
  have h12 : minCutBottleneckCap N hP c ≤ midCutPath := by
    rw [Finset.le_inf'_iff]
    intro C _
    refine (minCutBottleneckCap_le_cutBottleneckCap N hP c C).trans ?_
    rw [cutBottleneckCap_le_iff]
    intro e heC
    obtain ⟨P, heP⟩ := N.exists_path_of_arc e
    exact (le_cutPathJoin c C P ⟨heC, heP⟩).trans
      (Finset.le_sup' (s := N.paths) (fun P' ↦ cutPathJoin c C P') (N.mem_paths P))
  have h21 : midCutPath ≤ minCutBottleneckCap N hP c := by
    rw [le_minCutBottleneckCap_iff]
    intro C
    refine (Finset.inf'_le (fun C' ↦ N.paths.sup' hP fun P ↦ cutPathJoin c C' P)
      (N.mem_cuts C)).trans ?_
    rw [Finset.sup'_le_iff]
    intro P _
    rw [cutPathJoin_le_iff]
    intro e ⟨heC, _⟩
    exact le_cutBottleneckCap c C (N.cut_arcs_nonempty hP C) heC
  have h34 : midPathCut = maxPathBottleneck N hP c := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro P _
      refine le_trans ?_ (pathBottleneck_le_maxPathBottleneck N hP c P)
      rw [le_pathBottleneck_iff]
      intro e heP
      obtain ⟨C, -, hCP⟩ := P.exists_isMinimal_cut_inter_eq_singleton heP
      refine (Finset.inf'_le (fun C' ↦ cutPathJoin c C' P) (N.mem_cuts C)).trans ?_
      rw [cutPathJoin_le_iff]
      intro e' ⟨he'C, he'P⟩
      have heq : e' = e := Set.mem_singleton_iff.mp (hCP ▸ ⟨he'P, he'C⟩)
      exact heq ▸ le_rfl
    · rw [maxPathBottleneck_le_iff]
      intro P
      refine le_trans ?_ (Finset.le_sup' (s := N.paths) (fun P' ↦
        N.cuts.inf' N.cuts_nonempty fun C ↦ cutPathJoin c C P') (N.mem_paths P))
      rw [Finset.le_inf'_iff]
      intro C _
      obtain ⟨e, heP, heC⟩ := P.inter_cut_nonempty C
      exact (pathBottleneck_le c N.source_ne_sink P heP).trans (le_cutPathJoin c C P ⟨heC, heP⟩)
  have h14 : minCutBottleneckCap N hP c = maxPathBottleneck N hP c :=
    (lattice_bottleneck_duality N hP c).symm
  have h12_eq : minCutBottleneckCap N hP c = midCutPath := le_antisymm h12 h21
  exact ⟨h12_eq, h12_eq.symm.trans (h14.trans h34.symm), h34⟩

/-- Counterexample showing that naive unindexed `⋀_{i ∈ I} ⋁_{j ∈ J} a_{i,j} =
⋁_{j ∈ J} ⋀_{i ∈ I} a_{i,j}` fails even in the two-element Boolean lattice `Bool`, explaining
why `Finset.inf'_sup'` must range over choice functions `g ∈ s.pi t`. -/
theorem counterexample_unindexed_inf_sup_bool :
    let a : Bool → Bool → Bool := fun i j ↦ i == j
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ a i j) ≠
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ a i j) := by
  decide

end BottleneckDuality

/-! ### 3. Extension to General Finite Digraphs with Dead Ends -/

section DeadEnds

/-- **Lattice Bottleneck Duality with Dead Ends**: bottleneck duality holds on an arbitrary finite
digraph `(D, s, t)` (allowing dead ends, cycles, and even `stPathsFinset D s t = ∅`) whenever `L`
is a distributive lattice with least element `⊥`. -/
theorem bottleneck_duality_with_dead_ends {V L : Type*} [Finite V] [DistribLattice L] [OrderBot L]
    (D : Digraph V) {s t : V} (hst : s ≠ t) (c : Arc D → L) :
    (stPathsFinset D s t).sup (pathBottleneck c hst) =
      (stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (cutBottleneckCapBot c) := by
  classical
  rcases (stPathsFinset D s t).eq_empty_or_nonempty with hemp | hP
  · rw [hemp, Finset.sup_empty]
    refine Eq.symm (le_antisymm ?_ bot_le)
    have hnreach : ¬ ReflTransGen D.Adj s t := by
      rw [← stPathsFinset_nonempty_iff, hemp]
      exact Finset.not_nonempty_empty
    let S : Set V := {v : V | ReflTransGen D.Adj s v}
    let C : STCut D s t := STCut.ofLeft D S ReflTransGen.refl hnreach
    have hCarcs : C.arcs = ∅ := by
      ext e
      simp only [STCut.mem_arcs_iff, STCut.mem_arcSet_iff, STCut.mem_right_iff_notMem_left,
        C, STCut.ofLeft_left, Finset.notMem_empty, iff_false, not_and]
      exact fun hs1 he ↦ he (hs1.tail e.2)
    refine (Finset.inf'_le (cutBottleneckCapBot c) (mem_stCutsFinset C)).trans ?_
    rw [cutBottleneckCapBot_def, hCarcs, Finset.sup_empty]
  · rw [← Finset.sup'_eq_sup hP]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro P _
      rw [Finset.le_inf'_iff]
      intro C _
      obtain ⟨e, heP, heC⟩ := P.inter_cut_nonempty C
      exact (pathBottleneck_le c hst P heP).trans (le_cutBottleneckCapBot c C heC)
    · have hCne : ∀ C ∈ stCutsFinset D s t, C.arcs.Nonempty :=
        fun C _ ↦ STCut.arcs_nonempty_of_paths_nonempty hP C
      have hrew :
          (stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (cutBottleneckCapBot c) =
          (stCutsFinset D s t).attach.inf' (stCutsFinset_nonempty D hst).attach fun C ↦
            C.1.arcs.sup' (hCne C.1 C.2) c := by
        refine le_antisymm ?_ ?_
        · rw [Finset.le_inf'_iff]
          intro C _
          rw [← cutBottleneckCap_def, ← cutBottleneckCapBot_eq_cutBottleneckCap]
          exact Finset.inf'_le _ (mem_stCutsFinset C.1)
        · rw [Finset.le_inf'_iff]
          intro C hC
          rw [cutBottleneckCapBot_eq_cutBottleneckCap c C (hCne C hC), cutBottleneckCap_def]
          exact Finset.inf'_le (f := fun C' : {C' // C' ∈ stCutsFinset D s t} ↦
            C'.1.arcs.sup' (hCne C'.1 C'.2) c) (Finset.mem_attach _ ⟨C, hC⟩)
      rw [hrew, Finset.inf'_sup' (stCutsFinset_nonempty D hst) hCne (fun _ e ↦ c e),
        Finset.sup'_le_iff]
      intro g hg
      let F : Set (Arc D) :=
        {e | ∃ (C : STCut D s t) (hC : C ∈ stCutsFinset D s t), g C hC = e}
      have hF : ∀ C : STCut D s t, (C.arcSet ∩ F).Nonempty := by
        intro C
        have hC := mem_stCutsFinset C
        refine ⟨g C hC, C.mem_arcs_iff.mp (Finset.mem_pi.mp hg C hC), C, hC, rfl⟩
      obtain ⟨P, hPF⟩ := exists_stPath_arcSet_subset_of_forall_cut D F hF
      refine le_trans ?_ (Finset.le_sup' (pathBottleneck c hst) (mem_stPathsFinset P))
      rw [le_pathBottleneck_iff]
      intro e heP
      obtain ⟨C, hC, rfl⟩ := hPF heP
      exact Finset.inf'_le (f := fun C' : {C' // C' ∈ stCutsFinset D s t} ↦ c (g C'.1 C'.2))
        (Finset.mem_attach _ ⟨C, hC⟩)

/-- Specialization of `bottleneck_duality_with_dead_ends` when there are no $s$-$t$ paths: both
sides of bottleneck duality reduce to `⊥`. -/
theorem bottleneck_duality_eq_bot_of_paths_empty {V L : Type*} [Finite V] [DistribLattice L]
    [OrderBot L] (D : Digraph V) {s t : V} (hst : s ≠ t) (c : Arc D → L)
    (hemp : stPathsFinset D s t = ∅) :
    (stPathsFinset D s t).sup (pathBottleneck c hst) = ⊥ ∧
      (stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (cutBottleneckCapBot c) = ⊥ := by
  refine ⟨by rw [hemp, Finset.sup_empty], ?_⟩
  rw [← bottleneck_duality_with_dead_ends D hst c, hemp, Finset.sup_empty]

end DeadEnds

end Papers.arxiv_2410_00315
end
