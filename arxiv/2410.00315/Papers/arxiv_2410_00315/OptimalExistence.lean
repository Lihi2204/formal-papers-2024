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

public import Papers.arxiv_2410_00315.BottleneckDuality

/-!
# Independence of Optimal Path and Optimal Cut Existence

Formalization of the optimal-path and optimal-cut non-existence examples from Section 2.2 of
*Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by Robert Ghrist, Julian Gould, and
Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.seriesTwoDigraph`,
  `Papers.arxiv_2410_00315.seriesTwoFlowNetwork`,
  `Papers.arxiv_2410_00315.optimal_path_no_optimal_cut_example`:
  two-edge series flow network valued in `Set Bool` admitting an optimal path achieving `∅` while
  every $s$-$t$ cut has capacity strictly above `∅`.
* `Papers.arxiv_2410_00315.parallelTwoDigraph`,
  `Papers.arxiv_2410_00315.parallelTwoFlowNetwork`,
  `Papers.arxiv_2410_00315.optimal_cut_no_optimal_path_example`:
  two-branch parallel flow network valued in `Set Bool` where every cut achieves `Set.univ` while
  every $s$-$t$ path has bottleneck strictly below `Set.univ`.
* `Papers.arxiv_2410_00315.no_optimal_path_and_no_optimal_cut_example`:
  two-branch parallel flow network valued in `Set (Fin 4)` achieving duality value `{0, 1}` with
  neither an optimal path nor an optimal cut.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 2.2 (`\label{ex:optimal}`, `\label{fig:2}` [center]):
  `seriesTwoFlowNetwork`, `optimal_path_no_optimal_cut_example`.
* Section 2.2 (`\label{ex:optimal}`, `\label{fig:2}` [right]):
  `parallelTwoFlowNetwork`, `optimal_cut_no_optimal_path_example`.
* Section 2.2 (`\label{ex:optimal}`, reader exercise):
  `no_optimal_path_and_no_optimal_cut_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00315

open Relation TauCeti

/-! ### Value Duality vs. Existence of Optimal Paths and Optimal Cuts -/

section OptimalExistenceExamples

/-- Series 2-edge digraph `0 → 1 → 2` on `Fin 3`. -/
def seriesTwoDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

instance instDecidableRelSeriesTwoDigraphAdj : DecidableRel seriesTwoDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

/-- The 2-edge series flow network `0 → 1 → 2` on `Fin 3`. -/
def seriesTwoFlowNetwork : FlowNetwork (Fin 3) where
  digraph := seriesTwoDigraph
  source := 0
  sink := 2
  isLoopless i := by fin_cases i <;> decide
  isAcyclic :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mpr
      ⟨Equiv.refl (Fin 3), by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide⟩
  source_ne_sink := by decide
  isSource_source u hu := by fin_cases u <;> simp_all [seriesTwoDigraph]
  isSink_sink w hw := by fin_cases w <;> simp_all [seriesTwoDigraph]
  forall_other_reachable v hvs hvt := by
    fin_cases v
    · exact absurd rfl hvs
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact absurd rfl hvt

private def seriesTwoWalk : ArrowWalk seriesTwoDigraph.AdjHom 0 2 :=
  ((ArrowWalk.nil (Q := seriesTwoDigraph.AdjHom) (0 : Fin 3)).cons (x := 1) ⟨by decide⟩).cons
    ⟨by decide⟩

private def seriesTwoPath : STPath seriesTwoDigraph 0 2 :=
  ⟨seriesTwoWalk, seriesTwoFlowNetwork.isPath_of_arrowWalk seriesTwoWalk⟩

/-- The 2-edge series flow network `0 → 1 → 2` on `Fin 3` has at least one $s$-$t$ path. -/
theorem seriesTwoFlowNetwork_paths_nonempty : seriesTwoFlowNetwork.paths.Nonempty :=
  ⟨seriesTwoPath, seriesTwoFlowNetwork.mem_paths seriesTwoPath⟩

private lemma seriesTwo_walk_eq_zero {u : Fin 3} (p : ArrowWalk seriesTwoDigraph.AdjHom 0 u)
    (hu : u = 0) :
    p = hu ▸ (ArrowWalk.nil (0 : Fin 3) : ArrowWalk seriesTwoDigraph.AdjHom 0 0) := by
  subst hu
  cases p with
  | nil => rfl
  | @cons w _ p' e =>
    exfalso
    have hadj := e.1
    fin_cases w <;> simp_all [seriesTwoDigraph]

private lemma seriesTwo_stPath_eq (P : STPath seriesTwoDigraph 0 2) : P = seriesTwoPath := by
  rcases P with ⟨p, hp⟩
  cases p with
  | @cons u₁ _ p₁ e₁ =>
    have hadj₁ := e₁.1
    fin_cases u₁ <;> simp [seriesTwoDigraph] at hadj₁
    cases p₁ with
    | @cons u₀ _ p₀ e₀ =>
      have hadj₀ := e₀.1
      fin_cases u₀ <;> simp [seriesTwoDigraph] at hadj₀
      obtain rfl := seriesTwo_walk_eq_zero p₀ rfl
      ext1
      rfl

/-- **Optimal Path Without Optimal Cut**: on `seriesTwoFlowNetwork` with capacities `{false}` and
`{true}` in `Set Bool`, an optimal path achieving `∅` exists, while `minCutBottleneckCap = ∅` yet
every $s$-$t$ cut has capacity strictly greater than `∅`. -/
theorem optimal_path_no_optimal_cut_example :
    let c : Arc seriesTwoFlowNetwork.digraph → Set Bool :=
      fun e ↦ if e.1 = (0, 1) then {false} else {true}
    maxPathBottleneck seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c = ∅ ∧
      (∃ P : STPath seriesTwoFlowNetwork.digraph
          seriesTwoFlowNetwork.source seriesTwoFlowNetwork.sink,
        pathBottleneck c seriesTwoFlowNetwork.source_ne_sink P = ∅) ∧
      minCutBottleneckCap seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c = ∅ ∧
      ∀ C : STCut seriesTwoFlowNetwork.digraph
          seriesTwoFlowNetwork.source seriesTwoFlowNetwork.sink,
        ∅ < cutBottleneckCap c C
          (seriesTwoFlowNetwork.cut_arcs_nonempty seriesTwoFlowNetwork_paths_nonempty C) := by
  intro c
  let c₀ : Arc seriesTwoDigraph → Set Bool := fun e ↦ if e.1 = (0, 1) then {false} else {true}
  change maxPathBottleneck seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c₀ = ∅ ∧
    (∃ P : STPath seriesTwoDigraph 0 2, pathBottleneck c₀ (by decide) P = ∅) ∧
    minCutBottleneckCap seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c₀ = ∅ ∧
    ∀ C : STCut seriesTwoDigraph 0 2,
      ∅ < cutBottleneckCap c₀ C
        (seriesTwoFlowNetwork.cut_arcs_nonempty seriesTwoFlowNetwork_paths_nonempty C)
  have hpath_bot : pathBottleneck c₀ (by decide) seriesTwoPath = ∅ := by
    have harcs : seriesTwoPath.arcs = {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩} := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, seriesTwoPath, seriesTwoWalk,
        ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.singleton_append,
        List.mem_cons, Sigma.mk.injEq, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    rw [pathBottleneck_def]
    refine le_antisymm ?_ bot_le
    have h01 : (⟨(0, 1), by decide⟩ : Arc seriesTwoDigraph) ∈ seriesTwoPath.arcs := by
      rw [harcs]; simp
    have h12 : (⟨(1, 2), by decide⟩ : Arc seriesTwoDigraph) ∈ seriesTwoPath.arcs := by
      rw [harcs]; simp
    calc
      seriesTwoPath.arcs.inf' _ c₀ ≤ c₀ ⟨(0, 1), by decide⟩ ⊓ c₀ ⟨(1, 2), by decide⟩ :=
        le_inf (Finset.inf'_le _ h01) (Finset.inf'_le _ h12)
      _ = ({false} : Set Bool) ∩ {true} := by simp [c₀]
      _ = ∅ := by ext b; cases b <;> simp
  have hmax :
      maxPathBottleneck seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c₀ = ∅ := by
    refine le_antisymm ?_ bot_le
    change maxPathBottleneck seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c ≤ ∅
    rw [maxPathBottleneck_le_iff]
    intro P
    obtain ⟨P₀, rfl⟩ : ∃ P₀ : STPath seriesTwoDigraph 0 2, P₀ = P := ⟨P, rfl⟩
    change pathBottleneck c₀ (by decide) P₀ ≤ ∅
    rw [seriesTwo_stPath_eq P₀, hpath_bot]
  have hmin :
      minCutBottleneckCap seriesTwoFlowNetwork seriesTwoFlowNetwork_paths_nonempty c₀ = ∅ :=
    (lattice_bottleneck_duality seriesTwoFlowNetwork
      seriesTwoFlowNetwork_paths_nonempty c₀).symm.trans hmax
  refine ⟨hmax, ⟨seriesTwoPath, hpath_bot⟩, hmin, fun C ↦ ?_⟩
  rw [lt_iff_le_and_ne]
  refine ⟨Set.empty_subset _, fun hbot ↦ ?_⟩
  by_cases h1 : (1 : Fin 3) ∈ C.left
  · have he12 : (⟨(1, 2), by decide⟩ : Arc seriesTwoDigraph) ∈ C.arcSet :=
      STCut.mem_arcSet_iff.mpr ⟨h1, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
    have hle := le_cutBottleneckCap c₀ C
      (seriesTwoFlowNetwork.cut_arcs_nonempty seriesTwoFlowNetwork_paths_nonempty C) he12
    rw [← hbot] at hle
    have : true ∈ (∅ : Set Bool) := hle (by simp [c₀])
    exact this
  · have he01 : (⟨(0, 1), by decide⟩ : Arc seriesTwoDigraph) ∈ C.arcSet :=
      STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h1⟩
    have hle := le_cutBottleneckCap c₀ C
      (seriesTwoFlowNetwork.cut_arcs_nonempty seriesTwoFlowNetwork_paths_nonempty C) he01
    rw [← hbot] at hle
    have : false ∈ (∅ : Set Bool) := hle (by simp [c₀])
    exact this

/-- Parallel two-branch digraph `0 → 1 → 3` and `0 → 2 → 3` on `Fin 4`. -/
def parallelTwoDigraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

instance instDecidableRelParallelTwoDigraphAdj : DecidableRel parallelTwoDigraph.Adj := fun i j ↦
  inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)))

/-- The 4-vertex parallel two-branch flow network `0 → 1 → 3` and `0 → 2 → 3` on `Fin 4`. -/
def parallelTwoFlowNetwork : FlowNetwork (Fin 4) where
  digraph := parallelTwoDigraph
  source := 0
  sink := 3
  isLoopless i := by fin_cases i <;> decide
  isAcyclic :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mpr
      ⟨Equiv.refl (Fin 4), by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide⟩
  source_ne_sink := by decide
  isSource_source u hu := by fin_cases u <;> simp_all [parallelTwoDigraph]
  isSink_sink w hw := by fin_cases w <;> simp_all [parallelTwoDigraph]
  forall_other_reachable v hvs hvt := by
    fin_cases v
    · exact absurd rfl hvs
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact absurd rfl hvt

private def parallelWalk₁ : ArrowWalk parallelTwoDigraph.AdjHom 0 3 :=
  ((ArrowWalk.nil (Q := parallelTwoDigraph.AdjHom) (0 : Fin 4)).cons (x := 1) ⟨by decide⟩).cons
    ⟨by decide⟩

private def parallelWalk₂ : ArrowWalk parallelTwoDigraph.AdjHom 0 3 :=
  ((ArrowWalk.nil (Q := parallelTwoDigraph.AdjHom) (0 : Fin 4)).cons (x := 2) ⟨by decide⟩).cons
    ⟨by decide⟩

private def parallelPath₁ : STPath parallelTwoDigraph 0 3 :=
  ⟨parallelWalk₁, parallelTwoFlowNetwork.isPath_of_arrowWalk parallelWalk₁⟩

private def parallelPath₂ : STPath parallelTwoDigraph 0 3 :=
  ⟨parallelWalk₂, parallelTwoFlowNetwork.isPath_of_arrowWalk parallelWalk₂⟩

/-- The 4-vertex parallel two-branch flow network has at least one $s$-$t$ path. -/
theorem parallelTwoFlowNetwork_paths_nonempty : parallelTwoFlowNetwork.paths.Nonempty :=
  ⟨parallelPath₁, parallelTwoFlowNetwork.mem_paths parallelPath₁⟩

private lemma parallelTwo_walk_eq_zero {u : Fin 4} (p : ArrowWalk parallelTwoDigraph.AdjHom 0 u)
    (hu : u = 0) :
    p = hu ▸ (ArrowWalk.nil (0 : Fin 4) : ArrowWalk parallelTwoDigraph.AdjHom 0 0) := by
  subst hu
  cases p with
  | nil => rfl
  | @cons w _ p' e =>
    exfalso
    have hadj := e.1
    fin_cases w <;> simp_all [parallelTwoDigraph]

private lemma parallelTwo_stPath_eq (P : STPath parallelTwoDigraph 0 3) :
    P = parallelPath₁ ∨ P = parallelPath₂ := by
  rcases P with ⟨p, hp⟩
  cases p with
  | @cons u₁ _ p₁ e₁ =>
    have hadj₁ := e₁.1
    fin_cases u₁ <;> simp [parallelTwoDigraph] at hadj₁
    · cases p₁ with
      | @cons u₀ _ p₀ e₀ =>
        have hadj₀ := e₀.1
        fin_cases u₀ <;> simp [parallelTwoDigraph] at hadj₀
        obtain rfl := parallelTwo_walk_eq_zero p₀ rfl
        left
        ext1
        rfl
    · cases p₁ with
      | @cons u₀ _ p₀ e₀ =>
        have hadj₀ := e₀.1
        fin_cases u₀ <;> simp [parallelTwoDigraph] at hadj₀
        obtain rfl := parallelTwo_walk_eq_zero p₀ rfl
        right
        ext1
        rfl

private lemma parallelPath₁_arcs :
    parallelPath₁.arcs = {⟨(0, 1), by decide⟩, ⟨(1, 3), by decide⟩} := by
  ext ⟨⟨u, v⟩, huv⟩
  simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, parallelPath₁, parallelWalk₁,
    ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.singleton_append,
    List.mem_cons, Sigma.mk.injEq, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma parallelPath₂_arcs :
    parallelPath₂.arcs = {⟨(0, 2), by decide⟩, ⟨(2, 3), by decide⟩} := by
  ext ⟨⟨u, v⟩, huv⟩
  simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, parallelPath₂, parallelWalk₂,
    ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.singleton_append,
    List.mem_cons, Sigma.mk.injEq, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- **Optimal Cut Without Optimal Path**: on `parallelTwoFlowNetwork` with capacities `{false}` on
the upper branch and `{true}` on the lower branch in `Set Bool`, `maxPathBottleneck = Set.univ`
yet every path has bottleneck strictly less than `Set.univ` (no optimal path), while every cut
achieves the optimal capacity `Set.univ`. -/
theorem optimal_cut_no_optimal_path_example :
    let c : Arc parallelTwoFlowNetwork.digraph → Set Bool :=
      fun e ↦ if e.1 = (0, 1) ∨ e.1 = (1, 3) then {false} else {true}
    maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c = Set.univ ∧
      (∀ P : STPath parallelTwoFlowNetwork.digraph
          parallelTwoFlowNetwork.source parallelTwoFlowNetwork.sink,
        pathBottleneck c parallelTwoFlowNetwork.source_ne_sink P < Set.univ) ∧
      minCutBottleneckCap parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c =
        Set.univ ∧
      ∀ C : STCut parallelTwoFlowNetwork.digraph
          parallelTwoFlowNetwork.source parallelTwoFlowNetwork.sink,
        cutBottleneckCap c C
          (parallelTwoFlowNetwork.cut_arcs_nonempty parallelTwoFlowNetwork_paths_nonempty C) =
          Set.univ := by
  intro c
  let c₀ : Arc parallelTwoDigraph → Set Bool :=
    fun e ↦ if e.1 = (0, 1) ∨ e.1 = (1, 3) then {false} else {true}
  change maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
      Set.univ ∧
    (∀ P : STPath parallelTwoDigraph 0 3, pathBottleneck c₀ (by decide) P < Set.univ) ∧
    minCutBottleneckCap parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
      Set.univ ∧
    ∀ C : STCut parallelTwoDigraph 0 3,
      cutBottleneckCap c₀ C
        (parallelTwoFlowNetwork.cut_arcs_nonempty parallelTwoFlowNetwork_paths_nonempty C) =
        Set.univ
  have hb1 : pathBottleneck c₀ (by decide) parallelPath₁ = {false} := by
    rw [pathBottleneck_def]
    refine le_antisymm ?_ ?_
    · have h01 : (⟨(0, 1), by decide⟩ : Arc parallelTwoDigraph) ∈ parallelPath₁.arcs := by
        rw [parallelPath₁_arcs]; simp
      exact (Finset.inf'_le c₀ h01).trans (by simp [c₀])
    · rw [Finset.le_inf'_iff]
      intro e he
      rw [parallelPath₁_arcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [c₀]
  have hb2 : pathBottleneck c₀ (by decide) parallelPath₂ = {true} := by
    rw [pathBottleneck_def]
    refine le_antisymm ?_ ?_
    · have h02 : (⟨(0, 2), by decide⟩ : Arc parallelTwoDigraph) ∈ parallelPath₂.arcs := by
        rw [parallelPath₂_arcs]; simp
      exact (Finset.inf'_le c₀ h02).trans (by simp [c₀])
    · rw [Finset.le_inf'_iff]
      intro e he
      rw [parallelPath₂_arcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [c₀]
  have hmax :
      maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
        Set.univ := by
    refine le_antisymm le_top ?_
    have h1 : ({false} : Set Bool) ≤
        maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ :=
      hb1 ▸ pathBottleneck_le_maxPathBottleneck parallelTwoFlowNetwork
        parallelTwoFlowNetwork_paths_nonempty c₀ parallelPath₁
    have h2 : ({true} : Set Bool) ≤
        maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ :=
      hb2 ▸ pathBottleneck_le_maxPathBottleneck parallelTwoFlowNetwork
        parallelTwoFlowNetwork_paths_nonempty c₀ parallelPath₂
    intro b _
    cases b
    · exact h1 rfl
    · exact h2 rfl
  have hmin :
      minCutBottleneckCap parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
        Set.univ :=
    (lattice_bottleneck_duality parallelTwoFlowNetwork
      parallelTwoFlowNetwork_paths_nonempty c₀).symm.trans hmax
  refine ⟨hmax, fun P ↦ ?_, hmin, fun C ↦ ?_⟩
  · rcases parallelTwo_stPath_eq P with rfl | rfl
    · rw [hb1, lt_iff_le_and_ne]
      refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
      have : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ true
      simp at this
    · rw [hb2, lt_iff_le_and_ne]
      refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
      have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
      simp at this
  · refine le_antisymm le_top ?_
    have hne := parallelTwoFlowNetwork.cut_arcs_nonempty parallelTwoFlowNetwork_paths_nonempty C
    have hfalse : ({false} : Set Bool) ≤ cutBottleneckCap c₀ C hne := by
      by_cases h1 : (1 : Fin 4) ∈ C.left
      · have he : (⟨(1, 3), by decide⟩ : Arc parallelTwoDigraph) ∈ C.arcSet :=
          STCut.mem_arcSet_iff.mpr ⟨h1, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
        simpa [c₀] using le_cutBottleneckCap c₀ C hne he
      · have he : (⟨(0, 1), by decide⟩ : Arc parallelTwoDigraph) ∈ C.arcSet :=
          STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h1⟩
        simpa [c₀] using le_cutBottleneckCap c₀ C hne he
    have htrue : ({true} : Set Bool) ≤ cutBottleneckCap c₀ C hne := by
      by_cases h2 : (2 : Fin 4) ∈ C.left
      · have he : (⟨(2, 3), by decide⟩ : Arc parallelTwoDigraph) ∈ C.arcSet :=
          STCut.mem_arcSet_iff.mpr ⟨h2, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
        simpa [c₀] using le_cutBottleneckCap c₀ C hne he
      · have he : (⟨(0, 2), by decide⟩ : Arc parallelTwoDigraph) ∈ C.arcSet :=
          STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h2⟩
        simpa [c₀] using le_cutBottleneckCap c₀ C hne he
    intro b _
    cases b
    · exact hfalse rfl
    · exact htrue rfl

/-- **Neither Optimal Path Nor Optimal Cut**: on `parallelTwoFlowNetwork` with capacities
`{0, 2}, {0, 3}, {1, 2}, {1, 3}` in `Set (Fin 4)`, `maxPathBottleneck = minCutBottleneckCap =
{0, 1}`, yet neither an optimal path nor an optimal cut achieving `{0, 1}` exists. -/
theorem no_optimal_path_and_no_optimal_cut_example :
    let c : Arc parallelTwoFlowNetwork.digraph → Set (Fin 4) :=
      fun e ↦
        if e.1 = (0, 1) then {0, 2}
        else if e.1 = (1, 3) then {0, 3}
        else if e.1 = (0, 2) then {1, 2}
        else {1, 3}
    maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c = {0, 1} ∧
      minCutBottleneckCap parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c =
        {0, 1} ∧
      (∀ P : STPath parallelTwoFlowNetwork.digraph
          parallelTwoFlowNetwork.source parallelTwoFlowNetwork.sink,
        pathBottleneck c parallelTwoFlowNetwork.source_ne_sink P < {0, 1}) ∧
      ∀ C : STCut parallelTwoFlowNetwork.digraph
          parallelTwoFlowNetwork.source parallelTwoFlowNetwork.sink,
        ({0, 1} : Set (Fin 4)) <
          cutBottleneckCap c C
            (parallelTwoFlowNetwork.cut_arcs_nonempty
              parallelTwoFlowNetwork_paths_nonempty C) := by
  intro c
  let c₀ : Arc parallelTwoDigraph → Set (Fin 4) :=
    fun e ↦
      if e.1 = (0, 1) then {0, 2}
      else if e.1 = (1, 3) then {0, 3}
      else if e.1 = (0, 2) then {1, 2}
      else {1, 3}
  change maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
      {0, 1} ∧
    minCutBottleneckCap parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ = {0, 1} ∧
    (∀ P : STPath parallelTwoDigraph 0 3, pathBottleneck c₀ (by decide) P < {0, 1}) ∧
    ∀ C : STCut parallelTwoDigraph 0 3,
      ({0, 1} : Set (Fin 4)) <
        cutBottleneckCap c₀ C
          (parallelTwoFlowNetwork.cut_arcs_nonempty parallelTwoFlowNetwork_paths_nonempty C)
  have hb1 : pathBottleneck c₀ (by decide) parallelPath₁ = {0} := by
    rw [pathBottleneck_def]
    refine le_antisymm ?_ ?_
    · have h01 : (⟨(0, 1), by decide⟩ : Arc parallelTwoDigraph) ∈ parallelPath₁.arcs := by
        rw [parallelPath₁_arcs]; simp
      have h13 : (⟨(1, 3), by decide⟩ : Arc parallelTwoDigraph) ∈ parallelPath₁.arcs := by
        rw [parallelPath₁_arcs]; simp
      have hle :
          parallelPath₁.arcs.inf' _ c₀ ≤ c₀ ⟨(0, 1), by decide⟩ ⊓ c₀ ⟨(1, 3), by decide⟩ :=
        le_inf (Finset.inf'_le _ h01) (Finset.inf'_le _ h13)
      intro x hx
      have hx' := hle hx
      simp only [Set.mem_inter_iff, c₀] at hx'
      fin_cases x <;> simp_all
    · rw [Finset.le_inf'_iff]
      intro e he
      rw [parallelPath₁_arcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> intro x hx <;> simp_all [c₀]
  have hb2 : pathBottleneck c₀ (by decide) parallelPath₂ = {1} := by
    rw [pathBottleneck_def]
    refine le_antisymm ?_ ?_
    · have h02 : (⟨(0, 2), by decide⟩ : Arc parallelTwoDigraph) ∈ parallelPath₂.arcs := by
        rw [parallelPath₂_arcs]; simp
      have h23 : (⟨(2, 3), by decide⟩ : Arc parallelTwoDigraph) ∈ parallelPath₂.arcs := by
        rw [parallelPath₂_arcs]; simp
      have hle :
          parallelPath₂.arcs.inf' _ c₀ ≤ c₀ ⟨(0, 2), by decide⟩ ⊓ c₀ ⟨(2, 3), by decide⟩ :=
        le_inf (Finset.inf'_le _ h02) (Finset.inf'_le _ h23)
      intro x hx
      have hx' := hle hx
      simp only [Set.mem_inter_iff, c₀] at hx'
      fin_cases x <;> simp_all
    · rw [Finset.le_inf'_iff]
      intro e he
      rw [parallelPath₂_arcs] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> intro x hx <;> simp_all [c₀]
  have hmax :
      maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
        {0, 1} := by
    refine le_antisymm ?_ ?_
    · change maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c ≤
        {0, 1}
      rw [maxPathBottleneck_le_iff]
      intro P
      obtain ⟨P₀, rfl⟩ : ∃ P₀ : STPath parallelTwoDigraph 0 3, P₀ = P := ⟨P, rfl⟩
      change pathBottleneck c₀ (by decide) P₀ ≤ {0, 1}
      rcases parallelTwo_stPath_eq P₀ with rfl | rfl
      · rw [hb1]; intro x hx; simp_all
      · rw [hb2]; intro x hx; simp_all
    · have h1 : ({0} : Set (Fin 4)) ≤
          maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ :=
        hb1 ▸ pathBottleneck_le_maxPathBottleneck parallelTwoFlowNetwork
          parallelTwoFlowNetwork_paths_nonempty c₀ parallelPath₁
      have h2 : ({1} : Set (Fin 4)) ≤
          maxPathBottleneck parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ :=
        hb2 ▸ pathBottleneck_le_maxPathBottleneck parallelTwoFlowNetwork
          parallelTwoFlowNetwork_paths_nonempty c₀ parallelPath₂
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
  have hmin : minCutBottleneckCap parallelTwoFlowNetwork parallelTwoFlowNetwork_paths_nonempty c₀ =
      {0, 1} :=
    (lattice_bottleneck_duality parallelTwoFlowNetwork
      parallelTwoFlowNetwork_paths_nonempty c₀).symm.trans hmax
  refine ⟨hmax, hmin, fun P ↦ ?_, fun C ↦ ?_⟩
  · rcases parallelTwo_stPath_eq P with rfl | rfl
    · rw [hb1, lt_iff_le_and_ne]
      exact ⟨fun x hx ↦ by simp_all,
        fun h ↦ absurd (h ▸ (by simp : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)))) (by simp)⟩
    · rw [hb2, lt_iff_le_and_ne]
      refine ⟨fun x hx ↦ by simp_all, fun h ↦ ?_⟩
      have h0 : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) :=
        h ▸ (by simp : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)))
      simp only [Set.mem_singleton_iff] at h0
      exact absurd h0 (by decide)
  · rw [lt_iff_le_and_ne]
    refine ⟨hmin ▸ minCutBottleneckCap_le_cutBottleneckCap parallelTwoFlowNetwork
      parallelTwoFlowNetwork_paths_nonempty c₀ C, fun heq ↦ ?_⟩
    have hne := parallelTwoFlowNetwork.cut_arcs_nonempty parallelTwoFlowNetwork_paths_nonempty C
    by_cases h1 : (1 : Fin 4) ∈ C.left
    · have he : (⟨(1, 3), by decide⟩ : Arc parallelTwoDigraph) ∈ C.arcSet :=
        STCut.mem_arcSet_iff.mpr ⟨h1, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
      have hle := heq ▸ le_cutBottleneckCap c₀ C hne he
      exact absurd (@hle 3 (by simp [c₀])) (by simp)
    · have he : (⟨(0, 1), by decide⟩ : Arc parallelTwoDigraph) ∈ C.arcSet :=
        STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h1⟩
      have hle := heq ▸ le_cutBottleneckCap c₀ C hne he
      exact absurd (@hle 2 (by simp [c₀])) (by simp)

end OptimalExistenceExamples

end Papers.arxiv_2410_00315
end
