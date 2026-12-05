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

public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Papers.arxiv_2410_00315.BottleneckDuality

/-!
# Necessity of Distributivity for Lattice-Valued Bottleneck Duality

Formalization of the pentagon and diamond counterexamples and the exact distributivity
characterization from Section 2.2 of *Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by
Robert Ghrist, Julian Gould, and Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.pentagonDigraph`,
  `Papers.arxiv_2410_00315.pentagonFlowNetwork`,
  `Papers.arxiv_2410_00315.pentagonCapacity`,
  `Papers.arxiv_2410_00315.pentagon_bottleneck_duality_fails`:
  five-arc two-path flow network with capacities in `PentagonN5` refuting bottleneck duality.
* `Papers.arxiv_2410_00315.diamondDigraph`,
  `Papers.arxiv_2410_00315.diamondFlowNetwork`,
  `Papers.arxiv_2410_00315.diamondCapacity`,
  `Papers.arxiv_2410_00315.diamond_bottleneck_duality_fails`:
  three-arc two-path flow network with capacities in the modular non-distributive lattice
  `DiamondM3` refuting bottleneck duality.
* `Papers.arxiv_2410_00315.bottleneck_duality_forall_iff_isDistribLattice`,
  `Papers.arxiv_2410_00315.bottleneck_duality_forall_finite_iff_isDistribLattice`:
  distributivity of `L` is necessary and sufficient for bottleneck duality to hold on all finite
  flow networks with capacities in `L`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315v1`):
* Section 2.2 (Example 1, Figure 1 [left]): `pentagonFlowNetwork`,
  `pentagonCapacity`, `pentagon_bottleneck_duality_fails`.
* Section 2.2 (Example 2, Figure 1 [right]): `diamondFlowNetwork`,
  `diamondCapacity`, `diamond_bottleneck_duality_fails`.
* Section 2.2 (Corollary 4): `bottleneck_duality_forall_iff_isDistribLattice`,
  `bottleneck_duality_forall_finite_iff_isDistribLattice`.
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib Relation TauCeti

/-! ### Pentagon and Diamond Counterexamples, and Distributivity Characterization -/

section CounterexamplesAndCharacterization

/-- Underlying 5-vertex, 5-arc acyclic digraph (`s = 0, u = 1, v = 2, w = 3, t = 4`) with two
edge-disjoint paths `0 → 1 → 4` and `0 → 2 → 3 → 4`. -/
def pentagonDigraph : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4)

instance instDecidableRelPentagonDigraphAdj : DecidableRel pentagonDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4)))

/-- The 5-vertex, 5-arc flow network for the pentagon lattice counterexample. -/
def pentagonFlowNetwork : FlowNetwork (Fin 5) where
  digraph := pentagonDigraph
  source := 0
  sink := 4
  isLoopless i := by fin_cases i <;> decide
  isAcyclic :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mpr
      ⟨Equiv.refl (Fin 5), by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide⟩
  source_ne_sink := by decide
  isSource_source u hu := by fin_cases u <;> simp_all [pentagonDigraph]
  isSink_sink w hw := by fin_cases w <;> simp_all [pentagonDigraph]
  forall_other_reachable v hvs hvt := by
    fin_cases v
    · exact absurd rfl hvs
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact ⟨ReflTransGen.single (by decide),
        (ReflTransGen.single (b := 3) (by decide)).tail (by decide)⟩
    · exact ⟨(ReflTransGen.single (b := 2) (by decide)).tail (by decide),
        ReflTransGen.single (by decide)⟩
    · exact absurd rfl hvt

/-- The `PentagonN5`-valued edge capacities on `pentagonFlowNetwork`. -/
def pentagonCapacity (e : Arc pentagonFlowNetwork.digraph) : PentagonN5 :=
  if e.1 = (0, 1) then .b
  else if e.1 = (1, 4) then .c
  else if e.1 = (0, 2) then .a
  else if e.1 = (2, 3) then .a
  else .b

lemma pentagonCapacity_def :
    pentagonCapacity = fun e : Arc pentagonFlowNetwork.digraph ↦
      if e.1 = (0, 1) then .b else if e.1 = (1, 4) then .c
      else if e.1 = (0, 2) then .a else if e.1 = (2, 3) then .a else .b := by
  rfl

@[simp]
theorem pentagonCapacity_apply (e : Arc pentagonFlowNetwork.digraph) :
    pentagonCapacity e =
      if e.1 = (0, 1) then .b else if e.1 = (1, 4) then .c
      else if e.1 = (0, 2) then .a else if e.1 = (2, 3) then .a else .b := by
  rfl

private def pentagonWalk₁ : ArrowWalk pentagonDigraph.AdjHom 0 4 :=
  ((ArrowWalk.nil (Q := pentagonDigraph.AdjHom) (0 : Fin 5)).cons (x := 1) ⟨by decide⟩).cons
    ⟨by decide⟩

private def pentagonWalk₂ : ArrowWalk pentagonDigraph.AdjHom 0 4 :=
  (((ArrowWalk.nil (Q := pentagonDigraph.AdjHom) (0 : Fin 5)).cons (x := 2) ⟨by decide⟩).cons
    (x := 3) ⟨by decide⟩).cons ⟨by decide⟩

private def pentagonPath₁ : STPath pentagonDigraph 0 4 :=
  ⟨pentagonWalk₁, pentagonFlowNetwork.isPath_of_arrowWalk pentagonWalk₁⟩

private def pentagonPath₂ : STPath pentagonDigraph 0 4 :=
  ⟨pentagonWalk₂, pentagonFlowNetwork.isPath_of_arrowWalk pentagonWalk₂⟩

private lemma pentagonPath₁_ne_pentagonPath₂ : pentagonPath₁ ≠ pentagonPath₂ := by
  intro h
  have hv := congrArg (fun P : STPath pentagonDigraph 0 4 ↦ P.1.vertices.length) h
  dsimp [pentagonPath₁, pentagonPath₂, pentagonWalk₁, pentagonWalk₂] at hv
  simp at hv

private lemma pentagon_walk_eq_zero {u : Fin 5} (p : ArrowWalk pentagonDigraph.AdjHom 0 u)
    (hu : u = 0) :
    p = hu ▸ (ArrowWalk.nil (0 : Fin 5) : ArrowWalk pentagonDigraph.AdjHom 0 0) := by
  subst hu
  cases p with
  | nil => rfl
  | @cons w _ p' e =>
    exfalso
    have hadj := e.1
    fin_cases w <;> simp_all [pentagonDigraph]

private lemma pentagon_stPath_eq (P : STPath pentagonDigraph 0 4) :
    P = pentagonPath₁ ∨ P = pentagonPath₂ := by
  rcases P with ⟨p, hp⟩
  cases p with
  | @cons u₁ _ p₁ e₁ =>
    have hadj₁ := e₁.1
    fin_cases u₁ <;> simp [pentagonDigraph] at hadj₁
    · cases p₁ with
      | @cons u₀ _ p₀ e₀ =>
        have hadj₀ := e₀.1
        fin_cases u₀ <;> simp [pentagonDigraph] at hadj₀
        obtain rfl := pentagon_walk_eq_zero p₀ rfl
        left
        ext1
        rfl
    · cases p₁ with
      | @cons u₂ _ p₂ e₂ =>
        have hadj₂ := e₂.1
        fin_cases u₂ <;> simp [pentagonDigraph] at hadj₂
        cases p₂ with
        | @cons u₃ _ p₃ e₃ =>
          have hadj₃ := e₃.1
          fin_cases u₃ <;> simp [pentagonDigraph] at hadj₃
          obtain rfl := pentagon_walk_eq_zero p₃ rfl
          right
          ext1
          rfl

private lemma pentagonPath₁_bottleneck :
    pathBottleneck pentagonCapacity pentagonFlowNetwork.source_ne_sink pentagonPath₁ = .bot := by
  let P₁ : STPath pentagonFlowNetwork.digraph
      pentagonFlowNetwork.source pentagonFlowNetwork.sink := pentagonPath₁
  let e01 : Arc pentagonFlowNetwork.digraph := (⟨(0, 1), by decide⟩ : Arc pentagonDigraph)
  let e14 : Arc pentagonFlowNetwork.digraph := (⟨(1, 4), by decide⟩ : Arc pentagonDigraph)
  have harcs0 : pentagonPath₁.arcs = {⟨(0, 1), by decide⟩, ⟨(1, 4), by decide⟩} := by
    ext ⟨⟨u, v⟩, huv⟩
    simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, pentagonPath₁, pentagonWalk₁,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.singleton_append,
      List.mem_cons, Sigma.mk.injEq, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have harcs : P₁.arcs = {e01, e14} := harcs0
  change pathBottleneck pentagonCapacity pentagonFlowNetwork.source_ne_sink P₁ = .bot
  rw [pathBottleneck_def]
  refine le_antisymm ?_ bot_le
  have h01 : e01 ∈ P₁.arcs := by rw [harcs]; simp
  have h14 : e14 ∈ P₁.arcs := by rw [harcs]; simp
  calc
    P₁.arcs.inf' _ pentagonCapacity ≤ pentagonCapacity e01 ⊓ pentagonCapacity e14 :=
      le_inf (Finset.inf'_le _ h01) (Finset.inf'_le _ h14)
    _ = PentagonN5.b ⊓ PentagonN5.c := by
      rw [pentagonCapacity_apply, pentagonCapacity_apply]; dsimp only [e01, e14]; simp
    _ = .bot := by decide

private lemma pentagonPath₂_bottleneck :
    pathBottleneck pentagonCapacity pentagonFlowNetwork.source_ne_sink pentagonPath₂ = .a := by
  let P₂ : STPath pentagonFlowNetwork.digraph
      pentagonFlowNetwork.source pentagonFlowNetwork.sink := pentagonPath₂
  let e02 : Arc pentagonFlowNetwork.digraph := (⟨(0, 2), by decide⟩ : Arc pentagonDigraph)
  let e23 : Arc pentagonFlowNetwork.digraph := (⟨(2, 3), by decide⟩ : Arc pentagonDigraph)
  let e34 : Arc pentagonFlowNetwork.digraph := (⟨(3, 4), by decide⟩ : Arc pentagonDigraph)
  have harcs0 :
      pentagonPath₂.arcs =
        {⟨(0, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(3, 4), by decide⟩} := by
    ext ⟨⟨u, v⟩, huv⟩
    simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, pentagonPath₂, pentagonWalk₂,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.cons_append,
      List.mem_cons, Sigma.mk.injEq, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have harcs : P₂.arcs = {e02, e23, e34} := harcs0
  change pathBottleneck pentagonCapacity pentagonFlowNetwork.source_ne_sink P₂ = .a
  rw [pathBottleneck_def]
  refine le_antisymm ?_ ?_
  · have h02 : e02 ∈ P₂.arcs := by rw [harcs]; simp
    refine (Finset.inf'_le _ h02).trans ?_
    rw [pentagonCapacity_apply]; dsimp only [e02]; simp
  · rw [Finset.le_inf'_iff]
    intro e he
    rw [harcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [pentagonCapacity_apply]; dsimp only [e02]; simp
    · rw [pentagonCapacity_apply]; dsimp only [e23]; simp
    · rw [pentagonCapacity_apply]; dsimp only [e34]
      simp only [Prod.mk.injEq]
      exact (PentagonN5.a_lt_b).le

/-- The 5-vertex pentagon flow network has at least one $s$-$t$ path. -/
theorem pentagonFlowNetwork_paths_nonempty : pentagonFlowNetwork.paths.Nonempty :=
  ⟨pentagonPath₁, pentagonFlowNetwork.mem_paths pentagonPath₁⟩

/-- **Pentagon Lattice Counterexample**: on the 5-vertex, 5-arc network `pentagonFlowNetwork`
with capacities in `PentagonN5`, there are 5 arcs and 2 paths (`maxPathBottleneck = .a`), whereas
`minCutBottleneckCap = .b`, refuting bottleneck duality. -/
theorem pentagon_bottleneck_duality_fails :
    (arcFinset pentagonFlowNetwork.digraph).card = 5 ∧
      pentagonFlowNetwork.paths.card = 2 ∧
      maxPathBottleneck pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty pentagonCapacity =
        .a ∧
      minCutBottleneckCap pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty pentagonCapacity =
        .b ∧
      maxPathBottleneck pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty pentagonCapacity ≠
        minCutBottleneckCap pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty
          pentagonCapacity := by
  have hcard_arcs : (arcFinset pentagonFlowNetwork.digraph).card = 5 := by
    change (arcFinset pentagonDigraph).card = 5
    have huniv : arcFinset pentagonDigraph = Finset.univ := Finset.ext fun e ↦ by simp
    rw [huniv, Finset.card_univ]; decide
  have hcard_paths : pentagonFlowNetwork.paths.card = 2 := by
    classical
    let P₁ : STPath pentagonFlowNetwork.digraph
        pentagonFlowNetwork.source pentagonFlowNetwork.sink := pentagonPath₁
    let P₂ : STPath pentagonFlowNetwork.digraph
        pentagonFlowNetwork.source pentagonFlowNetwork.sink := pentagonPath₂
    have hpeq : pentagonFlowNetwork.paths = {P₁, P₂} := by
      ext P
      simp only [FlowNetwork.mem_paths, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact pentagon_stPath_eq P
    have hne : P₁ ≠ P₂ := pentagonPath₁_ne_pentagonPath₂
    rw [hpeq, Finset.card_pair hne]
  have hmax :
      maxPathBottleneck pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty pentagonCapacity =
        .a := by
    refine le_antisymm ?_ ?_
    · rw [maxPathBottleneck_le_iff]
      intro P
      rcases pentagon_stPath_eq P with rfl | rfl
      · rw [pentagonPath₁_bottleneck]; exact bot_le
      · rw [pentagonPath₂_bottleneck]
    · exact pentagonPath₂_bottleneck ▸
        pathBottleneck_le_maxPathBottleneck _ pentagonFlowNetwork_paths_nonempty _ pentagonPath₂
  have hmin :
      minCutBottleneckCap pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty pentagonCapacity =
        .b := by
    refine le_antisymm ?_ ?_
    · let Cstar : STCut pentagonFlowNetwork.digraph
          pentagonFlowNetwork.source pentagonFlowNetwork.sink :=
        STCut.ofLeft pentagonDigraph {0, 2, 3} (by decide) (by decide)
      refine (minCutBottleneckCap_le_cutBottleneckCap pentagonFlowNetwork
        pentagonFlowNetwork_paths_nonempty pentagonCapacity Cstar).trans ?_
      rw [cutBottleneckCap_le_iff]
      intro e heC
      rw [STCut.mem_arcSet_iff, STCut.mem_right_iff_notMem_left] at heC
      simp only [Cstar, STCut.ofLeft_left, Set.mem_insert_iff, Set.mem_singleton_iff] at heC
      let a : Arc pentagonFlowNetwork.digraph := e
      change pentagonCapacity a ≤ PentagonN5.b
      rw [pentagonCapacity_apply]
      rcases e with ⟨⟨u, v⟩, huv⟩
      change pentagonDigraph.Adj u v at huv
      fin_cases u <;> fin_cases v <;> revert huv heC <;> decide
    · rw [le_minCutBottleneckCap_iff]
      intro C
      by_cases h1 : (1 : Fin 5) ∈ C.left
      · have he14 : (⟨(1, 4), by decide⟩ : Arc pentagonDigraph) ∈ C.arcSet :=
          STCut.mem_arcSet_iff.mpr ⟨h1, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
        have hc_le : PentagonN5.c ≤ cutBottleneckCap pentagonCapacity C
            (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) := by
          have h := le_cutBottleneckCap pentagonCapacity C
            (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) he14
          change pentagonCapacity
            (⟨(1, 4), show pentagonDigraph.Adj 1 4 by decide⟩ : Arc pentagonFlowNetwork.digraph) ≤
            _ at h
          rw [pentagonCapacity_apply] at h; exact h
        by_cases h3 : (3 : Fin 5) ∈ C.left
        · have he34 : (⟨(3, 4), by decide⟩ : Arc pentagonDigraph) ∈ C.arcSet :=
            STCut.mem_arcSet_iff.mpr ⟨h3, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
          have h := le_cutBottleneckCap pentagonCapacity C
            (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) he34
          change pentagonCapacity
            (⟨(3, 4), show pentagonDigraph.Adj 3 4 by decide⟩ : Arc pentagonFlowNetwork.digraph) ≤
            _ at h
          rw [pentagonCapacity_apply] at h; exact h
        · have ha_le : PentagonN5.a ≤ cutBottleneckCap pentagonCapacity C
              (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) := by
            by_cases h2 : (2 : Fin 5) ∈ C.left
            · have he23 : (⟨(2, 3), by decide⟩ : Arc pentagonDigraph) ∈ C.arcSet :=
                STCut.mem_arcSet_iff.mpr ⟨h2, C.mem_right_iff_notMem_left.mpr h3⟩
              have h := le_cutBottleneckCap pentagonCapacity C
                (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) he23
              change pentagonCapacity (⟨(2, 3), show pentagonDigraph.Adj 2 3 by decide⟩ :
                Arc pentagonFlowNetwork.digraph) ≤ _ at h
              rw [pentagonCapacity_apply] at h; exact h
            · have he02 : (⟨(0, 2), by decide⟩ : Arc pentagonDigraph) ∈ C.arcSet :=
                STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h2⟩
              have h := le_cutBottleneckCap pentagonCapacity C
                (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) he02
              change pentagonCapacity (⟨(0, 2), show pentagonDigraph.Adj 0 2 by decide⟩ :
                Arc pentagonFlowNetwork.digraph) ≤ _ at h
              rw [pentagonCapacity_apply] at h; exact h
          have htop : (PentagonN5.top : PentagonN5) ≤ cutBottleneckCap pentagonCapacity C
              (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) := by
            rw [← PentagonN5.c_sup_a]; exact sup_le hc_le ha_le
          exact le_top.trans htop
      · have he01 : (⟨(0, 1), by decide⟩ : Arc pentagonDigraph) ∈ C.arcSet :=
          STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h1⟩
        have h := le_cutBottleneckCap pentagonCapacity C
          (pentagonFlowNetwork.cut_arcs_nonempty pentagonFlowNetwork_paths_nonempty C) he01
        change pentagonCapacity
          (⟨(0, 1), show pentagonDigraph.Adj 0 1 by decide⟩ : Arc pentagonFlowNetwork.digraph) ≤
          _ at h
        rw [pentagonCapacity_apply] at h; exact h
  exact ⟨hcard_arcs, hcard_paths, hmax, hmin, by rw [hmax, hmin]; exact PentagonN5.a_lt_b.ne⟩

/-- Underlying 3-vertex, 3-arc acyclic digraph (`s = 0, u = 1, t = 2`) with arcs `(0, 2)`,
`(0, 1)`, and `(1, 2)`. -/
def diamondDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

instance instDecidableRelDiamondDigraphAdj : DecidableRel diamondDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

/-- The 3-vertex, 3-arc flow network for the diamond lattice counterexample. -/
def diamondFlowNetwork : FlowNetwork (Fin 3) where
  digraph := diamondDigraph
  source := 0
  sink := 2
  isLoopless i := by fin_cases i <;> decide
  isAcyclic :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mpr
      ⟨Equiv.refl (Fin 3), by
        intro u v huv
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide⟩
  source_ne_sink := by decide
  isSource_source u hu := by fin_cases u <;> simp_all [diamondDigraph]
  isSink_sink w hw := by fin_cases w <;> simp_all [diamondDigraph]
  forall_other_reachable v hvs hvt := by
    fin_cases v
    · exact absurd rfl hvs
    · exact ⟨ReflTransGen.single (by decide), ReflTransGen.single (by decide)⟩
    · exact absurd rfl hvt

/-- The `DiamondM3`-valued edge capacities on `diamondFlowNetwork`. -/
def diamondCapacity (e : Arc diamondFlowNetwork.digraph) : DiamondM3 :=
  if e.1 = (0, 2) then .a
  else if e.1 = (0, 1) then .b
  else .c

lemma diamondCapacity_def :
    diamondCapacity = fun e : Arc diamondFlowNetwork.digraph ↦
      if e.1 = (0, 2) then .a else if e.1 = (0, 1) then .b else .c := by
  rfl

@[simp]
theorem diamondCapacity_apply (e : Arc diamondFlowNetwork.digraph) :
    diamondCapacity e =
      if e.1 = (0, 2) then .a else if e.1 = (0, 1) then .b else .c := by
  rfl

private def diamondWalk₁ : ArrowWalk diamondDigraph.AdjHom 0 2 :=
  (ArrowWalk.nil (Q := diamondDigraph.AdjHom) (0 : Fin 3)).cons ⟨by decide⟩

private def diamondWalk₂ : ArrowWalk diamondDigraph.AdjHom 0 2 :=
  ((ArrowWalk.nil (Q := diamondDigraph.AdjHom) (0 : Fin 3)).cons (x := 1) ⟨by decide⟩).cons
    ⟨by decide⟩

private def diamondPath₁ : STPath diamondDigraph 0 2 :=
  ⟨diamondWalk₁, diamondFlowNetwork.isPath_of_arrowWalk diamondWalk₁⟩

private def diamondPath₂ : STPath diamondDigraph 0 2 :=
  ⟨diamondWalk₂, diamondFlowNetwork.isPath_of_arrowWalk diamondWalk₂⟩

private lemma diamond_walk_eq_zero {u : Fin 3} (p : ArrowWalk diamondDigraph.AdjHom 0 u)
    (hu : u = 0) :
    p = hu ▸ (ArrowWalk.nil (0 : Fin 3) : ArrowWalk diamondDigraph.AdjHom 0 0) := by
  subst hu
  cases p with
  | nil => rfl
  | @cons w _ p' e =>
    exfalso
    have hadj := e.1
    fin_cases w <;> simp_all [diamondDigraph]

private lemma diamond_stPath_eq (P : STPath diamondDigraph 0 2) :
    P = diamondPath₁ ∨ P = diamondPath₂ := by
  rcases P with ⟨p, hp⟩
  cases p with
  | @cons u₁ _ p₁ e₁ =>
    have hadj₁ := e₁.1
    fin_cases u₁ <;> simp [diamondDigraph] at hadj₁
    · obtain rfl := diamond_walk_eq_zero p₁ rfl
      left
      ext1
      rfl
    · cases p₁ with
      | @cons u₀ _ p₀ e₀ =>
        have hadj₀ := e₀.1
        fin_cases u₀ <;> simp [diamondDigraph] at hadj₀
        obtain rfl := diamond_walk_eq_zero p₀ rfl
        right
        ext1
        rfl

private lemma diamondPath₁_bottleneck :
    pathBottleneck diamondCapacity diamondFlowNetwork.source_ne_sink diamondPath₁ = .a := by
  let P₁ : STPath diamondFlowNetwork.digraph
      diamondFlowNetwork.source diamondFlowNetwork.sink := diamondPath₁
  let e02 : Arc diamondFlowNetwork.digraph := (⟨(0, 2), by decide⟩ : Arc diamondDigraph)
  have harcs0 : diamondPath₁.arcs = {⟨(0, 2), by decide⟩} := by
    ext ⟨⟨u, v⟩, huv⟩
    simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, diamondPath₁, diamondWalk₁,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton,
      Sigma.mk.injEq, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩; cases h; simp
    · rintro ⟨rfl, rfl⟩; simp
  have harcs : P₁.arcs = {e02} := harcs0
  change pathBottleneck diamondCapacity diamondFlowNetwork.source_ne_sink P₁ = .a
  rw [pathBottleneck_def]
  refine le_antisymm ?_ ?_
  · have h02 : e02 ∈ P₁.arcs := by rw [harcs]; simp
    refine (Finset.inf'_le _ h02).trans ?_
    rw [diamondCapacity_apply]; dsimp only [e02]; simp
  · rw [Finset.le_inf'_iff]
    intro e he
    rw [harcs, Finset.mem_singleton] at he
    subst he
    rw [diamondCapacity_apply]; dsimp only [e02]; simp

private lemma diamondPath₂_bottleneck :
    pathBottleneck diamondCapacity diamondFlowNetwork.source_ne_sink diamondPath₂ = .bot := by
  let P₂ : STPath diamondFlowNetwork.digraph
      diamondFlowNetwork.source diamondFlowNetwork.sink := diamondPath₂
  let e01 : Arc diamondFlowNetwork.digraph := (⟨(0, 1), by decide⟩ : Arc diamondDigraph)
  let e12 : Arc diamondFlowNetwork.digraph := (⟨(1, 2), by decide⟩ : Arc diamondDigraph)
  have harcs0 : diamondPath₂.arcs = {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩} := by
    ext ⟨⟨u, v⟩, huv⟩
    simp only [STPath.mem_arcs_iff, STPath.mem_arcSet_iff, diamondPath₂, diamondWalk₂,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.singleton_append,
      List.mem_cons, Sigma.mk.injEq, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have harcs : P₂.arcs = {e01, e12} := harcs0
  change pathBottleneck diamondCapacity diamondFlowNetwork.source_ne_sink P₂ = .bot
  rw [pathBottleneck_def]
  refine le_antisymm ?_ bot_le
  have h01 : e01 ∈ P₂.arcs := by rw [harcs]; simp
  have h12 : e12 ∈ P₂.arcs := by rw [harcs]; simp
  calc
    P₂.arcs.inf' _ diamondCapacity ≤ diamondCapacity e01 ⊓ diamondCapacity e12 :=
      le_inf (Finset.inf'_le _ h01) (Finset.inf'_le _ h12)
    _ = DiamondM3.b ⊓ DiamondM3.c := by
      rw [diamondCapacity_apply, diamondCapacity_apply]; dsimp only [e01, e12]; simp
    _ = .bot := by decide

/-- The 3-vertex diamond flow network has at least one $s$-$t$ path. -/
theorem diamondFlowNetwork_paths_nonempty : diamondFlowNetwork.paths.Nonempty :=
  ⟨diamondPath₁, diamondFlowNetwork.mem_paths diamondPath₁⟩

/-- **Diamond Lattice Counterexample**: on the 3-vertex, 3-arc network `diamondFlowNetwork` with
capacities in the modular non-distributive lattice `DiamondM3`, `maxPathBottleneck = .a` while
`minCutBottleneckCap = .top`, refuting bottleneck duality even in modular lattices. -/
theorem diamond_bottleneck_duality_fails :
    (arcFinset diamondFlowNetwork.digraph).card = 3 ∧
      maxPathBottleneck diamondFlowNetwork diamondFlowNetwork_paths_nonempty diamondCapacity = .a ∧
      minCutBottleneckCap diamondFlowNetwork diamondFlowNetwork_paths_nonempty diamondCapacity =
        .top ∧
      maxPathBottleneck diamondFlowNetwork diamondFlowNetwork_paths_nonempty diamondCapacity ≠
      minCutBottleneckCap diamondFlowNetwork diamondFlowNetwork_paths_nonempty diamondCapacity := by
  have hcard_arcs : (arcFinset diamondFlowNetwork.digraph).card = 3 := by
    change (arcFinset diamondDigraph).card = 3
    have huniv : arcFinset diamondDigraph = Finset.univ :=
      Finset.ext fun e ↦ by simp
    rw [huniv, Finset.card_univ]
    decide
  have hmax :
      maxPathBottleneck diamondFlowNetwork diamondFlowNetwork_paths_nonempty diamondCapacity =
        .a := by
    refine le_antisymm ?_ ?_
    · rw [maxPathBottleneck_le_iff]
      intro P
      rcases diamond_stPath_eq P with rfl | rfl
      · rw [diamondPath₁_bottleneck]
      · rw [diamondPath₂_bottleneck]; exact bot_le
    · exact diamondPath₁_bottleneck ▸
        pathBottleneck_le_maxPathBottleneck _ diamondFlowNetwork_paths_nonempty _ diamondPath₁
  have hmin :
      minCutBottleneckCap diamondFlowNetwork diamondFlowNetwork_paths_nonempty diamondCapacity =
        .top := by
    refine le_antisymm le_top ?_
    rw [le_minCutBottleneckCap_iff]
    intro C
    have he02 : (⟨(0, 2), by decide⟩ : Arc diamondDigraph) ∈ C.arcSet :=
      STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
    have ha_le : DiamondM3.a ≤ cutBottleneckCap diamondCapacity C
        (diamondFlowNetwork.cut_arcs_nonempty diamondFlowNetwork_paths_nonempty C) := by
      have h := le_cutBottleneckCap diamondCapacity C
        (diamondFlowNetwork.cut_arcs_nonempty diamondFlowNetwork_paths_nonempty C) he02
      let a02 : Arc diamondFlowNetwork.digraph := ⟨(0, 2), show diamondDigraph.Adj 0 2 by decide⟩
      change diamondCapacity a02 ≤ _ at h
      rw [diamondCapacity_apply] at h
      exact h
    by_cases h1 : (1 : Fin 3) ∈ C.left
    · have he12 : (⟨(1, 2), by decide⟩ : Arc diamondDigraph) ∈ C.arcSet :=
        STCut.mem_arcSet_iff.mpr ⟨h1, C.mem_right_iff_notMem_left.mpr C.sink_notMem_left⟩
      have hc_le : DiamondM3.c ≤ cutBottleneckCap diamondCapacity C
          (diamondFlowNetwork.cut_arcs_nonempty diamondFlowNetwork_paths_nonempty C) := by
        have h := le_cutBottleneckCap diamondCapacity C
          (diamondFlowNetwork.cut_arcs_nonempty diamondFlowNetwork_paths_nonempty C) he12
        let a12 : Arc diamondFlowNetwork.digraph :=
          ⟨(1, 2), show diamondDigraph.Adj 1 2 by decide⟩
        change diamondCapacity a12 ≤ _ at h
        rw [diamondCapacity_apply] at h
        exact h
      have htop : (DiamondM3.top : DiamondM3) = DiamondM3.a ⊔ .c := by decide
      rw [htop]
      exact sup_le ha_le hc_le
    · have he01 : (⟨(0, 1), by decide⟩ : Arc diamondDigraph) ∈ C.arcSet :=
        STCut.mem_arcSet_iff.mpr ⟨C.source_mem, C.mem_right_iff_notMem_left.mpr h1⟩
      have hb_le : DiamondM3.b ≤ cutBottleneckCap diamondCapacity C
          (diamondFlowNetwork.cut_arcs_nonempty diamondFlowNetwork_paths_nonempty C) := by
        have h := le_cutBottleneckCap diamondCapacity C
          (diamondFlowNetwork.cut_arcs_nonempty diamondFlowNetwork_paths_nonempty C) he01
        let a01 : Arc diamondFlowNetwork.digraph :=
          ⟨(0, 1), show diamondDigraph.Adj 0 1 by decide⟩
        change diamondCapacity a01 ≤ _ at h
        rw [diamondCapacity_apply] at h
        exact h
      have htop : (DiamondM3.top : DiamondM3) = DiamondM3.a ⊔ .b := by decide
      rw [htop]
      exact sup_le ha_le hb_le
  exact ⟨hcard_arcs, hmax, hmin, by rw [hmax, hmin]; decide⟩

private lemma latticeHom_comp_orderIso_symm_map_maxPathBottleneck {V M L : Type*} [Finite V]
    [Lattice M] [Lattice L] (K : Sublattice L) (e : K ≃o M)
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → M) :
    (e.symm (maxPathBottleneck N hP c) : L) =
      maxPathBottleneck N hP (fun a ↦ (e.symm (c a) : L)) := by
  let φ : M → L := fun x ↦ (e.symm x : L)
  have hφ_sup : ∀ x y : M, φ (x ⊔ y) = φ x ⊔ φ y := fun x y ↦ by
    dsimp [φ]
    rw [e.symm.map_sup, Sublattice.coe_sup]
  have hφ_inf : ∀ x y : M, φ (x ⊓ y) = φ x ⊓ φ y := fun x y ↦ by
    dsimp [φ]
    rw [e.symm.map_inf, Sublattice.coe_inf]
  change φ (maxPathBottleneck N hP c) = maxPathBottleneck N hP (φ ∘ c)
  rw [maxPathBottleneck_def, maxPathBottleneck_def, Finset.apply_sup'_eq_sup'_comp hP φ hφ_sup]
  refine Finset.sup'_congr hP rfl fun P _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [pathBottleneck_def, pathBottleneck_def, Finset.apply_inf'_eq_inf'_comp _ φ hφ_inf]

private lemma latticeHom_comp_orderIso_symm_map_minCutBottleneckCap {V M L : Type*} [Finite V]
    [Lattice M] [Lattice L] (K : Sublattice L) (e : K ≃o M)
    (N : FlowNetwork V) (hP : N.paths.Nonempty) (c : Arc N.digraph → M) :
    (e.symm (minCutBottleneckCap N hP c) : L) =
      minCutBottleneckCap N hP (fun a ↦ (e.symm (c a) : L)) := by
  let φ : M → L := fun x ↦ (e.symm x : L)
  have hφ_sup : ∀ x y : M, φ (x ⊔ y) = φ x ⊔ φ y := fun x y ↦ by
    dsimp [φ]
    rw [e.symm.map_sup, Sublattice.coe_sup]
  have hφ_inf : ∀ x y : M, φ (x ⊓ y) = φ x ⊓ φ y := fun x y ↦ by
    dsimp [φ]
    rw [e.symm.map_inf, Sublattice.coe_inf]
  change φ (minCutBottleneckCap N hP c) = minCutBottleneckCap N hP (φ ∘ c)
  rw [minCutBottleneckCap_def, minCutBottleneckCap_def,
    Finset.apply_inf'_eq_inf'_comp N.cuts_nonempty.attach φ hφ_inf]
  refine Finset.inf'_congr N.cuts_nonempty.attach rfl fun C _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [cutBottleneckCap_def, cutBottleneckCap_def, Finset.apply_sup'_eq_sup'_comp _ φ hφ_sup]

/-- **Distributivity Characterization by Bottleneck Duality**: for any lattice `L`, lattice
bottleneck duality holds for all finite flow networks on `Fin n` with capacities valued in `L` if
and only if `L` is distributive. -/
theorem bottleneck_duality_forall_iff_isDistribLattice {L : Type*} [Lattice L] :
    IsDistribLattice L ↔
      ∀ (n : ℕ) (N : FlowNetwork (Fin n)) (hP : N.paths.Nonempty) (c : Arc N.digraph → L),
        maxPathBottleneck N hP c = minCutBottleneckCap N hP c := by
  refine ⟨fun hdist _ N hP c ↦ lattice_bottleneck_duality_of_isDistribLattice N hP c, fun hall ↦ ?_⟩
  by_contra hndist
  rcases not_isDistribLattice_iff_exists_sublattice_pentagonN5_or_modularM.mp hndist with
    ⟨K, ⟨e⟩⟩ | ⟨K, ⟨e⟩⟩
  · have heq := hall 5 pentagonFlowNetwork pentagonFlowNetwork_paths_nonempty
      (fun a ↦ (e.symm (pentagonCapacity a) : L))
    rw [← latticeHom_comp_orderIso_symm_map_maxPathBottleneck K e pentagonFlowNetwork
          pentagonFlowNetwork_paths_nonempty pentagonCapacity,
        ← latticeHom_comp_orderIso_symm_map_minCutBottleneckCap K e pentagonFlowNetwork
          pentagonFlowNetwork_paths_nonempty pentagonCapacity] at heq
    have hinj : PentagonN5.a = .b := by
      have h1 := e.symm.injective (Subtype.ext heq)
      have ⟨_, _, hmax, hmin, _⟩ := pentagon_bottleneck_duality_fails
      rwa [hmax, hmin] at h1
    exact PentagonN5.a_lt_b.ne hinj
  · let e' : K ≃o DiamondM3 := e.trans DiamondM3.orderIsoModularMFinThree.symm
    have heq := hall 3 diamondFlowNetwork diamondFlowNetwork_paths_nonempty
      (fun a ↦ (e'.symm (diamondCapacity a) : L))
    rw [← latticeHom_comp_orderIso_symm_map_maxPathBottleneck K e' diamondFlowNetwork
          diamondFlowNetwork_paths_nonempty diamondCapacity,
        ← latticeHom_comp_orderIso_symm_map_minCutBottleneckCap K e' diamondFlowNetwork
          diamondFlowNetwork_paths_nonempty diamondCapacity] at heq
    have hinj : DiamondM3.a = .top := by
      have h1 := e'.symm.injective (Subtype.ext heq)
      have ⟨_, hmax, hmin, _⟩ := diamond_bottleneck_duality_fails
      rwa [hmax, hmin] at h1
    nomatch hinj

private def uliftDigraph.{v, w} {V : Type w} (D : Digraph V) : Digraph (ULift.{v, w} V) where
  Adj x y := D.Adj x.down y.down

private def arcDown.{v, w} {V : Type w} {D : Digraph V} (e : Arc (uliftDigraph.{v, w} D)) :
    Arc D :=
  ⟨(e.1.1.down, e.1.2.down), e.2⟩

private lemma transGen_ulift_down.{v, w} {V : Type w} {D : Digraph V} {x y : ULift.{v, w} V}
    (h : TransGen (uliftDigraph.{v, w} D).Adj x y) : TransGen D.Adj x.down y.down := by
  induction h with
  | single hxy => exact .single hxy
  | tail _ hyz ih => exact .tail ih hyz

private lemma reflTransGen_ulift_up.{v, w} {V : Type w} {D : Digraph V} {a b : V}
    (h : ReflTransGen D.Adj a b) :
    ReflTransGen (uliftDigraph.{v, w} D).Adj (ULift.up a) (ULift.up b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih hbc

private def flowNetworkULift.{v, w} {V : Type w} [Finite V] (N : FlowNetwork V) :
    FlowNetwork (ULift.{v, w} V) where
  digraph := uliftDigraph.{v, w} N.digraph
  source := ULift.up N.source
  sink := ULift.up N.sink
  isLoopless x := N.isLoopless x.down
  isAcyclic := Digraph.isAcyclic_iff.mpr fun x hx ↦
    Digraph.isAcyclic_iff.mp N.isAcyclic x.down (transGen_ulift_down hx)
  source_ne_sink h := N.source_ne_sink (congrArg ULift.down h)
  isSource_source u hu := N.isSource_source u.down hu
  isSink_sink w hw := N.isSink_sink w.down hw
  forall_other_reachable x hxs hxt := by
    have hs : x.down ≠ N.source := fun h ↦ hxs (by rcases x with ⟨x⟩; exact h ▸ rfl)
    have ht : x.down ≠ N.sink := fun h ↦ hxt (by rcases x with ⟨x⟩; exact h ▸ rfl)
    obtain ⟨h1, h2⟩ := N.forall_other_reachable x.down hs ht
    have hxup : ULift.up x.down = x := by cases x; rfl
    exact ⟨hxup ▸ reflTransGen_ulift_up h1, hxup ▸ reflTransGen_ulift_up h2⟩

private lemma flowNetworkULift_source.{v, w} {V : Type w} [Finite V] (N : FlowNetwork V) :
    (flowNetworkULift.{v, w} N).source = ULift.up N.source := rfl

private lemma flowNetworkULift_sink.{v, w} {V : Type w} [Finite V] (N : FlowNetwork V) :
    (flowNetworkULift.{v, w} N).sink = ULift.up N.sink := rfl

private def uliftWalk.{v, w} {V : Type w} {D : Digraph V} :
    ∀ {a b : V}, ArrowWalk D.AdjHom a b →
      ArrowWalk (uliftDigraph.{v, w} D).AdjHom (ULift.up a) (ULift.up b)
  | _, _, .nil _ => .nil _
  | _, _, .cons p e => (uliftWalk p).cons ⟨e.1⟩

private lemma mem_arrows_uliftWalk_iff.{v, w} {V : Type w} {D : Digraph V} :
    ∀ {a b : V} (p : ArrowWalk D.AdjHom a b) (u x : ULift.{v, w} V)
      (h : (uliftDigraph.{v, w} D).Adj u x),
      (⟨u, x, ⟨h⟩⟩ : Σ y z, (uliftDigraph.{v, w} D).AdjHom y z) ∈ (uliftWalk p).arrows ↔
        (⟨u.down, x.down, ⟨h⟩⟩ : Σ y z, D.AdjHom y z) ∈ p.arrows
  | _, _, .nil _, _, _, _ => by simp [uliftWalk]
  | _, _, .cons p e, u, x, h => by
    rw [uliftWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton,
      ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton,
      mem_arrows_uliftWalk_iff p u x h]
    constructor
    · rintro (hmem | hEq)
      · exact Or.inl hmem
      · cases hEq; exact Or.inr rfl
    · rintro (hmem | hEq)
      · exact Or.inl hmem
      · obtain ⟨hc, htail⟩ := Sigma.mk.inj_iff.mp hEq
        rcases u with ⟨u⟩; rcases x with ⟨x⟩; dsimp at hc; subst hc
        obtain ⟨hd, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq htail)
        subst hd
        exact Or.inr rfl

private def unliftWalk.{v, w} {V : Type w} {D : Digraph V} :
    ∀ {x y : ULift.{v, w} V}, ArrowWalk (uliftDigraph.{v, w} D).AdjHom x y →
      ArrowWalk D.AdjHom x.down y.down
  | _, _, .nil _ => .nil _
  | _, _, .cons p e => (unliftWalk p).cons ⟨e.1⟩

private lemma mem_arrows_unliftWalk_iff.{v, w} {V : Type w} {D : Digraph V} :
    ∀ {x y : ULift.{v, w} V} (p : ArrowWalk (uliftDigraph.{v, w} D).AdjHom x y)
      (u' v' : V) (h : D.Adj u' v'),
      (⟨u', v', ⟨h⟩⟩ : Σ a b, D.AdjHom a b) ∈ (unliftWalk p).arrows ↔
        (⟨ULift.up u', ULift.up v', ⟨h⟩⟩ : Σ a b, (uliftDigraph.{v, w} D).AdjHom a b) ∈
          p.arrows
  | _, _, .nil _, _, _, _ => by simp [unliftWalk]
  | _, _, .cons p e, u', v', h => by
    rw [unliftWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton,
      ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton,
      mem_arrows_unliftWalk_iff p u' v' h]
    constructor
    · rintro (hmem | hEq)
      · exact Or.inl hmem
      · cases hEq; exact Or.inr rfl
    · rintro (hmem | hEq)
      · exact Or.inl hmem
      · obtain ⟨hc, htail⟩ := Sigma.mk.inj_iff.mp hEq
        have hc' : u' = _ := congrArg ULift.down hc
        subst hc'
        obtain ⟨hd, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq htail)
        have hd' : v' = _ := congrArg ULift.down hd
        subst hd'
        exact Or.inr rfl

private lemma flowNetworkULift_maxPathBottleneck.{v, w, u} {V : Type w} {L : Type u}
    [Finite V] [Lattice L] (N : FlowNetwork V) (hP : N.paths.Nonempty)
    (hP' : (flowNetworkULift.{v, w} N).paths.Nonempty) (c : Arc N.digraph → L) :
    maxPathBottleneck (flowNetworkULift.{v, w} N) hP'
        (fun e : Arc (flowNetworkULift.{v, w} N).digraph ↦ c (arcDown e)) =
      maxPathBottleneck N hP c := by
  let c' : Arc (flowNetworkULift.{v, w} N).digraph → L := fun e ↦ c (arcDown e)
  refine le_antisymm (maxPathBottleneck_le_iff.mpr fun P' ↦ ?_)
    (maxPathBottleneck_le_iff.mpr fun P ↦ ?_)
  · let P : STPath N.digraph N.source N.sink :=
      ⟨unliftWalk.{v, w} P'.1, N.isPath_of_arrowWalk (unliftWalk.{v, w} P'.1)⟩
    refine le_trans (le_pathBottleneck_iff.mpr fun e heP ↦ ?_)
      (pathBottleneck_le_maxPathBottleneck N hP c P)
    let e' : Arc (flowNetworkULift.{v, w} N).digraph := ⟨(ULift.up e.1.1, ULift.up e.1.2), e.2⟩
    have heP' : e' ∈ P'.arcSet := by
      rw [STPath.mem_arcSet_iff]
      rw [STPath.mem_arcSet_iff] at heP
      exact (mem_arrows_unliftWalk_iff.{v, w} P'.1 e.1.1 e.1.2 e.2).mp heP
    exact pathBottleneck_le c' (flowNetworkULift.{v, w} N).source_ne_sink P' heP'
  · let P' : STPath (flowNetworkULift.{v, w} N).digraph (flowNetworkULift.{v, w} N).source
        (flowNetworkULift.{v, w} N).sink :=
      ⟨uliftWalk.{v, w} P.1, (flowNetworkULift.{v, w} N).isPath_of_arrowWalk (uliftWalk.{v, w} P.1)⟩
    refine le_trans (le_pathBottleneck_iff.mpr fun e' heP' ↦ ?_)
      (pathBottleneck_le_maxPathBottleneck (flowNetworkULift.{v, w} N) hP' c' P')
    rw [STPath.mem_arcSet_iff] at heP'
    have harc : arcDown.{v, w} e' ∈ P.arcSet := by
      rw [STPath.mem_arcSet_iff]
      exact (mem_arrows_uliftWalk_iff.{v, w} P.1 e'.1.1 e'.1.2 e'.2).mp heP'
    exact pathBottleneck_le c N.source_ne_sink P harc

private lemma flowNetworkULift_minCutBottleneckCap.{v, w, u} {V : Type w} {L : Type u}
    [Finite V] [Lattice L] (N : FlowNetwork V) (hP : N.paths.Nonempty)
    (hP' : (flowNetworkULift.{v, w} N).paths.Nonempty) (c : Arc N.digraph → L) :
    minCutBottleneckCap (flowNetworkULift.{v, w} N) hP'
        (fun e : Arc (flowNetworkULift.{v, w} N).digraph ↦ c (arcDown e)) =
      minCutBottleneckCap N hP c := by
  let c' : Arc (flowNetworkULift.{v, w} N).digraph → L := fun e ↦ c (arcDown e)
  refine le_antisymm (le_minCutBottleneckCap_iff.mpr fun C ↦ ?_)
    (le_minCutBottleneckCap_iff.mpr fun C' ↦ ?_)
  · let C' : STCut (flowNetworkULift.{v, w} N).digraph (flowNetworkULift.{v, w} N).source
        (flowNetworkULift.{v, w} N).sink :=
      ⟨ULift.down ⁻¹' C.left, ULift.down ⁻¹' C.right,
        flowNetworkULift_source N ▸ C.source_mem, flowNetworkULift_sink N ▸ C.sink_mem,
        C.disjoint.preimage ULift.down,
        by rw [← Set.preimage_union, C.union_eq_univ, Set.preimage_univ]⟩
    refine le_trans (minCutBottleneckCap_le_cutBottleneckCap (flowNetworkULift.{v, w} N) hP' c' C')
      (cutBottleneckCap_le_iff.mpr fun e' heC' ↦ ?_)
    rw [STCut.mem_arcSet_iff] at heC'
    have harc : arcDown.{v, w} e' ∈ C.arcSet := STCut.mem_arcSet_iff.mpr ⟨heC'.1, heC'.2⟩
    exact le_cutBottleneckCap c C (N.cut_arcs_nonempty hP C) harc
  · let C : STCut N.digraph N.source N.sink :=
      ⟨ULift.up ⁻¹' C'.left, ULift.up ⁻¹' C'.right,
        by exact C'.source_mem, by exact C'.sink_mem,
        C'.disjoint.preimage ULift.up,
        by rw [← Set.preimage_union, C'.union_eq_univ, Set.preimage_univ]⟩
    refine le_trans (minCutBottleneckCap_le_cutBottleneckCap N hP c C)
      (cutBottleneckCap_le_iff.mpr fun e heC ↦ ?_)
    rw [STCut.mem_arcSet_iff] at heC
    let e' : Arc (flowNetworkULift.{v, w} N).digraph := ⟨(ULift.up e.1.1, ULift.up e.1.2), e.2⟩
    have harc : e' ∈ C'.arcSet := STCut.mem_arcSet_iff.mpr ⟨heC.1, heC.2⟩
    exact le_cutBottleneckCap c' C' ((flowNetworkULift.{v, w} N).cut_arcs_nonempty hP' C') harc

/-- Finite-vertex-type formulation of `bottleneck_duality_forall_iff_isDistribLattice` quantified
over all finite vertex types `V : Type v` in an arbitrary universe `v`. -/
theorem bottleneck_duality_forall_finite_iff_isDistribLattice.{u, v} {L : Type u} [Lattice L] :
    IsDistribLattice L ↔
      ∀ (V : Type v) [Finite V] (N : FlowNetwork V) (hP : N.paths.Nonempty)
        (c : Arc N.digraph → L),
        maxPathBottleneck N hP c = minCutBottleneckCap N hP c := by
  refine ⟨fun hdist _ _ N hP c ↦ lattice_bottleneck_duality_of_isDistribLattice N hP c,
    fun hall ↦ ?_⟩
  refine bottleneck_duality_forall_iff_isDistribLattice.mpr fun n N hP c ↦ ?_
  let N' := flowNetworkULift.{v, 0} N
  have hP' : N'.paths.Nonempty := by
    obtain ⟨P, _⟩ := hP
    exact ⟨⟨uliftWalk.{v, 0} P.1, N'.isPath_of_arrowWalk (uliftWalk.{v, 0} P.1)⟩, N'.mem_paths _⟩
  have heq := hall (ULift.{v, 0} (Fin n)) N' hP' (fun e ↦ c (arcDown.{v, 0} e))
  rwa [flowNetworkULift_maxPathBottleneck.{v, 0, u} N hP hP' c,
    flowNetworkULift_minCutBottleneckCap.{v, 0, u} N hP hP' c] at heq

end CounterexamplesAndCharacterization

end Papers.arxiv_2410_00315
end
