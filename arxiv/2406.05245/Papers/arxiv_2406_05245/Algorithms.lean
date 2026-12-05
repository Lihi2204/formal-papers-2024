module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Giannetti, "Games on Graphs: A
   Time-Efficient Algorithm for Solving Finite Reachability and Safety Games", arXiv:2406.05245,
   https://arxiv.org/abs/2406.05245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2406_05245.Defs
public import Papers.arxiv_2406_05245.Determinacy
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.SymmDiff

/-!
# Algorithmic Formulations, Optimizations, and the Multiple-Perspective Algorithm

This module formalizes Sections 2 and 3 and the Appendix pseudocode of Christian Giannetti,
*"Games on Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games"*
(`arXiv:2406.05245`, `main.tex:251-365`, `main.tex:546-753`):

- **Reachability formulation (`Form1`) & Transpose Graph Optimization (`TGO`)**
  (`main.tex:252-260`, `282-313`, `660-681`): `reachComp`, `safetyCompForm1`, `forceReachForm1`,
  `transposeNbrs` (`N_{Gᵀ}`), `naiveForceReach`, `forceReachTGO`, and `forceSafeTGO`, with
  unconditional equivalence for the reachability component and deadlock-free equivalence for the
  safety component.
- **Processed List Optimization** (`main.tex:349-356`, `640-654`): order-independent stateful
  implementation `forceSafeBackwardProcessed` proving both exact output equivalence and that no
  candidate vertex in `V_S` is checked more than once (`Nodup` check trace).
- **Current Set Optimization** (`main.tex:331-348`, `630-637`): invariant `CurrentSetInv` proving
  that restricting reachability-player predecessor scans to the previous iteration's newly forced
  set yields the exact same attractor sequence.
- **Exact Forward–Backward Step Duality** (`main.tex:365`, `579-627`): `stepForward` (with
  footnote 8's isolated-safe-node clause) and `stepBackward` are exact De Morgan duals on every
  finite game graph, even with dead ends.
- **Termination, Mutual Equivalence, and Correctness of all four algorithms**:
  `naivePurelyForward` (`main.tex:263-276`), `naivePurelyBackward` (`main.tex:370`),
  `improvedPurelyBackward` (`ReachGame`, `main.tex:682-749`), and `multiplePerspective`
  (`OptAlgo`, `main.tex:547-594`), including the cardinality fixpoint criterion (footnote 7,
  `main.tex:596`), heuristic-independence (`main.tex:365`), and the **Single-Switch Theorem**
  for the monotone threshold heuristic (footnote on `main.tex:389`).
-/

public section

namespace Papers.arxiv_2406_05245

/-! ### Finite Neighborhoods, `Form1`, and Transpose Graph Optimization (`TGO`) -/

section FiniteNbrs

variable {V : Type*} [Fintype V]

/-- Finite set of outgoing neighbors `E⁺(v)` of `v` in `G`. -/
@[expose]
public def GameGraph.succFinset (G : GameGraph V) [DecidableRel G.graph.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun w ↦ G.graph.Adj v w)

/-- Membership in `G.succFinset v`. -/
@[simp]
theorem GameGraph.mem_succFinset (G : GameGraph V) [DecidableRel G.graph.Adj] {v w : V} :
    w ∈ G.succFinset v ↔ G.graph.Adj v w := by
  simp [GameGraph.succFinset]

/-- Finite set of incoming neighbors `E⁻(v)` of `v` in `G`. -/
@[expose]
public def GameGraph.predFinset (G : GameGraph V) [DecidableRel G.graph.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ G.graph.Adj u v)

/-- Membership in `G.predFinset v`. -/
@[simp]
theorem GameGraph.mem_predFinset (G : GameGraph V) [DecidableRel G.graph.Adj] {v u : V} :
    u ∈ G.predFinset v ↔ G.graph.Adj u v := by
  simp [GameGraph.predFinset]

/-- Local decidable adjacency instance on the transpose graph `G.transpose`. -/
local instance instDecidableRelTranspose (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.transpose.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj v u))

/-- Local decidable adjacency instance on `G.swapPlayers`. -/
local instance instDecidableRelSwapPlayers (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.swapPlayers.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj u v))

/-- Successors in `Gᵀ` coincide with predecessors in `G`. -/
@[simp]
theorem GameGraph.transpose_succFinset (G : GameGraph V) [DecidableRel G.graph.Adj] (v : V) :
    G.transpose.succFinset v = G.predFinset v := by
  ext u
  simp

/-- Swapping players preserves finite outgoing neighbor sets. -/
@[simp]
theorem GameGraph.swapPlayers_succFinset (G : GameGraph V) [DecidableRel G.graph.Adj] (v : V) :
    G.swapPlayers.succFinset v = G.succFinset v := by
  ext u
  simp

end FiniteNbrs

section Form1AndTGO

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local decidable adjacency instance on `G.transpose` for `Form1AndTGO`. -/
local instance instDecidableRelTransposeForm1 (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.transpose.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj v u))

/-- The transpose neighborhood `N_{Gᵀ}(X) = ⋃_{x ∈ X} Neighbors(Gᵀ, x)` of a vertex set `X`:
all nodes reachable from `X` via a single edge in `Gᵀ` (`main.tex:289-293`). -/
@[expose]
public def transposeNbrs (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) : Finset V :=
  X.biUnion (fun x ↦ G.transpose.succFinset x)

/-- `v ∈ N_{Gᵀ}(X)` iff `v` has an edge in `G` to some `x ∈ X` (`main.tex:293`). -/
theorem mem_transposeNbrs (G : GameGraph V) [DecidableRel G.graph.Adj] {X : Finset V} {v : V} :
    v ∈ transposeNbrs G X ↔ ∃ x ∈ X, G.graph.Adj v x := by
  simp [transposeNbrs]

/-- `Reach_comp(X) = {v ∈ V_R | E⁺(v) ∩ X ≠ ∅}` from Equation (1) (`main.tex:255`),
with Player 0 as the reachability player `V_R`. -/
@[expose]
public def reachComp (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ G.owner v = .player0 ∧ (G.succFinset v ∩ X).Nonempty)

/-- `Safety_comp(X) = {v ∈ V_S | E⁺(v) ⊆ X}` from Equation (1) (`main.tex:256`),
with Player 1 as the safety player `V_S`. -/
@[expose]
public def safetyCompForm1 (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ G.owner v = .player1 ∧ G.succFinset v ⊆ X)

/-- `Force_R(X) = Reach_comp(X) ∪ Safety_comp(X)` from Equation (1) (`main.tex:257`). -/
@[expose]
public def forceReachForm1 (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) : Finset V :=
  reachComp G X ∪ safetyCompForm1 G X

/-- `forceReachForm1 G X` matches the mathematical controllable predecessor `G.cpre .player0 X`. -/
theorem coe_forceReachForm1 (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) :
    (forceReachForm1 G X : Set V) = G.cpre .player0 (X : Set V) := by
  ext v
  simp only [forceReachForm1, reachComp, safetyCompForm1, Finset.coe_union, Finset.coe_filter,
    Finset.mem_coe, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
    GameGraph.mem_cpre_iff, Player.other_player0, GameGraph.mem_succ]
  constructor
  · rintro (⟨h0, w, hw⟩ | ⟨h1, hsub⟩)
    · rw [Finset.mem_inter, GameGraph.mem_succFinset] at hw
      exact Or.inl ⟨h0, w, hw.1, hw.2⟩
    · refine Or.inr ⟨h1, fun w hw ↦ ?_⟩
      exact hsub ((GameGraph.mem_succFinset G).mpr hw)
  · rintro (⟨h0, w, hw, hwX⟩ | ⟨h1, hall⟩)
    · exact Or.inl ⟨h0, w, Finset.mem_inter.mpr ⟨(GameGraph.mem_succFinset G).mpr hw, hwX⟩⟩
    · refine Or.inr ⟨h1, fun w hw ↦ hall w ((GameGraph.mem_succFinset G).mp hw)⟩

/-- `NAIVE_FORCE_REACH(G, V_R, Q)` (`main.tex:660-681`): scans all `v ∈ V_R` and checks whether
some `u ∈ Q` appears in `E⁺(v)`. -/
@[expose]
public def naiveForceReach (G : GameGraph V) [DecidableRel G.graph.Adj] (Q : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ G.owner v = .player0 ∧ ∃ u ∈ Q, u ∈ G.succFinset v)

/-- `FORCE_REACH(Gᵀ, V_R, C)` using the transpose graph (`main.tex:299-304`, `main.tex:713-727`):
`{v ∈ N_{Gᵀ}(C) | v ∈ V_R}`. -/
@[expose]
public def forceReachTGO (G : GameGraph V) [DecidableRel G.graph.Adj] (C : Finset V) : Finset V :=
  (transposeNbrs G C).filter (fun v ↦ G.owner v = .player0)

/-- `FORCE_SAFE(G, Gᵀ, V_S, Q)` using the hybrid transpose + straight graph approach
(`main.tex:306-313`, `main.tex:729-747`): `{v ∈ N_{Gᵀ}(Q) | v ∈ V_S ∧ E⁺(v) ⊆ Q}`. -/
@[expose]
public def forceSafeTGO (G : GameGraph V) [DecidableRel G.graph.Adj] (Q : Finset V) : Finset V :=
  (transposeNbrs G Q).filter (fun v ↦ G.owner v = .player1 ∧ G.succFinset v ⊆ Q)

/-- Hybrid reachability force operator `FORCE_REACH(X) ∪ FORCE_SAFE(X)` (`main.tex:296-313`). -/
@[expose]
public def forceReachHybrid (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) :
    Finset V :=
  forceReachTGO G X ∪ forceSafeTGO G X

/-- `NAIVE_FORCE_REACH` equals `Reach_comp`. -/
theorem naiveForceReach_eq_reachComp (G : GameGraph V) [DecidableRel G.graph.Adj] (Q : Finset V) :
    naiveForceReach G Q = reachComp G Q := by
  ext v
  simp only [naiveForceReach, reachComp, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.Nonempty, Finset.mem_inter]
  tauto

/-- **Transpose Graph Optimization for `Reach_comp`** (`main.tex:299-304`, `main.tex:320`):
computing `Reach_comp(X)` via `Gᵀ` yields the exact same vertex set as the straight graph,
unconditionally on every finite game graph. -/
theorem forceReachTGO_eq_reachComp (G : GameGraph V) [DecidableRel G.graph.Adj] (X : Finset V) :
    forceReachTGO G X = reachComp G X := by
  ext v
  simp only [forceReachTGO, reachComp, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_transposeNbrs, Finset.Nonempty, Finset.mem_inter, GameGraph.mem_succFinset]
  tauto

/-- `FORCE_REACH` equals `NAIVE_FORCE_REACH` (`main.tex:358`, `main.tex:660-727`). -/
theorem forceReachTGO_eq_naiveForceReach (G : GameGraph V) [DecidableRel G.graph.Adj]
    (X : Finset V) :
    forceReachTGO G X = naiveForceReach G X := by
  rw [forceReachTGO_eq_reachComp, naiveForceReach_eq_reachComp]

/-- **Hybrid Transpose Graph Optimization for `Safety_comp`** (`main.tex:306-313`):
on every deadlock-free finite game graph, the hybrid `Gᵀ + G` condition `v ∈ N_{Gᵀ}(X) ∧ E⁺(v) ⊆ X`
coincides with Equation (1)'s `Safety_comp(X) = {v ∈ V_S | E⁺(v) ⊆ X}`. -/
theorem forceSafeTGO_eq_safetyCompForm1 (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (X : Finset V) :
    forceSafeTGO G X = safetyCompForm1 G X := by
  ext v
  simp only [forceSafeTGO, safetyCompForm1, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_transposeNbrs]
  constructor
  · rintro ⟨_, h1, hsub⟩
    exact ⟨h1, hsub⟩
  · rintro ⟨h1, hsub⟩
    obtain ⟨w, hw⟩ := hnd v
    exact ⟨⟨w, hsub ((GameGraph.mem_succFinset G).mpr hw), hw⟩, h1, hsub⟩

/-- On deadlock-free finite graphs, `forceReachHybrid` equals `forceReachForm1`. -/
theorem forceReachHybrid_eq_forceReachForm1 (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (X : Finset V) :
    forceReachHybrid G X = forceReachForm1 G X := by
  simp only [forceReachHybrid, forceReachForm1, forceReachTGO_eq_reachComp,
    forceSafeTGO_eq_safetyCompForm1 G hnd]

end Form1AndTGO

/-! ### Processed List Optimization (`main.tex:349-356`, `main.tex:640-654`) -/

section ProcessedListOptimization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local decidable adjacency instance on `G.transpose` for `ProcessedListOptimization`. -/
local instance instDecidableRelTransposeProc (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.transpose.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj v u))

/-- State of the `FORCE_SAFE_BACKWARD` processed-list loop (`main.tex:640-654`), tracking the
accumulated forced set `force`, the `processed` cache, and the chronological list `checked` of
candidate vertices on which the straight-graph subset test `E⁺(v) ⊆ Lose` was evaluated. -/
@[ext]
public structure ProcessedState (V : Type*) where
  /-- Accumulated safety-controlled vertices forced into `Lose`. -/
  force : Finset V
  /-- Vertices already examined (`Processed` in `main.tex:642`). -/
  processed : Finset V
  /-- Trace of vertices on which the straight-graph test `E⁺(v) ⊆ Lose` was executed. -/
  checked : List V

/-- Specification of `FORCE_SAFE_BACKWARD(G, Gᵀ, Lose)` (`main.tex:640-654`), in safety-game
convention (`V_S = V₀`, `V_R = V₁`). -/
@[expose]
public def forceSafeBackward (G : GameGraph V) [DecidableRel G.graph.Adj] (lose : Finset V) :
    Finset V :=
  (transposeNbrs G lose).filter (fun v ↦ G.owner v = .player0 ∧ v ∉ lose ∧ G.succFinset v ⊆ lose)

/-- Inner loop of `FORCE_SAFE_BACKWARD` scanning transpose neighbors `vs` of a losing vertex `u`
(`main.tex:644-651`). -/
@[expose]
public def forceSafeBackwardInner (G : GameGraph V) [DecidableRel G.graph.Adj] (lose : Finset V) :
    List V → ProcessedState V → ProcessedState V
  | [], st => st
  | v :: vs, st =>
    if v ∈ st.processed ∪ lose then
      forceSafeBackwardInner G lose vs st
    else
      let force' := if G.succFinset v ⊆ lose then insert v st.force else st.force
      let st' : ProcessedState V :=
        { force := force'
          processed := insert v st.processed
          checked := v :: st.checked }
      forceSafeBackwardInner G lose vs st'

/-- Outer loop of `FORCE_SAFE_BACKWARD` over an enumeration `loseOrder` of `lose`, using
`nbrOrder u` to enumerate `Neighbors(u, Gᵀ) ∩ V_S` (`main.tex:643-652`). -/
@[expose]
public def forceSafeBackwardOuter (G : GameGraph V) [DecidableRel G.graph.Adj] (lose : Finset V)
    (nbrOrder : V → List V) : List V → ProcessedState V → ProcessedState V
  | [], st => st
  | u :: us, st =>
    let st' := forceSafeBackwardInner G lose (nbrOrder u) st
    forceSafeBackwardOuter G lose nbrOrder us st'

/-- Full stateful implementation of `FORCE_SAFE_BACKWARD` with the `Processed` list optimization
(`main.tex:349-356`, `main.tex:640-654`). -/
@[expose]
public def forceSafeBackwardProcessed (G : GameGraph V) [DecidableRel G.graph.Adj]
    (lose : Finset V) (loseOrder : List V) (nbrOrder : V → List V) : ProcessedState V :=
  forceSafeBackwardOuter G lose nbrOrder loseOrder ⟨∅, ∅, []⟩

/-- Invariant of the processed-list loop. -/
private structure ProcInv (G : GameGraph V) [DecidableRel G.graph.Adj] (lose : Finset V)
    (st : ProcessedState V) : Prop where
  checked_nodup : st.checked.Nodup
  checked_mem_processed : ∀ v, v ∈ st.checked ↔ v ∈ st.processed
  processed_disj_lose : ∀ v ∈ st.processed, v ∉ lose
  processed_owner : ∀ v ∈ st.processed, G.owner v = .player0
  processed_nbr : ∀ v ∈ st.processed, v ∈ transposeNbrs G lose
  force_eq : ∀ v, v ∈ st.force ↔ v ∈ st.processed ∧ G.succFinset v ⊆ lose

private theorem forceSafeBackwardInner_spec (G : GameGraph V) [DecidableRel G.graph.Adj]
    (lose : Finset V) (vs : List V) (st : ProcessedState V)
    (hvs : ∀ v ∈ vs, G.owner v = .player0 ∧ v ∈ transposeNbrs G lose)
    (hinv : ProcInv G lose st) :
    let res := forceSafeBackwardInner G lose vs st
    ProcInv G lose res ∧
    st.processed ⊆ res.processed ∧
    ∀ v ∈ vs, v ∉ lose → v ∈ res.processed := by
  induction vs generalizing st with
  | nil =>
    refine ⟨hinv, Finset.Subset.rfl, fun _ h _ ↦ absurd h List.not_mem_nil⟩
  | cons v vs ih =>
    simp only [forceSafeBackwardInner]
    have hv_spec := hvs v List.mem_cons_self
    have hvs_tail : ∀ x ∈ vs, G.owner x = .player0 ∧ x ∈ transposeNbrs G lose :=
      fun x hx ↦ hvs x (List.mem_cons_of_mem v hx)
    by_cases hskip : v ∈ st.processed ∪ lose
    · simp only [hskip, ↓reduceIte]
      have ⟨hinv', hsub', hcov'⟩ := ih st hvs_tail hinv
      refine ⟨hinv', hsub', fun x hx hxl ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxvs
      · rw [Finset.mem_union] at hskip
        exact hsub' (hskip.resolve_right hxl)
      · exact hcov' x hxvs hxl
    · simp only [hskip, ↓reduceIte]
      rw [Finset.mem_union, not_or] at hskip
      have hv_not_proc : v ∉ st.processed := hskip.1
      have hv_not_lose : v ∉ lose := hskip.2
      have hv_not_chk : v ∉ st.checked :=
        fun hc ↦ hv_not_proc ((hinv.checked_mem_processed v).mp hc)
      let force' := if G.succFinset v ⊆ lose then insert v st.force else st.force
      let st' : ProcessedState V :=
        { force := force', processed := insert v st.processed, checked := v :: st.checked }
      have hinv1 : ProcInv G lose st' := by
        refine ⟨List.nodup_cons.mpr ⟨hv_not_chk, hinv.checked_nodup⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro x
          simp only [st', List.mem_cons, Finset.mem_insert, hinv.checked_mem_processed]
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact hv_not_lose
          · exact hinv.processed_disj_lose x hxp
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact hv_spec.1
          · exact hinv.processed_owner x hxp
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · exact hv_spec.2
          · exact hinv.processed_nbr x hxp
        · intro x
          by_cases hsub : G.succFinset v ⊆ lose
          · simp only [st', force', hsub, ↓reduceIte, Finset.mem_insert, hinv.force_eq]
            constructor
            · rintro (rfl | ⟨hxp, hxsub⟩)
              · exact ⟨Or.inl rfl, hsub⟩
              · exact ⟨Or.inr hxp, hxsub⟩
            · rintro ⟨rfl | hxp, hxsub⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxp, hxsub⟩
          · simp only [st', force', hsub, ↓reduceIte, Finset.mem_insert, hinv.force_eq]
            constructor
            · rintro ⟨hxp, hxsub⟩
              exact ⟨Or.inr hxp, hxsub⟩
            · rintro ⟨rfl | hxp, hxsub⟩
              · exact absurd hxsub hsub
              · exact ⟨hxp, hxsub⟩
      have ⟨hinv', hsub', hcov'⟩ := ih st' hvs_tail hinv1
      refine ⟨hinv', (Finset.subset_insert v st.processed).trans hsub', fun x hx hxl ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxvs
      · exact hsub' (Finset.mem_insert_self x st.processed)
      · exact hcov' x hxvs hxl

private theorem forceSafeBackwardOuter_spec (G : GameGraph V) [DecidableRel G.graph.Adj]
    (lose : Finset V) (nbrOrder : V → List V) (us : List V) (st : ProcessedState V)
    (hus : ∀ u ∈ us, u ∈ lose)
    (hnbr : ∀ u v, v ∈ nbrOrder u ↔ v ∈ G.transpose.succFinset u ∧ G.owner v = .player0)
    (hinv : ProcInv G lose st) :
    let res := forceSafeBackwardOuter G lose nbrOrder us st
    ProcInv G lose res ∧
    st.processed ⊆ res.processed ∧
    ∀ u ∈ us, ∀ v, v ∈ G.transpose.succFinset u → G.owner v = .player0 →
      v ∉ lose → v ∈ res.processed := by
  induction us generalizing st with
  | nil =>
    refine ⟨hinv, Finset.Subset.rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons u us ih =>
    simp only [forceSafeBackwardOuter]
    have hu_lose : u ∈ lose := hus u List.mem_cons_self
    have hvs : ∀ v ∈ nbrOrder u, G.owner v = .player0 ∧ v ∈ transposeNbrs G lose := by
      intro v hv
      have ⟨h1, h2⟩ := (hnbr u v).mp hv
      refine ⟨h2, (mem_transposeNbrs G).mpr ⟨u, hu_lose, ?_⟩⟩
      simpa using h1
    have ⟨hinv1, hsub1, hcov1⟩ := forceSafeBackwardInner_spec G lose (nbrOrder u) st hvs hinv
    have ⟨hinv2, hsub2, hcov2⟩ :=
      ih _ (fun x hx ↦ hus x (List.mem_cons_of_mem u hx)) hinv1
    refine ⟨hinv2, hsub1.trans hsub2, fun x hx v hv hown hvnl ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxus
    · exact hsub2 (hcov1 v ((hnbr x v).mpr ⟨hv, hown⟩) hvnl)
    · exact hcov2 x hxus v hv hown hvnl

/-- **Processed List Optimization Correctness & Non-Reprocessing Theorem** (`main.tex:349-356`,
`main.tex:640-654`): for any enumeration `loseOrder` of `lose` and any neighbor enumerations
`nbrOrder u` of `Neighbors(u, Gᵀ) ∩ V_S`:
1. `forceSafeBackwardProcessed` computes the exact set `forceSafeBackward G lose`;
2. its `checked` trace is duplicate-free (`Nodup`), meaning no vertex `v ∈ V_S` has its outgoing
   neighborhood check `E⁺(v) ⊆ Lose` executed more than once. -/
theorem forceSafeBackwardProcessed_spec (G : GameGraph V) [DecidableRel G.graph.Adj]
    (lose : Finset V) (loseOrder : List V) (nbrOrder : V → List V)
    (hlose : ∀ u, u ∈ loseOrder ↔ u ∈ lose)
    (hnbr : ∀ u v, v ∈ nbrOrder u ↔ v ∈ G.transpose.succFinset u ∧ G.owner v = .player0) :
    let res := forceSafeBackwardProcessed G lose loseOrder nbrOrder
    res.force = forceSafeBackward G lose ∧
    res.checked.Nodup ∧
    res.processed = (transposeNbrs G lose).filter (fun v ↦ G.owner v = .player0 ∧ v ∉ lose) := by
  have hinv0 : ProcInv G lose ⟨∅, ∅, []⟩ :=
    ⟨List.nodup_nil, fun _ ↦ by simp, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ ↦ by simp⟩
  have ⟨hinv, _, hcov⟩ := forceSafeBackwardOuter_spec G lose nbrOrder loseOrder ⟨∅, ∅, []⟩
    (fun u hu ↦ (hlose u).mp hu) hnbr hinv0
  set res := forceSafeBackwardProcessed G lose loseOrder nbrOrder
  have hproc : res.processed =
      (transposeNbrs G lose).filter (fun v ↦ G.owner v = .player0 ∧ v ∉ lose) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · intro hv
      exact ⟨hinv.processed_nbr v hv, hinv.processed_owner v hv, hinv.processed_disj_lose v hv⟩
    · rintro ⟨hnbrv, hown, hvnl⟩
      obtain ⟨u, hu, huv⟩ := (mem_transposeNbrs G).mp hnbrv
      exact hcov u ((hlose u).mpr hu) v (by simpa using huv) hown hvnl
  refine ⟨?_, hinv.checked_nodup, hproc⟩
  ext v
  have hfeq : v ∈ res.force ↔ v ∈ res.processed ∧ G.succFinset v ⊆ lose := hinv.force_eq v
  rw [hfeq, hproc]
  simp only [forceSafeBackward, Finset.mem_filter]
  tauto

end ProcessedListOptimization

/-! ### Forward & Backward Step Operators, Current-Set Invariant, and Exact Duality -/

section StepDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local decidable adjacency instance on `G.transpose` for `StepDuality`. -/
local instance instDecidableRelTransposeStep (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.transpose.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj v u))

/-- Local decidable adjacency instance on `G.swapPlayers` for `StepDuality`. -/
local instance instDecidableRelSwapStep (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.swapPlayers.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj u v))

/-- `FORCE_SAFE_FORWARD(G, Win)` (`main.tex:603-616`, including footnote 8 `main.tex:597`):
safety-controlled vertices `u ∈ Win ∩ V_S` that either are isolated (`E⁺(u) = ∅`) or have a
successor in `Win`. -/
@[expose]
public def forceSafeForward (G : GameGraph V) [DecidableRel G.graph.Adj] (win : Finset V) :
    Finset V :=
  win.filter (fun u ↦
    G.owner u = .player0 ∧ (G.succFinset u = ∅ ∨ (G.succFinset u ∩ win).Nonempty))

/-- `FORCE_REACH_FORWARD(G, Win)` (`main.tex:618-627`): reachability-controlled vertices
`u ∈ Win ∩ V_R` all of whose successors lie in `Win`. -/
@[expose]
public def forceReachForward (G : GameGraph V) [DecidableRel G.graph.Adj] (win : Finset V) :
    Finset V :=
  win.filter (fun u ↦ G.owner u = .player1 ∧ G.succFinset u ⊆ win)

/-- `STEP_FORWARD(G, Win) = FORCE_SAFE_FORWARD(G, Win) ∪ FORCE_REACH_FORWARD(G, Win)`
(`main.tex:579-584`). -/
@[expose]
public def stepForward (G : GameGraph V) [DecidableRel G.graph.Adj] (win : Finset V) : Finset V :=
  forceSafeForward G win ∪ forceReachForward G win

/-- `FORCE_REACH_BACKWARD(Gᵀ, V_R, Last_force_reach)` (`main.tex:630-637`): reachability-controlled
vertices `v ∈ V_R` with an edge to `current`. -/
@[expose]
public def forceReachBackward (G : GameGraph V) [DecidableRel G.graph.Adj] (current : Finset V) :
    Finset V :=
  (transposeNbrs G current).filter (fun v ↦ G.owner v = .player1)

/-- `STEP_BACKWARD(G, Gᵀ, Lose, Last_force_reach)` (`main.tex:586-592`). -/
@[expose]
public def stepBackward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (lose current : Finset V) : Finset V :=
  forceSafeBackward G lose ∪ forceReachBackward G current

/-- `STEP_FORWARD(G, Win)` is always a subset of `Win`. -/
theorem stepForward_subset (G : GameGraph V) [DecidableRel G.graph.Adj] (win : Finset V) :
    stepForward G win ⊆ win := by
  exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Because `stepForward G win ⊆ win`, the symmetric difference `Win △ F` used in `OptAlgo`
(`main.tex:567`) equals `Win \ F`. -/
theorem symmDiff_stepForward_eq_sdiff (G : GameGraph V) [DecidableRel G.graph.Adj]
    (win : Finset V) :
    symmDiff win (stepForward G win) = win \ stepForward G win := by
  have hsub := stepForward_subset G win
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (h | ⟨hf, hnw⟩)
    · exact h
    · exact absurd (hsub hf) hnw
  · exact Or.inl

omit [Fintype V] [DecidableEq V] in
/-- **Cardinality Fixpoint Criterion** (footnote 7, `main.tex:596`): for `s ⊆ t` in a finite set,
comparing cardinalities is equivalent to comparing sets
(`Card(Win_new) = Card(Win) ↔ Win_new = Win`). -/
theorem card_eq_iff_eq_of_subset {s t : Finset V} (h : s ⊆ t) :
    s.card = t.card ↔ s = t :=
  ⟨Finset.eq_of_subset_of_card_le h ∘ le_of_eq ∘ Eq.symm, congrArg Finset.card⟩

/-- The **Current Set Optimization Invariant** (`main.tex:331-348`) in safety-game convention
(`V_S = V₀`, `V_R = V₁`): `current ⊆ lose` and every `v ∈ V_R` with an edge to an "old" losing
vertex in `lose \ current` is already in `lose`. -/
@[expose]
public def CurrentSetInv (G : GameGraph V) (lose current : Finset V) : Prop :=
  current ⊆ lose ∧
  ∀ v : V, G.owner v = .player1 → (∃ u ∈ lose \ current, G.graph.Adj v u) → v ∈ lose

omit [Fintype V] in
/-- The trivial choice `current = lose` always satisfies `CurrentSetInv`. -/
theorem currentSetInv_self (G : GameGraph V) (lose : Finset V) :
    CurrentSetInv G lose lose := by
  refine ⟨Finset.Subset.rfl, fun _ _ ⟨u, hu, _⟩ ↦ ?_⟩
  simp at hu

/-- **Current Set Optimization Theorem** (`main.tex:331-348`): under `CurrentSetInv G lose current`,
restricting `FORCE_REACH_BACKWARD` to `current` produces the exact same updated losing set as
scanning the entire `lose` set. -/
theorem lose_union_stepBackward_eq_full (G : GameGraph V) [DecidableRel G.graph.Adj]
    {lose current : Finset V} (hinv : CurrentSetInv G lose current) :
    lose ∪ stepBackward G lose current = lose ∪ stepBackward G lose lose := by
  ext v
  simp only [stepBackward, forceSafeBackward, forceReachBackward, Finset.mem_union,
    Finset.mem_filter, mem_transposeNbrs]
  constructor
  · rintro (hl | ⟨⟨u, hu, huv⟩, h0, hnl, hsub⟩ | ⟨⟨u, hu, huv⟩, h1⟩)
    · exact Or.inl hl
    · exact Or.inr (Or.inl ⟨⟨u, hu, huv⟩, h0, hnl, hsub⟩)
    · exact Or.inr (Or.inr ⟨⟨u, hinv.1 hu, huv⟩, h1⟩)
  · rintro (hl | ⟨⟨u, hu, huv⟩, h0, hnl, hsub⟩ | ⟨⟨u, hu, huv⟩, h1⟩)
    · exact Or.inl hl
    · exact Or.inr (Or.inl ⟨⟨u, hu, huv⟩, h0, hnl, hsub⟩)
    · by_cases huc : u ∈ current
      · exact Or.inr (Or.inr ⟨⟨u, huc, huv⟩, h1⟩)
      · exact Or.inl (hinv.2 v h1 ⟨u, Finset.mem_sdiff.mpr ⟨hu, huc⟩, huv⟩)

/-- **Exact Forward–Backward Step Duality** (`main.tex:365`): on EVERY finite game graph (even
with isolated/dead-end nodes), one forward step `Win ∩ STEP_FORWARD(G, Win)` equals one backward
step `Win \ STEP_BACKWARD(G, Gᵀ, Winᶜ, current)` whenever `CurrentSetInv G Winᶜ current` holds. -/
theorem stepForward_eq_sdiff_stepBackward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (win current : Finset V) (hinv : CurrentSetInv G winᶜ current) :
    win ∩ stepForward G win = win \ stepBackward G winᶜ current := by
  have hfull : win \ stepBackward G winᶜ current = win \ stepBackward G winᶜ winᶜ := by
    have h := lose_union_stepBackward_eq_full G hinv
    ext v
    have hv := Finset.ext_iff.mp h v
    simp only [Finset.mem_union, Finset.mem_compl] at hv
    simp only [Finset.mem_sdiff]
    tauto
  rw [hfull]
  ext v
  simp only [Finset.mem_inter, Finset.mem_sdiff, stepForward, forceSafeForward, forceReachForward,
    stepBackward, forceSafeBackward, forceReachBackward, Finset.mem_union, Finset.mem_filter,
    mem_transposeNbrs, Finset.mem_compl]
  constructor
  · rintro ⟨hw, ⟨_, h0, hemp | ⟨u, hu⟩⟩ | ⟨_, h1, hsub⟩⟩
    · refine ⟨hw, ?_⟩
      rintro (⟨⟨x, _, hvx⟩, _, _, _⟩ | ⟨_, h1⟩)
      · have hxmem : x ∈ G.succFinset v := (GameGraph.mem_succFinset G).mpr hvx
        rw [hemp] at hxmem
        exact Finset.notMem_empty x hxmem
      · exact absurd (h0.symm.trans h1) (by decide)
    · rw [Finset.mem_inter, GameGraph.mem_succFinset] at hu
      refine ⟨hw, ?_⟩
      rintro (⟨_, _, _, hsub⟩ | ⟨_, h1⟩)
      · exact (Finset.mem_compl.mp (hsub ((GameGraph.mem_succFinset G).mpr hu.1))) hu.2
      · exact absurd (h0.symm.trans h1) (by decide)
    · refine ⟨hw, ?_⟩
      rintro (⟨_, h0, _, _⟩ | ⟨⟨u, hu, hvu⟩, _⟩)
      · exact absurd (h1.symm.trans h0) (by decide)
      · exact hu (hsub ((GameGraph.mem_succFinset G).mpr hvu))
  · rintro ⟨hw, hnot⟩
    refine ⟨hw, ?_⟩
    cases hown : G.owner v with
    | player0 =>
      left
      refine ⟨hw, rfl, ?_⟩
      by_cases hemp : G.succFinset v = ∅
      · exact Or.inl hemp
      · right
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        by_contra hnone
        have hsub : G.succFinset v ⊆ winᶜ := by
          intro y hy
          rw [Finset.mem_compl]
          intro hyw
          exact hnone ⟨y, Finset.mem_inter.mpr ⟨hy, hyw⟩⟩
        have hxc : x ∉ win := Finset.mem_compl.mp (hsub hx)
        exact hnot (Or.inl ⟨⟨x, hxc, (GameGraph.mem_succFinset G).mp hx⟩, hown,
          by simp [hw], hsub⟩)
    | player1 =>
      right
      refine ⟨hw, rfl, fun u hu ↦ ?_⟩
      by_contra hunw
      exact hnot (Or.inr ⟨⟨u, hunw, (GameGraph.mem_succFinset G).mp hu⟩, hown⟩)

/-- `CurrentSetInv` is preserved across a backward step. -/
theorem currentSetInv_after_backward (G : GameGraph V) [DecidableRel G.graph.Adj]
    {lose current : Finset V} (hinv : CurrentSetInv G lose current) :
    CurrentSetInv G (lose ∪ stepBackward G lose current) (stepBackward G lose current) := by
  refine ⟨Finset.subset_union_right, fun v h1 ⟨u, hu, huv⟩ ↦ ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_union] at hu
  have hul : u ∈ lose := hu.1.resolve_right hu.2
  rw [lose_union_stepBackward_eq_full G hinv]
  exact Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_transposeNbrs G).mpr ⟨u, hul, huv⟩, h1⟩))

/-- `CurrentSetInv` is preserved across a forward step when `lose = winᶜ` and `current'` is the
set of newly lost nodes `win \ (win ∩ stepForward G win)`. -/
theorem currentSetInv_after_forward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (win : Finset V) :
    let winNew := win ∩ stepForward G win
    CurrentSetInv G (winᶜ ∪ (win \ winNew)) (win \ winNew) := by
  refine ⟨Finset.subset_union_right, fun v h1 ⟨u, hu, huv⟩ ↦ ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_union] at hu
  have huc : u ∈ winᶜ := hu.1.resolve_right hu.2
  by_cases hvw : v ∈ win
  · apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨hvw, fun hmem ↦ ?_⟩
    have hsf := (Finset.mem_inter.mp hmem).2
    rcases Finset.mem_union.mp hsf with hs | hr
    · have h0 := (Finset.mem_filter.mp hs).2.1
      exact absurd (h1.symm.trans h0) (by decide)
    · have hsub := (Finset.mem_filter.mp hr).2.2
      exact (Finset.mem_compl.mp huc) (hsub ((GameGraph.mem_succFinset G).mpr huv))
  · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hvw)

/-- Complement of `win \ stepBackward G winᶜ current` equals
`winᶜ ∪ stepBackward G winᶜ current`. -/
theorem compl_sdiff_stepBackward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (win current : Finset V) :
    (win \ stepBackward G winᶜ current)ᶜ = winᶜ ∪ stepBackward G winᶜ current := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Complement of `win ∩ stepForward G win` equals `winᶜ ∪ (win \ (win ∩ stepForward G win))`. -/
theorem compl_inter_stepForward (G : GameGraph V) [DecidableRel G.graph.Adj] (win : Finset V) :
    (win ∩ stepForward G win)ᶜ = winᶜ ∪ (win \ (win ∩ stepForward G win)) := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- Exact duality between `stepForward` on `G` and `forceReachHybrid` on `G.swapPlayers`. -/
theorem stepForward_eq_compl_forceReachHybrid (G : GameGraph V) [DecidableRel G.graph.Adj]
    (win : Finset V) :
    win ∩ stepForward G win = (winᶜ ∪ forceReachHybrid G.swapPlayers winᶜ)ᶜ := by
  rw [stepForward_eq_sdiff_stepBackward G win winᶜ (currentSetInv_self G winᶜ)]
  ext v
  simp only [stepBackward, forceSafeBackward, forceReachBackward, forceReachHybrid,
    forceReachTGO, forceSafeTGO, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union,
    Finset.mem_filter, mem_transposeNbrs, Finset.subset_iff, GameGraph.mem_succFinset,
    not_or, not_not]
  simp only [GameGraph.swapPlayers_owner, GameGraph.swapPlayers_graph]
  constructor
  · rintro ⟨hw, hnot0, hnot1⟩
    refine ⟨hw, ?_, ?_⟩
    · rintro ⟨⟨u, hu, huv⟩, h0⟩
      have hv1 : G.owner v = .player1 := by
        simpa [Player.other_other] using congrArg Player.other h0
      exact hnot1 ⟨⟨u, hu, huv⟩, hv1⟩
    · rintro ⟨⟨u, hu, huv⟩, h1, hsub⟩
      have hv0 : G.owner v = .player0 := by
        simpa [Player.other_other] using congrArg Player.other h1
      exact hnot0 ⟨⟨u, hu, huv⟩, hv0, by simp [hw], hsub⟩
  · rintro ⟨hw, hnot0, hnot1⟩
    refine ⟨hw, ?_, ?_⟩
    · rintro ⟨⟨u, hu, huv⟩, h0, _, hsub⟩
      exact hnot1 ⟨⟨u, hu, huv⟩, by simp [h0], hsub⟩
    · rintro ⟨⟨u, hu, huv⟩, h1⟩
      exact hnot0 ⟨⟨u, hu, huv⟩, by simp [h1]⟩

end StepDuality

/-! ### Canonical Finite Fixpoint Sequences and All Four Algorithms -/

section AlgorithmsAndCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local decidable adjacency instance on `G.transpose` for `AlgorithmsAndCorrectness`. -/
local instance instDecidableRelTransposeAlg (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.transpose.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj v u))

/-- Local decidable adjacency instance on `G.swapPlayers` for `AlgorithmsAndCorrectness`. -/
local instance instDecidableRelSwapAlg (G : GameGraph V) [DecidableRel G.graph.Adj] :
    DecidableRel G.swapPlayers.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.graph.Adj u v))

/-- Canonical `k`-th safety forward iterate `W_0 = targetSafe`,
`W_{k+1} = W_k ∩ STEP_FORWARD(G, W_k)`. -/
@[expose]
public def safetyIter (G : GameGraph V) [DecidableRel G.graph.Adj] (targetSafe : Finset V) :
    ℕ → Finset V
  | 0 => targetSafe
  | k + 1 => safetyIter G targetSafe k ∩ stepForward G (safetyIter G targetSafe k)

/-- Canonical `k`-th hybrid backward reachability iterate `Q_0 = targetReach`,
`Q_{k+1} = Q_k ∪ forceReachHybrid G Q_k`. -/
@[expose]
public def reachHybridIter (G : GameGraph V) [DecidableRel G.graph.Adj] (targetReach : Finset V) :
    ℕ → Finset V
  | 0 => targetReach
  | k + 1 => reachHybridIter G targetReach k ∪ forceReachHybrid G (reachHybridIter G targetReach k)

/-- `safetyIter` is antitone (monotonically shrinking). -/
theorem safetyIter_succ_subset (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (k : ℕ) :
    safetyIter G targetSafe (k + 1) ⊆ safetyIter G targetSafe k :=
  Finset.inter_subset_left

/-- `reachHybridIter` is monotone (monotonically growing). -/
theorem reachHybridIter_subset_succ (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) (k : ℕ) :
    reachHybridIter G targetReach k ⊆ reachHybridIter G targetReach (k + 1) :=
  Finset.subset_union_left

/-- Stage-by-stage exact duality between `safetyIter` and `reachHybridIter`. -/
theorem safetyIter_eq_compl_reachHybridIter (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (k : ℕ) :
    safetyIter G targetSafe k = (reachHybridIter G.swapPlayers targetSafeᶜ k)ᶜ := by
  induction k with
  | zero => simp [safetyIter, reachHybridIter]
  | succ m ih =>
    simp only [safetyIter, reachHybridIter, ih]
    rw [stepForward_eq_compl_forceReachHybrid, compl_compl]
    ext v
    simp only [Finset.mem_compl, Finset.mem_union, forceReachHybrid, forceReachTGO, forceSafeTGO,
      Finset.mem_filter, mem_transposeNbrs, Finset.subset_iff, GameGraph.mem_succFinset]

/-- Once `safetyIter` hits a fixed point, all further iterates remain constant. -/
theorem safetyIter_eq_of_eq_succ (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) {k : ℕ}
    (hk : safetyIter G targetSafe (k + 1) = safetyIter G targetSafe k) :
    ∀ n, k ≤ n → safetyIter G targetSafe n = safetyIter G targetSafe k := by
  intro n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc]
    change safetyIter G targetSafe (k + m) ∩ stepForward G (safetyIter G targetSafe (k + m)) = _
    rw [ih]
    exact hk

/-- Once `reachHybridIter` hits a fixed point, all further iterates remain constant. -/
theorem reachHybridIter_eq_of_eq_succ (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) {k : ℕ}
    (hk : reachHybridIter G targetReach (k + 1) = reachHybridIter G targetReach k) :
    ∀ n, k ≤ n → reachHybridIter G targetReach n = reachHybridIter G targetReach k := by
  intro n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc]
    change reachHybridIter G targetReach (k + m) ∪
      forceReachHybrid G (reachHybridIter G targetReach (k + m)) = _
    rw [ih]
    exact hk

/-- `safetyIter` stabilizes in at most `|V|` iterations. -/
theorem safetyIter_stabilizes (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) :
    safetyIter G targetSafe (Fintype.card V + 1) = safetyIter G targetSafe (Fintype.card V) := by
  by_contra hne
  have hstrict : ∀ i ≤ Fintype.card V,
      safetyIter G targetSafe (i + 1) ⊂ safetyIter G targetSafe i := by
    intro i hi
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨safetyIter_succ_subset G targetSafe i, fun heq ↦ hne ?_⟩
    have h1 := safetyIter_eq_of_eq_succ G targetSafe heq (Fintype.card V + 1) (Nat.le_succ_of_le hi)
    have h2 := safetyIter_eq_of_eq_succ G targetSafe heq (Fintype.card V) hi
    exact h1.trans h2.symm
  have hdrop : ∀ i ≤ Fintype.card V + 1,
      (safetyIter G targetSafe i).card + i ≤ targetSafe.card := by
    intro i hi
    induction i with
    | zero => simp [safetyIter]
    | succ m ih =>
      have hm : m ≤ Fintype.card V := Nat.le_of_succ_le_succ hi
      have hlt : (safetyIter G targetSafe (m + 1)).card < (safetyIter G targetSafe m).card :=
        Finset.card_lt_card (hstrict m hm)
      have hprev := ih (Nat.le_succ_of_le hm)
      omega
  have hbig := hdrop (Fintype.card V + 1) le_rfl
  have hle : targetSafe.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- `reachHybridIter` stabilizes in at most `|V|` iterations. -/
theorem reachHybridIter_stabilizes (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) :
    reachHybridIter G targetReach (Fintype.card V + 1) =
      reachHybridIter G targetReach (Fintype.card V) := by
  by_contra hne
  have hstrict : ∀ i ≤ Fintype.card V,
      reachHybridIter G targetReach i ⊂ reachHybridIter G targetReach (i + 1) := by
    intro i hi
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨reachHybridIter_subset_succ G targetReach i, fun heq ↦ hne ?_⟩
    have h1 := reachHybridIter_eq_of_eq_succ G targetReach heq.symm (Fintype.card V + 1)
      (Nat.le_succ_of_le hi)
    have h2 := reachHybridIter_eq_of_eq_succ G targetReach heq.symm (Fintype.card V) hi
    exact h1.trans h2.symm
  have hgrow : ∀ i ≤ Fintype.card V + 1,
      i ≤ (reachHybridIter G targetReach i).card := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m ≤ Fintype.card V := Nat.le_of_succ_le_succ hi
      have hlt : (reachHybridIter G targetReach m).card <
          (reachHybridIter G targetReach (m + 1)).card := Finset.card_lt_card (hstrict m hm)
      have hprev := ih (Nat.le_succ_of_le hm)
      omega
  have hbig := hgrow (Fintype.card V + 1) le_rfl
  have hle : (reachHybridIter G targetReach (Fintype.card V + 1)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- On deadlock-free finite graphs, `reachHybridIter` coincides stage-by-stage with `G.attrStep`. -/
theorem coe_reachHybridIter (G : GameGraph V) [DecidableRel G.graph.Adj] (hnd : G.NoDeadEnds)
    (targetReach : Finset V) (k : ℕ) :
    (reachHybridIter G targetReach k : Set V) = G.attrStep .player0 (targetReach : Set V) k := by
  induction k with
  | zero => simp [reachHybridIter]
  | succ m ih =>
    simp only [reachHybridIter, Finset.coe_union, GameGraph.attrStep_succ]
    rw [forceReachHybrid_eq_forceReachForm1 G hnd, coe_forceReachForm1, ih]

/-- On deadlock-free finite graphs, the fixed point `safetyIter G targetSafe |V|` equals Player 0's
exact winning region in `safetyGame G targetSafe`. -/
theorem coe_safetyIter_card (G : GameGraph V) [DecidableRel G.graph.Adj] (hnd : G.NoDeadEnds)
    (targetSafe : Finset V) :
    (safetyIter G targetSafe (Fintype.card V) : Set V) =
      (safetyGame G (targetSafe : Set V)).winningRegion .player0 := by
  rw [winningRegion_safetyGame_player0 G hnd,
    GameGraph.attr_eq_attrStep_card,
    safetyIter_eq_compl_reachHybridIter, Finset.coe_compl,
    coe_reachHybridIter G.swapPlayers hnd targetSafeᶜ (Fintype.card V), Finset.coe_compl]

/-! #### Algorithm 1: Naive Purely Forward Algorithm (`main.tex:263-276`) -/

/-- Bounded fixpoint loop for the **Naive purely forward algorithm** (`main.tex:263-276`). -/
private def naivePurelyForwardLoop (G : GameGraph V) [DecidableRel G.graph.Adj] :
    ℕ → Finset V → Finset V
  | 0, win => win
  | k + 1, win =>
    let winNew := win ∩ stepForward G win
    if winNew = win then win else naivePurelyForwardLoop G k winNew

/-- **Naive purely forward algorithm** (`main.tex:263-276`). -/
public def naivePurelyForward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) : Finset V :=
  naivePurelyForwardLoop G (Fintype.card V) targetSafe

private theorem naivePurelyForwardLoop_eq_safetyIter (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (k j : ℕ) :
    naivePurelyForwardLoop G k (safetyIter G targetSafe j) =
      safetyIter G targetSafe (j + k) := by
  induction k generalizing j with
  | zero => simp [naivePurelyForwardLoop]
  | succ m ih =>
    simp only [naivePurelyForwardLoop]
    by_cases heq :
        safetyIter G targetSafe j ∩ stepForward G (safetyIter G targetSafe j) =
          safetyIter G targetSafe j
    · simp only [heq, ↓reduceIte]
      have hfix : safetyIter G targetSafe (j + 1) = safetyIter G targetSafe j := heq
      exact (safetyIter_eq_of_eq_succ G targetSafe hfix (j + (m + 1)) (Nat.le_add_right _ _)).symm
    · simp only [heq, ↓reduceIte]
      have hstep :
          safetyIter G targetSafe j ∩ stepForward G (safetyIter G targetSafe j) =
            safetyIter G targetSafe (j + 1) := rfl
      rw [hstep, ih (j + 1)]
      congr 1
      omega

/-- `naivePurelyForward` computes the exact safety fixed point `safetyIter G targetSafe |V|`. -/
theorem naivePurelyForward_eq_safetyIter (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) :
    naivePurelyForward G targetSafe = safetyIter G targetSafe (Fintype.card V) := by
  simpa [naivePurelyForward, safetyIter] using
    naivePurelyForwardLoop_eq_safetyIter G targetSafe (Fintype.card V) 0

/-- **Correctness of the Naive purely forward algorithm** (`main.tex:262-276`): on every finite
deadlock-free game graph, `naivePurelyForward G targetSafe` returns Player 0's exact safety
winning region. -/
theorem naivePurelyForward_correct (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (targetSafe : Finset V) :
    (naivePurelyForward G targetSafe : Set V) =
      (safetyGame G (targetSafe : Set V)).winningRegion .player0 := by
  rw [naivePurelyForward_eq_safetyIter, coe_safetyIter_card G hnd]

/-! #### Algorithm 2: Naive Purely Backward Algorithm (`main.tex:148-155`, `370`, `660-681`) -/

/-- Bounded fixpoint loop for the **Naive purely backward algorithm** using `NAIVE_FORCE_REACH`
and `Safety_comp` (`main.tex:148-155`, `main.tex:370`, `main.tex:660-681`). -/
private def naivePurelyBackwardLoop (G : GameGraph V) [DecidableRel G.graph.Adj] :
    ℕ → Finset V → Finset V
  | 0, q => q
  | k + 1, q =>
    let qNew := q ∪ (naiveForceReach G q ∪ safetyCompForm1 G q)
    if qNew = q then q else naivePurelyBackwardLoop G k qNew

/-- **Naive purely backward algorithm** (`main.tex:148-155`, `main.tex:370`, `main.tex:660-681`). -/
public def naivePurelyBackward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) : Finset V :=
  naivePurelyBackwardLoop G (Fintype.card V) targetReach

private theorem naivePurelyBackwardLoop_coe (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) (k j : ℕ) (q : Finset V)
    (hq : (q : Set V) = G.attrStep .player0 (targetReach : Set V) j) :
    (naivePurelyBackwardLoop G k q : Set V) =
      G.attrStep .player0 (targetReach : Set V) (j + k) := by
  induction k generalizing j q with
  | zero => simpa [naivePurelyBackwardLoop] using hq
  | succ m ih =>
    simp only [naivePurelyBackwardLoop]
    have hstep_coe :
        ((q ∪ (naiveForceReach G q ∪ safetyCompForm1 G q) : Finset V) : Set V) =
          G.attrStep .player0 (targetReach : Set V) (j + 1) := by
      rw [naiveForceReach_eq_reachComp]
      change ((q ∪ forceReachForm1 G q : Finset V) : Set V) = _
      rw [Finset.coe_union, coe_forceReachForm1, hq, GameGraph.attrStep_succ]
    by_cases heq : q ∪ (naiveForceReach G q ∪ safetyCompForm1 G q) = q
    · simp only [heq, ↓reduceIte]
      have hfix : G.attrStep .player0 (targetReach : Set V) (j + 1) =
          G.attrStep .player0 (targetReach : Set V) j := by
        rw [← hstep_coe, heq, hq]
      rw [hq]
      exact (G.attrStep_eq_of_eq_succ hfix (j + (m + 1)) (Nat.le_add_right _ _)).symm
    · simp only [heq, ↓reduceIte]
      have hrec := ih (j + 1) _ hstep_coe
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hrec

/-- **Correctness of the Naive purely backward algorithm** (`main.tex:148-155`, `main.tex:370`):
computes `Attr⁰(targetReach)`, which on deadlock-free graphs equals Player 0's exact reachability
winning region. -/
theorem naivePurelyBackward_eq_attr (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) :
    (naivePurelyBackward G targetReach : Set V) = G.attr .player0 (targetReach : Set V) := by
  rw [G.attr_eq_attrStep_card]
  simpa [naivePurelyBackward] using
    naivePurelyBackwardLoop_coe G targetReach (Fintype.card V) 0 targetReach rfl

/-- On deadlock-free finite graphs, `naivePurelyBackward` returns Player 0's reachability winning
region. -/
theorem naivePurelyBackward_correct (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (targetReach : Finset V) :
    (naivePurelyBackward G targetReach : Set V) =
      (reachabilityGame G (targetReach : Set V)).winningRegion .player0 := by
  rw [naivePurelyBackward_eq_attr, winningRegion_reachabilityGame_player0 G hnd]

/-! #### Algorithm 3: Improved Purely Backward (`ReachGame`, `main.tex:357-358`, `682-749`) -/

/-- Bounded fixpoint loop for the **Improved purely backward algorithm** (`ReachGame`,
`main.tex:682-749`), combining transpose graph optimization (`FORCE_REACH` + `FORCE_SAFE`) and
current-set optimization (`C ← F`). -/
private def improvedPurelyBackwardLoop (G : GameGraph V) [DecidableRel G.graph.Adj] :
    ℕ → Finset V → Finset V → Finset V
  | 0, q, _ => q
  | k + 1, q, c =>
    let f := forceReachTGO G c ∪ forceSafeTGO G q
    let qNew := q ∪ f
    if qNew = q then q else improvedPurelyBackwardLoop G k qNew f

/-- **Improved purely backward algorithm** (`ReachGame`, `main.tex:357-358`, `main.tex:682-749`). -/
public def improvedPurelyBackward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) : Finset V :=
  improvedPurelyBackwardLoop G (Fintype.card V) targetReach targetReach

/-- Current-set invariant for reachability-convention loops (`V_R = V₀`, `V_S = V₁`). -/
private def ReachCurrentInv (G : GameGraph V) (q c : Finset V) : Prop :=
  c ⊆ q ∧ ∀ v : V, G.owner v = .player0 → (∃ u ∈ q \ c, G.graph.Adj v u) → v ∈ q

private theorem reachCurrentInv_step (G : GameGraph V) [DecidableRel G.graph.Adj]
    {q c : Finset V} (hinv : ReachCurrentInv G q c) :
    let f := forceReachTGO G c ∪ forceSafeTGO G q
    q ∪ f = q ∪ forceReachHybrid G q ∧ ReachCurrentInv G (q ∪ f) f := by
  have heq : q ∪ (forceReachTGO G c ∪ forceSafeTGO G q) = q ∪ forceReachHybrid G q := by
    ext v
    simp only [forceReachHybrid, forceReachTGO, forceSafeTGO, Finset.mem_union, Finset.mem_filter,
      mem_transposeNbrs]
    constructor
    · rintro (hq | ⟨⟨u, hu, huv⟩, h0⟩ | hs)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨⟨u, hinv.1 hu, huv⟩, h0⟩)
      · exact Or.inr (Or.inr hs)
    · rintro (hq | ⟨⟨u, hu, huv⟩, h0⟩ | hs)
      · exact Or.inl hq
      · by_cases huc : u ∈ c
        · exact Or.inr (Or.inl ⟨⟨u, huc, huv⟩, h0⟩)
        · exact Or.inl (hinv.2 v h0 ⟨u, Finset.mem_sdiff.mpr ⟨hu, huc⟩, huv⟩)
      · exact Or.inr (Or.inr hs)
  refine ⟨heq, Finset.subset_union_right, fun v h0 ⟨u, hu, huv⟩ ↦ ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_union] at hu
  have huq : u ∈ q := hu.1.resolve_right hu.2
  rw [heq]
  exact Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(mem_transposeNbrs G).mpr ⟨u, huq, huv⟩, h0⟩))

private theorem improvedPurelyBackwardLoop_eq (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) (k j : ℕ) (c : Finset V)
    (hinv : ReachCurrentInv G (reachHybridIter G targetReach j) c) :
    improvedPurelyBackwardLoop G k (reachHybridIter G targetReach j) c =
      reachHybridIter G targetReach (j + k) := by
  induction k generalizing j c with
  | zero => simp [improvedPurelyBackwardLoop]
  | succ m ih =>
    simp only [improvedPurelyBackwardLoop]
    have ⟨hstep, hinv'⟩ := reachCurrentInv_step G hinv
    have hstep_iter :
        reachHybridIter G targetReach j ∪
            (forceReachTGO G c ∪ forceSafeTGO G (reachHybridIter G targetReach j)) =
          reachHybridIter G targetReach (j + 1) := hstep
    by_cases heq :
        reachHybridIter G targetReach j ∪
            (forceReachTGO G c ∪ forceSafeTGO G (reachHybridIter G targetReach j)) =
          reachHybridIter G targetReach j
    · simp only [heq, ↓reduceIte]
      have hfix : reachHybridIter G targetReach (j + 1) = reachHybridIter G targetReach j := by
        rw [← hstep_iter, heq]
      exact (reachHybridIter_eq_of_eq_succ G targetReach hfix
        (j + (m + 1)) (Nat.le_add_right _ _)).symm
    · simp only [heq, ↓reduceIte]
      rw [hstep_iter] at hinv' ⊢
      have hrec := ih (j + 1) _ hinv'
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hrec

/-- `improvedPurelyBackward` computes the exact hybrid reachability fixed point
`reachHybridIter G targetReach |V|`. -/
theorem improvedPurelyBackward_eq_reachHybridIter (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetReach : Finset V) :
    improvedPurelyBackward G targetReach = reachHybridIter G targetReach (Fintype.card V) := by
  have hinv0 : ReachCurrentInv G (reachHybridIter G targetReach 0) targetReach :=
    ⟨Finset.Subset.rfl, fun _ _ ⟨u, hu, _⟩ ↦ by simp [reachHybridIter] at hu⟩
  simpa [improvedPurelyBackward, reachHybridIter] using
    improvedPurelyBackwardLoop_eq G targetReach (Fintype.card V) 0 targetReach hinv0

/-- **Correctness of the Improved purely backward algorithm** (`ReachGame`, `main.tex:357-358`,
`main.tex:682-749`): on every finite deadlock-free game graph, `improvedPurelyBackward` returns
Player 0's exact reachability winning region. -/
theorem improvedPurelyBackward_correct (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (targetReach : Finset V) :
    (improvedPurelyBackward G targetReach : Set V) =
      (reachabilityGame G (targetReach : Set V)).winningRegion .player0 := by
  rw [improvedPurelyBackward_eq_reachHybridIter, coe_reachHybridIter G hnd,
    ← GameGraph.attr_eq_attrStep_card, winningRegion_reachabilityGame_player0 G hnd]

/-- Solving a safety game by taking the complement of `improvedPurelyBackward` on the dual
reachability game (`main.tex:358`). -/
theorem compl_improvedPurelyBackward_eq_naivePurelyForward (G : GameGraph V)
    [DecidableRel G.graph.Adj] (targetSafe : Finset V) :
    (improvedPurelyBackward G.swapPlayers targetSafeᶜ)ᶜ = naivePurelyForward G targetSafe := by
  rw [improvedPurelyBackward_eq_reachHybridIter, naivePurelyForward_eq_safetyIter,
    safetyIter_eq_compl_reachHybridIter]

/-! #### Algorithm 4: Multiple-Perspective Algorithm (`OptAlgo`, `main.tex:359-365`, `547-594`) -/

/-- The perspective chosen at a single iteration of the multiple-perspective algorithm. -/
inductive PerspectiveMode : Type
  /-- Forward (safety player's) perspective (`STEP_FORWARD`). -/
  | forward
  /-- Backward (reachability player's) perspective (`STEP_BACKWARD`). -/
  | backward
  deriving DecidableEq, Repr

/-- Execution state of the **Multiple-perspective algorithm** (`OptAlgo`, `main.tex:547-594`),
recording `Win`, `Lose`, `Last_force_reach`, and the chronological trace of chosen perspectives. -/
@[ext]
public structure MPState (V : Type*) where
  /-- Current candidate winning set `Win` for the safety player. -/
  win : Finset V
  /-- Current losing set `Lose = V \ Win`. -/
  lose : Finset V
  /-- Current set `Last_force_reach` used by the current-set optimization. -/
  lastForceReach : Finset V
  /-- Chronological list of perspective modes (`forward` / `backward`) executed so far. -/
  trace : List PerspectiveMode

/-- One iteration of the multiple-perspective algorithm under a perspective-choice heuristic
`chooseForward : Finset V → Bool` (`main.tex:563-576`), using cardinality comparison to detect
fixpoint convergence (footnote 7, `main.tex:596`). -/
@[expose]
public def multiplePerspectiveLoop (G : GameGraph V) [DecidableRel G.graph.Adj]
    (chooseForward : Finset V → Bool) : ℕ → MPState V → MPState V
  | 0, st => st
  | k + 1, st =>
    if chooseForward st.win then
      let f := stepForward G st.win
      let winNew := st.win ∩ f
      let loseNew := st.lose ∪ symmDiff st.win f
      let stNew : MPState V :=
        { win := winNew
          lose := loseNew
          lastForceReach := symmDiff st.win f
          trace := st.trace ++ [.forward] }
      if winNew.card = st.win.card then stNew else multiplePerspectiveLoop G chooseForward k stNew
    else
      let f := stepBackward G st.lose st.lastForceReach
      let winNew := st.win \ f
      let loseNew := st.lose ∪ f
      let stNew : MPState V :=
        { win := winNew
          lose := loseNew
          lastForceReach := f
          trace := st.trace ++ [.backward] }
      if winNew.card = st.win.card then stNew else multiplePerspectiveLoop G chooseForward k stNew

/-- The **Multiple-perspective algorithm** parameterized by an arbitrary perspective-choice
heuristic `chooseForward : Finset V → Bool` (`main.tex:359-365`, `main.tex:547-594`). -/
@[expose]
public def multiplePerspectiveWithHeuristic (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (chooseForward : Finset V → Bool) : MPState V :=
  let init : MPState V :=
    { win := targetSafe
      lose := targetSafeᶜ
      lastForceReach := targetSafeᶜ
      trace := [] }
  multiplePerspectiveLoop G chooseForward (Fintype.card V) init

/-- The **Multiple-perspective algorithm** (`OptAlgo`, `main.tex:547-594`) with the cardinality
threshold heuristic `Card(Win) ≤ threshold` (`main.tex:364`, `main.tex:563`). -/
@[expose]
public def multiplePerspective (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (threshold : ℕ) : MPState V :=
  multiplePerspectiveWithHeuristic G targetSafe (fun win ↦ decide (win.card ≤ threshold))

/-- The **Multiple-perspective algorithm** with the paper's default half-graph threshold
`Threshold = ⌊|V| / 2⌋` (`main.tex:364`). -/
@[expose]
public def multiplePerspectiveDefault (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) : MPState V :=
  multiplePerspective G targetSafe (Fintype.card V / 2)

/-- Loop invariant for `multiplePerspectiveLoop`. -/
private structure MPInv (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (j : ℕ) (st : MPState V) : Prop where
  win_eq : st.win = safetyIter G targetSafe j
  lose_eq : st.lose = st.winᶜ
  curr_inv : CurrentSetInv G st.lose st.lastForceReach

private theorem multiplePerspectiveLoop_correct (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (chooseForward : Finset V → Bool) (k j : ℕ) (st : MPState V)
    (hinv : MPInv G targetSafe j st) :
    (multiplePerspectiveLoop G chooseForward k st).win = safetyIter G targetSafe (j + k) := by
  induction k generalizing j st with
  | zero => simpa [multiplePerspectiveLoop] using hinv.win_eq
  | succ m ih =>
    simp only [multiplePerspectiveLoop]
    by_cases hch : chooseForward st.win = true
    · simp only [hch, ↓reduceIte]
      have hwin_new : st.win ∩ stepForward G st.win = safetyIter G targetSafe (j + 1) := by
        rw [hinv.win_eq]; rfl
      have hsub : st.win ∩ stepForward G st.win ⊆ st.win := Finset.inter_subset_left
      by_cases hcard : (st.win ∩ stepForward G st.win).card = st.win.card
      · simp only [hcard, ↓reduceIte]
        have heq : st.win ∩ stepForward G st.win = st.win :=
          (card_eq_iff_eq_of_subset hsub).mp hcard
        have hfix : safetyIter G targetSafe (j + 1) = safetyIter G targetSafe j := by
          rw [← hwin_new, heq, hinv.win_eq]
        rw [hwin_new, hfix]
        exact (safetyIter_eq_of_eq_succ G targetSafe hfix (j + (m + 1)) (Nat.le_add_right _ _)).symm
      · simp only [hcard, ↓reduceIte]
        have hsymm : symmDiff st.win (stepForward G st.win) =
            st.win \ (st.win ∩ stepForward G st.win) := by
          rw [symmDiff_stepForward_eq_sdiff]
          ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hlose_new :
            st.lose ∪ symmDiff st.win (stepForward G st.win) =
              (st.win ∩ stepForward G st.win)ᶜ := by
          rw [hinv.lose_eq, hsymm, ← compl_inter_stepForward G st.win]
        have hcurr_new :
            CurrentSetInv G (st.lose ∪ symmDiff st.win (stepForward G st.win))
              (symmDiff st.win (stepForward G st.win)) := by
          rw [hinv.lose_eq, hsymm]
          exact currentSetInv_after_forward G st.win
        let stNew : MPState V :=
          { win := st.win ∩ stepForward G st.win
            lose := st.lose ∪ symmDiff st.win (stepForward G st.win)
            lastForceReach := symmDiff st.win (stepForward G st.win)
            trace := st.trace ++ [.forward] }
        have hrec := ih (j + 1) stNew ⟨hwin_new, hlose_new, hcurr_new⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hrec
    · simp only [hch]
      have hcurr : CurrentSetInv G st.winᶜ st.lastForceReach := hinv.lose_eq ▸ hinv.curr_inv
      have hdual := stepForward_eq_sdiff_stepBackward G st.win st.lastForceReach hcurr
      have hwin_new : st.win \ stepBackward G st.lose st.lastForceReach =
          safetyIter G targetSafe (j + 1) := by
        rw [hinv.lose_eq, ← hdual, hinv.win_eq]; rfl
      have hsub : st.win \ stepBackward G st.lose st.lastForceReach ⊆ st.win := Finset.sdiff_subset
      by_cases hcard : (st.win \ stepBackward G st.lose st.lastForceReach).card = st.win.card
      · simp only [hcard, ↓reduceIte]
        have heq : st.win \ stepBackward G st.lose st.lastForceReach = st.win :=
          (card_eq_iff_eq_of_subset hsub).mp hcard
        have hfix : safetyIter G targetSafe (j + 1) = safetyIter G targetSafe j := by
          rw [← hwin_new, heq, hinv.win_eq]
        rw [hwin_new, hfix]
        exact (safetyIter_eq_of_eq_succ G targetSafe hfix (j + (m + 1)) (Nat.le_add_right _ _)).symm
      · simp only [hcard, ↓reduceIte]
        have hlose_new :
            st.lose ∪ stepBackward G st.lose st.lastForceReach =
              (st.win \ stepBackward G st.lose st.lastForceReach)ᶜ := by
          rw [hinv.lose_eq, compl_sdiff_stepBackward]
        have hcurr_new := currentSetInv_after_backward G hinv.curr_inv
        let stNew : MPState V :=
          { win := st.win \ stepBackward G st.lose st.lastForceReach
            lose := st.lose ∪ stepBackward G st.lose st.lastForceReach
            lastForceReach := stepBackward G st.lose st.lastForceReach
            trace := st.trace ++ [.backward] }
        have hrec := ih (j + 1) stNew ⟨hwin_new, hlose_new, hcurr_new⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hrec

/-- **Heuristic Independence & Exact Equivalence Theorem** (`main.tex:365`, `main.tex:373`):
for EVERY finite game graph `G` (even with dead ends), EVERY `targetSafe : Finset V`, and EVERY
perspective-selection heuristic `chooseForward`, `multiplePerspectiveWithHeuristic` returns the
exact same winning set as `naivePurelyForward`. -/
theorem multiplePerspectiveWithHeuristic_eq_naivePurelyForward (G : GameGraph V)
    [DecidableRel G.graph.Adj] (targetSafe : Finset V) (chooseForward : Finset V → Bool) :
    (multiplePerspectiveWithHeuristic G targetSafe chooseForward).win =
      naivePurelyForward G targetSafe := by
  rw [naivePurelyForward_eq_safetyIter]
  have hinv0 : MPInv G targetSafe 0 ⟨targetSafe, targetSafeᶜ, targetSafeᶜ, []⟩ :=
    ⟨rfl, rfl, currentSetInv_self G targetSafeᶜ⟩
  simpa [multiplePerspectiveWithHeuristic] using
    multiplePerspectiveLoop_correct G targetSafe chooseForward (Fintype.card V) 0 _ hinv0

/-- Exact equivalence of `multiplePerspective`, `naivePurelyForward`, and the complement of
`improvedPurelyBackward` for every threshold (`main.tex:358-373`). -/
theorem multiplePerspective_eq_naivePurelyForward (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (threshold : ℕ) :
    (multiplePerspective G targetSafe threshold).win = naivePurelyForward G targetSafe :=
  multiplePerspectiveWithHeuristic_eq_naivePurelyForward G targetSafe _

/-- Exact equivalence between `multiplePerspective` and the complement of `improvedPurelyBackward`
on the dual reachability game. -/
theorem multiplePerspective_eq_compl_improvedPurelyBackward (G : GameGraph V)
    [DecidableRel G.graph.Adj] (targetSafe : Finset V) (threshold : ℕ) :
    (multiplePerspective G targetSafe threshold).win =
      (improvedPurelyBackward G.swapPlayers targetSafeᶜ)ᶜ := by
  rw [multiplePerspective_eq_naivePurelyForward,
    compl_improvedPurelyBackward_eq_naivePurelyForward]

/-- **Main Correctness Theorem for the Multiple-Perspective Algorithm** (`main.tex:359-365`,
`main.tex:547-594`): on every finite deadlock-free game graph `G`, for every `targetSafe` and
every `threshold : ℕ` (including the default `Fintype.card V / 2`), `multiplePerspective` returns
Player 0's exact safety winning region. -/
theorem multiplePerspective_correct (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (targetSafe : Finset V) (threshold : ℕ) :
    ((multiplePerspective G targetSafe threshold).win : Set V) =
      (safetyGame G (targetSafe : Set V)).winningRegion .player0 := by
  rw [multiplePerspective_eq_naivePurelyForward, naivePurelyForward_correct G hnd]

/-- Correctness of the default half-graph threshold instantiation (`Threshold = ⌊|V| / 2⌋`,
`main.tex:364`). -/
theorem multiplePerspectiveDefault_correct (G : GameGraph V) [DecidableRel G.graph.Adj]
    (hnd : G.NoDeadEnds) (targetSafe : Finset V) :
    ((multiplePerspectiveDefault G targetSafe).win : Set V) =
      (safetyGame G (targetSafe : Set V)).winningRegion .player0 :=
  multiplePerspective_correct G hnd targetSafe (Fintype.card V / 2)

/-! #### Single Perspective-Switch Theorem (Footnote on `main.tex:389`) -/

/-- A chronological perspective trace is monotone (`backward`s followed by `forward`s): once a
`forward` step occurs, no `backward` step ever occurs afterwards (at most one switch). -/
@[expose]
public def TraceAtMostOneSwitch (tr : List PerspectiveMode) : Prop :=
  ∀ i j : ℕ, (hi : i < tr.length) → (hj : j < tr.length) → i ≤ j →
    tr[i] = .forward → tr[j] = .forward

private theorem traceAtMostOneSwitch_append_forward {tr : List PerspectiveMode}
    (h : TraceAtMostOneSwitch tr) :
    TraceAtMostOneSwitch (tr ++ [.forward]) := by
  intro i j hi hj hij hfi
  rw [List.length_append, List.length_singleton] at hi hj
  by_cases hj_end : j = tr.length
  · subst hj_end
    simp
  · have hj_lt : j < tr.length := by omega
    have hi_lt : i < tr.length := by omega
    rw [List.getElem_append_left hj_lt]
    rw [List.getElem_append_left hi_lt] at hfi
    exact h i j hi_lt hj_lt hij hfi

private theorem traceAtMostOneSwitch_append_backward {tr : List PerspectiveMode}
    (hall : ∀ m ∈ tr, m = .backward) :
    TraceAtMostOneSwitch (tr ++ [.backward]) := by
  intro i j hi hj _ hfi
  have hmem : (tr ++ [.backward])[i] ∈ tr ++ [.backward] := List.getElem_mem hi
  rw [hfi, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with htr | hfb
  · exact absurd (hall .forward htr) (by decide)
  · exact absurd hfb (by decide)

private theorem multiplePerspectiveLoop_trace_monotone (G : GameGraph V) [DecidableRel G.graph.Adj]
    (threshold : ℕ) (k : ℕ) (st : MPState V)
    (htr : TraceAtMostOneSwitch st.trace)
    (hlock : (∃ m ∈ st.trace, m = .forward) → st.win.card ≤ threshold) :
    TraceAtMostOneSwitch
      (multiplePerspectiveLoop G (fun w ↦ decide (w.card ≤ threshold)) k st).trace := by
  induction k generalizing st with
  | zero => simpa [multiplePerspectiveLoop] using htr
  | succ m ih =>
    simp only [multiplePerspectiveLoop]
    by_cases hle : st.win.card ≤ threshold
    · have hch : decide (st.win.card ≤ threshold) = true := decide_eq_true hle
      simp only [hch, ↓reduceIte]
      have htr' := traceAtMostOneSwitch_append_forward htr
      have hcard_le : (st.win ∩ stepForward G st.win).card ≤ threshold :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) hle
      split_ifs
      · exact htr'
      · exact ih _ htr' (fun _ ↦ hcard_le)
    · have hch : decide (st.win.card ≤ threshold) = false := decide_eq_false hle
      simp only [hch, Bool.false_eq_true, ↓reduceIte]
      have hall_back : ∀ x ∈ st.trace, x = .backward := by
        intro x hx
        cases x with
        | backward => rfl
        | forward => exact absurd (hlock ⟨.forward, hx, rfl⟩) hle
      have htr' := traceAtMostOneSwitch_append_backward hall_back
      have hlock' :
          (∃ x ∈ st.trace ++ [.backward], x = .forward) →
            (st.win \ stepBackward G st.lose st.lastForceReach).card ≤ threshold := by
        rintro ⟨x, hx, rfl⟩
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxtr | hfb
        · exact absurd (hall_back .forward hxtr) (by decide)
        · exact absurd hfb (by decide)
      split_ifs
      · exact htr'
      · exact ih _ htr' hlock'

/-- **Single Perspective-Switch Theorem** (footnote on `main.tex:389`): under the cardinality
threshold heuristic `Card(Win) ≤ threshold`, once the multiple-perspective algorithm enters the
`forward` mode it stays in `forward` mode for all remaining iterations (at most one perspective
switch during the entire execution). -/
theorem multiplePerspective_at_most_one_switch (G : GameGraph V) [DecidableRel G.graph.Adj]
    (targetSafe : Finset V) (threshold : ℕ) :
    TraceAtMostOneSwitch (multiplePerspective G targetSafe threshold).trace := by
  apply multiplePerspectiveLoop_trace_monotone G threshold (Fintype.card V)
  · intro i _ hi
    simp at hi
  · rintro ⟨_, h, _⟩
    exact absurd h List.not_mem_nil

end AlgorithmsAndCorrectness

end Papers.arxiv_2406_05245
