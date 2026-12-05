module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Adrien Fradin, "On
   Constrained and k Shortest Paths", arXiv:2408.00899, https://arxiv.org/abs/2408.00899.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.Invariant
public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Papers.arxiv_2408_00899.Defs

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# SSSP Algorithms: Dijkstra, Relax/Path, Bellman-Ford, and Yen's Optimization

This module formalizes Sections I.1 and I.2 (`main.tex:368-502`) of Abderrahim Bendahi and
Adrien Fradin, *On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`):

* **Dijkstra's algorithm** (`alg:alg1`, `main.tex:375-405`): invariant, early-break correctness
  (`main.tex:373`), full correctness from `S = ∅`, a counterexample showing that the literal
  initialization `S ← {s}` (`main.tex:379`) leaves reachable vertices at `⊤`, and a bridge to
  `Cslib.Algorithms.Dijkstra.Instance`.
* **Relax and Path reconstruction** (`alg:alg2` at `main.tex:415-432` and `alg:alg3` at
  `main.tex:438-455`): exact `relaxWithPred` and `reconstructPath` procedures with shortest-path
  predecessor tree correctness.
* **Bellman-Ford** (`alg:alg2` at `main.tex:461-487`): bridged directly to
  `Cslib.Algorithms.Lean.BellmanFord.bellmanFord`.
* **Yen / Bannister–Eppstein Bellman-Ford improvements** (`main.tex:489-502`): edge partition
  `E = E₁(σ) ⊔ E₂(σ)` for an arbitrary vertex permutation `σ`, active-vertex filtering
  (`to_relax`/`queued`), early fixed-point termination, and sharp `⌈|V| / 2⌉`-pass convergence.
-/

public section

namespace Papers.arxiv_2408_00899

open TauCeti

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-- Initial distance vector: `0` at the source `s` and `⊤` elsewhere (`main.tex:386-391`). -/
def initDist [DecidableEq V] (s : V) : V → ENNReal :=
  Function.update (fun _ ↦ ⊤) s 0

@[simp]
theorem initDist_self [DecidableEq V] (s : V) : initDist s s = 0 := by
  simp [initDist]

@[simp]
theorem initDist_of_ne [DecidableEq V] {s v : V} (h : v ≠ s) : initDist s v = ⊤ := by
  simp [initDist, h]

/-! ### Section I.1: Dijkstra's algorithm (`main.tex:368-405`) -/

/-- Relax all outgoing edges of `u`: `d[k] ← min(d[k], d[u] + ω(u, k))` (`main.tex:398-401`). -/
def dijkstraRelaxOut [DecidableRel G.digraph.Adj] (d : V → ENNReal) (u : V) : V → ENNReal :=
  fun k ↦ if G.digraph.Adj u k then min (d k) (d u + (G.weight u k : ENNReal)) else d k

/-- Relaxing outgoing edges of `u` never increases any tentative distance. -/
theorem dijkstraRelaxOut_le [DecidableRel G.digraph.Adj] (d : V → ENNReal) (u k : V) :
    G.dijkstraRelaxOut d u k ≤ d k := by
  unfold dijkstraRelaxOut
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Loop invariant of Dijkstra's algorithm (`main.tex:375-405`) for visited set `S` and
tentative distance array `d`. -/
structure DijkstraInv (s : V) (S : Finset V) (d : V → ENNReal) : Prop where
  /-- The source has tentative distance `0`. -/
  source : d s = 0
  /-- Every tentative distance upper-bounds the true shortest-path distance. -/
  dist_le : ∀ v, G.dist s v ≤ d v
  /-- Visited vertices have exact shortest-path distances. -/
  eq_of_mem : ∀ v ∈ S, d v = G.dist s v
  /-- Every edge from a visited vertex to an unvisited vertex has been relaxed. -/
  relaxed : ∀ u ∈ S, ∀ v ∉ S, G.digraph.Adj u v → d v ≤ d u + (G.weight u v : ENNReal)

/-- Cut lemma: any walk from `s` to an unvisited vertex `v ∉ S` upper-bounds `d x` for some
unvisited vertex `x ∉ S`. -/
private theorem DijkstraInv.cut {s : V} {S : Finset V} {d : V → ENNReal}
    (h : G.DijkstraInv s S d) {v : V} (p : G.Walk s v) (hv : v ∉ S) :
    ∃ x ∉ S, d x ≤ (G.walkWeight p : ENNReal) := by
  classical
  induction p using Walk.induction with
  | nil =>
    exact ⟨s, hv, by simp [h.source]⟩
  | @cons a b p e ih =>
    rw [walkWeight_cons, ENNReal.coe_add]
    by_cases ha : a ∈ S
    · refine ⟨b, hv, ?_⟩
      calc d b ≤ d a + (G.weight a b : ENNReal) := h.relaxed a ha b hv e.down
        _ = G.dist s a + (G.weight a b : ENNReal) := by rw [h.eq_of_mem a ha]
        _ ≤ (G.walkWeight p : ENNReal) + (G.weight a b : ENNReal) :=
            add_le_add (G.dist_le_walkWeight p) le_rfl
    · obtain ⟨x, hx, hxp⟩ := ih ha
      exact ⟨x, hx, hxp.trans le_self_add⟩

/-- The Dijkstra invariant holds initially with `S = ∅` and `d = initDist s`. -/
theorem DijkstraInv.init [DecidableEq V] (s : V) :
    G.DijkstraInv s ∅ (initDist s) where
  source := initDist_self s
  dist_le v := by
    by_cases hv : v = s
    · subst hv; simp
    · simp [initDist_of_ne hv]
  eq_of_mem _ h := (Finset.notMem_empty _ h).elim
  relaxed _ h := (Finset.notMem_empty _ h).elim

/-- **Early-break optimality (`main.tex:373`)**: whenever `j ∈ V \ S` minimizes `d` over
unvisited vertices, its tentative distance is already exact (`d j = G.dist s j`). -/
theorem DijkstraInv.exact_of_min {s : V} {S : Finset V} {d : V → ENNReal}
    (h : G.DijkstraInv s S d) {j : V} (hj : j ∉ S) (hmin : ∀ v ∉ S, d j ≤ d v) :
    d j = G.dist s j := by
  apply le_antisymm _ (h.dist_le j)
  refine G.le_dist_of_forall fun p ↦ ?_
  obtain ⟨x, hx, hxp⟩ := h.cut G p hj
  exact (hmin x hx).trans hxp

/-- One iteration of Dijkstra's loop (`main.tex:392-402`) preserves the invariant. -/
theorem DijkstraInv.step [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {S : Finset V} {d : V → ENNReal} (h : G.DijkstraInv s S d)
    {j : V} (hj : j ∉ S) (hmin : ∀ v ∉ S, d j ≤ d v) :
    G.DijkstraInv s (insert j S) (G.dijkstraRelaxOut d j) := by
  have hexact : d j = G.dist s j := h.exact_of_min G hj hmin
  have hlower : ∀ v, G.dist s v ≤ G.dijkstraRelaxOut d j v := by
    intro v
    unfold dijkstraRelaxOut
    split_ifs with hadj
    · exact le_min (h.dist_le v) (hexact ▸ G.dist_le_dist_add_edge hadj)
    · exact h.dist_le v
  have hold : ∀ a ∈ S, G.dijkstraRelaxOut d j a = d a := fun a ha ↦
    le_antisymm (G.dijkstraRelaxOut_le d j a) (h.eq_of_mem a ha ▸ hlower a)
  have hself : G.dijkstraRelaxOut d j j = d j := by
    simp [dijkstraRelaxOut, G.loopless j]
  refine ⟨?_, hlower, ?_, ?_⟩
  · exact le_antisymm ((G.dijkstraRelaxOut_le d j s).trans h.source.le) zero_le
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hself.trans hexact
    · exact (hold a ha).trans (h.eq_of_mem a ha)
  · intro u hu v hv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [hself]
      simp only [dijkstraRelaxOut, hadj, ↓reduceIte]
      exact min_le_right _ _
    · rw [hold u hu]
      have hvS : v ∉ S := fun hmem ↦ hv (Finset.mem_insert_of_mem hmem)
      exact (G.dijkstraRelaxOut_le d j v).trans (h.relaxed u hu v hvS hadj)

/-- One step of Dijkstra's loop (`main.tex:392-402`): if `V \ S` is non-empty, select
`j ∈ argmin_{V \ S} d`, insert `j` into `S`, and relax outgoing edges of `j`. -/
noncomputable def dijkstraStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (st : Finset V × (V → ENNReal)) : Finset V × (V → ENNReal) :=
  if hne : (Finset.univ \ st.1).Nonempty then
    let j := (Finset.exists_min_image (Finset.univ \ st.1) st.2 hne).choose
    (insert j st.1, G.dijkstraRelaxOut st.2 j)
  else
    st

/-- Repaired Dijkstra execution (`S₀ = ∅`) running `|V|` iterations (`main.tex:375-405`). -/
noncomputable def dijkstraRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj] (s : V) :
    Finset V × (V → ENNReal) :=
  (G.dijkstraStep)^[Fintype.card V] (∅, initDist s)

/-- Literal Algorithm 1 execution (`S₀ = {s}`, `main.tex:379`) running `|V| - 1` iterations. -/
noncomputable def dijkstraLiteralRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) : Finset V × (V → ENNReal) :=
  (G.dijkstraStep)^[Fintype.card V - 1] ({s}, initDist s)

/-- Cardinality increases by `1` at each `dijkstraStep` while `S ≠ univ`. -/
private theorem card_dijkstraStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (st : Finset V × (V → ENNReal)) :
    (G.dijkstraStep st).1.card = min (st.1.card + 1) (Fintype.card V) := by
  unfold dijkstraStep
  split_ifs with hne
  · set j := (Finset.exists_min_image (Finset.univ \ st.1) st.2 hne).choose
    have hj : j ∈ Finset.univ \ st.1 :=
      (Finset.exists_min_image (Finset.univ \ st.1) st.2 hne).choose_spec.1
    have hjnot : j ∉ st.1 := (Finset.mem_sdiff.mp hj).2
    rw [Finset.card_insert_of_notMem hjnot]
    have hlt : st.1.card < Fintype.card V := by
      have hsub : st.1 ⊂ Finset.univ :=
        Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨j, Finset.mem_univ j, hjnot⟩
      simpa using Finset.card_lt_card hsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have heq : st.1 = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hne
    simp [heq]

/-- **Correctness of Dijkstra's algorithm (`main.tex:375-405`, repaired `S₀ = ∅`)**: after `|V|`
iterations, every vertex `v ∈ V` satisfies `d[v] = G.dist s v`. -/
theorem dijkstraRun_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s v : V) : (G.dijkstraRun s).2 v = G.dist s v := by
  have hinv_card : ∀ k : ℕ,
      G.DijkstraInv s ((G.dijkstraStep)^[k] (∅, initDist s)).1
        ((G.dijkstraStep)^[k] (∅, initDist s)).2 ∧
      ((G.dijkstraStep)^[k] (∅, initDist s)).1.card = min k (Fintype.card V) := by
    intro k
    induction k with
    | zero =>
      exact ⟨DijkstraInv.init G s, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨hinv, hcard⟩
      refine ⟨?_, ?_⟩
      · unfold dijkstraStep
        split_ifs with hne
        · set j := (Finset.exists_min_image
            (Finset.univ \ ((G.dijkstraStep)^[k] (∅, initDist s)).1)
            ((G.dijkstraStep)^[k] (∅, initDist s)).2 hne).choose
          have hspec := (Finset.exists_min_image
            (Finset.univ \ ((G.dijkstraStep)^[k] (∅, initDist s)).1)
            ((G.dijkstraStep)^[k] (∅, initDist s)).2 hne).choose_spec
          have hjnot : j ∉ ((G.dijkstraStep)^[k] (∅, initDist s)).1 :=
            (Finset.mem_sdiff.mp hspec.1).2
          have hmin : ∀ w ∉ ((G.dijkstraStep)^[k] (∅, initDist s)).1,
              ((G.dijkstraStep)^[k] (∅, initDist s)).2 j ≤
              ((G.dijkstraStep)^[k] (∅, initDist s)).2 w := fun w hw ↦
            hspec.2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
          exact hinv.step G hjnot hmin
        · exact hinv
      · rw [G.card_dijkstraStep, hcard]
        omega
  obtain ⟨hinv, hcard⟩ := hinv_card (Fintype.card V)
  have hall : (G.dijkstraRun s).1 = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [dijkstraRun] using hcard)
  exact hinv.eq_of_mem v (hall ▸ Finset.mem_univ v)

/-- **Formalization note counterexample (`main.tex:379`, Algorithm 1)**: initializing `S ← {s}`
before relaxing edges out of `s` causes `s` never to be popped, leaving every other reachable
vertex at distance `⊤`. Here on the 2-vertex graph `0 → 1` of weight `1`, `dijkstraLiteralRun`
returns `⊤` for vertex `1` whereas `dist 0 1 = 1`. -/
theorem dijkstra_literal_init_counterexample :
    ∃ (G : WeightedDigraph (Fin 2)) (_ : DecidableRel G.digraph.Adj),
      (G.dijkstraLiteralRun 0).2 1 = ⊤ ∧ G.dist 0 1 = 1 := by
  let G : WeightedDigraph (Fin 2) :=
    { digraph := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
      loopless := by intro v ⟨h0, h1⟩; omega
      weight := fun _ _ ↦ 1 }
  have hdec : DecidableRel G.digraph.Adj := fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))
  refine ⟨G, hdec, ?_, ?_⟩
  · have hstep : G.dijkstraLiteralRun 0 = G.dijkstraStep ({0}, initDist 0) := by
      simp [dijkstraLiteralRun]
    rw [hstep]
    unfold dijkstraStep
    have hne : (Finset.univ \ ({0} : Finset (Fin 2))).Nonempty := ⟨1, by decide⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    set j := (Finset.exists_min_image (Finset.univ \ ({0} : Finset (Fin 2)))
      (initDist (0 : Fin 2)) hne).choose
    have hjmem : j ∈ Finset.univ \ ({0} : Finset (Fin 2)) :=
      (Finset.exists_min_image (Finset.univ \ ({0} : Finset (Fin 2)))
        (initDist (0 : Fin 2)) hne).choose_spec.1
    have hj1 : j = 1 := by
      have hne0 : j ≠ 0 := by simpa using (Finset.mem_sdiff.mp hjmem).2
      ext
      have hlt := j.2
      have hval0 : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      omega
    simp [dijkstraRelaxOut, G, hj1, initDist]
  · apply le_antisymm
    · have hadj : G.digraph.Adj 0 1 := ⟨rfl, rfl⟩
      let p : G.Walk 0 1 := (ArrowWalk.nil (0 : Fin 2)).cons ⟨hadj⟩
      calc G.dist 0 1 ≤ (G.walkWeight p : ENNReal) := G.dist_le_walkWeight p
        _ = 1 := by simp [p, G]
    · refine G.le_dist_of_forall fun p ↦ ?_
      cases p with
      | @cons u _ q e =>
        have h0 : u = 0 := e.down.1
        rw [walkWeight_cons]
        simp [G]

/-- Bridge to upstream `Cslib.Algorithms.Dijkstra.Instance`: any `ℕ`-weighted digraph on `Fin n`
induces a `Cslib.Algorithms.Dijkstra.Instance` whose `ℕ∞` distance equals `G.dist` under the
canonical embedding `ENat.toENNReal`. -/
@[expose]
def toCslibDijkstraInstance {n : ℕ} (G : WeightedDigraph (Fin n))
    [DecidableRel G.digraph.Adj] (w : Fin n → Fin n → ℕ) (s : Fin n) :
    Cslib.Algorithms.Dijkstra.Instance where
  n := n
  weight := fun u v ↦ if G.digraph.Adj u v then some (w u v) else none
  source := s

/-- For an `ℕ`-weighted digraph on `Fin n`, `Cslib.Algorithms.Dijkstra.Instance.dist` agrees with
`WeightedDigraph.dist`. -/
theorem toCslibDijkstraInstance_dist_eq {n : ℕ} (G : WeightedDigraph (Fin n))
    [DecidableRel G.digraph.Adj] (w : Fin n → Fin n → ℕ)
    (hw : ∀ u v, G.digraph.Adj u v → G.weight u v = (w u v : NNReal)) (s v : Fin n) :
    ENat.toENNReal ((G.toCslibDijkstraInstance w s).dist s v) = G.dist s v := by
  let I := G.toCslibDijkstraInstance w s
  let ofFin : Fin n → I.Vertex := id
  let toFin : I.Vertex → Fin n := id
  change ENat.toENNReal (I.dist s v) = G.dist s v
  apply le_antisymm
  · refine G.le_dist_of_forall fun p ↦ ?_
    have hmap : ∀ {u : Fin n} (p : G.Walk s u),
        ∃ q : Quiver.Path (V := I.Vertex) (ofFin s) (ofFin u),
          ENat.toENNReal (q.addWeight I.arrowWeight) = (G.walkWeight p : ENNReal) := by
      intro u p
      induction p using Walk.induction with
      | nil =>
        refine ⟨Quiver.Path.nil, ?_⟩
        rw [Quiver.Path.addWeight_nil, walkWeight_nil]
        simp
      | @cons a b p e ih =>
        obtain ⟨q, hq⟩ := ih
        have hI : I.weight a b = some (w a b) := by simp [I, toCslibDijkstraInstance, e.down]
        let arrow : Quiver.Hom (V := I.Vertex) (ofFin a) (ofFin b) := ⟨w a b, hI⟩
        refine ⟨q.cons arrow, ?_⟩
        rw [Quiver.Path.addWeight_cons, ENat.toENNReal_add, hq, walkWeight_cons, ENNReal.coe_add,
          hw a b e.down]
        simp [arrow, Cslib.Algorithms.Dijkstra.Instance.arrowWeight]
    obtain ⟨q, hq⟩ := hmap p
    calc ENat.toENNReal (I.dist s v)
        ≤ ENat.toENNReal (q.addWeight I.arrowWeight) :=
          ENat.toENNRealOrderEmbedding.monotone (iInf_le _ q)
      _ = (G.walkWeight p : ENNReal) := hq
  · cases hI : I.dist s v with
    | top => simp
    | coe k =>
      have hex : ∃ q : Quiver.Path (V := I.Vertex) (ofFin s) (ofFin v),
          q.addWeight I.arrowWeight ≤ (k : ℕ∞) := by
        by_contra hall
        push Not at hall
        have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ I.dist s v := by
          refine le_iInf fun q ↦ ?_
          have hlt := hall q
          cases hq : q.addWeight I.arrowWeight with
          | top => exact le_top
          | coe m =>
            rw [hq, Nat.cast_lt] at hlt
            exact_mod_cast Nat.succ_le_of_lt hlt
        rw [hI] at hsucc
        have : k + 1 ≤ k := by exact_mod_cast hsucc
        omega
      obtain ⟨q, hqle⟩ := hex
      have hback : ∀ {u : I.Vertex} (q : Quiver.Path (V := I.Vertex) (ofFin s) u),
          ∃ p : G.Walk s (toFin u),
            (G.walkWeight p : ENNReal) = ENat.toENNReal (q.addWeight I.arrowWeight) := by
        intro u q
        induction q with
        | nil =>
          refine ⟨ArrowWalk.nil s, ?_⟩
          rw [Quiver.Path.addWeight_nil, walkWeight_nil]
          simp
        | @cons a b q e ih =>
          obtain ⟨p, hp⟩ := ih
          have hIe : I.weight (toFin a) (toFin b) = some e.1 := e.2
          have hadj : G.digraph.Adj (toFin a) (toFin b) := by
            by_contra hna
            simp [I, toCslibDijkstraInstance, hna] at hIe
          have heq : w (toFin a) (toFin b) = e.1 := by
            simpa [I, toCslibDijkstraInstance, hadj] using hIe
          refine ⟨p.cons ⟨hadj⟩, ?_⟩
          rw [walkWeight_cons, ENNReal.coe_add, hp, Quiver.Path.addWeight_cons,
            ENat.toENNReal_add, hw (toFin a) (toFin b) hadj, heq]
          simp [Cslib.Algorithms.Dijkstra.Instance.arrowWeight]
      obtain ⟨p, hp⟩ := hback q
      calc G.dist s v ≤ (G.walkWeight p : ENNReal) := G.dist_le_walkWeight p
        _ = ENat.toENNReal (q.addWeight I.arrowWeight) := hp
        _ ≤ ENat.toENNReal (k : ℕ∞) := ENat.toENNRealOrderEmbedding.monotone hqle

/-! ### Section I.1: `Relax` (Algorithm 2) and `Path` (Algorithm 3) (`main.tex:415-455`) -/

/-- The `Relax(u, v, d, pred)` procedure (`alg:alg2`, `main.tex:415-432`): relaxes edge `(u, v)`,
updating `d[v]` and `pred[v]` and returning `true` iff a strict improvement occurred. -/
noncomputable def relaxWithPred [DecidableEq V] (u v : V) (d : V → ENNReal)
    (pred : V → Option V) : (V → ENNReal) × (V → Option V) × Bool :=
  if d u + (G.weight u v : ENNReal) < d v then
    (Function.update d v (d u + (G.weight u v : ENNReal)),
     Function.update pred v (some u), true)
  else
    (d, pred, false)

/-- Specification of `relaxWithPred` (`main.tex:420-428`). -/
theorem relaxWithPred_spec [DecidableEq V] (u v : V) (d : V → ENNReal) (pred : V → Option V) :
    ((G.relaxWithPred u v d pred).2.2 = true ↔ d u + (G.weight u v : ENNReal) < d v) ∧
    (G.relaxWithPred u v d pred).1 v = min (d v) (d u + (G.weight u v : ENNReal)) ∧
    (d u + (G.weight u v : ENNReal) < d v → (G.relaxWithPred u v d pred).2.1 v = some u) := by
  unfold relaxWithPred
  split_ifs with h
  · refine ⟨by simp [h], ?_, fun _ ↦ by simp⟩
    simp [min_eq_right h.le]
  · refine ⟨by simp [h], ?_, fun hlt ↦ (h hlt).elim⟩
    simp [min_eq_left (not_lt.mp h)]

/-- Inner while-loop of `Path(s, t, pred)` (`alg:alg3`, `main.tex:445-449`), accumulating
vertices in reverse order from `t` back to `s`. -/
def reconstructPathLoop [DecidableEq V] (s : V) (pred : V → Option V) :
    ℕ → V → List V → List V
  | 0, t, acc => acc ++ [t]
  | fuel + 1, t, acc =>
    if s = t then acc ++ [s]
    else
      match pred t with
      | some u => reconstructPathLoop s pred fuel u (acc ++ [t])
      | none => acc ++ [t]

/-- The `Path(s, t, pred)` procedure (`alg:alg3`, `main.tex:438-455`): follows predecessors from
`t` back to `s` and reverses the resulting vertex list. -/
def reconstructPath [DecidableEq V] (s t : V) (pred : V → Option V) (fuel : ℕ) : List V :=
  (reconstructPathLoop s pred fuel t []).reverse

/-- A valid shortest-path predecessor tree rooted at `s`: `pred s = none` and every reachable
`v ≠ s` has a tight predecessor of strictly smaller hop-depth. -/
def IsShortestPathPredTree [Fintype V] (s : V) (pred : V → Option V) : Prop :=
  pred s = none ∧
  ∃ rank : V → ℕ, rank s = 0 ∧ (∀ v, rank v < Fintype.card V) ∧
    ∀ v, v ≠ s → G.dist s v ≠ ⊤ →
      ∃ u, pred v = some u ∧ G.digraph.Adj u v ∧
        G.dist s v = G.dist s u + (G.weight u v : ENNReal) ∧ rank u < rank v

/-- Extract the penultimate vertex of a non-empty walk. -/
private def walkLastPred {s : V} : ∀ {v : V}, G.Walk s v → Option V := by
  let _ : Quiver V := ⟨G.digraph.AdjHom⟩
  intro v p
  cases p with
  | nil => exact none
  | @cons u _ _ _ => exact some u

/-- Every finite non-negatively weighted digraph admits a shortest-path predecessor tree
rooted at `s` (`main.tex:408`). -/
theorem exists_isShortestPathPredTree [Fintype V] (s : V) :
    ∃ pred : V → Option V, G.IsShortestPathPredTree s pred := by
  classical
  have hminHop : ∀ v : V, G.dist s v ≠ ⊤ →
      ∃ p : G.Walk s v, p.IsPath ∧ (G.walkWeight p : ENNReal) = G.dist s v ∧
        ∀ q : G.Walk s v, (G.walkWeight q : ENNReal) = G.dist s v → p.length ≤ q.length := by
    intro v hv
    obtain ⟨p₀, hp₀p, hp₀w⟩ := G.exists_isPath_dist_eq (G.dist_ne_top_iff.1 hv)
    have : Finite {p : G.Walk s v // p.length ≤ Fintype.card V} :=
      G.finite_walk_length_le s v (Fintype.card V)
    let S : Set {p : G.Walk s v // p.length ≤ Fintype.card V} :=
      {p | p.1.IsPath ∧ (G.walkWeight p.1 : ENNReal) = G.dist s v}
    have hSfin : S.Finite := Set.toFinite S
    have hSne : hSfin.toFinset.Nonempty :=
      ⟨⟨p₀, (G.isPath_length_lt_card hp₀p).le⟩, hSfin.mem_toFinset.2 ⟨hp₀p, hp₀w⟩⟩
    obtain ⟨p, hpS, hpmin⟩ :=
      Finset.exists_min_image hSfin.toFinset (fun x ↦ x.1.length) hSne
    obtain ⟨hpp, hpw⟩ := hSfin.mem_toFinset.1 hpS
    refine ⟨p.1, hpp, hpw, fun q hqw ↦ ?_⟩
    obtain ⟨q', hq'p, hq'w, hq'l, _⟩ := G.exists_isPath_le q
    have hq'dist : (G.walkWeight q' : ENNReal) = G.dist s v :=
      le_antisymm ((ENNReal.coe_le_coe.2 hq'w).trans hqw.le) (G.dist_le_walkWeight q')
    have hle : p.1.length ≤ q'.length :=
      hpmin ⟨q', (G.isPath_length_lt_card hq'p).le⟩ (hSfin.mem_toFinset.2 ⟨hq'p, hq'dist⟩)
    exact hle.trans hq'l
  let rank : V → ℕ := fun v ↦
    if hv : G.dist s v ≠ ⊤ then (hminHop v hv).choose.length else 0
  let pred : V → Option V := fun v ↦
    if hvs : v = s then none
    else if hv : G.dist s v ≠ ⊤ then G.walkLastPred (hminHop v hv).choose
    else none
  refine ⟨pred, ?_, rank, ?_, ?_, ?_⟩
  · simp [pred]
  · have hs : G.dist s s ≠ ⊤ := by simp
    change (if hv : G.dist s s ≠ ⊤ then (hminHop s hv).choose.length else 0) = 0
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    have hle := (hminHop s hs).choose_spec.2.2 (ArrowWalk.nil s) (by simp)
    exact Nat.eq_zero_of_le_zero hle
  · intro v
    change (if hv : G.dist s v ≠ ⊤ then (hminHop v hv).choose.length else 0) < Fintype.card V
    by_cases hv : G.dist s v ≠ ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hv)]
      exact G.isPath_length_lt_card (hminHop v hv).choose_spec.1
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      exact Fintype.card_pos_iff.2 ⟨v⟩
  · intro v hvs hv
    have hspec := (hminHop v hv).choose_spec
    generalize hp : (hminHop v hv).choose = p at hspec
    cases p with
    | nil => exact (hvs rfl).elim
    | @cons u _ q e =>
      change G.Walk s u at q
      change G.digraph.AdjHom u v at e
      have hqopt : (G.walkWeight q : ENNReal) = G.dist s u := by
        have hcomp : q.comp ((ArrowWalk.nil u).cons e) = q.cons e := rfl
        have hopt : (G.walkWeight (q.comp ((ArrowWalk.nil u).cons e)) : ENNReal) = G.dist s v := by
          simpa [hcomp] using hspec.2.1
        exact G.prefix_is_shortest q ((ArrowWalk.nil u).cons e) hopt
      have hu : G.dist s u ≠ ⊤ := G.dist_ne_top_iff.2 ⟨q⟩
      have hranku : rank u ≤ q.length := by
        change (if hv : G.dist s u ≠ ⊤ then (hminHop u hv).choose.length else 0) ≤ q.length
        rw [dite_eq_left_of_eq_true (eq_true hu)]
        exact (hminHop u hu).choose_spec.2.2 q hqopt
      have hrankv : rank v = q.length + 1 := by
        change (if hv : G.dist s v ≠ ⊤ then (hminHop v hv).choose.length else 0) = q.length + 1
        rw [dite_eq_left_of_eq_true (eq_true hv), hp]
        rfl
      refine ⟨u, ?_, e.down, ?_, by omega⟩
      · change (if hvs : v = s then none
          else if hv : G.dist s v ≠ ⊤ then G.walkLastPred (hminHop v hv).choose
          else none) = some u
        rw [dite_eq_right_of_eq_false (eq_false hvs), dite_eq_left_of_eq_true (eq_true hv), hp]
        rfl
      · rw [← hspec.2.1, walkWeight_cons, ENNReal.coe_add, hqopt]

/-- **Correctness of `Path` (`alg:alg3`, `main.tex:438-455`)**: given any shortest-path
predecessor tree rooted at `s` and a reachable target `t`, `reconstructPath s t pred |V|`
produces the vertex list of a simple shortest path from `s` to `t`. -/
theorem reconstructPath_correct [Fintype V] [DecidableEq V] {s t : V}
    {pred : V → Option V} (htree : G.IsShortestPathPredTree s pred) (ht : G.dist s t ≠ ⊤) :
    ∃ p : G.Walk s t, p.IsPath ∧ (G.walkWeight p : ENNReal) = G.dist s t ∧
      p.vertices = reconstructPath s t pred (Fintype.card V) := by
  obtain ⟨_, rank, _, hrlt, hstep⟩ := htree
  have hacc : ∀ (k : ℕ) (v : V) (acc : List V),
      G.dist s v ≠ ⊤ → rank v ≤ k →
      ∃ p : G.Walk s v, (G.walkWeight p : ENNReal) = G.dist s v ∧
        (∀ x ∈ p.vertices, rank x ≤ rank v) ∧
        p.IsPath ∧
        (reconstructPathLoop s pred k v acc).reverse = p.vertices ++ acc.reverse := by
    intro k
    induction k with
    | zero =>
      intro v acc hv hrv
      by_cases hvs : v = s
      · subst hvs
        refine ⟨ArrowWalk.nil v, by simp, ?_, ArrowWalk.isPath_nil v, ?_⟩
        · simp
        · simp [reconstructPathLoop]
      · obtain ⟨u, _, _, _, hru⟩ := hstep v hvs hv
        omega
    | succ k ih =>
      intro v acc hv hrv
      by_cases hvs : v = s
      · subst hvs
        refine ⟨ArrowWalk.nil v, by simp, ?_, ArrowWalk.isPath_nil v, ?_⟩
        · simp
        · simp [reconstructPathLoop]
      · obtain ⟨u, hpred, hadj, hdist, hru⟩ := hstep v hvs hv
        have hu : G.dist s u ≠ ⊤ := by
          intro htop
          rw [htop, top_add] at hdist
          exact hv hdist
        obtain ⟨q, hqw, hqle, hqp, hqrev⟩ := ih u (acc ++ [v]) hu (by omega)
        let p : G.Walk s v := q.cons ⟨hadj⟩
        have hvnot : v ∉ q.vertices := fun hmem ↦ (hru.not_ge (hqle v hmem))
        have hpp : p.IsPath := by
          rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
            List.nodup_append]
          refine ⟨(ArrowWalk.isPath_def q).1 hqp, List.nodup_singleton v, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hvnot hx
        refine ⟨p, ?_, ?_, hpp, ?_⟩
        · rw [walkWeight_cons, ENNReal.coe_add, hqw, hdist]
        · intro x hx
          rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact (hqle x hx).trans hru.le
          · exact le_rfl
        · have hne : s ≠ v := Ne.symm hvs
          simp only [reconstructPathLoop, hne, ↓reduceIte, hpred]
          rw [hqrev, List.reverse_append, List.reverse_singleton,
            ArrowWalk.vertices_cons, List.concat_eq_append, List.append_assoc]
  have hrv : rank t ≤ Fintype.card V := (hrlt t).le
  obtain ⟨p, hpw, _, hpp, hprev⟩ := hacc (Fintype.card V) t [] ht hrv
  refine ⟨p, hpp, hpw, ?_⟩
  simpa [reconstructPath] using hprev.symm

/-! ### Section I.2: Bellman-Ford via `CslibFrontier` (`main.tex:458-487`) -/

/-- Convert `WithTop NNReal` to `ENNReal`. -/
def withTopToENNReal (x : WithTop NNReal) : ENNReal :=
  WithTop.recTopCoe ⊤ ENNReal.ofNNReal x

@[simp]
theorem withTopToENNReal_top : withTopToENNReal ⊤ = ⊤ := by
  unfold withTopToENNReal; rfl

/-- `withTopToENNReal` preserves finite non-negative real values. -/
theorem withTopToENNReal_coe (x : NNReal) : withTopToENNReal (x : WithTop NNReal) = x := by
  unfold withTopToENNReal; rfl

/-- Order-embedding monotonicity of `withTopToENNReal`. -/
theorem withTopToENNReal_le_iff {x y : WithTop NNReal} :
    withTopToENNReal x ≤ withTopToENNReal y ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe b =>
      simp only [withTopToENNReal_top, withTopToENNReal_coe, top_le_iff]
      exact ⟨fun h ↦ (ENNReal.coe_ne_top h).elim, fun h ↦ (WithTop.coe_ne_top h).elim⟩
  | coe a =>
    cases y with
    | top => exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
    | coe b =>
      simp only [withTopToENNReal_coe, ENNReal.coe_le_coe, WithTop.coe_le_coe]

/-- Adjacency-list representation of `G` compatible with `Cslib.Algorithms.Lean.BellmanFord`
(`main.tex:369, 461-487`). -/
noncomputable def toAdjList [Fintype V] [DecidableRel G.digraph.Adj] (u : V) : List (V × NNReal) :=
  (G.outNeighbors u).toList.map (fun v ↦ (v, G.weight u v))

/-- Membership characterization for `toAdjList`. -/
theorem mem_toAdjList_iff [Fintype V] [DecidableRel G.digraph.Adj] {u v : V} {w : NNReal} :
    (v, w) ∈ G.toAdjList u ↔ G.digraph.Adj u v ∧ w = G.weight u v := by
  simp only [toAdjList, List.mem_map, Finset.mem_toList, mem_outNeighbors, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨v, h, rfl, rfl⟩

/-- Bellman-Ford distances computed by upstream `Cslib.Algorithms.Lean.BellmanFord.distances`
(`alg:alg2`, `main.tex:461-487`). -/
noncomputable def bellmanFordRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s : V) : V → WithTop NNReal :=
  Cslib.Algorithms.Lean.BellmanFord.distances G.toAdjList Finset.univ.toList s

/-- A non-negatively weighted graph has no reachable negative cycle. -/
theorem not_negCycleReachable_toAdjList [Fintype V] [DecidableRel G.digraph.Adj] (s : V) :
    ¬ Cslib.Algorithms.Lean.BellmanFord.NegCycleReachable G.toAdjList s := by
  rintro ⟨v, _, c, hc⟩
  exact (not_lt.2 zero_le) hc

/-- Upstream `Cslib.Algorithms.Lean.BellmanFord.bellmanFord` returns
`some (G.bellmanFordRun s)`. -/
theorem bellmanFord_eq_some [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj] (s : V) :
    Cslib.Algorithms.Lean.BellmanFord.bellmanFord G.toAdjList Finset.univ.toList s =
      some (G.bellmanFordRun s) :=
  Cslib.Algorithms.Lean.BellmanFord.bellmanFord_eq_some
    (fun v ↦ Finset.mem_toList.2 (Finset.mem_univ v))
    (G.not_negCycleReachable_toAdjList s)

/-- **Correctness of Bellman-Ford (`alg:alg2`, `main.tex:461-487`)**: via upstream
`Cslib.Algorithms.Lean.BellmanFord.isShortestDist_of_bellmanFord_eq_some`, after `|V| - 1`
rounds, every vertex `v ∈ V` satisfies `d[v] = G.dist s v`. -/
theorem bellmanFord_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (s v : V) : withTopToENNReal (G.bellmanFordRun s v) = G.dist s v := by
  have hleast : Cslib.Algorithms.Lean.BellmanFord.IsShortestDist G.toAdjList s v
      (G.bellmanFordRun s v) :=
    Cslib.Algorithms.Lean.BellmanFord.isShortestDist_of_bellmanFord_eq_some
      (fun x ↦ Finset.mem_toList.2 (Finset.mem_univ x))
      (G.bellmanFord_eq_some s) v
  have hfwd : ∀ {u : V} (p : G.Walk s u),
      ∃ q : Cslib.Algorithms.Lean.BellmanFord.Walk G.toAdjList s u,
        Cslib.Algorithms.Lean.BellmanFord.walkWeight q = G.walkWeight p := by
    intro u p
    induction p using Walk.induction with
    | nil => exact ⟨Quiver.Path.nil, by simp⟩
    | @cons a b p e ih =>
      obtain ⟨q, hq⟩ := ih
      have hmem : (b, G.weight a b) ∈ G.toAdjList a := G.mem_toAdjList_iff.2 ⟨e.down, rfl⟩
      exact ⟨q.snoc hmem, by rw [Cslib.Algorithms.Lean.BellmanFord.walkWeight_snoc, hq,
        walkWeight_cons]⟩
  have hbwd : ∀ {u : V} (q : Cslib.Algorithms.Lean.BellmanFord.Walk G.toAdjList s u),
      ∃ p : G.Walk s u,
        G.walkWeight p = Cslib.Algorithms.Lean.BellmanFord.walkWeight q := by
    intro u q
    induction q using Cslib.Algorithms.Lean.BellmanFord.Walk.induction with
    | nil => exact ⟨ArrowWalk.nil s, by simp⟩
    | @snoc a b w q hmem ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨hadj, rfl⟩ := G.mem_toAdjList_iff.1 hmem
      exact ⟨p.cons ⟨hadj⟩, by rw [walkWeight_cons, hp,
        Cslib.Algorithms.Lean.BellmanFord.walkWeight_snoc]⟩
  apply le_antisymm
  · refine G.le_dist_of_forall fun p ↦ ?_
    obtain ⟨q, hq⟩ := hfwd p
    have hle : G.bellmanFordRun s v ≤ (G.walkWeight p : WithTop NNReal) := by
      rw [← hq]
      exact hleast.2 (Set.mem_insert_of_mem _ ⟨q, rfl⟩)
    exact withTopToENNReal_le_iff.2 hle
  · rcases hleast.1 with htop | ⟨q, hq⟩
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := hbwd q
      rw [← hq, withTopToENNReal_coe, ← hp]
      exact G.dist_le_walkWeight p

/-! ### Section I.2: Yen and Bannister–Eppstein improvements (`main.tex:489-502`) -/

/-- Forward edges `E₁(σ) = {(u, v) ∈ E : σ(u) < σ(v)}` under a vertex ordering `σ`
(`main.tex:496, 500`). -/
def forwardEdges [Fintype V] [DecidableRel G.digraph.Adj] (σ : V ≃ Fin (Fintype.card V)) :
    Finset (V × V) :=
  G.edges.filter (fun e ↦ σ e.1 < σ e.2)

/-- Backward edges `E₂(σ) = {(u, v) ∈ E : σ(u) > σ(v)}` under a vertex ordering `σ`
(`main.tex:496, 500`). -/
def backwardEdges [Fintype V] [DecidableRel G.digraph.Adj] (σ : V ≃ Fin (Fintype.card V)) :
    Finset (V × V) :=
  G.edges.filter (fun e ↦ σ e.2 < σ e.1)

/-- `E₁(σ)` and `E₂(σ)` are disjoint (`main.tex:495-500`). -/
theorem forwardEdges_disjoint_backwardEdges [Fintype V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) :
    Disjoint (G.forwardEdges σ) (G.backwardEdges σ) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [forwardEdges, backwardEdges, Finset.mem_filter] at h1 h2
  exact (lt_asymm h1.2) h2.2

/-- Because `G` is loopless, `E₁(σ) ∪ E₂(σ) = E` (`main.tex:495-500`). -/
theorem forwardEdges_union_backwardEdges [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) :
    G.forwardEdges σ ∪ G.backwardEdges σ = G.edges := by
  ext ⟨u, v⟩
  simp only [Finset.mem_union, forwardEdges, backwardEdges, Finset.mem_filter, mem_edges]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro huv
    have hne : u ≠ v := fun heq ↦ G.loopless u (heq ▸ huv)
    have hσne : σ u ≠ σ v := fun h ↦ hne (σ.injective h)
    rcases lt_or_gt_of_ne hσne with hlt | hgt
    · exact Or.inl ⟨huv, hlt⟩
    · exact Or.inr ⟨huv, hgt⟩

/-- Relax a single edge `(u, v)` on a distance array `d : V → ENNReal`. -/
def relaxEdge [DecidableEq V] (u v : V) (d : V → ENNReal) : V → ENNReal :=
  Function.update d v (min (d v) (d u + (G.weight u v : ENNReal)))

/-- Relaxing an edge never increases tentative distances. -/
theorem relaxEdge_le [DecidableEq V] (u v : V) (d : V → ENNReal) :
    G.relaxEdge u v d ≤ d := by
  intro x
  unfold relaxEdge
  by_cases hx : x = v
  · subst hx; simp
  · simp [hx]

/-- After relaxing `(u, v)`, `d'[v] ≤ d[u] + ω(u, v)`. -/
theorem relaxEdge_apply_le [DecidableEq V] (u v : V) (d : V → ENNReal) :
    G.relaxEdge u v d v ≤ d u + (G.weight u v : ENNReal) := by
  simp [relaxEdge]

/-- Relaxing an edge `(u, v)` is a no-op if `d[v] ≤ d[u] + ω(u, v)` (`main.tex:493`). -/
theorem relaxEdge_eq_self_of_le [DecidableEq V] {u v : V} {d : V → ENNReal}
    (h : d v ≤ d u + (G.weight u v : ENNReal)) : G.relaxEdge u v d = d := by
  funext x
  unfold relaxEdge
  by_cases hx : x = v
  · subst hx; simp [min_eq_left h]
  · simp [hx]

/-- When `d[u] + ω(u, v) < d[v]`, relaxing `(u, v)` replaces `d[v]` with `d[u] + ω(u, v)`. -/
theorem relaxEdge_eq_update_of_lt [DecidableEq V] {u v : V} {d : V → ENNReal}
    (h : d u + (G.weight u v : ENNReal) < d v) :
    G.relaxEdge u v d = Function.update d v (d u + (G.weight u v : ENNReal)) := by
  funext x
  unfold relaxEdge
  by_cases hx : x = v
  · subst hx; simp [min_eq_right h.le]
  · simp [hx]

/-- Soundness predicate for distance arrays: `d s = 0` and every finite estimate is realized by
a walk from `s`. -/
def IsSoundDist (s : V) (d : V → ENNReal) : Prop :=
  d s = 0 ∧ ∀ v (x : NNReal), d v = (x : ENNReal) → ∃ p : G.Walk s v, G.walkWeight p = x

/-- A sound distance vector assigns distance `0` to the source `s`. -/
theorem IsSoundDist.source {s : V} {d : V → ENNReal} (hd : G.IsSoundDist s d) : d s = 0 :=
  hd.1

/-- Every finite entry of a sound distance vector is realized by a walk from `s`. -/
theorem IsSoundDist.exists_walk {s : V} {d : V → ENNReal} (hd : G.IsSoundDist s d) {v : V}
    {x : NNReal} (hv : d v = (x : ENNReal)) : ∃ p : G.Walk s v, G.walkWeight p = x :=
  hd.2 v x hv

/-- `initDist s` is sound. -/
theorem isSoundDist_initDist [DecidableEq V] (s : V) : G.IsSoundDist s (initDist s) := by
  refine ⟨initDist_self s, fun v x hv ↦ ?_⟩
  by_cases hvs : v = s
  · subst hvs
    rw [initDist_self] at hv
    have hx : x = 0 := by exact_mod_cast hv.symm
    exact ⟨ArrowWalk.nil v, by simp [hx]⟩
  · rw [initDist_of_ne hvs] at hv
    exact (ENNReal.top_ne_coe hv).elim

/-- Every sound distance vector satisfies `G.dist s v ≤ d v`. -/
theorem IsSoundDist.dist_le {s : V} {d : V → ENNReal} (hd : G.IsSoundDist s d) (v : V) :
    G.dist s v ≤ d v := by
  cases h : d v with
  | top => exact le_top
  | coe x =>
    obtain ⟨p, hp⟩ := hd.2 v x h
    exact hp ▸ G.dist_le_walkWeight p

/-- Relaxing any graph edge preserves soundness. -/
theorem IsSoundDist.relaxEdge [DecidableEq V] {s u v : V} {d : V → ENNReal}
    (hd : G.IsSoundDist s d) (huv : G.digraph.Adj u v) :
    G.IsSoundDist s (G.relaxEdge u v d) := by
  refine ⟨le_antisymm ((G.relaxEdge_le u v d s).trans hd.1.le) zero_le, fun w x hw ↦ ?_⟩
  unfold WeightedDigraph.relaxEdge at hw
  by_cases hvw : w = v
  · subst hvw
    rw [Function.update_self] at hw
    rcases le_total (d w) (d u + (G.weight u w : ENNReal)) with hle | hle
    · rw [min_eq_left hle] at hw
      exact hd.2 w x hw
    · rw [min_eq_right hle] at hw
      cases hu : d u with
      | top =>
        rw [hu, top_add] at hw
        exact (ENNReal.top_ne_coe hw).elim
      | coe a =>
        rw [hu, ← ENNReal.coe_add, ENNReal.coe_inj] at hw
        obtain ⟨p, hp⟩ := hd.2 u a hu
        exact ⟨p.cons ⟨huv⟩, by rw [walkWeight_cons, hp, hw]⟩
  · rw [Function.update_of_ne hvw] at hw
    exact hd.2 w x hw

/-- **Early fixed-point termination (`main.tex:491`)**: if a sound distance array cannot be
strictly relaxed on any edge, then `d v = G.dist s v` for every vertex `v`. -/
theorem IsSoundDist.eq_dist_of_relaxed {s : V} {d : V → ENNReal} (hd : G.IsSoundDist s d)
    (hrel : ∀ u v, G.digraph.Adj u v → d v ≤ d u + (G.weight u v : ENNReal)) (v : V) :
    d v = G.dist s v := by
  apply le_antisymm _ (hd.dist_le G v)
  refine G.le_dist_of_forall fun p ↦ ?_
  induction p using Walk.induction with
  | nil => simp [hd.1]
  | @cons a b p e ih =>
    rw [walkWeight_cons, ENNReal.coe_add]
    exact (hrel a b e.down).trans (add_le_add ih le_rfl)

/-- Relax all outgoing edges of `u` belonging to a given edge subset `E₀`. -/
noncomputable def relaxFrom [DecidableEq V] (E₀ : Finset (V × V)) (u : V)
    (d : V → ENNReal) : V → ENNReal :=
  (E₀.filter (fun e ↦ e.1 = u)).toList.foldl (fun acc e ↦ G.relaxEdge e.1 e.2 acc) d

/-- `relaxFrom` never increases tentative distances. -/
theorem relaxFrom_le [DecidableEq V] (E₀ : Finset (V × V)) (u : V) (d : V → ENNReal) :
    G.relaxFrom E₀ u d ≤ d := by
  unfold relaxFrom
  exact List.foldlRecOn (motive := (· ≤ d)) _ _ le_rfl fun _ hb e _ ↦
    (G.relaxEdge_le e.1 e.2 _).trans hb

/-- `relaxFrom` preserves soundness when `E₀ ⊆ G.edges`. -/
theorem IsSoundDist.relaxFrom [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {E₀ : Finset (V × V)} (hE : E₀ ⊆ G.edges) (u : V) {d : V → ENNReal}
    (hd : G.IsSoundDist s d) : G.IsSoundDist s (G.relaxFrom E₀ u d) := by
  unfold WeightedDigraph.relaxFrom
  exact List.foldlRecOn (motive := G.IsSoundDist s) _ _ hd fun _ hb e he ↦
    hb.relaxEdge G (G.mem_edges.1 (hE (Finset.mem_filter.1 (Finset.mem_toList.1 he)).1))

/-- After `relaxFrom E₀ u d`, every edge `(u, v) ∈ E₀` satisfies `d'[v] ≤ d[u] + ω(u, v)`. -/
theorem relaxFrom_apply_le [DecidableEq V] {E₀ : Finset (V × V)} {u v : V}
    (he : (u, v) ∈ E₀) (d : V → ENNReal) :
    G.relaxFrom E₀ u d v ≤ d u + (G.weight u v : ENNReal) := by
  have hmem : (u, v) ∈ (E₀.filter (fun e ↦ e.1 = u)).toList :=
    Finset.mem_toList.2 (Finset.mem_filter.2 ⟨he, rfl⟩)
  suffices ∀ (l : List (V × V)), (u, v) ∈ l → ∀ (d' : V → ENNReal) (c : ENNReal),
      d' u ≤ c → l.foldl (fun acc e ↦ G.relaxEdge e.1 e.2 acc) d' v ≤ c + (G.weight u v : ENNReal)
    from this _ hmem d (d u) le_rfl
  intro l hl
  induction l with
  | nil => simp at hl
  | cons e l ih =>
    intro d' c hc
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hl with rfl | hl'
    · have hle : l.foldl (fun acc e ↦ G.relaxEdge e.1 e.2 acc) (G.relaxEdge u v d') ≤
          G.relaxEdge u v d' :=
        List.foldlRecOn (motive := (· ≤ G.relaxEdge u v d')) l _ le_rfl fun _ hb x _ ↦
          (G.relaxEdge_le x.1 x.2 _).trans hb
      exact (hle v).trans ((G.relaxEdge_apply_le u v d').trans (add_le_add hc le_rfl))
    · exact ih hl' _ c ((G.relaxEdge_le e.1 e.2 d' u).trans hc)

/-- **Active-vertex optimization (`main.tex:493`)**: if all outgoing edges of `u` in `E₀` are
already relaxed, calling `relaxFrom E₀ u` leaves `d` unchanged (so `u` need not be in
`to_relax`). -/
theorem relaxFrom_eq_self_of_inactive [DecidableEq V] {E₀ : Finset (V × V)} {u : V}
    {d : V → ENNReal} (h : ∀ v, (u, v) ∈ E₀ → d v ≤ d u + (G.weight u v : ENNReal)) :
    G.relaxFrom E₀ u d = d := by
  unfold relaxFrom
  exact List.foldlRecOn (motive := (· = d)) _ _ rfl fun _ hb e he ↦ by
    rw [hb]
    obtain ⟨heE, rfl⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 he)
    exact G.relaxEdge_eq_self_of_le (h e.2 heE)

/-- Forward sweep of Yen's pass: relax `E₁(σ)` for `u = σ⁻¹(0), …, σ⁻¹(n-1)` (`main.tex:497`). -/
noncomputable def yenForwardPass [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (d : V → ENNReal) : V → ENNReal :=
  (List.finRange (Fintype.card V)).foldl
    (fun acc i ↦ G.relaxFrom (G.forwardEdges σ) (σ.symm i) acc) d

/-- Backward sweep of Yen's pass: relax `E₂(σ)` for `u = σ⁻¹(n-1), …, σ⁻¹(0)` (`main.tex:497`). -/
noncomputable def yenBackwardPass [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (d : V → ENNReal) : V → ENNReal :=
  (List.finRange (Fintype.card V)).reverse.foldl
    (fun acc i ↦ G.relaxFrom (G.backwardEdges σ) (σ.symm i) acc) d

/-- One full Yen / Bannister–Eppstein pass: forward sweep on `E₁(σ)` followed by backward sweep
on `E₂(σ)` (`main.tex:495-501`). -/
noncomputable def yenPass [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (d : V → ENNReal) : V → ENNReal :=
  G.yenBackwardPass σ (G.yenForwardPass σ d)

/-- Helper: folding `relaxFrom` over a list never increases distances. -/
private theorem foldl_relaxFrom_le [DecidableEq V] (E₀ : Finset (V × V))
    (l : List V) (d : V → ENNReal) :
    l.foldl (fun acc u ↦ G.relaxFrom E₀ u acc) d ≤ d :=
  List.foldlRecOn (motive := (· ≤ d)) l _ le_rfl fun _ hb u _ ↦ (G.relaxFrom_le E₀ u _).trans hb

/-- Helper: folding `relaxFrom` over a list of vertices preserves soundness. -/
private theorem IsSoundDist.foldl_relaxFrom [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {E₀ : Finset (V × V)} (hE : E₀ ⊆ G.edges) (l : List V) {d : V → ENNReal}
    (hd : G.IsSoundDist s d) :
    G.IsSoundDist s (l.foldl (fun acc u ↦ G.relaxFrom E₀ u acc) d) :=
  List.foldlRecOn (motive := G.IsSoundDist s) l _ hd fun _ hb u _ ↦ hb.relaxFrom G hE u

/-- Helper: folding `relaxFrom` over a list of `Fin n` mapped by `σ.symm` equals folding over
the mapped vertex list. -/
private theorem foldl_map_relaxFrom [Fintype V] [DecidableEq V] (E₀ : Finset (V × V))
    (σ : V ≃ Fin (Fintype.card V)) (l : List (Fin (Fintype.card V))) (d : V → ENNReal) :
    l.foldl (fun acc i ↦ G.relaxFrom E₀ (σ.symm i) acc) d =
      (l.map σ.symm).foldl (fun acc u ↦ G.relaxFrom E₀ u acc) d := by
  rw [List.foldl_map]

/-- Single-sweep propagation for forward walks in `E₁(σ)`. -/
private theorem yenForwardPass_monotone_walk [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] (σ : V ≃ Fin (Fintype.card V)) {u v : V}
    (p : G.Walk u v) (hp : ∀ a ∈ p.arrows, σ a.1 < σ a.2.1) (d : V → ENNReal) :
    G.yenForwardPass σ d v ≤ d u + (G.walkWeight p : ENNReal) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ Fintype.card V) {w : V} (q : G.Walk u w),
      (∀ a ∈ q.arrows, σ a.1 < σ a.2.1) →
      (∀ a ∈ q.arrows, (σ a.1).1 < k) →
      ((List.finRange (Fintype.card V)).take k).foldl
        (fun acc i ↦ G.relaxFrom (G.forwardEdges σ) (σ.symm i) acc) d w ≤
        d u + (G.walkWeight q : ENNReal) := by
    intro k hk w q
    induction q using Walk.induction generalizing k with
    | nil =>
      intro _ _
      rw [walkWeight_nil, ENNReal.coe_zero, add_zero, G.foldl_map_relaxFrom]
      exact G.foldl_relaxFrom_le _ _ d u
    | @cons a b q e ih =>
      intro hdir hlt
      have he_dir : σ a < σ b := hdir ⟨a, b, e⟩ (by simp [ArrowWalk.arrows_cons])
      have he_lt : (σ a).1 < k := hlt ⟨a, b, e⟩ (by simp [ArrowWalk.arrows_cons])
      have hq_dir : ∀ x ∈ q.arrows, σ x.1 < σ x.2.1 := fun x hx ↦
        hdir x (by simp [ArrowWalk.arrows_cons, hx])
      have hq_lt : ∀ x ∈ q.arrows, (σ x.1).1 < (σ a).1 := by
        intro x hx
        have hstep : ∀ {y z : V} (r : G.Walk y z),
            (∀ t ∈ r.arrows, σ t.1 < σ t.2.1) →
            ∀ t ∈ r.arrows, σ t.1 < σ z := by
          intro y z r hr
          induction r using Walk.induction with
          | nil => intro t ht; simp [ArrowWalk.arrows_nil] at ht
          | @cons x₁ x₂ r' e' ihr =>
            intro t ht
            have hr' : ∀ t' ∈ r'.arrows, σ t'.1 < σ t'.2.1 := fun t' ht' ↦
              hr t' (by simp [ArrowWalk.arrows_cons, ht'])
            have he' : σ x₁ < σ x₂ := hr ⟨x₁, x₂, e'⟩ (by simp [ArrowWalk.arrows_cons])
            rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · exact (ihr hr' t ht).trans he'
            · exact he'
        exact hstep q hq_dir x hx
      have hsplit : (List.finRange (Fintype.card V)).take k =
          (List.finRange (Fintype.card V)).take (σ a).1 ++
          [σ a] ++
          ((List.finRange (Fintype.card V)).take k).drop ((σ a).1 + 1) := by
        have h2 : ((List.finRange (Fintype.card V)).take k).take ((σ a).1 + 1) =
            (List.finRange (Fintype.card V)).take (σ a).1 ++ [σ a] := by
          rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt he_lt),
            List.take_succ_eq_append_getElem (by simp)]
          simp
        calc (List.finRange (Fintype.card V)).take k
            = ((List.finRange (Fintype.card V)).take k).take ((σ a).1 + 1) ++
                ((List.finRange (Fintype.card V)).take k).drop ((σ a).1 + 1) :=
              (List.take_append_drop _ _).symm
          _ = (List.finRange (Fintype.card V)).take (σ a).1 ++ [σ a] ++
                ((List.finRange (Fintype.card V)).take k).drop ((σ a).1 + 1) := by rw [h2]
      rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Equiv.symm_apply_apply]
      rw [G.foldl_map_relaxFrom]
      refine (G.foldl_relaxFrom_le (G.forwardEdges σ) _ _ b).trans ?_
      have hmid := G.relaxFrom_apply_le (E₀ := G.forwardEdges σ) (u := a) (v := b)
        (Finset.mem_filter.2 ⟨G.mem_edges.2 e.down, he_dir⟩)
        (((List.finRange (Fintype.card V)).take (σ a).1).foldl
          (fun acc i ↦ G.relaxFrom (G.forwardEdges σ) (σ.symm i) acc) d)
      have hih := ih (σ a).1 (Nat.le_of_lt (σ a).2) hq_dir hq_lt
      rw [walkWeight_cons, ENNReal.coe_add, ← add_assoc]
      exact hmid.trans (add_le_add hih le_rfl)
  have htake : (List.finRange (Fintype.card V)).take (Fintype.card V) =
      List.finRange (Fintype.card V) := by
    rw [List.take_of_length_le (by simp)]
  simpa [yenForwardPass, htake] using hprefix (Fintype.card V) le_rfl p hp (fun a _ ↦ (σ a.1).2)

/-- Analogous single-sweep propagation for backward walks in `E₂(σ)`. -/
private theorem yenBackwardPass_monotone_walk [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] (σ : V ≃ Fin (Fintype.card V)) {u v : V}
    (p : G.Walk u v) (hp : ∀ a ∈ p.arrows, σ a.2.1 < σ a.1) (d : V → ENNReal) :
    G.yenBackwardPass σ d v ≤ d u + (G.walkWeight p : ENNReal) := by
  let revFin : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := Fin.revPerm
  let τ : V ≃ Fin (Fintype.card V) := σ.trans revFin
  have hrev_lt : ∀ x y : V, τ x < τ y ↔ σ y < σ x := by
    intro x y
    change Fin.rev (σ x) < Fin.rev (σ y) ↔ σ y < σ x
    exact Fin.rev_lt_rev
  have hbw_eq : G.backwardEdges σ = G.forwardEdges τ := by
    ext ⟨x, y⟩
    simp [backwardEdges, forwardEdges, hrev_lt]
  have hlist : (List.finRange (Fintype.card V)).reverse.map σ.symm =
      (List.finRange (Fintype.card V)).map τ.symm := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hlt : i < Fintype.card V := by simpa using hi₂
    simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
      List.getElem_finRange, Fin.cast_mk]
    have hsymm : τ.symm ⟨i, hlt⟩ = σ.symm (Fin.rev ⟨i, hlt⟩) := by
      apply τ.injective
      simp [τ, revFin]
    rw [hsymm]
    congr 1
    ext
    simp [Fin.rev]
    omega
  have hpass : G.yenBackwardPass σ d = G.yenForwardPass τ d := by
    unfold yenBackwardPass yenForwardPass
    rw [G.foldl_map_relaxFrom, G.foldl_map_relaxFrom, hbw_eq, hlist]
  rw [hpass]
  exact G.yenForwardPass_monotone_walk τ p (fun a ha ↦ (hrev_lt _ _).2 (hp a ha)) d

/-- Alternating half-steps of Yen's algorithm: odd steps run `yenForwardPass`, even positive steps
run `yenBackwardPass`. -/
private noncomputable def yenHalfSteps [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (s : V) : ℕ → V → ENNReal
  | 0 => initDist s
  | m + 1 =>
    if m % 2 = 0 then G.yenForwardPass σ (yenHalfSteps σ s m)
    else G.yenBackwardPass σ (yenHalfSteps σ s m)

/-- `2 * k` half-steps equal `k` full Yen passes. -/
private theorem yenHalfSteps_two_mul [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (s : V) (k : ℕ) :
    yenHalfSteps G σ s (2 * k) = (G.yenPass σ)^[k] (initDist s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, yenHalfSteps, yenHalfSteps]
    have hm1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hm0 : (2 * k) % 2 = 0 := by omega
    simp only [hm1, hm0, ↓reduceIte, ih, Function.iterate_succ_apply']
    rfl

/-- Half-steps are antitone in the step counter `m`. -/
private theorem yenHalfSteps_antitone [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (s : V) : Antitone (yenHalfSteps G σ s) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [yenHalfSteps]
  split_ifs
  · unfold yenForwardPass; rw [G.foldl_map_relaxFrom]; exact G.foldl_relaxFrom_le _ _ _
  · unfold yenBackwardPass; rw [G.foldl_map_relaxFrom]; exact G.foldl_relaxFrom_le _ _ _

/-- Odd half-step equation for `yenHalfSteps`. -/
private theorem yenHalfSteps_odd [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (s : V) (k : ℕ) :
    yenHalfSteps G σ s (2 * k + 1) = G.yenForwardPass σ (yenHalfSteps G σ s (2 * k)) := by
  have hm : (2 * k) % 2 = 0 := by omega
  simp only [yenHalfSteps, hm, ↓reduceIte]

/-- Even positive half-step equation for `yenHalfSteps`. -/
private theorem yenHalfSteps_even_succ [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (s : V) (k : ℕ) :
    yenHalfSteps G σ s (2 * k + 2) = G.yenBackwardPass σ (yenHalfSteps G σ s (2 * k + 1)) := by
  have hm : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [yenHalfSteps, hm, ↓reduceIte]

/-- **Sharp Yen / Bannister–Eppstein convergence (`main.tex:495-501`)**: for any vertex ordering
`σ : V ≃ Fin |V|`, running `⌈|V| / 2⌉ = (|V| + 1) / 2` Yen passes computes exact shortest-path
distances for all vertices `v ∈ V`. -/
theorem yenPass_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (s v : V) :
    ((G.yenPass σ)^[(Fintype.card V + 1) / 2] (initDist s)) v = G.dist s v := by
  have hsound : ∀ k, G.IsSoundDist s ((G.yenPass σ)^[k] (initDist s)) := by
    intro k
    induction k with
    | zero => exact G.isSoundDist_initDist s
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hf : G.IsSoundDist s (G.yenForwardPass σ ((G.yenPass σ)^[k] (initDist s))) := by
        unfold yenForwardPass
        rw [G.foldl_map_relaxFrom]
        exact ih.foldl_relaxFrom G (Finset.filter_subset _ _) _
      unfold yenPass yenBackwardPass
      rw [G.foldl_map_relaxFrom]
      exact hf.foldl_relaxFrom G (Finset.filter_subset _ _) _
  apply le_antisymm _ ((hsound _).dist_le G v)
  rw [← yenHalfSteps_two_mul G σ s]
  -- Each walk `p` of length `L` decomposes into a settled prefix plus a monotone trailing run
  -- captured within at most `L + 1` half-steps (and `0` when `L = 0`).
  have hrun : ∀ {u : V} (p : G.Walk s u),
      ∃ (m : ℕ) (x : V) (q : G.Walk s x) (r : G.Walk x u),
        (if p.length = 0 then m = 0 else m ≤ p.length + 1) ∧
        G.walkWeight q + G.walkWeight r = G.walkWeight p ∧
        (m = 0 → yenHalfSteps G σ s 0 u ≤ (G.walkWeight p : ENNReal)) ∧
        (∀ k, m = 2 * k + 1 →
          yenHalfSteps G σ s (2 * k) x ≤ (G.walkWeight q : ENNReal) ∧
          ∀ a ∈ r.arrows, σ a.1 < σ a.2.1) ∧
        (∀ k, m = 2 * k + 2 →
          yenHalfSteps G σ s (2 * k + 1) x ≤ (G.walkWeight q : ENNReal) ∧
          ∀ a ∈ r.arrows, σ a.2.1 < σ a.1) := by
    intro u p
    induction p using Walk.induction with
    | nil =>
      refine ⟨0, s, ArrowWalk.nil s, ArrowWalk.nil s, by simp, by simp, ?_, ?_, ?_⟩
      · intro _; simp [yenHalfSteps]
      · intro k hk; omega
      · intro k hk; omega
    | @cons a b p e ih =>
      obtain ⟨m, x, q, r, hm, hwt, h0, hodd, heven⟩ := ih
      have hab_ne : a ≠ b := fun h ↦ G.loopless a (h ▸ e.down)
      have hσ_ne : σ a ≠ σ b := fun h ↦ hab_ne (σ.injective h)
      have hm_le : m ≤ p.length + 1 := by
        split_ifs at hm with hp0
        · omega
        · exact hm
      have hcons_len : (p.cons e).length = p.length + 1 := Walk.length_cons G p e
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hp0 : yenHalfSteps G σ s 0 a ≤ (G.walkWeight p : ENNReal) := h0 rfl
        rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
        · refine ⟨1, a, p, (ArrowWalk.nil a).cons e, ?_, ?_,
            fun h ↦ by omega, ?_, fun k hk ↦ by omega⟩
          · rw [hcons_len]; simp
          · simp [walkWeight_cons]
          · intro k hk
            have hk0 : k = 0 := by omega
            subst hk0
            refine ⟨hp0, fun t ht ↦ ?_⟩
            simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
              List.mem_singleton] at ht
            subst ht; exact hlt
        · refine ⟨2, a, p, (ArrowWalk.nil a).cons e, ?_, ?_,
            fun h ↦ by omega, fun k hk ↦ by omega, ?_⟩
          · rw [hcons_len]; simp
          · simp [walkWeight_cons]
          · intro k hk
            have hk0 : k = 0 := by omega
            subst hk0
            refine ⟨(yenHalfSteps_antitone G σ s (Nat.zero_le 1) a).trans hp0, fun t ht ↦ ?_⟩
            simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
              List.mem_singleton] at ht
            subst ht; exact hgt
      · rcases Nat.even_or_odd m with ⟨k', hk'⟩ | ⟨k, rfl⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨k' - 1, by omega⟩
          obtain ⟨hq_le, hr_bwd⟩ := heven k rfl
          have hp_le : yenHalfSteps G σ s (2 * k + 2) a ≤ (G.walkWeight p : ENNReal) := by
            rw [yenHalfSteps_even_succ G σ s k, ← hwt, ENNReal.coe_add]
            exact (G.yenBackwardPass_monotone_walk σ r hr_bwd _).trans (add_le_add hq_le le_rfl)
          rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
          · refine ⟨2 * (k + 1) + 1, a, p, (ArrowWalk.nil a).cons e, ?_, ?_,
              fun h ↦ by omega, ?_, fun j hj ↦ by omega⟩
            · rw [hcons_len]; simp; omega
            · simp [walkWeight_cons]
            · intro j hj
              have hjk : j = k + 1 := by omega
              subst hjk
              refine ⟨hp_le, fun t ht ↦ ?_⟩
              simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
                List.mem_singleton] at ht
              subst ht; exact hlt
          · refine ⟨2 * k + 2, x, q, r.cons e, ?_, ?_,
              fun h ↦ by omega, fun j hj ↦ by omega, ?_⟩
            · rw [hcons_len]; simp; omega
            · rw [walkWeight_cons, walkWeight_cons, ← add_assoc, hwt]
            · intro j hj
              have hjk : j = k := by omega
              subst hjk
              refine ⟨hq_le, fun t ht ↦ ?_⟩
              rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ht
              rcases ht with ht | rfl
              · exact hr_bwd t ht
              · exact hgt
        · obtain ⟨hq_le, hr_fwd⟩ := hodd k rfl
          have hp_le : yenHalfSteps G σ s (2 * k + 1) a ≤ (G.walkWeight p : ENNReal) := by
            rw [yenHalfSteps_odd G σ s k, ← hwt, ENNReal.coe_add]
            exact (G.yenForwardPass_monotone_walk σ r hr_fwd _).trans (add_le_add hq_le le_rfl)
          rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
          · refine ⟨2 * k + 1, x, q, r.cons e, ?_, ?_,
              fun h ↦ by omega, ?_, fun j hj ↦ by omega⟩
            · rw [hcons_len]; simp; omega
            · rw [walkWeight_cons, walkWeight_cons, ← add_assoc, hwt]
            · intro j hj
              have hjk : j = k := by omega
              subst hjk
              refine ⟨hq_le, fun t ht ↦ ?_⟩
              rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ht
              rcases ht with ht | rfl
              · exact hr_fwd t ht
              · exact hlt
          · refine ⟨2 * k + 2, a, p, (ArrowWalk.nil a).cons e, ?_, ?_,
              fun h ↦ by omega, fun j hj ↦ by omega, ?_⟩
            · rw [hcons_len]; simp; omega
            · simp [walkWeight_cons]
            · intro j hj
              have hjk : j = k := by omega
              subst hjk
              refine ⟨hp_le, fun t ht ↦ ?_⟩
              simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
                List.mem_singleton] at ht
              subst ht; exact hgt
  refine G.le_dist_of_forall fun p ↦ ?_
  obtain ⟨q, hqp, hqw, _, _⟩ := G.exists_isPath_le p
  obtain ⟨m, x, q₁, r, hm, hwt, h0, hodd, heven⟩ := hrun q
  have hqlen : q.length < Fintype.card V := G.isPath_length_lt_card hqp
  have hm_bound : m ≤ 2 * ((Fintype.card V + 1) / 2) := by
    split_ifs at hm with hq0
    · omega
    · omega
  have hstep_q : yenHalfSteps G σ s m v ≤ (G.walkWeight q : ENNReal) := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact h0 rfl
    · rcases Nat.even_or_odd m with ⟨k', hk'⟩ | ⟨k, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨k' - 1, by omega⟩
        obtain ⟨hq₁, hr⟩ := heven k rfl
        rw [yenHalfSteps_even_succ G σ s k, ← hwt, ENNReal.coe_add]
        exact (G.yenBackwardPass_monotone_walk σ r hr _).trans (add_le_add hq₁ le_rfl)
      · obtain ⟨hq₁, hr⟩ := hodd k rfl
        rw [yenHalfSteps_odd G σ s k, ← hwt, ENNReal.coe_add]
        exact (G.yenForwardPass_monotone_walk σ r hr _).trans (add_le_add hq₁ le_rfl)
  calc yenHalfSteps G σ s (2 * ((Fintype.card V + 1) / 2)) v
      ≤ yenHalfSteps G σ s m v := yenHalfSteps_antitone G σ s hm_bound v
    _ ≤ (G.walkWeight q : ENNReal) := hstep_q
    _ ≤ (G.walkWeight p : ENNReal) := by exact_mod_cast hqw

end WeightedDigraph

end Papers.arxiv_2408_00899
