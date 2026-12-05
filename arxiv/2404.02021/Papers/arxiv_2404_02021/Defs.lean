module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.TightTree
public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Hypergraph.Linear
public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Ramsey.TightCycleCover
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for "On Off-Diagonal Hypergraph Ramsey Numbers"

This module collects the core definitions from Conlon, Fox, Gunby, He, Mubayi, Suk, and
Verstraëte, *On Off-Diagonal Hypergraph Ramsey Numbers* (`arXiv:2404.02021`), built on the
canonical shared hypergraph carriers `TauCeti.UniformHypergraph`, `UniformHypergraph.shadow`,
`UniformHypergraph.tightCycle`, `UniformHypergraph.IsLinear`,
`UniformHypergraph.completeMultipartite`, and `UniformHypergraph.edgeRamseyNumber₂`.
-/

namespace Papers.arxiv_2404_02021

open TauCeti.UniformHypergraph Finset

/-- The complete balanced tripartite $3$-graph $K_{n,n,n}^{(3)}$. -/
public abbrev Knnn (n : ℕ) :
    TauCeti.UniformHypergraph 3 (Σ i : Fin 3, Fin (![n, n, n] i)) :=
  TauCeti.UniformHypergraph.completeMultipartite ![n, n, n]

/-- The complete unbalanced tripartite $3$-graph $K_{1,n,n}^{(3)}$. -/
public abbrev K1nn (n : ℕ) :
    TauCeti.UniformHypergraph 3 (Σ i : Fin 3, Fin (![1, n, n] i)) :=
  TauCeti.UniformHypergraph.completeMultipartite ![1, n, n]

/-- The complete $3$-uniform hypergraph $K_n^{(3)}$ on `Fin n`. -/
public abbrev Kn3 (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n) :=
  TauCeti.UniformHypergraph.complete 3 (Fin n)

/-- The off-diagonal $3$-uniform hypergraph Ramsey number $r(H_0, H_1)$. -/
public noncomputable abbrev ramsey3 {W₀ W₁ : Type*}
    (H₀ : TauCeti.UniformHypergraph 3 W₀) (H₁ : TauCeti.UniformHypergraph 3 W₁) : ℕ :=
  H₀.edgeRamseyNumber₂ H₁

public section

/-- The link $3$-graph $L_G$ of a simple graph $G$, with vertex set `Option V` (`none` is the apex)
and edge set `{{none, some u, some v} | G.Adj u v}`. -/
def linkHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : TauCeti.UniformHypergraph 3 (Option V) where
  edges :=
    ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).image
      fun p ↦ ({none, some p.1, some p.2} : Finset (Option V))
  edge_card := by
    intro e he
    rcases mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hne : u ≠ v := (mem_filter.mp huv).2.ne
    simp [Finset.card_insert_of_notMem, hne]

@[simp]
lemma mem_edges_linkHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Finset (Option V)} :
    e ∈ (linkHypergraph G).edges ↔ ∃ u v : V, G.Adj u v ∧ e = {none, some u, some v} := by
  simp [linkHypergraph, eq_comm]

/-- The link $3$-graph $L_n^{(3)}$ of the $n$-cycle $C_n$. -/
def linkCycle (n : ℕ) : TauCeti.UniformHypergraph 3 (Option (Fin n)) :=
  linkHypergraph (SimpleGraph.cycleGraph n)

lemma linkCycle_def (n : ℕ) : linkCycle n = linkHypergraph (SimpleGraph.cycleGraph n) := by rfl

/-- An oriented $3$-graph $G = (V, E)$: $E \subseteq V^3$ contains at most one of the six
permutations of any triple (in particular, all three coordinates of every edge are distinct). -/
structure OrientedThreeGraph (V : Type*) where
  /-- The set of oriented $3$-edges. -/
  edges : Finset (V × V × V)
  /-- Every oriented edge has three pairwise distinct coordinates. -/
  distinct_coords : ∀ t ∈ edges, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  /-- At most one of the six permutations of a triple lies in `edges`. -/
  no_other_perm : ∀ a b c : V, (a, b, c) ∈ edges →
    (a, c, b) ∉ edges ∧ (b, a, c) ∉ edges ∧ (b, c, a) ∉ edges ∧
    (c, a, b) ∉ edges ∧ (c, b, a) ∉ edges

/-- The underlying unordered $3$-uniform hypergraph of an oriented $3$-graph. -/
def OrientedThreeGraph.toUniformHypergraph {V : Type*} [DecidableEq V]
    (G : OrientedThreeGraph V) : TauCeti.UniformHypergraph 3 V where
  edges := G.edges.image fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V)
  edge_card := by
    intro e he
    rcases mem_image.mp he with ⟨⟨a, b, c⟩, ht, rfl⟩
    obtain ⟨hab, hbc, hac⟩ := G.distinct_coords (a, b, c) ht
    simp [Finset.card_insert_of_notMem, hab, hbc, hac]

@[simp]
lemma OrientedThreeGraph.mem_toUniformHypergraph_edges {V : Type*} [DecidableEq V]
    {G : OrientedThreeGraph V} {e : Finset V} :
    e ∈ G.toUniformHypergraph.edges ↔ ∃ t ∈ G.edges, ({t.1, t.2.1, t.2.2} : Finset V) = e := by
  simp [OrientedThreeGraph.toUniformHypergraph]

/-- A pair homomorphism from an ordered $3$-graph $H$ to an oriented $3$-graph $G$: a map
`f : Finset V → W` sending every edge $u < v < w$ of $H$ to `(f {u,v}, f {v,w}, f {w,u}) ∈ G.edges`.
-/
def IsPairHom {V W : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (G : OrientedThreeGraph W) (f : Finset V → W) : Prop :=
  ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
    (f {u, v}, f {v, w}, f {w, u}) ∈ G.edges

lemma isPairHom_iff {V W : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {G : OrientedThreeGraph W} {f : Finset V → W} :
    IsPairHom H G f ↔
      ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
        (f {u, v}, f {v, w}, f {w, u}) ∈ G.edges := by
  rfl

/-- The ordered triple `(f {u, v}, f {v, w}, f {w, u})` associated to a $3$-element edge `e`
with sorted vertices `u < v < w`. -/
def pairHomEdgeOfFinset {V W : Type*} [LinearOrder V] [DecidableEq V]
    (f : Finset V → W) (e : Finset V) (he : #e = 3) : W × W × W :=
  let p := e.orderEmbOfFin he
  (f {p 0, p 1}, f {p 1, p 2}, f {p 2, p 0})

lemma pairHomEdgeOfFinset_def {V W : Type*} [LinearOrder V] [DecidableEq V]
    (f : Finset V → W) (e : Finset V) (he : #e = 3) :
    pairHomEdgeOfFinset f e he =
      (f {e.orderEmbOfFin he 0, e.orderEmbOfFin he 1},
       f {e.orderEmbOfFin he 1, e.orderEmbOfFin he 2},
       f {e.orderEmbOfFin he 2, e.orderEmbOfFin he 0}) := by rfl

/-- The image vertex set `f(∂H)` of a map `f : Finset V → W`. -/
def pairHomVerts {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) : Finset W :=
  H.shadow.image f

lemma pairHomVerts_def {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) :
    pairHomVerts H f = H.shadow.image f := by rfl

/-- The image oriented edge set `f(E(H))` of a map `f : Finset V → W`. -/
def pairHomEdges {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) : Finset (W × W × W) :=
  H.edges.attach.image fun e ↦ pairHomEdgeOfFinset f e.1 (H.edge_card e.1 e.2)

lemma pairHomEdges_def {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) :
    pairHomEdges H f =
      H.edges.attach.image fun e ↦ pairHomEdgeOfFinset f e.1 (H.edge_card e.1 e.2) := by rfl

/-- Restrict a $3$-graph `H` to a subset `S ⊆ H.edges` of its edges. -/
def subHypergraph {V : Type*} (H : TauCeti.UniformHypergraph 3 V)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) : TauCeti.UniformHypergraph 3 V where
  edges := S
  edge_card := fun e he ↦ H.edge_card e (hS he)

@[simp]
lemma subHypergraph_edges {V : Type*} (H : TauCeti.UniformHypergraph 3 V)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) :
    (subHypergraph H S hS).edges = S := by rfl

/-- Maximum edge-to-vertex ratio `max_{H' ⊆ H, H' nonempty} e(f(H')) / v(f(H'))`. -/
def pairHomMaxDensity {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) : ℚ :=
  if hne : (H.edges.powerset.erase ∅).Nonempty then
    ((H.edges.powerset.erase ∅).attach.image fun S ↦
      let H' := subHypergraph H S.1 (mem_powerset.mp (mem_erase.mp S.2).2)
      (#(pairHomEdges H' f) : ℚ) / (#(pairHomVerts H' f) : ℚ)).max'
        (by simpa using hne)
  else 0

lemma pairHomMaxDensity_def {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) :
    pairHomMaxDensity H f =
      if hne : (H.edges.powerset.erase ∅).Nonempty then
        ((H.edges.powerset.erase ∅).attach.image fun S ↦
          let H' := subHypergraph H S.1 (mem_powerset.mp (mem_erase.mp S.2).2)
          (#(pairHomEdges H' f) : ℚ) / (#(pairHomVerts H' f) : ℚ)).max'
            (by simpa using hne)
      else 0 := by rfl

/-- Whether a map `f : Finset V → W` induces an oriented $3$-graph on `W` (equivalently, is a pair
homomorphism from `H` to some oriented $3$-graph on `W`). -/
def IsValidPairMap {V W : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) : Prop :=
  (∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
    f {u, v} ≠ f {v, w} ∧ f {v, w} ≠ f {w, u} ∧ f {u, v} ≠ f {w, u}) ∧
  (∀ u₁ v₁ w₁ u₂ v₂ w₂ : V, u₁ < v₁ → v₁ < w₁ → u₂ < v₂ → v₂ < w₂ →
    ({u₁, v₁, w₁} : Finset V) ∈ H.edges → ({u₂, v₂, w₂} : Finset V) ∈ H.edges →
    ({f {u₁, v₁}, f {v₁, w₁}, f {w₁, u₁}} : Set W) =
      {f {u₂, v₂}, f {v₂, w₂}, f {w₂, u₂}} →
    (f {u₁, v₁}, f {v₁, w₁}, f {w₁, u₁}) = (f {u₂, v₂}, f {v₂, w₂}, f {w₂, u₂}))

lemma isValidPairMap_iff {V W : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {f : Finset V → W} :
    IsValidPairMap H f ↔
      (∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
        f {u, v} ≠ f {v, w} ∧ f {v, w} ≠ f {w, u} ∧ f {u, v} ≠ f {w, u}) ∧
      (∀ u₁ v₁ w₁ u₂ v₂ w₂ : V, u₁ < v₁ → v₁ < w₁ → u₂ < v₂ → v₂ < w₂ →
        ({u₁, v₁, w₁} : Finset V) ∈ H.edges → ({u₂, v₂, w₂} : Finset V) ∈ H.edges →
        ({f {u₁, v₁}, f {v₁, w₁}, f {w₁, u₁}} : Set W) =
          {f {u₂, v₂}, f {v₂, w₂}, f {w₂, u₂}} →
        (f {u₁, v₁}, f {v₁, w₁}, f {w₁, u₁}) = (f {u₂, v₂}, f {v₂, w₂}, f {w₂, u₂})) := by
  rfl

/-- Extend a map defined on `H.shadow` to `Finset V` using a default element. -/
def extendShadowMap {V W : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (d : W) (g : H.shadow → W) (e : Finset V) : W :=
  if he : e ∈ H.shadow then g ⟨e, he⟩ else d

lemma extendShadowMap_of_mem {V W : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (d : W) (g : H.shadow → W)
    {e : Finset V} (he : e ∈ H.shadow) :
    extendShadowMap H d g e = g ⟨e, he⟩ := by
  simp [extendShadowMap, he]

/-- The ordered pair density `m_pair(H)` for a linearly ordered $3$-graph `H`. -/
noncomputable def mpairOrd {V : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : ℚ := by
  classical
  exact if hne : 0 < #H.shadow then
    let d : Fin #H.shadow := ⟨0, hne⟩
    let S := (Finset.univ : Finset (H.shadow → Fin #H.shadow)).filter
      fun g ↦ IsValidPairMap H (extendShadowMap H d g)
    if hS : S.Nonempty then
      (S.image fun g ↦ pairHomMaxDensity H (extendShadowMap H d g)).min'
        (hS.image _)
    else 0
  else 0

lemma mpairOrd_def {V : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) :
    mpairOrd H = by
      classical
      exact if hne : 0 < #H.shadow then
        let d : Fin #H.shadow := ⟨0, hne⟩
        let S := (Finset.univ : Finset (H.shadow → Fin #H.shadow)).filter
          fun g ↦ IsValidPairMap H (extendShadowMap H d g)
        if hS : S.Nonempty then
          (S.image fun g ↦ pairHomMaxDensity H (extendShadowMap H d g)).min'
            (hS.image _)
        else 0
      else 0 := by rfl

/-- The unordered pair density `m_pair(H)` of a finite $3$-graph `H`. -/
noncomputable def mpair {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : ℚ := by
  classical
  let _ : Fintype (V ≃ Fin (Fintype.card V)) := Fintype.ofFinite _
  let S : Finset (V ≃ Fin (Fintype.card V)) := Finset.univ
  exact if hS : S.Nonempty then
    (S.image fun σ : V ≃ Fin (Fintype.card V) ↦
      let _ : LinearOrder V := LinearOrder.lift' σ σ.injective
      mpairOrd H).min' (hS.image _)
  else 0

lemma mpair_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) :
    mpair H = by
      classical
      let _ : Fintype (V ≃ Fin (Fintype.card V)) := Fintype.ofFinite _
      let S : Finset (V ≃ Fin (Fintype.card V)) := Finset.univ
      exact if hS : S.Nonempty then
        (S.image fun σ : V ≃ Fin (Fintype.card V) ↦
          let _ : LinearOrder V := LinearOrder.lift' σ σ.injective
          mpairOrd H).min' (hS.image _)
      else 0 := by rfl

/-- A $3$-graph `G` contains a Berge cycle (of length `t ≥ 2`). -/
def HasBergeCycle {V : Type*} (G : TauCeti.UniformHypergraph 3 V) : Prop :=
  ∃ (t : ℕ) (_ : 2 ≤ t) (v : Fin t → V) (e : Fin t → Finset V),
    Function.Injective v ∧ Function.Injective e ∧
    (∀ i, e i ∈ G.edges) ∧
    ∀ i : Fin t, v i ∈ e i ∧ v ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ e i

lemma hasBergeCycle_iff {V : Type*} {G : TauCeti.UniformHypergraph 3 V} :
    HasBergeCycle G ↔
      ∃ (t : ℕ) (_ : 2 ≤ t) (v : Fin t → V) (e : Fin t → Finset V),
        Function.Injective v ∧ Function.Injective e ∧
        (∀ i, e i ∈ G.edges) ∧
        ∀ i : Fin t, v i ∈ e i ∧ v ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ e i := by
  rfl

/-- A $3$-graph is Berge-acyclic if it contains no Berge cycle. -/
def IsBergeAcyclic {V : Type*} (G : TauCeti.UniformHypergraph 3 V) : Prop :=
  ¬ HasBergeCycle G

lemma isBergeAcyclic_iff {V : Type*} {G : TauCeti.UniformHypergraph 3 V} :
    IsBergeAcyclic G ↔ ¬ HasBergeCycle G := by rfl

/-- A $3$-graph `H` is *avoidable* if every oriented $3$-graph `G` receiving a pair homomorphism
from `H` (under some ordering of `V`) contains a Berge cycle. -/
def IsAvoidable {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : Prop :=
  ∀ (_ : LinearOrder V) (n : ℕ) (G : OrientedThreeGraph (Fin n)) (f : Finset V → Fin n),
    IsPairHom H G f → HasBergeCycle G.toUniformHypergraph

lemma isAvoidable_iff {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} :
    IsAvoidable H ↔
      ∀ (_ : LinearOrder V) (n : ℕ) (G : OrientedThreeGraph (Fin n)) (f : Finset V → Fin n),
        IsPairHom H G f → HasBergeCycle G.toUniformHypergraph := by
  rfl

/-- A $3$-graph `H` is *$123$-inducible*. -/
def Is123Inducible {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : Prop :=
  ∃ (_ : LinearOrder V) (c : Finset V → Fin 3),
    ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
      c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2

lemma is123Inducible_iff {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} :
    Is123Inducible H ↔
      ∃ (_ : LinearOrder V) (c : Finset V → Fin 3),
        ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
          c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2 := by
  rfl

/-- A $3$-uniform pair construction `χ_{f,g}` of complexity `p` on `Fin N`. -/
def pairColoring (N p : ℕ) (f : Finset (Fin N) → Fin p)
    (g : Fin p → Fin p → Fin p → Bool) (e : Finset (Fin N)) : Bool :=
  if he : #e = 3 then
    let q := e.orderEmbOfFin he
    g (f {q 0, q 1}) (f {q 1, q 2}) (f {q 2, q 0})
  else false

lemma pairColoring_def (N p : ℕ) (f : Finset (Fin N) → Fin p)
    (g : Fin p → Fin p → Fin p → Bool) (e : Finset (Fin N)) :
    pairColoring N p f g e =
      if he : #e = 3 then
        let q := e.orderEmbOfFin he
        g (f {q 0, q 1}) (f {q 1, q 2}) (f {q 2, q 0})
      else false := by rfl

/-- Every pair construction of complexity `p` on `Fin N` has a red `G` (`false`) or blue `H`
(`true`). -/
def IsPairRamsey {U W : Type*} (N p : ℕ)
    (G : TauCeti.UniformHypergraph 3 U) (H : TauCeti.UniformHypergraph 3 W) : Prop :=
  ∀ (f : Finset (Fin N) → Fin p) (g : Fin p → Fin p → Fin p → Bool),
    G.Embeds ((Kn3 N).colorClass (pairColoring N p f g) false) ∨
    H.Embeds ((Kn3 N).colorClass (pairColoring N p f g) true)

lemma isPairRamsey_iff {U W : Type*} {N p : ℕ}
    {G : TauCeti.UniformHypergraph 3 U} {H : TauCeti.UniformHypergraph 3 W} :
    IsPairRamsey N p G H ↔
      ∀ (f : Finset (Fin N) → Fin p) (g : Fin p → Fin p → Fin p → Bool),
        G.Embeds ((Kn3 N).colorClass (pairColoring N p f g) false) ∨
        H.Embeds ((Kn3 N).colorClass (pairColoring N p f g) true) := by
  rfl

/-- The complexity-`p` pair-construction Ramsey number `r^p(G, H)`. -/
noncomputable def pairRamseyNumber {U W : Type*} (p : ℕ)
    (G : TauCeti.UniformHypergraph 3 U) (H : TauCeti.UniformHypergraph 3 W) : ℕ :=
  sInf {N : ℕ | IsPairRamsey N p G H}

lemma pairRamseyNumber_def {U W : Type*} (p : ℕ)
    (G : TauCeti.UniformHypergraph 3 U) (H : TauCeti.UniformHypergraph 3 W) :
    pairRamseyNumber p G H = sInf {N : ℕ | IsPairRamsey N p G H} := by rfl

/-- Highest differing binary digit `δ(u, v)` of two vertices `u, v : Fin (2 ^ m)`. -/
def stepDelta {m : ℕ} (u v : Fin (2 ^ m)) : ℕ :=
  Nat.log 2 (u.1 ^^^ v.1)

lemma stepDelta_def {m : ℕ} (u v : Fin (2 ^ m)) :
    stepDelta u v = Nat.log 2 (u.1 ^^^ v.1) := by rfl

/-- The stepping-up $2$-coloring `χ` on `Fin (2 ^ m)` induced by a simple graph `G` on `Fin m`:
a triple `v₁ < v₂ < v₃` is red (`false`) iff `δ(v₁, v₂) > δ(v₂, v₃)` and
`G.Adj δ(v₁, v₂) δ(v₂, v₃)`. -/
def steppingUpColoring {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (e : Finset (Fin (2 ^ m))) : Bool :=
  if he : #e = 3 then
    let q := e.orderEmbOfFin he
    let d₁ := stepDelta (q 0) (q 1)
    let d₂ := stepDelta (q 1) (q 2)
    if h : d₂ < d₁ ∧ d₁ < m ∧ d₂ < m then
      !(decide (G.Adj ⟨d₁, h.2.1⟩ ⟨d₂, h.2.2⟩))
    else true
  else true

lemma steppingUpColoring_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (e : Finset (Fin (2 ^ m))) :
    steppingUpColoring G e =
      if he : #e = 3 then
        let q := e.orderEmbOfFin he
        let d₁ := stepDelta (q 0) (q 1)
        let d₂ := stepDelta (q 1) (q 2)
        if h : d₂ < d₁ ∧ d₁ < m ∧ d₂ < m then
          !(decide (G.Adj ⟨d₁, h.2.1⟩ ⟨d₂, h.2.2⟩))
        else true
      else true := by rfl

/-- The minimum number of edges `m_k(F)` in an `F`-free $3$-graph with chromatic number at least
`k` (no proper `(k - 1)`-coloring). -/
noncomputable def minEdgesChromaticAtLeast {W : Type*}
    (F : TauCeti.UniformHypergraph 3 W) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (N : ℕ) (H : TauCeti.UniformHypergraph 3 (Fin N)),
    ¬ F.Embeds H ∧
    (∀ c : Fin N → Fin (k - 1), ¬ H.toHypergraph.IsProperColoring c) ∧
    #H.edges = m}

lemma minEdgesChromaticAtLeast_def {W : Type*}
    (F : TauCeti.UniformHypergraph 3 W) (k : ℕ) :
    minEdgesChromaticAtLeast F k =
      sInf {m : ℕ | ∃ (N : ℕ) (H : TauCeti.UniformHypergraph 3 (Fin N)),
        ¬ F.Embeds H ∧
        (∀ c : Fin N → Fin (k - 1), ¬ H.toHypergraph.IsProperColoring c) ∧
        #H.edges = m} := by rfl

/-- Conjecture 4.1 (`main.tex:837-839`): pair-construction Ramsey numbers capture a polynomial
power of `r(G, H)` at subpolynomial complexity `p = r(G, H)^{o(1)}`. -/
def PairConstructionComplexityConjecture : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ,
    ∀ (m₁ m₂ : ℕ) (G : TauCeti.UniformHypergraph 3 (Fin m₁))
      (H : TauCeti.UniformHypergraph 3 (Fin m₂)) (p : ℕ),
      R₀ ≤ ramsey3 G H →
      (ramsey3 G H : ℝ) ^ ε < (p : ℝ) →
      (ramsey3 G H : ℝ) ^ a ≤ (pairRamseyNumber p G H : ℝ)

/-- Conjecture 4.3 (`main.tex:866-868`): there exists a $3$-graph $H$ with
$r(H, K_n^{(3)}) = 2^{\Theta_H(n)}$. -/
def ExponentialHypergraphRamseyConjecture : Prop :=
  ∃ (m : ℕ) (H : TauCeti.UniformHypergraph 3 (Fin m)) (c C : ℝ),
    0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ)) ≤ (ramsey3 H (Kn3 n) : ℝ) ∧
      (ramsey3 H (Kn3 n) : ℝ) ≤ (2 : ℝ) ^ (C * (n : ℝ))

/-- Conjecture 4.6 (`main.tex:941-943`): for every $c > 0$ there exists $s$ with
$r(K_s^{(3)}, K_n^{(3)}) \ge 2^{\Omega_s(n^c)}$. -/
def CliquePolynomialExponentConjecture : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (s : ℕ) (c₀ : ℝ), 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (2 : ℝ) ^ (c₀ * (n : ℝ) ^ c) ≤ (ramsey3 (Kn3 s) (Kn3 n) : ℝ)

/-- Conjecture 4.7 (`main.tex:955-957`): there is an absolute constant $C > 0$ such that
$r(F, K_n^{(3)}) \le 2^{O_F(n^C)}$ for every linear $3$-graph $F$. -/
def LinearHypergraphRamseyConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (F : TauCeti.UniformHypergraph 3 (Fin k)),
    F.IsLinear → ∃ C_F : ℝ, 0 < C_F ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ramsey3 F (Kn3 n) : ℝ) ≤ (2 : ℝ) ^ (C_F * (n : ℝ) ^ C)

end

end Papers.arxiv_2404_02021
