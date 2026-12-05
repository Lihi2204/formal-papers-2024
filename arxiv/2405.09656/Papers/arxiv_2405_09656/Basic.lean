module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Distance Critical Graphs: Definitions, Determining Pairs, and Basic Properties

This module formalizes Section 2 of Joshua Cooper and
Gabrielle Tauscheck, *Distance Critical Graphs* (`arXiv:2405.09656`).

## Main declarations

* `vertexDelete`: Vertex-deleted induced subgraph $G - v$.
* `IsDistanceCritical`: A simple graph $G$ is distance critical if for every $v \in V(G)$, there
  exist $x, y \in V(G - v)$ with $d_G(x, y) \neq d_{G - v}(x, y)$.
* `IsDeterminingPair`, `HasDeterminingPair`, `involvedInDetPair`: Determining pairs $\{a, b\}$
  for a vertex $v$ (distinct, nonadjacent vertices with unique common neighbor $v$).
* `IsEdgeMaximalDistanceCritical`: Edge-maximal distance criticality via single-edge addition
  $G \sqcup \mathrm{edge}(x, y)$.
* `isDistanceCritical_iff_forall_hasDeterminingPair`: Proposition `\label{prop:detpair}`
  (generalized to arbitrary simple graphs without connectedness), characterizing distance critical
  graphs via determining pairs.
* `IsDistanceCritical.two_le_degree`, `IsDistanceCritical.two_le_minDegree`,
  `IsDistanceCritical.two_le_encard_neighborSet`: Corollary `\label{cor:degatleast2}`, minimum
  degree at least $2$.
* `isDistanceCritical_iff_forall_connectedComponent`: Corollary `\label{cor: disconnected}`,
  componentwise decomposition.
* `not_isDistanceCritical_of_card_le_four`, `five_le_card_of_isDistanceCritical`,
  `IsDistanceCritical.nonempty_iso_cycleGraph_five`, `isDistanceCritical_cycleGraph`: Small-order
  bounds ($1 \le n \le 4$ impossible; $C_5$ unique up to isomorphism for $n = 5$; $C_n$ is
  distance critical for $n \ge 5$).
* `isDistanceCritical_dodecahedronGraph`: Figure `\label{fig:dodecahedron}`, distance criticality
  of `SimpleGraph.dodecahedronGraph` on $20$ vertices.

## Source correspondence

* `main.tex` (`\label{sec:preliminaries}`, lines 59–161):
  - Definition (lines 63–68): `vertexDelete`, `IsDistanceCritical`.
  - Definition (lines 72–73): `IsDeterminingPair`, `HasDeterminingPair`, `involvedInDetPair`.
  - Proposition `\label{prop:detpair}` (lines 75–83):
    `isDistanceCritical_iff_forall_hasDeterminingPair`.
  - Figure `\label{fig:dodecahedron}` (lines 86–134): `isDistanceCritical_dodecahedronGraph`.
  - Corollary `\label{cor:degatleast2}` (lines 138–140): `IsDistanceCritical.two_le_degree`,
    `IsDistanceCritical.two_le_minDegree`, `IsDistanceCritical.two_le_encard_neighborSet`.
  - Corollary `\label{cor: disconnected}` (lines 142–144):
    `isDistanceCritical_iff_forall_connectedComponent`.
  - Table `\label{tab:DCgraphs}` & text (lines 146–159, 417):
    `not_isDistanceCritical_of_card_le_four`, `five_le_card_of_isDistanceCritical`,
    `IsDistanceCritical.nonempty_iso_cycleGraph_five`, `isDistanceCritical_cycleGraph`.
  - Definition of edge-maximal distance critical graphs (line 438):
    `IsEdgeMaximalDistanceCritical`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_09656

section CoreDefinitions

variable {V : Type*}

/-- The vertex-deleted induced subgraph $G - v$ obtained by removing $v$ from $G$. -/
abbrev vertexDelete (G : SimpleGraph V) (v : V) : SimpleGraph {u : V // u ≠ v} :=
  G.induce {u : V | u ≠ v}

/-- A simple graph $G$ is *distance critical* if deleting any single vertex $v$ changes the
extended graph distance between at least one pair of remaining vertices $x, y \in V(G - v)$. -/
def IsDistanceCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ x y : {u : V // u ≠ v}, G.edist x.1 y.1 ≠ (vertexDelete G v).edist x y

theorem isDistanceCritical_def (G : SimpleGraph V) :
    IsDistanceCritical G ↔
      ∀ v : V, ∃ x y : {u : V // u ≠ v}, G.edist x.1 y.1 ≠ (vertexDelete G v).edist x y :=
  Iff.rfl

/-- Vertices $a, b$ form a *determining pair* for $v$ in $G$ if $a \neq b$, $a$ and $b$ are
nonadjacent, and $v$ is the unique common neighbor of $a$ and $b$ in $G$. -/
def IsDeterminingPair (G : SimpleGraph V) (v a b : V) : Prop :=
  a ≠ b ∧ ¬G.Adj a b ∧ G.Adj v a ∧ G.Adj v b ∧ ∀ w : V, G.Adj w a → G.Adj w b → w = v

theorem isDeterminingPair_def (G : SimpleGraph V) (v a b : V) :
    IsDeterminingPair G v a b ↔
      a ≠ b ∧ ¬G.Adj a b ∧ G.Adj v a ∧ G.Adj v b ∧ ∀ w : V, G.Adj w a → G.Adj w b → w = v :=
  Iff.rfl

/-- Vertex $v$ admits at least one determining pair $\{a, b\}$ in $G$. -/
def HasDeterminingPair (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b : V, IsDeterminingPair G v a b

theorem hasDeterminingPair_def (G : SimpleGraph V) (v : V) :
    HasDeterminingPair G v ↔ ∃ a b : V, IsDeterminingPair G v a b :=
  Iff.rfl

/-- The set $S \subseteq V(G)$ of vertices involved in at least one determining pair of $G$. -/
def involvedInDetPair (G : SimpleGraph V) : Set V :=
  {u : V | ∃ v b : V, IsDeterminingPair G v u b}

@[simp]
theorem mem_involvedInDetPair_iff {G : SimpleGraph V} {u : V} :
    u ∈ involvedInDetPair G ↔ ∃ v b : V, IsDeterminingPair G v u b :=
  Iff.rfl

/-- A graph $G$ is *edge-maximal distance critical* if $G$ is distance critical and adjoining any
single non-edge $\{x, y\} \notin E(G)$ yields a graph $G \sqcup \mathrm{edge}(x, y)$ that is not
distance critical. -/
def IsEdgeMaximalDistanceCritical (G : SimpleGraph V) : Prop :=
  IsDistanceCritical G ∧
    ∀ x y : V, x ≠ y → ¬G.Adj x y → ¬IsDistanceCritical (G ⊔ SimpleGraph.edge x y)

theorem isEdgeMaximalDistanceCritical_def (G : SimpleGraph V) :
    IsEdgeMaximalDistanceCritical G ↔
      IsDistanceCritical G ∧
        ∀ x y : V, x ≠ y → ¬G.Adj x y → ¬IsDistanceCritical (G ⊔ SimpleGraph.edge x y) :=
  Iff.rfl

end CoreDefinitions

section DeterminingPairAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma IsDeterminingPair.ne {v a b : V} (h : IsDeterminingPair G v a b) : a ≠ b :=
  (isDeterminingPair_def G v a b |>.mp h).1

lemma IsDeterminingPair.not_adj {v a b : V} (h : IsDeterminingPair G v a b) : ¬G.Adj a b :=
  (isDeterminingPair_def G v a b |>.mp h).2.1

lemma IsDeterminingPair.adj_left {v a b : V} (h : IsDeterminingPair G v a b) : G.Adj v a :=
  (isDeterminingPair_def G v a b |>.mp h).2.2.1

lemma IsDeterminingPair.adj_right {v a b : V} (h : IsDeterminingPair G v a b) : G.Adj v b :=
  (isDeterminingPair_def G v a b |>.mp h).2.2.2.1

lemma IsDeterminingPair.eq_of_adj {v a b w : V} (h : IsDeterminingPair G v a b)
    (hwa : G.Adj w a) (hwb : G.Adj w b) : w = v :=
  (isDeterminingPair_def G v a b |>.mp h).2.2.2.2 w hwa hwb

lemma IsDeterminingPair.symm {v a b : V} (h : IsDeterminingPair G v a b) :
    IsDeterminingPair G v b a := by
  rw [isDeterminingPair_def]
  exact ⟨h.ne.symm, fun hab ↦ h.not_adj hab.symm, h.adj_right, h.adj_left,
    fun w hwb hwa ↦ h.eq_of_adj hwa hwb⟩

lemma IsDeterminingPair.ne_left {v a b : V} (h : IsDeterminingPair G v a b) : a ≠ v := by
  rintro rfl
  exact G.loopless.irrefl a h.adj_left

lemma IsDeterminingPair.ne_right {v a b : V} (h : IsDeterminingPair G v a b) : b ≠ v :=
  h.symm.ne_left

lemma IsDeterminingPair.mem_involvedInDetPair_left {v a b : V} (h : IsDeterminingPair G v a b) :
    a ∈ involvedInDetPair G :=
  ⟨v, b, h⟩

lemma IsDeterminingPair.mem_involvedInDetPair_right {v a b : V} (h : IsDeterminingPair G v a b) :
    b ∈ involvedInDetPair G :=
  h.symm.mem_involvedInDetPair_left

lemma IsDeterminingPair.edist_eq_two {v a b : V} (h : IsDeterminingPair G v a b) :
    G.edist a b = 2 := by
  rw [edist_eq_two_iff]
  exact ⟨h.ne, h.not_adj, ⟨v, h.adj_left.symm, h.adj_right.symm⟩⟩

private lemma no_short_walk_vertexDelete {v a b : V} (h : IsDeterminingPair G v a b)
    {x y : {u : V // u ≠ v}} (hx : x.1 = a) (hy : y.1 = b)
    (p : (vertexDelete G v).Walk x y) : 2 < p.length := by
  cases p with
  | nil => exact absurd (hx.symm.trans hy) h.ne
  | @cons _ w1 _ h1 p1 =>
    cases p1 with
    | nil =>
      have hab : G.Adj a b := by simpa [hx, hy] using h1
      exact absurd hab h.not_adj
    | @cons _ w2 _ h2 p2 =>
      cases p2 with
      | nil =>
        have hwa : G.Adj w1.1 a := by simpa [hx] using h1.symm
        have hwb : G.Adj w1.1 b := by simpa [hy] using h2
        exact absurd (h.eq_of_adj hwa hwb) w1.2
      | cons _ _ =>
        simp

lemma IsDeterminingPair.two_lt_edist_vertexDelete {v a b : V} (h : IsDeterminingPair G v a b) :
    2 < (vertexDelete G v).edist ⟨a, h.ne_left⟩ ⟨b, h.ne_right⟩ := by
  set G' := vertexDelete G v
  let a' : {u : V // u ≠ v} := ⟨a, h.ne_left⟩
  let b' : {u : V // u ≠ v} := ⟨b, h.ne_right⟩
  by_contra! hle
  have hlt_top : G'.edist a' b' ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
  obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp hlt_top).exists_walk_length_eq_edist
  have hgt := no_short_walk_vertexDelete h rfl rfl p
  have hp_le : p.length ≤ 2 := by
    have : (p.length : ℕ∞) ≤ 2 := hp ▸ hle
    exact_mod_cast this
  omega

lemma IsDeterminingPair.edist_ne_vertexDelete {v a b : V} (h : IsDeterminingPair G v a b) :
    G.edist a b ≠ (vertexDelete G v).edist ⟨a, h.ne_left⟩ ⟨b, h.ne_right⟩ := by
  rw [h.edist_eq_two]
  exact ne_of_lt h.two_lt_edist_vertexDelete

/-- Graph isomorphisms preserve determining pairs. -/
theorem Iso.isDeterminingPair_iff (e : G ≃g H) {v a b : V} :
    IsDeterminingPair H (e v) (e a) (e b) ↔ IsDeterminingPair G v a b := by
  simp only [isDeterminingPair_def, e.injective.ne_iff, e.map_adj_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun w hwa hwb ↦ ?_⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun w hwa hwb ↦ ?_⟩⟩
  · exact e.injective (h.2.2.2.2 (e w) (e.map_adj_iff.mpr hwa) (e.map_adj_iff.mpr hwb))
  · rw [← e.apply_symm_apply w, e.map_adj_iff] at hwa hwb
    exact e.symm.injective (by simpa using h.2.2.2.2 (e.symm w) hwa hwb)

/-- Distance criticality is invariant under graph isomorphism. -/
theorem Iso.isDistanceCritical_iff (e : G ≃g H) :
    IsDistanceCritical H ↔ IsDistanceCritical G := by
  simp only [isDistanceCritical_def]
  constructor
  · intro hH v
    obtain ⟨x', y', hne⟩ := hH (e v)
    let x : {u : V // u ≠ v} := ⟨e.symm x'.1, fun h ↦ x'.2 (by simpa using congrArg e h)⟩
    let y : {u : V // u ≠ v} := ⟨e.symm y'.1, fun h ↦ y'.2 (by simpa using congrArg e h)⟩
    refine ⟨x, y, fun heq ↦ hne ?_⟩
    let eDel : vertexDelete G v ≃g vertexDelete H (e v) :=
      { toFun := fun u ↦ ⟨e u.1, fun h ↦ u.2 (e.injective h)⟩
        invFun := fun u ↦ ⟨e.symm u.1, fun h ↦ u.2 (by simpa using congrArg e h)⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1)
        map_rel_iff' := e.map_adj_iff }
    have hx : eDel x = x' := Subtype.ext (e.apply_symm_apply x'.1)
    have hy : eDel y = y' := Subtype.ext (e.apply_symm_apply y'.1)
    have h1 : H.edist x'.1 y'.1 = G.edist x.1 y.1 := by
      rw [← e.apply_symm_apply x'.1, ← e.apply_symm_apply y'.1, e.edist_eq]
    have h2 : (vertexDelete H (e v)).edist x' y' = (vertexDelete G v).edist x y := by
      rw [← hx, ← hy, eDel.edist_eq]
    rw [h1, h2, heq]
  · intro hG w
    obtain ⟨x, y, hne⟩ := hG (e.symm w)
    let x' : {u : W // u ≠ w} := ⟨e x.1, fun h ↦ x.2 (by simpa using congrArg e.symm h)⟩
    let y' : {u : W // u ≠ w} := ⟨e y.1, fun h ↦ y.2 (by simpa using congrArg e.symm h)⟩
    refine ⟨x', y', fun heq ↦ hne ?_⟩
    let eDel : vertexDelete G (e.symm w) ≃g vertexDelete H w :=
      { toFun := fun u ↦ ⟨e u.1, fun h ↦ u.2 (by simpa using congrArg e.symm h)⟩
        invFun := fun u ↦ ⟨e.symm u.1, fun h ↦ u.2 (e.symm.injective h)⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1)
        map_rel_iff' := e.map_adj_iff }
    have h1 : H.edist x'.1 y'.1 = G.edist x.1 y.1 := e.edist_eq x.1 y.1
    have h2 : (vertexDelete H w).edist x' y' = (vertexDelete G (e.symm w)).edist x y :=
      eDel.edist_eq x y
    rw [h1, h2] at heq
    exact heq

/-- Any graph in which every vertex admits a determining pair is distance critical. -/
theorem isDistanceCritical_of_forall_hasDeterminingPair (h : ∀ v : V, HasDeterminingPair G v) :
    IsDistanceCritical G := by
  rw [isDistanceCritical_def]
  intro v
  obtain ⟨a, b, hab⟩ := hasDeterminingPair_def G v |>.mp (h v)
  exact ⟨⟨a, hab.ne_left⟩, ⟨b, hab.ne_right⟩, hab.edist_ne_vertexDelete⟩

private lemma length_walk_induce {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ u ∈ p.support, u ∈ s),
      (p.induce s hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp =>
    congrArg Nat.succ (length_walk_induce q fun u hu ↦ hp u (by simp [hu]))

private lemma walk_avoiding_to_vertexDelete {v : V} {x y : {u : V // u ≠ v}}
    (p : G.Walk x.1 y.1) (havoid : ∀ u ∈ p.support, u ≠ v) :
    ∃ q : (vertexDelete G v).Walk x y, q.length = p.length :=
  ⟨p.induce {u : V | u ≠ v} havoid, length_walk_induce p havoid⟩

private lemma edist_le_vertexDelete_edist {v : V} (x y : {u : V // u ≠ v}) :
    G.edist x.1 y.1 ≤ (vertexDelete G v).edist x y := by
  let f : vertexDelete G v →g G := (Embedding.induce _).toHom
  exact f.edist_le x y

private lemma walk_cons_of_ne {a b : V} (hne : a ≠ b) (p : G.Walk a b) :
    ∃ (c : V) (h : G.Adj a c) (q : G.Walk c b), p = .cons h q := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h q => exact ⟨_, h, q, rfl⟩

private lemma exists_detPair_of_edist_lt_vertexDelete {v : V} {x y : {u : V // u ≠ v}}
    (hlt : G.edist x.1 y.1 < (vertexDelete G v).edist x y) :
    HasDeterminingPair G v := by
  classical
  have hne_top : G.edist x.1 y.1 ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨p, hp_path, hp_dist⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_path_of_dist
  have hp_len : (p.length : ℕ∞) = G.edist x.1 y.1 := by
    rw [hp_dist, ← ENat.natCast_toNat hne_top]
    rfl
  have hv_mem : v ∈ p.support := by
    by_contra hv_not
    obtain ⟨q, hq_len⟩ :=
      walk_avoiding_to_vertexDelete p (fun u hu h ↦ hv_not (h ▸ hu))
    have hle : (vertexDelete G v).edist x y ≤ G.edist x.1 y.1 := by
      rw [← hp_len, ← hq_len]
      exact edist_le q
    exact not_lt_of_ge hle hlt
  have hv_ne_x : v ≠ x.1 := x.2.symm
  have hv_ne_y : v ≠ y.1 := y.2.symm
  let p1 := p.takeUntil v hv_mem
  let p2 := p.dropUntil v hv_mem
  have hp_split : p1.append p2 = p := Walk.take_spec p hv_mem
  obtain ⟨a, hva, q1, hp1r⟩ := walk_cons_of_ne hv_ne_x p1.reverse
  obtain ⟨b, hvb, q2, hp2_eq⟩ := walk_cons_of_ne hv_ne_y p2
  have hp1_eq : p1 = q1.reverse.append (.cons hva.symm .nil) := by
    have := congrArg Walk.reverse hp1r
    simpa using this
  have hp_eq : p = q1.reverse.append (.cons hva.symm (.cons hvb q2)) := by
    rw [← hp_split, hp1_eq, hp2_eq, ← Walk.append_assoc]
    rfl
  have hlen_p : p.length = q1.length + q2.length + 2 := by
    rw [hp_eq, Walk.length_append, Walk.length_reverse]
    simp only [Walk.length_cons]
    omega
  have hab_ne : a ≠ b := by
    rintro rfl
    let p' : G.Walk x.1 y.1 := q1.reverse.append q2
    have hlen_p' : p'.length = q1.length + q2.length := by
      rw [Walk.length_append, Walk.length_reverse]
    have hle : G.edist x.1 y.1 ≤ p'.length := edist_le p'
    rw [← hp_len, hlen_p, hlen_p'] at hle
    exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
  have hab_not_adj : ¬G.Adj a b := by
    intro hab
    let p' : G.Walk x.1 y.1 := q1.reverse.append (.cons hab q2)
    have hlen_p' : p'.length = q1.length + q2.length + 1 := by
      rw [Walk.length_append, Walk.length_reverse]
      simp [Nat.add_assoc]
    have hle : G.edist x.1 y.1 ≤ p'.length := edist_le p'
    rw [← hp_len, hlen_p, hlen_p'] at hle
    exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
  rw [hasDeterminingPair_def]
  refine ⟨a, b, ?_⟩
  rw [isDeterminingPair_def]
  refine ⟨hab_ne, hab_not_adj, hva, hvb, fun w hwa hwb ↦ ?_⟩
  by_contra hw_ne
  let p' : G.Walk x.1 y.1 := q1.reverse.append (.cons hwa.symm (.cons hwb q2))
  have hlen_p' : p'.length = p.length := by
    rw [Walk.length_append, Walk.length_reverse, hlen_p]
    simp only [Walk.length_cons]
    omega
  have hv_not_p' : ∀ u ∈ p'.support, u ≠ v := by
    have hnodup : p.support.Nodup := hp_path.support_nodup
    rw [hp_eq, Walk.support_append] at hnodup
    intro u hu heq
    have hu' : u ∈ q1.reverse.support ∨ u = w ∨ u ∈ q2.support := by
      simpa [p', Walk.support_append, Walk.support_cons] using hu
    rw [List.nodup_append] at hnodup
    rcases hu' with hu1 | rfl | hu2
    · rw [heq] at hu1
      exact hnodup.2.2 v hu1 v (by simp) rfl
    · exact hw_ne heq
    · rw [heq] at hu2
      have hnodup2 := hnodup.2.1
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup2
      exact hnodup2.1 hu2
  obtain ⟨q', hq'_len⟩ := walk_avoiding_to_vertexDelete p' hv_not_p'
  have hle : (vertexDelete G v).edist x y ≤ G.edist x.1 y.1 := by
    rw [← hp_len, ← hlen_p', ← hq'_len]
    exact edist_le q'
  exact not_lt_of_ge hle hlt

/-- **Proposition**: A simple graph $G$ is distance critical if and only
if every vertex $v \in V(G)$ admits a determining pair $\{a, b\}$ (holding without requiring
connectedness of $G$). -/
theorem isDistanceCritical_iff_forall_hasDeterminingPair :
    IsDistanceCritical G ↔ ∀ v : V, HasDeterminingPair G v := by
  refine ⟨fun hdc v ↦ ?_, isDistanceCritical_of_forall_hasDeterminingPair⟩
  obtain ⟨x, y, hne⟩ := (isDistanceCritical_def G).mp hdc v
  have hle : G.edist x.1 y.1 ≤ (vertexDelete G v).edist x y := edist_le_vertexDelete_edist x y
  exact exists_detPair_of_edist_lt_vertexDelete (lt_of_le_of_ne hle hne)

/-- **Corollary**: A graph is distance critical if and only if all
its connected components are distance critical. -/
theorem isDistanceCritical_iff_forall_connectedComponent :
    IsDistanceCritical G ↔ ∀ C : G.ConnectedComponent, IsDistanceCritical C.toSimpleGraph := by
  simp_rw [isDistanceCritical_iff_forall_hasDeterminingPair, hasDeterminingPair_def,
    isDeterminingPair_def]
  constructor
  · intro h C c
    obtain ⟨a, b, hab⟩ := h c.1
    have haC : G.connectedComponentMk a = C :=
      (ConnectedComponent.eq.mpr hab.2.2.1.symm.reachable).trans c.2
    have hbC : G.connectedComponentMk b = C :=
      (ConnectedComponent.eq.mpr hab.2.2.2.1.symm.reachable).trans c.2
    refine ⟨⟨a, haC⟩, ⟨b, hbC⟩, fun heq ↦ hab.1 (congrArg Subtype.val heq),
      hab.2.1, hab.2.2.1, hab.2.2.2.1,
      fun w hwa hwb ↦ Subtype.ext (hab.2.2.2.2 w.1 hwa hwb)⟩
  · intro h v
    let C := G.connectedComponentMk v
    obtain ⟨aC, bC, habC⟩ := h C ⟨v, rfl⟩
    refine ⟨aC.1, bC.1, Subtype.coe_ne_coe.mpr habC.1, habC.2.1, habC.2.2.1, habC.2.2.2.1,
      fun w hwa hwb ↦ ?_⟩
    have hwC : G.connectedComponentMk w = C :=
      (ConnectedComponent.eq.mpr hwa.reachable).trans aC.2
    exact congrArg Subtype.val (habC.2.2.2.2 ⟨w, hwC⟩ hwa hwb)

/-- **Corollary**: Every vertex in a distance critical graph has at
least two neighbors (in `ENat` cardinality). -/
theorem IsDistanceCritical.two_le_encard_neighborSet (hdc : IsDistanceCritical G) (v : V) :
    2 ≤ (G.neighborSet v).encard := by
  obtain ⟨a, b, hab⟩ :=
    hasDeterminingPair_def G v |>.mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  have hsub : ({a, b} : Set V) ⊆ G.neighborSet v := by
    intro u hu
    rcases hu with rfl | rfl
    · exact hab.adj_left
    · exact hab.adj_right
  calc
    (2 : ℕ∞) = ({a, b} : Set V).encard := (Set.encard_pair hab.ne).symm
    _ ≤ (G.neighborSet v).encard := Set.encard_mono hsub

/-- **Corollary**: Every vertex in a finite distance critical graph
has degree at least $2$. -/
theorem IsDistanceCritical.two_le_degree [Fintype V] [DecidableRel G.Adj]
    (hdc : IsDistanceCritical G) (v : V) : 2 ≤ G.degree v := by
  classical
  obtain ⟨a, b, hab⟩ :=
    hasDeterminingPair_def G v |>.mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [mem_neighborFinset]
    rcases hu with rfl | rfl
    · exact hab.adj_left
    · exact hab.adj_right
  calc
    2 = ({a, b} : Finset V).card := (Finset.card_pair hab.ne).symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
    _ = G.degree v := card_neighborFinset_eq_degree G v

/-- **Corollary**: Every nonempty finite distance critical graph has
minimum degree at least $2$. -/
theorem IsDistanceCritical.two_le_minDegree [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hdc : IsDistanceCritical G) : 2 ≤ G.minDegree :=
  G.le_minDegree_of_forall_le_degree 2 hdc.two_le_degree

/-- Every nonempty finite distance critical graph has at least $5$ vertices. -/
theorem five_le_card_of_isDistanceCritical [Fintype V] [Nonempty V]
    (hdc : IsDistanceCritical G) : 5 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a, b, hab⟩ :=
    hasDeterminingPair_def G v |>.mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  have hdeg_a : 2 ≤ G.degree a := hdc.two_le_degree a
  have hdeg_b : 2 ≤ G.degree b := hdc.two_le_degree b
  have hv_mem_a : v ∈ G.neighborFinset a := (mem_neighborFinset G a v).mpr hab.adj_left.symm
  have hv_mem_b : v ∈ G.neighborFinset b := (mem_neighborFinset G b v).mpr hab.adj_right.symm
  have hcard_a : 1 ≤ (G.neighborFinset a \ {v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_mem_a),
      Finset.card_singleton, card_neighborFinset_eq_degree]
    omega
  have hcard_b : 1 ≤ (G.neighborFinset b \ {v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_mem_b),
      Finset.card_singleton, card_neighborFinset_eq_degree]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_a
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_b
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx hy
  have hxa : x ≠ a := fun h ↦ G.loopless.irrefl a (h ▸ hx.1)
  have hxb : x ≠ b := fun h ↦ hab.not_adj (h ▸ hx.1)
  have hyb : y ≠ b := fun h ↦ G.loopless.irrefl b (h ▸ hy.1)
  have hya : y ≠ a := fun h ↦ hab.not_adj (h ▸ hy.1).symm
  have hxy : x ≠ y := fun h ↦ hx.2 (hab.eq_of_adj hx.1.symm (h ▸ hy.1.symm))
  have h5 : ({v, a, b, x, y} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hxy]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hxb.symm, hyb.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hab.ne, hxa.symm, hya.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hab.ne_left.symm, hab.ne_right.symm, Ne.symm hx.2, Ne.symm hy.2⟩
  exact h5 ▸ Finset.card_le_univ _

/-- There are no distance critical graphs on $1, 2, 3$, or $4$ vertices. -/
theorem not_isDistanceCritical_of_card_le_four [Fintype V] [Nonempty V]
    (hcard : Fintype.card V ≤ 4) : ¬IsDistanceCritical G := by
  intro hdc
  have h5 := five_le_card_of_isDistanceCritical hdc
  omega

private lemma fin_add_ne_sub {m : ℕ} (i : Fin (m + 5)) : i - 1 ≠ i + 1 := by
  intro h
  have h2 : (1 : Fin (m + 5)) + 1 = 0 := by
    calc
      (1 : Fin (m + 5)) + 1 = (i + 1) - (i - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  change (2 : Fin (m + 5)) = 0 at h2
  have hv : (2 : Fin (m + 5)).val = (0 : Fin (m + 5)).val := congrArg Fin.val h2
  simp only [Fin.val_two, Fin.val_zero] at hv
  omega

private lemma fin_not_adj_pred_succ {m : ℕ} (i : Fin (m + 5)) :
    ¬(cycleGraph (m + 5)).Adj (i - 1) (i + 1) := by
  rw [cycleGraph_adj]
  rintro (h | h)
  · have h3 : (1 : Fin (m + 5)) + 1 + 1 = 0 := by
      have h' : (i - 1) - (i + 1) - 1 = 0 := sub_eq_zero.mpr h
      calc
        (1 : Fin (m + 5)) + 1 + 1 = -((i - 1) - (i + 1) - 1) := by abel
        _ = 0 := by rw [h', neg_zero]
    change (3 : Fin (m + 5)) = 0 at h3
    have hv : (3 : Fin (m + 5)).val = 0 := congrArg Fin.val h3
    change 3 % (m + 5) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have h1 : (1 : Fin (m + 5)) = 0 := by
      calc
        (1 : Fin (m + 5)) = ((i + 1) - (i - 1)) - 1 := by abel
        _ = 0 := by rw [h, sub_self]
    have hv : (1 : Fin (m + 5)).val = 0 := congrArg Fin.val h1
    simp only [Fin.val_one] at hv
    omega

private lemma fin_sub_two_ne_add_two {m : ℕ} (i : Fin (m + 5)) : i - 2 ≠ i + 2 := by
  intro h
  have h4 : (2 : Fin (m + 5)) + 2 = 0 := by
    calc
      (2 : Fin (m + 5)) + 2 = (i + 2) - (i - 2) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  change (4 : Fin (m + 5)) = 0 at h4
  have hv : (4 : Fin (m + 5)).val = 0 := congrArg Fin.val h4
  change 4 % (m + 5) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The cycle graph $C_n$ is distance critical for every $n \ge 5$. -/
theorem isDistanceCritical_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    IsDistanceCritical (cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 5 := ⟨n - 5, by omega⟩
  refine isDistanceCritical_of_forall_hasDeterminingPair fun i ↦ ?_
  rw [hasDeterminingPair_def]
  refine ⟨i - 1, i + 1, ?_⟩
  rw [isDeterminingPair_def]
  refine ⟨fin_add_ne_sub i, fin_not_adj_pred_succ i, ?_, ?_, ?_⟩
  · rw [cycleGraph_adj]
    left
    abel
  · rw [cycleGraph_adj]
    right
    abel
  · intro w hwa hwb
    have hwa' : w ∈ (cycleGraph (m + 5)).neighborSet (i - 1) := hwa.symm
    have hwb' : w ∈ (cycleGraph (m + 5)).neighborSet (i + 1) := hwb.symm
    rw [cycleGraph_neighborSet] at hwa' hwb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwa' hwb'
    have h11 : (1 : Fin (m + 5)) + 1 = 2 := rfl
    have ha1 : i - 1 - 1 = i - 2 := by rw [← h11]; abel
    have ha2 : i - 1 + 1 = i := by abel
    have hb1 : i + 1 - 1 = i := by abel
    have hb2 : i + 1 + 1 = i + 2 := by rw [← h11]; abel
    rw [ha1, ha2] at hwa'
    rw [hb1, hb2] at hwb'
    rcases hwa' with rfl | rfl
    · rcases hwb' with h | h
      · exact h
      · exact absurd h (fin_sub_two_ne_add_two i)
    · rfl

private lemma degree_le_two_of_card_eq_five {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hdc : IsDistanceCritical G) (u : V) : G.degree u ≤ 2 := by
  classical
  by_contra! hgt
  let S : Finset V := G.neighborFinset u
  have huS : u ∉ S := G.notMem_neighborFinset_self u
  have hScard : S.card = G.degree u := G.card_neighborFinset_eq_degree u
  let R : Finset V := Finset.univ \ insert u S
  have hmemR : ∀ z : V, z ∈ R ↔ z ≠ u ∧ ¬G.Adj u z := fun z ↦ by
    simp [R, S, mem_neighborFinset]
  have hRcard_eq : R.card + (1 + G.degree u) = 5 := by
    have hins : (insert u S).card = 1 + G.degree u := by
      rw [Finset.card_insert_of_notMem huS, hScard]; omega
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert u S))
    rwa [Finset.card_univ, hcard, hins] at h
  have hdp : ∀ w : V, ∃ a b : V, IsDeterminingPair G w a b := fun w ↦
    (hasDeterminingPair_def G w).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc w)
  have hcases : R.card = 0 ∨ R.card = 1 := by omega
  rcases hcases with hR0 | hR1
  · have hRempty : R = ∅ := Finset.card_eq_zero.mp hR0
    have huniv : ∀ z : V, z ≠ u → G.Adj u z := fun z hzu ↦ by
      by_contra hnad
      have hzR : z ∈ R := (hmemR z).mpr ⟨hzu, hnad⟩
      simp [hRempty] at hzR
    obtain ⟨w, hwS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hw : G.Adj u w := (mem_neighborFinset G u w).mp hwS
    obtain ⟨a, b, hab⟩ := hdp w
    have hau : a ≠ u := fun h ↦ hab.not_adj (h ▸ huniv b (h ▸ hab.ne).symm)
    have hbu : b ≠ u := fun h ↦ hab.not_adj (h ▸ huniv a (h ▸ hab.ne)).symm
    exact G.loopless.irrefl u (hab.eq_of_adj (huniv a hau) (huniv b hbu) ▸ hw)
  · obtain ⟨r, hRu⟩ := Finset.card_eq_one.mp hR1
    obtain ⟨hru, hnr⟩ := (hmemR r).mp (by simp [hRu])
    obtain ⟨a, b, hab⟩ := hdp r
    have hadj_of : ∀ {x y : V}, IsDeterminingPair G r x y → G.Adj u x := fun {x _} hxy ↦ by
      by_contra hnx
      have hxu : x ≠ u := fun h ↦ hnr (h ▸ hxy.adj_left).symm
      have hxR : x ∈ R := (hmemR x).mpr ⟨hxu, hnx⟩
      rw [hRu, Finset.mem_singleton] at hxR
      exact hxy.ne_left hxR
    exact hru.symm (hab.eq_of_adj (hadj_of hab) (hadj_of hab.symm))

private def cycle5Fun {V : Type*} (v a x y b : V) : Fin 5 → V
  | 0 => v
  | 1 => a
  | 2 => x
  | 3 => y
  | 4 => b

private lemma cycle5_equiv_adj {V : Type*} {G : SimpleGraph V}
    {v a b x y : V} (hv : IsDeterminingPair G v a b)
    (hxa : G.Adj a x) (hyb : G.Adj b y)
    (hvx_not : ¬G.Adj v x) (hvy_not : ¬G.Adj v y)
    (hay_not : ¬G.Adj a y) (hbx_not : ¬G.Adj b x)
    (hxy_adj : G.Adj x y) :
    ∀ i j : Fin 5,
      G.Adj (cycle5Fun v a x y b i) (cycle5Fun v a x y b j) ↔ (cycleGraph 5).Adj i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [cycle5Fun]
  all_goals
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · first
        | exact absurd h (G.loopless.irrefl _)
        | exact absurd h hvx_not
        | exact absurd h.symm hvx_not
        | exact absurd h hvy_not
        | exact absurd h.symm hvy_not
        | exact absurd h hv.not_adj
        | exact absurd h.symm hv.not_adj
        | exact absurd h hay_not
        | exact absurd h.symm hay_not
        | exact absurd h hbx_not
        | exact absurd h.symm hbx_not
        | decide
    · first
        | exact absurd h (by decide)
        | exact hv.adj_left
        | exact hv.adj_left.symm
        | exact hv.adj_right
        | exact hv.adj_right.symm
        | exact hxa
        | exact hxa.symm
        | exact hyb
        | exact hyb.symm
        | exact hxy_adj
        | exact hxy_adj.symm

/-- On $5$ vertices, every distance critical graph is isomorphic to `cycleGraph 5`. -/
theorem IsDistanceCritical.nonempty_iso_cycleGraph_five [Fintype V]
    (hcard : Fintype.card V = 5) (hdc : IsDistanceCritical G) :
    Nonempty (G ≃g cycleGraph 5) := by
  classical
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hnonempty
  obtain ⟨a, b, hab⟩ :=
    (hasDeterminingPair_def G v).mp (isDistanceCritical_iff_forall_hasDeterminingPair.mp hdc v)
  have hdeg2 : ∀ u : V, G.degree u = 2 := fun u ↦
    le_antisymm (degree_le_two_of_card_eq_five hcard hdc u) (hdc.two_le_degree u)
  have hv_mem_a : v ∈ G.neighborFinset a := (mem_neighborFinset G a v).mpr hab.adj_left.symm
  have hv_mem_b : v ∈ G.neighborFinset b := (mem_neighborFinset G b v).mpr hab.adj_right.symm
  have hcard_a : 1 ≤ (G.neighborFinset a \ {v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_mem_a),
      Finset.card_singleton, card_neighborFinset_eq_degree, hdeg2 a]
  have hcard_b : 1 ≤ (G.neighborFinset b \ {v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_mem_b),
      Finset.card_singleton, card_neighborFinset_eq_degree, hdeg2 b]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_a
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_b
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx hy
  have hxa : x ≠ a := fun h ↦ G.loopless.irrefl a (h ▸ hx.1)
  have hxb : x ≠ b := fun h ↦ hab.not_adj (h ▸ hx.1)
  have hyb : y ≠ b := fun h ↦ G.loopless.irrefl b (h ▸ hy.1)
  have hya : y ≠ a := fun h ↦ hab.not_adj (h ▸ hy.1).symm
  have hxy : x ≠ y := fun h ↦ hx.2 (hab.eq_of_adj hx.1.symm (h ▸ hy.1.symm))
  have h5 : ({v, a, b, x, y} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hxy]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hxb.symm, hyb.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hab.ne, hxa.symm, hya.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hab.ne_left.symm, hab.ne_right.symm, Ne.symm hx.2, Ne.symm hy.2⟩
  have hset_eq : ({v, a, b, x, y} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (h5.trans hcard.symm)
  have huniv : ∀ z : V, z = v ∨ z = a ∨ z = b ∨ z = x ∨ z = y := fun z ↦ by
    have hz : z ∈ ({v, a, b, x, y} : Finset V) := hset_eq ▸ Finset.mem_univ z
    simpa [Finset.mem_insert, Finset.mem_singleton] using hz
  have hnf_v : G.neighborFinset v = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb
      · exact hza ▸ (mem_neighborFinset G v a).mpr hab.adj_left
      · exact hzb ▸ (mem_neighborFinset G v b).mpr hab.adj_right
    · rw [card_neighborFinset_eq_degree, hdeg2 v, Finset.card_pair hab.ne]
  have hnf_a : G.neighborFinset a = {v, x} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzv | hzx
      · exact hzv ▸ (mem_neighborFinset G a v).mpr hab.adj_left.symm
      · exact hzx ▸ (mem_neighborFinset G a x).mpr hx.1
    · rw [card_neighborFinset_eq_degree, hdeg2 a, Finset.card_pair (Ne.symm hx.2)]
  have hnf_b : G.neighborFinset b = {v, y} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzv | hzy
      · exact hzv ▸ (mem_neighborFinset G b v).mpr hab.adj_right.symm
      · exact hzy ▸ (mem_neighborFinset G b y).mpr hy.1
    · rw [card_neighborFinset_eq_degree, hdeg2 b, Finset.card_pair (Ne.symm hy.2)]
  have hvx_not : ¬G.Adj v x := fun h ↦ by
    have hx_mem : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).mpr h
    rw [hnf_v, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    exact hx_mem.elim hxa hxb
  have hvy_not : ¬G.Adj v y := fun h ↦ by
    have hy_mem : y ∈ G.neighborFinset v := (mem_neighborFinset G v y).mpr h
    rw [hnf_v, Finset.mem_insert, Finset.mem_singleton] at hy_mem
    exact hy_mem.elim hya hyb
  have hay_not : ¬G.Adj a y := fun h ↦ by
    have hy_mem : y ∈ G.neighborFinset a := (mem_neighborFinset G a y).mpr h
    rw [hnf_a, Finset.mem_insert, Finset.mem_singleton] at hy_mem
    exact hy_mem.elim hy.2 hxy.symm
  have hbx_not : ¬G.Adj b x := fun h ↦ by
    have hx_mem : x ∈ G.neighborFinset b := (mem_neighborFinset G b x).mpr h
    rw [hnf_b, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    exact hx_mem.elim hx.2 hxy
  have hxy_adj : G.Adj x y := by
    have hsub : G.neighborFinset x ⊆ {a, y} := fun z hz ↦ by
      rw [mem_neighborFinset] at hz
      rcases huniv z with rfl | rfl | rfl | rfl | rfl
      · exact absurd hz.symm hvx_not
      · exact by simp
      · exact absurd hz.symm hbx_not
      · exact absurd hz (G.loopless.irrefl z)
      · exact by simp
    by_contra hxny
    have hsub' : G.neighborFinset x ⊆ {a} := fun z hz ↦ by
      rcases Finset.mem_insert.mp (hsub hz) with hza | hzy
      · exact Finset.mem_singleton.mpr hza
      · exfalso
        rw [Finset.mem_singleton] at hzy
        exact hxny (hzy ▸ (mem_neighborFinset G x z).mp hz)
    have hle := Finset.card_le_card hsub'
    rw [card_neighborFinset_eq_degree, hdeg2 x, Finset.card_singleton] at hle
    omega
  let f : Fin 5 → V := cycle5Fun v a x y b
  have hvx_ne : v ≠ x := Ne.symm hx.2
  have hvy_ne : v ≠ y := Ne.symm hy.2
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f, cycle5Fun] at hij
    all_goals first
      | rfl
      | exact absurd hij hab.ne_left.symm
      | exact absurd hij hvx_ne
      | exact absurd hij hvy_ne
      | exact absurd hij hab.ne_right.symm
      | exact absurd hij hab.ne_left
      | exact absurd hij hxa.symm
      | exact absurd hij hya.symm
      | exact absurd hij hab.ne
      | exact absurd hij hvx_ne.symm
      | exact absurd hij hxa
      | exact absurd hij hxy
      | exact absurd hij hxb
      | exact absurd hij hvy_ne.symm
      | exact absurd hij hya
      | exact absurd hij hxy.symm
      | exact absurd hij hyb
      | exact absurd hij hab.ne_right
      | exact absurd hij hab.ne.symm
      | exact absurd hij hxb.symm
      | exact absurd hij hyb.symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
  let e : Fin 5 ≃ V := Equiv.ofBijective f hf_bij
  have hadj := cycle5_equiv_adj hab hx.1 hy.1 hvx_not hvy_not hay_not hbx_not hxy_adj
  let iso : cycleGraph 5 ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j
        exact hadj i j }
  exact ⟨iso.symm⟩

/-- **Figure**: Every vertex of the Platonic dodecahedral graph
`SimpleGraph.dodecahedronGraph` on $20$ vertices admits a determining pair, hence
`SimpleGraph.dodecahedronGraph` is distance critical. -/
theorem isDistanceCritical_dodecahedronGraph :
    IsDistanceCritical SimpleGraph.dodecahedronGraph := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair]
  simp only [hasDeterminingPair_def, isDeterminingPair_def]
  decide

end DeterminingPairAPI

end Papers.arxiv_2405_09656
