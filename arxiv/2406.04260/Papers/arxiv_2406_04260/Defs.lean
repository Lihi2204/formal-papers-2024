module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Arboricity
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Core Definitions for Embedding Induced Trees in Sparse Expanding Graphs

Shared paper-specific definitions for Girão and Hurley (arXiv:2406.04260) on canonical
`SimpleGraph` and `Digraph` carriers: escape-ways, the blocking closure $K(D)$, available
neighbourhoods $A_D(v)$ and $A_D^{G'}(v)$, agreement between digraphs, the $d$-critical bootstrap
percolation set $C_d(X)$, the edge Cheeger constant $h(G)$ for locally finite graphs,
$\Delta$-ary pseudoforests, component-wise induced subgraphs, and induced (size) Ramsey numbers.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph Digraph

section EscapeWayDefs

variable {V : Type*}

/-- The set $V_{\mathrm{in}}(D)$ of vertices with at least one in-neighbour in a digraph $D$. -/
def vIn (D : Digraph V) : Set V :=
  {v : V | (D.inNeighborSet v).Nonempty}

/-- Definitional unfolding of `vIn`. -/
lemma vIn_def (D : Digraph V) : vIn D = {v : V | (D.inNeighborSet v).Nonempty} := by rfl

/-- Membership in $V_{\mathrm{in}}(D)$ means having at least one incoming arc in $D$. -/
@[simp]
theorem mem_vIn_iff {D : Digraph V} {v : V} : v ∈ vIn D ↔ ∃ u : V, D.Adj u v := by rfl

/-- `vIn` is monotone with respect to subdigraph inclusion. -/
theorem vIn_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : vIn D₁ ⊆ vIn D₂ := by
  exact fun _ ⟨u, hu⟩ ↦ ⟨u, h hu⟩

/-- The empty digraph has empty $V_{\mathrm{in}}$. -/
@[simp]
theorem vIn_bot : vIn (⊥ : Digraph V) = ∅ := by
  ext v; simp

/-- The set $V_{\mathrm{out}}(D)$ of vertices with at least one out-neighbour in a digraph $D$. -/
def vOut (D : Digraph V) : Set V :=
  {v : V | (D.outNeighborSet v).Nonempty}

/-- Definitional unfolding of `vOut`. -/
lemma vOut_def (D : Digraph V) : vOut D = {v : V | (D.outNeighborSet v).Nonempty} := by rfl

/-- Membership in $V_{\mathrm{out}}(D)$ means having at least one outgoing arc in $D$. -/
@[simp]
theorem mem_vOut_iff {D : Digraph V} {v : V} : v ∈ vOut D ↔ ∃ w : V, D.Adj v w := by rfl

/-- `vOut` is monotone with respect to subdigraph inclusion. -/
theorem vOut_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : vOut D₁ ⊆ vOut D₂ := by
  exact fun _ ⟨w, hw⟩ ↦ ⟨w, h hw⟩

/-- The empty digraph has empty $V_{\mathrm{out}}$. -/
@[simp]
theorem vOut_bot : vOut (⊥ : Digraph V) = ∅ := by
  ext v; simp

/-- An **escape-way** in a simple graph $G$ is an oriented subgraph $D$ of $G$ in which every
vertex has in-degree at most $1$ and any two vertices $x, y \in V_{\mathrm{in}}(D)$ adjacent in
$G$ are joined by an arc in $D$ (unique by asymmetry of $D$). -/
def IsEscapeWay (G : SimpleGraph V) (D : Digraph V) : Prop :=
  D ≤ G.toDigraph ∧
    D.IsOriented ∧
    (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧
    (∀ ⦃x y : V⦄, x ∈ vIn D → y ∈ vIn D → G.Adj x y → D.Adj x y ∨ D.Adj y x)

/-- Definitional unfolding of `IsEscapeWay`. -/
lemma isEscapeWay_def (G : SimpleGraph V) (D : Digraph V) :
    IsEscapeWay G D =
      (D ≤ G.toDigraph ∧ D.IsOriented ∧ (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧
        (∀ ⦃x y : V⦄, x ∈ vIn D → y ∈ vIn D → G.Adj x y → D.Adj x y ∨ D.Adj y x)) := by rfl

/-- Characterization of `IsEscapeWay`. -/
theorem isEscapeWay_iff {G : SimpleGraph V} {D : Digraph V} :
    IsEscapeWay G D ↔
      D ≤ G.toDigraph ∧ D.IsOriented ∧ (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧
        (∀ ⦃x y : V⦄, x ∈ vIn D → y ∈ vIn D → G.Adj x y → D.Adj x y ∨ D.Adj y x) := by rfl

/-- The empty digraph `⊥` is an escape-way in any graph $G$. -/
@[simp]
theorem isEscapeWay_bot (G : SimpleGraph V) : IsEscapeWay G ⊥ := by
  exact ⟨bot_le, isOriented_bot, fun _ _ hx ↦ hx.elim, fun _ _ hx ↦ (by simp at hx)⟩

/-- Any subdigraph of an escape-way in $G$ is an escape-way in $G$. -/
theorem IsEscapeWay.anti {G : SimpleGraph V} {D₁ D₂ : Digraph V}
    (hD₂ : IsEscapeWay G D₂) (hle : D₁ ≤ D₂) : IsEscapeWay G D₁ := by
  refine ⟨hle.trans hD₂.1, hD₂.2.1.anti hle,
    fun v u₁ hu₁ u₂ hu₂ ↦ hD₂.2.2.1 v (hle hu₁) (hle hu₂), fun x y hx hy hxy ↦ ?_⟩
  rcases hD₂.2.2.2 (vIn_mono hle hx) (vIn_mono hle hy) hxy with hD₂xy | hD₂yx
  · rcases hy with ⟨u, huy⟩
    have hu : u = x := hD₂.2.2.1 y (hle huy) hD₂xy
    exact Or.inl (hu ▸ huy)
  · rcases hx with ⟨u, hux⟩
    have hu : u = y := hD₂.2.2.1 x (hle hux) hD₂yx
    exact Or.inr (hu ▸ hux)

/-- If $J \le G$ and $D$ is an escape-way in $G$ with $D \le J.\mathrm{toDigraph}$, then
$D$ is also an escape-way in $J$. -/
theorem IsEscapeWay.of_le_graph {J G : SimpleGraph V} {D : Digraph V}
    (hJG : J ≤ G) (hD : IsEscapeWay G D) (hDJ : D ≤ J.toDigraph) : IsEscapeWay J D := by
  exact ⟨hDJ, hD.2.1, hD.2.2.1, fun _ _ hx hy hxy ↦ hD.2.2.2 hx hy (hJG hxy)⟩

/-- The closure $K(D)$ of a (bi-)oriented subgraph $D$ of $G$, obtained from $D$ by adding, for
every arc $u \to v$ of $D$, all arcs $v \to w$ for $w \in N_G(v) \setminus \{u\}$. -/
def closureK (G : SimpleGraph V) (D : Digraph V) : Digraph V where
  Adj v w := D.Adj v w ∨ ∃ u : V, D.Adj u v ∧ G.Adj v w ∧ w ≠ u

/-- Definitional unfolding of `closureK`. -/
lemma closureK_def (G : SimpleGraph V) (D : Digraph V) :
    closureK G D = ⟨fun v w ↦ D.Adj v w ∨ ∃ u : V, D.Adj u v ∧ G.Adj v w ∧ w ≠ u⟩ := by rfl

/-- Adjacency characterization of `closureK`. -/
@[simp]
theorem closureK_adj {G : SimpleGraph V} {D : Digraph V} {v w : V} :
    (closureK G D).Adj v w ↔ D.Adj v w ∨ ∃ u : V, D.Adj u v ∧ G.Adj v w ∧ w ≠ u := by rfl

/-- Every digraph $D$ is contained in $K(D)$. -/
theorem le_closureK (G : SimpleGraph V) (D : Digraph V) : D ≤ closureK G D := by
  exact fun _ _ h ↦ Or.inl h

/-- `closureK G` is monotone in $D$. -/
theorem closureK_mono (G : SimpleGraph V) {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    closureK G D₁ ≤ closureK G D₂ := by
  rintro v w (hvw | ⟨u, huv, hGvw, hwu⟩)
  · exact Or.inl (h hvw)
  · exact Or.inr ⟨u, h huv, hGvw, hwu⟩

/-- If $D \le G.\mathrm{toDigraph}$, then $K(D) \le G.\mathrm{toDigraph}$. -/
theorem closureK_le_toDigraph {G : SimpleGraph V} {D : Digraph V} (hD : D ≤ G.toDigraph) :
    closureK G D ≤ G.toDigraph := by
  rintro v w (hvw | ⟨_, _, hGvw, _⟩)
  · exact hD hvw
  · exact hGvw

/-- For an escape-way $D$ in $G$, $K(D)$ has no bi-oriented edges (is oriented). -/
theorem IsEscapeWay.isOriented_closureK {G : SimpleGraph V} {D : Digraph V}
    (hD : IsEscapeWay G D) : (closureK G D).IsOriented := by
  intro x y hxy hyx
  rcases hxy with hDxy | ⟨u, hux, hGxy, hyu⟩
  · rcases hyx with hDyx | ⟨w, hwy, _, hxw⟩
    · exact hD.2.1 hDxy hDyx
    · exact hxw (hD.2.2.1 y hDxy hwy)
  · rcases hyx with hDyx | ⟨w, hwy, _, hxw⟩
    · exact hyu (hD.2.2.1 x hDyx hux)
    · rcases hD.2.2.2 ⟨u, hux⟩ ⟨w, hwy⟩ hGxy with hDxy | hDyx
      · exact hxw (hD.2.2.1 y hDxy hwy)
      · exact hyu (hD.2.2.1 x hDyx hux)

/-- For an escape-way $D$, an arc $v \to w$ lies in $K(D)$ iff $v \to w \in D$ or
$v \in V_{\mathrm{in}}(D)$, $vw \in E(G)$, and $w \to v \notin D$. -/
theorem IsEscapeWay.closureK_adj_iff {G : SimpleGraph V} {D : Digraph V}
    (hD : IsEscapeWay G D) {v w : V} :
    (closureK G D).Adj v w ↔ D.Adj v w ∨ (v ∈ vIn D ∧ G.Adj v w ∧ ¬ D.Adj w v) := by
  constructor
  · rintro (hvw | ⟨u, huv, hGvw, hwu⟩)
    · exact Or.inl hvw
    · refine Or.inr ⟨⟨u, huv⟩, hGvw, fun hwv ↦ hwu (hD.2.2.1 v hwv huv)⟩
  · rintro (hvw | ⟨⟨u, huv⟩, hGvw, hnwv⟩)
    · exact Or.inl hvw
    · exact Or.inr ⟨u, huv, hGvw, fun hwu ↦ hnwv (hwu ▸ huv)⟩

/-- The set $A_H(v) = N_G(v) \setminus (V_{\mathrm{in}}(H - v) \cup N_H^-(v))$ of neighbours of
$v$ in $G$ available with respect to a digraph $H$. -/
def availNeighbors (G : SimpleGraph V) (H : Digraph V) (v : V) : Set V :=
  {u : V | G.Adj v u ∧ (∀ w : V, w ≠ v → ¬ H.Adj w u) ∧ ¬ H.Adj u v}

/-- Definitional unfolding of `availNeighbors`. -/
lemma availNeighbors_def (G : SimpleGraph V) (H : Digraph V) (v : V) :
    availNeighbors G H v =
      {u : V | G.Adj v u ∧ (∀ w : V, w ≠ v → ¬ H.Adj w u) ∧ ¬ H.Adj u v} := by rfl

/-- Membership characterization for `availNeighbors`. -/
@[simp]
theorem mem_availNeighbors_iff {G : SimpleGraph V} {H : Digraph V} {v u : V} :
    u ∈ availNeighbors G H v ↔
      G.Adj v u ∧ (∀ w : V, w ≠ v → ¬ H.Adj w u) ∧ ¬ H.Adj u v := by rfl

/-- Available neighbours are antitone in the blocking digraph $H$. -/
theorem availNeighbors_anti (G : SimpleGraph V) {H₁ H₂ : Digraph V} (h : H₁ ≤ H₂) (v : V) :
    availNeighbors G H₂ v ⊆ availNeighbors G H₁ v := by
  exact fun _ ⟨hG, hno, hnin⟩ ↦ ⟨hG, fun w hw hwu ↦ hno w hw (h hwu), fun huv ↦ hnin (h huv)⟩

/-- With respect to the empty digraph `⊥`, every neighbour of $v$ in $G$ is available. -/
@[simp]
theorem availNeighbors_bot (G : SimpleGraph V) (v : V) :
    availNeighbors G ⊥ v = G.neighborSet v := by
  ext u; simp

/-- The set $A_H^{G'}(v) = A_H(v) \cap N_{G'}(v)$ of neighbours of $v$ in $G'$ that are available
in $G$ with respect to $H$. -/
def availNeighborsIn (G G' : SimpleGraph V) (H : Digraph V) (v : V) : Set V :=
  availNeighbors G H v ∩ G'.neighborSet v

/-- Definitional unfolding of `availNeighborsIn`. -/
lemma availNeighborsIn_def (G G' : SimpleGraph V) (H : Digraph V) (v : V) :
    availNeighborsIn G G' H v = availNeighbors G H v ∩ G'.neighborSet v := by rfl

/-- Membership characterization for `availNeighborsIn`. -/
@[simp]
theorem mem_availNeighborsIn_iff {G G' : SimpleGraph V} {H : Digraph V} {v u : V} :
    u ∈ availNeighborsIn G G' H v ↔ u ∈ availNeighbors G H v ∧ G'.Adj v u := by rfl

/-- An escape-way $D$ **agrees with** a (bi-)oriented subgraph $H$ if every vertex in
$V_{\mathrm{in}}(H) \cap V_{\mathrm{in}}(D)$ has the same in-neighbourhood in $H$ and $D$, and
no arc of $D$ is the reverse of an arc of $H$. -/
def AgreesWith (D H : Digraph V) : Prop :=
  (∀ x : V, x ∈ vIn H → x ∈ vIn D → H.inNeighborSet x = D.inNeighborSet x) ∧
    (∀ ⦃x y : V⦄, H.Adj x y → ¬ D.Adj y x)

/-- Definitional unfolding of `AgreesWith`. -/
lemma agreesWith_def (D H : Digraph V) :
    AgreesWith D H =
      ((∀ x : V, x ∈ vIn H → x ∈ vIn D → H.inNeighborSet x = D.inNeighborSet x) ∧
        (∀ ⦃x y : V⦄, H.Adj x y → ¬ D.Adj y x)) := by rfl

/-- Characterization of `AgreesWith`. -/
theorem agreesWith_iff {D H : Digraph V} :
    AgreesWith D H ↔
      (∀ x : V, x ∈ vIn H → x ∈ vIn D → H.inNeighborSet x = D.inNeighborSet x) ∧
        (∀ ⦃x y : V⦄, H.Adj x y → ¬ D.Adj y x) := by rfl

/-- Taking a subdigraph of an escape-way preserves agreement with $H$. -/
theorem AgreesWith.anti_left {G : SimpleGraph V} {D₁ D₂ H : Digraph V}
    (hD₂ : IsEscapeWay G D₂) (hle : D₁ ≤ D₂) (hag : AgreesWith D₂ H) : AgreesWith D₁ H := by
  refine ⟨fun x hxH hxD₁ ↦ ?_, fun x y hxy hyx ↦ hag.2 hxy (hle hyx)⟩
  have hEq := hag.1 x hxH (vIn_mono hle hxD₁)
  rw [hEq]
  ext u
  constructor
  · intro hu
    rcases hxD₁ with ⟨w, hw⟩
    have huw : u = w := hD₂.2.2.1 x hu (hle hw)
    exact huw ▸ hw
  · exact fun hu ↦ hle hu

end EscapeWayDefs

section CriticalSetDefs

variable {V : Type*}

/-- Predicate that a vertex $u$ lies at distance at most $2$ from a vertex set $S$ in the graph
$G \setminus \{v\}$ (with vertices of $S \setminus \{v\}$ at distance $0$). -/
def WithinDistTwoWithout (G : SimpleGraph V) (v : V) (S : Set V) (u : V) : Prop :=
  u ≠ v ∧
    (u ∈ S ∨
      (∃ a ∈ S, a ≠ v ∧ G.Adj u a) ∨
      (∃ a ∈ S, ∃ b : V, a ≠ v ∧ b ≠ v ∧ G.Adj u b ∧ G.Adj b a))

/-- Definitional unfolding of `WithinDistTwoWithout`. -/
lemma withinDistTwoWithout_def (G : SimpleGraph V) (v : V) (S : Set V) (u : V) :
    WithinDistTwoWithout G v S u =
      (u ≠ v ∧
        (u ∈ S ∨
          (∃ a ∈ S, a ≠ v ∧ G.Adj u a) ∨
          (∃ a ∈ S, ∃ b : V, a ≠ v ∧ b ≠ v ∧ G.Adj u b ∧ G.Adj b a))) := by rfl

/-- Characterization of `WithinDistTwoWithout`. -/
@[simp]
theorem withinDistTwoWithout_iff {G : SimpleGraph V} {v : V} {S : Set V} {u : V} :
    WithinDistTwoWithout G v S u ↔
      u ≠ v ∧
        (u ∈ S ∨
          (∃ a ∈ S, a ≠ v ∧ G.Adj u a) ∨
          (∃ a ∈ S, ∃ b : V, a ≠ v ∧ b ≠ v ∧ G.Adj u b ∧ G.Adj b a)) := by rfl

/-- `WithinDistTwoWithout` is monotone in the target set $S$. -/
theorem WithinDistTwoWithout.mono {G : SimpleGraph V} {v : V} {S₁ S₂ : Set V}
    (hS : S₁ ⊆ S₂) {u : V} (hu : WithinDistTwoWithout G v S₁ u) :
    WithinDistTwoWithout G v S₂ u := by
  refine ⟨hu.1, ?_⟩
  rcases hu.2 with h0 | ⟨a, ha, hav, hua⟩ | ⟨a, ha, b, hav, hbv, hub, hba⟩
  · exact Or.inl (hS h0)
  · exact Or.inr (Or.inl ⟨a, hS ha, hav, hua⟩)
  · exact Or.inr (Or.inr ⟨a, hS ha, b, hav, hbv, hub, hba⟩)

/-- One step of the $d$-critical bootstrap percolation process: add every vertex $v$ that has at
least $d$ neighbours in $G$ at distance at most $2$ from $S$ in $G \setminus \{v\}$. -/
def criticalStep (G : SimpleGraph V) (d : ℕ) (S : Set V) : Set V :=
  S ∪ {v : V | ∃ T : Finset V, d ≤ T.card ∧
    ∀ u ∈ T, G.Adj v u ∧ WithinDistTwoWithout G v S u}

/-- Definitional unfolding of `criticalStep`. -/
lemma criticalStep_def (G : SimpleGraph V) (d : ℕ) (S : Set V) :
    criticalStep G d S =
      S ∪ {v : V | ∃ T : Finset V, d ≤ T.card ∧
        ∀ u ∈ T, G.Adj v u ∧ WithinDistTwoWithout G v S u} := by rfl

/-- Membership characterization for `criticalStep`. -/
@[simp]
theorem mem_criticalStep_iff {G : SimpleGraph V} {d : ℕ} {S : Set V} {v : V} :
    v ∈ criticalStep G d S ↔
      v ∈ S ∨ ∃ T : Finset V, d ≤ T.card ∧
        ∀ u ∈ T, G.Adj v u ∧ WithinDistTwoWithout G v S u := by rfl

/-- `criticalStep G d` is extensive ($S \subseteq \mathrm{criticalStep}\;G\;d\;S$). -/
theorem subset_criticalStep (G : SimpleGraph V) (d : ℕ) (S : Set V) :
    S ⊆ criticalStep G d S := by
  exact Set.subset_union_left

/-- `criticalStep G d` is monotone in $S$. -/
theorem criticalStep_mono (G : SimpleGraph V) (d : ℕ) {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    criticalStep G d S₁ ⊆ criticalStep G d S₂ := by
  rintro v (hv | ⟨T, hTcard, hT⟩)
  · exact Or.inl (hS hv)
  · exact Or.inr ⟨T, hTcard, fun u hu ↦ ⟨(hT u hu).1, (hT u hu).2.mono hS⟩⟩

/-- `criticalStep` is antitone in the threshold $d$. -/
theorem criticalStep_anti_threshold (G : SimpleGraph V) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (S : Set V) :
    criticalStep G d₂ S ⊆ criticalStep G d₁ S := by
  rintro v (hv | ⟨T, hTcard, hT⟩)
  · exact Or.inl hv
  · exact Or.inr ⟨T, hd.trans hTcard, hT⟩

/-- The $n$-th iterate $X_n$ of the $d$-critical bootstrap percolation starting from $X$. -/
def criticalIter (G : SimpleGraph V) (d : ℕ) (X : Set V) : ℕ → Set V
  | 0 => X
  | n + 1 => criticalStep G d (criticalIter G d X n)

/-- Base step of `criticalIter`. -/
@[simp]
theorem criticalIter_zero (G : SimpleGraph V) (d : ℕ) (X : Set V) :
    criticalIter G d X 0 = X := by rfl

/-- Successor step of `criticalIter`. -/
@[simp]
theorem criticalIter_succ (G : SimpleGraph V) (d : ℕ) (X : Set V) (n : ℕ) :
    criticalIter G d X (n + 1) = criticalStep G d (criticalIter G d X n) := by rfl

/-- `criticalIter` is monotone in the iteration index. -/
theorem criticalIter_mono_index (G : SimpleGraph V) (d : ℕ) (X : Set V) :
    Monotone (criticalIter G d X) := by
  exact monotone_nat_of_le_succ fun n ↦ subset_criticalStep G d (criticalIter G d X n)

/-- `criticalIter` is monotone in the initial set $X$. -/
theorem criticalIter_mono_set (G : SimpleGraph V) (d : ℕ) {X Y : Set V} (hXY : X ⊆ Y) (n : ℕ) :
    criticalIter G d X n ⊆ criticalIter G d Y n := by
  induction n with
  | zero => exact hXY
  | succ n ih => exact criticalStep_mono G d ih

/-- `criticalIter` is antitone in the threshold $d$. -/
theorem criticalIter_anti_threshold (G : SimpleGraph V) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (X : Set V) (n : ℕ) :
    criticalIter G d₂ X n ⊆ criticalIter G d₁ X n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    exact (criticalStep_anti_threshold G hd _).trans (criticalStep_mono G d₁ ih)

/-- The **$d$-critical set** $C_d(X)$ of a vertex set $X$ in $G$, defined as the terminal set
$\bigcup_{n \in \mathbb{N}} X_n$ of the $d$-critical bootstrap percolation process. -/
def criticalSet (G : SimpleGraph V) (d : ℕ) (X : Set V) : Set V :=
  ⋃ n : ℕ, criticalIter G d X n

/-- Definitional unfolding of `criticalSet`. -/
lemma criticalSet_def (G : SimpleGraph V) (d : ℕ) (X : Set V) :
    criticalSet G d X = ⋃ n : ℕ, criticalIter G d X n := by rfl

/-- Membership characterization for `criticalSet`. -/
theorem mem_criticalSet_iff {G : SimpleGraph V} {d : ℕ} {X : Set V} {v : V} :
    v ∈ criticalSet G d X ↔ ∃ n : ℕ, v ∈ criticalIter G d X n := by
  exact Set.mem_iUnion

/-- Every initial vertex belongs to $C_d(X)$. -/
theorem subset_criticalSet (G : SimpleGraph V) (d : ℕ) (X : Set V) :
    X ⊆ criticalSet G d X := by
  exact fun _ hx ↦ mem_criticalSet_iff.mpr ⟨0, hx⟩

/-- `criticalSet` is monotone in the initial set $X$. -/
theorem criticalSet_mono (G : SimpleGraph V) (d : ℕ) {X Y : Set V} (hXY : X ⊆ Y) :
    criticalSet G d X ⊆ criticalSet G d Y := by
  exact fun _ hv ↦ let ⟨n, hn⟩ := mem_criticalSet_iff.mp hv
    mem_criticalSet_iff.mpr ⟨n, criticalIter_mono_set G d hXY n hn⟩

/-- `criticalSet` is antitone in the threshold $d$. -/
theorem criticalSet_anti_threshold (G : SimpleGraph V) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (X : Set V) :
    criticalSet G d₂ X ⊆ criticalSet G d₁ X := by
  exact fun _ hv ↦ let ⟨n, hn⟩ := mem_criticalSet_iff.mp hv
    mem_criticalSet_iff.mpr ⟨n, criticalIter_anti_threshold G hd X n hn⟩

/-- The $d$-critical set $C_d(X)$ is a fixed point of `criticalStep G d`. -/
theorem criticalStep_criticalSet (G : SimpleGraph V) (d : ℕ) (X : Set V) :
    criticalStep G d (criticalSet G d X) = criticalSet G d X := by
  apply Set.Subset.antisymm
  · rintro v (hv | ⟨T, hTcard, hT⟩)
    · exact hv
    · have hex : ∀ u ∈ T, ∃ n : ℕ, WithinDistTwoWithout G v (criticalIter G d X n) u := by
        intro u hu
        rcases (hT u hu).2 with ⟨huv, h0 | ⟨a, ha, hav, hua⟩ | ⟨a, ha, b, hav, hbv, hub, hba⟩⟩
        · rcases mem_criticalSet_iff.mp h0 with ⟨n, hn⟩
          exact ⟨n, huv, Or.inl hn⟩
        · rcases mem_criticalSet_iff.mp ha with ⟨n, hn⟩
          exact ⟨n, huv, Or.inr (Or.inl ⟨a, hn, hav, hua⟩)⟩
        · rcases mem_criticalSet_iff.mp ha with ⟨n, hn⟩
          exact ⟨n, huv, Or.inr (Or.inr ⟨a, hn, b, hav, hbv, hub, hba⟩)⟩
      classical
      choose f hf using hex
      let N : ℕ := T.attach.sup (fun u ↦ f u.1 u.2)
      refine mem_criticalSet_iff.mpr ⟨N + 1, Or.inr ⟨T, hTcard, fun u hu ↦ ⟨(hT u hu).1, ?_⟩⟩⟩
      have hle : f u hu ≤ N := Finset.le_sup (f := fun x : {x // x ∈ T} ↦ f x.1 x.2)
        (Finset.mem_attach T ⟨u, hu⟩)
      exact (hf u hu).mono (criticalIter_mono_index G d X hle)
  · exact subset_criticalStep G d (criticalSet G d X)

/-- Idempotence of `criticalSet`: $C_d(C_d(X)) = C_d(X)$. -/
theorem criticalSet_idem (G : SimpleGraph V) (d : ℕ) (X : Set V) :
    criticalSet G d (criticalSet G d X) = criticalSet G d X := by
  apply Set.Subset.antisymm
  · intro v hv
    rcases mem_criticalSet_iff.mp hv with ⟨n, hn⟩
    have hsub : ∀ k : ℕ, criticalIter G d (criticalSet G d X) k ⊆ criticalSet G d X := by
      intro k
      induction k with
      | zero => exact Set.Subset.rfl
      | succ k ih =>
        rw [criticalIter_succ]
        exact (criticalStep_mono G d ih).trans (criticalStep_criticalSet G d X).subset
    exact hsub n hn
  · exact subset_criticalSet G d (criticalSet G d X)

/-- Adding vertices from $C_d(X)$ to $X$ does not change $C_d(X)$:
$C_d(C_d(X) \cup Y) = C_d(X \cup Y)$. -/
theorem criticalSet_union_left (G : SimpleGraph V) (d : ℕ) (X Y : Set V) :
    criticalSet G d (criticalSet G d X ∪ Y) = criticalSet G d (X ∪ Y) := by
  apply Set.Subset.antisymm
  · have hsub : criticalSet G d X ∪ Y ⊆ criticalSet G d (X ∪ Y) :=
      Set.union_subset (criticalSet_mono G d Set.subset_union_left)
        (Set.subset_union_right.trans (subset_criticalSet G d (X ∪ Y)))
    exact (criticalSet_mono G d hsub).trans (criticalSet_idem G d (X ∪ Y)).subset
  · exact criticalSet_mono G d (Set.union_subset_union_left Y (subset_criticalSet G d X))

end CriticalSetDefs

section GraphAndRamseyDefs

variable {V : Type*}

/-- Every finite subgraph of $G$ on at most $k$ vertices has average degree at most $M$. -/
def HasBoundedSubgraphAvgDeg (G : SimpleGraph V) (k : ℕ) (M : ℝ) : Prop :=
  ∀ (S : Finset V), S.card ≤ k →
    ∀ [DecidableRel G.Adj], G.inducedAverageDegree S ≤ M

/-- Definitional unfolding of `HasBoundedSubgraphAvgDeg`. -/
lemma hasBoundedSubgraphAvgDeg_def (G : SimpleGraph V) (k : ℕ) (M : ℝ) :
    HasBoundedSubgraphAvgDeg G k M =
      ∀ (S : Finset V), S.card ≤ k →
        ∀ [DecidableRel G.Adj], G.inducedAverageDegree S ≤ M := by rfl

/-- Equivalent edge-count formulation of `HasBoundedSubgraphAvgDeg`: every finite set $S$ of size
at most $k$ satisfies $2 e(G[S]) \le M |S|$. -/
theorem hasBoundedSubgraphAvgDeg_iff_edgeCount {G : SimpleGraph V} {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    HasBoundedSubgraphAvgDeg G k M ↔
      ∀ (S : Finset V), S.card ≤ k → ∀ [DecidableRel G.Adj],
        2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ M * (S.card : ℝ) := by
  constructor
  · intro h S hSk _
    have havg := h S hSk
    rw [SimpleGraph.inducedAverageDegree_eq_two_mul_card_edgeFinset_div] at havg
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
        ext e; rcases e with ⟨⟨x, hx⟩, _⟩; simp at hx
      simp [hempty]
    · have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      exact (div_le_iff₀ hpos).mp havg
  · intro h S hSk _
    rw [SimpleGraph.inducedAverageDegree_eq_two_mul_card_edgeFinset_div]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hM
    · have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      exact (div_le_iff₀ hpos).mpr (h S hSk)

/-- The number of edges leaving a finite set $S$ in a locally finite graph $G$, computed as
$\sum_{v \in S} |N_G(v) \setminus S|$. -/
noncomputable def edgeBoundaryCard (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) : ℕ := by
  classical exact ∑ v ∈ S, ((G.neighborFinset v) \ S).card

/-- Definitional unfolding of `edgeBoundaryCard`. -/
lemma edgeBoundaryCard_def (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    edgeBoundaryCard G S =
      by classical exact ∑ v ∈ S, ((G.neighborFinset v) \ S).card := by rfl

/-- The **edge Cheeger constant** $h(G)$ of a locally finite graph $G$, defined as the infimum
of $e(S, V \setminus S) / |S|$ over all nonempty finite subsets $S \subseteq V$. -/
noncomputable def edgeCheegerConstant (G : SimpleGraph V) [G.LocallyFinite] : ℝ :=
  sInf {r : ℝ | ∃ S : Finset V, S.Nonempty ∧
    r = (edgeBoundaryCard G S : ℝ) / (S.card : ℝ)}

/-- Definitional unfolding of `edgeCheegerConstant`. -/
lemma edgeCheegerConstant_def (G : SimpleGraph V) [G.LocallyFinite] :
    edgeCheegerConstant G =
      sInf {r : ℝ | ∃ S : Finset V, S.Nonempty ∧
        r = (edgeBoundaryCard G S : ℝ) / (S.card : ℝ)} := by rfl

/-- For a locally finite graph $G$, $h(G) \le e(S, V \setminus S) / |S|$ for every nonempty finite
set $S$. -/
theorem edgeCheegerConstant_le_div (G : SimpleGraph V) [G.LocallyFinite]
    {S : Finset V} (hS : S.Nonempty) :
    edgeCheegerConstant G ≤ (edgeBoundaryCard G S : ℝ) / (S.card : ℝ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨T, _, rfl⟩
    positivity
  · exact ⟨S, hS, rfl⟩

/-- A graph $F$ is a **$\Delta$-ary pseudoforest** if it is a pseudoforest in which every acyclic
component is a rooted $\Delta$-ary tree (one vertex of degree $\Delta$ and all others of degree
$\Delta + 1$) and every cyclic component is $(\Delta + 1)$-regular. -/
def IsDeltaAryPseudoforest (Δ : ℕ) (F : SimpleGraph V) [F.LocallyFinite] : Prop :=
  F.IsPseudoforest ∧
    ∀ C : F.ConnectedComponent,
      ((F.induce C.supp).IsAcyclic ∧
          ∃ r : C.supp, F.degree r.1 = Δ ∧ ∀ v : C.supp, v ≠ r → F.degree v.1 = Δ + 1) ∨
        (¬ (F.induce C.supp).IsAcyclic ∧ ∀ v : C.supp, F.degree v.1 = Δ + 1)

/-- Definitional unfolding of `IsDeltaAryPseudoforest`. -/
lemma isDeltaAryPseudoforest_def (Δ : ℕ) (F : SimpleGraph V) [F.LocallyFinite] :
    IsDeltaAryPseudoforest Δ F =
      (F.IsPseudoforest ∧
        ∀ C : F.ConnectedComponent,
          ((F.induce C.supp).IsAcyclic ∧
              ∃ r : C.supp, F.degree r.1 = Δ ∧ ∀ v : C.supp, v ≠ r → F.degree v.1 = Δ + 1) ∨
            (¬ (F.induce C.supp).IsAcyclic ∧ ∀ v : C.supp, F.degree v.1 = Δ + 1)) := by rfl

/-- A spanning subgraph $F \le G$ is **component-wise induced** in $G$ if every connected component
of $F$ is an induced subgraph of $G$. -/
def IsComponentWiseInduced (F G : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ (C : F.ConnectedComponent) (u v : V),
    u ∈ C.supp → v ∈ C.supp → G.Adj u v → F.Adj u v

/-- Definitional unfolding of `IsComponentWiseInduced`. -/
lemma isComponentWiseInduced_def (F G : SimpleGraph V) :
    IsComponentWiseInduced F G =
      (F ≤ G ∧ ∀ (C : F.ConnectedComponent) (u v : V),
        u ∈ C.supp → v ∈ C.supp → G.Adj u v → F.Adj u v) := by rfl

/-- A graph $J \le G$ contains a copy of $H$ as an **induced subgraph of $G$** if there is a
graph embedding $f : H \hookrightarrow_g G$ whose edges all lie in $J$. -/
def ContainsInducedIn {W : Type*} (J G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : H ↪g G, ∀ ⦃u v : W⦄, H.Adj u v → J.Adj (f u) (f v)

/-- Definitional unfolding of `ContainsInducedIn`. -/
lemma containsInducedIn_def {W : Type*} (J G : SimpleGraph V) (H : SimpleGraph W) :
    ContainsInducedIn J G H =
      ∃ f : H ↪g G, ∀ ⦃u v : W⦄, H.Adj u v → J.Adj (f u) (f v) := by rfl

/-- When $J = G$, `ContainsInducedIn G G H` is equivalent to `Nonempty (H ↪g G)`. -/
@[simp]
theorem containsInducedIn_self_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ContainsInducedIn G G H ↔ Nonempty (H ↪g G) := by
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, fun _ _ huv ↦ f.map_rel_iff.mpr huv⟩⟩

/-- A graph $G$ is **$q$-colour induced edge-Ramsey** for $H$ if in every $q$-colouring of the
edges of $G$, some colour class spans a copy of $H$ that is induced in $G$. -/
def IsInducedEdgeRamsey {W : Type*} (q : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ c : G.edgeSet → Fin q, ∃ col : Fin q,
    ContainsInducedIn
      (SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = col}) G H

/-- Definitional unfolding of `IsInducedEdgeRamsey`. -/
lemma isInducedEdgeRamsey_def {W : Type*} (q : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    IsInducedEdgeRamsey q G H =
      ∀ c : G.edgeSet → Fin q, ∃ col : Fin q,
        ContainsInducedIn
          (SimpleGraph.fromEdgeSet
            {e : Sym2 V | ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = col}) G H := by rfl

/-- The $2$-colour **induced size Ramsey number** $\hat{r}_{\mathrm{ind}}(H)$: the minimum number
of edges of a finite graph $G$ such that every $2$-colouring of $E(G)$ has a monochromatic copy
of $H$ that is induced in $G$. -/
noncomputable def inducedSizeRamseyNumber {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {m : ℕ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
    IsInducedEdgeRamsey 2 G H ∧ G.edgeSet.ncard = m}

/-- Definitional unfolding of `inducedSizeRamseyNumber`. -/
lemma inducedSizeRamseyNumber_def {W : Type*} (H : SimpleGraph W) :
    inducedSizeRamseyNumber H =
      sInf {m : ℕ | ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        IsInducedEdgeRamsey 2 G H ∧ G.edgeSet.ncard = m} := by rfl

/-- Upper bound criterion for `inducedSizeRamseyNumber`. -/
theorem inducedSizeRamseyNumber_le_of_isInducedEdgeRamsey {W : Type*} {N : ℕ}
    {G : SimpleGraph (Fin N)} {H : SimpleGraph W}
    (hG : IsInducedEdgeRamsey 2 G H) :
    inducedSizeRamseyNumber H ≤ G.edgeSet.ncard := by
  exact Nat.sInf_le ⟨N, G, hG, rfl⟩

/-- The $2$-colour **induced Ramsey number** $r_{\mathrm{ind}}(H)$: the minimum number of vertices
of a finite graph $G$ such that every $2$-colouring of $E(G)$ has a monochromatic copy of $H$ that
is induced in $G$. -/
noncomputable def inducedRamseyNumber {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsInducedEdgeRamsey 2 G H}

/-- Definitional unfolding of `inducedRamseyNumber`. -/
lemma inducedRamseyNumber_def {W : Type*} (H : SimpleGraph W) :
    inducedRamseyNumber H =
      sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsInducedEdgeRamsey 2 G H} := by rfl

/-- Upper bound criterion for `inducedRamseyNumber`. -/
theorem inducedRamseyNumber_le_of_isInducedEdgeRamsey {W : Type*} {N : ℕ}
    {G : SimpleGraph (Fin N)} {H : SimpleGraph W}
    (hG : IsInducedEdgeRamsey 2 G H) :
    inducedRamseyNumber H ≤ N := by
  exact Nat.sInf_le ⟨G, hG⟩

end GraphAndRamseyDefs

end Papers.arxiv_2406_04260
