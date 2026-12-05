module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul M. Falcon, K. Abirami, N. Mohanapriya,
   Dafik, "Enhancing Data Security through Rainbow Antimagic Graph Coloring for Secret-Share
   Distribution and Reconstruction", arXiv:2404.16843, https://arxiv.org/abs/2404.16843.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Rainbow Antimagic Graph Coloring and Connection Number

Core definitions and foundational properties for the formalization of
*Enhancing Data Security through Rainbow Antimagic Graph Coloring for Secret-Share
Distribution and Reconstruction* (`arXiv:2404.16843`), based on `SimpleGraph` and
`SimpleGraph.pathGraph` from Mathlib.

## Main definitions

- `Papers.«arxiv-2404.16843».edgeWeight`: edge weight `w_f(uv) = f(u) + f(v)` on `Sym2 V`.
- `Papers.«arxiv-2404.16843».IsBijectiveVertexLabeling`: bijective vertex labeling
  `f : V → {1, 2, ..., |V|}`.
- `Papers.«arxiv-2404.16843».IsRainbowWalk`: walk whose edges have pairwise distinct weights.
- `Papers.«arxiv-2404.16843».edgeColorSet`: set of induced edge weights `{f(u) + f(v) | uv ∈ E(G)}`.
- `Papers.«arxiv-2404.16843».IsRainbowAntimagicLabeling`: bijective vertex labeling inducing a
  rainbow path between every pair of vertices.
- `Papers.«arxiv-2404.16843».rainbowAntimagicConnectionNumber`: the rainbow antimagic connection
  number $\mathrm{rac}(G) \in \mathbb{N} \cup \{\infty\}$.

## Main results

- `Papers.«arxiv-2404.16843».edgeWeight_ne_of_injective`: an injective vertex labeling induces
  distinct colors on edges sharing an endpoint (`main.tex:55`).
- `Papers.«arxiv-2404.16843».rainbowAntimagicConnectionNumber_congr`: graph isomorphism
  invariance of $\mathrm{rac}(G)$.
- `Papers.«arxiv-2404.16843».degree_le_rainbowAntimagicConnectionNumber` and
  `Papers.«arxiv-2404.16843».edist_le_rainbowAntimagicConnectionNumber`: universal degree and
  distance lower bounds on $\mathrm{rac}(G)$.
- `Papers.«arxiv-2404.16843».isRainbowAntimagicLabeling_of_diam_le_two`: every bijective vertex
  labeling of a graph of diameter at most `2` is rainbow antimagic.
- `Papers.«arxiv-2404.16843».rainbowAntimagicConnectionNumber_pathGraph`: baseline identity
  $\mathrm{rac}(P_p) = |E(P_p)| = p - 1$ for `2 ≤ p` (`main.tex:180, 293, 337`).
-/

public section

namespace Papers.arxiv_2404_16843

open SimpleGraph

/-! ### 1. Induced Edge Weights and Bijective Vertex Labelings -/

section CoreDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The edge weight `w_f(uv) = f(u) + f(v)` on unordered pairs `Sym2 V` induced by a vertex
labeling `f : V → ℕ`. -/
def edgeWeight (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ add_comm _ _⟩

/-- Evaluation of `edgeWeight` on an unordered pair `s(u, v)`. -/
@[simp]
theorem edgeWeight_mk (f : V → ℕ) (u v : V) : edgeWeight f s(u, v) = f u + f v := by
  rfl

/-- An injective vertex labeling assigns distinct edge weights to any two distinct edges incident
on a common vertex (`main.tex:55`). -/
theorem edgeWeight_ne_of_injective {f : V → ℕ} (hf : Function.Injective f) {u v w : V}
    (hvw : v ≠ w) : edgeWeight f s(u, v) ≠ edgeWeight f s(u, w) := by
  intro heq
  simp only [edgeWeight_mk, Nat.add_left_cancel_iff] at heq
  exact hvw (hf heq)

/-- A vertex labeling `f : V → ℕ` is a **bijective vertex labeling** if it bijects `V` onto
`{1, 2, ..., |V|}`. -/
def IsBijectiveVertexLabeling (f : V → ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V))

/-- Characterization of `IsBijectiveVertexLabeling`. -/
theorem isBijectiveVertexLabeling_iff {f : V → ℕ} :
    IsBijectiveVertexLabeling f ↔ Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) := by
  rfl

/-- Every bijective vertex labeling is injective. -/
theorem IsBijectiveVertexLabeling.injective {f : V → ℕ} (hf : IsBijectiveVertexLabeling f) :
    Function.Injective f :=
  Set.injOn_univ.mp hf.injOn

/-- Every vertex label under a bijective vertex labeling is at least `1`. -/
theorem IsBijectiveVertexLabeling.one_le {f : V → ℕ} (hf : IsBijectiveVertexLabeling f) (v : V) :
    1 ≤ f v :=
  (hf.mapsTo (Set.mem_univ v)).1

/-- Every vertex label under a bijective vertex labeling is at most `Nat.card V`. -/
theorem IsBijectiveVertexLabeling.le_natCard {f : V → ℕ} (hf : IsBijectiveVertexLabeling f)
    (v : V) : f v ≤ Nat.card V :=
  (hf.mapsTo (Set.mem_univ v)).2

/-- On a finite vertex type, an injective map into `{1, ..., |V|}` is a bijective vertex
labeling. -/
theorem isBijectiveVertexLabeling_of_mapsTo_of_injective [Finite V] {f : V → ℕ}
    (hmaps : ∀ v : V, 1 ≤ f v ∧ f v ≤ Nat.card V) (hinj : Function.Injective f) :
    IsBijectiveVertexLabeling f := by
  classical
  have := Fintype.ofFinite V
  rw [isBijectiveVertexLabeling_iff]
  refine ⟨fun v _ ↦ hmaps v, Set.injOn_univ.mpr hinj, fun k hk ↦ ?_⟩
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 (Nat.card V) := by
    intro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hmaps v)
  have hcard : (Finset.Icc 1 (Nat.card V)).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc,
      Nat.card_eq_fintype_card]
    omega
  have heq : Finset.univ.image f = Finset.Icc 1 (Nat.card V) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hk' : k ∈ Finset.univ.image f := heq ▸ Finset.mem_Icc.mpr hk
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hk'
  exact ⟨v, Set.mem_univ v, hv⟩

/-- Precomposing with a vertex equivalence preserves bijective vertex labelings. -/
theorem isBijectiveVertexLabeling_comp_equiv_iff (e : V ≃ W) (f : W → ℕ) :
    IsBijectiveVertexLabeling (f ∘ e) ↔ IsBijectiveVertexLabeling f := by
  rw [isBijectiveVertexLabeling_iff, isBijectiveVertexLabeling_iff, Nat.card_congr e]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.bijective.bijOn_univ⟩
  have h' := h.comp e.symm.bijective.bijOn_univ
  rwa [show (f ∘ e) ∘ e.symm = f from funext fun w ↦ congrArg f (e.apply_symm_apply w)] at h'

/-! ### 2. Rainbow Walks, Edge Color Sets, and Rainbow Antimagic Labelings -/

/-- A walk `w : G.Walk u v` is a **rainbow walk** under vertex labeling `f : V → ℕ` if the edge
weights along `w` are pairwise distinct. -/
def IsRainbowWalk {u v : V} (f : V → ℕ) (w : G.Walk u v) : Prop :=
  (w.edges.map (edgeWeight f)).Nodup

/-- Characterization of `IsRainbowWalk`. -/
theorem isRainbowWalk_iff {u v : V} {f : V → ℕ} {w : G.Walk u v} :
    IsRainbowWalk f w ↔ (w.edges.map (edgeWeight f)).Nodup := by
  rfl

/-- The empty walk is always rainbow. -/
@[simp]
theorem isRainbowWalk_nil (f : V → ℕ) (u : V) :
    IsRainbowWalk f (Walk.nil : G.Walk u u) := by
  simp [IsRainbowWalk]

/-- A single-edge walk is always rainbow. -/
@[simp]
theorem isRainbowWalk_cons_nil {u v : V} (h : G.Adj u v) (f : V → ℕ) :
    IsRainbowWalk f (Walk.cons h Walk.nil) := by
  simp [IsRainbowWalk]

/-- A two-step walk between distinct endpoints is rainbow under any injective vertex labeling. -/
theorem isRainbowWalk_cons_cons_nil {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v)
    {f : V → ℕ} (hf : Function.Injective f) (huv : u ≠ v) :
    IsRainbowWalk f (Walk.cons h₁ (Walk.cons h₂ Walk.nil)) := by
  rw [isRainbowWalk_iff]
  simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, edgeWeight_mk,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
  exact ⟨fun heq ↦ huv (hf (by omega)), not_false⟩

/-- Reversing a rainbow walk yields a rainbow walk. -/
theorem IsRainbowWalk.reverse {u v : V} {f : V → ℕ} {w : G.Walk u v}
    (hw : IsRainbowWalk f w) : IsRainbowWalk f w.reverse := by
  rw [isRainbowWalk_iff, Walk.edges_reverse, List.map_reverse, List.nodup_reverse]
  exact hw

/-- Bypassing loops in a rainbow walk preserves the rainbow property and yields a rainbow path. -/
theorem IsRainbowWalk.toPath [DecidableEq V] {u v : V} {f : V → ℕ} {w : G.Walk u v}
    (hw : IsRainbowWalk f w) : IsRainbowWalk f w.toPath.1 :=
  hw.sublist (w.edges_bypass_sublist_edges.map (edgeWeight f))

/-- Mapping a rainbow walk along a graph homomorphism preserves the rainbow property under
precomposed vertex labelings. -/
theorem IsRainbowWalk.map {u v : V} {f : W → ℕ} (φ : G →g H) {w : G.Walk u v}
    (hw : IsRainbowWalk (f ∘ φ) w) : IsRainbowWalk f (w.map φ) := by
  rw [isRainbowWalk_iff, Walk.edges_map, List.map_map]
  have hcomp : edgeWeight f ∘ Sym2.map φ = edgeWeight (f ∘ φ) := by
    funext e
    induction e using Sym2.ind with
    | _ a b => rfl
  rw [hcomp]
  exact hw

/-- The set of induced edge colors (weights) of `G` under vertex labeling `f : V → ℕ`. -/
def edgeColorSet (G : SimpleGraph V) (f : V → ℕ) : Set ℕ :=
  edgeWeight f '' G.edgeSet

/-- Membership characterization for `edgeColorSet`. -/
theorem mem_edgeColorSet_iff {f : V → ℕ} {c : ℕ} :
    c ∈ edgeColorSet G f ↔ ∃ u v : V, G.Adj u v ∧ f u + f v = c := by
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, he, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), huv, rfl⟩

/-- Every edge color along a walk belongs to `edgeColorSet G f`. -/
theorem mem_edgeColorSet_of_mem_edges {u v : V} {f : V → ℕ} {w : G.Walk u v}
    {e : Sym2 V} (he : e ∈ w.edges) : edgeWeight f e ∈ edgeColorSet G f :=
  ⟨e, Walk.edges_subset_edgeSet w he, rfl⟩

/-- On a finite graph with decidable adjacency, `edgeColorSet G f` equals the image of
`G.edgeFinset` under `edgeWeight f`. -/
theorem edgeColorSet_eq_coe_image [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) :
    edgeColorSet G f = ((G.edgeFinset.image (edgeWeight f) : Finset ℕ) : Set ℕ) := by
  ext c
  simp [edgeColorSet]

/-- Cardinality formula for `edgeColorSet` on finite graphs. -/
theorem ncard_edgeColorSet_eq_card_image [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) :
    (edgeColorSet G f).ncard = (G.edgeFinset.image (edgeWeight f)).card := by
  rw [edgeColorSet_eq_coe_image, Set.ncard_coe_finset]

/-- Upper bound on `(edgeColorSet G f).ncard` via an explicit finite superset of colors. -/
theorem ncard_edgeColorSet_le_of_subset {f : V → ℕ} {S : Finset ℕ}
    (hsub : ∀ u v : V, G.Adj u v → f u + f v ∈ S) :
    (edgeColorSet G f).ncard ≤ S.card := by
  have h : edgeColorSet G f ⊆ (S : Set ℕ) := by
    intro c hc
    obtain ⟨u, v, huv, rfl⟩ := mem_edgeColorSet_iff.mp hc
    exact hsub u v huv
  exact (Set.ncard_le_ncard h (Finset.finite_toSet S)).trans_eq (Set.ncard_coe_finset S)

/-- Graph isomorphisms preserve the induced edge-color set under precomposition. -/
theorem edgeColorSet_comp_iso (φ : G ≃g H) (f : W → ℕ) :
    edgeColorSet G (f ∘ φ) = edgeColorSet H f := by
  ext c
  simp only [mem_edgeColorSet_iff, Function.comp_apply]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨φ u, φ v, φ.map_rel_iff.mpr huv, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨φ.symm x, φ.symm y, φ.symm.map_rel_iff.mpr hxy, ?_⟩
    simp

/-- A vertex labeling `f : V → ℕ` is a **rainbow antimagic labeling** of `G` if `f` is a
bijective vertex labeling onto `{1, ..., |V|}` and every pair of vertices `u, v : V` is joined by
a rainbow path in `G`. -/
def IsRainbowAntimagicLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsBijectiveVertexLabeling f ∧ ∀ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ IsRainbowWalk f w

/-- Characterization of `IsRainbowAntimagicLabeling` via arbitrary rainbow walks (since bypassing
a rainbow walk yields a rainbow path). -/
theorem isRainbowAntimagicLabeling_iff_exists_walk {f : V → ℕ} :
    IsRainbowAntimagicLabeling G f ↔
      IsBijectiveVertexLabeling f ∧ ∀ u v : V, ∃ w : G.Walk u v, IsRainbowWalk f w := by
  classical
  refine ⟨fun ⟨hbij, hpath⟩ ↦ ⟨hbij, fun u v ↦ ?_⟩, fun ⟨hbij, hwalk⟩ ↦ ⟨hbij, fun u v ↦ ?_⟩⟩
  · obtain ⟨w, _, hw⟩ := hpath u v
    exact ⟨w, hw⟩
  · obtain ⟨w, hw⟩ := hwalk u v
    exact ⟨w.toPath.1, w.toPath.2, IsRainbowWalk.toPath hw⟩

/-- Every bijective vertex labeling of a graph of diameter at most `2` is a rainbow antimagic
labeling. -/
theorem isRainbowAntimagicLabeling_of_diam_le_two {f : V → ℕ} (hbij : IsBijectiveVertexLabeling f)
    (hdiam : ∀ u v : V, u = v ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v) :
    IsRainbowAntimagicLabeling G f := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨hbij, fun u v ↦ ?_⟩
  rcases hdiam u v with rfl | huv | ⟨w, huw, hwv⟩
  · exact ⟨Walk.nil, isRainbowWalk_nil f u⟩
  · exact ⟨Walk.cons huv Walk.nil, isRainbowWalk_cons_nil huv f⟩
  · by_cases hEq : u = v
    · subst hEq
      exact ⟨Walk.nil, isRainbowWalk_nil f u⟩
    · exact ⟨Walk.cons huw (Walk.cons hwv Walk.nil),
        isRainbowWalk_cons_cons_nil huw hwv hbij.injective hEq⟩

/-- Graph isomorphisms preserve rainbow antimagic labelings under precomposition. -/
theorem isRainbowAntimagicLabeling_comp_iso_iff (φ : G ≃g H) (f : W → ℕ) :
    IsRainbowAntimagicLabeling G (f ∘ φ) ↔ IsRainbowAntimagicLabeling H f := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk, isRainbowAntimagicLabeling_iff_exists_walk]
  have hbij : IsBijectiveVertexLabeling (f ∘ φ) ↔ IsBijectiveVertexLabeling f :=
    isBijectiveVertexLabeling_comp_equiv_iff φ.toEquiv f
  refine and_congr hbij ⟨fun hG x y ↦ ?_, fun hH u v ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hG (φ.symm x) (φ.symm y)
    refine ⟨(w.map φ.toHom).copy (φ.apply_symm_apply x) (φ.apply_symm_apply y), ?_⟩
    rw [isRainbowWalk_iff, Walk.edges_copy]
    exact IsRainbowWalk.map φ.toHom hw
  · obtain ⟨w, hw⟩ := hH (φ u) (φ v)
    have hw' : IsRainbowWalk ((f ∘ φ) ∘ φ.symm) w := by
      have hfun : (f ∘ φ) ∘ φ.symm = f := funext fun z ↦ congrArg f (φ.apply_symm_apply z)
      rwa [hfun]
    refine ⟨(w.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v), ?_⟩
    rw [isRainbowWalk_iff, Walk.edges_copy]
    exact IsRainbowWalk.map φ.symm.toHom hw'

/-! ### 3. Rainbow Antimagic Connection Number and Universal Lower Bounds -/

/-- The **rainbow antimagic connection number** $\mathrm{rac}(G) \in \mathbb{N} \cup \{\infty\}$
of a simple graph `G`: the minimum number of distinct induced edge weights over all rainbow
antimagic labelings `f : V → ℕ` (returning `⊤` when no rainbow antimagic labeling exists). -/
noncomputable def rainbowAntimagicConnectionNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ f : {f : V → ℕ // IsRainbowAntimagicLabeling G f}, ((edgeColorSet G f.1).ncard : ℕ∞)

/-- Any rainbow antimagic labeling `f` gives an upper bound on
`rainbowAntimagicConnectionNumber G`. -/
theorem rainbowAntimagicConnectionNumber_le {f : V → ℕ} (hf : IsRainbowAntimagicLabeling G f) :
    rainbowAntimagicConnectionNumber G ≤ ((edgeColorSet G f).ncard : ℕ∞) :=
  iInf_le (fun g : {g : V → ℕ // IsRainbowAntimagicLabeling G g} ↦
    ((edgeColorSet G g.1).ncard : ℕ∞)) ⟨f, hf⟩

/-- Lower-bound characterization for `rainbowAntimagicConnectionNumber G`. -/
theorem le_rainbowAntimagicConnectionNumber_iff {k : ℕ∞} :
    k ≤ rainbowAntimagicConnectionNumber G ↔
      ∀ f : V → ℕ, IsRainbowAntimagicLabeling G f → k ≤ ((edgeColorSet G f).ncard : ℕ∞) := by
  rw [rainbowAntimagicConnectionNumber, le_iInf_iff]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h ⟨f, hf⟩ ↦ h f hf⟩

/-- Graph isomorphisms preserve `rainbowAntimagicConnectionNumber`. -/
theorem rainbowAntimagicConnectionNumber_congr (φ : G ≃g H) :
    rainbowAntimagicConnectionNumber G = rainbowAntimagicConnectionNumber H := by
  apply le_antisymm
  · rw [le_rainbowAntimagicConnectionNumber_iff]
    intro f hf
    have hcomp : IsRainbowAntimagicLabeling G (f ∘ φ) :=
      (isRainbowAntimagicLabeling_comp_iso_iff φ f).mpr hf
    calc rainbowAntimagicConnectionNumber G
        ≤ ((edgeColorSet G (f ∘ φ)).ncard : ℕ∞) := rainbowAntimagicConnectionNumber_le hcomp
      _ = ((edgeColorSet H f).ncard : ℕ∞) := by rw [edgeColorSet_comp_iso φ f]
  · rw [le_rainbowAntimagicConnectionNumber_iff]
    intro f hf
    have hcomp : IsRainbowAntimagicLabeling H (f ∘ φ.symm) :=
      (isRainbowAntimagicLabeling_comp_iso_iff φ.symm f).mpr hf
    calc rainbowAntimagicConnectionNumber H
        ≤ ((edgeColorSet H (f ∘ φ.symm)).ncard : ℕ∞) := rainbowAntimagicConnectionNumber_le hcomp
      _ = ((edgeColorSet G f).ncard : ℕ∞) := by rw [edgeColorSet_comp_iso φ.symm f]

/-- Universal degree lower bound: for any vertex `v` of a finite graph `G`,
`G.degree v ≤ rainbowAntimagicConnectionNumber G`. -/
theorem degree_le_rainbowAntimagicConnectionNumber [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.degree v : ℕ∞) ≤ rainbowAntimagicConnectionNumber G := by
  rw [le_rainbowAntimagicConnectionNumber_iff]
  intro f hf
  rw [Nat.cast_le, ncard_edgeColorSet_eq_card_image, ← card_neighborFinset_eq_degree]
  let g : V → ℕ := fun w ↦ f v + f w
  have hinj : Set.InjOn g (G.neighborFinset v : Set V) := by
    intro w₁ _ w₂ _ h
    exact hf.1.injective (Nat.add_left_cancel h)
  have hsub : (G.neighborFinset v).image g ⊆ G.edgeFinset.image (edgeWeight f) := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_image.mpr ⟨s(v, w), ?_, rfl⟩
    exact mem_edgeFinset.mpr ((mem_neighborFinset G v w).mp hw)
  calc (G.neighborFinset v).card
      = ((G.neighborFinset v).image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (G.edgeFinset.image (edgeWeight f)).card := Finset.card_le_card hsub

/-- Universal distance lower bound: for any vertices `u, v` of a finite graph `G`,
`G.edist u v ≤ rainbowAntimagicConnectionNumber G`. -/
theorem edist_le_rainbowAntimagicConnectionNumber [Finite V] (u v : V) :
    G.edist u v ≤ rainbowAntimagicConnectionNumber G := by
  classical
  have := Fintype.ofFinite V
  rw [le_rainbowAntimagicConnectionNumber_iff]
  intro f hf
  obtain ⟨w, _, hw⟩ := hf.2 u v
  have hlen : (w.length : ℕ) ≤ (edgeColorSet G f).ncard := by
    have hnodup : (w.edges.map (edgeWeight f)).Nodup := hw
    have hcard : (w.edges.map (edgeWeight f)).toFinset.card = w.length := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map, Walk.length_edges]
    rw [← hcard, ncard_edgeColorSet_eq_card_image]
    refine Finset.card_le_card fun c hc ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact Finset.mem_image.mpr ⟨e, mem_edgeFinset.mpr (Walk.edges_subset_edgeSet w he), rfl⟩
  exact (G.edist_le w).trans (Nat.cast_le.mpr hlen)

end CoreDefs

/-! ### 4. Path Graph Baseline (`main.tex:180, 293, 337`) -/

section PathGraphBaseline

/-- Step-indexed increasing walk along `pathGraph p` from `i` to `j` with `i.val + d = j.val`. -/
def pathGraphWalkAux {p : ℕ} :
    ∀ (d : ℕ) {i j : Fin p}, i.val + d = j.val → (pathGraph p).Walk i j
  | 0, i, j, hd =>
    have heq : i = j := Fin.ext (by omega)
    heq ▸ Walk.nil
  | d + 1, i, j, hd =>
    let i' : Fin p := ⟨i.val + 1, by omega⟩
    have hadj : (pathGraph p).Adj i i' := (pathGraph_adj).mpr (Or.inl rfl)
    Walk.cons hadj (pathGraphWalkAux d (i := i') (j := j) (by simp [i']; omega))

/-- Length of `pathGraphWalkAux d hd` equals `d`. -/
theorem length_pathGraphWalkAux {p : ℕ} :
    ∀ (d : ℕ) {i j : Fin p} (hd : i.val + d = j.val), (pathGraphWalkAux d hd).length = d
  | 0, i, j, hd => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    rfl
  | d + 1, i, j, hd => by
    simp only [pathGraphWalkAux, Walk.length_cons]
    exact congrArg (· + 1) (length_pathGraphWalkAux d (i := ⟨i.val + 1, by omega⟩) (j := j)
      (by simp; omega))

/-- Every edge along `pathGraphWalkAux d hd` has the form `s(⟨k, _⟩, ⟨k + 1, _⟩)` with
`i.val ≤ k < j.val`. -/
theorem mem_edges_pathGraphWalkAux_iff {p : ℕ} :
    ∀ (d : ℕ) {i j : Fin p} (hd : i.val + d = j.val) {e : Sym2 (Fin p)},
      e ∈ (pathGraphWalkAux d hd).edges ↔
        ∃ (k : ℕ) (hk : k + 1 < p), i.val ≤ k ∧ k < j.val ∧
          e = s(⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩)
  | 0, i, j, hd, e => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp only [pathGraphWalkAux, Walk.edges_nil, List.not_mem_nil, false_iff, not_exists, not_and]
    intro k _ h1 h2
    omega
  | d + 1, i, j, hd, e => by
    simp only [pathGraphWalkAux, Walk.edges_cons, List.mem_cons]
    rw [mem_edges_pathGraphWalkAux_iff d (i := ⟨i.val + 1, by omega⟩) (j := j) (by simp; omega)]
    constructor
    · rintro (rfl | ⟨k, hk, h1, h2, rfl⟩)
      · exact ⟨i.val, by omega, le_rfl, by omega, rfl⟩
      · exact ⟨k, hk, by simp at h1; omega, h2, rfl⟩
    · rintro ⟨k, hk, h1, h2, rfl⟩
      by_cases hki : k = i.val
      · left
        subst hki
        rfl
      · right
        exact ⟨k, hk, by simp; omega, h2, rfl⟩

/-- Canonical increasing walk along `pathGraph p` from vertex `i` to vertex `j` (`i ≤ j`). -/
def pathGraphWalk {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) : (pathGraph p).Walk i j :=
  pathGraphWalkAux (j.val - i.val) (by omega)

/-- Length of `pathGraphWalk hij` equals `j.val - i.val`. -/
theorem length_pathGraphWalk {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    (pathGraphWalk hij).length = j.val - i.val :=
  length_pathGraphWalkAux (j.val - i.val) (by omega)

/-- Edge membership characterization for `pathGraphWalk`. -/
theorem mem_edges_pathGraphWalk_iff {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val)
    {e : Sym2 (Fin p)} :
    e ∈ (pathGraphWalk hij).edges ↔
      ∃ (k : ℕ) (hk : k + 1 < p), i.val ≤ k ∧ k < j.val ∧
        e = s(⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩) :=
  mem_edges_pathGraphWalkAux_iff (j.val - i.val) (by omega)

/-- Any walk in `pathGraph p` has length at least `j.val - i.val`. -/
theorem le_length_walk_pathGraph {p : ℕ} {i j : Fin p} (w : (pathGraph p).Walk i j) :
    j.val - i.val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv w ih =>
    rw [pathGraph_adj] at huv
    rw [Walk.length_cons]
    omega

/-- In `pathGraph p` (`p ≥ 2`), the extended distance between endpoints `0` and `p - 1` is
`p - 1`. -/
theorem edist_pathGraph_endpoints {p : ℕ} (hp : 2 ≤ p) :
    (pathGraph p).edist ⟨0, by omega⟩ ⟨p - 1, by omega⟩ = ((p - 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · let w := pathGraphWalk (p := p) (i := ⟨0, by omega⟩) (j := ⟨p - 1, by omega⟩) (by simp)
    have hlen : w.length = p - 1 := by
      simpa [w] using length_pathGraphWalk (p := p) (i := ⟨0, by omega⟩) (j := ⟨p - 1, by omega⟩)
        (by simp)
    simpa [hlen] using (pathGraph p).edist_le w
  · rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (by simpa using le_length_walk_pathGraph w)

/-- Prepending an edge whose weight does not occur in a rainbow walk preserves the rainbow
property. -/
theorem isRainbowWalk_cons {V : Type*} {G : SimpleGraph V} {u v z : V} {f : V → ℕ}
    (h : G.Adj u v) {w : G.Walk v z} (hnot : f u + f v ∉ w.edges.map (edgeWeight f))
    (hw : IsRainbowWalk f w) : IsRainbowWalk f (Walk.cons h w) := by
  rw [isRainbowWalk_iff, Walk.edges_cons, List.map_cons, List.nodup_cons]
  exact ⟨hnot, hw⟩

/-- Edge-weight membership for the image of `pathGraphWalk` under a graph homomorphism `φ`. -/
theorem mem_map_edges_map_pathGraphWalk_iff {p : ℕ} {V : Type*} {G : SimpleGraph V}
    (φ : pathGraph p →g G) (f : V → ℕ) {i j : Fin p} (hij : i.val ≤ j.val) {c : ℕ} :
    c ∈ ((pathGraphWalk hij).map φ).edges.map (edgeWeight f) ↔
      ∃ (k : ℕ) (hk : k + 1 < p), i.val ≤ k ∧ k < j.val ∧
        f (φ ⟨k, Nat.lt_of_succ_lt hk⟩) + f (φ ⟨k + 1, hk⟩) = c := by
  rw [Walk.edges_map, List.map_map, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_edges_pathGraphWalk_iff hij).mp he
    exact ⟨k, hk, h1, h2, rfl⟩
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact ⟨s(⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩),
      (mem_edges_pathGraphWalk_iff hij).mpr ⟨k, hk, h1, h2, rfl⟩, rfl⟩

/-- If `f ∘ φ` assigns pairwise distinct edge weights to consecutive edges of `pathGraphWalkAux`,
then the mapped walk is rainbow. -/
private theorem isRainbowWalk_map_pathGraphWalkAux {p : ℕ} {V : Type*} {G : SimpleGraph V}
    (φ : pathGraph p →g G) (f : V → ℕ) :
    ∀ (d : ℕ) {i j : Fin p} (hd : i.val + d = j.val),
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ + 1 < p) (hk₂ : k₂ + 1 < p),
        i.val ≤ k₁ → k₁ < j.val → i.val ≤ k₂ → k₂ < j.val →
        f (φ ⟨k₁, Nat.lt_of_succ_lt hk₁⟩) + f (φ ⟨k₁ + 1, hk₁⟩) =
          f (φ ⟨k₂, Nat.lt_of_succ_lt hk₂⟩) + f (φ ⟨k₂ + 1, hk₂⟩) → k₁ = k₂) →
      IsRainbowWalk f ((pathGraphWalkAux d hd).map φ)
  | 0, i, j, hd, _ => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp [pathGraphWalkAux]
  | d + 1, i, j, hd, hinj => by
    rw [isRainbowWalk_iff]
    simp only [pathGraphWalkAux, Walk.map_cons, Walk.edges_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, isRainbowWalk_map_pathGraphWalkAux φ f d (i := ⟨i.val + 1, by omega⟩) (j := j)
      (by simp; omega) (fun k₁ k₂ hk₁ hk₂ h1a h1b h2a h2b heq ↦
        hinj k₁ k₂ hk₁ hk₂ (by simp at h1a; omega) h1b (by simp at h2a; omega) h2b heq)⟩
    intro hmem
    have hmem' : f (φ i) + f (φ ⟨i.val + 1, by omega⟩) ∈
        ((pathGraphWalk (i := ⟨i.val + 1, by omega⟩) (j := j) (by simp; omega)).map φ).edges.map
          (edgeWeight f) := by
      have hEqWalk : pathGraphWalkAux d (i := ⟨i.val + 1, by omega⟩) (j := j) (by simp; omega) =
          pathGraphWalk (i := ⟨i.val + 1, by omega⟩) (j := j) (by simp; omega) := by
        simp [pathGraphWalk, show j.val - (i.val + 1) = d by omega]
      simpa only [edgeWeight_mk, hEqWalk] using hmem
    obtain ⟨k, hk, h1, h2, hweq⟩ := (mem_map_edges_map_pathGraphWalk_iff φ f _).mp hmem'
    have hki : k = i.val :=
      hinj k i.val hk (by omega) (by simp at h1; omega) h2 le_rfl (by omega) hweq
    simp at h1
    omega

/-- If `f ∘ φ` assigns pairwise distinct edge weights to consecutive edges of `pathGraphWalk`,
then the mapped walk is rainbow. -/
theorem isRainbowWalk_map_pathGraphWalk {p : ℕ} {V : Type*} {G : SimpleGraph V}
    (φ : pathGraph p →g G) (f : V → ℕ) {i j : Fin p} (hij : i.val ≤ j.val)
    (hinj : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ + 1 < p) (hk₂ : k₂ + 1 < p),
      i.val ≤ k₁ → k₁ < j.val → i.val ≤ k₂ → k₂ < j.val →
      f (φ ⟨k₁, Nat.lt_of_succ_lt hk₁⟩) + f (φ ⟨k₁ + 1, hk₁⟩) =
        f (φ ⟨k₂, Nat.lt_of_succ_lt hk₂⟩) + f (φ ⟨k₂ + 1, hk₂⟩) → k₁ = k₂) :
    IsRainbowWalk f ((pathGraphWalk hij).map φ) :=
  isRainbowWalk_map_pathGraphWalkAux φ f (j.val - i.val) (by omega) hinj

/-- Appending a single edge to the end of a rainbow walk preserves the rainbow property when the
new edge weight does not appear in the walk. -/
theorem isRainbowWalk_append_edge {V : Type*} {G : SimpleGraph V} {u v z : V} {f : V → ℕ}
    {w : G.Walk u v} (hw : IsRainbowWalk f w) (h : G.Adj v z)
    (hnot : f v + f z ∉ w.edges.map (edgeWeight f)) :
    IsRainbowWalk f (w.append (Walk.cons h Walk.nil)) := by
  have hrev : IsRainbowWalk f (Walk.cons h.symm w.reverse) := by
    refine isRainbowWalk_cons h.symm ?_ hw.reverse
    rw [Walk.edges_reverse, List.map_reverse, List.mem_reverse, add_comm]
    exact hnot
  simpa [Walk.reverse_append] using hrev.reverse

/-- The edge count of `pathGraph p` is `p - 1` (`main.tex:180, 293, 337`). -/
theorem card_edgeFinset_pathGraph (p : ℕ) : (pathGraph p).edgeFinset.card = p - 1 := by
  cases p with
  | zero =>
    have hemp : (pathGraph 0).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    simp [hemp]
  | succ n =>
    have himg : (pathGraph (n + 1)).edgeFinset =
        (Finset.univ : Finset (Fin n)).image (fun k ↦ s(k.castSucc, k.succ)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image, Finset.mem_univ,
          true_and, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro (h | h)
          · refine ⟨⟨u.val, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext h⟩⟩
          · refine ⟨⟨v.val, by omega⟩, Or.inr ⟨Fin.ext rfl, Fin.ext h⟩⟩
        · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective n h1
      · have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        simp at hv1 hv2
        omega

/-- Standard sequential vertex labeling `v_t ↦ t + 1` of `pathGraph p`. -/
def pathLabeling (p : ℕ) (v : Fin p) : ℕ :=
  v.val + 1

/-- `pathLabeling p` is a bijective vertex labeling of `Fin p`. -/
theorem isBijectiveVertexLabeling_pathLabeling (p : ℕ) :
    IsBijectiveVertexLabeling (pathLabeling p) := by
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective (fun v ↦ ?_) (fun u v h ↦ ?_)
  · simp only [pathLabeling, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · exact Fin.ext (by simp [pathLabeling] at h; omega)

/-- Under `pathLabeling p`, `pathGraphWalkAux` is a rainbow walk because its edge weights are
strictly increasing (`2k + 3`). -/
theorem isRainbowWalk_pathLabeling_pathGraphWalkAux {p : ℕ} :
    ∀ (d : ℕ) {i j : Fin p} (hd : i.val + d = j.val),
      IsRainbowWalk (pathLabeling p) (pathGraphWalkAux d hd)
  | 0, i, j, hd => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp [pathGraphWalkAux]
  | d + 1, i, j, hd => by
    rw [isRainbowWalk_iff]
    simp only [pathGraphWalkAux, Walk.edges_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, isRainbowWalk_pathLabeling_pathGraphWalkAux d (i := ⟨i.val + 1, by omega⟩) (j := j)
      (by simp; omega)⟩
    intro hmem
    obtain ⟨e, he, hweq⟩ := List.mem_map.mp hmem
    obtain ⟨k, hk, h1, _, rfl⟩ := (mem_edges_pathGraphWalkAux_iff d _).mp he
    simp only [edgeWeight_mk, pathLabeling] at hweq h1
    omega

/-- `pathLabeling p` is a rainbow antimagic labeling of `pathGraph p`. -/
theorem isRainbowAntimagicLabeling_pathLabeling (p : ℕ) :
    IsRainbowAntimagicLabeling (pathGraph p) (pathLabeling p) := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  refine ⟨isBijectiveVertexLabeling_pathLabeling p, fun u v ↦ ?_⟩
  by_cases huv : u.val ≤ v.val
  · exact ⟨pathGraphWalk huv,
      isRainbowWalk_pathLabeling_pathGraphWalkAux (v.val - u.val) (by omega)⟩
  · exact ⟨(pathGraphWalk (by omega : v.val ≤ u.val)).reverse,
      (isRainbowWalk_pathLabeling_pathGraphWalkAux (u.val - v.val) (by omega)).reverse⟩

/-- Baseline theorem cited in `main.tex:180, 293, 337`: for `p ≥ 2`, the rainbow antimagic
connection number of the path graph `P_p` equals `|E(P_p)| = p - 1`. -/
theorem rainbowAntimagicConnectionNumber_pathGraph {p : ℕ} (hp : 2 ≤ p) :
    rainbowAntimagicConnectionNumber (pathGraph p) = ((p - 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have hle := rainbowAntimagicConnectionNumber_le (isRainbowAntimagicLabeling_pathLabeling p)
    have hcard : (edgeColorSet (pathGraph p) (pathLabeling p)).ncard ≤ p - 1 := by
      rw [ncard_edgeColorSet_eq_card_image]
      exact Finset.card_image_le.trans_eq (card_edgeFinset_pathGraph p)
    exact hle.trans (Nat.cast_le.mpr hcard)
  · rw [← edist_pathGraph_endpoints hp]
    exact edist_le_rainbowAntimagicConnectionNumber (G := pathGraph p)
      (⟨0, by omega⟩ : Fin p) (⟨p - 1, by omega⟩ : Fin p)

end PathGraphBaseline

end Papers.arxiv_2404_16843
