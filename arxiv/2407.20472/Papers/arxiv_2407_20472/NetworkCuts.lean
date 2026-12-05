module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Sugiura, "English version of
   "Screen-line counter location problem with O/D cut selection approach"", arXiv:2407.20472,
   https://arxiv.org/abs/2407.20472, DOI: https://doi.org/10.2208/jscejj.23-00244. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Data.ENat.Basic

/-!
# Directed Road Networks, $(s,t)$-Cuts, Path–Cut Duality, and Degree Upper Bounds

This module formalizes the foundational graph-cut theory for directed road networks from Satoshi
Sugiura's paper on the screen-line counter location problem with O/D cut selection, in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Directed links, subdigraph deletion, and star link sets**:
   directed links `Arc G`, origin and destination projections (`arcTail`, `arcHead`), link deletion
   `deleteArcs`, and finite outgoing/incoming star link sets (`outArcs`, `inArcs`) together with
   outdegree/indegree cardinality identities and pairwise disjointness across distinct vertices.
2. **Directed $(s,t)$-cuts, simple directed paths, and cut–path duality**:
   $(s,t)$-cuts `IsSTCut`, simple directed path link sets `pathArcs`, finite simple path
   enumerations `simplePaths`, link–path incidence `linkPathIncidence`, equivalence between
   $(s,t)$-cuts and hitting every simple directed path from `s` to `t`, and star-cut membership
   (`outArcs_isSTCut`, `inArcs_isSTCut`).
3. **Cut families and degree upper bounds**:
   all $(s,t)$-cuts `stCuts`, single-pair minimum cut cardinalities `minSTCutCard` and
   `minSTCutNatCard` with outdegree and indegree upper bounds, and single-origin /
   single-destination cut families (`originCutUnion`, `originAllDestCuts`, `destCutUnion`,
   `destAllOriginCuts`) with their minimum-cut outdegree and indegree upper bounds.

## Main declarations

- `Papers.arxiv_2407_20472.Arc`, `Papers.arxiv_2407_20472.arcTail`,
  `Papers.arxiv_2407_20472.arcHead`, `Papers.arxiv_2407_20472.deleteArcs`,
  `Papers.arxiv_2407_20472.outArcs`, `Papers.arxiv_2407_20472.inArcs`
- `Papers.arxiv_2407_20472.IsSTCut`, `Papers.arxiv_2407_20472.pathArcs`,
  `Papers.arxiv_2407_20472.simplePaths`, `Papers.arxiv_2407_20472.linkPathIncidence`,
  `Papers.arxiv_2407_20472.isSTCut_iff_not_reachableWithout`,
  `Papers.arxiv_2407_20472.isSTCut_iff_forall_not_isDirectedPathFromTo`,
  `Papers.arxiv_2407_20472.isSTCut_iff_forall_path_intersects`,
  `Papers.arxiv_2407_20472.isSTCut_iff_forall_mem_simplePaths_intersects`,
  `Papers.arxiv_2407_20472.outArcs_isSTCut`, `Papers.arxiv_2407_20472.inArcs_isSTCut`
- `Papers.arxiv_2407_20472.stCuts`, `Papers.arxiv_2407_20472.minSTCutCard`,
  `Papers.arxiv_2407_20472.minSTCutNatCard`,
  `Papers.arxiv_2407_20472.minSTCutCard_le_outDegree`,
  `Papers.arxiv_2407_20472.minSTCutCard_le_inDegree`,
  `Papers.arxiv_2407_20472.minSTCutNatCard_le_outDegree`,
  `Papers.arxiv_2407_20472.minSTCutNatCard_le_inDegree`
- `Papers.arxiv_2407_20472.originCutUnion`, `Papers.arxiv_2407_20472.originAllDestCuts`,
  `Papers.arxiv_2407_20472.minOriginAllDestCutCard`,
  `Papers.arxiv_2407_20472.minOriginAllDestCutNatCard`,
  `Papers.arxiv_2407_20472.minOriginAllDestCutCard_le_outDegree`,
  `Papers.arxiv_2407_20472.minOriginAllDestCutNatCard_le_outDegree`
- `Papers.arxiv_2407_20472.destCutUnion`, `Papers.arxiv_2407_20472.destAllOriginCuts`,
  `Papers.arxiv_2407_20472.minDestAllOriginCutCard`,
  `Papers.arxiv_2407_20472.minDestAllOriginCutNatCard`,
  `Papers.arxiv_2407_20472.minDestAllOriginCutCard_le_inDegree`,
  `Papers.arxiv_2407_20472.minDestAllOriginCutNatCard_le_inDegree`

## Source correspondence

- `tslp_csp_eng.tex`:
  - Network description and $(s,t)$-cut definition: `Arc`, `arcTail`, `arcHead`, `deleteArcs`,
    `IsSTCut`, `stCuts`, `simplePaths`, `linkPathIncidence`.
  - Cut-based formulation and path–cut hitting property:
    `isSTCut_iff_not_reachableWithout`, `isSTCut_iff_forall_not_isDirectedPathFromTo`,
    `isSTCut_iff_forall_path_intersects`, `isSTCut_iff_forall_mem_simplePaths_intersects`.
  - Star cuts and upper bounds on minimum cut sizes: `outArcs`, `inArcs`, `outArcs_isSTCut`,
    `inArcs_isSTCut`, `minSTCutCard_le_outDegree`, `minSTCutCard_le_inDegree`,
    `minSTCutNatCard_le_outDegree`, `minSTCutNatCard_le_inDegree`, `originCutUnion`,
    `originAllDestCuts`, `minOriginAllDestCutCard_le_outDegree`,
    `minOriginAllDestCutNatCard_le_outDegree`, `destCutUnion`, `destAllOriginCuts`,
    `minDestAllOriginCutCard_le_inDegree`, `minDestAllOriginCutNatCard_le_inDegree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_20472

/-! ### Section 1: Directed Links, Subdigraph Deletion, and Star Link Sets -/

section LinksAndStars

/-- A directed link (arc) of a directed road network `G`, represented as an ordered pair of
adjacent vertices together with its adjacency proof. -/
abbrev Arc {V : Type*} (G : Digraph V) : Type _ := {e : V × V // G.Adj e.1 e.2}

/-- The origin (tail) vertex of a directed link `e`. -/
def arcTail {V : Type*} {G : Digraph V} (e : Arc G) : V := e.1.1

/-- Definitional unfolding of `arcTail`. -/
lemma arcTail_def {V : Type*} {G : Digraph V} (e : Arc G) : arcTail e = e.1.1 := rfl

/-- Tail projection of a constructed directed link. -/
@[simp, grind =] lemma arcTail_mk {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    arcTail (⟨(u, v), h⟩ : Arc G) = u := rfl

/-- The destination (head) vertex of a directed link `e`. -/
def arcHead {V : Type*} {G : Digraph V} (e : Arc G) : V := e.1.2

/-- Definitional unfolding of `arcHead`. -/
lemma arcHead_def {V : Type*} {G : Digraph V} (e : Arc G) : arcHead e = e.1.2 := rfl

/-- Head projection of a constructed directed link. -/
@[simp, grind =] lemma arcHead_mk {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    arcHead (⟨(u, v), h⟩ : Arc G) = v := rfl

/-- The subdigraph obtained from `G` by deleting all directed links in `c`. -/
def deleteArcs {V : Type*} (G : Digraph V) (c : Set (Arc G)) : Digraph V where
  Adj u v := ∃ h : G.Adj u v, (⟨(u, v), h⟩ : Arc G) ∉ c

/-- Definitional unfolding of `deleteArcs`. -/
lemma deleteArcs_def {V : Type*} (G : Digraph V) (c : Set (Arc G)) :
    deleteArcs G c = ⟨fun u v ↦ ∃ h : G.Adj u v, (⟨(u, v), h⟩ : Arc G) ∉ c⟩ := rfl

/-- Adjacency characterization in the link-deleted digraph `deleteArcs G c`. -/
@[simp, grind =] theorem deleteArcs_adj {V : Type*} (G : Digraph V) (c : Set (Arc G))
    (u v : V) :
    (deleteArcs G c).Adj u v ↔ ∃ h : G.Adj u v, (⟨(u, v), h⟩ : Arc G) ∉ c := .rfl

/-- Deleting a set of directed links yields a spanning subdigraph of `G`. -/
theorem deleteArcs_le {V : Type*} (G : Digraph V) (c : Set (Arc G)) : deleteArcs G c ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- Deleting a larger set of directed links produces a smaller spanning subdigraph. -/
theorem deleteArcs_anti {V : Type*} (G : Digraph V) {c₁ c₂ : Set (Arc G)} (h : c₁ ⊆ c₂) :
    deleteArcs G c₂ ≤ deleteArcs G c₁ :=
  fun _ _ ⟨hadj, hc₂⟩ ↦ ⟨hadj, fun hc₁ ↦ hc₂ (h hc₁)⟩

/-- The finite set of all outgoing directed links from vertex `s` in `G`. -/
noncomputable def outArcs {V : Type*} [Fintype V] (G : Digraph V) (s : V) : Finset (Arc G) := by
  classical exact Finset.univ.filter fun e ↦ e.1.1 = s

/-- Definitional unfolding of `outArcs`. -/
lemma outArcs_def {V : Type*} [Fintype V] (G : Digraph V) (s : V) :
    outArcs G s = by classical exact Finset.univ.filter fun e ↦ e.1.1 = s := rfl

/-- Membership characterization for `outArcs`. -/
@[simp, grind =] theorem mem_outArcs_iff {V : Type*} [Fintype V] (G : Digraph V) (s : V)
    (e : Arc G) : e ∈ outArcs G s ↔ e.1.1 = s := by
  classical simp [outArcs]

/-- The number of outgoing directed links from `s` equals the outdegree of `s` in `G`. -/
theorem card_outArcs_eq_outDegree {V : Type*} [Fintype V] (G : Digraph V) (s : V) :
    (outArcs G s).card = G.outDegree s := by
  classical
  rw [G.outDegree_eq_card_filter s]
  refine Finset.card_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_
  · intro e he
    rw [mem_outArcs_iff] at he
    simpa [he] using e.2
  · intro e₁ he₁ e₂ he₂ h
    rw [mem_outArcs_iff] at he₁ he₂
    exact Subtype.ext (Prod.ext (he₁.trans he₂.symm) h)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨⟨(s, w), hw⟩, (mem_outArcs_iff G s _).2 rfl, rfl⟩

/-- Outgoing link sets at distinct origin vertices are pairwise disjoint. -/
theorem pairwise_disjoint_outArcs {V : Type*} [Fintype V] (G : Digraph V) :
    Pairwise fun s₁ s₂ : V ↦ Disjoint (outArcs G s₁) (outArcs G s₂) := by
  intro s₁ s₂ hne
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  rw [mem_outArcs_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- The finite set of all incoming directed links to vertex `t` in `G`. -/
noncomputable def inArcs {V : Type*} [Fintype V] (G : Digraph V) (t : V) : Finset (Arc G) := by
  classical exact Finset.univ.filter fun e ↦ e.1.2 = t

/-- Definitional unfolding of `inArcs`. -/
lemma inArcs_def {V : Type*} [Fintype V] (G : Digraph V) (t : V) :
    inArcs G t = by classical exact Finset.univ.filter fun e ↦ e.1.2 = t := rfl

/-- Membership characterization for `inArcs`. -/
@[simp, grind =] theorem mem_inArcs_iff {V : Type*} [Fintype V] (G : Digraph V) (t : V)
    (e : Arc G) : e ∈ inArcs G t ↔ e.1.2 = t := by
  classical simp [inArcs]

/-- The number of incoming directed links to `t` equals the indegree of `t` in `G`. -/
theorem card_inArcs_eq_inDegree {V : Type*} [Fintype V] (G : Digraph V) (t : V) :
    (inArcs G t).card = G.inDegree t := by
  classical
  rw [G.inDegree_eq_card_filter t]
  refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
  · intro e he
    rw [mem_inArcs_iff] at he
    simpa [he] using e.2
  · intro e₁ he₁ e₂ he₂ h
    rw [mem_inArcs_iff] at he₁ he₂
    exact Subtype.ext (Prod.ext h (he₁.trans he₂.symm))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨⟨(u, t), hu⟩, (mem_inArcs_iff G t _).2 rfl, rfl⟩

/-- Incoming link sets at distinct destination vertices are pairwise disjoint. -/
theorem pairwise_disjoint_inArcs {V : Type*} [Fintype V] (G : Digraph V) :
    Pairwise fun t₁ t₂ : V ↦ Disjoint (inArcs G t₁) (inArcs G t₂) := by
  intro t₁ t₂ hne
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  rw [mem_inArcs_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

end LinksAndStars

/-! ### Section 2: Directed $(s,t)$-Cuts, Simple Directed Paths, and Cut–Path Duality -/

section CutsAndPaths

/-- A set `c` of directed links is an `(s, t)`-cut in `G` if removing `c` leaves no directed
walk from `s` to `t`. -/
def IsSTCut {V : Type*} (G : Digraph V) (s t : V) (c : Set (Arc G)) : Prop :=
  ¬ Relation.ReflTransGen (deleteArcs G c).Adj s t

/-- Definitional unfolding of `IsSTCut`. -/
lemma isSTCut_def {V : Type*} (G : Digraph V) (s t : V) (c : Set (Arc G)) :
    IsSTCut G s t c = ¬ Relation.ReflTransGen (deleteArcs G c).Adj s t := rfl

/-- Characterization of `IsSTCut` via non-reachability in the link-deleted digraph. -/
@[simp, grind =] theorem isSTCut_iff {V : Type*} (G : Digraph V) (s t : V) (c : Set (Arc G)) :
    IsSTCut G s t c ↔ ¬ Relation.ReflTransGen (deleteArcs G c).Adj s t := .rfl

/-- Every superset of an `(s, t)`-cut is also an `(s, t)`-cut. -/
theorem IsSTCut.mono {V : Type*} {G : Digraph V} {s t : V} {c₁ c₂ : Set (Arc G)}
    (hsub : c₁ ⊆ c₂) (hc : IsSTCut G s t c₁) : IsSTCut G s t c₂ :=
  fun hreach ↦ hc (Relation.ReflTransGen.mono (deleteArcs_anti G hsub) _ _ hreach)

/-- No link set separates a vertex from itself. -/
theorem not_isSTCut_self {V : Type*} (G : Digraph V) (s : V) (c : Set (Arc G)) :
    ¬ IsSTCut G s s c :=
  fun h ↦ h Relation.ReflTransGen.refl

/-- The origin and destination of any `(s, t)`-cut are distinct vertices. -/
theorem IsSTCut.ne {V : Type*} {G : Digraph V} {s t : V} {c : Set (Arc G)}
    (hc : IsSTCut G s t c) : s ≠ t := by
  rintro rfl
  exact not_isSTCut_self G s c hc

/-- The finite set of directed links traversed by a simple directed path `P`. -/
noncomputable def pathArcs {V : Type*} {G : Digraph V} {s t : V}
    (P : TauCeti.SimplePath G.AdjHom s t) : Finset (Arc G) := by
  classical exact (P.1.arrows.map (Digraph.sigmaAdjHomEquiv G)).toFinset

/-- Definitional unfolding of `pathArcs`. -/
lemma pathArcs_def {V : Type*} {G : Digraph V} {s t : V}
    (P : TauCeti.SimplePath G.AdjHom s t) :
    pathArcs P = by classical exact (P.1.arrows.map (Digraph.sigmaAdjHomEquiv G)).toFinset :=
  rfl

private lemma sigmaAdjHomEquiv_mk {V : Type*} (G : Digraph V) {u v : V} (h : G.Adj u v) :
    Digraph.sigmaAdjHomEquiv G ⟨u, v, ⟨h⟩⟩ = ⟨(u, v), h⟩ := by
  rw [← Digraph.sigmaAdjHomEquiv_symm_apply ⟨(u, v), h⟩, Equiv.apply_symm_apply]

/-- Membership characterization for `pathArcs`. -/
@[simp, grind =] theorem mem_pathArcs_iff {V : Type*} {G : Digraph V} {s t : V}
    (P : TauCeti.SimplePath G.AdjHom s t) (e : Arc G) :
    e ∈ pathArcs P ↔ (⟨e.1.1, e.1.2, ⟨e.2⟩⟩ : Σ u v, G.AdjHom u v) ∈ P.1.arrows := by
  classical
  rw [pathArcs, List.mem_toFinset, List.mem_map, ← Digraph.sigmaAdjHomEquiv_symm_apply e]
  simp only [← Equiv.eq_symm_apply, exists_eq_right]

/-- The finite set of all simple directed paths from `s` to `t` in `G`. -/
noncomputable def simplePaths {V : Type*} [Fintype V] (G : Digraph V) (s t : V) :
    Finset (TauCeti.SimplePath G.AdjHom s t) :=
  TauCeti.simplePathFinset G.AdjHom s t

/-- Definitional unfolding of `simplePaths`. -/
lemma simplePaths_def {V : Type*} [Fintype V] (G : Digraph V) (s t : V) :
    simplePaths G s t = TauCeti.simplePathFinset G.AdjHom s t := rfl

/-- Every simple directed path from `s` to `t` belongs to `simplePaths G s t`. -/
@[simp] theorem mem_simplePaths {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (P : TauCeti.SimplePath G.AdjHom s t) : P ∈ simplePaths G s t :=
  TauCeti.mem_simplePathFinset P

/-- The link–path incidence entry for simple path `P` and directed link `e`, equal to `1`
when `e` lies on `P` and `0` otherwise. -/
noncomputable def linkPathIncidence {V : Type*} {G : Digraph V} {s t : V}
    (P : TauCeti.SimplePath G.AdjHom s t) (e : Arc G) : ℝ := by
  classical exact if e ∈ pathArcs P then 1 else 0

/-- Definitional unfolding of `linkPathIncidence`. -/
lemma linkPathIncidence_def {V : Type*} {G : Digraph V} {s t : V}
    (P : TauCeti.SimplePath G.AdjHom s t) (e : Arc G) :
    linkPathIncidence P e = by classical exact if e ∈ pathArcs P then 1 else 0 := rfl

/-- A link traversed by `P` has link–path incidence `1`. -/
@[simp, grind =] theorem linkPathIncidence_of_mem {V : Type*} {G : Digraph V} {s t : V}
    {P : TauCeti.SimplePath G.AdjHom s t} {e : Arc G} (he : e ∈ pathArcs P) :
    linkPathIncidence P e = 1 := by
  classical simp [linkPathIncidence, he]

/-- A link not traversed by `P` has link–path incidence `0`. -/
@[simp, grind =] theorem linkPathIncidence_of_notMem {V : Type*} {G : Digraph V} {s t : V}
    {P : TauCeti.SimplePath G.AdjHom s t} {e : Arc G} (he : e ∉ pathArcs P) :
    linkPathIncidence P e = 0 := by
  classical simp [linkPathIncidence, he]

/-- A link set `c` is an `(s, t)`-cut if and only if `t` is not reachable from `s` in `G`
without traversing links of `c`. -/
theorem isSTCut_iff_not_reachableWithout {V : Type*} (G : Digraph V) (s t : V)
    (c : Set (Arc G)) :
    IsSTCut G s t c ↔
      ¬ TauCeti.ReachableWithout (Q := G.AdjHom) (Digraph.sigmaAdjHomEquiv G ⁻¹' c) s t := by
  have hadj : (deleteArcs G c).Adj = fun u v ↦
      Nonempty (TauCeti.WithoutHom (Q := G.AdjHom) (Digraph.sigmaAdjHomEquiv G ⁻¹' c) u v) := by
    ext u v
    simp only [deleteArcs_adj]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨⟨⟨h⟩, by simpa [sigmaAdjHomEquiv_mk] using hc⟩⟩
    · rintro ⟨⟨⟨h⟩, hc⟩⟩
      exact ⟨h, by simpa [sigmaAdjHomEquiv_mk] using hc⟩
  have hreach : Relation.ReflTransGen (deleteArcs G c).Adj s t ↔
      TauCeti.ReachableWithout (Q := G.AdjHom) (Digraph.sigmaAdjHomEquiv G ⁻¹' c) s t := by
    rw [hadj, TauCeti.reachableWithout_iff_nonempty_arrowWalk]
    exact (@Quiver.reachable_iff_reflTransGen V ⟨TauCeti.WithoutHom _⟩ s t).symm
  rw [isSTCut_iff]
  exact not_congr hreach

private lemma reflTransGen_of_isChain {V : Type*} {R : V → V → Prop} :
    ∀ {P : List V} {s t : V}, P.IsChain R → P.head? = some s → P.getLast? = some t →
      Relation.ReflTransGen R s t
  | [], _, _, _, hs, _ => by simp at hs
  | [x], s, t, _, hs, ht => by
    simp only [List.head?_singleton, Option.some_inj] at hs
    simp only [List.getLast?_singleton, Option.some_inj] at ht
    subst hs ht
    exact .refl
  | x :: y :: rest, s, t, hchain, hs, ht => by
    simp only [List.head?_cons, Option.some_inj] at hs
    subst hs
    rw [List.isChain_cons_cons] at hchain
    exact .head hchain.1
      (reflTransGen_of_isChain hchain.2 rfl (by simpa [List.getLast?_cons_cons] using ht))

/-- A link set `c` is an `(s, t)`-cut if and only if the link-deleted digraph `deleteArcs G c`
contains no simple directed path from `s` to `t`. -/
theorem isSTCut_iff_forall_not_isDirectedPathFromTo {V : Type*} (G : Digraph V) (s t : V)
    (c : Set (Arc G)) :
    IsSTCut G s t c ↔ ∀ P : List V, ¬ (deleteArcs G c).IsDirectedPathFromTo P s t := by
  have hreach : Relation.ReflTransGen (deleteArcs G c).Adj s t ↔
      ∃ P : List V, (deleteArcs G c).IsDirectedPathFromTo P s t := by
    constructor
    · intro h
      obtain ⟨w⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := deleteArcs G c)).2 h
      obtain ⟨p, hp, _⟩ := w.exists_isPath_arrows_subset
      exact ⟨p.vertices,
        ⟨@Quiver.Path.vertices_ne_nil V ⟨(deleteArcs G c).AdjHom⟩ s t p,
          (TauCeti.ArrowWalk.isPath_def p).1 hp, Digraph.isChain_vertices p⟩,
        @Quiver.Path.vertices_head? V ⟨(deleteArcs G c).AdjHom⟩ s t p, p.vertices_getLast?⟩
    · rintro ⟨P, hP⟩
      exact reflTransGen_of_isChain hP.isDirectedPath.isChain hP.head?_eq hP.getLast?_eq
  simpa [isSTCut_iff] using not_congr hreach

/-- **Path–cut hitting duality**: a link set `c` is an `(s, t)`-cut in `G` if and only if every
simple directed path from `s` to `t` traverses at least one link in `c`. -/
theorem isSTCut_iff_forall_path_intersects {V : Type*} (G : Digraph V) (s t : V)
    (c : Set (Arc G)) :
    IsSTCut G s t c ↔ ∀ P : TauCeti.SimplePath G.AdjHom s t, ∃ e ∈ pathArcs P, e ∈ c := by
  rw [isSTCut_iff_not_reachableWithout, TauCeti.reachableWithout_iff_exists_isPath]
  push Not
  constructor
  · intro h ⟨p, hp⟩
    obtain ⟨⟨u, v, ⟨hadj⟩⟩, ha, hac⟩ := h p hp
    rw [Set.mem_preimage, sigmaAdjHomEquiv_mk] at hac
    exact ⟨⟨(u, v), hadj⟩, (mem_pathArcs_iff ⟨p, hp⟩ _).2 ha, hac⟩
  · intro h p hp
    obtain ⟨e, he, hec⟩ := h ⟨p, hp⟩
    refine ⟨⟨e.1.1, e.1.2, ⟨e.2⟩⟩, (mem_pathArcs_iff ⟨p, hp⟩ e).1 he, ?_⟩
    simpa [Set.mem_preimage, sigmaAdjHomEquiv_mk] using hec

/-- On a finite road network, a link set `c` is an `(s, t)`-cut if and only if every path in
`simplePaths G s t` contains at least one link in `c`. -/
theorem isSTCut_iff_forall_mem_simplePaths_intersects {V : Type*} [Fintype V] (G : Digraph V)
    (s t : V) (c : Set (Arc G)) :
    IsSTCut G s t c ↔ ∀ P ∈ simplePaths G s t, ∃ e ∈ pathArcs P, e ∈ c := by
  rw [isSTCut_iff_forall_path_intersects]
  simp

/-- For distinct vertices `s ≠ t`, the set of all outgoing links from `s` forms an `(s, t)`-cut.
-/
theorem outArcs_isSTCut {V : Type*} [Fintype V] (G : Digraph V) {s t : V} (hst : s ≠ t) :
    IsSTCut G s t (outArcs G s : Set (Arc G)) := by
  intro h
  rcases h.cases_head with rfl | ⟨u, ⟨hadj, hnot⟩, _⟩
  · exact hst rfl
  · exact hnot ((mem_outArcs_iff G s ⟨(s, u), hadj⟩).2 rfl)

/-- For distinct vertices `s ≠ t`, the set of all incoming links to `t` forms an `(s, t)`-cut. -/
theorem inArcs_isSTCut {V : Type*} [Fintype V] (G : Digraph V) {s t : V} (hst : s ≠ t) :
    IsSTCut G s t (inArcs G t : Set (Arc G)) := by
  intro h
  rcases h.cases_tail with rfl | ⟨u, _, ⟨hadj, hnot⟩⟩
  · exact hst rfl
  · exact hnot ((mem_inArcs_iff G t ⟨(u, t), hadj⟩).2 rfl)

end CutsAndPaths

/-! ### Section 3: Cut Families and Degree Upper Bounds -/

section CutFamiliesAndBounds

/-- The finite collection of all `(s, t)`-cuts in a finite directed road network `G`. -/
noncomputable def stCuts {V : Type*} [Fintype V] (G : Digraph V) (s t : V) :
    Finset (Finset (Arc G)) := by
  classical exact Finset.univ.filter fun c ↦ IsSTCut G s t (c : Set (Arc G))

/-- Definitional unfolding of `stCuts`. -/
lemma stCuts_def {V : Type*} [Fintype V] (G : Digraph V) (s t : V) :
    stCuts G s t = by classical exact Finset.univ.filter fun c ↦ IsSTCut G s t (c : Set (Arc G)) :=
  rfl

/-- Membership characterization for `stCuts`. -/
@[simp, grind =] theorem mem_stCuts_iff {V : Type*} [Fintype V] (G : Digraph V) (s t : V)
    (c : Finset (Arc G)) : c ∈ stCuts G s t ↔ IsSTCut G s t (c : Set (Arc G)) := by
  classical simp [stCuts]

/-- No cut separates a vertex `s` from itself, so `stCuts G s s` is empty. -/
@[simp] theorem stCuts_self {V : Type*} [Fintype V] (G : Digraph V) (s : V) :
    stCuts G s s = ∅ := by
  ext c
  simp only [mem_stCuts_iff, Finset.notMem_empty, iff_false]
  exact not_isSTCut_self G s (c : Set (Arc G))

/-- For distinct vertices `s ≠ t`, the collection of `(s, t)`-cuts is nonempty. -/
theorem stCuts_nonempty {V : Type*} [Fintype V] (G : Digraph V) {s t : V} (hst : s ≠ t) :
    (stCuts G s t).Nonempty :=
  ⟨outArcs G s, (mem_stCuts_iff G s t _).2 (outArcs_isSTCut G hst)⟩

/-- The minimum number of links in an `(s, t)`-cut of `G`, taking values in `ℕ∞`. -/
noncomputable def minSTCutCard {V : Type*} [Fintype V] (G : Digraph V) (s t : V) : ℕ∞ :=
  (stCuts G s t).inf fun c ↦ (c.card : ℕ∞)

/-- Definitional unfolding of `minSTCutCard`. -/
lemma minSTCutCard_def {V : Type*} [Fintype V] (G : Digraph V) (s t : V) :
    minSTCutCard G s t = (stCuts G s t).inf fun c ↦ (c.card : ℕ∞) := rfl

/-- Lower-bound characterization for `minSTCutCard`. -/
theorem le_minSTCutCard_iff {V : Type*} [Fintype V] (G : Digraph V) (s t : V) (k : ℕ∞) :
    k ≤ minSTCutCard G s t ↔ ∀ c ∈ stCuts G s t, k ≤ (c.card : ℕ∞) :=
  Finset.le_inf_iff

/-- Every `(s, t)`-cut has cardinality at least `minSTCutCard G s t`. -/
theorem minSTCutCard_le {V : Type*} [Fintype V] (G : Digraph V) {s t : V} {c : Finset (Arc G)}
    (hc : IsSTCut G s t (c : Set (Arc G))) : minSTCutCard G s t ≤ c.card :=
  Finset.inf_le ((mem_stCuts_iff G s t c).2 hc)

/-- The minimum number of links in an `(s, t)`-cut of `G` as a natural number, for `s ≠ t`. -/
noncomputable def minSTCutNatCard {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) : ℕ :=
  ((stCuts G s t).image Finset.card).min' (Finset.image_nonempty.mpr (stCuts_nonempty G hst))

/-- Definitional unfolding of `minSTCutNatCard`. -/
lemma minSTCutNatCard_def {V : Type*} [Fintype V] (G : Digraph V) {s t : V} (hst : s ≠ t) :
    minSTCutNatCard G hst =
      ((stCuts G s t).image Finset.card).min'
        (Finset.image_nonempty.mpr (stCuts_nonempty G hst)) :=
  rfl

/-- Lower-bound characterization for `minSTCutNatCard`. -/
theorem le_minSTCutNatCard_iff {V : Type*} [Fintype V] (G : Digraph V) {s t : V} (hst : s ≠ t)
    (k : ℕ) : k ≤ minSTCutNatCard G hst ↔ ∀ c ∈ stCuts G s t, k ≤ c.card := by
  simp [minSTCutNatCard, Finset.le_min'_iff]

/-- Every `(s, t)`-cut has cardinality at least `minSTCutNatCard G hst`. -/
theorem minSTCutNatCard_le {V : Type*} [Fintype V] (G : Digraph V) {s t : V} (hst : s ≠ t)
    {c : Finset (Arc G)} (hc : IsSTCut G s t (c : Set (Arc G))) :
    minSTCutNatCard G hst ≤ c.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card ((mem_stCuts_iff G s t c).2 hc))

/-- The natural-number minimum cut cardinality casts to `minSTCutCard G s t`. -/
@[simp, norm_cast] theorem coe_minSTCutNatCard {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) : (minSTCutNatCard G hst : ℕ∞) = minSTCutCard G s t := by
  apply le_antisymm
  · rw [le_minSTCutCard_iff]
    intro c hc
    exact Nat.cast_le.mpr ((le_minSTCutNatCard_iff G hst _).1 le_rfl c hc)
  · obtain ⟨c, hc, hcard⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((stCuts G s t).image Finset.card)
        (Finset.image_nonempty.mpr (stCuts_nonempty G hst)))
    rw [minSTCutNatCard, ← hcard]
    exact minSTCutCard_le G ((mem_stCuts_iff G s t c).1 hc)

/-- For distinct vertices `s ≠ t`, the minimum `(s, t)`-cut size is at most the outdegree of `s`.
-/
theorem minSTCutCard_le_outDegree {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) : minSTCutCard G s t ≤ G.outDegree s := by
  rw [← card_outArcs_eq_outDegree]
  exact minSTCutCard_le G (outArcs_isSTCut G hst)

/-- For distinct vertices `s ≠ t`, the minimum `(s, t)`-cut size is at most the indegree of `t`.
-/
theorem minSTCutCard_le_inDegree {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) : minSTCutCard G s t ≤ G.inDegree t := by
  rw [← card_inArcs_eq_inDegree]
  exact minSTCutCard_le G (inArcs_isSTCut G hst)

/-- For distinct vertices `s ≠ t`, the natural-number minimum `(s, t)`-cut size is at most the
outdegree of `s`. -/
theorem minSTCutNatCard_le_outDegree {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) : minSTCutNatCard G hst ≤ G.outDegree s := by
  rw [← card_outArcs_eq_outDegree]
  exact minSTCutNatCard_le G hst (outArcs_isSTCut G hst)

/-- For distinct vertices `s ≠ t`, the natural-number minimum `(s, t)`-cut size is at most the
indegree of `t`. -/
theorem minSTCutNatCard_le_inDegree {V : Type*} [Fintype V] (G : Digraph V) {s t : V}
    (hst : s ≠ t) : minSTCutNatCard G hst ≤ G.inDegree t := by
  rw [← card_inArcs_eq_inDegree]
  exact minSTCutNatCard_le G hst (inArcs_isSTCut G hst)

/-- The union of `(s, t)`-cut collections over all destinations `t ∈ Q.erase s`. -/
noncomputable def originCutUnion {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (s : V) : Finset (Finset (Arc G)) := by
  classical exact (Q.erase s).biUnion (stCuts G s)

/-- Definitional unfolding of `originCutUnion`. -/
lemma originCutUnion_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) (s : V) :
    originCutUnion G Q s = by classical exact (Q.erase s).biUnion (stCuts G s) := rfl

/-- Membership characterization for `originCutUnion`. -/
@[simp, grind =] theorem mem_originCutUnion_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (c : Finset (Arc G)) :
    c ∈ originCutUnion G Q s ↔ ∃ t ∈ Q.erase s, IsSTCut G s t (c : Set (Arc G)) := by
  classical
  simp only [originCutUnion, Finset.mem_biUnion, Finset.mem_erase, mem_stCuts_iff]

/-- The collection of cuts in `originCutUnion G Q s` that simultaneously separate `s` from every
destination `t ∈ Q.erase s`. -/
noncomputable def originAllDestCuts {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (s : V) : Finset (Finset (Arc G)) := by
  classical
  exact (originCutUnion G Q s).filter fun c ↦ ∀ t ∈ Q.erase s, IsSTCut G s t (c : Set (Arc G))

/-- Definitional unfolding of `originAllDestCuts`. -/
lemma originAllDestCuts_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) (s : V) :
    originAllDestCuts G Q s = by
      classical
      exact (originCutUnion G Q s).filter fun c ↦ ∀ t ∈ Q.erase s, IsSTCut G s t (c : Set (Arc G))
    := rfl

/-- Membership characterization for `originAllDestCuts`. -/
@[simp, grind =] theorem mem_originAllDestCuts_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (c : Finset (Arc G)) :
    c ∈ originAllDestCuts G Q s ↔
      c ∈ originCutUnion G Q s ∧ ∀ t ∈ Q.erase s, IsSTCut G s t (c : Set (Arc G)) := by
  classical
  simp only [originAllDestCuts, Finset.mem_filter, Finset.mem_erase]

/-- When `Q.erase s` is nonempty, `originAllDestCuts G Q s` consists precisely of all link sets
that are `(s, t)`-cuts for every `t ∈ Q.erase s`. -/
theorem mem_originAllDestCuts_iff_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) (c : Finset (Arc G)) :
    c ∈ originAllDestCuts G Q s ↔ ∀ t ∈ Q.erase s, IsSTCut G s t (c : Set (Arc G)) := by
  rw [mem_originAllDestCuts_iff, mem_originCutUnion_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨t₀, ht₀⟩ := hne
  exact ⟨t₀, ht₀, h t₀ ht₀⟩

/-- When `Q.erase s` is nonempty, `outArcs G s` separates `s` from all destinations in `Q.erase s`.
-/
theorem outArcs_mem_originAllDestCuts {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) :
    outArcs G s ∈ originAllDestCuts G Q s := by
  rw [mem_originAllDestCuts_iff_of_nonempty G Q s hne]
  intro t ht
  exact outArcs_isSTCut G (Finset.ne_of_mem_erase ht).symm

/-- When `Q.erase s` is nonempty, `originAllDestCuts G Q s` is nonempty. -/
theorem originAllDestCuts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) :
    (originAllDestCuts G Q s).Nonempty :=
  ⟨outArcs G s, outArcs_mem_originAllDestCuts G Q s hne⟩

/-- The minimum number of links in a cut separating origin `s` from all destinations in
`Q.erase s`, taking values in `ℕ∞`. -/
noncomputable def minOriginAllDestCutCard {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) (s : V) : ℕ∞ :=
  (originAllDestCuts G Q s).inf fun c ↦ (c.card : ℕ∞)

/-- Definitional unfolding of `minOriginAllDestCutCard`. -/
lemma minOriginAllDestCutCard_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (s : V) :
    minOriginAllDestCutCard G Q s = (originAllDestCuts G Q s).inf fun c ↦ (c.card : ℕ∞) := rfl

/-- Lower-bound characterization for `minOriginAllDestCutCard`. -/
theorem le_minOriginAllDestCutCard_iff {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (s : V) (k : ℕ∞) :
    k ≤ minOriginAllDestCutCard G Q s ↔
      ∀ c ∈ originAllDestCuts G Q s, k ≤ (c.card : ℕ∞) :=
  Finset.le_inf_iff

/-- Every cut in `originAllDestCuts G Q s` has cardinality at least
`minOriginAllDestCutCard G Q s`. -/
theorem minOriginAllDestCutCard_le {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (s : V) {c : Finset (Arc G)} (hc : c ∈ originAllDestCuts G Q s) :
    minOriginAllDestCutCard G Q s ≤ c.card :=
  Finset.inf_le hc

/-- When `Q.erase s` is nonempty, the minimum cut size separating `s` from all destinations in
`Q.erase s` is at most the outdegree of `s`. -/
theorem minOriginAllDestCutCard_le_outDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) :
    minOriginAllDestCutCard G Q s ≤ G.outDegree s := by
  rw [← card_outArcs_eq_outDegree]
  exact minOriginAllDestCutCard_le G Q s (outArcs_mem_originAllDestCuts G Q s hne)

/-- The natural-number minimum cut size separating origin `s` from all destinations in
`Q.erase s`, when `Q.erase s` is nonempty. -/
noncomputable def minOriginAllDestCutNatCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) : ℕ :=
  ((originAllDestCuts G Q s).image Finset.card).min'
    (Finset.image_nonempty.mpr (originAllDestCuts_nonempty G Q s hne))

/-- Definitional unfolding of `minOriginAllDestCutNatCard`. -/
lemma minOriginAllDestCutNatCard_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) :
    minOriginAllDestCutNatCard G Q s hne =
      ((originAllDestCuts G Q s).image Finset.card).min'
        (Finset.image_nonempty.mpr (originAllDestCuts_nonempty G Q s hne)) :=
  rfl

/-- Every cut in `originAllDestCuts G Q s` has cardinality at least
`minOriginAllDestCutNatCard G Q s hne`. -/
theorem minOriginAllDestCutNatCard_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty)
    {c : Finset (Arc G)} (hc : c ∈ originAllDestCuts G Q s) :
    minOriginAllDestCutNatCard G Q s hne ≤ c.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hc)

/-- The natural-number single-origin minimum cut cardinality casts to
`minOriginAllDestCutCard G Q s`. -/
@[simp, norm_cast] theorem coe_minOriginAllDestCutNatCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) :
    (minOriginAllDestCutNatCard G Q s hne : ℕ∞) = minOriginAllDestCutCard G Q s := by
  apply le_antisymm
  · rw [le_minOriginAllDestCutCard_iff]
    intro c hc
    exact Nat.cast_le.mpr (minOriginAllDestCutNatCard_le G Q s hne hc)
  · obtain ⟨c, hc, hcard⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((originAllDestCuts G Q s).image Finset.card)
        (Finset.image_nonempty.mpr (originAllDestCuts_nonempty G Q s hne)))
    rw [minOriginAllDestCutNatCard, ← hcard]
    exact minOriginAllDestCutCard_le G Q s hc

/-- When `Q.erase s` is nonempty, the natural-number minimum cut size separating `s` from all
destinations in `Q.erase s` is at most the outdegree of `s`. -/
theorem minOriginAllDestCutNatCard_le_outDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (s : V) (hne : (Q.erase s).Nonempty) :
    minOriginAllDestCutNatCard G Q s hne ≤ G.outDegree s := by
  rw [← card_outArcs_eq_outDegree]
  exact minOriginAllDestCutNatCard_le G Q s hne (outArcs_mem_originAllDestCuts G Q s hne)

/-- The union of `(s, t)`-cut collections over all origins `s ∈ Q.erase t`. -/
noncomputable def destCutUnion {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : V) : Finset (Finset (Arc G)) := by
  classical exact (Q.erase t).biUnion fun s ↦ stCuts G s t

/-- Definitional unfolding of `destCutUnion`. -/
lemma destCutUnion_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) (t : V) :
    destCutUnion G Q t = by classical exact (Q.erase t).biUnion fun s ↦ stCuts G s t := rfl

/-- Membership characterization for `destCutUnion`. -/
@[simp, grind =] theorem mem_destCutUnion_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (c : Finset (Arc G)) :
    c ∈ destCutUnion G Q t ↔ ∃ s ∈ Q.erase t, IsSTCut G s t (c : Set (Arc G)) := by
  classical
  simp only [destCutUnion, Finset.mem_biUnion, Finset.mem_erase, mem_stCuts_iff]

/-- The collection of cuts in `destCutUnion G Q t` that simultaneously separate every origin
`s ∈ Q.erase t` from destination `t`. -/
noncomputable def destAllOriginCuts {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : V) : Finset (Finset (Arc G)) := by
  classical
  exact (destCutUnion G Q t).filter fun c ↦ ∀ s ∈ Q.erase t, IsSTCut G s t (c : Set (Arc G))

/-- Definitional unfolding of `destAllOriginCuts`. -/
lemma destAllOriginCuts_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V) (t : V) :
    destAllOriginCuts G Q t = by
      classical
      exact (destCutUnion G Q t).filter fun c ↦ ∀ s ∈ Q.erase t, IsSTCut G s t (c : Set (Arc G))
    := rfl

/-- Membership characterization for `destAllOriginCuts`. -/
@[simp, grind =] theorem mem_destAllOriginCuts_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (c : Finset (Arc G)) :
    c ∈ destAllOriginCuts G Q t ↔
      c ∈ destCutUnion G Q t ∧ ∀ s ∈ Q.erase t, IsSTCut G s t (c : Set (Arc G)) := by
  classical
  simp only [destAllOriginCuts, Finset.mem_filter, Finset.mem_erase]

/-- When `Q.erase t` is nonempty, `destAllOriginCuts G Q t` consists precisely of all link sets
that are `(s, t)`-cuts for every `s ∈ Q.erase t`. -/
theorem mem_destAllOriginCuts_iff_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) (c : Finset (Arc G)) :
    c ∈ destAllOriginCuts G Q t ↔ ∀ s ∈ Q.erase t, IsSTCut G s t (c : Set (Arc G)) := by
  rw [mem_destAllOriginCuts_iff, mem_destCutUnion_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨s₀, hs₀⟩ := hne
  exact ⟨s₀, hs₀, h s₀ hs₀⟩

/-- When `Q.erase t` is nonempty, `inArcs G t` separates all origins in `Q.erase t` from `t`. -/
theorem inArcs_mem_destAllOriginCuts {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) :
    inArcs G t ∈ destAllOriginCuts G Q t := by
  rw [mem_destAllOriginCuts_iff_of_nonempty G Q t hne]
  intro s hs
  exact inArcs_isSTCut G (Finset.ne_of_mem_erase hs)

/-- When `Q.erase t` is nonempty, `destAllOriginCuts G Q t` is nonempty. -/
theorem destAllOriginCuts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) :
    (destAllOriginCuts G Q t).Nonempty :=
  ⟨inArcs G t, inArcs_mem_destAllOriginCuts G Q t hne⟩

/-- The minimum number of links in a cut separating all origins in `Q.erase t` from destination
`t`, taking values in `ℕ∞`. -/
noncomputable def minDestAllOriginCutCard {V : Type*} [Fintype V] (G : Digraph V)
    (Q : Finset V) (t : V) : ℕ∞ :=
  (destAllOriginCuts G Q t).inf fun c ↦ (c.card : ℕ∞)

/-- Definitional unfolding of `minDestAllOriginCutCard`. -/
lemma minDestAllOriginCutCard_def {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : V) :
    minDestAllOriginCutCard G Q t = (destAllOriginCuts G Q t).inf fun c ↦ (c.card : ℕ∞) := rfl

/-- Lower-bound characterization for `minDestAllOriginCutCard`. -/
theorem le_minDestAllOriginCutCard_iff {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : V) (k : ℕ∞) :
    k ≤ minDestAllOriginCutCard G Q t ↔
      ∀ c ∈ destAllOriginCuts G Q t, k ≤ (c.card : ℕ∞) :=
  Finset.le_inf_iff

/-- Every cut in `destAllOriginCuts G Q t` has cardinality at least
`minDestAllOriginCutCard G Q t`. -/
theorem minDestAllOriginCutCard_le {V : Type*} [Fintype V] (G : Digraph V) (Q : Finset V)
    (t : V) {c : Finset (Arc G)} (hc : c ∈ destAllOriginCuts G Q t) :
    minDestAllOriginCutCard G Q t ≤ c.card :=
  Finset.inf_le hc

/-- When `Q.erase t` is nonempty, the minimum cut size separating all origins in `Q.erase t` from
`t` is at most the indegree of `t`. -/
theorem minDestAllOriginCutCard_le_inDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) :
    minDestAllOriginCutCard G Q t ≤ G.inDegree t := by
  rw [← card_inArcs_eq_inDegree]
  exact minDestAllOriginCutCard_le G Q t (inArcs_mem_destAllOriginCuts G Q t hne)

/-- The natural-number minimum cut size separating all origins in `Q.erase t` from destination
`t`, when `Q.erase t` is nonempty. -/
noncomputable def minDestAllOriginCutNatCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) : ℕ :=
  ((destAllOriginCuts G Q t).image Finset.card).min'
    (Finset.image_nonempty.mpr (destAllOriginCuts_nonempty G Q t hne))

/-- Definitional unfolding of `minDestAllOriginCutNatCard`. -/
lemma minDestAllOriginCutNatCard_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) :
    minDestAllOriginCutNatCard G Q t hne =
      ((destAllOriginCuts G Q t).image Finset.card).min'
        (Finset.image_nonempty.mpr (destAllOriginCuts_nonempty G Q t hne)) :=
  rfl

/-- Every cut in `destAllOriginCuts G Q t` has cardinality at least
`minDestAllOriginCutNatCard G Q t hne`. -/
theorem minDestAllOriginCutNatCard_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty)
    {c : Finset (Arc G)} (hc : c ∈ destAllOriginCuts G Q t) :
    minDestAllOriginCutNatCard G Q t hne ≤ c.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card hc)

/-- The natural-number single-destination minimum cut cardinality casts to
`minDestAllOriginCutCard G Q t`. -/
@[simp, norm_cast] theorem coe_minDestAllOriginCutNatCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) :
    (minDestAllOriginCutNatCard G Q t hne : ℕ∞) = minDestAllOriginCutCard G Q t := by
  apply le_antisymm
  · rw [le_minDestAllOriginCutCard_iff]
    intro c hc
    exact Nat.cast_le.mpr (minDestAllOriginCutNatCard_le G Q t hne hc)
  · obtain ⟨c, hc, hcard⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((destAllOriginCuts G Q t).image Finset.card)
        (Finset.image_nonempty.mpr (destAllOriginCuts_nonempty G Q t hne)))
    rw [minDestAllOriginCutNatCard, ← hcard]
    exact minDestAllOriginCutCard_le G Q t hc

/-- When `Q.erase t` is nonempty, the natural-number minimum cut size separating all origins in
`Q.erase t` from `t` is at most the indegree of `t`. -/
theorem minDestAllOriginCutNatCard_le_inDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (Q : Finset V) (t : V) (hne : (Q.erase t).Nonempty) :
    minDestAllOriginCutNatCard G Q t hne ≤ G.inDegree t := by
  rw [← card_inArcs_eq_inDegree]
  exact minDestAllOriginCutNatCard_le G Q t hne (inArcs_mem_destAllOriginCuts G Q t hne)

end CutFamiliesAndBounds

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def diamondDigraph : Digraph (Fin 3) where
  Adj u v := u.val < v.val

private instance : DecidableRel diamondDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val))

private theorem not_isSTCut_empty_diamondDigraph :
    ¬ IsSTCut diamondDigraph 0 2 ∅ := by
  intro h
  exact h (Relation.ReflTransGen.single
    ⟨show diamondDigraph.Adj 0 2 by decide, Set.notMem_empty _⟩)

private theorem outArcs_isSTCut_and_card_diamondDigraph :
    IsSTCut diamondDigraph 0 2 (outArcs diamondDigraph 0 : Set (Arc diamondDigraph)) ∧
      (outArcs diamondDigraph 0).card = 2 := by
  refine ⟨outArcs_isSTCut diamondDigraph (by decide), ?_⟩
  rw [card_outArcs_eq_outDegree, diamondDigraph.outDegree_eq_card_filter 0]
  decide

private theorem exists_origin_and_dest_cuts_diamondDigraph :
    let Q : Finset (Fin 3) := Finset.univ
    have h0 : (Q.erase 0).Nonempty := ⟨1, by decide⟩
    have h2 : (Q.erase 2).Nonempty := ⟨0, by decide⟩
    (originAllDestCuts diamondDigraph Q 0).Nonempty ∧
      minOriginAllDestCutNatCard diamondDigraph Q 0 h0 ≤ diamondDigraph.outDegree 0 ∧
      (destAllOriginCuts diamondDigraph Q 2).Nonempty ∧
      minDestAllOriginCutNatCard diamondDigraph Q 2 h2 ≤ diamondDigraph.inDegree 2 := by
  intro Q h0 h2
  exact ⟨originAllDestCuts_nonempty diamondDigraph Q 0 h0,
    minOriginAllDestCutNatCard_le_outDegree diamondDigraph Q 0 h0,
    destAllOriginCuts_nonempty diamondDigraph Q 2 h2,
    minDestAllOriginCutNatCard_le_inDegree diamondDigraph Q 2 h2⟩

end Witnesses

end Papers.arxiv_2407_20472
