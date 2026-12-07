module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Meier–Meinert–VanWyk Acyclic Domination and the $C_4$ Edge-Domination Discrepancy

This module formalizes Meier–Meinert–VanWyk $(-1)$-, $0$-, and $1$-acyclic-domination on
`PreAbstractSimplicialComplex`, proves their exact graph-theoretic characterizations on Whitney
clique (flag) complexes `SimpleGraph.cliqueComplex`, relates $1$-acyclic-domination to the
weaker edge-domination condition, and constructs the explicit $C_4$ $(1, 1, 1, 0)$ counterexample
to the simplified gloss of $1$-acyclic-domination. All declarations live in
`namespace Papers.arxiv_2409_06315`.

## Main declarations

- Simplicial acyclicity and domination:
  `IsNegOneAcyclic`, `IsZeroAcyclic`, `isNegOneAcyclic_of_isZeroAcyclic`,
  `IsNegOneAcyclicDominating`, `IsZeroAcyclicDominating`, `IsOneAcyclicDominating`,
  `isZeroAcyclicDominating_of_isOneAcyclicDominating`, and their `_def`/`_iff` APIs and basic
  closure properties.
- Flag-complex characterizations and graph domination:
  `supportedCliqueComplex_vertices`, `cliqueComplex_vertices`, `supportedCliqueComplex_inf`,
  `link_singleton_supportedCliqueComplex`, `link_singleton_cliqueComplex`,
  `isNegOneAcyclic_supportedCliqueComplex_iff`, `isZeroAcyclic_supportedCliqueComplex_iff`,
  `IsZeroDominating`, `IsOneDominating`, `IsEdgeDominating`,
  `isNegOneAcyclicDominating_cliqueComplex_iff`, `isZeroAcyclicDominating_cliqueComplex_iff`,
  `isOneAcyclicDominating_cliqueComplex_iff`, `isZeroDominating_of_isOneDominating`,
  `isEdgeDominating_of_isOneDominating`, `exists_commuting_living_of_isEdgeDominating`,
  `exists_commuting_living_of_isOneDominating`, `isZeroDominating_univ`, `isOneDominating_univ`,
  and `isRelSimplyConnected_of_isTree`.
- Counterexample on `cycleGraph 4` with living set `{0, 1, 2}`:
  `isZeroDominating_cycleGraph_four`, `isEdgeDominating_cycleGraph_four`,
  `isTree_induce_cycleGraph_four`, `isRelSimplyConnected_induce_cycleGraph_four`,
  `not_isOneDominating_cycleGraph_four`, `c4ErratumChar`, `c4ErratumChar_surjective`,
  `c4ErratumAut`, `bestvinaBrady_comp_c4ErratumAut`, and `c4ErratumKerEquiv`.
- Non-vacuity and separation witnesses on `[Nontrivial]` vertex types and `Fin 4`:
  `exists_isZeroDominating`, `exists_not_isZeroDominating`, `exists_isOneDominating`,
  `exists_not_isOneDominating`, `exists_isEdgeDominating`, `exists_not_isEdgeDominating`,
  and concrete nonempty proper-subset witnesses on `Fin 4`.

## Source correspondence

All anchors refer to `main.tex`:

- Definition 3.1 (lines 476–480):
  `IsNegOneAcyclic`, `IsZeroAcyclic`, `IsNegOneAcyclicDominating`,
  `IsZeroAcyclicDominating`, `IsOneAcyclicDominating`,
  `isNegOneAcyclicDominating_cliqueComplex_iff`, `isZeroAcyclicDominating_cliqueComplex_iff`,
  `isOneAcyclicDominating_cliqueComplex_iff`.
- Lines 168 & 495 (graph-theoretic gloss of $0$- and $1$-acyclic-domination):
  `IsZeroDominating`, `IsOneDominating`, `IsEdgeDominating`,
  `isEdgeDominating_of_isOneDominating`, `exists_commuting_living_of_isOneDominating`.
-/

public section

namespace Papers.arxiv_2409_06315

open PreAbstractSimplicialComplex SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### 1. Simplicial Acyclicity and $n$-Acyclic-Domination -/

section AcyclicityAndDomination

variable {ι : Type*}

/-- A simplicial precomplex `K` is `(-1)`-acyclic when its face set is nonempty. -/
def IsNegOneAcyclic (K : PreAbstractSimplicialComplex ι) : Prop :=
  K.faces.Nonempty

/-- Definitional equation for `IsNegOneAcyclic`. -/
lemma isNegOneAcyclic_def (K : PreAbstractSimplicialComplex ι) :
    IsNegOneAcyclic K = K.faces.Nonempty := by rfl

@[simp, grind =] lemma isNegOneAcyclic_iff {K : PreAbstractSimplicialComplex ι} :
    IsNegOneAcyclic K ↔ K.faces.Nonempty := by rfl

/-- A simplicial precomplex is `(-1)`-acyclic if and only if it has an active vertex. -/
theorem isNegOneAcyclic_iff_vertices_nonempty {K : PreAbstractSimplicialComplex ι} :
    IsNegOneAcyclic K ↔ K.vertices.Nonempty := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨{v}, hv⟩⟩
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact ⟨v, mem_vertices_of_mem hσ hv⟩

/-- A simplicial precomplex is `(-1)`-acyclic if and only if it is distinct from `⊥`. -/
theorem isNegOneAcyclic_iff_ne_bot {K : PreAbstractSimplicialComplex ι} :
    IsNegOneAcyclic K ↔ K ≠ ⊥ := by
  rw [isNegOneAcyclic_iff_vertices_nonempty, vertices_nonempty_iff]

/-- The empty simplicial precomplex `⊥` is not `(-1)`-acyclic. -/
theorem not_isNegOneAcyclic_bot : ¬ IsNegOneAcyclic (⊥ : PreAbstractSimplicialComplex ι) := by
  rw [isNegOneAcyclic_iff_ne_bot]
  exact not_not.mpr rfl

/-- A simplicial precomplex `K` is `0`-acyclic when the `1`-skeleton induced on its active
vertices `K.vertices` is connected. -/
def IsZeroAcyclic (K : PreAbstractSimplicialComplex ι) : Prop :=
  (K.oneSkeleton.induce K.vertices).Connected

/-- Definitional equation for `IsZeroAcyclic`. -/
lemma isZeroAcyclic_def (K : PreAbstractSimplicialComplex ι) :
    IsZeroAcyclic K = (K.oneSkeleton.induce K.vertices).Connected := by rfl

@[simp, grind =] lemma isZeroAcyclic_iff {K : PreAbstractSimplicialComplex ι} :
    IsZeroAcyclic K ↔ (K.oneSkeleton.induce K.vertices).Connected := by rfl

/-- Every `0`-acyclic simplicial precomplex is `(-1)`-acyclic. -/
theorem isNegOneAcyclic_of_isZeroAcyclic {K : PreAbstractSimplicialComplex ι}
    (hK : IsZeroAcyclic K) : IsNegOneAcyclic K := by
  rw [isNegOneAcyclic_iff_vertices_nonempty]
  obtain ⟨⟨v, hv⟩⟩ := hK.nonempty
  exact ⟨v, hv⟩

/-- The empty simplicial precomplex `⊥` is not `0`-acyclic. -/
theorem not_isZeroAcyclic_bot : ¬ IsZeroAcyclic (⊥ : PreAbstractSimplicialComplex ι) :=
  fun h ↦ not_isNegOneAcyclic_bot (isNegOneAcyclic_of_isZeroAcyclic h)

/-- A subcomplex `L` of `K` is `(-1)`-acyclic-dominating in `K` if `L ≤ K` and `L` is
`(-1)`-acyclic (nonempty). -/
def IsNegOneAcyclicDominating (L K : PreAbstractSimplicialComplex ι) : Prop :=
  L ≤ K ∧ IsNegOneAcyclic L

/-- Definitional equation for `IsNegOneAcyclicDominating`. -/
lemma isNegOneAcyclicDominating_def (L K : PreAbstractSimplicialComplex ι) :
    IsNegOneAcyclicDominating L K = (L ≤ K ∧ IsNegOneAcyclic L) := by rfl

@[simp, grind =] lemma isNegOneAcyclicDominating_iff {L K : PreAbstractSimplicialComplex ι} :
    IsNegOneAcyclicDominating L K ↔ L ≤ K ∧ IsNegOneAcyclic L := by rfl

/-- A subcomplex `L` of `K` is `0`-acyclic-dominating in `K` if `L ≤ K` and for every active
vertex `v ∈ K.vertices \ L.vertices`, the restricted link `(K.link {v}) ⊓ L` is `(-1)`-acyclic. -/
def IsZeroAcyclicDominating [DecidableEq ι] (L K : PreAbstractSimplicialComplex ι) : Prop :=
  L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices, IsNegOneAcyclic ((K.link {v}) ⊓ L)

/-- Definitional equation for `IsZeroAcyclicDominating`. -/
lemma isZeroAcyclicDominating_def [DecidableEq ι] (L K : PreAbstractSimplicialComplex ι) :
    IsZeroAcyclicDominating L K =
      (L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices, IsNegOneAcyclic ((K.link {v}) ⊓ L)) := by rfl

@[simp, grind =] lemma isZeroAcyclicDominating_iff [DecidableEq ι]
    {L K : PreAbstractSimplicialComplex ι} :
    IsZeroAcyclicDominating L K ↔
      L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices, IsNegOneAcyclic ((K.link {v}) ⊓ L) := by rfl

/-- Recursive characterization of `IsZeroAcyclicDominating`: the restricted link of every vertex
in `K.vertices \ L.vertices` is both `(-1)`-acyclic and `(-1)`-acyclic-dominating in `K.link {v}`.
-/
theorem isZeroAcyclicDominating_iff_link_isNegOneAcyclicDominating [DecidableEq ι]
    {L K : PreAbstractSimplicialComplex ι} :
    IsZeroAcyclicDominating L K ↔
      L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices,
        IsNegOneAcyclic ((K.link {v}) ⊓ L) ∧
          IsNegOneAcyclicDominating ((K.link {v}) ⊓ L) (K.link {v}) := by
  simp only [isZeroAcyclicDominating_iff, isNegOneAcyclicDominating_iff, inf_le_left, true_and,
    and_self]

/-- Every simplicial precomplex is `0`-acyclic-dominating in itself. -/
theorem isZeroAcyclicDominating_self [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    IsZeroAcyclicDominating K K :=
  ⟨le_rfl, fun _ hv ↦ (hv.2 hv.1).elim⟩

/-- A subcomplex `L` of `K` is `1`-acyclic-dominating in `K` if `L ≤ K` and for every active
vertex `v ∈ K.vertices \ L.vertices`, the restricted link `(K.link {v}) ⊓ L` is `0`-acyclic and
`0`-acyclic-dominating in the entire link `K.link {v}`. -/
def IsOneAcyclicDominating [DecidableEq ι] (L K : PreAbstractSimplicialComplex ι) : Prop :=
  L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices,
    IsZeroAcyclic ((K.link {v}) ⊓ L) ∧
      IsZeroAcyclicDominating ((K.link {v}) ⊓ L) (K.link {v})

/-- Definitional equation for `IsOneAcyclicDominating`. -/
lemma isOneAcyclicDominating_def [DecidableEq ι] (L K : PreAbstractSimplicialComplex ι) :
    IsOneAcyclicDominating L K =
      (L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices,
        IsZeroAcyclic ((K.link {v}) ⊓ L) ∧
          IsZeroAcyclicDominating ((K.link {v}) ⊓ L) (K.link {v})) := by rfl

@[simp, grind =] lemma isOneAcyclicDominating_iff [DecidableEq ι]
    {L K : PreAbstractSimplicialComplex ι} :
    IsOneAcyclicDominating L K ↔
      L ≤ K ∧ ∀ v ∈ K.vertices \ L.vertices,
        IsZeroAcyclic ((K.link {v}) ⊓ L) ∧
          IsZeroAcyclicDominating ((K.link {v}) ⊓ L) (K.link {v}) := by rfl

/-- Every `1`-acyclic-dominating subcomplex is `0`-acyclic-dominating. -/
theorem isZeroAcyclicDominating_of_isOneAcyclicDominating [DecidableEq ι]
    {L K : PreAbstractSimplicialComplex ι} (h : IsOneAcyclicDominating L K) :
    IsZeroAcyclicDominating L K :=
  ⟨h.1, fun v hv ↦ isNegOneAcyclic_of_isZeroAcyclic (h.2 v hv).1⟩

/-- Every simplicial precomplex is `1`-acyclic-dominating in itself. -/
theorem isOneAcyclicDominating_self [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    IsOneAcyclicDominating K K :=
  ⟨le_rfl, fun _ hv ↦ (hv.2 hv.1).elim⟩

end AcyclicityAndDomination

/-! ### 2. Graph-Theoretic Characterizations on Whitney Clique Complexes -/

section CliqueComplexLinks

variable {V : Type*}

/-- The active vertices of `Γ.supportedCliqueComplex S` are precisely the elements of `S`. -/
theorem supportedCliqueComplex_vertices (Γ : SimpleGraph V) (S : Set V) :
    (Γ.supportedCliqueComplex S).vertices = S := by
  ext v
  simp [PreAbstractSimplicialComplex.mem_vertices, mem_supportedCliqueComplex_iff]

/-- The active vertices of `Γ.cliqueComplex` are all vertices of `V`. -/
theorem cliqueComplex_vertices (Γ : SimpleGraph V) :
    Γ.cliqueComplex.toPreAbstractSimplicialComplex.vertices = Set.univ := by
  rw [cliqueComplex_toPreAbstractSimplicialComplex, supportedCliqueComplex_vertices]

/-- Binary intersection of supported clique precomplexes corresponds to intersection of vertex
supports. -/
theorem supportedCliqueComplex_inf (Γ : SimpleGraph V) (S T : Set V) :
    Γ.supportedCliqueComplex S ⊓ Γ.supportedCliqueComplex T =
      Γ.supportedCliqueComplex (S ∩ T) := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_inf, mem_supportedCliqueComplex_iff,
    Set.subset_inter_iff]
  tauto

/-- For a vertex `v ∈ S`, the link of `{v}` in `Γ.supportedCliqueComplex S` is the supported
clique precomplex on `{u ∈ S | Γ.Adj v u}`. -/
theorem link_singleton_supportedCliqueComplex [DecidableEq V] (Γ : SimpleGraph V)
    {S : Set V} {v : V} (hv : v ∈ S) :
    (Γ.supportedCliqueComplex S).link {v} =
      Γ.supportedCliqueComplex {u ∈ S | Γ.Adj v u} := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_supportedCliqueComplex_iff,
    mem_supportedCliqueComplex_iff]
  constructor
  · rintro ⟨hσne, hdisj, _, hsub, hcl⟩
    refine ⟨hσne, fun u hu ↦ ?_, hcl.subset (by simp)⟩
    have huv : u ≠ v := fun heq ↦ Finset.disjoint_singleton_right.mp hdisj (heq ▸ hu)
    refine ⟨hsub (by simp [hu]), hcl (by simp) (by simp [hu]) huv.symm⟩
  · rintro ⟨hσne, hsub, hcl⟩
    have hvnot : v ∉ σ := fun hvσ ↦ (hsub hvσ).2.ne rfl
    refine ⟨hσne, Finset.disjoint_singleton_right.mpr hvnot,
      hσne.mono Finset.subset_union_left, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff] at hx
      rcases hx with hx | rfl
      · exact (hsub hx).1
      · exact hv
    · intro x hx y hy hxy
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff] at hx hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact hcl hx hy hxy
      · exact (hsub hx).2.symm
      · exact (hsub hy).2
      · exact (hxy rfl).elim

/-- The link of `{v}` in the Whitney clique complex `Γ.cliqueComplex` is the supported clique
precomplex on the open neighborhood `{u | Γ.Adj v u}`. -/
theorem link_singleton_cliqueComplex [DecidableEq V] (Γ : SimpleGraph V) (v : V) :
    Γ.cliqueComplex.toPreAbstractSimplicialComplex.link {v} =
      Γ.supportedCliqueComplex {u | Γ.Adj v u} := by
  rw [cliqueComplex_toPreAbstractSimplicialComplex,
    link_singleton_supportedCliqueComplex Γ (Set.mem_univ v)]
  simp

/-- `Γ.supportedCliqueComplex S` is `(-1)`-acyclic if and only if `S` is nonempty. -/
theorem isNegOneAcyclic_supportedCliqueComplex_iff (Γ : SimpleGraph V) (S : Set V) :
    IsNegOneAcyclic (Γ.supportedCliqueComplex S) ↔ S.Nonempty := by
  rw [isNegOneAcyclic_iff_vertices_nonempty, supportedCliqueComplex_vertices]

/-- The `1`-skeleton of `Γ.supportedCliqueComplex S` induced on `S` coincides with `Γ.induce S`.
-/
theorem oneSkeleton_supportedCliqueComplex_induce (Γ : SimpleGraph V) (S : Set V) :
    (Γ.supportedCliqueComplex S).oneSkeleton.induce S = Γ.induce S := by
  classical
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, PreAbstractSimplicialComplex.oneSkeleton_adj,
    mem_supportedCliqueComplex_iff, Finset.insert_nonempty, true_and, Finset.coe_insert,
    Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff, hu, hv, and_self,
    isClique_pair]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun hadj ↦ ⟨hadj.ne, fun _ ↦ hadj⟩⟩

/-- `Γ.supportedCliqueComplex S` is `0`-acyclic if and only if `Γ.induce S` is connected. -/
theorem isZeroAcyclic_supportedCliqueComplex_iff (Γ : SimpleGraph V) (S : Set V) :
    IsZeroAcyclic (Γ.supportedCliqueComplex S) ↔ (Γ.induce S).Connected := by
  rw [isZeroAcyclic_iff, supportedCliqueComplex_vertices,
    oneSkeleton_supportedCliqueComplex_induce]

end CliqueComplexLinks

section GraphDomination

variable {V : Type*}

/-- A vertex subset `S` is `0`-dominating in `Γ` if every vertex outside `S` is adjacent to some
vertex in `S`. -/
def IsZeroDominating (Γ : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v : V, v ∉ S → ∃ u ∈ S, Γ.Adj v u

/-- Definitional equation for `IsZeroDominating`. -/
lemma isZeroDominating_def (Γ : SimpleGraph V) (S : Set V) :
    IsZeroDominating Γ S = (∀ v : V, v ∉ S → ∃ u ∈ S, Γ.Adj v u) := by rfl

@[simp, grind =] lemma isZeroDominating_iff {Γ : SimpleGraph V} {S : Set V} :
    IsZeroDominating Γ S ↔ ∀ v : V, v ∉ S → ∃ u ∈ S, Γ.Adj v u := by rfl

/-- A vertex subset `S` is `1`-dominating in `Γ` if for every vertex `v ∉ S`, the induced
subgraph on its living neighborhood `{u ∈ S | Γ.Adj v u}` is connected and every dead neighbor
`w ∉ S` of `v` shares a common living neighbor `u ∈ S` with `v`. -/
def IsOneDominating (Γ : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v : V, v ∉ S →
    (Γ.induce {u ∈ S | Γ.Adj v u}).Connected ∧
      ∀ w : V, Γ.Adj v w → w ∉ S → ∃ u ∈ S, Γ.Adj v u ∧ Γ.Adj w u

/-- Definitional equation for `IsOneDominating`. -/
lemma isOneDominating_def (Γ : SimpleGraph V) (S : Set V) :
    IsOneDominating Γ S =
      (∀ v : V, v ∉ S →
        (Γ.induce {u ∈ S | Γ.Adj v u}).Connected ∧
          ∀ w : V, Γ.Adj v w → w ∉ S → ∃ u ∈ S, Γ.Adj v u ∧ Γ.Adj w u) := by rfl

@[simp, grind =] lemma isOneDominating_iff {Γ : SimpleGraph V} {S : Set V} :
    IsOneDominating Γ S ↔
      ∀ v : V, v ∉ S →
        (Γ.induce {u ∈ S | Γ.Adj v u}).Connected ∧
          ∀ w : V, Γ.Adj v w → w ∉ S → ∃ u ∈ S, Γ.Adj v u ∧ Γ.Adj w u := by rfl

/-- A vertex subset `S` is edge-dominating in `Γ` if every edge `{u, v}` of `Γ` either has an
endpoint in `S` or forms a triangle with a vertex in `S`. -/
def IsEdgeDominating (Γ : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u v : V, Γ.Adj u v → u ∈ S ∨ v ∈ S ∨ ∃ w ∈ S, Γ.Adj u w ∧ Γ.Adj v w

/-- Definitional equation for `IsEdgeDominating`. -/
lemma isEdgeDominating_def (Γ : SimpleGraph V) (S : Set V) :
    IsEdgeDominating Γ S =
      (∀ u v : V, Γ.Adj u v → u ∈ S ∨ v ∈ S ∨ ∃ w ∈ S, Γ.Adj u w ∧ Γ.Adj v w) := by rfl

@[simp, grind =] lemma isEdgeDominating_iff {Γ : SimpleGraph V} {S : Set V} :
    IsEdgeDominating Γ S ↔
      ∀ u v : V, Γ.Adj u v → u ∈ S ∨ v ∈ S ∨ ∃ w ∈ S, Γ.Adj u w ∧ Γ.Adj v w := by rfl

/-- Characterization of `0`-acyclic-domination between nested supported clique precomplexes. -/
theorem isZeroAcyclicDominating_supportedCliqueComplex_iff [DecidableEq V]
    {Γ : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    IsZeroAcyclicDominating (Γ.supportedCliqueComplex S) (Γ.supportedCliqueComplex T) ↔
      ∀ v ∈ T, v ∉ S → ∃ u ∈ S, Γ.Adj v u := by
  rw [isZeroAcyclicDominating_iff,
    and_iff_right (supportedCliqueComplex_mono le_rfl hST)]
  simp only [supportedCliqueComplex_vertices, Set.mem_sdiff, and_imp]
  refine forall₂_congr fun v hvT ↦ forall_congr' fun _ ↦ ?_
  rw [link_singleton_supportedCliqueComplex Γ hvT, supportedCliqueComplex_inf,
    isNegOneAcyclic_supportedCliqueComplex_iff]
  constructor
  · rintro ⟨u, ⟨_, huv⟩, huS⟩
    exact ⟨u, huS, huv⟩
  · rintro ⟨u, huS, huv⟩
    exact ⟨u, ⟨hST huS, huv⟩, huS⟩

/-- Exact characterization of `(-1)`-acyclic-domination on the Whitney clique complex
`Γ.cliqueComplex`: `Γ.supportedCliqueComplex S` is `(-1)`-acyclic-dominating iff `S.Nonempty`. -/
theorem isNegOneAcyclicDominating_cliqueComplex_iff {Γ : SimpleGraph V} {S : Set V} :
    IsNegOneAcyclicDominating (Γ.supportedCliqueComplex S)
      Γ.cliqueComplex.toPreAbstractSimplicialComplex ↔ S.Nonempty := by
  rw [isNegOneAcyclicDominating_iff,
    cliqueComplex_toPreAbstractSimplicialComplex,
    and_iff_right (supportedCliqueComplex_mono le_rfl (Set.subset_univ S)),
    isNegOneAcyclic_supportedCliqueComplex_iff]

/-- Exact characterization of `0`-acyclic-domination on the Whitney clique complex
`Γ.cliqueComplex`: `Γ.supportedCliqueComplex S` is `0`-acyclic-dominating in `Γ.cliqueComplex`
if and only if `IsZeroDominating Γ S`. -/
theorem isZeroAcyclicDominating_cliqueComplex_iff [DecidableEq V] {Γ : SimpleGraph V}
    {S : Set V} :
    IsZeroAcyclicDominating (Γ.supportedCliqueComplex S)
      Γ.cliqueComplex.toPreAbstractSimplicialComplex ↔ IsZeroDominating Γ S := by
  rw [cliqueComplex_toPreAbstractSimplicialComplex,
    isZeroAcyclicDominating_supportedCliqueComplex_iff (Set.subset_univ S), isZeroDominating_iff]
  simp

/-- Exact characterization of `1`-acyclic-domination on the Whitney clique complex
`Γ.cliqueComplex`: `Γ.supportedCliqueComplex S` is `1`-acyclic-dominating in `Γ.cliqueComplex`
if and only if `IsOneDominating Γ S`. -/
theorem isOneAcyclicDominating_cliqueComplex_iff [DecidableEq V] {Γ : SimpleGraph V}
    {S : Set V} :
    IsOneAcyclicDominating (Γ.supportedCliqueComplex S)
      Γ.cliqueComplex.toPreAbstractSimplicialComplex ↔ IsOneDominating Γ S := by
  rw [isOneAcyclicDominating_iff,
    cliqueComplex_toPreAbstractSimplicialComplex,
    and_iff_right (supportedCliqueComplex_mono le_rfl (Set.subset_univ S)), isOneDominating_iff]
  simp only [supportedCliqueComplex_vertices, Set.mem_sdiff, Set.mem_univ, true_and]
  refine forall₂_congr fun v _ ↦ ?_
  have hlink : (Γ.supportedCliqueComplex Set.univ).link {v} =
      Γ.supportedCliqueComplex {u | Γ.Adj v u} := by
    rw [link_singleton_supportedCliqueComplex Γ (Set.mem_univ v)]
    simp
  have hset : ({u | Γ.Adj v u} ∩ S) = {u ∈ S | Γ.Adj v u} := by
    ext u
    exact and_comm
  have hsub : {u ∈ S | Γ.Adj v u} ⊆ {u | Γ.Adj v u} := fun _ hu ↦ hu.2
  rw [hlink, supportedCliqueComplex_inf, hset, isZeroAcyclic_supportedCliqueComplex_iff,
    isZeroAcyclicDominating_supportedCliqueComplex_iff hsub]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h w hvw hwS
    obtain ⟨u, ⟨huS, hvu⟩, hwu⟩ := h w hvw (fun hw ↦ hwS hw.1)
    exact ⟨u, huS, hvu, hwu⟩
  · intro h w hvw hw'
    have hwS : w ∉ S := fun hwS ↦ hw' ⟨hwS, hvw⟩
    obtain ⟨u, huS, hvu, hwu⟩ := h w hvw hwS
    exact ⟨u, ⟨huS, hvu⟩, hwu⟩

/-- Every `1`-dominating vertex subset is `0`-dominating. -/
theorem isZeroDominating_of_isOneDominating {Γ : SimpleGraph V} {S : Set V}
    (h : IsOneDominating Γ S) : IsZeroDominating Γ S := by
  intro v hv
  obtain ⟨⟨u, huS, huv⟩⟩ := (h v hv).1.nonempty
  exact ⟨u, huS, huv⟩

/-- Every `1`-dominating vertex subset is edge-dominating. -/
theorem isEdgeDominating_of_isOneDominating {Γ : SimpleGraph V} {S : Set V}
    (h : IsOneDominating Γ S) : IsEdgeDominating Γ S := by
  intro u v huv
  by_cases hu : u ∈ S
  · exact Or.inl hu
  · by_cases hv : v ∈ S
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ((h u hu).2 v huv hv))

/-- In an edge-dominating vertex subset `S`, every edge `{u, v}` of `Γ` has a vertex `w ∈ S`
whose right-angled Artin generator commutes with both `Γ.raagGen u` and `Γ.raagGen v`. -/
theorem exists_commuting_living_of_isEdgeDominating {Γ : SimpleGraph V} {S : Set V}
    (h : IsEdgeDominating Γ S) {u v : V} (huv : Γ.Adj u v) :
    ∃ w ∈ S, Commute (Γ.raagGen u) (Γ.raagGen w) ∧ Commute (Γ.raagGen v) (Γ.raagGen w) := by
  rcases h u v huv with hu | hv | ⟨w, hwS, huw, hvw⟩
  · exact ⟨u, hu, Commute.refl _, Γ.commute_raagGen_of_adj huv.symm⟩
  · exact ⟨v, hv, Γ.commute_raagGen_of_adj huv, Commute.refl _⟩
  · exact ⟨w, hwS, Γ.commute_raagGen_of_adj huw, Γ.commute_raagGen_of_adj hvw⟩

/-- In a `1`-dominating vertex subset `S`, every edge `{u, v}` of `Γ` has a vertex `w ∈ S`
whose right-angled Artin generator commutes with both `Γ.raagGen u` and `Γ.raagGen v`. -/
theorem exists_commuting_living_of_isOneDominating {Γ : SimpleGraph V} {S : Set V}
    (h : IsOneDominating Γ S) {u v : V} (huv : Γ.Adj u v) :
    ∃ w ∈ S, Commute (Γ.raagGen u) (Γ.raagGen w) ∧ Commute (Γ.raagGen v) (Γ.raagGen w) :=
  exists_commuting_living_of_isEdgeDominating (isEdgeDominating_of_isOneDominating h) huv

/-- The full vertex set `Set.univ` is `0`-dominating in every graph. -/
theorem isZeroDominating_univ (Γ : SimpleGraph V) : IsZeroDominating Γ Set.univ :=
  fun _ hv ↦ (hv (Set.mem_univ _)).elim

/-- The full vertex set `Set.univ` is `1`-dominating in every graph. -/
theorem isOneDominating_univ (Γ : SimpleGraph V) : IsOneDominating Γ Set.univ :=
  fun _ hv ↦ (hv (Set.mem_univ _)).elim

/-- The full vertex set `Set.univ` is edge-dominating in every graph. -/
theorem isEdgeDominating_univ (Γ : SimpleGraph V) : IsEdgeDominating Γ Set.univ :=
  fun u _ _ ↦ Or.inl (Set.mem_univ u)

/-- Every tree is relatively simply connected for any `2`-cell family `C`, since every closed walk
contracts to the trivial walk using backtrack cancellations alone. -/
theorem isRelSimplyConnected_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (C : ∀ {v : V}, T.Walk v v → Prop) : T.IsRelSimplyConnected C := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let π : ∀ x : V, T.Walk r x := fun x ↦ (hT.existsUnique_path r x).choose
  have hπ : ∀ x : V, (π x).IsPath := fun x ↦ (hT.existsUnique_path r x).choose_spec.1
  have hπ_uniq : ∀ {x : V} {p : T.Walk r x}, p.IsPath → p = π x :=
    fun {x} {p} hp ↦ (hT.existsUnique_path r x).choose_spec.2 p hp
  have hstep : ∀ {x y : V} (h : T.Adj x y),
      ((π x).append (.cons h .nil)).RelHomotopic C (π y) := by
    intro x y h
    by_cases hy : y ∈ (π x).support
    · have hpx : π x = (π y).concat h.symm := hT.isAcyclic.path_concat (hπ y) (hπ x) h.symm hy
      rw [hpx, Walk.concat_eq_append, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      simpa using Walk.RelHomotopic.cancel_backtrack (C := C) (π y) h.symm .nil
    · have hcat : ((π x).concat h).IsPath := (hπ x).concat hy h
      rw [← Walk.concat_eq_append, hπ_uniq hcat]
      exact .refl _
  have hwalk : ∀ {u v : V} (w : T.Walk u v), ((π u).append w).RelHomotopic C (π v) := by
    intro u v w
    induction w with
    | nil => simpa using Walk.RelHomotopic.refl (C := C) (π _)
    | @cons u z v hadj q ih =>
      rw [show (π u).append (.cons hadj q) = ((π u).append (.cons hadj .nil)).append q by
        rw [← Walk.append_assoc]; rfl]
      exact ((hstep hadj).append_right q).trans ih
  refine isRelSimplyConnected_of_connected_basepoint T C hT.connected r fun w ↦ ?_
  have hnil : π r = .nil := (hπ_uniq Walk.IsPath.nil).symm
  simpa [hnil] using hwalk w

end GraphDomination

/-! ### 3. The $C_4$ $(1, 1, 1, 0)$ Counterexample (Discrepancy 1) -/

section CycleFourErratum

/-- On `cycleGraph 4`, the vertex set `{0, 1, 2}` is `0`-dominating. -/
theorem isZeroDominating_cycleGraph_four :
    IsZeroDominating (cycleGraph 4) {0, 1, 2} := by
  intro v hv
  fin_cases v
  · exact (hv (by simp)).elim
  · exact (hv (by simp)).elim
  · exact (hv (by simp)).elim
  · exact ⟨0, by simp, by decide⟩

/-- On `cycleGraph 4`, the vertex set `{0, 1, 2}` is edge-dominating (every edge meets `{0, 1, 2}`
since `3` is the sole dead vertex). -/
theorem isEdgeDominating_cycleGraph_four :
    IsEdgeDominating (cycleGraph 4) {0, 1, 2} := by
  intro u v huv
  fin_cases u
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · fin_cases v
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact (huv.ne rfl).elim

/-- The subgraph of `cycleGraph 4` induced on `{0, 1, 2}` is isomorphic to the `3`-vertex path
graph `pathGraph 3` and is therefore a tree. -/
theorem isTree_induce_cycleGraph_four :
    ((cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4))).IsTree := by
  let e : pathGraph 3 ≃g (cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4)) :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by fin_cases i <;> simp⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, by
        fin_cases v
        · simp
        · simp
        · simp
        · exfalso
          exact absurd hv (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        fin_cases v
        · rfl
        · rfl
        · rfl
        · exact absurd hv (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;> decide }
  exact e.isTree_iff.mp (isTree_pathGraph_add_one 2)

/-- The living subgraph `((cycleGraph 4).induce {0, 1, 2})` is simply connected relative to
triangular $2$-cells (indeed, it is a tree). -/
theorem isRelSimplyConnected_induce_cycleGraph_four :
    ((cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4))).IsRelSimplyConnected
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) :=
  isRelSimplyConnected_of_isTree isTree_induce_cycleGraph_four _

/-- On `cycleGraph 4`, the vertex set `{0, 1, 2}` is NOT `1`-dominating: the restricted link of
vertex `3` is `{0, 2}`, which has no edge and is therefore disconnected. -/
theorem not_isOneDominating_cycleGraph_four :
    ¬ IsOneDominating (cycleGraph 4) {0, 1, 2} := by
  intro h
  have hconn := (h 3 (by simp)).1
  let u₀ : ↑{u ∈ ({0, 1, 2} : Set (Fin 4)) | (cycleGraph 4).Adj 3 u} :=
    ⟨0, by simp, by decide⟩
  let u₂ : ↑{u ∈ ({0, 1, 2} : Set (Fin 4)) | (cycleGraph 4).Adj 3 u} :=
    ⟨2, by simp, by decide⟩
  obtain ⟨w⟩ := hconn.preconnected u₀ u₂
  have hne : u₀ ≠ u₂ := fun heq ↦ absurd (congrArg Subtype.val heq) (by decide)
  have hno : ∀ y : Fin 4, ¬ ((cycleGraph 4).Adj 3 y ∧ (cycleGraph 4).Adj 0 y) := by decide
  have hstep : ∀ {a b : ↑{u ∈ ({0, 1, 2} : Set (Fin 4)) | (cycleGraph 4).Adj 3 u}},
      ((cycleGraph 4).induce {u ∈ ({0, 1, 2} : Set (Fin 4)) | (cycleGraph 4).Adj 3 u}).Walk a b →
        a = u₀ → b = u₂ → False := by
    intro a b p ha hb
    cases p with
    | nil => exact hne (ha.symm.trans hb)
    | @cons _ y _ hadj _ =>
      subst ha
      exact hno y.1 ⟨y.2.2, hadj⟩
  exact hstep w rfl rfl

/-- Simplicial form of the $C_4$ counterexample: `supportedCliqueComplex {0, 1, 2}` is
`0`-acyclic-dominating but NOT `1`-acyclic-dominating in `(cycleGraph 4).cliqueComplex`. -/
theorem not_isOneAcyclicDominating_cliqueComplex_cycleGraph_four :
    ¬ IsOneAcyclicDominating ((cycleGraph 4).supportedCliqueComplex {0, 1, 2})
      (cycleGraph 4).cliqueComplex.toPreAbstractSimplicialComplex := by
  rw [isOneAcyclicDominating_cliqueComplex_iff]
  exact not_isOneDominating_cycleGraph_four

/-- The rational character on `(cycleGraph 4).RightAngledArtinGroup` mapping `0, 1, 2` to
`Multiplicative.ofAdd 1` and `3` to `1`. -/
noncomputable def c4ErratumChar :
    (cycleGraph 4).RightAngledArtinGroup →* Multiplicative ℤ :=
  (cycleGraph 4).raagLift
    (fun v ↦ if v = 3 then 1 else Multiplicative.ofAdd (1 : ℤ))
    (fun _ ↦ Commute.all _ _)

/-- Definitional equation for `c4ErratumChar`. -/
lemma c4ErratumChar_def :
    c4ErratumChar =
      (cycleGraph 4).raagLift
        (fun v ↦ if v = 3 then 1 else Multiplicative.ofAdd (1 : ℤ))
        (fun _ ↦ Commute.all _ _) := by rfl

/-- Evaluation of `c4ErratumChar` on standard generators of `(cycleGraph 4).RightAngledArtinGroup`.
-/
@[simp, grind =] theorem c4ErratumChar_raagGen (v : Fin 4) :
    c4ErratumChar ((cycleGraph 4).raagGen v) =
      if v = 3 then 1 else Multiplicative.ofAdd (1 : ℤ) := by
  rw [c4ErratumChar_def, raagLift_raagGen]

/-- The set of living vertices (generators mapped nontrivially by `c4ErratumChar`) is `{0, 1, 2}`.
-/
theorem c4ErratumChar_livingSet :
    {v : Fin 4 | c4ErratumChar ((cycleGraph 4).raagGen v) ≠ 1} = {0, 1, 2} := by
  ext v
  fin_cases v <;> simp

/-- `c4ErratumChar` is surjective onto `Multiplicative ℤ` (hence a rational character). -/
theorem c4ErratumChar_surjective : Function.Surjective c4ErratumChar := by
  intro z
  refine ⟨((cycleGraph 4).raagGen 0) ^ (Multiplicative.toAdd z), ?_⟩
  rw [map_zpow, c4ErratumChar_raagGen]
  simp [← ofAdd_zsmul]

private lemma c4ErratumFwd_comm {u v : Fin 4} (hadj : (cycleGraph 4).Adj u v) :
    Commute
      (if u = 3 then (cycleGraph 4).raagGen 3 * ((cycleGraph 4).raagGen 1)⁻¹
        else (cycleGraph 4).raagGen u)
      (if v = 3 then (cycleGraph 4).raagGen 3 * ((cycleGraph 4).raagGen 1)⁻¹
        else (cycleGraph 4).raagGen v) := by
  fin_cases u <;> fin_cases v
  all_goals try exact absurd hadj (by decide)
  all_goals try exact (cycleGraph 4).commute_raagGen_of_adj hadj
  · exact ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 0 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 0 1)).inv_right
  · exact ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 2 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 2 1)).inv_right
  · exact (((cycleGraph 4).commute_raagGen_of_adj
        (by decide : (cycleGraph 4).Adj 0 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj
        (by decide : (cycleGraph 4).Adj 0 1)).inv_right).symm
  · exact (((cycleGraph 4).commute_raagGen_of_adj
        (by decide : (cycleGraph 4).Adj 2 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj
        (by decide : (cycleGraph 4).Adj 2 1)).inv_right).symm

private lemma c4ErratumInv_comm {u v : Fin 4} (hadj : (cycleGraph 4).Adj u v) :
    Commute
      (if u = 3 then (cycleGraph 4).raagGen 3 * (cycleGraph 4).raagGen 1
        else (cycleGraph 4).raagGen u)
      (if v = 3 then (cycleGraph 4).raagGen 3 * (cycleGraph 4).raagGen 1
        else (cycleGraph 4).raagGen v) := by
  fin_cases u <;> fin_cases v
  all_goals try exact absurd hadj (by decide)
  all_goals try exact (cycleGraph 4).commute_raagGen_of_adj hadj
  · exact ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 0 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 0 1))
  · exact ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 2 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 2 1))
  · exact (((cycleGraph 4).commute_raagGen_of_adj
        (by decide : (cycleGraph 4).Adj 0 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 0 1))).symm
  · exact (((cycleGraph 4).commute_raagGen_of_adj
        (by decide : (cycleGraph 4).Adj 2 3)).mul_right
      ((cycleGraph 4).commute_raagGen_of_adj (by decide : (cycleGraph 4).Adj 2 1))).symm

private noncomputable def c4ErratumFwd :
    (cycleGraph 4).RightAngledArtinGroup →* (cycleGraph 4).RightAngledArtinGroup :=
  (cycleGraph 4).raagLift _ c4ErratumFwd_comm

private noncomputable def c4ErratumInv :
    (cycleGraph 4).RightAngledArtinGroup →* (cycleGraph 4).RightAngledArtinGroup :=
  (cycleGraph 4).raagLift _ c4ErratumInv_comm

private lemma c4ErratumFwd_raagGen (v : Fin 4) :
    c4ErratumFwd ((cycleGraph 4).raagGen v) =
      if v = 3 then (cycleGraph 4).raagGen 3 * ((cycleGraph 4).raagGen 1)⁻¹
      else (cycleGraph 4).raagGen v :=
  (cycleGraph 4).raagLift_raagGen _ c4ErratumFwd_comm v

private lemma c4ErratumInv_raagGen (v : Fin 4) :
    c4ErratumInv ((cycleGraph 4).raagGen v) =
      if v = 3 then (cycleGraph 4).raagGen 3 * (cycleGraph 4).raagGen 1
      else (cycleGraph 4).raagGen v :=
  (cycleGraph 4).raagLift_raagGen _ c4ErratumInv_comm v

/-- The explicit automorphism of `(cycleGraph 4).RightAngledArtinGroup` fixing `0, 1, 2` and
sending `3 ↦ 3 * 1⁻¹` (with inverse `3 ↦ 3 * 1`), intertwining `c4ErratumChar` with the
canonical all-ones Bestvina–Brady character. -/
noncomputable def c4ErratumAut :
    (cycleGraph 4).RightAngledArtinGroup ≃* (cycleGraph 4).RightAngledArtinGroup :=
  MonoidHom.toMulEquiv c4ErratumFwd c4ErratumInv
    (by
      apply (cycleGraph 4).raag_hom_ext
      intro v
      fin_cases v <;> simp [c4ErratumFwd_raagGen, c4ErratumInv_raagGen])
    (by
      apply (cycleGraph 4).raag_hom_ext
      intro v
      fin_cases v <;> simp [c4ErratumFwd_raagGen, c4ErratumInv_raagGen])

/-- Evaluation of `c4ErratumAut` on standard generators of `(cycleGraph 4).RightAngledArtinGroup`.
-/
@[simp, grind =] theorem c4ErratumAut_raagGen (v : Fin 4) :
    c4ErratumAut ((cycleGraph 4).raagGen v) =
      if v = 3 then (cycleGraph 4).raagGen 3 * ((cycleGraph 4).raagGen 1)⁻¹
      else (cycleGraph 4).raagGen v :=
  c4ErratumFwd_raagGen v

/-- Evaluation of `c4ErratumAut.symm` on standard generators of
`(cycleGraph 4).RightAngledArtinGroup`. -/
@[simp, grind =] theorem c4ErratumAut_symm_raagGen (v : Fin 4) :
    c4ErratumAut.symm ((cycleGraph 4).raagGen v) =
      if v = 3 then (cycleGraph 4).raagGen 3 * (cycleGraph 4).raagGen 1
      else (cycleGraph 4).raagGen v :=
  c4ErratumInv_raagGen v

/-- Composing the canonical all-ones Bestvina–Brady character on `cycleGraph 4` with
`c4ErratumAut` recovers `c4ErratumChar`. -/
theorem bestvinaBrady_comp_c4ErratumAut :
    ((cycleGraph 4).raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
      (fun _ ↦ Commute.all _ _)).comp c4ErratumAut.toMonoidHom = c4ErratumChar := by
  apply (cycleGraph 4).raag_hom_ext
  intro v
  fin_cases v <;> simp

/-- Explicit group isomorphism from `c4ErratumChar.ker` onto the standard Bestvina–Brady kernel of
`cycleGraph 4`, induced by restricting `c4ErratumAut`. -/
noncomputable def c4ErratumKerEquiv :
    c4ErratumChar.ker ≃*
      ((cycleGraph 4).raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
        (fun _ ↦ Commute.all _ _)).ker where
  toFun x := ⟨c4ErratumAut x.1, by
    have hcomp := congrArg (fun f ↦ f x.1) bestvinaBrady_comp_c4ErratumAut
    rw [MonoidHom.mem_ker]
    exact hcomp.trans x.2⟩
  invFun y := ⟨c4ErratumAut.symm y.1, by
    have hcomp := congrArg (fun f ↦ f (c4ErratumAut.symm y.1)) bestvinaBrady_comp_c4ErratumAut
    rw [MonoidHom.mem_ker, ← hcomp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (c4ErratumAut.symm_apply_apply x.1)
  right_inv y := Subtype.ext (c4ErratumAut.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul c4ErratumAut x.1 y.1)

/-- Underlying RAAG element of `c4ErratumKerEquiv x`. -/
@[simp, grind =] theorem coe_c4ErratumKerEquiv_apply (x : c4ErratumChar.ker) :
    (c4ErratumKerEquiv x : (cycleGraph 4).RightAngledArtinGroup) = c4ErratumAut x.1 := by rfl

/-- Underlying RAAG element of `c4ErratumKerEquiv.symm y`. -/
@[simp, grind =] theorem coe_c4ErratumKerEquiv_symm_apply
    (y : ((cycleGraph 4).raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
      (fun _ ↦ Commute.all _ _)).ker) :
    (c4ErratumKerEquiv.symm y : (cycleGraph 4).RightAngledArtinGroup) =
      c4ErratumAut.symm y.1 := by rfl

end CycleFourErratum

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- In a complete graph `⊤` on any vertex type `V`, any singleton `{a}` is `1`-dominating. -/
theorem isOneDominating_top_singleton {V : Type*} (a : V) :
    IsOneDominating (⊤ : SimpleGraph V) {a} := by
  intro v hv
  have hva : v ≠ a := hv
  refine ⟨?_, fun w _ hw ↦ ⟨a, rfl, hva, hw⟩⟩
  refine @Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨a, rfl, hva⟩⟩
  have hxy : x = y := hx.1.trans hy.1.symm
  subst hxy
  exact Reachable.refl _

/-- Positive non-vacuity witness on any `[Nontrivial V]`: there exists a nontrivial graph and a
proper nonempty `1`-dominating subset. -/
theorem exists_isOneDominating {V : Type*} [Nontrivial V] :
    ∃ (Γ : SimpleGraph V) (S : Set V), S.Nonempty ∧ S ≠ Set.univ ∧ IsOneDominating Γ S := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  refine ⟨⊤, {a}, ⟨a, rfl⟩, fun h ↦ hab.symm ?_, isOneDominating_top_singleton a⟩
  have hb : b ∈ ({a} : Set V) := h.symm ▸ Set.mem_univ b
  exact hb

/-- Positive non-vacuity witness on any `[Nontrivial V]` for `IsZeroDominating`. -/
theorem exists_isZeroDominating {V : Type*} [Nontrivial V] :
    ∃ (Γ : SimpleGraph V) (S : Set V), S.Nonempty ∧ S ≠ Set.univ ∧ IsZeroDominating Γ S := by
  obtain ⟨Γ, S, hne, huniv, h1⟩ := exists_isOneDominating (V := V)
  exact ⟨Γ, S, hne, huniv, isZeroDominating_of_isOneDominating h1⟩

/-- Positive non-vacuity witness on any `[Nontrivial V]` for `IsEdgeDominating`. -/
theorem exists_isEdgeDominating {V : Type*} [Nontrivial V] :
    ∃ (Γ : SimpleGraph V) (S : Set V), S.Nonempty ∧ S ≠ Set.univ ∧ IsEdgeDominating Γ S := by
  obtain ⟨Γ, S, hne, huniv, h1⟩ := exists_isOneDominating (V := V)
  exact ⟨Γ, S, hne, huniv, isEdgeDominating_of_isOneDominating h1⟩

/-- Negative non-tautology witness on any `[Nontrivial V]` for `IsZeroDominating`. -/
theorem exists_not_isZeroDominating {V : Type*} [Nontrivial V] :
    ∃ (Γ : SimpleGraph V) (S : Set V), ¬ IsZeroDominating Γ S := by
  obtain ⟨a, _, _⟩ := exists_pair_ne V
  refine ⟨⊤, ∅, fun h ↦ ?_⟩
  obtain ⟨_, hu, _⟩ := h a (Set.notMem_empty a)
  exact hu

/-- Negative non-tautology witness on any `[Nontrivial V]` for `IsOneDominating`. -/
theorem exists_not_isOneDominating {V : Type*} [Nontrivial V] :
    ∃ (Γ : SimpleGraph V) (S : Set V), ¬ IsOneDominating Γ S := by
  obtain ⟨Γ, S, hnot⟩ := exists_not_isZeroDominating (V := V)
  exact ⟨Γ, S, fun h ↦ hnot (isZeroDominating_of_isOneDominating h)⟩

/-- Negative non-tautology witness on any `[Nontrivial V]` for `IsEdgeDominating`. -/
theorem exists_not_isEdgeDominating {V : Type*} [Nontrivial V] :
    ∃ (Γ : SimpleGraph V) (S : Set V), ¬ IsEdgeDominating Γ S := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  refine ⟨⊤, ∅, fun h ↦ ?_⟩
  rcases h a b hab with ha | hb | ⟨_, hw, _⟩
  · exact ha
  · exact hb
  · exact hw

/-- Concrete nonempty negative witness on `Fin 4`: `{0}` is not `0`-dominating in `cycleGraph 4`.
-/
theorem exists_not_isZeroDominating_nonempty_fin_four :
    ∃ (Γ : SimpleGraph (Fin 4)) (S : Set (Fin 4)), S.Nonempty ∧ ¬ IsZeroDominating Γ S := by
  refine ⟨cycleGraph 4, {0}, ⟨0, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨u, hu, hadj⟩ := h 2 (by decide)
  rw [Set.mem_singleton_iff] at hu
  subst hu
  exact absurd hadj (by decide)

/-- Concrete nonempty negative witness on `Fin 4`: `{0}` is not edge-dominating in `cycleGraph 4`.
-/
theorem exists_not_isEdgeDominating_nonempty_fin_four :
    ∃ (Γ : SimpleGraph (Fin 4)) (S : Set (Fin 4)), S.Nonempty ∧ ¬ IsEdgeDominating Γ S := by
  refine ⟨cycleGraph 4, {0}, ⟨0, rfl⟩, fun h ↦ ?_⟩
  rcases h 1 2 (by decide) with h1 | h2 | ⟨w, hw, _, h2w⟩
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · rw [Set.mem_singleton_iff] at hw
    subst hw
    exact absurd h2w (by decide)

/-- Concrete separation witness on `Fin 4`: `(cycleGraph 4, {0, 1, 2})` is `0`-dominating and
edge-dominating with simply connected living subgraph, yet not `1`-dominating. -/
theorem exists_isEdgeDominating_and_not_isOneDominating_fin_four :
    ∃ (Γ : SimpleGraph (Fin 4)) (S : Set (Fin 4)),
      IsZeroDominating Γ S ∧ IsEdgeDominating Γ S ∧ ¬ IsOneDominating Γ S :=
  ⟨cycleGraph 4, {0, 1, 2}, isZeroDominating_cycleGraph_four, isEdgeDominating_cycleGraph_four,
    not_isOneDominating_cycleGraph_four⟩

end Witnesses

end Papers.arxiv_2409_06315
