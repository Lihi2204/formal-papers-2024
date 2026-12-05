module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Costanzo, Mark L. Lewis, Stefano
   Schmidt, Eyob Tsegaye, Gabe Udell, "Characterizing finite groups whose enhanced power graphs
   have universal vertices", arXiv:2402.06157, https://arxiv.org/abs/2402.06157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.PCriterion
public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.GroupTheory.PowerGraph.Complement
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Transfer

/-!
# Enhanced Power Graphs, Universal Vertices, and $K(G)$

This module formalizes under standard Lean axioms the foundational definitions and structural
lemmas from the paper's Sections 1 and 2 on the enhanced power graph $\Delta(G)$ and the universal
vertex subgroup $K(G)$ built directly on the shared `PaperLib` carriers
`Group.enhancedPowerGraph` and `Group.cyc`:

- the enhanced power graph $\Delta(G)$ on $G \setminus \{1\}$ (`enhancedPowerGraph`), defined as
  the induced subgraph of `Group.enhancedPowerGraph G` on `{g : G | g ≠ 1}`, together with its
  cyclic-generator characterization, isomorphism invariance under group isomorphisms, and diameter
  invariance;
- the subgroup $K(G)$ (`K`), defined as a `Subgroup G` on the carrier `Group.cyc G`, together with
  the proof that $K(G)$ is a central cyclic subgroup of any finite group $G$, and its exact
  correspondence with the universal vertices of $\Delta(G)$;
- diameter-$2$ criteria linking $\mathrm{diam}(\Delta(G)) = 2$ with non-cyclicity and $|K(G)| > 1$,
  plus distance-$2$ walk unpacking;
- the prime-order unique central subgroup characterization (`p ∣ Nat.card (K G)`); and
- Burnside–Isaacs $p$-nilpotency when $p \mid |K(G)|$ and a Sylow $p$-subgroup of $G$ is cyclic.

## Main declarations

- `Papers.arxiv_2402_06157.enhancedPowerGraph`, `enhancedPowerGraph_def`,
  `enhancedPowerGraph_adj`, `enhancedPowerGraph_adj_iff_exists_zpowers`, `enhancedPowerGraphIso`,
  `ediam_enhancedPowerGraph_congr`, `diam_enhancedPowerGraph_congr`: the enhanced power graph
  $\Delta(G)$ on $G \setminus \{1\}$ and its functoriality.
- `Papers.arxiv_2402_06157.K`, `coe_K_eq_cyc`, `mem_K_iff_mem_cyc`, `K_def`, `mem_K_iff`,
  `map_K_mulEquiv`, `natCard_K_congr`, `K_le_center`, `isCyclic_K`, `instIsCyclicK`,
  `K_eq_top_iff_isCyclic`, `enhancedPowerGraph_eq_top_iff_isCyclic`: the subgroup $K(G)$,
  centrality, and finite cyclicity.
- `isUniversal_enhancedPowerGraph_iff`, `mem_universalVerts_enhancedPowerGraph_iff`,
  `coe_K_eq_insert_universalVerts`: identification of $K(G) \setminus \{1\}$ with the universal
  vertices of $\Delta(G)$.
- `nontrivial_ne_one_of_not_isCyclic`, `not_isCyclic_of_diam_enhancedPowerGraph_eq_two`,
  `diam_enhancedPowerGraph_eq_two_of_not_isCyclic_of_one_lt_card_K`,
  `eq_or_adj_or_exists_adj_adj_of_diam_eq_two`: diameter-$2$ structural lemmas.
- `existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K`,
  `exists_unique_central_subgroup_card_prime_iff_dvd_card_K`: prime-order unique central subgroup
  criterion for $p \mid |K(G)|$.
- `isPNilpotent_of_prime_dvd_card_K_of_isCyclic_sylow`: $p$-nilpotency when $p \mid |K(G)|$ and
  a Sylow $p$-subgroup of $G$ is cyclic.

## Source correspondence

- `main.tex` (arXiv:2402.06157):
  - Abstract and Section 1 (`\label{sec:intro}`, lines 40, 50, 54–56): `enhancedPowerGraph`,
    `isUniversal_enhancedPowerGraph_iff`, `mem_universalVerts_enhancedPowerGraph_iff`.
  - Section 2 (`\label{K(G)}`, line 84): `K`, `K_le_center`, `isCyclic_K`,
    `K_eq_top_iff_isCyclic`, `enhancedPowerGraph_eq_top_iff_isCyclic`.
  - Section 2, Lemma `\label{equiv}` (lines 90–111):
    `existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K`,
    `exists_unique_central_subgroup_card_prime_iff_dvd_card_K`.
  - Section 2, proof of Theorem `\label{K(G) main}` (lines 175–176):
    `isPNilpotent_of_prime_dvd_card_K_of_isCyclic_sylow`.
  - Section 3 (lines 188, 222–223): `nontrivial_ne_one_of_not_isCyclic`,
    `not_isCyclic_of_diam_enhancedPowerGraph_eq_two`,
    `diam_enhancedPowerGraph_eq_two_of_not_isCyclic_of_one_lt_card_K`,
    `eq_or_adj_or_exists_adj_adj_of_diam_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_06157

/-! ### 1. The enhanced power graph $\Delta(G)$ on $G \setminus \{1\}$ -/

/-- The *enhanced power graph* $\Delta(G)$ of a group $G$ has vertex set $G \setminus \{1\}$,
where distinct $x, y \in G \setminus \{1\}$ are adjacent whenever $\langle x, y \rangle$
is cyclic, realized as the induced subgraph of `Group.enhancedPowerGraph G` on
`{g : G | g ≠ 1}`. -/
def enhancedPowerGraph (G : Type*) [Group G] : SimpleGraph {g : G // g ≠ 1} :=
  (Group.enhancedPowerGraph G).induce {g : G | g ≠ 1}

/-- Definitional expansion of `enhancedPowerGraph G` as an induced subgraph of
`Group.enhancedPowerGraph G`. -/
theorem enhancedPowerGraph_def (G : Type*) [Group G] :
    enhancedPowerGraph G = (Group.enhancedPowerGraph G).induce {g : G | g ≠ 1} := by rfl

/-- Characterization of adjacency in `enhancedPowerGraph G`. -/
@[simp, grind =]
theorem enhancedPowerGraph_adj {G : Type*} [Group G] {x y : {g : G // g ≠ 1}} :
    (enhancedPowerGraph G).Adj x y ↔
      x ≠ y ∧ IsCyclic (Subgroup.closure ({(x : G), (y : G)} : Set G)) := by
  change (Group.enhancedPowerGraph G).Adj (x : G) (y : G) ↔ _
  rw [Group.enhancedPowerGraph_adj_iff_isCyclic_closure, Subtype.coe_ne_coe]

/-- Two vertices $x, y \in G \setminus \{1\}$ are adjacent in `enhancedPowerGraph G` if and only
if $x \neq y$ and both belong to a common cyclic subgroup $\langle z \rangle \le G$. -/
theorem enhancedPowerGraph_adj_iff_exists_zpowers {G : Type*} [Group G]
    {x y : {g : G // g ≠ 1}} :
    (enhancedPowerGraph G).Adj x y ↔
      x ≠ y ∧ ∃ z : G, (x : G) ∈ Subgroup.zpowers z ∧ (y : G) ∈ Subgroup.zpowers z := by
  change (Group.enhancedPowerGraph G).Adj (x : G) (y : G) ↔ _
  rw [Group.enhancedPowerGraph_adj, Subtype.coe_ne_coe]

/-- A group isomorphism $e : G \simeq_* H$ induces a graph isomorphism between
`enhancedPowerGraph G` and `enhancedPowerGraph H`. -/
def enhancedPowerGraphIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    enhancedPowerGraph G ≃g enhancedPowerGraph H where
  toFun x := ⟨e x.1, (map_ne_one_iff e e.injective).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (map_ne_one_iff e.symm e.symm.injective).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    change (Group.enhancedPowerGraph H).Adj (e x.1) (e y.1) ↔
      (Group.enhancedPowerGraph G).Adj x.1 y.1
    simpa [MulEquiv.enhancedPowerGraphIso_apply] using
      (e.enhancedPowerGraphIso.map_rel_iff (a := x.1) (b := y.1))

/-- Evaluation of `enhancedPowerGraphIso e` on a vertex. -/
@[simp, grind =]
theorem enhancedPowerGraphIso_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (x : {g : G // g ≠ 1}) :
    (enhancedPowerGraphIso e x : H) = e (x : G) := by rfl

/-- Evaluation of `(enhancedPowerGraphIso e).symm` on a vertex. -/
@[simp, grind =]
theorem enhancedPowerGraphIso_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (y : {h : H // h ≠ 1}) :
    ((enhancedPowerGraphIso e).symm y : G) = e.symm (y : H) := by rfl

private lemma iso_ediam_eq {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (φ : Γ₁ ≃g Γ₂) : Γ₁.ediam = Γ₂.ediam := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
  · rw [← φ.edist_eq u v]; exact SimpleGraph.edist_le_ediam
  · rw [← φ.symm.edist_eq u v]; exact SimpleGraph.edist_le_ediam

/-- Group isomorphisms preserve the extended diameter of the enhanced power graph. -/
theorem ediam_enhancedPowerGraph_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (enhancedPowerGraph G).ediam = (enhancedPowerGraph H).ediam :=
  iso_ediam_eq (enhancedPowerGraphIso e)

/-- Group isomorphisms preserve the diameter of the enhanced power graph. -/
theorem diam_enhancedPowerGraph_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (enhancedPowerGraph G).diam = (enhancedPowerGraph H).diam :=
  congrArg ENat.toNat (ediam_enhancedPowerGraph_congr e)

/-! ### 2. The subgroup $K(G)$ and universal vertices -/

/-- The subgroup $K(G) = \{x \in G \mid \langle x, g \rangle \text{ is cyclic for all } g \in G\}$,
built on `Group.cyc G`, consisting of the identity together with all universal vertices of
`enhancedPowerGraph G`. -/
def K (G : Type*) [Group G] : Subgroup G where
  carrier := Group.cyc G
  one_mem' := Group.one_mem_cyc
  inv_mem' hx := Group.inv_mem_cyc hx
  mul_mem' {x y} hx hy := by
    rw [Group.mem_cyc_iff] at hx hy ⊢
    intro g
    obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp (hy g)
    have hy_mem : y ∈ Subgroup.zpowers c :=
      hc ▸ Subgroup.subset_closure (Set.mem_insert y {g})
    have hg_mem : g ∈ Subgroup.zpowers c :=
      hc ▸ Subgroup.subset_closure (Set.mem_insert_of_mem y rfl)
    have hsub : Subgroup.closure ({x * y, g} : Set G) ≤ Subgroup.closure ({x, c} : Set G) := by
      rw [Subgroup.closure_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzg
      · exact Subgroup.mul_mem _
          (Subgroup.subset_closure (Set.mem_insert x {c}))
          (Subgroup.zpowers_le_of_mem
            (Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)) hy_mem)
      · rw [Set.mem_singleton_iff.mp hzg]
        exact Subgroup.zpowers_le_of_mem
          (Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)) hg_mem
    have := hx c
    exact Subgroup.isCyclic_of_le hsub

/-- The underlying set of `K G` is `Group.cyc G`. -/
theorem coe_K_eq_cyc (G : Type*) [Group G] : (K G : Set G) = Group.cyc G := by rfl

/-- Membership in `K G` coincides with membership in `Group.cyc G`. -/
theorem mem_K_iff_mem_cyc {G : Type*} [Group G] {x : G} : x ∈ K G ↔ x ∈ Group.cyc G := by rfl

/-- Definitional characterization of the carrier of `K G`. -/
theorem K_def (G : Type*) [Group G] :
    (K G : Set G) = {x : G | ∀ g : G, IsCyclic (Subgroup.closure ({x, g} : Set G))} :=
  Group.cyc_def G

/-- Membership characterization for `K G`. -/
@[simp, grind =]
theorem mem_K_iff {G : Type*} [Group G] {x : G} :
    x ∈ K G ↔ ∀ g : G, IsCyclic (Subgroup.closure ({x, g} : Set G)) := Group.mem_cyc_iff

/-- Group isomorphisms transport $K(G)$ to $K(H)$. -/
theorem map_K_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (K G).map (e : G →* H) = K H := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hx ↦ ⟨x, (e.mem_cyc_map_iff (g := x)).mp hx, rfl⟩⟩
  rintro ⟨x', hx', hx'e⟩
  have hxeq : x' = x := e.injective hx'e
  exact (e.mem_cyc_map_iff (g := x)).mpr (hxeq ▸ hx')

/-- Group isomorphisms preserve $|K(G)|$. -/
theorem natCard_K_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (K G) = Nat.card (K H) := by
  rw [← map_K_mulEquiv e]
  exact Nat.card_congr ((K G).equivMapOfInjective (e : G →* H) e.injective).toEquiv

/-- A vertex $x \in G \setminus \{1\}$ is universal in `enhancedPowerGraph G` if and only if
$x \in K(G)$. -/
@[simp, grind =]
theorem isUniversal_enhancedPowerGraph_iff {G : Type*} [Group G] {x : {g : G // g ≠ 1}} :
    (enhancedPowerGraph G).IsUniversal x ↔ (x : G) ∈ K G := by
  refine ⟨fun hx g ↦ ?_, fun hx w hne ↦ enhancedPowerGraph_adj.mpr ⟨hne, hx (w : G)⟩⟩
  by_cases hg : g = 1
  · subst hg
    have hsub : Subgroup.closure ({(x : G), (1 : G)} : Set G) ≤ Subgroup.zpowers (x : G) := by
      rw [Subgroup.closure_le]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy1
      · exact Subgroup.mem_zpowers (x : G)
      · rw [Set.mem_singleton_iff.mp hy1]
        exact Subgroup.one_mem _
    exact Subgroup.isCyclic_of_le hsub
  · let w : {g : G // g ≠ 1} := ⟨g, hg⟩
    by_cases hxw : x = w
    · have hxg : (x : G) = g := congrArg Subtype.val hxw
      have hsub : Subgroup.closure ({(x : G), g} : Set G) ≤ Subgroup.zpowers (x : G) := by
        rw [Subgroup.closure_le]
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hyg
        · exact Subgroup.mem_zpowers (x : G)
        · rw [Set.mem_singleton_iff.mp hyg]
          exact hxg ▸ Subgroup.mem_zpowers (x : G)
      exact Subgroup.isCyclic_of_le hsub
    · exact ((enhancedPowerGraph_adj.mp (hx hxw)).2)

/-- Membership in `(enhancedPowerGraph G).universalVerts` is equivalent to membership in `K G`. -/
@[simp, grind =]
theorem mem_universalVerts_enhancedPowerGraph_iff {G : Type*} [Group G] {x : {g : G // g ≠ 1}} :
    x ∈ (enhancedPowerGraph G).universalVerts ↔ (x : G) ∈ K G :=
  isUniversal_enhancedPowerGraph_iff

/-- As a subset of $G$, $K(G)$ is obtained from the universal vertices of `enhancedPowerGraph G` by
inserting the identity $1$. -/
theorem coe_K_eq_insert_universalVerts (G : Type*) [Group G] :
    (K G : Set G) = insert 1 (Subtype.val '' (enhancedPowerGraph G).universalVerts) := by
  ext x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hx1 : x = 1
    · exact Or.inl hx1
    · exact Or.inr ⟨⟨x, hx1⟩, mem_universalVerts_enhancedPowerGraph_iff.mpr hx, rfl⟩
  · rintro (rfl | ⟨⟨y, _⟩, hyu, rfl⟩)
    · exact (K G).one_mem
    · exact mem_universalVerts_enhancedPowerGraph_iff.mp hyu

/-- Every element of $K(G)$ lies in the center $Z(G)$. -/
theorem K_le_center (G : Type*) [Group G] : K G ≤ Subgroup.center G := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hcyc : IsCyclic (Subgroup.closure ({x, g} : Set G)) := mem_K_iff.mp hx g
  let _ : IsMulCommutative (Subgroup.closure ({x, g} : Set G)) := IsCyclic.isMulCommutative
  have hcomm := mul_comm'
    (⟨g, Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)⟩ :
      Subgroup.closure ({x, g} : Set G))
    (⟨x, Subgroup.subset_closure (Set.mem_insert x {g})⟩ :
      Subgroup.closure ({x, g} : Set G))
  exact congrArg Subtype.val hcomm

private lemma isCyclic_closure_finset_subset_K {G : Type*} [Group G] (s : Finset G)
    (hs : (s : Set G) ⊆ K G) : IsCyclic (Subgroup.closure (s : Set G)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Subgroup.closure_empty]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.coe_insert] at hs ⊢
    have ha : a ∈ K G := hs (Set.mem_insert a (s : Set G))
    have hs' : (s : Set G) ⊆ K G := fun y hy ↦ hs (Set.mem_insert_of_mem a hy)
    obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp (ih hs')
    have hsub : Subgroup.closure (insert a (s : Set G)) ≤ Subgroup.closure ({a, c} : Set G) := by
      rw [Subgroup.closure_le]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with hy_eq | hy_s
      · rw [hy_eq]
        exact Subgroup.subset_closure (Set.mem_insert a {c})
      · have hyc : y ∈ Subgroup.zpowers c := hc ▸ Subgroup.subset_closure hy_s
        exact Subgroup.zpowers_le_of_mem
          (Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)) hyc
    have := mem_K_iff.mp ha c
    exact Subgroup.isCyclic_of_le hsub

/-- In a finite group $G$, the subgroup $K(G)$ is cyclic. -/
theorem isCyclic_K (G : Type*) [Group G] [Finite G] : IsCyclic (K G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let s : Finset G := Set.toFinset (K G : Set G)
  have hs_coe : (s : Set G) = (K G : Set G) := Set.coe_toFinset (K G : Set G)
  have hcyc : IsCyclic (Subgroup.closure (s : Set G)) :=
    isCyclic_closure_finset_subset_K s hs_coe.le
  rwa [hs_coe, Subgroup.closure_eq] at hcyc

/-- Registered `IsCyclic (K G)` instance for finite groups. -/
instance instIsCyclicK (G : Type*) [Group G] [Finite G] : IsCyclic (K G) :=
  isCyclic_K G

/-- In a finite group $G$, $K(G) = G$ if and only if $G$ is cyclic. -/
theorem K_eq_top_iff_isCyclic (G : Type*) [Group G] [Finite G] : K G = ⊤ ↔ IsCyclic G := by
  rw [← SetLike.coe_set_eq, coe_K_eq_cyc, Subgroup.coe_top, Group.cyc_eq_univ_iff_isCyclic]

/-- In a finite group $G$, `enhancedPowerGraph G` is complete if and only if $G$ is cyclic. -/
theorem enhancedPowerGraph_eq_top_iff_isCyclic (G : Type*) [Group G] [Finite G] :
    enhancedPowerGraph G = ⊤ ↔ IsCyclic G := by
  rw [← K_eq_top_iff_isCyclic]
  constructor
  · intro htop
    ext g
    simp only [Subgroup.mem_top, iff_true]
    intro y
    by_cases hg : g = 1
    · subst hg
      exact (K G).one_mem y
    · by_cases hy : y = 1
      · subst hy
        have hsub : Subgroup.closure ({g, (1 : G)} : Set G) ≤ Subgroup.zpowers g := by
          rw [Subgroup.closure_le]
          intro z hz
          rcases Set.mem_insert_iff.mp hz with hzg | hz1
          · rw [hzg]
            exact Subgroup.mem_zpowers g
          · rw [Set.mem_singleton_iff.mp hz1]
            exact Subgroup.one_mem _
        exact Subgroup.isCyclic_of_le hsub
      · by_cases hgy : g = y
        · subst hgy
          have hsub : Subgroup.closure ({g, g} : Set G) ≤ Subgroup.zpowers g := by
            rw [Subgroup.closure_le]
            intro z hz
            rcases Set.mem_insert_iff.mp hz with hzg | hzg'
            · rw [hzg]
              exact Subgroup.mem_zpowers g
            · rw [Set.mem_singleton_iff.mp hzg']
              exact Subgroup.mem_zpowers g
          exact Subgroup.isCyclic_of_le hsub
        · have hne : (⟨g, hg⟩ : {a : G // a ≠ 1}) ≠ ⟨y, hy⟩ := fun h ↦
            hgy (congrArg Subtype.val h)
          have hadj : (enhancedPowerGraph G).Adj ⟨g, hg⟩ ⟨y, hy⟩ := by
            rw [htop]
            exact hne
          exact (enhancedPowerGraph_adj.mp hadj).2
  · intro htop
    rw [SimpleGraph.eq_top_iff_forall_isUniversal]
    intro x
    apply isUniversal_enhancedPowerGraph_iff.mpr
    rw [htop]
    exact Subgroup.mem_top _

/-! ### 3. Diameter-$2$ lemmas for `enhancedPowerGraph G` -/

/-- If a group $G$ is not cyclic, then $G \setminus \{1\}$ is nontrivial. -/
theorem nontrivial_ne_one_of_not_isCyclic {G : Type*} [Group G] (hnc : ¬ IsCyclic G) :
    Nontrivial {g : G // g ≠ 1} := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  apply hnc
  by_cases hex : ∃ x : G, x ≠ 1
  · obtain ⟨x, hx⟩ := hex
    refine ⟨x, fun g ↦ ?_⟩
    by_cases hg : g = 1
    · refine ⟨(0 : ℤ), ?_⟩
      change x ^ (0 : ℤ) = g
      rw [zpow_zero, hg]
    · have hsub : (⟨g, hg⟩ : {y : G // y ≠ 1}) = ⟨x, hx⟩ := Subsingleton.elim _ _
      refine ⟨(1 : ℤ), ?_⟩
      change x ^ (1 : ℤ) = g
      rw [zpow_one]
      exact (congrArg Subtype.val hsub).symm
  · push Not at hex
    refine ⟨(1 : G), fun g ↦ ⟨(0 : ℤ), ?_⟩⟩
    change (1 : G) ^ (0 : ℤ) = g
    rw [zpow_zero, hex g]

/-- If `enhancedPowerGraph G` has diameter $2$ for a finite group $G$, then $G$ is not cyclic. -/
theorem not_isCyclic_of_diam_enhancedPowerGraph_eq_two {G : Type*} [Group G] [Finite G]
    (hd : (enhancedPowerGraph G).diam = 2) : ¬ IsCyclic G := by
  intro hcyc
  have htop : enhancedPowerGraph G = ⊤ := (enhancedPowerGraph_eq_top_iff_isCyclic G).mpr hcyc
  rw [htop] at hd
  rcases subsingleton_or_nontrivial {g : G // g ≠ 1} with hsub | hnt
  · rw [SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)] at hd
    omega
  · rw [SimpleGraph.diam_top] at hd
    omega

/-- If $G$ is a finite non-cyclic group with $|K(G)| > 1$, then `enhancedPowerGraph G` has
diameter $2$. -/
theorem diam_enhancedPowerGraph_eq_two_of_not_isCyclic_of_one_lt_card_K
    {G : Type*} [Group G] [Finite G] (hnc : ¬ IsCyclic G) (hK : 1 < Nat.card (K G)) :
    (enhancedPowerGraph G).diam = 2 := by
  have : Nontrivial (K G) := Finite.one_lt_card_iff_nontrivial.mp hK
  obtain ⟨z, hz⟩ := exists_ne (1 : K G)
  let z₀ : {g : G // g ≠ 1} := ⟨(z : G), fun h ↦ hz (Subtype.ext h)⟩
  have hzu : (enhancedPowerGraph G).IsUniversal z₀ :=
    isUniversal_enhancedPowerGraph_iff.mpr z.2
  have hecc : (enhancedPowerGraph G).eccent z₀ ≤ 1 :=
    (SimpleGraph.eccent_le_one_iff z₀).mpr hzu
  have hle : (enhancedPowerGraph G).ediam ≤ 2 := by
    calc (enhancedPowerGraph G).ediam
        ≤ 2 * (enhancedPowerGraph G).eccent z₀ := SimpleGraph.ediam_le_two_mul_eccent z₀
      _ ≤ 2 * 1 := mul_le_mul_right hecc 2
      _ = 2 := mul_one 2
  have hnt : Nontrivial {g : G // g ≠ 1} := nontrivial_ne_one_of_not_isCyclic hnc
  have hne0 : (enhancedPowerGraph G).ediam ≠ 0 := SimpleGraph.ediam_ne_zero
  have hne1 : (enhancedPowerGraph G).ediam ≠ 1 := fun h1 ↦
    hnc ((enhancedPowerGraph_eq_top_iff_isCyclic G).mp (SimpleGraph.ediam_eq_one.mp h1))
  have hne_top : (enhancedPowerGraph G).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle
  have hcast : ((enhancedPowerGraph G).diam : ℕ∞) = (enhancedPowerGraph G).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top
  rw [← hcast] at hle hne0 hne1
  have hle' : (enhancedPowerGraph G).diam ≤ 2 := Nat.cast_le.mp hle
  have hne0' : (enhancedPowerGraph G).diam ≠ 0 := by
    intro h0; exact hne0 (by simp [h0])
  have hne1' : (enhancedPowerGraph G).diam ≠ 1 := by
    intro h1; exact hne1 (by simp [h1])
  omega

/-- If `enhancedPowerGraph G` has diameter $2$, then any two vertices $u, v \in G \setminus \{1\}$
are either equal, adjacent, or joined by a path of length $2$ through some common neighbor $w$. -/
theorem eq_or_adj_or_exists_adj_adj_of_diam_eq_two {G : Type*} [Group G]
    (hd : (enhancedPowerGraph G).diam = 2) (u v : {g : G // g ≠ 1}) :
    u = v ∨ (enhancedPowerGraph G).Adj u v ∨
      ∃ w : {g : G // g ≠ 1}, (enhancedPowerGraph G).Adj u w ∧ (enhancedPowerGraph G).Adj w v := by
  have hd_ne_zero : (enhancedPowerGraph G).diam ≠ 0 := by omega
  have hne_top : (enhancedPowerGraph G).ediam ≠ ⊤ :=
    SimpleGraph.ediam_ne_top_of_diam_ne_zero hd_ne_zero
  have hediam : (enhancedPowerGraph G).ediam = 2 := by
    rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top, hd]
    rfl
  have hudist : (enhancedPowerGraph G).edist u v ≤ 2 :=
    hediam ▸ SimpleGraph.edist_le_ediam
  rcases lt_or_eq_of_le hudist with hlt | heq
  · have hnt : (enhancedPowerGraph G).edist u v ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hudist
    have hle1 : (enhancedPowerGraph G).edist u v ≤ 1 := by
      rw [← ENat.natCast_toNat hnt] at hlt ⊢
      norm_cast at hlt ⊢
      omega
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq] at hle1
    exact hle1.symm.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  · obtain ⟨_, _, w, hw⟩ := SimpleGraph.edist_eq_two_iff.mp heq
    rw [SimpleGraph.mem_commonNeighbors] at hw
    exact Or.inr (Or.inr ⟨w, hw.1, hw.2.symm⟩)

/-! ### 4. Prime divisors of $|K(G)|$ and unique central subgroups of order $p$ -/

/-- A finite group $G$ has a unique subgroup $Z$ of prime order $p$ with $Z \le Z(G)$ if and only
if $p \mid |K(G)|$. -/
theorem exists_unique_central_subgroup_card_prime_iff_dvd_card_K {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    (∃ Z : Subgroup G, Nat.card Z = p ∧ Z ≤ Subgroup.center G ∧
      ∀ X : Subgroup G, Nat.card X = p → X = Z) ↔ p ∣ Nat.card (K G) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨Z, hZcard, hZcent, hZuniq⟩
    obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq Z).mp (isCyclic_of_prime_card hZcard)
    have hz_memZ : z ∈ Z := hz ▸ Subgroup.mem_zpowers z
    have hord_z : orderOf z = p := by
      rw [← Nat.card_zpowers, hz, hZcard]
    have hz_K : z ∈ K G := by
      intro g
      by_cases hpg : p ∣ orderOf g
      · have hdvd : p ^ 1 ∣ Nat.card (Subgroup.zpowers g) := by
          rwa [pow_one, Nat.card_zpowers]
        obtain ⟨X, hXcard, hXle⟩ :=
          Sylow.exists_subgroup_card_pow_prime_le hp (Subgroup.zpowers g) hdvd
        rw [pow_one] at hXcard
        have hXZ : X = Z := hZuniq X hXcard
        have hz_g : z ∈ Subgroup.zpowers g := hXle (hXZ ▸ hz_memZ)
        have hle : Subgroup.closure ({z, g} : Set G) ≤ Subgroup.zpowers g := by
          rw [Subgroup.closure_le]
          intro y hy
          rcases Set.mem_insert_iff.mp hy with hyz | hyg
          · rw [hyz]
            exact hz_g
          · rw [Set.mem_singleton_iff.mp hyg]
            exact Subgroup.mem_zpowers g
        exact Subgroup.isCyclic_of_le hle
      · have hcomm : Commute z g :=
          (Subgroup.mem_center_iff.mp (hZcent hz_memZ) g).symm
        have hcomm_sub : ∀ a ∈ Subgroup.zpowers z, ∀ b ∈ Subgroup.zpowers g, Commute a b := by
          intro a ha b hb
          obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
          exact (hcomm.zpow_left i).zpow_right j
        have hcop : (Nat.card (Subgroup.zpowers z)).Coprime (Nat.card (Subgroup.zpowers g)) := by
          rw [Nat.card_zpowers, Nat.card_zpowers, hord_z]
          exact hp.coprime_iff_not_dvd.mpr hpg
        have hsup : IsCyclic ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers g) :=
          Subgroup.isCyclic_sup_of_commute_of_coprime hcomm_sub hcop
        have hle : Subgroup.closure ({z, g} : Set G) ≤ Subgroup.zpowers z ⊔ Subgroup.zpowers g := by
          rw [Subgroup.closure_le]
          intro y hy
          rcases Set.mem_insert_iff.mp hy with hyz | hyg
          · rw [hyz]
            exact Subgroup.mem_sup_left (Subgroup.mem_zpowers z)
          · rw [Set.mem_singleton_iff.mp hyg]
            exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
        exact Subgroup.isCyclic_of_le hle
    have hZK : Z ≤ K G := by
      rw [← hz, Subgroup.zpowers_le]
      exact hz_K
    exact hZcard ▸ Subgroup.card_dvd_of_le hZK
  · intro hdvd
    have hdvd1 : p ^ 1 ∣ Nat.card (K G) := by simpa using hdvd
    obtain ⟨Z, hZcard, hZK⟩ := Sylow.exists_subgroup_card_pow_prime_le hp (K G) hdvd1
    rw [pow_one] at hZcard
    refine ⟨Z, hZcard, hZK.trans (K_le_center G), fun X hXcard ↦ ?_⟩
    obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq Z).mp (isCyclic_of_prime_card hZcard)
    obtain ⟨x, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq X).mp (isCyclic_of_prime_card hXcard)
    have hzK : z ∈ K G := hZK (hz ▸ Subgroup.mem_zpowers z)
    let C := Subgroup.closure ({z, x} : Set G)
    have : IsCyclic C := mem_K_iff.mp hzK x
    have hZC : Z ≤ C := by
      rw [← hz, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert z {x})
    have hXC : X ≤ C := by
      rw [← hx, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem z rfl)
    have hsub_eq : X.subgroupOf C = Z.subgroupOf C := by
      rw [IsCyclic.subgroup_eq_iff_card_eq]
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXC).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZC).toEquiv, hXcard, hZcard]
    have hmap := congrArg (Subgroup.map C.subtype) hsub_eq
    rwa [Subgroup.map_subgroupOf_eq_of_le hXC, Subgroup.map_subgroupOf_eq_of_le hZC] at hmap

/-- Equivalent `ExistsUnique` formulation of the prime-order unique central subgroup criterion:
$G$ has a unique subgroup of order $p$ and every subgroup of order $p$ is central iff
$p \mid |K(G)|$. -/
theorem existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    ((∃! H : Subgroup G, Nat.card H = p) ∧
      ∀ H : Subgroup G, Nat.card H = p → H ≤ Subgroup.center G) ↔ p ∣ Nat.card (K G) := by
  rw [← exists_unique_central_subgroup_card_prime_iff_dvd_card_K hp]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨Z, hZcard, hZuniq⟩, hcent⟩
    exact ⟨Z, hZcard, hcent Z hZcard, fun X hX ↦ hZuniq X hX⟩
  · rintro ⟨Z, hZcard, hZcent, hZuniq⟩
    exact ⟨⟨Z, hZcard, hZuniq⟩, fun H hH ↦ (hZuniq H hH).symm ▸ hZcent⟩

/-! ### 5. Burnside–Isaacs $p$-nilpotency criterion via $p \mid |K(G)|$ -/

private lemma pow_prime_pow_sub_one_dvd {p : ℕ} {k : ℤ} (hk : (p : ℤ) ∣ k - 1) :
    ∀ j : ℕ, (p : ℤ) ^ (j + 1) ∣ k ^ p ^ j - 1
  | 0 => by simpa using hk
  | j + 1 => by
    have ih := pow_prime_pow_sub_one_dvd hk j
    let a : ℤ := k ^ p ^ j
    have hpa : (p : ℤ) ∣ a - 1 := by
      have hp1 : (p : ℤ) ^ 1 ∣ (p : ℤ) ^ (j + 1) := pow_dvd_pow (p : ℤ) (Nat.succ_pos j)
      exact (pow_one (p : ℤ) ▸ hp1).trans ih
    have hsum : (p : ℤ) ∣ ∑ i ∈ Finset.range p, a ^ i := by
      have hdvd_diff : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (a ^ i - 1) :=
        Finset.dvd_sum fun i _ ↦ hpa.trans (sub_one_dvd_pow_sub_one a i)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at hdvd_diff
      have hadd := dvd_add hdvd_diff (dvd_refl (p : ℤ))
      rwa [sub_add_cancel] at hadd
    have hmul : a ^ p - 1 = (a - 1) * ∑ i ∈ Finset.range p, a ^ i := by
      rw [mul_geom_sum a p]
    have hdvd_mul : (p : ℤ) ^ (j + 1) * (p : ℤ) ∣ (a - 1) * ∑ i ∈ Finset.range p, a ^ i :=
      mul_dvd_mul ih hsum
    change (p : ℤ) ^ (j + 2) ∣ k ^ p ^ (j + 1) - 1
    rw [pow_succ p j, pow_mul, pow_succ (p : ℤ) (j + 1)]
    have ha_pow : (k ^ p ^ j) ^ p - 1 = a ^ p - 1 := rfl
    rw [ha_pow, hmul]
    exact hdvd_mul

private lemma mulAut_pow_apply_of_forall_zpow {A : Type*} [Group A] (σ : MulAut A) (k : ℤ)
    (hσ : ∀ x : A, σ x = x ^ k) : ∀ (r : ℕ) (x : A), (σ ^ r) x = x ^ (k ^ r)
  | 0, x => by simp
  | r + 1, x => by
    rw [pow_succ, MulAut.mul_apply, mulAut_pow_apply_of_forall_zpow σ k hσ r (σ x), hσ x,
      ← zpow_mul, mul_comm k (k ^ r), ← pow_succ]

/-- If $G$ is a finite group, $p \mid |K(G)|$, and a Sylow $p$-subgroup of $G$ is cyclic, then $G$
is $p$-nilpotent. -/
theorem isPNilpotent_of_prime_dvd_card_K_of_isCyclic_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card (K G)) (P : Sylow p G) (hcyc : IsCyclic P) :
    Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Z, hZcard, hZcent, hZuniq⟩ :=
    (exists_unique_central_subgroup_card_prime_iff_dvd_card_K hp).mpr hdvd
  have hp_dvd_G : p ∣ Nat.card G := hdvd.trans (Subgroup.card_subgroup_dvd_card (K G))
  have hp_dvd_P : p ∣ Nat.card P := P.dvd_card_of_dvd_card hp_dvd_G
  obtain ⟨m, hm_card⟩ := P.isPGroup.exists_card_eq
  have hm_pos : 0 < m := by
    rw [hm_card] at hp_dvd_P
    exact Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, pow_zero] at hp_dvd_P
      exact hp.not_dvd_one hp_dvd_P
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
  have hord_g : orderOf g = p ^ m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hm_card]
  let z₀ : P := g ^ p ^ (m - 1)
  have hord_z₀ : orderOf z₀ = p := by
    have hdvd_pow : p ^ (m - 1) ∣ p ^ m := pow_dvd_pow p (Nat.sub_le m 1)
    rw [orderOf_pow, hord_g, Nat.gcd_eq_right hdvd_pow]
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
    exact Nat.mul_div_cancel_left p (pow_pos hp.pos (m - 1))
  have hXcard : Nat.card (Subgroup.zpowers (z₀ : G)) = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hord_z₀]
  have hz₀_mem_Z : (z₀ : G) ∈ Z := by
    rw [← hZuniq (Subgroup.zpowers (z₀ : G)) hXcard]
    exact Subgroup.mem_zpowers (z₀ : G)
  have hz₀_center : (z₀ : G) ∈ Subgroup.center G := hZcent hz₀_mem_Z
  have hNC : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    intro n hn
    let σ : MulAut P := (P : Subgroup G).normalizerMonoidHom ⟨n, hn⟩
    obtain ⟨k, hσk⟩ := MonoidHom.map_cyclic σ.toMonoidHom
    have hσ_z₀ : σ z₀ = z₀ := by
      apply Subtype.ext
      change n * (z₀ : G) * n⁻¹ = (z₀ : G)
      rw [Subgroup.mem_center_iff.mp hz₀_center n, mul_inv_cancel_right]
    have hpow_eq : g ^ ((p ^ (m - 1) : ℤ) * k) = g ^ ((p ^ (m - 1) : ℤ) * 1) := by
      have h1 : σ z₀ = g ^ ((p ^ (m - 1) : ℤ) * k) := by
        change σ.toMonoidHom z₀ = _
        rw [hσk z₀]
        dsimp only [z₀]
        rw [← zpow_natCast, ← zpow_mul]
        push_cast
        rfl
      have h2 : z₀ = g ^ ((p ^ (m - 1) : ℤ) * 1) := by
        dsimp only [z₀]
        rw [mul_one, ← zpow_natCast]
        push_cast
        rfl
      exact h1.symm.trans (hσ_z₀.trans h2)
    have hdvd_ord : ((orderOf g : ℕ) : ℤ) ∣ (p ^ (m - 1) : ℤ) * (k - 1) := by
      rw [orderOf_dvd_iff_zpow_eq_one, mul_sub, mul_one, zpow_sub, hpow_eq,
        mul_one, mul_inv_cancel]
    have hdvd_pm : ((p ^ m : ℕ) : ℤ) ∣ (p ^ (m - 1) : ℤ) * (k - 1) := hord_g ▸ hdvd_ord
    have hk_dvd : (p : ℤ) ∣ k - 1 := by
      have hm_eq : ((p ^ m : ℕ) : ℤ) = (p ^ (m - 1) : ℤ) * (p : ℤ) := by
        push_cast
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      rw [hm_eq] at hdvd_pm
      exact (mul_dvd_mul_iff_left
        (pow_ne_zero (m - 1) (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hdvd_pm
    have hpow_dvd : ((orderOf g : ℕ) : ℤ) ∣ k ^ p ^ (m - 1) - 1 := by
      rw [hord_g]
      have hd := pow_prime_pow_sub_one_dvd hk_dvd (m - 1)
      rwa [Nat.sub_add_cancel hm_pos] at hd
    have hσ_pow_g : (σ ^ p ^ (m - 1)) g = g := by
      rw [mulAut_pow_apply_of_forall_zpow σ k hσk (p ^ (m - 1)) g]
      have hz := orderOf_dvd_sub_iff_zpow_eq_zpow.mp hpow_dvd
      rwa [zpow_one] at hz
    have hσ_pow_one : σ ^ p ^ (m - 1) = 1 := by
      ext x
      obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [map_zpow, hσ_pow_g, MulAut.one_apply]
    have hord_dvd : orderOf σ ∣ p ^ (m - 1) := orderOf_dvd_of_pow_eq_one hσ_pow_one
    have hndvd_ord : ¬ p ∣ orderOf σ := by
      let φ := (P : Subgroup G).normalizerMonoidHom
      have hord_range : orderOf σ ∣ Nat.card φ.range := by
        have hmem : σ ∈ φ.range := ⟨⟨n, hn⟩, rfl⟩
        simpa [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨σ, hmem⟩ : φ.range)
      have hP_le_ker : (P : Subgroup G).subgroupOf (Subgroup.normalizer (P : Set G)) ≤ φ.ker := by
        intro x hx
        rw [Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
        intro a ha
        have hxa : Commute (⟨(x : G), Subgroup.mem_subgroupOf.mp hx⟩ : P) ⟨a, ha⟩ :=
          IsCyclic.isMulCommutative.is_comm.comm _ _
        exact congrArg Subtype.val hxa.symm
      have hidx_dvd : φ.ker.index ∣ (P : Subgroup G).index := by
        refine (Subgroup.index_dvd_of_le hP_le_ker).trans ?_
        exact Subgroup.relIndex_dvd_index_of_le Subgroup.le_normalizer
      rw [Subgroup.index_ker] at hidx_dvd
      exact fun h ↦ P.not_dvd_index (h.trans (hord_range.trans hidx_dvd))
    have hcop : (orderOf σ).Coprime (p ^ (m - 1)) :=
      (hp.coprime_iff_not_dvd.mpr hndvd_ord).symm.pow_right (m - 1)
    have hσ1 : σ = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hord_dvd)
    have hker : (⟨n, hn⟩ : Subgroup.normalizer (P : Set G)) ∈
        (P : Subgroup G).normalizerMonoidHom.ker := hσ1
    rw [Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at hker
    exact hker
  let N := (MonoidHom.transferSylow P hNC).ker
  have hcomp : N.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNC
  have hndvd : ¬ p ∣ Nat.card N := MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hN_pi : IsPiGroup ({p}ᶜ : Set ℕ) N :=
    isPiGroup_iff_prime_dvd_card.mpr fun q _ hqN hqp ↦
      hndvd (by rwa [Set.mem_singleton_iff.mp hqp] at hqN)
  obtain ⟨hN_eq, hN_p⟩ := Group.eq_piCore_of_normal_of_isComplement'_sylow hp hN_pi hcomp
  exact Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hN_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hN_eq))

end Papers.arxiv_2402_06157
