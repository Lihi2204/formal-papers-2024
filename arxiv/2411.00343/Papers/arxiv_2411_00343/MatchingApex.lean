module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Distel, Kevin Hendrey, Nikolai Karol,
   David R. Wood, Jung Hon Yip, "Treewidth 2 in the Planar Graph Product Structure Theorem",
   arXiv:2411.00343 (arXiv:2411.00343v3), https://arxiv.org/abs/2411.00343v3, DOI:
   https://doi.org/10.46298/dmtcs.14785. Original paper copyright (c) 2025 Marc Distel, Kevin
   Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Matching Contractions, Cone Strong Products, and Apex-Forests

This module establishes the structural graph-theoretic foundations for the upper-bound proofs in
`arXiv:2411.00343v3`:

1. **Finite topological-to-Wagner planarity bridge and minor closure**: finite topologically
   planar graphs coincide with finite Wagner-planar graphs, yielding minor closure of
   `SimpleGraph.IsTopologicallyPlanar` on finite vertex types under standard Lean axioms.
2. **Cone graphs $G^+$ (`SimpleGraph.coneGraph`) and strong-product containment**: dominance of
   the apex vertex `none`, induced-subgraph recovery of `G`, and containment of $G^+$ inside
   $G[V_1]^+ \boxtimes G[V_2]^+$ for any binary vertex-partition $\{V_1, V_2\}$ of $G$.
3. **Matching contractions $G / M$**: the equivalence relation identifying matched endpoints of a
   matching $M$, the contracted graph $G / M$, minor containment of $G / M$ in $G$, strong-product
   containment $G \subsetsim (G / M) \boxtimes K_2$, binary partition compatibility for disjoint
   matchings, and the apex-edge contraction embedding
   $G / (M' \cup \{ab\}) \subsetsim (G' / M')^+$.
4. **$k$-apex graphs and apex-forests**: definitions and basic API for `IsKApex` and
   `IsApexForest`, showing that cones over forests are apex-forests and every finite apex-forest
   has treewidth at most `2`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 1 (`\label{Treewidth}`, `main.tex:155-168`) and Section 2 (`\label{Proofs}`,
  `main.tex:169-226`):
  - `isTopologicallyPlanar_iff_isWagnerPlanar`, `isTopologicallyPlanar_of_isMinor`.
  - `\label{JoinTreewidth}` (Lemma 3, `main.tex:174-181`): `isUniversal_coneGraph_none`,
    `coneGraph_induce_some_iso`, `coneGraph_contained_strongProd`.
  - Matching contractions (`main.tex:195-224`): `matchingSetoid`, `contractMatching`,
    `isConnectedSetoid_matchingSetoid`, `isMinor_contractMatching`,
    `contained_contractMatching_strongProd_completeGraph_two`,
    `exists_contractMatching_partition`, `exists_contractMatching_contained_coneGraph_of_adj`.
  - $k$-apex graphs and apex-forests (`main.tex:214`): `IsKApex`, `IsApexForest`,
    `coneGraph_isApexForest_of_isAcyclic`, `IsApexForest.treewidth_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_00343

open SimpleGraph

/-! ### Planarity and Acyclicity Minor Bridges -/

/-- On finite vertex types, topological planarity coincides with Wagner planarity (excluding
$K_5$ and $K_{3,3}$ minors). -/
theorem isTopologicallyPlanar_iff_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsTopologicallyPlanar ↔ G.IsWagnerPlanar :=
  ⟨fun hG ↦ hG.isWagnerPlanar, fun hG ↦
    ((isWagnerPlanar_iff_isKuratowskiPlanar G).mp hG).isStraightLinePlanar.isTopologicallyPlanar⟩

/-- Finite topological planarity is closed under taking finite minors. -/
theorem isTopologicallyPlanar_of_isMinor {V W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} (hHG : IsMinor H G)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar :=
  isTopologicallyPlanar_iff_isWagnerPlanar.mpr
    ((isTopologicallyPlanar_iff_isWagnerPlanar.mp hG).of_isMinor hHG)

/-- Acyclicity is closed under graph minors. -/
theorem isAcyclic_of_isMinor {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsMinor H G) (hG : G.IsAcyclic) : H.IsAcyclic :=
  isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun h3 ↦
    isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG (h3.trans hHG)

/-- Acyclicity is closed under subgraph containment `⊑`. -/
theorem isAcyclic_of_isContained {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : H ⊑ G) (hG : G.IsAcyclic) : H.IsAcyclic :=
  isAcyclic_of_isMinor hHG.isMinor hG

/-- Graph isomorphisms preserve acyclicity. -/
theorem isAcyclic_iff_of_iso {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : H.IsAcyclic ↔ G.IsAcyclic :=
  ⟨isAcyclic_of_isContained ⟨e.symm.toCopy⟩, isAcyclic_of_isContained ⟨e.toCopy⟩⟩

/-! ### Cone Graphs $G^+$ and Binary Vertex-Partition Strong Products -/

/-- The added apex vertex `none` is universal (dominant) in `coneGraph G`. -/
theorem isUniversal_coneGraph_none {V : Type*} (G : SimpleGraph V) :
    (coneGraph G).IsUniversal none := by
  rintro (_ | x) hw
  · exact (hw rfl).elim
  · exact coneGraph_adj_none_some G x

/-- Deleting the apex vertex `none` from `coneGraph G` recovers an induced copy isomorphic to
`G`. -/
def coneGraph_induce_some_iso {V : Type*} (G : SimpleGraph V) :
    (coneGraph G).induce ({none}ᶜ : Set (Option V)) ≃g G where
  toFun u := match u with
    | ⟨some x, _⟩ => x
    | ⟨none, h⟩ => False.elim (h (Set.mem_singleton none))
  invFun x := ⟨some x, fun h ↦ nomatch Set.mem_singleton_iff.mp h⟩
  left_inv := fun ⟨o, h⟩ ↦ by cases o with
    | none => exact False.elim (h (Set.mem_singleton none))
    | some _ => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩
    · exact False.elim (hx (Set.mem_singleton none))
    · exact False.elim (hx (Set.mem_singleton none))
    · exact False.elim (hy (Set.mem_singleton none))
    · exact (coneGraph_adj_some_some G x y).symm

/-- Definitional characterization of `coneGraph_induce_some_iso` on `some x`. -/
theorem coneGraph_induce_some_iso_def {V : Type*} (G : SimpleGraph V) (x : V)
    (hx : some x ∈ ({none}ᶜ : Set (Option V))) :
    coneGraph_induce_some_iso G ⟨some x, hx⟩ = x := by rfl

/-- Evaluation of `coneGraph_induce_some_iso` on a non-apex vertex `some x`. -/
@[simp, grind =]
theorem coneGraph_induce_some_iso_apply_some {V : Type*} (G : SimpleGraph V) (x : V)
    (hx : some x ∈ ({none}ᶜ : Set (Option V))) :
    coneGraph_induce_some_iso G ⟨some x, hx⟩ = x := by rfl

/-- Evaluation of the inverse of `coneGraph_induce_some_iso` at `x : V`. -/
@[simp, grind =]
theorem coneGraph_induce_some_iso_symm_apply {V : Type*} (G : SimpleGraph V) (x : V) :
    ((coneGraph_induce_some_iso G).symm x : Option V) = some x := by rfl

/-- Subgraph containment is preserved under taking cone graphs. -/
theorem coneGraph_isContained_of_isContained {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hHG : H ⊑ G) : coneGraph H ⊑ coneGraph G := by
  obtain ⟨f⟩ := hHG
  refine ⟨⟨⟨Option.map f, ?_⟩, Option.map_injective f.injective⟩⟩
  rintro (_ | u) (_ | v) hadj
  · exact (coneGraph_adj_none_none H hadj).elim
  · exact coneGraph_adj_none_some G (f v)
  · exact coneGraph_adj_some_none G (f u)
  · exact (coneGraph_adj_some_some G _ _).mpr
      (f.toHom.map_adj ((coneGraph_adj_some_some H u v).mp hadj))

/-- For any simple graph `G` and any binary partition `(V₁, V₂)` of its vertex set, the cone
graph `coneGraph G` is contained in the strong product
`coneGraph (G.induce V₁) ⊠ coneGraph (G.induce V₂)`. -/
theorem coneGraph_contained_strongProd {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V)
    (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Set.univ) :
    coneGraph G ⊑ coneGraph (G.induce V₁) ⊠ coneGraph (G.induce V₂) := by
  classical
  have hmem : ∀ u : V, u ∈ V₁ ∨ u ∈ V₂ := fun u ↦
    Set.mem_union u V₁ V₂ |>.mp (hcov.symm ▸ Set.mem_univ u)
  let φ : Option V → Option ↥V₁ × Option ↥V₂ := fun
    | none => (none, none)
    | some u => if hu₁ : u ∈ V₁ then (some ⟨u, hu₁⟩, none)
        else (none, some ⟨u, (hmem u).resolve_left hu₁⟩)
  have hφ₁ : ∀ {u : V} (hu : u ∈ V₁), φ (some u) = (some ⟨u, hu⟩, none) := fun hu ↦ by
    simp [φ, hu]
  have hφ₂ : ∀ {w : V} (hw : w ∈ V₂), φ (some w) = (none, some ⟨w, hw⟩) := fun hw ↦ by
    have hnw₁ : _ ∉ V₁ := Set.disjoint_right.mp hdisj hw
    simp [φ, hnw₁]
  have hφ_inj : Function.Injective φ := by
    rintro (_ | u) (_ | w) heq
    · rfl
    · rcases hmem w with hw | hw
      · exact False.elim (Option.some_ne_none _
          (congrArg Prod.fst ((hφ₁ hw).symm.trans heq.symm)))
      · exact False.elim (Option.some_ne_none _
          (congrArg Prod.snd ((hφ₂ hw).symm.trans heq.symm)))
    · rcases hmem u with hu | hu
      · exact False.elim (Option.some_ne_none _ (congrArg Prod.fst ((hφ₁ hu).symm.trans heq)))
      · exact False.elim (Option.some_ne_none _ (congrArg Prod.snd ((hφ₂ hu).symm.trans heq)))
    · rcases hmem u with hu | hu <;> rcases hmem w with hw | hw
      · rw [hφ₁ hu, hφ₁ hw] at heq
        exact congrArg Option.some
          (congrArg Subtype.val (Option.some.inj (congrArg Prod.fst heq)))
      · rw [hφ₁ hu, hφ₂ hw] at heq
        exact False.elim (Option.some_ne_none _ (congrArg Prod.fst heq))
      · rw [hφ₂ hu, hφ₁ hw] at heq
        exact False.elim (Option.some_ne_none _ (congrArg Prod.fst heq).symm)
      · rw [hφ₂ hu, hφ₂ hw] at heq
        exact congrArg Option.some
          (congrArg Subtype.val (Option.some.inj (congrArg Prod.snd heq)))
  have hnone₁ : ∀ z : Option ↥V₁, none = z ∨ (coneGraph (G.induce V₁)).Adj none z := fun
    | none => Or.inl rfl
    | some a => Or.inr (coneGraph_adj_none_some _ a)
  have hnone₂ : ∀ z : Option ↥V₂, none = z ∨ (coneGraph (G.induce V₂)).Adj none z := fun
    | none => Or.inl rfl
    | some a => Or.inr (coneGraph_adj_none_some _ a)
  refine ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩
  rintro (_ | u) (_ | w) hadj
  · exact (coneGraph_adj_none_none G hadj).elim
  · exact strongProd_adj.mpr ⟨hφ_inj.ne (Option.some_ne_none w).symm,
      hnone₁ (φ (some w)).1, hnone₂ (φ (some w)).2⟩
  · exact strongProd_adj.mpr ⟨hφ_inj.ne (Option.some_ne_none u),
      (hnone₁ (φ (some u)).1).imp Eq.symm (coneGraph _).adj_symm,
      (hnone₂ (φ (some u)).2).imp Eq.symm (coneGraph _).adj_symm⟩
  · have huw : G.Adj u w := (coneGraph_adj_some_some G u w).mp hadj
    refine strongProd_adj.mpr ⟨hφ_inj.ne (Option.some_inj.not.mpr (G.ne_of_adj huw)), ?_⟩
    rcases hmem u with hu | hu <;> rcases hmem w with hw | hw
    · rw [hφ₁ hu, hφ₁ hw]
      exact ⟨Or.inr ((coneGraph_adj_some_some _ _ _).mpr huw), Or.inl rfl⟩
    · rw [hφ₁ hu, hφ₂ hw]
      exact ⟨Or.inr (coneGraph_adj_some_none _ _), Or.inr (coneGraph_adj_none_some _ _)⟩
    · rw [hφ₂ hu, hφ₁ hw]
      exact ⟨Or.inr (coneGraph_adj_none_some _ _), Or.inr (coneGraph_adj_some_none _ _)⟩
    · rw [hφ₂ hu, hφ₂ hw]
      exact ⟨Or.inl rfl, Or.inr ((coneGraph_adj_some_some _ _ _).mpr huw)⟩

/-! ### Matching Contractions $G / M$ and Strong-Product Containment -/

/-- The equivalence relation on `V` generated by a matching `M`, identifying `x` and `y` when
`x = y` or `M.Adj x y`. -/
def matchingSetoid {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) : Setoid V where
  r x y := x = y ∨ M.Adj x y
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr h.symm
      trans := fun hxy hyz ↦ by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inl (hM.eq_of_adj_left hxy.symm hyz) }

/-- Definitional expansion of the relation underlying `matchingSetoid`. -/
theorem matchingSetoid_def {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) (x y : V) :
    (matchingSetoid M hM).r x y = (x = y ∨ M.Adj x y) := by rfl

/-- Characterization of the relation in `matchingSetoid M hM`. -/
@[simp]
lemma matchingSetoid_rel_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {hM : M.IsMatching} {x y : V} :
    (matchingSetoid M hM).r x y ↔ x = y ∨ M.Adj x y := Iff.rfl

/-- Two vertices represent the same class in `Quotient (matchingSetoid M hM)` if and only if they
are equal or matched by `M`. -/
@[simp]
lemma matchingQuotient_mk_eq_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {hM : M.IsMatching} {x y : V} :
    Quotient.mk (matchingSetoid M hM) x = Quotient.mk (matchingSetoid M hM) y ↔
      x = y ∨ M.Adj x y := Quotient.eq

/-- The simple graph $G / M$ obtained from `G` by contracting every edge of the matching `M`. -/
def contractMatching {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching) :
    SimpleGraph (Quotient (matchingSetoid M hM)) :=
  G.quotientGraph (matchingSetoid M hM)

/-- Definitional expansion of `contractMatching` in terms of `SimpleGraph.quotientGraph`. -/
theorem contractMatching_def {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) :
    contractMatching G M hM = G.quotientGraph (matchingSetoid M hM) := by rfl

/-- Adjacency characterization in `contractMatching G M hM`. -/
@[simp, grind =]
theorem contractMatching_adj_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {hM : M.IsMatching} {c₁ c₂ : Quotient (matchingSetoid M hM)} :
    (contractMatching G M hM).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧
        Quotient.mk (matchingSetoid M hM) x = c₁ ∧
        Quotient.mk (matchingSetoid M hM) y = c₂ := Iff.rfl

/-- Explicit adjacency characterization for quotient classes `⟦u⟧` and `⟦v⟧` in
`contractMatching G M hM`. -/
theorem contractMatching_adj_mk_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {hM : M.IsMatching} {u v : V} :
    (contractMatching G M hM).Adj
        (Quotient.mk (matchingSetoid M hM) u) (Quotient.mk (matchingSetoid M hM) v) ↔
      u ≠ v ∧ ¬ M.Adj u v ∧
        ∃ x y : V, G.Adj x y ∧ (x = u ∨ M.Adj x u) ∧ (y = v ∨ M.Adj y v) := by
  rw [contractMatching_adj_iff, ne_eq, matchingQuotient_mk_eq_iff, not_or]
  simp only [matchingQuotient_mk_eq_iff, and_assoc]

/-- Every equivalence class of `matchingSetoid M hM` induces a connected subgraph of `G`. -/
theorem isConnectedSetoid_matchingSetoid {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) : G.IsConnectedSetoid (matchingSetoid M hM) := by
  rw [isConnectedSetoid_iff]
  intro v
  let S : Set V := {x | (matchingSetoid M hM).r x v}
  have hv : v ∈ S := Or.inl rfl
  have hreach : ∀ x (hx : x ∈ S), (G.induce S).Reachable ⟨x, hx⟩ ⟨v, hv⟩ := by
    rintro x (rfl | hxv)
    · exact Reachable.refl _
    · exact Adj.reachable (M.adj_sub hxv)
  have : Nonempty ↥S := ⟨⟨v, hv⟩⟩
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach x hx).trans (hreach y hy).symm⟩

/-- Contracting a matching `M` in `G` produces a minor of `G`. -/
theorem isMinor_contractMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) : IsMinor (contractMatching G M hM) G := by
  rw [contractMatching_def]
  exact (isConnectedSetoid_matchingSetoid M hM).isMinor_quotientGraph

/-- On finite vertex types, contracting a matching preserves topological planarity. -/
theorem isTopologicallyPlanar_contractMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) (hG : G.IsTopologicallyPlanar) :
    (contractMatching G M hM).IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_isMinor (isMinor_contractMatching M hM) hG

/-- For any matching `M` in `G`, `G` is contained in `(G / M) ⊠ K_2`. -/
theorem contained_contractMatching_strongProd_completeGraph_two {V : Type*}
    (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching) :
    G ⊑ contractMatching G M hM ⊠ completeGraph (Fin 2) := by
  classical
  let s := matchingSetoid M hM
  let π : V → Quotient s := Quotient.mk s
  let side : V → Fin 2 := fun x ↦ if x = Quotient.out (π x) then 0 else 1
  let f : V → Quotient s × Fin 2 := fun x ↦ (π x, side x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hπ : π x = π y := congrArg Prod.fst hxy
    have hside : side x = side y := congrArg Prod.snd hxy
    have hout_eq : Quotient.out (π x) = Quotient.out (π y) := congrArg Quotient.out hπ
    dsimp only [side] at hside
    by_cases hx : x = Quotient.out (π x) <;> by_cases hy : y = Quotient.out (π y)
    · exact hx.trans (hout_eq.trans hy.symm)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy] at hside
      exact nomatch hside
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h] at hside
      exact nomatch hside
    · have hxr : π x = π (Quotient.out (π x)) := (Quotient.out_eq (π x)).symm
      have hyr : π y = π (Quotient.out (π x)) := hπ.symm.trans hxr
      have hMx : M.Adj x (Quotient.out (π x)) :=
        (matchingQuotient_mk_eq_iff.mp hxr).resolve_left hx
      have hMy : M.Adj y (Quotient.out (π x)) :=
        (matchingQuotient_mk_eq_iff.mp hyr).resolve_left (hout_eq ▸ hy)
      exact hM.eq_of_adj_right hMx hMy
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hadj
  refine strongProd_adj.mpr ⟨fun h ↦ G.ne_of_adj hadj (hf_inj h), ?_, eq_or_ne (side x) (side y)⟩
  by_cases hπ : π x = π y
  · exact Or.inl hπ
  · exact Or.inr (contractMatching_adj_iff.mpr ⟨hπ, x, y, hadj, rfl, rfl⟩)

/-- Helper isomorphism identifying the subgraph of `contractMatching G M hM` induced by the
quotient image of an `M`-saturated vertex subset `U` with
`contractMatching (G.induce U) M' hM'`. -/
private noncomputable def contractMatchingInduceIso {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {U : Set V}
    (hsat : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ U → y ∈ U)
    {M' : (G.induce U).Subgraph} (hM' : M'.IsMatching)
    (hadj_iff : ∀ a b : U, M'.Adj a b ↔ M.Adj a.1 b.1) :
    (contractMatching G M hM).induce (Quotient.mk (matchingSetoid M hM) '' U) ≃g
      contractMatching (G.induce U) M' hM' := by
  classical
  let s := matchingSetoid M hM
  let s' := matchingSetoid M' hM'
  let W : Set (Quotient s) := Quotient.mk s '' U
  have hrel : ∀ a b : U, s'.r a b ↔ s.r a.1 b.1 := fun a b ↦ by
    simp only [matchingSetoid_rel_iff, Subtype.ext_iff, hadj_iff]
  let ψ : Quotient s' → ↥W :=
    Quotient.lift (fun a : U ↦ ⟨Quotient.mk s a.1, ⟨a.1, a.2, rfl⟩⟩) fun a b hab ↦
      Subtype.ext (Quotient.sound ((hrel a b).mp hab))
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    exact Quotient.sound ((hrel a b).mpr (Quotient.exact (congrArg Subtype.val hq)))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨Quotient.mk s' ⟨x, hx⟩, rfl⟩
  let e : Quotient s' ≃ ↥W := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  refine { toEquiv := e.symm, map_rel_iff' := ?_ }
  intro w₁ w₂
  obtain ⟨q₁, rfl⟩ := e.surjective w₁
  obtain ⟨q₂, rfl⟩ := e.surjective w₂
  simp only [Equiv.symm_apply_apply]
  induction q₁ using Quotient.inductionOn with | h a =>
  induction q₂ using Quotient.inductionOn with | h b =>
  change (contractMatching (G.induce U) M' hM').Adj (Quotient.mk s' a) (Quotient.mk s' b) ↔
    (contractMatching G M hM).Adj (Quotient.mk s a.1) (Quotient.mk s b.1)
  rw [contractMatching_adj_mk_iff, contractMatching_adj_mk_iff]
  simp only [ne_eq, Subtype.ext_iff, hadj_iff, induce_adj]
  refine ⟨fun ⟨hne, hnM, ⟨x, _⟩, ⟨y, _⟩, hxy, hxa, hyb⟩ ↦ ⟨hne, hnM, x, y, hxy, hxa, hyb⟩,
    fun ⟨hne, hnM, x, y, hxy, hxa, hyb⟩ ↦ ⟨hne, hnM, ?_⟩⟩
  have hxU : x ∈ U := hxa.elim (fun h ↦ h ▸ a.2) (fun h ↦ hsat h.symm a.2)
  have hyU : y ∈ U := hyb.elim (fun h ↦ h ▸ b.2) (fun h ↦ hsat h.symm b.2)
  exact ⟨⟨x, hxU⟩, ⟨y, hyU⟩, hxy, hxa, hyb⟩

/-- Disjoint matchings `M₁` on `G[V₁]` and `M₂` on `G[V₂]` across a binary vertex-partition
`(V₁, V₂)` of `G` combine into a matching `M` of `G` whose contraction `G / M` admits a binary
vertex-partition `(W₁, W₂)` inducing copies isomorphic to `G[V₁] / M₁` and `G[V₂] / M₂`. -/
theorem exists_contractMatching_partition {V : Type*} (G : SimpleGraph V) (V₁ V₂ : Set V)
    (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Set.univ)
    (M₁ : (G.induce V₁).Subgraph) (hM₁ : M₁.IsMatching)
    (M₂ : (G.induce V₂).Subgraph) (hM₂ : M₂.IsMatching) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching)
      (W₁ W₂ : Set (Quotient (matchingSetoid M hM))),
      Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = Set.univ ∧
        Nonempty ((contractMatching G M hM).induce W₁ ≃g
          contractMatching (G.induce V₁) M₁ hM₁) ∧
        Nonempty ((contractMatching G M hM).induce W₂ ≃g
          contractMatching (G.induce V₂) M₂ hM₂) := by
  let L₁ : G.Subgraph := M₁.map (Embedding.induce V₁).toHom
  let L₂ : G.Subgraph := M₂.map (Embedding.induce V₂).toHom
  have hL₁_verts : L₁.verts ⊆ V₁ := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have hL₂_verts : L₂.verts ⊆ V₂ := by rintro _ ⟨a, _, rfl⟩; exact a.2
  have hsup_disj : Disjoint L₁.support L₂.support :=
    hdisj.mono (L₁.support_subset_verts.trans hL₁_verts)
      (L₂.support_subset_verts.trans hL₂_verts)
  let M : G.Subgraph := L₁ ⊔ L₂
  have hM : M.IsMatching :=
    (hM₁.map _ Subtype.val_injective).sup (hM₂.map _ Subtype.val_injective) hsup_disj
  let s := matchingSetoid M hM
  have hsat₁ : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ V₁ → y ∈ V₁ := by
    rintro x y (⟨a, b, _, rfl, rfl⟩ | ⟨a, b, _, rfl, rfl⟩) hx₁
    · exact b.2
    · exact False.elim (Set.disjoint_left.mp hdisj hx₁ a.2)
  have hsat₂ : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ V₂ → y ∈ V₂ := by
    rintro x y (⟨a, b, _, rfl, rfl⟩ | ⟨a, b, _, rfl, rfl⟩) hx₂
    · exact False.elim (Set.disjoint_left.mp hdisj a.2 hx₂)
    · exact b.2
  have hadj₁ : ∀ a b : V₁, M₁.Adj a b ↔ M.Adj a.1 b.1 := fun a b ↦ by
    refine ⟨fun h ↦ Or.inl ⟨a, b, h, rfl, rfl⟩, ?_⟩
    rintro (⟨a', b', hab, ha, hb⟩ | ⟨a', _, _, ha, _⟩)
    · rwa [Subtype.ext ha, Subtype.ext hb] at hab
    · exact False.elim (Set.disjoint_left.mp hdisj a.2 (ha ▸ a'.2))
  have hadj₂ : ∀ a b : V₂, M₂.Adj a b ↔ M.Adj a.1 b.1 := fun a b ↦ by
    refine ⟨fun h ↦ Or.inr ⟨a, b, h, rfl, rfl⟩, ?_⟩
    rintro (⟨a', _, _, ha, _⟩ | ⟨a', b', hab, ha, hb⟩)
    · exact False.elim (Set.disjoint_left.mp hdisj (ha ▸ a'.2) a.2)
    · rwa [Subtype.ext ha, Subtype.ext hb] at hab
  refine ⟨M, hM, Quotient.mk s '' V₁, Quotient.mk s '' V₂, ?_, ?_,
    ⟨contractMatchingInduceIso hM hsat₁ hM₁ hadj₁⟩,
    ⟨contractMatchingInduceIso hM hsat₂ hM₂ hadj₂⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx₁, rfl⟩ ⟨y, hy₂, hyx⟩
    have hrel : x = y ∨ M.Adj x y := matchingQuotient_mk_eq_iff.mp hyx.symm
    exact Set.disjoint_left.mp hdisj
      (hrel.elim (fun h ↦ h ▸ hx₁) (fun h ↦ hsat₁ h hx₁)) hy₂
  · ext c
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    induction c using Quotient.inductionOn with | h x =>
    exact (hcov.symm ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂).imp
      (fun hx₁ ↦ ⟨x, hx₁, rfl⟩) (fun hx₂ ↦ ⟨x, hx₂, rfl⟩)

/-- Specialization of `exists_contractMatching_partition` when both induced contractions are
forests (`IsAcyclic`). -/
theorem exists_contractMatching_partition_isAcyclic {V : Type*} (G : SimpleGraph V)
    (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Set.univ)
    (M₁ : (G.induce V₁).Subgraph) (hM₁ : M₁.IsMatching)
    (hF₁ : (contractMatching (G.induce V₁) M₁ hM₁).IsAcyclic)
    (M₂ : (G.induce V₂).Subgraph) (hM₂ : M₂.IsMatching)
    (hF₂ : (contractMatching (G.induce V₂) M₂ hM₂).IsAcyclic) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching)
      (W₁ W₂ : Set (Quotient (matchingSetoid M hM))),
      Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = Set.univ ∧
        ((contractMatching G M hM).induce W₁).IsAcyclic ∧
        ((contractMatching G M hM).induce W₂).IsAcyclic := by
  obtain ⟨M, hM, W₁, W₂, hWdisj, hWcov, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    exists_contractMatching_partition G V₁ V₂ hdisj hcov M₁ hM₁ M₂ hM₂
  exact ⟨M, hM, W₁, W₂, hWdisj, hWcov,
    (isAcyclic_iff_of_iso e₁).mpr hF₁, (isAcyclic_iff_of_iso e₂).mpr hF₂⟩

/-- Adding an edge `ab` of `G` to a matching `M'` of $G' := G - \{a, b\}$ produces a matching `M`
of `G` such that $G / M \subsetsim (G' / M')^+$. -/
theorem exists_contractMatching_contained_coneGraph_of_adj {V : Type*} {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b)
    (M' : (G.induce ({a, b}ᶜ : Set V)).Subgraph) (hM' : M'.IsMatching) :
    ∃ (M : G.Subgraph) (hM : M.IsMatching),
      contractMatching G M hM ⊑
        coneGraph (contractMatching (G.induce ({a, b}ᶜ : Set V)) M' hM') := by
  classical
  let U : Set V := ({a, b}ᶜ : Set V)
  let Lab : G.Subgraph := G.subgraphOfAdj hab
  let L' : G.Subgraph := M'.map (Embedding.induce U).toHom
  have hLab_verts : Lab.verts = ({a, b} : Set V) := by simp [Lab]
  have hL'_verts : L'.verts ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hsup_disj : Disjoint Lab.support L'.support :=
    disjoint_compl_right.mono (Lab.support_subset_verts.trans hLab_verts.le)
      (L'.support_subset_verts.trans hL'_verts)
  let M : G.Subgraph := Lab ⊔ L'
  have hM : M.IsMatching :=
    (Subgraph.IsMatching.subgraphOfAdj hab).sup (hM'.map _ Subtype.val_injective) hsup_disj
  have hMab : M.Adj a b := Or.inl (by simp [Lab])
  have hsat : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ U → y ∈ U := by
    rintro x y (hxy | ⟨u, v, _, rfl, rfl⟩) hxU
    · exact False.elim (hxU (hLab_verts ▸ Lab.edge_vert hxy))
    · exact v.2
  have hadj_iff : ∀ u v : U, M'.Adj u v ↔ M.Adj u.1 v.1 := fun u v ↦ by
    refine ⟨fun h ↦ Or.inr ⟨u, v, h, rfl, rfl⟩, ?_⟩
    rintro (huv | ⟨u', v', huv, hu, hv⟩)
    · exact False.elim (u.2 (hLab_verts ▸ Lab.edge_vert huv))
    · rwa [Subtype.ext hu, Subtype.ext hv] at huv
  let s := matchingSetoid M hM
  let c₀ : Quotient s := Quotient.mk s a
  let e := contractMatchingInduceIso hM hsat hM' hadj_iff
  have hc₀_iff : ∀ c : Quotient s, c ≠ c₀ ↔ c ∈ Quotient.mk s '' U := by
    intro c
    induction c using Quotient.inductionOn with | h x =>
    refine ⟨fun hne ↦ ⟨x, ?_, rfl⟩, ?_⟩
    · rintro (rfl | rfl)
      · exact hne rfl
      · exact hne (matchingQuotient_mk_eq_iff.mpr (Or.inr hMab.symm))
    · rintro ⟨y, hyU, hyx⟩ hxc₀
      rcases matchingQuotient_mk_eq_iff.mp (hyx.trans hxc₀) with hy_eq | hya
      · exact hyU (hy_eq ▸ Set.mem_insert a {b})
      · have hyb : y = b := hM.eq_of_adj_left hya.symm hMab
        rw [hyb] at hyU
        exact hyU (Set.mem_insert_of_mem a (Set.mem_singleton b))
  let φ : Quotient s → Option (Quotient (matchingSetoid M' hM')) := fun c ↦
    if hc : c = c₀ then none else some (e ⟨c, (hc₀_iff c).mp hc⟩)
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ heq
    dsimp only [φ] at heq
    by_cases hc₁ : c₁ = c₀ <;> by_cases hc₂ : c₂ = c₀ <;>
      simp only [hc₁, hc₂, ↓reduceDIte] at heq
    · exact hc₁.trans hc₂.symm
    · exact nomatch heq
    · exact nomatch heq
    · exact congrArg Subtype.val (e.injective (Option.some.inj heq))
  refine ⟨M, hM, ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩⟩
  intro c₁ c₂ hadj
  dsimp only [φ]
  by_cases hc₁ : c₁ = c₀ <;> by_cases hc₂ : c₂ = c₀ <;> simp only [hc₁, hc₂, ↓reduceDIte]
  · exact False.elim ((contractMatching G M hM).ne_of_adj hadj (hc₁.trans hc₂.symm))
  · exact coneGraph_adj_none_some _ _
  · exact coneGraph_adj_some_none _ _
  · exact (coneGraph_adj_some_some _ _ _).mpr (e.map_rel_iff.mpr hadj)

/-! ### $k$-Apex Graphs and Apex-Forests -/

/-- A simple graph `G` is `$k$-apex` if deleting some finite vertex set `A` of cardinality at
most `k` leaves a topologically planar induced subgraph `G.induce Aᶜ`. -/
def IsKApex {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A : Set V, A.Finite ∧ A.ncard ≤ k ∧ (G.induce Aᶜ).IsTopologicallyPlanar

/-- Definitional expansion of `IsKApex`. -/
theorem isKApex_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsKApex G k =
      (∃ A : Set V, A.Finite ∧ A.ncard ≤ k ∧ (G.induce Aᶜ).IsTopologicallyPlanar) := by
  rfl

/-- Characterization of `IsKApex`. -/
@[simp, grind =]
theorem isKApex_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsKApex G k ↔ ∃ A : Set V, A.Finite ∧ A.ncard ≤ k ∧ (G.induce Aᶜ).IsTopologicallyPlanar :=
  Iff.rfl

/-- Every topologically planar graph is `0`-apex. -/
theorem IsTopologicallyPlanar.isKApex_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : IsKApex G 0 :=
  ⟨∅, Set.finite_empty, by simp, hG.induce ∅ᶜ⟩

/-- Monotonicity of `IsKApex` in the apex budget `k`. -/
theorem IsKApex.mono {V : Type*} {G : SimpleGraph V} {k m : ℕ} (h : IsKApex G k)
    (hkm : k ≤ m) : IsKApex G m := by
  obtain ⟨A, hfin, hcard, hplan⟩ := h
  exact ⟨A, hfin, hcard.trans hkm, hplan⟩

/-- Spanning subgraphs of `k`-apex graphs are `k`-apex. -/
theorem IsKApex.anti {V : Type*} {H G : SimpleGraph V} {k : ℕ} (hle : H ≤ G)
    (hG : IsKApex G k) : IsKApex H k := by
  obtain ⟨A, hfin, hcard, hplan⟩ := hG
  exact ⟨A, hfin, hcard, hplan.mono fun _ _ hadj ↦ hle hadj⟩

/-- A simple graph `G` is an *apex-forest* if deleting at most one vertex leaves an acyclic
induced subgraph (a forest). -/
def IsApexForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, A.Finite ∧ A.ncard ≤ 1 ∧ (G.induce Aᶜ).IsAcyclic

/-- Definitional expansion of `IsApexForest`. -/
theorem isApexForest_def {V : Type*} (G : SimpleGraph V) :
    IsApexForest G = (∃ A : Set V, A.Finite ∧ A.ncard ≤ 1 ∧ (G.induce Aᶜ).IsAcyclic) := by rfl

/-- Characterization of `IsApexForest`. -/
@[simp, grind =]
theorem isApexForest_iff {V : Type*} {G : SimpleGraph V} :
    IsApexForest G ↔ ∃ A : Set V, A.Finite ∧ A.ncard ≤ 1 ∧ (G.induce Aᶜ).IsAcyclic := Iff.rfl

/-- Every forest (`SimpleGraph.IsAcyclic`) is an apex-forest (with empty apex set). -/
theorem IsAcyclic.isApexForest {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    IsApexForest G :=
  ⟨∅, Set.finite_empty, by simp, isAcyclic_of_isMinor (isMinor_induce G ∅ᶜ) hG⟩

/-- Subgraph containment preserves being an apex-forest. -/
theorem IsApexForest.of_isContained {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : H ⊑ G) (hG : IsApexForest G) : IsApexForest H := by
  obtain ⟨f⟩ := hHG
  obtain ⟨A, hAfin, hAcard, hAcyc⟩ := hG
  let B : Set W := f ⁻¹' A
  have hBcard : B.ncard ≤ 1 := by
    have heq : (f '' B).ncard = B.ncard := Set.ncard_image_of_injective B f.injective
    exact (heq ▸ Set.ncard_le_ncard (Set.image_preimage_subset f A) hAfin).trans hAcard
  let g : ↥Bᶜ → ↥Aᶜ := fun w ↦ ⟨f w.1, w.2⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Subtype.ext (f.injective (congrArg Subtype.val h))
  exact ⟨B, hAfin.preimage f.injective.injOn, hBcard,
    isAcyclic_of_isContained ⟨⟨⟨g, fun hadj ↦ f.toHom.map_adj hadj⟩, hg_inj⟩⟩ hAcyc⟩

/-- The cone graph `coneGraph G` over any forest `G` is an apex-forest. -/
theorem coneGraph_isApexForest_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : IsApexForest (coneGraph G) :=
  ⟨{none}, Set.finite_singleton none, by simp,
    (isAcyclic_iff_of_iso (coneGraph_induce_some_iso G)).mpr hG⟩

/-- Every finite apex-forest has treewidth at most `2`. -/
theorem IsApexForest.treewidth_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsApexForest G) : G.treewidth ≤ 2 := by
  classical
  obtain ⟨A, _, hAcard, hAcyc⟩ := hG
  have htw₁ : (G.induce Aᶜ).HasTreewidthLe 1 :=
    treewidth_le_iff.mp (treewidth_le_one_iff_isAcyclic.mpr hAcyc)
  obtain ⟨n, T, X, hTD, hwidth⟩ := hasTreewidthLe_iff.mp htw₁
  obtain ⟨i₀⟩ := hTD.isTree.connected.nonempty
  let X' : Fin n → Set V := fun i ↦ Subtype.val '' X i ∪ A
  rw [treewidth_le_iff, hasTreewidthLe_iff]
  refine ⟨n, T, X', isTreeDecompositionOfWidthLe_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isTreeDecomposition_iff]
    refine ⟨hTD.isTree, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hv : v ∈ A
      · exact ⟨i₀, Or.inr hv⟩
      · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex ⟨v, hv⟩
        exact ⟨i, Or.inl ⟨⟨v, hv⟩, hi, rfl⟩⟩
    · intro u v hadj
      by_cases hu : u ∈ A
      · by_cases hv : v ∈ A
        · exact ⟨i₀, Or.inr hu, Or.inr hv⟩
        · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex ⟨v, hv⟩
          exact ⟨i, Or.inr hu, Or.inl ⟨⟨v, hv⟩, hi, rfl⟩⟩
      · by_cases hv : v ∈ A
        · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex ⟨u, hu⟩
          exact ⟨i, Or.inl ⟨⟨u, hu⟩, hi, rfl⟩, Or.inr hv⟩
        · obtain ⟨i, hiu, hiv⟩ := hTD.exists_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj
          exact ⟨i, Or.inl ⟨⟨u, hu⟩, hiu, rfl⟩, Or.inl ⟨⟨v, hv⟩, hiv, rfl⟩⟩
    · intro v
      by_cases hv : v ∈ A
      · have hset : {i : Fin n | v ∈ X' i} = Set.univ := by ext i; simp [X', hv]
        rw [hset]
        intro ⟨x, _⟩ ⟨y, _⟩
        obtain ⟨p⟩ := hTD.isTree.connected.preconnected x y
        let incl : T →g T.induce Set.univ :=
          { toFun := fun z ↦ ⟨z, Set.mem_univ z⟩, map_rel' := fun h ↦ h }
        exact ⟨p.map incl⟩
      · have hset : {i : Fin n | v ∈ X' i} = {i : Fin n | (⟨v, hv⟩ : ↥Aᶜ) ∈ X i} := by
          ext i
          simp only [Set.mem_ofPred, X', Set.mem_union, Set.mem_image, Subtype.exists]
          refine ⟨?_, fun h ↦ Or.inl ⟨v, hv, h, rfl⟩⟩
          rintro (⟨w, _, hwX, rfl⟩ | hvA)
          · exact hwX
          · exact False.elim (hv hvA)
        rw [hset]
        exact hTD.preconnected_fiber ⟨v, hv⟩
  · intro i
    refine ⟨Set.toFinite (X' i), ?_⟩
    have hcard_img : (Subtype.val '' X i).ncard = (X i).ncard :=
      Set.ncard_image_of_injective (X i) Subtype.val_injective
    calc
      (X' i).ncard ≤ (Subtype.val '' X i).ncard + A.ncard := Set.ncard_union_le _ _
      _ = (X i).ncard + A.ncard := by rw [hcard_img]
      _ ≤ 2 + 1 := Nat.add_le_add (hwidth i).2 hAcard

end Papers.arxiv_2411_00343
