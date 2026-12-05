module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hamid Beigy, Mohammad Mahini, Salman Qadami, and
Morteza Saghafian, "Approximating Simplet Frequency Distribution for Simplicial Complexes",
arXiv:2402.16777 (v1), https://arxiv.org/abs/2402.16777v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Combinatorics.SetFamily.Trace
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Simplets, Simplet Frequency Distribution Vectors, and VC Dimension of Simplet Sets

This module formalizes Section 2, basic simplet type bounds
for Figure 1, and Section 3.1 Theorem 3.1
of Beigy, Mahini, Qadami, and Saghafian, *Approximating Simplet Frequency Distribution for
Simplicial Complexes* (arXiv:2402.16777v1), under standard Lean axioms.

## Main declarations

- **Simplets and bounded simplets**:
  - `Papers.arxiv_2402_16777.IsSimplet`, `IsBoundedSimplet`, `simplets`, `Simplet`,
    `Simplet.val_injective`, `Simplet.toSubtypeEquiv`, `card_simplet`, `nonempty_simplet_iff`,
    and edge/connectedness nonemptiness criteria.
- **Induced subcomplex isomorphism and simplet types**:
  - `inducedComplex`, `oneSkeleton_restrict`, `oneSkeleton_inducedComplex`,
    `connected_oneSkeleton_inducedComplex_iff`, `SimpletIso`, `toOneSkeletonIso`, `mapEquiv`,
    `simplicialEquivMapEquiv`, `oneSkeletonMapEquivIso`, `SimpletModel`, `simpletModelSetoid`,
    `SimpletType`, `simpletTypeCount`, `simpletModelOf`, `simpletTypeOf`,
    `simpletTypeOf_eq_simpletTypeOf_iff`, `simpletTypeOf_eq_iff`, `simpletTypeOf_eq_mk_iff`,
    `simpletsOfType`, `disjoint_simpletsOfType`, `biUnion_simpletsOfType`,
    `sum_card_simpletsOfType`.
- **Simplet Frequency Distribution (SFD) vector**:
  - `sfdVector`, `sfdVector_eq_div_card_simplets`, `sfdVector_nonneg`, `sfdVector_le_one`,
    `sum_sfdVector_eq_one`, `isProbDist_sfdVector`.
- **Basic simplet type counts ($N_2 = 1$ and $N_m \ge 4$ for $m \ge 3$)**:
  - `simpletTypeCount_two`, `edgeSimpletModel`, `pathThreeSimpletModel`,
    `hollowTriangleSimpletModel`, `filledTriangleSimpletModel`, `edgeSimpletType`,
    `pathThreeSimpletType`, `hollowTriangleSimpletType`, `filledTriangleSimpletType`,
    `four_le_simpletTypeCount_of_three_le`, `two_le_simpletTypeCount_of_three_le`.
- **VC dimension of simplet sets (Theorem 3.1)**:
  - `simpletSetFamily`, `simpletFinsetFamily`, `not_shattersSet_simpletSetFamily_of_one_lt_card`,
    `not_shatters_simpletFinsetFamily_of_one_lt_card`, `hasVCDimLe_simpletSetFamily_one`,
    `vcDim_simpletFinsetFamily_le_one`, `shattersSet_simpletSetFamily_singleton`,
    `shatters_simpletFinsetFamily_singleton`, `vcDim_simpletFinsetFamily_eq_one`,
    `not_hasVCDimLe_simpletSetFamily_zero`, `vcDim_simpletFinsetFamily_two`.

## Source correspondence

- `eurocg24.tex` Section 2: `IsSimplet`, `IsBoundedSimplet`,
  `simplets`, `Simplet`, `inducedComplex`, `SimpletIso`, `SimpletModel`, `SimpletType`,
  `simpletTypeCount`, `simpletTypeOf`, `simpletTypeOf_eq_iff`, `simpletsOfType`,
  `sum_card_simpletsOfType`, `sfdVector`, `isProbDist_sfdVector`.
- `eurocg24.tex` Figure 1: `simpletTypeCount_two`, `edgeSimpletType`,
  `pathThreeSimpletType`, `hollowTriangleSimpletType`, `filledTriangleSimpletType`,
  `four_le_simpletTypeCount_of_three_le`, `two_le_simpletTypeCount_of_three_le` (exact counts
  $N_3 = 4$ and $N_4 = 18$ are verified in `Papers.arxiv_2402_16777.Examples`).
- `eurocg24.tex` Section 3.1 Theorem 3.1: `simpletSetFamily`,
  `simpletFinsetFamily`, `hasVCDimLe_simpletSetFamily_one`, `vcDim_simpletFinsetFamily_le_one`,
  `vcDim_simpletFinsetFamily_eq_one`, `not_hasVCDimLe_simpletSetFamily_zero`,
  `vcDim_simpletFinsetFamily_two`.

## Formalization notes

- In Theorem 3.1, the upper bound $\mathrm{VC}(D, \mathcal{R}) \le 1$
  (`vcDim_simpletFinsetFamily_le_one`, `hasVCDimLe_simpletSetFamily_one`) holds unconditionally,
  whereas the exact equality $\mathrm{VC}(D, \mathcal{R}) = 1$ (`vcDim_simpletFinsetFamily_eq_one`)
  requires $D = \mathcal{S}_{\mathcal{K}}^m \neq \emptyset$ and $m \ge 3$ (so that $N_m \ge 2$).
  When $m = 2$, $N_2 = 1$ (`simpletTypeCount_two`), so $\mathcal{R} = \{D\}$ is a singleton family
  and $\mathrm{VC}(D, \mathcal{R}) = 0$ (`vcDim_simpletFinsetFamily_two`).
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-- A vertex subset `s : Set V` is connected in `G` if the induced subgraph `G.induce s` is
connected. -/
def IsConnectedSet (G : SimpleGraph V) (s : Set V) : Prop :=
  (G.induce s).Connected

/-- Characterization of `SimpleGraph.IsConnectedSet` via connectedness of `G.induce s`. -/
theorem isConnectedSet_iff {G : SimpleGraph V} {s : Set V} :
    G.IsConnectedSet s ↔ (G.induce s).Connected := Iff.rfl

/-- Every connected vertex set is nonempty. -/
theorem IsConnectedSet.nonempty {G : SimpleGraph V} {s : Set V}
    (hs : G.IsConnectedSet s) : s.Nonempty :=
  Set.nonempty_coe_sort.mp hs.2

/-- Every connected vertex set has a preconnected induced subgraph. -/
theorem IsConnectedSet.preconnected {G : SimpleGraph V} {s : Set V}
    (hs : G.IsConnectedSet s) : (G.induce s).Preconnected :=
  hs.1

/-- Enlarging a graph `G ≤ H` preserves `SimpleGraph.IsConnectedSet`. -/
theorem IsConnectedSet.mono {G H : SimpleGraph V} {s : Set V}
    (hs : G.IsConnectedSet s) (hGH : G ≤ H) : H.IsConnectedSet s := by
  have : Nonempty s := hs.2
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hs.1 u v
  let f : G.induce s →g H.induce s := ⟨id, fun h ↦ hGH h⟩
  exact ⟨p.map f⟩

/-- Every singleton vertex set `{v}` is connected in `G`. -/
@[simp] theorem isConnectedSet_singleton (G : SimpleGraph V) (v : V) :
    G.IsConnectedSet ({v} : Set V) := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  refine ⟨fun u w ↦ ?_⟩
  have hu : u = ⟨v, rfl⟩ := Subtype.ext u.2
  have hw : w = ⟨v, rfl⟩ := Subtype.ext w.2
  rw [hu, hw]

/-- The finite set of all finite vertex subsets whose induced subgraph in `G` is connected. -/
noncomputable def connectedSets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  @Finset.filter _ (fun s : Finset V ↦ G.IsConnectedSet (s : Set V)) (Classical.decPred _)
    Finset.univ

/-- Membership characterization for `SimpleGraph.connectedSets`. -/
@[simp] theorem mem_connectedSets_iff_isConnectedSet [Fintype V] {G : SimpleGraph V}
    {s : Finset V} : s ∈ G.connectedSets ↔ G.IsConnectedSet (s : Set V) := by
  simp [connectedSets]

private theorem IsConnectedSet.map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {s : Finset V} (hs : G.IsConnectedSet (s : Set V)) :
    H.IsConnectedSet ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
  have : Nonempty ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    obtain ⟨u, hu⟩ := hs.nonempty
    exact ⟨⟨e u, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩)⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hu hv
  rcases hu with ⟨u', hu', rfl⟩
  rcases hv with ⟨v', hv', rfl⟩
  obtain ⟨p⟩ := hs.1 ⟨u', hu'⟩ ⟨v', hv'⟩
  let f : G.induce (s : Set V) →g
      H.induce ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    ⟨fun x ↦ ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩,
      fun h ↦ e.map_rel_iff.mpr h⟩
  exact ⟨p.map f⟩

/-- A graph isomorphism `e : G ≃g H` induces an equivalence between `G.connectedSets` and
`H.connectedSets` via `Finset.map e.toEquiv.toEmbedding`. -/
noncomputable def Iso.connectedSetsEquiv [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    {s : Finset V // s ∈ G.connectedSets} ≃ {t : Finset W // t ∈ H.connectedSets} where
  toFun s := ⟨s.1.map e.toEquiv.toEmbedding,
    mem_connectedSets_iff_isConnectedSet.mpr
      ((mem_connectedSets_iff_isConnectedSet.mp s.2).map_iso e)⟩
  invFun t := ⟨t.1.map e.symm.toEquiv.toEmbedding,
    mem_connectedSets_iff_isConnectedSet.mpr
      ((mem_connectedSets_iff_isConnectedSet.mp t.2).map_iso e.symm)⟩
  left_inv s := Subtype.ext <| by
    ext x
    simp only [Finset.mem_map_equiv]
    change e.symm (e x) ∈ s.1 ↔ x ∈ s.1
    rw [e.symm_apply_apply]
  right_inv t := Subtype.ext <| by
    ext y
    simp only [Finset.mem_map_equiv]
    change e (e.symm y) ∈ t.1 ↔ y ∈ t.1
    rw [e.apply_symm_apply]

/-- Evaluation of `SimpleGraph.Iso.connectedSetsEquiv`. -/
@[simp] theorem Iso.connectedSetsEquiv_apply [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : {s : Finset V // s ∈ G.connectedSets}) :
    (e.connectedSetsEquiv s).1 = s.1.map e.toEquiv.toEmbedding := by rfl

end SimpleGraph

namespace Papers.arxiv_2402_16777

open scoped BigOperators
open AbstractSimplicialComplex

/-! ### 1. Simplets and Bounded Simplets -/

section Simplets
variable {V : Type*}

/-- A finite vertex subset `s : Finset V` is a **simplet** of an abstract simplicial complex `K` if
it has at least `2` vertices and induces a connected subgraph in `K.oneSkeleton`. -/
def IsSimplet (K : AbstractSimplicialComplex V) (s : Finset V) : Prop :=
  2 ≤ s.card ∧ K.oneSkeleton.IsConnectedSet (s : Set V)
/-- Definitional expansion of `IsSimplet`. -/
theorem isSimplet_def (K : AbstractSimplicialComplex V) (s : Finset V) :
    IsSimplet K s = (2 ≤ s.card ∧ K.oneSkeleton.IsConnectedSet (s : Set V)) := by rfl
/-- Characterization of `IsSimplet`. -/
@[simp, grind =] theorem isSimplet_iff {K : AbstractSimplicialComplex V} {s : Finset V} :
    IsSimplet K s ↔ 2 ≤ s.card ∧ K.oneSkeleton.IsConnectedSet (s : Set V) := Iff.rfl
/-- Every simplet has at least `2` vertices. -/
theorem IsSimplet.two_le_card {K : AbstractSimplicialComplex V} {s : Finset V}
    (hs : IsSimplet K s) : 2 ≤ s.card := hs.1
/-- Every simplet is a nonempty vertex set. -/
theorem IsSimplet.nonempty {K : AbstractSimplicialComplex V} {s : Finset V}
    (hs : IsSimplet K s) : s.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs.1)
/-- Every simplet induces a connected vertex set in `K.oneSkeleton`. -/
theorem IsSimplet.isConnectedSet {K : AbstractSimplicialComplex V} {s : Finset V}
    (hs : IsSimplet K s) : K.oneSkeleton.IsConnectedSet (s : Set V) := hs.2
/-- Enlarging the simplicial complex `K ≤ L` preserves `IsSimplet`. -/
theorem IsSimplet.mono {K L : AbstractSimplicialComplex V} {s : Finset V}
    (hKL : K ≤ L) (hs : IsSimplet K s) : IsSimplet L s :=
  ⟨hs.1, hs.2.mono (oneSkeleton_mono hKL)⟩

/-- A finite vertex subset `s : Finset V` is an **`m`-bounded simplet** of `K` if it is a simplet
of `K` with at most `m` vertices. -/
def IsBoundedSimplet (K : AbstractSimplicialComplex V) (m : ℕ) (s : Finset V) : Prop :=
  IsSimplet K s ∧ s.card ≤ m
/-- Definitional expansion of `IsBoundedSimplet`. -/
theorem isBoundedSimplet_def (K : AbstractSimplicialComplex V) (m : ℕ) (s : Finset V) :
    IsBoundedSimplet K m s = (IsSimplet K s ∧ s.card ≤ m) := by rfl
/-- Characterization of `IsBoundedSimplet`. -/
@[simp, grind =] theorem isBoundedSimplet_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    {s : Finset V} : IsBoundedSimplet K m s ↔ IsSimplet K s ∧ s.card ≤ m := Iff.rfl
/-- Every bounded simplet is a simplet. -/
theorem IsBoundedSimplet.isSimplet {K : AbstractSimplicialComplex V} {m : ℕ} {s : Finset V}
    (hs : IsBoundedSimplet K m s) : IsSimplet K s := hs.1
/-- Every `m`-bounded simplet has cardinality at most `m`. -/
theorem IsBoundedSimplet.card_le {K : AbstractSimplicialComplex V} {m : ℕ} {s : Finset V}
    (hs : IsBoundedSimplet K m s) : s.card ≤ m := hs.2
/-- Every `m`-bounded simplet has cardinality at least `2`. -/
theorem IsBoundedSimplet.two_le_card {K : AbstractSimplicialComplex V} {m : ℕ} {s : Finset V}
    (hs : IsBoundedSimplet K m s) : 2 ≤ s.card := hs.1.two_le_card
/-- Every `m`-bounded simplet is nonempty. -/
theorem IsBoundedSimplet.nonempty {K : AbstractSimplicialComplex V} {m : ℕ} {s : Finset V}
    (hs : IsBoundedSimplet K m s) : s.Nonempty := hs.1.nonempty
/-- Every `m`-bounded simplet induces a connected vertex set in `K.oneSkeleton`. -/
theorem IsBoundedSimplet.isConnectedSet {K : AbstractSimplicialComplex V} {m : ℕ} {s : Finset V}
    (hs : IsBoundedSimplet K m s) : K.oneSkeleton.IsConnectedSet (s : Set V) :=
  hs.1.isConnectedSet
/-- Monotonicity of `IsBoundedSimplet` in the vertex bound `m₁ ≤ m₂`. -/
theorem IsBoundedSimplet.mono {K : AbstractSimplicialComplex V} {m₁ m₂ : ℕ} {s : Finset V}
    (hm : m₁ ≤ m₂) (hs : IsBoundedSimplet K m₁ s) : IsBoundedSimplet K m₂ s :=
  ⟨hs.1, hs.2.trans hm⟩

/-- Every adjacent pair `{u, v}` in `K.oneSkeleton` forms a simplet of size `2`. -/
theorem isSimplet_pair_of_adj [DecidableEq V] {K : AbstractSimplicialComplex V} {u v : V}
    (hadj : K.oneSkeleton.Adj u v) : IsSimplet K ({u, v} : Finset V) := by
  refine ⟨by rw [Finset.card_pair hadj.ne], ?_⟩
  rw [SimpleGraph.isConnectedSet_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨u, by simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable hadj

/-- Every adjacent pair `{u, v}` in `K.oneSkeleton` is an `m`-bounded simplet whenever `2 ≤ m`. -/
theorem isBoundedSimplet_pair_of_adj [DecidableEq V] {K : AbstractSimplicialComplex V} {m : ℕ}
    {u v : V} (hadj : K.oneSkeleton.Adj u v) (hm : 2 ≤ m) :
    IsBoundedSimplet K m ({u, v} : Finset V) :=
  ⟨isSimplet_pair_of_adj hadj, (Finset.card_pair hadj.ne).le.trans hm⟩

section FiniteVertexType
variable [Fintype V]

/-- The finite set $\mathcal{S}_{\mathcal{K}}^m$ of all simplets of `K` with at most `m`
vertices. -/
noncomputable def simplets (K : AbstractSimplicialComplex V) (m : ℕ) : Finset (Finset V) :=
  @Finset.filter _ (IsBoundedSimplet K m) (Classical.decPred _) Finset.univ
/-- Definitional expansion of `simplets`. -/
theorem simplets_def (K : AbstractSimplicialComplex V) (m : ℕ) :
    simplets K m = @Finset.filter _ (IsBoundedSimplet K m) (Classical.decPred _) Finset.univ := by
  rfl
/-- Membership characterization for `simplets K m`. -/
@[simp, grind =] theorem mem_simplets_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    {s : Finset V} : s ∈ simplets K m ↔ IsBoundedSimplet K m s := by simp [simplets_def]

/-- Characterization of `simplets K m` as the size-filtered slice of
`K.oneSkeleton.connectedSets`. -/
theorem mem_simplets_iff_mem_connectedSets {K : AbstractSimplicialComplex V} {m : ℕ}
    {s : Finset V} :
    s ∈ simplets K m ↔ s ∈ K.oneSkeleton.connectedSets ∧ 2 ≤ s.card ∧ s.card ≤ m := by
  rw [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff,
    SimpleGraph.mem_connectedSets_iff_isConnectedSet]
  tauto

/-- When `m < 2`, `simplets K m` is empty. -/
@[simp] theorem simplets_of_lt_two {K : AbstractSimplicialComplex V} {m : ℕ} (hm : m < 2) :
    simplets K m = ∅ := by
  ext s
  simp only [mem_simplets_iff, isBoundedSimplet_iff, isSimplet_iff, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨h2, _⟩ hle; omega

/-- Monotonicity of `simplets K m` in the vertex bound `m`. -/
theorem simplets_mono {K : AbstractSimplicialComplex V} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    simplets K m₁ ⊆ simplets K m₂ :=
  fun _ hs ↦ mem_simplets_iff.mpr ((mem_simplets_iff.mp hs).mono hm)

/-- The finite carrier structure of `m`-bounded simplets of `K`
($D = \mathcal{S}_{\mathcal{K}}^m$). -/
@[ext]
structure Simplet (K : AbstractSimplicialComplex V) (m : ℕ) where
  /-- The underlying finite vertex set of the simplet. -/
  val : Finset V
  /-- Membership witness that `val` belongs to `simplets K m`. -/
  property : val ∈ simplets K m

/-- The forgetful map `Simplet.val` is injective. -/
theorem Simplet.val_injective {K : AbstractSimplicialComplex V} {m : ℕ} :
    Function.Injective (Simplet.val (K := K) (m := m)) :=
  fun _ _ h ↦ Simplet.ext h

/-- Every element `s : Simplet K m` satisfies `IsBoundedSimplet K m s.val`. -/
theorem Simplet.isBoundedSimplet {K : AbstractSimplicialComplex V} {m : ℕ} (s : Simplet K m) :
    IsBoundedSimplet K m s.val :=
  mem_simplets_iff.mp s.property

/-- Equivalence between `Simplet K m` and the subtype `{s : Finset V // s ∈ simplets K m}`. -/
def Simplet.toSubtypeEquiv (K : AbstractSimplicialComplex V) (m : ℕ) :
    Simplet K m ≃ {s : Finset V // s ∈ simplets K m} where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Simplet.toSubtypeEquiv`. -/
@[simp, grind =] theorem Simplet.toSubtypeEquiv_apply (K : AbstractSimplicialComplex V) (m : ℕ)
    (s : Simplet K m) : (Simplet.toSubtypeEquiv K m s).1 = s.val := by rfl

/-- Finite type instance on `Simplet K m`. -/
noncomputable instance instFintypeSimplet (K : AbstractSimplicialComplex V) (m : ℕ) :
    Fintype (Simplet K m) :=
  Fintype.ofEquiv {s : Finset V // s ∈ simplets K m} (Simplet.toSubtypeEquiv K m).symm

/-- Classical decidable equality on `Simplet K m`. -/
noncomputable instance instDecidableEqSimplet (K : AbstractSimplicialComplex V) (m : ℕ) :
    DecidableEq (Simplet K m) :=
  Classical.decEq _

/-- Discrete measurable space structure on `Simplet K m`. -/
instance instMeasurableSpaceSimplet (K : AbstractSimplicialComplex V) (m : ℕ) :
    MeasurableSpace (Simplet K m) := ⊤

/-- Singleton measurability on `Simplet K m`. -/
instance instMeasurableSingletonClassSimplet (K : AbstractSimplicialComplex V) (m : ℕ) :
    MeasurableSingletonClass (Simplet K m) := ⟨fun _ ↦ trivial⟩

/-- The cardinality of the carrier type `Simplet K m` equals `(simplets K m).card`. -/
theorem card_simplet (K : AbstractSimplicialComplex V) (m : ℕ) :
    Fintype.card (Simplet K m) = (simplets K m).card := by
  rw [Fintype.card_congr (Simplet.toSubtypeEquiv K m), Fintype.card_coe]

/-- `Simplet K m` is nonempty if and only if `simplets K m` is nonempty. -/
theorem nonempty_simplet_iff {K : AbstractSimplicialComplex V} {m : ℕ} :
    Nonempty (Simplet K m) ↔ (simplets K m).Nonempty :=
  ⟨fun ⟨s⟩ ↦ ⟨s.val, s.property⟩, fun ⟨s, hs⟩ ↦ ⟨⟨s, hs⟩⟩⟩

/-- Every adjacent pair `{u, v}` in `K.oneSkeleton` belongs to `simplets K m` whenever `2 ≤ m`. -/
theorem pair_mem_simplets_of_adj [DecidableEq V] {K : AbstractSimplicialComplex V} {m : ℕ}
    {u v : V} (hadj : K.oneSkeleton.Adj u v) (hm : 2 ≤ m) :
    ({u, v} : Finset V) ∈ simplets K m :=
  mem_simplets_iff.mpr (isBoundedSimplet_pair_of_adj hadj hm)

/-- Every `1`-simplex `{u, v} ∈ K` with `u ≠ v` belongs to `simplets K m` whenever `2 ≤ m`. -/
theorem pair_mem_simplets_of_mem [DecidableEq V] {K : AbstractSimplicialComplex V} {m : ℕ}
    {u v : V} (hne : u ≠ v) (hmem : ({u, v} : Finset V) ∈ K) (hm : 2 ≤ m) :
    ({u, v} : Finset V) ∈ simplets K m :=
  pair_mem_simplets_of_adj (oneSkeleton_adj.mpr ⟨hne, hmem⟩) hm

/-- If `K.oneSkeleton` has at least one edge and `2 ≤ m`, then `simplets K m` is nonempty. -/
theorem simplets_nonempty_of_adj {K : AbstractSimplicialComplex V} {m : ℕ}
    {u v : V} (hadj : K.oneSkeleton.Adj u v) (hm : 2 ≤ m) :
    (simplets K m).Nonempty := by
  classical exact ⟨{u, v}, pair_mem_simplets_of_adj hadj hm⟩

/-- If `K.oneSkeleton` has at least one edge and `2 ≤ m`, then `Simplet K m` is nonempty. -/
theorem nonempty_simplet_of_adj {K : AbstractSimplicialComplex V} {m : ℕ}
    {u v : V} (hadj : K.oneSkeleton.Adj u v) (hm : 2 ≤ m) :
    Nonempty (Simplet K m) :=
  nonempty_simplet_iff.mpr (simplets_nonempty_of_adj hadj hm)

/-- If `K.oneSkeleton` is connected, `2 ≤ Fintype.card V`, and `2 ≤ m`, then `simplets K m` is
nonempty. -/
theorem simplets_nonempty_of_connected {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 2 ≤ Fintype.card V) (hm : 2 ≤ m) :
    (simplets K m).Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact simplets_nonempty_of_adj hadj hm

/-- If `K.oneSkeleton` is connected, `2 ≤ Fintype.card V`, and `2 ≤ m`, then `Simplet K m` is
nonempty. -/
theorem nonempty_simplet_of_connected {K : AbstractSimplicialComplex V} {m : ℕ}
    (hconn : K.oneSkeleton.Connected) (hcard : 2 ≤ Fintype.card V) (hm : 2 ≤ m) :
    Nonempty (Simplet K m) :=
  nonempty_simplet_iff.mpr (simplets_nonempty_of_connected hconn hcard hm)

end FiniteVertexType
end Simplets

/-! ### 2. Induced Subcomplex Isomorphism and Simplet Types -/

section InducedAndTypes
variable {V V₁ V₂ V₃ : Type*}

/-- The induced subcomplex of `K` on a finite vertex set `s : Finset V`, defined as the vertex
restriction `K.restrict (s : Set V)`. -/
noncomputable def inducedComplex (K : AbstractSimplicialComplex V) (s : Finset V) :
    AbstractSimplicialComplex s :=
  K.restrict (s : Set V)
/-- Definitional expansion of `inducedComplex`. -/
theorem inducedComplex_def (K : AbstractSimplicialComplex V) (s : Finset V) :
    inducedComplex K s = K.restrict (s : Set V) := by rfl
/-- Membership characterization for `inducedComplex K s`. -/
@[simp, grind =] theorem mem_inducedComplex_iff [DecidableEq V]
    (K : AbstractSimplicialComplex V) (s : Finset V) (σ : Finset s) :
    σ ∈ inducedComplex K s ↔ σ.image Subtype.val ∈ K := by
  rw [inducedComplex_def, mem_restrict_iff]; congr!

/-- The `1`-skeleton of a vertex restriction `K.restrict S` is the induced subgraph
`K.oneSkeleton.induce S`. -/
theorem oneSkeleton_restrict (K : AbstractSimplicialComplex V) (S : Set V) :
    (K.restrict S).oneSkeleton = K.oneSkeleton.induce S := by
  classical
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [oneSkeleton_adj, SimpleGraph.induce_adj, oneSkeleton_adj, mem_restrict_iff]
  simp [Subtype.ext_iff, Finset.image_insert]

/-- The `1`-skeleton of `inducedComplex K s` is `K.oneSkeleton.induce (s : Set V)`. -/
theorem oneSkeleton_inducedComplex (K : AbstractSimplicialComplex V) (s : Finset V) :
    (inducedComplex K s).oneSkeleton = K.oneSkeleton.induce (s : Set V) :=
  oneSkeleton_restrict K (s : Set V)

/-- The `1`-skeleton of `inducedComplex K s` is connected if and only if `s` is a connected vertex
set of `K.oneSkeleton`. -/
theorem connected_oneSkeleton_inducedComplex_iff {K : AbstractSimplicialComplex V} {s : Finset V} :
    (inducedComplex K s).oneSkeleton.Connected ↔ K.oneSkeleton.IsConnectedSet (s : Set V) := by
  rw [oneSkeleton_inducedComplex, SimpleGraph.isConnectedSet_iff]

/-- Two vertex subsets `s₁` of `K₁` and `s₂` of `K₂` are **simplet-isomorphic** if their induced
subcomplexes `inducedComplex K₁ s₁` and `inducedComplex K₂ s₂` are simplicially equivalent. -/
def SimpletIso (K₁ : AbstractSimplicialComplex V₁) (s₁ : Finset V₁)
    (K₂ : AbstractSimplicialComplex V₂) (s₂ : Finset V₂) : Prop :=
  Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
    (inducedComplex K₁ s₁).toPreAbstractSimplicialComplex
    (inducedComplex K₂ s₂).toPreAbstractSimplicialComplex)
/-- Definitional expansion of `SimpletIso`. -/
theorem simpletIso_def (K₁ : AbstractSimplicialComplex V₁) (s₁ : Finset V₁)
    (K₂ : AbstractSimplicialComplex V₂) (s₂ : Finset V₂) :
    SimpletIso K₁ s₁ K₂ s₂ =
      Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
        (inducedComplex K₁ s₁).toPreAbstractSimplicialComplex
        (inducedComplex K₂ s₂).toPreAbstractSimplicialComplex) := by rfl
/-- Characterization of `SimpletIso`. -/
@[simp, grind =] theorem simpletIso_iff {K₁ : AbstractSimplicialComplex V₁} {s₁ : Finset V₁}
    {K₂ : AbstractSimplicialComplex V₂} {s₂ : Finset V₂} :
    SimpletIso K₁ s₁ K₂ s₂ ↔
      Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
        (inducedComplex K₁ s₁).toPreAbstractSimplicialComplex
        (inducedComplex K₂ s₂).toPreAbstractSimplicialComplex) := Iff.rfl
/-- Reflexivity of `SimpletIso`. -/
theorem SimpletIso.refl (K : AbstractSimplicialComplex V) (s : Finset V) :
    SimpletIso K s K s :=
  ⟨PreAbstractSimplicialComplex.SimplicialEquiv.refl _⟩
/-- Symmetry of `SimpletIso`. -/
theorem SimpletIso.symm {K₁ : AbstractSimplicialComplex V₁} {s₁ : Finset V₁}
    {K₂ : AbstractSimplicialComplex V₂} {s₂ : Finset V₂}
    (h : SimpletIso K₁ s₁ K₂ s₂) : SimpletIso K₂ s₂ K₁ s₁ :=
  let ⟨e⟩ := h; ⟨e.symm⟩
/-- Transitivity of `SimpletIso`. -/
theorem SimpletIso.trans {K₁ : AbstractSimplicialComplex V₁} {s₁ : Finset V₁}
    {K₂ : AbstractSimplicialComplex V₂} {s₂ : Finset V₂}
    {K₃ : AbstractSimplicialComplex V₃} {s₃ : Finset V₃}
    (h₁₂ : SimpletIso K₁ s₁ K₂ s₂) (h₂₃ : SimpletIso K₂ s₂ K₃ s₃) :
    SimpletIso K₁ s₁ K₃ s₃ :=
  let ⟨e₁₂⟩ := h₁₂; let ⟨e₂₃⟩ := h₂₃; ⟨e₁₂.trans e₂₃⟩
/-- Simplet-isomorphic vertex sets have the same cardinality. -/
theorem SimpletIso.card_eq {K₁ : AbstractSimplicialComplex V₁} {s₁ : Finset V₁}
    {K₂ : AbstractSimplicialComplex V₂} {s₂ : Finset V₂}
    (h : SimpletIso K₁ s₁ K₂ s₂) : s₁.card = s₂.card := by
  obtain ⟨e⟩ := h; simpa using Fintype.card_congr e.toEquiv

/-- Every simplicial equivalence between abstract simplicial complexes induces a graph isomorphism
between their `1`-skeleta. -/
@[expose] def toOneSkeletonIso {α β : Type*} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    K.oneSkeleton ≃g L.oneSkeleton where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    classical
    by_cases huv : u = v
    · subst huv; simp
    · have hne : e u ≠ e v := (EquivLike.injective e).ne huv
      have hpair : ({u, v} : Finset α).map e.toEquiv.toEmbedding = {e u, e v} := by ext y; simp
      have hmem := e.map_mem_iff ({u, v} : Finset α)
      rw [hpair, mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex] at hmem
      simp [oneSkeleton_adj, huv, hne, hmem]

/-- Relabel an abstract simplicial complex `K` along an equivalence `e : α ≃ β` of vertex types. -/
def mapEquiv {α β : Type*} (K : AbstractSimplicialComplex α) (e : α ≃ β) :
    AbstractSimplicialComplex β where
  faces := {τ : Finset β | τ.map e.symm.toEmbedding ∈ K}
  isRelLowerSet_faces := by
    intro τ hτ
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces.prop_of_mem hτ), fun ρ hρτ hρne ↦ ?_⟩
    exact K.isRelLowerSet_faces.mem_of_le hτ (Finset.map_subset_map.mpr hρτ)
      (Finset.map_nonempty.mpr hρne)
  singleton_mem v := by
    simp only [Set.mem_ofPred_eq, Finset.map_singleton, Equiv.coe_toEmbedding]
    exact K.singleton_mem (e.symm v)
/-- Definitional expansion of `mapEquiv`. -/
theorem mapEquiv_def {α β : Type*} (K : AbstractSimplicialComplex α) (e : α ≃ β) :
    (mapEquiv K e).faces = {τ : Finset β | τ.map e.symm.toEmbedding ∈ K} := by rfl
/-- Membership characterization for `mapEquiv K e`. -/
@[simp, grind =] theorem mem_mapEquiv_iff {α β : Type*} {K : AbstractSimplicialComplex α}
    {e : α ≃ β} {τ : Finset β} :
    τ ∈ mapEquiv K e ↔ τ.map e.symm.toEmbedding ∈ K := Iff.rfl

/-- Canonical simplicial equivalence from `K` to `mapEquiv K e`. -/
def simplicialEquivMapEquiv {α β : Type*} (K : AbstractSimplicialComplex α) (e : α ≃ β) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex (mapEquiv K e).toPreAbstractSimplicialComplex where
  toEquiv := e
  map_mem_iff' σ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex, mem_mapEquiv_iff]
    have hmap : (σ.map e.toEmbedding).map e.symm.toEmbedding = σ := by ext x; simp
    rw [hmap]

/-- Graph isomorphism between `K.oneSkeleton` and `(mapEquiv K e).oneSkeleton`. -/
@[expose] def oneSkeletonMapEquivIso {α β : Type*} (K : AbstractSimplicialComplex α) (e : α ≃ β) :
    K.oneSkeleton ≃g (mapEquiv K e).oneSkeleton :=
  toOneSkeletonIso (simplicialEquivMapEquiv K e)

/-- Pointwise evaluation of `oneSkeletonMapEquivIso`. -/
@[simp, grind =] theorem oneSkeletonMapEquivIso_apply {α β : Type*}
    (K : AbstractSimplicialComplex α) (e : α ≃ β) (x : α) :
    oneSkeletonMapEquivIso K e x = e x := by rfl

/-- Canonical finite model type of connected abstract simplicial complexes on `Fin k` for
`2 ≤ k ≤ m`. -/
@[expose] def SimpletModel (m : ℕ) : Type :=
  Σ k : Finset.Icc 2 m, {L : AbstractSimplicialComplex (Fin k.1) // L.oneSkeleton.Connected}

/-- Finite type instance on `SimpletModel m`. -/
noncomputable instance instFintypeSimpletModel (m : ℕ) : Fintype (SimpletModel m) := by
  let _ : ∀ k : Finset.Icc 2 m, Fintype (AbstractSimplicialComplex (Fin k.1)) := fun k ↦
    let _ := Classical.decEq (Fin k.1)
    let _ := Classical.decEq (Finset (Fin k.1))
    Fintype.ofInjective
      (fun K : AbstractSimplicialComplex (Fin k.1) ↦ (K : Set (Finset (Fin k.1))))
      SetLike.coe_injective
  let _ := Classical.propDecidable
  exact Sigma.instFintype

/-- Equivalence relation on `SimpletModel m` identifying two connected complexes on `Fin k₁` and
`Fin k₂` whenever they are simplicially equivalent. -/
@[expose] def simpletModelSetoid (m : ℕ) : Setoid (SimpletModel m) where
  r x y := Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
    x.2.1.toPreAbstractSimplicialComplex y.2.1.toPreAbstractSimplicialComplex)
  iseqv := {
    refl := fun _ ↦ ⟨PreAbstractSimplicialComplex.SimplicialEquiv.refl _⟩
    symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
    trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩
  }

/-- An isomorphism class of simplets with at most `m` vertices. -/
@[expose] def SimpletType (m : ℕ) : Type := Quotient (simpletModelSetoid m)

/-- Finite type instance on `SimpletType m`. -/
noncomputable instance instFintypeSimpletType (m : ℕ) : Fintype (SimpletType m) :=
  @Quotient.fintype _ _ (simpletModelSetoid m) (Classical.decRel _)

/-- Classical decidable equality on `SimpletType m`. -/
noncomputable instance instDecidableEqSimpletType (m : ℕ) : DecidableEq (SimpletType m) :=
  Classical.decEq _

/-- The number $N_m$ of simplet types with at least `2` and at most `m` vertices. -/
noncomputable def simpletTypeCount (m : ℕ) : ℕ := Fintype.card (SimpletType m)
/-- Definitional expansion of `simpletTypeCount`. -/
theorem simpletTypeCount_def (m : ℕ) : simpletTypeCount m = Fintype.card (SimpletType m) := by rfl

section Classifier
variable [Fintype V] [Fintype V₁] [Fintype V₂]

/-- The canonical model in `SimpletModel m` attached to a bounded simplet `s : Simplet K m` by
transporting `inducedComplex K s.val` along `s.val.equivFin : s.val ≃ Fin s.val.card`. -/
noncomputable def simpletModelOf (K : AbstractSimplicialComplex V) {m : ℕ}
    (s : Simplet K m) : SimpletModel m :=
  have hs : IsBoundedSimplet K m s.val := s.isBoundedSimplet
  ⟨⟨s.val.card, Finset.mem_Icc.mpr ⟨hs.two_le_card, hs.card_le⟩⟩,
    ⟨mapEquiv (inducedComplex K s.val) s.val.equivFin,
      (oneSkeletonMapEquivIso (inducedComplex K s.val) s.val.equivFin).connected_iff.mp
        (connected_oneSkeleton_inducedComplex_iff.mpr hs.isConnectedSet)⟩⟩

/-- The simplet type in `SimpletType m` of a bounded simplet `s : Simplet K m`. -/
noncomputable def simpletTypeOf (K : AbstractSimplicialComplex V) {m : ℕ}
    (s : Simplet K m) : SimpletType m :=
  Quotient.mk (simpletModelSetoid m) (simpletModelOf K s)
/-- Definitional expansion of `simpletTypeOf`. -/
theorem simpletTypeOf_def (K : AbstractSimplicialComplex V) {m : ℕ} (s : Simplet K m) :
    simpletTypeOf K s = Quotient.mk (simpletModelSetoid m) (simpletModelOf K s) := by rfl

/-- Fundamental classifier theorem across two complexes: two simplets `s₁ : Simplet K₁ m` and
`s₂ : Simplet K₂ m` have the same `simpletTypeOf` if and only if their induced subcomplexes are
simplicially isomorphic (`SimpletIso K₁ s₁.val K₂ s₂.val`). -/
theorem simpletTypeOf_eq_simpletTypeOf_iff {K₁ : AbstractSimplicialComplex V₁}
    {K₂ : AbstractSimplicialComplex V₂} {m : ℕ}
    (s₁ : Simplet K₁ m) (s₂ : Simplet K₂ m) :
    simpletTypeOf K₁ s₁ = simpletTypeOf K₂ s₂ ↔ SimpletIso K₁ s₁.val K₂ s₂.val := by
  change Quotient.mk (simpletModelSetoid m) (simpletModelOf K₁ s₁) =
    Quotient.mk (simpletModelSetoid m) (simpletModelOf K₂ s₂) ↔ _
  rw [Quotient.eq]
  change Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
    (mapEquiv (inducedComplex K₁ s₁.val) s₁.val.equivFin).toPreAbstractSimplicialComplex
    (mapEquiv (inducedComplex K₂ s₂.val) s₂.val.equivFin).toPreAbstractSimplicialComplex) ↔ _
  let e₁ := simplicialEquivMapEquiv (inducedComplex K₁ s₁.val) s₁.val.equivFin
  let e₂ := simplicialEquivMapEquiv (inducedComplex K₂ s₂.val) s₂.val.equivFin
  exact ⟨fun ⟨e⟩ ↦ ⟨(e₁.trans e).trans e₂.symm⟩, fun ⟨e⟩ ↦ ⟨(e₁.symm.trans e).trans e₂⟩⟩

/-- Fundamental classifier theorem on a single complex `K`: two simplets `s₁, s₂ : Simplet K m`
have the same `simpletTypeOf` if and only if `SimpletIso K s₁.val K s₂.val`. -/
theorem simpletTypeOf_eq_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    (s₁ s₂ : Simplet K m) :
    simpletTypeOf K s₁ = simpletTypeOf K s₂ ↔ SimpletIso K s₁.val K s₂.val :=
  simpletTypeOf_eq_simpletTypeOf_iff s₁ s₂

/-- A bounded simplet `s : Simplet K m` has type `Quotient.mk (simpletModelSetoid m) M` if and
only if its induced subcomplex `inducedComplex K s.val` is simplicially equivalent to `M.2.1`. -/
theorem simpletTypeOf_eq_mk_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    (s : Simplet K m) (M : SimpletModel m) :
    simpletTypeOf K s = Quotient.mk (simpletModelSetoid m) M ↔
      Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
        (inducedComplex K s.val).toPreAbstractSimplicialComplex
        M.2.1.toPreAbstractSimplicialComplex) := by
  change Quotient.mk (simpletModelSetoid m) (simpletModelOf K s) =
    Quotient.mk (simpletModelSetoid m) M ↔ _
  rw [Quotient.eq]
  change Nonempty (PreAbstractSimplicialComplex.SimplicialEquiv
    (mapEquiv (inducedComplex K s.val) s.val.equivFin).toPreAbstractSimplicialComplex
    M.2.1.toPreAbstractSimplicialComplex) ↔ _
  let e₁ := simplicialEquivMapEquiv (inducedComplex K s.val) s.val.equivFin
  exact ⟨fun ⟨e⟩ ↦ ⟨e₁.trans e⟩, fun ⟨e⟩ ↦ ⟨e₁.symm.trans e⟩⟩

/-- The simplet set $\mathcal{S}_{\mathcal{K}}(i)$ of all `m`-bounded simplets of `K` of type
`i : SimpletType m`. -/
noncomputable def simpletsOfType (K : AbstractSimplicialComplex V) {m : ℕ}
    (i : SimpletType m) : Finset (Simplet K m) :=
  Finset.univ.filter fun s ↦ simpletTypeOf K s = i
/-- Definitional expansion of `simpletsOfType`. -/
theorem simpletsOfType_def (K : AbstractSimplicialComplex V) {m : ℕ} (i : SimpletType m) :
    simpletsOfType K i = Finset.univ.filter fun s ↦ simpletTypeOf K s = i := by rfl
/-- Membership characterization for `simpletsOfType K i`. -/
@[simp, grind =] theorem mem_simpletsOfType_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    {i : SimpletType m} {s : Simplet K m} :
    s ∈ simpletsOfType K i ↔ simpletTypeOf K s = i := by simp [simpletsOfType_def]
/-- Every simplet `s : Simplet K m` belongs to the simplet set of its own type. -/
theorem mem_simpletsOfType_self (K : AbstractSimplicialComplex V) {m : ℕ}
    (s : Simplet K m) : s ∈ simpletsOfType K (simpletTypeOf K s) :=
  mem_simpletsOfType_iff.mpr rfl

/-- Simplet sets of distinct simplet types `i ≠ j` are disjoint. -/
theorem disjoint_simpletsOfType {K : AbstractSimplicialComplex V} {m : ℕ}
    {i j : SimpletType m} (hij : i ≠ j) :
    Disjoint (simpletsOfType K i) (simpletsOfType K j) :=
  Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((mem_simpletsOfType_iff.mp hi).symm.trans (mem_simpletsOfType_iff.mp hj))

/-- The simplet sets `simpletsOfType K i` cover all of `Finset.univ : Finset (Simplet K m)`. -/
@[simp] theorem biUnion_simpletsOfType (K : AbstractSimplicialComplex V) (m : ℕ) :
    (Finset.univ : Finset (SimpletType m)).biUnion (simpletsOfType K) = Finset.univ := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_simpletsOfType_iff, true_and, iff_true]
  exact ⟨simpletTypeOf K s, rfl⟩

/-- The cardinalities of the simplet sets $\mathcal{S}_{\mathcal{K}}(i)$ sum to
$|\mathcal{S}_{\mathcal{K}}^m|$. -/
@[simp] theorem sum_card_simpletsOfType (K : AbstractSimplicialComplex V) (m : ℕ) :
    (∑ i : SimpletType m, (simpletsOfType K i).card) = (simplets K m).card := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ disjoint_simpletsOfType hij),
    biUnion_simpletsOfType, Finset.card_univ, card_simplet]

end Classifier
end InducedAndTypes

/-! ### 3. Simplet Frequency Distribution (SFD) Vector -/

section SFDVector
variable {V : Type*} [Fintype V]

/-- The **Simplet Frequency Distribution (SFD) vector** $\phi_{\mathcal{K}}(i)$ of an abstract
simplicial complex `K` at vertex bound `m`, defined as
$|\mathcal{S}_{\mathcal{K}}(i)| / \sum_{j=1}^{N_m} |\mathcal{S}_{\mathcal{K}}(j)|$. -/
noncomputable def sfdVector (K : AbstractSimplicialComplex V) {m : ℕ}
    (i : SimpletType m) : ℝ :=
  ((simpletsOfType K i).card : ℝ) / (∑ j : SimpletType m, ((simpletsOfType K j).card : ℝ))
/-- Definitional expansion of `sfdVector`. -/
theorem sfdVector_def (K : AbstractSimplicialComplex V) {m : ℕ} (i : SimpletType m) :
    sfdVector K i =
      ((simpletsOfType K i).card : ℝ) / (∑ j : SimpletType m, ((simpletsOfType K j).card : ℝ)) := by
  rfl
/-- The denominator of `sfdVector K i` simplifies to `((simplets K m).card : ℝ)`. -/
theorem sfdVector_eq_div_card_simplets (K : AbstractSimplicialComplex V) {m : ℕ}
    (i : SimpletType m) :
    sfdVector K i = ((simpletsOfType K i).card : ℝ) / ((simplets K m).card : ℝ) := by
  rw [sfdVector_def, ← Nat.cast_sum, sum_card_simpletsOfType]
/-- Every coordinate of the SFD vector is nonnegative. -/
theorem sfdVector_nonneg (K : AbstractSimplicialComplex V) {m : ℕ} (i : SimpletType m) :
    0 ≤ sfdVector K i :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Every coordinate of the SFD vector is at most `1`. -/
theorem sfdVector_le_one (K : AbstractSimplicialComplex V) {m : ℕ} (i : SimpletType m) :
    sfdVector K i ≤ 1 := by
  rw [sfdVector_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (f := fun j : SimpletType m ↦ ((simpletsOfType K j).card : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Whenever `K` has at least one `m`-bounded simplet, the coordinates of `sfdVector K` sum to
`1`. -/
theorem sum_sfdVector_eq_one {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) :
    (∑ i : SimpletType m, sfdVector K i) = 1 := by
  simp_rw [sfdVector_eq_div_card_simplets, ← Finset.sum_div, ← Nat.cast_sum,
    sum_card_simpletsOfType]
  exact div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-- Whenever `K` has at least one `m`-bounded simplet, `sfdVector K` is a probability distribution
on `SimpletType m`. -/
theorem isProbDist_sfdVector {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) :
    ProbabilityTheory.IsProbDist (sfdVector K (m := m)) :=
  ⟨sfdVector_nonneg K, sum_sfdVector_eq_one hne⟩

end SFDVector

/-! ### 4. Basic Simplet Type Counts ($N_2 = 1$ and $N_m \ge 4$) -/

section BasicCounts

private lemma eq_top_of_connected_oneSkeleton_fin_two
    (L : AbstractSimplicialComplex (Fin 2)) (hconn : L.oneSkeleton.Connected) : L = ⊤ := by
  refine le_antisymm le_top fun σ hσ ↦ ?_
  have hne : σ.Nonempty := TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ
  obtain ⟨p⟩ := hconn 0 1
  have hadj01 : L.oneSkeleton.Adj 0 1 := by
    cases p with
    | @cons _ u _ hadj _ =>
      have hu : u = 1 := by
        fin_cases u
        · exact (L.oneSkeleton.loopless.irrefl 0 hadj).elim
        · rfl
      exact hu ▸ hadj
  have huniv : (Finset.univ : Finset (Fin 2)) ∈ L := by
    have heq : ({(0 : Fin 2), 1} : Finset (Fin 2)) = Finset.univ := by decide
    exact heq ▸ (oneSkeleton_adj.mp hadj01).2
  exact L.isRelLowerSet_faces.mem_of_le huniv (Finset.subset_univ σ) hne

/-- There is a unique `2`-vertex simplet type ($N_2 = 1$), namely the single edge. -/
@[simp] theorem simpletTypeCount_two : simpletTypeCount 2 = 1 := by
  rw [simpletTypeCount_def]
  have huniq : Unique (SimpletModel 2) := {
    default := ⟨⟨2, by simp⟩, ⟨⊤, by simp⟩⟩
    uniq := fun ⟨⟨k, hk⟩, ⟨L, hL⟩⟩ ↦ by
      have hk2 : k = 2 := by rw [Finset.mem_Icc] at hk; omega
      subst hk2; congr 1
      exact Subtype.ext (eq_top_of_connected_oneSkeleton_fin_two L hL)
  }
  have hq : Unique (SimpletType 2) :=
    @Quotient.instUniqueQuotient _ (simpletModelSetoid 2) huniq
  exact @Fintype.card_unique (SimpletType 2) hq _

private noncomputable def faceCard {α : Type*} [Fintype α]
    (L : AbstractSimplicialComplex α) : ℕ :=
  (@Finset.filter (Finset α) (· ∈ L) (Classical.decPred _) Finset.univ).card

private lemma faceCard_eq_of_simplicialEquiv {α β : Type*} [Fintype α] [Fintype β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (e : PreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    faceCard K = faceCard L := by
  classical
  unfold faceCard
  refine Finset.card_bij (fun σ _ ↦ σ.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, (e.map_mem_iff σ).mpr hσ.2⟩
  · intro σ₁ _ σ₂ _ hmap
    exact Finset.map_injective e.toEquiv.toEmbedding hmap
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    refine ⟨τ.map e.toEquiv.symm.toEmbedding, ?_, by ext y; simp⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (e.symm.map_mem_iff τ).mpr hτ.2⟩

private noncomputable def simpletTypeProfile {m : ℕ} : SimpletType m → ℕ × ℕ :=
  Quotient.lift (fun M : SimpletModel m ↦ (M.1.1, faceCard M.2.1))
    (fun _ _ ⟨e⟩ ↦ Prod.ext (by simpa using Fintype.card_congr e.toEquiv)
      (faceCard_eq_of_simplicialEquiv e))

/-- The `2`-vertex single-edge simplet model on `Fin 2`, for `3 ≤ m`. -/
@[expose] def edgeSimpletModel {m : ℕ} (hm : 3 ≤ m) : SimpletModel m :=
  ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, ⟨⊤, by simp⟩⟩

/-- The `3`-vertex path simplet model $P_3$ on `Fin 3`, for `3 ≤ m`. -/
@[expose] def pathThreeSimpletModel {m : ℕ} (hm : 3 ≤ m) : SimpletModel m :=
  ⟨⟨3, Finset.mem_Icc.mpr ⟨by omega, hm⟩⟩,
    ⟨(SimpleGraph.pathGraph 3).cliqueComplex, by
      rw [SimpleGraph.oneSkeleton_cliqueComplex, SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨0, fun v ↦ ?_⟩
      fin_cases v
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.pathGraph 3).Adj 0 1)
      · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.pathGraph 3).Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.pathGraph 3).Adj 1 2))⟩⟩

/-- The `3`-vertex hollow triangle simplet model $\partial \Delta^2$ on `Fin 3`, for `3 ≤ m`. -/
@[expose] def hollowTriangleSimpletModel {m : ℕ} (hm : 3 ≤ m) : SimpletModel m :=
  ⟨⟨3, Finset.mem_Icc.mpr ⟨by omega, hm⟩⟩,
    ⟨simplexBoundaryUniv (Fin 3), by rw [oneSkeleton_simplexBoundaryUniv_fin_three]; simp⟩⟩

/-- The `3`-vertex filled triangle simplet model $\Delta^2$ on `Fin 3`, for `3 ≤ m`. -/
@[expose] def filledTriangleSimpletModel {m : ℕ} (hm : 3 ≤ m) : SimpletModel m :=
  ⟨⟨3, Finset.mem_Icc.mpr ⟨by omega, hm⟩⟩, ⟨⊤, by simp⟩⟩

/-- The `2`-vertex single-edge simplet type in `SimpletType m`, for `3 ≤ m`. -/
@[expose] def edgeSimpletType {m : ℕ} (hm : 3 ≤ m) : SimpletType m :=
  Quotient.mk (simpletModelSetoid m) (edgeSimpletModel hm)
/-- The `3`-vertex path simplet type $P_3$ in `SimpletType m`, for `3 ≤ m`. -/
@[expose] def pathThreeSimpletType {m : ℕ} (hm : 3 ≤ m) : SimpletType m :=
  Quotient.mk (simpletModelSetoid m) (pathThreeSimpletModel hm)
/-- The `3`-vertex hollow triangle simplet type $\partial \Delta^2$ in `SimpletType m`, for
`3 ≤ m`. -/
@[expose] def hollowTriangleSimpletType {m : ℕ} (hm : 3 ≤ m) : SimpletType m :=
  Quotient.mk (simpletModelSetoid m) (hollowTriangleSimpletModel hm)
/-- The `3`-vertex filled triangle simplet type $\Delta^2$ in `SimpletType m`, for `3 ≤ m`. -/
@[expose] def filledTriangleSimpletType {m : ℕ} (hm : 3 ≤ m) : SimpletType m :=
  Quotient.mk (simpletModelSetoid m) (filledTriangleSimpletModel hm)

private lemma simpletTypeProfile_edge {m : ℕ} (hm : 3 ≤ m) :
    simpletTypeProfile (edgeSimpletType hm) = (2, 3) := by
  change (2, faceCard (⊤ : AbstractSimplicialComplex (Fin 2))) = (2, 3); congr 1
  have heq : @Finset.filter (Finset (Fin 2))
      (· ∈ (⊤ : AbstractSimplicialComplex (Fin 2))) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun σ : Finset (Fin 2) ↦ σ.Nonempty) := by
    ext σ; simp [TauCeti.AbstractSimplicialComplex.mem_top_iff]
  unfold faceCard; rw [heq]; decide

private lemma simpletTypeProfile_pathThree {m : ℕ} (hm : 3 ≤ m) :
    simpletTypeProfile (pathThreeSimpletType hm) = (3, 5) := by
  change (3, faceCard (SimpleGraph.pathGraph 3).cliqueComplex) = (3, 5); congr 1
  have heq : @Finset.filter (Finset (Fin 3))
      (· ∈ (SimpleGraph.pathGraph 3).cliqueComplex) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun σ : Finset (Fin 3) ↦
        σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (SimpleGraph.pathGraph 3).Adj u v) := by
    ext σ; simp [SimpleGraph.mem_cliqueComplex_iff, SimpleGraph.isClique_iff, Set.Pairwise]
  unfold faceCard; rw [heq]; decide

private lemma simpletTypeProfile_hollowTriangle {m : ℕ} (hm : 3 ≤ m) :
    simpletTypeProfile (hollowTriangleSimpletType hm) = (3, 6) := by
  change (3, faceCard (simplexBoundaryUniv (Fin 3))) = (3, 6); congr 1
  have heq : @Finset.filter (Finset (Fin 3))
      (· ∈ simplexBoundaryUniv (Fin 3)) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun σ : Finset (Fin 3) ↦ σ.Nonempty ∧ σ ⊂ Finset.univ) := by
    ext σ; simp [mem_simplexBoundaryUniv_iff]
  unfold faceCard; rw [heq]; decide

private lemma simpletTypeProfile_filledTriangle {m : ℕ} (hm : 3 ≤ m) :
    simpletTypeProfile (filledTriangleSimpletType hm) = (3, 7) := by
  change (3, faceCard (⊤ : AbstractSimplicialComplex (Fin 3))) = (3, 7); congr 1
  have heq : @Finset.filter (Finset (Fin 3))
      (· ∈ (⊤ : AbstractSimplicialComplex (Fin 3))) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun σ : Finset (Fin 3) ↦ σ.Nonempty) := by
    ext σ; simp [TauCeti.AbstractSimplicialComplex.mem_top_iff]
  unfold faceCard; rw [heq]; decide

/-- For every `m ≥ 3`, there are at least `4` distinct simplet types ($N_m \ge 4$, witnessed by the
single edge, the `3`-vertex path $P_3$, the hollow triangle $\partial \Delta^2$, and the filled
triangle $\Delta^2$). -/
theorem four_le_simpletTypeCount_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    4 ≤ simpletTypeCount m := by
  rw [simpletTypeCount_def]
  let f : Fin 4 → SimpletType m
    | 0 => edgeSimpletType hm
    | 1 => pathThreeSimpletType hm
    | 2 => hollowTriangleSimpletType hm
    | 3 => filledTriangleSimpletType hm
  have hprof : ∀ i : Fin 4, simpletTypeProfile (f i) =
      match i with | 0 => (2, 3) | 1 => (3, 5) | 2 => (3, 6) | 3 => (3, 7) := by
    intro i; fin_cases i
    · exact simpletTypeProfile_edge hm
    · exact simpletTypeProfile_pathThree hm
    · exact simpletTypeProfile_hollowTriangle hm
    · exact simpletTypeProfile_filledTriangle hm
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hp := congrArg simpletTypeProfile hij
    rw [hprof i, hprof j] at hp
    fin_cases i <;> fin_cases j <;> first | rfl | cases hp
  simpa using Fintype.card_le_of_injective f hinj

/-- For every `m ≥ 3`, there are at least `2` distinct simplet types ($N_m \ge 2$). -/
theorem two_le_simpletTypeCount_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ simpletTypeCount m :=
  le_trans (by decide : 2 ≤ 4) (four_le_simpletTypeCount_of_three_le hm)

end BasicCounts

/-! ### 5. VC Dimension of Simplet Sets (Theorem 3.1) -/

section VCDimension
variable {V : Type*} [Fintype V]

/-- The family $\mathcal{R} = \{\mathcal{S}_{\mathcal{K}}(i) \mid 1 \le i \le N_m\}$ of simplet
sets on $D = \mathcal{S}_{\mathcal{K}}^m$ (`Simplet K m`), viewed as a `Set (Set (Simplet K m))`.
-/
noncomputable def simpletSetFamily (K : AbstractSimplicialComplex V) (m : ℕ) :
    Set (Set (Simplet K m)) :=
  Set.range fun i : SimpletType m ↦ (simpletsOfType K i : Set (Simplet K m))
/-- Definitional expansion of `simpletSetFamily`. -/
theorem simpletSetFamily_def (K : AbstractSimplicialComplex V) (m : ℕ) :
    simpletSetFamily K m =
      Set.range fun i : SimpletType m ↦ (simpletsOfType K i : Set (Simplet K m)) := by rfl
/-- Membership characterization for `simpletSetFamily K m`. -/
@[simp, grind =] theorem mem_simpletSetFamily_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    {C : Set (Simplet K m)} :
    C ∈ simpletSetFamily K m ↔ ∃ i : SimpletType m, (simpletsOfType K i : Set (Simplet K m)) = C :=
  Iff.rfl

/-- The finite family $\mathcal{R} = \{\mathcal{S}_{\mathcal{K}}(i) \mid 1 \le i \le N_m\}$ of
simplet sets on $D = \mathcal{S}_{\mathcal{K}}^m$ (`Simplet K m`), viewed as a
`Finset (Finset (Simplet K m))`. -/
noncomputable def simpletFinsetFamily (K : AbstractSimplicialComplex V) (m : ℕ) :
    Finset (Finset (Simplet K m)) :=
  Finset.univ.image (simpletsOfType K)
/-- Definitional expansion of `simpletFinsetFamily`. -/
theorem simpletFinsetFamily_def (K : AbstractSimplicialComplex V) (m : ℕ) :
    simpletFinsetFamily K m = Finset.univ.image (simpletsOfType K) := by rfl
/-- Membership characterization for `simpletFinsetFamily K m`. -/
@[simp, grind =] theorem mem_simpletFinsetFamily_iff {K : AbstractSimplicialComplex V} {m : ℕ}
    {A : Finset (Simplet K m)} :
    A ∈ simpletFinsetFamily K m ↔ ∃ i : SimpletType m, simpletsOfType K i = A := by
  simp [simpletFinsetFamily_def]

/-- No subset $X \subseteq \mathcal{S}_{\mathcal{K}}^m$ with $|X| > 1$ can be shattered by
`simpletSetFamily K m`. -/
theorem not_shattersSet_simpletSetFamily_of_one_lt_card {K : AbstractSimplicialComplex V} {m : ℕ}
    {X : Finset (Simplet K m)} (hX : 1 < X.card) :
    ¬ ProbabilityTheory.ShattersSet (simpletSetFamily K m) (X : Set (Simplet K m)) := by
  intro hshat
  obtain ⟨s₁, s₂, hs₁X, hs₂X, hne⟩ := Finset.one_lt_card_iff.mp hX
  by_cases htype : simpletTypeOf K s₁ = simpletTypeOf K s₂
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hshat (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hs₁X))
    have hs₁_in : s₁ ∈ (X : Set (Simplet K m)) ∩ (simpletsOfType K i : Set (Simplet K m)) :=
      hi.symm ▸ Set.mem_singleton s₁
    have hi_eq : simpletTypeOf K s₁ = i :=
      mem_simpletsOfType_iff.mp (Finset.mem_coe.mp hs₁_in.2)
    have hs₂_in : s₂ ∈ (X : Set (Simplet K m)) ∩ (simpletsOfType K i : Set (Simplet K m)) :=
      ⟨Finset.mem_coe.mpr hs₂X,
        Finset.mem_coe.mpr (mem_simpletsOfType_iff.mpr (htype.symm.trans hi_eq))⟩
    rw [hi, Set.mem_singleton_iff] at hs₂_in
    exact hne hs₂_in.symm
  · have hsub : ({s₁, s₂} : Set (Simplet K m)) ⊆ (X : Set (Simplet K m)) := by
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Finset.mem_coe.mpr hs₁X, Finset.mem_coe.mpr hs₂X⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hshat hsub
    have hs₁_in : s₁ ∈ (X : Set (Simplet K m)) ∩ (simpletsOfType K i : Set (Simplet K m)) :=
      hi.symm ▸ Set.mem_insert s₁ {s₂}
    have hs₂_in : s₂ ∈ (X : Set (Simplet K m)) ∩ (simpletsOfType K i : Set (Simplet K m)) :=
      hi.symm ▸ Set.mem_insert_of_mem s₁ (Set.mem_singleton s₂)
    have hi₁ : simpletTypeOf K s₁ = i :=
      mem_simpletsOfType_iff.mp (Finset.mem_coe.mp hs₁_in.2)
    have hi₂ : simpletTypeOf K s₂ = i :=
      mem_simpletsOfType_iff.mp (Finset.mem_coe.mp hs₂_in.2)
    exact htype (hi₁.trans hi₂.symm)

/-- No subset $X \subseteq \mathcal{S}_{\mathcal{K}}^m$ with $|X| > 1$ can be shattered by
`simpletFinsetFamily K m`. -/
theorem not_shatters_simpletFinsetFamily_of_one_lt_card {K : AbstractSimplicialComplex V} {m : ℕ}
    {X : Finset (Simplet K m)} (hX : 1 < X.card) :
    ¬ (simpletFinsetFamily K m).Shatters X := by
  intro hshat
  refine not_shattersSet_simpletSetFamily_of_one_lt_card hX fun T hTX ↦ ?_
  let U : Finset (Simplet K m) := @Finset.filter _ (· ∈ T) (Classical.decPred _) X
  have hUX : U ⊆ X := @Finset.filter_subset _ (· ∈ T) (Classical.decPred _) X
  obtain ⟨A, hA, hXA⟩ := hshat hUX
  obtain ⟨i, rfl⟩ := mem_simpletFinsetFamily_iff.mp hA
  refine ⟨(simpletsOfType K i : Set (Simplet K m)), ⟨i, rfl⟩, ?_⟩
  have hcoe : (U : Set (Simplet K m)) = T := by
    ext s; simp only [U, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun hs ↦ ⟨Finset.mem_coe.mp (hTX hs), hs⟩⟩
  rw [← Finset.coe_inter, hXA, hcoe]

/-- The family `simpletSetFamily K m` of simplet sets has VC dimension at most `1`. -/
theorem hasVCDimLe_simpletSetFamily_one (K : AbstractSimplicialComplex V) (m : ℕ) :
    ProbabilityTheory.HasVCDimLe (simpletSetFamily K m) 1 :=
  ProbabilityTheory.hasVCDimLe_iff_forall_card_gt.mpr fun _ hX ↦
    not_shattersSet_simpletSetFamily_of_one_lt_card hX

/-- The finite family `simpletFinsetFamily K m` of simplet sets has VC dimension at most `1`. -/
theorem vcDim_simpletFinsetFamily_le_one (K : AbstractSimplicialComplex V) (m : ℕ) :
    (simpletFinsetFamily K m).vcDim ≤ 1 := by
  rw [Finset.vcDim]
  refine Finset.sup_le fun X hX ↦ ?_
  by_contra! hgt
  exact not_shatters_simpletFinsetFamily_of_one_lt_card hgt (Finset.mem_shatterer.mp hX)

/-- For `m ≥ 3`, every singleton `{s}` in `Simplet K m` is shattered by `simpletSetFamily K m`. -/
theorem shattersSet_simpletSetFamily_singleton {K : AbstractSimplicialComplex V} {m : ℕ}
    (hm : 3 ≤ m) (s : Simplet K m) :
    ProbabilityTheory.ShattersSet (simpletSetFamily K m) ({s} : Set (Simplet K m)) := by
  have : Nontrivial (SimpletType m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (two_le_simpletTypeCount_of_three_le hm)
  obtain ⟨j, hj⟩ := exists_ne (simpletTypeOf K s)
  intro T hT
  rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
  · refine ⟨(simpletsOfType K j : Set (Simplet K m)), ⟨j, rfl⟩, ?_⟩
    rw [Set.singleton_inter_eq_empty, Finset.mem_coe, mem_simpletsOfType_iff]
    exact hj.symm
  · refine ⟨(simpletsOfType K (simpletTypeOf K s) : Set (Simplet K m)),
      ⟨simpletTypeOf K s, rfl⟩, ?_⟩
    rw [Set.inter_eq_left, Set.singleton_subset_iff, Finset.mem_coe]
    exact mem_simpletsOfType_self K s

/-- For `m ≥ 3`, every singleton `{s}` in `Simplet K m` is shattered by
`simpletFinsetFamily K m`. -/
theorem shatters_simpletFinsetFamily_singleton {K : AbstractSimplicialComplex V} {m : ℕ}
    (hm : 3 ≤ m) (s : Simplet K m) :
    (simpletFinsetFamily K m).Shatters {s} := by
  have : Nontrivial (SimpletType m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (two_le_simpletTypeCount_of_three_le hm)
  obtain ⟨j, hj⟩ := exists_ne (simpletTypeOf K s)
  intro T hT
  rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
  · refine ⟨simpletsOfType K j, mem_simpletFinsetFamily_iff.mpr ⟨j, rfl⟩, ?_⟩
    rw [Finset.singleton_inter_of_notMem]
    rw [mem_simpletsOfType_iff]
    exact hj.symm
  · refine ⟨simpletsOfType K (simpletTypeOf K s),
      mem_simpletFinsetFamily_iff.mpr ⟨simpletTypeOf K s, rfl⟩, ?_⟩
    rw [Finset.inter_eq_left, Finset.singleton_subset_iff]
    exact mem_simpletsOfType_self K s

/-- When `simplets K m` is nonempty and `3 ≤ m`, the family `simpletFinsetFamily K m` of simplet
sets has exact VC dimension `1`. -/
theorem vcDim_simpletFinsetFamily_eq_one {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) (hm : 3 ≤ m) :
    (simpletFinsetFamily K m).vcDim = 1 := by
  refine le_antisymm (vcDim_simpletFinsetFamily_le_one K m) ?_
  obtain ⟨s₀, hs₀⟩ := hne
  have hshat := shatters_simpletFinsetFamily_singleton hm (⟨s₀, hs₀⟩ : Simplet K m)
  simpa using hshat.card_le_vcDim

/-- When `simplets K m` is nonempty and `3 ≤ m`, `simpletSetFamily K m` does not have VC dimension
at most `0`. -/
theorem not_hasVCDimLe_simpletSetFamily_zero {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) (hm : 3 ≤ m) :
    ¬ ProbabilityTheory.HasVCDimLe (simpletSetFamily K m) 0 := by
  intro hvc
  obtain ⟨s₀, hs₀⟩ := hne
  let s : Simplet K m := ⟨s₀, hs₀⟩
  exact hvc {s} (Finset.card_singleton s)
    (by simpa using shattersSet_simpletSetFamily_singleton hm s)

/-- Boundary case $m = 2$: because $N_2 = 1$, `simpletFinsetFamily K 2` is a singleton family and
has VC dimension `0`. -/
@[simp] theorem vcDim_simpletFinsetFamily_two (K : AbstractSimplicialComplex V) :
    (simpletFinsetFamily K 2).vcDim = 0 := by
  have hcard : Fintype.card (SimpletType 2) = 1 := simpletTypeCount_two
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have huniv : (Finset.univ : Finset (SimpletType 2)) = {i₀} := by ext i; simp [hi₀ i]
  rw [simpletFinsetFamily_def, huniv, Finset.image_singleton, Finset.vcDim_singleton]

end VCDimension

/-! ### 5. Uniform Distribution on Bounded Simplets -/

section UniformDist
variable {V : Type*} [Fintype V]

/-- The uniform probability distribution $1 / |\mathcal{S}_{\mathcal{K}}^m|$ on `Simplet K m`. -/
noncomputable def simpletUniformDist (K : AbstractSimplicialComplex V) (m : ℕ) :
    Simplet K m → ℝ :=
  fun _ ↦ 1 / ((simplets K m).card : ℝ)

/-- Definitional expansion of `simpletUniformDist`. -/
theorem simpletUniformDist_def (K : AbstractSimplicialComplex V) (m : ℕ) :
    simpletUniformDist K m = fun _ ↦ 1 / ((simplets K m).card : ℝ) := by rfl

/-- Pointwise evaluation of `simpletUniformDist`. -/
@[simp, grind =] theorem simpletUniformDist_apply (K : AbstractSimplicialComplex V) (m : ℕ)
    (s : Simplet K m) :
    simpletUniformDist K m s = 1 / ((simplets K m).card : ℝ) := by rfl

/-- Strict positivity of `simpletUniformDist K m` when `simplets K m` is nonempty. -/
theorem simpletUniformDist_pos {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) (s : Simplet K m) :
    0 < simpletUniformDist K m s :=
  one_div_pos.mpr (Nat.cast_pos.mpr hne.card_pos)

/-- When `simplets K m` is nonempty, `simpletUniformDist K m` is a probability distribution. -/
theorem isProbDist_simpletUniformDist {K : AbstractSimplicialComplex V} {m : ℕ}
    (hne : (simplets K m).Nonempty) :
    ProbabilityTheory.IsProbDist (simpletUniformDist K m) := by
  refine ⟨fun s ↦ (simpletUniformDist_pos hne s).le, ?_⟩
  simp only [simpletUniformDist_apply, Finset.sum_const, Finset.card_univ, card_simplet,
    nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-- The minimum entry of `simpletUniformDist K m` is $1 / |\mathcal{S}_{\mathcal{K}}^m|$. -/
theorem inf'_simpletUniformDist (K : AbstractSimplicialComplex V) (m : ℕ)
    [Nonempty (Simplet K m)] :
    Finset.univ.inf' Finset.univ_nonempty (simpletUniformDist K m) =
      1 / ((simplets K m).card : ℝ) := by
  apply le_antisymm
  · obtain ⟨s⟩ := ‹Nonempty (Simplet K m)›
    exact Finset.inf'_le (f := simpletUniformDist K m) (Finset.mem_univ s)
  · exact Finset.le_inf' _ _ fun s _ ↦ le_rfl

end UniformDist

end Papers.arxiv_2402_16777
