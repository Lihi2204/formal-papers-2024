module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni Järvinen, Sándor Radeleczki, "The
   structure of rough sets defined by reflexive relations", arXiv:2412.10863,
   https://arxiv.org/abs/2412.10863, DOI: https://doi.org/10.1016/j.ijar.2025.109471. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompletePrime
public import Mathlib.Topology.AlexandrovDiscrete
public import Papers.arxiv_2412_10863.IrreduciblesAndAtoms
public import Papers.arxiv_2412_10863.RoughCore

/-!
# Spatiality, Alexandroff Topologies, and Complete Distributivity of Rough Completions

This module formalizes the remaining results of Section 4 (`rem:alex`, `Exa:ThreeExamples`,
`prop:spatial`, and `cor:spatial_reflexive`, lines 1153–1328 and 1609–1636) of Jouni Järvinen
and Sándor Radeleczki, *The structure of rough sets defined by reflexive relations*
(`arXiv:2412.10863`). It establishes spatiality and complete distributivity of the open-set lattice
of an Alexandrov-discrete topology, singleton neighborhood criteria and `(GC7)` spatiality transfer
for approximation lattices, the non-spatial dyadic example and quasiorder Alexandroff examples, the
spatiality characterization of `RoughDM R` generalized to arbitrary binary relations, and the
core-based characterization of spatial and completely distributive rough completions.

## Main declarations

- `RoughSet.opens_coe_sInf_eq_biInter`, `RoughSet.completeSupPrime_nhdsKer`,
  `RoughSet.setOf_completeSupIrred_opens_eq`, `RoughSet.alexandrovDiscrete_isSupSpatial`,
  `RoughSet.alexandrovDiscrete_completelyDistrib`: complete-lattice properties, complete
  join-primality of minimal open neighborhoods, complete join-irreducibles, spatiality, and
  complete distributivity for `TopologicalSpace.Opens U` on Alexandrov-discrete spaces.
- `RoughSet.isSupSpatial_upperApproxSet_iff`, `RoughSet.isSupSpatial_upperApproxSet_flip_iff`,
  `RoughSet.isSupSpatial_upperApproxSet_iff_lowerApproxSet_flip`,
  `RoughSet.isSupSpatial_upperApproxSet_flip_iff_lowerApproxSet`: singleton neighborhood
  characterizations of spatiality and `(GC7)` spatiality transfer across upper and lower
  approximation lattices.
- `RoughSet.not_isSupSpatial_upperApproxSet_flip_noJoinIrredRel`: non-spatiality of
  `UpperApproxSet (flip noJoinIrredRel)`.
- `RoughSet.quasiorderTopology`, `RoughSet.isAlexandrovDiscrete_quasiorderTopology`,
  `RoughSet.lowerApproxSet_eq_upperApproxSet_flip_of_quasiorder`,
  `RoughSet.lowerApproxSet_flip_eq_upperApproxSet_of_quasiorder`,
  `RoughSet.lowerApproxSetOrderIsoQuasiorderOpens`,
  `RoughSet.upperApproxSetFlipOrderIsoQuasiorderOpens`,
  `RoughSet.lowerApproxSetFlipOrderIsoQuasiorderFlipOpens`,
  `RoughSet.upperApproxSetOrderIsoQuasiorderFlipOpens`: Alexandroff topologies associated to
  quasiorders, coincidence of the approximation families, order isomorphisms onto open-set
  lattices, and resulting spatiality and complete distributivity.
- `RoughSet.completeSupIrred_roughDM_ofSet_singleton` and `RoughSet.isSupSpatial_roughDM_iff`:
  characterization of spatiality of `RoughDM R` as joint spatiality of `UpperApproxSet R` and
  `UpperApproxSet (flip R)`, proved for arbitrary binary relations.
- `RoughSet.isSupSpatial_and_completelyDistrib_roughDM_iff` and
  `RoughSet.isSupSpatial_and_completelyDistrib_roughDM_iff_exists_alexandrovOpens`: core-based
  and Alexandroff-topological characterizations of when `RoughDM R` is both spatial and completely
  distributive.

## Source correspondence

- `main.tex`, Section 4 (`\label{Sec:CompleteDistributivitity}`,
  lines 1153–1328 and 1609–1636):
  - `rem:alex` (a) (lines 1160–1182): `RoughSet.opens_coe_sInf_eq_biInter`,
    `RoughSet.completeSupPrime_nhdsKer`, `RoughSet.setOf_completeSupIrred_opens_eq`,
    `RoughSet.alexandrovDiscrete_isSupSpatial`, `RoughSet.alexandrovDiscrete_completelyDistrib`.
  - `rem:alex` (b) (lines 1183–1191): `RoughSet.isSupSpatial_upperApproxSet_iff`,
    `RoughSet.isSupSpatial_upperApproxSet_flip_iff`.
  - `Exa:ThreeExamples` (a) (lines 1194–1198):
    `RoughSet.not_isSupSpatial_upperApproxSet_flip_noJoinIrredRel`.
  - `Exa:ThreeExamples` (b) (lines 1200–1203): `RoughSet.quasiorderTopology`,
    `RoughSet.isOpen_quasiorderTopology_iff`,
    `RoughSet.isOpen_quasiorderTopology_iff_upperApprox_flip`,
    `RoughSet.isOpen_quasiorderTopology_iff_lowerApprox`,
    `RoughSet.isAlexandrovDiscrete_quasiorderTopology`,
    `RoughSet.lowerApproxSet_eq_upperApproxSet_flip_of_quasiorder`,
    `RoughSet.lowerApproxSet_flip_eq_upperApproxSet_of_quasiorder`,
    `RoughSet.lowerApproxSetOrderIsoQuasiorderOpens`,
    `RoughSet.upperApproxSetFlipOrderIsoQuasiorderOpens`,
    `RoughSet.lowerApproxSetFlipOrderIsoQuasiorderFlipOpens`,
    `RoughSet.upperApproxSetOrderIsoQuasiorderFlipOpens`,
    `RoughSet.isSupSpatial_upperApproxSet_of_quasiorder`,
    `RoughSet.isSupSpatial_upperApproxSet_flip_of_quasiorder`,
    `RoughSet.isSupSpatial_lowerApproxSet_of_quasiorder`,
    `RoughSet.isSupSpatial_lowerApproxSet_flip_of_quasiorder`,
    `RoughSet.completelyDistrib_upperApproxSet_of_quasiorder`,
    `RoughSet.completelyDistrib_upperApproxSet_flip_of_quasiorder`,
    `RoughSet.completelyDistrib_lowerApproxSet_of_quasiorder`,
    `RoughSet.completelyDistrib_lowerApproxSet_flip_of_quasiorder`,
    `RoughSet.completelyDistrib_roughDM_of_quasiorder`.
  - `prop:spatial` (lines 1208–1320, generalized to arbitrary `R`):
    `RoughSet.completeSupIrred_roughDM_ofSet_singleton`, `RoughSet.isSupSpatial_roughDM_iff`,
    `RoughSet.isSupSpatial_roughDM_of_quasiorder`.
  - `(GC7)` spatiality transfer (lines 1322–1328):
    `RoughSet.isSupSpatial_upperApproxSet_iff_lowerApproxSet_flip`,
    `RoughSet.isSupSpatial_upperApproxSet_flip_iff_lowerApproxSet`.
  - `cor:spatial_reflexive` (lines 1609–1635):
    `RoughSet.isSupSpatial_and_completelyDistrib_roughDM_iff`,
    `RoughSet.isSupSpatial_and_completelyDistrib_roughDM_iff_exists_alexandrovOpens`.
-/

@[expose] public section

open Function OrderDual Set

universe u

namespace Papers.arxiv_2412_10863

namespace RoughSet

section AlexandroffAndSpatiality

variable {U : Type*}

/-- In an Alexandrov-discrete topological space `U`, arbitrary infima in `TopologicalSpace.Opens U`
coincide with set-theoretic intersections. -/
theorem opens_coe_sInf_eq_biInter [TopologicalSpace U] [AlexandrovDiscrete U]
    (S : Set (TopologicalSpace.Opens U)) :
    ((sInf S : TopologicalSpace.Opens U) : Set U) = ⋂ V ∈ S, (V : Set U) := by
  have hOpen : IsOpen (⋂ V ∈ S, (V : Set U)) := by
    rw [← sInter_image]
    exact isOpen_sInter (by rintro _ ⟨V, _, rfl⟩; exact V.isOpen)
  have hEq : sInf S = ⟨⋂ V ∈ S, (V : Set U), hOpen⟩ := by
    refine le_antisymm ?_ (le_sInf fun V hVS x hx ↦ mem_iInter₂.mp hx V hVS)
    intro x hx
    exact mem_iInter₂.mpr fun V hVS ↦ sInf_le hVS hx
  rw [hEq, TopologicalSpace.Opens.coe_mk]

/-- In an Alexandrov-discrete topological space `U`, the minimal open neighborhood
`⟨nhdsKer {x}, isOpen_nhdsKer⟩` is completely join-prime in `TopologicalSpace.Opens U`. -/
theorem completeSupPrime_nhdsKer [TopologicalSpace U] [AlexandrovDiscrete U] (x : U) :
    CompleteSupPrime (⟨nhdsKer {x}, isOpen_nhdsKer⟩ : TopologicalSpace.Opens U) := by
  intro S hS
  have hx : x ∈ (⟨nhdsKer {x}, isOpen_nhdsKer⟩ : TopologicalSpace.Opens U) :=
    subset_nhdsKer (mem_singleton x)
  have hxS := hS hx
  rw [TopologicalSpace.Opens.mem_sSup] at hxS
  rcases hxS with ⟨V, hVS, hxV⟩
  exact ⟨V, hVS, nhdsKer_minimal (singleton_subset_iff.mpr hxV) V.isOpen⟩

private lemma opens_eq_biSup_nhdsKer [TopologicalSpace U] [AlexandrovDiscrete U]
    (V : TopologicalSpace.Opens U) :
    V = sSup ((fun x ↦ (⟨nhdsKer {x}, isOpen_nhdsKer⟩ : TopologicalSpace.Opens U)) ''
      (V : Set U)) := by
  apply SetLike.coe_injective
  rw [TopologicalSpace.Opens.coe_sSup, biUnion_image]
  refine subset_antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun x hx ↦ ?_)
  · exact mem_iUnion₂.mpr ⟨z, hz, subset_nhdsKer (mem_singleton z)⟩
  · exact nhdsKer_minimal (singleton_subset_iff.mpr hx) V.isOpen

private lemma isSupDense_completeSupPrime_opens [TopologicalSpace U] [AlexandrovDiscrete U] :
    IsSupDense {V : TopologicalSpace.Opens U | CompleteSupPrime V} := by
  intro V
  refine ⟨(fun x ↦ (⟨nhdsKer {x}, isOpen_nhdsKer⟩ : TopologicalSpace.Opens U)) '' (V : Set U),
    ?_, opens_eq_biSup_nhdsKer V⟩
  rintro _ ⟨x, _, rfl⟩
  exact completeSupPrime_nhdsKer x

/-- In an Alexandrov-discrete topological space `U`, the completely join-irreducible elements of
`TopologicalSpace.Opens U` are precisely the minimal open neighborhoods
`⟨nhdsKer {x}, isOpen_nhdsKer⟩`. -/
theorem setOf_completeSupIrred_opens_eq [TopologicalSpace U] [AlexandrovDiscrete U] :
    {V : TopologicalSpace.Opens U | CompleteSupIrred V} =
      Set.range (fun x : U ↦ (⟨nhdsKer {x}, isOpen_nhdsKer⟩ : TopologicalSpace.Opens U)) := by
  ext V
  simp only [mem_ofPred_eq, mem_range]
  constructor
  · intro hV
    rcases hV _ (opens_eq_biSup_nhdsKer V) with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact (completeSupPrime_nhdsKer x).completeSupIrred

/-- The open-set lattice `TopologicalSpace.Opens U` of an Alexandrov-discrete topological space
`U` is join-irreducibly spatial (`Order.IsSupSpatial`). -/
theorem alexandrovDiscrete_isSupSpatial [TopologicalSpace U] [AlexandrovDiscrete U] :
    Order.IsSupSpatial (TopologicalSpace.Opens U) :=
  (Order.isSupDense_completeSupPrime_iff_completelyDistrib_isSupSpatial.mp
    isSupDense_completeSupPrime_opens).2

/-- The open-set lattice `TopologicalSpace.Opens U` of an Alexandrov-discrete topological space
`U` is completely distributive. -/
theorem alexandrovDiscrete_completelyDistrib [TopologicalSpace U] [AlexandrovDiscrete U] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (TopologicalSpace.Opens U)) :=
  (Order.isSupDense_completeSupPrime_iff_completelyDistrib_isSupSpatial.mp
    isSupDense_completeSupPrime_opens).1

/-- `UpperApproxSet (flip R)` is join-irreducibly spatial if and only if every neighborhood
`relNbh R x` is a union of completely join-irreducible elements `relNbh R y`. -/
theorem isSupSpatial_upperApproxSet_flip_iff (R : U → U → Prop) :
    Order.IsSupSpatial (UpperApproxSet (flip R)) ↔
      ∀ x : U, ∃ Y : Set U,
        (∀ y ∈ Y, CompleteSupIrred (UpperApproxSet.ofSet (flip R) {y})) ∧
          relNbh R x = ⋃ y ∈ Y, relNbh R y := by
  rw [Order.isSupSpatial_iff, isSupDense_iff]
  constructor
  · intro hdense x
    obtain ⟨S, hS, hxS⟩ := hdense (UpperApproxSet.ofSet (flip R) {x})
    let Y : Set U := {y : U | UpperApproxSet.ofSet (flip R) {y} ∈ S}
    refine ⟨Y, fun y hy ↦ hS hy, ?_⟩
    have hcoe := congrArg SetLike.coe hxS
    rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, UpperApproxSet.coe_sSup] at hcoe
    rw [hcoe]
    refine subset_antisymm (iUnion₂_subset fun B hBS ↦ ?_) (iUnion₂_subset fun y hyY ↦ ?_)
    · obtain ⟨y, hyEq, hyCoe⟩ := exists_relNbh_of_completeSupIrred_upperApproxSet_flip (hS hBS)
      have hyY : y ∈ Y := by
        change UpperApproxSet.ofSet (flip R) {y} ∈ S
        rwa [← hyEq]
      rw [hyCoe]
      exact subset_biUnion_of_mem hyY
    · refine subset_iUnion₂_of_subset (UpperApproxSet.ofSet (flip R) {y}) hyY ?_
      rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]
  · intro h B
    obtain ⟨X, hX⟩ := B.exists_upperApprox
    change upperApprox (flip R) X = (B : Set U) at hX
    let S : Set (UpperApproxSet (flip R)) :=
      {p : UpperApproxSet (flip R) | CompleteSupIrred p ∧ p ≤ B}
    refine ⟨S, fun _ hp ↦ hp.1, le_antisymm ?_ (sSup_le fun _ hp ↦ hp.2)⟩
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_sSup, ← hX,
      upperApprox_flip_eq_biUnion_relNbh]
    refine iUnion₂_subset fun x hxX ↦ ?_
    obtain ⟨Y, hYirred, hxY⟩ := h x
    rw [hxY]
    refine iUnion₂_subset fun y hyY z hz ↦ mem_iUnion₂.mpr ⟨UpperApproxSet.ofSet (flip R) {y},
      ⟨hYirred y hyY, ?_⟩, ?_⟩
    · rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, ← hX]
      calc
        relNbh R y ⊆ relNbh R x := hxY ▸ subset_biUnion_of_mem hyY
        _ = upperApprox (flip R) {x} := (upperApprox_flip_singleton R x).symm
        _ ⊆ upperApprox (flip R) X := upperApprox_mono (flip R) (singleton_subset_iff.mpr hxX)
    · rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]
      exact hz

/-- `UpperApproxSet R` is join-irreducibly spatial if and only if every inverse neighborhood
`relNbh (flip R) x` is a union of completely join-irreducible elements `relNbh (flip R) y`. -/
theorem isSupSpatial_upperApproxSet_iff (R : U → U → Prop) :
    Order.IsSupSpatial (UpperApproxSet R) ↔
      ∀ x : U, ∃ Y : Set U,
        (∀ y ∈ Y, CompleteSupIrred (UpperApproxSet.ofSet R {y})) ∧
          relNbh (flip R) x = ⋃ y ∈ Y, relNbh (flip R) y :=
  isSupSpatial_upperApproxSet_flip_iff (flip R)

/-- Spatiality transfer: `UpperApproxSet R` is join-irreducibly spatial if and only if
`LowerApproxSet (flip R)` is join-irreducibly spatial. -/
theorem isSupSpatial_upperApproxSet_iff_lowerApproxSet_flip (R : U → U → Prop) :
    Order.IsSupSpatial (UpperApproxSet R) ↔ Order.IsSupSpatial (LowerApproxSet (flip R)) :=
  (upperApproxSetOrderIsoLowerApproxSetFlip R).isSupSpatial_iff

/-- Spatiality transfer: `UpperApproxSet (flip R)` is join-irreducibly spatial if and only if
`LowerApproxSet R` is join-irreducibly spatial. -/
theorem isSupSpatial_upperApproxSet_flip_iff_lowerApproxSet (R : U → U → Prop) :
    Order.IsSupSpatial (UpperApproxSet (flip R)) ↔ Order.IsSupSpatial (LowerApproxSet R) :=
  (upperApproxSetFlipOrderIsoLowerApproxSet R).isSupSpatial_iff

end AlexandroffAndSpatiality

section ThreeExamples

variable {U : Type*}

/-- `UpperApproxSet (flip noJoinIrredRel)` is not join-irreducibly spatial because its set of
completely join-irreducible elements is empty. -/
theorem not_isSupSpatial_upperApproxSet_flip_noJoinIrredRel :
    ¬ Order.IsSupSpatial (UpperApproxSet (flip noJoinIrredRel)) := by
  intro hsp
  have htop :=
    Order.IsSupSpatial.eq_sSup_completeSupIrred (⊤ : UpperApproxSet (flip noJoinIrredRel))
  have hemp :
      {j : UpperApproxSet (flip noJoinIrredRel) | CompleteSupIrred j ∧ j ≤ ⊤} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    have hmem : j ∈ {B : UpperApproxSet (flip noJoinIrredRel) | CompleteSupIrred B} := hj.1
    rw [setOf_completeSupIrred_upperApproxSet_flip_noJoinIrredRel_eq_empty] at hmem
    exact hmem
  rw [hemp, sSup_empty] at htop
  have h1 : (1 : ℕ+) ∈ ((⊥ : UpperApproxSet (flip noJoinIrredRel)) : Set ℕ+) := by
    rw [← htop]
    let _ := refl_flip (R := noJoinIrredRel)
    rw [UpperApproxSet.coe_top_of_refl]
    trivial
  rw [UpperApproxSet.coe_bot] at h1
  exact h1

/-- The Alexandroff topology associated to a relation (in particular, a quasiorder) `R`, whose
open sets are upward-closed subsets `∀ x y, x ∈ X → R x y → y ∈ X` (equivalently
`upperApprox (flip R) X = X` when `R` is reflexive). -/
@[instance_reducible]
def quasiorderTopology (R : U → U → Prop) : TopologicalSpace U where
  IsOpen X := ∀ x y, x ∈ X → R x y → y ∈ X
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht x y hxy hR := ⟨hs x y hxy.1 hR, ht x y hxy.2 hR⟩
  isOpen_sUnion _ hS x y hx hR := by
    rcases hx with ⟨s, hsS, hxs⟩
    exact ⟨s, hsS, hS s hsS x y hxs hR⟩

/-- Characterization of open sets in `RoughSet.quasiorderTopology`. -/
@[simp]
theorem isOpen_quasiorderTopology_iff (R : U → U → Prop) (X : Set U) :
    @IsOpen U (quasiorderTopology R) X ↔ ∀ x y, x ∈ X → R x y → y ∈ X :=
  Iff.rfl

/-- For a reflexive relation `R`, `X` is open in `quasiorderTopology R` if and only if
`upperApprox (flip R) X = X`. -/
theorem isOpen_quasiorderTopology_iff_upperApprox_flip {R : U → U → Prop} [Std.Refl R]
    (X : Set U) :
    @IsOpen U (quasiorderTopology R) X ↔ upperApprox (flip R) X = X := by
  rw [isOpen_quasiorderTopology_iff]
  refine ⟨fun h ↦ subset_antisymm ?_ (subset_upperApprox_flip_of_refl R X), fun h x y hx hR ↦ ?_⟩
  · rintro y ⟨x, hxy, hxX⟩
    exact h x y hxX hxy
  · rw [← h]
    exact ⟨x, hR, hx⟩

/-- For a reflexive relation `R`, `X` is open in `quasiorderTopology R` if and only if
`lowerApprox R X = X`. -/
theorem isOpen_quasiorderTopology_iff_lowerApprox {R : U → U → Prop} [Std.Refl R] (X : Set U) :
    @IsOpen U (quasiorderTopology R) X ↔ lowerApprox R X = X := by
  rw [isOpen_quasiorderTopology_iff]
  refine ⟨fun h ↦ subset_antisymm (lowerApprox_subset_of_refl R X) ?_, fun h x y hx hR ↦ ?_⟩
  · intro x hx y hxy
    exact h x y hx hxy
  · rw [← h] at hx
    exact hx hR

/-- `RoughSet.quasiorderTopology R` is Alexandrov-discrete. -/
theorem isAlexandrovDiscrete_quasiorderTopology (R : U → U → Prop) :
    @AlexandrovDiscrete U (quasiorderTopology R) :=
  @AlexandrovDiscrete.mk U (quasiorderTopology R) fun _ hS x y hx hR s hsS ↦
    hS s hsS x y (hx s hsS) hR

private lemma upperApprox_flip_upperApprox_flip_of_quasiorder {R : U → U → Prop}
    [Std.Refl R] [IsTrans U R] (X : Set U) :
    upperApprox (flip R) (upperApprox (flip R) X) = upperApprox (flip R) X := by
  refine subset_antisymm ?_ (subset_upperApprox_flip_of_refl R _)
  rintro z ⟨y, hyz, x, hxy, hxX⟩
  exact ⟨x, trans_of R hxy hyz, hxX⟩

private lemma lowerApprox_lowerApprox_of_quasiorder {R : U → U → Prop}
    [Std.Refl R] [IsTrans U R] (X : Set U) :
    lowerApprox R (lowerApprox R X) = lowerApprox R X := by
  refine subset_antisymm (lowerApprox_subset_of_refl R _) fun x hx y hxy z hyz ↦ ?_
  exact hx (trans_of R hxy hyz)

private lemma isOpen_quasiorderTopology_upperApprox_flip {R : U → U → Prop}
    [Std.Refl R] [IsTrans U R] (X : Set U) :
    @IsOpen U (quasiorderTopology R) (upperApprox (flip R) X) :=
  (isOpen_quasiorderTopology_iff_upperApprox_flip _).mpr
    (upperApprox_flip_upperApprox_flip_of_quasiorder X)

private lemma isOpen_quasiorderTopology_lowerApprox {R : U → U → Prop}
    [Std.Refl R] [IsTrans U R] (X : Set U) :
    @IsOpen U (quasiorderTopology R) (lowerApprox R X) :=
  (isOpen_quasiorderTopology_iff_lowerApprox _).mpr
    (lowerApprox_lowerApprox_of_quasiorder X)

/-- When `R` is a quasiorder, the families of `R`-lower approximations and `\breve{R}`-upper
approximations coincide as subsets of `U`. -/
theorem lowerApproxSet_eq_upperApproxSet_flip_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    {A : Set U | ∃ X : Set U, lowerApprox R X = A} =
      {B : Set U | ∃ X : Set U, upperApprox (flip R) X = B} := by
  ext A
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨lowerApprox R X, ?_⟩
    exact (isOpen_quasiorderTopology_iff_upperApprox_flip _).mp
      (isOpen_quasiorderTopology_lowerApprox X)
  · rintro ⟨X, rfl⟩
    refine ⟨upperApprox (flip R) X, ?_⟩
    exact (isOpen_quasiorderTopology_iff_lowerApprox _).mp
      (isOpen_quasiorderTopology_upperApprox_flip X)

/-- When `R` is a quasiorder, the families of `\breve{R}`-lower approximations and `R`-upper
approximations coincide as subsets of `U`. -/
theorem lowerApproxSet_flip_eq_upperApproxSet_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    {A : Set U | ∃ X : Set U, lowerApprox (flip R) X = A} =
      {B : Set U | ∃ X : Set U, upperApprox R X = B} := by
  let _ := refl_flip (R := R)
  let _ : IsTrans U (flip R) := ⟨fun _ _ _ h₁ h₂ ↦ trans_of R h₂ h₁⟩
  exact lowerApproxSet_eq_upperApproxSet_flip_of_quasiorder (flip R)

/-- For a quasiorder `R`, canonical order isomorphism between `LowerApproxSet R` and the open-set
lattice of `quasiorderTopology R`. -/
def lowerApproxSetOrderIsoQuasiorderOpens (R : U → U → Prop) [Std.Refl R] [IsTrans U R] :
    LowerApproxSet R ≃o @TopologicalSpace.Opens U (quasiorderTopology R) :=
  let _ := quasiorderTopology R
  { toFun := fun A ↦ ⟨(A : Set U), by
      rcases A with ⟨_, X, rfl⟩
      exact isOpen_quasiorderTopology_lowerApprox X⟩
    invFun := fun V ↦ ⟨(V : Set U), ⟨(V : Set U),
      (isOpen_quasiorderTopology_iff_lowerApprox (V : Set U)).mp V.isOpen⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

@[simp, grind =]
theorem coe_lowerApproxSetOrderIsoQuasiorderOpens_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (A : LowerApproxSet R) :
    ((lowerApproxSetOrderIsoQuasiorderOpens R A :
      @TopologicalSpace.Opens U (quasiorderTopology R)) : Set U) = (A : Set U) :=
  rfl

@[simp, grind =]
theorem coe_lowerApproxSetOrderIsoQuasiorderOpens_symm_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (V : @TopologicalSpace.Opens U (quasiorderTopology R)) :
    (((lowerApproxSetOrderIsoQuasiorderOpens R).symm V : LowerApproxSet R) : Set U) =
      (V : Set U) :=
  rfl

/-- For a quasiorder `R`, canonical order isomorphism between `UpperApproxSet (flip R)` and the
open-set lattice of `quasiorderTopology R`. -/
def upperApproxSetFlipOrderIsoQuasiorderOpens (R : U → U → Prop) [Std.Refl R] [IsTrans U R] :
    UpperApproxSet (flip R) ≃o @TopologicalSpace.Opens U (quasiorderTopology R) :=
  let _ := quasiorderTopology R
  { toFun := fun B ↦ ⟨(B : Set U), by
      rcases B with ⟨_, X, rfl⟩
      exact isOpen_quasiorderTopology_upperApprox_flip X⟩
    invFun := fun V ↦ ⟨(V : Set U), ⟨(V : Set U),
      (isOpen_quasiorderTopology_iff_upperApprox_flip (V : Set U)).mp V.isOpen⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

@[simp, grind =]
theorem coe_upperApproxSetFlipOrderIsoQuasiorderOpens_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (B : UpperApproxSet (flip R)) :
    ((upperApproxSetFlipOrderIsoQuasiorderOpens R B :
      @TopologicalSpace.Opens U (quasiorderTopology R)) : Set U) = (B : Set U) :=
  rfl

@[simp, grind =]
theorem coe_upperApproxSetFlipOrderIsoQuasiorderOpens_symm_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (V : @TopologicalSpace.Opens U (quasiorderTopology R)) :
    (((upperApproxSetFlipOrderIsoQuasiorderOpens R).symm V :
      UpperApproxSet (flip R)) : Set U) = (V : Set U) :=
  rfl

/-- For a quasiorder `R`, canonical order isomorphism between `LowerApproxSet (flip R)` and the
open-set lattice of `quasiorderTopology (flip R)`. -/
def lowerApproxSetFlipOrderIsoQuasiorderFlipOpens (R : U → U → Prop) [Std.Refl R] [IsTrans U R] :
    LowerApproxSet (flip R) ≃o @TopologicalSpace.Opens U (quasiorderTopology (flip R)) :=
  let _ := refl_flip (R := R)
  let _ : IsTrans U (flip R) := ⟨fun _ _ _ h₁ h₂ ↦ trans_of R h₂ h₁⟩
  lowerApproxSetOrderIsoQuasiorderOpens (flip R)

@[simp, grind =]
theorem coe_lowerApproxSetFlipOrderIsoQuasiorderFlipOpens_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (A : LowerApproxSet (flip R)) :
    ((lowerApproxSetFlipOrderIsoQuasiorderFlipOpens R A :
      @TopologicalSpace.Opens U (quasiorderTopology (flip R))) : Set U) = (A : Set U) :=
  rfl

@[simp, grind =]
theorem coe_lowerApproxSetFlipOrderIsoQuasiorderFlipOpens_symm_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (V : @TopologicalSpace.Opens U (quasiorderTopology (flip R))) :
    (((lowerApproxSetFlipOrderIsoQuasiorderFlipOpens R).symm V :
      LowerApproxSet (flip R)) : Set U) = (V : Set U) :=
  rfl

/-- For a quasiorder `R`, canonical order isomorphism between `UpperApproxSet R` and the open-set
lattice of `quasiorderTopology (flip R)`. -/
def upperApproxSetOrderIsoQuasiorderFlipOpens (R : U → U → Prop) [Std.Refl R] [IsTrans U R] :
    UpperApproxSet R ≃o @TopologicalSpace.Opens U (quasiorderTopology (flip R)) :=
  let _ := refl_flip (R := R)
  let _ : IsTrans U (flip R) := ⟨fun _ _ _ h₁ h₂ ↦ trans_of R h₂ h₁⟩
  upperApproxSetFlipOrderIsoQuasiorderOpens (flip R)

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoQuasiorderFlipOpens_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (B : UpperApproxSet R) :
    ((upperApproxSetOrderIsoQuasiorderFlipOpens R B :
      @TopologicalSpace.Opens U (quasiorderTopology (flip R))) : Set U) = (B : Set U) :=
  rfl

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoQuasiorderFlipOpens_symm_apply (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] (V : @TopologicalSpace.Opens U (quasiorderTopology (flip R))) :
    (((upperApproxSetOrderIsoQuasiorderFlipOpens R).symm V :
      UpperApproxSet R) : Set U) = (V : Set U) :=
  rfl

/-- For a quasiorder `R`, `UpperApproxSet (flip R)` is join-irreducibly spatial. -/
theorem isSupSpatial_upperApproxSet_flip_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] : Order.IsSupSpatial (UpperApproxSet (flip R)) := by
  let _ := quasiorderTopology R
  let _ := isAlexandrovDiscrete_quasiorderTopology R
  exact (upperApproxSetFlipOrderIsoQuasiorderOpens R).isSupSpatial_iff.mpr
    alexandrovDiscrete_isSupSpatial

/-- For a quasiorder `R`, `UpperApproxSet R` is join-irreducibly spatial. -/
theorem isSupSpatial_upperApproxSet_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] : Order.IsSupSpatial (UpperApproxSet R) := by
  let _ := refl_flip (R := R)
  let _ : IsTrans U (flip R) := ⟨fun _ _ _ h₁ h₂ ↦ trans_of R h₂ h₁⟩
  exact isSupSpatial_upperApproxSet_flip_of_quasiorder (flip R)

/-- For a quasiorder `R`, `LowerApproxSet R` is join-irreducibly spatial. -/
theorem isSupSpatial_lowerApproxSet_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] : Order.IsSupSpatial (LowerApproxSet R) :=
  (isSupSpatial_upperApproxSet_flip_iff_lowerApproxSet R).mp
    (isSupSpatial_upperApproxSet_flip_of_quasiorder R)

/-- For a quasiorder `R`, `LowerApproxSet (flip R)` is join-irreducibly spatial. -/
theorem isSupSpatial_lowerApproxSet_flip_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] : Order.IsSupSpatial (LowerApproxSet (flip R)) :=
  (isSupSpatial_upperApproxSet_iff_lowerApproxSet_flip R).mp
    (isSupSpatial_upperApproxSet_of_quasiorder R)

private lemma nonempty_minimalAxioms_of_orderIso {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (e : α ≃o β)
    (h : Nonempty (CompletelyDistribLattice.MinimalAxioms β)) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms α) := by
  rcases h with ⟨minAx⟩
  exact ⟨Function.Injective.completelyDistribLatticeMinimalAxioms minAx e e.injective
    (fun s ↦ by rw [map_sSup, sSup_image]) (fun s ↦ by rw [map_sInf, sInf_image])⟩

/-- For a quasiorder `R`, `UpperApproxSet (flip R)` is completely distributive. -/
theorem completelyDistrib_upperApproxSet_flip_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip R))) := by
  let _ := quasiorderTopology R
  let _ := isAlexandrovDiscrete_quasiorderTopology R
  exact nonempty_minimalAxioms_of_orderIso (upperApproxSetFlipOrderIsoQuasiorderOpens R)
    alexandrovDiscrete_completelyDistrib

/-- For a quasiorder `R`, `UpperApproxSet R` is completely distributive. -/
theorem completelyDistrib_upperApproxSet_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet R)) :=
  (roughDM_completelyDistrib_iff_upperApproxSet R).mp
    ((roughDM_completelyDistrib_iff_upperApproxSet_flip R).mpr
      (completelyDistrib_upperApproxSet_flip_of_quasiorder R))

/-- For a quasiorder `R`, `LowerApproxSet R` is completely distributive. -/
theorem completelyDistrib_lowerApproxSet_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet R)) :=
  (roughDM_completelyDistrib_iff_lowerApproxSet R).mp
    ((roughDM_completelyDistrib_iff_upperApproxSet_flip R).mpr
      (completelyDistrib_upperApproxSet_flip_of_quasiorder R))

/-- For a quasiorder `R`, `LowerApproxSet (flip R)` is completely distributive. -/
theorem completelyDistrib_lowerApproxSet_flip_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet (flip R))) :=
  (roughDM_completelyDistrib_iff_lowerApproxSet_flip R).mp
    ((roughDM_completelyDistrib_iff_upperApproxSet_flip R).mpr
      (completelyDistrib_upperApproxSet_flip_of_quasiorder R))

/-- For a quasiorder `R`, `RoughDM R` is completely distributive. -/
theorem completelyDistrib_roughDM_of_quasiorder (R : U → U → Prop)
    [Std.Refl R] [IsTrans U R] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) :=
  (roughDM_completelyDistrib_iff_upperApproxSet_flip R).mpr
    (completelyDistrib_upperApproxSet_flip_of_quasiorder R)

end ThreeExamples

section SpatialityRoughDM

variable {U : Type*}

private lemma upperApprox_flip_coe_bot (R : U → U → Prop) :
    upperApprox (flip R) ((⊥ : LowerApproxSet R) : Set U) = ∅ := by
  rw [LowerApproxSet.coe_bot]
  exact subset_empty_iff.mp (upperApprox_flip_lowerApprox_subset R ∅)

private lemma coe_bot_inter_singletonSet (R : U → U → Prop) :
    ((⊥ : LowerApproxSet R) : Set U) ∩ singletonSet R = ∅ := by
  rw [LowerApproxSet.coe_bot, eq_empty_iff_forall_notMem]
  rintro x ⟨hxbot, z, hzx⟩
  have hmem : z ∈ relNbh R x := hzx ▸ mem_singleton z
  have hEmpty : relNbh R x = ∅ := subset_empty_iff.mp hxbot
  rw [hEmpty] at hmem
  exact hmem

private def liftBotRoughDM {R : U → U → Prop} (B : UpperApproxSet R)
    (hB : (B : Set U) ∩ singletonSet R = ∅) : RoughDM R where
  fst := ⊥
  snd := B
  upper_flip_upper_subset := by
    rw [upperApprox_flip_coe_bot, upperApprox_empty]
    exact empty_subset _
  inter_singletonSet_eq := (coe_bot_inter_singletonSet R).trans hB.symm

private lemma completeSupIrred_upperApproxSet_of_mem_inter_singletonSet {R : U → U → Prop}
    {b s : U} (hs : s ∈ singletonSet R) (hsb : s ∈ relNbh (flip R) b) :
    CompleteSupIrred (UpperApproxSet.ofSet R {b}) := by
  rcases hs with ⟨z, hz⟩
  have hbz : b ∈ relNbh R s := hsb
  rw [hz, mem_singleton_iff] at hbz
  have hsbEq : relNbh R s = {b} := hbz ▸ hz
  rw [completeSupIrred_upperApproxSet_iff]
  refine ⟨b, upperApprox_singleton R b, fun A hA ↦ ?_⟩
  have hsA : s ∈ ⋃ a ∈ A, relNbh (flip R) a := hA ▸ hsb
  rcases mem_iUnion₂.mp hsA with ⟨a, haA, hsa⟩
  have hab : a ∈ ({b} : Set U) := hsbEq ▸ hsa
  rw [mem_singleton_iff] at hab
  exact ⟨a, haA, hab ▸ rfl⟩

private lemma fst_ofSet_singleton_eq_bot_of_disjoint {R : U → U → Prop} {b : U}
    (hdisj : relNbh (flip R) b ∩ singletonSet R = ∅) :
    (RoughDM.ofSet R {b}).fst = ⊥ := by
  apply SetLike.coe_injective
  rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, LowerApproxSet.coe_bot]
  refine subset_antisymm (fun x hx ↦ ?_) (lowerApprox_mono R (empty_subset _))
  by_cases hne : (relNbh R x).Nonempty
  · rcases hne with ⟨z, hzx⟩
    have hzb : z = b := hx hzx
    subst hzb
    have hnbh : relNbh R x = {z} := subset_antisymm hx (singleton_subset_iff.mpr hzx)
    have hinter : x ∈ relNbh (flip R) z ∩ singletonSet R := ⟨hzx, z, hnbh⟩
    rw [hdisj] at hinter
    exact False.elim hinter
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [mem_lowerApprox, hne]

/-- For an arbitrary binary relation `R`, if `UpperApproxSet.ofSet R {b}` is completely
join-irreducible in `UpperApproxSet R`, then `RoughDM.ofSet R {b}` is completely join-irreducible
in `RoughDM R`. -/
theorem completeSupIrred_roughDM_ofSet_singleton {R : U → U → Prop} {b : U}
    (hirr : CompleteSupIrred (UpperApproxSet.ofSet R {b})) :
    CompleteSupIrred (RoughDM.ofSet R {b}) := by
  intro S hS
  have hS_snd : UpperApproxSet.ofSet R {b} = sSup (RoughDM.snd '' S) := by
    rw [← RoughDM.snd_ofSet, hS, RoughDM.snd_sSup]
  rcases hirr _ hS_snd with ⟨q, hqS, hqSnd⟩
  have hqLe : q ≤ RoughDM.ofSet R {b} := hS ▸ le_sSup hqS
  have hLeq : RoughDM.ofSet R {b} ≤ q := by
    refine ⟨fun w hw ↦ ?_, hqSnd.ge⟩
    change w ∈ lowerApprox R {b} at hw
    by_cases hne : (relNbh R w).Nonempty
    · rcases hne with ⟨z, hzw⟩
      have hzb : z = b := hw hzw
      subst hzb
      have hnbh : relNbh R w = {z} := subset_antisymm hw (singleton_subset_iff.mpr hzw)
      have hws : w ∈ singletonSet R := ⟨z, hnbh⟩
      have hwsnd : w ∈ (q.snd : Set U) ∩ singletonSet R := by
        refine ⟨?_, hws⟩
        rw [hqSnd, UpperApproxSet.coe_ofSet, upperApprox_singleton]
        exact hzw
      rw [← q.inter_singletonSet_eq] at hwsnd
      exact hwsnd.1
    · rw [not_nonempty_iff_eq_empty] at hne
      have hwbot : w ∈ ((⊥ : LowerApproxSet R) : Set U) := by
        rw [LowerApproxSet.coe_bot, mem_lowerApprox, hne]
      exact (LowerApproxSet.le_iff_subset.mp bot_le) hwbot
  have hEq : q = RoughDM.ofSet R {b} := le_antisymm hqLe hLeq
  exact hEq ▸ hqS

private lemma completeSupIrred_upperApproxSet_of_roughDM_ofSet_singleton_fst_bot
    {R : U → U → Prop} {b : U} (hq : CompleteSupIrred (RoughDM.ofSet R {b}))
    (hfst : (RoughDM.ofSet R {b}).fst = ⊥) :
    CompleteSupIrred (UpperApproxSet.ofSet R {b}) := by
  have hdisj : relNbh (flip R) b ∩ singletonSet R = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro s ⟨hsb, z, hsz⟩
    have hbz : b ∈ relNbh R s := hsb
    rw [hsz, mem_singleton_iff] at hbz
    have hsLow : s ∈ ((RoughDM.ofSet R {b}).fst : Set U) := by
      rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, mem_lowerApprox, hsz, hbz]
    rw [hfst, LowerApproxSet.coe_bot] at hsLow
    have hEmpty : relNbh R s = ∅ := subset_empty_iff.mp hsLow
    rw [hsz] at hEmpty
    exact singleton_ne_empty z hEmpty
  intro T hT
  let S : Set (RoughDM R) := {p : RoughDM R | p.fst = ⊥ ∧ p.snd ∈ T}
  have hTdisj : ∀ B ∈ T, (B : Set U) ∩ singletonSet R = ∅ := by
    intro B hBT
    have hBsub : (B : Set U) ⊆ relNbh (flip R) b := by
      have hBle : B ≤ UpperApproxSet.ofSet R {b} := hT ▸ le_sSup hBT
      simpa [UpperApproxSet.le_iff_subset] using hBle
    exact subset_empty_iff.mp (hdisj ▸ inter_subset_inter_left (singletonSet R) hBsub)
  have hS_snd : RoughDM.snd '' S = T := by
    ext B
    simp only [mem_image, S, mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ hp.2,
      fun hBT ↦ ⟨liftBotRoughDM B (hTdisj B hBT), ⟨rfl, hBT⟩, rfl⟩⟩
  have hS : RoughDM.ofSet R {b} = sSup S := by
    apply RoughDM.ext
    · rw [hfst, RoughDM.fst_sSup]
      refine le_antisymm bot_le (sSup_le ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact hp.1.le
    · rw [RoughDM.snd_ofSet, RoughDM.snd_sSup, hS_snd, hT]
  rcases hq S hS with ⟨_, hBT⟩
  simpa using hBT

private lemma completeSupIrred_upperApproxSet_flip_of_roughDM_eq_ofSet_upperApprox_flip
    {R : U → U → Prop} {q : RoughDM R} (hq : CompleteSupIrred q)
    (hqEq : q = RoughDM.ofSet R (upperApprox (flip R) (q.fst : Set U))) :
    CompleteSupIrred (UpperApproxSet.ofSet (flip R) (q.fst : Set U)) := by
  let B₀ : UpperApproxSet (flip R) := UpperApproxSet.ofSet (flip R) (q.fst : Set U)
  let e := upperApproxSetFlipOrderIsoLowerApproxSet R
  intro T hT
  let S : Set (RoughDM R) := (fun B : UpperApproxSet (flip R) ↦ RoughDM.ofSet R (B : Set U)) '' T
  have hqS : q = sSup S := by
    apply RoughDM.ext
    · have hFstImg : RoughDM.fst '' S = e '' T := by
        ext A
        simp only [mem_image, S]
        constructor
        · rintro ⟨_, ⟨B, hBT, rfl⟩, rfl⟩
          exact ⟨B, hBT, rfl⟩
        · rintro ⟨B, hBT, rfl⟩
          exact ⟨RoughDM.ofSet R (B : Set U), ⟨B, hBT, rfl⟩, rfl⟩
      rw [RoughDM.fst_sSup, hFstImg, ← map_sSup e, ← hT]
      exact q.fst.ofSet_upperApprox_flip_coe.symm
    · apply SetLike.coe_injective
      have hqSnd : (q.snd : Set U) = upperApprox R (upperApprox (flip R) (q.fst : Set U)) := by
        conv_lhs => rw [hqEq]
        rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet]
      rw [RoughDM.snd_sSup, UpperApproxSet.coe_sSup, ← image_comp, biUnion_image, hqSnd]
      simp only [comp_apply, RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet]
      have hB₀ : upperApprox (flip R) (q.fst : Set U) = ⋃ B ∈ T, (B : Set U) := by
        simpa [UpperApproxSet.coe_ofSet, UpperApproxSet.coe_sSup] using congrArg SetLike.coe hT
      have hUn :
          upperApprox R (⋃ B ∈ T, (B : Set U)) = ⋃ B ∈ T, upperApprox R (B : Set U) := by
        rw [← sUnion_image, upperApprox_sUnion, biUnion_image]
      rw [← hUn, ← hB₀]
  rcases hq S hqS with ⟨B, hBT, hBEq⟩
  have hFst : e B₀ = e B := by
    have hqFst : q.fst = LowerApproxSet.ofSet R (B : Set U) := by
      have := congrArg RoughDM.fst hBEq
      simpa using this.symm
    calc
      e B₀ = LowerApproxSet.ofSet R (upperApprox (flip R) (q.fst : Set U)) := rfl
      _ = q.fst := q.fst.ofSet_upperApprox_flip_coe
      _ = LowerApproxSet.ofSet R (B : Set U) := hqFst
      _ = e B := rfl
  change B₀ ∈ T
  rwa [e.injective hFst]

private lemma completeSupIrred_upperApproxSet_flip_of_subset_singleton {R : U → U → Prop}
    {B : UpperApproxSet (flip R)} (hBne : B ≠ ⊥) {b : U} (hBsub : (B : Set U) ⊆ {b}) :
    CompleteSupIrred B := by
  have hBneSet : (B : Set U).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hEmpty
    exact hBne (SetLike.coe_injective (hEmpty.trans UpperApproxSet.coe_bot.symm))
  rcases hBneSet with ⟨z, hzB⟩
  have hzb : z = b := hBsub hzB
  subst hzb
  have hBeq : (B : Set U) = {z} := subset_antisymm hBsub (singleton_subset_iff.mpr hzB)
  intro T hT
  have hzS : z ∈ ((sSup T : UpperApproxSet (flip R)) : Set U) := by
    rw [← hT, hBeq]
    exact mem_singleton z
  rw [UpperApproxSet.coe_sSup] at hzS
  rcases mem_iUnion₂.mp hzS with ⟨C, hCT, hzC⟩
  have hCsub : (C : Set U) ⊆ {z} := by
    have hCle : C ≤ B := hT ▸ le_sSup hCT
    exact (UpperApproxSet.le_iff_subset.mp hCle).trans hBsub
  have hCEq : C = B := SetLike.coe_injective
    ((subset_antisymm hCsub (singleton_subset_iff.mpr hzC)).trans hBeq.symm)
  exact hCEq ▸ hCT

/-- For an arbitrary binary relation `R`, `RoughDM R` is join-irreducibly spatial if and only if
both `UpperApproxSet R` and `UpperApproxSet (flip R)` are join-irreducibly spatial. -/
theorem isSupSpatial_roughDM_iff (R : U → U → Prop) :
    Order.IsSupSpatial (RoughDM R) ↔
      Order.IsSupSpatial (UpperApproxSet R) ∧ Order.IsSupSpatial (UpperApproxSet (flip R)) := by
  constructor
  · intro hsp
    have hsp' : ∀ z : RoughDM R, ∃ S ⊆ {j : RoughDM R | CompleteSupIrred j}, z = sSup S := by
      rwa [Order.isSupSpatial_iff, isSupDense_iff] at hsp
    refine ⟨?_, ?_⟩
    · rw [Order.isSupSpatial_iff, isSupDense_iff]
      intro C
      suffices hSing : ∀ y : U, ∃ T ⊆ {B : UpperApproxSet R | CompleteSupIrred B},
          UpperApproxSet.ofSet R {y} = sSup T by
        choose T hTirred hTeq using hSing
        refine ⟨⋃ y ∈ lowerApprox (flip R) (C : Set U), T y, ?_, ?_⟩
        · rintro B hB
          rcases mem_iUnion₂.mp hB with ⟨y, _, hyB⟩
          exact hTirred y hyB
        · have hC := C.eq_biSup_ofSet_singleton
          have hSupEq :
              sSup (⋃ y ∈ lowerApprox (flip R) (C : Set U), T y) =
                ⨆ y ∈ lowerApprox (flip R) (C : Set U), sSup (T y) := by
            refine le_antisymm (sSup_le fun B hB ↦ ?_) (iSup₂_le fun y hy ↦ sSup_le_sSup ?_)
            · rcases mem_iUnion₂.mp hB with ⟨y, hy, hyB⟩
              exact le_iSup₂_of_le y hy (le_sSup hyB)
            · exact subset_biUnion_of_mem hy
          rw [hSupEq]
          conv_lhs => rw [hC]
          exact iSup_congr fun y ↦ iSup_congr fun _ ↦ hTeq y
      intro y
      by_cases hne : (relNbh (flip R) y ∩ singletonSet R).Nonempty
      · rcases hne with ⟨s, hsy, hs⟩
        exact ⟨{UpperApproxSet.ofSet R {y}},
          singleton_subset_iff.mpr
            (completeSupIrred_upperApproxSet_of_mem_inter_singletonSet hs hsy),
          sSup_singleton.symm⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        let p : RoughDM R := RoughDM.ofSet R {y}
        have hpFst : p.fst = ⊥ := fst_ofSet_singleton_eq_bot_of_disjoint hne
        obtain ⟨S, hS, hpS⟩ := hsp' p
        have hS_fst_bot : ∀ q ∈ S, q.fst = ⊥ := fun q hqS ↦ by
          have hle : q.fst ≤ p.fst := (hpS ▸ le_sSup hqS).1
          rw [hpFst] at hle
          exact le_bot_iff.mp hle
        have hS_snd_irred : ∀ B ∈ RoughDM.snd '' S, CompleteSupIrred B := by
          rintro B ⟨q, hqS, rfl⟩
          have hqIrr : CompleteSupIrred q := hS hqS
          have hqBot : q.fst = ⊥ := hS_fst_bot q hqS
          have hqDecomp :
              q = sSup ((fun b ↦ RoughDM.ofSet R {b}) '' lowerApprox (flip R) (q.snd : Set U)) := by
            have hSup := q.eq_sup_biSup
            have hLeftBot : RoughDM.ofSet R (upperApprox (flip R) (q.fst : Set U)) = ⊥ := by
              rw [hqBot, upperApprox_flip_coe_bot]
              apply RoughDM.ext <;> apply SetLike.coe_injective
              · rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_bot,
                  LowerApproxSet.coe_bot]
              · rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, upperApprox_empty,
                  RoughDM.snd_bot, UpperApproxSet.coe_bot]
            rw [hLeftBot, bot_sup_eq] at hSup
            exact hSup.trans sSup_image.symm
          rcases hqIrr _ hqDecomp with ⟨b, _, rfl⟩
          exact completeSupIrred_upperApproxSet_of_roughDM_ofSet_singleton_fst_bot hqIrr hqBot
        refine ⟨RoughDM.snd '' S, hS_snd_irred, ?_⟩
        change p.snd = sSup (RoughDM.snd '' S)
        rw [hpS, RoughDM.snd_sSup]
    · rw [Order.isSupSpatial_iff, isSupDense_iff]
      intro B₀
      let p : RoughDM R := RoughDM.ofSet R (B₀ : Set U)
      obtain ⟨S, hS, hpS⟩ := hsp' p
      let f : RoughDM R → UpperApproxSet (flip R) :=
        fun q ↦ UpperApproxSet.ofSet (flip R) (q.fst : Set U)
      let T : Set (UpperApproxSet (flip R)) := {B ∈ f '' S | B ≠ ⊥}
      have hB₀ : B₀ = sSup T := by
        let e := upperApproxSetFlipOrderIsoLowerApproxSet R
        have heq : B₀ = sSup (f '' S) := by
          have hFst : p.fst = sSup (RoughDM.fst '' S) := by
            rw [hpS, RoughDM.fst_sSup]
          have hMap := congrArg e.symm hFst
          rw [map_sSup, ← image_comp] at hMap
          have hComp : e.symm ∘ RoughDM.fst = f := rfl
          have hpFst : e.symm p.fst = B₀ := B₀.ofSet_lowerApprox_flip_coe
          rw [hComp, hpFst] at hMap
          exact hMap
        refine le_antisymm ?_ (sSup_le fun B hBT ↦ heq ▸ le_sSup hBT.1)
        conv_lhs => rw [heq]
        refine sSup_le fun B hBS ↦ ?_
        by_cases hbot : B = ⊥
        · rw [hbot]; exact bot_le
        · exact le_sSup ⟨hBS, hbot⟩
      refine ⟨T, ?_, hB₀⟩
      rintro B ⟨⟨q, hqS, rfl⟩, hBne⟩
      have hqIrr : CompleteSupIrred q := hS hqS
      have hqDecomp :
          q = sSup ({RoughDM.ofSet R (upperApprox (flip R) (q.fst : Set U))} ∪
            (fun b ↦ RoughDM.ofSet R {b}) '' lowerApprox (flip R) (q.snd : Set U)) := by
        rw [sSup_union, sSup_singleton, sSup_image]
        exact q.eq_sup_biSup
      rcases hqIrr _ hqDecomp with (hqEq | ⟨b, _, hqEq⟩)
      · exact completeSupIrred_upperApproxSet_flip_of_roughDM_eq_ofSet_upperApprox_flip hqIrr hqEq
      · have hBsub : (f q : Set U) ⊆ {b} := by
          have hqFst : (q.fst : Set U) = lowerApprox R {b} := by
            have := congrArg (fun r : RoughDM R ↦ (r.fst : Set U)) hqEq
            simpa [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet] using this.symm
          rw [UpperApproxSet.coe_ofSet, hqFst]
          exact upperApprox_flip_lowerApprox_subset R {b}
        exact completeSupIrred_upperApproxSet_flip_of_subset_singleton hBne hBsub
  · rintro ⟨hSpR, hSpFlip⟩
    rw [Order.isSupSpatial_iff, isSupDense_iff] at hSpR hSpFlip ⊢
    intro p
    obtain ⟨S₁, hS₁, hB₁⟩ := hSpFlip (UpperApproxSet.ofSet (flip R) (p.fst : Set U))
    let g₁ : UpperApproxSet (flip R) → RoughDM R := fun B ↦ RoughDM.ofSet R (B : Set U)
    have hp₁ : RoughDM.ofSet R (upperApprox (flip R) (p.fst : Set U)) = sSup (g₁ '' S₁) := by
      let e := upperApproxSetFlipOrderIsoLowerApproxSet R
      apply RoughDM.ext
      · have hFstImg : RoughDM.fst '' (g₁ '' S₁) = e '' S₁ := by
          ext A
          simp only [mem_image, g₁]
          constructor
          · rintro ⟨_, ⟨B, hBS, rfl⟩, rfl⟩
            exact ⟨B, hBS, rfl⟩
          · rintro ⟨B, hBS, rfl⟩
            exact ⟨RoughDM.ofSet R (B : Set U), ⟨B, hBS, rfl⟩, rfl⟩
        rw [RoughDM.fst_sSup, hFstImg, ← map_sSup e, ← hB₁]
        rfl
      · apply SetLike.coe_injective
        rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, RoughDM.snd_sSup,
          UpperApproxSet.coe_sSup, ← image_comp, biUnion_image]
        simp only [comp_apply, g₁, RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet]
        have hB₁coe :
            (⋃ B ∈ S₁, (B : Set U)) = upperApprox (flip R) (p.fst : Set U) := by
          simpa [UpperApproxSet.coe_sSup, UpperApproxSet.coe_ofSet] using
            (congrArg SetLike.coe hB₁).symm
        calc
          upperApprox R (upperApprox (flip R) (p.fst : Set U))
              = upperApprox R (⋃ B ∈ S₁, (B : Set U)) := by rw [hB₁coe]
          _ = upperApprox R (⋃₀ ((fun B : UpperApproxSet (flip R) ↦ (B : Set U)) '' S₁)) := by
            rw [sUnion_image]
          _ = ⋃ B ∈ S₁, upperApprox R (B : Set U) := by rw [upperApprox_sUnion, biUnion_image]
    have hg₁Irred : ∀ q ∈ g₁ '' S₁, CompleteSupIrred q := by
      rintro _ ⟨B, hBS, rfl⟩
      obtain ⟨y, hyEq, _⟩ := exists_relNbh_of_completeSupIrred_upperApproxSet_flip (hS₁ hBS)
      have hBy : (B : Set U) = upperApprox (flip R) {y} := by
        rw [hyEq, UpperApproxSet.coe_ofSet]
      have hirrY : CompleteSupIrred (UpperApproxSet.ofSet (flip R) {y}) := hyEq ▸ hS₁ hBS
      simpa [g₁, hBy] using completeSupIrred_roughDM_ofSet_upperApprox_flip_singleton hirrY
    have hPieceB : ∀ b ∈ lowerApprox (flip R) (p.snd : Set U),
        ∃ S_b ⊆ {q : RoughDM R | CompleteSupIrred q}, RoughDM.ofSet R {b} = sSup S_b := by
      intro b _
      by_cases hne : (relNbh (flip R) b ∩ singletonSet R).Nonempty
      · rcases hne with ⟨s, hsb, hs⟩
        refine ⟨{RoughDM.ofSet R {b}}, singleton_subset_iff.mpr ?_, sSup_singleton.symm⟩
        exact completeSupIrred_roughDM_ofSet_singleton
          (completeSupIrred_upperApproxSet_of_mem_inter_singletonSet hs hsb)
      · rw [not_nonempty_iff_eq_empty] at hne
        obtain ⟨T, hT, hTb⟩ := hSpR (UpperApproxSet.ofSet R {b})
        have hTdisj : ∀ C ∈ T, (C : Set U) ∩ singletonSet R = ∅ := by
          intro C hCT
          have hCsub : (C : Set U) ⊆ relNbh (flip R) b := by
            have hCle : C ≤ UpperApproxSet.ofSet R {b} := hTb ▸ le_sSup hCT
            simpa [UpperApproxSet.le_iff_subset] using hCle
          exact subset_empty_iff.mp (hne ▸ inter_subset_inter_left (singletonSet R) hCsub)
        let S_b : Set (RoughDM R) := {q : RoughDM R | q.fst = ⊥ ∧ q.snd ∈ T}
        refine ⟨S_b, ?_, ?_⟩
        · rintro q ⟨hqFst, hqT⟩
          obtain ⟨y, hyEq, _⟩ := exists_relNbh_flip_of_completeSupIrred_upperApproxSet (hT hqT)
          have hqSnd : q.snd = UpperApproxSet.ofSet R {y} := hyEq
          have hyDisj : relNbh (flip R) y ∩ singletonSet R = ∅ := by
            have hyCoe : relNbh (flip R) y = (q.snd : Set U) := by
              rw [hqSnd, UpperApproxSet.coe_ofSet, upperApprox_singleton]
            rw [hyCoe]
            exact hTdisj q.snd hqT
          have hqEq : q = RoughDM.ofSet R {y} :=
            RoughDM.ext (hqFst.trans (fst_ofSet_singleton_eq_bot_of_disjoint hyDisj).symm) hqSnd
          rw [hqEq]
          exact completeSupIrred_roughDM_ofSet_singleton (hyEq ▸ hT hqT)
        · have hSbSnd : RoughDM.snd '' S_b = T := by
            ext C
            simp only [mem_image, S_b, mem_ofPred_eq]
            exact ⟨fun ⟨q, hq, hEq⟩ ↦ hEq ▸ hq.2,
              fun hCT ↦ ⟨liftBotRoughDM C (hTdisj C hCT), ⟨rfl, hCT⟩, rfl⟩⟩
          apply RoughDM.ext
          · rw [fst_ofSet_singleton_eq_bot_of_disjoint hne, RoughDM.fst_sSup]
            refine le_antisymm bot_le (sSup_le ?_)
            rintro _ ⟨q, hq, rfl⟩
            exact hq.1.le
          · rw [RoughDM.snd_ofSet, RoughDM.snd_sSup, hSbSnd, hTb]
    choose S_b hS_b_irred hS_b_eq using hPieceB
    refine ⟨(g₁ '' S₁) ∪ ⋃ (b : U) (hb : b ∈ lowerApprox (flip R) (p.snd : Set U)), S_b b hb,
      ?_, ?_⟩
    · rintro q (hq | hq)
      · exact hg₁Irred q hq
      · rcases mem_iUnion₂.mp hq with ⟨b, hb, hqb⟩
        exact hS_b_irred b hb hqb
    · rw [sSup_union, ← hp₁]
      have hpBi :
          sSup (⋃ (b : U) (hb : b ∈ lowerApprox (flip R) (p.snd : Set U)), S_b b hb) =
            ⨆ b ∈ lowerApprox (flip R) (p.snd : Set U), RoughDM.ofSet R {b} := by
        refine le_antisymm (sSup_le fun q hq ↦ ?_) (iSup₂_le fun b hb ↦ ?_)
        · rcases mem_iUnion₂.mp hq with ⟨b, hb, hqb⟩
          exact le_iSup₂_of_le b hb (by rw [hS_b_eq b hb]; exact le_sSup hqb)
        · rw [hS_b_eq b hb]
          exact sSup_le fun q hq ↦ le_sSup (mem_iUnion₂.mpr ⟨b, hb, hq⟩)
      rw [hpBi]
      exact p.eq_sup_biSup

/-- For a quasiorder `R`, `RoughDM R` is join-irreducibly spatial. -/
theorem isSupSpatial_roughDM_of_quasiorder (R : U → U → Prop) [Std.Refl R] [IsTrans U R] :
    Order.IsSupSpatial (RoughDM R) :=
  (isSupSpatial_roughDM_iff R).mpr
    ⟨isSupSpatial_upperApproxSet_of_quasiorder R,
      isSupSpatial_upperApproxSet_flip_of_quasiorder R⟩

end SpatialityRoughDM

section CoreSpatiality

variable {U : Type*}

private lemma upperApproxSet_flip_spatial_distrib_iff_core (R : U → U → Prop) :
    (Order.IsSupSpatial (UpperApproxSet (flip R)) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip R)))) ↔
      ∀ x : U, relNbh R x =
        ⋃ y ∈ {y : U | relNbh R y ⊆ relNbh R x ∧ (nbhdCore R y).Nonempty}, relNbh R y := by
  rw [upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff]
  simp_rw [completeSupPrime_relNbh_iff_nonempty_nbhdCore]
  constructor
  · intro h x
    obtain ⟨Y, hYcore, hxY⟩ := h x
    refine subset_antisymm ?_ (iUnion₂_subset fun _ hy ↦ hy.1)
    rw [hxY]
    refine iUnion₂_subset fun y hyY ↦ subset_biUnion_of_mem ⟨?_, hYcore y hyY⟩
    exact subset_biUnion_of_mem hyY
  · intro h x
    exact ⟨{y : U | relNbh R y ⊆ relNbh R x ∧ (nbhdCore R y).Nonempty},
      fun _ hy ↦ hy.2, h x⟩

/-- For any binary relation `R` on `U`, `RoughDM R` is join-irreducibly spatial and completely
distributive if and only if every neighborhood `R(x)` is the union of all `R(y) ⊆ R(x)` with
nonempty core `nbhdCore R y` and every inverse neighborhood `\breve{R}(x)` is the union of all
`\breve{R}(y) ⊆ \breve{R}(x)` with nonempty inverse core `nbhdCore (flip R) y`. -/
theorem isSupSpatial_and_completelyDistrib_roughDM_iff (R : U → U → Prop) :
    (Order.IsSupSpatial (RoughDM R) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R))) ↔
      (∀ x : U, relNbh R x =
        ⋃ y ∈ {y : U | relNbh R y ⊆ relNbh R x ∧ (nbhdCore R y).Nonempty}, relNbh R y) ∧
      (∀ x : U, relNbh (flip R) x =
        ⋃ y ∈ {y : U | relNbh (flip R) y ⊆ relNbh (flip R) x ∧
          (nbhdCore (flip R) y).Nonempty}, relNbh (flip R) y) := by
  rw [← upperApproxSet_flip_spatial_distrib_iff_core R,
    ← upperApproxSet_flip_spatial_distrib_iff_core (flip R),
    isSupSpatial_roughDM_iff,
    ← roughDM_completelyDistrib_iff_upperApproxSet_flip,
    ← roughDM_completelyDistrib_iff_upperApproxSet]
  tauto

/-- Raney--Alexandroff characterization applied to `RoughDM R`: `RoughDM R` is join-irreducibly
spatial and completely distributive if and only if it is order-isomorphic to the open-set lattice
of an Alexandrov-discrete topological space. -/
theorem isSupSpatial_and_completelyDistrib_roughDM_iff_exists_alexandrovOpens
    {U : Type u} (R : U → U → Prop) :
    (Order.IsSupSpatial (RoughDM R) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R))) ↔
      ∃ (X : Type u) (t : TopologicalSpace X), @AlexandrovDiscrete X t ∧
        Nonempty (RoughDM R ≃o @TopologicalSpace.Opens X t) := by
  rw [and_comm, ← Order.isSupDense_completeSupPrime_iff_completelyDistrib_isSupSpatial,
    Order.isSupDense_completeSupPrime_iff_exists_alexandrovOpens]

end CoreSpatiality

section Benchmarks

private theorem bench_complDistrRel_roughDM_spatial_and_distrib :
    Order.IsSupSpatial (RoughDM complDistrRel) ∧
      Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM complDistrRel)) := by
  have h := complDistrRel_isSupSpatial_and_completelyDistrib
  exact ⟨(isSupSpatial_roughDM_iff complDistrRel).mpr ⟨h.2.1, h.1.1⟩,
    (roughDM_completelyDistrib_iff_upperApproxSet complDistrRel).mpr h.2.2⟩

private theorem bench_noJoinIrredRel_roughDM_not_isSupSpatial :
    ¬ Order.IsSupSpatial (RoughDM noJoinIrredRel) := by
  intro hsp
  exact not_isSupSpatial_upperApproxSet_flip_noJoinIrredRel
    ((isSupSpatial_roughDM_iff noJoinIrredRel).mp hsp).2

private theorem bench_nat_le_roughDM_spatial_and_distrib :
    Order.IsSupSpatial (RoughDM (· ≤ · : ℕ → ℕ → Prop)) ∧
      Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM (· ≤ · : ℕ → ℕ → Prop))) :=
  ⟨isSupSpatial_roughDM_of_quasiorder (· ≤ · : ℕ → ℕ → Prop),
    completelyDistrib_roughDM_of_quasiorder (· ≤ · : ℕ → ℕ → Prop)⟩

private theorem bench_nonrefl_bool_roughDM_isSupSpatial :
    let R : Bool → Bool → Prop := fun x y ↦ x = false ∧ y = true
    ¬ Std.Refl R ∧ Order.IsSupSpatial (RoughDM R) := by
  intro R
  refine ⟨fun hrefl ↦ Bool.false_ne_true (hrefl.refl false).2, ?_⟩
  rw [isSupSpatial_roughDM_iff, isSupSpatial_upperApproxSet_iff,
    isSupSpatial_upperApproxSet_flip_iff]
  constructor
  · rintro (_ | _)
    · refine ⟨∅, by simp, ?_⟩
      ext z
      simp [mem_relNbh, flip, R]
    · refine ⟨{true}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy]
      exact completeSupIrred_upperApproxSet_of_mem_inter_singletonSet
        (b := true) (s := false) ⟨true, by ext z; simp [mem_relNbh, R]⟩
        (by simp [mem_relNbh, flip, R])
  · rintro (_ | _)
    · refine ⟨{false}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy]
      exact completeSupIrred_upperApproxSet_of_mem_inter_singletonSet (R := flip R)
        (b := false) (s := true) ⟨false, by ext z; simp [mem_relNbh, flip, R]⟩
        (by simp [mem_relNbh, R])
    · refine ⟨∅, by simp, ?_⟩
      ext z
      simp [mem_relNbh, R]

end Benchmarks

end RoughSet

end Papers.arxiv_2412_10863
