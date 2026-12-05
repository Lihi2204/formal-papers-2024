module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sets.Opens

/-!
# Locally Indiscrete Spaces and Open/Closed-Irreducible Maps

This file develops the topological foundations for weakly Boolean spaces and open/closed-irreducible
maps (`arXiv:2405.04625v1`) under standard Lean axioms:

1. **Locally indiscrete spaces**: `TopologicalSpace.IsLocallyIndiscrete`, equivalence with closed
   and open sets coinciding, the Boolean algebra `Opens.booleanAlgebraOfLocallyIndiscrete`, the
   complement characterization for `K ∪ M` (`M` open), automatic discreteness of locally indiscrete
   `T₀` spaces, and closedness/discreteness of finite subsets in Hausdorff spaces.
2. **Open- and closed-irreducible spaces**: `TopologicalSpace.IsOpenIrreducibleSpace` (equivalent
   to `PreirreducibleSpace`), `TopologicalSpace.IsClosedIrreducibleSpace`, and examples from
   subsingletons, point closures, and directed posets under `TopologicalSpace.upperClosedTopology`.
3. **Open- and closed-irreducible maps**: `Topology.IsOpenIrreducibleMap` and
   `Topology.IsClosedIrreducibleMap`, identity/composition closure, embeddings, maps to `Unique`
   spaces, fiberwise criteria, and adjoint characterizations via `IsOpenMap.opensShriek`
   ($f_! \dashv f^{-1}$) and `IsClosedMap.opensStar` ($f^{-1} \dashv f_*$) on `Opens`.

## Main declarations

- `TopologicalSpace.IsLocallyIndiscrete`, `TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete`
- `TopologicalSpace.forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl`
- `TopologicalSpace.discreteTopology_of_isLocallyIndiscrete_t0Space`
- `TopologicalSpace.IsOpenIrreducibleSpace`, `TopologicalSpace.IsClosedIrreducibleSpace`
- `TopologicalSpace.upperClosedTopology`,
  `TopologicalSpace.isClosedIrreducibleSpace_upperClosedTopology`
- `Topology.IsOpenIrreducibleMap`, `Topology.IsClosedIrreducibleMap`
- `IsOpenMap.opensShriek`, `IsClosedMap.opensStar`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.04625v1`):

- Subsection `\ref{SubsectionWBIOverSpaces}` (`main.tex` L260–281, L298–300, L430):
  - Locally indiscrete spaces: `TopologicalSpace.IsLocallyIndiscrete`,
    `TopologicalSpace.isLocallyIndiscrete_iff_forall_isClosed_isOpen`,
    `TopologicalSpace.isLocallyIndiscrete_iff_forall_isOpen_isClosed`.
  - `\label{Well-definedCore}`:
    `TopologicalSpace.forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl`,
    `TopologicalSpace.forall_isOpen_isOpen_compl_union_iff_isLocallyIndiscrete_compl`,
    `TopologicalSpace.forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_sdiff`.
  - Unlabelled `T₀` discreteness lemma (`main.tex` L276–281):
    `TopologicalSpace.discreteTopology_of_isLocallyIndiscrete_t0Space`.
  - `\label{ExamOfHaus}`: `TopologicalSpace.isLocallyIndiscrete_iff_discreteTopology`,
    `TopologicalSpace.isClosed_and_discreteTopology_and_isLocallyIndiscrete_of_finite`.
  - `\label{ExamplesOfGeometricCats}`: `TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete`,
    `TopologicalSpace.Opens.instComplementedLatticeOfIsLocallyIndiscrete`,
    `TopologicalSpace.Opens.comap_compl_of_isLocallyIndiscrete`,
    `TopologicalSpace.Opens.comap_himp_of_isLocallyIndiscrete`.
- Subsection `\ref{OpenClosedIrreducible}` (`main.tex` L306–329):
  - Spaces and examples (`main.tex` L306–314): `TopologicalSpace.IsOpenIrreducibleSpace`,
    `TopologicalSpace.isOpenIrreducibleSpace_iff_preirreducibleSpace`,
    `TopologicalSpace.IsClosedIrreducibleSpace`,
    `TopologicalSpace.isOpenIrreducibleSpace_of_subsingleton`,
    `TopologicalSpace.isClosedIrreducibleSpace_of_subsingleton`,
    `TopologicalSpace.isOpenIrreducibleSpace_of_closure_singleton_eq_univ`,
    `TopologicalSpace.isClosedIrreducibleSpace_iff_closure_singleton_inter_nonempty`,
    `TopologicalSpace.upperClosedTopology`,
    `TopologicalSpace.isClosedIrreducibleSpace_upperClosedTopology`.
  - Maps and `Opens` adjoints (`main.tex` L318–329): `Topology.IsOpenIrreducibleMap`,
    `Topology.IsClosedIrreducibleMap`, `Topology.IsOpenIrreducibleMap.id`,
    `Topology.IsOpenIrreducibleMap.comp`, `Topology.IsClosedIrreducibleMap.id`,
    `Topology.IsClosedIrreducibleMap.comp`, `Topology.isOpenIrreducibleMap_of_injective`,
    `Topology.IsOpenEmbedding.isOpenIrreducibleMap`,
    `Topology.isClosedIrreducibleMap_of_injective`,
    `Topology.IsClosedEmbedding.isClosedIrreducibleMap`,
    `Topology.isOpenIrreducibleMap_to_unique_iff`,
    `Topology.isClosedIrreducibleMap_to_unique_iff`,
    `Topology.isOpenIrreducibleMap_iff_forall_fiber`,
    `Topology.isClosedIrreducibleMap_iff_forall_fiber`, `IsOpenMap.opensShriek`,
    `IsOpenMap.galoisConnection_opensShriek_comap`,
    `IsOpenMap.isOpenIrreducibleMap_iff_opensShriek_map_inf`, `IsClosedMap.opensStar`,
    `IsClosedMap.galoisConnection_comap_opensStar`,
    `IsClosedMap.isClosedIrreducibleMap_iff_opensStar_map_sup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04625

open Function Set Topology _root_.TopologicalSpace

namespace TopologicalSpace

/-! ### Locally indiscrete spaces -/

/-- A topological space `X` is locally indiscrete if every point `x : X` belongs to an open subset
whose induced subspace topology is indiscrete. -/
class IsLocallyIndiscrete (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point admits an open neighborhood carrying the indiscrete subspace topology. -/
  exists_open_indiscrete : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IndiscreteTopology U

section LocallyIndiscrete

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding characterization of `TopologicalSpace.IsLocallyIndiscrete`. -/
theorem isLocallyIndiscrete_def :
    IsLocallyIndiscrete X ↔ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IndiscreteTopology U :=
  ⟨fun h ↦ h.exists_open_indiscrete, fun h ↦ ⟨h⟩⟩

/-- A topological space is locally indiscrete if and only if every open subset is closed. -/
theorem isLocallyIndiscrete_iff_forall_isOpen_isClosed :
    IsLocallyIndiscrete X ↔ ∀ U : Set X, IsOpen U → IsClosed U := by
  refine ⟨fun h V hV ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨U, hU, hxU, hInd⟩ := h.exists_open_indiscrete x
    refine ⟨U, ?_, hU, hxU⟩
    have hpre : IsOpen (((↑) : U → X) ⁻¹' V) := hV.preimage continuous_subtype_val
    rcases (IndiscreteTopology.isOpen_iff (((↑) : U → X) ⁻¹' V)).mp hpre with h_empty | h_univ
    · intro y hyU hyV
      have hy : (⟨y, hyU⟩ : U) ∈ ((↑) : U → X) ⁻¹' V := hyV
      rw [h_empty] at hy
      exact hy
    · exfalso
      have hx' : (⟨x, hxU⟩ : U) ∈ ((↑) : U → X) ⁻¹' V := by
        rw [h_univ]
        exact mem_univ _
      exact hx hx'
  · have h_cl : ∀ K : Set X, IsClosed K → IsOpen K := fun K hK ↦
      isClosed_compl_iff.mp (h Kᶜ hK.isOpen_compl)
    refine ⟨closure ({x} : Set X), h_cl _ isClosed_closure, subset_closure (mem_singleton x), ?_⟩
    refine ⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩
    rw [isOpen_top_iff]
    refine ⟨fun hW ↦ ?_, ?_⟩
    · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
      by_cases hxV : x ∈ V
      · right
        have hsub : closure ({x} : Set X) ⊆ V :=
          closure_minimal (singleton_subset_iff.mpr hxV) (h V hV)
        exact eq_univ_of_forall fun u ↦ hsub u.2
      · left
        have hsub : closure ({x} : Set X) ⊆ Vᶜ :=
          closure_minimal (singleton_subset_iff.mpr hxV) hV.isClosed_compl
        exact eq_empty_of_forall_notMem fun u hu ↦ hsub u.2 hu
    · rintro (rfl | rfl) <;> simp

/-- A topological space is locally indiscrete if and only if every closed subset is open. -/
theorem isLocallyIndiscrete_iff_forall_isClosed_isOpen :
    IsLocallyIndiscrete X ↔ ∀ K : Set X, IsClosed K → IsOpen K := by
  rw [isLocallyIndiscrete_iff_forall_isOpen_isClosed]
  exact ⟨fun h K hK ↦ isClosed_compl_iff.mp (h Kᶜ hK.isOpen_compl),
    fun h U hU ↦ isOpen_compl_iff.mp (h Uᶜ hU.isClosed_compl)⟩

/-- In a locally indiscrete space, every closed subset is open. -/
theorem IsLocallyIndiscrete.isOpen_of_isClosed [IsLocallyIndiscrete X] {K : Set X}
    (hK : IsClosed K) : IsOpen K :=
  isLocallyIndiscrete_iff_forall_isClosed_isOpen.mp ‹_› K hK

/-- In a locally indiscrete space, every open subset is closed. -/
theorem IsLocallyIndiscrete.isClosed_of_isOpen [IsLocallyIndiscrete X] {U : Set X}
    (hU : IsOpen U) : IsClosed U :=
  isLocallyIndiscrete_iff_forall_isOpen_isClosed.mp ‹_› U hU

/-- In a locally indiscrete space, a subset is clopen if and only if it is open. -/
@[scoped simp, scoped grind =]
theorem IsLocallyIndiscrete.isClopen_iff_isOpen [IsLocallyIndiscrete X] {U : Set X} :
    IsClopen U ↔ IsOpen U :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨IsLocallyIndiscrete.isClosed_of_isOpen h, h⟩⟩

/-- In a locally indiscrete space, a subset is clopen if and only if it is closed. -/
@[scoped grind =]
theorem IsLocallyIndiscrete.isClopen_iff_isClosed [IsLocallyIndiscrete X] {K : Set X} :
    IsClopen K ↔ IsClosed K :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, IsLocallyIndiscrete.isOpen_of_isClosed h⟩⟩

/-- Every discrete topological space is locally indiscrete. -/
instance instIsLocallyIndiscreteOfDiscreteTopology [DiscreteTopology X] :
    IsLocallyIndiscrete X :=
  isLocallyIndiscrete_iff_forall_isClosed_isOpen.mpr fun K _ ↦ isOpen_discrete K

/-- Every indiscrete topological space is locally indiscrete. -/
instance instIsLocallyIndiscreteOfIndiscreteTopology [IndiscreteTopology X] :
    IsLocallyIndiscrete X :=
  isLocallyIndiscrete_iff_forall_isClosed_isOpen.mpr fun K hK ↦
    (IndiscreteTopology.isOpen_iff K).mpr ((IndiscreteTopology.isClosed_iff K).mp hK)

/-- Pulling back a locally indiscrete topology along an inducing map yields a locally indiscrete
space. -/
theorem isLocallyIndiscrete_of_isInducing {f : X → Y} (hf : IsInducing f)
    [IsLocallyIndiscrete Y] : IsLocallyIndiscrete X := by
  rw [isLocallyIndiscrete_iff_forall_isClosed_isOpen]
  intro L hL
  obtain ⟨K, hK, rfl⟩ := hf.isClosed_iff.mp hL
  exact (IsLocallyIndiscrete.isOpen_of_isClosed hK).preimage hf.continuous

/-- Every subspace of a locally indiscrete space is locally indiscrete. -/
instance instIsLocallyIndiscreteSubtype [IsLocallyIndiscrete X] (S : Set X) :
    IsLocallyIndiscrete ↥S :=
  isLocallyIndiscrete_of_isInducing IsInducing.subtypeVal

/-- For an open subset `M` of `X`, `K ∪ M` is open for every closed subset `K` of `X` if and only
if the complement subspace `↥Mᶜ` is locally indiscrete. -/
theorem forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl {M : Set X} (hM : IsOpen M) :
    (∀ K : Set X, IsClosed K → IsOpen (K ∪ M)) ↔ IsLocallyIndiscrete ↥(Mᶜ) := by
  rw [isLocallyIndiscrete_iff_forall_isClosed_isOpen]
  refine ⟨fun h L hL ↦ ?_, fun h K hK ↦ ?_⟩
  · obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.mp hL
    have hpre : ((↑) : ↥(Mᶜ) → X) ⁻¹' (K ∪ M) = ((↑) : ↥(Mᶜ) → X) ⁻¹' K :=
      Set.ext fun x ↦ or_iff_left x.2
    exact hpre ▸ (h K hK).preimage continuous_subtype_val
  · obtain ⟨U, hU, hUK⟩ := isOpen_induced_iff.mp (h _ (hK.preimage continuous_subtype_val))
    have heq : K ∪ M = U ∪ M := Set.ext fun x ↦ by
      by_cases hx : x ∈ M
      · exact ⟨fun _ ↦ Or.inr hx, fun _ ↦ Or.inr hx⟩
      · have hx' : (⟨x, hx⟩ : ↥(Mᶜ)) ∈ ((↑) : ↥(Mᶜ) → X) ⁻¹' U ↔
            (⟨x, hx⟩ : ↥(Mᶜ)) ∈ ((↑) : ↥(Mᶜ) → X) ⁻¹' K := by rw [hUK]
        exact or_congr_left hx'.symm
    exact heq ▸ hU.union hM

/-- Set-difference form of `forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl` with
`Set.univ \ M`. -/
theorem forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_sdiff {M : Set X} (hM : IsOpen M) :
    (∀ K : Set X, IsClosed K → IsOpen (K ∪ M)) ↔ IsLocallyIndiscrete ↥(Set.univ \ M) := by
  rw [← compl_eq_univ_sdiff]
  exact forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl hM

/-- Open-complement reformulation of `forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl`:
for an open subset `M`, `Uᶜ ∪ M` is open for all open `U` if and only if `↥Mᶜ` is locally
indiscrete. -/
theorem forall_isOpen_isOpen_compl_union_iff_isLocallyIndiscrete_compl {M : Set X}
    (hM : IsOpen M) :
    (∀ U : Set X, IsOpen U → IsOpen (Uᶜ ∪ M)) ↔ IsLocallyIndiscrete ↥(Mᶜ) := by
  rw [← forall_isClosed_isOpen_union_iff_isLocallyIndiscrete_compl hM]
  exact ⟨fun h K hK ↦ by simpa only [compl_compl] using h Kᶜ hK.isOpen_compl,
    fun h U hU ↦ h Uᶜ hU.isClosed_compl⟩

variable (X) in
/-- Every locally indiscrete `T₀` topological space carries the discrete topology. -/
theorem discreteTopology_of_isLocallyIndiscrete_t0Space [IsLocallyIndiscrete X] [T0Space X] :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U, hU, hxU, hInd⟩ := IsLocallyIndiscrete.exists_open_indiscrete x
  have hSub : Subsingleton ↥U := subsingleton_iff_indiscreteTopology.mpr hInd
  have hEq : U = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨hxU, fun y hyU ↦ congrArg Subtype.val (hSub.elim ⟨y, hyU⟩ ⟨x, hxU⟩)⟩
  rwa [← hEq]

/-- A `T₀` topological space is locally indiscrete if and only if it is discrete. -/
theorem isLocallyIndiscrete_iff_discreteTopology [T0Space X] :
    IsLocallyIndiscrete X ↔ DiscreteTopology X :=
  ⟨fun _ ↦ discreteTopology_of_isLocallyIndiscrete_t0Space X, fun _ ↦ inferInstance⟩

/-- Every finite subset of a `T₁` space carries a locally indiscrete subspace topology. -/
theorem isLocallyIndiscrete_of_finite [T1Space X] {N : Set X} (hN : N.Finite) :
    IsLocallyIndiscrete ↥N := by
  have hFin : Finite ↥N := hN.to_subtype
  infer_instance

/-- In a Hausdorff space, every finite subset `N` is closed, discrete as a subspace, and locally
indiscrete as a subspace. -/
theorem isClosed_and_discreteTopology_and_isLocallyIndiscrete_of_finite [T2Space X] {N : Set X}
    (hN : N.Finite) : IsClosed N ∧ DiscreteTopology ↥N ∧ IsLocallyIndiscrete ↥N := by
  have hFin : Finite ↥N := hN.to_subtype
  exact ⟨hN.isClosed, inferInstance, inferInstance⟩

end LocallyIndiscrete

namespace Opens

section LocallyIndiscrete

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a locally indiscrete space, the Heyting complement `Uᶜ` in `TopologicalSpace.Opens X` has
underlying set `(U : Set X)ᶜ`. -/
@[scoped simp, scoped grind =]
theorem coe_compl_of_isLocallyIndiscrete [IsLocallyIndiscrete X] (U : Opens X) :
    ((Uᶜ : Opens X) : Set X) = (U : Set X)ᶜ := by
  rw [Opens.coe_compl_eq_interior_compl,
    (IsLocallyIndiscrete.isOpen_of_isClosed U.isOpen.isClosed_compl).interior_eq]

/-- In a locally indiscrete space, the lattice `TopologicalSpace.Opens X` is complemented. -/
scoped instance instComplementedLatticeOfIsLocallyIndiscrete [IsLocallyIndiscrete X] :
    ComplementedLattice (Opens X) where
  exists_isCompl U := ⟨Uᶜ, IsCompl.of_eq (Opens.ext (by simp)) (Opens.ext (by simp))⟩

variable (X) in
/-- The Boolean algebra structure on `TopologicalSpace.Opens X` for a locally indiscrete space `X`,
extending its existing bounded distributive lattice, complement, and Heyting implication. -/
@[instance_reducible]
def booleanAlgebraOfLocallyIndiscrete [IsLocallyIndiscrete X] :
    BooleanAlgebra (Opens X) where
  __ := (inferInstance : DistribLattice (Opens X))
  __ := (inferInstance : BoundedOrder (Opens X))
  __ := (inferInstance : Compl (Opens X))
  __ := (inferInstance : HImp (Opens X))
  inf_compl_le_bot U := by rw [← SetLike.coe_subset_coe]; simp
  top_le_sup_compl U := by rw [← SetLike.coe_subset_coe]; simp
  himp_eq U V := by
    ext x
    rw [Opens.coe_himp, Opens.coe_sup, coe_compl_of_isLocallyIndiscrete, BooleanAlgebra.himp_eq,
      (V.isOpen.union (IsLocallyIndiscrete.isOpen_of_isClosed U.isOpen.isClosed_compl)).interior_eq]

/-- Preimage of open sets along a continuous map into a locally indiscrete space preserves
complements in `TopologicalSpace.Opens`. -/
@[scoped simp]
theorem comap_compl_of_isLocallyIndiscrete [IsLocallyIndiscrete Y] (f : C(X, Y)) (U : Opens Y) :
    Opens.comap f Uᶜ = (Opens.comap f U)ᶜ := by
  ext x
  have hOpen : IsOpen (f ⁻¹' (U : Set Y)ᶜ) :=
    (IsLocallyIndiscrete.isOpen_of_isClosed U.isOpen.isClosed_compl).preimage f.continuous
  rw [Opens.coe_comap, coe_compl_of_isLocallyIndiscrete, Opens.coe_compl_eq_interior_compl,
    Opens.coe_comap, ← preimage_compl, hOpen.interior_eq]

/-- Preimage of open sets along a continuous map into a locally indiscrete space preserves Heyting
implication in `TopologicalSpace.Opens`. -/
@[scoped simp]
theorem comap_himp_of_isLocallyIndiscrete [IsLocallyIndiscrete Y] (f : C(X, Y))
    (U V : Opens Y) : Opens.comap f (U ⇨ V) = Opens.comap f U ⇨ Opens.comap f V := by
  let _ : BooleanAlgebra (Opens Y) := booleanAlgebraOfLocallyIndiscrete Y
  have hOpen : IsOpen ((Opens.comap f U : Set X) ⇨ (Opens.comap f V : Set X)) := by
    rw [BooleanAlgebra.himp_eq]
    exact (Opens.comap f V).isOpen.union
      ((IsLocallyIndiscrete.isOpen_of_isClosed U.isOpen.isClosed_compl).preimage f.continuous)
  ext x
  rw [BooleanAlgebra.himp_eq U V, map_sup, comap_compl_of_isLocallyIndiscrete, Opens.coe_himp,
    hOpen.interior_eq, Opens.coe_sup, Opens.coe_compl_eq_interior_compl, BooleanAlgebra.himp_eq]
  have hOpenC : IsOpen (Opens.comap f U : Set X)ᶜ :=
    (IsLocallyIndiscrete.isOpen_of_isClosed U.isOpen.isClosed_compl).preimage f.continuous
  rw [hOpenC.interior_eq]

end LocallyIndiscrete

end Opens

/-! ### Open-irreducible and closed-irreducible spaces -/

/-- A topological space `X` is open-irreducible if any two disjoint open subsets of `X` have at
least one empty member. -/
def IsOpenIrreducibleSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsOpen A → IsOpen B → A ∩ B = ∅ → A = ∅ ∨ B = ∅

/-- A topological space `X` is closed-irreducible if any two disjoint closed subsets of `X` have at
least one empty member. -/
def IsClosedIrreducibleSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → A ∩ B = ∅ → A = ∅ ∨ B = ∅

section IrreducibleSpaces

variable {X : Type*} [TopologicalSpace X]

/-- Unfolding characterization of `TopologicalSpace.IsOpenIrreducibleSpace`. -/
theorem isOpenIrreducibleSpace_def :
    IsOpenIrreducibleSpace X ↔ ∀ A B : Set X, IsOpen A → IsOpen B → A ∩ B = ∅ → A = ∅ ∨ B = ∅ :=
  Iff.rfl

/-- Open-irreducibility of a topological space is equivalent to `PreirreducibleSpace`. -/
@[simp, grind =]
theorem isOpenIrreducibleSpace_iff_preirreducibleSpace :
    IsOpenIrreducibleSpace X ↔ PreirreducibleSpace X := by
  refine ⟨fun h ↦ .of_forall_nonempty_inter fun U V hU hV hUne hVne ↦ ?_, fun h A B hA hB hAB ↦ ?_⟩
  · by_contra hUV
    rcases h U V hU hV (not_nonempty_iff_eq_empty.mp hUV) with rfl | rfl
    · exact hUne.ne_empty rfl
    · exact hVne.ne_empty rfl
  · rcases eq_empty_or_nonempty A with rfl | hAne
    · exact Or.inl rfl
    · exact (eq_empty_or_nonempty B).elim Or.inr fun hBne ↦
        False.elim ((nonempty_preirreducible_inter hA hB hAne hBne).ne_empty hAB)

/-- Unfolding characterization of `TopologicalSpace.IsClosedIrreducibleSpace`. -/
theorem isClosedIrreducibleSpace_def :
    IsClosedIrreducibleSpace X ↔
      ∀ A B : Set X, IsClosed A → IsClosed B → A ∩ B = ∅ → A = ∅ ∨ B = ∅ := Iff.rfl

/-- A topological space is closed-irreducible if and only if every pair of nonempty closed subsets
has nonempty intersection. -/
@[grind =]
theorem isClosedIrreducibleSpace_iff :
    IsClosedIrreducibleSpace X ↔
      ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty → (A ∩ B).Nonempty := by
  rw [isClosedIrreducibleSpace_def]
  refine ⟨fun h A B hA hB hAne hBne ↦ ?_, fun h A B hA hB hAB ↦ ?_⟩
  · by_contra hAB
    rcases h A B hA hB (not_nonempty_iff_eq_empty.mp hAB) with rfl | rfl
    · exact hAne.ne_empty rfl
    · exact hBne.ne_empty rfl
  · rcases eq_empty_or_nonempty A with rfl | hAne
    · exact Or.inl rfl
    · exact (eq_empty_or_nonempty B).elim Or.inr fun hBne ↦
        False.elim ((h A B hA hB hAne hBne).ne_empty hAB)

variable (X) in
/-- Every subsingleton topological space is open-irreducible. -/
theorem isOpenIrreducibleSpace_of_subsingleton [Subsingleton X] : IsOpenIrreducibleSpace X :=
  isOpenIrreducibleSpace_iff_preirreducibleSpace.mpr inferInstance

/-- If `X` is the closure of a single point `x`, then `X` is open-irreducible. -/
theorem isOpenIrreducibleSpace_of_closure_singleton_eq_univ {x : X}
    (hx : closure ({x} : Set X) = Set.univ) : IsOpenIrreducibleSpace X :=
  isOpenIrreducibleSpace_iff_preirreducibleSpace.mpr ⟨hx ▸ isPreirreducible_singleton.closure⟩

/-- A topological space `X` is closed-irreducible if and only if the closures of every pair of
singletons intersect. -/
theorem isClosedIrreducibleSpace_iff_closure_singleton_inter_nonempty :
    IsClosedIrreducibleSpace X ↔ ∀ x y : X, (closure ({x} : Set X) ∩ closure {y}).Nonempty := by
  rw [isClosedIrreducibleSpace_iff]
  refine ⟨fun h x y ↦ h _ _ isClosed_closure isClosed_closure
    ⟨x, subset_closure (mem_singleton x)⟩ ⟨y, subset_closure (mem_singleton y)⟩,
    fun h A B hA hB ⟨x, hxA⟩ ⟨y, hyB⟩ ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := h x y
  exact ⟨z, closure_minimal (singleton_subset_iff.mpr hxA) hA hzx,
    closure_minimal (singleton_subset_iff.mpr hyB) hB hzy⟩

variable (X) in
/-- Every subsingleton topological space is closed-irreducible. -/
theorem isClosedIrreducibleSpace_of_subsingleton [Subsingleton X] : IsClosedIrreducibleSpace X :=
  isClosedIrreducibleSpace_iff_closure_singleton_inter_nonempty.mpr fun x y ↦
    ⟨x, subset_closure (mem_singleton x),
      subset_closure (mem_singleton_of_eq (Subsingleton.elim x y))⟩

end IrreducibleSpaces

/-! ### Upper-closed topology on a preorder -/

/-- The topology on a preorder `P` whose open sets are the lower sets, equivalently whose closed
sets are the upper sets. -/
@[instance_reducible]
def upperClosedTopology (P : Type*) [Preorder P] : TopologicalSpace P where
  IsOpen := IsLowerSet
  isOpen_univ := isLowerSet_univ
  isOpen_inter _ _ := IsLowerSet.inter
  isOpen_sUnion _ := isLowerSet_sUnion

section UpperClosedTopology

variable {P : Type*} [Preorder P]

/-- A subset of `P` is open in `upperClosedTopology P` if and only if it is a lower set. -/
@[simp, grind =]
theorem isOpen_upperClosedTopology_iff {U : Set P} :
    @IsOpen P (upperClosedTopology P) U ↔ IsLowerSet U := Iff.rfl

/-- A subset of `P` is closed in `upperClosedTopology P` if and only if it is an upper set. -/
@[simp, grind =]
theorem isClosed_upperClosedTopology_iff {K : Set P} :
    @IsClosed P (upperClosedTopology P) K ↔ IsUpperSet K := by
  let _ : TopologicalSpace P := upperClosedTopology P
  rw [← isOpen_compl_iff, isOpen_upperClosedTopology_iff, isLowerSet_compl]

/-- In `upperClosedTopology P`, the closure of a singleton `{x}` is the principal upset
`Set.Ici x`. -/
@[simp]
theorem closure_singleton_upperClosedTopology (x : P) :
    @closure P (upperClosedTopology P) {x} = Set.Ici x := by
  let _ : TopologicalSpace P := upperClosedTopology P
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (singleton_subset_iff.mpr le_rfl)
      (isClosed_upperClosedTopology_iff.mpr (IsUpperSet.Ici x))
  · intro z hxz
    have hUpper : IsUpperSet (@closure P (upperClosedTopology P) {x}) :=
      isClosed_upperClosedTopology_iff.mp isClosed_closure
    exact hUpper hxz (subset_closure (mem_singleton x))

variable (P) in
/-- Every directed preorder equipped with `upperClosedTopology` is closed-irreducible. -/
theorem isClosedIrreducibleSpace_upperClosedTopology [IsDirected P (· ≤ ·)] :
    @IsClosedIrreducibleSpace P (upperClosedTopology P) := by
  let _ : TopologicalSpace P := upperClosedTopology P
  rw [isClosedIrreducibleSpace_iff_closure_singleton_inter_nonempty]
  intro x y
  obtain ⟨w, hxw, hyw⟩ := directed_of (· ≤ ·) x y
  rw [closure_singleton_upperClosedTopology, closure_singleton_upperClosedTopology]
  exact ⟨w, hxw, hyw⟩

end UpperClosedTopology

end TopologicalSpace

/-! ### Open-irreducible and closed-irreducible maps -/

namespace Topology

/-- A map `f : X → Y` between topological spaces is open-irreducible if it is continuous, open,
and commutes with binary intersections of open sets under direct image. -/
def IsOpenIrreducibleMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ IsOpenMap f ∧ ∀ A B : Set X, IsOpen A → IsOpen B → f '' A ∩ f '' B = f '' (A ∩ B)

/-- A map `f : X → Y` between topological spaces is closed-irreducible if it is continuous, closed,
and commutes with binary intersections of closed sets under direct image. -/
def IsClosedIrreducibleMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧
    ∀ A B : Set X, IsClosed A → IsClosed B → f '' A ∩ f '' B = f '' (A ∩ B)

section IrreducibleMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Unfolding characterization of `Topology.IsOpenIrreducibleMap`. -/
theorem isOpenIrreducibleMap_def {f : X → Y} :
    IsOpenIrreducibleMap f ↔ Continuous f ∧ IsOpenMap f ∧
      ∀ A B : Set X, IsOpen A → IsOpen B → f '' A ∩ f '' B = f '' (A ∩ B) := Iff.rfl

/-- Unfolding characterization of `Topology.IsClosedIrreducibleMap`. -/
theorem isClosedIrreducibleMap_def {f : X → Y} :
    IsClosedIrreducibleMap f ↔ Continuous f ∧ IsClosedMap f ∧
      ∀ A B : Set X, IsClosed A → IsClosed B → f '' A ∩ f '' B = f '' (A ∩ B) := Iff.rfl

namespace IsOpenIrreducibleMap

/-- An open-irreducible map is continuous. -/
protected theorem continuous {f : X → Y} (hf : IsOpenIrreducibleMap f) : Continuous f := hf.1

/-- An open-irreducible map is an open map. -/
protected theorem isOpenMap {f : X → Y} (hf : IsOpenIrreducibleMap f) : IsOpenMap f := hf.2.1

/-- Direct image under an open-irreducible map commutes with binary open intersections. -/
theorem image_inter {f : X → Y} (hf : IsOpenIrreducibleMap f) {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) : f '' A ∩ f '' B = f '' (A ∩ B) := hf.2.2 A B hA hB

/-- The identity map on any topological space is open-irreducible. -/
protected theorem id : IsOpenIrreducibleMap (@id X) := ⟨continuous_id, IsOpenMap.id, by simp⟩

/-- The composition of two open-irreducible maps is open-irreducible. -/
protected theorem comp {g : Y → Z} {f : X → Y} (hg : IsOpenIrreducibleMap g)
    (hf : IsOpenIrreducibleMap f) : IsOpenIrreducibleMap (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, hg.isOpenMap.comp hf.isOpenMap, fun A B hA hB ↦ ?_⟩
  calc
    (g ∘ f) '' A ∩ (g ∘ f) '' B = g '' (f '' A) ∩ g '' (f '' B) := by rw [image_comp, image_comp]
    _ = g '' (f '' A ∩ f '' B) := hg.image_inter (hf.isOpenMap A hA) (hf.isOpenMap B hB)
    _ = g '' (f '' (A ∩ B)) := by rw [hf.image_inter hA hB]
    _ = (g ∘ f) '' (A ∩ B) := by rw [image_comp]

end IsOpenIrreducibleMap

namespace IsClosedIrreducibleMap

/-- A closed-irreducible map is continuous. -/
protected theorem continuous {f : X → Y} (hf : IsClosedIrreducibleMap f) : Continuous f := hf.1

/-- A closed-irreducible map is a closed map. -/
protected theorem isClosedMap {f : X → Y} (hf : IsClosedIrreducibleMap f) : IsClosedMap f := hf.2.1

/-- Direct image under a closed-irreducible map commutes with binary closed intersections. -/
theorem image_inter {f : X → Y} (hf : IsClosedIrreducibleMap f) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) : f '' A ∩ f '' B = f '' (A ∩ B) := hf.2.2 A B hA hB

/-- The identity map on any topological space is closed-irreducible. -/
protected theorem id : IsClosedIrreducibleMap (@id X) := ⟨continuous_id, IsClosedMap.id, by simp⟩

/-- The composition of two closed-irreducible maps is closed-irreducible. -/
protected theorem comp {g : Y → Z} {f : X → Y} (hg : IsClosedIrreducibleMap g)
    (hf : IsClosedIrreducibleMap f) : IsClosedIrreducibleMap (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, hg.isClosedMap.comp hf.isClosedMap, fun A B hA hB ↦ ?_⟩
  calc
    (g ∘ f) '' A ∩ (g ∘ f) '' B = g '' (f '' A) ∩ g '' (f '' B) := by rw [image_comp, image_comp]
    _ = g '' (f '' A ∩ f '' B) := hg.image_inter (hf.isClosedMap A hA) (hf.isClosedMap B hB)
    _ = g '' (f '' (A ∩ B)) := by rw [hf.image_inter hA hB]
    _ = (g ∘ f) '' (A ∩ B) := by rw [image_comp]

end IsClosedIrreducibleMap

private lemma forall_image_inter_eq_iff_forall_fiber {α β : Type*} {f : α → β}
    (P : Set α → Prop) (Psub : ∀ y : β, Set ↥(f ⁻¹' {y}) → Prop)
    (hPsub : ∀ (y : β) (W : Set ↥(f ⁻¹' {y})),
      Psub y W ↔ ∃ A : Set α, P A ∧ ((↑) : ↥(f ⁻¹' {y}) → α) ⁻¹' A = W) :
    (∀ A B : Set α, P A → P B → f '' A ∩ f '' B = f '' (A ∩ B)) ↔
      ∀ y : β, ∀ U V : Set ↥(f ⁻¹' {y}), Psub y U → Psub y V → U ∩ V = ∅ → U = ∅ ∨ V = ∅ := by
  refine ⟨fun hf y U V hU hV hUV ↦ ?_, fun hfib A B hA hB ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := (hPsub y U).mp hU
    obtain ⟨B, hB, rfl⟩ := (hPsub y V).mp hV
    have hy : y ∉ f '' (A ∩ B) := by
      rintro ⟨x, hxAB, rfl⟩
      have hx : (⟨x, rfl⟩ : ↥(f ⁻¹' {f x})) ∈
          ((↑) ⁻¹' A : Set ↥(f ⁻¹' {f x})) ∩ ((↑) ⁻¹' B) := hxAB
      rw [hUV] at hx
      exact hx
    rw [← hf A B hA hB, mem_inter_iff, not_and_or] at hy
    rcases hy with hyA | hyB
    · exact Or.inl (eq_empty_of_forall_notMem fun x hxA ↦ hyA ⟨x.1, hxA, x.2⟩)
    · exact Or.inr (eq_empty_of_forall_notMem fun x hxB ↦ hyB ⟨x.1, hxB, x.2⟩)
  · refine Subset.antisymm ?_ (image_inter_subset f A B)
    rintro y ⟨⟨a, haA, rfl⟩, ⟨b, hbB, hfb⟩⟩
    have hpreA : Psub (f a) (((↑) : ↥(f ⁻¹' {f a}) → α) ⁻¹' A) :=
      (hPsub (f a) _).mpr ⟨A, hA, rfl⟩
    have hpreB : Psub (f a) (((↑) : ↥(f ⁻¹' {f a}) → α) ⁻¹' B) :=
      (hPsub (f a) _).mpr ⟨B, hB, rfl⟩
    by_contra hy
    have hdisj : (((↑) : ↥(f ⁻¹' {f a}) → α) ⁻¹' A) ∩ (((↑) : ↥(f ⁻¹' {f a}) → α) ⁻¹' B) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x.1, hx, x.2⟩
    rcases hfib (f a) _ _ hpreA hpreB hdisj with hA_emp | hB_emp
    · have ha' : (⟨a, rfl⟩ : ↥(f ⁻¹' {f a})) ∈ ((↑) : ↥(f ⁻¹' {f a}) → α) ⁻¹' A := haA
      rw [hA_emp] at ha'
      exact ha'
    · have hb' : (⟨b, hfb⟩ : ↥(f ⁻¹' {f a})) ∈ ((↑) : ↥(f ⁻¹' {f a}) → α) ⁻¹' B := hbB
      rw [hB_emp] at hb'
      exact hb'

/-- A continuous open map `f : X → Y` is open-irreducible if and only if every fiber `f ⁻¹' {y}`
is an open-irreducible subspace of `X`. -/
theorem isOpenIrreducibleMap_iff_forall_fiber {f : X → Y} (hcont : Continuous f)
    (hopen : IsOpenMap f) :
    IsOpenIrreducibleMap f ↔ ∀ y : Y, TopologicalSpace.IsOpenIrreducibleSpace ↥(f ⁻¹' {y}) :=
  ⟨fun hf ↦ (forall_image_inter_eq_iff_forall_fiber IsOpen (fun _ ↦ IsOpen)
    (fun _ _ ↦ isOpen_induced_iff)).mp hf.2.2,
   fun hfib ↦ ⟨hcont, hopen, (forall_image_inter_eq_iff_forall_fiber IsOpen (fun _ ↦ IsOpen)
    (fun _ _ ↦ isOpen_induced_iff)).mpr hfib⟩⟩

/-- A continuous closed map `f : X → Y` is closed-irreducible if and only if every fiber
`f ⁻¹' {y}` is a closed-irreducible subspace of `X`. -/
theorem isClosedIrreducibleMap_iff_forall_fiber {f : X → Y} (hcont : Continuous f)
    (hclosed : IsClosedMap f) :
    IsClosedIrreducibleMap f ↔
      ∀ y : Y, TopologicalSpace.IsClosedIrreducibleSpace ↥(f ⁻¹' {y}) :=
  ⟨fun hf ↦ (forall_image_inter_eq_iff_forall_fiber IsClosed (fun _ ↦ IsClosed)
    (fun _ _ ↦ isClosed_induced_iff)).mp hf.2.2,
   fun hfib ↦ ⟨hcont, hclosed, (forall_image_inter_eq_iff_forall_fiber IsClosed (fun _ ↦ IsClosed)
    (fun _ _ ↦ isClosed_induced_iff)).mpr hfib⟩⟩

/-- Every injective continuous open map is open-irreducible. -/
theorem isOpenIrreducibleMap_of_injective {f : X → Y} (hcont : Continuous f)
    (hopen : IsOpenMap f) (hinj : Injective f) : IsOpenIrreducibleMap f := by
  rw [isOpenIrreducibleMap_iff_forall_fiber hcont hopen]
  intro y
  have hSub : Subsingleton ↥(f ⁻¹' {y}) :=
    ⟨fun a b ↦ Subtype.ext (hinj (a.2.trans b.2.symm))⟩
  exact TopologicalSpace.isOpenIrreducibleSpace_of_subsingleton _

/-- Every open embedding is an open-irreducible map. -/
theorem IsOpenEmbedding.isOpenIrreducibleMap {f : X → Y} (hf : IsOpenEmbedding f) :
    IsOpenIrreducibleMap f :=
  isOpenIrreducibleMap_of_injective hf.continuous hf.isOpenMap hf.injective

/-- Every injective continuous closed map is closed-irreducible. -/
theorem isClosedIrreducibleMap_of_injective {f : X → Y} (hcont : Continuous f)
    (hclosed : IsClosedMap f) (hinj : Injective f) : IsClosedIrreducibleMap f := by
  rw [isClosedIrreducibleMap_iff_forall_fiber hcont hclosed]
  intro y
  have hSub : Subsingleton ↥(f ⁻¹' {y}) :=
    ⟨fun a b ↦ Subtype.ext (hinj (a.2.trans b.2.symm))⟩
  exact TopologicalSpace.isClosedIrreducibleSpace_of_subsingleton _

/-- Every closed embedding is a closed-irreducible map. -/
theorem IsClosedEmbedding.isClosedIrreducibleMap {f : X → Y} (hf : IsClosedEmbedding f) :
    IsClosedIrreducibleMap f :=
  isClosedIrreducibleMap_of_injective hf.continuous hf.isClosedMap hf.injective

private lemma forall_image_inter_eq_iff_to_unique {α β : Type*} [Unique β] (f : α → β)
    (P : Set α → Prop) :
    (∀ A B : Set α, P A → P B → f '' A ∩ f '' B = f '' (A ∩ B)) ↔
      ∀ A B : Set α, P A → P B → A ∩ B = ∅ → A = ∅ ∨ B = ∅ := by
  refine ⟨fun h A B hA hB hAB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · rcases eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
    · exact Or.inl rfl
    · rcases eq_empty_or_nonempty B with rfl | ⟨b, hb⟩
      · exact Or.inr rfl
      · exfalso
        have hmem : (default : β) ∈ f '' A ∩ f '' B :=
          ⟨⟨a, ha, Unique.eq_default _⟩, ⟨b, hb, Unique.eq_default _⟩⟩
        rw [h A B hA hB, hAB, image_empty] at hmem
        exact hmem
  · refine Subset.antisymm ?_ (image_inter_subset f A B)
    rintro y ⟨⟨a, ha, -⟩, ⟨b, hb, -⟩⟩
    rcases eq_empty_or_nonempty (A ∩ B) with hAB | ⟨x, hx⟩
    · rcases h A B hA hB hAB with rfl | rfl
      · exact False.elim ha
      · exact False.elim hb
    · exact ⟨x, hx, Subsingleton.elim (f x) y⟩

/-- A map from `X` into a singleton space `Y` is open-irreducible if and only if `X` is
open-irreducible. -/
theorem isOpenIrreducibleMap_to_unique_iff [Unique Y] (f : X → Y) :
    IsOpenIrreducibleMap f ↔ TopologicalSpace.IsOpenIrreducibleSpace X := by
  have hDisc : DiscreteTopology Y := (subsingleton_iff_discrete_and_indiscrete.mp inferInstance).1
  have hInd : IndiscreteTopology Y := (subsingleton_iff_discrete_and_indiscrete.mp inferInstance).2
  exact ⟨fun hf ↦ (forall_image_inter_eq_iff_to_unique f IsOpen).mp hf.2.2,
    fun hX ↦ ⟨continuous_of_indiscreteTopology, fun s _ ↦ isOpen_discrete (f '' s),
      (forall_image_inter_eq_iff_to_unique f IsOpen).mpr hX⟩⟩

/-- A map from `X` into a singleton space `Y` is closed-irreducible if and only if `X` is
closed-irreducible. -/
theorem isClosedIrreducibleMap_to_unique_iff [Unique Y] (f : X → Y) :
    IsClosedIrreducibleMap f ↔ TopologicalSpace.IsClosedIrreducibleSpace X := by
  have hDisc : DiscreteTopology Y := (subsingleton_iff_discrete_and_indiscrete.mp inferInstance).1
  have hInd : IndiscreteTopology Y := (subsingleton_iff_discrete_and_indiscrete.mp inferInstance).2
  exact ⟨fun hf ↦ (forall_image_inter_eq_iff_to_unique f IsClosed).mp hf.2.2,
    fun hX ↦ ⟨continuous_of_indiscreteTopology, fun s _ ↦ isClosed_discrete (f '' s),
      (forall_image_inter_eq_iff_to_unique f IsClosed).mpr hX⟩⟩

end IrreducibleMaps

end Topology

/-! ### Left and right adjoints on `TopologicalSpace.Opens` -/

namespace IsOpenMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Direct-image order homomorphism $f_! : \mathcal{O}(X) \to \mathcal{O}(Y)$ sending an open set
`U` to `f '' U` along an open map `f`. -/
def opensShriek {f : X → Y} (hf : _root_.IsOpenMap f) :
    TopologicalSpace.Opens X →o TopologicalSpace.Opens Y where
  toFun U := ⟨f '' U, hf U U.isOpen⟩
  monotone' _ _ hUV := image_mono hUV

/-- Unfolding characterization of `IsOpenMap.opensShriek`. -/
theorem opensShriek_def {f : X → Y} (hf : _root_.IsOpenMap f) (U : TopologicalSpace.Opens X) :
    opensShriek hf U = ⟨f '' U, hf U U.isOpen⟩ := rfl

/-- Underlying set of `opensShriek hf U`. -/
@[simp, grind =]
theorem coe_opensShriek {f : X → Y} (hf : _root_.IsOpenMap f) (U : TopologicalSpace.Opens X) :
    (opensShriek hf U : Set Y) = f '' U := rfl

/-- For a continuous open map `f : X → Y`, `opensShriek hf` is left adjoint to
`TopologicalSpace.Opens.comap ⟨f, hcont⟩`. -/
theorem galoisConnection_opensShriek_comap {f : X → Y} (hcont : Continuous f)
    (hf : _root_.IsOpenMap f) :
    GaloisConnection (opensShriek hf) (TopologicalSpace.Opens.comap ⟨f, hcont⟩) :=
  fun _ _ ↦ image_subset_iff

/-- The adjunction identity $f^{-1} f_! f^{-1}(U) = f^{-1}(U)$ for a continuous open map `f`. -/
@[simp]
theorem comap_opensShriek_comap {f : X → Y} (hcont : Continuous f) (hf : _root_.IsOpenMap f)
    (U : TopologicalSpace.Opens Y) :
    TopologicalSpace.Opens.comap ⟨f, hcont⟩
        (opensShriek hf (TopologicalSpace.Opens.comap ⟨f, hcont⟩ U)) =
      TopologicalSpace.Opens.comap ⟨f, hcont⟩ U :=
  (galoisConnection_opensShriek_comap hcont hf).u_l_u_eq_u U

/-- A continuous open map `f` is open-irreducible if and only if its left adjoint `opensShriek hf`
preserves binary meets. -/
theorem isOpenIrreducibleMap_iff_opensShriek_map_inf {f : X → Y} (hcont : Continuous f)
    (hf : _root_.IsOpenMap f) :
    Topology.IsOpenIrreducibleMap f ↔
      ∀ U V : TopologicalSpace.Opens X,
        opensShriek hf (U ⊓ V) = opensShriek hf U ⊓ opensShriek hf V := by
  refine ⟨fun h U V ↦ TopologicalSpace.Opens.ext (h.image_inter U.isOpen V.isOpen).symm,
    fun h ↦ ⟨hcont, hf, fun A B hA hB ↦ ?_⟩⟩
  exact congrArg SetLike.coe (h ⟨A, hA⟩ ⟨B, hB⟩).symm

end IsOpenMap

namespace IsClosedMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Dual-image order homomorphism $f_* : \mathcal{O}(X) \to \mathcal{O}(Y)$ sending an open set
`U` to `(f '' Uᶜ)ᶜ` along a closed map `f`. -/
def opensStar {f : X → Y} (hf : _root_.IsClosedMap f) :
    TopologicalSpace.Opens X →o TopologicalSpace.Opens Y where
  toFun U := ⟨(f '' (U : Set X)ᶜ)ᶜ, (hf _ U.isOpen.isClosed_compl).isOpen_compl⟩
  monotone' _ _ hUV := compl_subset_compl.mpr (image_mono (compl_subset_compl.mpr hUV))

/-- Unfolding characterization of `IsClosedMap.opensStar`. -/
theorem opensStar_def {f : X → Y} (hf : _root_.IsClosedMap f) (U : TopologicalSpace.Opens X) :
    opensStar hf U = ⟨(f '' (U : Set X)ᶜ)ᶜ, (hf _ U.isOpen.isClosed_compl).isOpen_compl⟩ := rfl

/-- Underlying set of `opensStar hf U`. -/
@[simp, grind =]
theorem coe_opensStar {f : X → Y} (hf : _root_.IsClosedMap f) (U : TopologicalSpace.Opens X) :
    (opensStar hf U : Set Y) = (f '' (U : Set X)ᶜ)ᶜ := rfl

/-- For a continuous closed map `f : X → Y`, `opensStar hf` is right adjoint to
`TopologicalSpace.Opens.comap ⟨f, hcont⟩`. -/
theorem galoisConnection_comap_opensStar {f : X → Y} (hcont : Continuous f)
    (hf : _root_.IsClosedMap f) :
    GaloisConnection (TopologicalSpace.Opens.comap ⟨f, hcont⟩) (opensStar hf) := by
  intro V U
  change f ⁻¹' (V : Set Y) ⊆ (U : Set X) ↔ (V : Set Y) ⊆ (f '' (U : Set X)ᶜ)ᶜ
  rw [subset_compl_comm, image_subset_iff, preimage_compl, compl_subset_compl]

/-- The adjunction identity $f^{-1} f_* f^{-1}(U) = f^{-1}(U)$ for a continuous closed map `f`. -/
@[simp]
theorem comap_opensStar_comap {f : X → Y} (hcont : Continuous f) (hf : _root_.IsClosedMap f)
    (U : TopologicalSpace.Opens Y) :
    TopologicalSpace.Opens.comap ⟨f, hcont⟩
        (opensStar hf (TopologicalSpace.Opens.comap ⟨f, hcont⟩ U)) =
      TopologicalSpace.Opens.comap ⟨f, hcont⟩ U :=
  (galoisConnection_comap_opensStar hcont hf).l_u_l_eq_l U

/-- A continuous closed map `f` is closed-irreducible if and only if its right adjoint
`opensStar hf` preserves binary joins. -/
theorem isClosedIrreducibleMap_iff_opensStar_map_sup {f : X → Y} (hcont : Continuous f)
    (hf : _root_.IsClosedMap f) :
    Topology.IsClosedIrreducibleMap f ↔
      ∀ U V : TopologicalSpace.Opens X,
        opensStar hf (U ⊔ V) = opensStar hf U ⊔ opensStar hf V := by
  refine ⟨fun h U V ↦ TopologicalSpace.Opens.ext ?_, fun h ↦ ⟨hcont, hf, fun A B hA hB ↦ ?_⟩⟩
  · rw [coe_opensStar, TopologicalSpace.Opens.coe_sup, compl_union,
      ← h.image_inter U.isOpen.isClosed_compl V.isOpen.isClosed_compl, compl_inter,
      TopologicalSpace.Opens.coe_sup, coe_opensStar, coe_opensStar]
  · have hEq := congrArg SetLike.coe (h ⟨Aᶜ, hA.isOpen_compl⟩ ⟨Bᶜ, hB.isOpen_compl⟩)
    simp only [coe_opensStar, TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_mk,
      compl_compl, ← compl_inter, compl_inj_iff] at hEq
    exact hEq.symm

end IsClosedMap

end Papers.arxiv_2405_04625
