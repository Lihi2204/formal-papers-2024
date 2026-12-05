module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Harding, Joseph McDonald, Miguel
   Peinado, "Monadic ortholattices: completions and duality", arXiv:2406.06917,
   https://arxiv.org/abs/2406.06917v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06917.Preliminaries
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Orthospaces, Dual Adjunction, and Ortho-Sober Duality

This module formalizes Section 4 ("Orthospaces", together with the ortho-sober dual equivalence
recalled at the end of Section 5) of John Harding, Joseph McDonald, and Miguel Peinado,
*Monadic ortholattices: completions and duality* (`arXiv:2406.06917v1`), in Lean with standard
axioms: Bimbó's orthospaces (`Orthospace`), Stone-space properties (`T2Space`,
`TotallySeparatedSpace`, `TotallyDisconnectedSpace`), $\mathcal{C}(X)$ (`ClopenBiorthClosed`),
order recovery (`Orthospace.le_iff_mem_biorthSet_singleton`), the order-free formulation
$\mathrm{OS}'$ (`OrthospacePrime`, `orthospaceEquivOrthospacePrime`), orthospace morphisms and
isomorphisms (`IsOSMap`, `OSMap`, `OSIso`), Goldblatt's Stone space $\mathcal{F}(L)$
(`ProperFilter.instTopologicalSpace`, `ProperFilter.instOrthospace`, `GoldblattSpace`,
`goldblattClopenIso`), contravariant functors $\mathcal{F}$ and $\mathcal{C}$ between `OLCat` and
`OSCat`, the evaluation embedding $g_X$ (`osEvalMap`), the two-point counterexample
(`TwoPointDiscreteOS`), ortho-sobriety (`IsOrthoSober`), the dual adjunction
$\mathcal{F} \dashv \mathcal{C}$ (`olOSHomEquiv`, `olOSAdjunction`), and the dual equivalence with
ortho-sober orthospaces (`OSOSCat`, `olEquivOSOSOp`, `olOpEquivOSOS`).

## Main declarations

- `IsClopenBiorthClosed`, `Orthospace`, `ClopenBiorthClosed`, `OrthospacePrime`,
  `orthospaceEquivOrthospacePrime`, `IsOSMap`, `OSMap`, `OSIso`, `ClopenBiorthClosed.comap`.
- `ProperFilter.instTopologicalSpace`, `ProperFilter.instCompactSpace`,
  `ProperFilter.instOrthospace`, `GoldblattSpace`, `goldblattClopenIso`, `ProperFilter.comapOSMap`.
- `OLCat`, `OSCat`, `olToOSOp`, `osOpToOL`, `osEvalMap`, `olUnitIso`, `osCounitNatTrans`,
  `TwoPointDiscreteOS`, `IsOrthoSober`, `olOSHomMinus`, `olOSHomPlus`, `olOSHomEquiv`,
  `olOSAdjunction`, `OSOSCat`, `olEquivOSOSOp`, `olOpEquivOSOS`.

## Source correspondence

Section 4 ("Orthospaces", lines 297–420 and line 527 of `AUsample.tex` in `arXiv:2406.06917v1`):
- Def. 4.1 & Stone properties: `IsClopenBiorthClosed`, `Orthospace`, `ClopenBiorthClosed`.
- Lemma 4.2: `Orthospace.le_iff_mem_biorthSet_singleton`.
- $\mathrm{OS}'$ & Prop. 4.3: `OrthospacePrime`, `orthospaceEquivOrthospacePrime`.
- Def. 4.4 & Prop. 4.5: `IsOSMap`, `OSMap`, `OSIso`,
  `ProperFilter.instOrthospace`, `goldblattClopenIso`, `ProperFilter.comapOSMap`,
  `ClopenBiorthClosed.comap`, `OLCat`, `OSCat`, `olToOSOp`, `osOpToOL`, `osEvalMap`, `olUnitIso`,
  `osCounitNatTrans`.
- Example 4.6, Def. 4.7, Thm. 4.8 & $\mathsf{OSOS}$: `TwoPointDiscreteOS`,
  `not_surjective_osEvalMap_twoPointDiscreteOS`, `IsOrthoSober`, `osEvalIsoOfOrthoSober`,
  `ProperFilter.isOrthoSober`, `olOSHomEquiv`, `olOSAdjunction`, `OSOSCat`, `olEquivOSOSOp`,
  `olOpEquivOSOS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06917

open CategoryTheory Opposite

universe u

/-! ### Clopen bi-orthogonally closed sets, orthospaces, Stone topology, and $\mathcal{C}(X)$ -/

section ClopenBiorthClosedPred

variable {X : Type*} [Orthoframe X] [TopologicalSpace X]

/-- A subset `U : Set X` belongs to $\mathcal{C}(X)$ if it is clopen and bi-orthogonally closed. -/
def IsClopenBiorthClosed (U : Set X) : Prop := IsClopen U ∧ IsBiorthClosed U
/-- Definitional formula for `IsClopenBiorthClosed`. -/
theorem isClopenBiorthClosed_def (U : Set X) :
    IsClopenBiorthClosed U = (IsClopen U ∧ IsBiorthClosed U) := rfl
/-- Characterization of `IsClopenBiorthClosed U` as `IsClopen U ∧ IsBiorthClosed U`. -/
@[simp, grind =] theorem isClopenBiorthClosed_iff {U : Set X} :
    IsClopenBiorthClosed U ↔ IsClopen U ∧ IsBiorthClosed U := Iff.rfl
/-- Clopenness projection from `IsClopenBiorthClosed`. -/
theorem IsClopenBiorthClosed.isClopen {U : Set X} (h : IsClopenBiorthClosed U) : IsClopen U := h.1
/-- Closedness projection from `IsClopenBiorthClosed`. -/
theorem IsClopenBiorthClosed.isClosed {U : Set X} (h : IsClopenBiorthClosed U) : IsClosed U :=
  h.1.isClosed
/-- Openness projection from `IsClopenBiorthClosed`. -/
theorem IsClopenBiorthClosed.isOpen {U : Set X} (h : IsClopenBiorthClosed U) : IsOpen U :=
  h.1.isOpen
/-- Bi-orthogonal closedness projection from `IsClopenBiorthClosed`. -/
theorem IsClopenBiorthClosed.isBiorthClosed {U : Set X} (h : IsClopenBiorthClosed U) :
    IsBiorthClosed U := h.2
/-- The empty subset is clopen and bi-orthogonally closed. -/
theorem isClopenBiorthClosed_empty : IsClopenBiorthClosed (∅ : Set X) :=
  ⟨isClopen_empty, isBiorthClosed_empty⟩
/-- The universal subset `Set.univ` is clopen and bi-orthogonally closed. -/
theorem isClopenBiorthClosed_univ : IsClopenBiorthClosed (Set.univ : Set X) :=
  ⟨isClopen_univ, isBiorthClosed_univ⟩
/-- Binary intersections preserve `IsClopenBiorthClosed`. -/
theorem IsClopenBiorthClosed.inter {U V : Set X} (hU : IsClopenBiorthClosed U)
    (hV : IsClopenBiorthClosed V) : IsClopenBiorthClosed (U ∩ V) :=
  ⟨hU.isClopen.inter hV.isClopen, hU.isBiorthClosed.inter hV.isBiorthClosed⟩

end ClopenBiorthClosedPred

/-- An orthospace `(X, ⊥, ≤, τ)` is an orthoframe equipped with a partial order and a compact
topology satisfying order-separation by `𝒞(X)`, upward persistence of `orth`, closure of `𝒞(X)`
under `orthSet`, and separation of orthogonal pairs by `U ∈ 𝒞(X)` and `orthSet U`. -/
class Orthospace (X : Type*) extends Orthoframe X, PartialOrder X, TopologicalSpace X where
  /-- Compactness of the underlying topological space of an orthospace. -/
  [compactSpace : CompactSpace X]
  /-- Order-separation by clopen bi-orthogonally closed sets when `¬ x ≤ y`. -/
  exists_clopenBiorthClosed_of_not_le :
    ∀ {x y : X}, ¬ x ≤ y → ∃ U : Set X, IsClopenBiorthClosed U ∧ x ∈ U ∧ y ∉ U
  /-- Upward persistence of orthogonality in the first coordinate. -/
  orth_of_le : ∀ {x y z : X}, orth x z → x ≤ y → orth y z
  /-- Stability of clopen bi-orthogonally closed sets under `orthSet`. -/
  isClopenBiorthClosed_orthSet :
    ∀ {U : Set X}, IsClopenBiorthClosed U → IsClopenBiorthClosed (orthSet U)
  /-- Separation of orthogonal elements by `U ∈ 𝒞(X)` and `orthSet U`. -/
  exists_clopenBiorthClosed_of_orth :
    ∀ {x y : X}, orth x y → ∃ U : Set X, IsClopenBiorthClosed U ∧ x ∈ U ∧ y ∈ orthSet U

attribute [instance] Orthospace.compactSpace

section OrthospaceBasic

variable {X : Type*} [Orthospace X]

/-- Upward persistence of orthogonality in the second coordinate in an orthospace. -/
theorem Orthospace.orth_of_le_right {x y z : X} (hxy : orth x y) (hyz : y ≤ z) : orth x z :=
  orth_symm (Orthospace.orth_of_le (orth_symm hxy) hyz)
/-- In any orthospace, bi-orthogonal closures `biorthSet S` are upward closed. -/
theorem biorthSet_mem_of_le_orthospace {S : Set X} {x y : X} (hx : x ∈ biorthSet S) (hxy : x ≤ y) :
    y ∈ biorthSet S :=
  biorthSet_mem_of_forall_orth hx fun _ hxz ↦ Orthospace.orth_of_le hxz hxy
/-- Every bi-orthogonally closed subset of an orthospace is an upset. -/
theorem IsBiorthClosed.mem_of_le_orthospace {S : Set X} (hS : IsBiorthClosed S) {x y : X}
    (hx : x ∈ S) (hxy : x ≤ y) : y ∈ S := by
  rw [← hS.biorthSet_eq] at hx ⊢; exact biorthSet_mem_of_le_orthospace hx hxy
/-- In any orthospace, distinct points are separated by a clopen bi-orthogonally closed set. -/
theorem Orthospace.exists_clopenBiorthClosed_sep {x y : X} (hxy : x ≠ y) :
    ∃ U : Set X, IsClopenBiorthClosed U ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)) := by
  by_cases hle : x ≤ y
  · obtain ⟨U, hU, hyU, hxU⟩ :=
      Orthospace.exists_clopenBiorthClosed_of_not_le fun hyx ↦ hxy (le_antisymm hle hyx)
    exact ⟨U, hU, Or.inr ⟨hyU, hxU⟩⟩
  · obtain ⟨U, hU, hxU, hyU⟩ := Orthospace.exists_clopenBiorthClosed_of_not_le hle
    exact ⟨U, hU, Or.inl ⟨hxU, hyU⟩⟩
/-- Every orthospace is totally separated (distinct points are separated by clopen subsets). -/
instance Orthospace.instTotallySeparatedSpace : TotallySeparatedSpace X := by
  rw [totallySeparatedSpace_iff_exists_isClopen]; intro x y hxy
  obtain ⟨U, hU, ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩⟩ := Orthospace.exists_clopenBiorthClosed_sep hxy
  · exact ⟨U, hU.isClopen, hxU, hyU⟩
  · exact ⟨Uᶜ, hU.isClopen.compl, hxU, Set.notMem_compl_iff.mpr hyU⟩
/-- Every orthospace is totally disconnected, hence a Stone space. -/
instance Orthospace.instTotallyDisconnectedSpace : TotallyDisconnectedSpace X :=
  TotallySeparatedSpace.totallyDisconnectedSpace X
/-- Every orthospace is Hausdorff (`T2Space`). -/
instance Orthospace.instT2Space : T2Space X := by
  rw [t2Space_iff]; intro x y hxy
  obtain ⟨U, hU, hxU, hyUc⟩ := exists_isClopen_of_totally_separated hxy
  exact ⟨U, Uᶜ, hU.isOpen, hU.compl.isOpen, hxU, hyUc, disjoint_compl_right⟩
/-- In any orthospace, every singleton orthogonal set `orthSet {x}` is open. -/
theorem isOpen_orthSet_singleton (x : X) : IsOpen (orthSet ({x} : Set X)) := by
  rw [isOpen_iff_forall_mem_open]; intro y hy
  obtain ⟨U, hU, hxU, hyO⟩ :=
    Orthospace.exists_clopenBiorthClosed_of_orth (mem_orthSet_iff.mp hy x rfl)
  exact ⟨orthSet U, orthSet_anti (Set.singleton_subset_iff.mpr hxU),
    (Orthospace.isClopenBiorthClosed_orthSet hU).isOpen, hyO⟩
/-- In any orthospace, `(orthSet {x})ᶜ` is closed. -/
theorem isClosed_compl_orthSet_singleton (x : X) : IsClosed (orthSet ({x} : Set X))ᶜ :=
  (isOpen_orthSet_singleton x).isClosed_compl
/-- In any orthospace, `x ≤ y` holds if and only if `y ∈ biorthSet {x}`. -/
theorem Orthospace.le_iff_mem_biorthSet_singleton {x y : X} :
    x ≤ y ↔ y ∈ biorthSet ({x} : Set X) := by
  refine ⟨fun hxy ↦ biorthSet_mem_of_le_orthospace (subset_biorthSet ({x} : Set X) rfl) hxy,
    fun hy ↦ ?_⟩
  by_contra hnot; obtain ⟨U, hU, hxU, hyU⟩ := Orthospace.exists_clopenBiorthClosed_of_not_le hnot
  exact hyU (hU.isBiorthClosed.biorthSet_subset_of_subset (Set.singleton_subset_iff.mpr hxU) hy)
/-- Characterization of the order in an orthospace via clopen bi-orthogonally closed sets. -/
theorem Orthospace.le_iff_forall_clopenBiorthClosed {x y : X} :
    x ≤ y ↔ ∀ U : Set X, IsClopenBiorthClosed U → x ∈ U → y ∈ U := by
  refine ⟨fun hxy U hU hxU ↦ hU.isBiorthClosed.mem_of_le_orthospace hxU hxy, fun h ↦ ?_⟩
  by_contra hnot; obtain ⟨U, hU, hxU, hyU⟩ := Orthospace.exists_clopenBiorthClosed_of_not_le hnot
  exact hyU (h U hU hxU)
/-- Characterization of orthogonality in an orthospace via clopen bi-orthogonally closed sets. -/
theorem Orthospace.orth_iff_exists_clopenBiorthClosed {x y : X} :
    orth x y ↔ ∃ U : Set X, IsClopenBiorthClosed U ∧ x ∈ U ∧ y ∈ orthSet U :=
  ⟨Orthospace.exists_clopenBiorthClosed_of_orth,
    fun ⟨_, _, hxU, hyO⟩ ↦ mem_orthSet_iff.mp hyO x hxU⟩
/-- In an orthospace, `biorthSet (U ∪ V)` belongs to `𝒞(X)` whenever `U, V ∈ 𝒞(X)`. -/
theorem IsClopenBiorthClosed.biorthSet_union {U V : Set X} (hU : IsClopenBiorthClosed U)
    (hV : IsClopenBiorthClosed V) : IsClopenBiorthClosed (biorthSet (U ∪ V)) := by
  rw [biorthSet_def, orthSet_union]
  exact Orthospace.isClopenBiorthClosed_orthSet
    ((Orthospace.isClopenBiorthClosed_orthSet hU).inter
      (Orthospace.isClopenBiorthClosed_orthSet hV))

end OrthospaceBasic

/-- The ortholattice $\mathcal{C}(X)$ of clopen bi-orthogonally closed subsets of `X`. -/
def ClopenBiorthClosed (X : Type*) [Orthospace X] : Type _ :=
  {U : Set X // IsClopenBiorthClosed U}

namespace ClopenBiorthClosed

variable {X : Type*} [Orthospace X]

/-- `SetLike` instance viewing `U : ClopenBiorthClosed X` as a subset of `X`. -/
instance instSetLike : SetLike (ClopenBiorthClosed X) X where
  coe U := U.1; coe_injective _ _ h := Subtype.ext h
/-- Inclusion partial order on `ClopenBiorthClosed X`. -/
instance instPartialOrder : PartialOrder (ClopenBiorthClosed X) :=
  PartialOrder.ofSetLike (ClopenBiorthClosed X)
/-- Every `U : ClopenBiorthClosed X` satisfies `IsClopenBiorthClosed (U : Set X)`. -/
theorem isClopenBiorthClosed_coe (U : ClopenBiorthClosed X) :
    IsClopenBiorthClosed (U : Set X) := U.2
/-- Every `U : ClopenBiorthClosed X` is clopen in `X`. -/
theorem isClopen_coe (U : ClopenBiorthClosed X) : IsClopen (U : Set X) := U.2.isClopen
/-- Every `U : ClopenBiorthClosed X` is closed in `X`. -/
theorem isClosed_coe (U : ClopenBiorthClosed X) : IsClosed (U : Set X) := U.2.isClosed
/-- Every `U : ClopenBiorthClosed X` is open in `X`. -/
theorem isOpen_coe (U : ClopenBiorthClosed X) : IsOpen (U : Set X) := U.2.isOpen
/-- Every `U : ClopenBiorthClosed X` is bi-orthogonally closed in `X`. -/
theorem isBiorthClosed_coe (U : ClopenBiorthClosed X) : IsBiorthClosed (U : Set X) :=
  U.2.isBiorthClosed
/-- Bi-orthogonal closure fixes `(U : Set X)`. -/
@[simp, grind =] theorem biorthSet_coe (U : ClopenBiorthClosed X) :
    biorthSet (U : Set X) = (U : Set X) := U.isBiorthClosed_coe
/-- Constructor for `ClopenBiorthClosed X`. -/
def mk (U : Set X) (hU : IsClopenBiorthClosed U) : ClopenBiorthClosed X := ⟨U, hU⟩
/-- Coercing `ClopenBiorthClosed.mk U hU` to `Set X` returns `U`. -/
@[simp, grind =] theorem coe_mk (U : Set X) (hU : IsClopenBiorthClosed U) :
    ((mk U hU : ClopenBiorthClosed X) : Set X) = U := rfl
/-- Membership in `ClopenBiorthClosed.mk U hU`. -/
@[simp, grind =] theorem mem_mk {U : Set X} (hU : IsClopenBiorthClosed U) {x : X} :
    x ∈ mk U hU ↔ x ∈ U := Iff.rfl
/-- Pointwise extensionality for `ClopenBiorthClosed X`. -/
@[ext] theorem ext {U V : ClopenBiorthClosed X} (h : ∀ x : X, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h
/-- Subset characterization of `U ≤ V` on `ClopenBiorthClosed X`. -/
@[grind =] theorem coe_le_coe {U V : ClopenBiorthClosed X} :
    (U : Set X) ⊆ (V : Set X) ↔ U ≤ V := SetLike.coe_subset_coe
/-- Forget clopenness to view `U : ClopenBiorthClosed X` in `BiorthClosed X`. -/
def toBiorthClosed (U : ClopenBiorthClosed X) : BiorthClosed X :=
  BiorthClosed.mk (U : Set X) U.isBiorthClosed_coe
/-- Coercing `U.toBiorthClosed` to `Set X` agrees with `(U : Set X)`. -/
@[simp, grind =] theorem coe_toBiorthClosed (U : ClopenBiorthClosed X) :
    ((U.toBiorthClosed : BiorthClosed X) : Set X) = (U : Set X) := rfl
/-- Membership in `U.toBiorthClosed` agrees with membership in `U`. -/
@[simp, grind =] theorem mem_toBiorthClosed {U : ClopenBiorthClosed X} {x : X} :
    x ∈ U.toBiorthClosed ↔ x ∈ U := Iff.rfl
/-- `ClopenBiorthClosed.toBiorthClosed` is injective. -/
theorem toBiorthClosed_injective :
    Function.Injective (toBiorthClosed : ClopenBiorthClosed X → BiorthClosed X) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : BiorthClosed X → Set X) h)

/-- Ortholattice structure on $\mathcal{C}(X)$: meets are intersections, joins are bi-orthogonal
closures of unions, `⊥` is `∅`, `⊤` is `Set.univ`, and `Uᶜ` is `orthSet U`. -/
instance instOrtholattice : Ortholattice (ClopenBiorthClosed X) where
  sup U V := mk (biorthSet ((U : Set X) ∪ (V : Set X)))
    (U.isClopenBiorthClosed_coe.biorthSet_union V.isClopenBiorthClosed_coe)
  le_sup_left _ _ := Set.Subset.trans Set.subset_union_left (subset_biorthSet _)
  le_sup_right _ _ := Set.Subset.trans Set.subset_union_right (subset_biorthSet _)
  sup_le _ _ W hUW hVW :=
    W.isBiorthClosed_coe.biorthSet_subset_of_subset (Set.union_subset hUW hVW)
  inf U V := mk ((U : Set X) ∩ (V : Set X))
    (U.isClopenBiorthClosed_coe.inter V.isClopenBiorthClosed_coe)
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := mk Set.univ isClopenBiorthClosed_univ; le_top _ := Set.subset_univ _
  bot := mk ∅ isClopenBiorthClosed_empty; bot_le _ := Set.empty_subset _
  compl U := mk (orthSet (U : Set X))
    (Orthospace.isClopenBiorthClosed_orthSet U.isClopenBiorthClosed_coe)
  compl_compl U := SetLike.coe_injective U.biorthSet_coe
  compl_anti h := orthSet_anti h
  inf_compl_eq_bot U := SetLike.coe_injective (inter_orthSet_self (U : Set X))
  sup_compl_eq_top U := SetLike.coe_injective <| by
    change biorthSet ((U : Set X) ∪ orthSet (U : Set X)) = Set.univ
    rw [biorthSet_def, orthSet_union, inter_orthSet_self (orthSet (U : Set X)), orthSet_empty]

/-- Coercion of `⊥ : ClopenBiorthClosed X` to `Set X`. -/
@[simp, grind =] theorem coe_bot : ((⊥ : ClopenBiorthClosed X) : Set X) = ∅ := rfl
/-- No element belongs to `⊥ : ClopenBiorthClosed X`. -/
@[simp] theorem notMem_bot (x : X) : x ∉ (⊥ : ClopenBiorthClosed X) := Set.notMem_empty x
/-- Coercion of `⊤ : ClopenBiorthClosed X` to `Set X`. -/
@[simp, grind =] theorem coe_top : ((⊤ : ClopenBiorthClosed X) : Set X) = Set.univ := rfl
/-- Every element of `X` belongs to `⊤ : ClopenBiorthClosed X`. -/
@[simp] theorem mem_top (x : X) : x ∈ (⊤ : ClopenBiorthClosed X) := trivial
/-- Coercion of `U ⊓ V` in `ClopenBiorthClosed X` is set intersection. -/
@[simp, grind =] theorem coe_inf (U V : ClopenBiorthClosed X) :
    ((U ⊓ V : ClopenBiorthClosed X) : Set X) = (U : Set X) ∩ (V : Set X) := rfl
/-- Membership in `U ⊓ V` in `ClopenBiorthClosed X`. -/
@[simp, grind =] theorem mem_inf_iff {U V : ClopenBiorthClosed X} {x : X} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
/-- Coercion of `U ⊔ V` in `ClopenBiorthClosed X` is `biorthSet ((U : Set X) ∪ (V : Set X))`. -/
@[simp, grind =] theorem coe_sup (U V : ClopenBiorthClosed X) :
    ((U ⊔ V : ClopenBiorthClosed X) : Set X) = biorthSet ((U : Set X) ∪ (V : Set X)) := rfl
/-- Coercion of `Uᶜ` in `ClopenBiorthClosed X` is `orthSet (U : Set X)`. -/
@[simp, grind =] theorem coe_compl (U : ClopenBiorthClosed X) :
    ((Uᶜ : ClopenBiorthClosed X) : Set X) = orthSet (U : Set X) := rfl
/-- Membership in `Uᶜ` in `ClopenBiorthClosed X`. -/
@[simp, grind =] theorem mem_compl_iff {U : ClopenBiorthClosed X} {y : X} :
    y ∈ Uᶜ ↔ ∀ x ∈ U, orth x y := Iff.rfl
/-- Every `U : ClopenBiorthClosed X` is upward closed in `X`. -/
theorem mem_of_le {U : ClopenBiorthClosed X} {x y : X} (hx : x ∈ U) (hxy : x ≤ y) : y ∈ U :=
  U.isBiorthClosed_coe.mem_of_le_orthospace hx hxy
/-- Coercion of a finite meet `S.inf f` in `ClopenBiorthClosed X` is `⋂ i ∈ S, (f i : Set X)`. -/
theorem coe_finset_inf {ι : Type*} (S : Finset ι) (f : ι → ClopenBiorthClosed X) :
    ((S.inf f : ClopenBiorthClosed X) : Set X) = ⋂ i ∈ S, (f i : Set X) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [ih]

/-- Canonical ortholattice embedding of $\mathcal{C}(X)$ into $\mathcal{B}(X)$. -/
def toBiorthClosedHom : OrtholatticeHom (ClopenBiorthClosed X) (BiorthClosed X) :=
  OrtholatticeHom.ofMapInfCompl toBiorthClosed
    (fun _ _ ↦ SetLike.coe_injective rfl) (fun _ ↦ SetLike.coe_injective rfl)
/-- Evaluating `ClopenBiorthClosed.toBiorthClosedHom` agrees with `toBiorthClosed`. -/
@[simp, grind =] theorem toBiorthClosedHom_apply (U : ClopenBiorthClosed X) :
    toBiorthClosedHom U = U.toBiorthClosed := rfl

end ClopenBiorthClosed

/-! ### Order-free formulation $\mathrm{OS}'$ and equivalence with $\mathrm{OS}$ -/

/-- For `x ≠ y`, `U ∩ {x, y}` is a singleton iff `(x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)`. -/
theorem inter_pair_singleton_iff_sep {X : Type*} {U : Set X} {x y : X} (hxy : x ≠ y) :
    ((U ∩ {x, y}).Nonempty ∧ (U ∩ {x, y}).Subsingleton) ↔
      ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)) := by
  refine ⟨fun ⟨⟨z, hzU, hzxy⟩, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hzxy with rfl | rfl
    · exact Or.inl ⟨hzU, fun hyU ↦ hxy (hsub ⟨hzU, Or.inl rfl⟩ ⟨hyU, Or.inr rfl⟩)⟩
    · exact Or.inr ⟨hzU, fun hxU ↦ hxy (hsub ⟨hxU, Or.inl rfl⟩ ⟨hzU, Or.inr rfl⟩)⟩
  · rcases h with ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩
    · refine ⟨⟨x, hxU, Or.inl rfl⟩, fun a ⟨haU, ha⟩ b ⟨hbU, hb⟩ ↦ ?_⟩
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl; exacts [rfl, (hyU hbU).elim]
      · exact (hyU haU).elim
    · refine ⟨⟨y, hyU, Or.inr rfl⟩, fun a ⟨haU, ha⟩ b ⟨hbU, hb⟩ ↦ ?_⟩
      rcases ha with rfl | rfl
      · exact (hxU haU).elim
      · rcases hb with rfl | rfl; exacts [(hxU hbU).elim, rfl]

/-- Order-free formulation $\mathrm{OS}'$ of an orthospace `(X, ⊥, τ)`: an orthoframe equipped
with a compact topology whose clopen bi-orthogonally closed sets separate distinct points, are
closed under `orthSet`, and separate orthogonal pairs. -/
class OrthospacePrime (X : Type*) extends Orthoframe X, TopologicalSpace X where
  /-- Compactness of the underlying topological space. -/
  [compactSpace : CompactSpace X]
  /-- Point-separation ($1'$): for `x ≠ y`, some `U ∈ 𝒞(X)` meets `{x, y}` in one element. -/
  exists_clopenBiorthClosed_sep :
    ∀ {x y : X}, x ≠ y → ∃ U : Set X, IsClopenBiorthClosed U ∧
      ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U))
  /-- Stability of `𝒞(X)` under `orthSet` ($3$). -/
  isClopenBiorthClosed_orthSet :
    ∀ {U : Set X}, IsClopenBiorthClosed U → IsClopenBiorthClosed (orthSet U)
  /-- Separation of orthogonal pairs by `U ∈ 𝒞(X)` and `orthSet U` ($4$). -/
  exists_clopenBiorthClosed_of_orth :
    ∀ {x y : X}, orth x y → ∃ U : Set X, IsClopenBiorthClosed U ∧ x ∈ U ∧ y ∈ orthSet U

attribute [instance] OrthospacePrime.compactSpace

/-- Singleton-intersection reformulation of condition ($1'$) in an `OrthospacePrime`. -/
theorem OrthospacePrime.exists_inter_pair_singleton {X : Type*} [OrthospacePrime X] {x y : X}
    (hxy : x ≠ y) :
    ∃ U : Set X, IsClopenBiorthClosed U ∧ (U ∩ {x, y}).Nonempty ∧ (U ∩ {x, y}).Subsingleton := by
  obtain ⟨U, hU, hsep⟩ := OrthospacePrime.exists_clopenBiorthClosed_sep hxy
  exact ⟨U, hU, (inter_pair_singleton_iff_sep hxy).mpr hsep⟩

/-- Forget the partial order of an `Orthospace X` to obtain an `OrthospacePrime X`. -/
@[instance_reducible] def Orthospace.toOrthospacePrime (X : Type*) [Orthospace X] :
    OrthospacePrime X where
  __ := (inferInstance : Orthoframe X); __ := (inferInstance : TopologicalSpace X)
  compactSpace := Orthospace.compactSpace
  exists_clopenBiorthClosed_sep := Orthospace.exists_clopenBiorthClosed_sep
  isClopenBiorthClosed_orthSet := Orthospace.isClopenBiorthClosed_orthSet
  exists_clopenBiorthClosed_of_orth := Orthospace.exists_clopenBiorthClosed_of_orth

/-- Equip an `OrthospacePrime X` with `x ≤ y ↔ y ∈ biorthSet {x}` to obtain an `Orthospace X`. -/
@[instance_reducible] def OrthospacePrime.toOrthospace (X : Type*) [OrthospacePrime X] :
    Orthospace X where
  __ := (inferInstance : Orthoframe X); __ := (inferInstance : TopologicalSpace X)
  le x y := y ∈ biorthSet ({x} : Set X)
  le_refl x := subset_biorthSet ({x} : Set X) rfl
  le_trans _ _ _ hxy hyz :=
    (isBiorthClosed_biorthSet _).biorthSet_subset_of_subset (Set.singleton_subset_iff.mpr hxy) hyz
  le_antisymm x y hxy hyx := by
    by_contra hne
    obtain ⟨U, hU, ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩⟩ := OrthospacePrime.exists_clopenBiorthClosed_sep hne
    · exact hyU (hU.isBiorthClosed.biorthSet_subset_of_subset
        (Set.singleton_subset_iff.mpr hxU) hxy)
    · exact hxU (hU.isBiorthClosed.biorthSet_subset_of_subset
        (Set.singleton_subset_iff.mpr hyU) hyx)
  compactSpace := OrthospacePrime.compactSpace
  exists_clopenBiorthClosed_of_not_le {x y} hnle := by
    change y ∉ biorthSet ({x} : Set X) at hnle
    rw [mem_biorthSet_iff] at hnle; push Not at hnle
    obtain ⟨z, hxz, hnzy⟩ := hnle
    obtain ⟨U, hU, hxU, hzO⟩ :=
      OrthospacePrime.exists_clopenBiorthClosed_of_orth (mem_orthSet_iff.mp hxz x rfl)
    exact ⟨U, hU, hxU, fun hyU ↦ hnzy (orth_symm (mem_orthSet_iff.mp hzO y hyU))⟩
  orth_of_le {_ _ z} hxz hxy :=
    orth_symm (mem_biorthSet_iff.mp hxy z (mem_orthSet_iff.mpr fun _ hw ↦ hw ▸ hxz))
  isClopenBiorthClosed_orthSet := OrthospacePrime.isClopenBiorthClosed_orthSet
  exists_clopenBiorthClosed_of_orth := OrthospacePrime.exists_clopenBiorthClosed_of_orth

/-- Extensionality for `OrthospacePrime X` given equal orthoframe and topology. -/
@[ext] theorem OrthospacePrime.ext {X : Type*} {p₁ p₂ : OrthospacePrime X}
    (hof : p₁.toOrthoframe = p₂.toOrthoframe)
    (htop : p₁.toTopologicalSpace = p₂.toTopologicalSpace) : p₁ = p₂ := by
  cases p₁; cases p₂; cases hof; cases htop; rfl

/-- Extensionality for `Orthospace X` given equal orthoframe and topology. -/
@[ext] theorem Orthospace.ext {X : Type*} {o₁ o₂ : Orthospace X}
    (hof : o₁.toOrthoframe = o₂.toOrthoframe)
    (htop : o₁.toTopologicalSpace = o₂.toTopologicalSpace) : o₁ = o₂ := by
  have hpo : o₁.toPartialOrder = o₂.toPartialOrder := by
    apply PartialOrder.ext; intro x y
    rw [@Orthospace.le_iff_mem_biorthSet_singleton X o₁,
      @Orthospace.le_iff_mem_biorthSet_singleton X o₂, hof]
  cases o₁; cases o₂; cases hof; cases hpo; cases htop; rfl

/-- Round-trip identity `toOrthospace ∘ toOrthospacePrime = id` on `Orthospace X`. -/
@[simp] theorem toOrthospace_toOrthospacePrime {X : Type*} (os : Orthospace X) :
    @OrthospacePrime.toOrthospace X (@Orthospace.toOrthospacePrime X os) = os :=
  Orthospace.ext rfl rfl
/-- Round-trip identity `toOrthospacePrime ∘ toOrthospace = id` on `OrthospacePrime X`. -/
@[simp] theorem toOrthospacePrime_toOrthospace {X : Type*} (osp : OrthospacePrime X) :
    @Orthospace.toOrthospacePrime X (@OrthospacePrime.toOrthospace X osp) = osp :=
  OrthospacePrime.ext rfl rfl

/-- Round-trip equivalence between `Orthospace X` and `OrthospacePrime X` structures extending a
fixed orthoframe `(X, ⊥)` and topology `τ`. -/
def orthospaceEquivOrthospacePrime (X : Type*) [instOF : Orthoframe X]
    [instTop : TopologicalSpace X] :
    {os : Orthospace X // os.toOrthoframe = instOF ∧ os.toTopologicalSpace = instTop} ≃
      {osp : OrthospacePrime X //
        osp.toOrthoframe = instOF ∧ osp.toTopologicalSpace = instTop} where
  toFun os := ⟨@Orthospace.toOrthospacePrime X os.1, os.2.1, os.2.2⟩
  invFun osp := ⟨@OrthospacePrime.toOrthospace X osp.1, osp.2.1, osp.2.2⟩
  left_inv os := Subtype.ext (toOrthospace_toOrthospacePrime os.1)
  right_inv osp := Subtype.ext (toOrthospacePrime_toOrthospace osp.1)

/-! ### Orthospace morphisms, preimage functoriality, and isomorphisms -/

/-- A function `φ : P → X` between orthospaces is an orthospace morphism if it is continuous,
reflects orthogonality, and satisfies `¬ orth x (φ p) → ∃ q, ¬ orth q p ∧ φ q ∈ biorthSet {x}`. -/
def IsOSMap {P X : Type*} [Orthospace P] [Orthospace X] (φ : P → X) : Prop :=
  Continuous φ ∧ (∀ ⦃p q : P⦄, orth (φ p) (φ q) → orth p q) ∧
    ∀ ⦃x : X⦄ ⦃p : P⦄, ¬ orth x (φ p) → ∃ q : P, ¬ orth q p ∧ φ q ∈ biorthSet ({x} : Set X)
/-- Definitional formula for `IsOSMap`. -/
theorem isOSMap_def {P X : Type*} [Orthospace P] [Orthospace X] (φ : P → X) :
    IsOSMap φ = (Continuous φ ∧ (∀ ⦃p q : P⦄, orth (φ p) (φ q) → orth p q) ∧
      ∀ ⦃x : X⦄ ⦃p : P⦄, ¬ orth x (φ p) →
        ∃ q : P, ¬ orth q p ∧ φ q ∈ biorthSet ({x} : Set X)) := rfl
/-- Unfolding characterization of `IsOSMap φ`. -/
@[simp, grind =] theorem isOSMap_iff {P X : Type*} [Orthospace P] [Orthospace X] {φ : P → X} :
    IsOSMap φ ↔ Continuous φ ∧ (∀ ⦃p q : P⦄, orth (φ p) (φ q) → orth p q) ∧
      ∀ ⦃x : X⦄ ⦃p : P⦄, ¬ orth x (φ p) →
        ∃ q : P, ¬ orth q p ∧ φ q ∈ biorthSet ({x} : Set X) := Iff.rfl

/-- Bundled orthospace morphism between orthospaces `P` and `X`. -/
structure OSMap (P X : Type*) [Orthospace P] [Orthospace X] extends C(P, X) where
  /-- Orthospace morphisms reflect orthogonality. -/
  orth_of_map_orth' : ∀ ⦃p q : P⦄, orth (toFun p) (toFun q) → orth p q
  /-- Back-and-forth witness condition for `¬ orth x (toFun p)`. -/
  exists_of_not_orth_map' :
    ∀ ⦃x : X⦄ ⦃p : P⦄, ¬ orth x (toFun p) →
      ∃ q : P, ¬ orth q p ∧ toFun q ∈ biorthSet ({x} : Set X)

namespace OSMap

variable {P X Y Z : Type*} [Orthospace P] [Orthospace X] [Orthospace Y] [Orthospace Z]

/-- `FunLike` instance for `OSMap P X`. -/
instance instFunLike : FunLike (OSMap P X) P X where
  coe φ := φ.toContinuousMap
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact ContinuousMap.ext (congrFun h)
/-- `ContinuousMapClass` instance for `OSMap P X`. -/
instance instContinuousMapClass : ContinuousMapClass (OSMap P X) P X where
  map_continuous φ := φ.continuous_toFun
/-- Pointwise extensionality for `OSMap P X`. -/
@[ext] theorem ext {φ ψ : OSMap P X} (h : ∀ p : P, φ p = ψ p) : φ = ψ := DFunLike.ext φ ψ h
/-- Coercing `φ.toContinuousMap` to `P → X` agrees with `φ`. -/
@[simp] theorem coe_toContinuousMap (φ : OSMap P X) : (φ.toContinuousMap : P → X) = φ := rfl
/-- Evaluating `φ.toContinuousMap` at `p` agrees with `φ p`. -/
@[simp] theorem toContinuousMap_apply (φ : OSMap P X) (p : P) : φ.toContinuousMap p = φ p := rfl
/-- Continuity of `φ : OSMap P X`. -/
protected theorem continuous (φ : OSMap P X) : Continuous φ := φ.continuous_toFun
/-- Orthogonality reflection `orth (φ p) (φ q) → orth p q` for `φ : OSMap P X`. -/
theorem orth_of_map_orth (φ : OSMap P X) {p q : P} (h : orth (φ p) (φ q)) : orth p q :=
  φ.orth_of_map_orth' h
/-- Back-and-forth witness condition for `φ : OSMap P X`. -/
theorem exists_of_not_orth_map (φ : OSMap P X) {x : X} {p : P} (h : ¬ orth x (φ p)) :
    ∃ q : P, ¬ orth q p ∧ φ q ∈ biorthSet ({x} : Set X) := φ.exists_of_not_orth_map' h
/-- Every bundled `φ : OSMap P X` satisfies `IsOSMap φ`. -/
theorem isOSMap (φ : OSMap P X) : IsOSMap (φ : P → X) :=
  ⟨φ.continuous, φ.orth_of_map_orth', φ.exists_of_not_orth_map'⟩
/-- Construct an `OSMap P X` from a map `φ : P → X` satisfying `IsOSMap φ`. -/
def ofIsOSMap (φ : P → X) (hφ : IsOSMap φ) : OSMap P X := ⟨⟨φ, hφ.1⟩, hφ.2.1, hφ.2.2⟩
/-- Coercing `OSMap.ofIsOSMap φ hφ` returns `φ`. -/
@[simp, grind =] theorem coe_ofIsOSMap (φ : P → X) (hφ : IsOSMap φ) :
    (ofIsOSMap φ hφ : P → X) = φ := rfl
/-- Pointwise evaluation of `OSMap.ofIsOSMap`. -/
@[simp, grind =] theorem ofIsOSMap_apply (φ : P → X) (hφ : IsOSMap φ) (p : P) :
    ofIsOSMap φ hφ p = φ p := rfl

/-- Every orthospace morphism `φ : OSMap P X` is monotone with respect to the orthospace orders. -/
theorem monotone (φ : OSMap P X) : Monotone φ := by
  intro p₁ p₂ hp; rw [Orthospace.le_iff_mem_biorthSet_singleton]; by_contra hnot
  rw [mem_biorthSet_iff] at hnot; push Not at hnot
  obtain ⟨z, hz, hnz⟩ := hnot; obtain ⟨w, hnw, hwz⟩ := φ.exists_of_not_orth_map hnz
  have hz₁' : φ p₁ ∈ orthSet ({z} : Set X) :=
    mem_orthSet_iff.mpr fun _ hu ↦ hu ▸ orth_symm (mem_orthSet_iff.mp hz (φ p₁) rfl)
  exact hnw (orth_symm (Orthospace.orth_of_le
    (φ.orth_of_map_orth (mem_biorthSet_iff.mp hwz (φ p₁) hz₁')) hp))

variable (P) in
/-- Identity orthospace morphism on `P`. -/
protected def id : OSMap P P where
  toContinuousMap := ContinuousMap.id P
  orth_of_map_orth' {_ _} h := h
  exists_of_not_orth_map' {x _} h := ⟨x, h, subset_biorthSet ({x} : Set P) rfl⟩
/-- Coercion of `OSMap.id P` to `P → P`. -/
@[simp] theorem coe_id : (OSMap.id P : P → P) = _root_.id := rfl
/-- Pointwise evaluation of `OSMap.id P`. -/
@[simp, grind =] theorem id_apply (p : P) : OSMap.id P p = p := rfl

/-- Composition of orthospace morphisms. -/
def comp (ψ : OSMap X Y) (φ : OSMap P X) : OSMap P Y where
  toContinuousMap := ψ.toContinuousMap.comp φ.toContinuousMap
  orth_of_map_orth' {_ _} h := φ.orth_of_map_orth (ψ.orth_of_map_orth h)
  exists_of_not_orth_map' {_ _} h := by
    obtain ⟨x, hnx, hxy⟩ := ψ.exists_of_not_orth_map h
    obtain ⟨q, hnq, hqx⟩ := φ.exists_of_not_orth_map hnx
    rw [← Orthospace.le_iff_mem_biorthSet_singleton] at hxy hqx
    exact ⟨q, hnq, Orthospace.le_iff_mem_biorthSet_singleton.mp (hxy.trans (ψ.monotone hqx))⟩
/-- Coercion of `OSMap.comp` is function composition. -/
@[simp] theorem coe_comp (ψ : OSMap X Y) (φ : OSMap P X) : (ψ.comp φ : P → Y) = ψ ∘ φ := rfl
/-- Pointwise evaluation of `OSMap.comp`. -/
@[simp, grind =] theorem comp_apply (ψ : OSMap X Y) (φ : OSMap P X) (p : P) :
    ψ.comp φ p = ψ (φ p) := rfl
/-- Associativity of `OSMap.comp`. -/
theorem comp_assoc (χ : OSMap Y Z) (ψ : OSMap X Y) (φ : OSMap P X) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl
/-- Right identity law for `OSMap.comp`. -/
@[simp] theorem comp_id (φ : OSMap P X) : φ.comp (OSMap.id P) = φ := rfl
/-- Left identity law for `OSMap.comp`. -/
@[simp] theorem id_comp (φ : OSMap P X) : (OSMap.id X).comp φ = φ := rfl

/-- For `φ : OSMap P X` and bi-orthogonally closed `V`, `orthSet (φ ⁻¹' V) = φ ⁻¹' orthSet V`. -/
theorem orthSet_preimage (φ : OSMap P X) {V : Set X} (hV : IsBiorthClosed V) :
    orthSet (φ ⁻¹' V) = φ ⁻¹' orthSet V := by
  ext p; simp only [mem_orthSet_iff, Set.mem_preimage]
  refine ⟨fun hp x hxV ↦ ?_, fun hp q hqV ↦ φ.orth_of_map_orth (hp (φ q) hqV)⟩
  by_contra hnot
  obtain ⟨q, hnq, hqx⟩ := φ.exists_of_not_orth_map hnot
  exact hnq (hp q (hV.biorthSet_subset_of_subset (Set.singleton_subset_iff.mpr hxV) hqx))

/-- Preimages of bi-orthogonally closed subsets along an `OSMap` are bi-orthogonally closed. -/
theorem isBiorthClosed_preimage (φ : OSMap P X) {V : Set X} (hV : IsBiorthClosed V) :
    IsBiorthClosed (φ ⁻¹' V) := by
  rw [isBiorthClosed_iff, biorthSet_def, φ.orthSet_preimage hV,
    φ.orthSet_preimage (isBiorthClosed_orthSet V), ← biorthSet_def, hV.biorthSet_eq]

/-- Preimages of clopen bi-orthogonally closed subsets along an `OSMap` belong to `𝒞(P)`. -/
theorem isClopenBiorthClosed_preimage (φ : OSMap P X) {U : Set X}
    (hU : IsClopenBiorthClosed U) : IsClopenBiorthClosed (φ ⁻¹' U) :=
  ⟨hU.isClopen.preimage φ.continuous, φ.isBiorthClosed_preimage hU.isBiorthClosed⟩

end OSMap

section ClopenComap

variable {P X Y : Type*} [Orthospace P] [Orthospace X] [Orthospace Y]

/-- Pullback ortholattice homomorphism $\mathcal{C}(\phi) = \phi^{-1}[\,\cdot\,] :
\mathcal{C}(X) \to \mathcal{C}(P)$ induced by `φ : OSMap P X`. -/
def ClopenBiorthClosed.comap (φ : OSMap P X) :
    OrtholatticeHom (ClopenBiorthClosed X) (ClopenBiorthClosed P) :=
  OrtholatticeHom.ofMapInfCompl
    (fun U ↦ ClopenBiorthClosed.mk (φ ⁻¹' (U : Set X))
      (φ.isClopenBiorthClosed_preimage U.isClopenBiorthClosed_coe))
    (fun _ _ ↦ SetLike.coe_injective rfl)
    (fun U ↦ SetLike.coe_injective (φ.orthSet_preimage U.isBiorthClosed_coe).symm)
/-- Underlying set of `ClopenBiorthClosed.comap φ U` is `φ ⁻¹' (U : Set X)`. -/
@[simp, grind =] theorem ClopenBiorthClosed.coe_comap (φ : OSMap P X) (U : ClopenBiorthClosed X) :
    ((ClopenBiorthClosed.comap φ U : ClopenBiorthClosed P) : Set P) = φ ⁻¹' (U : Set X) := rfl
/-- Membership in `ClopenBiorthClosed.comap φ U` is `φ p ∈ U`. -/
@[simp, grind =] theorem ClopenBiorthClosed.mem_comap_iff {φ : OSMap P X}
    {U : ClopenBiorthClosed X} {p : P} : p ∈ ClopenBiorthClosed.comap φ U ↔ φ p ∈ U := Iff.rfl
variable (X) in
/-- Functorial identity law `ClopenBiorthClosed.comap (OSMap.id X) = OrtholatticeHom.id _`. -/
@[simp] theorem ClopenBiorthClosed.comap_id :
    ClopenBiorthClosed.comap (OSMap.id X) = OrtholatticeHom.id (ClopenBiorthClosed X) := by
  ext U x; rfl
/-- Contravariant composition law for `ClopenBiorthClosed.comap`. -/
theorem ClopenBiorthClosed.comap_comp (ψ : OSMap X Y) (φ : OSMap P X) :
    ClopenBiorthClosed.comap (ψ.comp φ) =
      (ClopenBiorthClosed.comap φ).comp (ClopenBiorthClosed.comap ψ) := by ext U p; rfl

end ClopenComap

/-- Bundled isomorphism of orthospaces: a pair of mutually inverse `OSMap`s. -/
structure OSIso (P X : Type*) [Orthospace P] [Orthospace X] where
  /-- Forward orthospace morphism. -/
  toOSMap : OSMap P X
  /-- Inverse orthospace morphism. -/
  invOSMap : OSMap X P
  /-- Left inverse identity `invOSMap ∘ toOSMap = id`. -/
  left_inv : ∀ p : P, invOSMap (toOSMap p) = p
  /-- Right inverse identity `toOSMap ∘ invOSMap = id`. -/
  right_inv : ∀ x : X, toOSMap (invOSMap x) = x

namespace OSIso

variable {P X Y : Type*} [Orthospace P] [Orthospace X] [Orthospace Y]

/-- `EquivLike` instance for `OSIso P X`. -/
instance instEquivLike : EquivLike (OSIso P X) P X where
  coe e := e.toOSMap; inv e := e.invOSMap; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr; exacts [OSMap.ext (congrFun h₁), OSMap.ext (congrFun h₂)]
/-- `ContinuousMapClass` instance for `OSIso P X`. -/
instance instContinuousMapClass : ContinuousMapClass (OSIso P X) P X where
  map_continuous e := e.toOSMap.continuous
/-- Pointwise extensionality for `OSIso P X`. -/
@[ext] theorem ext {e₁ e₂ : OSIso P X} (h : ∀ p : P, e₁ p = e₂ p) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
/-- Coercing `e.toOSMap` to `P → X` agrees with `e`. -/
@[simp] theorem coe_toOSMap (e : OSIso P X) : (e.toOSMap : P → X) = e := rfl
/-- Pointwise evaluation of `e.toOSMap`. -/
@[simp, grind =] theorem toOSMap_apply (e : OSIso P X) (p : P) : e.toOSMap p = e p := rfl
variable (P) in
/-- Identity `OSIso` on `P`. -/
protected def refl : OSIso P P := ⟨OSMap.id P, OSMap.id P, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Symmetry of `OSIso`. -/
protected def symm (e : OSIso P X) : OSIso X P := ⟨e.invOSMap, e.toOSMap, e.right_inv, e.left_inv⟩
/-- Pointwise evaluation of `e.invOSMap` agrees with `e.symm`. -/
@[simp, grind =] theorem invOSMap_apply (e : OSIso P X) (x : X) : e.invOSMap x = e.symm x := rfl
/-- Left inverse cancellation `e.symm (e p) = p`. -/
@[simp, grind =] theorem symm_apply_apply (e : OSIso P X) (p : P) : e.symm (e p) = p := e.left_inv p
/-- Right inverse cancellation `e (e.symm x) = x`. -/
@[simp, grind =] theorem apply_symm_apply (e : OSIso P X) (x : X) : e (e.symm x) = x :=
  e.right_inv x
/-- Composition `e.invOSMap.comp e.toOSMap` is `OSMap.id P`. -/
@[simp] theorem symm_comp_toOSMap (e : OSIso P X) : e.invOSMap.comp e.toOSMap = OSMap.id P :=
  OSMap.ext e.left_inv
/-- Composition `e.toOSMap.comp e.invOSMap` is `OSMap.id X`. -/
@[simp] theorem toOSMap_comp_symm (e : OSIso P X) : e.toOSMap.comp e.invOSMap = OSMap.id X :=
  OSMap.ext e.right_inv
/-- Transitivity of `OSIso`. -/
protected def trans (e₁ : OSIso P X) (e₂ : OSIso X Y) : OSIso P Y :=
  ⟨e₂.toOSMap.comp e₁.toOSMap, e₁.invOSMap.comp e₂.invOSMap, fun _ ↦ by simp, fun _ ↦ by simp⟩
/-- Every `OSIso` preserves and reflects orthogonality. -/
@[simp, grind =] theorem map_orth_iff (e : OSIso P X) {p q : P} : orth (e p) (e q) ↔ orth p q :=
  ⟨e.toOSMap.orth_of_map_orth, fun hpq ↦
    e.invOSMap.orth_of_map_orth (by simpa only [invOSMap_apply, symm_apply_apply] using hpq)⟩
/-- Every `OSIso` preserves and reflects the orthospace partial order. -/
@[simp, grind =] theorem map_le_iff (e : OSIso P X) {p q : P} : e p ≤ e q ↔ p ≤ q :=
  ⟨fun h ↦ by simpa only [invOSMap_apply, symm_apply_apply] using e.invOSMap.monotone h,
    fun h ↦ e.toOSMap.monotone h⟩
/-- Underlying homeomorphism `P ≃ₜ X` of an `OSIso P X`. -/
def toHomeomorph (e : OSIso P X) : P ≃ₜ X where
  toFun := e; invFun := e.symm; left_inv := e.left_inv; right_inv := e.right_inv
  continuous_toFun := e.toOSMap.continuous; continuous_invFun := e.invOSMap.continuous

/-- Promote a bijective `OSMap` preserving and reflecting `orth` to an `OSIso`. -/
noncomputable def ofBijectiveOrthIff (φ : OSMap P X) (hbij : Function.Bijective φ)
    (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) : OSIso P X :=
  let he : P ≃ₜ X := (Equiv.ofBijective φ hbij).toHomeomorphOfIsInducing
    (φ.continuous.isClosedEmbedding hbij.1).isInducing
  { toOSMap := φ
    invOSMap :=
      { toFun := he.symm
        continuous_toFun := he.continuous_symm
        orth_of_map_orth' := fun {x y} hxy ↦ by
          have h := (horth (he.symm x) (he.symm y)).mpr hxy
          have hx : φ (he.symm x) = x := he.apply_symm_apply x
          have hy : φ (he.symm y) = y := he.apply_symm_apply y
          rwa [hx, hy] at h
        exists_of_not_orth_map' := fun {p x} hpx ↦
          ⟨φ p, fun h ↦ hpx <| (horth p (he.symm x)).mp <| by
              have hx : φ (he.symm x) = x := he.apply_symm_apply x; rwa [hx],
            by have hp : he.symm (φ p) = p := he.symm_apply_apply p
               rw [hp]; exact subset_biorthSet ({p} : Set P) rfl⟩ }
    left_inv := he.symm_apply_apply
    right_inv := he.apply_symm_apply }
/-- Coercing `OSIso.ofBijectiveOrthIff` yields `φ`. -/
@[simp, grind =] theorem coe_ofBijectiveOrthIff (φ : OSMap P X) (hbij : Function.Bijective φ)
    (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) :
    (ofBijectiveOrthIff φ hbij horth : P → X) = φ := rfl
/-- Pointwise evaluation of `OSIso.ofBijectiveOrthIff`. -/
@[simp, grind =] theorem ofBijectiveOrthIff_apply (φ : OSMap P X) (hbij : Function.Bijective φ)
    (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) (p : P) :
    ofBijectiveOrthIff φ hbij horth p = φ p := rfl
/-- Underlying forward `OSMap` of `OSIso.ofBijectiveOrthIff` is `φ`. -/
@[simp] theorem toOSMap_ofBijectiveOrthIff (φ : OSMap P X) (hbij : Function.Bijective φ)
    (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) :
    (ofBijectiveOrthIff φ hbij horth).toOSMap = φ := rfl

end OSIso

/-! ### Goldblatt's Stone topology and orthospace $\mathcal{F}(L)$ on `ProperFilter L` -/

/-- Goldblatt's subbasis on $\mathcal{F}(L)$: all sets $h(a)$ and $h(a)^c$ for $a \in L$. -/
def goldblattSubbasis (L : Type*) [Ortholattice L] : Set (Set (ProperFilter L)) :=
  {U : Set (ProperFilter L) | ∃ a : L, U = goldblattSet a} ∪
    {U : Set (ProperFilter L) | ∃ a : L, U = (goldblattSet a)ᶜ}
/-- Goldblatt's topology $\tau$ on $\mathcal{F}(L)$ generated by `goldblattSubbasis L`. -/
instance ProperFilter.instTopologicalSpace {L : Type*} [Ortholattice L] :
    TopologicalSpace (ProperFilter L) :=
  TopologicalSpace.generateFrom (goldblattSubbasis L)
/-- Goldblatt's Stone orthospace $\mathcal{F}(L)$ of proper filters of an ortholattice `L`. -/
abbrev GoldblattSpace (L : Type*) [Ortholattice L] : Type _ := ProperFilter L

section GoldblattTopology

variable {L M N : Type*} [Ortholattice L] [Ortholattice M] [Ortholattice N]

/-- Every basic Goldblatt set `goldblattSet a` is open in `ProperFilter L`. -/
theorem isOpen_goldblattSet (a : L) : IsOpen (goldblattSet a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
/-- Every complement `(goldblattSet a)ᶜ` is open in `ProperFilter L`. -/
theorem isOpen_compl_goldblattSet (a : L) : IsOpen (goldblattSet a)ᶜ :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
/-- Every basic Goldblatt set `goldblattSet a` is closed in `ProperFilter L`. -/
theorem isClosed_goldblattSet (a : L) : IsClosed (goldblattSet a) :=
  isOpen_compl_iff.mp (isOpen_compl_goldblattSet a)
/-- Every basic Goldblatt set `goldblattSet a` is clopen in `ProperFilter L`. -/
theorem isClopen_goldblattSet (a : L) : IsClopen (goldblattSet a) :=
  ⟨isClosed_goldblattSet a, isOpen_goldblattSet a⟩
/-- Every basic Goldblatt set `goldblattSet a` is clopen and bi-orthogonally closed. -/
theorem isClopenBiorthClosed_goldblattSet (a : L) : IsClopenBiorthClosed (goldblattSet a) :=
  ⟨isClopen_goldblattSet a, isBiorthClosed_goldblattSet a⟩

/-- Compactness of Goldblatt's space `ProperFilter L` via Alexander's subbasis theorem. -/
instance ProperFilter.instCompactSpace : CompactSpace (ProperFilter L) := by
  refine compactSpace_generateFrom_of_compl_mem (goldblattSubbasis L) rfl ?_ ?_
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inr ⟨a, rfl⟩
    · rw [compl_compl]; exact Or.inl ⟨a, rfl⟩
  · intro P hP hfip
    let A : Set L := {a : L | goldblattSet a ∈ P}
    have hprop : (pfilterGen A).IsProper := isProper_pfilterGen_iff.mpr fun F hFA ↦ by
      obtain ⟨y, hy⟩ := hfip (goldblattSet '' (F : Set L))
        (by rintro _ ⟨a, haF, rfl⟩; exact hFA haF) (F.finite_toSet.image goldblattSet)
      exact y.ne_bot_of_mem (finset_inf_mem_pfilter fun a haF ↦
        mem_goldblattSet_iff.mp (hy (goldblattSet a) ⟨a, haF, rfl⟩))
    refine ⟨ProperFilter.mk (pfilterGen A) hprop, fun u huP ↦ ?_⟩
    rcases hP huP with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact mem_goldblattSet_iff.mpr (mem_pfilterGen_of_mem huP)
    · intro hbx; rw [mem_goldblattSet_iff, ProperFilter.mem_mk, mem_pfilterGen_iff] at hbx
      obtain ⟨F, hFA, hFb⟩ := hbx
      obtain ⟨y, hy⟩ := hfip (insert (goldblattSet b)ᶜ (goldblattSet '' (F : Set L)))
        (Set.insert_subset huP (by rintro _ ⟨a, haF, rfl⟩; exact hFA haF))
        ((F.finite_toSet.image goldblattSet).insert _)
      exact (hy (goldblattSet b)ᶜ (Set.mem_insert _ _)) (mem_goldblattSet_iff.mpr <|
        y.mem_of_le hFb <| finset_inf_mem_pfilter fun a haF ↦
          mem_goldblattSet_iff.mp (hy (goldblattSet a) (Set.mem_insert_of_mem _ ⟨a, haF, rfl⟩)))

private theorem exists_finsets_of_subbasis_sInter {f : Set (Set (ProperFilter L))}
    (hf : f.Finite) (hsub : f ⊆ goldblattSubbasis L) :
    ∃ P N : Finset L, ⋂₀ f = (⋂ a ∈ P, goldblattSet a) ∩ (⋂ b ∈ N, (goldblattSet b)ᶜ) := by
  classical
  induction f, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅, ∅, by simp⟩
  | @insert s f _ _ ih =>
    rw [Set.insert_subset_iff] at hsub; obtain ⟨P, N, hEq⟩ := ih hsub.2
    rcases hsub.1 with ⟨a₀, rfl⟩ | ⟨b₀, rfl⟩
    · exact ⟨insert a₀ P, N, by rw [Set.sInter_insert, hEq, Finset.set_biInter_insert,
        Set.inter_assoc]⟩
    · refine ⟨P, insert b₀ N, ?_⟩
      rw [Set.sInter_insert, hEq, Finset.set_biInter_insert]
      ext x; simp only [Set.mem_inter_iff]; tauto

private theorem coe_finset_sup_biorthClosed {X : Type*} [Orthoframe X] {ι : Type*}
    (S : Finset ι) (f : ι → BiorthClosed X) :
    ((S.sup f : BiorthClosed X) : Set X) = biorthSet (⋃ i ∈ S, (f i : Set X)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T _ ih =>
    rw [Finset.sup_insert, BiorthClosed.coe_sup, ih, biorthSet_union_biorthSet_right,
      Finset.set_biUnion_insert]

/-- Goldblatt's representation theorem: every `U` satisfying `IsClopenBiorthClosed U` in
`ProperFilter L` equals `goldblattSet a` for some `a : L`. -/
theorem exists_goldblattSet_of_isClopenBiorthClosed {U : Set (ProperFilter L)}
    (hU : IsClopenBiorthClosed U) : ∃ a : L, U = goldblattSet a := by
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis (α := ProperFilter L) rfl
  have hstep : ∀ x ∈ U, ∃ c : L, x ∈ goldblattSet c ∧ goldblattSet c ⊆ U := fun x hxU ↦ by
    obtain ⟨_, ⟨f, ⟨hffin, hfsub⟩, rfl⟩, hxv, hvU⟩ :=
      hbasis.exists_subset_of_mem_open hxU hU.isOpen
    dsimp only at hxv hvU; obtain ⟨P, N, hPN⟩ := exists_finsets_of_subbasis_sInter hffin hfsub
    rw [hPN] at hxv hvU
    have hcx : P.inf id ∈ x := finset_inf_mem_pfilter fun a haP ↦
      mem_goldblattSet_iff.mp (Set.mem_iInter₂.mp hxv.1 a haP)
    have hc_ne : P.inf id ≠ ⊥ := x.ne_bot_of_mem hcx
    have hpx : ProperFilter.principal hc_ne ≤ x := (ProperFilter.principal_le_iff hc_ne).mpr hcx
    have hpU : ProperFilter.principal hc_ne ∈ U := hvU
      ⟨Set.mem_iInter₂.mpr fun a haP ↦ mem_goldblattSet_iff.mpr <|
        (ProperFilter.mem_principal_iff hc_ne).mpr (Finset.inf_le haP),
      Set.mem_iInter₂.mpr fun b hbN hbp ↦
        (Set.mem_iInter₂.mp hxv.2 b hbN) (mem_goldblattSet_iff.mpr (hpx hbp))⟩
    exact ⟨P.inf id, mem_goldblattSet_iff.mpr hcx, fun y hyc ↦ hU.isBiorthClosed.mem_of_le hpU
      ((ProperFilter.principal_le_iff hc_ne).mpr (mem_goldblattSet_iff.mp hyc))⟩
  let ι := {c : L // goldblattSet c ⊆ U}
  have hcov : U ⊆ ⋃ i : ι, goldblattSet i.1 := fun x hxU ↦ by
    obtain ⟨c, hxc, hcU⟩ := hstep x hxU; exact Set.mem_iUnion.mpr ⟨⟨c, hcU⟩, hxc⟩
  obtain ⟨S, hSU⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun i : ι ↦ goldblattSet i.1) (fun i ↦ isOpen_goldblattSet i.1) hcov
  have hUeq : U = ⋃ i ∈ S, goldblattSet i.1 :=
    Set.Subset.antisymm hSU (Set.iUnion₂_subset fun i _ ↦ i.2)
  have hcoe := congrArg (SetLike.coe : BiorthClosed (ProperFilter L) → Set (ProperFilter L))
    (map_finset_sup goldblattEmb S (fun i : ι ↦ i.1))
  rw [coe_goldblattEmb, coe_finset_sup_biorthClosed] at hcoe
  exact ⟨S.sup (fun i : ι ↦ i.1), by
    simpa only [Function.comp_apply, coe_goldblattEmb, ← hUeq,
      hU.isBiorthClosed.biorthSet_eq] using hcoe.symm⟩

/-- Uniqueness in Goldblatt's representation theorem: `U = goldblattSet a` for a unique `a : L`. -/
theorem existsUnique_goldblattSet_of_isClopenBiorthClosed {U : Set (ProperFilter L)}
    (hU : IsClopenBiorthClosed U) : ∃! a : L, U = goldblattSet a := by
  obtain ⟨a, rfl⟩ := exists_goldblattSet_of_isClopenBiorthClosed hU
  exact ⟨a, rfl, fun b hb ↦ goldblattEmb_injective (SetLike.coe_injective hb.symm)⟩

/-- Bimbó's orthospace structure on Goldblatt's space $\mathcal{F}(L)$ (`ProperFilter L`). -/
instance ProperFilter.instOrthospace : Orthospace (ProperFilter L) where
  __ := ProperFilter.instOrthoframe; __ := ProperFilter.instPartialOrder
  __ := ProperFilter.instTopologicalSpace; compactSpace := ProperFilter.instCompactSpace
  exists_clopenBiorthClosed_of_not_le {x y} hnle := by
    rw [ProperFilter.le_iff] at hnle; push Not at hnle; obtain ⟨a, hax, hay⟩ := hnle
    exact ⟨goldblattSet a, isClopenBiorthClosed_goldblattSet a, hax, hay⟩
  orth_of_le := ProperFilter.orth_of_le_left
  isClopenBiorthClosed_orthSet {U} hU := by
    obtain ⟨a, rfl⟩ := exists_goldblattSet_of_isClopenBiorthClosed hU
    rw [orthSet_goldblattSet]; exact isClopenBiorthClosed_goldblattSet aᶜ
  exists_clopenBiorthClosed_of_orth {x y} hxy := by
    obtain ⟨a, hax, hacy⟩ := ProperFilter.orth_iff_exists.mp hxy
    exact ⟨goldblattSet a, isClopenBiorthClosed_goldblattSet a, hax, by rwa [orthSet_goldblattSet]⟩

variable (L) in
/-- Goldblatt's ortholattice homomorphism $h_L : L \to \mathcal{C}(\mathcal{F}(L))$. -/
def goldblattClopenHom : OrtholatticeHom L (ClopenBiorthClosed (ProperFilter L)) :=
  OrtholatticeHom.ofMapInfCompl
    (fun a ↦ ClopenBiorthClosed.mk (goldblattSet a) (isClopenBiorthClosed_goldblattSet a))
    (fun a₁ a₂ ↦ SetLike.coe_injective (goldblattSet_inf a₁ a₂))
    (fun a ↦ SetLike.coe_injective (orthSet_goldblattSet a).symm)
/-- Underlying set of `goldblattClopenHom L a` is `goldblattSet a`. -/
@[simp, grind =] theorem coe_goldblattClopenHom (a : L) :
    ((goldblattClopenHom L a : ClopenBiorthClosed (ProperFilter L)) : Set (ProperFilter L)) =
      goldblattSet a := rfl
/-- Membership in `goldblattClopenHom L a` is `a ∈ x`. -/
@[simp, grind =] theorem mem_goldblattClopenHom_iff {a : L} {x : ProperFilter L} :
    x ∈ goldblattClopenHom L a ↔ a ∈ x := Iff.rfl
variable (L) in
/-- `goldblattClopenHom L` is bijective. -/
theorem goldblattClopenHom_bijective : Function.Bijective (goldblattClopenHom L) :=
  ⟨fun _ _ h ↦ goldblattEmb_injective (SetLike.coe_injective (congrArg
      (SetLike.coe : ClopenBiorthClosed (ProperFilter L) → Set (ProperFilter L)) h)),
    fun U ↦ let ⟨a, ha⟩ := exists_goldblattSet_of_isClopenBiorthClosed U.isClopenBiorthClosed_coe
      ⟨a, SetLike.coe_injective ha.symm⟩⟩
variable (L) in
/-- Goldblatt's ortholattice isomorphism $h_L : L \cong \mathcal{C}(\mathcal{F}(L))$. -/
noncomputable def goldblattClopenIso : OrtholatticeIso L (ClopenBiorthClosed (ProperFilter L)) :=
  OrtholatticeIso.ofBijective (goldblattClopenHom L) (goldblattClopenHom_bijective L)
/-- Coercing `goldblattClopenIso L` to a function agrees with `goldblattClopenHom L`. -/
@[simp, grind =] theorem coe_goldblattClopenIso :
    (goldblattClopenIso L : L → ClopenBiorthClosed (ProperFilter L)) = goldblattClopenHom L := rfl
/-- Pointwise evaluation of `goldblattClopenIso L` agrees with `goldblattClopenHom L`. -/
@[simp, grind =] theorem goldblattClopenIso_apply (a : L) :
    goldblattClopenIso L a = goldblattClopenHom L a := rfl
/-- Underlying `OrtholatticeHom` of `goldblattClopenIso L` is `goldblattClopenHom L`. -/
@[simp] theorem toOrtholatticeHom_goldblattClopenIso :
    (goldblattClopenIso L).toOrtholatticeHom = goldblattClopenHom L :=
  OrtholatticeIso.toOrtholatticeHom_ofBijective _ _

/-- Contravariant orthospace morphism $\mathcal{F}(f) : \mathcal{F}(M) \to \mathcal{F}(L)$. -/
def ProperFilter.comapOSMap (f : OrtholatticeHom L M) :
    OSMap (ProperFilter M) (ProperFilter L) where
  toFun := ProperFilter.comap f
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [isOpen_goldblattSet (f a), isOpen_compl_goldblattSet (f a)]
  orth_of_map_orth' := fun {_ _} h ↦ by
    obtain ⟨a, hap, hacq⟩ := ProperFilter.orth_iff_exists.mp h
    rw [ProperFilter.mem_comap] at hap hacq; rw [f.map_compl] at hacq
    exact ProperFilter.orth_iff_exists.mpr ⟨f a, hap, hacq⟩
  exists_of_not_orth_map' := fun {x p} hnot ↦ by
    let q : ProperFilter M := ProperFilter.ofSet {b : M | ∃ a ∈ x, f a ≤ b}
      ⟨⊤, x.top_mem, by simp⟩
      (fun ⟨a, hax, hfa⟩ ↦ hnot <| ProperFilter.orth_iff_exists.mpr ⟨a, hax, by
        rw [ProperFilter.mem_comap, f.map_compl, le_bot_iff.mp hfa, Ortholattice.compl_bot]
        exact p.top_mem⟩)
      (fun {_ _} ⟨a₁, ha₁, hb₁⟩ ⟨a₂, ha₂, hb₂⟩ ↦
        ⟨a₁ ⊓ a₂, x.inf_mem ha₁ ha₂, by rw [map_inf]; exact inf_le_inf hb₁ hb₂⟩)
      (fun hab ⟨a, ha, hfa⟩ ↦ ⟨a, ha, hfa.trans hab⟩)
    refine ⟨q, fun hqp ↦ hnot ?_, ?_⟩
    · obtain ⟨b, hbq, hbcp⟩ := ProperFilter.orth_iff_exists.mp hqp
      obtain ⟨a, hax, hfab⟩ := (ProperFilter.mem_ofSet _ _ _ _ _).mp hbq
      refine ProperFilter.orth_iff_exists.mpr ⟨a, hax, ?_⟩
      rw [ProperFilter.mem_comap, f.map_compl]
      exact p.mem_of_le (Ortholattice.compl_anti hfab) hbcp
    · rw [← Orthospace.le_iff_mem_biorthSet_singleton]
      exact fun a hax ↦ ProperFilter.mem_comap.mpr ⟨a, hax, le_rfl⟩
/-- Pointwise evaluation of `ProperFilter.comapOSMap` is `ProperFilter.comap`. -/
@[simp, grind =] theorem ProperFilter.comapOSMap_apply (f : OrtholatticeHom L M)
    (y : ProperFilter M) : ProperFilter.comapOSMap f y = ProperFilter.comap f y := rfl
/-- Membership characterization for `ProperFilter.comapOSMap f y`. -/
@[grind =] theorem ProperFilter.mem_comapOSMap_iff {f : OrtholatticeHom L M}
    {y : ProperFilter M} {a : L} : a ∈ ProperFilter.comapOSMap f y ↔ f a ∈ y := Iff.rfl
variable (L) in
/-- Functorial identity law `ProperFilter.comapOSMap (OrtholatticeHom.id L) = OSMap.id _`. -/
@[simp] theorem ProperFilter.comapOSMap_id :
    ProperFilter.comapOSMap (OrtholatticeHom.id L) = OSMap.id (ProperFilter L) := by ext y a; rfl
/-- Contravariant composition law for `ProperFilter.comapOSMap`. -/
theorem ProperFilter.comapOSMap_comp (g : OrtholatticeHom M N) (f : OrtholatticeHom L M) :
    ProperFilter.comapOSMap (g.comp f) =
      (ProperFilter.comapOSMap f).comp (ProperFilter.comapOSMap g) := by ext z a; rfl

end GoldblattTopology

/-! ### Spatial evaluation morphism $g_X : X \to \mathcal{F}(\mathcal{C}(X))$ -/

/-- Finite meets of elements belonging to a proper filter `F` belong to `F`. -/
theorem finset_inf_mem_properFilter {L : Type*} [Ortholattice L]
    (F : ProperFilter L) {ι : Type*} (S : Finset ι) (f : ι → L) (hS : ∀ i ∈ S, f i ∈ F) :
    S.inf f ∈ F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T _ ih =>
    rw [Finset.inf_insert]
    exact F.inf_mem (hS i (Finset.mem_insert_self i T))
      (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))

section OSEval

variable {P X : Type*} [Orthospace P] [Orthospace X]

/-- Proper filter $g_X(x) = \{U \in \mathcal{C}(X) \mid x \in U\}$ attached to $x \in X$. -/
def osEvalFilter (x : X) : ProperFilter (ClopenBiorthClosed X) :=
  ProperFilter.ofSet {U : ClopenBiorthClosed X | x ∈ U}
    (ClopenBiorthClosed.mem_top x) (ClopenBiorthClosed.notMem_bot x)
    (fun hU hV ↦ ClopenBiorthClosed.mem_inf_iff.mpr ⟨hU, hV⟩) (fun hUV hxU ↦ hUV hxU)
/-- Membership in `osEvalFilter x` is `x ∈ U`. -/
@[simp, grind =] theorem mem_osEvalFilter_iff {x : X} {U : ClopenBiorthClosed X} :
    U ∈ osEvalFilter x ↔ x ∈ U := Iff.rfl

variable (X) in
/-- Spatial evaluation orthospace morphism $g_X : X \to \mathcal{F}(\mathcal{C}(X))$. -/
def osEvalMap : OSMap X (ProperFilter (ClopenBiorthClosed X)) where
  toFun := osEvalFilter
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ (⟨U, rfl⟩ | ⟨U, rfl⟩); exacts [U.isOpen_coe, U.isClosed_coe.isOpen_compl]
  orth_of_map_orth' := fun {x y} h ↦ by
    obtain ⟨U, hxU, hyUc⟩ := ProperFilter.orth_iff_exists.mp h
    exact ClopenBiorthClosed.mem_compl_iff.mp hyUc x hxU
  exists_of_not_orth_map' := fun {F p} hnot ↦ by
    let K : Set X := (orthSet ({p} : Set X))ᶜ
    let ι := {U : ClopenBiorthClosed X // U ∈ F}
    by_contra! hno
    have hcov : K ⊆ ⋃ i : ι, (i.1 : Set X)ᶜ := fun q hqK ↦ by
      have hnpq : ¬ orth q p := fun hqp ↦ hqK (mem_orthSet_iff.mpr fun _ hz ↦ hz ▸ orth_symm hqp)
      have hnle : ¬ F ≤ osEvalFilter q := by
        rw [Orthospace.le_iff_mem_biorthSet_singleton]; exact hno q hnpq
      rw [ProperFilter.le_iff] at hnle; push Not at hnle
      obtain ⟨U, hUF, hqU⟩ := hnle; exact Set.mem_iUnion.mpr ⟨⟨U, hUF⟩, hqU⟩
    obtain ⟨S, hSK⟩ := (isClosed_compl_orthSet_singleton p).isCompact.elim_finite_subcover
      (fun i : ι ↦ (i.1 : Set X)ᶜ) (fun i ↦ i.1.isClosed_coe.isOpen_compl) hcov
    let W : ClopenBiorthClosed X := S.inf (fun i : ι ↦ i.1)
    have hWF : W ∈ F := finset_inf_mem_properFilter F S (fun i ↦ i.1) fun i _ ↦ i.2
    have hWsub : (W : Set X) ⊆ orthSet ({p} : Set X) := by
      rw [ClopenBiorthClosed.coe_finset_inf]; intro x hxS; by_contra hxO
      obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp (hSK hxO)
      exact hxi (Set.mem_iInter₂.mp hxS i hiS)
    exact hnot (ProperFilter.orth_iff_exists.mpr ⟨W, hWF, (subset_orthSet_iff.mp hWsub) rfl⟩)
/-- Pointwise evaluation of `osEvalMap X` at `x` is `osEvalFilter x`. -/
@[simp, grind =] theorem osEvalMap_apply (x : X) : osEvalMap X x = osEvalFilter x := rfl
/-- Membership in `osEvalMap X x` is `x ∈ U`. -/
@[grind =] theorem mem_osEvalMap_iff {x : X} {U : ClopenBiorthClosed X} :
    U ∈ osEvalMap X x ↔ x ∈ U := Iff.rfl
/-- `osEvalMap X` is an order embedding (`osEvalMap X x ≤ osEvalMap X y ↔ x ≤ y`). -/
@[grind =] theorem osEvalMap_le_iff {x y : X} : osEvalMap X x ≤ osEvalMap X y ↔ x ≤ y :=
  ⟨fun h ↦ Orthospace.le_iff_forall_clopenBiorthClosed.mpr fun U hU hxU ↦
    @h (ClopenBiorthClosed.mk U hU) hxU, fun h ↦ (osEvalMap X).monotone h⟩
variable (X) in
/-- `osEvalMap X` is injective for every orthospace `X`. -/
theorem osEvalMap_injective : Function.Injective (osEvalMap X) :=
  fun _ _ h ↦ le_antisymm (osEvalMap_le_iff.mp h.le) (osEvalMap_le_iff.mp h.ge)
/-- `osEvalMap X` preserves and reflects orthogonality for every orthospace `X`. -/
@[grind =] theorem osEvalMap_orth_iff {x y : X} :
    orth (osEvalMap X x) (osEvalMap X y) ↔ orth x y := by
  refine ⟨(osEvalMap X).orth_of_map_orth, fun hxy ↦ ?_⟩
  obtain ⟨U, hU, hxU, hyO⟩ := Orthospace.exists_clopenBiorthClosed_of_orth hxy
  exact ProperFilter.orth_iff_exists.mpr ⟨ClopenBiorthClosed.mk U hU, hxU, hyO⟩
variable (X) in
/-- `osEvalMap X` is a closed topological embedding for every orthospace `X`. -/
theorem isClosedEmbedding_osEvalMap : Topology.IsClosedEmbedding (osEvalMap X) :=
  (osEvalMap X).continuous.isClosedEmbedding (osEvalMap_injective X)
variable (X) in
/-- `osEvalMap X` is a topological embedding for every orthospace `X`. -/
theorem isEmbedding_osEvalMap : Topology.IsEmbedding (osEvalMap X) :=
  (isClosedEmbedding_osEvalMap X).isEmbedding
/-- Naturality of `osEvalMap` with respect to `φ : OSMap P X`. -/
theorem osEvalMap_naturality (φ : OSMap P X) :
    (ProperFilter.comapOSMap (ClopenBiorthClosed.comap φ)).comp (osEvalMap P) =
      (osEvalMap X).comp φ := by ext p U; rfl

end OSEval

/-! ### Bundled categories `OLCat` and `OSCat`, contravariant functors, and $h$, $g$ -/

/-- Bundled category $\mathsf{OL}$ of ortholattices and ortholattice homomorphisms. -/
structure OLCat : Type (u + 1) where
  /-- Bundle a type equipped with an `Ortholattice` instance as an object of `OLCat`. -/
  of ::
  /-- Underlying carrier type of an object of `OLCat`. -/
  carrier : Type u
  /-- Underlying `Ortholattice` structure on `carrier`. -/
  [str : Ortholattice carrier]

attribute [instance] OLCat.str

namespace OLCat

/-- Coerce an object of `OLCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort OLCat.{u} (Type u) := ⟨OLCat.carrier⟩
attribute [coe] OLCat.carrier
/-- Morphisms in `OLCat`, wrapping `OrtholatticeHom`. -/
@[ext] structure Hom (L M : OLCat.{u}) : Type u where
  /-- Wrap an `OrtholatticeHom` into `OLCat.Hom`. -/
  mk ::
  /-- Underlying `OrtholatticeHom`. -/
  hom' : OrtholatticeHom L M
/-- `LargeCategory` instance on `OLCat`. -/
instance instLargeCategory : LargeCategory.{u} OLCat.{u} where
  Hom := Hom; id L := ⟨OrtholatticeHom.id L⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `OLCat`. -/
instance instConcreteCategory :
    ConcreteCategory OLCat.{u} (fun L M ↦ OrtholatticeHom L M) where
  hom f := f.hom'; ofHom f := ⟨f⟩
/-- Extract the underlying `OrtholatticeHom` from a morphism in `OLCat`. -/
abbrev Hom.hom {L M : OLCat.{u}} (f : L ⟶ M) : OrtholatticeHom L M :=
  ConcreteCategory.hom (C := OLCat.{u}) f
/-- Bundle an `OrtholatticeHom` as a morphism in `OLCat`. -/
abbrev ofHom {L M : Type u} [Ortholattice L] [Ortholattice M] (f : OrtholatticeHom L M) :
    of L ⟶ of M := ConcreteCategory.ofHom (C := OLCat.{u}) (X := of L) (Y := of M) f
/-- Pointwise extensionality for morphisms in `OLCat`. -/
@[ext] theorem ext {L M : OLCat.{u}} {f g : L ⟶ M} (w : ∀ a : L, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
/-- Underlying `OrtholatticeHom` of `𝟙 L`. -/
@[simp] theorem hom_id {L : OLCat.{u}} : Hom.hom (𝟙 L) = OrtholatticeHom.id L := rfl
/-- Underlying `OrtholatticeHom` of `f ≫ g`. -/
@[simp] theorem hom_comp {L M N : OLCat.{u}} (f : L ⟶ M) (g : M ⟶ N) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl
/-- Construct an isomorphism `L ≅ M` in `OLCat` from an `OrtholatticeIso L M`. -/
@[simps] def Iso.mk {L M : OLCat.{u}} (e : OrtholatticeIso L M) : L ≅ M where
  hom := Hom.mk e.toOrtholatticeHom; inv := Hom.mk e.symm.toOrtholatticeHom
  hom_inv_id := ext e.symm_apply_apply; inv_hom_id := ext e.apply_symm_apply
/-- Promote an `OrtholatticeIso L M` on types to `of L ≅ of M` in `OLCat`. -/
def isoOfOrtholatticeIso {L M : Type u} [Ortholattice L] [Ortholattice M]
    (e : OrtholatticeIso L M) : of L ≅ of M := Iso.mk e
/-- Extract an `OrtholatticeIso L M` from a categorical isomorphism `L ≅ M` in `OLCat`. -/
noncomputable def ortholatticeIsoOfIso {L M : OLCat.{u}} (e : L ≅ M) : OrtholatticeIso L M :=
  OrtholatticeIso.ofBijective e.hom.hom'
    ⟨fun a b h ↦ by
        have ha := congrArg (fun k : L ⟶ L ↦ k a) e.hom_inv_id
        have hb := congrArg (fun k : L ⟶ L ↦ k b) e.hom_inv_id
        dsimp at ha hb; rw [← ha, ← hb]; exact congrArg e.inv h,
      fun b ↦ ⟨e.inv b, congrArg (fun k : M ⟶ M ↦ k b) e.inv_hom_id⟩⟩
/-- In `OLCat`, a morphism is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective {L M : OLCat.{u}} (f : L ⟶ M) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨fun a b h ↦ ?_, fun b ↦ ⟨inv f b, by simp⟩⟩,
    fun hbij ↦ (Iso.mk (OrtholatticeIso.ofBijective f.hom' hbij)).isIso_hom⟩
  have ha : (f ≫ inv f) a = a := by simp
  have hb : (f ≫ inv f) b = b := by simp
  rw [← ha, ← hb]; exact congrArg (inv f) h

end OLCat

/-- Bundled category $\mathsf{OS}$ of orthospaces and orthospace morphisms. -/
structure OSCat : Type (u + 1) where
  /-- Bundle a type equipped with an `Orthospace` instance as an object of `OSCat`. -/
  of ::
  /-- Underlying carrier type of an object of `OSCat`. -/
  carrier : Type u
  /-- Underlying `Orthospace` structure on `carrier`. -/
  [str : Orthospace carrier]

attribute [instance] OSCat.str

namespace OSCat

/-- Coerce an object of `OSCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort OSCat.{u} (Type u) := ⟨OSCat.carrier⟩
attribute [coe] OSCat.carrier
/-- Morphisms in `OSCat`, wrapping `OSMap`. -/
@[ext] structure Hom (P X : OSCat.{u}) : Type u where
  /-- Wrap an `OSMap` into `OSCat.Hom`. -/
  mk ::
  /-- Underlying `OSMap`. -/
  hom' : OSMap P X
/-- `LargeCategory` instance on `OSCat`. -/
instance instLargeCategory : LargeCategory.{u} OSCat.{u} where
  Hom := Hom; id X := ⟨OSMap.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `OSCat`. -/
instance instConcreteCategory : ConcreteCategory OSCat.{u} (fun P X ↦ OSMap P X) where
  hom f := f.hom'; ofHom φ := ⟨φ⟩
/-- Extract the underlying `OSMap` from a morphism in `OSCat`. -/
abbrev Hom.hom {P X : OSCat.{u}} (f : P ⟶ X) : OSMap P X :=
  ConcreteCategory.hom (C := OSCat.{u}) f
/-- Bundle an `OSMap` as a morphism in `OSCat`. -/
abbrev ofHom {P X : Type u} [Orthospace P] [Orthospace X] (φ : OSMap P X) : of P ⟶ of X :=
  ConcreteCategory.ofHom (C := OSCat.{u}) (X := of P) (Y := of X) φ
/-- Pointwise extensionality for morphisms in `OSCat`. -/
@[ext] theorem ext {P X : OSCat.{u}} {f g : P ⟶ X} (w : ∀ p : P, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ w
/-- Underlying `OSMap` of `𝟙 X`. -/
@[simp] theorem hom_id {X : OSCat.{u}} : Hom.hom (𝟙 X) = OSMap.id X := rfl
/-- Underlying `OSMap` of `f ≫ g`. -/
@[simp] theorem hom_comp {P X Y : OSCat.{u}} (f : P ⟶ X) (g : X ⟶ Y) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl
/-- Construct an isomorphism `P ≅ X` in `OSCat` from an `OSIso P X`. -/
@[simps] def Iso.mk {P X : OSCat.{u}} (e : OSIso P X) : P ≅ X where
  hom := Hom.mk e.toOSMap; inv := Hom.mk e.invOSMap
  hom_inv_id := ext e.left_inv; inv_hom_id := ext e.right_inv
/-- Promote an `OSIso P X` on types to `of P ≅ of X` in `OSCat`. -/
def isoOfOSIso {P X : Type u} [Orthospace P] [Orthospace X] (e : OSIso P X) : of P ≅ of X :=
  Iso.mk e
/-- Extract an `OSIso P X` from a categorical isomorphism `P ≅ X` in `OSCat`. -/
def osIsoOfIso {P X : OSCat.{u}} (e : P ≅ X) : OSIso P X where
  toOSMap := e.hom.hom'; invOSMap := e.inv.hom'
  left_inv p := congrArg (fun k : P ⟶ P ↦ k p) e.hom_inv_id
  right_inv x := congrArg (fun k : X ⟶ X ↦ k x) e.inv_hom_id
/-- Underlying `Equiv` between carrier types induced by `e : P ≅ X` in `OSCat`. -/
def equivOfIso {P X : OSCat.{u}} (e : P ≅ X) : P ≃ X where
  toFun := e.hom; invFun := e.inv
  left_inv p := congrArg (fun k : P ⟶ P ↦ k p) e.hom_inv_id
  right_inv x := congrArg (fun k : X ⟶ X ↦ k x) e.inv_hom_id
/-- In `OSCat`, `f : P ⟶ X` is an isomorphism iff it is bijective and preserves/reflects `orth`. -/
theorem isIso_iff_bijective_and_orth_iff {P X : OSCat.{u}} (f : P ⟶ X) :
    IsIso f ↔ Function.Bijective f ∧ ∀ p q : P, orth (f p) (f q) ↔ orth p q :=
  ⟨fun _ ↦ ⟨(equivOfIso (asIso f)).bijective, fun _ _ ↦ (osIsoOfIso (asIso f)).map_orth_iff⟩,
    fun ⟨hbij, horth⟩ ↦ (Iso.mk (OSIso.ofBijectiveOrthIff f.hom' hbij horth)).isIso_hom⟩

end OSCat

/-- Contravariant Goldblatt functor $\mathcal{F} : \mathsf{OL} \to \mathsf{OS}^{\mathrm{op}}$. -/
def olToOSOp : OLCat.{u} ⥤ (OSCat.{u})ᵒᵖ where
  obj L := op (OSCat.of (ProperFilter L))
  map f := Quiver.Hom.op (OSCat.Hom.mk (ProperFilter.comapOSMap f.hom') : _ ⟶ _)
  map_id _ := Quiver.Hom.unop_inj (OSCat.ext fun _ ↦ ProperFilter.ext fun _ ↦ Iff.rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (OSCat.ext fun _ ↦ ProperFilter.ext fun _ ↦ Iff.rfl)

/-- Contravariant clopen bi-orthogonal functor $\mathcal{C} : \mathsf{OS}^{\mathrm{op}} \to
\mathsf{OL}$. -/
def osOpToOL : (OSCat.{u})ᵒᵖ ⥤ OLCat.{u} where
  obj X := OLCat.of (ClopenBiorthClosed (X.unop : Type u))
  map φ := OLCat.Hom.mk (ClopenBiorthClosed.comap φ.unop.hom')
  map_id _ := OLCat.ext fun _ ↦ ClopenBiorthClosed.ext fun _ ↦ Iff.rfl
  map_comp _ _ := OLCat.ext fun _ ↦ ClopenBiorthClosed.ext fun _ ↦ Iff.rfl

/-- Goldblatt's unit natural isomorphism $h : 1_{\mathsf{OL}} \cong \mathcal{C}\mathcal{F}$. -/
noncomputable def olUnitIso : 𝟭 OLCat.{u} ≅ olToOSOp.{u} ⋙ osOpToOL.{u} :=
  NatIso.ofComponents (fun L ↦ OLCat.Iso.mk (goldblattClopenIso L))
    (fun _ ↦ OLCat.ext fun _ ↦ ClopenBiorthClosed.ext fun _ ↦ Iff.rfl)

/-- Spatial evaluation counit natural transformation $g^{\mathrm{op}} :
\mathcal{F}\mathcal{C} \longrightarrow 1_{\mathsf{OS}^{\mathrm{op}}}$. -/
def osCounitNatTrans : osOpToOL.{u} ⋙ olToOSOp.{u} ⟶ 𝟭 (OSCat.{u})ᵒᵖ where
  app X := Quiver.Hom.op (OSCat.Hom.mk (osEvalMap (X.unop : Type u)) : _ ⟶ _)
  naturality _ _ φ := by
    apply Quiver.Hom.unop_inj; apply OSCat.Hom.ext; exact osEvalMap_naturality φ.unop.hom'

/-! ### Two-point discrete counterexample showing $g_X$ need not be onto -/

/-- Two-element discrete carrier showing $g_X : X \to \mathcal{F}(\mathcal{C}(X))$ need not be
surjective. -/
structure TwoPointDiscreteOS : Type where
  /-- Construct a point of `TwoPointDiscreteOS` from `Bool`. -/
  ofBool ::
  /-- Underlying `Bool` coordinate. -/
  toBool : Bool
  deriving DecidableEq

namespace TwoPointDiscreteOS

/-- Equivalence between `TwoPointDiscreteOS` and `Bool`. -/
def equivBool : TwoPointDiscreteOS ≃ Bool where
  toFun := toBool; invFun := ofBool; left_inv x := by cases x; rfl
  right_inv _ := rfl
/-- `Fintype` instance on `TwoPointDiscreteOS` of cardinality `2`. -/
instance instFintype : Fintype TwoPointDiscreteOS := Fintype.ofEquiv Bool equivBool.symm
/-- Inequality orthoframe structure on `TwoPointDiscreteOS` (`orth x y ↔ x ≠ y`). -/
instance instOrthoframe : Orthoframe TwoPointDiscreteOS where
  orth x y := x ≠ y; orth_irrefl _ h := h rfl; orth_symm h := h.symm
/-- Definitional characterization of `orth` on `TwoPointDiscreteOS`. -/
@[simp, grind =] theorem orth_iff {x y : TwoPointDiscreteOS} : orth x y ↔ x ≠ y := Iff.rfl
/-- Discrete equality partial order on `TwoPointDiscreteOS` (`x ≤ y ↔ x = y`). -/
instance instPartialOrder : PartialOrder TwoPointDiscreteOS where
  le x y := x = y; le_refl _ := rfl; le_trans _ _ _ := Eq.trans; le_antisymm _ _ h _ := h
/-- Definitional characterization of `≤` on `TwoPointDiscreteOS`. -/
@[simp, grind =] theorem le_iff {x y : TwoPointDiscreteOS} : x ≤ y ↔ x = y := Iff.rfl
/-- Discrete topology on `TwoPointDiscreteOS`. -/
instance instTopologicalSpace : TopologicalSpace TwoPointDiscreteOS := ⊥
/-- `DiscreteTopology` instance on `TwoPointDiscreteOS`. -/
instance instDiscreteTopology : DiscreteTopology TwoPointDiscreteOS := ⟨rfl⟩
/-- On `TwoPointDiscreteOS`, `orthSet U` equals the set-theoretic complement `Uᶜ`. -/
@[simp] theorem orthSet_eq_compl (U : Set TwoPointDiscreteOS) : orthSet U = Uᶜ := by
  ext y; simp only [mem_orthSet_iff, orth_iff, Set.mem_compl_iff]
  exact ⟨fun h hy ↦ h y hy rfl, fun hy _ hx hxy ↦ hy (hxy ▸ hx)⟩
/-- Every subset of `TwoPointDiscreteOS` is bi-orthogonally closed. -/
theorem isBiorthClosed_all (U : Set TwoPointDiscreteOS) : IsBiorthClosed U := by
  rw [isBiorthClosed_iff, biorthSet_def, orthSet_eq_compl, orthSet_eq_compl, compl_compl]
/-- Every subset of `TwoPointDiscreteOS` is clopen and bi-orthogonally closed. -/
theorem isClopenBiorthClosed_all (U : Set TwoPointDiscreteOS) : IsClopenBiorthClosed U :=
  ⟨isClopen_discrete U, isBiorthClosed_all U⟩
/-- `Orthospace` instance on `TwoPointDiscreteOS`. -/
instance instOrthospace : Orthospace TwoPointDiscreteOS where
  __ := instOrthoframe; __ := instPartialOrder; __ := instTopologicalSpace
  compactSpace := Finite.compactSpace
  exists_clopenBiorthClosed_of_not_le {x _} hnle :=
    ⟨{x}, isClopenBiorthClosed_all {x}, rfl, fun h ↦ hnle h.symm⟩
  orth_of_le {_ _ _} hxz hxy := hxy ▸ hxz
  isClopenBiorthClosed_orthSet _ := isClopenBiorthClosed_all _
  exists_clopenBiorthClosed_of_orth {x _} hxy :=
    ⟨{x}, isClopenBiorthClosed_all {x}, rfl, by rw [orthSet_eq_compl]; exact Ne.symm hxy⟩
/-- Equivalence between `ClopenBiorthClosed TwoPointDiscreteOS` and `Set TwoPointDiscreteOS`. -/
def clopenEquivSet : ClopenBiorthClosed TwoPointDiscreteOS ≃ Set TwoPointDiscreteOS where
  toFun U := (U : Set TwoPointDiscreteOS)
  invFun U := ClopenBiorthClosed.mk U (isClopenBiorthClosed_all U)
  left_inv _ := rfl; right_inv _ := rfl
/-- `Fintype` instance on `ClopenBiorthClosed TwoPointDiscreteOS`. -/
noncomputable instance instFintypeClopenBiorthClosed :
    Fintype (ClopenBiorthClosed TwoPointDiscreteOS) := by
  classical exact Fintype.ofEquiv (Set TwoPointDiscreteOS) clopenEquivSet.symm

end TwoPointDiscreteOS

/-- `TwoPointDiscreteOS` has cardinality `2`. -/
theorem card_twoPointDiscreteOS : Fintype.card TwoPointDiscreteOS = 2 := by
  rw [Fintype.card_congr TwoPointDiscreteOS.equivBool]; rfl
/-- $\mathcal{C}(\mathrm{TwoPointDiscreteOS})$ has cardinality `4`. -/
theorem card_clopenBiorthClosed_twoPointDiscreteOS :
    Fintype.card (ClopenBiorthClosed TwoPointDiscreteOS) = 4 := by
  classical
  rw [Fintype.card_congr TwoPointDiscreteOS.clopenEquivSet, Fintype.card_set,
    card_twoPointDiscreteOS]; rfl

/-- On any finite ortholattice `L`, proper filters are in bijection with nonzero elements. -/
noncomputable def properFilterEquivNeBotOfFintype (L : Type*) [Ortholattice L] [Fintype L] :
    ProperFilter L ≃ {a : L // a ≠ ⊥} := by
  classical
  refine
    { toFun := fun F ↦ ⟨(Finset.univ.filter (fun b : L ↦ b ∈ F)).inf id,
        F.ne_bot_of_mem (finset_inf_mem_properFilter F _ id fun b hb ↦ (Finset.mem_filter.mp hb).2)⟩
      invFun := fun a ↦ ProperFilter.principal a.2
      left_inv := fun F ↦ ProperFilter.ext fun b ↦ ?_
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| le_antisymm ?_ ?_ }
  · rw [ProperFilter.mem_principal_iff]
    exact ⟨fun hb ↦ F.mem_of_le hb
        (finset_inf_mem_properFilter F _ id fun c hc ↦ (Finset.mem_filter.mp hc).2),
      fun hbF ↦ Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbF⟩)⟩
  · exact Finset.inf_le (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ProperFilter.mem_principal_self ha⟩)
  · exact Finset.le_inf fun b hb ↦
      (ProperFilter.mem_principal_iff ha).mp (Finset.mem_filter.mp hb).2
/-- `Fintype` instance on $\mathcal{F}(\mathcal{C}(\mathrm{TwoPointDiscreteOS}))$. -/
noncomputable instance instFintypeProperFilterClopenTwoPointDiscreteOS :
    Fintype (ProperFilter (ClopenBiorthClosed TwoPointDiscreteOS)) := by
  classical
  exact Fintype.ofEquiv {U : ClopenBiorthClosed TwoPointDiscreteOS // U ≠ ⊥}
    (properFilterEquivNeBotOfFintype (ClopenBiorthClosed TwoPointDiscreteOS)).symm
/-- $\mathcal{F}(\mathcal{C}(\mathrm{TwoPointDiscreteOS}))$ has cardinality `3`. -/
theorem card_properFilter_clopenBiorthClosed_twoPointDiscreteOS :
    Fintype.card (ProperFilter (ClopenBiorthClosed TwoPointDiscreteOS)) = 3 := by
  classical
  let L := ClopenBiorthClosed TwoPointDiscreteOS
  let eErase : {a : L // a ≠ ⊥} ≃ {a : L // a ∈ (Finset.univ.erase (⊥ : L) : Finset L)} :=
    { toFun := fun a ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩⟩
      invFun := fun a ↦ ⟨a.1, (Finset.mem_erase.mp a.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (properFilterEquivNeBotOfFintype L), Fintype.card_congr eErase,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ (⊥ : L)), Finset.card_univ,
    card_clopenBiorthClosed_twoPointDiscreteOS]
/-- `osEvalMap TwoPointDiscreteOS` is not surjective ($2 < 3$). -/
theorem not_surjective_osEvalMap_twoPointDiscreteOS :
    ¬ Function.Surjective (osEvalMap TwoPointDiscreteOS) := fun hsurj ↦ by
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [card_twoPointDiscreteOS, card_properFilter_clopenBiorthClosed_twoPointDiscreteOS] at hle
  omega
/-- `TwoPointDiscreteOS` is not isomorphic in `OSCat` to
$\mathcal{F}(\mathcal{C}(\mathrm{TwoPointDiscreteOS}))$. -/
instance instIsEmptyIsoTwoPointDiscreteOS :
    IsEmpty (OSCat.of TwoPointDiscreteOS ≅
      OSCat.of (ProperFilter (ClopenBiorthClosed TwoPointDiscreteOS))) := ⟨fun e ↦ by
  have hcard : Fintype.card TwoPointDiscreteOS =
      Fintype.card (ProperFilter (ClopenBiorthClosed TwoPointDiscreteOS)) :=
    Fintype.card_congr (OSCat.equivOfIso e)
  rw [card_twoPointDiscreteOS, card_properFilter_clopenBiorthClosed_twoPointDiscreteOS] at hcard
  omega⟩

/-! ### Ortho-sobriety, dual adjunction $\mathcal{F} \dashv \mathcal{C}$, and $\mathsf{OSOS}$ -/

/-- An orthospace `X` is ortho-sober if every proper filter `F` of $\mathcal{C}(X)$ is equal to
$\{U \in \mathcal{C}(X) \mid x \in U\}$ for some $x \in X$. -/
def IsOrthoSober (X : Type*) [Orthospace X] : Prop :=
  ∀ F : ProperFilter (ClopenBiorthClosed X), ∃ x : X, ∀ U : ClopenBiorthClosed X, U ∈ F ↔ x ∈ U
/-- Definitional formula for `IsOrthoSober`. -/
theorem isOrthoSober_def (X : Type*) [Orthospace X] :
    IsOrthoSober X = (∀ F : ProperFilter (ClopenBiorthClosed X),
      ∃ x : X, ∀ U : ClopenBiorthClosed X, U ∈ F ↔ x ∈ U) := rfl
/-- Unfolding characterization of `IsOrthoSober X`. -/
@[simp, grind =] theorem isOrthoSober_iff {X : Type*} [Orthospace X] :
    IsOrthoSober X ↔ ∀ F : ProperFilter (ClopenBiorthClosed X),
      ∃ x : X, ∀ U : ClopenBiorthClosed X, U ∈ F ↔ x ∈ U := Iff.rfl
/-- An orthospace `X` is ortho-sober if and only if `osEvalMap X` is surjective. -/
theorem isOrthoSober_iff_surjective_osEvalMap {X : Type*} [Orthospace X] :
    IsOrthoSober X ↔ Function.Surjective (osEvalMap X) := by
  rw [isOrthoSober_iff, Function.Surjective]
  refine forall_congr' fun F ↦ exists_congr fun x ↦ ?_
  rw [ProperFilter.ext_iff]; exact forall_congr' fun _ ↦ iff_comm
/-- An orthospace `X` is ortho-sober if and only if `osEvalMap X` is bijective. -/
theorem isOrthoSober_iff_bijective_osEvalMap {X : Type*} [Orthospace X] :
    IsOrthoSober X ↔ Function.Bijective (osEvalMap X) :=
  isOrthoSober_iff_surjective_osEvalMap.trans ⟨fun h ↦ ⟨osEvalMap_injective X, h⟩, fun h ↦ h.2⟩
/-- Upgrade `osEvalMap X` to $g_X : X \cong \mathcal{F}(\mathcal{C}(X))$ when `IsOrthoSober X`. -/
noncomputable def osEvalIsoOfOrthoSober {X : Type*} [Orthospace X] (h : IsOrthoSober X) :
    OSIso X (ProperFilter (ClopenBiorthClosed X)) :=
  OSIso.ofBijectiveOrthIff (osEvalMap X)
    (isOrthoSober_iff_bijective_osEvalMap.mp h) (fun _ _ ↦ osEvalMap_orth_iff)
/-- Underlying forward `OSMap` of `osEvalIsoOfOrthoSober h` is `osEvalMap X`. -/
@[simp] theorem toOSMap_osEvalIsoOfOrthoSober {X : Type*} [Orthospace X] (h : IsOrthoSober X) :
    (osEvalIsoOfOrthoSober h).toOSMap = osEvalMap X := rfl
/-- `X` is ortho-sober iff `OSCat.ofHom (osEvalMap X)` is an isomorphism in `OSCat`. -/
theorem isOrthoSober_iff_isIso_osEvalMap {X : Type u} [Orthospace X] :
    IsOrthoSober X ↔ IsIso (OSCat.ofHom (osEvalMap X)) := by
  rw [OSCat.isIso_iff_bijective_and_orth_iff]
  change IsOrthoSober X ↔
    Function.Bijective (osEvalMap X) ∧ ∀ p q : X, orth (osEvalMap X p) (osEvalMap X q) ↔ orth p q
  rw [← isOrthoSober_iff_bijective_osEvalMap]
  exact ⟨fun h ↦ ⟨h, fun _ _ ↦ osEvalMap_orth_iff⟩, fun h ↦ h.1⟩
/-- Every Goldblatt orthospace $\mathcal{F}(L)$ (`ProperFilter L`) is ortho-sober. -/
theorem ProperFilter.isOrthoSober (L : Type*) [Ortholattice L] :
    IsOrthoSober (ProperFilter L) := fun F ↦
  ⟨ProperFilter.comap (goldblattClopenHom L) F, fun U ↦ by
    obtain ⟨_, rfl⟩ := (goldblattClopenHom_bijective L).2 U; rfl⟩
/-- `TwoPointDiscreteOS` is not ortho-sober. -/
theorem not_isOrthoSober_twoPointDiscreteOS : ¬ IsOrthoSober TwoPointDiscreteOS :=
  mt isOrthoSober_iff_surjective_osEvalMap.mp not_surjective_osEvalMap_twoPointDiscreteOS

section AdjunctionHomSet

variable {L' L X' X : Type*} [Ortholattice L'] [Ortholattice L] [Orthospace X'] [Orthospace X]

/-- Right-transpose $f^-(x) = \{a \in L \mid x \in f(a)\} = (\mathcal{F}(f) \circ g_X)(x)$. -/
def olOSHomMinus (f : OrtholatticeHom L (ClopenBiorthClosed X)) : OSMap X (ProperFilter L) :=
  (ProperFilter.comapOSMap f).comp (osEvalMap X)
/-- Membership formula $a \in f^-(x) \iff x \in f(a)$. -/
@[simp, grind =] theorem mem_olOSHomMinus_iff {f : OrtholatticeHom L (ClopenBiorthClosed X)}
    {x : X} {a : L} : a ∈ olOSHomMinus f x ↔ x ∈ f a := Iff.rfl
/-- Factorization identity $f^- = \mathcal{F}(f) \circ g_X$. -/
theorem olOSHomMinus_eq_comp (f : OrtholatticeHom L (ClopenBiorthClosed X)) :
    olOSHomMinus f = (ProperFilter.comapOSMap f).comp (osEvalMap X) := rfl
/-- Left-transpose $\phi^+(a) = \{x \in X \mid a \in \phi(x)\}$, equal to $\mathcal{C}(\phi) \circ
h_L$. -/
def olOSHomPlus (φ : OSMap X (ProperFilter L)) : OrtholatticeHom L (ClopenBiorthClosed X) :=
  (ClopenBiorthClosed.comap φ).comp (goldblattClopenHom L)
/-- Membership formula $x \in \phi^+(a) \iff a \in \phi(x)$. -/
@[simp, grind =] theorem mem_olOSHomPlus_iff {φ : OSMap X (ProperFilter L)} {a : L} {x : X} :
    x ∈ olOSHomPlus φ a ↔ a ∈ φ x := Iff.rfl
/-- Underlying set of `olOSHomPlus φ a` is `{x : X | a ∈ φ x}`. -/
@[simp, grind =] theorem coe_olOSHomPlus (φ : OSMap X (ProperFilter L)) (a : L) :
    ((olOSHomPlus φ a : ClopenBiorthClosed X) : Set X) = {x : X | a ∈ φ x} := rfl
/-- Factorization identity $\phi^+ = \mathcal{C}(\phi) \circ h_L$. -/
theorem olOSHomPlus_eq_comp (φ : OSMap X (ProperFilter L)) :
    olOSHomPlus φ = (ClopenBiorthClosed.comap φ).comp (goldblattClopenHom L) := rfl
/-- Mutual inverse law $(f^-)^+ = f$. -/
@[simp] theorem olOSHomPlus_olOSHomMinus (f : OrtholatticeHom L (ClopenBiorthClosed X)) :
    olOSHomPlus (olOSHomMinus f) = f := by ext a x; rfl
/-- Mutual inverse law $(\phi^+)^- = \phi$. -/
@[simp] theorem olOSHomMinus_olOSHomPlus (φ : OSMap X (ProperFilter L)) :
    olOSHomMinus (olOSHomPlus φ) = φ := by ext x a; rfl
/-- Naturality $(\alpha \circ \psi)^+ = \mathcal{C}(\psi) \circ \alpha^+$ in `X`. -/
theorem olOSHomPlus_comp_osMap (ψ : OSMap X' X) (α : OSMap X (ProperFilter L)) :
    olOSHomPlus (α.comp ψ) = (ClopenBiorthClosed.comap ψ).comp (olOSHomPlus α) := by ext a x'; rfl
/-- Naturality $(\mathcal{F}(f) \circ \alpha)^+ = \alpha^+ \circ f$ in `L`. -/
theorem olOSHomPlus_comapOSMap_comp (f : OrtholatticeHom L' L) (α : OSMap X (ProperFilter L)) :
    olOSHomPlus ((ProperFilter.comapOSMap f).comp α) = (olOSHomPlus α).comp f := by ext b x; rfl
variable (L X) in
/-- Hom-set bijection $\mathrm{Hom}_{\mathsf{OL}}(L, \mathcal{C}(X)) \simeq
\mathrm{Hom}_{\mathsf{OS}}(X, \mathcal{F}(L))$ given by $(\,\cdot\,)^-$ and $(\,\cdot\,)^+$. -/
def olOSHomEquiv : OrtholatticeHom L (ClopenBiorthClosed X) ≃ OSMap X (ProperFilter L) where
  toFun := olOSHomMinus; invFun := olOSHomPlus
  left_inv := olOSHomPlus_olOSHomMinus; right_inv := olOSHomMinus_olOSHomPlus
/-- Forward evaluation of `olOSHomEquiv` is `olOSHomMinus`. -/
@[simp, grind =] theorem olOSHomEquiv_apply (f : OrtholatticeHom L (ClopenBiorthClosed X)) :
    olOSHomEquiv L X f = olOSHomMinus f := rfl
/-- Inverse evaluation of `olOSHomEquiv` is `olOSHomPlus`. -/
@[simp, grind =] theorem olOSHomEquiv_symm_apply (φ : OSMap X (ProperFilter L)) :
    (olOSHomEquiv L X).symm φ = olOSHomPlus φ := rfl

end AdjunctionHomSet

/-- Categorical adjunction $\mathcal{F} \dashv \mathcal{C}$ between `OLCat` and `(OSCat)ᵒᵖ`. -/
noncomputable def olOSAdjunction : olToOSOp.{u} ⊣ osOpToOL.{u} :=
  Adjunction.mk'
    { homEquiv := fun _ _ ↦
        { toFun := fun φ ↦ OLCat.Hom.mk (olOSHomPlus φ.unop.hom')
          invFun := fun f ↦ Quiver.Hom.op (OSCat.Hom.mk (olOSHomMinus f.hom') : _ ⟶ _)
          left_inv := fun φ ↦ by
            apply Quiver.Hom.unop_inj; apply OSCat.Hom.ext
            exact olOSHomMinus_olOSHomPlus φ.unop.hom'
          right_inv := fun f ↦ by apply OLCat.Hom.ext; exact olOSHomPlus_olOSHomMinus f.hom' }
      unit := olUnitIso.{u}.hom, counit := osCounitNatTrans.{u}
      homEquiv_unit := fun {_ _ _} ↦ by apply OLCat.Hom.ext; rfl
      homEquiv_counit := fun {_ _ _} ↦ by apply Quiver.Hom.unop_inj; apply OSCat.Hom.ext; rfl }

/-- Object property on `OSCat` selecting ortho-sober orthospaces. -/
def osOrthoSoberProp : ObjectProperty OSCat.{u} := fun X ↦ IsOrthoSober X
/-- Full subcategory $\mathsf{OSOS}$ of `OSCat` consisting of ortho-sober orthospaces. -/
abbrev OSOSCat : Type (u + 1) := osOrthoSoberProp.{u}.FullSubcategory
/-- Contravariant functor $\mathcal{F} : \mathsf{OL} \to \mathsf{OSOS}^{\mathrm{op}}$. -/
def olToOSOSOp : OLCat.{u} ⥤ (OSOSCat.{u})ᵒᵖ where
  obj L := op ⟨OSCat.of (ProperFilter L), ProperFilter.isOrthoSober L⟩
  map f := Quiver.Hom.op (ObjectProperty.homMk (OSCat.Hom.mk (ProperFilter.comapOSMap f.hom')))
  map_id _ := by
    apply Quiver.Hom.unop_inj; apply osOrthoSoberProp.hom_ext; apply OSCat.Hom.ext
    exact ProperFilter.comapOSMap_id _
  map_comp f g := by
    apply Quiver.Hom.unop_inj; apply osOrthoSoberProp.hom_ext; apply OSCat.Hom.ext
    exact ProperFilter.comapOSMap_comp g.hom' f.hom'
/-- Contravariant functor $\mathcal{C} : \mathsf{OSOS}^{\mathrm{op}} \to \mathsf{OL}$. -/
def ososOpToOL : (OSOSCat.{u})ᵒᵖ ⥤ OLCat.{u} where
  obj X := OLCat.of (ClopenBiorthClosed (X.unop.obj : Type u))
  map φ := OLCat.Hom.mk (ClopenBiorthClosed.comap φ.unop.hom.hom')
  map_id _ := by apply OLCat.Hom.ext; exact ClopenBiorthClosed.comap_id _
  map_comp φ ψ := by
    apply OLCat.Hom.ext; exact ClopenBiorthClosed.comap_comp φ.unop.hom.hom' ψ.unop.hom.hom'
/-- Counit natural isomorphism $g^{\mathrm{op}} : \mathcal{F}\mathcal{C} \cong
1_{\mathsf{OSOS}^{\mathrm{op}}}$ on ortho-sober orthospaces. -/
noncomputable def ososCounitIso : ososOpToOL.{u} ⋙ olToOSOSOp.{u} ≅ 𝟭 (OSOSCat.{u})ᵒᵖ :=
  NatIso.ofComponents
    (fun X ↦ (osOrthoSoberProp.isoMk (OSCat.Iso.mk (osEvalIsoOfOrthoSober X.unop.property))).op)
    (fun φ ↦ by
      apply Quiver.Hom.unop_inj; apply osOrthoSoberProp.hom_ext; apply OSCat.Hom.ext
      exact osEvalMap_naturality φ.unop.hom.hom')
/-- Dual equivalence between $\mathsf{OL}$ and $\mathsf{OSOS}^{\mathrm{op}}$. -/
noncomputable def olEquivOSOSOp : OLCat.{u} ≌ (OSOSCat.{u})ᵒᵖ where
  functor := olToOSOSOp.{u}; inverse := ososOpToOL.{u}
  unitIso := NatIso.ofComponents (fun L ↦ OLCat.Iso.mk (goldblattClopenIso L))
    (fun _ ↦ by apply OLCat.Hom.ext; ext a; rfl)
  counitIso := ososCounitIso.{u}
  functor_unitIso_comp _ := by
    apply Quiver.Hom.unop_inj; apply osOrthoSoberProp.hom_ext; apply OSCat.Hom.ext
    ext x; rfl
/-- Dual equivalence $(\mathsf{OL})^{\mathrm{op}} \simeq \mathsf{OSOS}$. -/
noncomputable def olOpEquivOSOS : (OLCat.{u})ᵒᵖ ≌ OSOSCat.{u} := olEquivOSOSOp.{u}.leftOp

end Papers.arxiv_2406_06917
