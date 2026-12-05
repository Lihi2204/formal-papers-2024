module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.Compactness.StablyCompact.Defs
public import PaperLib.Topology.Compactness.StablyCompact.Lifting
public import PaperLib.Topology.Compactness.StablyCompact.Steenrod
public import PaperLib.Topology.Compactness.StablyCompact.WeaklyHausdorff
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Projective Classes, $\omega$-Projective Classes, EP-Systems, and Identity-Bonding Limits

This module formalizes Sections 1 and 2 together with the identity-bonding projective limit
construction from Jean Goubault-Larrecq, *"A Few Projective Classes of (Non-Hausdorff)
Topological Spaces"*, `arXiv:2404.18614v2`.

## Main declarations

- `Papers.arxiv_2404_18614.HasCountableCofinal`,
  `Papers.arxiv_2404_18614.exists_monotone_cofinal_nat`: preorders admitting a countable cofinal
  subset and existence of monotone cofinal sequences $\mathbb{N} \to I$ on nonempty directed
  preorders.
- `Papers.arxiv_2404_18614.IsProjectiveClass`,
  `Papers.arxiv_2404_18614.IsOmegaProjectiveClass`,
  `Papers.arxiv_2404_18614.isProjectiveClass_iff_partialOrder`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_iff_partialOrder`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_iff_nat`: categorical projective and
  $\omega$-projective classes of topological spaces, poset-indexing equivalence, and sequential
  reduction to $\mathbb{N}^{\mathrm{op}}$.
- `Papers.arxiv_2404_18614.projectiveSystemFunctor`,
  `Papers.arxiv_2404_18614.projectiveSystemCone`,
  `Papers.arxiv_2404_18614.isLimitProjectiveSystemCone`,
  `Papers.arxiv_2404_18614.isProjectiveClass_iff_directedInverseLimit`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_iff_directedInverseLimit`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_of_small_index`,
  `Papers.arxiv_2404_18614.nonempty_directedInverseLimit_of_surjective_of_hasCountableCofinal`:
  categorical-to-concrete inverse limit bridges, small-index refutation principles, and
  nonemptiness of $\omega$-projective limits with surjective bonding maps.
- `Papers.arxiv_2404_18614.steenrod_open_neighborhood_descent`,
  `Papers.arxiv_2404_18614.steenrod_open_neighborhood_descent_of_isLimit`,
  `Papers.arxiv_2404_18614.IsEpPair`, `Papers.arxiv_2404_18614.IsEpProjection`,
  `Papers.arxiv_2404_18614.TopEpCat`, `Papers.arxiv_2404_18614.TopEpCat.Hom`,
  `Papers.arxiv_2404_18614.TopEpCat.projFunctor`,
  `Papers.arxiv_2404_18614.TopEpCat.embFunctor`,
  `Papers.arxiv_2404_18614.IsProjectionSystem`, `Papers.arxiv_2404_18614.IsEpSystem`,
  `Papers.arxiv_2404_18614.isEpSystem_iff_exists_topEpCat`,
  `Papers.arxiv_2404_18614.isEpSystem_iff_isProjectionSystem_of_t0`,
  `Papers.arxiv_2404_18614.IsProjectionInverseSystem`,
  `Papers.arxiv_2404_18614.IsEpInverseSystem`,
  `Papers.arxiv_2404_18614.isEpInverseSystem_iff_isProjectionInverseSystem_of_t0`:
  open-neighborhood descent on compact sober projective limits, embedding-projection pairs with
  $T_0$ uniqueness, the category `TopEpCat` of topological spaces and ep-pairs, projection systems,
  functorial ep-systems, and their $T_0$ equivalence.
- `Papers.arxiv_2404_18614.idBondingDiagram`, `Papers.arxiv_2404_18614.idBondingCone`,
  `Papers.arxiv_2404_18614.isLimitIdBondingCone`,
  `Papers.arxiv_2404_18614.homeomorphIdBondingDirectedInverseLimit`: projective limits of
  identity-bonding diagrams as directed suprema of topologies (`⨅ i, τ i`).

## Source correspondence

Formalizes `projlim.tex` (`arXiv:2404.18614v2`):

- `\label{sec:intro}` & `\label{sec:preliminaries}`:
  `Papers.arxiv_2404_18614.HasCountableCofinal`,
  `Papers.arxiv_2404_18614.exists_monotone_cofinal_nat`,
  `Papers.arxiv_2404_18614.IsProjectiveClass`,
  `Papers.arxiv_2404_18614.IsOmegaProjectiveClass`,
  `Papers.arxiv_2404_18614.isProjectiveClass_iff_partialOrder`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_iff_partialOrder`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_iff_nat`,
  `Papers.arxiv_2404_18614.projectiveSystemFunctor`,
  `Papers.arxiv_2404_18614.projectiveSystemCone`,
  `Papers.arxiv_2404_18614.isLimitProjectiveSystemCone`,
  `Papers.arxiv_2404_18614.isProjectiveClass_iff_directedInverseLimit`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_iff_directedInverseLimit`,
  `Papers.arxiv_2404_18614.nonempty_directedInverseLimit_of_surjective_of_hasCountableCofinal`,
  `Papers.arxiv_2404_18614.IsEpPair`, `Papers.arxiv_2404_18614.IsEpProjection`,
  `Papers.arxiv_2404_18614.TopEpCat`, `Papers.arxiv_2404_18614.TopEpCat.Hom`,
  `Papers.arxiv_2404_18614.TopEpCat.projFunctor`,
  `Papers.arxiv_2404_18614.TopEpCat.embFunctor`,
  `Papers.arxiv_2404_18614.IsProjectionSystem`, `Papers.arxiv_2404_18614.IsEpSystem`,
  `Papers.arxiv_2404_18614.isEpSystem_iff_exists_topEpCat`,
  `Papers.arxiv_2404_18614.isEpSystem_iff_isProjectionSystem_of_t0`,
  `Papers.arxiv_2404_18614.IsProjectionInverseSystem`,
  `Papers.arxiv_2404_18614.IsEpInverseSystem`,
  `Papers.arxiv_2404_18614.isEpInverseSystem_iff_isProjectionInverseSystem_of_t0`.
- `\label{lemma:steenrod:open}`:
  `Papers.arxiv_2404_18614.steenrod_open_neighborhood_descent`,
  `Papers.arxiv_2404_18614.steenrod_open_neighborhood_descent_of_isLimit`.
- `\label{rem:id:bond}`:
  `Papers.arxiv_2404_18614.idBondingDiagram`,
  `Papers.arxiv_2404_18614.idBondingCone`,
  `Papers.arxiv_2404_18614.isLimitIdBondingCone`,
  `Papers.arxiv_2404_18614.homeomorphIdBondingDirectedInverseLimit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology

universe w v u

/-! ### 1. Countable Cofinality, Projective Systems, and ($\omega$-)Projective Classes -/

section CountableCofinal

/-- A preordered (or `LE`-equipped) index type $I$ has a countable cofinal subset if there exists a
countable subset $S \subseteq I$ with `IsCofinal S`. -/
def HasCountableCofinal (I : Type*) [LE I] : Prop := ∃ S : Set I, S.Countable ∧ IsCofinal S

/-- Definitional unfolding of `HasCountableCofinal`. -/
theorem hasCountableCofinal_def (I : Type*) [LE I] :
    HasCountableCofinal I = (∃ S : Set I, S.Countable ∧ IsCofinal S) := rfl

@[simp, grind =] theorem hasCountableCofinal_iff {I : Type*} [LE I] :
    HasCountableCofinal I ↔ ∃ S : Set I, S.Countable ∧ IsCofinal S := Iff.rfl

/-- Every countable preorder admits `Set.univ` as a countable cofinal subset. -/
theorem HasCountableCofinal.of_countable (I : Type*) [Preorder I] [Countable I] :
    HasCountableCofinal I :=
  ⟨Set.univ, Set.countable_univ, fun i ↦ ⟨i, Set.mem_univ i, le_rfl⟩⟩

private noncomputable def monotoneCofinalSeqAux {I : Type*} [Preorder I] [IsDirectedOrder I]
    (f : ℕ → I) : ℕ → I
  | 0 => f 0
  | n + 1 => (exists_ge_ge (monotoneCofinalSeqAux f n) (f (n + 1))).choose

private lemma monotoneCofinalSeqAux_mono {I : Type*} [Preorder I] [IsDirectedOrder I]
    (f : ℕ → I) : Monotone (monotoneCofinalSeqAux f) :=
  monotone_nat_of_le_succ fun n ↦
    (exists_ge_ge (monotoneCofinalSeqAux f n) (f (n + 1))).choose_spec.1

private lemma le_monotoneCofinalSeqAux {I : Type*} [Preorder I] [IsDirectedOrder I]
    (f : ℕ → I) (n : ℕ) : f n ≤ monotoneCofinalSeqAux f n := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact (exists_ge_ge (monotoneCofinalSeqAux f k) (f (k + 1))).choose_spec.2

/-- A nonempty directed preorder $I$ admits a countable cofinal subset if and only if it admits a
monotone cofinal sequence $g \colon \mathbb{N} \to I$. -/
theorem exists_monotone_cofinal_nat {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    HasCountableCofinal I ↔ ∃ g : ℕ → I, Monotone g ∧ IsCofinal (Set.range g) := by
  refine ⟨fun ⟨S, hS_count, hS_cof⟩ ↦ ?_,
    fun ⟨g, _, hg_cof⟩ ↦ ⟨Set.range g, countable_range g, hg_cof⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨s₀, hs₀, _⟩ := hS_cof i₀
  obtain ⟨f, rfl⟩ := hS_count.exists_eq_range ⟨s₀, hs₀⟩
  refine ⟨monotoneCofinalSeqAux f, monotoneCofinalSeqAux_mono f, fun i ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hin⟩ := hS_cof i
  exact ⟨monotoneCofinalSeqAux f n, ⟨n, rfl⟩, hin.trans (le_monotoneCofinalSeqAux f n)⟩

end CountableCofinal

section ProjectiveClassDefs

/-- Characterization of `ObjectProperty.IsClosedUnderLimitsOfShape` in terms of all limit cones. -/
lemma isClosedUnderLimitsOfShape_iff_forall_isLimit {C : Type*} [Category* C]
    (P : ObjectProperty C) (J : Type*) [Category* J] :
    P.IsClosedUnderLimitsOfShape J ↔
      ∀ (F : J ⥤ C) (c : Cone F), IsLimit c → (∀ j : J, P (F.obj j)) → P c.pt :=
  ⟨fun _ _ _ hc hF ↦ P.prop_of_isLimit hc hF,
    fun h ↦ ⟨fun X ⟨pres⟩ ↦ h pres.diag (Cone.mk X pres.π) pres.isLimit pres.prop_diag_obj⟩⟩

private noncomputable def preorderEquivAntisymmetrization (I : Type v) [Preorder I] :
    I ≌ Antisymmetrization I (· ≤ ·) where
  functor := Monotone.functor (f := toAntisymmetrization (· ≤ ·)) fun _ _ h ↦ h
  inverse := Monotone.functor (f := ofAntisymmetrization (· ≤ ·)) fun a b h ↦ by
    rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) a,
      ← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) b] at h
    exact h
  unitIso := NatIso.ofComponents fun i ↦
    have h : AntisymmRel (· ≤ ·)
        (ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) i)) i :=
      (toAntisymmetrization_eq (· ≤ ·) _ _).mp (toAntisymmetrization_ofAntisymmetrization _ _)
    { hom := homOfLE h.2, inv := homOfLE h.1 }
  counitIso :=
    NatIso.ofComponents fun a ↦ eqToIso (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) a)

private instance instIsDirectedOrderAntisymmetrization (I : Type v) [Preorder I]
    [IsDirectedOrder I] : IsDirectedOrder (Antisymmetrization I (· ≤ ·)) where
  directed a b := by
    induction a using Antisymmetrization.ind with | _ x =>
    induction b using Antisymmetrization.ind with | _ y =>
    obtain ⟨z, hxz, hyz⟩ := exists_ge_ge x y
    exact ⟨toAntisymmetrization (· ≤ ·) z, hxz, hyz⟩

private lemma hasCountableCofinal_antisymmetrization {I : Type v} [Preorder I]
    (hI : HasCountableCofinal I) : HasCountableCofinal (Antisymmetrization I (· ≤ ·)) := by
  obtain ⟨S, hS_count, hS_cof⟩ := hI
  refine ⟨toAntisymmetrization (· ≤ ·) '' S, hS_count.image _, fun a ↦ ?_⟩
  induction a using Antisymmetrization.ind with | _ x =>
  obtain ⟨y, hyS, hxy⟩ := hS_cof x
  exact ⟨toAntisymmetrization (· ≤ ·) y, mem_image_of_mem _ hyS, hxy⟩

/-- A property `P` of objects in `TopCat.{u}` is a *projective class* if it is closed under all
projective limits indexed by `Iᵒᵖ` for nonempty directed preordered sets `I : Type u`. -/
def IsProjectiveClass (P : ObjectProperty TopCat.{u}) : Prop :=
  ∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I], P.IsClosedUnderLimitsOfShape Iᵒᵖ

/-- Definitional unfolding of `IsProjectiveClass`. -/
theorem isProjectiveClass_def (P : ObjectProperty TopCat.{u}) :
    IsProjectiveClass P = (∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I],
      P.IsClosedUnderLimitsOfShape Iᵒᵖ) := rfl

/-- Limit-cone characterization of `IsProjectiveClass`. -/
theorem isProjectiveClass_iff {P : ObjectProperty TopCat.{u}} :
    IsProjectiveClass P ↔ ∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I]
      (F : Iᵒᵖ ⥤ TopCat.{u}) (c : Cone F), IsLimit c → (∀ i : Iᵒᵖ, P (F.obj i)) → P c.pt := by
  simp only [IsProjectiveClass, isClosedUnderLimitsOfShape_iff_forall_isLimit]

/-- Eliminate `IsProjectiveClass` on any limit cone over `Iᵒᵖ`. -/
theorem IsProjectiveClass.prop_of_isLimit {P : ObjectProperty TopCat.{u}}
    (hP : IsProjectiveClass P) {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c) (hF : ∀ i : Iᵒᵖ, P (F.obj i)) : P c.pt :=
  have := hP I; P.prop_of_isLimit hc hF

/-- Eliminate `IsProjectiveClass` on `limit F` for `F : Iᵒᵖ ⥤ TopCat.{u}`. -/
theorem IsProjectiveClass.prop_limit {P : ObjectProperty TopCat.{u}} (hP : IsProjectiveClass P)
    {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] (F : Iᵒᵖ ⥤ TopCat.{u}) [HasLimit F]
    (hF : ∀ i : Iᵒᵖ, P (F.obj i)) : P (limit F) := hP.prop_of_isLimit (limit.isLimit F) hF

/-- Binary intersections of projective classes are projective classes. -/
theorem IsProjectiveClass.inf {P Q : ObjectProperty TopCat.{u}}
    (hP : IsProjectiveClass P) (hQ : IsProjectiveClass Q) : IsProjectiveClass (P ⊓ Q) :=
  isProjectiveClass_iff.mpr fun _ _ _ _ _ _ hc hF ↦
    ⟨hP.prop_of_isLimit hc fun i ↦ (hF i).1, hQ.prop_of_isLimit hc fun i ↦ (hF i).2⟩

/-- Arbitrary intersections of projective classes are projective classes. -/
theorem IsProjectiveClass.iInf {ι : Type*} {P : ι → ObjectProperty TopCat.{u}}
    (hP : ∀ k, IsProjectiveClass (P k)) : IsProjectiveClass (⨅ k, P k) := fun I _ _ _ ↦ by
  have : ∀ k, (P k).IsClosedUnderLimitsOfShape Iᵒᵖ := fun k ↦ hP k I; infer_instance

/-- Quantifying over nonempty directed preorders in `IsProjectiveClass` is equivalent to
quantifying over nonempty directed posets (`PartialOrder`), via antisymmetrization. -/
theorem isProjectiveClass_iff_partialOrder {P : ObjectProperty TopCat.{u}} :
    IsProjectiveClass P ↔ ∀ (I : Type u) [PartialOrder I] [Nonempty I] [IsDirectedOrder I],
      P.IsClosedUnderLimitsOfShape Iᵒᵖ := by
  refine ⟨fun h I _ _ _ ↦ h I, fun h I _ _ _ ↦ ?_⟩
  let A : Type u := Antisymmetrization I (· ≤ ·)
  have : Nonempty A := ⟨toAntisymmetrization (· ≤ ·) (Classical.arbitrary I)⟩
  have : P.IsClosedUnderLimitsOfShape Aᵒᵖ := h A
  exact (P.isClosedUnderLimitsOfShape_iff_of_equivalence
    (preorderEquivAntisymmetrization I).op).mpr inferInstance

/-- A property `P` of objects in `TopCat.{u}` is an *$\omega$-projective class* if it is closed
under all projective limits indexed by `Iᵒᵖ` for nonempty directed preordered sets `I : Type u`
that admit a countable cofinal subset. -/
def IsOmegaProjectiveClass (P : ObjectProperty TopCat.{u}) : Prop :=
  ∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I],
    HasCountableCofinal I → P.IsClosedUnderLimitsOfShape Iᵒᵖ

/-- Definitional unfolding of `IsOmegaProjectiveClass`. -/
theorem isOmegaProjectiveClass_def (P : ObjectProperty TopCat.{u}) :
    IsOmegaProjectiveClass P = (∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I],
      HasCountableCofinal I → P.IsClosedUnderLimitsOfShape Iᵒᵖ) := rfl

/-- Limit-cone characterization of `IsOmegaProjectiveClass`. -/
theorem isOmegaProjectiveClass_iff {P : ObjectProperty TopCat.{u}} :
    IsOmegaProjectiveClass P ↔ ∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I],
      HasCountableCofinal I → ∀ (F : Iᵒᵖ ⥤ TopCat.{u}) (c : Cone F),
        IsLimit c → (∀ i : Iᵒᵖ, P (F.obj i)) → P c.pt := by
  simp only [IsOmegaProjectiveClass, isClosedUnderLimitsOfShape_iff_forall_isLimit]

/-- Eliminate `IsOmegaProjectiveClass` on any limit cone over `Iᵒᵖ`. -/
theorem IsOmegaProjectiveClass.prop_of_isLimit {P : ObjectProperty TopCat.{u}}
    (hP : IsOmegaProjectiveClass P) {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (hI : HasCountableCofinal I) {F : Iᵒᵖ ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ i : Iᵒᵖ, P (F.obj i)) : P c.pt := have := hP I hI; P.prop_of_isLimit hc hF

/-- Eliminate `IsOmegaProjectiveClass` on `limit F`. -/
theorem IsOmegaProjectiveClass.prop_limit {P : ObjectProperty TopCat.{u}}
    (hP : IsOmegaProjectiveClass P) {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (hI : HasCountableCofinal I) (F : Iᵒᵖ ⥤ TopCat.{u}) [HasLimit F]
    (hF : ∀ i : Iᵒᵖ, P (F.obj i)) : P (limit F) := hP.prop_of_isLimit hI (limit.isLimit F) hF

/-- Every projective class is an $\omega$-projective class. -/
theorem IsProjectiveClass.isOmegaProjectiveClass {P : ObjectProperty TopCat.{u}}
    (hP : IsProjectiveClass P) : IsOmegaProjectiveClass P := fun I _ _ _ _ ↦ hP I

/-- Binary intersections of $\omega$-projective classes are $\omega$-projective classes. -/
theorem IsOmegaProjectiveClass.inf {P Q : ObjectProperty TopCat.{u}}
    (hP : IsOmegaProjectiveClass P) (hQ : IsOmegaProjectiveClass Q) :
    IsOmegaProjectiveClass (P ⊓ Q) :=
  isOmegaProjectiveClass_iff.mpr fun _ _ _ _ hI _ _ hc hF ↦
    ⟨hP.prop_of_isLimit hI hc fun i ↦ (hF i).1, hQ.prop_of_isLimit hI hc fun i ↦ (hF i).2⟩

/-- Arbitrary intersections of $\omega$-projective classes are $\omega$-projective classes. -/
theorem IsOmegaProjectiveClass.iInf {ι : Type*} {P : ι → ObjectProperty TopCat.{u}}
    (hP : ∀ k, IsOmegaProjectiveClass (P k)) :
    IsOmegaProjectiveClass (⨅ k, P k) := fun I _ _ _ hI ↦ by
  have : ∀ k, (P k).IsClosedUnderLimitsOfShape Iᵒᵖ := fun k ↦ hP k I hI; infer_instance

/-- Quantifying over nonempty directed preorders with a countable cofinal subset in
`IsOmegaProjectiveClass` is equivalent to quantifying over nonempty directed posets
(`PartialOrder`) with a countable cofinal subset. -/
theorem isOmegaProjectiveClass_iff_partialOrder {P : ObjectProperty TopCat.{u}} :
    IsOmegaProjectiveClass P ↔ ∀ (I : Type u) [PartialOrder I] [Nonempty I] [IsDirectedOrder I],
      HasCountableCofinal I → P.IsClosedUnderLimitsOfShape Iᵒᵖ := by
  refine ⟨fun h I _ _ _ hI ↦ h I hI, fun h I _ _ _ hI ↦ ?_⟩
  let A : Type u := Antisymmetrization I (· ≤ ·)
  have : Nonempty A := ⟨toAntisymmetrization (· ≤ ·) (Classical.arbitrary I)⟩
  have : P.IsClosedUnderLimitsOfShape Aᵒᵖ := h A (hasCountableCofinal_antisymmetrization hI)
  exact (P.isClosedUnderLimitsOfShape_iff_of_equivalence
    (preorderEquivAntisymmetrization I).op).mpr inferInstance

private def natEquivULiftNat : ℕ ≌ ULift.{u} ℕ where
  functor := Monotone.functor (f := ULift.up) fun _ _ h ↦ h
  inverse := Monotone.functor (f := ULift.down) fun _ _ h ↦ h
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private instance instIsDirectedOrderULiftNat : IsDirectedOrder (ULift.{u} ℕ) where
  directed a b := ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩

/-- A property `P` on `TopCat.{u}` is an $\omega$-projective class if and only if it is closed
under sequential inverse limits of shape `ℕᵒᵖ`. -/
theorem isOmegaProjectiveClass_iff_nat {P : ObjectProperty TopCat.{u}} :
    IsOmegaProjectiveClass P ↔ P.IsClosedUnderLimitsOfShape ℕᵒᵖ := by
  refine ⟨fun hP ↦ ?_, fun _ I _ _ _ hI ↦ ?_⟩
  · have hULift : P.IsClosedUnderLimitsOfShape (ULift.{u} ℕ)ᵒᵖ :=
      hP (ULift.{u} ℕ) (HasCountableCofinal.of_countable (ULift.{u} ℕ))
    exact (P.isClosedUnderLimitsOfShape_iff_of_equivalence natEquivULiftNat.op).mpr hULift
  · obtain ⟨g, hg_mono, hg_cof⟩ := exists_monotone_cofinal_nat.mp hI
    have : hg_mono.functor.Final :=
      hg_mono.final_functor_iff.mpr fun i ↦ let ⟨_, ⟨n, rfl⟩, hin⟩ := hg_cof i; ⟨n, hin⟩
    exact ⟨(P.limitsOfShape_le_of_initial hg_mono.functor.op).trans (P.limitsOfShape_le ℕᵒᵖ)⟩

/-- Universe-lifted sequential characterization of `IsOmegaProjectiveClass` via
`(ULift.{u} ℕ)ᵒᵖ`. -/
theorem isOmegaProjectiveClass_iff_ulift_nat {P : ObjectProperty TopCat.{u}} :
    IsOmegaProjectiveClass P ↔ P.IsClosedUnderLimitsOfShape (ULift.{u} ℕ)ᵒᵖ :=
  isOmegaProjectiveClass_iff_nat.trans
    (P.isClosedUnderLimitsOfShape_iff_of_equivalence natEquivULiftNat.op)

private def ShrinkPreorder (I : Type v) [Small.{u} I] : Type u := Shrink.{u} I

private noncomputable instance instPreorderShrinkPreorder (I : Type v) [Small.{u} I] [Preorder I] :
    Preorder (ShrinkPreorder.{v, u} I) := Preorder.lift (equivShrink I).symm

private noncomputable instance instNonemptyShrinkPreorder (I : Type v) [Small.{u} I] [Nonempty I] :
    Nonempty (ShrinkPreorder.{v, u} I) := ⟨equivShrink I (Classical.arbitrary I)⟩

private noncomputable instance instIsDirectedShrinkPreorder (I : Type v) [Small.{u} I]
    [Preorder I] [IsDirectedOrder I] : IsDirectedOrder (ShrinkPreorder.{v, u} I) where
  directed a b := by
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge ((equivShrink I).symm a) ((equivShrink I).symm b)
    refine ⟨equivShrink I c, ?_, ?_⟩ <;>
      change (equivShrink I).symm _ ≤ (equivShrink I).symm (equivShrink I c)
    · simpa using hac
    · simpa using hbc

private noncomputable def shrinkPreorderEquiv (I : Type v) [Small.{u} I] [Preorder I] :
    I ≌ ShrinkPreorder.{v, u} I where
  functor := Monotone.functor (f := equivShrink I) fun a b h ↦ by
    change (equivShrink I).symm (equivShrink I a) ≤ (equivShrink I).symm (equivShrink I b)
    simpa using h
  inverse := Monotone.functor (f := (equivShrink I).symm) fun _ _ h ↦ h
  unitIso := NatIso.ofComponents fun i ↦ eqToIso ((equivShrink I).symm_apply_apply i).symm
  counitIso := NatIso.ofComponents fun j ↦ eqToIso ((equivShrink I).apply_symm_apply j)

/-- A projective class `P` on `TopCat.{u}` is closed under limits of shape `Iᵒᵖ` for any `u`-small
nonempty directed preorder `I : Type v` (such as `I : Type`). -/
theorem IsProjectiveClass.isClosedUnderLimitsOfShape_of_small {P : ObjectProperty TopCat.{u}}
    (hP : IsProjectiveClass P) (I : Type v) [Small.{u} I] [Preorder I] [Nonempty I]
    [IsDirectedOrder I] : P.IsClosedUnderLimitsOfShape Iᵒᵖ :=
  have := hP (ShrinkPreorder.{v, u} I)
  (P.isClosedUnderLimitsOfShape_iff_of_equivalence (shrinkPreorderEquiv.{v, u} I).op).mpr
    inferInstance

/-- An $\omega$-projective class `P` on `TopCat.{u}` is closed under limits of shape `Iᵒᵖ` for any
`u`-small nonempty directed preorder `I : Type v` admitting a countable cofinal subset. -/
theorem IsOmegaProjectiveClass.isClosedUnderLimitsOfShape_of_small {P : ObjectProperty TopCat.{u}}
    (hP : IsOmegaProjectiveClass P) (I : Type v) [Small.{u} I] [Preorder I] [Nonempty I]
    [IsDirectedOrder I] (hI : HasCountableCofinal I) : P.IsClosedUnderLimitsOfShape Iᵒᵖ := by
  have hJ : HasCountableCofinal (ShrinkPreorder.{v, u} I) := by
    obtain ⟨S, hSc, hScof⟩ := hI
    refine ⟨equivShrink I '' S, hSc.image _, fun j ↦ ?_⟩
    obtain ⟨s, hsS, hjs⟩ := hScof ((equivShrink I).symm j)
    refine ⟨equivShrink I s, mem_image_of_mem _ hsS, ?_⟩
    change (equivShrink I).symm j ≤ (equivShrink I).symm (equivShrink I s)
    simpa using hjs
  have := hP (ShrinkPreorder.{v, u} I) hJ
  exact (P.isClosedUnderLimitsOfShape_iff_of_equivalence (shrinkPreorderEquiv.{v, u} I).op).mpr
    inferInstance

/-- Refutation criterion for `IsProjectiveClass` from any `u`-small nonempty directed preorder
`I : Type v` (including `I : Type` such as `ℕ` or `Finset ℕ`). -/
theorem not_isProjectiveClass_of_small_index {P : ObjectProperty TopCat.{u}}
    {I : Type v} [Small.{u} I] [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c)
    (hstages : ∀ i : I, P (F.obj (op i))) (hnot : ¬ P c.pt) : ¬ IsProjectiveClass P := fun hP ↦ by
  have : P.IsClosedUnderLimitsOfShape Iᵒᵖ := hP.isClosedUnderLimitsOfShape_of_small I
  exact hnot (P.prop_of_isLimit hc fun j ↦ hstages j.unop)

/-- Refutation criterion for `IsOmegaProjectiveClass` from any `u`-small nonempty directed preorder
`I : Type v` admitting a countable cofinal subset. -/
theorem not_isOmegaProjectiveClass_of_small_index {P : ObjectProperty TopCat.{u}}
    {I : Type v} [Small.{u} I] [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (hI : HasCountableCofinal I) {F : Iᵒᵖ ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c)
    (hstages : ∀ i : I, P (F.obj (op i))) (hnot : ¬ P c.pt) :
    ¬ IsOmegaProjectiveClass P := fun hP ↦ by
  have : P.IsClosedUnderLimitsOfShape Iᵒᵖ := hP.isClosedUnderLimitsOfShape_of_small I hI
  exact hnot (P.prop_of_isLimit hc fun j ↦ hstages j.unop)

end ProjectiveClassDefs

/-! ### 2. Bridge to Concrete Directed Inverse Systems and $\omega$-Projective Nonemptiness -/

section ProjectiveSystemBridge

variable {I : Type v} [Preorder I] (X : I → Type u) [∀ i, TopologicalSpace (X i)]
  (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
  (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
    p (hij.trans hjk) x = p hij (p hjk x))
  (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))

/-- Package an unbundled continuous functorial inverse system $(X_i, p_{i \le j})$ over a preorder
$I$ as a contravariant diagram $I^{\mathrm{op}} \to \mathbf{Top}$. -/
def projectiveSystemFunctor : Iᵒᵖ ⥤ TopCat.{u} where
  obj i := TopCat.of (X i.unop)
  map φ := TopCat.ofHom ⟨p (leOfHom φ.unop), hp_cont (leOfHom φ.unop)⟩
  map_id i := by ext x; exact hp_id i.unop x
  map_comp φ ψ := by ext x; exact hp_comp (leOfHom ψ.unop) (leOfHom φ.unop) x

@[simp] theorem projectiveSystemFunctor_obj (i : Iᵒᵖ) :
    (projectiveSystemFunctor X p hp_id hp_comp hp_cont).obj i = TopCat.of (X i.unop) := rfl

@[simp] theorem projectiveSystemFunctor_map {i j : Iᵒᵖ} (φ : i ⟶ j) :
    (projectiveSystemFunctor X p hp_id hp_comp hp_cont).map φ =
      TopCat.ofHom ⟨p (leOfHom φ.unop), hp_cont (leOfHom φ.unop)⟩ := rfl

end ProjectiveSystemBridge

section SmallProjectiveSystemBridge

variable {I : Type u} [Preorder I] (X : I → Type u) [∀ i, TopologicalSpace (X i)]
  (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
  (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
    p (hij.trans hjk) x = p hij (p hjk x))
  (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))

/-- Canonical limit cone in `TopCat.{u}` with vertex `Topology.DirectedInverseLimit X p` over
`projectiveSystemFunctor` for an index preorder `I : Type u`. -/
def projectiveSystemCone : Cone (projectiveSystemFunctor X p hp_id hp_comp hp_cont) where
  pt := TopCat.of (Topology.DirectedInverseLimit X p)
  π :=
    { app := fun i ↦ TopCat.ofHom ⟨Topology.DirectedInverseLimit.proj i.unop,
        Topology.DirectedInverseLimit.continuous_proj i.unop⟩
      naturality := fun _ _ φ ↦ by ext x; exact (x.bond (leOfHom φ.unop)).symm }

/-- The canonical cone `projectiveSystemCone` is a limit cone in `TopCat.{u}`. -/
def isLimitProjectiveSystemCone : IsLimit (projectiveSystemCone X p hp_id hp_comp hp_cont) where
  lift s := TopCat.ofHom ⟨Topology.DirectedInverseLimit.lift
      (fun i z ↦ (s.π.app (op i)).hom z)
      (fun _ _ h z ↦ ConcreteCategory.congr_hom (s.w (homOfLE h).op) z),
    Topology.DirectedInverseLimit.continuous_lift _ _ fun i ↦ (s.π.app (op i)).hom.continuous⟩
  fac _ _ := rfl
  uniq s m hm := by
    ext z; exact Topology.DirectedInverseLimit.ext fun i ↦ ConcreteCategory.congr_hom (hm (op i)) z

end SmallProjectiveSystemBridge

section InverseLimitBridge

private lemma prop_of_isLimit_of_directedInverseLimit {P : ObjectProperty TopCat.{u}}
    [P.IsClosedUnderIsomorphisms] {I : Type u} [Preorder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c)
    (h : ∀ (X : I → Type u) [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i)
      (_ : ∀ (i : I) (x : X i), p le_rfl x = x)
      (_ : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
        p (hij.trans hjk) x = p hij (p hjk x))
      (_ : ∀ ⦃i j : I⦄ (hij : i ≤ j), Continuous (p hij)),
      (∀ i : I, P (TopCat.of (X i))) → P (TopCat.of (Topology.DirectedInverseLimit X p)))
    (hF : ∀ i : Iᵒᵖ, P (F.obj i)) : P c.pt := by
  let X : I → Type u := fun i ↦ F.obj (op i)
  let p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i := fun ⦃_ _⦄ hij ↦ F.map (homOfLE hij).op
  have hp_id : ∀ (i : I) (x : X i), p le_rfl x = x := fun i x ↦ by
    change F.map (𝟙 (op i)) x = x; rw [F.map_id]; rfl
  have hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x) := fun _ _ _ hij hjk x ↦ by
    change F.map ((homOfLE hjk).op ≫ (homOfLE hij).op) x =
      F.map (homOfLE hij).op (F.map (homOfLE hjk).op x)
    rw [F.map_comp]; rfl
  have hp_cont : ∀ ⦃i j : I⦄ (hij : i ≤ j), Continuous (p hij) := fun _ _ hij ↦
    (F.map (homOfLE hij).op).hom.continuous
  exact P.prop_of_iso
    (TopCat.isoOfHomeo (PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit hc).symm)
    (h X p hp_id hp_comp hp_cont fun i ↦ hF (op i))

/-- For an isomorphism-closed object property `P` on `TopCat.{u}`, `IsProjectiveClass P` is
equivalent to closure under concrete `Topology.DirectedInverseLimit`s over all nonempty directed
preorders `I : Type u`. -/
theorem isProjectiveClass_iff_directedInverseLimit (P : ObjectProperty TopCat.{u})
    [P.IsClosedUnderIsomorphisms] :
    IsProjectiveClass P ↔ ∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I]
      (X : I → Type u) [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i)
      (_ : ∀ (i : I) (x : X i), p le_rfl x = x)
      (_ : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
        p (hij.trans hjk) x = p hij (p hjk x))
      (_ : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)),
      (∀ i : I, P (TopCat.of (X i))) → P (TopCat.of (Topology.DirectedInverseLimit X p)) :=
  ⟨fun hP I _ _ _ X _ p hp_id hp_comp hp_cont hX ↦
    hP.prop_of_isLimit (I := I) (isLimitProjectiveSystemCone X p hp_id hp_comp hp_cont)
      (fun i ↦ hX i.unop),
    fun h ↦ isProjectiveClass_iff.mpr fun I _ _ _ _ _ hc hF ↦
      prop_of_isLimit_of_directedInverseLimit hc (h I) hF⟩

/-- For an isomorphism-closed object property `P` on `TopCat.{u}`, `IsOmegaProjectiveClass P` is
equivalent to closure under concrete `Topology.DirectedInverseLimit`s over nonempty directed
preorders `I : Type u` admitting a countable cofinal subset. -/
theorem isOmegaProjectiveClass_iff_directedInverseLimit (P : ObjectProperty TopCat.{u})
    [P.IsClosedUnderIsomorphisms] :
    IsOmegaProjectiveClass P ↔ ∀ (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I],
      HasCountableCofinal I → ∀ (X : I → Type u) [∀ i, TopologicalSpace (X i)]
        (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i)
        (_ : ∀ (i : I) (x : X i), p le_rfl x = x)
        (_ : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
          p (hij.trans hjk) x = p hij (p hjk x))
        (_ : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)),
        (∀ i : I, P (TopCat.of (X i))) → P (TopCat.of (Topology.DirectedInverseLimit X p)) :=
  ⟨fun hP I _ _ _ hI X _ p hp_id hp_comp hp_cont hX ↦
    hP.prop_of_isLimit (I := I) hI (isLimitProjectiveSystemCone X p hp_id hp_comp hp_cont)
      (fun i ↦ hX i.unop),
    fun h ↦ isOmegaProjectiveClass_iff.mpr fun I _ _ _ hI _ _ hc hF ↦
      prop_of_isLimit_of_directedInverseLimit hc (h I hI) hF⟩

private noncomputable def seqThreadAux {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, Nonempty (X i)] {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_surj : ∀ ⦃i j : I⦄ (h : i ≤ j), Surjective (p h)) {g : ℕ → I} (hg_mono : Monotone g) :
    ∀ n : ℕ, X (g n)
  | 0 => Classical.arbitrary (X (g 0))
  | n + 1 => (hp_surj (hg_mono (Nat.le_succ n)) (seqThreadAux hp_surj hg_mono n)).choose

private lemma seqThreadAux_step {I : Type*} [Preorder I] {X : I → Type*} [∀ i, Nonempty (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} (hp_surj : ∀ ⦃i j : I⦄ (h : i ≤ j), Surjective (p h))
    {g : ℕ → I} (hg_mono : Monotone g) (n : ℕ) :
    p (hg_mono (Nat.le_succ n)) (seqThreadAux hp_surj hg_mono (n + 1)) =
      seqThreadAux hp_surj hg_mono n :=
  (hp_surj (hg_mono (Nat.le_succ n)) (seqThreadAux hp_surj hg_mono n)).choose_spec

private lemma seqThreadAux_bond {I : Type*} [Preorder I] {X : I → Type*} [∀ i, Nonempty (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_surj : ∀ ⦃i j : I⦄ (h : i ≤ j), Surjective (p h))
    {g : ℕ → I} (hg_mono : Monotone g) {m n : ℕ} (hmn : m ≤ n) :
    p (hg_mono hmn) (seqThreadAux hp_surj hg_mono n) = seqThreadAux hp_surj hg_mono m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact hp_id (g m) _
  | succ k ih =>
    have h₁ : m ≤ m + k := Nat.le_add_right m k
    have h₂ : m + k ≤ m + (k + 1) := Nat.le_succ (m + k)
    rw [show hg_mono hmn = (hg_mono h₁).trans (hg_mono h₂) from rfl, hp_comp (hg_mono h₁)]
    change p (hg_mono h₁)
      (p (hg_mono (Nat.le_succ (m + k))) (seqThreadAux hp_surj hg_mono ((m + k) + 1))) = _
    rw [seqThreadAux_step hp_surj hg_mono (m + k), ih h₁]

/-- Every $\omega$-projective system of nonempty sets (or spaces) with surjective bonding maps has
a nonempty projective limit `Topology.DirectedInverseLimit X p`. -/
theorem nonempty_directedInverseLimit_of_surjective_of_hasCountableCofinal
    {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I] (hI : HasCountableCofinal I)
    {X : I → Type*} [∀ i, Nonempty (X i)] {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_surj : ∀ ⦃i j : I⦄ (h : i ≤ j), Surjective (p h)) :
    Nonempty (Topology.DirectedInverseLimit X p) := by
  obtain ⟨g, hg_mono, hg_cof⟩ := exists_monotone_cofinal_nat.mp hI
  choose idx hidx using fun s : Set.range g ↦
    let ⟨n, hn⟩ := s.2; (⟨n, hn.symm.le⟩ : ∃ n, s.1 ≤ g n)
  let y : Topology.DirectedInverseLimit (fun s : Set.range g ↦ X s.1) (fun _ _ h ↦ p h) :=
    ⟨fun s ↦ p (hidx s) (seqThreadAux hp_surj hg_mono (idx s)), fun s₁ s₂ hs ↦ by
      have h₁ := le_max_left (idx s₁) (idx s₂); have h₂ := le_max_right (idx s₁) (idx s₂)
      have hz₂ := (seqThreadAux_bond hp_id hp_comp hp_surj hg_mono h₂).symm
      have hz₁ := (seqThreadAux_bond hp_id hp_comp hp_surj hg_mono h₁).symm
      change p hs (p (hidx s₂) (seqThreadAux hp_surj hg_mono (idx s₂))) =
        p (hidx s₁) (seqThreadAux hp_surj hg_mono (idx s₁))
      rw [hz₂, ← hp_comp (hidx s₂) (hg_mono h₂), ← hp_comp hs, hz₁, ← hp_comp (hidx s₁)]⟩
  exact ⟨Topology.DirectedInverseLimit.cofinalExtend hg_cof hp_comp y⟩

end InverseLimitBridge

/-! ### 3. Steenrod Open-Neighborhood Descent and Embedding-Projection Pairs -/

section SteenrodAndEpPairs

/-- Open-neighborhood descent on the canonical projective limit `Topology.DirectedInverseLimit Q p`
of compact sober spaces: for every $i \in I$ and every open neighborhood $U \subseteq Q_i$ of the
upward saturation $\mathrm{nhdsKer}(\pi_i[Q])$, there exists $j \ge i$ in $I$ such that
$\mathrm{nhdsKer}(p_{i \le j}[Q_j]) \subseteq U$. -/
theorem steenrod_open_neighborhood_descent {I : Type*} [Preorder I] [IsDirectedOrder I]
    {Q : I → Type*} [∀ i, TopologicalSpace (Q i)]
    [∀ i, CompactSpace (Q i)] [∀ i, QuasiSober (Q i)] [∀ i, T0Space (Q i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → Q j → Q i}
    (hp_id : ∀ (i : I) (x : Q i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : Q k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) (i : I) {U : Set (Q i)} (hU : IsOpen U)
    (hU_proj : nhdsKer (Topology.DirectedInverseLimit.proj (P := Q) (f := p) i '' Set.univ) ⊆ U) :
    ∃ j : I, ∃ hij : i ≤ j, nhdsKer (p hij '' Set.univ) ⊆ U :=
  PaperLib.Topology.DirectedInverseLimit.exists_nhdsKer_image_univ_subset_of_compact_sober
    hp_id hp_comp hp_cont i hU hU_proj

/-- Categorical limit-cone formulation of Steenrod open-neighborhood descent: for any limit cone
`c` over a directed projective system `F : Iᵒᵖ ⥤ TopCat.{u}` of compact sober spaces, any $i \in I$,
and any open neighborhood $U$ of $\mathrm{nhdsKer}(\pi_i[c.\mathrm{pt}])$, there exists $j \ge i$
with $\mathrm{nhdsKer}(F(i \le j)^{\mathrm{op}}[\mathrm{univ}]) \subseteq U$. -/
theorem steenrod_open_neighborhood_descent_of_isLimit
    {I : Type v} [Preorder I] [IsDirectedOrder I] {F : Iᵒᵖ ⥤ TopCat.{u}}
    [∀ k : Iᵒᵖ, CompactSpace (F.obj k)] [∀ k : Iᵒᵖ, QuasiSober (F.obj k)]
    [∀ k : Iᵒᵖ, T0Space (F.obj k)] {c : Cone F} (hc : IsLimit c)
    (i : I) {U : Set (F.obj (op i))} (hU : IsOpen U)
    (hU_proj : nhdsKer ((c.π.app (op i)).hom '' Set.univ) ⊆ U) :
    ∃ j : I, ∃ hij : i ≤ j, nhdsKer ((F.map (homOfLE hij).op).hom '' Set.univ) ⊆ U := by
  let Q : I → Type u := fun k ↦ F.obj (op k)
  let p : ∀ ⦃i j : I⦄, i ≤ j → Q j → Q i := fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op
  have hp_id : ∀ (k : I) (x : Q k), p le_rfl x = x := fun k x ↦ by
    change F.map (𝟙 (op k)) x = x; rw [F.map_id]; rfl
  have hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : Q k),
      p (hij.trans hjk) x = p hij (p hjk x) := fun _ _ _ hij hjk x ↦ by
    change F.map ((homOfLE hjk).op ≫ (homOfLE hij).op) x =
      F.map (homOfLE hij).op (F.map (homOfLE hjk).op x)
    rw [F.map_comp]; rfl
  have hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h) := fun _ _ h ↦
    (F.map (homOfLE h).op).hom.continuous
  have hrange : Topology.DirectedInverseLimit.proj (P := Q) (f := p) i '' Set.univ =
      (c.π.app (op i)).hom '' Set.univ := by
    ext y
    exact ⟨fun ⟨x, _, h⟩ ↦ ⟨(PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit hc).symm x,
        mem_univ _,
        (PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit_symm_apply hc x (op i)).trans h⟩,
      fun ⟨z, _, h⟩ ↦ ⟨PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit hc z,
        mem_univ _, h⟩⟩
  refine steenrod_open_neighborhood_descent hp_id hp_comp hp_cont i hU ?_
  rwa [hrange]

/-- An *embedding-projection pair* (*ep-pair*) between topological spaces $X$ and $Y$ consists of
continuous maps $e \colon X \to Y$ and $p \colon Y \to X$ satisfying $p \circ e = \mathrm{id}_X$
and $e(p(y)) \le y$ in the specialization preorder on $Y$ (`y ⤳ e (p y)`). -/
structure IsEpPair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → Y) (p : Y → X) : Prop where
  /-- Continuity of the embedding $e \colon X \to Y$. -/
  continuous_emb : Continuous e
  /-- Continuity of the projection $p \colon Y \to X$. -/
  continuous_proj : Continuous p
  /-- Retraction identity $p(e(x)) = x$ for all $x \in X$. -/
  proj_comp_emb : ∀ x : X, p (e x) = x
  /-- Deflation $e(p(y)) \le y$ in the specialization preorder (`y ⤳ e (p y)`). -/
  specializes_emb_proj : ∀ y : Y, y ⤳ e (p y)

@[simp, grind =] theorem isEpPair_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {p : Y → X} :
    IsEpPair e p ↔ Continuous e ∧ Continuous p ∧ (∀ x : X, p (e x) = x) ∧ ∀ y : Y, y ⤳ e (p y) :=
  ⟨fun h ↦ ⟨h.continuous_emb, h.continuous_proj, h.proj_comp_emb, h.specializes_emb_proj⟩,
    fun ⟨he, hp, hpe, hep⟩ ↦ ⟨he, hp, hpe, hep⟩⟩

/-- Reformulation of `IsEpPair` using `Specialization Y`
(`Specialization.toEquiv (e (p y)) ≤ Specialization.toEquiv y`). -/
theorem isEpPair_iff_specialization {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {p : Y → X} :
    IsEpPair e p ↔ Continuous e ∧ Continuous p ∧ (∀ x : X, p (e x) = x) ∧
      ∀ y : Y, Specialization.toEquiv (e (p y)) ≤ Specialization.toEquiv y := isEpPair_iff

/-- Identity maps form an embedding-projection pair on any topological space. -/
theorem IsEpPair.id (X : Type*) [TopologicalSpace X] :
    IsEpPair (_root_.id : X → X) (_root_.id : X → X) :=
  ⟨continuous_id, continuous_id, fun _ ↦ rfl, fun _ ↦ specializes_rfl⟩

/-- Embedding-projection pairs compose contravariantly in projections and covariantly in
embeddings. -/
theorem IsEpPair.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {e₁ : X → Y} {p₁ : Y → X} {e₂ : Y → Z} {p₂ : Z → Y}
    (h₁ : IsEpPair e₁ p₁) (h₂ : IsEpPair e₂ p₂) : IsEpPair (e₂ ∘ e₁) (p₁ ∘ p₂) where
  continuous_emb := h₂.continuous_emb.comp h₁.continuous_emb
  continuous_proj := h₁.continuous_proj.comp h₂.continuous_proj
  proj_comp_emb x := by simp [h₂.proj_comp_emb, h₁.proj_comp_emb]
  specializes_emb_proj z :=
    (h₂.specializes_emb_proj z).trans ((h₁.specializes_emb_proj (p₂ z)).map h₂.continuous_emb)

/-- The embedding component of an ep-pair is injective. -/
theorem IsEpPair.emb_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {p : Y → X} (h : IsEpPair e p) : Injective e :=
  LeftInverse.injective h.proj_comp_emb

/-- The projection component of an ep-pair is surjective. -/
theorem IsEpPair.proj_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {p : Y → X} (h : IsEpPair e p) : Surjective p :=
  RightInverse.surjective h.proj_comp_emb

/-- The embedding component of an ep-pair is a topological embedding. -/
theorem IsEpPair.isEmbedding_emb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {p : Y → X} (h : IsEpPair e p) : IsEmbedding e := by
  refine ⟨IsInducing.of_comp h.continuous_emb h.continuous_proj ?_, h.emb_injective⟩
  have hcomp : p ∘ e = _root_.id := funext h.proj_comp_emb; rw [hcomp]; exact IsInducing.id

/-- In any ep-pair $(e, p)$, for every $x \in X$, $e(x)$ is a least element in `Specialization Y`
among all $y \in Y$ satisfying $x \le p(y)$ (`p y ⤳ x`). -/
theorem IsEpPair.isLeast_specialization {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {p : Y → X} (h : IsEpPair e p) (x : X) :
    IsLeast {z : Specialization Y |
      Specialization.toEquiv x ≤ Specialization.toEquiv (p (Specialization.ofEquiv z))}
      (Specialization.toEquiv (e x)) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · change p (e x) ⤳ x; rw [h.proj_comp_emb x]
  · change Specialization.ofEquiv z ⤳ e x
    have hpz : p (Specialization.ofEquiv z) ⤳ x := hz
    exact (h.specializes_emb_proj (Specialization.ofEquiv z)).trans (hpz.map h.continuous_emb)

/-- When $Y$ is $T_0$, the embedding $e$ in an ep-pair $(e, p)$ is uniquely determined by $p$. -/
theorem IsEpPair.emb_unique {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y]
    {e₁ e₂ : X → Y} {p : Y → X} (h₁ : IsEpPair e₁ p) (h₂ : IsEpPair e₂ p) : e₁ = e₂ := by
  funext x; exact Specialization.toEquiv.injective
    ((h₁.isLeast_specialization x).unique (h₂.isLeast_specialization x))

/-- A map $p \colon Y \to X$ between topological spaces is an *ep-projection* if there exists a
continuous map $e \colon X \to Y$ forming an embedding-projection pair `IsEpPair e p`. -/
def IsEpProjection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : Y → X) : Prop :=
  ∃ e : X → Y, IsEpPair e p

/-- Definitional unfolding of `IsEpProjection`. -/
theorem isEpProjection_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : Y → X) :
    IsEpProjection p = (∃ e : X → Y, IsEpPair e p) := rfl

@[simp, grind =] theorem isEpProjection_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p : Y → X} : IsEpProjection p ↔ ∃ e : X → Y, IsEpPair e p := Iff.rfl

/-- Identity maps are ep-projections. -/
theorem IsEpProjection.id (X : Type*) [TopologicalSpace X] :
    IsEpProjection (_root_.id : X → X) := ⟨_root_.id, IsEpPair.id X⟩

/-- Ep-projections are closed under composition. -/
theorem IsEpProjection.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p₁ : Y → X} {p₂ : Z → Y}
    (h₁ : IsEpProjection p₁) (h₂ : IsEpProjection p₂) : IsEpProjection (p₁ ∘ p₂) :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₂ ∘ e₁, he₁.comp he₂⟩

/-- Every ep-projection is surjective. -/
theorem IsEpProjection.surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} (hp : IsEpProjection p) : Surjective p := let ⟨_, he⟩ := hp; he.proj_surjective

/-- An object of the category `TopEpCat.{u}` of topological spaces and embedding-projection
pairs. -/
structure TopEpCat : Type (u + 1) where
  /-- Underlying topological space as an object of `TopCat.{u}`. -/
  toTop : TopCat.{u}

/-- Construct an object of `TopEpCat.{u}` from a topological space `X : Type u`. -/
def TopEpCat.of (X : Type u) [TopologicalSpace X] : TopEpCat.{u} :=
  ⟨TopCat.of X⟩

@[simp] theorem TopEpCat.toTop_of (X : Type u) [TopologicalSpace X] :
    (TopEpCat.of X).toTop = TopCat.of X := rfl

/-- Morphisms in `TopEpCat.{u}` from `X` to `Y`: embedding-projection pairs `(e, p)` with
`e : X → Y` and `p : Y → X`. -/
@[ext]
structure TopEpCat.Hom (X Y : TopEpCat.{u}) : Type u where
  /-- Continuous embedding $e \colon X \to Y$. -/
  emb : X.toTop → Y.toTop
  /-- Continuous projection $p \colon Y \to X$. -/
  proj : Y.toTop → X.toTop
  /-- Proof that `(emb, proj)` forms an embedding-projection pair. -/
  isEpPair : IsEpPair emb proj

instance : Category TopEpCat.{u} where
  Hom := TopEpCat.Hom
  id X :=
    { emb := _root_.id
      proj := _root_.id
      isEpPair := IsEpPair.id X.toTop }
  comp f g :=
    { emb := g.emb ∘ f.emb
      proj := f.proj ∘ g.proj
      isEpPair := f.isEpPair.comp g.isEpPair }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem TopEpCat.hom_ext {X Y : TopEpCat.{u}} {f g : X ⟶ Y}
    (h_emb : f.emb = g.emb) (h_proj : f.proj = g.proj) : f = g :=
  TopEpCat.Hom.ext h_emb h_proj

@[simp] theorem TopEpCat.id_emb (X : TopEpCat.{u}) : (𝟙 X : X ⟶ X).emb = _root_.id := rfl

@[simp] theorem TopEpCat.id_proj (X : TopEpCat.{u}) : (𝟙 X : X ⟶ X).proj = _root_.id := rfl

@[simp] theorem TopEpCat.comp_emb {X Y Z : TopEpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).emb = g.emb ∘ f.emb := rfl

@[simp] theorem TopEpCat.comp_proj {X Y Z : TopEpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).proj = f.proj ∘ g.proj := rfl

/-- When `Y` is $T_0$, a morphism `X ⟶ Y` in `TopEpCat.{u}` is uniquely determined by its
projection component `proj`. -/
theorem TopEpCat.hom_ext_of_proj {X Y : TopEpCat.{u}} [T0Space Y.toTop] {f g : X ⟶ Y}
    (h : f.proj = g.proj) : f = g := by
  refine TopEpCat.Hom.ext (f.isEpPair.emb_unique ?_) h
  rw [h]
  exact g.isEpPair

/-- Contravariant projection forgetful functor `TopEpCat.{u}ᵒᵖ ⥤ TopCat.{u}` sending `(e, p)` to
the continuous projection `p`. -/
def TopEpCat.projFunctor : TopEpCat.{u}ᵒᵖ ⥤ TopCat.{u} where
  obj X := X.unop.toTop
  map f := TopCat.ofHom ⟨f.unop.proj, f.unop.isEpPair.continuous_proj⟩
  map_id _ := by ext; rfl
  map_comp _ _ := rfl

@[simp] theorem TopEpCat.projFunctor_obj (X : TopEpCat.{u}ᵒᵖ) :
    TopEpCat.projFunctor.obj X = X.unop.toTop := rfl

@[simp] theorem TopEpCat.projFunctor_map {X Y : TopEpCat.{u}ᵒᵖ} (f : X ⟶ Y) :
    TopEpCat.projFunctor.map f = TopCat.ofHom ⟨f.unop.proj, f.unop.isEpPair.continuous_proj⟩ :=
  rfl

/-- Covariant embedding forgetful functor `TopEpCat.{u} ⥤ TopCat.{u}` sending `(e, p)` to the
continuous embedding `e`. -/
def TopEpCat.embFunctor : TopEpCat.{u} ⥤ TopCat.{u} where
  obj X := X.toTop
  map f := TopCat.ofHom ⟨f.emb, f.isEpPair.continuous_emb⟩
  map_id _ := by ext; rfl
  map_comp _ _ := rfl

@[simp] theorem TopEpCat.embFunctor_obj (X : TopEpCat.{u}) :
    TopEpCat.embFunctor.obj X = X.toTop := rfl

@[simp] theorem TopEpCat.embFunctor_map {X Y : TopEpCat.{u}} (f : X ⟶ Y) :
    TopEpCat.embFunctor.map f = TopCat.ofHom ⟨f.emb, f.isEpPair.continuous_emb⟩ := rfl

/-- A contravariant diagram $F \colon I^{\mathrm{op}} \to \mathbf{Top}$ over a preorder $I$ is a
*projection system* if every bonding map $F(i \le j)^{\mathrm{op}}$ is an ep-projection
(`IsEpProjection`). -/
def IsProjectionSystem {I : Type*} [Preorder I] (F : Iᵒᵖ ⥤ TopCat.{u}) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpProjection (F.map (homOfLE h).op)

/-- Definitional unfolding of `IsProjectionSystem`. -/
theorem isProjectionSystem_def {I : Type*} [Preorder I] (F : Iᵒᵖ ⥤ TopCat.{u}) :
    IsProjectionSystem F =
      (∀ ⦃i j : I⦄ (h : i ≤ j), IsEpProjection (F.map (homOfLE h).op)) := rfl

@[simp, grind =] theorem isProjectionSystem_iff {I : Type*} [Preorder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}} :
    IsProjectionSystem F ↔ ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpProjection (F.map (homOfLE h).op) :=
  Iff.rfl

/-- A contravariant diagram $F \colon I^{\mathrm{op}} \to \mathbf{Top}$ over a preorder $I$ is an
*ep-system* if it lifts to a projective system in `TopEpCat`: there exists a functorial family of
embeddings $e_{i \le j} \colon F(i^{\mathrm{op}}) \to F(j^{\mathrm{op}})$ forming ep-pairs
$(e_{i \le j}, F(i \le j)^{\mathrm{op}})$. -/
def IsEpSystem {I : Type*} [Preorder I] (F : Iᵒᵖ ⥤ TopCat.{u}) : Prop :=
  ∃ e : ∀ ⦃i j : I⦄, i ≤ j → F.obj (op i) → F.obj (op j),
    (∀ (i : I) (x : F.obj (op i)), e le_rfl x = x) ∧
    (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : F.obj (op i)),
      e (hij.trans hjk) x = e hjk (e hij x)) ∧
    ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (F.map (homOfLE h).op)

/-- Definitional unfolding of `IsEpSystem`. -/
theorem isEpSystem_def {I : Type*} [Preorder I] (F : Iᵒᵖ ⥤ TopCat.{u}) :
    IsEpSystem F =
      (∃ e : ∀ ⦃i j : I⦄, i ≤ j → F.obj (op i) → F.obj (op j),
        (∀ (i : I) (x : F.obj (op i)), e le_rfl x = x) ∧
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : F.obj (op i)),
          e (hij.trans hjk) x = e hjk (e hij x)) ∧
        ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (F.map (homOfLE h).op)) := rfl

@[simp, grind =] theorem isEpSystem_iff {I : Type*} [Preorder I] {F : Iᵒᵖ ⥤ TopCat.{u}} :
    IsEpSystem F ↔
      ∃ e : ∀ ⦃i j : I⦄, i ≤ j → F.obj (op i) → F.obj (op j),
        (∀ (i : I) (x : F.obj (op i)), e le_rfl x = x) ∧
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : F.obj (op i)),
          e (hij.trans hjk) x = e hjk (e hij x)) ∧
        ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (F.map (homOfLE h).op) := Iff.rfl

/-- Every ep-system is a projection system. -/
theorem IsEpSystem.isProjectionSystem {I : Type*} [Preorder I] {F : Iᵒᵖ ⥤ TopCat.{u}}
    (hF : IsEpSystem F) : IsProjectionSystem F :=
  let ⟨e, _, _, hep⟩ := hF
  fun _ _ h ↦ ⟨e h, hep h⟩

/-- Every bonding map of an ep-system is an ep-projection. -/
theorem IsEpSystem.isEpProjection {I : Type*} [Preorder I] {F : Iᵒᵖ ⥤ TopCat.{u}}
    (hF : IsEpSystem F) ⦃i j : I⦄ (h : i ≤ j) : IsEpProjection (F.map (homOfLE h).op) :=
  hF.isProjectionSystem h

/-- A contravariant diagram $F \colon I^{\mathrm{op}} \to \mathbf{Top}$ is an ep-system if and
only if it arises by forgetting the embeddings from a covariant functor $G \colon I \to
\mathbf{Top}_{\mathrm{ep}}$ (`TopEpCat`), i.e., $G^{\mathrm{op}} \circ \mathrm{projFunctor} =
F$. -/
theorem isEpSystem_iff_exists_topEpCat {I : Type v} [Preorder I] (F : Iᵒᵖ ⥤ TopCat.{u}) :
    IsEpSystem F ↔ ∃ G : I ⥤ TopEpCat.{u}, G.op ⋙ TopEpCat.projFunctor = F := by
  refine ⟨fun ⟨e, he_id, he_comp, hep⟩ ↦ ?_, fun ⟨G, hG⟩ ↦ ?_⟩
  · refine ⟨{
      obj := fun i ↦ ⟨F.obj (op i)⟩
      map := fun {i j} φ ↦
        { emb := e (leOfHom φ)
          proj := F.map φ.op
          isEpPair := hep (leOfHom φ) }
      map_id := fun i ↦ TopEpCat.Hom.ext (funext (he_id i)) (funext fun x ↦ by
        change (F.map (𝟙 (op i))) x = x
        rw [F.map_id]
        rfl)
      map_comp := fun {i j k} φ ψ ↦ TopEpCat.Hom.ext
        (funext (he_comp (leOfHom φ) (leOfHom ψ))) (funext fun x ↦ by
          change (F.map (ψ.op ≫ φ.op)) x = F.map φ.op (F.map ψ.op x)
          rw [F.map_comp]
          rfl) }, ?_⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    simp only [Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
      TopEpCat.projFunctor_obj, TopEpCat.projFunctor_map]
    exact TopCat.ofHom_hom (F.map f)
  · subst hG
    refine ⟨fun ⦃i j⦄ h ↦ (G.map (homOfLE h)).emb, fun i x ↦ ?_, fun ⦃i j k⦄ hij hjk x ↦ ?_,
      fun ⦃i j⦄ h ↦ (G.map (homOfLE h)).isEpPair⟩
    · change (G.map (𝟙 i)).emb x = x
      rw [G.map_id]
      rfl
    · change (G.map (homOfLE hij ≫ homOfLE hjk)).emb x =
        (G.map (homOfLE hjk)).emb ((G.map (homOfLE hij)).emb x)
      rw [G.map_comp]
      rfl

/-- When every stage $F(i^{\mathrm{op}})$ is $T_0$, a diagram $F \colon I^{\mathrm{op}} \to
\mathbf{Top}$ is an ep-system if and only if every bonding map is an ep-projection
(`IsProjectionSystem`), because the associated embeddings are uniquely determined. -/
theorem isEpSystem_iff_isProjectionSystem_of_t0 {I : Type*} [Preorder I]
    (F : Iᵒᵖ ⥤ TopCat.{u}) [∀ i : Iᵒᵖ, T0Space (F.obj i)] :
    IsEpSystem F ↔ IsProjectionSystem F := by
  refine ⟨fun h ↦ h.isProjectionSystem, fun hF ↦ ?_⟩
  let e : ∀ ⦃i j : I⦄, i ≤ j → F.obj (op i) → F.obj (op j) := fun ⦃_ _⦄ h ↦ (hF h).choose
  have hep : ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (F.map (homOfLE h).op) :=
    fun ⦃_ _⦄ h ↦ (hF h).choose_spec
  refine ⟨e, fun i x ↦ ?_, fun ⦃i j k⦄ hij hjk x ↦ ?_, hep⟩
  · have hid_map : ⇑(ConcreteCategory.hom (F.map (homOfLE (le_refl i)).op)) = _root_.id := by
      ext y
      change (F.map (𝟙 (op i))) y = y
      rw [F.map_id]
      rfl
    have he₁ : IsEpPair (e le_rfl) (_root_.id : F.obj (op i) → F.obj (op i)) := by
      have htmp := hep (le_refl i)
      rwa [hid_map] at htmp
    exact congrFun (he₁.emb_unique (IsEpPair.id (F.obj (op i)))) x
  · have hcomp_map : ⇑(ConcreteCategory.hom (F.map (homOfLE (hij.trans hjk)).op)) =
        ⇑(ConcreteCategory.hom (F.map (homOfLE hij).op)) ∘
          ⇑(ConcreteCategory.hom (F.map (homOfLE hjk).op)) := by
      ext y
      change (F.map ((homOfLE hjk).op ≫ (homOfLE hij).op)) y =
        F.map (homOfLE hij).op (F.map (homOfLE hjk).op y)
      rw [F.map_comp]
      rfl
    have he₁ : IsEpPair (e (hij.trans hjk))
        (⇑(ConcreteCategory.hom (F.map (homOfLE hij).op)) ∘
          ⇑(ConcreteCategory.hom (F.map (homOfLE hjk).op))) := by
      have htmp := hep (hij.trans hjk)
      rwa [hcomp_map] at htmp
    exact congrFun (he₁.emb_unique ((hep hij).comp (hep hjk))) x

/-- An unbundled inverse system $(X_i, p_{i \le j})$ of topological spaces over a preorder $I$ is
a *projection inverse system* if every bonding map $p_{i \le j}$ is an ep-projection
(`IsEpProjection`). -/
def IsProjectionInverseSystem {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpProjection (p h)

/-- Definitional unfolding of `IsProjectionInverseSystem`. -/
theorem isProjectionInverseSystem_def {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) :
    IsProjectionInverseSystem p = (∀ ⦃i j : I⦄ (h : i ≤ j), IsEpProjection (p h)) := rfl

@[simp, grind =] theorem isProjectionInverseSystem_iff {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} :
    IsProjectionInverseSystem p ↔ ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpProjection (p h) := Iff.rfl

/-- An unbundled inverse system $(X_i, p_{i \le j})$ of topological spaces over a preorder $I$ is
an *ep-inverse system* if there exists a functorial family of embeddings
$e_{i \le j} \colon X_i \to X_j$ forming ep-pairs $(e_{i \le j}, p_{i \le j})$. -/
def IsEpInverseSystem {I : Type*} [Preorder I] {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) : Prop :=
  ∃ e : ∀ ⦃i j : I⦄, i ≤ j → X i → X j,
    (∀ (i : I) (x : X i), e le_rfl x = x) ∧
    (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
      e (hij.trans hjk) x = e hjk (e hij x)) ∧
    ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (p h)

/-- Definitional unfolding of `IsEpInverseSystem`. -/
theorem isEpInverseSystem_def {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) :
    IsEpInverseSystem p =
      (∃ e : ∀ ⦃i j : I⦄, i ≤ j → X i → X j,
        (∀ (i : I) (x : X i), e le_rfl x = x) ∧
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
          e (hij.trans hjk) x = e hjk (e hij x)) ∧
        ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (p h)) := rfl

@[simp, grind =] theorem isEpInverseSystem_iff {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} :
    IsEpInverseSystem p ↔
      ∃ e : ∀ ⦃i j : I⦄, i ≤ j → X i → X j,
        (∀ (i : I) (x : X i), e le_rfl x = x) ∧
        (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
          e (hij.trans hjk) x = e hjk (e hij x)) ∧
        ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (p h) := Iff.rfl

/-- Every ep-inverse system is a projection inverse system. -/
theorem IsEpInverseSystem.isProjectionInverseSystem {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp : IsEpInverseSystem p) : IsProjectionInverseSystem p :=
  let ⟨e, _, _, hep⟩ := hp
  fun _ _ h ↦ ⟨e h, hep h⟩

/-- Every bonding map of an ep-inverse system is an ep-projection. -/
theorem IsEpInverseSystem.isEpProjection {I : Type*} [Preorder I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp : IsEpInverseSystem p) ⦃i j : I⦄ (h : i ≤ j) : IsEpProjection (p h) :=
  hp.isProjectionInverseSystem h

/-- When every stage $X_i$ is $T_0$, an ordinary projective system $(X_i, p_{i \le j})$ is an
ep-inverse system if and only if every bonding map $p_{i \le j}$ is an ep-projection
(`IsProjectionInverseSystem`). -/
theorem isEpInverseSystem_iff_isProjectionInverseSystem_of_t0 {I : Type*} [Preorder I]
    {X : I → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T0Space (X i)]
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i)
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x)) :
    IsEpInverseSystem p ↔ IsProjectionInverseSystem p := by
  refine ⟨fun h ↦ h.isProjectionInverseSystem, fun hp ↦ ?_⟩
  let e : ∀ ⦃i j : I⦄, i ≤ j → X i → X j := fun ⦃_ _⦄ h ↦ (hp h).choose
  have hep : ∀ ⦃i j : I⦄ (h : i ≤ j), IsEpPair (e h) (p h) := fun ⦃_ _⦄ h ↦ (hp h).choose_spec
  refine ⟨e, fun i x ↦ ?_, fun ⦃i j k⦄ hij hjk x ↦ ?_, hep⟩
  · have hid_map : p (le_refl i) = _root_.id := funext (hp_id i)
    have he₁ : IsEpPair (e le_rfl) (_root_.id : X i → X i) := by
      have htmp := hep (le_refl i)
      rwa [hid_map] at htmp
    exact congrFun (he₁.emb_unique (IsEpPair.id (X i))) x
  · have hcomp_map : p (hij.trans hjk) = p hij ∘ p hjk := funext (hp_comp hij hjk)
    have he₁ : IsEpPair (e (hij.trans hjk)) (p hij ∘ p hjk) := by
      have htmp := hep (hij.trans hjk)
      rwa [hcomp_map] at htmp
    exact congrFun (he₁.emb_unique ((hep hij).comp (hep hjk))) x

@[grind =] theorem isProjectionSystem_projectiveSystemFunctor_iff {I : Type v} [Preorder I]
    (X : I → Type u) [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i)
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) :
    IsProjectionSystem (projectiveSystemFunctor X p hp_id hp_comp hp_cont) ↔
      IsProjectionInverseSystem p := Iff.rfl

@[grind =] theorem isEpSystem_projectiveSystemFunctor_iff {I : Type v} [Preorder I]
    (X : I → Type u) [∀ i, TopologicalSpace (X i)] (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i)
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) :
    IsEpSystem (projectiveSystemFunctor X p hp_id hp_comp hp_cont) ↔
      IsEpInverseSystem p := Iff.rfl

end SteenrodAndEpPairs

/-! ### 4. Identity-Bonding Projective Systems -/

section IdBonding

/-- Given a fixed underlying type $E$ and topologies $\tau_i$ on $E$ becoming finer with $i$
(`i ≤ j → τ j ≤ τ i` in Mathlib's order), `idBondingDiagram` is the projective system
$I^{\mathrm{op}} \to \mathbf{Top}$ with stages $(E, \tau_i)$ and identity bonding maps. -/
def idBondingDiagram {I : Type v} [Preorder I] {E : Type u}
    (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) : Iᵒᵖ ⥤ TopCat.{u} where
  obj i := @TopCat.of E (τ i.unop)
  map {i j} φ := @TopCat.ofHom E E (τ i.unop) (τ j.unop)
    (@ContinuousMap.mk E E (τ i.unop) (τ j.unop) _root_.id
      (continuous_id_iff_le.mpr (hτ (leOfHom φ.unop))))

@[simp] theorem idBondingDiagram_obj {I : Type v} [Preorder I] {E : Type u}
    (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) (i : Iᵒᵖ) :
    (idBondingDiagram τ hτ).obj i = @TopCat.of E (τ i.unop) := rfl

/-- The bonding morphisms of `idBondingDiagram` act as the identity on `E`. -/
theorem idBondingDiagram_map_apply {I : Type v} [Preorder I] {E : Type u}
    (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i)
    {i j : Iᵒᵖ} (φ : i ⟶ j) (x : E) : (idBondingDiagram τ hτ).map φ x = x := rfl

/-- Cone over `idBondingDiagram τ hτ` with vertex $(E, \bigwedge_{i \in I} \tau_i)$ and identity
projections. -/
def idBondingCone {I : Type v} [Preorder I] {E : Type u}
    (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) :
    Cone (idBondingDiagram τ hτ) where
  pt := @TopCat.of E (⨅ i, τ i)
  π :=
    { app := fun i ↦ @TopCat.ofHom E E (⨅ k, τ k) (τ i.unop)
        (@ContinuousMap.mk E E (⨅ k, τ k) (τ i.unop) _root_.id
          (continuous_id_iff_le.mpr (iInf_le τ i.unop)))
      naturality := fun _ _ _ ↦ rfl }

@[simp] theorem idBondingCone_pt {I : Type v} [Preorder I] {E : Type u}
    (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) :
    (idBondingCone τ hτ).pt = @TopCat.of E (⨅ i, τ i) := rfl

/-- The cone projections of `idBondingCone` act as the identity on `E`. -/
theorem idBondingCone_π_app_apply {I : Type v} [Preorder I] {E : Type u}
    (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) (i : Iᵒᵖ) (x : E) :
    (idBondingCone τ hτ).π.app i x = x := rfl

/-- Over any nonempty directed preorder $I$, `idBondingCone τ hτ` is a limit cone in `TopCat.{u}`
with vertex $(E, \bigwedge_{i \in I} \tau_i)$ (the coarsest topology finer than every $\tau_i$). -/
noncomputable def isLimitIdBondingCone {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {E : Type u} (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) :
    IsLimit (idBondingCone τ hτ) := by
  let i₀ : I := Classical.arbitrary I
  have hconst : ∀ (s : Cone (idBondingDiagram τ hτ)) (i : I) (y : s.pt),
      (s.π.app (op i)).hom y = (s.π.app (op i₀)).hom y := fun s i y ↦ by
    obtain ⟨k, hik, hi₀k⟩ := exists_ge_ge i i₀
    have h₁ : (s.π.app (op k)).hom y = (s.π.app (op i)).hom y :=
      ConcreteCategory.congr_hom (s.w (homOfLE hik).op) y
    have h₂ : (s.π.app (op k)).hom y = (s.π.app (op i₀)).hom y :=
      ConcreteCategory.congr_hom (s.w (homOfLE hi₀k).op) y
    exact h₁.symm.trans h₂
  exact
    { lift := fun s ↦ @TopCat.ofHom s.pt E s.pt.str (⨅ i, τ i)
        (@ContinuousMap.mk s.pt E s.pt.str (⨅ i, τ i) (fun y ↦ (s.π.app (op i₀)).hom y)
          (continuous_iInf_rng.mpr fun i ↦ by
            have hfun : (fun y : s.pt ↦ (s.π.app (op i₀)).hom y) =
                fun y : s.pt ↦ (s.π.app (op i)).hom y := funext fun y ↦ (hconst s i y).symm
            rw [hfun]; exact (s.π.app (op i)).hom.continuous))
      fac := fun s j ↦ by ext y; exact (hconst s j.unop y).symm
      uniq := fun s m hm ↦ by ext y; exact ConcreteCategory.congr_hom (hm (op i₀)) y }

/-- Canonical homeomorphism between $(E, \bigwedge_{i \in I} \tau_i)$ and the concrete
`Topology.DirectedInverseLimit` of `idBondingDiagram τ hτ`. -/
noncomputable def homeomorphIdBondingDirectedInverseLimit
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {E : Type u} (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i) :
    (idBondingCone τ hτ).pt ≃ₜ Topology.DirectedInverseLimit
      (fun i : I ↦ (idBondingDiagram τ hτ).obj (op i))
      (fun ⦃_ _⦄ h ↦ (idBondingDiagram τ hτ).map (homOfLE h).op) :=
  PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit (isLimitIdBondingCone τ hτ)

@[grind =] theorem homeomorphIdBondingDirectedInverseLimit_apply
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {E : Type u} (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i)
    (x : (idBondingCone τ hτ).pt) (i : I) :
    (homeomorphIdBondingDirectedInverseLimit τ hτ x).1 i = x := rfl

/-- Inverse evaluation of `homeomorphIdBondingDirectedInverseLimit` at any stage `i : I`. -/
theorem homeomorphIdBondingDirectedInverseLimit_symm_apply
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {E : Type u} (τ : I → TopologicalSpace E) (hτ : ∀ ⦃i j : I⦄, i ≤ j → τ j ≤ τ i)
    (y : Topology.DirectedInverseLimit (fun i : I ↦ (idBondingDiagram τ hτ).obj (op i))
      (fun ⦃_ _⦄ h ↦ (idBondingDiagram τ hτ).map (homOfLE h).op)) (i : I) :
    (homeomorphIdBondingDirectedInverseLimit τ hτ).symm y = y.1 i := by
  change (idBondingCone τ hτ).π.app (op i)
    ((PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit (isLimitIdBondingCone τ hτ)).symm y) =
      y.1 i
  exact PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit_symm_apply
    (isLimitIdBondingCone τ hτ) y (op i)

end IdBonding

end Papers.arxiv_2404_18614
