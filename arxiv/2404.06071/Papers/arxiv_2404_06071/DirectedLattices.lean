module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Bezhanishvili, James Madden, M.
   Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland, "Subfitness in distributive
   (semi)lattices", arXiv:2404.06071, https://arxiv.org/abs/2404.06071, DOI:
   https://doi.org/10.1007/s00233-025-10506-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Semilattice.Distributive
public import PaperLib.RingTheory.Spectrum.Maximal
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.WithTopology

import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.RingTheory.Jacobson.FiniteType

/-!
# Subfit Elements in Distributive Lattices and Frames

This module formalizes the topological and ring-theoretic separation characterizations from
Section 1 and the constructive bounded distributive lattice and frame theorems from Section 2 of
Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, and Joanne Walters-Wayland,
*Subfitness in distributive (semi)lattices* (`subfit.tex`,
`arXiv:2404.06071`).

## Main declarations

- **Topological subfitness and $T_D$ separation (`TopologicalSpace`)**:
  - `TopologicalSpace.Opens.isJoinSubfit_iff_forall_isLocallyClosed`,
    `TopologicalSpace.Opens.isSubfitFrame_iff_forall_isLocallyClosed`: a topology `Opens X` is
    join-subfit if and only if every nonempty locally closed subset of `X` contains a nonempty
    closed subset.
  - `TopologicalSpace.IsTDSpace`, `TopologicalSpace.isTDSpace_iff`,
    `TopologicalSpace.isTDSpace_iff_forall_isClosed_closure_diff_singleton`: the $T_D$ separation
    axiom (every singleton is locally closed, equivalently every derived set
    $\overline{\{x\}} \setminus \{x\}$ is closed), with `T1Space → IsTDSpace → T0Space`.
  - `TopologicalSpace.t1Space_iff_isTDSpace_and_isJoinSubfit_opens`,
    `TopologicalSpace.t1Space_iff_forall_isLocallyClosed_singleton_and_isJoinSubfit_opens`: a
    topological space is $T_1$ if and only if it is $T_D$ and its open-set lattice is join-subfit,
    accompanied by sharpness benchmarks on `ℝ`, Sierpiński space `Prop`, and indiscrete `Bool`.
- **Radical-ideal frames and Simmons's Jacobson-ring theorem (`Ideal`, `PrimeSpectrum`,
  `MaximalSpectrum`)**:
  - `Ideal.RadicalIdeal`: bundled radical ideals of a commutative ring `R`, equipped with
    `SetLike`, `CompleteLattice`, `Order.Frame`, and the Zariski open-locus order isomorphism
    `Ideal.RadicalIdeal.orderIsoOpensPrimeSpectrum : RadicalIdeal R ≃o Opens (PrimeSpectrum R)`.
  - `PrimeSpectrum.isJoinSubfit_opens_iff_jacobsonSpace`,
    `Ideal.RadicalIdeal.isJoinSubfit_iff_isJacobsonRing`,
    `Ideal.RadicalIdeal.isSubfitFrame_iff_isJacobsonRing`,
    `Ideal.RadicalIdeal.isJoinSubfit_iff_forall_eq_sInf_isMaximal`: Simmons's equivalence between
    join-subfitness of the frame of radical ideals and the Jacobson property of `R`.
  - `Ideal.RadicalIdeal.isJoinSubfit_of_finiteType`,
    `RingHom.FiniteType.isJoinSubfit_radicalIdeal`,
    `RingHom.FiniteType.isMaximalContracting`,
    `MaximalSpectrum.comapOfRingHomFiniteType`,
    `Ideal.RadicalIdeal.isJoinSubfit_and_comap_maximalSpectrum_of_finiteType`: finitely generated
    algebras over a Jacobson ring have join-subfit radical-ideal frames and functorial maximal
    ideal spectra, alongside positive and negative ring benchmarks on `ℤ` and
    `Localization.AtPrime (Ideal.span {(2 : ℤ)})`.
- **Directedness of join-subfit elements in bounded distributive lattices and frames (`Order`)**:
  - `Order.isJoinSubfit_of_sup_eq_top`, `Order.isMeetSubfit_of_inf_eq_bot`: constructive unit-join
    reduction showing that a bounded distributive lattice covered by two join-subfit elements is
    join-subfit (and dually for meet-subfit elements meeting to `⊥`).
  - `Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder`,
    `Order.isPFilter_setOf_isMeetSubfitElem_of_boundedOrder`,
    `Order.Frame.isIdeal_setOf_isJoinSubfitElem`: the join-subfit elements of any bounded
    distributive lattice or frame form an order ideal, together with a non-degenerate finite frame
    benchmark on `Bool × Fin 3` (`Order.bot_lt_joinSubfitIdeal_bool_prod_fin_three`,
    `Order.joinSubfitIdeal_lt_top_bool_prod_fin_three`,
    `Order.incomparable_sup_mem_joinSubfitIdeal_bool_prod_fin_three`).

## Source correspondence

- `subfit.tex`:
  - Section 1 (`subfit.tex:279–302, 310–350`): Pierce semigroup subfitness, join- and meet-subfit
    elements, distributive semilattices, the six-element non-distributive lattice counterexample,
    and ideal subfitness correspond to `Semigroup.IsSubfitWith`, `Order.IsJoinSubfit`,
    `Order.IsMeetSubfit`, `Order.IsJoinSubfitElem`, `Order.IsMeetSubfitElem`,
    `Order.IsDistribSup`, `Order.IsDistribInf`, `Order.NonDistribSixElem`, and
    `Order.IsIdeallySubfit`.
  - Section 1 (`subfit.tex:304–305`): locally closed characterization of join-subfit topologies and
    decomposition of $T_1$ into $T_D$ plus join-subfitness correspond to
    `TopologicalSpace.Opens.isJoinSubfit_iff_forall_isLocallyClosed`,
    `TopologicalSpace.Opens.isSubfitFrame_iff_forall_isLocallyClosed`,
    `TopologicalSpace.IsTDSpace`,
    `TopologicalSpace.t1Space_iff_isTDSpace_and_isJoinSubfit_opens`, and
    `TopologicalSpace.t1Space_iff_forall_isLocallyClosed_singleton_and_isJoinSubfit_opens`.
  - Section 1 (`subfit.tex:305–308`): radical-ideal frame, Simmons's Jacobson-ring theorem, and
    finitely generated Jacobson algebra maximal-spectrum functoriality correspond to
    `Ideal.RadicalIdeal`, `Ideal.RadicalIdeal.instFrame`,
    `Ideal.RadicalIdeal.orderIsoOpensPrimeSpectrum`,
    `Ideal.RadicalIdeal.isJoinSubfit_iff_isJacobsonRing`,
    `Ideal.RadicalIdeal.isJoinSubfit_iff_forall_eq_sInf_isMaximal`,
    `Ideal.RadicalIdeal.isJoinSubfit_of_finiteType`,
    `MaximalSpectrum.comapOfRingHomFiniteType`, and
    `Ideal.RadicalIdeal.isJoinSubfit_and_comap_maximalSpectrum_of_finiteType`.
  - Section 2 (`\label{secLattice}`, `subfit.tex:359–464`):
    - Unit-join reduction (`subfit.tex:371`): `Order.isJoinSubfit_of_sup_eq_top`.
    - `\label{SubfitIsJoinStableInDLat}` (`subfit.tex:366–408`):
      `Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder` (alongside `Order.IsJoinSubfitElem.sup`
      and `Order.joinSubfitIdeal`).
    - Unlabelled frame corollary (`subfit.tex:461–463`):
      `Order.Frame.isIdeal_setOf_isJoinSubfitElem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_06071

open PaperLib

/-! ### 1. Join-subfit topologies and the $T_D$ separation axiom -/

namespace TopologicalSpace

section OpensJoinSubfit

variable {X : Type*} [TopologicalSpace X]

/-- A topology `TopologicalSpace.Opens X`, viewed as a join-semilattice with top, is join-subfit if
and only if every nonempty locally closed subset of `X` contains a nonempty closed subset. -/
theorem Opens.isJoinSubfit_iff_forall_isLocallyClosed :
    Order.IsJoinSubfit (TopologicalSpace.Opens X) ↔
      ∀ ⦃S : Set X⦄, S.Nonempty → IsLocallyClosed S →
        ∃ F : Set X, F.Nonempty ∧ IsClosed F ∧ F ⊆ S := by
  rw [Order.isJoinSubfit_iff_exists_sup_eq_top_and_lt_top]
  refine ⟨fun h S hSne hSlc ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨U, Z, hU, hZ, rfl⟩ := hSlc
    let u : TopologicalSpace.Opens X := ⟨U, hU⟩
    let v : TopologicalSpace.Opens X := ⟨Zᶜ, hZ.isOpen_compl⟩
    have huv : ¬ u ≤ v := by
      obtain ⟨x, hxU, hxZ⟩ := hSne
      exact fun hle ↦ (hle hxU) hxZ
    obtain ⟨w, huw, hvw⟩ := h huv
    have hwU : (w : Set X)ᶜ ⊆ U := fun y hy ↦ by
      have hy_univ : y ∈ (u ⊔ w : TopologicalSpace.Opens X) := huw.symm ▸ trivial
      exact hy_univ.resolve_right hy
    have hFne : (Z ∩ (w : Set X)ᶜ).Nonempty := by
      by_contra hFempty
      refine hvw.ne (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y ↦ ?_))
      by_cases hyw : y ∈ (w : Set X)
      · exact Or.inr hyw
      · by_cases hyZ : y ∈ Z
        · exact False.elim (hFempty ⟨y, hyZ, hyw⟩)
        · exact Or.inl hyZ
    exact ⟨Z ∩ (w : Set X)ᶜ, hFne, hZ.inter w.isOpen.isClosed_compl,
      fun y ⟨hyZ, hyw⟩ ↦ ⟨hwU hyw, hyZ⟩⟩
  · obtain ⟨x, hxu, hxv⟩ := Set.not_subset.mp huv
    have hSne : ((u : Set X) ∩ (v : Set X)ᶜ).Nonempty := ⟨x, hxu, hxv⟩
    have hSlc : IsLocallyClosed ((u : Set X) ∩ (v : Set X)ᶜ) :=
      ⟨u, (v : Set X)ᶜ, u.isOpen, v.isOpen.isClosed_compl, rfl⟩
    obtain ⟨F, ⟨p, hpF⟩, hFcl, hFS⟩ := h hSne hSlc
    refine ⟨⟨Fᶜ, hFcl.isOpen_compl⟩, ?_, lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
    · refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y ↦ ?_)
      by_cases hyF : y ∈ F
      · exact Or.inl (hFS hyF).1
      · exact Or.inr hyF
    · have hp_univ : p ∈ (v ⊔ ⟨Fᶜ, hFcl.isOpen_compl⟩ : TopologicalSpace.Opens X) :=
        htop.symm ▸ trivial
      exact hp_univ.elim (fun hpv ↦ (hFS hpF).2 hpv) (fun hpnF ↦ hpnF hpF)

/-- Frame-subfitness of `TopologicalSpace.Opens X` is equivalent to every nonempty locally closed
subset of `X` containing a nonempty closed subset. -/
theorem Opens.isSubfitFrame_iff_forall_isLocallyClosed :
    Order.IsSubfitFrame (TopologicalSpace.Opens X) ↔
      ∀ ⦃S : Set X⦄, S.Nonempty → IsLocallyClosed S →
        ∃ F : Set X, F.Nonempty ∧ IsClosed F ∧ F ⊆ S := by
  rw [Order.isSubfitFrame_iff_isJoinSubfit, Opens.isJoinSubfit_iff_forall_isLocallyClosed]

/-- Every Jacobson topological space has a join-subfit open-set lattice. -/
instance Opens.instIsJoinSubfitOfJacobsonSpace [JacobsonSpace X] :
    Order.IsJoinSubfit (TopologicalSpace.Opens X) :=
  Opens.isJoinSubfit_iff_forall_isLocallyClosed.mpr fun _ hSne hSlc ↦
    let ⟨x, hxS, hxcl⟩ := nonempty_inter_closedPoints hSne hSlc
    ⟨{x}, Set.singleton_nonempty x, hxcl, Set.singleton_subset_iff.mpr hxS⟩

/-- Every $T_1$ topological space has a join-subfit open-set lattice. -/
instance Opens.instIsJoinSubfitOfT1Space [T1Space X] :
    Order.IsJoinSubfit (TopologicalSpace.Opens X) :=
  inferInstance

end OpensJoinSubfit

section TDSeparation

/-- A topological space `X` satisfies the $T_D$ separation axiom if every singleton subset `{x}` of
`X` is locally closed. -/
class IsTDSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every singleton subset of a $T_D$ space is locally closed. -/
  isLocallyClosed_singleton : ∀ x : X, IsLocallyClosed ({x} : Set X)

variable {X : Type*} [TopologicalSpace X]

@[grind =] theorem isTDSpace_iff :
    IsTDSpace X ↔ ∀ x : X, IsLocallyClosed ({x} : Set X) :=
  ⟨fun h ↦ h.isLocallyClosed_singleton, fun h ↦ ⟨h⟩⟩

/-- A topological space `X` is a $T_D$ space if and only if for every `x : X`, the derived set
`closure {x} \ {x}` is closed in `X`. -/
theorem isTDSpace_iff_forall_isClosed_closure_diff_singleton :
    IsTDSpace X ↔ ∀ x : X, IsClosed (closure ({x} : Set X) \ {x}) := by
  rw [isTDSpace_iff]
  refine forall_congr' fun x ↦ ?_
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff]

/-- Every $T_1$ space satisfies the $T_D$ separation axiom. -/
instance instIsTDSpaceOfT1Space [T1Space X] : IsTDSpace X where
  isLocallyClosed_singleton x := (isClosed_singleton (x := x)).isLocallyClosed

/-- Every $T_D$ space satisfies the Kolmogorov $T_0$ separation axiom. -/
instance IsTDSpace.toT0Space [IsTDSpace X] : T0Space X :=
  ⟨fun x y hxy ↦ by
    obtain ⟨U, Z, hU, hZ, hUZ⟩ := IsTDSpace.isLocallyClosed_singleton x
    have hxUZ : x ∈ U ∩ Z := hUZ ▸ Set.mem_singleton x
    have hyU : y ∈ U := mem_of_mem_nhds (hxy.nhds_eq ▸ hU.mem_nhds hxUZ.1)
    have hyZ : y ∈ Z := by
      by_contra hynZ
      have hxZc : x ∈ Zᶜ := mem_of_mem_nhds (hxy.nhds_eq.symm ▸ hZ.isOpen_compl.mem_nhds hynZ)
      exact hxZc hxUZ.2
    have hyx : y ∈ ({x} : Set X) := hUZ.symm ▸ ⟨hyU, hyZ⟩
    exact (Set.mem_singleton_iff.mp hyx).symm⟩

/-- A topological space `X` is $T_1$ if and only if `X` is $T_D$ and its open-set lattice
`TopologicalSpace.Opens X` is join-subfit. -/
theorem t1Space_iff_isTDSpace_and_isJoinSubfit_opens :
    T1Space X ↔ IsTDSpace X ∧ Order.IsJoinSubfit (TopologicalSpace.Opens X) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨hTD, hSub⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨F, hFne, hFcl, hFsub⟩ :=
    (Opens.isJoinSubfit_iff_forall_isLocallyClosed.mp hSub)
      (Set.singleton_nonempty x) (hTD.isLocallyClosed_singleton x)
  rwa [(Set.Nonempty.subset_singleton_iff hFne).mp hFsub] at hFcl

/-- Unbundled characterization of `T1Space X` via locally closed singletons and join-subfitness of
`TopologicalSpace.Opens X`. -/
theorem t1Space_iff_forall_isLocallyClosed_singleton_and_isJoinSubfit_opens :
    T1Space X ↔
      (∀ x : X, IsLocallyClosed ({x} : Set X)) ∧
        Order.IsJoinSubfit (TopologicalSpace.Opens X) := by
  rw [t1Space_iff_isTDSpace_and_isJoinSubfit_opens, isTDSpace_iff]

end TDSeparation

section TopologicalBenchmarks

/-- The Euclidean line `ℝ` has a join-subfit open-set lattice. -/
theorem isJoinSubfit_opens_real : Order.IsJoinSubfit (TopologicalSpace.Opens ℝ) :=
  inferInstance

/-- The Euclidean line `ℝ` satisfies `TopologicalSpace.IsTDSpace`. -/
theorem isTDSpace_real : IsTDSpace ℝ :=
  inferInstance

/-- Sierpiński space `Prop` satisfies `TopologicalSpace.IsTDSpace`: `{True}` is open and `{False}`
is closed, so every singleton is locally closed. -/
instance instIsTDSpaceProp : IsTDSpace Prop where
  isLocallyClosed_singleton p := by
    by_cases hp : p
    · rw [eq_true hp]
      exact isOpen_singleton_true.isLocallyClosed
    · rw [eq_false hp]
      have hFalse : ({False} : Set Prop) = ({True} : Set Prop)ᶜ := by
        ext q
        by_cases hq : q <;> simp [hq]
      rw [hFalse]
      exact isOpen_singleton_true.isClosed_compl.isLocallyClosed

/-- The open-set lattice `TopologicalSpace.Opens Prop` of Sierpiński space is not join-subfit. -/
theorem not_isJoinSubfit_opens_prop : ¬ Order.IsJoinSubfit (TopologicalSpace.Opens Prop) := by
  intro hSub
  have hT1 : T1Space Prop :=
    t1Space_iff_isTDSpace_and_isJoinSubfit_opens.mpr ⟨inferInstance, hSub⟩
  have ho : IsOpen ({True}ᶜ : Set Prop) := @isOpen_compl_singleton Prop _ hT1 True
  have hmem : ({True}ᶜ : Set Prop) ∈ nhds False := ho.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  have htrue : True ∈ ({True}ᶜ : Set Prop) := hmem.symm ▸ trivial
  simp at htrue

/-- Sharpness witness for `t1Space_iff_isTDSpace_and_isJoinSubfit_opens`: Sierpiński space `Prop` is
both `IsTDSpace` and `T0Space`, yet its open-set lattice is not join-subfit and `Prop` is not
`T1Space`. -/
theorem isTDSpace_and_not_isJoinSubfit_opens_prop :
    IsTDSpace Prop ∧ T0Space Prop ∧
      ¬ Order.IsJoinSubfit (TopologicalSpace.Opens Prop) ∧ ¬ T1Space Prop :=
  ⟨inferInstance, inferInstance, not_isJoinSubfit_opens_prop,
    fun hT1 ↦ not_isJoinSubfit_opens_prop (@Opens.instIsJoinSubfitOfT1Space Prop _ hT1)⟩

/-- Complementary sharpness witness on the two-point indiscrete space `WithTopology Bool ⊤`: its
open-set lattice is join-subfit (every nonempty locally closed subset equals `Set.univ`), while
`WithTopology Bool ⊤` is not `IsTDSpace`. -/
theorem isJoinSubfit_opens_and_not_isTDSpace_withTopology_top_bool :
    Order.IsJoinSubfit (TopologicalSpace.Opens (WithTopology Bool ⊤)) ∧
      ¬ IsTDSpace (WithTopology Bool ⊤) := by
  refine ⟨Opens.isJoinSubfit_iff_forall_isLocallyClosed.mpr ?_, fun hTD ↦ ?_⟩
  · rintro S ⟨x, hxS⟩ ⟨U, Z, hU, hZ, rfl⟩
    rcases (IndiscreteTopology.isOpen_iff U).mp hU with rfl | rfl
    · exact False.elim hxS.1
    · rcases (IndiscreteTopology.isClosed_iff Z).mp hZ with rfl | rfl
      · exact False.elim hxS.2
      · exact ⟨Set.univ, ⟨x, trivial⟩, isClosed_univ, by simp⟩
  · have hT0 : T0Space (WithTopology Bool ⊤) := @IsTDSpace.toT0Space (WithTopology Bool ⊤) _ hTD
    have hsub : Subsingleton (WithTopology Bool ⊤) :=
      (@subsingleton_iff_indiscreteTopology (WithTopology Bool ⊤) _ hT0).mpr inferInstance
    exact Bool.false_ne_true
      (WithTopology.toTopology_injective ⊤
        (Subsingleton.elim (WithTopology.toTopology ⊤ false) (WithTopology.toTopology ⊤ true)))

end TopologicalBenchmarks

end TopologicalSpace

/-! ### 2. The frame of radical ideals and Simmons's Jacobson-ring theorem -/

namespace PrimeSpectrum

/-- For any commutative ring `R`, the Zariski open-set lattice `Opens (PrimeSpectrum R)` is
join-subfit if and only if `PrimeSpectrum R` is a Jacobson space. -/
theorem isJoinSubfit_opens_iff_jacobsonSpace {R : Type*} [CommRing R] :
    Order.IsJoinSubfit (TopologicalSpace.Opens (PrimeSpectrum R)) ↔
      JacobsonSpace (PrimeSpectrum R) := by
  refine ⟨fun hSub ↦ jacobsonSpace_iff_locallyClosed.mpr fun S hSne hSlc ↦ ?_,
    fun _ ↦ inferInstance⟩
  obtain ⟨F, hFne, hFcl, hFS⟩ :=
    (TopologicalSpace.Opens.isJoinSubfit_iff_forall_isLocallyClosed.mp hSub) hSne hSlc
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal F).mp hFcl
  have hIne : I ≠ ⊤ := fun htop ↦ by
    rw [htop, Submodule.top_coe, PrimeSpectrum.zeroLocus_univ] at hFne
    exact Set.not_nonempty_empty hFne
  obtain ⟨m, hm_max, hIm⟩ := I.exists_le_maximal hIne
  let p : PrimeSpectrum R := ⟨m, hm_max.isPrime⟩
  have hpZ : p ∈ PrimeSpectrum.zeroLocus (I : Set R) := hIm
  exact ⟨p, hFS hpZ,
    mem_closedPoints_iff.mpr ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr hm_max)⟩

end PrimeSpectrum

namespace Ideal

/-- Bundled radical ideal of a commutative ring `R`, consisting of an ideal `asIdeal : Ideal R`
together with a proof `asIdeal.IsRadical`. -/
@[ext]
structure RadicalIdeal (R : Type*) [CommRing R] where
  /-- Underlying ideal of `R`. -/
  asIdeal : Ideal R
  /-- Radicality of the underlying ideal (`asIdeal.radical = asIdeal`). -/
  isRadical' : asIdeal.IsRadical

namespace RadicalIdeal

section LatticeAndFrame

variable {R : Type*} [CommRing R]

/-- Radicality of the underlying ideal `I.asIdeal`. -/
theorem isRadical (I : RadicalIdeal R) : I.asIdeal.IsRadical :=
  I.isRadical'

/-- `SetLike` membership structure on `Ideal.RadicalIdeal R`. -/
instance instSetLike : SetLike (RadicalIdeal R) R where
  coe I := (I.asIdeal : Set R)
  coe_injective _ _ h := RadicalIdeal.ext (SetLike.coe_injective h)

@[simp] theorem coe_asIdeal (I : RadicalIdeal R) :
    (I.asIdeal : Set R) = (I : Set R) := rfl

@[simp, grind =] theorem mem_asIdeal {I : RadicalIdeal R} {r : R} :
    r ∈ I.asIdeal ↔ r ∈ I := Iff.rfl

@[simp, grind =] theorem mem_mk {I : Ideal R} {hI : I.IsRadical} {r : R} :
    r ∈ (⟨I, hI⟩ : RadicalIdeal R) ↔ r ∈ I := Iff.rfl

/-- `RadicalIdeal.asIdeal` is injective. -/
theorem asIdeal_injective : Function.Injective (asIdeal (R := R)) :=
  fun _ _ ↦ RadicalIdeal.ext

/-- Partial order on `Ideal.RadicalIdeal R` induced by ideal inclusion. -/
instance instPartialOrder : PartialOrder (RadicalIdeal R) :=
  PartialOrder.lift (asIdeal (R := R)) asIdeal_injective

@[simp, grind =] theorem asIdeal_le_asIdeal {I J : RadicalIdeal R} :
    I.asIdeal ≤ J.asIdeal ↔ I ≤ J := Iff.rfl

@[simp, grind =] theorem asIdeal_lt_asIdeal {I J : RadicalIdeal R} :
    I.asIdeal < J.asIdeal ↔ I < J := Iff.rfl

/-- Radicalization map sending any `I : Ideal R` to `⟨I.radical, Ideal.radical_isRadical I⟩`. -/
def ofIdeal (I : Ideal R) : RadicalIdeal R :=
  ⟨I.radical, Ideal.radical_isRadical I⟩

/-- Unfolding equation for `Ideal.RadicalIdeal.ofIdeal`. -/
theorem ofIdeal_def (I : Ideal R) :
    ofIdeal I = ⟨I.radical, Ideal.radical_isRadical I⟩ := rfl

@[simp, grind =] theorem ofIdeal_asIdeal (I : Ideal R) :
    (ofIdeal I).asIdeal = I.radical := rfl

@[simp] theorem ofIdeal_asIdeal_self (I : RadicalIdeal R) :
    ofIdeal I.asIdeal = I :=
  RadicalIdeal.ext I.isRadical.radical

@[simp, grind =] theorem ofIdeal_le_iff {I : Ideal R} {J : RadicalIdeal R} :
    ofIdeal I ≤ J ↔ I ≤ J.asIdeal :=
  J.isRadical.radical_le_iff

variable (R) in
/-- Galois insertion `(RadicalIdeal.ofIdeal, RadicalIdeal.asIdeal)` between `Ideal R` and
`Ideal.RadicalIdeal R`. -/
def giOfIdeal :
    GaloisInsertion (ofIdeal (R := R)) (asIdeal (R := R)) where
  choice I hI := ⟨I, hI⟩
  gc _ _ := ofIdeal_le_iff
  le_l_u _ := Ideal.le_radical
  choice_eq _ hI := RadicalIdeal.ext (le_antisymm Ideal.le_radical hI)

variable (R) in
/-- Unfolding equation for `Ideal.RadicalIdeal.giOfIdeal`. -/
theorem giOfIdeal_def :
    giOfIdeal R =
      { choice := fun I hI ↦ ⟨I, hI⟩
        gc := fun _ _ ↦ ofIdeal_le_iff
        le_l_u := fun _ ↦ Ideal.le_radical
        choice_eq := fun _ hI ↦ RadicalIdeal.ext (le_antisymm Ideal.le_radical hI) } := rfl

/-- Complete lattice structure on `Ideal.RadicalIdeal R`, with meets given by ideal intersection and
joins given by the radical of ideal sums. -/
instance instCompleteLattice : CompleteLattice (RadicalIdeal R) :=
  { instPartialOrder with
    sup I J := ofIdeal (I.asIdeal ⊔ J.asIdeal)
    le_sup_left _ _ := le_sup_left.trans Ideal.le_radical
    le_sup_right _ _ := le_sup_right.trans Ideal.le_radical
    sup_le _ _ _ hIK hJK := ofIdeal_le_iff.mpr (sup_le hIK hJK)
    inf I J := ⟨I.asIdeal ⊓ J.asIdeal, I.isRadical.inf J.isRadical⟩
    inf_le_left I J := inf_le_left (a := I.asIdeal) (b := J.asIdeal)
    inf_le_right I J := inf_le_right (a := I.asIdeal) (b := J.asIdeal)
    le_inf I J K h1 h2 := show I.asIdeal ≤ J.asIdeal ⊓ K.asIdeal from le_inf h1 h2
    sSup S := ofIdeal (⨆ I ∈ S, I.asIdeal)
    isLUB_sSup _ :=
      ⟨fun _ hI ↦ (le_biSup asIdeal hI).trans Ideal.le_radical,
        fun _ hJ ↦ ofIdeal_le_iff.mpr (iSup₂_le hJ)⟩
    sInf S :=
      ⟨⨅ I ∈ S, I.asIdeal, fun _ ⟨n, hxn⟩ ↦
        (Submodule.mem_iInf _).mpr fun I ↦ (Submodule.mem_iInf _).mpr fun hI ↦
          I.isRadical ⟨n, ((Submodule.mem_iInf _).mp (((Submodule.mem_iInf _).mp hxn) I)) hI⟩⟩
    isGLB_sInf S :=
      ⟨fun _ hI ↦ biInf_le asIdeal hI,
        fun J hJ ↦ show J.asIdeal ≤ ⨅ I ∈ S, I.asIdeal from le_iInf₂ fun _ hI ↦ hJ hI⟩
    top := ⟨⊤, fun _ _ ↦ Submodule.mem_top⟩
    le_top I := le_top (a := I.asIdeal)
    bot := ofIdeal ⊥
    bot_le _ := ofIdeal_le_iff.mpr bot_le }

@[simp, grind =] theorem bot_asIdeal :
    (⊥ : RadicalIdeal R).asIdeal = (⊥ : Ideal R).radical := rfl

@[simp, grind =] theorem top_asIdeal :
    (⊤ : RadicalIdeal R).asIdeal = ⊤ := rfl

@[simp, grind =] theorem inf_asIdeal (I J : RadicalIdeal R) :
    (I ⊓ J).asIdeal = I.asIdeal ⊓ J.asIdeal := rfl

@[simp, grind =] theorem sup_asIdeal (I J : RadicalIdeal R) :
    (I ⊔ J).asIdeal = (I.asIdeal ⊔ J.asIdeal).radical := rfl

@[simp, grind =] theorem sSup_asIdeal (S : Set (RadicalIdeal R)) :
    (sSup S).asIdeal = (⨆ I ∈ S, I.asIdeal).radical := rfl

@[simp, grind =] theorem iSup_asIdeal {ι : Sort*} (f : ι → RadicalIdeal R) :
    (⨆ i, f i).asIdeal = (⨆ i, (f i).asIdeal).radical := by
  change (⨆ I ∈ Set.range f, I.asIdeal).radical = (⨆ i, (f i).asIdeal).radical
  rw [iSup_range]

@[simp, grind =] theorem sInf_asIdeal (S : Set (RadicalIdeal R)) :
    (sInf S).asIdeal = ⨅ I ∈ S, I.asIdeal := rfl

@[simp, grind =] theorem iInf_asIdeal {ι : Sort*} (f : ι → RadicalIdeal R) :
    (⨅ i, f i).asIdeal = ⨅ i, (f i).asIdeal := by
  change (⨅ I ∈ Set.range f, I.asIdeal) = ⨅ i, (f i).asIdeal
  rw [iInf_range]

/-- Constructive frame structure on `Ideal.RadicalIdeal R`: binary intersections distribute over
arbitrary radical joins without invoking prime-ideal separation. -/
instance instFrame : Order.Frame (RadicalIdeal R) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := by
        intro I S
        rw [← asIdeal_le_asIdeal]
        rintro x ⟨hxI, n, hxn⟩
        let K : Ideal R := ⨆ J ∈ S, (I ⊓ J).asIdeal
        have hmul : ⨆ J ∈ S, J.asIdeal ≤ Submodule.comap (LinearMap.mulLeft R x) K :=
          iSup₂_le fun J hJ y hy ↦
            le_biSup (fun J ↦ (I ⊓ J).asIdeal) hJ
              ⟨I.asIdeal.mul_mem_right y hxI, J.asIdeal.mul_mem_left x hy⟩
        have hx1 : x ^ (n + 1) ∈ K := by
          rw [pow_succ']
          exact hmul hxn
        have hKle : K ≤ (⨆ J ∈ S, I ⊓ J).asIdeal :=
          iSup₂_le fun J hJ ↦ asIdeal_le_asIdeal.mpr (le_biSup (fun J ↦ I ⊓ J) hJ)
        exact (⨆ J ∈ S, I ⊓ J).isRadical ⟨n + 1, hKle hx1⟩ }

variable (R) in
/-- Order isomorphism between the frame `Ideal.RadicalIdeal R` of radical ideals of `R` and the
Zariski open-set frame `TopologicalSpace.Opens (PrimeSpectrum R)`, sending `I` to the complement of
`PrimeSpectrum.zeroLocus I.asIdeal` and `U` to `PrimeSpectrum.vanishingIdeal Uᶜ`. -/
def orderIsoOpensPrimeSpectrum :
    RadicalIdeal R ≃o TopologicalSpace.Opens (PrimeSpectrum R) where
  toFun I :=
    ⟨(PrimeSpectrum.zeroLocus (I.asIdeal : Set R))ᶜ,
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  invFun U :=
    ⟨PrimeSpectrum.vanishingIdeal (U : Set (PrimeSpectrum R))ᶜ,
      PrimeSpectrum.isRadical_vanishingIdeal _⟩
  left_inv I := RadicalIdeal.ext <| by
    dsimp only
    rw [TopologicalSpace.Opens.coe_mk, compl_compl,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, I.isRadical.radical]
  right_inv U := TopologicalSpace.Opens.ext <| by
    dsimp only
    rw [TopologicalSpace.Opens.coe_mk, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      U.isOpen.isClosed_compl.closure_eq, compl_compl]
  map_rel_iff' {I J} := by
    change (PrimeSpectrum.zeroLocus (I.asIdeal : Set R))ᶜ ⊆
        (PrimeSpectrum.zeroLocus (J.asIdeal : Set R))ᶜ ↔ I ≤ J
    rw [Set.compl_subset_compl, PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, J.isRadical.radical, asIdeal_le_asIdeal]

variable (R) in
/-- Unfolding equation for `Ideal.RadicalIdeal.orderIsoOpensPrimeSpectrum`. -/
theorem orderIsoOpensPrimeSpectrum_def (I : RadicalIdeal R) :
    orderIsoOpensPrimeSpectrum R I =
      ⟨(PrimeSpectrum.zeroLocus (I.asIdeal : Set R))ᶜ,
        (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩ := rfl

@[simp, grind =] theorem coe_orderIsoOpensPrimeSpectrum_apply (I : RadicalIdeal R) :
    (orderIsoOpensPrimeSpectrum R I : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.zeroLocus (I.asIdeal : Set R))ᶜ := rfl

@[simp, grind =] theorem mem_orderIsoOpensPrimeSpectrum_iff {I : RadicalIdeal R}
    {p : PrimeSpectrum R} :
    p ∈ orderIsoOpensPrimeSpectrum R I ↔ ¬ I.asIdeal ≤ p.asIdeal := by
  change p ∉ PrimeSpectrum.zeroLocus (I.asIdeal : Set R) ↔ ¬ I.asIdeal ≤ p.asIdeal
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

@[simp, grind =] theorem orderIsoOpensPrimeSpectrum_symm_asIdeal
    (U : TopologicalSpace.Opens (PrimeSpectrum R)) :
    ((orderIsoOpensPrimeSpectrum R).symm U).asIdeal =
      PrimeSpectrum.vanishingIdeal (U : Set (PrimeSpectrum R))ᶜ := rfl

end LatticeAndFrame

section SimmonsJacobson

variable {R : Type*} [CommRing R]

/-- Simmons's theorem: the frame `Ideal.RadicalIdeal R` of radical ideals of a commutative ring `R`
is join-subfit if and only if `R` is a Jacobson ring (`IsJacobsonRing R`). -/
theorem isJoinSubfit_iff_isJacobsonRing :
    Order.IsJoinSubfit (RadicalIdeal R) ↔ IsJacobsonRing R := by
  rw [PaperLib.OrderIso.isJoinSubfit_iff (orderIsoOpensPrimeSpectrum R),
    PrimeSpectrum.isJoinSubfit_opens_iff_jacobsonSpace,
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace]

/-- Frame-subfitness version of Simmons's theorem on `Ideal.RadicalIdeal R`. -/
theorem isSubfitFrame_iff_isJacobsonRing :
    Order.IsSubfitFrame (RadicalIdeal R) ↔ IsJacobsonRing R := by
  rw [Order.isSubfitFrame_iff_isJoinSubfit, isJoinSubfit_iff_isJacobsonRing]

/-- The frame `Ideal.RadicalIdeal R` is join-subfit if and only if every radical ideal of `R` is the
intersection of the maximal ideals of `R` containing it. -/
theorem isJoinSubfit_iff_forall_eq_sInf_isMaximal :
    Order.IsJoinSubfit (RadicalIdeal R) ↔
      ∀ I : Ideal R, I.IsRadical → I = sInf {m : Ideal R | I ≤ m ∧ m.IsMaximal} := by
  rw [isJoinSubfit_iff_isJacobsonRing, isJacobsonRing_iff]
  exact forall_congr' fun I ↦ imp_congr_right fun _ ↦ eq_comm

/-- Over any Jacobson ring `R`, `Ideal.RadicalIdeal R` is join-subfit. -/
instance instIsJoinSubfitOfIsJacobsonRing [IsJacobsonRing R] :
    Order.IsJoinSubfit (RadicalIdeal R) :=
  isJoinSubfit_iff_isJacobsonRing.mpr ‹_›

variable (R) in
/-- Every finitely generated algebra `S` over a Jacobson ring `R` has a join-subfit frame of
radical ideals. -/
theorem isJoinSubfit_of_finiteType (S : Type*) [CommRing S] [Algebra R S]
    [IsJacobsonRing R] [Algebra.FiniteType R S] :
    Order.IsJoinSubfit (RadicalIdeal S) := by
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := R) (B := S)
  exact inferInstance

end SimmonsJacobson

end RadicalIdeal

end Ideal

section FiniteTypeMaximalSpectrum

/-- Along any finite-type ring homomorphism `f : R →+* S` out of a Jacobson ring `R`, the frame of
radical ideals of `S` is join-subfit. -/
theorem RingHom.FiniteType.isJoinSubfit_radicalIdeal {R S : Type*} [CommRing R] [CommRing S]
    [IsJacobsonRing R] {f : R →+* S} (hf : f.FiniteType) :
    Order.IsJoinSubfit (Ideal.RadicalIdeal S) :=
  have : IsJacobsonRing S := hf.isJacobsonRing
  inferInstance

/-- Every finite-type ring homomorphism `f : R →+* S` out of a Jacobson ring `R` contracts maximal
ideals of `S` to maximal ideals of `R`. -/
theorem RingHom.FiniteType.isMaximalContracting {R S : Type*} [CommRing R] [CommRing S]
    [IsJacobsonRing R] {f : R →+* S} (hf : f.FiniteType) :
    f.IsMaximalContracting := by
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.FiniteType R S := hf
  refine ⟨fun m _ ↦ ?_⟩
  exact Ideal.isMaximal_under_of_finiteType R (A := R) (B := S) m

namespace MaximalSpectrum

open _root_.MaximalSpectrum

/-- Continuous pullback `MaximalSpectrum S → MaximalSpectrum R` sending `m ↦ m.comap f` induced by
a finite-type ring homomorphism `f : R →+* S` over a Jacobson ring `R`. -/
def comapOfRingHomFiniteType {R S : Type*} [CommRing R] [CommRing S] [IsJacobsonRing R]
    {f : R →+* S} (hf : f.FiniteType) :
    C(MaximalSpectrum S, MaximalSpectrum R) :=
  let _ := RingHom.FiniteType.isMaximalContracting hf
  comap f

/-- Unfolding equation for `MaximalSpectrum.comapOfRingHomFiniteType`. -/
theorem comapOfRingHomFiniteType_def {R S : Type*} [CommRing R] [CommRing S] [IsJacobsonRing R]
    {f : R →+* S} (hf : f.FiniteType) :
    comapOfRingHomFiniteType hf =
      @comap R S _ _ f (RingHom.FiniteType.isMaximalContracting hf) := rfl

@[simp, grind =] theorem comapOfRingHomFiniteType_asIdeal {R S : Type*} [CommRing R] [CommRing S]
    [IsJacobsonRing R] {f : R →+* S} (hf : f.FiniteType) (m : MaximalSpectrum S) :
    (comapOfRingHomFiniteType hf m).asIdeal = m.asIdeal.comap f := rfl

end MaximalSpectrum

/-- For any homomorphism `φ : R →ₐ[A] S` between finitely generated algebras over a Jacobson ring
`A`, both `Ideal.RadicalIdeal R` and `Ideal.RadicalIdeal S` are join-subfit and `φ` induces the
continuous maximal-spectrum pullback `m ↦ φ⁻¹(m)`. -/
theorem Ideal.RadicalIdeal.isJoinSubfit_and_comap_maximalSpectrum_of_finiteType
    (A : Type*) {R S : Type*} [CommRing A] [IsJacobsonRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Algebra.FiniteType A R] [Algebra.FiniteType A S]
    (φ : R →ₐ[A] S) :
    Order.IsJoinSubfit (Ideal.RadicalIdeal R) ∧
      Order.IsJoinSubfit (Ideal.RadicalIdeal S) ∧
      ∀ m : MaximalSpectrum S,
        (MaximalSpectrum.comapAlgHomOfFiniteType A φ m).asIdeal = m.asIdeal.comap φ.toRingHom :=
  ⟨Ideal.RadicalIdeal.isJoinSubfit_of_finiteType A R,
    Ideal.RadicalIdeal.isJoinSubfit_of_finiteType A S,
    fun m ↦ MaximalSpectrum.comapAlgHomOfFiniteType_asIdeal A φ m⟩

end FiniteTypeMaximalSpectrum

section RingBenchmarks

/-- Non-field positive benchmark: `ℤ` is not a field (`PrimeSpectrum ℤ` is neither $T_1$ nor
$T_D$), yet `Ideal.RadicalIdeal ℤ` is join-subfit. -/
theorem Ideal.RadicalIdeal.isJoinSubfit_int_and_not_isTDSpace_primeSpectrum :
    Order.IsJoinSubfit (Ideal.RadicalIdeal ℤ) ∧
      ¬ IsField ℤ ∧
      ¬ TopologicalSpace.IsTDSpace (PrimeSpectrum ℤ) := by
  refine ⟨inferInstance, Int.not_isField, fun hTD ↦ PrimeSpectrum.not_t1Space_int ?_⟩
  exact TopologicalSpace.t1Space_iff_isTDSpace_and_isJoinSubfit_opens.mpr ⟨hTD, inferInstance⟩

/-- The discrete valuation ring `Localization.AtPrime (Ideal.span {(2 : ℤ)})` ($\mathbb{Z}_{(2)}$)
is not a Jacobson ring: its zero ideal is radical, whereas its unique maximal ideal contains the
nonzero image of `2`. -/
theorem not_isJacobsonRing_localization_span_two :
    ¬ IsJacobsonRing (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)})) := by
  intro hJac
  let P : Ideal ℤ := Ideal.span {((2 : ℕ) : ℤ)}
  let R₂ := Localization.AtPrime P
  have hloc : IsLocalRing R₂ := IsLocalization.AtPrime.isLocalRing R₂ P
  have hdom : IsDomain R₂ := IsLocalization.isDomain_of_local_atPrime (P := P) inferInstance
  have hbot_eq : (⊥ : Ideal R₂).jacobson = ⊥ := hJac.out Ideal.isRadical_bot
  have hmem_max : algebraMap ℤ R₂ ((2 : ℕ) : ℤ) ∈ IsLocalRing.maximalIdeal R₂ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ P ((2 : ℕ) : ℤ)).mpr
      (Ideal.mem_span_singleton_self _)
  have hmem_jac : algebraMap ℤ R₂ ((2 : ℕ) : ℤ) ∈ (⊥ : Ideal R₂).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨-, hMmax⟩
    rwa [IsLocalRing.eq_maximalIdeal hMmax]
  rw [hbot_eq, Ideal.mem_bot] at hmem_jac
  have hinj : Function.Injective (algebraMap ℤ R₂) :=
    IsLocalization.injective R₂ P.primeCompl_le_nonZeroDivisors
  exact absurd (hinj (hmem_jac.trans (map_zero _).symm)) (by decide)

/-- Negative ring benchmark: the radical-ideal frame of
`Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)})` is not join-subfit. -/
theorem Ideal.RadicalIdeal.not_isJoinSubfit_localization_span_two :
    ¬ Order.IsJoinSubfit
        (Ideal.RadicalIdeal (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))) := by
  rw [Ideal.RadicalIdeal.isJoinSubfit_iff_isJacobsonRing]
  exact not_isJacobsonRing_localization_span_two

end RingBenchmarks

/-! ### 3. Directedness of join-subfit elements in bounded distributive lattices and frames -/

namespace Order

open _root_.Order PaperLib.Order

section BoundedDistribLattice

private lemma exists_sup_eq_top_of_sup_eq_top_of_not_inf_le {A : Type*} [DistribLattice A]
    [OrderTop A] {a b s t : A} (hab : a ⊔ b = ⊤) (ha : IsJoinSubfitElem a)
    (hb : IsJoinSubfitElem b) (hbt : ¬ b ⊓ t ≤ b ⊓ s) :
    ∃ z : A, t ⊔ z = ⊤ ∧ s ⊔ z < ⊤ := by
  obtain ⟨y, hyb, hbty, hbsy⟩ := isJoinSubfitElem_iff.mp hb inf_le_left inf_le_left hbt
  have hb_ty : b ≤ t ⊔ y :=
    hbty.symm.trans_le (sup_le_sup_right inf_le_right y)
  have hb_not_sy : ¬ b ≤ s ⊔ y := fun hle ↦
    hbsy.not_ge <| by
      calc b ≤ (b ⊔ y) ⊓ (s ⊔ y) := le_inf le_sup_left hle
        _ = (b ⊓ s) ⊔ y := (sup_inf_right b s y).symm
  by_cases hsya : (s ⊔ y) ⊔ a = ⊤
  · let w : A := (b ⊓ s) ⊔ y
    have hbw_lt : w < b := hbsy
    have hbw_le : w ≤ b := hbw_lt.le
    have hba_w : (b ⊓ a) ⊔ w = b := by
      calc (b ⊓ a) ⊔ ((b ⊓ s) ⊔ y) = ((b ⊓ a) ⊔ (b ⊓ s)) ⊔ y := (sup_assoc _ _ _).symm
        _ = (b ⊓ (a ⊔ s)) ⊔ y := by rw [← inf_sup_left]
        _ = (b ⊔ y) ⊓ ((a ⊔ s) ⊔ y) := sup_inf_right b (a ⊔ s) y
        _ = b ⊓ ((s ⊔ y) ⊔ a) := by
          congr 1
          · exact sup_eq_left.mpr hyb
          · ac_rfl
        _ = b ⊓ ⊤ := by rw [hsya]
        _ = b := inf_top_eq b
    have hb_aw : b ≤ a ⊔ w := hba_w.symm.trans_le (sup_le_sup_right inf_le_right w)
    have hb_not_sw : ¬ b ≤ s ⊔ w := fun hle ↦
      hbw_lt.not_ge <| by
        calc b ≤ (b ⊔ w) ⊓ (s ⊔ w) := le_inf le_sup_left hle
          _ = (b ⊓ s) ⊔ w := (sup_inf_right b s w).symm
          _ = w := by dsimp [w]; rw [← sup_assoc, sup_idem]
    have hb_tw : b ≤ t ⊔ w :=
      hb_ty.trans (sup_le_sup_left (le_sup_right : y ≤ (b ⊓ s) ⊔ y) t)
    have hb_atw : b ≤ (a ⊓ t) ⊔ w :=
      (le_inf hb_aw hb_tw).trans_eq (sup_inf_right a t w).symm
    have hat_not : ¬ a ⊓ t ≤ a ⊓ (s ⊔ w) := fun hle ↦
      hb_not_sw (hb_atw.trans (sup_le (hle.trans inf_le_right) le_sup_right))
    obtain ⟨x, hxa, hatx, haswx⟩ := isJoinSubfitElem_iff.mp ha inf_le_left inf_le_left hat_not
    have ha_not_swx : ¬ a ≤ (s ⊔ w) ⊔ x := fun hle ↦
      haswx.not_ge <| by
        calc a ≤ a ⊓ ((s ⊔ w) ⊔ x) := le_inf le_rfl hle
          _ = (a ⊓ (s ⊔ w)) ⊔ (a ⊓ x) := inf_sup_left a (s ⊔ w) x
          _ = (a ⊓ (s ⊔ w)) ⊔ x := by rw [inf_eq_right.mpr hxa]
    have ha_tx : a ≤ t ⊔ x := hatx.symm.trans_le (sup_le_sup_right inf_le_right x)
    refine ⟨w ⊔ x, eq_top_iff.mpr ?_, lt_top_iff_ne_top.mpr fun htop ↦ ha_not_swx ?_⟩
    · calc (⊤ : A) = a ⊔ b := hab.symm
        _ ≤ (t ⊔ x) ⊔ (t ⊔ w) := sup_le_sup ha_tx hb_tw
        _ = t ⊔ (w ⊔ x) := by ac_rfl
    · have htop' : (s ⊔ w) ⊔ x = ⊤ := by rwa [← sup_assoc] at htop
      exact htop' ▸ le_top
  · refine ⟨y ⊔ a, eq_top_iff.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
    · calc (⊤ : A) = a ⊔ b := hab.symm
        _ ≤ a ⊔ (t ⊔ y) := sup_le_sup_left hb_ty a
        _ = t ⊔ (y ⊔ a) := by ac_rfl
    · rwa [← sup_assoc]

/-- Constructive unit-join reduction: if `A` is a bounded distributive lattice covered by two
join-subfit elements `a` and `b` (`a ⊔ b = ⊤`), then `A` is join-subfit. -/
theorem isJoinSubfit_of_sup_eq_top {A : Type*} [DistribLattice A] [BoundedOrder A] {a b : A}
    (hab : a ⊔ b = ⊤) (ha : IsJoinSubfitElem a) (hb : IsJoinSubfitElem b) :
    IsJoinSubfit A := by
  rw [isJoinSubfit_iff_exists_sup_eq_top_and_lt_top]
  intro t s hts
  by_cases hbt : b ⊓ t ≤ b ⊓ s
  · have hat : ¬ a ⊓ t ≤ a ⊓ s := fun hat ↦
      hts <| by
        calc t = ⊤ ⊓ t := (top_inf_eq t).symm
          _ = (a ⊔ b) ⊓ t := by rw [hab]
          _ = (a ⊓ t) ⊔ (b ⊓ t) := inf_sup_right a b t
          _ ≤ (a ⊓ s) ⊔ (b ⊓ s) := sup_le_sup hat hbt
          _ = (a ⊔ b) ⊓ s := (inf_sup_right a b s).symm
          _ = ⊤ ⊓ s := by rw [hab]
          _ = s := top_inf_eq s
    exact exists_sup_eq_top_of_sup_eq_top_of_not_inf_le (sup_comm a b ▸ hab) hb ha hat
  · exact exists_sup_eq_top_of_sup_eq_top_of_not_inf_le hab ha hb hbt

/-- Dual unit-meet reduction: if `A` is a bounded distributive lattice in which two meet-subfit
elements `a` and `b` satisfy `a ⊓ b = ⊥`, then `A` is meet-subfit. -/
theorem isMeetSubfit_of_inf_eq_bot {A : Type*} [DistribLattice A] [BoundedOrder A] {a b : A}
    (hab : a ⊓ b = ⊥) (ha : IsMeetSubfitElem a) (hb : IsMeetSubfitElem b) :
    IsMeetSubfit A := by
  rw [← isJoinSubfit_orderDual_iff]
  exact isJoinSubfit_of_sup_eq_top (A := Aᵒᵈ)
    (a := OrderDual.toDual a) (b := OrderDual.toDual b) hab
    (isJoinSubfitElem_toDual_iff.mpr ha) (isJoinSubfitElem_toDual_iff.mpr hb)

private def iicSubIicOrderIso {A : Type*} [Preorder A] {u : A} (x : Set.Iic u) :
    Set.Iic x ≃o Set.Iic x.1 where
  toFun z := ⟨z.1.1, z.2⟩
  invFun w := ⟨⟨w.1, w.2.trans x.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- In any bounded distributive lattice `A`, the set `{a : A | Order.IsJoinSubfitElem a}` of
join-subfit elements of `A` is an order ideal (`Order.IsIdeal`). -/
theorem isIdeal_setOf_isJoinSubfitElem_of_boundedOrder {A : Type*} [DistribLattice A]
    [BoundedOrder A] : Order.IsIdeal {a : A | Order.IsJoinSubfitElem a} where
  IsLowerSet := isLowerSet_isJoinSubfitElem A
  Nonempty := ⟨⊥, isJoinSubfitElem_bot⟩
  Directed a ha b hb := by
    let a' : Set.Iic (a ⊔ b) := ⟨a, le_sup_left⟩
    let b' : Set.Iic (a ⊔ b) := ⟨b, le_sup_right⟩
    have hab' : a' ⊔ b' = ⊤ := Subtype.ext rfl
    have ha' : IsJoinSubfitElem a' :=
      (PaperLib.OrderIso.isJoinSubfit_iff (iicSubIicOrderIso a')).mpr ha
    have hb' : IsJoinSubfitElem b' :=
      (PaperLib.OrderIso.isJoinSubfit_iff (iicSubIicOrderIso b')).mpr hb
    exact ⟨a ⊔ b, isJoinSubfit_of_sup_eq_top hab' ha' hb', le_sup_left, le_sup_right⟩

/-- Dual filter closure: in any bounded distributive lattice `A`, the set
`{a : A | Order.IsMeetSubfitElem a}` of meet-subfit elements of `A` is an order filter
(`Order.IsPFilter`). -/
theorem isPFilter_setOf_isMeetSubfitElem_of_boundedOrder {A : Type*} [DistribLattice A]
    [BoundedOrder A] : Order.IsPFilter {a : A | Order.IsMeetSubfitElem a} :=
  isPFilter_isMeetSubfitElem A

/-- In every frame `L`, the set `{a : L | Order.IsJoinSubfitElem a}` of join-subfit elements is an
order ideal (`Order.IsIdeal`). -/
theorem Frame.isIdeal_setOf_isJoinSubfitElem {L : Type*} [Order.Frame L] :
    Order.IsIdeal {a : L | Order.IsJoinSubfitElem a} :=
  isIdeal_setOf_isJoinSubfitElem_of_boundedOrder

end BoundedDistribLattice

/-! ### 4. Proper nontrivial ideal benchmark on `Bool × Fin 3` -/

section BoolProdFinThreeBenchmark

private def iicTrueZeroIsoBool :
    Set.Iic ((true, (0 : Fin 3)) : Bool × Fin 3) ≃o Bool where
  toFun x := x.1.1
  invFun b := ⟨(b, 0), ⟨Bool.le_true b, le_rfl⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Fin.ext (Nat.eq_zero_of_le_zero x.2.2)).symm)
  right_inv _ := rfl
  map_rel_iff' {x y} :=
    ⟨fun h ↦ ⟨h, by
        have hx0 : x.1.2 = 0 := Fin.ext (Nat.eq_zero_of_le_zero x.2.2)
        have hy0 : y.1.2 = 0 := Fin.ext (Nat.eq_zero_of_le_zero y.2.2)
        rw [hx0, hy0]⟩,
      fun h ↦ h.1⟩

private def iicFalseOneIsoBool :
    Set.Iic ((false, (1 : Fin 3)) : Bool × Fin 3) ≃o Bool where
  toFun x := x.1.2 == 1
  invFun b := ⟨(false, cond b 1 0), ⟨le_rfl, by cases b <;> decide⟩⟩
  left_inv x := by
    rcases x with ⟨⟨b, k⟩, hbk⟩
    have hb : b = false := Bool.eq_false_iff.mpr fun hbt ↦ by
      have : true ≤ false := hbt ▸ hbk.1
      exact absurd this (by decide)
    subst hb
    have hk : k ≤ 1 := hbk.2
    fin_cases k
    · rfl
    · rfl
    · exact absurd hk (by decide)
  right_inv b := by cases b <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨bx, kx⟩, hkx⟩
    rcases y with ⟨⟨by_, ky⟩, hky⟩
    have hbx : bx = false := Bool.eq_false_iff.mpr fun hbt ↦
      absurd (hbt ▸ hkx.1 : true ≤ false) (by decide)
    have hby : by_ = false := Bool.eq_false_iff.mpr fun hbt ↦
      absurd (hbt ▸ hky.1 : true ≤ false) (by decide)
    subst hbx hby
    have hkx1 : kx ≤ 1 := hkx.2
    have hky1 : ky ≤ 1 := hky.2
    change (kx == 1) ≤ (ky == 1) ↔ false ≤ false ∧ kx ≤ ky
    revert hkx1 hky1
    fin_cases kx <;> fin_cases ky <;> decide

private def iicFalseTwoIsoFinThree :
    Set.Iic ((false, (2 : Fin 3)) : Bool × Fin 3) ≃o Fin 3 where
  toFun x := x.1.2
  invFun k := ⟨(false, k), ⟨le_rfl, Fin.le_last k⟩⟩
  left_inv x := by
    rcases x with ⟨⟨b, k⟩, hbk⟩
    have hb : b = false := Bool.eq_false_iff.mpr fun hbt ↦
      absurd (hbt ▸ hbk.1 : true ≤ false) (by decide)
    subst hb
    rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨bx, kx⟩, hkx⟩
    rcases y with ⟨⟨by_, ky⟩, hky⟩
    have hbx : bx = false := Bool.eq_false_iff.mpr fun hbt ↦
      absurd (hbt ▸ hkx.1 : true ≤ false) (by decide)
    have hby : by_ = false := Bool.eq_false_iff.mpr fun hbt ↦
      absurd (hbt ▸ hky.1 : true ≤ false) (by decide)
    subst hbx hby
    exact ⟨fun h ↦ ⟨le_rfl, h⟩, fun h ↦ h.2⟩

/-- In the six-element frame `Bool × Fin 3`, `(true, 0)` is a nonzero join-subfit element. -/
theorem isJoinSubfitElem_true_zero_bool_prod_fin_three :
    IsJoinSubfitElem ((true, (0 : Fin 3)) : Bool × Fin 3) :=
  (PaperLib.OrderIso.isJoinSubfit_iff iicTrueZeroIsoBool).mpr inferInstance

/-- In the six-element frame `Bool × Fin 3`, `(false, 1)` is a nonzero join-subfit element
incomparable with `(true, 0)`. -/
theorem isJoinSubfitElem_false_one_bool_prod_fin_three :
    IsJoinSubfitElem ((false, (1 : Fin 3)) : Bool × Fin 3) :=
  (PaperLib.OrderIso.isJoinSubfit_iff iicFalseOneIsoBool).mpr inferInstance

/-- Binary join closure witness on `Bool × Fin 3`: the incomparable nonzero join-subfit elements
`(true, 0)` and `(false, 1)` join to the join-subfit element `(true, 1) ∈ joinSubfitIdeal _`. -/
theorem incomparable_sup_mem_joinSubfitIdeal_bool_prod_fin_three :
    ¬ ((true, (0 : Fin 3)) : Bool × Fin 3) ≤ (false, 1) ∧
      ¬ ((false, (1 : Fin 3)) : Bool × Fin 3) ≤ (true, 0) ∧
      ((true, (0 : Fin 3)) ⊔ (false, 1) : Bool × Fin 3) ∈ joinSubfitIdeal (Bool × Fin 3) :=
  ⟨by decide, by decide,
    _root_.Order.IsJoinSubfitElem.sup isJoinSubfitElem_true_zero_bool_prod_fin_three
      isJoinSubfitElem_false_one_bool_prod_fin_three⟩

/-- In `Bool × Fin 3`, `(false, 2)` is not join-subfit since its principal downset is isomorphic to
the three-element chain `Fin 3`. -/
theorem not_isJoinSubfitElem_false_two_bool_prod_fin_three :
    ¬ IsJoinSubfitElem ((false, (2 : Fin 3)) : Bool × Fin 3) :=
  fun h ↦ not_isJoinSubfit_fin_three
    ((PaperLib.OrderIso.isJoinSubfit_iff iicFalseTwoIsoFinThree).mp h)

/-- The finite bounded distributive lattice and frame `Bool × Fin 3` is not join-subfit. -/
theorem not_isJoinSubfit_bool_prod_fin_three :
    ¬ IsJoinSubfit (Bool × Fin 3) := by
  rw [← isJoinSubfitElem_top_iff]
  exact fun htop ↦ not_isJoinSubfitElem_false_two_bool_prod_fin_three
    (_root_.Order.IsJoinSubfitElem.mono le_top htop)

/-- The join-subfit ideal `Order.joinSubfitIdeal (Bool × Fin 3)` is strictly larger than `⊥`. -/
theorem bot_lt_joinSubfitIdeal_bool_prod_fin_three :
    ⊥ < joinSubfitIdeal (Bool × Fin 3) := by
  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
  have hmem : ((true, (0 : Fin 3)) : Bool × Fin 3) ∈ (⊥ : Order.Ideal (Bool × Fin 3)) :=
    hEq ▸ isJoinSubfitElem_true_zero_bool_prod_fin_three
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal] at hmem
  exact absurd hmem (by decide)

/-- The join-subfit ideal `Order.joinSubfitIdeal (Bool × Fin 3)` is a proper ideal (`< ⊤`). -/
theorem joinSubfitIdeal_lt_top_bool_prod_fin_three :
    joinSubfitIdeal (Bool × Fin 3) < ⊤ := by
  refine lt_of_le_of_ne le_top fun hEq ↦ not_isJoinSubfit_bool_prod_fin_three ?_
  rw [← isJoinSubfitElem_top_iff, ← mem_joinSubfitIdeal_iff, hEq]
  exact Order.Ideal.top_mem_iff_eq_top.mpr rfl

end BoolProdFinThreeBenchmark

end Order

end Papers.arxiv_2404_06071

