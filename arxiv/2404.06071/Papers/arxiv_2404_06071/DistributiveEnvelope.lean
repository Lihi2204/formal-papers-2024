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

public import Papers.arxiv_2404_06071.SemilatticeCounterexample

/-!
# Distributive Envelopes and Subfitness

This module formalizes Section 4 of Guram Bezhanishvili, James Madden, M. Andrew Moshier,
Marcus Tressl, and Joanne Walters-Wayland, *Subfitness in distributive (semi)lattices*
(`subfit.tex`, `arXiv:2404.06071`), together with its concrete
realization on the finite/cofinite counterexample from Section 3.

## Main declarations

- **Bounded subsemilattices and subfit-preserving extensions (`BoundedSubsemilatticeSup`,
  `BoundedSubsemilatticeInf`, `Order`)**:
  `Order.IsDistribSup.toIsWeaklyDistribSup`, `Order.IsAdmissibleSup`, `Order.IsWeaklyDistribInf`,
  `Order.IsDistribInf.toIsWeaklyDistribInf`, `Order.isMeetSubfit_iff_of_orderEmbedding`,
  `BoundedSubsemilatticeSup`, `BoundedSubsemilatticeSup.subtypeOrderEmbedding`,
  `BoundedSubsemilatticeSup.subtypeSupBotHom`,
  `BoundedSubsemilatticeSup.isJoinSubfit_iff_of_finset_isGLB`,
  `BoundedSubsemilatticeSup.exists_finset_forall_isGLB_sup_iff_of_isWeaklyDistribSup`,
  `BoundedSubsemilatticeSup.isJoinSubfit_iff_of_isWeaklyDistribSup`, `BoundedSubsemilatticeInf`,
  `BoundedSubsemilatticeInf.subtypeOrderEmbedding`,
  `BoundedSubsemilatticeInf.isMeetSubfit_iff_of_finset_isLUB`,
  `BoundedSubsemilatticeInf.exists_finset_forall_isLUB_inf_iff_of_isWeaklyDistribInf`,
  `BoundedSubsemilatticeInf.isMeetSubfit_iff_of_isWeaklyDistribInf`.
- **Distributive envelopes and categorical injective hulls (`Order`, `SemilatSupCat`)**:
  `Order.isJoinSubfit_iff_closure_range_eta`,
  `Order.DistribEnvelope.etaBoundedSubsemilatticeSup`,
  `Order.DistribEnvelope.orderIsoOfFinsetInf`, `Order.DistribEnvelope.orderIsoOfFinsetInf_unique`,
  `SemilatSupCat.orderIsoSupInjectiveHull`, `SemilatSupCat.isDistribSup_of_isEssentialMono`,
  `SemilatSupCat.distribLatticeOfIsEssentialMono`, `SemilatSupCat.map_top_of_isEssentialMono`,
  `SemilatSupCat.isGLB_image_of_isEssentialMono_of_isAdmissibleInf`,
  `SemilatSupCat.distribLatticeClosureRangeOfIsEssentialMono`,
  `SemilatSupCat.closureRangeOrderIsoDistribEnvelope`,
  `SemilatSupCat.isJoinSubfit_iff_closure_range_of_isEssentialMono`, `Order.InfInjectiveHull`,
  `Order.InfInjectiveHull.eta`, `Order.MeetDistribEnvelope`, `Order.MeetDistribEnvelope.eta`,
  `Order.isMeetSubfit_iff_meetDistribEnvelope`, `Order.MeetDistribEnvelope.orderIsoOfFinsetSup`,
  `Order.MeetDistribEnvelope.orderIsoOfFinsetSup_unique`.
- **Concrete envelope of Section 3's counterexample and principal cones
  (`Order.SubfitCounterexample`)**:
  `subsemilatticeInfA`, `toEnvelopeSublatticeB`, `meetSemilatticeAOrderIsoSub`,
  `isLUB_finset_meetSemilatticeA_iff`, `exists_finset_sup_toEnvelopeSublatticeB_eq`,
  `isLUB_image_toEnvelopeSublatticeB_of_isAdmissibleSup`, `isMeetSubfit_subsemilatticeInfA_iff`,
  `meetDistribEnvelopeOrderIso`, `distribEnvelopeJoinSemilatticeDualOrderIso`,
  `isMeetSubfit_meetDistribEnvelope_Ici_elemA`,
  `not_isMeetSubfitElem_toEnvelopeSublatticeB_elemA`,
  `isMeetSubfitElem_toEnvelopeSublatticeB_elemB`, `not_isMeetSubfit_Ici_eta_elemA`,
  `isEmpty_meetDistribEnvelope_Ici_elemA_orderIso`,
  `isJoinSubfit_distribEnvelope_Iic_dualElemA`, `not_isJoinSubfit_Iic_eta_dualElemA`,
  `isEmpty_distribEnvelope_Iic_dualElemA_orderIso`.

## Source correspondence

- `subfit.tex`:
  - Section 4 (`subfit.tex:753–764`, Footnote 3): `Order.IsAdmissibleInf`,
    `Order.IsWeaklyDistribSup`, `Order.IsDistribSup.toIsWeaklyDistribSup`, `Order.IsAdmissibleSup`,
    `Order.IsWeaklyDistribInf`, `Order.IsDistribInf.toIsWeaklyDistribInf`.
  - Section 4 (Proposition 4.1, `subfit.tex:770–845`,
    and Footnote 4 on line 778): `BoundedSubsemilatticeSup`,
    `BoundedSubsemilatticeSup.isJoinSubfit_iff_of_finset_isGLB`,
    `BoundedSubsemilatticeSup.exists_finset_forall_isGLB_sup_iff_of_isWeaklyDistribSup`,
    `BoundedSubsemilatticeSup.isJoinSubfit_iff_of_isWeaklyDistribSup`,
    `Order.isMeetSubfit_iff_of_orderEmbedding`, `BoundedSubsemilatticeInf`,
    `BoundedSubsemilatticeInf.isMeetSubfit_iff_of_finset_isLUB`,
    `BoundedSubsemilatticeInf.exists_finset_forall_isLUB_inf_iff_of_isWeaklyDistribInf`,
    `BoundedSubsemilatticeInf.isMeetSubfit_iff_of_isWeaklyDistribInf`.
  - Section 4 (Theorem 4.2, `subfit.tex:849–869`, Footnote 5, and line 880):
    `Order.isJoinSubfit_iff_closure_range_eta`, `Order.DistribEnvelope.etaBoundedSubsemilatticeSup`,
    `Order.DistribEnvelope.orderIsoOfFinsetInf`, `SemilatSupCat.orderIsoSupInjectiveHull`,
    `SemilatSupCat.distribLatticeOfIsEssentialMono`, `SemilatSupCat.map_top_of_isEssentialMono`,
    `SemilatSupCat.isGLB_image_of_isEssentialMono_of_isAdmissibleInf`,
    `SemilatSupCat.distribLatticeClosureRangeOfIsEssentialMono`,
    `SemilatSupCat.closureRangeOrderIsoDistribEnvelope`,
    `SemilatSupCat.isJoinSubfit_iff_closure_range_of_isEssentialMono`, `Order.InfInjectiveHull`,
    `Order.MeetDistribEnvelope`, `Order.isMeetSubfit_iff_meetDistribEnvelope`.
  - Section 3 (lines 668–669) and Section 4 (lines 872–881): `subsemilatticeInfA`,
    `isMeetSubfit_subsemilatticeInfA_iff`, `meetDistribEnvelopeOrderIso`,
    `not_isMeetSubfitElem_toEnvelopeSublatticeB_elemA`,
    `isMeetSubfitElem_toEnvelopeSublatticeB_elemB`,
    `isEmpty_meetDistribEnvelope_Ici_elemA_orderIso`,
    `isEmpty_distribEnvelope_Iic_dualElemA_orderIso`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2404_06071

open PaperLib

/-! ### 1. Admissible suprema, weak meet-distributivity, and distributive semilattice bridges -/

namespace Order

open _root_.Order PaperLib.Order

section AdmissibleSupAndWeaklyDistrib

private lemma isGLB_image_toDual_iff {X : Type*} [Preorder X] {S : Set X} {a : X} :
    IsGLB (OrderDual.toDual '' S) (OrderDual.toDual a) ↔ IsLUB S a :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun s hs ↦ h₁ ⟨s, hs, rfl⟩,
      fun b hb ↦ h₂ (by rintro _ ⟨s, hs, rfl⟩; exact hb hs)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by rintro _ ⟨s, hs, rfl⟩; exact h₁ hs,
      fun b hb ↦ h₂ fun s hs ↦ hb ⟨s, hs, rfl⟩⟩⟩

private lemma finset_coe_map_ofDual {X : Type*} (F : Finset Xᵒᵈ) :
    (F : Set Xᵒᵈ) = OrderDual.toDual '' ((F.map OrderDual.ofDual.toEmbedding : Finset X) : Set X) :=
  Set.ext fun x ↦
    ⟨fun hx ↦ ⟨OrderDual.ofDual x, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩,
      by rintro ⟨_, hy, rfl⟩; rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨z, hz, rfl⟩
         exact hz⟩

private lemma exists_mem_lowerBounds_sup_eq_of_finset {A : Type*} [SemilatticeSup A]
    [IsDistribSup A] {F : Finset A} (hF : F.Nonempty) {b c : A} (hc : ∀ s ∈ F, c ≤ s ⊔ b) :
    ∃ u ∈ lowerBounds (F : Set A), ∃ b' ≤ b, c = u ⊔ b' := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton s =>
    obtain ⟨u, b', hu, hb', rfl⟩ :=
      IsDistribSup.exists_sup_eq_of_le_sup (hc s (Finset.mem_singleton_self s))
    refine ⟨u, fun x hx ↦ ?_, b', hb', rfl⟩
    rcases Set.mem_singleton_iff.mp (Finset.coe_singleton s ▸ hx) with rfl
    exact hu
  | cons s T _ _ ih =>
    obtain ⟨u₀, hu₀, b₀, hb₀, rfl⟩ := ih fun t ht ↦ hc t (Finset.mem_cons_of_mem ht)
    obtain ⟨u, b₁, hus, hb₁, rfl⟩ :=
      IsDistribSup.exists_sup_eq_of_le_sup (le_sup_left.trans (hc s (Finset.mem_cons_self s T)))
    refine ⟨u, fun t ht ↦ ?_, b₁ ⊔ b₀, sup_le hb₁ hb₀, sup_assoc u b₁ b₀⟩
    rcases Finset.mem_cons.mp (Finset.mem_coe.mp ht) with rfl | htT
    exacts [hus, le_sup_left.trans (hu₀ (Finset.mem_coe.mpr htT))]

/-- Every Riesz join-distributive join-semilattice is weakly join-distributive. -/
instance IsDistribSup.toIsWeaklyDistribSup {A : Type*} [SemilatticeSup A] [IsDistribSup A] :
    IsWeaklyDistribSup A where
  isAdmissibleInf_of_finite_isGLB S a hS ha := by
    classical
    refine ⟨ha, fun b ↦
      ⟨by rintro _ ⟨s, hs, rfl⟩; exact sup_le_sup_right (ha.1 hs) b, fun c hc ↦ ?_⟩⟩
    obtain ⟨F, rfl⟩ := hS.exists_finset_coe
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact (ha.2 (by simp) : c ≤ a).trans le_sup_left
    · obtain ⟨u, hu, b', hb', rfl⟩ :=
        exists_mem_lowerBounds_sup_eq_of_finset hFne fun s hs ↦ hc ⟨s, Finset.mem_coe.mpr hs, rfl⟩
      exact sup_le_sup (ha.2 hu) hb'

/-- A subset `S : Set A` of a meet-semilattice `A` has *admissible supremum* `a : A` if `a` is the
least upper bound of `S` in `A` and `a ⊓ b` is the least upper bound of `(· ⊓ b) '' S` in `A` for
every `b : A`. -/
@[expose] def IsAdmissibleSup {A : Type*} [SemilatticeInf A] (S : Set A) (a : A) : Prop :=
  IsLUB S a ∧ ∀ b : A, IsLUB ((· ⊓ b) '' S) (a ⊓ b)

/-- Unfolding equation for `Order.IsAdmissibleSup`. -/
theorem isAdmissibleSup_def {A : Type*} [SemilatticeInf A] (S : Set A) (a : A) :
    IsAdmissibleSup S a = (IsLUB S a ∧ ∀ b : A, IsLUB ((· ⊓ b) '' S) (a ⊓ b)) := rfl
@[simp, grind =] theorem isAdmissibleSup_iff {A : Type*} [SemilatticeInf A] {S : Set A} {a : A} :
    IsAdmissibleSup S a ↔ IsLUB S a ∧ ∀ b : A, IsLUB ((· ⊓ b) '' S) (a ⊓ b) := Iff.rfl

/-- Least-upper-bound projection of `Order.IsAdmissibleSup`. -/
theorem IsAdmissibleSup.isLUB {A : Type*} [SemilatticeInf A] {S : Set A} {a : A}
    (h : IsAdmissibleSup S a) : IsLUB S a := h.1

/-- Shifted least-upper-bound projection of `Order.IsAdmissibleSup`. -/
theorem IsAdmissibleSup.isLUB_inf {A : Type*} [SemilatticeInf A] {S : Set A} {a : A}
    (h : IsAdmissibleSup S a) (b : A) : IsLUB ((· ⊓ b) '' S) (a ⊓ b) := h.2 b

/-- Order-duality bridge between `Order.IsAdmissibleInf` on `Aᵒᵈ` and `Order.IsAdmissibleSup` on
`A`. -/
@[grind =] theorem isAdmissibleInf_image_toDual_iff {A : Type*} [SemilatticeInf A]
    {S : Set A} {a : A} :
    IsAdmissibleInf (OrderDual.toDual '' S) (OrderDual.toDual a) ↔ IsAdmissibleSup S a := by
  rw [isAdmissibleInf_iff, isAdmissibleSup_iff]
  refine ⟨fun ⟨hglb, hsup⟩ ↦ ⟨isGLB_image_toDual_iff.mp hglb, fun b ↦ ?_⟩,
    fun ⟨hlub, hinf⟩ ↦ ⟨isGLB_image_toDual_iff.mpr hlub, fun b ↦ ?_⟩⟩
  · have himg : OrderDual.toDual '' ((· ⊓ b) '' S) =
        (· ⊔ OrderDual.toDual b) '' (OrderDual.toDual '' S) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
    exact isGLB_image_toDual_iff.mp (himg ▸ hsup (OrderDual.toDual b))
  · have himg : (· ⊔ b) '' (OrderDual.toDual '' S) =
        OrderDual.toDual '' ((· ⊓ OrderDual.ofDual b) '' S) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
    exact himg ▸ isGLB_image_toDual_iff.mpr (hinf (OrderDual.ofDual b))

/-- A meet-semilattice `A` is *weakly distributive* if every finite subset of `A` admitting a least
upper bound in `A` has an admissible supremum. -/
class IsWeaklyDistribInf (A : Type*) [SemilatticeInf A] : Prop where
  /-- Every finite subset with a least upper bound has an admissible supremum. -/
  isAdmissibleSup_of_finite_isLUB :
    ∀ ⦃S : Set A⦄ ⦃a : A⦄, S.Finite → IsLUB S a → IsAdmissibleSup S a

@[grind =] theorem isWeaklyDistribInf_iff {A : Type*} [SemilatticeInf A] :
    IsWeaklyDistribInf A ↔ ∀ ⦃S : Set A⦄ ⦃a : A⦄, S.Finite → IsLUB S a → IsAdmissibleSup S a :=
  ⟨fun h ↦ h.isAdmissibleSup_of_finite_isLUB, fun h ↦ ⟨h⟩⟩

/-- Order-duality equivalence between `Order.IsWeaklyDistribInf` on `A` and
`Order.IsWeaklyDistribSup` on `Aᵒᵈ`. -/
theorem isWeaklyDistribSup_orderDual_iff {A : Type*} [SemilatticeInf A] :
    IsWeaklyDistribSup Aᵒᵈ ↔ IsWeaklyDistribInf A := by
  rw [isWeaklyDistribSup_iff, isWeaklyDistribInf_iff]
  refine ⟨fun h S a hS ha ↦ isAdmissibleInf_image_toDual_iff.mp
      (h (hS.image OrderDual.toDual) (isGLB_image_toDual_iff.mpr ha)),
    fun h S a hS ha ↦ ?_⟩
  have himg : OrderDual.toDual '' (OrderDual.ofDual '' S) = S :=
    Set.ext fun x ↦ ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy,
      fun hx ↦ ⟨OrderDual.ofDual x, ⟨x, hx, rfl⟩, rfl⟩⟩
  have ha' := isGLB_image_toDual_iff.mp (himg.symm ▸ ha)
  have hadm := isAdmissibleInf_image_toDual_iff.mpr (h (hS.image OrderDual.ofDual) ha')
  rwa [himg] at hadm

/-- Every Riesz meet-distributive meet-semilattice is weakly meet-distributive. -/
instance IsDistribInf.toIsWeaklyDistribInf {A : Type*} [SemilatticeInf A] [IsDistribInf A] :
    IsWeaklyDistribInf A := isWeaklyDistribSup_orderDual_iff.mp inferInstance

/-- Every distributive lattice is a weakly distributive meet-semilattice. -/
instance instIsWeaklyDistribInfOfDistribLattice {L : Type*} [DistribLattice L] :
    IsWeaklyDistribInf L := inferInstance

/-- Order-dual meet-subfitness invariance along a `(⊓, ⊥, ⊤)`-preserving order-embedding
`e : A ↪o B` of bounded meet-semilattices satisfying finite shifted join-density and finite
admissible-supremum preservation. -/
theorem isMeetSubfit_iff_of_orderEmbedding
    {A B : Type*} [SemilatticeInf A] [BoundedOrder A] [SemilatticeInf B] [BoundedOrder B]
    (e : A ↪o B) (hbot : e ⊥ = ⊥) (htop : e ⊤ = ⊤) (hinf : ∀ x y : A, e (x ⊓ y) = e x ⊓ e y)
    (ha : ∀ b : B, ∃ F : Finset A, ∀ a : A, IsLUB ((fun x ↦ e (a ⊓ x)) '' (F : Set A)) (e a ⊓ b))
    (hb : ∀ (F : Finset A) (a : A),
      IsAdmissibleSup (F : Set A) a → IsLUB (e '' (F : Set A)) (e a)) :
    IsMeetSubfit A ↔ IsMeetSubfit B := by
  classical
  rw [← isJoinSubfit_orderDual_iff, ← isJoinSubfit_orderDual_iff (A := B)]
  refine isJoinSubfit_iff_of_orderEmbedding e.dual htop hbot
    (fun x y ↦ hinf (OrderDual.ofDual x) (OrderDual.ofDual y)) (fun b ↦ ?_) (fun F a hadm ↦ ?_)
  · obtain ⟨F, hF⟩ := ha (OrderDual.ofDual b)
    refine ⟨F.map OrderDual.toDual.toEmbedding, fun a ↦ ?_⟩
    have hFa := isGLB_image_toDual_iff.mpr (hF (OrderDual.ofDual a))
    have himg : OrderDual.toDual '' ((fun x ↦ e (OrderDual.ofDual a ⊓ x)) '' (F : Set A)) =
        (fun x ↦ e.dual (a ⊔ x)) ''
          ((F.map OrderDual.toDual.toEmbedding : Finset Aᵒᵈ) : Set Aᵒᵈ) := by
      ext y; simp only [Set.mem_image, Finset.coe_map, OrderDual.toDual.coe_toEmbedding,
        exists_exists_and_eq_and]; rfl
    rwa [himg] at hFa
  · let F₀ : Finset A := F.map OrderDual.ofDual.toEmbedding
    have hF_eq : (F : Set Aᵒᵈ) = OrderDual.toDual '' (F₀ : Set A) := finset_coe_map_ofDual F
    have hadm₀ := isAdmissibleInf_image_toDual_iff.mp (hF_eq ▸ hadm)
    have hlub := isGLB_image_toDual_iff.mpr (hb F₀ (OrderDual.ofDual a) hadm₀)
    have himg : OrderDual.toDual '' (e '' (F₀ : Set A)) = e.dual '' (F : Set Aᵒᵈ) := by
      rw [hF_eq]; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
    rwa [himg] at hlub

end AdmissibleSupAndWeaklyDistrib

end Order

/-! ### 2. Bounded join- and meet-subsemilattices and subfit-preserving extensions -/

/-- Bundled bounded join-subsemilattice of a bounded join-semilattice `B`, consisting of a subset
`carrier : Set B` closed under binary joins `⊔` and containing `⊥` and `⊤`. -/
@[ext]
structure BoundedSubsemilatticeSup (B : Type*) [SemilatticeSup B] [BoundedOrder B] where
  /-- Underlying subset of `B`. -/
  carrier : Set B
  /-- Closure of `carrier` under binary joins. -/
  supClosed' : SupClosed carrier
  /-- Membership of `⊥` in `carrier`. -/
  bot_mem' : (⊥ : B) ∈ carrier
  /-- Membership of `⊤` in `carrier`. -/
  top_mem' : (⊤ : B) ∈ carrier

namespace BoundedSubsemilatticeSup
variable {B : Type*} [SemilatticeSup B] [BoundedOrder B]

/-- `SetLike` coercion of a `BoundedSubsemilatticeSup B` to its underlying subset of `B`. -/
instance instSetLike : SetLike (BoundedSubsemilatticeSup B) B where
  coe A := A.carrier
  coe_injective A₁ A₂ h := by cases A₁; cases A₂; congr

/-- Partial order on `BoundedSubsemilatticeSup B` by set inclusion. -/
instance instPartialOrder : PartialOrder (BoundedSubsemilatticeSup B) :=
  .ofSetLike (BoundedSubsemilatticeSup B)

@[simp, grind =] theorem mem_mk (s : Set B) (hsup hbot htop) (x : B) :
    x ∈ mk s hsup hbot htop ↔ x ∈ s := Iff.rfl
@[simp, norm_cast] theorem coe_mk (s : Set B) (hsup hbot htop) :
    ((mk s hsup hbot htop : BoundedSubsemilatticeSup B) : Set B) = s := rfl

/-- The underlying set of a `BoundedSubsemilatticeSup` is closed under binary joins. -/
@[simp] theorem supClosed (A : BoundedSubsemilatticeSup B) : SupClosed (A : Set B) := A.supClosed'
/-- Binary join closure of membership in a `BoundedSubsemilatticeSup`. -/
theorem sup_mem {A : BoundedSubsemilatticeSup B} {x y : B} (hx : x ∈ A) (hy : y ∈ A) :
    x ⊔ y ∈ A := A.supClosed hx hy
/-- Every `BoundedSubsemilatticeSup` contains `⊥`. -/
@[simp] theorem bot_mem (A : BoundedSubsemilatticeSup B) : (⊥ : B) ∈ A := A.bot_mem'
/-- Every `BoundedSubsemilatticeSup` contains `⊤`. -/
@[simp] theorem top_mem (A : BoundedSubsemilatticeSup B) : (⊤ : B) ∈ A := A.top_mem'

/-- Induced binary join on `↥A`. -/
instance instSupCoe (A : BoundedSubsemilatticeSup B) : Max ↥A :=
  ⟨fun x y ↦ ⟨(x : B) ⊔ (y : B), A.sup_mem x.2 y.2⟩⟩

/-- Induced `SemilatticeSup` structure on `↥A`. -/
instance instSemilatticeSupCoe (A : BoundedSubsemilatticeSup B) : SemilatticeSup ↥A :=
  Subtype.coe_injective.semilatticeSup Subtype.val .rfl .rfl fun _ _ ↦ rfl

/-- Induced `BoundedOrder` structure on `↥A`. -/
instance instBoundedOrderCoe (A : BoundedSubsemilatticeSup B) : BoundedOrder ↥A where
  bot := ⟨⊥, A.bot_mem⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  top := ⟨⊤, A.top_mem⟩
  le_top _ := Subtype.coe_le_coe.mp le_top

/-- Default inhabited instance on `↥A` given by `⊥`. -/
instance instInhabitedCoe (A : BoundedSubsemilatticeSup B) : Inhabited ↥A := ⟨⊥⟩

@[simp, norm_cast, grind =] theorem coe_sup {A : BoundedSubsemilatticeSup B} (x y : ↥A) :
    ((x ⊔ y : ↥A) : B) = (x : B) ⊔ (y : B) := rfl
@[norm_cast] theorem coe_bot (A : BoundedSubsemilatticeSup B) : ((⊥ : ↥A) : B) = ⊥ := rfl
@[norm_cast] theorem coe_top (A : BoundedSubsemilatticeSup B) : ((⊤ : ↥A) : B) = ⊤ := rfl

/-- Canonical `(⊔, ⊥, ⊤)`-preserving order-embedding `↥A ↪o B` of a bounded join-subsemilattice. -/
@[expose] def subtypeOrderEmbedding (A : BoundedSubsemilatticeSup B) : ↥A ↪o B :=
  OrderEmbedding.subtype (· ∈ A)
/-- Unfolding equation for `BoundedSubsemilatticeSup.subtypeOrderEmbedding`. -/
theorem subtypeOrderEmbedding_def (A : BoundedSubsemilatticeSup B) :
    (A.subtypeOrderEmbedding : ↥A → B) = Subtype.val := rfl
@[simp, grind =] theorem subtypeOrderEmbedding_apply (A : BoundedSubsemilatticeSup B) (x : ↥A) :
    A.subtypeOrderEmbedding x = (x : B) := rfl

/-- Canonical `SupBotHom` inclusion `↥A → B` of a bounded join-subsemilattice. -/
@[expose] def subtypeSupBotHom (A : BoundedSubsemilatticeSup B) : SupBotHom ↥A B :=
  ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, rfl⟩
/-- Unfolding equation for `BoundedSubsemilatticeSup.subtypeSupBotHom`. -/
theorem subtypeSupBotHom_def (A : BoundedSubsemilatticeSup B) :
    (A.subtypeSupBotHom : ↥A → B) = Subtype.val := rfl
@[simp, grind =] theorem subtypeSupBotHom_apply (A : BoundedSubsemilatticeSup B) (x : ↥A) :
    A.subtypeSupBotHom x = (x : B) := rfl

/-- Subfitness invariance along a bounded join-subsemilattice extension
`A : BoundedSubsemilatticeSup B` satisfying shifted finite meet-density `(ha)` and finite
admissible-infimum preservation `(hb)`. -/
theorem isJoinSubfit_iff_of_finset_isGLB (A : BoundedSubsemilatticeSup B)
    (ha : ∀ b : B, ∃ F : Finset ↥A, ∀ a : ↥A,
      IsGLB ((fun x : ↥A ↦ (a : B) ⊔ (x : B)) '' (F : Set ↥A)) ((a : B) ⊔ b))
    (hb : ∀ (F : Finset ↥A) (a : ↥A),
      Order.IsAdmissibleInf (F : Set ↥A) a → IsGLB (Subtype.val '' (F : Set ↥A)) (a : B)) :
    Order.IsJoinSubfit ↥A ↔ Order.IsJoinSubfit B :=
  Order.isJoinSubfit_iff_of_orderEmbedding A.subtypeOrderEmbedding rfl rfl (fun _ _ ↦ rfl) ha hb

/-- When `B` is weakly join-distributive, shifted finite meet-density of
`A : BoundedSubsemilatticeSup B` is equivalent to ordinary finite meet-density in `B`. -/
theorem exists_finset_forall_isGLB_sup_iff_of_isWeaklyDistribSup [Order.IsWeaklyDistribSup B]
    (A : BoundedSubsemilatticeSup B) :
    (∀ b : B, ∃ F : Finset ↥A, ∀ a : ↥A,
        IsGLB ((fun x : ↥A ↦ (a : B) ⊔ (x : B)) '' (F : Set ↥A)) ((a : B) ⊔ b)) ↔
      (∀ b : B, ∃ F : Finset ↥A, IsGLB (Subtype.val '' (F : Set ↥A)) b) := by
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨F, hF⟩ := h b
    have h0 := hF ⊥; rw [coe_bot A] at h0
    exact ⟨F, by simpa only [bot_sup_eq] using h0⟩
  · obtain ⟨F, hF⟩ := h b
    have hadm := Order.IsWeaklyDistribSup.isAdmissibleInf_of_finite_isGLB
      (F.finite_toSet.image Subtype.val) hF
    refine ⟨F, fun a ↦ ?_⟩
    have himg : (· ⊔ (a : B)) '' (Subtype.val '' (F : Set ↥A)) =
        (fun x : ↥A ↦ (a : B) ⊔ (x : B)) '' (F : Set ↥A) := by
      rw [Set.image_image]; simp_rw [sup_comm _ (a : B)]
    simpa only [himg, sup_comm b (a : B)] using hadm.isGLB_sup (a : B)

/-- Join-subfitness invariance along a finitely meet-dense bounded join-subsemilattice of a weakly
distributive bounded join-semilattice preserving finite admissible infima. -/
theorem isJoinSubfit_iff_of_isWeaklyDistribSup [Order.IsWeaklyDistribSup B]
    (A : BoundedSubsemilatticeSup B)
    (hdense : ∀ b : B, ∃ F : Finset ↥A, IsGLB (Subtype.val '' (F : Set ↥A)) b)
    (hb : ∀ (F : Finset ↥A) (a : ↥A),
      Order.IsAdmissibleInf (F : Set ↥A) a → IsGLB (Subtype.val '' (F : Set ↥A)) (a : B)) :
    Order.IsJoinSubfit ↥A ↔ Order.IsJoinSubfit B :=
  A.isJoinSubfit_iff_of_finset_isGLB
    ((A.exists_finset_forall_isGLB_sup_iff_of_isWeaklyDistribSup).mpr hdense) hb

end BoundedSubsemilatticeSup

/-- Bundled bounded meet-subsemilattice of a bounded meet-semilattice `B`, consisting of a subset
`carrier : Set B` closed under binary meets `⊓` and containing `⊥` and `⊤`. -/
@[ext]
structure BoundedSubsemilatticeInf (B : Type*) [SemilatticeInf B] [BoundedOrder B] where
  /-- Underlying subset of `B`. -/
  carrier : Set B
  /-- Closure of `carrier` under binary meets. -/
  infClosed' : InfClosed carrier
  /-- Membership of `⊥` in `carrier`. -/
  bot_mem' : (⊥ : B) ∈ carrier
  /-- Membership of `⊤` in `carrier`. -/
  top_mem' : (⊤ : B) ∈ carrier

namespace BoundedSubsemilatticeInf
variable {B : Type*} [SemilatticeInf B] [BoundedOrder B]

/-- `SetLike` coercion of a `BoundedSubsemilatticeInf B` to its underlying subset of `B`. -/
instance instSetLike : SetLike (BoundedSubsemilatticeInf B) B where
  coe A := A.carrier
  coe_injective A₁ A₂ h := by cases A₁; cases A₂; congr

/-- Partial order on `BoundedSubsemilatticeInf B` by set inclusion. -/
instance instPartialOrder : PartialOrder (BoundedSubsemilatticeInf B) :=
  .ofSetLike (BoundedSubsemilatticeInf B)

@[simp, grind =] theorem mem_mk (s : Set B) (hinf hbot htop) (x : B) :
    x ∈ mk s hinf hbot htop ↔ x ∈ s := Iff.rfl
@[simp, norm_cast] theorem coe_mk (s : Set B) (hinf hbot htop) :
    ((mk s hinf hbot htop : BoundedSubsemilatticeInf B) : Set B) = s := rfl

/-- The underlying set of a `BoundedSubsemilatticeInf` is closed under binary meets. -/
@[simp] theorem infClosed (A : BoundedSubsemilatticeInf B) : InfClosed (A : Set B) := A.infClosed'
/-- Binary meet closure of membership in a `BoundedSubsemilatticeInf`. -/
theorem inf_mem {A : BoundedSubsemilatticeInf B} {x y : B} (hx : x ∈ A) (hy : y ∈ A) :
    x ⊓ y ∈ A := A.infClosed hx hy
/-- Every `BoundedSubsemilatticeInf` contains `⊥`. -/
@[simp] theorem bot_mem (A : BoundedSubsemilatticeInf B) : (⊥ : B) ∈ A := A.bot_mem'
/-- Every `BoundedSubsemilatticeInf` contains `⊤`. -/
@[simp] theorem top_mem (A : BoundedSubsemilatticeInf B) : (⊤ : B) ∈ A := A.top_mem'

/-- Induced binary meet on `↥A`. -/
instance instInfCoe (A : BoundedSubsemilatticeInf B) : Min ↥A :=
  ⟨fun x y ↦ ⟨(x : B) ⊓ (y : B), A.inf_mem x.2 y.2⟩⟩

/-- Induced `SemilatticeInf` structure on `↥A`. -/
instance instSemilatticeInfCoe (A : BoundedSubsemilatticeInf B) : SemilatticeInf ↥A :=
  Subtype.coe_injective.semilatticeInf Subtype.val .rfl .rfl fun _ _ ↦ rfl

/-- Induced `BoundedOrder` structure on `↥A`. -/
instance instBoundedOrderCoe (A : BoundedSubsemilatticeInf B) : BoundedOrder ↥A where
  bot := ⟨⊥, A.bot_mem⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  top := ⟨⊤, A.top_mem⟩
  le_top _ := Subtype.coe_le_coe.mp le_top

/-- Default inhabited instance on `↥A` given by `⊥`. -/
instance instInhabitedCoe (A : BoundedSubsemilatticeInf B) : Inhabited ↥A := ⟨⊥⟩

@[simp, norm_cast, grind =] theorem coe_inf {A : BoundedSubsemilatticeInf B} (x y : ↥A) :
    ((x ⊓ y : ↥A) : B) = (x : B) ⊓ (y : B) := rfl
@[norm_cast] theorem coe_bot (A : BoundedSubsemilatticeInf B) : ((⊥ : ↥A) : B) = ⊥ := rfl
@[norm_cast] theorem coe_top (A : BoundedSubsemilatticeInf B) : ((⊤ : ↥A) : B) = ⊤ := rfl

/-- Canonical `(⊓, ⊥, ⊤)`-preserving order-embedding `↥A ↪o B` of a bounded meet-subsemilattice. -/
@[expose] def subtypeOrderEmbedding (A : BoundedSubsemilatticeInf B) : ↥A ↪o B :=
  OrderEmbedding.subtype (· ∈ A)
/-- Unfolding equation for `BoundedSubsemilatticeInf.subtypeOrderEmbedding`. -/
theorem subtypeOrderEmbedding_def (A : BoundedSubsemilatticeInf B) :
    (A.subtypeOrderEmbedding : ↥A → B) = Subtype.val := rfl
@[simp, grind =] theorem subtypeOrderEmbedding_apply (A : BoundedSubsemilatticeInf B) (x : ↥A) :
    A.subtypeOrderEmbedding x = (x : B) := rfl

/-- Meet-subfitness invariance along a bounded meet-subsemilattice extension
`A : BoundedSubsemilatticeInf B` satisfying shifted finite join-density and finite
admissible-supremum preservation. -/
theorem isMeetSubfit_iff_of_finset_isLUB (A : BoundedSubsemilatticeInf B)
    (ha : ∀ b : B, ∃ F : Finset ↥A, ∀ a : ↥A,
      IsLUB ((fun x : ↥A ↦ (a : B) ⊓ (x : B)) '' (F : Set ↥A)) ((a : B) ⊓ b))
    (hb : ∀ (F : Finset ↥A) (a : ↥A),
      Order.IsAdmissibleSup (F : Set ↥A) a → IsLUB (Subtype.val '' (F : Set ↥A)) (a : B)) :
    Order.IsMeetSubfit ↥A ↔ Order.IsMeetSubfit B :=
  Order.isMeetSubfit_iff_of_orderEmbedding A.subtypeOrderEmbedding rfl rfl (fun _ _ ↦ rfl) ha hb

/-- When `B` is weakly meet-distributive, shifted finite join-density of
`A : BoundedSubsemilatticeInf B` is equivalent to ordinary finite join-density in `B`. -/
theorem exists_finset_forall_isLUB_inf_iff_of_isWeaklyDistribInf [Order.IsWeaklyDistribInf B]
    (A : BoundedSubsemilatticeInf B) :
    (∀ b : B, ∃ F : Finset ↥A, ∀ a : ↥A,
        IsLUB ((fun x : ↥A ↦ (a : B) ⊓ (x : B)) '' (F : Set ↥A)) ((a : B) ⊓ b)) ↔
      (∀ b : B, ∃ F : Finset ↥A, IsLUB (Subtype.val '' (F : Set ↥A)) b) := by
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨F, hF⟩ := h b
    have h0 := hF ⊤; rw [coe_top A] at h0
    exact ⟨F, by simpa only [top_inf_eq] using h0⟩
  · obtain ⟨F, hF⟩ := h b
    have hadm := Order.IsWeaklyDistribInf.isAdmissibleSup_of_finite_isLUB
      (F.finite_toSet.image Subtype.val) hF
    refine ⟨F, fun a ↦ ?_⟩
    have himg : (· ⊓ (a : B)) '' (Subtype.val '' (F : Set ↥A)) =
        (fun x : ↥A ↦ (a : B) ⊓ (x : B)) '' (F : Set ↥A) := by
      rw [Set.image_image]; simp_rw [inf_comm _ (a : B)]
    simpa only [himg, inf_comm b (a : B)] using hadm.isLUB_inf (a : B)

/-- Meet-subfitness invariance along a finitely join-dense bounded meet-subsemilattice of a weakly
meet-distributive bounded meet-semilattice preserving finite admissible suprema. -/
theorem isMeetSubfit_iff_of_isWeaklyDistribInf [Order.IsWeaklyDistribInf B]
    (A : BoundedSubsemilatticeInf B)
    (hdense : ∀ b : B, ∃ F : Finset ↥A, IsLUB (Subtype.val '' (F : Set ↥A)) b)
    (hb : ∀ (F : Finset ↥A) (a : ↥A),
      Order.IsAdmissibleSup (F : Set ↥A) a → IsLUB (Subtype.val '' (F : Set ↥A)) (a : B)) :
    Order.IsMeetSubfit ↥A ↔ Order.IsMeetSubfit B :=
  A.isMeetSubfit_iff_of_finset_isLUB
    ((A.exists_finset_forall_isLUB_inf_iff_of_isWeaklyDistribInf).mpr hdense) hb

end BoundedSubsemilatticeInf

/-! ### 3. Distributive lattice envelopes and categorical injective hulls -/

namespace Order

open _root_.Order PaperLib.Order

section CanonicalDistribEnvelope
variable {A : Type*} [SemilatticeSup A] [BoundedOrder A]

/-- Canonical Bruns--Lakser form of the distributive-envelope subfitness theorem: for any bounded
join-semilattice `A`, `A` is join-subfit if and only if the bounded sublattice
`BoundedSublattice.closure (Set.range (Order.SupInjectiveHull.eta A))` generated by `A` inside its
Bruns--Lakser injective hull is join-subfit. -/
theorem isJoinSubfit_iff_closure_range_eta :
    IsJoinSubfit A ↔
      IsJoinSubfit ↥(BoundedSublattice.closure (Set.range (SupInjectiveHull.eta A))) := by
  rw [← distribEnvelopeSublattice_def,
    ← PaperLib.OrderIso.isJoinSubfit_iff (DistribEnvelope.subtypeOrderIso A),
    isJoinSubfit_distribEnvelope_iff]

namespace DistribEnvelope

open _root_.Order.DistribEnvelope

variable (A) in
/-- The image of `Order.DistribEnvelope.eta A` bundled as a `BoundedSubsemilatticeSup` of
`Order.DistribEnvelope A`. -/
@[expose] def etaBoundedSubsemilatticeSup : BoundedSubsemilatticeSup (DistribEnvelope A) where
  carrier := Set.range (eta A)
  supClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, eta_sup x y⟩
  bot_mem' := ⟨⊥, eta_bot⟩
  top_mem' := ⟨⊤, eta_top⟩

/-- Unfolding equation for `Order.DistribEnvelope.etaBoundedSubsemilatticeSup`. -/
theorem etaBoundedSubsemilatticeSup_def :
    (etaBoundedSubsemilatticeSup A : Set (DistribEnvelope A)) = Set.range (eta A) := rfl
@[simp, grind =] theorem mem_etaBoundedSubsemilatticeSup_iff {u : DistribEnvelope A} :
    u ∈ etaBoundedSubsemilatticeSup A ↔ ∃ x : A, eta A x = u := Iff.rfl

private lemma isGLB_of_orderEmbedding_image {X Y : Type*} [Preorder X] [Preorder Y]
    (e : X ↪o Y) {S : Set X} {b : X} (h : IsGLB (e '' S) (e b)) : IsGLB S b :=
  ⟨fun s hs ↦ e.le_iff_le.mp (h.1 ⟨s, hs, rfl⟩), fun z hz ↦
    e.le_iff_le.mp (h.2 (by rintro _ ⟨s, hs, rfl⟩; exact e.monotone (hz hs)))⟩

private lemma isGLB_finset_inf {L ι : Type*} [SemilatticeInf L] [OrderTop L]
    (t : Finset ι) (f : ι → L) : IsGLB (f '' (t : Set ι)) (t.inf f) :=
  ⟨by rintro _ ⟨_, hi, rfl⟩; exact Finset.inf_le hi,
    fun _ hz ↦ Finset.le_inf fun i hi ↦ hz ⟨i, hi, rfl⟩⟩

private lemma finset_inf_sup_const {D ι : Type*} [DistribLattice D] [BoundedOrder D]
    (t : Finset ι) (f : ι → D) (c : D) : t.inf f ⊔ c = t.inf (fun i ↦ f i ⊔ c) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, sup_inf_right, ih]

private lemma finset_inf_sup_map {X D : Type*} [SemilatticeSup X] [DistribLattice D]
    [BoundedOrder D] (e : X ↪o D) (hsup : ∀ x y : X, e (x ⊔ y) = e x ⊔ e y)
    (F : Finset X) (c : X) : F.inf e ⊔ e c = F.inf (fun x ↦ e (x ⊔ c)) :=
  (finset_inf_sup_const F e (e c)).trans (Finset.inf_congr rfl fun x _ ↦ (hsup x c).symm)

private lemma finset_inf_le_iff_isAdmissibleInf {D : Type*} [DistribLattice D] [BoundedOrder D]
    [DecidableEq A] (e : A ↪o D) (hsup : ∀ x y : A, e (x ⊔ y) = e x ⊔ e y)
    (hadm : ∀ (F : Finset A) (a : A),
      IsAdmissibleInf (F : Set A) a → IsGLB (e '' (F : Set A)) (e a))
    (F : Finset A) (a : A) :
    F.inf e ≤ e a ↔ IsAdmissibleInf ((F.image (· ⊔ a) : Finset A) : Set A) a := by
  refine ⟨fun hle ↦ isAdmissibleInf_of_forall_isGLB_sup fun c ↦ ?_, fun ha ↦ ?_⟩
  · refine isGLB_of_orderEmbedding_image e ?_
    have himg : e '' ((· ⊔ c) '' ((F.image (· ⊔ a) : Finset A) : Set A)) =
        (fun x ↦ e ((x ⊔ a) ⊔ c)) '' (F : Set A) := by
      rw [Finset.coe_image, Set.image_image, Set.image_image]
    have hinf_eq : F.inf (fun x ↦ e ((x ⊔ a) ⊔ c)) = e (a ⊔ c) :=
      calc F.inf (fun x ↦ e ((x ⊔ a) ⊔ c))
          = F.inf (fun x ↦ e (x ⊔ a) ⊔ e c) := Finset.inf_congr rfl fun x _ ↦ hsup (x ⊔ a) c
        _ = F.inf (fun x ↦ e (x ⊔ a)) ⊔ e c :=
            (finset_inf_sup_const F (fun x ↦ e (x ⊔ a)) (e c)).symm
        _ = (F.inf e ⊔ e a) ⊔ e c := by rw [finset_inf_sup_map e hsup]
        _ = e (a ⊔ c) := by rw [sup_eq_right.mpr hle, hsup]
    rw [himg, ← hinf_eq]
    exact isGLB_finset_inf F fun x ↦ e ((x ⊔ a) ⊔ c)
  · have hglb := hadm (F.image (· ⊔ a)) a ha
    rw [Finset.coe_image, Set.image_image] at hglb
    have heq : F.inf e ⊔ e a = e a :=
      (finset_inf_sup_map e hsup F a).trans ((isGLB_finset_inf F fun x ↦ e (x ⊔ a)).unique hglb)
    exact le_sup_left.trans_eq heq

/-- Two finite infima of `Order.DistribEnvelope.eta A` satisfy `F₁.inf (eta A) ≤ F₂.inf (eta A)` if
and only if `F₁.inf e ≤ F₂.inf e` for any join-preserving embedding `e : A ↪o D` into a bounded
distributive lattice `D` preserving finite admissible infima. -/
theorem finset_inf_eta_le_iff {D : Type*} [DistribLattice D] [BoundedOrder D]
    (e : A ↪o D) (hsup : ∀ x y : A, e (x ⊔ y) = e x ⊔ e y)
    (hadm : ∀ (F : Finset A) (a : A),
      IsAdmissibleInf (F : Set A) a → IsGLB (e '' (F : Set A)) (e a))
    (F₁ F₂ : Finset A) :
    F₁.inf (eta A) ≤ F₂.inf (eta A) ↔ F₁.inf e ≤ F₂.inf e := by
  classical
  simp_rw [Finset.le_inf_iff]
  exact forall₂_congr fun a _ ↦
    (finset_inf_le_iff_isAdmissibleInf (eta A) eta_sup
      (fun _ _ hb ↦ isGLB_image_eta_of_isAdmissibleInf hb) F₁ a).trans
      (finset_inf_le_iff_isAdmissibleInf e hsup hadm F₁ a).symm

section UniversalCharacterization
variable {D : Type*} [DistribLattice D] [BoundedOrder D] (e : A ↪o D)
  (hsup : ∀ x y : A, e (x ⊔ y) = e x ⊔ e y)
  (hdense : ∀ d : D, ∃ F : Finset A, F.inf e = d)
  (hadm : ∀ (F : Finset A) (a : A),
    IsAdmissibleInf (F : Set A) a → IsGLB (e '' (F : Set A)) (e a))

/-- Universal characterization of `Order.DistribEnvelope A`: if `D` is any bounded distributive
lattice and `e : A ↪o D` preserves binary joins, generates `D` via finite infima, and preserves
finite admissible infima of `A`, then `Order.DistribEnvelope A` is order-isomorphic to `D` via an
`OrderIso` commuting with `Order.DistribEnvelope.eta A` and `e`. -/
noncomputable def orderIsoOfFinsetInf : DistribEnvelope A ≃o D :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun u ↦ (exists_finset_inf_eta_eq u).choose.inf e)
      fun {u₁ u₂} ↦ (finset_inf_eta_le_iff e hsup hadm _ _).symm.trans
        (by rw [(exists_finset_inf_eta_eq u₁).choose_spec,
          (exists_finset_inf_eta_eq u₂).choose_spec]))
    fun d ↦
      let ⟨F, hFd⟩ := hdense d
      ⟨F.inf (eta A), by
        have hspec := (exists_finset_inf_eta_eq (F.inf (eta A))).choose_spec
        exact (le_antisymm
          ((finset_inf_eta_le_iff e hsup hadm _ F).mp hspec.le)
          ((finset_inf_eta_le_iff e hsup hadm F _).mp hspec.ge)).trans hFd⟩

/-- Evaluation of `Order.DistribEnvelope.orderIsoOfFinsetInf` on finite infima of `eta A`. -/
theorem orderIsoOfFinsetInf_finset_inf (F : Finset A) :
    orderIsoOfFinsetInf e hsup hdense hadm (F.inf (eta A)) = F.inf e := by
  have hspec := (exists_finset_inf_eta_eq (F.inf (eta A))).choose_spec
  exact le_antisymm
    ((finset_inf_eta_le_iff e hsup hadm _ F).mp hspec.le)
    ((finset_inf_eta_le_iff e hsup hadm F _).mp hspec.ge)

@[simp, grind =] theorem orderIsoOfFinsetInf_eta (a : A) :
    orderIsoOfFinsetInf e hsup hdense hadm (eta A a) = e a := by
  simpa only [Finset.inf_singleton] using orderIsoOfFinsetInf_finset_inf e hsup hdense hadm {a}

@[simp, grind =] theorem orderIsoOfFinsetInf_symm_apply (a : A) :
    (orderIsoOfFinsetInf e hsup hdense hadm).symm (e a) = eta A a :=
  (orderIsoOfFinsetInf e hsup hdense hadm).symm_apply_eq.mpr
    (orderIsoOfFinsetInf_eta e hsup hdense hadm a).symm

/-- Uniqueness of `Order.DistribEnvelope.orderIsoOfFinsetInf`: any `OrderIso`
`ψ : DistribEnvelope A ≃o D` commuting with `eta A` and `e` equals `orderIsoOfFinsetInf`. -/
theorem orderIsoOfFinsetInf_unique (ψ : DistribEnvelope A ≃o D)
    (hψ : ∀ a : A, ψ (eta A a) = e a) : ψ = orderIsoOfFinsetInf e hsup hdense hadm := by
  classical
  ext u
  obtain ⟨F, rfl⟩ := exists_finset_inf_eta_eq u
  rw [orderIsoOfFinsetInf_finset_inf]
  induction F using Finset.induction_on with
  | empty => simp [map_top]
  | insert x s _ ih => rw [Finset.inf_insert, Finset.inf_insert, map_inf, hψ, ih]

end UniversalCharacterization
end DistribEnvelope
end CanonicalDistribEnvelope

end Order

/-! ### 4. Categorical injective hulls in `SemilatSupCat` -/

namespace SemilatSupCat
open CategoryTheory

section GeneralInjectiveHull
variable {A E : Type u} [SemilatticeSup A] [OrderBot A]

/-- Any injective object `E` in `SemilatSupCat` equipped with an essential monomorphism
`i : SupBotHom A E` admits an order isomorphism `E ≃o Order.SupInjectiveHull A` commuting with `i`
and `Order.SupInjectiveHull.eta A`. -/
noncomputable def orderIsoSupInjectiveHull [SemilatticeSup E] [OrderBot E]
    [Injective (_root_.SemilatSupCat.of E)]
    {i : SupBotHom A E} (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    E ≃o Order.SupInjectiveHull A :=
  (_root_.SemilatSupCat.exists_orderIso_of_isEssentialMono hi
    (_root_.SemilatSupCat.isEssentialMono_eta A)).choose

@[simp, grind =] theorem orderIsoSupInjectiveHull_apply_hom [SemilatticeSup E] [OrderBot E]
    [Injective (_root_.SemilatSupCat.of E)] {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) (a : A) :
    orderIsoSupInjectiveHull hi (i a) = Order.SupInjectiveHull.eta A a :=
  (_root_.SemilatSupCat.exists_orderIso_of_isEssentialMono hi
    (_root_.SemilatSupCat.isEssentialMono_eta A)).choose_spec a

@[simp, grind =] theorem orderIsoSupInjectiveHull_symm_eta [SemilatticeSup E] [OrderBot E]
    [Injective (_root_.SemilatSupCat.of E)] {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) (a : A) :
    (orderIsoSupInjectiveHull hi).symm (Order.SupInjectiveHull.eta A a) = i a :=
  (orderIsoSupInjectiveHull hi).symm_apply_eq.mpr (orderIsoSupInjectiveHull_apply_hom hi a).symm

/-- Any injective hull `E` of `A` in `SemilatSupCat` is a distributive join-semilattice. -/
theorem isDistribSup_of_isEssentialMono [SemilatticeSup E] [OrderBot E]
    [Injective (_root_.SemilatSupCat.of E)]
    {i : SupBotHom A E} (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    Order.IsDistribSup E :=
  (orderIsoSupInjectiveHull hi).isDistribSup_iff.mpr inferInstance

/-- Any lattice `E` that is an injective hull of `A` in `SemilatSupCat` carries a `DistribLattice`
structure whose underlying `Lattice` agrees definitionally with `‹Lattice E›`. -/
@[reducible] def distribLatticeOfIsEssentialMono [Lattice E] [OrderBot E]
    [Injective (_root_.SemilatSupCat.of E)]
    {i : SupBotHom A E} (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    DistribLattice E :=
  let _ : Order.IsDistribSup E := isDistribSup_of_isEssentialMono hi
  DistribLattice.ofIsDistribSup E

/-- Every essential monomorphism `i : SupBotHom A E` into an injective object `E` of
`SemilatSupCat` preserves all admissible infima of `A`. -/
theorem isGLB_image_of_isEssentialMono_of_isAdmissibleInf [SemilatticeSup E] [OrderBot E]
    [Injective (_root_.SemilatSupCat.of E)] {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i))
    {S : Set A} {a : A} (h : Order.IsAdmissibleInf S a) : IsGLB (i '' S) (i a) := by
  let e := orderIsoSupInjectiveHull hi
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact OrderHomClass.mono i (h.isGLB.1 hs), fun y hy ↦ ?_⟩
  rw [← e.le_iff_le, orderIsoSupInjectiveHull_apply_hom]
  refine (Order.SupInjectiveHull.isGLB_image_eta_of_isAdmissibleInf h).2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact orderIsoSupInjectiveHull_apply_hom hi s ▸ e.monotone (hy ⟨s, hs, rfl⟩)

end GeneralInjectiveHull

/-- Every essential monomorphism `i : SupBotHom A E` from a bounded join-semilattice `A` into a
bounded join-semilattice `E` that is injective in `SemilatSupCat` preserves `⊤`. -/
theorem map_top_of_isEssentialMono {A E : Type u} [SemilatticeSup A] [BoundedOrder A]
    [SemilatticeSup E] [BoundedOrder E] [Injective (_root_.SemilatSupCat.of E)]
    {i : SupBotHom A E} (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    i (⊤ : A) = ⊤ :=
  (orderIsoSupInjectiveHull hi).injective <| by
    rw [orderIsoSupInjectiveHull_apply_hom, Order.SupInjectiveHull.eta_top, map_top]

section GeneralCategoricalEnvelope
variable {A E : Type u} [SemilatticeSup A] [BoundedOrder A]
  [Lattice E] [BoundedOrder E] [Injective (_root_.SemilatSupCat.of E)]

/-- For any injective hull `(E, i)` of a bounded join-semilattice `A` in `SemilatSupCat`, the
generated bounded sublattice `BoundedSublattice.closure (Set.range i)` inherits a `DistribLattice`
structure whose underlying `Lattice` agrees definitionally with its standard `Sublattice` lattice
structure. -/
@[reducible] def distribLatticeClosureRangeOfIsEssentialMono {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    DistribLattice ↥(BoundedSublattice.closure (Set.range i)) :=
  let _ : DistribLattice E := distribLatticeOfIsEssentialMono hi
  inferInstance

private lemma orderIso_mem_closure {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [Lattice L₂] [BoundedOrder L₂] (e : L₁ ≃o L₂) {s : Set L₁} {t : BoundedSublattice L₂}
    (hst : e '' s ⊆ t) {x : L₁} (hx : x ∈ BoundedSublattice.closure s) : e x ∈ t :=
  let S : BoundedSublattice L₁ :=
    { carrier := {y : L₁ | e y ∈ t}
      supClosed' := fun y₁ hy₁ y₂ hy₂ ↦
        show e (y₁ ⊔ y₂) ∈ t from e.map_sup y₁ y₂ ▸ t.sup_mem hy₁ hy₂
      infClosed' := fun y₁ hy₁ y₂ hy₂ ↦
        show e (y₁ ⊓ y₂) ∈ t from e.map_inf y₁ y₂ ▸ t.inf_mem hy₁ hy₂
      bot_mem' := show e ⊥ ∈ t from e.map_bot ▸ t.bot_mem
      top_mem' := show e ⊤ ∈ t from e.map_top ▸ t.top_mem }
  (BoundedSublattice.closure_le (S := S).mpr fun a ha ↦ hst ⟨a, ha, rfl⟩) hx

/-- Elements of `BoundedSublattice.closure (Set.range i)` map into
`Order.distribEnvelopeSublattice A` under `SemilatSupCat.orderIsoSupInjectiveHull`. -/
theorem orderIsoSupInjectiveHull_mem_distribEnvelopeSublattice {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) {x : E}
    (hx : x ∈ BoundedSublattice.closure (Set.range i)) :
    orderIsoSupInjectiveHull hi x ∈ Order.distribEnvelopeSublattice A :=
  orderIso_mem_closure (orderIsoSupInjectiveHull hi)
    (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        rw [orderIsoSupInjectiveHull_apply_hom]
        exact Order.eta_mem_distribEnvelopeSublattice a) hx

/-- Elements of `Order.distribEnvelopeSublattice A` map into
`BoundedSublattice.closure (Set.range i)` under the inverse of `orderIsoSupInjectiveHull`. -/
theorem orderIsoSupInjectiveHull_symm_mem_closure_range {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) {u : Order.SupInjectiveHull A}
    (hu : u ∈ Order.distribEnvelopeSublattice A) :
    (orderIsoSupInjectiveHull hi).symm u ∈ BoundedSublattice.closure (Set.range i) :=
  orderIso_mem_closure (orderIsoSupInjectiveHull hi).symm
    (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        rw [orderIsoSupInjectiveHull_symm_eta]
        exact BoundedSublattice.subset_closure (Set.range i) ⟨a, rfl⟩)
    (Order.distribEnvelopeSublattice_def A ▸ hu)

/-- Order isomorphism between the bounded sublattice `BoundedSublattice.closure (Set.range i)`
generated inside any categorical injective hull `(E, i)` of `A` in `SemilatSupCat` and the
canonical distributive lattice envelope `Order.DistribEnvelope A`. -/
noncomputable def closureRangeOrderIsoDistribEnvelope {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    ↥(BoundedSublattice.closure (Set.range i)) ≃o Order.DistribEnvelope A where
  toFun x := ⟨orderIsoSupInjectiveHull hi x.1,
    orderIsoSupInjectiveHull_mem_distribEnvelopeSublattice hi x.2⟩
  invFun u := ⟨(orderIsoSupInjectiveHull hi).symm u.val,
    orderIsoSupInjectiveHull_symm_mem_closure_range hi u.property⟩
  left_inv x := Subtype.ext ((orderIsoSupInjectiveHull hi).symm_apply_apply x.1)
  right_inv u := Order.DistribEnvelope.ext ((orderIsoSupInjectiveHull hi).apply_symm_apply u.val)
  map_rel_iff' := (orderIsoSupInjectiveHull hi).map_rel_iff'

@[simp, grind =] theorem closureRangeOrderIsoDistribEnvelope_apply_hom {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) (a : A) :
    closureRangeOrderIsoDistribEnvelope hi
        ⟨i a, BoundedSublattice.subset_closure (Set.range i) ⟨a, rfl⟩⟩ =
      Order.DistribEnvelope.eta A a :=
  Order.DistribEnvelope.ext (orderIsoSupInjectiveHull_apply_hom hi a)

/-- General categorical injective-hull form of the distributive-envelope subfitness theorem: for
any bounded join-semilattice `A`, any bounded lattice `E` that is injective in `SemilatSupCat`, and
any essential monomorphism `i : SupBotHom A E` in `SemilatSupCat`, `A` is join-subfit if and only if
the bounded sublattice `BoundedSublattice.closure (Set.range i)` generated by `A` in `E` is
join-subfit. -/
theorem isJoinSubfit_iff_closure_range_of_isEssentialMono {i : SupBotHom A E}
    (hi : IsEssentialMono (_root_.SemilatSupCat.ofHom i)) :
    Order.IsJoinSubfit A ↔ Order.IsJoinSubfit ↥(BoundedSublattice.closure (Set.range i)) := by
  rw [PaperLib.OrderIso.isJoinSubfit_iff (closureRangeOrderIsoDistribEnvelope hi),
    Order.isJoinSubfit_distribEnvelope_iff]

end GeneralCategoricalEnvelope

end SemilatSupCat

/-! ### 5. Order-dual meet-semilattice injective hull and distributive envelope -/

namespace Order

open _root_.Order PaperLib.Order

/-- Order-dual Bruns--Lakser injective hull `(Order.SupInjectiveHull Aᵒᵈ)ᵒᵈ` of a meet-semilattice
`A`. -/
abbrev InfInjectiveHull (A : Type*) [SemilatticeInf A] : Type _ := (SupInjectiveHull Aᵒᵈ)ᵒᵈ
/-- Unfolding equation for `Order.InfInjectiveHull`. -/
theorem infInjectiveHull_def (A : Type*) [SemilatticeInf A] :
    InfInjectiveHull A = (SupInjectiveHull Aᵒᵈ)ᵒᵈ := rfl

namespace InfInjectiveHull
section Basic
variable {A : Type*} [SemilatticeInf A]

variable (A) in
/-- Canonical `(⊓, ⊥, ⊤)`-preserving order-embedding `A ↪o Order.InfInjectiveHull A`. -/
@[expose] def eta : A ↪o InfInjectiveHull A where
  toFun x := OrderDual.toDual (SupInjectiveHull.eta Aᵒᵈ (OrderDual.toDual x))
  inj' _ _ h := OrderDual.toDual.injective
    (SupInjectiveHull.eta_injective (OrderDual.toDual.injective h))
  map_rel_iff' := SupInjectiveHull.eta_le_eta_iff

/-- Unfolding equation for `Order.InfInjectiveHull.eta`. -/
theorem eta_def (x : A) :
    eta A x = OrderDual.toDual (SupInjectiveHull.eta Aᵒᵈ (OrderDual.toDual x)) := rfl
@[grind =] theorem eta_le_eta_iff {x y : A} : eta A x ≤ eta A y ↔ x ≤ y := (eta A).le_iff_le
@[simp, grind =] theorem eta_inf (x y : A) : eta A (x ⊓ y) = eta A x ⊓ eta A y :=
  congr_arg OrderDual.toDual (SupInjectiveHull.eta_sup (OrderDual.toDual x) (OrderDual.toDual y))
@[simp, grind =] theorem eta_bot [OrderBot A] : eta A (⊥ : A) = ⊥ :=
  congr_arg OrderDual.toDual (SupInjectiveHull.eta_top (A := Aᵒᵈ))
@[simp, grind =] theorem eta_top [OrderTop A] : eta A (⊤ : A) = ⊤ :=
  congr_arg OrderDual.toDual (SupInjectiveHull.eta_bot (A := Aᵒᵈ))

/-- `Order.InfInjectiveHull.eta A` preserves every admissible supremum in `A`. -/
theorem isLUB_image_eta_of_isAdmissibleSup {S : Set A} {a : A}
    (h : IsAdmissibleSup S a) : IsLUB (eta A '' S) (eta A a) := by
  have hglb :=
    SupInjectiveHull.isGLB_image_eta_of_isAdmissibleInf (isAdmissibleInf_image_toDual_iff.mpr h)
  have himg : OrderDual.toDual '' (eta A '' S) =
      SupInjectiveHull.eta Aᵒᵈ '' (OrderDual.toDual '' S) :=
    Set.ext fun y ↦
      ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨OrderDual.toDual s, ⟨s, hs, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨eta A s, ⟨s, hs, rfl⟩, rfl⟩⟩
  exact isGLB_image_toDual_iff.mp (himg.symm ▸ hglb)

end Basic
end InfInjectiveHull

/-- The *distributive lattice envelope* `(Order.DistribEnvelope Aᵒᵈ)ᵒᵈ` of a bounded
meet-semilattice `A`. -/
abbrev MeetDistribEnvelope (A : Type*) [SemilatticeInf A] [BoundedOrder A] : Type _ :=
  (DistribEnvelope Aᵒᵈ)ᵒᵈ
/-- Unfolding equation for `Order.MeetDistribEnvelope`. -/
theorem meetDistribEnvelope_def (A : Type*) [SemilatticeInf A] [BoundedOrder A] :
    MeetDistribEnvelope A = (DistribEnvelope Aᵒᵈ)ᵒᵈ := rfl

section MeetDistribEnvelopeAPI
variable {A : Type*} [SemilatticeInf A] [BoundedOrder A]

/-- A bounded meet-semilattice `A` is meet-subfit if and only if its distributive lattice envelope
`Order.MeetDistribEnvelope A` is meet-subfit. -/
@[grind =] theorem isMeetSubfit_iff_meetDistribEnvelope :
    IsMeetSubfit A ↔ IsMeetSubfit (MeetDistribEnvelope A) := by
  rw [isMeetSubfit_orderDual_iff, isJoinSubfit_distribEnvelope_iff, isJoinSubfit_orderDual_iff]

namespace MeetDistribEnvelope

variable (A) in
/-- Canonical `(⊓, ⊥, ⊤)`-preserving order-embedding `A ↪o Order.MeetDistribEnvelope A`. -/
@[expose] def eta : A ↪o MeetDistribEnvelope A where
  toFun x := OrderDual.toDual (DistribEnvelope.eta Aᵒᵈ (OrderDual.toDual x))
  inj' _ _ h := OrderDual.toDual.injective
    (DistribEnvelope.eta_injective (OrderDual.toDual.injective h))
  map_rel_iff' := DistribEnvelope.eta_le_eta_iff

/-- Unfolding equation for `Order.MeetDistribEnvelope.eta`. -/
theorem eta_def (x : A) :
    eta A x = OrderDual.toDual (DistribEnvelope.eta Aᵒᵈ (OrderDual.toDual x)) := rfl
@[grind =] theorem eta_le_eta_iff {x y : A} : eta A x ≤ eta A y ↔ x ≤ y := (eta A).le_iff_le
/-- `Order.MeetDistribEnvelope.eta A` is injective. -/
theorem eta_injective : Function.Injective (eta A) := (eta A).injective
@[simp, grind =] theorem eta_inf (x y : A) : eta A (x ⊓ y) = eta A x ⊓ eta A y :=
  congr_arg OrderDual.toDual (DistribEnvelope.eta_sup (OrderDual.toDual x) (OrderDual.toDual y))
@[simp, grind =] theorem eta_bot : eta A (⊥ : A) = ⊥ :=
  congr_arg OrderDual.toDual (DistribEnvelope.eta_top (A := Aᵒᵈ))
@[simp, grind =] theorem eta_top : eta A (⊤ : A) = ⊤ :=
  congr_arg OrderDual.toDual (DistribEnvelope.eta_bot (A := Aᵒᵈ))

private lemma ofDual_map_sup_eta (G : Finset Aᵒᵈ) :
    OrderDual.ofDual ((G.map OrderDual.ofDual.toEmbedding).sup (eta A)) =
      G.inf (DistribEnvelope.eta Aᵒᵈ) := by
  classical
  induction G using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih =>
    rw [Finset.map_insert, Finset.sup_insert, Finset.inf_insert]; exact congr_arg₂ (· ⊓ ·) rfl ih

/-- Every element of `Order.MeetDistribEnvelope A` is the `Finset.sup` of `eta A` over a finite
subset of `A`. -/
theorem exists_finset_sup_eta_eq (b : MeetDistribEnvelope A) :
    ∃ F : Finset A, F.sup (eta A) = b := by
  obtain ⟨G, hG⟩ := DistribEnvelope.exists_finset_inf_eta_eq (OrderDual.ofDual b)
  exact ⟨G.map OrderDual.ofDual.toEmbedding,
    OrderDual.ofDual.injective ((ofDual_map_sup_eta G).trans hG)⟩

/-- `Order.MeetDistribEnvelope.eta A` preserves every admissible supremum in `A`. -/
theorem isLUB_image_eta_of_isAdmissibleSup {S : Set A} {a : A}
    (h : IsAdmissibleSup S a) : IsLUB (eta A '' S) (eta A a) := by
  have hglb :=
    DistribEnvelope.isGLB_image_eta_of_isAdmissibleInf (isAdmissibleInf_image_toDual_iff.mpr h)
  have himg : OrderDual.toDual '' (eta A '' S) =
      DistribEnvelope.eta Aᵒᵈ '' (OrderDual.toDual '' S) :=
    Set.ext fun y ↦
      ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨OrderDual.toDual s, ⟨s, hs, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨eta A s, ⟨s, hs, rfl⟩, rfl⟩⟩
  exact isGLB_image_toDual_iff.mp (himg.symm ▸ hglb)

private lemma toDual_finset_sup {L ι : Type*} [SemilatticeSup L] [OrderBot L]
    (t : Finset ι) (f : ι → L) :
    OrderDual.toDual (t.sup f) = t.inf (fun i ↦ OrderDual.toDual (f i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.inf_insert]; exact congr_arg₂ (· ⊓ ·) rfl ih

/-- Dual finite-infimum generation witness on `Dᵒᵈ` from finite-supremum generation on `D`. -/
theorem dual_exists_finset_inf {X D : Type*} [Preorder X] [DistribLattice D] [BoundedOrder D]
    (e : X ↪o D) (hdense : ∀ d : D, ∃ F : Finset X, F.sup e = d) (d : Dᵒᵈ) :
    ∃ F : Finset Xᵒᵈ, F.inf e.dual = d := by
  obtain ⟨F, hF⟩ := hdense (OrderDual.ofDual d)
  refine ⟨F.map OrderDual.toDual.toEmbedding, ?_⟩
  have hsup_eq := congr_arg OrderDual.toDual hF
  rw [toDual_finset_sup] at hsup_eq; rwa [Finset.inf_map]

/-- Dual finite admissible-infimum preservation on `Xᵒᵈ` from finite admissible-supremum
preservation on `X`. -/
theorem dual_isGLB_of_isAdmissibleInf {X D : Type*} [SemilatticeInf X] [DistribLattice D]
    (e : X ↪o D)
    (hadm : ∀ (F : Finset X) (a : X),
      IsAdmissibleSup (F : Set X) a → IsLUB (e '' (F : Set X)) (e a))
    (F : Finset Xᵒᵈ) (a : Xᵒᵈ) (ha : IsAdmissibleInf (F : Set Xᵒᵈ) a) :
    IsGLB (e.dual '' (F : Set Xᵒᵈ)) (e.dual a) := by
  let F₀ : Finset X := F.map OrderDual.ofDual.toEmbedding
  have hF_eq : (F : Set Xᵒᵈ) = OrderDual.toDual '' (F₀ : Set X) := finset_coe_map_ofDual F
  have hlub := isGLB_image_toDual_iff.mpr
    (hadm F₀ (OrderDual.ofDual a) (isAdmissibleInf_image_toDual_iff.mp (hF_eq ▸ ha)))
  have himg : OrderDual.toDual '' (e '' (F₀ : Set X)) = e.dual '' (F : Set Xᵒᵈ) := by
    rw [hF_eq]; ext y; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
  rwa [himg] at hlub

section UniversalCharacterization
variable {D : Type*} [DistribLattice D] [BoundedOrder D] (e : A ↪o D)
  (hinf : ∀ x y : A, e (x ⊓ y) = e x ⊓ e y)
  (hdense : ∀ d : D, ∃ F : Finset A, F.sup e = d)
  (hadm : ∀ (F : Finset A) (a : A),
    IsAdmissibleSup (F : Set A) a → IsLUB (e '' (F : Set A)) (e a))

/-- Universal characterization of `Order.MeetDistribEnvelope A`: if `D` is any bounded distributive
lattice and `e : A ↪o D` preserves binary meets, generates `D` via finite suprema, and preserves
finite admissible suprema of `A`, then `Order.MeetDistribEnvelope A` is order-isomorphic to `D` via
an `OrderIso` commuting with `Order.MeetDistribEnvelope.eta A` and `e`. -/
noncomputable def orderIsoOfFinsetSup : MeetDistribEnvelope A ≃o D :=
  (DistribEnvelope.orderIsoOfFinsetInf (A := Aᵒᵈ) (D := Dᵒᵈ) e.dual
    (fun x y ↦ hinf (OrderDual.ofDual x) (OrderDual.ofDual y))
    (dual_exists_finset_inf e hdense) (dual_isGLB_of_isAdmissibleInf e hadm)).dual

@[simp, grind =] theorem orderIsoOfFinsetSup_eta (a : A) :
    orderIsoOfFinsetSup e hinf hdense hadm (eta A a) = e a :=
  congr_arg OrderDual.ofDual
    (DistribEnvelope.orderIsoOfFinsetInf_eta (A := Aᵒᵈ) (D := Dᵒᵈ) e.dual
      (fun x y ↦ hinf (OrderDual.ofDual x) (OrderDual.ofDual y))
      (dual_exists_finset_inf e hdense) (dual_isGLB_of_isAdmissibleInf e hadm)
      (OrderDual.toDual a))

@[simp, grind =] theorem orderIsoOfFinsetSup_symm_apply (a : A) :
    (orderIsoOfFinsetSup e hinf hdense hadm).symm (e a) = eta A a :=
  (orderIsoOfFinsetSup e hinf hdense hadm).symm_apply_eq.mpr
    (orderIsoOfFinsetSup_eta e hinf hdense hadm a).symm

/-- Uniqueness of `Order.MeetDistribEnvelope.orderIsoOfFinsetSup`: any `OrderIso`
`ψ : MeetDistribEnvelope A ≃o D` commuting with `eta A` and `e` equals `orderIsoOfFinsetSup`. -/
theorem orderIsoOfFinsetSup_unique (ψ : MeetDistribEnvelope A ≃o D)
    (hψ : ∀ a : A, ψ (eta A a) = e a) : ψ = orderIsoOfFinsetSup e hinf hdense hadm := by
  classical
  ext u
  obtain ⟨F, rfl⟩ := exists_finset_sup_eta_eq u
  have hφ := orderIsoOfFinsetSup_eta e hinf hdense hadm
  induction F using Finset.induction_on with
  | empty => simp [map_bot]
  | insert x s _ ih => rw [Finset.sup_insert, map_sup, map_sup, hψ, hφ, ih]

end UniversalCharacterization
end MeetDistribEnvelope
end MeetDistribEnvelopeAPI

end Order

/-! ### 6. Concrete identification on Section 3's counterexample and principal cones -/

namespace Order.SubfitCounterexample

/-- `MeetSemilatticeA` embedded as a bundled `BoundedSubsemilatticeInf` inside
`↥envelopeSublatticeB`. -/
@[expose] def subsemilatticeInfA : BoundedSubsemilatticeInf ↥envelopeSublatticeB where
  carrier := {x : ↥envelopeSublatticeB | (x : Set ℕ) ∈ carrierA}
  infClosed' _ hx _ hy := inter_mem_carrierA hx hy
  bot_mem' := empty_mem_carrierA
  top_mem' := univ_mem_carrierA

/-- Unfolding equation for `Order.SubfitCounterexample.subsemilatticeInfA`. -/
theorem subsemilatticeInfA_def :
    (subsemilatticeInfA : Set ↥envelopeSublatticeB) =
      {x : ↥envelopeSublatticeB | (x : Set ℕ) ∈ carrierA} := rfl
@[simp, grind =] theorem mem_subsemilatticeInfA_iff {x : ↥envelopeSublatticeB} :
    x ∈ subsemilatticeInfA ↔ (x : Set ℕ) ∈ carrierA := Iff.rfl

/-- Canonical `(⊓, ⊥, ⊤)`-preserving order-embedding `MeetSemilatticeA ↪o ↥envelopeSublatticeB`. -/
@[expose] def toEnvelopeSublatticeB : MeetSemilatticeA ↪o ↥envelopeSublatticeB where
  toFun x := ⟨(x : Set ℕ), mem_envelopeSublatticeB_iff.mpr (Or.inl x.coe_mem_carrierA)⟩
  inj' _ _ h := MeetSemilatticeA.ext (congr_arg Subtype.val h)
  map_rel_iff' := Iff.rfl

/-- Unfolding equation for `Order.SubfitCounterexample.toEnvelopeSublatticeB`. -/
theorem toEnvelopeSublatticeB_def (x : MeetSemilatticeA) :
    toEnvelopeSublatticeB x =
      ⟨(x : Set ℕ), mem_envelopeSublatticeB_iff.mpr (Or.inl x.coe_mem_carrierA)⟩ := rfl
@[simp, norm_cast, grind =] theorem coe_toEnvelopeSublatticeB (x : MeetSemilatticeA) :
    (toEnvelopeSublatticeB x : Set ℕ) = (x : Set ℕ) := rfl
@[simp, grind =] theorem toEnvelopeSublatticeB_inf (x y : MeetSemilatticeA) :
    toEnvelopeSublatticeB (x ⊓ y) = toEnvelopeSublatticeB x ⊓ toEnvelopeSublatticeB y := rfl
@[simp, grind =] theorem toEnvelopeSublatticeB_bot :
    toEnvelopeSublatticeB ⊥ = (⊥ : ↥envelopeSublatticeB) := rfl
@[simp, grind =] theorem toEnvelopeSublatticeB_top :
    toEnvelopeSublatticeB ⊤ = (⊤ : ↥envelopeSublatticeB) := rfl

/-- Order isomorphism `MeetSemilatticeA ≃o ↥subsemilatticeInfA`. -/
@[expose] def meetSemilatticeAOrderIsoSub : MeetSemilatticeA ≃o ↥subsemilatticeInfA where
  toFun x := ⟨toEnvelopeSublatticeB x, x.coe_mem_carrierA⟩
  invFun y := ⟨(y.1 : Set ℕ), y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Unfolding equation for `Order.SubfitCounterexample.meetSemilatticeAOrderIsoSub`. -/
theorem meetSemilatticeAOrderIsoSub_def (x : MeetSemilatticeA) :
    meetSemilatticeAOrderIsoSub x = ⟨toEnvelopeSublatticeB x, x.coe_mem_carrierA⟩ := rfl
@[simp, grind =] theorem coe_meetSemilatticeAOrderIsoSub (x : MeetSemilatticeA) :
    (meetSemilatticeAOrderIsoSub x : ↥envelopeSublatticeB) = toEnvelopeSublatticeB x := rfl

private lemma infinite_Ici_three' : (Set.Ici 3 : Set ℕ).Infinite := fun hfin ↦ by
  have huniv : ({0, 1, 2} ∪ Set.Ici 3 : Set ℕ) = Set.univ := by
    ext n; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici,
      Set.mem_univ, iff_true]; omega
  exact Set.infinite_univ (huniv ▸ (by simp : ({0, 1, 2} : Set ℕ).Finite).union hfin)

private lemma coe_finset_sup_set {ι : Type*} (F : Finset ι) (f : ι → Set ℕ) :
    F.sup f = ⋃ x ∈ F, f x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    ext n; rw [Finset.sup_insert]
    change n ∈ f a ∪ s.sup f ↔ n ∈ ⋃ x ∈ insert a s, f x
    rw [Set.mem_union, ih]; simp_rw [Set.mem_iUnion₂]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_insert_self a s, ha⟩)
        fun ⟨x, hx, hnx⟩ ↦ ⟨x, Finset.mem_insert_of_mem hx, hnx⟩,
      by rintro ⟨x, hx, hnx⟩
         rcases Finset.mem_insert.mp hx with rfl | hxs
         exacts [Or.inl hnx, Or.inr ⟨x, hxs, hnx⟩]⟩

/-- A finite subset `F : Finset MeetSemilatticeA` admits `a : MeetSemilatticeA` as its least upper
bound in `MeetSemilatticeA` if and only if `(a : Set ℕ)` equals `⋃ x ∈ F, (x : Set ℕ)`. -/
theorem isLUB_finset_meetSemilatticeA_iff (F : Finset MeetSemilatticeA) (a : MeetSemilatticeA) :
    IsLUB (F : Set MeetSemilatticeA) a ↔ (a : Set ℕ) = ⋃ x ∈ F, (x : Set ℕ) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ⟨?_, fun b hb n hn ↦ ?_⟩⟩
  · let U : Set ℕ := ⋃ x ∈ F, (x : Set ℕ)
    have hUa : U ⊆ (a : Set ℕ) := Set.iUnion₂_subset fun x hx ↦ ha.1 (Finset.mem_coe.mpr hx)
    have hU_memB : U ∈ envelopeSublatticeB := by
      change ⋃ x ∈ F, (x : Set ℕ) ∈ envelopeSublatticeB
      rw [← coe_finset_sup_set F fun x : MeetSemilatticeA ↦ (x : Set ℕ)]
      exact envelopeSublatticeB.finset_sup_mem F (fun x ↦ (x : Set ℕ)) fun x _ ↦
        mem_envelopeSublatticeB_iff.mpr (Or.inl x.coe_mem_carrierA)
    rcases mem_envelopeSublatticeB_iff.mp hU_memB with hUA | ⟨G, ⟨hGfin, _⟩, hUG⟩
    · have hub : (⟨U, hUA⟩ : MeetSemilatticeA) ∈ upperBounds (F : Set MeetSemilatticeA) :=
        fun x hx ↦ Set.subset_biUnion_of_mem (Finset.mem_coe.mp hx)
      exact Set.Subset.antisymm (ha.2 hub) hUa
    · have h0a : 0 ∈ (a : Set ℕ) := hUa (hUG ▸ Set.mem_union_right G (by simp))
      have h2a : 2 ∈ (a : Set ℕ) := hUa (hUG ▸ Set.mem_union_right G (by simp))
      have hacofin : (a : Set ℕ) ∈ cofinZeroOneTwo :=
        (mem_carrierA_iff_rule.mp a.coe_mem_carrierA).resolve_left fun ⟨_, hr⟩ ↦ (hr h2a).2 h0a
      have hUfin : U.Finite := hUG ▸ hGfin.union (by simp)
      obtain ⟨m, hm3, hm_not⟩ := (infinite_Ici_three'.sdiff (hUfin.union hacofin.1)).nonempty
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hm_not
      have hm_ge : 3 ≤ m := hm3
      have ha'_mem : (a : Set ℕ) \ {m} ∈ carrierA := by
        refine mem_carrierA_iff_rule.mpr (Or.inr ⟨?_, fun k hk ↦ ⟨hacofin.2 hk, ?_⟩⟩)
        · have hcompl : ((a : Set ℕ) \ {m})ᶜ = (a : Set ℕ)ᶜ ∪ {m} := by
            ext k; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union,
              Set.mem_singleton_iff]; tauto
          exact hcompl ▸ hacofin.1.union (Set.finite_singleton m)
        · rcases hk with rfl | rfl | rfl <;> simp <;> omega
      let a' : MeetSemilatticeA := ⟨(a : Set ℕ) \ {m}, ha'_mem⟩
      have ha'_ub : a' ∈ upperBounds (F : Set MeetSemilatticeA) := fun x hx k hk ↦
        ⟨ha.1 hx hk, fun hkm ↦ hm_not.1
          (Set.mem_biUnion (Finset.mem_coe.mp hx) ((Set.mem_singleton_iff.mp hkm) ▸ hk))⟩
      exact False.elim ((ha.2 ha'_ub hm_not.2).2 rfl)
  · intro x hx; change (x : Set ℕ) ⊆ (a : Set ℕ)
    rw [ha]; exact Set.subset_biUnion_of_mem (Finset.mem_coe.mp hx)
  · rw [← SetLike.mem_coe, ha, Set.mem_iUnion₂] at hn
    obtain ⟨x, hxF, hnx⟩ := hn; exact hb (Finset.mem_coe.mpr hxF) hnx

/-- Every element of `↥envelopeSublatticeB` is the `Finset.sup` of `toEnvelopeSublatticeB` over a
finite subset (of cardinality at most `2`) of `MeetSemilatticeA`. -/
theorem exists_finset_sup_toEnvelopeSublatticeB_eq (b : ↥envelopeSublatticeB) :
    ∃ F : Finset MeetSemilatticeA, F.sup toEnvelopeSublatticeB = b := by
  classical
  rcases mem_envelopeSublatticeB_iff.mp b.2 with hbA | ⟨G, hG, hbG⟩
  · exact ⟨{⟨(b : Set ℕ), hbA⟩}, Subtype.ext (by simp)⟩
  · refine ⟨{⟨G ∪ {0}, mem_carrierA_iff.mpr (Or.inr (Or.inl ⟨G, hG, rfl⟩))⟩, elemC},
      Subtype.ext ?_⟩
    rw [Finset.sup_insert, Finset.sup_singleton]
    change (G ∪ {0}) ∪ {1, 2} = (b : Set ℕ)
    rw [hbG]; ext n; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- `toEnvelopeSublatticeB` preserves every finite admissible supremum of `MeetSemilatticeA`. -/
theorem isLUB_image_toEnvelopeSublatticeB_of_isAdmissibleSup
    (F : Finset MeetSemilatticeA) (a : MeetSemilatticeA)
    (ha : Order.IsAdmissibleSup (F : Set MeetSemilatticeA) a) :
    IsLUB (toEnvelopeSublatticeB '' (F : Set MeetSemilatticeA)) (toEnvelopeSublatticeB a) := by
  have hunion := (isLUB_finset_meetSemilatticeA_iff F a).mp ha.isLUB
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact toEnvelopeSublatticeB.monotone (ha.isLUB.1 hx),
    fun b hb n hn ↦ ?_⟩
  change n ∈ (a : Set ℕ) at hn; rw [hunion, Set.mem_iUnion₂] at hn
  obtain ⟨x, hxF, hnx⟩ := hn; exact hb ⟨x, Finset.mem_coe.mpr hxF, rfl⟩ hnx

/-- Direct verification via `BoundedSubsemilatticeInf.isMeetSubfit_iff_of_isWeaklyDistribInf` that
`subsemilatticeInfA` and `↥envelopeSublatticeB` have equivalent `Order.IsMeetSubfit` properties. -/
theorem isMeetSubfit_subsemilatticeInfA_iff :
    Order.IsMeetSubfit ↥subsemilatticeInfA ↔ Order.IsMeetSubfit ↥envelopeSublatticeB := by
  classical
  refine subsemilatticeInfA.isMeetSubfit_iff_of_isWeaklyDistribInf (fun b ↦ ?_) (fun F a ha ↦ ?_)
  · obtain ⟨G, rfl⟩ := exists_finset_sup_toEnvelopeSublatticeB_eq b
    refine ⟨G.image meetSemilatticeAOrderIsoSub, ?_⟩
    have himg : Subtype.val '' ((G.image meetSemilatticeAOrderIsoSub : Finset ↥subsemilatticeInfA) :
        Set ↥subsemilatticeInfA) = toEnvelopeSublatticeB '' (G : Set MeetSemilatticeA) := by
      rw [Finset.coe_image, Set.image_image]; rfl
    rw [himg]
    exact ⟨by rintro _ ⟨x, hx, rfl⟩; exact Finset.le_sup (f := toEnvelopeSublatticeB) hx,
      fun c hc ↦ Finset.sup_le fun x hx ↦ hc ⟨x, hx, rfl⟩⟩
  · let e := meetSemilatticeAOrderIsoSub
    let F₀ : Finset MeetSemilatticeA := F.image e.symm
    have hF : (F : Set ↥subsemilatticeInfA) = e '' (F₀ : Set MeetSemilatticeA) := by
      rw [Finset.coe_image, Set.image_image]
      simp_rw [e.apply_symm_apply, Set.image_id']
    have ha₀ : Order.IsAdmissibleSup (F₀ : Set MeetSemilatticeA) (e.symm a) := by
      have ha' := ha
      rw [hF, ← e.apply_symm_apply a] at ha'
      have himg : OrderDual.toDual '' (e '' (F₀ : Set MeetSemilatticeA)) =
          e.dual '' (OrderDual.toDual '' (F₀ : Set MeetSemilatticeA)) := by
        ext y; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
      exact Order.isAdmissibleInf_image_toDual_iff.mp
        (e.dual.isAdmissibleInf_iff.mp (himg ▸ Order.isAdmissibleInf_image_toDual_iff.mpr ha'))
    have hlub := isLUB_image_toEnvelopeSublatticeB_of_isAdmissibleSup F₀ _ ha₀
    have himg : Subtype.val '' (F : Set ↥subsemilatticeInfA) =
        toEnvelopeSublatticeB '' (F₀ : Set MeetSemilatticeA) := by
      rw [hF, Set.image_image]; rfl
    have ha_eq : toEnvelopeSublatticeB (e.symm a) = (a : ↥envelopeSublatticeB) := by
      rw [← coe_meetSemilatticeAOrderIsoSub, e.apply_symm_apply]
    rwa [himg, ← ha_eq]

/-- Explicit order isomorphism `Order.MeetDistribEnvelope MeetSemilatticeA ≃o ↥envelopeSublatticeB`
confirming that the bounded sublattice `B = A ∪ ℱ₀₁₂` of `Set ℕ` generated by `A` is the
distributive lattice envelope of `MeetSemilatticeA`. -/
noncomputable def meetDistribEnvelopeOrderIso :
    Order.MeetDistribEnvelope MeetSemilatticeA ≃o ↥envelopeSublatticeB :=
  Order.MeetDistribEnvelope.orderIsoOfFinsetSup toEnvelopeSublatticeB
    toEnvelopeSublatticeB_inf exists_finset_sup_toEnvelopeSublatticeB_eq
    isLUB_image_toEnvelopeSublatticeB_of_isAdmissibleSup

@[simp, grind =] theorem meetDistribEnvelopeOrderIso_eta (x : MeetSemilatticeA) :
    meetDistribEnvelopeOrderIso (Order.MeetDistribEnvelope.eta MeetSemilatticeA x) =
      toEnvelopeSublatticeB x :=
  Order.MeetDistribEnvelope.orderIsoOfFinsetSup_eta toEnvelopeSublatticeB
    toEnvelopeSublatticeB_inf exists_finset_sup_toEnvelopeSublatticeB_eq
    isLUB_image_toEnvelopeSublatticeB_of_isAdmissibleSup x

/-- Order-dual identification of `Order.DistribEnvelope JoinSemilatticeDual` with
`(↥envelopeSublatticeB)ᵒᵈ` for `JoinSemilatticeDual = MeetSemilatticeAᵒᵈ`. -/
noncomputable def distribEnvelopeJoinSemilatticeDualOrderIso :
    Order.DistribEnvelope JoinSemilatticeDual ≃o (↥envelopeSublatticeB)ᵒᵈ :=
  meetDistribEnvelopeOrderIso.dual

/-! #### Non-commutation of distributive envelopes with principal cones -/

/-- The distributive lattice envelope `Order.MeetDistribEnvelope (Set.Ici elemA)` of the principal
upset `Set.Ici elemA` in `MeetSemilatticeA` is meet-subfit. -/
theorem isMeetSubfit_meetDistribEnvelope_Ici_elemA :
    Order.IsMeetSubfit (Order.MeetDistribEnvelope (Set.Ici elemA)) :=
  Order.isMeetSubfit_iff_meetDistribEnvelope.mp
    (Order.isMeetSubfit_Ici_iff.mpr isMeetSubfitElem_elemA)

/-- Although `elemA = {0}` is a meet-subfit element of `MeetSemilatticeA`, its image
`toEnvelopeSublatticeB elemA` is *not* a meet-subfit element of `↥envelopeSublatticeB`: inside
`Set.Ici (toEnvelopeSublatticeB elemA)`, no element separates `{0, 1}` from `{0, 1, 2} ∈ ℱ₀₁₂`. -/
theorem not_isMeetSubfitElem_toEnvelopeSublatticeB_elemA :
    ¬ Order.IsMeetSubfitElem (toEnvelopeSublatticeB elemA) := by
  rw [Order.isMeetSubfitElem_iff_forall_le]
  intro hsub
  let u : ↥envelopeSublatticeB := toEnvelopeSublatticeB elemZeroOne
  let v : ↥envelopeSublatticeB :=
    ⟨{0, 1, 2}, mem_envelopeSublatticeB_iff.mpr (Or.inr ⟨∅, ⟨Set.finite_empty, by simp⟩, by simp⟩)⟩
  have hu : toEnvelopeSublatticeB elemA ≤ u := toEnvelopeSublatticeB.monotone elemA_le_elemZeroOne
  have hv : toEnvelopeSublatticeB elemA ≤ v := fun n hn ↦ by
    rcases Set.mem_singleton_iff.mp hn with rfl; exact Set.mem_insert 0 {1, 2}
  have hvu : v ≤ u := hsub hv hu fun z hz huz ↦ by
    have huz' : ({0, 1} : Set ℕ) ∩ (z : Set ℕ) = {0} := congr_arg Subtype.val huz
    have h0z : 0 ∈ (z : Set ℕ) := hz (Set.mem_singleton 0)
    have h1notz : 1 ∉ (z : Set ℕ) := fun h1z ↦ by
      have h10 : 1 ∈ ({0, 1} : Set ℕ) ∩ (z : Set ℕ) := ⟨by simp, h1z⟩
      rw [huz', Set.mem_singleton_iff] at h10; exact absurd h10 (by decide)
    have h2notz : 2 ∉ (z : Set ℕ) := fun h2z ↦ by
      rcases mem_envelopeSublatticeB_iff.mp z.2 with hzA | ⟨G, _, hzG⟩
      · rcases mem_carrierA_iff_rule.mp hzA with ⟨_, hrule⟩ | hcofin
        exacts [h1notz (hrule h2z).1, h1notz (hcofin.2 (by simp))]
      · exact h1notz (hzG ▸ Set.mem_union_right G (by simp))
    refine Subtype.ext (Set.ext fun n ↦ ?_)
    change n ∈ ({0, 1, 2} : Set ℕ) ∩ (z : Set ℕ) ↔ n ∈ ({0} : Set ℕ)
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hnz⟩
              exacts [rfl, False.elim (h1notz hnz), False.elim (h2notz hnz)],
      by rintro rfl; exact ⟨Or.inl rfl, h0z⟩⟩
  have h2u : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := hvu (by simp : (2 : ℕ) ∈ ({0, 1, 2} : Set ℕ))
  simp at h2u

/-- By contrast, `toEnvelopeSublatticeB elemB` (`{1}`) *remains* a meet-subfit element inside the
distributive lattice envelope `↥envelopeSublatticeB`. -/
theorem isMeetSubfitElem_toEnvelopeSublatticeB_elemB :
    Order.IsMeetSubfitElem (toEnvelopeSublatticeB elemB) := by
  rw [Order.isMeetSubfitElem_iff]
  intro u v hu hv hvu
  obtain ⟨n, hnv, hnu⟩ := Set.not_subset.mp (show ¬ (v : Set ℕ) ⊆ (u : Set ℕ) from hvu)
  have h1u : 1 ∈ (u : Set ℕ) := hu (Set.mem_singleton 1)
  have hn1 : n ≠ 1 := fun h ↦ hnu (h ▸ h1u)
  have h1n_mem : ({1, n} : Set ℕ) ∈ carrierA := by
    refine mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, fun h2 ↦ ⟨Set.mem_insert 1 {n}, ?_⟩⟩)
    rcases Set.mem_insert_iff.mp h2 with h21 | h2n
    · omega
    · have h2eq : 2 = n := Set.mem_singleton_iff.mp h2n; subst h2eq; simp
  let z : ↥envelopeSublatticeB := ⟨{1, n}, mem_envelopeSublatticeB_iff.mpr (Or.inl h1n_mem)⟩
  have hbz : toEnvelopeSublatticeB elemB ≤ z := fun k hk ↦
    Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hk))
  refine ⟨z, hbz, Subtype.ext (Set.ext fun k ↦ ?_),
    lt_of_le_of_ne (le_inf hv hbz) fun heq ↦ ?_⟩
  · change k ∈ (u : Set ℕ) ∩ {1, n} ↔ k ∈ ({1} : Set ℕ)
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hku, hkn⟩ ↦ hkn.resolve_right fun h ↦ hnu (h ▸ hku),
      by rintro rfl; exact ⟨h1u, Or.inl rfl⟩⟩
  · have hnvz : n ∈ ((v ⊓ z : ↥envelopeSublatticeB) : Set ℕ) := ⟨hnv, Set.mem_insert_of_mem 1 rfl⟩
    rw [← heq] at hnvz; exact hn1 (Set.mem_singleton_iff.mp hnvz)

/-- The image `Order.MeetDistribEnvelope.eta MeetSemilatticeA elemA` is not a meet-subfit element of
`Order.MeetDistribEnvelope MeetSemilatticeA`. -/
theorem not_isMeetSubfitElem_eta_elemA :
    ¬ Order.IsMeetSubfitElem (Order.MeetDistribEnvelope.eta MeetSemilatticeA elemA) := by
  rw [← PaperLib.OrderIso.isMeetSubfitElem_iff meetDistribEnvelopeOrderIso,
    meetDistribEnvelopeOrderIso_eta]
  exact not_isMeetSubfitElem_toEnvelopeSublatticeB_elemA

/-- The principal upset `Set.Ici (Order.MeetDistribEnvelope.eta MeetSemilatticeA elemA)` inside
`Order.MeetDistribEnvelope MeetSemilatticeA` is not meet-subfit. -/
theorem not_isMeetSubfit_Ici_eta_elemA :
    ¬ Order.IsMeetSubfit (Set.Ici (Order.MeetDistribEnvelope.eta MeetSemilatticeA elemA)) := by
  rw [Order.isMeetSubfit_Ici_iff]; exact not_isMeetSubfitElem_eta_elemA

/-- Taking the meet-distributive envelope does *not* commute with taking principal upsets: there is
no order isomorphism between `Order.MeetDistribEnvelope (Set.Ici elemA)` and
`Set.Ici (Order.MeetDistribEnvelope.eta MeetSemilatticeA elemA)`. -/
theorem isEmpty_meetDistribEnvelope_Ici_elemA_orderIso :
    IsEmpty
      (Order.MeetDistribEnvelope (Set.Ici elemA) ≃o
        Set.Ici (Order.MeetDistribEnvelope.eta MeetSemilatticeA elemA)) :=
  ⟨fun e ↦ not_isMeetSubfit_Ici_eta_elemA
    ((PaperLib.OrderIso.isMeetSubfit_iff e).mp isMeetSubfit_meetDistribEnvelope_Ici_elemA)⟩

/-- The distributive lattice envelope `Order.DistribEnvelope (Set.Iic dualElemA)` of the principal
downset `Set.Iic dualElemA` in `JoinSemilatticeDual` is join-subfit. -/
theorem isJoinSubfit_distribEnvelope_Iic_dualElemA :
    Order.IsJoinSubfit (Order.DistribEnvelope (Set.Iic dualElemA)) :=
  Order.isJoinSubfit_distribEnvelope_iff.mpr
    (Order.isJoinSubfit_Iic_iff.mpr isJoinSubfitElem_dualElemA)

/-- The image `Order.DistribEnvelope.eta JoinSemilatticeDual dualElemA` is not a join-subfit element
of `Order.DistribEnvelope JoinSemilatticeDual`. -/
theorem not_isJoinSubfitElem_eta_dualElemA :
    ¬ Order.IsJoinSubfitElem (Order.DistribEnvelope.eta JoinSemilatticeDual dualElemA) := by
  rw [← Order.isMeetSubfitElem_toDual_iff]; exact not_isMeetSubfitElem_eta_elemA

/-- The principal downset `Set.Iic (Order.DistribEnvelope.eta JoinSemilatticeDual dualElemA)` inside
`Order.DistribEnvelope JoinSemilatticeDual` is not join-subfit. -/
theorem not_isJoinSubfit_Iic_eta_dualElemA :
    ¬ Order.IsJoinSubfit
        (Set.Iic (Order.DistribEnvelope.eta JoinSemilatticeDual dualElemA)) := by
  rw [Order.isJoinSubfit_Iic_iff]; exact not_isJoinSubfitElem_eta_dualElemA

/-- Taking the distributive lattice envelope of a bounded distributive join-semilattice does *not*
commute with taking principal downsets (`Set.Iic`), as `Order.DistribEnvelope (Set.Iic dualElemA)`
is join-subfit while `Set.Iic (Order.DistribEnvelope.eta JoinSemilatticeDual dualElemA)` is not. -/
theorem isEmpty_distribEnvelope_Iic_dualElemA_orderIso :
    IsEmpty
      (Order.DistribEnvelope (Set.Iic dualElemA) ≃o
        Set.Iic (Order.DistribEnvelope.eta JoinSemilatticeDual dualElemA)) :=
  ⟨fun e ↦ not_isJoinSubfit_Iic_eta_dualElemA
    ((PaperLib.OrderIso.isJoinSubfit_iff e).mp isJoinSubfit_distribEnvelope_Iic_dualElemA)⟩

end Order.SubfitCounterexample

end Papers.arxiv_2404_06071
