module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Rajan, S. Sheena, C. S. Preenu,
   "Semiring arising as Lattice of Groupsemirings", arXiv:2402.10103,
   https://arxiv.org/abs/2402.10103. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.NormalBand
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Order.Lattice

/-!
# Group Semirings, Distributive Lattices of Group Semirings, and Strong Decompositions

Foundational theory of semilattice unions of groups, constant-free semirings, group semirings,
distributive lattices of semirings, and strong distributive lattices of group semirings under
standard Lean axioms.

## Main declarations

- `IsGroupSubsemigroup`, `IsSemilatticeOfGroups`, `IsStrongSemilatticeOfGroups`, and bridges to
  `Semigroup.StrongSemilatticeBundle` and `Semigroup.StrongSemilattice`.
- `SemigroupSemiring`, `SemiringHom`, `SubsemiringSet`, and `RingEquiv` (`≃+*`) bridges.
- `IsGroupSemiring`, `GroupSemiring`, `RightGroupSemiring`, and hom/equiv bijections.
- `IsDistributiveLatticePartition`, `StrongDistributiveLatticeStructure`,
  `IsStrongDistributiveLatticeOfSemirings`.
- `IsDistributiveLatticeOfGroupSemirings`, `StrongDistributiveLatticeOfGroupSemirings`,
  `IsStrongDistributiveLatticeOfGroupSemirings`, parts (i)–(vi) of the strong distributive lattice
  of group semirings theorem, and `isStrongDistributiveLatticeOfGroupSemirings_tfae`.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\subsection{Union of Groups}`, lines 90–130, `\label{strongsldefn}`):
    `IsGroupSubsemigroup`, `IsSemilatticeOfGroups`, `IsStrongSemilatticeOfGroups`,
    `isStrongSemilatticeOfGroups_strongSemilattice`,
    `IsSemilatticeOfGroups.mulEquivStrongSemilattice`,
    `isStrongSemilatticeOfGroups_iff_id_mul_id`.
  - Section 3 (`\section{Distributive Lattice of Semirings}`, lines 135–192,
    `\label{strongslgdefn}`):
    `SemigroupSemiring`, `SemiringHom`, `SubsemiringSet`, `IsDistributiveLatticePartition`,
    `StrongDistributiveLatticeStructure`, `IsStrongDistributiveLatticeOfSemirings`,
    `IsGroupSemiring`, `GroupSemiring`, `instSemigroupSemiringGroupSemiring`, `RightGroupSemiring`,
    `instSemigroupSemiringRightGroupSemiring`.
  - Section 3.1 (`\subsection{Distributive Lattice of Group Semirings}`, lines 193–314,
    `\label{stronglatticethm}`, `\label{stl1}`–`\label{stl6}`):
    `IsDistributiveLatticeOfGroupSemirings`, `StrongDistributiveLatticeOfGroupSemirings`,
    `IsStrongDistributiveLatticeOfGroupSemirings`,
    `StrongDistributiveLatticeOfGroupSemirings.add_eq_psi_left`, `fiberId_mul_of_le` /
    `fiberId_add_of_le` (`\label{stl1}`), `add_eq_of_mem` (`\label{stl2}`), `phi_apply_coe` /
    `psi_apply_coe` (`\label{stl3}`), `phi_comp_apply` (`\label{stl4}`), `phiRingEquiv` /
    `fiberRingEquiv` (`\label{stl5}`), `comm_of_le` (`\label{stl6}`), and
    `isStrongDistributiveLatticeOfGroupSemirings_tfae`.
-/

@[expose] public section

namespace Papers.arxiv_2402_10103

/-! ### 1. Semilattice Unions of Groups and Strong Semilattices of Groups -/

section SemilatticeOfGroups

/-- A subsemigroup `G` of a semigroup `S` is a *group subsemigroup* if it forms a group under the
restricted multiplication of `S`. -/
def IsGroupSubsemigroup {S : Type*} [Semigroup S] (G : Subsemigroup S) : Prop :=
  ∃ e ∈ G, (∀ x ∈ G, e * x = x ∧ x * e = x) ∧ ∀ x ∈ G, ∃ y ∈ G, x * y = e ∧ y * x = e

lemma isGroupSubsemigroup_def {S : Type*} [Semigroup S] (G : Subsemigroup S) :
    IsGroupSubsemigroup G =
      (∃ e ∈ G, (∀ x ∈ G, e * x = x ∧ x * e = x) ∧
        ∀ x ∈ G, ∃ y ∈ G, x * y = e ∧ y * x = e) := rfl

@[simp, grind =]
theorem isGroupSubsemigroup_iff {S : Type*} [Semigroup S] {G : Subsemigroup S} :
    IsGroupSubsemigroup G ↔
      ∃ e ∈ G, (∀ x ∈ G, e * x = x ∧ x * e = x) ∧
        ∀ x ∈ G, ∃ y ∈ G, x * y = e ∧ y * x = e := Iff.rfl

theorem isGroupSubsemigroup_iff_isSubgroupSet {S : Type*} [Semigroup S] {G : Subsemigroup S} :
    IsGroupSubsemigroup G ↔ Semigroup.IsSubgroupSet (G : Set S) :=
  ⟨fun ⟨e, he, hid, hinv⟩ ↦ ⟨e, he, (hid e he).1, hid, fun _ ha _ hb ↦ G.mul_mem ha hb, hinv⟩,
   fun ⟨e, he, _, hid, _, hinv⟩ ↦ ⟨e, he, hid, hinv⟩⟩

namespace IsGroupSubsemigroup
variable {S : Type*} [Semigroup S] {G : Subsemigroup S}

/-- The unique identity element of a group subsemigroup `G`. -/
noncomputable def id (hG : IsGroupSubsemigroup G) : S := Classical.choose hG
lemma id_mem (hG : IsGroupSubsemigroup G) : hG.id ∈ G := (Classical.choose_spec hG).1
lemma id_mul (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : hG.id * x = x :=
  ((Classical.choose_spec hG).2.1 x hx).1
lemma mul_id (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : x * hG.id = x :=
  ((Classical.choose_spec hG).2.1 x hx).2
theorem id_unique (hG : IsGroupSubsemigroup G) {e : S} (he : e ∈ G)
    (hid : ∀ x ∈ G, e * x = x ∧ x * e = x) : e = hG.id :=
  (hG.mul_id he).symm.trans (hid hG.id hG.id_mem).1
theorem id_isIdempotentElem (hG : IsGroupSubsemigroup G) : IsIdempotentElem hG.id :=
  hG.id_mul hG.id_mem

theorem eq_id_of_isIdempotentElem (hG : IsGroupSubsemigroup G) {e : S} (he : e ∈ G)
    (heid : IsIdempotentElem e) : e = hG.id := by
  obtain ⟨y, _, hxy, _⟩ := (Classical.choose_spec hG).2.2 e he
  change e * y = hG.id at hxy
  calc e = e * hG.id := (hG.mul_id he).symm
    _ = (e * e) * y := by rw [← hxy, mul_assoc]
    _ = hG.id := by rw [heid.eq, hxy]

/-- The unique inverse in `G` of an element `x ∈ G`. -/
noncomputable def inv (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : S :=
  Classical.choose ((Classical.choose_spec hG).2.2 x hx)
lemma inv_mem (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : hG.inv hx ∈ G :=
  (Classical.choose_spec ((Classical.choose_spec hG).2.2 x hx)).1
lemma mul_inv (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : x * hG.inv hx = hG.id :=
  (Classical.choose_spec ((Classical.choose_spec hG).2.2 x hx)).2.1
lemma inv_mul (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : hG.inv hx * x = hG.id :=
  (Classical.choose_spec ((Classical.choose_spec hG).2.2 x hx)).2.2
theorem inv_unique (hG : IsGroupSubsemigroup G) {x y : S} (hx : x ∈ G) (hy : y ∈ G)
    (hxy : x * y = hG.id) : y = hG.inv hx :=
  calc y = (hG.inv hx * x) * y := by rw [hG.inv_mul hx, hG.id_mul hy]
    _ = hG.inv hx := by rw [mul_assoc, hxy, hG.mul_id (hG.inv_mem hx)]

/-- Canonical `Group` structure on a group subsemigroup `G`. -/
@[instance_reducible]
noncomputable def toGroup (hG : IsGroupSubsemigroup G) : Group G where
  mul := (· * ·); mul_assoc := mul_assoc; one := ⟨hG.id, hG.id_mem⟩
  one_mul x := Subtype.ext (hG.id_mul x.2); mul_one x := Subtype.ext (hG.mul_id x.2)
  inv x := ⟨hG.inv x.2, hG.inv_mem x.2⟩; inv_mul_cancel x := Subtype.ext (hG.inv_mul x.2)

lemma toGroup_one_coe (hG : IsGroupSubsemigroup G) :
    ((@One.one G hG.toGroup.toOne : G) : S) = hG.id := rfl
lemma toGroup_inv_coe (hG : IsGroupSubsemigroup G) (x : G) :
    ((@Inv.inv G hG.toGroup.toInv x : G) : S) = hG.inv x.2 := rfl
theorem memSubgroup (hG : IsGroupSubsemigroup G) {x : S} (hx : x ∈ G) : Semigroup.MemSubgroup x :=
  ⟨G, isGroupSubsemigroup_iff_isSubgroupSet.mp hG, hx⟩
end IsGroupSubsemigroup

/-- A semigroup `S` is a *semilattice of groups* over `Λ` via `G` if `G` is a semilattice
partition of `S` whose fibers are group subsemigroups. -/
def IsSemilatticeOfGroups {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    (G : Λ → Subsemigroup S) : Prop :=
  Semigroup.IsSemilatticePartition G ∧ ∀ α : Λ, IsGroupSubsemigroup (G α)

lemma isSemilatticeOfGroups_def {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    (G : Λ → Subsemigroup S) :
    IsSemilatticeOfGroups G =
      (Semigroup.IsSemilatticePartition G ∧ ∀ α : Λ, IsGroupSubsemigroup (G α)) := rfl

@[simp, grind =]
theorem isSemilatticeOfGroups_iff {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} :
    IsSemilatticeOfGroups G ↔
      Semigroup.IsSemilatticePartition G ∧ ∀ α : Λ, IsGroupSubsemigroup (G α) := Iff.rfl

theorem IsSemilatticeOfGroups.isUnionOfGroups {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) : Semigroup.IsUnionOfGroups S :=
  fun x ↦ let ⟨α, hx⟩ := hS.1.exists_mem x; (hS.2 α).memSubgroup hx

/-- A semilattice of groups `S = ⋃_{α ∈ Λ} G_α` is a *strong semilattice of groups* if there is a
functorial family `φ_{α,β} : G_α → G_β` (`β ≤ α`) computing products via meets. -/
def IsStrongSemilatticeOfGroups {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    (G : Λ → Subsemigroup S) : Prop :=
  IsSemilatticeOfGroups G ∧
    ∃ φ : ∀ ⦃α β : Λ⦄, β ≤ α → G α →ₙ* G β,
      (∀ α : Λ, φ le_rfl = MulHom.id (G α)) ∧
      (∀ ⦃α β γ : Λ⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : G α),
        φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x) ∧
      (∀ ⦃α β : Λ⦄ ⦃x y : S⦄ (hx : x ∈ G α) (hy : y ∈ G β),
        x * y = (φ (inf_le_left : α ⊓ β ≤ α) ⟨x, hx⟩ : S) *
          (φ (inf_le_right : α ⊓ β ≤ β) ⟨y, hy⟩ : S))

lemma isStrongSemilatticeOfGroups_def {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    (G : Λ → Subsemigroup S) :
    IsStrongSemilatticeOfGroups G =
      (IsSemilatticeOfGroups G ∧
        ∃ φ : ∀ ⦃α β : Λ⦄, β ≤ α → G α →ₙ* G β,
          (∀ α : Λ, φ le_rfl = MulHom.id (G α)) ∧
          (∀ ⦃α β γ : Λ⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : G α),
            φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x) ∧
          (∀ ⦃α β : Λ⦄ ⦃x y : S⦄ (hx : x ∈ G α) (hy : y ∈ G β),
            x * y = (φ (inf_le_left : α ⊓ β ≤ α) ⟨x, hx⟩ : S) *
              (φ (inf_le_right : α ⊓ β ≤ β) ⟨y, hy⟩ : S))) := rfl

@[simp, grind =]
theorem isStrongSemilatticeOfGroups_iff {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} :
    IsStrongSemilatticeOfGroups G ↔
      IsSemilatticeOfGroups G ∧
        ∃ φ : ∀ ⦃α β : Λ⦄, β ≤ α → G α →ₙ* G β,
          (∀ α : Λ, φ le_rfl = MulHom.id (G α)) ∧
          (∀ ⦃α β γ : Λ⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : G α),
            φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x) ∧
          (∀ ⦃α β : Λ⦄ ⦃x y : S⦄ (hx : x ∈ G α) (hy : y ∈ G β),
            x * y = (φ (inf_le_left : α ⊓ β ≤ α) ⟨x, hx⟩ : S) *
              (φ (inf_le_right : α ⊓ β ≤ β) ⟨y, hy⟩ : S)) := Iff.rfl

private lemma mul_id_of_le {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) {α γ : Λ} (h : γ ≤ α) :
    (hS.2 α).id * (hS.2 γ).id = (hS.2 γ).id ∧ (hS.2 γ).id * (hS.2 α).id = (hS.2 γ).id := by
  have hα := hS.2 α; have hγ := hS.2 γ
  have hm₁ : hα.id * hγ.id ∈ G γ := by
    simpa only [inf_eq_right.mpr h] using hS.1.mul_mem hα.id_mem hγ.id_mem
  have hm₂ : hγ.id * hα.id ∈ G γ := by
    simpa only [inf_eq_left.mpr h] using hS.1.mul_mem hγ.id_mem hα.id_mem
  have hr : hα.id * hγ.id = hγ.id := by
    have hy := hγ.mul_inv hm₁
    calc hα.id * hγ.id = hα.id * ((hα.id * hγ.id) * hγ.inv hm₁) := congrArg (hα.id * ·) hy.symm
      _ = ((hα.id * hα.id) * hγ.id) * hγ.inv hm₁ := by simp only [mul_assoc]
      _ = hγ.id := by rw [hα.id_isIdempotentElem.eq, hy]
  have hl : hγ.id * hα.id = hγ.id := by
    have hv := hγ.inv_mul hm₂
    calc hγ.id * hα.id = (hγ.inv hm₂ * (hγ.id * hα.id)) * hα.id := congrArg (· * hα.id) hv.symm
      _ = hγ.inv hm₂ * (hγ.id * (hα.id * hα.id)) := by simp only [mul_assoc]
      _ = hγ.id := by rw [hα.id_isIdempotentElem.eq, hv]
  exact ⟨hr, hl⟩

/-- In every semilattice of groups, fiber identities multiply by meets:
`e_α * e_β = e_{α ⊓ β}`. -/
theorem IsSemilatticeOfGroups.fiberId_mul_fiberId {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) (α β : Λ) :
    (hS.2 α).id * (hS.2 β).id = (hS.2 (α ⊓ β)).id := by
  have hm := hS.1.mul_mem (hS.2 α).id_mem (hS.2 β).id_mem
  have h1 : (hS.2 (α ⊓ β)).id * (hS.2 α).id = (hS.2 (α ⊓ β)).id :=
    (mul_id_of_le hS inf_le_left).2
  have h2 : (hS.2 (α ⊓ β)).id * (hS.2 β).id = (hS.2 (α ⊓ β)).id :=
    (mul_id_of_le hS inf_le_right).2
  calc (hS.2 α).id * (hS.2 β).id
      = (hS.2 (α ⊓ β)).id * ((hS.2 α).id * (hS.2 β).id) := ((hS.2 (α ⊓ β)).id_mul hm).symm
    _ = ((hS.2 (α ⊓ β)).id * (hS.2 α).id) * (hS.2 β).id := (mul_assoc _ _ _).symm
    _ = (hS.2 (α ⊓ β)).id * (hS.2 β).id := by rw [h1]
    _ = (hS.2 (α ⊓ β)).id := h2

/-- Every semilattice of groups induces a `Semigroup.SemilatticeDecomp.IsMonoidDecomp`. -/
theorem IsSemilatticeOfGroups.isMonoidDecomp {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) :
    (Semigroup.SemilatticeDecomp.ofPartition hS.1).IsMonoidDecomp := by
  refine Semigroup.IsSemilatticePartition.isMonoidDecomp_ofPartition hS.1
    (fun α ↦ ⟨(hS.2 α).id, (hS.2 α).id_mem, fun _ ha ↦ ⟨(hS.2 α).id_mul ha, (hS.2 α).mul_id ha⟩⟩)
    ?_
  rintro e₁ e₂ ⟨α, he₁, h₁⟩ ⟨β, he₂, h₂⟩
  rw [(hS.2 α).id_unique he₁ h₁, (hS.2 β).id_unique he₂ h₂, hS.fiberId_mul_fiberId α β]
  exact ⟨α ⊓ β, (hS.2 (α ⊓ β)).id_mem,
    fun _ ha ↦ ⟨(hS.2 (α ⊓ β)).id_mul ha, (hS.2 (α ⊓ β)).mul_id ha⟩⟩

/-- Every `Semigroup.StrongSemilatticeBundle` of groups yields a strong semilattice of groups on
its canonical fiber subsemigroups. -/
theorem isStrongSemilatticeOfGroups_strongSemilattice {Λ : Type*} [SemilatticeInf Λ]
    {G : Λ → Type*} [∀ α, Group (G α)] (B : Semigroup.StrongSemilatticeBundle Λ G) :
    IsStrongSemilatticeOfGroups
      (fun α ↦ (Semigroup.StrongSemilattice.semilatticeDecomp B).fiber α) := by
  let D := Semigroup.StrongSemilattice.semilatticeDecomp B
  have hgrp : ∀ α : Λ, IsGroupSubsemigroup (D.fiber α) := fun α ↦ by
    refine ⟨⟨α, 1⟩, rfl, fun ⟨β, b⟩ hx ↦ ?_, fun ⟨β, b⟩ hx ↦ ?_⟩
    · cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp hx
      simp only [Semigroup.StrongSemilattice.mk_mul_mk, one_mul, mul_one, and_self]
    · cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp hx
      exact ⟨⟨β, b⁻¹⟩, rfl, by simp only [Semigroup.StrongSemilattice.mk_mul_mk,
        mul_inv_cancel, inv_mul_cancel, and_self]⟩
  let castVal : ∀ ⦃α β : Λ⦄, β ≤ α → D.fiber α → G β := fun α β h x ↦
    B.map (h.trans (D.mem_fiber_iff.mp x.2).ge) x.1.val
  have hcastEq : ∀ ⦃α β : Λ⦄ (h : β ≤ α) {x y : D.fiber α},
      x = y → castVal h x = castVal h y := fun _ _ _ _ _ hxy ↦ congrArg _ hxy
  let φ : ∀ ⦃α β : Λ⦄, β ≤ α → D.fiber α →ₙ* D.fiber β := fun α β h ↦
    { toFun := fun x ↦ ⟨⟨β, castVal h x⟩, rfl⟩
      map_mul' := fun ⟨⟨α₁, a⟩, ha⟩ ⟨⟨α₂, b⟩, hb⟩ ↦ by
        cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp ha
        cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp hb
        have hxy : (⟨⟨α₁, a⟩, ha⟩ : D.fiber α₁) * ⟨⟨α₁, b⟩, hb⟩ =
            ⟨⟨α₁, a * b⟩, rfl⟩ := Subtype.ext (Semigroup.StrongSemilattice.mk_mul_mk a b)
        apply Subtype.ext
        change (⟨β, castVal h (⟨⟨α₁, a⟩, ha⟩ * ⟨⟨α₁, b⟩, hb⟩)⟩ :
          Semigroup.StrongSemilattice B) = ⟨β, B.map h a⟩ * ⟨β, B.map h b⟩
        rw [Semigroup.StrongSemilattice.mk_mul_mk, hcastEq h hxy]
        exact Semigroup.StrongSemilattice.ext rfl (heq_of_eq (map_mul (B.map h) a b)) }
  refine ⟨⟨D.isSemilatticePartition_fiber, hgrp⟩, φ, fun α ↦ ?_, fun α β γ h₁ h₂ x ↦ ?_, ?_⟩
  · refine MulHom.ext fun ⟨⟨α', a⟩, ha⟩ ↦ ?_
    cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp ha
    exact Subtype.ext (Semigroup.StrongSemilattice.ext rfl (heq_of_eq (B.map_refl α' a)))
  · rcases x with ⟨⟨α', a⟩, ha⟩
    cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp ha
    exact Subtype.ext (Semigroup.StrongSemilattice.ext rfl (heq_of_eq (B.map_comp h₁ h₂ a)))
  · intro α β ⟨α', a⟩ ⟨β', b⟩ hx hy
    cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp hx
    cases (Semigroup.StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp hy
    change (⟨α', a⟩ : Semigroup.StrongSemilattice B) * ⟨β', b⟩ =
      (⟨α' ⊓ β', B.map inf_le_left a⟩ : Semigroup.StrongSemilattice B) *
        ⟨α' ⊓ β', B.map inf_le_right b⟩
    rw [Semigroup.StrongSemilattice.mk_mul_mk]
    rfl

private lemma isMonoidDecomp_id_eq {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) (γ : Λ) :
    hS.isMonoidDecomp.id γ = (hS.2 γ).id :=
  (hS.2 γ).id_unique (e := hS.isMonoidDecomp.id γ)
    ((Semigroup.SemilatticeDecomp.fiber_ofPartition hS.1 γ) ▸ hS.isMonoidDecomp.id_mem_fiber γ)
    fun _ ha ↦
      ⟨hS.isMonoidDecomp.id_mul_of_mem_fiber
          ((Semigroup.SemilatticeDecomp.fiber_ofPartition hS.1 γ).symm ▸ ha),
        hS.isMonoidDecomp.mul_id_of_mem_fiber
          ((Semigroup.SemilatticeDecomp.fiber_ofPartition hS.1 γ).symm ▸ ha)⟩

/-- The `Semigroup.StrongSemilatticeBundle` extracted from a semilattice of groups `G` via
`x ↦ x * e_β`. -/
noncomputable def IsSemilatticeOfGroups.strongBundle {S Λ : Type*} [Semigroup S]
    [SemilatticeInf Λ] {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) :
    Semigroup.StrongSemilatticeBundle Λ (fun α ↦ G α) where
  map α β h :=
    { toFun := fun x ↦ ⟨x.1 * (hS.2 β).id, by
        simpa only [inf_eq_right.mpr h] using hS.1.mul_mem x.2 (hS.2 β).id_mem⟩
      map_mul' := fun x y ↦ Subtype.ext <| by
        calc (x.1 * y.1) * (hS.2 β).id
            = (x.1 * y.1) * ((hS.2 β).id * (hS.2 β).id) := by
              rw [(hS.2 β).id_isIdempotentElem.eq]
          _ = x.1 * (y.1 * (hS.2 β).id) * (hS.2 β).id := by simp only [mul_assoc]
          _ = x.1 * ((hS.2 β).id * y.1) * (hS.2 β).id := by
              rw [← isMonoidDecomp_id_eq hS β, hS.isMonoidDecomp.mul_id_comm y.1 β]
          _ = (x.1 * (hS.2 β).id) * (y.1 * (hS.2 β).id) := by simp only [mul_assoc] }
  map_refl α x := Subtype.ext ((hS.2 α).mul_id x.2)
  map_comp α β γ _ h₂ x := Subtype.ext <| by
    change (x.1 * (hS.2 β).id) * (hS.2 γ).id = x.1 * (hS.2 γ).id
    rw [mul_assoc, hS.fiberId_mul_fiberId β γ, inf_eq_right.mpr h₂]

@[simp, grind =]
lemma IsSemilatticeOfGroups.strongBundle_map_apply {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) {α β : Λ} (h : β ≤ α) (x : G α) :
    (hS.strongBundle.map h x : S) = (x : S) * (hS.2 β).id := rfl

/-- Any semilattice of groups `S = ⋃_{α ∈ Λ} G_α` is multiplicatively isomorphic (`≃*`) to
`Semigroup.StrongSemilattice hS.strongBundle` over its fiber groups. -/
noncomputable def IsSemilatticeOfGroups.mulEquivStrongSemilattice {S Λ : Type*} [Semigroup S]
    [SemilatticeInf Λ] {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) :
    S ≃* Semigroup.StrongSemilattice hS.strongBundle where
  toFun s := ⟨Classical.choose (hS.1.exists_mem s), ⟨s, Classical.choose_spec (hS.1.exists_mem s)⟩⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv := fun ⟨α, ⟨s, hs⟩⟩ ↦ by
    have hidx := hS.1.eq_of_mem (Classical.choose_spec (hS.1.exists_mem s)) hs
    cases hidx; rfl
  map_mul' a b := by
    let α := Classical.choose (hS.1.exists_mem a)
    let β := Classical.choose (hS.1.exists_mem b)
    have hidx : Classical.choose (hS.1.exists_mem (a * b)) = α ⊓ β :=
      hS.1.eq_of_mem (Classical.choose_spec (hS.1.exists_mem (a * b)))
        (hS.1.mul_mem (Classical.choose_spec (hS.1.exists_mem a))
          (Classical.choose_spec (hS.1.exists_mem b)))
    have hab : a * b ∈ G (α ⊓ β) := hS.1.mul_mem (Classical.choose_spec (hS.1.exists_mem a))
      (Classical.choose_spec (hS.1.exists_mem b))
    have hval : a * b = (a * (hS.2 (α ⊓ β)).id) * (b * (hS.2 (α ⊓ β)).id) :=
      calc a * b = (a * b) * (hS.2 (α ⊓ β)).id := ((hS.2 (α ⊓ β)).mul_id hab).symm
        _ = (a * b) * ((hS.2 (α ⊓ β)).id * (hS.2 (α ⊓ β)).id) := by
            rw [(hS.2 (α ⊓ β)).id_isIdempotentElem.eq]
        _ = a * (b * (hS.2 (α ⊓ β)).id) * (hS.2 (α ⊓ β)).id := by simp only [mul_assoc]
        _ = a * ((hS.2 (α ⊓ β)).id * b) * (hS.2 (α ⊓ β)).id := by
            rw [← isMonoidDecomp_id_eq hS (α ⊓ β), hS.isMonoidDecomp.mul_id_comm b (α ⊓ β)]
        _ = (a * (hS.2 (α ⊓ β)).id) * (b * (hS.2 (α ⊓ β)).id) := by simp only [mul_assoc]
    have hmk : ∀ {γ δ : Λ} {u : G γ} {v : G δ}, γ = δ → (u : S) = (v : S) →
        (⟨γ, u⟩ : Semigroup.StrongSemilattice hS.strongBundle) = ⟨δ, v⟩ := by
      rintro γ _ u v rfl hu; exact congrArg (Semigroup.StrongSemilattice.mk γ) (Subtype.ext hu)
    exact hmk hidx hval

/-- Every semilattice of groups is automatically a strong semilattice of groups. -/
theorem IsSemilatticeOfGroups.isStrongSemilatticeOfGroups {S Λ : Type*} [Semigroup S]
    [SemilatticeInf Λ] {G : Λ → Subsemigroup S} (hS : IsSemilatticeOfGroups G) :
    IsStrongSemilatticeOfGroups G := by
  refine ⟨hS, fun α β h ↦ hS.strongBundle.map h, fun α ↦ MulHom.ext fun x ↦ ?_,
    fun α β γ h₁ h₂ x ↦ hS.strongBundle.map_comp h₁ h₂ x, fun α β x y hx hy ↦ ?_⟩
  · exact Subtype.ext ((hS.2 α).mul_id x.2)
  · have hv := congrArg (fun p : Semigroup.StrongSemilattice hS.strongBundle ↦ (p.val : S))
      (map_mul hS.mulEquivStrongSemilattice x y)
    have hidx : ∀ {z : S} {γ : Λ}, z ∈ G γ → (hS.mulEquivStrongSemilattice z).idx = γ :=
      fun {z γ} hz ↦ hS.1.eq_of_mem (Classical.choose_spec (hS.1.exists_mem z)) hz
    change x * y = (x * (hS.2 ((hS.mulEquivStrongSemilattice x).idx ⊓
      (hS.mulEquivStrongSemilattice y).idx)).id) *
        (y * (hS.2 ((hS.mulEquivStrongSemilattice x).idx ⊓
          (hS.mulEquivStrongSemilattice y).idx)).id) at hv
    change x * y = (x * (hS.2 (α ⊓ β)).id) * (y * (hS.2 (α ⊓ β)).id)
    simpa only [hidx hx, hidx hy] using hv

/-- A semilattice of groups `G` is strong iff `e_α * e_β = e_{α ⊓ β}` for its fiber
identities. -/
theorem isStrongSemilatticeOfGroups_iff_id_mul_id {S Λ : Type*} [Semigroup S] [SemilatticeInf Λ]
    {G : Λ → Subsemigroup S} :
    IsStrongSemilatticeOfGroups G ↔
      ∃ hG : IsSemilatticeOfGroups G,
        ∀ α β : Λ, (hG.2 α).id * (hG.2 β).id = (hG.2 (α ⊓ β)).id :=
  ⟨fun h ↦ ⟨h.1, fun α β ↦ h.1.fiberId_mul_fiberId α β⟩,
    fun ⟨hG, _⟩ ↦ hG.isStrongSemilatticeOfGroups⟩

/-- Equivalently, `G` is a strong semilattice of groups iff `G` is a semilattice of groups whose
fiber identities form a subsemigroup satisfying `e_α * e_β = e_{α ⊓ β}`. -/
theorem isStrongSemilatticeOfGroups_iff_exists_id_mul {S Λ : Type*} [Semigroup S]
    [SemilatticeInf Λ] {G : Λ → Subsemigroup S} :
    IsStrongSemilatticeOfGroups G ↔
      IsSemilatticeOfGroups G ∧
        ∃ e : Λ → S, (∀ α : Λ, e α ∈ G α ∧ ∀ x ∈ G α, e α * x = x ∧ x * e α = x) ∧
          ∀ α β : Λ, e α * e β = e (α ⊓ β) :=
  ⟨fun h ↦ ⟨h.1, fun α ↦ (h.1.2 α).id,
      fun α ↦ ⟨(h.1.2 α).id_mem, fun _ hx ↦ ⟨(h.1.2 α).id_mul hx, (h.1.2 α).mul_id hx⟩⟩,
      fun α β ↦ h.1.fiberId_mul_fiberId α β⟩,
   fun ⟨hG, _⟩ ↦ hG.isStrongSemilatticeOfGroups⟩

end SemilatticeOfGroups

/-! ### 2. Constant-Free Semirings, Morphisms, Equivalences, and Subsemirings -/

section ConstantFreeSemirings

/-- A constant-free semiring `(S, +, *)` consisting of an additive semigroup, a multiplicative
semigroup, and left and right distributivity. -/
class SemigroupSemiring (S : Type*) extends AddSemigroup S, Semigroup S, Distrib S

/-- View a Mathlib `NonUnitalSemiring` as a constant-free `SemigroupSemiring`. -/
@[instance_reducible]
def SemigroupSemiring.ofNonUnitalSemiring (S : Type*) [NonUnitalSemiring S] :
    SemigroupSemiring S where

/-- A bundled homomorphism between constant-free semirings preserving `+` and `*`. -/
structure SemiringHom (S T : Type*) [Add S] [Mul S] [Add T] [Mul T]
    extends S →ₙ* T, AddHom S T

/-- Reinterpret a `SemiringHom` as an additive magma homomorphism `AddHom`. -/
add_decl_doc SemiringHom.toAddHom

namespace SemiringHom
section Basic
variable {S T : Type*} [Add S] [Mul S] [Add T] [Mul T]

instance : FunLike (SemiringHom S T) S T where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance : MulHomClass (SemiringHom S T) S T where map_mul f := f.map_mul'
instance : AddHomClass (SemiringHom S T) S T where map_add f := f.map_add'

/-- Two `SemiringHom`s are equal if they agree pointwise. -/
@[ext] theorem ext {f g : SemiringHom S T} (h : ∀ x : S, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma coe_toMulHom (f : SemiringHom S T) : ((f : S →ₙ* T) : S → T) = f := rfl
@[simp, grind =] lemma coe_toAddHom (f : SemiringHom S T) : ((f : AddHom S T) : S → T) = f := rfl
protected theorem map_mul (f : SemiringHom S T) (x y : S) : f (x * y) = f x * f y := f.map_mul' x y
protected theorem map_add (f : SemiringHom S T) (x y : S) : f (x + y) = f x + f y := f.map_add' x y
end Basic

/-- The identity semiring homomorphism. -/
def id (S : Type*) [Add S] [Mul S] : SemiringHom S S where
  toFun x := x; map_mul' _ _ := rfl; map_add' _ _ := rfl
@[simp, grind =] lemma id_apply {S : Type*} [Add S] [Mul S] (x : S) :
    SemiringHom.id S x = x := rfl

variable {S T U : Type*} [Add S] [Mul S] [Add T] [Mul T] [Add U] [Mul U]

/-- Composition of semiring homomorphisms. -/
def comp (g : SemiringHom T U) (f : SemiringHom S T) : SemiringHom S U where
  toFun x := g (f x); map_mul' x y := by rw [f.map_mul, g.map_mul]
  map_add' x y := by rw [f.map_add, g.map_add]
@[simp, grind =] lemma comp_apply (g : SemiringHom T U) (f : SemiringHom S T) (x : S) :
    g.comp f x = g (f x) := rfl
@[simp] lemma comp_id (f : SemiringHom S T) : f.comp (SemiringHom.id S) = f := rfl
@[simp] lemma id_comp (f : SemiringHom S T) : (SemiringHom.id T).comp f = f := rfl
lemma comp_assoc {V : Type*} [Add V] [Mul V]
    (h : SemiringHom U V) (g : SemiringHom T U) (f : SemiringHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end SemiringHom

/-- Extract a `SemiringHom` from a `RingEquiv` (`S ≃+* T`). -/
def RingEquiv.toSemiringHom {S T : Type*} [Add S] [Mul S] [Add T] [Mul T]
    (e : S ≃+* T) : SemiringHom S T where
  toFun := e; map_mul' := map_mul e; map_add' := map_add e
@[simp, grind =] lemma RingEquiv.toSemiringHom_apply {S T : Type*} [Add S] [Mul S] [Add T] [Mul T]
    (e : S ≃+* T) (x : S) : RingEquiv.toSemiringHom e x = e x := rfl

/-- Build a `RingEquiv` (`S ≃+* T`) from a bijective `SemiringHom`. -/
noncomputable def SemiringHom.toRingEquivOfBijective {S T : Type*} [Add S] [Mul S] [Add T] [Mul T]
    (f : SemiringHom S T) (hf : Function.Bijective f) : S ≃+* T where
  toEquiv := Equiv.ofBijective f hf; map_mul' := f.map_mul; map_add' := f.map_add

/-- Build a `RingEquiv` (`S ≃+* T`) from mutually inverse `SemiringHom`s. -/
def RingEquiv.ofSemiringHomInverse {S T : Type*} [Add S] [Mul S] [Add T] [Mul T]
    (f : SemiringHom S T) (g : SemiringHom T S)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) : S ≃+* T where
  toFun := f; invFun := g; left_inv := hl; right_inv := hr
  map_mul' := f.map_mul; map_add' := f.map_add
@[simp, grind =] lemma RingEquiv.ofSemiringHomInverse_apply {S T : Type*} [Add S] [Mul S]
    [Add T] [Mul T] (f : SemiringHom S T) (g : SemiringHom T S)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (x : S) :
    RingEquiv.ofSemiringHomInverse f g hl hr x = f x := rfl
@[simp, grind =] lemma RingEquiv.ofSemiringHomInverse_symm_apply {S T : Type*} [Add S] [Mul S]
    [Add T] [Mul T] (f : SemiringHom S T) (g : SemiringHom T S)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (y : T) :
    (RingEquiv.ofSemiringHomInverse f g hl hr).symm y = g y := rfl

/-- A bundled subsemiring of a constant-free semiring `(S, +, *)`. -/
structure SubsemiringSet (S : Type*) [Add S] [Mul S]
    extends Subsemigroup S, AddSubsemigroup S

/-- Reinterpret a `SubsemiringSet` as an `AddSubsemigroup`. -/
add_decl_doc SubsemiringSet.toAddSubsemigroup

namespace SubsemiringSet
section SetLikeAPI
variable {S : Type*} [Add S] [Mul S]
instance : SetLike (SubsemiringSet S) S where
  coe T := T.carrier
  coe_injective p q h := by cases p; cases q; congr; exact SetLike.coe_injective h
instance : MulMemClass (SubsemiringSet S) S where mul_mem {s _ _} := s.mul_mem'
instance : AddMemClass (SubsemiringSet S) S where add_mem {s _ _} := s.add_mem'
/-- Two `SubsemiringSet`s are equal if they have the same elements. -/
@[ext] theorem ext {T₁ T₂ : SubsemiringSet S} (h : ∀ x : S, x ∈ T₁ ↔ x ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h
@[simp, grind =] lemma mem_toSubsemigroup {T : SubsemiringSet S} {x : S} :
    x ∈ T.toSubsemigroup ↔ x ∈ T := Iff.rfl
@[grind =] lemma mem_toAddSubsemigroup {T : SubsemiringSet S} {x : S} :
    x ∈ T.toAddSubsemigroup ↔ x ∈ T := Iff.rfl
@[simp, grind =] lemma coe_toSubsemigroup (T : SubsemiringSet S) :
    (T.toSubsemigroup : Set S) = T := rfl
@[grind =] lemma coe_toAddSubsemigroup (T : SubsemiringSet S) :
    (T.toAddSubsemigroup : Set S) = T := rfl
/-- Canonical inclusion homomorphism from a `SubsemiringSet` into the ambient semiring. -/
def subtypeHom (T : SubsemiringSet S) : SemiringHom T S where
  toFun := Subtype.val; map_mul' _ _ := rfl; map_add' _ _ := rfl
@[simp, grind =] lemma subtypeHom_apply (T : SubsemiringSet S) (x : T) : T.subtypeHom x = x := rfl
end SetLikeAPI
instance instSemigroupSemiring {S : Type*} [SemigroupSemiring S] (T : SubsemiringSet S) :
    SemigroupSemiring T where
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
end SubsemiringSet

end ConstantFreeSemirings

/-! ### 3. Group Semirings -/

section GroupSemirings

/-- A constant-free semiring `G` is a *group semiring* if `(G, *)` is a group and `(G, +)` is
a left-zero semigroup (`x + y = x`). -/
def IsGroupSemiring (G : Type*) [SemigroupSemiring G] : Prop :=
  (∃ e : G, (∀ x : G, e * x = x ∧ x * e = x) ∧ ∀ x : G, ∃ y : G, x * y = e ∧ y * x = e) ∧
    ∀ x y : G, x + y = x

lemma isGroupSemiring_def (G : Type*) [SemigroupSemiring G] :
    IsGroupSemiring G =
      ((∃ e : G, (∀ x : G, e * x = x ∧ x * e = x) ∧
        ∀ x : G, ∃ y : G, x * y = e ∧ y * x = e) ∧ ∀ x y : G, x + y = x) := rfl

@[simp, grind =]
theorem isGroupSemiring_iff (G : Type*) [SemigroupSemiring G] :
    IsGroupSemiring G ↔
      (∃ e : G, (∀ x : G, e * x = x ∧ x * e = x) ∧ ∀ x : G, ∃ y : G, x * y = e ∧ y * x = e) ∧
        ∀ x y : G, x + y = x := Iff.rfl

theorem isGroupSemiring_iff_leftZero (G : Type*) [SemigroupSemiring G] :
    IsGroupSemiring G ↔
      (∃ e : G, (∀ x : G, e * x = x ∧ x * e = x) ∧ ∀ x : G, ∃ y : G, x * y = e ∧ y * x = e) ∧
        Semigroup.IsLeftZeroSemigroup (Multiplicative G) := Iff.rfl

namespace IsGroupSemiring
variable {G : Type*} [SemigroupSemiring G]
/-- The unique multiplicative identity element of a group semiring `G`. -/
noncomputable def id (hG : IsGroupSemiring G) : G := Classical.choose hG.1
lemma id_mul (hG : IsGroupSemiring G) (x : G) : hG.id * x = x :=
  ((Classical.choose_spec hG.1).1 x).1
lemma mul_id (hG : IsGroupSemiring G) (x : G) : x * hG.id = x :=
  ((Classical.choose_spec hG.1).1 x).2
theorem id_unique (hG : IsGroupSemiring G) {e : G} (hid : ∀ x : G, e * x = x ∧ x * e = x) :
    e = hG.id := (hG.mul_id e).symm.trans (hid hG.id).1
theorem id_isIdempotentElem (hG : IsGroupSemiring G) : IsIdempotentElem hG.id := hG.id_mul hG.id
theorem eq_id_of_isIdempotentElem (hG : IsGroupSemiring G) {e : G} (heid : IsIdempotentElem e) :
    e = hG.id := by
  obtain ⟨y, hxy, _⟩ := (Classical.choose_spec hG.1).2 e
  change e * y = hG.id at hxy
  calc e = e * hG.id := (hG.mul_id e).symm
    _ = (e * e) * y := by rw [← hxy, mul_assoc]
    _ = hG.id := by rw [heid.eq, hxy]
theorem add_eq_left (hG : IsGroupSemiring G) (x y : G) : x + y = x := hG.2 x y
/-- The multiplicative inverse of `x` in a group semiring `G`. -/
noncomputable def inv (hG : IsGroupSemiring G) (x : G) : G :=
  Classical.choose ((Classical.choose_spec hG.1).2 x)
lemma mul_inv (hG : IsGroupSemiring G) (x : G) : x * hG.inv x = hG.id :=
  (Classical.choose_spec ((Classical.choose_spec hG.1).2 x)).1
lemma inv_mul (hG : IsGroupSemiring G) (x : G) : hG.inv x * x = hG.id :=
  (Classical.choose_spec ((Classical.choose_spec hG.1).2 x)).2
theorem inv_unique (hG : IsGroupSemiring G) {x y : G} (hxy : x * y = hG.id) : y = hG.inv x :=
  calc y = (hG.inv x * x) * y := by rw [hG.inv_mul x, hG.id_mul y]
    _ = hG.inv x := by rw [mul_assoc, hxy, hG.mul_id (hG.inv x)]
/-- Canonical `Group` structure on the multiplicative semigroup of a group semiring. -/
@[instance_reducible]
noncomputable def toGroup (hG : IsGroupSemiring G) : Group G where
  mul := (· * ·); mul_assoc := mul_assoc; one := hG.id; one_mul := hG.id_mul
  mul_one := hG.mul_id; inv := hG.inv; inv_mul_cancel := hG.inv_mul
/-- Any multiplicative homomorphism between group semirings preserves the identity. -/
theorem map_id {H : Type*} [SemigroupSemiring H] (hG : IsGroupSemiring G) (hH : IsGroupSemiring H)
    (f : G →ₙ* H) : f hG.id = hH.id :=
  hH.eq_id_of_isIdempotentElem (by
    change f hG.id * f hG.id = f hG.id; rw [← map_mul, hG.id_isIdempotentElem.eq])
/-- A subsemiring whose multiplication is a group and addition is left-zero is a group semiring. -/
theorem of_subsemiring {S : Type*} [SemigroupSemiring S] {T : SubsemiringSet S}
    (hmul : IsGroupSubsemigroup T.toSubsemigroup) (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y = x) :
    IsGroupSemiring T :=
  ⟨⟨⟨hmul.id, hmul.id_mem⟩, fun x ↦ ⟨Subtype.ext (hmul.id_mul x.2), Subtype.ext (hmul.mul_id x.2)⟩,
    fun x ↦ ⟨⟨hmul.inv x.2, hmul.inv_mem x.2⟩,
      Subtype.ext (hmul.mul_inv x.2), Subtype.ext (hmul.inv_mul x.2)⟩⟩,
   fun x y ↦ Subtype.ext (hadd x.1 x.2 y.1 y.2)⟩
end IsGroupSemiring

/-- Wrapper equipping any group `G` with left-zero addition `x + y = x` to form a group semiring. -/
@[ext] structure GroupSemiring (G : Type*) where
  /-- The underlying group element. -/
  val : G
  deriving DecidableEq

namespace GroupSemiring
/-- Canonical bijection `GroupSemiring G ≃ G`. -/
def equiv (G : Type*) : GroupSemiring G ≃ G := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equiv_apply {G : Type*} (x : GroupSemiring G) : equiv G x = x.val := rfl
@[simp, grind =] lemma equiv_symm_apply {G : Type*} (x : G) : (equiv G).symm x = ⟨x⟩ := rfl
instance instNonempty {G : Type*} [Nonempty G] : Nonempty (GroupSemiring G) :=
  Nonempty.map mk ‹Nonempty G›
instance instNontrivial {G : Type*} [Nontrivial G] : Nontrivial (GroupSemiring G) :=
  let ⟨a, b, hab⟩ := exists_pair_ne G; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩
instance instFinite {G : Type*} [Finite G] : Finite (GroupSemiring G) :=
  Finite.of_equiv G (equiv G).symm
instance instAdd (G : Type*) : Add (GroupSemiring G) := ⟨fun x _ ↦ x⟩
instance instMul (G : Type*) [Mul G] : Mul (GroupSemiring G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
@[simp, grind =] lemma add_eq {G : Type*} (x y : GroupSemiring G) : x + y = x := rfl
@[simp, grind =] lemma mul_val {G : Type*} [Mul G] (x y : GroupSemiring G) :
    (x * y).val = x.val * y.val := rfl

/-- Any semigroup (in particular, any group) with left-zero addition forms a constant-free
semiring. -/
instance instSemigroupSemiringGroupSemiring (G : Type*) [Semigroup G] :
    SemigroupSemiring (GroupSemiring G) where
  add_assoc _ _ _ := rfl; mul_assoc a b c := GroupSemiring.ext (mul_assoc a.val b.val c.val)
  left_distrib _ _ _ := rfl; right_distrib _ _ _ := rfl

/-- For any `Group G`, `GroupSemiring G` satisfies `IsGroupSemiring`. -/
theorem isGroupSemiring_groupSemiring (G : Type*) [Group G] : IsGroupSemiring (GroupSemiring G) :=
  ⟨⟨⟨1⟩, fun x ↦ ⟨GroupSemiring.ext (one_mul x.val), GroupSemiring.ext (mul_one x.val)⟩,
    fun x ↦ ⟨⟨x.val⁻¹⟩, GroupSemiring.ext (mul_inv_cancel x.val),
      GroupSemiring.ext (inv_mul_cancel x.val)⟩⟩, fun _ _ ↦ rfl⟩

/-- Multiplicative semigroup homomorphisms correspond to `SemiringHom`s on `GroupSemiring`s. -/
def mulHomEquivSemiringHom {G₁ G₂ : Type*} [Group G₁] [Group G₂] :
    (G₁ →ₙ* G₂) ≃ SemiringHom (GroupSemiring G₁) (GroupSemiring G₂) where
  toFun f := ⟨⟨fun x ↦ ⟨f x.val⟩, fun x y ↦ GroupSemiring.ext (map_mul f x.val y.val)⟩,
    fun _ _ ↦ rfl⟩
  invFun f := ⟨fun x ↦ (f ⟨x⟩).val, fun x y ↦ congrArg val (f.map_mul ⟨x⟩ ⟨y⟩)⟩
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] lemma mulHomEquivSemiringHom_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →ₙ* G₂) (x : GroupSemiring G₁) : mulHomEquivSemiringHom f x = ⟨f x.val⟩ := rfl
@[simp, grind =] lemma mulHomEquivSemiringHom_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : SemiringHom (GroupSemiring G₁) (GroupSemiring G₂)) (x : G₁) :
    mulHomEquivSemiringHom.symm f x = (f ⟨x⟩).val := rfl

/-- Group homomorphisms correspond bijectively to `SemiringHom`s between `GroupSemiring`s. -/
def monoidHomEquivSemiringHom {G₁ G₂ : Type*} [Group G₁] [Group G₂] :
    (G₁ →* G₂) ≃ SemiringHom (GroupSemiring G₁) (GroupSemiring G₂) where
  toFun f := ⟨⟨fun x ↦ ⟨f x.val⟩, fun x y ↦ GroupSemiring.ext (map_mul f x.val y.val)⟩,
    fun _ _ ↦ rfl⟩
  invFun f :=
    { toFun := fun x ↦ (f ⟨x⟩).val
      map_one' := mul_left_cancel (a := (f ⟨1⟩).val) (by
        have h : (⟨1⟩ : GroupSemiring G₁) * ⟨1⟩ = ⟨1⟩ := GroupSemiring.ext (mul_one 1)
        have hf := congrArg val (f.map_mul ⟨1⟩ ⟨1⟩)
        rw [h] at hf; exact hf.symm.trans (mul_one _).symm)
      map_mul' := fun x y ↦ congrArg val (f.map_mul ⟨x⟩ ⟨y⟩) }
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] lemma monoidHomEquivSemiringHom_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (x : GroupSemiring G₁) : monoidHomEquivSemiringHom f x = ⟨f x.val⟩ := rfl
@[simp, grind =] lemma monoidHomEquivSemiringHom_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : SemiringHom (GroupSemiring G₁) (GroupSemiring G₂)) (x : G₁) :
    monoidHomEquivSemiringHom.symm f x = (f ⟨x⟩).val := rfl

/-- Group isomorphisms correspond bijectively to semiring isomorphisms between `GroupSemiring`s. -/
def mulEquivEquivRingEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] :
    (G₁ ≃* G₂) ≃ (GroupSemiring G₁ ≃+* GroupSemiring G₂) where
  toFun e :=
    { toFun := fun x ↦ ⟨e x.val⟩, invFun := fun y ↦ ⟨e.symm y.val⟩
      left_inv := fun x ↦ GroupSemiring.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ GroupSemiring.ext (e.apply_symm_apply y.val)
      map_mul' := fun x y ↦ GroupSemiring.ext (map_mul e x.val y.val)
      map_add' := fun _ _ ↦ rfl }
  invFun e :=
    { toFun := fun x ↦ (e ⟨x⟩).val, invFun := fun y ↦ (e.symm ⟨y⟩).val
      left_inv := fun x ↦ congrArg val (e.symm_apply_apply ⟨x⟩)
      right_inv := fun y ↦ congrArg val (e.apply_symm_apply ⟨y⟩)
      map_mul' := fun x y ↦ congrArg val (map_mul e ⟨x⟩ ⟨y⟩) }
  left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] lemma mulEquivEquivRingEquiv_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (x : GroupSemiring G₁) : mulEquivEquivRingEquiv e x = ⟨e x.val⟩ := rfl
@[simp, grind =] lemma mulEquivEquivRingEquiv_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : GroupSemiring G₁ ≃+* GroupSemiring G₂) (x : G₁) :
    mulEquivEquivRingEquiv.symm e x = (e ⟨x⟩).val := rfl
end GroupSemiring

/-- Dual wrapper equipping a group `G` with right-zero addition `x + y = y`. -/
@[ext] structure RightGroupSemiring (G : Type*) where
  /-- The underlying group element. -/
  val : G
  deriving DecidableEq

namespace RightGroupSemiring
instance instAdd (G : Type*) : Add (RightGroupSemiring G) := ⟨fun _ y ↦ y⟩
instance instMul (G : Type*) [Mul G] : Mul (RightGroupSemiring G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
@[simp, grind =] lemma add_eq {G : Type*} (x y : RightGroupSemiring G) : x + y = y := rfl
@[simp, grind =] lemma mul_val {G : Type*} [Mul G] (x y : RightGroupSemiring G) :
    (x * y).val = x.val * y.val := rfl
/-- Any semigroup with right-zero addition forms a constant-free semiring. -/
instance instSemigroupSemiringRightGroupSemiring (G : Type*) [Semigroup G] :
    SemigroupSemiring (RightGroupSemiring G) where
  add_assoc _ _ _ := rfl; mul_assoc a b c := RightGroupSemiring.ext (mul_assoc a.val b.val c.val)
  left_distrib _ _ _ := rfl; right_distrib _ _ _ := rfl
theorem isRightZeroSemigroup_additive (G : Type*) [Semigroup G] :
    Semigroup.IsRightZeroSemigroup (Multiplicative (RightGroupSemiring G)) := fun _ _ ↦ rfl
end RightGroupSemiring

end GroupSemirings

/-! ### 4. Distributive Lattices and Strong Distributive Lattices of Semirings -/

section DistributiveLatticeOfSemirings

/-- A family `F : D → SubsemiringSet S` over a distributive lattice `D` is a *distributive lattice
partition* if its fibers are disjoint, cover `S`, and satisfy `F_α + F_β ⊆ F_{α ⊔ β}` and
`F_α * F_β ⊆ F_{α ⊓ β}`. -/
def IsDistributiveLatticePartition {S D : Type*} [SemigroupSemiring S] [DistribLattice D]
    (F : D → SubsemiringSet S) : Prop :=
  (∀ ⦃α β : D⦄, α ≠ β → Disjoint (F α : Set S) (F β : Set S)) ∧
    (∀ s : S, ∃ α : D, s ∈ F α) ∧
    (∀ ⦃α β : D⦄ ⦃x y : S⦄, x ∈ F α → y ∈ F β → x + y ∈ F (α ⊔ β)) ∧
    (∀ ⦃α β : D⦄ ⦃x y : S⦄, x ∈ F α → y ∈ F β → x * y ∈ F (α ⊓ β))

lemma isDistributiveLatticePartition_def {S D : Type*} [SemigroupSemiring S] [DistribLattice D]
    (F : D → SubsemiringSet S) :
    IsDistributiveLatticePartition F =
      ((∀ ⦃α β : D⦄, α ≠ β → Disjoint (F α : Set S) (F β : Set S)) ∧
        (∀ s : S, ∃ α : D, s ∈ F α) ∧
        (∀ ⦃α β : D⦄ ⦃x y : S⦄, x ∈ F α → y ∈ F β → x + y ∈ F (α ⊔ β)) ∧
        (∀ ⦃α β : D⦄ ⦃x y : S⦄, x ∈ F α → y ∈ F β → x * y ∈ F (α ⊓ β))) := rfl

@[simp, grind =]
theorem isDistributiveLatticePartition_iff {S D : Type*} [SemigroupSemiring S] [DistribLattice D]
    {F : D → SubsemiringSet S} :
    IsDistributiveLatticePartition F ↔
      (∀ ⦃α β : D⦄, α ≠ β → Disjoint (F α : Set S) (F β : Set S)) ∧
        (∀ s : S, ∃ α : D, s ∈ F α) ∧
        (∀ ⦃α β : D⦄ ⦃x y : S⦄, x ∈ F α → y ∈ F β → x + y ∈ F (α ⊔ β)) ∧
        (∀ ⦃α β : D⦄ ⦃x y : S⦄, x ∈ F α → y ∈ F β → x * y ∈ F (α ⊓ β)) := Iff.rfl

namespace IsDistributiveLatticePartition
variable {S D : Type*} [SemigroupSemiring S] [DistribLattice D] {F : D → SubsemiringSet S}
lemma disjoint (hF : IsDistributiveLatticePartition F) {α β : D} (h : α ≠ β) :
    Disjoint (F α : Set S) (F β : Set S) := hF.1 h
lemma exists_mem (hF : IsDistributiveLatticePartition F) (s : S) : ∃ α : D, s ∈ F α := hF.2.1 s
lemma add_mem (hF : IsDistributiveLatticePartition F) {α β : D} {x y : S}
    (hx : x ∈ F α) (hy : y ∈ F β) : x + y ∈ F (α ⊔ β) := hF.2.2.1 hx hy
lemma mul_mem (hF : IsDistributiveLatticePartition F) {α β : D} {x y : S}
    (hx : x ∈ F α) (hy : y ∈ F β) : x * y ∈ F (α ⊓ β) := hF.2.2.2 hx hy
theorem eq_of_mem (hF : IsDistributiveLatticePartition F) {α β : D} {s : S}
    (ha : s ∈ F α) (hb : s ∈ F β) : α = β :=
  by_contra fun hne ↦ Set.disjoint_left.mp (hF.disjoint hne) ha hb
theorem existsUnique_mem (hF : IsDistributiveLatticePartition F) (s : S) : ∃! α : D, s ∈ F α :=
  let ⟨α, hα⟩ := hF.exists_mem s; ⟨α, hα, fun _ hβ ↦ hF.eq_of_mem hβ hα⟩
/-- The unique lattice index `α ∈ D` of the fiber containing `s`. -/
noncomputable def idxOf (hF : IsDistributiveLatticePartition F) (s : S) : D :=
  Classical.choose (hF.exists_mem s)
lemma mem_idxOf (hF : IsDistributiveLatticePartition F) (s : S) : s ∈ F (hF.idxOf s) :=
  Classical.choose_spec (hF.exists_mem s)
theorem idxOf_eq_iff (hF : IsDistributiveLatticePartition F) {α : D} {s : S} :
    hF.idxOf s = α ↔ s ∈ F α :=
  ⟨fun h ↦ h ▸ hF.mem_idxOf s, fun hs ↦ hF.eq_of_mem (hF.mem_idxOf s) hs⟩
theorem idxOf_of_mem (hF : IsDistributiveLatticePartition F) {α : D} {s : S}
    (hs : s ∈ F α) : hF.idxOf s = α := (hF.idxOf_eq_iff).mpr hs
@[simp, grind =] theorem idxOf_add (hF : IsDistributiveLatticePartition F) (x y : S) :
    hF.idxOf (x + y) = hF.idxOf x ⊔ hF.idxOf y :=
  hF.idxOf_of_mem (hF.add_mem (hF.mem_idxOf x) (hF.mem_idxOf y))
@[simp, grind =] theorem idxOf_mul (hF : IsDistributiveLatticePartition F) (x y : S) :
    hF.idxOf (x * y) = hF.idxOf x ⊓ hF.idxOf y :=
  hF.idxOf_of_mem (hF.mul_mem (hF.mem_idxOf x) (hF.mem_idxOf y))
/-- The multiplicative reduct of a distributive lattice partition is a semilattice partition. -/
theorem isSemilatticePartition_toSubsemigroup (hF : IsDistributiveLatticePartition F) :
    Semigroup.IsSemilatticePartition (fun α ↦ (F α).toSubsemigroup) :=
  ⟨fun _ _ h ↦ hF.disjoint h, hF.exists_mem, fun _ _ _ _ hx hy ↦ hF.mul_mem hx hy⟩
end IsDistributiveLatticePartition

/-- Data of a *strong distributive lattice of semirings* on `S = ⋃_{α ∈ D} F_α`. -/
structure StrongDistributiveLatticeStructure {S D : Type*} [SemigroupSemiring S] [DistribLattice D]
    (F : D → SubsemiringSet S) where
  /-- Underlying distributive lattice partition of `S`. -/
  partition : IsDistributiveLatticePartition F
  /-- Downward connecting semiring homomorphisms `φ_{α,β} : F_α → F_β` for `β ≤ α`. -/
  phi : ∀ ⦃α β : D⦄, β ≤ α → SemiringHom (F α) (F β)
  /-- Upward connecting semiring homomorphisms `ψ_{β,α} : F_β → F_α` for `β ≤ α`. -/
  psi : ∀ ⦃α β : D⦄, β ≤ α → SemiringHom (F β) (F α)
  /-- Downward identity law `φ_{α,α} = id`. -/
  phi_refl : ∀ (α : D) (x : F α), phi le_rfl x = x
  /-- Downward composition law `φ_{β,γ} ∘ φ_{α,β} = φ_{α,γ}` for `γ ≤ β ≤ α`. -/
  phi_comp : ∀ ⦃α β γ : D⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : F α),
    phi h₂ (phi h₁ x) = phi (h₂.trans h₁) x
  /-- Upward identity law `ψ_{α,α} = id`. -/
  psi_refl : ∀ (α : D) (x : F α), psi le_rfl x = x
  /-- Upward composition law `ψ_{β,α} ∘ ψ_{γ,β} = ψ_{γ,α}` for `γ ≤ β ≤ α`. -/
  psi_comp : ∀ ⦃α β γ : D⦄ (h₁ : γ ≤ β) (h₂ : β ≤ α) (x : F γ),
    psi h₂ (psi h₁ x) = psi (h₁.trans h₂) x
  /-- Compatibility law `ψ_{α ⊓ β, β} ∘ φ_{α, α ⊓ β} = φ_{δ, β} ∘ ψ_{α, δ}` for `α ⊔ β ≤ δ`. -/
  comm : ∀ ⦃α β δ : D⦄ (hδ : α ⊔ β ≤ δ) (x : F α),
    psi (inf_le_right : α ⊓ β ≤ β) (phi (inf_le_left : α ⊓ β ≤ α) x) =
      phi (le_sup_right.trans hδ) (psi (le_sup_left.trans hδ) x)
  /-- Multiplication formula `x * y = φ_{α, α ⊓ β}(x) * φ_{β, α ⊓ β}(y)`. -/
  mul_eq : ∀ ⦃α β : D⦄ ⦃x y : S⦄ (hx : x ∈ F α) (hy : y ∈ F β),
    x * y = (phi (inf_le_left : α ⊓ β ≤ α) ⟨x, hx⟩ : S) *
      (phi (inf_le_right : α ⊓ β ≤ β) ⟨y, hy⟩ : S)
  /-- Addition formula `x + y = ψ_{α, α ⊔ β}(x) + ψ_{β, α ⊔ β}(y)`. -/
  add_eq : ∀ ⦃α β : D⦄ ⦃x y : S⦄ (hx : x ∈ F α) (hy : y ∈ F β),
    x + y = (psi (le_sup_left : α ≤ α ⊔ β) ⟨x, hx⟩ : S) +
      (psi (le_sup_right : β ≤ α ⊔ β) ⟨y, hy⟩ : S)

attribute [simp, grind =] StrongDistributiveLatticeStructure.phi_refl
  StrongDistributiveLatticeStructure.psi_refl

/-- Predicate asserting `F` admits a strong distributive lattice of semirings structure. -/
def IsStrongDistributiveLatticeOfSemirings {S D : Type*} [SemigroupSemiring S] [DistribLattice D]
    (F : D → SubsemiringSet S) : Prop :=
  Nonempty (StrongDistributiveLatticeStructure F)

lemma isStrongDistributiveLatticeOfSemirings_def {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] (F : D → SubsemiringSet S) :
    IsStrongDistributiveLatticeOfSemirings F =
      Nonempty (StrongDistributiveLatticeStructure F) := rfl

@[simp, grind =]
theorem isStrongDistributiveLatticeOfSemirings_iff {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] {F : D → SubsemiringSet S} :
    IsStrongDistributiveLatticeOfSemirings F ↔ Nonempty (StrongDistributiveLatticeStructure F) :=
  Iff.rfl

end DistributiveLatticeOfSemirings

/-! ### 5. Distributive Lattices and Strong Distributive Lattices of Group Semirings -/

section DistributiveLatticeOfGroupSemirings

/-- A family `G : D → SubsemiringSet S` over a distributive lattice `D` is a *distributive lattice
of group semirings* if it is a distributive lattice partition whose fibers are group semirings. -/
def IsDistributiveLatticeOfGroupSemirings {S D : Type*} [SemigroupSemiring S] [DistribLattice D]
    (G : D → SubsemiringSet S) : Prop :=
  IsDistributiveLatticePartition G ∧ ∀ α : D, IsGroupSemiring (G α)

lemma isDistributiveLatticeOfGroupSemirings_def {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] (G : D → SubsemiringSet S) :
    IsDistributiveLatticeOfGroupSemirings G =
      (IsDistributiveLatticePartition G ∧ ∀ α : D, IsGroupSemiring (G α)) := rfl

@[simp, grind =]
theorem isDistributiveLatticeOfGroupSemirings_iff {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] {G : D → SubsemiringSet S} :
    IsDistributiveLatticeOfGroupSemirings G ↔
      IsDistributiveLatticePartition G ∧ ∀ α : D, IsGroupSemiring (G α) := Iff.rfl

namespace IsDistributiveLatticeOfGroupSemirings
variable {S D : Type*} [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}
lemma partition (hG : IsDistributiveLatticeOfGroupSemirings G) : IsDistributiveLatticePartition G :=
  hG.1
lemma isGroupSemiring (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) :
    IsGroupSemiring (G α) := hG.2 α

/-- Each fiber's multiplicative subsemigroup is a group subsemigroup. -/
theorem isGroupSubsemigroup (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) :
    IsGroupSubsemigroup (G α).toSubsemigroup :=
  ⟨(hG.2 α).id.1, (hG.2 α).id.2,
   fun x hx ↦ ⟨congrArg Subtype.val ((hG.2 α).id_mul ⟨x, hx⟩),
     congrArg Subtype.val ((hG.2 α).mul_id ⟨x, hx⟩)⟩,
   fun x hx ↦ ⟨((hG.2 α).inv ⟨x, hx⟩).1, ((hG.2 α).inv ⟨x, hx⟩).2,
     congrArg Subtype.val ((hG.2 α).mul_inv ⟨x, hx⟩),
     congrArg Subtype.val ((hG.2 α).inv_mul ⟨x, hx⟩)⟩⟩

/-- Each fiber family forms a semilattice of groups under multiplication. -/
theorem isSemilatticeOfGroups (hG : IsDistributiveLatticeOfGroupSemirings G) :
    IsSemilatticeOfGroups (fun α ↦ (G α).toSubsemigroup) :=
  ⟨hG.1.isSemilatticePartition_toSubsemigroup, hG.isGroupSubsemigroup⟩

/-- The unique multiplicative identity `e_α ∈ G_α` in `S`. -/
noncomputable def fiberId (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) : S :=
  ((hG.2 α).id : S)
lemma fiberId_mem (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) :
    hG.fiberId α ∈ G α := (hG.2 α).id.2
lemma fiberId_mul (hG : IsDistributiveLatticeOfGroupSemirings G) {α : D} {x : S} (hx : x ∈ G α) :
    hG.fiberId α * x = x := congrArg Subtype.val ((hG.2 α).id_mul ⟨x, hx⟩)
lemma mul_fiberId (hG : IsDistributiveLatticeOfGroupSemirings G) {α : D} {x : S} (hx : x ∈ G α) :
    x * hG.fiberId α = x := congrArg Subtype.val ((hG.2 α).mul_id ⟨x, hx⟩)
theorem fiberId_unique (hG : IsDistributiveLatticeOfGroupSemirings G) {α : D} {e : S}
    (he : e ∈ G α) (hid : ∀ x ∈ G α, e * x = x ∧ x * e = x) : e = hG.fiberId α :=
  congrArg Subtype.val ((hG.2 α).id_unique (e := ⟨e, he⟩)
    fun x ↦ ⟨Subtype.ext (hid x.1 x.2).1, Subtype.ext (hid x.1 x.2).2⟩)
theorem fiberId_isIdempotentElem (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) :
    IsIdempotentElem (hG.fiberId α) := hG.fiberId_mul (hG.fiberId_mem α)
theorem eq_fiberId_of_isIdempotentElem (hG : IsDistributiveLatticeOfGroupSemirings G) {α : D}
    {e : S} (he : e ∈ G α) (heid : IsIdempotentElem e) : e = hG.fiberId α :=
  congrArg Subtype.val ((hG.2 α).eq_id_of_isIdempotentElem (e := ⟨e, he⟩) (Subtype.ext heid))
theorem add_eq_left_of_mem (hG : IsDistributiveLatticeOfGroupSemirings G) {α : D} {x y : S}
    (hx : x ∈ G α) (hy : y ∈ G α) : x + y = x :=
  congrArg Subtype.val ((hG.2 α).add_eq_left ⟨x, hx⟩ ⟨y, hy⟩)

/-- Canonical `Group` structure on each fiber `G α`. -/
@[instance_reducible]
noncomputable def fiberGroup (hG : IsDistributiveLatticeOfGroupSemirings G) (α : D) :
    Group (G α) := (hG.2 α).toGroup

/-- In any distributive lattice of group semirings, `e_α * e_β = e_{α ⊓ β}`. -/
@[simp, grind =]
theorem fiberId_mul_fiberId (hG : IsDistributiveLatticeOfGroupSemirings G) (α β : D) :
    hG.fiberId α * hG.fiberId β = hG.fiberId (α ⊓ β) := by
  have he : ∀ γ, (hG.isSemilatticeOfGroups.2 γ).id = hG.fiberId γ := fun γ ↦
    ((hG.isSemilatticeOfGroups.2 γ).id_unique (hG.fiberId_mem γ)
      fun _ hx ↦ ⟨hG.fiberId_mul hx, hG.mul_fiberId hx⟩).symm
  simpa only [he] using hG.isSemilatticeOfGroups.fiberId_mul_fiberId α β

/-- In any distributive lattice of group semirings, `e_α + e_β = e_{α ⊔ β}`. -/
@[simp, grind =]
theorem fiberId_add_fiberId (hG : IsDistributiveLatticeOfGroupSemirings G) (α β : D) :
    hG.fiberId α + hG.fiberId β = hG.fiberId (α ⊔ β) := by
  have hle : ∀ {γ δ : D}, γ ≤ δ → hG.fiberId γ + hG.fiberId δ = hG.fiberId δ := fun {γ δ} h ↦ by
    let c := hG.fiberId γ + hG.fiberId δ
    have hcm : c ∈ G δ := by
      simpa only [sup_eq_right.mpr h] using hG.1.add_mem (hG.fiberId_mem γ) (hG.fiberId_mem δ)
    have hce : c * hG.fiberId γ = hG.fiberId γ := by
      rw [right_distrib, hG.fiberId_mul_fiberId, hG.fiberId_mul_fiberId, inf_idem,
        inf_eq_right.mpr h, hG.add_eq_left_of_mem (hG.fiberId_mem γ) (hG.fiberId_mem γ)]
    have hcid : IsIdempotentElem c := by
      calc c * c = c * hG.fiberId γ + c * hG.fiberId δ := left_distrib _ _ _
        _ = hG.fiberId γ + (hG.fiberId γ + hG.fiberId δ) := by rw [hce, hG.mul_fiberId hcm]
        _ = c := by rw [← add_assoc, hG.add_eq_left_of_mem (hG.fiberId_mem γ) (hG.fiberId_mem γ)]
    exact hG.eq_fiberId_of_isIdempotentElem hcm hcid
  have hm := hG.1.add_mem (hG.fiberId_mem α) (hG.fiberId_mem β)
  calc hG.fiberId α + hG.fiberId β
      = hG.fiberId α + (hG.fiberId β + hG.fiberId (α ⊔ β)) := by
        rw [← add_assoc, hG.add_eq_left_of_mem hm (hG.fiberId_mem (α ⊔ β))]
    _ = hG.fiberId (α ⊔ β) := by rw [hle le_sup_right, hle le_sup_left]

/-- Multiplicative idempotents of any distributive lattice of group semirings are `e_α`. -/
theorem isIdempotentElem_iff_exists_fiberId (hG : IsDistributiveLatticeOfGroupSemirings G) {x : S} :
    IsIdempotentElem x ↔ ∃ α : D, x = hG.fiberId α :=
  ⟨fun hx ↦ ⟨hG.1.idxOf x, hG.eq_fiberId_of_isIdempotentElem (hG.1.mem_idxOf x) hx⟩,
   fun ⟨_, hα⟩ ↦ hα ▸ hG.fiberId_isIdempotentElem _⟩
end IsDistributiveLatticeOfGroupSemirings

/-- Bundled structure of a *strong distributive lattice of group semirings*. -/
structure StrongDistributiveLatticeOfGroupSemirings {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] (G : D → SubsemiringSet S)
    extends StrongDistributiveLatticeStructure G where
  isGroupSemiring : ∀ α : D, IsGroupSemiring (G α)

/-- Predicate asserting that `G` is a strong distributive lattice of group semirings. -/
def IsStrongDistributiveLatticeOfGroupSemirings {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] (G : D → SubsemiringSet S) : Prop :=
  IsDistributiveLatticeOfGroupSemirings G ∧ IsStrongDistributiveLatticeOfSemirings G

lemma isStrongDistributiveLatticeOfGroupSemirings_def {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] (G : D → SubsemiringSet S) :
    IsStrongDistributiveLatticeOfGroupSemirings G =
      (IsDistributiveLatticeOfGroupSemirings G ∧ IsStrongDistributiveLatticeOfSemirings G) := rfl

@[simp, grind =]
theorem isStrongDistributiveLatticeOfGroupSemirings_iff {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] {G : D → SubsemiringSet S} :
    IsStrongDistributiveLatticeOfGroupSemirings G ↔
      IsDistributiveLatticeOfGroupSemirings G ∧ IsStrongDistributiveLatticeOfSemirings G := Iff.rfl

theorem isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty {S D : Type*}
    [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S} :
    IsStrongDistributiveLatticeOfGroupSemirings G ↔
      Nonempty (StrongDistributiveLatticeOfGroupSemirings G) :=
  ⟨fun ⟨hG, ⟨H⟩⟩ ↦ ⟨⟨H, hG.2⟩⟩,
   fun ⟨H⟩ ↦ ⟨⟨H.partition, H.isGroupSemiring⟩, ⟨H.toStrongDistributiveLatticeStructure⟩⟩⟩

namespace StrongDistributiveLatticeOfGroupSemirings
variable {S D : Type*} [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}

theorem toDistributiveLattice (H : StrongDistributiveLatticeOfGroupSemirings G) :
    IsDistributiveLatticeOfGroupSemirings G := ⟨H.partition, H.isGroupSemiring⟩
/-- The unique multiplicative identity `e_α ∈ G_α` in `S`. -/
noncomputable def fiberId (H : StrongDistributiveLatticeOfGroupSemirings G) (α : D) : S :=
  H.toDistributiveLattice.fiberId α
lemma fiberId_mem (H : StrongDistributiveLatticeOfGroupSemirings G) (α : D) :
    H.fiberId α ∈ G α := H.toDistributiveLattice.fiberId_mem α
lemma fiberId_mul (H : StrongDistributiveLatticeOfGroupSemirings G) {α : D} {x : S} (hx : x ∈ G α) :
    H.fiberId α * x = x := H.toDistributiveLattice.fiberId_mul hx
lemma mul_fiberId (H : StrongDistributiveLatticeOfGroupSemirings G) {α : D} {x : S} (hx : x ∈ G α) :
    x * H.fiberId α = x := H.toDistributiveLattice.mul_fiberId hx
lemma add_eq_left_of_mem (H : StrongDistributiveLatticeOfGroupSemirings G) {α : D} {x y : S}
    (hx : x ∈ G α) (hy : y ∈ G α) : x + y = x :=
  H.toDistributiveLattice.add_eq_left_of_mem hx hy
lemma fiberId_add_fiberId (H : StrongDistributiveLatticeOfGroupSemirings G) (α β : D) :
    H.fiberId α + H.fiberId β = H.fiberId (α ⊔ β) :=
  H.toDistributiveLattice.fiberId_add_fiberId α β

private lemma phi_coe_congr (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α₁ α₂ β₁ β₂ : D} (h₁ : β₁ ≤ α₁) (h₂ : β₂ ≤ α₂) (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {x₁ : G α₁} {x₂ : G α₂} (hx : (x₁ : S) = (x₂ : S)) :
    (H.phi h₁ x₁ : S) = (H.phi h₂ x₂ : S) := by subst hα; subst hβ; cases Subtype.ext hx; rfl

private lemma psi_coe_congr (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α₁ α₂ β₁ β₂ : D} (h₁ : β₁ ≤ α₁) (h₂ : β₂ ≤ α₂) (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {y₁ : G β₁} {y₂ : G β₂} (hy : (y₁ : S) = (y₂ : S)) :
    (H.psi h₁ y₁ : S) = (H.psi h₂ y₂ : S) := by subst hα; subst hβ; cases Subtype.ext hy; rfl

private lemma phi_fiberId (H : StrongDistributiveLatticeOfGroupSemirings G) {α β : D} (h : β ≤ α) :
    (H.phi h ⟨H.fiberId α, H.fiberId_mem α⟩ : S) = H.fiberId β :=
  congrArg Subtype.val ((H.isGroupSemiring α).map_id (H.isGroupSemiring β) (H.phi h).toMulHom)

private lemma psi_fiberId (H : StrongDistributiveLatticeOfGroupSemirings G) {α β : D} (h : β ≤ α) :
    (H.psi h ⟨H.fiberId β, H.fiberId_mem β⟩ : S) = H.fiberId α :=
  congrArg Subtype.val ((H.isGroupSemiring β).map_id (H.isGroupSemiring α) (H.psi h).toMulHom)

/-- Simplification of addition: `x + y = ψ_{α, α ⊔ β}(x)`. -/
theorem add_eq_psi_left (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} {x y : S} (hx : x ∈ G α) (hy : y ∈ G β) :
    x + y = (H.psi (le_sup_left : α ≤ α ⊔ β) ⟨x, hx⟩ : S) := by
  rw [H.add_eq hx hy]
  exact H.add_eq_left_of_mem (H.psi (le_sup_left : α ≤ α ⊔ β) ⟨x, hx⟩).2
    (H.psi (le_sup_right : β ≤ α ⊔ β) ⟨y, hy⟩).2

/-- Part (i) (multiplicative): for `β ≤ α`, `e_α * e_β = e_β`. -/
theorem fiberId_mul_of_le (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) : H.fiberId α * H.fiberId β = H.fiberId β := by
  rw [H.mul_eq (H.fiberId_mem α) (H.fiberId_mem β), H.phi_fiberId, H.phi_fiberId,
    H.fiberId_mul (H.fiberId_mem _), inf_eq_right.mpr h]

/-- Part (i) (additive): for `β ≤ α`, `e_α + e_β = e_α`. -/
theorem fiberId_add_of_le (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) : H.fiberId α + H.fiberId β = H.fiberId α := by
  rw [H.add_eq_psi_left (H.fiberId_mem α) (H.fiberId_mem β),
    H.psi_fiberId (le_sup_left : α ≤ α ⊔ β), sup_eq_left.mpr h]

/-- Part (ii): for `x ∈ G_α` and `y, y' ∈ G_β`, `x + y = x + y'`. -/
theorem add_eq_of_mem (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} {x y y' : S} (hx : x ∈ G α) (hy : y ∈ G β) (hy' : y' ∈ G β) : x + y = x + y' := by
  rw [H.add_eq_psi_left hx hy, H.add_eq_psi_left hx hy']

/-- Part (iii) (downward map): for `β ≤ α` and `x ∈ G_α`, `φ_{α,β}(x) = x * e_β`. -/
theorem phi_apply_coe (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) {x : S} (hx : x ∈ G α) :
    (H.phi h ⟨x, hx⟩ : S) = x * H.fiberId β := by
  have hm := H.mul_eq hx (H.fiberId_mem β)
  rw [H.phi_coe_congr (inf_le_left : α ⊓ β ≤ α) h rfl (inf_eq_right.mpr h) rfl,
    H.phi_fiberId (inf_le_right : α ⊓ β ≤ β)] at hm
  have hfb : H.fiberId (α ⊓ β) = H.fiberId β := by rw [inf_eq_right.mpr h]
  rw [hm, hfb, H.mul_fiberId (H.phi h ⟨x, hx⟩).2]

/-- Part (iii) (left-multiplied form): for `β ≤ α` and `x ∈ G_α`, `φ_{α,β}(x) = e_β * x`. -/
theorem phi_apply_coe_left (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) {x : S} (hx : x ∈ G α) :
    (H.phi h ⟨x, hx⟩ : S) = H.fiberId β * x := by
  have hm := H.mul_eq (H.fiberId_mem β) hx
  rw [H.phi_coe_congr (inf_le_right : β ⊓ α ≤ α) h rfl (inf_eq_left.mpr h) rfl,
    H.phi_fiberId (inf_le_left : β ⊓ α ≤ β)] at hm
  have hfb : H.fiberId (β ⊓ α) = H.fiberId β := by rw [inf_eq_left.mpr h]
  rw [hm, hfb, H.fiberId_mul (H.phi h ⟨x, hx⟩).2]

/-- Part (iii) (upward map): for `β ≤ α` and `y ∈ G_β`, `ψ_{β,α}(y) = y + e_α`. -/
theorem psi_apply_coe (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) {y : S} (hy : y ∈ G β) :
    (H.psi h ⟨y, hy⟩ : S) = y + H.fiberId α := by
  rw [H.add_eq_psi_left hy (H.fiberId_mem α)]
  exact H.psi_coe_congr h (le_sup_left : β ≤ β ⊔ α) (sup_eq_right.mpr h).symm rfl rfl

/-- Part (iv): functoriality `φ_{β,γ}(φ_{α,β}(x)) = φ_{α,γ}(x)` for `γ ≤ β ≤ α`. -/
theorem phi_comp_apply (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β γ : D} (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : G α) :
    H.phi h₂ (H.phi h₁ x) = H.phi (h₂.trans h₁) x := H.phi_comp h₁ h₂ x

/-- Part (iv) (idempotent form): `(x * e_β) * e_γ = x * e_γ` for `γ ≤ β ≤ α`. -/
theorem mul_fiberId_mul_fiberId (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β γ : D} (_ : β ≤ α) (h₂ : γ ≤ β) {x : S} (_ : x ∈ G α) :
    (x * H.fiberId β) * H.fiberId γ = x * H.fiberId γ := by
  rw [mul_assoc, H.fiberId_mul_of_le h₂]

/-- Part (v) (left inverse): `ψ_{β,α}(φ_{α,β}(x)) = x` for `β ≤ α`. -/
theorem psi_phi_cancel (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) (x : G α) : H.psi h (H.phi h x) = x := by
  apply Subtype.ext
  rw [H.psi_apply_coe h (H.phi h x).2, H.phi_apply_coe h x.2]
  have hxβ : x.1 * H.fiberId β ∈ G β := by
    simpa only [inf_eq_right.mpr h] using H.partition.mul_mem x.2 (H.fiberId_mem β)
  calc (x.1 * H.fiberId β) + H.fiberId α
      = (x.1 * H.fiberId β) + (x.1 * H.fiberId α) := by
        rw [H.add_eq_of_mem hxβ (H.fiberId_mem α) x.2, H.mul_fiberId x.2]
    _ = x.1 * (H.fiberId β + H.fiberId α) := (left_distrib _ _ _).symm
    _ = x.1 := by rw [H.fiberId_add_fiberId, sup_eq_right.mpr h, H.mul_fiberId x.2]

/-- Part (v) (right inverse): `φ_{α,β}(ψ_{β,α}(y)) = y` for `β ≤ α`. -/
theorem phi_psi_cancel (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) (y : G β) : H.phi h (H.psi h y) = y := by
  apply Subtype.ext
  rw [H.phi_apply_coe h (H.psi h y).2, H.psi_apply_coe h y.2, right_distrib,
    H.mul_fiberId y.2, H.fiberId_mul_of_le h, H.add_eq_left_of_mem y.2 (H.fiberId_mem β)]

/-- Part (v): for `β ≤ α`, `φ_{α,β} : G_α ≃+* G_β` is a semiring isomorphism with inverse
`ψ_{β,α}`. -/
def phiRingEquiv (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) : G α ≃+* G β :=
  RingEquiv.ofSemiringHomInverse (H.phi h) (H.psi h) (H.psi_phi_cancel h) (H.phi_psi_cancel h)
@[simp, grind =] lemma phiRingEquiv_apply (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) (x : G α) : H.phiRingEquiv h x = H.phi h x := rfl
@[simp, grind =] lemma phiRingEquiv_symm_apply (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) (y : G β) : (H.phiRingEquiv h).symm y = H.psi h y := rfl
theorem phi_bijective (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) : Function.Bijective (H.phi h) := (H.phiRingEquiv h).bijective
theorem psi_bijective (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β : D} (h : β ≤ α) : Function.Bijective (H.psi h) := (H.phiRingEquiv h).symm.bijective

/-- Mutual isomorphism of all fibers: any two fibers `G_α` and `G_β` are isomorphic. -/
def fiberRingEquiv (H : StrongDistributiveLatticeOfGroupSemirings G) (α β : D) : G α ≃+* G β :=
  (H.phiRingEquiv (le_sup_left : α ≤ α ⊔ β)).symm.trans
    (H.phiRingEquiv (le_sup_right : β ≤ α ⊔ β))
theorem nonempty_fiberRingEquiv (H : StrongDistributiveLatticeOfGroupSemirings G) (α β : D) :
    Nonempty (G α ≃+* G β) := ⟨H.fiberRingEquiv α β⟩

/-- Part (vi): `ψ_{γ,β}(φ_{α,γ}(x)) = φ_{δ,β}(ψ_{α,δ}(x))` for `γ ≤ α ⊓ β` and
`α ⊔ β ≤ δ`. -/
theorem comm_of_le (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β γ δ : D} (hδ : α ⊔ β ≤ δ) (hγ : γ ≤ α ⊓ β) (x : G α) :
    H.psi (hγ.trans inf_le_right) (H.phi (hγ.trans inf_le_left) x) =
      H.phi (le_sup_right.trans hδ) (H.psi (le_sup_left.trans hδ) x) := by
  have h1 : H.phi (hγ.trans inf_le_right)
      (H.phi (le_sup_right.trans hδ) (H.psi (le_sup_left.trans hδ) x)) =
      H.phi (hγ.trans inf_le_left) x := by
    rw [H.phi_comp (le_sup_right.trans hδ) (hγ.trans inf_le_right),
      ← H.phi_comp (le_sup_left.trans hδ) (hγ.trans inf_le_left), H.phi_psi_cancel]
  calc H.psi (hγ.trans inf_le_right) (H.phi (hγ.trans inf_le_left) x)
      = H.psi (hγ.trans inf_le_right) (H.phi (hγ.trans inf_le_right)
          (H.phi (le_sup_right.trans hδ) (H.psi (le_sup_left.trans hδ) x))) := by rw [h1]
    _ = H.phi (le_sup_right.trans hδ) (H.psi (le_sup_left.trans hδ) x) := H.psi_phi_cancel _ _

private lemma add_add_coe (H : StrongDistributiveLatticeOfGroupSemirings G)
    {α β γ : D} {x y z : S} (hx : x ∈ G α) (hy : y ∈ G β) (hz : z ∈ G γ) :
    (x + y) + z = (H.psi ((le_sup_left : α ≤ α ⊔ β).trans
      (le_sup_left : α ⊔ β ≤ (α ⊔ β) ⊔ γ)) ⟨x, hx⟩ : S) := by
  have hxy := H.partition.add_mem hx hy
  rw [H.add_eq_psi_left hxy hz, H.psi_coe_congr (le_sup_left : α ⊔ β ≤ (α ⊔ β) ⊔ γ)
    (le_sup_left : α ⊔ β ≤ (α ⊔ β) ⊔ γ) rfl rfl (H.add_eq_psi_left hx hy)]
  exact congrArg Subtype.val (H.psi_comp (le_sup_left : α ≤ α ⊔ β)
    (le_sup_left : α ⊔ β ≤ (α ⊔ β) ⊔ γ) ⟨x, hx⟩)

/-- Every strong distributive lattice of group semirings has a left normal band additive semigroup:
`x + x = x` and `x + y + z = x + z + y`. -/
theorem isLeftNormalBand_additive (H : StrongDistributiveLatticeOfGroupSemirings G) :
    (∀ x : S, x + x = x) ∧ ∀ x y z : S, x + y + z = x + z + y := by
  refine ⟨fun x ↦ H.add_eq_left_of_mem (IsDistributiveLatticePartition.mem_idxOf H.partition x)
    (IsDistributiveLatticePartition.mem_idxOf H.partition x), fun x y z ↦ ?_⟩
  have hx := IsDistributiveLatticePartition.mem_idxOf H.partition x
  have hy := IsDistributiveLatticePartition.mem_idxOf H.partition y
  have hz := IsDistributiveLatticePartition.mem_idxOf H.partition z
  rw [H.add_add_coe hx hy hz, H.add_add_coe hx hz hy]
  exact H.psi_coe_congr _ _ (sup_right_comm _ _ _) rfl rfl

/-- Every strong distributive lattice of group semirings has a normal band additive semigroup. -/
theorem isNormalBand_additive (H : StrongDistributiveLatticeOfGroupSemirings G) :
    Semigroup.IsNormalBand (Multiplicative S) :=
  ⟨fun a ↦ H.isLeftNormalBand_additive.1 (Multiplicative.toAdd a), fun a b c ↦ by
    apply Multiplicative.toAdd.injective
    change ((Multiplicative.toAdd a + Multiplicative.toAdd b) + Multiplicative.toAdd c) +
      Multiplicative.toAdd a =
      ((Multiplicative.toAdd a + Multiplicative.toAdd c) + Multiplicative.toAdd b) +
        Multiplicative.toAdd a
    rw [H.isLeftNormalBand_additive.2 (Multiplicative.toAdd a) (Multiplicative.toAdd b)
      (Multiplicative.toAdd c)]⟩
end StrongDistributiveLatticeOfGroupSemirings

private noncomputable def strongStructureOfRightAddIndep {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] {G : D → SubsemiringSet S}
    (hG : IsDistributiveLatticeOfGroupSemirings G)
    (hadd : ∀ ⦃α β : D⦄ ⦃x y y' : S⦄, x ∈ G α → y ∈ G β → y' ∈ G β → x + y = x + y') :
    StrongDistributiveLatticeOfGroupSemirings G := by
  let SGrp := hG.isSemilatticeOfGroups; let hM := SGrp.isMonoidDecomp
  have hid_eq : ∀ γ, hM.id γ = hG.fiberId γ := fun γ ↦ (hM.id_unique
    ⟨(Semigroup.SemilatticeDecomp.fiber_ofPartition SGrp.1 γ).symm ▸ hG.fiberId_mem γ,
     fun a ha ↦ by rw [Semigroup.SemilatticeDecomp.fiber_ofPartition] at ha
                   exact ⟨hG.fiberId_mul ha, hG.mul_fiberId ha⟩⟩).symm
  let φ : ∀ ⦃α β : D⦄, β ≤ α → SemiringHom (G α) (G β) := fun α β h ↦
    { toFun := fun x ↦ ⟨x.1 * hG.fiberId β, by
        simpa only [inf_eq_right.mpr h] using hG.1.mul_mem x.2 (hG.fiberId_mem β)⟩
      map_mul' := fun x y ↦ Subtype.ext <| by
        calc (x.1 * y.1) * hG.fiberId β
            = (x.1 * y.1) * (hG.fiberId β * hG.fiberId β) := by
              rw [(hG.fiberId_isIdempotentElem β).eq]
          _ = x.1 * (y.1 * hG.fiberId β) * hG.fiberId β := by simp only [mul_assoc]
          _ = x.1 * (hG.fiberId β * y.1) * hG.fiberId β := by rw [← hid_eq β, hM.mul_id_comm y.1 β]
          _ = (x.1 * hG.fiberId β) * (y.1 * hG.fiberId β) := by simp only [mul_assoc]
      map_add' := fun x y ↦ Subtype.ext <| by
        have hm₁ : x.1 * hG.fiberId β ∈ G β := by
          simpa only [inf_eq_right.mpr h] using hG.1.mul_mem x.2 (hG.fiberId_mem β)
        have hm₂ : y.1 * hG.fiberId β ∈ G β := by
          simpa only [inf_eq_right.mpr h] using hG.1.mul_mem y.2 (hG.fiberId_mem β)
        change (x.1 + y.1) * hG.fiberId β = x.1 * hG.fiberId β + y.1 * hG.fiberId β
        rw [hG.add_eq_left_of_mem x.2 y.2, hG.add_eq_left_of_mem hm₁ hm₂] }
  have hleft : ∀ ⦃α β : D⦄ (h : β ≤ α) (x : G α), (φ h x : S) + hG.fiberId α = x.1 :=
    fun α β h x ↦ by
      have hxβ : x.1 * hG.fiberId β ∈ G β := by
        simpa only [inf_eq_right.mpr h] using hG.1.mul_mem x.2 (hG.fiberId_mem β)
      change (x.1 * hG.fiberId β) + hG.fiberId α = x.1
      calc (x.1 * hG.fiberId β) + hG.fiberId α
          = (x.1 * hG.fiberId β) + (x.1 * hG.fiberId α) := by
            rw [hadd hxβ (hG.fiberId_mem α) x.2, hG.mul_fiberId x.2]
        _ = x.1 * (hG.fiberId β + hG.fiberId α) := (left_distrib _ _ _).symm
        _ = x.1 := by rw [hG.fiberId_add_fiberId, sup_eq_right.mpr h, hG.mul_fiberId x.2]
  have hright : ∀ ⦃α β : D⦄ (h : β ≤ α) (y : G β),
      ((y.1 + hG.fiberId α) * hG.fiberId β) = y.1 := fun α β h y ↦ by
    rw [right_distrib, hG.mul_fiberId y.2, hG.fiberId_mul_fiberId, inf_eq_right.mpr h,
      hG.add_eq_left_of_mem y.2 (hG.fiberId_mem β)]
  let ψFun : ∀ ⦃α β : D⦄, β ≤ α → G β → G α := fun α β h y ↦
    ⟨y.1 + hG.fiberId α, by
      simpa only [sup_eq_right.mpr h] using hG.1.add_mem y.2 (hG.fiberId_mem α)⟩
  have hL : ∀ ⦃α β : D⦄ (h : β ≤ α) (x : G α), ψFun h (φ h x) = x :=
    fun α β h x ↦ Subtype.ext (hleft h x)
  have hR : ∀ ⦃α β : D⦄ (h : β ≤ α) (y : G β), φ h (ψFun h y) = y :=
    fun α β h y ↦ Subtype.ext (hright h y)
  let ψ : ∀ ⦃α β : D⦄, β ≤ α → SemiringHom (G β) (G α) := fun α β h ↦
    { toFun := ψFun h
      map_mul' := fun y₁ y₂ ↦
        calc ψFun h (y₁ * y₂) = ψFun h (φ h (ψFun h y₁ * ψFun h y₂)) := by
              rw [(φ h).map_mul, hR h y₁, hR h y₂]
          _ = ψFun h y₁ * ψFun h y₂ := hL h _
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change (y₁.1 + y₂.1) + hG.fiberId α = (y₁.1 + hG.fiberId α) + (y₂.1 + hG.fiberId α)
        rw [hG.add_eq_left_of_mem y₁.2 y₂.2, hG.add_eq_left_of_mem (ψFun h y₁).2 (ψFun h y₂).2] }
  have hcomp : ∀ ⦃α β γ : D⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : G α),
      φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x := fun α β γ h₁ h₂ x ↦ Subtype.ext <| by
    change (x.1 * hG.fiberId β) * hG.fiberId γ = x.1 * hG.fiberId γ
    rw [mul_assoc, hG.fiberId_mul_fiberId, inf_eq_right.mpr h₂]
  refine
    { partition := hG.1, phi := φ, psi := ψ
      phi_refl := fun α x ↦ Subtype.ext (hG.mul_fiberId x.2), phi_comp := hcomp
      psi_refl := fun α x ↦ Subtype.ext (hG.add_eq_left_of_mem x.2 (hG.fiberId_mem α))
      psi_comp := fun α β γ h₁ h₂ x ↦ Subtype.ext <| by
        change (x.1 + hG.fiberId β) + hG.fiberId α = x.1 + hG.fiberId α
        rw [add_assoc, hG.fiberId_add_fiberId, sup_eq_right.mpr h₂]
      comm := fun α β δ hδ x ↦ by
        have h1 : φ inf_le_right (φ (le_sup_right.trans hδ) (ψ (le_sup_left.trans hδ) x)) =
            φ inf_le_left x := by
          rw [hcomp (le_sup_right.trans hδ) inf_le_right,
            ← hcomp (le_sup_left.trans hδ) inf_le_left]
          exact congrArg (φ inf_le_left) (hR (le_sup_left.trans hδ) x)
        calc ψ inf_le_right (φ inf_le_left x)
            = ψ inf_le_right (φ inf_le_right
                (φ (le_sup_right.trans hδ) (ψ (le_sup_left.trans hδ) x))) := by rw [h1]
          _ = φ (le_sup_right.trans hδ) (ψ (le_sup_left.trans hδ) x) := hL inf_le_right _
      mul_eq := fun α β x y hx hy ↦ by
        let γ := α ⊓ β; have hxy := hG.1.mul_mem hx hy
        change x * y = (x * hG.fiberId γ) * (y * hG.fiberId γ)
        calc x * y = (x * y) * hG.fiberId γ := (hG.mul_fiberId hxy).symm
          _ = (x * y) * (hG.fiberId γ * hG.fiberId γ) := by
              rw [(hG.fiberId_isIdempotentElem γ).eq]
          _ = x * (y * hG.fiberId γ) * hG.fiberId γ := by simp only [mul_assoc]
          _ = x * (hG.fiberId γ * y) * hG.fiberId γ := by rw [← hid_eq γ, hM.mul_id_comm y γ]
          _ = (x * hG.fiberId γ) * (y * hG.fiberId γ) := by simp only [mul_assoc]
      add_eq := fun α β x y hx hy ↦ by
        change x + y = (x + hG.fiberId (α ⊔ β)) + (y + hG.fiberId (α ⊔ β))
        have hxsup : x + hG.fiberId (α ⊔ β) ∈ G (α ⊔ β) := by
          simpa only [sup_eq_right.mpr (le_sup_left : α ≤ α ⊔ β)] using
            hG.1.add_mem hx (hG.fiberId_mem (α ⊔ β))
        have hysup : y + hG.fiberId (α ⊔ β) ∈ G (α ⊔ β) := by
          simpa only [sup_eq_right.mpr (le_sup_right : β ≤ α ⊔ β)] using
            hG.1.add_mem hy (hG.fiberId_mem (α ⊔ β))
        rw [hG.add_eq_left_of_mem hxsup hysup]
        calc x + y = (x + hG.fiberId α) + hG.fiberId β := by
              rw [hadd hx hy (hG.fiberId_mem β), hG.add_eq_left_of_mem hx (hG.fiberId_mem α)]
          _ = x + hG.fiberId (α ⊔ β) := by rw [add_assoc, hG.fiberId_add_fiberId]
      isGroupSemiring := hG.2 }

/-- **Four-way characterization of strong distributive lattices of group semirings**: for a
distributive lattice of group semirings `S = ⋃_{α ∈ D} G_α`, the following are equivalent:
1. `G` is a strong distributive lattice of group semirings;
2. right-summand fiber invariance holds (`x + y = x + y'` for `x ∈ G_α` and `y, y' ∈ G_β`);
3. `(S, +)` is a left normal band (`x + x = x` and `x + y + z = x + z + y`);
4. `(S, +)` is a normal band (`Semigroup.IsNormalBand (Multiplicative S)`). -/
theorem isStrongDistributiveLatticeOfGroupSemirings_tfae {S D : Type*} [SemigroupSemiring S]
    [DistribLattice D] {G : D → SubsemiringSet S}
    (hG : IsDistributiveLatticeOfGroupSemirings G) :
    List.TFAE
      [IsStrongDistributiveLatticeOfGroupSemirings G,
       ∀ ⦃α β : D⦄ ⦃x y y' : S⦄, x ∈ G α → y ∈ G β → y' ∈ G β → x + y = x + y',
       (∀ x : S, x + x = x) ∧ ∀ x y z : S, x + y + z = x + z + y,
       Semigroup.IsNormalBand (Multiplicative S)] := by
  tfae_have 1 → 2 := fun h ↦
    let ⟨H⟩ := isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty.mp h
    fun _ _ _ _ _ hx hy hy' ↦ H.add_eq_of_mem hx hy hy'
  tfae_have 2 → 1 := fun hadd ↦
    isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty.mpr
      ⟨strongStructureOfRightAddIndep hG hadd⟩
  tfae_have 1 → 3 := fun h ↦
    let ⟨H⟩ := isStrongDistributiveLatticeOfGroupSemirings_iff_nonempty.mp h
    H.isLeftNormalBand_additive
  tfae_have 3 → 4 := fun hLN ↦ ⟨fun a ↦ hLN.1 (Multiplicative.toAdd a), fun a b c ↦ by
    apply Multiplicative.toAdd.injective
    change ((Multiplicative.toAdd a + Multiplicative.toAdd b) + Multiplicative.toAdd c) +
      Multiplicative.toAdd a =
      ((Multiplicative.toAdd a + Multiplicative.toAdd c) + Multiplicative.toAdd b) +
        Multiplicative.toAdd a
    rw [hLN.2 (Multiplicative.toAdd a) (Multiplicative.toAdd b) (Multiplicative.toAdd c)]⟩
  tfae_have 4 → 2 := fun hNB _ _ x y y' _ hy hy' ↦ by
    have hL : Semigroup.GreenL (Multiplicative.ofAdd y) (Multiplicative.ofAdd y') :=
      hNB.isBand.greenL_iff.mpr ⟨hG.add_eq_left_of_mem hy hy', hG.add_eq_left_of_mem hy' hy⟩
    exact @Semigroup.IsNormalBand.mul_eq_of_greenL (Multiplicative S) _ hNB
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) (Multiplicative.ofAdd y') hL
  tfae_finish

/-- A distributive lattice of group semirings is strong iff addition depends only on the fiber of
the right summand (`x + y = x + y'` for `y, y' ∈ G_β`). -/
theorem isStrongDistributiveLatticeOfGroupSemirings_iff_add_right_indep {S D : Type*}
    [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}
    (hG : IsDistributiveLatticeOfGroupSemirings G) :
    IsStrongDistributiveLatticeOfGroupSemirings G ↔
      ∀ ⦃α β : D⦄ ⦃x y y' : S⦄, x ∈ G α → y ∈ G β → y' ∈ G β → x + y = x + y' :=
  (isStrongDistributiveLatticeOfGroupSemirings_tfae hG).out 1 2

/-- A distributive lattice of group semirings is strong iff `(S, +)` is a left normal band. -/
theorem isStrongDistributiveLatticeOfGroupSemirings_iff_leftNormalBand {S D : Type*}
    [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}
    (hG : IsDistributiveLatticeOfGroupSemirings G) :
    IsStrongDistributiveLatticeOfGroupSemirings G ↔
      (∀ x : S, x + x = x) ∧ ∀ x y z : S, x + y + z = x + z + y :=
  (isStrongDistributiveLatticeOfGroupSemirings_tfae hG).out 1 3

/-- A distributive lattice of group semirings is strong iff `(S, +)` is a normal band. -/
theorem isStrongDistributiveLatticeOfGroupSemirings_iff_isNormalBand {S D : Type*}
    [SemigroupSemiring S] [DistribLattice D] {G : D → SubsemiringSet S}
    (hG : IsDistributiveLatticeOfGroupSemirings G) :
    IsStrongDistributiveLatticeOfGroupSemirings G ↔ Semigroup.IsNormalBand (Multiplicative S) :=
  (isStrongDistributiveLatticeOfGroupSemirings_tfae hG).out 1 4

end DistributiveLatticeOfGroupSemirings

end Papers.arxiv_2402_10103
