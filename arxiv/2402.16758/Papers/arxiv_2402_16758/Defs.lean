module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.Tactic.Abel

/-!
# Partial Ordered Actions of Ordered Groupoids on Rings

Core definitions and basic identities from Section 2 of Lautenschlaeger and Tamusiunas
(`arXiv:2402.16758`), stated on `CategoryTheory.PartialGroupoid`,
`CategoryTheory.PartialGroupoid.IsOrderedGroupoid`, `NonUnitalRing`, and `NonUnitalSubring`.

## Main declarations
- `Papers.arxiv_2402_16758.PartialGroupoidAction`: partial groupoid action
  $\alpha = (A_g, \alpha_g)_{g \in \mathcal{G}}$ on a possibly non-unital associative ring $A$.
- `Papers.arxiv_2402_16758.PartialOrderedAction`: partial ordered action (P.O. action)
  satisfying monotonicity along the partial order of $\mathcal{G}$.
- `Papers.arxiv_2402_16758.PartialOrderedAction.carrier_eq_bot_of_inf_eq_bot`: orthogonality
  collapse on common lower bounds of identities.
- `Papers.arxiv_2402_16758.PartialGroupoidAction.actVal_inv_actVal`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.mem_inf_mul_iff`: Bagio–Paques basic
  identities for partial groupoid actions.
- `Papers.arxiv_2402_16758.PartialGroupoidAction.IsRingUnit`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.IsPreunital`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.IsUnital`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.isUnital_iff_centralIdempotentGen`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.HasLocalUnits`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.IsIdempotentRing`.
- `Papers.arxiv_2402_16758.POActionEquiv`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.IsGlobal`,
  `Papers.arxiv_2402_16758.PartialGroupoidAction.IsGlobal.isUnital_iff_isPreunital`.

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 2, Definition 2.1 (`\label{par-groupoid}`, lines 102–116): `PartialGroupoidAction`,
    `PartialOrderedAction`.
  - Section 2, Remark 2.2 (lines 119–123): `PartialOrderedAction.carrier_eq_bot_of_inf_eq_bot`.
  - Section 2, Bagio–Paques Lemma 1.1 (`\label{propriedadesacpargrp}`, lines 125–129):
    `PartialGroupoidAction.actVal_inv_actVal`, `PartialGroupoidAction.actVal_actVal_inv`,
    `PartialGroupoidAction.mem_inf_mul_iff`.
  - Section 2, unital/preunital/local-units/equivalence/global definitions & remarks
    (lines 131–143): `IsPreunital`, `IsUnital`, `isUnital_iff_centralIdempotentGen`,
    `HasLocalUnits`, `hasLocalUnits_of_isPreunital`, `POActionEquiv`, `IsGlobal`,
    `IsGlobal.isUnital_iff_isPreunital`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v w z

/-! ### 1. Partial Groupoid Actions and Partial Ordered Actions -/

/-- A *partial groupoid action* $\alpha = (A_g, \alpha_g)_{g \in \mathcal{G}}$ of a partial
groupoid `𝒢` on an associative (not necessarily unital) ring `A`. -/
structure PartialGroupoidAction {G : Type u} (𝒢 : PartialGroupoid G)
    (A : Type v) [NonUnitalRing A] where
  /-- Ideal/subring $A_g \subseteq A$ associated to each element $g \in \mathcal{G}$. -/
  carrier : G → NonUnitalSubring A
  /-- Ring isomorphism $\alpha_g : A_{g^{-1}} \simeq+* A_g$ for each $g \in \mathcal{G}$. -/
  act : ∀ g : G, carrier (𝒢.inv g) ≃+* carrier g
  /-- $A_{r(g)}$ is a two-sided ideal of $A$ for all $g \in \mathcal{G}$. -/
  ran_ideal : ∀ g : G, ∀ ⦃x a : A⦄, a ∈ carrier (𝒢.ran g) →
    x * a ∈ carrier (𝒢.ran g) ∧ a * x ∈ carrier (𝒢.ran g)
  /-- $A_g \subseteq A_{r(g)}$ for all $g \in \mathcal{G}$. -/
  le_ran : ∀ g : G, carrier g ≤ carrier (𝒢.ran g)
  /-- $A_g$ is a two-sided ideal of $A_{r(g)}$ for all $g \in \mathcal{G}$. -/
  ideal_ran : ∀ g : G, ∀ ⦃x a : A⦄, x ∈ carrier (𝒢.ran g) → a ∈ carrier g →
    x * a ∈ carrier g ∧ a * x ∈ carrier g
  /-- Identity arrows act as the identity map on $A_e$. -/
  act_id : ∀ ⦃e : G⦄, 𝒢.IsIdentity e → ∀ (a : carrier (𝒢.inv e)), (act e a : A) = a
  /-- Additive generation $A = \sum_{e \in \mathcal{G}_0} A_e$. -/
  iSup_identities : (⨆ (e : G) (_ : 𝒢.IsIdentity e), (carrier e).toAddSubgroup) = ⊤
  /-- Domain compatibility $\alpha_h^{-1}(A_{g^{-1}} \cap A_h) \subseteq A_{(gh)^{-1}}$ on
  composable pairs. -/
  preimage_subset : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h) ⦃a : A⦄ (ha : a ∈ carrier (𝒢.inv h)),
    (act h ⟨a, ha⟩ : A) ∈ carrier (𝒢.inv g) → a ∈ carrier (𝒢.inv (𝒢.mul g h hgh))
  /-- Partial composition law $\alpha_g(\alpha_h(a)) = \alpha_{gh}(a)$ on
  $\alpha_h^{-1}(A_{g^{-1}} \cap A_h)$. -/
  act_comp : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h) ⦃a : A⦄ (ha : a ∈ carrier (𝒢.inv h))
    (hha : (act h ⟨a, ha⟩ : A) ∈ carrier (𝒢.inv g)) (hgha : a ∈ carrier (𝒢.inv (𝒢.mul g h hgh))),
    (act g ⟨(act h ⟨a, ha⟩ : A), hha⟩ : A) = (act (𝒢.mul g h hgh) ⟨a, hgha⟩ : A)

/-- A *partial ordered action* (P.O. action) of a partially ordered groupoid `𝒢` on `A` is a
partial groupoid action whose domain ideals and partial ring isomorphisms are monotone along
the partial order of `𝒢`. -/
structure PartialOrderedAction {G : Type u} (𝒢 : PartialGroupoid G) [PartialOrder G]
    (A : Type v) [NonUnitalRing A] extends PartialGroupoidAction 𝒢 A where
  /-- Monotonicity of domain/range subrings: $g \le h \implies A_g \subseteq A_h$. -/
  carrier_mono : ∀ ⦃g h : G⦄, g ≤ h → carrier g ≤ carrier h
  /-- Compatibility of partial isomorphisms: $g \le h \implies \alpha_g = \alpha_h|_{A_{g^{-1}}}$.
  -/
  act_mono : ∀ ⦃g h : G⦄, g ≤ h → ∀ ⦃a : A⦄ (hag : a ∈ carrier (𝒢.inv g))
    (hah : a ∈ carrier (𝒢.inv h)), (act g ⟨a, hag⟩ : A) = (act h ⟨a, hah⟩ : A)

namespace PartialGroupoidAction

section Basic

variable {G : Type u} {𝒢 : PartialGroupoid G} {A : Type v} [NonUnitalRing A]
  (α : PartialGroupoidAction 𝒢 A)

lemma mem_inv_inv {g : G} {a : A} (ha : a ∈ α.carrier g) :
    a ∈ α.carrier (𝒢.inv (𝒢.inv g)) := by
  rw [𝒢.inv_inv]; exact ha

/-- Evaluate $\alpha_g(a) \in A_g$ on an element $a \in A_{g^{-1}}$ with explicit proof `ha`. -/
@[expose] def actVal (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g)) : A :=
  (α.act g ⟨a, ha⟩ : A)

lemma actVal_def (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g)) :
    α.actVal g a ha = (α.act g ⟨a, ha⟩ : A) := rfl

@[simp] lemma actVal_mem (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g)) :
    α.actVal g a ha ∈ α.carrier g :=
  (α.act g ⟨a, ha⟩).2

lemma actVal_congr {g : G} {a b : A} (hab : a = b) (ha : a ∈ α.carrier (𝒢.inv g))
    (hb : b ∈ α.carrier (𝒢.inv g)) : α.actVal g a ha = α.actVal g b hb := by
  subst hab; rfl

lemma actVal_heq {g h : G} (hgh : g = h) {a : A} (hag : a ∈ α.carrier (𝒢.inv g))
    (hah : a ∈ α.carrier (𝒢.inv h)) : α.actVal g a hag = α.actVal h a hah := by
  subst hgh; rfl

lemma actVal_injective (g : G) {a b : A} {ha : a ∈ α.carrier (𝒢.inv g)}
    {hb : b ∈ α.carrier (𝒢.inv g)} (h : α.actVal g a ha = α.actVal g b hb) : a = b :=
  congrArg Subtype.val ((α.act g).injective (Subtype.ext h))

@[simp] lemma actVal_zero (g : G) :
    α.actVal g 0 (α.carrier (𝒢.inv g)).zero_mem = 0 := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_zero (α.act g))

@[simp] lemma actVal_add (g : G) {a b : A} (ha : a ∈ α.carrier (𝒢.inv g))
    (hb : b ∈ α.carrier (𝒢.inv g)) :
    α.actVal g (a + b) ((α.carrier (𝒢.inv g)).add_mem ha hb) =
      α.actVal g a ha + α.actVal g b hb := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_add (α.act g) ⟨a, ha⟩ ⟨b, hb⟩)

@[simp] lemma actVal_neg (g : G) {a : A} (ha : a ∈ α.carrier (𝒢.inv g)) :
    α.actVal g (-a) ((α.carrier (𝒢.inv g)).neg_mem ha) = -α.actVal g a ha := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_neg (α.act g) ⟨a, ha⟩)

@[simp] lemma actVal_sub (g : G) {a b : A} (ha : a ∈ α.carrier (𝒢.inv g))
    (hb : b ∈ α.carrier (𝒢.inv g)) :
    α.actVal g (a - b) ((α.carrier (𝒢.inv g)).sub_mem ha hb) =
      α.actVal g a ha - α.actVal g b hb := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_sub (α.act g) ⟨a, ha⟩ ⟨b, hb⟩)

@[simp] lemma actVal_mul (g : G) {a b : A} (ha : a ∈ α.carrier (𝒢.inv g))
    (hb : b ∈ α.carrier (𝒢.inv g)) :
    α.actVal g (a * b) ((α.carrier (𝒢.inv g)).mul_mem ha hb) =
      α.actVal g a ha * α.actVal g b hb := by
  simp only [actVal_def]; exact congrArg Subtype.val (map_mul (α.act g) ⟨a, ha⟩ ⟨b, hb⟩)

@[simp] lemma actVal_id {e : G} (he : 𝒢.IsIdentity e) (a : A) (ha : a ∈ α.carrier (𝒢.inv e)) :
    α.actVal e a ha = a :=
  α.act_id he ⟨a, ha⟩

/-- Inclusion $A_{g^{-1}} \subseteq A_{d(g)}$ for all $g \in \mathcal{G}$. -/
lemma le_dom (g : G) : α.carrier (𝒢.inv g) ≤ α.carrier (𝒢.dom g) := by
  simpa only [𝒢.ran_inv] using α.le_ran (𝒢.inv g)

/-- Two-sided ideal property of $A_{d(g)}$ inside $A$ for all $g \in \mathcal{G}$. -/
lemma dom_ideal (g : G) {x a : A} (ha : a ∈ α.carrier (𝒢.dom g)) :
    x * a ∈ α.carrier (𝒢.dom g) ∧ a * x ∈ α.carrier (𝒢.dom g) := by
  have ha' : a ∈ α.carrier (𝒢.ran (𝒢.inv g)) := by simpa only [𝒢.ran_inv] using ha
  simpa only [𝒢.ran_inv] using α.ran_ideal (𝒢.inv g) ha'

/-- Inversion identity $\alpha_{g^{-1}}(\alpha_g(a)) = a$ for $a \in A_{g^{-1}}$. -/
@[simp] theorem actVal_inv_actVal (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g)) :
    α.actVal (𝒢.inv g) (α.actVal g a ha) (α.mem_inv_inv (α.actVal_mem g a ha)) = a := by
  have hcomp := 𝒢.comp_inv_self g
  have hha : α.actVal g a ha ∈ α.carrier (𝒢.inv (𝒢.inv g)) :=
    α.mem_inv_inv (α.actVal_mem g a ha)
  have hda : a ∈ α.carrier (𝒢.inv (𝒢.mul (𝒢.inv g) g hcomp)) :=
    α.preimage_subset hcomp ha hha
  have h1 := α.act_comp hcomp ha hha hda
  have hmul : 𝒢.mul (𝒢.inv g) g hcomp = 𝒢.dom g := 𝒢.mul_inv_self g hcomp
  have hda' : a ∈ α.carrier (𝒢.inv (𝒢.dom g)) := hmul ▸ hda
  exact h1.trans ((α.actVal_heq hmul hda hda').trans (α.act_id (𝒢.isIdentity_dom g) ⟨a, hda'⟩))

/-- Inversion identity $\alpha_g(\alpha_{g^{-1}}(b)) = b$ for $b \in A_g$. -/
@[simp] theorem actVal_actVal_inv (g : G) (b : A) (hb : b ∈ α.carrier g) :
    α.actVal g (α.actVal (𝒢.inv g) b (α.mem_inv_inv hb))
      (α.actVal_mem (𝒢.inv g) b (α.mem_inv_inv hb)) = b := by
  have hb' : b ∈ α.carrier (𝒢.inv (𝒢.inv g)) := α.mem_inv_inv hb
  simpa only [𝒢.inv_inv] using α.actVal_inv_actVal (𝒢.inv g) b hb'

private lemma actVal_mem_mul_of_mem_inf {g h : G} (hgh : 𝒢.Comp g h) {a : A}
    (hag : a ∈ α.carrier (𝒢.inv g)) (hah : a ∈ α.carrier h) :
    α.actVal g a hag ∈ α.carrier (𝒢.mul g h hgh) := by
  have ha' : α.actVal (𝒢.inv h) a (α.mem_inv_inv hah) ∈ α.carrier (𝒢.inv h) :=
    α.actVal_mem (𝒢.inv h) a (α.mem_inv_inv hah)
  have hact_a' : α.actVal h (α.actVal (𝒢.inv h) a (α.mem_inv_inv hah)) ha' = a :=
    α.actVal_actVal_inv h a hah
  have hmem_g : α.actVal h (α.actVal (𝒢.inv h) a (α.mem_inv_inv hah)) ha' ∈ α.carrier (𝒢.inv g) :=
    hact_a'.symm ▸ hag
  have hgha : α.actVal (𝒢.inv h) a (α.mem_inv_inv hah) ∈ α.carrier (𝒢.inv (𝒢.mul g h hgh)) :=
    α.preimage_subset hgh ha' hmem_g
  have h3 : α.actVal g (α.actVal h (α.actVal (𝒢.inv h) a (α.mem_inv_inv hah)) ha') hmem_g =
      α.actVal (𝒢.mul g h hgh) (α.actVal (𝒢.inv h) a (α.mem_inv_inv hah)) hgha :=
    α.act_comp hgh ha' hmem_g hgha
  have hcongr : α.actVal g (α.actVal h (α.actVal (𝒢.inv h) a (α.mem_inv_inv hah)) ha') hmem_g =
      α.actVal g a hag := α.actVal_congr hact_a' hmem_g hag
  rw [← hcongr, h3]
  exact α.actVal_mem (𝒢.mul g h hgh) _ hgha

/-- Intersection image identity $\alpha_g(A_{g^{-1}} \cap A_h) = A_g \cap A_{gh}$ for
composable $(g, h) \in \mathcal{G}_2$. -/
theorem mem_inf_mul_iff {g h : G} (hgh : 𝒢.Comp g h) {b : A} :
    b ∈ α.carrier g ⊓ α.carrier (𝒢.mul g h hgh) ↔
      ∃ (hb : b ∈ α.carrier g),
        α.actVal (𝒢.inv g) b (α.mem_inv_inv hb) ∈ α.carrier (𝒢.inv g) ⊓ α.carrier h := by
  constructor
  · rintro ⟨hbg, hbgh⟩
    refine ⟨hbg, α.actVal_mem (𝒢.inv g) b (α.mem_inv_inv hbg), ?_⟩
    have hcomp : 𝒢.Comp (𝒢.inv g) (𝒢.mul g h hgh) :=
      𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, 𝒢.ran_mul])
    have hb_inv : b ∈ α.carrier (𝒢.inv (𝒢.inv g)) := α.mem_inv_inv hbg
    have hmem := α.actVal_mem_mul_of_mem_inf hcomp hb_inv hbgh
    have hmul : 𝒢.mul (𝒢.inv g) (𝒢.mul g h hgh) hcomp = h := by
      have hassoc := 𝒢.mul_assoc (𝒢.comp_inv_self g) hgh
      have hid : 𝒢.mul (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) h
          (𝒢.comp_mul_left (𝒢.comp_inv_self g) hgh) = h := by
        simp only [𝒢.mul_inv_self, 𝒢.mul_left_of_isIdentity (𝒢.isIdentity_dom g)]
      exact hassoc.trans hid
    exact hmul ▸ hmem
  · rintro ⟨hbg, _, hah⟩
    refine ⟨hbg, ?_⟩
    have ha_inv : α.actVal (𝒢.inv g) b (α.mem_inv_inv hbg) ∈ α.carrier (𝒢.inv g) :=
      α.actVal_mem (𝒢.inv g) b (α.mem_inv_inv hbg)
    have hmem := α.actVal_mem_mul_of_mem_inf hgh ha_inv hah
    rwa [α.actVal_actVal_inv g b hbg] at hmem

end Basic

/-! ### 2. Preunital, Unital, Local Units, Equivalence, and Global Actions -/

/-- An element $u \in I$ is a two-sided multiplicative identity of the subring $I \subseteq A$. -/
@[expose] def IsRingUnit {A : Type v} [NonUnitalRing A] (I : NonUnitalSubring A) (u : A) : Prop :=
  u ∈ I ∧ ∀ a ∈ I, u * a = a ∧ a * u = a

@[simp] lemma isRingUnit_iff {A : Type v} [NonUnitalRing A] (I : NonUnitalSubring A) (u : A) :
    IsRingUnit I u ↔ u ∈ I ∧ ∀ a ∈ I, u * a = a ∧ a * u = a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Uniqueness of the multiplicative identity in a subring `I`. -/
lemma IsRingUnit.unique {A : Type v} [NonUnitalRing A] {I : NonUnitalSubring A} {u v : A}
    (hu : IsRingUnit I u) (hv : IsRingUnit I v) : u = v :=
  ((hv.2 u hu.1).2).symm.trans (hu.2 v hv.1).1

/-- If $I \triangleleft A$ is a two-sided ideal with identity $u$, then $u$ is central and
idempotent in $A$. -/
lemma IsRingUnit.central_idempotent_of_ideal {A : Type v} [NonUnitalRing A]
    {I : NonUnitalSubring A} (hI : ∀ ⦃x a : A⦄, a ∈ I → x * a ∈ I ∧ a * x ∈ I)
    {u : A} (hu : IsRingUnit I u) :
    u * u = u ∧ ∀ x : A, u * x = x * u := by
  refine ⟨(hu.2 u hu.1).1, fun x ↦ ?_⟩
  have hux : u * x ∈ I := (hI hu.1).2
  have hxu : x * u ∈ I := (hI hu.1).1
  calc u * x = (u * x) * u := ((hu.2 (u * x) hux).2).symm
    _ = u * (x * u) := _root_.mul_assoc u x u
    _ = x * u := (hu.2 (x * u) hxu).1

/-- A ring `A` has *local units* if there is a set $E \subseteq A$ of central idempotents such
that for every $a \in A$ there exists $e \in E$ with $e a = a$. -/
@[expose] def HasLocalUnits (A : Type v) [NonUnitalRing A] : Prop :=
  ∃ E : Set A, (∀ e ∈ E, e * e = e ∧ ∀ a : A, e * a = a * e) ∧
    ∀ a : A, ∃ e ∈ E, e * a = a

/-- A ring `A` is *idempotent* ($A^2 = A$) if every element is a finite sum of products. -/
@[expose] def IsIdempotentRing (A : Type v) [NonUnitalRing A] : Prop :=
  ∀ a : A, ∃ (n : ℕ) (x y : Fin n → A), a = ∑ i : Fin n, x i * y i

/-- Every ring with local units is idempotent. -/
theorem HasLocalUnits.isIdempotentRing {A : Type v} [NonUnitalRing A] (h : HasLocalUnits A) :
    IsIdempotentRing A := by
  obtain ⟨E, _, hcov⟩ := h
  intro a
  obtain ⟨e, _, hea⟩ := hcov a
  exact ⟨1, fun _ ↦ e, fun _ ↦ a, by simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hea]⟩

section UnitProperties

variable {G : Type u} {𝒢 : PartialGroupoid G} {A : Type v} [NonUnitalRing A]
  (α : PartialGroupoidAction 𝒢 A)

/-- $\alpha$ is *preunital* if each $A_e$ ($e \in \mathcal{G}_0$) is a unital ring. -/
@[expose] def IsPreunital : Prop :=
  ∀ e : G, 𝒢.IsIdentity e → ∃ u : A, IsRingUnit (α.carrier e) u

/-- $\alpha$ is *unital* if each $A_g$ ($g \in \mathcal{G}$) is a unital ring. -/
@[expose] def IsUnital : Prop :=
  ∀ g : G, ∃ u : A, IsRingUnit (α.carrier g) u

lemma IsUnital.toIsPreunital (h : α.IsUnital) : α.IsPreunital :=
  fun e _ ↦ h e

/-- Canonical unit $1_g \in A_g$ of a unital partial action. -/
noncomputable def unit (h : α.IsUnital) (g : G) : A :=
  Classical.choose (h g)

lemma unit_spec (h : α.IsUnital) (g : G) : IsRingUnit (α.carrier g) (α.unit h g) :=
  Classical.choose_spec (h g)

lemma unit_mem (h : α.IsUnital) (g : G) : α.unit h g ∈ α.carrier g :=
  (α.unit_spec h g).1

lemma unit_mul_of_mem (h : α.IsUnital) {g : G} {a : A} (ha : a ∈ α.carrier g) :
    α.unit h g * a = a :=
  ((α.unit_spec h g).2 a ha).1

lemma mul_unit_of_mem (h : α.IsUnital) {g : G} {a : A} (ha : a ∈ α.carrier g) :
    a * α.unit h g = a :=
  ((α.unit_spec h g).2 a ha).2

/-- In a unital partial action, each $1_g$ is central and idempotent in $A$. -/
theorem unit_central_idempotent (h : α.IsUnital) (g : G) :
    α.unit h g * α.unit h g = α.unit h g ∧ ∀ x : A, α.unit h g * x = x * α.unit h g := by
  have h1 : α.unit h g * α.unit h g = α.unit h g := α.unit_mul_of_mem h (α.unit_mem h g)
  refine ⟨h1, fun x ↦ ?_⟩
  have hmem_ran : α.unit h g ∈ α.carrier (𝒢.ran g) := α.le_ran g (α.unit_mem h g)
  have hux_ran : α.unit h g * x ∈ α.carrier (𝒢.ran g) := (α.ran_ideal g hmem_ran).2
  have hxu_ran : x * α.unit h g ∈ α.carrier (𝒢.ran g) := (α.ran_ideal g hmem_ran).1
  have hux : α.unit h g * x ∈ α.carrier g := by
    have h2 := (α.ideal_ran g hux_ran (α.unit_mem h g)).2
    rwa [← _root_.mul_assoc, h1] at h2
  have hxu : x * α.unit h g ∈ α.carrier g := by
    have h2 := (α.ideal_ran g hxu_ran (α.unit_mem h g)).1
    rwa [_root_.mul_assoc, h1] at h2
  calc α.unit h g * x = (α.unit h g * x) * α.unit h g := (α.mul_unit_of_mem h hux).symm
    _ = α.unit h g * (x * α.unit h g) := _root_.mul_assoc _ _ _
    _ = x * α.unit h g := α.unit_mul_of_mem h hxu

/-- Equivalence between each $A_g$ having a multiplicative identity and each $A_g$ being
generated as $A 1_g$ by a central idempotent $1_g$ of $A$. -/
theorem isUnital_iff_centralIdempotentGen :
    α.IsUnital ↔ ∀ g : G, ∃ u : A, (u * u = u ∧ ∀ x : A, u * x = x * u) ∧
      ∀ a : A, a ∈ α.carrier g ↔ ∃ x : A, a = x * u := by
  refine ⟨fun h g ↦ ⟨α.unit h g, α.unit_central_idempotent h g, fun a ↦ ?_⟩,
    fun h g ↦ ?_⟩
  · refine ⟨fun ha ↦ ⟨a, (α.mul_unit_of_mem h ha).symm⟩, ?_⟩
    rintro ⟨x, rfl⟩
    have h1 : x * α.unit h g ∈ α.carrier (𝒢.ran g) :=
      (α.ran_ideal g (α.le_ran g (α.unit_mem h g))).1
    have h2 := (α.ideal_ran g h1 (α.unit_mem h g)).1
    rwa [_root_.mul_assoc, (α.unit_central_idempotent h g).1] at h2
  · obtain ⟨u, ⟨hu_idem, hu_cent⟩, hmem⟩ := h g
    refine ⟨u, (hmem u).mpr ⟨u, hu_idem.symm⟩, fun a ha ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (hmem a).mp ha
    have hxu : (x * u) * u = x * u := by rw [_root_.mul_assoc, hu_idem]
    exact ⟨(hu_cent (x * u)).trans hxu, hxu⟩

/-- If $I \subseteq A_g$ is a two-sided ideal of $A_g$ and $\alpha$ is unital, then $I$ is a
two-sided ideal of $A$. -/
theorem ideal_ambient_of_ideal_carrier (h : α.IsUnital) {g : G} {I : NonUnitalSubring A}
    (hsub : I ≤ α.carrier g)
    (hideal : ∀ ⦃x a : A⦄, x ∈ α.carrier g → a ∈ I → x * a ∈ I ∧ a * x ∈ I)
    {x a : A} (ha : a ∈ I) : x * a ∈ I ∧ a * x ∈ I := by
  have hag : a ∈ α.carrier g := hsub ha
  have hu := α.unit_mem h g
  have h1 : α.unit h g * α.unit h g = α.unit h g := α.unit_mul_of_mem h hu
  have hux : x * α.unit h g ∈ α.carrier g := by
    have h2 : x * α.unit h g ∈ α.carrier (𝒢.ran g) := (α.ran_ideal g (α.le_ran g hu)).1
    have h3 := (α.ideal_ran g h2 hu).1
    rwa [_root_.mul_assoc, h1] at h3
  have hxu : α.unit h g * x ∈ α.carrier g := by
    have h2 : α.unit h g * x ∈ α.carrier (𝒢.ran g) := (α.ran_ideal g (α.le_ran g hu)).2
    have h3 := (α.ideal_ran g h2 hu).2
    rwa [← _root_.mul_assoc, h1] at h3
  have hxa : x * a = (x * α.unit h g) * a := by rw [_root_.mul_assoc, α.unit_mul_of_mem h hag]
  have hax : a * x = a * (α.unit h g * x) := by rw [← _root_.mul_assoc, α.mul_unit_of_mem h hag]
  exact ⟨hxa ▸ (hideal hux ha).1, hax ▸ (hideal hxu ha).2⟩

/-- Product-of-units identity: for $(g, k) \in \mathcal{G}_2$,
$\alpha_g(1_{g^{-1}} 1_k) = 1_g 1_{gk}$. -/
theorem actVal_unit_mul_unit (h : α.IsUnital) {g k : G} (hgk : 𝒢.Comp g k) :
    α.actVal g (α.unit h (𝒢.inv g) * α.unit h k)
      ((α.ideal_ran (𝒢.inv g)
        (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgk]; exact α.le_ran k (α.unit_mem h k))
        (α.unit_mem h (𝒢.inv g))).2) =
      α.unit h g * α.unit h (𝒢.mul g k hgk) := by
  set u := α.unit h (𝒢.inv g) * α.unit h k
  have hu_inv : u ∈ α.carrier (𝒢.inv g) :=
    (α.ideal_ran (𝒢.inv g)
      (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgk]; exact α.le_ran k (α.unit_mem h k))
      (α.unit_mem h (𝒢.inv g))).2
  have hu_k : u ∈ α.carrier k := by
    have h1 : α.unit h (𝒢.inv g) * α.unit h k ∈ α.carrier (𝒢.ran k) :=
      (α.ran_ideal k (α.le_ran k (α.unit_mem h k))).1
    have h2 := (α.ideal_ran k h1 (α.unit_mem h k)).1
    rwa [_root_.mul_assoc, α.unit_mul_of_mem h (α.unit_mem h k)] at h2
  have hact_mem : α.actVal g u hu_inv ∈ α.carrier g ⊓ α.carrier (𝒢.mul g k hgk) :=
    (α.mem_inf_mul_iff hgk).mpr ⟨α.actVal_mem g u hu_inv, by
      rw [α.actVal_inv_actVal]; exact ⟨hu_inv, hu_k⟩⟩
  set v := α.unit h g * α.unit h (𝒢.mul g k hgk)
  have hv_g : v ∈ α.carrier g := by
    have h1 : α.unit h g * α.unit h (𝒢.mul g k hgk) ∈ α.carrier (𝒢.ran g) :=
      (α.ran_ideal g (α.le_ran g (α.unit_mem h g))).2
    have h2 := (α.ideal_ran g h1 (α.unit_mem h g)).2
    rwa [← _root_.mul_assoc, α.unit_mul_of_mem h (α.unit_mem h g)] at h2
  have hv_gk : v ∈ α.carrier (𝒢.mul g k hgk) := by
    have h1 : α.unit h g * α.unit h (𝒢.mul g k hgk) ∈ α.carrier (𝒢.ran (𝒢.mul g k hgk)) :=
      (α.ran_ideal (𝒢.mul g k hgk) (α.le_ran _ (α.unit_mem h (𝒢.mul g k hgk)))).1
    have h2 := (α.ideal_ran (𝒢.mul g k hgk) h1 (α.unit_mem h (𝒢.mul g k hgk))).1
    rwa [_root_.mul_assoc, α.unit_mul_of_mem h (α.unit_mem h (𝒢.mul g k hgk))] at h2
  obtain ⟨_, hv_pre⟩ := (α.mem_inf_mul_iff hgk).mp ⟨hv_g, hv_gk⟩
  have hu_eq : α.actVal (𝒢.inv g) v (α.mem_inv_inv hv_g) = u := by
    set w := α.actVal (𝒢.inv g) v (α.mem_inv_inv hv_g)
    have h1 : w * u = w := by
      have hwu : w * u = (w * α.unit h (𝒢.inv g)) * α.unit h k := by
        simp only [u, _root_.mul_assoc]
      rw [hwu, α.mul_unit_of_mem h hv_pre.1, α.mul_unit_of_mem h hv_pre.2]
    have h2 : w * u = u := by
      have hvw : α.actVal g w (α.actVal_mem (𝒢.inv g) v (α.mem_inv_inv hv_g)) = v :=
        α.actVal_actVal_inv g v hv_g
      have hact_wu := α.actVal_mul g hv_pre.1 hu_inv
      have hvw_act : v * α.actVal g u hu_inv = α.actVal g u hu_inv := by
        calc v * α.actVal g u hu_inv
            = α.unit h g * (α.unit h (𝒢.mul g k hgk) * α.actVal g u hu_inv) := by
                simp only [v, _root_.mul_assoc]
          _ = α.unit h g * α.actVal g u hu_inv := by rw [α.unit_mul_of_mem h hact_mem.2]
          _ = α.actVal g u hu_inv := α.unit_mul_of_mem h hact_mem.1
      have hprod_eq : α.actVal g (w * u) ((α.carrier (𝒢.inv g)).mul_mem hv_pre.1 hu_inv) =
          α.actVal g u hu_inv := by
        rw [hact_wu, hvw, hvw_act]
      have hinv1 := α.actVal_inv_actVal g (w * u) ((α.carrier (𝒢.inv g)).mul_mem hv_pre.1 hu_inv)
      have hinv2 := α.actVal_inv_actVal g u hu_inv
      exact hinv1.symm.trans ((α.actVal_congr hprod_eq _ _).trans hinv2)
    exact h1.symm.trans h2
  calc α.actVal g u hu_inv
      = α.actVal g (α.actVal (𝒢.inv g) v (α.mem_inv_inv hv_g))
          (α.actVal_mem (𝒢.inv g) v (α.mem_inv_inv hv_g)) := α.actVal_congr hu_eq.symm _ _
    _ = v := α.actVal_actVal_inv g v hv_g

/-- Every preunital partial groupoid action forces `A` to have local units. -/
theorem hasLocalUnits_of_isPreunital (h : α.IsPreunital) : HasLocalUnits A := by
  let E : Set A := {e : A | e * e = e ∧ ∀ a : A, e * a = a * e}
  refine ⟨E, fun _ he ↦ he, fun a ↦ ?_⟩
  let S : Set A := {x : A | ∃ e : G, 𝒢.IsIdentity e ∧ x ∈ α.carrier e}
  have hclosure : AddSubgroup.closure S = ⊤ := by
    rw [eq_top_iff, ← α.iSup_identities]
    refine iSup_le fun e ↦ iSup_le fun he x hx ↦ ?_
    exact AddSubgroup.subset_closure ⟨e, he, hx⟩
  have ha_mem : a ∈ AddSubgroup.closure S := by rw [hclosure]; trivial
  induction ha_mem using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨u, hu⟩ := h e he
    have huE : u ∈ E := IsRingUnit.central_idempotent_of_ideal
      (fun ⦃y b⦄ hb ↦ by
        have hb' : b ∈ α.carrier (𝒢.ran e) := by rwa [𝒢.ran_eq_of_isIdentity he]
        have hres := α.ran_ideal e (x := y) hb'
        rwa [𝒢.ran_eq_of_isIdentity he] at hres) hu
    exact ⟨u, huE, (hu.2 x hxe).1⟩
  | zero =>
    refine ⟨0, ⟨zero_mul 0, fun x ↦ by rw [zero_mul, mul_zero]⟩, zero_mul 0⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨e₁, he₁, hx⟩ := ihx
    obtain ⟨e₂, he₂, hy⟩ := ihy
    let e := e₁ + e₂ - e₁ * e₂
    have heE : e ∈ E := by
      have hc : e₁ * e₂ = e₂ * e₁ := he₁.2 e₂
      refine ⟨?_, fun z ↦ ?_⟩
      · calc (e₁ + e₂ - e₁ * e₂) * (e₁ + e₂ - e₁ * e₂)
            = e₁ * e₁ + e₂ * e₁ - e₁ * (e₂ * e₁) +
              (e₁ * e₂ + e₂ * e₂ - e₁ * (e₂ * e₂)) -
              (e₁ * (e₁ * e₂) + e₂ * (e₁ * e₂) - e₁ * (e₂ * (e₁ * e₂))) := by
                simp only [sub_mul, add_mul, mul_sub, mul_add, _root_.mul_assoc]
          _ = e₁ + e₁ * e₂ - e₁ * (e₁ * e₂) +
              (e₁ * e₂ + e₂ - e₁ * e₂) -
              (e₁ * e₂ + e₁ * (e₂ * e₂) - e₁ * (e₁ * (e₂ * e₂))) := by
                rw [he₁.1, he₂.1, hc, ← _root_.mul_assoc e₂ e₂ e₁, he₂.1, ← hc,
                  ← _root_.mul_assoc e₁ e₁ e₂, he₁.1]
          _ = e₁ + e₂ - e₁ * e₂ := by
                rw [he₂.1, ← _root_.mul_assoc e₁ e₁ e₂, he₁.1]; abel
      · calc (e₁ + e₂ - e₁ * e₂) * z = e₁ * z + e₂ * z - e₁ * (e₂ * z) := by
              rw [sub_mul, add_mul, _root_.mul_assoc]
          _ = z * e₁ + z * e₂ - (z * e₂) * e₁ := by rw [he₁.2 z, he₂.2 z, he₁.2 (z * e₂)]
          _ = z * (e₁ + e₂ - e₁ * e₂) := by
              rw [mul_sub, mul_add, _root_.mul_assoc z e₂ e₁, ← hc, ← _root_.mul_assoc]
    refine ⟨e, heE, ?_⟩
    calc (e₁ + e₂ - e₁ * e₂) * (x + y)
        = (e₁ * x + e₂ * x - e₁ * (e₂ * x)) + (e₁ * y + e₂ * y - e₁ * (e₂ * y)) := by
            rw [mul_add, sub_mul, add_mul, _root_.mul_assoc, sub_mul, add_mul, _root_.mul_assoc]
      _ = (x + e₂ * x - e₂ * x) + (e₁ * y + y - e₁ * y) := by
            rw [hx, hy, he₁.2 (e₂ * x), _root_.mul_assoc e₂ x e₁, ← he₁.2 x, hx]
      _ = x + y := by abel
  | neg x _ ihx =>
    obtain ⟨e, he, hx⟩ := ihx
    exact ⟨e, he, by rw [mul_neg, hx]⟩

/-- $\alpha$ is *global* if $A_g = A_{r(g)}$ for every $g \in \mathcal{G}$. -/
@[expose] def IsGlobal : Prop :=
  ∀ g : G, α.carrier g = α.carrier (𝒢.ran g)

lemma isGlobal_def : α.IsGlobal = ∀ g : G, α.carrier g = α.carrier (𝒢.ran g) := rfl

lemma isGlobal_apply (hg : α.IsGlobal) (g : G) : α.carrier g = α.carrier (𝒢.ran g) := hg g

/-- A global partial groupoid action is unital if and only if it is preunital. -/
theorem IsGlobal.isUnital_iff_isPreunital {α : PartialGroupoidAction 𝒢 A} (hg : α.IsGlobal) :
    α.IsUnital ↔ α.IsPreunital :=
  ⟨IsUnital.toIsPreunital α, fun hp g ↦ by
    rw [hg g]
    exact hp (𝒢.ran g) (𝒢.isIdentity_ran g)⟩

end UnitProperties
end PartialGroupoidAction

/-! ### 3. Partial Ordered Action API and Equivalences -/

namespace PartialOrderedAction

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G] {A : Type v} [NonUnitalRing A]
  (α : PartialOrderedAction 𝒢 A)

lemma actVal_eq_of_le (hOG : 𝒢.IsOrderedGroupoid) {g h : G} (hle : g ≤ h) (a : A)
    (hag : a ∈ α.carrier (𝒢.inv g))
    (hah : a ∈ α.carrier (𝒢.inv h) := α.carrier_mono (hOG.inv_mono hle) hag) :
    α.actVal g a hag = α.actVal h a hah :=
  α.act_mono hle hag hah

/-- In any partial ordered action, if $A_{f_1} \cap A_{f_2} = 0$ and $e \le f_1, f_2$, then
$A_e = 0$. -/
theorem carrier_eq_bot_of_inf_eq_bot {e f₁ f₂ : G}
    (hdisj : α.carrier f₁ ⊓ α.carrier f₂ = ⊥) (hle₁ : e ≤ f₁) (hle₂ : e ≤ f₂) :
    α.carrier e = ⊥ :=
  le_bot_iff.mp ((le_inf (α.carrier_mono hle₁) (α.carrier_mono hle₂)).trans_eq hdisj)

end PartialOrderedAction

/-- Equivalence $\alpha \simeq \gamma$ of two partial ordered actions of `𝒢` on rings `A` and
`C`. -/
@[expose] def POActionEquiv {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    {A : Type v} [NonUnitalRing A] {C : Type w} [NonUnitalRing C]
    (α : PartialOrderedAction 𝒢 A) (γ : PartialOrderedAction 𝒢 C) : Prop :=
  ∃ φ : ∀ e : G, 𝒢.IsIdentity e → α.carrier e ≃+* γ.carrier e,
    (∀ (g : G) (c : C), c ∈ γ.carrier g ↔
      ∃ (a : A) (ha : a ∈ α.carrier g),
        (φ (𝒢.ran g) (𝒢.isIdentity_ran g) ⟨a, α.le_ran g ha⟩ : C) = c) ∧
    (∀ (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g))
      (hφa : (φ (𝒢.dom g) (𝒢.isIdentity_dom g) ⟨a, α.le_dom g ha⟩ : C) ∈
        γ.carrier (𝒢.inv g)),
      (φ (𝒢.ran g) (𝒢.isIdentity_ran g)
        ⟨α.actVal g a ha, α.le_ran g (α.actVal_mem g a ha)⟩ : C) =
        γ.actVal g (φ (𝒢.dom g) (𝒢.isIdentity_dom g) ⟨a, α.le_dom g ha⟩ : C) hφa)

namespace POActionEquiv

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  {A : Type v} [NonUnitalRing A] {B : Type w} [NonUnitalRing B]
  {C : Type z} [NonUnitalRing C]

/-- Reflexivity of equivalence of partial ordered actions. -/
theorem refl (α : PartialOrderedAction 𝒢 A) : POActionEquiv α α := by
  refine ⟨fun e _ ↦ RingEquiv.refl (α.carrier e),
    fun g c ↦ ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨a, ha, h⟩ ↦ h ▸ ha⟩,
    fun g a ha _ ↦ rfl⟩

/-- Symmetry of equivalence of partial ordered actions. -/
theorem symm {α : PartialOrderedAction 𝒢 A} {γ : PartialOrderedAction 𝒢 B}
    (h : POActionEquiv α γ) : POActionEquiv γ α := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨fun e he ↦ (φ e he).symm, fun g a ↦ ?_, fun g c hc hφc ↦ ?_⟩
  · constructor
    · intro ha
      let c : B := (φ (𝒢.ran g) (𝒢.isIdentity_ran g) ⟨a, α.le_ran g ha⟩ : B)
      have hc : c ∈ γ.carrier g := (h1 g c).mpr ⟨a, ha, rfl⟩
      refine ⟨c, hc, ?_⟩
      exact congrArg Subtype.val ((φ (𝒢.ran g) (𝒢.isIdentity_ran g)).symm_apply_apply _)
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨a, ha, hca⟩ := (h1 g c).mp hc
      have hsub : (φ (𝒢.ran g) (𝒢.isIdentity_ran g) ⟨a, α.le_ran g ha⟩) =
          ⟨c, γ.le_ran g hc⟩ := Subtype.ext hca
      have heq := congrArg (φ (𝒢.ran g) (𝒢.isIdentity_ran g)).symm hsub
      rw [RingEquiv.symm_apply_apply] at heq
      exact heq ▸ ha
  · let a0 : α.carrier (𝒢.dom g) :=
      (φ (𝒢.dom g) (𝒢.isIdentity_dom g)).symm ⟨c, γ.le_dom g hc⟩
    have ha0_eq : (φ (𝒢.dom g) (𝒢.isIdentity_dom g) a0 : B) = c :=
      congrArg Subtype.val ((φ (𝒢.dom g) (𝒢.isIdentity_dom g)).apply_symm_apply _)
    have hstep := h2 g a0.1 hφc (ha0_eq.symm ▸ hc)
    have hcongr := γ.actVal_congr ha0_eq (ha0_eq.symm ▸ hc) hc
    have hsub : (φ (𝒢.ran g) (𝒢.isIdentity_ran g)
          ⟨α.actVal g a0.1 hφc, α.le_ran g (α.actVal_mem g a0.1 hφc)⟩) =
        ⟨γ.actVal g c hc, γ.le_ran g (γ.actVal_mem g c hc)⟩ :=
      Subtype.ext (hstep.trans hcongr)
    have heq := congrArg (φ (𝒢.ran g) (𝒢.isIdentity_ran g)).symm hsub
    rw [RingEquiv.symm_apply_apply] at heq
    exact (congrArg Subtype.val heq).symm

/-- Transitivity of equivalence of partial ordered actions. -/
theorem trans {α : PartialOrderedAction 𝒢 A} {β : PartialOrderedAction 𝒢 B}
    {γ : PartialOrderedAction 𝒢 C} (h₁ : POActionEquiv α β) (h₂ : POActionEquiv β γ) :
    POActionEquiv α γ := by
  obtain ⟨φ, hφ1, hφ2⟩ := h₁
  obtain ⟨ψ, hψ1, hψ2⟩ := h₂
  refine ⟨fun e he ↦ (φ e he).trans (ψ e he), fun g c ↦ ?_, fun g a ha hψφa ↦ ?_⟩
  · constructor
    · intro hc
      obtain ⟨b, hb, rfl⟩ := (hψ1 g c).mp hc
      obtain ⟨a, ha, rfl⟩ := (hφ1 g b).mp hb
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine (hψ1 g _).mpr ⟨_, (hφ1 g _).mpr ⟨a, ha, rfl⟩, rfl⟩
  · have hdom_eq : 𝒢.ran (𝒢.inv g) = 𝒢.dom g := 𝒢.ran_inv g
    let b0 := φ (𝒢.dom g) (𝒢.isIdentity_dom g) ⟨a, α.le_dom g ha⟩
    have hb_inv : b0.1 ∈ β.carrier (𝒢.inv g) := by
      refine (hφ1 (𝒢.inv g) b0.1).mpr ⟨a, ha, ?_⟩
      have hcongr : ∀ (e : G) (he : 𝒢.IsIdentity e) (y : α.carrier e),
          e = 𝒢.dom g → y.1 = a → (φ e he y : B) = b0.1 := by
        rintro _ he y rfl hy
        have hy' : y = ⟨a, α.le_dom g ha⟩ := Subtype.ext hy
        rw [hy']
      exact hcongr (𝒢.ran (𝒢.inv g)) (𝒢.isIdentity_ran (𝒢.inv g)) _ hdom_eq rfl
    have h1 := hφ2 g a ha hb_inv
    have h2 := hψ2 g b0.1 hb_inv hψφa
    have hφ_sub : φ (𝒢.ran g) (𝒢.isIdentity_ran g)
        ⟨α.actVal g a ha, α.le_ran g (α.actVal_mem g a ha)⟩ =
        ⟨β.actVal g b0.1 hb_inv, β.le_ran g (β.actVal_mem g b0.1 hb_inv)⟩ :=
      Subtype.ext h1
    change (ψ (𝒢.ran g) (𝒢.isIdentity_ran g)
        (φ (𝒢.ran g) (𝒢.isIdentity_ran g)
          ⟨α.actVal g a ha, α.le_ran g (α.actVal_mem g a ha)⟩) : C) = _
    rw [hφ_sub]
    exact h2

end POActionEquiv

end Papers.arxiv_2402_16758
