module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Mathlib.Topology.Basic
public import Papers.arxiv_2401_17955.Circuits

/-!
# Locally Integer Polynomial Functions: LIP Presheaf, Sheaf, and Descent

This module formalizes the first part of Section 5 of Alexander Borisov,
*Locally Integer Polynomial Functions* (`arXiv:2401.17955`, lines 414–455): topological spaces
`(S, τ)` with no finite nonempty open sets, the LIP presheaf of rings on `(S, τ)`, the LIP sheaf
`ℒℐ𝒫(S, τ)` together with its sheaf gluing theorem, and the general descent theorem for covers
whose pairwise intersections meet every connecting arithmetic progression infinitely often.

## Main declarations

* `Papers.arxiv_2401_17955.HasInfiniteNonemptyOpens`,
  `Papers.arxiv_2401_17955.HasInfiniteNonemptyOpens.val_image_infinite`: the standing assumption
  that every nonempty open subset of `(S, τ)` is infinite.
* `Papers.arxiv_2401_17955.lipPresheafRing`,
  `Papers.arxiv_2401_17955.lipPresheafRingEquivLIP`,
  `Papers.arxiv_2401_17955.lipPresheafRestrict`,
  `Papers.arxiv_2401_17955.lipPresheafRestrict_injective`: the LIP presheaf of rings on
  `(S, τ)`, its identification with `LIP (Subtype.val '' U)`, and injective restriction maps on
  infinite open sets.
* `Papers.arxiv_2401_17955.IsLocallyLIP`, `Papers.arxiv_2401_17955.locallyLIPSubring`,
  `Papers.arxiv_2401_17955.locallyLIPRestrict`,
  `Papers.arxiv_2401_17955.existsUnique_gluing_locallyLIP`: the LIP sheaf `ℒℐ𝒫(S, τ)` and its
  sheaf gluing property.
* `Papers.arxiv_2401_17955.isLIP_iUnion_iff_of_pairwise_inter_infinite_ap`,
  `Papers.arxiv_2401_17955.locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap`: descent
  from local to global LIP functions when pairwise intersections meet every connecting arithmetic
  progression infinitely often.

## Source correspondence

All references are to Section 5 of `main.tex` (lines 414–455):

* Definition 6 (lines 420–422) -> `HasInfiniteNonemptyOpens`,
  `HasInfiniteNonemptyOpens.val_image_infinite`, `lipPresheafRing`, `lipPresheafRingEquivLIP`,
  `lipPresheafRestrict`, `lipPresheafRestrict_injective`.
* Remarks 10–11 (lines 424–430) -> `lipPresheafRestrict_id`, `lipPresheafRestrict_comp`,
  `lipPresheafRing_le_locallyLIPSubring`.
* Definition 7 (lines 432–434) -> `IsLocallyLIP`, `locallyLIPSubring`,
  `mem_locallyLIPSubring_iff_forall`, `mem_locallyLIPSubring_iff`, `locallyLIPRestrict`,
  `locallyLIPRestrict_id`, `locallyLIPRestrict_comp`, `existsUnique_gluing_locallyLIP`.
* Theorem 9 (lines 438–455) -> `isLIP_iUnion_iff_of_pairwise_inter_infinite_ap`,
  `locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_17955

open Polynomial

/-! ### LIP presheaf on `(S, τ)` (Definition 6, Remarks 10–11) -/

/-- A topological space `(S, τ)` has **no finite nonempty open sets** if every nonempty open
subset of `S` is infinite. -/
def HasInfiniteNonemptyOpens (S : Set ℤ) (τ : TopologicalSpace S) : Prop :=
  ∀ U : Set S, τ.IsOpen U → U.Nonempty → U.Infinite

/-- Definitional unfolding of `HasInfiniteNonemptyOpens`. -/
theorem hasInfiniteNonemptyOpens_def (S : Set ℤ) (τ : TopologicalSpace S) :
    HasInfiniteNonemptyOpens S τ = ∀ U : Set S, τ.IsOpen U → U.Nonempty → U.Infinite := by
  rfl

/-- Characterization of `HasInfiniteNonemptyOpens`. -/
@[simp, grind =]
theorem hasInfiniteNonemptyOpens_iff {S : Set ℤ} {τ : TopologicalSpace S} :
    HasInfiniteNonemptyOpens S τ ↔ ∀ U : Set S, τ.IsOpen U → U.Nonempty → U.Infinite := by
  rfl

/-- Every nonempty open subset `U : Set S` in a space with `HasInfiniteNonemptyOpens S τ` is
infinite. -/
theorem HasInfiniteNonemptyOpens.infinite {S : Set ℤ} {τ : TopologicalSpace S}
    (hτ : HasInfiniteNonemptyOpens S τ) {U : Set S} (hU : τ.IsOpen U) (hUne : U.Nonempty) :
    U.Infinite :=
  hτ U hU hUne

/-- In a space with no finite nonempty open sets, the image `Subtype.val '' U` in `ℤ` of any
nonempty open subset `U : Set S` is infinite. -/
theorem HasInfiniteNonemptyOpens.val_image_infinite {S : Set ℤ} {τ : TopologicalSpace S}
    (hτ : HasInfiniteNonemptyOpens S τ) {U : Set S} (hU : τ.IsOpen U) (hUne : U.Nonempty) :
    (Subtype.val '' U : Set ℤ).Infinite :=
  (hτ U hU hUne).image Subtype.coe_injective.injOn

private def subtypeToValImage {S : Set ℤ} (U : Set S) (x : U) :
    (Subtype.val '' U : Set ℤ) :=
  ⟨((x : S) : ℤ), ⟨x.1, x.2, rfl⟩⟩

private def valImageToSubtype {S : Set ℤ} (U : Set S) (y : (Subtype.val '' U : Set ℤ)) : U :=
  let hyS : (y.1 : ℤ) ∈ S := let ⟨s, _, hs⟩ := y.2; hs ▸ s.2
  ⟨⟨y.1, hyS⟩, let ⟨s, hsU, hs⟩ := y.2; (Subtype.ext hs : s = ⟨y.1, hyS⟩) ▸ hsU⟩

/-- The subring of locally integer polynomial functions on `U : Set S` inside `U → ℤ`,
corresponding to `LIP (Subtype.val '' U)`. -/
def lipPresheafRing (S : Set ℤ) (U : Set S) : Subring (U → ℤ) where
  carrier :=
    {f : U → ℤ | ∀ X : Finset U, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval ((x : S) : ℤ)}
  zero_mem' _ := ⟨0, fun _ _ ↦ by simp⟩
  one_mem' _ := ⟨1, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg X := by
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p + q, fun x hx ↦ by simp [hp x hx, hq x hx]⟩
  neg_mem' {f} hf X := by
    obtain ⟨p, hp⟩ := hf X
    exact ⟨-p, fun x hx ↦ by simp [hp x hx]⟩
  mul_mem' {f g} hf hg X := by
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p * q, fun x hx ↦ by simp [hp x hx, hq x hx]⟩

/-- Definitional unfolding of `lipPresheafRing`. -/
theorem lipPresheafRing_def (S : Set ℤ) (U : Set S) :
    (lipPresheafRing S U : Set (U → ℤ)) =
      {f : U → ℤ | ∀ X : Finset U, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval ((x : S) : ℤ)} := by
  rfl

/-- Membership in `lipPresheafRing S U` means agreeing with an integer polynomial on every
finite subset `X : Finset U`. -/
theorem mem_lipPresheafRing_iff {S : Set ℤ} {U : Set S} {f : U → ℤ} :
    f ∈ lipPresheafRing S U ↔
      ∀ X : Finset U, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval ((x : S) : ℤ) := by
  rfl

/-- Canonical ring isomorphism between `lipPresheafRing S U` and `LIP (Subtype.val '' U)`. -/
def lipPresheafRingEquivLIP (S : Set ℤ) (U : Set S) :
    lipPresheafRing S U ≃+* LIP (Subtype.val '' U) where
  toFun f := ⟨fun y ↦ (f : U → ℤ) (valImageToSubtype U y), by
    classical
    rw [mem_LIP_iff, isLIP_iff]
    intro Y
    obtain ⟨p, hp⟩ := (mem_lipPresheafRing_iff.mp f.2) (Y.image (valImageToSubtype U))
    exact ⟨p, fun y hy ↦ hp (valImageToSubtype U y) (Finset.mem_image_of_mem _ hy)⟩⟩
  invFun g := ⟨fun x ↦ (g : (Subtype.val '' U : Set ℤ) → ℤ) (subtypeToValImage U x), by
    classical
    rw [mem_lipPresheafRing_iff]
    intro X
    obtain ⟨p, hp⟩ := (isLIP_iff.mp g.2) (X.image (subtypeToValImage U))
    exact ⟨p, fun x hx ↦ hp (subtypeToValImage U x) (Finset.mem_image_of_mem _ hx)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Definitional unfolding of `lipPresheafRingEquivLIP`. -/
theorem lipPresheafRingEquivLIP_def (S : Set ℤ) (U : Set S) (f : lipPresheafRing S U)
    (y : (Subtype.val '' U : Set ℤ)) :
    (lipPresheafRingEquivLIP S U f : (Subtype.val '' U : Set ℤ) → ℤ) y =
      (f : U → ℤ)
        ⟨⟨y.1, let ⟨s, _, hs⟩ := y.2; hs ▸ s.2⟩,
          let ⟨s, hsU, hs⟩ := y.2;
          (Subtype.ext hs : s = ⟨y.1, let ⟨s', _, hs'⟩ := y.2; hs' ▸ s'.2⟩) ▸ hsU⟩ := by
  rfl

/-- Evaluating `lipPresheafRingEquivLIP S U f` at the image of `x : U` recovers
`(f : U → ℤ) x`. -/
@[simp, grind =]
theorem coe_lipPresheafRingEquivLIP_apply {S : Set ℤ} {U : Set S}
    (f : lipPresheafRing S U) (x : U) :
    (lipPresheafRingEquivLIP S U f : (Subtype.val '' U : Set ℤ) → ℤ)
        ⟨((x : S) : ℤ), ⟨x.1, x.2, rfl⟩⟩ =
      (f : U → ℤ) x := by
  rfl

/-- Evaluating `lipPresheafRingEquivLIP S U f` at `y : Subtype.val '' U` matching `x : U`
recovers `(f : U → ℤ) x`. -/
theorem coe_lipPresheafRingEquivLIP_apply_of_eq {S : Set ℤ} {U : Set S}
    (f : lipPresheafRing S U) {y : (Subtype.val '' U : Set ℤ)} {x : U}
    (hxy : ((x : S) : ℤ) = y.1) :
    (lipPresheafRingEquivLIP S U f : (Subtype.val '' U : Set ℤ) → ℤ) y = (f : U → ℤ) x := by
  have hy : y = ⟨((x : S) : ℤ), ⟨x.1, x.2, rfl⟩⟩ := Subtype.ext hxy.symm
  rw [hy, coe_lipPresheafRingEquivLIP_apply]

/-- Evaluating `(lipPresheafRingEquivLIP S U).symm g` at `x : U` recovers `g` at the image of
`x` in `Subtype.val '' U`. -/
@[simp, grind =]
theorem coe_lipPresheafRingEquivLIP_symm_apply {S : Set ℤ} {U : Set S}
    (g : LIP (Subtype.val '' U)) (x : U) :
    ((lipPresheafRingEquivLIP S U).symm g : U → ℤ) x =
      (g : (Subtype.val '' U : Set ℤ) → ℤ) ⟨((x : S) : ℤ), ⟨x.1, x.2, rfl⟩⟩ := by
  rfl

/-- Restriction ring homomorphism `lipPresheafRing S V →+* lipPresheafRing S U` along
`U ⊆ V`. -/
def lipPresheafRestrict {S : Set ℤ} {U V : Set S} (hUV : U ⊆ V) :
    lipPresheafRing S V →+* lipPresheafRing S U where
  toFun f := ⟨fun x : U ↦ (f : V → ℤ) (Set.inclusion hUV x), by
    classical
    rw [mem_lipPresheafRing_iff]
    intro X
    obtain ⟨p, hp⟩ := (mem_lipPresheafRing_iff.mp f.2) (X.image (Set.inclusion hUV))
    exact ⟨p, fun x hx ↦ hp (Set.inclusion hUV x) (Finset.mem_image_of_mem _ hx)⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Definitional unfolding of `lipPresheafRestrict`. -/
theorem lipPresheafRestrict_def {S : Set ℤ} {U V : Set S} (hUV : U ⊆ V)
    (f : lipPresheafRing S V) :
    (lipPresheafRestrict hUV f : U → ℤ) = fun x ↦ (f : V → ℤ) (Set.inclusion hUV x) := by
  rfl

@[simp, grind =]
theorem coe_lipPresheafRestrict_apply {S : Set ℤ} {U V : Set S} (hUV : U ⊆ V)
    (f : lipPresheafRing S V) (x : U) :
    (lipPresheafRestrict hUV f : U → ℤ) x = (f : V → ℤ) (Set.inclusion hUV x) := by
  rfl

@[simp]
theorem lipPresheafRestrict_id (S : Set ℤ) (U : Set S) :
    lipPresheafRestrict (Set.Subset.rfl : U ⊆ U) = RingHom.id (lipPresheafRing S U) := by
  ext f x
  rfl

@[simp]
theorem lipPresheafRestrict_comp {S : Set ℤ} {U V W : Set S} (hUV : U ⊆ V) (hVW : V ⊆ W) :
    (lipPresheafRestrict hUV).comp (lipPresheafRestrict hVW) =
      lipPresheafRestrict (hUV.trans hVW) := by
  ext f x
  rfl

/-- `lipPresheafRingEquivLIP` intertwines `lipPresheafRestrict` with `restrict` on
`LIP (Subtype.val '' ·)`. -/
theorem lipPresheafRingEquivLIP_lipPresheafRestrict {S : Set ℤ} {U V : Set S} (hUV : U ⊆ V)
    (f : lipPresheafRing S V) :
    lipPresheafRingEquivLIP S U (lipPresheafRestrict hUV f) =
      restrict (Set.image_mono hUV) (lipPresheafRingEquivLIP S V f) := by
  refine LIP.ext fun y ↦ ?_
  obtain ⟨s, hsU, hsy⟩ := y.2
  rw [coe_restrict_apply,
    coe_lipPresheafRingEquivLIP_apply_of_eq _ (x := ⟨s, hsU⟩) hsy,
    coe_lipPresheafRingEquivLIP_apply_of_eq _ (x := ⟨s, hUV hsU⟩) hsy,
    coe_lipPresheafRestrict_apply]

/-- When `U : Set S` is infinite and `U ⊆ V`, the restriction homomorphism
`lipPresheafRestrict hUV : lipPresheafRing S V →+* lipPresheafRing S U` is injective. -/
theorem lipPresheafRestrict_injective {S : Set ℤ} {U V : Set S} (hU : U.Infinite)
    (hUV : U ⊆ V) : Function.Injective (lipPresheafRestrict hUV) := by
  intro f g hfg
  have heq :
      restrict (Set.image_mono hUV) (lipPresheafRingEquivLIP S V f) =
        restrict (Set.image_mono hUV) (lipPresheafRingEquivLIP S V g) := by
    rw [← lipPresheafRingEquivLIP_lipPresheafRestrict hUV f,
      ← lipPresheafRingEquivLIP_lipPresheafRestrict hUV g, hfg]
  have hU_img : (Subtype.val '' U : Set ℤ).Infinite := hU.image Subtype.coe_injective.injOn
  exact (lipPresheafRingEquivLIP S V).injective
    (restrict_injective hU_img (Set.image_mono hUV) heq)

/-! ### LIP sheaf `ℒℐ𝒫(S, τ)` and sheaf gluing (Definition 7) -/

/-- A function `f : U → ℤ` is **locally LIP** on `(S, τ)` if every point `a : U` admits an open
neighborhood `V ⊆ U` on which the restriction of `f` lies in `lipPresheafRing S V`. -/
def IsLocallyLIP {S : Set ℤ} (τ : TopologicalSpace S) {U : Set S} (f : U → ℤ) : Prop :=
  ∀ a : U, ∃ V : Set S, τ.IsOpen V ∧ (a : S) ∈ V ∧
    ∃ hVU : V ⊆ U, (fun x : V ↦ f ⟨x.1, hVU x.2⟩) ∈ lipPresheafRing S V

/-- Definitional unfolding of `IsLocallyLIP`. -/
theorem isLocallyLIP_def {S : Set ℤ} (τ : TopologicalSpace S) {U : Set S} (f : U → ℤ) :
    IsLocallyLIP τ f =
      ∀ a : U, ∃ V : Set S, τ.IsOpen V ∧ (a : S) ∈ V ∧
        ∃ hVU : V ⊆ U, (fun x : V ↦ f ⟨x.1, hVU x.2⟩) ∈ lipPresheafRing S V := by
  rfl

/-- Characterization of `IsLocallyLIP`. -/
@[simp, grind =]
theorem isLocallyLIP_iff {S : Set ℤ} (τ : TopologicalSpace S) {U : Set S} {f : U → ℤ} :
    IsLocallyLIP τ f ↔
      ∀ a : U, ∃ V : Set S, τ.IsOpen V ∧ (a : S) ∈ V ∧
        ∃ hVU : V ⊆ U, (fun x : V ↦ f ⟨x.1, hVU x.2⟩) ∈ lipPresheafRing S V := by
  rfl

/-- The subring `ℒℐ𝒫(S, τ)(U)` of locally LIP functions on `U : Set S`. For open `U`, this
coincides with `{f : U → ℤ | IsLocallyLIP τ f}`. -/
def locallyLIPSubring {S : Set ℤ} (τ : TopologicalSpace S) (U : Set S) :
    Subring (U → ℤ) where
  carrier := {f : U → ℤ | ∀ a : U, ∃ V : Set S, τ.IsOpen V ∧ (a : S) ∈ V ∧
    (fun x : (V ∩ U : Set S) ↦ f ⟨x.1, x.2.2⟩) ∈ lipPresheafRing S (V ∩ U)}
  zero_mem' _ := ⟨Set.univ, τ.isOpen_univ, Set.mem_univ _, (lipPresheafRing S _).zero_mem⟩
  one_mem' _ := ⟨Set.univ, τ.isOpen_univ, Set.mem_univ _, (lipPresheafRing S _).one_mem⟩
  add_mem' {f g} hf hg a := by
    obtain ⟨V₁, hV₁, ha₁, hf₁⟩ := hf a
    obtain ⟨V₂, hV₂, ha₂, hg₂⟩ := hg a
    refine ⟨V₁ ∩ V₂, τ.isOpen_inter V₁ V₂ hV₁ hV₂, ⟨ha₁, ha₂⟩, ?_⟩
    have hsub₁ : (V₁ ∩ V₂) ∩ U ⊆ V₁ ∩ U := Set.inter_subset_inter_left U Set.inter_subset_left
    have hsub₂ : (V₁ ∩ V₂) ∩ U ⊆ V₂ ∩ U := Set.inter_subset_inter_left U Set.inter_subset_right
    exact (lipPresheafRing S _).add_mem
      (lipPresheafRestrict hsub₁ ⟨_, hf₁⟩).2 (lipPresheafRestrict hsub₂ ⟨_, hg₂⟩).2
  neg_mem' {f} hf a := by
    obtain ⟨V, hV, haV, hfV⟩ := hf a
    exact ⟨V, hV, haV, (lipPresheafRing S _).neg_mem hfV⟩
  mul_mem' {f g} hf hg a := by
    obtain ⟨V₁, hV₁, ha₁, hf₁⟩ := hf a
    obtain ⟨V₂, hV₂, ha₂, hg₂⟩ := hg a
    refine ⟨V₁ ∩ V₂, τ.isOpen_inter V₁ V₂ hV₁ hV₂, ⟨ha₁, ha₂⟩, ?_⟩
    have hsub₁ : (V₁ ∩ V₂) ∩ U ⊆ V₁ ∩ U := Set.inter_subset_inter_left U Set.inter_subset_left
    have hsub₂ : (V₁ ∩ V₂) ∩ U ⊆ V₂ ∩ U := Set.inter_subset_inter_left U Set.inter_subset_right
    exact (lipPresheafRing S _).mul_mem
      (lipPresheafRestrict hsub₁ ⟨_, hf₁⟩).2 (lipPresheafRestrict hsub₂ ⟨_, hg₂⟩).2

/-- Definitional unfolding of `locallyLIPSubring`. -/
theorem locallyLIPSubring_def {S : Set ℤ} (τ : TopologicalSpace S) (U : Set S) :
    (locallyLIPSubring τ U : Set (U → ℤ)) =
      {f : U → ℤ | ∀ a : U, ∃ V : Set S, τ.IsOpen V ∧ (a : S) ∈ V ∧
        (fun x : (V ∩ U : Set S) ↦ f ⟨x.1, x.2.2⟩) ∈ lipPresheafRing S (V ∩ U)} := by
  rfl

/-- Membership characterization for `locallyLIPSubring τ U` on an arbitrary subset `U : Set S`. -/
@[simp, grind =]
theorem mem_locallyLIPSubring_iff_forall {S : Set ℤ} {τ : TopologicalSpace S} {U : Set S}
    {f : U → ℤ} :
    f ∈ locallyLIPSubring τ U ↔
      ∀ a : U, ∃ V : Set S, τ.IsOpen V ∧ (a : S) ∈ V ∧
        (fun x : (V ∩ U : Set S) ↦ f ⟨x.1, x.2.2⟩) ∈ lipPresheafRing S (V ∩ U) := by
  rfl

/-- For an open subset `U : Set S`, membership in `locallyLIPSubring τ U` is equivalent to
`IsLocallyLIP τ`. -/
theorem mem_locallyLIPSubring_iff {S : Set ℤ} {τ : TopologicalSpace S} {U : Set S}
    (hU : τ.IsOpen U) {f : U → ℤ} :
    f ∈ locallyLIPSubring τ U ↔ IsLocallyLIP τ f := by
  refine ⟨fun hf a ↦ ?_, fun hf a ↦ ?_⟩
  · obtain ⟨V, hV, haV, hfV⟩ := hf a
    exact ⟨V ∩ U, τ.isOpen_inter V U hV hU, ⟨haV, a.2⟩, Set.inter_subset_right, hfV⟩
  · obtain ⟨V, hV, haV, hVU, hfV⟩ := hf a
    exact ⟨V, hV, haV, (lipPresheafRestrict Set.inter_subset_left ⟨_, hfV⟩).2⟩

/-- Every LIP function on `U` is locally LIP: `lipPresheafRing S U ≤ locallyLIPSubring τ U`. -/
theorem lipPresheafRing_le_locallyLIPSubring {S : Set ℤ} (τ : TopologicalSpace S) (U : Set S) :
    lipPresheafRing S U ≤ locallyLIPSubring τ U := by
  intro f hf a
  refine ⟨Set.univ, τ.isOpen_univ, Set.mem_univ _, ?_⟩
  exact (lipPresheafRestrict (Set.inter_subset_right : Set.univ ∩ U ⊆ U) ⟨f, hf⟩).2

/-- Restriction ring homomorphism `locallyLIPSubring τ V →+* locallyLIPSubring τ U` along
`U ⊆ V`. -/
def locallyLIPRestrict {S : Set ℤ} (τ : TopologicalSpace S) {U V : Set S} (hUV : U ⊆ V) :
    locallyLIPSubring τ V →+* locallyLIPSubring τ U where
  toFun f := ⟨fun x : U ↦ (f : V → ℤ) (Set.inclusion hUV x), fun a ↦ by
    obtain ⟨W, hW, haW, hfW⟩ := f.2 (Set.inclusion hUV a)
    refine ⟨W, hW, haW, ?_⟩
    have hsub : W ∩ U ⊆ W ∩ V := Set.inter_subset_inter_right W hUV
    exact (lipPresheafRestrict hsub ⟨_, hfW⟩).2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Definitional unfolding of `locallyLIPRestrict`. -/
theorem locallyLIPRestrict_def {S : Set ℤ} (τ : TopologicalSpace S) {U V : Set S} (hUV : U ⊆ V)
    (f : locallyLIPSubring τ V) :
    (locallyLIPRestrict τ hUV f : U → ℤ) = fun x ↦ (f : V → ℤ) (Set.inclusion hUV x) := by
  rfl

@[simp, grind =]
theorem coe_locallyLIPRestrict_apply {S : Set ℤ} (τ : TopologicalSpace S) {U V : Set S}
    (hUV : U ⊆ V) (f : locallyLIPSubring τ V) (x : U) :
    (locallyLIPRestrict τ hUV f : U → ℤ) x = (f : V → ℤ) (Set.inclusion hUV x) := by
  rfl

@[simp]
theorem locallyLIPRestrict_id {S : Set ℤ} (τ : TopologicalSpace S) (U : Set S) :
    locallyLIPRestrict τ (Set.Subset.rfl : U ⊆ U) = RingHom.id (locallyLIPSubring τ U) := by
  ext f x
  rfl

@[simp]
theorem locallyLIPRestrict_comp {S : Set ℤ} (τ : TopologicalSpace S) {U V W : Set S}
    (hUV : U ⊆ V) (hVW : V ⊆ W) :
    (locallyLIPRestrict τ hUV).comp (locallyLIPRestrict τ hVW) =
      locallyLIPRestrict τ (hUV.trans hVW) := by
  ext f x
  rfl

/-- **Sheaf gluing theorem for `ℒℐ𝒫(S, τ)`**: given an open cover `{Uᵢ}` of `U` and a compatible
family of local sections `sᵢ : locallyLIPSubring τ (Uᵢ)`, there exists a unique global section
`f : locallyLIPSubring τ U` restricting to each `sᵢ`. -/
theorem existsUnique_gluing_locallyLIP {S : Set ℤ} (τ : TopologicalSpace S)
    {ι : Type*} {U : Set S} {Uᵢ : ι → Set S}
    (hUi_open : ∀ i, τ.IsOpen (Uᵢ i)) (hU_cover : U = ⋃ i, Uᵢ i)
    (s : ∀ i, locallyLIPSubring τ (Uᵢ i))
    (hcompat : ∀ i j,
      locallyLIPRestrict τ Set.inter_subset_left (s i) =
        locallyLIPRestrict τ Set.inter_subset_right (s j)) :
    ∃! f : locallyLIPSubring τ U, ∀ i,
      locallyLIPRestrict τ (hU_cover ▸ Set.subset_iUnion Uᵢ i) f = s i := by
  classical
  have hmem_ex : ∀ x : U, ∃ i : ι, (x : S) ∈ Uᵢ i := fun x ↦
    Set.mem_iUnion.mp (hU_cover ▸ x.2)
  let idx : U → ι := fun x ↦ Classical.choose (hmem_ex x)
  have hidx : ∀ x : U, (x : S) ∈ Uᵢ (idx x) := fun x ↦ Classical.choose_spec (hmem_ex x)
  let f₀ : U → ℤ := fun x ↦ (s (idx x) : Uᵢ (idx x) → ℤ) ⟨(x : S), hidx x⟩
  have hf₀_agree : ∀ (i : ι) (x : U) (hxi : (x : S) ∈ Uᵢ i),
      f₀ x = (s i : Uᵢ i → ℤ) ⟨(x : S), hxi⟩ := by
    intro i x hxi
    exact congrArg
      (fun g : locallyLIPSubring τ (Uᵢ (idx x) ∩ Uᵢ i) ↦
        (g : (Uᵢ (idx x) ∩ Uᵢ i : Set S) → ℤ) ⟨(x : S), hidx x, hxi⟩)
      (hcompat (idx x) i)
  have hf₀_mem : f₀ ∈ locallyLIPSubring τ U := by
    intro a
    let i := idx a
    obtain ⟨V, hV, haV, hsV⟩ := (s i).2 ⟨(a : S), hidx a⟩
    refine ⟨V ∩ Uᵢ i, τ.isOpen_inter V (Uᵢ i) hV (hUi_open i), ⟨haV, hidx a⟩, ?_⟩
    have hsub : (V ∩ Uᵢ i) ∩ U ⊆ V ∩ Uᵢ i := Set.inter_subset_left
    have hfun : (fun x : ((V ∩ Uᵢ i) ∩ U : Set S) ↦ f₀ ⟨x.1, x.2.2⟩) =
        (fun x : ((V ∩ Uᵢ i) ∩ U : Set S) ↦ (s i : Uᵢ i → ℤ) ⟨x.1, x.2.1.2⟩) :=
      funext fun x ↦ hf₀_agree i ⟨x.1, x.2.2⟩ x.2.1.2
    rw [hfun]
    exact (lipPresheafRestrict hsub ⟨_, hsV⟩).2
  refine ⟨⟨f₀, hf₀_mem⟩, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · ext x
    exact hf₀_agree i ⟨(x : S), (hU_cover ▸ Set.subset_iUnion Uᵢ i) x.2⟩ x.2
  · ext x
    exact congrArg (fun h : locallyLIPSubring τ (Uᵢ (idx x)) ↦
      (h : Uᵢ (idx x) → ℤ) ⟨(x : S), hidx x⟩) (hg (idx x))

/-! ### Descent/gluing theorem for covers with infinite AP intersections (Theorem 9) -/

private noncomputable def outsideCount {V₁ V₂ : Set ℤ} (X : Finset (V₁ ∪ V₂ : Set ℤ)) : ℕ := by
  classical
  exact (X.filter (fun x : (V₁ ∪ V₂ : Set ℤ) ↦ (x : ℤ) ∉ V₁ ∩ V₂)).card

private lemma outsideCount_mono {V₁ V₂ : Set ℤ} {Z Y : Finset (V₁ ∪ V₂ : Set ℤ)} (hZY : Z ⊆ Y) :
    outsideCount Z ≤ outsideCount Y := by
  classical
  dsimp only [outsideCount]
  exact Finset.card_le_card
    (Finset.filter_subset_filter (fun x : (V₁ ∪ V₂ : Set ℤ) ↦ (x : ℤ) ∉ V₁ ∩ V₂) hZY)

private lemma outsideCount_insert_mem_lt {V₁ V₂ : Set ℤ} {X : Finset (V₁ ∪ V₂ : Set ℤ)}
    {a w : (V₁ ∪ V₂ : Set ℤ)} (ha : a ∈ X) (ha_out : (a : ℤ) ∉ V₁ ∩ V₂)
    (hw_in : (w : ℤ) ∈ V₁ ∩ V₂) :
    outsideCount (insert w (X.erase a)) < outsideCount X := by
  classical
  have hsub :
      (insert w (X.erase a)).filter (fun x : (V₁ ∪ V₂ : Set ℤ) ↦ (x : ℤ) ∉ V₁ ∩ V₂) ⊆
        (X.filter (fun x : (V₁ ∪ V₂ : Set ℤ) ↦ (x : ℤ) ∉ V₁ ∩ V₂)).erase a := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
    rcases hx.1 with rfl | ⟨hxa, hxX⟩
    · exact absurd hw_in hx.2
    · exact ⟨hxa, hxX, hx.2⟩
  have ha_mem : a ∈ X.filter (fun x : (V₁ ∪ V₂ : Set ℤ) ↦ (x : ℤ) ∉ V₁ ∩ V₂) :=
    Finset.mem_filter.mpr ⟨ha, ha_out⟩
  dsimp only [outsideCount]
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha_mem)

private lemma mem_range_intCast_of_outsideCount_lt {V₁ V₂ : Set ℤ}
    {g : (V₁ ∪ V₂ : Set ℤ) → ℤ} {X : Finset (V₁ ∪ V₂ : Set ℤ)}
    (hmin : ∀ Z : Finset (V₁ ∪ V₂ : Set ℤ), IsCircuit g Z → outsideCount X ≤ outsideCount Z)
    {Y : Finset (V₁ ∪ V₂ : Set ℤ)} (hlt : outsideCount Y < outsideCount X) :
    interpPolyOn g Y ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  by_contra hnot
  classical
  have hex : ∃ n : ℕ, ∃ Z : Finset (V₁ ∪ V₂ : Set ℤ),
      Z.card = n ∧ Z ⊆ Y ∧ interpPolyOn g Z ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) :=
    ⟨Y.card, Y, rfl, Finset.Subset.rfl, hnot⟩
  obtain ⟨Z₀, hZ₀_card, hZ₀_sub, hZ₀_not⟩ := Nat.find_spec hex
  have hZ₀_circ : IsCircuit g Z₀ := by
    refine ⟨hZ₀_not, fun z hz ↦ ?_⟩
    by_contra hz_not
    have hcard_lt : (Z₀.erase z).card < Nat.find hex := by
      rw [← hZ₀_card]
      exact Finset.card_erase_lt_of_mem hz
    exact Nat.find_min hex hcard_lt
      ⟨Z₀.erase z, rfl, (Finset.erase_subset z Z₀).trans hZ₀_sub, hz_not⟩
  have hle := (hmin Z₀ hZ₀_circ).trans (outsideCount_mono hZ₀_sub)
  omega

private lemma exists_notMem_of_isCircuit_of_isLIP_subset {U W : Set ℤ} {g : U → ℤ}
    {X : Finset U} (hX : IsCircuit g X) (hWU : W ⊆ U)
    (hgW : IsLIP (fun x : W ↦ g ⟨x.1, hWU x.2⟩)) :
    ∃ x ∈ X, (x : ℤ) ∉ W := by
  by_contra hall
  push Not at hall
  classical
  let XW : Finset W := X.attach.image fun x ↦ ⟨(x.1 : ℤ), hall x.1 x.2⟩
  obtain ⟨p, hp⟩ := isLIP_iff.mp hgW XW
  apply hX.1
  have hdeg : (interpPolyOn g X).degree < (X.image Subtype.val).card := by
    rw [Finset.card_image_of_injective X Subtype.coe_injective]
    exact degree_interpPolyOn_lt g X
  refine mem_range_map_intCast_of_degree_lt_of_eval_eq (X.image Subtype.val)
    (interpPolyOn g X) hdeg p fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  rw [eval_interpPolyOn_of_mem g hx]
  exact congrArg (Int.cast : ℤ → ℚ)
    (hp _ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))

private lemma eval_insert_eq_add_int_mul_prod {U : Set ℤ} (g : U → ℤ) {Y : Finset U} {w : U}
    (hw : w ∉ Y)
    (hY : interpPolyOn g Y ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hwY : interpPolyOn g (insert w Y) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    ∃ s : ℤ, (g w : ℚ) =
      (interpPolyOn g Y).eval ((w : ℤ) : ℚ) +
        (s : ℚ) * ∏ z ∈ Y, (((w : ℤ) : ℚ) - ((z : ℤ) : ℚ)) := by
  obtain ⟨p₁, hp₁⟩ := hwY
  obtain ⟨p₂, hp₂⟩ := hY
  refine ⟨(p₁ - p₂).coeff Y.card, ?_⟩
  have hins := interpPolyOn_insert_eq g hw
  have hsub : interpPolyOn g (insert w Y) - interpPolyOn g Y =
      (p₁ - p₂).map (Int.castRingHom ℚ) := by
    rw [← hp₁, ← hp₂, Polynomial.map_sub]
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff Y.card) hsub
  have hY_coeff : (interpPolyOn g Y).coeff Y.card = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (degree_interpPolyOn_lt g Y)
  simp only [Polynomial.coeff_sub, hY_coeff, sub_zero, Polynomial.coeff_map,
    Int.coe_castRingHom] at hc
  rw [hc, ← Polynomial.coeff_sub] at hins
  have hev := congrArg (fun p : Polynomial ℚ ↦ p.eval ((w : ℤ) : ℚ)) hins
  rw [eval_interpPolyOn_of_mem g (Finset.mem_insert_self w Y)] at hev
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X] using hev

private lemma isLIP_union_of_inter_infinite_ap {V₁ V₂ : Set ℤ} (g : (V₁ ∪ V₂ : Set ℤ) → ℤ)
    (hg₁ : IsLIP (fun x : V₁ ↦ g ⟨x.1, Or.inl x.2⟩))
    (hg₂ : IsLIP (fun x : V₂ ↦ g ⟨x.1, Or.inr x.2⟩))
    (hap : ∀ a₁ ∈ V₁, ∀ a₂ ∈ V₂, a₁ ≠ a₂ →
      {k : ℤ | a₁ + (a₂ - a₁) * k ∈ V₁ ∩ V₂}.Infinite) :
    IsLIP g := by
  by_contra hnot
  classical
  have hex : ∃ n : ℕ, ∃ X : Finset (V₁ ∪ V₂ : Set ℤ),
      outsideCount X = n ∧ IsCircuit g X := by
    obtain ⟨X, hX⟩ := not_isLIP_iff_exists_isCircuit.mp hnot
    exact ⟨outsideCount X, X, rfl, hX⟩
  obtain ⟨X, hX_cnt, hX⟩ := Nat.find_spec hex
  have hmin : ∀ Z : Finset (V₁ ∪ V₂ : Set ℤ), IsCircuit g Z → outsideCount X ≤ outsideCount Z :=
    fun Z hZ ↦ hX_cnt ▸ Nat.find_min' (m := outsideCount Z) hex ⟨Z, rfl, hZ⟩
  obtain ⟨b, hbX, hbnotV₁⟩ :=
    exists_notMem_of_isCircuit_of_isLIP_subset hX Set.subset_union_left hg₁
  have hbV₂ : (b : ℤ) ∈ V₂ := b.2.resolve_left hbnotV₁
  obtain ⟨a, haX, hanotV₂⟩ :=
    exists_notMem_of_isCircuit_of_isLIP_subset hX Set.subset_union_right hg₂
  have haV₁ : (a : ℤ) ∈ V₁ := a.2.resolve_right hanotV₂
  have hab : a ≠ b := fun h ↦ hbnotV₁ (h ▸ haV₁)
  have hab_val : (a : ℤ) ≠ (b : ℤ) := Subtype.coe_ne_coe.mpr hab
  have ha_out : (a : ℤ) ∉ V₁ ∩ V₂ := fun h ↦ hanotV₂ h.2
  have hb_out : (b : ℤ) ∉ V₁ ∩ V₂ := fun h ↦ hbnotV₁ h.1
  let S : Finset (V₁ ∪ V₂ : Set ℤ) := (X.erase a).erase b
  have haS : a ∉ S := fun h ↦ Finset.notMem_erase a X (Finset.mem_of_mem_erase h)
  have hbS : b ∉ S := Finset.notMem_erase b (X.erase a)
  have hins_a : insert a S = X.erase b := by
    dsimp only [S]
    rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, haX⟩)]
  have hins_b : insert b S = X.erase a :=
    Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hbX⟩)
  have hins_ab : insert a (insert b S) = X := by rw [hins_b, Finset.insert_erase haX]
  have hcard : S.card + 1 = X.card - 1 := by
    have h1 : (insert b S).card = S.card + 1 := Finset.card_insert_of_notMem hbS
    rw [hins_b, Finset.card_erase_of_mem haX] at h1
    exact h1.symm
  let φ : ℤ → ℤ := fun k ↦ (a : ℤ) + ((b : ℤ) - (a : ℤ)) * k
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hk
    dsimp only [φ] at hk
    have hmul : ((b : ℤ) - (a : ℤ)) * k₁ = ((b : ℤ) - (a : ℤ)) * k₂ := by linarith
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab_val.symm) hmul
  have hK_inf : {k : ℤ | φ k ∈ V₁ ∩ V₂}.Infinite := hap (a : ℤ) haV₁ (b : ℤ) hbV₂ hab_val
  have hfin_pre : (φ ⁻¹' ((X.image Subtype.val : Finset ℤ) : Set ℤ)).Finite :=
    (X.image Subtype.val).finite_toSet.preimage hφ_inj.injOn
  obtain ⟨k, hk_mem, hk_notX⟩ := hK_inf.exists_notMem_finite hfin_pre
  let w : (V₁ ∪ V₂ : Set ℤ) := ⟨φ k, Or.inl hk_mem.1⟩
  have hw_notX : w ∉ X := fun hwX ↦
    hk_notX (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hwX, rfl⟩))
  have hw_not_ea : w ∉ X.erase a := fun h ↦ hw_notX (Finset.mem_of_mem_erase h)
  have hw_not_eb : w ∉ X.erase b := fun h ↦ hw_notX (Finset.mem_of_mem_erase h)
  obtain ⟨s, hs⟩ := eval_insert_eq_add_int_mul_prod g hw_not_ea (hX.2 a haX)
    (mem_range_intCast_of_outsideCount_lt hmin (outsideCount_insert_mem_lt haX ha_out hk_mem))
  obtain ⟨t, ht⟩ := eval_insert_eq_add_int_mul_prod g hw_not_eb (hX.2 b hbX)
    (mem_range_intCast_of_outsideCount_lt hmin (outsideCount_insert_mem_lt hbX hb_out hk_mem))
  have hexch := interpPolyOn_insert_sub_interpPolyOn_insert g haS hbS hab
  rw [hins_ab, hins_a, hins_b, hcard] at hexch
  set c : ℚ := (interpPolyOn g X).coeff (X.card - 1)
  have hexch_w := congrArg (fun p : Polynomial ℚ ↦ p.eval ((w : ℤ) : ℚ)) hexch
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_X] at hexch_w
  let prodS : ℚ := ∏ z ∈ S, (((w : ℤ) : ℚ) - ((z : ℤ) : ℚ))
  have hprod_ea : ∏ z ∈ X.erase a, (((w : ℤ) : ℚ) - ((z : ℤ) : ℚ)) =
      (((w : ℤ) : ℚ) - ((b : ℤ) : ℚ)) * prodS := by
    rw [← hins_b, Finset.prod_insert hbS]
  have hprod_eb : ∏ z ∈ X.erase b, (((w : ℤ) : ℚ) - ((z : ℤ) : ℚ)) =
      (((w : ℤ) : ℚ) - ((a : ℤ) : ℚ)) * prodS := by
    rw [← hins_a, Finset.prod_insert haS]
  rw [hprod_ea] at hs
  rw [hprod_eb] at ht
  have hprod_ne : prodS ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro z hzS
    have hzX : z ∈ X := hins_ab ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
    have hwz : (w : ℤ) ≠ (z : ℤ) := fun h ↦ hw_notX ((Subtype.ext h : w = z) ▸ hzX)
    exact sub_ne_zero.mpr (by exact_mod_cast hwz)
  have hlin : (c * (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) -
      (s : ℚ) * (((w : ℤ) : ℚ) - ((b : ℤ) : ℚ)) +
      (t : ℚ) * (((w : ℤ) : ℚ) - ((a : ℤ) : ℚ))) * prodS = 0 := by
    have hexch_w' : (interpPolyOn g (X.erase b)).eval ((w : ℤ) : ℚ) -
        (interpPolyOn g (X.erase a)).eval ((w : ℤ) : ℚ) =
        c * (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) * prodS := by
      rw [hexch_w]
    linarith
  have hfactor := (mul_eq_zero.mp hlin).resolve_right hprod_ne
  have hw_eq : ((w : ℤ) : ℚ) =
      ((a : ℤ) : ℚ) + (((b : ℤ) : ℚ) - ((a : ℤ) : ℚ)) * (k : ℚ) := by
    change (φ k : ℚ) = _
    dsimp only [φ]
    push_cast
    ring
  have hab_ne_Q : ((a : ℤ) : ℚ) - ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab_val
  have hfac2 : (c - (s : ℚ) * (1 - (k : ℚ)) - (t : ℚ) * (k : ℚ)) *
      (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) = 0 := by
    calc (c - (s : ℚ) * (1 - (k : ℚ)) - (t : ℚ) * (k : ℚ)) *
          (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ))
        = c * (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ)) - (s : ℚ) * (((w : ℤ) : ℚ) - ((b : ℤ) : ℚ)) +
            (t : ℚ) * (((w : ℤ) : ℚ) - ((a : ℤ) : ℚ)) := by rw [hw_eq]; ring
      _ = 0 := hfactor
  have hc_eq_zero := (mul_eq_zero.mp hfac2).resolve_right hab_ne_Q
  apply hX.coeff_card_sub_one_not_mem_range_intCast (s * (1 - k) + t * k)
  push_cast
  linarith

/-- **Theorem 9**: a function `f : (⋃ α, U α) → ℤ` is locally integer polynomial if and only if
its restriction to each `U α` is locally integer polynomial, provided that for every `α₁, α₂` and
distinct `a₁ ∈ U α₁`, `a₂ ∈ U α₂`, the intersection `U α₁ ∩ U α₂` contains infinitely many
terms of the arithmetic progression `a₁ + (a₂ - a₁)ℤ`. -/
theorem isLIP_iUnion_iff_of_pairwise_inter_infinite_ap {ι : Type*} {U : ι → Set ℤ}
    (hap : ∀ α₁ α₂ : ι, ∀ a₁ ∈ U α₁, ∀ a₂ ∈ U α₂, a₁ ≠ a₂ →
      {k : ℤ | a₁ + (a₂ - a₁) * k ∈ U α₁ ∩ U α₂}.Infinite)
    (f : (⋃ α, U α : Set ℤ) → ℤ) :
    IsLIP f ↔ ∀ α, IsLIP (fun x : U α ↦ f ⟨x.1, Set.mem_iUnion_of_mem α x.2⟩) := by
  refine ⟨fun hf α ↦ hf.comp_inclusion (Set.subset_iUnion U α), fun hα ↦ ?_⟩
  classical
  have hfin : ∀ I : Finset ι,
      IsLIP (fun x : (⋃ α ∈ I, U α : Set ℤ) ↦
        f ⟨x.1, let ⟨α, _, hx⟩ := Set.mem_iUnion₂.mp x.2; Set.mem_iUnion_of_mem α hx⟩) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [isLIP_iff]
      intro X
      refine ⟨0, fun x _ ↦ ?_⟩
      have hx := x.2
      simp at hx
    | @insert α₀ I hα₀ ih =>
      have hunion_eq : (⋃ α ∈ insert α₀ I, U α : Set ℤ) =
          (⋃ α ∈ I, U α : Set ℤ) ∪ U α₀ := by
        ext z; simp [or_comm]
      let g : ((⋃ α ∈ I, U α : Set ℤ) ∪ U α₀ : Set ℤ) → ℤ := fun x ↦
        f ⟨x.1, x.2.elim
          (fun h ↦ let ⟨α, _, hx⟩ := Set.mem_iUnion₂.mp h; Set.mem_iUnion_of_mem α hx)
          (fun h ↦ Set.mem_iUnion_of_mem α₀ h)⟩
      have hg : IsLIP g := by
        refine isLIP_union_of_inter_infinite_ap g ih (hα α₀) fun a₁ ha₁ a₂ ha₂ hab ↦ ?_
        obtain ⟨α₁, hα₁I, ha₁U⟩ := Set.mem_iUnion₂.mp ha₁
        refine (hap α₁ α₀ a₁ ha₁U a₂ ha₂ hab).mono fun k hk ↦ ?_
        exact ⟨Set.mem_iUnion₂.mpr ⟨α₁, hα₁I, hk.1⟩, hk.2⟩
      rw [isLIP_iff]
      intro X
      let X' : Finset ((⋃ α ∈ I, U α : Set ℤ) ∪ U α₀ : Set ℤ) :=
        X.attach.image fun x ↦ ⟨x.1.1, hunion_eq ▸ x.1.2⟩
      obtain ⟨p, hp⟩ := isLIP_iff.mp hg X'
      exact ⟨p, fun x hx ↦
        hp ⟨x.1, hunion_eq ▸ x.2⟩ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)⟩
  rw [isLIP_iff]
  intro X
  have hex_idx : ∀ x : (⋃ α, U α : Set ℤ), ∃ α : ι, (x : ℤ) ∈ U α :=
    fun x ↦ Set.mem_iUnion.mp x.2
  let I : Finset ι := X.attach.image fun x ↦ Classical.choose (hex_idx x.1)
  have hxI : ∀ x ∈ X, (x : ℤ) ∈ (⋃ α ∈ I, U α : Set ℤ) := by
    intro x hx
    refine Set.mem_iUnion₂.mpr
      ⟨Classical.choose (hex_idx x), ?_, Classical.choose_spec (hex_idx x)⟩
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  let X' : Finset (⋃ α ∈ I, U α : Set ℤ) := X.attach.image fun x ↦ ⟨x.1.1, hxI x.1 x.2⟩
  obtain ⟨p, hp⟩ := isLIP_iff.mp (hfin I) X'
  exact ⟨p, fun x hx ↦
    hp ⟨x.1, hxI x hx⟩ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)⟩

/-- **Topological descent corollary of Theorem 9**: if any two nonempty open sets `U₁, U₂` in
`(S, τ)` intersect every arithmetic progression connecting distinct `a₁ ∈ U₁` and `a₂ ∈ U₂`
infinitely often, then `locallyLIPSubring τ U = lipPresheafRing S U` for every open
`U : Set S`. -/
theorem locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap {S : Set ℤ}
    (τ : TopologicalSpace S)
    (hap : ∀ U₁ U₂ : Set S, τ.IsOpen U₁ → τ.IsOpen U₂ →
      ∀ a₁ ∈ U₁, ∀ a₂ ∈ U₂, a₁ ≠ a₂ →
        {k : ℤ | (a₁ : ℤ) + ((a₂ : ℤ) - (a₁ : ℤ)) * k ∈ Subtype.val '' (U₁ ∩ U₂)}.Infinite)
    {U : Set S} (hU : τ.IsOpen U) :
    locallyLIPSubring τ U = lipPresheafRing S U := by
  refine le_antisymm (fun f hf ↦ ?_) (lipPresheafRing_le_locallyLIPSubring τ U)
  classical
  choose V hV_open haV hVU hfV using (mem_locallyLIPSubring_iff hU).mp hf
  let W : U → Set ℤ := fun a ↦ Subtype.val '' (V a)
  have hW_union : (⋃ a : U, W a : Set ℤ) = Subtype.val '' U := by
    ext z
    simp only [W, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨a, s, hsVa, hs⟩ ↦ ⟨s, hVU a hsVa, hs⟩,
      fun ⟨s, hsU, hs⟩ ↦ ⟨⟨s, hsU⟩, s, haV ⟨s, hsU⟩, hs⟩⟩
  let f' : (⋃ a : U, W a : Set ℤ) → ℤ := fun z ↦
    f (valImageToSubtype U ⟨z.1, hW_union ▸ z.2⟩)
  have hW_ap : ∀ a₁ a₂ : U, ∀ z₁ ∈ W a₁, ∀ z₂ ∈ W a₂, z₁ ≠ z₂ →
      {k : ℤ | z₁ + (z₂ - z₁) * k ∈ W a₁ ∩ W a₂}.Infinite := by
    rintro a₁ a₂ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    rw [← Set.image_inter Subtype.coe_injective]
    exact hap (V a₁) (V a₂) (hV_open a₁) (hV_open a₂) x₁ hx₁ x₂ hx₂
      fun h ↦ hne (congrArg Subtype.val h)
  have hf'_lip : IsLIP f' := by
    refine (isLIP_iUnion_iff_of_pairwise_inter_infinite_ap hW_ap f').mpr fun a ↦ ?_
    have hfun : (fun x : W a ↦ f' ⟨x.1, Set.mem_iUnion_of_mem a x.2⟩) =
        (lipPresheafRingEquivLIP S (V a) ⟨_, hfV a⟩ : W a → ℤ) := rfl
    rw [hfun]
    exact (lipPresheafRingEquivLIP S (V a) ⟨_, hfV a⟩).2
  rw [mem_lipPresheafRing_iff]
  intro X
  let X' : Finset (⋃ a : U, W a : Set ℤ) :=
    X.attach.image fun x ↦ ⟨((x.1 : S) : ℤ), hW_union.symm ▸ ⟨x.1.1, x.1.2, rfl⟩⟩
  obtain ⟨p, hp⟩ := isLIP_iff.mp hf'_lip X'
  exact ⟨p, fun x hx ↦ hp ⟨((x : S) : ℤ), hW_union.symm ▸ ⟨x.1, x.2, rfl⟩⟩
    (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)⟩

end Papers.arxiv_2401_17955
