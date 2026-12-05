module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Nicotera, "On finite groups in which
   the twisted conjugacy classes of the unit element are subgroups", arXiv:2405.08433,
   https://arxiv.org/abs/2405.08433, DOI: https://doi.org/10.1007/s00013-024-02025-6. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08433/README.md.
-/

public import PaperLib.GroupTheory.Automorphism.AbsoluteCenter
public import PaperLib.GroupTheory.FixedSubgroup.Lang
public import PaperLib.GroupTheory.Reidemeister.Basic
public import Mathlib.GroupTheory.Nilpotent

/-!
# Twisted Conjugacy Classes of the Unit Element and Congruence Characterization

This module formalizes Section 1 (`main.tex`, lines 86–124) of
Chiara Nicotera, *"On finite groups in which the twisted conjugacy classes of the unit element are
subgroups"* (`arXiv:2405.08433`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Bridges to `PaperLib` twisted conjugacy and Reidemeister API**:
  `Papers.arxiv_2405_08433.twistedUnitClass`, `twistedUnitClass_def`,
  `mem_twistedUnitClass_iff`, `one_mem_twistedUnitClass`, `inv_mul_apply_mem_twistedUnitClass`,
  `twistedUnitClass_eq_range_commutatorMap`, `isTwistedConj_iff_exists_inv_mul_mul`,
  `mem_twistedUnitClass_iff_isTwistedConj`,
  `natCard_eq_natCard_fixedSubgroup_mul_natCard_twistedUnitClass`,
  `natCard_twistedUnitClass_eq_index_fixedSubgroup`,
  `reidemeisterNumber_eq_one_iff_twistedUnitClass_eq_univ`.
- **Core predicates**:
  `IsTwistedUnitSubgroup`, `isTwistedUnitSubgroup_def`,
  `isTwistedUnitSubgroup_iff_mul_and_inv`, `isTwistedUnitSubgroup_iff_mul_of_finite`,
  `IsTwistedUnitSubgroup.of_mulEquiv`, `isTwistedUnitSubgroup_congr`,
  `IsTwistedUnitSubgroup.toSubgroup`, `IsTwistedUnitSubgroup.coe_toSubgroup`,
  `IsTwistedUnitSubgroup.mem_toSubgroup`, `HasTwistedUnitSubgroupProperty`,
  `hasTwistedUnitSubgroupProperty_def`, `hasTwistedUnitSubgroupProperty_iff`,
  `hasTwistedUnitSubgroupProperty_congr`, `IsTwistedConjCongruence`,
  `isTwistedConjCongruence_def`, `isTwistedConjCongruence_iff`,
  `IsTwistedConjCongruence.isTwistedUnitSubgroup`,
  `IsTwistedConjCongruence.isTwistedConj_iff_leftCoset`.
- **Basic observations and examples**:
  `twistedUnitClass_id`, `isTwistedUnitSubgroup_id`, `twistedUnitClass_one`,
  `isTwistedConj_one`, `isTwistedUnitSubgroup_one`, `twistedUnitClass_conj_perm_fin_three`,
  `twistedUnitClass_conj_inv_perm_fin_three`, `not_isTwistedUnitSubgroup_conj_perm_fin_three`,
  `not_isTwistedUnitSubgroup_conj_inv_perm_fin_three`,
  `isTwistedUnitSubgroup_of_range_twistedComm_le_center`,
  `isTwistedUnitSubgroup_of_mem_centralAut`,
  `isTwistedUnitSubgroup_conj_of_nilpotencyClass_le_two`,
  `isTwistedConjCongruence_of_isMulCommutative`,
  `hasTwistedUnitSubgroupProperty_of_isMulCommutative`.
- **Characterization of abelian groups via twisted conjugacy congruence**:
  `isMulCommutative_iff_exists_isTwistedConjCongruence_conj`,
  `isMulCommutative_iff_forall_isTwistedConjCongruence`.

## Source correspondence

- `main.tex` (`\label{i}`, lines 86–124):
  - Lines 90–96 (`[1]_\varphi = [G, \varphi]` and `|[1]_\varphi| = |G : C_G(\varphi)|`):
    `twistedUnitClass`, `isTwistedConj_iff_exists_inv_mul_mul`,
    `mem_twistedUnitClass_iff_isTwistedConj`,
    `natCard_eq_natCard_fixedSubgroup_mul_natCard_twistedUnitClass`,
    `natCard_twistedUnitClass_eq_index_fixedSubgroup`,
    `reidemeisterNumber_eq_one_iff_twistedUnitClass_eq_univ`.
  - Lines 98–102 (`id_G`, `0_G`, `S_3` inner automorphism counterexample, central automorphisms,
    nilpotency class `≤ 2`, abelian groups): `twistedUnitClass_id`, `isTwistedUnitSubgroup_id`,
    `twistedUnitClass_one`, `isTwistedConj_one`, `isTwistedUnitSubgroup_one`,
    `twistedUnitClass_conj_perm_fin_three`, `twistedUnitClass_conj_inv_perm_fin_three`,
    `not_isTwistedUnitSubgroup_conj_perm_fin_three`,
    `not_isTwistedUnitSubgroup_conj_inv_perm_fin_three`,
    `isTwistedUnitSubgroup_of_range_twistedComm_le_center`,
    `isTwistedUnitSubgroup_of_mem_centralAut`,
    `isTwistedUnitSubgroup_conj_of_nilpotencyClass_le_two`,
    `isTwistedConjCongruence_of_isMulCommutative`,
    `hasTwistedUnitSubgroupProperty_of_isMulCommutative`.
  - Lines 104–117 (Proposition characterizing abelian groups via congruence):
    `isMulCommutative_iff_exists_isTwistedConjCongruence_conj`,
    `isMulCommutative_iff_forall_isTwistedConjCongruence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08433

open scoped commutatorElement

/-! ### 1. Bridges to twisted conjugacy and Reidemeister API -/

section Bridges

variable {G : Type*} [Group G]

/-- The `F`-twisted conjugacy class `[G, F] = [1]_F = {g⁻¹ * F g | g ∈ G}` of the unit element
for a group endomorphism `F : G →* G`. -/
def twistedUnitClass (F : G →* G) : Set G :=
  Set.range fun g : G ↦ g⁻¹ * F g

/-- Definitional unfolding of `twistedUnitClass`. -/
theorem twistedUnitClass_def (F : G →* G) :
    twistedUnitClass F = Set.range fun g : G ↦ g⁻¹ * F g := by rfl

/-- Membership characterization for `twistedUnitClass F`. -/
@[simp, grind =]
theorem mem_twistedUnitClass_iff (F : G →* G) {y : G} :
    y ∈ twistedUnitClass F ↔ ∃ g : G, g⁻¹ * F g = y := by rfl

/-- The identity element `1 : G` always lies in `twistedUnitClass F`. -/
theorem one_mem_twistedUnitClass (F : G →* G) : (1 : G) ∈ twistedUnitClass F :=
  ⟨1, by simp⟩

/-- Every twisted commutator `g⁻¹ * F g` lies in `twistedUnitClass F`. -/
theorem inv_mul_apply_mem_twistedUnitClass (F : G →* G) (g : G) :
    g⁻¹ * F g ∈ twistedUnitClass F :=
  ⟨g, rfl⟩

/-- `twistedUnitClass F` coincides with the image `Set.range (MonoidHom.commutatorMap F)` of
the Lang map via `g ↦ g⁻¹`. -/
theorem twistedUnitClass_eq_range_commutatorMap (F : G →* G) :
    twistedUnitClass F = Set.range (MonoidHom.commutatorMap F) := by
  ext y
  simp only [mem_twistedUnitClass_iff, Set.mem_range, MonoidHom.commutatorMap_apply,
    div_eq_mul_inv]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩⟩
  · simpa [map_inv] using hg
  · simpa [map_inv] using hg

/-- `MonoidHom.IsTwistedConj F x y` holds if and only if `y = z⁻¹ * x * F z` for some `z : G`
(reparametrizing the left action `g * x * (F g)⁻¹` by `z = g⁻¹`). -/
theorem isTwistedConj_iff_exists_inv_mul_mul (F : G →* G) {x y : G} :
    MonoidHom.IsTwistedConj F x y ↔ ∃ z : G, z⁻¹ * x * F z = y := by
  rw [MonoidHom.isTwistedConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z⁻¹, ?_⟩⟩
  · simpa [MonoidHom.twistedConj_def, map_inv] using hg
  · simpa [MonoidHom.twistedConj_def, map_inv] using hz

/-- Membership in `twistedUnitClass F` is equivalent to `F`-twisted conjugacy to `1`. -/
theorem mem_twistedUnitClass_iff_isTwistedConj (F : G →* G) {y : G} :
    y ∈ twistedUnitClass F ↔ MonoidHom.IsTwistedConj F 1 y := by
  rw [twistedUnitClass_eq_range_commutatorMap, MonoidHom.isTwistedConj_one_left_iff]

/-- In a finite group `G`, the cardinality of `G` factors as the order of the fixed subgroup
`TauCeti.fixedSubgroup F` times the cardinality of `twistedUnitClass F`. -/
theorem natCard_eq_natCard_fixedSubgroup_mul_natCard_twistedUnitClass [Finite G] (F : G →* G) :
    Nat.card G = Nat.card ↥(TauCeti.fixedSubgroup F) * Nat.card ↥(twistedUnitClass F) := by
  rw [twistedUnitClass_eq_range_commutatorMap]
  exact MonoidHom.natCard_eq_natCard_fixedSubgroup_mul_range_commutatorMap F

/-- The cardinality of `twistedUnitClass F` equals the index `(TauCeti.fixedSubgroup F).index` of
the centralizer of `F` in `G`. -/
theorem natCard_twistedUnitClass_eq_index_fixedSubgroup (F : G →* G) :
    Nat.card ↥(twistedUnitClass F) = (TauCeti.fixedSubgroup F).index := by
  let e : ↥(twistedUnitClass F) ≃ G ⧸ TauCeti.fixedSubgroup F :=
    (Set.equivOfEq (twistedUnitClass_eq_range_commutatorMap F)).trans
      (MonoidHom.quotientFixedSubgroupEquivRangeCommutatorMap F).symm
  rw [Nat.card_congr e, Subgroup.index_eq_card]

/-- The Reidemeister number `MonoidHom.reidemeisterNumber F` equals `1` if and only if
`twistedUnitClass F = Set.univ` (`main.tex:94–96`). -/
theorem reidemeisterNumber_eq_one_iff_twistedUnitClass_eq_univ (F : G →* G) :
    MonoidHom.reidemeisterNumber F = 1 ↔ twistedUnitClass F = Set.univ := by
  rw [MonoidHom.reidemeisterNumber_eq_one_iff_surjective_commutatorMap,
    twistedUnitClass_eq_range_commutatorMap, Set.range_eq_univ]

end Bridges

/-! ### 2. Core predicates: subgroup property and twisted-conjugacy congruence -/

section TwistedUnitSubgroup

variable {G : Type*} [Group G]

/-- A group endomorphism `F : G →* G` satisfies `IsTwistedUnitSubgroup F` when
`twistedUnitClass F` is the underlying set of a subgroup of `G`. -/
def IsTwistedUnitSubgroup (F : G →* G) : Prop :=
  ∃ K : Subgroup G, (K : Set G) = twistedUnitClass F

/-- Definitional unfolding of `IsTwistedUnitSubgroup`. -/
theorem isTwistedUnitSubgroup_def (F : G →* G) :
    IsTwistedUnitSubgroup F = ∃ K : Subgroup G, (K : Set G) = twistedUnitClass F := by rfl

/-- `IsTwistedUnitSubgroup F` holds if and only if `twistedUnitClass F` is closed under
multiplication and inversion. -/
theorem isTwistedUnitSubgroup_iff_mul_and_inv (F : G →* G) :
    IsTwistedUnitSubgroup F ↔
      (∀ x ∈ twistedUnitClass F, ∀ y ∈ twistedUnitClass F, x * y ∈ twistedUnitClass F) ∧
        ∀ x ∈ twistedUnitClass F, x⁻¹ ∈ twistedUnitClass F := by
  rw [isTwistedUnitSubgroup_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK⟩
    refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← hK, SetLike.mem_coe] at hx hy ⊢
      exact K.mul_mem hx hy
    · rw [← hK, SetLike.mem_coe] at hx ⊢
      exact K.inv_mem hx
  · rintro ⟨hmul, hinv⟩
    refine ⟨{
      carrier := twistedUnitClass F
      one_mem' := one_mem_twistedUnitClass F
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      inv_mem' := fun hx ↦ hinv _ hx }, rfl⟩

/-- In a finite group `G`, `IsTwistedUnitSubgroup F` holds if and only if `twistedUnitClass F` is
closed under multiplication. -/
theorem isTwistedUnitSubgroup_iff_mul_of_finite [Finite G] (F : G →* G) :
    IsTwistedUnitSubgroup F ↔
      ∀ x ∈ twistedUnitClass F, ∀ y ∈ twistedUnitClass F, x * y ∈ twistedUnitClass F := by
  rw [isTwistedUnitSubgroup_iff_mul_and_inv]
  refine ⟨fun h ↦ h.1, fun hmul ↦ ⟨hmul, fun x hx ↦ ?_⟩⟩
  have hpow : ∀ n : ℕ, 1 ≤ n → x ^ n ∈ twistedUnitClass F := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with rfl | k
      · simpa using hx
      · rw [pow_succ]
        exact hmul _ (ih (Nat.succ_pos k)) _ hx
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hord_pos : 0 < orderOf x := hfin.orderOf_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hord_pos) with h1 | hgt
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1.symm
    rw [hx1, inv_one]
    exact one_mem_twistedUnitClass F
  · have hmul1 : x ^ (orderOf x - 1) * x = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
    rw [inv_eq_of_mul_eq_one_left hmul1]
    exact hpow (orderOf x - 1) (Nat.le_sub_of_add_le hgt)

/-- Extract the witnessing subgroup `Subgroup G` from `hF : IsTwistedUnitSubgroup F`. -/
noncomputable def IsTwistedUnitSubgroup.toSubgroup {F : G →* G}
    (hF : IsTwistedUnitSubgroup F) : Subgroup G :=
  Classical.choose hF

/-- Underlying set of `IsTwistedUnitSubgroup.toSubgroup`. -/
@[simp, grind =]
theorem IsTwistedUnitSubgroup.coe_toSubgroup {F : G →* G} (hF : IsTwistedUnitSubgroup F) :
    (hF.toSubgroup : Set G) = twistedUnitClass F :=
  Classical.choose_spec hF

/-- Membership characterization for `IsTwistedUnitSubgroup.toSubgroup`. -/
@[simp, grind =]
theorem IsTwistedUnitSubgroup.mem_toSubgroup {F : G →* G} (hF : IsTwistedUnitSubgroup F)
    {x : G} : x ∈ hF.toSubgroup ↔ x ∈ twistedUnitClass F := by
  rw [← SetLike.mem_coe, hF.coe_toSubgroup]

end TwistedUnitSubgroup

section TwistedUnitSubgroupCongr

variable {G H : Type*} [Group G] [Group H]

/-- A group isomorphism intertwining `F : G →* G` with `F' : H →* H` preserves
`IsTwistedUnitSubgroup`. -/
theorem IsTwistedUnitSubgroup.of_mulEquiv {F : G →* G} (hF : IsTwistedUnitSubgroup F)
    (e : G ≃* H) {F' : H →* H} (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    IsTwistedUnitSubgroup F' := by
  rw [isTwistedUnitSubgroup_def] at hF ⊢
  obtain ⟨K, hK⟩ := hF
  refine ⟨K.map e.toMonoidHom, ?_⟩
  ext y
  rw [SetLike.mem_coe, Subgroup.mem_map]
  simp only [← SetLike.mem_coe, hK, mem_twistedUnitClass_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨e g, ?_⟩
    have hFg : e (F g) = F' (e g) := DFunLike.congr_fun he g
    simp [hFg]
  · rintro ⟨h, rfl⟩
    refine ⟨(e.symm h)⁻¹ * F (e.symm h), ⟨e.symm h, rfl⟩, ?_⟩
    have hFg : e (F (e.symm h)) = F' h := by
      have h1 := DFunLike.congr_fun he (e.symm h)
      simpa using h1
    simp [hFg]

/-- Invariance of `IsTwistedUnitSubgroup` under intertwining group isomorphisms. -/
theorem isTwistedUnitSubgroup_congr (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    IsTwistedUnitSubgroup F ↔ IsTwistedUnitSubgroup F' := by
  refine ⟨fun h ↦ h.of_mulEquiv e he, fun h ↦ h.of_mulEquiv e.symm ?_⟩
  ext y
  have h1 := DFunLike.congr_fun he (e.symm y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h1 ⊢
  exact e.symm_apply_eq.mpr h1.symm

end TwistedUnitSubgroupCongr

/-- A group `G` has the twisted-unit subgroup property (`HasTwistedUnitSubgroupProperty G`) when
`twistedUnitClass φ.toMonoidHom` is a subgroup of `G` for every automorphism `φ : MulAut G`. -/
def HasTwistedUnitSubgroupProperty (G : Type*) [Group G] : Prop :=
  ∀ φ : MulAut G, IsTwistedUnitSubgroup φ.toMonoidHom

/-- Definitional unfolding of `HasTwistedUnitSubgroupProperty`. -/
theorem hasTwistedUnitSubgroupProperty_def (G : Type*) [Group G] :
    HasTwistedUnitSubgroupProperty G =
      ∀ φ : MulAut G, IsTwistedUnitSubgroup φ.toMonoidHom := by rfl

/-- Equivalence characterization of `HasTwistedUnitSubgroupProperty`. -/
@[simp, grind =]
theorem hasTwistedUnitSubgroupProperty_iff (G : Type*) [Group G] :
    HasTwistedUnitSubgroupProperty G ↔
      ∀ φ : MulAut G, IsTwistedUnitSubgroup φ.toMonoidHom := by rfl

/-- Isomorphism invariance of `HasTwistedUnitSubgroupProperty`. -/
theorem hasTwistedUnitSubgroupProperty_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasTwistedUnitSubgroupProperty G ↔ HasTwistedUnitSubgroupProperty H := by
  rw [hasTwistedUnitSubgroupProperty_iff, hasTwistedUnitSubgroupProperty_iff]
  refine ⟨fun hG ψ ↦ ?_, fun hH φ ↦ ?_⟩
  · have he : e.toMonoidHom.comp (MulAut.congr e.symm ψ).toMonoidHom =
        ψ.toMonoidHom.comp e.toMonoidHom := by
      ext x; simp
    exact (isTwistedUnitSubgroup_congr e he).mp (hG (MulAut.congr e.symm ψ))
  · have he : e.toMonoidHom.comp φ.toMonoidHom =
        (MulAut.congr e φ).toMonoidHom.comp e.toMonoidHom := by
      ext x; simp
    exact (isTwistedUnitSubgroup_congr e he).mpr (hH (MulAut.congr e φ))

section CongruencePredicate

variable {G : Type*} [Group G]

/-- `F`-twisted conjugacy on `G` is a congruence (`IsTwistedConjCongruence F`) if it is
compatible with multiplication in `G`. -/
def IsTwistedConjCongruence (F : G →* G) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : G, MonoidHom.IsTwistedConj F x₁ x₂ → MonoidHom.IsTwistedConj F y₁ y₂ →
    MonoidHom.IsTwistedConj F (x₁ * y₁) (x₂ * y₂)

/-- Definitional unfolding of `IsTwistedConjCongruence`. -/
theorem isTwistedConjCongruence_def (F : G →* G) :
    IsTwistedConjCongruence F =
      ∀ x₁ x₂ y₁ y₂ : G, MonoidHom.IsTwistedConj F x₁ x₂ → MonoidHom.IsTwistedConj F y₁ y₂ →
        MonoidHom.IsTwistedConj F (x₁ * y₁) (x₂ * y₂) := by rfl

/-- Equivalence characterization of `IsTwistedConjCongruence`. -/
@[simp, grind =]
theorem isTwistedConjCongruence_iff (F : G →* G) :
    IsTwistedConjCongruence F ↔
      ∀ x₁ x₂ y₁ y₂ : G, MonoidHom.IsTwistedConj F x₁ x₂ → MonoidHom.IsTwistedConj F y₁ y₂ →
        MonoidHom.IsTwistedConj F (x₁ * y₁) (x₂ * y₂) := by rfl

/-- If `F`-twisted conjugacy is a congruence on `G`, then `twistedUnitClass F` is a subgroup
of `G`. -/
theorem IsTwistedConjCongruence.isTwistedUnitSubgroup {F : G →* G}
    (hF : IsTwistedConjCongruence F) : IsTwistedUnitSubgroup F := by
  rw [isTwistedUnitSubgroup_iff_mul_and_inv]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_twistedUnitClass_iff_isTwistedConj] at hx hy ⊢
    simpa only [one_mul] using hF 1 x 1 y hx hy
  · rw [mem_twistedUnitClass_iff_isTwistedConj] at hx ⊢
    have h1 : MonoidHom.IsTwistedConj F (1 * x⁻¹) (x * x⁻¹) :=
      hF 1 x x⁻¹ x⁻¹ hx (MonoidHom.IsTwistedConj.refl F x⁻¹)
    simpa only [one_mul, mul_inv_cancel] using h1.symm

/-- When `F`-twisted conjugacy is a congruence, the `F`-twisted conjugacy class of `x : G` equals
the left coset `x • twistedUnitClass F`. -/
theorem IsTwistedConjCongruence.isTwistedConj_iff_leftCoset {F : G →* G}
    (hF : IsTwistedConjCongruence F) {x y : G} :
    MonoidHom.IsTwistedConj F x y ↔ ∃ h ∈ twistedUnitClass F, y = x * h := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · refine ⟨x⁻¹ * y, ?_, by simp⟩
    rw [mem_twistedUnitClass_iff_isTwistedConj]
    have h1 := hF x⁻¹ x⁻¹ x y (MonoidHom.IsTwistedConj.refl F x⁻¹) hxy
    simpa only [inv_mul_cancel] using h1
  · rintro ⟨h, hh, rfl⟩
    rw [mem_twistedUnitClass_iff_isTwistedConj] at hh
    simpa only [mul_one] using hF x x 1 h (MonoidHom.IsTwistedConj.refl F x) hh

end CongruencePredicate

/-! ### 3. Section 1 observations and examples -/

/-- For the identity endomorphism `MonoidHom.id G`, `twistedUnitClass (MonoidHom.id G) = {1}`. -/
theorem twistedUnitClass_id (G : Type*) [Group G] :
    twistedUnitClass (MonoidHom.id G) = {1} := by
  ext x
  simp [eq_comm]

/-- For the identity endomorphism `MonoidHom.id G`, `twistedUnitClass (MonoidHom.id G)` is a
subgroup of `G`. -/
theorem isTwistedUnitSubgroup_id (G : Type*) [Group G] :
    IsTwistedUnitSubgroup (MonoidHom.id G) := by
  rw [isTwistedUnitSubgroup_def]
  exact ⟨⊥, by rw [Subgroup.coe_bot, twistedUnitClass_id]⟩

/-- For the trivial endomorphism `1 : G →* G`, `twistedUnitClass (1 : G →* G) = Set.univ`. -/
theorem twistedUnitClass_one (G : Type*) [Group G] :
    twistedUnitClass (1 : G →* G) = Set.univ := by
  ext x
  simp only [mem_twistedUnitClass_iff, MonoidHom.one_apply, mul_one, Set.mem_univ, iff_true]
  exact ⟨x⁻¹, inv_inv x⟩

/-- For the trivial endomorphism `1 : G →* G`, every pair of elements in `G` is `1`-twisted
conjugate (`main.tex:92`). -/
theorem isTwistedConj_one (G : Type*) [Group G] (x y : G) :
    MonoidHom.IsTwistedConj (1 : G →* G) x y :=
  (isTwistedConj_iff_exists_inv_mul_mul (1 : G →* G)).mpr ⟨x * y⁻¹, by simp⟩

/-- For the trivial endomorphism `1 : G →* G`, `twistedUnitClass (1 : G →* G)` is a subgroup
of `G`. -/
theorem isTwistedUnitSubgroup_one (G : Type*) [Group G] :
    IsTwistedUnitSubgroup (1 : G →* G) := by
  rw [isTwistedUnitSubgroup_def]
  exact ⟨⊤, by rw [Subgroup.coe_top, twistedUnitClass_one]⟩

/-- In $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\, 3)$, left conjugation by the 3-cycle
$g = (0\, 1\, 2)$ gives `[G, \mathrm{conj}\, g] = \{1, g\}`. -/
theorem twistedUnitClass_conj_perm_fin_three :
    twistedUnitClass (MulAut.conj (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1)).toMonoidHom =
      {1, Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1} := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  ext y
  simp only [mem_twistedUnitClass_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∃ x : Equiv.Perm (Fin 3), x⁻¹ * (g * x * g⁻¹) = y) ↔ y = 1 ∨ y = g
  revert y
  decide

/-- In $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\, 3)$, right conjugation by the 3-cycle
$g = (0\, 1\, 2)$ (i.e. `MulAut.conj g⁻¹`, matching $x \mapsto g^{-1} x g$) gives
`[G, \mathrm{conj}\, g^{-1}] = \{1, g^{-1}\}`. -/
theorem twistedUnitClass_conj_inv_perm_fin_three :
    twistedUnitClass (MulAut.conj (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1)⁻¹).toMonoidHom =
      {1, (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1)⁻¹} := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  ext y
  simp only [mem_twistedUnitClass_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∃ x : Equiv.Perm (Fin 3), x⁻¹ * (g⁻¹ * x * (g⁻¹)⁻¹) = y) ↔ y = 1 ∨ y = g⁻¹
  revert y
  decide

/-- In $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\, 3)$, the inner automorphism induced by the
3-cycle `Equiv.swap 0 2 * Equiv.swap 0 1` fails `IsTwistedUnitSubgroup`. -/
theorem not_isTwistedUnitSubgroup_conj_perm_fin_three :
    ¬ IsTwistedUnitSubgroup
      (MulAut.conj (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1)).toMonoidHom := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  intro h
  rw [isTwistedUnitSubgroup_def] at h
  obtain ⟨K, hK⟩ := h
  have hg : g ∈ K := by
    rw [← SetLike.mem_coe, hK, twistedUnitClass_conj_perm_fin_three]
    simp [g]
  have hsq : g * g ∈ K := K.mul_mem hg hg
  rw [← SetLike.mem_coe, hK, twistedUnitClass_conj_perm_fin_three] at hsq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsq
  revert hsq
  decide

/-- In $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\, 3)$, right conjugation by the 3-cycle
`Equiv.swap 0 2 * Equiv.swap 0 1` (i.e. `MulAut.conj g⁻¹`) fails `IsTwistedUnitSubgroup`. -/
theorem not_isTwistedUnitSubgroup_conj_inv_perm_fin_three :
    ¬ IsTwistedUnitSubgroup
      (MulAut.conj (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1)⁻¹).toMonoidHom := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  intro h
  rw [isTwistedUnitSubgroup_def] at h
  obtain ⟨K, hK⟩ := h
  have hg : g⁻¹ ∈ K := by
    rw [← SetLike.mem_coe, hK, twistedUnitClass_conj_inv_perm_fin_three]
    simp [g]
  have hsq : g⁻¹ * g⁻¹ ∈ K := K.mul_mem hg hg
  rw [← SetLike.mem_coe, hK, twistedUnitClass_conj_inv_perm_fin_three] at hsq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsq
  revert hsq
  decide

section CentralAndCommutativeExamples

variable {G : Type*} [Group G]

/-- If `g⁻¹ * F g ∈ Subgroup.center G` for all `g : G`, then `g ↦ g⁻¹ * F g` is a group
endomorphism and `twistedUnitClass F` is its range subgroup. -/
theorem isTwistedUnitSubgroup_of_range_twistedComm_le_center (F : G →* G)
    (hF : ∀ g : G, g⁻¹ * F g ∈ Subgroup.center G) :
    IsTwistedUnitSubgroup F := by
  let ψ : G →* G :=
    { toFun := fun g ↦ g⁻¹ * F g
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hcomm : y⁻¹ * (x⁻¹ * F x) = (x⁻¹ * F x) * y⁻¹ :=
          Subgroup.mem_center_iff.mp (hF x) y⁻¹
        calc (x * y)⁻¹ * F (x * y)
            = y⁻¹ * (x⁻¹ * F x) * F y := by simp [mul_assoc]
          _ = (x⁻¹ * F x) * y⁻¹ * F y := by rw [hcomm]
          _ = (x⁻¹ * F x) * (y⁻¹ * F y) := by rw [mul_assoc] }
  rw [isTwistedUnitSubgroup_def]
  exact ⟨ψ.range, by ext y; simp [ψ, twistedUnitClass_def]⟩

/-- Every central automorphism `φ ∈ MulAut.centralAut G` satisfies
`IsTwistedUnitSubgroup φ.toMonoidHom`. -/
theorem isTwistedUnitSubgroup_of_mem_centralAut {φ : MulAut G} (hφ : φ ∈ MulAut.centralAut G) :
    IsTwistedUnitSubgroup φ.toMonoidHom :=
  isTwistedUnitSubgroup_of_range_twistedComm_le_center φ.toMonoidHom
    (MulAut.mem_centralAut_iff.mp hφ)

/-- In a nilpotent group of nilpotency class at most `2`, every inner automorphism satisfies
`IsTwistedUnitSubgroup`. -/
theorem isTwistedUnitSubgroup_conj_of_nilpotencyClass_le_two [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (g : G) :
    IsTwistedUnitSubgroup (MulAut.conj g).toMonoidHom := by
  refine isTwistedUnitSubgroup_of_range_twistedComm_le_center (MulAut.conj g).toMonoidHom fun x ↦ ?_
  have h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hclass
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
    Subgroup.commutator_top_right_eq_bot_iff_le_center] at h2
  have hcomm : x⁻¹ * (MulAut.conj g).toMonoidHom x = ⁅x⁻¹, g⁆ := by
    simp [commutatorElement_def, MulAut.conj_apply, mul_assoc]
  rw [hcomm]
  exact h2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top g))

/-- In an abelian group, `F`-twisted conjugacy is a congruence for every endomorphism
`F : G →* G`. -/
theorem isTwistedConjCongruence_of_isMulCommutative [IsMulCommutative G] (F : G →* G) :
    IsTwistedConjCongruence F := by
  let instComm : CommGroup G := ⟨mul_comm'⟩
  rw [isTwistedConjCongruence_iff]
  rintro x₁ x₂ y₁ y₂ ⟨g, rfl⟩ ⟨k, rfl⟩
  refine ⟨g * k, ?_⟩
  simp only [MonoidHom.twistedConj_def, map_mul, mul_inv_rev]
  ac_rfl

end CentralAndCommutativeExamples

/-- Every abelian group satisfies `HasTwistedUnitSubgroupProperty G`. -/
theorem hasTwistedUnitSubgroupProperty_of_isMulCommutative (G : Type*) [Group G]
    [IsMulCommutative G] : HasTwistedUnitSubgroupProperty G :=
  fun φ ↦ (isTwistedConjCongruence_of_isMulCommutative φ.toMonoidHom).isTwistedUnitSubgroup

/-! ### 4. Proposition: characterization of abelian groups via congruence -/

section CongruenceCharacterization

variable {G : Type*} [Group G]

/-- Characterization of abelian groups via twisted conjugacy congruence: `G` is commutative if
and only if there exists `g : G` such that `(MulAut.conj g)`-twisted conjugacy is a congruence
on `G`. -/
theorem isMulCommutative_iff_exists_isTwistedConjCongruence_conj :
    IsMulCommutative G ↔ ∃ g : G, IsTwistedConjCongruence (MulAut.conj g).toMonoidHom := by
  refine ⟨fun _ ↦ ⟨1, isTwistedConjCongruence_of_isMulCommutative _⟩, ?_⟩
  rintro ⟨g, hg⟩
  let φ : G →* G := (MulAut.conj g).toMonoidHom
  have hclass_inv :
      {y : G | MonoidHom.IsTwistedConj φ g⁻¹ y} = {g⁻¹} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, MonoidHom.isTwistedConj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      simp [φ, MonoidHom.twistedConj_def, MulAut.conj_apply, mul_assoc]
    · rintro rfl
      exact ⟨1, MonoidHom.twistedConj_one_left φ g⁻¹⟩
  let e : ↥(twistedUnitClass φ) ≃ {y : G | MonoidHom.IsTwistedConj φ g⁻¹ y} :=
    { toFun := fun h ↦ ⟨g⁻¹ * h.1, hg.isTwistedConj_iff_leftCoset.mpr ⟨h.1, h.2, rfl⟩⟩
      invFun := fun y ↦ ⟨g * y.1, by
        obtain ⟨h, hh, hy⟩ := hg.isTwistedConj_iff_leftCoset.mp y.2
        rw [hy, mul_inv_cancel_left]
        exact hh⟩
      left_inv := fun h ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hsub_y : Subsingleton {y : G | MonoidHom.IsTwistedConj φ g⁻¹ y} := by
    rw [hclass_inv]
    exact Set.subsingleton_singleton.coe_sort
  have hsub : Subsingleton ↥(twistedUnitClass φ) := e.injective.subsingleton
  have hunit : twistedUnitClass φ = {1} := by
    ext h
    rw [Set.mem_singleton_iff]
    refine ⟨fun hh ↦ ?_, ?_⟩
    · have := Subsingleton.elim (⟨h, hh⟩ : ↥(twistedUnitClass φ))
        ⟨1, one_mem_twistedUnitClass φ⟩
      exact congrArg Subtype.val this
    · rintro rfl
      exact one_mem_twistedUnitClass φ
  have hcenter : g ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x⁻¹ * φ x ∈ twistedUnitClass φ := inv_mul_apply_mem_twistedUnitClass φ x
    rw [hunit, Set.mem_singleton_iff] at hx
    have hfx : φ x = x := (inv_mul_eq_one.mp hx).symm
    have hconj : g * x * g⁻¹ = x := hfx
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  have hφ_id : φ = MonoidHom.id G := by
    ext x
    simp only [φ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply]
    rw [← Subgroup.mem_center_iff.mp hcenter x, mul_inv_cancel_right]
  have hid_cong : IsTwistedConjCongruence (MonoidHom.id G) := hφ_id ▸ hg
  refine IsMulCommutative.of_comm fun x y ↦ ?_
  have hconj : MonoidHom.IsTwistedConj (MonoidHom.id G) x (y * x * y⁻¹) :=
    ⟨y, rfl⟩
  obtain ⟨h, hh, hxy⟩ := hid_cong.isTwistedConj_iff_leftCoset.mp hconj
  rw [twistedUnitClass_id, Set.mem_singleton_iff] at hh
  subst hh
  rw [mul_one] at hxy
  exact (mul_inv_eq_iff_eq_mul.mp hxy).symm

/-- A group `G` is abelian if and only if `F`-twisted conjugacy is a congruence for every
endomorphism `F : G →* G`. -/
theorem isMulCommutative_iff_forall_isTwistedConjCongruence :
    IsMulCommutative G ↔ ∀ F : G →* G, IsTwistedConjCongruence F :=
  ⟨fun _ F ↦ isTwistedConjCongruence_of_isMulCommutative F, fun h ↦ by
    have hid : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext; simp
    exact isMulCommutative_iff_exists_isTwistedConjCongruence_conj.mpr
      ⟨1, hid ▸ h (MonoidHom.id G)⟩⟩

end CongruenceCharacterization

end Papers.arxiv_2405_08433
