module

/- Source paper attribution (adapted work):
   Adapted from: Marco Castelli, "On commutative set-theoretic solutions of the
   Pentagon Equation", arXiv:2404.13758 (v1, 2024-04-21),
   https://arxiv.org/abs/2404.13758v1. Copyright (c) 2024 Marco Castelli, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization and adaptations; no endorsement by the original author is
   implied.
-/

public import PaperLib.GroupTheory.SpecificGroups.SmallOrder
public import Papers.arxiv_2404_13758.Retraction

/-!
# Section 4: Irretractable Solutions

This module formalizes Section 4 of Marco Castelli, *On commutative set-theoretic solutions of the
Pentagon Equation* (`arXiv:2404.13758v1`), establishing that the retraction of any commutative
non-degenerate solution is irretractable, characterizing irretractability via regularity of the
associated permutation group $\mathcal{G}(S, s)$, constructing the canonical group-indexed
irretractable family $(G, s_G)$, classifying all nonempty irretractable commutative
non-degenerate solutions up to isomorphism, and recovering the classification of finite
irretractable involutive solutions via elementary abelian $2$-groups.

## Main declarations

- `Papers.arxiv_2404_13758.isIrretractable_retMap`: $\mathrm{Ret}(S, s)$ is irretractable for any
  commutative non-degenerate solution $(S, s)$.
- `Papers.arxiv_2404_13758.isIrretractable_iff_isPretransitive_assocPermGroup`,
  `Papers.arxiv_2404_13758.isIrretractable_iff_isRegular_assocPermGroup`: characterization of
  irretractability via pretransitivity (arbitrary $S$) and regularity (nonempty $S$, without
  finiteness) of $\mathcal{G}(S, s)$.
- `Papers.arxiv_2404_13758.groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isSolution_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isCommutative_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.bijective_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isIrretractable_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.groupIrretractableAssocPermEquiv`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_iff`: the canonical
  irretractable solution $s_G(g, h) = (g, g^{-1}h)$ on any group $G$, $\mathcal{G}(G, s_G) \cong
  G$, and faithfulness of isomorphism classes $(G, s_G) \cong (G', s_{G'}) \iff G \cong G'$.
- `Papers.arxiv_2404_13758.addGroupNegAddMap`,
  `Papers.arxiv_2404_13758.addGroupNegAddSolEquiv`: additive counterpart $(x, y) \mapsto (x, -x +
  y)$ and its canonical isomorphism with `Papers.arxiv_2404_13758.groupIrretractableMap
  (Multiplicative A)`.
- `Papers.arxiv_2404_13758.solEquivGroupIrretractableMapOfBase`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_assocPermGroup`,
  `Papers.arxiv_2404_13758.solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_iff_mulEquiv`: classification
  of nonempty irretractable commutative non-degenerate solutions as $(\mathcal{G}(S, s),
  s_{\mathcal{G}(S, s)})$ and uniqueness from the isomorphism class of $\mathcal{G}(S, s)$ (without
  assuming finiteness).
- `Papers.arxiv_2404_13758.involutive_groupIrretractableMap_iff`,
  `Papers.arxiv_2404_13758.isElemAbelian_assocPermGroup_of_involutive`,
  `Papers.arxiv_2404_13758.exists_isElemAbelian_solEquiv_of_involutive`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_iff_card_eq_of_involutive_of_isIrretractable`:
  characterization of involutive irretractable solutions via elementary abelian $2$-groups and
  cardinality classification in the finite case.
- Concrete verification witnesses covering finite non-abelian irretractable solutions
  (`Perm (Fin 3)`), finite order-$4$ non-isomorphic irretractable solutions, and infinite
  irretractable solutions (`ℤ`).

## Source correspondence

References labels in `main_ArXiv.tex` (`arXiv:2404.13758v1`,
Section 4, lines 361--484):

- `\label{retrirr}` (lines 370--385): `Papers.arxiv_2404_13758.isIrretractable_retMap`.
- `\label{carattirr}` (lines 389--396):
  `Papers.arxiv_2404_13758.isIrretractable_iff_isRegular_assocPermGroup` (generalized to
  arbitrary nonempty, possibly infinite, sets $S$).
- `\label{esfond}` (lines 413--426): `Papers.arxiv_2404_13758.groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isSolution_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isCommutative_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.bijective_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.isIrretractable_groupIrretractableMap`,
  `Papers.arxiv_2404_13758.groupIrretractableAssocPermEquiv`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_iff`.
- `\label{classif}` (lines 430--446):
  `Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_assocPermGroup` (generalized
  to arbitrary nonempty, possibly infinite, sets $S$).
- `\label{coroclass}` (lines 465--471):
  `Papers.arxiv_2404_13758.solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_iff_mulEquiv` (generalized to
  arbitrary nonempty, possibly infinite, sets $S$).
- Involutive corollary (lines 475--483):
  `Papers.arxiv_2404_13758.involutive_groupIrretractableMap_iff`,
  `Papers.arxiv_2404_13758.isElemAbelian_assocPermGroup_of_involutive`,
  `Papers.arxiv_2404_13758.exists_isElemAbelian_solEquiv_of_involutive`,
  `Papers.arxiv_2404_13758.nonempty_solEquiv_iff_card_eq_of_involutive_of_isIrretractable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13758
open Pentagon

/-! ### 1. Irretractability of `Ret(S, s)` and Regularity of `assocPermGroup` -/

section RetractionAndRegularity
variable {S : Type*} {s : S × S → S × S}

/-- For every commutative non-degenerate pentagon solution `(S, s)`, its retraction
`Ret(S, s)` is irretractable. -/
theorem isIrretractable_retMap (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : IsIrretractable (retMap hs hc hnd) := by
  intro q₁ q₂ hq
  induction q₁ using Ret.inductionOn with | h x =>
  induction q₂ using Ret.inductionOn with | h y =>
  rw [retMk_eq_iff]
  have hz : theta (retMap hs hc hnd) (retMk hs hc x) (retMk hs hc x) =
      theta (retMap hs hc hnd) (retMk hs hc y) (retMk hs hc x) := congrFun hq (retMk hs hc x)
  rw [theta_retMap_mk, theta_retMap_mk, retMk_eq_iff] at hz
  have hperm : thetaPerm hnd (theta s x x) = thetaPerm hnd (theta s y x) :=
    Equiv.ext fun w ↦ congrFun hz w
  rw [thetaPerm_theta_eq hs hc hnd x x, thetaPerm_theta_eq hs hc hnd y x] at hperm
  have hinv : (thetaPerm hnd x)⁻¹ = (thetaPerm hnd y)⁻¹ := mul_left_cancel hperm
  have hpeq : thetaPerm hnd x = thetaPerm hnd y := inv_inj.mp hinv
  exact funext fun w ↦ Equiv.ext_iff.mp hpeq w

/-- A commutative non-degenerate pentagon solution is irretractable iff `assocPermGroup hnd`
acts pretransitively on `S`. -/
theorem isIrretractable_iff_isPretransitive_assocPermGroup (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    IsIrretractable s ↔ MulAction.IsPretransitive (assocPermGroup hnd) S := by
  constructor
  · intro hirr
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨z₁, hz₁_orb, hz₁_id⟩ := exists_theta_eq_id_of_mem_orbit hs hc hnd x
    obtain ⟨z₂, hz₂_orb, hz₂_id⟩ := exists_theta_eq_id_of_mem_orbit hs hc hnd y
    have hzeq : z₁ = z₂ := hirr (hz₁_id.trans hz₂_id.symm)
    subst hzeq
    obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp hz₁_orb
    obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp hz₂_orb
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    rw [mul_smul, hg₁, ← hg₂, inv_smul_smul]
  · intro htrans x y hxy
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (assocPermGroup hnd) x y
    have hperm := thetaPerm_smul_eq hs hc hnd g x
    rw [hg] at hperm
    have heq : thetaPerm hnd x = thetaPerm hnd y := Equiv.ext fun w ↦ congrFun hxy w
    rw [heq] at hperm
    have hg1 : (g : Equiv.Perm S)⁻¹ = 1 := mul_eq_left.mp hperm.symm
    have hg_one : g = 1 := Subtype.ext (inv_eq_one.mp hg1)
    rw [← hg, hg_one, one_smul]

/-- For any nonempty (possibly infinite) commutative non-degenerate pentagon solution `(S, s)`,
`(S, s)` is irretractable iff `assocPermGroup hnd` acts regularly on `S`. -/
theorem isIrretractable_iff_isRegular_assocPermGroup [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    IsIrretractable s ↔ MulAction.IsRegular (assocPermGroup hnd) S := by
  rw [isIrretractable_iff_isPretransitive_assocPermGroup hs hc hnd, MulAction.isRegular_iff]
  exact ⟨fun h ↦ ⟨‹Nonempty S›, h, isSemiregular_assocPermGroup hs hc hnd⟩, fun h ↦ h.2.1⟩

private theorem isIrretractable_mp {S' : Type*} {s' : S' × S' → S' × S'}
    (e : YangBaxter.SolEquiv s s') (hirr : IsIrretractable s) : IsIrretractable s' := by
  intro x' y' hxy
  apply e.symm.injective
  refine hirr (funext fun z ↦ e.injective ?_)
  have hx := congrFun hxy (e z)
  have h1 : e (theta s (e.symm x') z) = theta s' x' (e z) := by
    have h := (SolEquiv.map_theta e (e.symm x') z).symm
    rwa [YangBaxter.SolEquiv.apply_symm_apply] at h
  have h2 : e (theta s (e.symm y') z) = theta s' y' (e z) := by
    have h := (SolEquiv.map_theta e (e.symm y') z).symm
    rwa [YangBaxter.SolEquiv.apply_symm_apply] at h
  exact h1.trans (hx.trans h2.symm)

/-- Solution equivalences preserve irretractability. -/
theorem SolEquiv.isIrretractable_iff {S' : Type*} {s' : S' × S' → S' × S'}
    (e : YangBaxter.SolEquiv s s') : IsIrretractable s ↔ IsIrretractable s' :=
  ⟨isIrretractable_mp e, isIrretractable_mp (YangBaxter.SolEquiv.symm e)⟩

end RetractionAndRegularity

/-! ### 2. Canonical Irretractable Solutions `(G, s_G)` and Additive Counterparts -/

section GroupConstruction

/-- Canonical irretractable solution map $s_G(g, h) = (g, g^{-1}h)$ on any group `G`. -/
def groupIrretractableMap (G : Type*) [Group G] : G × G → G × G :=
  fun p ↦ (p.1, p.1⁻¹ * p.2)

lemma groupIrretractableMap_def (G : Type*) [Group G] :
    groupIrretractableMap G = fun p ↦ (p.1, p.1⁻¹ * p.2) := rfl

@[simp, grind =]
lemma groupIrretractableMap_apply (G : Type*) [Group G] (g h : G) :
    groupIrretractableMap G (g, h) = (g, g⁻¹ * h) := rfl

/-- The first component operation `Pentagon.mul` of
`Papers.arxiv_2404_13758.groupIrretractableMap G` is left-zero. -/
@[simp, grind =]
theorem mul_groupIrretractableMap (G : Type*) [Group G] (g h : G) :
    mul (groupIrretractableMap G) g h = g := rfl

/-- The second component map `Pentagon.theta` of `Papers.arxiv_2404_13758.groupIrretractableMap
G` is left multiplication by `g⁻¹`. -/
@[simp, grind =]
theorem theta_groupIrretractableMap (G : Type*) [Group G] (g h : G) :
    theta (groupIrretractableMap G) g h = g⁻¹ * h := rfl

/-- `Papers.arxiv_2404_13758.groupIrretractableMap G` is a set-theoretic solution of the pentagon
equation. -/
theorem isSolution_groupIrretractableMap (G : Type*) [Group G] :
    IsSolution (groupIrretractableMap G) := by
  rw [isSolution_iff_equations]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun g h k ↦ ?_⟩
  simp only [mul_groupIrretractableMap, theta_groupIrretractableMap, mul_inv_rev, inv_inv]
  rw [mul_assoc h⁻¹ g (g⁻¹ * k), mul_inv_cancel_left]

/-- `Papers.arxiv_2404_13758.groupIrretractableMap G` is commutative. -/
theorem isCommutative_groupIrretractableMap (G : Type*) [Group G] :
    YangBaxter.IsCommutative (groupIrretractableMap G) :=
  isCommutative_of_mul_eq_fst fun _ _ ↦ rfl

/-- `Papers.arxiv_2404_13758.groupIrretractableMap G` is non-degenerate. -/
theorem isNondegenerate_groupIrretractableMap (G : Type*) [Group G] :
    IsNondegenerate (groupIrretractableMap G) :=
  fun g ↦ (Equiv.mulLeft g⁻¹).bijective

/-- `Papers.arxiv_2404_13758.groupIrretractableMap G` is bijective with inverse `(g, h) ↦ (g, g *
h)`. -/
theorem bijective_groupIrretractableMap (G : Type*) [Group G] :
    Function.Bijective (groupIrretractableMap G) :=
  (bijective_iff_isNondegenerate_of_mul_eq_fst fun _ _ ↦ rfl).mpr
    (isNondegenerate_groupIrretractableMap G)

/-- `Papers.arxiv_2404_13758.groupIrretractableMap G` is irretractable. -/
theorem isIrretractable_groupIrretractableMap (G : Type*) [Group G] :
    IsIrretractable (groupIrretractableMap G) := fun g h hgh ↦ by
  have h1 := congrFun hgh 1
  simp only [theta_groupIrretractableMap, mul_one, inv_inj] at h1
  exact h1

/-- The underlying semigroup `Pentagon.toSemigroup (isSolution_groupIrretractableMap G)` is a
left-zero semigroup. -/
theorem isLeftZeroSemigroup_toSemigroup_groupIrretractableMap (G : Type*) [Group G] :
    let _ := toSemigroup (isSolution_groupIrretractableMap G)
    Semigroup.IsLeftZeroSemigroup G :=
  fun _ _ ↦ rfl

/-- Explicit group isomorphism `G ≃* assocPermGroup (isNondegenerate_groupIrretractableMap G)`
sending `g` to left multiplication `h ↦ g * h = theta_{g⁻¹}(h)`. -/
noncomputable def groupIrretractableAssocPermEquiv (G : Type*) [Group G] :
    G ≃* assocPermGroup (isNondegenerate_groupIrretractableMap G) := by
  let hnd := isNondegenerate_groupIrretractableMap G
  have hform : ∀ p ∈ assocPermGroup hnd, ∀ y : G, p y = p 1 * y := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq =>
      rcases hq with ⟨x, rfl⟩
      intro y
      simp only [thetaPerm_coe, theta_groupIrretractableMap, mul_one]
    | one =>
      intro y
      simp only [Equiv.Perm.one_apply, one_mul]
    | mul f g _ _ ihf ihg =>
      intro y
      rw [Equiv.Perm.mul_apply, ihg y, ihf (g 1 * y), ← mul_assoc, ← ihf (g 1),
        ← Equiv.Perm.mul_apply]
    | inv f _ ihf =>
      intro y
      have hfinv : ∀ z : G, f (f⁻¹ z) = z := fun z ↦ by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have h1 : 1 = f 1 * f⁻¹ 1 := (hfinv 1).symm.trans (ihf (f⁻¹ 1))
      have hy : y = f 1 * f⁻¹ y := (hfinv y).symm.trans (ihf (f⁻¹ y))
      have hinv1 : f⁻¹ 1 = (f 1)⁻¹ := eq_inv_of_mul_eq_one_right h1.symm
      rw [hinv1]
      exact eq_inv_mul_of_mul_eq hy.symm
  refine ⟨⟨fun g ↦ ⟨thetaPerm hnd g⁻¹, thetaPerm_mem_assocPermGroup hnd g⁻¹⟩,
    fun p ↦ p.1 1, fun g ↦ ?_, fun p ↦ ?_⟩, fun g₁ g₂ ↦ ?_⟩
  · change (thetaPerm hnd g⁻¹) 1 = g
    simp only [thetaPerm_coe, theta_groupIrretractableMap, inv_inv, mul_one]
  · refine Subtype.ext (Equiv.ext fun y ↦ ?_)
    change (thetaPerm hnd (p.1 1)⁻¹) y = p.1 y
    simpa only [thetaPerm_coe, theta_groupIrretractableMap, inv_inv] using (hform p.1 p.2 y).symm
  · refine Subtype.ext (Equiv.ext fun y ↦ ?_)
    change (thetaPerm hnd (g₁ * g₂)⁻¹) y = (thetaPerm hnd g₁⁻¹ * thetaPerm hnd g₂⁻¹) y
    simp only [thetaPerm_coe, theta_groupIrretractableMap, Equiv.Perm.mul_apply, inv_inv,
      mul_assoc]

@[simp, grind =]
lemma groupIrretractableAssocPermEquiv_apply (G : Type*) [Group G] (g h : G) :
    (groupIrretractableAssocPermEquiv G g : Equiv.Perm G) h = g * h := by
  change (thetaPerm (isNondegenerate_groupIrretractableMap G) g⁻¹) h = g * h
  simp only [thetaPerm_coe, theta_groupIrretractableMap, inv_inv]

/-- Any group isomorphism `G ≃* G'` induces a solution equivalence between
`(G, s_G)` and `(G', s_{G'})`. -/
def groupIrretractableMapSolEquivOfMulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') :
    YangBaxter.SolEquiv (groupIrretractableMap G) (groupIrretractableMap G') where
  toEquiv := e.toEquiv
  map_sol g h := by
    simp only [MulEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, MulEquiv.coe_toEquiv,
      groupIrretractableMap_apply, map_mul, map_inv]

/-- Any solution equivalence `(G, s_G) ≃ (G', s_{G'})` arises from a group isomorphism
`G ≃* G'`. -/
def mulEquivOfGroupIrretractableSolEquiv {G G' : Type*} [Group G] [Group G']
    (e : YangBaxter.SolEquiv (groupIrretractableMap G) (groupIrretractableMap G')) :
    G ≃* G' :=
  have htheta : ∀ g h : G, e (g⁻¹ * h) = (e g)⁻¹ * e h := fun g h ↦ by
    simpa only [theta_groupIrretractableMap] using (SolEquiv.map_theta e g h).symm
  have hone : e 1 = 1 := by
    have h1 := htheta 1 1
    rw [inv_one, mul_one] at h1
    have h2 := congrArg (· * (e 1)⁻¹) h1
    rw [mul_inv_cancel, mul_assoc, mul_inv_cancel, mul_one] at h2
    exact inv_eq_one.mp h2.symm
  have hinv : ∀ g : G, e g⁻¹ = (e g)⁻¹ := fun g ↦ by
    have hg1 := htheta g 1
    rwa [mul_one, hone, mul_one] at hg1
  { toEquiv := e.toEquiv
    map_mul' g h := by
      have hh := htheta g⁻¹ h
      rw [inv_inv, hinv g, inv_inv] at hh
      exact hh }

/-- Two groups `G` and `G'` are isomorphic iff their canonical irretractable pentagon solutions
`(G, s_G)` and `(G', s_{G'})` are isomorphic. -/
theorem nonempty_solEquiv_groupIrretractableMap_iff (G G' : Type*) [Group G] [Group G'] :
    Nonempty (YangBaxter.SolEquiv (groupIrretractableMap G) (groupIrretractableMap G')) ↔
      Nonempty (G ≃* G') :=
  ⟨fun ⟨e⟩ ↦ ⟨mulEquivOfGroupIrretractableSolEquiv e⟩,
   fun ⟨e⟩ ↦ ⟨groupIrretractableMapSolEquivOfMulEquiv e⟩⟩

/-- Additive counterpart $s(x, y) = (x, -x + y)$ of
`Papers.arxiv_2404_13758.groupIrretractableMap` on any `AddGroup`. -/
def addGroupNegAddMap (A : Type*) [AddGroup A] : A × A → A × A :=
  fun p ↦ (p.1, -p.1 + p.2)

lemma addGroupNegAddMap_def (A : Type*) [AddGroup A] :
    addGroupNegAddMap A = fun p ↦ (p.1, -p.1 + p.2) := rfl

@[simp, grind =]
lemma addGroupNegAddMap_apply (A : Type*) [AddGroup A] (x y : A) :
    addGroupNegAddMap A (x, y) = (x, -x + y) := rfl

/-- Canonical solution equivalence between `(A, addGroupNegAddMap A)` and
`(Multiplicative A, groupIrretractableMap (Multiplicative A))`. -/
def addGroupNegAddSolEquiv (A : Type*) [AddGroup A] :
    YangBaxter.SolEquiv (addGroupNegAddMap A) (groupIrretractableMap (Multiplicative A)) where
  toEquiv := Multiplicative.ofAdd
  map_sol _ _ := rfl

/-- `Papers.arxiv_2404_13758.addGroupNegAddMap A` is a pentagon solution. -/
theorem isSolution_addGroupNegAddMap (A : Type*) [AddGroup A] :
    IsSolution (addGroupNegAddMap A) :=
  (SolEquiv.isSolution_iff (addGroupNegAddSolEquiv A)).mpr
    (isSolution_groupIrretractableMap (Multiplicative A))

/-- `Papers.arxiv_2404_13758.addGroupNegAddMap A` is commutative. -/
theorem isCommutative_addGroupNegAddMap (A : Type*) [AddGroup A] :
    YangBaxter.IsCommutative (addGroupNegAddMap A) :=
  (SolEquiv.isCommutative_iff (addGroupNegAddSolEquiv A)).mpr
    (isCommutative_groupIrretractableMap (Multiplicative A))

/-- `Papers.arxiv_2404_13758.addGroupNegAddMap A` is non-degenerate. -/
theorem isNondegenerate_addGroupNegAddMap (A : Type*) [AddGroup A] :
    IsNondegenerate (addGroupNegAddMap A) :=
  (SolEquiv.isNondegenerate_iff (addGroupNegAddSolEquiv A)).mpr
    (isNondegenerate_groupIrretractableMap (Multiplicative A))

/-- `Papers.arxiv_2404_13758.addGroupNegAddMap A` is irretractable. -/
theorem isIrretractable_addGroupNegAddMap (A : Type*) [AddGroup A] :
    IsIrretractable (addGroupNegAddMap A) :=
  (SolEquiv.isIrretractable_iff (addGroupNegAddSolEquiv A)).mpr
    (isIrretractable_groupIrretractableMap (Multiplicative A))

/-- Explicit group isomorphism `Multiplicative A ≃* assocPermGroup ...` for
`Papers.arxiv_2404_13758.addGroupNegAddMap A`. -/
noncomputable def addGroupNegAddAssocPermEquiv (A : Type*) [AddGroup A] :
    Multiplicative A ≃* assocPermGroup (isNondegenerate_addGroupNegAddMap A) :=
  (groupIrretractableAssocPermEquiv (Multiplicative A)).trans
    (SolEquiv.assocPermGroupMulEquiv (isNondegenerate_groupIrretractableMap (Multiplicative A))
      (isNondegenerate_addGroupNegAddMap A) (addGroupNegAddSolEquiv A).symm)

end GroupConstruction

/-! ### 3. Classification of Irretractable Solutions -/

section Classification
variable {S : Type*} {s : S × S → S × S}

/-- Explicit solution equivalence `(S, s) ≃ (assocPermGroup hnd, s_{assocPermGroup hnd})` from a
basepoint `z : S` with `thetaPerm hnd z = 1`, for any nonempty (possibly infinite) irretractable
commutative non-degenerate solution. -/
noncomputable def solEquivGroupIrretractableMapOfBase [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (hirr : IsIrretractable s)
    (z : S) (hz : thetaPerm hnd z = 1) :
    YangBaxter.SolEquiv s (groupIrretractableMap (assocPermGroup hnd)) where
  toEquiv := (((isIrretractable_iff_isRegular_assocPermGroup hs hc hnd).mp hirr).orbitEquiv z).symm
  map_sol x y := by
    have hreg : MulAction.IsRegular (assocPermGroup hnd) S :=
      (isIrretractable_iff_isRegular_assocPermGroup hs hc hnd).mp hirr
    let e := (hreg.orbitEquiv z).symm
    let g : assocPermGroup hnd := e x
    let h : assocPermGroup hnd := e y
    have hgx : g • z = x := (hreg.orbitEquiv z).apply_symm_apply x
    have hhy : h • z = y := (hreg.orbitEquiv z).apply_symm_apply y
    have hL := hirr.isLeftZeroSemigroup hs hc
    have hmul : mul s x y = x := hL x y
    have hth : theta s x y = (g⁻¹ * h) • z := by
      have hthp : thetaPerm hnd x = (g⁻¹ : Equiv.Perm S) := by
        calc thetaPerm hnd x = thetaPerm hnd (g • z) := by rw [hgx]
          _ = thetaPerm hnd z * (g : Equiv.Perm S)⁻¹ := thetaPerm_smul_eq hs hc hnd g z
          _ = (g : Equiv.Perm S)⁻¹ := by rw [hz, one_mul]
      calc theta s x y = thetaPerm hnd x y := rfl
        _ = (g⁻¹ : assocPermGroup hnd) • (h • z) := by rw [hthp, ← hhy]; rfl
        _ = (g⁻¹ * h) • z := (mul_smul g⁻¹ h z).symm
    have hfst : e x = e (s (x, y)).1 := congrArg e hmul.symm
    have hsnd : g⁻¹ * h = e (s (x, y)).2 := by
      change g⁻¹ * h = e (theta s x y)
      rw [hth]
      exact ((hreg.orbitEquiv z).symm_apply_apply (g⁻¹ * h)).symm
    exact Prod.ext hfst hsnd

/-- **Classification of irretractable solutions**: every nonempty (possibly infinite) irretractable
commutative non-degenerate pentagon solution `(S, s)` is isomorphic to
`(assocPermGroup hnd, groupIrretractableMap (assocPermGroup hnd))`. -/
theorem nonempty_solEquiv_groupIrretractableMap_assocPermGroup [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (hirr : IsIrretractable s) :
    Nonempty (YangBaxter.SolEquiv s (groupIrretractableMap (assocPermGroup hnd))) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨z, _, hz⟩ := exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd x₀
  exact ⟨solEquivGroupIrretractableMapOfBase hs hc hnd hirr z hz⟩

/-- For any group `G`, any nonempty (possibly infinite) irretractable commutative non-degenerate
solution `(S, s)` with `assocPermGroup hnd ≃* G` is isomorphic to `(G, s_G)`. -/
theorem solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv [Nonempty S] {G : Type*}
    [Group G] (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (hirr : IsIrretractable s) (e : assocPermGroup hnd ≃* G) :
    Nonempty (YangBaxter.SolEquiv s (groupIrretractableMap G)) := by
  obtain ⟨e₀⟩ := nonempty_solEquiv_groupIrretractableMap_assocPermGroup hs hc hnd hirr
  exact ⟨e₀.trans (groupIrretractableMapSolEquivOfMulEquiv e)⟩

/-- Characterization of when a nonempty commutative non-degenerate solution `(S, s)` is
isomorphic to `(G, s_G)`: iff `(S, s)` is irretractable and `assocPermGroup hnd ≃* G`. -/
theorem nonempty_solEquiv_groupIrretractableMap_iff_mulEquiv [Nonempty S] {G : Type*} [Group G]
    (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    Nonempty (YangBaxter.SolEquiv s (groupIrretractableMap G)) ↔
      IsIrretractable s ∧ Nonempty (assocPermGroup hnd ≃* G) := by
  constructor
  · rintro ⟨e⟩
    have hirr : IsIrretractable s :=
      (SolEquiv.isIrretractable_iff e).mpr (isIrretractable_groupIrretractableMap G)
    have hmul : assocPermGroup hnd ≃* G :=
      (SolEquiv.assocPermGroupMulEquiv hnd (isNondegenerate_groupIrretractableMap G) e).trans
        (groupIrretractableAssocPermEquiv G).symm
    exact ⟨hirr, ⟨hmul⟩⟩
  · rintro ⟨hirr, ⟨e⟩⟩
    exact solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv hs hc hnd hirr e

/-- Two nonempty irretractable commutative non-degenerate pentagon solutions are isomorphic iff
their associated permutation groups are isomorphic. -/
theorem nonempty_solEquiv_iff_assocPermGroup_of_isIrretractable {S' : Type*}
    [Nonempty S] [Nonempty S'] {s' : S' × S' → S' × S'}
    (hs : IsSolution s) (hs' : IsSolution s')
    (hc : YangBaxter.IsCommutative s) (hc' : YangBaxter.IsCommutative s')
    (hnd : IsNondegenerate s) (hnd' : IsNondegenerate s')
    (hirr : IsIrretractable s) (hirr' : IsIrretractable s') :
    Nonempty (YangBaxter.SolEquiv s s') ↔ Nonempty (assocPermGroup hnd ≃* assocPermGroup hnd') := by
  constructor
  · rintro ⟨e⟩
    exact ⟨SolEquiv.assocPermGroupMulEquiv hnd hnd' e⟩
  · rintro ⟨eG⟩
    obtain ⟨e₁⟩ := nonempty_solEquiv_groupIrretractableMap_assocPermGroup hs hc hnd hirr
    obtain ⟨e₂⟩ := nonempty_solEquiv_groupIrretractableMap_assocPermGroup hs' hc' hnd' hirr'
    exact ⟨(e₁.trans (groupIrretractableMapSolEquivOfMulEquiv eG)).trans e₂.symm⟩

end Classification

/-! ### 4. Involutive Irretractable Solutions and Elementary Abelian 2-Groups -/

section InvolutiveCorollary

/-- `(G, s_G)` is involutive iff every element of `G` squares to `1` (equivalently, `G` is an
elementary abelian $2$-group). -/
theorem involutive_groupIrretractableMap_iff (G : Type*) [Group G] :
    Function.Involutive (groupIrretractableMap G) ↔ (⊤ : Subgroup G).IsElemAbelian 2 := by
  constructor
  · intro hinv
    have hinv_sq : ∀ g : G, g⁻¹ * g⁻¹ = 1 := fun g ↦ by
      have hg := congrArg Prod.snd (hinv (g, 1))
      simpa only [groupIrretractableMap_apply, mul_one] using hg
    have hsq : ∀ g : G, g ^ 2 = 1 := fun g ↦ by
      rw [sq]
      simpa only [inv_inv] using hinv_sq g⁻¹
    have := Group.isMulCommutative_of_forall_sq_eq_one hsq
    exact ⟨inferInstance, fun g _ ↦ hsq g⟩
  · intro hE ⟨g, h⟩
    have hsq : g ^ 2 = 1 := hE.pow_eq_one trivial
    have hinv_eq : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    simp only [groupIrretractableMap_apply, hinv_eq, ← mul_assoc, ← sq, hsq, one_mul]

/-- If `(G, s_G)` arises from an elementary abelian $2$-group `G`, then `s_G` is involutive. -/
theorem involutive_groupIrretractableMap_of_isElemAbelian {G : Type*} [Group G]
    (hE : (⊤ : Subgroup G).IsElemAbelian 2) :
    Function.Involutive (groupIrretractableMap G) :=
  (involutive_groupIrretractableMap_iff G).mpr hE

/-- For any involutive pentagon solution `(S, s)`, `assocPermGroup` is an elementary abelian
$2$-group. -/
theorem isElemAbelian_assocPermGroup_of_involutive {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hinv : Function.Involutive s) :
    let hnd := isNondegenerate_of_involutive hs hinv
    (⊤ : Subgroup (assocPermGroup hnd)).IsElemAbelian 2 := by
  intro hnd
  have hc : YangBaxter.IsCommutative s := isCommutative_of_involutive hs hinv
  have hgen_sq : ∀ x : S, (thetaPerm hnd x) ^ 2 = 1 := fun x ↦ by
    ext y
    have hinv_pt := congrArg Prod.snd (hinv (x, y))
    have hcomm := ((isCommutative_iff_equations s).mp hc).2 x y
    simp only [← mul_apply, ← theta_apply] at hinv_pt
    rw [hcomm] at hinv_pt
    simpa only [sq, Equiv.Perm.mul_apply, thetaPerm_coe, Equiv.Perm.one_apply] using hinv_pt
  have hgen_inv : ∀ x : S, (thetaPerm hnd x)⁻¹ = thetaPerm hnd x := fun x ↦
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hgen_sq x)
  have hgen_comm : ∀ x y : S, thetaPerm hnd x * thetaPerm hnd y =
      thetaPerm hnd y * thetaPerm hnd x := fun x y ↦ by
    have hxy := thetaPerm_theta_eq hs hc hnd y x
    have hsq_xy : (thetaPerm hnd (theta s y x)) ^ 2 = 1 := hgen_sq (theta s y x)
    rw [hxy, hgen_inv y] at hsq_xy
    calc thetaPerm hnd x * thetaPerm hnd y
        = (thetaPerm hnd x * thetaPerm hnd y)⁻¹ :=
          (inv_eq_of_mul_eq_one_right (by rwa [← sq])).symm
      _ = (thetaPerm hnd y)⁻¹ * (thetaPerm hnd x)⁻¹ := mul_inv_rev _ _
      _ = thetaPerm hnd y * thetaPerm hnd x := by rw [hgen_inv y, hgen_inv x]
  have hperm_comm : ∀ p ∈ assocPermGroup hnd, ∀ q ∈ assocPermGroup hnd, p * q = q * p := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem p₀ hp₀ =>
      rcases hp₀ with ⟨x, rfl⟩
      intro q hq
      induction hq using Subgroup.closure_induction with
      | mem q₀ hq₀ =>
        rcases hq₀ with ⟨y, rfl⟩
        exact hgen_comm x y
      | one => simp only [mul_one, one_mul]
      | mul q₁ q₂ _ _ ih₁ ih₂ =>
        rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
      | inv q₀ _ ih =>
        have hqinv := congrArg (fun u ↦ q₀⁻¹ * u * q₀⁻¹) ih
        simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using hqinv.symm
    | one =>
      intro q _
      simp only [one_mul, mul_one]
    | mul p₁ p₂ _ _ ih₁ ih₂ =>
      intro q hq
      rw [mul_assoc, ih₂ q hq, ← mul_assoc, ih₁ q hq, mul_assoc]
    | inv p₀ _ ih =>
      intro q hq
      have hpinv := congrArg (fun u ↦ p₀⁻¹ * u * p₀⁻¹) (ih q hq)
      simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using hpinv.symm
  have hcomm_sub : IsMulCommutative (assocPermGroup hnd) :=
    ⟨⟨fun a b ↦ Subtype.ext (hperm_comm a.1 a.2 b.1 b.2)⟩⟩
  have hall_sq : ∀ g ∈ assocPermGroup hnd, g ^ 2 = 1 := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with ⟨x, rfl⟩
      exact hgen_sq x
    | one => simp only [one_pow]
    | mul p q hp hq ihp ihq =>
      have hpq : Commute p q := hperm_comm p hp q hq
      rw [hpq.mul_pow, ihp, ihq, mul_one]
    | inv p _ ihp => rw [inv_pow, ihp, inv_one]
  refine ⟨⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (hperm_comm a.1.1 a.1.2 b.1.1 b.1.2))⟩⟩,
    fun g _ ↦ Subtype.ext (hall_sq g.1 g.2)⟩

/-- Every nonempty irretractable involutive solution `(S, s)` is isomorphic to `(G, s_G)` for an
elementary abelian $2$-group `G`. -/
theorem exists_isElemAbelian_solEquiv_of_involutive.{u} {S : Type u} [Nonempty S]
    {s : S × S → S × S} (hs : IsSolution s) (hinv : Function.Involutive s)
    (hirr : IsIrretractable s) :
    ∃ (G : Type u) (_ : Group G), (⊤ : Subgroup G).IsElemAbelian 2 ∧
      Nonempty (YangBaxter.SolEquiv s (groupIrretractableMap G)) := by
  have hc := isCommutative_of_involutive hs hinv
  have hnd := isNondegenerate_of_involutive hs hinv
  exact ⟨assocPermGroup hnd, inferInstance, isElemAbelian_assocPermGroup_of_involutive hs hinv,
    nonempty_solEquiv_groupIrretractableMap_assocPermGroup hs hc hnd hirr⟩

/-- Two finite irretractable involutive solutions `(S, s)` and `(S', s')` are isomorphic iff
`Nat.card S = Nat.card S'`. -/
theorem nonempty_solEquiv_iff_card_eq_of_involutive_of_isIrretractable {S S' : Type*}
    [Finite S] [Finite S'] {s : S × S → S × S} {s' : S' × S' → S' × S'}
    (hs : IsSolution s) (hs' : IsSolution s')
    (hinv : Function.Involutive s) (hinv' : Function.Involutive s')
    (hirr : IsIrretractable s) (hirr' : IsIrretractable s') :
    Nonempty (YangBaxter.SolEquiv s s') ↔ Nat.card S = Nat.card S' := by
  constructor
  · rintro ⟨e⟩
    exact Nat.card_congr e.toEquiv
  · intro hcard
    rcases isEmpty_or_nonempty S with hE | hNE
    · have hnot : ¬ Nonempty S' := fun _ ↦ by
        have hpos : 0 < Nat.card S' := Nat.card_pos
        rw [← hcard, Nat.card_of_isEmpty] at hpos
        omega
      have hE' : IsEmpty S' := not_nonempty_iff.mp hnot
      exact ⟨{ toEquiv := Equiv.equivOfIsEmpty S S', map_sol x _ := isEmptyElim x }⟩
    · have hpos : 0 < Nat.card S' := by rw [← hcard]; exact Nat.card_pos
      have hNE' : Nonempty S' := Nat.card_pos_iff.mp hpos |>.1
      have hc := isCommutative_of_involutive hs hinv
      have hc' := isCommutative_of_involutive hs' hinv'
      have hnd := isNondegenerate_of_involutive hs hinv
      have hnd' := isNondegenerate_of_involutive hs' hinv'
      have heG := isElemAbelian_assocPermGroup_of_involutive hs hinv
      have heG' := isElemAbelian_assocPermGroup_of_involutive hs' hinv'
      have hsq : ∀ g : assocPermGroup hnd, g ^ 2 = 1 := fun g ↦ heG.pow_eq_one trivial
      have hsq' : ∀ g : assocPermGroup hnd', g ^ 2 = 1 := fun g ↦ heG'.pow_eq_one trivial
      have hcardG : Nat.card (assocPermGroup hnd) = Nat.card S := by
        rw [← natCard_ret_eq_natCard_assocPermGroup hs hc hnd]
        exact Nat.card_congr
          (Equiv.ofBijective (retMk hs hc)
            ((isIrretractable_iff_bijective_retMk hs hc).mp hirr)).symm
      have hcardG' : Nat.card (assocPermGroup hnd') = Nat.card S' := by
        rw [← natCard_ret_eq_natCard_assocPermGroup hs' hc' hnd']
        exact Nat.card_congr
          (Equiv.ofBijective (retMk hs' hc')
            ((isIrretractable_iff_bijective_retMk hs' hc').mp hirr')).symm
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨eG⟩ :=
        (Group.nonempty_mulEquiv_iff_card_eq_of_sq_eq_one hsq hsq').mpr
          (hcardG.trans (hcard.trans hcardG'.symm))
      exact (nonempty_solEquiv_iff_assocPermGroup_of_isIrretractable
        hs hs' hc hc' hnd hnd' hirr hirr').mpr ⟨eG⟩

end InvolutiveCorollary

/-! ### 5. Concrete Verification Witnesses -/

section Witnesses

/-- Concrete non-abelian finite irretractable solution witness on `Equiv.Perm (Fin 3)` of
cardinality `6` (non-involutive). -/
theorem groupIrretractable_perm_fin_three_witness :
    let s := groupIrretractableMap (Equiv.Perm (Fin 3))
    IsSolution s ∧
      YangBaxter.IsCommutative s ∧
      IsNondegenerate s ∧
      IsIrretractable s ∧
      ¬ Function.Involutive s ∧
      Nat.card (assocPermGroup (isNondegenerate_groupIrretractableMap (Equiv.Perm (Fin 3)))) =
        6 := by
  let s := groupIrretractableMap (Equiv.Perm (Fin 3))
  refine ⟨isSolution_groupIrretractableMap _, isCommutative_groupIrretractableMap _,
    isNondegenerate_groupIrretractableMap _, isIrretractable_groupIrretractableMap _, ?_, ?_⟩
  · intro hinv
    have hE := (involutive_groupIrretractableMap_iff (Equiv.Perm (Fin 3))).mp hinv
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hsq : σ ^ 2 = 1 := hE.pow_eq_one trivial
    exact absurd (DFunLike.congr_fun hsq 0) (by decide)
  · rw [← Nat.card_congr (groupIrretractableAssocPermEquiv (Equiv.Perm (Fin 3))).toEquiv]
    simpa only [show (3 * 2 : ℕ) = 6 by decide] using Group.SmallOrder.natCard_perm_fin_three

/-- Order-$4$ irretractable separation witness: `(ZMod 4, addGroupNegAddMap)` (non-involutive)
and `(ZMod 2 × ZMod 2, addGroupNegAddMap)` (involutive) are non-isomorphic irretractable solutions
of size `4`. -/
theorem irretractable_order_four_separation_witness :
    let s₄ := addGroupNegAddMap (ZMod 4)
    let s₂₂ := addGroupNegAddMap (ZMod 2 × ZMod 2)
    IsSolution s₄ ∧ IsIrretractable s₄ ∧ ¬ Function.Involutive s₄ ∧
      IsSolution s₂₂ ∧ IsIrretractable s₂₂ ∧ Function.Involutive s₂₂ ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₄ s₂₂) := by
  let s₄ := addGroupNegAddMap (ZMod 4)
  let s₂₂ := addGroupNegAddMap (ZMod 2 × ZMod 2)
  have hinv₂₂ : Function.Involutive s₂₂ := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
    simp only [s₂₂, addGroupNegAddMap_apply]
    ext <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
  have hnot_inv₄ : ¬ Function.Involutive s₄ := fun h ↦ by
    have h1 := congrArg Prod.snd (h (1, 0))
    revert h1
    decide
  refine ⟨isSolution_addGroupNegAddMap _, isIrretractable_addGroupNegAddMap _, hnot_inv₄,
    isSolution_addGroupNegAddMap _, isIrretractable_addGroupNegAddMap _, hinv₂₂, ?_⟩
  rintro ⟨e⟩
  have he' : YangBaxter.SolEquiv (groupIrretractableMap (Multiplicative (ZMod 4)))
      (groupIrretractableMap (Multiplicative (ZMod 2 × ZMod 2))) :=
    ((addGroupNegAddSolEquiv (ZMod 4)).symm.trans e).trans
      (addGroupNegAddSolEquiv (ZMod 2 × ZMod 2))
  obtain ⟨eG⟩ := (nonempty_solEquiv_groupIrretractableMap_iff
    (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2 × ZMod 2))).mp ⟨he'⟩
  let prodMul : Multiplicative (ZMod 2 × ZMod 2) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
        Multiplicative.ofAdd (Multiplicative.toAdd x).2)
      invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  exact Group.SmallOrder.not_nonempty_mulEquiv_zmod_four_prod_two ⟨eG.trans prodMul⟩

/-- Concrete involutive irretractable witness: any finite irretractable involutive solution of
cardinality `4` is isomorphic to `(ZMod 2 × ZMod 2, addGroupNegAddMap)`. -/
theorem involutive_irretractable_card_four_witness {S : Type*} [Finite S]
    {s : S × S → S × S} (hs : IsSolution s) (hinv : Function.Involutive s)
    (hirr : IsIrretractable s) (hcard : Nat.card S = 4) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod 2 × ZMod 2))) := by
  have hinv₂₂ : Function.Involutive (addGroupNegAddMap (ZMod 2 × ZMod 2)) :=
    fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
      simp only [addGroupNegAddMap_apply]
      ext <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
  refine (nonempty_solEquiv_iff_card_eq_of_involutive_of_isIrretractable hs
    (isSolution_addGroupNegAddMap _) hinv hinv₂₂ hirr
    (isIrretractable_addGroupNegAddMap _)).mpr ?_
  rw [hcard, Nat.card_prod, Nat.card_zmod]

/-- Infinite irretractable non-involutive witness on `ℤ`, realizing `groupIrretractableMap` on an
infinite non-cyclic-finite carrier where `Ret(ℤ, s_ℤ)` is itself irretractable. -/
theorem infinite_irretractable_int_witness :
    let s := addGroupNegAddMap ℤ
    Infinite ℤ ∧
      IsSolution s ∧
      YangBaxter.IsCommutative s ∧
      IsNondegenerate s ∧
      IsIrretractable s ∧
      IsIrretractable (retMap (isSolution_addGroupNegAddMap ℤ)
        (isCommutative_addGroupNegAddMap ℤ) (isNondegenerate_addGroupNegAddMap ℤ)) ∧
      MulAction.IsRegular
        (assocPermGroup (isNondegenerate_addGroupNegAddMap ℤ)) ℤ := by
  let s := addGroupNegAddMap ℤ
  have hs := isSolution_addGroupNegAddMap ℤ
  have hc := isCommutative_addGroupNegAddMap ℤ
  have hnd := isNondegenerate_addGroupNegAddMap ℤ
  have hirr := isIrretractable_addGroupNegAddMap ℤ
  exact ⟨inferInstance, hs, hc, hnd, hirr, isIrretractable_retMap hs hc hnd,
    (isIrretractable_iff_isRegular_assocPermGroup hs hc hnd).mp hirr⟩

end Witnesses

end Papers.arxiv_2404_13758
