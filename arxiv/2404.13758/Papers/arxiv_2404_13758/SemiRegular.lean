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

public import PaperLib.Algebra.YangBaxter.PentagonEquation
public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle

/-!
# Section 2: Commutative Non-Degenerate Solutions and Semi-Regular Groups

This module formalizes Section 2 of Marco Castelli, *On commutative set-theoretic solutions of the
Pentagon Equation* (`arXiv:2404.13758v1`), connecting commutative non-degenerate set-theoretic
solutions of the pentagon equation to semiregular actions of their associated permutation groups
and building commutative non-degenerate solutions from semiregular automorphism groups and
left-zero semigroup congruences.

## Main declarations

- `Papers.arxiv_2404_13758.thetaPerm_theta_eq`,
  `Papers.arxiv_2404_13758.exists_thetaPerm_eq_one_of_mem_orbit`,
  `Papers.arxiv_2404_13758.exists_theta_eq_id_of_mem_orbit`: existence of an element with trivial
  $\theta_z$ in every $\mathcal{G}(S, s)$-orbit.
- `Papers.arxiv_2404_13758.thetaPerm_smul_eq`, `Papers.arxiv_2404_13758.theta_smul_eq`,
  `Papers.arxiv_2404_13758.isSemiregular_assocPermGroup`: transformation law $\theta_{g(z)} =
  \theta_z \circ g^{-1}$ and semiregularity of the action of $\mathcal{G}(S, s)$ on $S$, proved
  without assuming finiteness of $S$.
- `Papers.arxiv_2404_13758.instMulActionMulAut`,
  `Papers.arxiv_2404_13758.isBlock_conClass_of_isSemiregular`,
  `Papers.arxiv_2404_13758.isBlockSystem_conClasses_of_isSemiregular`,
  `Papers.arxiv_2404_13758.isBlockSystem_conRange_of_isSemiregular`: automatic block-system
  property for congruence classes meeting every orbit of a semiregular automorphism subgroup
  uniquely.
- `Papers.arxiv_2404_13758.cosimpoRep`, `Papers.arxiv_2404_13758.cosimpoGroupElem`,
  `Papers.arxiv_2404_13758.cosimpoTheta`, `Papers.arxiv_2404_13758.cosimpoTheta_smul_apply`,
  `Papers.arxiv_2404_13758.cosimpoTheta_apply_smul_mem`, `Papers.arxiv_2404_13758.cosimpoMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_cosimpoMap`,
  `Papers.arxiv_2404_13758.isSolution_cosimpoMap`,
  `Papers.arxiv_2404_13758.isCommutative_cosimpoMap`,
  `Papers.arxiv_2404_13758.assocPermGroup_cosimpoMap_le`: construction of commutative
  non-degenerate solutions from a weak commutative semigroup, a congruence with left-zero quotient,
  and a semiregular automorphism subgroup.
- `Papers.arxiv_2404_13758.isWeakCommutative_leftGroup_iff`,
  `Papers.arxiv_2404_13758.leftGroupAutHom`, `Papers.arxiv_2404_13758.leftGroupAutSubgroup`,
  `Papers.arxiv_2404_13758.isSemiregular_leftGroupAutSubgroup`,
  `Papers.arxiv_2404_13758.leftGroupCon`,
  `Papers.arxiv_2404_13758.isLeftZeroSemigroup_leftGroupCon_quotient`,
  `Papers.arxiv_2404_13758.existsUnique_orbit_and_leftGroupCon`,
  `Papers.arxiv_2404_13758.isBlockSystem_leftGroupCon`,
  `Papers.arxiv_2404_13758.leftGroupCosimpoMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftGroupCosimpoMap`,
  `Papers.arxiv_2404_13758.isSolution_leftGroupCosimpoMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftGroupCosimpoMap_iff`,
  `Papers.arxiv_2404_13758.isCommutative_leftGroupCosimpoMap_of_commGroup`,
  `Papers.arxiv_2404_13758.isRegular_top_perm_leftZeroSemigroup_fin_two`,
  `Papers.arxiv_2404_13758.not_isWeakCommutative_leftGroup_fin_two_perm_fin_three`,
  `Papers.arxiv_2404_13758.not_isCommutative_leftGroupCosimpoMap_fin_two_perm_fin_three`, and
  `isSolution_and_isNondegenerate_leftGroupCosimpoMap_fin_two_perm_fin_three` (in
  `Papers.arxiv_2404_13758`): left-group example $E \times G$, abelianness characterization,
  repaired `[CommGroup G]` corollary, and concrete non-abelian counterexample.
- `Papers.arxiv_2404_13758.leftZeroPermTheta`, `Papers.arxiv_2404_13758.leftZeroPermMap`,
  `Papers.arxiv_2404_13758.leftZeroPermTheta_rep`,
  `Papers.arxiv_2404_13758.leftZeroPermTheta_smul`,
  `Papers.arxiv_2404_13758.mul_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.theta_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.assocPermGroup_leftZeroPermMap_le`: specialized construction of
  commutative non-degenerate solutions on left-zero semigroups from semiregular permutation
  subgroups.

## Source correspondence

References labels in `main_ArXiv.tex` (`arXiv:2404.13758v1`,
Section 2, lines 204--287):

- `\label{lemimp1}`: `Papers.arxiv_2404_13758.exists_theta_eq_id_of_mem_orbit`,
  `Papers.arxiv_2404_13758.exists_thetaPerm_eq_one_of_mem_orbit`.
- `\label{lemimp11}`: `Papers.arxiv_2404_13758.thetaPerm_smul_eq`,
  `Papers.arxiv_2404_13758.theta_smul_eq` (generalized to arbitrary, possibly infinite, sets
  $S$).
- `\label{teo1}`: `Papers.arxiv_2404_13758.isSemiregular_assocPermGroup` (generalized to
  arbitrary, possibly infinite, sets $S$).
- `\label{cosimpo}`: `Papers.arxiv_2404_13758.isBlockSystem_conClasses_of_isSemiregular`,
  `Papers.arxiv_2404_13758.cosimpoTheta`, `Papers.arxiv_2404_13758.cosimpoMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_cosimpoMap`,
  `Papers.arxiv_2404_13758.isSolution_cosimpoMap`,
  `Papers.arxiv_2404_13758.isCommutative_cosimpoMap`,
  `Papers.arxiv_2404_13758.assocPermGroup_cosimpoMap_le`.
- Example (lines 273--275, left group $E \times G$):
  `Papers.arxiv_2404_13758.isWeakCommutative_leftGroup_iff`,
  `Papers.arxiv_2404_13758.leftGroupCosimpoMap`,
  `Papers.arxiv_2404_13758.isSolution_leftGroupCosimpoMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftGroupCosimpoMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftGroupCosimpoMap_iff`,
  `Papers.arxiv_2404_13758.isCommutative_leftGroupCosimpoMap_of_commGroup`,
  `Papers.arxiv_2404_13758.not_isWeakCommutative_leftGroup_fin_two_perm_fin_three`,
  `Papers.arxiv_2404_13758.not_isCommutative_leftGroupCosimpoMap_fin_two_perm_fin_three`.
- `\label{coroperir}`: `Papers.arxiv_2404_13758.leftZeroPermTheta`,
  `Papers.arxiv_2404_13758.leftZeroPermMap`, `Papers.arxiv_2404_13758.leftZeroPermTheta_rep`,
  `Papers.arxiv_2404_13758.leftZeroPermTheta_smul`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroPermMap`,
  `Papers.arxiv_2404_13758.isCommutative_leftZeroPermMap`.

## Formalization Notes

- **Left-group example (lines 273--275), statement discrepancy**: The source asserts that for an
  arbitrary left group $S \cong E \times G$ ($E$ a left-zero semigroup, $G$ a group), all
  hypotheses of `\label{cosimpo}` hold and yield a commutative non-degenerate solution. In fact,
  `E × G` is weak commutative if and only if $G$ is abelian (`isWeakCommutative_leftGroup_iff`),
  and the resulting map `leftGroupCosimpoMap` is commutative if and only if $G$ is abelian
  (`isCommutative_leftGroupCosimpoMap_iff`). For non-abelian $G$, `leftGroupCosimpoMap` remains a
  non-degenerate solution (`isSolution_leftGroupCosimpoMap`,
  `isNondegenerate_leftGroupCosimpoMap`) but fails to be commutative (witnessed on
  `LeftZeroSemigroup (Fin 2) × Equiv.Perm (Fin 3)`). Adding commutativity of $G$ repairs the claim
  (`isCommutative_leftGroupCosimpoMap_of_commGroup`).
- **Generalizations and redundant hypotheses**: `\label{lemimp11}` and `\label{teo1}` hold without
  finiteness of $S$, and in `\label{cosimpo}` the block-system hypothesis on the congruence
  partition follows automatically from semiregularity and unique orbit-class intersection
  (`isBlockSystem_conClasses_of_isSemiregular`).
-/

@[expose] public section

namespace Papers.arxiv_2404_13758
open Pentagon

/-! ### Orbit Representatives, Transformation Law, and Semiregularity of `assocPermGroup` -/

section SemiregularAssocPermGroup
variable {S : Type*}

/-- For a commutative non-degenerate pentagon solution, `thetaPerm hnd (theta s x y)` equals
`thetaPerm hnd y * (thetaPerm hnd x)⁻¹`. -/
theorem thetaPerm_theta_eq {s : S × S → S × S} (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x y : S) :
    thetaPerm hnd (theta s x y) = thetaPerm hnd y * (thetaPerm hnd x)⁻¹ := by
  have h3 := ((isSolution_iff_equations s).mp hs).2.2
  have hcomm := ((isCommutative_iff_equations s).mp hc).2
  refine eq_mul_inv_of_mul_eq (Equiv.Perm.ext fun z ↦ ?_)
  change theta s (theta s x y) (theta s x z) = theta s y z
  have hxy : theta s (mul s x y) z = theta s x z := congrFun (hcomm x y) z
  rw [← hxy]
  exact h3 x y z

/-- In every `assocPermGroup hnd`-orbit of a commutative non-degenerate pentagon solution, there
exists an element `z` with `thetaPerm hnd z = 1`. -/
theorem exists_thetaPerm_eq_one_of_mem_orbit {s : S × S → S × S} (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S) :
    ∃ z ∈ MulAction.orbit (assocPermGroup hnd) x, thetaPerm hnd z = 1 := by
  refine ⟨theta s x x, ⟨⟨thetaPerm hnd x, thetaPerm_mem_assocPermGroup hnd x⟩, rfl⟩, ?_⟩
  rw [thetaPerm_theta_eq hs hc hnd x x, mul_inv_cancel]

/-- In every `assocPermGroup hnd`-orbit of a commutative non-degenerate pentagon solution, there
exists an element `z` with `theta s z = id`. -/
theorem exists_theta_eq_id_of_mem_orbit {s : S × S → S × S} (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S) :
    ∃ z ∈ MulAction.orbit (assocPermGroup hnd) x, theta s z = id := by
  obtain ⟨z, hz_orb, hz_one⟩ := exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd x
  refine ⟨z, hz_orb, ?_⟩
  rw [← thetaPerm_coe hnd z, hz_one, Equiv.Perm.coe_one]

/-- Transformation law for `thetaPerm` under the action of `assocPermGroup hnd` on any (possibly
infinite) commutative non-degenerate pentagon solution:
`thetaPerm hnd (g • z) = thetaPerm hnd z * (g : Equiv.Perm S)⁻¹`. -/
theorem thetaPerm_smul_eq {s : S × S → S × S} (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (g : assocPermGroup hnd) (z : S) :
    thetaPerm hnd (g • z) = thetaPerm hnd z * (g : Equiv.Perm S)⁻¹ := by
  have hind : ∀ p ∈ assocPermGroup hnd, ∀ w : S,
      thetaPerm hnd (p w) = thetaPerm hnd w * p⁻¹ := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq =>
      rcases hq with ⟨x, rfl⟩
      intro w
      exact thetaPerm_theta_eq hs hc hnd x w
    | one =>
      intro w
      simp only [Equiv.Perm.one_apply, inv_one, mul_one]
    | mul f q _ _ ihf ihq =>
      intro w
      rw [Equiv.Perm.mul_apply, ihf (q w), ihq w, mul_assoc, mul_inv_rev]
    | inv f _ ihf =>
      intro w
      have hfw := ihf (f⁻¹ w)
      have hff : f (f⁻¹ w) = w := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hff] at hfw
      exact eq_mul_inv_of_mul_eq hfw.symm
  exact hind g.1 g.2 z

/-- Functional form of `thetaPerm_smul_eq`:
`theta s (g • z) = theta s z ∘ ⇑((g : Equiv.Perm S)⁻¹)`. -/
theorem theta_smul_eq {s : S × S → S × S} (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (g : assocPermGroup hnd) (z : S) :
    theta s (g • z) = theta s z ∘ ⇑((g : Equiv.Perm S)⁻¹) := by
  rw [← thetaPerm_coe hnd (g • z), thetaPerm_smul_eq hs hc hnd g z, Equiv.Perm.coe_mul,
    thetaPerm_coe]

/-- The associated permutation group `assocPermGroup hnd` of any (possibly infinite) commutative
non-degenerate pentagon solution acts semiregularly on `S`. -/
theorem isSemiregular_assocPermGroup {s : S × S → S × S} (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    MulAction.IsSemiregular (assocPermGroup hnd) S := by
  rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
  intro g z hg
  have htheta := (thetaPerm_smul_eq hs hc hnd g z).symm.trans (congrArg (thetaPerm hnd) hg)
  have hinv : (g : Equiv.Perm S)⁻¹ = 1 := mul_eq_left.mp htheta
  exact Subtype.ext (inv_eq_one.mp hinv)

end SemiregularAssocPermGroup

/-! ### Semiregular Automorphism Actions, Block Systems, and General Construction -/

section CosimpoConstruction

/-- Tautological evaluation action of `MulAut M` on any multiplicative magma `M`, extending
`MulAut.applyMulAction` from monoids to arbitrary `[Mul M]` types. -/
scoped instance (priority := low) instMulActionMulAut (M : Type*) [Mul M] :
    MulAction (MulAut M) M where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Evaluation of the scalar action of `MulAut M` on a `[Mul M]` type. -/
theorem mulAut_smul_apply {M : Type*} [Mul M] (f : MulAut M) (x : M) : f • x = f x := rfl

/-- Elements of a subgroup of `MulAut S` preserve multiplication under their scalar action. -/
theorem subgroup_mulAut_smul_mul {S : Type*} [Mul S] {G : Subgroup (MulAut S)}
    (g : G) (x y : S) : g • (x * y) = (g • x) * (g • y) :=
  (g : MulAut S).map_mul x y

/-- Each congruence class `{y : S | c x y}` is a block for `G ≤ MulAut S` whenever `G` acts
semiregularly and every `G`-orbit intersects every `c`-class in a unique point. -/
theorem isBlock_conClass_of_isSemiregular {S : Type*} [Semigroup S]
    (c : Con S) (G : Subgroup (MulAut S)) (hsemi : MulAction.IsSemiregular G S)
    (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) (x : S) :
    MulAction.IsBlock G {y : S | c x y} := by
  rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
  rintro g ⟨a, ha₁, ha₂⟩
  obtain ⟨b, hb, hab⟩ := Set.mem_smul_set.mp ha₁
  have ha_eq_b : a = b := by
    refine (hrep b x).unique ⟨⟨g, hab⟩, c.symm ha₂⟩ ⟨MulAction.mem_orbit_self b, c.symm hb⟩
  have hg : g = 1 :=
    (MulAction.isSemiregular_iff_eq_one_of_smul_eq G S).mp hsemi g b (hab.trans ha_eq_b)
  subst hg
  ext z
  simp only [Set.mem_smul_set, one_smul, exists_eq_right]

/-- The partition `c.toSetoid.classes` of congruence classes is automatically a block system for
`G ≤ MulAut S` whenever `G` acts semiregularly and every `G`-orbit meets every `c`-class
uniquely. -/
theorem isBlockSystem_conClasses_of_isSemiregular {S : Type*} [Semigroup S]
    (c : Con S) (G : Subgroup (MulAut S)) (hsemi : MulAction.IsSemiregular G S)
    (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) :
    MulAction.IsBlockSystem G c.toSetoid.classes := by
  refine ⟨Setoid.isPartition_classes c.toSetoid, ?_⟩
  rintro B ⟨x, rfl⟩
  have heq : {y : S | c.toSetoid.r y x} = {y : S | c x y} := Set.ext fun _ ↦ ⟨c.symm, c.symm⟩
  rw [heq]
  exact isBlock_conClass_of_isSemiregular c G hsemi hrep x

/-- Range-indexed form of `isBlockSystem_conClasses_of_isSemiregular` for the partition
`Set.range fun x : S ↦ {y : S | c x y}`. -/
theorem isBlockSystem_conRange_of_isSemiregular {S : Type*} [Semigroup S]
    (c : Con S) (G : Subgroup (MulAut S)) (hsemi : MulAction.IsSemiregular G S)
    (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) :
    MulAction.IsBlockSystem G (Set.range fun x : S ↦ {y : S | c x y}) := by
  have heq : (Set.range fun x : S ↦ {y : S | c x y}) = c.toSetoid.classes := by
    ext B
    simp only [Set.mem_range, Setoid.classes, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, Set.ext fun y ↦ ⟨c.symm, c.symm⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, Set.ext fun y ↦ ⟨c.symm, c.symm⟩⟩
  rw [heq]
  exact isBlockSystem_conClasses_of_isSemiregular c G hsemi hrep

section CosimpoDefs
variable {S : Type*} [Semigroup S] (c : Con S) (G : Subgroup (MulAut S))
  (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) (t₀ : S)

/-- The unique representative in `MulAction.orbit G x` congruent to `t₀` modulo `c`. -/
noncomputable def cosimpoRep (x : S) : S :=
  (hrep x t₀).exists.choose

lemma cosimpoRep_def (x : S) : cosimpoRep c G hrep t₀ x = (hrep x t₀).exists.choose := rfl

/-- `cosimpoRep c G hrep t₀ x` belongs to `MulAction.orbit G x`. -/
theorem cosimpoRep_mem_orbit (x : S) :
    cosimpoRep c G hrep t₀ x ∈ MulAction.orbit G x :=
  (hrep x t₀).exists.choose_spec.1

/-- `cosimpoRep c G hrep t₀ x` is congruent to `t₀` modulo `c`. -/
theorem cosimpoRep_rel (x : S) : c (cosimpoRep c G hrep t₀ x) t₀ :=
  (hrep x t₀).exists.choose_spec.2

/-- Uniqueness characterization of `cosimpoRep`: any element of `MulAction.orbit G x` congruent to
`t₀` equals `cosimpoRep c G hrep t₀ x`. -/
theorem cosimpoRep_eq {x z : S} (hz_orb : z ∈ MulAction.orbit G x) (hz_rel : c z t₀) :
    cosimpoRep c G hrep t₀ x = z :=
  (hrep x t₀).unique ⟨cosimpoRep_mem_orbit c G hrep t₀ x, cosimpoRep_rel c G hrep t₀ x⟩
    ⟨hz_orb, hz_rel⟩

end CosimpoDefs

/-- For each `x : S`, there exists a unique `g : G` mapping `cosimpoRep c G hrep t₀ x` to `x`. -/
theorem existsUnique_cosimpoGroupElem {S : Type*} [Semigroup S] (c : Con S)
    (G : Subgroup (MulAut S)) (hsemi : MulAction.IsSemiregular G S)
    (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) (t₀ x : S) :
    ∃! g : G, g • cosimpoRep c G hrep t₀ x = x :=
  existsUnique_of_exists_of_unique
    (MulAction.mem_orbit_symm.mp (cosimpoRep_mem_orbit c G hrep t₀ x))
    fun _ _ h₁ h₂ ↦
      MulAction.IsSemiregular.smul_left_injective hsemi (cosimpoRep c G hrep t₀ x)
        (h₁.trans h₂.symm)

section CosimpoMapDefs
variable {S : Type*} [Semigroup S] (c : Con S) (G : Subgroup (MulAut S))
  (hsemi : MulAction.IsSemiregular G S)
  (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) (t₀ : S)

/-- The unique element `g : G` mapping `cosimpoRep c G hrep t₀ x` to `x`. -/
noncomputable def cosimpoGroupElem (x : S) : G :=
  (existsUnique_cosimpoGroupElem c G hsemi hrep t₀ x).exists.choose

lemma cosimpoGroupElem_def (x : S) :
    cosimpoGroupElem c G hsemi hrep t₀ x =
      (existsUnique_cosimpoGroupElem c G hsemi hrep t₀ x).exists.choose := rfl

/-- `cosimpoGroupElem c G hsemi hrep t₀ x` maps `cosimpoRep c G hrep t₀ x` to `x`. -/
theorem cosimpoGroupElem_smul (x : S) :
    cosimpoGroupElem c G hsemi hrep t₀ x • cosimpoRep c G hrep t₀ x = x :=
  (existsUnique_cosimpoGroupElem c G hsemi hrep t₀ x).exists.choose_spec

/-- Uniqueness of `cosimpoGroupElem`: if `c s t₀` and `g • s = x`, then `cosimpoGroupElem`
at `x` equals `g`. -/
theorem cosimpoGroupElem_eq {s x : S} {g : G} (hs : c s t₀) (hg : g • s = x) :
    cosimpoGroupElem c G hsemi hrep t₀ x = g := by
  have hrep_eq : cosimpoRep c G hrep t₀ x = s :=
    cosimpoRep_eq c G hrep t₀ ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩ hs
  refine MulAction.IsSemiregular.smul_left_injective hsemi s ?_
  calc
    cosimpoGroupElem c G hsemi hrep t₀ x • s
      = cosimpoGroupElem c G hsemi hrep t₀ x • cosimpoRep c G hrep t₀ x := by rw [hrep_eq]
    _ = x := cosimpoGroupElem_smul c G hsemi hrep t₀ x
    _ = g • s := hg.symm

/-- The `G`-valued family $\theta_x = g^{-1}$ where $x = g \cdot s$ with $s$ the representative of
the `G`-orbit of $x$ in the congruence class of `t₀`. -/
noncomputable def cosimpoTheta (x : S) : G :=
  (cosimpoGroupElem c G hsemi hrep t₀ x)⁻¹

lemma cosimpoTheta_def (x : S) :
    cosimpoTheta c G hsemi hrep t₀ x = (cosimpoGroupElem c G hsemi hrep t₀ x)⁻¹ := rfl

/-- If `c s t₀` and `g • s = x`, then `cosimpoTheta c G hsemi hrep t₀ x = g⁻¹`. -/
theorem cosimpoTheta_eq_inv_of_smul {s x : S} {g : G} (hs : c s t₀) (hg : g • s = x) :
    cosimpoTheta c G hsemi hrep t₀ x = g⁻¹ := by
  rw [cosimpoTheta_def, cosimpoGroupElem_eq c G hsemi hrep t₀ hs hg]

/-- If `c s t₀`, then `cosimpoTheta c G hsemi hrep t₀ (g • s) = g⁻¹`. -/
theorem cosimpoTheta_smul {s : S} (hs : c s t₀) (g : G) :
    cosimpoTheta c G hsemi hrep t₀ (g • s) = g⁻¹ :=
  cosimpoTheta_eq_inv_of_smul c G hsemi hrep t₀ hs rfl

/-- If `c s t₀`, then `cosimpoTheta c G hsemi hrep t₀ s = 1`. -/
theorem cosimpoTheta_of_rel {s : S} (hs : c s t₀) :
    cosimpoTheta c G hsemi hrep t₀ s = 1 := by
  simpa only [one_smul, inv_one] using cosimpoTheta_smul c G hsemi hrep t₀ hs 1

/-- Acting by `cosimpoTheta c G hsemi hrep t₀ x` on `x` yields `cosimpoRep c G hrep t₀ x`. -/
theorem cosimpoTheta_apply_smul_eq_rep (x : S) :
    cosimpoTheta c G hsemi hrep t₀ x • x = cosimpoRep c G hrep t₀ x := by
  rw [cosimpoTheta_def]
  exact inv_smul_eq_iff.mpr (cosimpoGroupElem_smul c G hsemi hrep t₀ x).symm

/-- Acting by `cosimpoTheta c G hsemi hrep t₀ x` on `x` lands in the congruence class of `t₀`. -/
theorem cosimpoTheta_apply_smul_rel (x : S) :
    c (cosimpoTheta c G hsemi hrep t₀ x • x) t₀ := by
  rw [cosimpoTheta_apply_smul_eq_rep]
  exact cosimpoRep_rel c G hrep t₀ x

/-- Acting by `cosimpoTheta c G hsemi hrep t₀ x` on `x` lands in `{y : S | c y t₀}`. -/
theorem cosimpoTheta_apply_smul_mem (x : S) :
    cosimpoTheta c G hsemi hrep t₀ x • x ∈ {y : S | c y t₀} :=
  cosimpoTheta_apply_smul_rel c G hsemi hrep t₀ x

/-- Membership in the congruence class of `t₀` characterizes `cosimpoTheta c G hsemi hrep t₀ x`:
`cosimpoTheta ... x = g` iff `c (g • x) t₀`. -/
theorem cosimpoTheta_eq_iff (x : S) (g : G) :
    cosimpoTheta c G hsemi hrep t₀ x = g ↔ c (g • x) t₀ := by
  constructor
  · rintro rfl
    exact cosimpoTheta_apply_smul_rel c G hsemi hrep t₀ x
  · intro hrel
    have hinv := cosimpoTheta_eq_inv_of_smul c G hsemi hrep t₀ hrel (inv_smul_smul g x)
    simpa only [inv_inv] using hinv

/-- Equivariance of `cosimpoTheta` under arbitrary `g : G`:
`cosimpoTheta c G hsemi hrep t₀ (g • x) = cosimpoTheta c G hsemi hrep t₀ x * g⁻¹`. -/
theorem cosimpoTheta_smul_apply (g : G) (x : S) :
    cosimpoTheta c G hsemi hrep t₀ (g • x) = cosimpoTheta c G hsemi hrep t₀ x * g⁻¹ := by
  rw [cosimpoTheta_eq_iff, mul_smul, inv_smul_smul]
  exact cosimpoTheta_apply_smul_rel c G hsemi hrep t₀ x

/-- When `c.Quotient` is a left-zero semigroup, `cosimpoTheta` is left-multiplicative:
`cosimpoTheta c G hsemi hrep t₀ (x * y) = cosimpoTheta c G hsemi hrep t₀ x`. -/
theorem cosimpoTheta_mul_eq (hL : Semigroup.IsLeftZeroSemigroup c.Quotient) (x y : S) :
    cosimpoTheta c G hsemi hrep t₀ (x * y) = cosimpoTheta c G hsemi hrep t₀ x := by
  rw [cosimpoTheta_eq_iff, subgroup_mulAut_smul_mul]
  let g := cosimpoTheta c G hsemi hrep t₀ x
  have hquot : c ((g • x) * (g • y)) (g • x) :=
    (Con.eq c).mp (Semigroup.isLeftZeroSemigroup_iff.mp hL (g • x : S) (g • y : S))
  exact c.trans hquot (cosimpoTheta_apply_smul_rel c G hsemi hrep t₀ x)

/-- Cocycle-type identity `cosimpoTheta ... (θ_x(y)) = θ_y * θ_x⁻¹` for `cosimpoTheta`. -/
theorem cosimpoTheta_smul_theta_eq (x y : S) :
    cosimpoTheta c G hsemi hrep t₀ ((cosimpoTheta c G hsemi hrep t₀ x : MulAut S) y) =
      cosimpoTheta c G hsemi hrep t₀ y * (cosimpoTheta c G hsemi hrep t₀ x)⁻¹ := by
  rw [cosimpoTheta_eq_iff]
  change c ((cosimpoTheta c G hsemi hrep t₀ y * (cosimpoTheta c G hsemi hrep t₀ x)⁻¹) •
    (cosimpoTheta c G hsemi hrep t₀ x • y)) t₀
  rw [mul_smul, inv_smul_smul]
  exact cosimpoTheta_apply_smul_rel c G hsemi hrep t₀ y

/-- The map $s : S \times S \to S \times S$ defined by
$s(x, y) = (x \cdot y, \theta_x(y))$ where $\theta_x = \mathrm{cosimpoTheta}(x)$. -/
noncomputable def cosimpoMap : S × S → S × S :=
  fun p ↦ (p.1 * p.2, ((cosimpoTheta c G hsemi hrep t₀ p.1 : MulAut S) p.2))

lemma cosimpoMap_def :
    cosimpoMap c G hsemi hrep t₀ =
      fun p ↦ (p.1 * p.2, ((cosimpoTheta c G hsemi hrep t₀ p.1 : MulAut S) p.2)) := rfl

@[simp, grind =]
lemma cosimpoMap_apply (x y : S) :
    cosimpoMap c G hsemi hrep t₀ (x, y) =
      (x * y, (cosimpoTheta c G hsemi hrep t₀ x : MulAut S) y) := rfl

/-- The first component operation of `cosimpoMap` agrees with multiplication on `S`. -/
theorem mul_cosimpoMap (x y : S) :
    mul (cosimpoMap c G hsemi hrep t₀) x y = x * y := rfl

/-- The second component map of `cosimpoMap` is evaluation by `cosimpoTheta`. -/
theorem theta_cosimpoMap (x y : S) :
    theta (cosimpoMap c G hsemi hrep t₀) x y =
      (cosimpoTheta c G hsemi hrep t₀ x : MulAut S) y := rfl

/-- `cosimpoMap` is always non-degenerate because every `cosimpoTheta ... x` is a semigroup
automorphism. -/
theorem isNondegenerate_cosimpoMap : IsNondegenerate (cosimpoMap c G hsemi hrep t₀) :=
  fun x ↦ (cosimpoTheta c G hsemi hrep t₀ x : MulAut S).bijective

/-- `cosimpoMap` is a set-theoretic solution of the pentagon equation whenever `c.Quotient` is a
left-zero semigroup (without requiring weak commutativity of `S`). -/
theorem isSolution_cosimpoMap (hL : Semigroup.IsLeftZeroSemigroup c.Quotient) :
    IsSolution (cosimpoMap c G hsemi hrep t₀) := by
  rw [isSolution_iff_equations]
  refine ⟨fun x y z ↦ mul_assoc x y z, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [mul_apply, theta_apply, cosimpoMap_apply]
    rw [cosimpoTheta_mul_eq c G hsemi hrep t₀ hL x y]
    exact ((cosimpoTheta c G hsemi hrep t₀ x : MulAut S).map_mul y z).symm
  · simp only [mul_apply, theta_apply, cosimpoMap_apply]
    rw [cosimpoTheta_mul_eq c G hsemi hrep t₀ hL x y,
      cosimpoTheta_smul_theta_eq c G hsemi hrep t₀ x y]
    change ((cosimpoTheta c G hsemi hrep t₀ y * (cosimpoTheta c G hsemi hrep t₀ x)⁻¹) •
      (cosimpoTheta c G hsemi hrep t₀ x • z)) =
      cosimpoTheta c G hsemi hrep t₀ y • z
    rw [mul_smul, inv_smul_smul]

/-- `cosimpoMap` is commutative whenever `S` is weak commutative and `c.Quotient` is a left-zero
semigroup. -/
theorem isCommutative_cosimpoMap (hwc : IsWeakCommutative S)
    (hL : Semigroup.IsLeftZeroSemigroup c.Quotient) :
    YangBaxter.IsCommutative (cosimpoMap c G hsemi hrep t₀) := by
  refine (isCommutative_iff_equations _).mpr ⟨fun x y z ↦ hwc x y z, fun x y ↦ funext fun z ↦ ?_⟩
  simp only [mul_apply, theta_apply, cosimpoMap_apply,
    cosimpoTheta_mul_eq c G hsemi hrep t₀ hL x y]

/-- The associated permutation group of `cosimpoMap` is contained in the image of `G` under
`MulAut.toPerm`. -/
theorem assocPermGroup_cosimpoMap_le :
    assocPermGroup (isNondegenerate_cosimpoMap c G hsemi hrep t₀) ≤
      G.map (MulAut.toPerm (M := S)) := by
  rw [assocPermGroup_def, Subgroup.closure_le]
  rintro p ⟨x, rfl⟩
  refine ⟨(cosimpoTheta c G hsemi hrep t₀ x : MulAut S), (cosimpoTheta c G hsemi hrep t₀ x).2, ?_⟩
  ext y
  rfl

end CosimpoMapDefs
end CosimpoConstruction

/-! ### Left-Group Example (`E × G`), Abelianness Characterization, and Counterexample -/

section LeftGroupExample

/-- A left group `E × G` (with `E` a left-zero semigroup and `G` a group) is weak commutative if
and only if `G` is abelian. -/
theorem isWeakCommutative_leftGroup_iff {E G : Type*} [Semigroup E] [Group G]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Nonempty E] :
    IsWeakCommutative (E × G) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro hwc a b
    obtain ⟨e⟩ := ‹Nonempty E›
    have hprod := congrArg Prod.snd (hwc (e, 1) (e, a) (e, b))
    simpa only [Prod.snd_mul, one_mul] using hprod
  · intro hcomm x y z
    refine Prod.ext ?_ ?_
    · change (x.1 * y.1) * z.1 = (x.1 * z.1) * y.1
      simp only [Semigroup.isLeftZeroSemigroup_iff.mp hLE]
    · change (x.2 * y.2) * z.2 = (x.2 * z.2) * y.2
      rw [mul_assoc, hcomm y.2 z.2, ← mul_assoc]

/-- Group homomorphism embedding `Equiv.Perm E` into `MulAut (E × G)` via `(e, f) ↦ (p e, f)` when
`E` is a left-zero semigroup. -/
def leftGroupAutHom {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] :
    Equiv.Perm E →* MulAut (E × G) where
  toFun p :=
    { toFun q := (p q.1, q.2)
      invFun q := (p.symm q.1, q.2)
      left_inv q := Prod.ext (p.symm_apply_apply q.1) rfl
      right_inv q := Prod.ext (p.apply_symm_apply q.1) rfl
      map_mul' q₁ q₂ := Prod.ext
        (by
          change p (q₁.1 * q₂.1) = p q₁.1 * p q₂.1
          rw [Semigroup.isLeftZeroSemigroup_iff.mp hLE,
            Semigroup.isLeftZeroSemigroup_iff.mp hLE])
        rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

@[simp, grind =]
lemma leftGroupAutHom_apply {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] (p : Equiv.Perm E) (e : E) (f : G) :
    leftGroupAutHom G hLE p (e, f) = (p e, f) := rfl

/-- Evaluation of `leftGroupAutHom G hLE p` as a scalar action on `E × G`. -/
theorem leftGroupAutHom_smul {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] (p : Equiv.Perm E) (e : E) (f : G) :
    (leftGroupAutHom G hLE p : MulAut (E × G)) • (e, f) = (p e, f) := rfl

/-- Subgroup of `MulAut (E × G)` induced by a subgroup `H ≤ Equiv.Perm E` acting on the first
coordinate. -/
def leftGroupAutSubgroup {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] (H : Subgroup (Equiv.Perm E)) :
    Subgroup (MulAut (E × G)) :=
  H.map (leftGroupAutHom G hLE)

lemma leftGroupAutSubgroup_def {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] (H : Subgroup (Equiv.Perm E)) :
    leftGroupAutSubgroup G hLE H = H.map (leftGroupAutHom G hLE) := rfl

/-- If `H ≤ Equiv.Perm E` acts semiregularly on `E`, then `leftGroupAutSubgroup G hLE H` acts
semiregularly on `E × G`. -/
theorem isSemiregular_leftGroupAutSubgroup {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hsemi : MulAction.IsSemiregular H E) :
    MulAction.IsSemiregular (leftGroupAutSubgroup G hLE H) (E × G) := by
  rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
  rintro ⟨g, hg⟩ ⟨e, f⟩ hfix
  obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp hg
  have he : (⟨h, hh⟩ : H) • e = e := by
    have h1 := congrArg Prod.fst hfix
    change (g (e, f)).1 = e at h1
    rwa [← hgh, leftGroupAutHom_apply] at h1
  have hh1 : (⟨h, hh⟩ : H) = 1 :=
    (MulAction.isSemiregular_iff_eq_one_of_smul_eq H E).mp hsemi ⟨h, hh⟩ e he
  have h1 : h = 1 := congrArg Subtype.val hh1
  refine Subtype.ext ?_
  change g = 1
  rw [← hgh, h1, map_one]

/-- Congruence on `E × G` given by equality in the first component. -/
def leftGroupCon (E G : Type*) [Semigroup E] [Group G] : Con (E × G) where
  r p q := p.1 = q.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' h₁ h₂ := by
    change _ * _ = _ * _
    rw [h₁, h₂]

lemma leftGroupCon_def (E G : Type*) [Semigroup E] [Group G] (p q : E × G) :
    leftGroupCon E G p q = (p.1 = q.1) := rfl

@[simp, grind =]
lemma leftGroupCon_iff (E G : Type*) [Semigroup E] [Group G] (p q : E × G) :
    leftGroupCon E G p q ↔ p.1 = q.1 := Iff.rfl

/-- When `E` is a left-zero semigroup, the quotient `(leftGroupCon E G).Quotient` is a left-zero
semigroup. -/
theorem isLeftZeroSemigroup_leftGroupCon_quotient {E G : Type*} [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] :
    Semigroup.IsLeftZeroSemigroup (leftGroupCon E G).Quotient := by
  intro q₁ q₂
  induction q₁ using Con.induction_on with | _ p₁ =>
  induction q₂ using Con.induction_on with | _ p₂ =>
  exact Quotient.sound (Semigroup.isLeftZeroSemigroup_iff.mp hLE p₁.1 p₂.1)

/-- For a regular action of `H` on `E`, every `leftGroupAutSubgroup G hLE H`-orbit in `E × G`
meets every `leftGroupCon E G`-class in a unique element. -/
theorem existsUnique_orbit_and_leftGroupCon {E G : Type*} [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (x y : E × G) :
    ∃! z : E × G,
      z ∈ MulAction.orbit (leftGroupAutSubgroup G hLE H) x ∧ leftGroupCon E G z y := by
  obtain ⟨h, hh⟩ := ((MulAction.isRegular_iff_existsUnique_smul H E).mp hreg).2 x.1 y.1
  refine ⟨(y.1, x.2),
    ⟨⟨⟨leftGroupAutHom G hLE h.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩, ?_⟩, rfl⟩, ?_⟩
  · exact Prod.ext hh.1 rfl
  · rintro z ⟨⟨⟨g, hg⟩, hgz⟩, hzy⟩
    obtain ⟨k, _, rfl⟩ := Subgroup.mem_map.mp hg
    have hz2 : z.2 = x.2 := (congrArg Prod.snd hgz).symm
    exact Prod.ext hzy hz2

/-- The first-component congruence partition on `E × G` is a block system for
`leftGroupAutSubgroup G hLE H`. -/
theorem isBlockSystem_leftGroupCon {E G : Type*} [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) :
    MulAction.IsBlockSystem (leftGroupAutSubgroup G hLE H) (leftGroupCon E G).toSetoid.classes :=
  isBlockSystem_conClasses_of_isSemiregular (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
    (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
    (existsUnique_orbit_and_leftGroupCon hLE hreg)

/-- The pentagon map `cosimpoMap` specialized to a left group `E × G`, a regular subgroup
`H ≤ Equiv.Perm E`, and basepoint `e₀ : E`. -/
noncomputable def leftGroupCosimpoMap {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ : E) : (E × G) × (E × G) → (E × G) × (E × G) :=
  cosimpoMap (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
    (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
    (existsUnique_orbit_and_leftGroupCon hLE hreg) (e₀, (1 : G))

lemma leftGroupCosimpoMap_def {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ : E) :
    leftGroupCosimpoMap G hLE hreg e₀ =
      cosimpoMap (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
        (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
        (existsUnique_orbit_and_leftGroupCon hLE hreg) (e₀, 1) := rfl

@[simp, grind =]
lemma leftGroupCosimpoMap_apply {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ e₁ e₂ : E) (f₁ f₂ : G) :
    leftGroupCosimpoMap G hLE hreg e₀ ((e₁, f₁), (e₂, f₂)) =
      ((e₁, f₁ * f₂), (((hreg.orbitEquiv e₀).symm e₁)⁻¹ • e₂, f₂)) := by
  rw [leftGroupCosimpoMap_def, cosimpoMap_apply]
  let h : H := (hreg.orbitEquiv e₀).symm e₁
  have hh : h • e₀ = e₁ := hreg.smul_orbitEquiv_symm e₀ e₁
  let g : leftGroupAutSubgroup G hLE H :=
    ⟨leftGroupAutHom G hLE h.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩
  have htheta : cosimpoTheta (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
      (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
      (existsUnique_orbit_and_leftGroupCon hLE hreg) (e₀, (1 : G)) (e₁, f₁) = g⁻¹ := by
    refine cosimpoTheta_eq_inv_of_smul _ _ _ _ _ (s := (e₀, f₁)) rfl ?_
    exact Prod.ext hh rfl
  refine Prod.ext (Prod.ext (Semigroup.isLeftZeroSemigroup_iff.mp hLE e₁ e₂) rfl) ?_
  rw [htheta]
  change (leftGroupAutHom G hLE h.1⁻¹ : MulAut (E × G)) • (e₂, f₂) = _
  rw [leftGroupAutHom_smul]
  rfl

/-- For every group `G`, `leftGroupCosimpoMap` is non-degenerate. -/
theorem isNondegenerate_leftGroupCosimpoMap {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ : E) :
    IsNondegenerate (leftGroupCosimpoMap G hLE hreg e₀) :=
  isNondegenerate_cosimpoMap (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
    (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
    (existsUnique_orbit_and_leftGroupCon hLE hreg) (e₀, 1)

/-- For every group `G` (even non-abelian), `leftGroupCosimpoMap` is a pentagon solution. -/
theorem isSolution_leftGroupCosimpoMap {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ : E) :
    IsSolution (leftGroupCosimpoMap G hLE hreg e₀) :=
  isSolution_cosimpoMap (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
    (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
    (existsUnique_orbit_and_leftGroupCon hLE hreg) (e₀, 1)
    (isLeftZeroSemigroup_leftGroupCon_quotient hLE)

/-- `leftGroupCosimpoMap` is a commutative map if and only if `G` is abelian. -/
theorem isCommutative_leftGroupCosimpoMap_iff {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [Group G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ : E) :
    YangBaxter.IsCommutative (leftGroupCosimpoMap G hLE hreg e₀) ↔ ∀ a b : G, a * b = b * a := by
  have hs := isSolution_leftGroupCosimpoMap G hLE hreg e₀
  rw [isCommutative_iff_isWeakCommutative hs]
  have htheta : ∀ x y : E × G,
      theta (leftGroupCosimpoMap G hLE hreg e₀)
        (mul (leftGroupCosimpoMap G hLE hreg e₀) x y) =
      theta (leftGroupCosimpoMap G hLE hreg e₀) x := by
    intro x y
    funext z
    simp only [theta_apply, mul_apply, leftGroupCosimpoMap_def, cosimpoMap_apply]
    rw [cosimpoTheta_mul_eq (leftGroupCon E G) (leftGroupAutSubgroup G hLE H)
      (isSemiregular_leftGroupAutSubgroup G hLE hreg.isSemiregular)
      (existsUnique_orbit_and_leftGroupCon hLE hreg) (e₀, (1 : G))
      (isLeftZeroSemigroup_leftGroupCon_quotient hLE) x y]
  have _ : Nonempty E := hreg.nonempty
  constructor
  · rintro ⟨hwc, _⟩
    exact (isWeakCommutative_leftGroup_iff hLE).mp hwc
  · intro hcomm
    exact ⟨(isWeakCommutative_leftGroup_iff hLE).mpr hcomm, htheta⟩

/-- Repaired positive corollary for the left-group example: when `G` is commutative,
`leftGroupCosimpoMap` is a commutative non-degenerate pentagon solution. -/
theorem isCommutative_leftGroupCosimpoMap_of_commGroup {E : Type*} (G : Type*) [Semigroup E]
    (hLE : Semigroup.IsLeftZeroSemigroup E) [CommGroup G] {H : Subgroup (Equiv.Perm E)}
    (hreg : MulAction.IsRegular H E) (e₀ : E) :
    YangBaxter.IsCommutative (leftGroupCosimpoMap G hLE hreg e₀) :=
  (isCommutative_leftGroupCosimpoMap_iff G hLE hreg e₀).mpr mul_comm

/-- The full permutation group `⊤ ≤ Equiv.Perm (LeftZeroSemigroup (Fin 2))` acts regularly on
`Semigroup.LeftZeroSemigroup (Fin 2)`. -/
theorem isRegular_top_perm_leftZeroSemigroup_fin_two :
    MulAction.IsRegular
      (⊤ : Subgroup (Equiv.Perm (Semigroup.LeftZeroSemigroup (Fin 2))))
      (Semigroup.LeftZeroSemigroup (Fin 2)) := by
  refine ⟨⟨⟨0⟩⟩, ⟨fun x y ↦ ?_⟩, ?_⟩
  · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (Equiv.Perm (Semigroup.LeftZeroSemigroup (Fin 2))) x y
    exact ⟨⟨g, trivial⟩, hg⟩
  · rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
    rintro ⟨g, _⟩ ⟨⟨i, hi⟩⟩ hfix
    refine Subtype.ext (Equiv.Perm.ext fun ⟨⟨k, hk⟩⟩ ↦ ?_)
    change g ⟨⟨k, hk⟩⟩ = ⟨⟨k, hk⟩⟩
    have hfix' : g ⟨⟨i, hi⟩⟩ = ⟨⟨i, hi⟩⟩ := hfix
    rcases hgk : g ⟨⟨k, hk⟩⟩ with ⟨⟨v, hv⟩⟩
    by_cases hki : k = i
    · subst hki
      exact hgk.symm.trans hfix'
    · have hne : (⟨⟨v, hv⟩⟩ : Semigroup.LeftZeroSemigroup (Fin 2)) ≠ ⟨⟨i, hi⟩⟩ := by
        rw [← hgk, ← hfix']
        exact g.injective.ne fun h ↦ hki (congrArg (fun x ↦ x.val.val) h)
      have hvi : v ≠ i := fun h ↦ hne (by subst h; rfl)
      have hvk : v = k := by omega
      subst hvk
      rfl

private lemma exists_noncomm_perm_fin_three :
    ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨a, b, fun h ↦ ?_⟩
  have h0 := DFunLike.congr_fun h 0
  have h1 : (a * b) 0 = 1 := by decide
  have h2 : (b * a) 0 = 2 := by decide
  rw [h1, h2] at h0
  exact absurd h0 (by decide)

/-- Concrete counterexample showing `Semigroup.LeftZeroSemigroup (Fin 2) × Equiv.Perm (Fin 3)` is
not weak commutative. -/
theorem not_isWeakCommutative_leftGroup_fin_two_perm_fin_three :
    ¬ IsWeakCommutative (Semigroup.LeftZeroSemigroup (Fin 2) × Equiv.Perm (Fin 3)) := by
  rw [isWeakCommutative_leftGroup_iff (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))]
  push Not
  exact exists_noncomm_perm_fin_three

/-- Concrete counterexample showing that the left-group construction on
`Semigroup.LeftZeroSemigroup (Fin 2) × Equiv.Perm (Fin 3)` does not produce a commutative
solution, even though it is a non-degenerate pentagon solution. -/
theorem not_isCommutative_leftGroupCosimpoMap_fin_two_perm_fin_three :
    ¬ YangBaxter.IsCommutative
      (leftGroupCosimpoMap (Equiv.Perm (Fin 3))
        (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
        isRegular_top_perm_leftZeroSemigroup_fin_two
        (⟨0⟩ : Semigroup.LeftZeroSemigroup (Fin 2))) := by
  rw [isCommutative_leftGroupCosimpoMap_iff]
  push Not
  exact exists_noncomm_perm_fin_three

/-- The non-commutative left-group counterexample on
`Semigroup.LeftZeroSemigroup (Fin 2) × Equiv.Perm (Fin 3)` still yields a valid non-degenerate
pentagon solution. -/
theorem isSolution_and_isNondegenerate_leftGroupCosimpoMap_fin_two_perm_fin_three :
    IsSolution
        (leftGroupCosimpoMap (Equiv.Perm (Fin 3))
          (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
          isRegular_top_perm_leftZeroSemigroup_fin_two
          (⟨0⟩ : Semigroup.LeftZeroSemigroup (Fin 2))) ∧
      IsNondegenerate
        (leftGroupCosimpoMap (Equiv.Perm (Fin 3))
          (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
          isRegular_top_perm_leftZeroSemigroup_fin_two
          (⟨0⟩ : Semigroup.LeftZeroSemigroup (Fin 2))) :=
  ⟨isSolution_leftGroupCosimpoMap (Equiv.Perm (Fin 3))
      (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
      isRegular_top_perm_leftZeroSemigroup_fin_two ⟨0⟩,
    isNondegenerate_leftGroupCosimpoMap (Equiv.Perm (Fin 3))
      (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
      isRegular_top_perm_leftZeroSemigroup_fin_two ⟨0⟩⟩

end LeftGroupExample

/-! ### Solutions on Left-Zero Semigroups from Semiregular Permutation Subgroups -/

section LeftZeroCorollary

/-- For each `x : S`, there exists a unique `g : G` mapping `rep (Quotient.mk'' x)` to `x`. -/
theorem existsUnique_leftZeroPermGroupElem {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x : S) :
    ∃! g : G, g • rep (Quotient.mk'' x) = x :=
  existsUnique_of_exists_of_unique
    (Quotient.exact (hrep (Quotient.mk'' x)).symm)
    fun _ _ h₁ h₂ ↦
      MulAction.IsSemiregular.smul_left_injective hsemi (rep (Quotient.mk'' x))
        (h₁.trans h₂.symm)

/-- For a semiregular permutation subgroup `G ≤ Equiv.Perm S` and orbit representatives
`rep : MulAction.orbitRel.Quotient G S → S`, `leftZeroPermTheta G hsemi rep hrep x` is the
inverse of the unique `g : G` mapping `rep ⟦x⟧` to `x`. -/
noncomputable def leftZeroPermTheta {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x : S) : G :=
  (existsUnique_leftZeroPermGroupElem G hsemi rep hrep x).exists.choose⁻¹

lemma leftZeroPermTheta_def {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x : S) :
    leftZeroPermTheta G hsemi rep hrep x =
      (existsUnique_leftZeroPermGroupElem G hsemi rep hrep x).exists.choose⁻¹ := rfl

private theorem leftZeroPermTheta_inv_smul {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x : S) :
    (leftZeroPermTheta G hsemi rep hrep x)⁻¹ • rep (Quotient.mk'' x) = x := by
  rw [leftZeroPermTheta_def, inv_inv]
  exact (existsUnique_leftZeroPermGroupElem G hsemi rep hrep x).exists.choose_spec

/-- If `g • rep q = x`, then `leftZeroPermTheta G hsemi rep hrep x = g⁻¹`. -/
theorem leftZeroPermTheta_eq_inv_of_smul {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (q : MulAction.orbitRel.Quotient G S) (g : G)
    {x : S} (hx : g • rep q = x) :
    leftZeroPermTheta G hsemi rep hrep x = g⁻¹ := by
  have hq : Quotient.mk'' x = q := by
    rw [← hx]
    exact (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)).trans (hrep q)
  have huniq : (leftZeroPermTheta G hsemi rep hrep x)⁻¹ = g := by
    refine MulAction.IsSemiregular.smul_left_injective hsemi (rep q) ?_
    change (leftZeroPermTheta G hsemi rep hrep x)⁻¹ • rep q = g • rep q
    conv_lhs => rw [← hq, leftZeroPermTheta_inv_smul]
    exact hx.symm
  exact inv_eq_iff_eq_inv.mp huniq

/-- For every orbit `q` and `g : G`, `leftZeroPermTheta G hsemi rep hrep (g • rep q) = g⁻¹`. -/
@[simp]
theorem leftZeroPermTheta_smul {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (q : MulAction.orbitRel.Quotient G S) (g : G) :
    leftZeroPermTheta G hsemi rep hrep (g • rep q) = g⁻¹ :=
  leftZeroPermTheta_eq_inv_of_smul G hsemi rep hrep q g rfl

/-- At the chosen orbit representative `rep q`, `leftZeroPermTheta G hsemi rep hrep (rep q) = 1`. -/
@[simp]
theorem leftZeroPermTheta_rep {S : Type*} (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (q : MulAction.orbitRel.Quotient G S) :
    leftZeroPermTheta G hsemi rep hrep (rep q) = 1 := by
  simpa only [one_smul, inv_one] using leftZeroPermTheta_smul G hsemi rep hrep q 1

/-- The pentagon map $s(x, y) = (x \cdot y, \theta_x(y))$ on a left-zero semigroup `S` induced by
a semiregular permutation subgroup `G ≤ Equiv.Perm S` and orbit representatives `rep`. -/
noncomputable def leftZeroPermMap {S : Type*} [Semigroup S] (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) : S × S → S × S :=
  fun p ↦ (p.1 * p.2, (leftZeroPermTheta G hsemi rep hrep p.1 : Equiv.Perm S) p.2)

lemma leftZeroPermMap_def {S : Type*} [Semigroup S] (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) :
    leftZeroPermMap G hsemi rep hrep =
      fun p ↦ (p.1 * p.2, (leftZeroPermTheta G hsemi rep hrep p.1 : Equiv.Perm S) p.2) := rfl

@[simp, grind =]
lemma leftZeroPermMap_apply {S : Type*} [Semigroup S] (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x y : S) :
    leftZeroPermMap G hsemi rep hrep (x, y) =
      (x * y, (leftZeroPermTheta G hsemi rep hrep x : Equiv.Perm S) y) := rfl

/-- On a left-zero semigroup, `leftZeroPermMap` evaluates to `(x, θ_x(y))`. -/
theorem leftZeroPermMap_apply_of_isLeftZero {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x y : S) :
    leftZeroPermMap G hsemi rep hrep (x, y) =
      (x, (leftZeroPermTheta G hsemi rep hrep x : Equiv.Perm S) y) := by
  rw [leftZeroPermMap_apply, Semigroup.isLeftZeroSemigroup_iff.mp hL]

/-- The first component operation of `leftZeroPermMap` agrees with multiplication on `S`. -/
theorem mul_leftZeroPermMap {S : Type*} [Semigroup S] (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x y : S) :
    mul (leftZeroPermMap G hsemi rep hrep) x y = x * y := rfl

/-- The second component map of `leftZeroPermMap` is evaluation by `leftZeroPermTheta`. -/
theorem theta_leftZeroPermMap {S : Type*} [Semigroup S] (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) (x y : S) :
    theta (leftZeroPermMap G hsemi rep hrep) x y =
      (leftZeroPermTheta G hsemi rep hrep x : Equiv.Perm S) y := rfl

private theorem exists_cosimpo_eq_leftZeroPermMap {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) [Nonempty S] :
    ∃ (c : Con S) (G' : Subgroup (MulAut S)) (hsemi' : MulAction.IsSemiregular G' S)
      (hrep' : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G' x ∧ c z y) (t₀ : S),
      Semigroup.IsLeftZeroSemigroup c.Quotient ∧
      leftZeroPermMap G hsemi rep hrep = cosimpoMap c G' hsemi' hrep' t₀ := by
  let permToMulAut : Equiv.Perm S →* MulAut S :=
    { toFun p :=
        { toFun := p
          invFun := p.symm
          left_inv := p.symm_apply_apply
          right_inv := p.apply_symm_apply
          map_mul' a b := by
            rw [Semigroup.isLeftZeroSemigroup_iff.mp hL a b,
              Semigroup.isLeftZeroSemigroup_iff.mp hL (p a) (p b)] }
      map_one' := MulEquiv.ext fun _ ↦ rfl
      map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl }
  let G' : Subgroup (MulAut S) := G.map permToMulAut
  have hsemi' : MulAction.IsSemiregular G' S := by
    rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
    rintro ⟨g', hg'⟩ x hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hg'
    have hg1 : (⟨g, hg⟩ : G) = 1 :=
      (MulAction.isSemiregular_iff_eq_one_of_smul_eq G S).mp hsemi ⟨g, hg⟩ x hx
    refine Subtype.ext ?_
    change permToMulAut g = 1
    have h1 : g = 1 := congrArg Subtype.val hg1
    rw [h1, map_one]
  let c : Con S :=
    { r x y := leftZeroPermTheta G hsemi rep hrep x = leftZeroPermTheta G hsemi rep hrep y
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
      mul' {w x y z} h₁ _ := by
        rw [Semigroup.isLeftZeroSemigroup_iff.mp hL w y,
          Semigroup.isLeftZeroSemigroup_iff.mp hL x z]
        exact h₁ }
  have hLc : Semigroup.IsLeftZeroSemigroup c.Quotient := by
    intro q₁ q₂
    induction q₁ using Con.induction_on with | _ x =>
    induction q₂ using Con.induction_on with | _ y =>
    exact Quotient.sound (by
      change leftZeroPermTheta G hsemi rep hrep (x * y) = leftZeroPermTheta G hsemi rep hrep x
      rw [Semigroup.isLeftZeroSemigroup_iff.mp hL x y])
  have hrep' : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G' x ∧ c z y := by
    intro x y
    let g_y : G := (leftZeroPermTheta G hsemi rep hrep y)⁻¹
    let z : S := g_y • rep (Quotient.mk'' x)
    obtain ⟨k, hk⟩ := Quotient.exact (hrep (Quotient.mk'' x))
    refine ⟨z, ⟨⟨⟨permToMulAut (g_y * k).1, Subgroup.mem_map.mpr ⟨_, (g_y * k).2, rfl⟩⟩, ?_⟩,
      ?_⟩, ?_⟩
    · change (g_y * k) • x = z
      rw [mul_smul]
      exact congrArg (g_y • ·) hk
    · change leftZeroPermTheta G hsemi rep hrep (g_y • rep (Quotient.mk'' x)) =
        leftZeroPermTheta G hsemi rep hrep y
      rw [leftZeroPermTheta_smul, inv_inv]
    · rintro z' ⟨⟨⟨g', hg'⟩, hgx⟩, hcz⟩
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hg'
      have horb : z' ∈ MulAction.orbit G x := ⟨⟨g, hg⟩, hgx⟩
      have hq : Quotient.mk'' z' = Quotient.mk'' x :=
        Quotient.sound (show (MulAction.orbitRel (↥G) S).r z' x from horb)
      have hinv_smul : (leftZeroPermTheta G hsemi rep hrep z')⁻¹ • rep (Quotient.mk'' x) = z' := by
        rw [← hq, leftZeroPermTheta_inv_smul]
      have htheq : (leftZeroPermTheta G hsemi rep hrep z')⁻¹ = g_y := congrArg Inv.inv hcz
      rw [← hinv_smul, htheq]
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let t₀ : S := rep (Quotient.mk'' x₀)
  refine ⟨c, G', hsemi', hrep', t₀, hLc, funext fun ⟨x, y⟩ ↦ ?_⟩
  rw [leftZeroPermMap_apply, cosimpoMap_apply]
  refine Prod.ext rfl ?_
  let g := leftZeroPermTheta G hsemi rep hrep x
  let g' : G' := ⟨permToMulAut g.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩
  have htheta_eq : cosimpoTheta c G' hsemi' hrep' t₀ x = g' := by
    rw [cosimpoTheta_eq_iff]
    change leftZeroPermTheta G hsemi rep hrep (g • x) = leftZeroPermTheta G hsemi rep hrep t₀
    have hgx : g • x = rep (Quotient.mk'' x) := by
      have hinv := leftZeroPermTheta_inv_smul G hsemi rep hrep x
      exact eq_inv_smul_iff.mp hinv.symm
    rw [hgx, leftZeroPermTheta_rep, leftZeroPermTheta_rep]
  rw [htheta_eq]
  rfl

/-- `leftZeroPermMap` is non-degenerate. -/
theorem isNondegenerate_leftZeroPermMap {S : Type*} [Semigroup S]
    (G : Subgroup (Equiv.Perm S)) (hsemi : MulAction.IsSemiregular G S)
    (rep : MulAction.orbitRel.Quotient G S → S) (hrep : ∀ q, Quotient.mk'' (rep q) = q) :
    IsNondegenerate (leftZeroPermMap G hsemi rep hrep) :=
  fun x ↦ (leftZeroPermTheta G hsemi rep hrep x : Equiv.Perm S).bijective

/-- `leftZeroPermMap` is a set-theoretic solution of the pentagon equation on the left-zero
semigroup `S`. -/
theorem isSolution_leftZeroPermMap {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) :
    IsSolution (leftZeroPermMap G hsemi rep hrep) := by
  by_cases hne : Nonempty S
  · obtain ⟨c, G', hsemi', hrep', t₀, hLc, heq⟩ :=
      exists_cosimpo_eq_leftZeroPermMap hL G hsemi rep hrep
    rw [heq]
    exact isSolution_cosimpoMap c G' hsemi' hrep' t₀ hLc
  · rw [not_nonempty_iff] at hne
    exact (isSolution_iff_forall _).mpr isEmptyElim

/-- `leftZeroPermMap` is a commutative solution on the left-zero semigroup `S`. -/
theorem isCommutative_leftZeroPermMap {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) (G : Subgroup (Equiv.Perm S))
    (hsemi : MulAction.IsSemiregular G S) (rep : MulAction.orbitRel.Quotient G S → S)
    (hrep : ∀ q, Quotient.mk'' (rep q) = q) :
    YangBaxter.IsCommutative (leftZeroPermMap G hsemi rep hrep) := by
  by_cases hne : Nonempty S
  · obtain ⟨c, G', hsemi', hrep', t₀, hLc, heq⟩ :=
      exists_cosimpo_eq_leftZeroPermMap hL G hsemi rep hrep
    rw [heq]
    exact isCommutative_cosimpoMap c G' hsemi' hrep' t₀
      (isWeakCommutative_of_isLeftZeroSemigroup S hL) hLc
  · rw [not_nonempty_iff] at hne
    exact (isCommutative_iff_equations _).mpr ⟨isEmptyElim, isEmptyElim⟩

/-- The associated permutation group of `leftZeroPermMap` is contained in `G`. -/
theorem assocPermGroup_leftZeroPermMap_le {S : Type*} [Semigroup S]
    (G : Subgroup (Equiv.Perm S)) (hsemi : MulAction.IsSemiregular G S)
    (rep : MulAction.orbitRel.Quotient G S → S) (hrep : ∀ q, Quotient.mk'' (rep q) = q) :
    assocPermGroup (isNondegenerate_leftZeroPermMap G hsemi rep hrep) ≤ G := by
  rw [assocPermGroup_def, Subgroup.closure_le]
  rintro p ⟨x, rfl⟩
  have heq : thetaPerm (isNondegenerate_leftZeroPermMap G hsemi rep hrep) x =
      (leftZeroPermTheta G hsemi rep hrep x : Equiv.Perm S) := Equiv.ext fun _ ↦ rfl
  rw [heq]
  exact (leftZeroPermTheta G hsemi rep hrep x).2

end LeftZeroCorollary

end Papers.arxiv_2404_13758
