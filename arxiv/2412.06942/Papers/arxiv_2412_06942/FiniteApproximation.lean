module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Mondéjar, "Hausdorff reflection
   preserves shape", arXiv:2412.06942, https://arxiv.org/abs/2412.06942v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_06942/README.md.
-/

public import PaperLib.Topology.Category.DirectedInverseLimit
public import PaperLib.Topology.Separation.FiniteApproximation
public import PaperLib.Topology.Separation.HausdorffReflection
public import Papers.arxiv_2412_06942.ShapePreservation

/-!
# Finite Spaces, Directed Inverse Systems, and Shape Recovery of Compact Hausdorff Spaces

This module formalizes the finite-space examples and compact Hausdorff inverse-limit shape
recovery from Diego Mondéjar, *Hausdorff reflection preserves shape* (`arXiv:2412.06942v1`), in
standard Lean axioms.

For a single finite topological space $X$, $T_1$ separation coincides with discreteness, so the
Hausdorff reflection $X_H$ is always a finite discrete space and $X$ has the same Mardešić shape
as a finite discrete space. On McCord's four-point connected finite $T_0$ pseudocircle, weak
homotopy captures $S^1$, whereas the Hausdorff reflection and Mardešić shape collapse to a single
point.

In contrast, passing to directed inverse limits of finite $T_0$ spaces recovers the full shape
type of arbitrary compact Hausdorff spaces: combining the Kopperman–Wilson (1997) and
Kopperman–Tkachuk–Wilson (2003) finite-$T_0$ open-approximation inverse limit $L(X)$ with shape
invariance of the Hausdorff reflection proves that every compact Hausdorff space $X$ has the same
Mardešić shape as the inverse limit of a directed inverse system of finite $T_0$ spaces, witnessed
non-trivially on `[0, 1]` and `Circle`.

## Main declarations

- `Papers.arxiv_2412_06942.t1Space_iff_discreteTopology_of_finite`,
  `Papers.arxiv_2412_06942.discreteTopology_hausdorffReflection_of_finite`,
  `Papers.arxiv_2412_06942.exists_finite_discrete_shapeIso`,
  `Papers.arxiv_2412_06942.subsingleton_hausdorffReflection_of_finite_connected`:
  equivalence of $T_1$ separation and discreteness on finite spaces, discreteness of $X_H$,
  shape isomorphism between any finite space and a finite discrete space, and collapse of
  connected finite spaces to a single point under Hausdorff reflection.
- `Papers.arxiv_2412_06942.McCordPseudocircle`,
  `Papers.arxiv_2412_06942.McCordPseudocircle.instT0Space`,
  `Papers.arxiv_2412_06942.McCordPseudocircle.not_t1Space`,
  `Papers.arxiv_2412_06942.McCordPseudocircle.not_t2Space`,
  `Papers.arxiv_2412_06942.McCordPseudocircle.instConnectedSpace`,
  `Papers.arxiv_2412_06942.McCordPseudocircle.instSubsingletonHausdorffReflection`,
  `Papers.arxiv_2412_06942.mcCordPseudocircleHausdorffReflectionHomeomorphPUnit`,
  `Papers.arxiv_2412_06942.mcCordPseudocircleShapeIsoPUnit`,
  `Papers.arxiv_2412_06942.isEmpty_mcCordPseudocircle_shapeIso_circle`:
  McCord's four-point connected non-Hausdorff finite $T_0$ pseudocircle and proof that its
  Hausdorff reflection and shape collapse to `PUnit`, separating its shape from `Circle`.
- `Papers.arxiv_2412_06942.finiteOpenApproxLimitHausdorffReflectionHomeomorph`,
  `Papers.arxiv_2412_06942.exists_directedInverseLimit_finite_t0_hausdorffReflectionHomeomorph`,
  `Papers.arxiv_2412_06942.isIso_shapeFunctor_finiteOpenApproxRetract`,
  `Papers.arxiv_2412_06942.isIso_shapeFunctor_finiteOpenApproxSectionMap`,
  `Papers.arxiv_2412_06942.compactHausdorffShapeIsoFiniteOpenApproxLimit`,
  `Papers.arxiv_2412_06942.exists_directedInverseLimit_finite_t0_shapeIso`:
  homeomorphism $(L(X))_H \simeq_t X$ for compact Hausdorff $X$, induced shape equivalence of the
  retraction $r_X \colon L(X) \to X$ and section $s_X \colon X \to L(X)$, and Corollary 1
  establishing that every compact Hausdorff space has the same shape as the inverse limit of a
  directed inverse system of finite $T_0$ spaces.
- `Papers.arxiv_2412_06942.unitInterval_finiteOpenApproxLimit_not_t2_and_shapeIso`,
  `Papers.arxiv_2412_06942.not_t1Space_finiteOpenApproxLimit_circle`,
  `Papers.arxiv_2412_06942.not_t2Space_finiteOpenApproxLimit_circle`,
  `Papers.arxiv_2412_06942.circle_finiteOpenApproxLimit_not_t2_and_nontrivial_shape`,
  `Papers.arxiv_2412_06942.isEmpty_circle_finiteOpenApproxLimit_shapeIso_unitInterval`:
  concrete non-Hausdorffness and non-trivial shape witnesses on `unitInterval` and `Circle`.

## Source correspondence

- Source file: `Haudorff_reflection.tex` (`arXiv:2412.06942v1`):
  - Section 4, Paragraph "Finite spaces" (line 252):
    `t1Space_iff_discreteTopology_of_finite`,
    `discreteTopology_hausdorffReflection_of_finite`,
    `exists_finite_discrete_shapeIso`,
    `subsingleton_hausdorffReflection_of_finite_connected`,
    `McCordPseudocircle`,
    `mcCordPseudocircleHausdorffReflectionHomeomorphPUnit`,
    `mcCordPseudocircleShapeIsoPUnit`,
    `isEmpty_mcCordPseudocircle_shapeIso_circle`.
  - Section 4, Paragraph "Inverse systems of finite spaces" (line 254):
    `finiteOpenApproxLimitHausdorffReflectionHomeomorph`,
    `exists_directedInverseLimit_finite_t0_hausdorffReflectionHomeomorph`,
    `unitInterval_finiteOpenApproxLimit_not_t2_and_shapeIso`,
    `circle_finiteOpenApproxLimit_not_t2_and_nontrivial_shape`,
    `isEmpty_circle_finiteOpenApproxLimit_shapeIso_unitInterval`.
  - Section 4, Corollary 1 (lines 255–257):
    `isIso_shapeFunctor_finiteOpenApproxRetract`,
    `isIso_shapeFunctor_finiteOpenApproxSectionMap`,
    `compactHausdorffShapeIsoFiniteOpenApproxLimit`,
    `exists_directedInverseLimit_finite_t0_shapeIso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06942

open CategoryTheory TopologicalSpace Topology
open scoped ContinuousMap

universe u

/-! ### 1. Finite Topological Spaces and Discrete Shape Collapse -/

/-- A finite topological space satisfies the $T_1$ separation property if and only if its topology
is discrete. -/
theorem t1Space_iff_discreteTopology_of_finite (X : Type u) [TopologicalSpace X] [Finite X] :
    T1Space X ↔ DiscreteTopology X :=
  ⟨fun _ ↦ Finite.instDiscreteTopology, fun _ ↦ inferInstance⟩

/-- For every finite topological space $X$, the Hausdorff reflection `HausdorffReflection X` carries
the discrete topology. -/
theorem discreteTopology_hausdorffReflection_of_finite (X : Type u) [TopologicalSpace X]
    [Finite X] :
    DiscreteTopology (HausdorffReflection X) :=
  HausdorffReflection.instDiscreteTopologyOfFinite X

/-- Every finite topological space has the same Mardešić shape type as a finite topological space
equipped with the discrete topology. -/
theorem exists_finite_discrete_shapeIso (X : Type u) [TopologicalSpace X] [Finite X] :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : Finite D) (_ : DiscreteTopology D),
      Nonempty (TopCat.ShapeCat.of (TopCat.of X) ≅ TopCat.ShapeCat.of (TopCat.of D)) :=
  ⟨HausdorffReflection X, inferInstance, inferInstance,
    discreteTopology_hausdorffReflection_of_finite X,
    ⟨hausdorffReflectionShapeIso X⟩⟩

/-- For any connected finite topological space $X$, its Hausdorff reflection is both connected and
discrete, hence a subsingleton. -/
theorem subsingleton_hausdorffReflection_of_finite_connected (X : Type u) [TopologicalSpace X]
    [Finite X] [ConnectedSpace X] :
    Subsingleton (HausdorffReflection X) := by
  refine ⟨fun p q ↦ ?_⟩
  have hclopen : IsClopen ({p} : Set (HausdorffReflection X)) :=
    ⟨isClosed_discrete {p}, isOpen_discrete {p}⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact False.elim (Set.singleton_ne_empty p hempty)
  · have hq : q ∈ ({p} : Set (HausdorffReflection X)) := huniv ▸ Set.mem_univ q
    exact (Set.mem_singleton_iff.mp hq).symm

/-- McCord's four-point finite $T_0$ pseudocircle (McCord, *Duke Math. J.* **33** (1966), 465–474),
consisting of two closed points `bot₀`, `bot₁` and two open points `top₀`, `top₁` with
specialization `topᵢ ⤳ botⱼ` for all `i, j`. Although weakly homotopy equivalent to $S^1$, its
Hausdorff reflection and Mardešić shape collapse to a single point. -/
inductive McCordPseudocircle : Type
  | bot₀ : McCordPseudocircle
  | bot₁ : McCordPseudocircle
  | top₀ : McCordPseudocircle
  | top₁ : McCordPseudocircle
  deriving DecidableEq, Repr

namespace McCordPseudocircle

instance instInhabited : Inhabited McCordPseudocircle :=
  ⟨bot₀⟩

/-- Explicit four-element enumeration `McCordPseudocircle ≃ Fin 4`. -/
def equivFin4 : McCordPseudocircle ≃ Fin 4 where
  toFun
    | bot₀ => 0
    | bot₁ => 1
    | top₀ => 2
    | top₁ => 3
  invFun
    | ⟨0, _⟩ => bot₀
    | ⟨1, _⟩ => bot₁
    | ⟨2, _⟩ => top₀
    | ⟨3, _⟩ => top₁
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =]
theorem equivFin4_bot₀ : equivFin4 bot₀ = 0 := by rfl

@[simp, grind =]
theorem equivFin4_bot₁ : equivFin4 bot₁ = 1 := by rfl

@[simp, grind =]
theorem equivFin4_top₀ : equivFin4 top₀ = 2 := by rfl

@[simp, grind =]
theorem equivFin4_top₁ : equivFin4 top₁ = 3 := by rfl

instance instFinite : Finite McCordPseudocircle :=
  Finite.of_equiv (Fin 4) equivFin4.symm

/-- Alexandroff topology on `McCordPseudocircle`: a subset `U` is open if and only if membership of
either closed point `bot₀` or `bot₁` forces both open points `top₀` and `top₁` to lie in `U`. -/
instance instTopologicalSpace : TopologicalSpace McCordPseudocircle where
  IsOpen U := (bot₀ ∈ U → top₀ ∈ U ∧ top₁ ∈ U) ∧ (bot₁ ∈ U → top₀ ∈ U ∧ top₁ ∈ U)
  isOpen_univ := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun h ↦ ⟨⟨(hs.1 h.1).1, (ht.1 h.2).1⟩, ⟨(hs.1 h.1).2, (ht.1 h.2).2⟩⟩,
     fun h ↦ ⟨⟨(hs.2 h.1).1, (ht.2 h.2).1⟩, ⟨(hs.2 h.1).2, (ht.2 h.2).2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, h0⟩ ↦
      ⟨Set.mem_sUnion_of_mem (hS U hUS |>.1 h0).1 hUS,
       Set.mem_sUnion_of_mem (hS U hUS |>.1 h0).2 hUS⟩,
     fun ⟨U, hUS, h1⟩ ↦
      ⟨Set.mem_sUnion_of_mem (hS U hUS |>.2 h1).1 hUS,
       Set.mem_sUnion_of_mem (hS U hUS |>.2 h1).2 hUS⟩⟩

/-- Definitional unfolding of open sets in `McCordPseudocircle`. -/
lemma isOpen_def (U : Set McCordPseudocircle) :
    IsOpen U = ((bot₀ ∈ U → top₀ ∈ U ∧ top₁ ∈ U) ∧ (bot₁ ∈ U → top₀ ∈ U ∧ top₁ ∈ U)) := by
  rfl

@[simp, grind =]
theorem isOpen_iff {U : Set McCordPseudocircle} :
    IsOpen U ↔ (bot₀ ∈ U → top₀ ∈ U ∧ top₁ ∈ U) ∧ (bot₁ ∈ U → top₀ ∈ U ∧ top₁ ∈ U) :=
  Iff.rfl

/-- `top₀` specializes to `bot₀` in `McCordPseudocircle`. -/
theorem specializes_top₀_bot₀ : (top₀ : McCordPseudocircle) ⤳ bot₀ :=
  specializes_iff_forall_open.mpr fun _ hU h0 ↦ (hU.1 h0).1

/-- `top₁` specializes to `bot₀` in `McCordPseudocircle`. -/
theorem specializes_top₁_bot₀ : (top₁ : McCordPseudocircle) ⤳ bot₀ :=
  specializes_iff_forall_open.mpr fun _ hU h0 ↦ (hU.1 h0).2

/-- `top₀` specializes to `bot₁` in `McCordPseudocircle`. -/
theorem specializes_top₀_bot₁ : (top₀ : McCordPseudocircle) ⤳ bot₁ :=
  specializes_iff_forall_open.mpr fun _ hU h1 ↦ (hU.2 h1).1

/-- `top₁` specializes to `bot₁` in `McCordPseudocircle`. -/
theorem specializes_top₁_bot₁ : (top₁ : McCordPseudocircle) ⤳ bot₁ :=
  specializes_iff_forall_open.mpr fun _ hU h1 ↦ (hU.2 h1).2

private lemma isOpen_singleton_top₀ : IsOpen ({top₀} : Set McCordPseudocircle) := by
  rw [isOpen_iff]
  refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩ <;> cases Set.mem_singleton_iff.mp h

private lemma isOpen_singleton_top₁ : IsOpen ({top₁} : Set McCordPseudocircle) := by
  rw [isOpen_iff]
  refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩ <;> cases Set.mem_singleton_iff.mp h

private lemma isOpen_upper_bot₀ : IsOpen ({bot₀, top₀, top₁} : Set McCordPseudocircle) := by
  rw [isOpen_iff]
  refine ⟨fun _ ↦ ⟨by simp, by simp⟩, fun h ↦ False.elim ?_⟩
  rcases h with h | h | h <;> cases h

/-- `McCordPseudocircle` satisfies the Kolmogorov $T_0$ separation axiom. -/
instance instT0Space : T0Space McCordPseudocircle := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  obtain ⟨h₁, h₂⟩ := inseparable_iff_specializes_and.mp hxy
  have hmem : ∀ U : Set McCordPseudocircle, IsOpen U → (x ∈ U ↔ y ∈ U) :=
    fun U hU ↦ ⟨fun hx ↦ h₂.mem_open hU hx, fun hy ↦ h₁.mem_open hU hy⟩
  cases x
  · cases y
    · rfl
    · exfalso
      have := (hmem {bot₀, top₀, top₁} isOpen_upper_bot₀).mp (by simp)
      rcases this with h | h | h <;> cases h
    · exact ((Set.mem_singleton_iff.mp
        ((hmem {top₀} isOpen_singleton_top₀).mpr (Set.mem_singleton top₀)))).symm ▸ rfl
    · exact ((Set.mem_singleton_iff.mp
        ((hmem {top₁} isOpen_singleton_top₁).mpr (Set.mem_singleton top₁)))).symm ▸ rfl
  · cases y
    · exfalso
      have := (hmem {bot₀, top₀, top₁} isOpen_upper_bot₀).mpr (by simp)
      rcases this with h | h | h <;> cases h
    · rfl
    · exact ((Set.mem_singleton_iff.mp
        ((hmem {top₀} isOpen_singleton_top₀).mpr (Set.mem_singleton top₀)))).symm ▸ rfl
    · exact ((Set.mem_singleton_iff.mp
        ((hmem {top₁} isOpen_singleton_top₁).mpr (Set.mem_singleton top₁)))).symm ▸ rfl
  · exact (Set.mem_singleton_iff.mp
      ((hmem {top₀} isOpen_singleton_top₀).mp (Set.mem_singleton top₀))).symm
  · exact (Set.mem_singleton_iff.mp
      ((hmem {top₁} isOpen_singleton_top₁).mp (Set.mem_singleton top₁))).symm

/-- `McCordPseudocircle` does not satisfy the $T_1$ separation axiom. -/
theorem not_t1Space : ¬ T1Space McCordPseudocircle := fun _ ↦
  McCordPseudocircle.noConfusion specializes_top₀_bot₀.eq

/-- `McCordPseudocircle` is not Hausdorff ($T_2$). -/
theorem not_t2Space : ¬ T2Space McCordPseudocircle := fun _ ↦
  not_t1Space inferInstance

/-- `McCordPseudocircle` is a connected topological space. -/
instance instConnectedSpace : ConnectedSpace McCordPseudocircle := by
  have hpre : PreconnectedSpace McCordPseudocircle := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    by_cases h0 : bot₀ ∈ s
    · right
      obtain ⟨ht0, ht1⟩ := hs.2.1 h0
      have hb1 : bot₁ ∈ s := by
        by_contra hb1
        exact (hs.1.isOpen_compl.2 hb1).1 ht0
      ext x
      cases x <;> simp [h0, hb1, ht0, ht1]
    · left
      obtain ⟨ht0, ht1⟩ := hs.1.isOpen_compl.1 h0
      have hb1 : bot₁ ∉ s := fun hb1 ↦ ht0 (hs.2.2 hb1).1
      ext x
      cases x <;> simp [h0, hb1, show top₀ ∉ s from ht0, show top₁ ∉ s from ht1]
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨bot₀⟩ }

/-- The Hausdorff reflection of `McCordPseudocircle` collapses all four points to a single point. -/
instance instSubsingletonHausdorffReflection :
    Subsingleton (HausdorffReflection McCordPseudocircle) :=
  subsingleton_hausdorffReflection_of_finite_connected McCordPseudocircle

end McCordPseudocircle

/-- Canonical homeomorphism between the Hausdorff reflection of `McCordPseudocircle` and the
one-point space `PUnit`. -/
noncomputable def mcCordPseudocircleHausdorffReflectionHomeomorphPUnit :
    HausdorffReflection McCordPseudocircle ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := HausdorffReflection.mk McCordPseudocircle McCordPseudocircle.bot₀
  left_inv p := Subsingleton.elim _ p
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

@[simp, grind =]
theorem mcCordPseudocircleHausdorffReflectionHomeomorphPUnit_apply
    (p : HausdorffReflection McCordPseudocircle) :
    mcCordPseudocircleHausdorffReflectionHomeomorphPUnit p = PUnit.unit := by
  rfl

@[simp, grind =]
theorem mcCordPseudocircleHausdorffReflectionHomeomorphPUnit_symm_apply (u : PUnit.{1}) :
    mcCordPseudocircleHausdorffReflectionHomeomorphPUnit.symm u =
      HausdorffReflection.mk McCordPseudocircle McCordPseudocircle.bot₀ := by
  rfl

/-- `McCordPseudocircle` has the Mardešić shape of a single point `PUnit`. -/
noncomputable def mcCordPseudocircleShapeIsoPUnit :
    TopCat.ShapeCat.of (TopCat.of McCordPseudocircle) ≅
      TopCat.ShapeCat.of (TopCat.of PUnit.{1}) :=
  hausdorffReflectionShapeIso McCordPseudocircle ≪≫
    TopCat.ShapeCat.isoOfHomeomorph mcCordPseudocircleHausdorffReflectionHomeomorphPUnit

/-- Although `McCordPseudocircle` is McCord's finite $T_0$ weak-homotopy model of $S^1$, it is not
isomorphic to `Circle` in Mardešić's shape category. -/
theorem isEmpty_mcCordPseudocircle_shapeIso_circle :
    IsEmpty
      (TopCat.ShapeCat.of (TopCat.of McCordPseudocircle) ≅
        TopCat.ShapeCat.of (TopCat.of Circle)) :=
  ⟨fun e ↦ TopCat.ShapeCat.isEmpty_circle_iso_punit.false
    (e.symm ≪≫ mcCordPseudocircleShapeIsoPUnit)⟩

/-! ### 3. Compact Hausdorff Recovery via Directed Inverse Limits of Finite $T_0$ Spaces -/

/-- **Kopperman–Wilson / Kopperman–Tkachuk–Wilson Hausdorff reflection homeomorphism**: for every
compact Hausdorff space $X$, the Hausdorff reflection of its finite-$T_0$ open-approximation
inverse limit `FiniteOpenApproxLimit X` is canonically homeomorphic to $X$ via universal descent of
`FiniteOpenApproxLimit.retract X`. -/
noncomputable def finiteOpenApproxLimitHausdorffReflectionHomeomorph
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    HausdorffReflection (FiniteOpenApproxLimit X) ≃ₜ X :=
  HausdorffReflection.homeomorphOfQuotientMap
    (q := FiniteOpenApproxLimit.retract X)
    FiniteOpenApproxLimit.isQuotientMap_retract
    fun _ _ h ↦ hausdorffSetoid_r_iff.mpr (FiniteOpenApproxLimit.retract_ker_iff.mp h)

/-- Definitional unfolding of `finiteOpenApproxLimitHausdorffReflectionHomeomorph`. -/
lemma finiteOpenApproxLimitHausdorffReflectionHomeomorph_def
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    finiteOpenApproxLimitHausdorffReflectionHomeomorph X =
      HausdorffReflection.homeomorphOfQuotientMap
        (q := FiniteOpenApproxLimit.retract X)
        FiniteOpenApproxLimit.isQuotientMap_retract
        (fun _ _ h ↦ hausdorffSetoid_r_iff.mpr (FiniteOpenApproxLimit.retract_ker_iff.mp h)) := by
  rfl

@[simp, grind =]
theorem finiteOpenApproxLimitHausdorffReflectionHomeomorph_mk
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ξ : FiniteOpenApproxLimit X) :
    finiteOpenApproxLimitHausdorffReflectionHomeomorph X
      (HausdorffReflection.mk (FiniteOpenApproxLimit X) ξ) =
      FiniteOpenApproxLimit.retract X ξ :=
  HausdorffReflection.homeomorphOfQuotientMap_apply_mk _ _ ξ

@[simp, grind =]
theorem finiteOpenApproxLimitHausdorffReflectionHomeomorph_symm_apply
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (x : X) :
    (finiteOpenApproxLimitHausdorffReflectionHomeomorph X).symm x =
      HausdorffReflection.mk (FiniteOpenApproxLimit X)
        (FiniteOpenApproxLimit.sectionMap X x) :=
  (finiteOpenApproxLimitHausdorffReflectionHomeomorph X).injective (by simp)

/-- Every compact Hausdorff space $X$ is homeomorphic to the Hausdorff reflection of the inverse
limit of a directed inverse system of finite $T_0$ spaces. -/
theorem exists_directedInverseLimit_finite_t0_hausdorffReflectionHomeomorph
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirected Γ (· ≤ ·))
      (P : Γ → Type u) (_ : ∀ γ, TopologicalSpace (P γ))
      (_ : ∀ γ, Finite (P γ)) (_ : ∀ γ, T0Space (P γ))
      (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁),
      (∀ γ x, f (le_refl γ) x = x) ∧
      (∀ ⦃γ₁ γ₂ γ₃⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) x,
        f (le_trans h₁₂ h₂₃) x = f h₁₂ (f h₂₃ x)) ∧
      (∀ ⦃γ₁ γ₂⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) ∧
      Nonempty (HausdorffReflection (Topology.DirectedInverseLimit P f) ≃ₜ X) :=
  ⟨Finset (Opens X), inferInstance, ⟨∅⟩,
    ⟨fun S₁ S₂ ↦ by classical exact ⟨S₁ ∪ S₂, Finset.subset_union_left, Finset.subset_union_right⟩⟩,
    FiniteOpenApprox X, inferInstance, inferInstance, inferInstance, @FiniteOpenApprox.bond X _,
    FiniteOpenApprox.bond_refl,
    fun ⦃_ _ _⦄ h₁₂ h₂₃ q ↦ (FiniteOpenApprox.bond_comp h₁₂ h₂₃ q).symm,
    fun ⦃_ _⦄ h ↦ FiniteOpenApprox.continuous_bond h,
    ⟨finiteOpenApproxLimitHausdorffReflectionHomeomorph X⟩⟩

/-- For any compact Hausdorff space $X$, the canonical retraction
`FiniteOpenApproxLimit.retract X : C(FiniteOpenApproxLimit X, X)` induces an isomorphism in
Mardešić's shape category `TopCat.ShapeCat`, factoring as the Hausdorff reflection map followed by
`finiteOpenApproxLimitHausdorffReflectionHomeomorph X`. -/
theorem isIso_shapeFunctor_finiteOpenApproxRetract
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsIso (TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.retract X))) := by
  have hfac :
      TopCat.ofHom (FiniteOpenApproxLimit.retract X) =
        TopCat.ofHom (HausdorffReflection.mk (FiniteOpenApproxLimit X)) ≫
          (TopCat.isoOfHomeo (finiteOpenApproxLimitHausdorffReflectionHomeomorph X)).hom := by
    ext ξ
    exact (finiteOpenApproxLimitHausdorffReflectionHomeomorph_mk X ξ).symm
  rw [hfac, TopCat.ShapeCat.functor.map_comp]
  have := isIso_shapeFunctor_hausdorffReflectionMk (FiniteOpenApproxLimit X)
  exact IsIso.comp_isIso

/-- Canonical isomorphism in Mardešić's shape category `TopCat.ShapeCat` between a compact Hausdorff
space $X$ and its finite-$T_0$ open-approximation inverse limit `FiniteOpenApproxLimit X`, given
explicitly by `sectionMap X` in the forward direction and `retract X` in the inverse direction. -/
noncomputable def compactHausdorffShapeIsoFiniteOpenApproxLimit
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    TopCat.ShapeCat.of (TopCat.of X) ≅
      TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit X)) where
  hom := TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.sectionMap X))
  inv := TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.retract X))
  hom_inv_id := by
    have hcomp :
        TopCat.ofHom (FiniteOpenApproxLimit.sectionMap X) ≫
            TopCat.ofHom (FiniteOpenApproxLimit.retract X) =
          𝟙 (TopCat.of X) := by
      ext x
      exact FiniteOpenApproxLimit.retract_sectionMap x
    exact (TopCat.ShapeCat.functor.map_comp _ _).symm.trans
      ((congrArg TopCat.ShapeCat.functor.map hcomp).trans (TopCat.ShapeCat.functor.map_id _))
  inv_hom_id := by
    let s :
        TopCat.ShapeCat.of (TopCat.of X) ⟶
          TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit X)) :=
      TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.sectionMap X))
    let rIso :
        TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit X)) ≅
          TopCat.ShapeCat.of (TopCat.of X) :=
      @asIso _ _ _ _ (TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.retract X)))
        (isIso_shapeFunctor_finiteOpenApproxRetract X)
    have hcomp :
        TopCat.ofHom (FiniteOpenApproxLimit.sectionMap X) ≫
            TopCat.ofHom (FiniteOpenApproxLimit.retract X) =
          𝟙 (TopCat.of X) := by
      ext x
      exact FiniteOpenApproxLimit.retract_sectionMap x
    have hsr : s ≫ rIso.hom = 𝟙 (TopCat.ShapeCat.of (TopCat.of X)) :=
      (TopCat.ShapeCat.functor.map_comp _ _).symm.trans
        ((congrArg TopCat.ShapeCat.functor.map hcomp).trans (TopCat.ShapeCat.functor.map_id _))
    have hs : s = rIso.inv := by
      calc
        s = s ≫ 𝟙 _ := (Category.comp_id s).symm
        _ = s ≫ (rIso.hom ≫ rIso.inv) := by rw [rIso.hom_inv_id]
        _ = (s ≫ rIso.hom) ≫ rIso.inv := (Category.assoc s rIso.hom rIso.inv).symm
        _ = 𝟙 _ ≫ rIso.inv := by rw [hsr]
        _ = rIso.inv := Category.id_comp rIso.inv
    change rIso.hom ≫ s = 𝟙 _
    rw [hs]
    exact rIso.hom_inv_id

@[simp, grind =]
theorem compactHausdorffShapeIsoFiniteOpenApproxLimit_hom
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (compactHausdorffShapeIsoFiniteOpenApproxLimit X).hom =
      TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.sectionMap X)) := by
  rfl

@[simp, grind =]
theorem compactHausdorffShapeIsoFiniteOpenApproxLimit_inv
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (compactHausdorffShapeIsoFiniteOpenApproxLimit X).inv =
      TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.retract X)) := by
  rfl

/-- For any compact Hausdorff space $X$, the canonical embedding section
`FiniteOpenApproxLimit.sectionMap X : C(X, FiniteOpenApproxLimit X)` induces an isomorphism in
Mardešić's shape category `TopCat.ShapeCat`. -/
theorem isIso_shapeFunctor_finiteOpenApproxSectionMap
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsIso (TopCat.ShapeCat.functor.map (TopCat.ofHom (FiniteOpenApproxLimit.sectionMap X))) :=
  (compactHausdorffShapeIsoFiniteOpenApproxLimit X).isIso_hom

/-- Every compact Hausdorff space has the same Mardešić shape as the inverse limit of a directed
inverse system of finite $T_0$ topological spaces. -/
theorem exists_directedInverseLimit_finite_t0_shapeIso
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirected Γ (· ≤ ·))
      (P : Γ → Type u) (_ : ∀ γ, TopologicalSpace (P γ))
      (_ : ∀ γ, Finite (P γ)) (_ : ∀ γ, T0Space (P γ))
      (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁),
      (∀ γ x, f (le_refl γ) x = x) ∧
      (∀ ⦃γ₁ γ₂ γ₃⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) x,
        f (le_trans h₁₂ h₂₃) x = f h₁₂ (f h₂₃ x)) ∧
      (∀ ⦃γ₁ γ₂⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) ∧
      Nonempty (TopCat.ShapeCat.of (TopCat.of X) ≅
        TopCat.ShapeCat.of (TopCat.of (Topology.DirectedInverseLimit P f))) :=
  ⟨Finset (Opens X), inferInstance, ⟨∅⟩,
    ⟨fun S₁ S₂ ↦ by classical exact ⟨S₁ ∪ S₂, Finset.subset_union_left, Finset.subset_union_right⟩⟩,
    FiniteOpenApprox X, inferInstance, inferInstance, inferInstance, @FiniteOpenApprox.bond X _,
    FiniteOpenApprox.bond_refl,
    fun ⦃_ _ _⦄ h₁₂ h₂₃ q ↦ (FiniteOpenApprox.bond_comp h₁₂ h₂₃ q).symm,
    fun ⦃_ _⦄ h ↦ FiniteOpenApprox.continuous_bond h,
    ⟨compactHausdorffShapeIsoFiniteOpenApproxLimit X⟩⟩

/-! ### 4. Concrete Non-Vacuity and Non-Trivial Shape Witnesses -/

/-- On the compact unit interval `[0, 1]`, the finite-$T_0$ open-approximation inverse limit
`FiniteOpenApproxLimit unitInterval` is not Hausdorff, yet is isomorphic to `unitInterval` in
Mardešić's shape category. -/
theorem unitInterval_finiteOpenApproxLimit_not_t2_and_shapeIso :
    ¬ T2Space (FiniteOpenApproxLimit unitInterval) ∧
      Nonempty (TopCat.ShapeCat.of (TopCat.of unitInterval) ≅
        TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit unitInterval))) :=
  ⟨not_t2Space_finiteOpenApproxLimit_unitInterval,
    ⟨compactHausdorffShapeIsoFiniteOpenApproxLimit unitInterval⟩⟩

private lemma not_discreteTopology_circle : ¬ DiscreteTopology Circle := by
  intro hdisc
  have hclopen : IsClopen ({(1 : Circle)} : Set Circle) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact Set.singleton_ne_empty (1 : Circle) hempty
  · have hneg : (-1 : Circle) ∈ ({(1 : Circle)} : Set Circle) := huniv ▸ Set.mem_univ (-1 : Circle)
    have heq : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp hneg)
    norm_num at heq

/-- `FiniteOpenApproxLimit Circle` does not satisfy the $T_1$ separation axiom. -/
theorem not_t1Space_finiteOpenApproxLimit_circle :
    ¬ T1Space (FiniteOpenApproxLimit Circle) :=
  FiniteOpenApproxLimit.not_t1Space_of_not_discreteTopology not_discreteTopology_circle

/-- `FiniteOpenApproxLimit Circle` is not Hausdorff ($T_2$). -/
theorem not_t2Space_finiteOpenApproxLimit_circle :
    ¬ T2Space (FiniteOpenApproxLimit Circle) :=
  FiniteOpenApproxLimit.not_t2Space_of_not_discreteTopology not_discreteTopology_circle

/-- **Domain-authentic richness witness**: `FiniteOpenApproxLimit Circle` is a non-Hausdorff
directed inverse limit of finite $T_0$ spaces that has the same Mardešić shape as `Circle` and does
not have the trivial shape of `PUnit`. -/
theorem circle_finiteOpenApproxLimit_not_t2_and_nontrivial_shape :
    ¬ T2Space (FiniteOpenApproxLimit Circle) ∧
      Nonempty (TopCat.ShapeCat.of (TopCat.of Circle) ≅
        TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit Circle))) ∧
      IsEmpty (TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit Circle)) ≅
        TopCat.ShapeCat.of (TopCat.of PUnit.{1})) :=
  ⟨not_t2Space_finiteOpenApproxLimit_circle,
    ⟨compactHausdorffShapeIsoFiniteOpenApproxLimit Circle⟩,
    ⟨fun e ↦ TopCat.ShapeCat.isEmpty_circle_iso_punit.false
      (compactHausdorffShapeIsoFiniteOpenApproxLimit Circle ≪≫ e)⟩⟩

/-- Mardešić's shape category distinguishes the non-Hausdorff finite-$T_0$ inverse limits
`FiniteOpenApproxLimit Circle` and `FiniteOpenApproxLimit unitInterval`. -/
theorem isEmpty_circle_finiteOpenApproxLimit_shapeIso_unitInterval :
    IsEmpty
      (TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit Circle)) ≅
        TopCat.ShapeCat.of (TopCat.of (FiniteOpenApproxLimit unitInterval))) := by
  refine ⟨fun e ↦ ?_⟩
  let eI : unitInterval ≃ₕ PUnit.{1} :=
    { toFun := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
      invFun := ⟨fun _ ↦ 0, continuous_const⟩
      left_inv :=
        ⟨⟨⟨fun p ↦ ⟨(p.1 : ℝ) * (p.2 : ℝ), unitInterval.mul_mem p.1.2 p.2.2⟩, by fun_prop⟩,
          fun x ↦ Subtype.ext (by simp),
          fun x ↦ Subtype.ext (by simp)⟩⟩
      right_inv := .refl _ }
  exact TopCat.ShapeCat.isEmpty_circle_iso_punit.false
    (compactHausdorffShapeIsoFiniteOpenApproxLimit Circle ≪≫ e ≪≫
      (compactHausdorffShapeIsoFiniteOpenApproxLimit unitInterval).symm ≪≫
      TopCat.ShapeCat.isoOfHomotopyEquiv eI)

end Papers.arxiv_2412_06942
