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

public import Papers.arxiv_2404_18614.ProjectiveClasses

/-!
# Classical and Non-Hausdorff Topological Space Classes in `TopCat`

This module formalizes the Section 1 closure criteria and defines all
8 classical Hausdorff/metrizability classes and all 23 non-Hausdorff classes of topological spaces
studied in Jean Goubault-Larrecq, *"A Few Projective Classes of (Non-Hausdorff) Topological
Spaces"*, `arXiv:2404.18614v2`.

## Main declarations

- `Papers.arxiv_2404_18614.isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi`,
  `Papers.arxiv_2404_18614.isProjectiveClass_of_t2_closedEmbedding_pi`,
  `Papers.arxiv_2404_18614.isClosedUnderLimitsOfShape_of_isEmbedding_pi`,
  `Papers.arxiv_2404_18614.isProjectiveClass_of_isEmbedding_pi`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_of_isEmbedding_nat_pi`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_of_t2_closedEmbedding_nat_pi`: Section 1 closure
  criteria for classes closed under embeddings/closed embeddings and arbitrary/countable products.
- `Papers.arxiv_2404_18614.t2Class`, `Papers.arxiv_2404_18614.compactHausdorffClass`,
  `Papers.arxiv_2404_18614.t3Class`, `Papers.arxiv_2404_18614.firstCountableClass`,
  `Papers.arxiv_2404_18614.secondCountableClass`, `Papers.arxiv_2404_18614.metrizableClass`,
  `Papers.arxiv_2404_18614.completelyMetrizableClass`, `Papers.arxiv_2404_18614.polishClass`:
  classical classes and their projectivity / $\omega$-projectivity theorems.
- `Papers.arxiv_2404_18614.soberClass` through
  `Papers.arxiv_2404_18614.stronglySoberClass`: all 23 non-Hausdorff `ObjectProperty TopCat.{u}`
  classes, their `IsClosedUnderIsomorphisms` instances, and intersection identities.

## Source correspondence

Formalizes `projlim.tex` (`arXiv:2404.18614v2`), Sections 1 and 2:

- `\label{sec:intro}`:
  `Papers.arxiv_2404_18614.isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi`,
  `Papers.arxiv_2404_18614.isProjectiveClass_of_t2_closedEmbedding_pi`,
  `Papers.arxiv_2404_18614.isClosedUnderLimitsOfShape_of_isEmbedding_pi`,
  `Papers.arxiv_2404_18614.isProjectiveClass_of_isEmbedding_pi`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_of_isEmbedding_nat_pi`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_of_t2_closedEmbedding_nat_pi`,
  `Papers.arxiv_2404_18614.isProjectiveClass_t2Class`,
  `Papers.arxiv_2404_18614.isProjectiveClass_compactHausdorffClass`,
  `Papers.arxiv_2404_18614.isProjectiveClass_t3Class`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_firstCountableClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_secondCountableClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_metrizableClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_completelyMetrizableClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_polishClass`.
- `\label{sec:preliminaries}`: `Papers.arxiv_2404_18614.soberClass` through
  `Papers.arxiv_2404_18614.stronglySoberClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
  PaperLib.TopologicalSpace

universe w v u

/-! ### 1. Section 1 General Closure Criteria -/

section GeneralClosureCriteria

private lemma isClosed_limitConeSet_of_t2 {J : Type v} [Category.{w} J]
    (F : J ⥤ TopCat.{max v u}) (hT2 : ∀ j : J, T2Space (F.obj j)) :
    IsClosed {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j} := by
  have hset : {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j} =
      ⋂ (i : J) (j : J) (f : i ⟶ j), {u : ∀ k : J, F.obj k | F.map f (u i) = u j} := by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun f ↦ ?_
  have : T2Space (F.obj j) := hT2 j
  exact isClosed_eq ((F.map f).hom.continuous.comp (continuous_apply i)) (continuous_apply j)

/-- Any isomorphism-closed property `P` on `TopCat.{u}` consisting of Hausdorff spaces and closed
under closed embeddings and `u`-small products is closed under limits of any `u`-small shape `J`. -/
theorem isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi
    {P : ObjectProperty TopCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hT2 : ∀ X : TopCat.{u}, P X → T2Space X)
    (hClosedEmb : ∀ {X Y : TopCat.{u}} {f : X → Y}, IsClosedEmbedding f → P Y → P X)
    (hProd : ∀ (I : Type u) (X : I → TopCat.{u}), (∀ i, P (X i)) → P (TopCat.of (∀ i, X i)))
    (J : Type u) [Category.{w} J] : P.IsClosedUnderLimitsOfShape J := by
  refine (isClosedUnderLimitsOfShape_iff_forall_isLimit P J).mpr fun F c hc hF ↦ ?_
  have hcl : IsClosed {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j} :=
    isClosed_limitConeSet_of_t2.{w, u, u} F fun j ↦ hT2 (F.obj j) (hF j)
  have hP_lim : P (TopCat.limitCone.{u, u} F).pt :=
    hClosedEmb (X := (TopCat.limitCone.{u, u} F).pt) (Y := TopCat.of (∀ j : J, F.obj j))
      hcl.isClosedEmbedding_subtypeVal (hProd J F.obj hF)
  exact P.prop_of_iso ((TopCat.limitConeIsLimit.{u, u} F).conePointUniqueUpToIso hc) hP_lim

/-- Any isomorphism-closed property `P` on `TopCat.{u}` consisting of Hausdorff spaces and closed
under closed embeddings and `u`-small products forms a projective class. -/
theorem isProjectiveClass_of_t2_closedEmbedding_pi
    {P : ObjectProperty TopCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hT2 : ∀ X : TopCat.{u}, P X → T2Space X)
    (hClosedEmb : ∀ {X Y : TopCat.{u}} {f : X → Y}, IsClosedEmbedding f → P Y → P X)
    (hProd : ∀ (I : Type u) (X : I → TopCat.{u}), (∀ i, P (X i)) → P (TopCat.of (∀ i, X i))) :
    IsProjectiveClass P :=
  fun I _ _ _ ↦ isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi hT2 hClosedEmb hProd Iᵒᵖ

/-- Any isomorphism-closed property `P` on `TopCat.{u}` closed under topological embeddings and
`u`-small products is closed under limits of any `u`-small shape `J`. -/
theorem isClosedUnderLimitsOfShape_of_isEmbedding_pi
    {P : ObjectProperty TopCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hEmb : ∀ {X Y : TopCat.{u}} {f : X → Y}, IsEmbedding f → P Y → P X)
    (hProd : ∀ (I : Type u) (X : I → TopCat.{u}), (∀ i, P (X i)) → P (TopCat.of (∀ i, X i)))
    (J : Type u) [Category.{w} J] : P.IsClosedUnderLimitsOfShape J := by
  refine (isClosedUnderLimitsOfShape_iff_forall_isLimit P J).mpr fun F c hc hF ↦ ?_
  have hP_lim : P (TopCat.limitCone.{u, u} F).pt :=
    hEmb (X := (TopCat.limitCone.{u, u} F).pt) (Y := TopCat.of (∀ j : J, F.obj j))
      IsEmbedding.subtypeVal (hProd J F.obj hF)
  exact P.prop_of_iso ((TopCat.limitConeIsLimit.{u, u} F).conePointUniqueUpToIso hc) hP_lim

/-- Any isomorphism-closed property `P` on `TopCat.{u}` closed under topological embeddings and
`u`-small products forms a projective class. -/
theorem isProjectiveClass_of_isEmbedding_pi
    {P : ObjectProperty TopCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hEmb : ∀ {X Y : TopCat.{u}} {f : X → Y}, IsEmbedding f → P Y → P X)
    (hProd : ∀ (I : Type u) (X : I → TopCat.{u}), (∀ i, P (X i)) → P (TopCat.of (∀ i, X i))) :
    IsProjectiveClass P :=
  fun I _ _ _ ↦ isClosedUnderLimitsOfShape_of_isEmbedding_pi hEmb hProd Iᵒᵖ

private def piNatOpHomeomorph (F : ℕᵒᵖ ⥤ TopCat.{u}) :
    (∀ n : ℕ, F.obj (op n)) ≃ₜ (∀ j : ℕᵒᵖ, F.obj j) where
  toFun x j := x j.unop
  invFun y n := y (op n)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply j.unop
  continuous_invFun := continuous_pi fun n ↦ continuous_apply (op n)

/-- Any isomorphism-closed property `P` on `TopCat.{u}` closed under topological embeddings and
countable products `ℕ → X n` forms an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_of_isEmbedding_nat_pi
    {P : ObjectProperty TopCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hEmb : ∀ {X Y : TopCat.{u}} {f : X → Y}, IsEmbedding f → P Y → P X)
    (hSeqProd : ∀ (X : ℕ → TopCat.{u}), (∀ n, P (X n)) → P (TopCat.of (∀ n, X n))) :
    IsOmegaProjectiveClass P := by
  rw [isOmegaProjectiveClass_iff_nat, isClosedUnderLimitsOfShape_iff_forall_isLimit]
  intro F c hc hF
  have hP_prod : P (TopCat.of (∀ j : ℕᵒᵖ, F.obj j)) :=
    P.prop_of_iso (TopCat.isoOfHomeo (piNatOpHomeomorph F))
      (hSeqProd (fun n ↦ F.obj (op n)) fun n ↦ hF (op n))
  have hP_lim : P (TopCat.limitCone.{0, u} F).pt :=
    hEmb (X := (TopCat.limitCone.{0, u} F).pt) (Y := TopCat.of (∀ j : ℕᵒᵖ, F.obj j))
      IsEmbedding.subtypeVal hP_prod
  exact P.prop_of_iso ((TopCat.limitConeIsLimit.{0, u} F).conePointUniqueUpToIso hc) hP_lim

/-- Any isomorphism-closed property `P` on `TopCat.{u}` consisting of Hausdorff spaces and closed
under closed embeddings and countable products `ℕ → X n` forms an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_of_t2_closedEmbedding_nat_pi
    {P : ObjectProperty TopCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hT2 : ∀ X : TopCat.{u}, P X → T2Space X)
    (hClosedEmb : ∀ {X Y : TopCat.{u}} {f : X → Y}, IsClosedEmbedding f → P Y → P X)
    (hSeqProd : ∀ (X : ℕ → TopCat.{u}), (∀ n, P (X n)) → P (TopCat.of (∀ n, X n))) :
    IsOmegaProjectiveClass P := by
  rw [isOmegaProjectiveClass_iff_nat, isClosedUnderLimitsOfShape_iff_forall_isLimit]
  intro F c hc hF
  have hP_prod : P (TopCat.of (∀ j : ℕᵒᵖ, F.obj j)) :=
    P.prop_of_iso (TopCat.isoOfHomeo (piNatOpHomeomorph F))
      (hSeqProd (fun n ↦ F.obj (op n)) fun n ↦ hF (op n))
  have hcl : IsClosed {u : ∀ j : ℕᵒᵖ, F.obj j | ∀ {i j : ℕᵒᵖ} (f : i ⟶ j), F.map f (u i) = u j} :=
    isClosed_limitConeSet_of_t2.{0, 0, u} F fun j ↦ hT2 (F.obj j) (hF j)
  have hP_lim : P (TopCat.limitCone.{0, u} F).pt :=
    hClosedEmb (X := (TopCat.limitCone.{0, u} F).pt) (Y := TopCat.of (∀ j : ℕᵒᵖ, F.obj j))
      hcl.isClosedEmbedding_subtypeVal hP_prod
  exact P.prop_of_iso ((TopCat.limitConeIsLimit.{0, u} F).conePointUniqueUpToIso hc) hP_lim

end GeneralClosureCriteria

/-! ### 2. Classical and Non-Hausdorff `ObjectProperty TopCat` Classes -/

private lemma isClosedUnderIsomorphisms_of_homeomorph {P : ObjectProperty TopCat.{u}}
    (h : ∀ {X Y : TopCat.{u}}, (X ≃ₜ Y) → P X → P Y) : P.IsClosedUnderIsomorphisms where
  of_iso e hX := h (TopCat.homeoOfIso e) hX

section ClassicalClasses

/-- The class of Hausdorff ($T_2$) spaces in `TopCat.{u}`. -/
def t2Class : ObjectProperty TopCat.{u} := fun X ↦ T2Space X

/-- Definitional unfolding of `t2Class`. -/
theorem t2Class_def (X : TopCat.{u}) : t2Class X = T2Space X := rfl

@[simp, grind =] theorem t2Class_apply (X : TopCat.{u}) : t2Class X ↔ T2Space X := Iff.rfl

/-- `t2Class` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsT2Class : (t2Class.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : T2Space _ := h; exact e.symm.isEmbedding.t2Space

/-- `t2Class` is closed under all `u`-small limits in `TopCat.{u}`. -/
instance instIsClosedUnderLimitsOfShapeT2Class (J : Type u) [Category.{w} J] :
    (t2Class.{u}).IsClosedUnderLimitsOfShape J :=
  isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi (P := t2Class.{u})
    (fun _ h ↦ h) (fun hf hY ↦ by have : T2Space _ := hY; exact hf.isEmbedding.t2Space)
    (fun I X hX ↦ by
      have : ∀ i, T2Space (X i) := hX
      exact show T2Space (∀ i : I, X i) from inferInstance) J

/-- Hausdorff spaces form a projective class. -/
theorem isProjectiveClass_t2Class : IsProjectiveClass t2Class.{u} := fun _ _ _ _ ↦ inferInstance

/-- The class of compact Hausdorff spaces in `TopCat.{u}`. -/
def compactHausdorffClass : ObjectProperty TopCat.{u} := fun X ↦ CompactSpace X ∧ T2Space X

/-- Definitional unfolding of `compactHausdorffClass`. -/
theorem compactHausdorffClass_def (X : TopCat.{u}) :
    compactHausdorffClass X = (CompactSpace X ∧ T2Space X) := rfl

@[simp, grind =] theorem compactHausdorffClass_apply (X : TopCat.{u}) :
    compactHausdorffClass X ↔ CompactSpace X ∧ T2Space X := Iff.rfl

/-- `compactHausdorffClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactHausdorffClass :
    (compactHausdorffClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e ⟨hC, hT2⟩ ↦ by
    have : CompactSpace _ := hC; have : T2Space _ := hT2
    exact ⟨e.compactSpace, e.symm.isEmbedding.t2Space⟩

/-- `compactHausdorffClass` is closed under all `u`-small limits in `TopCat.{u}`. -/
instance instIsClosedUnderLimitsOfShapeCompactHausdorffClass (J : Type u) [Category.{w} J] :
    (compactHausdorffClass.{u}).IsClosedUnderLimitsOfShape J :=
  isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi (P := compactHausdorffClass.{u})
    (fun _ h ↦ h.2)
    (fun hf ⟨hC, hT2⟩ ↦ by
      have : CompactSpace _ := hC; have : T2Space _ := hT2
      exact ⟨hf.compactSpace, hf.isEmbedding.t2Space⟩)
    (fun I X hX ↦ by
      have : ∀ i, CompactSpace (X i) := fun i ↦ (hX i).1
      have : ∀ i, T2Space (X i) := fun i ↦ (hX i).2
      exact ⟨show CompactSpace (∀ i : I, X i) from inferInstance,
        show T2Space (∀ i : I, X i) from inferInstance⟩) J

/-- Compact Hausdorff spaces form a projective class. -/
theorem isProjectiveClass_compactHausdorffClass : IsProjectiveClass compactHausdorffClass.{u} :=
  fun _ _ _ _ ↦ inferInstance

/-- The class of regular Hausdorff ($T_3$) spaces in `TopCat.{u}`. -/
def t3Class : ObjectProperty TopCat.{u} := fun X ↦ T3Space X

/-- Definitional unfolding of `t3Class`. -/
theorem t3Class_def (X : TopCat.{u}) : t3Class X = T3Space X := rfl

@[simp, grind =] theorem t3Class_apply (X : TopCat.{u}) : t3Class X ↔ T3Space X := Iff.rfl

/-- `t3Class` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsT3Class : (t3Class.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by have : T3Space _ := h; exact e.t3Space

/-- `t3Class` is closed under all `u`-small limits in `TopCat.{u}`. -/
instance instIsClosedUnderLimitsOfShapeT3Class (J : Type u) [Category.{w} J] :
    (t3Class.{u}).IsClosedUnderLimitsOfShape J :=
  isClosedUnderLimitsOfShape_of_t2_closedEmbedding_pi (P := t3Class.{u})
    (fun _ h ↦ by have : T3Space _ := h; infer_instance)
    (fun hf hY ↦ by have : T3Space _ := hY; exact hf.isEmbedding.t3Space)
    (fun I X hX ↦ by
      have : ∀ i, T3Space (X i) := hX
      exact show T3Space (∀ i : I, X i) from inferInstance) J

/-- Regular Hausdorff ($T_3$) spaces form a projective class. -/
theorem isProjectiveClass_t3Class : IsProjectiveClass t3Class.{u} := fun _ _ _ _ ↦ inferInstance

/-- The class of first-countable spaces in `TopCat.{u}`. -/
def firstCountableClass : ObjectProperty TopCat.{u} := fun X ↦ FirstCountableTopology X

/-- Definitional unfolding of `firstCountableClass`. -/
theorem firstCountableClass_def (X : TopCat.{u}) :
    firstCountableClass X = FirstCountableTopology X := rfl

@[simp, grind =] theorem firstCountableClass_apply (X : TopCat.{u}) :
    firstCountableClass X ↔ FirstCountableTopology X := Iff.rfl

/-- `firstCountableClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsFirstCountableClass :
    (firstCountableClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : FirstCountableTopology _ := h; exact e.symm.isEmbedding.firstCountableTopology

/-- First-countable spaces form an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_firstCountableClass :
    IsOmegaProjectiveClass firstCountableClass.{u} :=
  isOmegaProjectiveClass_of_isEmbedding_nat_pi (P := firstCountableClass.{u})
    (fun hf hY ↦ by have : FirstCountableTopology _ := hY; exact hf.firstCountableTopology)
    (fun X hX ↦ by
      have : ∀ n, FirstCountableTopology (X n) := hX
      exact show FirstCountableTopology (∀ n : ℕ, X n) from inferInstance)

/-- The class of second-countable spaces in `TopCat.{u}`. -/
def secondCountableClass : ObjectProperty TopCat.{u} := fun X ↦ SecondCountableTopology X

/-- Definitional unfolding of `secondCountableClass`. -/
theorem secondCountableClass_def (X : TopCat.{u}) :
    secondCountableClass X = SecondCountableTopology X := rfl

@[simp, grind =] theorem secondCountableClass_apply (X : TopCat.{u}) :
    secondCountableClass X ↔ SecondCountableTopology X := Iff.rfl

/-- `secondCountableClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsSecondCountableClass :
    (secondCountableClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : SecondCountableTopology _ := h; exact e.symm.isEmbedding.secondCountableTopology

/-- Second-countable spaces form an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_secondCountableClass :
    IsOmegaProjectiveClass secondCountableClass.{u} :=
  isOmegaProjectiveClass_of_isEmbedding_nat_pi (P := secondCountableClass.{u})
    (fun hf hY ↦ by have : SecondCountableTopology _ := hY; exact hf.secondCountableTopology)
    (fun X hX ↦ by
      have : ∀ n, SecondCountableTopology (X n) := hX
      exact show SecondCountableTopology (∀ n : ℕ, X n) from inferInstance)

/-- The class of metrizable spaces in `TopCat.{u}`. -/
def metrizableClass : ObjectProperty TopCat.{u} := fun X ↦ MetrizableSpace X

/-- Definitional unfolding of `metrizableClass`. -/
theorem metrizableClass_def (X : TopCat.{u}) : metrizableClass X = MetrizableSpace X := rfl

@[simp, grind =] theorem metrizableClass_apply (X : TopCat.{u}) :
    metrizableClass X ↔ MetrizableSpace X := Iff.rfl

/-- `metrizableClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsMetrizableClass :
    (metrizableClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : MetrizableSpace _ := h; exact e.symm.isEmbedding.metrizableSpace

/-- Metrizable spaces form an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_metrizableClass : IsOmegaProjectiveClass metrizableClass.{u} :=
  isOmegaProjectiveClass_of_isEmbedding_nat_pi (P := metrizableClass.{u})
    (fun hf hY ↦ by have : MetrizableSpace _ := hY; exact hf.metrizableSpace)
    (fun X hX ↦ by
      have : ∀ n, MetrizableSpace (X n) := hX
      let := fun n ↦ metrizableSpaceMetric (X n)
      exact show MetrizableSpace (∀ n : ℕ, X n) from inferInstance)

/-- The class of completely metrizable spaces in `TopCat.{u}`. -/
def completelyMetrizableClass : ObjectProperty TopCat.{u} := fun X ↦ IsCompletelyMetrizableSpace X

/-- Definitional unfolding of `completelyMetrizableClass`. -/
theorem completelyMetrizableClass_def (X : TopCat.{u}) :
    completelyMetrizableClass X = IsCompletelyMetrizableSpace X := rfl

@[simp, grind =] theorem completelyMetrizableClass_apply (X : TopCat.{u}) :
    completelyMetrizableClass X ↔ IsCompletelyMetrizableSpace X := Iff.rfl

/-- `completelyMetrizableClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompletelyMetrizableClass :
    (completelyMetrizableClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : IsCompletelyMetrizableSpace _ := h
    exact e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- Completely metrizable spaces form an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_completelyMetrizableClass :
    IsOmegaProjectiveClass completelyMetrizableClass.{u} :=
  isOmegaProjectiveClass_of_t2_closedEmbedding_nat_pi (P := completelyMetrizableClass.{u})
    (fun _ h ↦ by have : IsCompletelyMetrizableSpace _ := h; infer_instance)
    (fun hf hY ↦ by
      have : IsCompletelyMetrizableSpace _ := hY; exact hf.IsCompletelyMetrizableSpace)
    (fun X hX ↦ by
      have : ∀ n, IsCompletelyMetrizableSpace (X n) := hX
      exact show IsCompletelyMetrizableSpace (∀ n : ℕ, X n) from inferInstance)

/-- The class of Polish spaces in `TopCat.{u}`. -/
def polishClass : ObjectProperty TopCat.{u} := fun X ↦ PolishSpace X

/-- Definitional unfolding of `polishClass`. -/
theorem polishClass_def (X : TopCat.{u}) : polishClass X = PolishSpace X := rfl

@[simp, grind =] theorem polishClass_apply (X : TopCat.{u}) :
    polishClass X ↔ PolishSpace X := Iff.rfl

/-- `polishClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsPolishClass :
    (polishClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : PolishSpace _ := h; exact e.symm.isClosedEmbedding.polishSpace

/-- Polish spaces form an $\omega$-projective class. -/
theorem isOmegaProjectiveClass_polishClass : IsOmegaProjectiveClass polishClass.{u} :=
  isOmegaProjectiveClass_of_t2_closedEmbedding_nat_pi (P := polishClass.{u})
    (fun _ h ↦ by have : PolishSpace _ := h; infer_instance)
    (fun hf hY ↦ by have : PolishSpace _ := hY; exact hf.polishSpace)
    (fun X hX ↦ by
      have : ∀ n, PolishSpace (X n) := hX
      have : SecondCountableTopology (∀ n : ℕ, X n) := inferInstance
      have : IsCompletelyMetrizableSpace (∀ n : ℕ, X n) := inferInstance
      exact show PolishSpace (∀ n : ℕ, X n) from ⟨⟩)

end ClassicalClasses

section NonHausdorffClasses

/-- The class of sober ($T_0$ and quasi-sober) spaces in `TopCat.{u}`. -/
def soberClass : ObjectProperty TopCat.{u} := fun X ↦ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `soberClass`. -/
theorem soberClass_def (X : TopCat.{u}) : soberClass X = (QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem soberClass_apply (X : TopCat.{u}) :
    soberClass X ↔ QuasiSober X ∧ T0Space X := Iff.rfl

/-- Coincidence `soberClass = soberProperty`. -/
theorem soberClass_eq_soberProperty : soberClass.{u} = soberProperty.{u} := rfl

/-- `soberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsSoberClass : (soberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs (soberProperty.{u}).IsClosedUnderIsomorphisms

/-- `soberClass` is closed under limits of any shape in `TopCat.{u}`. -/
instance instIsClosedUnderLimitsOfShapeSoberClass (J : Type v) [Category.{w} J] :
    (soberClass.{u}).IsClosedUnderLimitsOfShape J :=
  inferInstanceAs ((soberProperty.{u}).IsClosedUnderLimitsOfShape J)

/-- The class of compact spaces in `TopCat.{u}`. -/
def compactClass : ObjectProperty TopCat.{u} := fun X ↦ CompactSpace X

/-- Definitional unfolding of `compactClass`. -/
theorem compactClass_def (X : TopCat.{u}) : compactClass X = CompactSpace X := rfl

@[simp, grind =] theorem compactClass_apply (X : TopCat.{u}) :
    compactClass X ↔ CompactSpace X := Iff.rfl

/-- `compactClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactClass :
    (compactClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : CompactSpace _ := h; exact e.compactSpace

/-- The class of Noetherian (hereditarily compact) spaces in `TopCat.{u}`. -/
def noetherianClass : ObjectProperty TopCat.{u} := fun X ↦ NoetherianSpace X

/-- Definitional unfolding of `noetherianClass`. -/
theorem noetherianClass_def (X : TopCat.{u}) : noetherianClass X = NoetherianSpace X := rfl

@[simp, grind =] theorem noetherianClass_apply (X : TopCat.{u}) :
    noetherianClass X ↔ NoetherianSpace X := Iff.rfl

/-- `noetherianClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsNoetherianClass :
    (noetherianClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ (noetherianSpace_iff_of_homeomorph e).mp h

/-- The class of compact sober spaces in `TopCat.{u}`. -/
def compactSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `compactSoberClass`. -/
theorem compactSoberClass_def (X : TopCat.{u}) :
    compactSoberClass X = (CompactSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem compactSoberClass_apply (X : TopCat.{u}) :
    compactSoberClass X ↔ CompactSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `compactSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactSoberClass :
    (compactSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((compactClass.{u} ⊓ soberClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of locally compact spaces in `TopCat.{u}`. -/
def locallyCompactClass : ObjectProperty TopCat.{u} := fun X ↦ LocallyCompactSpace X

/-- Definitional unfolding of `locallyCompactClass`. -/
theorem locallyCompactClass_def (X : TopCat.{u}) :
    locallyCompactClass X = LocallyCompactSpace X := rfl

@[simp, grind =] theorem locallyCompactClass_apply (X : TopCat.{u}) :
    locallyCompactClass X ↔ LocallyCompactSpace X := Iff.rfl

/-- `locallyCompactClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsLocallyCompactClass :
    (locallyCompactClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : LocallyCompactSpace _ := h; exact e.symm.isOpenEmbedding.locallyCompactSpace

/-- The class of locally compact sober spaces in `TopCat.{u}`. -/
def locallyCompactSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ LocallyCompactSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `locallyCompactSoberClass`. -/
theorem locallyCompactSoberClass_def (X : TopCat.{u}) :
    locallyCompactSoberClass X = (LocallyCompactSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem locallyCompactSoberClass_apply (X : TopCat.{u}) :
    locallyCompactSoberClass X ↔ LocallyCompactSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `locallyCompactSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsLocallyCompactSoberClass :
    (locallyCompactSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((locallyCompactClass.{u} ⊓ soberClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of locally compact Hausdorff spaces in `TopCat.{u}`. -/
def locallyCompactHausdorffClass : ObjectProperty TopCat.{u} :=
  fun X ↦ LocallyCompactSpace X ∧ T2Space X

/-- Definitional unfolding of `locallyCompactHausdorffClass`. -/
theorem locallyCompactHausdorffClass_def (X : TopCat.{u}) :
    locallyCompactHausdorffClass X = (LocallyCompactSpace X ∧ T2Space X) := rfl

@[simp, grind =] theorem locallyCompactHausdorffClass_apply (X : TopCat.{u}) :
    locallyCompactHausdorffClass X ↔ LocallyCompactSpace X ∧ T2Space X := Iff.rfl

/-- `locallyCompactHausdorffClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsLocallyCompactHausdorffClass :
    (locallyCompactHausdorffClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((locallyCompactClass.{u} ⊓ t2Class.{u}).IsClosedUnderIsomorphisms)

/-- The class of stably locally compact spaces in `TopCat.{u}`. -/
def stablyLocallyCompactClass : ObjectProperty TopCat.{u} := fun X ↦ StablyLocallyCompactSpace X

/-- Definitional unfolding of `stablyLocallyCompactClass`. -/
theorem stablyLocallyCompactClass_def (X : TopCat.{u}) :
    stablyLocallyCompactClass X = StablyLocallyCompactSpace X := rfl

@[simp, grind =] theorem stablyLocallyCompactClass_apply (X : TopCat.{u}) :
    stablyLocallyCompactClass X ↔ StablyLocallyCompactSpace X := Iff.rfl

/-- `stablyLocallyCompactClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsStablyLocallyCompactClass :
    (stablyLocallyCompactClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : StablyLocallyCompactSpace _ := h; exact StablyLocallyCompactSpace.homeomorph e

/-- The class of stably compact spaces in `TopCat.{u}`. -/
def stablyCompactClass : ObjectProperty TopCat.{u} := fun X ↦ StablyCompactSpace X

/-- Definitional unfolding of `stablyCompactClass`. -/
theorem stablyCompactClass_def (X : TopCat.{u}) :
    stablyCompactClass X = StablyCompactSpace X := rfl

@[simp, grind =] theorem stablyCompactClass_apply (X : TopCat.{u}) :
    stablyCompactClass X ↔ StablyCompactSpace X := Iff.rfl

/-- `stablyCompactClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsStablyCompactClass :
    (stablyCompactClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : StablyCompactSpace _ := h; exact StablyCompactSpace.homeomorph e

/-- The class of compact, locally compact spaces in `TopCat.{u}`. -/
def compactLocallyCompactClass : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ LocallyCompactSpace X

/-- Definitional unfolding of `compactLocallyCompactClass`. -/
theorem compactLocallyCompactClass_def (X : TopCat.{u}) :
    compactLocallyCompactClass X = (CompactSpace X ∧ LocallyCompactSpace X) := rfl

@[simp, grind =] theorem compactLocallyCompactClass_apply (X : TopCat.{u}) :
    compactLocallyCompactClass X ↔ CompactSpace X ∧ LocallyCompactSpace X := Iff.rfl

/-- `compactLocallyCompactClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactLocallyCompactClass :
    (compactLocallyCompactClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((compactClass.{u} ⊓ locallyCompactClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of compact, locally compact, sober spaces in `TopCat.{u}`. -/
def compactLocallyCompactSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ LocallyCompactSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `compactLocallyCompactSoberClass`. -/
theorem compactLocallyCompactSoberClass_def (X : TopCat.{u}) :
    compactLocallyCompactSoberClass X =
      (CompactSpace X ∧ LocallyCompactSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem compactLocallyCompactSoberClass_apply (X : TopCat.{u}) :
    compactLocallyCompactSoberClass X ↔
      CompactSpace X ∧ LocallyCompactSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `compactLocallyCompactSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactLocallyCompactSoberClass :
    (compactLocallyCompactSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    ((compactClass.{u} ⊓ (locallyCompactClass.{u} ⊓ soberClass.{u})).IsClosedUnderIsomorphisms)

/-- The class of domain-theoretically coherent spaces in `TopCat.{u}`. -/
def coherentClass : ObjectProperty TopCat.{u} := fun X ↦ IsCoherentSpace X

/-- Definitional unfolding of `coherentClass`. -/
theorem coherentClass_def (X : TopCat.{u}) : coherentClass X = IsCoherentSpace X := rfl

@[simp, grind =] theorem coherentClass_apply (X : TopCat.{u}) :
    coherentClass X ↔ IsCoherentSpace X := Iff.rfl

/-- `coherentClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCoherentClass :
    (coherentClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : IsCoherentSpace _ := h; exact IsCoherentSpace.homeomorph e

/-- The class of coherent sober spaces in `TopCat.{u}`. -/
def coherentSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ IsCoherentSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `coherentSoberClass`. -/
theorem coherentSoberClass_def (X : TopCat.{u}) :
    coherentSoberClass X = (IsCoherentSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem coherentSoberClass_apply (X : TopCat.{u}) :
    coherentSoberClass X ↔ IsCoherentSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `coherentSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCoherentSoberClass :
    (coherentSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((coherentClass.{u} ⊓ soberClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of compact coherent spaces in `TopCat.{u}`. -/
def compactCoherentClass : ObjectProperty TopCat.{u} := fun X ↦ CompactSpace X ∧ IsCoherentSpace X

/-- Definitional unfolding of `compactCoherentClass`. -/
theorem compactCoherentClass_def (X : TopCat.{u}) :
    compactCoherentClass X = (CompactSpace X ∧ IsCoherentSpace X) := rfl

@[simp, grind =] theorem compactCoherentClass_apply (X : TopCat.{u}) :
    compactCoherentClass X ↔ CompactSpace X ∧ IsCoherentSpace X := Iff.rfl

/-- `compactCoherentClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactCoherentClass :
    (compactCoherentClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((compactClass.{u} ⊓ coherentClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of compact coherent sober spaces in `TopCat.{u}`. -/
def compactCoherentSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `compactCoherentSoberClass`. -/
theorem compactCoherentSoberClass_def (X : TopCat.{u}) :
    compactCoherentSoberClass X =
      (CompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem compactCoherentSoberClass_apply (X : TopCat.{u}) :
    compactCoherentSoberClass X ↔
      CompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `compactCoherentSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactCoherentSoberClass :
    (compactCoherentSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    ((compactClass.{u} ⊓ (coherentClass.{u} ⊓ soberClass.{u})).IsClosedUnderIsomorphisms)

/-- The class of Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}`. -/
def weaklyHausdorffClass : ObjectProperty TopCat.{u} := fun X ↦ WeaklyHausdorffSpace X

/-- Definitional unfolding of `weaklyHausdorffClass`. -/
theorem weaklyHausdorffClass_def (X : TopCat.{u}) :
    weaklyHausdorffClass X = WeaklyHausdorffSpace X := rfl

@[simp, grind =] theorem weaklyHausdorffClass_apply (X : TopCat.{u}) :
    weaklyHausdorffClass X ↔ WeaklyHausdorffSpace X := Iff.rfl

/-- `weaklyHausdorffClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsWeaklyHausdorffClass :
    (weaklyHausdorffClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : WeaklyHausdorffSpace _ := h; exact WeaklyHausdorffSpace.homeomorph e

/-- The class of Keimel--Lawson weakly Hausdorff compact spaces in `TopCat.{u}`. -/
def weaklyHausdorffCompactClass : ObjectProperty TopCat.{u} :=
  fun X ↦ WeaklyHausdorffSpace X ∧ CompactSpace X

/-- Definitional unfolding of `weaklyHausdorffCompactClass`. -/
theorem weaklyHausdorffCompactClass_def (X : TopCat.{u}) :
    weaklyHausdorffCompactClass X = (WeaklyHausdorffSpace X ∧ CompactSpace X) := rfl

@[simp, grind =] theorem weaklyHausdorffCompactClass_apply (X : TopCat.{u}) :
    weaklyHausdorffCompactClass X ↔ WeaklyHausdorffSpace X ∧ CompactSpace X := Iff.rfl

/-- `weaklyHausdorffCompactClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsWeaklyHausdorffCompactClass :
    (weaklyHausdorffCompactClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((weaklyHausdorffClass.{u} ⊓ compactClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of Keimel--Lawson weakly Hausdorff sober spaces in `TopCat.{u}`. -/
def weaklyHausdorffSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ WeaklyHausdorffSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `weaklyHausdorffSoberClass`. -/
theorem weaklyHausdorffSoberClass_def (X : TopCat.{u}) :
    weaklyHausdorffSoberClass X = (WeaklyHausdorffSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem weaklyHausdorffSoberClass_apply (X : TopCat.{u}) :
    weaklyHausdorffSoberClass X ↔ WeaklyHausdorffSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `weaklyHausdorffSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsWeaklyHausdorffSoberClass :
    (weaklyHausdorffSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((weaklyHausdorffClass.{u} ⊓ soberClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of Keimel--Lawson weakly Hausdorff compact sober spaces in `TopCat.{u}`. -/
def weaklyHausdorffCompactSoberClass : ObjectProperty TopCat.{u} :=
  fun X ↦ WeaklyHausdorffSpace X ∧ CompactSpace X ∧ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `weaklyHausdorffCompactSoberClass`. -/
theorem weaklyHausdorffCompactSoberClass_def (X : TopCat.{u}) :
    weaklyHausdorffCompactSoberClass X =
      (WeaklyHausdorffSpace X ∧ CompactSpace X ∧ QuasiSober X ∧ T0Space X) := rfl

@[simp, grind =] theorem weaklyHausdorffCompactSoberClass_apply (X : TopCat.{u}) :
    weaklyHausdorffCompactSoberClass X ↔
      WeaklyHausdorffSpace X ∧ CompactSpace X ∧ QuasiSober X ∧ T0Space X := Iff.rfl

/-- `weaklyHausdorffCompactSoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsWeaklyHausdorffCompactSoberClass :
    (weaklyHausdorffCompactSoberClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    ((weaklyHausdorffClass.{u} ⊓ (compactClass.{u} ⊓ soberClass.{u})).IsClosedUnderIsomorphisms)

/-- The class of coherent Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}`. -/
def coherentWeaklyHausdorffClass : ObjectProperty TopCat.{u} :=
  fun X ↦ IsCoherentSpace X ∧ WeaklyHausdorffSpace X

/-- Definitional unfolding of `coherentWeaklyHausdorffClass`. -/
theorem coherentWeaklyHausdorffClass_def (X : TopCat.{u}) :
    coherentWeaklyHausdorffClass X = (IsCoherentSpace X ∧ WeaklyHausdorffSpace X) := rfl

@[simp, grind =] theorem coherentWeaklyHausdorffClass_apply (X : TopCat.{u}) :
    coherentWeaklyHausdorffClass X ↔ IsCoherentSpace X ∧ WeaklyHausdorffSpace X := Iff.rfl

/-- `coherentWeaklyHausdorffClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCoherentWeaklyHausdorffClass :
    (coherentWeaklyHausdorffClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((coherentClass.{u} ⊓ weaklyHausdorffClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of compact coherent Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}`. -/
def compactCoherentWeaklyHausdorffClass : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X

/-- Definitional unfolding of `compactCoherentWeaklyHausdorffClass`. -/
theorem compactCoherentWeaklyHausdorffClass_def (X : TopCat.{u}) :
    compactCoherentWeaklyHausdorffClass X =
      (CompactSpace X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X) := rfl

@[simp, grind =] theorem compactCoherentWeaklyHausdorffClass_apply (X : TopCat.{u}) :
    compactCoherentWeaklyHausdorffClass X ↔
      CompactSpace X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X := Iff.rfl

/-- `compactCoherentWeaklyHausdorffClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsCompactCoherentWeaklyHausdorffClass :
    (compactCoherentWeaklyHausdorffClass.{u}).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    ((compactClass.{u} ⊓ coherentWeaklyHausdorffClass.{u}).IsClosedUnderIsomorphisms)

/-- The class of locally strongly sober spaces in `TopCat.{u}`. -/
def locallyStronglySoberClass : ObjectProperty TopCat.{u} := fun X ↦ LocallyStronglySoberSpace X

/-- Definitional unfolding of `locallyStronglySoberClass`. -/
theorem locallyStronglySoberClass_def (X : TopCat.{u}) :
    locallyStronglySoberClass X = LocallyStronglySoberSpace X := rfl

@[simp, grind =] theorem locallyStronglySoberClass_apply (X : TopCat.{u}) :
    locallyStronglySoberClass X ↔ LocallyStronglySoberSpace X := Iff.rfl

/-- `locallyStronglySoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsLocallyStronglySoberClass :
    (locallyStronglySoberClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : LocallyStronglySoberSpace _ := h; exact LocallyStronglySoberSpace.homeomorph e

/-- Equality `locallyStronglySoberClass = coherentSoberClass ⊓ weaklyHausdorffClass`. -/
theorem locallyStronglySoberClass_eq_inf :
    locallyStronglySoberClass.{u} = coherentSoberClass.{u} ⊓ weaklyHausdorffClass.{u} := by
  ext X; change locallyStronglySoberClass X ↔ coherentSoberClass X ∧ weaklyHausdorffClass X
  rw [locallyStronglySoberClass_apply,
    locallyStronglySoberSpace_iff_sober_coherent_weaklyHausdorff,
    coherentSoberClass_apply, weaklyHausdorffClass_apply]; tauto

/-- The class of strongly sober spaces in `TopCat.{u}`. -/
def stronglySoberClass : ObjectProperty TopCat.{u} := fun X ↦ StronglySoberSpace X

/-- Definitional unfolding of `stronglySoberClass`. -/
theorem stronglySoberClass_def (X : TopCat.{u}) :
    stronglySoberClass X = StronglySoberSpace X := rfl

@[simp, grind =] theorem stronglySoberClass_apply (X : TopCat.{u}) :
    stronglySoberClass X ↔ StronglySoberSpace X := Iff.rfl

/-- `stronglySoberClass` is closed under isomorphisms in `TopCat.{u}`. -/
instance instIsClosedUnderIsomorphismsStronglySoberClass :
    (stronglySoberClass.{u}).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_homeomorph fun e h ↦ by
    have : StronglySoberSpace _ := h; exact StronglySoberSpace.homeomorph e

/-- Equality `stronglySoberClass = compactClass ⊓ locallyStronglySoberClass`. -/
theorem stronglySoberClass_eq_inf :
    stronglySoberClass.{u} = compactClass.{u} ⊓ locallyStronglySoberClass.{u} := by
  ext X; change stronglySoberClass X ↔ compactClass X ∧ locallyStronglySoberClass X
  rw [stronglySoberClass_apply, stronglySoberSpace_iff_locallyStronglySober_and_compact,
    compactClass_apply, locallyStronglySoberClass_apply, and_comm]

/-- Equality `stablyLocallyCompactClass = locallyCompactClass ⊓ locallyStronglySoberClass`. -/
theorem stablyLocallyCompactClass_eq_inf :
    stablyLocallyCompactClass.{u} = locallyCompactClass.{u} ⊓ locallyStronglySoberClass.{u} := by
  ext X; change stablyLocallyCompactClass X ↔ locallyCompactClass X ∧ locallyStronglySoberClass X
  rw [stablyLocallyCompactClass_apply,
    stablyLocallyCompactSpace_iff_locallyCompact_and_locallyStronglySober,
    locallyCompactClass_apply, locallyStronglySoberClass_apply]

/-- Equality `stablyCompactClass = locallyCompactClass ⊓ stronglySoberClass`. -/
theorem stablyCompactClass_eq_inf :
    stablyCompactClass.{u} = locallyCompactClass.{u} ⊓ stronglySoberClass.{u} := by
  ext X; change stablyCompactClass X ↔ locallyCompactClass X ∧ stronglySoberClass X
  rw [stablyCompactClass_apply, stablyCompactSpace_iff_locallyCompact_and_stronglySober,
    locallyCompactClass_apply, stronglySoberClass_apply]

end NonHausdorffClasses

end Papers.arxiv_2404_18614
