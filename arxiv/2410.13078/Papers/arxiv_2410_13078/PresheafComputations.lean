module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Lambert, "A Topos-Theoretic
   Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching
   Spacetime", arXiv:2410.13078 (v1), https://arxiv.org/abs/2410.13078. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13078.ObviouslyUndivided
public import PaperLib.CategoryTheory.Logic.PresheafForcing

/-!
# Presheaf Category Computations and the Indistinguishability Interpretation

This module formalizes Sections 4.1–4.2 of Michael J. Lambert's *A Topos-Theoretic Semantics of
Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

## Main declarations

- **Presheaf forcing of interior and closure**: predicate names `predName`, repaired representable
  forcing of `alexandrovInt` over all incoming morphisms `f : d ⟶ c`
  (`presheaf_forces_alexandrovInt_iff`), and exact representable forcing of `alexandrovCl`
  (`presheaf_forces_alexandrovCl_iff`).
- **Explicit presheaf constructions**: componentwise sieve evaluations for pullback kernels
  (`kernelRel`, `kernelRel_isEquivRel`, `presheaf_kernelRel_mem_iff`), diagonal equality
  (`presheaf_eqRel_mem_iff`), power-object transition maps and transposes
  (`presheaf_predTranspose_app`, `presheaf_predName_app`), downsegments and upsegments
  (`presheaf_downsegment_mem_iff`, `presheaf_upsegment_mem_iff`), singletons
  (`presheaf_singleton_mem_iff`), inverse images (`presheaf_invImage_upsegment_mem_iff`), and the
  direct `P(↑) ∘ ↓` computation of `alexandrovInt` (`presheaf_alexandrovInt_mem_iff`).
- **Indistinguishability interpretation**: specialization to `historiesPresheaf W` with
  `obviouslyUndividedRel W` (`historiesPresheaf_box_forcing_iff`,
  `historiesPresheaf_diamond_forcing_iff`), plus pointwise specializations to history predicates
  (`historyPred`) and constant global truth values.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - `\label{proposition:presheafforcingsemanticsinteriorandclosure}` (Proposition 4.1,
    `main.tex` L1781–1797): `presheaf_forces_alexandrovInt_iff`,
    `presheaf_forces_alexandrovInt_at_stage`, `presheaf_forces_alexandrovCl_iff`.
  - Construction 4.1 & Examples 4.2–4.4
    (`\label{example:classifyingmorphismforordersinpresheaftopos}`, `main.tex` L1808–1934):
    `kernelRel`, `kernelRel_isEquivRel`, `presheaf_kernelRel_mem_iff`, `presheaf_eqRel_mem_iff`.
  - Construction 4.2 & Examples 4.5–4.6
    (`\label{example:completedescriptionofupsetanddownsetarrowsinpresheaftoposes}`,
    `main.tex` L1936–2039): `presheaf_powerObject_map_app`, `presheaf_predTranspose_app`,
    `presheaf_predName_app`, `presheaf_downsegment_mem_iff`, `presheaf_upsegment_mem_iff`,
    `presheaf_singleton_mem_iff`.
  - Construction 4.3 & Example 4.7 (`\label{construction:powersetofupsetarrowdescription}`,
    `main.tex` L2041–2138):
    `presheaf_invImage_upsegment_mem_iff`, `presheaf_alexandrovInt_mem_iff`,
    `presheaf_alexandrovInt_predName_mem_iff`.
  - `§4.2` (`\label{subsection:indistinguishability}`, `main.tex` L2140–2256):
    `historiesPresheaf_box_forcing_iff`, `historiesPresheaf_diamond_forcing_iff`, `historyPred`,
    `historiesPresheaf_box_historyPred_iff`, `historiesPresheaf_diamond_historyPred_iff`.

## Formalization Notes

- In Proposition 4.1(1) (`\label{proposition:presheafforcingsemanticsinteriorandclosure}`,
  `main.tex` L1784), representable Kripke–Joyal forcing of `a ∈ □φ` at stage `c` requires
  quantifying over all incoming morphisms `f : d ⟶ c` and elements `b ∈ X(d)` satisfying
  `r_d(X(f)(a), b)` (matching the sieve computation in Example 4.7, L2113–2123), rather than
  testing only `f = 𝟙 c` at stage `c` alone. Restricting to `f = 𝟙 c` gives the necessary
  condition `presheaf_forces_alexandrovInt_at_stage`, whereas the sharp two-way equivalence is
  `presheaf_forces_alexandrovInt_iff`.
-/

public section

universe v u

namespace Papers.arxiv_2410_13078

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject

/-! ### 1. Predicate Names and Internal Pullback Kernels -/

section PredicateNamesAndKernels

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Name `1 ⟶ P_X.obj` of a predicate `φ : X ⟶ 𝒞.Ω` via exponential transposition. -/
@[expose] noncomputable def predName (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X)
    (φ : X ⟶ 𝒞.Ω) : ⊤_ C ⟶ P_X.obj :=
  P_X.predTranspose 𝒞 ((Limits.prod.fst : Limits.prod X (⊤_ C) ⟶ X) ≫ φ)

/-- Definitional unfolding of `predName`. -/
theorem predName_def (𝒞 : Subobject.Classifier C) {X : C} (P_X : PowerObject X) (φ : X ⟶ 𝒞.Ω) :
    predName 𝒞 P_X φ = P_X.predTranspose 𝒞 (Limits.prod.fst ≫ φ) := rfl

/-- Membership in `predName 𝒞 P_X φ` along any generalized element evaluates to `φ`. -/
@[simp, grind =] theorem prod_lift_predName_comp_memPred (𝒞 : Subobject.Classifier C) {X V : C}
    (P_X : PowerObject X) (φ : X ⟶ 𝒞.Ω) (b : V ⟶ X) (w : V ⟶ ⊤_ C) :
    Limits.prod.lift b (w ≫ predName 𝒞 P_X φ) ≫ P_X.memPred 𝒞 = b ≫ φ := by
  have h : Limits.prod.lift b (w ≫ predName 𝒞 P_X φ) =
      Limits.prod.lift b w ≫ Limits.prod.map (𝟙 X) (predName 𝒞 P_X φ) := by
    apply Limits.prod.hom_ext <;> simp
  rw [h, assoc, predName_def, P_X.prod_map_id_predTranspose_comp_memPred, ← assoc,
    Limits.prod.lift_fst]

/-- A generalized element `b : V ⟶ X` forces `b ∈_X predName 𝒞 P_X φ` iff `b` forces `φ`. -/
theorem forces_memPred_predName_iff (𝒞 : Subobject.Classifier C) {X V : C}
    (P_X : PowerObject X) (φ : X ⟶ 𝒞.Ω) (b : V ⟶ X) (w : V ⟶ ⊤_ C) :
    𝒞.Forces (Limits.prod.lift b (w ≫ predName 𝒞 P_X φ)) (P_X.memPred 𝒞) ↔ 𝒞.Forces b φ := by
  rw [Classifier.forces_def, prod_lift_predName_comp_memPred, ← Classifier.forces_def]

/-- Pullback kernel pair morphism `X ×_Y X ⟶ X × X` associated to `τ : X ⟶ Y`. -/
@[expose] noncomputable def kernelPair {X Y : C} (τ : X ⟶ Y) :
    Limits.pullback τ τ ⟶ Limits.prod X X :=
  Limits.prod.lift (Limits.pullback.fst τ τ) (Limits.pullback.snd τ τ)

/-- Definitional unfolding of `kernelPair`. -/
theorem kernelPair_def {X Y : C} (τ : X ⟶ Y) :
    kernelPair τ = Limits.prod.lift (Limits.pullback.fst τ τ) (Limits.pullback.snd τ τ) := rfl

/-- The kernel pair morphism `kernelPair τ` is always a monomorphism. -/
instance instMonoKernelPair {X Y : C} (τ : X ⟶ Y) : Mono (kernelPair τ) where
  right_cancellation {_} _ _ huv := by
    apply Limits.pullback.hom_ext
    · simpa [kernelPair_def, assoc] using huv =≫ Limits.prod.fst
    · simpa [kernelPair_def, assoc] using huv =≫ Limits.prod.snd

/-- The kernel relation `Subobject (Limits.prod X X)` of a morphism `τ : X ⟶ Y`. -/
@[expose] noncomputable def kernelRel {X Y : C} (τ : X ⟶ Y) : Subobject (Limits.prod X X) :=
  Subobject.mk (kernelPair τ)

/-- Definitional unfolding of `kernelRel`. -/
theorem kernelRel_def {X Y : C} (τ : X ⟶ Y) : kernelRel τ = Subobject.mk (kernelPair τ) := rfl

/-- A pair of generalized elements `⟨a, b⟩` factors through `kernelRel τ` iff `a ≫ τ = b ≫ τ`. -/
theorem kernelRel_factors_iff {X Y W : C} (τ : X ⟶ Y) (a b : W ⟶ X) :
    (kernelRel τ).Factors (Limits.prod.lift a b) ↔ a ≫ τ = b ≫ τ := by
  change (∃ k : W ⟶ Limits.pullback τ τ, k ≫ kernelPair τ = Limits.prod.lift a b) ↔ _
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hab ↦
    ⟨Limits.pullback.lift a b hab, by apply Limits.prod.hom_ext <;> simp [kernelPair_def]⟩⟩
  have ha : k ≫ Limits.pullback.fst τ τ = a := by
    simpa [kernelPair_def, assoc] using hk =≫ Limits.prod.fst
  have hb : k ≫ Limits.pullback.snd τ τ = b := by
    simpa [kernelPair_def, assoc] using hk =≫ Limits.prod.snd
  rw [← ha, ← hb, assoc, assoc, Limits.pullback.condition]

/-- The kernel relation `kernelRel τ` of any morphism `τ : X ⟶ Y` is an internal equivalence
relation. -/
theorem kernelRel_isEquivRel [HasImages C] {X Y : C} (τ : X ⟶ Y) : (kernelRel τ).IsEquivRel := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Subobject.isReflexiveRel_iff_factors]
    exact fun _ a ↦ (kernelRel_factors_iff τ a a).mpr rfl
  · rw [Subobject.isSymmetricRel_iff_factors]
    exact fun _ a b h ↦ (kernelRel_factors_iff τ b a).mpr ((kernelRel_factors_iff τ a b).mp h).symm
  · rw [Subobject.isTransitiveRel_iff_factors]
    exact fun _ a b c h1 h2 ↦ (kernelRel_factors_iff τ a c).mpr
      (((kernelRel_factors_iff τ a b).mp h1).trans ((kernelRel_factors_iff τ b c).mp h2))

end PredicateNamesAndKernels

/-! ### 2. Presheaf Forcing Semantics of Interior and Closure -/

section PresheafInteriorClosureForcing

variable {D : Type u} [Category.{v} D]

private lemma prod_lift_app {X Y Z : Dᵒᵖ ⥤ Type (max u v)} (f : Z ⟶ X) (g : Z ⟶ Y)
    (d : Dᵒᵖ) (z : Z.obj d) :
    (Limits.prod.lift f g).app d z = FunctorToTypes.prodMk (f.app d z) (g.app d z) := by
  refine FunctorToTypes.prod_ext' X Y d _ _ ?_ ?_
  · have h := congrArg (fun (η : Z ⟶ X) ↦ η.app d z) (Limits.prod.lift_fst f g)
    rw [NatTrans.comp_app, CategoryTheory.comp_apply] at h; rw [FunctorToTypes.prodMk_fst, h]
  · have h := congrArg (fun (η : Z ⟶ Y) ↦ η.app d z) (Limits.prod.lift_snd f g)
    rw [NatTrans.comp_app, CategoryTheory.comp_apply] at h; rw [FunctorToTypes.prodMk_snd, h]

private lemma prod_map_app {X₁ X₂ Y₁ Y₂ : Dᵒᵖ ⥤ Type (max u v)} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (d : Dᵒᵖ) (a : X₁.obj d) (b : Y₁.obj d) :
    (Limits.prod.map f g).app d (FunctorToTypes.prodMk a b) =
      FunctorToTypes.prodMk (f.app d a) (g.app d b) := by
  have heq : Limits.prod.map f g =
      Limits.prod.lift (Limits.prod.fst ≫ f) (Limits.prod.snd ≫ g) := by
    apply Limits.prod.hom_ext <;> simp
  rw [heq, prod_lift_app, NatTrans.comp_app, CategoryTheory.comp_apply, FunctorToTypes.prodMk_fst,
    NatTrans.comp_app, CategoryTheory.comp_apply, FunctorToTypes.prodMk_snd]

private lemma prod_eta {X Y : Dᵒᵖ ⥤ Type (max u v)} (d : Dᵒᵖ) (z : (Limits.prod X Y).obj d) :
    z = FunctorToTypes.prodMk ((Limits.prod.fst (X := X) (Y := Y)).app d z)
      ((Limits.prod.snd (X := X) (Y := Y)).app d z) :=
  FunctorToTypes.prod_ext' X Y d _ _
    (FunctorToTypes.prodMk_fst _ _).symm (FunctorToTypes.prodMk_snd _ _).symm

private lemma presheaf_prod_lift_symm {c : D} {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (a : X.obj (.op c)) (b : Y.obj (.op c)) :
    Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b) =
      uliftYonedaEquiv.{u}.symm (FunctorToTypes.prodMk a b) := by
  apply uliftYonedaEquiv.{u}.injective; rw [Equiv.apply_symm_apply]
  refine FunctorToTypes.prod_ext' X Y (.op c) _ _ ?_ ?_
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_fst, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_fst]
  · rw [← uliftYonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply,
      FunctorToTypes.prodMk_snd]

private lemma presheafComponentRel_iff_factors {X : Dᵒᵖ ⥤ Type (max u v)}
    (r : Subobject (Limits.prod X X)) (d : D) (x y : X.obj (.op d)) :
    r.presheafComponentRel (.op d) x y ↔
      r.Factors (Limits.prod.lift (uliftYonedaEquiv.{u}.symm x) (uliftYonedaEquiv.{u}.symm y)) := by
  have h1 := (Classifier.presheaf_forces_uliftYoneda_iff_mem_range
    (FunctorToTypes.prodMk x y) (r.relPred (Presheaf.classifier D))).symm
  rw [Subobject.predEquiv_relPred] at h1
  change r.presheafComponentRel (.op d) x y ↔ _ at h1
  rw [h1, ← presheaf_prod_lift_symm, Classifier.forces_relPred_iff]

/-- Repaired presheaf forcing semantics of interior: `a ∈ X(c)` forces `a ∈ □φ` iff for every
incoming `f : d ⟶ c` and `b ∈ X(d)` with `r_d(X(f)(a), b)`, `φ_d(b) = ⊤`. -/
theorem presheaf_forces_alexandrovInt_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : X.obj (.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a)
        (terminal.from (uliftYoneda.{u}.obj c) ≫ predName (Presheaf.classifier D) P_X φ ≫
          alexandrovInt (Presheaf.classifier D) P_X P_PX r))
        (P_X.memPred (Presheaf.classifier D)) ↔
      ∀ ⦃d : D⦄ (f : d ⟶ c) (b : X.obj (.op d)), r.presheafComponentRel (.op d) (X.map f.op a) b →
        (φ.app (.op d) b : Sieve d) = (⊤ : Sieve d) := by
  rw [← assoc (terminal.from _), forces_memPred_alexandrovInt_iff]
  refine ⟨fun h d f b hrel ↦ ?_, fun h V p b_mor hfac ↦ ?_⟩
  · have hfac : r.Factors (Limits.prod.lift (uliftYoneda.{u}.map f ≫ uliftYonedaEquiv.{u}.symm a)
        (uliftYonedaEquiv.{u}.symm b)) := by
      rw [uliftYonedaEquiv_symm_naturality_left]
      exact (presheafComponentRel_iff_factors r d (X.map f.op a) b).mp hrel
    have h0 := h (uliftYoneda.{u}.map f) (uliftYonedaEquiv.{u}.symm b) hfac
    rwa [← assoc, Subsingleton.elim (uliftYoneda.{u}.map f ≫ terminal.from _) (terminal.from _),
      forces_memPred_predName_iff, Classifier.presheaf_forces_uliftYoneda_iff] at h0
  · rw [← assoc, Subsingleton.elim (p ≫ terminal.from _) (terminal.from V),
      forces_memPred_predName_iff, Classifier.presheaf_forces_iff]
    intro d w; obtain ⟨u, hu⟩ := (Subobject.factors_iff _ _).mp hfac
    have happ := congrArg (fun (η : V ⟶ Limits.prod X X) ↦ η.app (.op d) w) hu
    rw [NatTrans.comp_app, CategoryTheory.comp_apply, prod_lift_app, NatTrans.comp_app,
      CategoryTheory.comp_apply] at happ
    exact h (p.app (.op d) w).down (b_mor.app (.op d) w)
      ((Subobject.presheafComponentRel_def r (.op d) _ _).mpr ⟨u.app (.op d) w, happ⟩)

/-- Equivalent representable-forcing form of `presheaf_forces_alexandrovInt_iff`. -/
theorem presheaf_forces_alexandrovInt_iff_forces {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : X.obj (.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a)
        (terminal.from (uliftYoneda.{u}.obj c) ≫ predName (Presheaf.classifier D) P_X φ ≫
          alexandrovInt (Presheaf.classifier D) P_X P_PX r))
        (P_X.memPred (Presheaf.classifier D)) ↔
      ∀ ⦃d : D⦄ (f : d ⟶ c) (b : X.obj (.op d)), r.presheafComponentRel (.op d) (X.map f.op a) b →
        (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm b) φ := by
  simp only [presheaf_forces_alexandrovInt_iff, Classifier.presheaf_forces_uliftYoneda_iff]

/-- Necessary single-stage consequence of `presheaf_forces_alexandrovInt_iff` at `f = 𝟙 c`. -/
theorem presheaf_forces_alexandrovInt_at_stage {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    (a : X.obj (.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω)
    (h : (Presheaf.classifier D).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a)
        (terminal.from (uliftYoneda.{u}.obj c) ≫ predName (Presheaf.classifier D) P_X φ ≫
          alexandrovInt (Presheaf.classifier D) P_X P_PX r)) (P_X.memPred (Presheaf.classifier D)))
    (b : X.obj (.op c)) (hrel : r.presheafComponentRel (.op c) a b) :
    (φ.app (.op c) b : Sieve c) = (⊤ : Sieve c) :=
  (presheaf_forces_alexandrovInt_iff P_X P_PX r a φ).mp h (𝟙 c) b (by simpa using hrel)

/-- Presheaf forcing semantics of closure: `a ∈ X(c)` forces `a ∈ ◇φ` iff there exists `b ∈ X(c)`
such that `r_c(a, b)` and `φ_c(b) = ⊤`. -/
theorem presheaf_forces_alexandrovCl_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj)
    (P_Ω : PowerObject (Presheaf.classifier D).Ω) (r : Subobject (Limits.prod X X))
    (a : X.obj (.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a)
        (terminal.from (uliftYoneda.{u}.obj c) ≫ predName (Presheaf.classifier D) P_X φ ≫
          alexandrovCl (Presheaf.classifier D) P_X P_PX P_Ω r))
        (P_X.memPred (Presheaf.classifier D)) ↔
      ∃ b : X.obj (.op c),
        r.presheafComponentRel (.op c) a b ∧ (φ.app (.op c) b : Sieve c) = (⊤ : Sieve c) := by
  have _ : EssentiallySmall.{max u v} D := inferInstance
  rw [← assoc (terminal.from _), forces_memPred_alexandrovCl_iff]
  refine ⟨fun ⟨V, p, hp, b_mor, hrel, hb⟩ ↦ ?_, fun ⟨b, hrel, hφ⟩ ↦
    ⟨uliftYoneda.{u}.obj c, 𝟙 _, inferInstance, uliftYonedaEquiv.{u}.symm b,
      by rw [id_comp]; exact (presheafComponentRel_iff_factors r c a b).mp hrel,
      by rwa [id_comp, forces_memPred_predName_iff, Classifier.presheaf_forces_uliftYoneda_iff]⟩⟩
  obtain ⟨sec, hsec⟩ := Classifier.presheaf_epi_from_uliftYoneda_split p
  let b : X.obj (.op c) := uliftYonedaEquiv.{u} (sec ≫ b_mor)
  have hsymm : uliftYonedaEquiv.{u}.symm b = sec ≫ b_mor :=
    uliftYonedaEquiv.{u}.symm_apply_apply (sec ≫ b_mor)
  refine ⟨b, (presheafComponentRel_iff_factors r c a b).mpr ?_, ?_⟩
  · have hpair : Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b) =
        sec ≫ Limits.prod.lift (p ≫ uliftYonedaEquiv.{u}.symm a) b_mor := by
      rw [hsymm]; apply Limits.prod.hom_ext <;> simp [← assoc, hsec]
    exact hpair ▸ Subobject.factors_of_factors_right sec hrel
  · rw [← assoc, Subsingleton.elim (p ≫ terminal.from _) (terminal.from V),
      forces_memPred_predName_iff] at hb
    have hb_sec := Classifier.Forces.comp (Presheaf.classifier D) hb sec
    rwa [← hsymm, Classifier.presheaf_forces_uliftYoneda_iff] at hb_sec

/-- Equivalent representable-forcing form of `presheaf_forces_alexandrovCl_iff`. -/
theorem presheaf_forces_alexandrovCl_iff_forces {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj)
    (P_Ω : PowerObject (Presheaf.classifier D).Ω) (r : Subobject (Limits.prod X X))
    (a : X.obj (.op c)) (φ : X ⟶ (Presheaf.classifier D).Ω) :
    (Presheaf.classifier D).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a)
        (terminal.from (uliftYoneda.{u}.obj c) ≫ predName (Presheaf.classifier D) P_X φ ≫
          alexandrovCl (Presheaf.classifier D) P_X P_PX P_Ω r))
        (P_X.memPred (Presheaf.classifier D)) ↔
      ∃ b : X.obj (.op c), r.presheafComponentRel (.op c) a b ∧
        (Presheaf.classifier D).Forces (uliftYonedaEquiv.{u}.symm b) φ := by
  simp only [presheaf_forces_alexandrovCl_iff, Classifier.presheaf_forces_uliftYoneda_iff]

end PresheafInteriorClosureForcing

/-! ### 3. Explicit Presheaf Constructions -/

section ExplicitPresheafConstructions

variable {D : Type u} [Category.{v} D]

private lemma uliftYonedaEquiv_symm_app {c d : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (b : X.obj (.op c)) (f : d ⟶ c) :
    (uliftYonedaEquiv.{u}.symm b).app (.op d) (ULift.up f) = X.map f.op b := rfl

private lemma prod_map_id_comp {X Y Z W : Dᵒᵖ ⥤ Type (max u v)} (x : Y ⟶ Z) (y : Z ⟶ W) :
    Limits.prod.map (𝟙 X) (x ≫ y) =
      Limits.prod.lift Limits.prod.fst ((Limits.prod.snd ≫ x) ≫ y) := by
  apply Limits.prod.hom_ext <;> simp

private lemma natTrans_congr_prodMk {X : Dᵒᵖ ⥤ Type (max u v)} {c d : D}
    {η₁ η₂ : Limits.prod X (uliftYoneda.{u}.obj c) ⟶ (Presheaf.classifier D).Ω}
    (h : η₁ = η₂) (a : X.obj (.op d)) (f : d ⟶ c) :
    (η₁.app (.op d) (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) =
      (η₂.app (.op d) (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) :=
  congrArg (fun η ↦ η.app (.op d) (FunctorToTypes.prodMk a (ULift.up f))) h

/-- Componentwise sieve membership of `(kernelRel τ).relPred`: `f : d ⟶ c` belongs to
`ker(τ)_c(a, b)` iff `τ_d(a·f) = τ_d(b·f)`. -/
theorem presheaf_kernelRel_mem_iff {X Y : Dᵒᵖ ⥤ Type (max u v)} (τ : X ⟶ Y)
    {c d : D} (f : d ⟶ c) (a b : X.obj (.op c)) :
    Sieve.arrows (((kernelRel τ).relPred (Presheaf.classifier D)).app (.op c)
        (FunctorToTypes.prodMk a b) : Sieve c) f ↔
      τ.app (.op d) (X.map f.op a) = τ.app (.op d) (X.map f.op b) := by
  rw [Classifier.presheaf_relPred_mem_iff_presheafComponentRel, presheafComponentRel_iff_factors,
    kernelRel_factors_iff, uliftYonedaEquiv_symm_comp, uliftYonedaEquiv_symm_comp]
  exact uliftYonedaEquiv.{u}.symm.injective.eq_iff

/-- Componentwise sieve membership of `eqPred X`. -/
theorem presheaf_eqRel_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)} {c d : D} (f : d ⟶ c)
    (a b : X.obj (.op c)) :
    Sieve.arrows (((Presheaf.classifier D).eqPred X).app (.op c)
        (FunctorToTypes.prodMk a b) : Sieve c) f ↔ X.map f.op a = X.map f.op b :=
  Classifier.presheaf_eqPred_mem_iff f a b

/-- The internal relation predicate of the diagonal subobject equals `eqPred X`. -/
theorem presheaf_diag_relPred_eq_eqPred (X : Dᵒᵖ ⥤ Type (max u v)) :
    (Subobject.mk (Limits.diag X)).relPred (Presheaf.classifier D) =
      (Presheaf.classifier D).eqPred X := by
  apply ((Presheaf.classifier D).predEquiv (Limits.prod X X)).injective
  rw [Subobject.predEquiv_relPred, Classifier.eqPred_def, Classifier.predEquiv_χ]

/-- Action of power-object transition functions under `presheafPowerObjectObjEquiv`. -/
theorem presheaf_powerObject_map_app {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    {c d e : D} (f : d ⟶ c) (s : P_X.obj.obj (.op c)) (g : e ⟶ d) (a : X.obj (.op e)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X d (P_X.obj.map f.op s)).app (.op e)
        (FunctorToTypes.prodMk a (ULift.up g)) : Sieve e) =
      ((Classifier.presheafPowerObjectObjEquiv P_X c s).app (.op e)
        (FunctorToTypes.prodMk a (ULift.up (g ≫ f))) : Sieve e) := by
  have hpred : Classifier.presheafPowerObjectObjEquiv P_X d (P_X.obj.map f.op s) =
      Limits.prod.map (𝟙 X) (uliftYoneda.{u}.map f) ≫
        Classifier.presheafPowerObjectObjEquiv P_X c s := by
    rw [Classifier.presheafPowerObjectObjEquiv_apply, Classifier.presheafPowerObjectObjEquiv_apply,
      ← uliftYonedaEquiv_symm_naturality_left, ← assoc]
    congr 1; apply Limits.prod.hom_ext <;> simp
  have happ := natTrans_congr_prodMk hpred a g
  rwa [NatTrans.comp_app, CategoryTheory.comp_apply, prod_map_app, NatTrans.id_app,
    CategoryTheory.id_apply] at happ

/-- Componentwise evaluation of `P_X.predTranspose` under `presheafPowerObjectObjEquiv`. -/
theorem presheaf_predTranspose_app {X Y : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    (g : Limits.prod X Y ⟶ (Presheaf.classifier D).Ω) {c d : D}
    (b : Y.obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.predTranspose (Presheaf.classifier D) g).app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) =
      (g.app (.op d) (FunctorToTypes.prodMk a (Y.map f.op b)) : Sieve d) := by
  have hpred : Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.predTranspose (Presheaf.classifier D) g).app (.op c) b) =
      Limits.prod.map (𝟙 X) (uliftYonedaEquiv.{u}.symm b) ≫ g := by
    rw [Classifier.presheafPowerObjectObjEquiv_apply, ← uliftYonedaEquiv_symm_comp]
    have hmap : Limits.prod.map (𝟙 X)
          (uliftYonedaEquiv.{u}.symm b ≫ P_X.predTranspose (Presheaf.classifier D) g) =
        Limits.prod.map (𝟙 X) (uliftYonedaEquiv.{u}.symm b) ≫
          Limits.prod.map (𝟙 X) (P_X.predTranspose (Presheaf.classifier D) g) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hmap, assoc, P_X.prod_map_id_predTranspose_comp_memPred]
  have happ := natTrans_congr_prodMk hpred a f
  rwa [NatTrans.comp_app, CategoryTheory.comp_apply, prod_map_app, NatTrans.id_app,
    CategoryTheory.id_apply, uliftYonedaEquiv_symm_app] at happ

/-- Componentwise evaluation of `predName` under `presheafPowerObjectObjEquiv`. -/
theorem presheaf_predName_app {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    (φ : X ⟶ (Presheaf.classifier D).Ω) {c d : D}
    (t : (⊤_ (Dᵒᵖ ⥤ Type (max u v))).obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((predName (Presheaf.classifier D) P_X φ).app (.op c) t)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) = (φ.app (.op d) a : Sieve d) := by
  rw [predName_def, presheaf_predTranspose_app]
  simp [NatTrans.comp_app, CategoryTheory.comp_apply, FunctorToTypes.prodMk_fst]

/-- Componentwise evaluation of `P_X.downsegment r`: `↓_c(b)_d(f, a) = (a ≤_d b·f)`. -/
theorem presheaf_downsegment_app {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    (r : Subobject (Limits.prod X X)) {c d : D} (b : X.obj (.op c))
    (f : d ⟶ c) (a : X.obj (.op d)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.downsegment r).app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) =
      ((r.relPred (Presheaf.classifier D)).app (.op d)
        (FunctorToTypes.prodMk a (X.map f.op b)) : Sieve d) := by
  have hpred : Classifier.presheafPowerObjectObjEquiv P_X c ((P_X.downsegment r).app (.op c) b) =
      Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ uliftYonedaEquiv.{u}.symm b) ≫
        r.relPred (Presheaf.classifier D) := by
    rw [Classifier.presheafPowerObjectObjEquiv_apply, ← uliftYonedaEquiv_symm_comp,
      prod_map_id_comp, P_X.memPred_downsegment]
  have happ := natTrans_congr_prodMk hpred a f
  rwa [NatTrans.comp_app, CategoryTheory.comp_apply, prod_lift_app, NatTrans.comp_app,
    CategoryTheory.comp_apply, FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_snd,
    uliftYonedaEquiv_symm_app] at happ

/-- Componentwise sieve membership of `P_X.downsegment r`. -/
theorem presheaf_downsegment_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    (r : Subobject (Limits.prod X X)) {c d e : D} (b : X.obj (.op c))
    (f : d ⟶ c) (a : X.obj (.op d)) (g : e ⟶ d) :
    Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.downsegment r).app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) g ↔
      r.presheafComponentRel (.op e) (X.map g.op a) (X.map (g ≫ f).op b) := by
  rw [presheaf_downsegment_app, Classifier.presheaf_relPred_mem_iff_presheafComponentRel,
    op_comp, Functor.map_comp, CategoryTheory.comp_apply]

/-- Componentwise evaluation of `P_X.upsegment r`: `↑_c(b)_d(f, a) = (b·f ≤_d a)`. -/
theorem presheaf_upsegment_app {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    (r : Subobject (Limits.prod X X)) {c d : D} (b : X.obj (.op c))
    (f : d ⟶ c) (a : X.obj (.op d)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.upsegment r).app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) =
      ((r.relPred (Presheaf.classifier D)).app (.op d)
        (FunctorToTypes.prodMk (X.map f.op b) a) : Sieve d) := by
  have hpred : Classifier.presheafPowerObjectObjEquiv P_X c ((P_X.upsegment r).app (.op c) b) =
      Limits.prod.lift (Limits.prod.snd ≫ uliftYonedaEquiv.{u}.symm b) Limits.prod.fst ≫
        r.relPred (Presheaf.classifier D) := by
    rw [Classifier.presheafPowerObjectObjEquiv_apply, ← uliftYonedaEquiv_symm_comp,
      prod_map_id_comp, P_X.memPred_upsegment]
  have happ := natTrans_congr_prodMk hpred a f
  rwa [NatTrans.comp_app, CategoryTheory.comp_apply, prod_lift_app, NatTrans.comp_app,
    CategoryTheory.comp_apply, FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_snd,
    uliftYonedaEquiv_symm_app] at happ

/-- Componentwise sieve membership of `P_X.upsegment r`. -/
theorem presheaf_upsegment_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    (r : Subobject (Limits.prod X X)) {c d e : D} (b : X.obj (.op c))
    (f : d ⟶ c) (a : X.obj (.op d)) (g : e ⟶ d) :
    Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.upsegment r).app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) g ↔
      r.presheafComponentRel (.op e) (X.map (g ≫ f).op b) (X.map g.op a) := by
  rw [presheaf_upsegment_app, Classifier.presheaf_relPred_mem_iff_presheafComponentRel,
    op_comp, Functor.map_comp, CategoryTheory.comp_apply]

/-- Componentwise evaluation of `P_X.leRelSubobject`. -/
theorem presheaf_leRelSubobject_componentRel_iff {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) {e : D} (τ₁ τ₂ : P_X.obj.obj (.op e)) :
    (P_X.leRelSubobject (Presheaf.classifier D)).presheafComponentRel (.op e) τ₁ τ₂ ↔
      ∀ ⦃k : D⦄ (h : k ⟶ e) (x : X.obj (.op k)) ⦃j : D⦄ (m : j ⟶ k),
        Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X e τ₁).app (.op k)
          (FunctorToTypes.prodMk x (ULift.up h)) : Sieve k) m →
        Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X e τ₂).app (.op k)
          (FunctorToTypes.prodMk x (ULift.up h)) : Sieve k) m := by
  rw [presheafComponentRel_iff_factors, PowerObject.leRelSubobject_factors_iff,
    P_X.relEquiv_apply, P_X.relEquiv_apply]
  have hrel (τ : P_X.obj.obj (.op e)) :
      (Subobject.pullback (Limits.prod.map (𝟙 X) (uliftYonedaEquiv.{u}.symm τ))).obj
        P_X.memSubobject =
      (Presheaf.classifier D).predEquiv (Limits.prod X (uliftYoneda.{u}.obj e))
        (Classifier.presheafPowerObjectObjEquiv P_X e τ) := by
    rw [Classifier.presheafPowerObjectObjEquiv_apply, Classifier.predEquiv_comp,
      PowerObject.predEquiv_memPred]
  rw [hrel τ₁, hrel τ₂, Classifier.predEquiv_le_iff_impHom,
    ← Classifier.forces_def, Classifier.presheaf_forces_iff]
  refine ⟨fun himp k h x j m hm ↦ ?_, fun hle k z ↦ ?_⟩
  · have happ := himp k (FunctorToTypes.prodMk x (ULift.up h))
    rw [prod_lift_app] at happ
    exact (Classifier.presheaf_impHom_eq_top_iff _ _).mp happ m hm
  · rw [prod_eta (.op k) z, prod_lift_app]
    exact (Classifier.presheaf_impHom_eq_top_iff _ _).mpr (fun {_} m hm ↦ hle _ _ m hm)

/-- Componentwise evaluation of `P_X.singleton` under `presheafPowerObjectObjEquiv`. -/
theorem presheaf_singleton_app {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    {c d : D} (b : X.obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X c
        (P_X.singleton.app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) =
      (((Presheaf.classifier D).eqPred X).app (.op d)
        (FunctorToTypes.prodMk a (X.map f.op b)) : Sieve d) := by
  rw [← P_X.downsegment_diag_eq_singleton, presheaf_downsegment_app,
    presheaf_diag_relPred_eq_eqPred]

/-- Componentwise sieve membership of `P_X.singleton`. -/
theorem presheaf_singleton_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)} (P_X : PowerObject X)
    {c d e : D} (b : X.obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) (g : e ⟶ d) :
    Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c
        (P_X.singleton.app (.op c) b)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) g ↔
      X.map g.op a = X.map (g ≫ f).op b := by
  rw [presheaf_singleton_app, presheaf_eqRel_mem_iff, op_comp, Functor.map_comp,
    CategoryTheory.comp_apply]

/-- Componentwise evaluation of `P_X.invImage P_Y m` under `presheafPowerObjectObjEquiv`. -/
theorem presheaf_invImage_app {X Y : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (m : X ⟶ Y)
    {c d : D} (θ : P_Y.obj.obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) :
    ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.invImage P_Y m).app (.op c) θ)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) =
      ((Classifier.presheafPowerObjectObjEquiv P_Y c θ).app (.op d)
        (FunctorToTypes.prodMk (m.app (.op d) a) (ULift.up f)) : Sieve d) := by
  have hpred : Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.invImage P_Y m).app (.op c) θ) =
      Limits.prod.map m (𝟙 (uliftYoneda.{u}.obj c)) ≫
        Classifier.presheafPowerObjectObjEquiv P_Y c θ := by
    rw [Classifier.presheafPowerObjectObjEquiv_apply, Classifier.presheafPowerObjectObjEquiv_apply,
      ← uliftYonedaEquiv_symm_comp, prod_map_id_comp, P_X.memPred_invImage, ← assoc]
    congr 1; apply Limits.prod.hom_ext <;> simp
  have happ := natTrans_congr_prodMk hpred a f
  rwa [NatTrans.comp_app, CategoryTheory.comp_apply, prod_map_app, NatTrans.id_app,
    CategoryTheory.id_apply] at happ

/-- Componentwise sieve membership of `P(↑)` applied to `θ ∈ P^2 X(c)`. -/
theorem presheaf_invImage_upsegment_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    {c d e : D} (θ : P_PX.obj.obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) (g : e ⟶ d) :
    Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((P_X.invImage P_PX (P_X.upsegment r)).app (.op c) θ)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) g ↔
      Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_PX c θ).app (.op d)
        (FunctorToTypes.prodMk ((P_X.upsegment r).app (.op d) a) (ULift.up f)) : Sieve d) g := by
  rw [presheaf_invImage_app]

/-- Direct componentwise sieve computation of `alexandrovInt = P(↑) ∘ ↓` in presheaf topoi. -/
theorem presheaf_alexandrovInt_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X))
    {c d e : D} (s : P_X.obj.obj (.op c)) (f : d ⟶ c) (a : X.obj (.op d)) (g : e ⟶ d) :
    Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((alexandrovInt (Presheaf.classifier D) P_X P_PX r).app (.op c) s)).app (.op d)
        (FunctorToTypes.prodMk a (ULift.up f)) : Sieve d) g ↔
      ∀ ⦃k : D⦄ (h : k ⟶ e) (b : X.obj (.op k)) ⦃j : D⦄ (m : j ⟶ k),
        Sieve.arrows ((r.relPred (Presheaf.classifier D)).app (.op k)
          (FunctorToTypes.prodMk (X.map (h ≫ g).op a) b) : Sieve k) m →
        Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c s).app (.op k)
          (FunctorToTypes.prodMk b (ULift.up (h ≫ g ≫ f))) : Sieve k) m := by
  rw [alexandrovInt_def, NatTrans.comp_app, CategoryTheory.comp_apply,
    presheaf_invImage_upsegment_mem_iff, presheaf_downsegment_mem_iff,
    presheaf_leRelSubobject_componentRel_iff, ← NatTrans.naturality_apply (P_X.upsegment r) g.op a]
  refine forall₃_congr fun k h b ↦ forall₂_congr fun j m ↦ ?_
  have h1 : ((Classifier.presheafPowerObjectObjEquiv P_X e
      ((P_X.upsegment r).app (.op e) (X.map g.op a))).app (.op k)
      (FunctorToTypes.prodMk b (ULift.up h)) : Sieve k) =
    ((r.relPred (Presheaf.classifier D)).app (.op k)
      (FunctorToTypes.prodMk (X.map (h ≫ g).op a) b) : Sieve k) := by
    rw [presheaf_upsegment_app, op_comp, Functor.map_comp, CategoryTheory.comp_apply]
  have h2 := presheaf_powerObject_map_app P_X (g ≫ f) s h b
  exact imp_congr (congrArg (fun S : Sieve k ↦ S.arrows m) h1).to_iff
    (congrArg (fun S : Sieve k ↦ S.arrows m) h2).to_iff

/-- Direct sieve computation of `a ∈_c □φ` from `alexandrovInt = P(↑) ∘ ↓` and `predName`. -/
theorem presheaf_alexandrovInt_predName_mem_iff {X : Dᵒᵖ ⥤ Type (max u v)}
    (P_X : PowerObject X) (P_PX : PowerObject P_X.obj) (r : Subobject (Limits.prod X X)) {c : D}
    (t : (⊤_ (Dᵒᵖ ⥤ Type (max u v))).obj (.op c))
    (φ : X ⟶ (Presheaf.classifier D).Ω) (a : X.obj (.op c)) :
    Sieve.arrows ((Classifier.presheafPowerObjectObjEquiv P_X c
        ((alexandrovInt (Presheaf.classifier D) P_X P_PX r).app (.op c)
          ((predName (Presheaf.classifier D) P_X φ).app (.op c) t))).app (.op c)
        (FunctorToTypes.prodMk a (ULift.up (𝟙 c))) : Sieve c) (𝟙 c) ↔
      ∀ ⦃k : D⦄ (h : k ⟶ c) (b : X.obj (.op k)) ⦃j : D⦄ (m : j ⟶ k),
        Sieve.arrows ((r.relPred (Presheaf.classifier D)).app (.op k)
          (FunctorToTypes.prodMk (X.map h.op a) b) : Sieve k) m →
        Sieve.arrows (φ.app (.op k) b : Sieve k) m := by
  rw [presheaf_alexandrovInt_mem_iff]
  refine forall₃_congr fun k h b ↦ forall₂_congr fun j m ↦ ?_
  have h1 := presheaf_predName_app P_X φ t (h ≫ 𝟙 c ≫ 𝟙 c) b
  exact imp_congr (by rw [comp_id]) (congrArg (fun S : Sieve k ↦ S.arrows m) h1).to_iff

end ExplicitPresheafConstructions

/-! ### 4. The Indistinguishability Interpretation -/

section IndistinguishabilityInterpretation

variable {W : Type u} [PartialOrder W]

/-- Epistemic indistinguishability semantics of necessity `□φ` on `historiesPresheaf W`. -/
theorem historiesPresheaf_box_forcing_iff (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) {e : W} (h : (historiesPresheaf.{u} W).obj (.op e))
    (φ : historiesPresheaf.{u} W ⟶ (Presheaf.classifier W).Ω) :
    (Presheaf.classifier W).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h)
        (terminal.from (uliftYoneda.{u}.obj e) ≫ predName (Presheaf.classifier W) P_H φ ≫
          alexandrovInt (Presheaf.classifier W) P_H P_PH (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      ∀ ⦃e' : W⦄ (hle : e' ≤ e) (h' : (historiesPresheaf.{u} W).obj (.op e')),
        ObviouslyUndivided e' ⟨h.1, h.1.lower_closed h.2 hle⟩ h' →
        (φ.app (.op e') h' : Sieve e') = (⊤ : Sieve e') := by
  rw [presheaf_forces_alexandrovInt_iff]
  exact ⟨fun hbox _ hle h' huv ↦ hbox (homOfLE hle) h'
      ((presheafComponentRel_obviouslyUndividedRel W _ _ _).mpr huv),
    fun hbox _ f h' huv ↦ hbox (leOfHom f) h'
      ((presheafComponentRel_obviouslyUndividedRel W _ _ _).mp huv)⟩

/-- Equivalent forcing form of `historiesPresheaf_box_forcing_iff` in terms of `e' ⊩ φ(h')`. -/
theorem historiesPresheaf_box_forcing_iff' (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) {e : W} (h : (historiesPresheaf.{u} W).obj (.op e))
    (φ : historiesPresheaf.{u} W ⟶ (Presheaf.classifier W).Ω) :
    (Presheaf.classifier W).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h)
        (terminal.from (uliftYoneda.{u}.obj e) ≫ predName (Presheaf.classifier W) P_H φ ≫
          alexandrovInt (Presheaf.classifier W) P_H P_PH (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      ∀ ⦃e' : W⦄ (hle : e' ≤ e) (h' : (historiesPresheaf.{u} W).obj (.op e')),
        ObviouslyUndivided e' ⟨h.1, h.1.lower_closed h.2 hle⟩ h' →
        (Presheaf.classifier W).Forces (uliftYonedaEquiv.{u}.symm h') φ := by
  simp only [historiesPresheaf_box_forcing_iff, Classifier.presheaf_forces_uliftYoneda_iff]

/-- Epistemic indistinguishability semantics of possibility `◇φ` on `historiesPresheaf W`. -/
theorem historiesPresheaf_diamond_forcing_iff (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) (P_Ω : PowerObject (Presheaf.classifier W).Ω) {e : W}
    (h : (historiesPresheaf.{u} W).obj (.op e))
    (φ : historiesPresheaf.{u} W ⟶ (Presheaf.classifier W).Ω) :
    (Presheaf.classifier W).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h)
        (terminal.from (uliftYoneda.{u}.obj e) ≫ predName (Presheaf.classifier W) P_H φ ≫
          alexandrovCl (Presheaf.classifier W) P_H P_PH P_Ω (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      ∃ h' : (historiesPresheaf.{u} W).obj (.op e),
        ObviouslyUndivided e h h' ∧ (φ.app (.op e) h' : Sieve e) = (⊤ : Sieve e) := by
  simp only [presheaf_forces_alexandrovCl_iff, presheafComponentRel_obviouslyUndividedRel]

/-- Equivalent forcing form of `historiesPresheaf_diamond_forcing_iff` in terms of `e ⊩ φ(h')`. -/
theorem historiesPresheaf_diamond_forcing_iff' (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) (P_Ω : PowerObject (Presheaf.classifier W).Ω) {e : W}
    (h : (historiesPresheaf.{u} W).obj (.op e))
    (φ : historiesPresheaf.{u} W ⟶ (Presheaf.classifier W).Ω) :
    (Presheaf.classifier W).Forces (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h)
        (terminal.from (uliftYoneda.{u}.obj e) ≫ predName (Presheaf.classifier W) P_H φ ≫
          alexandrovCl (Presheaf.classifier W) P_H P_PH P_Ω (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      ∃ h' : (historiesPresheaf.{u} W).obj (.op e), ObviouslyUndivided e h h' ∧
        (Presheaf.classifier W).Forces (uliftYonedaEquiv.{u}.symm h') φ := by
  simp only [historiesPresheaf_diamond_forcing_iff, Classifier.presheaf_forces_uliftYoneda_iff]

/-- Internal predicate `historiesPresheaf W ⟶ Ω` induced by a history property `P`. -/
@[expose] noncomputable def historyPred (P : History W → Prop) :
    historiesPresheaf.{u} W ⟶ (Presheaf.classifier W).Ω :=
  (Presheaf.classifier W).χ ({ obj := fun _ ↦ { h | P h.1 }, map := fun _ _ hh ↦ hh } :
    Subfunctor (historiesPresheaf.{u} W)).ι

/-- Definitional unfolding of `historyPred`. -/
theorem historyPred_def (P : History W → Prop) :
    historyPred P = (Presheaf.classifier W).χ
      ({ obj := fun _ ↦ { h | P h.1 }, map := fun _ _ hh ↦ hh } :
        Subfunctor (historiesPresheaf.{u} W)).ι := rfl

/-- Evaluating `historyPred P` at stage `(e, h)` returns `⊤` iff `P h.1` holds. -/
@[simp, grind =] theorem historyPred_app_eq_top_iff (P : History W → Prop) {e : W}
    (h : (historiesPresheaf.{u} W).obj (.op e)) :
    ((historyPred P).app (.op e) h : Sieve e) = (⊤ : Sieve e) ↔ P h.1 := by
  let S : Subfunctor (historiesPresheaf.{u} W) :=
    { obj := fun _ ↦ { h | P h.1 }, map := fun _ _ hh ↦ hh }
  rw [← Classifier.presheaf_forces_uliftYoneda_iff,
    Classifier.presheaf_forces_uliftYoneda_iff_mem_range, historyPred_def,
    Classifier.predEquiv_χ, Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hp ↦ ⟨(Subobject.underlyingIso S.ι).inv.app (.op e) ⟨h, hp⟩, ?_⟩⟩
  · have h' : S.ι.app (.op e) ((Subobject.underlyingIso S.ι).hom.app (.op e) x) = h := by
      rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app,
        Subobject.underlyingIso_hom_comp_eq_mk, hx]
    exact h' ▸ ((Subobject.underlyingIso S.ι).hom.app (.op e) x).2
  · rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Subobject.underlyingIso_arrow]; rfl

/-- Forcing `historyPred P` at `(e, h)` reduces to `P h.1`. -/
theorem forces_historyPred_iff (P : History W → Prop) {e : W}
    (h : (historiesPresheaf.{u} W).obj (.op e)) :
    (Presheaf.classifier W).Forces (uliftYonedaEquiv.{u}.symm h) (historyPred P) ↔ P h.1 := by
  rw [Classifier.presheaf_forces_uliftYoneda_iff, historyPred_app_eq_top_iff]

/-- Pointwise specialization of `□` forcing on `historiesPresheaf W` for `historyPred P`. -/
theorem historiesPresheaf_box_historyPred_iff (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) {e : W} (h : (historiesPresheaf.{u} W).obj (.op e))
    (P : History W → Prop) :
    (Presheaf.classifier W).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h) (terminal.from (uliftYoneda.{u}.obj e) ≫
          predName (Presheaf.classifier W) P_H (historyPred P) ≫
          alexandrovInt (Presheaf.classifier W) P_H P_PH (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      ∀ ⦃e' : W⦄ (hle : e' ≤ e) (h' : (historiesPresheaf.{u} W).obj (.op e')),
        ObviouslyUndivided e' ⟨h.1, h.1.lower_closed h.2 hle⟩ h' → P h'.1 := by
  simp only [historiesPresheaf_box_forcing_iff, historyPred_app_eq_top_iff]

/-- Pointwise specialization of `◇` forcing on `historiesPresheaf W` for `historyPred P`. -/
theorem historiesPresheaf_diamond_historyPred_iff (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) (P_Ω : PowerObject (Presheaf.classifier W).Ω) {e : W}
    (h : (historiesPresheaf.{u} W).obj (.op e)) (P : History W → Prop) :
    (Presheaf.classifier W).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h) (terminal.from (uliftYoneda.{u}.obj e) ≫
          predName (Presheaf.classifier W) P_H (historyPred P) ≫
          alexandrovCl (Presheaf.classifier W) P_H P_PH P_Ω (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      ∃ h' : (historiesPresheaf.{u} W).obj (.op e), ObviouslyUndivided e h h' ∧ P h'.1 := by
  simp only [historiesPresheaf_diamond_forcing_iff, historyPred_app_eq_top_iff]

/-- Pointwise specialization of `□` forcing for a constant global truth value `ψ`. -/
theorem historiesPresheaf_box_const_iff (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) {e : W} (h : (historiesPresheaf.{u} W).obj (.op e))
    (ψ : ⊤_ (Wᵒᵖ ⥤ Type u) ⟶ (Presheaf.classifier W).Ω) :
    (Presheaf.classifier W).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h) (terminal.from (uliftYoneda.{u}.obj e) ≫
          predName (Presheaf.classifier W) P_H (terminal.from (historiesPresheaf.{u} W) ≫ ψ) ≫
          alexandrovInt (Presheaf.classifier W) P_H P_PH (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      (Presheaf.classifier W).Forces (terminal.from (uliftYoneda.{u}.obj e)) ψ := by
  rw [historiesPresheaf_box_forcing_iff']
  refine ⟨fun hbox ↦ ?_, fun hψ e' hle h' _ ↦ ?_⟩
  · have h0 := hbox le_rfl h (obviouslyUndivided_refl e h)
    rwa [Classifier.forces_def, ← assoc,
      Subsingleton.elim (uliftYonedaEquiv.{u}.symm h ≫ terminal.from _) (terminal.from _),
      ← Classifier.forces_def] at h0
  · rw [Classifier.forces_def, ← assoc,
      Subsingleton.elim (uliftYonedaEquiv.{u}.symm h' ≫ terminal.from _) (terminal.from _),
      Subsingleton.elim (terminal.from (uliftYoneda.{u}.obj e'))
        (uliftYoneda.{u}.map (homOfLE hle) ≫ terminal.from (uliftYoneda.{u}.obj e)), assoc]
    exact Classifier.Forces.comp (Presheaf.classifier W) hψ (uliftYoneda.{u}.map (homOfLE hle))

/-- Pointwise specialization of `◇` forcing for a constant global truth value `ψ`. -/
theorem historiesPresheaf_diamond_const_iff (P_H : PowerObject (historiesPresheaf.{u} W))
    (P_PH : PowerObject P_H.obj) (P_Ω : PowerObject (Presheaf.classifier W).Ω) {e : W}
    (h : (historiesPresheaf.{u} W).obj (.op e))
    (ψ : ⊤_ (Wᵒᵖ ⥤ Type u) ⟶ (Presheaf.classifier W).Ω) :
    (Presheaf.classifier W).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm h) (terminal.from (uliftYoneda.{u}.obj e) ≫
          predName (Presheaf.classifier W) P_H (terminal.from (historiesPresheaf.{u} W) ≫ ψ) ≫
          alexandrovCl (Presheaf.classifier W) P_H P_PH P_Ω (obviouslyUndividedRel.{u} W)))
        (P_H.memPred (Presheaf.classifier W)) ↔
      (Presheaf.classifier W).Forces (terminal.from (uliftYoneda.{u}.obj e)) ψ := by
  rw [historiesPresheaf_diamond_forcing_iff']
  refine ⟨fun ⟨h', _, hψ⟩ ↦ ?_, fun hψ ↦ ⟨h, obviouslyUndivided_refl e h, ?_⟩⟩
  · rwa [Classifier.forces_def, ← assoc,
      Subsingleton.elim (uliftYonedaEquiv.{u}.symm h' ≫ terminal.from _) (terminal.from _),
      ← Classifier.forces_def] at hψ
  · rwa [Classifier.forces_def, ← assoc,
      Subsingleton.elim (uliftYonedaEquiv.{u}.symm h ≫ terminal.from _) (terminal.from _),
      ← Classifier.forces_def]

end IndistinguishabilityInterpretation

end Papers.arxiv_2410_13078
