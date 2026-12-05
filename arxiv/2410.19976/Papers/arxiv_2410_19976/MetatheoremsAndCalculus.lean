module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adonai Schlup Sant'Anna, "Nobody needs
   equations", arXiv:2410.19976, https://arxiv.org/abs/2410.19976. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19976.SyntaxAndAxioms
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Rat.Encodable

/-!
# Metatheorems Connecting $\mathrm{ZF}$ and $Z\Phi$, Non-Transitive Models, and Calculus

This module formalizes under standard Lean axioms Sections 3, 4, 5, and 6 of Adonai Schlup
Sant'Anna's *Nobody needs equations* (`arXiv:2410.19976v1`), establishing the metamathematical
bridge between Zermelo–Fraenkel set theory $\mathrm{ZF}$ and the equation-free theory $Z\Phi$,
the Mostowski collapse form of the passage from $\mathrm{ZF}$ models to transitive $Z\Phi$
models, non-transitive $\in$-models of full $\mathrm{ZF}$, and the equation-free reformulation of
the differential equation $\frac{dy}{dx} = y$.

## Main declarations

- `Papers.arxiv_2410_19976.satisfiesZFAxiom_extensionality_of_isTransitiveClass`,
  `Papers.arxiv_2410_19976.similar_iff_eq_of_extensional`,
  `Papers.arxiv_2410_19976.substitutive_similar_of_isTransitiveClass`: transitivity implies
  extensionality, coincidence of `Similar` with identity, and full substitutivity on transitive
  $\in$-models.
- `Papers.arxiv_2410_19976.extensional_and_not_isTransitive_singleton_singleton_empty`,
  `Papers.arxiv_2410_19976.nonTransShift`, `Papers.arxiv_2410_19976.nonTransZFClass`,
  `Papers.arxiv_2410_19976.nonTransZFSetModel`,
  `Papers.arxiv_2410_19976.isZFModelStructure_nonTransZFClass`,
  `Papers.arxiv_2410_19976.isZFModelStructure_nonTransZFSetModel`: finite and full-$\mathrm{ZF}$
  non-transitive $\in$-models refuting the converse of transitivity-implies-extensionality.
- `Papers.arxiv_2410_19976.isZPhiModel_of_isZFModelStructure`,
  `Papers.arxiv_2410_19976.existsUnique_transitive_zf_and_zphi_model_relIso`,
  `Papers.arxiv_2410_19976.existsUnique_transitive_zphiModel_of_set_zfModel`,
  `Papers.arxiv_2410_19976.mostowskiCollapseSet_nonTransZFSetModel`: passage from $\mathrm{ZF}$
  models to $Z\Phi$ models in both raw and Mostowski-collapsed form.
- `Papers.arxiv_2410_19976.structureOfMemRel`,
  `Papers.arxiv_2410_19976.isZFModelStructure_of_extensional_of_isZPhiModel`,
  `Papers.arxiv_2410_19976.isZFModelStructure_of_isTransitiveClass_of_isZPhiModel`,
  `Papers.arxiv_2410_19976.isZFModelStructure_iff_isZPhiModel_of_isTransitiveClass`,
  `Papers.arxiv_2410_19976.realize_sentence_iff_elimEq_of_isTransitiveClass`: passage from
  extensional and transitive $Z\Phi$ models to $\mathrm{ZF}$ models and closed-sentence semantic
  translation.
- `Papers.arxiv_2410_19976.realToZFSet`, `Papers.arxiv_2410_19976.realFunGraph`,
  `Papers.arxiv_2410_19976.realFunGraphLift`, `Papers.arxiv_2410_19976.realDerivGraph`,
  `Papers.arxiv_2410_19976.realDerivGraphLift`,
  `Papers.arxiv_2410_19976.realDerivGraph_eq_realFunGraph_deriv`,
  `Papers.arxiv_2410_19976.hasDerivAt_self_iff_forall_mem_realDerivGraph`,
  `Papers.arxiv_2410_19976.hasDerivAt_self_iff_similar_in_transitive_zphiModel`,
  `Papers.arxiv_2410_19976.deriv_eq_self_iff_forall_mem_realDerivGraph`,
  `Papers.arxiv_2410_19976.deriv_eq_self_iff_similar_in_transitive_zphiModel`,
  `Papers.arxiv_2410_19976.piecewiseZeroExp`: genuine set-theoretic derivative graph and
  equation-free encoding of $\frac{dy}{dx} = y$ with positive and sharpness witnesses.

## Source correspondence

- Section 3 ("Models of ZF", line 176) and Section 6 (line 288):
  `satisfiesZFAxiom_extensionality_of_isTransitiveClass`, `similar_iff_eq_of_extensional`,
  `substitutive_similar_of_isTransitiveClass`.
- Section 4, Proposition 1 (lines 198–208): `isZPhiModel_of_isZFModelStructure`,
  `existsUnique_transitive_zf_and_zphi_model_relIso`,
  `existsUnique_transitive_zphiModel_of_set_zfModel`.
- Section 4, Proposition 2 (lines 210–220) and Section 5 (lines 254–260):
  `structureOfMemRel`, `isZFModelStructure_of_extensional_of_isZPhiModel`,
  `isZFModelStructure_of_isTransitiveClass_of_isZPhiModel`,
  `realize_sentence_iff_elimEq_of_isTransitiveClass`.
- Section 4, Equations (1) and (2) (lines 222–241): `realToZFSet`,
  `realFunGraph`, `realDerivGraph`, `realDerivGraph_eq_realFunGraph_deriv`,
  `hasDerivAt_self_iff_forall_mem_realDerivGraph`,
  `hasDerivAt_self_iff_similar_in_transitive_zphiModel`,
  `deriv_eq_self_iff_forall_mem_realDerivGraph`,
  `deriv_eq_self_iff_similar_in_transitive_zphiModel`.
-/

@[expose] public section

namespace Papers.arxiv_2410_19976

open _root_.FirstOrder _root_.FirstOrder.Language

universe u v w w'

/-! ### 1. Transitivity, extensionality, and substitutivity of similarity -/

/-- Every transitive class `M : Set ZFSet.{u}` induces a `Language.setTheory`-substructure
satisfying the Axiom of Extensionality (`ZF1`). -/
theorem satisfiesZFAxiom_extensionality_of_isTransitiveClass {M : Set ZFSet.{u}}
    (hM : ZFSet.IsTransitiveClass M) :
    SatisfiesZFAxiom (ZFSet.classSubstructure M) .zf1Extensionality := by
  intro x y hsim
  refine Subtype.ext (ZFSet.ext fun z ↦ ⟨fun hzx ↦ ?_, fun hzy ↦ ?_⟩)
  · have hzM : z ∈ M := hM.mem_of_mem x.2 hzx
    exact (hsim ⟨z, hzM⟩).mp hzx
  · have hzM : z ∈ M := hM.mem_of_mem y.2 hzy
    exact (hsim ⟨z, hzM⟩).mpr hzy

/-- Every transitive set `M : ZFSet.{u}` induces a `Language.setTheory`-substructure satisfying
the Axiom of Extensionality (`ZF1`). -/
theorem satisfiesZFAxiom_extensionality_of_isTransitive {M : ZFSet.{u}} (hM : M.IsTransitive) :
    SatisfiesZFAxiom M.toSubstructure .zf1Extensionality :=
  satisfiesZFAxiom_extensionality_of_isTransitiveClass hM.isTransitiveClass

/-- Under extensionality of `memRel`, similarity `Similar memRel x y` coincides with equality
`x = y`. -/
theorem similar_iff_eq_of_extensional {U : Type w} {memRel : U → U → Prop}
    (hext : ∀ x y : U, Similar memRel x y → x = y) (x y : U) :
    Similar memRel x y ↔ x = y :=
  ⟨hext x y, fun h ↦ h ▸ similar_refl x⟩

/-- In the `∈`-substructure of a transitive class `M : Set ZFSet.{u}`, similarity coincides with
equality. -/
theorem similar_classSubstructure_iff_eq_of_isTransitiveClass {M : Set ZFSet.{u}}
    (hM : ZFSet.IsTransitiveClass M) (x y : ZFSet.classSubstructure M) :
    Similar (structMemRel (ZFSet.classSubstructure M)) x y ↔ x = y :=
  similar_iff_eq_of_extensional (satisfiesZFAxiom_extensionality_of_isTransitiveClass hM) x y

/-- In the `∈`-substructure of a transitive set `M : ZFSet.{u}`, similarity coincides with
equality. -/
theorem similar_toSubstructure_iff_eq_of_isTransitive {M : ZFSet.{u}} (hM : M.IsTransitive)
    (x y : M.toSubstructure) :
    Similar (structMemRel M.toSubstructure) x y ↔ x = y :=
  similar_classSubstructure_iff_eq_of_isTransitiveClass hM.isTransitiveClass x y

/-- Under an extensional relation `memRel`, `Similar memRel` satisfies full substitutivity for
arbitrary predicates `P : U → Prop`. -/
theorem substitutive_similar_of_extensional {U : Type w} {memRel : U → U → Prop}
    (hext : ∀ x y : U, Similar memRel x y → x = y) (P : U → Prop) {x y : U}
    (hsim : Similar memRel x y) : P x ↔ P y := by
  rw [(similar_iff_eq_of_extensional hext x y).mp hsim]

/-- On any transitive class `M : Set ZFSet.{u}`, `Similar` satisfies full substitutivity for
every predicate `P : ZFSet.classSubstructure M → Prop`. -/
theorem substitutive_similar_of_isTransitiveClass {M : Set ZFSet.{u}}
    (hM : ZFSet.IsTransitiveClass M) (P : ZFSet.classSubstructure M → Prop)
    {x y : ZFSet.classSubstructure M}
    (hsim : Similar (structMemRel (ZFSet.classSubstructure M)) x y) : P x ↔ P y :=
  substitutive_similar_of_extensional
    (satisfiesZFAxiom_extensionality_of_isTransitiveClass hM) P hsim

/-- On any transitive set `M : ZFSet.{u}`, `Similar` satisfies full substitutivity for every
predicate `P : M.toSubstructure → Prop`. -/
theorem substitutive_similar_of_isTransitive {M : ZFSet.{u}} (hM : M.IsTransitive)
    (P : M.toSubstructure → Prop) {x y : M.toSubstructure}
    (hsim : Similar (structMemRel M.toSubstructure) x y) : P x ↔ P y :=
  substitutive_similar_of_isTransitiveClass hM.isTransitiveClass P hsim

/-- On any transitive class `M : Set ZFSet.{u}`, `Similar` preserves truth of every first-order
`Language.setTheory.Formula` in a substituted parameter slot. -/
theorem substitutive_similar_formula_of_isTransitiveClass {M : Set ZFSet.{u}}
    (hM : ZFSet.IsTransitiveClass M) {k : ℕ} (φ : Language.setTheory.Formula (Fin (k + 1)))
    (p : Fin k → ZFSet.classSubstructure M) {x y : ZFSet.classSubstructure M}
    (hsim : Similar (structMemRel (ZFSet.classSubstructure M)) x y) :
    φ.Realize (Fin.cons x p) ↔ φ.Realize (Fin.cons y p) :=
  substitutive_similar_of_isTransitiveClass hM (fun z ↦ φ.Realize (Fin.cons z p)) hsim

/-- On any transitive class `M : Set ZFSet.{u}`, `Similar` preserves truth of every equation-free
`ZPhiFormula` in a substituted parameter slot. -/
theorem substitutive_similar_zphiFormula_of_isTransitiveClass {M : Set ZFSet.{u}}
    (hM : ZFSet.IsTransitiveClass M) {k : ℕ} (ψ : ZPhiFormula (Fin (k + 1)))
    (p : Fin k → ZFSet.classSubstructure M) {x y : ZFSet.classSubstructure M}
    (hsim : Similar (structMemRel (ZFSet.classSubstructure M)) x y) :
    ψ.Realize (structMemRel (ZFSet.classSubstructure M)) (Fin.cons x p) ↔
      ψ.Realize (structMemRel (ZFSet.classSubstructure M)) (Fin.cons y p) :=
  substitutive_similar_of_isTransitiveClass hM
    (fun z ↦ ψ.Realize (structMemRel (ZFSet.classSubstructure M)) (Fin.cons z p)) hsim

/-- Failure of substitutivity of `Similar` in a non-transitive `∈`-interpretation: inside
`M = {{∅}, {{{∅}}}, {{{{∅}}}}}`, `{∅}` and `{{{∅}}}` are `Similar` (both have no members in `M`),
yet the `ZPhiFormula` membership test `· ∈ {{{{∅}}}}` separates them. -/
theorem not_substitutive_similar_of_nonTransitive :
    let M : ZFSet.{0} := {({∅} : ZFSet.{0}), {{{∅}}}, {{{{∅}}}}}
    ∃ (x y p : M.toSubstructure),
      Similar (structMemRel M.toSubstructure) x y ∧
        ZPhiFormula.Realize (structMemRel M.toSubstructure)
          (ZPhiBoundedFormula.mem (.inl 0) (.inl 1)) ![x, p] ∧
        ¬ ZPhiFormula.Realize (structMemRel M.toSubstructure)
          (ZPhiBoundedFormula.mem (.inl 0) (.inl 1)) ![y, p] := by
  let a : ZFSet.{0} := {∅}
  let b : ZFSet.{0} := {{{∅}}}
  let p0 : ZFSet.{0} := {{{{∅}}}}
  let M : ZFSet.{0} := {a, b, p0}
  have haM : a ∈ M := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have hbM : b ∈ M := ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_insert_iff.mpr (Or.inl rfl)))
  have hpM : p0 ∈ M :=
    ZFSet.mem_insert_iff.mpr
      (Or.inr (ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))))
  have hne_empty_a : (∅ : ZFSet.{0}) ≠ a := by
    intro h; have hm : (∅ : ZFSet.{0}) ∈ a := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm; exact ZFSet.notMem_empty ∅ hm
  have hne_empty_b : (∅ : ZFSet.{0}) ≠ b := by
    intro h; have hm : ({{∅}} : ZFSet.{0}) ∈ b := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm; exact ZFSet.notMem_empty {{∅}} hm
  have hne_empty_p : (∅ : ZFSet.{0}) ≠ p0 := by
    intro h; have hm : b ∈ p0 := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm; exact ZFSet.notMem_empty b hm
  have hne_a_b : a ≠ b := by
    intro h
    have hm : ({{∅}} : ZFSet.{0}) ∈ a := by
      rw [h]
      exact ZFSet.mem_singleton.mpr (rfl : ({{∅}} : ZFSet.{0}) = {{∅}})
    have h2 : ({{∅}} : ZFSet.{0}) = ∅ := ZFSet.mem_singleton.mp hm
    have hm2 : ({∅} : ZFSet.{0}) ∈ ({{∅}} : ZFSet.{0}) :=
      ZFSet.mem_singleton.mpr (rfl : ({∅} : ZFSet.{0}) = {∅})
    rw [h2] at hm2
    exact ZFSet.notMem_empty {∅} hm2
  have hne_s2_a : ({{∅}} : ZFSet.{0}) ≠ a := by
    intro h
    have h1 : ({∅} : ZFSet.{0}) ∈ ({{∅}} : ZFSet.{0}) :=
      ZFSet.mem_singleton.mpr (rfl : ({∅} : ZFSet.{0}) = {∅})
    rw [h] at h1
    exact hne_empty_a (ZFSet.mem_singleton.mp h1).symm
  have hne_s2_b : ({{∅}} : ZFSet.{0}) ≠ b := by
    intro h
    have hm : ({{∅}} : ZFSet.{0}) ∈ b :=
      ZFSet.mem_singleton.mpr (rfl : ({{∅}} : ZFSet.{0}) = {{∅}})
    rw [← h] at hm
    exact ZFSet.mem_irrefl ({{∅}} : ZFSet.{0}) hm
  have hne_s2_p : ({{∅}} : ZFSet.{0}) ≠ p0 := by
    intro h
    have hb : b ∈ p0 := ZFSet.mem_singleton.mpr (rfl : b = b)
    rw [← h] at hb
    exact hne_a_b (ZFSet.mem_singleton.mp hb).symm
  have hnot_in_a : ∀ t : M.toSubstructure, ¬ structMemRel M.toSubstructure t ⟨a, haM⟩ := by
    rintro ⟨t, htM⟩ hta
    have ht_eq : t = ∅ := ZFSet.mem_singleton.mp hta
    rw [ZFSet.mem_toSubstructure_iff, ZFSet.mem_insert_iff, ZFSet.mem_insert_iff,
      ZFSet.mem_singleton] at htM
    rcases htM with rfl | rfl | rfl
    · exact hne_empty_a ht_eq.symm
    · exact hne_empty_b ht_eq.symm
    · exact hne_empty_p ht_eq.symm
  have hnot_in_b : ∀ t : M.toSubstructure, ¬ structMemRel M.toSubstructure t ⟨b, hbM⟩ := by
    rintro ⟨t, htM⟩ htb
    have ht_eq : t = {{∅}} := ZFSet.mem_singleton.mp htb
    rw [ZFSet.mem_toSubstructure_iff, ZFSet.mem_insert_iff, ZFSet.mem_insert_iff,
      ZFSet.mem_singleton] at htM
    rcases htM with rfl | rfl | rfl
    · exact hne_s2_a ht_eq.symm
    · exact hne_s2_b ht_eq.symm
    · exact hne_s2_p ht_eq.symm
  refine ⟨⟨b, hbM⟩, ⟨a, haM⟩, ⟨p0, hpM⟩, fun t ↦ ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ (hnot_in_b t h).elim, fun h ↦ (hnot_in_a t h).elim⟩
  · rw [ZPhiFormula.realize_def, ZPhiBoundedFormula.realize_mem]
    change b ∈ p0
    exact ZFSet.mem_singleton.mpr rfl
  · rw [ZPhiFormula.realize_def, ZPhiBoundedFormula.realize_mem]
    change ¬ a ∈ p0
    exact fun hap ↦ hne_a_b (ZFSet.mem_singleton.mp hap)

/-! ### 2. Non-transitive $\in$-models of Extensionality and full $\mathrm{ZF}$ -/

/-- Minimal finite counterexample to the converse of transitivity-implies-extensionality:
`({{∅}} : ZFSet.{u})` satisfies Extensionality (`ZF1`) while failing to be transitive. -/
theorem extensional_and_not_isTransitive_singleton_singleton_empty :
    SatisfiesZFAxiom ({{∅}} : ZFSet.{u}).toSubstructure .zf1Extensionality ∧
      ¬ ({{∅}} : ZFSet.{u}).IsTransitive := by
  refine ⟨fun x y _ ↦ Subtype.ext ?_, fun htrans ↦ ?_⟩
  · have hx : x.1 = ({∅} : ZFSet.{u}) :=
      ZFSet.mem_singleton.mp (ZFSet.mem_toSubstructure_iff.mp x.2)
    have hy : y.1 = ({∅} : ZFSet.{u}) :=
      ZFSet.mem_singleton.mp (ZFSet.mem_toSubstructure_iff.mp y.2)
    exact hx.trans hy.symm
  · have hmem : (∅ : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) :=
      htrans.mem_trans (ZFSet.mem_singleton.mpr rfl) (ZFSet.mem_singleton.mpr rfl)
    have heq : (∅ : ZFSet.{u}) = {∅} := ZFSet.mem_singleton.mp hmem
    have h0 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← heq] at h0
    exact ZFSet.notMem_empty ∅ h0

/-- Recursive membership-preserving embedding `nonTransShift : ZFSet.{u} → ZFSet.{u}` defined by
`nonTransShift x = insert ∅ {nonTransShift y | y ∈ x}`. Every set in its image contains `∅`, so
`∅` itself lies outside its range while belonging to `nonTransShift ∅ = {∅}`. -/
noncomputable def nonTransShift (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.mem_wf.fix
    (fun x ih ↦ insert ∅
      (@ZFSet.image (fun y ↦ @dite _ (y ∈ x) (Classical.dec _) (fun hy ↦ ih y hy) (fun _ ↦ ∅))
        (Classical.allZFSetDefinable _) x)) x

/-- Recursive unfolding equation for `nonTransShift`. -/
theorem nonTransShift_def (x : ZFSet.{u}) :
    nonTransShift x = insert ∅ (@ZFSet.image nonTransShift (Classical.allZFSetDefinable _) x) := by
  classical
  rw [nonTransShift, ZFSet.mem_wf.fix_eq]
  congr 1
  ext z
  simp only [@ZFSet.mem_image _ (Classical.allZFSetDefinable _)]
  exact exists_congr fun y ↦
    ⟨fun ⟨hy, heq⟩ ↦ ⟨hy, by simpa [nonTransShift, dite_eq_left hy] using heq⟩,
     fun ⟨hy, heq⟩ ↦ ⟨hy, by simpa [nonTransShift, dite_eq_left hy] using heq⟩⟩

/-- Membership characterization for `nonTransShift x`. -/
@[simp]
theorem mem_nonTransShift_iff {x z : ZFSet.{u}} :
    z ∈ nonTransShift x ↔ z = ∅ ∨ ∃ y ∈ x, nonTransShift y = z := by
  rw [nonTransShift_def, ZFSet.mem_insert_iff, @ZFSet.mem_image _ (Classical.allZFSetDefinable _)]

/-- `∅` belongs to `nonTransShift x` for every `x : ZFSet.{u}`. -/
theorem empty_mem_nonTransShift (x : ZFSet.{u}) : ∅ ∈ nonTransShift x :=
  mem_nonTransShift_iff.mpr (Or.inl rfl)

/-- No value of `nonTransShift` is empty. -/
theorem nonTransShift_ne_empty (x : ZFSet.{u}) : nonTransShift x ≠ ∅ :=
  fun h ↦ ZFSet.notMem_empty ∅ (h ▸ empty_mem_nonTransShift x)

/-- `nonTransShift ∅ = {∅}`. -/
@[simp]
theorem nonTransShift_empty : nonTransShift (∅ : ZFSet.{u}) = {∅} := by
  ext z
  simp [ZFSet.notMem_empty]

/-- `nonTransShift` is injective on `ZFSet.{u}` by `∈`-induction. -/
theorem nonTransShift_injective : Function.Injective nonTransShift.{u} := by
  have hinj : ∀ x b : ZFSet.{u}, nonTransShift x = nonTransShift b → x = b := by
    intro x
    induction x using ZFSet.mem_wf.induction with
    | h x ih =>
      intro b hab
      ext c
      constructor
      · intro hcx
        have hcb : nonTransShift c ∈ nonTransShift b :=
          hab ▸ mem_nonTransShift_iff.mpr (Or.inr ⟨c, hcx, rfl⟩)
        rcases mem_nonTransShift_iff.mp hcb with hc0 | ⟨d, hdb, hdc⟩
        · exact (nonTransShift_ne_empty c hc0).elim
        · exact (ih c hcx d hdc.symm) ▸ hdb
      · intro hcb
        have hcx : nonTransShift c ∈ nonTransShift x :=
          hab.symm ▸ mem_nonTransShift_iff.mpr (Or.inr ⟨c, hcb, rfl⟩)
        rcases mem_nonTransShift_iff.mp hcx with hc0 | ⟨d, hdx, hdc⟩
        · exact (nonTransShift_ne_empty c hc0).elim
        · exact (ih d hdx c hdc) ▸ hdx
  exact fun _ _ h ↦ hinj _ _ h

/-- Equality of shifted sets reduces to equality of their preimages. -/
@[simp]
theorem nonTransShift_inj {x y : ZFSet.{u}} : nonTransShift x = nonTransShift y ↔ x = y :=
  nonTransShift_injective.eq_iff

/-- `nonTransShift` preserves and reflects `∈`. -/
theorem nonTransShift_mem_nonTransShift_iff {x y : ZFSet.{u}} :
    nonTransShift y ∈ nonTransShift x ↔ y ∈ x := by
  rw [mem_nonTransShift_iff]
  refine ⟨?_, fun hyx ↦ Or.inr ⟨y, hyx, rfl⟩⟩
  rintro (hy0 | ⟨w, hwx, hwy⟩)
  · exact (nonTransShift_ne_empty y hy0).elim
  · exact nonTransShift_injective hwy ▸ hwx

/-- Class-sized shifted image `nonTransZFClass = Set.range nonTransShift.{u}`. -/
noncomputable def nonTransZFClass : Set ZFSet.{u} := Set.range nonTransShift.{u}

/-- Unfolding equation for `nonTransZFClass`. -/
theorem nonTransZFClass_def : nonTransZFClass.{u} = Set.range nonTransShift.{u} := rfl

/-- Membership in `nonTransZFClass` holds iff the element lies in the range of `nonTransShift`. -/
@[simp]
theorem mem_nonTransZFClass_iff {z : ZFSet.{u}} :
    z ∈ nonTransZFClass.{u} ↔ ∃ x : ZFSet.{u}, nonTransShift x = z := Iff.rfl

/-- `∅` does not belong to `nonTransZFClass`. -/
theorem empty_notMem_nonTransZFClass : (∅ : ZFSet.{u}) ∉ nonTransZFClass.{u} := by
  rintro ⟨x, hx⟩
  exact nonTransShift_ne_empty x hx

/-- Canonical `∈`-isomorphism between `(ZFSet.{u}, ∈)` and `(nonTransZFClass.{u}, ∈)`. -/
noncomputable def nonTransZFClassRelIso :
    ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) ≃r Subrel (· ∈ ·) (· ∈ nonTransZFClass.{u}) where
  toFun x := ⟨nonTransShift x, x, rfl⟩
  invFun y := y.2.choose
  left_inv x := nonTransShift_injective ((⟨x, rfl⟩ : nonTransShift x ∈ nonTransZFClass).choose_spec)
  right_inv y := Subtype.ext y.2.choose_spec
  map_rel_iff' := nonTransShift_mem_nonTransShift_iff

/-- Canonical `Language.setTheory`-equivalence between `ZFSet.{u}` and
`ZFSet.classSubstructure nonTransZFClass.{u}`, obtained via `ZFSet.classSubstructureEquivOfRelIso`.
-/
noncomputable def nonTransZFClassEquiv :
    ZFSet.{u} ≃[Language.setTheory] ZFSet.classSubstructure nonTransZFClass.{u} :=
  let eUniv :
      Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ (Set.univ : Set ZFSet.{u})) ≃r
        ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let eSub :
      ZFSet.classSubstructure (Set.univ : Set ZFSet.{u}) ≃[Language.setTheory]
        ZFSet.classSubstructure nonTransZFClass.{u} :=
    ZFSet.classSubstructureEquivOfRelIso (eUniv.trans nonTransZFClassRelIso)
  let eTop : ZFSet.{u} ≃[Language.setTheory] ZFSet.classSubstructure (Set.univ : Set ZFSet.{u}) :=
    ZFSet.classSubstructure_univ.symm ▸
      (Substructure.topEquiv.symm :
        ZFSet.{u} ≃[Language.setTheory] (⊤ : Language.setTheory.Substructure ZFSet.{u}))
  eSub.comp eTop

/-- `ZFSet.classSubstructure nonTransZFClass.{u}` satisfies all nine proper axioms of
$\mathrm{ZF}$. -/
theorem isZFModelStructure_nonTransZFClass :
    IsZFModelStructure (ZFSet.classSubstructure nonTransZFClass.{u}) :=
  (FirstOrder.Language.Equiv.isZFModelStructure_iff nonTransZFClassEquiv).mp
    isZFModelStructure_zfSet

/-- `nonTransZFClass.{u}` is not a transitive class (`∅ ∈ nonTransShift ∅ ∈ nonTransZFClass`, yet
`∅ ∉ nonTransZFClass`). -/
theorem not_isTransitiveClass_nonTransZFClass : ¬ ZFSet.IsTransitiveClass nonTransZFClass.{u} := by
  intro htrans
  have h0 : (∅ : ZFSet.{u}) ∈ nonTransZFClass.{u} :=
    htrans.mem_of_mem ⟨∅, rfl⟩ (empty_mem_nonTransShift ∅)
  exact empty_notMem_nonTransZFClass h0

/-- Set-sized shifted `∈`-model in `ZFSet.{u + 1}`, defined as the `nonTransShift`-image of
`V_ (Ordinal.univ.{u, u + 1})`. -/
noncomputable def nonTransZFSetModel : ZFSet.{u + 1} :=
  @ZFSet.image nonTransShift.{u + 1} (Classical.allZFSetDefinable _)
    (ZFSet.vonNeumann Ordinal.univ.{u, u + 1})

/-- Unfolding equation for `nonTransZFSetModel`. -/
theorem nonTransZFSetModel_def :
    nonTransZFSetModel.{u} =
      @ZFSet.image nonTransShift.{u + 1} (Classical.allZFSetDefinable _)
        (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}) := rfl

/-- Membership characterization for `nonTransZFSetModel`. -/
@[simp]
theorem mem_nonTransZFSetModel_iff {z : ZFSet.{u + 1}} :
    z ∈ nonTransZFSetModel.{u} ↔
      ∃ x ∈ ZFSet.vonNeumann Ordinal.univ.{u, u + 1}, nonTransShift x = z := by
  rw [nonTransZFSetModel_def, @ZFSet.mem_image _ (Classical.allZFSetDefinable _)]

/-- `∅` does not belong to `nonTransZFSetModel`. -/
theorem empty_notMem_nonTransZFSetModel : (∅ : ZFSet.{u + 1}) ∉ nonTransZFSetModel.{u} := by
  intro h
  obtain ⟨x, _, hx⟩ := mem_nonTransZFSetModel_iff.mp h
  exact nonTransShift_ne_empty x hx

/-- Canonical `∈`-isomorphism between `(V_ Ordinal.univ, ∈)` and `(nonTransZFSetModel, ∈)`. -/
noncomputable def nonTransZFSetModelRelIso :
    Subrel (· ∈ ·) (· ∈ ZFSet.vonNeumann Ordinal.univ.{u, u + 1}) ≃r
      Subrel (· ∈ ·) (· ∈ nonTransZFSetModel.{u}) where
  toFun x := ⟨nonTransShift x.1, mem_nonTransZFSetModel_iff.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    let h := mem_nonTransZFSetModel_iff.mp y.2
    ⟨h.choose, h.choose_spec.1⟩
  left_inv x := Subtype.ext (nonTransShift_injective
    (mem_nonTransZFSetModel_iff.mp
      (mem_nonTransZFSetModel_iff.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2)
  right_inv y := Subtype.ext (mem_nonTransZFSetModel_iff.mp y.2).choose_spec.2
  map_rel_iff' := nonTransShift_mem_nonTransShift_iff

/-- Canonical `Language.setTheory`-equivalence between
`(ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure` and
`nonTransZFSetModel.{u}.toSubstructure`, lifted via `ZFSet.classSubstructureEquivOfRelIso`. -/
noncomputable def nonTransZFSetModelEquiv :
    (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure ≃[Language.setTheory]
      nonTransZFSetModel.{u}.toSubstructure :=
  ZFSet.classSubstructureEquivOfRelIso nonTransZFSetModelRelIso

/-- `nonTransZFSetModel.{u}.toSubstructure` is a set-sized `∈`-model of all nine axioms of
$\mathrm{ZF}$. -/
theorem isZFModelStructure_nonTransZFSetModel :
    IsZFModelStructure nonTransZFSetModel.{u}.toSubstructure :=
  (FirstOrder.Language.Equiv.isZFModelStructure_iff nonTransZFSetModelEquiv).mp
    isZFModelStructure_vonNeumann_univ

/-- `nonTransZFSetModel.{u}` is not a transitive set (`∅ ∈ {∅} ∈ nonTransZFSetModel`, yet
`∅ ∉ nonTransZFSetModel`). -/
theorem not_isTransitive_nonTransZFSetModel : ¬ nonTransZFSetModel.{u}.IsTransitive := by
  intro htrans
  have h0V : (∅ : ZFSet.{u + 1}) ∈ ZFSet.vonNeumann Ordinal.univ.{u, u + 1} :=
    ZFSet.ulift_empty ▸ ZFSet.ulift_mem_vonNeumann_univ (∅ : ZFSet.{u})
  have hs0 : nonTransShift (∅ : ZFSet.{u + 1}) ∈ nonTransZFSetModel.{u} :=
    mem_nonTransZFSetModel_iff.mpr ⟨∅, h0V, rfl⟩
  exact empty_notMem_nonTransZFSetModel (htrans.mem_trans (empty_mem_nonTransShift ∅) hs0)

/-! ### 3. $\mathrm{ZF}$ models as $Z\Phi$ models and Mostowski collapse -/

/-- Any model of $\mathrm{ZF}$ (`IsZFModelStructure U`) yields a model of $Z\Phi$
(`IsZPhiModel (structMemRel U)`) on the exact same universe and membership relation, with no extra
assumptions. -/
theorem isZPhiModel_of_isZFModelStructure {U : Type w} [Language.setTheory.Structure U]
    (h : IsZFModelStructure U) : IsZPhiModel (structMemRel U) := by
  have hsim_eq : ∀ a b : U, Similar (structMemRel U) a b ↔ a = b :=
    similar_iff_eq_of_extensional (h .zf1Extensionality)
  intro ax
  cases ax with
  | zphi2EmptySet => exact h .zf2EmptySet
  | zphi3Pair =>
      intro x y
      obtain ⟨z, hz⟩ := h .zf3Pair x y
      exact ⟨z, fun t ↦ (hz t).trans (or_congr (hsim_eq t x).symm (hsim_eq t y).symm)⟩
  | zphi4Power => exact h .zf4Power
  | zphi5Union => exact h .zf5Union
  | zphi6Separation =>
      intro k ψ p z
      obtain ⟨x, hx⟩ := h .zf6Separation k ψ.toSetFormula p z
      refine ⟨x, fun y ↦ (hx y).trans (and_congr_right fun _ ↦ ?_)⟩
      exact realize_toSetFormula_formula ψ (Fin.cons y p)
  | zphi7Infinity =>
      obtain ⟨x, ⟨e, he, hex⟩, hstep⟩ := h .zf7Infinity
      refine ⟨x, ⟨e, he, hex⟩, fun y hy ↦ ?_⟩
      obtain ⟨s, hsx, hs⟩ := hstep y hy
      exact ⟨s, hsx, fun t ↦ (hs t).trans (or_congr Iff.rfl (hsim_eq t y).symm)⟩
  | zphi8Replacement =>
      intro k ψ p huniq z
      have huniq' : ∀ x : U, ∃ y : U,
          Formula.Realize ψ.toSetFormula (Fin.cons x (Fin.cons y p)) ∧
          ∀ y' : U, Formula.Realize ψ.toSetFormula (Fin.cons x (Fin.cons y' p)) → y = y' := by
        intro x
        obtain ⟨y, hy, hy'⟩ := huniq x
        refine ⟨y, (realize_toSetFormula_formula ψ _).mpr hy, fun y' hy'f ↦ ?_⟩
        exact (hsim_eq y y').mp (hy' y' ((realize_toSetFormula_formula ψ _).mp hy'f))
      obtain ⟨w, hw⟩ := h .zf8Replacement k ψ.toSetFormula p huniq' z
      refine ⟨w, fun t ↦ (hw t).trans (exists_congr fun s ↦ and_congr_right fun _ ↦ ?_)⟩
      exact realize_toSetFormula_formula ψ (Fin.cons s (Fin.cons t p))
  | zphi9Regularity =>
      intro x ⟨e, he, hnsim⟩
      exact h .zf9Regularity x ⟨e, he, fun hxe ↦ hnsim ((hsim_eq x e).mpr hxe)⟩

/-- `ZFSet.{u}` is a model of $Z\Phi$. -/
theorem isZPhiModel_zfSet : IsZPhiModel (structMemRel ZFSet.{u}) :=
  isZPhiModel_of_isZFModelStructure isZFModelStructure_zfSet

/-- `(V_ Ordinal.univ.{u, u + 1}).toSubstructure` is a set-sized transitive model of $Z\Phi$. -/
theorem isZPhiModel_vonNeumann_univ :
    IsZPhiModel (structMemRel (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure) :=
  isZPhiModel_of_isZFModelStructure isZFModelStructure_vonNeumann_univ

/-- `nonTransZFClass.{u}` models $Z\Phi$ while failing transitivity. -/
theorem isZPhiModel_nonTransZFClass :
    IsZPhiModel (structMemRel (ZFSet.classSubstructure nonTransZFClass.{u})) :=
  isZPhiModel_of_isZFModelStructure isZFModelStructure_nonTransZFClass

/-- `nonTransZFSetModel.{u}.toSubstructure` is a set-sized $\in$-model of $Z\Phi$ while failing
transitivity. -/
theorem isZPhiModel_nonTransZFSetModel :
    IsZPhiModel (structMemRel nonTransZFSetModel.{u}.toSubstructure) :=
  isZPhiModel_of_isZFModelStructure isZFModelStructure_nonTransZFSetModel

/-- Every transitive class $\in$-model of $\mathrm{ZF}$ is a transitive $\in$-model of $Z\Phi$. -/
theorem isTransitiveClass_and_isZPhiModel_of_isZFModelStructure {M : Set ZFSet.{u}}
    (hM : ZFSet.IsTransitiveClass M)
    (h : IsZFModelStructure (ZFSet.classSubstructure M)) :
    ZFSet.IsTransitiveClass M ∧ IsZPhiModel (structMemRel (ZFSet.classSubstructure M)) :=
  ⟨hM, isZPhiModel_of_isZFModelStructure h⟩

/-- Every transitive set $\in$-model of $\mathrm{ZF}$ is a transitive $\in$-model of $Z\Phi$. -/
theorem isTransitive_and_isZPhiModel_of_isZFModelStructure {M : ZFSet.{u}}
    (hM : M.IsTransitive) (h : IsZFModelStructure M.toSubstructure) :
    M.IsTransitive ∧ IsZPhiModel (structMemRel M.toSubstructure) :=
  ⟨hM, isZPhiModel_of_isZFModelStructure h⟩

/-- Any relational isomorphism between `structMemRel U` and `structMemRel V` lifts to a
`Language.setTheory`-equivalence `U ≃[Language.setTheory] V`. -/
noncomputable def setTheoryEquivOfRelIso {U : Type w} {V : Type w'}
    [Language.setTheory.Structure U] [Language.setTheory.Structure V]
    (e : structMemRel U ≃r structMemRel V) : U ≃[Language.setTheory] V where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {n} R xs :=
    match n, R with
    | 2, .mem => by
        have hxs : xs = ![xs 0, xs 1] := by
          ext ⟨i, _⟩
          match i with
          | 0 => rfl
          | 1 => rfl
        have hexs : ⇑e ∘ xs = ![e (xs 0), e (xs 1)] := by
          ext ⟨i, _⟩
          match i with
          | 0 => rfl
          | 1 => rfl
        change Structure.RelMap Language.setTheory.memSymb (⇑e ∘ xs) ↔
          Structure.RelMap Language.setTheory.memSymb xs
        rw [hexs]
        conv_rhs => rw [hxs]
        exact e.map_rel_iff

private def subrelMemToSubstructureEquiv (T : ZFSet.{u}) :
    Subrel (· ∈ ·) (· ∈ T) ≃r structMemRel T.toSubstructure where
  toFun x := ⟨x.1, ZFSet.mem_toSubstructure_iff.mpr x.2⟩
  invFun x := ⟨x.1, ZFSet.mem_toSubstructure_iff.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- **Mostowski collapse metatheorem**: every `u`-small well-founded model `U` of $\mathrm{ZF}$ is
membership-isomorphic to a unique transitive set `T : ZFSet.{u}`, and `T` models both
$\mathrm{ZF}$ and $Z\Phi$. -/
theorem existsUnique_transitive_zf_and_zphi_model_relIso {U : Type v}
    [Language.setTheory.Structure U] [WellFounded (structMemRel U)] [Small.{u} U]
    (h : IsZFModelStructure U) :
    ∃! T : ZFSet.{u}, T.IsTransitive ∧ Nonempty (structMemRel U ≃r Subrel (· ∈ ·) (· ∈ T)) ∧
      IsZFModelStructure T.toSubstructure ∧ IsZPhiModel (structMemRel T.toSubstructure) := by
  have hext : Relation.IsExtensional (structMemRel U) := ⟨h .zf1Extensionality⟩
  let T : ZFSet.{u} := ZFSet.mostowskiCollapseSet.{u, v} (structMemRel U)
  let e : structMemRel U ≃r Subrel (· ∈ ·) (· ∈ T) :=
    ZFSet.mostowskiCollapseRelIso.{u, v} (structMemRel U)
  let eFO : U ≃[Language.setTheory] T.toSubstructure :=
    setTheoryEquivOfRelIso (e.trans (subrelMemToSubstructureEquiv T))
  have hTZF : IsZFModelStructure T.toSubstructure :=
    (FirstOrder.Language.Equiv.isZFModelStructure_iff eFO).mp h
  refine ⟨T, ⟨ZFSet.isTransitive_mostowskiCollapseSet, ⟨e⟩, hTZF,
    isZPhiModel_of_isZFModelStructure hTZF⟩, ?_⟩
  rintro T' ⟨hT', ⟨e'⟩, _, _⟩
  exact (ZFSet.eq_and_set_eq_mostowskiCollapseSet_of_relIso hT' e').1

/-- Specialization to set-sized $\in$-models of $\mathrm{ZF}$ (`M : ZFSet.{u}`): `WellFounded`
and `Small.{u}` hold automatically, yielding a unique transitive collapse `T : ZFSet.{u}`
modeling both $\mathrm{ZF}$ and $Z\Phi$. -/
theorem existsUnique_transitive_zphiModel_of_set_zfModel {M : ZFSet.{u}}
    (hM : IsZFModelStructure M.toSubstructure) :
    ∃! T : ZFSet.{u}, T.IsTransitive ∧ Nonempty (Subrel (· ∈ ·) (· ∈ M) ≃r Subrel (· ∈ ·) (· ∈ T)) ∧
      IsZFModelStructure T.toSubstructure ∧ IsZPhiModel (structMemRel T.toSubstructure) := by
  let wfM : WellFounded (structMemRel M.toSubstructure) :=
    InvImage.wf (fun x : M.toSubstructure ↦ x.1) ZFSet.mem_wf
  let smallM : Small.{u} M.toSubstructure :=
    small_of_injective (β := M)
      (f := fun x : M.toSubstructure ↦ ⟨x.1, ZFSet.mem_toSubstructure_iff.mp x.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
  obtain ⟨T, ⟨hT, ⟨e⟩, hTZF, hTZPhi⟩, huniq⟩ :=
    @existsUnique_transitive_zf_and_zphi_model_relIso.{u, u + 1} M.toSubstructure _ wfM smallM hM
  refine ⟨T, ⟨hT, ⟨(subrelMemToSubstructureEquiv M).trans e⟩, hTZF, hTZPhi⟩, ?_⟩
  rintro T' ⟨hT', ⟨e'⟩, hT'ZF, hT'ZPhi⟩
  exact huniq T' ⟨hT', ⟨(subrelMemToSubstructureEquiv M).symm.trans e'⟩, hT'ZF, hT'ZPhi⟩

/-- Explicit evaluation of the Mostowski collapse of the non-transitive $\mathrm{ZF}$-model
`nonTransZFSetModel.{u}`, recovering `V_ Ordinal.univ.{u, u + 1}`. -/
theorem mostowskiCollapseSet_nonTransZFSetModel :
    ZFSet.mostowskiCollapseSet.{u + 1, u + 2} (Subrel (· ∈ ·) (· ∈ nonTransZFSetModel.{u})) =
      ZFSet.vonNeumann Ordinal.univ.{u, u + 1} :=
  (ZFSet.eq_and_set_eq_mostowskiCollapseSet_of_relIso
    (ZFSet.isTransitive_vonNeumann Ordinal.univ.{u, u + 1}) nonTransZFSetModelRelIso.symm).1.symm

/-! ### 4. Transitive $Z\Phi$ models as $\mathrm{ZF}$ models and semantic translation -/

/-- Canonical `Language.setTheory`-structure induced by an arbitrary binary relation
`memRel : U → U → Prop`. Marked `@[instance_reducible]` rather than a global `instance` to avoid
conflicts with `ZFSet.instStructureSetTheory`. -/
@[instance_reducible]
def structureOfMemRel {U : Type w} (memRel : U → U → Prop) : Language.setTheory.Structure U :=
  { funMap := fun {_} f _ ↦ isEmptyElim f
    RelMap := fun {n} R xs ↦
      match n, R with
      | 2, .mem => memRel (xs 0) (xs 1) }

/-- Unfolding equation for `structureOfMemRel`. -/
theorem structureOfMemRel_def {U : Type w} (memRel : U → U → Prop) :
    structureOfMemRel memRel =
      { funMap := fun {_} f _ ↦ isEmptyElim f
        RelMap := fun {n} R xs ↦
          match n, R with
          | 2, .mem => memRel (xs 0) (xs 1) } :=
  rfl

/-- Evaluation of `RelMap` on `Language.setTheory.memSymb` under `structureOfMemRel`. -/
@[simp]
theorem structureOfMemRel_relMap {U : Type w} (memRel : U → U → Prop) (xs : Fin 2 → U) :
    (structureOfMemRel memRel).RelMap Language.setTheory.memSymb xs = memRel (xs 0) (xs 1) :=
  rfl

/-- Under `structureOfMemRel memRel`, `structMemRel` reduces directly to `memRel`. -/
theorem structMemRel_structureOfMemRel {U : Type w} (memRel : U → U → Prop) (a b : U) :
    @structMemRel U (structureOfMemRel memRel) a b ↔ memRel a b := Iff.rfl

/-- Any extensional `Language.setTheory`-structure satisfying `IsZPhiModel (structMemRel U)`
satisfies all nine proper axioms of $\mathrm{ZF}$ (`IsZFModelStructure U`). -/
theorem isZFModelStructure_of_extensional_of_isZPhiModel_structure {U : Type w}
    [Language.setTheory.Structure U]
    (hext : ∀ x y : U, Similar (structMemRel U) x y → x = y)
    (hzphi : IsZPhiModel (structMemRel U)) : IsZFModelStructure U := by
  have hsim_eq : ∀ a b : U, Similar (structMemRel U) a b ↔ a = b :=
    similar_iff_eq_of_extensional hext
  intro ax
  cases ax with
  | zf1Extensionality => exact hext
  | zf2EmptySet => exact hzphi .zphi2EmptySet
  | zf3Pair =>
      intro x y
      obtain ⟨z, hz⟩ := hzphi .zphi3Pair x y
      exact ⟨z, fun t ↦ (hz t).trans (or_congr (hsim_eq t x) (hsim_eq t y))⟩
  | zf4Power => exact hzphi .zphi4Power
  | zf5Union => exact hzphi .zphi5Union
  | zf6Separation =>
      intro k φ p z
      obtain ⟨x, hx⟩ := hzphi .zphi6Separation k (elimEq φ) p z
      refine ⟨x, fun y ↦ (hx y).trans (and_congr_right fun _ ↦ ?_)⟩
      exact (realize_elimEq_formula_iff_of_extensional hext φ (Fin.cons y p)).symm
  | zf7Infinity =>
      obtain ⟨x, ⟨e, he, hex⟩, hstep⟩ := hzphi .zphi7Infinity
      refine ⟨x, ⟨e, he, hex⟩, fun y hy ↦ ?_⟩
      obtain ⟨s, hsx, hs⟩ := hstep y hy
      exact ⟨s, hsx, fun t ↦ (hs t).trans (or_congr Iff.rfl (hsim_eq t y))⟩
  | zf8Replacement =>
      intro k φ p huniq z
      have huniq' : ∀ x : U, ∃ y : U,
          ZPhiFormula.Realize (structMemRel U) (elimEq φ) (Fin.cons x (Fin.cons y p)) ∧
          ∀ y' : U,
            ZPhiFormula.Realize (structMemRel U) (elimEq φ) (Fin.cons x (Fin.cons y' p)) →
            Similar (structMemRel U) y y' := by
        intro x
        obtain ⟨y, hy, hy'⟩ := huniq x
        refine ⟨y, (realize_elimEq_formula_iff_of_extensional hext φ _).mp hy, fun y' hy'z ↦ ?_⟩
        exact (hsim_eq y y').mpr
          (hy' y' ((realize_elimEq_formula_iff_of_extensional hext φ _).mpr hy'z))
      obtain ⟨w, hw⟩ := hzphi .zphi8Replacement k (elimEq φ) p huniq' z
      refine ⟨w, fun t ↦ (hw t).trans (exists_congr fun s ↦ and_congr_right fun _ ↦ ?_)⟩
      exact (realize_elimEq_formula_iff_of_extensional hext φ (Fin.cons s (Fin.cons t p))).symm
  | zf9Regularity =>
      intro x ⟨e, he, hne⟩
      exact hzphi .zphi9Regularity x ⟨e, he, fun hsim ↦ hne ((hsim_eq x e).mp hsim)⟩

/-- General metatheorem: any extensional model `(U, memRel)` of $Z\Phi$, equipped with
`structureOfMemRel memRel`, is a model of full $\mathrm{ZF}$. -/
theorem isZFModelStructure_of_extensional_of_isZPhiModel {U : Type w} {memRel : U → U → Prop}
    (hext : ∀ x y : U, Similar memRel x y → x = y) (hzphi : IsZPhiModel memRel) :
    @IsZFModelStructure U (structureOfMemRel memRel) :=
  @isZFModelStructure_of_extensional_of_isZPhiModel_structure U (structureOfMemRel memRel)
    hext hzphi

/-- Every transitive class $\in$-model of $Z\Phi$ is a model of full $\mathrm{ZF}$. -/
theorem isZFModelStructure_of_isTransitiveClass_of_isZPhiModel {M : Set ZFSet.{u}}
    (htrans : ZFSet.IsTransitiveClass M)
    (hzphi : IsZPhiModel (structMemRel (ZFSet.classSubstructure M))) :
    IsZFModelStructure (ZFSet.classSubstructure M) :=
  isZFModelStructure_of_extensional_of_isZPhiModel_structure
    (satisfiesZFAxiom_extensionality_of_isTransitiveClass htrans) hzphi

/-- Every transitive set $\in$-model of $Z\Phi$ is a model of full $\mathrm{ZF}$. -/
theorem isZFModelStructure_of_isTransitive_of_isZPhiModel {M : ZFSet.{u}}
    (htrans : M.IsTransitive) (hzphi : IsZPhiModel (structMemRel M.toSubstructure)) :
    IsZFModelStructure M.toSubstructure :=
  isZFModelStructure_of_isTransitiveClass_of_isZPhiModel htrans.isTransitiveClass hzphi

/-- On any transitive class `M : Set ZFSet.{u}`, modeling $\mathrm{ZF}$ and modeling $Z\Phi$ are
equivalent. -/
theorem isZFModelStructure_iff_isZPhiModel_of_isTransitiveClass {M : Set ZFSet.{u}}
    (htrans : ZFSet.IsTransitiveClass M) :
    IsZFModelStructure (ZFSet.classSubstructure M) ↔
      IsZPhiModel (structMemRel (ZFSet.classSubstructure M)) :=
  ⟨isZPhiModel_of_isZFModelStructure, isZFModelStructure_of_isTransitiveClass_of_isZPhiModel htrans⟩

/-- On any transitive set `M : ZFSet.{u}`, modeling $\mathrm{ZF}$ and modeling $Z\Phi$ are
equivalent. -/
theorem isZFModelStructure_iff_isZPhiModel_of_isTransitive {M : ZFSet.{u}}
    (htrans : M.IsTransitive) :
    IsZFModelStructure M.toSubstructure ↔ IsZPhiModel (structMemRel M.toSubstructure) :=
  isZFModelStructure_iff_isZPhiModel_of_isTransitiveClass htrans.isTransitiveClass

/-- Closed-sentence semantic translation: in the `∈`-substructure of any transitive class `M`,
every `Language.setTheory.Sentence` (possibly containing equations) is semantically equivalent to
its equation-free $Z\Phi$-sentence `elimEq σ`. -/
theorem realize_sentence_iff_elimEq_of_isTransitiveClass {M : Set ZFSet.{u}}
    (htrans : ZFSet.IsTransitiveClass M) (σ : Language.setTheory.Sentence) :
    (ZFSet.classSubstructure M ⊨ σ) ↔
      ZPhiSentence.Realize (structMemRel (ZFSet.classSubstructure M)) (elimEq σ) := by
  have h := realize_elimEq_iff_of_extensional
    (satisfiesZFAxiom_extensionality_of_isTransitiveClass htrans) σ default default
  rw [Sentence.Realize, ZPhiSentence.realize_def, ZPhiFormula.realize_def,
    Unique.eq_default (Empty.elim : Empty → ZFSet.classSubstructure M)]
  exact h

/-- Closed-sentence semantic translation on the `∈`-substructure of a transitive set `M`. -/
theorem realize_sentence_iff_elimEq_of_isTransitive {M : ZFSet.{u}} (htrans : M.IsTransitive)
    (σ : Language.setTheory.Sentence) :
    (M.toSubstructure ⊨ σ) ↔
      ZPhiSentence.Realize (structMemRel M.toSubstructure) (elimEq σ) :=
  realize_sentence_iff_elimEq_of_isTransitiveClass htrans.isTransitiveClass σ

/-- Combined translation metatheorem: any transitive class $\in$-model of $Z\Phi$ models full
$\mathrm{ZF}$ and evaluates every `Language.setTheory.Sentence` equivalently to its equation-free
translation `elimEq σ`. -/
theorem isZFModelStructure_and_realize_sentence_iff_elimEq_of_isTransitiveClass
    {M : Set ZFSet.{u}} (htrans : ZFSet.IsTransitiveClass M)
    (hzphi : IsZPhiModel (structMemRel (ZFSet.classSubstructure M))) :
    IsZFModelStructure (ZFSet.classSubstructure M) ∧
      ∀ σ : Language.setTheory.Sentence,
        (ZFSet.classSubstructure M ⊨ σ) ↔
          ZPhiSentence.Realize (structMemRel (ZFSet.classSubstructure M)) (elimEq σ) :=
  ⟨isZFModelStructure_of_isTransitiveClass_of_isZPhiModel htrans hzphi,
    fun σ ↦ realize_sentence_iff_elimEq_of_isTransitiveClass htrans σ⟩

/-! ### 5. Differential equation $\frac{dy}{dx} = y$ without equations -/

/-- Set-theoretic encoding of `ℝ` into `ZFSet.{0}` via lower rational Dedekind cuts encoded in
`ZFSet.omega.{0}`. -/
noncomputable def realToZFSet (r : ℝ) : ZFSet.{0} :=
  ZFSet.omega.{0}.sep fun z ↦
    ∃ q : ℚ, (q : ℝ) < r ∧ z = (Encodable.encode q : Ordinal.{0}).toZFSet

/-- Unfolding equation for `realToZFSet`. -/
theorem realToZFSet_def (r : ℝ) :
    realToZFSet r = ZFSet.omega.{0}.sep fun z ↦
      ∃ q : ℚ, (q : ℝ) < r ∧ z = (Encodable.encode q : Ordinal.{0}).toZFSet := rfl

/-- Membership characterization for `realToZFSet r`. -/
@[simp]
theorem mem_realToZFSet_iff {r : ℝ} {z : ZFSet.{0}} :
    z ∈ realToZFSet r ↔ ∃ q : ℚ, (q : ℝ) < r ∧ z = (Encodable.encode q : Ordinal.{0}).toZFSet := by
  rw [realToZFSet_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨q, hqr, hzq⟩ ↦ ⟨?_, q, hqr, hzq⟩⟩
  exact hzq ▸ ZFSet.mem_omega_iff.mpr ⟨Encodable.encode q, rfl⟩

/-- The rational Dedekind-cut encoding `realToZFSet : ℝ → ZFSet.{0}` is injective. -/
theorem realToZFSet_injective : Function.Injective realToZFSet := by
  intro r₁ r₂ h
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨q, hr₂q, hqr₁⟩ := exists_rat_btwn hlt
    have hz : (Encodable.encode q : Ordinal.{0}).toZFSet ∈ realToZFSet r₂ :=
      h ▸ mem_realToZFSet_iff.mpr ⟨q, hqr₁, rfl⟩
    obtain ⟨q', hq'r₂, hqq'⟩ := mem_realToZFSet_iff.mp hz
    have hq_eq : q = q' :=
      Encodable.encode_injective (Nat.cast_injective (Ordinal.toZFSet_injective hqq'))
    exact not_lt_of_gt hr₂q (hq_eq ▸ hq'r₂)
  · obtain ⟨q, hr₁q, hqr₂⟩ := exists_rat_btwn hlt
    have hz : (Encodable.encode q : Ordinal.{0}).toZFSet ∈ realToZFSet r₁ :=
      h.symm ▸ mem_realToZFSet_iff.mpr ⟨q, hqr₂, rfl⟩
    obtain ⟨q', hq'r₁, hqq'⟩ := mem_realToZFSet_iff.mp hz
    have hq_eq : q = q' :=
      Encodable.encode_injective (Nat.cast_injective (Ordinal.toZFSet_injective hqq'))
    exact not_lt_of_gt hr₁q (hq_eq ▸ hq'r₁)

/-- Equality of Dedekind-cut encodings reduces to equality in `ℝ`. -/
@[simp]
theorem realToZFSet_inj {r₁ r₂ : ℝ} : realToZFSet r₁ = realToZFSet r₂ ↔ r₁ = r₂ :=
  realToZFSet_injective.eq_iff

/-- Every encoded real number `realToZFSet r` lies in `ZFSet.omega.{0}.powerset`. -/
theorem realToZFSet_mem_powerset_omega (r : ℝ) : realToZFSet r ∈ ZFSet.omega.{0}.powerset :=
  ZFSet.mem_powerset.mpr ZFSet.sep_subset

/-- Kuratowski ordered-pair graph of a real function `f : ℝ → ℝ` inside `ZFSet.{0}`. -/
noncomputable def realFunGraph (f : ℝ → ℝ) : ZFSet.{0} :=
  ZFSet.range fun x : ℝ ↦ ZFSet.pair (realToZFSet x) (realToZFSet (f x))

/-- Unfolding equation for `realFunGraph`. -/
theorem realFunGraph_def (f : ℝ → ℝ) :
    realFunGraph f = ZFSet.range fun x : ℝ ↦ ZFSet.pair (realToZFSet x) (realToZFSet (f x)) := rfl

/-- Membership characterization for `realFunGraph f`. -/
@[simp]
theorem mem_realFunGraph_iff {f : ℝ → ℝ} {t : ZFSet.{0}} :
    t ∈ realFunGraph f ↔ ∃ x : ℝ, ZFSet.pair (realToZFSet x) (realToZFSet (f x)) = t :=
  ZFSet.mem_range

/-- Functions `ℝ → ℝ` are uniquely determined by their Kuratowski graphs `realFunGraph f`. -/
theorem realFunGraph_injective : Function.Injective realFunGraph := by
  intro f g h
  funext x
  have hmem : ZFSet.pair (realToZFSet x) (realToZFSet (f x)) ∈ realFunGraph g :=
    h ▸ mem_realFunGraph_iff.mpr ⟨x, rfl⟩
  obtain ⟨x', hx'⟩ := mem_realFunGraph_iff.mp hmem
  obtain ⟨hx_eq, hfx_eq⟩ := ZFSet.pair_inj.mp hx'
  have hx'x : x' = x := realToZFSet_injective hx_eq
  exact (realToZFSet_injective hfx_eq).symm.trans (hx'x ▸ rfl)

/-- Equality of Kuratowski graphs reduces to function equality on `ℝ → ℝ`. -/
@[simp]
theorem realFunGraph_inj {f g : ℝ → ℝ} : realFunGraph f = realFunGraph g ↔ f = g :=
  realFunGraph_injective.eq_iff

/-- Universe-lifted Kuratowski graph of `f : ℝ → ℝ` in `ZFSet.{1}`. -/
noncomputable def realFunGraphLift (f : ℝ → ℝ) : ZFSet.{1} := ZFSet.ulift.{0} (realFunGraph f)

/-- Unfolding equation for `realFunGraphLift`. -/
theorem realFunGraphLift_def (f : ℝ → ℝ) :
    realFunGraphLift f = ZFSet.ulift.{0} (realFunGraph f) := rfl

/-- The lifted Kuratowski graph encoding `realFunGraphLift : (ℝ → ℝ) → ZFSet.{1}` is injective. -/
theorem realFunGraphLift_injective : Function.Injective realFunGraphLift :=
  ZFSet.ulift_injective.comp realFunGraph_injective

/-- Equality of lifted Kuratowski graphs reduces to function equality on `ℝ → ℝ`. -/
@[simp]
theorem realFunGraphLift_inj {f g : ℝ → ℝ} :
    realFunGraphLift f = realFunGraphLift g ↔ f = g :=
  realFunGraphLift_injective.eq_iff

/-- Every lifted function graph `realFunGraphLift f` lies in the set-sized transitive model
`ZFSet.vonNeumann Ordinal.univ.{0, 1}`. -/
theorem realFunGraphLift_mem_vonNeumann_univ (f : ℝ → ℝ) :
    realFunGraphLift f ∈ ZFSet.vonNeumann Ordinal.univ.{0, 1} :=
  ZFSet.ulift_mem_vonNeumann_univ (realFunGraph f)

/-- Genuine set-theoretic derivative graph $\frac{dy}{dx}$ of `y : ℝ → ℝ` inside `ZFSet.{0}`,
consisting of all Kuratowski ordered pairs `(realToZFSet x, realToZFSet d)` where `HasDerivAt y d x`
holds (without totalized junk values at points of non-differentiability). -/
noncomputable def realDerivGraph (y : ℝ → ℝ) : ZFSet.{0} :=
  (ZFSet.omega.{0}.powerset.prod ZFSet.omega.{0}.powerset).sep fun p ↦
    ∃ x d : ℝ, HasDerivAt y d x ∧ ZFSet.pair (realToZFSet x) (realToZFSet d) = p

/-- Unfolding equation for `realDerivGraph`. -/
theorem realDerivGraph_def (y : ℝ → ℝ) :
    realDerivGraph y =
      (ZFSet.omega.{0}.powerset.prod ZFSet.omega.{0}.powerset).sep fun p ↦
        ∃ x d : ℝ, HasDerivAt y d x ∧ ZFSet.pair (realToZFSet x) (realToZFSet d) = p :=
  rfl

/-- Membership characterization for `realDerivGraph y`. -/
@[simp, grind =]
theorem mem_realDerivGraph_iff {y : ℝ → ℝ} {t : ZFSet.{0}} :
    t ∈ realDerivGraph y ↔
      ∃ x d : ℝ, HasDerivAt y d x ∧ ZFSet.pair (realToZFSet x) (realToZFSet d) = t := by
  rw [realDerivGraph_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨x, d, hd, hpair⟩ ↦ ⟨?_, x, d, hd, hpair⟩⟩
  rw [← hpair]
  exact ZFSet.pair_mem_prod.mpr
    ⟨realToZFSet_mem_powerset_omega x, realToZFSet_mem_powerset_omega d⟩

/-- Universe-lifted set-theoretic derivative graph $\frac{dy}{dx}$ of `y : ℝ → ℝ` in `ZFSet.{1}`.
-/
noncomputable def realDerivGraphLift (y : ℝ → ℝ) : ZFSet.{1} :=
  ZFSet.ulift.{0} (realDerivGraph y)

/-- Unfolding equation for `realDerivGraphLift`. -/
theorem realDerivGraphLift_def (y : ℝ → ℝ) :
    realDerivGraphLift y = ZFSet.ulift.{0} (realDerivGraph y) := rfl

/-- Every lifted derivative graph `realDerivGraphLift y` lies in the set-sized transitive model
`ZFSet.vonNeumann Ordinal.univ.{0, 1}`. -/
theorem realDerivGraphLift_mem_vonNeumann_univ (y : ℝ → ℝ) :
    realDerivGraphLift y ∈ ZFSet.vonNeumann Ordinal.univ.{0, 1} :=
  ZFSet.ulift_mem_vonNeumann_univ (realDerivGraph y)

/-- For any differentiable real function `y : ℝ → ℝ`, the set-theoretic derivative graph
`realDerivGraph y` coincides with the Kuratowski function graph `realFunGraph (deriv y)`. -/
theorem realDerivGraph_eq_realFunGraph_deriv {y : ℝ → ℝ} (hy : Differentiable ℝ y) :
    realDerivGraph y = realFunGraph (deriv y) := by
  ext t
  rw [mem_realDerivGraph_iff, mem_realFunGraph_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨x, deriv y x, (hy x).hasDerivAt, hx⟩⟩
  rintro ⟨x, d, hd, hpair⟩
  refine ⟨x, ?_⟩
  rw [hd.deriv]
  exact hpair

/-- Universe-lifted coincidence between `realDerivGraphLift y` and `realFunGraphLift (deriv y)`
for any differentiable `y : ℝ → ℝ`. -/
theorem realDerivGraphLift_eq_realFunGraphLift_deriv {y : ℝ → ℝ} (hy : Differentiable ℝ y) :
    realDerivGraphLift y = realFunGraphLift (deriv y) := by
  rw [realDerivGraphLift_def, realFunGraphLift_def, realDerivGraph_eq_realFunGraph_deriv hy]

/-- Unconditional derivative-graph characterization: for any `y : ℝ → ℝ` (with zero a priori
differentiability hypothesis), `HasDerivAt y (y x) x` holds at every `x : ℝ` iff
`realDerivGraph y = realFunGraph y`. -/
theorem hasDerivAt_self_iff_realDerivGraph_eq {y : ℝ → ℝ} :
    (∀ x : ℝ, HasDerivAt y (y x) x) ↔ realDerivGraph y = realFunGraph y := by
  rw [ZFSet.ext_iff]
  refine ⟨fun h t ↦ ?_, fun h x ↦ ?_⟩
  · rw [mem_realDerivGraph_iff, mem_realFunGraph_iff]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨x, y x, h x, hx⟩⟩
    rintro ⟨x, d, hd, hpair⟩
    have hdy : d = y x := hd.deriv.symm.trans (h x).deriv
    rw [hdy] at hpair
    exact ⟨x, hpair⟩
  · have hmem : ZFSet.pair (realToZFSet x) (realToZFSet (y x)) ∈ realDerivGraph y :=
      (h _).mpr (mem_realFunGraph_iff.mpr ⟨x, rfl⟩)
    obtain ⟨x', d, hd, hpair⟩ := mem_realDerivGraph_iff.mp hmem
    obtain ⟨hx', hd'⟩ := ZFSet.pair_inj.mp hpair
    have hxx' : x' = x := realToZFSet_injective hx'
    have hdy : d = y x := realToZFSet_injective hd'
    rw [hxx', hdy] at hd
    exact hd

/-- Unconditional equation-free membership characterization of `HasDerivAt y (y x) x` for any
`y : ℝ → ℝ`: `∀ x, HasDerivAt y (y x) x` holds iff
`∀ t, t ∈ realDerivGraph y ↔ t ∈ realFunGraph y`. -/
theorem hasDerivAt_self_iff_forall_mem_realDerivGraph {y : ℝ → ℝ} :
    (∀ x : ℝ, HasDerivAt y (y x) x) ↔
      ∀ t : ZFSet.{0}, t ∈ realDerivGraph y ↔ t ∈ realFunGraph y :=
  hasDerivAt_self_iff_realDerivGraph_eq.trans ZFSet.ext_iff

/-- Unconditional model-theoretic characterization in any transitive $\in$-model
`M : Set ZFSet.{1}` of $Z\Phi$ containing `realDerivGraphLift y` and `realFunGraphLift y`:
`∀ x, HasDerivAt y (y x) x` holds iff `zphiSimilar` holds on
`![realDerivGraphLift y, realFunGraphLift y]`. -/
theorem hasDerivAt_self_iff_similar_in_transitive_zphiModel {M : Set ZFSet.{1}}
    (htrans : ZFSet.IsTransitiveClass M)
    (hzphi : IsZPhiModel (structMemRel (ZFSet.classSubstructure M)))
    {y : ℝ → ℝ} (hdyM : realDerivGraphLift y ∈ M) (hyM : realFunGraphLift y ∈ M) :
    (∀ x : ℝ, HasDerivAt y (y x) x) ↔
      ZPhiFormula.Realize (structMemRel (ZFSet.classSubstructure M))
        (zphiSimilar (.inl 0) (.inl 1))
        ![⟨realDerivGraphLift y, hdyM⟩, ⟨realFunGraphLift y, hyM⟩] := by
  have hext : SatisfiesZFAxiom (ZFSet.classSubstructure M) .zf1Extensionality :=
    (isZFModelStructure_of_isTransitiveClass_of_isZPhiModel htrans hzphi) .zf1Extensionality
  have hsub_iff :
      (⟨realDerivGraphLift y, hdyM⟩ : ZFSet.classSubstructure M) =
        ⟨realFunGraphLift y, hyM⟩ ↔ realDerivGraph y = realFunGraph y := by
    simp only [Subtype.ext_iff, realDerivGraphLift_def, realFunGraphLift_def, ZFSet.ulift_inj]
  have hsim_iff :
      Similar (structMemRel (ZFSet.classSubstructure M))
          ⟨realDerivGraphLift y, hdyM⟩ ⟨realFunGraphLift y, hyM⟩ ↔
        (⟨realDerivGraphLift y, hdyM⟩ : ZFSet.classSubstructure M) =
          ⟨realFunGraphLift y, hyM⟩ :=
    similar_iff_eq_of_extensional hext _ _
  have hreal_iff :
      ZPhiFormula.Realize (structMemRel (ZFSet.classSubstructure M))
          (zphiSimilar (.inl 0) (.inl 1))
          ![⟨realDerivGraphLift y, hdyM⟩, ⟨realFunGraphLift y, hyM⟩] ↔
        Similar (structMemRel (ZFSet.classSubstructure M))
          ⟨realDerivGraphLift y, hdyM⟩ ⟨realFunGraphLift y, hyM⟩ := by
    rw [ZPhiFormula.realize_def, realize_zphiSimilar]
    rfl
  exact hasDerivAt_self_iff_realDerivGraph_eq.trans
    (hsub_iff.symm.trans (hsim_iff.symm.trans hreal_iff.symm))

/-- Unconditional specialization to the canonical set-sized transitive $Z\Phi$-model
`ZFSet.vonNeumann Ordinal.univ.{0, 1}`, requiring zero extra containment or differentiability
hypotheses. -/
theorem hasDerivAt_self_iff_similar_in_vonNeumann_univ {y : ℝ → ℝ} :
    (∀ x : ℝ, HasDerivAt y (y x) x) ↔
      ZPhiFormula.Realize
        (structMemRel (ZFSet.vonNeumann Ordinal.univ.{0, 1}).toSubstructure)
        (zphiSimilar (.inl 0) (.inl 1))
        ![⟨realDerivGraphLift y, realDerivGraphLift_mem_vonNeumann_univ _⟩,
          ⟨realFunGraphLift y, realFunGraphLift_mem_vonNeumann_univ _⟩] :=
  hasDerivAt_self_iff_similar_in_transitive_zphiModel
    (ZFSet.instIsTransitiveClassVonNeumann Ordinal.univ.{0, 1})
    isZPhiModel_vonNeumann_univ _ _

/-- Equivalence between the differential equation `deriv y = y` and its equation-free membership
form `∀ t, t ∈ realDerivGraph y ↔ t ∈ realFunGraph y` for any differentiable real function
`y : ℝ → ℝ`. -/
theorem deriv_eq_self_iff_forall_mem_realDerivGraph {y : ℝ → ℝ} (hy : Differentiable ℝ y) :
    deriv y = y ↔ ∀ t : ZFSet.{0}, t ∈ realDerivGraph y ↔ t ∈ realFunGraph y := by
  rw [realDerivGraph_eq_realFunGraph_deriv hy, ← ZFSet.ext_iff, realFunGraph_inj]

/-- For any differentiable real function `y : ℝ → ℝ`, in any transitive $\in$-model
`M : Set ZFSet.{1}` of $Z\Phi$ containing `realDerivGraphLift y` and `realFunGraphLift y`,
`deriv y = y` holds iff the equation-free similarity formula `zphiSimilar` holds on
`![realDerivGraphLift y, realFunGraphLift y]`. -/
theorem deriv_eq_self_iff_similar_in_transitive_zphiModel {M : Set ZFSet.{1}}
    (htrans : ZFSet.IsTransitiveClass M)
    (hzphi : IsZPhiModel (structMemRel (ZFSet.classSubstructure M)))
    {y : ℝ → ℝ} (hy : Differentiable ℝ y)
    (hdyM : realDerivGraphLift y ∈ M) (hyM : realFunGraphLift y ∈ M) :
    deriv y = y ↔
      ZPhiFormula.Realize (structMemRel (ZFSet.classSubstructure M))
        (zphiSimilar (.inl 0) (.inl 1))
        ![⟨realDerivGraphLift y, hdyM⟩, ⟨realFunGraphLift y, hyM⟩] := by
  have hderiv_iff : deriv y = y ↔ ∀ x : ℝ, HasDerivAt y (y x) x := by
    refine ⟨fun h x ↦ ?_, fun h ↦ funext fun x ↦ (h x).deriv⟩
    have hd : HasDerivAt y (deriv y x) x := (hy x).hasDerivAt
    rwa [h] at hd
  exact hderiv_iff.trans
    (hasDerivAt_self_iff_similar_in_transitive_zphiModel htrans hzphi hdyM hyM)

/-- Specialization for differentiable `y : ℝ → ℝ` to the canonical set-sized transitive
$Z\Phi$-model `ZFSet.vonNeumann Ordinal.univ.{0, 1}`, requiring zero extra containment hypotheses.
-/
theorem deriv_eq_self_iff_similar_in_vonNeumann_univ {y : ℝ → ℝ} (hy : Differentiable ℝ y) :
    deriv y = y ↔
      ZPhiFormula.Realize
        (structMemRel (ZFSet.vonNeumann Ordinal.univ.{0, 1}).toSubstructure)
        (zphiSimilar (.inl 0) (.inl 1))
        ![⟨realDerivGraphLift y, realDerivGraphLift_mem_vonNeumann_univ _⟩,
          ⟨realFunGraphLift y, realFunGraphLift_mem_vonNeumann_univ _⟩] :=
  deriv_eq_self_iff_similar_in_transitive_zphiModel
    (ZFSet.instIsTransitiveClassVonNeumann Ordinal.univ.{0, 1})
    isZPhiModel_vonNeumann_univ hy _ _

/-- Positive non-vacuity witness (unconditional `HasDerivAt` form): `Real.exp` satisfies
`HasDerivAt Real.exp (Real.exp x) x` everywhere and the equation-free membership formulation on
`realDerivGraph`. -/
theorem hasDerivAt_exp_and_realDerivGraph_similar :
    (∀ x : ℝ, HasDerivAt Real.exp (Real.exp x) x) ∧
      (∀ t : ZFSet.{0}, t ∈ realDerivGraph Real.exp ↔ t ∈ realFunGraph Real.exp) :=
  ⟨Real.hasDerivAt_exp,
    hasDerivAt_self_iff_forall_mem_realDerivGraph.mp Real.hasDerivAt_exp⟩

/-- Positive non-vacuity witness (`Differentiable` / `deriv` form): `Real.exp` is differentiable
and satisfies the equation-free membership formulation of `dy/dx = y`. -/
theorem differentiable_exp_and_realDerivGraph_similar :
    Differentiable ℝ Real.exp ∧
      (∀ t : ZFSet.{0}, t ∈ realDerivGraph Real.exp ↔ t ∈ realFunGraph Real.exp) :=
  ⟨Real.differentiable_exp,
    (deriv_eq_self_iff_forall_mem_realDerivGraph Real.differentiable_exp).mp Real.deriv_exp⟩

/-- Positive non-vacuity witness inside `ZFSet.vonNeumann Ordinal.univ.{0, 1}` via `zphiSimilar`.
-/
theorem differentiable_exp_and_zphiSimilar_vonNeumann_univ :
    Differentiable ℝ Real.exp ∧
      ZPhiFormula.Realize
        (structMemRel (ZFSet.vonNeumann Ordinal.univ.{0, 1}).toSubstructure)
        (zphiSimilar (.inl 0) (.inl 1))
        ![⟨realDerivGraphLift Real.exp, realDerivGraphLift_mem_vonNeumann_univ _⟩,
          ⟨realFunGraphLift Real.exp, realFunGraphLift_mem_vonNeumann_univ _⟩] :=
  ⟨Real.differentiable_exp,
    (deriv_eq_self_iff_similar_in_vonNeumann_univ Real.differentiable_exp).mp Real.deriv_exp⟩

/-- Negative sharpness witness: `y x = Real.exp (2 * x)` is differentiable and fails the
equation-free membership formulation of `dy/dx = y`. -/
theorem differentiable_exp_two_mul_and_not_realDerivGraph_similar :
    let y : ℝ → ℝ := fun x ↦ Real.exp (2 * x)
    Differentiable ℝ y ∧
      ¬ (∀ t : ZFSet.{0}, t ∈ realDerivGraph y ↔ t ∈ realFunGraph y) := by
  intro y
  have hy : Differentiable ℝ y := ((differentiable_const (2 : ℝ)).mul differentiable_id).exp
  refine ⟨hy, fun hsim ↦ ?_⟩
  have hdeq : deriv y = y := (deriv_eq_self_iff_forall_mem_realDerivGraph hy).mpr hsim
  have hderiv0 : deriv y 0 = 2 := by
    have hd : HasDerivAt y (Real.exp (2 * 0) * (2 * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
    simpa [mul_zero, Real.exp_zero] using hd.deriv
  have hy0 : y 0 = 1 := by simp [y]
  have h21 : (2 : ℝ) = 1 := hderiv0.symm.trans ((congrFun hdeq 0).trans hy0)
  norm_num at h21

/-- Negative sharpness witness inside `ZFSet.vonNeumann Ordinal.univ.{0, 1}` via `zphiSimilar`. -/
theorem differentiable_exp_two_mul_and_not_zphiSimilar_vonNeumann_univ :
    let y : ℝ → ℝ := fun x ↦ Real.exp (2 * x)
    Differentiable ℝ y ∧
      ¬ ZPhiFormula.Realize
          (structMemRel (ZFSet.vonNeumann Ordinal.univ.{0, 1}).toSubstructure)
          (zphiSimilar (.inl 0) (.inl 1))
          ![⟨realDerivGraphLift y, realDerivGraphLift_mem_vonNeumann_univ _⟩,
            ⟨realFunGraphLift y, realFunGraphLift_mem_vonNeumann_univ _⟩] := by
  intro y
  have hy : Differentiable ℝ y := ((differentiable_const (2 : ℝ)).mul differentiable_id).exp
  refine ⟨hy, fun hsim ↦ ?_⟩
  have hdeq : deriv y = y := (deriv_eq_self_iff_similar_in_vonNeumann_univ hy).mpr hsim
  have hderiv0 : deriv y 0 = 2 := by
    have hd : HasDerivAt y (Real.exp (2 * 0) * (2 * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
    simpa [mul_zero, Real.exp_zero] using hd.deriv
  have hy0 : y 0 = 1 := by simp [y]
  have h21 : (2 : ℝ) = 1 := hderiv0.symm.trans ((congrFun hdeq 0).trans hy0)
  norm_num at h21

/-- Piecewise function `piecewiseZeroExp x = if x ≤ 0 then 0 else Real.exp x`, witnessing
sharpness of `hy : Differentiable ℝ y` in `deriv_eq_self_iff_forall_mem_realDerivGraph` against
Mathlib's junk-`0` totalization of `deriv` at points of non-differentiability. -/
noncomputable def piecewiseZeroExp (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp x

/-- Unfolding equation for `piecewiseZeroExp`. -/
theorem piecewiseZeroExp_def (x : ℝ) :
    piecewiseZeroExp x = if x ≤ 0 then 0 else Real.exp x := rfl

/-- `piecewiseZeroExp` is discontinuous and therefore not differentiable at `0`. -/
theorem not_differentiableAt_piecewiseZeroExp_zero :
    ¬ DifferentiableAt ℝ piecewiseZeroExp 0 := by
  intro hd
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hd.continuousAt (1 / 2) (by norm_num)
  have hx_pos : 0 < δ / 2 := half_pos hδ
  have hdist_x : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact half_lt_self hδ
  have hlt : dist (piecewiseZeroExp (δ / 2)) (piecewiseZeroExp 0) < 1 / 2 := hball hdist_x
  have hf_half : piecewiseZeroExp (δ / 2) = Real.exp (δ / 2) := by
    simp [piecewiseZeroExp, not_le_of_gt hx_pos]
  have hf_zero : piecewiseZeroExp 0 = 0 := by simp [piecewiseZeroExp]
  rw [hf_half, hf_zero, Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt
  have hgt_one : (1 : ℝ) < Real.exp (δ / 2) := Real.one_lt_exp_iff.mpr hx_pos
  exact not_lt_of_gt (lt_trans (by norm_num : (1 / 2 : ℝ) < 1) hgt_one) hlt

/-- Because Mathlib totalizes `deriv f 0 = 0` when `f` is not differentiable at `0`,
`piecewiseZeroExp` spuriously satisfies `deriv piecewiseZeroExp = piecewiseZeroExp`. -/
theorem deriv_piecewiseZeroExp_eq_self : deriv piecewiseZeroExp = piecewiseZeroExp := by
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (Set.Iio (0 : ℝ)).EqOn piecewiseZeroExp (fun _ ↦ 0) :=
      fun z hz ↦ by simp [piecewiseZeroExp, le_of_lt hz]
    simpa [piecewiseZeroExp, le_of_lt hx] using heq.deriv isOpen_Iio hx
  · simp [piecewiseZeroExp,
      deriv_zero_of_not_differentiableAt not_differentiableAt_piecewiseZeroExp_zero]
  · have heq : (Set.Ioi (0 : ℝ)).EqOn piecewiseZeroExp Real.exp :=
      fun z hz ↦ by simp [piecewiseZeroExp, not_le_of_gt hz]
    simpa [piecewiseZeroExp, not_le_of_gt hx, Real.deriv_exp] using heq.deriv isOpen_Ioi hx

/-- Sharpness of `hy : Differentiable ℝ y` in `deriv_eq_self_iff_forall_mem_realDerivGraph` and
`deriv_eq_self_iff_similar_in_vonNeumann_univ`: `deriv piecewiseZeroExp = piecewiseZeroExp` holds
by totalization, yet `realDerivGraph piecewiseZeroExp` lacks any pair over `0`, refuting both
membership equivalence with `realFunGraph piecewiseZeroExp` and `zphiSimilar` in
`ZFSet.vonNeumann Ordinal.univ.{0, 1}`. -/
theorem deriv_piecewiseZeroExp_eq_self_and_not_realDerivGraph_similar :
    deriv piecewiseZeroExp = piecewiseZeroExp ∧
      ¬ Differentiable ℝ piecewiseZeroExp ∧
      ¬ (∀ t : ZFSet.{0},
          t ∈ realDerivGraph piecewiseZeroExp ↔ t ∈ realFunGraph piecewiseZeroExp) ∧
      ¬ ZPhiFormula.Realize
          (structMemRel (ZFSet.vonNeumann Ordinal.univ.{0, 1}).toSubstructure)
          (zphiSimilar (.inl 0) (.inl 1))
          ![⟨realDerivGraphLift piecewiseZeroExp, realDerivGraphLift_mem_vonNeumann_univ _⟩,
            ⟨realFunGraphLift piecewiseZeroExp, realFunGraphLift_mem_vonNeumann_univ _⟩] := by
  refine ⟨deriv_piecewiseZeroExp_eq_self,
    fun h ↦ not_differentiableAt_piecewiseZeroExp_zero (h 0),
    fun h ↦ not_differentiableAt_piecewiseZeroExp_zero
      (hasDerivAt_self_iff_forall_mem_realDerivGraph.mpr h 0).differentiableAt,
    fun h ↦ not_differentiableAt_piecewiseZeroExp_zero
      (hasDerivAt_self_iff_similar_in_vonNeumann_univ.mpr h 0).differentiableAt⟩

end Papers.arxiv_2410_19976
