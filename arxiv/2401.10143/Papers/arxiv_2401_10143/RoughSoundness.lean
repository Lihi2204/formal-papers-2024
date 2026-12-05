module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RoughCalculus

/-!
# Soundness of $\mathbf{R.L}\rho$ over Compatible Rough Formal Contexts

Semantic soundness of every interdefinability rule (`swSf`, `swSfi`, `swSdf`, `swSdfi`, `swES`,
`swESi`, `curryS`, `uncurryS`), equivalence-relation rule (`reflE`, `symE`, `transE`), and the full
relational labelled calculus $\mathbf{R.L}\rho$ with respect to compatible rough formal contexts.

## Main declarations

- `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swSf`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swSfi`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swSdf`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swSdfi`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swES`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swESi`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_curryS`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_uncurryS`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_reflE`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_symE`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_transE`: standalone soundness
  theorems for the eleven extra rules of $\mathbf{R.L}\rho$.
- `Papers.arxiv_2401_10143.RLRhoDerives.sound`,
  `Papers.arxiv_2401_10143.RLRhoDerives.validOnFrame_of_derives_objForm`,
  `Papers.arxiv_2401_10143.RLRhoDerives.validOnFrame_of_derives_featForm`: full sequent soundness
  and singleton formula-sequent soundness of $\mathbf{R.L}\rho$.

## Source correspondence

- `kent_calculus.tex`,
  `arXiv:2401.10143v1`: `CompatibleRoughContext.validOn_swSf` through
  `CompatibleRoughContext.validOn_transE`, `RLRhoDerives.sound`,
  `RLRhoDerives.validOnFrame_of_derives_objForm`, `RLRhoDerives.validOnFrame_of_derives_featForm`.

## Formalization Notes

None (rule repairs are documented in `RoughCalculus.lean` and counterexamples are proved in
`PrintedRuleCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section SwitchSoundnessHelpers

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

private lemma interpLbl_update_obj [DecidableEq ObjLbl] {α : ObjLbl → A} {χ : FeatLbl → X}
    {s : PolaritySort} {u : s.Label ObjLbl FeatLbl} {a : ObjLbl}
    (ha : ¬ PolaritySort.hasObjLbl a u) (a₀ : A) :
    PolaritySort.interpLbl (Function.update α a a₀) χ u = PolaritySort.interpLbl α χ u :=
  PolaritySort.interpLbl_congr
    (fun b hb ↦ Function.update_of_ne (fun hEq : b = a ↦ ha (hEq ▸ hb)) a₀ α) (fun _ _ ↦ rfl)

private lemma interpLbl_update_feat [DecidableEq FeatLbl] {α : ObjLbl → A} {χ : FeatLbl → X}
    {s : PolaritySort} {u : s.Label ObjLbl FeatLbl} {x : FeatLbl}
    (hx : ¬ PolaritySort.hasFeatLbl x u) (x₀ : X) :
    PolaritySort.interpLbl α (Function.update χ x x₀) u = PolaritySort.interpLbl α χ u :=
  PolaritySort.interpLbl_congr
    (fun _ _ ↦ rfl) (fun y hy ↦ Function.update_of_ne (fun hEq : y = x ↦ hx (hEq ▸ hy)) x₀ χ)

private lemma sound_swAX1 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort} {R : RelExpr .obj s}
    {a : ObjLbl} {y : FeatLbl} {u : s.Label ObjLbl FeatLbl} {φ : Formula PropVar}
    (hFresh : Sequent.ObjFresh a Γ Δ) (hau : ¬ PolaritySort.hasObjLbl a u)
    (ih : Sequent.ValidOn F (.objForm a φ ::ₘ Γ) (.rel R a u ::ₘ Δ)) :
    Sequent.ValidOn F (.rel (.comp .jRel R) y u ::ₘ Γ) (.featForm y φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_featForm_iff, ← (F.eval V φ).upperPolar_extent]
  intro a₀ ha₀
  have hObj : (.objForm a φ : SeqItem ObjLbl FeatLbl PropVar).Sat F V
      (Function.update α a a₀) χ := by
    rw [SeqItem.sat_objForm_iff, Function.update_self]
    exact ha₀
  have hRel := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ hObj
  simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
    interpLbl_update_obj hau a₀] at hRel
  exact hΓ.1 a₀ hRel

private lemma sound_swAX2 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort} {R : RelExpr .obj s}
    (hExt : ∀ u₀, Order.IsExtent F.I (lowerPolar (R.eval F) {u₀}))
    {y : FeatLbl} {c : ObjLbl} {u : s.Label ObjLbl FeatLbl} {φ : Formula PropVar}
    (hFresh : Sequent.FeatFresh y Γ Δ) (hyu : ¬ PolaritySort.hasFeatLbl y u)
    (ih : Sequent.ValidOn F (.rel (.comp .jRel R) y u ::ₘ Γ) (.featForm y φ ::ₘ Δ)) :
    Sequent.ValidOn F (.objForm c φ ::ₘ Γ) (.rel R c u ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  let u₀ := PolaritySort.interpLbl α χ u
  let cR : Concept A X F.I := Concept.ofIsExtent F.I (lowerPolar (R.eval F) {u₀}) (hExt u₀)
  have hSub : (F.eval V φ).extent ⊆ cR.extent := by
    rw [subset_extent_iff_forall_lowerPolar]
    intro y₀ hy₀
    have hImp : (.rel (.comp .jRel R) y u : SeqItem ObjLbl FeatLbl PropVar).Sat F V α
        (Function.update χ y y₀) := by
      simp only [SeqItem.sat_rel, RelExpr.eval_comp, RelExpr.eval_jRel, relComp_iff,
        PolaritySort.interpLbl_feat, Function.update_self, interpLbl_update_feat hyu y₀]
      exact fun b hb ↦ (mem_lowerPolar_singleton F.I).mp
        (hy₀ ((mem_lowerPolar_singleton (R.eval F)).mpr hb))
    have hCo := ih.forall_feat_imp hFresh hΓ.2 hΔ y₀ hImp
    rw [SeqItem.sat_featForm_iff, Function.update_self] at hCo
    exact fun b hb ↦ (mem_lowerPolar_singleton F.I).mpr ((F.eval V φ).rel_extent_intent hb hCo)
  exact (mem_lowerPolar_singleton (R.eval F)).mp (hSub (SeqItem.sat_objForm_iff.mp hΓ.1))

private lemma sound_swAX3 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort} {R : RelExpr .obj s}
    {y : FeatLbl} {c : ObjLbl} {u : s.Label ObjLbl FeatLbl} {φ : Formula PropVar}
    (hFresh : Sequent.FeatFresh y Γ Δ) (hyu : ¬ PolaritySort.hasFeatLbl y u)
    (ih : Sequent.ValidOn F (.featForm y φ ::ₘ Γ) (.rel (.comp .jRel R) y u ::ₘ Δ)) :
    Sequent.ValidOn F (.rel R c u ::ₘ Γ) (.objForm c φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_objForm_iff, ← (F.eval V φ).lowerPolar_intent]
  intro y₀ hy₀
  have hFeat : (.featForm y φ : SeqItem ObjLbl FeatLbl PropVar).Sat F V α
      (Function.update χ y y₀) := by
    rw [SeqItem.sat_featForm_iff, Function.update_self]
    exact hy₀
  have hImp := ih.forall_feat_imp hFresh hΓ.2 hΔ y₀ hFeat
  simp only [SeqItem.sat_rel, RelExpr.eval_comp, RelExpr.eval_jRel, relComp_iff,
    PolaritySort.interpLbl_feat, Function.update_self, interpLbl_update_feat hyu y₀] at hImp
  exact hImp (α c) hΓ.1

private lemma sound_swAX4 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {s : PolaritySort} {R : RelExpr .obj s}
    {a : ObjLbl} {y : FeatLbl} {u : s.Label ObjLbl FeatLbl} {φ : Formula PropVar}
    (hFresh : Sequent.ObjFresh a Γ Δ) (hau : ¬ PolaritySort.hasObjLbl a u)
    (ih : Sequent.ValidOn F (.rel R a u ::ₘ Γ) (.objForm a φ ::ₘ Δ)) :
    Sequent.ValidOn F (.featForm y φ ::ₘ Γ) (.rel (.comp .jRel R) y u ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  intro a₀ ha₀
  have hRel : (.rel R a u : SeqItem ObjLbl FeatLbl PropVar).Sat F V
      (Function.update α a a₀) χ := by
    simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
      interpLbl_update_obj hau a₀]
    exact ha₀
  have hObj := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ hRel
  rw [SeqItem.sat_objForm_iff, Function.update_self] at hObj
  exact (F.eval V φ).rel_extent_intent hObj (SeqItem.sat_featForm_iff.mp hΓ.1)

private lemma sound_swDia1 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
    (hR : R.IsSwitchXA) {b a : ObjLbl} {x : FeatLbl} {φ : Formula PropVar}
    (hFresh : Sequent.ObjFresh b Γ Δ) (hba : b ≠ a)
    (ih : Sequent.ValidOn F (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)) :
    Sequent.ValidOn F (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  have hSub : lowerPolar F.I (lowerPolar (R.eval F) {α a}) ⊆ (F.eval V φ).extent := by
    intro b₀ hb₀
    have hImp : (SeqItem.impRelXA R b a).Sat F V (Function.update α b b₀) χ := by
      rw [SeqItem.sat_impRelXA_iff, Function.update_self, Function.update_of_ne hba.symm]
      exact fun y hy ↦ hb₀ ((mem_lowerPolar_singleton (R.eval F)).mpr hy)
    have hObj := ih.forall_obj_imp hFresh hΓ.2 hΔ b₀ hImp
    rw [SeqItem.sat_objForm_iff, Function.update_self] at hObj
    exact hObj
  have hUp := upperPolar_anti F.I hSub
  rw [((hR.isICompatXA F).1 (α a)).eq, (F.eval V φ).upperPolar_extent] at hUp
  exact (mem_lowerPolar_singleton (R.eval F)).mp (hUp (SeqItem.sat_featForm_iff.mp hΓ.1))

private lemma sound_swDia2 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
    {x : FeatLbl} {b a : ObjLbl} {φ : Formula PropVar} (hFresh : Sequent.FeatFresh x Γ Δ)
    (ih : Sequent.ValidOn F (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ)) :
    Sequent.ValidOn F (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_objForm_iff, ← (F.eval V φ).lowerPolar_intent]
  intro x₀ hx₀
  have hFeat : (.featForm x φ : SeqItem ObjLbl FeatLbl PropVar).Sat F V α
      (Function.update χ x x₀) := by
    rw [SeqItem.sat_featForm_iff, Function.update_self]
    exact hx₀
  have hRel := ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ hFeat
  simp only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, PolaritySort.interpLbl_obj,
    Function.update_self] at hRel
  exact SeqItem.sat_impRelXA_iff.mp hΓ.1 x₀ hRel

private lemma sound_swDia3 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
    {b a : ObjLbl} {x : FeatLbl} {φ : Formula PropVar}
    (hFresh : Sequent.ObjFresh b Γ Δ) (hba : b ≠ a)
    (ih : Sequent.ValidOn F (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ)) :
    Sequent.ValidOn F (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_featForm_iff, ← (F.eval V φ).upperPolar_extent]
  intro b₀ hb₀
  have hObj : (.objForm b φ : SeqItem ObjLbl FeatLbl PropVar).Sat F V
      (Function.update α b b₀) χ := by
    rw [SeqItem.sat_objForm_iff, Function.update_self]
    exact hb₀
  have hImp := ih.forall_obj_imp hFresh hΓ.2 hΔ b₀ hObj
  rw [SeqItem.sat_impRelXA_iff, Function.update_self, Function.update_of_ne hba.symm] at hImp
  exact hImp (χ x) hΓ.1

private lemma sound_swDia4 {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {R : RelExpr .feat .obj}
    {x : FeatLbl} {b a : ObjLbl} {φ : Formula PropVar} (hFresh : Sequent.FeatFresh x Γ Δ)
    (ih : Sequent.ValidOn F (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ)) :
    Sequent.ValidOn F (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_impRelXA_iff]
  intro x₀ hx₀
  have hRel : (.rel R x a : SeqItem ObjLbl FeatLbl PropVar).Sat F V α
      (Function.update χ x x₀) := by
    simp only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, PolaritySort.interpLbl_obj,
      Function.update_self]
    exact hx₀
  have hFeat := ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ hRel
  rw [SeqItem.sat_featForm_iff, Function.update_self] at hFeat
  exact (F.eval V φ).rel_extent_intent (SeqItem.sat_objForm_iff.mp hΓ.1) hFeat

end SwitchSoundnessHelpers

section SoundnessExtraRules

namespace CompatibleRoughContext

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

/-- Semantic soundness of the interdefinability rule `swSf` on any compatible rough formal context
`G`. -/
theorem validOn_swSf (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {y x : FeatLbl} {a : ObjLbl}
    {φ : Formula PropVar} (hFresh : Sequent.FeatFresh y Γ Δ) (hyx : y ≠ x)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (SeqItem.impSBox y x ::ₘ Γ) (.featForm y φ ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (.objForm a φ ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ) :=
  sound_swAX2 (G.toEnrichedContext.rBox_compat.1) hFresh hyx hPrem

/-- Semantic soundness of the interdefinability rule `swSfi` on any compatible rough formal context
`G`. -/
theorem validOn_swSfi (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {a : ObjLbl} {y x : FeatLbl}
    {φ : Formula PropVar} (hFresh : Sequent.ObjFresh a Γ Δ)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (.objForm a φ ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (SeqItem.impSBox y x ::ₘ Γ) (.featForm y φ ::ₘ Δ) :=
  sound_swAX1 hFresh (PolaritySort.hasObjLbl_feat a x) hPrem

/-- Semantic soundness of the interdefinability rule `swSdf` on any compatible rough formal context
`G`. -/
theorem validOn_swSdf (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {x : FeatLbl} {b a : ObjLbl}
    {φ : Formula PropVar} (hFresh : Sequent.FeatFresh x Γ Δ)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (.featForm x φ ::ₘ Γ) (SeqItem.sBlackDiaAtom x a ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom b a ::ₘ Γ) (.objForm b φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_objForm_iff, ← (G.toEnrichedContext.eval V φ).lowerPolar_intent]
  intro x₀ hx₀
  have hFeat : (.featForm x φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V α
      (Function.update χ x x₀) := by
    rw [SeqItem.sat_featForm_iff, Function.update_self]
    exact hx₀
  have hDia := hPrem.forall_feat_imp hFresh hΓ.2 hΔ x₀ hFeat
  rw [SeqItem.sat_sBlackDiaAtom_iff, Function.update_self, G.strictBlackDia_iff,
    G.strictBox_iff] at hDia
  exact hDia (α b) (G.equivE.symm ((SeqItem.sat_eAtom_iff G V α χ b a).mp hΓ.1))

/-- Semantic soundness of the interdefinability rule `swSdfi` on any compatible rough formal
context `G`. -/
theorem validOn_swSdfi (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {b a : ObjLbl} {x : FeatLbl}
    {φ : Formula PropVar} (hFresh : Sequent.ObjFresh b Γ Δ) (hba : b ≠ a)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (.featForm x φ ::ₘ Γ) (SeqItem.sBlackDiaAtom x a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_sBlackDiaAtom_iff, G.strictBlackDia_iff, G.strictBox_iff]
  intro b₀ hb₀
  have hE : (SeqItem.eAtom b a).Sat G.toEnrichedContext V (Function.update α b b₀) χ := by
    rw [SeqItem.sat_eAtom_iff, Function.update_self, Function.update_of_ne hba.symm]
    exact G.equivE.symm hb₀
  have hObj := hPrem.forall_obj_imp hFresh hΓ.2 hΔ b₀ hE
  rw [SeqItem.sat_objForm_iff, Function.update_self] at hObj
  exact (G.toEnrichedContext.eval V φ).rel_extent_intent hObj (SeqItem.sat_featForm_iff.mp hΓ.1)

/-- Semantic soundness of the repaired interdefinability rule `swES` on any compatible rough formal
context `G`. -/
theorem validOn_swES (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {a c : ObjLbl} {y x : FeatLbl}
    (hFresh : Sequent.ObjFresh a Γ Δ) (hac : a ≠ c)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom a c ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (SeqItem.impSBox y x ::ₘ Γ) (SeqItem.sBlackDiaAtom y c ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_sBlackDiaAtom_iff, G.strictBlackDia_iff, G.strictBox_iff]
  intro a₀ ha₀
  have hE : (SeqItem.eAtom a c).Sat G.toEnrichedContext V (Function.update α a a₀) χ := by
    rw [SeqItem.sat_eAtom_iff, Function.update_self, Function.update_of_ne hac.symm]
    exact G.equivE.symm ha₀
  have hBox := hPrem.forall_obj_imp hFresh hΓ.2 hΔ a₀ hE
  rw [SeqItem.sat_sBoxAtom_iff, Function.update_self] at hBox
  exact (SeqItem.sat_impSBox_iff G V α χ y x).mp hΓ.1 a₀ hBox

/-- Semantic soundness of the repaired interdefinability rule `swESi` on any compatible rough
formal context `G`. -/
theorem validOn_swESi (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {y x : FeatLbl} {a c : ObjLbl}
    (hFresh : Sequent.FeatFresh y Γ Δ) (hyx : y ≠ x)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (SeqItem.impSBox y x ::ₘ Γ) (SeqItem.sBlackDiaAtom y c ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom a c ::ₘ Γ) (SeqItem.sBoxAtom a x ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  let cBox : Concept A X G.I :=
    Concept.ofIsExtent G.I (lowerPolar G.strictBox {χ x}) (G.strictBoxCompat.1 (χ x))
  have hSub : lowerPolar G.E {α c} ⊆ cBox.extent := by
    rw [subset_extent_iff_forall_lowerPolar]
    intro y₀ hy₀
    have hImp : (SeqItem.impSBox y x).Sat G.toEnrichedContext V α (Function.update χ y y₀) := by
      rw [SeqItem.sat_impSBox_iff, Function.update_self, Function.update_of_ne hyx.symm]
      exact fun b hb ↦ (mem_lowerPolar_singleton G.I).mp
        (hy₀ ((mem_lowerPolar_singleton G.strictBox).mpr hb))
    have hDia := hPrem.forall_feat_imp hFresh hΓ.2 hΔ y₀ hImp
    rw [SeqItem.sat_sBlackDiaAtom_iff, Function.update_self, G.strictBlackDia_iff,
      G.strictBox_iff] at hDia
    exact fun b hb ↦ (mem_lowerPolar_singleton G.I).mpr
      (hDia b (G.equivE.symm ((mem_lowerPolar_singleton G.E).mp hb)))
  exact (mem_lowerPolar_singleton G.strictBox).mp
    (hSub ((mem_lowerPolar_singleton G.E).mpr ((SeqItem.sat_eAtom_iff G V α χ a c).mp hΓ.1)))

/-- Semantic soundness of `curryS` (without freshness restrictions on `b`, allowing `b = a`) on any
compatible rough formal context `G`. -/
theorem validOn_curryS (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {b a : ObjLbl} {x : FeatLbl}
    (hPrem : Sequent.ValidOn G.toEnrichedContext Γ (SeqItem.sBoxAtom a x ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom b a ::ₘ Γ) (.rel .iRel b x ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  obtain ⟨δ, hδ, hSat⟩ := hPrem V α χ hΓ.2
  rcases Multiset.mem_cons.mp hδ with rfl | hδΔ
  · rw [SeqItem.sat_sBoxAtom_iff, G.strictBox_iff] at hSat
    exact hSat (α b) (G.equivE.symm ((SeqItem.sat_eAtom_iff G V α χ b a).mp hΓ.1))
  · exact False.elim (hΔ δ hδΔ hSat)

/-- Semantic soundness of `uncurryS` on any compatible rough formal context `G`. -/
theorem validOn_uncurryS (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {b a : ObjLbl} {x : FeatLbl}
    (hFresh : Sequent.ObjFresh b Γ Δ) (hba : b ≠ a)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom b a ::ₘ Γ) (.rel .iRel b x ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext Γ (SeqItem.sBoxAtom a x ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [SeqItem.sat_sBoxAtom_iff, G.strictBox_iff]
  intro b₀ hb₀
  have hE : (SeqItem.eAtom b a).Sat G.toEnrichedContext V (Function.update α b b₀) χ := by
    rw [SeqItem.sat_eAtom_iff, Function.update_self, Function.update_of_ne hba.symm]
    exact G.equivE.symm hb₀
  have hI : (.rel .iRel b x : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V
      (Function.update α b b₀) χ :=
    hPrem.forall_obj_imp hFresh hΓ hΔ b₀ hE
  simpa only [SeqItem.sat_rel, RelExpr.eval_iRel, PolaritySort.interpLbl_obj,
    PolaritySort.interpLbl_feat, Function.update_self, G.toEnrichedContext_I] using hI

/-- Semantic soundness of the reflexivity rule `refl` for $E$ on any compatible rough formal
context `G`. -/
theorem validOn_reflE (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {a : ObjLbl}
    (hPrem : Sequent.ValidOn G.toEnrichedContext (SeqItem.eAtom a a ::ₘ Γ) Δ) :
    Sequent.ValidOn G.toEnrichedContext Γ Δ := by
  intro V α χ hΓ
  refine hPrem V α χ ?_
  rw [Multiset.forall_mem_cons]
  exact ⟨G.equivE.refl (α a), hΓ⟩

/-- Semantic soundness of the symmetry rule `sym` for $E$ on any compatible rough formal context
`G`. -/
theorem validOn_symE (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {a b : ObjLbl}
    (hPrem : Sequent.ValidOn G.toEnrichedContext Γ (SeqItem.eAtom a b ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext Γ (SeqItem.eAtom b a ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  obtain ⟨δ, hδ, hSat⟩ := hPrem V α χ hΓ
  rcases Multiset.mem_cons.mp hδ with rfl | hδΔ
  · exact G.equivE.symm hSat
  · exact False.elim (hΔ δ hδΔ hSat)

/-- Semantic soundness of the repaired left-hand transitivity rule `trans` for $E$ on any
compatible rough formal context `G`. -/
theorem validOn_transE (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {b c a : ObjLbl}
    (hPrem : Sequent.ValidOn G.toEnrichedContext (SeqItem.eAtom b a ::ₘ Γ) Δ) :
    Sequent.ValidOn G.toEnrichedContext (SeqItem.eAtom b c ::ₘ SeqItem.eAtom c a ::ₘ Γ) Δ := by
  intro V α χ hΓ
  rw [Multiset.forall_mem_cons, Multiset.forall_mem_cons] at hΓ
  refine hPrem V α χ ?_
  rw [Multiset.forall_mem_cons]
  exact ⟨G.equivE.trans hΓ.1 hΓ.2.1, hΓ.2.2⟩

end CompatibleRoughContext

end SoundnessExtraRules

section SoundnessOfRLRho

namespace RLRhoDerives

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

private lemma validOn_map_left {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {γ₁ γ₂ : SeqItem ObjLbl FeatLbl PropVar}
    (ih : Sequent.ValidOn F (γ₂ ::ₘ Γ) Δ)
    (hMap : ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
      γ₁.Sat F V α χ → γ₂.Sat F V α χ) :
    Sequent.ValidOn F (γ₁ ::ₘ Γ) Δ := by
  intro V α χ hΓ
  rw [Multiset.forall_mem_cons] at hΓ
  refine ih V α χ ?_
  rw [Multiset.forall_mem_cons]
  exact ⟨hMap V α χ hΓ.1, hΓ.2⟩

private lemma validOn_map_right {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {δ₁ δ₂ : SeqItem ObjLbl FeatLbl PropVar}
    (ih : Sequent.ValidOn F Γ (δ₁ ::ₘ Δ))
    (hMap : ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
      δ₁.Sat F V α χ → δ₂.Sat F V α χ) :
    Sequent.ValidOn F Γ (δ₂ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  obtain ⟨δ, hδ, hSat⟩ := ih V α χ hΓ
  rcases Multiset.mem_cons.mp hδ with rfl | hδΔ
  · exact hMap V α χ hSat
  · exact False.elim (hΔ δ hδΔ hSat)

private lemma validOn_rel_right {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    {s₁ s₂ t₁ t₂ : PolaritySort} {R₁ : RelExpr s₁ s₂} {R₂ : RelExpr t₁ t₂}
    {u₁ : s₁.Label ObjLbl FeatLbl} {v₁ : s₂.Label ObjLbl FeatLbl}
    {u₂ : t₁.Label ObjLbl FeatLbl} {v₂ : t₂.Label ObjLbl FeatLbl}
    (ih : Sequent.ValidOn F Γ (.rel R₁ u₁ v₁ ::ₘ Δ))
    (hMap : ∀ (α : ObjLbl → A) (χ : FeatLbl → X),
      R₁.eval F (PolaritySort.interpLbl α χ u₁) (PolaritySort.interpLbl α χ v₁) →
      R₂.eval F (PolaritySort.interpLbl α χ u₂) (PolaritySort.interpLbl α χ v₂)) :
    Sequent.ValidOn F Γ (.rel R₂ u₂ v₂ ::ₘ Δ) :=
  validOn_map_right ih (fun _ α χ h ↦ hMap α χ h)

private lemma validOn_pair_right {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {δ₁ δ₂ δ : SeqItem ObjLbl FeatLbl PropVar}
    (ih₁ : Sequent.ValidOn F Γ (δ₁ ::ₘ Δ)) (ih₂ : Sequent.ValidOn F Γ (δ₂ ::ₘ Δ))
    (hPair : ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
      δ₁.Sat F V α χ → δ₂.Sat F V α χ → δ.Sat F V α χ) :
    Sequent.ValidOn F Γ (δ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ hPair V α χ ?_ ?_
  · obtain ⟨ξ, hξ, hSat⟩ := ih₁ V α χ hΓ
    rcases Multiset.mem_cons.mp hξ with rfl | hξΔ
    · exact hSat
    · exact False.elim (hΔ ξ hξΔ hSat)
  · obtain ⟨ξ, hξ, hSat⟩ := ih₂ V α χ hΓ
    rcases Multiset.mem_cons.mp hξ with rfl | hξΔ
    · exact hSat
    · exact False.elim (hΔ ξ hξΔ hSat)

private lemma validOn_modal_left {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    {γ ξ δ : SeqItem ObjLbl FeatLbl PropVar} (hγ : γ ∈ Γ)
    (hStep : ∀ (V : PropVar → Concept A X F.I) (α : ObjLbl → A) (χ : FeatLbl → X),
      γ.Sat F V α χ → ξ.Sat F V α χ → δ.Sat F V α χ)
    (ih : Sequent.ValidOn F Γ (ξ ::ₘ δ ::ₘ Δ)) : Sequent.ValidOn F Γ (δ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  obtain ⟨η, hη, hSat⟩ := ih V α χ hΓ
  rcases Multiset.mem_cons.mp hη with rfl | hη'
  · exact hStep V α χ (hΓ γ hγ) hSat
  · rcases Multiset.mem_cons.mp hη' with rfl | hηΔ
    · exact hSat
    · exact False.elim (hΔ η hηΔ hSat)

/-- Soundness of the relational labelled sequent calculus $\mathbf{R.L}\rho$ with respect to every
compatible rough formal context `G`. -/
theorem sound (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLRhoDerives Γ Δ) :
    Sequent.ValidOn G.toEnrichedContext Γ Δ := by
  induction h with
  | axObj _ _ _ _ =>
    exact Sequent.ValidOn.id_mem (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
  | axFeat _ _ _ _ =>
    exact Sequent.ValidOn.id_mem (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
  | botR _ _ x =>
    exact fun V _ χ _ ↦ ⟨.featForm x .bot, Multiset.mem_cons_self _ _,
      G.toEnrichedContext.coForces_bot V (χ x)⟩
  | topR _ _ a =>
    exact fun V α _ _ ↦ ⟨.objForm a .top, Multiset.mem_cons_self _ _,
      G.toEnrichedContext.forces_top V (α a)⟩
  | wkLeft γ _ ih => exact ih.wk_left γ
  | wkRight δ _ ih => exact ih.wk_right δ
  | cutObj _ _ _ _ ih₁ ih₂ => exact ih₁.cut ih₂
  | cutFeat _ _ _ _ ih₁ ih₂ => exact ih₁.cut ih₂
  | swFeatObj x a φ ψ hFresh _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons] at hΓ
    have hSub : (G.toEnrichedContext.eval V ψ).intent ⊆
        (G.toEnrichedContext.eval V φ).intent := by
      intro x₀ hx₀
      have hψ : (.featForm x ψ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V α
          (Function.update χ x x₀) := by
        rw [SeqItem.sat_featForm_iff, Function.update_self]
        exact hx₀
      have hφ := ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ hψ
      rw [SeqItem.sat_featForm_iff, Function.update_self] at hφ
      exact hφ
    exact Concept.intent_subset_intent_iff.mp hSub (SeqItem.sat_objForm_iff.mp hΓ.1)
  | swObjFeat a x φ ψ hFresh _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons] at hΓ
    have hSub : (G.toEnrichedContext.eval V φ).extent ⊆
        (G.toEnrichedContext.eval V ψ).extent := by
      intro a₀ ha₀
      have hφ : (.objForm a φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V
          (Function.update α a a₀) χ := by
        rw [SeqItem.sat_objForm_iff, Function.update_self]
        exact ha₀
      have hψ := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ hφ
      rw [SeqItem.sat_objForm_iff, Function.update_self] at hψ
      exact hψ
    exact Concept.intent_subset_intent_iff.mpr hSub (SeqItem.sat_featForm_iff.mp hΓ.1)
  | swBox1 _ _ _ _ _ hFresh _ ih => exact sound_swAX1 hFresh (PolaritySort.hasObjLbl_feat _ _) ih
  | swBox2 hR _ _ _ _ hFresh hyx _ ih =>
    exact sound_swAX2 (fun x₀ ↦ (hR.isICompatAX G.toEnrichedContext).1 x₀) hFresh hyx ih
  | swBox3 _ _ _ _ _ hFresh hyx _ ih => exact sound_swAX3 hFresh hyx ih
  | swBox4 _ _ _ _ _ hFresh _ ih => exact sound_swAX4 hFresh (PolaritySort.hasObjLbl_feat _ _) ih
  | swDia1 hR _ _ _ _ hFresh hba _ ih => exact sound_swDia1 hR hFresh hba ih
  | swDia2 _ _ _ _ _ hFresh _ ih => exact sound_swDia2 hFresh ih
  | swDia3 _ _ _ _ _ hFresh hba _ ih => exact sound_swDia3 hFresh hba ih
  | swDia4 _ _ _ _ _ hFresh _ ih => exact sound_swDia4 hFresh ih
  | swRhd1 hR _ _ _ _ hFresh _ ih =>
    exact sound_swAX2 (fun a₀ ↦ (hR.isICompatAA G.toEnrichedContext).1 a₀)
      hFresh (PolaritySort.hasFeatLbl_obj _ _) ih
  | swRhd2 _ _ _ _ _ hFresh hca _ ih => exact sound_swAX1 hFresh hca ih
  | swRhd3 _ _ _ _ _ hFresh _ ih =>
    exact sound_swAX3 hFresh (PolaritySort.hasFeatLbl_obj _ _) ih
  | swRhd4 _ _ _ _ _ hFresh hca _ ih => exact sound_swAX4 hFresh hca ih
  | approxX x a φ hFresh _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_objForm_iff, ← (G.toEnrichedContext.eval V φ).lowerPolar_intent]
    intro x₀ hx₀
    have hFeat : (.featForm x φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V α
        (Function.update χ x x₀) := by
      rw [SeqItem.sat_featForm_iff, Function.update_self]
      exact hx₀
    have hI := ih.forall_feat_imp hFresh hΓ hΔ x₀ hFeat
    simpa only [SeqItem.sat_rel, RelExpr.eval_iRel, PolaritySort.interpLbl_obj,
      PolaritySort.interpLbl_feat, Function.update_self] using hI
  | approxA a x φ hFresh _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_featForm_iff, ← (G.toEnrichedContext.eval V φ).upperPolar_extent]
    intro a₀ ha₀
    have hObj : (.objForm a φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V
        (Function.update α a a₀) χ := by
      rw [SeqItem.sat_objForm_iff, Function.update_self]
      exact ha₀
    have hI := ih.forall_obj_imp hFresh hΓ hΔ a₀ hObj
    simpa only [SeqItem.sat_rel, RelExpr.eval_iRel, PolaritySort.interpLbl_obj,
      PolaritySort.interpLbl_feat, Function.update_self] using hI
  | @psCompI _ _ _ _ T _ _ _ x a u v hFresh hxu hxv _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons] at hΓ
    refine RelExpr.eval_comp_iRel_imp_of_forall G.toEnrichedContext T _
      (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun x₀ hx₀ ↦ ?_) (α a) hΓ.1
    have hTu : (SeqItem.rel T x u : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V α
        (Function.update χ x x₀) := by
      simp only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, Function.update_self,
        interpLbl_update_feat hxu x₀]
      exact hx₀
    have hT'v := ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ hTu
    simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, Function.update_self,
      interpLbl_update_feat hxv x₀] using hT'v
  | @psCompIInv _ _ _ _ _ T' _ hT' a x u v hFresh hau hav _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons] at hΓ
    refine hT'.eval_imp_of_forall_comp_iRel G.toEnrichedContext
      (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun a₀ ha₀ ↦ ?_) (χ x) hΓ.1
    have hComp : (SeqItem.rel (.comp .iRel T') a v : SeqItem ObjLbl FeatLbl PropVar).Sat
        G.toEnrichedContext V (Function.update α a a₀) χ := by
      simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
        interpLbl_update_obj hav a₀]
      exact ha₀
    have hOut := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ hComp
    simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
      interpLbl_update_obj hau a₀] using hOut
  | @psCompJ _ _ _ _ S _ _ _ a x u v hFresh hau hav _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons] at hΓ
    refine RelExpr.eval_comp_jRel_imp_of_forall G.toEnrichedContext S _
      (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun a₀ ha₀ ↦ ?_) (χ x) hΓ.1
    have hSu : (SeqItem.rel S a u : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V
        (Function.update α a a₀) χ := by
      simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
        interpLbl_update_obj hau a₀]
      exact ha₀
    have hS'v := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ hSu
    simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
      interpLbl_update_obj hav a₀] using hS'v
  | @psCompJInv _ _ _ _ _ S' _ hS' x a u v hFresh hxu hxv _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons] at hΓ
    refine hS'.eval_imp_of_forall_comp_jRel G.toEnrichedContext
      (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun x₀ hx₀ ↦ ?_) (α a) hΓ.1
    have hComp : (SeqItem.rel (.comp .jRel S') x v : SeqItem ObjLbl FeatLbl PropVar).Sat
        G.toEnrichedContext V α (Function.update χ x x₀) := by
      simp only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, Function.update_self,
        interpLbl_update_feat hxv x₀]
      exact hx₀
    have hOut := ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ hComp
    simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, Function.update_self,
      interpLbl_update_feat hxu x₀] using hOut
  | idCompIJR hS a u _ ih =>
    exact validOn_map_right ih (fun V α χ h ↦
      (SeqItem.sat_rel_comp_iRel_jRel_iff G.toEnrichedContext V α χ hS a u).mpr h)
  | idCompJIR hT x u _ ih =>
    exact validOn_map_right ih (fun V α χ h ↦
      (SeqItem.sat_rel_comp_jRel_iRel_iff G.toEnrichedContext V α χ hT x u).mpr h)
  | idCompIJL hS a u _ ih =>
    exact validOn_map_left ih (fun V α χ h ↦
      (SeqItem.sat_rel_comp_iRel_jRel_iff G.toEnrichedContext V α χ hS a u).mp h)
  | idCompJIL hT x u _ ih =>
    exact validOn_map_left ih (fun V α χ h ↦
      (SeqItem.sat_rel_comp_jRel_iRel_iff G.toEnrichedContext V α χ hT x u).mp h)
  | adjDiaBlackBox _ _ _ ih =>
    exact validOn_rel_right ih (fun _ _ h ↦ EnrichedContext.rBlackBox_iff.mpr h)
  | adjDiaBlackBoxInv _ _ _ ih =>
    exact validOn_rel_right ih (fun _ _ h ↦ EnrichedContext.rBlackBox_iff.mp h)
  | adjBlackDiaBox _ _ _ ih =>
    exact validOn_rel_right ih (fun _ _ h ↦ EnrichedContext.rBlackDia_iff.mpr h)
  | adjBlackDiaBoxInv _ _ _ ih =>
    exact validOn_rel_right ih (fun _ _ h ↦ EnrichedContext.rBlackDia_iff.mp h)
  | adjRhdBlackRhd _ _ _ ih =>
    exact validOn_rel_right ih (fun _ _ h ↦ EnrichedContext.rBlackRhd_iff.mpr h)
  | adjRhdBlackRhdInv _ _ _ ih =>
    exact validOn_rel_right ih (fun _ _ h ↦ EnrichedContext.rBlackRhd_iff.mp h)
  | andL _ _ _ _ ih =>
    intro V α χ hΓ
    rw [Multiset.forall_mem_cons] at hΓ
    refine ih V α χ ?_
    rw [Multiset.forall_mem_cons, Multiset.forall_mem_cons]
    exact ⟨hΓ.1.1, hΓ.1.2, hΓ.2⟩
  | andR _ _ _ _ _ ih₁ ih₂ => exact validOn_pair_right ih₁ ih₂ (fun _ _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩)
  | orL _ _ _ _ _ ih₁ ih₂ => exact validOn_pair_right ih₁ ih₂ (fun _ _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩)
  | orR _ _ _ _ ih =>
    intro V α χ hΓ
    rw [Multiset.forall_mem_cons] at hΓ
    refine ih V α χ ?_
    rw [Multiset.forall_mem_cons, Multiset.forall_mem_cons]
    exact ⟨hΓ.1.1, hΓ.1.2, hΓ.2⟩
  | boxL a x φ _ ih =>
    refine validOn_modal_left (Multiset.mem_cons_self _ _) (fun V α χ hBox hSat ↦ ?_) ih
    rw [SeqItem.sat_objForm, EnrichedContext.forces_box] at hBox
    exact hBox (χ x) hSat
  | boxR x a φ hFresh _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_objForm, EnrichedContext.forces_box]
    intro x₀ hx₀
    have hFeat : (.featForm x φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V α
        (Function.update χ x x₀) := by
      rw [SeqItem.sat_featForm, Function.update_self]
      exact hx₀
    simpa only [SeqItem.sat_rel, RelExpr.eval_rBox, PolaritySort.interpLbl_obj,
      PolaritySort.interpLbl_feat, Function.update_self] using
      ih.forall_feat_imp hFresh hΓ hΔ x₀ hFeat
  | diaL a x φ hFresh _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_featForm, EnrichedContext.coForces_dia]
    intro a₀ ha₀
    have hObj : (.objForm a φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V
        (Function.update α a a₀) χ := by
      rw [SeqItem.sat_objForm, Function.update_self]
      exact ha₀
    simpa only [SeqItem.sat_rel, RelExpr.eval_rDia, PolaritySort.interpLbl_feat,
      PolaritySort.interpLbl_obj, Function.update_self] using
      ih.forall_obj_imp hFresh hΓ hΔ a₀ hObj
  | diaR x a φ _ ih =>
    refine validOn_modal_left (Multiset.mem_cons_self _ _) (fun V α χ hDia hSat ↦ ?_) ih
    rw [SeqItem.sat_featForm, EnrichedContext.coForces_dia] at hDia
    exact hDia (α a) hSat
  | rhdL a b φ _ ih =>
    refine validOn_modal_left (Multiset.mem_cons_self _ _) (fun V α χ hRhd hSat ↦ ?_) ih
    rw [SeqItem.sat_objForm, EnrichedContext.forces_rhd] at hRhd
    exact hRhd (α b) hSat
  | rhdR b a φ hFresh hba _ ih =>
    classical
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_objForm, EnrichedContext.forces_rhd]
    intro b₀ hb₀
    have hObj : (.objForm b φ : SeqItem ObjLbl FeatLbl PropVar).Sat G.toEnrichedContext V
        (Function.update α b b₀) χ := by
      rw [SeqItem.sat_objForm, Function.update_self]
      exact hb₀
    simpa only [SeqItem.sat_rel, RelExpr.eval_rRhd, PolaritySort.interpLbl_obj,
      Function.update_self, Function.update_of_ne hba.symm] using
      ih.forall_obj_imp hFresh hΓ hΔ b₀ hObj
  | swSf _ _ _ _ hFresh hyx _ ih => exact CompatibleRoughContext.validOn_swSf G hFresh hyx ih
  | swSfi _ _ _ _ hFresh _ ih => exact CompatibleRoughContext.validOn_swSfi G hFresh ih
  | swSdf _ _ _ _ hFresh _ ih => exact CompatibleRoughContext.validOn_swSdf G hFresh ih
  | swSdfi _ _ _ _ hFresh hba _ ih => exact CompatibleRoughContext.validOn_swSdfi G hFresh hba ih
  | swES _ _ _ _ hFresh hac _ ih => exact CompatibleRoughContext.validOn_swES G hFresh hac ih
  | swESi _ _ _ _ hFresh hyx _ ih => exact CompatibleRoughContext.validOn_swESi G hFresh hyx ih
  | curryS _ _ _ _ ih => exact CompatibleRoughContext.validOn_curryS G ih
  | uncurryS _ _ _ hFresh hba _ ih => exact CompatibleRoughContext.validOn_uncurryS G hFresh hba ih
  | reflE _ _ ih => exact CompatibleRoughContext.validOn_reflE G ih
  | symE _ _ _ ih => exact CompatibleRoughContext.validOn_symE G ih
  | transE _ _ _ _ ih => exact CompatibleRoughContext.validOn_transE G ih

/-- Formula-level soundness of $\mathbf{R.L}\rho$ for object-labelled singleton sequents: if
`{a : φ} ⊢ {a : ψ}` is derivable in $\mathbf{R.L}\rho$, then `φ ⊢ ψ` is valid on
`G.toEnrichedContext`. -/
theorem validOnFrame_of_derives_objForm (G : CompatibleRoughContext A X)
    {a : ObjLbl} {φ ψ : Formula PropVar}
    (h : RLRhoDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a ψ}) :
    G.toEnrichedContext.ValidOnFrame φ ψ :=
  (Sequent.validOn_singleton_objForm_iff (FeatLbl := FeatLbl) G.toEnrichedContext a φ ψ).mp
    (h.sound G)

/-- Formula-level soundness of $\mathbf{R.L}\rho$ for feature-labelled singleton sequents: if
`{x :: ψ} ⊢ {x :: φ}` is derivable in $\mathbf{R.L}\rho$, then `φ ⊢ ψ` is valid on
`G.toEnrichedContext`. -/
theorem validOnFrame_of_derives_featForm (G : CompatibleRoughContext A X)
    {x : FeatLbl} {φ ψ : Formula PropVar}
    (h : RLRhoDerives (ObjLbl := ObjLbl) {.featForm x ψ} {.featForm x φ}) :
    G.toEnrichedContext.ValidOnFrame φ ψ :=
  (Sequent.validOn_singleton_featForm_iff (ObjLbl := ObjLbl) G.toEnrichedContext x φ ψ).mp
    (h.sound G)

end RLRhoDerives

end SoundnessOfRLRho

end Papers.arxiv_2401_10143
