module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RelationalCalculus
public import Papers.arxiv_2401_10143.Correspondence
public import Papers.arxiv_2401_10143.SequentValidity

/-!
# Soundness and Switch-Rule Compatibility for $\mathbf{R.L}\Sigma$

Soundness of the relational labelled sequent calculi $\mathbf{R.L}\Sigma$ and $\mathbf{R.L}$
over enriched formal contexts, together with the converse semantic characterization of
$I$-compatibility via the $\Box$-switch schemas.

## Main declarations

- `Papers.arxiv_2401_10143.RLDerives.sound`,
  `Papers.arxiv_2401_10143.RLDerives.sound_basic`: sequent soundness of $\mathbf{R.L}\Sigma$
  and $\mathbf{R.L}$ over enriched formal contexts satisfying the corresponding schemas.
- `Papers.arxiv_2401_10143.RLDerives.validOnFrame`,
  `Papers.arxiv_2401_10143.RLDerives.validOnFrame_basic`: formula-sequent frame soundness.
- `Papers.arxiv_2401_10143.isExtent_lowerPolar_iff_switchBox_left`,
  `Papers.arxiv_2401_10143.isIntent_upperPolar_iff_switchBox_right`,
  `Papers.arxiv_2401_10143.isICompatAX_iff_switchBox_schemas`: converse characterization
  showing that the $\Box$-switch schemas encode `IsICompatAX` on arbitrary pre-enriched
  polarities.

## Source correspondence

- `main.tex`, `arXiv:2401.10143v1`:
  `RLDerives.sound_basic`, `RLDerives.sound`, `RLDerives.validOnFrame`,
  `RLDerives.validOnFrame_basic`.
- `kent_calculus.tex`,
  `arXiv:2401.10143v1`: `isExtent_lowerPolar_iff_switchBox_left`,
  `isIntent_upperPolar_iff_switchBox_right`, `isICompatAX_iff_switchBox_schemas`.

## Formalization Notes

None (discrepancy counterexamples are gathered in `PrintedRuleCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

namespace RLDerives

section Soundness

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

private lemma intent_subset_of_lowerPolar {I : A → X → Prop} {t : Set X} (ht : Order.IsIntent I t)
    {c : Concept A X I} (h : lowerPolar I t ⊆ c.extent) : c.intent ⊆ t := by
  have hup := upperPolar_anti I h
  rwa [ht.eq, c.upperPolar_extent] at hup

private lemma subset_intent_of_lowerPolar {I : A → X → Prop} {t : Set X} (ht : Order.IsIntent I t)
    {c : Concept A X I} (h : c.extent ⊆ lowerPolar I t) : t ⊆ c.intent := by
  have hup := upperPolar_anti I h
  rwa [ht.eq, c.upperPolar_extent] at hup

private lemma extent_subset_of_upperPolar {I : A → X → Prop} {s : Set A} (hs : Order.IsExtent I s)
    {c : Concept A X I} (h : upperPolar I s ⊆ c.intent) : c.extent ⊆ s := by
  have hlow := lowerPolar_anti I h
  rwa [hs.eq, c.lowerPolar_intent] at hlow

private lemma subset_extent_of_upperPolar {I : A → X → Prop} {s : Set A} (hs : Order.IsExtent I s)
    {c : Concept A X I} (h : c.intent ⊆ upperPolar I s) : s ⊆ c.extent := by
  have hlow := lowerPolar_anti I h
  rwa [hs.eq, c.lowerPolar_intent] at hlow

private lemma interpLbl_update_feat [DecidableEq FeatLbl] {α : ObjLbl → A} {χ : FeatLbl → X}
    {s : PolaritySort} {u : s.Label ObjLbl FeatLbl} {x : FeatLbl}
    (hu : ¬ PolaritySort.hasFeatLbl x u) (x₀ : X) :
    PolaritySort.interpLbl α (Function.update χ x x₀) u = PolaritySort.interpLbl α χ u :=
  PolaritySort.interpLbl_congr (fun _ _ ↦ rfl)
    (fun y hy ↦ Function.update_of_ne (fun hEq : y = x ↦ hu (hEq ▸ hy)) x₀ χ)

private lemma interpLbl_update_obj [DecidableEq ObjLbl] {α : ObjLbl → A} {χ : FeatLbl → X}
    {s : PolaritySort} {u : s.Label ObjLbl FeatLbl} {a : ObjLbl}
    (hu : ¬ PolaritySort.hasObjLbl a u) (a₀ : A) :
    PolaritySort.interpLbl (Function.update α a a₀) χ u = PolaritySort.interpLbl α χ u :=
  PolaritySort.interpLbl_congr
    (fun b hb ↦ Function.update_of_ne (fun hEq : b = a ↦ hu (hEq ▸ hb)) a₀ α) (fun _ _ ↦ rfl)

section SoundHelpers

variable {F : EnrichedContext A X} {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}

private lemma validOn_map_right {δ₁ δ₂ : SeqItem ObjLbl FeatLbl PropVar}
    (himp : ∀ V α χ, δ₁.Sat F V α χ → δ₂.Sat F V α χ) (h : Sequent.ValidOn F Γ (δ₁ ::ₘ Δ)) :
    Sequent.ValidOn F Γ (δ₂ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  obtain ⟨δ, hδ, hSat⟩ := h V α χ hΓ
  rcases Multiset.mem_cons.mp hδ with rfl | hδΔ
  · exact himp V α χ hSat
  · exact False.elim (hΔ δ hδΔ hSat)

private lemma validOn_imp_right {γ δ₁ δ₂ : SeqItem ObjLbl FeatLbl PropVar}
    (himp : ∀ V α χ, γ.Sat F V α χ → δ₁.Sat F V α χ → δ₂.Sat F V α χ)
    (h : Sequent.ValidOn F Γ (δ₁ ::ₘ Δ)) : Sequent.ValidOn F (γ ::ₘ Γ) (δ₂ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  obtain ⟨δ, hδ, hSat⟩ := h V α χ hΓ.2
  rcases Multiset.mem_cons.mp hδ with rfl | hδΔ
  · exact himp V α χ hΓ.1 hSat
  · exact False.elim (hΔ δ hδΔ hSat)

private lemma validOn_map_left {γ₁ γ₂ : SeqItem ObjLbl FeatLbl PropVar}
    (himp : ∀ V α χ, γ₂.Sat F V α χ → γ₁.Sat F V α χ) (h : Sequent.ValidOn F (γ₁ ::ₘ Γ) Δ) :
    Sequent.ValidOn F (γ₂ ::ₘ Γ) Δ := by
  intro V α χ hΓ
  rw [Multiset.forall_mem_cons] at hΓ
  refine h V α χ ?_
  rw [Multiset.forall_mem_cons]
  exact ⟨himp V α χ hΓ.1, hΓ.2⟩

private lemma validOn_bin_right {δ₁ δ₂ δ : SeqItem ObjLbl FeatLbl PropVar}
    (hcomb : ∀ V α χ, δ₁.Sat F V α χ → δ₂.Sat F V α χ → δ.Sat F V α χ)
    (h₁ : Sequent.ValidOn F Γ (δ₁ ::ₘ Δ)) (h₂ : Sequent.ValidOn F Γ (δ₂ ::ₘ Δ)) :
    Sequent.ValidOn F Γ (δ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  obtain ⟨ξ₁, hξ₁, hSat₁⟩ := h₁ V α χ hΓ
  rcases Multiset.mem_cons.mp hξ₁ with rfl | hξ₁Δ
  · obtain ⟨ξ₂, hξ₂, hSat₂⟩ := h₂ V α χ hΓ
    rcases Multiset.mem_cons.mp hξ₂ with rfl | hξ₂Δ
    · exact hcomb V α χ hSat₁ hSat₂
    · exact False.elim (hΔ ξ₂ hξ₂Δ hSat₂)
  · exact False.elim (hΔ ξ₁ hξ₁Δ hSat₁)

private lemma validOn_modal_elim {γ δ₁ δ₂ : SeqItem ObjLbl FeatLbl PropVar}
    (hmod : ∀ V α χ, γ.Sat F V α χ → δ₁.Sat F V α χ → δ₂.Sat F V α χ)
    (h : Sequent.ValidOn F (γ ::ₘ Γ) (δ₁ ::ₘ δ₂ ::ₘ Δ)) :
    Sequent.ValidOn F (γ ::ₘ Γ) (δ₂ ::ₘ Δ) := by
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  obtain ⟨ξ, hξ, hSat⟩ := h V α χ hΓ
  rcases Multiset.mem_cons.mp hξ with rfl | hξ'
  · exact hmod V α χ (hΓ γ (Multiset.mem_cons_self _ _)) hSat
  · rcases Multiset.mem_cons.mp hξ' with rfl | hξΔ
    · exact hSat
    · exact False.elim (hΔ ξ hξΔ hSat)

private lemma sound_switchXA {x : FeatLbl} {a : ObjLbl} {φ ψ : Formula PropVar}
    (hFresh : Sequent.FeatFresh x Γ Δ)
    (ih : Sequent.ValidOn F (.featForm x ψ ::ₘ Γ) (.featForm x φ ::ₘ Δ)) :
    Sequent.ValidOn F (.objForm a φ ::ₘ Γ) (.objForm a ψ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_objForm_iff] at hΓ
  rw [SeqItem.sat_objForm_iff]
  refine Concept.intent_subset_intent_iff.mp (fun x₀ hx₀ ↦ ?_) hΓ.1
  simpa [EnrichedContext.coForces_iff] using
    ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ (by simpa [EnrichedContext.coForces_iff] using hx₀)

private lemma sound_switchAX {a : ObjLbl} {x : FeatLbl} {φ ψ : Formula PropVar}
    (hFresh : Sequent.ObjFresh a Γ Δ)
    (ih : Sequent.ValidOn F (.objForm a φ ::ₘ Γ) (.objForm a ψ ::ₘ Δ)) :
    Sequent.ValidOn F (.featForm x ψ ::ₘ Γ) (.featForm x φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_featForm_iff] at hΓ
  rw [SeqItem.sat_featForm_iff]
  refine Concept.intent_subset_intent_iff.mpr (fun a₀ ha₀ ↦ ?_) hΓ.1
  simpa [EnrichedContext.forces_iff] using
    ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ (by simpa [EnrichedContext.forces_iff] using ha₀)

private lemma sound_switchDia1 {R : RelExpr .feat .obj} (hR : R.IsSwitchXA)
    {b a : ObjLbl} {x : FeatLbl} {φ : Formula PropVar} (hFresh : Sequent.ObjFresh b Γ Δ)
    (hne : b ≠ a) (ih : Sequent.ValidOn F (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)) :
    Sequent.ValidOn F (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_featForm_iff] at hΓ
  simp only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, PolaritySort.interpLbl_obj]
  refine (mem_lowerPolar_singleton _).mp
    (intent_subset_of_lowerPolar ((hR.isICompatXA F).1 (α a)) (fun b₀ hb₀ ↦ ?_) hΓ.1)
  have hImp : (SeqItem.impRelXA R b a).Sat F V (Function.update α b b₀) χ := by
    rw [SeqItem.sat_impRelXA_iff, Function.update_self, Function.update_of_ne hne.symm]
    exact fun y hy ↦ hb₀ ((mem_lowerPolar_singleton _).mpr hy)
  simpa [EnrichedContext.forces_iff] using ih.forall_obj_imp hFresh hΓ.2 hΔ b₀ hImp

private lemma sound_switchDia2 {R : RelExpr .feat .obj} (hR : R.IsSwitchXA)
    {b a : ObjLbl} {x : FeatLbl} {φ : Formula PropVar} (hFresh : Sequent.ObjFresh b Γ Δ)
    (hne : b ≠ a) (ih : Sequent.ValidOn F (.objForm b φ ::ₘ Γ) (SeqItem.impRelXA R b a ::ₘ Δ)) :
    Sequent.ValidOn F (.rel R x a ::ₘ Γ) (.featForm x φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_rel] at hΓ
  rw [SeqItem.sat_featForm_iff]
  refine subset_intent_of_lowerPolar ((hR.isICompatXA F).1 (α a)) (fun b₀ hb₀ y hy ↦ ?_)
    ((mem_lowerPolar_singleton _).mpr hΓ.1)
  have hImp := ih.forall_obj_imp hFresh hΓ.2 hΔ b₀
    (by simpa [EnrichedContext.forces_iff] using hb₀)
  rw [SeqItem.sat_impRelXA_iff, Function.update_self, Function.update_of_ne hne.symm] at hImp
  exact hImp y ((mem_lowerPolar_singleton _).mp hy)

private lemma sound_switchBox1Inv {R : RelExpr .obj .feat} (hR : R.IsSwitchAX)
    {y x : FeatLbl} {a : ObjLbl} {φ : Formula PropVar} (hFresh : Sequent.FeatFresh y Γ Δ)
    (hne : y ≠ x) (ih : Sequent.ValidOn F (SeqItem.impRelAX R y x ::ₘ Γ) (.featForm y φ ::ₘ Δ)) :
    Sequent.ValidOn F (.objForm a φ ::ₘ Γ) (.rel R a x ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_objForm_iff] at hΓ
  simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, PolaritySort.interpLbl_feat]
  refine (mem_lowerPolar_singleton _).mp
    (extent_subset_of_upperPolar ((hR.isICompatAX F).1 (χ x)) (fun y₀ hy₀ ↦ ?_) hΓ.1)
  have hImp : (SeqItem.impRelAX R y x).Sat F V α (Function.update χ y y₀) := by
    rw [SeqItem.sat_impRelAX_iff, Function.update_self, Function.update_of_ne hne.symm]
    exact fun b hb ↦ hy₀ ((mem_lowerPolar_singleton _).mpr hb)
  simpa [EnrichedContext.coForces_iff] using ih.forall_feat_imp hFresh hΓ.2 hΔ y₀ hImp

private lemma sound_switchBox2Inv {R : RelExpr .obj .feat} (hR : R.IsSwitchAX)
    {y x : FeatLbl} {a : ObjLbl} {φ : Formula PropVar} (hFresh : Sequent.FeatFresh y Γ Δ)
    (hne : y ≠ x) (ih : Sequent.ValidOn F (.featForm y φ ::ₘ Γ) (SeqItem.impRelAX R y x ::ₘ Δ)) :
    Sequent.ValidOn F (.rel R a x ::ₘ Γ) (.objForm a φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_rel] at hΓ
  rw [SeqItem.sat_objForm_iff]
  refine subset_extent_of_upperPolar ((hR.isICompatAX F).1 (χ x)) (fun y₀ hy₀ b hb ↦ ?_)
    ((mem_lowerPolar_singleton _).mpr hΓ.1)
  have hImp := ih.forall_feat_imp hFresh hΓ.2 hΔ y₀
    (by simpa [EnrichedContext.coForces_iff] using hy₀)
  rw [SeqItem.sat_impRelAX_iff, Function.update_self, Function.update_of_ne hne.symm] at hImp
  exact hImp b ((mem_lowerPolar_singleton _).mp hb)

private lemma sound_switchRhd1 {R : RelExpr .obj .obj} (hR : R.IsSwitchAA)
    {y : FeatLbl} {c a : ObjLbl} {φ : Formula PropVar} (hFresh : Sequent.FeatFresh y Γ Δ)
    (ih : Sequent.ValidOn F (SeqItem.impRelAA R y a ::ₘ Γ) (.featForm y φ ::ₘ Δ)) :
    Sequent.ValidOn F (.objForm c φ ::ₘ Γ) (.rel R c a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_objForm_iff] at hΓ
  simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj]
  refine (mem_lowerPolar_singleton _).mp
    (extent_subset_of_upperPolar ((hR.isICompatAA F).1 (α a)) (fun y₀ hy₀ ↦ ?_) hΓ.1)
  have hImp : (SeqItem.impRelAA R y a).Sat F V α (Function.update χ y y₀) := by
    rw [SeqItem.sat_impRelAA_iff, Function.update_self]
    exact fun b hb ↦ hy₀ ((mem_lowerPolar_singleton _).mpr hb)
  simpa [EnrichedContext.coForces_iff] using ih.forall_feat_imp hFresh hΓ.2 hΔ y₀ hImp

private lemma sound_switchRhd2 {R : RelExpr .obj .obj} (hR : R.IsSwitchAA)
    {y : FeatLbl} {c a : ObjLbl} {φ : Formula PropVar} (hFresh : Sequent.FeatFresh y Γ Δ)
    (ih : Sequent.ValidOn F (.featForm y φ ::ₘ Γ) (SeqItem.impRelAA R y a ::ₘ Δ)) :
    Sequent.ValidOn F (.rel R c a ::ₘ Γ) (.objForm c φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_rel] at hΓ
  rw [SeqItem.sat_objForm_iff]
  refine subset_extent_of_upperPolar ((hR.isICompatAA F).1 (α a)) (fun y₀ hy₀ b hb ↦ ?_)
    ((mem_lowerPolar_singleton _).mpr hΓ.1)
  have hImp := ih.forall_feat_imp hFresh hΓ.2 hΔ y₀
    (by simpa [EnrichedContext.coForces_iff] using hy₀)
  rw [SeqItem.sat_impRelAA_iff, Function.update_self] at hImp
  exact hImp b ((mem_lowerPolar_singleton _).mp hb)

private lemma sound_switchRhd1Inv {R : RelExpr .obj .obj} {c a : ObjLbl} {y : FeatLbl}
    {φ : Formula PropVar} (hFresh : Sequent.ObjFresh c Γ Δ) (hne : c ≠ a)
    (ih : Sequent.ValidOn F (.objForm c φ ::ₘ Γ) (.rel R c a ::ₘ Δ)) :
    Sequent.ValidOn F (SeqItem.impRelAA R y a ::ₘ Γ) (.featForm y φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_impRelAA_iff] at hΓ
  rw [SeqItem.sat_featForm_iff, ← (F.eval V φ).upperPolar_extent]
  intro c₀ hc₀
  have hRel := ih.forall_obj_imp hFresh hΓ.2 hΔ c₀
    (by simpa [EnrichedContext.forces_iff] using hc₀)
  simp only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
    Function.update_of_ne hne.symm] at hRel
  exact hΓ.1 c₀ hRel

private lemma sound_switchRhd2Inv {R : RelExpr .obj .obj} {c a : ObjLbl} {y : FeatLbl}
    {φ : Formula PropVar} (hFresh : Sequent.ObjFresh c Γ Δ) (hne : c ≠ a)
    (ih : Sequent.ValidOn F (.rel R c a ::ₘ Γ) (.objForm c φ ::ₘ Δ)) :
    Sequent.ValidOn F (.featForm y φ ::ₘ Γ) (SeqItem.impRelAA R y a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_featForm_iff] at hΓ
  rw [SeqItem.sat_impRelAA_iff]
  intro c₀ hc₀
  have hSat : (SeqItem.rel R c a).Sat F V (Function.update α c c₀) χ := by
    simp [Function.update_of_ne hne.symm, hc₀]
  have hFor := ih.forall_obj_imp hFresh hΓ.2 hΔ c₀ hSat
  exact Concept.rel_extent_intent (by simpa [EnrichedContext.forces_iff] using hFor) hΓ.1

private lemma sound_pureSwitchIS {s₁ s₂ : PolaritySort} {T : RelExpr .feat s₁}
    {T' : RelExpr .feat s₂} (x : FeatLbl) (a : ObjLbl) (u : s₁.Label ObjLbl FeatLbl)
    (v : s₂.Label ObjLbl FeatLbl) (hFresh : Sequent.FeatFresh x Γ Δ)
    (hu : ¬ PolaritySort.hasFeatLbl x u) (hv : ¬ PolaritySort.hasFeatLbl x v)
    (ih : Sequent.ValidOn F (.rel T x u ::ₘ Γ) (.rel T' x v ::ₘ Δ)) :
    Sequent.ValidOn F (.rel (.comp .iRel T') a v ::ₘ Γ) (.rel (.comp .iRel T) a u ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  refine RelExpr.eval_comp_iRel_imp_of_forall F T T'
    (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun x₀ hx₀ ↦ ?_) (α a) hΓ.1
  simpa [interpLbl_update_feat hv x₀] using
    ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ (by simpa [interpLbl_update_feat hu x₀] using hx₀)

private lemma sound_pureSwitchISInv {s₁ s₂ : PolaritySort} {T : RelExpr .feat s₁}
    {T' : RelExpr .feat s₂} (hT' : T'.IsPureT) (a : ObjLbl) (x : FeatLbl)
    (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) (hFresh : Sequent.ObjFresh a Γ Δ)
    (hu : ¬ PolaritySort.hasObjLbl a u) (hv : ¬ PolaritySort.hasObjLbl a v)
    (ih : Sequent.ValidOn F (.rel (.comp .iRel T') a v ::ₘ Γ) (.rel (.comp .iRel T) a u ::ₘ Δ)) :
    Sequent.ValidOn F (.rel T x u ::ₘ Γ) (.rel T' x v ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  refine hT'.eval_imp_of_forall_comp_iRel F
    (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun a₀ ha₀ ↦ ?_) (χ x) hΓ.1
  have hPrem := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ (by
    simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
      interpLbl_update_obj hv a₀] using ha₀)
  simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_obj, Function.update_self,
    interpLbl_update_obj hu a₀] using hPrem

private lemma sound_pureSwitchJT {s₁ s₂ : PolaritySort} {S₁ : RelExpr .obj s₁}
    {S₂ : RelExpr .obj s₂} (a : ObjLbl) (x : FeatLbl) (u : s₁.Label ObjLbl FeatLbl)
    (v : s₂.Label ObjLbl FeatLbl) (hFresh : Sequent.ObjFresh a Γ Δ)
    (hu : ¬ PolaritySort.hasObjLbl a u) (hv : ¬ PolaritySort.hasObjLbl a v)
    (ih : Sequent.ValidOn F (.rel S₁ a u ::ₘ Γ) (.rel S₂ a v ::ₘ Δ)) :
    Sequent.ValidOn F (.rel (.comp .jRel S₂) x v ::ₘ Γ) (.rel (.comp .jRel S₁) x u ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  refine RelExpr.eval_comp_jRel_imp_of_forall F S₁ S₂
    (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun a₀ ha₀ ↦ ?_) (χ x) hΓ.1
  simpa [interpLbl_update_obj hv a₀] using
    ih.forall_obj_imp hFresh hΓ.2 hΔ a₀ (by simpa [interpLbl_update_obj hu a₀] using ha₀)

private lemma sound_pureSwitchJTInv {s₁ s₂ : PolaritySort} {S₁ : RelExpr .obj s₁}
    {S₂ : RelExpr .obj s₂} (hS₂ : S₂.IsPureS) (x : FeatLbl) (a : ObjLbl)
    (u : s₁.Label ObjLbl FeatLbl) (v : s₂.Label ObjLbl FeatLbl) (hFresh : Sequent.FeatFresh x Γ Δ)
    (hu : ¬ PolaritySort.hasFeatLbl x u) (hv : ¬ PolaritySort.hasFeatLbl x v)
    (ih : Sequent.ValidOn F (.rel (.comp .jRel S₂) x v ::ₘ Γ) (.rel (.comp .jRel S₁) x u ::ₘ Δ)) :
    Sequent.ValidOn F (.rel S₁ a u ::ₘ Γ) (.rel S₂ a v ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  refine hS₂.eval_imp_of_forall_comp_jRel F
    (PolaritySort.interpLbl α χ u) (PolaritySort.interpLbl α χ v) (fun x₀ hx₀ ↦ ?_) (α a) hΓ.1
  have hPrem := ih.forall_feat_imp hFresh hΓ.2 hΔ x₀ (by
    simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, Function.update_self,
      interpLbl_update_feat hv x₀] using hx₀)
  simpa only [SeqItem.sat_rel, PolaritySort.interpLbl_feat, Function.update_self,
    interpLbl_update_feat hu x₀] using hPrem

private lemma sound_switchDia1Inv {R : RelExpr .feat .obj} {x : FeatLbl} {b a : ObjLbl}
    {φ : Formula PropVar} (hFresh : Sequent.FeatFresh x Γ Δ)
    (ih : Sequent.ValidOn F (.featForm x φ ::ₘ Γ) (.rel R x a ::ₘ Δ)) :
    Sequent.ValidOn F (SeqItem.impRelXA R b a ::ₘ Γ) (.objForm b φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_impRelXA_iff] at hΓ
  rw [SeqItem.sat_objForm_iff, ← (F.eval V φ).lowerPolar_intent]
  intro y hy
  have hRel := ih.forall_feat_imp hFresh hΓ.2 hΔ y
    (by simpa [EnrichedContext.coForces_iff] using hy)
  exact hΓ.1 y (by simpa using hRel)

private lemma sound_switchBox1 {R : RelExpr .obj .feat} {a : ObjLbl} {y x : FeatLbl}
    {φ : Formula PropVar} (hFresh : Sequent.ObjFresh a Γ Δ)
    (ih : Sequent.ValidOn F (.objForm a φ ::ₘ Γ) (.rel R a x ::ₘ Δ)) :
    Sequent.ValidOn F (SeqItem.impRelAX R y x ::ₘ Γ) (.featForm y φ ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons, SeqItem.sat_impRelAX_iff] at hΓ
  rw [SeqItem.sat_featForm_iff, ← (F.eval V φ).upperPolar_extent]
  intro a₀ ha₀
  have hRel := ih.forall_obj_imp hFresh hΓ.2 hΔ a₀
    (by simpa [EnrichedContext.forces_iff] using ha₀)
  exact hΓ.1 a₀ (by simpa using hRel)

end SoundHelpers

/-- Soundness of the relational labelled calculus $\mathbf{R.L}\Sigma$ with respect to any enriched
formal context `F` satisfying all first-order correspondents of `S`. -/
theorem sound {F : EnrichedContext A X} {S : Set ExtensionAxiom}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLDerives S Γ Δ)
    (hS : ∀ ax ∈ S, F.SatisfiesExtAxiom ax) :
    Sequent.ValidOn F Γ Δ := by
  classical
  induction h with
  | idObj Γ Δ a p | idFeat Γ Δ a p =>
    exact Sequent.ValidOn.id_mem (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
  | botR Γ Δ x =>
    exact Sequent.validOn_cons_right_of_imp fun V _ χ _ _ ↦ F.coForces_bot V (χ x)
  | topR Γ Δ a =>
    exact Sequent.validOn_cons_right_of_imp fun V α _ _ _ ↦ F.forces_top V (α a)
  | wkL γ _ ih => exact ih.wk_left γ
  | wkR δ _ ih => exact ih.wk_right δ
  | cutObj _ _ _ _ ih₁ ih₂ | cutFeat _ _ _ _ ih₁ ih₂ => exact ih₁.cut ih₂
  | switchXA _ _ _ _ hFresh _ ih => exact sound_switchXA hFresh ih
  | switchAX _ _ _ _ hFresh _ ih => exact sound_switchAX hFresh ih
  | switchDia1 hR _ _ _ _ hFresh hne _ ih => exact sound_switchDia1 hR hFresh hne ih
  | switchDia1Inv _ _ _ _ _ hFresh _ ih => exact sound_switchDia1Inv hFresh ih
  | switchDia2 hR _ _ _ _ hFresh hne _ ih => exact sound_switchDia2 hR hFresh hne ih
  | switchDia2Inv _ x b a φ hFresh _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons, SeqItem.sat_objForm_iff] at hΓ
    rw [SeqItem.sat_impRelXA_iff]
    intro y hy
    have hCo := ih.forall_feat_imp hFresh hΓ.2 hΔ y (by simpa using hy)
    exact Concept.rel_extent_intent hΓ.1 (by simpa [EnrichedContext.coForces_iff] using hCo)
  | switchBox1 _ _ _ _ _ hFresh _ ih => exact sound_switchBox1 hFresh ih
  | switchBox1Inv hR _ _ _ _ hFresh hne _ ih => exact sound_switchBox1Inv hR hFresh hne ih
  | switchBox2 _ a y x φ hFresh _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [Multiset.forall_mem_cons, SeqItem.sat_featForm_iff] at hΓ
    rw [SeqItem.sat_impRelAX_iff]
    intro b hb
    have hFor := ih.forall_obj_imp hFresh hΓ.2 hΔ b (by simpa using hb)
    exact Concept.rel_extent_intent (by simpa [EnrichedContext.forces_iff] using hFor) hΓ.1
  | switchBox2Inv hR _ _ _ _ hFresh hne _ ih => exact sound_switchBox2Inv hR hFresh hne ih
  | switchRhd1 hR _ _ _ _ hFresh _ ih => exact sound_switchRhd1 hR hFresh ih
  | switchRhd1Inv _ _ _ _ _ hFresh hne _ ih => exact sound_switchRhd1Inv hFresh hne ih
  | switchRhd2 hR _ _ _ _ hFresh _ ih => exact sound_switchRhd2 hR hFresh ih
  | switchRhd2Inv _ _ _ _ _ hFresh hne _ ih => exact sound_switchRhd2Inv hFresh hne ih
  | approxX x a φ hFresh _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_objForm_iff, ← (F.eval V φ).lowerPolar_intent]
    intro x₀ hx₀
    simpa using ih.forall_feat_imp hFresh hΓ hΔ x₀
      (by simpa [EnrichedContext.coForces_iff] using hx₀)
  | approxA a x φ hFresh _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    rw [SeqItem.sat_featForm_iff, ← (F.eval V φ).upperPolar_extent]
    intro a₀ ha₀
    simpa using ih.forall_obj_imp hFresh hΓ hΔ a₀
      (by simpa [EnrichedContext.forces_iff] using ha₀)
  | pureSwitchIS _ _ x a u v hFresh hu hv _ ih =>
    exact sound_pureSwitchIS x a u v hFresh hu hv ih
  | pureSwitchISInv _ hT' a x u v hFresh hu hv _ ih =>
    exact sound_pureSwitchISInv hT' a x u v hFresh hu hv ih
  | pureSwitchJT _ _ a x u v hFresh hu hv _ ih =>
    exact sound_pureSwitchJT a x u v hFresh hu hv ih
  | pureSwitchJTInv _ hS₂ x a u v hFresh hu hv _ ih =>
    exact sound_pureSwitchJTInv hS₂ x a u v hFresh hu hv ih
  | idIJR hS₁ a u _ ih =>
    exact validOn_map_right
      (fun V α χ h ↦ (SeqItem.sat_rel_comp_iRel_jRel_iff F V α χ hS₁ a u).mpr h) ih
  | idJIR hT x u _ ih =>
    exact validOn_map_right
      (fun V α χ h ↦ (SeqItem.sat_rel_comp_jRel_iRel_iff F V α χ hT x u).mpr h) ih
  | idIJL hS₁ a u _ ih =>
    exact validOn_map_left
      (fun V α χ h ↦ (SeqItem.sat_rel_comp_iRel_jRel_iff F V α χ hS₁ a u).mp h) ih
  | idJIL hT x u _ ih =>
    exact validOn_map_left
      (fun V α χ h ↦ (SeqItem.sat_rel_comp_jRel_iRel_iff F V α χ hT x u).mp h) ih
  | adjDiaBlackBox _ _ _ ih | adjDiaBlackBoxInv _ _ _ ih | adjBlackDiaBox _ _ _ ih
  | adjBlackDiaBoxInv _ _ _ ih | adjRhdBlackRhd _ _ _ ih | adjRhdBlackRhdInv _ _ _ ih =>
    exact validOn_map_right (fun _ _ _ h ↦ by simpa using h) ih
  | andL a φ ψ _ ih =>
    intro V α χ hΓ
    rw [Multiset.forall_mem_cons] at hΓ
    have hAnd : F.Forces V (α a) φ ∧ F.Forces V (α a) ψ := by simpa using hΓ.1
    refine ih V α χ ?_
    rw [Multiset.forall_mem_cons, Multiset.forall_mem_cons]
    exact ⟨by simpa using hAnd.1, by simpa using hAnd.2, hΓ.2⟩
  | andR a φ ψ _ _ ih₁ ih₂ =>
    exact validOn_bin_right (fun _ _ _ h₁ h₂ ↦ by simp_all) ih₁ ih₂
  | orL x φ ψ _ _ ih₁ ih₂ =>
    exact validOn_bin_right (fun _ _ _ h₁ h₂ ↦ by simp_all) ih₁ ih₂
  | orR x φ ψ _ ih =>
    intro V α χ hΓ
    rw [Multiset.forall_mem_cons] at hΓ
    have hOr : F.CoForces V (χ x) φ ∧ F.CoForces V (χ x) ψ := by simpa using hΓ.1
    refine ih V α χ ?_
    rw [Multiset.forall_mem_cons, Multiset.forall_mem_cons]
    exact ⟨by simpa using hOr.1, by simpa using hOr.2, hΓ.2⟩
  | boxL a x φ _ ih =>
    exact validOn_modal_elim (fun _ _ _ hBox hx ↦ by
      simp only [SeqItem.sat_objForm, SeqItem.sat_featForm, SeqItem.sat_rel,
        PolaritySort.interpLbl_obj, PolaritySort.interpLbl_feat,
        EnrichedContext.forces_box] at hBox hx ⊢
      exact hBox _ hx) ih
  | boxR x a φ hFresh _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    simp only [SeqItem.sat_objForm, EnrichedContext.forces_box]
    exact fun x₀ hx₀ ↦ by simpa using ih.forall_feat_imp hFresh hΓ hΔ x₀ (by simpa using hx₀)
  | diaL a x φ hFresh _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    simp only [SeqItem.sat_featForm, EnrichedContext.coForces_dia]
    exact fun a₀ ha₀ ↦ by simpa using ih.forall_obj_imp hFresh hΓ hΔ a₀ (by simpa using ha₀)
  | diaR x a φ _ ih =>
    exact validOn_modal_elim (fun _ _ _ hDia ha ↦ by
      simp only [SeqItem.sat_featForm, SeqItem.sat_objForm, SeqItem.sat_rel,
        PolaritySort.interpLbl_feat, PolaritySort.interpLbl_obj,
        EnrichedContext.coForces_dia] at hDia ha ⊢
      exact hDia _ ha) ih
  | rhdL a b φ _ ih =>
    exact validOn_modal_elim (fun _ _ _ hRhd hb ↦ by
      simp only [SeqItem.sat_objForm, SeqItem.sat_rel, PolaritySort.interpLbl_obj,
        EnrichedContext.forces_rhd] at hRhd hb ⊢
      exact hRhd _ hb) ih
  | rhdR b a φ hFresh hne _ ih =>
    refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
    simp only [SeqItem.sat_objForm, EnrichedContext.forces_rhd]
    intro b₀ hb₀
    have hRel := ih.forall_obj_imp hFresh hΓ hΔ b₀ (by simpa using hb₀)
    simpa [Function.update_of_ne hne.symm] using hRel
  | extBoxRefl h a x _ ih =>
    refine validOn_map_right (fun _ α χ hSat ↦ ?_) ih
    simpa using hS .boxRefl h (α a) (χ x) (by simpa using hSat)
  | extDiaRefl h x a _ ih =>
    refine validOn_map_right (fun _ α χ hSat ↦ ?_) ih
    simpa using hS .diaRefl h (χ x) (α a) (by simpa using hSat)
  | extBoxDiaSymm h x a _ ih =>
    refine validOn_map_right (fun _ α χ hSat ↦ ?_) ih
    simpa using hS .boxDiaSymm h (χ x) (α a) (by simpa using hSat)
  | extDiaBoxSymm h x a _ ih =>
    refine validOn_map_right (fun _ α χ hSat ↦ ?_) ih
    simpa using hS .diaBoxSymm h (χ x) (α a) (by simpa using hSat)
  | extBoxTrans h a z x _ ih =>
    refine validOn_imp_right (fun V α χ hImp hSat ↦ ?_) ih
    rw [SeqItem.sat_impRelAX_iff] at hImp
    simpa using hS .boxTrans h (α a) (χ x) (by simpa using hSat)
      (fun b hb ↦ hImp b ((mem_lowerPolar_singleton _).mp hb))
  | extDiaTrans h x b a _ ih =>
    refine validOn_imp_right (fun V α χ hImp hSat ↦ ?_) ih
    rw [SeqItem.sat_impRelXA_iff] at hImp
    simpa using hS .diaTrans h (χ x) (α a) (by simpa using hSat)
      (fun y hy ↦ hImp y ((mem_lowerPolar_singleton _).mp hy))
  | extRhdSymm h a b _ ih =>
    refine validOn_map_right (fun _ α _ hSat ↦ ?_) ih
    simpa using (congrFun (congrFun (hS .rhdSymm h) (α a)) (α b)).mp (by simpa using hSat)

/-- Soundness of the basic relational labelled calculus $\mathbf{R.L}$ with respect to all enriched
formal contexts. -/
theorem sound_basic {F : EnrichedContext A X}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLBasicDerives Γ Δ) :
    Sequent.ValidOn F Γ Δ :=
  h.sound (fun _ hs ↦ False.elim hs)

/-- Formula-sequent soundness of $\mathbf{R.L}\Sigma$: if `{a : φ} ⊢ {a : ψ}` is derivable in
`RLDerives S`, then `φ ⊢ ψ` is valid on every enriched formal context satisfying `S`. -/
theorem validOnFrame {F : EnrichedContext A X} {S : Set ExtensionAxiom} {a : ObjLbl}
    {φ ψ : Formula PropVar} (h : RLDerives (FeatLbl := FeatLbl) S {.objForm a φ} {.objForm a ψ})
    (hS : ∀ ax ∈ S, F.SatisfiesExtAxiom ax) :
    F.ValidOnFrame φ ψ :=
  (Sequent.validOn_singleton_objForm_iff (FeatLbl := FeatLbl) F a φ ψ).mp (h.sound hS)

/-- Formula-sequent soundness of $\mathbf{R.L}$: if `{a : φ} ⊢ {a : ψ}` is derivable in
`RLBasicDerives`, then `φ ⊢ ψ` is valid on every enriched formal context. -/
theorem validOnFrame_basic {F : EnrichedContext A X} {a : ObjLbl} {φ ψ : Formula PropVar}
    (h : RLBasicDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a ψ}) :
    F.ValidOnFrame φ ψ :=
  h.validOnFrame (fun _ hs ↦ False.elim hs)

end Soundness

end RLDerives

section SwitchCompatibility

/-- Converse characterization for the first $I$-compatibility half on an arbitrary polarity
`(A, X, I)` and binary relation `RBox : A → X → Prop`: every singleton lower polar
`lowerPolar RBox {x}` is an $I$-extent iff the semantic switch schema $S_{x\Box a}$ holds over all
subset pairs `(B, upperPolar I B)`. -/
theorem isExtent_lowerPolar_iff_switchBox_left {A : Type u} {X : Type v}
    (I RBox : A → X → Prop) :
    (∀ x : X, Order.IsExtent I (lowerPolar RBox {x})) ↔
      ∀ (B : Set A) (x : X),
        (∀ y : X, (∀ b : A, RBox b x → I b y) → y ∈ upperPolar I B) →
        ∀ a ∈ B, RBox a x := by
  constructor
  · intro hCompat B x hPrem a ha
    have hup : upperPolar I (lowerPolar RBox {x}) ⊆ upperPolar I B :=
      fun y hy ↦ hPrem y (fun b hb ↦ hy ((mem_lowerPolar_singleton _).mpr hb))
    have hlow := lowerPolar_anti I hup
    rw [(hCompat x).eq] at hlow
    exact (mem_lowerPolar_singleton _).mp (hlow (subset_lowerPolar_upperPolar I B ha))
  · intro hSchema x
    rw [Order.isExtent_iff]
    refine Set.Subset.antisymm (fun a ha ↦ ?_) (subset_lowerPolar_upperPolar I _)
    rw [mem_lowerPolar_singleton]
    refine hSchema (lowerPolar I (upperPolar I (lowerPolar RBox {x}))) x (fun y hy ↦ ?_) a ha
    rw [upperPolar_lowerPolar_upperPolar I]
    exact fun b hb ↦ hy b ((mem_lowerPolar_singleton _).mp hb)

/-- Converse characterization for the second $I$-compatibility half on an arbitrary polarity
`(A, X, I)` and binary relation `RBox : A → X → Prop`: every singleton upper polar
`upperPolar RBox {a}` is an $I$-intent iff the semantic switch schema $S_{a\Box x}$ holds over all
subset pairs `(lowerPolar I Y, Y)`. -/
theorem isIntent_upperPolar_iff_switchBox_right {A : Type u} {X : Type v}
    (I RBox : A → X → Prop) :
    (∀ a : A, Order.IsIntent I (upperPolar RBox {a})) ↔
      ∀ (Y : Set X) (a : A),
        (∀ b : A, (∀ y : X, RBox a y → I b y) → b ∈ lowerPolar I Y) →
        ∀ x ∈ Y, RBox a x := by
  constructor
  · intro hCompat Y a hPrem x hx
    have hlow : lowerPolar I (upperPolar RBox {a}) ⊆ lowerPolar I Y :=
      fun b hb ↦ hPrem b (fun y hy ↦ hb ((mem_upperPolar_singleton _).mpr hy))
    have hup := upperPolar_anti I hlow
    rw [(hCompat a).eq] at hup
    exact (mem_upperPolar_singleton _).mp (hup (subset_upperPolar_lowerPolar I Y hx))
  · intro hSchema a
    rw [Order.isIntent_iff]
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_upperPolar_lowerPolar I _)
    rw [mem_upperPolar_singleton]
    refine hSchema (upperPolar I (lowerPolar I (upperPolar RBox {a}))) a (fun b hb ↦ ?_) x hx
    rw [lowerPolar_upperPolar_lowerPolar I]
    exact fun y hy ↦ hb y ((mem_upperPolar_singleton _).mp hy)

/-- Full converse characterization of $I$-compatibility (`IsICompatAX I RBox`) on an arbitrary
pre-enriched polarity `(A, X, I)` via the pair of $\Box$-switch schemas. -/
theorem isICompatAX_iff_switchBox_schemas {A : Type u} {X : Type v}
    (I RBox : A → X → Prop) :
    IsICompatAX I RBox ↔
      (∀ (B : Set A) (x : X),
        (∀ y : X, (∀ b : A, RBox b x → I b y) → y ∈ upperPolar I B) →
        ∀ a ∈ B, RBox a x) ∧
      (∀ (Y : Set X) (a : A),
        (∀ b : A, (∀ y : X, RBox a y → I b y) → b ∈ lowerPolar I Y) →
        ∀ x ∈ Y, RBox a x) :=
  and_congr (isExtent_lowerPolar_iff_switchBox_left I RBox)
    (isIntent_upperPolar_iff_switchBox_right I RBox)

end SwitchCompatibility

end Papers.arxiv_2401_10143
