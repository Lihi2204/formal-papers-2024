module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schlögl, Roman Kuznets, Giorgio
   Cignarale, "Consistent Update Synthesis via Privatized Beliefs", arXiv:2406.10010 (v1),
   https://arxiv.org/abs/2406.10010v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10010.Preliminaries
public import Papers.arxiv_2406_10010.SynthModel
public import Papers.arxiv_2406_10010.SynthTrees

/-!
# Main Theorems of Consistent Update Synthesis (`arXiv:2406.10010v1`, Section 3)

This module proves all main theorems and corollaries of Section 3 of
Schlögl–Kuznets–Cignarale, *Consistent Update Synthesis via Privatized Beliefs*
(`arXiv:2406.10010v1`): update synthesis success, minimal belief change via $\top$-shape and
independence, consistency preservation across arbitrary modality sequences, and idempotence of
the synthesized pointed action model $(\mathcal{U}_\varphi, 0)$.

## Main declarations

- `Papers.arxiv_2406_10010.synthActionPre_root_satisfies`,
  `Papers.arxiv_2406_10010.pointedUpdate_synth_satisfies`,
  `Papers.arxiv_2406_10010.update_synth_success`: definedness of the pointed update
  $\mathcal{M} \odot \mathcal{U}_\varphi, (w, 0)$ and satisfaction of $\varphi$
  (`thm:update_synth_succ`).
- `Papers.arxiv_2406_10010.topShape_satisfies_iff`,
  `Papers.arxiv_2406_10010.update_synth_minimality`: preservation of $\top$-shape and
  independent formulas under pointed update (`thm:minimalityr`).
- `Papers.arxiv_2406_10010.NoPropComponent`,
  `Papers.arxiv_2406_10010.IsTopConjunctAt`,
  `Papers.arxiv_2406_10010.HasPropComponentAt`,
  `Papers.arxiv_2406_10010.minimality_cor_not_mem_targetAgents`,
  `Papers.arxiv_2406_10010.minimality_cor_no_prop_component`: belief invariance for
  non-target agents and target agents without propositional components (`cor:minim`).
- `Papers.arxiv_2406_10010.boxSeq`, `Papers.arxiv_2406_10010.diamondPreSeqAt`,
  `Papers.arxiv_2406_10010.diamondPreSeq`,
  `Papers.arxiv_2406_10010.diamondPreSeq_satisfies_iff_not_boxSeq_bot`,
  `Papers.arxiv_2406_10010.consistency_cor_preserved`,
  `Papers.arxiv_2406_10010.consistency_cor_prop_part`: consistency preservation theorem and
  corollaries (`thm:minimality`).
- `Papers.arxiv_2406_10010.synth_action_idempotent`: idempotence of the synthesized pointed
  action model $(\mathcal{U}_\varphi, 0)$ (`thm:synth_ac_idempotent`).

## Source correspondence

- `main.tex`:
  `synthActionPre_root_satisfies`, `pointedUpdate_synth_satisfies`, `update_synth_success`.
- `main.tex`:
  `topShape_satisfies_iff`, `update_synth_minimality`.
- `main.tex`:
  `NoPropComponent`, `IsTopConjunctAt`, `minimality_cor_not_mem_targetAgents`,
  `minimality_cor_no_prop_component`.
- `main.tex` (`\label{thm:minimality}` and consistency corollary):
  `boxSeq`, `diamondPreSeqAt`, `diamondPreSeq`, `diamondPreSeq_satisfies_iff_not_boxSeq_bot`,
  `consistency_cor_preserved`, `consistency_cor_prop_part`.
- `main.tex`:
  `synth_action_idempotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_10010

open MultiModal

universe u v w

section UpdateSynthesisSuccess

variable {I : Type u} {P : Type v} {W : Type w}

/-- The root event `SynthEvent.root` (`0`) has precondition `.top`, so its precondition is
satisfied at every world of every Kripke model (`thm:update_synth_succ`). -/
theorem synthActionPre_root_satisfies {φ : Formula I P} (v : DBIView I P φ)
    (R : I → SetRel W W) (V : P → Set W) (w : W) :
    (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w := by
  simp [synthActionPre_root]

private theorem pointedUpdate_bisimilarBetween_reanchor
    {R : I → SetRel W W} {V : P → Set W} {E : Type*} {Q : I → SetRel E E}
    {pre : E → Formula I P} {w₀ : W} {α₀ : E} {hw₀ : (pre α₀).KripkeSatisfies R V w₀}
    (x : PointedUpdateWorld R V Q pre w₀ α₀ hw₀) {β : E}
    (hx : x.1.1.2 = β) (hu : (pre β).KripkeSatisfies R V x.1.1.1) :
    BisimilarBetween
      (pointedUpdateRel R V Q pre w₀ α₀ hw₀) (pointedUpdateVal R V Q pre w₀ α₀ hw₀) x
      (pointedUpdateRel R V Q pre x.1.1.1 β hu)
      (pointedUpdateVal R V Q pre x.1.1.1 β hu)
      (pointedUpdatePoint x.1.1.1 β hu) := by
  have hpt : x.1 = prodUpdatePoint x.1.1.1 β hu := Subtype.ext (Prod.ext rfl hx)
  have h := (pointedUpdate_bisimilarBetween_prodUpdate (Q := Q) hu).symm
  rw [← hpt] at h
  exact (pointedUpdate_bisimilarBetween_prodUpdate_world x).trans h

/-- For any DBI normal formula `φ`, `DBIView` witness `v`, and Kripke model `(R, V, w)`,
the pointed update at `(w, .root)` satisfies `φ` (`thm:update_synth_succ`). -/
theorem pointedUpdate_synth_satisfies {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} (w : W)
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w) :
    φ.KripkeSatisfies
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdatePoint w SynthEvent.root hw) := by
  induction v generalizing w with
  | @boxProp i ξ hξ =>
    rw [Formula.kripkeSatisfies_box]
    intro x hx
    obtain ⟨_, hrel⟩ := mem_pointedUpdateRel_iff.mp hx
    rcases (mem_synthActionRel_boxProp_root_iff hξ i x.1.1.2).mp hrel with
        ⟨_, hnode⟩ | ⟨hne, _⟩
    · have hpre : ξ.KripkeSatisfies R V x.1.1.1 := by
        simpa [hnode] using x.1.2
      exact (pointedUpdate_satisfies_iff_of_isPropositional x hξ).mpr hpre
    · exact False.elim (hne rfl)
  | @boxSub i ψ v' ih =>
    obtain ⟨hψ, hi⟩ := isDBINormal_boxSub hφ v'
    rw [Formula.kripkeSatisfies_box]
    intro x hx
    obtain ⟨_, hrel⟩ := mem_pointedUpdateRel_iff.mp hx
    rcases (mem_synthActionRel_boxSub_root_iff v' i x.1.1.2).mp hrel with
        ⟨_, hnode⟩ | ⟨hne, _⟩
    · have hpre : (synthActionPre (.node (.boxSubTop (i := i) v'))).KripkeSatisfies
          R V x.1.1.1 := by
        simp [synthActionPre_boxSubTop]
      have hroot := synthActionPre_root_satisfies v' R V x.1.1.1
      have hre := pointedUpdate_bisimilarBetween_reanchor x hnode hpre
      have hgrp := pointedUpdate_groupBisimilarBetween
        (GroupBisimilarBetween.refl {j : I | j ≠ i} R V x.1.1.1)
        (synthAction_boxSub_groupBisimilar v') hpre hroot
      have hgb := GroupBisimilarBetween.trans_left hre hgrp
      have hsub : targetAgents ψ ⊆ {j : I | j ≠ i} := fun j hj heq ↦ hi (heq ▸ hj)
      exact (GroupBisimilarBetween.satisfies_of_isDBINormal hgb hψ hsub).mpr
        (ih hψ x.1.1.1 hroot)
    · exact False.elim (hne rfl)
  | @boxAnd i ξ ψ hξ v' ih =>
    obtain ⟨hψ, hi⟩ := isDBINormal_boxAnd hφ hξ v'
    rw [Formula.kripkeSatisfies_box]
    intro x hx
    obtain ⟨_, hrel⟩ := mem_pointedUpdateRel_iff.mp hx
    rcases (mem_synthActionRel_boxAnd_root_iff hξ v' i x.1.1.2).mp hrel with
        ⟨_, hnode⟩ | ⟨hne, _⟩
    · have hξsat : ξ.KripkeSatisfies R V x.1.1.1 := by
        simpa [hnode] using x.1.2
      have hpre : (synthActionPre (.node (.boxAndTop (i := i) hξ v'))).KripkeSatisfies
          R V x.1.1.1 := by
        simpa [synthActionPre_boxAndTop] using hξsat
      have hroot := synthActionPre_root_satisfies v' R V x.1.1.1
      have hre := pointedUpdate_bisimilarBetween_reanchor x hnode hpre
      have hgrp := pointedUpdate_groupBisimilarBetween
        (GroupBisimilarBetween.refl {j : I | j ≠ i} R V x.1.1.1)
        (synthAction_boxAnd_groupBisimilar hξ v') hpre hroot
      have hgb := GroupBisimilarBetween.trans_left hre hgrp
      have hsub : targetAgents ψ ⊆ {j : I | j ≠ i} := fun j hj heq ↦ hi (heq ▸ hj)
      refine Formula.kripkeSatisfies_and.mpr ⟨?_, ?_⟩
      · exact (pointedUpdate_satisfies_iff_of_isPropositional x hξ).mpr hξsat
      · exact (GroupBisimilarBetween.satisfies_of_isDBINormal hgb hψ hsub).mpr
          (ih hψ x.1.1.1 hroot)
    · exact False.elim (hne rfl)
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨hψ, hθ, _⟩ := isDBINormal_and_iff.mp hφ
    have hw₁ := synthActionPre_root_satisfies v₁ R V w
    have hw₂ := synthActionPre_root_satisfies v₂ R V w
    have hgb₁ := pointedUpdate_groupBisimilarBetween
      (GroupBisimilarBetween.refl (targetAgents _) R V w)
      (synthAction_and_left_groupBisimilar hφ v₁ v₂) hw hw₁
    have hgb₂ := pointedUpdate_groupBisimilarBetween
      (GroupBisimilarBetween.refl (targetAgents _) R V w)
      (synthAction_and_right_groupBisimilar hφ v₁ v₂) hw hw₂
    refine Formula.kripkeSatisfies_and.mpr ⟨?_, ?_⟩
    · exact (GroupBisimilarBetween.satisfies_of_isDBINormal hgb₁ hψ Set.Subset.rfl).mpr
        (ih₁ hψ w hw₁)
    · exact (GroupBisimilarBetween.satisfies_of_isDBINormal hgb₂ hθ Set.Subset.rfl).mpr
        (ih₂ hθ w hw₂)

/-- Update synthesis success (`thm:update_synth_succ`): for any DBI normal formula `φ`
(`v : DBIView I P φ`) and pointed Kripke model `(R, V, w)`, the pointed update with
`(synthActionRel v, synthActionPre, .root)` is defined and satisfies `φ`. -/
theorem update_synth_success {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ)
    (R : I → SetRel W W) (V : P → Set W) (w : W) :
    ∃ hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w,
      φ.KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdatePoint w SynthEvent.root hw) :=
  ⟨synthActionPre_root_satisfies v R V w,
   pointedUpdate_synth_satisfies hφ v w (synthActionPre_root_satisfies v R V w)⟩

end UpdateSynthesisSuccess

section MinimalityAndTopShape

variable {I : Type u} {P : Type v} {W : Type w}

/-- General $\top$-shape invariance lemma (`thm:minimalityr`): if `θ` is in $\top$-shape
w.r.t. the event component `x.1.1.2` of a world `x` in the pointed update, then satisfaction
of `θ` at `x` coincides with satisfaction at `x.1.1.1` in the original model `(R, V)`. -/
theorem topShape_satisfies_iff {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ)
    {R : I → SetRel W W} {V : P → Set W} {w₀ : W} {α₀ : SynthEvent v}
    {hw₀ : (synthActionPre α₀).KripkeSatisfies R V w₀}
    (x : PointedUpdateWorld R V (synthActionRel v) synthActionPre w₀ α₀ hw₀)
    {θ : Formula I P} (htop : HasTopShape v x.1.1.2 θ) :
    θ.KripkeSatisfies
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w₀ α₀ hw₀)
      (pointedUpdateVal R V (synthActionRel v) synthActionPre w₀ α₀ hw₀) x ↔
    θ.KripkeSatisfies R V x.1.1.1 := by
  induction θ generalizing x with
  | bot => simp
  | var p => simp [mem_pointedUpdateVal_iff]
  | neg θ ih =>
    simp [ih x (hasTopShape_neg_iff v x.1.1.2 θ |>.mp htop)]
  | and θ₁ θ₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := (hasTopShape_and_iff v x.1.1.2 θ₁ θ₂).mp htop
    simp [ih₁ x h₁, ih₂ x h₂]
  | box i η ih =>
    classical
    obtain ⟨_, htop_next⟩ := (hasTopShape_box_iff hφ v x.1.1.2 i η).mp htop
    have hpre_next : synthActionPre (synthNext v i x.1.1.2) = .top :=
      hasTopShape_pre_eq_top htop_next
    simp only [Formula.kripkeSatisfies_box]
    constructor
    · intro hL u hRu
      have hsat : (synthActionPre (synthNext v i x.1.1.2)).KripkeSatisfies R V u := by
        rw [hpre_next]; simp
      have hstep := synthNext_mem_synthActionRel v i x.1.1.2
      let y : PointedUpdateWorld R V (synthActionRel v) synthActionPre w₀ α₀ hw₀ :=
        ⟨⟨(u, synthNext v i x.1.1.2), hsat⟩, PointedUpdateReachable.step i x.2 hRu hstep⟩
      have hxy :
          (x, y) ∈ pointedUpdateRel R V (synthActionRel v) synthActionPre w₀ α₀ hw₀ i :=
        ⟨hRu, hstep⟩
      exact (ih y htop_next).mp (hL y hxy)
    · intro hR y hxy
      obtain ⟨hRu, hQ⟩ := mem_pointedUpdateRel_iff.mp hxy
      have hy_snd : y.1.1.2 = synthNext v i x.1.1.2 :=
        (mem_synthActionRel_iff hφ v i x.1.1.2 y.1.1.2).mp hQ
      exact (ih y (hy_snd ▸ htop_next)).mpr (hR y.1.1.1 hRu)

/-- Update synthesis minimality (`thm:minimalityr`): every formula `θ` independent of `φ`
has identical truth value before and after pointed update with `U_φ`. -/
theorem update_synth_minimality {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ)
    {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {θ : Formula I P} (htop : IsIndependent v θ) :
    θ.KripkeSatisfies R V w ↔
      θ.KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdatePoint w SynthEvent.root hw) :=
  (topShape_satisfies_iff hφ v (pointedUpdatePoint w SynthEvent.root hw) htop).symm

/-- Every formula `σ` is in $\top$-shape w.r.t. the status-quo event `SynthEvent.sink` (`-1`). -/
theorem hasTopShape_sink {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ)
    (σ : Formula I P) : HasTopShape v .sink σ := by
  classical
  rw [hasTopShape_iff_synthWalkEnd hφ v .sink σ]
  intro s _
  simp [synthWalkEnd_sink, synthActionPre_sink]

/-- Every purely propositional formula `χ` is in $\top$-shape w.r.t. any event `α₀` having
precondition `.top`. -/
theorem hasTopShape_of_isPropositional {φ : Formula I P} (v : DBIView I P φ)
    {α₀ : SynthEvent v} (hpre : synthActionPre α₀ = .top)
    {χ : Formula I P} (hχ : IsPropositional χ) :
    HasTopShape v α₀ χ := by
  induction hχ with
  | bot => exact (hasTopShape_bot_iff v α₀).mpr hpre
  | var p => exact (hasTopShape_var_iff v α₀ p).mpr hpre
  | neg _ ih => exact (hasTopShape_neg_iff v α₀ _).mpr ih
  | and _ _ ih₁ ih₂ => exact (hasTopShape_and_iff v α₀ _ _).mpr ⟨ih₁, ih₂⟩

/-- Any formula `B_i σ` for a non-target agent `i ∉ targetAgents φ` is independent of `φ`
(`cor:minim`, clause 1). -/
theorem isIndependent_box_of_notMem_targetAgents {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {i : I} (hi : i ∉ targetAgents φ) (σ : Formula I P) :
    IsIndependent v (.box i σ) := by
  classical
  rw [isIndependent_iff, hasTopShape_box_iff hφ v .root i σ]
  refine ⟨synthActionPre_root v, ?_⟩
  rw [(synthNext_root_eq_sink_iff v i).mpr hi]
  exact hasTopShape_sink hφ v σ

/-- Minimality corollary, clause 1 (`cor:minim`): if `i ∉ targetAgents φ`, then all of agent
`i`'s beliefs `B_i σ` are unaffected by pointed update with `U_φ`. -/
theorem minimality_cor_not_mem_targetAgents {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {i : I} (hi : i ∉ targetAgents φ) (σ : Formula I P) :
    (Formula.box i σ).KripkeSatisfies R V w ↔
      (Formula.box i σ).KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdatePoint w SynthEvent.root hw) :=
  update_synth_minimality hφ v hw (isIndependent_box_of_notMem_targetAgents hφ v hi σ)

/-- Syntactic predicate expressing that `φ = ⋀_{j ∈ G} B_j ω_j` has an `i`-conjunct
`B_i ω_i` whose body `ω_i` is itself a DBI goal formula `⋀_{k ∈ H} B_k π_k` (no propositional
component, `cor:minim`, clause 2). -/
inductive NoPropComponent (i : I) : Formula I P → Prop
  | box {ω : Formula I P} : IsDBIGoalFormula ω → NoPropComponent i (.box i ω)
  | and_left {φ₁ φ₂ : Formula I P} :
      NoPropComponent i φ₁ → NoPropComponent i (.and φ₁ φ₂)
  | and_right {φ₁ φ₂ : Formula I P} :
      NoPropComponent i φ₂ → NoPropComponent i (.and φ₁ φ₂)

/-- Structural characterization of `NoPropComponent` on conjunctions. -/
@[simp] theorem noPropComponent_and_iff {i : I} {φ₁ φ₂ : Formula I P} :
    NoPropComponent i (.and φ₁ φ₂) ↔
      NoPropComponent i φ₁ ∨ NoPropComponent i φ₂ :=
  ⟨fun h ↦ by cases h with | and_left h₁ => exact Or.inl h₁ | and_right h₂ => exact Or.inr h₂,
   fun h ↦ h.elim NoPropComponent.and_left NoPropComponent.and_right⟩

/-- Structural characterization of `NoPropComponent` on boxed formulas. -/
@[simp] theorem noPropComponent_box_iff {i j : I} {ω : Formula I P} :
    NoPropComponent i (.box j ω) ↔ i = j ∧ IsDBIGoalFormula ω :=
  ⟨fun h ↦ by cases h with | box hw => exact ⟨rfl, hw⟩,
   fun ⟨heq, hw⟩ ↦ heq ▸ NoPropComponent.box hw⟩

/-- `NoPropComponent i φ` implies `i ∈ targetAgents φ`. -/
theorem NoPropComponent.mem_targetAgents {i : I} {φ : Formula I P}
    (h : NoPropComponent i φ) : i ∈ targetAgents φ := by
  induction h with
  | box _ => exact Set.mem_singleton i
  | and_left _ ih => exact Set.mem_union_left _ ih
  | and_right _ ih => exact Set.mem_union_right _ ih

/-- Syntactic predicate expressing that `φ` has a top-level conjunct `B_i ω_i` whose action
event precondition is syntactically `.top` (either `ω_i = .top`, `ω_i = .top ∧ ψ` with `ψ` a
DBI goal formula, or `ω_i` a DBI goal formula). -/
inductive IsTopConjunctAt (i : I) : Formula I P → Prop
  | box_top : IsTopConjunctAt i (.box i .top)
  | box_top_and {ψ : Formula I P} :
      IsDBIGoalFormula ψ → IsTopConjunctAt i (.box i (.and .top ψ))
  | box_goal {ω : Formula I P} :
      IsDBIGoalFormula ω → IsTopConjunctAt i (.box i ω)
  | and_left {φ₁ φ₂ : Formula I P} :
      IsTopConjunctAt i φ₁ → IsTopConjunctAt i (.and φ₁ φ₂)
  | and_right {φ₁ φ₂ : Formula I P} :
      IsTopConjunctAt i φ₂ → IsTopConjunctAt i (.and φ₁ φ₂)

/-- Structural characterization of `IsTopConjunctAt` on conjunctions. -/
@[simp] theorem isTopConjunctAt_and_iff {i : I} {φ₁ φ₂ : Formula I P} :
    IsTopConjunctAt i (.and φ₁ φ₂) ↔
      IsTopConjunctAt i φ₁ ∨ IsTopConjunctAt i φ₂ :=
  ⟨fun h ↦ by cases h with | and_left h₁ => exact Or.inl h₁ | and_right h₂ => exact Or.inr h₂,
   fun h ↦ h.elim IsTopConjunctAt.and_left IsTopConjunctAt.and_right⟩

/-- `NoPropComponent i φ` implies `IsTopConjunctAt i φ`. -/
theorem NoPropComponent.isTopConjunctAt {i : I} {φ : Formula I P}
    (h : NoPropComponent i φ) : IsTopConjunctAt i φ := by
  induction h with
  | box hω => exact IsTopConjunctAt.box_goal hω
  | and_left _ ih => exact IsTopConjunctAt.and_left ih
  | and_right _ ih => exact IsTopConjunctAt.and_right ih

/-- `IsTopConjunctAt i φ` implies `i ∈ targetAgents φ`. -/
theorem IsTopConjunctAt.mem_targetAgents {i : I} {φ : Formula I P}
    (h : IsTopConjunctAt i φ) : i ∈ targetAgents φ := by
  induction h with
  | box_top | box_top_and _ | box_goal _ => exact Set.mem_singleton i
  | and_left _ ih => exact Set.mem_union_left _ ih
  | and_right _ ih => exact Set.mem_union_right _ ih

/-- Under DBI normal form, `IsTopConjunctAt i φ` is equivalent to `i ∈ targetAgents φ` and the
unique `i`-successor event of `.root` having precondition `.top`. -/
theorem isTopConjunctAt_iff_mem_and_synthActionPre_eq_top {φ : Formula I P}
    (hφ : IsDBINormal φ) (v : DBIView I P φ) [DecidableEq I] (i : I) :
    IsTopConjunctAt i φ ↔
      i ∈ targetAgents φ ∧ synthActionPre (synthNext v i .root) = .top := by
  induction v with
  | @boxProp j ξ hξ =>
    simp only [synthNext_boxProp_root, targetAgents_box, Set.mem_singleton_iff]
    constructor
    · intro ht
      cases ht with
      | box_top => simp
      | box_top_and hψ =>
        exact False.elim (hψ.not_isPropositional (isPropositional_and_iff.mp hξ).2)
      | box_goal hω => exact False.elim (hω.not_isPropositional hξ)
    · rintro ⟨rfl, hpre⟩
      simp only [↓reduceIte, synthActionPre_boxPropTop] at hpre
      subst hpre
      exact IsTopConjunctAt.box_top
  | @boxSub j ψ v' _ =>
    simp only [synthNext_boxSub_root, targetAgents_box, Set.mem_singleton_iff]
    constructor
    · intro ht
      cases ht with
      | box_top => simp
      | box_top_and _ => simp
      | box_goal _ => simp
    · rintro ⟨rfl, _⟩
      exact IsTopConjunctAt.box_goal v'.isDBIGoalFormula
  | @boxAnd j ξ ψ hξ v' _ =>
    simp only [synthNext_boxAnd_root, targetAgents_box, Set.mem_singleton_iff]
    constructor
    · intro ht
      cases ht with
      | box_top_and _ => simp
      | box_goal hω =>
        cases hω with
        | and h₁ _ => exact False.elim (h₁.not_isPropositional hξ)
    · rintro ⟨rfl, hpre⟩
      simp only [↓reduceIte, synthActionPre_boxAndTop] at hpre
      subst hpre
      exact IsTopConjunctAt.box_top_and v'.isDBIGoalFormula
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, hdisj⟩ := isDBINormal_and_iff.mp hφ
    rw [isTopConjunctAt_and_iff, ih₁ h₁, ih₂ h₂, synthNext_and_root, targetAgents_and,
      Set.mem_union]
    rcases h1 : synthNext v₁ i .root with _ | _ | k₁
    · exact False.elim (synthNext_root_ne_root v₁ i .root h1)
    · have hi₁ : i ∉ targetAgents _ := (synthNext_root_eq_sink_iff v₁ i).mp h1
      rcases h2 : synthNext v₂ i .root with _ | _ | k₂
      · exact False.elim (synthNext_root_ne_root v₂ i .root h2)
      · have hi₂ : i ∉ targetAgents _ := (synthNext_root_eq_sink_iff v₂ i).mp h2
        simp [hi₁, hi₂]
      · have hi₂ : i ∈ targetAgents _ :=
          (synthNext_root_isNode_iff v₂ i).mp ⟨k₂, h2⟩
        simp [hi₁, hi₂]
    · have hi₁ : i ∈ targetAgents _ := (synthNext_root_isNode_iff v₁ i).mp ⟨k₁, h1⟩
      have hi₂ : i ∉ targetAgents _ := Set.disjoint_left.mp hdisj hi₁
      simp [hi₁, hi₂]

/-- Under `NoPropComponent i φ`, the unique `i`-successor event of `.root` has precondition
`.top`. -/
theorem synthActionPre_synthNext_eq_top_of_noPropComponent {φ : Formula I P}
    (hφ : IsDBINormal φ) (v : DBIView I P φ) [DecidableEq I] {i : I}
    (hnpc : NoPropComponent i φ) :
    synthActionPre (synthNext v i .root) = .top :=
  ((isTopConjunctAt_iff_mem_and_synthActionPre_eq_top hφ v i).mp hnpc.isTopConjunctAt).2

/-- If `IsTopConjunctAt i φ` and `χ` is purely propositional, then `B_i χ` is independent of
`φ`. -/
theorem isIndependent_box_of_isTopConjunctAt {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {i : I} (ht : IsTopConjunctAt i φ)
    {χ : Formula I P} (hχ : IsPropositional χ) :
    IsIndependent v (.box i χ) := by
  classical
  rw [isIndependent_iff, hasTopShape_box_iff hφ v .root i χ]
  have hpre : synthActionPre (synthNext v i .root) = .top :=
    ((isTopConjunctAt_iff_mem_and_synthActionPre_eq_top hφ v i).mp ht).2
  exact ⟨synthActionPre_root v, hasTopShape_of_isPropositional v hpre hχ⟩

/-- If `NoPropComponent i φ` and `χ` is purely propositional, then `B_i χ` is independent of
`φ` (`cor:minim`, clause 2). -/
theorem isIndependent_box_of_noPropComponent {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {i : I} (hnpc : NoPropComponent i φ)
    {χ : Formula I P} (hχ : IsPropositional χ) :
    IsIndependent v (.box i χ) :=
  isIndependent_box_of_isTopConjunctAt hφ v hnpc.isTopConjunctAt hχ

/-- Minimality corollary for top-precondition conjuncts: if `IsTopConjunctAt i φ`, then
every propositional belief `B_i χ` is unaffected by pointed update with `U_φ`. -/
theorem minimality_cor_isTopConjunctAt {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {i : I} (ht : IsTopConjunctAt i φ) {χ : Formula I P} (hχ : IsPropositional χ) :
    (Formula.box i χ).KripkeSatisfies R V w ↔
      (Formula.box i χ).KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdatePoint w SynthEvent.root hw) :=
  update_synth_minimality hφ v hw (isIndependent_box_of_isTopConjunctAt hφ v ht hχ)

/-- Minimality corollary, clause 2 (`cor:minim`): if `i ∈ targetAgents φ` and the `i`-conjunct
`ω_i` has no propositional component (`NoPropComponent i φ`), then every propositional belief
`B_i χ` is unaffected by pointed update with `U_φ`. -/
theorem minimality_cor_no_prop_component {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {i : I} (hnpc : NoPropComponent i φ) {χ : Formula I P} (hχ : IsPropositional χ) :
    (Formula.box i χ).KripkeSatisfies R V w ↔
      (Formula.box i χ).KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdatePoint w SynthEvent.root hw) :=
  minimality_cor_isTopConjunctAt hφ v hw hnpc.isTopConjunctAt hχ

end MinimalityAndTopShape

section ConsistencyPreservation

variable {I : Type u} {P : Type v} {W : Type w}

/-- Iterated necessity prefix `B_{i_1} ... B_{i_k} ψ`. -/
@[expose] def boxSeq : List I → Formula I P → Formula I P
  | [], ψ => ψ
  | i :: s, ψ => .box i (boxSeq s ψ)

/-- Structural expansion of `boxSeq`. -/
lemma boxSeq_def (s : List I) (ψ : Formula I P) :
    boxSeq s ψ = match s with | [] => ψ | i :: tl => .box i (boxSeq tl ψ) := by
  cases s <;> rfl

@[simp, grind =] theorem boxSeq_nil (ψ : Formula I P) :
    boxSeq ([] : List I) ψ = ψ := rfl

@[simp, grind =] theorem boxSeq_cons (i : I) (s : List I) (ψ : Formula I P) :
    boxSeq (i :: s) ψ = .box i (boxSeq s ψ) := rfl

/-- Concatenation law for `boxSeq`. -/
theorem boxSeq_append (s₁ s₂ : List I) (ψ : Formula I P) :
    boxSeq (s₁ ++ s₂) ψ = boxSeq s₁ (boxSeq s₂ ψ) := by
  induction s₁ with
  | nil => rfl
  | cons i s₁ ih => simp [ih]

/-- Iterated possibility precondition formula
$\hat{B}_{i_1}(\mathrm{pre}(\alpha_1) \land \hat{B}_{i_2}(\mathrm{pre}(\alpha_2) \land \dots
\land \hat{B}_{i_k} \mathrm{pre}(\alpha_k)))$ starting from event `α`, defaulting to `.top`
on `[]`. -/
@[expose] def diamondPreSeqAt {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I] :
    SynthEvent v → List I → Formula I P
  | _, [] => .top
  | α, [i] => Formula.dia i (synthActionPre (synthNext v i α))
  | α, i :: j :: s =>
      let α' := synthNext v i α
      Formula.dia i ((synthActionPre α').and (diamondPreSeqAt v α' (j :: s)))

/-- Structural expansion of `diamondPreSeqAt`. -/
lemma diamondPreSeqAt_def {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (α : SynthEvent v) (s : List I) :
    diamondPreSeqAt v α s = match s with
      | [] => .top
      | [i] => Formula.dia i (synthActionPre (synthNext v i α))
      | i :: j :: tl =>
          let α' := synthNext v i α
          Formula.dia i ((synthActionPre α').and (diamondPreSeqAt v α' (j :: tl))) := by
  rcases s with _ | ⟨i, _ | ⟨j, tl⟩⟩ <;> rfl

@[simp, grind =] theorem diamondPreSeqAt_nil {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (α : SynthEvent v) :
    diamondPreSeqAt v α [] = .top := rfl

@[simp, grind =] theorem diamondPreSeqAt_singleton {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (α : SynthEvent v) (i : I) :
    diamondPreSeqAt v α [i] = Formula.dia i (synthActionPre (synthNext v i α)) := rfl

@[simp, grind =] theorem diamondPreSeqAt_cons_cons {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (α : SynthEvent v) (i j : I) (s : List I) :
    diamondPreSeqAt v α (i :: j :: s) =
      Formula.dia i
        ((synthActionPre (synthNext v i α)).and
          (diamondPreSeqAt v (synthNext v i α) (j :: s))) := rfl

/-- Iterated possibility precondition formula starting from `SynthEvent.root` (`0`)
(`thm:minimality`). -/
@[expose] def diamondPreSeq {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (s : List I) : Formula I P :=
  diamondPreSeqAt v .root s

lemma diamondPreSeq_def {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (s : List I) : diamondPreSeq v s = diamondPreSeqAt v .root s := rfl

@[simp, grind =] theorem diamondPreSeq_nil {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] : diamondPreSeq v [] = .top := rfl

@[simp, grind =] theorem diamondPreSeq_singleton {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (i : I) :
    diamondPreSeq v [i] = Formula.dia i (synthActionPre (synthNext v i .root)) := rfl

private theorem diamondPreSeqAt_cons_satisfies_iff {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] {R : I → SetRel W W} {V : P → Set W} {w : W}
    (α : SynthEvent v) (i : I) (s : List I) :
    (diamondPreSeqAt v α (i :: s)).KripkeSatisfies R V w ↔
      ∃ u : W, (w, u) ∈ R i ∧
        (synthActionPre (synthNext v i α)).KripkeSatisfies R V u ∧
        (diamondPreSeqAt v (synthNext v i α) s).KripkeSatisfies R V u := by
  cases s <;> simp [Formula.kripkeSatisfies_dia, Formula.kripkeSatisfies_and]

/-- Generalized consistency preservation along any agent list `s : List I` from any world `x`
in the pointed update (`thm:minimality`). -/
theorem diamondPreSeqAt_satisfies_iff_not_boxSeq_bot {φ : Formula I P}
    (hφ : IsDBINormal φ) (v : DBIView I P φ) [DecidableEq I]
    {R : I → SetRel W W} {V : P → Set W} {w₀ : W} {α₀ : SynthEvent v}
    {hw₀ : (synthActionPre α₀).KripkeSatisfies R V w₀}
    (x : PointedUpdateWorld R V (synthActionRel v) synthActionPre w₀ α₀ hw₀)
    (s : List I) :
    (diamondPreSeqAt v x.1.1.2 s).KripkeSatisfies R V x.1.1.1 ↔
      ¬ (boxSeq s .bot).KripkeSatisfies
          (pointedUpdateRel R V (synthActionRel v) synthActionPre w₀ α₀ hw₀)
          (pointedUpdateVal R V (synthActionRel v) synthActionPre w₀ α₀ hw₀) x := by
  induction s generalizing x with
  | nil => simp
  | cons i s ih =>
    rw [diamondPreSeqAt_cons_satisfies_iff, boxSeq_cons, Formula.kripkeSatisfies_box]
    push Not
    constructor
    · rintro ⟨u, hRu, hpre, hdia⟩
      have hstep := synthNext_mem_synthActionRel v i x.1.1.2
      let y : PointedUpdateWorld R V (synthActionRel v) synthActionPre w₀ α₀ hw₀ :=
        ⟨⟨(u, synthNext v i x.1.1.2), hpre⟩, PointedUpdateReachable.step i x.2 hRu hstep⟩
      refine ⟨y, ⟨hRu, hstep⟩, ?_⟩
      exact (ih y).mp hdia
    · rintro ⟨y, hxy, hnot⟩
      obtain ⟨hRu, hQ⟩ := mem_pointedUpdateRel_iff.mp hxy
      have hy_snd : y.1.1.2 = synthNext v i x.1.1.2 :=
        (mem_synthActionRel_iff hφ v i x.1.1.2 y.1.1.2).mp hQ
      have hpre : (synthActionPre (synthNext v i x.1.1.2)).KripkeSatisfies R V y.1.1.1 :=
        hy_snd ▸ y.1.2
      exact ⟨y.1.1.1, hRu, hpre, hy_snd ▸ (ih y).mpr hnot⟩

/-- Update synthesis consistency preservation (`thm:minimality`): for any DBI normal `φ`,
any modality sequence `s : List I` (generalizing `IsNsrSeq s`), and any pointed Kripke model
`(R, V, w)`, `(diamondPreSeq v s).KripkeSatisfies R V w` iff
`¬ (boxSeq s .bot).KripkeSatisfies ... (pointedUpdatePoint w .root hw)`. -/
theorem diamondPreSeq_satisfies_iff_not_boxSeq_bot {φ : Formula I P}
    (hφ : IsDBINormal φ) (v : DBIView I P φ) [DecidableEq I]
    {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    (s : List I) :
    (diamondPreSeq v s).KripkeSatisfies R V w ↔
      ¬ (boxSeq s .bot).KripkeSatisfies
          (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdatePoint w SynthEvent.root hw) :=
  diamondPreSeqAt_satisfies_iff_not_boxSeq_bot hφ v
    (pointedUpdatePoint w SynthEvent.root hw) s

/-- Specialization of `diamondPreSeq_satisfies_iff_not_boxSeq_bot` to non-self-repeating
sequences `IsNsrSeq s` (`thm:minimality`). -/
theorem diamondPreSeq_satisfies_iff_not_boxSeq_bot_of_isNsrSeq {φ : Formula I P}
    (hφ : IsDBINormal φ) (v : DBIView I P φ) [DecidableEq I]
    {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {s : List I} (_hs : IsNsrSeq s) :
    (diamondPreSeq v s).KripkeSatisfies R V w ↔
      ¬ (boxSeq s .bot).KripkeSatisfies
          (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdatePoint w SynthEvent.root hw) :=
  diamondPreSeq_satisfies_iff_not_boxSeq_bot hφ v hw s

/-- Consistency preservation corollary, clause 1 (`thm:minimality`): if `φ` satisfies either
clause of `cor:minim` for agent `i`, then `U_φ` preserves consistency of `i`'s beliefs. -/
theorem consistency_cor_preserved {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {i : I} (hi : i ∉ targetAgents φ ∨ NoPropComponent i φ) :
    ¬ (Formula.box i .bot).KripkeSatisfies R V w ↔
      ¬ (Formula.box i .bot).KripkeSatisfies
          (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdatePoint w SynthEvent.root hw) := by
  rcases hi with hnot | hnpc
  · exact not_congr (minimality_cor_not_mem_targetAgents hφ v hw hnot .bot)
  · exact not_congr (minimality_cor_no_prop_component hφ v hw hnpc isPropositional_bot)

/-- Syntactic predicate expressing that a formula `φ` has an `i`-conjunct `B_i ξ` or
`B_i (ξ ∧ ψ)` with propositional component `ξ` (`cor:minim` / consistency corollary). -/
inductive HasPropComponentAt (i : I) (ξ : Formula I P) : Formula I P → Prop
  | box_prop : IsPropositional ξ → HasPropComponentAt i ξ (.box i ξ)
  | box_prop_and {ψ : Formula I P} :
      IsPropositional ξ → IsDBIGoalFormula ψ → HasPropComponentAt i ξ (.box i (.and ξ ψ))
  | and_left {φ₁ φ₂ : Formula I P} :
      HasPropComponentAt i ξ φ₁ → HasPropComponentAt i ξ (.and φ₁ φ₂)
  | and_right {φ₁ φ₂ : Formula I P} :
      HasPropComponentAt i ξ φ₂ → HasPropComponentAt i ξ (.and φ₁ φ₂)

/-- `HasPropComponentAt i ξ φ` implies `IsPropositional ξ`. -/
theorem HasPropComponentAt.isPropositional {i : I} {ξ φ : Formula I P}
    (h : HasPropComponentAt i ξ φ) : IsPropositional ξ := by
  induction h with
  | box_prop hξ | box_prop_and hξ _ => exact hξ
  | and_left _ ih | and_right _ ih => exact ih

/-- `HasPropComponentAt i ξ φ` implies `i ∈ targetAgents φ`. -/
theorem HasPropComponentAt.mem_targetAgents {i : I} {ξ φ : Formula I P}
    (h : HasPropComponentAt i ξ φ) : i ∈ targetAgents φ := by
  induction h with
  | box_prop _ | box_prop_and _ _ => exact Set.mem_singleton i
  | and_left _ ih => exact Set.mem_union_left _ ih
  | and_right _ ih => exact Set.mem_union_right _ ih

/-- Under DBI normal form, `HasPropComponentAt i ξ φ` determines `synthActionPre` at the
unique `i`-successor of `SynthEvent.root` to be `ξ`. -/
theorem synthActionPre_synthNext_eq_of_hasPropComponentAt {φ : Formula I P}
    (hφ : IsDBINormal φ) (v : DBIView I P φ) [DecidableEq I] {i : I} {ξ : Formula I P}
    (hc : HasPropComponentAt i ξ φ) :
    synthActionPre (synthNext v i .root) = ξ := by
  induction v with
  | @boxProp j ξ' hξ' =>
    cases hc with
    | box_prop _ => simp
    | box_prop_and _ hψ =>
      exact False.elim (hψ.not_isPropositional (isPropositional_and_iff.mp hξ').2)
  | @boxSub j ψ v' _ =>
    cases hc with
    | box_prop hξ =>
      exact False.elim (v'.isDBIGoalFormula.not_isPropositional hξ)
    | box_prop_and hξ _ =>
      cases v' with
      | and v₁ _ => exact False.elim (v₁.isDBIGoalFormula.not_isPropositional hξ)
  | @boxAnd j ξ' ψ hξ' v' _ =>
    cases hc with
    | box_prop hξ =>
      exact False.elim (v'.isDBIGoalFormula.not_isPropositional (isPropositional_and_iff.mp hξ).2)
    | box_prop_and _ _ => simp
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, hdisj⟩ := isDBINormal_and_iff.mp hφ
    rw [synthNext_and_root]
    cases hc with
    | and_left hc₁ =>
      obtain ⟨k₁, hk₁⟩ := (synthNext_root_isNode_iff v₁ i).mpr hc₁.mem_targetAgents
      rw [hk₁]
      simpa [hk₁] using ih₁ h₁ hc₁
    | and_right hc₂ =>
      have hi₁ : i ∉ targetAgents _ := Set.disjoint_right.mp hdisj hc₂.mem_targetAgents
      have hs₁ : synthNext v₁ i .root = .sink := (synthNext_root_eq_sink_iff v₁ i).mpr hi₁
      obtain ⟨k₂, hk₂⟩ := (synthNext_root_isNode_iff v₂ i).mpr hc₂.mem_targetAgents
      rw [hs₁, hk₂]
      simpa [hk₂] using ih₂ h₂ hc₂

/-- Consistency preservation corollary, clause 2 (`thm:minimality`): if agent `i` has a
propositional component `ξ` in `φ` (such as $\phi = B_i(\xi \land \bigwedge_{k \in H} B_k \pi_k)
\land \bigwedge_{j \in G} B_j \omega_j$ with $i \notin G$), then `i`'s beliefs remain
consistent after updating with `U_φ` iff `i` originally considers `ξ` possible. -/
theorem consistency_cor_prop_part {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    {i : I} {ξ : Formula I P} (hcomp : HasPropComponentAt i ξ φ) :
    (Formula.dia i ξ).KripkeSatisfies R V w ↔
      ¬ (Formula.box i .bot).KripkeSatisfies
          (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
          (pointedUpdatePoint w SynthEvent.root hw) := by
  classical
  have hpre := synthActionPre_synthNext_eq_of_hasPropComponentAt hφ v hcomp
  have hcons := diamondPreSeq_satisfies_iff_not_boxSeq_bot hφ v hw [i]
  simpa [diamondPreSeq_singleton, boxSeq_cons, boxSeq_nil, hpre] using hcons

end ConsistencyPreservation

section Idempotence

variable {I : Type u} {P : Type v} {W : Type w}

private theorem pointedUpdate_synth_reachable_double {φ : Formula I P} (v : DBIView I P φ)
    {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    (hw₂ : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdatePoint w SynthEvent.root hw))
    {x : ProdUpdateWorld R V (synthActionPre (v := v))}
    (hx : PointedUpdateReachable R V (synthActionRel v) synthActionPre w .root hw x) :
    ∃ hz : (synthActionPre x.1.2).KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        ⟨x, hx⟩,
      PointedUpdateReachable
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        (synthActionRel v) synthActionPre (pointedUpdatePoint w SynthEvent.root hw) .root hw₂
        ⟨(⟨x, hx⟩, x.1.2), hz⟩ := by
  induction hx with
  | root => exact ⟨hw₂, PointedUpdateReachable.root⟩
  | @step x₁ x₂ i hx₁ hR hQ ih =>
    obtain ⟨hz₁, hr₁⟩ := ih
    have hpre₂ : (synthActionPre x₂.1.2).KripkeSatisfies
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
        (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
        ⟨x₂, PointedUpdateReachable.step i hx₁ hR hQ⟩ :=
      (pointedUpdate_satisfies_iff_of_isPropositional
        ⟨x₂, PointedUpdateReachable.step i hx₁ hR hQ⟩
        (isPropositional_synthActionPre v x₂.1.2)).mpr x₂.2
    exact ⟨hpre₂, PointedUpdateReachable.step i hr₁ ⟨hR, hQ⟩ hQ⟩

private theorem pointedUpdate_double_snd_eq {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w)
    (hw₂ : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdatePoint w SynthEvent.root hw))
    {y : ProdUpdateWorld
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
      (synthActionPre (v := v))}
    (hy : PointedUpdateReachable
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
      (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
      (synthActionRel v) synthActionPre (pointedUpdatePoint w SynthEvent.root hw) .root hw₂ y) :
    y.1.2 = y.1.1.1.1.2 := by
  induction hy with
  | root => rfl
  | @step y₁ y₂ i _ hR₁ hQ ih =>
    obtain ⟨_, hQ₁⟩ := mem_pointedUpdateRel_iff.mp hR₁
    have hQ' : (y₁.1.1.1.1.2, y₂.1.2) ∈ synthActionRel v i := ih ▸ hQ
    exact synthNext_unique hφ v hQ' hQ₁

/-- Idempotence of the synthesized pointed action model (`thm:synth_ac_idempotent`): for every
DBI normal formula `φ`, `(synthActionRel v, synthActionPre, .root)` is idempotent. -/
theorem synth_action_idempotent {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) :
    IsIdempotentAction.{u, v, w, max u v} (synthActionRel v) synthActionPre .root := by
  intro W' R V w
  have hw := synthActionPre_root_satisfies v R V w
  have hw₂ := synthActionPre_root_satisfies v
    (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
    (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
    (pointedUpdatePoint w SynthEvent.root hw)
  let R₁ := pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw
  let V₁ := pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw
  let w₁ := pointedUpdatePoint (Q := synthActionRel v) w .root hw
  let R₂ := pointedUpdateRel R₁ V₁ (synthActionRel v) synthActionPre w₁ .root hw₂
  let V₂ := pointedUpdateVal R₁ V₁ (synthActionRel v) synthActionPre w₁ .root hw₂
  let w₂ := pointedUpdatePoint (Q := synthActionRel v) w₁ .root hw₂
  let toFun :
      PointedUpdateWorld R V (synthActionRel v) synthActionPre w .root hw →
      PointedUpdateWorld R₁ V₁ (synthActionRel v) synthActionPre w₁ .root hw₂ :=
    fun z ↦
      let hz := pointedUpdate_synth_reachable_double v hw hw₂ z.2
      ⟨⟨(z, z.1.1.2), hz.1⟩, hz.2⟩
  let invFun :
      PointedUpdateWorld R₁ V₁ (synthActionRel v) synthActionPre w₁ .root hw₂ →
      PointedUpdateWorld R V (synthActionRel v) synthActionPre w .root hw :=
    fun y ↦ y.1.1.1
  let eqv :
      PointedUpdateWorld R V (synthActionRel v) synthActionPre w .root hw ≃
      PointedUpdateWorld R₁ V₁ (synthActionRel v) synthActionPre w₁ .root hw₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        have hy_eq : y.1.1.2 = y.1.1.1.1.1.2 := pointedUpdate_double_snd_eq hφ v hw hw₂ y.2
        exact Subtype.ext (Subtype.ext (Prod.ext rfl hy_eq.symm)) }
  let iso : KripkeIso R₁ V₁ R₂ V₂ :=
    { toEquiv := eqv
      map_rel' := fun i z z' ↦ by
        simp only [eqv, R₁, R₂, mem_pointedUpdateRel_iff, toFun]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_pointedUpdateRel_iff.mp h).2⟩⟩
      map_val' := fun p z ↦ Iff.rfl }
  refine ⟨hw, hw₂, iso, ?_⟩
  exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl))

end Idempotence

end Papers.arxiv_2406_10010
