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

public import Papers.arxiv_2406_10010.SynthModel

/-!
# Action-Model Bisimilarity and Tree-Edge Correspondence (`arXiv:2406.10010v1`)

This module establishes submodel action-model bisimilarity and $G$-bisimilarity properties for
synthesized action models $\mathcal{U}_\varphi$ as well as the exact correspondence between
non-looping accessibility edges of $Q^\varphi$ and edges of the modal syntactic tree
$\mathcal{T}_\varphi$ in Schlögl–Kuznets–Cignarale, *Consistent Update Synthesis via Privatized
Beliefs* (`arXiv:2406.10010v1`).

## Main declarations

- `Papers.arxiv_2406_10010.synthAction_sink_bisimilar`,
  `Papers.arxiv_2406_10010.synthAction_boxSub_groupBisimilar`,
  `Papers.arxiv_2406_10010.synthAction_boxAnd_groupBisimilar`,
  `Papers.arxiv_2406_10010.synthAction_and_left_groupBisimilar`,
  `Papers.arxiv_2406_10010.synthAction_and_right_groupBisimilar`: action-model bisimilarity and
  $G$-bisimilarity between synthesized submodels.
- `Papers.arxiv_2406_10010.mem_synthActionRel_node_self_iff`,
  `Papers.arxiv_2406_10010.mem_synthActionRel_node_node_iff`,
  `Papers.arxiv_2406_10010.mem_synthActionRel_root_node_iff`,
  `Papers.arxiv_2406_10010.mem_synthActionRel_node_sink_iff`,
  `Papers.arxiv_2406_10010.modalTreeEdge_agent_eq_label`,
  `Papers.arxiv_2406_10010.modalTreeEdge_agent_ne_src_label`,
  `Papers.arxiv_2406_10010.isNsrSeq_agSeq_of_mem_rootPaths`: exact relation between
  `synthActionRel`, `ModalTreeEdge`, `modalTreeLabel`, and non-self-repeating root paths.

## Source correspondence

- `main.tex`: action-model bisimilarity and $G$-bisimilarity of
  synthesized submodels.
- `main.tex` (`\label{def:Synthtree}`–`\label{def:agseq}`):
  correspondence between non-looping action transitions and edges of $\mathcal{T}_\varphi$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_10010

open MultiModal

universe u v

variable {I : Type u} {P : Type v}

section ActionModelBisimilarity

/-- Any two `SynthEvent.sink` events in synthesized action models are bisimilar. -/
theorem synthAction_sink_bisimilar {φ₁ φ₂ : Formula I P}
    (v₁ : DBIView I P φ₁) (v₂ : DBIView I P φ₂) :
    ActionBisimilarBetween (synthActionRel v₁) synthActionPre .sink
      (synthActionRel v₂) synthActionPre .sink := by
  refine ⟨{ q : SynthEvent v₁ × SynthEvent v₂ | q = (.sink, .sink) }, ?_, rfl⟩
  intro α₁ α₂ hq
  injection hq with h1 h2; subst h1 h2
  refine ⟨rfl, fun j α₁' h₁ ↦ ?_, fun j α₂' h₂ ↦ ?_⟩
  · rw [mem_synthActionRel_sink_left_iff] at h₁; subst h₁
    exact ⟨.sink, (mem_synthActionRel_sink_left_iff v₂ .sink j).mpr rfl, rfl⟩
  · rw [mem_synthActionRel_sink_left_iff] at h₂; subst h₂
    exact ⟨.sink, (mem_synthActionRel_sink_left_iff v₁ .sink j).mpr rfl, rfl⟩

private theorem synthAction_embed_bisimilar {φ₁ φ₂ : Formula I P}
    {v₁ : DBIView I P φ₁} {v₂ : DBIView I P φ₂} (f : SynthPos v₂ → SynthPos v₁)
    (hpre : ∀ r, synthActionPre (.node (f r)) = synthActionPre (.node r))
    (hedges : ∀ r j e, (.node (f r), e) ∈ synthActionRel v₁ j ↔
      (∃ r₂ : SynthPos v₂, (.node r, .node r₂) ∈ synthActionRel v₂ j ∧ e = .node (f r₂)) ∨
      ((.node r, .sink) ∈ synthActionRel v₂ j ∧ e = .sink))
    (p : SynthPos v₂) :
    ActionBisimilarBetween (synthActionRel v₁) synthActionPre (.node (f p))
      (synthActionRel v₂) synthActionPre (.node p) := by
  let B : SetRel (SynthEvent v₁) (SynthEvent v₂) :=
    { q | (∃ r : SynthPos v₂, q = (.node (f r), .node r)) ∨ q = (.sink, .sink) }
  refine ⟨B, ?_, Or.inl ⟨p, rfl⟩⟩
  rintro α₁ α₂ (⟨r, hq⟩ | hq) <;> cases hq
  · refine ⟨hpre r, fun j α₁' h₁ ↦ ?_, fun j α₂' h₂ ↦ ?_⟩
    · rcases (hedges r j α₁').mp h₁ with ⟨r₂, hr, rfl⟩ | ⟨hr, rfl⟩
      · exact ⟨.node r₂, hr, Or.inl ⟨r₂, rfl⟩⟩
      · exact ⟨.sink, hr, Or.inr rfl⟩
    · cases α₂' with
      | root => exact False.elim (not_mem_synthActionRel_root v₂ (.node r) j h₂)
      | sink => exact ⟨.sink, (hedges r j .sink).mpr (Or.inr ⟨h₂, rfl⟩), Or.inr rfl⟩
      | node r₂ => exact ⟨.node (f r₂), (hedges r j _).mpr (Or.inl ⟨r₂, h₂, rfl⟩), Or.inl ⟨r₂, rfl⟩⟩
  · refine ⟨rfl, fun j α₁' h₁ ↦ ?_, fun j α₂' h₂ ↦ ?_⟩
    · rw [mem_synthActionRel_sink_left_iff] at h₁; subst h₁
      exact ⟨.sink, (mem_synthActionRel_sink_left_iff v₂ .sink j).mpr rfl, Or.inr rfl⟩
    · rw [mem_synthActionRel_sink_left_iff] at h₂; subst h₂
      exact ⟨.sink, (mem_synthActionRel_sink_left_iff v₁ .sink j).mpr rfl, Or.inr rfl⟩

/-- Every child event `.node (.boxSubChild v p)` in `DBIView.boxSub v` is bisimilar to `.node p`
in `v` (`def:synth_am1`). -/
theorem synthAction_boxSubChild_bisimilar {i : I} {ψ : Formula I P}
    (v : DBIView I P ψ) (p : SynthPos v) :
    ActionBisimilarBetween (synthActionRel (DBIView.boxSub (i := i) v)) synthActionPre
      (.node (.boxSubChild v p)) (synthActionRel v) synthActionPre (.node p) :=
  synthAction_embed_bisimilar (SynthPos.boxSubChild v) (fun _ ↦ rfl)
    (fun r j e ↦ mem_synthActionRel_boxSub_child_iff v r j e) p

/-- For $\varphi = B_i \psi$, event `boxSubTop` in $\mathcal{U}_\varphi$ is
$(I \setminus \{i\})$-bisimilar to root `0` in $\mathcal{U}_\psi$ (`def:synth_am1`,
`thm:update_synth_succ`). -/
theorem synthAction_boxSub_groupBisimilar {i : I} {ψ : Formula I P}
    (v : DBIView I P ψ) :
    ActionGroupBisimilarBetween {j : I | j ≠ i}
      (synthActionRel (DBIView.boxSub (i := i) v)) synthActionPre (.node (.boxSubTop v))
      (synthActionRel v) synthActionPre .root := by
  intro j hj
  have hjne : j ≠ i := hj
  refine ⟨fun β₁ h₁ ↦ ?_, fun β₂ h₂ ↦ ?_⟩
  · rcases (mem_synthActionRel_boxSub_top_iff v j β₁).mp h₁ with
        ⟨rfl, _⟩ | ⟨_, k, hk, rfl⟩ | ⟨_, hs, rfl⟩
    · exact False.elim (hjne rfl)
    · exact ⟨.node k, hk, synthAction_boxSubChild_bisimilar v k⟩
    · exact ⟨.sink, hs, synthAction_sink_bisimilar _ v⟩
  · cases β₂ with
    | root => exact False.elim (not_mem_synthActionRel_root v .root j h₂)
    | sink =>
      exact ⟨.sink, (mem_synthActionRel_boxSub_top_iff v j .sink).mpr
        (Or.inr (Or.inr ⟨hjne, h₂, rfl⟩)), synthAction_sink_bisimilar _ v⟩
    | node k =>
      exact ⟨.node (.boxSubChild v k), (mem_synthActionRel_boxSub_top_iff v j _).mpr
        (Or.inr (Or.inl ⟨hjne, k, h₂, rfl⟩)), synthAction_boxSubChild_bisimilar v k⟩

/-- Every child event `.node (.boxAndChild hξ v p)` in `DBIView.boxAnd hξ v` is bisimilar to
`.node p` in `v` (`def:synth_am1`). -/
theorem synthAction_boxAndChild_bisimilar {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) (p : SynthPos v) :
    ActionBisimilarBetween (synthActionRel (DBIView.boxAnd (i := i) hξ v)) synthActionPre
      (.node (.boxAndChild hξ v p)) (synthActionRel v) synthActionPre (.node p) :=
  synthAction_embed_bisimilar (SynthPos.boxAndChild hξ v) (fun _ ↦ rfl)
    (fun r j e ↦ mem_synthActionRel_boxAnd_child_iff hξ v r j e) p

/-- For $\varphi = B_i (\xi \land \psi)$ with $\xi$ propositional, event `boxAndTop` in
$\mathcal{U}_\varphi$ is $(I \setminus \{i\})$-bisimilar to root `0` in $\mathcal{U}_\psi$
(`def:synth_am1`, `thm:update_synth_succ`). -/
theorem synthAction_boxAnd_groupBisimilar {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
    ActionGroupBisimilarBetween {j : I | j ≠ i}
      (synthActionRel (DBIView.boxAnd (i := i) hξ v)) synthActionPre (.node (.boxAndTop hξ v))
      (synthActionRel v) synthActionPre .root := by
  intro j hj
  have hjne : j ≠ i := hj
  refine ⟨fun β₁ h₁ ↦ ?_, fun β₂ h₂ ↦ ?_⟩
  · rcases (mem_synthActionRel_boxAnd_top_iff hξ v j β₁).mp h₁ with
        ⟨rfl, _⟩ | ⟨_, k, hk, rfl⟩ | ⟨_, hs, rfl⟩
    · exact False.elim (hjne rfl)
    · exact ⟨.node k, hk, synthAction_boxAndChild_bisimilar hξ v k⟩
    · exact ⟨.sink, hs, synthAction_sink_bisimilar _ v⟩
  · cases β₂ with
    | root => exact False.elim (not_mem_synthActionRel_root v .root j h₂)
    | sink =>
      exact ⟨.sink, (mem_synthActionRel_boxAnd_top_iff hξ v j .sink).mpr
        (Or.inr (Or.inr ⟨hjne, h₂, rfl⟩)), synthAction_sink_bisimilar _ v⟩
    | node k =>
      exact ⟨.node (.boxAndChild hξ v k), (mem_synthActionRel_boxAnd_top_iff hξ v j _).mpr
        (Or.inr (Or.inl ⟨hjne, k, h₂, rfl⟩)), synthAction_boxAndChild_bisimilar hξ v k⟩

/-- Every left-branch event `.node (.andLeft v₁ v₂ p)` in `DBIView.and v₁ v₂` is bisimilar to
`.node p` in `v₁` (`def:synth_am1`). -/
theorem synthAction_andLeft_bisimilar {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₁) :
    ActionBisimilarBetween (synthActionRel (DBIView.and v₁ v₂)) synthActionPre
      (.node (.andLeft v₁ v₂ p)) (synthActionRel v₁) synthActionPre (.node p) :=
  synthAction_embed_bisimilar (SynthPos.andLeft v₁ v₂) (fun _ ↦ rfl)
    (fun r j e ↦ mem_synthActionRel_and_left_iff v₁ v₂ r j e) p

/-- Every right-branch event `.node (.andRight v₁ v₂ p)` in `DBIView.and v₁ v₂` is bisimilar to
`.node p` in `v₂` (`def:synth_am1`). -/
theorem synthAction_andRight_bisimilar {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₂) :
    ActionBisimilarBetween (synthActionRel (DBIView.and v₁ v₂)) synthActionPre
      (.node (.andRight v₁ v₂ p)) (synthActionRel v₂) synthActionPre (.node p) :=
  synthAction_embed_bisimilar (SynthPos.andRight v₁ v₂) (fun _ ↦ rfl)
    (fun r j e ↦ mem_synthActionRel_and_right_iff v₁ v₂ r j e) p

/-- Left $\mathsf{ta}(\psi)$-bisimilarity for $\mathcal{U}_{\psi \land \theta}$ under disjoint
target agents (`def:synth_am1`, `thm:update_synth_succ`). -/
theorem synthAction_and_left_groupBisimilar_of_disjoint {ψ θ : Formula I P}
    (hd : Disjoint (targetAgents ψ) (targetAgents θ))
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) :
    ActionGroupBisimilarBetween (targetAgents ψ)
      (synthActionRel (DBIView.and v₁ v₂)) synthActionPre .root
      (synthActionRel v₁) synthActionPre .root := by
  intro j hj
  have hj₂ : j ∉ targetAgents θ := Set.disjoint_left.mp hd hj
  refine ⟨fun β₁ h₁ ↦ ?_, fun β₂ h₂ ↦ ?_⟩
  · rcases (mem_synthActionRel_and_root_iff v₁ v₂ j β₁).mp h₁ with
        ⟨k₁, hk₁, rfl⟩ | ⟨k₂, hk₂, _⟩ | ⟨hn₁, _, _⟩
    · exact ⟨.node k₁, hk₁, synthAction_andLeft_bisimilar v₁ v₂ k₁⟩
    · exact False.elim (hj₂ (mem_targetAgents_of_mem_synthActionRel_root hk₂))
    · obtain ⟨k₁, hk₁⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₁ hj
      exact False.elim (hn₁ k₁ hk₁)
  · cases β₂ with
    | root => exact False.elim (not_mem_synthActionRel_root v₁ .root j h₂)
    | sink => exact False.elim ((mem_synthActionRel_root_sink_iff v₁ j).mp h₂ hj)
    | node k₁ =>
      exact ⟨.node (.andLeft v₁ v₂ k₁),
        (mem_synthActionRel_and_root_iff v₁ v₂ j _).mpr (Or.inl ⟨k₁, h₂, rfl⟩),
        synthAction_andLeft_bisimilar v₁ v₂ k₁⟩

/-- Left $\mathsf{ta}(\psi)$-bisimilarity for $\mathcal{U}_{\psi \land \theta}$ under DBI
normal form (`def:synth_am1`, `thm:update_synth_succ`). -/
theorem synthAction_and_left_groupBisimilar {ψ θ : Formula I P}
    (hφ : IsDBINormal (.and ψ θ)) (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) :
    ActionGroupBisimilarBetween (targetAgents ψ)
      (synthActionRel (DBIView.and v₁ v₂)) synthActionPre .root
      (synthActionRel v₁) synthActionPre .root :=
  synthAction_and_left_groupBisimilar_of_disjoint (isDBINormal_and_iff.mp hφ).2.2 v₁ v₂

/-- Right $\mathsf{ta}(\theta)$-bisimilarity for $\mathcal{U}_{\psi \land \theta}$ under
disjoint target agents (`def:synth_am1`, `thm:update_synth_succ`). -/
theorem synthAction_and_right_groupBisimilar_of_disjoint {ψ θ : Formula I P}
    (hd : Disjoint (targetAgents ψ) (targetAgents θ))
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) :
    ActionGroupBisimilarBetween (targetAgents θ)
      (synthActionRel (DBIView.and v₁ v₂)) synthActionPre .root
      (synthActionRel v₂) synthActionPre .root := by
  intro j hj
  have hj₁ : j ∉ targetAgents ψ := Set.disjoint_right.mp hd hj
  refine ⟨fun β₁ h₁ ↦ ?_, fun β₂ h₂ ↦ ?_⟩
  · rcases (mem_synthActionRel_and_root_iff v₁ v₂ j β₁).mp h₁ with
        ⟨k₁, hk₁, _⟩ | ⟨k₂, hk₂, rfl⟩ | ⟨_, hn₂, _⟩
    · exact False.elim (hj₁ (mem_targetAgents_of_mem_synthActionRel_root hk₁))
    · exact ⟨.node k₂, hk₂, synthAction_andRight_bisimilar v₁ v₂ k₂⟩
    · obtain ⟨k₂, hk₂⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₂ hj
      exact False.elim (hn₂ k₂ hk₂)
  · cases β₂ with
    | root => exact False.elim (not_mem_synthActionRel_root v₂ .root j h₂)
    | sink => exact False.elim ((mem_synthActionRel_root_sink_iff v₂ j).mp h₂ hj)
    | node k₂ =>
      exact ⟨.node (.andRight v₁ v₂ k₂),
        (mem_synthActionRel_and_root_iff v₁ v₂ j _).mpr (Or.inr (Or.inl ⟨k₂, h₂, rfl⟩)),
        synthAction_andRight_bisimilar v₁ v₂ k₂⟩

/-- Right $\mathsf{ta}(\theta)$-bisimilarity for $\mathcal{U}_{\psi \land \theta}$ under DBI
normal form (`def:synth_am1`, `thm:update_synth_succ`). -/
theorem synthAction_and_right_groupBisimilar {ψ θ : Formula I P}
    (hφ : IsDBINormal (.and ψ θ)) (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) :
    ActionGroupBisimilarBetween (targetAgents θ)
      (synthActionRel (DBIView.and v₁ v₂)) synthActionPre .root
      (synthActionRel v₂) synthActionPre .root :=
  synthAction_and_right_groupBisimilar_of_disjoint (isDBINormal_and_iff.mp hφ).2.2 v₁ v₂

end ActionModelBisimilarity

section ModalTreeAndActionRel

@[simp] theorem modalTreeLabel_boxPropTop {i : I} {ξ : Formula I P} (hξ : IsPropositional ξ) :
    modalTreeLabel (SynthPos.boxPropTop i hξ) = i := rfl

@[simp] theorem modalTreeLabel_boxSubTop {i : I} {ψ : Formula I P} (v : DBIView I P ψ) :
    modalTreeLabel (SynthPos.boxSubTop (i := i) v) = i := rfl

@[simp] theorem modalTreeLabel_boxSubChild {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    (p : SynthPos v) :
    modalTreeLabel (SynthPos.boxSubChild (i := i) v p) = modalTreeLabel p := rfl

@[simp] theorem modalTreeLabel_boxAndTop {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
    modalTreeLabel (SynthPos.boxAndTop (i := i) hξ v) = i := rfl

@[simp] theorem modalTreeLabel_boxAndChild {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) (p : SynthPos v) :
    modalTreeLabel (SynthPos.boxAndChild (i := i) hξ v p) = modalTreeLabel p := rfl

@[simp] theorem modalTreeLabel_andLeft {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₁) :
    modalTreeLabel (SynthPos.andLeft v₁ v₂ p) = modalTreeLabel p := rfl

@[simp] theorem modalTreeLabel_andRight {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₂) :
    modalTreeLabel (SynthPos.andRight v₁ v₂ p) = modalTreeLabel p := rfl

/-- No edge in $\mathcal{T}_\varphi$ enters `ModalTreeNode.root`. -/
theorem not_modalTreeEdge_root {φ : Formula I P} {v : DBIView I P φ}
    (u : ModalTreeNode v) (j : I) : ¬ ModalTreeEdge u .root j := by
  intro h; cases h

/-- No node in $\mathcal{T}_\varphi$ has a self-loop edge. -/
theorem modalTreeEdge_irrefl :
    ∀ {φ : Formula I P} {v : DBIView I P φ} (u : ModalTreeNode v) (j : I),
      ¬ ModalTreeEdge u u j
  | _, _, .root, j, h => not_modalTreeEdge_root .root j h
  | _, .boxProp _, .node p, _, h => by cases p; cases h
  | _, .boxSub v, .node p, j, h => by
    cases p with
    | boxSubTop => cases h
    | boxSubChild _ p' =>
      cases h with | boxSub_step _ h' => exact modalTreeEdge_irrefl (.node p') j h'
  | _, .boxAnd _ v, .node p, j, h => by
    cases p with
    | boxAndTop => cases h
    | boxAndChild _ _ p' =>
      cases h with | boxAnd_step _ _ h' => exact modalTreeEdge_irrefl (.node p') j h'
  | _, .and _ _, .node p, j, h => by
    cases p with
    | andLeft _ _ p' =>
      cases h with | and_left_step _ _ h' => exact modalTreeEdge_irrefl (.node p') j h'
    | andRight _ _ p' =>
      cases h with | and_right_step _ _ h' => exact modalTreeEdge_irrefl (.node p') j h'

private theorem modalTreeEdge_agent_eq_label_aux {φ : Formula I P} {v : DBIView I P φ}
    {u₁ u₂ : ModalTreeNode v} {j : I} (h : ModalTreeEdge u₁ u₂ j) :
    ∀ p : SynthPos v, u₂ = .node p → j = modalTreeLabel p := by
  induction h with
  | boxProp _ _ => intro p hp; cases hp; rfl
  | boxSub_root _ => intro p hp; cases hp; rfl
  | boxSub_top_child _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | boxSub_step _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | boxAnd_root _ _ => intro p hp; cases hp; rfl
  | boxAnd_top_child _ _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | boxAnd_step _ _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | and_left_root _ _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | and_left_step _ _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | and_right_root _ _ _ ih => intro p hp; cases hp; exact ih _ rfl
  | and_right_step _ _ _ ih => intro p hp; cases hp; exact ih _ rfl

/-- Every edge entering `.node p` in $\mathcal{T}_\varphi$ carries label `modalTreeLabel p`
(`def:Synthtree`, `def:rootp`). -/
theorem modalTreeEdge_agent_eq_label {φ : Formula I P} {v : DBIView I P φ}
    {u₁ : ModalTreeNode v} {p : SynthPos v} {j : I} (h : ModalTreeEdge u₁ (.node p) j) :
    j = modalTreeLabel p :=
  modalTreeEdge_agent_eq_label_aux h p rfl

/-- Self-loops at interior nodes `.node p` occur in `synthActionRel v j` iff
`j = modalTreeLabel p` (`def:synth_am1`, `def:Synthtree`). -/
theorem mem_synthActionRel_node_self_iff {φ : Formula I P} (v : DBIView I P φ)
    (p : SynthPos v) (j : I) :
    (.node p, .node p) ∈ synthActionRel v j ↔ j = modalTreeLabel p := by
  induction v with
  | boxProp =>
    cases p; rw [mem_synthActionRel_boxProp_top_iff, modalTreeLabel_boxPropTop]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
      · rfl
      · cases h
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  | boxSub v ih => cases p with
    | boxSubTop =>
      rw [mem_synthActionRel_boxSub_top_iff, modalTreeLabel_boxSubTop]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩)
        · rfl
        · cases h
        · cases h
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    | boxSubChild _ p' =>
      rw [mem_synthActionRel_boxSub_child_iff, modalTreeLabel_boxSubChild]
      constructor
      · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
        · cases h; exact (ih p').mp hp
        · cases h
      · intro hj; exact Or.inl ⟨p', (ih p').mpr hj, rfl⟩
  | boxAnd hξ v ih => cases p with
    | boxAndTop =>
      rw [mem_synthActionRel_boxAnd_top_iff, modalTreeLabel_boxAndTop]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩)
        · rfl
        · cases h
        · cases h
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    | boxAndChild _ _ p' =>
      rw [mem_synthActionRel_boxAnd_child_iff, modalTreeLabel_boxAndChild]
      constructor
      · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
        · cases h; exact (ih p').mp hp
        · cases h
      · intro hj; exact Or.inl ⟨p', (ih p').mpr hj, rfl⟩
  | and v₁ v₂ ih₁ ih₂ => cases p with
    | andLeft _ _ p' =>
      rw [mem_synthActionRel_and_left_iff, modalTreeLabel_andLeft]
      constructor
      · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
        · cases h; exact (ih₁ p').mp hp
        · cases h
      · intro hj; exact Or.inl ⟨p', (ih₁ p').mpr hj, rfl⟩
    | andRight _ _ p' =>
      rw [mem_synthActionRel_and_right_iff, modalTreeLabel_andRight]
      constructor
      · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
        · cases h; exact (ih₂ p').mp hp
        · cases h
      · intro hj; exact Or.inl ⟨p', (ih₂ p').mpr hj, rfl⟩

/-- Interior $j$-edges from `SynthEvent.root` coincide with root edges of $\mathcal{T}_\varphi$
(`def:synth_am1`, `def:Synthtree`). -/
theorem mem_synthActionRel_root_node_iff {φ : Formula I P} (v : DBIView I P φ)
    (p : SynthPos v) (j : I) :
    (.root, .node p) ∈ synthActionRel v j ↔ ModalTreeEdge .root (.node p) j := by
  induction v with
  | boxProp hξ =>
    cases p; rw [mem_synthActionRel_boxProp_root_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
      · exact ModalTreeEdge.boxProp _ hξ
      · cases h
    · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
  | boxSub v _ => cases p with
    | boxSubTop =>
      rw [mem_synthActionRel_boxSub_root_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
        · exact ModalTreeEdge.boxSub_root v
        · cases h
      · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
    | boxSubChild =>
      rw [mem_synthActionRel_boxSub_root_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
      · intro h; cases h
  | boxAnd hξ v _ => cases p with
    | boxAndTop =>
      rw [mem_synthActionRel_boxAnd_root_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
        · exact ModalTreeEdge.boxAnd_root hξ v
        · cases h
      · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
    | boxAndChild =>
      rw [mem_synthActionRel_boxAnd_root_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
      · intro h; cases h
  | and v₁ v₂ ih₁ ih₂ => cases p with
    | andLeft _ _ k =>
      rw [mem_synthActionRel_and_root_iff]
      constructor
      · rintro (⟨_, hk₁, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
        · cases h; exact ModalTreeEdge.and_left_root v₁ v₂ ((ih₁ k).mp hk₁)
        · cases h
        · cases h
      · intro h; cases h with | and_left_root _ _ hk => exact Or.inl ⟨k, (ih₁ k).mpr hk, rfl⟩
    | andRight _ _ k =>
      rw [mem_synthActionRel_and_root_iff]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, hk₂, h⟩ | ⟨_, _, h⟩)
        · cases h
        · cases h; exact ModalTreeEdge.and_right_root v₁ v₂ ((ih₂ k).mp hk₂)
        · cases h
      · intro h; cases h with
        | and_right_root _ _ hk => exact Or.inr (Or.inl ⟨k, (ih₂ k).mpr hk, rfl⟩)

/-- Under DBI normal form, non-looping interior transitions in `synthActionRel v j` coincide
with interior edges of $\mathcal{T}_\varphi$ (`def:synth_am1`, `def:Synthtree`). -/
theorem mem_synthActionRel_node_node_iff {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) {p₁ p₂ : SynthPos v} {j : I} (hne : p₁ ≠ p₂) :
    (.node p₁, .node p₂) ∈ synthActionRel v j ↔ ModalTreeEdge (.node p₁) (.node p₂) j := by
  induction v with
  | boxProp => cases p₁; cases p₂; exact False.elim (hne rfl)
  | @boxSub i _ v ih =>
    obtain ⟨hψ, hi⟩ := isDBINormal_boxSub h v
    cases p₁ with
    | boxSubTop => cases p₂ with
      | boxSubTop => exact False.elim (hne rfl)
      | boxSubChild _ k =>
        rw [mem_synthActionRel_boxSub_top_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, _, hk', h⟩ | ⟨_, _, h⟩)
          · cases h
          · cases h
            exact ModalTreeEdge.boxSub_top_child v ((mem_synthActionRel_root_node_iff v k j).mp hk')
          · cases h
        · intro he; cases he with | boxSub_top_child _ hk =>
            have hk' := (mem_synthActionRel_root_node_iff v k j).mpr hk
            have hjne : j ≠ i := fun eq ↦ hi (eq ▸ mem_targetAgents_of_mem_synthActionRel_root hk')
            exact Or.inr (Or.inl ⟨hjne, k, hk', rfl⟩)
    | boxSubChild _ p₁' => cases p₂ with
      | boxSubTop =>
        rw [mem_synthActionRel_boxSub_child_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        · intro he; cases he
      | boxSubChild _ p₂' =>
        have hne' : p₁' ≠ p₂' := fun heq ↦ hne (congrArg (SynthPos.boxSubChild v) heq)
        rw [mem_synthActionRel_boxSub_child_iff]
        constructor
        · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
          · cases h; exact ModalTreeEdge.boxSub_step v ((ih hψ hne').mp hp)
          · cases h
        · intro he; cases he with
          | boxSub_step _ hp => exact Or.inl ⟨p₂', (ih hψ hne').mpr hp, rfl⟩
  | @boxAnd i _ _ hξ v ih =>
    obtain ⟨hψ, hi⟩ := isDBINormal_boxAnd h hξ v
    cases p₁ with
    | boxAndTop => cases p₂ with
      | boxAndTop => exact False.elim (hne rfl)
      | boxAndChild _ _ k =>
        rw [mem_synthActionRel_boxAnd_top_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, _, hk', h⟩ | ⟨_, _, h⟩)
          · cases h
          · cases h; exact ModalTreeEdge.boxAnd_top_child hξ v
              ((mem_synthActionRel_root_node_iff v k j).mp hk')
          · cases h
        · intro he; cases he with | boxAnd_top_child _ _ hk =>
            have hk' := (mem_synthActionRel_root_node_iff v k j).mpr hk
            have hjne : j ≠ i := fun eq ↦ hi (eq ▸ mem_targetAgents_of_mem_synthActionRel_root hk')
            exact Or.inr (Or.inl ⟨hjne, k, hk', rfl⟩)
    | boxAndChild _ _ p₁' => cases p₂ with
      | boxAndTop =>
        rw [mem_synthActionRel_boxAnd_child_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        · intro he; cases he
      | boxAndChild _ _ p₂' =>
        have hne' : p₁' ≠ p₂' := fun heq ↦ hne (congrArg (SynthPos.boxAndChild hξ v) heq)
        rw [mem_synthActionRel_boxAnd_child_iff]
        constructor
        · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
          · cases h; exact ModalTreeEdge.boxAnd_step hξ v ((ih hψ hne').mp hp)
          · cases h
        · intro he; cases he with
          | boxAnd_step _ _ hp => exact Or.inl ⟨p₂', (ih hψ hne').mpr hp, rfl⟩
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨hψ, hθ, _⟩ := isDBINormal_and_iff.mp h
    cases p₁ with
    | andLeft _ _ p₁' => cases p₂ with
      | andLeft _ _ p₂' =>
        have hne' : p₁' ≠ p₂' := fun heq ↦ hne (congrArg (SynthPos.andLeft v₁ v₂) heq)
        rw [mem_synthActionRel_and_left_iff]
        constructor
        · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
          · cases h; exact ModalTreeEdge.and_left_step v₁ v₂ ((ih₁ hψ hne').mp hp)
          · cases h
        · intro he; cases he with
          | and_left_step _ _ hp => exact Or.inl ⟨p₂', (ih₁ hψ hne').mpr hp, rfl⟩
      | andRight =>
        rw [mem_synthActionRel_and_left_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        · intro he; cases he
    | andRight _ _ p₁' => cases p₂ with
      | andLeft =>
        rw [mem_synthActionRel_and_right_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
        · intro he; cases he
      | andRight _ _ p₂' =>
        have hne' : p₁' ≠ p₂' := fun heq ↦ hne (congrArg (SynthPos.andRight v₁ v₂) heq)
        rw [mem_synthActionRel_and_right_iff]
        constructor
        · rintro (⟨_, hp, h⟩ | ⟨_, h⟩)
          · cases h; exact ModalTreeEdge.and_right_step v₁ v₂ ((ih₂ hθ hne').mp hp)
          · cases h
        · intro he; cases he with
          | and_right_step _ _ hp => exact Or.inl ⟨p₂', (ih₂ hθ hne').mpr hp, rfl⟩

/-- Under DBI normal form, an interior node `.node p` transitions to `.sink` under `j` iff `j`
neither equals `modalTreeLabel p` nor labels an outgoing tree edge from `.node p`. -/
theorem mem_synthActionRel_node_sink_iff {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) (p : SynthPos v) (j : I) :
    (.node p, .sink) ∈ synthActionRel v j ↔
      j ≠ modalTreeLabel p ∧ ∀ p' : SynthPos v, ¬ ModalTreeEdge (.node p) (.node p') j := by
  classical
  have hmem := mem_synthActionRel_iff h v j (.node p) .sink
  have hne := synthNext_root_ne_root v j (.node p)
  constructor
  · intro hs
    have hs' := hmem.mp hs
    refine ⟨fun hj ↦ ?_, fun p' hp' ↦ ?_⟩
    · have hself := (mem_synthActionRel_iff h v j (.node p) (.node p)).mp
        ((mem_synthActionRel_node_self_iff v p j).mpr hj)
      rw [← hs'] at hself; cases hself
    · have hne_p : p ≠ p' := fun heq ↦ modalTreeEdge_irrefl (.node p) j (heq ▸ hp')
      have hnode := (mem_synthActionRel_iff h v j (.node p) (.node p')).mp
        ((mem_synthActionRel_node_node_iff h v hne_p).mpr hp')
      rw [← hs'] at hnode; cases hnode
  · rintro ⟨hnlbl, hnoedge⟩
    rcases hnext : synthNext v j (.node p) with _ | _ | p'
    · exact False.elim (hne hnext)
    · exact hmem.mpr hnext.symm
    · exfalso
      have hrel := (mem_synthActionRel_iff h v j (.node p) (.node p')).mpr hnext.symm
      by_cases heq : p = p'
      · subst heq; exact hnlbl ((mem_synthActionRel_node_self_iff v p j).mp hrel)
      · exact hnoedge p' ((mem_synthActionRel_node_node_iff h v heq).mp hrel)

/-- Under DBI normal form, no tree edge leaving `.node p₁` carries the label
`modalTreeLabel p₁` (`def:Synthtree`, `def:rootp`). -/
theorem modalTreeEdge_agent_ne_src_label {φ : Formula I P} (h : IsDBINormal φ)
    {v : DBIView I P φ} {p₁ p₂ : SynthPos v} {j : I}
    (he : ModalTreeEdge (.node p₁) (.node p₂) j) :
    j ≠ modalTreeLabel p₁ := by
  induction v with
  | boxProp => cases he
  | @boxSub i _ v ih =>
    obtain ⟨hψ, hi⟩ := isDBINormal_boxSub h v
    cases he with
    | boxSub_top_child _ hroot =>
      rw [modalTreeLabel_boxSubTop]
      have hrel := (mem_synthActionRel_root_node_iff v _ j).mpr hroot
      exact fun heq ↦ hi (heq ▸ mem_targetAgents_of_mem_synthActionRel_root hrel)
    | boxSub_step _ hstep => rw [modalTreeLabel_boxSubChild]; exact ih hψ hstep
  | @boxAnd i _ _ hξ v ih =>
    obtain ⟨hψ, hi⟩ := isDBINormal_boxAnd h hξ v
    cases he with
    | boxAnd_top_child _ _ hroot =>
      rw [modalTreeLabel_boxAndTop]
      have hrel := (mem_synthActionRel_root_node_iff v _ j).mpr hroot
      exact fun heq ↦ hi (heq ▸ mem_targetAgents_of_mem_synthActionRel_root hrel)
    | boxAnd_step _ _ hstep => rw [modalTreeLabel_boxAndChild]; exact ih hψ hstep
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨hψ, hθ, _⟩ := isDBINormal_and_iff.mp h
    cases he with
    | and_left_step _ _ hstep => rw [modalTreeLabel_andLeft]; exact ih₁ hψ hstep
    | and_right_step _ _ hstep => rw [modalTreeLabel_andRight]; exact ih₂ hθ hstep

/-- Under DBI normal form, every path in $\mathcal{T}_\varphi$ has a non-self-repeating agent
sequence (`def:rootp`, `def:agseq`). -/
theorem isNsrSeq_agSeq_of_isTreePath {φ : Formula I P} (h : IsDBINormal φ) (v : DBIView I P φ)
    {u : ModalTreeNode v} {σ : List (TreeEdge (ModalTreeNode v) I)}
    (hp : IsTreePath v u σ) :
    IsNsrSeq (agSeq σ) := by
  induction hp with
  | nil => exact isNsrSeq_nil
  | @cons u₁ u₂ i tl he₁ htl ih =>
    cases htl with
    | nil => exact isNsrSeq_singleton i
    | @cons _ u₃ j tl' he₂ =>
      cases u₂ with
      | root => exact False.elim (not_modalTreeEdge_root u₁ i he₁)
      | node p₂ => cases u₃ with
        | root => exact False.elim (not_modalTreeEdge_root (.node p₂) j he₂)
        | node p₃ =>
          simp only [agSeq_cons, isNsrSeq_cons_cons]
          refine ⟨?_, ih⟩
          rw [modalTreeEdge_agent_eq_label he₁]
          exact (modalTreeEdge_agent_ne_src_label h he₂).symm

/-- Under DBI normal form, every root path $\sigma \in \mathrm{RootP}(\varphi)$ has a
non-self-repeating agent sequence `IsNsrSeq (agSeq σ)` (`def:rootp`, `def:agseq`). -/
theorem isNsrSeq_agSeq_of_mem_rootPaths {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) {σ : List (TreeEdge (ModalTreeNode v) I)}
    (hσ : σ ∈ rootPaths v) :
    IsNsrSeq (agSeq σ) :=
  isNsrSeq_agSeq_of_isTreePath h v hσ

end ModalTreeAndActionRel

end Papers.arxiv_2406_10010
