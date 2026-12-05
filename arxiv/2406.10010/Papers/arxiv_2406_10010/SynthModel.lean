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

public import Papers.arxiv_2406_10010.Defs

/-!
# Synthesized Action Models: Transitions, Bisimilarity, and Trees (`arXiv:2406.10010v1`)

This module develops the deterministic transition function, multi-step walk characterization,
action-model bisimilarity and $G$-bisimilarity properties, and modal-syntactic-tree edge
correspondence for the synthesized pointed action model $(\mathcal{U}_\varphi, 0)$ of
Schlögl–Kuznets–Cignarale, *Consistent Update Synthesis via Privatized Beliefs*
(`arXiv:2406.10010v1`).

## Main declarations

- `Papers.arxiv_2406_10010.synthNext`, `Papers.arxiv_2406_10010.mem_synthActionRel_iff`,
  `Papers.arxiv_2406_10010.synthNext_unique`: deterministic transition function for
  $Q^\varphi_j$ and equivalence with relation membership under DBI normal form.
- `Papers.arxiv_2406_10010.synthWalkEnd`, `Papers.arxiv_2406_10010.relWalk_synthActionRel_iff`,
  `Papers.arxiv_2406_10010.relWalkAll_synthActionRel_iff`,
  `Papers.arxiv_2406_10010.hasTopShape_iff_synthWalkEnd`: multi-step walk endpoint and
  $\top$-shape characterizations along `synthWalkEnd`.
- `Papers.arxiv_2406_10010.synthAction_boxSub_groupBisimilar`,
  `Papers.arxiv_2406_10010.synthAction_boxAnd_groupBisimilar`,
  `Papers.arxiv_2406_10010.synthAction_and_left_groupBisimilar`,
  `Papers.arxiv_2406_10010.synthAction_and_right_groupBisimilar`: action-model bisimilarity and
  $G$-bisimilarity between synthesized submodels.
- `Papers.arxiv_2406_10010.mem_synthActionRel_node_self_iff`,
  `Papers.arxiv_2406_10010.mem_synthActionRel_node_node_iff`,
  `Papers.arxiv_2406_10010.mem_synthActionRel_root_node_iff`,
  `Papers.arxiv_2406_10010.modalTreeEdge_agent_eq_label`,
  `Papers.arxiv_2406_10010.modalTreeEdge_agent_ne_src_label`,
  `Papers.arxiv_2406_10010.isNsrSeq_agSeq_of_mem_rootPaths`: exact relation between
  `synthActionRel`, `ModalTreeEdge`, `modalTreeLabel`, and non-self-repeating root paths.

## Source correspondence

- `main.tex`: deterministic transitions of $Q^\varphi_j$ and
  $G$-bisimilarity of submodels.
- `main.tex`: iterated walk and
  $\top$-shape equivalence via `synthWalkEnd`.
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

section SynthActionRelUnpack

/-- Characterization of outgoing edges from `.root` in `DBIView.boxProp`. -/
theorem mem_synthActionRel_boxProp_root_iff {i : I} {ξ : Formula I P} (hξ : IsPropositional ξ)
    (j : I) (e : SynthEvent (DBIView.boxProp (i := i) hξ)) :
    (.root, e) ∈ synthActionRel (DBIView.boxProp (i := i) hξ) j ↔
      (j = i ∧ e = .node (.boxPropTop i hξ)) ∨ (j ≠ i ∧ e = .sink) := by
  constructor
  · rintro (⟨h1, h⟩ | ⟨_, h⟩ | ⟨h1, h⟩ | ⟨_, h⟩ | h) <;> cases h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))

/-- Characterization of outgoing edges from `boxPropTop` in `DBIView.boxProp`. -/
theorem mem_synthActionRel_boxProp_top_iff {i : I} {ξ : Formula I P} (hξ : IsPropositional ξ)
    (j : I) (e : SynthEvent (DBIView.boxProp (i := i) hξ)) :
    (.node (.boxPropTop i hξ), e) ∈ synthActionRel (DBIView.boxProp (i := i) hξ) j ↔
      (j = i ∧ e = .node (.boxPropTop i hξ)) ∨ (j ≠ i ∧ e = .sink) := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, h⟩ | ⟨_, h⟩ | ⟨h1, h⟩ | h) <;> cases h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))

/-- Characterization of outgoing edges from `.root` in `DBIView.boxSub`. -/
theorem mem_synthActionRel_boxSub_root_iff {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    (j : I) (e : SynthEvent (DBIView.boxSub (i := i) v)) :
    (.root, e) ∈ synthActionRel (DBIView.boxSub (i := i) v) j ↔
      (j = i ∧ e = .node (.boxSubTop v)) ∨ (j ≠ i ∧ e = .sink) := by
  constructor
  · rintro (⟨h1, h | h⟩ | ⟨h1, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h) <;> cases h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨hne, rfl⟩)

/-- Characterization of outgoing edges from `boxSubTop` in `DBIView.boxSub`. -/
theorem mem_synthActionRel_boxSub_top_iff {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    (j : I) (e : SynthEvent (DBIView.boxSub (i := i) v)) :
    (.node (.boxSubTop v), e) ∈ synthActionRel (DBIView.boxSub (i := i) v) j ↔
      (j = i ∧ e = .node (.boxSubTop v)) ∨
      (j ≠ i ∧ ∃ k : SynthPos v,
        (.root, .node k) ∈ synthActionRel v j ∧ e = .node (.boxSubChild v k)) ∨
      (j ≠ i ∧ (.root, .sink) ∈ synthActionRel v j ∧ e = .sink) := by
  constructor
  · rintro (⟨h1, h | h⟩ | ⟨_, h⟩ | ⟨h1, k, hk, h⟩ | ⟨h1, hs, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h) <;> cases h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, k, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, hs, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hne, k, hk, rfl⟩ | ⟨hne, hs, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hne, k, hk, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, hs, rfl⟩)))

/-- Characterization of outgoing edges from `boxSubChild` in `DBIView.boxSub`. -/
theorem mem_synthActionRel_boxSub_child_iff {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    (p : SynthPos v) (j : I) (e : SynthEvent (DBIView.boxSub (i := i) v)) :
    (.node (.boxSubChild v p), e) ∈ synthActionRel (DBIView.boxSub (i := i) v) j ↔
      (∃ p₂ : SynthPos v,
        (.node p, .node p₂) ∈ synthActionRel v j ∧ e = .node (.boxSubChild v p₂)) ∨
      ((.node p, .sink) ∈ synthActionRel v j ∧ e = .sink) := by
  constructor
  · rintro (⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, p₂, hp, h⟩ |
        ⟨_, hp, h⟩ | h) <;> cases h
    · exact Or.inl ⟨p₂, hp, rfl⟩
    · exact Or.inr ⟨hp, rfl⟩
  · rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p₂, hp, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))))

/-- Characterization of outgoing edges from `.root` in `DBIView.boxAnd`. -/
theorem mem_synthActionRel_boxAnd_root_iff {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
    (v : DBIView I P ψ) (j : I) (e : SynthEvent (DBIView.boxAnd (i := i) hξ v)) :
    (.root, e) ∈ synthActionRel (DBIView.boxAnd (i := i) hξ v) j ↔
      (j = i ∧ e = .node (.boxAndTop hξ v)) ∨ (j ≠ i ∧ e = .sink) := by
  constructor
  · rintro (⟨h1, h | h⟩ | ⟨h1, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h) <;> cases h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨hne, rfl⟩)

/-- Characterization of outgoing edges from `boxAndTop` in `DBIView.boxAnd`. -/
theorem mem_synthActionRel_boxAnd_top_iff {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
    (v : DBIView I P ψ) (j : I) (e : SynthEvent (DBIView.boxAnd (i := i) hξ v)) :
    (.node (.boxAndTop hξ v), e) ∈ synthActionRel (DBIView.boxAnd (i := i) hξ v) j ↔
      (j = i ∧ e = .node (.boxAndTop hξ v)) ∨
      (j ≠ i ∧ ∃ k : SynthPos v,
        (.root, .node k) ∈ synthActionRel v j ∧ e = .node (.boxAndChild hξ v k)) ∨
      (j ≠ i ∧ (.root, .sink) ∈ synthActionRel v j ∧ e = .sink) := by
  constructor
  · rintro (⟨h1, h | h⟩ | ⟨_, h⟩ | ⟨h1, k, hk, h⟩ | ⟨h1, hs, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h) <;> cases h
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, k, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, hs, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hne, k, hk, rfl⟩ | ⟨hne, hs, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hne, k, hk, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, hs, rfl⟩)))

/-- Characterization of outgoing edges from `boxAndChild` in `DBIView.boxAnd`. -/
theorem mem_synthActionRel_boxAnd_child_iff {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) (p : SynthPos v) (j : I)
    (e : SynthEvent (DBIView.boxAnd (i := i) hξ v)) :
    (.node (.boxAndChild hξ v p), e) ∈ synthActionRel (DBIView.boxAnd (i := i) hξ v) j ↔
      (∃ p₂ : SynthPos v,
        (.node p, .node p₂) ∈ synthActionRel v j ∧ e = .node (.boxAndChild hξ v p₂)) ∨
      ((.node p, .sink) ∈ synthActionRel v j ∧ e = .sink) := by
  constructor
  · rintro (⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, p₂, hp, h⟩ |
        ⟨_, hp, h⟩ | h) <;> cases h
    · exact Or.inl ⟨p₂, hp, rfl⟩
    · exact Or.inr ⟨hp, rfl⟩
  · rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p₂, hp, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))))

/-- Characterization of outgoing edges from `.root` in `DBIView.and`. -/
theorem mem_synthActionRel_and_root_iff {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (j : I)
    (e : SynthEvent (DBIView.and v₁ v₂)) :
    (.root, e) ∈ synthActionRel (DBIView.and v₁ v₂) j ↔
      (∃ k : SynthPos v₁, (.root, .node k) ∈ synthActionRel v₁ j ∧
        e = .node (.andLeft v₁ v₂ k)) ∨
      (∃ k : SynthPos v₂, (.root, .node k) ∈ synthActionRel v₂ j ∧
        e = .node (.andRight v₁ v₂ k)) ∨
      ((∀ k : SynthPos v₁, (.root, .node k) ∉ synthActionRel v₁ j) ∧
       (∀ k : SynthPos v₂, (.root, .node k) ∉ synthActionRel v₂ j) ∧
       e = .sink) := by
  constructor
  · rintro (⟨k₁, hk₁, h⟩ | ⟨k₂, hk₂, h⟩ | ⟨hn₁, hn₂, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h) <;> cases h
    · exact Or.inl ⟨k₁, hk₁, rfl⟩
    · exact Or.inr (Or.inl ⟨k₂, hk₂, rfl⟩)
    · exact Or.inr (Or.inr ⟨hn₁, hn₂, rfl⟩)
  · rintro (⟨k₁, hk₁, rfl⟩ | ⟨k₂, hk₂, rfl⟩ | ⟨hn₁, hn₂, rfl⟩)
    · exact Or.inl ⟨k₁, hk₁, rfl⟩
    · exact Or.inr (Or.inl ⟨k₂, hk₂, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hn₁, hn₂, rfl⟩))

/-- Characterization of outgoing edges from `andLeft` in `DBIView.and`. -/
theorem mem_synthActionRel_and_left_iff {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₁) (j : I)
    (e : SynthEvent (DBIView.and v₁ v₂)) :
    (.node (.andLeft v₁ v₂ p), e) ∈ synthActionRel (DBIView.and v₁ v₂) j ↔
      (∃ p₂ : SynthPos v₁,
        (.node p, .node p₂) ∈ synthActionRel v₁ j ∧ e = .node (.andLeft v₁ v₂ p₂)) ∨
      ((.node p, .sink) ∈ synthActionRel v₁ j ∧ e = .sink) := by
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, p₂, hp, h⟩ | ⟨_, hp, h⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h) <;> cases h
    · exact Or.inl ⟨p₂, hp, rfl⟩
    · exact Or.inr ⟨hp, rfl⟩
  · rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p₂, hp, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))))

/-- Characterization of outgoing edges from `andRight` in `DBIView.and`. -/
theorem mem_synthActionRel_and_right_iff {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₂) (j : I)
    (e : SynthEvent (DBIView.and v₁ v₂)) :
    (.node (.andRight v₁ v₂ p), e) ∈ synthActionRel (DBIView.and v₁ v₂) j ↔
      (∃ p₂ : SynthPos v₂,
        (.node p, .node p₂) ∈ synthActionRel v₂ j ∧ e = .node (.andRight v₁ v₂ p₂)) ∨
      ((.node p, .sink) ∈ synthActionRel v₂ j ∧ e = .sink) := by
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, p₂, hp, h⟩ | ⟨_, hp, h⟩ | h) <;> cases h
    · exact Or.inl ⟨p₂, hp, rfl⟩
    · exact Or.inr ⟨hp, rfl⟩
  · rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p₂, hp, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))))))

/-- Extracting DBI normality and target-agent exclusion for the body of `DBIView.boxSub`. -/
theorem isDBINormal_boxSub {i : I} {ψ : Formula I P}
    (h : IsDBINormal (.box i ψ)) (v : DBIView I P ψ) :
    IsDBINormal ψ ∧ i ∉ targetAgents ψ := by
  rcases isDBINormal_box_cases h with hp | ⟨_, _, rfl, hξ, _, _⟩ | ⟨hψ, hi⟩
  · exact False.elim (v.isDBIGoalFormula.not_isPropositional hp)
  · cases v with | and v₁ _ => exact False.elim (v₁.isDBIGoalFormula.not_isPropositional hξ)
  · exact ⟨hψ, hi⟩

/-- Extracting DBI normality and target-agent exclusion for the body of `DBIView.boxAnd`. -/
theorem isDBINormal_boxAnd {i : I} {ξ ψ : Formula I P}
    (h : IsDBINormal (.box i (.and ξ ψ))) (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
    IsDBINormal ψ ∧ i ∉ targetAgents ψ := by
  rcases isDBINormal_box_cases h with hp | ⟨_, _, heq, _, hψ, hi⟩ | ⟨hχ, _⟩
  · exact False.elim (v.isDBIGoalFormula.not_isPropositional (isPropositional_and_iff.mp hp).2)
  · injection heq with h1 h2; subst h1 h2; exact ⟨hψ, hi⟩
  · exact False.elim ((isDBINormal_and_iff.mp hχ).1.isDBIGoalFormula.not_isPropositional hξ)

/-- Any interior event reachable from `SynthEvent.root` by a $j$-step witnesses
$j \in \mathsf{ta}(\varphi)$. -/
theorem mem_targetAgents_of_mem_synthActionRel_root :
    ∀ {φ : Formula I P} {v : DBIView I P φ} {j : I} {k : SynthPos v},
      (.root, .node k) ∈ synthActionRel v j → j ∈ targetAgents φ
  | _, .boxProp hξ, j, _, hrel => by
    rcases (mem_synthActionRel_boxProp_root_iff hξ j _).mp hrel with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact Set.mem_singleton _
    · cases h
  | _, .boxSub v, j, _, hrel => by
    rcases (mem_synthActionRel_boxSub_root_iff v j _).mp hrel with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact Set.mem_singleton _
    · cases h
  | _, .boxAnd hξ v, j, _, hrel => by
    rcases (mem_synthActionRel_boxAnd_root_iff hξ v j _).mp hrel with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact Set.mem_singleton _
    · cases h
  | _, .and v₁ v₂, j, _, hrel => by
    rcases (mem_synthActionRel_and_root_iff v₁ v₂ j _).mp hrel with
        ⟨_, hk₁, _⟩ | ⟨_, hk₂, _⟩ | ⟨_, _, h⟩
    · exact Set.mem_union_left _ (mem_targetAgents_of_mem_synthActionRel_root hk₁)
    · exact Set.mem_union_right _ (mem_targetAgents_of_mem_synthActionRel_root hk₂)
    · cases h

/-- For every target agent $j \in \mathsf{ta}(\varphi)$, at least one interior event is
$j$-reachable from `SynthEvent.root`. -/
theorem exists_mem_synthActionRel_root_of_mem_targetAgents :
    ∀ {φ : Formula I P} (v : DBIView I P φ) {j : I},
      j ∈ targetAgents φ → ∃ k : SynthPos v, (.root, .node k) ∈ synthActionRel v j
  | _, .boxProp hξ, j, hj => by
    rcases Set.mem_singleton_iff.mp hj with rfl
    exact ⟨.boxPropTop j hξ, (mem_synthActionRel_boxProp_root_iff hξ j _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  | _, .boxSub v, j, hj => by
    rcases Set.mem_singleton_iff.mp hj with rfl
    exact ⟨.boxSubTop v, (mem_synthActionRel_boxSub_root_iff v j _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  | _, .boxAnd hξ v, j, hj => by
    rcases Set.mem_singleton_iff.mp hj with rfl
    exact ⟨.boxAndTop hξ v, (mem_synthActionRel_boxAnd_root_iff hξ v j _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  | _, .and v₁ v₂, j, hj => by
    rcases (Set.mem_union _ _ _).mp hj with hj₁ | hj₂
    · obtain ⟨k₁, hk₁⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₁ hj₁
      exact ⟨.andLeft v₁ v₂ k₁,
        (mem_synthActionRel_and_root_iff v₁ v₂ j _).mpr (Or.inl ⟨k₁, hk₁, rfl⟩)⟩
    · obtain ⟨k₂, hk₂⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₂ hj₂
      exact ⟨.andRight v₁ v₂ k₂,
        (mem_synthActionRel_and_root_iff v₁ v₂ j _).mpr (Or.inr (Or.inl ⟨k₂, hk₂, rfl⟩))⟩

/-- Equivalence between `j ∈ targetAgents φ` and existence of an interior $j$-successor of
`SynthEvent.root`. -/
theorem mem_synthActionRel_root_node_iff_mem_targetAgents {φ : Formula I P}
    (v : DBIView I P φ) (j : I) :
    (∃ k : SynthPos v, (.root, .node k) ∈ synthActionRel v j) ↔ j ∈ targetAgents φ :=
  ⟨fun ⟨_, hk⟩ ↦ mem_targetAgents_of_mem_synthActionRel_root hk,
   exists_mem_synthActionRel_root_of_mem_targetAgents v⟩

/-- Characterization of `(.root, .sink) ∈ synthActionRel v j` in terms of `targetAgents`. -/
theorem mem_synthActionRel_root_sink_iff {φ : Formula I P} (v : DBIView I P φ) (j : I) :
    (.root, .sink) ∈ synthActionRel v j ↔ j ∉ targetAgents φ := by
  induction v with
  | boxProp hξ =>
    rw [mem_synthActionRel_boxProp_root_iff, targetAgents_box, Set.mem_singleton_iff]
    exact ⟨by
        rintro (⟨_, h⟩ | ⟨hne, _⟩)
        · cases h
        · exact hne,
      fun hne ↦ Or.inr ⟨hne, rfl⟩⟩
  | boxSub v _ =>
    rw [mem_synthActionRel_boxSub_root_iff, targetAgents_box, Set.mem_singleton_iff]
    exact ⟨by
        rintro (⟨_, h⟩ | ⟨hne, _⟩)
        · cases h
        · exact hne,
      fun hne ↦ Or.inr ⟨hne, rfl⟩⟩
  | boxAnd hξ v _ =>
    rw [mem_synthActionRel_boxAnd_root_iff, targetAgents_box, Set.mem_singleton_iff]
    exact ⟨by
        rintro (⟨_, h⟩ | ⟨hne, _⟩)
        · cases h
        · exact hne,
      fun hne ↦ Or.inr ⟨hne, rfl⟩⟩
  | and v₁ v₂ _ _ =>
    rw [mem_synthActionRel_and_root_iff, targetAgents_and, Set.mem_union, not_or]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h₁, h₂, _⟩)
      · cases h
      · cases h
      · exact ⟨fun hj₁ ↦ by
            obtain ⟨k₁, hk₁⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₁ hj₁
            exact h₁ k₁ hk₁,
          fun hj₂ ↦ by
            obtain ⟨k₂, hk₂⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₂ hj₂
            exact h₂ k₂ hk₂⟩
    · rintro ⟨hj₁, hj₂⟩
      exact Or.inr (Or.inr ⟨fun _ hk₁ ↦ hj₁ (mem_targetAgents_of_mem_synthActionRel_root hk₁),
        fun _ hk₂ ↦ hj₂ (mem_targetAgents_of_mem_synthActionRel_root hk₂), rfl⟩)

private theorem synthActionRel_root_node_unique {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) {j : I} {k₁ k₂ : SynthPos v}
    (h₁ : (.root, .node k₁) ∈ synthActionRel v j)
    (h₂ : (.root, .node k₂) ∈ synthActionRel v j) : k₁ = k₂ := by
  induction v with
  | boxProp _ => cases k₁; cases k₂; rfl
  | @boxSub i _ v _ =>
    rcases (mem_synthActionRel_boxSub_root_iff v j _).mp h₁ with ⟨rfl, hk₁⟩ | ⟨_, hk₁⟩
    · rcases (mem_synthActionRel_boxSub_root_iff v j _).mp h₂ with ⟨_, hk₂⟩ | ⟨hne, _⟩
      · have e₁ : SynthPos.boxSubTop v = k₁ := SynthEvent.node.inj hk₁.symm
        have e₂ : SynthPos.boxSubTop v = k₂ := SynthEvent.node.inj hk₂.symm
        exact e₁.symm.trans e₂
      · exact False.elim (hne rfl)
    · cases hk₁
  | @boxAnd i _ _ hξ v _ =>
    rcases (mem_synthActionRel_boxAnd_root_iff hξ v j _).mp h₁ with ⟨rfl, hk₁⟩ | ⟨_, hk₁⟩
    · rcases (mem_synthActionRel_boxAnd_root_iff hξ v j _).mp h₂ with ⟨_, hk₂⟩ | ⟨hne, _⟩
      · have e₁ : SynthPos.boxAndTop hξ v = k₁ := SynthEvent.node.inj hk₁.symm
        have e₂ : SynthPos.boxAndTop hξ v = k₂ := SynthEvent.node.inj hk₂.symm
        exact e₁.symm.trans e₂
      · exact False.elim (hne rfl)
    · cases hk₁
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨hψ, hθ, hdisj⟩ := isDBINormal_and_iff.mp h
    rcases (mem_synthActionRel_and_root_iff v₁ v₂ j _).mp h₁ with
        ⟨a₁, ha₁, hk₁⟩ | ⟨a₁, ha₁, hk₁⟩ | ⟨_, _, hk₁⟩ <;> cases hk₁
    · rcases (mem_synthActionRel_and_root_iff v₁ v₂ j _).mp h₂ with
          ⟨a₂, ha₂, hk₂⟩ | ⟨a₂, ha₂, hk₂⟩ | ⟨_, _, hk₂⟩ <;> cases hk₂
      · exact congrArg _ (ih₁ hψ ha₁ ha₂)
      · exact False.elim (Set.disjoint_left.mp hdisj
          (mem_targetAgents_of_mem_synthActionRel_root ha₁)
          (mem_targetAgents_of_mem_synthActionRel_root ha₂))
    · rcases (mem_synthActionRel_and_root_iff v₁ v₂ j _).mp h₂ with
          ⟨a₂, ha₂, hk₂⟩ | ⟨a₂, ha₂, hk₂⟩ | ⟨_, _, hk₂⟩ <;> cases hk₂
      · exact False.elim (Set.disjoint_left.mp hdisj
          (mem_targetAgents_of_mem_synthActionRel_root ha₂)
          (mem_targetAgents_of_mem_synthActionRel_root ha₁))
      · exact congrArg _ (ih₂ hθ ha₁ ha₂)

/-- Under DBI normal form, every target agent $j \in \mathsf{ta}(\varphi)$ uniquely determines
the interior $j$-successor of `SynthEvent.root` (`def:synth_am1`). -/
theorem synthActionRel_root_node_targetAgents {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) {j : I} (hj : j ∈ targetAgents φ) :
    ∃! k : SynthPos v, (.root, .node k) ∈ synthActionRel v j := by
  obtain ⟨k, hk⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v hj
  exact ⟨k, hk, fun _ hk' ↦ synthActionRel_root_node_unique h v hk' hk⟩

end SynthActionRelUnpack

section DeterministicTransition

/-- Deterministic transition function on `SynthEvent v` implementing $Q^\varphi_j$
(`def:synth_am1`). -/
def synthNext {φ : Formula I P} :
    (v : DBIView I P φ) → [DecidableEq I] → I → SynthEvent v → SynthEvent v
  | .boxProp (i := i) hξ, _, j, .root => if j = i then .node (.boxPropTop i hξ) else .sink
  | .boxProp (i := i) hξ, _, j, .node (.boxPropTop _ _) =>
      if j = i then .node (.boxPropTop i hξ) else .sink
  | .boxProp _, _, _, .sink => .sink
  | .boxSub (i := i) v, _, j, .root => if j = i then .node (.boxSubTop v) else .sink
  | .boxSub (i := i) v, _, j, .node (.boxSubTop _) =>
      if j = i then .node (.boxSubTop v) else
        match synthNext v j .root with | .node k => .node (.boxSubChild v k) | _ => .sink
  | .boxSub v, _, j, .node (.boxSubChild _ p) =>
      match synthNext v j (.node p) with | .node p' => .node (.boxSubChild v p') | _ => .sink
  | .boxSub _, _, _, .sink => .sink
  | .boxAnd (i := i) hξ v, _, j, .root => if j = i then .node (.boxAndTop hξ v) else .sink
  | .boxAnd (i := i) hξ v, _, j, .node (.boxAndTop _ _) =>
      if j = i then .node (.boxAndTop hξ v) else
        match synthNext v j .root with | .node k => .node (.boxAndChild hξ v k) | _ => .sink
  | .boxAnd hξ v, _, j, .node (.boxAndChild _ _ p) =>
      match synthNext v j (.node p) with | .node p' => .node (.boxAndChild hξ v p') | _ => .sink
  | .boxAnd _ _, _, _, .sink => .sink
  | .and v₁ v₂, _, j, .root =>
      match synthNext v₁ j .root with
      | .node k => .node (.andLeft v₁ v₂ k)
      | _ => match synthNext v₂ j .root with | .node k => .node (.andRight v₁ v₂ k) | _ => .sink
  | .and v₁ v₂, _, j, .node (.andLeft _ _ p) =>
      match synthNext v₁ j (.node p) with | .node p' => .node (.andLeft v₁ v₂ p') | _ => .sink
  | .and v₁ v₂, _, j, .node (.andRight _ _ p) =>
      match synthNext v₂ j (.node p) with | .node p' => .node (.andRight v₁ v₂ p') | _ => .sink
  | .and _ _, _, _, .sink => .sink

/-- `SynthEvent.sink` transitions to itself under `synthNext`. -/
@[simp] theorem synthActionRel_sink_eq_sink {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (j : I) : synthNext v j .sink = .sink := by cases v <;> rfl

/-- Reduction of `synthNext` at `SynthEvent.root` for `DBIView.boxProp`. -/
@[simp] theorem synthNext_boxProp_root {i : I} {ξ : Formula I P} (hξ : IsPropositional ξ)
    [DecidableEq I] (j : I) :
    synthNext (DBIView.boxProp (i := i) hξ) j .root =
      if j = i then .node (.boxPropTop i hξ) else .sink := by rfl

/-- Reduction of `synthNext` at `boxPropTop` for `DBIView.boxProp`. -/
@[simp] theorem synthNext_boxProp_top {i : I} {ξ : Formula I P} (hξ : IsPropositional ξ)
    [DecidableEq I] (j : I) :
    synthNext (DBIView.boxProp (i := i) hξ) j (.node (.boxPropTop i hξ)) =
      if j = i then .node (.boxPropTop i hξ) else .sink := by rfl

/-- Reduction of `synthNext` at `SynthEvent.root` for `DBIView.boxSub`. -/
@[simp] theorem synthNext_boxSub_root {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    [DecidableEq I] (j : I) :
    synthNext (DBIView.boxSub (i := i) v) j .root =
      if j = i then .node (.boxSubTop v) else .sink := by rfl

/-- Reduction of `synthNext` at `boxSubTop` for `DBIView.boxSub`. -/
@[simp] theorem synthNext_boxSub_top {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    [DecidableEq I] (j : I) :
    synthNext (DBIView.boxSub (i := i) v) j (.node (.boxSubTop v)) =
      if j = i then .node (.boxSubTop v) else
        match synthNext v j .root with
        | .node k => .node (.boxSubChild v k) | _ => .sink := by rfl

/-- Reduction of `synthNext` at `boxSubChild` for `DBIView.boxSub`. -/
@[simp] theorem synthNext_boxSub_child {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
    [DecidableEq I] (j : I) (p : SynthPos v) :
    synthNext (DBIView.boxSub (i := i) v) j (.node (.boxSubChild v p)) =
      match synthNext v j (.node p) with
      | .node p' => .node (.boxSubChild v p') | _ => .sink := by rfl

/-- Reduction of `synthNext` at `SynthEvent.root` for `DBIView.boxAnd`. -/
@[simp] theorem synthNext_boxAnd_root {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
    (v : DBIView I P ψ) [DecidableEq I] (j : I) :
    synthNext (DBIView.boxAnd (i := i) hξ v) j .root =
      if j = i then .node (.boxAndTop hξ v) else .sink := by rfl

/-- Reduction of `synthNext` at `boxAndTop` for `DBIView.boxAnd`. -/
@[simp] theorem synthNext_boxAnd_top {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
    (v : DBIView I P ψ) [DecidableEq I] (j : I) :
    synthNext (DBIView.boxAnd (i := i) hξ v) j (.node (.boxAndTop hξ v)) =
      if j = i then .node (.boxAndTop hξ v) else
        match synthNext v j .root with
        | .node k => .node (.boxAndChild hξ v k) | _ => .sink := by rfl

/-- Reduction of `synthNext` at `boxAndChild` for `DBIView.boxAnd`. -/
@[simp] theorem synthNext_boxAnd_child {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
    (v : DBIView I P ψ) [DecidableEq I] (j : I) (p : SynthPos v) :
    synthNext (DBIView.boxAnd (i := i) hξ v) j (.node (.boxAndChild hξ v p)) =
      match synthNext v j (.node p) with
      | .node p' => .node (.boxAndChild hξ v p') | _ => .sink := by rfl

/-- Reduction of `synthNext` at `SynthEvent.root` for `DBIView.and`. -/
@[simp] theorem synthNext_and_root {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) [DecidableEq I] (j : I) :
    synthNext (DBIView.and v₁ v₂) j .root =
      match synthNext v₁ j .root with
      | .node k => .node (.andLeft v₁ v₂ k)
      | _ =>
          match synthNext v₂ j .root with
          | .node k => .node (.andRight v₁ v₂ k) | _ => .sink := by rfl

/-- Reduction of `synthNext` at `andLeft` for `DBIView.and`. -/
@[simp] theorem synthNext_and_left {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) [DecidableEq I] (j : I) (p : SynthPos v₁) :
    synthNext (DBIView.and v₁ v₂) j (.node (.andLeft v₁ v₂ p)) =
      match synthNext v₁ j (.node p) with
      | .node p' => .node (.andLeft v₁ v₂ p') | _ => .sink := by rfl

/-- Reduction of `synthNext` at `andRight` for `DBIView.and`. -/
@[simp] theorem synthNext_and_right {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) [DecidableEq I] (j : I) (p : SynthPos v₂) :
    synthNext (DBIView.and v₁ v₂) j (.node (.andRight v₁ v₂ p)) =
      match synthNext v₂ j (.node p) with
      | .node p' => .node (.andRight v₁ v₂ p') | _ => .sink := by rfl

/-- `synthNext` never returns `SynthEvent.root`. -/
theorem synthNext_root_ne_root {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (j : I) (e : SynthEvent v) : synthNext v j e ≠ .root := by
  cases v with
  | boxProp => cases e with
    | root => simp only [synthNext_boxProp_root]; split_ifs <;> simp
    | sink => simp
    | node p => cases p; simp only [synthNext_boxProp_top]; split_ifs <;> simp
  | @boxSub i _ v' => cases e with
    | root => simp only [synthNext_boxSub_root]; split_ifs <;> simp
    | sink => simp
    | node p => cases p with
      | boxSubTop =>
        simp only [synthNext_boxSub_top]
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]; cases synthNext v' j .root <;> simp
      | boxSubChild _ p' =>
        simp only [synthNext_boxSub_child]; cases synthNext v' j (.node p') <;> simp
  | @boxAnd i _ _ _ v' => cases e with
    | root => simp only [synthNext_boxAnd_root]; split_ifs <;> simp
    | sink => simp
    | node p => cases p with
      | boxAndTop =>
        simp only [synthNext_boxAnd_top]
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]; cases synthNext v' j .root <;> simp
      | boxAndChild _ _ p' =>
        simp only [synthNext_boxAnd_child]; cases synthNext v' j (.node p') <;> simp
  | and v₁ v₂ => cases e with
    | root =>
      simp only [synthNext_and_root]
      rcases synthNext v₁ j .root with _ | _ | k₁
      · cases synthNext v₂ j .root <;> simp
      · cases synthNext v₂ j .root <;> simp
      · simp
    | sink => simp
    | node p => cases p with
      | andLeft _ _ p' => simp only [synthNext_and_left]; cases synthNext v₁ j (.node p') <;> simp
      | andRight _ _ p' => simp only [synthNext_and_right]; cases synthNext v₂ j (.node p') <;> simp

/-- Every event `e` has an outgoing edge `(e, synthNext v j e)` in `synthActionRel v j`. -/
theorem synthNext_mem_synthActionRel {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (j : I) (e : SynthEvent v) :
    (e, synthNext v j e) ∈ synthActionRel v j := by
  induction v with
  | @boxProp i _ hξ => cases e with
    | root => rw [mem_synthActionRel_boxProp_root_iff]; by_cases hj : j = i <;> simp [hj]
    | sink => simp
    | node p => cases p; rw [mem_synthActionRel_boxProp_top_iff]; by_cases hj : j = i <;> simp [hj]
  | @boxSub i _ v ih => cases e with
    | root => rw [mem_synthActionRel_boxSub_root_iff]; by_cases hj : j = i <;> simp [hj]
    | sink => simp
    | node p => cases p with
      | boxSubTop =>
        rw [mem_synthActionRel_boxSub_top_iff]; simp only [synthNext_boxSub_top]
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hrel := ih .root; have hne := synthNext_root_ne_root v j .root
          rcases hnext : synthNext v j .root with _ | _ | k
          · exact False.elim (hne hnext)
          · rw [hnext] at hrel; exact Or.inr (Or.inr ⟨hj, hrel, rfl⟩)
          · rw [hnext] at hrel; exact Or.inr (Or.inl ⟨hj, k, hrel, rfl⟩)
      | boxSubChild _ p' =>
        rw [mem_synthActionRel_boxSub_child_iff]; simp only [synthNext_boxSub_child]
        have hrel := ih (.node p'); have hne := synthNext_root_ne_root v j (.node p')
        rcases hnext : synthNext v j (.node p') with _ | _ | p₂
        · exact False.elim (hne hnext)
        · rw [hnext] at hrel; exact Or.inr ⟨hrel, rfl⟩
        · rw [hnext] at hrel; exact Or.inl ⟨p₂, hrel, rfl⟩
  | @boxAnd i _ _ hξ v ih => cases e with
    | root => rw [mem_synthActionRel_boxAnd_root_iff]; by_cases hj : j = i <;> simp [hj]
    | sink => simp
    | node p => cases p with
      | boxAndTop =>
        rw [mem_synthActionRel_boxAnd_top_iff]; simp only [synthNext_boxAnd_top]
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hrel := ih .root; have hne := synthNext_root_ne_root v j .root
          rcases hnext : synthNext v j .root with _ | _ | k
          · exact False.elim (hne hnext)
          · rw [hnext] at hrel; exact Or.inr (Or.inr ⟨hj, hrel, rfl⟩)
          · rw [hnext] at hrel; exact Or.inr (Or.inl ⟨hj, k, hrel, rfl⟩)
      | boxAndChild _ _ p' =>
        rw [mem_synthActionRel_boxAnd_child_iff]; simp only [synthNext_boxAnd_child]
        have hrel := ih (.node p'); have hne := synthNext_root_ne_root v j (.node p')
        rcases hnext : synthNext v j (.node p') with _ | _ | p₂
        · exact False.elim (hne hnext)
        · rw [hnext] at hrel; exact Or.inr ⟨hrel, rfl⟩
        · rw [hnext] at hrel; exact Or.inl ⟨p₂, hrel, rfl⟩
  | and v₁ v₂ ih₁ ih₂ => cases e with
    | root =>
      rw [mem_synthActionRel_and_root_iff]; simp only [synthNext_and_root]
      have hrel₁ := ih₁ .root; have hne₁ := synthNext_root_ne_root v₁ j .root
      rcases h1 : synthNext v₁ j .root with _ | _ | k₁
      · exact False.elim (hne₁ h1)
      · rw [h1] at hrel₁
        have hn₁ : ∀ k, (.root, .node k) ∉ synthActionRel v₁ j := fun k hk ↦
          (mem_synthActionRel_root_sink_iff v₁ j).mp hrel₁
            (mem_targetAgents_of_mem_synthActionRel_root hk)
        have hrel₂ := ih₂ .root; have hne₂ := synthNext_root_ne_root v₂ j .root
        rcases h2 : synthNext v₂ j .root with _ | _ | k₂
        · exact False.elim (hne₂ h2)
        · rw [h2] at hrel₂
          have hn₂ : ∀ k, (.root, .node k) ∉ synthActionRel v₂ j := fun k hk ↦
            (mem_synthActionRel_root_sink_iff v₂ j).mp hrel₂
              (mem_targetAgents_of_mem_synthActionRel_root hk)
          exact Or.inr (Or.inr ⟨hn₁, hn₂, rfl⟩)
        · rw [h2] at hrel₂; exact Or.inr (Or.inl ⟨k₂, hrel₂, rfl⟩)
      · rw [h1] at hrel₁; exact Or.inl ⟨k₁, hrel₁, rfl⟩
    | sink => simp
    | node p => cases p with
      | andLeft _ _ p' =>
        rw [mem_synthActionRel_and_left_iff]; simp only [synthNext_and_left]
        have hrel := ih₁ (.node p'); have hne := synthNext_root_ne_root v₁ j (.node p')
        rcases hnext : synthNext v₁ j (.node p') with _ | _ | p₂
        · exact False.elim (hne hnext)
        · rw [hnext] at hrel; exact Or.inr ⟨hrel, rfl⟩
        · rw [hnext] at hrel; exact Or.inl ⟨p₂, hrel, rfl⟩
      | andRight _ _ p' =>
        rw [mem_synthActionRel_and_right_iff]; simp only [synthNext_and_right]
        have hrel := ih₂ (.node p'); have hne := synthNext_root_ne_root v₂ j (.node p')
        rcases hnext : synthNext v₂ j (.node p') with _ | _ | p₂
        · exact False.elim (hne hnext)
        · rw [hnext] at hrel; exact Or.inr ⟨hrel, rfl⟩
        · rw [hnext] at hrel; exact Or.inl ⟨p₂, hrel, rfl⟩

/-- Main determinism theorem (`def:synth_am1`): under DBI normal form, `synthActionRel v j`
is the graph of the deterministic transition function `synthNext v j`. -/
theorem mem_synthActionRel_iff {φ : Formula I P} (h : IsDBINormal φ) (v : DBIView I P φ)
    [DecidableEq I] (j : I) (e₁ e₂ : SynthEvent v) :
    (e₁, e₂) ∈ synthActionRel v j ↔ e₂ = synthNext v j e₁ := by
  induction v with
  | @boxProp i _ hξ =>
    refine ⟨?_, fun heq ↦ heq ▸ synthNext_mem_synthActionRel (.boxProp hξ) j e₁⟩
    cases e₁ with
    | root =>
      rw [mem_synthActionRel_boxProp_root_iff]
      rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩) <;> simp [*]
    | sink => simp
    | node p =>
      cases p; rw [mem_synthActionRel_boxProp_top_iff]
      rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩) <;> simp [*]
  | @boxSub i _ v ih =>
    have hψ := (isDBINormal_boxSub h v).1
    refine ⟨?_, fun heq ↦ heq ▸ synthNext_mem_synthActionRel (.boxSub v) j e₁⟩
    cases e₁ with
    | root =>
      rw [mem_synthActionRel_boxSub_root_iff]
      rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩) <;> simp [*]
    | sink => simp
    | node p => cases p with
      | boxSubTop =>
        rw [mem_synthActionRel_boxSub_top_iff]; simp only [synthNext_boxSub_top]
        rintro (⟨rfl, rfl⟩ | ⟨hne, k, hk, rfl⟩ | ⟨hne, hs, rfl⟩)
        · simp
        · simp [hne, ← (ih hψ .root (.node k)).mp hk]
        · simp [hne, ← (ih hψ .root .sink).mp hs]
      | boxSubChild _ p' =>
        rw [mem_synthActionRel_boxSub_child_iff]; simp only [synthNext_boxSub_child]
        rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
        · simp [← (ih hψ (.node p') (.node p₂)).mp hp]
        · simp [← (ih hψ (.node p') .sink).mp hp]
  | @boxAnd i _ _ hξ v ih =>
    have hψ := (isDBINormal_boxAnd h hξ v).1
    refine ⟨?_, fun heq ↦ heq ▸ synthNext_mem_synthActionRel (.boxAnd hξ v) j e₁⟩
    cases e₁ with
    | root =>
      rw [mem_synthActionRel_boxAnd_root_iff]
      rintro (⟨rfl, rfl⟩ | ⟨hne, rfl⟩) <;> simp [*]
    | sink => simp
    | node p => cases p with
      | boxAndTop =>
        rw [mem_synthActionRel_boxAnd_top_iff]; simp only [synthNext_boxAnd_top]
        rintro (⟨rfl, rfl⟩ | ⟨hne, k, hk, rfl⟩ | ⟨hne, hs, rfl⟩)
        · simp
        · simp [hne, ← (ih hψ .root (.node k)).mp hk]
        · simp [hne, ← (ih hψ .root .sink).mp hs]
      | boxAndChild _ _ p' =>
        rw [mem_synthActionRel_boxAnd_child_iff]; simp only [synthNext_boxAnd_child]
        rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
        · simp [← (ih hψ (.node p') (.node p₂)).mp hp]
        · simp [← (ih hψ (.node p') .sink).mp hp]
  | and v₁ v₂ ih₁ ih₂ =>
    obtain ⟨hψ, hθ, hdisj⟩ := isDBINormal_and_iff.mp h
    refine ⟨?_, fun heq ↦ heq ▸ synthNext_mem_synthActionRel (.and v₁ v₂) j e₁⟩
    cases e₁ with
    | root =>
      rw [mem_synthActionRel_and_root_iff]; simp only [synthNext_and_root]
      rintro (⟨k₁, hk₁, rfl⟩ | ⟨k₂, hk₂, rfl⟩ | ⟨hn₁, hn₂, rfl⟩)
      · simp [← (ih₁ hψ .root (.node k₁)).mp hk₁]
      · have hj₁ : j ∉ targetAgents _ :=
          Set.disjoint_right.mp hdisj (mem_targetAgents_of_mem_synthActionRel_root hk₂)
        have hs₁ := (ih₁ hψ .root .sink).mp ((mem_synthActionRel_root_sink_iff v₁ j).mpr hj₁)
        rw [← hs₁, ← (ih₂ hθ .root (.node k₂)).mp hk₂]
      · have hs₁ : (.root, .sink) ∈ synthActionRel v₁ j :=
          (mem_synthActionRel_root_sink_iff v₁ j).mpr fun hj₁ ↦ by
            obtain ⟨k₁, hk₁⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₁ hj₁
            exact hn₁ k₁ hk₁
        have hs₂ : (.root, .sink) ∈ synthActionRel v₂ j :=
          (mem_synthActionRel_root_sink_iff v₂ j).mpr fun hj₂ ↦ by
            obtain ⟨k₂, hk₂⟩ := exists_mem_synthActionRel_root_of_mem_targetAgents v₂ hj₂
            exact hn₂ k₂ hk₂
        rw [← (ih₁ hψ .root .sink).mp hs₁, ← (ih₂ hθ .root .sink).mp hs₂]
    | sink => simp
    | node p => cases p with
      | andLeft _ _ p' =>
        rw [mem_synthActionRel_and_left_iff]; simp only [synthNext_and_left]
        rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
        · rw [← (ih₁ hψ (.node p') (.node p₂)).mp hp]
        · rw [← (ih₁ hψ (.node p') .sink).mp hp]
      | andRight _ _ p' =>
        rw [mem_synthActionRel_and_right_iff]; simp only [synthNext_and_right]
        rintro (⟨p₂, hp, rfl⟩ | ⟨hp, rfl⟩)
        · rw [← (ih₂ hθ (.node p') (.node p₂)).mp hp]
        · rw [← (ih₂ hθ (.node p') .sink).mp hp]

/-- Uniqueness of successors in `synthActionRel v j` under DBI normal form. -/
theorem synthNext_unique {φ : Formula I P} (h : IsDBINormal φ) (v : DBIView I P φ)
    {j : I} {e₁ e₂ e₃ : SynthEvent v}
    (h₁₂ : (e₁, e₂) ∈ synthActionRel v j) (h₁₃ : (e₁, e₃) ∈ synthActionRel v j) :
    e₂ = e₃ := by
  classical
  rw [(mem_synthActionRel_iff h v j e₁ e₂).mp h₁₂, (mem_synthActionRel_iff h v j e₁ e₃).mp h₁₃]

/-- Characterization of `synthNext v j .root = .node k` under DBI normal form. -/
theorem synthNext_root_mem_node_iff {φ : Formula I P} (h : IsDBINormal φ) (v : DBIView I P φ)
    [DecidableEq I] (j : I) (k : SynthPos v) :
    synthNext v j .root = .node k ↔ (.root, .node k) ∈ synthActionRel v j :=
  ((mem_synthActionRel_iff h v j .root (.node k)).trans eq_comm).symm

/-- `synthNext v j .root = .sink` iff `j ∉ targetAgents φ`. -/
theorem synthNext_root_eq_sink_iff {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (j : I) :
    synthNext v j .root = .sink ↔ j ∉ targetAgents φ := by
  induction v with
  | @boxProp i _ _ =>
    simp only [synthNext_boxProp_root, targetAgents_box, Set.mem_singleton_iff]
    by_cases hj : j = i <;> simp [hj]
  | @boxSub i _ _ _ =>
    simp only [synthNext_boxSub_root, targetAgents_box, Set.mem_singleton_iff]
    by_cases hj : j = i <;> simp [hj]
  | @boxAnd i _ _ _ _ _ =>
    simp only [synthNext_boxAnd_root, targetAgents_box, Set.mem_singleton_iff]
    by_cases hj : j = i <;> simp [hj]
  | and v₁ v₂ ih₁ ih₂ =>
    simp only [synthNext_and_root, targetAgents_and, Set.mem_union, not_or]
    have hne₁ := synthNext_root_ne_root v₁ j .root
    have hne₂ := synthNext_root_ne_root v₂ j .root
    rcases h1 : synthNext v₁ j .root with _ | _ | k₁
    · exact False.elim (hne₁ h1)
    · rcases h2 : synthNext v₂ j .root with _ | _ | k₂
      · exact False.elim (hne₂ h2)
      · simp [ih₁.mp h1, ih₂.mp h2]
      · simp only [reduceCtorEq, false_iff, not_and]
        intro _ hj₂; have hs₂ := ih₂.mpr hj₂; rw [h2] at hs₂; cases hs₂
    · simp only [reduceCtorEq, false_iff, not_and]
      intro hj₁ _; have hs₁ := ih₁.mpr hj₁; rw [h1] at hs₁; cases hs₁

/-- Existence of an interior `synthNext` successor of `SynthEvent.root` characterizes
`j ∈ targetAgents φ`. -/
theorem synthNext_root_isNode_iff {φ : Formula I P} (v : DBIView I P φ)
    [DecidableEq I] (j : I) :
    (∃ k : SynthPos v, synthNext v j .root = .node k) ↔ j ∈ targetAgents φ := by
  have hne := synthNext_root_ne_root v j .root
  have hs := synthNext_root_eq_sink_iff v j
  constructor
  · rintro ⟨k, hk⟩; by_contra hj; rw [hs.mpr hj] at hk; cases hk
  · intro hj
    rcases hnext : synthNext v j .root with _ | _ | k
    · exact False.elim (hne hnext)
    · exact False.elim (hs.mp hnext hj)
    · exact ⟨k, rfl⟩

/-- Iterated deterministic walk endpoint in `SynthEvent v` along an agent list. -/
def synthWalkEnd {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I] :
    SynthEvent v → List I → SynthEvent v
  | α, [] => α
  | α, j :: s => synthWalkEnd v (synthNext v j α) s

@[simp] theorem synthWalkEnd_nil {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (α : SynthEvent v) : synthWalkEnd v α [] = α := by rfl

@[simp] theorem synthWalkEnd_cons {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (α : SynthEvent v) (j : I) (s : List I) :
    synthWalkEnd v α (j :: s) = synthWalkEnd v (synthNext v j α) s := by rfl

/-- Concatenation law for `synthWalkEnd`. -/
theorem synthWalkEnd_append {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (α : SynthEvent v) (s₁ s₂ : List I) :
    synthWalkEnd v α (s₁ ++ s₂) = synthWalkEnd v (synthWalkEnd v α s₁) s₂ := by
  induction s₁ generalizing α with | nil => rfl | cons j s₁ ih => simp [ih]

/-- `SynthEvent.sink` is preserved along any `synthWalkEnd`. -/
@[simp] theorem synthWalkEnd_sink {φ : Formula I P} (v : DBIView I P φ) [DecidableEq I]
    (s : List I) : synthWalkEnd v .sink s = .sink := by
  induction s with | nil => rfl | cons j s ih => simp [ih]

/-- Under DBI normal form, `RelWalk (synthActionRel v) α s β` holds iff `β = synthWalkEnd v α s`. -/
theorem relWalk_synthActionRel_iff {φ : Formula I P} (h : IsDBINormal φ) (v : DBIView I P φ)
    [DecidableEq I] (α : SynthEvent v) (s : List I) (β : SynthEvent v) :
    RelWalk (synthActionRel v) α s β ↔ β = synthWalkEnd v α s := by
  induction s generalizing α with
  | nil => exact ⟨fun hw ↦ by cases hw; rfl, fun hβ ↦ hβ ▸ RelWalk.nil _⟩
  | cons j s ih =>
    constructor
    · intro hw; cases hw with | cons hstep hrest =>
        rw [(mem_synthActionRel_iff h v j α _).mp hstep] at hrest
        exact (ih (synthNext v j α)).mp hrest
    · intro hβ; subst hβ
      exact RelWalk.cons ((mem_synthActionRel_iff h v j α _).mpr rfl) ((ih _).mpr rfl)

/-- Every event `α` admits a `RelWalk` in `synthActionRel v` along any agent sequence `s`. -/
theorem exists_relWalk_synthActionRel {φ : Formula I P} (v : DBIView I P φ)
    (α : SynthEvent v) (s : List I) :
    ∃ β : SynthEvent v, RelWalk (synthActionRel v) α s β := by
  classical
  induction s generalizing α with
  | nil => exact ⟨α, RelWalk.nil α⟩
  | cons j s ih =>
    obtain ⟨β, hβ⟩ := ih (synthNext v j α)
    exact ⟨β, RelWalk.cons (synthNext_mem_synthActionRel v j α) hβ⟩

/-- Under DBI normal form, `RelWalk (synthActionRel v)` has a unique endpoint. -/
theorem relWalk_synthActionRel_unique {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) {α β₁ β₂ : SynthEvent v} {s : List I}
    (h₁ : RelWalk (synthActionRel v) α s β₁) (h₂ : RelWalk (synthActionRel v) α s β₂) :
    β₁ = β₂ := by
  classical
  rw [(relWalk_synthActionRel_iff h v α s β₁).mp h₁,
    (relWalk_synthActionRel_iff h v α s β₂).mp h₂]

/-- `ModalSeqPred θ` is closed under list prefixes. -/
theorem ModalSeqPred.isPrefix {θ : Formula I P} {s t : List I}
    (hs : ModalSeqPred θ s) (ht : t <+: s) : ModalSeqPred θ t := by
  induction hs generalizing t with
  | empty θ => rcases List.prefix_nil.mp ht with rfl; exact ModalSeqPred.empty θ
  | @box_step i θ s _ ih =>
    cases t with
    | nil => exact ModalSeqPred.empty (.box i θ)
    | cons a t' => rcases List.cons_prefix_cons.mp ht with ⟨rfl, ht'⟩; exact .box_step (ih ht')
  | neg _ ih => exact .neg (ih ht)
  | and_left _ ih => exact .and_left (ih ht)
  | and_right _ ih => exact .and_right (ih ht)

/-- `ModalSeqPred θ` is closed under `List.take`. -/
theorem ModalSeqPred.take {θ : Formula I P} {s : List I} (hs : ModalSeqPred θ s) (k : ℕ) :
    ModalSeqPred θ (s.take k) :=
  hs.isPrefix (List.take_prefix k s)

/-- Base characterization of `RelWalkAll` on `[]`. -/
@[simp] theorem relWalkAll_synthActionRel_nil {φ : Formula I P} (v : DBIView I P φ)
    (Pred : SynthEvent v → Prop) (α : SynthEvent v) :
    RelWalkAll (synthActionRel v) Pred α [] ↔ Pred α :=
  ⟨fun h ↦ by cases h with | nil hp => exact hp, RelWalkAll.nil⟩

/-- Step characterization of `RelWalkAll` on `j :: s` under DBI normal form. -/
theorem relWalkAll_synthActionRel_cons {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] (Pred : SynthEvent v → Prop)
    (α : SynthEvent v) (j : I) (s : List I) :
    RelWalkAll (synthActionRel v) Pred α (j :: s) ↔
      Pred α ∧ RelWalkAll (synthActionRel v) Pred (synthNext v j α) s := by
  constructor
  · intro hw; cases hw with | cons hp hstep hrest =>
      rw [(mem_synthActionRel_iff h v j α _).mp hstep] at hrest; exact ⟨hp, hrest⟩
  · rintro ⟨hp, hrest⟩
    exact RelWalkAll.cons hp ((mem_synthActionRel_iff h v j α _).mpr rfl) hrest

/-- Characterization of `RelWalkAll` via prefixes along `synthWalkEnd`. -/
theorem relWalkAll_synthActionRel_iff {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] (Pred : SynthEvent v → Prop)
    (α : SynthEvent v) (s : List I) :
    RelWalkAll (synthActionRel v) Pred α s ↔
      ∀ t : List I, t <+: s → Pred (synthWalkEnd v α t) := by
  induction s generalizing α with
  | nil =>
    rw [relWalkAll_synthActionRel_nil]
    exact ⟨fun hp t ht ↦ by rcases List.prefix_nil.mp ht with rfl; exact hp,
      fun hall ↦ hall [] (List.prefix_refl [])⟩
  | cons j s ih =>
    rw [relWalkAll_synthActionRel_cons h v Pred α j s, ih]
    constructor
    · rintro ⟨hp, hrest⟩ t ht
      cases t with
      | nil => exact hp
      | cons a t' => rcases List.cons_prefix_cons.mp ht with ⟨rfl, ht'⟩; exact hrest t' ht'
    · intro hall
      exact ⟨hall [] List.nil_prefix, fun t' ht' ↦ hall (j :: t')
        (List.cons_prefix_cons.mpr ⟨rfl, ht'⟩)⟩

/-- Characterization of `RelWalkAll` via `List.take` prefixes along `synthWalkEnd`. -/
theorem relWalkAll_synthActionRel_iff_take {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] (Pred : SynthEvent v → Prop)
    (α : SynthEvent v) (s : List I) :
    RelWalkAll (synthActionRel v) Pred α s ↔
      ∀ k ≤ s.length, Pred (synthWalkEnd v α (s.take k)) := by
  induction s generalizing α with
  | nil =>
    rw [relWalkAll_synthActionRel_nil]
    exact ⟨fun hp k hk ↦ by simp [Nat.eq_zero_of_le_zero hk, hp], fun hk ↦ hk 0 (Nat.le_refl 0)⟩
  | cons j s ih =>
    rw [relWalkAll_synthActionRel_cons h v Pred α j s, ih]
    constructor
    · rintro ⟨hp, hrest⟩ k hk
      cases k with | zero => exact hp | succ k' => exact hrest k' (Nat.succ_le_succ_iff.mp hk)
    · intro htake
      exact ⟨htake 0 (Nat.zero_le _), fun k' hk' ↦ htake (k' + 1) (Nat.succ_le_succ hk')⟩

/-- Definitional characterization of `HasTopShape`. -/
theorem hasTopShape_iff {φ : Formula I P} (v : DBIView I P φ) (α₀ : SynthEvent v)
    (θ : Formula I P) :
    HasTopShape v α₀ θ ↔
      ∀ s : List I, ModalSeqPred θ s →
        RelWalkAll (synthActionRel v) (fun α ↦ synthActionPre α = .top) α₀ s :=
  Iff.rfl

/-- Definitional characterization of `IsIndependent`. -/
theorem isIndependent_iff {φ : Formula I P} (v : DBIView I P φ) (θ : Formula I P) :
    IsIndependent v θ ↔ HasTopShape v .root θ :=
  Iff.rfl

/-- Equivalence between `HasTopShape v α₀ θ` and precondition `= .top` at every `synthWalkEnd`
endpoint of `ModalSeqPred θ` (`def:independent`). -/
theorem hasTopShape_iff_synthWalkEnd {φ : Formula I P} (h : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] (α₀ : SynthEvent v) (θ : Formula I P) :
    HasTopShape v α₀ θ ↔
      ∀ s : List I, ModalSeqPred θ s → synthActionPre (synthWalkEnd v α₀ s) = .top := by
  constructor
  · intro htop s hs
    exact (relWalkAll_synthActionRel_iff h v _ α₀ s).mp (htop s hs) s (List.prefix_refl s)
  · intro hall s hs
    rw [relWalkAll_synthActionRel_iff h]; exact fun t ht ↦ hall t (hs.isPrefix ht)

/-- If $\theta$ has $\top$-shape w.r.t. $\alpha_0$, then $\mathrm{pre}^\varphi(\alpha_0) = \top$. -/
theorem hasTopShape_pre_eq_top {φ : Formula I P} {v : DBIView I P φ} {α₀ : SynthEvent v}
    {θ : Formula I P} (h : HasTopShape v α₀ θ) : synthActionPre α₀ = .top :=
  (relWalkAll_synthActionRel_nil v _ α₀).mp (h [] (ModalSeqPred.empty θ))

/-- $\top$-shape for `.bot`. -/
@[simp] theorem hasTopShape_bot_iff {φ : Formula I P} (v : DBIView I P φ)
    (α₀ : SynthEvent v) : HasTopShape v α₀ .bot ↔ synthActionPre α₀ = .top :=
  ⟨hasTopShape_pre_eq_top, fun htop _ hs ↦ by cases hs; exact RelWalkAll.nil htop⟩

/-- $\top$-shape for atomic propositions `.var p`. -/
@[simp] theorem hasTopShape_var_iff {φ : Formula I P} (v : DBIView I P φ)
    (α₀ : SynthEvent v) (p : P) :
    HasTopShape v α₀ (.var p) ↔ synthActionPre α₀ = .top :=
  ⟨hasTopShape_pre_eq_top, fun htop _ hs ↦ by cases hs; exact RelWalkAll.nil htop⟩

/-- $\top$-shape invariance under negation. -/
@[simp] theorem hasTopShape_neg_iff {φ : Formula I P} (v : DBIView I P φ)
    (α₀ : SynthEvent v) (θ : Formula I P) :
    HasTopShape v α₀ θ.neg ↔ HasTopShape v α₀ θ := by
  constructor
  · intro h s hs; exact h s (.neg hs)
  · intro h s hs; cases hs with | empty => exact h [] (.empty θ) | neg hs' => exact h s hs'

/-- $\top$-shape distributes over conjunction. -/
@[simp] theorem hasTopShape_and_iff {φ : Formula I P} (v : DBIView I P φ)
    (α₀ : SynthEvent v) (θ₁ θ₂ : Formula I P) :
    HasTopShape v α₀ (θ₁.and θ₂) ↔ HasTopShape v α₀ θ₁ ∧ HasTopShape v α₀ θ₂ := by
  constructor
  · intro h; exact ⟨fun s hs ↦ h s (.and_left hs), fun s hs ↦ h s (.and_right hs)⟩
  · rintro ⟨h₁, h₂⟩ s hs
    cases hs with
    | empty => exact h₁ [] (.empty θ₁)
    | and_left hs' => exact h₁ s hs'
    | and_right hs' => exact h₂ s hs'

/-- Recursive characterization of $\top$-shape for boxed formulas under DBI normal form. -/
theorem hasTopShape_box_iff {φ : Formula I P} (h : IsDBINormal φ) (v : DBIView I P φ)
    [DecidableEq I] (α₀ : SynthEvent v) (i : I) (η : Formula I P) :
    HasTopShape v α₀ (.box i η) ↔
      synthActionPre α₀ = .top ∧ HasTopShape v (synthNext v i α₀) η := by
  constructor
  · intro htop
    refine ⟨hasTopShape_pre_eq_top htop, fun s hs ↦ ?_⟩
    exact ((relWalkAll_synthActionRel_cons h v _ α₀ i s).mp
      (htop (i :: s) (ModalSeqPred.box_step hs))).2
  · rintro ⟨htop, hη⟩ s hs
    cases hs with
    | empty => exact RelWalkAll.nil htop
    | box_step hs' => exact (relWalkAll_synthActionRel_cons h v _ α₀ i _).mpr ⟨htop, hη _ hs'⟩

end DeterministicTransition

end Papers.arxiv_2406_10010
