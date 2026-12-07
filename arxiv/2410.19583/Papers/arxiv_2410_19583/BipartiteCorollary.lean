module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.MainTheorem

/-!
# Section 3.4, Uncountable Non-Vacuity Witnesses, and Section 3.2 Proof-Step Counterexamples

Formalizes Section 3.4 (the bipartite wasteful-matching hindrance corollary, `cor: main corollary`),
concrete uncountable ($\aleph_1$) intended-domain non-vacuity witnesses, and compiling
counterexamples to two intermediate proof steps in Section 3.2 of Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19583.bipartiteToWeb`,
  `Papers.arxiv_2410_19583.isVertexCover_toSimpleGraph_iff_isSeparator`,
  `Papers.arxiv_2410_19583.bipartiteMatchingLinkage`,
  `Papers.arxiv_2410_19583.bipartiteGraph_wasteful_isHindered`,
  `Papers.arxiv_2410_19583.simpleGraph_wasteful_isHindered`: canonical directed-web orientation
  of a bipartite graph, vertex-cover / separator equivalence, and the wasteful-matching bipartite
  hindrance corollary (`cor: main corollary`, Section 1 & Section 3.4, lines 154–157 and 754–768).
- `Papers.arxiv_2410_19583.uncountable_regular_wasteful_web_witness`,
  `Papers.arxiv_2410_19583.uncountable_bipartite_wasteful_witness`,
  `Papers.arxiv_2410_19583.uncountable_simpleBipartite_wasteful_witness`: non-degenerate
  uncountable ($\aleph_1$) witnesses in universe `u` jointly instantiating the main web and
  bipartite hindrance theorems together with the Section 3.2–3.3 recursion invariants.
- `Papers.arxiv_2410_19583.key_lemma_step_terVert_mem_B0_counterexample`,
  `Papers.arxiv_2410_19583.cor_less_than_k_lose_first_hit_counterexample`: real-carrier
  counterexamples on an uncountable regular wasteful `PartiallyLinkedWeb` witnessing two local
  proof-step oversights in Section 3.2.

## Source correspondence

- Section 1 & Section 3.4 (`arXiv:2410.19583v2`, `cor: main corollary`): `bipartiteToWeb`,
  `isVertexCover_toSimpleGraph_iff_isSeparator`, `bipartiteGraph_wasteful_isHindered`,
  `simpleGraph_wasteful_isHindered`.

## Formalization Notes

None for Section 3.4 (`cor: main corollary`). For Section 3.2,
`key_lemma_step_terVert_mem_B0_counterexample` and `cor_less_than_k_lose_first_hit_counterexample`
witness two local case-analysis oversights in `lem: key lemma` (lines 554–564) and
`cor: less than k lose` (lines 587–590) of `arXiv:2410.19583v2`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_19583

open Cardinal Ordinal Set

universe u

/-! ### 1. Section 3.4: Bipartite Orientation Web and Wasteful-Matching Hindrance Corollary -/

section BipartiteCorollary

section PartForm

variable {A B : Type u}

/-- The oriented web $\mathcal{W} = (D, A, B)$ on `A ⊕ B` associated to `G : BipartiteGraph A B`,
orienting every edge of `G` from `Sum.inl a` (`a : A`) towards `Sum.inr b` (`b : B`). -/
def bipartiteToWeb (G : BipartiteGraph A B) : Web (A ⊕ B) where
  D := ⟨fun x y ↦ ∃ (a : A) (b : B), G.Adj a b ∧ x = Sum.inl a ∧ y = Sum.inr b⟩
  A := Set.range Sum.inl
  B := Set.range Sum.inr
  isOriented := by rintro x y ⟨_, _, _, rfl, rfl⟩ ⟨_, _, _, h, _⟩; exact Sum.inr_ne_inl h
  no_in_A := by rintro x y ⟨_, rfl⟩ ⟨_, _, _, _, h⟩; exact Sum.inl_ne_inr h
  no_out_B := by rintro x y ⟨_, rfl⟩ ⟨_, _, _, h, _⟩; exact Sum.inr_ne_inl h

/-- The source set of `bipartiteToWeb G` is `Set.range Sum.inl`. -/
@[simp] theorem bipartiteToWeb_A (G : BipartiteGraph A B) :
    (bipartiteToWeb G).A = Set.range Sum.inl := by rfl

/-- The target set of `bipartiteToWeb G` is `Set.range Sum.inr`. -/
@[simp] theorem bipartiteToWeb_B (G : BipartiteGraph A B) :
    (bipartiteToWeb G).B = Set.range Sum.inr := by rfl

/-- Arc characterization in `bipartiteToWeb G`. -/
theorem bipartiteToWeb_D_adj (G : BipartiteGraph A B) (x y : A ⊕ B) :
    (bipartiteToWeb G).D.Adj x y ↔
      ∃ (a : A) (b : B), G.Adj a b ∧ x = Sum.inl a ∧ y = Sum.inr b := by rfl

/-- Edges from `Sum.inl a` to `Sum.inr b` in `bipartiteToWeb G` match `G.Adj a b`. -/
@[simp] theorem bipartiteToWeb_D_adj_inl_inr (G : BipartiteGraph A B) (a : A) (b : B) :
    (bipartiteToWeb G).D.Adj (Sum.inl a) (Sum.inr b) ↔ G.Adj a b := by
  simp [bipartiteToWeb_D_adj]

private lemma bipartiteToWeb_D_not_adj_inr (G : BipartiteGraph A B) (b : B) (y : A ⊕ B) :
    ¬ (bipartiteToWeb G).D.Adj (Sum.inr b) y := by
  rintro ⟨_, _, _, h, _⟩; exact Sum.inr_ne_inl h

private def bipEdgeTrail (a : A) (b : B) : Trail (A ⊕ B) := ⟨Sum.inl a, [Sum.inr b]⟩

private lemma bipEdgeTrail_not_isTrivial (a : A) (b : B) : ¬ (bipEdgeTrail a b).IsTrivial := by
  simp [bipEdgeTrail, Trail.isTrivial_def, Trail.verts_def]

private lemma bipEdgeTrail_vertSet (a : A) (b : B) :
    (bipEdgeTrail a b).vertSet = {Sum.inl a, Sum.inr b} := by
  ext x; simp [bipEdgeTrail, Trail.mem_vertSet_iff, Trail.verts_def]

private lemma bipEdgeTrail_inj {a₁ a₂ : A} {b₁ b₂ : B} :
    bipEdgeTrail a₁ b₁ = bipEdgeTrail a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  simp [bipEdgeTrail, Trail.ext_iff]

private lemma bipEdgeTrail_isXYPath {G : BipartiteGraph A B} {a : A} {b : B} (hab : G.Adj a b) :
    IsXYPath (bipartiteToWeb G).D (bipartiteToWeb G).A (bipartiteToWeb G).B
      (bipEdgeTrail a b) := by
  refine isXYPath_iff.mpr ⟨isPath_iff.mpr ⟨by simp [bipEdgeTrail, Trail.verts_def, hab],
    by simp [bipEdgeTrail, Trail.verts_def]⟩, ?_, ?_, ?_⟩
  · rw [bipartiteToWeb_A]; exact ⟨a, rfl⟩
  · rw [bipartiteToWeb_B]; exact ⟨b, rfl⟩
  · intro x hx; simp [bipEdgeTrail, Trail.interiorVerts_def] at hx

private lemma isTrail_bipartiteToWeb_cases {G : BipartiteGraph A B} {P : Trail (A ⊕ B)}
    (hP : IsTrail (bipartiteToWeb G).D P) :
    (∃ x : A ⊕ B, P = Trail.trivial x) ∨
      ∃ (a : A) (b : B), G.Adj a b ∧ P = bipEdgeTrail a b := by
  rcases P with ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
  · exact Or.inl ⟨x, rfl⟩
  · have hch := hP.1; rw [Trail.verts_def, List.isChain_cons_cons] at hch
    rcases (bipartiteToWeb_D_adj G x y).mp hch.1 with ⟨a, b, hab, rfl, rfl⟩
    exact Or.inr ⟨a, b, hab, rfl⟩
  · have hch := hP.1
    rw [Trail.verts_def, List.isChain_cons_cons, List.isChain_cons_cons] at hch
    rcases (bipartiteToWeb_D_adj G x y).mp hch.1 with ⟨_, b, _, _, rfl⟩
    exact (bipartiteToWeb_D_not_adj_inr G b z hch.2.1).elim

private lemma isXYPath_bipartiteToWeb_iff {G : BipartiteGraph A B} {P : Trail (A ⊕ B)} :
    IsXYPath (bipartiteToWeb G).D (bipartiteToWeb G).A (bipartiteToWeb G).B P ↔
      ∃ (a : A) (b : B), G.Adj a b ∧ P = bipEdgeTrail a b := by
  refine ⟨fun hP ↦ ?_, fun ⟨a, b, hab, heq⟩ ↦ heq ▸ bipEdgeTrail_isXYPath hab⟩
  have hxy := isXYPath_iff.mp hP
  rcases isTrail_bipartiteToWeb_cases hxy.1.1 with ⟨x, rfl⟩ | h
  · rw [bipartiteToWeb_A, bipartiteToWeb_B] at hxy
    rcases hxy.2.1 with ⟨a, ha⟩; rcases hxy.2.2.1 with ⟨b, hb⟩
    exact (Sum.inl_ne_inr (ha.trans hb.symm)).elim
  · exact h

/-- Vertex covers of `G.toSimpleGraph` coincide with `AB`-separators of `(bipartiteToWeb G).D`. -/
theorem isVertexCover_toSimpleGraph_iff_isSeparator (G : BipartiteGraph A B)
    (C : Set (A ⊕ B)) :
    G.toSimpleGraph.IsVertexCover C ↔
      IsSeparator (bipartiteToWeb G).D (bipartiteToWeb G).A (bipartiteToWeb G).B C := by
  constructor
  · intro hC P hP
    rcases isXYPath_bipartiteToWeb_iff.mp hP with ⟨a, b, hab, rfl⟩
    rcases hC ((G.toSimpleGraph_adj_inl_inr a b).mpr hab) with ha | hb
    · exact ⟨Sum.inl a, by simp [bipEdgeTrail_vertSet], ha⟩
    · exact ⟨Sum.inr b, by simp [bipEdgeTrail_vertSet], hb⟩
  · intro hsep u v hadj
    rcases u with a | b <;> rcases v with a' | b'
    · exact (G.toSimpleGraph_adj_inl_inl a a' hadj).elim
    · obtain ⟨w, hwP, hwC⟩ := hsep (bipEdgeTrail a b')
        (bipEdgeTrail_isXYPath ((G.toSimpleGraph_adj_inl_inr a b').mp hadj))
      rw [bipEdgeTrail_vertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hwP
      rcases hwP with rfl | rfl <;> [exact Or.inl hwC; exact Or.inr hwC]
    · obtain ⟨w, hwP, hwC⟩ := hsep (bipEdgeTrail a' b)
        (bipEdgeTrail_isXYPath ((G.toSimpleGraph_adj_inr_inl b a').mp hadj))
      rw [bipEdgeTrail_vertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hwP
      rcases hwP with rfl | rfl <;> [exact Or.inr hwC; exact Or.inl hwC]
    · exact (G.toSimpleGraph_adj_inr_inr b b' hadj).elim

/-- The family of one-edge directed paths in `bipartiteToWeb G` induced by a bipartite edge set
`M : Set (A × B)`. -/
def bipartiteMatchingLinkage (M : Set (A × B)) : Set (Trail (A ⊕ B)) :=
  (fun e : A × B ↦ ⟨Sum.inl e.1, [Sum.inr e.2]⟩) '' M

/-- Definitional unfolding of `bipartiteMatchingLinkage`. -/
lemma bipartiteMatchingLinkage_def (M : Set (A × B)) :
    bipartiteMatchingLinkage M = (fun e : A × B ↦ ⟨Sum.inl e.1, [Sum.inr e.2]⟩) '' M := by rfl

private lemma inSet_bipartiteMatchingLinkage (M : Set (A × B)) :
    inSet (bipartiteMatchingLinkage M) = Sum.inl '' bipMatchedLeft M := by
  ext x; simp only [bipartiteMatchingLinkage_def, mem_inSet_iff, Set.mem_image, Prod.exists,
    mem_bipMatchedLeft_iff]
  exact ⟨fun ⟨_, ⟨a, b, hab, h⟩, hx⟩ ↦ ⟨a, ⟨b, hab⟩, by subst h; exact hx⟩,
    fun ⟨a, ⟨b, hab⟩, hx⟩ ↦ ⟨⟨Sum.inl a, [Sum.inr b]⟩, ⟨a, b, hab, rfl⟩, hx⟩⟩

private lemma terSet_bipartiteMatchingLinkage (M : Set (A × B)) :
    terSet (bipartiteMatchingLinkage M) = Sum.inr '' bipMatchedRight M := by
  ext x; simp only [bipartiteMatchingLinkage_def, mem_terSet_iff, Set.mem_image, Prod.exists,
    mem_bipMatchedRight_iff]
  exact ⟨fun ⟨_, ⟨a, b, hab, h⟩, hx⟩ ↦ ⟨b, ⟨a, hab⟩, by subst h; exact hx⟩,
    fun ⟨b, ⟨a, hab⟩, hx⟩ ↦ ⟨⟨Sum.inl a, [Sum.inr b]⟩, ⟨a, b, hab, rfl⟩, hx⟩⟩

/-- Every matching `M` in `G : BipartiteGraph A B` induces a partial linkage
`bipartiteMatchingLinkage M` in `bipartiteToWeb G`. -/
theorem bipartiteMatchingLinkage_isPartialLinkage {G : BipartiteGraph A B} {M : Set (A × B)}
    (hM : G.IsMatching M) :
    IsPartialLinkage (bipartiteToWeb G) (bipartiteMatchingLinkage M) := by
  rw [bipartiteMatchingLinkage_def]
  refine ⟨fun P ⟨⟨a, b⟩, hab, hP⟩ ↦ hP ▸ bipEdgeTrail_isXYPath (hM.adj hab), ?_⟩
  rintro _ ⟨⟨a₁, b₁⟩, h₁, rfl⟩ _ ⟨⟨a₂, b₂⟩, h₂, rfl⟩ hne
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  change x ∈ (bipEdgeTrail a₁ b₁).vertSet at hx₁; change x ∈ (bipEdgeTrail a₂ b₂).vertSet at hx₂
  rw [bipEdgeTrail_vertSet] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
  · rcases Sum.inl.inj h with rfl; exact hne (by rw [hM.eq_of_left h₁ h₂])
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · rcases Sum.inr.inj h with rfl; exact hne (by rw [hM.eq_of_right h₁ h₂])

/-- If `M` leaves strictly more vertices uncovered in `A` than in `B`, then
`bipartiteMatchingLinkage M` is a wasteful partial linkage in `bipartiteToWeb G`. -/
theorem bipartiteMatchingLinkage_isWasteful (G : BipartiteGraph A B) {M : Set (A × B)}
    (hwaste : #(↥((Set.univ : Set B) \ bipMatchedRight M)) <
      #(↥((Set.univ : Set A) \ bipMatchedLeft M))) :
    IsWasteful (bipartiteToWeb G) (bipartiteMatchingLinkage M) := by
  rw [isWasteful_def, bipartiteToWeb_A, bipartiteToWeb_B,
    inSet_bipartiteMatchingLinkage, terSet_bipartiteMatchingLinkage]
  have himg : ∀ {α β : Type u} (f : α → β) (hf : Function.Injective f) (S : Set α),
      Set.range f \ (f '' S) = f '' ((Set.univ : Set α) \ S) := fun f hf S ↦ by
    ext y; simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨⟨x, h⟩, hn⟩ ↦ ⟨x, fun hx ↦ hn ⟨x, hx, h⟩, h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨⟨x, h⟩, fun ⟨x', hx', heq⟩ ↦ hx (hf (heq.trans h.symm) ▸ hx')⟩⟩
  rw [himg Sum.inl Sum.inl_injective, himg Sum.inr Sum.inr_injective,
    Cardinal.mk_image_eq_of_injOn _ _ (fun _ _ _ _ h ↦ Sum.inr.inj h),
    Cardinal.mk_image_eq_of_injOn _ _ (fun _ _ _ _ h ↦ Sum.inl.inj h)]
  exact hwaste

/-- If a bipartite graph `G : BipartiteGraph A B` admits a matching `M` leaving strictly more
vertices uncovered in `A` than in `B`, then `G` is hindered. -/
theorem bipartiteGraph_wasteful_isHindered {G : BipartiteGraph A B} {M : Set (A × B)}
    (hM : G.IsMatching M)
    (hwaste : #(↥((Set.univ : Set B) \ bipMatchedRight M)) <
      #(↥((Set.univ : Set A) \ bipMatchedLeft M))) :
    IsBipartiteHindered G := by
  obtain ⟨ℋ, S, hsep, hℋ, hdisj, hin_ssub, hter⟩ := wasteful_isHindered_oriented
    (bipartiteMatchingLinkage_isPartialLinkage hM) (bipartiteMatchingLinkage_isWasteful G hwaste)
  have hvc : G.toSimpleGraph.IsVertexCover S :=
    (isVertexCover_toSimpleGraph_iff_isSeparator G S).mpr hsep
  let ℋ' : Set (Trail (A ⊕ B)) := {P ∈ ℋ | ¬ P.IsTrivial}
  have hℋ_shape : ∀ {P : Trail (A ⊕ B)}, P ∈ ℋ →
      (∃ a : A, P = Trail.trivial (Sum.inl a) ∧ Sum.inl a ∈ S) ∨
        ∃ (a : A) (b : B), G.Adj a b ∧ P = bipEdgeTrail a b ∧ Sum.inr b ∈ S := by
    intro P hPℋ
    have hxy := isXYPath_iff.mp (hℋ P hPℋ)
    rcases isTrail_bipartiteToWeb_cases hxy.1.1 with ⟨x, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hin := hxy.2.1; rw [bipartiteToWeb_A] at hin
      rcases hin with ⟨a, ha⟩; simp only [Trail.inVert_trivial] at ha; subst ha
      exact Or.inl ⟨a, rfl, hxy.2.2.1⟩
    · exact Or.inr ⟨a, b, hab, rfl, hxy.2.2.1⟩
  have hℋ'_shape : ∀ {P : Trail (A ⊕ B)}, P ∈ ℋ' →
      ∃ (a : A) (b : B), G.Adj a b ∧ P = bipEdgeTrail a b ∧ Sum.inr b ∈ S := fun hP' ↦
    (hℋ_shape hP'.1).resolve_left fun ⟨_, h, _⟩ ↦ hP'.2 (h ▸ Trail.isTrivial_trivial _)
  have hinl_vert_iff_in : ∀ a : A, Sum.inl a ∈ trailVertSet ℋ ↔ Sum.inl a ∈ inSet ℋ := by
    intro a; simp only [mem_trailVertSet_iff, mem_inSet_iff]
    refine ⟨?_, fun ⟨P, hPℋ, hPin⟩ ↦ ⟨P, hPℋ, hPin ▸ P.inVert_mem_vertSet⟩⟩
    rintro ⟨P, hPℋ, haP⟩
    rcases hℋ_shape hPℋ with ⟨a', rfl, _⟩ | ⟨a', b', _, rfl, _⟩
    · rw [Trail.vertSet_trivial, Set.mem_singleton_iff] at haP; exact ⟨_, hPℋ, haP.symm⟩
    · rw [bipEdgeTrail_vertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at haP
      exact ⟨_, hPℋ, (haP.resolve_right Sum.inl_ne_inr).symm⟩
  have hinr_S_iff_ter' : ∀ b : B, Sum.inr b ∈ S ↔ Sum.inr b ∈ terSet ℋ' := by
    intro b
    refine ⟨fun hbS ↦ ?_, fun ⟨P, hP', hPter⟩ ↦ hter ▸ ⟨P, hP'.1, hPter⟩⟩
    rw [← hter, mem_terSet_iff] at hbS
    rcases hbS with ⟨P, hPℋ, hPter⟩
    rcases hℋ_shape hPℋ with ⟨a, rfl, _⟩ | ⟨a, b', _, rfl, _⟩
    · exact (Sum.inl_ne_inr hPter).elim
    · exact ⟨bipEdgeTrail a b', ⟨hPℋ, bipEdgeTrail_not_isTrivial a b'⟩, hPter⟩
  let M' : Set (A × B) := {e : A × B | bipEdgeTrail e.1 e.2 ∈ ℋ'}
  let X : Set A := {a : A | Sum.inl a ∈ inSet ℋ'} ∪ {a : A | Sum.inl a ∉ trailVertSet ℋ}
  have hX_not_S : ∀ a ∈ X, Sum.inl a ∉ S := by
    rintro a (⟨P, hP', hPin⟩ | hnotV) haS
    · rw [← hter, mem_terSet_iff] at haS
      rcases haS with ⟨Q, hQℋ, hQter⟩
      rcases hℋ_shape hQℋ with ⟨a', rfl, _⟩ | ⟨a', b', _, rfl, _⟩
      · rcases Sum.inl.inj hQter with rfl
        have hPQ : P = Trail.trivial (Sum.inl a') := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hP'.1 hQℋ hne)
            (hPin ▸ P.inVert_mem_vertSet) (by simp)
        exact hP'.2 (hPQ ▸ Trail.isTrivial_trivial _)
      · exact Sum.inr_ne_inl hQter
    · exact hnotV (terSet_subset_trailVertSet ℋ (hter ▸ haS))
  have hM'_match : G.IsMatching M' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      rw [BipartiteGraph.mem_edgeSet_iff]
      rcases hℋ'_shape hab with ⟨a', b', ha'b', heq, _⟩
      rcases bipEdgeTrail_inj.mp heq with ⟨rfl, rfl⟩; exact ha'b'
    · intro a b₁ b₂ h₁ h₂
      have heq : bipEdgeTrail a b₁ = bipEdgeTrail a b₂ := by
        by_contra hne
        have hm₁ : Sum.inl a ∈ (bipEdgeTrail a b₁).vertSet := by simp [bipEdgeTrail_vertSet]
        have hm₂ : Sum.inl a ∈ (bipEdgeTrail a b₂).vertSet := by simp [bipEdgeTrail_vertSet]
        exact Set.disjoint_left.mp (hdisj h₁.1 h₂.1 hne) hm₁ hm₂
      exact (bipEdgeTrail_inj.mp heq).2
    · intro a₁ a₂ b h₁ h₂
      have heq : bipEdgeTrail a₁ b = bipEdgeTrail a₂ b := by
        by_contra hne
        have hm₁ : Sum.inr b ∈ (bipEdgeTrail a₁ b).vertSet := by simp [bipEdgeTrail_vertSet]
        have hm₂ : Sum.inr b ∈ (bipEdgeTrail a₂ b).vertSet := by simp [bipEdgeTrail_vertSet]
        exact Set.disjoint_left.mp (hdisj h₁.1 h₂.1 hne) hm₁ hm₂
      exact (bipEdgeTrail_inj.mp heq).1
  have hM'_left : bipMatchedLeft M' = {a : A | Sum.inl a ∈ inSet ℋ'} := by
    ext a; simp only [M', mem_bipMatchedLeft_iff, Set.mem_ofPred_eq, mem_inSet_iff]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨bipEdgeTrail a b, hb, rfl⟩, fun ⟨P, hP', hPin⟩ ↦ ?_⟩
    rcases hℋ'_shape hP' with ⟨a', b', _, rfl, _⟩
    rcases Sum.inl.inj hPin with rfl; exact ⟨b', hP'⟩
  have hM'_right : bipMatchedRight M' = bipNeighborSet G X := by
    ext b; simp only [M', mem_bipMatchedRight_iff, Set.mem_ofPred_eq, mem_bipNeighborSet_iff]
    constructor
    · rintro ⟨a, hab'⟩
      rcases hℋ'_shape hab' with ⟨a', b', hadj, heq, _⟩
      rcases bipEdgeTrail_inj.mp heq with ⟨rfl, rfl⟩
      exact ⟨a, Or.inl ⟨bipEdgeTrail a b, hab', rfl⟩, hadj⟩
    · rintro ⟨a, haX, hab⟩
      have hbS : Sum.inr b ∈ S :=
        (hvc ((G.toSimpleGraph_adj_inl_inr a b).mpr hab)).resolve_left (hX_not_S a haX)
      rcases (hinr_S_iff_ter' b).mp hbS with ⟨P, hP', hPter⟩
      rcases hℋ'_shape hP' with ⟨a', b', _, rfl, _⟩
      rcases Sum.inr.inj hPter with rfl; exact ⟨a', hP'⟩
  refine ⟨X, M', hM'_match, hM'_right, ?_⟩
  rw [hM'_left]
  refine ⟨Set.subset_union_left, fun hsub ↦ ?_⟩
  obtain ⟨y, hyA, hynot⟩ := Set.exists_of_ssubset hin_ssub
  rw [bipartiteToWeb_A] at hyA; rcases hyA with ⟨a₀, rfl⟩
  rcases hsub (Or.inr fun hv ↦ hynot ((hinl_vert_iff_in a₀).mp hv)) with ⟨P, hP', hPin⟩
  exact hynot ⟨P, hP'.1, hPin⟩

end PartForm

section SimpleGraphForm

variable {V : Type u}

/-- If a simple graph `G` with bipartition `(A, B)` admits a matching `M : G.Subgraph` leaving
strictly more vertices uncovered in `A` than in `B`, then `(G, A, B)` is hindered. -/
theorem simpleGraph_wasteful_isHindered {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {M : G.Subgraph} (hM : M.IsMatching)
    (hwaste : #(↥(B \ M.verts)) < #(↥(A \ M.verts))) :
    IsSimpleBipartiteHindered G A B := by
  let Gbip : BipartiteGraph ↥A ↥B := BipartiteGraph.betweenParts G A B
  let Mset : Set (↥A × ↥B) := {p : ↥A × ↥B | M.Adj p.1.1 p.2.1}
  have hMset : Gbip.IsMatching Mset := by
    refine ⟨fun ⟨_, _⟩ hab ↦ ?_, fun a b₁ b₂ h₁ h₂ ↦ ?_, fun a₁ a₂ b h₁ h₂ ↦ ?_⟩
    · rw [BipartiteGraph.mem_edgeSet_iff, BipartiteGraph.betweenParts_adj]; exact M.adj_sub hab
    · obtain ⟨_, _, hw_uniq⟩ := hM h₁.fst_mem
      exact Subtype.ext ((hw_uniq b₁.1 h₁).trans (hw_uniq b₂.1 h₂).symm)
    · obtain ⟨_, _, hw_uniq⟩ := hM h₁.snd_mem
      exact Subtype.ext ((hw_uniq a₁.1 h₁.symm).trans (hw_uniq a₂.1 h₂.symm).symm)
  have hleft_iff : ∀ a : ↥A, a ∈ bipMatchedLeft Mset ↔ a.1 ∈ M.verts := fun a ↦ by
    simp only [Mset, mem_bipMatchedLeft_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hab⟩ ↦ hab.fst_mem, fun haM ↦ ?_⟩
    obtain ⟨w, hadj, _⟩ := hM haM
    exact ⟨⟨w, hAB.mem_of_mem_adj a.2 (M.adj_sub hadj)⟩, hadj⟩
  have hright_iff : ∀ b : ↥B, b ∈ bipMatchedRight Mset ↔ b.1 ∈ M.verts := fun b ↦ by
    simp only [Mset, mem_bipMatchedRight_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hab⟩ ↦ hab.snd_mem, fun hbM ↦ ?_⟩
    obtain ⟨w, hadj, _⟩ := hM hbM
    rcases hAB.mem_of_adj (M.adj_sub hadj) with ⟨hbA, _⟩ | ⟨_, hwA⟩
    · exact (Set.disjoint_left.mp hAB.disjoint hbA b.2).elim
    · exact ⟨⟨w, hwA⟩, hadj.symm⟩
  let eA : ↥((Set.univ : Set ↥A) \ bipMatchedLeft Mset) ≃ ↥(A \ M.verts) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun hm ↦ x.2.2 ((hleft_iff x.1).mpr hm)⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, trivial, fun hm ↦ x.2.2 ((hleft_iff _).mp hm)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eB : ↥((Set.univ : Set ↥B) \ bipMatchedRight Mset) ≃ ↥(B \ M.verts) :=
    { toFun := fun y ↦ ⟨y.1.1, y.1.2, fun hm ↦ y.2.2 ((hright_iff y.1).mpr hm)⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, trivial, fun hm ↦ y.2.2 ((hright_iff _).mp hm)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hwaste' : #(↥((Set.univ : Set ↥B) \ bipMatchedRight Mset)) <
      #(↥((Set.univ : Set ↥A) \ bipMatchedLeft Mset)) := by
    rwa [Cardinal.mk_congr eB, Cardinal.mk_congr eA]
  obtain ⟨X₀, hX₀⟩ := bipartiteGraph_wasteful_isHindered hMset hwaste'
  have hXA : Subtype.val '' X₀ ⊆ A := by rintro _ ⟨a, _, rfl⟩; exact a.2
  refine ⟨Subtype.val '' X₀, (isSimpleBipartiteHindranceSet_iff_bipartiteGraph hAB hXA).mpr ?_⟩
  rwa [Set.preimage_image_eq X₀ Subtype.val_injective]

end SimpleGraphForm

end BipartiteCorollary

/-! ### 2. Uncountable ($\aleph_1$) Intended-Domain Witnesses and Section 3.2 Counterexamples -/

section UncountableBenchmarkAndCounterexamples

private abbrev AlephOneIdx : Type u := (ℵ₁ : Cardinal.{u}).ord.ToType

private lemma mk_alephOneIdx : #(AlephOneIdx.{u}) = (ℵ₁ : Cardinal.{u}) := by
  simp [AlephOneIdx, Cardinal.mk_toType]

private lemma card_pair_le_two {α : Type u} (x y : α) :
    #(↥({x, y} : Set α)) ≤ (2 : Cardinal.{u}) := by
  calc
    #(↥({x, y} : Set α)) ≤ #(↥({y} : Set α)) + 1 := Cardinal.mk_insert_le
    _ = 1 + 1 := by rw [Cardinal.mk_singleton]
    _ = 2 := by norm_num

private lemma initialSegmentTo_eq_prefixUpTo_of_mem {V' : Type u} (P : Trail V') (S : Set V')
    (hne : (P.vertSet ∩ S).Nonempty) {k : ℕ} (hk : k < P.verts.length)
    (hmem : P.verts[k] ∈ S) (hprev : ∀ j (hj : j < k), P.verts[j]'(hj.trans hk) ∉ S) :
    P.initialSegmentTo S hne = P.prefixUpTo k := by
  have hk_eq : P.firstIndexIn S hne = k := by
    refine le_antisymm ?_ ?_
    · by_contra hgt; exact P.verts_notMem_of_lt_firstIndexIn S hne (by omega) hmem
    · by_contra hlt
      exact hprev (P.firstIndexIn S hne) (by omega) (P.verts_firstIndexIn_mem S hne)
  rw [Trail.initialSegmentTo_def, hk_eq]

private lemma verts_two_snoc {V' : Type u} (x y z : V') :
    ((⟨x, [y]⟩ : Trail V').snoc z).verts = [x, y, z] :=
  Trail.verts_snoc ⟨x, [y]⟩ z

private inductive BenchVert : Type u
  | src (α : AlephOneIdx.{u}) | sErr1 | sErr2 | vPop | uUnpop
  | a1 | m1 | f1 | b1 | a2 | x2 | y2 | b2

private def benchRank : BenchVert.{u} → ℕ
  | .src _ | .sErr1 | .sErr2 | .a1 | .a2 => 0
  | .m1 | .x2 => 1
  | .f1 | .y2 => 2
  | .b1 | .b2 | .vPop | .uUnpop => 3

private def benchDigraph : Digraph BenchVert.{u} where
  Adj u v :=
    (∃ α : AlephOneIdx.{u}, u = .src α ∧ v = .vPop) ∨
      (u = .a1 ∧ v = .m1) ∨ (u = .m1 ∧ v = .f1) ∨ (u = .f1 ∧ v = .b1) ∨
      (u = .a2 ∧ v = .x2) ∨ (u = .x2 ∧ v = .y2) ∨ (u = .y2 ∧ v = .b2) ∨
      (u = .sErr1 ∧ v = .b1) ∨ (u = .sErr2 ∧ v = .y2) ∨ (u = .y2 ∧ v = .uUnpop) ∨
      (u = .x2 ∧ v = .b1) ∨ (u = .f1 ∧ v = .vPop) ∨ (u = .m1 ∧ v = .uUnpop)

private lemma benchRank_lt_of_adj {u v : BenchVert.{u}} (h : benchDigraph.Adj u v) :
    benchRank u < benchRank v := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [benchRank]

private def benchA : Set BenchVert.{u} :=
  (Set.range BenchVert.src) ∪ {.sErr1, .sErr2, .a1, .a2}

private def benchB : Set BenchVert.{u} := {.vPop, .uUnpop, .b1, .b2}

private def benchP1 : Trail BenchVert.{u} := ⟨.a1, [.m1, .f1, .b1]⟩

private def benchP2 : Trail BenchVert.{u} := ⟨.a2, [.x2, .y2, .b2]⟩

private lemma benchP1_isXYPath : IsXYPath benchDigraph benchA benchB benchP1 := by
  refine isXYPath_iff.mpr ⟨isPath_iff.mpr ⟨by simp [benchP1, Trail.verts_def, benchDigraph],
    by simp [benchP1, Trail.verts_def]⟩, Or.inr (by simp [benchP1, Trail.inVert_def]),
    by simp [benchP1, benchB, Trail.terVert_def, Trail.verts_def], fun x hx ↦ ?_⟩
  simp only [benchP1, Trail.interiorVerts_def, List.dropLast, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [benchA, benchB]

private lemma benchP2_isXYPath : IsXYPath benchDigraph benchA benchB benchP2 := by
  refine isXYPath_iff.mpr ⟨isPath_iff.mpr ⟨by simp [benchP2, Trail.verts_def, benchDigraph],
    by simp [benchP2, Trail.verts_def]⟩, Or.inr (by simp [benchP2, Trail.inVert_def]),
    by simp [benchP2, benchB, Trail.terVert_def, Trail.verts_def], fun x hx ↦ ?_⟩
  simp only [benchP2, Trail.interiorVerts_def, List.dropLast, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [benchA, benchB]

private def benchWeb : PartiallyLinkedWeb BenchVert.{u} where
  D := benchDigraph
  A := benchA
  B := benchB
  isOriented := fun _ _ huv hvu ↦ Nat.lt_asymm (benchRank_lt_of_adj huv) (benchRank_lt_of_adj hvu)
  no_in_A := by
    rintro u v (⟨_, rfl⟩ | rfl | rfl | rfl | rfl) hadj <;>
      exact Nat.not_lt_zero _ (benchRank_lt_of_adj hadj)
  no_out_B := by
    intro u v hu hadj
    rcases hadj with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [benchB] at hu
  P := {benchP1, benchP2}
  isPartialLinkage := by
    have hdisj12 : Disjoint benchP1.{u}.vertSet benchP2.{u}.vertSet := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [benchP1, benchP2, Trail.mem_vertSet_iff, Trail.verts_def, List.mem_cons,
        List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl | rfl <;> simp at hx2
    refine ⟨by rintro P (rfl | rfl); exacts [benchP1_isXYPath, benchP2_isXYPath], ?_⟩
    rintro P (rfl | rfl) Q (rfl | rfl) hne
    exacts [(hne rfl).elim, hdisj12, hdisj12.symm, (hne rfl).elim]

private lemma benchWeb_inSet : inSet benchWeb.{u}.P = {.a1, .a2} := by
  ext v; simp [benchWeb, mem_inSet_iff, benchP1, benchP2, Trail.inVert_def]; tauto

private lemma benchWeb_terSet : terSet benchWeb.{u}.P = {.b1, .b2} := by
  ext v; simp [benchWeb, mem_terSet_iff, benchP1, benchP2, Trail.terVert_def, Trail.verts_def]
  tauto

private lemma benchWeb_hatA_eq :
    benchWeb.{u}.hatA = (Set.range BenchVert.src) ∪ {.sErr1, .sErr2} := by
  ext v; simp only [PartiallyLinkedWeb.mem_hatA_iff, benchWeb_inSet]
  change (v ∈ benchA ∧ v ∉ ({BenchVert.a1, BenchVert.a2} : Set BenchVert.{u})) ↔
    v ∈ (Set.range BenchVert.src) ∪ {.sErr1, .sErr2}
  rcases v <;> simp [benchA]

private lemma benchWeb_hatB_eq : benchWeb.{u}.hatB = {.vPop, .uUnpop} := by
  ext v; simp only [PartiallyLinkedWeb.mem_hatB_iff, benchWeb_terSet]
  change (v ∈ benchB ∧ v ∉ ({BenchVert.b1, BenchVert.b2} : Set BenchVert.{u})) ↔
    v ∈ ({BenchVert.vPop, BenchVert.uUnpop} : Set BenchVert.{u})
  rcases v <;> simp [benchB]

private lemma benchWeb_trailVertSet :
    trailVertSet benchWeb.{u}.P = {.a1, .m1, .f1, .b1, .a2, .x2, .y2, .b2} := by
  ext v
  simp only [benchWeb, mem_trailVertSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, benchP1, benchP2, Trail.mem_vertSet_iff, Trail.verts_def,
    List.mem_cons, List.not_mem_nil, or_false]; tauto

private lemma benchWeb_trailArcSet :
    trailArcSet benchWeb.{u}.P =
      {(.a1, .m1), (.m1, .f1), (.f1, .b1), (.a2, .x2), (.x2, .y2), (.y2, .b2)} := by
  ext ⟨u, v⟩
  simp only [benchWeb, mem_trailArcSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, benchP1, benchP2, Trail.mem_arcSet_iff, Trail.arcList_def,
    Trail.verts_def, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false]; tauto

private lemma benchWeb_card_hatA : #↥benchWeb.{u}.hatA = (ℵ₁ : Cardinal.{u}) := by
  rw [benchWeb_hatA_eq]; refine le_antisymm ?_ ?_
  · have hrange : #(↥(Set.range BenchVert.src : Set BenchVert.{u})) = (ℵ₁ : Cardinal.{u}) := by
      rw [Cardinal.mk_congr (Equiv.ofInjective _ (fun _ _ h ↦ BenchVert.src.inj h)).symm,
        mk_alephOneIdx]
    refine (Cardinal.mk_union_le _ _).trans ?_
    rw [hrange]
    exact (add_le_add_right (card_pair_le_two _ _) _).trans_eq
      (Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1)
        (Cardinal.ofNat_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1)))
  · rw [← mk_alephOneIdx.{u}]
    exact Cardinal.mk_le_of_injective (f := fun α ↦ ⟨BenchVert.src α, Or.inl ⟨α, rfl⟩⟩)
      (fun α β h ↦ BenchVert.src.inj (Subtype.ext_iff.mp h))

private lemma benchWeb_card_hatB_lt : #↥benchWeb.{u}.hatB < #↥benchWeb.{u}.hatA := by
  rw [benchWeb_hatB_eq, benchWeb_card_hatA]
  exact ((card_pair_le_two _ _).trans_lt Cardinal.ofNat_lt_aleph0).trans
    Cardinal.aleph0_lt_aleph_one

private lemma isAlternatingTrail_two {V' : Type u} {M : PartiallyLinkedWeb V'} {u v : V'}
    (hu : u ∈ M.hatA) (hadj : M.D.Adj u v) (hnotP : (u, v) ∉ trailArcSet M.P) :
    IsAlternatingTrail M ⟨u, [v]⟩ := by
  refine isAlternatingTrail_iff.mpr ⟨⟨by simp [Trail.verts_def, hadj, hnotP],
    by simp [Trail.arcList_def, Trail.verts_def]⟩, hu, ?_, ?_⟩
  · intro i j hi hj hij heq
    simp only [Trail.verts_def, List.length_cons, List.length_nil] at hi hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp only [Trail.verts_def, List.getElem_cons_zero, List.getElem_cons_succ] at heq
    subst heq; exact (M.isOriented hadj hadj).elim
  · intro i _ hi'; simp only [Trail.verts_def, List.length_cons, List.length_nil] at hi'; omega

private lemma isAugmentingTrail_two {V' : Type u} {M : PartiallyLinkedWeb V'} {u v : V'}
    (hu : u ∈ M.hatA) (hv : v ∈ M.hatB) (hadj : M.D.Adj u v)
    (hnotP : (u, v) ∉ trailArcSet M.P) :
    IsAugmentingTrail M ⟨u, [v]⟩ :=
  ⟨isAlternatingTrail_two hu hadj hnotP, hv⟩

private def benchTrailErr2 : Trail BenchVert.{u} := ⟨.sErr2, [.y2, .x2, .b1, .f1, .vPop]⟩

private lemma benchTrailErr2_nodup : benchTrailErr2.{u}.verts.Nodup := by
  simp [benchTrailErr2, Trail.verts_def]

private lemma benchTrailErr2_isAugmenting :
    IsAugmentingTrail benchWeb.{u} benchTrailErr2 := by
  have hch : List.IsChain benchWeb.{u}.revDigraph.Adj benchTrailErr2.{u}.verts := by
    simp [benchTrailErr2, Trail.verts_def, benchWeb, benchDigraph, benchP1, benchP2,
      Trail.arcList_def]
  refine ⟨isAlternatingTrail_iff.mpr ⟨(isPath_iff.mpr ⟨hch, benchTrailErr2_nodup⟩).1,
    by rw [benchWeb_hatA_eq]; exact Or.inr (by simp [benchTrailErr2, Trail.inVert_def]), ?_, ?_⟩,
    by rw [benchWeb_hatB_eq]; simp [benchTrailErr2, Trail.terVert_def, Trail.verts_def]⟩
  · intro i j hi hj hij heq
    have hfin : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp benchTrailErr2_nodup) heq
    exact (Nat.ne_of_lt hij (congrArg Fin.val hfin)).elim
  · intro i _ hi' _ hfwd
    have hi5 : i < 5 := by
      simp only [benchTrailErr2, Trail.verts_def, List.length_cons, List.length_nil] at hi'; omega
    rcases i with _ | _ | _ | _ | _ | i
    · omega
    · exact (benchWeb.revDigraph_backward_iff .y2 .x2).mpr (by simp [benchWeb_trailArcSet])
    · exfalso; have hd := hfwd.2
      simp [benchTrailErr2, Trail.verts_def, benchWeb, benchDigraph] at hd
    · exact (benchWeb.revDigraph_backward_iff .b1 .f1).mpr (by simp [benchWeb_trailArcSet])
    · exfalso; have hd := hfwd.2
      simp [benchTrailErr2, Trail.verts_def, benchWeb, benchDigraph] at hd
    · omega

private def benchPopFamily : Set (Trail BenchVert.{u}) :=
  (Set.range fun α : AlephOneIdx.{u} ↦ (⟨.src α, [.vPop]⟩ : Trail BenchVert.{u})) ∪
    {benchTrailErr2}

private lemma benchPopFamily_aug :
    ∀ T ∈ benchPopFamily.{u}, IsAugmentingTrail benchWeb.{u} T := by
  rintro T (⟨α, rfl⟩ | rfl)
  · exact isAugmentingTrail_two (by rw [benchWeb_hatA_eq]; exact Or.inl ⟨α, rfl⟩)
      (by rw [benchWeb_hatB_eq]; simp) (Or.inl ⟨α, rfl, rfl⟩) (by simp [benchWeb_trailArcSet])
  · exact benchTrailErr2_isAugmenting

private lemma benchPopFamily_isVJoint : IsVJoint BenchVert.vPop benchPopFamily.{u} := by
  have hsrc_err : ∀ α : AlephOneIdx.{u},
      (⟨.src α, [.vPop]⟩ : Trail BenchVert.{u}).vertSet ∩ benchTrailErr2.vertSet = {.vPop} := by
    intro α; ext x
    simp only [benchTrailErr2, Trail.mem_vertSet_iff, Trail.verts_def, Set.mem_inter_iff,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inr rfl, by simp⟩⟩
    rintro ⟨rfl | rfl, h2⟩; · rcases h2 with h | h | h | h | h | h <;> nomatch h
    rfl
  refine ⟨by rintro T (⟨α, rfl⟩ | rfl) <;> rfl, ?_⟩
  rintro R (⟨α, rfl⟩ | rfl) T (⟨β, rfl⟩ | rfl) hne
  · have hαβ : α ≠ β := fun h ↦ hne (by subst h; rfl)
    ext x
    simp only [Trail.mem_vertSet_iff, Trail.verts_def, Set.mem_inter_iff, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inr rfl, Or.inr rfl⟩⟩
    rintro ⟨rfl | rfl, h2 | h2⟩
    · exact (hαβ (BenchVert.src.inj h2)).elim
    · nomatch h2
    · nomatch h2
    · rfl
  · exact hsrc_err α
  · rw [Set.inter_comm]; exact hsrc_err β
  · exact (hne rfl).elim

private lemma benchPopFamily_card : #↥benchPopFamily.{u} = #↥benchWeb.{u}.hatA := by
  rw [benchWeb_card_hatA]; refine le_antisymm ?_ ?_
  · have hinj : Set.InjOn Trail.inVert benchPopFamily.{u} := by
      intro R hR T hT hin; by_contra hne
      have hmem : R.inVert ∈ R.vertSet ∩ T.vertSet :=
        ⟨R.inVert_mem_vertSet, hin ▸ T.inVert_mem_vertSet⟩
      rw [benchPopFamily_isVJoint.2 hR hT hne, Set.mem_singleton_iff] at hmem
      rcases hR with ⟨α, rfl⟩ | rfl <;> nomatch hmem
    have hsub : Trail.inVert '' benchPopFamily.{u} ⊆ benchWeb.{u}.hatA := by
      rintro _ ⟨T, hT, rfl⟩; exact (benchPopFamily_aug T hT).1.inVert_mem_hatA
    exact (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm.trans_le
      ((Cardinal.mk_le_mk_of_subset hsub).trans_eq benchWeb_card_hatA)
  · rw [← mk_alephOneIdx.{u}]
    exact Cardinal.mk_le_of_injective (f := fun α ↦ ⟨⟨.src α, [.vPop]⟩, Or.inl ⟨α, rfl⟩⟩)
      (fun α β h ↦ BenchVert.src.inj (congrArg (fun x : ↥benchPopFamily.{u} ↦ x.1.head) h))

private lemma benchWeb_vPop_popular : BenchVert.vPop ∈ benchWeb.{u}.popularSet :=
  ⟨by rw [benchWeb_hatB_eq]; simp, benchPopFamily, benchPopFamily_card,
    benchPopFamily_aug, benchPopFamily_isVJoint⟩

private lemma terVert_eq_vPop_of_inVert_src {T : Trail BenchVert.{u}}
    (hT : IsAugmentingTrail benchWeb.{u} T) {α : AlephOneIdx.{u}}
    (hin : T.inVert = .src α) : T.terVert = .vPop := by
  rcases T with ⟨_, _ | ⟨y, rest⟩⟩ <;> simp only [Trail.inVert_def] at hin <;> subst hin
  · have hB := hT.2; rw [benchWeb_hatB_eq] at hB; simp [Trail.terVert_def, Trail.verts_def] at hB
  · have hch := hT.1.isTrail.1; rw [Trail.verts_def, List.isChain_cons_cons] at hch
    have hy : y = .vPop := by
      rcases hch.1 with ⟨hd, _⟩ | hback
      · rcases hd with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        all_goals nomatch h
      · simp [benchWeb_trailArcSet] at hback
    subst hy; rcases rest with _ | ⟨z, rest'⟩
    · rfl
    · rw [List.isChain_cons_cons] at hch
      exact (benchWeb.not_revDigraph_adj_of_mem_hatB
        (by rw [benchWeb_hatB_eq]; simp) hch.2.1).elim

private lemma benchWeb_uUnpop_unpopular : BenchVert.uUnpop ∈ benchWeb.{u}.unpopularSet := by
  refine ⟨by rw [benchWeb_hatB_eq]; simp, fun ⟨_, 𝒮, h𝒮_card, h𝒮_aug, h𝒮_joint⟩ ↦ ?_⟩
  have hsub : Trail.inVert '' 𝒮 ⊆ ({BenchVert.sErr1, BenchVert.sErr2} : Set BenchVert.{u}) := by
    rintro _ ⟨T, hT, rfl⟩; have haug := h𝒮_aug T hT
    have hinA := haug.1.inVert_mem_hatA; rw [benchWeb_hatA_eq] at hinA
    rcases hinA with ⟨α, hsrc⟩ | herr
    · have hter := terVert_eq_vPop_of_inVert_src haug hsrc.symm
      rw [h𝒮_joint.1 T hT] at hter; nomatch hter
    · exact herr
  have hinj : Set.InjOn Trail.inVert 𝒮 := by
    intro R hR T hT hin; by_contra hne
    have hmem : R.inVert ∈ R.vertSet ∩ T.vertSet :=
      ⟨R.inVert_mem_vertSet, hin ▸ T.inVert_mem_vertSet⟩
    rw [h𝒮_joint.2 hR hT hne, Set.mem_singleton_iff] at hmem
    have hinR := hsub ⟨R, hR, rfl⟩; rw [hmem] at hinR; simp at hinR
  have hle2 : #↥𝒮 ≤ 2 := (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm.trans_le
    ((Cardinal.mk_le_mk_of_subset hsub).trans (card_pair_le_two _ _))
  rw [h𝒮_card, benchWeb_card_hatA] at hle2
  exact (Cardinal.ofNat_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).not_ge hle2

private lemma benchWeb_unpopularSet_eq : benchWeb.{u}.unpopularSet = {.uUnpop} := by
  ext v; refine ⟨fun hv ↦ ?_, fun h ↦ by subst h; exact benchWeb_uUnpop_unpopular⟩
  have hvB := benchWeb.unpopularSet_subset_hatB hv; rw [benchWeb_hatB_eq] at hvB
  rcases hvB with rfl | rfl; exacts [(hv.2 benchWeb_vPop_popular).elim, rfl]

private lemma benchWeb_strictInNeigh_eq :
    strictInNeigh benchWeb.{u}.D benchWeb.{u}.unpopularSet = {.m1, .y2} := by
  ext v; rw [mem_strictInNeigh_iff, benchWeb_unpopularSet_eq]
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff]
  rcases v <;> simp [benchWeb, benchDigraph]

private lemma benchWeb_stepB_eq :
    (stepWeb benchWeb.{u}).B = {.vPop, .b1, .b2, .m1, .y2} := by
  ext v; rw [stepWeb_B, stepWebB_def, benchWeb_strictInNeigh_eq, benchWeb_unpopularSet_eq]
  change (v ∈ benchB ∧ ¬ (v = .uUnpop ∧ v ∉ benchA)) ∨ v ∈ ({.m1, .y2} : Set BenchVert.{u}) ↔
    v ∈ ({.vPop, .b1, .b2, .m1, .y2} : Set BenchVert.{u})
  rcases v <;> simp [benchA, benchB]

private lemma benchP1_trunc_eq (hne : (benchP1.{u}.vertSet ∩ (stepWeb benchWeb.{u}).B).Nonempty) :
    benchP1.initialSegmentTo (stepWeb benchWeb.{u}).B hne = ⟨.a1, [.m1]⟩ := by
  rw [initialSegmentTo_eq_prefixUpTo_of_mem benchP1 (stepWeb benchWeb.{u}).B hne
    (k := 1) (by simp [benchP1, Trail.verts_def])]
  · rfl
  · rw [benchWeb_stepB_eq]; simp [benchP1, Trail.verts_def]
  · intro j hj; obtain rfl : j = 0 := by omega
    rw [benchWeb_stepB_eq]; simp [benchP1, Trail.verts_def]

private lemma benchP2_trunc_eq (hne : (benchP2.{u}.vertSet ∩ (stepWeb benchWeb.{u}).B).Nonempty) :
    benchP2.initialSegmentTo (stepWeb benchWeb.{u}).B hne = ⟨.a2, [.x2, .y2]⟩ := by
  rw [initialSegmentTo_eq_prefixUpTo_of_mem benchP2 (stepWeb benchWeb.{u}).B hne
    (k := 2) (by simp [benchP2, Trail.verts_def])]
  · rfl
  · rw [benchWeb_stepB_eq]; simp [benchP2, Trail.verts_def]
  · rintro (_ | _ | _) hj <;> [skip; skip; omega] <;>
      (rw [benchWeb_stepB_eq]; simp [benchP2, Trail.verts_def])

private lemma benchWeb_stepP_eq :
    (stepWeb benchWeb.{u}).P = {⟨.a1, [.m1]⟩, ⟨.a2, [.x2, .y2]⟩} := by
  ext Q; rw [mem_stepWeb_P_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl | rfl, hne, rfl⟩
    exacts [by rw [benchP1_trunc_eq hne]; simp, by rw [benchP2_trunc_eq hne]; simp]
  · rintro (rfl | rfl)
    · have hne := stepWebB_isSeparator benchWeb.{u} benchP1 benchP1_isXYPath
      exact ⟨benchP1, Or.inl rfl, hne, (benchP1_trunc_eq hne).symm⟩
    · have hne := stepWebB_isSeparator benchWeb.{u} benchP2 benchP2_isXYPath
      exact ⟨benchP2, Or.inr rfl, hne, (benchP2_trunc_eq hne).symm⟩

private lemma benchWeb_step_trailVertSet :
    trailVertSet (stepWeb benchWeb.{u}).P = {.a1, .m1, .a2, .x2, .y2} := by
  ext v
  simp only [benchWeb_stepP_eq, mem_trailVertSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Trail.mem_vertSet_iff, Trail.verts_def, List.mem_cons,
    List.not_mem_nil, or_false]; tauto

private lemma benchWeb_Wn_zero_eq : Wn benchWeb.{u} 0 = {.f1, .b1, .b2} := by
  ext v; rw [Wn_def, iterWeb_zero, iterWeb_succ, iterWeb_zero,
    benchWeb_trailVertSet, benchWeb_step_trailVertSet]; rcases v <;> simp

private lemma benchWeb_b1_mem_step_hatB : BenchVert.b1 ∈ (iterWeb benchWeb.{u} 1).hatB := by
  rw [iterWeb_succ, iterWeb_zero, PartiallyLinkedWeb.mem_hatB_iff,
    benchWeb_stepB_eq, benchWeb_stepP_eq]
  exact ⟨by simp, fun ⟨Q, hQ, hter⟩ ↦ by
    rcases hQ with rfl | rfl <;> simp [Trail.terVert_def, Trail.verts_def] at hter⟩

private lemma benchTrailErr2_not_augmenting_step :
    ¬ IsAugmentingTrail (iterWeb benchWeb.{u} 1) benchTrailErr2 := by
  intro haug; have hch := haug.1.isTrail.1
  simp only [benchTrailErr2, Trail.verts_def, List.isChain_cons_cons] at hch
  rcases hch.2.2.2.1 with ⟨⟨hd, _⟩, _⟩ | hback
  · simp [benchWeb, benchDigraph] at hd
  · rcases mem_trailArcSet_iff.mp hback with ⟨Q, hQ, he⟩
    have hb := mem_trailVertSet_iff.mpr ⟨Q, hQ, (Trail.vertSet_of_mem_arcSet he).2⟩
    rw [iterWeb_succ, iterWeb_zero, benchWeb_step_trailVertSet] at hb; simp at hb

/-- Concrete non-degenerate uncountable ($\aleph_1$) intended-domain witness in universe `u`
jointly satisfying all hypotheses, invariants, and conclusions of the uncountable regular web
hindrance theorem and its popularity recursion lemmas, with nonempty linkage, nonempty popular
and unpopular sets, and a nontrivial first truncation step. -/
theorem uncountable_regular_wasteful_web_witness :
    ∃ (V : Type u) (L : PartiallyLinkedWeb V) (v : V) (𝒯 : Set (Trail V)),
      #↥L.hatA = ℵ₁ ∧ ℵ₁ ≤ #↥L.hatA ∧ (#↥L.hatA).IsRegular ∧ #↥L.hatB < #↥L.hatA ∧
      IsWasteful L.toWeb L.P ∧ L.P.Nonempty ∧
      v ∈ (iterWeb L 0).popularSet ∧ (iterWeb L 0).unpopularSet.Nonempty ∧ (Wn L 0).Nonempty ∧
      #↥𝒯 = #↥L.hatA ∧ (∀ T ∈ 𝒯, IsAugmentingTrail (iterWeb L 0) T) ∧ IsVJoint v 𝒯 ∧
      {T ∈ 𝒯 | ¬ IsAugmentingTrail (iterWeb L 1) T}.Nonempty ∧
      #(↥{T ∈ 𝒯 | ¬ IsAugmentingTrail (iterWeb L 1) T}) < #↥L.hatA ∧
      (limitWeb L).hatB \ L.hatA = (limitWeb L).popularSet ∧ (limitWeb L).popularSet.Nonempty ∧
      (¬ ∃ 𝒮 : Set (Trail V), #↥𝒮 = #↥L.hatA ∧ AreDisjoint 𝒮 ∧
        ∀ T ∈ 𝒮, IsAugmentingTrail (iterWeb L 1) T) ∧
      IsHindered L.toWeb := by
  let L := benchWeb.{u}
  have hcardA : #↥L.hatA = ℵ₁ := benchWeb_card_hatA
  have h1 : ℵ₁ ≤ #↥L.hatA := hcardA.ge
  have hreg : (#↥L.hatA).IsRegular := hcardA ▸ Cardinal.isRegular_aleph_one
  have hBA : #↥L.hatB < #↥L.hatA := benchWeb_card_hatB_lt
  have hvO : BenchVert.vPop ∈ (iterWeb L 0).popularSet := benchWeb_vPop_popular
  have hlim_eq := limitWeb_popularSet_eq L h1 hreg hBA
  have hv_lim : BenchVert.vPop ∈ (limitWeb L).popularSet := by
    rw [← hlim_eq, limitWeb_hatB_sdiff_hatA L hreg hBA, Set.mem_iUnion]; exact ⟨0, hvO⟩
  exact ⟨BenchVert.{u}, L, .vPop, benchPopFamily.{u}, hcardA, h1, hreg, hBA, hBA,
    ⟨benchP1, Or.inl rfl⟩, hvO, ⟨.uUnpop, benchWeb_uUnpop_unpopular⟩,
    ⟨.b1, by rw [benchWeb_Wn_zero_eq]; simp⟩, benchPopFamily_card, benchPopFamily_aug,
    benchPopFamily_isVJoint, ⟨benchTrailErr2, Or.inr rfl, benchTrailErr2_not_augmenting_step⟩,
    card_lose_augmenting_lt L hreg hBA 0 hvO benchPopFamily_card benchPopFamily_aug
      benchPopFamily_isVJoint, hlim_eq, ⟨.vPop, hv_lim⟩,
    (iterWeb_key_no_kappa L hreg hBA 1).1, isHindered_of_regular_above L h1 hreg hBA⟩

/-- Concrete non-degenerate uncountable ($\aleph_1$) bipartite graph witness in universe `u` with
a nonempty matching leaving infinitely many uncovered vertices in `B` and $\aleph_1$ uncovered
vertices in `A`, satisfying all hypotheses of `bipartiteGraph_wasteful_isHindered`. -/
theorem uncountable_bipartite_wasteful_witness :
    ∃ (A B : Type u) (G : BipartiteGraph A B) (M : Set (A × B)),
      #A = ℵ₁ ∧ #B = ℵ₀ ∧ M.Nonempty ∧ G.IsMatching M ∧
      ((Set.univ : Set B) \ bipMatchedRight M).Nonempty ∧
      #(↥((Set.univ : Set B) \ bipMatchedRight M)) <
        #(↥((Set.univ : Set A) \ bipMatchedLeft M)) ∧
      IsBipartiteHindered G := by
  let A : Type u := Option AlephOneIdx.{u}
  let B : Type u := ULift.{u} ℕ
  let G : BipartiteGraph A B := BipartiteGraph.completeGraph A B
  let M : Set (A × B) := {(none, ULift.up 0)}
  have hcardA : #A = ℵ₁ := by
    simp [A, Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)]
  have hcardB : #B = ℵ₀ := by simp [B]
  have hM : G.IsMatching M := by
    refine ⟨fun _ _ ↦ trivial, fun a b₁ b₂ h₁ h₂ ↦ ?_, fun a₁ a₂ b h₁ h₂ ↦ ?_⟩ <;>
      simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    exacts [h₁.2.trans h₂.2.symm, h₁.1.trans h₂.1.symm]
  have hunA : (ℵ₁ : Cardinal.{u}) ≤ #(↥((Set.univ : Set A) \ bipMatchedLeft M)) := by
    rw [← mk_alephOneIdx.{u}]
    refine Cardinal.mk_le_of_injective (f := fun α ↦ ⟨some α, trivial, ?_⟩)
      (fun α β h ↦ Option.some.inj (Subtype.ext_iff.mp h))
    rw [mem_bipMatchedLeft_iff]; rintro ⟨_, hb⟩; simp [M] at hb
  have hwaste : #(↥((Set.univ : Set B) \ bipMatchedRight M)) <
      #(↥((Set.univ : Set A) \ bipMatchedLeft M)) :=
    (((Cardinal.mk_subtype_le _).trans_eq hcardB).trans_lt Cardinal.aleph0_lt_aleph_one).trans_le
      hunA
  have hneB : ((Set.univ : Set B) \ bipMatchedRight M).Nonempty :=
    ⟨ULift.up 1, trivial, fun h ↦ by
      rcases mem_bipMatchedRight_iff.mp h with ⟨_, ha⟩
      cases congrArg (fun p : A × B ↦ p.2.down) ha⟩
  exact ⟨A, B, G, M, hcardA, hcardB, ⟨(none, ULift.up 0), rfl⟩, hM, hneB, hwaste,
    bipartiteGraph_wasteful_isHindered hM hwaste⟩

/-- Non-degenerate uncountable ($\aleph_1$) simple bipartite graph witness in universe `u`
instantiating `simpleGraph_wasteful_isHindered` with a nonempty matching subgraph. -/
theorem uncountable_simpleBipartite_wasteful_witness :
    ∃ (V : Type u) (G : SimpleGraph V) (A B : Set V) (M : G.Subgraph),
      #↥A = ℵ₁ ∧ #↥B = ℵ₀ ∧ G.IsBipartiteWith A B ∧ M.verts.Nonempty ∧ M.IsMatching ∧
      (B \ M.verts).Nonempty ∧ #(↥(B \ M.verts)) < #(↥(A \ M.verts)) ∧
      IsSimpleBipartiteHindered G A B := by
  let A₀ : Type u := Option AlephOneIdx.{u}
  let B₀ : Type u := ULift.{u} ℕ
  let G : SimpleGraph (A₀ ⊕ B₀) := (BipartiteGraph.completeGraph A₀ B₀).toSimpleGraph
  let A : Set (A₀ ⊕ B₀) := Set.range Sum.inl
  let B : Set (A₀ ⊕ B₀) := Set.range Sum.inr
  have hAB : G.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inr_ne_inl (h₂.trans h₁.symm), ?_⟩
    rintro (a | b) (a' | b') hadj
    · exact ((BipartiteGraph.completeGraph A₀ B₀).toSimpleGraph_adj_inl_inl a a' hadj).elim
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
    · exact ((BipartiteGraph.completeGraph A₀ B₀).toSimpleGraph_adj_inr_inr b b' hadj).elim
  let u₀ : A₀ ⊕ B₀ := Sum.inl none
  let v₀ : A₀ ⊕ B₀ := Sum.inr (ULift.up 0)
  let M : G.Subgraph :=
    { verts := {u₀, v₀}
      Adj := fun x y ↦ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)
      adj_sub := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ((BipartiteGraph.completeGraph A₀ B₀).toSimpleGraph_adj_inl_inr _ _).mpr trivial
        · exact ((BipartiteGraph.completeGraph A₀ B₀).toSimpleGraph_adj_inr_inl _ _).mpr trivial
      edge_vert := by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      symm := ⟨by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]⟩ }
  have hM : M.IsMatching := by
    rintro x (rfl | rfl)
    · exact ⟨v₀, Or.inl ⟨rfl, rfl⟩,
        fun y hy ↦ hy.elim And.right fun h ↦ (Sum.inl_ne_inr h.1).elim⟩
    · exact ⟨u₀, Or.inr ⟨rfl, rfl⟩,
        fun y hy ↦ hy.elim (fun h ↦ (Sum.inr_ne_inl h.1).elim) And.right⟩
  have hcardA : #↥A = ℵ₁ := by
    rw [Cardinal.mk_congr (Equiv.ofInjective _ Sum.inl_injective).symm]
    simp [A₀, Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)]
  have hcardB : #↥B = ℵ₀ := by
    rw [Cardinal.mk_congr (Equiv.ofInjective _ Sum.inr_injective).symm]; simp [B₀]
  have hunA : (ℵ₁ : Cardinal.{u}) ≤ #(↥(A \ M.verts)) := by
    rw [← mk_alephOneIdx.{u}]
    exact Cardinal.mk_le_of_injective
      (f := fun α ↦ ⟨Sum.inl (some α), ⟨some α, rfl⟩, by simp [M, u₀, v₀]⟩)
      (fun α β h ↦ Option.some.inj (Sum.inl.inj (Subtype.ext_iff.mp h)))
  have hwaste : #(↥(B \ M.verts)) < #(↥(A \ M.verts)) :=
    (((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hcardB).trans_lt
      Cardinal.aleph0_lt_aleph_one).trans_le hunA
  have hneB : (B \ M.verts).Nonempty :=
    ⟨Sum.inr (ULift.up 1), ⟨ULift.up 1, rfl⟩, fun h ↦
      h.elim Sum.inr_ne_inl fun h' ↦ by cases congrArg ULift.down (Sum.inr.inj h')⟩
  exact ⟨A₀ ⊕ B₀, G, A, B, M, hcardA, hcardB, hAB, ⟨u₀, by simp [M]⟩, hM, hneB, hwaste,
    simpleGraph_wasteful_isHindered hAB hM hwaste⟩

/-- Real-carrier counterexample on an uncountable regular wasteful `PartiallyLinkedWeb`: there
exists a trail `T` that is `(iterWeb L 1)`-augmenting, not `(iterWeb L 0)`-augmenting, and
`(iterWeb L 0)`-alternating, yet `T.terVert ∈ (iterWeb L 0).B` (so `T.terVert` lies in `Wn L 0`
rather than `(iterWeb L 1).B \ (iterWeb L 0).B` or `strictInNeigh (iterWeb L 0).D
(iterWeb L 0).unpopularSet`, and admits no single-edge extension to
`(iterWeb L 0).unpopularSet`). -/
theorem key_lemma_step_terVert_mem_B0_counterexample :
    ∃ (V : Type u) (L : PartiallyLinkedWeb V) (T : Trail V),
      ℵ₁ ≤ #↥L.hatA ∧ (#↥L.hatA).IsRegular ∧ #↥L.hatB < #↥L.hatA ∧
      IsAugmentingTrail (iterWeb L 1) T ∧ ¬ IsAugmentingTrail (iterWeb L 0) T ∧
      IsAlternatingTrail (iterWeb L 0) T ∧ T.terVert ∈ (iterWeb L 0).B ∧
      T.terVert ∉ (iterWeb L 1).B \ (iterWeb L 0).B ∧
      T.terVert ∉ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet ∧
      T.terVert ∈ Wn L 0 ∧
      ∀ u ∈ (iterWeb L 0).unpopularSet, ¬ IsAlternatingTrail (iterWeb L 0) (T.snoc u) := by
  let L := benchWeb.{u}
  let T : Trail BenchVert.{u} := ⟨.sErr1, [.b1]⟩
  have hs_hatA : BenchVert.sErr1 ∈ L.hatA := by
    rw [benchWeb_hatA_eq]; exact Or.inr (Or.inl rfl)
  have haug1 : IsAugmentingTrail (iterWeb L 1) T := by
    refine isAugmentingTrail_two (by simpa [iterWeb_hatA] using hs_hatA)
      benchWeb_b1_mem_step_hatB ?_ ?_
    · rw [iterWeb_succ, iterWeb_zero, stepWeb_D_adj, benchWeb_strictInNeigh_eq]
      exact ⟨by simp [L, benchWeb, benchDigraph], by simp⟩
    · intro harc
      rcases mem_trailArcSet_iff.mp harc with ⟨Q, hQ, he⟩
      have hs := mem_trailVertSet_iff.mpr ⟨Q, hQ, (Trail.vertSet_of_mem_arcSet he).1⟩
      rw [iterWeb_succ, iterWeb_zero, benchWeb_step_trailVertSet] at hs; simp at hs
  have halt0 : IsAlternatingTrail (iterWeb L 0) T :=
    isAlternatingTrail_two hs_hatA (by simp [L, benchWeb, benchDigraph])
      (by simp [L, benchWeb_trailArcSet])
  have hnot_aug0 : ¬ IsAugmentingTrail (iterWeb L 0) T := by
    intro haug0; have hb := haug0.2
    rw [iterWeb_zero, benchWeb_hatB_eq] at hb
    simp [T, Trail.terVert_def, Trail.verts_def] at hb
  have hb_B0 : T.terVert ∈ (iterWeb L 0).B := by
    simp [T, Trail.terVert_def, Trail.verts_def, L, benchWeb, benchB]
  refine ⟨BenchVert.{u}, L, T, benchWeb_card_hatA.ge,
    benchWeb_card_hatA ▸ Cardinal.isRegular_aleph_one, benchWeb_card_hatB_lt, haug1, hnot_aug0,
    halt0, hb_B0, fun h ↦ h.2 hb_B0, ?_, ?_, ?_⟩
  · rw [iterWeb_zero, benchWeb_strictInNeigh_eq]; simp [T, Trail.terVert_def, Trail.verts_def]
  · rw [benchWeb_Wn_zero_eq]; simp [T, Trail.terVert_def, Trail.verts_def]
  · intro u hu hsnoc
    rw [iterWeb_zero, benchWeb_unpopularSet_eq, Set.mem_singleton_iff] at hu; subst hu
    have hch := hsnoc.isTrail.1
    rw [verts_two_snoc, iterWeb_zero, List.isChain_cons_cons, List.isChain_cons_cons] at hch
    rcases hch.2.1 with ⟨hd, _⟩ | hback
    · simp [L, benchWeb, benchDigraph] at hd
    · simp [L, benchWeb_trailArcSet] at hback

/-- Real-carrier counterexample on an uncountable regular wasteful `PartiallyLinkedWeb`: for a
popular vertex `v ∈ (iterWeb L 0).popularSet` with `#↥L.hatA`-sized `v`-joint witness family `𝒯`,
there exists a trail `T ∈ 𝒯` failing to be `(iterWeb L 1)`-augmenting whose initial segment `T''`
up to its first vertex in `Wn L 0 ∪ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet`
terminates in `strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet \ Wn L 0`, yet no
one-edge extension `T''.snoc u` (`u ∈ (iterWeb L 0).unpopularSet`) is
`(iterWeb L 0)`-alternating. -/
theorem cor_less_than_k_lose_first_hit_counterexample :
    ∃ (V : Type u) (L : PartiallyLinkedWeb V) (v : V) (𝒯 : Set (Trail V)) (T : Trail V)
      (hne : (T.vertSet ∩
        (Wn L 0 ∪ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet)).Nonempty),
      ℵ₁ ≤ #↥L.hatA ∧ (#↥L.hatA).IsRegular ∧ #↥L.hatB < #↥L.hatA ∧
      v ∈ (iterWeb L 0).popularSet ∧ #↥𝒯 = #↥L.hatA ∧
      (∀ R ∈ 𝒯, IsAugmentingTrail (iterWeb L 0) R) ∧ IsVJoint v 𝒯 ∧
      T ∈ 𝒯 ∧ ¬ IsAugmentingTrail (iterWeb L 1) T ∧
      let T'' := T.initialSegmentTo
        (Wn L 0 ∪ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet) hne
      T''.terVert ∈ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet ∧
      T''.terVert ∉ Wn L 0 ∧
      ∀ u ∈ (iterWeb L 0).unpopularSet, ¬ IsAlternatingTrail (iterWeb L 0) (T''.snoc u) := by
  let L := benchWeb.{u}
  let T := benchTrailErr2.{u}
  let S := Wn L 0 ∪ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet
  have hS_eq : S = {.f1, .b1, .b2, .m1, .y2} := by
    ext x
    change x ∈ Wn benchWeb.{u} 0 ∪ strictInNeigh benchWeb.{u}.D benchWeb.{u}.unpopularSet ↔ _
    rw [Set.mem_union, benchWeb_Wn_zero_eq, benchWeb_strictInNeigh_eq]; rcases x <;> simp
  have hne : (T.vertSet ∩ S).Nonempty :=
    ⟨.y2, by simp [T, benchTrailErr2, Trail.mem_vertSet_iff, Trail.verts_def],
      by rw [hS_eq]; simp⟩
  have hT''_eq : T.initialSegmentTo S hne = ⟨.sErr2, [.y2]⟩ := by
    rw [initialSegmentTo_eq_prefixUpTo_of_mem T S hne
      (k := 1) (by simp [T, benchTrailErr2, Trail.verts_def])]
    · rfl
    · rw [hS_eq]; simp [T, benchTrailErr2, Trail.verts_def]
    · intro j hj; obtain rfl : j = 0 := by omega
      rw [hS_eq]; simp [T, benchTrailErr2, Trail.verts_def]
  refine ⟨BenchVert.{u}, L, .vPop, benchPopFamily.{u}, T, hne, benchWeb_card_hatA.ge,
    benchWeb_card_hatA ▸ Cardinal.isRegular_aleph_one, benchWeb_card_hatB_lt,
    benchWeb_vPop_popular, benchPopFamily_card, benchPopFamily_aug, benchPopFamily_isVJoint,
    Or.inr rfl, benchTrailErr2_not_augmenting_step, ?_⟩
  dsimp only
  rw [show T.initialSegmentTo
      (Wn L 0 ∪ strictInNeigh (iterWeb L 0).D (iterWeb L 0).unpopularSet) hne =
      ⟨.sErr2, [.y2]⟩ from hT''_eq]
  refine ⟨by
      rw [iterWeb_zero, benchWeb_strictInNeigh_eq]; simp [Trail.terVert_def, Trail.verts_def],
    by rw [benchWeb_Wn_zero_eq]; simp [Trail.terVert_def, Trail.verts_def], fun u hu hsnoc ↦ ?_⟩
  rw [iterWeb_zero, benchWeb_unpopularSet_eq, Set.mem_singleton_iff] at hu; subst hu
  let Q : Trail BenchVert.{u} := (⟨.sErr2, [.y2]⟩ : Trail BenchVert.{u}).snoc .uUnpop
  change IsAlternatingTrail L Q at hsnoc
  have hv : Q.verts = [.sErr2, .y2, .uUnpop] := verts_two_snoc _ _ _
  have hQ_len : 1 + 1 < Q.verts.length := by rw [hv]; decide
  have hQ0 : Q.verts[0]'(by omega) = .sErr2 := by simp [hv]
  have hQ1 : Q.verts[1]'(by omega) = .y2 := by simp [hv]
  have hQ2 : Q.verts[2]'hQ_len = .uUnpop := by simp [hv]
  have hgb := hsnoc.goBackCond 1 Nat.one_pos hQ_len (by rw [hQ1, benchWeb_trailVertSet]; simp)
    ⟨List.isChain_iff_getElem.mp hsnoc.isTrail.1 0 (by omega),
      by rw [hQ0, hQ1]; simp [L, benchWeb, benchDigraph]⟩
  have hback := (L.revDigraph_backward_iff _ _).mp hgb
  rw [hQ2, hQ1, benchWeb_trailArcSet] at hback; simp at hback

end UncountableBenchmarkAndCounterexamples

end Papers.arxiv_2410_19583
