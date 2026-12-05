module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subramanian Arumugam, Suresh Manjanath
   Hegde, Shashanka Kulamarva, "An improved upper bound for the domination number of a graph",
   arXiv:2401.02765, https://arxiv.org/abs/2401.02765, DOI:
   https://doi.org/10.1007/s12044-025-00850-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic

/-!
# Gluing Construction and $\mathscr{F}$ Families for $\gamma(G) = \lfloor\sqrt{n}\rfloor$

Formalizes the gluing construction `Papers.arxiv_2401_02765.sqrtDomGlue`, the induced subgraphs
$H_1^I$ and $H_2^I$, neighborhood operators, the repaired structural specification
`Papers.arxiv_2401_02765.IsSqrtDomConstruction` and family
`Papers.arxiv_2401_02765.IsSqrtDomFamily`, and the literal compiled formulation
`Papers.arxiv_2401_02765.IsLiteralSqrtDomConstruction` /
`Papers.arxiv_2401_02765.IsLiteralSqrtDomFamily` from Arumugam, Hegde, and Kulamarva
(`arXiv:2401.02765`).

## Main declarations

- **Gluing construction and induced subgraphs**: `Papers.arxiv_2401_02765.sqrtDomGlue`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_def`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_adj_inl_inl`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_adj_inr_inr`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_adj_inl_inr`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_adj_inr_inl`,
  `Papers.arxiv_2401_02765.instDecidableRelSqrtDomGlueAdj`,
  `Papers.arxiv_2401_02765.sqrtDomH1Sub`, `Papers.arxiv_2401_02765.sqrtDomH2SubVerts`,
  `Papers.arxiv_2401_02765.mem_sqrtDomH2SubVerts`, `Papers.arxiv_2401_02765.sqrtDomH2Sub`,
  `Papers.arxiv_2401_02765.isDominatingSet_sqrtDomH2Sub_iff`,
  `Papers.arxiv_2401_02765.sqrtDomComplNbrInH1`,
  `Papers.arxiv_2401_02765.mem_sqrtDomComplNbrInH1`,
  `Papers.arxiv_2401_02765.sqrtDomComplNbrInH1_subset`,
  `Papers.arxiv_2401_02765.sqrtDomSetNbrInH1`,
  `Papers.arxiv_2401_02765.mem_sqrtDomSetNbrInH1`,
  `Papers.arxiv_2401_02765.sqrtDomSetNbrInH1_subset_of_subset`.
- **Repaired and literal graph families**: `Papers.arxiv_2401_02765.IsSqrtDomConstruction`,
  `Papers.arxiv_2401_02765.isSqrtDomConstruction_def`,
  `Papers.arxiv_2401_02765.isSqrtDomConstruction_iff`,
  `Papers.arxiv_2401_02765.conditionC_iff_sub_one`,
  `Papers.arxiv_2401_02765.conditionC_iff_int_sub_one`,
  `Papers.arxiv_2401_02765.IsSqrtDomFamily`, `Papers.arxiv_2401_02765.isSqrtDomFamily_def`,
  `Papers.arxiv_2401_02765.isSqrtDomFamily_iff`,
  `Papers.arxiv_2401_02765.iso_isSqrtDomFamily_iff`,
  `Papers.arxiv_2401_02765.sqrtDomGlue_isSqrtDomFamily`,
  `Papers.arxiv_2401_02765.IsLiteralSqrtDomConstruction`,
  `Papers.arxiv_2401_02765.IsLiteralSqrtDomFamily`,
  `Papers.arxiv_2401_02765.IsSqrtDomConstruction.toLiteral`,
  `Papers.arxiv_2401_02765.IsSqrtDomFamily.toLiteral`.

## Source correspondence

Corresponds to `Domination.tex` (`arXiv:2401.02765`),
`\label{dfn:SpecialGraphClass}` (lines 127–161).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2401_02765/Characterization.lean` for the
statement discrepancy between `Papers.arxiv_2401_02765.IsLiteralSqrtDomConstruction` and
`Papers.arxiv_2401_02765.IsSqrtDomConstruction`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02765

open SimpleGraph

/-! ### 1. Gluing Construction and Induced Subgraphs -/

section Construction

variable {k : ℕ} {W : Type*}

/-- Glues a graph `H₁` on `Fin k` and a graph `H₂` on `W` into a graph on `Fin k ⊕ W` according
to the vertex partition `part : W → Option (Fin k)` (`some i` for `V_i`, `none` for `V_{k+1}`)
and cross-adjacency `cross : W → Fin k → Prop` from `V_{k+1}` to `H₁`. -/
def sqrtDomGlue (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) : SimpleGraph (Fin k ⊕ W) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => H₁.Adj i j
    | .inr a, .inr b => H₂.Adj a b
    | .inl i, .inr w => match part w with | some j => i = j | none => cross w i
    | .inr w, .inl i => match part w with | some j => i = j | none => cross w i
  symm := ⟨fun u v h ↦ by
    rcases u with i | w <;> rcases v with j | b <;>
      first | exact H₁.adj_symm h | exact H₂.adj_symm h | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | w <;> first | exact H₁.loopless.irrefl i h | exact H₂.loopless.irrefl w h⟩

/-- Definitional expansion of `Papers.arxiv_2401_02765.sqrtDomGlue`. -/
lemma sqrtDomGlue_def (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) :
    sqrtDomGlue H₁ H₂ part cross =
      { Adj := fun u v ↦
          match u, v with
          | .inl i, .inl j => H₁.Adj i j
          | .inr a, .inr b => H₂.Adj a b
          | .inl i, .inr w => match part w with | some j => i = j | none => cross w i
          | .inr w, .inl i => match part w with | some j => i = j | none => cross w i
        symm := ⟨fun u v h ↦ by
          rcases u with i | w <;> rcases v with j | b <;>
            first | exact H₁.adj_symm h | exact H₂.adj_symm h | exact h⟩
        loopless := ⟨fun u h ↦ by
          rcases u with i | w <;>
            first | exact H₁.loopless.irrefl i h | exact H₂.loopless.irrefl w h⟩ } :=
  rfl

@[simp, grind =]
lemma sqrtDomGlue_adj_inl_inl (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) (i j : Fin k) :
    (sqrtDomGlue H₁ H₂ part cross).Adj (.inl i) (.inl j) ↔ H₁.Adj i j :=
  Iff.rfl

@[simp, grind =]
lemma sqrtDomGlue_adj_inr_inr (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) (a b : W) :
    (sqrtDomGlue H₁ H₂ part cross).Adj (.inr a) (.inr b) ↔ H₂.Adj a b :=
  Iff.rfl

@[simp, grind =]
lemma sqrtDomGlue_adj_inl_inr (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) (i : Fin k) (w : W) :
    (sqrtDomGlue H₁ H₂ part cross).Adj (.inl i) (.inr w) ↔
      match part w with | some j => i = j | none => cross w i :=
  Iff.rfl

@[simp, grind =]
lemma sqrtDomGlue_adj_inr_inl (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) (w : W) (i : Fin k) :
    (sqrtDomGlue H₁ H₂ part cross).Adj (.inr w) (.inl i) ↔
      match part w with | some j => i = j | none => cross w i :=
  Iff.rfl

/-- Decidable adjacency for `Papers.arxiv_2401_02765.sqrtDomGlue`. -/
instance instDecidableRelSqrtDomGlueAdj (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] [∀ w i, Decidable (cross w i)] :
    DecidableRel (sqrtDomGlue H₁ H₂ part cross).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (H₁.Adj i j))
  | .inr a, .inr b => inferInstanceAs (Decidable (H₂.Adj a b))
  | .inl i, .inr w => match h : part w with
    | some j => decidable_of_iff (i = j) (by simp [h])
    | none => decidable_of_iff (cross w i) (by simp [h])
  | .inr w, .inl i => match h : part w with
    | some j => decidable_of_iff (i = j) (by simp [h])
    | none => decidable_of_iff (cross w i) (by simp [h])

/-- The induced subgraph `H₁[I]` on the index subset `I : Finset (Fin k)`. -/
def sqrtDomH1Sub (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k)) :
    SimpleGraph (I : Set (Fin k)) :=
  H₁.induce (I : Set (Fin k))

lemma sqrtDomH1Sub_def (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k)) :
    sqrtDomH1Sub H₁ I = H₁.induce (I : Set (Fin k)) :=
  rfl

@[simp, grind =]
lemma sqrtDomH1Sub_adj (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k))
    (u v : (I : Set (Fin k))) :
    (sqrtDomH1Sub H₁ I).Adj u v ↔ H₁.Adj u.1 v.1 :=
  Iff.rfl

/-- The vertex finset of the induced subgraph `H₂^I`: vertices in `V_i` (`i ∈ I`) together with
vertices in `V_{k+1}` having no `H₁`-neighbors outside `I`. -/
noncomputable def sqrtDomH2SubVerts [Fintype W] (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (I : Finset (Fin k)) : Finset W := by
  classical
  exact Finset.univ.filter fun w ↦
    match part w with
    | some i => i ∈ I
    | none => ∀ i, cross w i → i ∈ I

lemma sqrtDomH2SubVerts_def [Fintype W] (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (I : Finset (Fin k)) :
    sqrtDomH2SubVerts part cross I = by
      classical
      exact Finset.univ.filter fun w ↦
        match part w with
        | some i => i ∈ I
        | none => ∀ i, cross w i → i ∈ I :=
  rfl

@[simp, grind =]
lemma mem_sqrtDomH2SubVerts [Fintype W] (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (I : Finset (Fin k)) (w : W) :
    w ∈ sqrtDomH2SubVerts part cross I ↔
      match part w with
      | some i => i ∈ I
      | none => ∀ i, cross w i → i ∈ I := by
  classical simp [sqrtDomH2SubVerts]

/-- The induced subgraph `H₂^I` on `Papers.arxiv_2401_02765.sqrtDomH2SubVerts part cross I`. -/
noncomputable def sqrtDomH2Sub [Fintype W] (H₂ : SimpleGraph W) (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (I : Finset (Fin k)) :
    SimpleGraph (sqrtDomH2SubVerts part cross I : Set W) :=
  H₂.induce (sqrtDomH2SubVerts part cross I : Set W)

lemma sqrtDomH2Sub_def [Fintype W] (H₂ : SimpleGraph W) (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (I : Finset (Fin k)) :
    sqrtDomH2Sub H₂ part cross I = H₂.induce (sqrtDomH2SubVerts part cross I : Set W) :=
  rfl

@[simp, grind =]
lemma sqrtDomH2Sub_adj [Fintype W] (H₂ : SimpleGraph W) (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (I : Finset (Fin k))
    (u v : (sqrtDomH2SubVerts part cross I : Set W)) :
    (sqrtDomH2Sub H₂ part cross I).Adj u v ↔ H₂.Adj u.1 v.1 :=
  Iff.rfl

/-- Equivalence between `H₂^I`-domination by a subset `S ⊆ V(H₂^I)` and domination of
`V(H₂^I)` by `S` inside `H₂`. -/
lemma isDominatingSet_sqrtDomH2Sub_iff [Fintype W] (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop) (I : Finset (Fin k))
    {S : Finset W} (hSsub : S ⊆ sqrtDomH2SubVerts part cross I) :
    (sqrtDomH2Sub H₂ part cross I).IsDominatingSet
        (Subtype.val ⁻¹' (S : Set W) : Set (sqrtDomH2SubVerts part cross I : Set W)) ↔
      ∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u := by
  refine ⟨fun h v hv hvS ↦ ?_, fun h ⟨v, hv⟩ hvS ↦ ?_⟩
  · obtain ⟨⟨u, _⟩, huS, hadj⟩ := h ⟨v, hv⟩ hvS; exact ⟨u, huS, hadj⟩
  · obtain ⟨u, huS, hadj⟩ := h v (Finset.mem_coe.mp hv) hvS
    exact ⟨⟨u, Finset.mem_coe.mpr (hSsub huS)⟩, huS, hadj⟩

/-- The `H₁`-neighborhood of the complement of `I` restricted to `I`, corresponding to
$N_{H_1^I}(\overline{I})$. -/
noncomputable def sqrtDomComplNbrInH1 (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k)) :
    Finset (Fin k) := by
  classical exact I.filter fun j ↦ ∃ i ∉ I, H₁.Adj i j

lemma sqrtDomComplNbrInH1_def (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k)) :
    sqrtDomComplNbrInH1 H₁ I = by
      classical exact I.filter fun j ↦ ∃ i ∉ I, H₁.Adj i j :=
  rfl

@[simp, grind =]
lemma mem_sqrtDomComplNbrInH1 (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k)) (j : Fin k) :
    j ∈ sqrtDomComplNbrInH1 H₁ I ↔ j ∈ I ∧ ∃ i ∉ I, H₁.Adj i j := by
  classical simp [sqrtDomComplNbrInH1]

/-- `sqrtDomComplNbrInH1 H₁ I` is a subset of `I`. -/
lemma sqrtDomComplNbrInH1_subset (H₁ : SimpleGraph (Fin k)) (I : Finset (Fin k)) :
    sqrtDomComplNbrInH1 H₁ I ⊆ I :=
  fun j hj ↦ ((mem_sqrtDomComplNbrInH1 H₁ I j).mp hj).1

/-- The `H₁`-neighborhood of a subset `S : Finset W` via the cross-adjacency of
`Papers.arxiv_2401_02765.sqrtDomGlue`. -/
noncomputable def sqrtDomSetNbrInH1 (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (S : Finset W) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦
    ∃ w ∈ S, match part w with | some j => i = j | none => cross w i

lemma sqrtDomSetNbrInH1_def (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) (S : Finset W) :
    sqrtDomSetNbrInH1 part cross S = by
      classical
      exact Finset.univ.filter fun i ↦
        ∃ w ∈ S, match part w with | some j => i = j | none => cross w i :=
  rfl

@[simp, grind =]
lemma mem_sqrtDomSetNbrInH1 (part : W → Option (Fin k)) (cross : W → Fin k → Prop)
    (S : Finset W) (i : Fin k) :
    i ∈ sqrtDomSetNbrInH1 part cross S ↔
      ∃ w ∈ S, match part w with | some j => i = j | none => cross w i := by
  classical simp [sqrtDomSetNbrInH1]

/-- If `S ⊆ V(H₂^I)`, then `N_{H₁}(S) ⊆ I`. -/
lemma sqrtDomSetNbrInH1_subset_of_subset [Fintype W] (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) {I : Finset (Fin k)} {S : Finset W}
    (hS : S ⊆ sqrtDomH2SubVerts part cross I) :
    sqrtDomSetNbrInH1 part cross S ⊆ I := by
  intro i hi
  obtain ⟨w, hwS, hadj⟩ := (mem_sqrtDomSetNbrInH1 part cross S i).mp hi
  have hw := (mem_sqrtDomH2SubVerts part cross I w).mp (hS hwS)
  cases hp : part w <;> simp_all

end Construction

/-! ### 2. Repaired and Literal Graph Families -/

section Families

/-- Repaired structural specification for `Papers.arxiv_2401_02765.sqrtDomGlue`: order bounds on
`W`, nonemptiness of parts `V_i` for non-isolated vertices `i` in `H₁`, degree at least `2` from
`V_{k+1}` to `H₁`, and the repaired Condition `(C)` quantifying over all `S ⊆ V(H₂)` dominating
`V(H₂^I)` inside `H₂` with `N_{H₁}(S)` intersected with `I`. -/
def IsSqrtDomConstruction {k : ℕ} {W : Type*} [Fintype W] (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) : Prop :=
  (k * (k - 1) ≤ Fintype.card W ∧ Fintype.card W ≤ k ^ 2 + k) ∧
  (∀ i : Fin k, (∃ j : Fin k, H₁.Adj i j) → ∃ w : W, part w = some i) ∧
  (∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) ∧
  (∀ (I : Finset (Fin k)) (S : Finset W),
    (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
    S.card < I.card →
    ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card)

lemma isSqrtDomConstruction_def {k : ℕ} {W : Type*} [Fintype W] (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) :
    IsSqrtDomConstruction H₁ H₂ part cross =
      ((k * (k - 1) ≤ Fintype.card W ∧ Fintype.card W ≤ k ^ 2 + k) ∧
      (∀ i : Fin k, (∃ j : Fin k, H₁.Adj i j) → ∃ w : W, part w = some i) ∧
      (∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) ∧
      (∀ (I : Finset (Fin k)) (S : Finset W),
        (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
        S.card < I.card →
        ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card)) :=
  rfl

@[simp, grind =]
lemma isSqrtDomConstruction_iff {k : ℕ} {W : Type*} [Fintype W] (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) :
    IsSqrtDomConstruction H₁ H₂ part cross ↔
      ((k * (k - 1) ≤ Fintype.card W ∧ Fintype.card W ≤ k ^ 2 + k) ∧
      (∀ i : Fin k, (∃ j : Fin k, H₁.Adj i j) → ∃ w : W, part w = some i) ∧
      (∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) ∧
      (∀ (I : Finset (Fin k)) (S : Finset W),
        (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
        S.card < I.card →
        ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card)) :=
  Iff.rfl

/-- Equivalence between strict `< I.card` Condition `(C)` and `≤ I.card - 1` when `I.Nonempty`
(avoiding truncated natural subtraction at `I = ∅`). -/
theorem conditionC_iff_sub_one {k : ℕ} {W : Type*} [Fintype W] (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) :
    (∀ (I : Finset (Fin k)) (S : Finset W),
      (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
      S.card < I.card →
      ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card) ↔
    (∀ (I : Finset (Fin k)), I.Nonempty → ∀ (S : Finset W),
      (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
      S.card ≤ I.card - 1 →
      ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card ≤ I.card - 1) := by
  refine ⟨fun h I hIne S hdom hcard ↦ ?_, fun h I S hdom hcard ↦ ?_⟩
  · have := Finset.card_pos.mpr hIne; have := h I S hdom (by omega); omega
  · have := h I (Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)) S hdom (by omega); omega

/-- Integer-cast equivalence for Condition `(C)` without requiring `I.Nonempty`. -/
theorem conditionC_iff_int_sub_one {k : ℕ} {W : Type*} [Fintype W] (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) :
    (∀ (I : Finset (Fin k)) (S : Finset W),
      (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
      S.card < I.card →
      ((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card) ↔
    (∀ (I : Finset (Fin k)) (S : Finset W),
      (∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u) →
      (S.card : ℤ) ≤ (I.card : ℤ) - 1 →
      (((sqrtDomSetNbrInH1 part cross S ∩ I) ∪ sqrtDomComplNbrInH1 H₁ I).card : ℤ) ≤
        (I.card : ℤ) - 1) := by
  refine ⟨fun h I S hdom hcard ↦ ?_, fun h I S hdom hcard ↦ ?_⟩
  · have := h I S hdom (by omega); omega
  · have := h I S hdom (by omega); omega

/-- The repaired graph family $\mathscr{F}$: finite graphs isomorphic to a repaired gluing
construction `Papers.arxiv_2401_02765.sqrtDomGlue H₁ H₂ part cross` satisfying
`Papers.arxiv_2401_02765.IsSqrtDomConstruction`. -/
def IsSqrtDomFamily {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (W : Type) (_ : Fintype W) (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop),
    IsSqrtDomConstruction H₁ H₂ part cross ∧ Nonempty (G ≃g sqrtDomGlue H₁ H₂ part cross)

lemma isSqrtDomFamily_def {V : Type*} (G : SimpleGraph V) :
    IsSqrtDomFamily G =
      (∃ (k : ℕ) (W : Type) (_ : Fintype W) (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
        (part : W → Option (Fin k)) (cross : W → Fin k → Prop),
        IsSqrtDomConstruction H₁ H₂ part cross ∧
          Nonempty (G ≃g sqrtDomGlue H₁ H₂ part cross)) :=
  rfl

@[simp, grind =]
lemma isSqrtDomFamily_iff {V : Type*} (G : SimpleGraph V) :
    IsSqrtDomFamily G ↔
      ∃ (k : ℕ) (W : Type) (_ : Fintype W) (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
        (part : W → Option (Fin k)) (cross : W → Fin k → Prop),
        IsSqrtDomConstruction H₁ H₂ part cross ∧
          Nonempty (G ≃g sqrtDomGlue H₁ H₂ part cross) :=
  Iff.rfl

/-- Graph isomorphism preserves membership in `Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem iso_isSqrtDomFamily_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : IsSqrtDomFamily G ↔ IsSqrtDomFamily G' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, W, instW, H₁, H₂, part, cross, hc, ⟨iso⟩⟩
    exact ⟨k, W, instW, H₁, H₂, part, cross, hc, ⟨e.symm.trans iso⟩⟩
  · rintro ⟨k, W, instW, H₁, H₂, part, cross, hc, ⟨iso⟩⟩
    exact ⟨k, W, instW, H₁, H₂, part, cross, hc, ⟨e.trans iso⟩⟩

private def sqrtDomGlueEquivRight {k : ℕ} {W W' : Type*} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) (e : W ≃ W') :
    sqrtDomGlue H₁ H₂ part cross ≃g
      sqrtDomGlue H₁ (H₂.comap e.symm) (fun w' ↦ part (e.symm w'))
        (fun w' i ↦ cross (e.symm w') i) where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin k)) e
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

private lemma isSqrtDomConstruction_congr_right {k : ℕ} {W W' : Type*} [Fintype W] [Fintype W']
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph W} {part : W → Option (Fin k)}
    {cross : W → Fin k → Prop} (h : IsSqrtDomConstruction H₁ H₂ part cross) (e : W ≃ W') :
    IsSqrtDomConstruction H₁ (H₂.comap e.symm) (fun w' ↦ part (e.symm w'))
      (fun w' i ↦ cross (e.symm w') i) := by
  classical
  rcases h with ⟨hcard, hpart, hnone, hC⟩
  have hcardW : Fintype.card W' = Fintype.card W := Fintype.card_congr e.symm
  refine ⟨hcardW ▸ hcard, fun i hi ↦ let ⟨w, hw⟩ := hpart i hi; ⟨e w, by simpa using hw⟩,
    fun w' hw' ↦ hnone (e.symm w') hw', fun I S' hdom hScard ↦ ?_⟩
  let S : Finset W := S'.image e.symm
  have hdom' : ∀ v ∈ sqrtDomH2SubVerts part cross I, v ∉ S → ∃ u ∈ S, H₂.Adj v u := by
    intro v hv hvS
    have hv' : e v ∈ sqrtDomH2SubVerts (fun w' ↦ part (e.symm w'))
        (fun w' i ↦ cross (e.symm w') i) I := by
      simpa [mem_sqrtDomH2SubVerts] using (mem_sqrtDomH2SubVerts part cross I v).mp hv
    have hvS' : e v ∉ S' := fun hm ↦ hvS (Finset.mem_image.mpr ⟨e v, hm, e.symm_apply_apply v⟩)
    obtain ⟨u', hu', hadj⟩ := hdom (e v) hv' hvS'
    exact ⟨e.symm u', Finset.mem_image_of_mem e.symm hu', by simpa using hadj⟩
  have hnbr : sqrtDomSetNbrInH1 (fun w' ↦ part (e.symm w'))
      (fun w' i ↦ cross (e.symm w') i) S' = sqrtDomSetNbrInH1 part cross S := by
    ext i; simp only [mem_sqrtDomSetNbrInH1, S, Finset.mem_image]
    exact ⟨fun ⟨w', hw', hm⟩ ↦ ⟨e.symm w', ⟨w', hw', rfl⟩, hm⟩,
      by rintro ⟨w, ⟨w', hw', rfl⟩, hm⟩; exact ⟨w', hw', hm⟩⟩
  rw [hnbr]
  exact hC I S hdom' (lt_of_le_of_lt Finset.card_image_le hScard)

/-- Every `Papers.arxiv_2401_02765.sqrtDomGlue` satisfying
`Papers.arxiv_2401_02765.IsSqrtDomConstruction` belongs to
`Papers.arxiv_2401_02765.IsSqrtDomFamily`. -/
theorem sqrtDomGlue_isSqrtDomFamily {k : ℕ} {W : Type*} [Fintype W]
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph W} {part : W → Option (Fin k)}
    {cross : W → Fin k → Prop} (h : IsSqrtDomConstruction H₁ H₂ part cross) :
    IsSqrtDomFamily (sqrtDomGlue H₁ H₂ part cross) := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  exact ⟨k, Fin (Fintype.card W), inferInstance, H₁, H₂.comap e.symm,
    fun w' ↦ part (e.symm w'), fun w' i ↦ cross (e.symm w') i,
    isSqrtDomConstruction_congr_right h e, ⟨sqrtDomGlueEquivRight H₁ H₂ part cross e⟩⟩

/-- Literal Condition `(C)` from the source paper: restricts `S` to subsets of
`Papers.arxiv_2401_02765.sqrtDomH2SubVerts part cross I` dominating the induced subgraph `H₂^I`
and omits the intersection of `N_{H₁}(S)` with `I`. -/
def IsLiteralSqrtDomConstruction {k : ℕ} {W : Type*} [Fintype W] (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph W) (part : W → Option (Fin k)) (cross : W → Fin k → Prop) : Prop :=
  (k * (k - 1) ≤ Fintype.card W ∧ Fintype.card W ≤ k ^ 2 + k) ∧
  (∀ i : Fin k, (∃ j : Fin k, H₁.Adj i j) → ∃ w : W, part w = some i) ∧
  (∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) ∧
  (∀ (I : Finset (Fin k)) (S : Finset W),
    S ⊆ sqrtDomH2SubVerts part cross I →
    (sqrtDomH2Sub H₂ part cross I).IsDominatingSet
      (Subtype.val ⁻¹' (S : Set W) : Set (sqrtDomH2SubVerts part cross I : Set W)) →
    S.card < I.card →
    (sqrtDomSetNbrInH1 part cross S ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card)

lemma isLiteralSqrtDomConstruction_def {k : ℕ} {W : Type*} [Fintype W]
    (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W) (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) :
    IsLiteralSqrtDomConstruction H₁ H₂ part cross =
      ((k * (k - 1) ≤ Fintype.card W ∧ Fintype.card W ≤ k ^ 2 + k) ∧
      (∀ i : Fin k, (∃ j : Fin k, H₁.Adj i j) → ∃ w : W, part w = some i) ∧
      (∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) ∧
      (∀ (I : Finset (Fin k)) (S : Finset W),
        S ⊆ sqrtDomH2SubVerts part cross I →
        (sqrtDomH2Sub H₂ part cross I).IsDominatingSet
          (Subtype.val ⁻¹' (S : Set W) : Set (sqrtDomH2SubVerts part cross I : Set W)) →
        S.card < I.card →
        (sqrtDomSetNbrInH1 part cross S ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card)) :=
  rfl

@[simp, grind =]
lemma isLiteralSqrtDomConstruction_iff {k : ℕ} {W : Type*} [Fintype W]
    (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W) (part : W → Option (Fin k))
    (cross : W → Fin k → Prop) :
    IsLiteralSqrtDomConstruction H₁ H₂ part cross ↔
      ((k * (k - 1) ≤ Fintype.card W ∧ Fintype.card W ≤ k ^ 2 + k) ∧
      (∀ i : Fin k, (∃ j : Fin k, H₁.Adj i j) → ∃ w : W, part w = some i) ∧
      (∀ w : W, part w = none → ∃ i j : Fin k, i ≠ j ∧ cross w i ∧ cross w j) ∧
      (∀ (I : Finset (Fin k)) (S : Finset W),
        S ⊆ sqrtDomH2SubVerts part cross I →
        (sqrtDomH2Sub H₂ part cross I).IsDominatingSet
          (Subtype.val ⁻¹' (S : Set W) : Set (sqrtDomH2SubVerts part cross I : Set W)) →
        S.card < I.card →
        (sqrtDomSetNbrInH1 part cross S ∪ sqrtDomComplNbrInH1 H₁ I).card < I.card)) :=
  Iff.rfl

/-- The literal source-paper family $\mathscr{F}$ built from
`Papers.arxiv_2401_02765.IsLiteralSqrtDomConstruction`. -/
def IsLiteralSqrtDomFamily {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (W : Type) (_ : Fintype W) (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
    (part : W → Option (Fin k)) (cross : W → Fin k → Prop),
    IsLiteralSqrtDomConstruction H₁ H₂ part cross ∧
      Nonempty (G ≃g sqrtDomGlue H₁ H₂ part cross)

lemma isLiteralSqrtDomFamily_def {V : Type*} (G : SimpleGraph V) :
    IsLiteralSqrtDomFamily G =
      (∃ (k : ℕ) (W : Type) (_ : Fintype W) (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
        (part : W → Option (Fin k)) (cross : W → Fin k → Prop),
        IsLiteralSqrtDomConstruction H₁ H₂ part cross ∧
          Nonempty (G ≃g sqrtDomGlue H₁ H₂ part cross)) :=
  rfl

@[simp, grind =]
lemma isLiteralSqrtDomFamily_iff {V : Type*} (G : SimpleGraph V) :
    IsLiteralSqrtDomFamily G ↔
      ∃ (k : ℕ) (W : Type) (_ : Fintype W) (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph W)
        (part : W → Option (Fin k)) (cross : W → Fin k → Prop),
        IsLiteralSqrtDomConstruction H₁ H₂ part cross ∧
          Nonempty (G ≃g sqrtDomGlue H₁ H₂ part cross) :=
  Iff.rfl

/-- Every repaired construction satisfies the literal Condition `(C)` as a special case. -/
theorem IsSqrtDomConstruction.toLiteral {k : ℕ} {W : Type*} [Fintype W]
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph W} {part : W → Option (Fin k)}
    {cross : W → Fin k → Prop} (h : IsSqrtDomConstruction H₁ H₂ part cross) :
    IsLiteralSqrtDomConstruction H₁ H₂ part cross := by
  rcases h with ⟨hcard, hpart, hnone, hC⟩
  refine ⟨hcard, hpart, hnone, fun I S hSsub hSdom hScard ↦ ?_⟩
  have hdom := (isDominatingSet_sqrtDomH2Sub_iff H₂ part cross I hSsub).mp hSdom
  have hinter : sqrtDomSetNbrInH1 part cross S ∩ I = sqrtDomSetNbrInH1 part cross S :=
    Finset.inter_eq_left.mpr (sqrtDomSetNbrInH1_subset_of_subset part cross hSsub)
  simpa [hinter] using hC I S hdom hScard

/-- Every graph in the repaired family belongs to the literal family. -/
theorem IsSqrtDomFamily.toLiteral {V : Type*} {G : SimpleGraph V}
    (h : IsSqrtDomFamily G) : IsLiteralSqrtDomFamily G := by
  rcases h with ⟨k, W, instW, H₁, H₂, part, cross, hc, hiso⟩
  exact ⟨k, W, instW, H₁, H₂, part, cross, hc.toLiteral, hiso⟩

end Families

end Papers.arxiv_2401_02765
