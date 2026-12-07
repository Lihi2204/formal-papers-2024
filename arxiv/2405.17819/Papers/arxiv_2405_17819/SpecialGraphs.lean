module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17819.Defs

/-!
# Special Graphs `F₁, F₁', F₁'', F₂, F₃` and `C₅` Symmetries

Definitions, decidable adjacency, embedding constructors, and destructors for the special graphs
`F₁`, `F₁'`, `F₁''`, `F₂`, `F₃` (Figure 1) and the rotation/reflection symmetries of `C₅` from
Arnab Char and T. Karthick, *An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs*
(`arXiv:2405.17819`, `P2P3-Gem-27-05-Final.tex`, Figure 1).

## Main declarations

- `cycleFiveRotate`, `cycleFiveReflect`, `cycleFiveEmbeddingOfVertices`.
- `specialF1`, `specialF1Embedding`, `exists_of_specialF1_embedding`.
- `specialF1Prime`, `specialF1PrimeEmbedding`, `exists_of_specialF1Prime_embedding`.
- `specialF1DoublePrime`, `specialF1DoublePrimeEmbedding`,
  `exists_of_specialF1DoublePrime_embedding`.
- `specialF2`, `specialF2Embedding`, `exists_of_specialF2_embedding`.
- `specialF3`, `specialF3Embedding`, `exists_of_specialF3_embedding`.

## Source correspondence

- **Figure 1**: `specialF1`, `specialF1Prime`, `specialF1DoublePrime`,
  `specialF2`, `specialF3`.
- **Section 3 & Section 4**: `cycleFiveRotate`, `cycleFiveReflect`, and embedding/extraction
  helpers.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### Special Graphs `F₁, F₁', F₁'', F₂, F₃` (Figure 1) and `C₅` Symmetries -/

section SpecialGraphs

/-- Rotation automorphism `i ↦ i + k` of `cycleGraph 5`. -/
@[expose] def cycleFiveRotate (k : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.addRight k
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_addRight, cycleGraph_adj]
    simp [add_sub_add_right_eq_sub]

@[simp]
lemma cycleFiveRotate_apply (k i : Fin 5) : cycleFiveRotate k i = i + k := rfl

@[simp]
lemma cycleFiveRotate_symm_apply (k i : Fin 5) : (cycleFiveRotate k).symm i = i - k := by
  simp [cycleFiveRotate, sub_eq_add_neg]

/-- Reflection automorphism `i ↦ -i` of `cycleGraph 5`. -/
@[expose] def cycleFiveReflect : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.neg (Fin 5)
  map_rel_iff' {u v} := by
    simp only [Equiv.neg_apply, cycleGraph_adj]
    rw [neg_sub_neg, neg_sub_neg, or_comm]

@[simp]
lemma cycleFiveReflect_apply (i : Fin 5) : cycleFiveReflect i = -i := rfl

@[simp]
lemma cycleFiveReflect_symm_apply (i : Fin 5) : cycleFiveReflect.symm i = -i := rfl

/-- Construct an induced `C₅` embedding from 5 vertices `v₀, v₁, v₂, v₃, v₄` with cycle edges
`v₀v₁, v₁v₂, v₂v₃, v₃v₄, v₄v₀` and non-edges on the 5 chords. -/
@[expose] def cycleFiveEmbeddingOfVertices {V : Type*} {G : SimpleGraph V}
    (v₀ v₁ v₂ v₃ v₄ : V)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraph 5 ↪g G :=
  let f : Fin 5 → V
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
    | 4 => v₄
  have hf_inj : Injective f := fun i j heq ↦ by
    have h02 : v₀ ≠ v₂ := fun h ↦ hn03 (h ▸ h23)
    have h03 : v₀ ≠ v₃ := fun h ↦ hn02 (h ▸ h23.symm)
    have h13 : v₁ ≠ v₃ := fun h ↦ hn14 (h ▸ h34)
    have h14 : v₁ ≠ v₄ := fun h ↦ hn13 (h ▸ h34.symm)
    have h24 : v₂ ≠ v₄ := fun h ↦ hn02 (h ▸ h40.symm)
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm
          | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm
          | exact h34.ne | exact h34.ne.symm
          | exact h40.ne | exact h40.ne.symm
          | exact h02 | exact h02.symm
          | exact h03 | exact h03.symm
          | exact h13 | exact h13.symm
          | exact h14 | exact h14.symm
          | exact h24 | exact h24.symm)
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {i j} ↦ by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
      have h43 := h34.symm; have h04 := h40.symm
      have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
      have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
      have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
      have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
      have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
      fin_cases i <;> fin_cases j <;>
        (simp only [Embedding.coeFn_mk]; dsimp [f]) <;>
        first
        | exact iff_of_true (by first
            | exact h01 | exact h12 | exact h23 | exact h34 | exact h40
            | exact h10 | exact h21 | exact h32 | exact h43 | exact h04) (by decide)
        | exact iff_of_false (by first
            | exact G.irrefl
            | exact hn02 | exact hn03 | exact hn13 | exact hn14 | exact hn24
            | exact hn20 | exact hn30 | exact hn31 | exact hn41 | exact hn42) (by decide) }

@[simp]
lemma cycleFiveEmbeddingOfVertices_zero {V : Type*} {G : SimpleGraph V}
    (v₀ v₁ v₂ v₃ v₄ : V) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleFiveEmbeddingOfVertices v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 h40
      hn02 hn03 hn13 hn14 hn24 0 = v₀ := rfl

@[simp]
lemma cycleFiveEmbeddingOfVertices_one {V : Type*} {G : SimpleGraph V}
    (v₀ v₁ v₂ v₃ v₄ : V) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleFiveEmbeddingOfVertices v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 h40
      hn02 hn03 hn13 hn14 hn24 1 = v₁ := rfl

@[simp]
lemma cycleFiveEmbeddingOfVertices_two {V : Type*} {G : SimpleGraph V}
    (v₀ v₁ v₂ v₃ v₄ : V) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleFiveEmbeddingOfVertices v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 h40
      hn02 hn03 hn13 hn14 hn24 2 = v₂ := rfl

@[simp]
lemma cycleFiveEmbeddingOfVertices_three {V : Type*} {G : SimpleGraph V}
    (v₀ v₁ v₂ v₃ v₄ : V) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleFiveEmbeddingOfVertices v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 h40
      hn02 hn03 hn13 hn14 hn24 3 = v₃ := rfl

@[simp]
lemma cycleFiveEmbeddingOfVertices_four {V : Type*} {G : SimpleGraph V}
    (v₀ v₁ v₂ v₃ v₄ : V) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleFiveEmbeddingOfVertices v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 h40
      hn02 hn03 hn13 hn14 hn24 4 = v₄ := rfl

/-- The special graph `F₁`: a `C₅` on `inl 0..4` plus one vertex `inr ()` adjacent to
`inl 4`, `inl 0`, and `inl 1` (`Y₁`). -/
@[expose] def specialF1 : SimpleGraph (Fin 5 ⊕ Unit) where
  Adj
    | .inl i, .inl j => (cycleGraph 5).Adj i j
    | .inl i, .inr () => i = 4 ∨ i = 0 ∨ i = 1
    | .inr (), .inl j => j = 4 ∨ j = 0 ∨ j = 1
    | .inr (), .inr () => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · exact (cycleGraph 5).adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | ⟨⟩
    · exact (cycleGraph 5).irrefl h
    · exact h⟩

lemma specialF1_def :
    specialF1 =
      { Adj := fun x y ↦ match x, y with
          | .inl i, .inl j => (cycleGraph 5).Adj i j
          | .inl i, .inr () => i = 4 ∨ i = 0 ∨ i = 1
          | .inr (), .inl j => j = 4 ∨ j = 0 ∨ j = 1
          | .inr (), .inr () => False
        symm := specialF1.symm
        loopless := specialF1.loopless } := rfl

instance instDecidableRelSpecialF1 : DecidableRel specialF1.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph 5).Adj i j))
  | .inl i, .inr () => inferInstanceAs (Decidable (i = 4 ∨ i = 0 ∨ i = 1))
  | .inr (), .inl j => inferInstanceAs (Decidable (j = 4 ∨ j = 0 ∨ j = 1))
  | .inr (), .inr () => isFalse id

@[simp]
lemma specialF1_adj_inl_inl {i j : Fin 5} :
    specialF1.Adj (.inl i) (.inl j) ↔ (cycleGraph 5).Adj i j := Iff.rfl

@[simp]
lemma specialF1_adj_inl_inr {i : Fin 5} :
    specialF1.Adj (.inl i) (.inr ()) ↔ i = 4 ∨ i = 0 ∨ i = 1 := Iff.rfl

@[simp]
lemma specialF1_adj_inr_inl {j : Fin 5} :
    specialF1.Adj (.inr ()) (.inl j) ↔ j = 4 ∨ j = 0 ∨ j = 1 := Iff.rfl

lemma not_specialF1_adj_inr_inr :
    ¬ specialF1.Adj (.inr ()) (.inr ()) := id

/-- Construct `specialF1 ↪g G` from an induced `C₅` and a vertex `y` with neighborhood
`{c 4, c 0, c 1}` on `c`. -/
@[expose] def specialF1Embedding {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (y : V)
    (h4 : G.Adj y (c 4)) (h0 : G.Adj y (c 0)) (h1 : G.Adj y (c 1))
    (hn2 : ¬ G.Adj y (c 2)) (hn3 : ¬ G.Adj y (c 3)) :
    specialF1 ↪g G :=
  let f : Fin 5 ⊕ Unit → V
    | .inl i => c i
    | .inr () => y
  have hf_inj : Injective f := by
    have hnot : ∀ i : Fin 5, y ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact h0.ne hi
      · exact h1.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ h0)) (by decide)
      · exact absurd (c.map_adj_iff.mp (hi ▸ h0)) (by decide)
      · exact h4.ne hi
    rintro (i | ⟨⟩) (j | ⟨⟩) heq
    · exact congrArg Sum.inl (c.injective heq)
    · exact absurd heq.symm (hnot i)
    · exact absurd heq (hnot j)
    · rfl
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {x y'} ↦ by
      have h4' := h4.symm; have h0' := h0.symm; have h1' := h1.symm
      have hn2' : ¬ G.Adj (c 2) y := fun h ↦ hn2 h.symm
      have hn3' : ¬ G.Adj (c 3) y := fun h ↦ hn3 h.symm
      rcases x with i | u <;> rcases y' with j | v
      · simp [f, c.map_rel_iff]
      · cases v; fin_cases i <;> simp [f, h4', h0', h1', hn2', hn3']
      · cases u; fin_cases j <;> simp [f, h4, h0, h1, hn2, hn3]
      · cases u; cases v; simp [f] }

@[simp]
lemma specialF1Embedding_inl {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (y : V) (h4 : G.Adj y (c 4)) (h0 : G.Adj y (c 0))
    (h1 : G.Adj y (c 1)) (hn2 : ¬ G.Adj y (c 2)) (hn3 : ¬ G.Adj y (c 3)) (i : Fin 5) :
    specialF1Embedding c y h4 h0 h1 hn2 hn3 (.inl i) = c i := rfl

@[simp]
lemma specialF1Embedding_inr {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (y : V) (h4 : G.Adj y (c 4)) (h0 : G.Adj y (c 0))
    (h1 : G.Adj y (c 1)) (hn2 : ¬ G.Adj y (c 2)) (hn3 : ¬ G.Adj y (c 3)) :
    specialF1Embedding c y h4 h0 h1 hn2 hn3 (.inr ()) = y := rfl

/-- Extract an induced `C₅` and the `Y₁`-vertex from an embedding `specialF1 ↪g G`. -/
lemma exists_of_specialF1_embedding {V : Type*} {G : SimpleGraph V} (e : specialF1 ↪g G) :
    ∃ (c : cycleGraph 5 ↪g G) (y : V),
      (∀ i : Fin 5, y ≠ c i) ∧
      G.Adj y (c 4) ∧ G.Adj y (c 0) ∧ G.Adj y (c 1) ∧
      ¬ G.Adj y (c 2) ∧ ¬ G.Adj y (c 3) := by
  let c : cycleGraph 5 ↪g G :=
    e.comp ⟨⟨Sum.inl, Sum.inl_injective⟩, specialF1_adj_inl_inl⟩
  refine ⟨c, e (.inr ()), fun i h ↦ Sum.inr_ne_inl (e.injective h), ?_, ?_, ?_, ?_, ?_⟩
  · exact e.map_adj_iff.mpr (by decide)
  · exact e.map_adj_iff.mpr (by decide)
  · exact e.map_adj_iff.mpr (by decide)
  · exact mt e.map_adj_iff.mp (by decide)
  · exact mt e.map_adj_iff.mp (by decide)

/-- The special graph `F₁'`: `C₅` on `inl 0..4`, `inr 0` adjacent to `{4, 0, 1}` (`Y₁`),
`inr 1` adjacent to `{0, 1, 2}` (`Y₂`), and `inr 0` adjacent to `inr 1`. -/
@[expose] def specialF1Prime : SimpleGraph (Fin 5 ⊕ Fin 2) where
  Adj
    | .inl i, .inl j => (cycleGraph 5).Adj i j
    | .inl i, .inr a => if a = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 0 ∨ i = 1 ∨ i = 2
    | .inr a, .inl j => if a = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 0 ∨ j = 1 ∨ j = 2
    | .inr a, .inr b => a ≠ b
  symm := ⟨fun x y h ↦ by
    rcases x with i | a <;> rcases y with j | b
    · exact (cycleGraph 5).adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | a
    · exact (cycleGraph 5).irrefl h
    · exact h rfl⟩

lemma specialF1Prime_def :
    specialF1Prime =
      { Adj := fun x y ↦ match x, y with
          | .inl i, .inl j => (cycleGraph 5).Adj i j
          | .inl i, .inr a => if a = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 0 ∨ i = 1 ∨ i = 2
          | .inr a, .inl j => if a = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 0 ∨ j = 1 ∨ j = 2
          | .inr a, .inr b => a ≠ b
        symm := specialF1Prime.symm
        loopless := specialF1Prime.loopless } := rfl

instance instDecidableRelSpecialF1Prime : DecidableRel specialF1Prime.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph 5).Adj i j))
  | .inl i, .inr a =>
    inferInstanceAs (Decidable (if a = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 0 ∨ i = 1 ∨ i = 2))
  | .inr a, .inl j =>
    inferInstanceAs (Decidable (if a = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 0 ∨ j = 1 ∨ j = 2))
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))

@[simp]
lemma specialF1Prime_adj_inl_inl {i j : Fin 5} :
    specialF1Prime.Adj (.inl i) (.inl j) ↔ (cycleGraph 5).Adj i j := Iff.rfl

@[simp]
lemma specialF1Prime_adj_inl_inr_zero {i : Fin 5} :
    specialF1Prime.Adj (.inl i) (.inr 0) ↔ i = 4 ∨ i = 0 ∨ i = 1 := by
  change (if (0 : Fin 2) = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 0 ∨ i = 1 ∨ i = 2) ↔ _
  simp

@[simp]
lemma specialF1Prime_adj_inr_zero_inl {j : Fin 5} :
    specialF1Prime.Adj (.inr 0) (.inl j) ↔ j = 4 ∨ j = 0 ∨ j = 1 := by
  change (if (0 : Fin 2) = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 0 ∨ j = 1 ∨ j = 2) ↔ _
  simp

@[simp]
lemma specialF1Prime_adj_inl_inr_one {i : Fin 5} :
    specialF1Prime.Adj (.inl i) (.inr 1) ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  change (if (1 : Fin 2) = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 0 ∨ i = 1 ∨ i = 2) ↔ _
  simp

@[simp]
lemma specialF1Prime_adj_inr_one_inl {j : Fin 5} :
    specialF1Prime.Adj (.inr 1) (.inl j) ↔ j = 0 ∨ j = 1 ∨ j = 2 := by
  change (if (1 : Fin 2) = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 0 ∨ j = 1 ∨ j = 2) ↔ _
  simp

@[simp]
lemma specialF1Prime_adj_inr_inr {a b : Fin 2} :
    specialF1Prime.Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

/-- Construct `specialF1Prime ↪g G` from an induced `C₅`, a `Y₁`-vertex `y₁`, and an adjacent
`Y₂`-vertex `y₂`. -/
@[expose] def specialF1PrimeEmbedding {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (y₁ y₂ : V)
    (hy₁₄ : G.Adj y₁ (c 4)) (hy₁₀ : G.Adj y₁ (c 0)) (hy₁₁ : G.Adj y₁ (c 1))
    (hny₁₂ : ¬ G.Adj y₁ (c 2)) (hny₁₃ : ¬ G.Adj y₁ (c 3))
    (hy₂₀ : G.Adj y₂ (c 0)) (hy₂₁ : G.Adj y₂ (c 1)) (hy₂₂ : G.Adj y₂ (c 2))
    (hny₂₃ : ¬ G.Adj y₂ (c 3)) (hny₂₄ : ¬ G.Adj y₂ (c 4))
    (hy₁₂ : G.Adj y₁ y₂) :
    specialF1Prime ↪g G :=
  let f : Fin 5 ⊕ Fin 2 → V
    | .inl i => c i
    | .inr 0 => y₁
    | .inr 1 => y₂
  have hf_inj : Injective f := by
    have hnot₁ : ∀ i : Fin 5, y₁ ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact hy₁₀.ne hi
      · exact hy₁₁.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₁₀)) (by decide)
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₁₀)) (by decide)
      · exact hy₁₄.ne hi
    have hnot₂ : ∀ i : Fin 5, y₂ ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact hy₂₀.ne hi
      · exact hy₂₁.ne hi
      · exact hy₂₂.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₂₀)) (by decide)
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₂₁)) (by decide)
    rintro (i | a) (j | b) heq
    · exact congrArg Sum.inl (c.injective heq)
    · fin_cases b
      · exact absurd heq.symm (hnot₁ i)
      · exact absurd heq.symm (hnot₂ i)
    · fin_cases a
      · exact absurd heq (hnot₁ j)
      · exact absurd heq (hnot₂ j)
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd heq hy₁₂.ne
      · exact absurd heq hy₁₂.ne.symm
      · rfl
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {x y} ↦ by
      have h14' := hy₁₄.symm; have h10' := hy₁₀.symm; have h11' := hy₁₁.symm
      have hn12' : ¬ G.Adj (c 2) y₁ := fun h ↦ hny₁₂ h.symm
      have hn13' : ¬ G.Adj (c 3) y₁ := fun h ↦ hny₁₃ h.symm
      have h20' := hy₂₀.symm; have h21' := hy₂₁.symm; have h22' := hy₂₂.symm
      have hn23' : ¬ G.Adj (c 3) y₂ := fun h ↦ hny₂₃ h.symm
      have hn24' : ¬ G.Adj (c 4) y₂ := fun h ↦ hny₂₄ h.symm
      rcases x with i | a <;> rcases y with j | b
      · simp [f, c.map_rel_iff]
      · fin_cases b <;> fin_cases i <;>
          simp [f, h14', h10', h11', hn12', hn13', h20', h21', h22', hn23', hn24']
      · fin_cases a <;> fin_cases j <;>
          simp [f, hy₁₄, hy₁₀, hy₁₁, hny₁₂, hny₁₃, hy₂₀, hy₂₁, hy₂₂, hny₂₃, hny₂₄]
      · fin_cases a <;> fin_cases b <;> simp [f, hy₁₂, hy₁₂.symm] }

/-- Extract an induced `C₅`, `y₁ ∈ Y₁`, and `y₂ ∈ Y₂` with `G.Adj y₁ y₂` from
`specialF1Prime ↪g G`. -/
lemma exists_of_specialF1Prime_embedding {V : Type*} {G : SimpleGraph V}
    (e : specialF1Prime ↪g G) :
    ∃ (c : cycleGraph 5 ↪g G) (y₁ y₂ : V),
      (∀ i : Fin 5, y₁ ≠ c i) ∧ (∀ i : Fin 5, y₂ ≠ c i) ∧ y₁ ≠ y₂ ∧
      G.Adj y₁ (c 4) ∧ G.Adj y₁ (c 0) ∧ G.Adj y₁ (c 1) ∧
      ¬ G.Adj y₁ (c 2) ∧ ¬ G.Adj y₁ (c 3) ∧
      G.Adj y₂ (c 0) ∧ G.Adj y₂ (c 1) ∧ G.Adj y₂ (c 2) ∧
      ¬ G.Adj y₂ (c 3) ∧ ¬ G.Adj y₂ (c 4) ∧ G.Adj y₁ y₂ := by
  let c : cycleGraph 5 ↪g G :=
    e.comp ⟨⟨Sum.inl, Sum.inl_injective⟩, specialF1Prime_adj_inl_inl⟩
  refine ⟨c, e (.inr 0), e (.inr 1),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun h ↦ by have := e.injective h; contradiction,
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide), mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide), mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide)⟩

/-- The special graph `F₁''`: `C₅` on `inl 0..4`, `inr 0` adjacent to `{4, 0, 1}` (`Y₁`),
`inr 1` adjacent to `{1, 2, 3}` (`Y₃`), and `inr 0` NOT adjacent to `inr 1`. -/
@[expose] def specialF1DoublePrime : SimpleGraph (Fin 5 ⊕ Fin 2) where
  Adj
    | .inl i, .inl j => (cycleGraph 5).Adj i j
    | .inl i, .inr a => if a = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 1 ∨ i = 2 ∨ i = 3
    | .inr a, .inl j => if a = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 1 ∨ j = 2 ∨ j = 3
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | a <;> rcases y with j | b
    · exact (cycleGraph 5).adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | _
    · exact (cycleGraph 5).irrefl h
    · exact h⟩

lemma specialF1DoublePrime_def :
    specialF1DoublePrime =
      { Adj := fun x y ↦ match x, y with
          | .inl i, .inl j => (cycleGraph 5).Adj i j
          | .inl i, .inr a => if a = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 1 ∨ i = 2 ∨ i = 3
          | .inr a, .inl j => if a = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 1 ∨ j = 2 ∨ j = 3
          | .inr _, .inr _ => False
        symm := specialF1DoublePrime.symm
        loopless := specialF1DoublePrime.loopless } := rfl

instance instDecidableRelSpecialF1DoublePrime : DecidableRel specialF1DoublePrime.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph 5).Adj i j))
  | .inl i, .inr a =>
    inferInstanceAs (Decidable (if a = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 1 ∨ i = 2 ∨ i = 3))
  | .inr a, .inl j =>
    inferInstanceAs (Decidable (if a = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 1 ∨ j = 2 ∨ j = 3))
  | .inr _, .inr _ => isFalse id

@[simp]
lemma specialF1DoublePrime_adj_inl_inl {i j : Fin 5} :
    specialF1DoublePrime.Adj (.inl i) (.inl j) ↔ (cycleGraph 5).Adj i j := Iff.rfl

@[simp]
lemma specialF1DoublePrime_adj_inl_inr_zero {i : Fin 5} :
    specialF1DoublePrime.Adj (.inl i) (.inr 0) ↔ i = 4 ∨ i = 0 ∨ i = 1 := by
  change (if (0 : Fin 2) = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 1 ∨ i = 2 ∨ i = 3) ↔ _
  simp

@[simp]
lemma specialF1DoublePrime_adj_inr_zero_inl {j : Fin 5} :
    specialF1DoublePrime.Adj (.inr 0) (.inl j) ↔ j = 4 ∨ j = 0 ∨ j = 1 := by
  change (if (0 : Fin 2) = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 1 ∨ j = 2 ∨ j = 3) ↔ _
  simp

@[simp]
lemma specialF1DoublePrime_adj_inl_inr_one {i : Fin 5} :
    specialF1DoublePrime.Adj (.inl i) (.inr 1) ↔ i = 1 ∨ i = 2 ∨ i = 3 := by
  change (if (1 : Fin 2) = 0 then i = 4 ∨ i = 0 ∨ i = 1 else i = 1 ∨ i = 2 ∨ i = 3) ↔ _
  simp

@[simp]
lemma specialF1DoublePrime_adj_inr_one_inl {j : Fin 5} :
    specialF1DoublePrime.Adj (.inr 1) (.inl j) ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
  change (if (1 : Fin 2) = 0 then j = 4 ∨ j = 0 ∨ j = 1 else j = 1 ∨ j = 2 ∨ j = 3) ↔ _
  simp

@[simp]
lemma not_specialF1DoublePrime_adj_inr_inr (a b : Fin 2) :
    ¬ specialF1DoublePrime.Adj (.inr a) (.inr b) := id

/-- Construct `specialF1DoublePrime ↪g G` from an induced `C₅`, a `Y₁`-vertex `y₁`, and a
nonadjacent `Y₃`-vertex `y₃`. -/
@[expose] def specialF1DoublePrimeEmbedding {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (y₁ y₃ : V)
    (hy₁₄ : G.Adj y₁ (c 4)) (hy₁₀ : G.Adj y₁ (c 0)) (hy₁₁ : G.Adj y₁ (c 1))
    (hny₁₂ : ¬ G.Adj y₁ (c 2)) (hny₁₃ : ¬ G.Adj y₁ (c 3))
    (hny₃₀ : ¬ G.Adj y₃ (c 0)) (hy₃₁ : G.Adj y₃ (c 1)) (hy₃₂ : G.Adj y₃ (c 2))
    (hy₃₃ : G.Adj y₃ (c 3)) (hny₃₄ : ¬ G.Adj y₃ (c 4))
    (hny₁₃' : ¬ G.Adj y₁ y₃) :
    specialF1DoublePrime ↪g G :=
  let f : Fin 5 ⊕ Fin 2 → V
    | .inl i => c i
    | .inr 0 => y₁
    | .inr 1 => y₃
  have hf_inj : Injective f := by
    have hnot₁ : ∀ i : Fin 5, y₁ ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact hy₁₀.ne hi
      · exact hy₁₁.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₁₀)) (by decide)
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₁₀)) (by decide)
      · exact hy₁₄.ne hi
    have hnot₃ : ∀ i : Fin 5, y₃ ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₃₂)) (by decide)
      · exact hy₃₁.ne hi
      · exact hy₃₂.ne hi
      · exact hy₃₃.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hy₃₁)) (by decide)
    have h13 : y₁ ≠ y₃ := fun h ↦ hny₃₀ (h ▸ hy₁₀)
    rintro (i | a) (j | b) heq
    · exact congrArg Sum.inl (c.injective heq)
    · fin_cases b
      · exact absurd heq.symm (hnot₁ i)
      · exact absurd heq.symm (hnot₃ i)
    · fin_cases a
      · exact absurd heq (hnot₁ j)
      · exact absurd heq (hnot₃ j)
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd heq h13
      · exact absurd heq h13.symm
      · rfl
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {x y} ↦ by
      have h14' := hy₁₄.symm; have h10' := hy₁₀.symm; have h11' := hy₁₁.symm
      have hn12' : ¬ G.Adj (c 2) y₁ := fun h ↦ hny₁₂ h.symm
      have hn13' : ¬ G.Adj (c 3) y₁ := fun h ↦ hny₁₃ h.symm
      have hn30' : ¬ G.Adj (c 0) y₃ := fun h ↦ hny₃₀ h.symm
      have h31' := hy₃₁.symm; have h32' := hy₃₂.symm; have h33' := hy₃₃.symm
      have hn34' : ¬ G.Adj (c 4) y₃ := fun h ↦ hny₃₄ h.symm
      have hn31'' : ¬ G.Adj y₃ y₁ := fun h ↦ hny₁₃' h.symm
      rcases x with i | a <;> rcases y with j | b
      · simp [f, c.map_rel_iff]
      · fin_cases b <;> fin_cases i <;>
          simp [f, h14', h10', h11', hn12', hn13', hn30', h31', h32', h33', hn34']
      · fin_cases a <;> fin_cases j <;>
          simp [f, hy₁₄, hy₁₀, hy₁₁, hny₁₂, hny₁₃, hny₃₀, hy₃₁, hy₃₂, hy₃₃, hny₃₄]
      · fin_cases a <;> fin_cases b <;> simp [f, hny₁₃', hn31''] }

/-- Extract an induced `C₅`, `y₁ ∈ Y₁`, and `y₃ ∈ Y₃` with `¬ G.Adj y₁ y₃` from
`specialF1DoublePrime ↪g G`. -/
lemma exists_of_specialF1DoublePrime_embedding {V : Type*} {G : SimpleGraph V}
    (e : specialF1DoublePrime ↪g G) :
    ∃ (c : cycleGraph 5 ↪g G) (y₁ y₃ : V),
      (∀ i : Fin 5, y₁ ≠ c i) ∧ (∀ i : Fin 5, y₃ ≠ c i) ∧ y₁ ≠ y₃ ∧
      G.Adj y₁ (c 4) ∧ G.Adj y₁ (c 0) ∧ G.Adj y₁ (c 1) ∧
      ¬ G.Adj y₁ (c 2) ∧ ¬ G.Adj y₁ (c 3) ∧
      ¬ G.Adj y₃ (c 0) ∧ G.Adj y₃ (c 1) ∧ G.Adj y₃ (c 2) ∧
      G.Adj y₃ (c 3) ∧ ¬ G.Adj y₃ (c 4) ∧ ¬ G.Adj y₁ y₃ := by
  let c : cycleGraph 5 ↪g G :=
    e.comp ⟨⟨Sum.inl, Sum.inl_injective⟩, specialF1DoublePrime_adj_inl_inl⟩
  refine ⟨c, e (.inr 0), e (.inr 1),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun h ↦ by have := e.injective h; contradiction,
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide), mt e.map_adj_iff.mp (by decide),
    mt e.map_adj_iff.mp (by decide), e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    e.map_adj_iff.mpr (by decide), mt e.map_adj_iff.mp (by decide),
    mt e.map_adj_iff.mp (by decide)⟩

/-- The special graph `F₂`: `C₅` on `inl 0..4`, two adjacent vertices `inr 0, inr 1` both
adjacent to `{3, 0, 2}` (`Z₁`). -/
@[expose] def specialF2 : SimpleGraph (Fin 5 ⊕ Fin 2) where
  Adj
    | .inl i, .inl j => (cycleGraph 5).Adj i j
    | .inl i, .inr _ => i = 3 ∨ i = 0 ∨ i = 2
    | .inr _, .inl j => j = 3 ∨ j = 0 ∨ j = 2
    | .inr a, .inr b => a ≠ b
  symm := ⟨fun x y h ↦ by
    rcases x with i | _ <;> rcases y with j | _
    · exact (cycleGraph 5).adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | _
    · exact (cycleGraph 5).irrefl h
    · exact h rfl⟩

lemma specialF2_def :
    specialF2 =
      { Adj := fun x y ↦ match x, y with
          | .inl i, .inl j => (cycleGraph 5).Adj i j
          | .inl i, .inr _ => i = 3 ∨ i = 0 ∨ i = 2
          | .inr _, .inl j => j = 3 ∨ j = 0 ∨ j = 2
          | .inr a, .inr b => a ≠ b
        symm := specialF2.symm
        loopless := specialF2.loopless } := rfl

instance instDecidableRelSpecialF2 : DecidableRel specialF2.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph 5).Adj i j))
  | .inl i, .inr _ => inferInstanceAs (Decidable (i = 3 ∨ i = 0 ∨ i = 2))
  | .inr _, .inl j => inferInstanceAs (Decidable (j = 3 ∨ j = 0 ∨ j = 2))
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))

@[simp]
lemma specialF2_adj_inl_inl {i j : Fin 5} :
    specialF2.Adj (.inl i) (.inl j) ↔ (cycleGraph 5).Adj i j := Iff.rfl

@[simp]
lemma specialF2_adj_inl_inr {i : Fin 5} {a : Fin 2} :
    specialF2.Adj (.inl i) (.inr a) ↔ i = 3 ∨ i = 0 ∨ i = 2 := Iff.rfl

@[simp]
lemma specialF2_adj_inr_inl {a : Fin 2} {j : Fin 5} :
    specialF2.Adj (.inr a) (.inl j) ↔ j = 3 ∨ j = 0 ∨ j = 2 := Iff.rfl

@[simp]
lemma specialF2_adj_inr_inr {a b : Fin 2} :
    specialF2.Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

/-- Construct `specialF2 ↪g G` from an induced `C₅` and two adjacent `Z₁`-vertices `z₁, z₂`. -/
@[expose] def specialF2Embedding {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (z₁ z₂ : V)
    (hz₁₀ : G.Adj z₁ (c 0)) (hnz₁₁ : ¬ G.Adj z₁ (c 1)) (hz₁₂ : G.Adj z₁ (c 2))
    (hz₁₃ : G.Adj z₁ (c 3)) (hnz₁₄ : ¬ G.Adj z₁ (c 4))
    (hz₂₀ : G.Adj z₂ (c 0)) (hnz₂₁ : ¬ G.Adj z₂ (c 1)) (hz₂₂ : G.Adj z₂ (c 2))
    (hz₂₃ : G.Adj z₂ (c 3)) (hnz₂₄ : ¬ G.Adj z₂ (c 4))
    (hz₁₂' : G.Adj z₁ z₂) :
    specialF2 ↪g G :=
  let f : Fin 5 ⊕ Fin 2 → V
    | .inl i => c i
    | .inr 0 => z₁
    | .inr 1 => z₂
  have hf_inj : Injective f := by
    have hnot : ∀ z, G.Adj z (c 0) → ¬ G.Adj z (c 1) → G.Adj z (c 2) →
        G.Adj z (c 3) → ¬ G.Adj z (c 4) → ∀ i : Fin 5, z ≠ c i :=
      fun z hz0 _ hz2 hz3 _ i hi ↦ by
        fin_cases i
        · exact hz0.ne hi
        · exact absurd (c.map_adj_iff.mp (hi ▸ hz3)) (by decide)
        · exact hz2.ne hi
        · exact hz3.ne hi
        · exact absurd (c.map_adj_iff.mp (hi ▸ hz2)) (by decide)
    have hnot₁ := hnot z₁ hz₁₀ hnz₁₁ hz₁₂ hz₁₃ hnz₁₄
    have hnot₂ := hnot z₂ hz₂₀ hnz₂₁ hz₂₂ hz₂₃ hnz₂₄
    rintro (i | a) (j | b) heq
    · exact congrArg Sum.inl (c.injective heq)
    · fin_cases b
      · exact absurd heq.symm (hnot₁ i)
      · exact absurd heq.symm (hnot₂ i)
    · fin_cases a
      · exact absurd heq (hnot₁ j)
      · exact absurd heq (hnot₂ j)
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd heq hz₁₂'.ne
      · exact absurd heq hz₁₂'.ne.symm
      · rfl
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {x y} ↦ by
      have h10' := hz₁₀.symm; have hn11' : ¬ G.Adj (c 1) z₁ := fun h ↦ hnz₁₁ h.symm
      have h12' := hz₁₂.symm; have h13' := hz₁₃.symm
      have hn14' : ¬ G.Adj (c 4) z₁ := fun h ↦ hnz₁₄ h.symm
      have h20' := hz₂₀.symm; have hn21' : ¬ G.Adj (c 1) z₂ := fun h ↦ hnz₂₁ h.symm
      have h22' := hz₂₂.symm; have h23' := hz₂₃.symm
      have hn24' : ¬ G.Adj (c 4) z₂ := fun h ↦ hnz₂₄ h.symm
      rcases x with i | a <;> rcases y with j | b
      · simp [f, c.map_rel_iff]
      · fin_cases b <;> fin_cases i <;>
          simp [f, h10', hn11', h12', h13', hn14', h20', hn21', h22', h23', hn24']
      · fin_cases a <;> fin_cases j <;>
          simp [f, hz₁₀, hnz₁₁, hz₁₂, hz₁₃, hnz₁₄, hz₂₀, hnz₂₁, hz₂₂, hz₂₃, hnz₂₄]
      · fin_cases a <;> fin_cases b <;> simp [f, hz₁₂', hz₁₂'.symm] }

/-- Extract an induced `C₅` and adjacent `z₁, z₂ ∈ Z₁` from `specialF2 ↪g G`. -/
lemma exists_of_specialF2_embedding {V : Type*} {G : SimpleGraph V} (e : specialF2 ↪g G) :
    ∃ (c : cycleGraph 5 ↪g G) (z₁ z₂ : V),
      (∀ i : Fin 5, z₁ ≠ c i) ∧ (∀ i : Fin 5, z₂ ≠ c i) ∧ z₁ ≠ z₂ ∧
      G.Adj z₁ (c 0) ∧ ¬ G.Adj z₁ (c 1) ∧ G.Adj z₁ (c 2) ∧ G.Adj z₁ (c 3) ∧
      ¬ G.Adj z₁ (c 4) ∧
      G.Adj z₂ (c 0) ∧ ¬ G.Adj z₂ (c 1) ∧ G.Adj z₂ (c 2) ∧ G.Adj z₂ (c 3) ∧
      ¬ G.Adj z₂ (c 4) ∧ G.Adj z₁ z₂ := by
  let c : cycleGraph 5 ↪g G :=
    e.comp ⟨⟨Sum.inl, Sum.inl_injective⟩, specialF2_adj_inl_inl⟩
  refine ⟨c, e (.inr 0), e (.inr 1),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun h ↦ by have := e.injective h; contradiction,
    e.map_adj_iff.mpr (by decide), mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide), mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide), e.map_adj_iff.mpr (by decide)⟩

/-- The special graph `F₃`: `C₅` on `inl 0..4`, `inr 0` adjacent to `{3, 0, 2}` (`Z₁`),
`inr 1` adjacent to `{2, 3}` (`B₃`), and `inr 0` adjacent to `inr 1`. -/
@[expose] def specialF3 : SimpleGraph (Fin 5 ⊕ Fin 2) where
  Adj
    | .inl i, .inl j => (cycleGraph 5).Adj i j
    | .inl i, .inr a => if a = 0 then i = 3 ∨ i = 0 ∨ i = 2 else i = 2 ∨ i = 3
    | .inr a, .inl j => if a = 0 then j = 3 ∨ j = 0 ∨ j = 2 else j = 2 ∨ j = 3
    | .inr a, .inr b => a ≠ b
  symm := ⟨fun x y h ↦ by
    rcases x with i | a <;> rcases y with j | b
    · exact (cycleGraph 5).adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | _
    · exact (cycleGraph 5).irrefl h
    · exact h rfl⟩

lemma specialF3_def :
    specialF3 =
      { Adj := fun x y ↦ match x, y with
          | .inl i, .inl j => (cycleGraph 5).Adj i j
          | .inl i, .inr a => if a = 0 then i = 3 ∨ i = 0 ∨ i = 2 else i = 2 ∨ i = 3
          | .inr a, .inl j => if a = 0 then j = 3 ∨ j = 0 ∨ j = 2 else j = 2 ∨ j = 3
          | .inr a, .inr b => a ≠ b
        symm := specialF3.symm
        loopless := specialF3.loopless } := rfl

instance instDecidableRelSpecialF3 : DecidableRel specialF3.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph 5).Adj i j))
  | .inl i, .inr a =>
    inferInstanceAs (Decidable (if a = 0 then i = 3 ∨ i = 0 ∨ i = 2 else i = 2 ∨ i = 3))
  | .inr a, .inl j =>
    inferInstanceAs (Decidable (if a = 0 then j = 3 ∨ j = 0 ∨ j = 2 else j = 2 ∨ j = 3))
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))

@[simp]
lemma specialF3_adj_inl_inl {i j : Fin 5} :
    specialF3.Adj (.inl i) (.inl j) ↔ (cycleGraph 5).Adj i j := Iff.rfl

@[simp]
lemma specialF3_adj_inl_inr_zero {i : Fin 5} :
    specialF3.Adj (.inl i) (.inr 0) ↔ i = 3 ∨ i = 0 ∨ i = 2 := by
  change (if (0 : Fin 2) = 0 then i = 3 ∨ i = 0 ∨ i = 2 else i = 2 ∨ i = 3) ↔ _
  simp

@[simp]
lemma specialF3_adj_inr_zero_inl {j : Fin 5} :
    specialF3.Adj (.inr 0) (.inl j) ↔ j = 3 ∨ j = 0 ∨ j = 2 := by
  change (if (0 : Fin 2) = 0 then j = 3 ∨ j = 0 ∨ j = 2 else j = 2 ∨ j = 3) ↔ _
  simp

@[simp]
lemma specialF3_adj_inl_inr_one {i : Fin 5} :
    specialF3.Adj (.inl i) (.inr 1) ↔ i = 2 ∨ i = 3 := by
  change (if (1 : Fin 2) = 0 then i = 3 ∨ i = 0 ∨ i = 2 else i = 2 ∨ i = 3) ↔ _
  simp

@[simp]
lemma specialF3_adj_inr_one_inl {j : Fin 5} :
    specialF3.Adj (.inr 1) (.inl j) ↔ j = 2 ∨ j = 3 := by
  change (if (1 : Fin 2) = 0 then j = 3 ∨ j = 0 ∨ j = 2 else j = 2 ∨ j = 3) ↔ _
  simp

@[simp]
lemma specialF3_adj_inr_inr {a b : Fin 2} :
    specialF3.Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

/-- Construct `specialF3 ↪g G` from an induced `C₅`, a `Z₁`-vertex `z`, and an adjacent
`B₃`-vertex `b`. -/
@[expose] def specialF3Embedding {V : Type*} {G : SimpleGraph V}
    (c : cycleGraph 5 ↪g G) (z b : V)
    (hz₀ : G.Adj z (c 0)) (hnz₁ : ¬ G.Adj z (c 1)) (hz₂ : G.Adj z (c 2))
    (hz₃ : G.Adj z (c 3)) (hnz₄ : ¬ G.Adj z (c 4))
    (hnb₀ : ¬ G.Adj b (c 0)) (hnb₁ : ¬ G.Adj b (c 1)) (hb₂ : G.Adj b (c 2))
    (hb₃ : G.Adj b (c 3)) (hnb₄ : ¬ G.Adj b (c 4))
    (hzb : G.Adj z b) :
    specialF3 ↪g G :=
  let f : Fin 5 ⊕ Fin 2 → V
    | .inl i => c i
    | .inr 0 => z
    | .inr 1 => b
  have hf_inj : Injective f := by
    have hnotz : ∀ i : Fin 5, z ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact hz₀.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hz₃)) (by decide)
      · exact hz₂.ne hi
      · exact hz₃.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hz₂)) (by decide)
    have hnotb : ∀ i : Fin 5, b ≠ c i := fun i hi ↦ by
      fin_cases i
      · exact absurd (c.map_adj_iff.mp (hi ▸ hb₂)) (by decide)
      · exact absurd (c.map_adj_iff.mp (hi ▸ hb₃)) (by decide)
      · exact hb₂.ne hi
      · exact hb₃.ne hi
      · exact absurd (c.map_adj_iff.mp (hi ▸ hb₂)) (by decide)
    rintro (i | u) (j | v) heq
    · exact congrArg Sum.inl (c.injective heq)
    · fin_cases v
      · exact absurd heq.symm (hnotz i)
      · exact absurd heq.symm (hnotb i)
    · fin_cases u
      · exact absurd heq (hnotz j)
      · exact absurd heq (hnotb j)
    · fin_cases u <;> fin_cases v
      · rfl
      · exact absurd heq hzb.ne
      · exact absurd heq hzb.ne.symm
      · rfl
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {x y} ↦ by
      have hz₀' := hz₀.symm; have hnz₁' : ¬ G.Adj (c 1) z := fun h ↦ hnz₁ h.symm
      have hz₂' := hz₂.symm; have hz₃' := hz₃.symm
      have hnz₄' : ¬ G.Adj (c 4) z := fun h ↦ hnz₄ h.symm
      have hnb₀' : ¬ G.Adj (c 0) b := fun h ↦ hnb₀ h.symm
      have hnb₁' : ¬ G.Adj (c 1) b := fun h ↦ hnb₁ h.symm
      have hb₂' := hb₂.symm; have hb₃' := hb₃.symm
      have hnb₄' : ¬ G.Adj (c 4) b := fun h ↦ hnb₄ h.symm
      rcases x with i | u <;> rcases y with j | v
      · simp [f, c.map_rel_iff]
      · fin_cases v <;> fin_cases i <;>
          simp [f, hz₀', hnz₁', hz₂', hz₃', hnz₄', hnb₀', hnb₁', hb₂', hb₃', hnb₄']
      · fin_cases u <;> fin_cases j <;>
          simp [f, hz₀, hnz₁, hz₂, hz₃, hnz₄, hnb₀, hnb₁, hb₂, hb₃, hnb₄]
      · fin_cases u <;> fin_cases v <;> simp [f, hzb, hzb.symm] }

/-- Extract an induced `C₅`, `z ∈ Z₁`, and `b ∈ B₃` with `G.Adj z b` from `specialF3 ↪g G`. -/
lemma exists_of_specialF3_embedding {V : Type*} {G : SimpleGraph V} (e : specialF3 ↪g G) :
    ∃ (c : cycleGraph 5 ↪g G) (z b : V),
      (∀ i : Fin 5, z ≠ c i) ∧ (∀ i : Fin 5, b ≠ c i) ∧ z ≠ b ∧
      G.Adj z (c 0) ∧ ¬ G.Adj z (c 1) ∧ G.Adj z (c 2) ∧ G.Adj z (c 3) ∧ ¬ G.Adj z (c 4) ∧
      ¬ G.Adj b (c 0) ∧ ¬ G.Adj b (c 1) ∧ G.Adj b (c 2) ∧ G.Adj b (c 3) ∧ ¬ G.Adj b (c 4) ∧
      G.Adj z b := by
  let c : cycleGraph 5 ↪g G :=
    e.comp ⟨⟨Sum.inl, Sum.inl_injective⟩, specialF3_adj_inl_inl⟩
  refine ⟨c, e (.inr 0), e (.inr 1),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun i h ↦ Sum.inr_ne_inl (e.injective h),
    fun h ↦ by have := e.injective h; contradiction,
    e.map_adj_iff.mpr (by decide), mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide),
    mt e.map_adj_iff.mp (by decide), mt e.map_adj_iff.mp (by decide),
    e.map_adj_iff.mpr (by decide), e.map_adj_iff.mpr (by decide),
    mt e.map_adj_iff.mp (by decide), e.map_adj_iff.mpr (by decide)⟩

end SpecialGraphs

end Papers.arxiv_2405_17819
