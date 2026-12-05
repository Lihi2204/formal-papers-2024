module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Forbidden paths and
   cycles in the undirected underlying graph of a 2-quasi best match graph", arXiv:2408.09997v1,
   https://arxiv.org/abs/2408.09997v1, DOI: https://doi.org/10.13140/RG.2.2.17623.69282. Original
   paper copyright (c) 2022 Annachiara Korchmaros (arXiv posting 2024), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2408_09997.Defs

import Mathlib.Tactic.FinCases

/-!
# Forbidden Subdigraphs of Types `(F₁)`, `(F₂)`, and `(F₃)`

Forbidden induced subdigraphs of types `(F₁)`, `(F₂)`, and `(F₃)` from Sections 1 and 2 of
Annachiara Korchmaros, *Forbidden paths and cycles in the undirected underlying graph of a 2-quasi
best match graph* (`arXiv:2408.09997v1`), together with the Schaller–Stadler–Hellmuth
characterization of `2-qBMG`s under standard Lean axioms:

1. **Minimal required-edge representatives**: `typeF1Digraph` and `typeF2Digraph` on `Fin 4`
   (whose inclusive underlying simple graphs are isomorphic to `SimpleGraph.pathGraph 4`) and
   `typeF3Digraph` on `Fin 5` (whose inclusive underlying simple graph is isomorphic to
   `SimpleGraph.pathGraph 5`).
2. **Induced configurations `(F₁)`, `(F₂)`, `(F₃)`**: `IsTypeF1`, `HasInducedTypeF1`,
   `IsTypeF2`, `HasInducedTypeF2`, `IsTypeF3`, and `HasInducedTypeF3`.
3. **Equivalence with `(N1)`, `(N2)`, `(N3)`**: `satisfiesN1_iff_not_hasInducedTypeF1`,
   `isBitransitive_iff_not_hasInducedTypeF2`, `satisfiesN3_iff_not_hasInducedTypeF3`, and
   `isTwoQBMG_iff_no_typeF1_typeF2_typeF3`.

## Main declarations

- `Papers.arxiv_2408_09997.typeF1Digraph`, `Papers.arxiv_2408_09997.typeF2Digraph`,
  `Papers.arxiv_2408_09997.typeF3Digraph`
- `Papers.arxiv_2408_09997.typeF1DigraphIsoPathGraph`,
  `Papers.arxiv_2408_09997.typeF2DigraphIsoPathGraph`,
  `Papers.arxiv_2408_09997.typeF3DigraphIsoPathGraph`
- `Papers.arxiv_2408_09997.IsTypeF1`, `Papers.arxiv_2408_09997.HasInducedTypeF1`,
  `Papers.arxiv_2408_09997.IsTypeF2`, `Papers.arxiv_2408_09997.HasInducedTypeF2`,
  `Papers.arxiv_2408_09997.IsTypeF3`, `Papers.arxiv_2408_09997.HasInducedTypeF3`
- `Papers.arxiv_2408_09997.satisfiesN1_iff_not_hasInducedTypeF1`,
  `Papers.arxiv_2408_09997.isBitransitive_iff_not_hasInducedTypeF2`,
  `Papers.arxiv_2408_09997.satisfiesN3_iff_not_hasInducedTypeF3`,
  `Papers.arxiv_2408_09997.isTwoQBMG_iff_no_typeF1_typeF2_typeF3`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 1 (lines 103, 107–108): forbidden induced subdigraphs `(F₁)`, `(F₂)`, `(F₃)` and
    their underlying undirected paths `P₄` and `P₅`.
  - Section 2 (, lines 148–151): explicit definitions of types `(F₁)` and `(F₂)` on
    four vertices `{x₁, x₂} ⊔ {y₁, y₂}` and type `(F₃)` on five vertices
    `{x₁, x₂} ⊔ {y₁, y₂, y₃}` with required edges, and their underlying `P₄` and `P₅` graphs.

## Formalization Notes

None in the `(F₁)`, `(F₂)`, `(F₃)` definitions and characterization.
-/

public section

namespace Papers.arxiv_2408_09997

open Function

section ForbiddenSubdigraphs

variable {V : Type*}

private lemma bool_eq_of_ne_of_ne' {a b c : Bool} (h₁ : a ≠ b) (h₂ : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma toSimpleGraphInclusive_adj_iff_raw' {W : Type*} {D : Digraph W} {u v : W} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  change (SimpleGraph.fromRel D.Adj).Adj u v ↔ _; exact SimpleGraph.fromRel_adj _ _ _

/-- The 4-vertex bipartite digraph of type `(F₁)` with only required edges on
`{x₁, x₂, y₁, y₂} = {0, 1, 2, 3}`, having arc set `{(0, 2), (3, 1), (2, 1)}`. -/
def typeF1Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1)

theorem typeF1Digraph_def :
    typeF1Digraph = ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩ := by rfl

@[simp, grind =]
theorem typeF1Digraph_adj (u v : Fin 4) :
    typeF1Digraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1) :=
  ⟨id, id⟩

/-- The 4-vertex bipartite digraph of type `(F₂)` with only required edges on
`{x₁, x₂, y₁, y₂} = {0, 1, 2, 3}`, having arc set `{(0, 2), (2, 1), (1, 3)}`. -/
def typeF2Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)

theorem typeF2Digraph_def :
    typeF2Digraph = ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)⟩ := by rfl

@[simp, grind =]
theorem typeF2Digraph_adj (u v : Fin 4) :
    typeF2Digraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) :=
  ⟨id, id⟩

/-- The 5-vertex bipartite digraph of type `(F₃)` with only required edges on
`{x₁, x₂, y₁, y₂, y₃} = {0, 1, 2, 3, 4}`, having arc set `{(0, 2), (1, 3), (0, 4), (1, 4)}`. -/
def typeF3Digraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4)

theorem typeF3Digraph_def :
    typeF3Digraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4)⟩ := by
  rfl

@[simp, grind =]
theorem typeF3Digraph_adj (u v : Fin 5) :
    typeF3Digraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4) :=
  ⟨id, id⟩

/-- Explicit graph isomorphism `typeF1Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4`
along `0 - 2 - 1 - 3`. -/
def typeF1DigraphIsoPathGraph :
    typeF1Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4 where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    intro i j; rw [toSimpleGraphInclusive_adj_iff_raw', SimpleGraph.pathGraph_adj]
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem typeF1DigraphIsoPathGraph_apply (i : Fin 4) :
    typeF1DigraphIsoPathGraph i = (![0, 2, 1, 3] : Fin 4 → Fin 4) i :=
  Eq.symm rfl

/-- The inclusive underlying undirected graph of `typeF1Digraph` is isomorphic to `P₄`. -/
theorem nonempty_typeF1Digraph_toSimpleGraphInclusive_iso_pathGraph :
    Nonempty (typeF1Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4) :=
  ⟨typeF1DigraphIsoPathGraph⟩

/-- Explicit graph isomorphism `typeF2Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4`
along `0 - 2 - 1 - 3`. -/
def typeF2DigraphIsoPathGraph :
    typeF2Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4 where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    intro i j; rw [toSimpleGraphInclusive_adj_iff_raw', SimpleGraph.pathGraph_adj]
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem typeF2DigraphIsoPathGraph_apply (i : Fin 4) :
    typeF2DigraphIsoPathGraph i = (![0, 2, 1, 3] : Fin 4 → Fin 4) i :=
  Eq.symm rfl

/-- The inclusive underlying undirected graph of `typeF2Digraph` is isomorphic to `P₄`. -/
theorem nonempty_typeF2Digraph_toSimpleGraphInclusive_iso_pathGraph :
    Nonempty (typeF2Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4) :=
  ⟨typeF2DigraphIsoPathGraph⟩

/-- Explicit graph isomorphism `typeF3Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 5`
along `2 - 0 - 4 - 1 - 3`. -/
def typeF3DigraphIsoPathGraph :
    typeF3Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 5 where
  toFun := ![1, 3, 0, 4, 2]
  invFun := ![2, 0, 4, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    intro i j; rw [toSimpleGraphInclusive_adj_iff_raw', SimpleGraph.pathGraph_adj]
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem typeF3DigraphIsoPathGraph_apply (i : Fin 5) :
    typeF3DigraphIsoPathGraph i = (![1, 3, 0, 4, 2] : Fin 5 → Fin 5) i :=
  Eq.symm rfl

/-- The inclusive underlying undirected graph of `typeF3Digraph` is isomorphic to `P₅`. -/
theorem nonempty_typeF3Digraph_toSimpleGraphInclusive_iso_pathGraph :
    Nonempty (typeF3Digraph.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 5) :=
  ⟨typeF3DigraphIsoPathGraph⟩

/-- A 4-vertex digraph `H` on `{0, 1} ⊔ {2, 3}` is of type `(F₁)` if all arcs cross between
`{0, 1}` and `{2, 3}`, `(0, 2)`, `(2, 1)`, `(3, 1)` are present, and `(0, 3)`, `(3, 0)` are
absent. -/
def IsTypeF1 (H : Digraph (Fin 4)) : Prop :=
  (∀ i j : Fin 4, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
    H.Adj 0 2 ∧ H.Adj 2 1 ∧ H.Adj 3 1 ∧ ¬ H.Adj 0 3 ∧ ¬ H.Adj 3 0

theorem isTypeF1_def (H : Digraph (Fin 4)) :
    IsTypeF1 H = ((∀ i j : Fin 4, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
      H.Adj 0 2 ∧ H.Adj 2 1 ∧ H.Adj 3 1 ∧ ¬ H.Adj 0 3 ∧ ¬ H.Adj 3 0) := by rfl

@[simp, grind =]
theorem isTypeF1_iff {H : Digraph (Fin 4)} :
    IsTypeF1 H ↔ (∀ i j : Fin 4, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
      H.Adj 0 2 ∧ H.Adj 2 1 ∧ H.Adj 3 1 ∧ ¬ H.Adj 0 3 ∧ ¬ H.Adj 3 0 :=
  ⟨id, id⟩

/-- `typeF1Digraph` is of type `(F₁)`. -/
theorem isTypeF1_typeF1Digraph : IsTypeF1 typeF1Digraph := by
  rw [isTypeF1_iff]
  refine ⟨fun i j h ↦ ?_, by simp, by simp, by simp, by simp, by simp⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- `D` contains an induced subdigraph of type `(F₁)` if some `IsTypeF1` digraph embeds into `D`. -/
def HasInducedTypeF1 (D : Digraph V) : Prop :=
  ∃ H : Digraph (Fin 4), IsTypeF1 H ∧ Nonempty (H.Embedding D)

theorem hasInducedTypeF1_def (D : Digraph V) :
    HasInducedTypeF1 D = ∃ H : Digraph (Fin 4), IsTypeF1 H ∧ Nonempty (H.Embedding D) := by rfl

@[simp, grind =]
theorem hasInducedTypeF1_iff {D : Digraph V} :
    HasInducedTypeF1 D ↔ ∃ H : Digraph (Fin 4), IsTypeF1 H ∧ Nonempty (H.Embedding D) :=
  ⟨id, id⟩

/-- A 4-vertex digraph `H` on `{0, 1} ⊔ {2, 3}` is of type `(F₂)` if all arcs cross between
`{0, 1}` and `{2, 3}`, `(0, 2)`, `(2, 1)`, `(1, 3)` are present, and `(0, 3)` is absent. -/
def IsTypeF2 (H : Digraph (Fin 4)) : Prop :=
  (∀ i j : Fin 4, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
    H.Adj 0 2 ∧ H.Adj 2 1 ∧ H.Adj 1 3 ∧ ¬ H.Adj 0 3

theorem isTypeF2_def (H : Digraph (Fin 4)) :
    IsTypeF2 H = ((∀ i j : Fin 4, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
      H.Adj 0 2 ∧ H.Adj 2 1 ∧ H.Adj 1 3 ∧ ¬ H.Adj 0 3) := by rfl

@[simp, grind =]
theorem isTypeF2_iff {H : Digraph (Fin 4)} :
    IsTypeF2 H ↔ (∀ i j : Fin 4, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
      H.Adj 0 2 ∧ H.Adj 2 1 ∧ H.Adj 1 3 ∧ ¬ H.Adj 0 3 :=
  ⟨id, id⟩

/-- `typeF2Digraph` is of type `(F₂)`. -/
theorem isTypeF2_typeF2Digraph : IsTypeF2 typeF2Digraph := by
  rw [isTypeF2_iff]
  refine ⟨fun i j h ↦ ?_, by simp, by simp, by simp, by simp⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- `D` contains an induced subdigraph of type `(F₂)` if some `IsTypeF2` digraph embeds into `D`. -/
def HasInducedTypeF2 (D : Digraph V) : Prop :=
  ∃ H : Digraph (Fin 4), IsTypeF2 H ∧ Nonempty (H.Embedding D)

theorem hasInducedTypeF2_def (D : Digraph V) :
    HasInducedTypeF2 D = ∃ H : Digraph (Fin 4), IsTypeF2 H ∧ Nonempty (H.Embedding D) := by rfl

@[simp, grind =]
theorem hasInducedTypeF2_iff {D : Digraph V} :
    HasInducedTypeF2 D ↔ ∃ H : Digraph (Fin 4), IsTypeF2 H ∧ Nonempty (H.Embedding D) :=
  ⟨id, id⟩

/-- A 5-vertex digraph `H` on `{0, 1} ⊔ {2, 3, 4}` is of type `(F₃)` if all arcs cross between
`{0, 1}` and `{2, 3, 4}`, `(0, 2)`, `(1, 3)`, `(0, 4)`, `(1, 4)` are present, and `(0, 3)`,
`(1, 2)` are absent. -/
def IsTypeF3 (H : Digraph (Fin 5)) : Prop :=
  (∀ i j : Fin 5, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
    H.Adj 0 2 ∧ H.Adj 1 3 ∧ H.Adj 0 4 ∧ H.Adj 1 4 ∧ ¬ H.Adj 0 3 ∧ ¬ H.Adj 1 2

theorem isTypeF3_def (H : Digraph (Fin 5)) :
    IsTypeF3 H = ((∀ i j : Fin 5, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
      H.Adj 0 2 ∧ H.Adj 1 3 ∧ H.Adj 0 4 ∧ H.Adj 1 4 ∧ ¬ H.Adj 0 3 ∧ ¬ H.Adj 1 2) := by rfl

@[simp, grind =]
theorem isTypeF3_iff {H : Digraph (Fin 5)} :
    IsTypeF3 H ↔ (∀ i j : Fin 5, H.Adj i j → (i.1 < 2 ↔ 2 ≤ j.1)) ∧
      H.Adj 0 2 ∧ H.Adj 1 3 ∧ H.Adj 0 4 ∧ H.Adj 1 4 ∧ ¬ H.Adj 0 3 ∧ ¬ H.Adj 1 2 :=
  ⟨id, id⟩

/-- `typeF3Digraph` is of type `(F₃)`. -/
theorem isTypeF3_typeF3Digraph : IsTypeF3 typeF3Digraph := by
  rw [isTypeF3_iff]
  refine ⟨fun i j h ↦ ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- `D` contains an induced subdigraph of type `(F₃)` if some `IsTypeF3` digraph embeds into `D`. -/
def HasInducedTypeF3 (D : Digraph V) : Prop :=
  ∃ H : Digraph (Fin 5), IsTypeF3 H ∧ Nonempty (H.Embedding D)

theorem hasInducedTypeF3_def (D : Digraph V) :
    HasInducedTypeF3 D = ∃ H : Digraph (Fin 5), IsTypeF3 H ∧ Nonempty (H.Embedding D) := by rfl

@[simp, grind =]
theorem hasInducedTypeF3_iff {D : Digraph V} :
    HasInducedTypeF3 D ↔ ∃ H : Digraph (Fin 5), IsTypeF3 H ∧ Nonempty (H.Embedding D) :=
  ⟨id, id⟩

private def vec4 (x₁ x₂ y₁ y₂ : V) : Fin 4 → V
  | 0 => x₁ | 1 => x₂ | 2 => y₁ | 3 => y₂

private def vec5 (x₁ x₂ y₁ y₂ y₃ : V) : Fin 5 → V
  | 0 => x₁ | 1 => x₂ | 2 => y₁ | 3 => y₂ | 4 => y₃

private lemma vec4_injective {c : V → Bool} {x₁ x₂ y₁ y₂ : V}
    (hx : c x₂ = c x₁) (hy₁ : c y₁ ≠ c x₁) (hy₂ : c y₂ ≠ c x₁)
    (hxx : x₁ ≠ x₂) (hyy : y₁ ≠ y₂) : Injective (vec4 x₁ x₂ y₁ y₂) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [vec4] at hij <;> try rfl
  all_goals exfalso; subst hij; simp_all

private lemma vec4_bipartite {D : Digraph V} {c : V → Bool}
    (hc : ∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) {x₁ x₂ y₁ y₂ : V}
    (hx : c x₂ = c x₁) (hy₁ : c y₁ ≠ c x₁) (hy₂ : c y₂ ≠ c x₁)
    {i j : Fin 4} (hadj : D.Adj (vec4 x₁ x₂ y₁ y₂ i) (vec4 x₁ x₂ y₁ y₂ j)) :
    i.1 < 2 ↔ 2 ≤ j.1 := by
  have hcij : c (vec4 x₁ x₂ y₁ y₂ i) ≠ c (vec4 x₁ x₂ y₁ y₂ j) := hc hadj
  have hcy₁ : c y₁ = !c x₁ := by revert hy₁; cases c x₁ <;> cases c y₁ <;> decide
  have hcy₂ : c y₂ = !c x₁ := by revert hy₂; cases c x₁ <;> cases c y₂ <;> decide
  fin_cases i <;> fin_cases j <;> dsimp only [vec4] at hcij <;> simp_all

private lemma vec5_injective {c : V → Bool} {x₁ x₂ y₁ y₂ y₃ : V}
    (hx : c x₂ = c x₁) (hy₁ : c y₁ ≠ c x₁) (hy₂ : c y₂ ≠ c x₁) (hy₃ : c y₃ ≠ c x₁)
    (hxx : x₁ ≠ x₂) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃) :
    Injective (vec5 x₁ x₂ y₁ y₂ y₃) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [vec5] at hij <;> try rfl
  all_goals exfalso; subst hij; simp_all

private lemma vec5_bipartite {D : Digraph V} {c : V → Bool}
    (hc : ∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v) {x₁ x₂ y₁ y₂ y₃ : V}
    (hx : c x₂ = c x₁) (hy₁ : c y₁ ≠ c x₁) (hy₂ : c y₂ ≠ c x₁) (hy₃ : c y₃ ≠ c x₁)
    {i j : Fin 5} (hadj : D.Adj (vec5 x₁ x₂ y₁ y₂ y₃ i) (vec5 x₁ x₂ y₁ y₂ y₃ j)) :
    i.1 < 2 ↔ 2 ≤ j.1 := by
  have hcij : c (vec5 x₁ x₂ y₁ y₂ y₃ i) ≠ c (vec5 x₁ x₂ y₁ y₂ y₃ j) := hc hadj
  have hcy₁ : c y₁ = !c x₁ := by revert hy₁; cases c x₁ <;> cases c y₁ <;> decide
  have hcy₂ : c y₂ = !c x₁ := by revert hy₂; cases c x₁ <;> cases c y₂ <;> decide
  have hcy₃ : c y₃ = !c x₁ := by revert hy₃; cases c x₁ <;> cases c y₃ <;> decide
  fin_cases i <;> fin_cases j <;> dsimp only [vec5] at hcij <;> simp_all

/-- On a loopless bipartite digraph `D`, property `(N1)` holds if and only if `D` has no induced
subdigraph of type `(F₁)`. -/
theorem satisfiesN1_iff_not_hasInducedTypeF1 {D : Digraph V}
    (hloop : D.IsLoopless) (hbip : D.toSimpleGraphInclusive.IsBipartite) :
    SatisfiesN1 D ↔ ¬ HasInducedTypeF1 D := by
  rw [hasInducedTypeF1_iff]
  refine ⟨?_, fun hno ↦ ?_⟩
  · rintro hn1 ⟨H, hH, ⟨e⟩⟩
    obtain ⟨-, h02, h21, h31, hn03, hn30⟩ := isTypeF1_iff.mp hH
    exact hn1 ⟨e.injective.ne (by decide), mt e.map_rel_iff.mp hn03, mt e.map_rel_iff.mp hn30⟩
      ⟨e 1, e 2, e.map_rel_iff.mpr h02, e.map_rel_iff.mpr h31, e.map_rel_iff.mpr h21⟩
  · rw [satisfiesN1_iff_of_isLoopless_of_isBipartite hloop hbip]
    obtain ⟨c, hc⟩ := isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨hloop, hbip⟩
    intro x₁ y₁ x₂ y₂ hx₁y₁ hy₁x₂ hy₂x₂; by_contra hnot; push Not at hnot
    rcases hnot with ⟨hn03, hn30⟩
    have hcx₂ : c x₂ = c x₁ := (bool_eq_of_ne_of_ne' (hc hx₁y₁) (hc hy₁x₂)).symm
    have hcy₂ : c y₂ ≠ c x₁ := hcx₂ ▸ hc hy₂x₂
    let f := vec4 x₁ x₂ y₁ y₂
    have hfinj : Injective f := vec4_injective hcx₂ (hc hx₁y₁).symm hcy₂
      (fun h ↦ hn30 (h ▸ hy₂x₂)) (fun h ↦ hn03 (h ▸ hx₁y₁))
    exact hno ⟨⟨fun i j ↦ D.Adj (f i) (f j)⟩,
      isTypeF1_iff.mpr ⟨fun _ _ hadj ↦ vec4_bipartite hc hcx₂ (hc hx₁y₁).symm hcy₂ hadj,
        hx₁y₁, hy₁x₂, hy₂x₂, hn03, hn30⟩,
      ⟨⟨⟨f, hfinj⟩, Iff.rfl⟩⟩⟩

/-- On a loopless bipartite digraph `D`, property `(N2)` (`IsBitransitive`) holds if and only if
`D` has no induced subdigraph of type `(F₂)`. -/
theorem isBitransitive_iff_not_hasInducedTypeF2 {D : Digraph V}
    (hloop : D.IsLoopless) (hbip : D.toSimpleGraphInclusive.IsBipartite) :
    IsBitransitive D ↔ ¬ HasInducedTypeF2 D := by
  rw [hasInducedTypeF2_iff]
  refine ⟨?_, fun hno x₁ y₁ x₂ y₂ hx₁y₁ hy₁x₂ hx₂y₂ ↦ ?_⟩
  · rintro hn2 ⟨H, hH, ⟨e⟩⟩
    obtain ⟨-, h02, h21, h13, hn03⟩ := isTypeF2_iff.mp hH
    exact hn03 (e.map_rel_iff.mp
      (hn2 (e.map_rel_iff.mpr h02) (e.map_rel_iff.mpr h21) (e.map_rel_iff.mpr h13)))
  · obtain ⟨c, hc⟩ := isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨hloop, hbip⟩
    by_contra hn03
    have hcx₂ : c x₂ = c x₁ := (bool_eq_of_ne_of_ne' (hc hx₁y₁) (hc hy₁x₂)).symm
    have hcy₂ : c y₂ ≠ c x₁ := hcx₂ ▸ (hc hx₂y₂).symm
    let f := vec4 x₁ x₂ y₁ y₂
    have hfinj : Injective f := vec4_injective hcx₂ (hc hx₁y₁).symm hcy₂
      (fun h ↦ hn03 (h ▸ hx₂y₂)) (fun h ↦ hn03 (h ▸ hx₁y₁))
    exact hno ⟨⟨fun i j ↦ D.Adj (f i) (f j)⟩,
      isTypeF2_iff.mpr ⟨fun _ _ hadj ↦ vec4_bipartite hc hcx₂ (hc hx₁y₁).symm hcy₂ hadj,
        hx₁y₁, hy₁x₂, hx₂y₂, hn03⟩,
      ⟨⟨⟨f, hfinj⟩, Iff.rfl⟩⟩⟩

/-- On a loopless bipartite digraph `D`, property `(N3)` holds if and only if `D` has no induced
subdigraph of type `(F₃)`. -/
theorem satisfiesN3_iff_not_hasInducedTypeF3 {D : Digraph V}
    (hloop : D.IsLoopless) (hbip : D.toSimpleGraphInclusive.IsBipartite) :
    SatisfiesN3 D ↔ ¬ HasInducedTypeF3 D := by
  rw [hasInducedTypeF3_iff]
  refine ⟨?_, fun hno ↦ ?_⟩
  · rintro hn3 ⟨H, hH, ⟨e⟩⟩
    obtain ⟨-, h02, h13, h04, h14, hn03, hn12⟩ := isTypeF3_iff.mp hH
    exact hn03 (e.map_rel_iff.mp (hn3.adj_of_adj_of_not_adj
      (e.map_rel_iff.mpr h04) (e.map_rel_iff.mpr h14)
      (e.map_rel_iff.mpr h02) (mt e.map_rel_iff.mp hn12) (e.map_rel_iff.mpr h13)))
  · rw [satisfiesN3_iff_forall]
    obtain ⟨c, hc⟩ := isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨hloop, hbip⟩
    intro x₁ x₂ y₃ hx₁y₃ hx₂y₃; by_contra hnot; push Not at hnot
    rcases hnot with ⟨⟨y₁, hx₁y₁, hnx₂y₁⟩, ⟨y₂, hx₂y₂, hnx₁y₂⟩⟩
    have hcx₂ : c x₂ = c x₁ := bool_eq_of_ne_of_ne' (hc hx₂y₃) (hc hx₁y₃).symm
    have hcy₂ : c y₂ ≠ c x₁ := hcx₂ ▸ (hc hx₂y₂).symm
    let f := vec5 x₁ x₂ y₁ y₂ y₃
    have hfinj : Injective f := vec5_injective hcx₂ (hc hx₁y₁).symm hcy₂ (hc hx₁y₃).symm
      (fun h ↦ hnx₂y₁ (h ▸ hx₁y₁)) (fun h ↦ hnx₁y₂ (h ▸ hx₁y₁))
      (fun h ↦ hnx₂y₁ (h ▸ hx₂y₃)) (fun h ↦ hnx₁y₂ (h ▸ hx₁y₃))
    exact hno ⟨⟨fun i j ↦ D.Adj (f i) (f j)⟩,
      isTypeF3_iff.mpr
        ⟨fun _ _ hadj ↦ vec5_bipartite hc hcx₂ (hc hx₁y₁).symm hcy₂ (hc hx₁y₃).symm hadj,
          hx₁y₁, hx₂y₂, hx₁y₃, hx₂y₃, hnx₁y₂, hnx₂y₁⟩,
      ⟨⟨⟨f, hfinj⟩, Iff.rfl⟩⟩⟩

/-- **Schaller–Stadler–Hellmuth forbidden-subdigraph theorem**: a loopless bipartite digraph `D`
is a `2-qBMG` if and only if it contains no induced subdigraph of type `(F₁)`, `(F₂)`, or
`(F₃)`. -/
theorem isTwoQBMG_iff_no_typeF1_typeF2_typeF3 {D : Digraph V}
    (hloop : D.IsLoopless) (hbip : D.toSimpleGraphInclusive.IsBipartite) :
    IsTwoQBMG D ↔ ¬ HasInducedTypeF1 D ∧ ¬ HasInducedTypeF2 D ∧ ¬ HasInducedTypeF3 D := by
  rw [isTwoQBMG_iff, satisfiesN1_iff_not_hasInducedTypeF1 hloop hbip,
    isBitransitive_iff_not_hasInducedTypeF2 hloop hbip,
    satisfiesN3_iff_not_hasInducedTypeF3 hloop hbip]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hloop, hbip, h⟩⟩

/-- `typeF1Digraph` is not a `2-qBMG` (it violates `(N1)`). -/
theorem not_isTwoQBMG_typeF1Digraph : ¬ IsTwoQBMG typeF1Digraph := fun h ↦
  (satisfiesN1_iff_not_hasInducedTypeF1 h.isLoopless h.isBipartite).mp h.satisfiesN1
    (hasInducedTypeF1_iff.mpr ⟨typeF1Digraph, isTypeF1_typeF1Digraph, ⟨RelEmbedding.refl _⟩⟩)

/-- `typeF2Digraph` is not a `2-qBMG` (it violates `(N2)`). -/
theorem not_isTwoQBMG_typeF2Digraph : ¬ IsTwoQBMG typeF2Digraph := fun h ↦
  (isBitransitive_iff_not_hasInducedTypeF2 h.isLoopless h.isBipartite).mp h.isBitransitive
    (hasInducedTypeF2_iff.mpr ⟨typeF2Digraph, isTypeF2_typeF2Digraph, ⟨RelEmbedding.refl _⟩⟩)

/-- `typeF3Digraph` is not a `2-qBMG` (it violates `(N3)`). -/
theorem not_isTwoQBMG_typeF3Digraph : ¬ IsTwoQBMG typeF3Digraph := fun h ↦
  (satisfiesN3_iff_not_hasInducedTypeF3 h.isLoopless h.isBipartite).mp h.satisfiesN3
    (hasInducedTypeF3_iff.mpr ⟨typeF3Digraph, isTypeF3_typeF3Digraph, ⟨RelEmbedding.refl _⟩⟩)

end ForbiddenSubdigraphs

end Papers.arxiv_2408_09997
