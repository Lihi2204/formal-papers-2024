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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2408_09997.Defs

import Mathlib.Tactic.FinCases

/-!
# Classification of 4-Cycle Two-Color Quasi-Best Match Graphs

Complete classification of all `2-qBMG`s whose inclusive underlying undirected graph is a 4-cycle
`C₄` (`SimpleGraph.cycleGraph 4`), formalizing Theorem `thm:C4-cases` from Section 3 of
Annachiara Korchmaros, *Forbidden paths and cycles in the undirected underlying graph of a
2-quasi best match graph* (`arXiv:2408.09997v1`), under standard Lean axioms:

1. **The ten canonical 4-cycle representatives**: `c4_1` through `c4_10` on `Fin 4` and the
   indexed family `c4Representative : Fin 10 → Digraph (Fin 4)`.
2. **Realizability and non-isomorphism**: every `c4Representative i` is a `2-qBMG`
   (`isTwoQBMG_c4Representative`) with inclusive underlying simple graph equal to `cycleGraph 4`
   (`c4Representative_toSimpleGraphInclusive`), and the ten representatives are pairwise
   non-isomorphic (`not_iso_c4Representative`).
3. **Exhaustive classification**: every `2-qBMG` (on any vertex type `V`) whose inclusive
   underlying simple graph is isomorphic to `cycleGraph 4` is isomorphic to a unique
   `c4Representative i` (`existsUnique_iso_c4Representative`), giving the exact equivalence
   `isTwoQBMG_and_iso_cycleGraph_four_iff`.

## Main declarations

- `Papers.arxiv_2408_09997.c4_1`, `Papers.arxiv_2408_09997.c4_2`,
  `Papers.arxiv_2408_09997.c4_3`, `Papers.arxiv_2408_09997.c4_4`,
  `Papers.arxiv_2408_09997.c4_5`, `Papers.arxiv_2408_09997.c4_6`,
  `Papers.arxiv_2408_09997.c4_7`, `Papers.arxiv_2408_09997.c4_8`,
  `Papers.arxiv_2408_09997.c4_9`, `Papers.arxiv_2408_09997.c4_10`
- `Papers.arxiv_2408_09997.c4Representative`
- `Papers.arxiv_2408_09997.c4Representative_toSimpleGraphInclusive`
- `Papers.arxiv_2408_09997.isTwoQBMG_c4Representative`
- `Papers.arxiv_2408_09997.not_iso_c4Representative`
- `Papers.arxiv_2408_09997.existsUnique_iso_c4Representative`
- `Papers.arxiv_2408_09997.existsUnique_iso_c4Representative_of_eq`
- `Papers.arxiv_2408_09997.isTwoQBMG_and_iso_cycleGraph_four_iff`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 3 (, lines 281–295): the ten non-isomorphic `2-qBMG`s on
    `{v₁, v₂, v₃, v₄}` (`0, 1, 2, 3 : Fin 4`) whose underlying undirected graph is `C₄`.

## Formalization Notes

None in the ten 4-cycle `2-qBMG` edge sets and classification statement (manuscript lines 285–294
print `\overrightarrow{P}_4^{(k)}` as a typographic label for the 4-cycle representatives).
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

section TenC4Representatives

/-- First 4-cycle `2-qBMG` representative on `Fin 4`, with arcs
`{0→1, 0→3, 1→0, 1→2, 2→3, 3→2}`. -/
def c4_1 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
theorem c4_1_def :
    c4_1 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_1_adj (u v : Fin 4) :
    c4_1.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl

/-- Second 4-cycle `2-qBMG` representative on `Fin 4`, with arcs
`{0→1, 0→3, 1→2, 2→1, 2→3, 3→2}`. -/
def c4_2 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
theorem c4_2_def :
    c4_2 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_2_adj (u v : Fin 4) :
    c4_2.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl

/-- Third 4-cycle `2-qBMG` representative on `Fin 4`, with arcs `{0→1, 0→3, 2→1, 2→3}`. -/
def c4_3 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)
theorem c4_3_def :
    c4_3 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3)⟩ := by rfl
@[simp, grind =] theorem c4_3_adj (u v : Fin 4) :
    c4_3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) := by rfl

/-- Fourth 4-cycle `2-qBMG` representative on `Fin 4`, with arcs `{0→1, 0→3, 2→1, 3→2}`. -/
def c4_4 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2)
theorem c4_4_def :
    c4_4 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_4_adj (u v : Fin 4) :
    c4_4.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 2) := by rfl

/-- Fifth 4-cycle `2-qBMG` representative on `Fin 4`, with arcs
`{0→1, 1→0, 2→1, 2→3, 3→0}`. -/
def c4_5 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
theorem c4_5_def :
    c4_5 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)⟩ := by rfl
@[simp, grind =] theorem c4_5_adj (u v : Fin 4) :
    c4_5.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := by rfl

/-- Sixth 4-cycle `2-qBMG` representative on `Fin 4`, with arcs
`{0→1, 0→3, 2→1, 3→0, 3→2}`. -/
def c4_6 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)
theorem c4_6_def :
    c4_6 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_6_adj (u v : Fin 4) :
    c4_6.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) := by rfl

/-- Seventh 4-cycle `2-qBMG` representative on `Fin 4`, with arcs `{0→1, 0→3, 1→2, 3→2}`. -/
def c4_7 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2)
theorem c4_7_def :
    c4_7 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
      (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_7_adj (u v : Fin 4) :
    c4_7.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
      (u = 3 ∧ v = 2) := by rfl

/-- Eighth 4-cycle `2-qBMG` representative on `Fin 4`, with arcs
`{0→1, 0→3, 2→1, 2→3, 3→2}`. -/
def c4_8 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
theorem c4_8_def :
    c4_8 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_8_adj (u v : Fin 4) :
    c4_8.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl

/-- Ninth 4-cycle `2-qBMG` representative on `Fin 4`, with arcs
`{0→1, 0→3, 1→0, 1→2, 2→1, 2→3}`. -/
def c4_9 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)
theorem c4_9_def :
    c4_9 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩ := by rfl
@[simp, grind =] theorem c4_9_adj (u v : Fin 4) :
    c4_9.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := by rfl

/-- Tenth 4-cycle `2-qBMG` representative on `Fin 4` (the symmetric `C₄`), with arcs
`{0→1, 0→3, 2→1, 2→3, 1→0, 1→2, 3→0, 3→2}`. -/
def c4_10 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
    (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)
theorem c4_10_def :
    c4_10 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem c4_10_adj (u v : Fin 4) :
    c4_10.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) := by rfl

/-- The indexed family of all ten non-isomorphic 4-cycle `2-qBMG` representatives. -/
def c4Representative : Fin 10 → Digraph (Fin 4) :=
  ![c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10]
theorem c4Representative_def :
    c4Representative = ![c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10] := by rfl
@[simp, grind =] theorem c4Representative_adj (i : Fin 10) (u v : Fin 4) :
    (c4Representative i).Adj u v ↔
      (![c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10] i).Adj u v := by rfl

end TenC4Representatives

section StructuralC4Lemmas

private def c4Color (x : Fin 4) : Bool := decide (x.1 % 2 = 0)

private theorem c4Color_ne_of_cycleGraph4_adj {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    c4Color u ≠ c4Color v := by revert u v h; decide

private theorem cycleGraph4_adj_of_c4Color_ne {u v : Fin 4} (h : c4Color u ≠ c4Color v) :
    (cycleGraph 4).Adj u v := by revert u v h; decide

private theorem eq_or_eq_add_two_of_c4Color_eq {w y : Fin 4} (h : c4Color y = c4Color w) :
    y = w ∨ y = w + 2 := by revert w y h; decide

private theorem cycleGraph4_adj_iff_add {x y : Fin 4} :
    (cycleGraph 4).Adj x y ↔ y = x + 1 ∨ y = x + 3 := by revert x y; decide

private theorem cycleGraph4_adj_iff_succ {x y : Fin 4} :
    (cycleGraph 4).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by revert x y; decide

private theorem fin4_step_11 (u : Fin 4) : u + 1 + 1 = u + 2 := by revert u; decide
private theorem fin4_step_13 (u : Fin 4) : u + 1 + 3 = u := by revert u; decide
private theorem fin4_step_21 (u : Fin 4) : u + 2 + 1 = u + 3 := by revert u; decide
private theorem fin4_step_23 (u : Fin 4) : u + 2 + 3 = u + 1 := by revert u; decide
private theorem fin4_step_33 (u : Fin 4) : u + 3 + 3 = u + 2 := by revert u; decide
private theorem fin4_step_31 (u : Fin 4) : u + 3 + 1 = u := by revert u; decide

private theorem isTwoQBMG_of_isLoopless_of_toSimpleGraphInclusive_eq {D : Digraph (Fin 4)}
    (hloop : D.IsLoopless) (hC4 : D.toSimpleGraphInclusive = cycleGraph 4)
    (hbitr : ∀ u : Fin 4,
      (D.Adj u (u + 1) → D.Adj (u + 1) (u + 2) → D.Adj (u + 2) (u + 3) → D.Adj u (u + 3)) ∧
      (D.Adj u (u + 3) → D.Adj (u + 3) (u + 2) → D.Adj (u + 2) (u + 1) → D.Adj u (u + 1))) :
    IsTwoQBMG D := by
  have hcyc : ∀ {u v : Fin 4}, D.Adj u v → (cycleGraph 4).Adj u v := fun huv ↦
    hC4 ▸ (toSimpleGraphInclusive_adj_iff hloop).mpr (.inl huv)
  have hc : ∀ ⦃u v : Fin 4⦄, D.Adj u v → c4Color u ≠ c4Color v :=
    fun _ _ huv ↦ c4Color_ne_of_cycleGraph4_adj (hcyc huv)
  refine isTwoQBMG_of_bool_coloring c4Color (fun u v h ↦ hc h) ?_ ?_ ?_
  · intro u t w v hut htw hvw
    have h₁ := hc hut; have h₂ := hc htw; have h₃ := hc hvw
    have hcuv : c4Color u ≠ c4Color v := by
      cases hu : c4Color u <;> cases ht : c4Color t <;> cases hw : c4Color w <;>
        cases hv : c4Color v <;> simp_all
    exact (toSimpleGraphInclusive_adj_iff hloop).mp (hC4 ▸ cycleGraph4_adj_of_c4Color_ne hcuv)
  · intro u v w t huv hvw hwt
    by_cases hwu : w = u
    · subst hwu; exact hwt
    · by_cases htv : t = v
      · subst htv; exact huv
      · rcases cycleGraph4_adj_iff_add.mp (hcyc huv) with rfl | rfl
        · have hw : w = u + 2 := by
            rcases cycleGraph4_adj_iff_add.mp (hcyc hvw) with rfl | h
            · exact fin4_step_11 u
            · exact absurd (h.trans (fin4_step_13 u)) hwu
          subst hw
          have ht : t = u + 3 := by
            rcases cycleGraph4_adj_iff_add.mp (hcyc hwt) with rfl | h
            · exact fin4_step_21 u
            · exact absurd (h.trans (fin4_step_23 u)) htv
          subst ht; exact (hbitr u).1 huv hvw hwt
        · have hw : w = u + 2 := by
            rcases cycleGraph4_adj_iff_add.mp (hcyc hvw) with h | rfl
            · exact absurd (h.trans (fin4_step_31 u)) hwu
            · exact fin4_step_33 u
          subst hw
          have ht : t = u + 1 := by
            rcases cycleGraph4_adj_iff_add.mp (hcyc hwt) with h | rfl
            · exact absurd (h.trans (fin4_step_21 u)) htv
            · exact fin4_step_23 u
          subst ht; exact (hbitr u).2 huv hvw hwt
  · intro u v w huw hvw
    have hmem : ∀ {x y : Fin 4}, D.Adj x w → D.Adj x y → y = w ∨ y = w + 2 := by
      intro x y hxw hxy
      have h₁ := hc hxw; have h₂ := hc hxy
      apply eq_or_eq_add_two_of_c4Color_eq
      cases hx : c4Color x <;> cases hy : c4Color y <;> cases hw : c4Color w <;> simp_all
    by_cases hu : D.Adj u (w + 2)
    · right; intro y hvy; rcases hmem hvw hvy with rfl | rfl <;> assumption
    · left; intro y huy; rcases hmem huw huy with rfl | rfl <;> [exact hvw; exact absurd huy hu]

private def c4Arc (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 4 → Fin 4 → Bool
  | 0, 1 => c.1 != 1
  | 1, 0 => c.1 != 0
  | 1, 2 => c.2.1 != 1
  | 2, 1 => c.2.1 != 0
  | 2, 3 => c.2.2.1 != 1
  | 3, 2 => c.2.2.1 != 0
  | 3, 0 => c.2.2.2 != 1
  | 0, 3 => c.2.2.2 != 0
  | _, _ => false

private def c4FromCode (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Digraph (Fin 4) where
  Adj u v := c4Arc c u v = true

private instance instDecidableRelC4FromCodeAdj (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    DecidableRel (c4FromCode c).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (c4Arc c u v = true))

private theorem c4Arc_false_of_not_cycleGraph4_adj (c : Fin 3 × Fin 3 × Fin 3 × Fin 3)
    {u v : Fin 4} (h : ¬ (cycleGraph 4).Adj u v) : c4Arc c u v = false := by
  fin_cases u <;> fin_cases v <;>
    first | rfl | exact absurd (by decide : (cycleGraph 4).Adj _ _) h

private theorem c4FromCode_isLoopless (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    (c4FromCode c).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v hv
  have hn : ∀ x : Fin 4, ¬ (cycleGraph 4).Adj x x := by decide
  have hf := c4Arc_false_of_not_cycleGraph4_adj c (hn v)
  change c4Arc c v v = true at hv; rw [hf] at hv; exact Bool.false_ne_true hv

private theorem c4FromCode_toSimpleGraphInclusive (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    (c4FromCode c).toSimpleGraphInclusive = cycleGraph 4 := by
  ext u v; rw [toSimpleGraphInclusive_adj_iff (c4FromCode_isLoopless c)]
  have hne : ∀ k : Fin 3, (k != 1) = true ∨ (k != 0) = true := by decide
  have hne' : ∀ k : Fin 3, (k != 0) = true ∨ (k != 1) = true := by decide
  fin_cases u <;> fin_cases v <;>
    simp only [c4FromCode, c4Arc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      hne, hne'] <;>
    decide

private def repCode : Fin 10 → Fin 3 × Fin 3 × Fin 3 × Fin 3
  | 0 => (2, 0, 2, 1)
  | 1 => (0, 2, 2, 1)
  | 2 => (0, 1, 0, 1)
  | 3 => (0, 1, 1, 1)
  | 4 => (2, 1, 0, 0)
  | 5 => (0, 1, 1, 2)
  | 6 => (0, 0, 1, 1)
  | 7 => (0, 1, 2, 1)
  | 8 => (2, 2, 0, 1)
  | 9 => (2, 2, 2, 2)

private theorem c4Representative_eq_c4FromCode :
    ∀ i : Fin 10, c4Representative i = c4FromCode (repCode i)
  | 0 => by ext u v; change c4_1.Adj u v ↔ c4Arc _ u v = true; rw [c4_1_adj]; revert u v; decide
  | 1 => by ext u v; change c4_2.Adj u v ↔ c4Arc _ u v = true; rw [c4_2_adj]; revert u v; decide
  | 2 => by ext u v; change c4_3.Adj u v ↔ c4Arc _ u v = true; rw [c4_3_adj]; revert u v; decide
  | 3 => by ext u v; change c4_4.Adj u v ↔ c4Arc _ u v = true; rw [c4_4_adj]; revert u v; decide
  | 4 => by ext u v; change c4_5.Adj u v ↔ c4Arc _ u v = true; rw [c4_5_adj]; revert u v; decide
  | 5 => by ext u v; change c4_6.Adj u v ↔ c4Arc _ u v = true; rw [c4_6_adj]; revert u v; decide
  | 6 => by ext u v; change c4_7.Adj u v ↔ c4Arc _ u v = true; rw [c4_7_adj]; revert u v; decide
  | 7 => by ext u v; change c4_8.Adj u v ↔ c4Arc _ u v = true; rw [c4_8_adj]; revert u v; decide
  | 8 => by ext u v; change c4_9.Adj u v ↔ c4Arc _ u v = true; rw [c4_9_adj]; revert u v; decide
  | 9 => by ext u v; change c4_10.Adj u v ↔ c4Arc _ u v = true; rw [c4_10_adj]; revert u v; decide

private def isC4BitransitiveBool (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  (List.finRange 4).all fun u ↦
    (!(c4Arc c u (u + 1) && c4Arc c (u + 1) (u + 2) && c4Arc c (u + 2) (u + 3)) ||
      c4Arc c u (u + 3)) &&
    (!(c4Arc c u (u + 3) && c4Arc c (u + 3) (u + 2) && c4Arc c (u + 2) (u + 1)) ||
      c4Arc c u (u + 1))

private theorem isC4BitransitiveBool_repCode (i : Fin 10) :
    isC4BitransitiveBool (repCode i) = true := by revert i; decide

private theorem isC4BitransitiveBool_eq_true_iff (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    isC4BitransitiveBool c = true ↔ ∀ u : Fin 4,
      ((c4FromCode c).Adj u (u + 1) → (c4FromCode c).Adj (u + 1) (u + 2) →
        (c4FromCode c).Adj (u + 2) (u + 3) → (c4FromCode c).Adj u (u + 3)) ∧
      ((c4FromCode c).Adj u (u + 3) → (c4FromCode c).Adj (u + 3) (u + 2) →
        (c4FromCode c).Adj (u + 2) (u + 1) → (c4FromCode c).Adj u (u + 1)) := by
  simp only [isC4BitransitiveBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, Bool.or_eq_true]
  refine forall_congr' fun u ↦ and_congr ?_ ?_
  · cases h1 : c4Arc c u (u + 1) <;> cases h2 : c4Arc c (u + 1) (u + 2) <;>
      cases h3 : c4Arc c (u + 2) (u + 3) <;> cases h4 : c4Arc c u (u + 3) <;>
      simp [c4FromCode, h1, h2, h3, h4]
  · cases h1 : c4Arc c u (u + 3) <;> cases h2 : c4Arc c (u + 3) (u + 2) <;>
      cases h3 : c4Arc c (u + 2) (u + 1) <;> cases h4 : c4Arc c u (u + 1) <;>
      simp [c4FromCode, h1, h2, h3, h4]

end StructuralC4Lemmas

section RealizabilityAndDistinctness

/-- Every representative `c4Representative i` has inclusive underlying simple graph equal to
`SimpleGraph.cycleGraph 4`. -/
theorem c4Representative_toSimpleGraphInclusive (i : Fin 10) :
    (c4Representative i).toSimpleGraphInclusive = cycleGraph 4 := by
  rw [c4Representative_eq_c4FromCode i, c4FromCode_toSimpleGraphInclusive]

/-- Every representative `c4Representative i` is a `2-qBMG`. -/
theorem isTwoQBMG_c4Representative (i : Fin 10) : IsTwoQBMG (c4Representative i) := by
  rw [c4Representative_eq_c4FromCode i]
  exact isTwoQBMG_of_isLoopless_of_toSimpleGraphInclusive_eq (c4FromCode_isLoopless _)
    (c4FromCode_toSimpleGraphInclusive _)
    ((isC4BitransitiveBool_eq_true_iff _).mp (isC4BitransitiveBool_repCode i))

private noncomputable def degPairCount {V : Type*} [Fintype V] (D : Digraph V) (a b : ℕ) : ℕ :=
  #{v : V | D.outDegree v = a ∧ D.inDegree v = b}

private theorem degPairCount_iso {U V : Type*} [Fintype U] [Fintype V] {D : Digraph U}
    {E : Digraph V} (φ : D.Iso E) (a b : ℕ) : degPairCount D a b = degPairCount E a b := by
  classical
  refine Finset.card_bij (fun u _ ↦ φ u) ?_ ?_ ?_
  · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [φ.outDegree_eq, φ.inDegree_eq]; exact hu
  · intro _ _ _ _ h; exact φ.injective h
  · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [φ.outDegree_eq, φ.inDegree_eq] at hv; exact ⟨u, by simp [hv], rfl⟩

private def hasDegOneOneArc {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  ∃ u v : V, D.outDegree u = 1 ∧ D.inDegree u = 1 ∧
    D.outDegree v = 1 ∧ D.inDegree v = 1 ∧ D.Adj u v

private theorem hasDegOneOneArc_iff_of_iso {U V : Type*} [Fintype U] [Fintype V] {D : Digraph U}
    {E : Digraph V} (φ : D.Iso E) : hasDegOneOneArc D ↔ hasDegOneOneArc E := by
  constructor
  · rintro ⟨u, v, h1, h2, h3, h4, huv⟩
    exact ⟨φ u, φ v, by simpa [φ.outDegree_eq] using h1, by simpa [φ.inDegree_eq] using h2,
      by simpa [φ.outDegree_eq] using h3, by simpa [φ.inDegree_eq] using h4,
      φ.map_rel_iff.mpr huv⟩
  · rintro ⟨u, v, h1, h2, h3, h4, huv⟩
    obtain ⟨x, rfl⟩ := φ.surjective u; obtain ⟨y, rfl⟩ := φ.surjective v
    simp only [φ.outDegree_eq, φ.inDegree_eq] at h1 h2 h3 h4
    exact ⟨x, y, h1, h2, h3, h4, φ.map_rel_iff.mp huv⟩

private def degCountBool (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) (a b : ℕ) : ℕ :=
  #{v : Fin 4 | #{w : Fin 4 | c4Arc c v w = true} = a ∧
    #{u : Fin 4 | c4Arc c u v = true} = b}

private def hasOneOneArcBool (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  decide (∃ u v : Fin 4,
    #{w : Fin 4 | c4Arc c u w = true} = 1 ∧ #{x : Fin 4 | c4Arc c x u = true} = 1 ∧
    #{w : Fin 4 | c4Arc c v w = true} = 1 ∧ #{x : Fin 4 | c4Arc c x v = true} = 1 ∧
    c4Arc c u v = true)

private theorem degCountBool_eq (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) (a b : ℕ) :
    degCountBool c a b = degPairCount (c4FromCode c) a b := by
  simp only [degCountBool, degPairCount, Digraph.outDegree_eq_card_filter,
    Digraph.inDegree_eq_card_filter]
  congr! 2

private theorem hasOneOneArcBool_eq (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    hasOneOneArcBool c = true ↔ hasDegOneOneArc (c4FromCode c) := by
  simp only [hasOneOneArcBool, decide_eq_true_eq, hasDegOneOneArc,
    Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]; rfl

private def c4Signature (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℕ × ℕ × ℕ × ℕ × ℕ × Bool :=
  (degCountBool c 0 2, degCountBool c 1 1, degCountBool c 1 2,
    degCountBool c 2 0, degCountBool c 2 1, hasOneOneArcBool c)

private theorem c4Signature_eq_of_iso {i j : Fin 10}
    (φ : (c4Representative i).Iso (c4Representative j)) :
    c4Signature (repCode i) = c4Signature (repCode j) := by
  rw [c4Representative_eq_c4FromCode i, c4Representative_eq_c4FromCode j] at φ
  simp only [c4Signature, Prod.mk.injEq, degCountBool_eq]
  refine ⟨degPairCount_iso φ 0 2, degPairCount_iso φ 1 1, degPairCount_iso φ 1 2,
    degPairCount_iso φ 2 0, degPairCount_iso φ 2 1, ?_⟩
  rw [Bool.eq_iff_iff, hasOneOneArcBool_eq, hasOneOneArcBool_eq]
  exact hasDegOneOneArc_iff_of_iso φ

private def expectedSignature : Fin 10 → ℕ × ℕ × ℕ × ℕ × ℕ × Bool
  | 0 => (0, 0, 2, 0, 2, false)
  | 1 => (0, 0, 2, 1, 0, false)
  | 2 => (2, 0, 0, 2, 0, false)
  | 3 => (1, 2, 0, 1, 0, true)
  | 4 => (0, 1, 2, 1, 0, false)
  | 5 => (1, 1, 0, 0, 2, false)
  | 6 => (1, 2, 0, 1, 0, false)
  | 7 => (1, 0, 1, 1, 1, false)
  | 8 => (1, 0, 0, 0, 2, false)
  | 9 => (0, 0, 0, 0, 0, false)

private theorem c4Signature_repCode (i : Fin 10) :
    c4Signature (repCode i) = expectedSignature i := by fin_cases i <;> decide

private theorem expectedSignature_injective : Injective expectedSignature := by
  intro i j hij; revert i j hij; decide

/-- The ten 4-cycle `2-qBMG` representatives are pairwise non-isomorphic. -/
theorem not_iso_c4Representative {i j : Fin 10} (hij : i ≠ j) :
    ¬ Nonempty ((c4Representative i).Iso (c4Representative j)) := by
  rintro ⟨φ⟩
  have hsig := c4Signature_eq_of_iso φ
  rw [c4Signature_repCode i, c4Signature_repCode j] at hsig
  exact hij (expectedSignature_injective hsig)

end RealizabilityAndDistinctness

section Classification

private noncomputable def edgeCode (D : Digraph (Fin 4)) (u v : Fin 4) : Fin 3 := by
  classical
  exact if D.Adj u v then (if D.Adj v u then 2 else 0) else 1

private noncomputable def codeOfC4 (D : Digraph (Fin 4)) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  (edgeCode D 0 1, edgeCode D 1 2, edgeCode D 2 3, edgeCode D 3 0)

private theorem c4FromCode_codeOfC4 {D : Digraph (Fin 4)} (hloop : D.IsLoopless)
    (hC4 : D.toSimpleGraphInclusive = cycleGraph 4) :
    c4FromCode (codeOfC4 D) = D := by
  classical
  have hedge : ∀ {u v : Fin 4}, (cycleGraph 4).Adj u v → D.Adj u v ∨ D.Adj v u := fun huv ↦
    (toSimpleGraphInclusive_adj_iff hloop).mp (hC4 ▸ huv)
  have h01 := hedge (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := hedge (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := hedge (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := hedge (by decide : (cycleGraph 4).Adj 3 0)
  ext x y; change c4Arc (codeOfC4 D) x y = true ↔ D.Adj x y
  by_cases hxy : (cycleGraph 4).Adj x y
  · rcases cycleGraph4_adj_iff_succ.mp hxy with rfl | rfl
    · fin_cases x <;> simp [codeOfC4, c4Arc, edgeCode] <;> split_ifs <;> simp_all
    · fin_cases y <;> simp [codeOfC4, c4Arc, edgeCode] <;> split_ifs <;> simp_all
  · rw [c4Arc_false_of_not_cycleGraph4_adj _ hxy, Bool.false_eq_true, false_iff]
    intro hadj; exact hxy (hC4 ▸ (toSimpleGraphInclusive_adj_iff hloop).mpr (.inl hadj))

private def d4Fun : Fin 8 → Fin 4 → Fin 4
  | 0 => fun x ↦ x | 1 => fun x ↦ x + 1 | 2 => fun x ↦ x + 2 | 3 => fun x ↦ x + 3
  | 4 => fun x ↦ 0 - x | 5 => fun x ↦ 1 - x | 6 => fun x ↦ 2 - x | 7 => fun x ↦ 3 - x

private def d4Inv : Fin 8 → Fin 4 → Fin 4
  | 0 => fun x ↦ x | 1 => fun x ↦ x + 3 | 2 => fun x ↦ x + 2 | 3 => fun x ↦ x + 1
  | 4 => fun x ↦ 0 - x | 5 => fun x ↦ 1 - x | 6 => fun x ↦ 2 - x | 7 => fun x ↦ 3 - x

private theorem d4Inv_d4Fun : ∀ (p : Fin 8) (x : Fin 4), d4Inv p (d4Fun p x) = x := by decide
private theorem d4Fun_d4Inv : ∀ (p : Fin 8) (x : Fin 4), d4Fun p (d4Inv p x) = x := by decide

private theorem cycleGraph4_d4Fun_iff :
    ∀ (p : Fin 8) (x y : Fin 4),
      (cycleGraph 4).Adj (d4Fun p x) (d4Fun p y) ↔ (cycleGraph 4).Adj x y := by decide

private def d4Perm (p : Fin 8) : Equiv.Perm (Fin 4) where
  toFun := d4Fun p
  invFun := d4Inv p
  left_inv := d4Inv_d4Fun p
  right_inv := d4Fun_d4Inv p

private def isD4IsoBool (c₁ c₂ : Fin 3 × Fin 3 × Fin 3 × Fin 3) (p : Fin 8) : Bool :=
  (List.finRange 4).all fun u ↦
    (c4Arc c₁ u (u + 1) == c4Arc c₂ (d4Fun p u) (d4Fun p (u + 1))) &&
    (c4Arc c₁ (u + 1) u == c4Arc c₂ (d4Fun p (u + 1)) (d4Fun p u))

private theorem nonempty_iso_of_isD4IsoBool {c₁ c₂ : Fin 3 × Fin 3 × Fin 3 × Fin 3} {p : Fin 8}
    (hp : isD4IsoBool c₁ c₂ p = true) : Nonempty ((c4FromCode c₁).Iso (c4FromCode c₂)) := by
  simp only [isD4IsoBool, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq] at hp
  refine ⟨⟨d4Perm p, ?_⟩⟩
  intro x y; change c4Arc c₂ (d4Fun p x) (d4Fun p y) = true ↔ c4Arc c₁ x y = true
  by_cases hxy : (cycleGraph 4).Adj x y
  · rcases cycleGraph4_adj_iff_succ.mp hxy with rfl | rfl
    · rw [(hp x).1]
    · rw [(hp y).2]
  · have hpxy : ¬ (cycleGraph 4).Adj (d4Fun p x) (d4Fun p y) := by rwa [cycleGraph4_d4Fun_iff]
    rw [c4Arc_false_of_not_cycleGraph4_adj c₁ hxy, c4Arc_false_of_not_cycleGraph4_adj c₂ hpxy]

private def hasRepIsoBool (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  (List.finRange 10).any fun i ↦ (List.finRange 8).any fun p ↦ isD4IsoBool c (repCode i) p

private theorem isC4BitransitiveBool_imp_hasRepIsoBool :
    ∀ a b c d : Fin 3,
      isC4BitransitiveBool (a, b, c, d) = true → hasRepIsoBool (a, b, c, d) = true := by decide

private theorem exists_iso_c4Representative_of_fin4 {D : Digraph (Fin 4)} (hD : IsTwoQBMG D)
    (hC4 : D.toSimpleGraphInclusive = cycleGraph 4) :
    ∃ i : Fin 10, Nonempty (D.Iso (c4Representative i)) := by
  have heq : c4FromCode (codeOfC4 D) = D := c4FromCode_codeOfC4 hD.isLoopless hC4
  have hD' : IsTwoQBMG (c4FromCode (codeOfC4 D)) := heq.symm ▸ hD
  have hbitrBool : isC4BitransitiveBool (codeOfC4 D) = true := by
    rw [isC4BitransitiveBool_eq_true_iff]; intro u
    exact ⟨fun h₁ h₂ h₃ ↦ hD'.isBitransitive h₁ h₂ h₃,
      fun h₁ h₂ h₃ ↦ hD'.isBitransitive h₁ h₂ h₃⟩
  have hhas := isC4BitransitiveBool_imp_hasRepIsoBool
    (codeOfC4 D).1 (codeOfC4 D).2.1 (codeOfC4 D).2.2.1 (codeOfC4 D).2.2.2 hbitrBool
  simp only [hasRepIsoBool, List.any_eq_true, List.mem_finRange, true_and] at hhas
  rcases hhas with ⟨i, p, hp⟩
  refine ⟨i, ?_⟩; rw [← heq, c4Representative_eq_c4FromCode i]
  exact nonempty_iso_of_isD4IsoBool hp

/-- Every `2-qBMG` on an arbitrary vertex type `V` whose inclusive underlying simple graph is
isomorphic to `cycleGraph 4` is isomorphic to a unique representative `c4Representative i`
(`i : Fin 10`). -/
theorem existsUnique_iso_c4Representative {V : Type*} {D : Digraph V} (hD : IsTwoQBMG D)
    (hC4 : Nonempty (D.toSimpleGraphInclusive ≃g cycleGraph 4)) :
    ∃! i : Fin 10, Nonempty (D.Iso (c4Representative i)) := by
  obtain ⟨e⟩ := hC4
  let D' : Digraph (Fin 4) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  let φ : D.Iso D' :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by intro u v; simp [D'] }
  have hD' : IsTwoQBMG D' := (isTwoQBMG_iff_of_iso φ).mp hD
  have hC4' : D'.toSimpleGraphInclusive = cycleGraph 4 := by
    ext u v; rw [toSimpleGraphInclusive_adj_iff hD'.isLoopless]
    change (D.Adj (e.symm u) (e.symm v) ∨ D.Adj (e.symm v) (e.symm u)) ↔
      (cycleGraph 4).Adj u v
    rw [← toSimpleGraphInclusive_adj_iff hD.isLoopless]
    have hmap := e.map_rel_iff (a := e.symm u) (b := e.symm v)
    simpa only [RelIso.apply_symm_apply] using hmap.symm
  obtain ⟨i, ⟨ψ⟩⟩ := exists_iso_c4Representative_of_fin4 hD' hC4'
  refine ⟨i, ⟨φ.trans ψ⟩, fun j ⟨ψj⟩ ↦ ?_⟩
  by_contra hji; exact not_iso_c4Representative hji ⟨ψj.symm.trans (φ.trans ψ)⟩

/-- Specialization of `existsUnique_iso_c4Representative` to digraphs on `Fin 4` whose inclusive
underlying simple graph equals `cycleGraph 4`. -/
theorem existsUnique_iso_c4Representative_of_eq {D : Digraph (Fin 4)} (hD : IsTwoQBMG D)
    (hC4 : D.toSimpleGraphInclusive = cycleGraph 4) :
    ∃! i : Fin 10, Nonempty (D.Iso (c4Representative i)) :=
  existsUnique_iso_c4Representative hD ⟨hC4 ▸ SimpleGraph.Iso.refl⟩

/-- A digraph `D` is a `2-qBMG` with inclusive underlying simple graph isomorphic to `cycleGraph 4`
if and only if `D` is isomorphic to a unique representative `c4Representative i` (`i : Fin 10`). -/
theorem isTwoQBMG_and_iso_cycleGraph_four_iff {V : Type*} {D : Digraph V} :
    IsTwoQBMG D ∧ Nonempty (D.toSimpleGraphInclusive ≃g cycleGraph 4) ↔
      ∃! i : Fin 10, Nonempty (D.Iso (c4Representative i)) := by
  refine ⟨fun ⟨hD, hC4⟩ ↦ existsUnique_iso_c4Representative hD hC4, fun ⟨i, ⟨φ⟩, _⟩ ↦ ?_⟩
  refine ⟨(isTwoQBMG_iff_of_iso φ).mpr (isTwoQBMG_c4Representative i), ?_⟩
  have h := toSimpleGraphInclusiveIso φ
  rw [c4Representative_toSimpleGraphInclusive i] at h; exact ⟨h⟩

end Classification

end Papers.arxiv_2408_09997
