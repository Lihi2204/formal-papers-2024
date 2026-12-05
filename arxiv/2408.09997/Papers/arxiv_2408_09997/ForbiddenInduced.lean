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

public import Papers.arxiv_2408_09997.Defs
public import PaperLib.Combinatorics.Domination.Biclique

import Mathlib.Tactic.FinCases

/-!
# Forbidden Induced Paths, Odd Cycles, Three-Vertex Digraphs, and Reciprocal Cographs

Forbidden induced subgraphs of the inclusive underlying undirected graph `D.toSimpleGraphInclusive`
of a `2-qBMG` (`IsTwoQBMG D`) and a reciprocal `2-BMG` (`IsReciprocalTwoBMG D`) from Sections 1
and 3 of Annachiara Korchmaros, *Forbidden paths and cycles in the undirected underlying graph of a
2-quasi best match graph* (`arXiv:2408.09997v1`), under standard Lean axioms.

## Main declarations

- **Forbidden `P₆`, `C₆`, and odd cycles**: `IsTwoQBMG.not_hasInducedPath_six`,
  `IsTwoQBMG.not_hasInducedPath_of_six_le`, `IsTwoQBMG.not_hasInducedCycle_six`,
  `IsTwoQBMG.not_hasInducedCycle_odd`, `IsTwoQBMG.isC3C5Free`,
  `IsTwoQBMG.not_hasInducedCycle_three`, `IsTwoQBMG.not_hasInducedCycle_five`.
- **Three-vertex `2-qBMG`s and `P₃` classification**: `isTwoQBMG_of_card_le_three`,
  `isTwoQBMG_of_card_eq_three`, `isTwoQBMG_fin_three`, `p3_1`–`p3_6`, `p3Representative`,
  `toSimpleGraphInclusive_p3Representative`, `isTwoQBMG_p3Representative`,
  `p3Representative_nonempty_iso_iff`, `isLoopless_and_iso_pathGraph_three_iff`,
  `existsUnique_iso_p3Representative_of_iso_pathGraph`, `existsUnique_iso_p3Representative`.
- **Reciprocal `2-BMG` cographs**: `IsTwoQBMG.not_hasInducedPath_four_of_isSymmetric`,
  `IsReciprocalTwoBMG.isCograph`.

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`): Section 1 (line 105)
  and Section 3 (, lines 164–196, 251–269).

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

/-! ### 1. Forbidden Induced Paths `P₆` and Cycles `C₆` and `C_{2m+3}` -/

section ForbiddenPathsAndCycles

variable {V : Type*}

private theorem not_six_path_pattern {D : Digraph V} (h : IsTwoQBMG D)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : D.toSimpleGraphInclusive.Adj v₀ v₁)
    (h12 : D.toSimpleGraphInclusive.Adj v₁ v₂)
    (h23 : D.toSimpleGraphInclusive.Adj v₂ v₃)
    (h34 : D.toSimpleGraphInclusive.Adj v₃ v₄)
    (h45 : D.toSimpleGraphInclusive.Adj v₄ v₅)
    (hn03 : ¬ D.toSimpleGraphInclusive.Adj v₀ v₃)
    (hn14 : ¬ D.toSimpleGraphInclusive.Adj v₁ v₄)
    (hn25 : ¬ D.toSimpleGraphInclusive.Adj v₂ v₅) : False := by
  have hadj : ∀ {u v : V}, D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v ∨ D.Adj v u :=
    fun {_ _} ↦ toSimpleGraphInclusive_adj_iff h.isLoopless
  have ⟨hn03', hn30'⟩ : ¬ D.Adj v₀ v₃ ∧ ¬ D.Adj v₃ v₀ := by
    simpa [hadj, not_or] using hn03
  have ⟨hn14', hn41'⟩ : ¬ D.Adj v₁ v₄ ∧ ¬ D.Adj v₄ v₁ := by
    simpa [hadj, not_or] using hn14
  have ⟨hn25', hn52'⟩ : ¬ D.Adj v₂ v₅ ∧ ¬ D.Adj v₅ v₂ := by
    simpa [hadj, not_or] using hn25
  rcases hadj.mp h01 with d01 | d10 <;> rcases hadj.mp h12 with d12 | d21
  · -- Case (ii): `D.Adj v₀ v₁ ∧ D.Adj v₁ v₂`
    rcases hadj.mp h23 with d23 | d32
    · exact hn03' (h.isBitransitive d01 d12 d23)
    · exact (h.adj_or_adj_of_n1 d01 d12 d32).elim hn03' hn30'
  · -- Case (i): `D.Adj v₀ v₁ ∧ D.Adj v₂ v₁`
    have d23 : D.Adj v₂ v₃ := by
      rcases hadj.mp h23 with d23 | d32
      · exact d23
      · exact False.elim ((h.adj_or_adj_of_n1 d32 d21 d01).elim hn30' hn03')
    have d43 : D.Adj v₄ v₃ := by
      rcases hadj.mp h34 with d34 | d43
      · rcases hadj.mp h45 with d45 | d54
        · exact False.elim (hn25' (h.isBitransitive d23 d34 d45))
        · exact False.elim ((h.adj_or_adj_of_n1 d23 d34 d54).elim hn25' hn52')
      · exact d43
    have d45 : D.Adj v₄ v₅ := by
      rcases hadj.mp h45 with d45 | d54
      · exact d45
      · exact False.elim ((h.adj_or_adj_of_n1 d54 d43 d23).elim hn52' hn25')
    exact hn25' (h.adj_of_n3 d23 d43 d21 hn41' d45)
  · -- Case (iii): `D.Adj v₁ v₀ ∧ D.Adj v₁ v₂`
    have d23 : D.Adj v₂ v₃ := by
      rcases hadj.mp h23 with d23 | d32
      · exact d23
      · have d43 : D.Adj v₄ v₃ := by
          rcases hadj.mp h34 with d34 | d43
          · exact False.elim (hn14' (h.adj_of_n3 d12 d32 d10 hn30' d34))
          · exact d43
        exact False.elim ((h.adj_or_adj_of_n1 d43 d32 d12).elim hn41' hn14')
    rcases hadj.mp h34 with d34 | d43
    · exact hn14' (h.isBitransitive d12 d23 d34)
    · exact (h.adj_or_adj_of_n1 d12 d23 d43).elim hn14' hn41'
  · -- Case (iv): `D.Adj v₁ v₀ ∧ D.Adj v₂ v₁`
    have d23 : D.Adj v₂ v₃ := by
      rcases hadj.mp h23 with d23 | d32
      · exact d23
      · exact False.elim (hn30' (h.isBitransitive d32 d21 d10))
    have d34 : D.Adj v₃ v₄ := by
      rcases hadj.mp h34 with d34 | d43
      · exact d34
      · have d54 : D.Adj v₅ v₄ := by
          rcases hadj.mp h45 with d45 | d54
          · exact False.elim (hn25' (h.adj_of_n3 d23 d43 d21 hn41' d45))
          · exact d54
        exact False.elim ((h.adj_or_adj_of_n1 d54 d43 d23).elim hn52' hn25')
    rcases hadj.mp h45 with d45 | d54
    · exact hn25' (h.isBitransitive d23 d34 d45)
    · exact (h.adj_or_adj_of_n1 d23 d34 d54).elim hn25' hn52'

/-- The inclusive underlying undirected graph of every `2-qBMG` is `P₆`-free. -/
theorem IsTwoQBMG.not_hasInducedPath_six {D : Digraph V} (h : IsTwoQBMG D) :
    ¬ D.toSimpleGraphInclusive.HasInducedPath 6 := by
  rintro ⟨f⟩
  have adj : ∀ i j : Fin 6, (pathGraph 6).Adj i j →
      D.toSimpleGraphInclusive.Adj (f i) (f j) := fun _ _ hij ↦ f.map_adj_iff.mpr hij
  have nadj : ∀ i j : Fin 6, ¬ (pathGraph 6).Adj i j →
      ¬ D.toSimpleGraphInclusive.Adj (f i) (f j) := fun _ _ hij ↦ mt f.map_adj_iff.mp hij
  exact not_six_path_pattern h
    (adj 0 1 (by simp [pathGraph_adj]))
    (adj 1 2 (by simp [pathGraph_adj]))
    (adj 2 3 (by simp [pathGraph_adj]))
    (adj 3 4 (by simp [pathGraph_adj]))
    (adj 4 5 (by simp [pathGraph_adj]))
    (nadj 0 3 (by simp [pathGraph_adj]))
    (nadj 1 4 (by simp [pathGraph_adj]))
    (nadj 2 5 (by simp [pathGraph_adj]))

/-- Consequently, the inclusive underlying undirected graph of any `2-qBMG` is `Pₖ`-free for
every `k ≥ 6`. -/
theorem IsTwoQBMG.not_hasInducedPath_of_six_le {D : Digraph V} (h : IsTwoQBMG D)
    {k : ℕ} (hk : 6 ≤ k) : ¬ D.toSimpleGraphInclusive.HasInducedPath k :=
  SimpleGraph.not_hasInducedPath_of_le hk h.not_hasInducedPath_six

/-- The inclusive underlying undirected graph of any `2-qBMG` is `C₆`-free. -/
theorem IsTwoQBMG.not_hasInducedCycle_six {D : Digraph V} (h : IsTwoQBMG D) :
    ¬ D.toSimpleGraphInclusive.HasInducedCycle 6 := by
  rintro ⟨f⟩
  have adj : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
      D.toSimpleGraphInclusive.Adj (f i) (f j) := fun _ _ hij ↦ f.map_adj_iff.mpr hij
  have nadj : ∀ i j : Fin 6, ¬ (cycleGraph 6).Adj i j →
      ¬ D.toSimpleGraphInclusive.Adj (f i) (f j) := fun _ _ hij ↦ mt f.map_adj_iff.mp hij
  exact not_six_path_pattern h
    (adj 0 1 (by rw [cycleGraph_adj]; decide))
    (adj 1 2 (by rw [cycleGraph_adj]; decide))
    (adj 2 3 (by rw [cycleGraph_adj]; decide))
    (adj 3 4 (by rw [cycleGraph_adj]; decide))
    (adj 4 5 (by rw [cycleGraph_adj]; decide))
    (nadj 0 3 (by rw [cycleGraph_adj]; decide))
    (nadj 1 4 (by rw [cycleGraph_adj]; decide))
    (nadj 2 5 (by rw [cycleGraph_adj]; decide))

/-- Since a `2-qBMG` is bipartite, its inclusive underlying undirected graph has no induced odd
cycle `C_{2m+3}`. -/
theorem IsTwoQBMG.not_hasInducedCycle_odd {D : Digraph V} (h : IsTwoQBMG D) (m : ℕ) :
    ¬ D.toSimpleGraphInclusive.HasInducedCycle (2 * m + 3) :=
  h.isBipartite.not_hasInducedCycle_odd m

/-- In particular, the inclusive underlying undirected graph of any `2-qBMG` is `{C₃, C₅}`-free. -/
theorem IsTwoQBMG.isC3C5Free {D : Digraph V} (h : IsTwoQBMG D) :
    D.toSimpleGraphInclusive.IsC3C5Free :=
  h.isBipartite.isC3C5Free

/-- The inclusive underlying undirected graph of any `2-qBMG` is `C₃`-free. -/
theorem IsTwoQBMG.not_hasInducedCycle_three {D : Digraph V} (h : IsTwoQBMG D) :
    ¬ D.toSimpleGraphInclusive.HasInducedCycle 3 :=
  h.not_hasInducedCycle_odd 0

/-- The inclusive underlying undirected graph of any `2-qBMG` is `C₅`-free. -/
theorem IsTwoQBMG.not_hasInducedCycle_five {D : Digraph V} (h : IsTwoQBMG D) :
    ¬ D.toSimpleGraphInclusive.HasInducedCycle 5 :=
  h.not_hasInducedCycle_odd 1

end ForbiddenPathsAndCycles

/-! ### 2. Three-Vertex Bipartite Digraphs and the Six `P₃` Representatives -/

section ThreeVerticesAndP3

private theorem not_card_le_three_of_four_ne {V : Type*} [Finite V] (hcard : Nat.card V ≤ 3)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  let f : Fin 4 → V
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  have hfinj : Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;> try rfl
    all_goals exfalso; subst hij; simp_all
  cases nonempty_fintype V
  have hle : Fintype.card (Fin 4) ≤ Fintype.card V := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
  omega

/-- Every loopless bipartite digraph on at most three vertices is a `2-qBMG`. -/
theorem isTwoQBMG_of_card_le_three {V : Type*} [Finite V] {D : Digraph V}
    (hcard : Nat.card V ≤ 3) (hloop : D.IsLoopless)
    (hbip : D.toSimpleGraphInclusive.IsBipartite) : IsTwoQBMG D := by
  obtain ⟨c, hc⟩ := isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨hloop, hbip⟩
  refine isTwoQBMG_of_bool_coloring c (fun u v huv ↦ hc huv) ?_ ?_ ?_
  · intro u t w v hut htw hvw
    by_cases huw : u = w
    · exact .inr (huw ▸ hvw)
    · by_cases htv : t = v
      · exact .inl (htv ▸ hut)
      · exfalso
        have hcut : c u ≠ c t := hc hut
        have hctw : c t ≠ c w := hc htw
        have hcvw : c v ≠ c w := hc hvw
        have hcuw : c u = c w := by
          revert hcut hctw; cases c u <;> cases c t <;> cases c w <;> decide
        have hctv : c t = c v := by
          revert hctw hcvw; cases c t <;> cases c w <;> cases c v <;> decide
        exact not_card_le_three_of_four_ne hcard huw
          (fun h ↦ hcut (h ▸ rfl)) (fun h ↦ hcut (hctv ▸ h ▸ rfl))
          (fun h ↦ hctw (h ▸ rfl)) (fun h ↦ hcvw (h ▸ rfl)) htv
  · intro u v w t huv hvw hwt
    by_cases huw : u = w
    · exact huw ▸ hwt
    · by_cases hvt : v = t
      · exact hvt ▸ huv
      · exfalso
        have hcuv : c u ≠ c v := hc huv
        have hcvw : c v ≠ c w := hc hvw
        have hcwt : c w ≠ c t := hc hwt
        have hcuw : c u = c w := by
          revert hcuv hcvw; cases c u <;> cases c v <;> cases c w <;> decide
        have hcvt : c v = c t := by
          revert hcvw hcwt; cases c v <;> cases c w <;> cases c t <;> decide
        exact not_card_le_three_of_four_ne hcard huw
          (fun h ↦ hcuv (h ▸ rfl)) (fun h ↦ hcuv (hcvt ▸ h ▸ rfl))
          (fun h ↦ hcvw (h ▸ rfl)) (fun h ↦ hcwt (h ▸ rfl)) hvt
  · intro u v w huw hvw
    by_cases huv : u = v
    · exact .inl fun _ hy ↦ huv ▸ hy
    · refine .inl fun y huy ↦ ?_
      by_cases hyw : y = w
      · exact hyw ▸ hvw
      · exfalso
        have hcuw : c u ≠ c w := hc huw
        have hcvw : c v ≠ c w := hc hvw
        have hcuy : c u ≠ c y := hc huy
        have hcuv : c u = c v := by
          revert hcuw hcvw; cases c u <;> cases c w <;> cases c v <;> decide
        exact not_card_le_three_of_four_ne hcard huv
          (fun h ↦ hcuw (h ▸ rfl)) (fun h ↦ hcuy (h ▸ rfl))
          (fun h ↦ hcvw (h ▸ rfl)) (fun h ↦ hcuy (hcuv ▸ h ▸ rfl)) (Ne.symm hyw)

/-- Every loopless bipartite digraph on a 3-element `Fintype` is a `2-qBMG`. -/
theorem isTwoQBMG_of_card_eq_three {V : Type*} [Fintype V] {D : Digraph V}
    (hcard : Fintype.card V = 3) (hloop : D.IsLoopless)
    (hbip : D.toSimpleGraphInclusive.IsBipartite) : IsTwoQBMG D :=
  isTwoQBMG_of_card_le_three (by rw [Nat.card_eq_fintype_card, hcard]) hloop hbip

/-- Every loopless bipartite digraph on `Fin 3` is a `2-qBMG`. -/
theorem isTwoQBMG_fin_three {D : Digraph (Fin 3)} (hloop : D.IsLoopless)
    (hbip : D.toSimpleGraphInclusive.IsBipartite) : IsTwoQBMG D :=
  isTwoQBMG_of_card_eq_three (Fintype.card_fin 3) hloop hbip

/-- First `P₃` `2-qBMG` representative on `Fin 3`: directed path `0 → 1 → 2`. -/
def p3_1 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Definitional expansion of `p3_1`. -/
theorem p3_1_def : p3_1 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := by rfl

/-- Adjacency characterization for `p3_1`. -/
@[simp, grind =]
theorem p3_1_adj (u v : Fin 3) :
    p3_1.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := ⟨id, id⟩

/-- Second `P₃` `2-qBMG` representative on `Fin 3`: `0 → 1 ← 2`. -/
def p3_2 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)

/-- Definitional expansion of `p3_2`. -/
theorem p3_2_def : p3_2 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩ := by rfl

/-- Adjacency characterization for `p3_2`. -/
@[simp, grind =]
theorem p3_2_adj (u v : Fin 3) :
    p3_2.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := ⟨id, id⟩

/-- Third `P₃` `2-qBMG` representative on `Fin 3`: `0 ↔ 1 ← 2`. -/
def p3_3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1)

/-- Definitional expansion of `p3_3`. -/
theorem p3_3_def :
    p3_3 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1)⟩ := by rfl

/-- Adjacency characterization for `p3_3`. -/
@[simp, grind =]
theorem p3_3_adj (u v : Fin 3) :
    p3_3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) := ⟨id, id⟩

/-- Fourth `P₃` `2-qBMG` representative on `Fin 3`: `0 ← 1 → 2`. -/
def p3_4 : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)

/-- Definitional expansion of `p3_4`. -/
theorem p3_4_def : p3_4 = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := by rfl

/-- Adjacency characterization for `p3_4`. -/
@[simp, grind =]
theorem p3_4_adj (u v : Fin 3) :
    p3_4.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := ⟨id, id⟩

/-- Fifth `P₃` `2-qBMG` representative on `Fin 3`: `0 ← 1 ↔ 2`. -/
def p3_5 : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional expansion of `p3_5`. -/
theorem p3_5_def :
    p3_5 = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := by rfl

/-- Adjacency characterization for `p3_5`. -/
@[simp, grind =]
theorem p3_5_adj (u v : Fin 3) :
    p3_5.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := ⟨id, id⟩

/-- Sixth `P₃` `2-qBMG` representative on `Fin 3`: symmetric path `0 ↔ 1 ↔ 2`. -/
def p3_6 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional expansion of `p3_6`. -/
theorem p3_6_def :
    p3_6 =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := by
  rfl

/-- Adjacency characterization for `p3_6`. -/
@[simp, grind =]
theorem p3_6_adj (u v : Fin 3) :
    p3_6.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := ⟨id, id⟩

/-- Indexed family of the six non-isomorphic `2-qBMG`s on `Fin 3` whose underlying undirected
graph is `pathGraph 3`. -/
def p3Representative : Fin 6 → Digraph (Fin 3)
  | 0 => p3_1
  | 1 => p3_2
  | 2 => p3_3
  | 3 => p3_4
  | 4 => p3_5
  | 5 => p3_6

/-- Definitional expansion of `p3Representative`. -/
theorem p3Representative_def :
    p3Representative = fun
      | 0 => p3_1
      | 1 => p3_2
      | 2 => p3_3
      | 3 => p3_4
      | 4 => p3_5
      | 5 => p3_6 := by
  rfl

/-- `p3Representative 0` is `p3_1`. -/
@[simp] theorem p3Representative_zero : p3Representative 0 = p3_1 := by rfl

/-- `p3Representative 1` is `p3_2`. -/
@[simp] theorem p3Representative_one : p3Representative 1 = p3_2 := by rfl

/-- `p3Representative 2` is `p3_3`. -/
@[simp] theorem p3Representative_two : p3Representative 2 = p3_3 := by rfl

/-- `p3Representative 3` is `p3_4`. -/
@[simp] theorem p3Representative_three : p3Representative 3 = p3_4 := by rfl

/-- `p3Representative 4` is `p3_5`. -/
@[simp] theorem p3Representative_four : p3Representative 4 = p3_5 := by rfl

/-- `p3Representative 5` is `p3_6`. -/
@[simp] theorem p3Representative_five : p3Representative 5 = p3_6 := by rfl

private theorem isBipartite_pathGraph_three : (pathGraph 3).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun i ↦ if i = 1 then (1 : Fin 2) else 0) fun {u v} h ↦ ?_⟩
  rw [pathGraph_adj] at h; fin_cases u <;> fin_cases v <;> simp_all

/-- Each `p3Representative i` has inclusive underlying undirected graph equal to `pathGraph 3`. -/
theorem toSimpleGraphInclusive_p3Representative (i : Fin 6) :
    (p3Representative i).toSimpleGraphInclusive = pathGraph 3 := by
  ext u v
  change (SimpleGraph.fromRel (p3Representative i).Adj).Adj u v ↔ (pathGraph 3).Adj u v
  rw [SimpleGraph.fromRel_adj, pathGraph_adj]
  fin_cases i <;> fin_cases u <;> fin_cases v <;> simp

/-- Each `p3Representative i` has inclusive underlying undirected graph isomorphic to
`pathGraph 3`. -/
theorem nonempty_toSimpleGraphInclusive_p3Representative_iso_pathGraph (i : Fin 6) :
    Nonempty ((p3Representative i).toSimpleGraphInclusive ≃g pathGraph 3) := by
  rw [toSimpleGraphInclusive_p3Representative]; exact ⟨SimpleGraph.Iso.refl⟩

/-- Each `p3Representative i` is a `2-qBMG`. -/
theorem isTwoQBMG_p3Representative (i : Fin 6) : IsTwoQBMG (p3Representative i) := by
  refine isTwoQBMG_fin_three (Digraph.isLoopless_iff.mpr fun v hv ↦ ?_) ?_
  · fin_cases i <;> fin_cases v <;> simp at hv
  · rw [toSimpleGraphInclusive_p3Representative]; exact isBipartite_pathGraph_three

private theorem fin3_perm_cases (φ : Fin 3 ≃ Fin 3) (h1 : φ 1 = 1) :
    (φ 0 = 0 ∧ φ 2 = 2) ∨ (φ 0 = 2 ∧ φ 2 = 0) := by
  have h01 : φ 0 ≠ 1 := fun h ↦ absurd (φ.injective (h.trans h1.symm)) (by decide)
  have h21 : φ 2 ≠ 1 := fun h ↦ absurd (φ.injective (h.trans h1.symm)) (by decide)
  have h02 : φ 0 ≠ φ 2 := φ.injective.ne (by decide)
  rcases (show φ 0 = 0 ∨ φ 0 = 1 ∨ φ 0 = 2 by generalize φ 0 = a; fin_cases a <;> decide) with
      h0 | h0 | h0 <;>
    rcases (show φ 2 = 0 ∨ φ 2 = 1 ∨ φ 2 = 2 by generalize φ 2 = b; fin_cases b <;> decide) with
      h2 | h2 | h2 <;> simp_all

/-- The six representatives `p3Representative 0` through `p3Representative 5` are pairwise
non-isomorphic. -/
theorem p3Representative_nonempty_iso_iff (i j : Fin 6) :
    Nonempty ((p3Representative i).Iso (p3Representative j)) ↔ i = j := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hij ↦ hij ▸ ⟨RelIso.refl _⟩⟩
  have hφ_adj : ∀ a b : Fin 3, (pathGraph 3).Adj (φ a) (φ b) ↔ (pathGraph 3).Adj a b := fun a b ↦ by
    have h := (toSimpleGraphInclusiveIso φ).map_adj_iff (v := a) (w := b)
    simpa only [toSimpleGraphInclusiveIso_apply, toSimpleGraphInclusive_p3Representative] using h
  have hφ1 : φ 1 = 1 := by
    have h01 : (pathGraph 3).Adj (φ 0) (φ 1) := (hφ_adj 0 1).mpr (by simp [pathGraph_adj])
    have h21 : (pathGraph 3).Adj (φ 2) (φ 1) := (hφ_adj 2 1).mpr (by simp [pathGraph_adj])
    have h02 : φ 0 ≠ φ 2 := φ.injective.ne (by decide)
    rw [pathGraph_adj] at h01 h21
    generalize φ 0 = a at h01 h02; generalize φ 2 = c at h21 h02; generalize φ 1 = b at h01 h21
    fin_cases b <;> fin_cases a <;> fin_cases c <;> simp_all
  have hm01 := φ.map_rel_iff (a := 0) (b := 1)
  have hm10 := φ.map_rel_iff (a := 1) (b := 0)
  have hm12 := φ.map_rel_iff (a := 1) (b := 2)
  have hm21 := φ.map_rel_iff (a := 2) (b := 1)
  rcases fin3_perm_cases φ.toEquiv hφ1 with ⟨hφ0, hφ2⟩ | ⟨hφ0, hφ2⟩
  · change φ 0 = 0 at hφ0; change φ 2 = 2 at hφ2
    rw [hφ0, hφ1] at hm01 hm10; rw [hφ1, hφ2] at hm12 hm21
    fin_cases i <;> fin_cases j <;> simp_all
  · change φ 0 = 2 at hφ0; change φ 2 = 0 at hφ2
    rw [hφ0, hφ1] at hm01 hm10; rw [hφ1, hφ2] at hm12 hm21
    fin_cases i <;> fin_cases j <;> simp_all

/-- Distinct indices `i ≠ j` yield non-isomorphic `p3Representative` digraphs. -/
theorem isEmpty_p3Representative_iso {i j : Fin 6} (hij : i ≠ j) :
    IsEmpty ((p3Representative i).Iso (p3Representative j)) :=
  not_nonempty_iff.mp (mt (p3Representative_nonempty_iso_iff i j).mp hij)

private def iso_of_fin3_equiv {V : Type*} {D : Digraph V} (e : V ≃ Fin 3) :
    D.Iso ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩ :=
  ⟨e, fun {_ _} ↦ by simp⟩

private theorem two_le_arcCount_of_ne {V : Type*} [Fintype V] {D : Digraph V}
    {u₁ v₁ u₂ v₂ : V} (h₁ : D.Adj u₁ v₁) (h₂ : D.Adj u₂ v₂) (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    2 ≤ D.arcCount := by
  calc 2 = ({(u₁, v₁), (u₂, v₂)} : Set (V × V)).ncard := (Set.ncard_pair hne).symm
    _ ≤ D.arcSet.ncard :=
      Set.ncard_le_ncard (Set.pair_subset_iff.mpr ⟨h₁, h₂⟩) (Set.toFinite _)
    _ = D.arcCount := D.arcCount_eq_ncard.symm

private theorem fin3_eq_or (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

private theorem fin3_exhaustive {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card; simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have hmem : x ∈ ({a, b, c} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hmem

private theorem fin3_graph_adj_cases {G : SimpleGraph (Fin 3)} {x y : Fin 3} (hxy : G.Adj x y) :
    (G.Adj 0 1 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
    (G.Adj 0 2 ∧ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0))) ∨
    (G.Adj 1 2 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) := by
  rcases fin3_eq_or x with rfl | rfl | rfl <;> rcases fin3_eq_or y with rfl | rfl | rfl
  · exact False.elim (G.loopless.irrefl _ hxy)
  · exact .inl ⟨hxy, .inl ⟨rfl, rfl⟩⟩
  · exact .inr (.inl ⟨hxy, .inl ⟨rfl, rfl⟩⟩)
  · exact .inl ⟨hxy.symm, .inr ⟨rfl, rfl⟩⟩
  · exact False.elim (G.loopless.irrefl _ hxy)
  · exact .inr (.inr ⟨hxy, .inl ⟨rfl, rfl⟩⟩)
  · exact .inr (.inl ⟨hxy.symm, .inr ⟨rfl, rfl⟩⟩)
  · exact .inr (.inr ⟨hxy.symm, .inr ⟨rfl, rfl⟩⟩)
  · exact False.elim (G.loopless.irrefl _ hxy)

private theorem arcCount_le_two_of_single_edge {V : Type*} [Fintype V] {D : Digraph V}
    {u v : V} (hne : u ≠ v)
    (hsub : ∀ a b : V, D.Adj a b → (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (harc : 2 ≤ D.arcCount) :
    ∀ a b : V, D.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  classical
  have hsub_set : D.arcSet ⊆ {(u, v), (v, u)} := by
    rintro ⟨a, b⟩ hab
    rcases hsub a b (Digraph.mem_arcSet_iff.mp hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hcard_le : ({(u, v), (v, u)} : Set (V × V)).ncard ≤ D.arcSet.ncard := by
    have hp : ({(u, v), (v, u)} : Set (V × V)).ncard = 2 :=
      Set.ncard_pair fun h : (u, v) = (v, u) ↦ hne (congrArg Prod.fst h)
    rw [hp, ← Digraph.arcCount_eq_ncard]; exact harc
  have heq : D.arcSet = {(u, v), (v, u)} :=
    Set.eq_of_subset_of_ncard_le hsub_set hcard_le (Set.toFinite _)
  intro a b
  rw [← Digraph.mem_arcSet_iff (p := (a, b)), heq]
  simp [Prod.ext_iff]

/-- On a 3-vertex type `V`, a digraph `D` is loopless and bipartite with inclusive underlying
undirected graph isomorphic to `pathGraph 3` if and only if `D` is loopless, bipartite, has at
least two arcs, and is not a single symmetric edge. -/
theorem isLoopless_and_iso_pathGraph_three_iff {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) (D : Digraph V) :
    (D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ∧
        Nonempty (D.toSimpleGraphInclusive ≃g pathGraph 3)) ↔
      (D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ∧ 2 ≤ D.arcCount ∧
        ¬ (∃ u v : V, u ≠ v ∧ ∀ a b : V, D.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u))) := by
  classical
  constructor
  · rintro ⟨hloop, hbip, ⟨e⟩⟩
    refine ⟨hloop, hbip, ?_, ?_⟩
    · have hadj : ∀ {x y : V}, D.toSimpleGraphInclusive.Adj x y ↔ D.Adj x y ∨ D.Adj y x :=
        fun {_ _} ↦ toSimpleGraphInclusive_adj_iff hloop
      have h01 : D.Adj (e.symm 0) (e.symm 1) ∨ D.Adj (e.symm 1) (e.symm 0) :=
        hadj.mp (e.symm.map_adj_iff.mpr (by simp [pathGraph_adj]))
      have h12 : D.Adj (e.symm 1) (e.symm 2) ∨ D.Adj (e.symm 2) (e.symm 1) :=
        hadj.mp (e.symm.map_adj_iff.mpr (by simp [pathGraph_adj]))
      rcases h01 with a01 | a10 <;> rcases h12 with a12 | a21
      · exact two_le_arcCount_of_ne a01 a12 fun h ↦
          absurd (e.symm.injective (congrArg Prod.fst h)) (by decide)
      · exact two_le_arcCount_of_ne a01 a21 fun h ↦
          absurd (e.symm.injective (congrArg Prod.fst h)) (by decide)
      · exact two_le_arcCount_of_ne a10 a12 fun h ↦
          absurd (e.symm.injective (congrArg Prod.snd h)) (by decide)
      · exact two_le_arcCount_of_ne a10 a21 fun h ↦
          absurd (e.symm.injective (congrArg Prod.fst h)) (by decide)
    · rintro ⟨u, v, huv, hsym⟩
      have he : ∀ i : Fin 3, e.symm i = u ∨ e.symm i = v := by
        intro i
        obtain ⟨j, hij⟩ : ∃ j : Fin 3, (pathGraph 3).Adj i j := by
          fin_cases i
          · exact ⟨1, by simp [pathGraph_adj]⟩
          · exact ⟨0, by simp [pathGraph_adj]⟩
          · exact ⟨1, by simp [pathGraph_adj]⟩
        rcases (toSimpleGraphInclusive_adj_iff hloop).mp (e.symm.map_adj_iff.mpr hij) with h | h
        · rcases (hsym _ _).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        · rcases (hsym _ _).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have h0 := he 0; have h1 := he 1; have h2 := he 2
      have h01 : e.symm 0 ≠ e.symm 1 := fun h ↦ absurd (e.symm.injective h) (by decide)
      have h02 : e.symm 0 ≠ e.symm 2 := fun h ↦ absurd (e.symm.injective h) (by decide)
      have h12 : e.symm 1 ≠ e.symm 2 := fun h ↦ absurd (e.symm.injective h) (by decide)
      rcases h0 with rfl | rfl <;> rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
        simp_all
  · rintro ⟨hloop, hbip, harc, hnsym⟩
    refine ⟨hloop, hbip, ?_⟩
    let φ : V ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
    let D' : Digraph (Fin 3) := ⟨fun i j ↦ D.Adj (φ.symm i) (φ.symm j)⟩
    have isoD : D.Iso D' := iso_of_fin3_equiv φ
    have hloop' : D'.IsLoopless := isoD.isLoopless_iff.mp hloop
    have hbip' : D'.toSimpleGraphInclusive.IsBipartite :=
      (isBipartite_toSimpleGraphInclusive_iff_of_iso isoD).mp hbip
    have harc' : 2 ≤ D'.arcCount := by rwa [isoD.arcCount_eq]
    have hnsym' : ¬ ∃ u v : Fin 3, u ≠ v ∧
        ∀ a b : Fin 3, D'.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      rintro ⟨u, v, huv, h⟩
      refine hnsym ⟨φ.symm u, φ.symm v, φ.symm.injective.ne huv, fun a b ↦ ?_⟩
      simpa [D', Equiv.eq_symm_apply] using h (φ a) (φ b)
    let G := D'.toSimpleGraphInclusive
    have hntri : ¬ (G.Adj 0 1 ∧ G.Adj 1 2 ∧ G.Adj 0 2) := fun ⟨h01, h12, h02⟩ ↦
      hbip'.isC3C5Free.not_triangle h01 h12 h02.symm
    have hpath_of : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
        G.Adj a b → G.Adj b c → ¬ G.Adj a c →
        Nonempty (D.toSimpleGraphInclusive ≃g pathGraph 3) := by
      intro a b c hab hac hbc h1 h2 hn3
      have hn3' : ¬ G.Adj c a := fun h ↦ hn3 h.symm
      let g : Fin 3 → Fin 3 := ![a, b, c]
      let g' : Fin 3 → Fin 3 := fun x ↦ if x = a then 0 else if x = b then 1 else 2
      have hleft : LeftInverse g' g := fun i ↦ by
        fin_cases i <;> simp [g, g', hab.symm, hac.symm, hbc.symm]
      have hright : RightInverse g' g := fun x ↦ by
        rcases fin3_exhaustive hab hac hbc x with rfl | rfl | rfl <;>
          simp [g, g', hab.symm, hac.symm, hbc.symm]
      have hG : pathGraph 3 ≃g G :=
        { toFun := g, invFun := g', left_inv := hleft, right_inv := hright
          map_rel_iff' := by
            intro i j; rw [pathGraph_adj]
            fin_cases i <;> fin_cases j <;> simp [g, h1, h1.symm, h2, h2.symm, hn3, hn3'] }
      exact ⟨(toSimpleGraphInclusiveIso isoD).trans hG.symm⟩
    have hadj' : ∀ i j : Fin 3, D'.Adj i j → G.Adj i j :=
      fun _ _ hij ↦ (toSimpleGraphInclusive_adj_iff hloop').mpr (.inl hij)
    by_cases a01 : G.Adj 0 1 <;> by_cases a12 : G.Adj 1 2 <;> by_cases a02 : G.Adj 0 2
    · exact False.elim (hntri ⟨a01, a12, a02⟩)
    · exact hpath_of 0 1 2 (by decide) (by decide) (by decide) a01 a12 a02
    · exact hpath_of 1 0 2 (by decide) (by decide) (by decide) a01.symm a02 a12
    · refine False.elim (hnsym' ⟨0, 1, by decide,
        arcCount_le_two_of_single_edge (by decide) (fun x y hxy ↦ ?_) harc'⟩)
      rcases fin3_graph_adj_cases (hadj' x y hxy) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (a02 h)
      · exact False.elim (a12 h)
    · exact hpath_of 0 2 1 (by decide) (by decide) (by decide) a02 a12.symm a01
    · refine False.elim (hnsym' ⟨1, 2, by decide,
        arcCount_le_two_of_single_edge (by decide) (fun x y hxy ↦ ?_) harc'⟩)
      rcases fin3_graph_adj_cases (hadj' x y hxy) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim (a01 h)
      · exact False.elim (a02 h)
      · exact h
    · refine False.elim (hnsym' ⟨0, 2, by decide,
        arcCount_le_two_of_single_edge (by decide) (fun x y hxy ↦ ?_) harc'⟩)
      rcases fin3_graph_adj_cases (hadj' x y hxy) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact False.elim (a01 h)
      · exact h
      · exact False.elim (a12 h)
    · have hbot : D' = ⊥ := by
        ext x y; refine ⟨fun hxy ↦ ?_, False.elim⟩
        rcases fin3_graph_adj_cases (hadj' x y hxy) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact a01 h
        · exact a02 h
        · exact a12 h
      rw [hbot, Digraph.arcCount_bot] at harc'; omega

private def swap02 : Fin 3 ≃ Fin 3 :=
  ⟨![2, 1, 0], ![2, 1, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private def iso_swap02 (D E : Digraph (Fin 3))
    (h : ∀ i j : Fin 3, D.Adj i j ↔ E.Adj (swap02 i) (swap02 j)) : D.Iso E :=
  ⟨swap02, fun {i j} ↦ (h i j).symm⟩

/-- Every loopless digraph whose inclusive underlying undirected graph is isomorphic to
`pathGraph 3` is a `2-qBMG` and isomorphic to a unique representative `p3Representative i`. -/
theorem existsUnique_iso_p3Representative_of_iso_pathGraph {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (he : Nonempty (D.toSimpleGraphInclusive ≃g pathGraph 3)) :
    IsTwoQBMG D ∧ ∃! i : Fin 6, Nonempty (D.Iso (p3Representative i)) := by
  obtain ⟨e⟩ := he
  have h2q : IsTwoQBMG D := by
    have hcard : Nat.card V ≤ 3 := by
      have : Nat.card V = Nat.card (Fin 3) := Nat.card_congr e.toEquiv
      rw [this, Nat.card_fin]
    have : Finite V := Finite.of_equiv (Fin 3) e.toEquiv.symm
    exact isTwoQBMG_of_card_le_three hcard hloop ⟨isBipartite_pathGraph_three.some.comp e.toHom⟩
  refine ⟨h2q, ?_⟩
  let D' : Digraph (Fin 3) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  have isoD : D.Iso D' := iso_of_fin3_equiv e.toEquiv
  have hloop' : D'.IsLoopless := isoD.isLoopless_iff.mp hloop
  have hadj : ∀ {x y : Fin 3}, D'.toSimpleGraphInclusive.Adj x y ↔ D'.Adj x y ∨ D'.Adj y x :=
    fun {_ _} ↦ toSimpleGraphInclusive_adj_iff hloop'
  have hG : D'.toSimpleGraphInclusive = pathGraph 3 := by
    ext i j; rw [hadj, ← e.symm.map_adj_iff, toSimpleGraphInclusive_adj_iff hloop]
  have h01 : D'.Adj 0 1 ∨ D'.Adj 1 0 := hadj.mp (hG ▸ by simp [pathGraph_adj])
  have h12 : D'.Adj 1 2 ∨ D'.Adj 2 1 := hadj.mp (hG ▸ by simp [pathGraph_adj])
  have hrest : ∀ x y : Fin 3, D'.Adj x y →
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
    intro x y hxy
    have hx := hadj.mpr (.inl hxy); rw [hG, pathGraph_adj] at hx
    fin_cases x <;> fin_cases y <;> simp_all
  have hex : ∃ i : Fin 6, Nonempty (D'.Iso (p3Representative i)) := by
    by_cases d01 : D'.Adj 0 1 <;> by_cases d10 : D'.Adj 1 0 <;>
        by_cases d12 : D'.Adj 1 2 <;> by_cases d21 : D'.Adj 2 1
    · exact ⟨5, ⟨⟨Equiv.refl _, fun {x y} ↦ by
        have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all⟩⟩⟩
    · refine ⟨4, ⟨iso_swap02 D' p3_5 fun x y ↦ ?_⟩⟩
      have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all [swap02]
    · exact ⟨2, ⟨⟨Equiv.refl _, fun {x y} ↦ by
        have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all⟩⟩⟩
    · exact False.elim (h12.elim d12 d21)
    · refine ⟨2, ⟨iso_swap02 D' p3_3 fun x y ↦ ?_⟩⟩
      have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all [swap02]
    · exact ⟨0, ⟨⟨Equiv.refl _, fun {x y} ↦ by
        have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all⟩⟩⟩
    · exact ⟨1, ⟨⟨Equiv.refl _, fun {x y} ↦ by
        have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all⟩⟩⟩
    · exact False.elim (h12.elim d12 d21)
    · exact ⟨4, ⟨⟨Equiv.refl _, fun {x y} ↦ by
        have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all⟩⟩⟩
    · exact ⟨3, ⟨⟨Equiv.refl _, fun {x y} ↦ by
        have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all⟩⟩⟩
    · refine ⟨0, ⟨iso_swap02 D' p3_1 fun x y ↦ ?_⟩⟩
      have := hrest x y; fin_cases x <;> fin_cases y <;> simp_all [swap02]
    · exact False.elim (h12.elim d12 d21)
    · exact False.elim (h01.elim d01 d10)
    · exact False.elim (h01.elim d01 d10)
    · exact False.elim (h01.elim d01 d10)
    · exact False.elim (h01.elim d01 d10)
  obtain ⟨i, ⟨φ⟩⟩ := hex
  exact ⟨i, ⟨isoD.trans φ⟩,
    fun j ⟨ψ⟩ ↦ (p3Representative_nonempty_iso_iff j i).mp ⟨ψ.symm.trans (isoD.trans φ)⟩⟩

/-- Every 3-vertex loopless bipartite digraph with at least two arcs that is not a single
symmetric edge is a `2-qBMG` and is isomorphic to a unique `p3Representative i`. -/
theorem existsUnique_iso_p3Representative {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) {D : Digraph V} (hloop : D.IsLoopless)
    (hbip : D.toSimpleGraphInclusive.IsBipartite) (harc : 2 ≤ D.arcCount)
    (hnsym : ¬ ∃ u v : V, u ≠ v ∧ ∀ a b : V, D.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    IsTwoQBMG D ∧ ∃! i : Fin 6, Nonempty (D.Iso (p3Representative i)) :=
  existsUnique_iso_p3Representative_of_iso_pathGraph hloop
    (((isLoopless_and_iso_pathGraph_three_iff hcard D).mpr ⟨hloop, hbip, harc, hnsym⟩).2.2)

end ThreeVerticesAndP3

/-! ### 3. Reciprocal `2-BMG`s Have Cograph Underlying Graphs -/

section ReciprocalCograph

variable {V : Type*}

/-- Every symmetric `2-qBMG` has `P₄`-free inclusive underlying undirected graph. -/
theorem IsTwoQBMG.not_hasInducedPath_four_of_isSymmetric {D : Digraph V}
    (h : IsTwoQBMG D) (hsym : D.IsSymmetric) :
    ¬ D.toSimpleGraphInclusive.HasInducedPath 4 := by
  rintro ⟨f⟩
  have adj_iff : ∀ u v : V, D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v := fun u v ↦ by
    rw [toSimpleGraphInclusive_adj_iff h.isLoopless]
    exact ⟨fun hor ↦ hor.elim id fun hvu ↦ hsym hvu, .inl⟩
  have d01 : D.Adj (f 0) (f 1) := (adj_iff _ _).mp (f.map_adj_iff.mpr (by simp [pathGraph_adj]))
  have d12 : D.Adj (f 1) (f 2) := (adj_iff _ _).mp (f.map_adj_iff.mpr (by simp [pathGraph_adj]))
  have d23 : D.Adj (f 2) (f 3) := (adj_iff _ _).mp (f.map_adj_iff.mpr (by simp [pathGraph_adj]))
  have hn03 : ¬ D.Adj (f 0) (f 3) := by
    rw [← adj_iff]; exact mt f.map_adj_iff.mp (by simp [pathGraph_adj])
  exact hn03 (h.isBitransitive d01 d12 d23)

/-- The inclusive underlying undirected graph of every reciprocal `2-BMG` is a cograph. -/
theorem IsReciprocalTwoBMG.isCograph {D : Digraph V} (h : IsReciprocalTwoBMG D) :
    D.toSimpleGraphInclusive.IsCograph :=
  SimpleGraph.isCograph_iff_not_hasInducedPath_four.mpr
    (h.isTwoQBMG.not_hasInducedPath_four_of_isSymmetric h.isSymmetric)

end ReciprocalCograph

end Papers.arxiv_2408_09997
