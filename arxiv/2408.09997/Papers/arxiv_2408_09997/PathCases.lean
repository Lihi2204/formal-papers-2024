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
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Classification of `2-qBMG`s on Undirected Paths `P₅` and `P₄` and 7-Vertex Example

Classification of all `2-qBMG`s whose inclusive underlying simple graph is isomorphic to `P₅` or
`P₄`, together with the 7-vertex `2-qBMG` example from Section 3 of Annachiara Korchmaros,
*Forbidden paths and cycles in the undirected underlying graph of a 2-quasi best match graph*
(`arXiv:2408.09997v1`), proved under standard Lean axioms:

1. **Five-vertex path classification (`P₅`)**: the six 5-vertex digraphs `p5a`, `p5b`, `p5c`,
   `p5a1`, `p5b1`, `p5ab` indexed by `p5Representative : Fin 6 → Digraph (Fin 5)`, proofs that
   each is a `2-qBMG` with inclusive underlying graph `pathGraph 5`, pairwise non-isomorphism
   `not_iso_p5Representative`, exhaustive unique classification
   `existsUnique_iso_p5Representative`, and existence witness `exists_isTwoQBMG_not_p5Free`.
2. **Seven-vertex example**: `sevenVertexExample : Digraph (Fin 7)`, proof that it is a `2-qBMG`,
   and isomorphism `nonempty_iso_induce_sevenVertexExample_p5a1` of its induced subdigraph on
   `{0, 1, 2, 3, 6}` with `p5a1`.
3. **Four-vertex path classification (`P₄`) and sinks**: the four 4-vertex digraphs `p4_1`,
   `p4_2`, `p4_3`, `p4_4` indexed by `p4Representative : Fin 4 → Digraph (Fin 4)`, proofs that
   each is a `2-qBMG` whose inclusive underlying graph is isomorphic to `pathGraph 4` and contains
   a sink, pairwise non-isomorphism `not_iso_p4Representative`, exhaustive unique classification
   `existsUnique_iso_p4Representative`, and the sink consequence
   `exists_isSink_of_isTwoQBMG_of_iso_pathGraph_four`.

## Main declarations

- `Papers.arxiv_2408_09997.p5a`, `Papers.arxiv_2408_09997.p5b`,
  `Papers.arxiv_2408_09997.p5c`, `Papers.arxiv_2408_09997.p5a1`,
  `Papers.arxiv_2408_09997.p5b1`, `Papers.arxiv_2408_09997.p5ab`,
  `Papers.arxiv_2408_09997.p5Representative`
- `Papers.arxiv_2408_09997.isTwoQBMG_p5Representative`,
  `Papers.arxiv_2408_09997.p5Representative_toSimpleGraphInclusive`,
  `Papers.arxiv_2408_09997.not_iso_p5Representative`,
  `Papers.arxiv_2408_09997.existsUnique_iso_p5Representative`,
  `Papers.arxiv_2408_09997.exists_isTwoQBMG_not_p5Free`
- `Papers.arxiv_2408_09997.sevenVertexExample`,
  `Papers.arxiv_2408_09997.isTwoQBMG_sevenVertexExample`,
  `Papers.arxiv_2408_09997.nonempty_iso_induce_sevenVertexExample_p5a1`
- `Papers.arxiv_2408_09997.p4_1`, `Papers.arxiv_2408_09997.p4_2`,
  `Papers.arxiv_2408_09997.p4_3`, `Papers.arxiv_2408_09997.p4_4`,
  `Papers.arxiv_2408_09997.p4Representative`
- `Papers.arxiv_2408_09997.isTwoQBMG_p4Representative`,
  `Papers.arxiv_2408_09997.nonempty_iso_pathGraph_p4Representative`,
  `Papers.arxiv_2408_09997.exists_isSink_p4Representative`,
  `Papers.arxiv_2408_09997.not_iso_p4Representative`,
  `Papers.arxiv_2408_09997.existsUnique_iso_p4Representative`,
  `Papers.arxiv_2408_09997.exists_isSink_of_isTwoQBMG_of_iso_pathGraph_four`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 3, Theorem  (lines 198–219): six non-isomorphic `2-qBMG`s on `P₅`.
  - Section 3, 7-vertex Example (lines 232–234): `sevenVertexExample` and its `P₅^(a1)` copy.
  - Section 3, Theorem  and sink deduction (lines 237–246): four
    non-isomorphic `2-qBMG`s on `P₄`, each containing a sink.

## Formalization Notes

- In the 7-vertex Example (`manuscript.tex:233`), the text states that the induced subdigraph on
  `{v₁, v₂, v₃, v₄, v₅}` (`{0, 1, 2, 3, 4}`) coincides with `P₅^(a1)`; in fact that induced
  subdigraph has only the four arcs `{(1, 0), (2, 1), (2, 3), (4, 3)}` (isomorphic to `p5a`),
  whereas the induced subdigraph on `{v₁, v₂, v₃, v₄, v₇}` (`{0, 1, 2, 3, 6}`) is isomorphic
  to `p5a1`.
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

private theorem toSimpleGraphInclusive_adj_iff_raw {W : Type*} {D : Digraph W} {u v : W} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  change (SimpleGraph.fromRel D.Adj).Adj u v ↔ _; exact SimpleGraph.fromRel_adj _ _ _

private noncomputable def inDegreeTwoCount {W : Type*} [Fintype W] (D : Digraph W) : ℕ := by
  classical exact #{v : W | D.inDegree v = 2}

private theorem inDegreeTwoCount_eq_card_filter {W : Type*} [Fintype W] (D : Digraph W)
    [DecidableRel D.Adj] :
    inDegreeTwoCount D = #{v : W | #{u : W | D.Adj u v} = 2} := by
  classical simp only [inDegreeTwoCount, Digraph.inDegree_eq_card_filter]

private theorem iso_inDegreeTwoCount_eq {U W : Type*} [Fintype U] [Fintype W]
    {D : Digraph U} {E : Digraph W} (φ : D.Iso E) :
    inDegreeTwoCount D = inDegreeTwoCount E := by
  classical
  rw [inDegreeTwoCount, inDegreeTwoCount]
  refine Finset.card_bij (fun u _ ↦ φ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h) ?_
  · simp only [mem_filter, mem_univ, true_and] at hu ⊢; rw [φ.inDegree_eq u, hu]
  · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨u, rfl⟩ := φ.surjective w
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, by simpa [φ.inDegree_eq u] using hw⟩, rfl⟩

/-! ### 1. Five-Vertex Path Representatives and Classification (`P₅`) -/

section P5Cases

/-- First `P₅` `2-qBMG` representative on `Fin 5`, with arc set `{0→1, 2→1, 2→3, 3→4}`. -/
def p5a : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
theorem p5a_def : p5a = ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)⟩ := by rfl
@[simp, grind =] theorem p5a_adj (u v : Fin 5) :
    p5a.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by rfl
/-- Decidability of adjacency for `p5a`. -/
instance instDecidableRelP5aAdj : DecidableRel p5a.Adj :=
  fun u v ↦ decidable_of_iff _ (p5a_adj u v).symm

/-- Second `P₅` `2-qBMG` representative on `Fin 5`, with arc set `{0→1, 2→1, 2→3, 4→3}`. -/
def p5b : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3)
theorem p5b_def : p5b = ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3)⟩ := by rfl
@[simp, grind =] theorem p5b_adj (u v : Fin 5) :
    p5b.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) := by rfl
/-- Decidability of adjacency for `p5b`. -/
instance instDecidableRelP5bAdj : DecidableRel p5b.Adj :=
  fun u v ↦ decidable_of_iff _ (p5b_adj u v).symm

/-- Third `P₅` `2-qBMG` representative on `Fin 5`, with arc set `{1→0, 2→1, 2→3, 3→4}`. -/
def p5c : Digraph (Fin 5) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
theorem p5c_def : p5c = ⟨fun u v ↦
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)⟩ := by rfl
@[simp, grind =] theorem p5c_adj (u v : Fin 5) :
    p5c.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by rfl
/-- Decidability of adjacency for `p5c`. -/
instance instDecidableRelP5cAdj : DecidableRel p5c.Adj :=
  fun u v ↦ decidable_of_iff _ (p5c_adj u v).symm

/-- Fourth `P₅` `2-qBMG` representative on `Fin 5`, with arc set `{0→1, 1→0, 2→1, 2→3, 3→4}`. -/
def p5a1 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
theorem p5a1_def : p5a1 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)⟩ := by rfl
@[simp, grind =] theorem p5a1_adj (u v : Fin 5) : p5a1.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by
  rfl
/-- Decidability of adjacency for `p5a1`. -/
instance instDecidableRelP5a1Adj : DecidableRel p5a1.Adj :=
  fun u v ↦ decidable_of_iff _ (p5a1_adj u v).symm

/-- Fifth `P₅` `2-qBMG` representative on `Fin 5`, with arc set `{0→1, 1→0, 2→1, 2→3, 4→3}`. -/
def p5b1 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3)
theorem p5b1_def : p5b1 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3)⟩ := by rfl
@[simp, grind =] theorem p5b1_adj (u v : Fin 5) : p5b1.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3) := by
  rfl
/-- Decidability of adjacency for `p5b1`. -/
instance instDecidableRelP5b1Adj : DecidableRel p5b1.Adj :=
  fun u v ↦ decidable_of_iff _ (p5b1_adj u v).symm

/-- Sixth `P₅` `2-qBMG` representative on `Fin 5`, with arc set
`{0→1, 1→0, 2→1, 2→3, 3→4, 4→3}`. -/
def p5ab : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
theorem p5ab_def : p5ab = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)⟩ := by rfl
@[simp, grind =] theorem p5ab_adj (u v : Fin 5) :
    p5ab.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by rfl
/-- Decidability of adjacency for `p5ab`. -/
instance instDecidableRelP5abAdj : DecidableRel p5ab.Adj :=
  fun u v ↦ decidable_of_iff _ (p5ab_adj u v).symm

/-- Family indexing the six non-isomorphic `2-qBMG` representatives on `P₅`: `p5a`, `p5b`, `p5c`,
`p5a1`, `p5b1`, `p5ab`. -/
def p5Representative : Fin 6 → Digraph (Fin 5)
  | 0 => p5a | 1 => p5b | 2 => p5c | 3 => p5a1 | 4 => p5b1 | 5 => p5ab
theorem p5Representative_def : p5Representative = fun i : Fin 6 ↦ match i with
    | 0 => p5a | 1 => p5b | 2 => p5c | 3 => p5a1 | 4 => p5b1 | 5 => p5ab := by rfl
@[simp, grind =] theorem p5Representative_adj (i : Fin 6) (u v : Fin 5) :
    (p5Representative i).Adj u v ↔
      (i = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4))) ∨
      (i = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3))) ∨
      (i = 2 ∧ ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4))) ∨
      (i = 3 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4))) ∨
      (i = 4 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 3))) ∨
      (i = 5 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))) := by
  fin_cases i <;> simp [p5Representative]
/-- Decidability of adjacency for `p5Representative i`. -/
instance instDecidableRelP5RepresentativeAdj (i : Fin 6) :
    DecidableRel (p5Representative i).Adj :=
  fun u v ↦ decidable_of_iff _ (p5Representative_adj i u v).symm

private theorem isTwoQBMG_of_pathGraph5_centerOut {D : Digraph (Fin 5)}
    (hsub : ∀ u v : Fin 5, D.Adj u v → (pathGraph 5).Adj u v)
    (h21 : D.Adj 2 1) (h23 : D.Adj 2 3) (hno2 : ∀ u : Fin 5, ¬ D.Adj u 2) :
    IsTwoQBMG D := by
  have hstep : ∀ {u v : Fin 5}, D.Adj u v → u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 :=
    fun h ↦ pathGraph_adj.mp (hsub _ _ h)
  refine isTwoQBMG_of_bool_coloring (fun v : Fin 5 ↦ decide (v.1 % 2 = 0)) ?_ ?_ ?_ ?_
  · intro u v huv
    rcases hstep huv with h | h <;> simp only [ne_eq, decide_eq_decide] <;> omega
  · intro u t w v hut htw hvw
    have hut' := hstep hut; have htw' := hstep htw; have hvw' := hstep hvw
    have ht2 : t.1 ≠ 2 := fun h ↦ hno2 u ((Fin.ext h : t = 2) ▸ hut)
    have hw2 : w.1 ≠ 2 := fun h ↦ hno2 t ((Fin.ext h : w = 2) ▸ htw)
    rcases (by omega : (t.1 = 0 ∧ w.1 = 1) ∨ (t.1 = 1 ∧ w.1 = 0) ∨
        (t.1 = 3 ∧ w.1 = 4) ∨ (t.1 = 4 ∧ w.1 = 3)) with
      ⟨ht, hw⟩ | ⟨ht, hw⟩ | ⟨ht, hw⟩ | ⟨ht, hw⟩
    · have hu1 : u = 1 := Fin.ext (by omega)
      have ht' : t = 0 := Fin.ext ht; have hw' : w = 1 := Fin.ext hw
      subst hu1; subst ht'; subst hw'
      rcases (by omega : v.1 = 0 ∨ v.1 = 2) with h | h
      · exact .inr ((Fin.ext h : v = 0) ▸ htw)
      · exact .inr ((Fin.ext h : v = 2) ▸ h21)
    · have hv1 : v = 1 := Fin.ext (by omega)
      have ht' : t = 1 := Fin.ext ht; have hw' : w = 0 := Fin.ext hw
      subst hv1; subst ht'; subst hw'
      rcases (by omega : u.1 = 0 ∨ u.1 = 2) with h | h
      · exact .inr ((Fin.ext h : u = 0) ▸ htw)
      · exact .inl ((Fin.ext h : u = 2) ▸ h21)
    · have hv3 : v = 3 := Fin.ext (by omega)
      have ht' : t = 3 := Fin.ext ht; have hw' : w = 4 := Fin.ext hw
      subst hv3; subst ht'; subst hw'
      rcases (by omega : u.1 = 2 ∨ u.1 = 4) with h | h
      · exact .inl ((Fin.ext h : u = 2) ▸ h23)
      · exact .inr ((Fin.ext h : u = 4) ▸ htw)
    · have hu3 : u = 3 := Fin.ext (by omega)
      have ht' : t = 4 := Fin.ext ht; have hw' : w = 3 := Fin.ext hw
      subst hu3; subst ht'; subst hw'
      rcases (by omega : v.1 = 2 ∨ v.1 = 4) with h | h
      · exact .inr ((Fin.ext h : v = 2) ▸ h23)
      · exact .inr ((Fin.ext h : v = 4) ▸ htw)
  · intro u v w t huv hvw hwt
    have hvw' := hstep hvw; have hwt' := hstep hwt
    have hv2 : v.1 ≠ 2 := fun h ↦ hno2 u ((Fin.ext h : v = 2) ▸ huv)
    have hw2 : w.1 ≠ 2 := fun h ↦ hno2 v ((Fin.ext h : w = 2) ▸ hvw)
    have ht2 : t.1 ≠ 2 := fun h ↦ hno2 w ((Fin.ext h : t = 2) ▸ hwt)
    exact (Fin.ext (by omega) : v = t) ▸ huv
  · intro u v w huw hvw
    have huw' := hstep huw; have hvw' := hstep hvw
    have hw2 : w.1 ≠ 2 := fun h ↦ hno2 u ((Fin.ext h : w = 2) ▸ huw)
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 3 ∨ w.1 = 4) with hw | hw | hw | hw
    · have hu1 : u = 1 := Fin.ext (by omega); have hv1 : v = 1 := Fin.ext (by omega)
      subst hu1; subst hv1; exact .inl fun _ h ↦ h
    · have hw' : w = 1 := Fin.ext hw; subst hw'
      rcases (by omega : u.1 = 0 ∨ u.1 = 2) with hu0 | hu2 <;>
        rcases (by omega : v.1 = 0 ∨ v.1 = 2) with hv0 | hv2
      · exact (Fin.ext (hu0.trans hv0.symm) : u = v) ▸ .inl fun _ h ↦ h
      · have : u = 0 := Fin.ext hu0; have : v = 2 := Fin.ext hv2; subst u; subst v
        exact .inl fun y hy ↦ (Fin.ext (by have := hstep hy; omega) : y = 1) ▸ h21
      · have : u = 2 := Fin.ext hu2; have : v = 0 := Fin.ext hv0; subst u; subst v
        exact .inr fun y hy ↦ (Fin.ext (by have := hstep hy; omega) : y = 1) ▸ h21
      · exact (Fin.ext (hu2.trans hv2.symm) : u = v) ▸ .inl fun _ h ↦ h
    · have hw' : w = 3 := Fin.ext hw; subst hw'
      rcases (by omega : u.1 = 2 ∨ u.1 = 4) with hu2 | hu4 <;>
        rcases (by omega : v.1 = 2 ∨ v.1 = 4) with hv2 | hv4
      · exact (Fin.ext (hu2.trans hv2.symm) : u = v) ▸ .inl fun _ h ↦ h
      · have : u = 2 := Fin.ext hu2; have : v = 4 := Fin.ext hv4; subst u; subst v
        exact .inr fun y hy ↦ (Fin.ext (by have := hstep hy; omega) : y = 3) ▸ h23
      · have : u = 4 := Fin.ext hu4; have : v = 2 := Fin.ext hv2; subst u; subst v
        exact .inl fun y hy ↦ (Fin.ext (by have := hstep hy; omega) : y = 3) ▸ h23
      · exact (Fin.ext (hu4.trans hv4.symm) : u = v) ▸ .inl fun _ h ↦ h
    · have hu3 : u = 3 := Fin.ext (by omega); have hv3 : v = 3 := Fin.ext (by omega)
      subst hu3; subst hv3; exact .inl fun _ h ↦ h

/-- Each of the six `P₅` representatives is a `2-qBMG`. -/
theorem isTwoQBMG_p5Representative (i : Fin 6) : IsTwoQBMG (p5Representative i) := by
  refine isTwoQBMG_of_pathGraph5_centerOut (fun u v huv ↦ ?_) ?_ ?_ ?_
  · rw [pathGraph_adj]; fin_cases i <;> revert u v huv <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> intro u hu <;> revert u hu <;> decide

/-- The inclusive underlying simple graph of every `p5Representative i` is `pathGraph 5`. -/
theorem p5Representative_toSimpleGraphInclusive (i : Fin 6) :
    (p5Representative i).toSimpleGraphInclusive = pathGraph 5 := by
  ext u v; rw [toSimpleGraphInclusive_adj_iff_raw, pathGraph_adj]
  fin_cases i <;> revert u v <;> decide

/-- The six `P₅` representatives are pairwise non-isomorphic, separated by
`(arcCount, inDegreeTwoCount)`. -/
theorem not_iso_p5Representative {i j : Fin 6} (hij : i ≠ j) :
    ¬ Nonempty ((p5Representative i).Iso (p5Representative j)) := by
  rintro ⟨φ⟩
  have harc : (p5Representative i).arcCount = (p5Representative j).arcCount := φ.arcCount_eq.symm
  have hind : inDegreeTwoCount (p5Representative i) = inDegreeTwoCount (p5Representative j) :=
    iso_inDegreeTwoCount_eq φ
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter] at harc
  rw [inDegreeTwoCount_eq_card_filter, inDegreeTwoCount_eq_card_filter] at hind
  fin_cases i <;> fin_cases j <;>
    first | exact hij rfl | exact absurd harc (by decide) | exact absurd hind (by decide)

private def p5FlipEquiv : Fin 5 ≃ Fin 5 where
  toFun := ![4, 3, 2, 1, 0]
  invFun := ![4, 3, 2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem p5_not_adj_one_two {D : Digraph (Fin 5)} (hD : IsTwoQBMG D)
    (hG : D.toSimpleGraphInclusive = pathGraph 5) : ¬ D.Adj 1 2 := by
  have hadj : ∀ {u v : Fin 5}, (pathGraph 5).Adj u v → D.Adj u v ∨ D.Adj v u := by
    intro u v huv; rw [← hG, toSimpleGraphInclusive_adj_iff hD.isLoopless] at huv; exact huv
  have hnadj : ∀ {u v : Fin 5}, ¬ (pathGraph 5).Adj u v → ¬ D.Adj u v := fun hn huv ↦
    hn (hG ▸ (toSimpleGraphInclusive_adj_iff hD.isLoopless).mpr (.inl huv))
  have hn03 : ¬ D.Adj 0 3 := hnadj (by decide)
  have hn30 : ¬ D.Adj 3 0 := hnadj (by decide)
  have hn14 : ¬ D.Adj 1 4 := hnadj (by decide)
  have hn41 : ¬ D.Adj 4 1 := hnadj (by decide)
  intro h12
  rcases hadj (u := 0) (v := 1) (by decide) with h01 | h10
  · rcases hadj (u := 2) (v := 3) (by decide) with h23 | h32
    · exact hn03 (hD.isBitransitive h01 h12 h23)
    · exact (hD.adj_or_adj_of_n1 h01 h12 h32).elim hn03 hn30
  · rcases hadj (u := 2) (v := 3) (by decide) with h23 | h32
    · rcases hadj (u := 3) (v := 4) (by decide) with h34 | h43
      · exact hn14 (hD.isBitransitive h12 h23 h34)
      · exact (hD.adj_or_adj_of_n1 h12 h23 h43).elim hn14 hn41
    · have h43 : D.Adj 4 3 := (hadj (u := 3) (v := 4) (by decide)).resolve_left fun h34 ↦
        hn14 (hD.adj_of_n3 h12 h32 h10 hn30 h34)
      exact (hD.adj_or_adj_of_n1 h43 h32 h12).elim hn41 hn14

/-- **Classification of `2-qBMG`s on `P₅`**: every `2-qBMG` whose inclusive underlying simple
graph is isomorphic to `pathGraph 5` is isomorphic to a unique `p5Representative i` (`i : Fin 6`).
-/
theorem existsUnique_iso_p5Representative {V : Type*} {D : Digraph V} (hD : IsTwoQBMG D)
    (hP5 : Nonempty (D.toSimpleGraphInclusive ≃g pathGraph 5)) :
    ∃! i : Fin 6, Nonempty (D.Iso (p5Representative i)) := by
  obtain ⟨e⟩ := hP5
  let D' : Digraph (Fin 5) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  have φD : D.Iso D' := ⟨e.toEquiv, by intro u v; simp [D']⟩
  have hD' : IsTwoQBMG D' := (isTwoQBMG_iff_of_iso φD).mp hD
  have hG' : D'.toSimpleGraphInclusive = pathGraph 5 := by
    ext u v; rw [toSimpleGraphInclusive_adj_iff hD'.isLoopless]
    change D.Adj (e.symm u) (e.symm v) ∨ D.Adj (e.symm v) (e.symm u) ↔ (pathGraph 5).Adj u v
    rw [← toSimpleGraphInclusive_adj_iff hD.isLoopless]
    simpa using e.symm.map_rel_iff (a := u) (b := v)
  have hadj' : ∀ {u v : Fin 5}, (pathGraph 5).Adj u v → D'.Adj u v ∨ D'.Adj v u := by
    intro u v huv; rw [← hG', toSimpleGraphInclusive_adj_iff hD'.isLoopless] at huv; exact huv
  have hn12 : ¬ D'.Adj 1 2 := p5_not_adj_one_two hD' hG'
  have h21 : D'.Adj 2 1 := (hadj' (u := 1) (v := 2) (by decide)).resolve_left hn12
  let Drev : Digraph (Fin 5) := ⟨fun u v ↦ D'.Adj (p5FlipEquiv u) (p5FlipEquiv v)⟩
  have φrev : Drev.Iso D' := ⟨p5FlipEquiv, fun {_ _} ↦ .rfl⟩
  have hDrev : IsTwoQBMG Drev := (isTwoQBMG_iff_of_iso φrev).mpr hD'
  have hGrev : Drev.toSimpleGraphInclusive = pathGraph 5 := by
    ext u v; rw [toSimpleGraphInclusive_adj_iff hDrev.isLoopless]
    change D'.Adj (p5FlipEquiv u) (p5FlipEquiv v) ∨ D'.Adj (p5FlipEquiv v) (p5FlipEquiv u) ↔
      (pathGraph 5).Adj u v
    rw [← toSimpleGraphInclusive_adj_iff hD'.isLoopless, hG', pathGraph_adj, pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hn32 : ¬ D'.Adj 3 2 := p5_not_adj_one_two hDrev hGrev
  have h23 : D'.Adj 2 3 := (hadj' (u := 2) (v := 3) (by decide)).resolve_right hn32
  have hall : ∀ u v : Fin 5, D'.Adj u v ↔
      (u = 0 ∧ v = 1 ∧ D'.Adj 0 1) ∨ (u = 1 ∧ v = 0 ∧ D'.Adj 1 0) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 4 ∧ D'.Adj 3 4) ∨ (u = 4 ∧ v = 3 ∧ D'.Adj 4 3) := by
    intro u v; constructor
    · intro huv
      have hp : (pathGraph 5).Adj u v :=
        hG' ▸ (toSimpleGraphInclusive_adj_iff hD'.isLoopless).mpr (.inl huv)
      rw [pathGraph_adj] at hp; fin_cases u <;> fin_cases v <;> simp_all
    · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) <;> assumption
  have hex : ∃ i : Fin 6, Nonempty (D'.Iso (p5Representative i)) := by
    have h01_or := hadj' (u := 0) (v := 1) (by decide)
    have h34_or := hadj' (u := 3) (v := 4) (by decide)
    by_cases h01 : D'.Adj 0 1 <;> by_cases h10 : D'.Adj 1 0 <;>
      by_cases h34 : D'.Adj 3 4 <;> by_cases h43 : D'.Adj 4 3
    all_goals try (exfalso; exact h01_or.elim h01 h10)
    all_goals try (exfalso; exact h34_or.elim h34 h43)
    · refine ⟨5, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [hall]; simp [h01, h10, h34, h43]⟩⟩⟩
    · refine ⟨3, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [hall]; simp [h01, h10, h34, h43]⟩⟩⟩
    · refine ⟨4, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [hall]; simp [h01, h10, h34, h43]⟩⟩⟩
    · refine ⟨4, ⟨⟨p5FlipEquiv, fun {u v} ↦ ?_⟩⟩⟩
      rw [hall, p5Representative_adj]
      fin_cases u <;> fin_cases v <;> simp [p5FlipEquiv, h01, h10, h34, h43]
    · refine ⟨0, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [hall]; simp [h01, h10, h34, h43]⟩⟩⟩
    · refine ⟨1, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [hall]; simp [h01, h10, h34, h43]⟩⟩⟩
    · refine ⟨3, ⟨⟨p5FlipEquiv, fun {u v} ↦ ?_⟩⟩⟩
      rw [hall, p5Representative_adj]
      fin_cases u <;> fin_cases v <;> simp [p5FlipEquiv, h01, h10, h34, h43]
    · refine ⟨2, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [hall]; simp [h01, h10, h34, h43]⟩⟩⟩
    · refine ⟨0, ⟨⟨p5FlipEquiv, fun {u v} ↦ ?_⟩⟩⟩
      rw [hall, p5Representative_adj]
      fin_cases u <;> fin_cases v <;> simp [p5FlipEquiv, h01, h10, h34, h43]
  obtain ⟨i, ⟨ψ⟩⟩ := hex
  refine ⟨i, ⟨φD.trans ψ⟩, fun j ⟨ψj⟩ ↦ ?_⟩
  by_contra hne; exact not_iso_p5Representative hne ⟨ψj.symm.trans (φD.trans ψ)⟩

/-- Witness of a `2-qBMG` on `Fin 5` whose inclusive underlying graph is `pathGraph 5` (so
`2-qBMG`s are not `P₅`-free). -/
theorem exists_isTwoQBMG_not_p5Free :
    ∃ D : Digraph (Fin 5), IsTwoQBMG D ∧ D.toSimpleGraphInclusive = pathGraph 5 :=
  ⟨p5Representative 0, isTwoQBMG_p5Representative 0, p5Representative_toSimpleGraphInclusive 0⟩

end P5Cases

/-! ### 2. Seven-Vertex `2-qBMG` Example Containing `P₅^(a1)` -/

section SevenVertexExample

/-- The 7-vertex digraph with 9 arcs
`{(4, 3), (1, 0), (2, 3), (2, 1), (3, 6), (0, 5), (2, 5), (5, 0), (6, 3)}`. -/
def sevenVertexExample : Digraph (Fin 7) where
  Adj u v :=
    (u = 4 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
      (u = 6 ∧ v = 3)

theorem sevenVertexExample_def :
    sevenVertexExample = ⟨fun u v ↦
      (u = 4 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
        (u = 6 ∧ v = 3)⟩ := by rfl

@[simp, grind =]
theorem sevenVertexExample_adj (u v : Fin 7) :
    sevenVertexExample.Adj u v ↔
      (u = 4 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
        (u = 6 ∧ v = 3) := by rfl

/-- Decidability of adjacency for `sevenVertexExample`. -/
instance instDecidableRelSevenVertexExampleAdj : DecidableRel sevenVertexExample.Adj :=
  fun u v ↦ decidable_of_iff _ (sevenVertexExample_adj u v).symm

/-- `sevenVertexExample` is a `2-qBMG`. -/
theorem isTwoQBMG_sevenVertexExample : IsTwoQBMG sevenVertexExample := by
  refine isTwoQBMG_of_bool_coloring (fun v : Fin 7 ↦ decide (v.1 % 2 = 0)) ?_ ?_ ?_ ?_
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · intro u t w v hut htw hvw
    rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [sevenVertexExample_adj, Fin.isValue, Fin.reduceEq, false_and, true_and,
        false_or, or_false] at htw
      rcases htw with rfl | rfl
      simp only [sevenVertexExample_adj, Fin.isValue, Fin.reduceEq, and_false, and_true,
        false_or, or_false] at hvw
      rcases hvw with rfl | rfl | rfl <;> decide
  · intro u v w t huv hvw hwt
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [sevenVertexExample_adj, Fin.isValue, Fin.reduceEq, false_and, true_and,
        false_or, or_false] at hvw
      rcases hvw with rfl
      simp only [sevenVertexExample_adj, Fin.isValue, Fin.reduceEq, false_and, true_and,
        false_or, or_false] at hwt
      rcases hwt with rfl; decide
  · intro u v w huw hvw
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [sevenVertexExample_adj, Fin.isValue, Fin.reduceEq, and_false, and_true,
        false_or, or_false] at hvw
      rcases hvw with rfl | rfl | rfl <;> decide

/-- The induced subdigraph of `sevenVertexExample` on `{0, 1, 2, 3, 6}` is isomorphic to
`p5a1`. -/
theorem nonempty_iso_induce_sevenVertexExample_p5a1 :
    Nonempty ((sevenVertexExample.induce ({0, 1, 2, 3, 6} : Set (Fin 7))).Iso p5a1) := by
  let S : Set (Fin 7) := {0, 1, 2, 3, 6}
  let toFun : S → Fin 5 := fun x ↦
    if x.1 = 6 then 0 else if x.1 = 3 then 1 else if x.1 = 2 then 2 else
      if x.1 = 1 then 3 else 4
  let invFun : Fin 5 → S
    | 0 => ⟨6, by simp [S]⟩ | 1 => ⟨3, by simp [S]⟩ | 2 => ⟨2, by simp [S]⟩
    | 3 => ⟨1, by simp [S]⟩ | 4 => ⟨0, by simp [S]⟩
  refine ⟨⟨⟨toFun, invFun, fun ⟨x, hx⟩ ↦ ?_, fun i ↦ ?_⟩, fun {x y} ↦ ?_⟩⟩
  · have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 := by simpa [S] using hx
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;> rfl
  · fin_cases i <;> rfl
  · rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 := by simpa [S] using hx
    have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 6 := by simpa [S] using hy
    rw [Digraph.induce_adj]
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl <;> simp [toFun]

end SevenVertexExample

/-! ### 3. Four-Vertex Path Representatives, Classification (`P₄`), and Sinks -/

section P4Cases

/-- First `P₄` `2-qBMG` representative on `Fin 4`, with arc set `{0→1, 0→3, 1→2}`. -/
def p4_1 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)
theorem p4_1_def : p4_1 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)⟩ := by
  rfl
@[simp, grind =] theorem p4_1_adj (u v : Fin 4) :
    p4_1.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) := by rfl
/-- Decidability of adjacency for `p4_1`. -/
instance instDecidableRelP4_1Adj : DecidableRel p4_1.Adj :=
  fun u v ↦ decidable_of_iff _ (p4_1_adj u v).symm

/-- Second `P₄` `2-qBMG` representative on `Fin 4`, with arc set `{0→1, 0→3, 2→3}`. -/
def p4_2 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)
theorem p4_2_def : p4_2 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ := by
  rfl
@[simp, grind =] theorem p4_2_adj (u v : Fin 4) :
    p4_2.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by rfl
/-- Decidability of adjacency for `p4_2`. -/
instance instDecidableRelP4_2Adj : DecidableRel p4_2.Adj :=
  fun u v ↦ decidable_of_iff _ (p4_2_adj u v).symm

/-- Third `P₄` `2-qBMG` representative on `Fin 4`, with arc set `{0→1, 0→3, 1→0, 1→2}`. -/
def p4_3 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)
theorem p4_3_def :
    p4_3 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := by
  rfl
@[simp, grind =] theorem p4_3_adj (u v : Fin 4) :
    p4_3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by
  rfl
/-- Decidability of adjacency for `p4_3`. -/
instance instDecidableRelP4_3Adj : DecidableRel p4_3.Adj :=
  fun u v ↦ decidable_of_iff _ (p4_3_adj u v).symm

/-- Fourth `P₄` `2-qBMG` representative on `Fin 4`, with arc set `{0→1, 1→0, 3→0, 3→2}`. -/
def p4_4 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)
theorem p4_4_def :
    p4_4 = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)⟩ := by
  rfl
@[simp, grind =] theorem p4_4_adj (u v : Fin 4) :
    p4_4.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) := by
  rfl
/-- Decidability of adjacency for `p4_4`. -/
instance instDecidableRelP4_4Adj : DecidableRel p4_4.Adj :=
  fun u v ↦ decidable_of_iff _ (p4_4_adj u v).symm

/-- Family indexing the four non-isomorphic `2-qBMG` representatives on `P₄`: `p4_1`, `p4_2`,
`p4_3`, `p4_4`. -/
def p4Representative : Fin 4 → Digraph (Fin 4)
  | 0 => p4_1 | 1 => p4_2 | 2 => p4_3 | 3 => p4_4
theorem p4Representative_def : p4Representative = fun i : Fin 4 ↦ match i with
    | 0 => p4_1 | 1 => p4_2 | 2 => p4_3 | 3 => p4_4 := by rfl
@[simp, grind =] theorem p4Representative_adj (i : Fin 4) (u v : Fin 4) :
    (p4Representative i).Adj u v ↔
      (i = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2))) ∨
      (i = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3))) ∨
      (i = 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2))) ∨
      (i = 3 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2))) := by
  fin_cases i <;> simp [p4Representative]
/-- Decidability of adjacency for `p4Representative i`. -/
instance instDecidableRelP4RepresentativeAdj (i : Fin 4) :
    DecidableRel (p4Representative i).Adj :=
  fun u v ↦ decidable_of_iff _ (p4Representative_adj i u v).symm

/-- Each of the four `P₄` representatives is a `2-qBMG`. -/
theorem isTwoQBMG_p4Representative (i : Fin 4) : IsTwoQBMG (p4Representative i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · refine isTwoQBMG_of_bool_coloring (fun v : Fin 4 ↦ decide (v.1 % 2 = 0))
      (fun u v huv ↦ by revert u v huv; decide)
      (fun u t w v hut htw hvw ↦ by
        rw [show (p4Representative 0).Adj u t ↔ p4_1.Adj u t from .rfl, p4_1_adj] at hut
        rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert w v htw hvw <;> decide)
      (fun u v w t huv hvw hwt ↦ by
        rw [show (p4Representative 0).Adj u v ↔ p4_1.Adj u v from .rfl, p4_1_adj] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert w t hvw hwt <;> decide)
      (fun u v w huw hvw ↦ by
        rw [show (p4Representative 0).Adj u w ↔ p4_1.Adj u w from .rfl, p4_1_adj] at huw
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert v hvw <;> decide)
  · refine isTwoQBMG_of_bool_coloring (fun v : Fin 4 ↦ decide (v.1 % 2 = 0))
      (fun u v huv ↦ by revert u v huv; decide)
      (fun u t w v hut htw hvw ↦ by
        rw [show (p4Representative 1).Adj u t ↔ p4_2.Adj u t from .rfl, p4_2_adj] at hut
        rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert w v htw hvw <;> decide)
      (fun u v w t huv hvw hwt ↦ by
        rw [show (p4Representative 1).Adj u v ↔ p4_2.Adj u v from .rfl, p4_2_adj] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert w t hvw hwt <;> decide)
      (fun u v w huw hvw ↦ by
        rw [show (p4Representative 1).Adj u w ↔ p4_2.Adj u w from .rfl, p4_2_adj] at huw
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert v hvw <;> decide)
  · refine isTwoQBMG_of_bool_coloring (fun v : Fin 4 ↦ decide (v.1 % 2 = 0))
      (fun u v huv ↦ by revert u v huv; decide)
      (fun u t w v hut htw hvw ↦ by
        rw [show (p4Representative 2).Adj u t ↔ p4_3.Adj u t from .rfl, p4_3_adj] at hut
        rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert w v htw hvw <;> decide)
      (fun u v w t huv hvw hwt ↦ by
        rw [show (p4Representative 2).Adj u v ↔ p4_3.Adj u v from .rfl, p4_3_adj] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert w t hvw hwt <;> decide)
      (fun u v w huw hvw ↦ by
        rw [show (p4Representative 2).Adj u w ↔ p4_3.Adj u w from .rfl, p4_3_adj] at huw
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert v hvw <;> decide)
  · refine isTwoQBMG_of_bool_coloring (fun v : Fin 4 ↦ decide (v.1 % 2 = 0))
      (fun u v huv ↦ by revert u v huv; decide)
      (fun u t w v hut htw hvw ↦ by
        rw [show (p4Representative 3).Adj u t ↔ p4_4.Adj u t from .rfl, p4_4_adj] at hut
        rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert w v htw hvw <;> decide)
      (fun u v w t huv hvw hwt ↦ by
        rw [show (p4Representative 3).Adj u v ↔ p4_4.Adj u v from .rfl, p4_4_adj] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert w t hvw hwt <;> decide)
      (fun u v w huw hvw ↦ by
        rw [show (p4Representative 3).Adj u w ↔ p4_4.Adj u w from .rfl, p4_4_adj] at huw
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert v hvw <;> decide)

private def p4CycleToPath : Fin 4 ≃ Fin 4 where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def p4SwapToPath : Fin 4 ≃ Fin 4 where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def p4MidSwapToPath : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def p4FlipEquiv : Fin 4 ≃ Fin 4 where
  toFun := ![3, 2, 1, 0]
  invFun := ![3, 2, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The inclusive underlying simple graph of every `p4Representative i` is isomorphic to
`pathGraph 4`. -/
theorem nonempty_iso_pathGraph_p4Representative (i : Fin 4) :
    Nonempty ((p4Representative i).toSimpleGraphInclusive ≃g pathGraph 4) := by
  fin_cases i
  · refine ⟨⟨p4CycleToPath, fun {u v} ↦ ?_⟩⟩
    rw [toSimpleGraphInclusive_adj_iff_raw, pathGraph_adj]; revert u v; decide
  · refine ⟨⟨p4SwapToPath, fun {u v} ↦ ?_⟩⟩
    rw [toSimpleGraphInclusive_adj_iff_raw, pathGraph_adj]; revert u v; decide
  · refine ⟨⟨p4CycleToPath, fun {u v} ↦ ?_⟩⟩
    rw [toSimpleGraphInclusive_adj_iff_raw, pathGraph_adj]; revert u v; decide
  · refine ⟨⟨p4SwapToPath, fun {u v} ↦ ?_⟩⟩
    rw [toSimpleGraphInclusive_adj_iff_raw, pathGraph_adj]; revert u v; decide

/-- Every `p4Representative i` contains at least one sink vertex. -/
theorem exists_isSink_p4Representative (i : Fin 4) :
    ∃ v : Fin 4, (p4Representative i).IsSink v := by
  fin_cases i
  · exact ⟨3, Digraph.isSink_iff.mpr fun w hw ↦ by revert w hw; decide⟩
  · exact ⟨3, Digraph.isSink_iff.mpr fun w hw ↦ by revert w hw; decide⟩
  · exact ⟨3, Digraph.isSink_iff.mpr fun w hw ↦ by revert w hw; decide⟩
  · exact ⟨2, Digraph.isSink_iff.mpr fun w hw ↦ by revert w hw; decide⟩

/-- The four `P₄` representatives are pairwise non-isomorphic, separated by
`(arcCount, inDegreeTwoCount)`. -/
theorem not_iso_p4Representative {i j : Fin 4} (hij : i ≠ j) :
    ¬ Nonempty ((p4Representative i).Iso (p4Representative j)) := by
  rintro ⟨φ⟩
  have harc : (p4Representative i).arcCount = (p4Representative j).arcCount := φ.arcCount_eq.symm
  have hind : inDegreeTwoCount (p4Representative i) = inDegreeTwoCount (p4Representative j) :=
    iso_inDegreeTwoCount_eq φ
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter] at harc
  rw [inDegreeTwoCount_eq_card_filter, inDegreeTwoCount_eq_card_filter] at hind
  fin_cases i <;> fin_cases j <;>
    first | exact hij rfl | exact absurd harc (by decide) | exact absurd hind (by decide)

private theorem p4_classify_of_adj_one_two {D : Digraph (Fin 4)} (hD : IsTwoQBMG D)
    (hG : D.toSimpleGraphInclusive = pathGraph 4) (h12 : D.Adj 1 2) :
    ∃ i : Fin 4, Nonempty (D.Iso (p4Representative i)) := by
  have hadj : ∀ {u v : Fin 4}, (pathGraph 4).Adj u v → D.Adj u v ∨ D.Adj v u := by
    intro u v huv; rw [← hG, toSimpleGraphInclusive_adj_iff hD.isLoopless] at huv; exact huv
  have hnadj : ∀ {u v : Fin 4}, ¬ (pathGraph 4).Adj u v → ¬ D.Adj u v := fun hn huv ↦
    hn (hG ▸ (toSimpleGraphInclusive_adj_iff hD.isLoopless).mpr (.inl huv))
  have hn03 : ¬ D.Adj 0 3 := hnadj (by decide)
  have hn30 : ¬ D.Adj 3 0 := hnadj (by decide)
  have hn01 : ¬ D.Adj 0 1 := by
    intro h01
    rcases hadj (u := 2) (v := 3) (by decide) with h23 | h32
    · exact hn03 (hD.isBitransitive h01 h12 h23)
    · exact (hD.adj_or_adj_of_n1 h01 h12 h32).elim hn03 hn30
  have h10 : D.Adj 1 0 := (hadj (u := 0) (v := 1) (by decide)).resolve_left hn01
  have hall : ∀ u v : Fin 4, D.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1 ∧ D.Adj 2 1) ∨
      (u = 2 ∧ v = 3 ∧ D.Adj 2 3) ∨ (u = 3 ∧ v = 2 ∧ D.Adj 3 2) := by
    intro u v; constructor
    · intro huv
      have hp : (pathGraph 4).Adj u v :=
        hG ▸ (toSimpleGraphInclusive_adj_iff hD.isLoopless).mpr (.inl huv)
      rw [pathGraph_adj] at hp; fin_cases u <;> fin_cases v <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) <;>
        assumption
  by_cases h21 : D.Adj 2 1
  · have hn32 : ¬ D.Adj 3 2 := fun h32 ↦ hn30 (hD.isBitransitive h32 h21 h10)
    have h23 : D.Adj 2 3 := (hadj (u := 2) (v := 3) (by decide)).resolve_right hn32
    refine ⟨2, ⟨⟨p4CycleToPath.symm, fun {u v} ↦ ?_⟩⟩⟩
    rw [hall, p4Representative_adj]
    fin_cases u <;> fin_cases v <;> simp [p4CycleToPath, h21, h23, hn32]
  · have h23_or := hadj (u := 2) (v := 3) (by decide)
    by_cases h23 : D.Adj 2 3 <;> by_cases h32 : D.Adj 3 2
    · refine ⟨3, ⟨⟨p4MidSwapToPath, fun {u v} ↦ ?_⟩⟩⟩
      rw [hall, p4Representative_adj]
      fin_cases u <;> fin_cases v <;> simp [p4MidSwapToPath, h21, h23, h32]
    · refine ⟨0, ⟨⟨p4CycleToPath.symm, fun {u v} ↦ ?_⟩⟩⟩
      rw [hall, p4Representative_adj]
      fin_cases u <;> fin_cases v <;> simp [p4CycleToPath, h21, h23, h32]
    · refine ⟨1, ⟨⟨p4SwapToPath, fun {u v} ↦ ?_⟩⟩⟩
      rw [hall, p4Representative_adj]
      fin_cases u <;> fin_cases v <;> simp [p4SwapToPath, h21, h23, h32]
    · exact (h23_or.elim h23 h32).elim

/-- **Classification of `2-qBMG`s on `P₄`**: every `2-qBMG` whose inclusive underlying simple
graph is isomorphic to `pathGraph 4` is isomorphic to a unique `p4Representative i` (`i : Fin 4`).
-/
theorem existsUnique_iso_p4Representative {V : Type*} {D : Digraph V} (hD : IsTwoQBMG D)
    (hP4 : Nonempty (D.toSimpleGraphInclusive ≃g pathGraph 4)) :
    ∃! i : Fin 4, Nonempty (D.Iso (p4Representative i)) := by
  obtain ⟨e⟩ := hP4
  let D' : Digraph (Fin 4) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  have φD : D.Iso D' := ⟨e.toEquiv, by intro u v; simp [D']⟩
  have hD' : IsTwoQBMG D' := (isTwoQBMG_iff_of_iso φD).mp hD
  have hG' : D'.toSimpleGraphInclusive = pathGraph 4 := by
    ext u v; rw [toSimpleGraphInclusive_adj_iff hD'.isLoopless]
    change D.Adj (e.symm u) (e.symm v) ∨ D.Adj (e.symm v) (e.symm u) ↔ (pathGraph 4).Adj u v
    rw [← toSimpleGraphInclusive_adj_iff hD.isLoopless]
    simpa using e.symm.map_rel_iff (a := u) (b := v)
  have h12_or : D'.Adj 1 2 ∨ D'.Adj 2 1 := by
    rw [← toSimpleGraphInclusive_adj_iff hD'.isLoopless, hG']; decide
  have hex : ∃ i : Fin 4, Nonempty (D'.Iso (p4Representative i)) := by
    rcases h12_or with h12 | h21
    · exact p4_classify_of_adj_one_two hD' hG' h12
    · let Drev : Digraph (Fin 4) := ⟨fun u v ↦ D'.Adj (p4FlipEquiv u) (p4FlipEquiv v)⟩
      have φrev : D'.Iso Drev := ⟨p4FlipEquiv.symm, by intro u v; simp [Drev]⟩
      have hDrev : IsTwoQBMG Drev := (isTwoQBMG_iff_of_iso φrev).mp hD'
      have hGrev : Drev.toSimpleGraphInclusive = pathGraph 4 := by
        ext u v; rw [toSimpleGraphInclusive_adj_iff hDrev.isLoopless]
        change D'.Adj (p4FlipEquiv u) (p4FlipEquiv v) ∨
          D'.Adj (p4FlipEquiv v) (p4FlipEquiv u) ↔ (pathGraph 4).Adj u v
        rw [← toSimpleGraphInclusive_adj_iff hD'.isLoopless, hG', pathGraph_adj, pathGraph_adj]
        fin_cases u <;> fin_cases v <;> decide
      obtain ⟨i, ⟨ψ⟩⟩ := p4_classify_of_adj_one_two hDrev hGrev h21
      exact ⟨i, ⟨φrev.trans ψ⟩⟩
  obtain ⟨i, ⟨ψ⟩⟩ := hex
  refine ⟨i, ⟨φD.trans ψ⟩, fun j ⟨ψj⟩ ↦ ?_⟩
  by_contra hne; exact not_iso_p4Representative hne ⟨ψj.symm.trans (φD.trans ψ)⟩

/-- Every `2-qBMG` whose inclusive underlying simple graph is isomorphic to `pathGraph 4`
contains at least one sink vertex. -/
theorem exists_isSink_of_isTwoQBMG_of_iso_pathGraph_four {V : Type*} {D : Digraph V}
    (hD : IsTwoQBMG D) (hP4 : Nonempty (D.toSimpleGraphInclusive ≃g pathGraph 4)) :
    ∃ v : V, D.IsSink v := by
  obtain ⟨i, ⟨φ⟩, -⟩ := existsUnique_iso_p4Representative hD hP4
  obtain ⟨w, hw⟩ := exists_isSink_p4Representative i
  refine ⟨φ.symm w, (φ.isSink_iff (v := φ.symm w)).mp ?_⟩
  simpa using hw

end P4Cases

end Papers.arxiv_2408_09997
